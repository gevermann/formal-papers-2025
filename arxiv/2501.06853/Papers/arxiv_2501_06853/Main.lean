module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Reiher, Vojtěch Rödl, Marcelo
   Sales, Mathias Schacht, "Relative Tur\'an densities of ordered graphs", arXiv:2501.06853,
   https://arxiv.org/abs/2501.06853v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2501_06853.Blowups
public import Papers.arxiv_2501_06853.Defs
public import Papers.arxiv_2501_06853.QuasirandomHost
public import Papers.arxiv_2501_06853.SimplexInequality
public import TauCeti.Combinatorics.Hypergraph.Basic

import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm

/-!
# Relative Turán Density of Monotone Paths and Concluding Bounds

This module completes the formalization of `arXiv:2501.06853v1` (Christian Reiher, Vojtěch Rödl,
Marcelo Sales, and Mathias Schacht, *Relative Turán densities of ordered graphs*) under standard
Lean axioms:

1. **`ε`-extremal quasirandom host graphs for monotone paths**: for every `k ≥ 2` and `ε > 0`,
   combining the asymptotic harmonic-sum bound on `pathPotential`, longest monotone path
   layerings (`SimpleGraph.longestMonotonePathLen`), and the recursive forward-edge bound on
   `arsGraph` yields a defined host graph `G_ε(n, d)` in which every `(pathGraph (k + 1))`-free
   spanning subgraph retains at most `((k - 1) / (2 * k) + ε)` of the edges
   (`exists_arsGraph_orderedFree_pathGraph_le`).
2. **Exact relative Turán density of monotone paths and their blow-ups**: matching the universal
   layer-averaging lower bound against `exists_arsGraph_orderedFree_pathGraph_le` proves
   `orderedRelativeTuranDensity (pathGraph (k + 1)) = (k - 1) / (2 * k)` for all `k ≥ 2`
   (`orderedRelativeTuranDensity_pathGraph`), its specializations `1 / 4` at `k = 2` and `1 / 3`
   at `k = 3`, and blow-up invariance `orderedRelativeTuranDensity (orderedBlowup
   (pathGraph (k + 1)) t) = (k - 1) / (2 * k)` for `t ≥ 1`.
3. **Ordered cycles, path Turán ratio, and ordered uniform hypergraphs**: the ordered cycle lower
   bound `(ℓ - 2) / (2 * ℓ - 2) ≤ orderedRelativeTuranDensity (cycleGraph ℓ)` for `ℓ ≥ 3`, the
   path ratio `orderedRelativeTuranDensity (pathGraph (k + 1)) = (1 / 2) *
   (pathGraph (k + 1)).orderedTuranDensity` for `k ≥ 1`, the generalization
   `orderedHypergraphRelativeTuranDensity` to `TauCeti.UniformHypergraph` (with agreement at
   `r = 2`), the Erdős--Hajnal--Szemerédi lower bound for the ascending `r`-uniform path
   `ascendingUniformPathTwo r` of length `2` (`r ≥ 2`), and the Arman--Rödl--Sales quantitative
   `3 / 8` lower bound at `r = 4`.
4. **Intended-domain non-vacuity**: joint satisfiability of the simplex midpoint inequality on
   pairwise distinct non-uniform simplex vectors, positive-density quasirandom hosts, ordered
   blow-ups, ordered cycles, and `4`-uniform hypergraph paths.

## Main declarations

* `Papers.arxiv_2501_06853.exists_arsGraph_orderedFree_pathGraph_le`: existence of `ε`-extremal
  `arsGraph` hosts for `pathGraph (k + 1)`.
* `Papers.arxiv_2501_06853.orderedRelativeTuranDensity_pathGraph`,
  `Papers.arxiv_2501_06853.orderedRelativeTuranDensity_pathGraph_two`,
  `Papers.arxiv_2501_06853.orderedRelativeTuranDensity_pathGraph_three`, and
  `Papers.arxiv_2501_06853.orderedRelativeTuranDensity_orderedBlowup_pathGraph`: exact relative
  Turán density `(k - 1) / (2 * k)` for monotone paths and their ordered blow-ups.
* `Papers.arxiv_2501_06853.cycleGraph_adj_iff_consec_or_ends`,
  `Papers.arxiv_2501_06853.orderedRelativeTuranDensity_cycleGraph_ge`, and
  `Papers.arxiv_2501_06853.orderedRelativeTuranDensity_pathGraph_eq_half_orderedTuranDensity`:
  ordered cycle lower bound and path comparison with `orderedTuranDensity`.
* `Papers.arxiv_2501_06853.IsOrderedHypergraphContained`,
  `Papers.arxiv_2501_06853.OrderedHypergraphFree`,
  `Papers.arxiv_2501_06853.IsHypergraphRelativeTuranLowerBound`,
  `Papers.arxiv_2501_06853.orderedHypergraphRelativeTuranDensity`,
  `Papers.arxiv_2501_06853.orderedHypergraphRelativeTuranDensity_toUniformHypergraph`,
  `Papers.arxiv_2501_06853.ascendingUniformPathTwo`,
  `Papers.arxiv_2501_06853.erdos_hajnal_szemeredi_ascendingUniformPathTwo`, and
  `Papers.arxiv_2501_06853.arman_rodl_sales_ascendingUniformPathTwo_four`: ordered uniform
  hypergraph relative Turán density and shift-graph lower bounds on `P_2^(r)`.

## Source correspondence

* Section 3, Lemma 3.3 (`main.tex` lines 626--663): `exists_arsGraph_orderedFree_pathGraph_le`.
* Section 1, `\rho(P_2) = 1/4` (`main.tex` line 380), Theorem 1.2 (`\label{thm:main}`, `main.tex`
  lines 383--385), and Section 4 `[ARS, Problem 9]` (`main.tex` line 670):
  `orderedRelativeTuranDensity_pathGraph`, `orderedRelativeTuranDensity_pathGraph_two`,
  `orderedRelativeTuranDensity_pathGraph_three`,
  `orderedRelativeTuranDensity_orderedBlowup_pathGraph`.
* Section 4, ordered cycles (`main.tex` lines 674--677) and path ratio (`main.tex` lines
  689--690): `cycleGraph_adj_iff_consec_or_ends`, `orderedRelativeTuranDensity_cycleGraph_ge`,
  `orderedRelativeTuranDensity_pathGraph_eq_half_orderedTuranDensity`.
* Section 4, ordered uniform hypergraphs, Erdős--Hajnal--Szemerédi `[EHS]` bound (`main.tex`
  lines 710--723), and Arman--Rödl--Sales `[ARS]` `r = 4` improvement (`main.tex` lines 724--725):
  `IsOrderedHypergraphContained`, `OrderedHypergraphFree`, `IsHypergraphRelativeTuranLowerBound`,
  `orderedHypergraphRelativeTuranDensity`,
  `orderedHypergraphRelativeTuranDensity_toUniformHypergraph`, `ascendingUniformPathTwo`,
  `erdos_hajnal_szemeredi_ascendingUniformPathTwo`,
  `arman_rodl_sales_ascendingUniformPathTwo_four`.
-/

public section

namespace Papers.arxiv_2501_06853

open Convexity Finset SimpleGraph

/-! ### 1. Extremal host-graph upper bound and exact density of monotone paths -/

/-- For every `k ≥ 2` and `ε > 0`, there exist `d ≥ 1` and `n ≥ 1` such that `arsGraph k ε n d`
is defined and every `(pathGraph (k + 1))`-free spanning subgraph `G'` of `arsGraph k ε n d` has
at most `((k - 1) / (2 * k) + ε) * (arsGraph k ε n d).edgeSet.ncard` edges. -/
theorem exists_arsGraph_orderedFree_pathGraph_le {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ d n : ℕ, 1 ≤ d ∧ 1 ≤ n ∧ ARSGraphDefined k ε n d ∧
      ∀ G' : SimpleGraph (Fin n), G' ≤ arsGraph k ε n d →
        (SimpleGraph.pathGraph (k + 1)).OrderedFree G' →
        (G'.edgeSet.ncard : ℝ) ≤
          (((k : ℝ) - 1) / (2 * (k : ℝ)) + ε) * ((arsGraph k ε n d).edgeSet.ncard : ℝ) := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨d, hd, hharm⟩ := exists_harmonicSum_linear_bound k hε
  obtain ⟨q₀, _, hdef_all⟩ := exists_arsGraphDefined hk1 d hε
  set n : ℕ := 2 ^ d * q₀
  have hdef : ARSGraphDefined k ε n d := hdef_all q₀ le_rfl
  refine ⟨d, n, hd, hdef.one_le, hdef, fun G' hle hfree ↦ ?_⟩
  classical
  let f : Fin n → Fin k := fun x ↦
    ⟨G'.longestMonotonePathLen x - 1, by
      have hpos := G'.one_le_longestMonotonePathLen x
      have hlt := SimpleGraph.longestMonotonePathLen_lt_of_orderedFree hfree x
      omega⟩
  have hmono : ∀ ⦃x y : Fin n⦄, x < y → G'.Adj x y → f x < f y := by
    intro x y hxy hadj
    have hlt := SimpleGraph.longestMonotonePathLen_lt_of_adj hxy hadj
    have hx1 := G'.one_le_longestMonotonePathLen x
    rw [Fin.lt_def]
    dsimp [f]
    omega
  have hG'_le :
      (G'.edgeSet.ncard : ℝ) ≤
        (forwardPartitionEdgeCount (arsGraph k ε n d)
          (fun i ↦ Finset.univ.filter fun x : Fin n ↦ f x = i) : ℝ) :=
    Nat.cast_le.mpr (ncard_edgeSet_le_forwardPartitionEdgeCount_of_strictMono hle f hmono)
  obtain ⟨hα_mem, hfwd_le⟩ := arsGraph_forwardFiberEdgeCount_le hk hε hdef f
  have hpot_le := pathPotential_le_of_mem_stdSimplex hk1 hα_mem hharm
  have hedge := ncard_edgeSet_arsGraph hdef
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have hscale_nn : 0 ≤ (n : ℝ) ^ 2 / (2 : ℝ) ^ (d + 2) := by positivity
  calc
    (G'.edgeSet.ncard : ℝ)
      ≤ (forwardPartitionEdgeCount (arsGraph k ε n d)
          (fun i ↦ Finset.univ.filter fun x : Fin n ↦ f x = i) : ℝ) := hG'_le
    _ ≤ (pathPotential k d
          (fun i ↦ (#(Finset.univ.filter fun x : Fin n ↦ f x = i) : ℝ) / (n : ℝ)) +
          (d : ℝ) * ε) * ((n : ℝ) ^ 2 / (2 : ℝ) ^ (d + 2)) := by
          simpa [mul_div_assoc] using hfwd_le
    _ ≤ ((d : ℝ) * (((k : ℝ) - 1) / (k : ℝ) + ε) + (d : ℝ) * ε) *
          ((n : ℝ) ^ 2 / (2 : ℝ) ^ (d + 2)) :=
          mul_le_mul_of_nonneg_right (by linarith) hscale_nn
    _ = (((k : ℝ) - 1) / (2 * (k : ℝ)) + ε) *
          ((d : ℝ) * (n : ℝ) ^ 2 / (2 : ℝ) ^ (d + 1)) := by
          have hpow : (2 : ℝ) ^ (d + 2) = 2 * (2 : ℝ) ^ (d + 1) := by ring
          rw [hpow]
          field_simp [hk_ne]
          ring
    _ = (((k : ℝ) - 1) / (2 * (k : ℝ)) + ε) *
          ((arsGraph k ε n d).edgeSet.ncard : ℝ) := by rw [hedge]

private lemma pathGraph_succ_ne_bot {k : ℕ} (hk : 1 ≤ k) :
    SimpleGraph.pathGraph (k + 1) ≠ ⊥ := by
  intro hbot
  have hadj : (SimpleGraph.pathGraph (k + 1)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ :=
    SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
  rw [hbot] at hadj
  exact hadj

/-- Exact relative Turán density of the monotone `k`-edge path: for every `k ≥ 2`,
`orderedRelativeTuranDensity (pathGraph (k + 1)) = (k - 1) / (2 * k)`. -/
theorem orderedRelativeTuranDensity_pathGraph {k : ℕ} (hk : 2 ≤ k) :
    orderedRelativeTuranDensity (SimpleGraph.pathGraph (k + 1)) =
      ((k : ℝ) - 1) / (2 * (k : ℝ)) := by
  apply le_antisymm
  · by_contra! hgt
    set c : ℝ := ((k : ℝ) - 1) / (2 * (k : ℝ))
    set ε : ℝ := (orderedRelativeTuranDensity (SimpleGraph.pathGraph (k + 1)) - c) / 2
    have hε : 0 < ε := by
      dsimp [ε]
      linarith
    obtain ⟨d, n, hd, hn, hdef, hub⟩ := exists_arsGraph_orderedFree_pathGraph_le hk hε
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hG_pos : 0 < (arsGraph k ε n d).edgeSet.ncard := by
      have hreal : (0 : ℝ) < ((arsGraph k ε n d).edgeSet.ncard : ℝ) := by
        rw [ncard_edgeSet_arsGraph hdef]
        positivity
      exact Nat.cast_pos.mp hreal
    have hc_nn : 0 ≤ c + ε := by
      have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hc0 : 0 ≤ c := div_nonneg (by linarith) (by positivity)
      linarith
    have hle := orderedRelativeTuranDensity_le_of_host (SimpleGraph.pathGraph (k + 1))
      (arsGraph k ε n d) hG_pos hc_nn hub
    dsimp [ε] at hle
    linarith
  · have hlb := div_two_mul_maxMonotonePathEdges_le_orderedRelativeTuranDensity
      (SimpleGraph.pathGraph (k + 1)) (pathGraph_succ_ne_bot (by omega))
    simpa [maxMonotonePathEdges_pathGraph] using hlb

/-- The monotone `2`-edge path `pathGraph 3` has relative Turán density `1 / 4`. -/
theorem orderedRelativeTuranDensity_pathGraph_two :
    orderedRelativeTuranDensity (SimpleGraph.pathGraph 3) = 1 / 4 := by
  have h := orderedRelativeTuranDensity_pathGraph (k := 2) (by decide)
  norm_num at h
  exact h

/-- The monotone `3`-edge path `pathGraph 4` has relative Turán density `1 / 3`. -/
theorem orderedRelativeTuranDensity_pathGraph_three :
    orderedRelativeTuranDensity (SimpleGraph.pathGraph 4) = 1 / 3 := by
  have h := orderedRelativeTuranDensity_pathGraph (k := 3) (by decide)
  norm_num at h
  exact h

/-- Every ordered `t`-blow-up (`t ≥ 1`) of the monotone `k`-edge path (`k ≥ 2`) has relative
Turán density `(k - 1) / (2 * k)`. -/
theorem orderedRelativeTuranDensity_orderedBlowup_pathGraph {k t : ℕ} (hk : 2 ≤ k)
    (ht : 1 ≤ t) :
    orderedRelativeTuranDensity (orderedBlowup (SimpleGraph.pathGraph (k + 1)) t) =
      ((k : ℝ) - 1) / (2 * (k : ℝ)) := by
  rw [orderedRelativeTuranDensity_orderedBlowup _ ht, orderedRelativeTuranDensity_pathGraph hk]

/-! ### 2. Ordered cycles and comparison with ordered Turán density -/

/-- For `ℓ ≥ 3`, `SimpleGraph.cycleGraph ℓ` on `Fin ℓ` consists precisely of the `ℓ - 1`
consecutive path edges `{i, i + 1}` together with the closing edge `{0, ℓ - 1}`. -/
theorem cycleGraph_adj_iff_consec_or_ends {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (u v : Fin ℓ) :
    (SimpleGraph.cycleGraph ℓ).Adj u v ↔
      u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
        (u.val = 0 ∧ v.val = ℓ - 1) ∨ (v.val = 0 ∧ u.val = ℓ - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 3 := ⟨ℓ - 3, by omega⟩
  rw [SimpleGraph.cycleGraph_adj']
  have hu := u.isLt
  have hv := v.isLt
  have hsub : ∀ a b : Fin (m + 3),
      (a - b).val = 1 ↔ b.val + 1 = a.val ∨ (a.val = 0 ∧ b.val = m + 2) := by
    intro a b
    have ha := a.isLt
    have hb := b.isLt
    rw [Fin.val_sub]
    by_cases hba : b.val ≤ a.val
    · have hlt : (m + 3 - b.val) + a.val = m + 3 + (a.val - b.val) := by omega
      rw [hlt, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hlt : (m + 3 - b.val) + a.val < m + 3 := by omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
  rw [hsub u v, hsub v u]
  omega

/-- For every `ℓ ≥ 3`, the ordered cycle `cycleGraph ℓ` satisfies
`(ℓ - 2) / (2 * ℓ - 2) ≤ orderedRelativeTuranDensity (cycleGraph ℓ)`. -/
theorem orderedRelativeTuranDensity_cycleGraph_ge {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    ((ℓ : ℝ) - 2) / (2 * (ℓ : ℝ) - 2) ≤
      orderedRelativeTuranDensity (SimpleGraph.cycleGraph ℓ) := by
  have hcont : SimpleGraph.pathGraph ℓ ⊑ₒ SimpleGraph.cycleGraph ℓ :=
    IsOrderedContained.of_le SimpleGraph.pathGraph_le_cycleGraph
  have hmono := orderedRelativeTuranDensity_mono hcont
  have hℓ_eq : ℓ = (ℓ - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
  have hpath : orderedRelativeTuranDensity (SimpleGraph.pathGraph ℓ) =
      ((ℓ : ℝ) - 2) / (2 * (ℓ : ℝ) - 2) := by
    have h1 := orderedRelativeTuranDensity_pathGraph (k := ℓ - 1) (by omega)
    rw [← hℓ_eq] at h1
    rw [h1]
    have hcast : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by
      simp [Nat.cast_sub (show 1 ≤ ℓ by omega)]
    rw [hcast]
    ring
  linarith

/-- For every `k ≥ 1`, the monotone `k`-edge path `pathGraph (k + 1)` has relative Turán density
equal to half of its ordered Turán density `(pathGraph (k + 1)).orderedTuranDensity`. -/
theorem orderedRelativeTuranDensity_pathGraph_eq_half_orderedTuranDensity {k : ℕ}
    (hk : 1 ≤ k) :
    orderedRelativeTuranDensity (SimpleGraph.pathGraph (k + 1)) =
      (1 / 2 : ℝ) * (SimpleGraph.pathGraph (k + 1)).orderedTuranDensity := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [SimpleGraph.orderedTuranDensity_pathGraph le_rfl, SimpleGraph.pathGraph_two_eq_top,
      orderedRelativeTuranDensity_top_eq (by decide)]
    norm_num
  · rw [orderedRelativeTuranDensity_pathGraph hk2,
      SimpleGraph.orderedTuranDensity_pathGraph hk]
    ring

/-! ### 3. Ordered uniform hypergraphs and shift-graph path lower bounds -/

/-- Ordered containment of an `r`-uniform hypergraph `F` on `W` in `H` on `V`: an injective,
strictly monotone map `f : W ↪ V` sending every hyperedge of `F` into `H.edges`. -/
def IsOrderedHypergraphContained {r : ℕ} {W V : Type*} [Preorder W] [Preorder V]
    (F : TauCeti.UniformHypergraph r W) (H : TauCeti.UniformHypergraph r V) : Prop :=
  ∃ f : W ↪ V, StrictMono f ∧ ∀ e ∈ F.edges, e.map f ∈ H.edges

/-- Definitional expansion of `IsOrderedHypergraphContained`. -/
theorem isOrderedHypergraphContained_def {r : ℕ} {W V : Type*} [Preorder W] [Preorder V]
    (F : TauCeti.UniformHypergraph r W) (H : TauCeti.UniformHypergraph r V) :
    IsOrderedHypergraphContained F H =
      (∃ f : W ↪ V, StrictMono f ∧ ∀ e ∈ F.edges, e.map f ∈ H.edges) := by
  rfl

@[simp]
theorem isOrderedHypergraphContained_iff {r : ℕ} {W V : Type*} [Preorder W] [Preorder V]
    {F : TauCeti.UniformHypergraph r W} {H : TauCeti.UniformHypergraph r V} :
    IsOrderedHypergraphContained F H ↔
      ∃ f : W ↪ V, StrictMono f ∧ ∀ e ∈ F.edges, e.map f ∈ H.edges := by
  rfl

/-- An ordered `r`-uniform hypergraph `H` is `F`-free if it contains no ordered copy of `F`. -/
def OrderedHypergraphFree {r : ℕ} {W V : Type*} [Preorder W] [Preorder V]
    (F : TauCeti.UniformHypergraph r W) (H : TauCeti.UniformHypergraph r V) : Prop :=
  ¬ IsOrderedHypergraphContained F H

/-- Definitional expansion of `OrderedHypergraphFree`. -/
theorem orderedHypergraphFree_def {r : ℕ} {W V : Type*} [Preorder W] [Preorder V]
    (F : TauCeti.UniformHypergraph r W) (H : TauCeti.UniformHypergraph r V) :
    OrderedHypergraphFree F H = ¬ IsOrderedHypergraphContained F H := by
  rfl

@[simp]
theorem orderedHypergraphFree_iff {r : ℕ} {W V : Type*} [Preorder W] [Preorder V]
    {F : TauCeti.UniformHypergraph r W} {H : TauCeti.UniformHypergraph r V} :
    OrderedHypergraphFree F H ↔ ¬ IsOrderedHypergraphContained F H := by
  rfl

/-- A real number `varsigma ∈ [0, 1]` is a relative Turán lower bound for an ordered `r`-uniform
hypergraph `F` if every `r`-uniform hypergraph `H` on `Fin n` admits an `F`-free subhypergraph
`H'` retaining at least `varsigma * #H.edges` hyperedges. -/
def IsHypergraphRelativeTuranLowerBound {r : ℕ} {W : Type*} [Preorder W]
    (F : TauCeti.UniformHypergraph r W) (varsigma : ℝ) : Prop :=
  varsigma ∈ Set.Icc (0 : ℝ) 1 ∧
    ∀ (n : ℕ) (H : TauCeti.UniformHypergraph r (Fin n)),
      ∃ H' : TauCeti.UniformHypergraph r (Fin n),
        H'.edges ⊆ H.edges ∧ OrderedHypergraphFree F H' ∧
          varsigma * (#H.edges : ℝ) ≤ (#H'.edges : ℝ)

/-- Definitional expansion of `IsHypergraphRelativeTuranLowerBound`. -/
theorem isHypergraphRelativeTuranLowerBound_def {r : ℕ} {W : Type*} [Preorder W]
    (F : TauCeti.UniformHypergraph r W) (varsigma : ℝ) :
    IsHypergraphRelativeTuranLowerBound F varsigma =
      (varsigma ∈ Set.Icc (0 : ℝ) 1 ∧
        ∀ (n : ℕ) (H : TauCeti.UniformHypergraph r (Fin n)),
          ∃ H' : TauCeti.UniformHypergraph r (Fin n),
            H'.edges ⊆ H.edges ∧ OrderedHypergraphFree F H' ∧
              varsigma * (#H.edges : ℝ) ≤ (#H'.edges : ℝ)) := by
  rfl

@[simp]
theorem isHypergraphRelativeTuranLowerBound_iff {r : ℕ} {W : Type*} [Preorder W]
    {F : TauCeti.UniformHypergraph r W} {varsigma : ℝ} :
    IsHypergraphRelativeTuranLowerBound F varsigma ↔
      varsigma ∈ Set.Icc (0 : ℝ) 1 ∧
        ∀ (n : ℕ) (H : TauCeti.UniformHypergraph r (Fin n)),
          ∃ H' : TauCeti.UniformHypergraph r (Fin n),
            H'.edges ⊆ H.edges ∧ OrderedHypergraphFree F H' ∧
              varsigma * (#H.edges : ℝ) ≤ (#H'.edges : ℝ) := by
  rfl

/-- Relative Turán density `ρ(F)` of an ordered `r`-uniform hypergraph `F`. -/
noncomputable def orderedHypergraphRelativeTuranDensity {r : ℕ} {W : Type*} [Preorder W]
    (F : TauCeti.UniformHypergraph r W) : ℝ :=
  sSup { varsigma : ℝ | IsHypergraphRelativeTuranLowerBound F varsigma }

/-- Definitional expansion of `orderedHypergraphRelativeTuranDensity`. -/
theorem orderedHypergraphRelativeTuranDensity_def {r : ℕ} {W : Type*} [Preorder W]
    (F : TauCeti.UniformHypergraph r W) :
    orderedHypergraphRelativeTuranDensity F =
      sSup { varsigma : ℝ | IsHypergraphRelativeTuranLowerBound F varsigma } := by
  rfl

private lemma isOrderedHypergraphContained_toUniformHypergraph_iff {W V : Type*}
    [Fintype W] [DecidableEq W] [Preorder W] [Fintype V] [DecidableEq V] [Preorder V]
    (F : SimpleGraph W) [DecidableRel F.Adj] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsOrderedHypergraphContained F.toUniformHypergraph G.toUniformHypergraph ↔ F ⊑ₒ G := by
  constructor
  · rintro ⟨f, hmono, hmap⟩
    refine ⟨OrderedCopy.mk' f hmono ?_ f.injective⟩
    intro u v huv
    have hmem : ({u, v} : Finset W) ∈ F.toUniformHypergraph.edges :=
      SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr huv
    have himg := hmap {u, v} hmem
    have heq : ({u, v} : Finset W).map f = {f u, f v} := by
      ext z
      simp
    rw [heq, SimpleGraph.insert_mem_toUniformHypergraph_edges] at himg
    exact himg
  · rintro ⟨g⟩
    refine ⟨⟨g, g.injective⟩, g.strictMono, fun e he ↦ ?_⟩
    rw [SimpleGraph.mem_toUniformHypergraph_edges, SimpleGraph.isNClique_iff,
      Finset.card_eq_two] at he
    obtain ⟨hclique, u, v, hne, rfl⟩ := he
    have huv : F.Adj u v := hclique (by simp) (by simp) hne
    have heq : ({u, v} : Finset W).map ⟨g, g.injective⟩ = {g u, g v} := by
      ext z
      simp
    rw [heq, SimpleGraph.insert_mem_toUniformHypergraph_edges]
    exact g.map_adj huv

private lemma card_edges_toUniformHypergraph {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    #G.toUniformHypergraph.edges = G.edgeSet.ncard := by
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  symm
  refine Finset.card_bij
    (fun (e : Sym2 (Fin n)) _ ↦ (Finset.univ : Finset (Fin n)).filter fun x ↦ x ∈ e) ?_ ?_ ?_
  · intro e he
    rw [G.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [G.mem_edgeSet] at he
      have hfilt : ((Finset.univ : Finset (Fin n)).filter fun x ↦ x ∈ s(u, v)) = {u, v} := by
        ext x
        simp
      rw [hfilt, SimpleGraph.insert_mem_toUniformHypergraph_edges]
      exact he
  · intro e₁ _ e₂ _ h
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        rw [Sym2.eq_iff]
        have hm : ∀ x : Fin n, x ∈ s(u₁, v₁) ↔ x ∈ s(u₂, v₂) := fun x ↦ by
          have hx := congrArg (x ∈ ·) h
          simpa using hx
        have hu₁ := (hm u₁).mp (by simp)
        have hv₁ := (hm v₁).mp (by simp)
        have hu₂ := (hm u₂).mpr (by simp)
        have hv₂ := (hm v₂).mpr (by simp)
        simp only [Sym2.mem_iff] at hu₁ hv₁ hu₂ hv₂
        rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl <;> tauto
  · intro s hs
    rw [SimpleGraph.mem_toUniformHypergraph_edges, SimpleGraph.isNClique_iff,
      Finset.card_eq_two] at hs
    obtain ⟨hclique, u, v, hne, rfl⟩ := hs
    have huv : G.Adj u v := hclique (by simp) (by simp) hne
    refine ⟨s(u, v), G.mem_edgeFinset.mpr huv, ?_⟩
    ext x
    simp

private def graphOfTwoUniform {n : ℕ} (H : TauCeti.UniformHypergraph 2 (Fin n)) :
    SimpleGraph (Fin n) where
  Adj u v := {u, v} ∈ H.edges
  symm := ⟨fun _ _ h ↦ by rwa [Finset.pair_comm]⟩
  loopless := ⟨fun u h ↦ by
    have hc := H.edge_card {u, u} h
    simp at hc⟩

private local instance instDecidableRelGraphOfTwoUniform {n : ℕ}
    (H : TauCeti.UniformHypergraph 2 (Fin n)) :
    DecidableRel (graphOfTwoUniform H).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ({u, v} ∈ H.edges))

private lemma toUniformHypergraph_graphOfTwoUniform {n : ℕ}
    (H : TauCeti.UniformHypergraph 2 (Fin n)) :
    (graphOfTwoUniform H).toUniformHypergraph = H := by
  ext e
  constructor
  · intro he
    rw [SimpleGraph.mem_toUniformHypergraph_edges, SimpleGraph.isNClique_iff,
      Finset.card_eq_two] at he
    obtain ⟨hclique, u, v, hne, rfl⟩ := he
    exact hclique (by simp) (by simp) hne
  · intro he
    obtain ⟨u, v, _, rfl⟩ := Finset.card_eq_two.mp (H.edge_card e he)
    exact (SimpleGraph.insert_mem_toUniformHypergraph_edges (G := graphOfTwoUniform H)).mpr he

/-- For every finite ordered simple graph `F`, the `2`-uniform hypergraph relative Turán density
of `F.toUniformHypergraph` coincides with `orderedRelativeTuranDensity F`. -/
theorem orderedHypergraphRelativeTuranDensity_toUniformHypergraph {W : Type*}
    [Fintype W] [DecidableEq W] [Preorder W] (F : SimpleGraph W) [DecidableRel F.Adj] :
    orderedHypergraphRelativeTuranDensity F.toUniformHypergraph =
      orderedRelativeTuranDensity F := by
  rw [orderedHypergraphRelativeTuranDensity_def, orderedRelativeTuranDensity_def]
  congr 1
  ext ς
  simp only [Set.mem_ofPred_eq, isHypergraphRelativeTuranLowerBound_iff,
    isRelativeTuranLowerBound_iff]
  refine and_congr_right fun _ ↦ ⟨fun hhyp n G ↦ ?_, fun hgr n H ↦ ?_⟩
  · classical
    obtain ⟨H', hsub, hfree, hcard⟩ := hhyp n G.toUniformHypergraph
    refine ⟨graphOfTwoUniform H', ?_, ?_, ?_⟩
    · intro u v huv
      exact SimpleGraph.insert_mem_toUniformHypergraph_edges.mp (hsub huv)
    · rw [SimpleGraph.orderedFree_iff,
        ← isOrderedHypergraphContained_toUniformHypergraph_iff,
        toUniformHypergraph_graphOfTwoUniform]
      exact hfree
    · rw [← card_edges_toUniformHypergraph G,
        ← card_edges_toUniformHypergraph (graphOfTwoUniform H'),
        toUniformHypergraph_graphOfTwoUniform]
      exact hcard
  · classical
    obtain ⟨G', hle, hfree, hcard⟩ := hgr n (graphOfTwoUniform H)
    refine ⟨G'.toUniformHypergraph, ?_, ?_, ?_⟩
    · intro e he
      rw [← toUniformHypergraph_graphOfTwoUniform H]
      rw [SimpleGraph.mem_toUniformHypergraph_edges, SimpleGraph.isNClique_iff,
        Finset.card_eq_two] at he
      obtain ⟨hclique, u, v, hne, rfl⟩ := he
      exact (SimpleGraph.insert_mem_toUniformHypergraph_edges (G := graphOfTwoUniform H)).mpr
        (hle (hclique (by simp) (by simp) hne))
    · rw [orderedHypergraphFree_iff,
        isOrderedHypergraphContained_toUniformHypergraph_iff]
      exact hfree
    · rw [card_edges_toUniformHypergraph G']
      have hH_card : #H.edges = (graphOfTwoUniform H).edgeSet.ncard := by
        rw [← card_edges_toUniformHypergraph (graphOfTwoUniform H),
          toUniformHypergraph_graphOfTwoUniform]
      rwa [hH_card]

private def firstPathHyperedge (r : ℕ) : Finset (Fin (r + 1)) :=
  Finset.univ.map ⟨Fin.castSucc, Fin.castSucc_injective r⟩

private def secondPathHyperedge (r : ℕ) : Finset (Fin (r + 1)) :=
  Finset.univ.map ⟨Fin.succ, Fin.succ_injective r⟩

/-- The ascending `r`-uniform path `P_2^(r)` of length `2` on `Fin (r + 1)`, with hyperedges
`{0, …, r - 1}` and `{1, …, r}`. -/
def ascendingUniformPathTwo (r : ℕ) : TauCeti.UniformHypergraph r (Fin (r + 1)) where
  edges := {firstPathHyperedge r, secondPathHyperedge r}
  edge_card e he := by
    rcases Finset.mem_insert.mp he with rfl | h2
    · simp [firstPathHyperedge]
    · rw [Finset.mem_singleton.mp h2]
      simp [secondPathHyperedge]

/-- Definitional expansion of `(ascendingUniformPathTwo r).edges`. -/
theorem ascendingUniformPathTwo_edges (r : ℕ) :
    (ascendingUniformPathTwo r).edges =
      {Finset.univ.map ⟨Fin.castSucc, Fin.castSucc_injective r⟩,
       Finset.univ.map ⟨Fin.succ, Fin.succ_injective r⟩} := by
  rfl

private lemma card_filter_lt_fin {m : ℕ} (i : Fin m) :
    #(Finset.univ.filter fun j : Fin m ↦ j < i) = i.val := by
  have hmap :
      (Finset.univ : Finset (Fin i.val)).map
        ⟨fun k : Fin i.val ↦ ⟨k.val, k.isLt.trans i.isLt⟩,
         fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ =
        Finset.univ.filter fun j : Fin m ↦ j < i := by
    ext j
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨fun ⟨k, hk⟩ ↦ hk ▸ k.isLt, fun hj ↦ ⟨⟨j.val, hj⟩, Fin.ext rfl⟩⟩
  rw [← hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma card_filter_lt_map_strictMono {m n : ℕ} (g : Fin m ↪ Fin n)
    (hg : StrictMono g) (i : Fin m) :
    #(((Finset.univ : Finset (Fin m)).map g).filter (· < g i)) = i.val := by
  have hmap :
      ((Finset.univ.filter fun j : Fin m ↦ j < i).map g) =
        ((Finset.univ : Finset (Fin m)).map g).filter (· < g i) := by
    ext y
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hji, rfl⟩
      exact ⟨⟨j, rfl⟩, hg hji⟩
    · rintro ⟨⟨j, rfl⟩, hjlt⟩
      exact ⟨j, hg.lt_iff_lt.mp hjlt, rfl⟩
  rw [← hmap, Finset.card_map, card_filter_lt_fin]

private def isEHSKept {n : ℕ} (r : ℕ) (σ : Equiv.Perm (Fin n)) (e : Finset (Fin n)) : Bool :=
  decide (∃ x ∈ e, (∀ y ∈ e, σ y ≤ σ x) ∧
    #(e.filter (· < x)) % 2 = 1 ∧ #(e.filter (· < x)) + 1 < r)

private lemma isEHSKept_eq_true_iff {n : ℕ} {r : ℕ} {σ : Equiv.Perm (Fin n)}
    {e : Finset (Fin n)} :
    isEHSKept r σ e = true ↔
      ∃ x ∈ e, (∀ y ∈ e, σ y ≤ σ x) ∧
        #(e.filter (· < x)) % 2 = 1 ∧ #(e.filter (· < x)) + 1 < r := by
  simp [isEHSKept]

private def ehsSubhypergraph {r n : ℕ} (H : TauCeti.UniformHypergraph r (Fin n))
    (σ : Equiv.Perm (Fin n)) : TauCeti.UniformHypergraph r (Fin n) where
  edges := H.edges.filter fun e ↦ isEHSKept r σ e = true
  edge_card e he := H.edge_card e (Finset.mem_filter.mp he).1

private lemma orderedHypergraphFree_ehsSubhypergraph {r n : ℕ}
    (H : TauCeti.UniformHypergraph r (Fin n)) (σ : Equiv.Perm (Fin n)) :
    OrderedHypergraphFree (ascendingUniformPathTwo r) (ehsSubhypergraph H σ) := by
  rintro ⟨f, hf_mono, hf_edges⟩
  have hmem₁ := hf_edges (firstPathHyperedge r) (Finset.mem_insert_self _ _)
  have hmem₂ := hf_edges (secondPathHyperedge r)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  let g₁ : Fin r ↪ Fin n :=
    (⟨Fin.castSucc, Fin.castSucc_injective r⟩ : Fin r ↪ Fin (r + 1)).trans f
  let g₂ : Fin r ↪ Fin n :=
    (⟨Fin.succ, Fin.succ_injective r⟩ : Fin r ↪ Fin (r + 1)).trans f
  have hg₁_mono : StrictMono g₁ := fun a b hab ↦ hf_mono (Fin.castSucc_lt_castSucc_iff.mpr hab)
  have hg₂_mono : StrictMono g₂ := fun a b hab ↦ hf_mono (Fin.succ_lt_succ_iff.mpr hab)
  have he₁ : (firstPathHyperedge r).map f = Finset.univ.map g₁ := by
    simp [firstPathHyperedge, Finset.map_map, g₁]
  have he₂ : (secondPathHyperedge r).map f = Finset.univ.map g₂ := by
    simp [secondPathHyperedge, Finset.map_map, g₂]
  have hk₁ : isEHSKept r σ (Finset.univ.map g₁) = true := by
    have h := (Finset.mem_filter.mp hmem₁).2
    rwa [he₁] at h
  have hk₂ : isEHSKept r σ (Finset.univ.map g₂) = true := by
    have h := (Finset.mem_filter.mp hmem₂).2
    rwa [he₂] at h
  obtain ⟨x₁, hx₁_mem, hmax₁, hodd₁, _⟩ := isEHSKept_eq_true_iff.mp hk₁
  obtain ⟨x₂, hx₂_mem, hmax₂, hodd₂, hlt₂⟩ := isEHSKept_eq_true_iff.mp hk₂
  obtain ⟨i₁, -, rfl⟩ := Finset.mem_map.mp hx₁_mem
  obtain ⟨i₂, -, rfl⟩ := Finset.mem_map.mp hx₂_mem
  rw [card_filter_lt_map_strictMono g₁ hg₁_mono i₁] at hodd₁
  rw [card_filter_lt_map_strictMono g₂ hg₂_mono i₂] at hodd₂ hlt₂
  let j₂ : Fin r := ⟨i₁.val - 1, by omega⟩
  have hj₂_eq : g₂ j₂ = g₁ i₁ := by
    change f j₂.succ = f i₁.castSucc
    congr 1
    ext
    dsimp [j₂]
    omega
  let j₁ : Fin r := ⟨i₂.val + 1, hlt₂⟩
  have hj₁_eq : g₁ j₁ = g₂ i₂ := by
    change f j₁.castSucc = f i₂.succ
    congr 1
  have hle₁₂ : σ (g₁ i₁) ≤ σ (g₂ i₂) := by
    rw [← hj₂_eq]
    exact hmax₂ (g₂ j₂) (Finset.mem_map_of_mem g₂ (Finset.mem_univ j₂))
  have hle₂₁ : σ (g₂ i₂) ≤ σ (g₁ i₁) := by
    rw [← hj₁_eq]
    exact hmax₁ (g₁ j₁) (Finset.mem_map_of_mem g₁ (Finset.mem_univ j₁))
  have heq_f : f i₁.castSucc = f i₂.succ := σ.injective (le_antisymm hle₁₂ hle₂₁)
  have heq_idx : i₁.val = i₂.val + 1 := congrArg Fin.val (f.injective heq_f)
  omega

private lemma card_odd_lt_pred {r : ℕ} (hr : 2 ≤ r) :
    #(Finset.univ.filter fun i : Fin r ↦ i.val % 2 = 1 ∧ i.val + 1 < r) = (r - 1) / 2 := by
  have hbij : #(Finset.univ : Finset (Fin ((r - 1) / 2))) =
      #(Finset.univ.filter fun i : Fin r ↦ i.val % 2 = 1 ∧ i.val + 1 < r) := by
    refine Finset.card_bij
      (fun (k : Fin ((r - 1) / 2)) _ ↦ (⟨2 * k.val + 1, by omega⟩ : Fin r)) ?_ ?_ ?_
    · intro k _
      have hk := k.isLt
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
    · intro k₁ _ k₂ _ h
      exact Fin.ext (by have := Fin.mk.inj h; omega)
    · intro i hi
      obtain ⟨_, hodd, hlt⟩ := Finset.mem_filter.mp hi
      exact ⟨⟨i.val / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  rw [← hbij, Finset.card_fin]

private lemma mul_card_perm_isEHSKept {r n : ℕ} (hr : 2 ≤ r) {e : Finset (Fin n)}
    (he : #e = r) :
    r * #(Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ isEHSKept r σ e = true) =
      ((r - 1) / 2) * Fintype.card (Equiv.Perm (Fin n)) := by
  let o : Fin r ≃o e := e.orderIsoOfFin he
  let g : Fin r ↪ Fin n := ⟨fun i ↦ (o i).val, fun i j h ↦ o.injective (Subtype.ext h)⟩
  have hg_mono : StrictMono g := fun i j hij ↦ o.strictMono hij
  have hg_map : (Finset.univ : Finset (Fin r)).map g = e := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, g]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (o i).prop,
      fun hx ↦ ⟨o.symm ⟨x, hx⟩, congrArg Subtype.val (o.apply_symm_apply ⟨x, hx⟩)⟩⟩
  let argmaxPerm (i : Fin r) : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun σ ↦ ∀ y ∈ e, σ y ≤ σ (g i)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin r))) argmaxPerm := by
    intro i₁ _ i₂ _ hne
    change Disjoint (argmaxPerm i₁) (argmaxPerm i₂)
    rw [Finset.disjoint_left]
    intro σ h₁ h₂
    have hm₁ : g i₁ ∈ e := hg_map ▸ Finset.mem_map_of_mem g (Finset.mem_univ i₁)
    have hm₂ : g i₂ ∈ e := hg_map ▸ Finset.mem_map_of_mem g (Finset.mem_univ i₂)
    have hle₁ := (Finset.mem_filter.mp h₁).2 (g i₂) hm₂
    have hle₂ := (Finset.mem_filter.mp h₂).2 (g i₁) hm₁
    exact hne (g.injective (σ.injective (le_antisymm hle₂ hle₁)))
  let i₀ : Fin r := ⟨0, by omega⟩
  have hcard_eq : ∀ i : Fin r, #(argmaxPerm i) = #(argmaxPerm i₀) := by
    intro i
    let τ : Equiv.Perm (Fin n) := Equiv.swap (g i₀) (g i)
    have hτ_mem : ∀ y : Fin n, y ∈ e → τ y ∈ e := by
      intro y hy
      by_cases hy0 : y = g i₀
      · subst hy0
        simpa [τ] using (hg_map ▸ Finset.mem_map_of_mem g (Finset.mem_univ i) : g i ∈ e)
      · by_cases hyi : y = g i
        · subst hyi
          simpa [τ] using (hg_map ▸ Finset.mem_map_of_mem g (Finset.mem_univ i₀) : g i₀ ∈ e)
        · rwa [Equiv.swap_apply_of_ne_of_ne hy0 hyi]
    refine Finset.card_bij (fun σ _ ↦ τ.trans σ) ?_ ?_ ?_
    · intro σ hσ
      have hmax := (Finset.mem_filter.mp hσ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy ↦ ?_⟩
      simpa [τ, Equiv.trans_apply] using hmax (τ y) (hτ_mem y hy)
    · intro σ₁ _ σ₂ _ h
      refine Equiv.ext fun x ↦ ?_
      have hx := Equiv.Perm.ext_iff.mp h (τ.symm x)
      simpa [Equiv.trans_apply] using hx
    · intro σ hσ
      have hmax := (Finset.mem_filter.mp hσ).2
      refine ⟨τ.trans σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy ↦ ?_⟩, ?_⟩
      · have hgi : τ (g i) = g i₀ := Equiv.swap_apply_right (g i₀) (g i)
        simpa [Equiv.trans_apply, hgi] using hmax (τ y) (hτ_mem y hy)
      · refine Equiv.ext fun x ↦ ?_
        simp [τ, Equiv.trans_apply]
  have huniv_cov : (Finset.univ : Finset (Equiv.Perm (Fin n))) =
      Finset.univ.biUnion argmaxPerm := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, true_iff]
    obtain ⟨i, _, hi⟩ :=
      Finset.exists_max_image Finset.univ (fun j : Fin r ↦ σ (g j)) ⟨i₀, Finset.mem_univ _⟩
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy ↦ ?_⟩⟩
    rw [← hg_map] at hy
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hy
    exact hi j (Finset.mem_univ j)
  have hperm_tot : Fintype.card (Equiv.Perm (Fin n)) = r * #(argmaxPerm i₀) := by
    rw [← Finset.card_univ, huniv_cov, Finset.card_biUnion hdisj,
      Finset.sum_congr rfl fun i _ ↦ hcard_eq i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  let goodIdx : Finset (Fin r) :=
    Finset.univ.filter fun i : Fin r ↦ i.val % 2 = 1 ∧ i.val + 1 < r
  have hkept_eq :
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ isEHSKept r σ e = true) =
        goodIdx.biUnion argmaxPerm := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isEHSKept_eq_true_iff,
      Finset.mem_biUnion, goodIdx, argmaxPerm]
    constructor
    · rintro ⟨x, hx, hmax, hodd, hlt⟩
      rw [← hg_map] at hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
      have hrk : #(e.filter (· < g i)) = i.val := by
        rw [← hg_map]
        exact card_filter_lt_map_strictMono g hg_mono i
      rw [hrk] at hodd hlt
      exact ⟨i, ⟨hodd, hlt⟩, hmax⟩
    · rintro ⟨i, ⟨hodd, hlt⟩, hmax⟩
      refine ⟨g i, hg_map ▸ Finset.mem_map_of_mem g (Finset.mem_univ i), hmax, ?_⟩
      have hrk : #(e.filter (· < g i)) = i.val := by
        rw [← hg_map]
        exact card_filter_lt_map_strictMono g hg_mono i
      rw [hrk]
      exact ⟨hodd, hlt⟩
  have hkept_card :
      #(Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ isEHSKept r σ e = true) =
        ((r - 1) / 2) * #(argmaxPerm i₀) := by
    rw [hkept_eq, Finset.card_biUnion (hdisj.subset (Finset.subset_univ _)),
      Finset.sum_congr rfl fun i _ ↦ hcard_eq i, Finset.sum_const, smul_eq_mul,
      card_odd_lt_pred hr]
  rw [hkept_card, hperm_tot]
  ring

/-- Erdős--Hajnal--Szemerédi lower bound on the relative Turán density of the ascending
`r`-uniform path `ascendingUniformPathTwo r` of length `2` (`r ≥ 2`): `1 / 2 - 1 / r` when `r` is
even and `1 / 2 - 1 / (2 * r)` when `r` is odd. -/
theorem erdos_hajnal_szemeredi_ascendingUniformPathTwo {r : ℕ} (hr : 2 ≤ r) :
    (if Even r then (1 : ℝ) / 2 - 1 / (r : ℝ)
     else (1 : ℝ) / 2 - 1 / (2 * (r : ℝ))) ≤
      orderedHypergraphRelativeTuranDensity (ascendingUniformPathTwo r) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
  have hval_eq :
      (if Even r then (1 : ℝ) / 2 - 1 / (r : ℝ)
       else (1 : ℝ) / 2 - 1 / (2 * (r : ℝ))) =
        (((r - 1) / 2 : ℕ) : ℝ) / (r : ℝ) := by
    split_ifs with heven
    · obtain ⟨m, rfl⟩ := heven
      have hdiv : (m + m - 1) / 2 = m - 1 := by omega
      have hm1 : 1 ≤ m := by omega
      rw [hdiv, Nat.cast_sub hm1]
      push_cast
      field_simp [hr_ne]
      ring
    · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp heven
      have hdiv : (2 * m + 1 - 1) / 2 = m := by omega
      rw [hdiv]
      push_cast
      field_simp [hr_ne]
      ring
  rw [hval_eq]
  set ς : ℝ := (((r - 1) / 2 : ℕ) : ℝ) / (r : ℝ)
  have hbdd : BddAbove
      { x : ℝ | IsHypergraphRelativeTuranLowerBound (ascendingUniformPathTwo r) x } :=
    ⟨1, fun _ hx ↦ hx.1.2⟩
  refine le_csSup hbdd ⟨⟨by positivity, div_le_one_of_le₀ ?_ hr_pos.le⟩, fun n H ↦ ?_⟩
  · exact Nat.cast_le.mpr (by omega)
  · have hsum_eq :
        r * ∑ σ : Equiv.Perm (Fin n), #(ehsSubhypergraph H σ).edges =
          ((r - 1) / 2) * Fintype.card (Equiv.Perm (Fin n)) * #H.edges := by
      have hswap :
          (∑ σ : Equiv.Perm (Fin n), #(ehsSubhypergraph H σ).edges) =
            ∑ e ∈ H.edges,
              #(Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ isEHSKept r σ e = true) := by
        simp only [ehsSubhypergraph, Finset.card_filter]
        exact Finset.sum_comm
      rw [hswap, Finset.mul_sum,
        Finset.sum_congr rfl fun e he ↦ mul_card_perm_isEHSKept hr (H.edge_card e he),
        Finset.sum_const, smul_eq_mul]
      ring
    have hsum_le :
        ∑ _σ : Equiv.Perm (Fin n), (((r - 1) / 2) * #H.edges) ≤
          ∑ σ : Equiv.Perm (Fin n), (r * #(ehsSubhypergraph H σ).edges) := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Finset.mul_sum, hsum_eq]
      exact le_of_eq (by ring)
    obtain ⟨σ, _, hσ⟩ :=
      Finset.exists_le_of_sum_le ⟨Equiv.refl (Fin n), Finset.mem_univ _⟩ hsum_le
    refine ⟨ehsSubhypergraph H σ, Finset.filter_subset _ _,
      orderedHypergraphFree_ehsSubhypergraph H σ, ?_⟩
    have hσ_real :
        (((r - 1) / 2 : ℕ) : ℝ) * (#H.edges : ℝ) ≤
          (r : ℝ) * (#(ehsSubhypergraph H σ).edges : ℝ) := by exact_mod_cast hσ
    dsimp [ς]
    rw [div_mul_eq_mul_div, div_le_iff₀ hr_pos]
    linarith

private def arsFourPattern (w : Fin 4 → Bool) : Bool :=
  match w 0, w 1, w 2, w 3 with
  | false, false, false, true => true
  | false, true, false, false => true
  | false, true, false, true => true
  | false, true, true, true => true
  | true, true, false, false => true
  | true, true, false, true => true
  | _, _, _, _ => false

private lemma card_arsFourPattern :
    #(Finset.univ.filter fun w : Fin 4 → Bool ↦ arsFourPattern w = true) = 6 := by
  decide

private lemma not_arsFourPattern_shift (b : Fin 5 → Bool) :
    ¬ (arsFourPattern (fun i ↦ b i.castSucc) = true ∧
        arsFourPattern (fun i ↦ b i.succ) = true) := by
  revert b
  decide

private lemma strictMono_eq_of_range_eq {m n : ℕ} {α β : Fin m → Fin n}
    (hα : StrictMono α) (hβ : StrictMono β) (hrange : Set.range α = Set.range β) :
    α = β := by
  have hle : ∀ {u v : Fin m → Fin n}, StrictMono u → StrictMono v →
      Set.range u ⊆ Set.range v → ∀ (t : ℕ) (ht : t < m), v ⟨t, ht⟩ ≤ u ⟨t, ht⟩ := by
    intro u v hu hv hsub t
    induction t with
    | zero =>
      intro ht
      obtain ⟨k, hk⟩ := hsub ⟨⟨0, ht⟩, rfl⟩
      rw [← hk]
      exact hv.monotone (show (⟨0, ht⟩ : Fin m) ≤ k from Nat.zero_le k.val)
    | succ t ih =>
      intro ht
      obtain ⟨k, hk⟩ := hsub ⟨⟨t + 1, ht⟩, rfl⟩
      rw [← hk]
      by_cases hkt : k.val ≤ t
      · exfalso
        have h1 : v k ≤ v ⟨t, by omega⟩ := hv.monotone hkt
        have h2 : v ⟨t, by omega⟩ ≤ u ⟨t, by omega⟩ := ih (by omega)
        have h3 : u ⟨t, by omega⟩ < u ⟨t + 1, ht⟩ := hu (Nat.lt_succ_self t)
        rw [← hk] at h3
        exact not_lt_of_ge (h1.trans h2) h3
      · exact hv.monotone (show t + 1 ≤ k.val by omega)
  ext ⟨t, ht⟩
  exact congrArg Fin.val
    (le_antisymm (hle hβ hα hrange.symm.le t ht) (hle hα hβ hrange.le t ht))

private lemma coe_orderIsoOfFin_map_eq {m n : ℕ} (g : Fin m ↪ Fin n)
    (hg : StrictMono g) (h : #((Finset.univ : Finset (Fin m)).map g) = m) :
    (fun i : Fin m ↦ ((((Finset.univ : Finset (Fin m)).map g).orderIsoOfFin h) i).val) = g := by
  let s := (Finset.univ : Finset (Fin m)).map g
  let o : Fin m ≃o s := s.orderIsoOfFin h
  refine strictMono_eq_of_range_eq (fun a b hab ↦ o.strictMono hab) hg ?_
  ext x
  simp only [Set.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    have hp : (o i).val ∈ s := (o i).prop
    obtain ⟨k, -, hk⟩ := Finset.mem_map.mp hp
    exact ⟨k, hk⟩
  · rintro ⟨k, rfl⟩
    have hmem : g k ∈ s := Finset.mem_map_of_mem g (Finset.mem_univ k)
    exact ⟨o.symm ⟨g k, hmem⟩, congrArg Subtype.val (o.apply_symm_apply ⟨g k, hmem⟩)⟩

private def isARSFourKept {n : ℕ} (φ : Fin n → Bool) (e : Finset (Fin n)) : Bool :=
  if h : #e = 4 then
    arsFourPattern (fun i : Fin 4 ↦ φ (e.orderIsoOfFin h i))
  else
    false

private def arsFourSubhypergraph {n : ℕ}
    (H : TauCeti.UniformHypergraph 4 (Fin n)) (φ : Fin n → Bool) :
    TauCeti.UniformHypergraph 4 (Fin n) where
  edges := H.edges.filter fun e ↦ isARSFourKept φ e = true
  edge_card e he := H.edge_card e (Finset.mem_filter.mp he).1

/-- Arman--Rödl--Sales quantitative improvement for the ascending `4`-uniform path of length `2`:
`3 / 8 ≤ orderedHypergraphRelativeTuranDensity (ascendingUniformPathTwo 4)`. -/
theorem arman_rodl_sales_ascendingUniformPathTwo_four :
    (3 : ℝ) / 8 ≤ orderedHypergraphRelativeTuranDensity (ascendingUniformPathTwo 4) := by
  have hbdd : BddAbove
      { x : ℝ | IsHypergraphRelativeTuranLowerBound (ascendingUniformPathTwo 4) x } :=
    ⟨1, fun _ hx ↦ hx.1.2⟩
  refine le_csSup hbdd ⟨⟨by norm_num, by norm_num⟩, fun n H ↦ ?_⟩
  have hfree : ∀ φ : Fin n → Bool,
      OrderedHypergraphFree (ascendingUniformPathTwo 4) (arsFourSubhypergraph H φ) := by
    intro φ ⟨f, hf_mono, hf_edges⟩
    have hmem₁ := hf_edges (firstPathHyperedge 4) (Finset.mem_insert_self _ _)
    have hmem₂ := hf_edges (secondPathHyperedge 4)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    let g₁ : Fin 4 ↪ Fin n :=
      (⟨Fin.castSucc, Fin.castSucc_injective 4⟩ : Fin 4 ↪ Fin 5).trans f
    let g₂ : Fin 4 ↪ Fin n :=
      (⟨Fin.succ, Fin.succ_injective 4⟩ : Fin 4 ↪ Fin 5).trans f
    have hg₁_mono : StrictMono g₁ := fun a b hab ↦ hf_mono (Fin.castSucc_lt_castSucc_iff.mpr hab)
    have hg₂_mono : StrictMono g₂ := fun a b hab ↦ hf_mono (Fin.succ_lt_succ_iff.mpr hab)
    have he₁ : (firstPathHyperedge 4).map f = Finset.univ.map g₁ := by
      simp [firstPathHyperedge, Finset.map_map, g₁]
    have he₂ : (secondPathHyperedge 4).map f = Finset.univ.map g₂ := by
      simp [secondPathHyperedge, Finset.map_map, g₂]
    have hk₁ : isARSFourKept φ (Finset.univ.map g₁) = true := by
      have h := (Finset.mem_filter.mp hmem₁).2
      rwa [he₁] at h
    have hk₂ : isARSFourKept φ (Finset.univ.map g₂) = true := by
      have h := (Finset.mem_filter.mp hmem₂).2
      rwa [he₂] at h
    have hcard₁ : #(Finset.univ.map g₁) = 4 := by simp
    have hcard₂ : #(Finset.univ.map g₂) = 4 := by simp
    simp only [isARSFourKept, hcard₁, ↓reduceDIte] at hk₁
    simp only [isARSFourKept, hcard₂, ↓reduceDIte] at hk₂
    have ho₁ := coe_orderIsoOfFin_map_eq g₁ hg₁_mono hcard₁
    have ho₂ := coe_orderIsoOfFin_map_eq g₂ hg₂_mono hcard₂
    have hb₁ :
        (fun i : Fin 4 ↦ φ (((Finset.univ.map g₁).orderIsoOfFin hcard₁ i).val)) =
          fun i : Fin 4 ↦ φ (f i.castSucc) := by
      ext i
      exact congrArg φ (congrFun ho₁ i)
    have hb₂ :
        (fun i : Fin 4 ↦ φ (((Finset.univ.map g₂).orderIsoOfFin hcard₂ i).val)) =
          fun i : Fin 4 ↦ φ (f i.succ) := by
      ext i
      exact congrArg φ (congrFun ho₂ i)
    rw [hb₁] at hk₁
    rw [hb₂] at hk₂
    exact not_arsFourPattern_shift (fun j : Fin 5 ↦ φ (f j)) ⟨hk₁, hk₂⟩
  have hedge_count : ∀ e ∈ H.edges,
      8 * #(Finset.univ.filter fun φ : Fin n → Bool ↦ isARSFourKept φ e = true) =
        3 * Fintype.card (Fin n → Bool) := by
    intro e he_mem
    have he : #e = 4 := H.edge_card e he_mem
    let o : Fin 4 ≃o e := e.orderIsoOfFin he
    let R := { z : Fin n // z ∉ e } → Bool
    let splitEquiv : (Fin n → Bool) ≃ (Fin 4 → Bool) × R :=
      { toFun := fun φ ↦ (fun i ↦ φ (o i), fun z ↦ φ z.val)
        invFun := fun p x ↦ if hx : x ∈ e then p.1 (o.symm ⟨x, hx⟩) else p.2 ⟨x, hx⟩
        left_inv := fun φ ↦ by
          funext x
          by_cases hx : x ∈ e <;> simp [hx]
        right_inv := fun ⟨w, r⟩ ↦ by
          ext i
          · simp [(o i).prop]
          · simp [i.prop] }
    have htot : Fintype.card (Fin n → Bool) = 16 * Fintype.card R := by
      have hc := Fintype.card_congr splitEquiv
      simpa [Fintype.card_prod] using hc
    have hfilt :
        #(Finset.univ.filter fun φ : Fin n → Bool ↦ isARSFourKept φ e = true) =
          6 * Fintype.card R := by
      rw [← card_arsFourPattern, ← Finset.card_univ (α := R), ← Finset.card_product]
      symm
      refine Finset.card_bij (fun p _ ↦ splitEquiv.symm p) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hpw, _⟩ := Finset.mem_product.mp hp
        have hpat := (Finset.mem_filter.mp hpw).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [isARSFourKept, he, ↓reduceDIte]
        have hw : (fun i : Fin 4 ↦ splitEquiv.symm p (o i)) = p.1 :=
          congrArg Prod.fst (splitEquiv.apply_symm_apply p)
        simpa [o] using hw ▸ hpat
      · intro p₁ _ p₂ _ h
        exact splitEquiv.symm.injective h
      · intro φ hφ
        have hpat := (Finset.mem_filter.mp hφ).2
        simp only [isARSFourKept, he, ↓reduceDIte] at hpat
        refine ⟨splitEquiv φ, Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpat⟩, Finset.mem_univ _⟩,
          splitEquiv.symm_apply_apply φ⟩
    rw [hfilt, htot]
    ring
  have hsum_eq :
      8 * ∑ φ : Fin n → Bool, #(arsFourSubhypergraph H φ).edges =
        3 * Fintype.card (Fin n → Bool) * #H.edges := by
    have hswap :
        (∑ φ : Fin n → Bool, #(arsFourSubhypergraph H φ).edges) =
          ∑ e ∈ H.edges,
            #(Finset.univ.filter fun φ : Fin n → Bool ↦ isARSFourKept φ e = true) := by
      simp only [arsFourSubhypergraph, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum, Finset.sum_congr rfl hedge_count, Finset.sum_const, smul_eq_mul]
    ring
  have hsum_le :
      ∑ _φ : Fin n → Bool, (3 * #H.edges) ≤
        ∑ φ : Fin n → Bool, (8 * #(arsFourSubhypergraph H φ).edges) := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Finset.mul_sum, hsum_eq]
    exact le_of_eq (by ring)
  obtain ⟨φ, _, hφ⟩ :=
    Finset.exists_le_of_sum_le ⟨fun _ ↦ false, Finset.mem_univ _⟩ hsum_le
  refine ⟨arsFourSubhypergraph H φ, Finset.filter_subset _ _, hfree φ, ?_⟩
  have hφ_real :
      (3 : ℝ) * (#H.edges : ℝ) ≤ (8 : ℝ) * (#(arsFourSubhypergraph H φ).edges : ℝ) := by
    exact_mod_cast hφ
  linarith

/-! ### 4. Intended-domain non-vacuity and joint satisfiability -/

/-- Joint intended-domain satisfiability witness simultaneously instantiating:
1. the simplex potential midpoint inequality (`pathPotential_midpoint_ineq`) at `k = 3, d = 2` on
   three pairwise distinct, non-uniform simplex vectors `α, β, γ ∈ Δ_3`;
2. existence of a positive-edge quasirandom host graph `arsGraph 3 (1 / 8) n d` on which every
   `(pathGraph 4)`-free spanning subgraph has edge density at most `1 / 3 + 1 / 8 = 11 / 24`;
3. exact relative Turán density `1 / 3` and positive edge count `27` for the `3`-blow-up of
   `pathGraph 4`;
4. the `3 / 8` lower bounds for both the ordered `5`-cycle `cycleGraph 5` and the ascending
   `4`-uniform path `ascendingUniformPathTwo 4`. -/
theorem intended_domain_joint_satisfiability :
    (∃ α β γ : Fin 3 → ℝ,
      α ∈ (Set.range fun t : StdSimplex ℝ (Fin 3) ↦ ⇑t.weights) ∧
      β ∈ (Set.range fun t : StdSimplex ℝ (Fin 3) ↦ ⇑t.weights) ∧
      γ ∈ (Set.range fun t : StdSimplex ℝ (Fin 3) ↦ ⇑t.weights) ∧
      α ≠ β ∧ β ≠ γ ∧ α ≠ (fun _ ↦ (1 : ℝ) / 3) ∧ 2 • α = β + γ ∧
      pathPotential 3 1 β + pathPotential 3 1 γ +
          4 * ∑ i : Fin 3, ∑ j : Fin 3 with i < j, β i * γ j ≤
        2 * pathPotential 3 2 α) ∧
    (∃ d n : ℕ, 1 ≤ d ∧ 2 ≤ n ∧ ARSGraphDefined 3 (1 / 8) n d ∧
      0 < (arsGraph 3 (1 / 8) n d).edgeSet.ncard ∧
      ∀ G' : SimpleGraph (Fin n), G' ≤ arsGraph 3 (1 / 8) n d →
        (SimpleGraph.pathGraph 4).OrderedFree G' →
        (G'.edgeSet.ncard : ℝ) ≤
          (11 / 24 : ℝ) * ((arsGraph 3 (1 / 8) n d).edgeSet.ncard : ℝ)) ∧
    orderedRelativeTuranDensity (orderedBlowup (SimpleGraph.pathGraph 4) 3) = 1 / 3 ∧
    (orderedBlowup (SimpleGraph.pathGraph 4) 3).edgeSet.ncard = 27 ∧
    (3 : ℝ) / 8 ≤ orderedRelativeTuranDensity (SimpleGraph.cycleGraph 5) ∧
    (3 : ℝ) / 8 ≤ orderedHypergraphRelativeTuranDensity (ascendingUniformPathTwo 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, arman_rodl_sales_ascendingUniformPathTwo_four⟩
  · let α : Fin 3 → ℝ := ![1 / 3, 5 / 12, 1 / 4]
    let β : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
    let γ : Fin 3 → ℝ := ![1 / 6, 1 / 2, 1 / 3]
    have hα : α ∈ Set.range fun t : StdSimplex ℝ (Fin 3) ↦ ⇑t.weights := by
      refine StdSimplex.mem_range_toFun_comp_weights_iff.mpr ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i <;> norm_num [α]
      · simp [Fin.sum_univ_three, α]
        norm_num
    have hβ : β ∈ Set.range fun t : StdSimplex ℝ (Fin 3) ↦ ⇑t.weights := by
      refine StdSimplex.mem_range_toFun_comp_weights_iff.mpr ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i <;> norm_num [β]
      · simp [Fin.sum_univ_three, β]
        norm_num
    have hγ : γ ∈ Set.range fun t : StdSimplex ℝ (Fin 3) ↦ ⇑t.weights := by
      refine StdSimplex.mem_range_toFun_comp_weights_iff.mpr ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i <;> norm_num [γ]
      · simp [Fin.sum_univ_three, γ]
        norm_num
    have hmid : 2 • α = β + γ := by
      ext i
      fin_cases i <;> simp [α, β, γ, two_smul] <;> norm_num
    have hab : α ≠ β := fun h ↦ by
      have h0 := congrFun h 0
      norm_num [α, β] at h0
    have hbg : β ≠ γ := fun h ↦ by
      have h0 := congrFun h 0
      norm_num [β, γ] at h0
    have hunif : α ≠ (fun _ ↦ (1 : ℝ) / 3) := fun h ↦ by
      have h1 := congrFun h 1
      norm_num [α] at h1
    exact ⟨α, β, γ, hα, hβ, hγ, hab, hbg, hunif, hmid,
      pathPotential_midpoint_ineq hα hβ hγ hmid (by decide : 1 ≤ 2)⟩
  · obtain ⟨d, n, hd, _, hdef, hub⟩ :=
      exists_arsGraph_orderedFree_pathGraph_le (k := 3) (by decide) (ε := 1 / 8) (by norm_num)
    have hdvd : 2 ^ d ∣ n := hdef.two_pow_dvd
    have hpow2 : 2 ≤ 2 ^ d := by
      have h1 : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
      simpa using h1
    have hn2 : 2 ≤ n := le_trans hpow2 (Nat.le_of_dvd (by omega) hdvd)
    have hpos : 0 < (arsGraph 3 (1 / 8) n d).edgeSet.ncard := by
      have hr : (0 : ℝ) < ((arsGraph 3 (1 / 8) n d).edgeSet.ncard : ℝ) := by
        rw [ncard_edgeSet_arsGraph hdef]
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        positivity
      exact Nat.cast_pos.mp hr
    refine ⟨d, n, hd, hn2, hdef, hpos, fun G' hle hfree ↦ ?_⟩
    refine (hub G' hle hfree).trans_eq ?_
    norm_num
  · have h := orderedRelativeTuranDensity_orderedBlowup_pathGraph (k := 3) (t := 3)
      (by decide) (by decide)
    norm_num at h
    exact h
  · rw [ncard_edgeSet_orderedBlowup]
    have hp4 : (SimpleGraph.pathGraph 4).edgeSet.ncard = 3 := by
      rw [← (SimpleGraph.pathGraph 4).coe_edgeFinset, Set.ncard_coe_finset]
      decide
    rw [hp4]
    norm_num
  · have h := orderedRelativeTuranDensity_cycleGraph_ge (ℓ := 5) (by decide)
    norm_num at h
    exact h

end Papers.arxiv_2501_06853
