module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emirhan Hacioğlu, "Generalizations of
   Certain Classes of Single-Valued Mappings to Multivalued Cases", arXiv:2505.02063,
   https://arxiv.org/abs/2505.02063. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.Dynamics.PeriodicPts.Defs
public import PaperLib.Topology.FixedPoint.Nadler
public import PaperLib.Topology.FixedPoint.TrianglePerimeter

import Mathlib.Topology.Algebra.Ring.Real

/-!
# Preliminaries, Supremum Distance, Multivalued Iterates, and Triangle-Perimeter Contractions

This module formalizes Section 2 (`Preliminaries`, lines 94–153) together with Corollaries 2 and 4
(lines 392–395 and 402–405) of Emirhan Hacioğlu, *Generalizations of Certain Classes of
Single-Valued Mappings to Multivalued Cases* (`arXiv:2505.02063v1`), under standard Lean axioms,
and provides the foundational calculus for the closed-bounded hyperspace $\mathrm{CB}(X)$, the
extended and real $\delta$-distances, point-to-set distances, multivalued set-iterates, multivalued
fixed and prime-periodic points, and finite orbit-window injectivity used across Sections 3–6.

## Main declarations

- `Papers.arxiv_2505_02063.CB`, `Papers.arxiv_2505_02063.edistSup`,
  `Papers.arxiv_2505_02063.supDistSet`, `Papers.arxiv_2505_02063.supDist`,
  `Papers.arxiv_2505_02063.ptDist`: the closed-bounded hyperspace $\mathrm{CB}(X)$, guard-free
  extended supremum distance $\sup_{a \in A, b \in B} d(a, b) \in [0, \infty]$, real
  $\delta$-distance on subsets and on $\mathrm{CB}(X)$, boundedness equivalences avoiding `sSup`
  junk values, comparison with Hausdorff distance, zero-distance singleton characterization, and
  point-to-set distance calculus.
- `Papers.arxiv_2505_02063.IsMultivaluedFixedPoint`, `Papers.arxiv_2505_02063.singletonMap`,
  `Papers.arxiv_2505_02063.multivaluedIterSet`,
  `Papers.arxiv_2505_02063.IsMultivaluedPeriodicPt`,
  `Papers.arxiv_2505_02063.IsMultivaluedPrimePeriodicPt`,
  `Papers.arxiv_2505_02063.injective_orbit_window`: multivalued fixed points, singleton-valued
  embeddings, multivalued $k$-fold set-iterates $T^k x$ (including $T^2 x = \bigcup_{y \in Tx} Ty$
  and finite orbit-chain characterizations), periodic and prime-periodic points with single-valued
  `Function.minimalPeriod` bridges, and pairwise distinctness of length-$n$ orbit windows when no
  periodic points of prime period $1, \dots, n - 1$ exist.
- `Papers.arxiv_2505_02063.ContractsTrianglePerimetersWith`,
  `Papers.arxiv_2505_02063.ContractsTrianglePerimeters`,
  `Papers.arxiv_2505_02063.forall_perimeter_le_mul_iff_forall_dist_le_mul`,
  `Papers.arxiv_2505_02063.continuous_of_contractsTrianglePerimeters`,
  `Papers.arxiv_2505_02063.exists_fixedPt_and_card_le_two_of_contractsTrianglePerimeters`,
  `Papers.arxiv_2505_02063.unique_fixedPt_of_tendsto_iterate_not_fixed`,
  `Papers.arxiv_2505_02063.IsContractionMappingWith`,
  `Papers.arxiv_2505_02063.IsContractionMapping`,
  `Papers.arxiv_2505_02063.exists_isFixedPt_iff_forall_minimalPeriod_ne_two`,
  `Papers.arxiv_2505_02063.existsUnique_isFixedPt_of_isContractionMapping`: Petrov's
  triangle-perimeter contractions, collapse to Banach contractions without pairwise distinctness,
  automatic continuity, fixed-point existence and $|\mathrm{Fix}(T)| \le 2$ bound on complete
  spaces with $|X| > 3$, uniqueness for non-stationary convergent Picard orbits, equivalence of
  fixed-point existence with absence of prime period-$2$ points, and Banach's contraction theorem.

## Source correspondence

- Section 2, $\mathrm{CB}(X)$ and $\delta$-distance (`main.tex` lines 96–103): `CB`, `edistSup`,
  `supDistSet`, `supDist`, `ptDist`, and their metric/order lemmas.
- Section 2, Definition 1 (`main.tex` lines 105–113): `ContractsTrianglePerimetersWith`,
  `ContractsTrianglePerimeters`.
- Section 2, Remark 1 (`main.tex` lines 115–119): `forall_perimeter_le_mul_iff_forall_dist_le_mul`,
  `exists_perimeter_le_mul_iff_isContractionMapping`, `EquilateralFourPoint`,
  `contractsTrianglePerimeters_and_not_contraction_equilateralFourTwoFixedMap`.
- Section 2, Proposition 1 (`main.tex` lines 121–124):
  `continuous_of_contractsTrianglePerimeters`.
- Section 2, Theorem 1 (`main.tex` lines 126–138):
  `exists_fixedPt_and_card_le_two_of_contractsTrianglePerimeters`,
  `exists_isFixedPt_of_contractsTrianglePerimeters`,
  `encard_fixedPoints_le_two_of_contractsTrianglePerimeters`,
  `ncard_fixedPoints_le_two_of_contractsTrianglePerimeters`.
- Section 2, Remark 2 (`main.tex` lines 140–143):
  `unique_fixedPt_of_tendsto_iterate_ne`, `unique_fixedPt_of_tendsto_iterate_not_fixed`.
- Section 2, Definition 2 (`main.tex` lines 145–152): `IsContractionMappingWith`,
  `IsContractionMapping`.
- Section 3, Corollary 2 (`main.tex` lines 392–395):
  `minimalPeriod_ne_two_of_contractsTrianglePerimeters_of_isFixedPt`,
  `exists_isFixedPt_iff_forall_minimalPeriod_ne_two`,
  `exists_isFixedPt_iff_forall_minimalPeriod_ne_two_of_three_lt_card`.
- Section 3, Corollary 4 (`main.tex` lines 402–405):
  `existsUnique_isFixedPt_of_isContractionMapping`.

## Formalization Notes

None in the scope of this module (`main.tex` lines 94–153, 392–395, 402–405). In Corollary 2,
"periodic points of period 2" carries its standard meaning from Petrov (2023) and Theorem 1(i) of
periodic points of minimal (prime) period $2$, i.e., $T(T(x)) = x$ with $T(x) \ne x$
(`Function.minimalPeriod T x = 2`), since every fixed point trivially satisfies $T(T(x)) = x$.
-/

@[expose] public section

open Bornology Filter Function Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2505_02063

/-! ### Closed-Bounded Hyperspace $\mathrm{CB}(X)$ and Extended/Real $\delta$-Distance -/

/-- The hyperspace $\mathrm{CB}(X)$ of nonempty closed bounded subsets of a pseudometric space $X$,
equipped with the Hausdorff pseudometric (and metric when $X$ is a metric space). -/
abbrev CB (X : Type*) [PseudoMetricSpace X] : Type _ :=
  Metric.ClosedBoundeds X

section SupDist

variable {X : Type*} [PseudoMetricSpace X]

/-- Extended supremum distance $\sup_{a \in A,\, b \in B} d^e(a, b) \in [0, \infty]$ between two
arbitrary subsets $A, B \subseteq X$, free of completeness or boundedness junk defaults. -/
noncomputable def edistSup (A B : Set X) : ℝ≥0∞ :=
  ⨆ a ∈ A, ⨆ b ∈ B, edist a b

/-- Definitional unfolding of `edistSup`. -/
lemma edistSup_def (A B : Set X) :
    edistSup A B = ⨆ a ∈ A, ⨆ b ∈ B, edist a b :=
  rfl

/-- Every pair $(a, b) \in A \times B$ satisfies $d^e(a, b) \le \mathrm{edistSup}(A, B)$. -/
theorem edist_le_edistSup {A B : Set X} {a b : X} (ha : a ∈ A) (hb : b ∈ B) :
    edist a b ≤ edistSup A B :=
  le_iSup₂_of_le a ha (le_iSup₂_of_le b hb le_rfl)

/-- Universal property of `edistSup` as a least upper bound in $[0, \infty]$. -/
@[simp, grind =]
theorem edistSup_le_iff {A B : Set X} {r : ℝ≥0∞} :
    edistSup A B ≤ r ↔ ∀ a ∈ A, ∀ b ∈ B, edist a b ≤ r := by
  simp only [edistSup_def, iSup_le_iff]

/-- Symmetry of the extended supremum distance: $\mathrm{edistSup}(A, B) =
\mathrm{edistSup}(B, A)$. -/
theorem edistSup_comm (A B : Set X) : edistSup A B = edistSup B A := by
  refine le_antisymm ?_ ?_ <;>
  · rw [edistSup_le_iff]
    intro x hx y hy
    rw [edist_comm]
    exact edist_le_edistSup hy hx

/-- Two bounded subsets of a pseudometric space have finite extended supremum distance. -/
theorem edistSup_ne_top_of_isBounded {A B : Set X} (hA : IsBounded A) (hB : IsBounded B) :
    edistSup A B ≠ ⊤ := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp (hA.union hB)
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := max C 0)) ?_
  rw [edistSup_le_iff]
  intro a ha b hb
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal
    ((hC (mem_union_left B ha) (mem_union_right A hb)).trans (le_max_left C 0))

/-- If $A$ is nonempty and $\mathrm{edistSup}(A, B) < \infty$, then $B$ is metrically bounded. -/
theorem isBounded_right_of_edistSup_ne_top {A B : Set X} (hA : A.Nonempty)
    (hfin : edistSup A B ≠ ⊤) : IsBounded B := by
  obtain ⟨a₀, ha₀⟩ := hA
  refine (Metric.isBounded_closedBall (x := a₀) (r := (edistSup A B).toReal)).subset fun b hb ↦ ?_
  rw [Metric.mem_closedBall, dist_comm, dist_edist]
  exact ENNReal.toReal_mono hfin (edist_le_edistSup ha₀ hb)

/-- If $B$ is nonempty and $\mathrm{edistSup}(A, B) < \infty$, then $A$ is metrically bounded. -/
theorem isBounded_left_of_edistSup_ne_top {A B : Set X} (hB : B.Nonempty)
    (hfin : edistSup A B ≠ ⊤) : IsBounded A :=
  isBounded_right_of_edistSup_ne_top hB (edistSup_comm A B ▸ hfin)

/-- Real $\delta$-distance $\delta(A, B) = \sup \{d(a, b) : a \in A,\, b \in B\}$ between subsets
$A, B \subseteq X$ of a pseudometric space. -/
noncomputable def supDistSet (A B : Set X) : ℝ :=
  sSup (Set.image2 dist A B)

/-- Definitional unfolding of `supDistSet`. -/
lemma supDistSet_def (A B : Set X) :
    supDistSet A B = sSup (Set.image2 dist A B) :=
  rfl

/-- Set-comprehension representation of `supDistSet`. -/
theorem supDistSet_eq_sSup_setOf (A B : Set X) :
    supDistSet A B = sSup {r : ℝ | ∃ a ∈ A, ∃ b ∈ B, r = dist a b} := by
  rw [supDistSet_def]
  congr 1
  ext r
  simp only [Set.mem_image2, Set.mem_ofPred_eq, eq_comm]

/-- The $\delta$-distance $\delta(A, B) = \sup_{a \in A,\, b \in B} d(a, b)$ on the closed-bounded
hyperspace $\mathrm{CB}(X)$. -/
noncomputable def supDist (A B : Metric.ClosedBoundeds X) : ℝ :=
  supDistSet (A : Set X) (B : Set X)

/-- Definitional unfolding of `supDist`. -/
lemma supDist_def (A B : Metric.ClosedBoundeds X) :
    supDist A B = supDistSet (A : Set X) (B : Set X) :=
  rfl

/-- For bounded subsets $A, B \subseteq X$, the pairwise distance set `Set.image2 dist A B` is
bounded above in $\mathbb{R}$. -/
theorem bddAbove_image2_dist {A B : Set X} (hA : IsBounded A) (hB : IsBounded B) :
    BddAbove (Set.image2 dist A B) := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp (hA.union hB)
  refine ⟨C, ?_⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact hC (mem_union_left B ha) (mem_union_right A hb)

/-- For nonempty subsets $A, B \subseteq X$, the pairwise distance set `Set.image2 dist A B` is
nonempty. -/
theorem nonempty_image2_dist {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty) :
    (Set.image2 dist A B).Nonempty :=
  hA.image2 hB

/-- For $a \in A$ and $b \in B$ in bounded sets $A, B \subseteq X$, $d(a, b) \le \delta(A, B)$. -/
theorem dist_le_supDistSet {A B : Set X} {a b : X} (ha : a ∈ A) (hb : b ∈ B)
    (hA : IsBounded A) (hB : IsBounded B) :
    dist a b ≤ supDistSet A B :=
  le_csSup (bddAbove_image2_dist hA hB) (Set.mem_image2_of_mem ha hb)

/-- For $a \in A$ and $b \in B$ with $A, B \in \mathrm{CB}(X)$, $d(a, b) \le \delta(A, B)$. -/
theorem dist_le_supDist {A B : Metric.ClosedBoundeds X} {a b : X} (ha : a ∈ A) (hb : b ∈ B) :
    dist a b ≤ supDist A B :=
  dist_le_supDistSet ha hb A.isBounded B.isBounded

/-- Least-upper-bound characterization of `supDistSet` on nonempty bounded subsets. -/
theorem supDistSet_le_iff {A B : Set X} {c : ℝ} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAbdd : IsBounded A) (hBbdd : IsBounded B) :
    supDistSet A B ≤ c ↔ ∀ a ∈ A, ∀ b ∈ B, dist a b ≤ c := by
  rw [supDistSet_def, csSup_le_iff (bddAbove_image2_dist hAbdd hBbdd)
    (nonempty_image2_dist hAne hBne)]
  simp only [Set.mem_image2, forall_exists_index, and_imp]
  exact ⟨fun h a ha b hb ↦ h (dist a b) a ha b hb rfl, fun h _ a ha b hb hr ↦ hr ▸ h a ha b hb⟩

/-- Least-upper-bound characterization of `supDist` on $\mathrm{CB}(X)$:
$\delta(A, B) \le c \iff \forall a \in A,\; \forall b \in B,\; d(a, b) \le c$. -/
@[grind =]
theorem supDist_le_iff {A B : Metric.ClosedBoundeds X} {c : ℝ} :
    supDist A B ≤ c ↔ ∀ a ∈ A, ∀ b ∈ B, dist a b ≤ c :=
  supDistSet_le_iff A.nonempty B.nonempty A.isBounded B.isBounded

/-- Nonnegativity of `supDistSet` on nonempty bounded subsets. -/
theorem supDistSet_nonneg {A B : Set X} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAbdd : IsBounded A) (hBbdd : IsBounded B) :
    0 ≤ supDistSet A B := by
  obtain ⟨a, ha⟩ := hAne
  obtain ⟨b, hb⟩ := hBne
  exact dist_nonneg.trans (dist_le_supDistSet ha hb hAbdd hBbdd)

/-- Nonnegativity of the $\delta$-distance on $\mathrm{CB}(X)$: $0 \le \delta(A, B)$. -/
theorem supDist_nonneg (A B : Metric.ClosedBoundeds X) : 0 ≤ supDist A B :=
  supDistSet_nonneg A.nonempty B.nonempty A.isBounded B.isBounded

/-- Symmetry of `supDistSet`: $\delta(A, B) = \delta(B, A)$. -/
theorem supDistSet_comm (A B : Set X) : supDistSet A B = supDistSet B A := by
  rw [supDistSet_def, supDistSet_def]
  congr 1
  ext r
  simp only [Set.mem_image2]
  exact ⟨fun ⟨a, ha, b, hb, hr⟩ ↦ ⟨b, hb, a, ha, dist_comm b a ▸ hr⟩,
    fun ⟨b, hb, a, ha, hr⟩ ↦ ⟨a, ha, b, hb, dist_comm a b ▸ hr⟩⟩

/-- Symmetry of the $\delta$-distance on $\mathrm{CB}(X)$: $\delta(A, B) = \delta(B, A)$. -/
theorem supDist_comm (A B : Metric.ClosedBoundeds X) : supDist A B = supDist B A :=
  supDistSet_comm (A : Set X) (B : Set X)

/-- Triangle inequality for `supDistSet` across a nonempty bounded intermediate set $B$. -/
theorem supDistSet_triangle {A B C : Set X} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hCne : C.Nonempty) (hAbdd : IsBounded A) (hBbdd : IsBounded B) (hCbdd : IsBounded C) :
    supDistSet A C ≤ supDistSet A B + supDistSet B C := by
  obtain ⟨b, hb⟩ := hBne
  rw [supDistSet_le_iff hAne hCne hAbdd hCbdd]
  intro a ha c hc
  calc dist a c ≤ dist a b + dist b c := dist_triangle a b c
    _ ≤ supDistSet A B + supDistSet B C :=
      add_le_add (dist_le_supDistSet ha hb hAbdd hBbdd) (dist_le_supDistSet hb hc hBbdd hCbdd)

/-- Triangle inequality for the $\delta$-distance on $\mathrm{CB}(X)$:
$\delta(A, C) \le \delta(A, B) + \delta(B, C)$. -/
theorem supDist_triangle (A B C : Metric.ClosedBoundeds X) :
    supDist A C ≤ supDist A B + supDist B C :=
  supDistSet_triangle A.nonempty B.nonempty C.nonempty A.isBounded B.isBounded C.isBounded

/-- Compatibility between `edistSup` and `supDistSet` on nonempty bounded subsets:
$\mathrm{edistSup}(A, B) = \mathrm{ENNReal.ofReal}(\delta(A, B))$. -/
theorem edistSup_eq_ofReal_supDistSet {A B : Set X} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAbdd : IsBounded A) (hBbdd : IsBounded B) :
    edistSup A B = ENNReal.ofReal (supDistSet A B) := by
  refine le_antisymm ?_ ?_
  · rw [edistSup_le_iff]
    intro a ha b hb
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (dist_le_supDistSet ha hb hAbdd hBbdd)
  · have hfin : edistSup A B ≠ ⊤ := edistSup_ne_top_of_isBounded hAbdd hBbdd
    rw [← ENNReal.ofReal_toReal hfin]
    refine ENNReal.ofReal_le_ofReal
      ((supDistSet_le_iff hAne hBne hAbdd hBbdd).mpr fun a ha b hb ↦ ?_)
    rw [dist_edist]
    exact ENNReal.toReal_mono hfin (edist_le_edistSup ha hb)

/-- Converting `edistSup A B` to $\mathbb{R}$ recovers `supDistSet A B` on nonempty bounded
subsets. -/
theorem toReal_edistSup_eq_supDistSet {A B : Set X} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAbdd : IsBounded A) (hBbdd : IsBounded B) :
    (edistSup A B).toReal = supDistSet A B := by
  rw [edistSup_eq_ofReal_supDistSet hAne hBne hAbdd hBbdd,
    ENNReal.toReal_ofReal (supDistSet_nonneg hAne hBne hAbdd hBbdd)]

/-- Compatibility between `edistSup` and `supDist` on $\mathrm{CB}(X)$. -/
theorem edistSup_coe_eq_ofReal_supDist (A B : Metric.ClosedBoundeds X) :
    edistSup (A : Set X) (B : Set X) = ENNReal.ofReal (supDist A B) :=
  edistSup_eq_ofReal_supDistSet A.nonempty B.nonempty A.isBounded B.isBounded

/-- The $\delta$-distance between singleton sets in $\mathrm{CB}(X)$ equals the point distance in
$X$. -/
@[simp, grind =]
theorem supDist_singleton [T1Space X] (x y : X) :
    supDist (.singleton x) (.singleton y) = dist x y := by
  refine le_antisymm ?_ ?_
  · rw [supDist_le_iff]
    intro a ha b hb
    rw [Metric.ClosedBoundeds.mem_singleton] at ha hb
    rw [ha, hb]
  · exact dist_le_supDist (Metric.ClosedBoundeds.mem_singleton.mpr rfl)
      (Metric.ClosedBoundeds.mem_singleton.mpr rfl)

/-- For $a \in A$ and nonempty bounded sets $A, B \subseteq X$, the point-to-set infimum distance
satisfies $D(a, B) \le \delta(A, B)$. -/
theorem infDist_le_supDistSet_of_mem {A B : Set X} {a : X} (ha : a ∈ A) (hBne : B.Nonempty)
    (hAbdd : IsBounded A) (hBbdd : IsBounded B) :
    Metric.infDist a B ≤ supDistSet A B := by
  obtain ⟨b, hb⟩ := hBne
  exact (Metric.infDist_le_dist_of_mem hb).trans (dist_le_supDistSet ha hb hAbdd hBbdd)

/-- For $A, B \in \mathrm{CB}(X)$ and $a \in A$, $D(a, B) \le \delta(A, B)$. -/
theorem infDist_le_supDist_of_mem {A B : Metric.ClosedBoundeds X} {a : X} (ha : a ∈ A) :
    Metric.infDist a (B : Set X) ≤ supDist A B :=
  infDist_le_supDistSet_of_mem ha B.nonempty A.isBounded B.isBounded

/-- The Hausdorff distance on $\mathrm{CB}(X)$ is bounded above by the $\delta$-distance:
$H(A, B) \le \delta(A, B)$. -/
theorem hausdorffDist_le_supDist (A B : Metric.ClosedBoundeds X) :
    dist A B ≤ supDist A B := by
  rw [Metric.ClosedBoundeds.dist_eq]
  obtain ⟨b₀, hb₀⟩ := B.nonempty
  obtain ⟨a₀, ha₀⟩ := A.nonempty
  refine Metric.hausdorffDist_le_of_mem_dist (supDist_nonneg A B)
    (fun a ha ↦ ⟨b₀, hb₀, dist_le_supDist ha hb₀⟩)
    (fun b hb ↦ ⟨a₀, ha₀, dist_comm a₀ b ▸ dist_le_supDist ha₀ hb⟩)

/-- Point-to-set distance $d(x, A) = \inf_{a \in A} d(x, a)$ from a point $x \in X$ to a
closed-bounded set $A \in \mathrm{CB}(X)$. -/
noncomputable def ptDist (x : X) (A : Metric.ClosedBoundeds X) : ℝ :=
  Metric.infDist x (A : Set X)

/-- Definitional unfolding of `ptDist`. -/
lemma ptDist_def (x : X) (A : Metric.ClosedBoundeds X) :
    ptDist x A = Metric.infDist x (A : Set X) :=
  rfl

/-- Nonnegativity of `ptDist`: $0 \le d(x, A)$. -/
theorem ptDist_nonneg (x : X) (A : Metric.ClosedBoundeds X) : 0 ≤ ptDist x A :=
  Metric.infDist_nonneg

/-- Upper bound on `ptDist` from any element $a \in A$: $d(x, A) \le d(x, a)$. -/
theorem ptDist_le_dist_of_mem {x a : X} {A : Metric.ClosedBoundeds X} (ha : a ∈ A) :
    ptDist x A ≤ dist x a :=
  Metric.infDist_le_dist_of_mem ha

/-- Closedness zero-distance criterion: $x \in A \iff d(x, A) = 0$ for every
$A \in \mathrm{CB}(X)$. -/
theorem mem_iff_ptDist_eq_zero {x : X} {A : Metric.ClosedBoundeds X} :
    x ∈ A ↔ ptDist x A = 0 :=
  A.mem_iff_infDist_zero

/-- Symmetric zero-distance criterion: $d(x, A) = 0 \iff x \in A$. -/
theorem ptDist_eq_zero_iff {x : X} {A : Metric.ClosedBoundeds X} :
    ptDist x A = 0 ↔ x ∈ A :=
  mem_iff_ptDist_eq_zero.symm

/-- Triangle inequality for `ptDist` under varying the base point:
$d(x, A) \le d(y, A) + d(x, y)$. -/
theorem ptDist_le_ptDist_add_dist (x y : X) (A : Metric.ClosedBoundeds X) :
    ptDist x A ≤ ptDist y A + dist x y :=
  Metric.infDist_le_infDist_add_dist

/-- Point-to-set distance is $1$-Lipschitz in the base point:
$|d(x, A) - d(y, A)| \le d(x, y)$. -/
theorem abs_ptDist_sub_ptDist_le (x y : X) (A : Metric.ClosedBoundeds X) :
    |ptDist x A - ptDist y A| ≤ dist x y :=
  abs_sub_le_iff.mpr
    ⟨by linarith [ptDist_le_ptDist_add_dist x y A],
     by linarith [ptDist_le_ptDist_add_dist y x A, dist_comm x y]⟩

/-- Continuity of $x \mapsto d(x, A)$ for any fixed $A \in \mathrm{CB}(X)$. -/
theorem continuous_ptDist (A : Metric.ClosedBoundeds X) : Continuous (fun x ↦ ptDist x A) :=
  Metric.continuous_infDist_pt (A : Set X)

/-- For $a \in A$, $d(a, B) \le \delta(A, B)$. -/
theorem ptDist_le_supDist_of_mem {A B : Metric.ClosedBoundeds X} {a : X} (ha : a ∈ A) :
    ptDist a B ≤ supDist A B :=
  infDist_le_supDist_of_mem ha

/-- For $s \in S$ in a bounded subset $S \subseteq X$ and $B \in \mathrm{CB}(X)$,
$d(s, B) \le \delta(S, B)$. -/
theorem ptDist_le_supDistSet_of_mem {S : Set X} {B : Metric.ClosedBoundeds X} {s : X}
    (hs : s ∈ S) (hSbdd : IsBounded S) :
    ptDist s B ≤ supDistSet S (B : Set X) :=
  infDist_le_supDistSet_of_mem hs B.nonempty hSbdd B.isBounded

/-- Mixed triangle inequality: for $b \in B$, $d(x, A) \le d(x, b) + \delta(B, A)$. -/
theorem ptDist_le_dist_add_supDist_of_mem {x b : X} {A B : Metric.ClosedBoundeds X}
    (hb : b ∈ B) :
    ptDist x A ≤ dist x b + supDist B A := by
  obtain ⟨a, ha⟩ := A.nonempty
  calc ptDist x A ≤ dist x a := ptDist_le_dist_of_mem ha
    _ ≤ dist x b + dist b a := dist_triangle x b a
    _ ≤ dist x b + supDist B A := add_le_add le_rfl (dist_le_supDist hb ha)

/-- Point-to-singleton distance reduces to the point distance in $X$. -/
@[simp, grind =]
theorem ptDist_singleton [T1Space X] (x y : X) :
    ptDist x (.singleton y) = dist x y := by
  rw [ptDist_def, Metric.ClosedBoundeds.coe_singleton, Metric.infDist_singleton]

end SupDist

section SupDistMetric

variable {X : Type*} [MetricSpace X]

/-- In a metric space, $\delta(A, B) = 0$ on $\mathrm{CB}(X)$ if and only if $A$ and $B$ coincide
with the same singleton $\{x\}$. -/
theorem eq_singleton_and_eq_singleton_of_supDist_eq_zero {A B : Metric.ClosedBoundeds X} :
    supDist A B = 0 ↔ ∃ x : X, (A : Set X) = {x} ∧ (B : Set X) = {x} := by
  constructor
  · intro h0
    obtain ⟨x, hxA⟩ := A.nonempty
    obtain ⟨y, hyB⟩ := B.nonempty
    have hall : ∀ a ∈ A, ∀ b ∈ B, a = b := fun a ha b hb ↦
      dist_eq_zero.mp (le_antisymm (h0 ▸ dist_le_supDist ha hb) dist_nonneg)
    have hxy : x = y := hall x hxA y hyB
    have hxB : x ∈ B := hxy.symm ▸ hyB
    refine ⟨x, Set.ext fun a ↦ ⟨fun ha ↦ hall a ha x hxB, fun ha ↦ ha.symm ▸ hxA⟩,
      Set.ext fun b ↦ ⟨fun hb ↦ (hall x hxA b hb).symm, fun hb ↦ hb.symm ▸ hxB⟩⟩
  · rintro ⟨x, hA, hB⟩
    have hAs : A = .singleton x := Metric.ClosedBoundeds.ext hA
    have hBs : B = .singleton x := Metric.ClosedBoundeds.ext hB
    rw [hAs, hBs, supDist_singleton, dist_self]

/-- Alias for `eq_singleton_and_eq_singleton_of_supDist_eq_zero`. -/
theorem supDist_eq_zero_iff {A B : Metric.ClosedBoundeds X} :
    supDist A B = 0 ↔ ∃ x : X, (A : Set X) = {x} ∧ (B : Set X) = {x} :=
  eq_singleton_and_eq_singleton_of_supDist_eq_zero

end SupDistMetric

/-! ### Multivalued Fixed Points, Set-Iterates, Periodic Points, and Orbit Windows -/

section MultivaluedDynamics

variable {X : Type*} [PseudoMetricSpace X]

/-- A point $x \in X$ is a *multivalued fixed point* of $T : X \to \mathrm{CB}(X)$ if
$x \in T(x)$. -/
def IsMultivaluedFixedPoint (T : X → Metric.ClosedBoundeds X) (x : X) : Prop :=
  x ∈ T x

/-- Definitional unfolding of `IsMultivaluedFixedPoint`. -/
lemma isMultivaluedFixedPoint_def (T : X → Metric.ClosedBoundeds X) (x : X) :
    IsMultivaluedFixedPoint T x = (x ∈ T x) :=
  rfl

/-- Membership characterization of `IsMultivaluedFixedPoint`. -/
@[simp, grind =]
lemma isMultivaluedFixedPoint_iff {T : X → Metric.ClosedBoundeds X} {x : X} :
    IsMultivaluedFixedPoint T x ↔ x ∈ T x :=
  Iff.rfl

/-- Equivalence between `IsMultivaluedFixedPoint` and `Function.IsMultivaluedFixedPt` on the
coerced set-valued mapping. -/
theorem isMultivaluedFixedPoint_iff_isMultivaluedFixedPt {T : X → Metric.ClosedBoundeds X}
    {x : X} :
    IsMultivaluedFixedPoint T x ↔ Function.IsMultivaluedFixedPt (fun y ↦ (T y : Set X)) x := by
  rw [isMultivaluedFixedPoint_iff, Function.isMultivaluedFixedPt_iff,
    Metric.ClosedBoundeds.mem_coe]

/-- Embed a single-valued map $f : X \to X$ on a $T_1$ pseudometric space as the singleton-valued
correspondence $x \mapsto \{f(x)\} \in \mathrm{CB}(X)$. -/
def singletonMap [T1Space X] (f : X → X) (x : X) : Metric.ClosedBoundeds X :=
  .singleton (f x)

/-- Definitional unfolding of `singletonMap`. -/
lemma singletonMap_def [T1Space X] (f : X → X) :
    singletonMap f = fun x ↦ .singleton (f x) :=
  rfl

/-- Pointwise evaluation of `singletonMap`. -/
@[simp, grind =]
lemma singletonMap_apply [T1Space X] (f : X → X) (x : X) :
    singletonMap f x = .singleton (f x) :=
  rfl

/-- Coercing `singletonMap f x` to `Set X` gives `{f x}`. -/
@[simp]
lemma coe_singletonMap [T1Space X] (f : X → X) (x : X) :
    (singletonMap f x : Set X) = {f x} :=
  rfl

/-- Membership in `singletonMap f x` holds if and only if $y = f(x)$. -/
lemma mem_singletonMap [T1Space X] {f : X → X} {x y : X} :
    y ∈ singletonMap f x ↔ y = f x :=
  Iff.rfl

/-- Multivalued fixed points of `singletonMap f` coincide with single-valued fixed points of $f$. -/
theorem isMultivaluedFixedPoint_singletonMap_iff [T1Space X] {f : X → X} {x : X} :
    IsMultivaluedFixedPoint (singletonMap f) x ↔ Function.IsFixedPt f x := by
  simp only [isMultivaluedFixedPoint_iff, singletonMap_apply,
    Metric.ClosedBoundeds.mem_singleton, Function.IsFixedPt, eq_comm]

/-- The $k$-fold multivalued set-iterate $T^k x \subseteq X$ of $T : X \to \mathrm{CB}(X)$,
defined recursively by $T^0 x = \{x\}$ and $T^{k+1} x = \bigcup_{y \in T^k x} T y$. -/
def multivaluedIterSet (T : X → Metric.ClosedBoundeds X) : ℕ → X → Set X
  | 0, x => {x}
  | k + 1, x => ⋃ y ∈ multivaluedIterSet T k x, (T y : Set X)

/-- Base-step formula $T^0 x = \{x\}$. -/
@[simp, grind =]
lemma multivaluedIterSet_zero (T : X → Metric.ClosedBoundeds X) (x : X) :
    multivaluedIterSet T 0 x = {x} :=
  rfl

/-- Recursive step formula $T^{k+1} x = \bigcup_{y \in T^k x} T y$. -/
lemma multivaluedIterSet_succ (T : X → Metric.ClosedBoundeds X) (k : ℕ) (x : X) :
    multivaluedIterSet T (k + 1) x = ⋃ y ∈ multivaluedIterSet T k x, (T y : Set X) :=
  rfl

/-- Membership in $T^0 x$: $z \in T^0 x \iff z = x$. -/
lemma mem_multivaluedIterSet_zero {T : X → Metric.ClosedBoundeds X} {x z : X} :
    z ∈ multivaluedIterSet T 0 x ↔ z = x :=
  Set.mem_singleton_iff

/-- Membership in $T^{k+1} x$: $z \in T^{k+1} x \iff \exists y \in T^k x,\; z \in T y$. -/
lemma mem_multivaluedIterSet_succ {T : X → Metric.ClosedBoundeds X} {k : ℕ} {x z : X} :
    z ∈ multivaluedIterSet T (k + 1) x ↔ ∃ y ∈ multivaluedIterSet T k x, z ∈ T y := by
  rw [multivaluedIterSet_succ, Set.mem_iUnion₂]
  exact ⟨fun ⟨y, hy, hz⟩ ↦ ⟨y, hy, hz⟩, fun ⟨y, hy, hz⟩ ↦ ⟨y, hy, hz⟩⟩

/-- First multivalued iterate: $T^1 x = T x$. -/
@[simp, grind =]
theorem multivaluedIterSet_one (T : X → Metric.ClosedBoundeds X) (x : X) :
    multivaluedIterSet T 1 x = (T x : Set X) := by
  ext z
  rw [mem_multivaluedIterSet_succ, Metric.ClosedBoundeds.mem_coe]
  exact ⟨fun ⟨y, hy, hz⟩ ↦ mem_multivaluedIterSet_zero.mp hy ▸ hz,
    fun hz ↦ ⟨x, mem_multivaluedIterSet_zero.mpr rfl, hz⟩⟩

/-- Membership in $T^1 x$ coincides with $z \in T x$. -/
theorem mem_multivaluedIterSet_one {T : X → Metric.ClosedBoundeds X} {x z : X} :
    z ∈ multivaluedIterSet T 1 x ↔ z ∈ T x := by
  rw [multivaluedIterSet_one, Metric.ClosedBoundeds.mem_coe]

/-- Second multivalued iterate formula $T^2 x = \bigcup_{y \in T x} T y$. -/
theorem multivaluedIterSet_two (T : X → Metric.ClosedBoundeds X) (x : X) :
    multivaluedIterSet T 2 x = ⋃ y ∈ (T x : Set X), (T y : Set X) := by
  rw [multivaluedIterSet_succ, multivaluedIterSet_one]

/-- Membership in $T^2 x$: $z \in T^2 x \iff \exists y \in T x,\; z \in T y$. -/
theorem mem_multivaluedIterSet_two {T : X → Metric.ClosedBoundeds X} {x z : X} :
    z ∈ multivaluedIterSet T 2 x ↔ ∃ y ∈ T x, z ∈ T y := by
  rw [mem_multivaluedIterSet_succ, multivaluedIterSet_one]
  exact ⟨fun ⟨y, hy, hz⟩ ↦ ⟨y, hy, hz⟩, fun ⟨y, hy, hz⟩ ↦ ⟨y, hy, hz⟩⟩

/-- Addition law for multivalued iterates:
$z \in T^{j+k} x \iff \exists y \in T^j x,\; z \in T^k y$. -/
theorem mem_multivaluedIterSet_add {T : X → Metric.ClosedBoundeds X} {j k : ℕ} {x z : X} :
    z ∈ multivaluedIterSet T (j + k) x ↔
      ∃ y ∈ multivaluedIterSet T j x, z ∈ multivaluedIterSet T k y := by
  induction k generalizing z with
  | zero =>
    rw [Nat.add_zero]
    exact ⟨fun hz ↦ ⟨z, hz, mem_multivaluedIterSet_zero.mpr rfl⟩,
      fun ⟨y, hy, hz⟩ ↦ mem_multivaluedIterSet_zero.mp hz ▸ hy⟩
  | succ k ih =>
    rw [Nat.add_succ, mem_multivaluedIterSet_succ]
    constructor
    · rintro ⟨w, hw, hzw⟩
      obtain ⟨y, hy, hwy⟩ := ih.mp hw
      exact ⟨y, hy, mem_multivaluedIterSet_succ.mpr ⟨w, hwy, hzw⟩⟩
    · rintro ⟨y, hy, hz⟩
      obtain ⟨w, hwy, hzw⟩ := mem_multivaluedIterSet_succ.mp hz
      exact ⟨w, ih.mpr ⟨y, hy, hwy⟩, hzw⟩

/-- Finite orbit-chain characterization of $T^k x$: $z \in T^k x$ if and only if there exists a
chain $f_0, \dots, f_k \in X$ with $f_0 = x$, $f_k = z$, and $f_{i+1} \in T(f_i)$ for all
$0 \le i < k$. -/
theorem mem_multivaluedIterSet_iff_exists_chain {T : X → Metric.ClosedBoundeds X} {k : ℕ}
    {x z : X} :
    z ∈ multivaluedIterSet T k x ↔
      ∃ f : Fin (k + 1) → X, f 0 = x ∧ f (Fin.last k) = z ∧
        ∀ i : Fin k, f i.succ ∈ T (f i.castSucc) := by
  induction k generalizing z with
  | zero =>
    simp only [multivaluedIterSet_zero, Set.mem_singleton_iff, Fin.last_zero]
    exact ⟨fun hz ↦ ⟨fun _ ↦ x, rfl, hz.symm, fun i ↦ Fin.elim0 i⟩,
      fun ⟨f, hf0, hfl, _⟩ ↦ hfl.symm.trans hf0⟩
  | succ k ih =>
    rw [mem_multivaluedIterSet_succ]
    constructor
    · rintro ⟨y, hy, hzy⟩
      obtain ⟨g, hg0, hgl, hstep⟩ := ih.mp hy
      refine ⟨Fin.snoc g z, ?_, by simp, ?_⟩
      · rw [← Fin.castSucc_zero, Fin.snoc_castSucc, hg0]
      · intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hgl]
          exact hzy
        · rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hstep j
    · rintro ⟨f, hf0, hfl, hstep⟩
      refine ⟨f (Fin.last k).castSucc, ih.mpr ⟨fun j ↦ f j.castSucc, hf0, rfl, fun j ↦ ?_⟩, ?_⟩
      · change f j.succ.castSucc ∈ T (f j.castSucc.castSucc)
        rw [Fin.castSucc_succ]
        exact hstep j.castSucc
      · rw [← hfl, ← Fin.succ_last]
        exact hstep (Fin.last k)

/-- Along any infinite Picard orbit $x_{n+1} \in T(x_n)$, $x_{i+k} \in T^k(x_i)$ for all
$i, k \in \mathbb{N}$. -/
theorem orbit_mem_multivaluedIterSet {T : X → Metric.ClosedBoundeds X} {x : ℕ → X}
    (horb : ∀ n : ℕ, x (n + 1) ∈ T (x n)) (i k : ℕ) :
    x (i + k) ∈ multivaluedIterSet T k (x i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    exact mem_multivaluedIterSet_succ.mpr
      ⟨x (i + k), ih, by simpa only [Nat.add_assoc] using horb (i + k)⟩

/-- Every multivalued iterate $T^k x$ of $T : X \to \mathrm{CB}(X)$ is nonempty. -/
theorem nonempty_multivaluedIterSet (T : X → Metric.ClosedBoundeds X) (k : ℕ) (x : X) :
    (multivaluedIterSet T k x).Nonempty := by
  induction k with
  | zero => exact Set.singleton_nonempty x
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih
    obtain ⟨z, hz⟩ := (T y).nonempty
    exact ⟨z, mem_multivaluedIterSet_succ.mpr ⟨y, hy, hz⟩⟩

/-- The $0$-th multivalued iterate $T^0 x = \{x\}$ is bounded. -/
theorem isBounded_multivaluedIterSet_zero (T : X → Metric.ClosedBoundeds X) (x : X) :
    IsBounded (multivaluedIterSet T 0 x) :=
  Bornology.isBounded_singleton

/-- The $1$-st multivalued iterate $T^1 x = T x$ is bounded. -/
theorem isBounded_multivaluedIterSet_one (T : X → Metric.ClosedBoundeds X) (x : X) :
    IsBounded (multivaluedIterSet T 1 x) := by
  rw [multivaluedIterSet_one]
  exact (T x).isBounded

/-- If $T^k x$ is finite, then $T^{k+1} x = \bigcup_{y \in T^k x} T y$ is bounded. -/
theorem isBounded_multivaluedIterSet_succ_of_finite {T : X → Metric.ClosedBoundeds X} {k : ℕ}
    {x : X} (hfin : (multivaluedIterSet T k x).Finite) :
    IsBounded (multivaluedIterSet T (k + 1) x) :=
  (Bornology.isBounded_biUnion hfin).mpr fun y _ ↦ (T y).isBounded

/-- If $T x$ is finite, then $T^2 x$ is bounded. -/
theorem isBounded_multivaluedIterSet_two_of_finite {T : X → Metric.ClosedBoundeds X} {x : X}
    (hfin : (T x : Set X).Finite) :
    IsBounded (multivaluedIterSet T 2 x) := by
  have h1 : (multivaluedIterSet T 1 x).Finite := by rwa [multivaluedIterSet_one]
  exact isBounded_multivaluedIterSet_succ_of_finite h1

/-- Exact equivalence avoiding `sSup` junk values: $T^2 x$ is bounded if and only if the extended
supremum distance $\mathrm{edistSup}(Tx, T^2 x)$ is finite. -/
theorem isBounded_multivaluedIterSet_two_iff_edistSup_ne_top (T : X → Metric.ClosedBoundeds X)
    (x : X) :
    IsBounded (multivaluedIterSet T 2 x) ↔
      edistSup (T x : Set X) (multivaluedIterSet T 2 x) ≠ ⊤ :=
  ⟨edistSup_ne_top_of_isBounded (T x).isBounded,
   isBounded_right_of_edistSup_ne_top (T x).nonempty⟩

/-- If every pair $(u, v) \in T x \times T^2 x$ has distance bounded by $C$, then $T^2 x$ is
bounded. -/
theorem isBounded_multivaluedIterSet_two_of_forall_dist_le {T : X → Metric.ClosedBoundeds X}
    {x : X} {C : ℝ} (hC : ∀ u ∈ T x, ∀ v ∈ multivaluedIterSet T 2 x, dist u v ≤ C) :
    IsBounded (multivaluedIterSet T 2 x) := by
  rw [isBounded_multivaluedIterSet_two_iff_edistSup_ne_top]
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := max C 0)) ?_
  rw [edistSup_le_iff]
  intro u hu v hv
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal ((hC u hu v hv).trans (le_max_left C 0))

/-- For a singleton-valued map `singletonMap f`, the $k$-fold multivalued iterate equals
$\{f^{[k]}(x)\}$. -/
@[simp, grind =]
theorem multivaluedIterSet_singletonMap [T1Space X] (f : X → X) (k : ℕ) (x : X) :
    multivaluedIterSet (singletonMap f) k x = {f^[k] x} := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext z
    rw [mem_multivaluedIterSet_succ, ih, Set.mem_singleton_iff, Function.iterate_succ_apply']
    exact ⟨fun ⟨y, hy, hz⟩ ↦ (Set.mem_singleton_iff.mp hy ▸ mem_singletonMap.mp hz),
      fun hz ↦ ⟨f^[k] x, Set.mem_singleton _, mem_singletonMap.mpr hz⟩⟩

/-- A point $x \in X$ is a *multivalued periodic point of period $k$* for
$T : X \to \mathrm{CB}(X)$ if $k \ge 1$ and $x \in T^k x$. -/
def IsMultivaluedPeriodicPt (T : X → Metric.ClosedBoundeds X) (k : ℕ) (x : X) : Prop :=
  1 ≤ k ∧ x ∈ multivaluedIterSet T k x

/-- Definitional unfolding of `IsMultivaluedPeriodicPt`. -/
lemma isMultivaluedPeriodicPt_def (T : X → Metric.ClosedBoundeds X) (k : ℕ) (x : X) :
    IsMultivaluedPeriodicPt T k x = (1 ≤ k ∧ x ∈ multivaluedIterSet T k x) :=
  rfl

/-- Characterization of `IsMultivaluedPeriodicPt`. -/
@[grind =]
lemma isMultivaluedPeriodicPt_iff {T : X → Metric.ClosedBoundeds X} {k : ℕ} {x : X} :
    IsMultivaluedPeriodicPt T k x ↔ 1 ≤ k ∧ x ∈ multivaluedIterSet T k x :=
  Iff.rfl

/-- Multivalued periodicity of period $1$ coincides with $x \in T x$. -/
@[simp]
theorem isMultivaluedPeriodicPt_one_iff {T : X → Metric.ClosedBoundeds X} {x : X} :
    IsMultivaluedPeriodicPt T 1 x ↔ x ∈ T x := by
  simp only [isMultivaluedPeriodicPt_iff, le_rfl, true_and, mem_multivaluedIterSet_one]

/-- Multivalued periodicity of period $2$ means $\exists y \in T x,\; x \in T y$. -/
theorem isMultivaluedPeriodicPt_two_iff {T : X → Metric.ClosedBoundeds X} {x : X} :
    IsMultivaluedPeriodicPt T 2 x ↔ ∃ y ∈ T x, x ∈ T y := by
  rw [isMultivaluedPeriodicPt_iff, mem_multivaluedIterSet_two]
  exact and_iff_right (by norm_num)

/-- A point $x \in X$ is a *multivalued periodic point of prime (minimal) period $k$* for
$T : X \to \mathrm{CB}(X)$ if $x \in T^k x$ ($k \ge 1$) and $x \notin T^m x$ for every
$1 \le m < k$. -/
def IsMultivaluedPrimePeriodicPt (T : X → Metric.ClosedBoundeds X) (k : ℕ) (x : X) : Prop :=
  IsMultivaluedPeriodicPt T k x ∧ ∀ m : ℕ, 1 ≤ m → m < k → ¬ IsMultivaluedPeriodicPt T m x

/-- Definitional unfolding of `IsMultivaluedPrimePeriodicPt`. -/
lemma isMultivaluedPrimePeriodicPt_def (T : X → Metric.ClosedBoundeds X) (k : ℕ) (x : X) :
    IsMultivaluedPrimePeriodicPt T k x =
      (IsMultivaluedPeriodicPt T k x ∧
        ∀ m : ℕ, 1 ≤ m → m < k → ¬ IsMultivaluedPeriodicPt T m x) :=
  rfl

/-- Characterization of `IsMultivaluedPrimePeriodicPt`. -/
@[grind =]
lemma isMultivaluedPrimePeriodicPt_iff {T : X → Metric.ClosedBoundeds X} {k : ℕ} {x : X} :
    IsMultivaluedPrimePeriodicPt T k x ↔
      IsMultivaluedPeriodicPt T k x ∧
        ∀ m : ℕ, 1 ≤ m → m < k → ¬ IsMultivaluedPeriodicPt T m x :=
  Iff.rfl

/-- Prime period $1$ coincides with being a multivalued fixed point $x \in T x$. -/
@[simp]
theorem isMultivaluedPrimePeriodicPt_one_iff {T : X → Metric.ClosedBoundeds X} {x : X} :
    IsMultivaluedPrimePeriodicPt T 1 x ↔ x ∈ T x := by
  rw [isMultivaluedPrimePeriodicPt_iff, isMultivaluedPeriodicPt_one_iff]
  exact and_iff_left fun m hm1 hmlt ↦ absurd (hm1.trans_lt hmlt) (lt_irrefl 1)

/-- Prime period $2$ means $x \in T^2 x$ ($\exists y \in T x,\; x \in T y$) together with
$x \notin T x$. -/
theorem isMultivaluedPrimePeriodicPt_two_iff {T : X → Metric.ClosedBoundeds X} {x : X} :
    IsMultivaluedPrimePeriodicPt T 2 x ↔ (∃ y ∈ T x, x ∈ T y) ∧ x ∉ T x := by
  rw [isMultivaluedPrimePeriodicPt_iff, isMultivaluedPeriodicPt_two_iff]
  refine and_congr_right' ⟨fun h ↦ ?_, fun h m hm1 hmlt ↦ ?_⟩
  · simpa only [isMultivaluedPeriodicPt_one_iff] using h 1 le_rfl (by norm_num)
  · have hm : m = 1 := by omega
    rwa [hm, isMultivaluedPeriodicPt_one_iff]

/-- Every multivalued periodic point of period $k$ is a multivalued periodic point of some prime
period $m \in \{1, \dots, k\}$. -/
theorem exists_isMultivaluedPrimePeriodicPt_le_of_isMultivaluedPeriodicPt
    {T : X → Metric.ClosedBoundeds X} {k : ℕ} {x : X} (hk : IsMultivaluedPeriodicPt T k x) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ k ∧ IsMultivaluedPrimePeriodicPt T m x := by
  classical
  have hex : ∃ m : ℕ, IsMultivaluedPeriodicPt T m x := ⟨k, hk⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, Nat.find_min' hex hk, Nat.find_spec hex,
    fun m _ hlt ↦ Nat.find_min hex hlt⟩

/-- Pointwise equivalence: $x$ has no multivalued periodic point of prime period $k \in [1, M]$ if
and only if $x$ has no multivalued periodic point of period $k \in [1, M]$. -/
theorem forall_not_isMultivaluedPrimePeriodicPt_iff {T : X → Metric.ClosedBoundeds X} {M : ℕ}
    {x : X} :
    (∀ k : ℕ, 1 ≤ k → k ≤ M → ¬ IsMultivaluedPrimePeriodicPt T k x) ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ M → ¬ IsMultivaluedPeriodicPt T k x := by
  refine ⟨fun h k hk1 hkM hper ↦ ?_, fun h k hk1 hkM hprime ↦ h k hk1 hkM hprime.1⟩
  obtain ⟨m, hm1, hmk, hmprime⟩ :=
    exists_isMultivaluedPrimePeriodicPt_le_of_isMultivaluedPeriodicPt hper
  exact h m hm1 (hmk.trans hkM) hmprime

/-- Global equivalence: $T$ admits no multivalued periodic points of prime period $k < n$
($k \ge 1$) if and only if $T$ admits no multivalued periodic points of period $k < n$
($k \ge 1$). -/
theorem forall_forall_not_isMultivaluedPrimePeriodicPt_lt_iff {T : X → Metric.ClosedBoundeds X}
    {n : ℕ} :
    (∀ k : ℕ, 1 ≤ k → k < n → ∀ z : X, ¬ IsMultivaluedPrimePeriodicPt T k z) ↔
      ∀ k : ℕ, 1 ≤ k → k < n → ∀ z : X, ¬ IsMultivaluedPeriodicPt T k z := by
  refine ⟨fun h k hk1 hkn z hper ↦ ?_, fun h k hk1 hkn z hprime ↦ h k hk1 hkn z hprime.1⟩
  obtain ⟨m, hm1, hmk, hmprime⟩ :=
    exists_isMultivaluedPrimePeriodicPt_le_of_isMultivaluedPeriodicPt hper
  exact h m hm1 (hmk.trans_lt hkn) z hmprime

/-- For `singletonMap f`, multivalued periodicity of period $k$ is equivalent to $1 \le k$ and
`Function.IsPeriodicPt f k x`. -/
@[simp]
theorem isMultivaluedPeriodicPt_singletonMap_iff [T1Space X] {f : X → X} {k : ℕ} {x : X} :
    IsMultivaluedPeriodicPt (singletonMap f) k x ↔ 1 ≤ k ∧ Function.IsPeriodicPt f k x := by
  simp only [isMultivaluedPeriodicPt_iff, multivaluedIterSet_singletonMap, Set.mem_singleton_iff,
    Function.IsPeriodicPt, Function.IsFixedPt, eq_comm]

/-- For `singletonMap f`, multivalued prime periodicity of period $k$ is equivalent to $1 \le k$
and `Function.minimalPeriod f x = k`. -/
@[simp]
theorem isMultivaluedPrimePeriodicPt_singletonMap_iff [T1Space X] {f : X → X} {k : ℕ} {x : X} :
    IsMultivaluedPrimePeriodicPt (singletonMap f) k x ↔ 1 ≤ k ∧ Function.minimalPeriod f x = k := by
  rw [isMultivaluedPrimePeriodicPt_iff, isMultivaluedPeriodicPt_singletonMap_iff]
  constructor
  · rintro ⟨⟨hk1, hper⟩, hmin⟩
    have hk0 : 0 < k := hk1
    have hmp_pos : 0 < Function.minimalPeriod f x := hper.minimalPeriod_pos hk0
    have hmp_le : Function.minimalPeriod f x ≤ k := hper.minimalPeriod_le hk0
    refine ⟨hk1, le_antisymm hmp_le ?_⟩
    by_contra! hlt
    exact hmin (Function.minimalPeriod f x) hmp_pos hlt
      ((isMultivaluedPeriodicPt_singletonMap_iff).mpr
        ⟨hmp_pos, Function.isPeriodicPt_minimalPeriod f x⟩)
  · rintro ⟨hk1, hmp_eq⟩
    refine ⟨⟨hk1, hmp_eq ▸ Function.isPeriodicPt_minimalPeriod f x⟩, fun m hm1 hlt hper ↦ ?_⟩
    obtain ⟨_, hper_m⟩ := isMultivaluedPeriodicPt_singletonMap_iff.mp hper
    have hle : Function.minimalPeriod f x ≤ m := hper_m.minimalPeriod_le hm1
    omega

/-- **Orbit-window distinctness**: along any Picard sequence $x_{m+1} \in T(x_m)$, if $T$ admits no
multivalued periodic points of prime period $k \in \{1, \dots, n - 1\}$, then $x_a \ne x_b$ whenever
$a < b < a + n$. -/
theorem orbit_ne_of_lt_of_forall_not_isMultivaluedPrimePeriodicPt
    {T : X → Metric.ClosedBoundeds X} {x : ℕ → X} {n : ℕ}
    (horb : ∀ m : ℕ, x (m + 1) ∈ T (x m))
    (hno : ∀ k : ℕ, 1 ≤ k → k < n → ∀ z : X, ¬ IsMultivaluedPrimePeriodicPt T k z)
    {a b : ℕ} (hab : a < b) (hbn : b < a + n) :
    x a ≠ x b := by
  intro heq
  have hno_per := forall_forall_not_isMultivaluedPrimePeriodicPt_lt_iff.mp hno
  let k : ℕ := b - a
  have hk1 : 1 ≤ k := by omega
  have hkn : k < n := by omega
  have habk : a + k = b := by omega
  have hmem : x a ∈ multivaluedIterSet T k (x a) := by
    have hstep := orbit_mem_multivaluedIterSet horb a k
    rwa [habk, ← heq] at hstep
  exact hno_per k hk1 hkn (x a) ⟨hk1, hmem⟩

/-- **Orbit-window injectivity**: along any Picard sequence $x_{m+1} \in T(x_m)$, if $T$ admits no
multivalued periodic points of prime period $k \in \{1, \dots, n - 1\}$, then every window
$(x_i, x_{i+1}, \dots, x_{i+n-1})$ of $n$ consecutive orbit points is injective. -/
theorem injective_orbit_window {T : X → Metric.ClosedBoundeds X} {x : ℕ → X} {n : ℕ}
    (horb : ∀ m : ℕ, x (m + 1) ∈ T (x m))
    (hno : ∀ k : ℕ, 1 ≤ k → k < n → ∀ z : X, ¬ IsMultivaluedPrimePeriodicPt T k z)
    (i : ℕ) :
    Function.Injective (fun j : Fin n ↦ x (i + j)) := by
  intro j₁ j₂ heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact orbit_ne_of_lt_of_forall_not_isMultivaluedPrimePeriodicPt horb hno
      (Nat.add_lt_add_left hlt i) (by omega) heq
  · exact orbit_ne_of_lt_of_forall_not_isMultivaluedPrimePeriodicPt horb hno
      (Nat.add_lt_add_left hgt i) (by omega) heq.symm

end MultivaluedDynamics

/-! ### Section 2 & Corollaries 2 and 4: Single-Valued Triangle-Perimeter and Banach Contractions -/

section SingleValuedPreliminaries

/-- A mapping $T : X \to X$ *contracts the perimeters of triangles with constant $\alpha$* if
$\alpha \in [0, 1)$ and
$d(Tx, Ty) + d(Ty, Tz) + d(Tx, Tz) \le \alpha (d(x, y) + d(y, z) + d(x, z))$ for all pairwise
distinct $x, y, z \in X$. -/
def ContractsTrianglePerimetersWith {X : Type*} [PseudoMetricSpace X] (α : ℝ) (T : X → X) :
    Prop :=
  0 ≤ α ∧ α < 1 ∧
    ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
      dist (T x) (T y) + dist (T y) (T z) + dist (T x) (T z) ≤
        α * (dist x y + dist y z + dist x z)

/-- Definitional unfolding of `ContractsTrianglePerimetersWith`. -/
lemma contractsTrianglePerimetersWith_def {X : Type*} [PseudoMetricSpace X] (α : ℝ) (T : X → X) :
    ContractsTrianglePerimetersWith α T =
      (0 ≤ α ∧ α < 1 ∧
        ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
          dist (T x) (T y) + dist (T y) (T z) + dist (T x) (T z) ≤
            α * (dist x y + dist y z + dist x z)) :=
  rfl

/-- Characterization of `ContractsTrianglePerimetersWith`. -/
@[grind =]
lemma contractsTrianglePerimetersWith_iff {X : Type*} [PseudoMetricSpace X] {α : ℝ} {T : X → X} :
    ContractsTrianglePerimetersWith α T ↔
      0 ≤ α ∧ α < 1 ∧
        ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
          dist (T x) (T y) + dist (T y) (T z) + dist (T x) (T z) ≤
            α * (dist x y + dist y z + dist x z) :=
  Iff.rfl

/-- Equivalence between `ContractsTrianglePerimetersWith` and
`IsTrianglePerimeterContractionWith`. -/
theorem contractsTrianglePerimetersWith_iff_isTrianglePerimeterContractionWith {X : Type*}
    [PseudoMetricSpace X] {α : ℝ} {T : X → X} :
    ContractsTrianglePerimetersWith α T ↔ IsTrianglePerimeterContractionWith α T := by
  rw [contractsTrianglePerimetersWith_iff, isTrianglePerimeterContractionWith_iff]
  simp only [trianglePerimeter_def]

/-- A mapping $T : X \to X$ *contracts the perimeters of triangles* if there exists
$\alpha \in [0, 1)$ satisfying `ContractsTrianglePerimetersWith α T`. -/
def ContractsTrianglePerimeters {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∃ α : ℝ, ContractsTrianglePerimetersWith α T

/-- Definitional unfolding of `ContractsTrianglePerimeters`. -/
lemma contractsTrianglePerimeters_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    ContractsTrianglePerimeters T = (∃ α : ℝ, ContractsTrianglePerimetersWith α T) :=
  rfl

/-- Characterization of `ContractsTrianglePerimeters`. -/
@[grind =]
lemma contractsTrianglePerimeters_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    ContractsTrianglePerimeters T ↔ ∃ α : ℝ, ContractsTrianglePerimetersWith α T :=
  Iff.rfl

/-- Equivalence between `ContractsTrianglePerimeters` and `IsTrianglePerimeterContraction`. -/
theorem contractsTrianglePerimeters_iff_isTrianglePerimeterContraction {X : Type*}
    [PseudoMetricSpace X] {T : X → X} :
    ContractsTrianglePerimeters T ↔ IsTrianglePerimeterContraction T := by
  rw [contractsTrianglePerimeters_iff, isTrianglePerimeterContraction_iff]
  exact exists_congr fun _ ↦ contractsTrianglePerimetersWith_iff_isTrianglePerimeterContractionWith

/-- A mapping $T : X \to X$ is a *contraction mapping with constant $\alpha$* if
$\alpha \in [0, 1)$ and $d(Tx, Ty) \le \alpha \, d(x, y)$ for all $x, y \in X$. -/
def IsContractionMappingWith {X : Type*} [PseudoMetricSpace X] (α : ℝ) (T : X → X) : Prop :=
  0 ≤ α ∧ α < 1 ∧ ∀ x y : X, dist (T x) (T y) ≤ α * dist x y

/-- Definitional unfolding of `IsContractionMappingWith`. -/
lemma isContractionMappingWith_def {X : Type*} [PseudoMetricSpace X] (α : ℝ) (T : X → X) :
    IsContractionMappingWith α T =
      (0 ≤ α ∧ α < 1 ∧ ∀ x y : X, dist (T x) (T y) ≤ α * dist x y) :=
  rfl

/-- Characterization of `IsContractionMappingWith`. -/
@[grind =]
lemma isContractionMappingWith_iff {X : Type*} [PseudoMetricSpace X] {α : ℝ} {T : X → X} :
    IsContractionMappingWith α T ↔
      0 ≤ α ∧ α < 1 ∧ ∀ x y : X, dist (T x) (T y) ≤ α * dist x y :=
  Iff.rfl

/-- A mapping $T : X \to X$ is a *contraction mapping* if there exists $\alpha \in [0, 1)$ such
that $d(Tx, Ty) \le \alpha \, d(x, y)$ for all $x, y \in X$. -/
def IsContractionMapping {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∃ α : ℝ, IsContractionMappingWith α T

/-- Definitional unfolding of `IsContractionMapping`. -/
lemma isContractionMapping_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    IsContractionMapping T = (∃ α : ℝ, IsContractionMappingWith α T) :=
  rfl

/-- Characterization of `IsContractionMapping`. -/
@[grind =]
lemma isContractionMapping_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsContractionMapping T ↔ ∃ α : ℝ, IsContractionMappingWith α T :=
  Iff.rfl

/-- Without the pairwise-distinctness hypothesis on $x, y, z$, the triangle-perimeter contraction
inequality is equivalent to the pointwise Lipschitz inequality $d(Tx, Ty) \le \alpha \, d(x, y)$. -/
theorem forall_perimeter_le_mul_iff_forall_dist_le_mul {X : Type*} [PseudoMetricSpace X]
    {α : ℝ} {T : X → X} :
    (∀ x y z : X,
        dist (T x) (T y) + dist (T y) (T z) + dist (T x) (T z) ≤
          α * (dist x y + dist y z + dist x z)) ↔
      ∀ x y : X, dist (T x) (T y) ≤ α * dist x y := by
  simpa only [trianglePerimeter_def] using
    (forall_trianglePerimeter_le_mul_iff_forall_dist_le_mul (X := X) (α := α) (T := T))

/-- Without the pairwise-distinctness requirement on $x, y, z$, contracting perimeters of triangles
becomes equivalent to being a Banach contraction mapping. -/
theorem exists_perimeter_le_mul_iff_isContractionMapping {X : Type*} [PseudoMetricSpace X]
    {T : X → X} :
    (∃ α : ℝ, 0 ≤ α ∧ α < 1 ∧
      ∀ x y z : X,
        dist (T x) (T y) + dist (T y) (T z) + dist (T x) (T z) ≤
          α * (dist x y + dist y z + dist x z)) ↔
      IsContractionMapping T := by
  rw [isContractionMapping_iff]
  refine exists_congr fun α ↦ ?_
  rw [isContractionMappingWith_iff, forall_perimeter_le_mul_iff_forall_dist_le_mul]

/-- Every contraction mapping contracts the perimeters of triangles. -/
theorem IsContractionMapping.contractsTrianglePerimeters {X : Type*} [PseudoMetricSpace X]
    {T : X → X} (hT : IsContractionMapping T) : ContractsTrianglePerimeters T := by
  obtain ⟨α, hα₀, hα₁, hlip⟩ := hT
  exact contractsTrianglePerimeters_iff_isTrianglePerimeterContraction.mpr
    ⟨α, IsTrianglePerimeterContractionWith.of_dist_le_mul hα₀ hα₁ hlip⟩

/-- Every mapping on a metric space that contracts the perimeters of triangles is continuous. -/
theorem continuous_of_contractsTrianglePerimeters {X : Type*} [MetricSpace X] {T : X → X}
    (hT : ContractsTrianglePerimeters T) : Continuous T :=
  (contractsTrianglePerimeters_iff_isTrianglePerimeterContraction.mp hT).continuous

/-- Petrov's fixed-point theorem on a complete metric space with $|X| > 3$: if $T : X \to X$
satisfies (i) $T(T(x)) \ne x$ whenever $T(x) \ne x$, and (ii) $T$ contracts the perimeters of
triangles, then $T$ admits a fixed point and has at most two fixed points. -/
theorem exists_fixedPt_and_card_le_two_of_contractsTrianglePerimeters {X : Type*}
    [MetricSpace X] [CompleteSpace X] (hcard : 3 < ENat.card X) {T : X → X}
    (hno2 : ∀ x : X, T x ≠ x → T (T x) ≠ x) (hT : ContractsTrianglePerimeters T) :
    (∃ x : X, Function.IsFixedPt T x) ∧
      (Function.fixedPoints T).encard ≤ 2 ∧
      (Function.fixedPoints T).ncard ≤ 2 := by
  have hne : Nonempty X := (ENat.card_pos_iff_nonempty X).mp (pos_of_gt hcard)
  have hT' : IsTrianglePerimeterContraction T :=
    contractsTrianglePerimeters_iff_isTrianglePerimeterContraction.mp hT
  have hper : ∀ z : X, Function.minimalPeriod T z ≠ 2 := fun z ↦
    Function.minimalPeriod_ne_two_iff.mpr fun hz2 ↦ by_contra fun hzne ↦ hno2 z hzne hz2
  exact ⟨hT'.exists_isFixedPt hper, hT'.encard_fixedPoints_le_two, hT'.ncard_fixedPoints_le_two⟩

/-- Fixed-point existence projection for mappings contracting perimeters of triangles on a complete
metric space with $|X| > 3$. -/
theorem exists_isFixedPt_of_contractsTrianglePerimeters {X : Type*} [MetricSpace X]
    [CompleteSpace X] (hcard : 3 < ENat.card X) {T : X → X}
    (hno2 : ∀ x : X, T x ≠ x → T (T x) ≠ x) (hT : ContractsTrianglePerimeters T) :
    ∃ x : X, Function.IsFixedPt T x :=
  (exists_fixedPt_and_card_le_two_of_contractsTrianglePerimeters hcard hno2 hT).1

/-- Extended-cardinality bound $|\mathrm{Fix}(T)| \le 2$ for mappings contracting perimeters of
triangles on a metric space. -/
theorem encard_fixedPoints_le_two_of_contractsTrianglePerimeters {X : Type*} [MetricSpace X]
    {T : X → X} (hT : ContractsTrianglePerimeters T) :
    (Function.fixedPoints T).encard ≤ 2 :=
  (contractsTrianglePerimeters_iff_isTrianglePerimeterContraction.mp hT).encard_fixedPoints_le_two

/-- Natural-number cardinality bound `(Function.fixedPoints T).ncard ≤ 2` for mappings contracting
perimeters of triangles on a metric space. -/
theorem ncard_fixedPoints_le_two_of_contractsTrianglePerimeters {X : Type*} [MetricSpace X]
    {T : X → X} (hT : ContractsTrianglePerimeters T) :
    (Function.fixedPoints T).ncard ≤ 2 :=
  (contractsTrianglePerimeters_iff_isTrianglePerimeterContraction.mp hT).ncard_fixedPoints_le_two

/-- Uniqueness of the limit fixed point when a Picard iteration sequence $x_n = T^{[n]}(x_0)$ of a
triangle-perimeter contraction converges to $x^*$ without hitting $x^*$ at any finite step. -/
theorem unique_fixedPt_of_tendsto_iterate_ne {X : Type*} [MetricSpace X] {T : X → X}
    (hT : ContractsTrianglePerimeters T) {x₀ xStar : X}
    (hlim : Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 xStar))
    (hne : ∀ n : ℕ, T^[n] x₀ ≠ xStar) :
    Function.IsFixedPt T xStar ∧ ∀ y : X, Function.IsFixedPt T y → y = xStar := by
  have hcont : Continuous T := continuous_of_contractsTrianglePerimeters hT
  have hfix : Function.IsFixedPt T xStar := isFixedPt_of_tendsto_iterate hlim hcont.continuousAt
  refine ⟨hfix, fun y hy ↦ ?_⟩
  by_contra hyx
  obtain ⟨α, hTα⟩ := contractsTrianglePerimeters_iff_isTrianglePerimeterContraction.mp hT
  have hpos : 0 < dist xStar y := dist_pos.mpr (Ne.symm hyx)
  have hev_ne : ∀ᶠ n : ℕ in atTop, y ≠ T^[n] x₀ := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (dist xStar y) hpos
    refine eventually_atTop.mpr ⟨N, fun n hn heq ↦ ?_⟩
    have hlt : dist y xStar < dist xStar y := heq ▸ hN n hn
    rw [dist_comm] at hlt
    exact lt_irrefl _ hlt
  have hev_le : ∀ᶠ n : ℕ in atTop,
      trianglePerimeter xStar y (T^[n + 1] x₀) ≤ α * trianglePerimeter xStar y (T^[n] x₀) := by
    filter_upwards [hev_ne] with n hyn
    have hb := hTα.bound (Ne.symm hyx) hyn (Ne.symm (hne n))
    rwa [hfix.eq, hy.eq, ← Function.iterate_succ_apply' T n x₀] at hb
  have htend_lhs : Tendsto (fun n ↦ trianglePerimeter xStar y (T^[n + 1] x₀)) atTop
      (𝓝 (2 * dist xStar y)) :=
    tendsto_trianglePerimeter_of_tendsto ((tendsto_add_atTop_iff_nat 1).mpr hlim)
  have htend_rhs : Tendsto (fun n ↦ α * trianglePerimeter xStar y (T^[n] x₀)) atTop
      (𝓝 (α * (2 * dist xStar y))) :=
    (tendsto_trianglePerimeter_of_tendsto hlim).const_mul α
  have h2 : 2 * dist xStar y ≤ α * (2 * dist xStar y) :=
    le_of_tendsto_of_tendsto htend_lhs htend_rhs hev_le
  nlinarith [hTα.alpha_lt_one]

/-- Uniqueness of the limit fixed point when a Picard iteration sequence $x_n = T^{[n]}(x_0)$ of a
triangle-perimeter contraction converges to $x^*$ and no finite iterate $T^{[n]}(x_0)$ is fixed. -/
theorem unique_fixedPt_of_tendsto_iterate_not_fixed {X : Type*} [MetricSpace X] {T : X → X}
    (hT : ContractsTrianglePerimeters T) {x₀ xStar : X}
    (hlim : Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 xStar))
    (hnotfix : ∀ n : ℕ, ¬ Function.IsFixedPt T (T^[n] x₀)) :
    Function.IsFixedPt T xStar ∧ ∀ y : X, Function.IsFixedPt T y → y = xStar := by
  have hfix : Function.IsFixedPt T xStar :=
    isFixedPt_of_tendsto_iterate hlim (continuous_of_contractsTrianglePerimeters hT).continuousAt
  exact unique_fixedPt_of_tendsto_iterate_ne hT hlim fun n heq ↦ hnotfix n (heq ▸ hfix)

/-- If a mapping $T : X \to X$ on a metric space contracts the perimeters of triangles and admits a
fixed point, then $T$ admits no periodic points of minimal (prime) period $2$. -/
theorem minimalPeriod_ne_two_of_contractsTrianglePerimeters_of_isFixedPt {X : Type*}
    [MetricSpace X] {T : X → X} (hT : ContractsTrianglePerimeters T) {z : X}
    (hz : Function.IsFixedPt T z) (x : X) :
    Function.minimalPeriod T x ≠ 2 := by
  intro h2
  obtain ⟨hx2, hx1⟩ := Function.minimalPeriod_eq_two_iff.mp h2
  let y : X := T x
  have hty : T y = x := hx2
  have hxy : x ≠ y := Ne.symm hx1
  have hyz : y ≠ z := fun heq ↦ hxy (by rw [← hty, heq, hz.eq])
  have hxz : x ≠ z := fun heq ↦ hx1 (heq ▸ hz.eq)
  obtain ⟨α, _, hα₁, hbound⟩ := hT
  have hle := hbound hxy hyz hxz
  have hperim : dist (T x) (T y) + dist (T y) (T z) + dist (T x) (T z) =
      dist x y + dist y z + dist x z := by
    change dist y (T y) + dist (T y) (T z) + dist y (T z) = dist x y + dist y z + dist x z
    rw [hty, hz.eq, dist_comm y x]
    ring
  rw [hperim] at hle
  have hpos : 0 < dist x y + dist y z + dist x z :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (dist_pos.mpr hxy) dist_nonneg) dist_nonneg
  nlinarith

/-- On a nonempty complete metric space, a mapping that contracts the perimeters of triangles has a
fixed point if and only if it has no periodic points of minimal (prime) period $2$. -/
theorem exists_isFixedPt_iff_forall_minimalPeriod_ne_two {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {T : X → X} (hT : ContractsTrianglePerimeters T) :
    (∃ z : X, Function.IsFixedPt T z) ↔ ∀ x : X, Function.minimalPeriod T x ≠ 2 :=
  ⟨fun ⟨_, hz⟩ x ↦ minimalPeriod_ne_two_of_contractsTrianglePerimeters_of_isFixedPt hT hz x,
   (contractsTrianglePerimeters_iff_isTrianglePerimeterContraction.mp hT).exists_isFixedPt⟩

/-- Specialization of `exists_isFixedPt_iff_forall_minimalPeriod_ne_two` to complete metric spaces
with $|X| > 3$. -/
theorem exists_isFixedPt_iff_forall_minimalPeriod_ne_two_of_three_lt_card {X : Type*}
    [MetricSpace X] [CompleteSpace X] (hcard : 3 < ENat.card X) {T : X → X}
    (hT : ContractsTrianglePerimeters T) :
    (∃ z : X, Function.IsFixedPt T z) ↔ ∀ x : X, Function.minimalPeriod T x ≠ 2 := by
  have : Nonempty X := (ENat.card_pos_iff_nonempty X).mp (pos_of_gt hcard)
  exact exists_isFixedPt_iff_forall_minimalPeriod_ne_two hT

/-- Nonnegativity of the contraction constant in `IsContractionMappingWith`. -/
theorem IsContractionMappingWith.alpha_nonneg {X : Type*} [PseudoMetricSpace X] {α : ℝ}
    {T : X → X} (hT : IsContractionMappingWith α T) : 0 ≤ α :=
  (isContractionMappingWith_iff.mp hT).1

/-- Convert `IsContractionMappingWith α T` on a metric space to Mathlib's `ContractingWith`. -/
theorem IsContractionMappingWith.contractingWith {X : Type*} [MetricSpace X] {α : ℝ} {T : X → X}
    (hT : IsContractionMappingWith α T) :
    ContractingWith ⟨α, hT.alpha_nonneg⟩ T :=
  ⟨NNReal.coe_lt_one.mp (isContractionMappingWith_iff.mp hT).2.1,
   LipschitzWith.of_dist_le_mul (isContractionMappingWith_iff.mp hT).2.2⟩

/-- Banach's contraction principle: a contraction mapping on a nonempty complete metric space has a
unique fixed point. -/
theorem existsUnique_isFixedPt_of_isContractionMapping {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {T : X → X} (hT : IsContractionMapping T) :
    ∃! x : X, Function.IsFixedPt T x := by
  obtain ⟨α, hTα⟩ := hT
  have hK := hTα.contractingWith
  exact ⟨hK.fixedPoint T, hK.fixedPoint_isFixedPt, fun y hy ↦ hK.fixedPoint_unique hy⟩

end SingleValuedPreliminaries

/-! ### Non-Vacuity and Sharpness Witnesses on $|X| > 3$ and $\mathrm{CB}(\mathbb{R})$ -/

section Witnesses

/-- Closed-bounded interval $[a, b] \in \mathrm{CB}(\mathbb{R})$ for $a \le b$. -/
def closedBoundedIcc {a b : ℝ} (hab : a ≤ b) : CB ℝ :=
  ⟨Set.Icc a b, Metric.isClosedBounded_Icc_real hab⟩

/-- Coercing `closedBoundedIcc hab` to `Set ℝ` yields `Set.Icc a b`. -/
@[simp]
lemma coe_closedBoundedIcc {a b : ℝ} (hab : a ≤ b) :
    (closedBoundedIcc hab : Set ℝ) = Set.Icc a b :=
  rfl

/-- Concrete non-singleton $\delta$-distance evaluation on $\mathrm{CB}(\mathbb{R})$:
$\delta([0, 1], [2, 4]) = 4$, strictly exceeding the Hausdorff distance $H([0, 1], [2, 4]) = 3$. -/
theorem supDist_closedBoundedIcc_zero_one_two_four :
    supDist (closedBoundedIcc (a := 0) (b := 1) (by norm_num))
      (closedBoundedIcc (a := 2) (b := 4) (by norm_num)) = 4 := by
  refine le_antisymm ?_ ?_
  · rw [supDist_le_iff]
    intro a ha b hb
    rw [← Metric.ClosedBoundeds.mem_coe, coe_closedBoundedIcc, Set.mem_Icc] at ha hb
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
  · have h0 : (0 : ℝ) ∈ closedBoundedIcc (a := 0) (b := 1) (by norm_num) := by
      change (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1; norm_num
    have h4 : (4 : ℝ) ∈ closedBoundedIcc (a := 2) (b := 4) (by norm_num) := by
      change (4 : ℝ) ∈ Set.Icc (2 : ℝ) 4; norm_num
    simpa [Real.dist_eq] using dist_le_supDist h0 h4

/-- Four-point unit equilateral discrete metric space $\{a, b, c, d\}$, satisfying
$|X| = 4 > 3$. -/
inductive EquilateralFourPoint : Type
  /-- First vertex $a$. -/
  | a
  /-- Second vertex $b$. -/
  | b
  /-- Third vertex $c$. -/
  | c
  /-- Fourth vertex $d$. -/
  | d
  deriving DecidableEq

/-- Explicit equivalence between `EquilateralFourPoint` and `Fin 4`. -/
def equilateralFourPointEquivFin : EquilateralFourPoint ≃ Fin 4 where
  toFun
    | .a => 0
    | .b => 1
    | .c => 2
    | .d => 3
  invFun
    | ⟨0, _⟩ => .a
    | ⟨1, _⟩ => .b
    | ⟨2, _⟩ => .c
    | ⟨3, _⟩ => .d
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Unit discrete equilateral metric on `EquilateralFourPoint`. -/
instance instMetricSpaceEquilateralFourPoint : MetricSpace EquilateralFourPoint where
  dist x y := if x = y then 0 else 1
  dist_self x := by simp
  dist_comm x y := by by_cases h : x = y <;> simp [h, eq_comm]
  dist_triangle x y z := by cases x <;> cases y <;> cases z <;> norm_num
  eq_of_dist_eq_zero {x y} h := by by_cases hxy : x = y <;> simp [hxy] at h ⊢

/-- Distance evaluation formula on `EquilateralFourPoint`. -/
@[simp]
lemma dist_equilateralFourPoint (x y : EquilateralFourPoint) :
    dist x y = if x = y then 0 else 1 :=
  rfl

/-- `EquilateralFourPoint` is complete (every Cauchy sequence is eventually constant). -/
instance instCompleteSpaceEquilateralFourPoint : CompleteSpace EquilateralFourPoint := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (1 / 2) (by norm_num)
  refine ⟨u N, tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_⟩
  have hlt := hN n hn N le_rfl
  rw [dist_equilateralFourPoint] at hlt
  split_ifs at hlt with heq
  · exact heq
  · norm_num at hlt

/-- `EquilateralFourPoint` has cardinality $4 > 3$, matching the standing cardinality assumption of
Section 2. -/
theorem three_lt_card_equilateralFourPoint : 3 < ENat.card EquilateralFourPoint := by
  rw [ENat.card_congr equilateralFourPointEquivFin, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin]
  norm_num

/-- Separating map on `EquilateralFourPoint` fixing $a$ and $b$ while sending $c, d \mapsto a$. -/
def equilateralFourTwoFixedMap : EquilateralFourPoint → EquilateralFourPoint
  | .a => .a
  | .b => .b
  | .c => .a
  | .d => .a

/-- `equilateralFourTwoFixedMap` contracts the perimeters of triangles with constant $2 / 3$, has
no period-$2$ non-fixed points, attains the sharp bound of two fixed points on a complete space with
$|X| > 3$, and is not a Banach contraction mapping. -/
theorem contractsTrianglePerimeters_and_not_contraction_equilateralFourTwoFixedMap :
    ContractsTrianglePerimeters equilateralFourTwoFixedMap ∧
      (∀ x : EquilateralFourPoint,
        equilateralFourTwoFixedMap x ≠ x →
          equilateralFourTwoFixedMap (equilateralFourTwoFixedMap x) ≠ x) ∧
      (Function.fixedPoints equilateralFourTwoFixedMap).ncard = 2 ∧
      ¬ IsContractionMapping equilateralFourTwoFixedMap := by
  refine ⟨⟨2 / 3, by norm_num, by norm_num, ?_⟩, ?_, ?_, ?_⟩
  · intro x y z hxy hyz hxz
    cases x <;> cases y <;> cases z <;>
      simp [equilateralFourTwoFixedMap, dist_equilateralFourPoint] at hxy hyz hxz ⊢ <;> norm_num
  · intro x hx
    cases x <;> simp [equilateralFourTwoFixedMap] at hx ⊢
  · have hfp : Function.fixedPoints equilateralFourTwoFixedMap = {.a, .b} := by
      ext x
      cases x <;> simp [Function.mem_fixedPoints, Function.IsFixedPt, equilateralFourTwoFixedMap]
    rw [hfp, Set.ncard_pair (by decide)]
  · rintro ⟨α, _, hα₁, hlip⟩
    have hab := hlip .a .b
    simp [equilateralFourTwoFixedMap, dist_equilateralFourPoint] at hab
    linarith

end Witnesses

end Papers.arxiv_2505_02063
