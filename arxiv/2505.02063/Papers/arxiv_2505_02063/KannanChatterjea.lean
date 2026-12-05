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

public import Papers.arxiv_2505_02063.Preliminaries

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Generalized Orbital Triangular Kannan and Chatterjea Contractions

This module formalizes Sections 5 and 6 (`main.tex` lines 487–758) of Emirhan Hacioğlu,
*Generalizations of Certain Classes of Single-Valued Mappings to Multivalued Cases*
(`arXiv:2505.02063v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_02063.IsGenOrbitalTriangularKannanContractionWith`,
  `Papers.arxiv_2505_02063.IsGenOrbitalTriangularKannanContraction`,
  `Papers.arxiv_2505_02063.IsMultivaluedGenOrbitalTriangularKannanContractionWith`,
  `Papers.arxiv_2505_02063.IsMultivaluedGenOrbitalTriangularKannanContraction`: single-valued
  and multivalued generalized orbital triangular Kannan contractions (`0 ≤ β < 2 / 3`), together
  with the rearranged inequality (`Remark 3`) and `singletonMap` equivalence.
- `Papers.arxiv_2505_02063.exists_isMultivaluedFixedPoint_of_genOrbitalTriangularKannan`,
  `Papers.arxiv_2505_02063.exists_isFixedPt_of_isGenOrbitalTriangularKannanContraction`:
  unconditional multivalued fixed-point theorem (`Theorem 4`) across the full range
  $\beta \in [0, 2/3)$ and single-valued fixed-point corollary (`Corollary 6`).
- `Papers.arxiv_2505_02063.IsGenOrbitalTriangularChatterjeaContractionWith`,
  `Papers.arxiv_2505_02063.IsGenOrbitalTriangularChatterjeaContraction`,
  `Papers.arxiv_2505_02063.IsMultivaluedGenOrbitalTriangularChatterjeaContractionWith`,
  `Papers.arxiv_2505_02063.IsMultivaluedGenOrbitalTriangularChatterjeaContraction`: single-valued
  and multivalued generalized orbital triangular Chatterjea contractions (`0 ≤ γ < 1 / 2`),
  together with the rearranged inequality (`Remark 4`) and `singletonMap` equivalence.
- `Papers.arxiv_2505_02063.exists_isMultivaluedFixedPoint_of_genOrbitalTriangularChatterjea`,
  `Papers.arxiv_2505_02063.exists_isFixedPt_of_isGenOrbitalTriangularChatterjeaContraction`:
  unconditional multivalued fixed-point theorem (`Theorem 5`) across the full range
  $\gamma \in [0, 1/2)$ and single-valued fixed-point corollary (`Corollary 7`).

## Source correspondence

- Section 5, Definitions 8–9 (`main.tex` lines 489–509):
  `IsGenOrbitalTriangularKannanContractionWith`, `IsGenOrbitalTriangularKannanContraction`,
  `IsMultivaluedGenOrbitalTriangularKannanContractionWith`,
  `IsMultivaluedGenOrbitalTriangularKannanContraction`, and `singletonMap` bridges.
- Section 5, Remark 3 (`main.tex` lines 511–518):
  `IsMultivaluedGenOrbitalTriangularKannanContractionWith.rearranged_bound`.
- Section 5, Theorem 4 & Corollary 6 (`main.tex` lines 520–631):
  `exists_isMultivaluedFixedPoint_of_genOrbitalTriangularKannan`,
  `exists_isFixedPt_of_isGenOrbitalTriangularKannanContraction`.
- Section 6, Definitions 10–11 (`main.tex` lines 635–656):
  `IsGenOrbitalTriangularChatterjeaContractionWith`, `IsGenOrbitalTriangularChatterjeaContraction`,
  `IsMultivaluedGenOrbitalTriangularChatterjeaContractionWith`,
  `IsMultivaluedGenOrbitalTriangularChatterjeaContraction`, and `singletonMap` bridges.
- Section 6, Remark 4 (`main.tex` lines 658–665):
  `IsMultivaluedGenOrbitalTriangularChatterjeaContractionWith.rearranged_bound`.
- Section 6, Theorem 5 & Corollary 7 (`main.tex` lines 667–758):
  `exists_isMultivaluedFixedPoint_of_genOrbitalTriangularChatterjea`,
  `exists_isFixedPt_of_isGenOrbitalTriangularChatterjeaContraction`.
-/

public section

open Bornology Filter Function Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2505_02063

section Helpers

private lemma supDistSet_singleton_singleton {X : Type*} [PseudoMetricSpace X] (a b : X) :
    supDistSet ({a} : Set X) ({b} : Set X) = dist a b := by
  rw [supDistSet_def, Set.image2_singleton_left, Set.image_singleton, csSup_singleton]

private lemma isBounded_multivaluedIterSet_two_singletonMap {X : Type*} [PseudoMetricSpace X]
    [T1Space X] (f : X → X) (x : X) :
    IsBounded (multivaluedIterSet (singletonMap f) 2 x) := by
  rw [multivaluedIterSet_singletonMap]; exact Bornology.isBounded_singleton

end Helpers

/-! ### Section 5: Generalized Orbital Triangular Kannan Contractions -/

section Kannan

/-- A single-valued mapping $T : X \to X$ is a *generalized orbital triangular Kannan contraction
with constant $\beta$* if $\beta \in [0, 2/3)$ and
$d(Tx, T^2 x) + d(T^2 x, Ty) + d(Ty, Tx) \le \beta (d(x, Tx) + d(y, Ty) + d(Tx, T^2 x))$
for all pairwise distinct $x, y, Tx \in X$. -/
def IsGenOrbitalTriangularKannanContractionWith {X : Type*} [PseudoMetricSpace X]
    (β : ℝ) (T : X → X) : Prop :=
  0 ≤ β ∧ β < 2 / 3 ∧
    ∀ ⦃x y : X⦄, x ≠ y → x ≠ T x → y ≠ T x →
      dist (T x) (T^[2] x) + dist (T^[2] x) (T y) + dist (T y) (T x) ≤
        β * (dist x (T x) + dist y (T y) + dist (T x) (T^[2] x))

/-- Definitional unfolding of `IsGenOrbitalTriangularKannanContractionWith`. -/
lemma isGenOrbitalTriangularKannanContractionWith_def {X : Type*} [PseudoMetricSpace X]
    (β : ℝ) (T : X → X) :
    IsGenOrbitalTriangularKannanContractionWith β T =
      (0 ≤ β ∧ β < 2 / 3 ∧
        ∀ ⦃x y : X⦄, x ≠ y → x ≠ T x → y ≠ T x →
          dist (T x) (T^[2] x) + dist (T^[2] x) (T y) + dist (T y) (T x) ≤
            β * (dist x (T x) + dist y (T y) + dist (T x) (T^[2] x))) :=
  propext ⟨fun h ↦ h, fun h ↦ h⟩

/-- Characterization of `IsGenOrbitalTriangularKannanContractionWith`. -/
@[grind =]
lemma isGenOrbitalTriangularKannanContractionWith_iff {X : Type*} [PseudoMetricSpace X]
    {β : ℝ} {T : X → X} :
    IsGenOrbitalTriangularKannanContractionWith β T ↔
      0 ≤ β ∧ β < 2 / 3 ∧
        ∀ ⦃x y : X⦄, x ≠ y → x ≠ T x → y ≠ T x →
          dist (T x) (T^[2] x) + dist (T^[2] x) (T y) + dist (T y) (T x) ≤
            β * (dist x (T x) + dist y (T y) + dist (T x) (T^[2] x)) :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- A single-valued mapping $T : X \to X$ is a *generalized orbital triangular Kannan contraction*
if there exists $\beta \in [0, 2/3)$ satisfying
`IsGenOrbitalTriangularKannanContractionWith β T`. -/
def IsGenOrbitalTriangularKannanContraction {X : Type*} [PseudoMetricSpace X]
    (T : X → X) : Prop :=
  ∃ β : ℝ, IsGenOrbitalTriangularKannanContractionWith β T

/-- Definitional unfolding of `IsGenOrbitalTriangularKannanContraction`. -/
lemma isGenOrbitalTriangularKannanContraction_def {X : Type*} [PseudoMetricSpace X]
    (T : X → X) :
    IsGenOrbitalTriangularKannanContraction T =
      (∃ β : ℝ, IsGenOrbitalTriangularKannanContractionWith β T) :=
  propext ⟨fun h ↦ h, fun h ↦ h⟩

/-- Characterization of `IsGenOrbitalTriangularKannanContraction`. -/
@[grind =]
lemma isGenOrbitalTriangularKannanContraction_iff {X : Type*} [PseudoMetricSpace X]
    {T : X → X} :
    IsGenOrbitalTriangularKannanContraction T ↔
      ∃ β : ℝ, IsGenOrbitalTriangularKannanContractionWith β T :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- A multivalued mapping $T : X \to \mathrm{CB}(X)$ is a *multivalued generalized orbital
triangular Kannan contraction with constant $\beta$* if $\beta \in [0, 2/3)$, every second iterate
$T^2 x$ is bounded, and
$\delta(Tx, T^2 x) + \delta(T^2 x, Ty) + \delta(Ty, Tx) \le
\beta (d(x, Tx) + d(y, Ty) + \delta(Tx, T^2 x))$
for all $x, y \in X$ with $x \ne y$, $x \notin Tx$, and $y \notin Tx$. -/
def IsMultivaluedGenOrbitalTriangularKannanContractionWith {X : Type*} [PseudoMetricSpace X]
    (β : ℝ) (T : X → Metric.ClosedBoundeds X) : Prop :=
  0 ≤ β ∧ β < 2 / 3 ∧ (∀ x : X, IsBounded (multivaluedIterSet T 2 x)) ∧
    ∀ ⦃x y : X⦄, x ≠ y → x ∉ T x → y ∉ T x →
      supDistSet (T x) (multivaluedIterSet T 2 x) +
        supDistSet (multivaluedIterSet T 2 x) (T y) + supDist (T y) (T x) ≤
        β * (ptDist x (T x) + ptDist y (T y) + supDistSet (T x) (multivaluedIterSet T 2 x))

/-- Definitional unfolding of `IsMultivaluedGenOrbitalTriangularKannanContractionWith`. -/
lemma isMultivaluedGenOrbitalTriangularKannanContractionWith_def {X : Type*} [PseudoMetricSpace X]
    (β : ℝ) (T : X → Metric.ClosedBoundeds X) :
    IsMultivaluedGenOrbitalTriangularKannanContractionWith β T =
      (0 ≤ β ∧ β < 2 / 3 ∧ (∀ x : X, IsBounded (multivaluedIterSet T 2 x)) ∧
        ∀ ⦃x y : X⦄, x ≠ y → x ∉ T x → y ∉ T x →
          supDistSet (T x) (multivaluedIterSet T 2 x) +
            supDistSet (multivaluedIterSet T 2 x) (T y) + supDist (T y) (T x) ≤
            β * (ptDist x (T x) + ptDist y (T y) + supDistSet (T x) (multivaluedIterSet T 2 x))) :=
  propext ⟨fun h ↦ h, fun h ↦ h⟩

/-- Characterization of `IsMultivaluedGenOrbitalTriangularKannanContractionWith`. -/
@[grind =]
lemma isMultivaluedGenOrbitalTriangularKannanContractionWith_iff {X : Type*} [PseudoMetricSpace X]
    {β : ℝ} {T : X → Metric.ClosedBoundeds X} :
    IsMultivaluedGenOrbitalTriangularKannanContractionWith β T ↔
      0 ≤ β ∧ β < 2 / 3 ∧ (∀ x : X, IsBounded (multivaluedIterSet T 2 x)) ∧
        ∀ ⦃x y : X⦄, x ≠ y → x ∉ T x → y ∉ T x →
          supDistSet (T x) (multivaluedIterSet T 2 x) +
            supDistSet (multivaluedIterSet T 2 x) (T y) + supDist (T y) (T x) ≤
            β * (ptDist x (T x) + ptDist y (T y) + supDistSet (T x) (multivaluedIterSet T 2 x)) :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- A multivalued mapping $T : X \to \mathrm{CB}(X)$ is a *multivalued generalized orbital
triangular Kannan contraction* if there exists $\beta \in [0, 2/3)$ satisfying
`IsMultivaluedGenOrbitalTriangularKannanContractionWith β T`. -/
def IsMultivaluedGenOrbitalTriangularKannanContraction {X : Type*} [PseudoMetricSpace X]
    (T : X → Metric.ClosedBoundeds X) : Prop :=
  ∃ β : ℝ, IsMultivaluedGenOrbitalTriangularKannanContractionWith β T

/-- Definitional unfolding of `IsMultivaluedGenOrbitalTriangularKannanContraction`. -/
lemma isMultivaluedGenOrbitalTriangularKannanContraction_def {X : Type*} [PseudoMetricSpace X]
    (T : X → Metric.ClosedBoundeds X) :
    IsMultivaluedGenOrbitalTriangularKannanContraction T =
      (∃ β : ℝ, IsMultivaluedGenOrbitalTriangularKannanContractionWith β T) :=
  propext ⟨fun h ↦ h, fun h ↦ h⟩

/-- Characterization of `IsMultivaluedGenOrbitalTriangularKannanContraction`. -/
@[grind =]
lemma isMultivaluedGenOrbitalTriangularKannanContraction_iff {X : Type*} [PseudoMetricSpace X]
    {T : X → Metric.ClosedBoundeds X} :
    IsMultivaluedGenOrbitalTriangularKannanContraction T ↔
      ∃ β : ℝ, IsMultivaluedGenOrbitalTriangularKannanContractionWith β T :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- Equivalence between multivalued and single-valued generalized orbital triangular Kannan
contractions with constant $\beta$ under `singletonMap`. -/
theorem isMultivaluedGenOrbitalTriangularKannanContractionWith_singletonMap_iff
    {X : Type*} [PseudoMetricSpace X] [T1Space X] {β : ℝ} {f : X → X} :
    IsMultivaluedGenOrbitalTriangularKannanContractionWith β (singletonMap f) ↔
      IsGenOrbitalTriangularKannanContractionWith β f := by
  rw [isMultivaluedGenOrbitalTriangularKannanContractionWith_iff,
    isGenOrbitalTriangularKannanContractionWith_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [and_iff_right (isBounded_multivaluedIterSet_two_singletonMap f)]
  refine forall₃_congr fun x y hxy ↦ ?_
  simp only [singletonMap_apply, Metric.ClosedBoundeds.mem_singleton,
    multivaluedIterSet_singletonMap, Metric.ClosedBoundeds.coe_singleton,
    supDistSet_singleton_singleton, supDist_singleton, ptDist_singleton]

/-- Equivalence between multivalued and single-valued generalized orbital triangular Kannan
contractions under `singletonMap`. -/
theorem isMultivaluedGenOrbitalTriangularKannanContraction_singletonMap_iff
    {X : Type*} [PseudoMetricSpace X] [T1Space X] {f : X → X} :
    IsMultivaluedGenOrbitalTriangularKannanContraction (singletonMap f) ↔
      IsGenOrbitalTriangularKannanContraction f :=
  exists_congr fun _ ↦ isMultivaluedGenOrbitalTriangularKannanContractionWith_singletonMap_iff

/-- **Remark 3**: every multivalued generalized orbital triangular Kannan contraction satisfies
$(1 - \beta) \delta(Tx, T^2 x) + \delta(T^2 x, Ty) + \delta(Ty, Tx) \le
\beta (d(x, Tx) + d(y, Ty))$ for all $x, y \in X$ with $x \ne y$, $x \notin Tx$, and
$y \notin Tx$. -/
theorem IsMultivaluedGenOrbitalTriangularKannanContractionWith.rearranged_bound
    {X : Type*} [PseudoMetricSpace X] {β : ℝ} {T : X → Metric.ClosedBoundeds X}
    (hT : IsMultivaluedGenOrbitalTriangularKannanContractionWith β T)
    {x y : X} (hxy : x ≠ y) (hx : x ∉ T x) (hy : y ∉ T x) :
    (1 - β) * supDistSet (T x) (multivaluedIterSet T 2 x) +
      supDistSet (multivaluedIterSet T 2 x) (T y) + supDist (T y) (T x) ≤
      β * (ptDist x (T x) + ptDist y (T y)) := by
  have h :=
    (isMultivaluedGenOrbitalTriangularKannanContractionWith_iff.mp hT).2.2.2 hxy hx hy
  linarith

/-- **Theorem 4** (`main.tex` lines 520–625): on a nonempty complete metric space $(X, d)$, every
multivalued generalized orbital triangular Kannan contraction $T : X \to \mathrm{CB}(X)$ with no
periodic points of prime period $2$ admits a multivalued fixed point. -/
theorem exists_isMultivaluedFixedPoint_of_genOrbitalTriangularKannan
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {T : X → Metric.ClosedBoundeds X}
    (hT : IsMultivaluedGenOrbitalTriangularKannanContraction T)
    (hno2 : ∀ x : X, ¬ IsMultivaluedPrimePeriodicPt T 2 x) :
    ∃ x : X, IsMultivaluedFixedPoint T x := by
  by_contra hnofix
  push Not at hnofix
  simp only [isMultivaluedFixedPoint_iff] at hnofix
  obtain ⟨β, hβ₀, hβ₂₃, hbdd2, hcontr⟩ := hT
  have hTβ : IsMultivaluedGenOrbitalTriangularKannanContractionWith β T :=
    ⟨hβ₀, hβ₂₃, hbdd2, hcontr⟩
  let x : ℕ → X := Nat.rec (Classical.arbitrary X) fun _ prev ↦ (T prev).nonempty.some
  have hstep : ∀ n : ℕ, x (n + 1) ∈ T (x n) := fun n ↦ (T (x n)).nonempty.some_mem
  have h1β : 0 < 1 - β := by linarith
  have h2_2β : 0 < 2 - 2 * β := by linarith
  let α : ℝ := β / (2 - 2 * β)
  have hα₀ : 0 ≤ α := div_nonneg hβ₀ h2_2β.le
  have hα₁ : α < 1 := (div_lt_one h2_2β).mpr (by linarith)
  have hstep_le : ∀ n : ℕ, dist (x (n + 1)) (x (n + 2)) ≤ α * dist (x n) (x (n + 1)) := by
    intro n
    have hne1 : x (n + 1) ≠ x n := fun heq ↦ hnofix (x n) (heq ▸ hstep n)
    have hnot_mem : x n ∉ T (x (n + 1)) := fun hmem ↦
      hno2 (x n) (isMultivaluedPrimePeriodicPt_two_iff.mpr
        ⟨⟨x (n + 1), hstep n, hmem⟩, hnofix (x n)⟩)
    have hrem := hTβ.rearranged_bound hne1 (hnofix (x (n + 1))) hnot_mem
    have h2mem : x (n + 3) ∈ multivaluedIterSet T 2 (x (n + 1)) := by
      simpa only [Nat.add_assoc] using orbit_mem_multivaluedIterSet hstep (n + 1) 2
    have hd1 : dist (x (n + 2)) (x (n + 3)) ≤
        supDistSet (T (x (n + 1))) (multivaluedIterSet T 2 (x (n + 1))) :=
      dist_le_supDistSet (hstep (n + 1)) h2mem (T (x (n + 1))).isBounded (hbdd2 (x (n + 1)))
    have hd2 : dist (x (n + 3)) (x (n + 1)) ≤
        supDistSet (multivaluedIterSet T 2 (x (n + 1))) (T (x n)) :=
      dist_le_supDistSet h2mem (hstep n) (hbdd2 (x (n + 1))) (T (x n)).isBounded
    have hd3 : dist (x (n + 1)) (x (n + 2)) ≤ supDist (T (x n)) (T (x (n + 1))) :=
      dist_le_supDist (hstep n) (hstep (n + 1))
    have htri : dist (x (n + 1)) (x (n + 2)) ≤
        dist (x (n + 2)) (x (n + 3)) + dist (x (n + 3)) (x (n + 1)) := by
      linarith [dist_triangle (x (n + 1)) (x (n + 3)) (x (n + 2)),
        dist_comm (x (n + 1)) (x (n + 3)), dist_comm (x (n + 3)) (x (n + 2))]
    have hp1 : ptDist (x (n + 1)) (T (x (n + 1))) ≤ dist (x (n + 1)) (x (n + 2)) :=
      ptDist_le_dist_of_mem (hstep (n + 1))
    have hp2 : ptDist (x n) (T (x n)) ≤ dist (x n) (x (n + 1)) := ptDist_le_dist_of_mem (hstep n)
    have hB_nonneg : 0 ≤ supDistSet (multivaluedIterSet T 2 (x (n + 1))) (T (x n)) :=
      supDistSet_nonneg (nonempty_multivaluedIterSet T 2 (x (n + 1))) (T (x n)).nonempty
        (hbdd2 (x (n + 1))) (T (x n)).isBounded
    have hmul1 := mul_le_mul_of_nonneg_left hd1 h1β.le
    have hmul2 := mul_le_mul_of_nonneg_left (add_le_add hp1 hp2) hβ₀
    dsimp only [α]
    rw [div_mul_eq_mul_div, le_div_iff₀ h2_2β]
    nlinarith
  have hgeom : ∀ n : ℕ, dist (x n) (x (n + 1)) ≤ dist (x 0) (x 1) * α ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      calc dist (x (n + 1)) (x (n + 2)) ≤ α * dist (x n) (x (n + 1)) := hstep_le n
        _ ≤ α * (dist (x 0) (x 1) * α ^ n) := mul_le_mul_of_nonneg_left ih hα₀
        _ = dist (x 0) (x 1) * α ^ (n + 1) := by ring
  obtain ⟨xStar, hlim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric α _ hα₁ hgeom)
  have hpos : 0 < ptDist xStar (T xStar) :=
    lt_of_le_of_ne (ptDist_nonneg xStar (T xStar))
      (Ne.symm fun h0 ↦ hnofix xStar (ptDist_eq_zero_iff.mp h0))
  have hN_not_mem : ∃ N : ℕ, ∀ n ≥ N, x n ∉ T xStar := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (ptDist xStar (T xStar)) hpos
    refine ⟨N, fun n hn hmem ↦ ?_⟩
    have hle : ptDist xStar (T xStar) ≤ dist xStar (x n) := ptDist_le_dist_of_mem hmem
    have hlt := hN n hn
    rw [dist_comm] at hlt
    linarith
  obtain ⟨N, hN_not_mem⟩ := hN_not_mem
  have hev_not_mem : ∀ᶠ n : ℕ in atTop, x n ∉ T xStar :=
    eventually_atTop.mpr ⟨N, hN_not_mem⟩
  have hev_ne : ∀ᶠ n : ℕ in atTop, xStar ≠ x n :=
    eventually_atTop.mpr ⟨N, fun n hn heq ↦
      hN_not_mem (n + 1) (by omega) (heq ▸ hstep n)⟩
  have hlim1 := (tendsto_add_atTop_iff_nat 1).mpr hlim
  have hd0 : Tendsto (fun n ↦ dist (x n) (x (n + 1))) atTop (𝓝 0) := by
    simpa only [dist_self] using hlim.dist hlim1
  have hp1 := (continuous_ptDist (T xStar)).tendsto xStar |>.comp hlim1
  have hev_le : ∀ᶠ n : ℕ in atTop,
      (2 - β) * ptDist (x (n + 1)) (T xStar) ≤
        β * (ptDist xStar (T xStar) + dist (x n) (x (n + 1))) := by
    filter_upwards [hev_ne, hev_not_mem] with n hne hnot
    have hrem := hTβ.rearranged_bound hne (hnofix xStar) hnot
    rw [supDist_comm (T (x n)) (T xStar)] at hrem
    have hB_nonneg : 0 ≤ supDistSet (multivaluedIterSet T 2 xStar) (T (x n)) :=
      supDistSet_nonneg (nonempty_multivaluedIterSet T 2 xStar) (T (x n)).nonempty
        (hbdd2 xStar) (T (x n)).isBounded
    have htri : supDist (T xStar) (T (x n)) ≤
        supDistSet (T xStar) (multivaluedIterSet T 2 xStar) +
          supDistSet (multivaluedIterSet T 2 xStar) (T (x n)) :=
      supDistSet_triangle (T xStar).nonempty (nonempty_multivaluedIterSet T 2 xStar)
        (T (x n)).nonempty (T xStar).isBounded (hbdd2 xStar) (T (x n)).isBounded
    have hpt : ptDist (x (n + 1)) (T xStar) ≤ supDist (T xStar) (T (x n)) := by
      rw [supDist_comm]; exact ptDist_le_supDist_of_mem (hstep n)
    have hp_xn : ptDist (x n) (T (x n)) ≤ dist (x n) (x (n + 1)) := ptDist_le_dist_of_mem (hstep n)
    have hmul1 := mul_le_mul_of_nonneg_left htri h1β.le
    have hmul2 := mul_le_mul_of_nonneg_left
      (add_le_add (le_rfl : ptDist xStar (T xStar) ≤ ptDist xStar (T xStar)) hp_xn) hβ₀
    nlinarith
  have hlim_ineq := le_of_tendsto_of_tendsto (hp1.const_mul (2 - β))
    (((tendsto_const_nhds (x := ptDist xStar (T xStar))).add hd0).const_mul β) hev_le
  have hzero : ptDist xStar (T xStar) = 0 := by nlinarith [ptDist_nonneg xStar (T xStar)]
  exact hnofix xStar (ptDist_eq_zero_iff.mp hzero)

/-- **Corollary 6**: on a nonempty complete metric space, every single-valued generalized
orbital triangular Kannan contraction without periodic points of prime period $2$ has a fixed
point. -/
theorem exists_isFixedPt_of_isGenOrbitalTriangularKannanContraction
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] {T : X → X}
    (hno2 : ∀ x : X, Function.minimalPeriod T x ≠ 2)
    (hT : IsGenOrbitalTriangularKannanContraction T) :
    ∃ x : X, Function.IsFixedPt T x := by
  have hmv := isMultivaluedGenOrbitalTriangularKannanContraction_singletonMap_iff.mpr hT
  have hmv_no2 : ∀ x : X, ¬ IsMultivaluedPrimePeriodicPt (singletonMap T) 2 x := fun x hper ↦
    hno2 x (isMultivaluedPrimePeriodicPt_singletonMap_iff.mp hper).2
  obtain ⟨xStar, hxStar⟩ := exists_isMultivaluedFixedPoint_of_genOrbitalTriangularKannan hmv hmv_no2
  exact ⟨xStar, isMultivaluedFixedPoint_singletonMap_iff.mp hxStar⟩

end Kannan

/-! ### Section 6: Generalized Orbital Triangular Chatterjea Contractions -/

section Chatterjea

/-- A single-valued mapping $T : X \to X$ is a *generalized orbital triangular Chatterjea
contraction with constant $\gamma$* if $\gamma \in [0, 1/2)$ and
$d(Tx, T^2 x) + d(T^2 x, Ty) + d(Ty, Tx) \le
\gamma (d(x, Ty) + d(y, Tx) + d(x, T^2 x) + d(y, T^2 x) + d(Tx, Ty))$
for all pairwise distinct $x, y, Tx \in X$. -/
def IsGenOrbitalTriangularChatterjeaContractionWith {X : Type*} [PseudoMetricSpace X]
    (γ : ℝ) (T : X → X) : Prop :=
  0 ≤ γ ∧ γ < 1 / 2 ∧
    ∀ ⦃x y : X⦄, x ≠ y → x ≠ T x → y ≠ T x →
      dist (T x) (T^[2] x) + dist (T^[2] x) (T y) + dist (T y) (T x) ≤
        γ * (dist x (T y) + dist y (T x) + dist x (T^[2] x) + dist y (T^[2] x) +
          dist (T x) (T y))

/-- Definitional unfolding of `IsGenOrbitalTriangularChatterjeaContractionWith`. -/
lemma isGenOrbitalTriangularChatterjeaContractionWith_def {X : Type*} [PseudoMetricSpace X]
    (γ : ℝ) (T : X → X) :
    IsGenOrbitalTriangularChatterjeaContractionWith γ T =
      (0 ≤ γ ∧ γ < 1 / 2 ∧
        ∀ ⦃x y : X⦄, x ≠ y → x ≠ T x → y ≠ T x →
          dist (T x) (T^[2] x) + dist (T^[2] x) (T y) + dist (T y) (T x) ≤
            γ * (dist x (T y) + dist y (T x) + dist x (T^[2] x) + dist y (T^[2] x) +
              dist (T x) (T y))) :=
  propext ⟨fun h ↦ h, fun h ↦ h⟩

/-- Characterization of `IsGenOrbitalTriangularChatterjeaContractionWith`. -/
@[grind =]
lemma isGenOrbitalTriangularChatterjeaContractionWith_iff {X : Type*} [PseudoMetricSpace X]
    {γ : ℝ} {T : X → X} :
    IsGenOrbitalTriangularChatterjeaContractionWith γ T ↔
      0 ≤ γ ∧ γ < 1 / 2 ∧
        ∀ ⦃x y : X⦄, x ≠ y → x ≠ T x → y ≠ T x →
          dist (T x) (T^[2] x) + dist (T^[2] x) (T y) + dist (T y) (T x) ≤
            γ * (dist x (T y) + dist y (T x) + dist x (T^[2] x) + dist y (T^[2] x) +
              dist (T x) (T y)) :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- A single-valued mapping $T : X \to X$ is a *generalized orbital triangular Chatterjea
contraction* if there exists $\gamma \in [0, 1/2)$ satisfying
`IsGenOrbitalTriangularChatterjeaContractionWith γ T`. -/
def IsGenOrbitalTriangularChatterjeaContraction {X : Type*} [PseudoMetricSpace X]
    (T : X → X) : Prop :=
  ∃ γ : ℝ, IsGenOrbitalTriangularChatterjeaContractionWith γ T

/-- Definitional unfolding of `IsGenOrbitalTriangularChatterjeaContraction`. -/
lemma isGenOrbitalTriangularChatterjeaContraction_def {X : Type*} [PseudoMetricSpace X]
    (T : X → X) :
    IsGenOrbitalTriangularChatterjeaContraction T =
      (∃ γ : ℝ, IsGenOrbitalTriangularChatterjeaContractionWith γ T) :=
  propext ⟨fun h ↦ h, fun h ↦ h⟩

/-- Characterization of `IsGenOrbitalTriangularChatterjeaContraction`. -/
@[grind =]
lemma isGenOrbitalTriangularChatterjeaContraction_iff {X : Type*} [PseudoMetricSpace X]
    {T : X → X} :
    IsGenOrbitalTriangularChatterjeaContraction T ↔
      ∃ γ : ℝ, IsGenOrbitalTriangularChatterjeaContractionWith γ T :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- A multivalued mapping $T : X \to \mathrm{CB}(X)$ is a *multivalued generalized orbital
triangular Chatterjea contraction with constant $\gamma$* if $\gamma \in [0, 1/2)$, every second
iterate $T^2 x$ is bounded, and
$\delta(Tx, T^2 x) + \delta(T^2 x, Ty) + \delta(Ty, Tx) \le
\gamma (d(x, Ty) + d(y, Tx) + d(x, T^2 x) + d(y, T^2 x) + \delta(Tx, Ty))$
for all $x, y \in X$ with $x \ne y$, $x \notin Tx$, and $y \notin Tx$. -/
def IsMultivaluedGenOrbitalTriangularChatterjeaContractionWith {X : Type*} [PseudoMetricSpace X]
    (γ : ℝ) (T : X → Metric.ClosedBoundeds X) : Prop :=
  0 ≤ γ ∧ γ < 1 / 2 ∧ (∀ x : X, IsBounded (multivaluedIterSet T 2 x)) ∧
    ∀ ⦃x y : X⦄, x ≠ y → x ∉ T x → y ∉ T x →
      supDistSet (T x) (multivaluedIterSet T 2 x) +
        supDistSet (multivaluedIterSet T 2 x) (T y) + supDist (T y) (T x) ≤
        γ * (ptDist x (T y) + ptDist y (T x) +
          Metric.infDist x (multivaluedIterSet T 2 x) +
          Metric.infDist y (multivaluedIterSet T 2 x) + supDist (T x) (T y))

/-- Definitional unfolding of `IsMultivaluedGenOrbitalTriangularChatterjeaContractionWith`. -/
lemma isMultivaluedGenOrbitalTriangularChatterjeaContractionWith_def
    {X : Type*} [PseudoMetricSpace X] (γ : ℝ) (T : X → Metric.ClosedBoundeds X) :
    IsMultivaluedGenOrbitalTriangularChatterjeaContractionWith γ T =
      (0 ≤ γ ∧ γ < 1 / 2 ∧ (∀ x : X, IsBounded (multivaluedIterSet T 2 x)) ∧
        ∀ ⦃x y : X⦄, x ≠ y → x ∉ T x → y ∉ T x →
          supDistSet (T x) (multivaluedIterSet T 2 x) +
            supDistSet (multivaluedIterSet T 2 x) (T y) + supDist (T y) (T x) ≤
            γ * (ptDist x (T y) + ptDist y (T x) +
              Metric.infDist x (multivaluedIterSet T 2 x) +
              Metric.infDist y (multivaluedIterSet T 2 x) + supDist (T x) (T y))) :=
  propext ⟨fun h ↦ h, fun h ↦ h⟩

/-- Characterization of `IsMultivaluedGenOrbitalTriangularChatterjeaContractionWith`. -/
@[grind =]
lemma isMultivaluedGenOrbitalTriangularChatterjeaContractionWith_iff
    {X : Type*} [PseudoMetricSpace X] {γ : ℝ} {T : X → Metric.ClosedBoundeds X} :
    IsMultivaluedGenOrbitalTriangularChatterjeaContractionWith γ T ↔
      0 ≤ γ ∧ γ < 1 / 2 ∧ (∀ x : X, IsBounded (multivaluedIterSet T 2 x)) ∧
        ∀ ⦃x y : X⦄, x ≠ y → x ∉ T x → y ∉ T x →
          supDistSet (T x) (multivaluedIterSet T 2 x) +
            supDistSet (multivaluedIterSet T 2 x) (T y) + supDist (T y) (T x) ≤
            γ * (ptDist x (T y) + ptDist y (T x) +
              Metric.infDist x (multivaluedIterSet T 2 x) +
              Metric.infDist y (multivaluedIterSet T 2 x) + supDist (T x) (T y)) :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- A multivalued mapping $T : X \to \mathrm{CB}(X)$ is a *multivalued generalized orbital
triangular Chatterjea contraction* if there exists $\gamma \in [0, 1/2)$ satisfying
`IsMultivaluedGenOrbitalTriangularChatterjeaContractionWith γ T`. -/
def IsMultivaluedGenOrbitalTriangularChatterjeaContraction {X : Type*} [PseudoMetricSpace X]
    (T : X → Metric.ClosedBoundeds X) : Prop :=
  ∃ γ : ℝ, IsMultivaluedGenOrbitalTriangularChatterjeaContractionWith γ T

/-- Definitional unfolding of `IsMultivaluedGenOrbitalTriangularChatterjeaContraction`. -/
lemma isMultivaluedGenOrbitalTriangularChatterjeaContraction_def
    {X : Type*} [PseudoMetricSpace X] (T : X → Metric.ClosedBoundeds X) :
    IsMultivaluedGenOrbitalTriangularChatterjeaContraction T =
      (∃ γ : ℝ, IsMultivaluedGenOrbitalTriangularChatterjeaContractionWith γ T) :=
  propext ⟨fun h ↦ h, fun h ↦ h⟩

/-- Characterization of `IsMultivaluedGenOrbitalTriangularChatterjeaContraction`. -/
@[grind =]
lemma isMultivaluedGenOrbitalTriangularChatterjeaContraction_iff
    {X : Type*} [PseudoMetricSpace X] {T : X → Metric.ClosedBoundeds X} :
    IsMultivaluedGenOrbitalTriangularChatterjeaContraction T ↔
      ∃ γ : ℝ, IsMultivaluedGenOrbitalTriangularChatterjeaContractionWith γ T :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- Equivalence between multivalued and single-valued generalized orbital triangular Chatterjea
contractions with constant $\gamma$ under `singletonMap`. -/
theorem isMultivaluedGenOrbitalTriangularChatterjeaContractionWith_singletonMap_iff
    {X : Type*} [PseudoMetricSpace X] [T1Space X] {γ : ℝ} {f : X → X} :
    IsMultivaluedGenOrbitalTriangularChatterjeaContractionWith γ (singletonMap f) ↔
      IsGenOrbitalTriangularChatterjeaContractionWith γ f := by
  rw [isMultivaluedGenOrbitalTriangularChatterjeaContractionWith_iff,
    isGenOrbitalTriangularChatterjeaContractionWith_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [and_iff_right (isBounded_multivaluedIterSet_two_singletonMap f)]
  refine forall₃_congr fun x y hxy ↦ ?_
  simp only [singletonMap_apply, Metric.ClosedBoundeds.mem_singleton,
    multivaluedIterSet_singletonMap, Metric.ClosedBoundeds.coe_singleton,
    supDistSet_singleton_singleton, supDist_singleton, ptDist_singleton, Metric.infDist_singleton]

/-- Equivalence between multivalued and single-valued generalized orbital triangular Chatterjea
contractions under `singletonMap`. -/
theorem isMultivaluedGenOrbitalTriangularChatterjeaContraction_singletonMap_iff
    {X : Type*} [PseudoMetricSpace X] [T1Space X] {f : X → X} :
    IsMultivaluedGenOrbitalTriangularChatterjeaContraction (singletonMap f) ↔
      IsGenOrbitalTriangularChatterjeaContraction f :=
  exists_congr fun _ ↦ isMultivaluedGenOrbitalTriangularChatterjeaContractionWith_singletonMap_iff

/-- **Remark 4**: every multivalued generalized orbital triangular Chatterjea contraction
satisfies $\delta(Tx, T^2 x) + \delta(T^2 x, Ty) + (1 - \gamma) \delta(Ty, Tx) \le
\gamma (d(x, Ty) + d(y, Tx) + d(x, T^2 x) + d(y, T^2 x))$ for all $x, y \in X$ with $x \ne y$,
$x \notin Tx$, and $y \notin Tx$. -/
theorem IsMultivaluedGenOrbitalTriangularChatterjeaContractionWith.rearranged_bound
    {X : Type*} [PseudoMetricSpace X] {γ : ℝ} {T : X → Metric.ClosedBoundeds X}
    (hT : IsMultivaluedGenOrbitalTriangularChatterjeaContractionWith γ T)
    {x y : X} (hxy : x ≠ y) (hx : x ∉ T x) (hy : y ∉ T x) :
    supDistSet (T x) (multivaluedIterSet T 2 x) +
      supDistSet (multivaluedIterSet T 2 x) (T y) + (1 - γ) * supDist (T y) (T x) ≤
      γ * (ptDist x (T y) + ptDist y (T x) +
        Metric.infDist x (multivaluedIterSet T 2 x) +
        Metric.infDist y (multivaluedIterSet T 2 x)) := by
  have h :=
    (isMultivaluedGenOrbitalTriangularChatterjeaContractionWith_iff.mp hT).2.2.2 hxy hx hy
  rw [supDist_comm (T x) (T y)] at h
  linarith

private lemma exists_isMultivaluedFixedPoint_of_tendsto_orbit_genOrbitalTriangularChatterjea
    {X : Type*} [MetricSpace X] {γ : ℝ} {T : X → Metric.ClosedBoundeds X}
    (hTγ : IsMultivaluedGenOrbitalTriangularChatterjeaContractionWith γ T)
    {x : ℕ → X} (hstep : ∀ n : ℕ, x (n + 1) ∈ T (x n))
    {xStar : X} (hlim : Tendsto x atTop (𝓝 xStar)) :
    ∃ x : X, IsMultivaluedFixedPoint T x := by
  by_cases hfix : xStar ∈ T xStar
  · exact ⟨xStar, isMultivaluedFixedPoint_iff.mpr hfix⟩
  · have ⟨hγ₀, hγ₁₂, hbdd2, _⟩ := hTγ
    have h1γ : 0 < 1 - γ := by linarith
    have hpos : 0 < ptDist xStar (T xStar) :=
      lt_of_le_of_ne (ptDist_nonneg xStar (T xStar))
        (Ne.symm fun h0 ↦ hfix (ptDist_eq_zero_iff.mp h0))
    have hN_not_mem : ∃ N : ℕ, ∀ n ≥ N, x n ∉ T xStar := by
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (ptDist xStar (T xStar)) hpos
      refine ⟨N, fun n hn hmem ↦ ?_⟩
      have hle : ptDist xStar (T xStar) ≤ dist xStar (x n) := ptDist_le_dist_of_mem hmem
      have hlt := hN n hn
      rw [dist_comm] at hlt
      linarith
    obtain ⟨N, hN_not_mem⟩ := hN_not_mem
    have hev_not_mem : ∀ᶠ n : ℕ in atTop, x n ∉ T xStar :=
      eventually_atTop.mpr ⟨N, hN_not_mem⟩
    have hev_ne : ∀ᶠ n : ℕ in atTop, xStar ≠ x n :=
      eventually_atTop.mpr ⟨N, fun n hn heq ↦
        hN_not_mem (n + 1) (by omega) (heq ▸ hstep n)⟩
    have hlim1 := (tendsto_add_atTop_iff_nat 1).mpr hlim
    have hdStar1 : Tendsto (fun n ↦ dist xStar (x (n + 1))) atTop (𝓝 0) := by
      simpa only [dist_self] using (tendsto_const_nhds (x := xStar)).dist hlim1
    have hd0Star : Tendsto (fun n ↦ dist (x n) xStar) atTop (𝓝 0) := by
      simpa only [dist_self] using hlim.dist (tendsto_const_nhds (x := xStar))
    have hp1 := (continuous_ptDist (T xStar)).tendsto xStar |>.comp hlim1
    have hinf2_lim : Tendsto (fun n ↦ Metric.infDist (x (n + 1)) (multivaluedIterSet T 2 xStar))
        atTop (𝓝 (Metric.infDist xStar (multivaluedIterSet T 2 xStar))) :=
      (Metric.continuous_infDist_pt (multivaluedIterSet T 2 xStar)).tendsto xStar |>.comp hlim1
    have hev_le : ∀ᶠ n : ℕ in atTop,
        supDistSet (T xStar) (multivaluedIterSet T 2 xStar) +
          Metric.infDist (x (n + 1)) (multivaluedIterSet T 2 xStar) +
          (1 - γ) * ptDist (x (n + 1)) (T xStar) ≤
        γ * (dist xStar (x (n + 1)) + (ptDist xStar (T xStar) + dist (x n) xStar) +
          Metric.infDist xStar (multivaluedIterSet T 2 xStar) +
          (dist (x n) xStar + Metric.infDist xStar (multivaluedIterSet T 2 xStar))) := by
      filter_upwards [hev_ne, hev_not_mem] with n hne hnot
      have hrem := hTγ.rearranged_bound hne hfix hnot
      rw [supDist_comm (T (x n)) (T xStar)] at hrem
      have h2le : Metric.infDist (x (n + 1)) (multivaluedIterSet T 2 xStar) ≤
          supDistSet (multivaluedIterSet T 2 xStar) (T (x n)) := by
        rw [supDistSet_comm]
        exact infDist_le_supDistSet_of_mem (hstep n) (nonempty_multivaluedIterSet T 2 xStar)
          (T (x n)).isBounded (hbdd2 xStar)
      have hc : ptDist (x (n + 1)) (T xStar) ≤ supDist (T xStar) (T (x n)) := by
        rw [supDist_comm]; exact ptDist_le_supDist_of_mem (hstep n)
      have hq1 : ptDist xStar (T (x n)) ≤ dist xStar (x (n + 1)) :=
        ptDist_le_dist_of_mem (hstep n)
      have hq2 : ptDist (x n) (T xStar) ≤ ptDist xStar (T xStar) + dist (x n) xStar :=
        Metric.infDist_le_infDist_add_dist
      have hq4 : Metric.infDist (x n) (multivaluedIterSet T 2 xStar) ≤
          dist (x n) xStar + Metric.infDist xStar (multivaluedIterSet T 2 xStar) :=
        Metric.infDist_le_infDist_add_dist.trans_eq (add_comm _ _)
      have hmul1 := mul_le_mul_of_nonneg_left hc h1γ.le
      have hmul2 := mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (add_le_add hq1 hq2)
          (le_rfl : Metric.infDist xStar (multivaluedIterSet T 2 xStar) ≤
            Metric.infDist xStar (multivaluedIterSet T 2 xStar))) hq4) hγ₀
      linarith
    have hlim_ineq := le_of_tendsto_of_tendsto
      (((tendsto_const_nhds (x := supDistSet (T xStar) (multivaluedIterSet T 2 xStar))).add
        hinf2_lim).add (hp1.const_mul (1 - γ)))
      ((((hdStar1.add ((tendsto_const_nhds (x := ptDist xStar (T xStar))).add hd0Star)).add
        (tendsto_const_nhds (x := Metric.infDist xStar (multivaluedIterSet T 2 xStar)))).add
        (hd0Star.add
          (tendsto_const_nhds
            (x := Metric.infDist xStar (multivaluedIterSet T 2 xStar))))).const_mul γ)
      hev_le
    have hs2_nonneg : 0 ≤ supDistSet (T xStar) (multivaluedIterSet T 2 xStar) :=
      supDistSet_nonneg (T xStar).nonempty (nonempty_multivaluedIterSet T 2 xStar)
        (T xStar).isBounded (hbdd2 xStar)
    have hinf2_nonneg : 0 ≤ Metric.infDist xStar (multivaluedIterSet T 2 xStar) :=
      Metric.infDist_nonneg
    have hpt_nonneg : 0 ≤ ptDist xStar (T xStar) := ptDist_nonneg xStar (T xStar)
    have hzero : ptDist xStar (T xStar) = 0 := by nlinarith
    exact ⟨xStar, isMultivaluedFixedPoint_iff.mpr (ptDist_eq_zero_iff.mp hzero)⟩

/-- **Theorem 5** (`main.tex` lines 667–752): on a nonempty complete metric space $(X, d)$, every
multivalued generalized orbital triangular Chatterjea contraction $T : X \to \mathrm{CB}(X)$ with no
periodic points of prime period $2$ admits a multivalued fixed point. -/
theorem exists_isMultivaluedFixedPoint_of_genOrbitalTriangularChatterjea
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {T : X → Metric.ClosedBoundeds X}
    (hT : IsMultivaluedGenOrbitalTriangularChatterjeaContraction T)
    (hno2 : ∀ x : X, ¬ IsMultivaluedPrimePeriodicPt T 2 x) :
    ∃ x : X, IsMultivaluedFixedPoint T x := by
  by_contra hnofix
  push Not at hnofix
  simp only [isMultivaluedFixedPoint_iff] at hnofix
  obtain ⟨γ, hγ₀, hγ₁₂, hbdd2, hcontr⟩ := hT
  have hTγ : IsMultivaluedGenOrbitalTriangularChatterjeaContractionWith γ T :=
    ⟨hγ₀, hγ₁₂, hbdd2, hcontr⟩
  let x : ℕ → X := Nat.rec (Classical.arbitrary X) fun _ prev ↦ (T prev).nonempty.some
  have hstep : ∀ n : ℕ, x (n + 1) ∈ T (x n) := fun n ↦ (T (x n)).nonempty.some_mem
  have h1γ : 0 < 1 - γ := by linarith
  have h1_2γ : 0 < 1 - 2 * γ := by linarith
  let a : ℕ → ℝ := fun n ↦ dist (x n) (x (n + 1))
  let b : ℕ → ℝ := fun n ↦ dist (x n) (x (n + 2))
  have hstep_bound : ∀ n : ℕ,
      a (n + 2) + (1 - 2 * γ) * b (n + 1) + (1 - γ) * a (n + 1) ≤ γ * a n + γ * b n := by
    intro n
    have hne1 : x (n + 1) ≠ x n := fun heq ↦ hnofix (x n) (heq ▸ hstep n)
    have hnot_mem : x n ∉ T (x (n + 1)) := fun hmem ↦
      hno2 (x n) (isMultivaluedPrimePeriodicPt_two_iff.mpr
        ⟨⟨x (n + 1), hstep n, hmem⟩, hnofix (x n)⟩)
    have hrem := hTγ.rearranged_bound hne1 (hnofix (x (n + 1))) hnot_mem
    have h2mem : x (n + 3) ∈ multivaluedIterSet T 2 (x (n + 1)) := by
      simpa only [Nat.add_assoc] using orbit_mem_multivaluedIterSet hstep (n + 1) 2
    have hd1 : a (n + 2) ≤
        supDistSet (T (x (n + 1))) (multivaluedIterSet T 2 (x (n + 1))) :=
      dist_le_supDistSet (hstep (n + 1)) h2mem (T (x (n + 1))).isBounded (hbdd2 (x (n + 1)))
    have hd2 : b (n + 1) ≤
        supDistSet (multivaluedIterSet T 2 (x (n + 1))) (T (x n)) := by
      dsimp only [b]
      rw [dist_comm]
      exact dist_le_supDistSet h2mem (hstep n) (hbdd2 (x (n + 1))) (T (x n)).isBounded
    have hd3 : a (n + 1) ≤ supDist (T (x n)) (T (x (n + 1))) :=
      dist_le_supDist (hstep n) (hstep (n + 1))
    have hp1 : ptDist (x (n + 1)) (T (x n)) ≤ 0 := by
      have h := ptDist_le_dist_of_mem (x := x (n + 1)) (hstep n); rwa [dist_self] at h
    have hp2 : ptDist (x n) (T (x (n + 1))) ≤ b n :=
      ptDist_le_dist_of_mem (hstep (n + 1))
    have hp3 : Metric.infDist (x (n + 1)) (multivaluedIterSet T 2 (x (n + 1))) ≤ b (n + 1) :=
      Metric.infDist_le_dist_of_mem h2mem
    have hp4 : Metric.infDist (x n) (multivaluedIterSet T 2 (x (n + 1))) ≤ a n + b (n + 1) :=
      (Metric.infDist_le_dist_of_mem h2mem).trans (dist_triangle _ _ _)
    have hmul1 := mul_le_mul_of_nonneg_left hd3 h1γ.le
    have hmul2 := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (add_le_add hp1 hp2) hp3) hp4) hγ₀
    linarith
  let c : ℝ := max 0 (3 * γ - 1)
  have hc0 : 0 ≤ c := le_max_left 0 _
  have hc1 : 3 * γ - 1 ≤ c := le_max_right 0 _
  let κ : ℝ := 2 - 2 * γ - 2 * c
  have hκ_pos : 0 < κ := by
    rcases le_total (3 * γ - 1) 0 with hle | hgt
    · have : c = 0 := max_eq_left hle
      dsimp only [κ]; linarith
    · have : c = 3 * γ - 1 := max_eq_right hgt
      dsimp only [κ]; linarith
  have hcoeff_pos : 0 ≤ 2 - γ - c := by
    rcases le_total (3 * γ - 1) 0 with hle | hgt
    · have : c = 0 := max_eq_left hle
      linarith
    · have : c = 3 * γ - 1 := max_eq_right hgt
      linarith
  let W : ℕ → ℝ := fun N ↦
    a (N + 1) + (2 - γ - c) * a N + (1 - 2 * γ) * b N + κ * ∑ k ∈ Finset.range N, a k
  have hW_step : ∀ m : ℕ, W (m + 2) ≤ W (m + 1) := by
    intro m
    have hs := hstep_bound (m + 1)
    have hb_tri : b (m + 1) ≤ a (m + 1) + a (m + 2) := dist_triangle _ _ _
    have hcb1 : c * b (m + 1) ≤ c * (a (m + 1) + a (m + 2)) :=
      mul_le_mul_of_nonneg_left hb_tri hc0
    have hcb2 : (3 * γ - 1) * b (m + 1) ≤ c * b (m + 1) :=
      mul_le_mul_of_nonneg_right hc1 dist_nonneg
    dsimp only [W, κ]
    rw [Finset.sum_range_succ]
    linarith
  have hW_le : ∀ N : ℕ, W (N + 1) ≤ W 1 := by
    intro N
    induction N with
    | zero => exact le_rfl
    | succ m ih => exact (hW_step m).trans ih
  have hsum_le : ∀ N : ℕ, ∑ k ∈ Finset.range N, dist (x k) (x (k + 1)) ≤ W 1 / κ := by
    intro N
    rw [le_div_iff₀ hκ_pos]
    have h1 : ∑ k ∈ Finset.range N, a k ≤ ∑ k ∈ Finset.range (N + 1), a k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ N))
        fun _ _ _ ↦ dist_nonneg
    have h2 : κ * ∑ k ∈ Finset.range (N + 1), a k ≤ W (N + 1) := by
      dsimp only [W]
      have ha_nn : 0 ≤ a (N + 2) := dist_nonneg
      have ha1_nn : 0 ≤ (2 - γ - c) * a (N + 1) := mul_nonneg hcoeff_pos dist_nonneg
      have hb_nn : 0 ≤ (1 - 2 * γ) * b (N + 1) := mul_nonneg h1_2γ.le dist_nonneg
      linarith
    have h3 : κ * ∑ k ∈ Finset.range N, a k ≤ κ * ∑ k ∈ Finset.range (N + 1), a k :=
      mul_le_mul_of_nonneg_left h1 hκ_pos.le
    exact (mul_comm _ κ).trans_le (h3.trans (h2.trans (hW_le N)))
  have hcauchy : CauchySeq x :=
    cauchySeq_of_summable_dist (summable_of_sum_range_le (fun _ ↦ dist_nonneg) hsum_le)
  obtain ⟨xStar, hlim⟩ := cauchySeq_tendsto_of_complete hcauchy
  obtain ⟨z, hz⟩ := exists_isMultivaluedFixedPoint_of_tendsto_orbit_genOrbitalTriangularChatterjea
    hTγ hstep hlim
  exact hnofix z (isMultivaluedFixedPoint_iff.mp hz)

/-- **Corollary 7**: on a nonempty complete metric space, every single-valued generalized
orbital triangular Chatterjea contraction without periodic points of prime period $2$ has a fixed
point. -/
theorem exists_isFixedPt_of_isGenOrbitalTriangularChatterjeaContraction
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] {T : X → X}
    (hno2 : ∀ x : X, Function.minimalPeriod T x ≠ 2)
    (hT : IsGenOrbitalTriangularChatterjeaContraction T) :
    ∃ x : X, Function.IsFixedPt T x := by
  have hmv := isMultivaluedGenOrbitalTriangularChatterjeaContraction_singletonMap_iff.mpr hT
  have hmv_no2 : ∀ x : X, ¬ IsMultivaluedPrimePeriodicPt (singletonMap T) 2 x := fun x hper ↦
    hno2 x (isMultivaluedPrimePeriodicPt_singletonMap_iff.mp hper).2
  obtain ⟨xStar, hxStar⟩ :=
    exists_isMultivaluedFixedPoint_of_genOrbitalTriangularChatterjea hmv hmv_no2
  exact ⟨xStar, isMultivaluedFixedPoint_singletonMap_iff.mp hxStar⟩

end Chatterjea

end Papers.arxiv_2505_02063
