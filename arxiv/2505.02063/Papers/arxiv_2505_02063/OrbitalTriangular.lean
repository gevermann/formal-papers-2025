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

/-!
# Generalized Orbital Triangular Contractions

This module formalizes Section 4 (`Generalized Orbital Triangular Contractions`, lines 407–485) of
Emirhan Hacioğlu, *Generalizations of Certain Classes of Single-Valued Mappings to Multivalued
Cases* (`arXiv:2505.02063v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_02063.IsGenOrbitalTriangularContractionWith`,
  `Papers.arxiv_2505_02063.IsGenOrbitalTriangularContraction`: Popescu's single-valued generalized
  orbital triangular contractions (Definition 6).
- `Papers.arxiv_2505_02063.IsMultivaluedGenOrbitalTriangularContractionWith`,
  `Papers.arxiv_2505_02063.IsMultivaluedGenOrbitalTriangularContraction`,
  `Papers.arxiv_2505_02063.IsGenOrbitalTriangularContractionWith.singletonMap`: multivalued
  generalized orbital triangular contractions on $\mathrm{CB}(X)$ with boundedness guard on
  $T^2 x$ and singleton-map compatibility (Definition 7).
- `Papers.arxiv_2505_02063.exists_isMultivaluedFixedPoint_of_genOrbitalTriangular`: unconditional
  multivalued fixed-point existence theorem on nonempty complete metric spaces without periodic
  points of prime period $2$ across the full range $\alpha \in [0, 1)$ (Theorem 3).
- `Papers.arxiv_2505_02063.existsUnique_isFixedPt_of_isGenOrbitalTriangularContraction`: Popescu's
  existence and uniqueness theorem for single-valued generalized orbital triangular contractions
  without periodic points of prime period $2$ (Corollary 5).

## Source correspondence

- Section 4, Definition 6 (`main.tex` lines 409–418): `IsGenOrbitalTriangularContractionWith`,
  `IsGenOrbitalTriangularContraction`.
- Section 4, Definition 7 (`main.tex` lines 420–429):
  `IsMultivaluedGenOrbitalTriangularContractionWith`,
  `IsMultivaluedGenOrbitalTriangularContraction`,
  `IsGenOrbitalTriangularContractionWith.singletonMap`.
- Section 4, Theorem 3 (`main.tex` lines 431–479):
  `exists_isMultivaluedFixedPoint_of_genOrbitalTriangular`.
- Section 4, Corollary 5 (`main.tex` lines 481–485):
  `existsUnique_isFixedPt_of_isGenOrbitalTriangularContraction`.
-/

public section

open Bornology Filter Function Set
open scoped Topology

namespace Papers.arxiv_2505_02063

/-! ### Definition 6: Single-Valued Generalized Orbital Triangular Contractions -/

section SingleValuedDef

variable {X : Type*} [PseudoMetricSpace X]

/-- A single-valued mapping $T : X \to X$ is a *generalized orbital triangular contraction with
constant $\alpha$* if $\alpha \in [0, 1)$ and
$d(Tx, T^2 x) + d(T^2 x, Ty) + d(Ty, Tx) \le \alpha (d(x, Tx) + d(Tx, y) + d(y, x))$ for all
$x, y \in X$ with $x \ne y$ and $y \ne Tx$. -/
@[expose] def IsGenOrbitalTriangularContractionWith (α : ℝ) (T : X → X) : Prop :=
  0 ≤ α ∧ α < 1 ∧
    ∀ ⦃x y : X⦄, x ≠ y → y ≠ T x →
      dist (T x) (T (T x)) + dist (T (T x)) (T y) + dist (T y) (T x) ≤
        α * (dist x (T x) + dist (T x) y + dist y x)

/-- Definitional unfolding of `IsGenOrbitalTriangularContractionWith`. -/
lemma isGenOrbitalTriangularContractionWith_def (α : ℝ) (T : X → X) :
    IsGenOrbitalTriangularContractionWith α T =
      (0 ≤ α ∧ α < 1 ∧
        ∀ ⦃x y : X⦄, x ≠ y → y ≠ T x →
          dist (T x) (T (T x)) + dist (T (T x)) (T y) + dist (T y) (T x) ≤
            α * (dist x (T x) + dist (T x) y + dist y x)) :=
  rfl

/-- Characterization of `IsGenOrbitalTriangularContractionWith`. -/
@[grind =]
lemma isGenOrbitalTriangularContractionWith_iff {α : ℝ} {T : X → X} :
    IsGenOrbitalTriangularContractionWith α T ↔
      0 ≤ α ∧ α < 1 ∧
        ∀ ⦃x y : X⦄, x ≠ y → y ≠ T x →
          dist (T x) (T (T x)) + dist (T (T x)) (T y) + dist (T y) (T x) ≤
            α * (dist x (T x) + dist (T x) y + dist y x) :=
  Iff.rfl

/-- Nonnegativity of the contraction constant in `IsGenOrbitalTriangularContractionWith`. -/
theorem IsGenOrbitalTriangularContractionWith.alpha_nonneg {α : ℝ} {T : X → X}
    (hT : IsGenOrbitalTriangularContractionWith α T) : 0 ≤ α :=
  (isGenOrbitalTriangularContractionWith_iff.mp hT).1

/-- Strict upper bound $\alpha < 1$ in `IsGenOrbitalTriangularContractionWith`. -/
theorem IsGenOrbitalTriangularContractionWith.alpha_lt_one {α : ℝ} {T : X → X}
    (hT : IsGenOrbitalTriangularContractionWith α T) : α < 1 :=
  (isGenOrbitalTriangularContractionWith_iff.mp hT).2.1

/-- Orbital triangular inequality for `IsGenOrbitalTriangularContractionWith`. -/
theorem IsGenOrbitalTriangularContractionWith.bound {α : ℝ} {T : X → X}
    (hT : IsGenOrbitalTriangularContractionWith α T) {x y : X} (hxy : x ≠ y) (hyTx : y ≠ T x) :
    dist (T x) (T (T x)) + dist (T (T x)) (T y) + dist (T y) (T x) ≤
      α * (dist x (T x) + dist (T x) y + dist y x) :=
  (isGenOrbitalTriangularContractionWith_iff.mp hT).2.2 hxy hyTx

/-- A single-valued mapping $T : X \to X$ is a *generalized orbital triangular contraction* if
there exists $\alpha \in [0, 1)$ satisfying `IsGenOrbitalTriangularContractionWith α T`. -/
@[expose] def IsGenOrbitalTriangularContraction (T : X → X) : Prop :=
  ∃ α : ℝ, IsGenOrbitalTriangularContractionWith α T

/-- Definitional unfolding of `IsGenOrbitalTriangularContraction`. -/
lemma isGenOrbitalTriangularContraction_def (T : X → X) :
    IsGenOrbitalTriangularContraction T =
      (∃ α : ℝ, IsGenOrbitalTriangularContractionWith α T) :=
  rfl

/-- Characterization of `IsGenOrbitalTriangularContraction`. -/
@[grind =]
lemma isGenOrbitalTriangularContraction_iff {T : X → X} :
    IsGenOrbitalTriangularContraction T ↔ ∃ α : ℝ, IsGenOrbitalTriangularContractionWith α T :=
  Iff.rfl

end SingleValuedDef

/-! ### Definition 7: Multivalued Generalized Orbital Triangular Contractions -/

section MultivaluedDef

variable {X : Type*} [PseudoMetricSpace X]

/-- A multivalued mapping $T : X \to \mathrm{CB}(X)$ is a *multivalued generalized orbital
triangular contraction with constant $\alpha$* if $\alpha \in [0, 1)$, each second iterate $T^2 x$
is metrically bounded, and
$\delta(Tx, T^2 x) + \delta(T^2 x, Ty) + \delta(Ty, Tx) \le \alpha (d(x, Tx) + d(y, Tx) + d(x, y))$
for all $x, y \in X$ with $x \ne y$ and $y \notin Tx$. -/
@[expose] def IsMultivaluedGenOrbitalTriangularContractionWith (α : ℝ) (T : X → CB X) : Prop :=
  0 ≤ α ∧ α < 1 ∧ (∀ x : X, IsBounded (multivaluedIterSet T 2 x)) ∧
    ∀ ⦃x y : X⦄, x ≠ y → y ∉ T x →
      supDistSet (T x) (multivaluedIterSet T 2 x) +
          supDistSet (multivaluedIterSet T 2 x) (T y) +
          supDist (T y) (T x) ≤
        α * (ptDist x (T x) + ptDist y (T x) + dist x y)

/-- Definitional unfolding of `IsMultivaluedGenOrbitalTriangularContractionWith`. -/
lemma isMultivaluedGenOrbitalTriangularContractionWith_def (α : ℝ) (T : X → CB X) :
    IsMultivaluedGenOrbitalTriangularContractionWith α T =
      (0 ≤ α ∧ α < 1 ∧ (∀ x : X, IsBounded (multivaluedIterSet T 2 x)) ∧
        ∀ ⦃x y : X⦄, x ≠ y → y ∉ T x →
          supDistSet (T x) (multivaluedIterSet T 2 x) +
              supDistSet (multivaluedIterSet T 2 x) (T y) +
              supDist (T y) (T x) ≤
            α * (ptDist x (T x) + ptDist y (T x) + dist x y)) :=
  rfl

/-- Characterization of `IsMultivaluedGenOrbitalTriangularContractionWith`. -/
@[grind =]
lemma isMultivaluedGenOrbitalTriangularContractionWith_iff {α : ℝ} {T : X → CB X} :
    IsMultivaluedGenOrbitalTriangularContractionWith α T ↔
      0 ≤ α ∧ α < 1 ∧ (∀ x : X, IsBounded (multivaluedIterSet T 2 x)) ∧
        ∀ ⦃x y : X⦄, x ≠ y → y ∉ T x →
          supDistSet (T x) (multivaluedIterSet T 2 x) +
              supDistSet (multivaluedIterSet T 2 x) (T y) +
              supDist (T y) (T x) ≤
            α * (ptDist x (T x) + ptDist y (T x) + dist x y) :=
  Iff.rfl

/-- Nonnegativity of the contraction constant in
`IsMultivaluedGenOrbitalTriangularContractionWith`. -/
theorem IsMultivaluedGenOrbitalTriangularContractionWith.alpha_nonneg {α : ℝ} {T : X → CB X}
    (hT : IsMultivaluedGenOrbitalTriangularContractionWith α T) : 0 ≤ α :=
  (isMultivaluedGenOrbitalTriangularContractionWith_iff.mp hT).1

/-- Strict upper bound $\alpha < 1$ in `IsMultivaluedGenOrbitalTriangularContractionWith`. -/
theorem IsMultivaluedGenOrbitalTriangularContractionWith.alpha_lt_one {α : ℝ} {T : X → CB X}
    (hT : IsMultivaluedGenOrbitalTriangularContractionWith α T) : α < 1 :=
  (isMultivaluedGenOrbitalTriangularContractionWith_iff.mp hT).2.1

/-- Boundedness of the second multivalued set-iterate $T^2 x$ for a multivalued generalized
orbital triangular contraction. -/
theorem IsMultivaluedGenOrbitalTriangularContractionWith.isBounded_iterTwo {α : ℝ}
    {T : X → CB X} (hT : IsMultivaluedGenOrbitalTriangularContractionWith α T) (x : X) :
    IsBounded (multivaluedIterSet T 2 x) :=
  (isMultivaluedGenOrbitalTriangularContractionWith_iff.mp hT).2.2.1 x

/-- Orbital triangular inequality for `IsMultivaluedGenOrbitalTriangularContractionWith`. -/
theorem IsMultivaluedGenOrbitalTriangularContractionWith.bound {α : ℝ} {T : X → CB X}
    (hT : IsMultivaluedGenOrbitalTriangularContractionWith α T) {x y : X} (hxy : x ≠ y)
    (hyTx : y ∉ T x) :
    supDistSet (T x) (multivaluedIterSet T 2 x) +
        supDistSet (multivaluedIterSet T 2 x) (T y) +
        supDist (T y) (T x) ≤
      α * (ptDist x (T x) + ptDist y (T x) + dist x y) :=
  (isMultivaluedGenOrbitalTriangularContractionWith_iff.mp hT).2.2.2 hxy hyTx

/-- A multivalued mapping $T : X \to \mathrm{CB}(X)$ is a *multivalued generalized orbital
triangular contraction* if there exists $\alpha \in [0, 1)$ satisfying
`IsMultivaluedGenOrbitalTriangularContractionWith α T`. -/
@[expose] def IsMultivaluedGenOrbitalTriangularContraction (T : X → CB X) : Prop :=
  ∃ α : ℝ, IsMultivaluedGenOrbitalTriangularContractionWith α T

/-- Definitional unfolding of `IsMultivaluedGenOrbitalTriangularContraction`. -/
lemma isMultivaluedGenOrbitalTriangularContraction_def (T : X → CB X) :
    IsMultivaluedGenOrbitalTriangularContraction T =
      (∃ α : ℝ, IsMultivaluedGenOrbitalTriangularContractionWith α T) :=
  rfl

/-- Characterization of `IsMultivaluedGenOrbitalTriangularContraction`. -/
@[grind =]
lemma isMultivaluedGenOrbitalTriangularContraction_iff {T : X → CB X} :
    IsMultivaluedGenOrbitalTriangularContraction T ↔
      ∃ α : ℝ, IsMultivaluedGenOrbitalTriangularContractionWith α T :=
  Iff.rfl

end MultivaluedDef

section SingletonBridge

private lemma supDistSet_singleton_singleton {X : Type*} [MetricSpace X] (a b : X) :
    supDistSet ({a} : Set X) ({b} : Set X) = dist a b := by
  simpa [supDist_def] using supDist_singleton a b

/-- Every single-valued generalized orbital triangular contraction on a metric space induces a
multivalued generalized orbital triangular contraction via `singletonMap`. -/
theorem IsGenOrbitalTriangularContractionWith.singletonMap {X : Type*} [MetricSpace X]
    {α : ℝ} {T : X → X} (hT : IsGenOrbitalTriangularContractionWith α T) :
    IsMultivaluedGenOrbitalTriangularContractionWith α (singletonMap T) := by
  rw [isMultivaluedGenOrbitalTriangularContractionWith_iff]
  refine ⟨hT.alpha_nonneg, hT.alpha_lt_one, fun x ↦ ?_, fun x y hxy hyTx ↦ ?_⟩
  · rw [multivaluedIterSet_singletonMap]
    exact Bornology.isBounded_singleton
  · have hyTx' : y ≠ T x := fun heq ↦ hyTx (mem_singletonMap.mpr heq)
    have hb := hT.bound hxy hyTx'
    simp only [singletonMap_apply, Metric.ClosedBoundeds.coe_singleton,
      multivaluedIterSet_singletonMap, Function.iterate_succ_apply', Function.iterate_zero_apply,
      supDistSet_singleton_singleton, supDist_singleton, ptDist_singleton, dist_comm x y]
    rwa [dist_comm (T x) y] at hb

/-- Existence-level bridge from `IsGenOrbitalTriangularContraction` to
`IsMultivaluedGenOrbitalTriangularContraction` via `singletonMap`. -/
theorem IsGenOrbitalTriangularContraction.singletonMap {X : Type*} [MetricSpace X]
    {T : X → X} (hT : IsGenOrbitalTriangularContraction T) :
    IsMultivaluedGenOrbitalTriangularContraction (singletonMap T) := by
  obtain ⟨α, hTα⟩ := hT
  exact ⟨α, hTα.singletonMap⟩

end SingletonBridge

/-! ### Theorem 3: Multivalued Fixed-Point Existence Theorem -/

section MultivaluedTheorem3

private noncomputable def orbitPerimeter {X : Type*} [PseudoMetricSpace X] (x : ℕ → X)
    (n : ℕ) : ℝ :=
  dist (x n) (x (n + 1)) + dist (x (n + 1)) (x (n + 2)) + dist (x n) (x (n + 2))

private lemma orbitPerimeter_succ_le {X : Type*} [MetricSpace X] {α : ℝ} {T : X → CB X}
    (hT : IsMultivaluedGenOrbitalTriangularContractionWith α T) {x : ℕ → X}
    (horb : ∀ n : ℕ, x (n + 1) ∈ T (x n))
    (hno2 : ∀ z : X, ¬ IsMultivaluedPrimePeriodicPt T 2 z)
    (hfix : ∀ z : X, z ∉ T z)
    (n : ℕ) :
    orbitPerimeter x (n + 1) ≤ α * orbitPerimeter x n := by
  have hne : x (n + 1) ≠ x n := fun heq ↦ hfix (x n) (heq ▸ horb n)
  have hnot_mem : x n ∉ T (x (n + 1)) := fun hmem ↦
    hno2 (x n) (isMultivaluedPrimePeriodicPt_two_iff.mpr
      ⟨⟨x (n + 1), horb n, hmem⟩, hfix (x n)⟩)
  have hb := hT.bound hne hnot_mem
  have hmem2 : x (n + 3) ∈ multivaluedIterSet T 2 (x (n + 1)) := by
    simpa only [Nat.add_assoc] using orbit_mem_multivaluedIterSet horb (n + 1) 2
  have hd1 : dist (x (n + 2)) (x (n + 3)) ≤
      supDistSet (T (x (n + 1))) (multivaluedIterSet T 2 (x (n + 1))) :=
    dist_le_supDistSet (horb (n + 1)) hmem2 (T (x (n + 1))).isBounded
      (hT.isBounded_iterTwo (x (n + 1)))
  have hd2 : dist (x (n + 3)) (x (n + 1)) ≤
      supDistSet (multivaluedIterSet T 2 (x (n + 1))) (T (x n)) :=
    dist_le_supDistSet hmem2 (horb n) (hT.isBounded_iterTwo (x (n + 1))) (T (x n)).isBounded
  have hd3 : dist (x (n + 1)) (x (n + 2)) ≤ supDist (T (x n)) (T (x (n + 1))) :=
    dist_le_supDist (horb n) (horb (n + 1))
  have hr1 : ptDist (x (n + 1)) (T (x (n + 1))) ≤ dist (x (n + 1)) (x (n + 2)) :=
    ptDist_le_dist_of_mem (horb (n + 1))
  have hr2 : ptDist (x n) (T (x (n + 1))) ≤ dist (x n) (x (n + 2)) :=
    ptDist_le_dist_of_mem (horb (n + 1))
  have hr3 : dist (x (n + 1)) (x n) = dist (x n) (x (n + 1)) := dist_comm _ _
  have hd2' : dist (x (n + 1)) (x (n + 3)) = dist (x (n + 3)) (x (n + 1)) := dist_comm _ _
  dsimp only [orbitPerimeter]
  have hrhs : α * (ptDist (x (n + 1)) (T (x (n + 1))) + ptDist (x n) (T (x (n + 1))) +
      dist (x (n + 1)) (x n)) ≤
      α * (dist (x n) (x (n + 1)) + dist (x (n + 1)) (x (n + 2)) + dist (x n) (x (n + 2))) :=
    mul_le_mul_of_nonneg_left (by linarith) hT.alpha_nonneg
  linarith

private lemma orbitPerimeter_le_pow {X : Type*} [MetricSpace X] {α : ℝ} {T : X → CB X}
    (hT : IsMultivaluedGenOrbitalTriangularContractionWith α T) {x : ℕ → X}
    (horb : ∀ n : ℕ, x (n + 1) ∈ T (x n))
    (hno2 : ∀ z : X, ¬ IsMultivaluedPrimePeriodicPt T 2 z)
    (hfix : ∀ z : X, z ∉ T z)
    (n : ℕ) :
    orbitPerimeter x n ≤ α ^ n * orbitPerimeter x 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc orbitPerimeter x (n + 1) ≤ α * orbitPerimeter x n :=
          orbitPerimeter_succ_le hT horb hno2 hfix n
      _ ≤ α * (α ^ n * orbitPerimeter x 0) :=
          mul_le_mul_of_nonneg_left ih hT.alpha_nonneg
      _ = α ^ (n + 1) * orbitPerimeter x 0 := by ring

private lemma exists_isMultivaluedFixedPoint_of_tendsto_orbit_genOrbitalTriangular
    {X : Type*} [MetricSpace X] {α : ℝ} {T : X → CB X}
    (hTα : IsMultivaluedGenOrbitalTriangularContractionWith α T)
    {x : ℕ → X} (horb : ∀ n : ℕ, x (n + 1) ∈ T (x n))
    {xStar : X} (hlim : Tendsto x atTop (𝓝 xStar)) :
    ∃ x : X, IsMultivaluedFixedPoint T x := by
  by_cases hfix : xStar ∈ T xStar
  · exact ⟨xStar, isMultivaluedFixedPoint_iff.mpr hfix⟩
  · have hpos : 0 < ptDist xStar (T xStar) := by
      refine lt_of_le_of_ne (ptDist_nonneg xStar (T xStar)) (Ne.symm ?_)
      exact fun h0 ↦ hfix (ptDist_eq_zero_iff.mp h0)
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
        hN_not_mem (n + 1) (by omega) (heq ▸ horb n)⟩
    have hlim1 : Tendsto (fun n ↦ x (n + 1)) atTop (𝓝 xStar) :=
      (tendsto_add_atTop_iff_nat 1).mpr hlim
    have hev_le : ∀ᶠ n : ℕ in atTop,
        2 * ptDist (x (n + 1)) (T xStar) ≤
          α * (ptDist xStar (T xStar) + ptDist (x n) (T xStar) + dist xStar (x n)) := by
      filter_upwards [hev_ne, hev_not_mem] with n hne hnot
      have hb := hTα.bound hne hnot
      rw [supDist_comm (T (x n)) (T xStar)] at hb
      have htri : supDist (T xStar) (T (x n)) ≤
          supDistSet (T xStar) (multivaluedIterSet T 2 xStar) +
            supDistSet (multivaluedIterSet T 2 xStar) (T (x n)) :=
        supDistSet_triangle (T xStar).nonempty (nonempty_multivaluedIterSet T 2 xStar)
          (T (x n)).nonempty (T xStar).isBounded (hTα.isBounded_iterTwo xStar)
          (T (x n)).isBounded
      have hpt : ptDist (x (n + 1)) (T xStar) ≤ supDist (T xStar) (T (x n)) := by
        rw [supDist_comm]
        exact ptDist_le_supDist_of_mem (horb n)
      linarith
    have hpt1 : Tendsto (fun n ↦ ptDist (x (n + 1)) (T xStar)) atTop
        (𝓝 (ptDist xStar (T xStar))) :=
      (continuous_ptDist (T xStar)).continuousAt.tendsto.comp hlim1
    have hpt0 : Tendsto (fun n ↦ ptDist (x n) (T xStar)) atTop
        (𝓝 (ptDist xStar (T xStar))) :=
      (continuous_ptDist (T xStar)).continuousAt.tendsto.comp hlim
    have hd0 : Tendsto (fun n ↦ dist xStar (x n)) atTop (𝓝 (dist xStar xStar)) :=
      tendsto_const_nhds.dist hlim
    have hlim_le := le_of_tendsto_of_tendsto (hpt1.const_mul 2)
      ((((tendsto_const_nhds (x := ptDist xStar (T xStar))).add hpt0).add hd0).const_mul α) hev_le
    rw [dist_self] at hlim_le
    have hα1 := hTα.alpha_lt_one
    nlinarith

/-- **Theorem 3** (`main.tex` lines 431–479): on a nonempty complete metric space $(X, d)$, every
multivalued generalized orbital triangular contraction $T : X \to \mathrm{CB}(X)$ with no periodic
points of prime period $2$ admits a multivalued fixed point $x_* \in T(x_*)$. -/
theorem exists_isMultivaluedFixedPoint_of_genOrbitalTriangular {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {T : X → CB X}
    (hT : IsMultivaluedGenOrbitalTriangularContraction T)
    (hno2 : ∀ z : X, ¬ IsMultivaluedPrimePeriodicPt T 2 z) :
    ∃ xStar : X, IsMultivaluedFixedPoint T xStar := by
  by_cases hfix : ∃ z : X, z ∈ T z
  · obtain ⟨z, hz⟩ := hfix
    exact ⟨z, isMultivaluedFixedPoint_iff.mpr hz⟩
  · push Not at hfix
    obtain ⟨α, hTα⟩ := hT
    let x : ℕ → X := Nat.rec (Classical.arbitrary X) fun _ prev ↦ (T prev).nonempty.some
    have hstep : ∀ n : ℕ, x (n + 1) ∈ T (x n) := fun n ↦ (T (x n)).nonempty.some_mem
    have hdist_le : ∀ n : ℕ, dist (x n) (x (n + 1)) ≤ orbitPerimeter x 0 * α ^ n := by
      intro n
      have h1 : dist (x n) (x (n + 1)) ≤ orbitPerimeter x n := by
        dsimp only [orbitPerimeter]
        linarith [dist_nonneg (x := x (n + 1)) (y := x (n + 2)),
          dist_nonneg (x := x n) (y := x (n + 2))]
      calc dist (x n) (x (n + 1)) ≤ orbitPerimeter x n := h1
        _ ≤ α ^ n * orbitPerimeter x 0 := orbitPerimeter_le_pow hTα hstep hno2 hfix n
        _ = orbitPerimeter x 0 * α ^ n := mul_comm _ _
    have hcauchy : CauchySeq x := cauchySeq_of_le_geometric α (orbitPerimeter x 0) hTα.alpha_lt_one
      hdist_le
    obtain ⟨xStar, hlim⟩ := cauchySeq_tendsto_of_complete hcauchy
    exact exists_isMultivaluedFixedPoint_of_tendsto_orbit_genOrbitalTriangular hTα hstep hlim

end MultivaluedTheorem3

/-! ### Corollary 5: Single-Valued Generalized Orbital Triangular Contractions -/

section Corollary5

private lemma exists_isFixedPt_of_isGenOrbitalTriangularContraction {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {T : X → X} (hT : IsGenOrbitalTriangularContraction T)
    (hno2 : ∀ z : X, Function.minimalPeriod T z ≠ 2) :
    ∃ x : X, Function.IsFixedPt T x := by
  have hno2_mv : ∀ z : X, ¬ IsMultivaluedPrimePeriodicPt (singletonMap T) 2 z := fun z hz ↦
    hno2 z (isMultivaluedPrimePeriodicPt_singletonMap_iff.mp hz).2
  obtain ⟨xStar, hxStar⟩ :=
    exists_isMultivaluedFixedPoint_of_genOrbitalTriangular hT.singletonMap hno2_mv
  exact ⟨xStar, isMultivaluedFixedPoint_singletonMap_iff.mp hxStar⟩

/-- **Corollary 5** (Popescu): on a nonempty complete metric space $(X, d)$, every single-valued
generalized orbital triangular contraction $T : X \to X$ with no periodic points of prime period $2$
admits a unique fixed point. -/
theorem existsUnique_isFixedPt_of_isGenOrbitalTriangularContraction {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {T : X → X} (hT : IsGenOrbitalTriangularContraction T)
    (hno2 : ∀ z : X, Function.minimalPeriod T z ≠ 2) :
    ∃! x : X, Function.IsFixedPt T x := by
  obtain ⟨xStar, hxStar⟩ := exists_isFixedPt_of_isGenOrbitalTriangularContraction hT hno2
  refine ⟨xStar, hxStar, fun y hy ↦ ?_⟩
  by_contra hyx
  have hxy : xStar ≠ y := Ne.symm hyx
  have hyTx : y ≠ T xStar := by rwa [hxStar.eq]
  obtain ⟨_, _, hα₁, hbound⟩ := hT
  have hb := hbound hxy hyTx
  rw [hxStar.eq, hxStar.eq, hy.eq, dist_self, dist_comm y xStar] at hb
  have hpos : 0 < dist xStar y := dist_pos.mpr hxy
  nlinarith

end Corollary5

end Papers.arxiv_2505_02063
