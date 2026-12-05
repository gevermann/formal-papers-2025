module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anish Banerjee, Hiranmoy Garai, Pratikshan
   Mondal, Lakshmi Kanta Dey, "On a novel approach to nonexpansive mappings", arXiv:2508.06821,
   https://arxiv.org/abs/2508.06821v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.PerimetricNonexpansive
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Perimetric Nonexpansive Mappings: Recalled Contractions and Separating Examples

Formalization of Sections 1 and 2 of Banerjee, Garai, Mondal, and Dey, *On a novel approach to
nonexpansive mappings* (`arXiv:2508.06821`), under standard Lean axioms:

- **Section 1 (recalled contraction theory)**: Petrov's (2023) triangle-perimeter contractions on
  metric spaces with $|M| \ge 3$ (`IsPetrovTrianglePerimeterContraction`,
  `trianglePerimeterContraction_def`, `trianglePerimeterContraction_eq_horizon`), Petrov's
  period-$2$ fixed-point characterization (`petrov_fixedPoint_iff`, `theorem_1_2`), and
  Bey--Petrov--Salimov's (2025) Edelstein triangle-perimeter contractions and subsequence
  fixed-point theorem (`edelsteinTrianglePerimeterContraction_def`, `theorem_1_4`).
- **Section 2 (perimetric nonexpansive mappings and examples)**: norm-space characterization
  (`isPerimetricNonexpansive_normed_iff`, `isPerimetricNonexpansiveOn_normed_iff`), inclusion of
  nonexpansive mappings (`isPerimetricNonexpansive_of_nonexpansive`), the
  $(\mathbb{R}^2, \|\cdot\|_1)$ separating example showing perimetric nonexpansiveness is strictly
  broader than nonexpansiveness and quasi-nonexpansiveness (`ex22Set`, `ex22Map`,
  `isPerimetricNonexpansiveOn_ex22Set`, `not_isNonexpansiveOn_ex22Set`,
  `not_isQuasiNonexpansiveOn_ex22Set`, `infinite_fixedPointsOn_ex22Set`), the fixed-point-free
  translation on $\mathbb{R}$ (`ex23Map`), and the reflection on
  $[0, 1]^2 \subseteq (\mathbb{R}^2, \|\cdot\|_1)$ (`ex24Set`, `ex24Map`).

## Main declarations

- `IsPetrovTrianglePerimeterContraction`, `trianglePerimeterContraction_def`,
  `isPetrovTrianglePerimeterContraction_iff`, `trianglePerimeterContraction_eq_horizon`,
  `isTrianglePerimeterContractionWith_iff_paper`, `isTrianglePerimeterContraction_iff_paper`,
  `isPetrovTrianglePerimeterContraction_half`, `not_isPetrovTrianglePerimeterContraction_id`
- `petrov_fixedPoint_iff`, `theorem_1_2`, `theorem_1_2_petrov`, `theorem_1_2_intended_witness`
- `edelsteinTrianglePerimeterContraction_def`, `theorem_1_4`, `theorem_1_4_intended_witness`
- `isPerimetricNonexpansive_normed_iff`, `isPerimetricNonexpansiveOn_normed_iff`,
  `isPerimetricNonexpansive_of_nonexpansive`
- `ex22Set`, `ex22Set_def`, `mem_ex22Set_iff`, `ex22Map`, `ex22Map_def`, `ex22Map_apply`,
  `mapsTo_ex22Set_ex22Map`, `isPerimetricNonexpansiveOn_ex22Set`,
  `isPerimetricNonexpansive_ex22Map_restrict`, `not_isNonexpansiveOn_ex22Set`,
  `not_isQuasiNonexpansiveOn_ex22Set`, `fixedPointsOn_ex22Set`, `infinite_fixedPointsOn_ex22Set`
- `ex23Map`, `ex23Map_def`, `ex23Map_apply`, `isPerimetricNonexpansive_ex23Map`,
  `fixedPoints_ex23Map_eq_empty`
- `ex24Set`, `ex24Set_def`, `mem_ex24Set_iff`, `ex24Map`, `ex24Map_def`, `ex24Map_apply`,
  `mapsTo_ex24Set_ex24Map`, `isNonexpansiveOn_ex24Set`, `isPerimetricNonexpansiveOn_ex24Set`,
  `isPerimetricNonexpansive_ex24Map_restrict`, `fixedPointsOn_ex24Set`,
  `existsUnique_fixedPt_ex24Set`

## Source correspondence

Anchored to `Paper.tex` (`arXiv:2508.06821v1`):
- `\label{D11}`: `IsPetrovTrianglePerimeterContraction`, `trianglePerimeterContraction_def`,
  `isPetrovTrianglePerimeterContraction_iff`, `trianglePerimeterContraction_eq_horizon`,
  `isTrianglePerimeterContractionWith_iff_paper`, `isTrianglePerimeterContraction_iff_paper`,
  `isPetrovTrianglePerimeterContraction_half`, `not_isPetrovTrianglePerimeterContraction_id`
- `\label{T12}`: `petrov_fixedPoint_iff`, `theorem_1_2`, `theorem_1_2_petrov`,
  `theorem_1_2_intended_witness`
- `\label{D13}`: `edelsteinTrianglePerimeterContraction_def`
- `\label{T14}`: `theorem_1_4`, `theorem_1_4_intended_witness`
- `\label{D21}`: `isPerimetricNonexpansive_normed_iff`, `isPerimetricNonexpansiveOn_normed_iff`,
  `isPerimetricNonexpansive_of_nonexpansive`
- `\label{E22}`: `ex22Set`, `ex22Map`, `mapsTo_ex22Set_ex22Map`,
  `isPerimetricNonexpansiveOn_ex22Set`, `isPerimetricNonexpansive_ex22Map_restrict`,
  `not_isNonexpansiveOn_ex22Set`, `not_isQuasiNonexpansiveOn_ex22Set`, `fixedPointsOn_ex22Set`,
  `infinite_fixedPointsOn_ex22Set`
- `\label{E23}`: `ex23Map`, `isPerimetricNonexpansive_ex23Map`, `fixedPoints_ex23Map_eq_empty`
- `\label{E24}`: `ex24Set`, `ex24Map`, `mapsTo_ex24Set_ex24Map`, `isNonexpansiveOn_ex24Set`,
  `isPerimetricNonexpansiveOn_ex24Set`, `isPerimetricNonexpansive_ex24Map_restrict`,
  `fixedPointsOn_ex24Set`, `existsUnique_fixedPt_ex24Set`

## Formalization notes

None; see `MainResults.lean` and `README.md` for Section 3 notes.
-/

public section

namespace Papers.arxiv_2508_06821

open PaperLib.Topology.FixedPoint

section RecalledContractions

open Set Filter Function
open scoped Topology

/-- Petrov's (2023) triangle-perimeter contraction condition on a metric space $M$ with at least
three points ($|M| \ge 3$ ensures nontrivial pairwise distinct triples exist, whereas
`IsTrianglePerimeterContraction` in `PaperLib` requires no lower cardinality bound). -/
def IsPetrovTrianglePerimeterContraction {M : Type*} [MetricSpace M] (T : M → M) : Prop :=
  3 ≤ ENat.card M ∧
    ∃ α ∈ Ico (0 : ℝ) 1,
      ∀ ⦃x y z : M⦄, x ≠ y → y ≠ z → x ≠ z →
        dist (T x) (T y) + dist (T y) (T z) + dist (T z) (T x) ≤
          α * (dist x y + dist y z + dist z x)

/-- Explicit unfolding formula for `IsPetrovTrianglePerimeterContraction`. -/
theorem trianglePerimeterContraction_def {M : Type*} [MetricSpace M] (T : M → M) :
    IsPetrovTrianglePerimeterContraction T =
      (3 ≤ ENat.card M ∧
        ∃ α ∈ Ico (0 : ℝ) 1,
          ∀ ⦃x y z : M⦄, x ≠ y → y ≠ z → x ≠ z →
            dist (T x) (T y) + dist (T y) (T z) + dist (T z) (T x) ≤
              α * (dist x y + dist y z + dist z x)) := by
  rfl

/-- Unfolding equivalence for `IsPetrovTrianglePerimeterContraction`. -/
@[simp, grind =]
theorem isPetrovTrianglePerimeterContraction_iff {M : Type*} [MetricSpace M] {T : M → M} :
    IsPetrovTrianglePerimeterContraction T ↔
      3 ≤ ENat.card M ∧
        ∃ α ∈ Ico (0 : ℝ) 1,
          ∀ ⦃x y z : M⦄, x ≠ y → y ≠ z → x ≠ z →
            dist (T x) (T y) + dist (T y) (T z) + dist (T z) (T x) ≤
              α * (dist x y + dist y z + dist z x) :=
  Iff.rfl

/-- Cyclic side-sum characterization of `IsTrianglePerimeterContractionWith` matching the source
inequality on arbitrary metric spaces. -/
theorem isTrianglePerimeterContractionWith_iff_paper {M : Type*} [MetricSpace M] {α : ℝ}
    {T : M → M} :
    IsTrianglePerimeterContractionWith α T ↔
      α ∈ Ico (0 : ℝ) 1 ∧
        ∀ ⦃x y z : M⦄, x ≠ y → y ≠ z → x ≠ z →
          dist (T x) (T y) + dist (T y) (T z) + dist (T z) (T x) ≤
            α * (dist x y + dist y z + dist z x) := by
  simp only [isTrianglePerimeterContractionWith_iff, mem_Ico, trianglePerimeter_eq_add_dist_comm]
  exact ⟨fun ⟨h0, h1, h⟩ ↦ ⟨⟨h0, h1⟩, h⟩, fun ⟨⟨h0, h1⟩, h⟩ ↦ ⟨h0, h1, h⟩⟩

/-- Cyclic side-sum characterization of `IsTrianglePerimeterContraction` matching the source
inequality on arbitrary metric spaces without cardinality restriction. -/
theorem isTrianglePerimeterContraction_iff_paper {M : Type*} [MetricSpace M] {T : M → M} :
    IsTrianglePerimeterContraction T ↔
      ∃ α ∈ Ico (0 : ℝ) 1,
        ∀ ⦃x y z : M⦄, x ≠ y → y ≠ z → x ≠ z →
          dist (T x) (T y) + dist (T y) (T z) + dist (T z) (T x) ≤
            α * (dist x y + dist y z + dist z x) := by
  simp only [isTrianglePerimeterContraction_iff, isTrianglePerimeterContractionWith_iff_paper]

/-- On any metric space $M$ with $|M| \ge 3$ (Petrov's cardinality assumption ensuring nontrivial
triples exist), `IsPetrovTrianglePerimeterContraction` coincides with the unrestricted
`IsTrianglePerimeterContraction` predicate from `PaperLib`. -/
theorem trianglePerimeterContraction_eq_horizon {M : Type*} [MetricSpace M]
    (hM : 3 ≤ ENat.card M) {T : M → M} :
    IsPetrovTrianglePerimeterContraction T ↔ IsTrianglePerimeterContraction T := by
  simp only [isPetrovTrianglePerimeterContraction_iff, isTrianglePerimeterContraction_iff_paper]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hM, h⟩⟩

/-- General form of Petrov's (2023) fixed-point theorem on a nonempty complete metric space without
lower cardinality hypothesis: a triangle-perimeter contraction admits a fixed point if and only if
it has no periodic points of prime period $2$, and the number of fixed points is at most $2$. -/
theorem petrov_fixedPoint_iff {M : Type*} [MetricSpace M] [CompleteSpace M] [Nonempty M]
    {T : M → M} (hT : IsTrianglePerimeterContraction T) :
    ((∃ p : M, IsFixedPt T p) ↔ ∀ z : M, minimalPeriod T z ≠ 2) ∧
      (fixedPoints T).encard ≤ 2 :=
  ⟨hT.exists_isFixedPt_iff_forall_minimalPeriod_ne_two, hT.encard_fixedPoints_le_two⟩

/-- Petrov's (2023) fixed-point theorem on a complete metric space $M$ with $|M| \ge 3$: a
triangle-perimeter contraction admits a fixed point if and only if it has no periodic points of
prime period $2$, and the number of fixed points is at most $2$. -/
theorem theorem_1_2 {M : Type*} [MetricSpace M] [CompleteSpace M]
    (hM : 3 ≤ ENat.card M) {T : M → M} (hT : IsTrianglePerimeterContraction T) :
    ((∃ p : M, IsFixedPt T p) ↔ ∀ z : M, minimalPeriod T z ≠ 2) ∧
      (fixedPoints T).encard ≤ 2 := by
  have : Nonempty M := (ENat.one_le_card_iff_nonempty M).mp (le_trans (by norm_num) hM)
  exact petrov_fixedPoint_iff hT

/-- Petrov's (2023) fixed-point theorem stated directly in terms of
`IsPetrovTrianglePerimeterContraction`. -/
theorem theorem_1_2_petrov {M : Type*} [MetricSpace M] [CompleteSpace M] {T : M → M}
    (hT : IsPetrovTrianglePerimeterContraction T) :
    ((∃ p : M, IsFixedPt T p) ↔ ∀ z : M, minimalPeriod T z ≠ 2) ∧
      (fixedPoints T).encard ≤ 2 :=
  theorem_1_2 hT.1 ((trianglePerimeterContraction_eq_horizon hT.1).mp hT)

/-- Joint non-vacuity and sharpness witness for `theorem_1_2` on the $3$-point equilateral space
`EquilateralThreePoint`: `equilateralTwoFixedMap` is a Petrov triangle-perimeter contraction with
no period-$2$ points and exactly $2$ fixed points. -/
theorem theorem_1_2_intended_witness :
    3 ≤ ENat.card EquilateralThreePoint ∧
      IsPetrovTrianglePerimeterContraction equilateralTwoFixedMap ∧
      (∀ z : EquilateralThreePoint, minimalPeriod equilateralTwoFixedMap z ≠ 2) ∧
      (∃ p : EquilateralThreePoint, IsFixedPt equilateralTwoFixedMap p) ∧
      (fixedPoints equilateralTwoFixedMap).encard = 2 := by
  have hcard : 3 ≤ ENat.card EquilateralThreePoint := by
    have hinj : Injective (fun i : Fin 3 ↦ match i with
        | 0 => EquilateralThreePoint.a
        | 1 => EquilateralThreePoint.b
        | 2 => EquilateralThreePoint.c) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    simpa using ENat.card_le_card_of_injective hinj
  have hT : IsTrianglePerimeterContraction equilateralTwoFixedMap :=
    isTrianglePerimeterContractionWith_equilateralTwoFixedMap.isTrianglePerimeterContraction
  have hPetrov : IsPetrovTrianglePerimeterContraction equilateralTwoFixedMap :=
    (trianglePerimeterContraction_eq_horizon hcard).mpr hT
  refine ⟨hcard, hPetrov, minimalPeriod_ne_two_equilateralTwoFixedMap,
    ⟨.a, equilateralTwoFixedMap_a⟩, encard_fixedPoints_equilateralTwoFixedMap⟩

/-- Cyclic side-sum characterization of `IsEdelsteinTrianglePerimeterContraction` matching
Bey--Petrov--Salimov's (2025) definition on metric spaces (the source's $|M| \ge 3$ assumption
ensures nontrivial pairwise distinct triples exist, while `PaperLib`'s predicate requires no
lower cardinality bound). -/
theorem edelsteinTrianglePerimeterContraction_def {M : Type*} [MetricSpace M] {T : M → M} :
    IsEdelsteinTrianglePerimeterContraction T ↔
      ∀ ⦃x y z : M⦄, x ≠ y → y ≠ z → x ≠ z →
        dist (T x) (T y) + dist (T y) (T z) + dist (T z) (T x) <
          dist x y + dist y z + dist z x := by
  simp only [isEdelsteinTrianglePerimeterContraction_iff, trianglePerimeter_eq_add_dist_comm]

/-- Bey--Petrov--Salimov's (2025) fixed-point theorem on an arbitrary metric space: if an
Edelstein triangle-perimeter contraction $T$ has no periodic points of prime period $2$ and some
Picard orbit $(T^{[n]} x)$ admits a subsequence converging to $z \in X$, then $z$ is a fixed point
of $T$ and the number of fixed points of $T$ is at most $2$. -/
theorem theorem_1_4 {X : Type*} [MetricSpace X] {T : X → X}
    (hT : IsEdelsteinTrianglePerimeterContraction T) (hper : ∀ w, minimalPeriod T w ≠ 2)
    {x z : X} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Tendsto (fun k ↦ T^[φ k] x) atTop (𝓝 z)) :
    IsFixedPt T z ∧ (fixedPoints T).encard ≤ 2 :=
  ⟨hT.isFixedPt_of_tendsto_subseq hper hφ hlim, hT.encard_fixedPoints_le_two⟩

/-- The halving map $x \mapsto x / 2$ on $\mathbb{R}$ is a Petrov triangle-perimeter contraction,
showing `IsPetrovTrianglePerimeterContraction` is non-vacuous on $(\mathbb{R}, |\cdot|)$. -/
theorem isPetrovTrianglePerimeterContraction_half :
    IsPetrovTrianglePerimeterContraction (fun x : ℝ ↦ x / 2) := by
  have hR : 3 ≤ ENat.card ℝ := by
    rw [ENat.card_eq_top_of_infinite]
    exact le_top
  exact (trianglePerimeterContraction_eq_horizon hR).mpr isTrianglePerimeterContraction_half

/-- The identity map on $\mathbb{R}$ is not a Petrov triangle-perimeter contraction. -/
theorem not_isPetrovTrianglePerimeterContraction_id :
    ¬ IsPetrovTrianglePerimeterContraction (id : ℝ → ℝ) := by
  have hR : 3 ≤ ENat.card ℝ := by
    rw [ENat.card_eq_top_of_infinite]
    exact le_top
  rw [trianglePerimeterContraction_eq_horizon hR]
  exact not_isTrianglePerimeterContraction_id

/-- Unconditional non-degenerate witness for `theorem_1_4` on $(\mathbb{R}, |\cdot|)$: the affine
contraction $T(x) = (x + 1) / 2$ is an Edelstein triangle-perimeter contraction without period-$2$
points whose Picard orbit from $0$ converges along `id` to the fixed point $1$. -/
theorem theorem_1_4_intended_witness :
    let T : ℝ → ℝ := fun x ↦ (x + 1) / 2
    IsEdelsteinTrianglePerimeterContraction T ∧
      (∀ w : ℝ, minimalPeriod T w ≠ 2) ∧
      StrictMono (id : ℕ → ℕ) ∧
      Tendsto (fun k ↦ T^[k] (0 : ℝ)) atTop (𝓝 (1 : ℝ)) ∧
      IsFixedPt T (1 : ℝ) := by
  intro T
  have hwith : IsTrianglePerimeterContractionWith (1 / 2) T := by
    refine IsTrianglePerimeterContractionWith.of_dist_le_mul (by norm_num) (by norm_num) ?_
    intro x y
    rw [Real.dist_eq, Real.dist_eq]
    dsimp [T]
    rw [show (x + 1) / 2 - (y + 1) / 2 = (x - y) / 2 by ring, abs_div, abs_two]
    linarith
  have hedel : IsEdelsteinTrianglePerimeterContraction T :=
    hwith.isEdelsteinTrianglePerimeterContraction
  have hper : ∀ w : ℝ, minimalPeriod T w ≠ 2 := by
    intro w
    rw [minimalPeriod_ne_two_iff]
    dsimp [T]
    intro h2
    linarith
  have hiter : ∀ k : ℕ, T^[k] (0 : ℝ) = 1 - (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ_apply', ih]
      dsimp [T]
      ring
  have hlim : Tendsto (fun k ↦ T^[k] (0 : ℝ)) atTop (𝓝 (1 : ℝ)) := by
    simp_rw [hiter]
    have hsub : Tendsto (fun k : ℕ ↦ (1 : ℝ) - (1 / 2 : ℝ) ^ k) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    rwa [sub_zero] at hsub
  have hfix : IsFixedPt T (1 : ℝ) := by
    dsimp [IsFixedPt, T]
    norm_num
  exact ⟨hedel, hper, strictMono_id, hlim, hfix⟩

end RecalledContractions

section PerimetricNonexpansiveNormed

open Set

/-- Normed characterization of `IsPerimetricNonexpansive`: a map $T : X \to X$ on a normed
(or seminormed) space is perimetric nonexpansive if and only if
$\|Tx - Ty\| + \|Ty - Tz\| + \|Tz - Tx\| \le \|x - y\| + \|y - z\| + \|z - x\|$
for all pairwise distinct points $x, y, z \in X$. -/
theorem isPerimetricNonexpansive_normed_iff {X : Type*} [SeminormedAddCommGroup X] {T : X → X} :
    IsPerimetricNonexpansive T ↔
      ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
        ‖T x - T y‖ + ‖T y - T z‖ + ‖T z - T x‖ ≤ ‖x - y‖ + ‖y - z‖ + ‖z - x‖ := by
  simp only [isPerimetricNonexpansive_iff, trianglePerimeter_eq_add_dist_comm, dist_eq_norm]

/-- Subset normed characterization of `IsPerimetricNonexpansiveOn`: $T$ is perimetric nonexpansive
on $C \subseteq X$ if and only if
$\|Tx - Ty\| + \|Ty - Tz\| + \|Tz - Tx\| \le \|x - y\| + \|y - z\| + \|z - x\|$
for all pairwise distinct points $x, y, z \in C$. -/
theorem isPerimetricNonexpansiveOn_normed_iff {X : Type*} [SeminormedAddCommGroup X]
    {C : Set X} {T : X → X} :
    IsPerimetricNonexpansiveOn C T ↔
      ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃z⦄, z ∈ C →
        x ≠ y → y ≠ z → x ≠ z →
          ‖T x - T y‖ + ‖T y - T z‖ + ‖T z - T x‖ ≤ ‖x - y‖ + ‖y - z‖ + ‖z - x‖ := by
  simp only [isPerimetricNonexpansiveOn_iff, trianglePerimeter_eq_add_dist_comm, dist_eq_norm]

/-- Every nonexpansive mapping on a normed (or seminormed) space is perimetric nonexpansive. -/
theorem isPerimetricNonexpansive_of_nonexpansive {X : Type*} [SeminormedAddCommGroup X]
    {T : X → X} (hT : ∀ x y : X, ‖T x - T y‖ ≤ ‖x - y‖) :
    IsPerimetricNonexpansive T :=
  IsPerimetricNonexpansive.of_dist_le fun x y ↦ by simpa only [dist_eq_norm] using hT x y

end PerimetricNonexpansiveNormed

section Section2Examples

open Set Function

private lemma piLp_fin2_norm_eq (p : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :
    ‖p‖ = |p 0| + |p 1| := by
  rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]

private lemma piLp_fin2_dist_eq (p q : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :
    dist p q = |p 0 - q 0| + |p 1 - q 1| := by
  rw [PiLp.dist_eq_of_L1, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]

private lemma piLp_fin2_ext_iff {p q : PiLp 1 (fun _ : Fin 2 ↦ ℝ)} :
    p = q ↔ p 0 = q 0 ∧ p 1 = q 1 :=
  ⟨fun h ↦ ⟨congrArg (fun x ↦ x 0) h, congrArg (fun x ↦ x 1) h⟩,
   fun ⟨h0, h1⟩ ↦ PiLp.ext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)⟩

/-- The separating domain
$K = \{(0, 0), (1, 0), (0, 1)\} \cup \{\alpha (1, 1) \mid \alpha \ge 1\} \subseteq
(\mathbb{R}^2, \|\cdot\|_1)$. -/
def ex22Set : Set (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :=
  {WithLp.toLp 1 ![0, 0], WithLp.toLp 1 ![1, 0], WithLp.toLp 1 ![0, 1]} ∪
    {p | ∃ α : ℝ, 1 ≤ α ∧ p = α • WithLp.toLp 1 ![1, 1]}

/-- Explicit unfolding formula for `ex22Set`. -/
theorem ex22Set_def :
    ex22Set =
      {WithLp.toLp 1 ![0, 0], WithLp.toLp 1 ![1, 0], WithLp.toLp 1 ![0, 1]} ∪
        {p | ∃ α : ℝ, 1 ≤ α ∧ p = α • WithLp.toLp 1 ![1, 1]} := by
  rfl

/-- Membership characterization for `ex22Set`. -/
@[simp, grind =]
theorem mem_ex22Set_iff {p : PiLp 1 (fun _ : Fin 2 ↦ ℝ)} :
    p ∈ ex22Set ↔
      p = WithLp.toLp 1 ![0, 0] ∨ p = WithLp.toLp 1 ![1, 0] ∨ p = WithLp.toLp 1 ![0, 1] ∨
        ∃ α : ℝ, 1 ≤ α ∧ p = α • WithLp.toLp 1 ![1, 1] := by
  simp only [ex22Set_def, mem_union, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq, or_assoc]

/-- Separating mapping on $(\mathbb{R}^2, \|\cdot\|_1)$ sending $(1, 0)$ and $(0, 1)$ to
$(1, 1)$ and fixing all other points. -/
noncomputable def ex22Map (p : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :
    PiLp 1 (fun _ : Fin 2 ↦ ℝ) :=
  if (p 0 = 1 ∧ p 1 = 0) ∨ (p 0 = 0 ∧ p 1 = 1) then WithLp.toLp 1 ![1, 1] else p

/-- Explicit unfolding formula for `ex22Map`. -/
theorem ex22Map_def :
    ex22Map = fun p : PiLp 1 (fun _ : Fin 2 ↦ ℝ) ↦
      if (p 0 = 1 ∧ p 1 = 0) ∨ (p 0 = 0 ∧ p 1 = 1) then WithLp.toLp 1 ![1, 1] else p := by
  rfl

/-- Pointwise evaluation formula for `ex22Map`. -/
@[simp, grind =]
theorem ex22Map_apply (p : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :
    ex22Map p =
      if (p 0 = 1 ∧ p 1 = 0) ∨ (p 0 = 0 ∧ p 1 = 1) then WithLp.toLp 1 ![1, 1] else p := by
  rfl

private lemma ex22Map_zero :
    ex22Map (WithLp.toLp 1 ![0, 0]) = WithLp.toLp 1 ![0, 0] := by
  simp [ex22Map_apply]

private lemma ex22Map_e1 :
    ex22Map (WithLp.toLp 1 ![1, 0]) = WithLp.toLp 1 ![1, 1] := by
  simp [ex22Map_apply]

private lemma ex22Map_e2 :
    ex22Map (WithLp.toLp 1 ![0, 1]) = WithLp.toLp 1 ![1, 1] := by
  simp [ex22Map_apply]

private lemma ex22Map_smul {α : ℝ} (hα : 1 ≤ α) :
    ex22Map (α • WithLp.toLp 1 ![(1 : ℝ), 1]) = α • WithLp.toLp 1 ![(1 : ℝ), 1] := by
  rw [ex22Map_apply]
  apply ite_eq_right
  rintro (⟨_, h⟩ | ⟨h, _⟩) <;>
    · simp only [PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_eq_mul, mul_one] at h
      linarith

/-- `ex22Map` maps `ex22Set` into itself. -/
theorem mapsTo_ex22Set_ex22Map : MapsTo ex22Map ex22Set ex22Set := by
  intro p hp
  rcases mem_ex22Set_iff.mp hp with rfl | rfl | rfl | ⟨α, hα, rfl⟩
  · rw [ex22Map_zero]
    exact mem_ex22Set_iff.mpr (Or.inl rfl)
  · rw [ex22Map_e1]
    refine mem_ex22Set_iff.mpr (Or.inr (Or.inr (Or.inr ⟨1, le_rfl, ?_⟩)))
    ext i
    fin_cases i <;> simp [PiLp.toLp_apply]
  · rw [ex22Map_e2]
    refine mem_ex22Set_iff.mpr (Or.inr (Or.inr (Or.inr ⟨1, le_rfl, ?_⟩)))
    ext i
    fin_cases i <;> simp [PiLp.toLp_apply]
  · rw [ex22Map_smul hα]
    exact mem_ex22Set_iff.mpr (Or.inr (Or.inr (Or.inr ⟨α, hα, rfl⟩)))

private lemma ex22_dist_e1_diag {α : ℝ} (hα : 1 ≤ α) :
    dist (WithLp.toLp 1 ![(1 : ℝ), 0]) (α • WithLp.toLp 1 ![(1 : ℝ), 1]) = 2 * α - 1 := by
  rw [piLp_fin2_dist_eq]
  simp only [PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_one]
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
  ring

private lemma ex22_dist_e2_diag {α : ℝ} (hα : 1 ≤ α) :
    dist (WithLp.toLp 1 ![(0 : ℝ), 1]) (α • WithLp.toLp 1 ![(1 : ℝ), 1]) = 2 * α - 1 := by
  rw [piLp_fin2_dist_eq]
  simp only [PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_one]
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
  ring

private lemma ex22_dist_one_diag {α : ℝ} (hα : 1 ≤ α) :
    dist (WithLp.toLp 1 ![(1 : ℝ), 1]) (α • WithLp.toLp 1 ![(1 : ℝ), 1]) = 2 * α - 2 := by
  rw [piLp_fin2_dist_eq]
  simp only [PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_one]
  rw [abs_of_nonpos (by linarith)]
  ring

private lemma ex22_dist_zero_diag {α : ℝ} (hα : 1 ≤ α) :
    dist (WithLp.toLp 1 ![(0 : ℝ), 0]) (α • WithLp.toLp 1 ![(1 : ℝ), 1]) = 2 * α := by
  rw [piLp_fin2_dist_eq]
  simp only [PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_one,
    zero_sub, abs_neg]
  rw [abs_of_nonneg (by linarith)]
  ring

private lemma ex22_dist_le_of_ne_zero {u v : PiLp 1 (fun _ : Fin 2 ↦ ℝ)}
    (hu : u ∈ ex22Set) (hv : v ∈ ex22Set)
    (hu0 : u ≠ WithLp.toLp 1 ![0, 0]) (hv0 : v ≠ WithLp.toLp 1 ![0, 0]) :
    dist (ex22Map u) (ex22Map v) ≤ dist u v := by
  rcases mem_ex22Set_iff.mp hu with rfl | rfl | rfl | ⟨α, hα, rfl⟩
  · exact absurd rfl hu0
  · rcases mem_ex22Set_iff.mp hv with rfl | rfl | rfl | ⟨β, hβ, rfl⟩
    · exact absurd rfl hv0
    · simp
    · rw [ex22Map_e1, ex22Map_e2, dist_self]
      exact dist_nonneg
    · rw [ex22Map_e1, ex22Map_smul hβ, ex22_dist_one_diag hβ, ex22_dist_e1_diag hβ]
      linarith
  · rcases mem_ex22Set_iff.mp hv with rfl | rfl | rfl | ⟨β, hβ, rfl⟩
    · exact absurd rfl hv0
    · rw [ex22Map_e2, ex22Map_e1, dist_self]
      exact dist_nonneg
    · simp
    · rw [ex22Map_e2, ex22Map_smul hβ, ex22_dist_one_diag hβ, ex22_dist_e2_diag hβ]
      linarith
  · rcases mem_ex22Set_iff.mp hv with rfl | rfl | rfl | ⟨β, hβ, rfl⟩
    · exact absurd rfl hv0
    · rw [dist_comm (ex22Map _), dist_comm _ (WithLp.toLp 1 ![1, 0]), ex22Map_smul hα,
        ex22Map_e1, ex22_dist_one_diag hα, ex22_dist_e1_diag hα]
      linarith
    · rw [dist_comm (ex22Map _), dist_comm _ (WithLp.toLp 1 ![0, 1]), ex22Map_smul hα,
        ex22Map_e2, ex22_dist_one_diag hα, ex22_dist_e2_diag hα]
      linarith
    · rw [ex22Map_smul hα, ex22Map_smul hβ]

private lemma ex22_trianglePerimeter_zero_case {y z : PiLp 1 (fun _ : Fin 2 ↦ ℝ)}
    (hy : y ∈ ex22Set) (hz : z ∈ ex22Set)
    (hy0 : y ≠ WithLp.toLp 1 ![0, 0]) (hz0 : z ≠ WithLp.toLp 1 ![0, 0]) (hyz : y ≠ z) :
    trianglePerimeter (ex22Map (WithLp.toLp 1 ![0, 0])) (ex22Map y) (ex22Map z) ≤
      trianglePerimeter (WithLp.toLp 1 ![0, 0]) y z := by
  rw [ex22Map_zero]
  rcases mem_ex22Set_iff.mp hy with rfl | rfl | rfl | ⟨α, hα, rfl⟩
  · exact absurd rfl hy0
  · rcases mem_ex22Set_iff.mp hz with rfl | rfl | rfl | ⟨β, hβ, rfl⟩
    · exact absurd rfl hz0
    · exact absurd rfl hyz
    · rw [ex22Map_e1, ex22Map_e2, trianglePerimeter_def, trianglePerimeter_def,
        piLp_fin2_dist_eq, piLp_fin2_dist_eq, piLp_fin2_dist_eq, piLp_fin2_dist_eq,
        piLp_fin2_dist_eq]
      norm_num [PiLp.toLp_apply]
    · rw [ex22Map_e1, ex22Map_smul hβ, trianglePerimeter_def, trianglePerimeter_def,
        ex22_dist_one_diag hβ, ex22_dist_e1_diag hβ, ex22_dist_zero_diag hβ,
        piLp_fin2_dist_eq, piLp_fin2_dist_eq]
      norm_num [PiLp.toLp_apply]
  · rcases mem_ex22Set_iff.mp hz with rfl | rfl | rfl | ⟨β, hβ, rfl⟩
    · exact absurd rfl hz0
    · rw [ex22Map_e2, ex22Map_e1, trianglePerimeter_def, trianglePerimeter_def,
        piLp_fin2_dist_eq, piLp_fin2_dist_eq, piLp_fin2_dist_eq, piLp_fin2_dist_eq,
        piLp_fin2_dist_eq]
      norm_num [PiLp.toLp_apply]
    · exact absurd rfl hyz
    · rw [ex22Map_e2, ex22Map_smul hβ, trianglePerimeter_def, trianglePerimeter_def,
        ex22_dist_one_diag hβ, ex22_dist_e2_diag hβ, ex22_dist_zero_diag hβ,
        piLp_fin2_dist_eq, piLp_fin2_dist_eq]
      norm_num [PiLp.toLp_apply]
  · rcases mem_ex22Set_iff.mp hz with rfl | rfl | rfl | ⟨β, hβ, rfl⟩
    · exact absurd rfl hz0
    · rw [ex22Map_smul hα, ex22Map_e1,
        trianglePerimeter_comm_right (WithLp.toLp 1 ![(0 : ℝ), 0])
          (WithLp.toLp 1 ![(1 : ℝ), 1]) (α • WithLp.toLp 1 ![(1 : ℝ), 1]),
        trianglePerimeter_comm_right (WithLp.toLp 1 ![(0 : ℝ), 0])
          (WithLp.toLp 1 ![(1 : ℝ), 0]) (α • WithLp.toLp 1 ![(1 : ℝ), 1]),
        trianglePerimeter_def, trianglePerimeter_def, ex22_dist_one_diag hα,
        ex22_dist_e1_diag hα, ex22_dist_zero_diag hα, piLp_fin2_dist_eq, piLp_fin2_dist_eq]
      norm_num [PiLp.toLp_apply]
    · rw [ex22Map_smul hα, ex22Map_e2,
        trianglePerimeter_comm_right (WithLp.toLp 1 ![(0 : ℝ), 0])
          (WithLp.toLp 1 ![(1 : ℝ), 1]) (α • WithLp.toLp 1 ![(1 : ℝ), 1]),
        trianglePerimeter_comm_right (WithLp.toLp 1 ![(0 : ℝ), 0])
          (WithLp.toLp 1 ![(0 : ℝ), 1]) (α • WithLp.toLp 1 ![(1 : ℝ), 1]),
        trianglePerimeter_def, trianglePerimeter_def, ex22_dist_one_diag hα,
        ex22_dist_e2_diag hα, ex22_dist_zero_diag hα, piLp_fin2_dist_eq, piLp_fin2_dist_eq]
      norm_num [PiLp.toLp_apply]
    · rw [ex22Map_smul hα, ex22Map_smul hβ]

/-- `ex22Map` is perimetric nonexpansive on `ex22Set`. -/
theorem isPerimetricNonexpansiveOn_ex22Set :
    IsPerimetricNonexpansiveOn ex22Set ex22Map := by
  rw [isPerimetricNonexpansiveOn_iff]
  intro x hx y hy z hz hxy hyz hxz
  by_cases hx0 : x = WithLp.toLp 1 ![0, 0]
  · subst hx0
    exact ex22_trianglePerimeter_zero_case hy hz hxy.symm hxz.symm hyz
  · by_cases hy0 : y = WithLp.toLp 1 ![0, 0]
    · subst hy0
      rw [trianglePerimeter_comm_left (ex22Map (WithLp.toLp 1 ![0, 0])) (ex22Map x),
        trianglePerimeter_comm_left (WithLp.toLp 1 ![0, 0]) x]
      exact ex22_trianglePerimeter_zero_case hx hz hxy hyz.symm hxz
    · by_cases hz0 : z = WithLp.toLp 1 ![0, 0]
      · subst hz0
        rw [trianglePerimeter_comm_outer (ex22Map (WithLp.toLp 1 ![0, 0])) (ex22Map y) (ex22Map x),
          trianglePerimeter_comm_outer (WithLp.toLp 1 ![0, 0]) y x]
        exact ex22_trianglePerimeter_zero_case hy hx hyz hxz hxy.symm
      · rw [trianglePerimeter_def, trianglePerimeter_def]
        linarith [ex22_dist_le_of_ne_zero hx hy hx0 hy0, ex22_dist_le_of_ne_zero hy hz hy0 hz0,
          ex22_dist_le_of_ne_zero hx hz hx0 hz0]

/-- The restriction of `ex22Map` to the subtype `ex22Set` is globally perimetric nonexpansive on
`ex22Set`. -/
theorem isPerimetricNonexpansive_ex22Map_restrict :
    IsPerimetricNonexpansive (mapsTo_ex22Set_ex22Map.restrict ex22Map ex22Set ex22Set) :=
  isPerimetricNonexpansiveOn_ex22Set.isPerimetricNonexpansive_restrict mapsTo_ex22Set_ex22Map

/-- `ex22Map` is not nonexpansive on `ex22Set`, since $\|T(1, 0) - T(0, 0)\|_1 = 2 > 1 =
\|(1, 0) - (0, 0)\|_1$. -/
theorem not_isNonexpansiveOn_ex22Set : ¬ IsNonexpansiveOn ex22Set ex22Map := by
  intro h
  have hle := h
    (mem_ex22Set_iff.mpr (Or.inr (Or.inl rfl)))
    (mem_ex22Set_iff.mpr (Or.inl rfl))
  rw [ex22Map_e1, ex22Map_zero, piLp_fin2_norm_eq, piLp_fin2_norm_eq] at hle
  norm_num [PiLp.toLp_apply] at hle

/-- `ex22Map` is not quasi-nonexpansive on `ex22Set`, since $(0, 0) \in K \cap \mathrm{Fix}(T)$
and $\|T(1, 0) - (0, 0)\|_1 = 2 > 1 = \|(1, 0) - (0, 0)\|_1$. -/
theorem not_isQuasiNonexpansiveOn_ex22Set : ¬ IsQuasiNonexpansiveOn ex22Set ex22Map := by
  rintro ⟨_, hq⟩
  have h0fix : WithLp.toLp 1 ![0, 0] ∈ fixedPointsOn ex22Set ex22Map :=
    ⟨mem_ex22Set_iff.mpr (Or.inl rfl), ex22Map_zero⟩
  have hle := hq (mem_ex22Set_iff.mpr (Or.inr (Or.inl rfl))) h0fix
  rw [ex22Map_e1, piLp_fin2_norm_eq, piLp_fin2_norm_eq] at hle
  norm_num [PiLp.toLp_apply] at hle

/-- Exact fixed-point set of `ex22Map` inside `ex22Set`: $\{(0, 0)\} \cup
\{\alpha (1, 1) \mid \alpha \ge 1\}$. -/
theorem fixedPointsOn_ex22Set :
    fixedPointsOn ex22Set ex22Map =
      {WithLp.toLp 1 ![0, 0]} ∪ (fun α : ℝ ↦ α • WithLp.toLp 1 ![1, 1]) '' Ici 1 := by
  ext p
  simp only [mem_fixedPointsOn_iff, mem_ex22Set_iff, mem_union, mem_singleton_iff, mem_image,
    mem_Ici, IsFixedPt]
  constructor
  · rintro ⟨rfl | rfl | rfl | ⟨α, hα, rfl⟩, hpfix⟩
    · exact Or.inl rfl
    · rw [ex22Map_e1, piLp_fin2_ext_iff] at hpfix
      norm_num [PiLp.toLp_apply] at hpfix
    · rw [ex22Map_e2, piLp_fin2_ext_iff] at hpfix
      norm_num [PiLp.toLp_apply] at hpfix
    · exact Or.inr ⟨α, hα, rfl⟩
  · rintro (rfl | ⟨α, hα, rfl⟩)
    · exact ⟨Or.inl rfl, ex22Map_zero⟩
    · exact ⟨Or.inr (Or.inr (Or.inr ⟨α, hα, rfl⟩)), ex22Map_smul hα⟩

/-- `ex22Map` has infinitely many fixed points in `ex22Set`. -/
theorem infinite_fixedPointsOn_ex22Set : (fixedPointsOn ex22Set ex22Map).Infinite := by
  rw [fixedPointsOn_ex22Set]
  have hinj : Injective (fun α : ℝ ↦ α • WithLp.toLp 1 ![(1 : ℝ), 1]) := by
    intro α β h
    have h0 := congrArg (fun p : PiLp 1 (fun _ : Fin 2 ↦ ℝ) ↦ p 0) h
    simpa [PiLp.smul_apply, PiLp.toLp_apply] using h0
  exact ((Set.Ici_infinite (1 : ℝ)).image (fun _ _ _ _ h ↦ hinj h)).mono subset_union_right

/-- Translation $x \mapsto x + 1$ on $\mathbb{R}$, a perimetric nonexpansive mapping without fixed
points. -/
def ex23Map (x : ℝ) : ℝ := x + 1

/-- Explicit unfolding formula for `ex23Map`. -/
theorem ex23Map_def : ex23Map = fun x : ℝ ↦ x + 1 := by rfl

/-- Pointwise evaluation formula for `ex23Map`. -/
@[simp, grind =]
theorem ex23Map_apply (x : ℝ) : ex23Map x = x + 1 := by rfl

/-- On $\mathbb{R}$ with $\|\cdot\| = |\cdot|$, `ex23Map` ($x \mapsto x + 1$) is perimetric
nonexpansive. -/
theorem isPerimetricNonexpansive_ex23Map : IsPerimetricNonexpansive ex23Map :=
  add_one_isPerimetricNonexpansive

/-- `ex23Map` ($x \mapsto x + 1$) on $\mathbb{R}$ has empty fixed-point set. -/
theorem fixedPoints_ex23Map_eq_empty : fixedPoints ex23Map = ∅ :=
  fixedPoints_add_one_eq_empty

/-- The unit square $[0, 1] \times [0, 1]$ inside $(\mathbb{R}^2, \|\cdot\|_1)$. -/
def ex24Set : Set (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :=
  {p | p 0 ∈ Icc 0 1 ∧ p 1 ∈ Icc 0 1}

/-- Explicit unfolding formula for `ex24Set`. -/
theorem ex24Set_def :
    ex24Set = {p : PiLp 1 (fun _ : Fin 2 ↦ ℝ) | p 0 ∈ Icc 0 1 ∧ p 1 ∈ Icc 0 1} := by rfl

/-- Membership characterization for `ex24Set`. -/
@[simp, grind =]
theorem mem_ex24Set_iff {p : PiLp 1 (fun _ : Fin 2 ↦ ℝ)} :
    p ∈ ex24Set ↔ p 0 ∈ Icc 0 1 ∧ p 1 ∈ Icc 0 1 := Iff.rfl

/-- Reflection mapping $(x, y) \mapsto (1 - x, 1 - y)$ on $(\mathbb{R}^2, \|\cdot\|_1)$. -/
noncomputable def ex24Map (p : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :
    PiLp 1 (fun _ : Fin 2 ↦ ℝ) :=
  WithLp.toLp 1 ![1 - p 0, 1 - p 1]

/-- Explicit unfolding formula for `ex24Map`. -/
theorem ex24Map_def :
    ex24Map = fun p : PiLp 1 (fun _ : Fin 2 ↦ ℝ) ↦ WithLp.toLp 1 ![1 - p 0, 1 - p 1] := by
  rfl

/-- Pointwise evaluation formula for `ex24Map`. -/
@[simp, grind =]
theorem ex24Map_apply (p : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :
    ex24Map p = WithLp.toLp 1 ![1 - p 0, 1 - p 1] := by
  rfl

/-- `ex24Map` maps `ex24Set` into itself. -/
theorem mapsTo_ex24Set_ex24Map : MapsTo ex24Map ex24Set ex24Set := by
  intro p hp
  rcases mem_ex24Set_iff.mp hp with ⟨⟨h00, h01⟩, ⟨h10, h11⟩⟩
  refine mem_ex24Set_iff.mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [ex24Map_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    linarith

/-- `ex24Map` is nonexpansive (indeed isometric) on `ex24Set`. -/
theorem isNonexpansiveOn_ex24Set : IsNonexpansiveOn ex24Set ex24Map := by
  intro p _ q _
  rw [piLp_fin2_norm_eq, piLp_fin2_norm_eq]
  simp only [PiLp.sub_apply, ex24Map_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h0 : |1 - p 0 - (1 - q 0)| = |p 0 - q 0| := by
    rw [show 1 - p 0 - (1 - q 0) = -(p 0 - q 0) by ring, abs_neg]
  have h1 : |1 - p 1 - (1 - q 1)| = |p 1 - q 1| := by
    rw [show 1 - p 1 - (1 - q 1) = -(p 1 - q 1) by ring, abs_neg]
  rw [h0, h1]

/-- `ex24Map` is perimetric nonexpansive on `ex24Set`. -/
theorem isPerimetricNonexpansiveOn_ex24Set : IsPerimetricNonexpansiveOn ex24Set ex24Map :=
  isNonexpansiveOn_ex24Set.isPerimetricNonexpansiveOn

/-- The restriction of `ex24Map` to the subtype `ex24Set` is globally perimetric nonexpansive on
`ex24Set`. -/
theorem isPerimetricNonexpansive_ex24Map_restrict :
    IsPerimetricNonexpansive (mapsTo_ex24Set_ex24Map.restrict ex24Map ex24Set ex24Set) :=
  isPerimetricNonexpansiveOn_ex24Set.isPerimetricNonexpansive_restrict mapsTo_ex24Set_ex24Map

/-- Exact fixed-point set of `ex24Map` on `ex24Set`: the singleton $\{(1/2, 1/2)\}$. -/
theorem fixedPointsOn_ex24Set :
    fixedPointsOn ex24Set ex24Map = {WithLp.toLp 1 ![1 / 2, 1 / 2]} := by
  ext p
  simp only [mem_fixedPointsOn_iff, mem_ex24Set_iff, mem_singleton_iff, IsFixedPt,
    piLp_fin2_ext_iff, ex24Map_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨_, ⟨h0, h1⟩⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩
    refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      ⟨by linarith, by linarith⟩⟩

/-- `(1/2, 1/2)` is the unique fixed point of `ex24Map` in `ex24Set`. -/
theorem existsUnique_fixedPt_ex24Set :
    ∃! p ∈ ex24Set, IsFixedPt ex24Map p := by
  refine ⟨WithLp.toLp 1 ![1 / 2, 1 / 2], ?_, ?_⟩
  · have hmem : WithLp.toLp 1 ![1 / 2, 1 / 2] ∈ fixedPointsOn ex24Set ex24Map := by
      rw [fixedPointsOn_ex24Set, mem_singleton_iff]
    exact mem_fixedPointsOn_iff.mp hmem
  · intro p hp
    have hmem : p ∈ fixedPointsOn ex24Set ex24Map := mem_fixedPointsOn_iff.mpr hp
    rw [fixedPointsOn_ex24Set, mem_singleton_iff] at hmem
    exact hmem

end Section2Examples

end Papers.arxiv_2508_06821
