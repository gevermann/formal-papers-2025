module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Petit, Geertrui Van de Voorde,
   "On certain blocking sets and the minimum weight of the code of generalised polygons",
   arXiv:2511.07697 (v1), https://arxiv.org/abs/2511.07697v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.GeneralizedPolygon.Basic
public import PaperLib.LinearAlgebra.LinearSet.BlockingSet
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

/-!
# Core Definitions for Weak and Thick Generalised Polygons, Blocking Sets, Traces, and Codes

Core mathematical definitions and immediate algebraic/set-theoretic APIs for `arXiv:2511.07697v1`
(Section 1.2, Section 2, and Section 3.1):

- Ordinary `k`-gon subgeometries, weak generalised `n`-gons (`GP1`–`GP2`), and thick generalised
  `n`-gons (`GP1`–`GP3`) over canonical point-line configurations `(P L : Type*) [Membership P L]`.
- Integer-indexed distance spheres and balls, oppositeness, `𝒮`-blocking
  sets and `𝒳`-blocking sets, distance `d`-traces `T_{d,x,y}`, perp-geometries and projective
  points, regularity via `(1, t)`-subpolygons, and full projective embeddings.
- Linear codes `polygonCode`, weighted point vectors `weightedPointVec`, and line covering
  `IsCoveredBy`.

Levi-graph equivalences (`\label{thickAlt}`,
and equivalence with `Configuration.IsGeneralizedPolygon`) are established in
`LeviEquivalences.lean`.

## Main declarations

- `Papers.arxiv_2511_07697.IsOrdinaryPolygonSubgeometry`,
  `Papers.arxiv_2511_07697.HasOrdinaryPolygon`,
  `Papers.arxiv_2511_07697.IsWeakGeneralizedPolygon`,
  `Papers.arxiv_2511_07697.IsThickGeneralizedPolygon`.
- `Papers.arxiv_2511_07697.IsOpposite`, `Papers.arxiv_2511_07697.gammaSphere`,
  `Papers.arxiv_2511_07697.gammaBall`, `Papers.arxiv_2511_07697.pointSphere`,
  `Papers.arxiv_2511_07697.pointBall`, `Papers.arxiv_2511_07697.lineSphere`,
  `Papers.arxiv_2511_07697.lineBall`.
- `Papers.arxiv_2511_07697.IsFamilyBlockingSet`, `Papers.arxiv_2511_07697.nearPointBalls`,
  `Papers.arxiv_2511_07697.IsXBlockingSet`, `Papers.arxiv_2511_07697.distTrace`,
  `Papers.arxiv_2511_07697.IsDistTrace`.
- `Papers.arxiv_2511_07697.PerpPoint`, `Papers.arxiv_2511_07697.PerpLine`,
  `Papers.arxiv_2511_07697.IsProjectivePoint`, `Papers.arxiv_2511_07697.PuncturedPerpLine`,
  `Papers.arxiv_2511_07697.IsPuncturedProjectivePoint`,
  `Papers.arxiv_2511_07697.SubgeometryLine`, `Papers.arxiv_2511_07697.IsRegularPolygon`,
  `Papers.arxiv_2511_07697.ProjectiveLine`, `Papers.arxiv_2511_07697.FullEmbedding`.
- `Papers.arxiv_2511_07697.setIndicator`, `Papers.arxiv_2511_07697.lineIndicator`,
  `Papers.arxiv_2511_07697.polygonCode`, `Papers.arxiv_2511_07697.altGeomSum`,
  `Papers.arxiv_2511_07697.weightedPointVec`, `Papers.arxiv_2511_07697.IsCoveredBy`.

## Source correspondence

- `main.tex` (`arXiv:2511.07697v1`):
  - Definition (lines 86–92): `IsOrdinaryPolygonSubgeometry`, `HasOrdinaryPolygon`,
    `IsWeakGeneralizedPolygon`.
  - Definition (lines 94–99): `IsThickGeneralizedPolygon`.
  - Definition `\label{def}` and code definition (lines 180–200): `setIndicator`, `lineIndicator`,
    `polygonCode` (paired with `Submodule.euclideanDual` and `Set.hammingMinDist`).
  - Regularity and full embedding definitions (lines 219, 252–254): `SubgeometryLine`,
    `IsRegularPolygon`, `ProjectiveLine`, `FullEmbedding`.
  - Definition `\label{GammaSets}` (lines 308–319): `gammaSphere`, `gammaBall`, `pointSphere`,
    `pointBall`, `lineSphere`, `lineBall`.
  - Blocking set and distance-trace definitions (lines 445–448, 573–576): `IsFamilyBlockingSet`,
    `nearPointBalls`, `IsXBlockingSet`, `distTrace`, `IsDistTrace`.
  - Perp-geometry and projective point definitions (lines 626–635): `PerpPoint`, `PerpLine`,
    `IsProjectivePoint`, `PuncturedPerpLine`, `IsPuncturedProjectivePoint`.
  - Definition `\label{cxDef}` and line covering (lines 673–679, 747–750): `altGeomSum`,
    `weightedPointVec`, `IsCoveredBy`.

## Formalization Notes

- In the perp-geometry definition (`main.tex`, lines 626–635), writing `𝒫' = 𝒫₂(x)` omits the
  centre `x`, leaving any two lines in `ℒ₁(x)` disjoint in `𝒫'`; `PerpPoint` uses the closed ball
  `𝒫_{≤ 2}(x)` (matching Remark `\ref{remark:W3q}` `π = x^⊥`), while `PuncturedPerpLine` and
  `IsPuncturedProjectivePoint` record the literal `𝒫₂(x)` formulation for the vacuity disproof in
  `DistanceTraces.lean`.
-/

public section

namespace Papers.arxiv_2511_07697

open Configuration

/-! ### Section 1: Ordinary `k`-Gon Subgeometries, Weak and Thick Generalised `n`-Gons -/

/-- `S : Set (P ⊕ L)` is the element set of an *ordinary `k`-gon subgeometry* (`2 ≤ k`) of `(P, L)`
if `S` consists of `k` distinct points `p₀, …, p_{k-1}` and `k` distinct lines `l₀, …, l_{k-1}`
with cyclic incidences `pᵢ ∈ lᵢ` and `p_{(i + 1) mod k} ∈ lᵢ`. -/
def IsOrdinaryPolygonSubgeometry (P L : Type*) [Membership P L] (k : ℕ) (S : Set (P ⊕ L)) :
    Prop :=
  2 ≤ k ∧ ∃ (p : Fin k → P) (l : Fin k → L),
    Function.Injective p ∧ Function.Injective l ∧
    (∀ i : Fin k, p i ∈ l i ∧ p ⟨(i.val + 1) % k, Nat.mod_lt _ i.pos⟩ ∈ l i) ∧
    S = Set.range (Sum.inl ∘ p) ∪ Set.range (Sum.inr ∘ l)

/-- `(P, L)` contains an ordinary `k`-gon as a subgeometry. -/
def HasOrdinaryPolygon (P L : Type*) [Membership P L] (k : ℕ) : Prop :=
  ∃ S : Set (P ⊕ L), IsOrdinaryPolygonSubgeometry P L k S

section BasicSubgeometryAPI

variable {P L : Type*} [Membership P L]

lemma isOrdinaryPolygonSubgeometry_def (k : ℕ) (S : Set (P ⊕ L)) :
    IsOrdinaryPolygonSubgeometry P L k S ↔
      2 ≤ k ∧ ∃ (p : Fin k → P) (l : Fin k → L),
        Function.Injective p ∧ Function.Injective l ∧
        (∀ i : Fin k, p i ∈ l i ∧ p ⟨(i.val + 1) % k, Nat.mod_lt _ i.pos⟩ ∈ l i) ∧
        S = Set.range (Sum.inl ∘ p) ∪ Set.range (Sum.inr ∘ l) := by rfl

lemma hasOrdinaryPolygon_def (k : ℕ) :
    HasOrdinaryPolygon P L k ↔ ∃ S : Set (P ⊕ L), IsOrdinaryPolygonSubgeometry P L k S := by rfl

@[simp, grind =]
lemma hasOrdinaryPolygon_iff {k : ℕ} :
    HasOrdinaryPolygon P L k ↔
      2 ≤ k ∧ ∃ (p : Fin k → P) (l : Fin k → L),
        Function.Injective p ∧ Function.Injective l ∧
        ∀ i : Fin k, p i ∈ l i ∧ p ⟨(i.val + 1) % k, Nat.mod_lt _ i.pos⟩ ∈ l i := by
  constructor
  · rintro ⟨_, hk, p, l, hp, hl, hinc, _⟩
    exact ⟨hk, p, l, hp, hl, hinc⟩
  · rintro ⟨hk, p, l, hp, hl, hinc⟩
    exact ⟨_, hk, p, l, hp, hl, hinc, rfl⟩

end BasicSubgeometryAPI

/-- A point-line geometry `(P, L)` is a *weak generalised `n`-gon* (`n ≥ 3`) if it is nonempty,
contains no `k`-gon subgeometry for `2 ≤ k < n` (`GP1`), and every two elements of `P ⊕ L` are
contained in a common `n`-gon subgeometry (`GP2`). -/
class IsWeakGeneralizedPolygon (P L : Type*) [Membership P L] (n : ℕ) : Prop where
  /-- Gonality is at least `3`. -/
  three_le_gonality : 3 ≤ n
  /-- The geometry has at least one element. -/
  nonempty_elements : Nonempty (P ⊕ L)
  /-- `(GP1)`: there is no `k`-gon subgeometry for `2 ≤ k < n`. -/
  no_short_polygon : ∀ ⦃k : ℕ⦄, 2 ≤ k → k < n → ¬ HasOrdinaryPolygon P L k
  /-- `(GP2)`: every two elements of `P ⊕ L` are contained in an `n`-gon subgeometry. -/
  exists_polygon_containing :
    ∀ u v : P ⊕ L, ∃ S : Set (P ⊕ L), IsOrdinaryPolygonSubgeometry P L n S ∧ u ∈ S ∧ v ∈ S

/-- A *thick generalised `n`-gon* is a weak generalised `n`-gon that additionally contains an
`(n + 1)`-gon as a subgeometry (`GP3`). -/
class IsThickGeneralizedPolygon (P L : Type*) [Membership P L] (n : ℕ) : Prop
    extends IsWeakGeneralizedPolygon P L n where
  /-- `(GP3)`: there exists an `(n + 1)`-gon subgeometry. -/
  has_succ_polygon : HasOrdinaryPolygon P L (n + 1)

section WeakThickIff

variable {P L : Type*} [Membership P L] {n : ℕ}

@[simp, grind =]
lemma isWeakGeneralizedPolygon_iff :
    IsWeakGeneralizedPolygon P L n ↔
      3 ≤ n ∧ Nonempty (P ⊕ L) ∧
      (∀ ⦃k : ℕ⦄, 2 ≤ k → k < n → ¬ HasOrdinaryPolygon P L k) ∧
      (∀ u v : P ⊕ L, ∃ S : Set (P ⊕ L), IsOrdinaryPolygonSubgeometry P L n S ∧ u ∈ S ∧ v ∈ S) :=
  ⟨fun h ↦ ⟨h.three_le_gonality, h.nonempty_elements, h.no_short_polygon,
    h.exists_polygon_containing⟩,
   fun ⟨h3, hne, hno, hex⟩ ↦ ⟨h3, hne, hno, hex⟩⟩

@[simp, grind =]
lemma isThickGeneralizedPolygon_iff :
    IsThickGeneralizedPolygon P L n ↔
      IsWeakGeneralizedPolygon P L n ∧ HasOrdinaryPolygon P L (n + 1) :=
  ⟨fun h ↦ ⟨h.toIsWeakGeneralizedPolygon, h.has_succ_polygon⟩,
   fun ⟨hw, hs⟩ ↦ { toIsWeakGeneralizedPolygon := hw, has_succ_polygon := hs }⟩

end WeakThickIff

/-! ### Section 2: Integer-Indexed Metric Spheres and Balls -/

section MetricSets

/-- Two elements `x, y : P ⊕ L` of a point-line geometry are *opposite* at gonality `n` if their
Levi-graph extended distance equals `n`. -/
def IsOpposite (P L : Type*) [Membership P L] (n : ℕ) (x y : P ⊕ L) : Prop :=
  (leviGraph P L).edist x y = n

/-- `Γᵢ(x)`: elements of `P ⊕ L` at Levi-graph distance `i : ℤ` from `x` (empty for `i < 0`). -/
def gammaSphere (P L : Type*) [Membership P L] (i : ℤ) (x : P ⊕ L) : Set (P ⊕ L) :=
  {y : P ⊕ L | 0 ≤ i ∧ (leviGraph P L).edist x y = (i.toNat : ℕ∞)}

/-- `Γ_{≤ i}(x)`: elements of `P ⊕ L` at Levi-graph distance at most `i : ℤ` from `x`
(empty for `i < 0`). -/
def gammaBall (P L : Type*) [Membership P L] (i : ℤ) (x : P ⊕ L) : Set (P ⊕ L) :=
  {y : P ⊕ L | 0 ≤ i ∧ (leviGraph P L).edist x y ≤ (i.toNat : ℕ∞)}

/-- `𝒫ᵢ(x)`: points of `P` at Levi-graph distance `i : ℤ` from `x` (empty for `i < 0`). -/
def pointSphere (P L : Type*) [Membership P L] (i : ℤ) (x : P ⊕ L) : Set P :=
  {y : P | 0 ≤ i ∧ (leviGraph P L).edist x (Sum.inl y) = (i.toNat : ℕ∞)}

/-- `𝒫_{≤ i}(x)`: points of `P` at Levi-graph distance at most `i : ℤ` from `x`
(empty for `i < 0`). -/
def pointBall (P L : Type*) [Membership P L] (i : ℤ) (x : P ⊕ L) : Set P :=
  {y : P | 0 ≤ i ∧ (leviGraph P L).edist x (Sum.inl y) ≤ (i.toNat : ℕ∞)}

/-- `ℒᵢ(x)`: lines of `L` at Levi-graph distance `i : ℤ` from `x` (empty for `i < 0`). -/
def lineSphere (P L : Type*) [Membership P L] (i : ℤ) (x : P ⊕ L) : Set L :=
  {y : L | 0 ≤ i ∧ (leviGraph P L).edist x (Sum.inr y) = (i.toNat : ℕ∞)}

/-- `ℒ_{≤ i}(x)`: lines of `L` at Levi-graph distance at most `i : ℤ` from `x`
(empty for `i < 0`). -/
def lineBall (P L : Type*) [Membership P L] (i : ℤ) (x : P ⊕ L) : Set L :=
  {y : L | 0 ≤ i ∧ (leviGraph P L).edist x (Sum.inr y) ≤ (i.toNat : ℕ∞)}

variable {P L : Type*} [Membership P L]

lemma isOpposite_def (n : ℕ) (x y : P ⊕ L) :
    IsOpposite P L n x y ↔ (leviGraph P L).edist x y = n := by rfl

@[simp, grind =]
lemma isOpposite_iff {n : ℕ} {x y : P ⊕ L} :
    IsOpposite P L n x y ↔ (leviGraph P L).edist x y = n := by rfl

lemma IsOpposite.symm {n : ℕ} {x y : P ⊕ L} (h : IsOpposite P L n x y) :
    IsOpposite P L n y x :=
  (leviGraph P L).edist_comm.trans h

lemma gammaSphere_def (i : ℤ) (x : P ⊕ L) :
    gammaSphere P L i x =
      {y : P ⊕ L | 0 ≤ i ∧ (leviGraph P L).edist x y = (i.toNat : ℕ∞)} := by rfl

lemma gammaBall_def (i : ℤ) (x : P ⊕ L) :
    gammaBall P L i x =
      {y : P ⊕ L | 0 ≤ i ∧ (leviGraph P L).edist x y ≤ (i.toNat : ℕ∞)} := by rfl

lemma pointSphere_def (i : ℤ) (x : P ⊕ L) :
    pointSphere P L i x =
      {y : P | 0 ≤ i ∧ (leviGraph P L).edist x (Sum.inl y) = (i.toNat : ℕ∞)} := by rfl

lemma pointBall_def (i : ℤ) (x : P ⊕ L) :
    pointBall P L i x =
      {y : P | 0 ≤ i ∧ (leviGraph P L).edist x (Sum.inl y) ≤ (i.toNat : ℕ∞)} := by rfl

lemma lineSphere_def (i : ℤ) (x : P ⊕ L) :
    lineSphere P L i x =
      {y : L | 0 ≤ i ∧ (leviGraph P L).edist x (Sum.inr y) = (i.toNat : ℕ∞)} := by rfl

lemma lineBall_def (i : ℤ) (x : P ⊕ L) :
    lineBall P L i x =
      {y : L | 0 ≤ i ∧ (leviGraph P L).edist x (Sum.inr y) ≤ (i.toNat : ℕ∞)} := by rfl

@[simp, grind =]
lemma mem_gammaSphere_iff {i : ℤ} {x y : P ⊕ L} :
    y ∈ gammaSphere P L i x ↔ 0 ≤ i ∧ (leviGraph P L).edist x y = (i.toNat : ℕ∞) := by rfl

@[simp, grind =]
lemma mem_gammaBall_iff {i : ℤ} {x y : P ⊕ L} :
    y ∈ gammaBall P L i x ↔ 0 ≤ i ∧ (leviGraph P L).edist x y ≤ (i.toNat : ℕ∞) := by rfl

@[simp, grind =]
lemma mem_pointSphere_iff {i : ℤ} {x : P ⊕ L} {y : P} :
    y ∈ pointSphere P L i x ↔
      0 ≤ i ∧ (leviGraph P L).edist x (Sum.inl y) = (i.toNat : ℕ∞) := by rfl

@[simp, grind =]
lemma mem_pointBall_iff {i : ℤ} {x : P ⊕ L} {y : P} :
    y ∈ pointBall P L i x ↔
      0 ≤ i ∧ (leviGraph P L).edist x (Sum.inl y) ≤ (i.toNat : ℕ∞) := by rfl

@[simp, grind =]
lemma mem_lineSphere_iff {i : ℤ} {x : P ⊕ L} {y : L} :
    y ∈ lineSphere P L i x ↔
      0 ≤ i ∧ (leviGraph P L).edist x (Sum.inr y) = (i.toNat : ℕ∞) := by rfl

@[simp, grind =]
lemma mem_lineBall_iff {i : ℤ} {x : P ⊕ L} {y : L} :
    y ∈ lineBall P L i x ↔
      0 ≤ i ∧ (leviGraph P L).edist x (Sum.inr y) ≤ (i.toNat : ℕ∞) := by rfl

lemma gammaSphere_of_neg {i : ℤ} (hi : i < 0) (x : P ⊕ L) : gammaSphere P L i x = ∅ := by
  ext y; simp [not_le_of_gt hi]

lemma gammaBall_of_neg {i : ℤ} (hi : i < 0) (x : P ⊕ L) : gammaBall P L i x = ∅ := by
  ext y; simp [not_le_of_gt hi]

lemma pointSphere_of_neg {i : ℤ} (hi : i < 0) (x : P ⊕ L) : pointSphere P L i x = ∅ := by
  ext y; simp [not_le_of_gt hi]

lemma pointBall_of_neg {i : ℤ} (hi : i < 0) (x : P ⊕ L) : pointBall P L i x = ∅ := by
  ext y; simp [not_le_of_gt hi]

lemma lineSphere_of_neg {i : ℤ} (hi : i < 0) (x : P ⊕ L) : lineSphere P L i x = ∅ := by
  ext y; simp [not_le_of_gt hi]

lemma lineBall_of_neg {i : ℤ} (hi : i < 0) (x : P ⊕ L) : lineBall P L i x = ∅ := by
  ext y; simp [not_le_of_gt hi]

@[simp]
lemma gammaSphere_natCast_inl (p₀ : P) (r : ℕ) :
    gammaSphere P L (r : ℤ) (Sum.inl p₀) = leviSphere P L p₀ r := by
  ext y; simp [leviSphere_def]

@[simp]
lemma gammaSphere_zero (x : P ⊕ L) : gammaSphere P L 0 x = {x} := by
  ext y
  rw [mem_gammaSphere_iff, Set.mem_singleton_iff, Int.toNat_zero, Nat.cast_zero,
    SimpleGraph.edist_eq_zero_iff, eq_comm]
  simp

@[simp]
lemma gammaBall_zero (x : P ⊕ L) : gammaBall P L 0 x = {x} := by
  ext y
  simp only [mem_gammaBall_iff, Set.mem_singleton_iff, le_refl, true_and, Int.toNat_zero,
    Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff]
  exact eq_comm

@[simp]
lemma pointSphere_zero_inl (x : P) : pointSphere P L 0 (Sum.inl x) = {x} := by
  ext y
  rw [mem_pointSphere_iff, Set.mem_singleton_iff, Int.toNat_zero, Nat.cast_zero,
    SimpleGraph.edist_eq_zero_iff, Sum.inl.injEq, eq_comm]
  simp

@[simp]
lemma pointBall_zero_inl (x : P) : pointBall P L 0 (Sum.inl x) = {x} := by
  ext y
  simp only [mem_pointBall_iff, Set.mem_singleton_iff, le_refl, true_and, Int.toNat_zero,
    Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff, Sum.inl.injEq]
  exact eq_comm

@[simp]
lemma gammaSphere_one (x : P ⊕ L) :
    gammaSphere P L 1 x = {y : P ⊕ L | (leviGraph P L).Adj x y} := by
  ext y; simp [SimpleGraph.edist_eq_one_iff_adj]

@[simp]
lemma pointSphere_one_inr (l : L) :
    pointSphere P L 1 (Sum.inr l) = {p : P | p ∈ l} := by
  ext p; simp [SimpleGraph.edist_eq_one_iff_adj]

@[simp]
lemma lineSphere_one_inl (p : P) :
    lineSphere P L 1 (Sum.inl p) = {l : L | p ∈ l} := by
  ext l; simp [SimpleGraph.edist_eq_one_iff_adj]

lemma inl_mem_gammaSphere_iff {i : ℤ} {x : P ⊕ L} {p : P} :
    Sum.inl p ∈ gammaSphere P L i x ↔ p ∈ pointSphere P L i x := by rfl

lemma inl_mem_gammaBall_iff {i : ℤ} {x : P ⊕ L} {p : P} :
    Sum.inl p ∈ gammaBall P L i x ↔ p ∈ pointBall P L i x := by rfl

lemma inr_mem_gammaSphere_iff {i : ℤ} {x : P ⊕ L} {l : L} :
    Sum.inr l ∈ gammaSphere P L i x ↔ l ∈ lineSphere P L i x := by rfl

lemma inr_mem_gammaBall_iff {i : ℤ} {x : P ⊕ L} {l : L} :
    Sum.inr l ∈ gammaBall P L i x ↔ l ∈ lineBall P L i x := by rfl

lemma gammaSphere_subset_gammaBall (i : ℤ) (x : P ⊕ L) :
    gammaSphere P L i x ⊆ gammaBall P L i x :=
  fun _ ⟨hi, heq⟩ ↦ ⟨hi, heq.le⟩

lemma pointSphere_subset_pointBall (i : ℤ) (x : P ⊕ L) :
    pointSphere P L i x ⊆ pointBall P L i x :=
  fun _ ⟨hi, heq⟩ ↦ ⟨hi, heq.le⟩

lemma lineSphere_subset_lineBall (i : ℤ) (x : P ⊕ L) :
    lineSphere P L i x ⊆ lineBall P L i x :=
  fun _ ⟨hi, heq⟩ ↦ ⟨hi, heq.le⟩

lemma gammaBall_mono {i j : ℤ} (hij : i ≤ j) (x : P ⊕ L) :
    gammaBall P L i x ⊆ gammaBall P L j x :=
  fun _ ⟨hi, hle⟩ ↦ ⟨hi.trans hij, hle.trans (Nat.cast_le.mpr (Int.toNat_le_toNat hij))⟩

lemma pointBall_mono {i j : ℤ} (hij : i ≤ j) (x : P ⊕ L) :
    pointBall P L i x ⊆ pointBall P L j x :=
  fun _ ⟨hi, hle⟩ ↦ ⟨hi.trans hij, hle.trans (Nat.cast_le.mpr (Int.toNat_le_toNat hij))⟩

lemma lineBall_mono {i j : ℤ} (hij : i ≤ j) (x : P ⊕ L) :
    lineBall P L i x ⊆ lineBall P L j x :=
  fun _ ⟨hi, hle⟩ ↦ ⟨hi.trans hij, hle.trans (Nat.cast_le.mpr (Int.toNat_le_toNat hij))⟩

end MetricSets

/-! ### Section 3: Blocking Sets, Distance `d`-Traces, Perp-Geometry, Regularity, Embeddings -/

section BlockingTracesAndEmbeddings

/-- `B : Set P` is an *`𝒮`-blocking set* if `B ∩ S` is nonempty for every `S ∈ 𝒮`. -/
def IsFamilyBlockingSet {P : Type*} (𝒮 : Set (Set P)) (B : Set P) : Prop :=
  ∀ S ∈ 𝒮, (B ∩ S).Nonempty

/-- The family `𝒳 = {𝒫_{≤ 2m - 2}(v) | v ∈ 𝒫}` of near-antipodal point balls in a `(2 * m)`-gon. -/
def nearPointBalls (P L : Type*) [Membership P L] (m : ℕ) : Set (Set P) :=
  Set.range fun v : P ↦ pointBall P L (2 * (m : ℤ) - 2) (Sum.inl v)

/-- `B : Set P` is an *`𝒳`-blocking set* in a `(2 * m)`-gon if `B` meets `𝒫_{≤ 2m - 2}(v)` for
every point `v : P`. -/
def IsXBlockingSet (P L : Type*) [Membership P L] (m : ℕ) (B : Set P) : Prop :=
  IsFamilyBlockingSet (nearPointBalls P L m) B

/-- The *distance `d`-trace* `T_{d, x, y} = 𝒫_d(x) ∩ 𝒫_{2m - d}(y)`. -/
def distTrace (P L : Type*) [Membership P L] (m d : ℕ) (x y : P ⊕ L) : Set P :=
  pointSphere P L (d : ℤ) x ∩ pointSphere P L (2 * (m : ℤ) - (d : ℤ)) y

/-- `T : Set P` is a *distance `d`-trace* in a `(2 * m)`-gon if `1 ≤ d ≤ m`, `T` is nonempty, and
`T = T_{d, x, y}` for some opposite elements `x, y : P ⊕ L`. -/
def IsDistTrace (P L : Type*) [Membership P L] (m d : ℕ) (T : Set P) : Prop :=
  1 ≤ d ∧ d ≤ m ∧ T.Nonempty ∧
    ∃ x y : P ⊕ L, IsOpposite P L (2 * m) x y ∧ T = distTrace P L m d x y

/-- Point carrier `𝒫' = 𝒫_{≤ 2}(x)` of the perp-geometry at a point `x : P`. -/
abbrev PerpPoint (P L : Type*) [Membership P L] (x : P) : Type _ :=
  ↥(pointBall P L 2 (Sum.inl x))

/-- Line carrier `ℒ' = ℒ₁(x) ∪ {T_{2,x,y} | y ∈ 𝒫, y opposite x}` of the perp-geometry at `x`. -/
inductive PerpLine (P L : Type*) [Membership P L] (m : ℕ) (x : P) : Type _
  /-- A line of `ℒ₁(x)` (incident with `x` in `(P, L)`). -/
  | ofIncidentLine (l : L) (hl : x ∈ l)
  /-- A distance `2`-trace `T_{2,x,y}` determined by `x` and an opposite point `y`. -/
  | ofTrace (T : Set P)
      (hT : ∃ y : P, IsOpposite P L (2 * m) (Sum.inl x) (Sum.inl y) ∧
        T = distTrace P L m 2 (Sum.inl x) (Sum.inl y))

/-- Natural incidence on the perp-geometry `(PerpPoint P L x, PerpLine P L m x)`. -/
instance instMembershipPerpGeometry {P L : Type*} [Membership P L] {m : ℕ} {x : P} :
    Membership (PerpPoint P L x) (PerpLine P L m x) where
  mem ℓ p := match ℓ with
    | .ofIncidentLine l _ => (p : P) ∈ l
    | .ofTrace T _ => (p : P) ∈ T

/-- Line wrapper for the literal punctured perp-geometry on `𝒫₂(x)` (`main.tex`, line 629). -/
structure PuncturedPerpLine (P L : Type*) [Membership P L] (m : ℕ) (x : P) : Type _ where
  /-- Underlying perp-geometry line. -/
  line : PerpLine P L m x

/-- Natural incidence on the literal punctured set `𝒫₂(x)` with `PuncturedPerpLine P L m x`. -/
instance instMembershipPuncturedPerp {P L : Type*} [Membership P L] {m : ℕ} {x : P} :
    Membership ↥(pointSphere P L 2 (Sum.inl x)) (PuncturedPerpLine P L m x) where
  mem ℓ p := match ℓ.line with
    | .ofIncidentLine l _ => (p : P) ∈ l
    | .ofTrace T _ => (p : P) ∈ T

/-- A point `x : P` of a `(2 * m)`-gon is *projective* if its perp-geometry on `𝒫_{≤ 2}(x)` forms
a projective plane. -/
def IsProjectivePoint (P L : Type*) [Membership P L] (m : ℕ) (x : P) : Prop :=
  Nonempty (ProjectivePlane (PerpPoint P L x) (PerpLine P L m x))

/-- Literal punctured variant using `𝒫₂(x)` (`main.tex`, line 629), shown to be vacuous in
`DistanceTraces.lean`. -/
def IsPuncturedProjectivePoint (P L : Type*) [Membership P L] (m : ℕ) (x : P) : Prop :=
  Nonempty (ProjectivePlane ↥(pointSphere P L 2 (Sum.inl x)) (PuncturedPerpLine P L m x))

/-- Line carrier of an induced subgeometry `(P', L')` (`P' : Set P`, `L' : Set L`), carrying `P'`
as a type parameter so `Membership ↥P' (SubgeometryLine P P' L')` synthesizes unambiguously. -/
@[ext]
structure SubgeometryLine (P : Type*) {L : Type*} (_P' : Set P) (L' : Set L) where
  /-- Underlying line of `L`. -/
  val : L
  /-- Proof that `val ∈ L'`. -/
  property : val ∈ L'

/-- Induced incidence on `(↥P', SubgeometryLine P P' L')`. -/
instance instMembershipSubgeometryLine {P L : Type*} [Membership P L]
    {P' : Set P} {L' : Set L} : Membership ↥P' (SubgeometryLine P P' L') where
  mem l p := (p : P) ∈ l.val

/-- A weak generalised `(2 * m)`-gon of order `(s, t)` is *regular* (`main.tex`, line 219) if every
pair of opposite points is contained in a `(1, t)`-subpolygon. -/
def IsRegularPolygon (P L : Type*) [Membership P L] (m t : ℕ) : Prop :=
  ∀ x y : P, IsOpposite P L (2 * m) (Sum.inl x) (Sum.inl y) →
    ∃ (P' : Set P) (L' : Set L), x ∈ P' ∧ y ∈ P' ∧
      IsWeakGeneralizedPolygon ↥P' (SubgeometryLine P P' L') (2 * m) ∧
      HasPolygonOrder ↥P' (SubgeometryLine P P' L') 1 t

/-- Projective lines of `PG(k, q) = ℙ K V`, i.e., projective subspaces of vector-space rank `2`. -/
@[ext]
structure ProjectiveLine (K V : Type*) [DivisionRing K] [AddCommGroup V] [Module K V] where
  /-- Underlying `2`-dimensional subspace of `ℙ K V`. -/
  val : Projectivization.Subspace K V
  /-- Proof that the underlying linear subspace has rank `2`. -/
  finrank_eq_two : Module.finrank K val.submodule = 2

/-- Incidence of projective points `ℙ K V` on projective lines `ProjectiveLine K V`. -/
instance instMembershipProjectiveLine {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] : Membership (Projectivization K V) (ProjectiveLine K V) where
  mem L p := p ∈ L.val

/-- A *full embedding* (`main.tex`, lines 252–254) of a point-line geometry `(P, L)` into `(P', L')`
consists of injective point and line maps preserving and reflecting incidence such that every
ambient point on an embedded line lies in the image of `P`. -/
structure FullEmbedding (P L P' L' : Type*) [Membership P L] [Membership P' L'] where
  /-- Injection of points into the ambient point set. -/
  pointMap : P ↪ P'
  /-- Injection of lines into the ambient line set. -/
  lineMap : L ↪ L'
  /-- Incidence preservation and reflection. -/
  mem_iff : ∀ {p : P} {l : L}, pointMap p ∈ lineMap l ↔ p ∈ l
  /-- Fullness: all ambient points on an embedded line belong to `P`. -/
  full : ∀ {l : L} {p' : P'}, p' ∈ lineMap l → ∃ p : P, pointMap p = p'

section BlockingAndTraceAPI

variable {P L : Type*} [Membership P L]

lemma isFamilyBlockingSet_def {𝒮 : Set (Set P)} {B : Set P} :
    IsFamilyBlockingSet 𝒮 B ↔ ∀ S ∈ 𝒮, (B ∩ S).Nonempty := by rfl

@[simp, grind =]
lemma isFamilyBlockingSet_iff {𝒮 : Set (Set P)} {B : Set P} :
    IsFamilyBlockingSet 𝒮 B ↔ ∀ S ∈ 𝒮, (B ∩ S).Nonempty := by rfl

lemma nearPointBalls_def (m : ℕ) :
    nearPointBalls P L m =
      Set.range fun v : P ↦ pointBall P L (2 * (m : ℤ) - 2) (Sum.inl v) := by rfl

lemma isXBlockingSet_def (m : ℕ) (B : Set P) :
    IsXBlockingSet P L m B ↔ IsFamilyBlockingSet (nearPointBalls P L m) B := by rfl

@[simp, grind =]
lemma isXBlockingSet_iff {m : ℕ} {B : Set P} :
    IsXBlockingSet P L m B ↔
      ∀ v : P, (B ∩ pointBall P L (2 * (m : ℤ) - 2) (Sum.inl v)).Nonempty := by
  simp [IsXBlockingSet, IsFamilyBlockingSet, nearPointBalls]

lemma distTrace_def (m d : ℕ) (x y : P ⊕ L) :
    distTrace P L m d x y =
      pointSphere P L (d : ℤ) x ∩ pointSphere P L (2 * (m : ℤ) - (d : ℤ)) y := by rfl

@[simp, grind =]
lemma mem_distTrace_iff {m d : ℕ} {x y : P ⊕ L} {z : P} :
    z ∈ distTrace P L m d x y ↔
      z ∈ pointSphere P L (d : ℤ) x ∧ z ∈ pointSphere P L (2 * (m : ℤ) - (d : ℤ)) y := by rfl

lemma isDistTrace_def (m d : ℕ) (T : Set P) :
    IsDistTrace P L m d T ↔
      1 ≤ d ∧ d ≤ m ∧ T.Nonempty ∧
        ∃ x y : P ⊕ L, IsOpposite P L (2 * m) x y ∧ T = distTrace P L m d x y := by rfl

@[simp, grind =]
lemma isDistTrace_iff {m d : ℕ} {T : Set P} :
    IsDistTrace P L m d T ↔
      1 ≤ d ∧ d ≤ m ∧ T.Nonempty ∧
        ∃ x y : P ⊕ L, IsOpposite P L (2 * m) x y ∧ T = distTrace P L m d x y := by rfl

@[simp]
lemma mem_perpLine_ofIncidentLine_iff {m : ℕ} {x : P} {p : PerpPoint P L x} {l : L}
    (hl : x ∈ l) : p ∈ PerpLine.ofIncidentLine (m := m) l hl ↔ (p : P) ∈ l := by rfl

@[simp]
lemma mem_perpLine_ofTrace_iff {m : ℕ} {x : P} {p : PerpPoint P L x} {T : Set P} (hT) :
    p ∈ PerpLine.ofTrace (L := L) (m := m) (x := x) T hT ↔ (p : P) ∈ T := by rfl

@[simp]
lemma mem_puncturedPerpLine_ofIncidentLine_iff {m : ℕ} {x : P}
    {p : ↥(pointSphere P L 2 (Sum.inl x))} {l : L} (hl : x ∈ l) :
    p ∈ (⟨PerpLine.ofIncidentLine l hl⟩ : PuncturedPerpLine P L m x) ↔ (p : P) ∈ l := by rfl

@[simp]
lemma mem_puncturedPerpLine_ofTrace_iff {m : ℕ} {x : P}
    {p : ↥(pointSphere P L 2 (Sum.inl x))} {T : Set P} (hT) :
    p ∈ (⟨PerpLine.ofTrace T hT⟩ : PuncturedPerpLine P L m x) ↔ (p : P) ∈ T := by rfl

lemma isProjectivePoint_def (m : ℕ) (x : P) :
    IsProjectivePoint P L m x ↔
      Nonempty (ProjectivePlane (PerpPoint P L x) (PerpLine P L m x)) := by rfl

lemma isPuncturedProjectivePoint_def (m : ℕ) (x : P) :
    IsPuncturedProjectivePoint P L m x ↔
      Nonempty (ProjectivePlane ↥(pointSphere P L 2 (Sum.inl x))
        (PuncturedPerpLine P L m x)) := by rfl

/-- Canonical equivalence between `SubgeometryLine P P' L'` and `↥L'`. -/
def subgeometryLineEquiv (P : Type*) {L : Type*} (P' : Set P) (L' : Set L) :
    SubgeometryLine P P' L' ≃ ↥L' where
  toFun l := ⟨l.val, l.property⟩
  invFun l := ⟨l.1, l.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
lemma mem_subgeometryLine_iff {P' : Set P} {L' : Set L} {p : ↥P'}
    {l : SubgeometryLine P P' L'} : p ∈ l ↔ (p : P) ∈ l.val := by rfl

lemma isRegularPolygon_def (m t : ℕ) :
    IsRegularPolygon P L m t ↔
      ∀ x y : P, IsOpposite P L (2 * m) (Sum.inl x) (Sum.inl y) →
        ∃ (P' : Set P) (L' : Set L), x ∈ P' ∧ y ∈ P' ∧
          IsWeakGeneralizedPolygon ↥P' (SubgeometryLine P P' L') (2 * m) ∧
          HasPolygonOrder ↥P' (SubgeometryLine P P' L') 1 t := by rfl

@[simp]
lemma mem_projectiveLine_iff {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {p : Projectivization K V} {L : ProjectiveLine K V} : p ∈ L ↔ p ∈ L.val := by rfl

end BlockingAndTraceAPI

end BlockingTracesAndEmbeddings

/-! ### Section 4: Linear Codes, Weighted Vectors, and Covering -/

section CodesAndWeightedVectors

/-- Indicator function `𝔦_S : P → F` of a point subset `S : Set P`. -/
noncomputable def setIndicator (F : Type*) [Zero F] [One F] {P : Type*} (S : Set P) : P → F :=
  by classical exact S.indicator 1

/-- Incidence vector `𝔦_L : P → F` of a line `l : L` (`main.tex`, line 196). -/
noncomputable def lineIndicator (F : Type*) [Zero F] [One F] (P : Type*) {L : Type*}
    [Membership P L] (l : L) : P → F :=
  setIndicator F {p : P | p ∈ l}

/-- The `F`-ary linear code `ℭ_F(Γ)` of a point-line geometry `(P, L)`, generated by the line
incidence vectors `{𝔦_L | L ∈ ℒ}`. -/
noncomputable def polygonCode (F P L : Type*) [Semiring F] [Membership P L] :
    TauCeti.LinearCode F P :=
  Submodule.span F (Set.range (lineIndicator F P (L := L)))

/-- Alternating geometric partial sum `∑_{j = 0}^n (-s)^j` in `F`. -/
def altGeomSum (F : Type*) [CommRing F] (s n : ℕ) : F :=
  ∑ j ∈ Finset.range (n + 1), (-(s : F)) ^ j

/-- Weighted point vector `𝔠_v : P → F`:
`𝔠_v = ∑_{k = 0}^{m - 1} (∑_{j = 0}^{m - k - 1} (-s)^j) 𝔦_{𝒫_{2k}(v)}`. -/
noncomputable def weightedPointVec (F : Type*) [CommRing F] (P L : Type*) [Membership P L]
    (m s : ℕ) (v : P) : P → F :=
  ∑ k ∈ Finset.range m,
    altGeomSum F s (m - 1 - k) • setIndicator F (pointSphere P L (2 * (k : ℤ)) (Sum.inl v))

/-- A line `l : L` is *covered* by `f : P → F` (`main.tex`, lines 747–750) if `f v ≠ 0` for every
point `v ∈ l`. -/
def IsCoveredBy {F P L : Type*} [Zero F] [Membership P L] (l : L) (f : P → F) : Prop :=
  ∀ v : P, v ∈ l → f v ≠ 0

section CodeAPI

variable {F P L : Type*} [Membership P L]

lemma setIndicator_def [Zero F] [One F] (S : Set P) :
    setIndicator F S = (by classical exact S.indicator 1) := by rfl

lemma setIndicator_apply_of_mem [Zero F] [One F] {S : Set P} {p : P} (hp : p ∈ S) :
    setIndicator F S p = 1 := by
  classical simp [setIndicator, hp]

lemma setIndicator_apply_of_notMem [Zero F] [One F] {S : Set P} {p : P} (hp : p ∉ S) :
    setIndicator F S p = 0 := by
  classical simp [setIndicator, hp]

@[simp]
lemma setIndicator_empty [Zero F] [One F] : setIndicator F (∅ : Set P) = 0 := by
  ext p; exact setIndicator_apply_of_notMem (Set.notMem_empty p)

@[simp]
lemma support_setIndicator [Zero F] [One F] [NeZero (1 : F)] (S : Set P) :
    Function.support (setIndicator F S) = S := by
  ext p
  by_cases hp : p ∈ S
  · simp [Function.mem_support, setIndicator_apply_of_mem hp, one_ne_zero, hp]
  · simp [Function.mem_support, setIndicator_apply_of_notMem hp, hp]

lemma mul_setIndicator_support [MulZeroOneClass F] (f : P → F) :
    f * setIndicator F (Function.support f) = f := by
  ext p
  by_cases hp : f p = 0
  · simp [hp, setIndicator_apply_of_notMem]
  · simp [setIndicator_apply_of_mem (Function.mem_support.mpr hp)]

lemma setIndicator_support_mul [MulZeroOneClass F] (f : P → F) :
    setIndicator F (Function.support f) * f = f := by
  ext p
  by_cases hp : f p = 0
  · simp [hp, setIndicator_apply_of_notMem]
  · simp [setIndicator_apply_of_mem (Function.mem_support.mpr hp)]

@[simp]
lemma setIndicator_mul_setIndicator [MulZeroOneClass F] (X Y : Set P) :
    setIndicator F X * setIndicator F Y = setIndicator F (X ∩ Y) := by
  ext p
  by_cases hx : p ∈ X <;> by_cases hy : p ∈ Y <;>
    simp [hx, hy, setIndicator_apply_of_mem, setIndicator_apply_of_notMem]

lemma lineIndicator_def [Zero F] [One F] (l : L) :
    lineIndicator F P l = setIndicator F {p : P | p ∈ l} := by rfl

lemma lineIndicator_eq_setIndicator_pointSphere [Zero F] [One F] (l : L) :
    lineIndicator F P l = setIndicator F (pointSphere P L 1 (Sum.inr l)) := by
  rw [pointSphere_one_inr, lineIndicator]

lemma lineIndicator_apply_of_mem [Zero F] [One F] {l : L} {p : P} (hp : p ∈ l) :
    lineIndicator F P l p = 1 :=
  setIndicator_apply_of_mem hp

lemma lineIndicator_apply_of_notMem [Zero F] [One F] {l : L} {p : P} (hp : p ∉ l) :
    lineIndicator F P l p = 0 :=
  setIndicator_apply_of_notMem hp

@[simp]
lemma support_lineIndicator [Zero F] [One F] [NeZero (1 : F)] (l : L) :
    Function.support (lineIndicator F P l) = {p : P | p ∈ l} :=
  support_setIndicator _

lemma polygonCode_def [Semiring F] :
    polygonCode F P L = Submodule.span F (Set.range (lineIndicator F P (L := L))) := by rfl

lemma lineIndicator_mem_polygonCode [Semiring F] (l : L) :
    lineIndicator F P l ∈ polygonCode F P L :=
  Submodule.subset_span ⟨l, rfl⟩

lemma mem_euclideanDual_polygonCode_iff [CommSemiring F] [Fintype P] {f : P → F} :
    f ∈ Submodule.euclideanDual (polygonCode F P L) ↔
      ∀ l : L, lineIndicator F P l ⬝ᵥ f = 0 := by
  rw [polygonCode_def, Submodule.mem_euclideanDual_span]
  simp

lemma altGeomSum_def [CommRing F] (s n : ℕ) :
    altGeomSum F s n = ∑ j ∈ Finset.range (n + 1), (-(s : F)) ^ j := by rfl

@[simp]
lemma altGeomSum_zero [CommRing F] (s : ℕ) : altGeomSum F s 0 = 1 := by
  simp [altGeomSum]

lemma altGeomSum_succ [CommRing F] (s n : ℕ) :
    altGeomSum F s (n + 1) = 1 - (s : F) * altGeomSum F s n := by
  rw [altGeomSum, Finset.sum_range_succ', pow_zero]
  have hsum : ∑ k ∈ Finset.range (n + 1), (-(s : F)) ^ (k + 1) =
      -(s : F) * ∑ k ∈ Finset.range (n + 1), (-(s : F)) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ']
  rw [hsum, ← altGeomSum]
  ring

lemma altGeomSum_add_mul_eq_one [CommRing F] (s n : ℕ) :
    altGeomSum F s (n + 1) + (s : F) * altGeomSum F s n = 1 := by
  rw [altGeomSum_succ]; ring

lemma weightedPointVec_def [CommRing F] (m s : ℕ) (v : P) :
    weightedPointVec F P L m s v =
      ∑ k ∈ Finset.range m,
        altGeomSum F s (m - 1 - k) •
          setIndicator F (pointSphere P L (2 * (k : ℤ)) (Sum.inl v)) := by rfl

lemma weightedPointVec_apply_of_edist_eq_two_mul [CommRing F] {m s k : ℕ} {v w : P} (hk : k < m)
    (hed : (leviGraph P L).edist (Sum.inl v) (Sum.inl w) = (2 * k : ℕ)) :
    weightedPointVec F P L m s v w = altGeomSum F s (m - 1 - k) := by
  rw [weightedPointVec, Finset.sum_apply, Finset.sum_eq_single k]
  · simp only [Pi.smul_apply, smul_eq_mul]
    have hmem : w ∈ pointSphere P L (2 * (k : ℤ)) (Sum.inl v) := by
      rw [mem_pointSphere_iff]
      refine ⟨by positivity, ?_⟩
      have htoNat : (2 * (k : ℤ)).toNat = 2 * k := by omega
      rw [htoNat]; exact hed
    rw [setIndicator_apply_of_mem hmem, mul_one]
  · intro j _ hjk
    simp only [Pi.smul_apply, smul_eq_mul]
    have hnot : w ∉ pointSphere P L (2 * (j : ℤ)) (Sum.inl v) := by
      rw [mem_pointSphere_iff, not_and_or]
      right
      have htoNat : (2 * (j : ℤ)).toNat = 2 * j := by omega
      rw [htoNat, hed]
      exact fun h ↦ hjk (by have := Nat.cast_injective h; omega)
    rw [setIndicator_apply_of_notMem hnot, mul_zero]
  · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hk))

lemma weightedPointVec_apply_of_notMem_pointBall [CommRing F] {m s : ℕ} {v w : P}
    (hw : w ∉ pointBall P L (2 * (m : ℤ) - 2) (Sum.inl v)) :
    weightedPointVec F P L m s v w = 0 := by
  rw [weightedPointVec, Finset.sum_apply]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkm : k < m := Finset.mem_range.mp hk
  simp only [Pi.smul_apply, smul_eq_mul]
  have hnot : w ∉ pointSphere P L (2 * (k : ℤ)) (Sum.inl v) := fun hmem ↦
    hw (pointBall_mono (by omega) (Sum.inl v) (pointSphere_subset_pointBall _ _ hmem))
  rw [setIndicator_apply_of_notMem hnot, mul_zero]

lemma support_weightedPointVec_subset [CommRing F] (m s : ℕ) (v : P) :
    Function.support (weightedPointVec F P L m s v) ⊆
      pointBall P L (2 * (m : ℤ) - 2) (Sum.inl v) := by
  intro w hw
  by_contra hnot
  exact hw (weightedPointVec_apply_of_notMem_pointBall hnot)

lemma isCoveredBy_def [Zero F] (l : L) (f : P → F) :
    IsCoveredBy l f ↔ ∀ v : P, v ∈ l → f v ≠ 0 := by rfl

@[simp, grind =]
lemma isCoveredBy_iff [Zero F] {l : L} {f : P → F} :
    IsCoveredBy l f ↔ ∀ v : P, v ∈ l → f v ≠ 0 := by rfl

lemma isCoveredBy_iff_ncard_support {s t : ℕ} [Semiring F]
    [HasPolygonOrder P L s t] {l : L} {f : P → F} :
    IsCoveredBy l f ↔ (Function.support (lineIndicator F P l * f)).ncard = s + 1 := by
  have hfin : {v : P | v ∈ l}.Finite := HasPolygonOrder.finite_pointsOn_set (s := s) (t := t) l
  have hsub : Function.support (lineIndicator F P l * f) ⊆ {v : P | v ∈ l} := by
    intro v hv
    rw [Function.mem_support, Pi.mul_apply] at hv
    by_contra hnot
    have hnot' : v ∉ l := hnot
    exact hv (by rw [lineIndicator_apply_of_notMem hnot', zero_mul])
  constructor
  · intro hcov
    have heq : Function.support (lineIndicator F P l * f) = {v : P | v ∈ l} :=
      Set.Subset.antisymm hsub fun v hv ↦ by
        have hv' : v ∈ l := hv
        rw [Function.mem_support, Pi.mul_apply, lineIndicator_apply_of_mem hv', one_mul]
        exact hcov v hv'
    rw [heq, HasPolygonOrder.ncard_pointsOn (s := s) (t := t) l]
  · intro hcard
    have heq : Function.support (lineIndicator F P l * f) = {v : P | v ∈ l} :=
      Set.eq_of_subset_of_ncard_le hsub
        (by rw [hcard, HasPolygonOrder.ncard_pointsOn (s := s) (t := t) l]) hfin
    intro v hv
    have hv_sup : v ∈ Function.support (lineIndicator F P l * f) := heq.symm ▸ hv
    rw [Function.mem_support, Pi.mul_apply, lineIndicator_apply_of_mem hv, one_mul] at hv_sup
    exact hv_sup

lemma ncard_support_eq_hammingNorm [Zero F] [DecidableEq F] [Fintype P] (f : P → F) :
    (Function.support f).ncard = hammingNorm f := by
  classical
  have hsup : Function.support f = ↑(Finset.univ.filter fun p : P ↦ f p ≠ 0) := by
    ext p; simp [Function.mem_support]
  rw [hsup, Set.ncard_coe_finset]; rfl

end CodeAPI

end CodesAndWeightedVectors

end Papers.arxiv_2511_07697
