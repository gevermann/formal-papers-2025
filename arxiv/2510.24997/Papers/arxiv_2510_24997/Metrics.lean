module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Gemaledin, Iusuf Gemaledin, "An
   Elementary Expository Study: From Metric Spaces to Hilbert Spaces", arXiv:2510.24997,
   https://arxiv.org/abs/2510.24997. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.UniformSpace.Premetric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Metrics and Metric Spaces (Sections 2--3)

Lean 4 formalization of Sections 2 ("Metrics") and 3 ("Metric Spaces") of Ismail Gemaledin and
Iusuf Gemaledin, *An Elementary Expository Study: From Metric Spaces to Hilbert Spaces*
(`arXiv:2510.24997`), verified under standard Lean axioms.

## Main declarations

- Section 2 (Metrics): `IsPseudoMetricDist`, `IsMetricDist`, `metricSpaceOfIsMetricDist`,
  `metricSpace_iff_isMetricDist`, `usualRealDist`, `euclidean2Dist`, `euclidean2ProdDist`,
  `scaledDist`, `scaledMetricSpace`, `discreteDist`, `discreteMetricSpace`, `euclideanDist`,
  `euclideanNorm`, `euclideanMetricSpaceFin`, `abs_sub_le_dist_euclidean`,
  `dist_euclidean_le_sqrt_mul_piLpTop`, `dist_euclidean_le_sqrt_mul_sup'`, `squareDist`,
  `squareMetricSpaceFin`.
- Section 3 (Metric Spaces): `manhattanDist`, `manhattanMetricSpaceFin2`,
  `boundedQuotientDist`, `boundedQuotientMetricSpace`, `ratDist`, `ratDist_eq_dist`,
  `ratDist_eq_real_dist`, `isMetricDist_ratDist`, `isBounded_iff_exists_dist_le`,
  `isLUB_dist_of_nonempty_isBounded`, `diam_eq_sSup_of_nonempty_isBounded`, `stdBoundedDist`,
  `stdBoundedMetricSpace`, `stdBoundedMetricSpace_topology_eq`, `metric_topologicalSpace_le_iff`,
  `GenerateSameTopology`, `generateSameTopology_euclidean_square`,
  `squareMetricSpaceFin_topology_eq_pi`, `euclideanMetricSpaceFin_topology_eq_pi`,
  `manhattanMetricSpaceFin2_topology_eq_pi`, `piLp2MetricSpaceFin`, `piLpTopMetricSpaceFin`,
  `piLp1MetricSpaceFin2`, `euclidean2_ball_zero_one`, `square2_ball_zero_one`,
  `manhattan2_ball_zero_one`, `prodNatDist`, `prodNatMetricSpace`, `prodNatMetricSpaceRaw`,
  `prodNatMetricSpace_topology_eq_pi`, `prodNatMetricSpaceRaw_topology_eq_pi`.

## Source correspondence

- Section 2 (`Metrics`): metric and pseudometric axioms (reusing the canonical
  `QuasiUniformity.IsPseudometric` and `QuasiUniformity.IsMetricDist` predicates), usual metrics
  on `ℝ` and `ℝ²`, positive-scaled metrics, discrete (trivial) metric, Euclidean metric and norm
  on `ℝⁿ`, coordinatewise Euclidean vs. supremum bounds, and square (supremum) metric on `ℝ²`
  and `ℝⁿ`. The opening prose of Section 2 highlights `d x x = 0` for pseudometrics prior to the
  full axiomatization in Section 4 (`PseudoMetrics.lean`), and coordinate indices follow Lean's
  0-based `Fin n` and `ℕ` (`i + 1`) indexing.
- Section 3 (`Metric Spaces`): metric spaces, Manhattan metric on `ℝ²`, bounded quotient metric
  `d / (1 + d)` on `ℝ²` and general metric spaces, rational restriction metric on `ℚ`,
  boundedness and diameter of nonempty bounded sets, standard bounded metric `min d 1` and its
  topological equivalence to `d`, open-ball criterion for metric topology comparison, equivalent
  metrics, coincidence of Euclidean, square, Manhattan, and product topologies on `ℝⁿ` and `ℝ²`
  with unit-ball shapes, and the countable product metric on `ℕ → ℝ` inducing the product
  topology.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_24997

open Filter Metric Set Topology

private lemma min_one_lt_of_le_one {a b : ℝ} (h1 : min a 1 < b) (hb : b ≤ 1) : a < b := by
  have hlt1 : min a 1 < 1 := lt_of_lt_of_le h1 hb
  have hmin_eq : min a 1 = a := by
    rcases le_or_gt a 1 with h | h
    · exact min_eq_left h
    · exfalso
      have h1' : min a 1 = 1 := min_eq_right h.le
      linarith
  rwa [← hmin_eq]

/-! ## Section 2: Metrics -/

section MetricAxioms

/-- A function `d : X → X → ℝ` satisfies the pseudometric axioms if `d x x = 0`, `d` is
symmetric, and `d` satisfies the triangle inequality. Reuses the canonical
`QuasiUniformity.IsPseudometric` predicate. -/
abbrev IsPseudoMetricDist {X : Type*} (d : X → X → ℝ) : Prop :=
  QuasiUniformity.IsPseudometric d

/-- Equivalence characterizing `IsPseudoMetricDist`. -/
lemma isPseudoMetricDist_iff {X : Type*} (d : X → X → ℝ) :
    IsPseudoMetricDist d ↔
      (∀ x : X, d x x = 0) ∧ (∀ x y : X, d x y = d y x) ∧
        (∀ x y z : X, d x z ≤ d x y + d y z) := by
  constructor
  · intro h
    exact ⟨h.isQuasiPseudometric.isPremetric.self, h.symm, h.isQuasiPseudometric.triangle⟩
  · rintro ⟨h1, h2, h3⟩
    have hnonneg : ∀ x y : X, 0 ≤ d x y := fun x y ↦ by
      have h2' : 0 ≤ 2 * d x y := by
        calc
          0 = d x x := (h1 x).symm
          _ ≤ d x y + d y x := h3 x y x
          _ = 2 * d x y := by rw [h2 y x, two_mul]
      linarith
    exact ⟨⟨⟨hnonneg, h1⟩, h3⟩, h2⟩

/-- Every pseudometric distance function is nonnegative. -/
lemma IsPseudoMetricDist.nonneg {X : Type*} {d : X → X → ℝ} (hd : IsPseudoMetricDist d)
    (x y : X) : 0 ≤ d x y :=
  hd.isQuasiPseudometric.isPremetric.nonneg x y

/-- The distance function of a Mathlib `PseudoMetricSpace` satisfies `IsPseudoMetricDist`. -/
lemma isPseudoMetricDist_dist {X : Type*} [PseudoMetricSpace X] :
    IsPseudoMetricDist (dist : X → X → ℝ) :=
  QuasiUniformity.isPseudometric_dist X

/-- Construct a `PseudoMetricSpace` from a distance function satisfying `IsPseudoMetricDist`. -/
@[instance_reducible]
noncomputable def pseudoMetricSpaceOfIsPseudoMetricDist {X : Type*} (d : X → X → ℝ)
    (hd : IsPseudoMetricDist d) : PseudoMetricSpace X where
  dist := d
  dist_self := hd.isQuasiPseudometric.isPremetric.self
  dist_comm := hd.symm
  dist_triangle := hd.isQuasiPseudometric.triangle

/-- A function `d : X → X → ℝ` satisfies the four metric axioms: nonnegativity, separation of
distinct points (`d x y = 0 ↔ x = y`), symmetry, and the triangle inequality. Reuses the
canonical `QuasiUniformity.IsMetricDist` predicate. -/
abbrev IsMetricDist {X : Type*} (d : X → X → ℝ) : Prop :=
  QuasiUniformity.IsMetricDist d

/-- Equivalence characterizing `IsMetricDist`. -/
lemma isMetricDist_iff {X : Type*} (d : X → X → ℝ) :
    IsMetricDist d ↔
      (∀ x y : X, 0 ≤ d x y) ∧ (∀ x y : X, d x y = 0 ↔ x = y) ∧
        (∀ x y : X, d x y = d y x) ∧ (∀ x y z : X, d x z ≤ d x y + d y z) := by
  constructor
  · intro h
    refine ⟨h.isPseudometric.isQuasiPseudometric.isPremetric.nonneg, fun x y ↦ ?_,
      h.isPseudometric.symm, h.isPseudometric.isQuasiPseudometric.triangle⟩
    exact ⟨fun h0 ↦ h.eq_of_eq_zero h0,
      fun hxy ↦ hxy ▸ h.isPseudometric.isQuasiPseudometric.isPremetric.self x⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨⟨h1, fun x ↦ (h2 x x).mpr rfl⟩, h4⟩, h3⟩, fun _ _ h0 ↦ (h2 _ _).mp h0⟩

/-- Reflexivity `d x x = 0` follows immediately from the separation axiom of `IsMetricDist`. -/
lemma IsMetricDist.self {X : Type*} {d : X → X → ℝ} (hd : IsMetricDist d) (x : X) :
    d x x = 0 :=
  hd.isPseudometric.isQuasiPseudometric.isPremetric.self x

/-- Every metric distance function is in particular a pseudometric distance function. -/
lemma IsMetricDist.toIsPseudoMetricDist {X : Type*} {d : X → X → ℝ} (hd : IsMetricDist d) :
    IsPseudoMetricDist d :=
  hd.isPseudometric

/-- The distance function of a Mathlib `MetricSpace` satisfies `IsMetricDist`. -/
lemma isMetricDist_dist {X : Type*} [MetricSpace X] : IsMetricDist (dist : X → X → ℝ) :=
  QuasiUniformity.isMetricDist_dist X

/-- Construct a `MetricSpace` on `X` from a distance function satisfying `IsMetricDist`. -/
@[instance_reducible]
noncomputable def metricSpaceOfIsMetricDist {X : Type*} (d : X → X → ℝ)
    (hd : IsMetricDist d) : MetricSpace X where
  dist := d
  dist_self := hd.isPseudometric.isQuasiPseudometric.isPremetric.self
  dist_comm := hd.isPseudometric.symm
  dist_triangle := hd.isPseudometric.isQuasiPseudometric.triangle
  eq_of_dist_eq_zero h := hd.eq_of_eq_zero h

/-- The underlying distance function of `metricSpaceOfIsMetricDist d hd` is `d`. -/
lemma metricSpaceOfIsMetricDist_dist {X : Type*} (d : X → X → ℝ) (hd : IsMetricDist d)
    (x y : X) : @dist X (metricSpaceOfIsMetricDist d hd).toDist x y = d x y :=
  rfl

/-- A function `d : X → X → ℝ` is the distance function of a `MetricSpace` structure on `X`
if and only if `IsMetricDist d`. -/
theorem metricSpace_iff_isMetricDist {X : Type*} (d : X → X → ℝ) :
    (∃ m : MetricSpace X, @dist X m.toDist = d) ↔ IsMetricDist d := by
  refine ⟨?_, fun hd ↦ ⟨metricSpaceOfIsMetricDist d hd, rfl⟩⟩
  rintro ⟨m, rfl⟩
  exact @isMetricDist_dist X m

end MetricAxioms

section ExamplesSec2

/-- The usual metric on `ℝ`: `|x - y|`. -/
def usualRealDist (x y : ℝ) : ℝ := |x - y|

/-- Unfolding lemma for `usualRealDist`. -/
lemma usualRealDist_def (x y : ℝ) : usualRealDist x y = |x - y| := rfl

/-- `usualRealDist` agrees with Mathlib's `dist` on `ℝ`. -/
lemma usualRealDist_eq_dist (x y : ℝ) : usualRealDist x y = dist x y := rfl

/-- The usual distance on `ℝ` satisfies `IsMetricDist`. -/
theorem isMetricDist_usualRealDist : IsMetricDist usualRealDist :=
  isMetricDist_dist

/-- The usual Euclidean metric on `Fin 2 → ℝ`. -/
noncomputable def euclidean2Dist (x y : Fin 2 → ℝ) : ℝ :=
  √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)

/-- Unfolding lemma for `euclidean2Dist`. -/
lemma euclidean2Dist_def (x y : Fin 2 → ℝ) :
    euclidean2Dist x y = √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) :=
  rfl

/-- On `EuclideanSpace ℝ (Fin 2)`, Mathlib's `dist` equals the planar Euclidean formula. -/
theorem euclidean2Dist_eq_dist (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y = √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

/-- `euclidean2Dist` agrees with `dist` on `EuclideanSpace ℝ (Fin 2)`. -/
lemma euclidean2Dist_eq_piLp_dist (x y : Fin 2 → ℝ) :
    euclidean2Dist x y = dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) :=
  (euclidean2Dist_eq_dist (WithLp.toLp 2 x) (WithLp.toLp 2 y)).symm

/-- The usual planar Euclidean metric satisfies `IsMetricDist`. -/
theorem isMetricDist_euclidean2Dist : IsMetricDist euclidean2Dist := by
  refine (isMetricDist_iff _).mpr ⟨fun x y ↦ Real.sqrt_nonneg _, fun x y ↦ ?_, fun x y ↦ ?_,
    fun x y z ↦ ?_⟩
  · simp only [euclidean2Dist_eq_piLp_dist, dist_eq_zero]
    exact ⟨fun h ↦ funext fun i ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) h,
      fun h ↦ congrArg (WithLp.toLp 2) h⟩
  · simp only [euclidean2Dist_eq_piLp_dist, dist_comm]
  · simp only [euclidean2Dist_eq_piLp_dist]
    exact dist_triangle _ _ _

/-- The usual planar Euclidean metric on `ℝ × ℝ`. -/
noncomputable def euclidean2ProdDist (a b : ℝ × ℝ) : ℝ :=
  √((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2)

/-- `euclidean2ProdDist` agrees with `euclidean2Dist` under the canonical identification
`ℝ × ℝ → Fin 2 → ℝ`. -/
lemma euclidean2ProdDist_eq (a b : ℝ × ℝ) :
    euclidean2ProdDist a b = euclidean2Dist ![a.1, a.2] ![b.1, b.2] :=
  rfl

/-- The planar Euclidean metric on `ℝ × ℝ` satisfies `IsMetricDist`. -/
theorem isMetricDist_euclidean2ProdDist : IsMetricDist euclidean2ProdDist := by
  have hinj : Function.Injective (fun a : ℝ × ℝ ↦ ![a.1, a.2]) := by
    intro a b hab
    ext
    · exact congrFun hab 0
    · exact congrFun hab 1
  obtain ⟨hnonneg, heq0, hcomm, htri⟩ := (isMetricDist_iff _).mp isMetricDist_euclidean2Dist
  simp only [isMetricDist_iff, euclidean2ProdDist_eq]
  refine ⟨fun a b ↦ hnonneg _ _, fun a b ↦ ?_, fun a b ↦ hcomm _ _,
    fun a b c ↦ htri _ _ _⟩
  exact (heq0 ![a.1, a.2] ![b.1, b.2]).trans hinj.eq_iff

/-- Positive scaling of a distance function by a scalar `k`. -/
def scaledDist (k : ℝ) {X : Type*} (d : X → X → ℝ) (x y : X) : ℝ :=
  k * d x y

/-- Unfolding lemma for `scaledDist`. -/
lemma scaledDist_def (k : ℝ) {X : Type*} (d : X → X → ℝ) (x y : X) :
    scaledDist k d x y = k * d x y :=
  rfl

/-- Scaling a metric by `k > 0` yields a metric. -/
theorem isMetricDist_scaledDist {X : Type*} {d : X → X → ℝ} (hd : IsMetricDist d)
    {k : ℝ} (hk : 0 < k) : IsMetricDist (scaledDist k d) := by
  obtain ⟨hnonneg, heq0, hcomm, htri⟩ := (isMetricDist_iff d).mp hd
  refine (isMetricDist_iff _).mpr ⟨fun x y ↦ mul_nonneg hk.le (hnonneg x y), fun x y ↦ ?_,
    fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [scaledDist_def, mul_eq_zero, hk.ne', false_or]
    exact heq0 x y
  · simp only [scaledDist_def, hcomm x y]
  · simp only [scaledDist_def, ← mul_add]
    exact mul_le_mul_of_nonneg_left (htri x y z) hk.le

/-- The metric space obtained by scaling an existing metric by `k > 0`. -/
@[instance_reducible]
noncomputable def scaledMetricSpace {X : Type*} [MetricSpace X] {k : ℝ} (hk : 0 < k) :
    MetricSpace X :=
  metricSpaceOfIsMetricDist (scaledDist k dist) (isMetricDist_scaledDist isMetricDist_dist hk)

/-- Distance in `scaledMetricSpace` equals `k * dist x y`. -/
lemma scaledMetricSpace_dist {X : Type*} [MetricSpace X] {k : ℝ} (hk : 0 < k) (x y : X) :
    @dist X (scaledMetricSpace hk).toDist x y = k * dist x y :=
  rfl

/-- Scaling the Euclidean metric on `ℝⁿ` by `k > 0` yields a metric. -/
theorem isMetricDist_scaledEuclidean (n : ℕ) {k : ℝ} (hk : 0 < k) :
    IsMetricDist (fun x y : EuclideanSpace ℝ (Fin n) ↦ k * dist x y) :=
  isMetricDist_scaledDist isMetricDist_dist hk

/-- The discrete (trivial) metric on an arbitrary type `X`: `0` on the diagonal and `1` off it. -/
noncomputable def discreteDist {X : Type*} (x y : X) : ℝ :=
  @ite ℝ (x = y) (Classical.propDecidable (x = y)) 0 1

/-- On equal points, `discreteDist x x = 0`. -/
@[simp]
lemma discreteDist_self {X : Type*} (x : X) : discreteDist x x = 0 := by
  classical
  change (if x = x then (0 : ℝ) else 1) = 0
  simp

/-- On distinct points, `discreteDist x y = 1`. -/
lemma discreteDist_of_ne {X : Type*} {x y : X} (h : x ≠ y) : discreteDist x y = 1 := by
  classical
  change (if x = y then (0 : ℝ) else 1) = 1
  simp [h]

/-- Equivalence between `discreteDist` and `if x = y then 0 else 1` given `[DecidableEq X]`. -/
lemma discreteDist_eq_ite {X : Type*} [DecidableEq X] (x y : X) :
    discreteDist x y = if x = y then 0 else 1 := by
  split_ifs with h
  · subst h; simp
  · exact discreteDist_of_ne h

/-- The discrete distance function satisfies `IsMetricDist` on any type `X`. -/
theorem isMetricDist_discreteDist (X : Type*) : IsMetricDist (discreteDist (X := X)) := by
  classical
  refine (isMetricDist_iff _).mpr ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · by_cases h : x = y
    · subst h; simp
    · rw [discreteDist_of_ne h]; exact zero_le_one
  · by_cases h : x = y
    · subst h; simp
    · rw [discreteDist_of_ne h]; simp [h]
  · by_cases h : x = y
    · subst h; simp
    · rw [discreteDist_of_ne h, discreteDist_of_ne (Ne.symm h)]
  · by_cases hxz : x = z
    · subst hxz
      rw [discreteDist_self]
      by_cases hxy : x = y
      · subst hxy; simp
      · rw [discreteDist_of_ne hxy, discreteDist_of_ne (Ne.symm hxy)]; norm_num
    · rw [discreteDist_of_ne hxz]
      by_cases hxy : x = y
      · subst hxy
        rw [discreteDist_self, zero_add, discreteDist_of_ne hxz]
      · rw [discreteDist_of_ne hxy]
        have hyz_nonneg : 0 ≤ discreteDist y z := by
          by_cases hyz : y = z
          · subst hyz; simp
          · rw [discreteDist_of_ne hyz]; exact zero_le_one
        linarith

/-- The discrete metric space structure on any type `X`. -/
@[instance_reducible]
noncomputable def discreteMetricSpace (X : Type*) : MetricSpace X :=
  metricSpaceOfIsMetricDist discreteDist (isMetricDist_discreteDist X)

/-- The distance in `discreteMetricSpace X` is `discreteDist`. -/
lemma discreteMetricSpace_dist (X : Type*) (x y : X) :
    @dist X (discreteMetricSpace X).toDist x y = discreteDist x y :=
  rfl

/-- The discrete metric induces the discrete topology on `X`. -/
theorem discreteTopology_discreteMetricSpace (X : Type*) :
    @DiscreteTopology X (discreteMetricSpace X).toUniformSpace.toTopologicalSpace := by
  let pm : PseudoMetricSpace X := (discreteMetricSpace X).toPseudoMetricSpace
  have hpair : Pairwise (fun x y : X ↦ (1 : ℝ) ≤ @dist X pm.toDist x y) := by
    intro x y hxy
    change (1 : ℝ) ≤ discreteDist x y
    rw [discreteDist_of_ne hxy]
  exact @DiscreteTopology.of_forall_le_dist X pm 1 zero_lt_one hpair

/-- On any nontrivial type, there exist two points at discrete distance `1`. -/
theorem exists_discreteDist_eq_one (X : Type*) [Nontrivial X] :
    ∃ x y : X, discreteDist x y = 1 := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  exact ⟨x, y, discreteDist_of_ne hxy⟩

/-- The Euclidean distance function on `Fin n → ℝ`. -/
noncomputable def euclideanDist (n : ℕ) (x y : Fin n → ℝ) : ℝ :=
  √(∑ i : Fin n, (x i - y i) ^ 2)

/-- Unfolding lemma for `euclideanDist`. -/
lemma euclideanDist_def (n : ℕ) (x y : Fin n → ℝ) :
    euclideanDist n x y = √(∑ i : Fin n, (x i - y i) ^ 2) :=
  rfl

/-- The Euclidean norm on `Fin n → ℝ`. -/
noncomputable def euclideanNorm (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  √(∑ i : Fin n, x i ^ 2)

/-- Unfolding lemma for `euclideanNorm`. -/
lemma euclideanNorm_def (n : ℕ) (x : Fin n → ℝ) :
    euclideanNorm n x = √(∑ i : Fin n, x i ^ 2) :=
  rfl

/-- On `EuclideanSpace ℝ (Fin n)`, Mathlib's `dist` equals `√(∑ i, (x i - y i) ^ 2)`. -/
theorem euclideanSpace_dist_eq (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    dist x y = √(∑ i : Fin n, (x i - y i) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp only [Real.dist_eq, sq_abs]

/-- On `EuclideanSpace ℝ (Fin n)`, Mathlib's `‖x‖` equals `√(∑ i, x i ^ 2)`. -/
theorem euclideanSpace_norm_eq (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ = √(∑ i : Fin n, x i ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]

/-- `euclideanDist n` coincides with `dist` on `EuclideanSpace ℝ (Fin n)`. -/
lemma euclideanDist_eq_piLp_dist (n : ℕ) (x y : Fin n → ℝ) :
    euclideanDist n x y = dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) :=
  (euclideanSpace_dist_eq n (WithLp.toLp 2 x) (WithLp.toLp 2 y)).symm

/-- `euclideanNorm n` coincides with `‖·‖` on `EuclideanSpace ℝ (Fin n)`. -/
lemma euclideanNorm_eq_piLp_norm (n : ℕ) (x : Fin n → ℝ) :
    euclideanNorm n x = ‖WithLp.toLp 2 x‖ :=
  (euclideanSpace_norm_eq n (WithLp.toLp 2 x)).symm

/-- The Euclidean distance function on `Fin n → ℝ` satisfies `IsMetricDist`. -/
theorem isMetricDist_euclideanDist (n : ℕ) : IsMetricDist (euclideanDist n) := by
  refine (isMetricDist_iff _).mpr ⟨fun x y ↦ Real.sqrt_nonneg _, fun x y ↦ ?_, fun x y ↦ ?_,
    fun x y z ↦ ?_⟩
  · simp only [euclideanDist_eq_piLp_dist, dist_eq_zero]
    exact ⟨fun h ↦ funext fun i ↦ congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) h,
      fun h ↦ congrArg (WithLp.toLp 2) h⟩
  · simp only [euclideanDist_eq_piLp_dist, dist_comm]
  · simp only [euclideanDist_eq_piLp_dist]
    exact dist_triangle _ _ _

/-- Explicit `MetricSpace` structure on `Fin n → ℝ` induced by the Euclidean distance. -/
@[instance_reducible]
noncomputable def euclideanMetricSpaceFin (n : ℕ) : MetricSpace (Fin n → ℝ) :=
  metricSpaceOfIsMetricDist (euclideanDist n) (isMetricDist_euclideanDist n)

/-- The distance in `euclideanMetricSpaceFin n` is `euclideanDist n`. -/
lemma euclideanMetricSpaceFin_dist (n : ℕ) (x y : Fin n → ℝ) :
    @dist (Fin n → ℝ) (euclideanMetricSpaceFin n).toDist x y = euclideanDist n x y :=
  rfl

/-- The square (supremum / `ℓ^∞`) metric on `Fin n → ℝ`. -/
noncomputable def squareDist (n : ℕ) (x y : Fin n → ℝ) : ℝ :=
  dist (WithLp.toLp ⊤ x) (WithLp.toLp ⊤ y)

/-- `squareDist n x y` equals `⨆ i : Fin n, |x i - y i|`. -/
lemma squareDist_eq_iSup (n : ℕ) (x y : Fin n → ℝ) :
    squareDist n x y = ⨆ i : Fin n, |x i - y i| := by
  simp [squareDist, PiLp.dist_eq_iSup, Real.dist_eq]

/-- `squareDist n` coincides with the standard sup distance on `Fin n → ℝ`. -/
lemma squareDist_eq_pi_dist (n : ℕ) (x y : Fin n → ℝ) : squareDist n x y = dist x y :=
  ((PiLp.isometry_ofLp_infty (β := fun _ : Fin n ↦ ℝ)).dist_eq
    (WithLp.toLp ⊤ x) (WithLp.toLp ⊤ y)).symm

/-- For `n ≠ 0`, `squareDist n x y` equals `Finset.univ.sup' _ (fun i ↦ |x i - y i|)`. -/
lemma squareDist_eq_sup' {n : ℕ} [NeZero n] (x y : Fin n → ℝ) :
    squareDist n x y = Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ |x i - y i|) := by
  rw [squareDist_eq_iSup]
  refine le_antisymm ?_ ?_
  · exact ciSup_le fun i ↦ Finset.le_sup' (fun j : Fin n ↦ |x j - y j|) (Finset.mem_univ i)
  · exact Finset.sup'_le _ _ fun i _ ↦
      le_ciSup (Finite.bddAbove_range (fun j : Fin n ↦ |x j - y j|)) i

/-- In dimension `2`, `squareDist 2 x y = max |x 0 - y 0| |x 1 - y 1|`. -/
lemma squareDist_fin2 (x y : Fin 2 → ℝ) :
    squareDist 2 x y = max |x 0 - y 0| |x 1 - y 1| := by
  rw [squareDist_eq_sup']
  have h01 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  simp [h01, Finset.sup'_insert]

/-- The square distance on `Fin n → ℝ` satisfies `IsMetricDist`. -/
theorem isMetricDist_squareDist (n : ℕ) : IsMetricDist (squareDist n) := by
  have h : squareDist n = dist := funext fun x ↦ funext fun y ↦ squareDist_eq_pi_dist n x y
  rw [h]
  exact isMetricDist_dist

/-- Explicit `MetricSpace` structure on `Fin n → ℝ` induced by the square metric. -/
@[instance_reducible]
noncomputable def squareMetricSpaceFin (n : ℕ) : MetricSpace (Fin n → ℝ) :=
  metricSpaceOfIsMetricDist (squareDist n) (isMetricDist_squareDist n)

/-- The distance in `squareMetricSpaceFin n` is `squareDist n`. -/
lemma squareMetricSpaceFin_dist (n : ℕ) (x y : Fin n → ℝ) :
    @dist (Fin n → ℝ) (squareMetricSpaceFin n).toDist x y = squareDist n x y :=
  rfl

/-- In dimension `2`, `max |x 0 - y 0| |x 1 - y 1|` satisfies `IsMetricDist`. -/
theorem isMetricDist_squareDist_fin2 :
    IsMetricDist (fun x y : Fin 2 → ℝ ↦ max |x 0 - y 0| |x 1 - y 1|) := by
  have h : (fun x y : Fin 2 → ℝ ↦ max |x 0 - y 0| |x 1 - y 1|) = squareDist 2 :=
    funext fun x ↦ funext fun y ↦ (squareDist_fin2 x y).symm
  rw [h]
  exact isMetricDist_squareDist 2

/-- Coordinate lower bound: each `|x i - y i|` is bounded above by the Euclidean distance. -/
theorem abs_sub_le_dist_euclidean {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x i - y i| ≤ dist x y := by
  simpa only [Real.dist_eq] using PiLp.dist_apply_le x y i

/-- The `ℓ^∞` distance on `Fin n → ℝ` is at most the Euclidean distance. -/
theorem piLpTop_dist_le_euclidean {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    dist (WithLp.toLp ⊤ (WithLp.ofLp x)) (WithLp.toLp ⊤ (WithLp.ofLp y)) ≤ dist x y := by
  rw [PiLp.dist_eq_iSup]
  refine Real.iSup_le (fun i ↦ ?_) dist_nonneg
  simpa only [Real.dist_eq] using abs_sub_le_dist_euclidean x y i

/-- `squareDist n x y ≤ euclideanDist n x y` on `Fin n → ℝ`. -/
theorem squareDist_le_euclideanDist (n : ℕ) (x y : Fin n → ℝ) :
    squareDist n x y ≤ euclideanDist n x y := by
  simpa only [squareDist, euclideanDist_eq_piLp_dist] using
    piLpTop_dist_le_euclidean (WithLp.toLp 2 x) (WithLp.toLp 2 y)

/-- Euclidean distance is bounded by `√n` times the `ℓ^∞` distance. -/
theorem dist_euclidean_le_sqrt_mul_piLpTop {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    dist x y ≤ √(n : ℝ) * dist (WithLp.toLp ⊤ (WithLp.ofLp x)) (WithLp.toLp ⊤ (WithLp.ofLp y)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Subsingleton.elim x y]
  · set M : ℝ := dist (WithLp.toLp ⊤ (WithLp.ofLp x)) (WithLp.toLp ⊤ (WithLp.ofLp y))
    have hM_nonneg : 0 ≤ M := dist_nonneg
    have hle : ∀ i : Fin n, |x i - y i| ≤ M := fun i ↦ by
      have hi := PiLp.dist_apply_le
        (WithLp.toLp ⊤ (WithLp.ofLp x)) (WithLp.toLp ⊤ (WithLp.ofLp y)) i
      simpa only [M, Real.dist_eq] using hi
    have hsum : ∑ i : Fin n, (x i - y i) ^ 2 ≤ (n : ℝ) * M ^ 2 := by
      calc
        ∑ i : Fin n, (x i - y i) ^ 2 = ∑ i : Fin n, |x i - y i| ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sq_abs]
        _ ≤ ∑ _i : Fin n, M ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact pow_le_pow_left₀ (abs_nonneg _) (hle i) 2
        _ = (n : ℝ) * M ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
    rw [euclideanSpace_dist_eq]
    calc
      √(∑ i : Fin n, (x i - y i) ^ 2) ≤ √((n : ℝ) * M ^ 2) := Real.sqrt_le_sqrt hsum
      _ = √(n : ℝ) * √(M ^ 2) := Real.sqrt_mul (Nat.cast_nonneg n) (M ^ 2)
      _ = √(n : ℝ) * M := by rw [Real.sqrt_sq hM_nonneg]

/-- For `n ≠ 0`, Euclidean distance is at most `√n * max_i |x i - y i|`. -/
theorem dist_euclidean_le_sqrt_mul_sup' {n : ℕ} [NeZero n]
    (x y : EuclideanSpace ℝ (Fin n)) :
    dist x y ≤ √(n : ℝ) * Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ |x i - y i|) := by
  have h := dist_euclidean_le_sqrt_mul_piLpTop x y
  rwa [← squareDist_eq_sup' (WithLp.ofLp x) (WithLp.ofLp y)]

/-- `euclideanDist n x y ≤ √n * squareDist n x y` on `Fin n → ℝ`. -/
theorem euclideanDist_le_sqrt_mul_squareDist (n : ℕ) (x y : Fin n → ℝ) :
    euclideanDist n x y ≤ √(n : ℝ) * squareDist n x y := by
  simpa only [squareDist, euclideanDist_eq_piLp_dist] using
    dist_euclidean_le_sqrt_mul_piLpTop (WithLp.toLp 2 x) (WithLp.toLp 2 y)

end ExamplesSec2

/-! ## Section 3: Metric Spaces -/

section ExamplesSec3

/-- A set can admit distinct metric space structures: on `ℝ`, the usual and discrete metrics
differ. -/
theorem real_metricSpace_ne_discreteMetricSpace :
    Real.metricSpace ≠ discreteMetricSpace ℝ := by
  intro h
  have hdist : @dist ℝ Real.metricSpace.toDist 0 2 =
      @dist ℝ (discreteMetricSpace ℝ).toDist 0 2 := by
    rw [h]
  have h1 : @dist ℝ Real.metricSpace.toDist 0 2 = 2 := by
    change |(0 : ℝ) - 2| = 2
    norm_num
  have h2 : @dist ℝ (discreteMetricSpace ℝ).toDist 0 2 = 1 :=
    discreteDist_of_ne (by norm_num)
  linarith

/-- The taxicab (Manhattan) distance on `Fin 2 → ℝ`: `|x 0 - y 0| + |x 1 - y 1|`. -/
def manhattanDist (x y : Fin 2 → ℝ) : ℝ :=
  |x 0 - y 0| + |x 1 - y 1|

/-- Unfolding lemma for `manhattanDist`. -/
lemma manhattanDist_def (x y : Fin 2 → ℝ) :
    manhattanDist x y = |x 0 - y 0| + |x 1 - y 1| :=
  rfl

/-- On `PiLp 1 (fun _ : Fin 2 ↦ ℝ)`, `dist x y` equals `|x 0 - y 0| + |x 1 - y 1|`. -/
theorem piLp_one_dist_fin2 (x y : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :
    dist x y = |x 0 - y 0| + |x 1 - y 1| := by
  rw [PiLp.dist_eq_of_L1, Fin.sum_univ_two]
  simp only [Real.dist_eq]

/-- `manhattanDist` agrees with `dist` on `PiLp 1 (fun _ : Fin 2 ↦ ℝ)`. -/
lemma manhattanDist_eq_piLp_dist (x y : Fin 2 → ℝ) :
    manhattanDist x y = dist (WithLp.toLp 1 x) (WithLp.toLp 1 y) :=
  (piLp_one_dist_fin2 (WithLp.toLp 1 x) (WithLp.toLp 1 y)).symm

/-- The Manhattan metric on `Fin 2 → ℝ` satisfies `IsMetricDist`. -/
theorem isMetricDist_manhattanDist : IsMetricDist manhattanDist := by
  refine (isMetricDist_iff _).mpr ⟨fun x y ↦ add_nonneg (abs_nonneg _) (abs_nonneg _),
    fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [manhattanDist_eq_piLp_dist, dist_eq_zero]
    exact ⟨fun h ↦ funext fun i ↦ congrArg (fun v : PiLp 1 (fun _ : Fin 2 ↦ ℝ) ↦ v i) h,
      fun h ↦ congrArg (WithLp.toLp 1) h⟩
  · simp only [manhattanDist_eq_piLp_dist, dist_comm]
  · simp only [manhattanDist_eq_piLp_dist]
    exact dist_triangle _ _ _

/-- Explicit `MetricSpace` structure on `Fin 2 → ℝ` induced by the Manhattan metric. -/
@[instance_reducible]
noncomputable def manhattanMetricSpaceFin2 : MetricSpace (Fin 2 → ℝ) :=
  metricSpaceOfIsMetricDist manhattanDist isMetricDist_manhattanDist

/-- The distance in `manhattanMetricSpaceFin2` is `manhattanDist`. -/
lemma manhattanMetricSpaceFin2_dist (x y : Fin 2 → ℝ) :
    @dist (Fin 2 → ℝ) manhattanMetricSpaceFin2.toDist x y = manhattanDist x y :=
  rfl

/-- The bounded quotient distance `d / (1 + d)` built from an arbitrary distance function `d`. -/
noncomputable def boundedQuotientDistOf {X : Type*} (d : X → X → ℝ) (x y : X) : ℝ :=
  d x y / (1 + d x y)

/-- The bounded quotient distance `dist x y / (1 + dist x y)` on a pseudometric space. -/
noncomputable def boundedQuotientDist {X : Type*} [PseudoMetricSpace X] (x y : X) : ℝ :=
  dist x y / (1 + dist x y)

/-- Unfolding lemma for `boundedQuotientDist`. -/
lemma boundedQuotientDist_def {X : Type*} [PseudoMetricSpace X] (x y : X) :
    boundedQuotientDist x y = dist x y / (1 + dist x y) :=
  rfl

/-- The bounded quotient distance is always strictly less than `1`. -/
theorem boundedQuotientDist_lt_one {X : Type*} [PseudoMetricSpace X] (x y : X) :
    boundedQuotientDist x y < 1 := by
  have hpos : 0 < 1 + dist x y := by linarith [dist_nonneg (x := x) (y := y)]
  rw [boundedQuotientDist, div_lt_one hpos]
  linarith

/-- If `d` satisfies `IsMetricDist`, then `fun x y ↦ d x y / (1 + d x y)` also satisfies
`IsMetricDist`. -/
theorem isMetricDist_boundedQuotientDistOf {X : Type*} {d : X → X → ℝ} (hd : IsMetricDist d) :
    IsMetricDist (boundedQuotientDistOf d) := by
  obtain ⟨hnonneg, heq0, hcomm, htri⟩ := (isMetricDist_iff d).mp hd
  refine (isMetricDist_iff _).mpr ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · have hpos : 0 < 1 + d x y := by linarith [hnonneg x y]
    exact div_nonneg (hnonneg x y) hpos.le
  · have hne : 1 + d x y ≠ 0 := by linarith [hnonneg x y]
    simp only [boundedQuotientDistOf, div_eq_zero_iff, hne, or_false]
    exact heq0 x y
  · simp only [boundedQuotientDistOf, hcomm x y]
  · set a : ℝ := d x y
    set b : ℝ := d y z
    set c : ℝ := d x z
    have ha : 0 ≤ a := hnonneg x y
    have hb : 0 ≤ b := hnonneg y z
    have hc : 0 ≤ c := hnonneg x z
    have htri' : c ≤ a + b := htri x y z
    have h1a : 0 < 1 + a := by linarith
    have h1b : 0 < 1 + b := by linarith
    have h1c : 0 < 1 + c := by linarith
    have h1ab : 0 < 1 + (a + b) := by linarith
    have hmono : c / (1 + c) ≤ (a + b) / (1 + (a + b)) := by
      rw [div_le_div_iff₀ h1c h1ab]
      nlinarith
    have hsub1 : a / (1 + (a + b)) ≤ a / (1 + a) :=
      div_le_div_of_nonneg_left ha h1a (by linarith)
    have hsub2 : b / (1 + (a + b)) ≤ b / (1 + b) :=
      div_le_div_of_nonneg_left hb h1b (by linarith)
    calc
      boundedQuotientDistOf d x z = c / (1 + c) := rfl
      _ ≤ (a + b) / (1 + (a + b)) := hmono
      _ = a / (1 + (a + b)) + b / (1 + (a + b)) := add_div _ _ _
      _ ≤ a / (1 + a) + b / (1 + b) := add_le_add hsub1 hsub2

/-- On any `MetricSpace X`, `boundedQuotientDist` satisfies `IsMetricDist`. -/
theorem isMetricDist_boundedQuotientDist {X : Type*} [MetricSpace X] :
    IsMetricDist (boundedQuotientDist (X := X)) :=
  isMetricDist_boundedQuotientDistOf isMetricDist_dist

/-- The metric space induced by `dist x y / (1 + dist x y)` on any metric space `X`. -/
@[instance_reducible]
noncomputable def boundedQuotientMetricSpace (X : Type*) [MetricSpace X] : MetricSpace X :=
  metricSpaceOfIsMetricDist boundedQuotientDist isMetricDist_boundedQuotientDist

/-- The distance in `boundedQuotientMetricSpace X` is `dist x y / (1 + dist x y)`. -/
lemma boundedQuotientMetricSpace_dist (X : Type*) [MetricSpace X] (x y : X) :
    @dist X (boundedQuotientMetricSpace X).toDist x y = dist x y / (1 + dist x y) :=
  rfl

/-- In particular, `dist x y / (1 + dist x y)` defines a metric on `ℝ²`. -/
theorem isMetricDist_boundedQuotient_euclidean2 :
    IsMetricDist (fun x y : EuclideanSpace ℝ (Fin 2) ↦ dist x y / (1 + dist x y)) :=
  isMetricDist_boundedQuotientDist

/-- The rational restriction distance `|(x : ℝ) - y|` on `ℚ`. -/
noncomputable def ratDist (x y : ℚ) : ℝ := |(x : ℝ) - y|

/-- `ratDist` coincides with Mathlib's `dist` on `ℚ`. -/
lemma ratDist_eq_dist (x y : ℚ) : ratDist x y = dist x y :=
  (Rat.dist_eq x y).symm

/-- The metric on `ℚ` is the restriction of the usual Euclidean metric on `ℝ`. -/
theorem ratDist_eq_real_dist (x y : ℚ) : ratDist x y = dist (x : ℝ) (y : ℝ) :=
  rfl

/-- The rational restriction distance satisfies `IsMetricDist`. -/
theorem isMetricDist_ratDist : IsMetricDist ratDist :=
  isMetricDist_dist

end ExamplesSec3

section BoundedAndDiam

/-- A subset `A` of a pseudometric space is bounded if and only if there exists `M` bounding
all pairwise distances `dist x y` for `x, y ∈ A`. -/
theorem isBounded_iff_exists_dist_le {X : Type*} [PseudoMetricSpace X] {A : Set X} :
    Bornology.IsBounded A ↔ ∃ M : ℝ, ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ M :=
  Metric.isBounded_iff

/-- For a nonempty bounded subset `A`, `Metric.diam A` is the least upper bound of the set of
pairwise distances `{d | ∃ a ∈ A, ∃ b ∈ A, dist a b = d}`. -/
theorem isLUB_dist_of_nonempty_isBounded {X : Type*} [PseudoMetricSpace X] {A : Set X}
    (hA : A.Nonempty) (hb : Bornology.IsBounded A) :
    IsLUB {d : ℝ | ∃ a ∈ A, ∃ b ∈ A, dist a b = d} (Metric.diam A) := by
  refine ⟨?_, ?_⟩
  · rintro d ⟨a, ha, b, hb', rfl⟩
    exact Metric.dist_le_diam_of_mem hb ha hb'
  · intro M hM
    refine Metric.diam_le_of_forall_dist_le_of_nonempty hA fun x hx y hy ↦ ?_
    exact hM ⟨x, hx, y, hy, rfl⟩

/-- For a nonempty bounded subset `A`, `Metric.diam A` equals the `sSup` of the set of
pairwise distances `{d | ∃ a ∈ A, ∃ b ∈ A, dist a b = d}`. -/
theorem diam_eq_sSup_of_nonempty_isBounded {X : Type*} [PseudoMetricSpace X] {A : Set X}
    (hA : A.Nonempty) (hb : Bornology.IsBounded A) :
    Metric.diam A = sSup {d : ℝ | ∃ a ∈ A, ∃ b ∈ A, dist a b = d} := by
  let ⟨a, ha⟩ := hA
  have hne : ({d : ℝ | ∃ x ∈ A, ∃ y ∈ A, dist x y = d}).Nonempty :=
    ⟨dist a a, a, ha, a, ha, rfl⟩
  exact ((isLUB_dist_of_nonempty_isBounded hA hb).csSup_eq hne).symm

end BoundedAndDiam

section StandardBoundedAndComparison

/-- The standard bounded distance `min (d x y) 1` associated to a distance function `d`. -/
def stdBoundedDist {X : Type*} (d : X → X → ℝ) (x y : X) : ℝ :=
  min (d x y) 1

/-- Unfolding lemma for `stdBoundedDist`. -/
lemma stdBoundedDist_def {X : Type*} (d : X → X → ℝ) (x y : X) :
    stdBoundedDist d x y = min (d x y) 1 :=
  rfl

/-- If `d` satisfies `IsMetricDist`, then its standard bounded truncation `min (d x y) 1` also
satisfies `IsMetricDist`. -/
theorem isMetricDist_stdBoundedDist {X : Type*} {d : X → X → ℝ} (hd : IsMetricDist d) :
    IsMetricDist (stdBoundedDist d) := by
  obtain ⟨hnonneg, heq0, hcomm, htri⟩ := (isMetricDist_iff d).mp hd
  refine (isMetricDist_iff _).mpr ⟨fun x y ↦ le_min (hnonneg x y) zero_le_one, fun x y ↦ ?_,
    fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [stdBoundedDist_def, min_eq_iff, one_ne_zero]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro (⟨h0, _⟩ | ⟨h1, _⟩)
      · exact (heq0 x y).mp h0
      · norm_num at h1
    · exact Or.inl ⟨(heq0 x y).mpr h, (heq0 x y).mpr h ▸ zero_le_one⟩
  · simp only [stdBoundedDist_def, hcomm x y]
  · by_cases h1 : 1 ≤ d x y ∨ 1 ≤ d y z
    · rcases h1 with hxy | hyz
      · have hxz : stdBoundedDist d x z ≤ 1 := min_le_right _ _
        have hxy' : stdBoundedDist d x y = 1 := min_eq_right hxy
        have hyz' : 0 ≤ stdBoundedDist d y z := le_min (hnonneg y z) zero_le_one
        linarith
      · have hxz : stdBoundedDist d x z ≤ 1 := min_le_right _ _
        have hyz' : stdBoundedDist d y z = 1 := min_eq_right hyz
        have hxy' : 0 ≤ stdBoundedDist d x y := le_min (hnonneg x y) zero_le_one
        linarith
    · push Not at h1
      have hxy : stdBoundedDist d x y = d x y := min_eq_left h1.1.le
      have hyz : stdBoundedDist d y z = d y z := min_eq_left h1.2.le
      calc
        stdBoundedDist d x z ≤ d x z := min_le_left _ _
        _ ≤ d x y + d y z := htri x y z
        _ = stdBoundedDist d x y + stdBoundedDist d y z := by rw [hxy, hyz]

/-- The standard bounded metric space `(X, min (dist x y) 1)` associated to `[MetricSpace X]`. -/
@[instance_reducible]
noncomputable def stdBoundedMetricSpace (X : Type*) [MetricSpace X] : MetricSpace X :=
  metricSpaceOfIsMetricDist (stdBoundedDist dist) (isMetricDist_stdBoundedDist isMetricDist_dist)

/-- The distance in `stdBoundedMetricSpace X` is `min (dist x y) 1`. -/
lemma stdBoundedMetricSpace_dist (X : Type*) [MetricSpace X] (x y : X) :
    @dist X (stdBoundedMetricSpace X).toDist x y = min (dist x y) 1 :=
  rfl

/-- Every subset of `X` is bounded under the standard bounded metric `stdBoundedMetricSpace X`. -/
theorem isBounded_all_stdBoundedMetricSpace (X : Type*) [MetricSpace X] (s : Set X) :
    @Bornology.IsBounded X (stdBoundedMetricSpace X).toBornology s := by
  let pm : PseudoMetricSpace X := (stdBoundedMetricSpace X).toPseudoMetricSpace
  rw [@Metric.isBounded_iff X pm]
  refine ⟨1, fun x _ y _ ↦ ?_⟩
  change @dist X (stdBoundedMetricSpace X).toDist x y ≤ 1
  rw [stdBoundedMetricSpace_dist]
  exact min_le_right _ _

/-- On `ℝ`, `Set.univ` is unbounded in the usual metric but bounded in the standard bounded
metric, witnessing that boundedness is not a topological property. -/
theorem not_isBounded_univ_real_and_isBounded_univ_stdBounded :
    ¬ @Bornology.IsBounded ℝ Real.metricSpace.toBornology Set.univ ∧
      @Bornology.IsBounded ℝ (stdBoundedMetricSpace ℝ).toBornology Set.univ := by
  refine ⟨?_, isBounded_all_stdBoundedMetricSpace ℝ Set.univ⟩
  rw [Metric.isBounded_iff]
  rintro ⟨M, hM⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (max M 0)
  have hle : dist (0 : ℝ) (N : ℝ) ≤ M := hM (Set.mem_univ _) (Set.mem_univ _)
  have hdist : dist (0 : ℝ) (N : ℝ) = (N : ℝ) := by
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg N)]
  linarith [le_max_left M 0]

/-- Open-ball criterion for comparing metric topologies: the topology of `m₂` is finer than
that of `m₁` (`m₂.toUniformSpace.toTopologicalSpace ≤ m₁.toUniformSpace.toTopologicalSpace`) if
and only if every `m₁`-open ball contains a smaller `m₂`-open ball with the same center. -/
theorem metric_topologicalSpace_le_iff {X : Type*} (m₁ m₂ : MetricSpace X) :
    m₂.toUniformSpace.toTopologicalSpace ≤ m₁.toUniformSpace.toTopologicalSpace ↔
      ∀ x : X, ∀ ε > 0, ∃ δ > 0,
        @Metric.ball X m₂.toPseudoMetricSpace x δ ⊆ @Metric.ball X m₁.toPseudoMetricSpace x ε := by
  let t₁ : TopologicalSpace X := m₁.toUniformSpace.toTopologicalSpace
  let t₂ : TopologicalSpace X := m₂.toUniformSpace.toTopologicalSpace
  let p₁ : PseudoMetricSpace X := m₁.toPseudoMetricSpace
  let p₂ : PseudoMetricSpace X := m₂.toPseudoMetricSpace
  rw [TopologicalSpace.le_def]
  constructor
  · intro hle x ε hε
    have hopen₁ : @IsOpen X t₁ (@Metric.ball X p₁ x ε) := @Metric.isOpen_ball X p₁ x ε
    have hopen₂ : @IsOpen X t₂ (@Metric.ball X p₁ x ε) := hle _ hopen₁
    have hx : x ∈ @Metric.ball X p₁ x ε := @Metric.mem_ball_self X p₁ x ε hε
    exact (@Metric.isOpen_iff X p₂ _).mp hopen₂ x hx
  · intro hballs U hU₁
    refine (@Metric.isOpen_iff X p₂ U).mpr fun x hxU ↦ ?_
    obtain ⟨ε, hε, hεU⟩ := (@Metric.isOpen_iff X p₁ U).mp hU₁ x hxU
    obtain ⟨δ, hδ, hδball⟩ := hballs x ε hε
    exact ⟨δ, hδ, hδball.trans hεU⟩

/-- Two metrics on `X` are equivalent if they generate the same topology on `X`. -/
def GenerateSameTopology {X : Type*} (m₁ m₂ : MetricSpace X) : Prop :=
  m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace

/-- Definitional unfolding of `GenerateSameTopology`. -/
lemma generateSameTopology_def {X : Type*} (m₁ m₂ : MetricSpace X) :
    GenerateSameTopology m₁ m₂ =
      (m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace) :=
  rfl

/-- Characterization of `GenerateSameTopology`. -/
lemma generateSameTopology_iff {X : Type*} (m₁ m₂ : MetricSpace X) :
    GenerateSameTopology m₁ m₂ ↔
      m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace :=
  Iff.rfl

/-- Reflexivity of `GenerateSameTopology`. -/
lemma generateSameTopology_refl {X : Type*} (m : MetricSpace X) :
    GenerateSameTopology m m :=
  rfl

/-- Symmetry of `GenerateSameTopology`. -/
lemma generateSameTopology_symm {X : Type*} {m₁ m₂ : MetricSpace X}
    (h : GenerateSameTopology m₁ m₂) : GenerateSameTopology m₂ m₁ :=
  h.symm

/-- Transitivity of `GenerateSameTopology`. -/
lemma generateSameTopology_trans {X : Type*} {m₁ m₂ m₃ : MetricSpace X}
    (h₁₂ : GenerateSameTopology m₁ m₂) (h₂₃ : GenerateSameTopology m₂ m₃) :
    GenerateSameTopology m₁ m₃ :=
  h₁₂.trans h₂₃

/-- Two metrics generate the same topology if and only if each open ball centered at any point
contains an open ball of the other metric at the same center. -/
theorem generateSameTopology_iff_balls {X : Type*} (m₁ m₂ : MetricSpace X) :
    GenerateSameTopology m₁ m₂ ↔
      (∀ x : X, ∀ ε > 0, ∃ δ > 0,
        @Metric.ball X m₂.toPseudoMetricSpace x δ ⊆ @Metric.ball X m₁.toPseudoMetricSpace x ε) ∧
      (∀ x : X, ∀ ε > 0, ∃ δ > 0,
        @Metric.ball X m₁.toPseudoMetricSpace x δ ⊆ @Metric.ball X m₂.toPseudoMetricSpace x ε) := by
  rw [generateSameTopology_iff, le_antisymm_iff, and_comm]
  rw [metric_topologicalSpace_le_iff m₁ m₂, metric_topologicalSpace_le_iff m₂ m₁]

/-- For any metric space `X`, the standard bounded metric `min (dist x y) 1` generates the exact
same topology as the original metric. -/
theorem stdBoundedMetricSpace_topology_eq (X : Type*) [m : MetricSpace X] :
    (stdBoundedMetricSpace X).toUniformSpace.toTopologicalSpace =
      m.toUniformSpace.toTopologicalSpace := by
  symm
  refine (generateSameTopology_iff_balls m (stdBoundedMetricSpace X)).mpr ⟨?_, ?_⟩
  · intro x ε hε
    refine ⟨min ε 1, lt_min hε zero_lt_one, fun y hy ↦ ?_⟩
    change min (dist y x) 1 < min ε 1 at hy
    exact lt_of_lt_of_le (min_one_lt_of_le_one hy (min_le_right ε 1)) (min_le_left ε 1)
  · intro x ε hε
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    change min (dist y x) 1 < ε
    exact lt_of_le_of_lt (min_le_left _ _) hy

/-- `Real.metricSpace` and `stdBoundedMetricSpace ℝ` are equivalent metrics on `ℝ`. -/
theorem generateSameTopology_real_stdBounded :
    GenerateSameTopology Real.metricSpace (stdBoundedMetricSpace ℝ) :=
  (stdBoundedMetricSpace_topology_eq ℝ).symm

end StandardBoundedAndComparison

section EuclideanAndProductTopologies

/-- On `Fin n → ℝ`, the Euclidean metric and the square (`ℓ^∞`) metric generate the same
topology. -/
theorem generateSameTopology_euclidean_square (n : ℕ) :
    GenerateSameTopology (euclideanMetricSpaceFin n) (squareMetricSpaceFin n) := by
  refine (generateSameTopology_iff_balls _ _).mpr ⟨?_, ?_⟩
  · intro x ε hε
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨ε, hε, fun y _ ↦ ?_⟩
      change euclideanDist 0 y x < ε
      rw [Subsingleton.elim y x]
      simpa [euclideanDist] using hε
    · have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
      refine ⟨ε / √(n : ℝ), div_pos hε hsqrt_pos, fun y hy ↦ ?_⟩
      change squareDist n y x < ε / √(n : ℝ) at hy
      change euclideanDist n y x < ε
      calc
        euclideanDist n y x ≤ √(n : ℝ) * squareDist n y x :=
          euclideanDist_le_sqrt_mul_squareDist n y x
        _ < √(n : ℝ) * (ε / √(n : ℝ)) := mul_lt_mul_of_pos_left hy hsqrt_pos
        _ = ε := mul_div_cancel₀ ε hsqrt_pos.ne'
  · intro x ε hε
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    change euclideanDist n y x < ε at hy
    change squareDist n y x < ε
    exact lt_of_le_of_lt (squareDist_le_euclideanDist n y x) hy

/-- On `Fin n → ℝ`, the square metric induces the standard product topology `Pi.topologicalSpace`.
-/
theorem squareMetricSpaceFin_topology_eq_pi (n : ℕ) :
    (squareMetricSpaceFin n).toUniformSpace.toTopologicalSpace = Pi.topologicalSpace := by
  let pm : PseudoMetricSpace (Fin n → ℝ) := (squareMetricSpaceFin n).toPseudoMetricSpace
  refine le_antisymm ?_ ?_
  · rw [TopologicalSpace.le_def]
    intro U hUPi
    refine (@Metric.isOpen_iff (Fin n → ℝ) pm U).mpr fun x hxU ↦ ?_
    obtain ⟨u, hu, huU⟩ := (isOpen_pi_iff'.mp hUPi) x hxU
    have hδ : ∀ i : Fin n, ∃ δ : ℝ, 0 < δ ∧ Ioo (x i - δ) (x i + δ) ⊆ u i := fun i ↦ by
      obtain ⟨δ, hδpos, hδball⟩ := Metric.isOpen_iff.mp (hu i).1 (x i) (hu i).2
      refine ⟨δ, hδpos, fun t ht ↦ hδball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    choose δ hδpos hδsub using hδ
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨1, zero_lt_one, fun y _ ↦ huU fun i _ ↦ Fin.elim0 i⟩
    · obtain ⟨i₀, -, hi₀⟩ :=
        Finset.exists_min_image (Finset.univ : Finset (Fin n)) δ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      refine ⟨δ i₀, hδpos i₀, fun y hy ↦ huU fun i _ ↦ hδsub i ?_⟩
      change squareDist n y x < δ i₀ at hy
      have hi_le : |y i - x i| ≤ squareDist n y x := by
        rw [squareDist_eq_iSup]
        exact le_ciSup (Finite.bddAbove_range (fun j : Fin n ↦ |y j - x j|)) i
      have hlt : |y i - x i| < δ i :=
        lt_of_lt_of_le (hi_le.trans_lt hy) (hi₀ i (Finset.mem_univ i))
      rw [abs_sub_lt_iff] at hlt
      exact ⟨by linarith [hlt.2], by linarith [hlt.1]⟩
  · rw [TopologicalSpace.le_def]
    intro U hUSq
    refine (@isOpen_iff_forall_mem_open (Fin n → ℝ) Pi.topologicalSpace U).mpr fun x hxU ↦ ?_
    obtain ⟨ε, hε, hεU⟩ := (@Metric.isOpen_iff (Fin n → ℝ) pm U).mp hUSq x hxU
    let B : Set (Fin n → ℝ) := Set.pi Set.univ fun i ↦ Set.Ioo (x i - ε) (x i + ε)
    refine ⟨B, fun y hy ↦ hεU ?_, ?_, fun i _ ↦ ⟨by linarith, by linarith⟩⟩
    · change squareDist n y x < ε
      rw [squareDist_eq_pi_dist, dist_pi_lt_iff hε]
      intro i
      have hyi : y i ∈ Set.Ioo (x i - ε) (x i + ε) := hy i (Set.mem_univ i)
      rw [Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [hyi.2], by linarith [hyi.1]⟩
    · exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo

/-- On `Fin n → ℝ`, the Euclidean metric induces the standard product topology
`Pi.topologicalSpace`. -/
theorem euclideanMetricSpaceFin_topology_eq_pi (n : ℕ) :
    (euclideanMetricSpaceFin n).toUniformSpace.toTopologicalSpace = Pi.topologicalSpace :=
  (generateSameTopology_euclidean_square n).trans (squareMetricSpaceFin_topology_eq_pi n)

/-- On `Fin 2 → ℝ`, the Manhattan metric generates the same topology as the square metric. -/
theorem generateSameTopology_manhattan_square_fin2 :
    GenerateSameTopology manhattanMetricSpaceFin2 (squareMetricSpaceFin 2) := by
  refine (generateSameTopology_iff_balls _ _).mpr ⟨?_, ?_⟩
  · intro x ε hε
    refine ⟨ε / 2, half_pos hε, fun y hy ↦ ?_⟩
    change squareDist 2 y x < ε / 2 at hy
    change manhattanDist y x < ε
    rw [squareDist_fin2] at hy
    rw [manhattanDist_def]
    have h0 : |y 0 - x 0| < ε / 2 := lt_of_le_of_lt (le_max_left _ _) hy
    have h1 : |y 1 - x 1| < ε / 2 := lt_of_le_of_lt (le_max_right _ _) hy
    linarith
  · intro x ε hε
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    change manhattanDist y x < ε at hy
    change squareDist 2 y x < ε
    rw [squareDist_fin2]
    rw [manhattanDist_def] at hy
    exact max_lt (lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _)) hy)
      (lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg _)) hy)

/-- On `Fin 2 → ℝ`, the Manhattan metric generates the same topology as the Euclidean metric. -/
theorem generateSameTopology_manhattan_euclidean_fin2 :
    GenerateSameTopology manhattanMetricSpaceFin2 (euclideanMetricSpaceFin 2) :=
  generateSameTopology_manhattan_square_fin2.trans (generateSameTopology_euclidean_square 2).symm

/-- On `Fin 2 → ℝ`, the Manhattan metric induces the standard product topology
`Pi.topologicalSpace`. -/
theorem manhattanMetricSpaceFin2_topology_eq_pi :
    manhattanMetricSpaceFin2.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace :=
  generateSameTopology_manhattan_square_fin2.trans (squareMetricSpaceFin_topology_eq_pi 2)

/-- `MetricSpace` on `Fin n → ℝ` obtained by pulling back `PiLp 2 (fun _ : Fin n ↦ ℝ)` along
`WithLp.toLp 2`. -/
@[instance_reducible]
noncomputable def piLp2MetricSpaceFin (n : ℕ) : MetricSpace (Fin n → ℝ) :=
  MetricSpace.induced (WithLp.toLp 2) (WithLp.toLp_injective 2) inferInstance

/-- `MetricSpace` on `Fin n → ℝ` obtained by pulling back `PiLp ⊤ (fun _ : Fin n ↦ ℝ)` along
`WithLp.toLp ⊤`. -/
@[instance_reducible]
noncomputable def piLpTopMetricSpaceFin (n : ℕ) : MetricSpace (Fin n → ℝ) :=
  MetricSpace.induced (WithLp.toLp ⊤) (WithLp.toLp_injective ⊤) inferInstance

/-- `MetricSpace` on `Fin 2 → ℝ` obtained by pulling back `PiLp 1 (fun _ : Fin 2 ↦ ℝ)` along
`WithLp.toLp 1`. -/
@[instance_reducible]
noncomputable def piLp1MetricSpaceFin2 : MetricSpace (Fin 2 → ℝ) :=
  MetricSpace.induced (WithLp.toLp 1) (WithLp.toLp_injective 1) inferInstance

/-- The pulled-back `PiLp 2` metric on `Fin n → ℝ` induces `Pi.topologicalSpace`. -/
theorem piLp2MetricSpaceFin_topology_eq_pi (n : ℕ) :
    (piLp2MetricSpaceFin n).toUniformSpace.toTopologicalSpace = Pi.topologicalSpace :=
  (induced_compose (g := WithLp.ofLp) (f := WithLp.toLp 2)
    (tγ := (Pi.topologicalSpace : TopologicalSpace (Fin n → ℝ)))).trans induced_id

/-- The pulled-back `PiLp ⊤` metric on `Fin n → ℝ` induces `Pi.topologicalSpace`. -/
theorem piLpTopMetricSpaceFin_topology_eq_pi (n : ℕ) :
    (piLpTopMetricSpaceFin n).toUniformSpace.toTopologicalSpace = Pi.topologicalSpace :=
  (induced_compose (g := WithLp.ofLp) (f := WithLp.toLp ⊤)
    (tγ := (Pi.topologicalSpace : TopologicalSpace (Fin n → ℝ)))).trans induced_id

/-- The pulled-back `PiLp 1` metric on `Fin 2 → ℝ` induces `Pi.topologicalSpace`. -/
theorem piLp1MetricSpaceFin2_topology_eq_pi :
    piLp1MetricSpaceFin2.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace :=
  (induced_compose (g := WithLp.ofLp) (f := WithLp.toLp 1)
    (tγ := (Pi.topologicalSpace : TopologicalSpace (Fin 2 → ℝ)))).trans induced_id

/-- Open unit ball around `0` in `(Fin 2 → ℝ)` under the Euclidean metric: `{x | x₀² + x₁² < 1}`. -/
theorem euclidean2_ball_zero_one :
    @Metric.ball (Fin 2 → ℝ) (euclideanMetricSpaceFin 2).toPseudoMetricSpace 0 1 =
      {x : Fin 2 → ℝ | (x 0) ^ 2 + (x 1) ^ 2 < 1} := by
  ext x
  change euclideanDist 2 x 0 < 1 ↔ (x 0) ^ 2 + (x 1) ^ 2 < 1
  simp only [euclideanDist_def, Fin.sum_univ_two, Pi.zero_apply, sub_zero]
  rw [Real.sqrt_lt' one_pos, one_pow]

/-- Open unit ball around `0` in `(Fin 2 → ℝ)` under the square metric: `{x | max |x₀| |x₁| < 1}`.
-/
theorem square2_ball_zero_one :
    @Metric.ball (Fin 2 → ℝ) (squareMetricSpaceFin 2).toPseudoMetricSpace 0 1 =
      {x : Fin 2 → ℝ | max |x 0| |x 1| < 1} := by
  ext x
  change squareDist 2 x 0 < 1 ↔ max |x 0| |x 1| < 1
  simp only [squareDist_fin2, Pi.zero_apply, sub_zero]

/-- Open unit ball around `0` in `(Fin 2 → ℝ)` under the Manhattan metric: `{x | |x₀| + |x₁| < 1}`.
-/
theorem manhattan2_ball_zero_one :
    @Metric.ball (Fin 2 → ℝ) manhattanMetricSpaceFin2.toPseudoMetricSpace 0 1 =
      {x : Fin 2 → ℝ | |x 0| + |x 1| < 1} := by
  ext x
  change manhattanDist x 0 < 1 ↔ |x 0| + |x 1| < 1
  simp only [manhattanDist_def, Pi.zero_apply, sub_zero]

/-- Open unit ball around `0` in `EuclideanSpace ℝ (Fin 2)`: `{x | x₀² + x₁² < 1}`. -/
theorem piLp2_fin2_ball_zero_one :
    Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 =
      {x : EuclideanSpace ℝ (Fin 2) | (x 0) ^ 2 + (x 1) ^ 2 < 1} := by
  rw [EuclideanSpace.ball_zero_eq 1 zero_le_one]
  ext x
  simp [Fin.sum_univ_two]

/-- Open unit ball around `0` in `PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)`: `{x | max |x₀| |x₁| < 1}`. -/
theorem piLpTop_fin2_ball_zero_one :
    Metric.ball (0 : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) 1 =
      {x : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) | max |x 0| |x 1| < 1} := by
  ext x
  simp only [Metric.mem_ball, Set.mem_ofPred_eq]
  have hdist : dist x 0 = max |x 0| |x 1| := by
    have hs := squareDist_fin2 (WithLp.ofLp x) (WithLp.ofLp (0 : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)))
    simpa [squareDist] using hs
  rw [hdist]

/-- Open unit ball around `0` in `PiLp 1 (fun _ : Fin 2 ↦ ℝ)`: `{x | |x₀| + |x₁| < 1}`. -/
theorem piLpOne_fin2_ball_zero_one :
    Metric.ball (0 : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) 1 =
      {x : PiLp 1 (fun _ : Fin 2 ↦ ℝ) | |x 0| + |x 1| < 1} := by
  ext x
  simp only [Metric.mem_ball, Set.mem_ofPred_eq]
  rw [piLp_one_dist_fin2]
  simp

end EuclideanAndProductTopologies

section CountableProductMetric

/-- The product metric distance on `ℕ → ℝ` (with 0-based indexing `(i : ℕ) + 1` matching
`i ∈ ℤ₊`): `D(x, y) = ⨆ i : ℕ, min |x i - y i| 1 / (i + 1)`. -/
noncomputable def prodNatDist (x y : ℕ → ℝ) : ℝ :=
  ⨆ i : ℕ, min |x i - y i| 1 / ((i : ℝ) + 1)

/-- Unfolding lemma for `prodNatDist`. -/
lemma prodNatDist_def (x y : ℕ → ℝ) :
    prodNatDist x y = ⨆ i : ℕ, min |x i - y i| 1 / ((i : ℝ) + 1) :=
  rfl

/-- Each term `min |x i - y i| 1 / (i + 1)` is bounded between `0` and `1 / (i + 1)`. -/
lemma prodNatDist_term_bounds (x y : ℕ → ℝ) (i : ℕ) :
    0 ≤ min |x i - y i| 1 / ((i : ℝ) + 1) ∧
      min |x i - y i| 1 / ((i : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := by
  have hpos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  refine ⟨div_nonneg (le_min (abs_nonneg _) zero_le_one) hpos.le, ?_⟩
  exact div_le_div_of_nonneg_right (min_le_right _ _) hpos.le

/-- The range `{ min |x i - y i| 1 / (i + 1) | i : ℕ }` is bounded above by `1`. -/
theorem bddAbove_prodNatDist_range (x y : ℕ → ℝ) :
    BddAbove (Set.range fun i : ℕ ↦ min |x i - y i| 1 / ((i : ℝ) + 1)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨i, rfl⟩
  have hpos : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hle : 1 / ((i : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hpos (by positivity)
  exact (prodNatDist_term_bounds x y i).2.trans hle

/-- Every coordinate term is bounded above by `prodNatDist x y`. -/
theorem le_prodNatDist (x y : ℕ → ℝ) (i : ℕ) :
    min |x i - y i| 1 / ((i : ℝ) + 1) ≤ prodNatDist x y :=
  le_ciSup (bddAbove_prodNatDist_range x y) i

/-- `prodNatDist x y` is bounded above by `1`. -/
theorem prodNatDist_le_one (x y : ℕ → ℝ) : prodNatDist x y ≤ 1 := by
  refine ciSup_le fun i ↦ ?_
  have hpos : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
  exact (prodNatDist_term_bounds x y i).2.trans (div_le_one_of_le₀ hpos (by positivity))

/-- The product distance `prodNatDist` on `ℕ → ℝ` satisfies `IsMetricDist`. -/
theorem isMetricDist_prodNatDist : IsMetricDist prodNatDist := by
  refine (isMetricDist_iff _).mpr ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · exact (prodNatDist_term_bounds x y 0).1.trans (le_prodNatDist x y 0)
  · constructor
    · intro h0
      ext i
      have hterm0 : min |x i - y i| 1 / ((i : ℝ) + 1) = 0 :=
        le_antisymm ((le_prodNatDist x y i).trans_eq h0) (prodNatDist_term_bounds x y i).1
      have hpos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hmin0 : min |x i - y i| 1 = 0 := (div_eq_zero_iff.mp hterm0).resolve_right hpos.ne'
      have habs0 : |x i - y i| = 0 := by
        rcases min_eq_iff.mp hmin0 with ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · norm_num at h
      exact sub_eq_zero.mp (abs_eq_zero.mp habs0)
    · rintro rfl
      refine le_antisymm (ciSup_le fun i ↦ ?_) ((prodNatDist_term_bounds x x 0).1.trans
        (le_prodNatDist x x 0))
      simp
  · simp only [prodNatDist_def, abs_sub_comm]
  · refine ciSup_le fun i ↦ ?_
    have hpos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hbdd := isMetricDist_stdBoundedDist isMetricDist_usualRealDist
    have htri := hbdd.isPseudometric.isQuasiPseudometric.triangle (x i) (y i) (z i)
    calc
      min |x i - z i| 1 / ((i : ℝ) + 1)
        ≤ (min |x i - y i| 1 + min |y i - z i| 1) / ((i : ℝ) + 1) :=
          div_le_div_of_nonneg_right htri hpos.le
      _ = min |x i - y i| 1 / ((i : ℝ) + 1) + min |y i - z i| 1 / ((i : ℝ) + 1) :=
          add_div _ _ _
      _ ≤ prodNatDist x y + prodNatDist y z :=
          add_le_add (le_prodNatDist x y i) (le_prodNatDist y z i)

/-- Compatibility of `prodNatDist` open balls with the product topology `Pi.topologicalSpace` on
`ℕ → ℝ`. -/
theorem isOpen_pi_iff_prodNatDist (s : Set (ℕ → ℝ)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y : ℕ → ℝ, prodNatDist x y < ε → y ∈ s := by
  constructor
  · intro hs x hxs
    obtain ⟨I, U, hU, hIs⟩ := isOpen_pi_iff.mp hs x hxs
    rcases I.eq_empty_or_nonempty with rfl | hI
    · refine ⟨1, zero_lt_one, fun y _ ↦ hIs ?_⟩
      simp
    · have hδ : ∀ i : ℕ, ∃ δ : ℝ, 0 < δ ∧ (i ∈ I → Metric.ball (x i) δ ⊆ U i) := fun i ↦ by
        by_cases hi : i ∈ I
        · obtain ⟨δ, hδpos, hδball⟩ := Metric.isOpen_iff.mp (hU i hi).1 (x i) (hU i hi).2
          exact ⟨δ, hδpos, fun _ ↦ hδball⟩
        · exact ⟨1, zero_lt_one, fun h ↦ (hi h).elim⟩
      choose δ hδpos hδsub using hδ
      let εCoord : ℕ → ℝ := fun i ↦ min (δ i) 1
      have hεCoord_pos : ∀ i : ℕ, 0 < εCoord i := fun i ↦ lt_min (hδpos i) zero_lt_one
      let g : ℕ → ℝ := fun i ↦ εCoord i / ((i : ℝ) + 1)
      obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image I g hI
      have hε_pos : 0 < g i₀ := div_pos (hεCoord_pos i₀) (by positivity)
      refine ⟨g i₀, hε_pos, fun y hy ↦ hIs fun i hi ↦ hδsub i hi ?_⟩
      have hpos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hi_le : g i₀ ≤ g i := hmin i hi
      have hterm_lt : min |x i - y i| 1 / ((i : ℝ) + 1) < εCoord i / ((i : ℝ) + 1) :=
        lt_of_le_of_lt (le_prodNatDist x y i) (lt_of_lt_of_le hy hi_le)
      have hmin_lt : min |x i - y i| 1 < εCoord i :=
        (div_lt_div_iff_of_pos_right hpos).mp hterm_lt
      have hlt_coord : |x i - y i| < εCoord i :=
        min_one_lt_of_le_one hmin_lt (min_le_right _ _)
      have hltδ : |x i - y i| < δ i := lt_of_lt_of_le hlt_coord (min_le_left _ _)
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]
      exact hltδ
  · intro hballs
    refine isOpen_iff_forall_mem_open.mpr fun x hxs ↦ ?_
    obtain ⟨ε, hε, hεs⟩ := hballs x hxs
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
    let V : Set (ℕ → ℝ) :=
      Set.pi (Finset.range (N + 1) : Set ℕ) fun i ↦ Set.Ioo (x i - ε / 2) (x i + ε / 2)
    refine ⟨V, fun y hy ↦ hεs y ?_, ?_, fun i _ ↦ ⟨by linarith, by linarith⟩⟩
    · have hbd : prodNatDist x y ≤ ε / 2 := by
        refine ciSup_le fun i ↦ ?_
        by_cases hi : i < N + 1
        · have hyi : y i ∈ Set.Ioo (x i - ε / 2) (x i + ε / 2) :=
            hy i (Finset.mem_coe.mpr (Finset.mem_range.mpr hi))
          have habs : |x i - y i| ≤ ε / 2 := by
            rw [abs_sub_le_iff]
            exact ⟨by linarith [hyi.1], by linarith [hyi.2]⟩
          have hpos1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
          calc
            min |x i - y i| 1 / ((i : ℝ) + 1) ≤ |x i - y i| / ((i : ℝ) + 1) :=
              div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
            _ ≤ |x i - y i| := div_le_self (abs_nonneg _) hpos1
            _ ≤ ε / 2 := habs
        · have hi_ge : N + 1 ≤ i := Nat.le_of_not_lt hi
          have hden : (N : ℝ) + 1 ≤ (i : ℝ) + 1 := by
            have hle : (N + 1 : ℝ) ≤ (i : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le hi_ge
            linarith
          have hdiv : 1 / ((i : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) hden
          exact (prodNatDist_term_bounds x y i).2.trans (hdiv.trans hN.le)
      linarith
    · exact isOpen_set_pi (Finset.finite_toSet _) fun _ _ ↦ isOpen_Ioo

/-- `MetricSpace` structure on `ℕ → ℝ` with `prodNatDist` whose underlying topology is
definitionally `Pi.topologicalSpace`. -/
@[instance_reducible]
noncomputable def prodNatMetricSpace : MetricSpace (ℕ → ℝ) :=
  @MetricSpace.ofDistTopology (ℕ → ℝ) Pi.topologicalSpace prodNatDist
    isMetricDist_prodNatDist.isPseudometric.isQuasiPseudometric.isPremetric.self
    isMetricDist_prodNatDist.isPseudometric.symm
    isMetricDist_prodNatDist.isPseudometric.isQuasiPseudometric.triangle
    (fun s ↦ isOpen_pi_iff_prodNatDist s)
    (fun _ _ h ↦ isMetricDist_prodNatDist.eq_of_eq_zero h)

/-- The distance in `prodNatMetricSpace` is `prodNatDist`. -/
lemma prodNatMetricSpace_dist (x y : ℕ → ℝ) :
    @dist (ℕ → ℝ) prodNatMetricSpace.toDist x y = prodNatDist x y :=
  rfl

/-- `prodNatMetricSpace` induces `Pi.topologicalSpace` on `ℕ → ℝ`. -/
theorem prodNatMetricSpace_topology_eq_pi :
    prodNatMetricSpace.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace :=
  rfl

/-- Direct `MetricSpace` on `ℕ → ℝ` built solely from `prodNatDist` without replacing the
topology. -/
@[instance_reducible]
noncomputable def prodNatMetricSpaceRaw : MetricSpace (ℕ → ℝ) :=
  metricSpaceOfIsMetricDist prodNatDist isMetricDist_prodNatDist

/-- The topology induced directly by `prodNatDist` coincides with `Pi.topologicalSpace`. -/
theorem prodNatMetricSpaceRaw_topology_eq_pi :
    prodNatMetricSpaceRaw.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace := by
  let pm : PseudoMetricSpace (ℕ → ℝ) := prodNatMetricSpaceRaw.toPseudoMetricSpace
  ext s
  change @IsOpen (ℕ → ℝ) prodNatMetricSpaceRaw.toUniformSpace.toTopologicalSpace s ↔
    @IsOpen (ℕ → ℝ) Pi.topologicalSpace s
  rw [@Metric.isOpen_iff (ℕ → ℝ) pm s, isOpen_pi_iff_prodNatDist s]
  refine forall₂_congr fun x _ ↦ exists_congr fun ε ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h y hy
    apply h
    rw [Metric.mem_ball]
    change prodNatDist y x < ε
    rw [isMetricDist_prodNatDist.isPseudometric.symm y x]
    exact hy
  · intro h y hy
    apply h
    rw [Metric.mem_ball] at hy
    change prodNatDist y x < ε at hy
    rw [isMetricDist_prodNatDist.isPseudometric.symm y x] at hy
    exact hy

end CountableProductMetric

end Papers.arxiv_2510_24997
