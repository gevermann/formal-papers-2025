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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.DerivedSet
public import Mathlib.Topology.EMetricSpace.Paracompact
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Open Sets, Closed Sets, Subspaces, and Equivalent Metrics (Sections 8--9)

This module formalizes Sections 8 ("Open Sets and Closed Sets") and 9 ("Subspaces and Equivalent
Metrics") of Ismail Gemaledin and Iusuf Gemaledin, *An Elementary Expository Study: From Metric
Spaces to Hilbert Spaces* (`arXiv:2510.24997`), under standard Lean axioms.

## Main declarations

* Section 8 (Open sets and closed sets):
  * `isOpen_iff_ball`, `isOpen_iff_mem_nhds`, `isOpen_Ioo_zero_one`, `not_isOpen_Icc`,
    `not_isOpen_Icc_zero_one`: metric characterization of open sets and interval examples on `ℝ`.
  * `isOpen_iff_eq_sUnion_balls`, `Ioo_zero_one_eq_biUnion_balls`, `isOpen_ball_metric`:
    open sets as unions of open balls and openness of open balls.
  * `isOpen_sUnion_metric`, `isOpen_iUnion_metric`, `isOpen_inter_metric`,
    `isOpen_biInter_metric`, `iInter_ball_zero_one_div_add_one`, `iInter_ball_zero_one_div_pos`,
    `not_isOpen_iInter_ball_zero_one_div_add_one`: unions and finite intersections of open sets,
    and the countable-intersection counterexample `{0}` in `ℝ`.
  * `continuous_iff_isOpen_preimage`, `continuous_prod_fst_via_isOpen`,
    `continuous_euclidean2_coord0_via_isOpen`: open-preimage criterion for continuity and
    coordinate projections on `ℝ × ℝ` and `EuclideanSpace ℝ (Fin 2)`.
  * `open_axiom_O1` through `open_axiom_O4`, `open_axioms_O1_to_O4`: topological axioms `O₁`--`O₄`
    for open sets in a metric space.
  * `isClosed_iff_compl_isOpen`, `compl_Icc_eq_union`, `isClosed_Icc_real`,
    `isClopen_empty_metric`, `isClopen_univ_metric`, `preconnectedSpace_iff_forall_isClopen`,
    `connectedSpace_iff_forall_isClopen`, `not_isOpen_and_not_isClosed_Ico_zero_one`: closed sets,
    clopen sets, connectedness, and half-open interval example.
  * `mem_derivedSet_iff_ball`, `one_mem_derivedSet_Ico_zero_one`,
    `exists_seq_mem_diff_tendsto_of_mem_derivedSet`, `IsMetricIsolatedPt`,
    `isMetricIsolatedPt_iff_not_mem_derivedSet`, `Ioo_one_two_subset_derivedSet_example`,
    `zero_isMetricIsolatedPt_example`, `zero_not_mem_derivedSet_example`: limit points,
    injective approximating sequences, and isolated points.
  * `isClosed_iff_derivedSet_subset`, `isClosed_iff_seq_tendsto`,
    `isClosed_iff_forall_infEDist_eq_zero`, `isClosed_iff_forall_infDist_eq_zero`,
    `infDist_empty_eq_zero`: characterizations of closed sets via limit points, sequences, and
    point-to-set distance.
  * `continuous_iff_isClosed_preimage`, `closed_axiom_C1` through `closed_axiom_C4`,
    `closed_axioms_C1_to_C4`, `iUnion_Icc_one_div_add_one`, `iUnion_Icc_one_div_pos`,
    `not_isClosed_Ioc_zero_one`, `zero_mem_derivedSet_Ioc_zero_one`: closed-preimage continuity,
    axioms `C₁`--`C₄`, infinite-union counterexample `(0, 1]`, and `pseudoMetric_normalSpace`,
    `pseudoMetric_normal_separation`.
* Section 9 (Subspaces and equivalent metrics):
  * `IsMetricSubspace`, `isMetricSubspace_iff_isometry`, `isMetricSubspace_iff_diagram`,
    `isMetricSubspace_subtype`, `IsMetricSubspace.continuous`: metric subspaces, pullback
    commuting diagram, and continuity of the inclusion map.
  * `rat_isMetricSubspace_real`, `unitCube`, `unitCube_isMetricSubspace`, `unitCube_dist_eq`,
    `nSphere_mem_iff`, `nSphere_isMetricSubspace`, `nSphere_dist_eq`, `hyperplane`,
    `hyperplane_isMetricSubspace`, `hyperplane_dist_eq`: subspace examples (`ℚ`, `Iⁿ`, `Sⁿ`,
    and coordinate hyperplanes).
  * `IsMetricEquivPair`, `AreMetricallyEquivalent`, `areMetricallyEquivalent_iff_pair`,
    `areMetricallyEquivalent_iff_bijective`, `IsMetricEquivPair.continuous`,
    `hyperplaneIsometryEquivPiLpTop`, `hyperplane_areMetricallyEquivalent_piLpTop`: metric
    equivalence (isometry), commuting diagrams, continuity, and hyperplane equivalence.
  * `IsTopEquivPair`, `AreTopologicallyEquivalent`, `areTopologicallyEquivalent_iff_pair`,
    `AreMetricallyEquivalent.to_top`, `circleOneHomeomorphCircleTwo`,
    `circleOne_areTopologicallyEquivalent_circleTwo`,
    `circleOne_isEmpty_isometryEquiv_circleTwo`,
    `circleOne_not_areMetricallyEquivalent_circleTwo`: topological equivalence and the
    radius-`1` vs. radius-`2` circle counterexample.
  * `continuous_id_of_dist_le`, `homeomorphIdOfDistEquiv`, `topologicalEquiv_id_of_dist_equiv`,
    `homeomorphOfDistEquiv`, `piLpTopHomeomorphEuclidean`,
    `piLpTop_areTopologicallyEquivalent_euclidean`, `euclidean_induced_topEquiv_piLpTop`:
    Lipschitz-domination criteria and equivalence of the supremum and Euclidean metrics on `ℝⁿ`.
  * `topEquiv_tfae`: four-way equivalence characterizing homeomorphisms via continuity, open sets,
    closed sets, and neighborhoods.
  * `areMetricallyEquivalent_refl`, `areMetricallyEquivalent_symm`,
    `areMetricallyEquivalent_trans`, `areTopologicallyEquivalent_refl`,
    `areTopologicallyEquivalent_symm`, `areTopologicallyEquivalent_trans`,
    `equivalence_areMetricallyEquivalent`, `equivalence_areTopologicallyEquivalent`: equivalence
    relations on metric spaces.

## Source correspondence

* Section 8 (`Open Sets and Closed Sets`): open sets, unions of open balls, algebraic properties
  `O₁`--`O₄` and `C₁`--`C₄`, open/closed preimage continuity, limit points, isolated points,
  sequential and distance characterizations of closed sets, and normality of pseudometric spaces.
  For the point-to-set distance characterization of closed sets, both the extended-distance
  formulation (`Metric.infEDist`, valid for all sets including `∅`) and the real-valued
  formulation (`Metric.infDist`, assuming `F.Nonempty` because Mathlib totalizes
  `Metric.infDist x ∅ = 0`) are formalized.
* Section 9 (`Subspaces and Equivalent Metrics`): metric subspaces and canonical examples,
  continuity of inclusions, metric equivalence (isometries) and commuting diagrams, topological
  equivalence (homeomorphisms), Lipschitz-bounded metric comparisons on `ℝⁿ`, the four-way
  characterization of topological equivalence, and the equivalence relations induced on metric
  spaces.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_24997

open Filter Metric Set
open scoped Topology InnerProductSpace

private lemma tendsto_one_div_add_one_zero_aux :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-! ## Section 8: Open Sets and Closed Sets -/

section Section8

/-- A subset `O` of a metric space is open iff every `x ∈ O` has an open ball contained in `O`. -/
theorem isOpen_iff_ball {X : Type*} [MetricSpace X] {O : Set X} :
    IsOpen O ↔ ∀ x ∈ O, ∃ ε > 0, ball x ε ⊆ O :=
  Metric.isOpen_iff

/-- A subset `O` of a metric space is open iff it is a neighborhood of each of its points. -/
theorem isOpen_iff_mem_nhds {X : Type*} [MetricSpace X] {O : Set X} :
    IsOpen O ↔ ∀ x ∈ O, O ∈ 𝓝 x :=
  _root_.isOpen_iff_mem_nhds

/-- On `ℝ`, the open interval `(0, 1)` is open. -/
theorem isOpen_Ioo_zero_one : IsOpen (Ioo (0 : ℝ) 1) :=
  isOpen_Ioo

/-- On `ℝ`, any nonempty closed interval `[a, b]` (`a ≤ b`) is not open. -/
theorem not_isOpen_Icc {a b : ℝ} (hab : a ≤ b) : ¬ IsOpen (Icc a b) := by
  intro hopen
  obtain ⟨ε, hε, hball⟩ := isOpen_iff_ball.mp hopen a ⟨le_rfl, hab⟩
  have hmem : a - ε / 2 ∈ ball a ε := by
    rw [mem_ball, Real.dist_eq]
    have hneg : a - ε / 2 - a = -(ε / 2) := by ring
    rw [hneg, abs_neg, abs_of_pos (half_pos hε)]
    linarith
  have hsub : a ≤ a - ε / 2 := (hball hmem).1
  linarith

/-- On `ℝ`, the closed unit interval `[0, 1]` is not open. -/
theorem not_isOpen_Icc_zero_one : ¬ IsOpen (Icc (0 : ℝ) 1) :=
  not_isOpen_Icc zero_le_one

/-- A subset `O` of a metric space is open iff it is a union of open balls of positive radius. -/
theorem isOpen_iff_eq_sUnion_balls {X : Type*} [MetricSpace X] {O : Set X} :
    IsOpen O ↔
      ∃ C : Set (Set X), C ⊆ {S : Set X | ∃ a : X, ∃ r > 0, S = ball a r} ∧ O = ⋃₀ C := by
  constructor
  · intro hO
    choose r hr_pos hr_sub using isOpen_iff_ball.mp hO
    refine ⟨{S : Set X | ∃ a : X, ∃ ha : a ∈ O, S = ball a (r a ha)}, ?_, ?_⟩
    · rintro S ⟨a, ha, rfl⟩
      exact ⟨a, r a ha, hr_pos a ha, rfl⟩
    · ext x
      simp only [mem_sUnion, mem_ofPred_eq]
      constructor
      · intro hx
        exact ⟨ball x (r x hx), ⟨x, hx, rfl⟩, mem_ball_self (hr_pos x hx)⟩
      · rintro ⟨S, ⟨a, ha, rfl⟩, hxS⟩
        exact hr_sub a ha hxS
  · rintro ⟨C, hC, rfl⟩
    refine isOpen_sUnion fun S hSC ↦ ?_
    obtain ⟨a, r, _, rfl⟩ := hC hSC
    exact isOpen_ball

/-- On `ℝ`, `(0, 1)` equals the union of the open balls `B(x; min x (1 - x))` over `x ∈ (0, 1)`. -/
theorem Ioo_zero_one_eq_biUnion_balls :
    Ioo (0 : ℝ) 1 = ⋃ x ∈ Ioo (0 : ℝ) 1, ball x (min x (1 - x)) := by
  ext y
  simp only [mem_iUnion, mem_ball, Real.dist_eq, exists_prop]
  constructor
  · intro hy
    refine ⟨y, hy, ?_⟩
    rw [sub_self, abs_zero]
    exact lt_min hy.1 (sub_pos.mpr hy.2)
  · rintro ⟨x, hx, hy⟩
    have hy1 : |y - x| < x := lt_of_lt_of_le hy (min_le_left _ _)
    have hy2 : |y - x| < 1 - x := lt_of_lt_of_le hy (min_le_right _ _)
    have hbounds := abs_lt.mp hy1
    have hbounds2 := abs_lt.mp hy2
    exact ⟨by linarith, by linarith⟩

/-- Every open ball in a metric space is an open set. -/
theorem isOpen_ball_metric {X : Type*} [MetricSpace X] (a : X) (r : ℝ) :
    IsOpen (ball a r) := by
  rw [isOpen_iff_ball]
  intro x hx
  rw [mem_ball] at hx
  refine ⟨r - dist x a, sub_pos.mpr hx, fun y hy ↦ ?_⟩
  rw [mem_ball] at hy ⊢
  calc
    dist y a ≤ dist y x + dist x a := dist_triangle y x a
    _ < (r - dist x a) + dist x a := by linarith
    _ = r := sub_add_cancel r (dist x a)

/-- Any union of a collection of open sets in a metric space is open. -/
theorem isOpen_sUnion_metric {X : Type*} [MetricSpace X] {C : Set (Set X)}
    (hC : ∀ O ∈ C, IsOpen O) : IsOpen (⋃₀ C) :=
  isOpen_sUnion hC

/-- Any indexed union of open sets in a metric space is open. -/
theorem isOpen_iUnion_metric {X : Type*} [MetricSpace X] {ι : Type*} {O : ι → Set X}
    (hO : ∀ i, IsOpen (O i)) : IsOpen (⋃ i, O i) :=
  isOpen_iUnion hO

/-- The intersection of two open sets in a metric space is open. -/
theorem isOpen_inter_metric {X : Type*} [MetricSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) : IsOpen (U ∩ V) :=
  hU.inter hV

/-- Any finite indexed intersection of open sets in a metric space is open. -/
theorem isOpen_biInter_metric {X : Type*} [MetricSpace X] {ι : Type*} {s : Set ι}
    (hs : s.Finite) {O : ι → Set X} (hO : ∀ i ∈ s, IsOpen (O i)) :
    IsOpen (⋂ i ∈ s, O i) :=
  hs.isOpen_biInter hO

/-- In `ℝ`, the countable intersection `⋂ n : ℕ, ball 0 (1 / (n + 1))` equals `{0}`. -/
theorem iInter_ball_zero_one_div_add_one :
    (⋂ n : ℕ, ball (0 : ℝ) (1 / ((n : ℝ) + 1))) = {0} := by
  ext x
  simp only [mem_iInter, mem_ball, Real.dist_eq, sub_zero, mem_singleton_iff]
  constructor
  · intro hx
    by_contra hx0
    have hpos : 0 < |x| := abs_pos.mpr hx0
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / |x|)
    have hlt : 1 / ((n : ℝ) + 1) < |x| := by
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h1 : 1 / |x| < (n : ℝ) + 1 :=
        lt_trans hn (lt_add_one (n : ℝ))
      exact (div_lt_iff₀ hn1).mpr (by rwa [div_lt_iff₀ hpos, mul_comm] at h1)
    exact absurd (hx n) (not_lt_of_ge hlt.le)
  · rintro rfl n
    rw [abs_zero]
    positivity

/-- In `ℝ`, the intersection over `n ≥ 1` of `ball 0 (1 / n)` equals `{0}`. -/
theorem iInter_ball_zero_one_div_pos :
    (⋂ n ∈ {n : ℕ | 1 ≤ n}, ball (0 : ℝ) (1 / (n : ℝ))) = {0} := by
  ext x
  simp only [mem_iInter, mem_ofPred_eq, mem_ball, Real.dist_eq, sub_zero, mem_singleton_iff]
  constructor
  · intro hx
    have hx' : ∀ n : ℕ, |x| < 1 / ((n : ℝ) + 1) := by
      intro n
      simpa [Nat.cast_add, Nat.cast_one] using hx (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
    have hmem : x ∈ ⋂ n : ℕ, ball (0 : ℝ) (1 / ((n : ℝ) + 1)) := by
      simpa [mem_iInter, mem_ball, Real.dist_eq] using hx'
    rw [iInter_ball_zero_one_div_add_one] at hmem
    exact hmem
  · rintro rfl n hn
    rw [abs_zero]
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    positivity

/-- The singleton `{0}` is not open in `ℝ`. -/
theorem not_isOpen_singleton_zero_real : ¬ IsOpen ({0} : Set ℝ) := by
  intro hopen
  obtain ⟨ε, hε, hball⟩ := isOpen_iff_ball.mp hopen 0 rfl
  have hmem : ε / 2 ∈ ball (0 : ℝ) ε := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
  have heq : ε / 2 = 0 := hball hmem
  linarith

/-- An infinite intersection of open sets need not be open: `⋂ n, B(0; 1/(n+1))` is not open. -/
theorem not_isOpen_iInter_ball_zero_one_div_add_one :
    ¬ IsOpen (⋂ n : ℕ, ball (0 : ℝ) (1 / ((n : ℝ) + 1))) := by
  rw [iInter_ball_zero_one_div_add_one]
  exact not_isOpen_singleton_zero_real

/-- A map between metric spaces is continuous iff the preimage of every open set is open. -/
theorem continuous_iff_isOpen_preimage {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} :
    Continuous f ↔ ∀ O : Set Y, IsOpen O → IsOpen (f ⁻¹' O) := by
  constructor
  · intro hf O hO
    rw [isOpen_iff_ball]
    intro x hx
    obtain ⟨ε, hε, hballO⟩ := isOpen_iff_ball.mp hO (f x) hx
    obtain ⟨δ, hδ, hfδ⟩ := Metric.continuous_iff.mp hf x ε hε
    refine ⟨δ, hδ, fun y hy ↦ hballO ?_⟩
    exact mem_ball.mpr (hfδ y (mem_ball.mp hy))
  · intro hpre
    rw [Metric.continuous_iff]
    intro a ε hε
    have hopen : IsOpen (f ⁻¹' ball (f a) ε) := hpre _ (isOpen_ball_metric (f a) ε)
    obtain ⟨δ, hδ, hball⟩ := isOpen_iff_ball.mp hopen a (mem_ball_self hε)
    exact ⟨δ, hδ, fun x hx ↦ mem_ball.mp (hball (mem_ball.mpr hx))⟩

/-- The coordinate projection `ℝ × ℝ → ℝ`, `(x, y) ↦ x`, is continuous via open preimages. -/
theorem continuous_prod_fst_via_isOpen : Continuous (fun p : ℝ × ℝ ↦ p.1) := by
  rw [continuous_iff_isOpen_preimage]
  intro O hO
  have hpre : (fun p : ℝ × ℝ ↦ p.1) ⁻¹' O = O ×ˢ (univ : Set ℝ) := by
    ext ⟨x, y⟩
    simp
  rw [hpre]
  exact hO.prod isOpen_univ

/-- The first coordinate projection `EuclideanSpace ℝ (Fin 2) → ℝ` is continuous via open
preimages. -/
theorem continuous_euclidean2_coord0_via_isOpen :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := by
  rw [continuous_iff_isOpen_preimage]
  intro O hO
  rw [isOpen_iff_ball]
  intro x hx
  obtain ⟨ε, hε, hballO⟩ := isOpen_iff_ball.mp hO (x 0) hx
  refine ⟨ε, hε, fun y hy ↦ hballO ?_⟩
  rw [mem_ball] at hy ⊢
  exact lt_of_le_of_lt (PiLp.dist_apply_le y x 0) hy

/-- Open-set axiom `O₁`: the empty set is open. -/
theorem open_axiom_O1 {X : Type*} [MetricSpace X] : IsOpen (∅ : Set X) :=
  isOpen_empty

/-- Open-set axiom `O₂`: the entire metric space is open. -/
theorem open_axiom_O2 {X : Type*} [MetricSpace X] : IsOpen (univ : Set X) :=
  isOpen_univ

/-- Open-set axiom `O₃`: any finite intersection of open sets is open. -/
theorem open_axiom_O3 {X : Type*} [MetricSpace X] (F : Set (Set X)) (hF : F.Finite)
    (hopen : ∀ U ∈ F, IsOpen U) : IsOpen (⋂₀ F) :=
  hF.isOpen_sInter hopen

/-- Open-set axiom `O₄`: any union of open sets is open. -/
theorem open_axiom_O4 {X : Type*} [MetricSpace X] (C : Set (Set X))
    (hopen : ∀ U ∈ C, IsOpen U) : IsOpen (⋃₀ C) :=
  isOpen_sUnion hopen

/-- Combined statement of the four open-set axioms `O₁`--`O₄` for a metric space. -/
theorem open_axioms_O1_to_O4 {X : Type*} [MetricSpace X] :
    IsOpen (∅ : Set X) ∧
      IsOpen (univ : Set X) ∧
      (∀ F : Set (Set X), F.Finite → (∀ U ∈ F, IsOpen U) → IsOpen (⋂₀ F)) ∧
      (∀ C : Set (Set X), (∀ U ∈ C, IsOpen U) → IsOpen (⋃₀ C)) :=
  ⟨open_axiom_O1, open_axiom_O2, open_axiom_O3, open_axiom_O4⟩

/-- A subset `F` of a metric space is closed iff its complement `Fᶜ` is open. -/
theorem isClosed_iff_compl_isOpen {X : Type*} [MetricSpace X] {F : Set X} :
    IsClosed F ↔ IsOpen Fᶜ :=
  isOpen_compl_iff.symm

/-- On `ℝ`, the complement of `[a, b]` is `(-∞, a) ∪ (b, ∞)`. -/
theorem compl_Icc_eq_union (a b : ℝ) : (Icc a b)ᶜ = Iio a ∪ Ioi b := by
  ext x
  simp only [mem_compl_iff, mem_Icc, not_and, not_le, mem_union, mem_Iio, mem_Ioi]
  constructor
  · intro h
    rcases lt_or_ge x a with hxa | hax
    · exact Or.inl hxa
    · exact Or.inr (h hax)
  · rintro (hxa | hbx) hax
    · linarith
    · exact hbx

/-- On `ℝ`, every closed interval `[a, b]` is closed. -/
theorem isClosed_Icc_real (a b : ℝ) : IsClosed (Icc a b) := by
  rw [isClosed_iff_compl_isOpen, compl_Icc_eq_union]
  exact isOpen_Iio.union isOpen_Ioi

/-- The empty set is clopen in any metric space. -/
theorem isClopen_empty_metric {X : Type*} [MetricSpace X] : IsClopen (∅ : Set X) :=
  isClopen_empty

/-- The whole space is clopen in any metric space. -/
theorem isClopen_univ_metric {X : Type*} [MetricSpace X] : IsClopen (univ : Set X) :=
  isClopen_univ

/-- A metric space is preconnected iff its only clopen subsets are `∅` and `univ`. -/
theorem preconnectedSpace_iff_forall_isClopen {X : Type*} [MetricSpace X] :
    PreconnectedSpace X ↔ ∀ s : Set X, IsClopen s → s = ∅ ∨ s = univ :=
  preconnectedSpace_iff_clopen

/-- A nonempty metric space is connected iff its only clopen subsets are `∅` and `univ`. -/
theorem connectedSpace_iff_forall_isClopen {X : Type*} [MetricSpace X] [Nonempty X] :
    ConnectedSpace X ↔ ∀ s : Set X, IsClopen s → s = ∅ ∨ s = univ := by
  rw [connectedSpace_iff_clopen]
  exact and_iff_right ‹Nonempty X›

/-- On `ℝ`, `[0, 1)` is not open. -/
theorem not_isOpen_Ico_zero_one : ¬ IsOpen (Ico (0 : ℝ) 1) := by
  intro hopen
  obtain ⟨ε, hε, hball⟩ := isOpen_iff_ball.mp hopen 0 ⟨le_rfl, zero_lt_one⟩
  have hmem : -(ε / 2) ∈ ball (0 : ℝ) ε := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hε)]
    linarith
  have h0 : (0 : ℝ) ≤ -(ε / 2) := (hball hmem).1
  linarith

/-- On `ℝ`, `[0, 1)` is not closed. -/
theorem not_isClosed_Ico_zero_one : ¬ IsClosed (Ico (0 : ℝ) 1) := by
  rw [isClosed_iff_compl_isOpen]
  intro hopen
  obtain ⟨ε, hε, hball⟩ := isOpen_iff_ball.mp hopen 1 (by simp)
  have hmem : max (1 / 2 : ℝ) (1 - ε / 2) ∈ ball (1 : ℝ) ε := by
    rw [mem_ball, Real.dist_eq]
    have h1 : 1 - ε / 2 ≤ max (1 / 2 : ℝ) (1 - ε / 2) := le_max_right _ _
    have h2 : max (1 / 2 : ℝ) (1 - ε / 2) ≤ 1 := max_le (by norm_num) (by linarith)
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hnot : max (1 / 2 : ℝ) (1 - ε / 2) ∉ Ico (0 : ℝ) 1 := hball hmem
  have hmemIco : max (1 / 2 : ℝ) (1 - ε / 2) ∈ Ico (0 : ℝ) 1 := by
    refine ⟨le_trans (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
  exact hnot hmemIco

/-- On `ℝ`, `[0, 1)` is neither open nor closed. -/
theorem not_isOpen_and_not_isClosed_Ico_zero_one :
    ¬ IsOpen (Ico (0 : ℝ) 1) ∧ ¬ IsClosed (Ico (0 : ℝ) 1) :=
  ⟨not_isOpen_Ico_zero_one, not_isClosed_Ico_zero_one⟩

/-- In a metric space, `b` is a limit point of `A` iff every open ball `ball b ε` (`ε > 0`)
contains a point of `A` distinct from `b`. -/
theorem mem_derivedSet_iff_ball {X : Type*} [MetricSpace X] {A : Set X} {b : X} :
    b ∈ derivedSet A ↔ ∀ ε > 0, ∃ x ∈ A, x ≠ b ∧ x ∈ ball b ε := by
  rw [mem_derivedSet, accPt_iff_nhds]
  constructor
  · intro h ε hε
    obtain ⟨x, ⟨hxball, hxA⟩, hne⟩ := h (ball b ε) (ball_mem_nhds b hε)
    exact ⟨x, hxA, hne, hxball⟩
  · intro h U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨x, hxA, hne, hxball⟩ := h ε hε
    exact ⟨x, ⟨hball hxball, hxA⟩, hne⟩

/-- On `ℝ`, `1` is a limit point of `[0, 1)` not belonging to `[0, 1)`. -/
theorem one_mem_derivedSet_Ico_zero_one :
    (1 : ℝ) ∈ derivedSet (Ico (0 : ℝ) 1) ∧ (1 : ℝ) ∉ Ico (0 : ℝ) 1 := by
  refine ⟨?_, fun h ↦ lt_irrefl (1 : ℝ) h.2⟩
  rw [mem_derivedSet_iff_ball]
  intro ε hε
  let y : ℝ := max (1 / 2) (1 - ε / 2)
  have hy_mem : y ∈ Ico (0 : ℝ) 1 :=
    ⟨le_trans (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
  have hy_lt : y < 1 := hy_mem.2
  have hy_ge : 1 - ε / 2 ≤ y := le_max_right _ _
  refine ⟨y, hy_mem, hy_lt.ne, ?_⟩
  rw [mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hy_lt)]
  linarith

/-- Every limit point `b` of `A` in a metric space is the limit of an injective sequence of points
in `A \ {b}`. -/
theorem exists_seq_mem_diff_tendsto_of_mem_derivedSet {X : Type*} [MetricSpace X]
    {A : Set X} {b : X} (hb : b ∈ derivedSet A) :
    ∃ a : ℕ → X, Function.Injective a ∧ (∀ n : ℕ, a n ∈ A \ {b}) ∧
      Tendsto a atTop (𝓝 b) := by
  have hpick : ∀ r : ℝ, 0 < r → ∃ x : X, x ∈ A \ {b} ∧ x ∈ ball b r := by
    intro r hr
    obtain ⟨x, hxA, hne, hxball⟩ := mem_derivedSet_iff_ball.mp hb r hr
    exact ⟨x, ⟨hxA, hne⟩, hxball⟩
  let P : Type _ := {x : X // x ∈ A \ {b}}
  let step : P → ℕ → P := fun prev n ↦
    let r : ℝ := min (1 / ((n : ℝ) + 2)) (dist prev.1 b)
    have hr : 0 < r := lt_min (by positivity) (dist_pos.mpr prev.2.2)
    let ex := hpick r hr
    ⟨ex.choose, ex.choose_spec.1⟩
  let seq : ℕ → P := Nat.rec
    (let ex0 := hpick 1 one_pos
     ⟨ex0.choose, ex0.choose_spec.1⟩)
    (fun n prev ↦ step prev n)
  let a : ℕ → X := fun n ↦ (seq n).1
  have hmem : ∀ n : ℕ, a n ∈ A \ {b} := fun n ↦ (seq n).2
  have hbound : ∀ n : ℕ, dist (a n) b < 1 / ((n : ℝ) + 1) := by
    intro n
    cases n with
    | zero =>
      simpa [a, seq] using (hpick 1 one_pos).choose_spec.2
    | succ k =>
      have hk : dist (a (k + 1)) b < min (1 / ((k : ℝ) + 2)) (dist (a k) b) := by
        let prev := seq k
        have hpos : 0 < min (1 / ((k : ℝ) + 2)) (dist prev.1 b) :=
          lt_min (by positivity) (dist_pos.mpr prev.2.2)
        simpa [a, seq, step, prev] using (hpick _ hpos).choose_spec.2
      have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      exact lt_of_lt_of_le hk (min_le_left _ _)
  have hstep_lt : ∀ n : ℕ, dist (a (n + 1)) b < dist (a n) b := by
    intro n
    let prev := seq n
    have hpos : 0 < min (1 / ((n : ℝ) + 2)) (dist prev.1 b) :=
      lt_min (by positivity) (dist_pos.mpr prev.2.2)
    have hlt : dist (a (n + 1)) b < min (1 / ((n : ℝ) + 2)) (dist prev.1 b) := by
      simpa [a, seq, step, prev] using (hpick _ hpos).choose_spec.2
    exact lt_of_lt_of_le hlt (min_le_right _ _)
  have hinj : Function.Injective a := by
    have hanti : StrictAnti (fun n ↦ dist (a n) b) := strictAnti_nat_of_succ_lt hstep_lt
    intro m n hmn
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hanti hlt).ne' (congrArg (fun x ↦ dist x b) hmn)
    · exact (hanti hgt).ne (congrArg (fun x ↦ dist x b) hmn)
  have hlim : Tendsto a atTop (𝓝 b) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hbound n).le)
      tendsto_one_div_add_one_zero_aux
  exact ⟨a, hinj, hmem, hlim⟩

/-- A point `b ∈ A` is an isolated point of `A` if some open ball around `b` meets `A` only
at `b`. -/
def IsMetricIsolatedPt {X : Type*} [MetricSpace X] (A : Set X) (b : X) : Prop :=
  b ∈ A ∧ ∃ δ > 0, ball b δ ∩ A = {b}

/-- Unfolding lemma for `IsMetricIsolatedPt`. -/
theorem isMetricIsolatedPt_def {X : Type*} [MetricSpace X] {A : Set X} {b : X} :
    IsMetricIsolatedPt A b ↔ b ∈ A ∧ ∃ δ > 0, ball b δ ∩ A = {b} :=
  Iff.rfl

/-- An isolated point of `A` is a point of `A` that is not a limit point of `A`. -/
theorem isMetricIsolatedPt_iff_not_mem_derivedSet {X : Type*} [MetricSpace X]
    {A : Set X} {b : X} :
    IsMetricIsolatedPt A b ↔ b ∈ A ∧ b ∉ derivedSet A := by
  rw [isMetricIsolatedPt_def, mem_derivedSet_iff_ball]
  push Not
  refine and_congr_right fun hbA ↦ ?_
  constructor
  · rintro ⟨δ, hδ, hinter⟩
    refine ⟨δ, hδ, fun x hxA hne hxball ↦ hne ?_⟩
    have hx : x ∈ ball b δ ∩ A := ⟨hxball, hxA⟩
    rw [hinter, mem_singleton_iff] at hx
    exact hx
  · rintro ⟨δ, hδ, huniq⟩
    refine ⟨δ, hδ, ?_⟩
    ext x
    simp only [mem_inter_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hxball, hxA⟩
      by_contra hne
      exact huniq x hxA hne hxball
    · rintro rfl
      exact ⟨mem_ball_self hδ, hbA⟩

/-- In `ℝ`, every point of `(1, 2)` is a limit point of `A = {0} ∪ (1, 2)`. -/
theorem Ioo_one_two_subset_derivedSet_example :
    Ioo (1 : ℝ) 2 ⊆ derivedSet (({0} : Set ℝ) ∪ Ioo 1 2) := by
  intro x hx
  rw [mem_derivedSet_iff_ball]
  intro ε hε
  let r : ℝ := min (ε / 2) ((2 - x) / 2)
  have hr : 0 < r := lt_min (half_pos hε) (half_pos (sub_pos.mpr hx.2))
  refine ⟨x + r, Or.inr ⟨by linarith [hx.1], ?_⟩, by linarith, ?_⟩
  · have hr2 : r ≤ (2 - x) / 2 := min_le_right _ _
    linarith [hx.2]
  · rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hr]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)

/-- In `ℝ`, `0` is an isolated point of `A = {0} ∪ (1, 2)` witnessed by `ball 0 (1 / 2)`. -/
theorem zero_isMetricIsolatedPt_example :
    IsMetricIsolatedPt (({0} : Set ℝ) ∪ Ioo 1 2) 0 := by
  refine ⟨Or.inl rfl, 1 / 2, by norm_num, ?_⟩
  ext x
  simp only [mem_inter_iff, mem_ball, Real.dist_eq, sub_zero, mem_union, mem_singleton_iff,
    mem_Ioo]
  constructor
  · rintro ⟨hxball, rfl | hx⟩
    · rfl
    · have hlt : x < 1 / 2 := (abs_lt.mp hxball).2
      linarith [hx.1]
  · rintro rfl
    norm_num

/-- In `ℝ`, `0` is not a limit point of `A = {0} ∪ (1, 2)`. -/
theorem zero_not_mem_derivedSet_example :
    (0 : ℝ) ∉ derivedSet (({0} : Set ℝ) ∪ Ioo 1 2) :=
  (isMetricIsolatedPt_iff_not_mem_derivedSet.mp zero_isMetricIsolatedPt_example).2

/-- A subset `F` of a metric space is closed iff it contains all of its limit points. -/
theorem isClosed_iff_derivedSet_subset {X : Type*} [MetricSpace X] {F : Set X} :
    IsClosed F ↔ derivedSet F ⊆ F :=
  _root_.isClosed_iff_derivedSet_subset F

/-- Sequential characterization of closed sets: `F` is closed iff limits of sequences in `F` lie
in `F`. -/
theorem isClosed_iff_seq_tendsto {X : Type*} [MetricSpace X] {F : Set X} :
    IsClosed F ↔
      ∀ (a : ℕ → X) (x : X), (∀ n : ℕ, a n ∈ F) → Tendsto a atTop (𝓝 x) → x ∈ F := by
  constructor
  · intro hF a x ha hlim
    exact hF.mem_of_tendsto hlim (Eventually.of_forall ha)
  · intro hseq
    rw [isClosed_iff_derivedSet_subset]
    intro b hb
    obtain ⟨a, _, ha, hlim⟩ := exists_seq_mem_diff_tendsto_of_mem_derivedSet hb
    exact hseq a b (fun n ↦ (ha n).1) hlim

/-- Extended-distance characterization of closed sets (valid for all `F`, including `∅`). -/
theorem isClosed_iff_forall_infEDist_eq_zero {X : Type*} [MetricSpace X] {F : Set X} :
    IsClosed F ↔ ∀ x : X, infEDist x F = 0 → x ∈ F := by
  constructor
  · intro hF x hx
    exact hF.closure_subset (mem_closure_iff_infEDist_zero.mpr hx)
  · intro h
    rw [← closure_subset_iff_isClosed]
    intro x hx
    exact h x (mem_closure_iff_infEDist_zero.mp hx)

/-- Real-valued point-to-set distance characterization of closed sets for nonempty `F`. -/
theorem isClosed_iff_forall_infDist_eq_zero {X : Type*} [MetricSpace X] {F : Set X}
    (hF : F.Nonempty) :
    IsClosed F ↔ ∀ x : X, infDist x F = 0 → x ∈ F := by
  constructor
  · intro hclosed x hx
    exact hclosed.closure_subset ((mem_closure_iff_infDist_zero hF).mpr hx)
  · intro h
    rw [← closure_subset_iff_isClosed]
    intro x hx
    exact h x ((mem_closure_iff_infDist_zero hF).mp hx)

/-- In Mathlib's totalized real-valued `Metric.infDist`, `infDist x ∅ = 0`, explaining why
`F.Nonempty` is required in `isClosed_iff_forall_infDist_eq_zero` while
`isClosed_iff_forall_infEDist_eq_zero` holds unconditionally. -/
theorem infDist_empty_eq_zero {X : Type*} [MetricSpace X] (x : X) :
    infDist x (∅ : Set X) = 0 :=
  Metric.infDist_empty

/-- A map between metric spaces is continuous iff the preimage of every closed set is closed. -/
theorem continuous_iff_isClosed_preimage {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} :
    Continuous f ↔ ∀ F : Set Y, IsClosed F → IsClosed (f ⁻¹' F) := by
  rw [continuous_iff_isOpen_preimage]
  constructor
  · intro h F hF
    rw [isClosed_iff_compl_isOpen, ← preimage_compl]
    exact h Fᶜ (isClosed_iff_compl_isOpen.mp hF)
  · intro h O hO
    have hclosed : IsClosed (f ⁻¹' Oᶜ) := h Oᶜ (by simpa [isClosed_iff_compl_isOpen] using hO)
    rw [← compl_compl (f ⁻¹' O), ← isClosed_iff_compl_isOpen, ← preimage_compl]
    exact hclosed

/-- Closed-set axiom `C₁`: the entire metric space is closed. -/
theorem closed_axiom_C1 {X : Type*} [MetricSpace X] : IsClosed (univ : Set X) :=
  isClosed_univ

/-- Closed-set axiom `C₂`: the empty set is closed. -/
theorem closed_axiom_C2 {X : Type*} [MetricSpace X] : IsClosed (∅ : Set X) :=
  isClosed_empty

/-- Closed-set axiom `C₃`: any finite union of closed sets is closed. -/
theorem closed_axiom_C3 {X : Type*} [MetricSpace X] (F : Set (Set X)) (hF : F.Finite)
    (hclosed : ∀ s ∈ F, IsClosed s) : IsClosed (⋃₀ F) :=
  hF.isClosed_sUnion hclosed

/-- Closed-set axiom `C₄`: any intersection of closed sets is closed. -/
theorem closed_axiom_C4 {X : Type*} [MetricSpace X] (C : Set (Set X))
    (hclosed : ∀ s ∈ C, IsClosed s) : IsClosed (⋂₀ C) :=
  isClosed_sInter hclosed

/-- Combined statement of the four closed-set axioms `C₁`--`C₄` for a metric space. -/
theorem closed_axioms_C1_to_C4 {X : Type*} [MetricSpace X] :
    IsClosed (univ : Set X) ∧
      IsClosed (∅ : Set X) ∧
      (∀ F : Set (Set X), F.Finite → (∀ s ∈ F, IsClosed s) → IsClosed (⋃₀ F)) ∧
      (∀ C : Set (Set X), (∀ s ∈ C, IsClosed s) → IsClosed (⋂₀ C)) :=
  ⟨closed_axiom_C1, closed_axiom_C2, closed_axiom_C3, closed_axiom_C4⟩

/-- In `ℝ`, `⋃ n : ℕ, [1 / (n + 1), 1] = (0, 1]`. -/
theorem iUnion_Icc_one_div_add_one :
    (⋃ n : ℕ, Icc ((1 : ℝ) / ((n : ℝ) + 1)) 1) = Ioc (0 : ℝ) 1 := by
  ext x
  simp only [mem_iUnion, mem_Icc, mem_Ioc]
  constructor
  · rintro ⟨n, h1, h2⟩
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact ⟨lt_of_lt_of_le hn h1, h2⟩
  · rintro ⟨hx0, hx1⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / x)
    refine ⟨n, ?_, hx1⟩
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlt : 1 / x < (n : ℝ) + 1 := lt_trans hn (lt_add_one (n : ℝ))
    exact ((div_lt_iff₀ hn1).mpr (by rwa [div_lt_iff₀ hx0, mul_comm] at hlt)).le

/-- In `ℝ`, `⋃ n ≥ 1, [1 / n, 1] = (0, 1]`. -/
theorem iUnion_Icc_one_div_pos :
    (⋃ n ∈ {n : ℕ | 1 ≤ n}, Icc ((1 : ℝ) / (n : ℝ)) 1) = Ioc (0 : ℝ) 1 := by
  ext x
  simp only [mem_iUnion, mem_ofPred_eq, exists_prop, mem_Icc, mem_Ioc]
  constructor
  · rintro ⟨n, hn, h1, h2⟩
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    exact ⟨lt_of_lt_of_le (div_pos one_pos hnpos) h1, h2⟩
  · rintro ⟨hx0, hx1⟩
    have hxmem : x ∈ ⋃ n : ℕ, Icc ((1 : ℝ) / ((n : ℝ) + 1)) 1 := by
      rw [iUnion_Icc_one_div_add_one]
      exact ⟨hx0, hx1⟩
    rw [mem_iUnion] at hxmem
    obtain ⟨n, h1, h2⟩ := hxmem
    refine ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n), ?_, h2⟩
    simpa [Nat.cast_add, Nat.cast_one] using h1

/-- An infinite union of closed sets need not be closed: `(0, 1]` is not closed in `ℝ`. -/
theorem not_isClosed_Ioc_zero_one : ¬ IsClosed (Ioc (0 : ℝ) 1) := by
  intro hclosed
  have hseq : ∀ n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ∈ Ioc (0 : ℝ) 1 := by
    intro n
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨by positivity, div_le_one_of_le₀ hn (by positivity)⟩
  have h0 : (0 : ℝ) ∈ Ioc (0 : ℝ) 1 :=
    (isClosed_iff_seq_tendsto.mp hclosed) _ 0 hseq tendsto_one_div_add_one_zero_aux
  exact lt_irrefl (0 : ℝ) h0.1

/-- On `ℝ`, `0` is a limit point of `(0, 1]` that does not belong to `(0, 1]`. -/
theorem zero_mem_derivedSet_Ioc_zero_one :
    (0 : ℝ) ∈ derivedSet (Ioc (0 : ℝ) 1) ∧ (0 : ℝ) ∉ Ioc (0 : ℝ) 1 := by
  refine ⟨?_, fun h ↦ lt_irrefl (0 : ℝ) h.1⟩
  rw [mem_derivedSet_iff_ball]
  intro ε hε
  let y : ℝ := min (ε / 2) (1 / 2)
  have hy : 0 < y := lt_min (half_pos hε) (by norm_num)
  refine ⟨y, ⟨hy, le_trans (min_le_right _ _) (by norm_num)⟩, hy.ne', ?_⟩
  rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy]
  exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)

/-- Every pseudometric space is a normal topological space. -/
theorem pseudoMetric_normalSpace {X : Type*} [PseudoMetricSpace X] : NormalSpace X :=
  inferInstance

/-- Any two disjoint closed sets in a pseudometric space can be separated by disjoint open sets. -/
theorem pseudoMetric_normal_separation {X : Type*} [PseudoMetricSpace X] (s t : Set X)
    (hs : IsClosed s) (ht : IsClosed t) (hd : Disjoint s t) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ s ⊆ U ∧ t ⊆ V ∧ Disjoint U V :=
  normal_separation hs ht hd

end Section8

/-! ## Section 9: Subspaces and Equivalent Metrics -/

section Section9

/-- `(Y, d')` is a metric subspace of `(X, d)` via `i : Y → X` when `d'` equals the pullback
`d ∘ (i × i)`. -/
def IsMetricSubspace {X Y : Type*} [MetricSpace X] [MetricSpace Y] (i : Y → X) : Prop :=
  ∀ y₁ y₂ : Y, dist y₁ y₂ = dist (i y₁) (i y₂)

/-- Unfolding lemma for `IsMetricSubspace`. -/
theorem isMetricSubspace_def {X Y : Type*} [MetricSpace X] [MetricSpace Y] (i : Y → X) :
    IsMetricSubspace i ↔ ∀ y₁ y₂ : Y, dist y₁ y₂ = dist (i y₁) (i y₂) :=
  Iff.rfl

/-- `IsMetricSubspace i` is equivalent to `Isometry i`. -/
theorem isMetricSubspace_iff_isometry {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (i : Y → X) :
    IsMetricSubspace i ↔ Isometry i := by
  rw [isMetricSubspace_def, isometry_iff_dist_eq]
  exact forall₂_congr fun _ _ ↦ eq_comm

/-- Commuting-diagram characterization `d' = d ∘ (i × i)` of `IsMetricSubspace`. -/
theorem isMetricSubspace_iff_diagram {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (i : Y → X) :
    IsMetricSubspace i ↔
      (fun p : Y × Y ↦ dist p.1 p.2) = (fun p : X × X ↦ dist p.1 p.2) ∘ Prod.map i i := by
  rw [isMetricSubspace_def]
  constructor
  · intro h
    ext ⟨y₁, y₂⟩
    exact h y₁ y₂
  · intro h y₁ y₂
    exact congrFun h (y₁, y₂)

/-- Every subspace inclusion `i : Y → X` is injective. -/
theorem IsMetricSubspace.injective {X Y : Type*} [MetricSpace X] [MetricSpace Y] {i : Y → X}
    (hi : IsMetricSubspace i) : Function.Injective i :=
  (isMetricSubspace_iff_isometry i).mp hi |>.injective

/-- Every subset `S : Set X` equipped with its canonical subtype metric is a subspace of `X`. -/
theorem isMetricSubspace_subtype {X : Type*} [MetricSpace X] (S : Set X) :
    IsMetricSubspace (Subtype.val : S → X) :=
  fun _ _ ↦ rfl

/-- `ℚ` with `d(a, b) = |a - b|` is a metric subspace of `ℝ` via `Rat.cast`. -/
theorem rat_isMetricSubspace_real : IsMetricSubspace (Rat.cast : ℚ → ℝ) :=
  fun a b ↦ by rw [Rat.dist_eq, Real.dist_eq]

/-- The unit `n`-cube `Iⁿ` inside `PiLp ⊤ (fun _ : Fin n ↦ ℝ)`. -/
def unitCube (n : ℕ) : Set (PiLp ⊤ (fun _ : Fin n ↦ ℝ)) :=
  {x | ∀ i : Fin n, x i ∈ Icc 0 1}

/-- Membership characterization for `unitCube n`. -/
theorem mem_unitCube {n : ℕ} {x : PiLp ⊤ (fun _ : Fin n ↦ ℝ)} :
    x ∈ unitCube n ↔ ∀ i : Fin n, x i ∈ Icc 0 1 :=
  Iff.rfl

/-- The unit `n`-cube is a metric subspace of `ℝⁿ` with the supremum metric. -/
theorem unitCube_isMetricSubspace (n : ℕ) :
    IsMetricSubspace (Subtype.val : unitCube n → PiLp ⊤ (fun _ : Fin n ↦ ℝ)) :=
  isMetricSubspace_subtype (unitCube n)

/-- Distance on `unitCube n` is the supremum of coordinate differences `|x_i - y_i|`. -/
theorem unitCube_dist_eq {n : ℕ} (x y : unitCube n) :
    dist x y = ⨆ i : Fin n, |x.1 i - y.1 i| := by
  change dist x.1 y.1 = ⨆ i : Fin n, |x.1 i - y.1 i|
  rw [PiLp.dist_eq_iSup]
  simp_rw [Real.dist_eq]

/-- For `n + 1` coordinates, distance on `unitCube (n + 1)` equals the finite maximum of
`|x_i - y_i|`. -/
theorem unitCube_dist_eq_sup' {n : ℕ} (x y : unitCube (n + 1)) :
    dist x y = Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n + 1) ↦ |x.1 i - y.1 i|) := by
  rw [unitCube_dist_eq]
  refine le_antisymm ?_ ?_
  · exact ciSup_le fun i ↦ Finset.le_sup' (fun j ↦ |x.1 j - y.1 j|) (Finset.mem_univ i)
  · exact Finset.sup'_le _ _ fun i _ ↦
      le_ciSup (f := fun j : Fin (n + 1) ↦ |x.1 j - y.1 j|) (Finite.bddAbove_range _) i

/-- A point lies on the unit `n`-sphere in `EuclideanSpace ℝ (Fin (n + 1))` iff the sum of squares
of its coordinates equals `1`. -/
theorem nSphere_mem_iff {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    x ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↔ ∑ i : Fin (n + 1), (x i) ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm]
  constructor
  · intro hx
    have hsq : ‖x‖ ^ 2 = 1 := by rw [hx, one_pow]
    simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using hsq
  · intro hsum
    have hsq : ‖x‖ ^ 2 = 1 ^ 2 := by
      simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, one_pow] using hsum
    nlinarith [norm_nonneg x]

/-- The unit `n`-sphere is a metric subspace of `EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem nSphere_isMetricSubspace (n : ℕ) :
    IsMetricSubspace
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1))) :=
  isMetricSubspace_subtype _

/-- Distance on the unit `n`-sphere equals the Euclidean distance `√(∑ i, (x_i - y_i)^2)`. -/
theorem nSphere_dist_eq {n : ℕ} (x y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    dist x y = √(∑ i : Fin (n + 1), (x.1 i - y.1 i) ^ 2) := by
  change dist x.1 y.1 = _
  rw [EuclideanSpace.dist_eq]
  simp_rw [Real.dist_eq, sq_abs]

/-- The coordinate hyperplane `{x ∈ ℝⁿ⁺¹ | x_last = 0}` inside
`PiLp ⊤ (fun _ : Fin (n + 1) ↦ ℝ)`. -/
def hyperplane (n : ℕ) : Set (PiLp ⊤ (fun _ : Fin (n + 1) ↦ ℝ)) :=
  {x | x (Fin.last n) = 0}

/-- Membership characterization for `hyperplane n`. -/
theorem mem_hyperplane {n : ℕ} {x : PiLp ⊤ (fun _ : Fin (n + 1) ↦ ℝ)} :
    x ∈ hyperplane n ↔ x (Fin.last n) = 0 :=
  Iff.rfl

/-- `hyperplane n` is a metric subspace of `PiLp ⊤ (fun _ : Fin (n + 1) ↦ ℝ)`. -/
theorem hyperplane_isMetricSubspace (n : ℕ) :
    IsMetricSubspace (Subtype.val : hyperplane n → PiLp ⊤ (fun _ : Fin (n + 1) ↦ ℝ)) :=
  isMetricSubspace_subtype (hyperplane n)

/-- Distance on `hyperplane n` equals the supremum over the first `n` coordinates. -/
theorem hyperplane_dist_eq {n : ℕ} (x y : hyperplane n) :
    dist x y = ⨆ i : Fin n, |x.1 i.castSucc - y.1 i.castSucc| := by
  change dist x.1 y.1 = _
  rw [PiLp.dist_eq_iSup]
  simp_rw [Real.dist_eq]
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun j ↦ ?_
    refine Fin.lastCases ?_
      (fun i ↦ le_ciSup (f := fun k : Fin n ↦ |x.1 k.castSucc - y.1 k.castSucc|)
        (Finite.bddAbove_range _) i) j
    have hx0 : x.1 (Fin.last n) = 0 := x.2
    have hy0 : y.1 (Fin.last n) = 0 := y.2
    rw [hx0, hy0, sub_zero, abs_zero]
    exact Real.iSup_nonneg fun _ ↦ abs_nonneg _
  · exact Real.iSup_le
      (fun i ↦ le_ciSup (f := fun j : Fin (n + 1) ↦ |x.1 j - y.1 j|)
        (Finite.bddAbove_range _) i.castSucc)
      (Real.iSup_nonneg fun _ ↦ abs_nonneg _)

/-- Every subspace inclusion mapping is continuous. -/
theorem IsMetricSubspace.continuous {X Y : Type*} [MetricSpace X] [MetricSpace Y] {i : Y → X}
    (hi : IsMetricSubspace i) : Continuous i := by
  rw [Metric.continuous_iff]
  intro a ε hε
  refine ⟨ε, hε, fun y hy ↦ ?_⟩
  rwa [← hi y a]

/-- The canonical subtype inclusion `Subtype.val : S → X` from any metric subspace is continuous. -/
theorem continuous_subtype_val_metric {X : Type*} [MetricSpace X] (S : Set X) :
    Continuous (Subtype.val : S → X) :=
  (isMetricSubspace_subtype S).continuous

/-- Two maps `f : A → B` and `g : B → A` define a metric equivalence (isometry) when they are
mutually inverse and preserve distances. -/
def IsMetricEquivPair {A B : Type*} [MetricSpace A] [MetricSpace B] (f : A → B) (g : B → A) :
    Prop :=
  g ∘ f = id ∧ f ∘ g = id ∧
    (∀ x y : A, dist (f x) (f y) = dist x y) ∧
    (∀ u v : B, dist (g u) (g v) = dist u v)

/-- Unfolding lemma for `IsMetricEquivPair`. -/
theorem isMetricEquivPair_def {A B : Type*} [MetricSpace A] [MetricSpace B]
    (f : A → B) (g : B → A) :
    IsMetricEquivPair f g ↔
      g ∘ f = id ∧ f ∘ g = id ∧
        (∀ x y : A, dist (f x) (f y) = dist x y) ∧
        (∀ u v : B, dist (g u) (g v) = dist u v) :=
  Iff.rfl

/-- Diagrammatic characterization of `IsMetricEquivPair` via the four commuting squares. -/
theorem isMetricEquivPair_iff_diagrams {A B : Type*} [MetricSpace A] [MetricSpace B]
    (f : A → B) (g : B → A) :
    IsMetricEquivPair f g ↔
      g ∘ f = id ∧ f ∘ g = id ∧
        (fun p : B × B ↦ dist p.1 p.2) ∘ Prod.map f f = (fun p : A × A ↦ dist p.1 p.2) ∧
        (fun p : A × A ↦ dist p.1 p.2) ∘ Prod.map g g = (fun p : B × B ↦ dist p.1 p.2) := by
  rw [isMetricEquivPair_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨hf, hg⟩
    refine ⟨?_, ?_⟩
    · ext ⟨x, y⟩; exact hf x y
    · ext ⟨u, v⟩; exact hg u v
  · rintro ⟨hf, hg⟩
    exact ⟨fun x y ↦ congrFun hf (x, y), fun u v ↦ congrFun hg (u, v)⟩

/-- Convert a metric equivalence pair `(f, g)` into a Mathlib `IsometryEquiv` `A ≃ᵢ B`. -/
def IsMetricEquivPair.toIsometryEquiv {A B : Type*} [MetricSpace A] [MetricSpace B]
    {f : A → B} {g : B → A} (h : IsMetricEquivPair f g) : A ≃ᵢ B where
  toFun := f
  invFun := g
  left_inv := congrFun h.1
  right_inv := congrFun h.2.1
  isometry_toFun := isometry_iff_dist_eq.mpr h.2.2.1

/-- Both maps in a metric equivalence pair are continuous. -/
theorem IsMetricEquivPair.continuous {A B : Type*} [MetricSpace A] [MetricSpace B]
    {f : A → B} {g : B → A} (h : IsMetricEquivPair f g) :
    Continuous f ∧ Continuous g :=
  ⟨h.toIsometryEquiv.continuous, h.toIsometryEquiv.symm.continuous⟩

/-- Two metric spaces `A` and `B` are metrically equivalent (isometric) if there exists an
isometry equivalence `A ≃ᵢ B`. -/
def AreMetricallyEquivalent (A B : Type*) [MetricSpace A] [MetricSpace B] : Prop :=
  Nonempty (A ≃ᵢ B)

/-- Unfolding lemma for `AreMetricallyEquivalent`. -/
theorem areMetricallyEquivalent_def (A B : Type*) [MetricSpace A] [MetricSpace B] :
    AreMetricallyEquivalent A B ↔ Nonempty (A ≃ᵢ B) :=
  Iff.rfl

/-- `AreMetricallyEquivalent A B` holds iff there exist mutually inverse distance-preserving maps
`f : A → B` and `g : B → A`. -/
theorem areMetricallyEquivalent_iff_pair (A B : Type*) [MetricSpace A] [MetricSpace B] :
    AreMetricallyEquivalent A B ↔ ∃ (f : A → B) (g : B → A), IsMetricEquivPair f g := by
  constructor
  · rintro ⟨e⟩
    refine ⟨e, e.symm, funext e.left_inv, funext e.right_inv, ?_, ?_⟩
    · exact fun x y ↦ e.dist_eq x y
    · exact fun u v ↦ e.symm.dist_eq u v
  · rintro ⟨f, g, h⟩
    exact ⟨h.toIsometryEquiv⟩

/-- Two metric spaces are metrically equivalent iff there exists a distance-preserving
bijection `f : A → B`. -/
theorem areMetricallyEquivalent_iff_bijective (A B : Type*) [MetricSpace A] [MetricSpace B] :
    AreMetricallyEquivalent A B ↔
      ∃ f : A → B, Function.Bijective f ∧ ∀ x y : A, dist (f x) (f y) = dist x y := by
  rw [areMetricallyEquivalent_iff_pair]
  constructor
  · rintro ⟨f, g, hgf, hfg, hdist, _⟩
    refine ⟨f, ⟨Function.LeftInverse.injective (congrFun hgf),
      Function.RightInverse.surjective (congrFun hfg)⟩, hdist⟩
  · rintro ⟨f, hbij, hdist⟩
    let e : A ≃ B := Equiv.ofBijective f hbij
    refine ⟨f, e.symm, funext e.left_inv, funext e.right_inv, hdist, fun u v ↦ ?_⟩
    calc
      dist (e.symm u) (e.symm v) = dist (f (e.symm u)) (f (e.symm v)) := (hdist _ _).symm
      _ = dist u v := by
        change dist (e (e.symm u)) (e (e.symm v)) = dist u v
        rw [e.apply_symm_apply, e.apply_symm_apply]

/-- The coordinate hyperplane `{x ∈ ℝⁿ⁺¹ | x_last = 0}` is isometric to `PiLp ⊤ (Fin n → ℝ)`. -/
def hyperplaneIsometryEquivPiLpTop (n : ℕ) :
    hyperplane n ≃ᵢ PiLp ⊤ (fun _ : Fin n ↦ ℝ) where
  toFun x := WithLp.toLp ⊤ (fun i : Fin n ↦ x.1 i.castSucc)
  invFun y := ⟨WithLp.toLp ⊤ (Fin.snoc (α := fun _ ↦ ℝ) (WithLp.ofLp y) 0), by
    change Fin.snoc (α := fun _ ↦ ℝ) (WithLp.ofLp y) (0 : ℝ) (Fin.last n) = 0
    exact Fin.snoc_last 0 _⟩
  left_inv x := by
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · change Fin.snoc (α := fun _ ↦ ℝ) (fun k : Fin n ↦ x.1 k.castSucc) (0 : ℝ)
        (Fin.last n) = x.1 (Fin.last n)
      rw [Fin.snoc_last, x.2]
    · change Fin.snoc (α := fun _ ↦ ℝ) (fun k : Fin n ↦ x.1 k.castSucc) (0 : ℝ) i.castSucc =
        x.1 i.castSucc
      rw [Fin.snoc_castSucc]
  right_inv y := by
    ext i
    change Fin.snoc (α := fun _ ↦ ℝ) (WithLp.ofLp y) (0 : ℝ) i.castSucc = y i
    exact Fin.snoc_castSucc 0 _ i
  isometry_toFun := by
    rw [isometry_iff_dist_eq]
    intro x₁ x₂
    rw [hyperplane_dist_eq, PiLp.dist_eq_iSup]
    simp_rw [Real.dist_eq]

/-- `hyperplane n` and `PiLp ⊤ (fun _ : Fin n ↦ ℝ)` are metrically equivalent. -/
theorem hyperplane_areMetricallyEquivalent_piLpTop (n : ℕ) :
    AreMetricallyEquivalent (hyperplane n) (PiLp ⊤ (fun _ : Fin n ↦ ℝ)) :=
  ⟨hyperplaneIsometryEquivPiLpTop n⟩

/-- Two maps `f : A → B` and `g : B → A` define a topological equivalence when they are mutually
inverse and both continuous. -/
def IsTopEquivPair {A B : Type*} [MetricSpace A] [MetricSpace B] (f : A → B) (g : B → A) :
    Prop :=
  g ∘ f = id ∧ f ∘ g = id ∧ Continuous f ∧ Continuous g

/-- Unfolding lemma for `IsTopEquivPair`. -/
theorem isTopEquivPair_def {A B : Type*} [MetricSpace A] [MetricSpace B]
    (f : A → B) (g : B → A) :
    IsTopEquivPair f g ↔ g ∘ f = id ∧ f ∘ g = id ∧ Continuous f ∧ Continuous g :=
  Iff.rfl

/-- Convert a topological equivalence pair `(f, g)` into a Mathlib `Homeomorph` `A ≃ₜ B`. -/
def IsTopEquivPair.toHomeomorph {A B : Type*} [MetricSpace A] [MetricSpace B]
    {f : A → B} {g : B → A} (h : IsTopEquivPair f g) : A ≃ₜ B where
  toFun := f
  invFun := g
  left_inv := congrFun h.1
  right_inv := congrFun h.2.1
  continuous_toFun := h.2.2.1
  continuous_invFun := h.2.2.2

/-- Two metric spaces `A` and `B` are topologically equivalent if there exists a homeomorphism
`A ≃ₜ B`. -/
def AreTopologicallyEquivalent (A B : Type*) [MetricSpace A] [MetricSpace B] : Prop :=
  Nonempty (A ≃ₜ B)

/-- Unfolding lemma for `AreTopologicallyEquivalent`. -/
theorem areTopologicallyEquivalent_def (A B : Type*) [MetricSpace A] [MetricSpace B] :
    AreTopologicallyEquivalent A B ↔ Nonempty (A ≃ₜ B) :=
  Iff.rfl

/-- `AreTopologicallyEquivalent A B` holds iff there exist mutually inverse continuous maps
`f : A → B` and `g : B → A`. -/
theorem areTopologicallyEquivalent_iff_pair (A B : Type*) [MetricSpace A] [MetricSpace B] :
    AreTopologicallyEquivalent A B ↔ ∃ (f : A → B) (g : B → A), IsTopEquivPair f g := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e, e.symm, funext e.left_inv, funext e.right_inv, e.continuous, e.symm.continuous⟩
  · rintro ⟨f, g, h⟩
    exact ⟨h.toHomeomorph⟩

/-- Metrically equivalent metric spaces are topologically equivalent. -/
theorem AreMetricallyEquivalent.to_top {A B : Type*} [MetricSpace A] [MetricSpace B]
    (h : AreMetricallyEquivalent A B) : AreTopologicallyEquivalent A B :=
  let ⟨e⟩ := h
  ⟨e.toHomeomorph⟩

/-- The unit circle and radius-`2` circle in `ℝ²` are homeomorphic via scaling by `2`. -/
noncomputable def circleOneHomeomorphCircleTwo :
    sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 2 where
  toFun x := ⟨(2 : ℝ) • x.1, by
    have hx : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by norm_num), hx, mul_one]⟩
  invFun y := ⟨((2⁻¹ : ℝ)) • y.1, by
    have hy : ‖y.1‖ = 2 := mem_sphere_zero_iff_norm.mp y.2
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by norm_num), hy]
    norm_num⟩
  left_inv x := by
    ext i
    simp [smul_smul]
  right_inv y := by
    ext i
    simp [smul_smul]
  continuous_toFun :=
    ((continuous_const_smul (2 : ℝ)).comp continuous_subtype_val).subtype_mk fun x ↦ by
      have hx : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
      rw [Function.comp_apply, mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (by norm_num), hx, mul_one]
  continuous_invFun :=
    ((continuous_const_smul (2⁻¹ : ℝ)).comp continuous_subtype_val).subtype_mk fun y ↦ by
      have hy : ‖y.1‖ = 2 := mem_sphere_zero_iff_norm.mp y.2
      rw [Function.comp_apply, mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (by norm_num), hy]
      norm_num

/-- The circle of radius `1` and the circle of radius `2` in `ℝ²` are topologically
equivalent. -/
theorem circleOne_areTopologicallyEquivalent_circleTwo :
    AreTopologicallyEquivalent
      (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 2)) 2) :=
  ⟨circleOneHomeomorphCircleTwo⟩

/-- There is no isometry equivalence between the unit circle and the radius-`2` circle in `ℝ²`. -/
theorem circleOne_isEmpty_isometryEquiv_circleTwo :
    IsEmpty
      (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ᵢ sphere (0 : EuclideanSpace ℝ (Fin 2)) 2) := by
  refine ⟨fun e ↦ ?_⟩
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2, 0]
  have hp₁ : p₁ ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖p₁‖ ^ 2 = 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [p₁]
    nlinarith [norm_nonneg p₁]
  have hp₂ : p₂ ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖p₂‖ ^ 2 = 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [p₂]
    nlinarith [norm_nonneg p₂]
  have hdist_p : dist (⟨p₁, hp₁⟩ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 2) ⟨p₂, hp₂⟩ = 4 := by
    change dist p₁ p₂ = 4
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp [p₁, p₂, Real.dist_eq]
    norm_num
  let q₁ := e.symm ⟨p₁, hp₁⟩
  let q₂ := e.symm ⟨p₂, hp₂⟩
  have hdist_q : dist q₁ q₂ = 4 := by
    rw [← hdist_p]
    exact e.symm.dist_eq ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩
  have htri : dist q₁ q₂ ≤ 2 := by
    change dist q₁.1 q₂.1 ≤ 2
    have hq₁ : dist q₁.1 0 = 1 := Metric.mem_sphere.mp q₁.2
    have hq₂ : dist 0 q₂.1 = 1 := by
      rw [dist_comm]
      exact Metric.mem_sphere.mp q₂.2
    calc
      dist q₁.1 q₂.1 ≤ dist q₁.1 0 + dist 0 q₂.1 := dist_triangle q₁.1 0 q₂.1
      _ = 2 := by rw [hq₁, hq₂]; norm_num
  linarith

/-- The radius-`1` and radius-`2` circles in `ℝ²` are not metrically equivalent. -/
theorem circleOne_not_areMetricallyEquivalent_circleTwo :
    ¬ AreMetricallyEquivalent
      (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 2)) 2) :=
  not_nonempty_iff.mpr circleOne_isEmpty_isometryEquiv_circleTwo

/-- If `d₂(x, y) ≤ K · d₁(x, y)` for some `K > 0`, then `id : (X, d₁) → (X, d₂)` is
continuous. -/
theorem continuous_id_of_dist_le {X : Type*} (m₁ m₂ : MetricSpace X) {K : ℝ} (hK : 0 < K)
    (h : ∀ x y : X, @dist X m₂.toDist x y ≤ K * @dist X m₁.toDist x y) :
    @Continuous X X m₁.toUniformSpace.toTopologicalSpace m₂.toUniformSpace.toTopologicalSpace
      id := by
  refine (@Metric.continuous_iff X X m₁.toPseudoMetricSpace m₂.toPseudoMetricSpace id).mpr ?_
  intro a ε hε
  refine ⟨ε / K, div_pos hε hK, fun x hx ↦ ?_⟩
  change @dist X m₂.toDist x a < ε
  calc
    @dist X m₂.toDist x a ≤ K * @dist X m₁.toDist x a := h x a
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hx hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

/-- If two metrics on `X` satisfy two-sided Lipschitz bounds `d₂ ≤ K d₁` and `d₁ ≤ K' d₂`
(`K, K' > 0`), then `id` defines a homeomorphism `(X, d₁) ≃ₜ (X, d₂)`. -/
def homeomorphIdOfDistEquiv {X : Type*} (m₁ m₂ : MetricSpace X) {K K' : ℝ}
    (hK : 0 < K) (hK' : 0 < K')
    (h₁₂ : ∀ x y : X, @dist X m₂.toDist x y ≤ K * @dist X m₁.toDist x y)
    (h₂₁ : ∀ x y : X, @dist X m₁.toDist x y ≤ K' * @dist X m₂.toDist x y) :
    @Homeomorph X X m₁.toUniformSpace.toTopologicalSpace m₂.toUniformSpace.toTopologicalSpace :=
  @Homeomorph.mk X X m₁.toUniformSpace.toTopologicalSpace m₂.toUniformSpace.toTopologicalSpace
    (Equiv.refl X)
    (continuous_id_of_dist_le m₁ m₂ hK h₁₂)
    (continuous_id_of_dist_le m₂ m₁ hK' h₂₁)

/-- Two-sided Lipschitz comparability between `m₁` and `m₂` on `X` yields topological
equivalence. -/
theorem topologicalEquiv_id_of_dist_equiv {X : Type*} (m₁ m₂ : MetricSpace X) {K K' : ℝ}
    (hK : 0 < K) (hK' : 0 < K')
    (h₁₂ : ∀ x y : X, @dist X m₂.toDist x y ≤ K * @dist X m₁.toDist x y)
    (h₂₁ : ∀ x y : X, @dist X m₁.toDist x y ≤ K' * @dist X m₂.toDist x y) :
    @AreTopologicallyEquivalent X X m₁ m₂ :=
  @Nonempty.intro
    (@Homeomorph X X m₁.toUniformSpace.toTopologicalSpace m₂.toUniformSpace.toTopologicalSpace)
    (homeomorphIdOfDistEquiv m₁ m₂ hK hK' h₁₂ h₂₁)

/-- Generalization of the two-sided Lipschitz criterion to a bijection `e : X ≃ Y` between metric
spaces. -/
def homeomorphOfDistEquiv {X Y : Type*} [MetricSpace X] [MetricSpace Y] (e : X ≃ Y)
    {K K' : ℝ} (hK : 0 < K) (hK' : 0 < K')
    (h₁₂ : ∀ x y : X, dist (e x) (e y) ≤ K * dist x y)
    (h₂₁ : ∀ x y : X, dist x y ≤ K' * dist (e x) (e y)) : X ≃ₜ Y where
  toEquiv := e
  continuous_toFun := by
    rw [Metric.continuous_iff]
    intro a ε hε
    refine ⟨ε / K, div_pos hε hK, fun x hx ↦ ?_⟩
    calc
      dist (e x) (e a) ≤ K * dist x a := h₁₂ x a
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hx hK
      _ = ε := mul_div_cancel₀ ε hK.ne'
  continuous_invFun := by
    rw [Metric.continuous_iff]
    intro b ε hε
    refine ⟨ε / K', div_pos hε hK', fun y hy ↦ ?_⟩
    calc
      dist (e.symm y) (e.symm b) ≤ K' * dist (e (e.symm y)) (e (e.symm b)) :=
        h₂₁ (e.symm y) (e.symm b)
      _ = K' * dist y b := by simp
      _ < K' * (ε / K') := mul_lt_mul_of_pos_left hy hK'
      _ = ε := mul_div_cancel₀ ε hK'.ne'

/-- On `ℝⁿ`, the supremum distance is bounded above by the Euclidean distance. -/
theorem piLpTop_le_euclidean_dist {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    dist (WithLp.toLp ⊤ (WithLp.ofLp x)) (WithLp.toLp ⊤ (WithLp.ofLp y)) ≤ dist x y := by
  rw [PiLp.dist_eq_iSup]
  exact Real.iSup_le (fun i ↦ PiLp.dist_apply_le x y i) dist_nonneg

/-- On `ℝⁿ`, the Euclidean distance is bounded above by `√n` times the supremum distance. -/
theorem euclidean_le_sqrt_mul_piLpTop_dist {n : ℕ} (x y : PiLp ⊤ (fun _ : Fin n ↦ ℝ)) :
    dist (WithLp.toLp 2 (WithLp.ofLp x)) (WithLp.toLp 2 (WithLp.ofLp y)) ≤
      √(n : ℝ) * dist x y := by
  have hsq :
      dist (WithLp.toLp 2 (WithLp.ofLp x)) (WithLp.toLp 2 (WithLp.ofLp y)) ^ 2 ≤
        (√(n : ℝ) * dist x y) ^ 2 := by
    rw [PiLp.dist_sq_eq_of_L2]
    have hterm : ∀ i : Fin n,
        dist ((WithLp.toLp 2 (WithLp.ofLp x)) i) ((WithLp.toLp 2 (WithLp.ofLp y)) i) ^ 2 ≤
          dist x y ^ 2 := fun i ↦
      pow_le_pow_left₀ dist_nonneg (PiLp.dist_apply_le x y i) 2
    calc
      ∑ i : Fin n,
          dist ((WithLp.toLp 2 (WithLp.ofLp x)) i) ((WithLp.toLp 2 (WithLp.ofLp y)) i) ^ 2
        ≤ ∑ _i : Fin n, dist x y ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (n : ℝ) * dist x y ^ 2 := by simp
      _ = (√(n : ℝ) * dist x y) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)

/-- Homeomorphism between `PiLp ⊤ (fun _ : Fin n ↦ ℝ)` (maximum metric) and
`EuclideanSpace ℝ (Fin n)` (Euclidean metric). -/
noncomputable def piLpTopHomeomorphEuclidean (n : ℕ) :
    PiLp ⊤ (fun _ : Fin n ↦ ℝ) ≃ₜ EuclideanSpace ℝ (Fin n) :=
  let K : ℝ := max (√(n : ℝ)) 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  homeomorphOfDistEquiv (WithLp.equiv ⊤ _ |>.trans (WithLp.equiv 2 _).symm) hK zero_lt_one
    (fun x y ↦ by
      have h := euclidean_le_sqrt_mul_piLpTop_dist x y
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg))
    (fun x y ↦ by
      simpa [one_mul] using
        piLpTop_le_euclidean_dist (WithLp.toLp 2 (WithLp.ofLp x)) (WithLp.toLp 2 (WithLp.ofLp y)))

/-- On `ℝⁿ`, the maximum-metric space and the Euclidean-metric space are topologically
equivalent. -/
theorem piLpTop_areTopologicallyEquivalent_euclidean (n : ℕ) :
    AreTopologicallyEquivalent (PiLp ⊤ (fun _ : Fin n ↦ ℝ)) (EuclideanSpace ℝ (Fin n)) :=
  ⟨piLpTopHomeomorphEuclidean n⟩

/-- Induced-metric formulation on the same carrier `Fin n → ℝ`: the maximum metric and the
Euclidean metric are topologically equivalent via `id`. -/
theorem euclidean_induced_topEquiv_piLpTop (n : ℕ) :
    @AreTopologicallyEquivalent (Fin n → ℝ) (Fin n → ℝ)
      (MetricSpace.induced (WithLp.toLp ⊤) (WithLp.equiv ⊤ _).symm.injective
        (inferInstance : MetricSpace (PiLp ⊤ (fun _ : Fin n ↦ ℝ))))
      (MetricSpace.induced (WithLp.toLp 2) (WithLp.equiv 2 _).symm.injective
        (inferInstance : MetricSpace (EuclideanSpace ℝ (Fin n)))) := by
  let m₁ := MetricSpace.induced (WithLp.toLp ⊤) (WithLp.equiv ⊤ _).symm.injective
    (inferInstance : MetricSpace (PiLp ⊤ (fun _ : Fin n ↦ ℝ)))
  let m₂ := MetricSpace.induced (WithLp.toLp 2) (WithLp.equiv 2 _).symm.injective
    (inferInstance : MetricSpace (EuclideanSpace ℝ (Fin n)))
  let K : ℝ := max (√(n : ℝ)) 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine topologicalEquiv_id_of_dist_equiv m₁ m₂ hK zero_lt_one ?_ ?_
  · intro x y
    have h := euclidean_le_sqrt_mul_piLpTop_dist (WithLp.toLp ⊤ x) (WithLp.toLp ⊤ y)
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  · intro x y
    change @dist (Fin n → ℝ) m₁.toDist x y ≤ 1 * @dist (Fin n → ℝ) m₂.toDist x y
    rw [one_mul]
    exact piLpTop_le_euclidean_dist (WithLp.toLp 2 x) (WithLp.toLp 2 y)

/-- Four-way characterization of topological equivalence for inverse maps `f : X → Y` and
`g : Y → X` between metric spaces. -/
theorem topEquiv_tfae {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} {g : Y → X} (hgf : Function.LeftInverse g f) (hfg : Function.RightInverse g f) :
    List.TFAE
      [ Continuous f ∧ Continuous g,
        ∀ O : Set X, IsOpen O ↔ IsOpen (f '' O),
        ∀ F : Set X, IsClosed F ↔ IsClosed (f '' F),
        ∀ (a : X) (N : Set X), N ∈ 𝓝 a ↔ f '' N ∈ 𝓝 (f a) ] := by
  have hbij : Function.Bijective f := ⟨hgf.injective, hfg.surjective⟩
  have himg_eq : ∀ s : Set X, f '' s = g ⁻¹' s :=
    fun s ↦ congrFun (Set.image_eq_preimage_of_inverse hgf hfg) s
  have hpre_img : ∀ s : Set X, f ⁻¹' (f '' s) = s :=
    fun s ↦ Set.preimage_image_eq s hgf.injective
  have himg_pre : ∀ u : Set Y, f '' (f ⁻¹' u) = u :=
    fun u ↦ Set.image_preimage_eq u hfg.surjective
  have h12 : (Continuous f ∧ Continuous g) → ∀ O : Set X, IsOpen O ↔ IsOpen (f '' O) := by
    rintro ⟨hf, hg⟩ O
    constructor
    · intro hO
      rw [himg_eq O]
      exact hO.preimage hg
    · intro hFO
      rw [← hpre_img O]
      exact hFO.preimage hf
  have h24 : (∀ O : Set X, IsOpen O ↔ IsOpen (f '' O)) →
      ∀ (a : X) (N : Set X), N ∈ 𝓝 a ↔ f '' N ∈ 𝓝 (f a) := by
    intro hO a N
    constructor
    · intro hN
      obtain ⟨O, hON, hOopen, haO⟩ := _root_.mem_nhds_iff.mp hN
      refine _root_.mem_nhds_iff.mpr ⟨f '' O, Set.image_mono hON, (hO O).mp hOopen, ⟨a, haO, rfl⟩⟩
    · intro hfN
      obtain ⟨U, hUfN, hUopen, hfaU⟩ := _root_.mem_nhds_iff.mp hfN
      have hpreOpen : IsOpen (f ⁻¹' U) := (hO (f ⁻¹' U)).mpr (by rwa [himg_pre U])
      have hpreSub : f ⁻¹' U ⊆ N := by
        rw [← hpre_img N]
        exact Set.preimage_mono hUfN
      exact _root_.mem_nhds_iff.mpr ⟨f ⁻¹' U, hpreSub, hpreOpen, hfaU⟩
  have h41 : (∀ (a : X) (N : Set X), N ∈ 𝓝 a ↔ f '' N ∈ 𝓝 (f a)) →
      Continuous f ∧ Continuous g := by
    intro hN
    constructor
    · rw [continuous_iff_continuousAt]
      intro a U hU
      change U ∈ 𝓝 (f a) at hU
      change f ⁻¹' U ∈ 𝓝 a
      rw [hN a (f ⁻¹' U), himg_pre U]
      exact hU
    · rw [continuous_iff_continuousAt]
      intro b V hV
      change V ∈ 𝓝 (g b) at hV
      change g ⁻¹' V ∈ 𝓝 b
      rw [← himg_eq V, ← hfg b]
      exact (hN (g b) V).mp hV
  have h23 : (∀ O : Set X, IsOpen O ↔ IsOpen (f '' O)) ↔
      (∀ F : Set X, IsClosed F ↔ IsClosed (f '' F)) := by
    constructor
    · intro hO F
      rw [isClosed_iff_compl_isOpen, isClosed_iff_compl_isOpen, ← Set.image_compl_eq hbij]
      exact hO Fᶜ
    · intro hF O
      have hc := hF Oᶜ
      rw [isClosed_iff_compl_isOpen, isClosed_iff_compl_isOpen, compl_compl,
        Set.image_compl_eq hbij, compl_compl] at hc
      exact hc
  tfae_have 1 → 2 := h12
  tfae_have 2 → 4 := h24
  tfae_have 4 → 1 := h41
  tfae_have 2 ↔ 3 := h23
  tfae_finish

/-- Metric equivalence is reflexive. -/
theorem areMetricallyEquivalent_refl (A : Type*) [MetricSpace A] :
    AreMetricallyEquivalent A A :=
  ⟨IsometryEquiv.refl A⟩

/-- Metric equivalence is symmetric. -/
theorem areMetricallyEquivalent_symm {A B : Type*} [MetricSpace A] [MetricSpace B]
    (h : AreMetricallyEquivalent A B) : AreMetricallyEquivalent B A :=
  let ⟨e⟩ := h
  ⟨e.symm⟩

/-- Metric equivalence is transitive. -/
theorem areMetricallyEquivalent_trans {A B C : Type*} [MetricSpace A] [MetricSpace B]
    [MetricSpace C] (h₁ : AreMetricallyEquivalent A B) (h₂ : AreMetricallyEquivalent B C) :
    AreMetricallyEquivalent A C :=
  let ⟨e₁⟩ := h₁
  let ⟨e₂⟩ := h₂
  ⟨e₁.trans e₂⟩

/-- Topological equivalence is reflexive. -/
theorem areTopologicallyEquivalent_refl (A : Type*) [MetricSpace A] :
    AreTopologicallyEquivalent A A :=
  ⟨Homeomorph.refl A⟩

/-- Topological equivalence is symmetric. -/
theorem areTopologicallyEquivalent_symm {A B : Type*} [MetricSpace A] [MetricSpace B]
    (h : AreTopologicallyEquivalent A B) : AreTopologicallyEquivalent B A :=
  let ⟨e⟩ := h
  ⟨e.symm⟩

/-- Topological equivalence is transitive. -/
theorem areTopologicallyEquivalent_trans {A B C : Type*} [MetricSpace A] [MetricSpace B]
    [MetricSpace C] (h₁ : AreTopologicallyEquivalent A B)
    (h₂ : AreTopologicallyEquivalent B C) :
    AreTopologicallyEquivalent A C :=
  let ⟨e₁⟩ := h₁
  let ⟨e₂⟩ := h₂
  ⟨e₁.trans e₂⟩

/-- Metric equivalence defines an `Equivalence` on bundled metric spaces in any universe. -/
theorem equivalence_areMetricallyEquivalent.{u} :
    Equivalence (fun A B : Σ X : Type u, MetricSpace X ↦
      @AreMetricallyEquivalent A.1 B.1 A.2 B.2) where
  refl A := @areMetricallyEquivalent_refl A.1 A.2
  symm := fun {A B} h ↦ @areMetricallyEquivalent_symm A.1 B.1 A.2 B.2 h
  trans := fun {A B C} h₁ h₂ ↦ @areMetricallyEquivalent_trans A.1 B.1 C.1 A.2 B.2 C.2 h₁ h₂

/-- Topological equivalence defines an `Equivalence` on bundled metric spaces in any universe. -/
theorem equivalence_areTopologicallyEquivalent.{u} :
    Equivalence (fun A B : Σ X : Type u, MetricSpace X ↦
      @AreTopologicallyEquivalent A.1 B.1 A.2 B.2) where
  refl A := @areTopologicallyEquivalent_refl A.1 A.2
  symm := fun {A B} h ↦ @areTopologicallyEquivalent_symm A.1 B.1 A.2 B.2 h
  trans := fun {A B C} h₁ h₂ ↦ @areTopologicallyEquivalent_trans A.1 B.1 C.1 A.2 B.2 C.2 h₁ h₂

end Section9

end Papers.arxiv_2510_24997
