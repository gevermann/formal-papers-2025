module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chandrashekar Muniyappa, Kendall Willets,
   Sriraman Krishnamoorthy, "Real-Time Device Reach Forecasting Using HLL and MinHash Data
   Sketches", arXiv:2502.14785, https://arxiv.org/abs/2502.14785, DOI:
   https://doi.org/10.1109/ISCMI51676.2020.9311573. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.LocalitySensitiveHash.MinHash
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Targeting Query Algebra, Jaccard Similarity, and Device Reach Identities

Formalizes the set-theoretic targeting model, hypercube base-cuboid aggregation, multilevel
placement/creative reach queries, Jaccard-based intersection cardinality identities (Section I,
Section III.A–B, Equation (2)), and multi-set Jaccard similarity from
"Real-Time Device Reach Forecasting Using HLL and MinHash Data Sketches" (`arXiv:2502.14785`).

## Main definitions

* `Papers.arxiv_2502_14785.CriterionKind` and `evalCriterion`: include and exclude targeting
  criteria relative to a device universe `U`.
* `Papers.arxiv_2502_14785.cuboidUnion` and `cuboidExclude`: hypercube `GROUP BY` base-cuboid
  union and universe-complement aggregation.
* `Papers.arxiv_2502_14785.CampaignQuery`, `placementReach`, `creativesReach`, and
  `campaignReach`: multilevel placement-and-creative targeting query semantics.
* `Papers.arxiv_2502_14785.multiJaccard`: multi-set Jaccard similarity `|⋂ Sᵢ| / |⋃ Sᵢ|`.

## Main results

* `Papers.arxiv_2502_14785.cuboidExclude_eq_inf'`: De Morgan duality for exclude sets of
  base-cuboid unions.
* `Papers.arxiv_2502_14785.campaignReach_eq_union_inter`: distributivity of placement targeting
  over creative union.
* `Papers.arxiv_2502_14785.card_inter_eq_jaccard_mul_card_union` and
  `card_inter_eq_jaccard_mul_incl_excl`: exact repaired Device Reach identity (Equation (2)).
* `Papers.arxiv_2502_14785.printed_eq2_holds_iff` and `printed_eq2_counterexample`: exact
  characterization and concrete counterexample for the literal printed denominator typo in
  Equation (2) (`paper.md:176-177`).
* `Papers.arxiv_2502_14785.card_inf'_eq_multiJaccard_mul_card_biUnion`: exact multi-set Device
  Reach identity generalizing Equation (2) to arbitrary `m`-way intersections.
-/

public section

namespace Papers.arxiv_2502_14785

section CriteriaAndCuboids

variable {α κ : Type*} [DecidableEq α]

/-- Whether a targeting criterion includes devices matching a subset or excludes them by taking
the complement in the device universe (Section I and Section III.A, `paper.md:30,98`). -/
inductive CriterionKind
  /-- Include devices belonging to the targeting subset. -/
  | includeTarget
  /-- Exclude devices belonging to the targeting subset (complement in the device universe). -/
  | excludeTarget
  deriving DecidableEq, Repr

/-- Evaluate an include or exclude targeting criterion for subset `S` within device universe `U`.
Intersecting with `U` in the include branch guarantees every evaluated criterion lies inside `U`.
(Section III.A, `paper.md:98,115`). -/
def evalCriterion (U : Finset α) : CriterionKind → Finset α → Finset α
  | .includeTarget, S => U ∩ S
  | .excludeTarget, S => U \ S

/-- Include evaluation equals `S` whenever `S ⊆ U`. -/
theorem evalCriterion_include_of_subset {U S : Finset α} (hS : S ⊆ U) :
    evalCriterion U .includeTarget S = S := by
  exact Finset.inter_eq_right.2 hS

/-- Exclude evaluation equals `U \ S`. -/
@[simp]
theorem evalCriterion_exclude (U S : Finset α) :
    evalCriterion U .excludeTarget S = U \ S := by
  rfl

/-- Every evaluated targeting criterion is a subset of the device universe `U`. -/
theorem evalCriterion_subset (U : Finset α) (kind : CriterionKind) (S : Finset α) :
    evalCriterion U kind S ⊆ U := by
  cases kind with
  | includeTarget => exact Finset.inter_subset_left
  | excludeTarget => exact Finset.sdiff_subset

/-- The include and exclude populations of any subset `S` are disjoint. -/
theorem disjoint_evalCriterion (U S : Finset α) :
    Disjoint (evalCriterion U .includeTarget S) (evalCriterion U .excludeTarget S) := by
  rw [evalCriterion, evalCriterion, Finset.disjoint_left]
  intro a hinc hexcl
  exact (Finset.mem_sdiff.1 hexcl).2 (Finset.mem_inter.1 hinc).2

/-- The include and exclude populations of any subset `S` partition the device universe `U`. -/
theorem evalCriterion_union_exclude (U S : Finset α) :
    evalCriterion U .includeTarget S ∪ evalCriterion U .excludeTarget S = U := by
  ext a
  simp only [evalCriterion, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  by_cases ha : a ∈ S <;> simp [ha]

/-- The include and exclude cardinalities sum to the device universe cardinality `|U|`. -/
theorem card_evalCriterion_include_add_exclude (U S : Finset α) :
    (evalCriterion U .includeTarget S).card + (evalCriterion U .excludeTarget S).card = U.card := by
  rw [← Finset.card_union_of_disjoint (disjoint_evalCriterion U S),
    evalCriterion_union_exclude]

/-- Double complement within the device universe restores `S` when `S ⊆ U`. -/
theorem evalCriterion_exclude_exclude {U S : Finset α} (hS : S ⊆ U) :
    evalCriterion U .excludeTarget (evalCriterion U .excludeTarget S) = S := by
  ext a
  simp only [evalCriterion, Finset.mem_sdiff]
  constructor
  · rintro ⟨haU, hnot⟩
    by_contra haS
    exact hnot ⟨haU, haS⟩
  · intro haS
    exact ⟨hS haS, fun h => h.2 haS⟩

/-- De Morgan law for excluding a union of targeting subsets. -/
theorem evalCriterion_exclude_union (U A B : Finset α) :
    evalCriterion U .excludeTarget (A ∪ B) =
      evalCriterion U .excludeTarget A ∩ evalCriterion U .excludeTarget B := by
  ext a
  simp only [evalCriterion, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, not_or]
  tauto

/-- De Morgan law for excluding an intersection of targeting subsets. -/
theorem evalCriterion_exclude_inter (U A B : Finset α) :
    evalCriterion U .excludeTarget (A ∩ B) =
      evalCriterion U .excludeTarget A ∪ evalCriterion U .excludeTarget B := by
  ext a
  simp only [evalCriterion, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union, not_and_or]
  tauto

/-- Include-set formed by aggregating a selected set `Q` of hypercube base cuboids
(Section III.A, Tables II–III, `paper.md:98-115`). -/
def cuboidUnion (cuboid : κ → Finset α) (Q : Finset κ) : Finset α :=
  Q.biUnion cuboid

/-- Exclude-set formed as the complement of aggregated base cuboids in device universe `U`
(Section III.A, `paper.md:98,115`). -/
def cuboidExclude (U : Finset α) (cuboid : κ → Finset α) (Q : Finset κ) : Finset α :=
  U \ cuboidUnion cuboid Q

/-- De Morgan duality: excluding a nonempty union of base cuboids equals intersecting the
individual cuboid exclude-sets. -/
theorem cuboidExclude_eq_inf' (U : Finset α) (cuboid : κ → Finset α)
    {Q : Finset κ} (hQ : Q.Nonempty) :
    cuboidExclude U cuboid Q = Q.inf' hQ (fun k => U \ cuboid k) := by
  ext a
  simp only [cuboidExclude, cuboidUnion, Finset.mem_sdiff, Finset.mem_biUnion,
    Finset.mem_inf', not_exists, not_and]
  constructor
  · rintro ⟨haU, hnot⟩ k hk
    exact ⟨haU, hnot k hk⟩
  · intro h
    obtain ⟨k₀, hk₀⟩ := hQ
    exact ⟨(h k₀ hk₀).1, fun k hk => (h k hk).2⟩

/-- When base cuboids are pairwise disjoint (as produced by SQL `GROUP BY`), the cardinality of
their union is the sum of the cuboid cardinalities. -/
theorem card_cuboidUnion_of_pairwiseDisjoint {cuboid : κ → Finset α} {Q : Finset κ}
    (hdisj : (Q : Set κ).PairwiseDisjoint cuboid) :
    (cuboidUnion cuboid Q).card = ∑ k ∈ Q, (cuboid k).card := by
  exact Finset.card_biUnion hdisj

/-- Cardinality of the exclude-set of pairwise disjoint base cuboids contained in `U`. -/
theorem card_cuboidExclude_of_pairwiseDisjoint {U : Finset α} {cuboid : κ → Finset α}
    {Q : Finset κ} (hsub : ∀ k ∈ Q, cuboid k ⊆ U)
    (hdisj : (Q : Set κ).PairwiseDisjoint cuboid) :
    (cuboidExclude U cuboid Q).card = U.card - ∑ k ∈ Q, (cuboid k).card := by
  rw [cuboidExclude, Finset.card_sdiff_of_subset, card_cuboidUnion_of_pairwiseDisjoint hdisj]
  exact Finset.biUnion_subset.2 hsub

end CriteriaAndCuboids

section CampaignQueries

variable {α : Type*} [DecidableEq α]

/-- Intersection of a list of targeting sets within device universe `U`. An empty list of
targeting restrictions selects the entire universe `U`. -/
def interInUniverse (U : Finset α) (Ts : List (Finset α)) : Finset α :=
  Ts.foldr (· ∩ ·) U

/-- Intersecting no targeting sets yields the full device universe `U`. -/
@[simp]
theorem interInUniverse_nil (U : Finset α) : interInUniverse U [] = U := by
  rfl

/-- Prepending a targeting set `T` intersects `T` with the remaining targeting intersection. -/
@[simp]
theorem interInUniverse_cons (U T : Finset α) (Ts : List (Finset α)) :
    interInUniverse U (T :: Ts) = T ∩ interInUniverse U Ts := by
  rfl

/-- The intersection of targeting sets inside `U` is always a subset of `U`. -/
theorem interInUniverse_subset (U : Finset α) (Ts : List (Finset α)) :
    interInUniverse U Ts ⊆ U := by
  induction Ts with
  | nil => exact Finset.Subset.rfl
  | cons T Ts ih => exact Finset.inter_subset_right.trans ih

/-- Membership characterization for `interInUniverse`. -/
theorem mem_interInUniverse_iff {U : Finset α} {Ts : List (Finset α)} {a : α} :
    a ∈ interInUniverse U Ts ↔ a ∈ U ∧ ∀ T ∈ Ts, a ∈ T := by
  induction Ts with
  | nil => simp [interInUniverse]
  | cons T Ts ih =>
    simp only [interInUniverse_cons, Finset.mem_inter, ih, List.mem_cons, forall_eq_or_imp]
    tauto

/-- A multilevel ad-campaign targeting query specifying a device universe, placement-level
targeting subsets, and per-creative targeting lists (Section III.B, `paper.md:135-142`). -/
@[ext]
structure CampaignQuery (α : Type*) where
  /-- The universe of candidate devices (e.g., all active TVs in a country). -/
  deviceUniverse : Finset α
  /-- Placement-level targeting subsets `T₁, …, Tₙ` to be intersected. -/
  placementTargets : List (Finset α)
  /-- Per-creative targeting lists `CT_{r,1}, …, CT_{r,kᵣ}`; each creative intersects its own
  list, and multiple creatives are combined by union. -/
  creativeTargets : List (List (Finset α))

/-- Device population satisfying all placement-level targeting criteria
`P1(T1 ∩ T2 ∩ ... ∩ TN)` (`paper.md:138`). -/
def placementReach (q : CampaignQuery α) : Finset α :=
  interInUniverse q.deviceUniverse q.placementTargets

/-- Aggregated device population satisfying at least one creative's targeting criteria
`C1(CT1 ∩ ... ∩ CTN) ∪ ... ∪ CN(CT1 ∩ ... ∩ CTN)` (`paper.md:139-141`). -/
def creativesReach (q : CampaignQuery α) : Finset α :=
  q.creativeTargets.foldr (fun ct acc => interInUniverse q.deviceUniverse ct ∪ acc) ∅

/-- Overall target device population for a campaign with creatives: the intersection of
placement-level targeting with the union of creative-level targetings (`paper.md:138-141`). -/
def campaignReach (q : CampaignQuery α) : Finset α :=
  placementReach q ∩ creativesReach q

/-- Membership characterization for `creativesReach`. -/
theorem mem_creativesReach_iff {q : CampaignQuery α} {a : α} :
    a ∈ creativesReach q ↔ ∃ ct ∈ q.creativeTargets, a ∈ interInUniverse q.deviceUniverse ct := by
  cases q with
  | mk U pT cT =>
    dsimp only [creativesReach]
    induction cT with
    | nil => simp
    | cons ct cts ih =>
      simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons, exists_eq_or_imp]

/-- Membership characterization for `campaignReach`. -/
theorem mem_campaignReach_iff {q : CampaignQuery α} {a : α} :
    a ∈ campaignReach q ↔
      a ∈ q.deviceUniverse ∧
        (∀ T ∈ q.placementTargets, a ∈ T) ∧
        ∃ ct ∈ q.creativeTargets, ∀ T ∈ ct, a ∈ T := by
  simp only [campaignReach, placementReach, Finset.mem_inter, mem_interInUniverse_iff,
    mem_creativesReach_iff]
  constructor
  · rintro ⟨⟨haU, hp⟩, ⟨ct, hct, _, hctAll⟩⟩
    exact ⟨haU, hp, ct, hct, hctAll⟩
  · rintro ⟨haU, hp, ct, hct, hctAll⟩
    exact ⟨⟨haU, hp⟩, ⟨ct, hct, haU, hctAll⟩⟩

/-- Every reached device belongs to the placement-level target population. -/
theorem campaignReach_subset_placementReach (q : CampaignQuery α) :
    campaignReach q ⊆ placementReach q := by
  exact Finset.inter_subset_left

/-- Every reached device belongs to the device universe. -/
theorem campaignReach_subset_universe (q : CampaignQuery α) :
    campaignReach q ⊆ q.deviceUniverse := by
  exact (campaignReach_subset_placementReach q).trans (interInUniverse_subset _ _)

/-- Membership characterization for `placementReach`. -/
theorem mem_placementReach_iff {q : CampaignQuery α} {a : α} :
    a ∈ placementReach q ↔ a ∈ q.deviceUniverse ∧ ∀ T ∈ q.placementTargets, a ∈ T := by
  exact mem_interInUniverse_iff

/-- Distributivity of placement-level intersection over the union of creative-level targetings:
`P ∩ (⋃ᵣ Qᵣ) = ⋃ᵣ (P ∩ Qᵣ)`. -/
theorem campaignReach_eq_union_inter (q : CampaignQuery α) :
    campaignReach q =
      q.creativeTargets.foldr
        (fun ct acc => (placementReach q ∩ interInUniverse q.deviceUniverse ct) ∪ acc) ∅ := by
  cases q with
  | mk U pT cT =>
    dsimp only [campaignReach, creativesReach, placementReach]
    induction cT with
    | nil => simp
    | cons ct cts ih =>
      simp only [List.foldr_cons, Finset.inter_union_distrib_left, ih]

/-- Adding a placement-level targeting constraint can only narrow the campaign reach. -/
theorem campaignReach_cons_placement_subset (q : CampaignQuery α) (T : Finset α) :
    campaignReach ⟨q.deviceUniverse, T :: q.placementTargets, q.creativeTargets⟩ ⊆
      campaignReach q := by
  intro a ha
  rw [mem_campaignReach_iff] at ha ⊢
  exact ⟨ha.1, fun S hS => ha.2.1 S (List.mem_cons_of_mem T hS), ha.2.2⟩

/-- Adding a new creative can only expand the campaign reach. -/
theorem campaignReach_subset_cons_creative (q : CampaignQuery α) (ct : List (Finset α)) :
    campaignReach q ⊆
      campaignReach ⟨q.deviceUniverse, q.placementTargets, ct :: q.creativeTargets⟩ := by
  intro a ha
  rw [mem_campaignReach_iff] at ha ⊢
  obtain ⟨c, hc, hca⟩ := ha.2.2
  exact ⟨ha.1, ha.2.1, c, List.mem_cons_of_mem ct hc, hca⟩

end CampaignQueries

section JaccardAndEquation2

variable {α : Type*} [DecidableEq α]

/-- Direct reference to upstream `Cslib.Probability.jaccard` (`|A ∩ B| / |A ∪ B|`, with
`J(∅, ∅) = 1`). -/
public abbrev jaccard (A B : Finset α) : ℚ :=
  Cslib.Probability.jaccard A B

/-- Upstream recall of `Cslib.Probability.jaccard_eq_div`. -/
theorem jaccard_eq_div {A B : Finset α} (h : (A ∪ B).Nonempty) :
    Cslib.Probability.jaccard A B = ((A ∩ B).card : ℚ) / (A ∪ B).card :=
  Cslib.Probability.jaccard_eq_div h

/-- Upstream recall of `Cslib.Probability.jaccard_comm`. -/
theorem jaccard_comm (A B : Finset α) :
    Cslib.Probability.jaccard A B = Cslib.Probability.jaccard B A :=
  Cslib.Probability.jaccard_comm A B

/-- Upstream recall of `Cslib.Probability.jaccard_nonneg`. -/
theorem jaccard_nonneg (A B : Finset α) : 0 ≤ Cslib.Probability.jaccard A B :=
  Cslib.Probability.jaccard_nonneg A B

/-- Upstream recall of `Cslib.Probability.jaccard_le_one`. -/
theorem jaccard_le_one (A B : Finset α) : Cslib.Probability.jaccard A B ≤ 1 :=
  Cslib.Probability.jaccard_le_one A B

/-- Upstream recall of `Cslib.Probability.jaccard_eq_one_iff`. -/
theorem jaccard_eq_one_iff {A B : Finset α} :
    Cslib.Probability.jaccard A B = 1 ↔ A = B :=
  Cslib.Probability.jaccard_eq_one_iff

/-- Upstream recall of `Cslib.Probability.jaccard_triangle`. -/
theorem jaccard_triangle (A B C : Finset α) :
    1 - Cslib.Probability.jaccard A C ≤
      (1 - Cslib.Probability.jaccard A B) + (1 - Cslib.Probability.jaccard B C) :=
  Cslib.Probability.jaccard_triangle A B C

/-- Inclusion-exclusion identity for union cardinality over `ℚ`:
`|A ∪ B| = |A| + |B| - |A ∩ B|`. -/
theorem card_union_eq_add_sub_inter (A B : Finset α) :
    ((A ∪ B).card : ℚ) = (A.card : ℚ) + B.card - (A ∩ B).card := by
  have h : ((A ∪ B).card : ℚ) + (A ∩ B).card = (A.card : ℚ) + B.card := by
    exact_mod_cast Finset.card_union_add_card_inter A B
  linarith

/-- Repaired Equation (2) (Section III.B, `paper.md:176`): for nonempty `A ∪ B`,
`J(A, B) = |A ∩ B| / (|A| + |B| - |A ∩ B|)`. -/
theorem jaccard_eq_div_incl_excl {A B : Finset α} (h : (A ∪ B).Nonempty) :
    Cslib.Probability.jaccard A B =
      ((A ∩ B).card : ℚ) / ((A.card : ℚ) + B.card - (A ∩ B).card) := by
  rw [Cslib.Probability.jaccard_eq_div h, card_union_eq_add_sub_inter]

/-- Exact two-set Device Reach identity (Section III.B, `paper.md:171,177`):
`|A ∩ B| = J(A, B) * |A ∪ B|` unconditionally for all finite sets `A, B`. -/
theorem card_inter_eq_jaccard_mul_card_union (A B : Finset α) :
    ((A ∩ B).card : ℚ) = Cslib.Probability.jaccard A B * (A ∪ B).card := by
  by_cases hU : (A ∪ B).Nonempty
  · have hpos : ((A ∪ B).card : ℚ) ≠ 0 := by
      exact_mod_cast Finset.card_ne_zero.2 hU
    rw [Cslib.Probability.jaccard_eq_div hU, div_mul_cancel₀ _ hpos]
  · rw [Finset.not_nonempty_iff_eq_empty] at hU
    obtain ⟨rfl, rfl⟩ := Finset.union_eq_empty.1 hU
    simp

/-- Repaired Equation (2) in inclusion-exclusion form (Section III.B, `paper.md:177`):
`|A ∩ B| = J(A, B) * (|A| + |B| - |A ∩ B|)`. -/
theorem card_inter_eq_jaccard_mul_incl_excl (A B : Finset α) :
    ((A ∩ B).card : ℚ) =
      Cslib.Probability.jaccard A B * ((A.card : ℚ) + B.card - (A ∩ B).card) := by
  rw [← card_union_eq_add_sub_inter, card_inter_eq_jaccard_mul_card_union]

/-- The denominator literally printed in Equation (2) (`paper.md:176-177`),
`|A| + |B| - |A ∪ B|`, evaluates by inclusion-exclusion to `|A ∩ B|` rather than `|A ∪ B|`. -/
theorem card_add_card_sub_card_union (A B : Finset α) :
    (A.card : ℚ) + B.card - (A ∪ B).card = (A ∩ B).card := by
  have h : ((A ∪ B).card : ℚ) + (A ∩ B).card = (A.card : ℚ) + B.card := by
    exact_mod_cast Finset.card_union_add_card_inter A B
  linarith

/-- Exact characterization of when the literal printed identity in Equation (2)
(`paper.md:177`), `|A ∩ B| = J(A, B) * (|A| + |B| - |A ∪ B|)`, holds: it holds if and only if
`A ∩ B = ∅` or `A = B`. -/
theorem printed_eq2_holds_iff (A B : Finset α) :
    ((A ∩ B).card : ℚ) =
        Cslib.Probability.jaccard A B * ((A.card : ℚ) + B.card - (A ∪ B).card) ↔
      A ∩ B = ∅ ∨ A = B := by
  rw [card_add_card_sub_card_union]
  constructor
  · intro h
    by_cases hI : A ∩ B = ∅
    · exact Or.inl hI
    · right
      have hne : ((A ∩ B).card : ℚ) ≠ 0 := by
        exact_mod_cast Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 hI)
      have hJ : Cslib.Probability.jaccard A B = 1 := by
        have h' : (1 - Cslib.Probability.jaccard A B) * ((A ∩ B).card : ℚ) = 0 := by
          linarith
        have hzero := (mul_eq_zero.1 h').resolve_right hne
        linarith
      exact Cslib.Probability.jaccard_eq_one_iff.1 hJ
  · rintro (hI | rfl)
    · simp [hI]
    · simp [Cslib.Probability.jaccard_self]

/-- Concrete counterexample to the literal printed form of Equation (2) (`paper.md:176-177`) on
`A = {0, 1}` and `B = {1, 2}`: `|A ∩ B| = 1`, `J(A, B) = 1 / 3`, and
`|A| + |B| - |A ∪ B| = 1`, so neither `J(A, B) = |A ∩ B| / (|A| + |B| - |A ∪ B|)` nor
`|A ∩ B| = J(A, B) * (|A| + |B| - |A ∪ B|)` holds. -/
theorem printed_eq2_counterexample :
    ∃ A B : Finset ℕ,
      (A ∩ B).Nonempty ∧
      Cslib.Probability.jaccard A B ≠
        ((A ∩ B).card : ℚ) / ((A.card : ℚ) + B.card - (A ∪ B).card) ∧
      ((A ∩ B).card : ℚ) ≠
        Cslib.Probability.jaccard A B * ((A.card : ℚ) + B.card - (A ∪ B).card) := by
  refine ⟨{0, 1}, {1, 2}, ⟨1, by decide⟩, ?_, ?_⟩
  · have hD : (({0, 1} : Finset ℕ) ∩ {1, 2}).card = 1 ∧
        (({0, 1} : Finset ℕ).card = 2) ∧
        (({1, 2} : Finset ℕ).card = 2) ∧
        (({0, 1} : Finset ℕ) ∪ {1, 2}).card = 3 := by decide
    have hJ : Cslib.Probability.jaccard ({0, 1} : Finset ℕ) {1, 2} = 1 / 3 := by
      rw [Cslib.Probability.jaccard_eq_div ⟨0, by decide⟩, hD.1, hD.2.2.2]
      norm_num
    rw [hJ, hD.1, hD.2.1, hD.2.2.1, hD.2.2.2]
    norm_num
  · intro heq
    have h := (printed_eq2_holds_iff ({0, 1} : Finset ℕ) {1, 2}).1 heq
    rcases h with hI | hAB
    · exact (by decide : ({0, 1} : Finset ℕ) ∩ {1, 2} ≠ ∅) hI
    · exact (by decide : ({0, 1} : Finset ℕ) ≠ {1, 2}) hAB

end JaccardAndEquation2

section MultiSetJaccard

variable {ι α : Type*} [DecidableEq α]

/-- Multi-set Jaccard similarity `|⋂_{i ∈ I} Sᵢ| / |⋃_{i ∈ I} Sᵢ|` of a nonempty finite family
of finite sets, with value `1` when the union is empty. Generalizes `Cslib.Probability.jaccard`
to `m`-way multilevel intersections (Section III.B, `paper.md:137-145`). -/
def multiJaccard (I : Finset ι) (hI : I.Nonempty) (S : ι → Finset α) : ℚ :=
  if I.biUnion S = ∅ then 1
  else ((I.inf' hI S).card : ℚ) / (I.biUnion S).card

/-- For a family with nonempty union, `multiJaccard` equals `|⋂ Sᵢ| / |⋃ Sᵢ|`. -/
theorem multiJaccard_eq_div {I : Finset ι} (hI : I.Nonempty) {S : ι → Finset α}
    (hU : (I.biUnion S).Nonempty) :
    multiJaccard I hI S = ((I.inf' hI S).card : ℚ) / (I.biUnion S).card := by
  exact ite_eq_right hU.ne_empty

/-- When every set in the family is empty, `multiJaccard` equals `1`. -/
theorem multiJaccard_of_biUnion_eq_empty {I : Finset ι} (hI : I.Nonempty) {S : ι → Finset α}
    (hU : I.biUnion S = ∅) :
    multiJaccard I hI S = 1 := by
  exact ite_eq_left hU

/-- The multi-set intersection is contained in the multi-set union. -/
theorem inf'_subset_biUnion {I : Finset ι} (hI : I.Nonempty) (S : ι → Finset α) :
    I.inf' hI S ⊆ I.biUnion S := by
  obtain ⟨i₀, hi₀⟩ := hI
  exact (Finset.inf'_le (f := S) hi₀).trans (Finset.subset_biUnion_of_mem S hi₀)

/-- `multiJaccard` is always nonnegative. -/
theorem multiJaccard_nonneg (I : Finset ι) (hI : I.Nonempty) (S : ι → Finset α) :
    0 ≤ multiJaccard I hI S := by
  rw [multiJaccard]
  split_ifs
  · exact zero_le_one
  · positivity

/-- `multiJaccard` is always at most `1`. -/
theorem multiJaccard_le_one (I : Finset ι) (hI : I.Nonempty) (S : ι → Finset α) :
    multiJaccard I hI S ≤ 1 := by
  rw [multiJaccard]
  split_ifs
  · exact le_rfl
  · exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_card (inf'_subset_biUnion hI S))
      (Nat.cast_nonneg _)

/-- `multiJaccard` equals `1` if and only if all sets indexed by `I` are identical. -/
theorem multiJaccard_eq_one_iff {I : Finset ι} (hI : I.Nonempty) {S : ι → Finset α} :
    multiJaccard I hI S = 1 ↔ ∀ i ∈ I, ∀ j ∈ I, S i = S j := by
  constructor
  · intro h i hi j hj
    rw [multiJaccard] at h
    split_ifs at h with hU
    · have hSi : S i = ∅ := Finset.subset_empty.1
        ((Finset.subset_biUnion_of_mem S hi).trans hU.subset)
      have hSj : S j = ∅ := Finset.subset_empty.1
        ((Finset.subset_biUnion_of_mem S hj).trans hU.subset)
      exact hSi.trans hSj.symm
    · have hpos : ((I.biUnion S).card : ℚ) ≠ 0 := by
        exact_mod_cast Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 hU)
      rw [div_eq_one_iff_eq hpos, Nat.cast_inj] at h
      have hEq : I.inf' hI S = I.biUnion S :=
        Finset.eq_of_subset_of_card_le (inf'_subset_biUnion hI S) h.ge
      have hSi : S i = I.biUnion S := Finset.Subset.antisymm
        (Finset.subset_biUnion_of_mem S hi) (hEq ▸ Finset.inf'_le (f := S) hi)
      have hSj : S j = I.biUnion S := Finset.Subset.antisymm
        (Finset.subset_biUnion_of_mem S hj) (hEq ▸ Finset.inf'_le (f := S) hj)
      exact hSi.trans hSj.symm
  · intro hall
    have ⟨i₀, hi₀⟩ := hI
    have hinf : I.inf' hI S = S i₀ := by
      ext a
      simp only [Finset.mem_inf']
      exact ⟨fun h => h i₀ hi₀, fun ha i hi => hall i₀ hi₀ i hi ▸ ha⟩
    have hunion : I.biUnion S = S i₀ := by
      ext a
      simp only [Finset.mem_biUnion]
      exact ⟨fun ⟨i, hi, ha⟩ => hall i hi i₀ hi₀ ▸ ha, fun ha => ⟨i₀, hi₀, ha⟩⟩
    by_cases h0 : I.biUnion S = ∅
    · exact multiJaccard_of_biUnion_eq_empty hI h0
    · rw [multiJaccard_eq_div hI (Finset.nonempty_iff_ne_empty.2 h0), hinf, hunion]
      have h0' : S i₀ ≠ ∅ := hunion ▸ h0
      exact div_self (by exact_mod_cast Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 h0'))

/-- Adding more sets to a targeting family can only decrease (or preserve) `multiJaccard`. -/
theorem multiJaccard_le_of_subset {I J : Finset ι} (hJI : J ⊆ I) (hJ : J.Nonempty)
    (S : ι → Finset α) :
    multiJaccard I (hJ.mono hJI) S ≤ multiJaccard J hJ S := by
  by_cases hJU : (J.biUnion S).Nonempty
  · have hIU : (I.biUnion S).Nonempty :=
    hJU.mono (Finset.biUnion_subset_biUnion_of_subset_left S hJI)
    rw [multiJaccard_eq_div _ hIU, multiJaccard_eq_div _ hJU]
    have hnum : ((I.inf' (hJ.mono hJI) S).card : ℚ) ≤ (J.inf' hJ S).card := by
      have hsub : I.inf' (hJ.mono hJI) S ⊆ J.inf' hJ S := by
        intro a ha
        simp only [Finset.mem_inf'] at ha ⊢
        exact fun i hi => ha i (hJI hi)
      exact_mod_cast Finset.card_le_card hsub
    have hden : ((J.biUnion S).card : ℚ) ≤ (I.biUnion S).card := by
      exact_mod_cast Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left S hJI)
    have hJpos : (0 : ℚ) < (J.biUnion S).card := by
      exact_mod_cast Finset.card_pos.2 hJU
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hJpos hden)
  · rw [Finset.not_nonempty_iff_eq_empty] at hJU
    rw [multiJaccard_of_biUnion_eq_empty hJ hJU]
    exact multiJaccard_le_one I (hJ.mono hJI) S

/-- On a 2-element family `(fun i : Fin 2 ↦ if i = 0 then A else B)`, `multiJaccard` reduces
exactly to `Cslib.Probability.jaccard`. -/
theorem multiJaccard_pair (A B : Finset α) :
    multiJaccard (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty
      (fun i : Fin 2 => if i = 0 then A else B) = Cslib.Probability.jaccard A B := by
  have hU : (Finset.univ : Finset (Fin 2)).biUnion
      (fun i : Fin 2 => if i = 0 then A else B) = A ∪ B := by
    ext a
    simp [Fin.exists_fin_two]
  have hI : (Finset.univ : Finset (Fin 2)).inf' Finset.univ_nonempty
      (fun i : Fin 2 => if i = 0 then A else B) = A ∩ B := by
    ext a
    simp [Fin.forall_fin_two]
  rw [multiJaccard, Cslib.Probability.jaccard, hU, hI]

/-- Exact multi-set Device Reach identity: for any nonempty finite family of targeting sets,
`|⋂_{i ∈ I} Sᵢ| = multiJaccard(I, S) * |⋃_{i ∈ I} Sᵢ|` unconditionally. -/
theorem card_inf'_eq_multiJaccard_mul_card_biUnion (I : Finset ι) (hI : I.Nonempty)
    (S : ι → Finset α) :
    ((I.inf' hI S).card : ℚ) = multiJaccard I hI S * (I.biUnion S).card := by
  by_cases hU : (I.biUnion S).Nonempty
  · have hpos : ((I.biUnion S).card : ℚ) ≠ 0 := by
      exact_mod_cast Finset.card_ne_zero.2 hU
    rw [multiJaccard_eq_div hI hU, div_mul_cancel₀ _ hpos]
  · rw [Finset.not_nonempty_iff_eq_empty] at hU
    have hinf0 : I.inf' hI S = ∅ :=
      Finset.subset_empty.1 ((inf'_subset_biUnion hI S).trans hU.subset)
    simp [hU, hinf0]

end MultiSetJaccard

end Papers.arxiv_2502_14785
