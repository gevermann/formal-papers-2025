module

/- Source paper attribution (adapted work):
   Adapted from: Jonathan Meddaugh and Elyssa Stephens,
   "Shadowing with small diameter sets of bounded cardinality",
   arXiv:2509.04312 (v1), https://arxiv.org/abs/2509.04312v1.
   Copyright (c) 2025 Jonathan Meddaugh and Elyssa Stephens. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Dynamics.AverageShadowing.ChainMixing
public import PaperLib.Dynamics.Topological.OmegaChaos.InfiniteSpecification
public import PaperLib.Dynamics.Topological.AlmostWeakSpecification
public import PaperLib.Dynamics.Topological.SubsystemSpace
public import PaperLib.Dynamics.TopologicalAnosovRigidity.Shadowing.BowenWalters

/-!
# Preliminaries on Neighborhood $N$-Shadowing, Orbit Specification, and Weak Mixing

Foundational definitions and preliminary lemmas for finite-set shadowing, $N$-shadowing,
neighborhood $N$-shadowing (in both forward and two-sided forms), orbit-aligned specification,
Furstenberg's return-time intersection properties of topologically weakly mixing maps, and dense
small periodic sets.

## Main declarations

- `Papers.arxiv_2509_04312.Dynamics.SetShadows`,
  `Papers.arxiv_2509_04312.Dynamics.HasNShadowing`,
  `Papers.arxiv_2509_04312.Dynamics.HasNeighborhoodNShadowing`,
  `Papers.arxiv_2509_04312.Dynamics.TwoSidedSetShadows`,
  `Papers.arxiv_2509_04312.Dynamics.HasTwoSidedNShadowing`,
  `Papers.arxiv_2509_04312.Dynamics.HasTwoSidedNeighborhoodNShadowing`: forward and two-sided
  finite-set $\varepsilon$-shadowing, $N$-shadowing, and neighborhood $N$-shadowing on pseudometric
  spaces, together with `Set.ncard` / `Finset` / `Metric.infDist` / pairwise-distance
  characterizations and two-point criteria (`hasNeighborhoodNShadowing_two_of_exists_pair`,
  `hasTwoSidedNeighborhoodNShadowing_two_of_exists_pair`).
- `Papers.arxiv_2509_04312.Dynamics.hasNShadowing_one_iff_hasShadowing`,
  `Papers.arxiv_2509_04312.Dynamics.hasNeighborhoodNShadowing_one_iff_hasShadowing`,
  `Papers.arxiv_2509_04312.Dynamics.hasTwoSidedNShadowing_one_iff_hasTwoSidedShadowing`,
  `hasTwoSidedNeighborhoodNShadowing_one_iff_hasTwoSidedShadowing`,
  `HasNShadowing.mono`, `HasNeighborhoodNShadowing.mono`, `HasTwoSidedNShadowing.mono`,
  `HasTwoSidedNeighborhoodNShadowing.mono`, `HasNeighborhoodNShadowing.hasNShadowing`,
  `HasTwoSidedNeighborhoodNShadowing.hasTwoSidedNShadowing`,
  `HasTwoSidedNeighborhoodNShadowing.hasNeighborhoodNShadowing`,
  `HasTwoSidedNShadowing.hasNShadowing`: singleton equivalence with standard shadowing, cardinality
  monotonicity, forgetful implications, and two-sided-to-forward bridges.
- `Papers.arxiv_2509_04312.Dynamics.hasNeighborhoodNShadowing_iff_of_homeomorph_compactSpace`,
  `hasTwoSidedNeighborhoodNShadowing_iff_of_homeomorph_compactSpace`,
  `Papers.arxiv_2509_04312.Dynamics.hasNeighborhoodNShadowing_congr_metric`,
  `Papers.arxiv_2509_04312.Dynamics.hasTwoSidedNeighborhoodNShadowing_congr_metric`: invariance
  under compact topological conjugacies and topology-compatible metrics on compact spaces.
- `Papers.arxiv_2509_04312.Dynamics.HasOrbitSpecification`,
  `Papers.arxiv_2509_04312.Dynamics.hasOrbitSpecification_iff_two_le`,
  `Papers.arxiv_2509_04312.Dynamics.hasOrbitSpecification_iff_one_le`,
  `Papers.arxiv_2509_04312.Dynamics.hasOrbitSpecification_iff_hasSpecification_of_surjective`,
  `HasOrbitSpecification.isTopologicallyMixing_of_surjective`:
  synchronized orbit-aligned specification (aliasing canonical
  `_root_.Dynamics.HasOrbitSpecification` from
  `PaperLib.Dynamics.OmegaChaos.InfiniteSpecification`), equivalence with standard specification
  for surjective maps, and topological mixing of surjective maps with orbit specification.
- `Papers.arxiv_2509_04312.Dynamics.isTopologicallyWeaklyMixing_iff_four_open_pos`,
  `IsTopologicallyWeaklyMixing.exists_nat_forall_lt_inter_nonempty`:
  positive-time four-set weak mixing equivalence and Furstenberg return-time intersection
  properties on Hausdorff spaces.
- `Papers.arxiv_2509_04312.Dynamics.HasDenseSmallPeriodicSets`,
  `Papers.arxiv_2509_04312.Dynamics.HasDenseSmallPeriodicSets.of_dense_periodicPts`: dense small
  periodic sets and derivation from dense periodic points.

## Source correspondence

Corresponds to `ShadowingBySmallSetsOfBoundedCardinality.tex`
(`arXiv:2509.04312v1`) inside namespace `Papers.arxiv_2509_04312.Dynamics`:
- Section 2:
  - Finite-set shadowing, neighborhood $N$-shadowing, $N$-shadowing, two-sided analogues, singleton
    equivalence with shadowing, cardinality monotonicity, two-sided-to-forward reduction, and
    compact conjugacy/metric invariance: `SetShadows`, `HasNShadowing`, `HasNeighborhoodNShadowing`,
    `TwoSidedSetShadows`, `HasTwoSidedNShadowing`, `HasTwoSidedNeighborhoodNShadowing`,
    `hasNShadowing_one_iff_hasShadowing`, `hasNeighborhoodNShadowing_one_iff_hasShadowing`,
    `hasTwoSidedNShadowing_one_iff_hasTwoSidedShadowing`,
    `hasTwoSidedNeighborhoodNShadowing_one_iff_hasTwoSidedShadowing`,
    `HasNShadowing.mono`, `HasNeighborhoodNShadowing.mono`, `HasTwoSidedNShadowing.mono`,
    `HasTwoSidedNeighborhoodNShadowing.mono`, `HasNeighborhoodNShadowing.hasNShadowing`,
    `HasTwoSidedNeighborhoodNShadowing.hasTwoSidedNShadowing`,
    `HasTwoSidedNeighborhoodNShadowing.hasNeighborhoodNShadowing`,
    `HasTwoSidedNShadowing.hasNShadowing`,
    `HasNeighborhoodNShadowing.of_homeomorph_compactSpace`,
    `HasTwoSidedNeighborhoodNShadowing.of_homeomorph_compactSpace`,
    `HasNShadowing.of_homeomorph_compactSpace`, `HasTwoSidedNShadowing.of_homeomorph_compactSpace`,
    `hasNeighborhoodNShadowing_congr_metric`, `hasTwoSidedNeighborhoodNShadowing_congr_metric`.
  - Orbit-aligned specification (aliasing canonical `_root_.Dynamics.HasOrbitSpecification` from
    `PaperLib.Dynamics.OmegaChaos.InfiniteSpecification`) and topological mixing of surjective
    systems with specification: `HasOrbitSpecification`, `hasOrbitSpecification_iff_two_le`,
    `hasOrbitSpecification_iff_one_le`, `HasSpecification.hasOrbitSpecification`,
    `HasOrbitSpecification.hasSpecification_of_surjective`,
    `hasOrbitSpecification_iff_hasSpecification_of_surjective`,
    `HasOrbitSpecification.isTopologicallyMixing_of_surjective`.
  - Positive-time four-open-set characterization of topological weak mixing:
    `isTopologicallyWeaklyMixing_iff_four_open_pos`.
- Section 4:
  - Dense small periodic sets and Furstenberg return-time window intersection for weakly mixing
    continuous maps: `HasDenseSmallPeriodicSets`, `HasDenseSmallPeriodicSets.of_dense_periodicPts`,
    `IsTopologicallyWeaklyMixing.exists_nat_forall_lt_inter_nonempty`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_04312.Dynamics

open _root_.Dynamics Set Function

/-! ### 1. Finite-set shadowing, $N$-shadowing, and neighborhood $N$-shadowing -/

section SetShadowingDefs

variable {X : Type*} [PseudoMetricSpace X]

private lemma diam_lt_iff_forall_dist_lt_of_finite {A : Set X} (hfin : A.Finite) {ε : ℝ}
    (hε : 0 < ε) :
    Metric.diam A < ε ↔ ∀ a ∈ A, ∀ b ∈ A, dist a b < ε := by
  refine ⟨fun hdiam a ha b hb ↦ (Metric.dist_le_diam_of_mem hfin.isBounded ha hb).trans_lt hdiam,
    fun hpair ↦ ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simpa only [Metric.diam_empty] using hε
  · let F : Finset X := hfin.toFinset
    have hFne : F.Nonempty := (hfin.toFinset_nonempty).mpr hne
    obtain ⟨p, hp, hp_max⟩ := Finset.exists_max_image (F ×ˢ F) (fun q : X × X ↦ dist q.1 q.2)
      (hFne.product hFne)
    rw [Finset.mem_product, hfin.mem_toFinset, hfin.mem_toFinset] at hp
    have hd_lt : dist p.1 p.2 < ε := hpair p.1 hp.1 p.2 hp.2
    refine (Metric.diam_le_of_forall_dist_le dist_nonneg fun a ha b hb ↦ ?_).trans_lt hd_lt
    exact hp_max (a, b) (Finset.mem_product.mpr ⟨hfin.mem_toFinset.mpr ha,
      hfin.mem_toFinset.mpr hb⟩)

private lemma exists_eq_singleton_of_finite_ncard_le_one {Y : Type*} {A : Set Y}
    (hfin : A.Finite) (hle : A.ncard ≤ 1) (hne : A.Nonempty) :
    ∃ z : Y, A = {z} := by
  have hF_pos : 0 < hfin.toFinset.card := Finset.card_pos.mpr ((hfin.toFinset_nonempty).mpr hne)
  have hF_le : hfin.toFinset.card ≤ 1 := (Set.ncard_eq_toFinset_card A hfin).symm.trans_le hle
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (by omega : hfin.toFinset.card = 1)
  exact ⟨z, by rw [← hfin.coe_toFinset, hz, Finset.coe_singleton]⟩

/-- A subset $A \subseteq X$ forward $\varepsilon$-shadows a sequence $x : \mathbb{N} \to X$ under
$f : X \to X$ if at every iterate $i \in \mathbb{N}$ some point $a \in A$ satisfies
$\mathrm{dist}(f^{[i]}(a), x_i) < \varepsilon$. -/
def SetShadows (f : X → X) (ε : ℝ) (A : Set X) (x : ℕ → X) : Prop :=
  ∀ i : ℕ, ∃ a ∈ A, dist (f^[i] a) (x i) < ε

lemma setShadows_def (f : X → X) (ε : ℝ) (A : Set X) (x : ℕ → X) :
    SetShadows f ε A x = (∀ i : ℕ, ∃ a ∈ A, dist (f^[i] a) (x i) < ε) := rfl

@[simp, grind =]
lemma setShadows_iff {f : X → X} {ε : ℝ} {A : Set X} {x : ℕ → X} :
    SetShadows f ε A x ↔ ∀ i : ℕ, ∃ a ∈ A, dist (f^[i] a) (x i) < ε := Iff.rfl

/-- Any subset $A$ that forward $\varepsilon$-shadows a sequence is nonempty. -/
theorem SetShadows.nonempty {f : X → X} {ε : ℝ} {A : Set X} {x : ℕ → X}
    (h : SetShadows f ε A x) : A.Nonempty :=
  let ⟨a, ha, _⟩ := h 0; ⟨a, ha⟩

/-- Any tolerance $\varepsilon$ at which a subset forward-shadows a sequence is strictly
positive. -/
theorem SetShadows.pos {f : X → X} {ε : ℝ} {A : Set X} {x : ℕ → X}
    (h : SetShadows f ε A x) : 0 < ε :=
  let ⟨_, _, ha⟩ := h 0; dist_nonneg.trans_lt ha

/-- Equivalence between `Dynamics.SetShadows f ε A x` and nonemptiness of $A$ paired with the
set-to-point distance bound $\mathrm{infDist}(x_i, f^{[i]}(A)) < \varepsilon$ for all
$i \in \mathbb{N}$. -/
theorem setShadows_iff_infDist_lt {f : X → X} {ε : ℝ} {A : Set X} {x : ℕ → X} :
    SetShadows f ε A x ↔ A.Nonempty ∧ ∀ i : ℕ, Metric.infDist (x i) (f^[i] '' A) < ε := by
  refine ⟨fun h ↦ ⟨h.nonempty, fun i ↦ ?_⟩, fun ⟨hne, h⟩ i ↦ ?_⟩
  · rw [Metric.infDist_lt_iff (h.nonempty.image _)]
    obtain ⟨a, ha, hdist⟩ := h i
    exact ⟨f^[i] a, mem_image_of_mem _ ha, by rwa [dist_comm]⟩
  · obtain ⟨_, ⟨a, ha, rfl⟩, hdist⟩ := (Metric.infDist_lt_iff (hne.image _)).mp (h i)
    exact ⟨a, ha, by rwa [dist_comm]⟩

/-- A map $f : X \to X$ on a pseudometric space has the $N$-shadowing property if for every
$\varepsilon > 0$ there exists $\delta > 0$ such that every $\delta$-pseudo-orbit is forward
$\varepsilon$-shadowed by a finite subset $A \subseteq X$ of cardinality at most $N$. -/
def HasNShadowing (N : ℕ) (f : X → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → X, IsDeltaPseudoOrbit f δ x →
    ∃ A : Set X, A.Finite ∧ A.ncard ≤ N ∧ SetShadows f ε A x

lemma hasNShadowing_def (N : ℕ) (f : X → X) :
    HasNShadowing N f = (∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → X, IsDeltaPseudoOrbit f δ x →
      ∃ A : Set X, A.Finite ∧ A.ncard ≤ N ∧ SetShadows f ε A x) := rfl

@[simp, grind =]
lemma hasNShadowing_iff {N : ℕ} {f : X → X} :
    HasNShadowing N f ↔ ∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → X, IsDeltaPseudoOrbit f δ x →
      ∃ A : Set X, A.Finite ∧ A.ncard ≤ N ∧ SetShadows f ε A x := Iff.rfl

/-- `Finset` characterization of `Dynamics.HasNShadowing`. -/
theorem hasNShadowing_iff_finset {N : ℕ} {f : X → X} :
    HasNShadowing N f ↔ ∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → X, IsDeltaPseudoOrbit f δ x →
      ∃ A : Finset X, A.card ≤ N ∧ SetShadows f ε (A : Set X) x := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hshad⟩ := h ε hε
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    obtain ⟨A, hfin, hcard, hA⟩ := hshad x hx
    exact ⟨hfin.toFinset, (Set.ncard_eq_toFinset_card A hfin).symm.trans_le hcard,
      by rwa [hfin.coe_toFinset]⟩
  · obtain ⟨δ, hδ, hshad⟩ := h ε hε
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    obtain ⟨A, hcard, hA⟩ := hshad x hx
    exact ⟨(A : Set X), A.finite_toSet, (Set.ncard_coe_finset A).trans_le hcard, hA⟩

/-- A map $f : X \to X$ on a pseudometric space has the neighborhood $N$-shadowing property if for
every $\varepsilon > 0$ there exists $\delta > 0$ such that every $\delta$-pseudo-orbit is forward
$\varepsilon$-shadowed by a finite subset $A \subseteq X$ satisfying $|A| \le N$ and
$\mathrm{diam}(A) < \varepsilon$. -/
def HasNeighborhoodNShadowing (N : ℕ) (f : X → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → X, IsDeltaPseudoOrbit f δ x →
    ∃ A : Set X, A.Finite ∧ A.ncard ≤ N ∧ Metric.diam A < ε ∧ SetShadows f ε A x

lemma hasNeighborhoodNShadowing_def (N : ℕ) (f : X → X) :
    HasNeighborhoodNShadowing N f = (∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → X, IsDeltaPseudoOrbit f δ x →
      ∃ A : Set X, A.Finite ∧ A.ncard ≤ N ∧ Metric.diam A < ε ∧ SetShadows f ε A x) := rfl

@[simp, grind =]
lemma hasNeighborhoodNShadowing_iff {N : ℕ} {f : X → X} :
    HasNeighborhoodNShadowing N f ↔ ∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → X, IsDeltaPseudoOrbit f δ x →
      ∃ A : Set X, A.Finite ∧ A.ncard ≤ N ∧ Metric.diam A < ε ∧ SetShadows f ε A x := Iff.rfl

/-- `Finset` characterization of `Dynamics.HasNeighborhoodNShadowing`. -/
theorem hasNeighborhoodNShadowing_iff_finset {N : ℕ} {f : X → X} :
    HasNeighborhoodNShadowing N f ↔ ∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → X, IsDeltaPseudoOrbit f δ x →
      ∃ A : Finset X, A.card ≤ N ∧ Metric.diam (A : Set X) < ε ∧
        SetShadows f ε (A : Set X) x := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hshad⟩ := h ε hε
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    obtain ⟨A, hfin, hcard, hdiam, hA⟩ := hshad x hx
    exact ⟨hfin.toFinset, (Set.ncard_eq_toFinset_card A hfin).symm.trans_le hcard,
      by rwa [hfin.coe_toFinset], by rwa [hfin.coe_toFinset]⟩
  · obtain ⟨δ, hδ, hshad⟩ := h ε hε
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    obtain ⟨A, hcard, hdiam, hA⟩ := hshad x hx
    exact ⟨(A : Set X), A.finite_toSet, (Set.ncard_coe_finset A).trans_le hcard, hdiam, hA⟩

/-- Pairwise-distance characterization of `Dynamics.HasNeighborhoodNShadowing`: for finite subsets
$A \subseteq X$ and $\varepsilon > 0$, $\mathrm{diam}(A) < \varepsilon$ holds if and only if all
pairs in $A$ lie strictly within distance $\varepsilon$. -/
theorem hasNeighborhoodNShadowing_iff_pairwise_dist {N : ℕ} {f : X → X} :
    HasNeighborhoodNShadowing N f ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → X, IsDeltaPseudoOrbit f δ x →
        ∃ A : Set X, A.Finite ∧ A.ncard ≤ N ∧
          (∀ a ∈ A, ∀ b ∈ A, dist a b < ε) ∧ SetShadows f ε A x := by
  refine forall₂_congr fun ε hε ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦
    forall₂_congr fun x _ ↦ exists_congr fun A ↦ and_congr_right fun hfin ↦
      and_congr_right fun _ ↦ and_congr_left fun _ ↦ diam_lt_iff_forall_dist_lt_of_finite hfin hε

/-- Sufficient two-point criterion for `Dynamics.HasNeighborhoodNShadowing 2 f`: if for every
$\varepsilon > 0$ there exists $\delta > 0$ such that every $\delta$-pseudo-orbit $x$ admits points
$a, b \in X$ with $\mathrm{dist}(a, b) < \varepsilon$ whose forward orbits jointly stay within
$\varepsilon$ of $x$ at every iterate, then $f$ has neighborhood $2$-shadowing. -/
theorem hasNeighborhoodNShadowing_two_of_exists_pair {f : X → X}
    (h : ∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → X, IsDeltaPseudoOrbit f δ x →
      ∃ a b : X, dist a b < ε ∧ ∀ i : ℕ, dist (f^[i] a) (x i) < ε ∨ dist (f^[i] b) (x i) < ε) :
    HasNeighborhoodNShadowing 2 f := by
  rw [hasNeighborhoodNShadowing_iff_pairwise_dist]
  intro ε hε
  obtain ⟨δ, hδ, hpair⟩ := h ε hε
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  obtain ⟨a, b, hab, horb⟩ := hpair x hx
  refine ⟨{a, b}, (finite_singleton b).insert a,
    (ncard_insert_le a {b}).trans (by rw [ncard_singleton]), ?_, ?_⟩
  · rintro u (rfl | rfl) v (rfl | rfl)
    · simpa only [dist_self] using hε
    · exact hab
    · rwa [dist_comm]
    · simpa only [dist_self] using hε
  · intro i
    rcases horb i with ha | hb
    · exact ⟨a, mem_insert a {b}, ha⟩
    · exact ⟨b, mem_insert_of_mem a rfl, hb⟩

/-- A subset $A \subseteq X$ two-sided $\varepsilon$-shadows a bi-infinite sequence
$\xi : \mathbb{Z} \to X$ under $f : X \simeq_t X$ if $\varepsilon > 0$ and for every
$i \in \mathbb{Z}$ some $a \in A$ satisfies $\mathrm{dist}(f^i(a), \xi_i) < \varepsilon$. -/
def TwoSidedSetShadows (f : X ≃ₜ X) (ε : ℝ) (A : Set X) (ξ : ℤ → X) : Prop :=
  0 < ε ∧ ∀ i : ℤ, ∃ a ∈ A, dist ((f ^ i) a) (ξ i) < ε

lemma twoSidedSetShadows_def (f : X ≃ₜ X) (ε : ℝ) (A : Set X) (ξ : ℤ → X) :
    TwoSidedSetShadows f ε A ξ = (0 < ε ∧ ∀ i : ℤ, ∃ a ∈ A, dist ((f ^ i) a) (ξ i) < ε) := rfl

@[simp, grind =]
lemma twoSidedSetShadows_iff {f : X ≃ₜ X} {ε : ℝ} {A : Set X} {ξ : ℤ → X} :
    TwoSidedSetShadows f ε A ξ ↔ 0 < ε ∧ ∀ i : ℤ, ∃ a ∈ A, dist ((f ^ i) a) (ξ i) < ε := Iff.rfl

/-- Positivity of $\varepsilon$ from `Dynamics.TwoSidedSetShadows f ε A ξ`. -/
theorem TwoSidedSetShadows.pos {f : X ≃ₜ X} {ε : ℝ} {A : Set X} {ξ : ℤ → X}
    (h : TwoSidedSetShadows f ε A ξ) : 0 < ε := h.1

/-- Nonemptiness of any subset $A$ that two-sided $\varepsilon$-shadows a sequence. -/
theorem TwoSidedSetShadows.nonempty {f : X ≃ₜ X} {ε : ℝ} {A : Set X} {ξ : ℤ → X}
    (h : TwoSidedSetShadows f ε A ξ) : A.Nonempty :=
  let ⟨a, ha, _⟩ := h.2 0; ⟨a, ha⟩

/-- Equivalence between `Dynamics.TwoSidedSetShadows f ε A ξ` and nonemptiness of $A$ paired with
$\mathrm{infDist}(\xi_i, f^i(A)) < \varepsilon$ for all $i \in \mathbb{Z}$. -/
theorem twoSidedSetShadows_iff_infDist_lt {f : X ≃ₜ X} {ε : ℝ} {A : Set X} {ξ : ℤ → X} :
    TwoSidedSetShadows f ε A ξ ↔
      A.Nonempty ∧ ∀ i : ℤ, Metric.infDist (ξ i) (⇑(f ^ i) '' A) < ε := by
  refine ⟨fun h ↦ ⟨h.nonempty, fun i ↦ ?_⟩, fun ⟨hne, h⟩ ↦ ?_⟩
  · rw [Metric.infDist_lt_iff (h.nonempty.image _)]
    obtain ⟨a, ha, hdist⟩ := h.2 i
    exact ⟨(f ^ i) a, mem_image_of_mem _ ha, by rwa [dist_comm]⟩
  · refine ⟨Metric.infDist_nonneg.trans_lt (h 0), fun i ↦ ?_⟩
    obtain ⟨_, ⟨a, ha, rfl⟩, hdist⟩ := (Metric.infDist_lt_iff (hne.image _)).mp (h i)
    exact ⟨a, ha, by rwa [dist_comm]⟩

/-- A self-homeomorphism $f : X \simeq_t X$ has two-sided $N$-shadowing if for every
$\varepsilon > 0$ there exists $\delta > 0$ such that every two-sided $\delta$-pseudo-orbit is
two-sided $\varepsilon$-shadowed by a finite subset $A \subseteq X$ of cardinality at most $N$. -/
def HasTwoSidedNShadowing (N : ℕ) (f : X ≃ₜ X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ ξ : ℤ → X, IsTwoSidedPseudoOrbit f δ ξ →
    ∃ A : Set X, A.Finite ∧ A.ncard ≤ N ∧ TwoSidedSetShadows f ε A ξ

lemma hasTwoSidedNShadowing_def (N : ℕ) (f : X ≃ₜ X) :
    HasTwoSidedNShadowing N f = (∀ ε > 0, ∃ δ > 0, ∀ ξ : ℤ → X, IsTwoSidedPseudoOrbit f δ ξ →
      ∃ A : Set X, A.Finite ∧ A.ncard ≤ N ∧ TwoSidedSetShadows f ε A ξ) := rfl

@[simp, grind =]
lemma hasTwoSidedNShadowing_iff {N : ℕ} {f : X ≃ₜ X} :
    HasTwoSidedNShadowing N f ↔ ∀ ε > 0, ∃ δ > 0, ∀ ξ : ℤ → X, IsTwoSidedPseudoOrbit f δ ξ →
      ∃ A : Set X, A.Finite ∧ A.ncard ≤ N ∧ TwoSidedSetShadows f ε A ξ := Iff.rfl

/-- `Finset` characterization of `Dynamics.HasTwoSidedNShadowing`. -/
theorem hasTwoSidedNShadowing_iff_finset {N : ℕ} {f : X ≃ₜ X} :
    HasTwoSidedNShadowing N f ↔ ∀ ε > 0, ∃ δ > 0, ∀ ξ : ℤ → X, IsTwoSidedPseudoOrbit f δ ξ →
      ∃ A : Finset X, A.card ≤ N ∧ TwoSidedSetShadows f ε (A : Set X) ξ := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hshad⟩ := h ε hε
    refine ⟨δ, hδ, fun ξ hξ ↦ ?_⟩
    obtain ⟨A, hfin, hcard, hA⟩ := hshad ξ hξ
    exact ⟨hfin.toFinset, (Set.ncard_eq_toFinset_card A hfin).symm.trans_le hcard,
      by rwa [hfin.coe_toFinset]⟩
  · obtain ⟨δ, hδ, hshad⟩ := h ε hε
    refine ⟨δ, hδ, fun ξ hξ ↦ ?_⟩
    obtain ⟨A, hcard, hA⟩ := hshad ξ hξ
    exact ⟨(A : Set X), A.finite_toSet, (Set.ncard_coe_finset A).trans_le hcard, hA⟩

/-- A self-homeomorphism $f : X \simeq_t X$ has two-sided neighborhood $N$-shadowing if for every
$\varepsilon > 0$ there exists $\delta > 0$ such that every two-sided $\delta$-pseudo-orbit is
two-sided $\varepsilon$-shadowed by a finite subset $A \subseteq X$ with $|A| \le N$ and
$\mathrm{diam}(A) < \varepsilon$. -/
def HasTwoSidedNeighborhoodNShadowing (N : ℕ) (f : X ≃ₜ X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ ξ : ℤ → X, IsTwoSidedPseudoOrbit f δ ξ →
    ∃ A : Set X, A.Finite ∧ A.ncard ≤ N ∧ Metric.diam A < ε ∧ TwoSidedSetShadows f ε A ξ

lemma hasTwoSidedNeighborhoodNShadowing_def (N : ℕ) (f : X ≃ₜ X) :
    HasTwoSidedNeighborhoodNShadowing N f =
      (∀ ε > 0, ∃ δ > 0, ∀ ξ : ℤ → X, IsTwoSidedPseudoOrbit f δ ξ →
        ∃ A : Set X, A.Finite ∧ A.ncard ≤ N ∧ Metric.diam A < ε ∧ TwoSidedSetShadows f ε A ξ) :=
  rfl

@[simp, grind =]
lemma hasTwoSidedNeighborhoodNShadowing_iff {N : ℕ} {f : X ≃ₜ X} :
    HasTwoSidedNeighborhoodNShadowing N f ↔
      ∀ ε > 0, ∃ δ > 0, ∀ ξ : ℤ → X, IsTwoSidedPseudoOrbit f δ ξ →
        ∃ A : Set X, A.Finite ∧ A.ncard ≤ N ∧ Metric.diam A < ε ∧ TwoSidedSetShadows f ε A ξ :=
  Iff.rfl

/-- `Finset` characterization of `Dynamics.HasTwoSidedNeighborhoodNShadowing`. -/
theorem hasTwoSidedNeighborhoodNShadowing_iff_finset {N : ℕ} {f : X ≃ₜ X} :
    HasTwoSidedNeighborhoodNShadowing N f ↔
      ∀ ε > 0, ∃ δ > 0, ∀ ξ : ℤ → X, IsTwoSidedPseudoOrbit f δ ξ →
        ∃ A : Finset X, A.card ≤ N ∧ Metric.diam (A : Set X) < ε ∧
          TwoSidedSetShadows f ε (A : Set X) ξ := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hshad⟩ := h ε hε
    refine ⟨δ, hδ, fun ξ hξ ↦ ?_⟩
    obtain ⟨A, hfin, hcard, hdiam, hA⟩ := hshad ξ hξ
    exact ⟨hfin.toFinset, (Set.ncard_eq_toFinset_card A hfin).symm.trans_le hcard,
      by rwa [hfin.coe_toFinset], by rwa [hfin.coe_toFinset]⟩
  · obtain ⟨δ, hδ, hshad⟩ := h ε hε
    refine ⟨δ, hδ, fun ξ hξ ↦ ?_⟩
    obtain ⟨A, hcard, hdiam, hA⟩ := hshad ξ hξ
    exact ⟨(A : Set X), A.finite_toSet, (Set.ncard_coe_finset A).trans_le hcard, hdiam, hA⟩

/-- Pairwise-distance characterization of `Dynamics.HasTwoSidedNeighborhoodNShadowing`. -/
theorem hasTwoSidedNeighborhoodNShadowing_iff_pairwise_dist {N : ℕ} {f : X ≃ₜ X} :
    HasTwoSidedNeighborhoodNShadowing N f ↔
      ∀ ε > 0, ∃ δ > 0, ∀ ξ : ℤ → X, IsTwoSidedPseudoOrbit f δ ξ →
        ∃ A : Set X, A.Finite ∧ A.ncard ≤ N ∧
          (∀ a ∈ A, ∀ b ∈ A, dist a b < ε) ∧ TwoSidedSetShadows f ε A ξ := by
  refine forall₂_congr fun ε hε ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦
    forall₂_congr fun ξ _ ↦ exists_congr fun A ↦ and_congr_right fun hfin ↦
      and_congr_right fun _ ↦ and_congr_left fun _ ↦ diam_lt_iff_forall_dist_lt_of_finite hfin hε

/-- Sufficient two-point criterion for `Dynamics.HasTwoSidedNeighborhoodNShadowing 2 f`. -/
theorem hasTwoSidedNeighborhoodNShadowing_two_of_exists_pair {f : X ≃ₜ X}
    (h : ∀ ε > 0, ∃ δ > 0, ∀ ξ : ℤ → X, IsTwoSidedPseudoOrbit f δ ξ →
      ∃ a b : X, dist a b < ε ∧ ∀ i : ℤ, dist ((f ^ i) a) (ξ i) < ε ∨ dist ((f ^ i) b) (ξ i) < ε) :
    HasTwoSidedNeighborhoodNShadowing 2 f := by
  rw [hasTwoSidedNeighborhoodNShadowing_iff_pairwise_dist]
  intro ε hε
  obtain ⟨δ, hδ, hpair⟩ := h ε hε
  refine ⟨δ, hδ, fun ξ hξ ↦ ?_⟩
  obtain ⟨a, b, hab, horb⟩ := hpair ξ hξ
  refine ⟨{a, b}, (finite_singleton b).insert a,
    (ncard_insert_le a {b}).trans (by rw [ncard_singleton]), ?_, hε, ?_⟩
  · rintro u (rfl | rfl) v (rfl | rfl)
    · simpa only [dist_self] using hε
    · exact hab
    · rwa [dist_comm]
    · simpa only [dist_self] using hε
  · intro i
    rcases horb i with ha | hb
    · exact ⟨a, mem_insert a {b}, ha⟩
    · exact ⟨b, mem_insert_of_mem a rfl, hb⟩

/-! ### Elementary observations, monotonicity, and two-sided-to-forward bridges -/

/-- Forward $1$-shadowing is equivalent to the standard shadowing property `Dynamics.HasShadowing`.
-/
theorem hasNShadowing_one_iff_hasShadowing {f : X → X} :
    HasNShadowing 1 f ↔ HasShadowing f := by
  rw [hasNShadowing_iff, hasShadowing_iff]
  refine forall₂_congr fun ε _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦
    forall₂_congr fun x _ ↦ ⟨fun ⟨A, hfin, hle, hA⟩ ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := exists_eq_singleton_of_finite_ncard_le_one hfin hle hA.nonempty
    refine ⟨z, fun i ↦ ?_⟩
    obtain ⟨a, rfl, ha⟩ := hA i
    exact ha
  · exact ⟨{z}, finite_singleton z, by rw [ncard_singleton], fun i ↦ ⟨z, rfl, hz i⟩⟩

/-- Forward neighborhood $1$-shadowing is equivalent to the standard shadowing property
`Dynamics.HasShadowing`. -/
theorem hasNeighborhoodNShadowing_one_iff_hasShadowing {f : X → X} :
    HasNeighborhoodNShadowing 1 f ↔ HasShadowing f := by
  rw [hasNeighborhoodNShadowing_iff, hasShadowing_iff]
  refine forall₂_congr fun ε hε ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦
    forall₂_congr fun x _ ↦ ⟨fun ⟨A, hfin, hle, _, hA⟩ ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := exists_eq_singleton_of_finite_ncard_le_one hfin hle hA.nonempty
    refine ⟨z, fun i ↦ ?_⟩
    obtain ⟨a, rfl, ha⟩ := hA i
    exact ha
  · exact ⟨{z}, finite_singleton z, by rw [ncard_singleton],
      by simpa only [Metric.diam_singleton] using hε, fun i ↦ ⟨z, rfl, hz i⟩⟩

/-- Two-sided $1$-shadowing is equivalent to `Dynamics.HasTwoSidedShadowing`. -/
theorem hasTwoSidedNShadowing_one_iff_hasTwoSidedShadowing {f : X ≃ₜ X} :
    HasTwoSidedNShadowing 1 f ↔ HasTwoSidedShadowing f := by
  rw [hasTwoSidedNShadowing_iff, hasTwoSidedShadowing_iff]
  refine forall₂_congr fun ε hε ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦
    forall₂_congr fun ξ _ ↦ ⟨fun ⟨A, hfin, hle, hA⟩ ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := exists_eq_singleton_of_finite_ncard_le_one hfin hle hA.nonempty
    refine ⟨z, twoSidedShadows_iff.mpr ⟨hε, fun i ↦ ?_⟩⟩
    obtain ⟨a, rfl, ha⟩ := hA.2 i
    exact ha
  · have hz' := twoSidedShadows_iff.mp hz
    exact ⟨{z}, finite_singleton z, by rw [ncard_singleton], hε, fun i ↦ ⟨z, rfl, hz'.2 i⟩⟩

/-- Two-sided neighborhood $1$-shadowing is equivalent to `Dynamics.HasTwoSidedShadowing`. -/
theorem hasTwoSidedNeighborhoodNShadowing_one_iff_hasTwoSidedShadowing {f : X ≃ₜ X} :
    HasTwoSidedNeighborhoodNShadowing 1 f ↔ HasTwoSidedShadowing f := by
  rw [hasTwoSidedNeighborhoodNShadowing_iff, hasTwoSidedShadowing_iff]
  refine forall₂_congr fun ε hε ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦
    forall₂_congr fun ξ _ ↦ ⟨fun ⟨A, hfin, hle, _, hA⟩ ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := exists_eq_singleton_of_finite_ncard_le_one hfin hle hA.nonempty
    refine ⟨z, twoSidedShadows_iff.mpr ⟨hε, fun i ↦ ?_⟩⟩
    obtain ⟨a, rfl, ha⟩ := hA.2 i
    exact ha
  · have hz' := twoSidedShadows_iff.mp hz
    exact ⟨{z}, finite_singleton z, by rw [ncard_singleton],
      by simpa only [Metric.diam_singleton] using hε, hε, fun i ↦ ⟨z, rfl, hz'.2 i⟩⟩

/-- Monotonicity of `Dynamics.HasNShadowing` in the cardinality bound $N \le M$. -/
theorem HasNShadowing.mono {N M : ℕ} {f : X → X} (h : HasNShadowing N f) (hNM : N ≤ M) :
    HasNShadowing M f := fun ε hε ↦
  let ⟨δ, hδ, hshad⟩ := h ε hε
  ⟨δ, hδ, fun x hx ↦ let ⟨A, hfin, hle, hA⟩ := hshad x hx; ⟨A, hfin, hle.trans hNM, hA⟩⟩

/-- Monotonicity of `Dynamics.HasNeighborhoodNShadowing` in the cardinality bound $N \le M$. -/
theorem HasNeighborhoodNShadowing.mono {N M : ℕ} {f : X → X}
    (h : HasNeighborhoodNShadowing N f) (hNM : N ≤ M) :
    HasNeighborhoodNShadowing M f := fun ε hε ↦
  let ⟨δ, hδ, hshad⟩ := h ε hε
  ⟨δ, hδ, fun x hx ↦
    let ⟨A, hfin, hle, hdiam, hA⟩ := hshad x hx; ⟨A, hfin, hle.trans hNM, hdiam, hA⟩⟩

/-- Monotonicity of `Dynamics.HasTwoSidedNShadowing` in the cardinality bound $N \le M$. -/
theorem HasTwoSidedNShadowing.mono {N M : ℕ} {f : X ≃ₜ X}
    (h : HasTwoSidedNShadowing N f) (hNM : N ≤ M) :
    HasTwoSidedNShadowing M f := fun ε hε ↦
  let ⟨δ, hδ, hshad⟩ := h ε hε
  ⟨δ, hδ, fun ξ hξ ↦ let ⟨A, hfin, hle, hA⟩ := hshad ξ hξ; ⟨A, hfin, hle.trans hNM, hA⟩⟩

/-- Monotonicity of `Dynamics.HasTwoSidedNeighborhoodNShadowing` in the cardinality bound
$N \le M$. -/
theorem HasTwoSidedNeighborhoodNShadowing.mono {N M : ℕ} {f : X ≃ₜ X}
    (h : HasTwoSidedNeighborhoodNShadowing N f) (hNM : N ≤ M) :
    HasTwoSidedNeighborhoodNShadowing M f := fun ε hε ↦
  let ⟨δ, hδ, hshad⟩ := h ε hε
  ⟨δ, hδ, fun ξ hξ ↦
    let ⟨A, hfin, hle, hdiam, hA⟩ := hshad ξ hξ; ⟨A, hfin, hle.trans hNM, hdiam, hA⟩⟩

/-- Forward neighborhood $N$-shadowing implies forward $N$-shadowing. -/
theorem HasNeighborhoodNShadowing.hasNShadowing {N : ℕ} {f : X → X}
    (h : HasNeighborhoodNShadowing N f) : HasNShadowing N f := fun ε hε ↦
  let ⟨δ, hδ, hshad⟩ := h ε hε
  ⟨δ, hδ, fun x hx ↦ let ⟨A, hfin, hle, _, hA⟩ := hshad x hx; ⟨A, hfin, hle, hA⟩⟩

/-- Two-sided neighborhood $N$-shadowing implies two-sided $N$-shadowing. -/
theorem HasTwoSidedNeighborhoodNShadowing.hasTwoSidedNShadowing {N : ℕ} {f : X ≃ₜ X}
    (h : HasTwoSidedNeighborhoodNShadowing N f) : HasTwoSidedNShadowing N f := fun ε hε ↦
  let ⟨δ, hδ, hshad⟩ := h ε hε
  ⟨δ, hδ, fun ξ hξ ↦ let ⟨A, hfin, hle, _, hA⟩ := hshad ξ hξ; ⟨A, hfin, hle, hA⟩⟩

private def extendForwardPseudoOrbit (f : X ≃ₜ X) (x : ℕ → X) : ℤ → X
  | Int.ofNat n => x n
  | Int.negSucc k => (f.symm ^ (k + 1)) (x 0)

private lemma isTwoSidedPseudoOrbit_extendForwardPseudoOrbit {f : X ≃ₜ X} {δ : ℝ} (hδ : 0 < δ)
    {x : ℕ → X} (hx : IsDeltaPseudoOrbit (⇑f) δ x) :
    IsTwoSidedPseudoOrbit f δ (extendForwardPseudoOrbit f x) := by
  rw [isTwoSidedPseudoOrbit_iff]
  refine ⟨hδ, fun n ↦ ?_⟩
  cases n with
  | ofNat m =>
    have hstep : Int.ofNat m + 1 = Int.ofNat (m + 1) := rfl
    rw [hstep]
    exact isDeltaPseudoOrbit_iff.mp hx m
  | negSucc k =>
    cases k with
    | zero =>
      change dist (f ((f.symm ^ 1) (x 0))) (extendForwardPseudoOrbit f x (-1 + 1)) < δ
      simpa only [pow_one, f.apply_symm_apply, neg_add_cancel,
        extendForwardPseudoOrbit, dist_self] using hδ
    | succ k =>
      have hstep : Int.negSucc (k + 1) + 1 = Int.negSucc k := rfl
      rw [hstep]
      change dist (f ((f.symm ^ (k + 2)) (x 0))) ((f.symm ^ (k + 1)) (x 0)) < δ
      have hpow : (f.symm ^ (k + 2)) (x 0) = f.symm ((f.symm ^ (k + 1)) (x 0)) := by
        rw [pow_succ', Homeomorph.mul_apply]
      rw [hpow, f.apply_symm_apply, dist_self]
      exact hδ

/-- Two-sided neighborhood $N$-shadowing of a self-homeomorphism $f : X \simeq_t X$ implies forward
neighborhood $N$-shadowing of the underlying map $f : X \to X$. -/
theorem HasTwoSidedNeighborhoodNShadowing.hasNeighborhoodNShadowing {f : X ≃ₜ X} {N : ℕ}
    (h : HasTwoSidedNeighborhoodNShadowing N f) : HasNeighborhoodNShadowing N ⇑f := by
  intro ε hε
  obtain ⟨δ, hδ, hshad⟩ := h ε hε
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  obtain ⟨A, hfin, hle, hdiam, hA⟩ :=
    hshad (extendForwardPseudoOrbit f x) (isTwoSidedPseudoOrbit_extendForwardPseudoOrbit hδ hx)
  refine ⟨A, hfin, hle, hdiam, fun i ↦ ?_⟩
  obtain ⟨a, ha, hdist⟩ := hA.2 (i : ℤ)
  rw [homeomorph_zpow_natCast_eq_iterate] at hdist
  exact ⟨a, ha, hdist⟩

/-- Two-sided $N$-shadowing of a self-homeomorphism $f : X \simeq_t X$ implies forward
$N$-shadowing of the underlying map $f : X \to X$. -/
theorem HasTwoSidedNShadowing.hasNShadowing {f : X ≃ₜ X} {N : ℕ}
    (h : HasTwoSidedNShadowing N f) : HasNShadowing N ⇑f := by
  intro ε hε
  obtain ⟨δ, hδ, hshad⟩ := h ε hε
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  obtain ⟨A, hfin, hle, hA⟩ :=
    hshad (extendForwardPseudoOrbit f x) (isTwoSidedPseudoOrbit_extendForwardPseudoOrbit hδ hx)
  refine ⟨A, hfin, hle, fun i ↦ ?_⟩
  obtain ⟨a, ha, hdist⟩ := hA.2 (i : ℤ)
  rw [homeomorph_zpow_natCast_eq_iterate] at hdist
  exact ⟨a, ha, hdist⟩

end SetShadowingDefs

/-! ### Compact topological conjugacy and metric compatibility for $(N)$-shadowing -/

section SetShadowingConjugacy

private lemma exists_dist_lt_of_compactSpace {X Y : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [PseudoMetricSpace Y] {φ : X → Y} (hφ : Continuous φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u v : X, dist u v < δ → dist (φ u) (φ v) < ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hφ) ε hε
  exact ⟨δ, hδ, fun _ _ huv ↦ h huv⟩

private lemma pullPseudoOrbit_of_semiconj {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {e : X ≃ₜ Y} {f : X → X} {g : Y → Y} (hconj : Semiconj e f g) {δ δ' : ℝ}
    (huc : ∀ u v : Y, dist u v < δ → dist (e.symm u) (e.symm v) < δ')
    {y : ℕ → Y} (hy : IsDeltaPseudoOrbit g δ y) :
    IsDeltaPseudoOrbit f δ' (fun i ↦ e.symm (y i)) := by
  rw [isDeltaPseudoOrbit_iff] at hy ⊢
  intro i
  have hfe : f (e.symm (y i)) = e.symm (g (y i)) :=
    e.injective (by rw [hconj, e.apply_symm_apply, e.apply_symm_apply])
  rw [hfe]
  exact huc _ _ (hy i)

private lemma pushSetShadows_of_semiconj {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {e : X ≃ₜ Y} {f : X → X} {g : Y → Y} (hconj : Semiconj e f g) {ε' ε : ℝ}
    (huc : ∀ u v : X, dist u v < ε' → dist (e u) (e v) < ε)
    {A : Set X} {y : ℕ → Y} (hA : SetShadows f ε' A (fun i ↦ e.symm (y i))) :
    SetShadows g ε (e '' A) y := by
  intro i
  obtain ⟨a, ha, hdist⟩ := hA i
  refine ⟨e a, mem_image_of_mem e ha, ?_⟩
  rw [← hconj.iterate_right i a, ← e.apply_symm_apply (y i)]
  exact huc _ _ hdist

private lemma pullTwoSidedPseudoOrbit_of_semiconj {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {e : X ≃ₜ Y} {f : X ≃ₜ X} {g : Y ≃ₜ Y} (hconj : Semiconj e f g)
    {δ δ' : ℝ} (hδ' : 0 < δ')
    (huc : ∀ u v : Y, dist u v < δ → dist (e.symm u) (e.symm v) < δ')
    {η : ℤ → Y} (hη : IsTwoSidedPseudoOrbit g δ η) :
    IsTwoSidedPseudoOrbit f δ' (fun n ↦ e.symm (η n)) := by
  rw [isTwoSidedPseudoOrbit_iff] at hη ⊢
  refine ⟨hδ', fun n ↦ ?_⟩
  have hfe : f (e.symm (η n)) = e.symm (g (η n)) :=
    e.injective (by rw [hconj, e.apply_symm_apply, e.apply_symm_apply])
  rw [hfe]
  exact huc _ _ (hη.2 n)

private lemma pushTwoSidedSetShadows_of_semiconj {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {e : X ≃ₜ Y} {f : X ≃ₜ X} {g : Y ≃ₜ Y} (hconj : Semiconj e f g)
    {ε' ε : ℝ} (hε : 0 < ε) (huc : ∀ u v : X, dist u v < ε' → dist (e u) (e v) < ε)
    {A : Set X} {η : ℤ → Y} (hA : TwoSidedSetShadows f ε' A (fun n ↦ e.symm (η n))) :
    TwoSidedSetShadows g ε (e '' A) η := by
  refine ⟨hε, fun n ↦ ?_⟩
  obtain ⟨a, ha, hdist⟩ := hA.2 n
  refine ⟨e a, mem_image_of_mem e ha, ?_⟩
  have hzn := semiconj_homeomorph_zpow (e := e.toEquiv) hconj n a
  change e ((f ^ n) a) = (g ^ n) (e a) at hzn
  rw [← hzn, ← e.apply_symm_apply (η n)]
  exact huc _ _ hdist

/-- Forward neighborhood $N$-shadowing transfers across a topological conjugacy between compact
pseudometric spaces. -/
theorem HasNeighborhoodNShadowing.of_homeomorph_compactSpace {X Y : Type*}
    [PseudoMetricSpace X] [CompactSpace X] [PseudoMetricSpace Y] [CompactSpace Y]
    {N : ℕ} {f : X → X} {g : Y → Y} (hf : HasNeighborhoodNShadowing N f)
    {e : X ≃ₜ Y} (hconj : Semiconj e f g) :
    HasNeighborhoodNShadowing N g := by
  rw [hasNeighborhoodNShadowing_iff_pairwise_dist] at hf ⊢
  intro ε hε
  obtain ⟨ε', hε'_pos, hε'⟩ := exists_dist_lt_of_compactSpace e.continuous hε
  obtain ⟨δ', hδ'_pos, hshad⟩ := hf ε' hε'_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_dist_lt_of_compactSpace e.symm.continuous hδ'_pos
  refine ⟨δ, hδ_pos, fun y hy ↦ ?_⟩
  obtain ⟨A, hfin, hle, hpair, hA⟩ :=
    hshad (fun i ↦ e.symm (y i)) (pullPseudoOrbit_of_semiconj hconj hδ hy)
  refine ⟨e '' A, hfin.image e, (ncard_image_of_injective A e.injective).trans_le hle, ?_,
    pushSetShadows_of_semiconj hconj hε' hA⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  exact hε' a b (hpair a ha b hb)

/-- Equivalence of `Dynamics.HasNeighborhoodNShadowing` across a topological conjugacy between
compact pseudometric spaces. -/
theorem hasNeighborhoodNShadowing_iff_of_homeomorph_compactSpace {X Y : Type*}
    [PseudoMetricSpace X] [CompactSpace X] [PseudoMetricSpace Y] [CompactSpace Y]
    {N : ℕ} {e : X ≃ₜ Y} {f : X → X} {g : Y → Y} (hconj : Semiconj e f g) :
    HasNeighborhoodNShadowing N f ↔ HasNeighborhoodNShadowing N g :=
  ⟨fun hf ↦ hf.of_homeomorph_compactSpace hconj, fun hg ↦
    hg.of_homeomorph_compactSpace (e := e.symm) fun y ↦
      e.injective (by rw [e.apply_symm_apply, hconj, e.apply_symm_apply])⟩

/-- Forward $N$-shadowing transfers across a topological conjugacy between compact pseudometric
spaces. -/
theorem HasNShadowing.of_homeomorph_compactSpace {X Y : Type*}
    [PseudoMetricSpace X] [CompactSpace X] [PseudoMetricSpace Y] [CompactSpace Y]
    {N : ℕ} {f : X → X} {g : Y → Y} (hf : HasNShadowing N f)
    {e : X ≃ₜ Y} (hconj : Semiconj e f g) :
    HasNShadowing N g := by
  intro ε hε
  obtain ⟨ε', hε'_pos, hε'⟩ := exists_dist_lt_of_compactSpace e.continuous hε
  obtain ⟨δ', hδ'_pos, hshad⟩ := hf ε' hε'_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_dist_lt_of_compactSpace e.symm.continuous hδ'_pos
  refine ⟨δ, hδ_pos, fun y hy ↦ ?_⟩
  obtain ⟨A, hfin, hle, hA⟩ :=
    hshad (fun i ↦ e.symm (y i)) (pullPseudoOrbit_of_semiconj hconj hδ hy)
  exact ⟨e '' A, hfin.image e, (ncard_image_of_injective A e.injective).trans_le hle,
    pushSetShadows_of_semiconj hconj hε' hA⟩

/-- Equivalence of `Dynamics.HasNShadowing` across a topological conjugacy between compact
pseudometric spaces. -/
theorem hasNShadowing_iff_of_homeomorph_compactSpace {X Y : Type*}
    [PseudoMetricSpace X] [CompactSpace X] [PseudoMetricSpace Y] [CompactSpace Y]
    {N : ℕ} {e : X ≃ₜ Y} {f : X → X} {g : Y → Y} (hconj : Semiconj e f g) :
    HasNShadowing N f ↔ HasNShadowing N g :=
  ⟨fun hf ↦ hf.of_homeomorph_compactSpace hconj, fun hg ↦
    hg.of_homeomorph_compactSpace (e := e.symm) fun y ↦
      e.injective (by rw [e.apply_symm_apply, hconj, e.apply_symm_apply])⟩

/-- Two-sided neighborhood $N$-shadowing transfers across a topological conjugacy between compact
pseudometric spaces. -/
theorem HasTwoSidedNeighborhoodNShadowing.of_homeomorph_compactSpace {X Y : Type*}
    [PseudoMetricSpace X] [CompactSpace X] [PseudoMetricSpace Y] [CompactSpace Y]
    {N : ℕ} {f : X ≃ₜ X} {g : Y ≃ₜ Y} (hf : HasTwoSidedNeighborhoodNShadowing N f)
    {e : X ≃ₜ Y} (hconj : Semiconj e f g) :
    HasTwoSidedNeighborhoodNShadowing N g := by
  rw [hasTwoSidedNeighborhoodNShadowing_iff_pairwise_dist] at hf ⊢
  intro ε hε
  obtain ⟨ε', hε'_pos, hε'⟩ := exists_dist_lt_of_compactSpace e.continuous hε
  obtain ⟨δ', hδ'_pos, hshad⟩ := hf ε' hε'_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_dist_lt_of_compactSpace e.symm.continuous hδ'_pos
  refine ⟨δ, hδ_pos, fun η hη ↦ ?_⟩
  obtain ⟨A, hfin, hle, hpair, hA⟩ := hshad (fun n ↦ e.symm (η n))
    (pullTwoSidedPseudoOrbit_of_semiconj hconj hδ'_pos hδ hη)
  refine ⟨e '' A, hfin.image e, (ncard_image_of_injective A e.injective).trans_le hle, ?_,
    pushTwoSidedSetShadows_of_semiconj hconj hε hε' hA⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  exact hε' a b (hpair a ha b hb)

/-- Equivalence of `Dynamics.HasTwoSidedNeighborhoodNShadowing` across a topological conjugacy
between compact pseudometric spaces. -/
theorem hasTwoSidedNeighborhoodNShadowing_iff_of_homeomorph_compactSpace {X Y : Type*}
    [PseudoMetricSpace X] [CompactSpace X] [PseudoMetricSpace Y] [CompactSpace Y]
    {N : ℕ} {e : X ≃ₜ Y} {f : X ≃ₜ X} {g : Y ≃ₜ Y} (hconj : Semiconj e f g) :
    HasTwoSidedNeighborhoodNShadowing N f ↔ HasTwoSidedNeighborhoodNShadowing N g :=
  ⟨fun hf ↦ hf.of_homeomorph_compactSpace hconj, fun hg ↦
    hg.of_homeomorph_compactSpace (e := e.symm) fun y ↦
      e.injective (by rw [e.apply_symm_apply, hconj, e.apply_symm_apply])⟩

/-- Two-sided $N$-shadowing transfers across a topological conjugacy between compact pseudometric
spaces. -/
theorem HasTwoSidedNShadowing.of_homeomorph_compactSpace {X Y : Type*}
    [PseudoMetricSpace X] [CompactSpace X] [PseudoMetricSpace Y] [CompactSpace Y]
    {N : ℕ} {f : X ≃ₜ X} {g : Y ≃ₜ Y} (hf : HasTwoSidedNShadowing N f)
    {e : X ≃ₜ Y} (hconj : Semiconj e f g) :
    HasTwoSidedNShadowing N g := by
  intro ε hε
  obtain ⟨ε', hε'_pos, hε'⟩ := exists_dist_lt_of_compactSpace e.continuous hε
  obtain ⟨δ', hδ'_pos, hshad⟩ := hf ε' hε'_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_dist_lt_of_compactSpace e.symm.continuous hδ'_pos
  refine ⟨δ, hδ_pos, fun η hη ↦ ?_⟩
  obtain ⟨A, hfin, hle, hA⟩ := hshad (fun n ↦ e.symm (η n))
    (pullTwoSidedPseudoOrbit_of_semiconj hconj hδ'_pos hδ hη)
  exact ⟨e '' A, hfin.image e, (ncard_image_of_injective A e.injective).trans_le hle,
    pushTwoSidedSetShadows_of_semiconj hconj hε hε' hA⟩

/-- Equivalence of `Dynamics.HasTwoSidedNShadowing` across a topological conjugacy between compact
pseudometric spaces. -/
theorem hasTwoSidedNShadowing_iff_of_homeomorph_compactSpace {X Y : Type*}
    [PseudoMetricSpace X] [CompactSpace X] [PseudoMetricSpace Y] [CompactSpace Y]
    {N : ℕ} {e : X ≃ₜ Y} {f : X ≃ₜ X} {g : Y ≃ₜ Y} (hconj : Semiconj e f g) :
    HasTwoSidedNShadowing N f ↔ HasTwoSidedNShadowing N g :=
  ⟨fun hf ↦ hf.of_homeomorph_compactSpace hconj, fun hg ↦
    hg.of_homeomorph_compactSpace (e := e.symm) fun y ↦
      e.injective (by rw [e.apply_symm_apply, hconj, e.apply_symm_apply])⟩

/-- On a compact topological space, any two `MetricSpace` structures inducing the ambient topology
yield identical `Dynamics.HasNeighborhoodNShadowing` predicates. -/
theorem hasNeighborhoodNShadowing_congr_metric {X : Type*} [tX : TopologicalSpace X]
    [CompactSpace X] (m₁ m₂ : MetricSpace X)
    (hm₁ : m₁.toUniformSpace.toTopologicalSpace = tX)
    (hm₂ : m₂.toUniformSpace.toTopologicalSpace = tX) {N : ℕ} {f : X → X} :
    @HasNeighborhoodNShadowing X m₁.toPseudoMetricSpace N f ↔
      @HasNeighborhoodNShadowing X m₂.toPseudoMetricSpace N f :=
  @hasNeighborhoodNShadowing_iff_of_homeomorph_compactSpace X X
    (m₁.replaceTopology hm₁.symm).toPseudoMetricSpace ‹CompactSpace X›
    (m₂.replaceTopology hm₂.symm).toPseudoMetricSpace ‹CompactSpace X›
    N (Homeomorph.refl X) f f (fun _ ↦ rfl)

/-- On a compact topological space, any two `MetricSpace` structures inducing the ambient topology
yield identical `Dynamics.HasNShadowing` predicates. -/
theorem hasNShadowing_congr_metric {X : Type*} [tX : TopologicalSpace X]
    [CompactSpace X] (m₁ m₂ : MetricSpace X)
    (hm₁ : m₁.toUniformSpace.toTopologicalSpace = tX)
    (hm₂ : m₂.toUniformSpace.toTopologicalSpace = tX) {N : ℕ} {f : X → X} :
    @HasNShadowing X m₁.toPseudoMetricSpace N f ↔
      @HasNShadowing X m₂.toPseudoMetricSpace N f :=
  @hasNShadowing_iff_of_homeomorph_compactSpace X X
    (m₁.replaceTopology hm₁.symm).toPseudoMetricSpace ‹CompactSpace X›
    (m₂.replaceTopology hm₂.symm).toPseudoMetricSpace ‹CompactSpace X›
    N (Homeomorph.refl X) f f (fun _ ↦ rfl)

/-- On a compact topological space, any two `MetricSpace` structures inducing the ambient topology
yield identical `Dynamics.HasTwoSidedNeighborhoodNShadowing` predicates for any self-homeomorphism
$f : X \simeq_t X$. -/
theorem hasTwoSidedNeighborhoodNShadowing_congr_metric {X : Type*} [tX : TopologicalSpace X]
    [CompactSpace X] (m₁ m₂ : MetricSpace X)
    (hm₁ : m₁.toUniformSpace.toTopologicalSpace = tX)
    (hm₂ : m₂.toUniformSpace.toTopologicalSpace = tX) {N : ℕ} {f : X ≃ₜ X} :
    @HasTwoSidedNeighborhoodNShadowing X
      (m₁.replaceTopology hm₁.symm).toPseudoMetricSpace N f ↔
    @HasTwoSidedNeighborhoodNShadowing X
      (m₂.replaceTopology hm₂.symm).toPseudoMetricSpace N f :=
  @hasTwoSidedNeighborhoodNShadowing_iff_of_homeomorph_compactSpace X X
    (m₁.replaceTopology hm₁.symm).toPseudoMetricSpace ‹CompactSpace X›
    (m₂.replaceTopology hm₂.symm).toPseudoMetricSpace ‹CompactSpace X›
    N (Homeomorph.refl X) f f (fun _ ↦ rfl)

/-- On a compact topological space, any two `MetricSpace` structures inducing the ambient topology
yield identical `Dynamics.HasTwoSidedNShadowing` predicates for any self-homeomorphism
$f : X \simeq_t X$. -/
theorem hasTwoSidedNShadowing_congr_metric {X : Type*} [tX : TopologicalSpace X]
    [CompactSpace X] (m₁ m₂ : MetricSpace X)
    (hm₁ : m₁.toUniformSpace.toTopologicalSpace = tX)
    (hm₂ : m₂.toUniformSpace.toTopologicalSpace = tX) {N : ℕ} {f : X ≃ₜ X} :
    @HasTwoSidedNShadowing X
      (m₁.replaceTopology hm₁.symm).toPseudoMetricSpace N f ↔
    @HasTwoSidedNShadowing X
      (m₂.replaceTopology hm₂.symm).toPseudoMetricSpace N f :=
  @hasTwoSidedNShadowing_iff_of_homeomorph_compactSpace X X
    (m₁.replaceTopology hm₁.symm).toPseudoMetricSpace ‹CompactSpace X›
    (m₂.replaceTopology hm₂.symm).toPseudoMetricSpace ‹CompactSpace X›
    N (Homeomorph.refl X) f f (fun _ ↦ rfl)

end SetShadowingConjugacy

/-! ### 2. Synchronized / orbit-aligned specification -/

section OrbitSpecification

variable {X : Type*} [PseudoMetricSpace X]

/-- Synchronized (orbit-aligned) specification property for $f : X \to X$ on a pseudometric space,
aliasing canonical `_root_.Dynamics.HasOrbitSpecification` from
`PaperLib.Dynamics.OmegaChaos.InfiniteSpecification`. -/
abbrev HasOrbitSpecification (f : X → X) : Prop := PaperLib.Dynamics.HasOrbitSpecification f

/-- Equivalence of `Dynamics.HasOrbitSpecification` (canonical `0 < s`) with the $2 \le s$
formulation in Section 2 of Meddaugh and Stephens (`arXiv:2509.04312v1`). -/
theorem hasOrbitSpecification_iff_two_le {f : X → X} :
    HasOrbitSpecification f ↔
      ∀ ε > 0, ∃ M > 0, ∀ (s : ℕ), 2 ≤ s → ∀ (y : Fin s → X) (j k : Fin s → ℕ),
        (∀ m : Fin s, j m ≤ k m) →
        (∀ (m : ℕ) (hm : m + 1 < s),
          k ⟨m, Nat.lt_of_succ_lt hm⟩ < j ⟨m + 1, hm⟩ ∧
          k ⟨m, Nat.lt_of_succ_lt hm⟩ + M ≤ j ⟨m + 1, hm⟩) →
        ∃ x : X, ∀ (m : Fin s) (i : ℕ), j m ≤ i → i ≤ k m →
          dist (f^[i] x) (f^[i] (y m)) < ε := by
  dsimp only [HasOrbitSpecification]
  rw [PaperLib.Dynamics.hasOrbitSpecification_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨M, hM_pos, hM⟩ := h ε hε
    exact ⟨M, hM_pos, fun s hs ↦ hM s (by omega)⟩
  · obtain ⟨M, hM_pos, hM⟩ := h ε hε
    refine ⟨M, hM_pos, fun s hs y j k hjk hgap ↦ ?_⟩
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hs) with rfl | hs2
    · refine ⟨y 0, fun m i _ _ ↦ ?_⟩
      simpa only [Fin.eq_zero m, dist_self] using hε
    · exact hM s hs2 y j k hjk hgap

/-- Equivalence of `Dynamics.HasOrbitSpecification` with the formulation allowing $1 \le s$ (for
$s = 1$, $x = y_0$ tracks $y_0$ with zero error). -/
theorem hasOrbitSpecification_iff_one_le {f : X → X} :
    HasOrbitSpecification f ↔
      ∀ ε > 0, ∃ M > 0, ∀ (s : ℕ), 1 ≤ s → ∀ (y : Fin s → X) (j k : Fin s → ℕ),
        (∀ m : Fin s, j m ≤ k m) →
        (∀ (m : ℕ) (hm : m + 1 < s),
          k ⟨m, Nat.lt_of_succ_lt hm⟩ < j ⟨m + 1, hm⟩ ∧
          k ⟨m, Nat.lt_of_succ_lt hm⟩ + M ≤ j ⟨m + 1, hm⟩) →
        ∃ x : X, ∀ (m : Fin s) (i : ℕ), j m ≤ i → i ≤ k m →
          dist (f^[i] x) (f^[i] (y m)) < ε := by
  simpa only [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero] using
    PaperLib.Dynamics.hasOrbitSpecification_iff

/-- Every map satisfying `Dynamics.HasSpecification` satisfies `Dynamics.HasOrbitSpecification`
(replacing each $y_m$ by $f^{[j_m]}(y_m)$). -/
theorem HasSpecification.hasOrbitSpecification {f : X → X} (hf : HasSpecification f) :
    HasOrbitSpecification f :=
  PaperLib.Dynamics.HasSpecification.hasOrbitSpecification hf

/-- For a surjective map $f : X \to X$, `Dynamics.HasOrbitSpecification f` implies
`Dynamics.HasSpecification f`. -/
theorem HasOrbitSpecification.hasSpecification_of_surjective {f : X → X}
    (hf : HasOrbitSpecification f) (hsurj : Surjective f) : HasSpecification f :=
  PaperLib.Dynamics.HasOrbitSpecification.hasSpecification hf hsurj

/-- For a surjective map $f : X \to X$, `Dynamics.HasOrbitSpecification f` is equivalent to
`Dynamics.HasSpecification f`. -/
theorem hasOrbitSpecification_iff_hasSpecification_of_surjective {f : X → X}
    (hsurj : Surjective f) :
    HasOrbitSpecification f ↔ HasSpecification f :=
  PaperLib.Dynamics.hasOrbitSpecification_iff_hasSpecification hsurj

/-- Every surjective map $f : X \to X$ on a pseudometric space satisfying
`Dynamics.HasOrbitSpecification` is topologically mixing. -/
theorem HasOrbitSpecification.isTopologicallyMixing_of_surjective {f : X → X}
    (hf : HasOrbitSpecification f) (hsurj : Surjective f) :
    IsTopologicallyMixing f := by
  rw [isTopologicallyMixing_iff]
  intro U V hU ⟨u, hu⟩ hV ⟨v, hv⟩
  obtain ⟨ε₁, hε₁, hballU⟩ := Metric.isOpen_iff.mp hU u hu
  obtain ⟨ε₂, hε₂, hballV⟩ := Metric.isOpen_iff.mp hV v hv
  obtain ⟨M, hM_pos, hM⟩ :=
    (PaperLib.Dynamics.hasOrbitSpecification_iff.mp hf) (min ε₁ ε₂) (lt_min hε₁ hε₂)
  refine ⟨M, fun n hn ↦ ?_⟩
  obtain ⟨y₁, hy₁⟩ := (hsurj.iterate n) v
  let y : Fin 2 → X := fun m ↦ if m.1 = 0 then u else y₁
  let j : Fin 2 → ℕ := fun m ↦ if m.1 = 0 then 0 else n
  obtain ⟨x, hx⟩ := hM 2 (by omega) y j j (fun _ ↦ le_rfl)
    (fun m hm ↦ by
      obtain rfl : m = 0 := by omega
      refine ⟨?_, ?_⟩ <;> { simp only [j, zero_add, one_ne_zero, ↓reduceIte]; omega })
  have hxU : x ∈ U := hballU <| by
    have h0 := hx 0 0 le_rfl le_rfl
    simpa only [Function.iterate_zero_apply, y, Fin.val_zero, ↓reduceIte, Metric.mem_ball] using
      h0.trans_le (min_le_left ε₁ ε₂)
  have hfxV : f^[n] x ∈ V := hballV <| by
    have h1 := hx 1 n le_rfl le_rfl
    simpa only [y, Fin.val_one, one_ne_zero, ↓reduceIte, hy₁, Metric.mem_ball] using
      h1.trans_le (min_le_right ε₁ ε₂)
  exact ⟨f^[n] x, mem_image_of_mem _ hxU, hfxV⟩

end OrbitSpecification

/-! ### 3. Weak mixing, Furstenberg return-time intersection, and dense small periodic sets -/

section WeakMixingAndPeriodicSets

variable {X : Type*} [TopologicalSpace X]

omit [TopologicalSpace X] in
private lemma prodMap_iterate_apply_self (f : X → X) (n : ℕ) (p : X × X) :
    (Prod.map f f)^[n] p = (f^[n] p.1, f^[n] p.2) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, ih]; rfl

/-- Four-open-set characterization of `Dynamics.IsTopologicallyWeaklyMixing` on any topological
space. -/
theorem isTopologicallyWeaklyMixing_iff_four_open {f : X → X} :
    IsTopologicallyWeaklyMixing f ↔
      ∀ U₁ U₂ V₁ V₂ : Set X, IsOpen U₁ → U₁.Nonempty → IsOpen U₂ → U₂.Nonempty →
        IsOpen V₁ → V₁.Nonempty → IsOpen V₂ → V₂.Nonempty →
        ∃ n : ℕ, (f^[n] '' U₁ ∩ V₁).Nonempty ∧ (f^[n] '' U₂ ∩ V₂).Nonempty := by
  rw [isTopologicallyWeaklyMixing_iff, isTopologicallyTransitive_iff]
  refine ⟨fun h U₁ U₂ V₁ V₂ hU₁ hU₁ne hU₂ hU₂ne hV₁ hV₁ne hV₂ hV₂ne ↦ ?_,
    fun h W₁ W₂ hW₁ ⟨⟨x₁, x₂⟩, hx⟩ hW₂ ⟨⟨z₁, z₂⟩, hz⟩ ↦ ?_⟩
  · obtain ⟨n, ⟨y₁, y₂⟩, ⟨⟨a₁, a₂⟩, ⟨ha₁, ha₂⟩, heq⟩, hy₁, hy₂⟩ :=
      h (U₁ ×ˢ U₂) (V₁ ×ˢ V₂) (hU₁.prod hU₂) (hU₁ne.prod hU₂ne) (hV₁.prod hV₂) (hV₁ne.prod hV₂ne)
    rw [prodMap_iterate_apply_self, Prod.mk.injEq] at heq
    exact ⟨n, ⟨y₁, ⟨a₁, ha₁, heq.1⟩, hy₁⟩, ⟨y₂, ⟨a₂, ha₂, heq.2⟩, hy₂⟩⟩
  · obtain ⟨U₁, U₂, hU₁, hU₂, hx₁, hx₂, hsubU⟩ := isOpen_prod_iff.mp hW₁ x₁ x₂ hx
    obtain ⟨V₁, V₂, hV₁, hV₂, hz₁, hz₂, hsubV⟩ := isOpen_prod_iff.mp hW₂ z₁ z₂ hz
    obtain ⟨n, ⟨y₁, ⟨a₁, ha₁, heq₁⟩, hy₁⟩, ⟨y₂, ⟨a₂, ha₂, heq₂⟩, hy₂⟩⟩ :=
      h U₁ U₂ V₁ V₂ hU₁ ⟨x₁, hx₁⟩ hU₂ ⟨x₂, hx₂⟩ hV₁ ⟨z₁, hz₁⟩ hV₂ ⟨z₂, hz₂⟩
    refine ⟨n, (y₁, y₂), ⟨(a₁, a₂), hsubU ⟨ha₁, ha₂⟩, ?_⟩, hsubV ⟨hy₁, hy₂⟩⟩
    rw [prodMap_iterate_apply_self, heq₁, heq₂]

/-- On a Hausdorff space, any continuous topologically transitive map hits every nonempty open
target set from every nonempty open source set at a strictly positive iterate $n > 0$. -/
theorem IsTopologicallyTransitive.exists_pos_inter_nonempty [T2Space X] {f : X → X}
    (htr : IsTopologicallyTransitive f) (hf : Continuous f) {U V : Set X}
    (hU : IsOpen U) (hUne : U.Nonempty) (hV : IsOpen V) (hVne : V.Nonempty) :
    ∃ n > 0, (f^[n] '' U ∩ V).Nonempty := by
  by_cases hsub : Subsingleton X
  · rcases hUne with ⟨u, hu⟩
    rcases hVne with ⟨v, hv⟩
    exact ⟨1, Nat.zero_lt_one, v, ⟨u, hu, Subsingleton.elim _ _⟩, hv⟩
  · rw [not_subsingleton_iff_nontrivial] at hsub
    by_cases hpair : ∃ u ∈ U, ∃ v ∈ V, u ≠ v
    · obtain ⟨u, hu, v, hv, huv⟩ := hpair
      obtain ⟨O₁, O₂, hO₁, hO₂, huO₁, hvO₂, hdisj⟩ := t2_separation huv
      let U' : Set X := U ∩ O₁
      let V' : Set X := V ∩ O₂
      have hdisj' : Disjoint U' V' := hdisj.mono inter_subset_right inter_subset_right
      obtain ⟨n, y, ⟨x, hxU', hfx⟩, hyV'⟩ := isTopologicallyTransitive_iff.mp htr U' V'
        (hU.inter hO₁) ⟨u, hu, huO₁⟩ (hV.inter hO₂) ⟨v, hv, hvO₂⟩
      have hn : 0 < n := by
        by_contra hn0
        obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn0
        exact hdisj'.le_bot ⟨hfx ▸ hxU', hyV'⟩
      exact ⟨n, hn, y, ⟨x, hxU'.1, hfx⟩, hyV'.1⟩
    · push Not at hpair
      rcases hUne with ⟨u, hu⟩
      rcases hVne with ⟨v, hv⟩
      obtain rfl : u = v := hpair u hu v hv
      have hU_eq : U = {u} := eq_singleton_iff_unique_mem.mpr ⟨hu, fun x hx ↦ hpair x hx u hv⟩
      have hu_open : IsOpen ({u} : Set X) := hU_eq ▸ hU
      obtain ⟨w, hwu⟩ := exists_ne u
      let Ow : Set X := ({u} : Set X)ᶜ
      have hOw_open : IsOpen Ow := isClosed_singleton.isOpen_compl
      obtain ⟨m, _, ⟨y, hyOw, rfl⟩, hfy_u⟩ := isTopologicallyTransitive_iff.mp htr Ow {u}
        hOw_open ⟨w, hwu⟩ hu_open ⟨u, rfl⟩
      rw [mem_singleton_iff] at hfy_u
      have hm_pos : 0 < m := by
        by_contra hm0
        obtain rfl : m = 0 := Nat.eq_zero_of_not_pos hm0
        exact hyOw hfy_u
      let W : Set X := Ow ∩ f^[m] ⁻¹' {u}
      have hW_open : IsOpen W := hOw_open.inter (hu_open.preimage (hf.iterate m))
      have hW_ne : W.Nonempty := ⟨y, hyOw, hfy_u⟩
      obtain ⟨k, _, ⟨p, hp, rfl⟩, hqW⟩ := isTopologicallyTransitive_iff.mp htr {u} W
        hu_open ⟨u, rfl⟩ hW_open hW_ne
      rw [mem_singleton_iff] at hp
      subst hp
      have hmu : f^[m + k] p = p := by
        rw [Function.iterate_add_apply]
        exact mem_singleton_iff.mp hqW.2
      exact ⟨m + k, by omega, p, ⟨p, hu, hmu⟩, hv⟩

/-- On a Hausdorff space, topological transitivity of a continuous map $f : X \to X$ is equivalent
to hitting every nonempty open target set from every nonempty open source set at a strictly positive
iterate $n > 0$. -/
theorem isTopologicallyTransitive_iff_exists_pos_of_continuous [T2Space X] {f : X → X}
    (hf : Continuous f) :
    IsTopologicallyTransitive f ↔
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ n > 0, (f^[n] '' U ∩ V).Nonempty :=
  ⟨fun htr _ _ hU hUne hV hVne ↦
    IsTopologicallyTransitive.exists_pos_inter_nonempty htr hf hU hUne hV hVne,
    fun h ↦ isTopologicallyTransitive_iff.mpr fun U V hU hUne hV hVne ↦
      let ⟨n, _, hn⟩ := h U V hU hUne hV hVne; ⟨n, hn⟩⟩

/-- On a Hausdorff space, a continuous map $f : X \to X$ is topologically weakly mixing if and only
if for all nonempty open sets $U_1, U_2, V_1, V_2 \subseteq X$ there exists $n > 0$ with
$(f^{[n]}(U_1) \cap V_1) \neq \emptyset$ and $(f^{[n]}(U_2) \cap V_2) \neq \emptyset$. -/
theorem isTopologicallyWeaklyMixing_iff_four_open_pos [T2Space X] {f : X → X}
    (hf : Continuous f) :
    IsTopologicallyWeaklyMixing f ↔
      ∀ U₁ U₂ V₁ V₂ : Set X, IsOpen U₁ → U₁.Nonempty → IsOpen U₂ → U₂.Nonempty →
        IsOpen V₁ → V₁.Nonempty → IsOpen V₂ → V₂.Nonempty →
        ∃ n > 0, (f^[n] '' U₁ ∩ V₁).Nonempty ∧ (f^[n] '' U₂ ∩ V₂).Nonempty := by
  refine ⟨fun hwm U₁ U₂ V₁ V₂ hU₁ hU₁ne hU₂ hU₂ne hV₁ hV₁ne hV₂ hV₂ne ↦ ?_,
    fun h ↦ isTopologicallyWeaklyMixing_iff_four_open.mpr
      fun U₁ U₂ V₁ V₂ hU₁ hU₁ne hU₂ hU₂ne hV₁ hV₁ne hV₂ hV₂ne ↦
        let ⟨n, _, hn⟩ := h U₁ U₂ V₁ V₂ hU₁ hU₁ne hU₂ hU₂ne hV₁ hV₁ne hV₂ hV₂ne; ⟨n, hn⟩⟩
  have htr : IsTopologicallyTransitive (Prod.map f f) := isTopologicallyWeaklyMixing_iff.mp hwm
  obtain ⟨n, hn, ⟨y₁, y₂⟩, ⟨⟨a₁, a₂⟩, ⟨ha₁, ha₂⟩, heq⟩, hy₁, hy₂⟩ :=
    IsTopologicallyTransitive.exists_pos_inter_nonempty htr (hf.prodMap hf)
      (hU₁.prod hU₂) (hU₁ne.prod hU₂ne) (hV₁.prod hV₂) (hV₁ne.prod hV₂ne)
  rw [prodMap_iterate_apply_self, Prod.mk.injEq] at heq
  exact ⟨n, hn, ⟨y₁, ⟨a₁, ha₁, heq.1⟩, hy₁⟩, ⟨y₂, ⟨a₂, ha₂, heq.2⟩, hy₂⟩⟩

/-- Furstenberg's return-time reduction for a continuous topologically weakly mixing map: for any
nonempty open sets $U_1, V_1, U_2, V_2 \subseteq X$, there exist nonempty open sets
$U_3, V_3 \subseteq X$ whose hitting times are contained in the intersection of the hitting times of
$(U_1, V_1)$ and $(U_2, V_2)$. -/
theorem IsTopologicallyWeaklyMixing.exists_open_inter_nonempty_imp {f : X → X}
    (hwm : IsTopologicallyWeaklyMixing f) (hf : Continuous f)
    {U₁ V₁ U₂ V₂ : Set X} (hU₁ : IsOpen U₁) (hU₁ne : U₁.Nonempty)
    (hV₁ : IsOpen V₁) (hV₁ne : V₁.Nonempty) (hU₂ : IsOpen U₂) (hU₂ne : U₂.Nonempty)
    (hV₂ : IsOpen V₂) (hV₂ne : V₂.Nonempty) :
    ∃ U₃ V₃ : Set X, IsOpen U₃ ∧ U₃.Nonempty ∧ IsOpen V₃ ∧ V₃.Nonempty ∧
      ∀ m : ℕ, (f^[m] '' U₃ ∩ V₃).Nonempty →
        (f^[m] '' U₁ ∩ V₁).Nonempty ∧ (f^[m] '' U₂ ∩ V₂).Nonempty := by
  obtain ⟨k, ⟨_, ⟨x, hxU₁, rfl⟩, hxU₂⟩, ⟨_, ⟨y, hyV₁, rfl⟩, hyV₂⟩⟩ :=
    isTopologicallyWeaklyMixing_iff_four_open.mp hwm U₁ V₁ U₂ V₂
      hU₁ hU₁ne hV₁ hV₁ne hU₂ hU₂ne hV₂ hV₂ne
  refine ⟨U₁ ∩ f^[k] ⁻¹' U₂, V₁ ∩ f^[k] ⁻¹' V₂,
    hU₁.inter (hU₂.preimage (hf.iterate k)), ⟨x, hxU₁, hxU₂⟩,
    hV₁.inter (hV₂.preimage (hf.iterate k)), ⟨y, hyV₁, hyV₂⟩, fun m hm ↦ ?_⟩
  rcases hm with ⟨_, ⟨z, ⟨hzU₁, hzkU₂⟩, rfl⟩, hfmzV₁, hfkfmzV₂⟩
  refine ⟨⟨f^[m] z, mem_image_of_mem _ hzU₁, hfmzV₁⟩, ⟨f^[m] (f^[k] z), ?_, ?_⟩⟩
  · exact mem_image_of_mem _ hzkU₂
  · rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]
    exact hfkfmzV₂

/-- Finite-family Furstenberg return-time reduction: for $r > 0$ pairs of nonempty open subsets
$(U_j, V_j)$, a continuous topologically weakly mixing map admits a single pair of nonempty open
subsets $(U_0, V_0)$ whose hitting times simultaneously hit every $(U_j, V_j)$. -/
theorem IsTopologicallyWeaklyMixing.exists_open_forall_fin_inter_nonempty_imp {f : X → X}
    (hwm : IsTopologicallyWeaklyMixing f) (hf : Continuous f) {r : ℕ} (hr : 0 < r)
    (U V : Fin r → Set X) (hU : ∀ j, IsOpen (U j)) (hUne : ∀ j, (U j).Nonempty)
    (hV : ∀ j, IsOpen (V j)) (hVne : ∀ j, (V j).Nonempty) :
    ∃ U₀ V₀ : Set X, IsOpen U₀ ∧ U₀.Nonempty ∧ IsOpen V₀ ∧ V₀.Nonempty ∧
      ∀ m : ℕ, (f^[m] '' U₀ ∩ V₀).Nonempty → ∀ j : Fin r, (f^[m] '' (U j) ∩ V j).Nonempty := by
  induction r with
  | zero => exact absurd hr (lt_irrefl 0)
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · refine ⟨U 0, V 0, hU 0, hUne 0, hV 0, hVne 0, fun m hm j ↦ ?_⟩
      simpa only [Fin.eq_zero j] using hm
    · obtain ⟨U', V', hU', hU'ne, hV', hV'ne, himp⟩ := ih hr_pos
        (fun j ↦ U j.castSucc) (fun j ↦ V j.castSucc)
        (fun j ↦ hU j.castSucc) (fun j ↦ hUne j.castSucc)
        (fun j ↦ hV j.castSucc) (fun j ↦ hVne j.castSucc)
      obtain ⟨U₀, V₀, hU₀, hU₀ne, hV₀, hV₀ne, hstep⟩ :=
        IsTopologicallyWeaklyMixing.exists_open_inter_nonempty_imp hwm hf
          hU' hU'ne hV' hV'ne (hU (Fin.last r)) (hUne (Fin.last r))
          (hV (Fin.last r)) (hVne (Fin.last r))
      refine ⟨U₀, V₀, hU₀, hU₀ne, hV₀, hV₀ne, fun m hm ↦ Fin.lastCases ?_ ?_⟩
      · exact (hstep m hm).2
      · exact fun j ↦ himp m (hstep m hm).1 j

/-- On a Hausdorff space, a continuous topologically weakly mixing map simultaneously hits any
finite collection of $r$ pairs of nonempty open subsets at a common strictly positive iterate
$m > 0$. -/
theorem IsTopologicallyWeaklyMixing.exists_pos_forall_fin_inter_nonempty [T2Space X] {f : X → X}
    (hwm : IsTopologicallyWeaklyMixing f) (hf : Continuous f) {r : ℕ}
    (U V : Fin r → Set X) (hU : ∀ j, IsOpen (U j)) (hUne : ∀ j, (U j).Nonempty)
    (hV : ∀ j, IsOpen (V j)) (hVne : ∀ j, (V j).Nonempty) :
    ∃ m > 0, ∀ j : Fin r, (f^[m] '' (U j) ∩ V j).Nonempty := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨1, Nat.zero_lt_one, fun j ↦ Fin.elim0 j⟩
  · obtain ⟨U₀, V₀, hU₀, hU₀ne, hV₀, hV₀ne, himp⟩ :=
      IsTopologicallyWeaklyMixing.exists_open_forall_fin_inter_nonempty_imp
        hwm hf hr U V hU hUne hV hVne
    obtain ⟨m, hm_pos, hm⟩ :=
      IsTopologicallyTransitive.exists_pos_inter_nonempty
        (IsTopologicallyWeaklyMixing.isTopologicallyTransitive hwm) hf hU₀ hU₀ne hV₀ hV₀ne
    exact ⟨m, hm_pos, himp m hm⟩

/-- On a Hausdorff space, every iterate preimage $f^{[j]\,-1}(W)$ of a nonempty open set $W$ under
a continuous topologically transitive map $f : X \to X$ is nonempty. -/
theorem IsTopologicallyTransitive.preimage_iterate_nonempty [T2Space X] {f : X → X}
    (htr : IsTopologicallyTransitive f) (hf : Continuous f) {W : Set X}
    (hW : IsOpen W) (hWne : W.Nonempty) (j : ℕ) :
    (f^[j] ⁻¹' W).Nonempty := by
  induction j with
  | zero => exact hWne
  | succ j ih =>
    have hopen : IsOpen (f^[j] ⁻¹' W) := hW.preimage (hf.iterate j)
    obtain ⟨k, hk_pos, _, ⟨x, _, rfl⟩, hx⟩ :=
      IsTopologicallyTransitive.exists_pos_inter_nonempty htr hf hopen ih hopen ih
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk_pos).symm
    rw [hk_eq, Function.iterate_succ_apply'] at hx
    refine ⟨f^[k - 1] x, ?_⟩
    rw [Function.iterate_succ, preimage_comp]
    exact hx

/-- On a Hausdorff space, every iterate preimage $f^{[j]\,-1}(W)$ of a nonempty open set $W$ under
a continuous topologically weakly mixing map $f : X \to X$ is nonempty. -/
theorem IsTopologicallyWeaklyMixing.preimage_iterate_nonempty [T2Space X] {f : X → X}
    (hwm : IsTopologicallyWeaklyMixing f) (hf : Continuous f) {W : Set X}
    (hW : IsOpen W) (hWne : W.Nonempty) (j : ℕ) :
    (f^[j] ⁻¹' W).Nonempty :=
  IsTopologicallyTransitive.preimage_iterate_nonempty
    (IsTopologicallyWeaklyMixing.isTopologicallyTransitive hwm) hf hW hWne j

/-- Consecutive-window hitting property for continuous topologically weakly mixing maps on Hausdorff
spaces: for any nonempty open sets $U, V \subseteq X$ and any $n \in \mathbb{N}$, there exists
$m > 0$ such that for every $j < n$ there is $z \in U$ with $f^{[m + j]}(z) \in V$. -/
theorem IsTopologicallyWeaklyMixing.exists_nat_forall_lt_inter_nonempty [T2Space X] {f : X → X}
    (hwm : IsTopologicallyWeaklyMixing f) (hf : Continuous f) {U V : Set X}
    (hU : IsOpen U) (hUne : U.Nonempty) (hV : IsOpen V) (hVne : V.Nonempty) (n : ℕ) :
    ∃ m > 0, ∀ j < n, ∃ z ∈ U, f^[m + j] z ∈ V := by
  obtain ⟨m, hm_pos, hm⟩ :=
    IsTopologicallyWeaklyMixing.exists_pos_forall_fin_inter_nonempty hwm hf
      (fun _ : Fin n ↦ U) (fun j : Fin n ↦ f^[j.1] ⁻¹' V)
      (fun _ ↦ hU) (fun _ ↦ hUne)
      (fun j ↦ hV.preimage (hf.iterate j.1))
      (fun j ↦ IsTopologicallyWeaklyMixing.preimage_iterate_nonempty hwm hf hV hVne j.1)
  refine ⟨m, hm_pos, fun j hj ↦ ?_⟩
  obtain ⟨_, ⟨z, hzU, rfl⟩, hzV⟩ := hm ⟨j, hj⟩
  refine ⟨z, hzU, ?_⟩
  change f^[j] (f^[m] z) ∈ V at hzV
  rwa [← Function.iterate_add_apply, add_comm] at hzV

/-- A discrete dynamical system $f : X \to X$ on a topological space has dense small periodic sets
if every nonempty open subset $U \subseteq X$ contains a nonempty compact subset $A \subseteq U$
satisfying $f^{[n]}(A) = A$ for some $n > 0$. -/
def HasDenseSmallPeriodicSets (f : X → X) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty →
    ∃ A : Set X, A.Nonempty ∧ IsCompact A ∧ A ⊆ U ∧ ∃ n > 0, f^[n] '' A = A

lemma hasDenseSmallPeriodicSets_def (f : X → X) :
    HasDenseSmallPeriodicSets f = (∀ U : Set X, IsOpen U → U.Nonempty →
      ∃ A : Set X, A.Nonempty ∧ IsCompact A ∧ A ⊆ U ∧ ∃ n > 0, f^[n] '' A = A) := rfl

@[simp, grind =]
lemma hasDenseSmallPeriodicSets_iff {f : X → X} :
    HasDenseSmallPeriodicSets f ↔ ∀ U : Set X, IsOpen U → U.Nonempty →
      ∃ A : Set X, A.Nonempty ∧ IsCompact A ∧ A ⊆ U ∧ ∃ n > 0, f^[n] '' A = A := Iff.rfl

/-- Any map whose periodic points are dense in $X$ has dense small periodic sets (witnessed by
singleton periodic points). -/
theorem HasDenseSmallPeriodicSets.of_dense_periodicPts {f : X → X}
    (hd : Dense (Function.periodicPts f)) : HasDenseSmallPeriodicSets f := by
  intro U hU hUne
  obtain ⟨x, hxU, hxper⟩ := hd.inter_open_nonempty U hU hUne
  obtain ⟨n, hn, hnx⟩ := Function.mem_periodicPts.mp hxper
  exact ⟨{x}, singleton_nonempty x, isCompact_singleton, singleton_subset_iff.mpr hxU,
    n, hn, by rw [image_singleton, hnx.eq]⟩

end WeakMixingAndPeriodicSets

end Papers.arxiv_2509_04312.Dynamics
