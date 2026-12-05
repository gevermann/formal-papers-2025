module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Francis Peters, Tane Vergili, Fatih
   Ucan, Divagar Vakeesan, "Indefinite Descriptive Proximities Inherent in Dynamical Systems. An
   Axiomatic Approach", arXiv:2501.02585, https://arxiv.org/abs/2501.02585v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (formalization adaptations licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2501_02585/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.MetricSpace.Closeds

/-!
# Descriptive Proximity Spaces, Descriptive Hausdorff Topology, and Indefinite Proximities

This module formalizes Section 2 (*Preliminaries*) of Peters, Vergili, Ucan, and Vakeesan
(`arXiv:2501.02585v1`, `arxivdynamic.tex`, lines 229–397):

- Probe maps $\Phi : X \to \mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`), complete descriptions
  $\Phi(A) = \Phi '' A$, descriptive distance $d^\Phi(A, B)$, and the Čech-type descriptive
  proximity relation $\delta_\Phi$.
- The concrete two-dimensional torus model (`TorusSurface := UnitAddCircle × UnitAddCircle`) with
  five pairwise disjoint nonempty rectangular panels $A, B, C, E, H$ and visible-spectrum
  wavelength probe verifying all eight proximity and non-proximity relations of Example 1.
- Analysis of Axioms 1 and 2 on finite-description cardinality and pairwise descriptive distance,
  including machine-checked counterexamples refuting the literal subtraction identity
  $d^\Phi(A, B) = |\Phi(A)| - |\Phi(B)|$ alongside sharp reverse-triangle and constant-description
  formulas.
- Descriptive Hausdorff distance $d_H^\Phi(A, B) = d_H(\Phi(A), \Phi(B))$, the minimax identity on
  nonempty compact subsets of $\mathbb{R}^m$, comparison between $d^\Phi$ and $d_H^\Phi$, the
  induced pseudometric/metric and descriptive Hausdorff topological spaces on $\mathcal{K}_\Phi$,
  $\mathcal{K}_\Phi^+$, and `CompactCompleteDescriptions`, and fundamental existence of
  $\tau_H^\Phi$.
- Indefinite descriptive distance $d^{\lim\Phi}$, asymptotic squeeze convergence as
  $d_H^\Phi(A, B) \to 0$, sequential probe families `IndefiniteProbeFamily`, and the Saturn-ring
  evolving-probe example separating stagewise proximity from asymptotic indefinite proximity.

## Main declarations

- `Papers.arxiv_2501_02585.completeDescription`,
  `Papers.arxiv_2501_02585.descriptiveDist`,
  `Papers.arxiv_2501_02585.DescriptivelyProximal`,
  `Papers.arxiv_2501_02585.DescriptiveProximitySpace`
- `Papers.arxiv_2501_02585.TorusSurface`,
  `Papers.arxiv_2501_02585.torusPanels_descriptiveProximity`
- `Papers.arxiv_2501_02585.completeDescription_ncard_pos_of_finite`,
  `Papers.arxiv_2501_02585.not_descriptiveDist_eq_ncard_sub`,
  `Papers.arxiv_2501_02585.not_descriptiveDist_singleton_eq_norm_sub`
- `Papers.arxiv_2501_02585.hausdorffDist_nonemptyCompacts_eq_max_sSup`,
  `Papers.arxiv_2501_02585.descriptiveHausdorffDist`,
  `Papers.arxiv_2501_02585.CompactDescribedSet`,
  `Papers.arxiv_2501_02585.NonemptyCompactDescribedSet`,
  `Papers.arxiv_2501_02585.CompactCompleteDescriptions`,
  `Papers.arxiv_2501_02585.descriptiveHausdorffTopology_fundamental`
- `Papers.arxiv_2501_02585.tendsto_descriptiveDist_zero_of_descriptiveHausdorffDist_zero`,
  `Papers.arxiv_2501_02585.IndefiniteProbeFamily`,
  `Papers.arxiv_2501_02585.indefiniteDescriptiveDist`,
  `Papers.arxiv_2501_02585.IndefinitelyDescriptivelyNear`,
  `Papers.arxiv_2501_02585.saturnRingPanels_indefinitelyNear_not_stagewise`

## Source correspondence

- `arxivdynamic.tex:232-238`: `completeDescription`, `completeDescription_inter_nonempty_iff`
- `arxivdynamic.tex:240-250`: `descriptiveDist`, `DescriptivelyProximal`
- `arxivdynamic.tex:260-277` (Example 1): `TorusSurface`, `torusPanelA`..`torusPanelH`,
  `torusWavelengthProbe`, `torusPanels_descriptiveProximity`
- `arxivdynamic.tex:287-290`:
  `completeDescription_ncard_pos_of_finite`, `exists_nonempty_infinite_completeDescription`
- `arxivdynamic.tex:293-300`: `exists_nonneg_descriptiveDist`,
  `not_descriptiveDist_eq_ncard_sub`, `not_descriptiveDist_singleton_eq_norm_sub`,
  `abs_norm_sub_le_descriptiveDist_singleton`
- `arxivdynamic.tex:303-307`: `DescriptiveProximitySpace`
- `arxivdynamic.tex:310-316`:
  `hausdorffDist_nonemptyCompacts_eq_max_sSup`
- `arxivdynamic.tex:321-327`: `descriptiveHausdorffDist`,
  `descriptiveHausdorffEDist`
- `arxivdynamic.tex:332-339` (Remark 2): `descriptiveDist_le_descriptiveHausdorffDist`,
  `descriptiveDist_eq_descriptiveHausdorffDist_of_singleton_desc`,
  `exists_compact_descriptiveDist_ne_descriptiveHausdorffDist`
- `arxivdynamic.tex:343-370`:
  `CompactDescribedSet`, `NonemptyCompactDescribedSet`, `CompactCompleteDescriptions`,
  `DescriptiveHausdorffTopologyAxioms`, `descriptiveHausdorffTopology_fundamental`
- `arxivdynamic.tex:380-397` (`\label{def:dlim}`, Example 2):
  `tendsto_descriptiveDist_zero_of_descriptiveHausdorffDist_zero`, `IndefiniteProbeFamily`,
  `indefiniteDescriptiveDist`, `IndefinitelyDescriptivelyNear`,
  `saturnRingPanels_indefinitelyNear_not_stagewise`

## Formalization Notes

1. In `arxivdynamic.tex:296`, the parenthetical formula
   $|\Phi(A)| - |\Phi(B)| = r = d^\Phi(A, B) \ge 0$ does not hold under either cardinality or
   Euclidean-norm readings of $|\cdot|$ (`not_descriptiveDist_eq_ncard_sub`,
   `not_descriptiveDist_singleton_eq_norm_sub`); the sound statements are $d^\Phi(A, B) \ge 0$ and
   the reverse-triangle bound $\bigl|\|\Phi(a)\| - \|\Phi(b)\|\bigr| \le d^\Phi(\{a\}, \{b\})$.
2. In `arxivdynamic.tex:335` (Remark 2), $d^\Phi(A, B) = d_H(\Phi(A), \Phi(B))$ holds when $A$ and
   $B$ have single-point descriptions
   (`descriptiveDist_eq_descriptiveHausdorffDist_of_singleton_desc`), whereas in general
   $d^\Phi(A, B) \le d_H(\Phi(A), \Phi(B))$ with strict inequality on multi-point compact
   descriptions (`exists_compact_descriptiveDist_ne_descriptiveHausdorffDist`).
3. In `arxivdynamic.tex:345`, $d_H^\Phi(A, B) = d_H(\Phi(A), \Phi(B))$ on
   $\mathcal{K}_\Phi = \{A \subseteq X : \Phi(A) \text{ is compact}\}$ is an extended pseudometric
   (via `hausdorffEDist`) rather than a point-separating real metric unless $A$ is restricted to
   nonempty sets and $\Phi$ is injective (`exists_ne_descriptiveHausdorffDist_eq_zero`,
   `exists_empty_violates_descriptiveHausdorffDist_triangle`); the induced topology $\tau_H^\Phi$
   nevertheless exists unconditionally on $\mathcal{K}_\Phi$, $\mathcal{K}_\Phi^+$, and the space
   of nonempty compact complete descriptions (`descriptiveHausdorffTopology_fundamental`).
-/

public section

namespace Papers.arxiv_2501_02585

open Filter Metric Set TopologicalSpace
open scoped Topology

universe u

/-! ### Probe maps, complete descriptions, and descriptive proximity -/

/-- The complete description $\Phi(A) = \{\Phi(a) : a \in A\} \subseteq \mathbb{R}^n$ of a subset
$A \subseteq X$ under an $n$-characteristic probe map $\Phi : X \to \mathbb{R}^n$. -/
def completeDescription {X : Type u} {n : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin n)) (A : Set X) : Set (EuclideanSpace ℝ (Fin n)) :=
  Φ '' A

theorem completeDescription_def {X : Type u} {n : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin n)) (A : Set X) :
    completeDescription Φ A = Φ '' A := by
  rfl

@[simp]
theorem mem_completeDescription_iff {X : Type u} {n : ℕ}
    {Φ : X → EuclideanSpace ℝ (Fin n)} {A : Set X} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ completeDescription Φ A ↔ ∃ a ∈ A, Φ a = y := by
  rfl

@[simp]
theorem completeDescription_empty {X : Type u} {n : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin n)) :
    completeDescription Φ ∅ = ∅ :=
  image_empty Φ

@[simp]
theorem completeDescription_singleton {X : Type u} {n : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin n)) (a : X) :
    completeDescription Φ {a} = {Φ a} :=
  image_singleton

theorem completeDescription_mono {X : Type u} {n : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin n)) {A B : Set X} (h : A ⊆ B) :
    completeDescription Φ A ⊆ completeDescription Φ B :=
  image_mono h

/-- Two subsets $A, B \subseteq X$ have overlapping complete descriptions if and only if they
contain elements $a \in A$ and $b \in B$ with identical feature vectors $\Phi(a) = \Phi(b)$. -/
@[simp]
theorem completeDescription_inter_nonempty_iff {X : Type u} {n : ℕ}
    {Φ : X → EuclideanSpace ℝ (Fin n)} {A B : Set X} :
    (completeDescription Φ A ∩ completeDescription Φ B).Nonempty ↔
      ∃ a ∈ A, ∃ b ∈ B, Φ a = Φ b := by
  constructor
  · rintro ⟨y, ⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
    exact ⟨a, ha, b, hb, hba.symm⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    exact ⟨Φ a, ⟨a, ha, rfl⟩, ⟨b, hb, hab.symm⟩⟩

/-- The descriptive proximity distance
$d^\Phi(A, B) = \inf_{a \in A,\, b \in B} \|\Phi(a) - \Phi(b)\|$ between subsets $A, B \subseteq X$
with respect to a probe map $\Phi : X \to \mathbb{R}^n$. -/
noncomputable def descriptiveDist {X : Type u} {n : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin n)) (A B : Set X) : ℝ :=
  sInf ((fun p : X × X ↦ dist (Φ p.1) (Φ p.2)) '' (A ×ˢ B))

theorem descriptiveDist_def {X : Type u} {n : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin n)) (A B : Set X) :
    descriptiveDist Φ A B = sInf ((fun p : X × X ↦ dist (Φ p.1) (Φ p.2)) '' (A ×ˢ B)) := by
  rfl

private lemma bddBelow_descriptiveDist_set {X : Type u} {n : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin n)) (A B : Set X) :
    BddBelow ((fun p : X × X ↦ dist (Φ p.1) (Φ p.2)) '' (A ×ˢ B)) :=
  ⟨0, by rintro _ ⟨_, _, rfl⟩; exact dist_nonneg⟩

/-- Descriptive proximity distance is nonnegative for all subsets $A, B \subseteq X$. -/
theorem descriptiveDist_nonneg {X : Type u} {n : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin n)) (A B : Set X) :
    0 ≤ descriptiveDist Φ A B := by
  rw [descriptiveDist]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨_, _, rfl⟩
  exact dist_nonneg

/-- Descriptive proximity distance is symmetric: $d^\Phi(A, B) = d^\Phi(B, A)$. -/
theorem descriptiveDist_comm {X : Type u} {n : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin n)) (A B : Set X) :
    descriptiveDist Φ A B = descriptiveDist Φ B A := by
  rw [descriptiveDist, descriptiveDist]
  congr 1
  ext r
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    exact ⟨⟨b, a⟩, ⟨hb, ha⟩, dist_comm (Φ b) (Φ a)⟩
  · rintro ⟨⟨b, a⟩, ⟨hb, ha⟩, rfl⟩
    exact ⟨⟨a, b⟩, ⟨ha, hb⟩, dist_comm (Φ a) (Φ b)⟩

/-- Every pair of points $a \in A, b \in B$ upper-bounds $d^\Phi(A, B)$ by
$\|\Phi(a) - \Phi(b)\|$. -/
theorem descriptiveDist_le_dist_of_mem {X : Type u} {n : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin n)) {A B : Set X} {a b : X} (ha : a ∈ A) (hb : b ∈ B) :
    descriptiveDist Φ A B ≤ dist (Φ a) (Φ b) :=
  csInf_le (bddBelow_descriptiveDist_set Φ A B) ⟨(a, b), ⟨ha, hb⟩, rfl⟩

/-- Greatest-lower-bound characterization of $d^\Phi(A, B)$ for nonempty subsets $A, B$. -/
theorem le_descriptiveDist_iff {X : Type u} {n : ℕ}
    {Φ : X → EuclideanSpace ℝ (Fin n)} {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty)
    {r : ℝ} :
    r ≤ descriptiveDist Φ A B ↔ ∀ a ∈ A, ∀ b ∈ B, r ≤ dist (Φ a) (Φ b) := by
  rw [descriptiveDist, le_csInf_iff (bddBelow_descriptiveDist_set Φ A B) ((hA.prod hB).image _)]
  constructor
  · intro h a ha b hb
    exact h (dist (Φ a) (Φ b)) ⟨(a, b), ⟨ha, hb⟩, rfl⟩
  · rintro h _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    exact h a ha b hb

@[simp]
theorem descriptiveDist_singleton {X : Type u} {n : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin n)) (a b : X) :
    descriptiveDist Φ {a} {b} = dist (Φ a) (Φ b) := by
  simp [descriptiveDist, singleton_prod_singleton]

/-- Every nonempty subset $A \subseteq X$ has zero self-descriptive distance $d^\Phi(A, A) = 0$. -/
theorem descriptiveDist_self_of_nonempty {X : Type u} {n : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin n)) {A : Set X} (hA : A.Nonempty) :
    descriptiveDist Φ A A = 0 := by
  obtain ⟨a, ha⟩ := hA
  apply le_antisymm
  · simpa using descriptiveDist_le_dist_of_mem Φ ha ha
  · exact descriptiveDist_nonneg Φ A A

/-- Two subsets $A, B \subseteq X$ are descriptively proximal ($A \mathrel{\delta_\Phi} B$) when
both are nonempty and $d^\Phi(A, B) = 0$. Guarding nonemptiness prevents Lean's junk value
`sInf ∅ = 0` from making the empty set descriptively near nonempty sets. -/
def DescriptivelyProximal {X : Type u} {n : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin n)) (A B : Set X) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ descriptiveDist Φ A B = 0

theorem descriptivelyProximal_def {X : Type u} {n : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin n)) (A B : Set X) :
    DescriptivelyProximal Φ A B = (A.Nonempty ∧ B.Nonempty ∧ descriptiveDist Φ A B = 0) := by
  rfl

@[simp]
theorem descriptivelyProximal_iff {X : Type u} {n : ℕ}
    {Φ : X → EuclideanSpace ℝ (Fin n)} {A B : Set X} :
    DescriptivelyProximal Φ A B ↔ A.Nonempty ∧ B.Nonempty ∧ descriptiveDist Φ A B = 0 := by
  rfl

theorem descriptivelyProximal_iff_of_nonempty {X : Type u} {n : ℕ}
    {Φ : X → EuclideanSpace ℝ (Fin n)} {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty) :
    DescriptivelyProximal Φ A B ↔ descriptiveDist Φ A B = 0 := by
  simp [hA, hB]

/-- Epsilon-delta characterization of descriptive proximity $A \mathrel{\delta_\Phi} B$: for every
$\varepsilon > 0$ there exist $a \in A$ and $b \in B$ with $\|\Phi(a) - \Phi(b)\| < \varepsilon$. -/
theorem descriptivelyProximal_iff_forall_pos {X : Type u} {n : ℕ}
    {Φ : X → EuclideanSpace ℝ (Fin n)} {A B : Set X} :
    DescriptivelyProximal Φ A B ↔
      ∀ ε : ℝ, 0 < ε → ∃ a ∈ A, ∃ b ∈ B, dist (Φ a) (Φ b) < ε := by
  constructor
  · rintro ⟨hA, hB, hd⟩ ε hε
    by_contra! hle
    have h1 : ε ≤ descriptiveDist Φ A B := (le_descriptiveDist_iff hA hB).2 hle
    linarith
  · intro h
    obtain ⟨a₀, ha₀, b₀, hb₀, _⟩ := h 1 zero_lt_one
    refine ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩, le_antisymm ?_ (descriptiveDist_nonneg Φ A B)⟩
    by_contra! hpos
    obtain ⟨a, ha, b, hb, hlt⟩ := h (descriptiveDist Φ A B) hpos
    exact (lt_irrefl _) ((descriptiveDist_le_dist_of_mem Φ ha hb).trans_lt hlt)

theorem DescriptivelyProximal.symm {X : Type u} {n : ℕ}
    {Φ : X → EuclideanSpace ℝ (Fin n)} {A B : Set X} (h : DescriptivelyProximal Φ A B) :
    DescriptivelyProximal Φ B A :=
  ⟨h.2.1, h.1, (descriptiveDist_comm Φ B A).trans h.2.2⟩

theorem not_descriptivelyProximal_empty_left {X : Type u} {n : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin n)) (B : Set X) :
    ¬ DescriptivelyProximal Φ ∅ B :=
  fun h ↦ not_nonempty_empty h.1

theorem not_descriptivelyProximal_empty_right {X : Type u} {n : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin n)) (A : Set X) :
    ¬ DescriptivelyProximal Φ A ∅ :=
  fun h ↦ not_nonempty_empty h.2.1

theorem descriptivelyProximal_self_iff {X : Type u} {n : ℕ}
    {Φ : X → EuclideanSpace ℝ (Fin n)} {A : Set X} :
    DescriptivelyProximal Φ A A ↔ A.Nonempty :=
  ⟨fun h ↦ h.1, fun hA ↦ ⟨hA, hA, descriptiveDist_self_of_nonempty Φ hA⟩⟩

/-- Overlapping complete descriptions $\Phi(A) \cap \Phi(B) \neq \emptyset$ imply descriptive
proximity $A \mathrel{\delta_\Phi} B$. -/
theorem descriptivelyProximal_of_completeDescription_inter_nonempty {X : Type u} {n : ℕ}
    {Φ : X → EuclideanSpace ℝ (Fin n)} {A B : Set X}
    (h : (completeDescription Φ A ∩ completeDescription Φ B).Nonempty) :
    DescriptivelyProximal Φ A B := by
  obtain ⟨a, ha, b, hb, hab⟩ := completeDescription_inter_nonempty_iff.1 h
  refine descriptivelyProximal_iff_forall_pos.2 fun ε hε ↦ ⟨a, ha, b, hb, ?_⟩
  simpa [hab] using hε

/-- Binary union axiom for descriptive proximity:
$A \mathrel{\delta_\Phi} (B \cup C) \iff (A \mathrel{\delta_\Phi} B) \vee
(A \mathrel{\delta_\Phi} C)$. -/
theorem descriptivelyProximal_union_right_iff {X : Type u} {n : ℕ}
    {Φ : X → EuclideanSpace ℝ (Fin n)} {A B C : Set X} :
    DescriptivelyProximal Φ A (B ∪ C) ↔
      DescriptivelyProximal Φ A B ∨ DescriptivelyProximal Φ A C := by
  simp only [descriptivelyProximal_iff_forall_pos]
  constructor
  · intro h
    by_contra! hnot
    obtain ⟨⟨εB, hεB, hB⟩, ⟨εC, hεC, hC⟩⟩ := hnot
    obtain ⟨a, ha, x, hx, hlt⟩ := h (min εB εC) (lt_min hεB hεC)
    rcases hx with hxB | hxC
    · exact ((lt_min_iff.1 hlt).1.not_ge (hB a ha x hxB)).elim
    · exact ((lt_min_iff.1 hlt).2.not_ge (hC a ha x hxC)).elim
  · rintro (hB | hC) ε hε
    · obtain ⟨a, ha, b, hb, hlt⟩ := hB ε hε
      exact ⟨a, ha, b, Or.inl hb, hlt⟩
    · obtain ⟨a, ha, c, hc, hlt⟩ := hC ε hε
      exact ⟨a, ha, c, Or.inr hc, hlt⟩

/-! ### Two-torus visible-wavelength panel model -/

/-- The two-dimensional topological torus $\mathbb{T}^2 = (\mathbb{R}/\mathbb{Z}) \times
(\mathbb{R}/\mathbb{Z})$ carrying rectangular surface panels. -/
abbrev TorusSurface : Type := UnitAddCircle × UnitAddCircle

/-- Rectangular surface panel on $\mathbb{T}^2$ obtained by projecting $[a_1, a_2] \times [b_1, b_2]
\subseteq \mathbb{R}^2$ onto $\mathbb{T}^2$. -/
noncomputable def mkTorusPanel (a₁ a₂ b₁ b₂ : ℝ) : Set TorusSurface :=
  (QuotientAddGroup.mk '' Icc a₁ a₂) ×ˢ (QuotientAddGroup.mk '' Icc b₁ b₂)

/-- Panel $A$ on $\mathbb{T}^2$ (`[0.00, 0.05] × [0.10, 0.20]`). -/
noncomputable def torusPanelA : Set TorusSurface := mkTorusPanel (0 : ℝ) (1 / 20) (1 / 10) (2 / 10)

/-- Panel $B$ on $\mathbb{T}^2$ (`[0.20, 0.25] × [0.10, 0.20]`). -/
noncomputable def torusPanelB : Set TorusSurface :=
  mkTorusPanel (4 / 20 : ℝ) (5 / 20) (1 / 10) (2 / 10)

/-- Panel $C$ on $\mathbb{T}^2$ (`[0.40, 0.45] × [0.10, 0.20]`). -/
noncomputable def torusPanelC : Set TorusSurface :=
  mkTorusPanel (8 / 20 : ℝ) (9 / 20) (1 / 10) (2 / 10)

/-- Panel $E$ on $\mathbb{T}^2$ (`[0.60, 0.65] × [0.10, 0.20]`). -/
noncomputable def torusPanelE : Set TorusSurface :=
  mkTorusPanel (12 / 20 : ℝ) (13 / 20) (1 / 10) (2 / 10)

/-- Panel $H$ on $\mathbb{T}^2$ (`[0.80, 0.85] × [0.10, 0.20]`). -/
noncomputable def torusPanelH : Set TorusSurface :=
  mkTorusPanel (16 / 20 : ℝ) (17 / 20) (1 / 10) (2 / 10)

private lemma mkTorusPanel_nonempty {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    (mkTorusPanel a₁ a₂ b₁ b₂).Nonempty :=
  ((nonempty_Icc.2 ha).image _).prod ((nonempty_Icc.2 hb).image _)

theorem torusPanelA_nonempty : torusPanelA.Nonempty :=
  mkTorusPanel_nonempty (by norm_num) (by norm_num)

theorem torusPanelB_nonempty : torusPanelB.Nonempty :=
  mkTorusPanel_nonempty (by norm_num) (by norm_num)

theorem torusPanelC_nonempty : torusPanelC.Nonempty :=
  mkTorusPanel_nonempty (by norm_num) (by norm_num)

theorem torusPanelE_nonempty : torusPanelE.Nonempty :=
  mkTorusPanel_nonempty (by norm_num) (by norm_num)

theorem torusPanelH_nonempty : torusPanelH.Nonempty :=
  mkTorusPanel_nonempty (by norm_num) (by norm_num)

private lemma disjoint_mkTorusPanel_of_Ico {a₁ a₂ c₁ c₂ b₁ b₂ d₁ d₂ : ℝ}
    (ha₀ : 0 ≤ a₁) (ha₂ : a₂ < 1) (hc₀ : 0 ≤ c₁) (hc₂ : c₂ < 1)
    (hdisj : a₂ < c₁ ∨ c₂ < a₁) :
    Disjoint (mkTorusPanel a₁ a₂ b₁ b₂) (mkTorusPanel c₁ c₂ d₁ d₂) := by
  rw [Set.disjoint_left]
  rintro ⟨_, _⟩ ⟨⟨x, hx, rfl⟩, _⟩ ⟨⟨y, hy, hxy⟩, _⟩
  have hxIco : x ∈ Ico (0 : ℝ) (0 + 1) := ⟨ha₀.trans hx.1, by linarith [hx.2]⟩
  have hyIco : y ∈ Ico (0 : ℝ) (0 + 1) := ⟨hc₀.trans hy.1, by linarith [hy.2]⟩
  have heq : x = y :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) hxIco hyIco).1 hxy.symm
  rcases hdisj with hlt | hgt <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- Single-characteristic visible-spectrum wavelength probe $\phi : \mathbb{T}^2 \to \mathbb{R}^1$
assigning $304\,\mathrm{nm}$ to the gray panels $A, B, H$, $450\,\mathrm{nm}$ to panel $C$, and
$620\,\mathrm{nm}$ elsewhere on $\mathbb{T}^2$ (including panel $E$). -/
noncomputable def torusWavelengthProbe (p : TorusSurface) : EuclideanSpace ℝ (Fin 1) := by
  classical
  exact if p ∈ torusPanelA ∪ torusPanelB ∪ torusPanelH then EuclideanSpace.single 0 304
    else if p ∈ torusPanelC then EuclideanSpace.single 0 450
    else EuclideanSpace.single 0 620

private lemma completeDescription_torusPanelA :
    completeDescription torusWavelengthProbe torusPanelA = {EuclideanSpace.single 0 304} := by
  classical
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp' : p ∈ torusPanelA ∪ torusPanelB ∪ torusPanelH := Or.inl (Or.inl hp)
    simp [torusWavelengthProbe, hp']
  · rintro rfl
    obtain ⟨p, hp⟩ := torusPanelA_nonempty
    have hp' : p ∈ torusPanelA ∪ torusPanelB ∪ torusPanelH := Or.inl (Or.inl hp)
    exact ⟨p, hp, by simp [torusWavelengthProbe, hp']⟩

private lemma completeDescription_torusPanelB :
    completeDescription torusWavelengthProbe torusPanelB = {EuclideanSpace.single 0 304} := by
  classical
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp' : p ∈ torusPanelA ∪ torusPanelB ∪ torusPanelH := Or.inl (Or.inr hp)
    simp [torusWavelengthProbe, hp']
  · rintro rfl
    obtain ⟨p, hp⟩ := torusPanelB_nonempty
    have hp' : p ∈ torusPanelA ∪ torusPanelB ∪ torusPanelH := Or.inl (Or.inr hp)
    exact ⟨p, hp, by simp [torusWavelengthProbe, hp']⟩

private lemma completeDescription_torusPanelH :
    completeDescription torusWavelengthProbe torusPanelH = {EuclideanSpace.single 0 304} := by
  classical
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp' : p ∈ torusPanelA ∪ torusPanelB ∪ torusPanelH := Or.inr hp
    simp [torusWavelengthProbe, hp']
  · rintro rfl
    obtain ⟨p, hp⟩ := torusPanelH_nonempty
    have hp' : p ∈ torusPanelA ∪ torusPanelB ∪ torusPanelH := Or.inr hp
    exact ⟨p, hp, by simp [torusWavelengthProbe, hp']⟩

private lemma completeDescription_torusPanelC :
    completeDescription torusWavelengthProbe torusPanelC = {EuclideanSpace.single 0 450} := by
  classical
  have hCA : Disjoint torusPanelC torusPanelA :=
    disjoint_mkTorusPanel_of_Ico (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inr (by norm_num))
  have hCB : Disjoint torusPanelC torusPanelB :=
    disjoint_mkTorusPanel_of_Ico (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inr (by norm_num))
  have hCH : Disjoint torusPanelC torusPanelH :=
    disjoint_mkTorusPanel_of_Ico (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inl (by norm_num))
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hnot : p ∉ torusPanelA ∪ torusPanelB ∪ torusPanelH := by
      rintro ((hA | hB) | hH)
      · exact Set.disjoint_left.1 hCA hp hA
      · exact Set.disjoint_left.1 hCB hp hB
      · exact Set.disjoint_left.1 hCH hp hH
    simp [torusWavelengthProbe, hnot, hp]
  · rintro rfl
    obtain ⟨p, hp⟩ := torusPanelC_nonempty
    have hnot : p ∉ torusPanelA ∪ torusPanelB ∪ torusPanelH := by
      rintro ((hA | hB) | hH)
      · exact Set.disjoint_left.1 hCA hp hA
      · exact Set.disjoint_left.1 hCB hp hB
      · exact Set.disjoint_left.1 hCH hp hH
    exact ⟨p, hp, by simp [torusWavelengthProbe, hnot, hp]⟩

private lemma completeDescription_torusPanelE :
    completeDescription torusWavelengthProbe torusPanelE = {EuclideanSpace.single 0 620} := by
  classical
  have hEA : Disjoint torusPanelE torusPanelA :=
    disjoint_mkTorusPanel_of_Ico (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inr (by norm_num))
  have hEB : Disjoint torusPanelE torusPanelB :=
    disjoint_mkTorusPanel_of_Ico (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inr (by norm_num))
  have hEC : Disjoint torusPanelE torusPanelC :=
    disjoint_mkTorusPanel_of_Ico (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inr (by norm_num))
  have hEH : Disjoint torusPanelE torusPanelH :=
    disjoint_mkTorusPanel_of_Ico (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inl (by norm_num))
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hnot1 : p ∉ torusPanelA ∪ torusPanelB ∪ torusPanelH := by
      rintro ((hA | hB) | hH)
      · exact Set.disjoint_left.1 hEA hp hA
      · exact Set.disjoint_left.1 hEB hp hB
      · exact Set.disjoint_left.1 hEH hp hH
    have hnot2 : p ∉ torusPanelC := fun hC ↦ Set.disjoint_left.1 hEC hp hC
    simp [torusWavelengthProbe, hnot1, hnot2]
  · rintro rfl
    obtain ⟨p, hp⟩ := torusPanelE_nonempty
    have hnot1 : p ∉ torusPanelA ∪ torusPanelB ∪ torusPanelH := by
      rintro ((hA | hB) | hH)
      · exact Set.disjoint_left.1 hEA hp hA
      · exact Set.disjoint_left.1 hEB hp hB
      · exact Set.disjoint_left.1 hEH hp hH
    have hnot2 : p ∉ torusPanelC := fun hC ↦ Set.disjoint_left.1 hEC hp hC
    exact ⟨p, hp, by simp [torusWavelengthProbe, hnot1, hnot2]⟩

theorem descriptiveDist_of_completeDescription_singletons {X : Type u} {n : ℕ}
    {Φ : X → EuclideanSpace ℝ (Fin n)} {A B : Set X} {u v : EuclideanSpace ℝ (Fin n)}
    (hA : completeDescription Φ A = {u}) (hB : completeDescription Φ B = {v}) :
    descriptiveDist Φ A B = dist u v := by
  have hAne : A.Nonempty := by
    have : (completeDescription Φ A).Nonempty := by simp [hA]
    exact this.of_image
  have hBne : B.Nonempty := by
    have : (completeDescription Φ B).Nonempty := by simp [hB]
    exact this.of_image
  apply le_antisymm
  · obtain ⟨a, ha⟩ := hAne
    obtain ⟨b, hb⟩ := hBne
    have hu : Φ a = u := mem_singleton_iff.1 (hA ▸ ⟨a, ha, rfl⟩)
    have hv : Φ b = v := mem_singleton_iff.1 (hB ▸ ⟨b, hb, rfl⟩)
    simpa [hu, hv] using descriptiveDist_le_dist_of_mem Φ ha hb
  · refine (le_descriptiveDist_iff hAne hBne).2 fun a ha b hb ↦ ?_
    have hu : Φ a = u := mem_singleton_iff.1 (hA ▸ ⟨a, ha, rfl⟩)
    have hv : Φ b = v := mem_singleton_iff.1 (hB ▸ ⟨b, hb, rfl⟩)
    simp [hu, hv]

/-- Verification of all eight descriptive proximity and non-proximity relations
($1^\circ$–$8^\circ$) among the pairwise disjoint torus panels $A, B, C, E, H$ under the
$304\,\mathrm{nm}$ wavelength probe. -/
theorem torusPanels_descriptiveProximity :
    ¬ DescriptivelyProximal torusWavelengthProbe torusPanelA torusPanelE ∧
      ¬ DescriptivelyProximal torusWavelengthProbe torusPanelA torusPanelC ∧
      DescriptivelyProximal torusWavelengthProbe torusPanelA torusPanelB ∧
      DescriptivelyProximal torusWavelengthProbe torusPanelA torusPanelH ∧
      DescriptivelyProximal torusWavelengthProbe torusPanelB torusPanelH ∧
      ¬ DescriptivelyProximal torusWavelengthProbe torusPanelC torusPanelH ∧
      ¬ DescriptivelyProximal torusWavelengthProbe torusPanelH torusPanelE ∧
      DescriptivelyProximal torusWavelengthProbe torusPanelA torusPanelA := by
  have hdAE : descriptiveDist torusWavelengthProbe torusPanelA torusPanelE ≠ 0 := by
    rw [descriptiveDist_of_completeDescription_singletons
      completeDescription_torusPanelA completeDescription_torusPanelE,
      PiLp.dist_single_same, Real.dist_eq]
    norm_num
  have hdAC : descriptiveDist torusWavelengthProbe torusPanelA torusPanelC ≠ 0 := by
    rw [descriptiveDist_of_completeDescription_singletons
      completeDescription_torusPanelA completeDescription_torusPanelC,
      PiLp.dist_single_same, Real.dist_eq]
    norm_num
  have hdCH : descriptiveDist torusWavelengthProbe torusPanelC torusPanelH ≠ 0 := by
    rw [descriptiveDist_of_completeDescription_singletons
      completeDescription_torusPanelC completeDescription_torusPanelH,
      PiLp.dist_single_same, Real.dist_eq]
    norm_num
  have hdHE : descriptiveDist torusWavelengthProbe torusPanelH torusPanelE ≠ 0 := by
    rw [descriptiveDist_of_completeDescription_singletons
      completeDescription_torusPanelH completeDescription_torusPanelE,
      PiLp.dist_single_same, Real.dist_eq]
    norm_num
  refine ⟨fun h ↦ hdAE h.2.2, fun h ↦ hdAC h.2.2, ?_, ?_, ?_,
    fun h ↦ hdCH h.2.2, fun h ↦ hdHE h.2.2, ?_⟩
  · apply descriptivelyProximal_of_completeDescription_inter_nonempty
    simp [completeDescription_torusPanelA, completeDescription_torusPanelB]
  · apply descriptivelyProximal_of_completeDescription_inter_nonempty
    simp [completeDescription_torusPanelA, completeDescription_torusPanelH]
  · apply descriptivelyProximal_of_completeDescription_inter_nonempty
    simp [completeDescription_torusPanelB, completeDescription_torusPanelH]
  · exact descriptivelyProximal_self_iff.2 torusPanelA_nonempty

/-! ### Physical description cardinality and pairwise description differences -/

/-- Any nonempty set $A \subseteq X$ with a finite complete description $\Phi(A)$ has positive
integer description cardinality $|\Phi(A)| \in \mathbb{Z}^+$. -/
theorem completeDescription_ncard_pos_of_finite {X : Type u} {n : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin n)) {A : Set X}
    (hA : A.Nonempty) (hfin : (completeDescription Φ A).Finite) :
    1 ≤ (completeDescription Φ A).ncard :=
  Nat.succ_le_of_lt ((ncard_pos hfin).2 (hA.image Φ))

/-- Without finiteness of $\Phi(A)$, a nonempty subset of a continuum can have an infinite
complete description $\Phi(A)$. -/
theorem exists_nonempty_infinite_completeDescription :
    ∃ (Φ : ℝ → EuclideanSpace ℝ (Fin 1)) (A : Set ℝ),
      A.Nonempty ∧ (completeDescription Φ A).Infinite := by
  refine ⟨fun x ↦ EuclideanSpace.single 0 x, Icc 0 1, nonempty_Icc.2 zero_le_one, ?_⟩
  refine (Icc_infinite zero_lt_one).image ?_
  intro x _ y _ hxy
  simpa [PiLp.single_eq_same] using congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hxy

/-- Every pair of subsets $A, B \subseteq X$ has a well-defined nonnegative descriptive distance
$r = d^\Phi(A, B) \in \mathbb{R}_{\ge 0}$. -/
theorem exists_nonneg_descriptiveDist {X : Type u} {n : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin n)) (A B : Set X) :
    ∃ r : ℝ, 0 ≤ r ∧ descriptiveDist Φ A B = r :=
  ⟨descriptiveDist Φ A B, descriptiveDist_nonneg Φ A B, rfl⟩

/-- Counterexample refuting the literal cardinality-difference reading
$d^\Phi(A, B) = |\Phi(A)| - |\Phi(B)|$ on the torus panel model: $|\Phi(A)| = |\Phi(E)| = 1$ gives
$|\Phi(A)| - |\Phi(E)| = 0$, whereas $d^\Phi(A, E) > 0$; moreover $|\Phi(A)| - |\Phi(A \cup E)| =
-1 < 0$. -/
theorem not_descriptiveDist_eq_ncard_sub :
    torusPanelA.Nonempty ∧ torusPanelE.Nonempty ∧
      (completeDescription torusWavelengthProbe torusPanelA).Finite ∧
      (completeDescription torusWavelengthProbe torusPanelE).Finite ∧
      descriptiveDist torusWavelengthProbe torusPanelA torusPanelE ≠
        ((completeDescription torusWavelengthProbe torusPanelA).ncard : ℝ) -
          ((completeDescription torusWavelengthProbe torusPanelE).ncard : ℝ) ∧
      (((completeDescription torusWavelengthProbe torusPanelA).ncard : ℝ) -
        ((completeDescription torusWavelengthProbe
          (torusPanelA ∪ torusPanelE)).ncard : ℝ) < 0) := by
  have hAfin : (completeDescription torusWavelengthProbe torusPanelA).Finite := by
    rw [completeDescription_torusPanelA]; exact finite_singleton _
  have hEfin : (completeDescription torusWavelengthProbe torusPanelE).Finite := by
    rw [completeDescription_torusPanelE]; exact finite_singleton _
  refine ⟨torusPanelA_nonempty, torusPanelE_nonempty, hAfin, hEfin, ?_, ?_⟩
  · rw [completeDescription_torusPanelA, completeDescription_torusPanelE,
      ncard_singleton, ncard_singleton, sub_self,
      descriptiveDist_of_completeDescription_singletons
        completeDescription_torusPanelA completeDescription_torusPanelE,
      PiLp.dist_single_same, Real.dist_eq]
    norm_num
  · have hunion : completeDescription torusWavelengthProbe (torusPanelA ∪ torusPanelE) =
        {EuclideanSpace.single 0 304, EuclideanSpace.single 0 620} := by
      rw [completeDescription, image_union, ← completeDescription_def, ← completeDescription_def,
        completeDescription_torusPanelA, completeDescription_torusPanelE, singleton_union]
    have hne : (EuclideanSpace.single (0 : Fin 1) (304 : ℝ)) ≠ EuclideanSpace.single 0 620 := by
      intro heq
      have hval := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
      norm_num [PiLp.single_eq_same] at hval
    rw [completeDescription_torusPanelA, hunion, ncard_singleton, ncard_pair hne]
    norm_num

/-- Counterexample refuting the literal norm-difference reading
$d^\Phi(\{a\}, \{b\}) = \|\Phi(a)\| - \|\Phi(b)\|$ on $\mathbb{R}$: for $a = 1, b = 2$,
$\|\Phi(a)\| - \|\Phi(b)\| = -1 < 0 \neq 1 = d^\Phi(\{a\}, \{b\})$. -/
theorem not_descriptiveDist_singleton_eq_norm_sub :
    ∃ (Φ : ℝ → EuclideanSpace ℝ (Fin 1)) (a b : ℝ),
      ‖Φ a‖ - ‖Φ b‖ < 0 ∧ descriptiveDist Φ {a} {b} ≠ ‖Φ a‖ - ‖Φ b‖ := by
  refine ⟨fun x ↦ EuclideanSpace.single 0 x, 1, 2, ?_, ?_⟩
  · simp only [PiLp.norm_single, Real.norm_eq_abs]
    norm_num
  · rw [descriptiveDist_singleton, PiLp.dist_single_same, Real.dist_eq]
    simp only [PiLp.norm_single, Real.norm_eq_abs]
    norm_num

/-- Sharp reverse-triangle lower bound relating singleton descriptive distance to feature norms:
$\bigl|\|\Phi(a)\| - \|\Phi(b)\|\bigr| \le d^\Phi(\{a\}, \{b\}) = \|\Phi(a) - \Phi(b)\|$. -/
theorem abs_norm_sub_le_descriptiveDist_singleton {X : Type u} {n : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin n)) (a b : X) :
    |‖Φ a‖ - ‖Φ b‖| ≤ descriptiveDist Φ {a} {b} := by
  rw [descriptiveDist_singleton, dist_eq_norm]
  exact abs_norm_sub_norm_le (Φ a) (Φ b)

/-- A descriptive proximity space $(2^X, \delta_\Phi)$ on a nonempty carrier $X$ equipped with an
$n$-characteristic probe map $\Phi : X \to \mathbb{R}^n$. -/
structure DescriptiveProximitySpace (X : Type u) [Nonempty X] (n : ℕ) where
  /-- Probe map assigning an $n$-dimensional feature vector in $\mathbb{R}^n$ to each $x \in X$. -/
  probe : X → EuclideanSpace ℝ (Fin n)

/-- The descriptive proximity relation $\delta_\Phi$ on `Set X` induced by a
`DescriptiveProximitySpace`. -/
def DescriptiveProximitySpace.near {X : Type u} [Nonempty X] {n : ℕ}
    (S : DescriptiveProximitySpace X n) (A B : Set X) : Prop :=
  DescriptivelyProximal S.probe A B

@[simp]
theorem DescriptiveProximitySpace.near_iff {X : Type u} [Nonempty X] {n : ℕ}
    (S : DescriptiveProximitySpace X n) (A B : Set X) :
    S.near A B ↔ DescriptivelyProximal S.probe A B := by
  rfl

/-! ### Hausdorff distance, descriptive Hausdorff distance, and $\mathcal{K}_\Phi$ topology -/

/-- On nonempty compact subsets $Q, S \subseteq \mathbb{R}^m$, Mathlib's `Metric.hausdorffDist`
coincides with the classical minimax formula
$\max(\sup_{q \in Q} \mathrm{infDist}(q, S),\, \sup_{s \in S} \mathrm{infDist}(s, Q)) \ge 0$. -/
theorem hausdorffDist_nonemptyCompacts_eq_max_sSup {m : ℕ}
    (Q S : NonemptyCompacts (EuclideanSpace ℝ (Fin m))) :
    hausdorffDist (Q : Set (EuclideanSpace ℝ (Fin m))) (S : Set (EuclideanSpace ℝ (Fin m))) =
      max (sSup ((fun q ↦ infDist q (S : Set (EuclideanSpace ℝ (Fin m)))) ''
            (Q : Set (EuclideanSpace ℝ (Fin m)))))
          (sSup ((fun s ↦ infDist s (Q : Set (EuclideanSpace ℝ (Fin m)))) ''
            (S : Set (EuclideanSpace ℝ (Fin m))))) := by
  set sQ : Set (EuclideanSpace ℝ (Fin m)) := (Q : Set (EuclideanSpace ℝ (Fin m)))
  set sS : Set (EuclideanSpace ℝ (Fin m)) := (S : Set (EuclideanSpace ℝ (Fin m)))
  have hfinQS : hausdorffEDist sQ sS ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded Q.nonempty S.nonempty
      Q.isCompact.isBounded S.isCompact.isBounded
  have hfinSQ : hausdorffEDist sS sQ ≠ ⊤ := hausdorffEDist_comm (s := sQ) (t := sS) ▸ hfinQS
  have hleQ : ∀ q ∈ sQ, infDist q sS ≤ hausdorffDist sQ sS :=
    fun q hq ↦ infDist_le_hausdorffDist_of_mem hq hfinQS
  have hleS : ∀ s ∈ sS, infDist s sQ ≤ hausdorffDist sQ sS := fun s hs ↦ by
    rw [hausdorffDist_comm]
    exact infDist_le_hausdorffDist_of_mem hs hfinSQ
  have hBddQ : BddAbove ((fun q ↦ infDist q sS) '' sQ) :=
    ⟨hausdorffDist sQ sS, by rintro _ ⟨q, hq, rfl⟩; exact hleQ q hq⟩
  have hBddS : BddAbove ((fun s ↦ infDist s sQ) '' sS) :=
    ⟨hausdorffDist sQ sS, by rintro _ ⟨s, hs, rfl⟩; exact hleS s hs⟩
  apply le_antisymm
  · obtain ⟨q₀, hq₀⟩ := Q.nonempty
    have h0 : 0 ≤ max (sSup ((fun q ↦ infDist q sS) '' sQ))
        (sSup ((fun s ↦ infDist s sQ) '' sS)) :=
      (infDist_nonneg.trans (le_csSup hBddQ ⟨q₀, hq₀, rfl⟩)).trans (le_max_left _ _)
    exact hausdorffDist_le_of_infDist h0
      (fun q hq ↦ (le_csSup hBddQ ⟨q, hq, rfl⟩).trans (le_max_left _ _))
      (fun s hs ↦ (le_csSup hBddS ⟨s, hs, rfl⟩).trans (le_max_right _ _))
  · exact max_le
      (csSup_le (Q.nonempty.image _) (by rintro _ ⟨q, hq, rfl⟩; exact hleQ q hq))
      (csSup_le (S.nonempty.image _) (by rintro _ ⟨s, hs, rfl⟩; exact hleS s hs))

/-- The descriptive Hausdorff distance $d_H^\Phi(A, B) = d_H(\Phi(A), \Phi(B))$ between subsets
$A, B \subseteq X$ under a probe map $\Phi : X \to \mathbb{R}^m$. -/
noncomputable def descriptiveHausdorffDist {X : Type u} {m : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin m)) (A B : Set X) : ℝ :=
  hausdorffDist (completeDescription Φ A) (completeDescription Φ B)

theorem descriptiveHausdorffDist_def {X : Type u} {m : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin m)) (A B : Set X) :
    descriptiveHausdorffDist Φ A B =
      hausdorffDist (completeDescription Φ A) (completeDescription Φ B) := by
  rfl

/-- Extended $[0, \infty]$-valued descriptive Hausdorff distance
$\widehat{d}_H^{\,\Phi}(A, B) = \mathrm{hausdorffEDist}(\Phi(A), \Phi(B))$, which satisfies the
full extended pseudometric axioms across both empty and nonempty compactly-described sets. -/
noncomputable def descriptiveHausdorffEDist {X : Type u} {m : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin m)) (A B : Set X) : ENNReal :=
  hausdorffEDist (completeDescription Φ A) (completeDescription Φ B)

theorem descriptiveHausdorffEDist_def {X : Type u} {m : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin m)) (A B : Set X) :
    descriptiveHausdorffEDist Φ A B =
      hausdorffEDist (completeDescription Φ A) (completeDescription Φ B) := by
  rfl

@[simp]
theorem descriptiveHausdorffEDist_self {X : Type u} {m : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin m)) (A : Set X) :
    descriptiveHausdorffEDist Φ A A = 0 :=
  hausdorffEDist_self

theorem descriptiveHausdorffEDist_comm {X : Type u} {m : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin m)) (A B : Set X) :
    descriptiveHausdorffEDist Φ A B = descriptiveHausdorffEDist Φ B A :=
  hausdorffEDist_comm

theorem descriptiveHausdorffEDist_triangle {X : Type u} {m : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin m)) (A B C : Set X) :
    descriptiveHausdorffEDist Φ A C ≤
      descriptiveHausdorffEDist Φ A B + descriptiveHausdorffEDist Φ B C :=
  hausdorffEDist_triangle

theorem descriptiveHausdorffDist_nonneg {X : Type u} {m : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin m)) (A B : Set X) :
    0 ≤ descriptiveHausdorffDist Φ A B :=
  hausdorffDist_nonneg

theorem descriptiveHausdorffDist_comm {X : Type u} {m : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin m)) (A B : Set X) :
    descriptiveHausdorffDist Φ A B = descriptiveHausdorffDist Φ B A :=
  hausdorffDist_comm

@[simp]
theorem descriptiveHausdorffDist_self {X : Type u} {m : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin m)) (A : Set X) :
    descriptiveHausdorffDist Φ A A = 0 :=
  hausdorffDist_self_zero

/-- For nonempty subsets $A, B \subseteq X$ with compact complete descriptions, descriptive distance
never exceeds descriptive Hausdorff distance: $d^\Phi(A, B) \le d_H^\Phi(A, B)$. -/
theorem descriptiveDist_le_descriptiveHausdorffDist {X : Type u} {m : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin m)) {A B : Set X}
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hcA : IsCompact (completeDescription Φ A)) (hcB : IsCompact (completeDescription Φ B)) :
    descriptiveDist Φ A B ≤ descriptiveHausdorffDist Φ A B := by
  obtain ⟨a₀, ha₀⟩ := hA
  have hAne : (completeDescription Φ A).Nonempty := ⟨Φ a₀, a₀, ha₀, rfl⟩
  obtain ⟨b₀, hb₀⟩ := hB
  have hBne : (completeDescription Φ B).Nonempty := ⟨Φ b₀, b₀, hb₀, rfl⟩
  have hfin : hausdorffEDist (completeDescription Φ A) (completeDescription Φ B) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hAne hBne hcA.isBounded hcB.isBounded
  have hle1 : descriptiveDist Φ A B ≤ infDist (Φ a₀) (completeDescription Φ B) := by
    refine (le_infDist hBne).2 fun y hy ↦ ?_
    obtain ⟨b, hb, rfl⟩ := hy
    exact descriptiveDist_le_dist_of_mem Φ ha₀ hb
  exact hle1.trans (infDist_le_hausdorffDist_of_mem ⟨a₀, ha₀, rfl⟩ hfin)

/-- When $\Phi(A) = \{u\}$ and $\Phi(B) = \{v\}$ are singletons (constant-characteristic sets),
descriptive distance equals descriptive Hausdorff distance: $d^\Phi(A, B) = d_H^\Phi(A, B)$. -/
theorem descriptiveDist_eq_descriptiveHausdorffDist_of_singleton_desc {X : Type u} {m : ℕ}
    {Φ : X → EuclideanSpace ℝ (Fin m)} {A B : Set X} {u v : EuclideanSpace ℝ (Fin m)}
    (hA : completeDescription Φ A = {u}) (hB : completeDescription Φ B = {v}) :
    descriptiveDist Φ A B = descriptiveHausdorffDist Φ A B := by
  rw [descriptiveDist_of_completeDescription_singletons hA hB,
    descriptiveHausdorffDist, hA, hB, hausdorffDist, hausdorffEDist_singleton,
    edist_dist, ENNReal.toReal_ofReal dist_nonneg]

/-- Counterexample showing that for multi-point compact complete descriptions,
$d^\Phi(A, B)$ can be strictly smaller than $d_H^\Phi(A, B)$: for $A = \{0\}$ and $B = \{0, 1\}$ in
$\mathbb{R}$, $d^\Phi(A, B) = 0$ whereas $d_H^\Phi(A, B) = 1$. -/
theorem exists_compact_descriptiveDist_ne_descriptiveHausdorffDist :
    ∃ (Φ : ℝ → EuclideanSpace ℝ (Fin 1)) (A B : Set ℝ),
      A.Nonempty ∧ B.Nonempty ∧
        IsCompact (completeDescription Φ A) ∧ IsCompact (completeDescription Φ B) ∧
        descriptiveDist Φ A B = 0 ∧ descriptiveHausdorffDist Φ A B = 1 ∧
        descriptiveDist Φ A B ≠ descriptiveHausdorffDist Φ A B := by
  let Φ : ℝ → EuclideanSpace ℝ (Fin 1) := fun x ↦ EuclideanSpace.single 0 x
  let A : Set ℝ := {(0 : ℝ)}
  let B : Set ℝ := {(0 : ℝ), 1}
  have hcA : IsCompact (completeDescription Φ A) :=
    ((finite_singleton (0 : ℝ)).image Φ).isCompact
  have hcB : IsCompact (completeDescription Φ B) :=
    (((finite_singleton (1 : ℝ)).insert 0).image Φ).isCompact
  have hd0 : descriptiveDist Φ A B = 0 := by
    apply le_antisymm _ (descriptiveDist_nonneg Φ A B)
    have h0A : (0 : ℝ) ∈ A := mem_singleton 0
    have h0B : (0 : ℝ) ∈ B := mem_insert 0 {1}
    simpa using descriptiveDist_le_dist_of_mem Φ h0A h0B
  have hdH1 : descriptiveHausdorffDist Φ A B = 1 := by
    have hA : completeDescription Φ A = {EuclideanSpace.single 0 0} := image_singleton
    have hB : completeDescription Φ B =
        {EuclideanSpace.single 0 0, EuclideanSpace.single 0 1} := by
      simp [B, completeDescription, Φ]
    have hd10 : dist (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
        (EuclideanSpace.single 0 0) = 1 := by
      rw [PiLp.dist_single_same, Real.dist_eq]
      norm_num
    rw [descriptiveHausdorffDist, hA, hB]
    apply le_antisymm
    · refine hausdorffDist_le_of_mem_dist zero_le_one ?_ ?_
      · rintro _ rfl
        exact ⟨EuclideanSpace.single 0 0, mem_insert _ _, by simp⟩
      · rintro _ (rfl | h1)
        · exact ⟨EuclideanSpace.single 0 0, rfl, by simp⟩
        · rw [mem_singleton_iff] at h1; subst h1
          exact ⟨EuclideanSpace.single 0 0, rfl, hd10.le⟩
    · have hfin : hausdorffEDist
          ({EuclideanSpace.single (0 : Fin 1) (0 : ℝ), EuclideanSpace.single 0 1} : Set _)
          {EuclideanSpace.single 0 0} ≠ ⊤ :=
        hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨_, mem_insert _ _⟩ (singleton_nonempty _)
          (((finite_singleton _).insert _).isCompact.isBounded) isCompact_singleton.isBounded
      have hmem : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈
          ({EuclideanSpace.single 0 0, EuclideanSpace.single 0 1} : Set _) :=
        mem_insert_of_mem _ (mem_singleton _)
      have hle := infDist_le_hausdorffDist_of_mem hmem hfin
      rw [infDist_singleton, hd10, hausdorffDist_comm] at hle
      exact hle
  exact ⟨Φ, A, B, singleton_nonempty 0, ⟨0, mem_insert 0 {1}⟩, hcA, hcB, hd0, hdH1,
    by rw [hd0, hdH1]; norm_num⟩

/-- The collection $\mathcal{K}_\Phi = \{A \subseteq X : \Phi(A) \text{ is compact}\}$ of all
subsets of $X$ whose complete descriptions in $\mathbb{R}^n$ are compact. -/
structure CompactDescribedSet {X : Type u} {n : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin n)) : Type u where
  /-- Underlying subset $A \subseteq X$. -/
  carrier : Set X
  /-- Compactness of the complete description $\Phi(A)$ in $\mathbb{R}^n$. -/
  isCompact_desc : IsCompact (completeDescription Φ carrier)

/-- Projection mapping $A \in \mathcal{K}_\Phi$ to its compact complete description
$\Phi(A) \in \mathrm{Compacts}(\mathbb{R}^n)$. -/
def CompactDescribedSet.toCompacts {X : Type u} {n : ℕ}
    {Φ : X → EuclideanSpace ℝ (Fin n)} (A : CompactDescribedSet Φ) :
    Compacts (EuclideanSpace ℝ (Fin n)) :=
  ⟨completeDescription Φ A.carrier, A.isCompact_desc⟩

/-- The collection $\mathcal{K}_\Phi^+ = \{A \subseteq X : A \neq \emptyset \wedge
\Phi(A) \text{ is compact}\}$ of nonempty subsets of $X$ with compact complete descriptions. -/
structure NonemptyCompactDescribedSet {X : Type u} {n : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin n)) : Type u where
  /-- Underlying subset $A \subseteq X$. -/
  carrier : Set X
  /-- Nonemptiness of $A$. -/
  nonempty_carrier : carrier.Nonempty
  /-- Compactness of $\Phi(A)$ in $\mathbb{R}^n$. -/
  isCompact_desc : IsCompact (completeDescription Φ carrier)

/-- Projection mapping $A \in \mathcal{K}_\Phi^+$ to its nonempty compact complete description
$\Phi(A) \in \mathrm{NonemptyCompacts}(\mathbb{R}^n)$. -/
def NonemptyCompactDescribedSet.toNonemptyCompacts {X : Type u} {n : ℕ}
    {Φ : X → EuclideanSpace ℝ (Fin n)} (A : NonemptyCompactDescribedSet Φ) :
    NonemptyCompacts (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨completeDescription Φ A.carrier, A.isCompact_desc⟩, A.nonempty_carrier.image Φ⟩

/-- The space of nonempty compact complete descriptions $\{\Phi(A) : A \in \mathcal{K}_\Phi^+\}
\subseteq \mathrm{NonemptyCompacts}(\mathbb{R}^n)$. -/
structure CompactCompleteDescriptions {X : Type u} {n : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin n)) : Type u where
  /-- Underlying nonempty compact subset $K \subseteq \mathbb{R}^n$. -/
  compacts : NonemptyCompacts (EuclideanSpace ℝ (Fin n))
  /-- Witness that $K = \Phi(A)$ for some subset $A \subseteq X$. -/
  exists_source : ∃ A : Set X, (compacts : Set (EuclideanSpace ℝ (Fin n))) = completeDescription Φ A

@[ext]
theorem CompactCompleteDescriptions.ext {X : Type u} {n : ℕ}
    {Φ : X → EuclideanSpace ℝ (Fin n)} {K₁ K₂ : CompactCompleteDescriptions Φ}
    (h : K₁.compacts = K₂.compacts) : K₁ = K₂ := by
  cases K₁; cases K₂; congr

/-- Counterexample showing that on $\mathcal{K}_\Phi^+$ without injectivity of $\Phi$,
$d_H^\Phi(A, B) = 0$ does not imply $A = B$ (distinct panels $A \neq B$ on $\mathbb{T}^2$ share
$\Phi(A) = \Phi(B) = \{304\}$). -/
theorem exists_ne_descriptiveHausdorffDist_eq_zero :
    ∃ (A B : NonemptyCompactDescribedSet torusWavelengthProbe),
      A ≠ B ∧ descriptiveHausdorffDist torusWavelengthProbe A.carrier B.carrier = 0 := by
  have hAcmp : IsCompact (completeDescription torusWavelengthProbe torusPanelA) := by
    rw [completeDescription_torusPanelA]; exact isCompact_singleton
  have hBcmp : IsCompact (completeDescription torusWavelengthProbe torusPanelB) := by
    rw [completeDescription_torusPanelB]; exact isCompact_singleton
  refine ⟨⟨torusPanelA, torusPanelA_nonempty, hAcmp⟩,
    ⟨torusPanelB, torusPanelB_nonempty, hBcmp⟩, ?_, ?_⟩
  · intro heq
    have hset : torusPanelA = torusPanelB := congr_arg NonemptyCompactDescribedSet.carrier heq
    have hdisj : Disjoint torusPanelA torusPanelB :=
      disjoint_mkTorusPanel_of_Ico (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inl (by norm_num))
    obtain ⟨p, hp⟩ := torusPanelA_nonempty
    exact Set.disjoint_left.1 hdisj hp (hset ▸ hp)
  · rw [descriptiveHausdorffDist, completeDescription_torusPanelA, completeDescription_torusPanelB]
    exact hausdorffDist_self_zero

/-- Counterexample showing that the $\mathbb{R}$-valued Hausdorff distance on all of
$\mathcal{K}_\Phi$ (including $\emptyset \in \mathcal{K}_\Phi$) violates the triangle inequality
across $\emptyset$, whereas `descriptiveHausdorffEDist` preserves it. -/
theorem exists_empty_violates_descriptiveHausdorffDist_triangle :
    ∃ (Φ : ℝ → EuclideanSpace ℝ (Fin 1)) (A E C : CompactDescribedSet Φ),
      E.carrier = ∅ ∧
        ¬ (descriptiveHausdorffDist Φ A.carrier C.carrier ≤
            descriptiveHausdorffDist Φ A.carrier E.carrier +
              descriptiveHausdorffDist Φ E.carrier C.carrier) := by
  let Φ : ℝ → EuclideanSpace ℝ (Fin 1) := fun x ↦ EuclideanSpace.single 0 x
  refine ⟨Φ,
    ⟨{(0 : ℝ)}, ((finite_singleton (0 : ℝ)).image Φ).isCompact⟩,
    ⟨∅, by simp⟩,
    ⟨{(1 : ℝ)}, ((finite_singleton (1 : ℝ)).image Φ).isCompact⟩,
    rfl, ?_⟩
  have hAC : descriptiveHausdorffDist Φ {0} {1} = 1 := by
    rw [← descriptiveDist_eq_descriptiveHausdorffDist_of_singleton_desc
      (completeDescription_singleton Φ 0) (completeDescription_singleton Φ 1),
      descriptiveDist_singleton, PiLp.dist_single_same, Real.dist_eq]
    norm_num
  have hAE : descriptiveHausdorffDist Φ {0} ∅ = 0 := by
    simp [descriptiveHausdorffDist]
  have hEC : descriptiveHausdorffDist Φ ∅ {1} = 0 := by
    simp [descriptiveHausdorffDist]
  rw [hAC, hAE, hEC]
  norm_num

/-- Extended Hausdorff pseudometric structure on $\mathcal{K}_\Phi$ pulled back from
`EMetricSpace (Compacts (EuclideanSpace ℝ (Fin n)))`. -/
noncomputable instance instPseudoEMetricSpaceCompactDescribedSet {X : Type u} {n : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin n)) :
    PseudoEMetricSpace (CompactDescribedSet Φ) :=
  EMetricSpace.toPseudoEMetricSpace.induced CompactDescribedSet.toCompacts

theorem CompactDescribedSet.edist_eq {X : Type u} {n : ℕ}
    {Φ : X → EuclideanSpace ℝ (Fin n)} (A B : CompactDescribedSet Φ) :
    edist A B = descriptiveHausdorffEDist Φ A.carrier B.carrier := by
  rfl

/-- Real-valued descriptive Hausdorff pseudometric structure on $\mathcal{K}_\Phi^+$ pulled back
from `MetricSpace (NonemptyCompacts (EuclideanSpace ℝ (Fin n)))`. -/
noncomputable instance instPseudoMetricSpaceNonemptyCompactDescribedSet {X : Type u} {n : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin n)) :
    PseudoMetricSpace (NonemptyCompactDescribedSet Φ) :=
  MetricSpace.toPseudoMetricSpace.induced NonemptyCompactDescribedSet.toNonemptyCompacts

theorem NonemptyCompactDescribedSet.dist_eq {X : Type u} {n : ℕ}
    {Φ : X → EuclideanSpace ℝ (Fin n)} (A B : NonemptyCompactDescribedSet Φ) :
    dist A B = descriptiveHausdorffDist Φ A.carrier B.carrier := by
  rfl

/-- When the probe $\Phi$ is injective, $d_H^\Phi$ separates distinct elements of
$\mathcal{K}_\Phi^+$: $d_H^\Phi(A, B) = 0 \iff A = B$. -/
theorem NonemptyCompactDescribedSet.dist_eq_zero_iff_of_injective {X : Type u} {n : ℕ}
    {Φ : X → EuclideanSpace ℝ (Fin n)} (hΦ : Function.Injective Φ)
    (A B : NonemptyCompactDescribedSet Φ) :
    dist A B = 0 ↔ A = B := by
  constructor
  · intro h0
    have hK : A.toNonemptyCompacts = B.toNonemptyCompacts :=
      dist_eq_zero.1 h0
    have himg : Φ '' A.carrier = Φ '' B.carrier :=
      congr_arg (fun K : NonemptyCompacts (EuclideanSpace ℝ (Fin n)) ↦ K.carrier) hK
    have hcar : A.carrier = B.carrier := hΦ.image_injective himg
    cases A; cases B; simp only [mk.injEq]; exact hcar
  · rintro rfl
    exact dist_self A

/-- Genuine Hausdorff metric space structure on the collection `CompactCompleteDescriptions Φ` of
nonempty compact complete descriptions of $(X, \delta_\Phi)$. -/
noncomputable instance instMetricSpaceCompactCompleteDescriptions {X : Type u} {n : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin n)) :
    MetricSpace (CompactCompleteDescriptions Φ) :=
  MetricSpace.induced CompactCompleteDescriptions.compacts
    (fun _ _ h ↦ CompactCompleteDescriptions.ext h) inferInstance

/-- Explicit verification predicate bundling the three open-set axioms ($1^\circ$ whole space and
empty set, $2^\circ$ arbitrary unions, $3^\circ$ binary intersections) for a topology on carrier
$Y$. -/
structure DescriptiveHausdorffTopologyAxioms (Y : Type u) (t : TopologicalSpace Y) : Prop where
  /-- Whole space and empty set belong to the topology ($1^\circ$). -/
  univ_and_empty_open : @IsOpen Y t univ ∧ @IsOpen Y t ∅
  /-- Arbitrary indexed unions of open families remain open ($2^\circ$). -/
  iUnion_open : ∀ {I : Type u} (𝒜 : I → Set Y), (∀ i, @IsOpen Y t (𝒜 i)) → @IsOpen Y t (⋃ i, 𝒜 i)
  /-- Binary intersections of open sets remain open ($3^\circ$). -/
  inter_open : ∀ 𝒜 ℬ : Set Y, @IsOpen Y t 𝒜 → @IsOpen Y t ℬ → @IsOpen Y t (𝒜 ∩ ℬ)

/-- Every `TopologicalSpace` on $Y$ satisfies the three open-set axioms of
`DescriptiveHausdorffTopologyAxioms`. -/
theorem descriptiveHausdorffTopologyAxioms_of_topologicalSpace (Y : Type u)
    (t : TopologicalSpace Y) :
    DescriptiveHausdorffTopologyAxioms Y t :=
  ⟨⟨@isOpen_univ Y t, @isOpen_empty Y t⟩,
    fun _ h ↦ @isOpen_iUnion Y _ t _ h,
    fun _ _ hA hB ↦ @IsOpen.inter Y t _ _ hA hB⟩

/-- Every descriptive proximity space $(X, \delta_\Phi)$ carries a canonical descriptive Hausdorff
topology $\tau_H^\Phi$ on $\mathcal{K}_\Phi$, on $\mathcal{K}_\Phi^+$, and (as a genuine Hausdorff
`T2Space` metric topology) on `CompactCompleteDescriptions Φ`. -/
theorem descriptiveHausdorffTopology_fundamental {X : Type u} [Nonempty X] {n : ℕ}
    (S : DescriptiveProximitySpace X n) :
    DescriptiveHausdorffTopologyAxioms (CompactDescribedSet S.probe) inferInstance ∧
      DescriptiveHausdorffTopologyAxioms (NonemptyCompactDescribedSet S.probe) inferInstance ∧
      (DescriptiveHausdorffTopologyAxioms (CompactCompleteDescriptions S.probe) inferInstance ∧
        T2Space (CompactCompleteDescriptions S.probe)) :=
  ⟨descriptiveHausdorffTopologyAxioms_of_topologicalSpace _ _,
    descriptiveHausdorffTopologyAxioms_of_topologicalSpace _ _,
    ⟨descriptiveHausdorffTopologyAxioms_of_topologicalSpace _ _, inferInstance⟩⟩

/-! ### Indefinite descriptive distance and sequential probe families -/

/-- Squeeze convergence for indefinite descriptive proximity: whenever a sequence of pairs
$(A_k, B_k)$ of nonempty compactly-described sets satisfies $d_H^\Phi(A_k, B_k) \to 0$, their
descriptive proximity distance $d^\Phi(A_k, B_k)$ also converges to $0$. -/
theorem tendsto_descriptiveDist_zero_of_descriptiveHausdorffDist_zero {X : Type u} {n : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin n)) (A B : ℕ → Set X)
    (hAne : ∀ k, (A k).Nonempty) (hBne : ∀ k, (B k).Nonempty)
    (hcA : ∀ k, IsCompact (completeDescription Φ (A k)))
    (hcB : ∀ k, IsCompact (completeDescription Φ (B k)))
    (htend : Tendsto (fun k ↦ descriptiveHausdorffDist Φ (A k) (B k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ descriptiveDist Φ (A k) (B k)) atTop (𝓝 0) :=
  squeeze_zero (fun k ↦ descriptiveDist_nonneg Φ (A k) (B k))
    (fun k ↦ descriptiveDist_le_descriptiveHausdorffDist Φ (hAne k) (hBne k) (hcA k) (hcB k))
    htend

/-- Sequential multi-stage probe family $\boldsymbol{\Phi} = (\Phi_k)_{k \in \mathbb{N}}$ on $X$
modeling evolving or incomplete physical feature observations across stages $k \in \mathbb{N}$. -/
structure IndefiniteProbeFamily (X : Type u) (n : ℕ) where
  /-- Stage-$k$ probe map $\Phi_k : X \to \mathbb{R}^n$. -/
  probeSeq : ℕ → X → EuclideanSpace ℝ (Fin n)

/-- Canonical lifting of a static probe map $\Phi : X \to \mathbb{R}^n$ to a constant
`IndefiniteProbeFamily`. -/
def IndefiniteProbeFamily.ofStatic {X : Type u} {n : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin n)) : IndefiniteProbeFamily X n :=
  ⟨fun _ ↦ Φ⟩

@[simp]
theorem IndefiniteProbeFamily.ofStatic_probeSeq {X : Type u} {n : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (IndefiniteProbeFamily.ofStatic Φ).probeSeq k = Φ := by
  rfl

/-- Asymptotic descriptive distance $d^{\lim\boldsymbol{\Phi}}(A, B) =
\lim_{k \to \infty} d^{\Phi_k}(A, B)$ along an `IndefiniteProbeFamily`. -/
noncomputable def indefiniteDescriptiveDist {X : Type u} {n : ℕ}
    (P : IndefiniteProbeFamily X n) (A B : Set X) : ℝ :=
  limUnder atTop (fun k ↦ descriptiveDist (P.probeSeq k) A B)

theorem indefiniteDescriptiveDist_def {X : Type u} {n : ℕ}
    (P : IndefiniteProbeFamily X n) (A B : Set X) :
    indefiniteDescriptiveDist P A B =
      limUnder atTop (fun k ↦ descriptiveDist (P.probeSeq k) A B) := by
  rfl

/-- Two subsets $A, B \subseteq X$ are indefinitely descriptively near
($A \mathrel{\delta_{\lim\boldsymbol{\Phi}}} B$) when both are nonempty and their stagewise
descriptive distances converge to $0$: $\lim_{k \to \infty} d^{\Phi_k}(A, B) = 0$. -/
def IndefinitelyDescriptivelyNear {X : Type u} {n : ℕ}
    (P : IndefiniteProbeFamily X n) (A B : Set X) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧
    Tendsto (fun k ↦ descriptiveDist (P.probeSeq k) A B) atTop (𝓝 0)

@[simp]
theorem indefinitelyDescriptivelyNear_iff {X : Type u} {n : ℕ}
    {P : IndefiniteProbeFamily X n} {A B : Set X} :
    IndefinitelyDescriptivelyNear P A B ↔
      A.Nonempty ∧ B.Nonempty ∧
        Tendsto (fun k ↦ descriptiveDist (P.probeSeq k) A B) atTop (𝓝 0) := by
  rfl

theorem IndefinitelyDescriptivelyNear.indefiniteDescriptiveDist_eq_zero {X : Type u} {n : ℕ}
    {P : IndefiniteProbeFamily X n} {A B : Set X}
    (h : IndefinitelyDescriptivelyNear P A B) :
    indefiniteDescriptiveDist P A B = 0 :=
  h.2.2.limUnder_eq

@[simp]
theorem indefiniteDescriptiveDist_ofStatic {X : Type u} {n : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin n)) (A B : Set X) :
    indefiniteDescriptiveDist (IndefiniteProbeFamily.ofStatic Φ) A B = descriptiveDist Φ A B := by
  rw [indefiniteDescriptiveDist, IndefiniteProbeFamily.ofStatic]
  exact (tendsto_const_nhds (f := (atTop : Filter ℕ))
    (x := descriptiveDist Φ A B)).limUnder_eq

theorem indefinitelyDescriptivelyNear_ofStatic_iff {X : Type u} {n : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin n)) (A B : Set X) :
    IndefinitelyDescriptivelyNear (IndefiniteProbeFamily.ofStatic Φ) A B ↔
      DescriptivelyProximal Φ A B := by
  simp [IndefinitelyDescriptivelyNear, DescriptivelyProximal, IndefiniteProbeFamily.ofStatic]

/-- Saturn-ring particle-panel probe sequence on $\mathbb{T}^2$ whose measured charge/wavelength
features on panels $A$ and $B$ drift as $304 + (k + 1)^{-1}$ and $304 - (k + 1)^{-1}$. -/
noncomputable def saturnRingProbeFamily : IndefiniteProbeFamily TorusSurface 1 where
  probeSeq k p := by
    classical
    exact if p ∈ torusPanelA then EuclideanSpace.single 0 (304 + 1 / ((k : ℝ) + 1))
      else if p ∈ torusPanelB then EuclideanSpace.single 0 (304 - 1 / ((k : ℝ) + 1))
      else torusWavelengthProbe p

/-- Stagewise vs. asymptotic separation on the Saturn-ring torus model: at every finite observation
stage $k \in \mathbb{N}$, panels $A$ and $B$ fail static descriptive proximity
($d^{\Phi_k}(A, B) = 2 / (k + 1) > 0$), yet they are indefinitely descriptively near
($\lim_{k \to \infty} d^{\Phi_k}(A, B) = 0$). -/
theorem saturnRingPanels_indefinitelyNear_not_stagewise :
    (∀ k : ℕ, ¬ DescriptivelyProximal (saturnRingProbeFamily.probeSeq k) torusPanelA torusPanelB) ∧
      IndefinitelyDescriptivelyNear saturnRingProbeFamily torusPanelA torusPanelB := by
  classical
  have hAB : Disjoint torusPanelA torusPanelB :=
    disjoint_mkTorusPanel_of_Ico (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inl (by norm_num))
  have hdescA : ∀ k : ℕ, completeDescription (saturnRingProbeFamily.probeSeq k) torusPanelA =
      {EuclideanSpace.single 0 (304 + 1 / ((k : ℝ) + 1))} := fun k ↦ by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      simp [saturnRingProbeFamily, hp]
    · rintro rfl
      obtain ⟨p, hp⟩ := torusPanelA_nonempty
      exact ⟨p, hp, by simp [saturnRingProbeFamily, hp]⟩
  have hdescB : ∀ k : ℕ, completeDescription (saturnRingProbeFamily.probeSeq k) torusPanelB =
      {EuclideanSpace.single 0 (304 - 1 / ((k : ℝ) + 1))} := fun k ↦ by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hnotA : p ∉ torusPanelA := fun hA ↦ Set.disjoint_left.1 hAB hA hp
      simp [saturnRingProbeFamily, hnotA, hp]
    · rintro rfl
      obtain ⟨p, hp⟩ := torusPanelB_nonempty
      have hnotA : p ∉ torusPanelA := fun hA ↦ Set.disjoint_left.1 hAB hA hp
      exact ⟨p, hp, by simp [saturnRingProbeFamily, hnotA, hp]⟩
  have hdist : ∀ k : ℕ,
      descriptiveDist (saturnRingProbeFamily.probeSeq k) torusPanelA torusPanelB =
        2 / ((k : ℝ) + 1) := fun k ↦ by
    rw [descriptiveDist_of_completeDescription_singletons (hdescA k) (hdescB k),
      PiLp.dist_single_same, Real.dist_eq]
    have hsub : (304 + 1 / ((k : ℝ) + 1)) - (304 - 1 / ((k : ℝ) + 1)) =
        2 / ((k : ℝ) + 1) := by ring
    rw [hsub, abs_of_nonneg (by positivity)]
  refine ⟨fun k hk ↦ ?_, torusPanelA_nonempty, torusPanelB_nonempty, ?_⟩
  · have hpos : 0 < 2 / ((k : ℝ) + 1) := by positivity
    linarith [hk.2.2, hdist k]
  · simp_rw [hdist]
    have ht : Tendsto (fun k : ℕ ↦ (2 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact ht

end Papers.arxiv_2501_02585

end
