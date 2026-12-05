/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rayan Ibrahim, Allison H. Moore, "Methods
   for Analyzing RNA Pseudoknots via Chord Diagrams and Intersection Graphs", arXiv:2512.19939
   (v1), https://arxiv.org/abs/2512.19939v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_19939.ChordDiagrams
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Nat.Dist

/-!
# Chord Distance, $\tau$-Segments, Reduced $\tau$-Diagrams, and Persistence

Chord distance, $\tau$-near pairs and unobstructed chains, $\tau$-segments and augmented segments,
their `Finpartition`s of the chord set across all $\tau \in \mathbb{N}$ (including singleton parts
at $\tau = 0$ and coincidence with the augmented partition for $\tau \ge n$), all-or-nothing
crossing invariance between distinct $\tau$-segments, the $\tau$-segment and augmented segment
intersection graphs $G_\tau$ and $G_{\mathcal{A}}$, the reduced chord diagrams $D_\tau$ and
$D_{\mathcal{A}}$ with canonical intersection-graph isomorphisms, and monotone coarsening and the
persistence threshold $\tau_m$.

## Main declarations

- `Papers.arxiv_2512_19939.chordDist`, `Papers.arxiv_2512_19939.IsTauNear`,
  `Papers.arxiv_2512_19939.IsTauUnobstructedChain`, `Papers.arxiv_2512_19939.IsTauSegment`,
  `Papers.arxiv_2512_19939.IsAugSegment`:
  chord distance $d(c_1, c_2) = \max(|\ell_1 - \ell_2|, |r_1 - r_2|)$, $\tau$-near pairs,
  $\tau$-near unobstructed $k$-nestings / $k$-crossings, $\tau$-segments, and augmented segments.
- `Papers.arxiv_2512_19939.tauSegmentPartition`,
  `Papers.arxiv_2512_19939.augSegmentPartition`,
  `Papers.arxiv_2512_19939.mem_tauSegmentPartition_iff`,
  `Papers.arxiv_2512_19939.mem_augSegmentPartition_iff`,
  `Papers.arxiv_2512_19939.tauSegmentPartition_zero_parts`,
  `Papers.arxiv_2512_19939.tauSegmentPartition_eq_augSegmentPartition_of_le`:
  $\tau$-segment and augmented segment partitions of `D.arcs`, characterization of parts as
  `IsTauSegment` / `IsAugSegment` for all $\tau \in \mathbb{N}$, singleton chord characterization
  at $\tau = 0$, and stabilization at $\tau \ge n$.
- `Papers.arxiv_2512_19939.exists_areCrossing_tauSegments_iff_forall`,
  `Papers.arxiv_2512_19939.not_exists_areCrossing_tauSegments_iff_forall_without_ne`,
  `Papers.arxiv_2512_19939.tauSegmentGraph`,
  `Papers.arxiv_2512_19939.tauSegmentGraph_adj_iff_forall`,
  `Papers.arxiv_2512_19939.tauSegmentGraphZeroIso`,
  `Papers.arxiv_2512_19939.augSegmentGraph`,
  `Papers.arxiv_2512_19939.augSegmentGraph_adj_iff_forall`:
  all-or-nothing crossing theorem for distinct $\tau$-segments, explicit counterexample when
  $S_1 = S_2$ at $\tau = 1$, the intersection graphs $G_\tau$ and $G_{\mathcal{A}}$, and
  isomorphism `tauSegmentGraph D 0 ≃g intersectionGraph D`.
- `Papers.arxiv_2512_19939.tauSegmentRepChord`,
  `Papers.arxiv_2512_19939.reducedChordDiagramTau`,
  `Papers.arxiv_2512_19939.reducedChordDiagramAug`,
  `Papers.arxiv_2512_19939.intersectionGraphReducedTauIso`,
  `Papers.arxiv_2512_19939.intersectionGraphReducedAugIso`:
  reduced chord diagrams $D_\tau$ and $D_{\mathcal{A}}$ and canonical graph isomorphisms
  $\mathrm{intersectionGraph}(D_\tau) \simeq_g G_\tau$ and
  $\mathrm{intersectionGraph}(D_{\mathcal{A}}) \simeq_g G_{\mathcal{A}}$.
- `Papers.arxiv_2512_19939.tauSegmentPartition_mono`, `Papers.arxiv_2512_19939.tauMax`,
  `Papers.arxiv_2512_19939.one_le_tauMax`,
  `Papers.arxiv_2512_19939.tauSegmentPartition_tauMax`,
  `Papers.arxiv_2512_19939.tauSegmentPartition_eq_augSegmentPartition_of_tauMax_le`,
  `Papers.arxiv_2512_19939.tauMax_min`, `Papers.arxiv_2512_19939.tauMax_le_max_one`:
  monotone coarsening of $\tau$-segment partitions and persistence threshold $\tau_m$.

## Source correspondence

- `Modeling_RNA_arxiv1.tex` (`arXiv:2512.19939v1`, Sections 3.1 and
  4.1):
  - Section 3.1 (`\label{subsec:taureduction}`, lines 348–370): `chordDist`, `IsTauNear`,
    `IsTauUnobstructedChain`, `IsTauSegment`, `IsAugSegment`, `tauSegmentPartition`,
    `augSegmentPartition`, `tauSegmentPartition_zero_parts`,
    `mem_tauSegmentPartition_zero_parts_iff`, `tauSegmentGraphZeroIso` (explaining why
    Definition 3.2 `\label{def:pseudoknot-tau}` sets $G_{\tau=0} := G_{\mathcal{S}}$, since the
    pure distance-threshold partition at $\tau = 0$ has singleton parts `{c}` and therefore
    `tauSegmentGraph D 0 ≃g intersectionGraph D`), `\label{thm:tau-segment}`
    (`exists_areCrossing_tauSegments_iff_forall`,
    `not_exists_areCrossing_tauSegments_iff_forall_without_ne`), `tauSegmentGraph`,
    `augSegmentGraph`, `reducedChordDiagramTau`, `reducedChordDiagramAug`,
    `intersectionGraphReducedTauIso`, `intersectionGraphReducedAugIso`.
  - Section 4.1 (lines 492–496): `tauSegmentPartition_mono`,
    `exists_tauSegmentPartition_eq_augSegmentPartition`, `tauMax`, `one_le_tauMax`,
    `tauSegmentPartition_tauMax`, `tauSegmentPartition_eq_augSegmentPartition_of_tauMax_le`,
    `tauMax_min`, `tauMax_le_max_one`.

## Formalization notes

- In Theorem 3.1 (`\label{thm:tau-segment}`, `Modeling_RNA_arxiv1.tex`, lines 359–361), the
  text states that for $S_1, S_2 \in \mathcal{S}_\tau$, if some $c \in S_1$ crosses some
  $c' \in S_2$, then every $c \in S_1$ crosses every $c' \in S_2$, leaving $S_1 \neq S_2$
  implicit (as proved analogously to Theorem 2.8). Because a single
  $\tau$-segment can be a $k$-crossing ($k \ge 2$) when $\tau \ge 1$, the hypothesis $S_1 \neq S_2$
  is genuinely required: `not_exists_areCrossing_tauSegments_iff_forall_without_ne` disproves the
  statement without $S_1 \neq S_2$ at $\tau = 1$ on `crossingWitnessPartialMatching` (whose single
  $1$-segment `{(0, 2), (1, 3)}` contains crossing chords `(0, 2)` and `(1, 3)`, while `(0, 2)`
  does not cross itself). Thus `exists_areCrossing_tauSegments_iff_forall` includes `hne : S₁ ≠ S₂`.
-/

@[expose] public section

namespace Papers.arxiv_2512_19939

open Finset SimpleGraph TauCeti

/-! ### Chord distance, $\tau$-near pairs, and $\tau$-segments -/

section ChordDistAndTauNear

variable {n b : ℕ}

/-- The **chord distance** $d(c_1, c_2) = \max(|\ell_1 - \ell_2|, |r_1 - r_2|)$ between two chords
`c₁ = (ℓ₁, r₁)` and `c₂ = (ℓ₂, r₂)`. -/
def chordDist (c₁ c₂ : Fin n × Fin n) : ℕ :=
  max (Nat.dist c₁.1 c₂.1) (Nat.dist c₁.2 c₂.2)

/-- Unfolding lemma for `chordDist`. -/
theorem chordDist_def (c₁ c₂ : Fin n × Fin n) :
    chordDist c₁ c₂ = max (Nat.dist c₁.1 c₂.1) (Nat.dist c₁.2 c₂.2) :=
  rfl

@[simp]
theorem chordDist_self (c : Fin n × Fin n) : chordDist c c = 0 := by
  simp [chordDist_def]

/-- Symmetry of `chordDist`. -/
theorem chordDist_comm (c₁ c₂ : Fin n × Fin n) : chordDist c₁ c₂ = chordDist c₂ c₁ := by
  simp only [chordDist_def, Nat.dist_comm]

/-- Every pair of chords on `Fin n` has chord distance at most `n`. -/
theorem chordDist_le (c₁ c₂ : Fin n × Fin n) : chordDist c₁ c₂ ≤ n := by
  have h1 : Nat.dist c₁.1 c₂.1 ≤ n := by
    have := c₁.1.isLt; have := c₂.1.isLt; simp only [Nat.dist]; omega
  have h2 : Nat.dist c₁.2 c₂.2 ≤ n := by
    have := c₁.2.isLt; have := c₂.2.isLt; simp only [Nat.dist]; omega
  exact max_le h1 h2

/-- Two chords `c₁, c₂` are **$\tau$-near** in `D` if they nest or cross, satisfy
`chordDist c₁ c₂ ≤ τ`, and are not chord obstructed in `D`. -/
def IsTauNear (D : PartialMatching n b) (τ : ℕ) (c₁ c₂ : Fin n × Fin n) : Prop :=
  (AreNesting c₁ c₂ ∨ AreCrossing c₁ c₂) ∧ chordDist c₁ c₂ ≤ τ ∧ ¬ IsChordObstructed D c₁ c₂

/-- Unfolding lemma for `IsTauNear`. -/
theorem isTauNear_def (D : PartialMatching n b) (τ : ℕ) (c₁ c₂ : Fin n × Fin n) :
    IsTauNear D τ c₁ c₂ ↔
      (AreNesting c₁ c₂ ∨ AreCrossing c₁ c₂) ∧
        chordDist c₁ c₂ ≤ τ ∧ ¬ IsChordObstructed D c₁ c₂ :=
  Iff.rfl

/-- Decidable instance for `IsTauNear`. -/
instance decidableIsTauNear (D : PartialMatching n b) (τ : ℕ) (c₁ c₂ : Fin n × Fin n) :
    Decidable (IsTauNear D τ c₁ c₂) :=
  inferInstanceAs (Decidable
    ((AreNesting c₁ c₂ ∨ AreCrossing c₁ c₂) ∧ chordDist c₁ c₂ ≤ τ ∧ ¬ IsChordObstructed D c₁ c₂))

/-- Symmetry of `IsTauNear`. -/
theorem IsTauNear.symm {D : PartialMatching n b} {τ : ℕ} {c₁ c₂ : Fin n × Fin n}
    (h : IsTauNear D τ c₁ c₂) : IsTauNear D τ c₂ c₁ :=
  ⟨h.1.imp AreNesting.symm AreCrossing.symm, chordDist_comm c₁ c₂ ▸ h.2.1,
    fun hobs ↦ h.2.2 hobs.symm⟩

/-- Monotonicity of `IsTauNear` in the distance threshold `τ`. -/
theorem IsTauNear.mono {D : PartialMatching n b} {τ₁ τ₂ : ℕ} {c₁ c₂ : Fin n × Fin n}
    (hle : τ₁ ≤ τ₂) (h : IsTauNear D τ₁ c₁ c₂) : IsTauNear D τ₂ c₁ c₂ :=
  ⟨h.1, h.2.1.trans hle, h.2.2⟩

/-- `IsTauNear` is irreflexive. -/
theorem not_isTauNear_self (D : PartialMatching n b) (τ : ℕ) (c : Fin n × Fin n) :
    ¬ IsTauNear D τ c c := by
  rintro ⟨hn | hc, _, _⟩
  · exact not_areNesting_self c hn
  · exact not_areCrossing_self c hc

/-- At `τ = 0`, no two chords can be $0$-near because nested or crossed chords have distinct left
endpoints and hence positive `chordDist`. -/
theorem not_isTauNear_zero (D : PartialMatching n b) (c₁ c₂ : Fin n × Fin n) :
    ¬ IsTauNear D 0 c₁ c₂ := by
  rintro ⟨hrel, hd, _⟩
  have hne : (c₁.1 : ℕ) ≠ c₂.1 := by
    rcases hrel with hn | hc
    · rcases (areNesting_def c₁ c₂).mp hn with ⟨h, _, _⟩ | ⟨h, _, _⟩
      · exact Fin.val_ne_of_ne h.ne
      · exact Fin.val_ne_of_ne h.ne'
    · rcases (areCrossing_def c₁ c₂).mp hc with ⟨h, _, _⟩ | ⟨h, _, _⟩
      · exact Fin.val_ne_of_ne h.ne
      · exact Fin.val_ne_of_ne h.ne'
  rw [chordDist_def] at hd
  have hd0 : Nat.dist c₁.1 c₂.1 ≤ 0 := (le_max_left _ _).trans hd
  simp only [Nat.dist] at hd0
  omega

/-- A nonempty subset `S ⊆ D.arcs` forms a **$\tau$-near unobstructed chain** ($\tau$-near
$k$-nesting or $\tau$-near $k$-crossing, with $k = |S|$) when `S` is a $k$-nesting or $k$-crossing
whose consecutive chords in left-endpoint order are $\tau$-near. -/
def IsTauUnobstructedChain (D : PartialMatching n b) (τ : ℕ) (S : Finset (Fin n × Fin n)) : Prop :=
  S.Nonempty ∧ S ⊆ D.arcs ∧ (IsKNesting S.card S ∨ IsKCrossing S.card S) ∧
    ∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁.1 < c₂.1 → (∀ c ∈ S, c.1 ≤ c₁.1 ∨ c₂.1 ≤ c.1) →
      IsTauNear D τ c₁ c₂

/-- Unfolding lemma for `IsTauUnobstructedChain`. -/
theorem isTauUnobstructedChain_def (D : PartialMatching n b) (τ : ℕ)
    (S : Finset (Fin n × Fin n)) :
    IsTauUnobstructedChain D τ S ↔
      S.Nonempty ∧ S ⊆ D.arcs ∧ (IsKNesting S.card S ∨ IsKCrossing S.card S) ∧
        ∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁.1 < c₂.1 → (∀ c ∈ S, c.1 ≤ c₁.1 ∨ c₂.1 ≤ c.1) →
          IsTauNear D τ c₁ c₂ :=
  Iff.rfl

/-- Decidable instance for `IsTauUnobstructedChain`. -/
instance decidableIsTauUnobstructedChain (D : PartialMatching n b) (τ : ℕ)
    (S : Finset (Fin n × Fin n)) : Decidable (IsTauUnobstructedChain D τ S) :=
  decidable_of_iff
    (S ≠ ∅ ∧ S ⊆ D.arcs ∧ (IsKNesting S.card S ∨ IsKCrossing S.card S) ∧
      ∀ c₁ ∈ S, ∀ c₂ ∈ S, AreConsecutiveChords S c₁ c₂ → IsTauNear D τ c₁ c₂)
    (by
      rw [isTauUnobstructedChain_def, Finset.nonempty_iff_ne_empty]
      refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
        ⟨fun h c₁ hc₁ c₂ hc₂ hlt hcon ↦ h c₁ hc₁ c₂ hc₂ ⟨hc₁, hc₂, hlt, hcon⟩,
         fun h c₁ _ c₂ _ hcon ↦ h c₁ hcon.1 c₂ hcon.2.1 hcon.2.2.1 hcon.2.2.2⟩)

/-- A **$\tau$-segment** of `D` is a maximal $\tau$-near $k$-nesting or $\tau$-near $k$-crossing in
`D.arcs`. -/
def IsTauSegment (D : PartialMatching n b) (τ : ℕ) (S : Finset (Fin n × Fin n)) : Prop :=
  Maximal (IsTauUnobstructedChain D τ) S

/-- Unfolding lemma for `IsTauSegment`. -/
theorem isTauSegment_def (D : PartialMatching n b) (τ : ℕ) (S : Finset (Fin n × Fin n)) :
    IsTauSegment D τ S ↔ Maximal (IsTauUnobstructedChain D τ) S :=
  Iff.rfl

/-- An **augmented segment** of `D` is a maximal non-chord-obstructed $k$-nesting or $k$-crossing
in `D.arcs` (realized by `IsTauSegment D n`). -/
def IsAugSegment (D : PartialMatching n b) (S : Finset (Fin n × Fin n)) : Prop :=
  IsTauSegment D n S

/-- Unfolding lemma for `IsAugSegment`. -/
theorem isAugSegment_def (D : PartialMatching n b) (S : Finset (Fin n × Fin n)) :
    IsAugSegment D S ↔ IsTauSegment D n S :=
  Iff.rfl

end ChordDistAndTauNear

/-! ### One-step $\tau$-adjacency and the $\tau$-segment partition -/

section TauStepAndPartition

variable {n b : ℕ}

/-- One-step $\tau$-segment adjacency between consecutive chords in left-endpoint order. -/
def TauStep (D : PartialMatching n b) (τ : ℕ) (c₁ c₂ : Fin n × Fin n) : Prop :=
  c₁ ∈ D.arcs ∧ c₂ ∈ D.arcs ∧ c₁.1 < c₂.1 ∧ IsTauNear D τ c₁ c₂

/-- Unfolding lemma for `TauStep`. -/
theorem tauStep_def (D : PartialMatching n b) (τ : ℕ) (c₁ c₂ : Fin n × Fin n) :
    TauStep D τ c₁ c₂ ↔ c₁ ∈ D.arcs ∧ c₂ ∈ D.arcs ∧ c₁.1 < c₂.1 ∧ IsTauNear D τ c₁ c₂ :=
  Iff.rfl

/-- Decidable instance for `TauStep`. -/
instance decidableTauStep (D : PartialMatching n b) (τ : ℕ) (c₁ c₂ : Fin n × Fin n) :
    Decidable (TauStep D τ c₁ c₂) :=
  inferInstanceAs (Decidable (c₁ ∈ D.arcs ∧ c₂ ∈ D.arcs ∧ c₁.1 < c₂.1 ∧ IsTauNear D τ c₁ c₂))

/-- Every chord `c₁` has at most one successor `c₂` under `TauStep D τ`. -/
theorem tauStep_unique_right {D : PartialMatching n b} {τ : ℕ} {c₁ c₂ c₃ : Fin n × Fin n}
    (h12 : TauStep D τ c₁ c₂) (h13 : TauStep D τ c₁ c₃) : c₂ = c₃ := by
  by_contra hne
  rcases lt_or_gt_of_ne (fst_ne_fst_of_mem_arcs_ne h12.2.1 h13.2.1 hne) with h23 | h32
  · apply h13.2.2.2.2.2
    refine (isChordObstructed_def D c₁ c₃).mpr
      ⟨c₂, h12.2.1, Or.inl ((mem_chordBetweenSet_iff c₁ c₃ c₂.1).mpr (Or.inl ?_))⟩
    rw [Set.uIoo_of_lt h13.2.2.1]
    exact ⟨h12.2.2.1, h23⟩
  · apply h12.2.2.2.2.2
    refine (isChordObstructed_def D c₁ c₂).mpr
      ⟨c₃, h13.2.1, Or.inl ((mem_chordBetweenSet_iff c₁ c₂ c₃.1).mpr (Or.inl ?_))⟩
    rw [Set.uIoo_of_lt h12.2.2.1]
    exact ⟨h13.2.2.1, h32⟩

/-- Every chord `c₃` has at most one predecessor `c₁` under `TauStep D τ`. -/
theorem tauStep_unique_left {D : PartialMatching n b} {τ : ℕ} {c₁ c₂ c₃ : Fin n × Fin n}
    (h13 : TauStep D τ c₁ c₃) (h23 : TauStep D τ c₂ c₃) : c₁ = c₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne (fst_ne_fst_of_mem_arcs_ne h13.1 h23.1 hne) with h12 | h21
  · apply h13.2.2.2.2.2
    refine (isChordObstructed_def D c₁ c₃).mpr
      ⟨c₂, h23.1, Or.inl ((mem_chordBetweenSet_iff c₁ c₃ c₂.1).mpr (Or.inl ?_))⟩
    rw [Set.uIoo_of_lt h13.2.2.1]
    exact ⟨h12, h23.2.2.1⟩
  · apply h23.2.2.2.2.2
    refine (isChordObstructed_def D c₂ c₃).mpr
      ⟨c₁, h13.1, Or.inl ((mem_chordBetweenSet_iff c₂ c₃ c₁.1).mpr (Or.inl ?_))⟩
    rw [Set.uIoo_of_lt h23.2.2.1]
    exact ⟨h21, h13.2.2.1⟩

private theorem tauStep_trans_rel {D : PartialMatching n b} {τ : ℕ} {a b c : Fin n × Fin n}
    (hab : TauStep D τ a b) (hbc : TauStep D τ b c) :
    (AreNesting a b ∧ AreNesting b c ∧ c.2 < b.2 ∧ b.2 < a.2) ∨
      (AreCrossing a b ∧ AreCrossing b c ∧ a.2 < b.2 ∧ b.2 < c.2) := by
  have hac_ne : a ≠ c := fun h ↦ lt_asymm hab.2.2.1 (h ▸ hbc.2.2.1)
  have hca2 : c.2 ≠ a.2 := snd_ne_snd_of_mem_arcs_ne hbc.2.1 hab.1 hac_ne.symm
  rcases hab.2.2.2.1 with hnab | hcab <;> rcases hbc.2.2.2.1 with hnbc | hcbc
  · rcases (areNesting_def a b).mp hnab with ⟨_, _, hrab⟩ | ⟨h', _, _⟩
    · rcases (areNesting_def b c).mp hnbc with ⟨_, _, hrbc⟩ | ⟨h', _, _⟩
      · exact Or.inl ⟨hnab, hnbc, hrbc, hrab⟩
      · exact absurd hbc.2.2.1 (lt_asymm h')
    · exact absurd hab.2.2.1 (lt_asymm h')
  · rcases (areNesting_def a b).mp hnab with ⟨_, _, hrab⟩ | ⟨h', _, _⟩
    · rcases (areCrossing_def b c).mp hcbc with ⟨_, _, hrbc⟩ | ⟨h', _, _⟩
      · exfalso
        rcases lt_or_gt_of_ne hca2 with hca2' | hac2'
        · exact hab.2.2.2.2.2 ((isChordObstructed_def D a b).mpr
            ⟨c, hbc.2.1, Or.inr ((mem_chordBetweenSet_iff a b c.2).mpr
              (Or.inr ((Set.uIoo_of_gt hrab).symm ▸ ⟨hrbc, hca2'⟩)))⟩)
        · exact hbc.2.2.2.2.2 ((isChordObstructed_def D b c).mpr
            ⟨a, hab.1, Or.inr ((mem_chordBetweenSet_iff b c a.2).mpr
              (Or.inr ((Set.uIoo_of_lt hrbc).symm ▸ ⟨hrab, hac2'⟩)))⟩)
      · exact absurd hbc.2.2.1 (lt_asymm h')
    · exact absurd hab.2.2.1 (lt_asymm h')
  · rcases (areCrossing_def a b).mp hcab with ⟨_, _, hrab⟩ | ⟨h', _, _⟩
    · rcases (areNesting_def b c).mp hnbc with ⟨_, _, hrbc⟩ | ⟨h', _, _⟩
      · exfalso
        rcases lt_or_gt_of_ne hca2 with hca2' | hac2'
        · exact hbc.2.2.2.2.2 ((isChordObstructed_def D b c).mpr
            ⟨a, hab.1, Or.inr ((mem_chordBetweenSet_iff b c a.2).mpr
              (Or.inr ((Set.uIoo_of_gt hrbc).symm ▸ ⟨hca2', hrab⟩)))⟩)
        · exact hab.2.2.2.2.2 ((isChordObstructed_def D a b).mpr
            ⟨c, hbc.2.1, Or.inr ((mem_chordBetweenSet_iff a b c.2).mpr
              (Or.inr ((Set.uIoo_of_lt hrab).symm ▸ ⟨hac2', hrbc⟩)))⟩)
      · exact absurd hbc.2.2.1 (lt_asymm h')
    · exact absurd hab.2.2.1 (lt_asymm h')
  · rcases (areCrossing_def a b).mp hcab with ⟨_, _, hrab⟩ | ⟨h', _, _⟩
    · rcases (areCrossing_def b c).mp hcbc with ⟨_, _, hrbc⟩ | ⟨h', _, _⟩
      · exact Or.inr ⟨hcab, hcbc, hrab, hrbc⟩
      · exact absurd hbc.2.2.1 (lt_asymm h')
    · exact absurd hab.2.2.1 (lt_asymm h')

private theorem rtc_tauStep_confluence_left {D : PartialMatching n b} {τ : ℕ}
    {a b c : Fin n × Fin n}
    (h1 : Relation.ReflTransGen (TauStep D τ) a b)
    (h2 : Relation.ReflTransGen (TauStep D τ) c b) :
    Relation.ReflTransGen (TauStep D τ) a c ∨ Relation.ReflTransGen (TauStep D τ) c a := by
  induction h2 generalizing a with
  | refl => exact Or.inl h1
  | @tail d e hcd hde ih =>
    rcases Relation.ReflTransGen.cases_tail h1 with rfl | ⟨u, hau, hue⟩
    · exact Or.inr (hcd.tail hde)
    · have hu : u = d := tauStep_unique_left hue hde
      subst hu
      exact ih hau

private theorem rtc_tauStep_confluence_right {D : PartialMatching n b} {τ : ℕ}
    {a b c : Fin n × Fin n}
    (h1 : Relation.ReflTransGen (TauStep D τ) b a)
    (h2 : Relation.ReflTransGen (TauStep D τ) b c) :
    Relation.ReflTransGen (TauStep D τ) a c ∨ Relation.ReflTransGen (TauStep D τ) c a := by
  induction h1 generalizing c with
  | refl => exact Or.inl h2
  | @tail d e hbd hde ih =>
    rcases ih h2 with hdc | hcd
    · rcases Relation.ReflTransGen.cases_head hdc with rfl | ⟨w, hdw, hwc⟩
      · exact Or.inr (Relation.ReflTransGen.single hde)
      · have hw : e = w := tauStep_unique_right hde hdw
        subst hw
        exact Or.inl hwc
    · exact Or.inr (hcd.tail hde)

/-- Equivalence under `TauStep D τ` holds iff one chord reaches the other by a directed
`Relation.ReflTransGen (TauStep D τ)` chain. -/
theorem eqvGen_tauStep_iff_rtc {D : PartialMatching n b} {τ : ℕ} {x y : Fin n × Fin n} :
    Relation.EqvGen (TauStep D τ) x y ↔
      Relation.ReflTransGen (TauStep D τ) x y ∨ Relation.ReflTransGen (TauStep D τ) y x := by
  constructor
  · intro h
    induction h with
    | rel a b hab => exact Or.inl (Relation.ReflTransGen.single hab)
    | refl a => exact Or.inl Relation.ReflTransGen.refl
    | symm a b _ ih => exact Or.symm ih
    | trans a b c _ _ ih1 ih2 =>
      rcases ih1 with h1 | h1 <;> rcases ih2 with h2 | h2
      · exact Or.inl (h1.trans h2)
      · exact rtc_tauStep_confluence_left h1 h2
      · exact rtc_tauStep_confluence_right h1 h2
      · exact Or.inr (h2.trans h1)
  · rintro (h | h)
    · induction h with
      | refl => exact Relation.EqvGen.refl _
      | tail _ hbc ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ hbc)
    · induction h with
      | refl => exact Relation.EqvGen.refl _
      | tail _ hbc ih =>
        exact Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hbc)) ih

private theorem rtc_tauStep_rel {D : PartialMatching n b} {τ : ℕ} {x y : Fin n × Fin n}
    (h : Relation.ReflTransGen (TauStep D τ) x y) (hne : x ≠ y) :
    x ∈ D.arcs ∧ y ∈ D.arcs ∧ x.1 < y.1 ∧
      (∀ w, TauStep D τ x w →
        (AreNesting x w → AreNesting x y ∧ y.2 < x.2) ∧
        (AreCrossing x w → AreCrossing x y ∧ x.2 < y.2)) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact (hne rfl).elim
  | @head a u hau huy ih =>
    rcases eq_or_ne u y with rfl | huy_ne
    · refine ⟨hau.1, hau.2.1, hau.2.2.1, fun w haw ↦ ?_⟩
      have hwu : w = u := tauStep_unique_right haw hau
      subst hwu
      refine ⟨fun hn ↦ ?_, fun hc ↦ ?_⟩
      · rcases (areNesting_def a w).mp hn with ⟨_, _, hr⟩ | ⟨h', _, _⟩
        · exact ⟨hn, hr⟩
        · exact absurd hau.2.2.1 (lt_asymm h')
      · rcases (areCrossing_def a w).mp hc with ⟨_, _, hr⟩ | ⟨h', _, _⟩
        · exact ⟨hc, hr⟩
        · exact absurd hau.2.2.1 (lt_asymm h')
    · obtain ⟨_, hy, hul, hprop⟩ := ih huy_ne
      obtain ⟨v, huv, _⟩ := (Relation.ReflTransGen.cases_head huy).resolve_left huy_ne
      refine ⟨hau.1, hy, hau.2.2.1.trans hul, fun w haw ↦ ?_⟩
      have hwu : w = u := tauStep_unique_right haw hau
      subst hwu
      obtain ⟨hnab, hnbc, _, hua2⟩ | ⟨hcab, hcbc, hau2, _⟩ := tauStep_trans_rel hau huv
      · refine ⟨fun _ ↦ ?_, fun hc ↦ absurd hnab (not_areNesting_of_areCrossing hc)⟩
        obtain ⟨_, hyw2⟩ := (hprop v huv).1 hnbc
        have hya2 : y.2 < a.2 := hyw2.trans hua2
        exact ⟨(areNesting_def a y).mpr
          (Or.inl ⟨hau.2.2.1.trans hul, left_lt_right_of_mem_arcs hy, hya2⟩), hya2⟩
      · refine ⟨fun hn ↦ absurd hn (not_areNesting_of_areCrossing hcab), fun _ ↦ ?_⟩
        obtain ⟨hcruy, hwy2⟩ := (hprop v huv).2 hcbc
        have hay2 : a.2 < y.2 := hau2.trans hwy2
        have hy1_lt_w2 : y.1 < w.2 := by
          rcases (areCrossing_def w y).mp hcruy with ⟨_, hyw, _⟩ | ⟨h', _, _⟩
          · exact hyw
          · exact absurd hul (lt_asymm h')
        have hy1_lt_a2 : y.1 < a.2 := by
          by_contra! ha2_le_y1
          have ha2_lt_y1 : a.2 < y.1 :=
            lt_of_le_of_ne ha2_le_y1 (fst_ne_snd_of_mem_arcs hy hau.1).symm
          exact hau.2.2.2.2.2 ((isChordObstructed_def D a w).mpr
            ⟨y, hy, Or.inl ((mem_chordBetweenSet_iff a w y.1).mpr
              (Or.inr ((Set.uIoo_of_lt hau2).symm ▸ ⟨ha2_lt_y1, hy1_lt_w2⟩)))⟩)
        exact ⟨(areCrossing_def a y).mpr
          (Or.inl ⟨hau.2.2.1.trans hul, hy1_lt_a2, hay2⟩), hay2⟩

/-- Any two chords `x, y` in a $\tau$-near unobstructed chain `T` with `x.1 < y.1` are joined by
a directed `Relation.ReflTransGen (TauStep D τ)` chain. -/
theorem rtc_tauStep_of_isTauUnobstructedChain {D : PartialMatching n b} {τ : ℕ}
    {T : Finset (Fin n × Fin n)} (hT : IsTauUnobstructedChain D τ T) {x y : Fin n × Fin n}
    (hxT : x ∈ T) (hyT : y ∈ T) (hxy : x.1 < y.1) :
    Relation.ReflTransGen (TauStep D τ) x y := by
  have hchain : ∀ (m : ℕ) (u v : Fin n × Fin n), u ∈ T → v ∈ T → u.1 < v.1 →
      (T.filter fun z ↦ u.1 < z.1 ∧ z.1 < v.1).card = m →
      Relation.ReflTransGen (TauStep D τ) u v := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro u v huT hvT huv hcard
      by_cases hm0 : m = 0
      · subst hm0
        rw [Finset.card_eq_zero] at hcard
        have hnear : IsTauNear D τ u v := by
          refine hT.2.2.2 u huT v hvT huv fun z hzT ↦ ?_
          by_contra! hbetween
          have hmem : z ∈ T.filter fun w ↦ u.1 < w.1 ∧ w.1 < v.1 :=
            Finset.mem_filter.mpr ⟨hzT, hbetween⟩
          rw [hcard] at hmem
          exact Finset.notMem_empty _ hmem
        exact Relation.ReflTransGen.single ⟨hT.2.1 huT, hT.2.1 hvT, huv, hnear⟩
      · obtain ⟨z, hzF⟩ := Finset.card_ne_zero.mp (hcard ▸ hm0)
        rw [Finset.mem_filter] at hzF
        have hsub1 : (T.filter fun w ↦ u.1 < w.1 ∧ w.1 < z.1) ⊂
            (T.filter fun w ↦ u.1 < w.1 ∧ w.1 < v.1) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun w hw ↦ ?_, fun heq ↦ ?_⟩
          · rw [Finset.mem_filter] at hw ⊢
            exact ⟨hw.1, hw.2.1, hw.2.2.trans hzF.2.2⟩
          · have hzmem : z ∈ T.filter fun w ↦ u.1 < w.1 ∧ w.1 < v.1 :=
              Finset.mem_filter.mpr hzF
            rw [← heq, Finset.mem_filter] at hzmem
            exact lt_irrefl _ hzmem.2.2
        have hsub2 : (T.filter fun w ↦ z.1 < w.1 ∧ w.1 < v.1) ⊂
            (T.filter fun w ↦ u.1 < w.1 ∧ w.1 < v.1) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun w hw ↦ ?_, fun heq ↦ ?_⟩
          · rw [Finset.mem_filter] at hw ⊢
            exact ⟨hw.1, hzF.2.1.trans hw.2.1, hw.2.2⟩
          · have hzmem : z ∈ T.filter fun w ↦ u.1 < w.1 ∧ w.1 < v.1 :=
              Finset.mem_filter.mpr hzF
            rw [← heq, Finset.mem_filter] at hzmem
            exact lt_irrefl _ hzmem.2.1
        exact (ih _ (hcard ▸ Finset.card_lt_card hsub1) u z huT hzF.1 hzF.2.1 rfl).trans
          (ih _ (hcard ▸ Finset.card_lt_card hsub2) z v hzF.1 hvT hzF.2.2 rfl)
  exact hchain _ x y hxT hyT hxy rfl

/-- Equivalence relation on chords generated by `TauStep D τ`. -/
def tauRel (D : PartialMatching n b) (τ : ℕ) (c₁ c₂ : Fin n × Fin n) : Prop :=
  Relation.EqvGen (TauStep D τ) c₁ c₂

/-- Unfolding lemma for `tauRel`. -/
theorem tauRel_def (D : PartialMatching n b) (τ : ℕ) (c₁ c₂ : Fin n × Fin n) :
    tauRel D τ c₁ c₂ ↔ Relation.EqvGen (TauStep D τ) c₁ c₂ :=
  Iff.rfl

/-- `tauRel D τ` is an equivalence relation on `Fin n × Fin n`. -/
theorem tauRel_equivalence (D : PartialMatching n b) (τ : ℕ) : Equivalence (tauRel D τ) where
  refl _ := Relation.EqvGen.refl _
  symm h := Relation.EqvGen.symm _ _ h
  trans h1 h2 := Relation.EqvGen.trans _ _ _ h1 h2

/-- Setoid whose equivalence classes on `D.arcs` are the $\tau$-segments of `D`. -/
def tauSetoid (D : PartialMatching n b) (τ : ℕ) : Setoid (Fin n × Fin n) :=
  ⟨tauRel D τ, tauRel_equivalence D τ⟩

@[simp]
theorem tauSetoid_r_iff (D : PartialMatching n b) (τ : ℕ) (c₁ c₂ : Fin n × Fin n) :
    (tauSetoid D τ).r c₁ c₂ ↔ Relation.EqvGen (TauStep D τ) c₁ c₂ :=
  Iff.rfl

/-- The **$\tau$-segment partition** $\mathcal{S}_\tau$ of `D.arcs` as a `Finpartition D.arcs`. -/
noncomputable def tauSegmentPartition (D : PartialMatching n b) (τ : ℕ) : Finpartition D.arcs := by
  classical
  exact Finpartition.ofSetSetoid (tauSetoid D τ) D.arcs

/-- Membership characterization for `(tauSegmentPartition D τ).parts` in terms of `tauSetoid D τ`
equivalence classes. -/
theorem mem_tauSegmentPartition_parts_iff_exists (D : PartialMatching n b) (τ : ℕ)
    (S : Finset (Fin n × Fin n)) :
    S ∈ (tauSegmentPartition D τ).parts ↔
      ∃ a ∈ D.arcs,
        S = @Finset.filter _ (fun c ↦ (tauSetoid D τ).r a c) (Classical.decPred _) D.arcs := by
  classical
  simp only [tauSegmentPartition, Finpartition.ofSetSetoid_parts, Finset.mem_image]
  constructor
  · rintro ⟨a, haD, rfl⟩
    refine ⟨a, haD, ?_⟩
    ext c
    simp only [Finset.mem_filter]
  · rintro ⟨a, haD, rfl⟩
    refine ⟨a, haD, ?_⟩
    ext c
    simp only [Finset.mem_filter]

/-- Membership characterization inside any part `T ∈ (tauSegmentPartition D τ).parts` containing
`u₀`. -/
theorem mem_part_tauSegmentPartition_iff {D : PartialMatching n b} {τ : ℕ}
    {T : Finset (Fin n × Fin n)} {u₀ : Fin n × Fin n}
    (hT : T ∈ (tauSegmentPartition D τ).parts) (hu₀ : u₀ ∈ T) (z : Fin n × Fin n) :
    z ∈ T ↔ z ∈ D.arcs ∧ Relation.EqvGen (TauStep D τ) u₀ z := by
  classical
  obtain ⟨a, _, rfl⟩ := (mem_tauSegmentPartition_parts_iff_exists D τ T).mp hT
  rw [Finset.mem_filter, tauSetoid_r_iff] at hu₀ ⊢
  exact ⟨fun ⟨hzD, haz⟩ ↦ ⟨hzD, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hu₀.2) haz⟩,
    fun ⟨hzD, hu₀z⟩ ↦ ⟨hzD, Relation.EqvGen.trans _ _ _ hu₀.2 hu₀z⟩⟩

/-- The **augmented segment partition** $\mathcal{S}_{\mathcal{A}}$ of `D.arcs`, defined as
`tauSegmentPartition D n`. -/
noncomputable def augSegmentPartition (D : PartialMatching n b) : Finpartition D.arcs :=
  tauSegmentPartition D n

/-- Unfolding lemma for `augSegmentPartition`. -/
theorem augSegmentPartition_def (D : PartialMatching n b) :
    augSegmentPartition D = tauSegmentPartition D n :=
  rfl

private theorem tauStep_nesting_iff {D : PartialMatching n b} {τ : ℕ} {a b c : Fin n × Fin n}
    (hab : TauStep D τ a b) (hbc : TauStep D τ b c) :
    AreNesting a b ↔ AreNesting b c := by
  obtain ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩ := tauStep_trans_rel hab hbc
  · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
  · exact ⟨fun hn ↦ absurd hn (not_areNesting_of_areCrossing h1),
      fun hn ↦ absurd hn (not_areNesting_of_areCrossing h2)⟩

private theorem rtc_tauStep_step_nesting_iff {D : PartialMatching n b} {τ : ℕ}
    {m w p z : Fin n × Fin n} (hmp : Relation.ReflTransGen (TauStep D τ) m p)
    (hmw : TauStep D τ m w) (hpz : TauStep D τ p z) :
    AreNesting p z ↔ AreNesting m w := by
  induction hmp using Relation.ReflTransGen.head_induction_on generalizing w with
  | refl =>
    rw [tauStep_unique_right hpz hmw]
  | @head a u hau hup ih =>
    have hwu : w = u := tauStep_unique_right hmw hau
    subst hwu
    rcases eq_or_ne w p with rfl | hwp_ne
    · exact (tauStep_nesting_iff hau hpz).symm
    · obtain ⟨v, huv, _⟩ := (Relation.ReflTransGen.cases_head hup).resolve_left hwp_ne
      exact (ih huv).trans (tauStep_nesting_iff hau huv).symm

private theorem rtc_tauStep_pair_iff_first {D : PartialMatching n b} {τ : ℕ}
    {m w p q : Fin n × Fin n} (hmw : TauStep D τ m w)
    (hmp : Relation.ReflTransGen (TauStep D τ) m p)
    (hmq : Relation.ReflTransGen (TauStep D τ) m q) (hpq : p.1 < q.1) :
    AreNesting p q ↔ AreNesting m w := by
  have hpq_ne : p ≠ q := fun e ↦ lt_irrefl _ (e ▸ hpq)
  have hpq_rtc : Relation.ReflTransGen (TauStep D τ) p q := by
    rcases rtc_tauStep_confluence_right hmp hmq with h | h
    · exact h
    · exact absurd hpq (lt_asymm (rtc_tauStep_rel h hpq_ne.symm).2.2.1)
  obtain ⟨z, hpz, _⟩ := (Relation.ReflTransGen.cases_head hpq_rtc).resolve_left hpq_ne
  have hpq_iff : AreNesting p q ↔ AreNesting p z := by
    refine ⟨fun hn ↦ ?_, fun hn ↦ ((rtc_tauStep_rel hpq_rtc hpq_ne).2.2.2 z hpz).1 hn |>.1⟩
    rcases hpz.2.2.2.1 with h | h
    · exact h
    · exact absurd hn (not_areNesting_of_areCrossing
        (((rtc_tauStep_rel hpq_rtc hpq_ne).2.2.2 z hpz).2 h).1)
  exact hpq_iff.trans (rtc_tauStep_step_nesting_iff hmp hmw hpz)

private theorem isTauSegment_tauClass {D : PartialMatching n b} {τ : ℕ}
    (a : Fin n × Fin n) (haD : a ∈ D.arcs) :
    IsTauSegment D τ
      (@Finset.filter _ (fun c ↦ (tauSetoid D τ).r a c) (Classical.decPred _) D.arcs) := by
  set Sa := @Finset.filter _ (fun c ↦ (tauSetoid D τ).r a c) (Classical.decPred _) D.arcs
  have hmem_iff (c : Fin n × Fin n) :
      c ∈ Sa ↔ c ∈ D.arcs ∧ Relation.EqvGen (TauStep D τ) a c := by
    simp only [Sa, Finset.mem_filter]; rfl
  have hrel_or : ∀ u ∈ Sa, ∀ v ∈ Sa, u ≠ v → AreNesting u v ∨ AreCrossing u v := by
    intro u hu v hv huv
    have h12 := Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ ((hmem_iff u).mp hu).2) ((hmem_iff v).mp hv).2
    rcases eqvGen_tauStep_iff_rtc.mp h12 with h | h
    · obtain ⟨w, huw, _⟩ := (Relation.ReflTransGen.cases_head h).resolve_left huv
      rcases huw.2.2.2.1 with hn | hc
      · exact Or.inl (((rtc_tauStep_rel h huv).2.2.2 w huw).1 hn).1
      · exact Or.inr (((rtc_tauStep_rel h huv).2.2.2 w huw).2 hc).1
    · obtain ⟨w, hvw, _⟩ := (Relation.ReflTransGen.cases_head h).resolve_left huv.symm
      rcases hvw.2.2.2.1 with hn | hc
      · exact Or.inl (((rtc_tauStep_rel h huv.symm).2.2.2 w hvw).1 hn).1.symm
      · exact Or.inr (((rtc_tauStep_rel h huv.symm).2.2.2 w hvw).2 hc).1.symm
  have hchain : IsTauUnobstructedChain D τ Sa := by
    refine ⟨⟨a, (hmem_iff a).mpr ⟨haD, Relation.EqvGen.refl _⟩⟩,
      fun c hc ↦ ((hmem_iff c).mp hc).1, ?_, ?_⟩
    · by_cases hex : ∃ x ∈ Sa, ∃ y ∈ Sa, x.1 < y.1 ∧ AreNesting x y
      · obtain ⟨x, hx, y, hy, hxy, hnest⟩ := hex
        left
        refine (isKNesting_def Sa.card Sa).mpr ⟨rfl, fun u hu v hv huv ↦ ?_⟩
        have hxu := Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.symm _ _ ((hmem_iff x).mp hx).2) ((hmem_iff u).mp hu).2
        obtain ⟨m, hmx, hmu⟩ : ∃ m, Relation.ReflTransGen (TauStep D τ) m x ∧
            Relation.ReflTransGen (TauStep D τ) m u := by
          rcases eqvGen_tauStep_iff_rtc.mp hxu with h | h
          · exact ⟨x, Relation.ReflTransGen.refl, h⟩
          · exact ⟨u, h, Relation.ReflTransGen.refl⟩
        have hxy_rtc : Relation.ReflTransGen (TauStep D τ) x y := by
          rcases eqvGen_tauStep_iff_rtc.mp (Relation.EqvGen.trans _ _ _
              (Relation.EqvGen.symm _ _ ((hmem_iff x).mp hx).2) ((hmem_iff y).mp hy).2) with h | h
          · exact h
          · exact absurd hxy (lt_asymm (rtc_tauStep_rel h (fun e ↦ lt_irrefl _ (e ▸ hxy))).2.2.1)
        have hmy : Relation.ReflTransGen (TauStep D τ) m y := hmx.trans hxy_rtc
        have hmy_ne : m ≠ y := by
          rintro rfl
          rcases eq_or_ne m x with rfl | hne
          · exact lt_irrefl _ hxy
          · exact lt_asymm hxy (rtc_tauStep_rel hmx hne).2.2.1
        obtain ⟨w, hmw, _⟩ := (Relation.ReflTransGen.cases_head hmy).resolve_left hmy_ne
        have hmw_nest : AreNesting m w :=
          (rtc_tauStep_pair_iff_first hmw hmx hmy hxy).mp hnest
        have huv_eq := Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.symm _ _ ((hmem_iff u).mp hu).2) ((hmem_iff v).mp hv).2
        rcases eqvGen_tauStep_iff_rtc.mp huv_eq with huv_rtc | hvu_rtc
        · have huv_lt := (rtc_tauStep_rel huv_rtc huv).2.2.1
          exact (rtc_tauStep_pair_iff_first hmw hmu (hmu.trans huv_rtc) huv_lt).mpr hmw_nest
        · have hvu_lt := (rtc_tauStep_rel hvu_rtc huv.symm).2.2.1
          rcases rtc_tauStep_confluence_left hmu hvu_rtc with hmv | hvm
          · exact ((rtc_tauStep_pair_iff_first hmw hmv (hmv.trans hvu_rtc) hvu_lt).mpr
              hmw_nest).symm
          · rcases eq_or_ne v m with rfl | hvm_ne
            · exact ((rtc_tauStep_pair_iff_first hmw Relation.ReflTransGen.refl hvu_rtc hvu_lt).mpr
                hmw_nest).symm
            · obtain ⟨q, hvq, _⟩ := (Relation.ReflTransGen.cases_head hvm).resolve_left hvm_ne
              have hvq_nest : AreNesting v q :=
                (rtc_tauStep_step_nesting_iff hvm hvq hmw).mp hmw_nest
              exact (((rtc_tauStep_rel hvu_rtc huv.symm).2.2.2 q hvq).1 hvq_nest).1.symm
      · right
        refine (isKCrossing_def Sa.card Sa).mpr
          ⟨rfl, fun u hu v hv huv ↦ (hrel_or u hu v hv huv).resolve_left fun hn ↦ ?_⟩
        rcases lt_or_gt_of_ne (fst_ne_fst_of_mem_arcs_ne
          ((hmem_iff u).mp hu).1 ((hmem_iff v).mp hv).1 huv) with hlt | hgt
        · exact hex ⟨u, hu, v, hv, hlt, hn⟩
        · exact hex ⟨v, hv, u, hu, hgt, hn.symm⟩
    · intro c₁ hc₁ c₂ hc₂ hlt hconsec
      obtain ⟨_, hr1⟩ := (hmem_iff c₁).mp hc₁
      obtain ⟨_, hr2⟩ := (hmem_iff c₂).mp hc₂
      have hr12 := Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hr1) hr2
      rcases eqvGen_tauStep_iff_rtc.mp hr12 with h12 | h21
      · rcases Relation.ReflTransGen.cases_tail h12 with rfl | ⟨u, h1u, huc2⟩
        · exact absurd hlt (lt_irrefl _)
        · rcases eq_or_ne c₁ u with rfl | hne1u
          · exact huc2.2.2.2
          · exfalso
            obtain ⟨_, huD, hl1u, _⟩ := rtc_tauStep_rel h1u hne1u
            have huSa : u ∈ Sa := (hmem_iff u).mpr ⟨huD,
              Relation.EqvGen.trans _ _ _ hr1 (eqvGen_tauStep_iff_rtc.mpr (Or.inl h1u))⟩
            rcases hconsec u huSa with hle | hge
            · exact hle.not_gt hl1u
            · exact hge.not_gt huc2.2.2.1
      · exfalso
        obtain ⟨_, _, hl21, _⟩ := rtc_tauStep_rel h21 (fun h ↦ lt_irrefl _ (h ▸ hlt))
        exact lt_asymm hlt hl21
  refine ⟨hchain, fun T hT hST c hcT ↦ ?_⟩
  have hcD : c ∈ D.arcs := hT.2.1 hcT
  by_cases hca : c = a
  · rw [hca]; exact (hmem_iff a).mpr ⟨haD, Relation.EqvGen.refl _⟩
  · have haT : a ∈ T := hST ((hmem_iff a).mpr ⟨haD, Relation.EqvGen.refl _⟩)
    rw [hmem_iff]
    refine ⟨hcD, ?_⟩
    rcases lt_or_gt_of_ne (fst_ne_fst_of_mem_arcs_ne hcD haD hca) with hca_lt | hac_lt
    · exact eqvGen_tauStep_iff_rtc.mpr
        (Or.inr (rtc_tauStep_of_isTauUnobstructedChain hT hcT haT hca_lt))
    · exact eqvGen_tauStep_iff_rtc.mpr
        (Or.inl (rtc_tauStep_of_isTauUnobstructedChain hT haT hcT hac_lt))

/-- For every `τ : ℕ`, a chord subset `S` belongs to `(tauSegmentPartition D τ).parts` if and only
if `IsTauSegment D τ S` holds. -/
theorem mem_tauSegmentPartition_iff {D : PartialMatching n b} {τ : ℕ}
    {S : Finset (Fin n × Fin n)} :
    S ∈ (tauSegmentPartition D τ).parts ↔ IsTauSegment D τ S := by
  classical
  rw [mem_tauSegmentPartition_parts_iff_exists]
  constructor
  · rintro ⟨a, haD, rfl⟩
    exact isTauSegment_tauClass a haD
  · intro hSeg
    obtain ⟨c₀, hc₀⟩ := hSeg.1.1
    have hc₀D : c₀ ∈ D.arcs := hSeg.1.2.1 hc₀
    let P : Finset (Fin n × Fin n) :=
      @Finset.filter _ (fun c ↦ (tauSetoid D τ).r c₀ c) (Classical.decPred _) D.arcs
    refine ⟨c₀, hc₀D, ?_⟩
    have hP_isSeg : IsTauSegment D τ P := isTauSegment_tauClass c₀ hc₀D
    have hsub : S ⊆ P := by
      intro c hcS
      have hcD : c ∈ D.arcs := hSeg.1.2.1 hcS
      simp only [P, Finset.mem_filter, tauSetoid_r_iff]
      refine ⟨hcD, ?_⟩
      by_cases hcc₀ : c = c₀
      · subst hcc₀; exact Relation.EqvGen.refl _
      · rcases lt_or_gt_of_ne (fst_ne_fst_of_mem_arcs_ne hcD hc₀D hcc₀) with hlt | hgt
        · exact eqvGen_tauStep_iff_rtc.mpr
            (Or.inr (rtc_tauStep_of_isTauUnobstructedChain hSeg.1 hcS hc₀ hlt))
        · exact eqvGen_tauStep_iff_rtc.mpr
            (Or.inl (rtc_tauStep_of_isTauUnobstructedChain hSeg.1 hc₀ hcS hgt))
    exact Finset.Subset.antisymm hsub (hSeg.2 hP_isSeg.1 hsub)

/-- Characterization of the parts of `augSegmentPartition D`: a chord subset `S` belongs to
`(augSegmentPartition D).parts` if and only if `IsAugSegment D S` holds. -/
theorem mem_augSegmentPartition_iff {D : PartialMatching n b} {S : Finset (Fin n × Fin n)} :
    S ∈ (augSegmentPartition D).parts ↔ IsAugSegment D S :=
  mem_tauSegmentPartition_iff

/-- At `τ = 0`, the parts of `tauSegmentPartition D 0` are precisely the singleton chords `{c}` for
`c ∈ D.arcs`. -/
theorem tauSegmentPartition_zero_parts (D : PartialMatching n b) :
    (tauSegmentPartition D 0).parts = D.arcs.image ({·}) := by
  have heqv_eq : ∀ a c : Fin n × Fin n, Relation.EqvGen (TauStep D 0) a c ↔ a = c := by
    intro a c
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Relation.EqvGen.refl a⟩
    induction h with
    | rel u v huv => exact (not_isTauNear_zero D u v huv.2.2.2).elim
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  ext S
  rw [mem_tauSegmentPartition_parts_iff_exists, Finset.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, haD, rfl⟩
    refine ⟨a, haD, ?_⟩
    ext c
    simp only [Finset.mem_singleton, Finset.mem_filter, tauSetoid_r_iff, heqv_eq]
    exact ⟨fun hc ↦ ⟨hc ▸ haD, hc.symm⟩, fun ⟨_, heq⟩ ↦ heq.symm⟩
  · rintro ⟨a, haD, rfl⟩
    refine ⟨a, haD, ?_⟩
    ext c
    simp only [Finset.mem_singleton, Finset.mem_filter, tauSetoid_r_iff, heqv_eq]
    exact ⟨fun hc ↦ ⟨hc ▸ haD, hc.symm⟩, fun ⟨_, heq⟩ ↦ heq.symm⟩

/-- Membership characterization for `(tauSegmentPartition D 0).parts`: `S` is a $0$-segment part
iff `S = {c}` for some `c ∈ D.arcs`. -/
theorem mem_tauSegmentPartition_zero_parts_iff {D : PartialMatching n b}
    {S : Finset (Fin n × Fin n)} :
    S ∈ (tauSegmentPartition D 0).parts ↔ ∃ c ∈ D.arcs, S = {c} := by
  rw [tauSegmentPartition_zero_parts, Finset.mem_image]
  exact ⟨fun ⟨c, hc, h⟩ ↦ ⟨c, hc, h.symm⟩, fun ⟨c, hc, h⟩ ↦ ⟨c, hc, h.symm⟩⟩

/-- For any `τ ≥ n`, `tauSegmentPartition D τ` coincides with `augSegmentPartition D`. -/
theorem tauSegmentPartition_eq_augSegmentPartition_of_le {D : PartialMatching n b} {τ : ℕ}
    (hτ : n ≤ τ) : tauSegmentPartition D τ = augSegmentPartition D := by
  have hstep : TauStep D τ = TauStep D n := by
    ext c₁ c₂
    simp only [TauStep, IsTauNear]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦
        ⟨fun h ↦ ⟨chordDist_le c₁ c₂, h.2⟩, fun h ↦ ⟨(chordDist_le c₁ c₂).trans hτ, h.2⟩⟩
  ext S
  rw [augSegmentPartition_def, mem_tauSegmentPartition_parts_iff_exists,
    mem_tauSegmentPartition_parts_iff_exists]
  refine exists_congr fun a ↦ and_congr_right fun _ ↦ ?_
  have hfilt : @Finset.filter _ (fun c ↦ (tauSetoid D τ).r a c) (Classical.decPred _) D.arcs =
      @Finset.filter _ (fun c ↦ (tauSetoid D n).r a c) (Classical.decPred _) D.arcs := by
    ext c
    simp only [Finset.mem_filter, tauSetoid_r_iff, hstep]
  rw [hfilt]

end TauStepAndPartition

/-! ### Crossing invariance, $\tau$-segment graph, and augmented segment graph -/

section TauSegmentGraphs

variable {n b : ℕ}

private theorem tau_lt_iff_lt_of_not_mem_uIoo {u v y : Fin n} (hyu : y ≠ u) (hyv : y ≠ v)
    (hnot : y ∉ Set.uIoo u v) : u < y ↔ v < y := by
  rcases lt_trichotomy u v with huv | rfl | hvu
  · rw [Set.uIoo_of_lt huv, Set.mem_Ioo, not_and_or] at hnot
    exact ⟨fun huy ↦ lt_of_le_of_ne (not_lt.mp (hnot.resolve_left (not_not.mpr huy))) hyv.symm,
      fun hvy ↦ huv.trans hvy⟩
  · exact Iff.rfl
  · rw [Set.uIoo_of_gt hvu, Set.mem_Ioo, not_and_or] at hnot
    exact ⟨fun huy ↦ hvu.trans huy,
      fun hvy ↦ lt_of_le_of_ne (not_lt.mp (hnot.resolve_left (not_not.mpr hvy))) hyu.symm⟩

private theorem tau_lt_iff_lt_left_of_not_mem_uIoo {u v y : Fin n} (hyu : y ≠ u) (hyv : y ≠ v)
    (hnot : y ∉ Set.uIoo u v) : y < u ↔ y < v := by
  have h := tau_lt_iff_lt_of_not_mem_uIoo hyu hyv hnot
  refine ⟨fun hyu' ↦ ?_, fun hvy' ↦ ?_⟩
  · by_contra! hvy
    rcases eq_or_lt_of_le hvy with rfl | hvy'
    · exact hyv rfl
    · exact lt_asymm hyu' (h.mpr hvy')
  · by_contra! huy
    rcases eq_or_lt_of_le huy with rfl | huy'
    · exact hyu rfl
    · exact lt_asymm hvy' (h.mp huy')

private theorem tau_areCrossing_iff_of_not_isChordObstructed {D : PartialMatching n b}
    {a c x : Fin n × Fin n} (ha : a ∈ D.arcs) (hc : c ∈ D.arcs) (hx : x ∈ D.arcs)
    (hxa : x ≠ a) (hxc : x ≠ c) (hunobs : ¬ IsChordObstructed D a c) :
    AreCrossing a x ↔ AreCrossing c x := by
  have hx1_a1 := fst_ne_fst_of_mem_arcs_ne hx ha hxa
  have hx1_c1 := fst_ne_fst_of_mem_arcs_ne hx hc hxc
  have hx2_a2 := snd_ne_snd_of_mem_arcs_ne hx ha hxa
  have hx2_c2 := snd_ne_snd_of_mem_arcs_ne hx hc hxc
  have hx1_a2 := fst_ne_snd_of_mem_arcs hx ha
  have hx1_c2 := fst_ne_snd_of_mem_arcs hx hc
  have hx2_a1 := (fst_ne_snd_of_mem_arcs ha hx).symm
  have hx2_c1 := (fst_ne_snd_of_mem_arcs hc hx).symm
  have hx1_u1 : x.1 ∉ Set.uIoo a.1 c.1 := fun h ↦
    hunobs ((isChordObstructed_def D a c).mpr ⟨x, hx, Or.inl ((mem_chordBetweenSet_iff a c x.1).mpr
      (Or.inl h))⟩)
  have hx1_u2 : x.1 ∉ Set.uIoo a.2 c.2 := fun h ↦
    hunobs ((isChordObstructed_def D a c).mpr ⟨x, hx, Or.inl ((mem_chordBetweenSet_iff a c x.1).mpr
      (Or.inr h))⟩)
  have hx2_u1 : x.2 ∉ Set.uIoo a.1 c.1 := fun h ↦
    hunobs ((isChordObstructed_def D a c).mpr ⟨x, hx, Or.inr ((mem_chordBetweenSet_iff a c x.2).mpr
      (Or.inl h))⟩)
  have hx2_u2 : x.2 ∉ Set.uIoo a.2 c.2 := fun h ↦
    hunobs ((isChordObstructed_def D a c).mpr ⟨x, hx, Or.inr ((mem_chordBetweenSet_iff a c x.2).mpr
      (Or.inr h))⟩)
  have h1 : a.1 < x.1 ↔ c.1 < x.1 := tau_lt_iff_lt_of_not_mem_uIoo hx1_a1 hx1_c1 hx1_u1
  have h2 : x.1 < a.2 ↔ x.1 < c.2 := tau_lt_iff_lt_left_of_not_mem_uIoo hx1_a2 hx1_c2 hx1_u2
  have h3 : a.2 < x.2 ↔ c.2 < x.2 := tau_lt_iff_lt_of_not_mem_uIoo hx2_a2 hx2_c2 hx2_u2
  have h4 : x.1 < a.1 ↔ x.1 < c.1 := tau_lt_iff_lt_left_of_not_mem_uIoo hx1_a1 hx1_c1 hx1_u1
  have h5 : a.1 < x.2 ↔ c.1 < x.2 := tau_lt_iff_lt_of_not_mem_uIoo hx2_a1 hx2_c1 hx2_u1
  have h6 : x.2 < a.2 ↔ x.2 < c.2 := tau_lt_iff_lt_left_of_not_mem_uIoo hx2_a2 hx2_c2 hx2_u2
  simp only [areCrossing_def, h1, h2, h3, h4, h5, h6]

/-- For any `τ : ℕ` and distinct $\tau$-segments `S₁, S₂ ∈ (tauSegmentPartition D τ).parts`
(`S₁ ≠ S₂`), some chord of `S₁` crosses some chord of `S₂` if and only if every chord of `S₁`
crosses every chord of `S₂`. -/
theorem exists_areCrossing_tauSegments_iff_forall {D : PartialMatching n b} {τ : ℕ}
    {S₁ S₂ : Finset (Fin n × Fin n)} (hS₁ : S₁ ∈ (tauSegmentPartition D τ).parts)
    (hS₂ : S₂ ∈ (tauSegmentPartition D τ).parts) (hne : S₁ ≠ S₂) :
    (∃ c ∈ S₁, ∃ c' ∈ S₂, AreCrossing c c') ↔ (∀ c ∈ S₁, ∀ c' ∈ S₂, AreCrossing c c') := by
  have hSeg₁ : IsTauSegment D τ S₁ := mem_tauSegmentPartition_iff.mp hS₁
  have hSeg₂ : IsTauSegment D τ S₂ := mem_tauSegmentPartition_iff.mp hS₂
  have hdisj : Disjoint S₁ S₂ := (tauSegmentPartition D τ).disjoint hS₁ hS₂ hne
  have hinv : ∀ {a c x : Fin n × Fin n},
      Relation.EqvGen (TauStep D τ) a c → x ∈ D.arcs →
      (∀ z ∈ D.arcs, Relation.EqvGen (TauStep D τ) a z → x ≠ z) →
      (AreCrossing a x ↔ AreCrossing c x) := by
    intro a c x h hx hne_x
    induction h with
    | rel u v huv =>
      exact tau_areCrossing_iff_of_not_isChordObstructed huv.1 huv.2.1 hx
        (hne_x u huv.1 (Relation.EqvGen.refl _))
        (hne_x v huv.2.1 (Relation.EqvGen.rel _ _ huv)) huv.2.2.2.2.2
    | refl _ => exact Iff.rfl
    | symm u v huv ih =>
      exact (ih fun z hz huz ↦ hne_x z hz
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ huv) huz)).symm
    | trans u v w huv _ ih1 ih2 =>
      exact (ih1 hne_x).trans
        (ih2 fun z hz hvz ↦ hne_x z hz (Relation.EqvGen.trans _ _ _ huv hvz))
  constructor
  · rintro ⟨c₀, hc₀, c₀', hc₀', hcr₀⟩ c hc c' hc'
    have hstep1 : AreCrossing c c₀' := by
      refine (hinv ((mem_part_tauSegmentPartition_iff hS₁ hc₀ c).mp hc).2
        (hSeg₂.1.2.1 hc₀') ?_).mp hcr₀
      rintro z hzD hc₀z rfl
      exact Finset.disjoint_left.mp hdisj
        ((mem_part_tauSegmentPartition_iff hS₁ hc₀ c₀').mpr ⟨hzD, hc₀z⟩) hc₀'
    refine ((hinv ((mem_part_tauSegmentPartition_iff hS₂ hc₀' c').mp hc').2
      (hSeg₁.1.2.1 hc) ?_).mp hstep1.symm).symm
    rintro z hzD hc₀'z rfl
    exact Finset.disjoint_right.mp hdisj
      ((mem_part_tauSegmentPartition_iff hS₂ hc₀' c).mpr ⟨hzD, hc₀'z⟩) hc
  · intro hall
    obtain ⟨c, hc⟩ := hSeg₁.1.1
    obtain ⟨c', hc'⟩ := hSeg₂.1.1
    exact ⟨c, hc, c', hc', hall c hc c' hc'⟩

/-- Explicit counterexample showing the `S₁ ≠ S₂` hypothesis in
`exists_areCrossing_tauSegments_iff_forall` is essential when `τ ≥ 1`: on
`crossingWitnessPartialMatching` at `τ = 1`, its single `1`-segment
`S = D.arcs = {(0, 2), (1, 3)}` contains crossing chords `(0, 2)` and `(1, 3)`, yet `(0, 2)` does
not cross itself. -/
theorem not_exists_areCrossing_tauSegments_iff_forall_without_ne :
    ¬ ∀ {n b τ : ℕ} (D : PartialMatching n b) (S₁ S₂ : Finset (Fin n × Fin n)),
      S₁ ∈ (tauSegmentPartition D τ).parts →
      S₂ ∈ (tauSegmentPartition D τ).parts →
      (∃ c ∈ S₁, ∃ c' ∈ S₂, AreCrossing c c') →
      ∀ c ∈ S₁, ∀ c' ∈ S₂, AreCrossing c c' := by
  intro h
  let D : PartialMatching 4 2 := crossingWitnessPartialMatching
  have harcs : D.arcs = {(0, 2), (1, 3)} := by
    ext ⟨u, v⟩
    simp only [PartialMatching.mem_arcs_iff, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
    fin_cases u <;> fin_cases v <;> decide
  have hc0 : ((0 : Fin 4), (2 : Fin 4)) ∈ D.arcs := by
    rw [harcs]; exact Finset.mem_insert_self _ _
  have hc1 : ((1 : Fin 4), (3 : Fin 4)) ∈ D.arcs := by
    rw [harcs]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hcr : AreCrossing ((0 : Fin 4), (2 : Fin 4)) (1, 3) := by
    rw [areCrossing_def]; decide
  have hstep : TauStep D 1 (0, 2) (1, 3) := by
    refine ⟨hc0, hc1, by decide, Or.inr hcr, ?_, ?_⟩
    · rw [chordDist_def]; decide
    · rintro ⟨c'', hc'', hmem⟩
      rw [harcs, Finset.mem_insert, Finset.mem_singleton] at hc''
      rcases hc'' with rfl | rfl <;>
        simp [chordBetweenSet_def, Set.uIoo] at hmem
  have hseg : D.arcs ∈ (tauSegmentPartition D 1).parts := by
    rw [mem_tauSegmentPartition_parts_iff_exists]
    refine ⟨(0, 2), hc0, ?_⟩
    ext c
    simp only [Finset.mem_filter, tauSetoid_r_iff]
    refine ⟨fun hcD ↦ ⟨hcD, ?_⟩, fun ⟨hcD, _⟩ ↦ hcD⟩
    rw [harcs, Finset.mem_insert, Finset.mem_singleton] at hcD
    rcases hcD with rfl | rfl
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ hstep
  exact not_areCrossing_self ((0 : Fin 4), (2 : Fin 4))
    (h D D.arcs D.arcs hseg hseg ⟨(0, 2), hc0, (1, 3), hc1, hcr⟩ (0, 2) hc0 (0, 2) hc0)

/-- The **$\tau$-segment intersection graph** $G_\tau$ on `(tauSegmentPartition D τ).parts`, with
two distinct $\tau$-segments adjacent iff some pair of chords between them crosses. -/
def tauSegmentGraph (D : PartialMatching n b) (τ : ℕ) :
    SimpleGraph (tauSegmentPartition D τ).parts where
  Adj S₁ S₂ := S₁ ≠ S₂ ∧ ∃ c₁ ∈ S₁.1, ∃ c₂ ∈ S₂.1, AreCrossing c₁ c₂
  symm := ⟨fun _ _ ⟨hne, c₁, hc₁, c₂, hc₂, hcr⟩ ↦ ⟨hne.symm, c₂, hc₂, c₁, hc₁, hcr.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization for `tauSegmentGraph D τ`. -/
@[simp]
theorem tauSegmentGraph_adj (D : PartialMatching n b) (τ : ℕ)
    (S₁ S₂ : (tauSegmentPartition D τ).parts) :
    (tauSegmentGraph D τ).Adj S₁ S₂ ↔ S₁ ≠ S₂ ∧ ∃ c₁ ∈ S₁.1, ∃ c₂ ∈ S₂.1, AreCrossing c₁ c₂ :=
  Iff.rfl

/-- Decidable adjacency instance for `tauSegmentGraph D τ`. -/
noncomputable instance decidableRelTauSegmentGraphAdj (D : PartialMatching n b) (τ : ℕ) :
    DecidableRel (tauSegmentGraph D τ).Adj := fun S₁ S₂ ↦
  inferInstanceAs (Decidable (S₁ ≠ S₂ ∧ ∃ c₁ ∈ S₁.1, ∃ c₂ ∈ S₂.1, AreCrossing c₁ c₂))

/-- Two $\tau$-segments are adjacent in `tauSegmentGraph D τ` iff every chord of the first crosses
every chord of the second. -/
theorem tauSegmentGraph_adj_iff_forall {D : PartialMatching n b} {τ : ℕ}
    {S₁ S₂ : (tauSegmentPartition D τ).parts} :
    (tauSegmentGraph D τ).Adj S₁ S₂ ↔ ∀ c₁ ∈ S₁.1, ∀ c₂ ∈ S₂.1, AreCrossing c₁ c₂ := by
  rw [tauSegmentGraph_adj]
  constructor
  · rintro ⟨hne, hex⟩
    exact (exists_areCrossing_tauSegments_iff_forall S₁.2 S₂.2 (Subtype.coe_ne_coe.mpr hne)).mp hex
  · intro hall
    have hne : S₁ ≠ S₂ := by
      rintro rfl
      obtain ⟨c, hc⟩ := (mem_tauSegmentPartition_iff.mp S₁.2).1.1
      exact not_areCrossing_self c (hall c hc c hc)
    exact ⟨hne, (exists_areCrossing_tauSegments_iff_forall S₁.2 S₂.2
      (Subtype.coe_ne_coe.mpr hne)).mpr hall⟩

/-- At `τ = 0`, the pure distance-threshold $\tau$-segment graph `tauSegmentGraph D 0` is
canonically isomorphic to the ungrouped chord `intersectionGraph D` (sending each singleton part
`{c}` to `c`), explaining why the $\tau = 0$ convention uses `segmentGraph D` instead of
`tauSegmentGraph D 0`. -/
noncomputable def tauSegmentGraphZeroIso (D : PartialMatching n b) :
    tauSegmentGraph D 0 ≃g intersectionGraph D :=
  SimpleGraph.Iso.symm
    { toEquiv :=
        { toFun := fun c ↦ ⟨{c.1}, mem_tauSegmentPartition_zero_parts_iff.mpr ⟨c.1, c.2, rfl⟩⟩
          invFun := fun S ↦
            let hc := mem_tauSegmentPartition_zero_parts_iff.mp S.2
            ⟨hc.choose, hc.choose_spec.1⟩
          left_inv := fun c ↦ Subtype.ext <| by
            have hc := mem_tauSegmentPartition_zero_parts_iff.mp
              (mem_tauSegmentPartition_zero_parts_iff.mpr ⟨c.1, c.2, rfl⟩)
            exact (Finset.singleton_injective hc.choose_spec.2).symm
          right_inv := fun S ↦ Subtype.ext <| by
            have hc := mem_tauSegmentPartition_zero_parts_iff.mp S.2
            exact hc.choose_spec.2.symm }
      map_rel_iff' := by
        intro c₁ c₂
        rw [tauSegmentGraph_adj, intersectionGraph_adj]
        simp only [Equiv.coe_fn_mk, ne_eq, Subtype.mk.injEq, Finset.singleton_inj,
          Finset.mem_singleton, exists_eq_left]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun heq ↦ not_areCrossing_self c₁.1 (heq ▸ h), h⟩⟩ }

/-- The inverse of `tauSegmentGraphZeroIso D` maps each chord `c : D.arcs` to the singleton
$0$-segment `{c.1}`. -/
@[simp]
theorem tauSegmentGraphZeroIso_symm_apply_coe (D : PartialMatching n b) (c : D.arcs) :
    ((tauSegmentGraphZeroIso D).symm c).1 = {c.1} :=
  rfl

/-- Applying `tauSegmentGraphZeroIso D` to a singleton $0$-segment `{c}` yields `c`. -/
@[simp]
theorem tauSegmentGraphZeroIso_apply_singleton (D : PartialMatching n b)
    (c : Fin n × Fin n) (hc : c ∈ D.arcs) :
    (tauSegmentGraphZeroIso D ⟨{c}, mem_tauSegmentPartition_zero_parts_iff.mpr ⟨c, hc, rfl⟩⟩).1 =
      c := by
  have h := congrArg Subtype.val
    ((tauSegmentGraphZeroIso D).apply_symm_apply ⟨c, hc⟩)
  exact h

/-- The **augmented segment intersection graph** $G_{\mathcal{A}} := G_\infty$, defined as
`tauSegmentGraph D n`. -/
def augSegmentGraph (D : PartialMatching n b) : SimpleGraph (augSegmentPartition D).parts :=
  tauSegmentGraph D n

/-- Unfolding lemma for `augSegmentGraph`. -/
theorem augSegmentGraph_def (D : PartialMatching n b) :
    augSegmentGraph D = tauSegmentGraph D n :=
  rfl

/-- Adjacency characterization for `augSegmentGraph D`. -/
@[simp]
theorem augSegmentGraph_adj (D : PartialMatching n b) (S₁ S₂ : (augSegmentPartition D).parts) :
    (augSegmentGraph D).Adj S₁ S₂ ↔ S₁ ≠ S₂ ∧ ∃ c₁ ∈ S₁.1, ∃ c₂ ∈ S₂.1, AreCrossing c₁ c₂ :=
  Iff.rfl

/-- Decidable adjacency instance for `augSegmentGraph D`. -/
noncomputable instance decidableRelAugSegmentGraphAdj (D : PartialMatching n b) :
    DecidableRel (augSegmentGraph D).Adj :=
  decidableRelTauSegmentGraphAdj D n

/-- Two augmented segments are adjacent in `augSegmentGraph D` iff every chord of the first crosses
every chord of the second. -/
theorem augSegmentGraph_adj_iff_forall {D : PartialMatching n b}
    {S₁ S₂ : (augSegmentPartition D).parts} :
    (augSegmentGraph D).Adj S₁ S₂ ↔ ∀ c₁ ∈ S₁.1, ∀ c₂ ∈ S₂.1, AreCrossing c₁ c₂ :=
  tauSegmentGraph_adj_iff_forall

end TauSegmentGraphs

/-! ### Reduced chord diagrams $D_\tau$ and $D_{\mathcal{A}}$ -/

section ReducedTauDiagrams

variable {n b : ℕ}

/-- The canonical minimum-left-endpoint representative chord `(ℓ, D.val ℓ)` of a $\tau$-segment
`S : (tauSegmentPartition D τ).parts`. -/
def tauSegmentRepChord {D : PartialMatching n b} {τ : ℕ}
    (S : (tauSegmentPartition D τ).parts) : Fin n × Fin n :=
  let ℓ := (S.1.image Prod.fst).min' (((mem_tauSegmentPartition_iff.mp S.2).1.1).image Prod.fst)
  (ℓ, D.val ℓ)

/-- Unfolding lemma for `tauSegmentRepChord`. -/
theorem tauSegmentRepChord_def {D : PartialMatching n b} {τ : ℕ}
    (S : (tauSegmentPartition D τ).parts) :
    tauSegmentRepChord S =
      let ℓ := (S.1.image Prod.fst).min'
        (((mem_tauSegmentPartition_iff.mp S.2).1.1).image Prod.fst)
      (ℓ, D.val ℓ) :=
  rfl

/-- For every $\tau$-segment `S`, `tauSegmentRepChord S` belongs to `S.1`. -/
theorem tauSegmentRepChord_mem {D : PartialMatching n b} {τ : ℕ}
    (S : (tauSegmentPartition D τ).parts) :
    tauSegmentRepChord S ∈ S.1 := by
  have hne := ((mem_tauSegmentPartition_iff.mp S.2).1.1).image Prod.fst
  obtain ⟨c, hcS, hcfst⟩ := Finset.mem_image.mp (Finset.min'_mem (S.1.image Prod.fst) hne)
  have hcD : c ∈ D.arcs := (tauSegmentPartition D τ).le S.2 hcS
  have hcval : D.val c.1 = c.2 := val_fst_eq_snd_of_mem_arcs hcD
  rw [tauSegmentRepChord_def]
  dsimp only
  rwa [← hcfst, hcval, Prod.mk.eta]

/-- `tauSegmentRepChord S` has the minimum left endpoint among all chords in `S.1`. -/
theorem tauSegmentRepChord_fst_le {D : PartialMatching n b} {τ : ℕ}
    (S : (tauSegmentPartition D τ).parts) {c : Fin n × Fin n} (hc : c ∈ S.1) :
    (tauSegmentRepChord S).1 ≤ c.1 := by
  rw [tauSegmentRepChord_def]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.fst hc)

/-- Distinct $\tau$-segments have distinct representative chords. -/
theorem tauSegmentRepChord_injective {D : PartialMatching n b} {τ : ℕ} :
    Function.Injective (@tauSegmentRepChord n b D τ) := by
  intro S₁ S₂ heq
  by_contra hne
  have hdisj := (tauSegmentPartition D τ).disjoint S₁.2 S₂.2 (Subtype.coe_ne_coe.mpr hne)
  exact Finset.disjoint_left.mp hdisj (tauSegmentRepChord_mem S₁) (heq ▸ tauSegmentRepChord_mem S₂)

/-- The **reduced $\tau$-segment chord diagram** $D_\tau$, obtained from `D` by retaining the
minimum-left-endpoint chord `tauSegmentRepChord S` of each $\tau$-segment `S`. -/
noncomputable def reducedChordDiagramTau (D : PartialMatching n b) (τ : ℕ) :
    PartialMatching n
      (D.arcs \ (D.arcs \ (tauSegmentPartition D τ).parts.attach.image tauSegmentRepChord)).card :=
  deleteChords D (D.arcs \ (tauSegmentPartition D τ).parts.attach.image tauSegmentRepChord)

/-- Unfolding lemma for `reducedChordDiagramTau`. -/
theorem reducedChordDiagramTau_def (D : PartialMatching n b) (τ : ℕ) :
    reducedChordDiagramTau D τ =
      deleteChords D (D.arcs \ (tauSegmentPartition D τ).parts.attach.image tauSegmentRepChord) :=
  rfl

/-- Every $\tau$-segment `S ∈ (tauSegmentPartition D τ).parts` retains at least one chord after
deleting `D.arcs \ (tauSegmentPartition D τ).parts.attach.image tauSegmentRepChord`. -/
theorem forall_tauSegment_inter_reduced_nonempty (D : PartialMatching n b) (τ : ℕ) :
    ∀ S ∈ (tauSegmentPartition D τ).parts,
      (S \ (D.arcs \
        (tauSegmentPartition D τ).parts.attach.image tauSegmentRepChord)).Nonempty := by
  intro S hS
  refine ⟨tauSegmentRepChord ⟨S, hS⟩, Finset.mem_sdiff.mpr ⟨tauSegmentRepChord_mem ⟨S, hS⟩, ?_⟩⟩
  intro hmem
  exact (Finset.mem_sdiff.mp hmem).2
    (Finset.mem_image_of_mem tauSegmentRepChord (Finset.mem_attach _ ⟨S, hS⟩))

/-- Membership characterization for `(reducedChordDiagramTau D τ).arcs`: its chords are precisely
the representative chords `tauSegmentRepChord S` of the $\tau$-segments of `D`. -/
theorem mem_arcs_reducedChordDiagramTau_iff {D : PartialMatching n b} {τ : ℕ}
    {c : Fin n × Fin n} :
    c ∈ (reducedChordDiagramTau D τ).arcs ↔
      c ∈ (tauSegmentPartition D τ).parts.attach.image tauSegmentRepChord := by
  rw [reducedChordDiagramTau_def, mem_arcs_deleteChords_iff]
  have hsub : (tauSegmentPartition D τ).parts.attach.image tauSegmentRepChord ⊆ D.arcs := by
    intro x hx
    obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hx
    exact (tauSegmentPartition D τ).le S.2 (tauSegmentRepChord_mem S)
  rw [Finset.sdiff_sdiff_eq_self hsub]

/-- The **reduced augmented segment chord diagram** $D_{\mathcal{A}}$, defined as
`reducedChordDiagramTau D n`. -/
noncomputable def reducedChordDiagramAug (D : PartialMatching n b) :
    PartialMatching n
      (D.arcs \ (D.arcs \ (augSegmentPartition D).parts.attach.image tauSegmentRepChord)).card :=
  reducedChordDiagramTau D n

/-- Unfolding lemma for `reducedChordDiagramAug`. -/
theorem reducedChordDiagramAug_def (D : PartialMatching n b) :
    reducedChordDiagramAug D = reducedChordDiagramTau D n :=
  rfl

/-- Every augmented segment `S ∈ (augSegmentPartition D).parts` retains at least one chord after
deleting `D.arcs \ (augSegmentPartition D).parts.attach.image tauSegmentRepChord`. -/
theorem forall_augSegment_inter_reduced_nonempty (D : PartialMatching n b) :
    ∀ S ∈ (augSegmentPartition D).parts,
      (S \ (D.arcs \ (augSegmentPartition D).parts.attach.image tauSegmentRepChord)).Nonempty :=
  forall_tauSegment_inter_reduced_nonempty D n

/-- Membership characterization for `(reducedChordDiagramAug D).arcs`. -/
theorem mem_arcs_reducedChordDiagramAug_iff {D : PartialMatching n b} {c : Fin n × Fin n} :
    c ∈ (reducedChordDiagramAug D).arcs ↔
      c ∈ (augSegmentPartition D).parts.attach.image tauSegmentRepChord :=
  mem_arcs_reducedChordDiagramTau_iff

/-- Bijection between `(tauSegmentPartition D τ).parts` and the chord set of
`reducedChordDiagramTau D τ` given by `tauSegmentRepChord`. -/
noncomputable def tauSegmentToReducedArcsEquiv (D : PartialMatching n b) (τ : ℕ) :
    (tauSegmentPartition D τ).parts ≃ (reducedChordDiagramTau D τ).arcs :=
  Equiv.ofBijective
    (fun S ↦ ⟨tauSegmentRepChord S, mem_arcs_reducedChordDiagramTau_iff.mpr
      (Finset.mem_image_of_mem tauSegmentRepChord (Finset.mem_attach _ S))⟩)
    ⟨fun _ _ h ↦ tauSegmentRepChord_injective (congrArg Subtype.val h), fun ⟨_, hc⟩ ↦ by
      obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp (mem_arcs_reducedChordDiagramTau_iff.mp hc)
      exact ⟨S, rfl⟩⟩

/-- Canonical graph isomorphism between the intersection graph of the reduced chord diagram $D_\tau$
and the $\tau$-segment intersection graph $G_\tau$. -/
noncomputable def intersectionGraphReducedTauIso (D : PartialMatching n b) (τ : ℕ) :
    intersectionGraph (reducedChordDiagramTau D τ) ≃g tauSegmentGraph D τ :=
  SimpleGraph.Iso.symm
    { toEquiv := tauSegmentToReducedArcsEquiv D τ
      map_rel_iff' := by
        intro S₁ S₂
        rw [intersectionGraph_adj, tauSegmentGraph_adj_iff_forall]
        change AreCrossing (tauSegmentRepChord S₁) (tauSegmentRepChord S₂) ↔
          ∀ c₁ ∈ S₁.1, ∀ c₂ ∈ S₂.1, AreCrossing c₁ c₂
        constructor
        · intro hcr
          have hne : S₁.1 ≠ S₂.1 := Subtype.coe_ne_coe.mpr
            (fun h ↦ not_areCrossing_self _ (h ▸ hcr))
          exact (exists_areCrossing_tauSegments_iff_forall S₁.2 S₂.2 hne).mp
            ⟨tauSegmentRepChord S₁, tauSegmentRepChord_mem S₁,
              tauSegmentRepChord S₂, tauSegmentRepChord_mem S₂, hcr⟩
        · intro hall
          exact hall _ (tauSegmentRepChord_mem S₁) _ (tauSegmentRepChord_mem S₂) }

/-- The inverse of `intersectionGraphReducedTauIso D τ` maps each $\tau$-segment `S` to its
representative chord `tauSegmentRepChord S`. -/
@[simp]
theorem intersectionGraphReducedTauIso_symm_apply_coe (D : PartialMatching n b) (τ : ℕ)
    (S : (tauSegmentPartition D τ).parts) :
    ((intersectionGraphReducedTauIso D τ).symm S).1 = tauSegmentRepChord S :=
  rfl

/-- Canonical graph isomorphism between the intersection graph of the reduced augmented chord
diagram $D_{\mathcal{A}}$ and the augmented segment intersection graph $G_{\mathcal{A}}$. -/
noncomputable def intersectionGraphReducedAugIso (D : PartialMatching n b) :
    intersectionGraph (reducedChordDiagramAug D) ≃g augSegmentGraph D :=
  intersectionGraphReducedTauIso D n

/-- The inverse of `intersectionGraphReducedAugIso D` maps each augmented segment `S` to its
representative chord `tauSegmentRepChord S`. -/
@[simp]
theorem intersectionGraphReducedAugIso_symm_apply_coe (D : PartialMatching n b)
    (S : (augSegmentPartition D).parts) :
    ((intersectionGraphReducedAugIso D).symm S).1 = tauSegmentRepChord S :=
  rfl

end ReducedTauDiagrams

/-! ### Monotone coarsening and persistence threshold $\tau_m$ -/

section Persistence

variable {n b : ℕ}

/-- **Monotone coarsening**: for any `τ₁ ≤ τ₂`, `tauSegmentPartition D τ₁` refines
`tauSegmentPartition D τ₂`. -/
theorem tauSegmentPartition_mono {D : PartialMatching n b} {τ₁ τ₂ : ℕ}
    (hle : τ₁ ≤ τ₂) : tauSegmentPartition D τ₁ ≤ tauSegmentPartition D τ₂ := by
  classical
  intro p hp
  obtain ⟨a, haD, rfl⟩ := (mem_tauSegmentPartition_parts_iff_exists D τ₁ p).mp hp
  refine ⟨@Finset.filter _ (fun c ↦ (tauSetoid D τ₂).r a c) (Classical.decPred _) D.arcs,
    (mem_tauSegmentPartition_parts_iff_exists D τ₂ _).mpr ⟨a, haD, rfl⟩, fun c hc ↦ ?_⟩
  simp only [Finset.mem_filter, tauSetoid_r_iff] at hc ⊢
  exact ⟨hc.1, hc.2.mono fun _ _ huv ↦
    ⟨huv.1, huv.2.1, huv.2.2.1, huv.2.2.2.mono hle⟩⟩

/-- Existence of a positive distance threshold `τ ≥ 1` (such as `max 1 n`) where
`tauSegmentPartition D τ` equals `augSegmentPartition D`. -/
theorem exists_tauSegmentPartition_eq_augSegmentPartition (D : PartialMatching n b) :
    ∃ τ : ℕ, 1 ≤ τ ∧ tauSegmentPartition D τ = augSegmentPartition D :=
  ⟨max 1 n, le_max_left 1 n, tauSegmentPartition_eq_augSegmentPartition_of_le (le_max_right 1 n)⟩

/-- **Persistence threshold $\tau_m$**: the minimum positive integer `τ ≥ 1` such that
`tauSegmentPartition D τ = augSegmentPartition D`. -/
noncomputable def tauMax (D : PartialMatching n b) : ℕ := by
  classical
  exact Nat.find (exists_tauSegmentPartition_eq_augSegmentPartition D)

/-- The persistence threshold satisfies `1 ≤ tauMax D`. -/
theorem one_le_tauMax (D : PartialMatching n b) : 1 ≤ tauMax D := by
  classical
  exact (Nat.find_spec (exists_tauSegmentPartition_eq_augSegmentPartition D)).1

/-- At `τ = tauMax D`, `tauSegmentPartition D (tauMax D)` equals `augSegmentPartition D`. -/
theorem tauSegmentPartition_tauMax (D : PartialMatching n b) :
    tauSegmentPartition D (tauMax D) = augSegmentPartition D := by
  classical
  exact (Nat.find_spec (exists_tauSegmentPartition_eq_augSegmentPartition D)).2

/-- **Persistence**: for every `τ ≥ tauMax D`, `tauSegmentPartition D τ` is identical to
`augSegmentPartition D`. -/
theorem tauSegmentPartition_eq_augSegmentPartition_of_tauMax_le {D : PartialMatching n b} {τ : ℕ}
    (hτ : tauMax D ≤ τ) : tauSegmentPartition D τ = augSegmentPartition D := by
  have h1 : augSegmentPartition D ≤ tauSegmentPartition D τ := by
    rw [← tauSegmentPartition_tauMax D]
    exact tauSegmentPartition_mono hτ
  have h2 : tauSegmentPartition D τ ≤ augSegmentPartition D := by
    rw [← tauSegmentPartition_eq_augSegmentPartition_of_le (le_max_right τ n)]
    exact tauSegmentPartition_mono (le_max_left τ n)
  exact le_antisymm h2 h1

/-- Minimality of `tauMax D`: any `τ ≥ 1` achieving `augSegmentPartition D` satisfies
`tauMax D ≤ τ`. -/
theorem tauMax_min {D : PartialMatching n b} {τ : ℕ} (hτ₁ : 1 ≤ τ)
    (heq : tauSegmentPartition D τ = augSegmentPartition D) : tauMax D ≤ τ := by
  classical
  exact Nat.find_min' (exists_tauSegmentPartition_eq_augSegmentPartition D) ⟨hτ₁, heq⟩

/-- Upper bound `tauMax D ≤ max 1 n`. -/
theorem tauMax_le_max_one (D : PartialMatching n b) : tauMax D ≤ max 1 n :=
  tauMax_min (le_max_left 1 n) (tauSegmentPartition_eq_augSegmentPartition_of_le (le_max_right 1 n))

end Persistence

end Papers.arxiv_2512_19939
