module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Péter L. Erdős, Gábor Lippner, Na'ama Nevo, and Lajos Soukup, "Any fully graphic region of degree
sequences can be sampled rapidly", arXiv:2511.13564 (v1), https://arxiv.org/abs/2511.13564v1.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2511_13564/README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.DegreeSequence
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Core Definitions for Rapid Sampling of Fully Graphic Degree Sequence Regions

Core definitions and foundational API for degree sequences, degree sequence regions, $P$-stability,
alternating trails (edge-deficient, edge-abundant, witness, and pre-witness trails), hostile
configurations, and hinge-flip operations from Péter L. Erdős, Gábor Lippner, Na'ama Nevo, and
Lajos Soukup, *Any fully graphic region of degree sequences can be sampled rapidly*
(`arXiv:2511.13564v1`).

## Main declarations

* `Papers.arxiv_2511_13564.IsDegreeSeq`: positivity (`1 ≤ d i`), upper bound (`d i < n`), and
  even-sum condition defining degree sequences on `Fin n`.
* `Papers.arxiv_2511_13564.realizations`: `Finset (SimpleGraph (Fin n))` of realizations of a
  degree sequence via `(G.neighborSet v).ncard = d v`, avoiding `DecidableRel` diamonds.
* `Papers.arxiv_2511_13564.perturbSeq`, `Papers.arxiv_2511_13564.depressSeq`: degree-sequence
  perturbation $D + 1^{+p}_{+q}$ and depression $D + 1^{-p}_{-q}$ (allowing $p = q$).
* `Papers.arxiv_2511_13564.simpleRegion`, `Papers.arxiv_2511_13564.verySimpleRegion`,
  `Papers.arxiv_2511_13564.IsFullyGraphic`: simple regions $\mathbb{D}(n, \Sigma, c_1, c_2)$,
  very simple regions $\mathbb{D}(n, c_1, c_2)$, and the fully graphic property.
* `Papers.arxiv_2511_13564.partialPP`, `Papers.arxiv_2511_13564.partialPPStrict`,
  `Papers.arxiv_2511_13564.IsPolyStable`, `Papers.arxiv_2511_13564.IsPStable`: perturbation
  quotient $\partial^{++}(D)$ (both `p ≤ q` and strict `p < q` variants), $p$-stability, and
  $P$-stability.
* `Papers.arxiv_2511_13564.IsAltTrail`, `Papers.arxiv_2511_13564.IsEdgeDeficientTrail`,
  `Papers.arxiv_2511_13564.IsEdgeAbundantTrail`, `Papers.arxiv_2511_13564.IsWitnessTrail`,
  `Papers.arxiv_2511_13564.IsPreWitnessTrail`, `Papers.arxiv_2511_13564.trailEdgeSet`,
  `Papers.arxiv_2511_13564.flipTrail`: alternating trails, edge-deficient and edge-abundant
  trails, witness/pre-witness trails, trail edge toggling, and involution.
* `Papers.arxiv_2511_13564.IsHostileConfiguration`: hostile vertex partition $(S, K', Y', R')$ of
  `SimpleGraph (Fin n)`.
* `Papers.arxiv_2511_13564.hingeFlip`: hinge-flip graph transformation $(x, y) \Rightarrow (x, z)$
  and its vertex neighbor-set equations.

## Source correspondence

`p-stable-final.tex` (`arXiv:2511.13564v1`):
* Preliminaries (`\label{sec:prelim}`, lines 168–203): `IsDegreeSeq`, `realizations`,
  `perturbSeq`, `depressSeq`.
* Simple and very simple regions (`\label{eq:VSR}`, lines 180–189):
  `simpleRegion`, `verySimpleRegion`, `IsFullyGraphic`.
* Perturbation quotient and $P$-stability (`\label{eq:localP}`, lines 192–203):
  `partialPP`, `partialPPStrict`, `IsPolyStable`, `IsPStable`.
* Alternating, edge-deficient, edge-abundant, and witness trails (`\label{df:spec-trails}`,
  lines 300–304): `IsAltTrail`, `IsEdgeDeficientTrail`, `IsEdgeAbundantTrail`, `IsWitnessTrail`,
  `flipTrail`.
* Hostile configurations (`\label{df:hostile}`, lines 365–378): `IsHostileConfiguration`.
* Pre-witness trails (`\label{df:testifier}`, lines 509–511): `IsPreWitnessTrail`.
* Hinge-flip operation (`\label{df:hingeflip}`, lines 649–653): `hingeFlip`.

## Formalization Notes

None. (In `\label{eq:localP}` on line 194 of `p-stable-final.tex`, the display index is written
$1 \le i < j \le n$, whereas line 196 and the proof of `\label{tm:main}` on line 337 explicitly
include diagonal perturbations $i = j$; both `partialPP` over $p \le q$ and `partialPPStrict` over
$p < q$ are provided, together with `partialPPStrict_le_partialPP`.)
-/

public section

namespace Papers.arxiv_2511_13564

open Finset SimpleGraph

/-! ### Degree sequences -/

section DegreeSeq

/-- A sequence `d : Fin n → ℕ` is a degree sequence (in the sense of the paper's standing
assumptions) if `1 ≤ d i < n` for every `i : Fin n` and `∑ i, d i` is even. -/
def IsDegreeSeq {n : ℕ} (d : Fin n → ℕ) : Prop :=
  (∀ i, 1 ≤ d i ∧ d i < n) ∧ Even (∑ i, d i)

/-- Definitional equation for `IsDegreeSeq`. -/
theorem isDegreeSeq_def {n : ℕ} (d : Fin n → ℕ) :
    IsDegreeSeq d = ((∀ i, 1 ≤ d i ∧ d i < n) ∧ Even (∑ i, d i)) := by rfl

/-- Characterization of `IsDegreeSeq`. -/
@[simp, grind =]
theorem isDegreeSeq_iff {n : ℕ} (d : Fin n → ℕ) :
    IsDegreeSeq d ↔ (∀ i, 1 ≤ d i ∧ d i < n) ∧ Even (∑ i, d i) := by rfl

/-- Every coordinate of a degree sequence is at least `1`. -/
theorem IsDegreeSeq.pos {n : ℕ} {d : Fin n → ℕ} (hd : IsDegreeSeq d) (i : Fin n) :
    1 ≤ d i := (hd.1 i).1

/-- Every coordinate of a degree sequence is strictly less than `n`. -/
theorem IsDegreeSeq.lt {n : ℕ} {d : Fin n → ℕ} (hd : IsDegreeSeq d) (i : Fin n) :
    d i < n := (hd.1 i).2

/-- The coordinate sum of a degree sequence is even. -/
theorem IsDegreeSeq.even_sum {n : ℕ} {d : Fin n → ℕ} (hd : IsDegreeSeq d) :
    Even (∑ i, d i) := hd.2

/-- A graphical sequence with all coordinates at least `1` satisfies `IsDegreeSeq`. -/
theorem IsDegreeSeq.of_isGraphical {n : ℕ} {d : Fin n → ℕ} (hd : IsGraphical d)
    (hpos : ∀ i, 1 ≤ d i) : IsDegreeSeq d :=
  ⟨fun i ↦ ⟨hpos i, by simpa using hd.lt_card i⟩, hd.even_sum⟩

end DegreeSeq

/-! ### Graph realizations -/

section Realizations

/-- The finite set of all simple graphs on `Fin n` realizing a degree sequence `d : Fin n → ℕ`,
defined via `(G.neighborSet v).ncard = d v` to avoid `DecidableRel` instances. -/
noncomputable def realizations {n : ℕ} (d : Fin n → ℕ) : Finset (SimpleGraph (Fin n)) := by
  classical
  exact Finset.univ.filter fun G : SimpleGraph (Fin n) ↦ ∀ v, (G.neighborSet v).ncard = d v

/-- Membership in `realizations d`. -/
@[simp, grind =]
theorem mem_realizations_iff {n : ℕ} {d : Fin n → ℕ} {G : SimpleGraph (Fin n)} :
    G ∈ realizations d ↔ ∀ v, (G.neighborSet v).ncard = d v := by
  classical
  simp [realizations]

/-- Membership in `realizations d` expressed using `SimpleGraph.degree` when `[DecidableRel G.Adj]`
is available. -/
theorem mem_realizations_iff_degree {n : ℕ} {d : Fin n → ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] : G ∈ realizations d ↔ ∀ v, G.degree v = d v := by
  simp [mem_realizations_iff]

/-- `realizations d` is nonempty if and only if `d` is graphical. -/
theorem nonempty_realizations_iff_isGraphical {n : ℕ} {d : Fin n → ℕ} :
    (realizations d).Nonempty ↔ IsGraphical d := by
  simp only [Finset.Nonempty, mem_realizations_iff, isGraphical_def]

/-- A graphical degree sequence has strictly positive realization count. -/
theorem card_realizations_pos_of_isGraphical {n : ℕ} {d : Fin n → ℕ} (hd : IsGraphical d) :
    0 < (realizations d).card :=
  Finset.card_pos.mpr (nonempty_realizations_iff_isGraphical.mpr hd)

/-- A non-graphical degree sequence has zero realizations. -/
theorem card_realizations_eq_zero_of_not_isGraphical {n : ℕ} {d : Fin n → ℕ}
    (hd : ¬ IsGraphical d) : (realizations d).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  exact fun G hG ↦ hd (nonempty_realizations_iff_isGraphical.mp ⟨G, hG⟩)

end Realizations

/-! ### Perturbation and depression of degree sequences -/

section PerturbDepress

/-- The degree-sequence perturbation `D + 1^{+p}_{+q}`, increasing coordinates `p` and `q` by `1`
each (so `p = q` increases coordinate `p` by `2`). -/
def perturbSeq {n : ℕ} (d : Fin n → ℕ) (p q : Fin n) : Fin n → ℕ :=
  fun i ↦ d i + (if i = p then 1 else 0) + (if i = q then 1 else 0)

/-- Definitional equation for `perturbSeq`. -/
theorem perturbSeq_def {n : ℕ} (d : Fin n → ℕ) (p q : Fin n) :
    perturbSeq d p q = fun i ↦ d i + (if i = p then 1 else 0) + (if i = q then 1 else 0) := by rfl

/-- Evaluation of `perturbSeq` at coordinate `i`. -/
@[simp, grind =]
theorem perturbSeq_apply {n : ℕ} (d : Fin n → ℕ) (p q i : Fin n) :
    perturbSeq d p q i = d i + (if i = p then 1 else 0) + (if i = q then 1 else 0) := by rfl

/-- Symmetry of `perturbSeq` in `p` and `q`. -/
theorem perturbSeq_comm {n : ℕ} (d : Fin n → ℕ) (p q : Fin n) :
    perturbSeq d p q = perturbSeq d q p := by
  ext i; simp only [perturbSeq_apply]; omega

/-- Evaluation of `perturbSeq d p q` at `p` when `p ≠ q`. -/
theorem perturbSeq_apply_left {n : ℕ} (d : Fin n → ℕ) {p q : Fin n} (hpq : p ≠ q) :
    perturbSeq d p q p = d p + 1 := by simp [hpq]

/-- Evaluation of `perturbSeq d p q` at `q` when `p ≠ q`. -/
theorem perturbSeq_apply_right {n : ℕ} (d : Fin n → ℕ) {p q : Fin n} (hpq : p ≠ q) :
    perturbSeq d p q q = d q + 1 := by simp [hpq.symm]

/-- Evaluation of `perturbSeq d p p` at `p`. -/
theorem perturbSeq_apply_self {n : ℕ} (d : Fin n → ℕ) (p : Fin n) :
    perturbSeq d p p p = d p + 2 := by simp

/-- Evaluation of `perturbSeq d p q` away from `p` and `q`. -/
theorem perturbSeq_apply_of_ne {n : ℕ} (d : Fin n → ℕ) {p q i : Fin n}
    (hip : i ≠ p) (hiq : i ≠ q) : perturbSeq d p q i = d i := by simp [hip, hiq]

/-- The degree-sequence depression `D + 1^{-p}_{-q}`, decreasing coordinates `p` and `q` by `1`
each (so `p = q` decreases coordinate `p` by `2`, truncated at `0` in `ℕ`). -/
def depressSeq {n : ℕ} (d : Fin n → ℕ) (p q : Fin n) : Fin n → ℕ :=
  fun i ↦ d i - (if i = p then 1 else 0) - (if i = q then 1 else 0)

/-- Definitional equation for `depressSeq`. -/
theorem depressSeq_def {n : ℕ} (d : Fin n → ℕ) (p q : Fin n) :
    depressSeq d p q = fun i ↦ d i - (if i = p then 1 else 0) - (if i = q then 1 else 0) := by rfl

/-- Evaluation of `depressSeq` at coordinate `i`. -/
@[simp, grind =]
theorem depressSeq_apply {n : ℕ} (d : Fin n → ℕ) (p q i : Fin n) :
    depressSeq d p q i = d i - (if i = p then 1 else 0) - (if i = q then 1 else 0) := by rfl

/-- Symmetry of `depressSeq` in `p` and `q`. -/
theorem depressSeq_comm {n : ℕ} (d : Fin n → ℕ) (p q : Fin n) :
    depressSeq d p q = depressSeq d q p := by
  ext i; simp only [depressSeq_apply]; omega

/-- Depressing a perturbed sequence cancels the perturbation unconditionally. -/
@[simp, grind =]
theorem depressSeq_perturbSeq {n : ℕ} (d : Fin n → ℕ) (p q : Fin n) :
    depressSeq (perturbSeq d p q) p q = d := by
  ext i; simp only [depressSeq_apply, perturbSeq_apply]; omega

/-- Perturbing a depressed sequence cancels the depression when the depressed coordinates are
sufficiently large (`≥ 1`, and `≥ 2` if `p = q`). -/
theorem perturbSeq_depressSeq {n : ℕ} (d : Fin n → ℕ) {p q : Fin n}
    (hp : 1 ≤ d p) (hq : 1 ≤ d q) (hpq : p = q → 2 ≤ d p) :
    perturbSeq (depressSeq d p q) p q = d := by
  ext i; simp only [perturbSeq_apply, depressSeq_apply]
  by_cases hip : i = p <;> by_cases hiq : i = q
  · subst hip; have h2 := hpq hiq; subst hiq; simp only [↓reduceIte]; omega
  · subst hip; simp only [↓reduceIte, hiq]; omega
  · subst hiq; simp only [↓reduceIte, hip]; omega
  · simp [hip, hiq]

/-- Perturbing a degree sequence increases its coordinate sum by `2`. -/
theorem sum_perturbSeq {n : ℕ} (d : Fin n → ℕ) (p q : Fin n) :
    ∑ i, perturbSeq d p q i = ∑ i, d i + 2 := by
  simp [perturbSeq_apply, Finset.sum_add_distrib, add_assoc]

/-- Depressing a degree sequence decreases its coordinate sum by `2` under positivity bounds. -/
theorem sum_depressSeq {n : ℕ} (d : Fin n → ℕ) {p q : Fin n}
    (hp : 1 ≤ d p) (hq : 1 ≤ d q) (hpq : p = q → 2 ≤ d p) :
    ∑ i, depressSeq d p q i + 2 = ∑ i, d i := by
  have h := sum_perturbSeq (depressSeq d p q) p q
  rw [perturbSeq_depressSeq d hp hq hpq] at h
  exact h.symm

end PerturbDepress

/-! ### Degree sequence regions and fully graphic regions -/

section Regions

/-- The simple degree sequence region `\mathbb{D}(n, \Sigma, c_1, c_2)`: all degree sequences of
length `n` with coordinates in `[c₂, c₁]` and sum equal to `σ`. -/
def simpleRegion (n σ c₁ c₂ : ℕ) : Set (Fin n → ℕ) :=
  {d | IsDegreeSeq d ∧ (∀ i, c₂ ≤ d i ∧ d i ≤ c₁) ∧ ∑ i, d i = σ}

/-- Definitional equation for `simpleRegion`. -/
theorem simpleRegion_def (n σ c₁ c₂ : ℕ) :
    simpleRegion n σ c₁ c₂ =
      {d | IsDegreeSeq d ∧ (∀ i, c₂ ≤ d i ∧ d i ≤ c₁) ∧ ∑ i, d i = σ} := by rfl

/-- Membership in `simpleRegion n σ c₁ c₂`. -/
@[simp, grind =]
theorem mem_simpleRegion_iff {n σ c₁ c₂ : ℕ} {d : Fin n → ℕ} :
    d ∈ simpleRegion n σ c₁ c₂ ↔
      IsDegreeSeq d ∧ (∀ i, c₂ ≤ d i ∧ d i ≤ c₁) ∧ ∑ i, d i = σ := by rfl

/-- The very simple degree sequence region `\mathbb{D}(n, c_1, c_2)`: all degree sequences of
length `n` with coordinates in `[c₂, c₁]`. -/
def verySimpleRegion (n c₁ c₂ : ℕ) : Set (Fin n → ℕ) :=
  {d | IsDegreeSeq d ∧ ∀ i, c₂ ≤ d i ∧ d i ≤ c₁}

/-- Definitional equation for `verySimpleRegion`. -/
theorem verySimpleRegion_def (n c₁ c₂ : ℕ) :
    verySimpleRegion n c₁ c₂ = {d | IsDegreeSeq d ∧ ∀ i, c₂ ≤ d i ∧ d i ≤ c₁} := by rfl

/-- Membership in `verySimpleRegion n c₁ c₂`. -/
@[simp, grind =]
theorem mem_verySimpleRegion_iff {n c₁ c₂ : ℕ} {d : Fin n → ℕ} :
    d ∈ verySimpleRegion n c₁ c₂ ↔ IsDegreeSeq d ∧ ∀ i, c₂ ≤ d i ∧ d i ≤ c₁ := by rfl

/-- A degree sequence region `R` on `Fin n` is *fully graphic* if every sequence in `R` is
graphical. -/
def IsFullyGraphic {n : ℕ} (R : Set (Fin n → ℕ)) : Prop :=
  ∀ d ∈ R, IsGraphical d

/-- Definitional equation for `IsFullyGraphic`. -/
theorem isFullyGraphic_def {n : ℕ} (R : Set (Fin n → ℕ)) :
    IsFullyGraphic R = ∀ d ∈ R, IsGraphical d := by rfl

/-- Characterization of `IsFullyGraphic`. -/
@[simp, grind =]
theorem isFullyGraphic_iff {n : ℕ} (R : Set (Fin n → ℕ)) :
    IsFullyGraphic R ↔ ∀ d ∈ R, IsGraphical d := by rfl

/-- Subsets of fully graphic regions are fully graphic. -/
theorem IsFullyGraphic.mono {n : ℕ} {R₁ R₂ : Set (Fin n → ℕ)} (hsub : R₁ ⊆ R₂)
    (hR₂ : IsFullyGraphic R₂) : IsFullyGraphic R₁ :=
  fun d hd ↦ hR₂ d (hsub hd)

/-- Every simple region `simpleRegion n σ c₁ c₂` is a subset of `verySimpleRegion n c₁ c₂`. -/
theorem simpleRegion_subset_verySimpleRegion (n σ c₁ c₂ : ℕ) :
    simpleRegion n σ c₁ c₂ ⊆ verySimpleRegion n c₁ c₂ :=
  fun _ hd ↦ ⟨hd.1, hd.2.1⟩

/-- A very simple region is the union of simple regions over all degree sums `σ`. -/
theorem verySimpleRegion_eq_iUnion_simpleRegion (n c₁ c₂ : ℕ) :
    verySimpleRegion n c₁ c₂ = ⋃ σ, simpleRegion n σ c₁ c₂ := by
  ext d
  simp only [mem_verySimpleRegion_iff, Set.mem_iUnion, mem_simpleRegion_iff]
  exact ⟨fun ⟨hval, hb⟩ ↦ ⟨∑ i, d i, hval, hb, rfl⟩, fun ⟨_, hval, hb, _⟩ ↦ ⟨hval, hb⟩⟩

/-- A very simple region is fully graphic if and only if each constituent simple region is fully
graphic. -/
theorem isFullyGraphic_verySimpleRegion_iff (n c₁ c₂ : ℕ) :
    IsFullyGraphic (verySimpleRegion n c₁ c₂) ↔ ∀ σ, IsFullyGraphic (simpleRegion n σ c₁ c₂) :=
  ⟨fun h σ ↦ h.mono (simpleRegion_subset_verySimpleRegion n σ c₁ c₂),
    fun h d hd ↦ h (∑ i, d i) d ⟨hd.1, hd.2, rfl⟩⟩

end Regions

/-! ### Perturbation quotient and $P$-stability -/

section PStability

/-- The perturbation quotient `\partial^{++}(D)` summed over all pairs `p ≤ q` in `Fin n`
(including diagonal perturbations `p = q`). Returns `0` when `D` is not graphical. -/
noncomputable def partialPP {n : ℕ} (d : Fin n → ℕ) : ℝ :=
  ∑ p : Fin n, ∑ q ∈ Finset.univ.filter (p ≤ ·),
    ((realizations (perturbSeq d p q)).card : ℝ) / ((realizations d).card : ℝ)

/-- Definitional equation for `partialPP`. -/
theorem partialPP_def {n : ℕ} (d : Fin n → ℕ) :
    partialPP d = ∑ p : Fin n, ∑ q ∈ Finset.univ.filter (p ≤ ·),
      ((realizations (perturbSeq d p q)).card : ℝ) / ((realizations d).card : ℝ) := by rfl

/-- The strict perturbation quotient summed over pairs `p < q` in `Fin n`. -/
noncomputable def partialPPStrict {n : ℕ} (d : Fin n → ℕ) : ℝ :=
  ∑ p : Fin n, ∑ q ∈ Finset.univ.filter (p < ·),
    ((realizations (perturbSeq d p q)).card : ℝ) / ((realizations d).card : ℝ)

/-- Definitional equation for `partialPPStrict`. -/
theorem partialPPStrict_def {n : ℕ} (d : Fin n → ℕ) :
    partialPPStrict d = ∑ p : Fin n, ∑ q ∈ Finset.univ.filter (p < ·),
      ((realizations (perturbSeq d p q)).card : ℝ) / ((realizations d).card : ℝ) := by rfl

/-- `partialPP d` is always nonnegative. -/
theorem partialPP_nonneg {n : ℕ} (d : Fin n → ℕ) : 0 ≤ partialPP d := by
  rw [partialPP_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- `partialPPStrict d` is always nonnegative. -/
theorem partialPPStrict_nonneg {n : ℕ} (d : Fin n → ℕ) : 0 ≤ partialPPStrict d := by
  rw [partialPPStrict_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The strict quotient `partialPPStrict d` is bounded above by `partialPP d`. -/
theorem partialPPStrict_le_partialPP {n : ℕ} (d : Fin n → ℕ) :
    partialPPStrict d ≤ partialPP d := by
  rw [partialPPStrict_def, partialPP_def]
  refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun _ _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  intro q hq
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
  exact hq.le

/-- Decomposition of `partialPP d` into `partialPPStrict d` plus the diagonal `p = q` terms. -/
theorem partialPP_eq_add_diag {n : ℕ} (d : Fin n → ℕ) :
    partialPP d = partialPPStrict d +
      ∑ p : Fin n, ((realizations (perturbSeq d p p)).card : ℝ) / ((realizations d).card : ℝ) := by
  simp only [partialPP_def, partialPPStrict_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hsplit : Finset.univ.filter (p ≤ ·) = insert p (Finset.univ.filter (p < ·)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, le_iff_eq_or_lt,
      eq_comm]
  have hp_not : p ∉ Finset.univ.filter (p < ·) := by simp
  rw [hsplit, Finset.sum_insert hp_not, add_comm]

/-- A family of degree sequence regions `R` is `p`-stable (`IsPolyStable R p`) if every graphical
sequence `d ∈ R n` satisfies `partialPP d ≤ p n`. -/
def IsPolyStable (R : ∀ n, Set (Fin n → ℕ)) (p : ℕ → ℝ) : Prop :=
  ∀ n (d : Fin n → ℕ), d ∈ R n → IsGraphical d → partialPP d ≤ p n

/-- Definitional equation for `IsPolyStable`. -/
theorem isPolyStable_def (R : ∀ n, Set (Fin n → ℕ)) (p : ℕ → ℝ) :
    IsPolyStable R p = ∀ n (d : Fin n → ℕ), d ∈ R n → IsGraphical d → partialPP d ≤ p n := by rfl

/-- Characterization of `IsPolyStable`. -/
@[simp, grind =]
theorem isPolyStable_iff (R : ∀ n, Set (Fin n → ℕ)) (p : ℕ → ℝ) :
    IsPolyStable R p ↔ ∀ n (d : Fin n → ℕ), d ∈ R n → IsGraphical d → partialPP d ≤ p n := by rfl

/-- Monotonicity of `IsPolyStable` under region inclusion and upper-bound domination. -/
theorem IsPolyStable.mono {R₁ R₂ : ∀ n, Set (Fin n → ℕ)} {p₁ p₂ : ℕ → ℝ}
    (hR : ∀ n, R₁ n ⊆ R₂ n) (hp : ∀ n, p₂ n ≤ p₁ n) (h : IsPolyStable R₂ p₂) :
    IsPolyStable R₁ p₁ :=
  fun n d hd hgr ↦ (h n d (hR n hd) hgr).trans (hp n)

/-- A family of degree sequence regions `R` is `$P$-stable` if there exists a real polynomial `p`
such that `IsPolyStable R (fun n ↦ p.eval (n : ℝ))`. -/
def IsPStable (R : ∀ n, Set (Fin n → ℕ)) : Prop :=
  ∃ p : Polynomial ℝ, IsPolyStable R (fun n ↦ p.eval (n : ℝ))

/-- Definitional equation for `IsPStable`. -/
theorem isPStable_def (R : ∀ n, Set (Fin n → ℕ)) :
    IsPStable R = ∃ p : Polynomial ℝ, IsPolyStable R (fun n ↦ p.eval (n : ℝ)) := by rfl

/-- Characterization of `IsPStable`. -/
@[simp, grind =]
theorem isPStable_iff (R : ∀ n, Set (Fin n → ℕ)) :
    IsPStable R ↔ ∃ p : Polynomial ℝ, IsPolyStable R (fun n ↦ p.eval (n : ℝ)) := by rfl

/-- Witnessing `IsPStable` from a concrete polynomial bound. -/
theorem IsPolyStable.isPStable {R : ∀ n, Set (Fin n → ℕ)} {p : Polynomial ℝ}
    (h : IsPolyStable R (fun n ↦ p.eval (n : ℝ))) : IsPStable R := ⟨p, h⟩

/-- Subfamilies of `$P$-stable` families are `$P$-stable`. -/
theorem IsPStable.mono {R₁ R₂ : ∀ n, Set (Fin n → ℕ)} (hR : ∀ n, R₁ n ⊆ R₂ n)
    (h : IsPStable R₂) : IsPStable R₁ := by
  rcases h with ⟨p, hp⟩
  exact ⟨p, hp.mono hR (fun _ ↦ le_rfl)⟩

end PStability

/-! ### Alternating trails, witness trails, and trail flipping -/

section AlternatingTrails

/-- An alternating trail in `G` given by a vertex list `vs`: it has at least two vertices
(at least one step), consecutive pairs are distinct vertices whose adjacency in `G` alternates
starting with `startsWithEdge` (`true` for edge-first, `false` for non-edge-first), and no
unordered vertex pair is traversed more than once. -/
def IsAltTrail {V : Type*} (G : SimpleGraph V) (startsWithEdge : Bool) (vs : List V) : Prop :=
  2 ≤ vs.length ∧
  (∀ (k : ℕ) (p : V × V), (vs.zip vs.tail)[k]? = some p →
    p.1 ≠ p.2 ∧ (G.Adj p.1 p.2 ↔ (k % 2 == 0) = startsWithEdge)) ∧
  ((vs.zip vs.tail).map (fun p ↦ s(p.1, p.2))).Nodup

/-- Definitional equation for `IsAltTrail`. -/
theorem isAltTrail_def {V : Type*} (G : SimpleGraph V) (startsWithEdge : Bool) (vs : List V) :
    IsAltTrail G startsWithEdge vs =
      (2 ≤ vs.length ∧
      (∀ (k : ℕ) (p : V × V), (vs.zip vs.tail)[k]? = some p →
        p.1 ≠ p.2 ∧ (G.Adj p.1 p.2 ↔ (k % 2 == 0) = startsWithEdge)) ∧
      ((vs.zip vs.tail).map (fun p ↦ s(p.1, p.2))).Nodup) := by rfl

/-- Characterization of `IsAltTrail`. -/
@[simp, grind =]
theorem isAltTrail_iff {V : Type*} (G : SimpleGraph V) (startsWithEdge : Bool) (vs : List V) :
    IsAltTrail G startsWithEdge vs ↔
      2 ≤ vs.length ∧
      (∀ (k : ℕ) (p : V × V), (vs.zip vs.tail)[k]? = some p →
        p.1 ≠ p.2 ∧ (G.Adj p.1 p.2 ↔ (k % 2 == 0) = startsWithEdge)) ∧
      ((vs.zip vs.tail).map (fun p ↦ s(p.1, p.2))).Nodup := by rfl

/-- An alternating trail has length at least `2`. -/
theorem IsAltTrail.length_ge {V : Type*} {G : SimpleGraph V} {b : Bool} {vs : List V}
    (h : IsAltTrail G b vs) : 2 ≤ vs.length := h.1

/-- Step property at index `k` of an alternating trail. -/
theorem IsAltTrail.step {V : Type*} {G : SimpleGraph V} {b : Bool} {vs : List V}
    (h : IsAltTrail G b vs) {k : ℕ} {p : V × V} (hk : (vs.zip vs.tail)[k]? = some p) :
    p.1 ≠ p.2 ∧ (G.Adj p.1 p.2 ↔ (k % 2 == 0) = b) := h.2.1 k p hk

/-- Edge-set `Nodup` property of an alternating trail. -/
theorem IsAltTrail.nodup_edges {V : Type*} {G : SimpleGraph V} {b : Bool} {vs : List V}
    (h : IsAltTrail G b vs) : ((vs.zip vs.tail).map (fun p ↦ s(p.1, p.2))).Nodup := h.2.2

/-- An *edge-deficient trail* between `p` and `q` in `G`: an alternating trail of odd step-length
starting at `p`, ending at `q`, and beginning with a non-edge (`startsWithEdge = false`). -/
def IsEdgeDeficientTrail {V : Type*} (G : SimpleGraph V) (p q : V) (vs : List V) : Prop :=
  IsAltTrail G false vs ∧ vs.head? = some p ∧ vs.getLast? = some q ∧ Odd (vs.length - 1)

/-- Definitional equation for `IsEdgeDeficientTrail`. -/
theorem isEdgeDeficientTrail_def {V : Type*} (G : SimpleGraph V) (p q : V) (vs : List V) :
    IsEdgeDeficientTrail G p q vs =
      (IsAltTrail G false vs ∧ vs.head? = some p ∧ vs.getLast? = some q ∧ Odd (vs.length - 1)) := by
  rfl

/-- Characterization of `IsEdgeDeficientTrail`. -/
@[simp, grind =]
theorem isEdgeDeficientTrail_iff {V : Type*} (G : SimpleGraph V) (p q : V) (vs : List V) :
    IsEdgeDeficientTrail G p q vs ↔
      IsAltTrail G false vs ∧ vs.head? = some p ∧ vs.getLast? = some q ∧ Odd (vs.length - 1) := by
  rfl

/-- An *edge-abundant trail* between `p` and `q` in `G`: an alternating trail of odd step-length
starting at `p`, ending at `q`, and beginning with an edge (`startsWithEdge = true`). -/
def IsEdgeAbundantTrail {V : Type*} (G : SimpleGraph V) (p q : V) (vs : List V) : Prop :=
  IsAltTrail G true vs ∧ vs.head? = some p ∧ vs.getLast? = some q ∧ Odd (vs.length - 1)

/-- Definitional equation for `IsEdgeAbundantTrail`. -/
theorem isEdgeAbundantTrail_def {V : Type*} (G : SimpleGraph V) (p q : V) (vs : List V) :
    IsEdgeAbundantTrail G p q vs =
      (IsAltTrail G true vs ∧ vs.head? = some p ∧ vs.getLast? = some q ∧ Odd (vs.length - 1)) := by
  rfl

/-- Characterization of `IsEdgeAbundantTrail`. -/
@[simp, grind =]
theorem isEdgeAbundantTrail_iff {V : Type*} (G : SimpleGraph V) (p q : V) (vs : List V) :
    IsEdgeAbundantTrail G p q vs ↔
      IsAltTrail G true vs ∧ vs.head? = some p ∧ vs.getLast? = some q ∧ Odd (vs.length - 1) := by
  rfl

/-- A `k`-witness trail between `p` and `q` in `G`: an edge-abundant alternating trail
(`startsWithEdge = true`) of odd step-length `≤ k` starting at `p` and ending at `q`. -/
def IsWitnessTrail {V : Type*} (G : SimpleGraph V) (k : ℕ) (p q : V) (vs : List V) : Prop :=
  IsAltTrail G true vs ∧ vs.head? = some p ∧ vs.getLast? = some q ∧
    Odd (vs.length - 1) ∧ vs.length - 1 ≤ k

/-- Definitional equation for `IsWitnessTrail`. -/
theorem isWitnessTrail_def {V : Type*} (G : SimpleGraph V) (k : ℕ) (p q : V) (vs : List V) :
    IsWitnessTrail G k p q vs =
      (IsAltTrail G true vs ∧ vs.head? = some p ∧ vs.getLast? = some q ∧
        Odd (vs.length - 1) ∧ vs.length - 1 ≤ k) := by rfl

/-- Characterization of `IsWitnessTrail`. -/
@[simp, grind =]
theorem isWitnessTrail_iff {V : Type*} (G : SimpleGraph V) (k : ℕ) (p q : V) (vs : List V) :
    IsWitnessTrail G k p q vs ↔
      IsAltTrail G true vs ∧ vs.head? = some p ∧ vs.getLast? = some q ∧
        Odd (vs.length - 1) ∧ vs.length - 1 ≤ k := by rfl

/-- A `k`-witness trail is an edge-abundant trail of step-length at most `k`. -/
theorem isWitnessTrail_iff_isEdgeAbundantTrail {V : Type*} (G : SimpleGraph V) (k : ℕ) (p q : V)
    (vs : List V) :
    IsWitnessTrail G k p q vs ↔ IsEdgeAbundantTrail G p q vs ∧ vs.length - 1 ≤ k := by
  simp [isWitnessTrail_iff, isEdgeAbundantTrail_iff, and_assoc]

/-- Underlying alternating trail of a witness trail. -/
theorem IsWitnessTrail.isAltTrail {V : Type*} {G : SimpleGraph V} {k : ℕ} {p q : V}
    {vs : List V} (h : IsWitnessTrail G k p q vs) : IsAltTrail G true vs := h.1

/-- First vertex of a witness trail. -/
theorem IsWitnessTrail.head? {V : Type*} {G : SimpleGraph V} {k : ℕ} {p q : V}
    {vs : List V} (h : IsWitnessTrail G k p q vs) : vs.head? = some p := h.2.1

/-- Last vertex of a witness trail. -/
theorem IsWitnessTrail.getLast? {V : Type*} {G : SimpleGraph V} {k : ℕ} {p q : V}
    {vs : List V} (h : IsWitnessTrail G k p q vs) : vs.getLast? = some q := h.2.2.1

/-- Oddness of the step-length of a witness trail. -/
theorem IsWitnessTrail.odd_length {V : Type*} {G : SimpleGraph V} {k : ℕ} {p q : V}
    {vs : List V} (h : IsWitnessTrail G k p q vs) : Odd (vs.length - 1) := h.2.2.2.1

/-- Upper bound on the step-length of a witness trail. -/
theorem IsWitnessTrail.length_le {V : Type*} {G : SimpleGraph V} {k : ℕ} {p q : V}
    {vs : List V} (h : IsWitnessTrail G k p q vs) : vs.length - 1 ≤ k := h.2.2.2.2

/-- Monotonicity of `IsWitnessTrail` in the length bound `k`. -/
theorem IsWitnessTrail.mono {V : Type*} {G : SimpleGraph V} {k k' : ℕ} {p q : V}
    {vs : List V} (hk : k ≤ k') (h : IsWitnessTrail G k p q vs) :
    IsWitnessTrail G k' p q vs :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.trans hk⟩

/-- A pre-witness trail between `p` and `q` in `G`: an edge-deficient alternating trail
(`startsWithEdge = false`) of odd step-length at most `5` starting at `p` and ending at `q`. -/
def IsPreWitnessTrail {V : Type*} (G : SimpleGraph V) (p q : V) (vs : List V) : Prop :=
  IsAltTrail G false vs ∧ vs.head? = some p ∧ vs.getLast? = some q ∧
    Odd (vs.length - 1) ∧ vs.length - 1 ≤ 5

/-- Definitional equation for `IsPreWitnessTrail`. -/
theorem isPreWitnessTrail_def {V : Type*} (G : SimpleGraph V) (p q : V) (vs : List V) :
    IsPreWitnessTrail G p q vs = (IsAltTrail G false vs ∧ vs.head? = some p ∧
      vs.getLast? = some q ∧ Odd (vs.length - 1) ∧ vs.length - 1 ≤ 5) := by rfl

/-- Characterization of `IsPreWitnessTrail`. -/
@[simp, grind =]
theorem isPreWitnessTrail_iff {V : Type*} (G : SimpleGraph V) (p q : V) (vs : List V) :
    IsPreWitnessTrail G p q vs ↔ IsAltTrail G false vs ∧ vs.head? = some p ∧
      vs.getLast? = some q ∧ Odd (vs.length - 1) ∧ vs.length - 1 ≤ 5 := by rfl

/-- A pre-witness trail is an edge-deficient trail of step-length at most `5`. -/
theorem isPreWitnessTrail_iff_isEdgeDeficientTrail {V : Type*} (G : SimpleGraph V) (p q : V)
    (vs : List V) :
    IsPreWitnessTrail G p q vs ↔ IsEdgeDeficientTrail G p q vs ∧ vs.length - 1 ≤ 5 := by
  simp [isPreWitnessTrail_iff, isEdgeDeficientTrail_iff, and_assoc]

/-- The set of unordered vertex pairs traversed by consecutive entries of a list `vs`. -/
def trailEdgeSet {V : Type*} (vs : List V) : Set (Sym2 V) :=
  {e | ∃ p ∈ vs.zip vs.tail, s(p.1, p.2) = e}

/-- Definitional equation for `trailEdgeSet`. -/
theorem trailEdgeSet_def {V : Type*} (vs : List V) :
    trailEdgeSet vs = {e | ∃ p ∈ vs.zip vs.tail, s(p.1, p.2) = e} := by rfl

/-- Membership in `trailEdgeSet vs`. -/
@[simp, grind =]
theorem mem_trailEdgeSet {V : Type*} {vs : List V} {e : Sym2 V} :
    e ∈ trailEdgeSet vs ↔ ∃ p ∈ vs.zip vs.tail, s(p.1, p.2) = e := by rfl

/-- Toggle all non-diagonal unordered pairs occurring consecutively in `vs` between edges and
non-edges of `G`. -/
def flipTrail {V : Type*} (G : SimpleGraph V) (vs : List V) : SimpleGraph V where
  Adj u v :=
    u ≠ v ∧ ((G.Adj u v ∧ s(u, v) ∉ trailEdgeSet vs) ∨
      (s(u, v) ∈ trailEdgeSet vs ∧ ¬ G.Adj u v))
  symm := ⟨fun _ _ huv ↦ ⟨huv.1.symm, by simpa [G.adj_comm, Sym2.eq_swap] using huv.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency in `flipTrail G vs`. -/
@[simp, grind =]
theorem flipTrail_adj {V : Type*} (G : SimpleGraph V) (vs : List V) {u v : V} :
    (flipTrail G vs).Adj u v ↔
      u ≠ v ∧ ((G.Adj u v ∧ s(u, v) ∉ trailEdgeSet vs) ∨
        (s(u, v) ∈ trailEdgeSet vs ∧ ¬ G.Adj u v)) := by rfl

/-- For a pair `s(u, v)` on `vs`, `flipTrail G vs` toggles adjacency. -/
theorem flipTrail_adj_of_mem {V : Type*} (G : SimpleGraph V) {vs : List V} {u v : V}
    (hne : u ≠ v) (hmem : s(u, v) ∈ trailEdgeSet vs) :
    (flipTrail G vs).Adj u v ↔ ¬ G.Adj u v := by
  simp only [flipTrail_adj, hne, ne_eq, not_false_eq_true, hmem, not_true_eq_false, and_false,
    false_or, true_and]

/-- For a pair `s(u, v)` not on `vs`, `flipTrail G vs` preserves adjacency. -/
theorem flipTrail_adj_of_notMem {V : Type*} (G : SimpleGraph V) {vs : List V} {u v : V}
    (hmem : s(u, v) ∉ trailEdgeSet vs) :
    (flipTrail G vs).Adj u v ↔ G.Adj u v := by
  simp only [flipTrail_adj, hmem, not_false_eq_true, and_true, false_and, or_false,
    and_iff_right_iff_imp]
  exact fun hadj ↦ G.ne_of_adj hadj

/-- Flipping along the same trail `vs` twice recovers `G`. -/
@[simp, grind =]
theorem flipTrail_flipTrail {V : Type*} (G : SimpleGraph V) (vs : List V) :
    flipTrail (flipTrail G vs) vs = G := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hmem : s(u, v) ∈ trailEdgeSet vs
    · rw [flipTrail_adj_of_mem _ huv hmem, flipTrail_adj_of_mem _ huv hmem, not_not]
    · rw [flipTrail_adj_of_notMem _ hmem, flipTrail_adj_of_notMem _ hmem]

end AlternatingTrails

/-! ### Hostile configurations -/

section HostileConfiguration

/-- A hostile configuration `(K', Y', R')` relative to `(p, q)` in `G : SimpleGraph (Fin n)`:
`{p, q}`, `K'`, `Y'`, `R'` partition `Fin n`, `K'` is a clique, `R'` is completely joined to `K'`,
`Y'` is an independent set, `R'` has no edges to `Y'`, and all neighbors of `p` and `q` lie in
`K'`. -/
def IsHostileConfiguration {n : ℕ} (G : SimpleGraph (Fin n)) (p q : Fin n)
    (K' Y' R' : Finset (Fin n)) : Prop :=
  Disjoint ({p, q} : Finset (Fin n)) K' ∧ Disjoint ({p, q} : Finset (Fin n)) Y' ∧
  Disjoint ({p, q} : Finset (Fin n)) R' ∧ Disjoint K' Y' ∧ Disjoint K' R' ∧ Disjoint Y' R' ∧
  ({p, q} : Finset (Fin n)) ∪ K' ∪ Y' ∪ R' = Finset.univ ∧
  G.IsClique (K' : Set (Fin n)) ∧ (∀ x ∈ K', ∀ r ∈ R', G.Adj x r) ∧
  G.IsIndepSet (Y' : Set (Fin n)) ∧ (∀ y ∈ Y', ∀ r ∈ R', ¬ G.Adj y r) ∧
  (∀ w, G.Adj p w ∨ G.Adj q w → w ∈ K')

/-- Definitional equation for `IsHostileConfiguration`. -/
theorem isHostileConfiguration_def {n : ℕ} (G : SimpleGraph (Fin n)) (p q : Fin n)
    (K' Y' R' : Finset (Fin n)) :
    IsHostileConfiguration G p q K' Y' R' =
      (Disjoint ({p, q} : Finset (Fin n)) K' ∧ Disjoint ({p, q} : Finset (Fin n)) Y' ∧
      Disjoint ({p, q} : Finset (Fin n)) R' ∧ Disjoint K' Y' ∧ Disjoint K' R' ∧ Disjoint Y' R' ∧
      ({p, q} : Finset (Fin n)) ∪ K' ∪ Y' ∪ R' = Finset.univ ∧
      G.IsClique (K' : Set (Fin n)) ∧ (∀ x ∈ K', ∀ r ∈ R', G.Adj x r) ∧
      G.IsIndepSet (Y' : Set (Fin n)) ∧ (∀ y ∈ Y', ∀ r ∈ R', ¬ G.Adj y r) ∧
      (∀ w, G.Adj p w ∨ G.Adj q w → w ∈ K')) := by rfl

/-- Characterization of `IsHostileConfiguration`. -/
@[simp, grind =]
theorem isHostileConfiguration_iff {n : ℕ} (G : SimpleGraph (Fin n)) (p q : Fin n)
    (K' Y' R' : Finset (Fin n)) :
    IsHostileConfiguration G p q K' Y' R' ↔
      Disjoint ({p, q} : Finset (Fin n)) K' ∧ Disjoint ({p, q} : Finset (Fin n)) Y' ∧
      Disjoint ({p, q} : Finset (Fin n)) R' ∧ Disjoint K' Y' ∧ Disjoint K' R' ∧ Disjoint Y' R' ∧
      ({p, q} : Finset (Fin n)) ∪ K' ∪ Y' ∪ R' = Finset.univ ∧
      G.IsClique (K' : Set (Fin n)) ∧ (∀ x ∈ K', ∀ r ∈ R', G.Adj x r) ∧
      G.IsIndepSet (Y' : Set (Fin n)) ∧ (∀ y ∈ Y', ∀ r ∈ R', ¬ G.Adj y r) ∧
      (∀ w, G.Adj p w ∨ G.Adj q w → w ∈ K') := by rfl

/-- In a hostile configuration, `p` and `q` are non-adjacent. -/
theorem IsHostileConfiguration.not_adj_pq {n : ℕ} {G : SimpleGraph (Fin n)} {p q : Fin n}
    {K' Y' R' : Finset (Fin n)} (h : IsHostileConfiguration G p q K' Y' R') :
    ¬ G.Adj p q := fun hadj ↦
  Finset.disjoint_left.mp h.1 (by simp) (h.2.2.2.2.2.2.2.2.2.2.2 q (Or.inl hadj))

end HostileConfiguration

/-! ### Hinge-flip operations -/

section HingeFlip

/-- The hinge-flip operation `(x, y) ⇒ (x, z)` on `G`: deletes `s(x, y)` and adds `s(x, z)`. -/
def hingeFlip {V : Type*} (G : SimpleGraph V) (x y z : V) : SimpleGraph V :=
  (G \ fromEdgeSet {s(x, y)}) ⊔ fromEdgeSet {s(x, z)}

/-- Definitional equation for `hingeFlip`. -/
theorem hingeFlip_def {V : Type*} (G : SimpleGraph V) (x y z : V) :
    hingeFlip G x y z = (G \ fromEdgeSet {s(x, y)}) ⊔ fromEdgeSet {s(x, z)} := by rfl

/-- Adjacency characterization for `hingeFlip G x y z`. -/
@[simp, grind =]
theorem hingeFlip_adj {V : Type*} (G : SimpleGraph V) (x y z a b : V) :
    (hingeFlip G x y z).Adj a b ↔
      (G.Adj a b ∧ s(a, b) ≠ s(x, y)) ∨ (s(a, b) = s(x, z) ∧ a ≠ b) := by
  simp only [hingeFlip_def, sup_adj, sdiff_adj, fromEdgeSet_adj, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨hab, hn⟩ ↦ Or.inl ⟨hab, fun hs ↦ hn ⟨hs, hab.ne⟩⟩) Or.inr,
    fun h ↦ h.elim (fun ⟨hab, hne⟩ ↦ Or.inl ⟨hab, fun hs ↦ hne hs.1⟩) Or.inr⟩

/-- Simplified adjacency characterization for `hingeFlip G x y z` when `x ≠ z`. -/
theorem hingeFlip_adj_of_ne {V : Type*} (G : SimpleGraph V) {x y z : V} (hxz : x ≠ z) (a b : V) :
    (hingeFlip G x y z).Adj a b ↔ (G.Adj a b ∧ s(a, b) ≠ s(x, y)) ∨ s(a, b) = s(x, z) := by
  rw [hingeFlip_adj]
  refine ⟨fun h ↦ h.elim Or.inl (fun h2 ↦ Or.inr h2.1),
    fun h ↦ h.elim Or.inl fun heq ↦ Or.inr ⟨heq, ?_⟩⟩
  rintro rfl
  have hdiag : (s(a, a) : Sym2 V).IsDiag := Sym2.mk_isDiag_iff.mpr rfl
  rw [heq, Sym2.mk_isDiag_iff] at hdiag
  exact hxz hdiag

/-- Neighbor set of the hinge vertex `x` after `hingeFlip G x y z`. -/
theorem hingeFlip_neighborSet_left {V : Type*} (G : SimpleGraph V) {x y z : V}
    (hxz : x ≠ z) : (hingeFlip G x y z).neighborSet x = insert z (G.neighborSet x \ {y}) := by
  ext w; simp only [mem_neighborSet, hingeFlip_adj_of_ne G hxz, Set.mem_insert_iff, Set.mem_sdiff,
    Set.mem_singleton_iff, Sym2.eq_iff]
  have hne := fun {a b : V} (hab : G.Adj a b) ↦ hab.ne; grind

/-- Neighbor set of the lost neighbor `y` after `hingeFlip G x y z`. -/
theorem hingeFlip_neighborSet_middle {V : Type*} (G : SimpleGraph V) {x y z : V}
    (hyz : y ≠ z) (hxy : x ≠ y) :
    (hingeFlip G x y z).neighborSet y = G.neighborSet y \ {x} := by
  ext w; simp only [mem_neighborSet, hingeFlip_adj, Set.mem_sdiff, Set.mem_singleton_iff,
    Sym2.eq_iff]
  have hne := fun {a b : V} (hab : G.Adj a b) ↦ hab.ne; grind

/-- Neighbor set of the gained neighbor `z` after `hingeFlip G x y z`. -/
theorem hingeFlip_neighborSet_right {V : Type*} (G : SimpleGraph V) {x y z : V}
    (hxz : x ≠ z) (hyz : y ≠ z) :
    (hingeFlip G x y z).neighborSet z = insert x (G.neighborSet z) := by
  ext w; simp only [mem_neighborSet, hingeFlip_adj_of_ne G hxz, Set.mem_insert_iff, Sym2.eq_iff]
  have hne := fun {a b : V} (hab : G.Adj a b) ↦ hab.ne; grind

/-- Neighbor set of any vertex `w ∉ {x, y, z}` after `hingeFlip G x y z`. -/
theorem hingeFlip_neighborSet_of_ne {V : Type*} (G : SimpleGraph V) {x y z w : V}
    (hwx : w ≠ x) (hwy : w ≠ y) (hwz : w ≠ z) :
    (hingeFlip G x y z).neighborSet w = G.neighborSet w := by
  ext t; simp only [mem_neighborSet, hingeFlip_adj, Sym2.eq_iff]; grind

/-- Neighbor-set cardinality equations for `hingeFlip G x y z`: `y` drops by `1`, `z` increases by
`1`, and all other vertices (including `x`) retain their degree. -/
theorem hingeFlip_ncard_neighborSet {V : Type*} [Finite V] (G : SimpleGraph V)
    {x y z : V} (hyz : y ≠ z) (hxz : x ≠ z) (hxy : G.Adj x y) (hnxz : ¬ G.Adj x z) :
    ((hingeFlip G x y z).neighborSet y).ncard = (G.neighborSet y).ncard - 1 ∧
    ((hingeFlip G x y z).neighborSet z).ncard = (G.neighborSet z).ncard + 1 ∧
    (∀ w, w ≠ y → w ≠ z → ((hingeFlip G x y z).neighborSet w).ncard = (G.neighborSet w).ncard) := by
  have hx_mem_y : x ∈ G.neighborSet y := hxy.symm
  have hx_not_z : x ∉ G.neighborSet z := fun hzx ↦ hnxz hzx.symm
  refine ⟨?_, ?_, fun w hwy hwz ↦ ?_⟩
  · rw [hingeFlip_neighborSet_middle G hyz hxy.ne, Set.ncard_sdiff_singleton_of_mem hx_mem_y]
  · rw [hingeFlip_neighborSet_right G hxz hyz, Set.ncard_insert_of_notMem hx_not_z (Set.toFinite _)]
  · by_cases hwx : w = x
    · subst hwx; rw [hingeFlip_neighborSet_left G hxz]
      have hz_not : z ∉ G.neighborSet w \ {y} := fun hz ↦ hnxz hz.1
      rw [Set.ncard_insert_of_notMem hz_not (Set.toFinite _),
        Set.ncard_sdiff_singleton_of_mem (hxy : y ∈ G.neighborSet w)]
      have hpos : 0 < (G.neighborSet w).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨y, hxy⟩
      omega
    · rw [hingeFlip_neighborSet_of_ne G hwx hwy hwz]

end HingeFlip

end Papers.arxiv_2511_13564
