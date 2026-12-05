module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gopinath Janardhanan, Gunaseelan Mani,
Nancy Delaila John Kennedy, and Yaé Ulrich Gaba, "On Fixed Point Theorems in Bipolar Metric
Spaces Involving Polynomial-Type Contractions", arXiv:2508.05566 (v1),
https://arxiv.org/abs/2508.05566. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Topology.MetricSpace.BipolarMetricSpace.Contraction
public import PaperLib.Topology.FixedPoint.AlmostContraction

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Almost Polynomial Contractions and Weakly Picard Operators on Bipolar Metric Spaces

This module formalizes Section 4 ("The class of almost polynomial contraction") of Janardhanan,
Mani, John Kennedy, and Gaba (`arXiv:2508.05566v1`), establishing fixed-point and Picard
convergence results for covariant almost polynomial contractions on complete bipolar metric spaces,
automatic Picard-continuity for positive constant-coefficient almost polynomial contractions, the
specialization to Berinde's almost contraction fixed-point theorem on complete metric spaces, and
concrete non-uniqueness and non-expansive witnesses, alongside complete counterexamples on genuine
carriers documenting the statement discrepancies in Section 4 of `arXiv:2508.05566v1` (see
`README.md`, `## Formalization Notes`).

## Main declarations

- `Papers.arxiv_2508_05566.IsCovariantAlmostPolyContraction`,
  `Papers.arxiv_2508_05566.IsCentralWeaklyPicard`:
  repaired covariant almost polynomial contractions and central weakly Picard operators on bipolar
  metric spaces.
- `Papers.arxiv_2508_05566.IsLiteralAlmostPolyContraction`,
  `Papers.arxiv_2508_05566.IsWeaklyPicardBipolar`:
  literal predicates from Section 4 of `arXiv:2508.05566v1`, formalized to state sharp
  counterexamples.
- `Papers.arxiv_2508_05566.errata_thm4_1_zero_exponent_counterexample`,
  `Papers.arxiv_2508_05566.errata_cor4_5_off_diagonal_biconvergence_counterexample`,
  `Papers.arxiv_2508_05566.errata_cor4_5_empty_inter_counterexample`: genuine-carrier
  counterexamples to the unrepaired formulations in Section 4.
- `Papers.arxiv_2508_05566.isCentralWeaklyPicard_of_isCovariantAlmostPolyContraction`: every
  Picard-continuous covariant almost polynomial contraction on a complete bipolar metric space with
  nonempty central intersection $E \cap P$ and uniformly positive lower bound on a positive-degree
  coefficient is a central weakly Picard operator.
- `Papers.arxiv_2508_05566.isPicardContinuous_of_const_almostPolyContraction`,
  `Papers.arxiv_2508_05566.isCentralWeaklyPicard_of_const_almostPolyContraction`: positive
  constant-coefficient covariant almost polynomial contractions are automatically Picard-continuous
  and therefore central weakly Picard on complete bipolar metric spaces with nonempty $E \cap P$.
- `Papers.arxiv_2508_05566.berinde_fixedPt_of_const_almostPolyContraction`,
  `Papers.arxiv_2508_05566.isCentralWeaklyPicard_almostContractionTwoFixedMap`: specialization to
  Berinde's almost contraction fixed-point theorem on complete metric spaces and a non-unique
  two-fixed-point witness on $\mathbb{R}$.
- `Papers.arxiv_2508_05566.const_central_nonexpansive_bipolar`,
  `Papers.arxiv_2508_05566.discreteBipolarDistFin3`,
  `Papers.arxiv_2508_05566.weightedBipolarDistFin3`,
  `Papers.arxiv_2508_05566.const_central_nonexpansive_fin3`:
  general and concrete three-point bipolar non-expansiveness of constant central maps.

## Source correspondence

- `bipolar-poly.tex` (`arXiv:2508.05566v1`), Section 4
  (lines 599–749):
  - Definition 4.1 (lines 600–605): `IsCovariantAlmostPolyContraction` (repaired) and
    `IsLiteralAlmostPolyContraction` (literal).
  - Definition 4.2 (lines 606–612): `IsCentralWeaklyPicard` (repaired) and
    `IsWeaklyPicardBipolar` (literal).
  - Theorem 4.1 (lines 613–666):
    `isCentralWeaklyPicard_of_isCovariantAlmostPolyContraction` and
    `errata_thm4_1_zero_exponent_counterexample`.
  - Proposition 4.2 (lines 667–696):
    `isPicardContinuous_of_const_almostPolyContraction`.
  - Corollary 4.3 (lines 698–703):
    `isCentralWeaklyPicard_of_const_almostPolyContraction`,
    `errata_cor4_5_off_diagonal_biconvergence_counterexample`, and
    `errata_cor4_5_empty_inter_counterexample`.
  - Remark 4.4 (lines 704–706):
    `berinde_fixedPt_of_const_almostPolyContraction` and
    `isCentralWeaklyPicard_almostContractionTwoFixedMap`.
  - Example 4.5 (lines 707–749): `const_central_nonexpansive_bipolar`,
    `discreteBipolarDistFin3`, `weightedBipolarDistFin3`, and
    `const_central_nonexpansive_fin3`.
-/

@[expose] public section

open PaperLib.BipolarMetric Filter Set
open scoped Topology

namespace Papers.arxiv_2508_05566

/-! ### Repaired and Literal Definitions of Almost Polynomial Contractions -/

section Definitions

variable {X : Type*}

/-- A mapping $F : X \to X$ is a *covariant almost polynomial contraction* on $(E, P, \vartheta)$
with contraction factor $\pi$, degree $\sigma$, remainder weights $H$, and coefficient functions $q$
if $0 < \pi < 1$, $\sigma \ge 1$, $F$ is covariant on $(E, P)$, $H_\upsilon > 0$ for all
$1 \le \upsilon \le \sigma$, $q_\upsilon(e, f) \ge 0$ on $E \times P$ for all
$0 \le \upsilon \le \sigma$, and for all $e \in E$ and $f \in P$,
$$\sum_{\upsilon = 0}^{\sigma} q_\upsilon(F e, F f)\,\vartheta(F e, F f)^\upsilon
  \le \pi \Bigl(\sum_{\upsilon = 0}^{\sigma} q_\upsilon(e, f)\,\vartheta(e, f)^\upsilon
    + \sum_{\upsilon = 1}^{\sigma} q_\upsilon(e, f)\,H_\upsilon\,\vartheta(F e, f)^\upsilon\Bigr).$$
-/
def IsCovariantAlmostPolyContraction (E P : Set X) (ϑ : X → X → ℝ)
    (π : ℝ) (σ : ℕ) (H : ℕ → ℝ) (q : ℕ → X → X → ℝ) (F : X → X) : Prop :=
  0 < π ∧ π < 1 ∧ 1 ≤ σ ∧ IsCovariantMap E P F ∧
    (∀ υ ∈ Finset.Icc 1 σ, 0 < H υ) ∧
    (∀ υ ∈ Finset.Icc 0 σ, ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → 0 ≤ q υ e f) ∧
    ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P →
      (∑ υ ∈ Finset.Icc 0 σ, q υ (F e) (F f) * ϑ (F e) (F f) ^ υ) ≤
        π * ((∑ υ ∈ Finset.Icc 0 σ, q υ e f * ϑ e f ^ υ) +
          ∑ υ ∈ Finset.Icc 1 σ, q υ e f * H υ * ϑ (F e) f ^ υ)

/-- Definitional unfolding of `IsCovariantAlmostPolyContraction`. -/
lemma isCovariantAlmostPolyContraction_def (E P : Set X) (ϑ : X → X → ℝ)
    (π : ℝ) (σ : ℕ) (H : ℕ → ℝ) (q : ℕ → X → X → ℝ) (F : X → X) :
    IsCovariantAlmostPolyContraction E P ϑ π σ H q F =
      (0 < π ∧ π < 1 ∧ 1 ≤ σ ∧ IsCovariantMap E P F ∧
        (∀ υ ∈ Finset.Icc 1 σ, 0 < H υ) ∧
        (∀ υ ∈ Finset.Icc 0 σ, ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → 0 ≤ q υ e f) ∧
        ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P →
          (∑ υ ∈ Finset.Icc 0 σ, q υ (F e) (F f) * ϑ (F e) (F f) ^ υ) ≤
            π * ((∑ υ ∈ Finset.Icc 0 σ, q υ e f * ϑ e f ^ υ) +
              ∑ υ ∈ Finset.Icc 1 σ, q υ e f * H υ * ϑ (F e) f ^ υ)) := rfl

/-- Unfolding characterization of `IsCovariantAlmostPolyContraction`. -/
@[grind =]
lemma isCovariantAlmostPolyContraction_iff {E P : Set X} {ϑ : X → X → ℝ}
    {π : ℝ} {σ : ℕ} {H : ℕ → ℝ} {q : ℕ → X → X → ℝ} {F : X → X} :
    IsCovariantAlmostPolyContraction E P ϑ π σ H q F ↔
      0 < π ∧ π < 1 ∧ 1 ≤ σ ∧ IsCovariantMap E P F ∧
        (∀ υ ∈ Finset.Icc 1 σ, 0 < H υ) ∧
        (∀ υ ∈ Finset.Icc 0 σ, ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → 0 ≤ q υ e f) ∧
        ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P →
          (∑ υ ∈ Finset.Icc 0 σ, q υ (F e) (F f) * ϑ (F e) (F f) ^ υ) ≤
            π * ((∑ υ ∈ Finset.Icc 0 σ, q υ e f * ϑ e f ^ υ) +
              ∑ υ ∈ Finset.Icc 1 σ, q υ e f * H υ * ϑ (F e) f ^ υ) := Iff.rfl

/-- A mapping $F : X \to X$ is a *central weakly Picard operator* on $(E, P, \vartheta)$ if $F$
admits at least one central fixed point in $E \cap P$ and, for every initial central point
$z_0 \in E \cap P$, the diagonal Picard bisequence $(F^{[\kappa]}(z_0), F^{[\kappa]}(z_0))$
biconverges to a fixed point $u \in E \cap P$ of $F$. -/
def IsCentralWeaklyPicard (E P : Set X) (ϑ : X → X → ℝ) (F : X → X) : Prop :=
  (∃ u ∈ E ∩ P, Function.IsFixedPt F u) ∧
    ∀ ⦃z₀⦄, z₀ ∈ E ∩ P →
      ∃ u ∈ E ∩ P, Function.IsFixedPt F u ∧
        BiconvergesTo E P ϑ (fun κ ↦ F^[κ] z₀) (fun κ ↦ F^[κ] z₀) u

/-- Definitional unfolding of `IsCentralWeaklyPicard`. -/
lemma isCentralWeaklyPicard_def (E P : Set X) (ϑ : X → X → ℝ) (F : X → X) :
    IsCentralWeaklyPicard E P ϑ F =
      ((∃ u ∈ E ∩ P, Function.IsFixedPt F u) ∧
        ∀ ⦃z₀⦄, z₀ ∈ E ∩ P →
          ∃ u ∈ E ∩ P, Function.IsFixedPt F u ∧
            BiconvergesTo E P ϑ (fun κ ↦ F^[κ] z₀) (fun κ ↦ F^[κ] z₀) u) := rfl

/-- Unfolding characterization of `IsCentralWeaklyPicard`. -/
@[grind =]
lemma isCentralWeaklyPicard_iff {E P : Set X} {ϑ : X → X → ℝ} {F : X → X} :
    IsCentralWeaklyPicard E P ϑ F ↔
      (∃ u ∈ E ∩ P, Function.IsFixedPt F u) ∧
        ∀ ⦃z₀⦄, z₀ ∈ E ∩ P →
          ∃ u ∈ E ∩ P, Function.IsFixedPt F u ∧
            BiconvergesTo E P ϑ (fun κ ↦ F^[κ] z₀) (fun κ ↦ F^[κ] z₀) u := Iff.rfl

/-- Literal zero-exponent almost polynomial contraction predicate in which the remainder sum starts
at $\upsilon = 0$ and evaluates $\vartheta(f, F e)^\upsilon$, used to witness that including the
$\upsilon = 0$ remainder term allows fixed-point-free translations. -/
def IsLiteralAlmostPolyContraction (E P : Set X) (ϑ : X → X → ℝ)
    (π : ℝ) (σ : ℕ) (H : ℕ → ℝ) (q : ℕ → X → X → ℝ) (F : X → X) : Prop :=
  0 < π ∧ π < 1 ∧ 1 ≤ σ ∧ IsCovariantMap E P F ∧
    (∀ υ ∈ Finset.Icc 0 σ, 0 < H υ) ∧
    (∀ υ ∈ Finset.Icc 0 σ, ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → 0 ≤ q υ e f) ∧
    ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P →
      (∑ υ ∈ Finset.Icc 0 σ, q υ (F e) (F f) * ϑ (F e) (F f) ^ υ) ≤
        π * ∑ υ ∈ Finset.Icc 0 σ, q υ e f * (ϑ e f ^ υ + H υ * ϑ f (F e) ^ υ)

/-- Definitional unfolding of `IsLiteralAlmostPolyContraction`. -/
lemma isLiteralAlmostPolyContraction_def (E P : Set X) (ϑ : X → X → ℝ)
    (π : ℝ) (σ : ℕ) (H : ℕ → ℝ) (q : ℕ → X → X → ℝ) (F : X → X) :
    IsLiteralAlmostPolyContraction E P ϑ π σ H q F =
      (0 < π ∧ π < 1 ∧ 1 ≤ σ ∧ IsCovariantMap E P F ∧
        (∀ υ ∈ Finset.Icc 0 σ, 0 < H υ) ∧
        (∀ υ ∈ Finset.Icc 0 σ, ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → 0 ≤ q υ e f) ∧
        ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P →
          (∑ υ ∈ Finset.Icc 0 σ, q υ (F e) (F f) * ϑ (F e) (F f) ^ υ) ≤
            π * ∑ υ ∈ Finset.Icc 0 σ, q υ e f * (ϑ e f ^ υ + H υ * ϑ f (F e) ^ υ)) := rfl

/-- Unfolding characterization of `IsLiteralAlmostPolyContraction`. -/
@[grind =]
lemma isLiteralAlmostPolyContraction_iff {E P : Set X} {ϑ : X → X → ℝ}
    {π : ℝ} {σ : ℕ} {H : ℕ → ℝ} {q : ℕ → X → X → ℝ} {F : X → X} :
    IsLiteralAlmostPolyContraction E P ϑ π σ H q F ↔
      0 < π ∧ π < 1 ∧ 1 ≤ σ ∧ IsCovariantMap E P F ∧
        (∀ υ ∈ Finset.Icc 0 σ, 0 < H υ) ∧
        (∀ υ ∈ Finset.Icc 0 σ, ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → 0 ≤ q υ e f) ∧
        ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P →
          (∑ υ ∈ Finset.Icc 0 σ, q υ (F e) (F f) * ϑ (F e) (F f) ^ υ) ≤
            π * ∑ υ ∈ Finset.Icc 0 σ, q υ e f * (ϑ e f ^ υ + H υ * ϑ f (F e) ^ υ) := Iff.rfl

/-- Literal off-diagonal weakly Picard operator predicate requiring that for every independent pair
$g_0 \in E$ and $h_0 \in P$, $(F^{[\kappa]}(g_0), F^{[\kappa]}(h_0))$ biconverges to a fixed point
in $E \cup P$, formalized to witness failure on maps with multiple fixed points. -/
def IsWeaklyPicardBipolar (E P : Set X) (ϑ : X → X → ℝ) (F : X → X) : Prop :=
  (∃ u ∈ E ∪ P, Function.IsFixedPt F u) ∧
    ∀ ⦃g₀⦄, g₀ ∈ E → ∀ ⦃h₀⦄, h₀ ∈ P →
      ∃ u ∈ E ∪ P, Function.IsFixedPt F u ∧
        BiconvergesTo E P ϑ (fun κ ↦ F^[κ] g₀) (fun κ ↦ F^[κ] h₀) u

/-- Definitional unfolding of `IsWeaklyPicardBipolar`. -/
lemma isWeaklyPicardBipolar_def (E P : Set X) (ϑ : X → X → ℝ) (F : X → X) :
    IsWeaklyPicardBipolar E P ϑ F =
      ((∃ u ∈ E ∪ P, Function.IsFixedPt F u) ∧
        ∀ ⦃g₀⦄, g₀ ∈ E → ∀ ⦃h₀⦄, h₀ ∈ P →
          ∃ u ∈ E ∪ P, Function.IsFixedPt F u ∧
            BiconvergesTo E P ϑ (fun κ ↦ F^[κ] g₀) (fun κ ↦ F^[κ] h₀) u) := rfl

/-- Unfolding characterization of `IsWeaklyPicardBipolar`. -/
@[grind =]
lemma isWeaklyPicardBipolar_iff {E P : Set X} {ϑ : X → X → ℝ} {F : X → X} :
    IsWeaklyPicardBipolar E P ϑ F ↔
      (∃ u ∈ E ∪ P, Function.IsFixedPt F u) ∧
        ∀ ⦃g₀⦄, g₀ ∈ E → ∀ ⦃h₀⦄, h₀ ∈ P →
          ∃ u ∈ E ∪ P, Function.IsFixedPt F u ∧
            BiconvergesTo E P ϑ (fun κ ↦ F^[κ] g₀) (fun κ ↦ F^[κ] h₀) u := Iff.rfl

end Definitions

/-! ### Genuine-Carrier Counterexamples to Unrepaired Formulations -/

/-- Counterexample to the zero-exponent remainder formulation: on the complete bipolar metric space
$(\mathbb{R}, \mathbb{R}, \mathrm{dist})$, the translation $F(x) = x + 1$ is covariantly continuous,
Picard-continuous, and satisfies `IsLiteralAlmostPolyContraction` with $\pi = 1/2$,
$\sigma = 1$, $H_0 = 4$, $H_1 = 1$, $q_0 \equiv 2$, and $q_1 \equiv 1 \ge 1$, yet admits no fixed
point in $\mathbb{R}$. -/
theorem errata_thm4_1_zero_exponent_counterexample :
    let E : Set ℝ := Set.univ
    let P : Set ℝ := Set.univ
    let F : ℝ → ℝ := fun x ↦ x + 1
    let H : ℕ → ℝ := fun υ ↦ if υ = 0 then 4 else 1
    let q : ℕ → ℝ → ℝ → ℝ := fun υ _ _ ↦ if υ = 0 then 2 else 1
    IsBipolarMetric E P dist ∧
      IsComplete E P dist ∧
      IsCovariantContinuous E P dist F ∧
      IsPicardContinuous E P dist F ∧
      IsLiteralAlmostPolyContraction E P dist (1 / 2) 1 H q F ∧
      (∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → (1 : ℝ) ≤ q 1 e f) ∧
      (∀ x : ℝ, ¬ Function.IsFixedPt F x) ∧
      ¬ IsWeaklyPicardBipolar E P dist F ∧
      ¬ IsCentralWeaklyPicard E P dist F := by
  dsimp only
  have hcov_cont : IsCovariantContinuous (Set.univ : Set ℝ) Set.univ dist (fun x ↦ x + 1) :=
    isCovariantContinuous_univ_dist_iff.mpr (continuous_id.add continuous_const)
  have hnofix : ∀ x : ℝ, ¬ Function.IsFixedPt (fun y : ℝ ↦ y + 1) x := by
    intro x hx; linarith [hx.eq]
  refine ⟨isBipolarMetric_univ_dist, isComplete_univ_dist_iff.mpr inferInstance, hcov_cont,
    hcov_cont.isPicardContinuous, ?_, fun _ _ _ _ ↦ by norm_num, hnofix,
    fun ⟨⟨u, _, hfu⟩, _⟩ ↦ hnofix u hfu, fun ⟨⟨u, _, hfu⟩, _⟩ ↦ hnofix u hfu⟩
  refine ⟨by norm_num, by norm_num, le_rfl, hcov_cont.isCovariantMap, ?_, ?_, ?_⟩
  · intro υ _; change 0 < (if υ = 0 then (4 : ℝ) else 1); split_ifs <;> norm_num
  · intro υ _ _ _ _ _; change 0 ≤ (if υ = 0 then (2 : ℝ) else 1); split_ifs <;> norm_num
  · intro e _ f _
    have hIcc : Finset.Icc 0 1 = ({0, 1} : Finset ℕ) := by decide
    rw [hIcc]
    simp only [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), ↓reduceIte, Nat.one_ne_zero, pow_zero,
      pow_one]
    have hshift : dist (e + 1) (f + 1) = dist e f := by
      simp only [Real.dist_eq]; ring_nf
    have hstep : dist e (e + 1) = 1 := by
      simp only [Real.dist_eq]; norm_num
    have htri : dist e f ≤ 1 + dist f (e + 1) := by
      have h1 := dist_triangle e (e + 1) f
      rw [hstep, dist_comm (e + 1) f] at h1
      exact h1
    linarith

/-- Counterexample to off-diagonal biconvergence: on $(\mathbb{R}, \mathbb{R}, \mathrm{dist})$, the
identity map $F = \mathrm{id}_{\mathbb{R}}$ satisfies the homogeneous constant-coefficient almost
polynomial contraction inequality for both argument orders $\mathrm{dist}(F e, f)$ and
$\mathrm{dist}(f, F e)$ with $\pi = 1/2$, $\sigma = 1$, $c_1 = 1$, and $H_1 = 2$, yet fails
`IsWeaklyPicardBipolar` because the Picard bisequence starting at $(0, 1)$ does not
biconverge. -/
theorem errata_cor4_5_off_diagonal_biconvergence_counterexample :
    let E : Set ℝ := Set.univ
    let P : Set ℝ := Set.univ
    let F : ℝ → ℝ := id
    IsBipolarMetric E P dist ∧
      IsComplete E P dist ∧
      (∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P →
        (∑ υ ∈ Finset.Icc 1 1, (1 : ℝ) * dist (F e) (F f) ^ υ) ≤
          (1 / 2) * ∑ υ ∈ Finset.Icc 1 1, (1 : ℝ) * (dist e f ^ υ + 2 * dist (F e) f ^ υ)) ∧
      (∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P →
        (∑ υ ∈ Finset.Icc 1 1, (1 : ℝ) * dist (F e) (F f) ^ υ) ≤
          (1 / 2) * ∑ υ ∈ Finset.Icc 1 1, (1 : ℝ) * (dist e f ^ υ + 2 * dist f (F e) ^ υ)) ∧
      ¬ IsWeaklyPicardBipolar E P dist F := by
  dsimp only
  refine ⟨isBipolarMetric_univ_dist, isComplete_univ_dist_iff.mpr inferInstance, ?_, ?_, ?_⟩
  · intro e _ f _
    simp only [Finset.Icc_self, Finset.sum_singleton, id_eq, pow_one, one_mul]
    linarith [dist_nonneg (x := e) (y := f)]
  · intro e _ f _
    simp only [Finset.Icc_self, Finset.sum_singleton, id_eq, pow_one, one_mul, dist_comm f e]
    linarith [dist_nonneg (x := e) (y := f)]
  · intro hwp
    rcases hwp.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) with ⟨u, _, _, hbi⟩
    have h0 : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (nhds u) := by
      simpa using leftConvergesTo_dist_iff.mp hbi.leftConvergesTo
    have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds u) := by
      simpa using rightConvergesTo_dist_iff.mp hbi.rightConvergesTo
    have hu0 : u = 0 := tendsto_nhds_unique h0 tendsto_const_nhds
    have hu1 : u = 1 := tendsto_nhds_unique h1 tendsto_const_nhds
    linarith

/-- Counterexample when $E \cap P = \emptyset$: on $\mathbb{R} \times \mathbb{R}$ with parallel
closed lines $E = \mathbb{R} \times \{0\}$ and $P = \mathbb{R} \times \{1\}$,
$(E, P, \mathrm{dist})$ is a complete bipolar metric space and the horizontal translation
$F(x, y) = (x + 1, y)$ is covariantly continuous, Picard-continuous, and satisfies the homogeneous
constant-coefficient almost polynomial contraction inequality with $\pi = 1/2$, $\sigma = 1$,
$c_1 = 1$, and $H_1 = 4$, yet has no fixed points in $\mathbb{R} \times \mathbb{R}$. -/
theorem errata_cor4_5_empty_inter_counterexample :
    let E : Set (ℝ × ℝ) := {p | p.2 = 0}
    let P : Set (ℝ × ℝ) := {p | p.2 = 1}
    let F : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 + 1, p.2)
    IsBipolarMetric E P dist ∧
      IsComplete E P dist ∧
      E ∩ P = ∅ ∧
      IsCovariantContinuous E P dist F ∧
      IsPicardContinuous E P dist F ∧
      (∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P →
        (∑ υ ∈ Finset.Icc 1 1, (1 : ℝ) * dist (F e) (F f) ^ υ) ≤
          (1 / 2) * ∑ υ ∈ Finset.Icc 1 1, (1 : ℝ) * (dist e f ^ υ + 4 * dist (F e) f ^ υ)) ∧
      (∀ z : ℝ × ℝ, ¬ Function.IsFixedPt F z) ∧
      ¬ IsWeaklyPicardBipolar E P dist F ∧
      ¬ IsCentralWeaklyPicard E P dist F := by
  dsimp only
  let E : Set (ℝ × ℝ) := {p | p.2 = 0}
  let P : Set (ℝ × ℝ) := {p | p.2 = 1}
  let F : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 + 1, p.2)
  have hE_ne : E.Nonempty := ⟨(0, 0), rfl⟩
  have hP_ne : P.Nonempty := ⟨(0, 1), rfl⟩
  have hE_cl : IsClosed E := isClosed_eq continuous_snd continuous_const
  have hP_cl : IsClosed P := isClosed_eq continuous_snd continuous_const
  have hF_cont : Continuous F := (continuous_fst.add continuous_const).prodMk continuous_snd
  have hcov : IsCovariantMap E P F := ⟨fun _ hp ↦ hp, fun _ hp ↦ hp⟩
  have hcov_cont : IsCovariantContinuous E P dist F := by
    refine ⟨hcov, fun g _ v _ hgv ↦ ?_, fun h _ u _ hhu ↦ ?_⟩
    · exact leftConvergesTo_dist_iff.mpr
        ((hF_cont.tendsto v).comp (leftConvergesTo_dist_iff.mp hgv))
    · exact rightConvergesTo_dist_iff.mpr
        ((hF_cont.tendsto u).comp (rightConvergesTo_dist_iff.mp hhu))
  have hempty : E ∩ P = ∅ := by
    ext p
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
    rintro ⟨h0, h1⟩
    have hp0 : p.2 = 0 := h0
    have hp1 : p.2 = 1 := h1
    linarith
  have hnofix : ∀ z : ℝ × ℝ, ¬ Function.IsFixedPt F z := by
    intro z hz
    have h1 := congrArg Prod.fst hz.eq
    dsimp only [F] at h1
    linarith
  refine ⟨isBipolarMetric_dist hE_ne hP_ne, IsComplete.of_isClosed_metricSpace hE_cl hP_cl,
    hempty, hcov_cont, hcov_cont.isPicardContinuous, ?_, hnofix,
    fun ⟨⟨u, _, hfu⟩, _⟩ ↦ hnofix u hfu, fun ⟨⟨u, _, hfu⟩, _⟩ ↦ hnofix u hfu⟩
  intro e he f hf
  simp only [Finset.Icc_self, Finset.sum_singleton, pow_one, one_mul]
  have he2 : e.2 = 0 := he
  have hf2 : f.2 = 1 := hf
  have hdist_FF : dist (F e) (F f) = dist e f := by
    simp only [F, Prod.dist_eq, Real.dist_eq]
    congr 1; ring_nf
  have hdist_step : dist e (F e) = 1 := by
    simp only [F, Prod.dist_eq, Real.dist_eq, sub_self, abs_zero]
    have h1 : |e.1 - (e.1 + 1)| = 1 := by
      rw [show e.1 - (e.1 + 1) = -1 by ring, abs_neg, abs_one]
    rw [h1]; norm_num
  have hgap : (1 : ℝ) ≤ dist (F e) f := by
    have h2 : dist (F e).2 f.2 ≤ dist (F e) f := by
      rw [Prod.dist_eq]; exact le_max_right _ _
    have h01 : dist (F e).2 f.2 = 1 := by
      simp only [F, he2, hf2, Real.dist_eq]; norm_num
    linarith
  have htri : dist e f ≤ 1 + dist (F e) f := by
    have ht := dist_triangle e (F e) f
    rwa [hdist_step] at ht
  linarith

/-! ### Central Weakly Picard Theorem for Covariant Almost Polynomial Contractions -/

section MainTheorems

variable {X : Type*}

/-- Along any central Picard orbit $z_\kappa = F^{[\kappa]}(z_0)$ ($z_0 \in E \cap P$) of a
Picard-continuous covariant almost polynomial contraction on a complete bipolar metric space with a
uniformly positive lower bound on $q_\rho$ ($1 \le \rho \le \sigma$), $(z_\kappa, z_\kappa)$
biconverges to a central fixed point of $F$. -/
private lemma central_orbit_biconvergesTo_fixedPt {E P : Set X} {ϑ : X → X → ℝ}
    {π : ℝ} {σ ρ : ℕ} {Q : ℝ} {H : ℕ → ℝ} {q : ℕ → X → X → ℝ} {F : X → X}
    (hϑ : IsBipolarMetric E P ϑ) (hcomp : IsComplete E P ϑ)
    (hapc : IsCovariantAlmostPolyContraction E P ϑ π σ H q F)
    (hpic : IsPicardContinuous E P ϑ F) (hρ : ρ ∈ Finset.Icc 1 σ) (hQpos : 0 < Q)
    (hQ : ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → Q ≤ q ρ e f) {z₀ : X} (hz₀ : z₀ ∈ E ∩ P) :
    ∃ u ∈ E ∩ P, Function.IsFixedPt F u ∧
      BiconvergesTo E P ϑ (fun κ ↦ F^[κ] z₀) (fun κ ↦ F^[κ] z₀) u := by
  have hπ₀ : 0 < π := hapc.1
  have hπ₁ : π < 1 := hapc.2.1
  have hcov : IsCovariantMap E P F := hapc.2.2.2.1
  have hq_nn := hapc.2.2.2.2.2.1
  have hineq := hapc.2.2.2.2.2.2
  let z : ℕ → X := fun κ ↦ F^[κ] z₀
  have hz : ∀ κ, z κ ∈ E ∩ P := fun κ ↦ (hcov.mapsTo_inter.iterate κ) hz₀
  have hz_succ : ∀ κ, F (z κ) = z (κ + 1) := fun κ ↦ (Function.iterate_succ_apply' F κ z₀).symm
  let S : ℕ → ℝ :=
    fun n ↦ ∑ υ ∈ Finset.Icc 0 σ, q υ (z n) (z (n + 1)) * ϑ (z n) (z (n + 1)) ^ υ
  have hterm_nn : ∀ n, ∀ υ ∈ Finset.Icc 0 σ,
      0 ≤ q υ (z n) (z (n + 1)) * ϑ (z n) (z (n + 1)) ^ υ :=
    fun n υ hυ ↦ mul_nonneg (hq_nn υ hυ (hz n).1 (hz (n + 1)).2)
      (pow_nonneg (hϑ.nonneg (hz n).1 (hz (n + 1)).2) υ)
  have hS_step : ∀ n, S (n + 1) ≤ π * S n := by
    intro n
    have h1 := hineq (hz n).1 (hz (n + 1)).2
    rw [hz_succ n, hz_succ (n + 1)] at h1
    have hrem_zero :
        (∑ υ ∈ Finset.Icc 1 σ,
          q υ (z n) (z (n + 1)) * H υ * ϑ (z (n + 1)) (z (n + 1)) ^ υ) = 0 := by
      refine Finset.sum_eq_zero fun υ hυ ↦ ?_
      have hυ1 : 1 ≤ υ := (Finset.mem_Icc.mp hυ).1
      rw [hϑ.self_central (hz (n + 1)), zero_pow (by omega), mul_zero]
    rw [hrem_zero, add_zero] at h1
    exact h1
  have hS_geom : ∀ n, S n ≤ S 0 * π ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        S (n + 1) ≤ π * S n := hS_step n
        _ ≤ π * (S 0 * π ^ n) := mul_le_mul_of_nonneg_left ih hπ₀.le
        _ = S 0 * π ^ (n + 1) := by rw [pow_succ]; ring
  rcases Finset.mem_Icc.mp hρ with ⟨hρ1, hρσ⟩
  have hρ0 : ρ ∈ Finset.Icc 0 σ := Finset.mem_Icc.mpr ⟨Nat.zero_le ρ, hρσ⟩
  have hS0_nn : 0 ≤ S 0 := Finset.sum_nonneg (hterm_nn 0)
  have hpow_le : ∀ n, ϑ (z n) (z (n + 1)) ^ ρ ≤ (S 0 / Q) * π ^ n := by
    intro n
    have hsingle : q ρ (z n) (z (n + 1)) * ϑ (z n) (z (n + 1)) ^ ρ ≤ S n :=
      Finset.single_le_sum (hterm_nn n) hρ0
    have hQle : Q * ϑ (z n) (z (n + 1)) ^ ρ ≤ S 0 * π ^ n := calc
      Q * ϑ (z n) (z (n + 1)) ^ ρ
        ≤ q ρ (z n) (z (n + 1)) * ϑ (z n) (z (n + 1)) ^ ρ :=
          mul_le_mul_of_nonneg_right (hQ (hz n).1 (hz (n + 1)).2)
            (pow_nonneg (hϑ.nonneg (hz n).1 (hz (n + 1)).2) ρ)
      _ ≤ S n := hsingle
      _ ≤ S 0 * π ^ n := hS_geom n
    rw [div_mul_eq_mul_div, le_div_iff₀ hQpos]
    linarith
  let invρ : ℝ := (ρ : ℝ)⁻¹
  let C : ℝ := (S 0 / Q) ^ invρ
  let r : ℝ := π ^ invρ
  have hρ_pos : (0 : ℝ) < ρ := by exact_mod_cast (show 0 < ρ by omega)
  have hinvρ_pos : 0 < invρ := inv_pos.mpr hρ_pos
  have hSQ_nn : 0 ≤ S 0 / Q := div_nonneg hS0_nn hQpos.le
  have hC_nn : 0 ≤ C := Real.rpow_nonneg hSQ_nn invρ
  have hr_nn : 0 ≤ r := Real.rpow_nonneg hπ₀.le invρ
  have hr_lt : r < 1 := Real.rpow_lt_one hπ₀.le hπ₁ hinvρ_pos
  have hC_pow : C ^ ρ = S 0 / Q := by
    rw [← Real.rpow_natCast C ρ, ← Real.rpow_mul hSQ_nn, inv_mul_cancel₀ hρ_pos.ne', Real.rpow_one]
  have hr_pow : r ^ ρ = π := by
    rw [← Real.rpow_natCast r ρ, ← Real.rpow_mul hπ₀.le, inv_mul_cancel₀ hρ_pos.ne', Real.rpow_one]
  have hstep : ∀ n, ϑ (z n) (z (n + 1)) ≤ C * r ^ n := by
    intro n
    have hCR_pow : (C * r ^ n) ^ ρ = (S 0 / Q) * π ^ n := by
      rw [mul_pow, ← pow_mul, mul_comm n ρ, pow_mul, hC_pow, hr_pow]
    have hCR_nn : 0 ≤ C * r ^ n := mul_nonneg hC_nn (pow_nonneg hr_nn n)
    by_contra! hgt
    have hlt_pow : (C * r ^ n) ^ ρ < ϑ (z n) (z (n + 1)) ^ ρ :=
      pow_lt_pow_left₀ hgt hCR_nn (by omega)
    linarith [hpow_le n]
  have hcauchy : IsCauchyBiseq ϑ z z :=
    hϑ.isCauchyBiseq_diag_of_step_geom_decay hz hr_nn hr_lt hC_nn hstep
  rcases isComplete_iff.mp hcomp z z
    (isBiseq_iff.mpr ⟨fun κ ↦ (hz κ).1, fun κ ↦ (hz κ).2⟩) hcauchy with ⟨u, hu_conv⟩
  have hu_fix : Function.IsFixedPt F u :=
    hϑ.isFixedPt_of_isPicardContinuous hcov hpic hz₀.1 hu_conv.mem_inter hu_conv.leftConvergesTo
  exact ⟨u, hu_conv.mem_inter, hu_fix, hu_conv⟩

/-- Every Picard-continuous covariant almost polynomial contraction on a complete bipolar metric
space $(E, P, \vartheta)$ with nonempty central overlap $E \cap P$ and a uniform positive lower
bound $q_\rho(e, f) \ge Q > 0$ at some degree $\rho \in \{1, \dots, \sigma\}$ is a central weakly
Picard operator. -/
theorem isCentralWeaklyPicard_of_isCovariantAlmostPolyContraction
    {E P : Set X} {ϑ : X → X → ℝ} {π : ℝ} {σ ρ : ℕ} {Q : ℝ}
    {H : ℕ → ℝ} {q : ℕ → X → X → ℝ} {F : X → X}
    (hϑ : IsBipolarMetric E P ϑ) (hcomp : IsComplete E P ϑ) (hinter : (E ∩ P).Nonempty)
    (hapc : IsCovariantAlmostPolyContraction E P ϑ π σ H q F)
    (hpic : IsPicardContinuous E P ϑ F) (hρ : ρ ∈ Finset.Icc 1 σ) (hQpos : 0 < Q)
    (hQ : ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → Q ≤ q ρ e f) :
    IsCentralWeaklyPicard E P ϑ F := by
  have horbit : ∀ ⦃z₀⦄, z₀ ∈ E ∩ P →
      ∃ u ∈ E ∩ P, Function.IsFixedPt F u ∧
        BiconvergesTo E P ϑ (fun κ ↦ F^[κ] z₀) (fun κ ↦ F^[κ] z₀) u :=
    fun _ hz₀ ↦ central_orbit_biconvergesTo_fixedPt hϑ hcomp hapc hpic hρ hQpos hQ hz₀
  rcases hinter with ⟨z₀, hz₀⟩
  rcases horbit hz₀ with ⟨u, hu_mem, hu_fix, _⟩
  exact ⟨⟨u, hu_mem, hu_fix⟩, horbit⟩

/-! ### Constant-Coefficient Automatic Picard-Continuity and Berinde Specialization -/

/-- Rewriting a sum over `Finset.Icc 0 σ` whose zero-index weight vanishes into a sum over
`Finset.Icc 1 σ`. -/
private lemma sum_Icc_zero_ite_eq_sum_Icc_one (σ : ℕ) (c f : ℕ → ℝ) :
    (∑ υ ∈ Finset.Icc 0 σ, (if υ = 0 then 0 else c υ) * f υ) =
      ∑ υ ∈ Finset.Icc 1 σ, c υ * f υ := by
  have hsub : Finset.Icc 1 σ ⊆ Finset.Icc 0 σ :=
    Finset.Icc_subset_Icc (Nat.zero_le 1) le_rfl
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun υ hυ ↦ ?_
    have hne : υ ≠ 0 := by have := (Finset.mem_Icc.mp hυ).1; omega
    simp [hne]
  · intro υ hυ0 hυ1
    have h0 : υ = 0 := by
      rcases Finset.mem_Icc.mp hυ0 with ⟨_, hhi⟩
      rw [Finset.mem_Icc, not_and_or] at hυ1
      omega
    simp [h0]

/-- Viewing a positive constant-coefficient homogeneous almost polynomial contraction as an
`IsCovariantAlmostPolyContraction` with $q_0 \equiv 0$ and $q_\upsilon \equiv c_\upsilon$ for
$\upsilon \ge 1$. -/
theorem isCovariantAlmostPolyContraction_of_const {E P : Set X} {ϑ : X → X → ℝ}
    {π : ℝ} {σ : ℕ} {c H : ℕ → ℝ} {F : X → X}
    (hπ₀ : 0 < π) (hπ₁ : π < 1) (hσ : 1 ≤ σ) (hcov : IsCovariantMap E P F)
    (hc : ∀ υ ∈ Finset.Icc 1 σ, 0 < c υ) (hH : ∀ υ ∈ Finset.Icc 1 σ, 0 < H υ)
    (hineq : ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P →
      (∑ υ ∈ Finset.Icc 1 σ, c υ * ϑ (F e) (F f) ^ υ) ≤
        π * ∑ υ ∈ Finset.Icc 1 σ, c υ * (ϑ e f ^ υ + H υ * ϑ (F e) f ^ υ)) :
    IsCovariantAlmostPolyContraction E P ϑ π σ H
      (fun υ _ _ ↦ if υ = 0 then 0 else c υ) F := by
  refine ⟨hπ₀, hπ₁, hσ, hcov, hH, ?_, ?_⟩
  · intro υ hυ _ _ _ _
    dsimp only
    by_cases h0 : υ = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      rcases Finset.mem_Icc.mp hυ with ⟨_, hhi⟩
      exact (hc υ (Finset.mem_Icc.mpr ⟨by omega, hhi⟩)).le
  · intro e he f hf
    dsimp only
    rw [sum_Icc_zero_ite_eq_sum_Icc_one, sum_Icc_zero_ite_eq_sum_Icc_one]
    have hsplit :
        (∑ υ ∈ Finset.Icc 1 σ, c υ * ϑ e f ^ υ) +
          (∑ υ ∈ Finset.Icc 1 σ, (if υ = 0 then 0 else c υ) * H υ * ϑ (F e) f ^ υ) =
        ∑ υ ∈ Finset.Icc 1 σ, c υ * (ϑ e f ^ υ + H υ * ϑ (F e) f ^ υ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun υ hυ ↦ ?_
      have hne : υ ≠ 0 := by have := (Finset.mem_Icc.mp hυ).1; omega
      simp only [hne, ↓reduceIte]; ring
    rw [hsplit]
    exact hineq he hf

/-- Finite sums of real-valued sequences tending to $0$ tend to $0$. -/
private lemma tendsto_sum_nhds_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Any covariant almost polynomial contraction on $(E, P, \vartheta)$ with $q_0 \equiv 0$,
uniformly bounded coefficients $q_\upsilon(e, f) \le W_\upsilon$ for $1 \le \upsilon \le \sigma$,
and uniformly positive linear coefficient $q_1(e, f) \ge Q > 0$ is Picard-continuous. -/
theorem isPicardContinuous_of_isCovariantAlmostPolyContraction_zero_const
    {E P : Set X} {ϑ : X → X → ℝ} {π Q : ℝ} {σ : ℕ} {H W : ℕ → ℝ} {q : ℕ → X → X → ℝ}
    {F : X → X} (hϑ : IsBipolarMetric E P ϑ)
    (hapc : IsCovariantAlmostPolyContraction E P ϑ π σ H q F)
    (hq₀ : ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → q 0 e f = 0)
    (hW : ∀ υ ∈ Finset.Icc 1 σ, ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → q υ e f ≤ W υ)
    (hQpos : 0 < Q) (hQ : ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → Q ≤ q 1 e f) :
    IsPicardContinuous E P ϑ F := by
  have hπ₀ : 0 < π := hapc.1
  have hσ : 1 ≤ σ := hapc.2.2.1
  have hcov : IsCovariantMap E P F := hapc.2.2.2.1
  have hH := hapc.2.2.2.2.1
  have hq_nn := hapc.2.2.2.2.2.1
  have hineq := hapc.2.2.2.2.2.2
  have h1_mem0 : 1 ∈ Finset.Icc 0 σ := Finset.mem_Icc.mpr ⟨Nat.zero_le 1, hσ⟩
  intro g hg h hh hlim
  have hshift_lc : LeftConvergesTo ϑ (fun κ ↦ F (F^[κ] g)) h := by
    simpa only [Function.iterate_succ_apply'] using hlim.shift 1
  rw [leftConvergesTo_iff] at hlim hshift_lc ⊢
  let U : ℕ → ℝ := fun κ ↦
    (π / Q) * ∑ υ ∈ Finset.Icc 1 σ,
      W υ * (ϑ (F^[κ] g) h ^ υ + H υ * ϑ (F (F^[κ] g)) h ^ υ)
  have hU_lim : Tendsto U atTop (nhds 0) := by
    have hsum_lim :
        Tendsto (fun κ ↦ ∑ υ ∈ Finset.Icc 1 σ,
          W υ * (ϑ (F^[κ] g) h ^ υ + H υ * ϑ (F (F^[κ] g)) h ^ υ)) atTop (nhds 0) := by
      refine tendsto_sum_nhds_zero (Finset.Icc 1 σ) _ fun υ hυ ↦ ?_
      have hυ_ne : υ ≠ 0 := by have := (Finset.mem_Icc.mp hυ).1; omega
      have hp1 : Tendsto (fun κ ↦ ϑ (F^[κ] g) h ^ υ) atTop (nhds 0) := by
        simpa [zero_pow hυ_ne] using hlim.pow υ
      have hp2 : Tendsto (fun κ ↦ ϑ (F (F^[κ] g)) h ^ υ) atTop (nhds 0) := by
        simpa [zero_pow hυ_ne] using hshift_lc.pow υ
      simpa using tendsto_const_nhds.mul (hp1.add (tendsto_const_nhds.mul hp2))
    simpa [U] using tendsto_const_nhds.mul hsum_lim
  refine squeeze_zero
    (fun κ ↦ hϑ.nonneg (hcov.1 ((hcov.1.iterate κ) hg)) (hcov.2 hh)) (fun κ ↦ ?_) hU_lim
  have hgκ : F^[κ] g ∈ E := (hcov.1.iterate κ) hg
  have hFgκ : F (F^[κ] g) ∈ E := hcov.1 hgκ
  have hFh : F h ∈ P := hcov.2 hh
  have hsingle :
      Q * ϑ (F (F^[κ] g)) (F h) ≤
        ∑ υ ∈ Finset.Icc 0 σ, q υ (F (F^[κ] g)) (F h) * ϑ (F (F^[κ] g)) (F h) ^ υ := by
    have hle1 :
        Q * ϑ (F (F^[κ] g)) (F h) ≤ q 1 (F (F^[κ] g)) (F h) * ϑ (F (F^[κ] g)) (F h) ^ 1 := by
      rw [pow_one]
      exact mul_le_mul_of_nonneg_right (hQ hFgκ hFh) (hϑ.nonneg hFgκ hFh)
    exact hle1.trans (Finset.single_le_sum
      (fun υ hυ ↦ mul_nonneg (hq_nn υ hυ hFgκ hFh) (pow_nonneg (hϑ.nonneg hFgκ hFh) υ)) h1_mem0)
  have hsum0_eq :
      (∑ υ ∈ Finset.Icc 0 σ, q υ (F^[κ] g) h * ϑ (F^[κ] g) h ^ υ) =
        ∑ υ ∈ Finset.Icc 1 σ, q υ (F^[κ] g) h * ϑ (F^[κ] g) h ^ υ := by
    have hsub : Finset.Icc 1 σ ⊆ Finset.Icc 0 σ :=
      Finset.Icc_subset_Icc (Nat.zero_le 1) le_rfl
    rw [← Finset.sum_subset hsub]
    intro υ hυ0 hυ1
    have h0 : υ = 0 := by
      rcases Finset.mem_Icc.mp hυ0 with ⟨_, hhi⟩
      rw [Finset.mem_Icc, not_and_or] at hυ1
      omega
    rw [h0, hq₀ hgκ hh, zero_mul]
  have hrhs_le :
      (∑ υ ∈ Finset.Icc 1 σ, q υ (F^[κ] g) h * ϑ (F^[κ] g) h ^ υ) +
        (∑ υ ∈ Finset.Icc 1 σ, q υ (F^[κ] g) h * H υ * ϑ (F (F^[κ] g)) h ^ υ) ≤
      ∑ υ ∈ Finset.Icc 1 σ, W υ * (ϑ (F^[κ] g) h ^ υ + H υ * ϑ (F (F^[κ] g)) h ^ υ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun υ hυ ↦ ?_
    have hWυ : q υ (F^[κ] g) h ≤ W υ := hW υ hυ hgκ hh
    have hHυ : 0 ≤ H υ := (hH υ hυ).le
    have hd1 : 0 ≤ ϑ (F^[κ] g) h ^ υ := pow_nonneg (hϑ.nonneg hgκ hh) υ
    have hd2 : 0 ≤ ϑ (F (F^[κ] g)) h ^ υ := pow_nonneg (hϑ.nonneg hFgκ hh) υ
    have hb1 : q υ (F^[κ] g) h * ϑ (F^[κ] g) h ^ υ ≤ W υ * ϑ (F^[κ] g) h ^ υ :=
      mul_le_mul_of_nonneg_right hWυ hd1
    have hb2 :
        q υ (F^[κ] g) h * H υ * ϑ (F (F^[κ] g)) h ^ υ ≤ W υ * (H υ * ϑ (F (F^[κ] g)) h ^ υ) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hWυ (mul_nonneg hHυ hd2)
    linarith
  have htot :
      Q * ϑ (F (F^[κ] g)) (F h) ≤
        π * ∑ υ ∈ Finset.Icc 1 σ, W υ * (ϑ (F^[κ] g) h ^ υ + H υ * ϑ (F (F^[κ] g)) h ^ υ) := by
    have hi := hineq hgκ hh
    rw [hsum0_eq] at hi
    exact hsingle.trans (hi.trans (mul_le_mul_of_nonneg_left hrhs_le hπ₀.le))
  dsimp only [U]
  rw [div_mul_eq_mul_div, le_div_iff₀ hQpos]
  linarith

/-- Every covariant mapping $F$ on a bipolar metric space $(E, P, \vartheta)$ satisfying a
homogeneous positive constant-coefficient almost polynomial contraction inequality with
$\pi \in (0, 1)$, $\sigma \ge 1$, $c_\upsilon > 0$, and $H_\upsilon > 0$ for
$1 \le \upsilon \le \sigma$ is automatically Picard-continuous. -/
theorem isPicardContinuous_of_const_almostPolyContraction
    {E P : Set X} {ϑ : X → X → ℝ} {π : ℝ} {σ : ℕ} {c H : ℕ → ℝ} {F : X → X}
    (hϑ : IsBipolarMetric E P ϑ) (hπ₀ : 0 < π) (hπ₁ : π < 1) (hσ : 1 ≤ σ)
    (hcov : IsCovariantMap E P F) (hc : ∀ υ ∈ Finset.Icc 1 σ, 0 < c υ)
    (hH : ∀ υ ∈ Finset.Icc 1 σ, 0 < H υ)
    (hineq : ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P →
      (∑ υ ∈ Finset.Icc 1 σ, c υ * ϑ (F e) (F f) ^ υ) ≤
        π * ∑ υ ∈ Finset.Icc 1 σ, c υ * (ϑ e f ^ υ + H υ * ϑ (F e) f ^ υ)) :
    IsPicardContinuous E P ϑ F := by
  have hapc := isCovariantAlmostPolyContraction_of_const hπ₀ hπ₁ hσ hcov hc hH hineq
  refine isPicardContinuous_of_isCovariantAlmostPolyContraction_zero_const (W := c) hϑ hapc
    (fun _ _ _ _ ↦ by simp) (fun υ hυ _ _ _ _ ↦ ?_)
    (hc 1 (Finset.mem_Icc.mpr ⟨le_rfl, hσ⟩)) (fun _ _ _ _ ↦ by simp)
  have hne : υ ≠ 0 := by have := (Finset.mem_Icc.mp hυ).1; omega
  simp [hne]

/-- Every covariant mapping $F$ on a complete bipolar metric space $(E, P, \vartheta)$ with
nonempty central overlap $E \cap P$ satisfying a homogeneous positive constant-coefficient almost
polynomial contraction inequality is a central weakly Picard operator, without assuming any prior
continuity of $F$. -/
theorem isCentralWeaklyPicard_of_const_almostPolyContraction
    {E P : Set X} {ϑ : X → X → ℝ} {π : ℝ} {σ : ℕ} {c H : ℕ → ℝ} {F : X → X}
    (hϑ : IsBipolarMetric E P ϑ) (hcomp : IsComplete E P ϑ) (hinter : (E ∩ P).Nonempty)
    (hπ₀ : 0 < π) (hπ₁ : π < 1) (hσ : 1 ≤ σ) (hcov : IsCovariantMap E P F)
    (hc : ∀ υ ∈ Finset.Icc 1 σ, 0 < c υ) (hH : ∀ υ ∈ Finset.Icc 1 σ, 0 < H υ)
    (hineq : ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P →
      (∑ υ ∈ Finset.Icc 1 σ, c υ * ϑ (F e) (F f) ^ υ) ≤
        π * ∑ υ ∈ Finset.Icc 1 σ, c υ * (ϑ e f ^ υ + H υ * ϑ (F e) f ^ υ)) :
    IsCentralWeaklyPicard E P ϑ F :=
  isCentralWeaklyPicard_of_isCovariantAlmostPolyContraction hϑ hcomp hinter
    (isCovariantAlmostPolyContraction_of_const hπ₀ hπ₁ hσ hcov hc hH hineq)
    (isPicardContinuous_of_const_almostPolyContraction hϑ hπ₀ hπ₁ hσ hcov hc hH hineq)
    (Finset.mem_Icc.mpr ⟨le_rfl, hσ⟩) (hc 1 (Finset.mem_Icc.mpr ⟨le_rfl, hσ⟩))
    (fun _ _ _ _ ↦ by simp)

/-- Specializing `isCentralWeaklyPicard_of_const_almostPolyContraction` on a nonempty
complete metric space $(X, \mathrm{dist})$ at $E = P = X$, $\sigma = 1$, $c_1 = 1$, and
$H_1 = \rho / \pi$ recovers Berinde's almost contraction fixed-point theorem. -/
theorem berinde_fixedPt_of_const_almostPolyContraction
    [MetricSpace X] [CompleteSpace X] [Nonempty X] {π ρ : ℝ} {F : X → X}
    (hπ₀ : 0 < π) (hπ₁ : π < 1) (hρ : 0 < ρ)
    (hF : ∀ e f : X, dist (F e) (F f) ≤ π * dist e f + ρ * dist f (F e)) :
    (∃ u : X, Function.IsFixedPt F u) ∧
      ∀ x₀ : X, ∃ u : X, Function.IsFixedPt F u ∧ Tendsto (fun κ ↦ F^[κ] x₀) atTop (nhds u) := by
  have hinter : ((Set.univ : Set X) ∩ Set.univ).Nonempty := by simp
  have hcwp : IsCentralWeaklyPicard (Set.univ : Set X) Set.univ dist F := by
    refine isCentralWeaklyPicard_of_const_almostPolyContraction
      (c := fun _ ↦ (1 : ℝ)) (H := fun _ ↦ ρ / π)
      isBipolarMetric_univ_dist (isComplete_univ_dist_iff.mpr inferInstance) hinter
      hπ₀ hπ₁ le_rfl ⟨mapsTo_univ _ _, mapsTo_univ _ _⟩
      (fun _ _ ↦ one_pos) (fun _ _ ↦ div_pos hρ hπ₀) ?_
    intro e _ f _
    simp only [Finset.Icc_self, Finset.sum_singleton, pow_one, one_mul]
    have hmul : π * (dist e f + ρ / π * dist (F e) f) = π * dist e f + ρ * dist f (F e) := by
      rw [dist_comm (F e) f, mul_add, ← mul_assoc, mul_div_cancel₀ ρ hπ₀.ne']
    rw [hmul]
    exact hF e f
  rcases hcwp with ⟨⟨u₀, _, hfix₀⟩, horbit⟩
  refine ⟨⟨u₀, hfix₀⟩, fun x₀ ↦ ?_⟩
  rcases horbit ⟨mem_univ x₀, mem_univ x₀⟩ with ⟨u, _, hfix, hbi⟩
  exact ⟨u, hfix, leftConvergesTo_dist_iff.mp hbi.leftConvergesTo⟩

end MainTheorems

/-- Instantiation of `isCentralWeaklyPicard_of_const_almostPolyContraction` on the
discontinuous two-fixed-point step map `almostContractionTwoFixedMap` over
$(\mathbb{R}, \mathbb{R}, \mathrm{dist})$, exhibiting a genuine central weakly Picard operator with
two distinct fixed points $0$ and $1$. -/
theorem isCentralWeaklyPicard_almostContractionTwoFixedMap :
    IsCentralWeaklyPicard (Set.univ : Set ℝ) Set.univ dist almostContractionTwoFixedMap ∧
      Function.IsFixedPt almostContractionTwoFixedMap 0 ∧
      Function.IsFixedPt almostContractionTwoFixedMap 1 ∧
      (0 : ℝ) ≠ 1 := by
  have hac := isAlmostContraction_almostContractionTwoFixedMap
  have hinter : ((Set.univ : Set ℝ) ∩ Set.univ).Nonempty := ⟨0, mem_univ 0, mem_univ 0⟩
  have hcwp :
      IsCentralWeaklyPicard (Set.univ : Set ℝ) Set.univ dist almostContractionTwoFixedMap := by
    refine isCentralWeaklyPicard_of_const_almostPolyContraction
      (π := 1 / 2) (σ := 1) (c := fun _ ↦ 1) (H := fun _ ↦ 4)
      isBipolarMetric_univ_dist (isComplete_univ_dist_iff.mpr inferInstance) hinter
      (by norm_num) (by norm_num) le_rfl ⟨mapsTo_univ _ _, mapsTo_univ _ _⟩
      (fun _ _ ↦ one_pos) (fun _ _ ↦ by norm_num) ?_
    intro e _ f _
    simp only [Finset.Icc_self, Finset.sum_singleton, pow_one, one_mul,
      dist_comm (almostContractionTwoFixedMap e) f]
    have hle := (isAlmostContraction_iff.mp hac).2.2.2 e f
    linarith
  exact ⟨hcwp, isFixedPt_almostContractionTwoFixedMap_zero,
    isFixedPt_almostContractionTwoFixedMap_one, zero_ne_one⟩

/-! ### Non-Expansiveness of Constant Central Maps and Three-Point Bipolar Metrics -/

/-- For any bipolar metric space $(E, P, \vartheta)$ and central point $e_1 \in E \cap P$, the
constant mapping $x \mapsto e_1$ is covariant on $(E, P)$ and bipolar non-expansive on $E \times P$:
$\vartheta(e_1, e_1) \le \vartheta(e, f)$ for all $e \in E$ and $f \in P$. -/
theorem const_central_nonexpansive_bipolar {X : Type*} {E P : Set X} {ϑ : X → X → ℝ}
    (hϑ : IsBipolarMetric E P ϑ) {e₁ : X} (he₁ : e₁ ∈ E ∩ P) :
    IsCovariantMap E P (fun _ ↦ e₁) ∧
      ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → ϑ e₁ e₁ ≤ ϑ e f :=
  ⟨⟨fun _ _ ↦ he₁.1, fun _ _ ↦ he₁.2⟩,
    fun _ he _ hf ↦ (hϑ.self_central he₁).trans_le (hϑ.nonneg he hf)⟩

/-- Discrete distance $\vartheta_1$ on `Fin 3` (`0` $= e_1$, `1` $= e_2$, `2` $= f_2$) assigning $0$
on the diagonal and $1$ off the diagonal. -/
def discreteBipolarDistFin3 (x y : Fin 3) : ℝ := if x = y then 0 else 1

/-- Definitional unfolding of `discreteBipolarDistFin3`. -/
lemma discreteBipolarDistFin3_def (x y : Fin 3) :
    discreteBipolarDistFin3 x y = if x = y then 0 else 1 := rfl

/-- Pointwise evaluation of `discreteBipolarDistFin3`. -/
@[simp, grind =]
lemma discreteBipolarDistFin3_apply (x y : Fin 3) :
    discreteBipolarDistFin3 x y = if x = y then 0 else 1 := rfl

/-- Weighted bipolar distance $\vartheta_2$ on `Fin 3` (`E = {0, 1}`, `P = {0, 2}`) assigning $0$
when $x = y$, $2$ on distinct cross-pole pairs in $E \times P$, and $1$ otherwise. -/
def weightedBipolarDistFin3 (x y : Fin 3) : ℝ :=
  if x = y then 0 else if (x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 2) then 2 else 1

/-- Definitional unfolding of `weightedBipolarDistFin3`. -/
lemma weightedBipolarDistFin3_def (x y : Fin 3) :
    weightedBipolarDistFin3 x y =
      if x = y then 0 else if (x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 2) then 2 else 1 := rfl

/-- Pointwise evaluation of `weightedBipolarDistFin3`. -/
@[simp, grind =]
lemma weightedBipolarDistFin3_apply (x y : Fin 3) :
    weightedBipolarDistFin3 x y =
      if x = y then 0 else if (x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 2) then 2 else 1 := rfl

/-- `discreteBipolarDistFin3` is a bipolar metric on $(\{0, 1\}, \{0, 2\})$ in
`Fin 3`. -/
theorem isBipolarMetric_discreteBipolarDistFin3 :
    IsBipolarMetric ({0, 1} : Set (Fin 3)) {0, 2} discreteBipolarDistFin3 := by
  refine ⟨⟨0, by simp⟩, ⟨0, by simp⟩, ?_, ?_, ?_, ?_⟩
  · intro e _ f _; simp only [discreteBipolarDistFin3_apply]; split_ifs <;> norm_num
  · intro e _ f _; simp only [discreteBipolarDistFin3_apply]; split_ifs with h <;> simp [h]
  · intro u _ v _; simp only [discreteBipolarDistFin3_apply, eq_comm]
  · intro e he r hr z hz f hf
    simp only [mem_insert_iff, mem_singleton_iff] at he hr hz hf
    rcases he with rfl | rfl <;> rcases hr with rfl | rfl <;>
      rcases hz with rfl | rfl <;> rcases hf with rfl | rfl <;>
      norm_num [discreteBipolarDistFin3_apply]

/-- `weightedBipolarDistFin3` is a bipolar metric on $(\{0, 1\}, \{0, 2\})$ in
`Fin 3`. -/
theorem isBipolarMetric_weightedBipolarDistFin3 :
    IsBipolarMetric ({0, 1} : Set (Fin 3)) {0, 2} weightedBipolarDistFin3 := by
  refine ⟨⟨0, by simp⟩, ⟨0, by simp⟩, ?_, ?_, ?_, ?_⟩
  · intro e _ f _; simp only [weightedBipolarDistFin3_apply]; split_ifs <;> norm_num
  · intro e _ f _; simp only [weightedBipolarDistFin3_apply]; split_ifs with h <;> simp [h]
  · intro u hu v hv
    have hu0 : u = 0 := by simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff] at hu; omega
    have hv0 : v = 0 := by simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff] at hv; omega
    subst hu0 hv0; rfl
  · intro e he r hr z hz f hf
    simp only [mem_insert_iff, mem_singleton_iff] at he hr hz hf
    rcases he with rfl | rfl <;> rcases hr with rfl | rfl <;>
      rcases hz with rfl | rfl <;> rcases hf with rfl | rfl <;>
      norm_num [weightedBipolarDistFin3_apply]

/-- Evaluating the cross-pole clause $(x, y) \in E \times P \mapsto 2$ before the diagonal clause
$x = y \mapsto 0$ on $E = \{0, 1\}$ and $P = \{0, 2\}$ assigns distance $2 \ne 0$ to $(0, 0)$ and
therefore fails `IsBipolarMetric`. -/
theorem errata_ex4_7_literal_case_order_not_bipolarMetric :
    let E : Set (Fin 3) := {0, 1}
    let P : Set (Fin 3) := {0, 2}
    let ϑLit : Fin 3 → Fin 3 → ℝ := fun x y ↦
      if (x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 2) then 2 else if x ≠ y then 1 else 0
    ¬ IsBipolarMetric E P ϑLit := by
  intro E P ϑLit hϑ
  have h0 : ϑLit 0 0 = 0 := hϑ.self_central ⟨by simp [E], by simp [P]⟩
  norm_num [ϑLit] at h0

/-- Concrete three-point non-expansiveness on $E = \{0, 1\}$ and $P = \{0, 2\}$ in `Fin 3`: both
`discreteBipolarDistFin3` and `weightedBipolarDistFin3` form complete bipolar metric spaces on
$(E, P)$ with $\vartheta_2(0, 2) = 2 \ne 1 = \vartheta_1(0, 2)$, and the constant map $F \equiv 0$
is covariant and bipolar non-expansive on $E \times P$ for both bipolar metrics. -/
theorem const_central_nonexpansive_fin3 :
    let E : Set (Fin 3) := {0, 1}
    let P : Set (Fin 3) := {0, 2}
    let F : Fin 3 → Fin 3 := fun _ ↦ 0
    IsBipolarMetric E P discreteBipolarDistFin3 ∧
      IsComplete E P discreteBipolarDistFin3 ∧
      IsBipolarMetric E P weightedBipolarDistFin3 ∧
      IsComplete E P weightedBipolarDistFin3 ∧
      weightedBipolarDistFin3 0 2 = 2 ∧
      discreteBipolarDistFin3 0 2 = 1 ∧
      IsCovariantMap E P F ∧
      (∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P →
        discreteBipolarDistFin3 (F e) (F f) ≤ discreteBipolarDistFin3 e f) ∧
      (∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P →
        weightedBipolarDistFin3 (F e) (F f) ≤ weightedBipolarDistFin3 e f) := by
  dsimp only
  have h0 : (0 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) ∩ {0, 2} := ⟨by simp, by simp⟩
  have h1 := const_central_nonexpansive_bipolar isBipolarMetric_discreteBipolarDistFin3 h0
  have h2 := const_central_nonexpansive_bipolar isBipolarMetric_weightedBipolarDistFin3 h0
  exact ⟨isBipolarMetric_discreteBipolarDistFin3,
    IsComplete.of_finite isBipolarMetric_discreteBipolarDistFin3,
    isBipolarMetric_weightedBipolarDistFin3,
    IsComplete.of_finite isBipolarMetric_weightedBipolarDistFin3,
    by norm_num [weightedBipolarDistFin3_apply],
    by norm_num [discreteBipolarDistFin3_apply],
    h1.1, h1.2, h2.2⟩

end Papers.arxiv_2508_05566
