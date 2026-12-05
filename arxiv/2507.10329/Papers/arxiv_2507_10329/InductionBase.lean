/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "Computing the
   probability of intersection", arXiv:2507.10329, https://arxiv.org/abs/2507.10329, DOI:
   https://doi.org/10.1017/s0963548326100492. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.ConeIntegral
public import PaperLib.Probability.Independence.ProductCoords
public import Papers.arxiv_2507_10329.Preliminaries

import Mathlib.Analysis.Complex.Angle
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Induction Invariant, Remarks, Base Case, and Trivial Step

This module formalizes Sections `(3.1)`–`(3.4)` of Alexander Barvinok, *Computing the probability of
intersection* (`markov.tex`, `arXiv:2507.10329`):

1. **Induction invariant (`(3.1)`)**: `CoordSupportBound`, `BarvinokFnHypothesis`, `StatementI`,
   `StatementII`, and the tail specialization `statementII_tail`, together with integrability,
   reindexing, single-coordinate replacement, and empty-support constancy lemmas.
2. **Angle-rotation remarks (`(3.2)`)**: `remark_angle_replace_one`,
   `remark_angle_replace_finset`, and `remark_angle_replace_tail`.
3. **Base case `n = 1` (`(3.3)`)**: `base_case_statementI` and `base_case_statementII`.
4. **Trivial induction step (`(3.4)`)**: `trivial_step_statementI` and `trivial_step_statementII`
   when the last coordinate support `S (Fin.last (n + 1))` is empty.

## Main declarations

All declarations live in `Papers.arxiv_2507_10329`:

- `CoordSupportBound`, `BarvinokFnHypothesis`, `StatementI`, `StatementII`, `statementII_tail`:
  the Section `(3.1)` coordinate-support invariant, measure/modulus hypotheses, and inductive
  statements I and II.
- `integrable_prod_of_bounded`, `angle_triangle_complex`: product integrability and triangle
  inequality for complex angles.
- `remark_angle_replace_one`, `remark_angle_replace_finset`, `remark_angle_replace_tail`:
  Section `(3.2)` angle-drift bounds under function replacement.
- `base_case_statementI`, `base_case_statementII`: Section `(3.3)` base case `n = 1`.
- `trivial_step_statementI`, `trivial_step_statementII`: Section `(3.4)` trivial induction step.

## Source correspondence

- `markov.tex`:
  - Section `(3.1)` (`(3.1.1)`–`(3.1.2)`): `CoordSupportBound`, `BarvinokFnHypothesis`,
    `StatementI`, `StatementII`, `statementII_tail`.
  - Section `(3.2)` (`(3.2.1)`–`(3.2.2)`): `remark_angle_replace_one`,
    `remark_angle_replace_finset`, `remark_angle_replace_tail`.
  - Section `(3.3)` (`(3.3.1)`–`(3.3.5)`): `base_case_statementI`, `base_case_statementII`.
  - Section `(3.4)`: `trivial_step_statementI`, `trivial_step_statementII`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_10329

open Finset Function MeasureTheory Set
open scoped BigOperators

section Invariant

/-- Explicit coordinate-support and conflict-degree invariant for a finite family of functions
`f : Fin n → (Π j, Ω j) → ℂ` on a finite product space. -/
def CoordSupportBound {ι : Type*} {Ω : ι → Type*} {n : ℕ}
    (S : Fin n → Finset ι) (r Δi : Fin n → ℕ) (Δ : ℕ)
    (f : Fin n → (Π j, Ω j) → ℂ) : Prop :=
  5 ≤ Δ ∧
  (∀ i, DependsOn (f i) (S i : Set ι)) ∧
  (∀ i, (S i).card ≤ r i) ∧
  (∀ i, (@Finset.filter (Fin n) (fun j ↦ j ≠ i ∧ ¬ Disjoint (S i) (S j))
    (Classical.decPred _) Finset.univ).card ≤ Δi i) ∧
  (∀ i, Δi i ≤ Δ)

/-- Definitional unfolding of `CoordSupportBound`. -/
lemma coordSupportBound_def {ι : Type*} {Ω : ι → Type*} {n : ℕ}
    (S : Fin n → Finset ι) (r Δi : Fin n → ℕ) (Δ : ℕ) (f : Fin n → (Π j, Ω j) → ℂ) :
    CoordSupportBound S r Δi Δ f =
      (5 ≤ Δ ∧
      (∀ i, DependsOn (f i) (S i : Set ι)) ∧
      (∀ i, (S i).card ≤ r i) ∧
      (∀ i, (@Finset.filter (Fin n) (fun j ↦ j ≠ i ∧ ¬ Disjoint (S i) (S j))
        (Classical.decPred _) Finset.univ).card ≤ Δi i) ∧
      (∀ i, Δi i ≤ Δ)) := by rfl

/-- Characterization of `CoordSupportBound`. -/
@[simp, grind =]
theorem coordSupportBound_iff {ι : Type*} {Ω : ι → Type*} {n : ℕ}
    {S : Fin n → Finset ι} {r Δi : Fin n → ℕ} {Δ : ℕ}
    {f : Fin n → (Π j, Ω j) → ℂ} :
    CoordSupportBound S r Δi Δ f ↔
      5 ≤ Δ ∧
      (∀ i, DependsOn (f i) (S i : Set ι)) ∧
      (∀ i, (S i).card ≤ r i) ∧
      (∀ i, (@Finset.filter (Fin n) (fun j ↦ j ≠ i ∧ ¬ Disjoint (S i) (S j))
        (Classical.decPred _) Finset.univ).card ≤ Δi i) ∧
      (∀ i, Δi i ≤ Δ) := by rfl

/-- Conflict-degree bound in `CoordSupportBound` using any `DecidablePred` instance. -/
theorem CoordSupportBound.conflict_card_le {ι : Type*} {Ω : ι → Type*} {n : ℕ}
    {S : Fin n → Finset ι} {r Δi : Fin n → ℕ} {Δ : ℕ} {f : Fin n → (Π j, Ω j) → ℂ}
    (h : CoordSupportBound S r Δi Δ f) (i : Fin n)
    [DecidablePred (fun j : Fin n ↦ j ≠ i ∧ ¬ Disjoint (S i) (S j))] :
    (Finset.univ.filter (fun j : Fin n ↦ j ≠ i ∧ ¬ Disjoint (S i) (S j))).card ≤ Δi i := by
  convert (coordSupportBound_iff.mp h).2.2.2.1 i

/-- Full Section `(2.3)` / `(3.1)` hypothesis on a finite family of complex random variables
`f : Fin n → (Π j, Ω j) → ℂ` with explicit coordinate supports `S`. -/
def BarvinokFnHypothesis {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ j, MeasurableSpace (Ω j)]
    (μ : ∀ j, Measure (Ω j)) {n : ℕ} (S : Fin n → Finset ι) (r Δi : Fin n → ℕ) (Δ : ℕ)
    (f : Fin n → (Π j, Ω j) → ℂ) : Prop :=
  CoordSupportBound S r Δi Δ f ∧
  (∀ i, Measurable (f i)) ∧
  (∀ i x, ‖f i x‖ ≤ 1 + 1 / (6 * (Δ : ℝ))) ∧
  (∀ i, (Measure.pi μ).real {x | f i x ≠ 1} <
    (3 * (Δ : ℝ)) ^ (-3 * ((min (r i) (Δi i + 1) : ℕ) : ℤ)))

/-- Definitional unfolding of `BarvinokFnHypothesis`. -/
lemma barvinokFnHypothesis_def {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ j, MeasurableSpace (Ω j)] (μ : ∀ j, Measure (Ω j)) {n : ℕ} (S : Fin n → Finset ι)
    (r Δi : Fin n → ℕ) (Δ : ℕ) (f : Fin n → (Π j, Ω j) → ℂ) :
    BarvinokFnHypothesis μ S r Δi Δ f =
      (CoordSupportBound S r Δi Δ f ∧
      (∀ i, Measurable (f i)) ∧
      (∀ i x, ‖f i x‖ ≤ 1 + 1 / (6 * (Δ : ℝ))) ∧
      (∀ i, (Measure.pi μ).real {x | f i x ≠ 1} <
        (3 * (Δ : ℝ)) ^ (-3 * ((min (r i) (Δi i + 1) : ℕ) : ℤ)))) := by rfl

/-- Characterization of `BarvinokFnHypothesis`. -/
@[simp, grind =]
theorem barvinokFnHypothesis_iff {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ j, MeasurableSpace (Ω j)] {μ : ∀ j, Measure (Ω j)} {n : ℕ} {S : Fin n → Finset ι}
    {r Δi : Fin n → ℕ} {Δ : ℕ} {f : Fin n → (Π j, Ω j) → ℂ} :
    BarvinokFnHypothesis μ S r Δi Δ f ↔
      CoordSupportBound S r Δi Δ f ∧
      (∀ i, Measurable (f i)) ∧
      (∀ i x, ‖f i x‖ ≤ 1 + 1 / (6 * (Δ : ℝ))) ∧
      (∀ i, (Measure.pi μ).real {x | f i x ≠ 1} <
        (3 * (Δ : ℝ)) ^ (-3 * ((min (r i) (Δi i + 1) : ℕ) : ℤ))) := by rfl

/-- Inductive Statement I `(3.1.1)` for `n + 1` functions: both the full product integral and the
prefix product integral over `Fin n` are nonzero and subtend an angle at most `1 / Δ^2`. -/
def StatementI {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ j, MeasurableSpace (Ω j)]
    (μ : ∀ j, Measure (Ω j)) {n : ℕ} (Δ : ℕ) (f : Fin (n + 1) → (Π j, Ω j) → ℂ) : Prop :=
  (∫ x, ∏ i : Fin (n + 1), f i x ∂Measure.pi μ) ≠ 0 ∧
  (∫ x, ∏ i : Fin n, f i.castSucc x ∂Measure.pi μ) ≠ 0 ∧
  InnerProductGeometry.angle
    (∫ x, ∏ i : Fin (n + 1), f i x ∂Measure.pi μ)
    (∫ x, ∏ i : Fin n, f i.castSucc x ∂Measure.pi μ) ≤ 1 / (Δ : ℝ) ^ 2

/-- Definitional unfolding of `StatementI`. -/
lemma statementI_def {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ j, MeasurableSpace (Ω j)]
    (μ : ∀ j, Measure (Ω j)) {n : ℕ} (Δ : ℕ) (f : Fin (n + 1) → (Π j, Ω j) → ℂ) :
    StatementI μ Δ f =
      ((∫ x, ∏ i : Fin (n + 1), f i x ∂Measure.pi μ) ≠ 0 ∧
      (∫ x, ∏ i : Fin n, f i.castSucc x ∂Measure.pi μ) ≠ 0 ∧
      InnerProductGeometry.angle
        (∫ x, ∏ i : Fin (n + 1), f i x ∂Measure.pi μ)
        (∫ x, ∏ i : Fin n, f i.castSucc x ∂Measure.pi μ) ≤ 1 / (Δ : ℝ) ^ 2) := by rfl

/-- Characterization of `StatementI`. -/
@[simp, grind =]
theorem statementI_iff {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ j, MeasurableSpace (Ω j)]
    {μ : ∀ j, Measure (Ω j)} {n : ℕ} {Δ : ℕ} {f : Fin (n + 1) → (Π j, Ω j) → ℂ} :
    StatementI μ Δ f ↔
      (∫ x, ∏ i : Fin (n + 1), f i x ∂Measure.pi μ) ≠ 0 ∧
      (∫ x, ∏ i : Fin n, f i.castSucc x ∂Measure.pi μ) ≠ 0 ∧
      InnerProductGeometry.angle
        (∫ x, ∏ i : Fin (n + 1), f i x ∂Measure.pi μ)
        (∫ x, ∏ i : Fin n, f i.castSucc x ∂Measure.pi μ) ≤ 1 / (Δ : ℝ) ^ 2 := by rfl

/-- Inductive Statement II `(3.1.2)` for `n` functions (over arbitrary `T : Finset (Fin n)` so
index permutations require no reordering boilerplate): replacing `f i` for `i ∈ T` by measurable
functions `fHat i` depending on `S i` and bounded in norm by `1 + 1 / (6 * Δ)` scales the integral
modulus by at most `(1 + 1 / Δ) ^ T.card`. -/
def StatementII {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ j, MeasurableSpace (Ω j)]
    (μ : ∀ j, Measure (Ω j)) {n : ℕ} (S : Fin n → Finset ι) (Δ : ℕ)
    (f : Fin n → (Π j, Ω j) → ℂ) : Prop :=
  ∀ (T : Finset (Fin n)) (fHat : Fin n → (Π j, Ω j) → ℂ),
    (∀ i ∈ T, Measurable (fHat i)) →
    (∀ i ∈ T, DependsOn (fHat i) (S i : Set ι)) →
    (∀ i ∈ T, ∀ x, ‖fHat i x‖ ≤ 1 + 1 / (6 * (Δ : ℝ))) →
    ‖∫ x, ∏ i : Fin n, (if i ∈ T then fHat i x else f i x) ∂Measure.pi μ‖ ≤
      (1 + 1 / (Δ : ℝ)) ^ T.card * ‖∫ x, ∏ i : Fin n, f i x ∂Measure.pi μ‖

/-- Definitional unfolding of `StatementII`. -/
lemma statementII_def {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ j, MeasurableSpace (Ω j)]
    (μ : ∀ j, Measure (Ω j)) {n : ℕ} (S : Fin n → Finset ι) (Δ : ℕ)
    (f : Fin n → (Π j, Ω j) → ℂ) :
    StatementII μ S Δ f =
      (∀ (T : Finset (Fin n)) (fHat : Fin n → (Π j, Ω j) → ℂ),
        (∀ i ∈ T, Measurable (fHat i)) →
        (∀ i ∈ T, DependsOn (fHat i) (S i : Set ι)) →
        (∀ i ∈ T, ∀ x, ‖fHat i x‖ ≤ 1 + 1 / (6 * (Δ : ℝ))) →
        ‖∫ x, ∏ i : Fin n, (if i ∈ T then fHat i x else f i x) ∂Measure.pi μ‖ ≤
          (1 + 1 / (Δ : ℝ)) ^ T.card *
            ‖∫ x, ∏ i : Fin n, f i x ∂Measure.pi μ‖) := by rfl

/-- Characterization of `StatementII`. -/
@[simp, grind =]
theorem statementII_iff {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ j, MeasurableSpace (Ω j)]
    {μ : ∀ j, Measure (Ω j)} {n : ℕ} {S : Fin n → Finset ι} {Δ : ℕ}
    {f : Fin n → (Π j, Ω j) → ℂ} :
    StatementII μ S Δ f ↔
      ∀ (T : Finset (Fin n)) (fHat : Fin n → (Π j, Ω j) → ℂ),
        (∀ i ∈ T, Measurable (fHat i)) →
        (∀ i ∈ T, DependsOn (fHat i) (S i : Set ι)) →
        (∀ i ∈ T, ∀ x, ‖fHat i x‖ ≤ 1 + 1 / (6 * (Δ : ℝ))) →
        ‖∫ x, ∏ i : Fin n, (if i ∈ T then fHat i x else f i x) ∂Measure.pi μ‖ ≤
          (1 + 1 / (Δ : ℝ)) ^ T.card *
            ‖∫ x, ∏ i : Fin n, f i x ∂Measure.pi μ‖ := by rfl

/-- Specialization of `StatementII` to replacing the last `k ≤ n` functions (`(3.1.2)`). -/
theorem statementII_tail {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ j, MeasurableSpace (Ω j)]
    {μ : ∀ j, Measure (Ω j)} {n : ℕ} {S : Fin n → Finset ι} {Δ : ℕ}
    {f : Fin n → (Π j, Ω j) → ℂ} (hII : StatementII μ S Δ f) {k : ℕ} (hk : k ≤ n)
    (fHat : Fin n → (Π j, Ω j) → ℂ)
    (hm : ∀ i : Fin n, n - k ≤ i.1 → Measurable (fHat i))
    (hd : ∀ i : Fin n, n - k ≤ i.1 → DependsOn (fHat i) (S i : Set ι))
    (hb : ∀ i : Fin n, n - k ≤ i.1 → ∀ x, ‖fHat i x‖ ≤ 1 + 1 / (6 * (Δ : ℝ))) :
    ‖∫ x, (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < n - k), f i x) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ n - k ≤ i.1), fHat i x) ∂Measure.pi μ‖ ≤
      (1 + 1 / (Δ : ℝ)) ^ k * ‖∫ x, ∏ i : Fin n, f i x ∂Measure.pi μ‖ := by
  classical
  let T : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ n - k ≤ i.1)
  have hT_card : T.card = k := by
    let e : Fin k ≃ ↥T :=
      { toFun := fun j ↦ ⟨⟨(n - k) + j.1, by have := j.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
        invFun := fun ⟨i, hi⟩ ↦ ⟨i.1 - (n - k), by
          have hi1 := (Finset.mem_filter.mp hi).2
          have hi2 := i.isLt
          omega⟩
        left_inv := fun j ↦ Fin.ext (by dsimp; omega)
        right_inv := fun ⟨i, hi⟩ ↦ Subtype.ext (Fin.ext (by
          have hi1 := (Finset.mem_filter.mp hi).2
          dsimp
          omega)) }
    rw [← Fintype.card_coe T, ← Fintype.card_congr e, Fintype.card_fin]
  have hprod : ∀ x : Π j, Ω j,
      (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < n - k), f i x) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ n - k ≤ i.1), fHat i x) =
      ∏ i : Fin n, (if i ∈ T then fHat i x else f i x) := by
    intro x
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n ↦ i.1 < n - k)) T :=
      Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        omega
    have hunion : Finset.univ.filter (fun i : Fin n ↦ i.1 < n - k) ∪ T = Finset.univ := by
      ext i
      rw [Finset.mem_union]
      dsimp only [T]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_ge i.1 (n - k)
    have hleft :
        ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < n - k), f i x =
          ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < n - k),
            (if i ∈ T then fHat i x else f i x) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hiT : i ∉ T := Finset.disjoint_left.mp hdisj hi
      simp [hiT]
    have hright :
        ∏ i ∈ T, fHat i x = ∏ i ∈ T, (if i ∈ T then fHat i x else f i x) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp [hi]
    rw [show Finset.univ.filter (fun i : Fin n ↦ n - k ≤ i.1) = T from rfl, hleft, hright,
      ← Finset.prod_union hdisj, hunion]
  simp_rw [hprod]
  rw [← hT_card]
  exact hII T fHat (fun i hi ↦ hm i (Finset.mem_filter.mp hi).2)
    (fun i hi ↦ hd i (Finset.mem_filter.mp hi).2)
    (fun i hi ↦ hb i (Finset.mem_filter.mp hi).2)

/-- Product of measurable uniformly bounded complex random variables on a finite measure space
is Bochner integrable. -/
theorem integrable_prod_of_bounded {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsFiniteMeasure P] {n : ℕ} {g : Fin n → α → ℂ} (hm : ∀ i, Measurable (g i))
    {C : ℝ} (hb : ∀ i x, ‖g i x‖ ≤ C) :
    Integrable (fun x ↦ ∏ i : Fin n, g i x) P := by
  have hmeas : Measurable (fun x ↦ ∏ i : Fin n, g i x) :=
    Finset.measurable_prod Finset.univ fun i _ ↦ hm i
  refine Integrable.of_bound hmeas.aestronglyMeasurable (C ^ n) (ae_of_all _ fun x ↦ ?_)
  calc
    ‖∏ i : Fin n, g i x‖ ≤ ∏ i : Fin n, ‖g i x‖ := norm_prod_le _ _
    _ ≤ ∏ _i : Fin n, C :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hb i x)
    _ = C ^ n := by simp

/-- Triangle inequality for unoriented angles between nonzero complex numbers. -/
theorem angle_triangle_complex {u v w : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    InnerProductGeometry.angle u w ≤
      InnerProductGeometry.angle u v + InnerProductGeometry.angle v w := by
  rcases le_or_gt Real.pi (InnerProductGeometry.angle u v + InnerProductGeometry.angle v w) with
    hpi | hlt
  · exact (InnerProductGeometry.angle_le_pi u w).trans hpi
  · have hpos : 0 < ‖u / v‖ := norm_pos_iff.mpr (div_ne_zero hu hv)
    have hwpos : 0 < ‖w / v‖ := norm_pos_iff.mpr (div_ne_zero hw hv)
    set φ₁ : ℝ := (u / v).arg
    set φ₂ : ℝ := (w / v).arg
    have hφ₁ : |φ₁| = InnerProductGeometry.angle u v :=
      (Complex.angle_eq_abs_arg hu hv).symm
    have hφ₂ : |φ₂| = InnerProductGeometry.angle v w := by
      rw [InnerProductGeometry.angle_comm v w]
      exact (Complex.angle_eq_abs_arg hw hv).symm
    have hdiff_abs : |φ₁ - φ₂| ≤ InnerProductGeometry.angle u v + InnerProductGeometry.angle v w :=
      (abs_sub _ _).trans (by rw [hφ₁, hφ₂])
    have hdiff_lt_pi : |φ₁ - φ₂| < Real.pi := hdiff_abs.trans_lt hlt
    have hmem : φ₁ - φ₂ ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
      have hab := abs_lt.mp hdiff_lt_pi
      constructor <;> linarith
    have hratio₁ : u / v = ‖u / v‖ • Complex.exp ((φ₁ : ℂ) * Complex.I) := by
      rw [Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]
    have hratio₂ : w / v = ‖w / v‖ • Complex.exp ((φ₂ : ℂ) * Complex.I) := by
      rw [Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]
    have hEq : InnerProductGeometry.angle u w = |φ₁ - φ₂| := by
      calc
        InnerProductGeometry.angle u w
            = InnerProductGeometry.angle ((u / v) * v) ((w / v) * v) := by
              rw [div_mul_cancel₀ _ hv, div_mul_cancel₀ _ hv]
        _ = InnerProductGeometry.angle (u / v) (w / v) := Complex.angle_mul_right hv _ _
        _ = InnerProductGeometry.angle (‖u / v‖ • Complex.exp ((φ₁ : ℂ) * Complex.I))
              (‖w / v‖ • Complex.exp ((φ₂ : ℂ) * Complex.I)) := by
              rw [← hratio₁, ← hratio₂]
        _ = InnerProductGeometry.angle (Complex.exp ((φ₁ : ℂ) * Complex.I))
              (Complex.exp ((φ₂ : ℂ) * Complex.I)) := by
              rw [InnerProductGeometry.angle_smul_left_of_pos _ _ hpos,
                InnerProductGeometry.angle_smul_right_of_pos _ _ hwpos]
        _ = |toIocMod Real.two_pi_pos (-Real.pi) (φ₁ - φ₂)| := Complex.angle_exp_exp φ₁ φ₂
        _ = |φ₁ - φ₂| := by rw [(toIocMod_eq_self Real.two_pi_pos).mpr hmem]
    rw [hEq]
    exact hdiff_abs

/-- Reindexing `CoordSupportBound` along a permutation `e : Fin n ≃ Fin n`. -/
theorem CoordSupportBound.reindex {ι : Type*} {Ω : ι → Type*} {n : ℕ}
    {S : Fin n → Finset ι} {r Δi : Fin n → ℕ} {Δ : ℕ} {f : Fin n → (Π j, Ω j) → ℂ}
    (h : CoordSupportBound S r Δi Δ f) (e : Fin n ≃ Fin n) :
    CoordSupportBound (S ∘ e) (r ∘ e) (Δi ∘ e) Δ (f ∘ e) := by
  rw [coordSupportBound_iff] at h ⊢
  refine ⟨h.1, fun i ↦ h.2.1 (e i), fun i ↦ h.2.2.1 (e i), fun i ↦ ?_, fun i ↦ h.2.2.2.2 (e i)⟩
  have hsub :
      (@Finset.filter (Fin n) (fun j ↦ j ≠ i ∧ ¬ Disjoint (S (e i)) (S (e j)))
        (Classical.decPred _) Finset.univ).image e ⊆
        @Finset.filter (Fin n) (fun j' ↦ j' ≠ e i ∧ ¬ Disjoint (S (e i)) (S j'))
          (Classical.decPred _) Finset.univ := by
    intro j' hj'
    rcases Finset.mem_image.mp hj' with ⟨j, hj, rfl⟩
    rcases (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ j).mp hj with ⟨_, hjne, hnd⟩
    exact (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ (e j)).mpr
      ⟨Finset.mem_univ _, fun heq ↦ hjne (e.injective heq), hnd⟩
  calc
    (@Finset.filter (Fin n) (fun j ↦ j ≠ i ∧ ¬ Disjoint (S (e i)) (S (e j)))
        (Classical.decPred _) Finset.univ).card
        = ((@Finset.filter (Fin n) (fun j ↦ j ≠ i ∧ ¬ Disjoint (S (e i)) (S (e j)))
            (Classical.decPred _) Finset.univ).image e).card :=
          (Finset.card_image_of_injective _ e.injective).symm
    _ ≤ (@Finset.filter (Fin n) (fun j' ↦ j' ≠ e i ∧ ¬ Disjoint (S (e i)) (S j'))
          (Classical.decPred _) Finset.univ).card :=
          Finset.card_le_card hsub
    _ ≤ Δi (e i) := h.2.2.2.1 (e i)

/-- Reindexing `BarvinokFnHypothesis` along a permutation `e : Fin n ≃ Fin n`. -/
theorem BarvinokFnHypothesis.reindex {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ j, MeasurableSpace (Ω j)] {μ : ∀ j, Measure (Ω j)} {n : ℕ} {S : Fin n → Finset ι}
    {r Δi : Fin n → ℕ} {Δ : ℕ} {f : Fin n → (Π j, Ω j) → ℂ}
    (h : BarvinokFnHypothesis μ S r Δi Δ f) (e : Fin n ≃ Fin n) :
    BarvinokFnHypothesis μ (S ∘ e) (r ∘ e) (Δi ∘ e) Δ (f ∘ e) := by
  rw [barvinokFnHypothesis_iff] at h ⊢
  exact ⟨h.1.reindex e, fun i ↦ h.2.1 (e i), fun i x ↦ h.2.2.1 (e i) x, fun i ↦ h.2.2.2 (e i)⟩

/-- Updating one coordinate `i₀` in `BarvinokFnHypothesis` with a function `g` sharing the same
coordinate support, measurability, norm bound, and probability bound preserves
`BarvinokFnHypothesis`. -/
theorem BarvinokFnHypothesis.update {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ j, MeasurableSpace (Ω j)] {μ : ∀ j, Measure (Ω j)} {n : ℕ} {S : Fin n → Finset ι}
    {r Δi : Fin n → ℕ} {Δ : ℕ} {f : Fin n → (Π j, Ω j) → ℂ}
    (h : BarvinokFnHypothesis μ S r Δi Δ f) (i₀ : Fin n) {g : (Π j, Ω j) → ℂ}
    (hm : Measurable g) (hd : DependsOn g (S i₀ : Set ι))
    (hb : ∀ x, ‖g x‖ ≤ 1 + 1 / (6 * (Δ : ℝ)))
    (hp : (Measure.pi μ).real {x | g x ≠ 1} <
      (3 * (Δ : ℝ)) ^ (-3 * ((min (r i₀) (Δi i₀ + 1) : ℕ) : ℤ))) :
    BarvinokFnHypothesis μ S r Δi Δ (Function.update f i₀ g) := by
  rw [barvinokFnHypothesis_iff, coordSupportBound_iff] at h ⊢
  refine ⟨⟨h.1.1, fun i ↦ ?_, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2⟩,
    fun i ↦ ?_, fun i x ↦ ?_, fun i ↦ ?_⟩
  · by_cases hi : i = i₀
    · subst hi
      rw [Function.update_self]
      exact hd
    · rw [Function.update_of_ne hi]
      exact h.1.2.1 i
  · by_cases hi : i = i₀
    · subst hi
      rw [Function.update_self]
      exact hm
    · rw [Function.update_of_ne hi]
      exact h.2.1 i
  · by_cases hi : i = i₀
    · subst hi
      rw [Function.update_self]
      exact hb x
    · rw [Function.update_of_ne hi]
      exact h.2.2.1 i x
  · by_cases hi : i = i₀
    · subst hi
      rw [Function.update_self]
      exact hp
    · rw [Function.update_of_ne hi]
      exact h.2.2.2 i

/-- Under `BarvinokFnHypothesis`, any `f i` with empty coordinate support `S i = ∅` is identically
equal to `1`. -/
theorem BarvinokFnHypothesis.eq_one_of_empty_support {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ j, MeasurableSpace (Ω j)] {μ : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (μ j)]
    {n : ℕ} {S : Fin n → Finset ι} {r Δi : Fin n → ℕ} {Δ : ℕ}
    {f : Fin n → (Π j, Ω j) → ℂ} (h : BarvinokFnHypothesis μ S r Δi Δ f) {i : Fin n}
    (hi : S i = ∅) (x : Π j, Ω j) :
    f i x = 1 := by
  rw [barvinokFnHypothesis_iff, coordSupportBound_iff] at h
  have hdep : DependsOn (f i) (∅ : Set ι) := by
    have := h.1.2.1 i
    rwa [hi, Finset.coe_empty] at this
  by_contra hne
  have hall : ∀ y : Π j, Ω j, f i y ≠ 1 := fun y ↦ by
    rw [← hdep.empty x y]
    exact hne
  have hset : {y : Π j, Ω j | f i y ≠ 1} = Set.univ := Set.eq_univ_iff_forall.mpr hall
  have hprob := h.2.2.2 i
  rw [hset, probReal_univ] at hprob
  have hbase : (1 : ℝ) ≤ 3 * (Δ : ℝ) := by
    have hΔ5 : (5 : ℝ) ≤ Δ := by exact_mod_cast h.1.1
    linarith
  have hexp : (-3 * ((min (r i) (Δi i + 1) : ℕ) : ℤ)) ≤ 0 := by omega
  have hle : (3 * (Δ : ℝ)) ^ (-3 * ((min (r i) (Δi i + 1) : ℕ) : ℤ)) ≤ 1 := by
    simpa using zpow_le_zpow_right₀ hbase hexp
  linarith

end Invariant

section Remarks

/-- **Remark (3.2) single-function replacement**: if `StatementI` holds for every family satisfying
`BarvinokFnHypothesis` at index count `n + 1`, then replacing one factor `f i₀` by `g` (satisfying
the same support, measurability, norm, and probability bounds) preserves nonvanishing and rotates
the integral by at most `2 / Δ ^ 2`. -/
theorem remark_angle_replace_one {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ j, MeasurableSpace (Ω j)] {μ : ∀ j, Measure (Ω j)} {n : ℕ} {S : Fin (n + 1) → Finset ι}
    {r Δi : Fin (n + 1) → ℕ} {Δ : ℕ} {f : Fin (n + 1) → (Π j, Ω j) → ℂ}
    (hI : ∀ (S' : Fin (n + 1) → Finset ι) (r' Δi' : Fin (n + 1) → ℕ)
      (f' : Fin (n + 1) → (Π j, Ω j) → ℂ),
      BarvinokFnHypothesis μ S' r' Δi' Δ f' → StatementI μ Δ f')
    (hf : BarvinokFnHypothesis μ S r Δi Δ f) (i₀ : Fin (n + 1)) {g : (Π j, Ω j) → ℂ}
    (hm : Measurable g) (hd : DependsOn g (S i₀ : Set ι))
    (hb : ∀ x, ‖g x‖ ≤ 1 + 1 / (6 * (Δ : ℝ)))
    (hp : (Measure.pi μ).real {x | g x ≠ 1} <
      (3 * (Δ : ℝ)) ^ (-3 * ((min (r i₀) (Δi i₀ + 1) : ℕ) : ℤ))) :
    (∫ x, ∏ i : Fin (n + 1), f i x ∂Measure.pi μ) ≠ 0 ∧
    (∫ x, ∏ i : Fin (n + 1), Function.update f i₀ g i x ∂Measure.pi μ) ≠ 0 ∧
    InnerProductGeometry.angle
      (∫ x, ∏ i : Fin (n + 1), f i x ∂Measure.pi μ)
      (∫ x, ∏ i : Fin (n + 1), Function.update f i₀ g i x ∂Measure.pi μ) ≤ 2 / (Δ : ℝ) ^ 2 := by
  let e : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap i₀ (Fin.last n)
  have hf_e : BarvinokFnHypothesis μ (S ∘ e) (r ∘ e) (Δi ∘ e) Δ (f ∘ e) := hf.reindex e
  have hfg : BarvinokFnHypothesis μ S r Δi Δ (Function.update f i₀ g) :=
    hf.update i₀ hm hd hb hp
  have hfg_e :
      BarvinokFnHypothesis μ (S ∘ e) (r ∘ e) (Δi ∘ e) Δ ((Function.update f i₀ g) ∘ e) :=
    hfg.reindex e
  have hI1 := hI (S ∘ e) (r ∘ e) (Δi ∘ e) (f ∘ e) hf_e
  have hI2 := hI (S ∘ e) (r ∘ e) (Δi ∘ e) ((Function.update f i₀ g) ∘ e) hfg_e
  rw [statementI_iff] at hI1 hI2
  have hprod_f : ∀ x, (∏ i : Fin (n + 1), (f ∘ e) i x) = ∏ i : Fin (n + 1), f i x :=
    fun x ↦ Equiv.prod_comp e (fun i ↦ f i x)
  have hprod_g : ∀ x,
      (∏ i : Fin (n + 1), ((Function.update f i₀ g) ∘ e) i x) =
        ∏ i : Fin (n + 1), Function.update f i₀ g i x :=
    fun x ↦ Equiv.prod_comp e (fun i ↦ Function.update f i₀ g i x)
  have hprod_init : ∀ x,
      (∏ i : Fin n, ((Function.update f i₀ g) ∘ e) i.castSucc x) =
        ∏ i : Fin n, (f ∘ e) i.castSucc x := by
    intro x
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hne : e i.castSucc ≠ i₀ := by
      have hlt : i.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last i).ne
      intro heq
      apply hlt
      exact e.injective (by simpa [e] using heq)
    simp [Function.comp_apply, Function.update_of_ne hne]
  have hint_f :
      (∫ x, ∏ i : Fin (n + 1), (f ∘ e) i x ∂Measure.pi μ) =
        ∫ x, ∏ i : Fin (n + 1), f i x ∂Measure.pi μ :=
    integral_congr_ae (ae_of_all _ hprod_f)
  have hint_g :
      (∫ x, ∏ i : Fin (n + 1), ((Function.update f i₀ g) ∘ e) i x ∂Measure.pi μ) =
        ∫ x, ∏ i : Fin (n + 1), Function.update f i₀ g i x ∂Measure.pi μ :=
    integral_congr_ae (ae_of_all _ hprod_g)
  have hint_init :
      (∫ x, ∏ i : Fin n, ((Function.update f i₀ g) ∘ e) i.castSucc x ∂Measure.pi μ) =
        ∫ x, ∏ i : Fin n, (f ∘ e) i.castSucc x ∂Measure.pi μ :=
    integral_congr_ae (ae_of_all _ hprod_init)
  rw [hint_f] at hI1
  rw [hint_g, hint_init] at hI2
  refine ⟨hI1.1, hI2.1, ?_⟩
  have htri := angle_triangle_complex hI1.1 hI1.2.1 hI2.1
  have hcomm : InnerProductGeometry.angle
      (∫ x, ∏ i : Fin n, (f ∘ e) i.castSucc x ∂Measure.pi μ)
      (∫ x, ∏ i : Fin (n + 1), Function.update f i₀ g i x ∂Measure.pi μ) ≤ 1 / (Δ : ℝ) ^ 2 := by
    rw [InnerProductGeometry.angle_comm]
    exact hI2.2.2
  calc
    InnerProductGeometry.angle
        (∫ x, ∏ i : Fin (n + 1), f i x ∂Measure.pi μ)
        (∫ x, ∏ i : Fin (n + 1), Function.update f i₀ g i x ∂Measure.pi μ)
        ≤ InnerProductGeometry.angle
            (∫ x, ∏ i : Fin (n + 1), f i x ∂Measure.pi μ)
            (∫ x, ∏ i : Fin n, (f ∘ e) i.castSucc x ∂Measure.pi μ) +
          InnerProductGeometry.angle
            (∫ x, ∏ i : Fin n, (f ∘ e) i.castSucc x ∂Measure.pi μ)
            (∫ x, ∏ i : Fin (n + 1), Function.update f i₀ g i x ∂Measure.pi μ) := htri
    _ ≤ 1 / (Δ : ℝ) ^ 2 + 1 / (Δ : ℝ) ^ 2 := add_le_add hI1.2.2 hcomm
    _ = 2 / (Δ : ℝ) ^ 2 := by ring

/-- **Remark (3.2) finset replacement**: replacing a subset `T : Finset (Fin (n + 1))` of factors
by functions `fHat` satisfying the `BarvinokFnHypothesis` bounds preserves nonvanishing and rotates
the integral by at most `2 * T.card / Δ ^ 2`. -/
theorem remark_angle_replace_finset {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ j, MeasurableSpace (Ω j)] {μ : ∀ j, Measure (Ω j)} {n : ℕ} {S : Fin (n + 1) → Finset ι}
    {r Δi : Fin (n + 1) → ℕ} {Δ : ℕ} {f : Fin (n + 1) → (Π j, Ω j) → ℂ}
    (hI : ∀ (S' : Fin (n + 1) → Finset ι) (r' Δi' : Fin (n + 1) → ℕ)
      (f' : Fin (n + 1) → (Π j, Ω j) → ℂ),
      BarvinokFnHypothesis μ S' r' Δi' Δ f' → StatementI μ Δ f')
    (hf : BarvinokFnHypothesis μ S r Δi Δ f) (T : Finset (Fin (n + 1)))
    (fHat : Fin (n + 1) → (Π j, Ω j) → ℂ) (hm : ∀ i ∈ T, Measurable (fHat i))
    (hd : ∀ i ∈ T, DependsOn (fHat i) (S i : Set ι))
    (hb : ∀ i ∈ T, ∀ x, ‖fHat i x‖ ≤ 1 + 1 / (6 * (Δ : ℝ)))
    (hp : ∀ i ∈ T, (Measure.pi μ).real {x | fHat i x ≠ 1} <
      (3 * (Δ : ℝ)) ^ (-3 * ((min (r i) (Δi i + 1) : ℕ) : ℤ))) :
    (∫ x, ∏ i : Fin (n + 1), f i x ∂Measure.pi μ) ≠ 0 ∧
    (∫ x, ∏ i : Fin (n + 1), (if i ∈ T then fHat i x else f i x) ∂Measure.pi μ) ≠ 0 ∧
    InnerProductGeometry.angle
      (∫ x, ∏ i : Fin (n + 1), f i x ∂Measure.pi μ)
      (∫ x, ∏ i : Fin (n + 1), (if i ∈ T then fHat i x else f i x) ∂Measure.pi μ) ≤
        2 * (T.card : ℝ) / (Δ : ℝ) ^ 2 := by
  classical
  induction T using Finset.induction with
  | empty =>
    have hf0 := (statementI_iff.mp (hI S r Δi f hf)).1
    refine ⟨hf0, by simpa using hf0, ?_⟩
    simp [InnerProductGeometry.angle_self hf0]
  | @insert a T' ha ih =>
    have hT'_sub : T' ⊆ insert a T' := Finset.subset_insert a T'
    have ih' := ih (fun i hi ↦ hm i (hT'_sub hi)) (fun i hi ↦ hd i (hT'_sub hi))
      (fun i hi ↦ hb i (hT'_sub hi)) (fun i hi ↦ hp i (hT'_sub hi))
    let fT' : Fin (n + 1) → (Π j, Ω j) → ℂ :=
      fun i x ↦ if i ∈ T' then fHat i x else f i x
    have hfT' : BarvinokFnHypothesis μ S r Δi Δ fT' := by
      rw [barvinokFnHypothesis_iff, coordSupportBound_iff] at hf ⊢
      refine ⟨⟨hf.1.1, fun i ↦ ?_, hf.1.2.2.1, hf.1.2.2.2.1, hf.1.2.2.2.2⟩,
        fun i ↦ ?_, fun i x ↦ ?_, fun i ↦ ?_⟩
      · by_cases hi : i ∈ T'
        · simpa [fT', hi] using hd i (hT'_sub hi)
        · simpa [fT', hi] using hf.1.2.1 i
      · by_cases hi : i ∈ T'
        · simpa [fT', hi] using hm i (hT'_sub hi)
        · simpa [fT', hi] using hf.2.1 i
      · by_cases hi : i ∈ T'
        · simpa [fT', hi] using hb i (hT'_sub hi) x
        · simpa [fT', hi] using hf.2.2.1 i x
      · by_cases hi : i ∈ T'
        · simpa [fT', hi] using hp i (hT'_sub hi)
        · simpa [fT', hi] using hf.2.2.2 i
    have ha_mem : a ∈ insert a T' := Finset.mem_insert_self a T'
    have hstep := remark_angle_replace_one hI hfT' a (hm a ha_mem) (hd a ha_mem) (hb a ha_mem)
      (hp a ha_mem)
    have hupd : ∀ x,
        (∏ i : Fin (n + 1), Function.update fT' a (fHat a) i x) =
          ∏ i : Fin (n + 1), (if i ∈ insert a T' then fHat i x else f i x) := by
      intro x
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hia : i = a
      · subst hia; simp
      · have hiT : (i ∈ insert a T') ↔ (i ∈ T') := by simp [hia]
        rw [Function.update_of_ne hia]
        by_cases hi' : i ∈ T' <;> simp [fT', hi', hiT]
    have hint_upd :
        (∫ x, ∏ i : Fin (n + 1), Function.update fT' a (fHat a) i x ∂Measure.pi μ) =
          ∫ x, ∏ i : Fin (n + 1), (if i ∈ insert a T' then fHat i x else f i x) ∂Measure.pi μ :=
      integral_congr_ae (ae_of_all _ hupd)
    rw [hint_upd] at hstep
    refine ⟨ih'.1, hstep.2.1, ?_⟩
    have htri := angle_triangle_complex ih'.1 ih'.2.1 hstep.2.1
    rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    calc
      InnerProductGeometry.angle
          (∫ x, ∏ i : Fin (n + 1), f i x ∂Measure.pi μ)
          (∫ x, ∏ i : Fin (n + 1), (if i ∈ insert a T' then fHat i x else f i x) ∂Measure.pi μ)
          ≤ InnerProductGeometry.angle
              (∫ x, ∏ i : Fin (n + 1), f i x ∂Measure.pi μ)
              (∫ x, ∏ i : Fin (n + 1), fT' i x ∂Measure.pi μ) +
            InnerProductGeometry.angle
              (∫ x, ∏ i : Fin (n + 1), fT' i x ∂Measure.pi μ)
              (∫ x, ∏ i : Fin (n + 1),
                (if i ∈ insert a T' then fHat i x else f i x) ∂Measure.pi μ) := htri
      _ ≤ 2 * (T'.card : ℝ) / (Δ : ℝ) ^ 2 + 2 / (Δ : ℝ) ^ 2 := add_le_add ih'.2.2 hstep.2.2
      _ = 2 * ((T'.card : ℝ) + 1) / (Δ : ℝ) ^ 2 := by ring

/-- **Remark (3.2) tail replacement**: replacing the last `k ≤ n + 1` factors by functions `fHat`
satisfying the `BarvinokFnHypothesis` bounds rotates the integral by at most `2 * k / Δ ^ 2`. -/
theorem remark_angle_replace_tail {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ j, MeasurableSpace (Ω j)] {μ : ∀ j, Measure (Ω j)} {n : ℕ} {S : Fin (n + 1) → Finset ι}
    {r Δi : Fin (n + 1) → ℕ} {Δ : ℕ} {f : Fin (n + 1) → (Π j, Ω j) → ℂ}
    (hI : ∀ (S' : Fin (n + 1) → Finset ι) (r' Δi' : Fin (n + 1) → ℕ)
      (f' : Fin (n + 1) → (Π j, Ω j) → ℂ),
      BarvinokFnHypothesis μ S' r' Δi' Δ f' → StatementI μ Δ f')
    (hf : BarvinokFnHypothesis μ S r Δi Δ f) {k : ℕ} (hk : k ≤ n + 1)
    (fHat : Fin (n + 1) → (Π j, Ω j) → ℂ)
    (hm : ∀ i : Fin (n + 1), n + 1 - k ≤ i.1 → Measurable (fHat i))
    (hd : ∀ i : Fin (n + 1), n + 1 - k ≤ i.1 → DependsOn (fHat i) (S i : Set ι))
    (hb : ∀ i : Fin (n + 1), n + 1 - k ≤ i.1 → ∀ x, ‖fHat i x‖ ≤ 1 + 1 / (6 * (Δ : ℝ)))
    (hp : ∀ i : Fin (n + 1), n + 1 - k ≤ i.1 →
      (Measure.pi μ).real {x | fHat i x ≠ 1} <
        (3 * (Δ : ℝ)) ^ (-3 * ((min (r i) (Δi i + 1) : ℕ) : ℤ))) :
    (∫ x, ∏ i : Fin (n + 1), f i x ∂Measure.pi μ) ≠ 0 ∧
    (∫ x, (∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i.1 < n + 1 - k), f i x) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ n + 1 - k ≤ i.1), fHat i x)
        ∂Measure.pi μ) ≠ 0 ∧
    InnerProductGeometry.angle
      (∫ x, ∏ i : Fin (n + 1), f i x ∂Measure.pi μ)
      (∫ x, (∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i.1 < n + 1 - k), f i x) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ n + 1 - k ≤ i.1), fHat i x)
          ∂Measure.pi μ) ≤ 2 * (k : ℝ) / (Δ : ℝ) ^ 2 := by
  classical
  let T : Finset (Fin (n + 1)) := Finset.univ.filter (fun i : Fin (n + 1) ↦ n + 1 - k ≤ i.1)
  have hT_card : T.card = k := by
    let e : Fin k ≃ ↥T :=
      { toFun := fun j ↦ ⟨⟨(n + 1 - k) + j.1, by have := j.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
        invFun := fun ⟨i, hi⟩ ↦ ⟨i.1 - (n + 1 - k), by
          have hi1 := (Finset.mem_filter.mp hi).2
          have hi2 := i.isLt
          omega⟩
        left_inv := fun j ↦ Fin.ext (by dsimp; omega)
        right_inv := fun ⟨i, hi⟩ ↦ Subtype.ext (Fin.ext (by
          have hi1 := (Finset.mem_filter.mp hi).2
          dsimp
          omega)) }
    rw [← Fintype.card_coe T, ← Fintype.card_congr e, Fintype.card_fin]
  have hres := remark_angle_replace_finset hI hf T fHat
    (fun i hi ↦ hm i (Finset.mem_filter.mp hi).2)
    (fun i hi ↦ hd i (Finset.mem_filter.mp hi).2)
    (fun i hi ↦ hb i (Finset.mem_filter.mp hi).2)
    (fun i hi ↦ hp i (Finset.mem_filter.mp hi).2)
  have hprod : ∀ x : Π j, Ω j,
      (∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i.1 < n + 1 - k), f i x) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ n + 1 - k ≤ i.1), fHat i x) =
      ∏ i : Fin (n + 1), (if i ∈ T then fHat i x else f i x) := by
    intro x
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin (n + 1) ↦ i.1 < n + 1 - k)) T :=
      Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        omega
    have hunion :
        Finset.univ.filter (fun i : Fin (n + 1) ↦ i.1 < n + 1 - k) ∪ T = Finset.univ := by
      ext i
      rw [Finset.mem_union]
      dsimp only [T]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_ge i.1 (n + 1 - k)
    have hleft :
        ∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i.1 < n + 1 - k), f i x =
          ∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i.1 < n + 1 - k),
            (if i ∈ T then fHat i x else f i x) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hiT : i ∉ T := Finset.disjoint_left.mp hdisj hi
      simp [hiT]
    have hright : ∏ i ∈ T, fHat i x = ∏ i ∈ T, (if i ∈ T then fHat i x else f i x) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp [hi]
    rw [show Finset.univ.filter (fun i : Fin (n + 1) ↦ n + 1 - k ≤ i.1) = T from rfl,
      hleft, hright, ← Finset.prod_union hdisj, hunion]
  have hint :
      (∫ x, (∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i.1 < n + 1 - k), f i x) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ n + 1 - k ≤ i.1), fHat i x)
          ∂Measure.pi μ) =
        ∫ x, ∏ i : Fin (n + 1), (if i ∈ T then fHat i x else f i x) ∂Measure.pi μ :=
    integral_congr_ae (ae_of_all _ hprod)
  rw [hint, ← hT_card]
  exact hres

end Remarks

section BaseCase

private lemma base_integral_dist_le {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ j, MeasurableSpace (Ω j)] {μ : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (μ j)]
    {S : Fin 1 → Finset ι} {r Δi : Fin 1 → ℕ} {Δ : ℕ} {f : Fin 1 → (Π j, Ω j) → ℂ}
    (hf : BarvinokFnHypothesis μ S r Δi Δ f) (hne : (S 0).Nonempty) :
    ‖(∫ x, f 0 x ∂Measure.pi μ) - 1‖ ≤
      (2 + 1 / (6 * (Δ : ℝ))) * (3 * (Δ : ℝ)) ^ (-3 : ℤ) := by
  rw [barvinokFnHypothesis_iff, coordSupportBound_iff] at hf
  have hr0_pos : 1 ≤ r 0 := (Finset.one_le_card.mpr hne).trans (hf.1.2.2.1 0)
  have hmin_ge : 1 ≤ min (r 0) (Δi 0 + 1) := le_min hr0_pos (Nat.succ_pos _)
  have hΔ5 : (5 : ℝ) ≤ Δ := by exact_mod_cast hf.1.1
  have hprob : (Measure.pi μ).real {x | f 0 x ≠ 1} < (3 * (Δ : ℝ)) ^ (-3 : ℤ) := by
    have hlt := hf.2.2.2 0
    have hexp : (-3 * ((min (r 0) (Δi 0 + 1) : ℕ) : ℤ)) ≤ (-3 : ℤ) := by omega
    exact hlt.trans_le (zpow_le_zpow_right₀ (by linarith) hexp)
  let Bbar : Set (Π j, Ω j) := {x | f 0 x ≠ 1}
  have hBbar_meas : MeasurableSet Bbar := (hf.2.1 0) (measurableSet_singleton (1 : ℂ)).compl
  have hint_f : Integrable (f 0) (Measure.pi μ) := by
    refine Integrable.of_bound (hf.2.1 0).aestronglyMeasurable (1 + 1 / (6 * (Δ : ℝ)))
      (ae_of_all _ fun x ↦ hf.2.2.1 0 x)
  have hint_sub : Integrable (fun x ↦ f 0 x - 1) (Measure.pi μ) := hint_f.sub (integrable_const 1)
  have hsub_eq : (∫ x, f 0 x ∂Measure.pi μ) - 1 = ∫ x, f 0 x - 1 ∂Measure.pi μ := by
    rw [integral_sub hint_f (integrable_const 1), integral_const, Complex.real_smul,
      MeasureTheory.probReal_univ, Complex.ofReal_one, one_mul]
  have hind_eq : (fun x ↦ f 0 x - 1) = Bbar.indicator (fun x ↦ f 0 x - 1) := by
    ext x
    by_cases hx : x ∈ Bbar
    · simp [hx]
    · have hx1 : f 0 x = 1 := by
        simpa [Bbar] using hx
      simp [hx, hx1]
  have hint_norm : Integrable (fun x ↦ Bbar.indicator (fun _ ↦ 2 + 1 / (6 * (Δ : ℝ))) x)
      (Measure.pi μ) :=
    (integrable_const _).indicator hBbar_meas
  have hpt : ∀ x, ‖Bbar.indicator (fun x ↦ f 0 x - 1) x‖ ≤
      Bbar.indicator (fun _ ↦ 2 + 1 / (6 * (Δ : ℝ))) x := by
    intro x
    by_cases hx : x ∈ Bbar
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      calc
        ‖f 0 x - 1‖ ≤ ‖f 0 x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ (1 + 1 / (6 * (Δ : ℝ))) + 1 := add_le_add (hf.2.2.1 0 x) (by simp)
        _ = 2 + 1 / (6 * (Δ : ℝ)) := by ring
    · simp [hx]
  calc
    ‖(∫ x, f 0 x ∂Measure.pi μ) - 1‖
        = ‖∫ x, Bbar.indicator (fun x ↦ f 0 x - 1) x ∂Measure.pi μ‖ := by
          rw [hsub_eq, ← hind_eq]
    _ ≤ ∫ x, ‖Bbar.indicator (fun x ↦ f 0 x - 1) x‖ ∂Measure.pi μ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ x, Bbar.indicator (fun _ ↦ 2 + 1 / (6 * (Δ : ℝ))) x ∂Measure.pi μ := by
          refine integral_mono (hint_sub.norm.congr (ae_of_all _ fun x ↦ by rw [← hind_eq]))
            hint_norm hpt
    _ = (Measure.pi μ).real Bbar * (2 + 1 / (6 * (Δ : ℝ))) := by
          rw [integral_indicator hBbar_meas, setIntegral_const, smul_eq_mul]
    _ ≤ (3 * (Δ : ℝ)) ^ (-3 : ℤ) * (2 + 1 / (6 * (Δ : ℝ))) := by
          exact mul_le_mul_of_nonneg_right hprob.le (by positivity)
    _ = (2 + 1 / (6 * (Δ : ℝ))) * (3 * (Δ : ℝ)) ^ (-3 : ℤ) := mul_comm _ _

/-- **Section `(3.3)` Base Case (`n = 1`), Statement I**: a single function `f : Fin 1 → ...`
satisfying `BarvinokFnHypothesis` satisfies `StatementI μ Δ f`. -/
theorem base_case_statementI {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ j, MeasurableSpace (Ω j)] {μ : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (μ j)]
    {S : Fin 1 → Finset ι} {r Δi : Fin 1 → ℕ} {Δ : ℕ} {f : Fin 1 → (Π j, Ω j) → ℂ}
    (hf : BarvinokFnHypothesis μ S r Δi Δ f) :
    StatementI μ Δ f := by
  rw [statementI_iff]
  have hinit : (∫ x, ∏ i : Fin 0, f i.castSucc x ∂Measure.pi μ) = 1 := by
    simp [MeasureTheory.probReal_univ]
  have hprod : (∫ x, ∏ i : Fin 1, f i x ∂Measure.pi μ) = ∫ x, f 0 x ∂Measure.pi μ := by
    simp
  rw [hinit, hprod]
  by_cases hS : S 0 = ∅
  · have hf1 : ∀ x, f 0 x = 1 := hf.eq_one_of_empty_support hS
    have hint1 : (∫ x, f 0 x ∂Measure.pi μ) = 1 := by
      simp [hf1, MeasureTheory.probReal_univ]
    rw [hint1]
    refine ⟨one_ne_zero, one_ne_zero, ?_⟩
    rw [InnerProductGeometry.angle_self one_ne_zero]
    positivity
  · have hne : (S 0).Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
    have hΔ5 : (5 : ℝ) ≤ Δ := by
      have := (barvinokFnHypothesis_iff.mp hf).1
      exact_mod_cast (coordSupportBound_iff.mp this).1
    have hdist : ‖(∫ x, f 0 x ∂Measure.pi μ) - 1‖ ≤ Real.sin (1 / (Δ : ℝ) ^ 2) :=
      (base_integral_dist_le hf hne).trans (barvinok_base_sin_bound (by linarith))
    have hθ₀ : 0 ≤ 1 / (Δ : ℝ) ^ 2 := by positivity
    have hθ₁ : 1 / (Δ : ℝ) ^ 2 < Real.pi / 2 := by
      have h1 : 1 / (Δ : ℝ) ^ 2 ≤ 1 / 25 := by
        refine one_div_le_one_div_of_le (by positivity) (by nlinarith)
      linarith [Real.pi_gt_three]
    have hpert := perturbation_angle_le (v := (1 : ℂ)) (u := (∫ x, f 0 x ∂Measure.pi μ) - 1)
      one_ne_zero hθ₀ hθ₁ (by simpa using hdist)
    have hsum : (1 : ℂ) + ((∫ x, f 0 x ∂Measure.pi μ) - 1) = ∫ x, f 0 x ∂Measure.pi μ := by
      ring
    rw [hsum] at hpert
    rw [InnerProductGeometry.angle_comm]
    exact ⟨hpert.1, one_ne_zero, hpert.2⟩

/-- **Section `(3.3)` Base Case (`n = 1`), Statement II**: a single function `f : Fin 1 → ...`
satisfying `BarvinokFnHypothesis` satisfies `StatementII μ S Δ f`. -/
theorem base_case_statementII {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ j, MeasurableSpace (Ω j)] {μ : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (μ j)]
    {S : Fin 1 → Finset ι} {r Δi : Fin 1 → ℕ} {Δ : ℕ} {f : Fin 1 → (Π j, Ω j) → ℂ}
    (hf : BarvinokFnHypothesis μ S r Δi Δ f) :
    StatementII μ S Δ f := by
  rw [statementII_iff]
  intro T fHat _ _ hb
  by_cases hT : (0 : Fin 1) ∈ T
  · have hT_eq : T = {0} := by
      ext i
      rw [Fin.fin_one_eq_zero i]
      simp [hT]
    rw [hT_eq, Finset.card_singleton, pow_one]
    have hlhs : ‖∫ x, ∏ i : Fin 1, (if i ∈ ({0} : Finset (Fin 1)) then fHat i x else f i x)
        ∂Measure.pi μ‖ ≤ 1 + 1 / (6 * (Δ : ℝ)) := by
      have hprod : ∀ x,
          (∏ i : Fin 1, (if i ∈ ({0} : Finset (Fin 1)) then fHat i x else f i x)) = fHat 0 x :=
        fun x ↦ by simp
      simp_rw [hprod]
      calc
        ‖∫ x, fHat 0 x ∂Measure.pi μ‖ ≤ ∫ x, ‖fHat 0 x‖ ∂Measure.pi μ :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ _x : Π j, Ω j, (1 + 1 / (6 * (Δ : ℝ))) ∂Measure.pi μ := by
          by_cases hint : Integrable (fun x ↦ ‖fHat 0 x‖) (Measure.pi μ)
          · exact integral_mono hint (integrable_const _) fun x ↦ hb 0 hT x
          · rw [integral_undef hint, integral_const, smul_eq_mul,
              MeasureTheory.probReal_univ, one_mul]
            positivity
        _ = 1 + 1 / (6 * (Δ : ℝ)) := by
          simp [MeasureTheory.probReal_univ]
    have hΔ5 : (5 : ℝ) ≤ Δ := by
      have := (barvinokFnHypothesis_iff.mp hf).1
      exact_mod_cast (coordSupportBound_iff.mp this).1
    have hrhs_ge : (1 + 1 / (6 * (Δ : ℝ))) ≤
        (1 + 1 / (Δ : ℝ)) * ‖∫ x, ∏ i : Fin 1, f i x ∂Measure.pi μ‖ := by
      have hprod : (∫ x, ∏ i : Fin 1, f i x ∂Measure.pi μ) = ∫ x, f 0 x ∂Measure.pi μ := by
        simp
      rw [hprod]
      by_cases hS : S 0 = ∅
      · have hf1 : ∀ x, f 0 x = 1 := hf.eq_one_of_empty_support hS
        have hint1 : (∫ x, f 0 x ∂Measure.pi μ) = 1 := by
          simp [hf1, MeasureTheory.probReal_univ]
        rw [hint1, norm_one, mul_one]
        have hinv : 1 / (6 * (Δ : ℝ)) ≤ 1 / (Δ : ℝ) :=
          one_div_le_one_div_of_le (by linarith) (by linarith)
        linarith
      · have hne : (S 0).Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
        have hdist := base_integral_dist_le hf hne
        have hnorm_ge : 1 - (2 + 1 / (6 * (Δ : ℝ))) * (3 * (Δ : ℝ)) ^ (-3 : ℤ) ≤
            ‖∫ x, f 0 x ∂Measure.pi μ‖ := by
          have hsub : 1 - ‖∫ x, f 0 x ∂Measure.pi μ‖ ≤ ‖1 - ∫ x, f 0 x ∂Measure.pi μ‖ := by
            have := norm_sub_norm_le (1 : ℂ) (∫ x, f 0 x ∂Measure.pi μ)
            simpa using this
          rw [norm_sub_rev] at hsub
          linarith
        have hbeta := barvinok_base_beta_bound (by linarith : (3 : ℝ) ≤ Δ)
        exact hbeta.trans (mul_le_mul_of_nonneg_left hnorm_ge (by positivity))
    exact hlhs.trans hrhs_ge
  · have hT_eq : T = ∅ := by
      ext i
      rw [Fin.fin_one_eq_zero i]
      simp [hT]
    rw [hT_eq]
    simp

end BaseCase

section TrivialStep

/-- **Section `(3.4)` Trivial Step, Statement I**: when `S (Fin.last (n + 1)) = ∅`, the last
factor `f (Fin.last (n + 1))` is identically `1`, so `StatementI` lifts from the prefix of length
`n + 1` to `n + 2`. -/
theorem trivial_step_statementI {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ j, MeasurableSpace (Ω j)] {μ : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (μ j)]
    {n : ℕ} {S : Fin (n + 2) → Finset ι} {r Δi : Fin (n + 2) → ℕ} {Δ : ℕ}
    {f : Fin (n + 2) → (Π j, Ω j) → ℂ} (hf : BarvinokFnHypothesis μ S r Δi Δ f)
    (hS : S (Fin.last (n + 1)) = ∅)
    (hI : StatementI μ Δ (fun i : Fin (n + 1) ↦ f i.castSucc)) :
    StatementI μ Δ f := by
  have hlast : ∀ x, f (Fin.last (n + 1)) x = 1 := hf.eq_one_of_empty_support hS
  have heq : (∫ x, ∏ i : Fin (n + 2), f i x ∂Measure.pi μ) =
      ∫ x, ∏ i : Fin (n + 1), f i.castSucc x ∂Measure.pi μ := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [Fin.prod_univ_castSucc, hlast x, mul_one]
  rw [statementI_iff] at hI ⊢
  rw [heq]
  refine ⟨hI.1, hI.1, ?_⟩
  rw [InnerProductGeometry.angle_self hI.1]
  positivity

/-- **Section `(3.4)` Trivial Step, Statement II**: when `S (Fin.last (n + 1)) = ∅`, both
`f (Fin.last (n + 1))` and any admissible replacement `fHat (Fin.last (n + 1))` are constants of
norm at most `1 + 1 / (6 * Δ) ≤ 1 + 1 / Δ`, so `StatementII` lifts from `Fin (n + 1)` to
`Fin (n + 2)`. -/
theorem trivial_step_statementII {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ j, MeasurableSpace (Ω j)] {μ : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (μ j)]
    {n : ℕ} {S : Fin (n + 2) → Finset ι} {r Δi : Fin (n + 2) → ℕ} {Δ : ℕ}
    {f : Fin (n + 2) → (Π j, Ω j) → ℂ} (hf : BarvinokFnHypothesis μ S r Δi Δ f)
    (hS : S (Fin.last (n + 1)) = ∅)
    (hII : StatementII μ (fun i : Fin (n + 1) ↦ S i.castSucc) Δ
      (fun i : Fin (n + 1) ↦ f i.castSucc)) :
    StatementII μ S Δ f := by
  classical
  have hlast : ∀ x, f (Fin.last (n + 1)) x = 1 := hf.eq_one_of_empty_support hS
  have heq_f : (∫ x, ∏ i : Fin (n + 2), f i x ∂Measure.pi μ) =
      ∫ x, ∏ i : Fin (n + 1), f i.castSucc x ∂Measure.pi μ := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [Fin.prod_univ_castSucc, hlast x, mul_one]
  rw [statementII_iff] at hII ⊢
  intro T fHat hm hd hb
  let T' : Finset (Fin (n + 1)) := Finset.univ.filter (fun i : Fin (n + 1) ↦ i.castSucc ∈ T)
  have hsub_iff : ∀ i : Fin (n + 1), i ∈ T' ↔ i.castSucc ∈ T := fun i ↦ by
    simp [T']
  have hII' := hII T' (fun i ↦ fHat i.castSucc)
    (fun i hi ↦ hm i.castSucc ((hsub_iff i).mp hi))
    (fun i hi ↦ hd i.castSucc ((hsub_iff i).mp hi))
    (fun i hi ↦ hb i.castSucc ((hsub_iff i).mp hi))
  have hΔ5 : (5 : ℝ) ≤ Δ := by
    have := (barvinokFnHypothesis_iff.mp hf).1
    exact_mod_cast (coordSupportBound_iff.mp this).1
  by_cases hlast_T : Fin.last (n + 1) ∈ T
  · have hdep_last : DependsOn (fHat (Fin.last (n + 1))) (∅ : Set ι) := by
      have := hd (Fin.last (n + 1)) hlast_T
      rwa [hS, Finset.coe_empty] at this
    have hne : Nonempty (Π j, Ω j) :=
      ⟨fun j ↦ (MeasureTheory.nonempty_of_isProbabilityMeasure (μ j)).some⟩
    obtain ⟨c, hc⟩ :=
      @essentialCoords_empty_iff_const ι (fun j ↦ Ω j) ℂ _ hne (fHat (Fin.last (n + 1))) |>.mp
        (Set.subset_empty_iff.mp (essentialCoords_subset_of_dependsOn hdep_last))
    have hc_norm : ‖c‖ ≤ 1 + 1 / (6 * (Δ : ℝ)) := by
      have x0 := hne.some
      simpa [hc x0] using hb (Fin.last (n + 1)) hlast_T x0
    have hc_beta : ‖c‖ ≤ 1 + 1 / (Δ : ℝ) := by
      have hinv : 1 / (6 * (Δ : ℝ)) ≤ 1 / (Δ : ℝ) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      linarith
    have hcard : T.card = T'.card + 1 := by
      let e : Fin (n + 1) ↪ Fin (n + 2) := ⟨Fin.castSucc, Fin.castSucc_injective _⟩
      have hmap : insert (Fin.last (n + 1)) (T'.map e) = T := by
        ext j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp [hlast_T]
        · simp only [Finset.mem_insert, Finset.mem_map, e, Function.Embedding.coeFn_mk]
          constructor
          · rintro (heq | ⟨i', hi', heq⟩)
            · exact absurd heq (Fin.castSucc_lt_last i).ne
            · have hii' : i' = i := Fin.castSucc_injective _ heq
              subst hii'
              exact (hsub_iff i').mp hi'
          · intro hj
            exact Or.inr ⟨i, (hsub_iff i).mpr hj, rfl⟩
      have hnot : Fin.last (n + 1) ∉ T'.map e := by
        simp only [Finset.mem_map, e, Function.Embedding.coeFn_mk, not_exists, not_and]
        intro i _ heq
        exact (Fin.castSucc_lt_last i).ne heq
      rw [← hmap, Finset.card_insert_of_notMem hnot, Finset.card_map]
    have hprod_lhs : ∀ x,
        (∏ i : Fin (n + 2), (if i ∈ T then fHat i x else f i x)) =
          (∏ i : Fin (n + 1), (if i ∈ T' then fHat i.castSucc x else f i.castSucc x)) * c := by
      intro x
      rw [Fin.prod_univ_castSucc]
      simp only [hlast_T, ↓reduceIte, hc x]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i.castSucc ∈ T <;> simp [hi, T']
    have hint_lhs :
        (∫ x, ∏ i : Fin (n + 2), (if i ∈ T then fHat i x else f i x) ∂Measure.pi μ) =
          (∫ x, ∏ i : Fin (n + 1),
            (if i ∈ T' then fHat i.castSucc x else f i.castSucc x) ∂Measure.pi μ) * c := by
      simp_rw [hprod_lhs]
      exact integral_mul_const c _
    rw [hint_lhs, heq_f, norm_mul, hcard, pow_succ]
    calc
      ‖∫ x, ∏ i : Fin (n + 1),
          (if i ∈ T' then fHat i.castSucc x else f i.castSucc x) ∂Measure.pi μ‖ * ‖c‖
          ≤ ((1 + 1 / (Δ : ℝ)) ^ T'.card *
              ‖∫ x, ∏ i : Fin (n + 1), f i.castSucc x ∂Measure.pi μ‖) * (1 + 1 / (Δ : ℝ)) :=
            mul_le_mul hII' hc_beta (norm_nonneg _) (by positivity)
      _ = (1 + 1 / (Δ : ℝ)) ^ T'.card * (1 + 1 / (Δ : ℝ)) *
            ‖∫ x, ∏ i : Fin (n + 1), f i.castSucc x ∂Measure.pi μ‖ := by ring
  · have hcard : T.card = T'.card := by
      let e : Fin (n + 1) ↪ Fin (n + 2) := ⟨Fin.castSucc, Fin.castSucc_injective _⟩
      have hmap : T'.map e = T := by
        ext j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp only [Finset.mem_map, e, Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨i, _, heq⟩
            exact absurd heq (Fin.castSucc_lt_last i).ne
          · intro hj
            exact absurd hj hlast_T
        · simp only [Finset.mem_map, e, Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨i', hi', heq⟩
            have hii' : i' = i := Fin.castSucc_injective _ heq
            subst hii'
            exact (hsub_iff i').mp hi'
          · intro hj
            exact ⟨i, (hsub_iff i).mpr hj, rfl⟩
      rw [← hmap, Finset.card_map]
    have hprod_lhs : ∀ x,
        (∏ i : Fin (n + 2), (if i ∈ T then fHat i x else f i x)) =
          ∏ i : Fin (n + 1), (if i ∈ T' then fHat i.castSucc x else f i.castSucc x) := by
      intro x
      rw [Fin.prod_univ_castSucc]
      simp only [hlast_T, ↓reduceIte, hlast x, mul_one]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i.castSucc ∈ T <;> simp [hi, T']
    have hint_lhs :
        (∫ x, ∏ i : Fin (n + 2), (if i ∈ T then fHat i x else f i x) ∂Measure.pi μ) =
          ∫ x, ∏ i : Fin (n + 1),
            (if i ∈ T' then fHat i.castSucc x else f i.castSucc x) ∂Measure.pi μ :=
      integral_congr_ae (ae_of_all _ hprod_lhs)
    rw [hint_lhs, heq_f, hcard]
    exact hII'

end TrivialStep

end Papers.arxiv_2507_10329
