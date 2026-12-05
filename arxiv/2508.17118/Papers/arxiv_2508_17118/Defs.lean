

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Péter Tóth, "Measurable solutions of an
   alternative functional equation", arXiv:2508.17118 (v1), https://arxiv.org/abs/2508.17118v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Real.OpenInterval

/-!
# Alternative Functional Equation: Core Definitions

Core definitions, predicates, and classification cases for Péter Tóth's paper
*Measurable solutions of an alternative functional equation* (`arXiv:2508.17118v1`), studying
$$\varphi\!\left(\frac{x + y}{2}\right)(\psi_1(x) - \psi_2(y)) = 0 \qquad (x \in I_1,\, y \in I_2)$$
on subsets `I₁, I₂ : Set ℝ` (chiefly nonempty open intervals `Real.IsOpenInterval`).

## Main declarations

* `Papers.arxiv_2508_17118.IsAltFuncEqSolution`,
  `Papers.arxiv_2508_17118.IsTrivialAltSolution`:
  equation solutions and trivial solutions with `_def`, `_iff`, symmetry, and soundness APIs.
* `Papers.arxiv_2508_17118.suppOn`, `Papers.arxiv_2508_17118.nullMeasurableSet_suppOn`:
  restricted support `{x ∈ I | f x ≠ 0}` and Lebesgue null measurability.
* `Papers.arxiv_2508_17118.ConstOn`, `Papers.arxiv_2508_17118.constOn_of_subsingleton`:
  constancy on a set.
* `Papers.arxiv_2508_17118.IsDerivOn`: everywhere-derivative predicate with `aemeasurable`,
  `nullMeasurable`, `eqOn_zero_of_ae_eq_zero`, and `isDerivOn_iff_hasDerivWithinAt`.
* `Papers.arxiv_2508_17118.PropEndCase1`, `Papers.arxiv_2508_17118.PropEndCase2`,
  `Papers.arxiv_2508_17118.PropEndCase3`, `Papers.arxiv_2508_17118.PropEndCase1Strict`,
  `Papers.arxiv_2508_17118.PropEndCase2Strict`: endpoint dichotomy cases and strict variants.
* `Papers.arxiv_2508_17118.MeasurableCase1`, `Papers.arxiv_2508_17118.MeasurableCase2`,
  `Papers.arxiv_2508_17118.Case3On`, `Papers.arxiv_2508_17118.Case3OnIndexed`,
  `Papers.arxiv_2508_17118.MeasurableCase3`, `Papers.arxiv_2508_17118.MeasurableCase2Strict`,
  `Papers.arxiv_2508_17118.Case3OnStrict`, `Papers.arxiv_2508_17118.MeasurableCase3Strict`,
  `Papers.arxiv_2508_17118.Case3OnIndexedStrict`,
  `Papers.arxiv_2508_17118.MeasurableCase3IndexedStrict`:
  measurable-solution classification cases, indexed equivalence, and strict variants.
* `Papers.arxiv_2508_17118.DerivCase1`, `Papers.arxiv_2508_17118.DerivCase2`,
  `Papers.arxiv_2508_17118.DerivCase3`, `Papers.arxiv_2508_17118.DerivCase2Strict`,
  `Papers.arxiv_2508_17118.DerivCase3Strict`,
  `Papers.arxiv_2508_17118.DerivCase3IndexedStrict`:
  derivative-solution cases, measurable bridges, and strict variants.

## Source correspondence

From `P-Toth_Measurable_solutions_of_an_alternative_func_eq.tex`:
* `\label{eq-maineq}` and Sec. 1–2:
  `IsAltFuncEqSolution`, `IsTrivialAltSolution`, `suppOn`, `ConstOn`.
* `\label{prop_end_constant}`:
  `PropEndCase1`, `PropEndCase2`, `PropEndCase3`, `PropEndCase1Strict`, `PropEndCase2Strict`.
* `\label{thm-main_measurable}`:
  `MeasurableCase1`, `MeasurableCase2`, `Case3On`, `Case3OnIndexed`, `MeasurableCase3`,
  `MeasurableCase2Strict`, `Case3OnStrict`, `MeasurableCase3Strict`, `Case3OnIndexedStrict`,
  `MeasurableCase3IndexedStrict`.
* `\label{thm-main_derivative}`:
  `IsDerivOn`, `DerivCase1`, `DerivCase2`, `DerivCase3`, `DerivCase2Strict`, `DerivCase3Strict`,
  `DerivCase3IndexedStrict`.

## Formalization notes

In `\label{prop_end_constant}`, and `\label{thm-main_derivative}`,
the verbatim existential disjunctions overlap on constant or partially constant solutions (e.g.
`φ ≡ 0` and `ψ₁ ≡ ψ₂ ≡ 0`). The `*Strict` predicates incorporate the non-degeneracy and
non-constancy conditions from the proofs so that the three cases become pairwise mutually
exclusive.
-/

@[expose] public section

namespace Papers.arxiv_2508_17118

open Function MeasureTheory Real Set

/-! ### 1. Alternative Functional Equation and Trivial Solutions -/

/-- `(φ, ψ₁, ψ₂)` solves the alternative functional equation on `I₁ × I₂` if
`φ ((x + y) / 2) * (ψ₁ x - ψ₂ y) = 0` for all `x ∈ I₁` and `y ∈ I₂`. -/
def IsAltFuncEqSolution (I₁ I₂ : Set ℝ) (φ ψ₁ ψ₂ : ℝ → ℝ) : Prop :=
  ∀ x ∈ I₁, ∀ y ∈ I₂, φ ((x + y) / 2) * (ψ₁ x - ψ₂ y) = 0

theorem isAltFuncEqSolution_def (I₁ I₂ : Set ℝ) (φ ψ₁ ψ₂ : ℝ → ℝ) :
    IsAltFuncEqSolution I₁ I₂ φ ψ₁ ψ₂ =
      (∀ x ∈ I₁, ∀ y ∈ I₂, φ ((x + y) / 2) * (ψ₁ x - ψ₂ y) = 0) := rfl

@[simp, grind =]
theorem isAltFuncEqSolution_iff {I₁ I₂ : Set ℝ} {φ ψ₁ ψ₂ : ℝ → ℝ} :
    IsAltFuncEqSolution I₁ I₂ φ ψ₁ ψ₂ ↔
      ∀ x ∈ I₁, ∀ y ∈ I₂, φ ((x + y) / 2) * (ψ₁ x - ψ₂ y) = 0 := Iff.rfl

/-- Swapping `(I₁, ψ₁)` and `(I₂, ψ₂)` preserves `IsAltFuncEqSolution`. -/
theorem IsAltFuncEqSolution.symm {I₁ I₂ : Set ℝ} {φ ψ₁ ψ₂ : ℝ → ℝ}
    (h : IsAltFuncEqSolution I₁ I₂ φ ψ₁ ψ₂) : IsAltFuncEqSolution I₂ I₁ φ ψ₂ ψ₁ := by
  intro y hy x hx
  calc φ ((y + x) / 2) * (ψ₂ y - ψ₁ x)
      = -(φ ((x + y) / 2) * (ψ₁ x - ψ₂ y)) := by rw [add_comm y x]; ring
    _ = 0 := by rw [h x hx y hy, neg_zero]

/-- Symmetry equivalence for `IsAltFuncEqSolution`. -/
theorem isAltFuncEqSolution_swap_iff {I₁ I₂ : Set ℝ} {φ ψ₁ ψ₂ : ℝ → ℝ} :
    IsAltFuncEqSolution I₂ I₁ φ ψ₂ ψ₁ ↔ IsAltFuncEqSolution I₁ I₂ φ ψ₁ ψ₂ :=
  ⟨IsAltFuncEqSolution.symm, IsAltFuncEqSolution.symm⟩

/-- `(φ, ψ₁, ψ₂)` is a trivial solution on `I₁ × I₂` if `φ` vanishes on `midpointSet I₁ I₂` or
`ψ₁` on `I₁` and `ψ₂` on `I₂` agree with a common constant `l`. -/
def IsTrivialAltSolution (I₁ I₂ : Set ℝ) (φ ψ₁ ψ₂ : ℝ → ℝ) : Prop :=
  (∀ u ∈ midpointSet I₁ I₂, φ u = 0) ∨ ∃ l : ℝ, (∀ x ∈ I₁, ψ₁ x = l) ∧ (∀ y ∈ I₂, ψ₂ y = l)

theorem isTrivialAltSolution_def (I₁ I₂ : Set ℝ) (φ ψ₁ ψ₂ : ℝ → ℝ) :
    IsTrivialAltSolution I₁ I₂ φ ψ₁ ψ₂ = ((∀ u ∈ midpointSet I₁ I₂, φ u = 0) ∨
      ∃ l : ℝ, (∀ x ∈ I₁, ψ₁ x = l) ∧ (∀ y ∈ I₂, ψ₂ y = l)) := rfl

@[simp, grind =]
theorem isTrivialAltSolution_iff {I₁ I₂ : Set ℝ} {φ ψ₁ ψ₂ : ℝ → ℝ} :
    IsTrivialAltSolution I₁ I₂ φ ψ₁ ψ₂ ↔ (∀ u ∈ midpointSet I₁ I₂, φ u = 0) ∨
      ∃ l : ℝ, (∀ x ∈ I₁, ψ₁ x = l) ∧ (∀ y ∈ I₂, ψ₂ y = l) := Iff.rfl

/-- Every trivial solution solves the alternative functional equation. -/
theorem IsTrivialAltSolution.isAltFuncEqSolution {I₁ I₂ : Set ℝ} {φ ψ₁ ψ₂ : ℝ → ℝ}
    (h : IsTrivialAltSolution I₁ I₂ φ ψ₁ ψ₂) : IsAltFuncEqSolution I₁ I₂ φ ψ₁ ψ₂ := by
  rcases h with hφ | ⟨l, h₁, h₂⟩
  · exact fun x hx y hy ↦ by rw [hφ ((x + y) / 2) ⟨x, hx, y, hy, rfl⟩, zero_mul]
  · exact fun x hx y hy ↦ by rw [h₁ x hx, h₂ y hy, sub_self, mul_zero]

/-! ### 2. Restricted Support, Constancy, and Derivatives on a Set -/

/-- The nonvanishing support `{x ∈ I | f x ≠ 0}` of `f : ℝ → ℝ` restricted to `I : Set ℝ`. -/
def suppOn (f : ℝ → ℝ) (I : Set ℝ) : Set ℝ := {x ∈ I | f x ≠ 0}

theorem suppOn_def (f : ℝ → ℝ) (I : Set ℝ) : suppOn f I = {x ∈ I | f x ≠ 0} := rfl

@[simp, grind =]
theorem mem_suppOn {f : ℝ → ℝ} {I : Set ℝ} {x : ℝ} : x ∈ suppOn f I ↔ x ∈ I ∧ f x ≠ 0 := Iff.rfl

/-- `suppOn f I` is a subset of `I`. -/
theorem suppOn_subset (f : ℝ → ℝ) (I : Set ℝ) : suppOn f I ⊆ I := fun _ hx ↦ hx.1

/-- `suppOn f I` equals `I ∩ Function.support f`. -/
theorem suppOn_eq_inter_support (f : ℝ → ℝ) (I : Set ℝ) :
    suppOn f I = I ∩ Function.support f := by ext x; simp [Function.mem_support]

/-- If `φ` is null-measurable for `volume.restrict J` and `J` is measurable, then `suppOn φ J` is
null-measurable for `volume`. -/
theorem nullMeasurableSet_suppOn {φ : ℝ → ℝ} {J : Set ℝ}
    (hφ : NullMeasurable φ (volume.restrict J)) (hJ : MeasurableSet J) :
    NullMeasurableSet (suppOn φ J) volume := by
  have hsupp : NullMeasurableSet (Function.support φ) (volume.restrict J) :=
    hφ (measurableSet_singleton (0 : ℝ)).compl
  have hinter : NullMeasurableSet (Function.support φ ∩ J) volume :=
    (nullMeasurableSet_restrict hJ.nullMeasurableSet).mp hsupp
  simpa only [suppOn_eq_inter_support, Set.inter_comm] using hinter

/-- `f : ℝ → ℝ` is constant on `s : Set ℝ` if there exists `c : ℝ` with `f x = c` for `x ∈ s`. -/
def ConstOn (f : ℝ → ℝ) (s : Set ℝ) : Prop := ∃ c : ℝ, ∀ x ∈ s, f x = c

theorem constOn_def (f : ℝ → ℝ) (s : Set ℝ) : ConstOn f s = (∃ c : ℝ, ∀ x ∈ s, f x = c) := rfl

@[simp, grind =]
theorem constOn_iff {f : ℝ → ℝ} {s : Set ℝ} : ConstOn f s ↔ ∃ c : ℝ, ∀ x ∈ s, f x = c := Iff.rfl

/-- Every function `f : ℝ → ℝ` is constant on any subsingleton set `s : Set ℝ`. -/
theorem constOn_of_subsingleton {f : ℝ → ℝ} {s : Set ℝ} (hs : s.Subsingleton) : ConstOn f s := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, fun _ hx ↦ False.elim hx⟩
  · exact ⟨f x₀, fun x hx ↦ congrArg f (hs hx hx₀)⟩

/-- `φ : ℝ → ℝ` is an everywhere derivative on `J : Set ℝ` if there exists `Φ : ℝ → ℝ` with
`HasDerivAt Φ (φ u) u` for all `u ∈ J`. -/
def IsDerivOn (φ : ℝ → ℝ) (J : Set ℝ) : Prop := ∃ Φ : ℝ → ℝ, ∀ u ∈ J, HasDerivAt Φ (φ u) u

theorem isDerivOn_def (φ : ℝ → ℝ) (J : Set ℝ) :
    IsDerivOn φ J = (∃ Φ : ℝ → ℝ, ∀ u ∈ J, HasDerivAt Φ (φ u) u) := rfl

@[simp, grind =]
theorem isDerivOn_iff {φ : ℝ → ℝ} {J : Set ℝ} :
    IsDerivOn φ J ↔ ∃ Φ : ℝ → ℝ, ∀ u ∈ J, HasDerivAt Φ (φ u) u := Iff.rfl

/-- An everywhere derivative on an open set `U` is `AEMeasurable` w.r.t. `μ.restrict U`. -/
theorem IsDerivOn.aemeasurable {φ : ℝ → ℝ} {U : Set ℝ} (hφ : IsDerivOn φ U) (hU : IsOpen U)
    (μ : Measure ℝ := by volume_tac) : AEMeasurable φ (μ.restrict U) :=
  let ⟨_, hΦ⟩ := hφ; aemeasurable_of_hasDerivAt_on_isOpen hU hΦ μ

/-- An everywhere derivative on an open set `U` is `NullMeasurable` w.r.t. `μ.restrict U`. -/
theorem IsDerivOn.nullMeasurable {φ : ℝ → ℝ} {U : Set ℝ} (hφ : IsDerivOn φ U) (hU : IsOpen U)
    (μ : Measure ℝ := by volume_tac) : NullMeasurable φ (μ.restrict U) :=
  let ⟨_, hΦ⟩ := hφ; nullMeasurable_of_hasDerivAt_on_isOpen hU hΦ μ

/-- An everywhere derivative on an open interval `J` vanishing a.e. on `J` vanishes on `J`. -/
theorem IsDerivOn.eqOn_zero_of_ae_eq_zero {φ : ℝ → ℝ} {J : Set ℝ} (hφ : IsDerivOn φ J)
    (hJ : IsOpenInterval J) (hae : ∀ᵐ x ∂volume.restrict J, φ x = 0) : Set.EqOn φ 0 J :=
  let ⟨_, hΦ⟩ := hφ; eqOn_zero_of_hasDerivAt_of_ae_eq_zero hJ hΦ hae

/-- On an open set `J`, `IsDerivOn φ J` is equivalent to the existence of a function
`Φ : ℝ → ℝ` with within-derivative `φ u` along `J` at every `u ∈ J`. -/
theorem isDerivOn_iff_hasDerivWithinAt {φ : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J) :
    IsDerivOn φ J ↔ ∃ Φ : ℝ → ℝ, ∀ u ∈ J, HasDerivWithinAt Φ (φ u) J u :=
  ⟨fun ⟨Φ, hΦ⟩ ↦ ⟨Φ, fun u hu ↦ (hΦ u hu).hasDerivWithinAt⟩,
    fun ⟨Φ, hΦ⟩ ↦ ⟨Φ, fun u hu ↦ (hΦ u hu).hasDerivAt (hJ.mem_nhds hu)⟩⟩

/-! ### 3. Endpoint Constancy Dichotomy Cases -/

/-- Left-end common-constancy case of the endpoint dichotomy. -/
def PropEndCase1 (I₁ I₂ : Set ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (γ₁ γ₂ : ℝ) : Prop :=
  ∃ l : ℝ, ∃ P₁ P₂ : Set ℝ, IsOpenInterval P₁ ∧ P₁ ⊂ I₁ ∧ γ₁ ∈ P₁ ∧ eInf P₁ = eInf I₁ ∧
    IsOpenInterval P₂ ∧ P₂ ⊂ I₂ ∧ γ₂ ∈ P₂ ∧ eInf P₂ = eInf I₂ ∧
    (∀ x ∈ P₁, ψ₁ x = l) ∧ (∀ y ∈ P₂, ψ₂ y = l)

theorem propEndCase1_def (I₁ I₂ : Set ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (γ₁ γ₂ : ℝ) :
    PropEndCase1 I₁ I₂ ψ₁ ψ₂ γ₁ γ₂ = (∃ l : ℝ, ∃ P₁ P₂ : Set ℝ,
      IsOpenInterval P₁ ∧ P₁ ⊂ I₁ ∧ γ₁ ∈ P₁ ∧ eInf P₁ = eInf I₁ ∧ IsOpenInterval P₂ ∧ P₂ ⊂ I₂ ∧
      γ₂ ∈ P₂ ∧ eInf P₂ = eInf I₂ ∧ (∀ x ∈ P₁, ψ₁ x = l) ∧ (∀ y ∈ P₂, ψ₂ y = l)) := rfl

@[simp, grind =]
theorem propEndCase1_iff {I₁ I₂ : Set ℝ} {ψ₁ ψ₂ : ℝ → ℝ} {γ₁ γ₂ : ℝ} :
    PropEndCase1 I₁ I₂ ψ₁ ψ₂ γ₁ γ₂ ↔ ∃ l : ℝ, ∃ P₁ P₂ : Set ℝ,
      IsOpenInterval P₁ ∧ P₁ ⊂ I₁ ∧ γ₁ ∈ P₁ ∧ eInf P₁ = eInf I₁ ∧ IsOpenInterval P₂ ∧ P₂ ⊂ I₂ ∧
      γ₂ ∈ P₂ ∧ eInf P₂ = eInf I₂ ∧ (∀ x ∈ P₁, ψ₁ x = l) ∧ (∀ y ∈ P₂, ψ₂ y = l) := Iff.rfl

/-- Right-end common-constancy case of the endpoint dichotomy. -/
def PropEndCase2 (I₁ I₂ : Set ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (γ₁ γ₂ : ℝ) : Prop :=
  ∃ l : ℝ, ∃ Q₁ Q₂ : Set ℝ, IsOpenInterval Q₁ ∧ Q₁ ⊂ I₁ ∧ γ₁ ∈ Q₁ ∧ eSup Q₁ = eSup I₁ ∧
    IsOpenInterval Q₂ ∧ Q₂ ⊂ I₂ ∧ γ₂ ∈ Q₂ ∧ eSup Q₂ = eSup I₂ ∧
    (∀ x ∈ Q₁, ψ₁ x = l) ∧ (∀ y ∈ Q₂, ψ₂ y = l)

theorem propEndCase2_def (I₁ I₂ : Set ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (γ₁ γ₂ : ℝ) :
    PropEndCase2 I₁ I₂ ψ₁ ψ₂ γ₁ γ₂ = (∃ l : ℝ, ∃ Q₁ Q₂ : Set ℝ,
      IsOpenInterval Q₁ ∧ Q₁ ⊂ I₁ ∧ γ₁ ∈ Q₁ ∧ eSup Q₁ = eSup I₁ ∧ IsOpenInterval Q₂ ∧ Q₂ ⊂ I₂ ∧
      γ₂ ∈ Q₂ ∧ eSup Q₂ = eSup I₂ ∧ (∀ x ∈ Q₁, ψ₁ x = l) ∧ (∀ y ∈ Q₂, ψ₂ y = l)) := rfl

@[simp, grind =]
theorem propEndCase2_iff {I₁ I₂ : Set ℝ} {ψ₁ ψ₂ : ℝ → ℝ} {γ₁ γ₂ : ℝ} :
    PropEndCase2 I₁ I₂ ψ₁ ψ₂ γ₁ γ₂ ↔ ∃ l : ℝ, ∃ Q₁ Q₂ : Set ℝ,
      IsOpenInterval Q₁ ∧ Q₁ ⊂ I₁ ∧ γ₁ ∈ Q₁ ∧ eSup Q₁ = eSup I₁ ∧ IsOpenInterval Q₂ ∧ Q₂ ⊂ I₂ ∧
      γ₂ ∈ Q₂ ∧ eSup Q₂ = eSup I₂ ∧ (∀ x ∈ Q₁, ψ₁ x = l) ∧ (∀ y ∈ Q₂, ψ₂ y = l) := Iff.rfl

/-- Global-constancy case of the endpoint dichotomy: `ψ₁` is constant on `I₁` or `ψ₂` on `I₂`. -/
def PropEndCase3 (I₁ I₂ : Set ℝ) (ψ₁ ψ₂ : ℝ → ℝ) : Prop := ConstOn ψ₁ I₁ ∨ ConstOn ψ₂ I₂

theorem propEndCase3_def (I₁ I₂ : Set ℝ) (ψ₁ ψ₂ : ℝ → ℝ) :
    PropEndCase3 I₁ I₂ ψ₁ ψ₂ = (ConstOn ψ₁ I₁ ∨ ConstOn ψ₂ I₂) := rfl

@[simp, grind =]
theorem propEndCase3_iff {I₁ I₂ : Set ℝ} {ψ₁ ψ₂ : ℝ → ℝ} :
    PropEndCase3 I₁ I₂ ψ₁ ψ₂ ↔ ConstOn ψ₁ I₁ ∨ ConstOn ψ₂ I₂ := Iff.rfl

/-- Strict left-end common-constancy case excluding `PropEndCase3`. -/
def PropEndCase1Strict (I₁ I₂ : Set ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (γ₁ γ₂ : ℝ) : Prop :=
  PropEndCase1 I₁ I₂ ψ₁ ψ₂ γ₁ γ₂ ∧ ¬ ConstOn ψ₁ I₁ ∧ ¬ ConstOn ψ₂ I₂

theorem propEndCase1Strict_def (I₁ I₂ : Set ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (γ₁ γ₂ : ℝ) :
    PropEndCase1Strict I₁ I₂ ψ₁ ψ₂ γ₁ γ₂ =
      (PropEndCase1 I₁ I₂ ψ₁ ψ₂ γ₁ γ₂ ∧ ¬ ConstOn ψ₁ I₁ ∧ ¬ ConstOn ψ₂ I₂) := rfl

@[simp, grind =]
theorem propEndCase1Strict_iff {I₁ I₂ : Set ℝ} {ψ₁ ψ₂ : ℝ → ℝ} {γ₁ γ₂ : ℝ} :
    PropEndCase1Strict I₁ I₂ ψ₁ ψ₂ γ₁ γ₂ ↔
      PropEndCase1 I₁ I₂ ψ₁ ψ₂ γ₁ γ₂ ∧ ¬ ConstOn ψ₁ I₁ ∧ ¬ ConstOn ψ₂ I₂ := Iff.rfl

/-- Strict right-end common-constancy case excluding `PropEndCase3`. -/
def PropEndCase2Strict (I₁ I₂ : Set ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (γ₁ γ₂ : ℝ) : Prop :=
  PropEndCase2 I₁ I₂ ψ₁ ψ₂ γ₁ γ₂ ∧ ¬ ConstOn ψ₁ I₁ ∧ ¬ ConstOn ψ₂ I₂

theorem propEndCase2Strict_def (I₁ I₂ : Set ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (γ₁ γ₂ : ℝ) :
    PropEndCase2Strict I₁ I₂ ψ₁ ψ₂ γ₁ γ₂ =
      (PropEndCase2 I₁ I₂ ψ₁ ψ₂ γ₁ γ₂ ∧ ¬ ConstOn ψ₁ I₁ ∧ ¬ ConstOn ψ₂ I₂) := rfl

@[simp, grind =]
theorem propEndCase2Strict_iff {I₁ I₂ : Set ℝ} {ψ₁ ψ₂ : ℝ → ℝ} {γ₁ γ₂ : ℝ} :
    PropEndCase2Strict I₁ I₂ ψ₁ ψ₂ γ₁ γ₂ ↔
      PropEndCase2 I₁ I₂ ψ₁ ψ₂ γ₁ γ₂ ∧ ¬ ConstOn ψ₁ I₁ ∧ ¬ ConstOn ψ₂ I₂ := Iff.rfl

/-! ### 4. Measurable Solution Classification Cases -/

/-- Almost-everywhere zero or common-constant case of the measurable classification. -/
def MeasurableCase1 (I₁ I₂ : Set ℝ) (φ ψ₁ ψ₂ : ℝ → ℝ) : Prop :=
  volume (suppOn φ (midpointSet I₁ I₂)) = 0 ∨
    ∃ l : ℝ, (∀ x ∈ I₁, ψ₁ x = l) ∧ (∀ y ∈ I₂, ψ₂ y = l)

theorem measurableCase1_def (I₁ I₂ : Set ℝ) (φ ψ₁ ψ₂ : ℝ → ℝ) :
    MeasurableCase1 I₁ I₂ φ ψ₁ ψ₂ = (volume (suppOn φ (midpointSet I₁ I₂)) = 0 ∨
      ∃ l : ℝ, (∀ x ∈ I₁, ψ₁ x = l) ∧ (∀ y ∈ I₂, ψ₂ y = l)) := rfl

@[simp, grind =]
theorem measurableCase1_iff {I₁ I₂ : Set ℝ} {φ ψ₁ ψ₂ : ℝ → ℝ} :
    MeasurableCase1 I₁ I₂ φ ψ₁ ψ₂ ↔ volume (suppOn φ (midpointSet I₁ I₂)) = 0 ∨
      ∃ l : ℝ, (∀ x ∈ I₁, ψ₁ x = l) ∧ (∀ y ∈ I₂, ψ₂ y = l) := Iff.rfl

/-- End-interval constancy case of the measurable classification. -/
def MeasurableCase2 (I₁ I₂ : Set ℝ) (φ ψ₁ ψ₂ : ℝ → ℝ) : Prop :=
  ∃ l ν : ℝ, ∃ a₁ b₁ a₂ b₂ : EReal,
    eInf I₁ ≤ a₁ ∧ a₁ ≤ b₁ ∧ b₁ ≤ eSup I₁ ∧ eInf I₂ ≤ a₂ ∧ a₂ ≤ b₂ ∧ b₂ ≤ eSup I₂ ∧
    let U₁ := eIoo (eInf I₁) a₁; let V₁ := eIoo b₁ (eSup I₁); let K₁ := I₁ \ (U₁ ∪ V₁)
    let U₂ := eIoo (eInf I₂) a₂; let V₂ := eIoo b₂ (eSup I₂); let K₂ := I₂ \ (U₂ ∪ V₂)
    U₁ ≠ I₁ ∧ V₁ ≠ I₁ ∧ U₂ ≠ I₂ ∧ V₂ ≠ I₂ ∧
    ((U₁.Nonempty ∧ U₂.Nonempty) ∨ (V₁.Nonempty ∧ V₂.Nonempty)) ∧
    (∀ x ∈ U₁, ∀ y ∈ U₂, ψ₁ x = l ∧ ψ₂ y = l) ∧
    (∀ x ∈ V₁, ∀ y ∈ V₂, ψ₁ x = ν ∧ ψ₂ y = ν) ∧
    K₁.Nonempty ∧ K₁.OrdConnected ∧ IsClosed ((Subtype.val : I₁ → ℝ) ⁻¹' K₁) ∧
    K₂.Nonempty ∧ K₂.OrdConnected ∧ IsClosed ((Subtype.val : I₂ → ℝ) ⁻¹' K₂) ∧
    volume ((midpointSet K₁ I₂ ∪ midpointSet I₁ K₂) ∩ suppOn φ (midpointSet I₁ I₂)) = 0

theorem measurableCase2_def (I₁ I₂ : Set ℝ) (φ ψ₁ ψ₂ : ℝ → ℝ) :
    MeasurableCase2 I₁ I₂ φ ψ₁ ψ₂ = (∃ l ν : ℝ, ∃ a₁ b₁ a₂ b₂ : EReal,
      eInf I₁ ≤ a₁ ∧ a₁ ≤ b₁ ∧ b₁ ≤ eSup I₁ ∧ eInf I₂ ≤ a₂ ∧ a₂ ≤ b₂ ∧ b₂ ≤ eSup I₂ ∧
      let U₁ := eIoo (eInf I₁) a₁; let V₁ := eIoo b₁ (eSup I₁); let K₁ := I₁ \ (U₁ ∪ V₁)
      let U₂ := eIoo (eInf I₂) a₂; let V₂ := eIoo b₂ (eSup I₂); let K₂ := I₂ \ (U₂ ∪ V₂)
      U₁ ≠ I₁ ∧ V₁ ≠ I₁ ∧ U₂ ≠ I₂ ∧ V₂ ≠ I₂ ∧
      ((U₁.Nonempty ∧ U₂.Nonempty) ∨ (V₁.Nonempty ∧ V₂.Nonempty)) ∧
      (∀ x ∈ U₁, ∀ y ∈ U₂, ψ₁ x = l ∧ ψ₂ y = l) ∧
      (∀ x ∈ V₁, ∀ y ∈ V₂, ψ₁ x = ν ∧ ψ₂ y = ν) ∧
      K₁.Nonempty ∧ K₁.OrdConnected ∧ IsClosed ((Subtype.val : I₁ → ℝ) ⁻¹' K₁) ∧
      K₂.Nonempty ∧ K₂.OrdConnected ∧ IsClosed ((Subtype.val : I₂ → ℝ) ⁻¹' K₂) ∧
      volume ((midpointSet K₁ I₂ ∪ midpointSet I₁ K₂) ∩ suppOn φ (midpointSet I₁ I₂)) = 0) := rfl

@[simp, grind =]
theorem measurableCase2_iff {I₁ I₂ : Set ℝ} {φ ψ₁ ψ₂ : ℝ → ℝ} :
    MeasurableCase2 I₁ I₂ φ ψ₁ ψ₂ ↔ ∃ l ν : ℝ, ∃ a₁ b₁ a₂ b₂ : EReal,
      eInf I₁ ≤ a₁ ∧ a₁ ≤ b₁ ∧ b₁ ≤ eSup I₁ ∧ eInf I₂ ≤ a₂ ∧ a₂ ≤ b₂ ∧ b₂ ≤ eSup I₂ ∧
      let U₁ := eIoo (eInf I₁) a₁; let V₁ := eIoo b₁ (eSup I₁); let K₁ := I₁ \ (U₁ ∪ V₁)
      let U₂ := eIoo (eInf I₂) a₂; let V₂ := eIoo b₂ (eSup I₂); let K₂ := I₂ \ (U₂ ∪ V₂)
      U₁ ≠ I₁ ∧ V₁ ≠ I₁ ∧ U₂ ≠ I₂ ∧ V₂ ≠ I₂ ∧
      ((U₁.Nonempty ∧ U₂.Nonempty) ∨ (V₁.Nonempty ∧ V₂.Nonempty)) ∧
      (∀ x ∈ U₁, ∀ y ∈ U₂, ψ₁ x = l ∧ ψ₂ y = l) ∧
      (∀ x ∈ V₁, ∀ y ∈ V₂, ψ₁ x = ν ∧ ψ₂ y = ν) ∧
      K₁.Nonempty ∧ K₁.OrdConnected ∧ IsClosed ((Subtype.val : I₁ → ℝ) ⁻¹' K₁) ∧
      K₂.Nonempty ∧ K₂.OrdConnected ∧ IsClosed ((Subtype.val : I₂ → ℝ) ⁻¹' K₂) ∧
      volume ((midpointSet K₁ I₂ ∪ midpointSet I₁ K₂) ∩ suppOn φ (midpointSet I₁ I₂)) = 0 :=
  Iff.rfl

/-- Asymmetric third-case predicate: `ψ_j = l` on `I_j`, `ψ_i = l` on a proper countable
pairwise-disjoint union `⋃₀ 𝒰` of open subintervals of `I_i`, and `φ = 0` on
`midpointSet (I_i \ ⋃₀ 𝒰) I_j`. -/
def Case3On (I_i I_j : Set ℝ) (φ ψ_i ψ_j : ℝ → ℝ) : Prop :=
  ∃ l : ℝ, (∀ z ∈ I_j, ψ_j z = l) ∧ ∃ 𝒰 : Set (Set ℝ), 𝒰.Countable ∧ 𝒰.Pairwise Disjoint ∧
    (∀ U ∈ 𝒰, IsOpenInterval U ∧ U ⊂ I_i) ∧ ⋃₀ 𝒰 ≠ I_i ∧ (∀ z ∈ ⋃₀ 𝒰, ψ_i z = l) ∧
    ∀ t ∈ midpointSet (I_i \ ⋃₀ 𝒰) I_j, φ t = 0

theorem case3On_def (I_i I_j : Set ℝ) (φ ψ_i ψ_j : ℝ → ℝ) :
    Case3On I_i I_j φ ψ_i ψ_j = (∃ l : ℝ, (∀ z ∈ I_j, ψ_j z = l) ∧
      ∃ 𝒰 : Set (Set ℝ), 𝒰.Countable ∧ 𝒰.Pairwise Disjoint ∧
        (∀ U ∈ 𝒰, IsOpenInterval U ∧ U ⊂ I_i) ∧ ⋃₀ 𝒰 ≠ I_i ∧ (∀ z ∈ ⋃₀ 𝒰, ψ_i z = l) ∧
        ∀ t ∈ midpointSet (I_i \ ⋃₀ 𝒰) I_j, φ t = 0) := rfl

@[simp, grind =]
theorem case3On_iff {I_i I_j : Set ℝ} {φ ψ_i ψ_j : ℝ → ℝ} :
    Case3On I_i I_j φ ψ_i ψ_j ↔ ∃ l : ℝ, (∀ z ∈ I_j, ψ_j z = l) ∧
      ∃ 𝒰 : Set (Set ℝ), 𝒰.Countable ∧ 𝒰.Pairwise Disjoint ∧
        (∀ U ∈ 𝒰, IsOpenInterval U ∧ U ⊂ I_i) ∧ ⋃₀ 𝒰 ≠ I_i ∧ (∀ z ∈ ⋃₀ 𝒰, ψ_i z = l) ∧
        ∀ t ∈ midpointSet (I_i \ ⋃₀ 𝒰) I_j, φ t = 0 := Iff.rfl

/-- Indexed-family variant of `Case3On` over `Fin N` (`0 < N`) or `ℕ`. -/
def Case3OnIndexed (I_i I_j : Set ℝ) (φ ψ_i ψ_j : ℝ → ℝ) : Prop :=
  ∃ l : ℝ, (∀ z ∈ I_j, ψ_j z = l) ∧
    ((∃ N : ℕ, 0 < N ∧ ∃ U : Fin N → Set ℝ, Pairwise (Disjoint on U) ∧
        (∀ k, IsOpenInterval (U k) ∧ U k ⊂ I_i) ∧ ⋃ k, U k ≠ I_i ∧
        (∀ z ∈ ⋃ k, U k, ψ_i z = l) ∧ ∀ t ∈ midpointSet (I_i \ ⋃ k, U k) I_j, φ t = 0) ∨
      (∃ U : ℕ → Set ℝ, Pairwise (Disjoint on U) ∧ (∀ k, IsOpenInterval (U k) ∧ U k ⊂ I_i) ∧
        ⋃ k, U k ≠ I_i ∧ (∀ z ∈ ⋃ k, U k, ψ_i z = l) ∧
        ∀ t ∈ midpointSet (I_i \ ⋃ k, U k) I_j, φ t = 0))

theorem case3OnIndexed_def (I_i I_j : Set ℝ) (φ ψ_i ψ_j : ℝ → ℝ) :
    Case3OnIndexed I_i I_j φ ψ_i ψ_j = (∃ l : ℝ, (∀ z ∈ I_j, ψ_j z = l) ∧
      ((∃ N : ℕ, 0 < N ∧ ∃ U : Fin N → Set ℝ, Pairwise (Disjoint on U) ∧
          (∀ k, IsOpenInterval (U k) ∧ U k ⊂ I_i) ∧ ⋃ k, U k ≠ I_i ∧
          (∀ z ∈ ⋃ k, U k, ψ_i z = l) ∧ ∀ t ∈ midpointSet (I_i \ ⋃ k, U k) I_j, φ t = 0) ∨
        (∃ U : ℕ → Set ℝ, Pairwise (Disjoint on U) ∧ (∀ k, IsOpenInterval (U k) ∧ U k ⊂ I_i) ∧
          ⋃ k, U k ≠ I_i ∧ (∀ z ∈ ⋃ k, U k, ψ_i z = l) ∧
          ∀ t ∈ midpointSet (I_i \ ⋃ k, U k) I_j, φ t = 0))) := rfl

@[simp, grind =]
theorem case3OnIndexed_iff {I_i I_j : Set ℝ} {φ ψ_i ψ_j : ℝ → ℝ} :
    Case3OnIndexed I_i I_j φ ψ_i ψ_j ↔ ∃ l : ℝ, (∀ z ∈ I_j, ψ_j z = l) ∧
      ((∃ N : ℕ, 0 < N ∧ ∃ U : Fin N → Set ℝ, Pairwise (Disjoint on U) ∧
          (∀ k, IsOpenInterval (U k) ∧ U k ⊂ I_i) ∧ ⋃ k, U k ≠ I_i ∧
          (∀ z ∈ ⋃ k, U k, ψ_i z = l) ∧ ∀ t ∈ midpointSet (I_i \ ⋃ k, U k) I_j, φ t = 0) ∨
        (∃ U : ℕ → Set ℝ, Pairwise (Disjoint on U) ∧ (∀ k, IsOpenInterval (U k) ∧ U k ⊂ I_i) ∧
          ⋃ k, U k ≠ I_i ∧ (∀ z ∈ ⋃ k, U k, ψ_i z = l) ∧
          ∀ t ∈ midpointSet (I_i \ ⋃ k, U k) I_j, φ t = 0)) := Iff.rfl

private lemma case3On_of_indexed_fam {ι : Type*} {I_i I_j : Set ℝ} {φ ψ_i ψ_j : ℝ → ℝ} {l : ℝ}
    (hψj : ∀ z ∈ I_j, ψ_j z = l) {U : ι → Set ℝ} (hdisj : Pairwise (Disjoint on U))
    (hsub : ∀ k, IsOpenInterval (U k) ∧ U k ⊂ I_i) (hne : ⋃ k, U k ≠ I_i)
    (hψi : ∀ z ∈ ⋃ k, U k, ψ_i z = l) (hφ : ∀ t ∈ midpointSet (I_i \ ⋃ k, U k) I_j, φ t = 0)
    [Countable ι] : Case3On I_i I_j φ ψ_i ψ_j := by
  refine ⟨l, hψj, Set.range U, Set.countable_range U, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab; exact hdisj (fun heq ↦ hab (congrArg U heq))
  · rintro _ ⟨k, rfl⟩; exact hsub k
  · simpa only [Set.sUnion_range] using hne
  · simpa only [Set.sUnion_range] using hψi
  · simpa only [Set.sUnion_range] using hφ

/-- Converting an indexed `Case3OnIndexed` family into `Case3On`. -/
theorem Case3OnIndexed.to_case3On {I_i I_j : Set ℝ} {φ ψ_i ψ_j : ℝ → ℝ}
    (h : Case3OnIndexed I_i I_j φ ψ_i ψ_j) : Case3On I_i I_j φ ψ_i ψ_j := by
  rcases h with ⟨l, hψj, ⟨_, _, _, d, s, n, ψ, p⟩ | ⟨_, d, s, n, ψ, p⟩⟩ <;>
    exact case3On_of_indexed_fam hψj d s n ψ p

private lemma indexed_props_of_equiv {ι : Type*} {I_i I_j : Set ℝ} {φ ψ_i : ℝ → ℝ} {l : ℝ}
    {𝒰 : Set (Set ℝ)} (e : ι ≃ 𝒰) (hdisj : 𝒰.Pairwise Disjoint)
    (hsub : ∀ U ∈ 𝒰, IsOpenInterval U ∧ U ⊂ I_i) (hne : ⋃₀ 𝒰 ≠ I_i)
    (hψi : ∀ z ∈ ⋃₀ 𝒰, ψ_i z = l) (hφ : ∀ t ∈ midpointSet (I_i \ ⋃₀ 𝒰) I_j, φ t = 0) :
    Pairwise (Disjoint on fun k ↦ (e k : Set ℝ)) ∧
      (∀ k, IsOpenInterval (e k : Set ℝ) ∧ (e k : Set ℝ) ⊂ I_i) ∧
      ⋃ k, (e k : Set ℝ) ≠ I_i ∧ (∀ z ∈ ⋃ k, (e k : Set ℝ), ψ_i z = l) ∧
      ∀ t ∈ midpointSet (I_i \ ⋃ k, (e k : Set ℝ)) I_j, φ t = 0 := by
  have hunion : ⋃ k, (e k : Set ℝ) = ⋃₀ 𝒰 := by
    ext z; simp only [Set.mem_iUnion, Set.mem_sUnion]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨(e k : Set ℝ), (e k).2, hk⟩,
      fun ⟨U, hU, hzU⟩ ↦ ⟨e.symm ⟨U, hU⟩, by simpa using hzU⟩⟩
  refine ⟨fun a b hab ↦ hdisj (e a).2 (e b).2 (fun heq ↦ hab (e.injective (Subtype.ext heq))),
    fun k ↦ hsub _ (e k).2, hunion ▸ hne, hunion ▸ hψi, hunion ▸ hφ⟩

/-- Converting a nonempty countable collection `𝒰` satisfying `Case3On` into `Case3OnIndexed`. -/
theorem case3OnIndexed_of_nonempty {I_i I_j : Set ℝ} {φ ψ_i ψ_j : ℝ → ℝ} {l : ℝ}
    (hψj : ∀ z ∈ I_j, ψ_j z = l) {𝒰 : Set (Set ℝ)} (h𝒰_ne : 𝒰.Nonempty) (hcnt : 𝒰.Countable)
    (hdisj : 𝒰.Pairwise Disjoint) (hsub : ∀ U ∈ 𝒰, IsOpenInterval U ∧ U ⊂ I_i)
    (hne : ⋃₀ 𝒰 ≠ I_i) (hψi : ∀ z ∈ ⋃₀ 𝒰, ψ_i z = l)
    (hφ : ∀ t ∈ midpointSet (I_i \ ⋃₀ 𝒰) I_j, φ t = 0) :
    Case3OnIndexed I_i I_j φ ψ_i ψ_j := by
  refine ⟨l, hψj, ?_⟩
  by_cases hfin : 𝒰.Finite
  · let s : Finset (Set ℝ) := hfin.toFinset
    let e : Fin s.card ≃ 𝒰 :=
      s.equivFin.symm.trans (Equiv.subtypeEquivRight (fun _ ↦ hfin.mem_toFinset))
    have hpos : 0 < s.card := by
      obtain ⟨U, hU⟩ := h𝒰_ne; exact Finset.card_pos.mpr ⟨U, hfin.mem_toFinset.mpr hU⟩
    exact Or.inl ⟨s.card, hpos, fun k ↦ (e k : Set ℝ),
      indexed_props_of_equiv e hdisj hsub hne hψi hφ⟩
  · obtain ⟨d⟩ := Set.countable_infinite_iff_nonempty_denumerable.mp ⟨hcnt, hfin⟩
    exact Or.inr ⟨fun k ↦ (d.eqv.symm k : Set ℝ),
      indexed_props_of_equiv d.eqv.symm hdisj hsub hne hψi hφ⟩

/-- Converting `Case3On` into `Case3OnIndexed` when `φ` is nonzero at some midpoint. -/
theorem Case3On.to_indexed {I_i I_j : Set ℝ} {φ ψ_i ψ_j : ℝ → ℝ}
    (h : Case3On I_i I_j φ ψ_i ψ_j) (hφ_ne : ∃ t ∈ midpointSet I_i I_j, φ t ≠ 0) :
    Case3OnIndexed I_i I_j φ ψ_i ψ_j := by
  rcases h with ⟨l, hψj, 𝒰, hcnt, hdisj, hsub, hne, hψi, hφ⟩
  have h𝒰_ne : 𝒰.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty; subst hempty
    rw [Set.sUnion_empty, Set.sdiff_empty] at hφ
    obtain ⟨t, ht, hne0⟩ := hφ_ne; exact hne0 (hφ t ht)
  exact case3OnIndexed_of_nonempty hψj h𝒰_ne hcnt hdisj hsub hne hψi hφ

/-- One-sided constant-and-open-intervals third case of the measurable classification. -/
def MeasurableCase3 (I₁ I₂ : Set ℝ) (φ ψ₁ ψ₂ : ℝ → ℝ) : Prop :=
  Case3On I₂ I₁ φ ψ₂ ψ₁ ∨ Case3On I₁ I₂ φ ψ₁ ψ₂

theorem measurableCase3_def (I₁ I₂ : Set ℝ) (φ ψ₁ ψ₂ : ℝ → ℝ) :
    MeasurableCase3 I₁ I₂ φ ψ₁ ψ₂ = (Case3On I₂ I₁ φ ψ₂ ψ₁ ∨ Case3On I₁ I₂ φ ψ₁ ψ₂) := rfl

@[simp, grind =]
theorem measurableCase3_iff {I₁ I₂ : Set ℝ} {φ ψ₁ ψ₂ : ℝ → ℝ} :
    MeasurableCase3 I₁ I₂ φ ψ₁ ψ₂ ↔ Case3On I₂ I₁ φ ψ₂ ψ₁ ∨ Case3On I₁ I₂ φ ψ₁ ψ₂ := Iff.rfl

/-- Strict non-overlapping end-interval constancy case of the measurable classification. -/
def MeasurableCase2Strict (I₁ I₂ : Set ℝ) (φ ψ₁ ψ₂ : ℝ → ℝ) : Prop :=
  MeasurableCase2 I₁ I₂ φ ψ₁ ψ₂ ∧
    0 < volume (suppOn φ (midpointSet I₁ I₂)) ∧ ¬ ConstOn ψ₁ I₁ ∧ ¬ ConstOn ψ₂ I₂

theorem measurableCase2Strict_def (I₁ I₂ : Set ℝ) (φ ψ₁ ψ₂ : ℝ → ℝ) :
    MeasurableCase2Strict I₁ I₂ φ ψ₁ ψ₂ = (MeasurableCase2 I₁ I₂ φ ψ₁ ψ₂ ∧
      0 < volume (suppOn φ (midpointSet I₁ I₂)) ∧ ¬ ConstOn ψ₁ I₁ ∧ ¬ ConstOn ψ₂ I₂) := rfl

@[simp, grind =]
theorem measurableCase2Strict_iff {I₁ I₂ : Set ℝ} {φ ψ₁ ψ₂ : ℝ → ℝ} :
    MeasurableCase2Strict I₁ I₂ φ ψ₁ ψ₂ ↔ MeasurableCase2 I₁ I₂ φ ψ₁ ψ₂ ∧
      0 < volume (suppOn φ (midpointSet I₁ I₂)) ∧ ¬ ConstOn ψ₁ I₁ ∧ ¬ ConstOn ψ₂ I₂ := Iff.rfl

/-- Strict asymmetric third-case predicate with positive support measure and non-constancy. -/
def Case3OnStrict (I_i I_j : Set ℝ) (φ ψ_i ψ_j : ℝ → ℝ) : Prop :=
  Case3On I_i I_j φ ψ_i ψ_j ∧
    0 < volume (suppOn φ (midpointSet I_i I_j)) ∧ ¬ ConstOn ψ_i I_i

theorem case3OnStrict_def (I_i I_j : Set ℝ) (φ ψ_i ψ_j : ℝ → ℝ) :
    Case3OnStrict I_i I_j φ ψ_i ψ_j = (Case3On I_i I_j φ ψ_i ψ_j ∧
      0 < volume (suppOn φ (midpointSet I_i I_j)) ∧ ¬ ConstOn ψ_i I_i) := rfl

@[simp, grind =]
theorem case3OnStrict_iff {I_i I_j : Set ℝ} {φ ψ_i ψ_j : ℝ → ℝ} :
    Case3OnStrict I_i I_j φ ψ_i ψ_j ↔ Case3On I_i I_j φ ψ_i ψ_j ∧
      0 < volume (suppOn φ (midpointSet I_i I_j)) ∧ ¬ ConstOn ψ_i I_i := Iff.rfl

/-- Strict non-overlapping third case of the measurable classification. -/
def MeasurableCase3Strict (I₁ I₂ : Set ℝ) (φ ψ₁ ψ₂ : ℝ → ℝ) : Prop :=
  Case3OnStrict I₂ I₁ φ ψ₂ ψ₁ ∨ Case3OnStrict I₁ I₂ φ ψ₁ ψ₂

theorem measurableCase3Strict_def (I₁ I₂ : Set ℝ) (φ ψ₁ ψ₂ : ℝ → ℝ) :
    MeasurableCase3Strict I₁ I₂ φ ψ₁ ψ₂ =
      (Case3OnStrict I₂ I₁ φ ψ₂ ψ₁ ∨ Case3OnStrict I₁ I₂ φ ψ₁ ψ₂) := rfl

@[simp, grind =]
theorem measurableCase3Strict_iff {I₁ I₂ : Set ℝ} {φ ψ₁ ψ₂ : ℝ → ℝ} :
    MeasurableCase3Strict I₁ I₂ φ ψ₁ ψ₂ ↔
      Case3OnStrict I₂ I₁ φ ψ₂ ψ₁ ∨ Case3OnStrict I₁ I₂ φ ψ₁ ψ₂ := Iff.rfl

/-- Strict indexed asymmetric third-case predicate with positive support measure and
non-constancy. -/
def Case3OnIndexedStrict (I_i I_j : Set ℝ) (φ ψ_i ψ_j : ℝ → ℝ) : Prop :=
  Case3OnIndexed I_i I_j φ ψ_i ψ_j ∧
    0 < volume (suppOn φ (midpointSet I_i I_j)) ∧ ¬ ConstOn ψ_i I_i

theorem case3OnIndexedStrict_def (I_i I_j : Set ℝ) (φ ψ_i ψ_j : ℝ → ℝ) :
    Case3OnIndexedStrict I_i I_j φ ψ_i ψ_j = (Case3OnIndexed I_i I_j φ ψ_i ψ_j ∧
      0 < volume (suppOn φ (midpointSet I_i I_j)) ∧ ¬ ConstOn ψ_i I_i) := rfl

@[simp, grind =]
theorem case3OnIndexedStrict_iff {I_i I_j : Set ℝ} {φ ψ_i ψ_j : ℝ → ℝ} :
    Case3OnIndexedStrict I_i I_j φ ψ_i ψ_j ↔ Case3OnIndexed I_i I_j φ ψ_i ψ_j ∧
      0 < volume (suppOn φ (midpointSet I_i I_j)) ∧ ¬ ConstOn ψ_i I_i := Iff.rfl

/-- Strict indexed third case of the measurable classification. -/
def MeasurableCase3IndexedStrict (I₁ I₂ : Set ℝ) (φ ψ₁ ψ₂ : ℝ → ℝ) : Prop :=
  Case3OnIndexedStrict I₂ I₁ φ ψ₂ ψ₁ ∨ Case3OnIndexedStrict I₁ I₂ φ ψ₁ ψ₂

theorem measurableCase3IndexedStrict_def (I₁ I₂ : Set ℝ) (φ ψ₁ ψ₂ : ℝ → ℝ) :
    MeasurableCase3IndexedStrict I₁ I₂ φ ψ₁ ψ₂ =
      (Case3OnIndexedStrict I₂ I₁ φ ψ₂ ψ₁ ∨ Case3OnIndexedStrict I₁ I₂ φ ψ₁ ψ₂) := rfl

@[simp, grind =]
theorem measurableCase3IndexedStrict_iff {I₁ I₂ : Set ℝ} {φ ψ₁ ψ₂ : ℝ → ℝ} :
    MeasurableCase3IndexedStrict I₁ I₂ φ ψ₁ ψ₂ ↔
      Case3OnIndexedStrict I₂ I₁ φ ψ₂ ψ₁ ∨ Case3OnIndexedStrict I₁ I₂ φ ψ₁ ψ₂ := Iff.rfl

/-! ### 5. Derivative Solution Classification Cases -/

/-- Pointwise-zero or common-constant case of the derivative characterization. -/
def DerivCase1 (I₁ I₂ : Set ℝ) (φ ψ₁ ψ₂ : ℝ → ℝ) : Prop :=
  (∀ u ∈ midpointSet I₁ I₂, φ u = 0) ∨ ∃ l : ℝ, (∀ x ∈ I₁, ψ₁ x = l) ∧ (∀ y ∈ I₂, ψ₂ y = l)

theorem derivCase1_def (I₁ I₂ : Set ℝ) (φ ψ₁ ψ₂ : ℝ → ℝ) :
    DerivCase1 I₁ I₂ φ ψ₁ ψ₂ = ((∀ u ∈ midpointSet I₁ I₂, φ u = 0) ∨
      ∃ l : ℝ, (∀ x ∈ I₁, ψ₁ x = l) ∧ (∀ y ∈ I₂, ψ₂ y = l)) := rfl

@[simp, grind =]
theorem derivCase1_iff {I₁ I₂ : Set ℝ} {φ ψ₁ ψ₂ : ℝ → ℝ} :
    DerivCase1 I₁ I₂ φ ψ₁ ψ₂ ↔ (∀ u ∈ midpointSet I₁ I₂, φ u = 0) ∨
      ∃ l : ℝ, (∀ x ∈ I₁, ψ₁ x = l) ∧ (∀ y ∈ I₂, ψ₂ y = l) := Iff.rfl

/-- `DerivCase1` implies `MeasurableCase1`. -/
theorem DerivCase1.to_measurableCase1 {I₁ I₂ : Set ℝ} {φ ψ₁ ψ₂ : ℝ → ℝ}
    (h : DerivCase1 I₁ I₂ φ ψ₁ ψ₂) : MeasurableCase1 I₁ I₂ φ ψ₁ ψ₂ := by
  rcases h with hφ | ⟨l, h₁, h₂⟩
  · left
    have hempty : suppOn φ (midpointSet I₁ I₂) = ∅ := by
      ext u; simp only [mem_suppOn, Set.mem_empty_iff_false, iff_false, not_and, not_not]
      exact hφ u
    rw [hempty, measure_empty]
  · exact Or.inr ⟨l, h₁, h₂⟩

/-- End-interval constancy case of the derivative characterization. -/
def DerivCase2 (I₁ I₂ : Set ℝ) (φ ψ₁ ψ₂ : ℝ → ℝ) : Prop :=
  ∃ l ν : ℝ, ∃ a₁ b₁ a₂ b₂ : EReal,
    eInf I₁ ≤ a₁ ∧ a₁ ≤ b₁ ∧ b₁ ≤ eSup I₁ ∧ eInf I₂ ≤ a₂ ∧ a₂ ≤ b₂ ∧ b₂ ≤ eSup I₂ ∧
    let U₁ := eIoo (eInf I₁) a₁; let V₁ := eIoo b₁ (eSup I₁); let K₁ := I₁ \ (U₁ ∪ V₁)
    let U₂ := eIoo (eInf I₂) a₂; let V₂ := eIoo b₂ (eSup I₂); let K₂ := I₂ \ (U₂ ∪ V₂)
    U₁ ≠ I₁ ∧ V₁ ≠ I₁ ∧ U₂ ≠ I₂ ∧ V₂ ≠ I₂ ∧
    ((U₁.Nonempty ∧ U₂.Nonempty) ∨ (V₁.Nonempty ∧ V₂.Nonempty)) ∧
    (∀ x ∈ U₁, ∀ y ∈ U₂, ψ₁ x = l ∧ ψ₂ y = l) ∧
    (∀ x ∈ V₁, ∀ y ∈ V₂, ψ₁ x = ν ∧ ψ₂ y = ν) ∧
    K₁.Nonempty ∧ K₁.OrdConnected ∧ IsClosed ((Subtype.val : I₁ → ℝ) ⁻¹' K₁) ∧
    K₂.Nonempty ∧ K₂.OrdConnected ∧ IsClosed ((Subtype.val : I₂ → ℝ) ⁻¹' K₂) ∧
    ∀ u ∈ midpointSet K₁ I₂ ∪ midpointSet I₁ K₂, φ u = 0

theorem derivCase2_def (I₁ I₂ : Set ℝ) (φ ψ₁ ψ₂ : ℝ → ℝ) :
    DerivCase2 I₁ I₂ φ ψ₁ ψ₂ = (∃ l ν : ℝ, ∃ a₁ b₁ a₂ b₂ : EReal,
      eInf I₁ ≤ a₁ ∧ a₁ ≤ b₁ ∧ b₁ ≤ eSup I₁ ∧ eInf I₂ ≤ a₂ ∧ a₂ ≤ b₂ ∧ b₂ ≤ eSup I₂ ∧
      let U₁ := eIoo (eInf I₁) a₁; let V₁ := eIoo b₁ (eSup I₁); let K₁ := I₁ \ (U₁ ∪ V₁)
      let U₂ := eIoo (eInf I₂) a₂; let V₂ := eIoo b₂ (eSup I₂); let K₂ := I₂ \ (U₂ ∪ V₂)
      U₁ ≠ I₁ ∧ V₁ ≠ I₁ ∧ U₂ ≠ I₂ ∧ V₂ ≠ I₂ ∧
      ((U₁.Nonempty ∧ U₂.Nonempty) ∨ (V₁.Nonempty ∧ V₂.Nonempty)) ∧
      (∀ x ∈ U₁, ∀ y ∈ U₂, ψ₁ x = l ∧ ψ₂ y = l) ∧
      (∀ x ∈ V₁, ∀ y ∈ V₂, ψ₁ x = ν ∧ ψ₂ y = ν) ∧
      K₁.Nonempty ∧ K₁.OrdConnected ∧ IsClosed ((Subtype.val : I₁ → ℝ) ⁻¹' K₁) ∧
      K₂.Nonempty ∧ K₂.OrdConnected ∧ IsClosed ((Subtype.val : I₂ → ℝ) ⁻¹' K₂) ∧
      ∀ u ∈ midpointSet K₁ I₂ ∪ midpointSet I₁ K₂, φ u = 0) := rfl

@[simp, grind =]
theorem derivCase2_iff {I₁ I₂ : Set ℝ} {φ ψ₁ ψ₂ : ℝ → ℝ} :
    DerivCase2 I₁ I₂ φ ψ₁ ψ₂ ↔ ∃ l ν : ℝ, ∃ a₁ b₁ a₂ b₂ : EReal,
      eInf I₁ ≤ a₁ ∧ a₁ ≤ b₁ ∧ b₁ ≤ eSup I₁ ∧ eInf I₂ ≤ a₂ ∧ a₂ ≤ b₂ ∧ b₂ ≤ eSup I₂ ∧
      let U₁ := eIoo (eInf I₁) a₁; let V₁ := eIoo b₁ (eSup I₁); let K₁ := I₁ \ (U₁ ∪ V₁)
      let U₂ := eIoo (eInf I₂) a₂; let V₂ := eIoo b₂ (eSup I₂); let K₂ := I₂ \ (U₂ ∪ V₂)
      U₁ ≠ I₁ ∧ V₁ ≠ I₁ ∧ U₂ ≠ I₂ ∧ V₂ ≠ I₂ ∧
      ((U₁.Nonempty ∧ U₂.Nonempty) ∨ (V₁.Nonempty ∧ V₂.Nonempty)) ∧
      (∀ x ∈ U₁, ∀ y ∈ U₂, ψ₁ x = l ∧ ψ₂ y = l) ∧
      (∀ x ∈ V₁, ∀ y ∈ V₂, ψ₁ x = ν ∧ ψ₂ y = ν) ∧
      K₁.Nonempty ∧ K₁.OrdConnected ∧ IsClosed ((Subtype.val : I₁ → ℝ) ⁻¹' K₁) ∧
      K₂.Nonempty ∧ K₂.OrdConnected ∧ IsClosed ((Subtype.val : I₂ → ℝ) ⁻¹' K₂) ∧
      ∀ u ∈ midpointSet K₁ I₂ ∪ midpointSet I₁ K₂, φ u = 0 := Iff.rfl

/-- `DerivCase2` implies `MeasurableCase2`. -/
theorem DerivCase2.to_measurableCase2 {I₁ I₂ : Set ℝ} {φ ψ₁ ψ₂ : ℝ → ℝ}
    (h : DerivCase2 I₁ I₂ φ ψ₁ ψ₂) : MeasurableCase2 I₁ I₂ φ ψ₁ ψ₂ := by
  rcases h with ⟨l, ν, a₁, b₁, a₂, b₂, ha₁, hab₁, hb₁, ha₂, hab₂, hb₂,
    hU₁ne, hV₁ne, hU₂ne, hV₂ne, hne, hψU, hψV,
    hK₁ne, hK₁ord, hK₁cl, hK₂ne, hK₂ord, hK₂cl, hφ0⟩
  refine ⟨l, ν, a₁, b₁, a₂, b₂, ha₁, hab₁, hb₁, ha₂, hab₂, hb₂,
    hU₁ne, hV₁ne, hU₂ne, hV₂ne, hne, hψU, hψV,
    hK₁ne, hK₁ord, hK₁cl, hK₂ne, hK₂ord, hK₂cl, ?_⟩
  have hempty : (midpointSet (I₁ \ (eIoo (eInf I₁) a₁ ∪ eIoo b₁ (eSup I₁))) I₂ ∪
      midpointSet I₁ (I₂ \ (eIoo (eInf I₂) a₂ ∪ eIoo b₂ (eSup I₂)))) ∩
      suppOn φ (midpointSet I₁ I₂) = ∅ := by
    ext u; simp only [Set.mem_inter_iff, mem_suppOn, Set.mem_empty_iff_false, iff_false, not_and,
      not_not]
    exact fun hu _ ↦ hφ0 u hu
  rw [hempty, measure_empty]

/-- One-sided constant-and-open-intervals third case of the derivative characterization. -/
def DerivCase3 (I₁ I₂ : Set ℝ) (φ ψ₁ ψ₂ : ℝ → ℝ) : Prop := MeasurableCase3 I₁ I₂ φ ψ₁ ψ₂

theorem derivCase3_def (I₁ I₂ : Set ℝ) (φ ψ₁ ψ₂ : ℝ → ℝ) :
    DerivCase3 I₁ I₂ φ ψ₁ ψ₂ = MeasurableCase3 I₁ I₂ φ ψ₁ ψ₂ := rfl

@[simp, grind =]
theorem derivCase3_iff {I₁ I₂ : Set ℝ} {φ ψ₁ ψ₂ : ℝ → ℝ} :
    DerivCase3 I₁ I₂ φ ψ₁ ψ₂ ↔ MeasurableCase3 I₁ I₂ φ ψ₁ ψ₂ := Iff.rfl

/-- Strict non-overlapping end-interval constancy case for derivatives. -/
def DerivCase2Strict (I₁ I₂ : Set ℝ) (φ ψ₁ ψ₂ : ℝ → ℝ) : Prop :=
  DerivCase2 I₁ I₂ φ ψ₁ ψ₂ ∧
    (∃ u ∈ midpointSet I₁ I₂, φ u ≠ 0) ∧ ¬ ConstOn ψ₁ I₁ ∧ ¬ ConstOn ψ₂ I₂

theorem derivCase2Strict_def (I₁ I₂ : Set ℝ) (φ ψ₁ ψ₂ : ℝ → ℝ) :
    DerivCase2Strict I₁ I₂ φ ψ₁ ψ₂ = (DerivCase2 I₁ I₂ φ ψ₁ ψ₂ ∧
      (∃ u ∈ midpointSet I₁ I₂, φ u ≠ 0) ∧ ¬ ConstOn ψ₁ I₁ ∧ ¬ ConstOn ψ₂ I₂) := rfl

@[simp, grind =]
theorem derivCase2Strict_iff {I₁ I₂ : Set ℝ} {φ ψ₁ ψ₂ : ℝ → ℝ} :
    DerivCase2Strict I₁ I₂ φ ψ₁ ψ₂ ↔ DerivCase2 I₁ I₂ φ ψ₁ ψ₂ ∧
      (∃ u ∈ midpointSet I₁ I₂, φ u ≠ 0) ∧ ¬ ConstOn ψ₁ I₁ ∧ ¬ ConstOn ψ₂ I₂ := Iff.rfl

/-- Strict non-overlapping third case for derivatives. -/
def DerivCase3Strict (I₁ I₂ : Set ℝ) (φ ψ₁ ψ₂ : ℝ → ℝ) : Prop :=
  ((Case3On I₂ I₁ φ ψ₂ ψ₁ ∧ ¬ ConstOn ψ₂ I₂) ∨ (Case3On I₁ I₂ φ ψ₁ ψ₂ ∧ ¬ ConstOn ψ₁ I₁)) ∧
    (∃ u ∈ midpointSet I₁ I₂, φ u ≠ 0)

theorem derivCase3Strict_def (I₁ I₂ : Set ℝ) (φ ψ₁ ψ₂ : ℝ → ℝ) :
    DerivCase3Strict I₁ I₂ φ ψ₁ ψ₂ = (((Case3On I₂ I₁ φ ψ₂ ψ₁ ∧ ¬ ConstOn ψ₂ I₂) ∨
        (Case3On I₁ I₂ φ ψ₁ ψ₂ ∧ ¬ ConstOn ψ₁ I₁)) ∧
      (∃ u ∈ midpointSet I₁ I₂, φ u ≠ 0)) := rfl

@[simp, grind =]
theorem derivCase3Strict_iff {I₁ I₂ : Set ℝ} {φ ψ₁ ψ₂ : ℝ → ℝ} :
    DerivCase3Strict I₁ I₂ φ ψ₁ ψ₂ ↔ ((Case3On I₂ I₁ φ ψ₂ ψ₁ ∧ ¬ ConstOn ψ₂ I₂) ∨
        (Case3On I₁ I₂ φ ψ₁ ψ₂ ∧ ¬ ConstOn ψ₁ I₁)) ∧
      (∃ u ∈ midpointSet I₁ I₂, φ u ≠ 0) := Iff.rfl

/-- Strict indexed third case for derivatives. -/
def DerivCase3IndexedStrict (I₁ I₂ : Set ℝ) (φ ψ₁ ψ₂ : ℝ → ℝ) : Prop :=
  ((Case3OnIndexed I₂ I₁ φ ψ₂ ψ₁ ∧ ¬ ConstOn ψ₂ I₂) ∨
      (Case3OnIndexed I₁ I₂ φ ψ₁ ψ₂ ∧ ¬ ConstOn ψ₁ I₁)) ∧
    (∃ u ∈ midpointSet I₁ I₂, φ u ≠ 0)

theorem derivCase3IndexedStrict_def (I₁ I₂ : Set ℝ) (φ ψ₁ ψ₂ : ℝ → ℝ) :
    DerivCase3IndexedStrict I₁ I₂ φ ψ₁ ψ₂ =
      (((Case3OnIndexed I₂ I₁ φ ψ₂ ψ₁ ∧ ¬ ConstOn ψ₂ I₂) ∨
          (Case3OnIndexed I₁ I₂ φ ψ₁ ψ₂ ∧ ¬ ConstOn ψ₁ I₁)) ∧
        (∃ u ∈ midpointSet I₁ I₂, φ u ≠ 0)) := rfl

@[simp, grind =]
theorem derivCase3IndexedStrict_iff {I₁ I₂ : Set ℝ} {φ ψ₁ ψ₂ : ℝ → ℝ} :
    DerivCase3IndexedStrict I₁ I₂ φ ψ₁ ψ₂ ↔
      ((Case3OnIndexed I₂ I₁ φ ψ₂ ψ₁ ∧ ¬ ConstOn ψ₂ I₂) ∨
          (Case3OnIndexed I₁ I₂ φ ψ₁ ψ₂ ∧ ¬ ConstOn ψ₁ I₁)) ∧
        (∃ u ∈ midpointSet I₁ I₂, φ u ≠ 0) := Iff.rfl

end Papers.arxiv_2508_17118
