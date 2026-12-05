/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor I. Korzyuk, Jan V. Rudzko,
   Vladislav V. Kolyachko, "A Mixed Problem for the Wave Equation in a Curvilinear Half-Strip with
   Discontinuous Initial Data", arXiv:2507.08859 (v1), https://arxiv.org/abs/2507.08859, DOI:
   10.29235/1561-2430-2025-61-3-183-194. Original paper copyright (c) 2025 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_08859.CharacteristicReflections
public import Papers.arxiv_2507_08859.CurvilinearDomain
public import Papers.arxiv_2507_08859.DuhamelExtension
public import Papers.arxiv_2507_08859.PiecewiseGluing
public import Papers.arxiv_2507_08859.WaveParticular

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Auxiliary Mixed Problem ($v = 0$): Pieces, Regularity, and Assertion 7

This module sets up the data predicates, recursive characteristic pieces, glued profiles,
integration-constant invariance (Assertion 7), and piecewise $C^2$ regularity for the auxiliary
mixed problem (1)–(4), (8) with $v = 0$ in Section 3 of `arXiv:2507.08859v1`:

* Smoothness and corner matching conditions: `SmoothDataHyp` (Eq. (23)), `MatchingConds`
  (Eqs. (25)–(28)), `PrintedMatchingCond26`, `PrintedMatchingCond28`, and `IsClassicalAuxSol`.
* Recursive characteristic pieces and glued profiles: `auxPieceGP`, `auxPieceG`, `auxPieceP`
  (Eqs. (13)–(15), (18)–(19)), `auxProfileG`, `auxProfileP` (Eq. (24)), and `auxSol`
  (Eqs. (9), (11)–(12)).
* Integration-constant invariance (Assertion 7): `auxPieceG_eq_add_C1`, `auxPieceP_eq_sub_C1`,
  `auxProfileG_eq_add_C1`, `auxProfileP_eq_sub_C1`, and `auxSol_eq_zero_C1`.
* Piecewise $C^2$ regularity (`contDiffOn_two_auxPieceGP`), initial derivatives
  (`derivWithin_auxPieceGP_zero`), and the right-boundary ODE identity
  (`auxPieceP_succ_ode_at_knot`).

## Source correspondence

* `KRK_preprint_vesti.tex` (`arXiv:2507.08859v1`, Section 3):
  Eqs. (8)–(9), (11)–(15), (18)–(19), (23)–(28), and Assertion 7 (pp. 3–5, lines 152–336).

## Formalization Notes

* Statement discrepancy in Section 3, Eq. (26) (`arXiv:2507.08859v1`, p. 4, line 267): Eq. (26)
  prints $+\gamma'(0)\varphi'(0)$ instead of $-\gamma'(0)\varphi'(0)$; `MatchingConds` uses the
  corrected sign, while `PrintedMatchingCond26` records the printed formula.
* Statement discrepancy in Section 3, Eq. (28) (`arXiv:2507.08859v1`, p. 4, line 269, and Eq. (22)
  for $\rho_2$, line 247): Eq. (28) prints $b \varphi'(0)$ instead of $b \varphi'(l)$;
  `MatchingConds` uses `b * derivWithin φ (Icc 0 l) l`, while `PrintedMatchingCond28` records
  the printed formula.
-/

public section

namespace Papers.arxiv_2507_08859

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

/-! ### 1. Smoothness, Corner Matching, and Classical Auxiliary Solution Predicate -/

/-- Smoothness conditions (23): $\varphi \in C^2([0, l])$, $\psi \in C^1([0, l])$,
$\mu_1 \in C^2([0, \infty))$, $\mu_2 \in C([0, \infty))$, $\gamma \in C^2([0, \infty))$,
and $f \in C^1(\overline{Q})$. -/
def SmoothDataHyp (l : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 φ (Icc 0 l) ∧ ContDiffOn ℝ 1 ψ (Icc 0 l) ∧ ContDiffOn ℝ 2 μ₁ (Ici 0) ∧
  ContinuousOn μ₂ (Ici 0) ∧ ContDiffOn ℝ 2 γ (Ici 0) ∧ ContDiffOn ℝ 1 f (closedStrip l γ)

/-- Definitional unfolding of `Papers.arxiv_2507_08859.SmoothDataHyp`. -/
theorem SmoothDataHyp_def (l : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) :
    SmoothDataHyp l γ φ ψ μ₁ μ₂ f ↔
      ContDiffOn ℝ 2 φ (Icc 0 l) ∧ ContDiffOn ℝ 1 ψ (Icc 0 l) ∧ ContDiffOn ℝ 2 μ₁ (Ici 0) ∧
      ContinuousOn μ₂ (Ici 0) ∧ ContDiffOn ℝ 2 γ (Ici 0) ∧ ContDiffOn ℝ 1 f (closedStrip l γ) := by
  exact Iff.rfl

@[simp, grind =]
theorem smoothDataHyp_iff {l : ℝ} {γ φ ψ μ₁ μ₂ : ℝ → ℝ} {f : ℝ × ℝ → ℝ} :
    SmoothDataHyp l γ φ ψ μ₁ μ₂ f ↔
      ContDiffOn ℝ 2 φ (Icc 0 l) ∧ ContDiffOn ℝ 1 ψ (Icc 0 l) ∧ ContDiffOn ℝ 2 μ₁ (Ici 0) ∧
      ContinuousOn μ₂ (Ici 0) ∧ ContDiffOn ℝ 2 γ (Ici 0) ∧ ContDiffOn ℝ 1 f (closedStrip l γ) := by
  exact Iff.rfl

/-- Corner matching conditions (25)–(28) for $C^2(\overline{Q})$ regularity. -/
def MatchingConds (a l b : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) : Prop :=
  (μ₁ 0 - φ 0 = 0) ∧
  (derivWithin μ₁ (Ici 0) 0 - ψ 0 - derivWithin γ (Ici 0) 0 * derivWithin φ (Icc 0 l) 0 = 0) ∧
  (derivWithin (derivWithin μ₁ (Ici 0)) (Ici 0) 0 -
    (a ^ 2 + (derivWithin γ (Ici 0) 0) ^ 2) * derivWithin (derivWithin φ (Icc 0 l)) (Icc 0 l) 0 -
    f (0, 0) - 2 * derivWithin γ (Ici 0) 0 * derivWithin ψ (Icc 0 l) 0 -
    derivWithin (derivWithin γ (Ici 0)) (Ici 0) 0 * derivWithin φ (Icc 0 l) 0 = 0) ∧
  (μ₂ 0 - f (0, l) - b * derivWithin φ (Icc 0 l) l -
    a ^ 2 * derivWithin (derivWithin φ (Icc 0 l)) (Icc 0 l) l = 0)

/-- Definitional unfolding of `Papers.arxiv_2507_08859.MatchingConds`. -/
theorem MatchingConds_def (a l b : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) :
    MatchingConds a l b γ φ ψ μ₁ μ₂ f ↔
      (μ₁ 0 - φ 0 = 0) ∧
      (derivWithin μ₁ (Ici 0) 0 - ψ 0 -
        derivWithin γ (Ici 0) 0 * derivWithin φ (Icc 0 l) 0 = 0) ∧
      (derivWithin (derivWithin μ₁ (Ici 0)) (Ici 0) 0 -
        (a ^ 2 + (derivWithin γ (Ici 0) 0) ^ 2) *
          derivWithin (derivWithin φ (Icc 0 l)) (Icc 0 l) 0 -
        f (0, 0) - 2 * derivWithin γ (Ici 0) 0 * derivWithin ψ (Icc 0 l) 0 -
        derivWithin (derivWithin γ (Ici 0)) (Ici 0) 0 * derivWithin φ (Icc 0 l) 0 = 0) ∧
      (μ₂ 0 - f (0, l) - b * derivWithin φ (Icc 0 l) l -
        a ^ 2 * derivWithin (derivWithin φ (Icc 0 l)) (Icc 0 l) l = 0) := by
  exact Iff.rfl

@[simp, grind =]
theorem matchingConds_iff {a l b : ℝ} {γ φ ψ μ₁ μ₂ : ℝ → ℝ} {f : ℝ × ℝ → ℝ} :
    MatchingConds a l b γ φ ψ μ₁ μ₂ f ↔
      (μ₁ 0 - φ 0 = 0) ∧
      (derivWithin μ₁ (Ici 0) 0 - ψ 0 -
        derivWithin γ (Ici 0) 0 * derivWithin φ (Icc 0 l) 0 = 0) ∧
      (derivWithin (derivWithin μ₁ (Ici 0)) (Ici 0) 0 -
        (a ^ 2 + (derivWithin γ (Ici 0) 0) ^ 2) *
          derivWithin (derivWithin φ (Icc 0 l)) (Icc 0 l) 0 -
        f (0, 0) - 2 * derivWithin γ (Ici 0) 0 * derivWithin ψ (Icc 0 l) 0 -
        derivWithin (derivWithin γ (Ici 0)) (Ici 0) 0 * derivWithin φ (Icc 0 l) 0 = 0) ∧
      (μ₂ 0 - f (0, l) - b * derivWithin φ (Icc 0 l) l -
        a ^ 2 * derivWithin (derivWithin φ (Icc 0 l)) (Icc 0 l) l = 0) := by
  exact Iff.rfl

/-- Printed Eq. (26) in `arXiv:2507.08859v1` (p. 4, line 267, with `+ γ'(0) φ'(0)`). -/
def PrintedMatchingCond26 (l : ℝ) (γ φ ψ μ₁ : ℝ → ℝ) : Prop :=
  derivWithin μ₁ (Ici 0) 0 - ψ 0 + derivWithin γ (Ici 0) 0 * derivWithin φ (Icc 0 l) 0 = 0

/-- Definitional unfolding of `Papers.arxiv_2507_08859.PrintedMatchingCond26`. -/
theorem PrintedMatchingCond26_def (l : ℝ) (γ φ ψ μ₁ : ℝ → ℝ) :
    PrintedMatchingCond26 l γ φ ψ μ₁ ↔
      derivWithin μ₁ (Ici 0) 0 - ψ 0 +
        derivWithin γ (Ici 0) 0 * derivWithin φ (Icc 0 l) 0 = 0 := by
  exact Iff.rfl

/-- Printed Eq. (28) in `arXiv:2507.08859v1` (p. 4, line 269, evaluating `φ'` at `0`). -/
def PrintedMatchingCond28 (a l b : ℝ) (φ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) : Prop :=
  μ₂ 0 - f (0, l) - b * derivWithin φ (Icc 0 l) 0 -
    a ^ 2 * derivWithin (derivWithin φ (Icc 0 l)) (Icc 0 l) l = 0

/-- Definitional unfolding of `Papers.arxiv_2507_08859.PrintedMatchingCond28`. -/
theorem PrintedMatchingCond28_def (a l b : ℝ) (φ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) :
    PrintedMatchingCond28 a l b φ μ₂ f ↔
      μ₂ 0 - f (0, l) - b * derivWithin φ (Icc 0 l) 0 -
        a ^ 2 * derivWithin (derivWithin φ (Icc 0 l)) (Icc 0 l) l = 0 := by
  exact Iff.rfl

/-- Classical $C^2(\overline{Q})$ solution predicate for the auxiliary mixed problem ($v = 0$). -/
def IsClassicalAuxSol (a l b : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (closedStrip l γ) ∧ (∀ p ∈ openStrip l γ, waveOp a u p = f p) ∧
  (∀ x ∈ Icc 0 l, u (0, x) = φ x ∧ partialFstWithin u (closedStrip l γ) (0, x) = ψ x) ∧
  (∀ t ∈ Ici 0, u (t, γ t) = μ₁ t) ∧
  (∀ t ∈ Ici 0, partialFstWithin (partialFstWithin u (closedStrip l γ)) (closedStrip l γ) (t, l) +
    b * partialSndWithin u (closedStrip l γ) (t, l) = μ₂ t)

/-- Definitional unfolding of `Papers.arxiv_2507_08859.IsClassicalAuxSol`. -/
theorem IsClassicalAuxSol_def (a l b : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ) :
    IsClassicalAuxSol a l b γ φ ψ μ₁ μ₂ f u ↔
      ContDiffOn ℝ 2 u (closedStrip l γ) ∧ (∀ p ∈ openStrip l γ, waveOp a u p = f p) ∧
      (∀ x ∈ Icc 0 l, u (0, x) = φ x ∧ partialFstWithin u (closedStrip l γ) (0, x) = ψ x) ∧
      (∀ t ∈ Ici 0, u (t, γ t) = μ₁ t) ∧
      (∀ t ∈ Ici 0,
        partialFstWithin (partialFstWithin u (closedStrip l γ)) (closedStrip l γ) (t, l) +
        b * partialSndWithin u (closedStrip l γ) (t, l) = μ₂ t) := by
  exact Iff.rfl

@[simp, grind =]
theorem isClassicalAuxSol_iff {a l b : ℝ} {γ φ ψ μ₁ μ₂ : ℝ → ℝ} {f : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ} :
    IsClassicalAuxSol a l b γ φ ψ μ₁ μ₂ f u ↔
      ContDiffOn ℝ 2 u (closedStrip l γ) ∧ (∀ p ∈ openStrip l γ, waveOp a u p = f p) ∧
      (∀ x ∈ Icc 0 l, u (0, x) = φ x ∧ partialFstWithin u (closedStrip l γ) (0, x) = ψ x) ∧
      (∀ t ∈ Ici 0, u (t, γ t) = μ₁ t) ∧
      (∀ t ∈ Ici 0,
        partialFstWithin (partialFstWithin u (closedStrip l γ)) (closedStrip l γ) (t, l) +
        b * partialSndWithin u (closedStrip l γ) (t, l) = μ₂ t) := by
  exact Iff.rfl

/-! ### 2. Recursive Characteristic Pieces and Glued Profiles -/

/-- Simultaneous recursive state $(g^{(n)}, p^{(n)})$ (Eqs. (13)–(15), (18)–(19)). -/
noncomputable def auxPieceGP (a l b : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (C₁ : ℝ) :
    ℕ → (ℝ → ℝ) × (ℝ → ℝ)
  | 0 =>
    (fun x ↦ φ x / 2 - (1 / (2 * a)) * (∫ ξ in (0 : ℝ)..x, ψ ξ) + C₁,
     fun x ↦ φ x / 2 + (1 / (2 * a)) * (∫ ξ in (0 : ℝ)..x, ψ ξ) - C₁)
  | n + 1 =>
    let prev := auxPieceGP a l b γ φ ψ μ₁ μ₂ f C₁ n
    (fun z ↦ μ₁ (phiMinus a γ z) - prev.2 (gammaPlus a γ (phiMinus a γ z)) -
      curvilinearParticularSol a l γ f (phiMinus a γ z, γ (phiMinus a γ z)),
     boundaryOdeSol a b (knotP a l γ (n + 1)) (prev.2 (knotP a l γ (n + 1)))
      (derivWithin prev.2 (charIntervalP a l γ n) (knotP a l γ (n + 1)))
      (fun ξ ↦ μ₂ ((ξ - l) / a) -
        a ^ 2 * derivWithin (derivWithin prev.1 (charIntervalG a l γ n))
          (charIntervalG a l γ n) (2 * l - ξ) -
        b * derivWithin prev.1 (charIntervalG a l γ n) (2 * l - ξ) -
        b * partialSndWithin (curvilinearParticularSol a l γ f) (closedStrip l γ)
          ((ξ - l) / a, l) -
        partialFstWithin (partialFstWithin (curvilinearParticularSol a l γ f) (closedStrip l γ))
          (closedStrip l γ) ((ξ - l) / a, l)))

/-- $i$-th backward-characteristic wave piece $g^{(i)}$ (Eqs. (13), (15)). -/
noncomputable def auxPieceG (a l b : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (C₁ : ℝ) (i : ℕ) :
    ℝ → ℝ := (auxPieceGP a l b γ φ ψ μ₁ μ₂ f C₁ i).1

/-- $j$-th forward-characteristic wave piece $p^{(j)}$ (Eqs. (14), (18)–(19)). -/
noncomputable def auxPieceP (a l b : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (C₁ : ℝ) (j : ℕ) :
    ℝ → ℝ := (auxPieceGP a l b γ φ ψ μ₁ μ₂ f C₁ j).2

/-- Definitional unfolding of `Papers.arxiv_2507_08859.auxPieceG`. -/
theorem auxPieceG_def (a l b : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (C₁ : ℝ) (i : ℕ) :
    auxPieceG a l b γ φ ψ μ₁ μ₂ f C₁ i = (auxPieceGP a l b γ φ ψ μ₁ μ₂ f C₁ i).1 := by rfl

/-- Definitional unfolding of `Papers.arxiv_2507_08859.auxPieceP`. -/
theorem auxPieceP_def (a l b : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (C₁ : ℝ) (j : ℕ) :
    auxPieceP a l b γ φ ψ μ₁ μ₂ f C₁ j = (auxPieceGP a l b γ φ ψ μ₁ μ₂ f C₁ j).2 := by rfl

@[simp]
theorem auxPieceG_zero (a l b : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (C₁ x : ℝ) :
    auxPieceG a l b γ φ ψ μ₁ μ₂ f C₁ 0 x =
      φ x / 2 - (1 / (2 * a)) * (∫ ξ in (0 : ℝ)..x, ψ ξ) + C₁ := by simp [auxPieceG, auxPieceGP]

@[simp]
theorem auxPieceP_zero (a l b : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (C₁ x : ℝ) :
    auxPieceP a l b γ φ ψ μ₁ μ₂ f C₁ 0 x =
      φ x / 2 + (1 / (2 * a)) * (∫ ξ in (0 : ℝ)..x, ψ ξ) - C₁ := by simp [auxPieceP, auxPieceGP]

/-- Recursive step (15) for `auxPieceG`. -/
theorem auxPieceG_succ (a l b : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (C₁ : ℝ) (i : ℕ)
    (z : ℝ) :
    auxPieceG a l b γ φ ψ μ₁ μ₂ f C₁ (i + 1) z =
      μ₁ (phiMinus a γ z) - auxPieceP a l b γ φ ψ μ₁ μ₂ f C₁ i (gammaPlus a γ (phiMinus a γ z)) -
        curvilinearParticularSol a l γ f (phiMinus a γ z, γ (phiMinus a γ z)) := by
  simp [auxPieceG, auxPieceP, auxPieceGP]

/-- Recursive step (18)–(19) for `auxPieceP`. -/
theorem auxPieceP_succ (a l b : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (C₁ : ℝ) (j : ℕ)
    (z : ℝ) :
    auxPieceP a l b γ φ ψ μ₁ μ₂ f C₁ (j + 1) z =
      boundaryOdeSol a b (knotP a l γ (j + 1))
        (auxPieceP a l b γ φ ψ μ₁ μ₂ f C₁ j (knotP a l γ (j + 1)))
        (derivWithin (auxPieceP a l b γ φ ψ μ₁ μ₂ f C₁ j) (charIntervalP a l γ j)
          (knotP a l γ (j + 1)))
        (fun ξ ↦ μ₂ ((ξ - l) / a) -
          a ^ 2 * derivWithin (derivWithin (auxPieceG a l b γ φ ψ μ₁ μ₂ f C₁ j)
            (charIntervalG a l γ j)) (charIntervalG a l γ j) (2 * l - ξ) -
          b * derivWithin (auxPieceG a l b γ φ ψ μ₁ μ₂ f C₁ j) (charIntervalG a l γ j) (2 * l - ξ) -
          b * partialSndWithin (curvilinearParticularSol a l γ f) (closedStrip l γ)
            ((ξ - l) / a, l) -
          partialFstWithin (partialFstWithin (curvilinearParticularSol a l γ f) (closedStrip l γ))
            (closedStrip l γ) ((ξ - l) / a, l)) z := by simp [auxPieceG, auxPieceP, auxPieceGP]

/-- Countably glued backward-characteristic profile $g$ on $(-\infty, l]$ (Eq. (24)). -/
noncomputable def auxProfileG (a l b : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (C₁ : ℝ) :
    ℝ → ℝ := glueLeftSeq (knotG a l γ) (auxPieceG a l b γ φ ψ μ₁ μ₂ f C₁)

/-- Countably glued forward-characteristic profile $p$ on $[0, \infty)$ (Eq. (24)). -/
noncomputable def auxProfileP (a l b : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (C₁ : ℝ) :
    ℝ → ℝ := glueRightSeq (knotP a l γ) (auxPieceP a l b γ φ ψ μ₁ μ₂ f C₁)

/-- Explicit d'Alembert + Duhamel candidate solution $u(t, x) = w(t, x) + g(x - at) + p(x + at)$
for the auxiliary problem (Eqs. (9), (11)–(12)). -/
noncomputable def auxSol (a l b : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (C₁ : ℝ)
    (p : ℝ × ℝ) : ℝ :=
  curvilinearParticularSol a l γ f p + auxProfileG a l b γ φ ψ μ₁ μ₂ f C₁ (p.2 - a * p.1) +
    auxProfileP a l b γ φ ψ μ₁ μ₂ f C₁ (p.2 + a * p.1)

/-- Definitional unfolding of `Papers.arxiv_2507_08859.auxProfileG`. -/
theorem auxProfileG_def (a l b : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (C₁ : ℝ) :
    auxProfileG a l b γ φ ψ μ₁ μ₂ f C₁ =
      glueLeftSeq (knotG a l γ) (auxPieceG a l b γ φ ψ μ₁ μ₂ f C₁) := by rfl

/-- Definitional unfolding of `Papers.arxiv_2507_08859.auxProfileP`. -/
theorem auxProfileP_def (a l b : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (C₁ : ℝ) :
    auxProfileP a l b γ φ ψ μ₁ μ₂ f C₁ =
      glueRightSeq (knotP a l γ) (auxPieceP a l b γ φ ψ μ₁ μ₂ f C₁) := by rfl

/-- Definitional unfolding of `Papers.arxiv_2507_08859.auxSol`. -/
theorem auxSol_def (a l b : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (C₁ : ℝ) (p : ℝ × ℝ) :
    auxSol a l b γ φ ψ μ₁ μ₂ f C₁ p =
      curvilinearParticularSol a l γ f p + auxProfileG a l b γ φ ψ μ₁ μ₂ f C₁ (p.2 - a * p.1) +
        auxProfileP a l b γ φ ψ μ₁ μ₂ f C₁ (p.2 + a * p.1) := by rfl

@[simp]
theorem auxSol_apply (a l b : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (C₁ t x : ℝ) :
    auxSol a l b γ φ ψ μ₁ μ₂ f C₁ (t, x) =
      curvilinearParticularSol a l γ f (t, x) + auxProfileG a l b γ φ ψ μ₁ μ₂ f C₁ (x - a * t) +
        auxProfileP a l b γ φ ψ μ₁ μ₂ f C₁ (x + a * t) := by rfl

/-! ### 3. Integration-Constant Invariance (Assertion 7) -/

private theorem auxPieceGP_shift_C1 (a l b : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (C₁ : ℝ) :
    ∀ n : ℕ,
      (∀ z : ℝ, auxPieceG a l b γ φ ψ μ₁ μ₂ f C₁ n z = auxPieceG a l b γ φ ψ μ₁ μ₂ f 0 n z + C₁) ∧
      (∀ z : ℝ, auxPieceP a l b γ φ ψ μ₁ μ₂ f C₁ n z = auxPieceP a l b γ φ ψ μ₁ μ₂ f 0 n z - C₁)
  | 0 => ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
  | n + 1 => by
    obtain ⟨ihG, ihP⟩ := auxPieceGP_shift_C1 a l b γ φ ψ μ₁ μ₂ f C₁ n
    have hdG1 : derivWithin (fun z ↦ auxPieceG a l b γ φ ψ μ₁ μ₂ f 0 n z + C₁)
        (charIntervalG a l γ n) =
        derivWithin (auxPieceG a l b γ φ ψ μ₁ μ₂ f 0 n) (charIntervalG a l γ n) :=
      funext fun _ ↦ derivWithin_add_const C₁
    refine ⟨fun z ↦ by simp only [auxPieceG_succ, ihP]; ring, fun z ↦ ?_⟩
    simp only [auxPieceP_succ, funext ihG, funext ihP, hdG1, derivWithin_sub_const]
    simpa [sub_eq_add_neg] using boundaryOdeSol_shift_P₀ a b (knotP a l γ (n + 1))
      (auxPieceP a l b γ φ ψ μ₁ μ₂ f 0 n (knotP a l γ (n + 1))) (-C₁)
      (derivWithin (auxPieceP a l b γ φ ψ μ₁ μ₂ f 0 n) (charIntervalP a l γ n)
        (knotP a l γ (n + 1))) _ z

/-- Assertion 7 (piecewise backward profile): $g^{(i)}_{C_1}(z) = g^{(i)}_0(z) + C_1$. -/
theorem auxPieceG_eq_add_C1 (a l b : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (C₁ : ℝ)
    (i : ℕ) (z : ℝ) :
    auxPieceG a l b γ φ ψ μ₁ μ₂ f C₁ i z = auxPieceG a l b γ φ ψ μ₁ μ₂ f 0 i z + C₁ :=
  (auxPieceGP_shift_C1 a l b γ φ ψ μ₁ μ₂ f C₁ i).1 z

/-- Assertion 7 (piecewise forward profile): $p^{(j)}_{C_1}(z) = p^{(j)}_0(z) - C_1$. -/
theorem auxPieceP_eq_sub_C1 (a l b : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (C₁ : ℝ)
    (j : ℕ) (z : ℝ) :
    auxPieceP a l b γ φ ψ μ₁ μ₂ f C₁ j z = auxPieceP a l b γ φ ψ μ₁ μ₂ f 0 j z - C₁ :=
  (auxPieceGP_shift_C1 a l b γ φ ψ μ₁ μ₂ f C₁ j).2 z

/-- Assertion 7 (glued backward profile): $g_{C_1}(z) = g_0(z) + C_1$. -/
theorem auxProfileG_eq_add_C1 (a l b : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (C₁ z : ℝ) :
    auxProfileG a l b γ φ ψ μ₁ μ₂ f C₁ z = auxProfileG a l b γ φ ψ μ₁ μ₂ f 0 z + C₁ := by
  rw [auxProfileG_def, auxProfileG_def,
    show auxPieceG a l b γ φ ψ μ₁ μ₂ f C₁ = fun k y ↦ auxPieceG a l b γ φ ψ μ₁ μ₂ f 0 k y + C₁
      from funext fun k ↦ funext (auxPieceG_eq_add_C1 a l b γ φ ψ μ₁ μ₂ f C₁ k),
    glueLeftSeq_add_const]

/-- Assertion 7 (glued forward profile): $p_{C_1}(z) = p_0(z) - C_1$. -/
theorem auxProfileP_eq_sub_C1 (a l b : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (C₁ z : ℝ) :
    auxProfileP a l b γ φ ψ μ₁ μ₂ f C₁ z = auxProfileP a l b γ φ ψ μ₁ μ₂ f 0 z - C₁ := by
  rw [auxProfileP_def, auxProfileP_def,
    show auxPieceP a l b γ φ ψ μ₁ μ₂ f C₁ = fun k y ↦ auxPieceP a l b γ φ ψ μ₁ μ₂ f 0 k y - C₁
      from funext fun k ↦ funext (auxPieceP_eq_sub_C1 a l b γ φ ψ μ₁ μ₂ f C₁ k),
    glueRightSeq_sub_const]

/-- Assertion 7 (candidate solution invariance): `auxSol ... C₁ p = auxSol ... 0 p`. -/
theorem auxSol_eq_zero_C1 (a l b : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (C₁ : ℝ)
    (p : ℝ × ℝ) :
    auxSol a l b γ φ ψ μ₁ μ₂ f C₁ p = auxSol a l b γ φ ψ μ₁ μ₂ f 0 p := by
  rw [auxSol_def, auxSol_def, auxProfileG_eq_add_C1, auxProfileP_eq_sub_C1]; ring

/-! ### 4. Piecewise $C^2$ Regularity and Right-Boundary ODE Identity -/

section PiecewiseRegularity

variable {a l : ℝ} {γ φ ψ μ₁ μ₂ : ℝ → ℝ} {f : ℝ × ℝ → ℝ}

/-- First `derivWithin` chain rule along a map `MapsTo f J I`. -/
theorem derivWithin_comp_on {I J : Set ℝ} (hJ : UniqueDiffOn ℝ J) {g hfun : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g I) (hh : ContDiffOn ℝ 1 hfun J) (hmaps : MapsTo hfun J I)
    {x : ℝ} (hx : x ∈ J) :
    derivWithin (fun y ↦ g (hfun y)) J x = derivWithin g I (hfun x) * derivWithin hfun J x :=
  (((hg.differentiableOn one_ne_zero (hfun x) (hmaps hx)).hasDerivWithinAt).comp x
    (hh.differentiableOn one_ne_zero x hx).hasDerivWithinAt hmaps).derivWithin (hJ x hx)

/-- Second `derivWithin` chain rule along a $C^2$ map `MapsTo hfun J I`. -/
theorem derivWithin_twice_comp_on {I J : Set ℝ} (hI : UniqueDiffOn ℝ I)
    (hJ : UniqueDiffOn ℝ J) {g hfun : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g I)
    (hh : ContDiffOn ℝ 2 hfun J) (hmaps : MapsTo hfun J I) {x : ℝ} (hx : x ∈ J) :
    derivWithin (derivWithin (fun y ↦ g (hfun y)) J) J x =
      derivWithin (derivWithin g I) I (hfun x) * (derivWithin hfun J x) ^ 2 +
        derivWithin g I (hfun x) * derivWithin (derivWithin hfun J) J x := by
  have hg1 := hg.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hh1 := hh.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have heq : EqOn (derivWithin (fun y ↦ g (hfun y)) J)
      (fun y ↦ derivWithin g I (hfun y) * derivWithin hfun J y) J :=
    fun _ hy ↦ derivWithin_comp_on hJ hg1 hh1 hmaps hy
  have hd1 : HasDerivWithinAt (fun y ↦ derivWithin g I (hfun y))
      (derivWithin (derivWithin g I) I (hfun x) * derivWithin hfun J x) J x :=
    (((hg.derivWithin hI (m := 1) (by norm_num)).differentiableOn one_ne_zero (hfun x)
      (hmaps hx)).hasDerivWithinAt).comp x
      (hh1.differentiableOn one_ne_zero x hx).hasDerivWithinAt hmaps
  have hd2 :=
    ((hh.derivWithin hJ (m := 1) (by norm_num)).differentiableOn one_ne_zero x hx).hasDerivWithinAt
  have hmul : (fun y ↦ derivWithin g I (hfun y) * derivWithin hfun J y) =
      (fun y ↦ derivWithin g I (hfun y)) * derivWithin hfun J := rfl
  rw [derivWithin_congr heq (heq hx), hmul, (hd1.mul hd2).derivWithin (hJ x hx)]; ring

private lemma contDiffOn_two_gammaPlus_on_Ici {a : ℝ} {γ : ℝ → ℝ}
    (hγ2 : ContDiffOn ℝ 2 γ (Ici 0)) : ContDiffOn ℝ 2 (gammaPlus a γ) (Ici 0) :=
  (hγ2.add (contDiffOn_const.mul contDiffOn_id)).congr fun _ _ ↦ rfl

private lemma derivWithin_twice_gammaPlus {a l : ℝ} {γ : ℝ → ℝ}
    (h : IsCurvilinearHalfStrip a l γ) {t : ℝ} (ht : t ∈ Ici 0) :
    derivWithin (derivWithin (gammaPlus a γ) (Ici 0)) (Ici 0) t =
      derivWithin (derivWithin γ (Ici 0)) (Ici 0) t := by
  have heq : EqOn (derivWithin (gammaPlus a γ) (Ici 0))
      (fun s ↦ derivWithin γ (Ici 0) s + a) (Ici 0) := fun _ hs ↦ derivWithin_gammaPlus h hs
  rw [derivWithin_congr heq (heq ht), derivWithin_add_const]

/-- Twice continuous differentiability of $\gamma_+ \circ \Phi_-$ on $(-\infty, 0]$. -/
theorem contDiffOn_two_gammaPlus_phiMinus {a l : ℝ} {γ : ℝ → ℝ}
    (h : IsCurvilinearHalfStrip a l γ) (hγ2 : ContDiffOn ℝ 2 γ (Ici 0)) :
    ContDiffOn ℝ 2 (fun z ↦ gammaPlus a γ (phiMinus a γ z)) (Iic 0) :=
  (contDiffOn_two_gammaPlus_on_Ici hγ2).comp (contDiffOn_two_phiMinus h hγ2)
    fun _ hz ↦ phiMinus_nonneg h hz

/-- First derivative of $\gamma_+ \circ \Phi_-$ on $(-\infty, 0]$. -/
theorem derivWithin_gammaPlus_phiMinus {a l : ℝ} {γ : ℝ → ℝ}
    (h : IsCurvilinearHalfStrip a l γ) {z : ℝ} (hz : z ∈ Iic 0) :
    derivWithin (fun w ↦ gammaPlus a γ (phiMinus a γ w)) (Iic 0) z =
      (derivWithin γ (Ici 0) (phiMinus a γ z) + a) /
        (derivWithin γ (Ici 0) (phiMinus a γ z) - a) := by
  have hgp1 : ContDiffOn ℝ 1 (gammaPlus a γ) (Ici 0) :=
    (h.contDiffOn_gamma.add (contDiffOn_const.mul contDiffOn_id)).congr fun _ _ ↦ rfl
  rw [derivWithin_comp_on (uniqueDiffOn_Iic 0) hgp1 (contDiffOn_one_phiMinus h)
    (fun _ hw ↦ phiMinus_nonneg h hw) hz, derivWithin_gammaPlus h (phiMinus_nonneg h hz),
    derivWithin_phiMinus h hz]; ring

/-- Second derivative of $\gamma_+ \circ \Phi_-$ on $(-\infty, 0]$. -/
theorem derivWithin_twice_gammaPlus_phiMinus {a l : ℝ} {γ : ℝ → ℝ}
    (h : IsCurvilinearHalfStrip a l γ) (hγ2 : ContDiffOn ℝ 2 γ (Ici 0)) {z : ℝ} (hz : z ∈ Iic 0) :
    derivWithin (derivWithin (fun w ↦ gammaPlus a γ (phiMinus a γ w)) (Iic 0)) (Iic 0) z =
      -2 * a * derivWithin (derivWithin γ (Ici 0)) (Ici 0) (phiMinus a γ z) /
        (derivWithin γ (Ici 0) (phiMinus a γ z) - a) ^ 3 := by
  have ht := phiMinus_nonneg h hz
  have hd : derivWithin γ (Ici 0) (phiMinus a γ z) - a ≠ 0 := by
    linarith [h.a_sub_deriv_gamma_pos ht]
  rw [derivWithin_twice_comp_on (uniqueDiffOn_Ici 0) (uniqueDiffOn_Iic 0)
    (contDiffOn_two_gammaPlus_on_Ici hγ2) (contDiffOn_two_phiMinus h hγ2)
    (fun _ hw ↦ phiMinus_nonneg h hw) hz, derivWithin_twice_gammaPlus h ht,
    derivWithin_gammaPlus h ht, derivWithin_phiMinus h hz,
    derivWithin_derivWithin_phiMinus h hγ2 hz]; field_simp [hd]; ring

/-- $C^2((-\infty, 0])$ regularity of the Duhamel trace
$z \mapsto w(\Phi_-(z), \gamma(\Phi_-(z)))$. -/
theorem contDiffOn_two_particular_boundary_trace {a l : ℝ} {γ : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (h : IsCurvilinearHalfStrip a l γ) (hγ2 : ContDiffOn ℝ 2 γ (Ici 0))
    (hf : ContDiffOn ℝ 1 f (closedStrip l γ)) :
    ContDiffOn ℝ 2
      (fun z ↦ curvilinearParticularSol a l γ f (phiMinus a γ z, γ (phiMinus a γ z))) (Iic 0) :=
  ((contDiff_two_curvilinearParticularSol h.a_pos h.contDiffOn_gamma
      h.gamma_lt_l hf).contDiffOn.comp (contDiffOn_id.prodMk hγ2) (fun _ _ ↦ mem_univ _)).comp
    (contDiffOn_two_phiMinus h hγ2) fun _ hz ↦ phiMinus_nonneg h hz

/-- First and second derivatives of $z \mapsto w(\Phi_-(z), \gamma(\Phi_-(z)))$ at $z = 0$. -/
theorem derivWithin_particular_boundary_trace_zero {a l : ℝ} {γ : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (h : IsCurvilinearHalfStrip a l γ) (hγ2 : ContDiffOn ℝ 2 γ (Ici 0))
    (hf : ContDiffOn ℝ 1 f (closedStrip l γ)) :
    derivWithin (fun z ↦ curvilinearParticularSol a l γ f (phiMinus a γ z, γ (phiMinus a γ z)))
      (Iic 0) 0 = 0 ∧
    derivWithin (derivWithin (fun z ↦ curvilinearParticularSol a l γ f
      (phiMinus a γ z, γ (phiMinus a γ z))) (Iic 0)) (Iic 0) 0 =
      f (0, 0) / (derivWithin γ (Ici 0) 0 - a) ^ 2 := by
  set w := curvilinearParticularSol a l γ f
  have hw2_on : ContDiffOn ℝ ((1 : ℕ) + 1) w univ :=
    (contDiff_two_curvilinearParticularSol h.a_pos h.contDiffOn_gamma h.gamma_lt_l hf).contDiffOn
  set g : ℝ → ℝ := fun t ↦ w (t, γ t)
  have hg_c2 : ContDiffOn ℝ 2 g (Ici 0) :=
    hw2_on.comp (contDiffOn_id.prodMk hγ2) fun _ _ ↦ mem_univ _
  have hd_curve : ∀ {F : ℝ × ℝ → ℝ} {t : ℝ}, ContDiffOn ℝ 1 F univ → t ∈ Ici (0 : ℝ) →
      HasDerivWithinAt (fun s ↦ F (s, γ s))
        (partialFst F (t, γ t) + derivWithin γ (Ici 0) t * partialSnd F (t, γ t)) (Ici 0) t := by
    intro F t hF ht
    have hd := (hF.contDiffAt (x := (t, γ t)) univ_mem).differentiableAt one_ne_zero
    refine (hasDerivWithinAt_comp_curve_within hF (fun _ _ ↦ mem_univ _) ht
      (hasDerivWithinAt_id t (Ici 0))
      ((h.differentiableOn_gamma t ht).hasDerivWithinAt)).congr_deriv ?_
    dsimp only [id_eq]; rw [partialFstWithin_eq_partialFst_of_mem_nhds univ_mem hd,
      partialSndWithin_eq_partialSnd_of_mem_nhds univ_mem hd]; ring
  have hg_d1 : ∀ t ∈ Ici (0 : ℝ), derivWithin g (Ici 0) t =
      partialFst w (t, γ t) + derivWithin γ (Ici 0) t * partialSnd w (t, γ t) := fun t ht ↦
    (hd_curve (hw2_on.of_le (by norm_num)) ht).derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hw_fst0 :=
    partialFst_curvilinearParticularSol_zero_left h.a_pos h.contDiffOn_gamma h.gamma_lt_l hf
  have hw_snd0 := partialSnd_curvilinearParticularSol_zero_left a h.contDiffOn_gamma h.gamma_lt_l hf
  have hsnd0_of : ∀ {G : ℝ × ℝ → ℝ}, (∀ y, G (0, y) = 0) → partialSnd G (0, 0) = 0 := by
    intro G hG; rw [partialSnd_def]; change deriv (fun y : ℝ ↦ G (0, y)) 0 = 0
    rw [show (fun y : ℝ ↦ G (0, y)) = fun _ ↦ 0 from funext hG]; simp
  have h_snd_fst0 : partialSnd (partialFst w) (0, 0) = 0 := hsnd0_of hw_fst0
  have hd_w1 : HasDerivWithinAt (fun t ↦ partialFst w (t, γ t)) (f (0, 0)) (Ici 0) 0 := by
    refine (hd_curve (hw2_on.partialFst isOpen_univ) self_mem_Ici).congr_deriv ?_
    rw [h.gamma_zero, h_snd_fst0, partialFst_partialFst_curvilinearParticularSol_zero_left h.a_pos
      h.contDiffOn_gamma h.gamma_lt_l hf 0 ⟨by linarith [h.gamma_zero], h.l_pos.le⟩]; ring
  have hd_w2 : HasDerivWithinAt (fun t ↦ partialSnd w (t, γ t)) 0 (Ici 0) 0 := by
    refine (hd_curve (hw2_on.partialSnd isOpen_univ) self_mem_Ici).congr_deriv ?_
    rw [h.gamma_zero, partialFst_partialSnd_eq_partialSnd_partialFst isOpen_univ hw2_on
      (mem_univ _), h_snd_fst0, hsnd0_of hw_snd0]; ring
  have hd_prod :
      HasDerivWithinAt (fun t ↦ derivWithin γ (Ici 0) t * partialSnd w (t, γ t)) 0 (Ici 0) 0 := by
    have hγ'_c1 := hγ2.derivWithin (uniqueDiffOn_Ici 0) (m := 1) (by norm_num)
    refine (((hγ'_c1.differentiableOn one_ne_zero 0 self_mem_Ici).hasDerivWithinAt).mul
      hd_w2).congr_deriv ?_
    rw [h.gamma_zero, hw_snd0 0]; ring
  have hg_d1_zero : derivWithin g (Ici 0) 0 = 0 := by
    rw [hg_d1 0 self_mem_Ici, h.gamma_zero, hw_fst0 0, hw_snd0 0]; ring
  have hg_d2_zero : derivWithin (derivWithin g (Ici 0)) (Ici 0) 0 = f (0, 0) := by
    rw [derivWithin_congr hg_d1 (hg_d1 0 self_mem_Ici),
      (hd_w1.fun_add hd_prod).derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici), add_zero]
  have hmaps : MapsTo (phiMinus a γ) (Iic 0) (Ici 0) := fun _ hz ↦ phiMinus_nonneg h hz
  have ha_sub : derivWithin γ (Ici 0) 0 - a ≠ 0 := by
    linarith [h.a_sub_deriv_gamma_pos self_mem_Ici]
  exact ⟨by rw [derivWithin_comp_on (uniqueDiffOn_Iic 0) (hg_c2.of_le (by norm_num))
      (contDiffOn_one_phiMinus h) hmaps self_mem_Iic, phiMinus_zero h, hg_d1_zero, zero_mul],
    by rw [derivWithin_twice_comp_on (uniqueDiffOn_Ici 0) (uniqueDiffOn_Iic 0) hg_c2
      (contDiffOn_two_phiMinus h hγ2) hmaps self_mem_Iic, phiMinus_zero h, hg_d2_zero, hg_d1_zero,
      derivWithin_phiMinus h self_mem_Iic, phiMinus_zero h]; field_simp [ha_sub]; ring⟩

private lemma hasDerivWithinAt_primitive_Icc {l : ℝ} (hl : 0 < l) {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Icc 0 l)) {x : ℝ} (hx : x ∈ Icc 0 l) :
    HasDerivWithinAt (fun y ↦ ∫ ξ in (0 : ℝ)..y, ψ ξ) (ψ x) (Icc 0 l) x := by
  let ψe : ℝ → ℝ := IccExtend hl.le (fun t : Icc 0 l ↦ ψ t.1)
  have hψe : Continuous ψe := Continuous.IccExtend
    ((continuousOn_iff_continuous_domRestrict.mp hψ).comp continuous_snd) continuous_id
  have hd : HasDerivWithinAt (fun y ↦ ∫ ξ in (0 : ℝ)..y, ψe ξ) (ψ x) (Icc 0 l) x := by
    have h1 := (intervalIntegral.integral_hasDerivAt_right (hψe.intervalIntegrable 0 x)
      hψe.aestronglyMeasurable.stronglyMeasurableAtFilter hψe.continuousAt).hasDerivWithinAt
      (s := Icc 0 l)
    rwa [show ψe x = ψ x from IccExtend_of_mem hl.le (fun t : Icc 0 l ↦ ψ t.1) hx] at h1
  have heq : EqOn (fun y ↦ ∫ ξ in (0 : ℝ)..y, ψ ξ) (fun y ↦ ∫ ξ in (0 : ℝ)..y, ψe ξ) (Icc 0 l) :=
    fun y hy ↦ intervalIntegral.integral_congr fun ξ hξ ↦ by
      rw [uIcc_of_le hy.1] at hξ
      exact (IccExtend_of_mem hl.le (fun t : Icc 0 l ↦ ψ t.1) ⟨hξ.1, hξ.2.trans hy.2⟩).symm
  exact hd.congr heq (heq hx)

private lemma contDiffOn_two_primitive_Icc {l : ℝ} (hl : 0 < l) {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (Icc 0 l)) :
    ContDiffOn ℝ 2 (fun x ↦ ∫ ξ in (0 : ℝ)..x, ψ ξ) (Icc 0 l) := by
  have huniq := uniqueDiffOn_Icc hl
  rw [show (2 : ℕ∞ω) = (1 : ℕ) + 1 from rfl, contDiffOn_succ_iff_derivWithin huniq]
  exact ⟨fun x hx ↦ (hasDerivWithinAt_primitive_Icc hl hψ.continuousOn hx).differentiableWithinAt,
    by simp, hψ.congr fun x hx ↦
      (hasDerivWithinAt_primitive_Icc hl hψ.continuousOn hx).derivWithin (huniq x hx)⟩

/-- Continuity of the right-boundary ODE forcing term for `auxPieceP` at step `n + 1`. -/
theorem continuousOn_auxPieceP_rhs {a : ℝ} (h : IsCurvilinearHalfStrip a l γ)
    (hsmooth : SmoothDataHyp l γ φ ψ μ₁ μ₂ f) {g : ℝ → ℝ} (n : ℕ)
    (hg : ContDiffOn ℝ 2 g (charIntervalG a l γ n)) (b : ℝ) :
    ContinuousOn (fun ξ ↦ μ₂ ((ξ - l) / a) -
        a ^ 2 * derivWithin (derivWithin g (charIntervalG a l γ n))
          (charIntervalG a l γ n) (2 * l - ξ) -
        b * derivWithin g (charIntervalG a l γ n) (2 * l - ξ) -
        b * partialSndWithin (curvilinearParticularSol a l γ f) (closedStrip l γ) ((ξ - l) / a, l) -
        partialFstWithin (partialFstWithin (curvilinearParticularSol a l γ f) (closedStrip l γ))
          (closedStrip l γ) ((ξ - l) / a, l)) (charIntervalP a l γ (n + 1)) := by
  set w := curvilinearParticularSol a l γ f
  have hw2 :=
    contDiff_two_curvilinearParticularSol h.a_pos h.contDiffOn_gamma h.gamma_lt_l hsmooth.2.2.2.2.2
  have hw2_on : ContDiffOn ℝ ((1 : ℕ) + 1) w univ := hw2.contDiffOn
  have hw1_fst : ContDiffOn ℝ ((0 : ℕ) + 1) (partialFst w) univ := hw2_on.partialFst isOpen_univ
  have huniqG := uniqueDiffOn_charIntervalG h n
  have hG1 := (hg.derivWithin huniqG (m := 1) (by norm_num)).continuousOn
  have hG2 :=
    ((hg.derivWithin huniqG (m := 1) (by norm_num)).derivWithin huniqG (m := 0) le_rfl).continuousOn
  have hmap : Continuous (fun ξ : ℝ ↦ ((ξ - l) / a, l)) := by fun_prop
  have hmem : ∀ ξ ∈ charIntervalP a l γ (n + 1), ((ξ - l) / a, l) ∈ closedStrip l γ :=
    fun _ hξ ↦ (rightBoundary_mem_closedCell h n (sub_l_div_a_mem_Icc_lSeq h hξ)).1
  refine ((((hsmooth.2.2.2.1.comp (by fun_prop) fun _ hξ ↦
      (lSeq_nonneg h n).trans (sub_l_div_a_mem_Icc_lSeq h hξ).1).sub
    (continuousOn_const.mul
      (hG2.comp (by fun_prop) fun _ hξ ↦ two_mul_l_sub_mem_charIntervalG h hξ))).sub
    (continuousOn_const.mul
      (hG1.comp (by fun_prop) fun _ hξ ↦ two_mul_l_sub_mem_charIntervalG h hξ))).sub
    ((continuousOn_const.mul ((hw2_on.partialSnd isOpen_univ).continuousOn.comp hmap.continuousOn
      fun _ _ ↦ mem_univ _)).congr fun ξ hξ ↦ congrArg (b * ·)
      (partialSndWithin_eq_partialSnd_of_contDiffAt (h.uniqueDiffOn_closedStrip _ (hmem ξ hξ))
        ((hw2.contDiffAt : ContDiffAt ℝ 2 w _).of_le (by norm_num))))).sub
    (((hw1_fst.partialFst isOpen_univ).continuousOn.comp hmap.continuousOn
      fun _ _ ↦ mem_univ _).congr fun ξ hξ ↦
      partialFstWithin_twice_eq_of_contDiffAt h.uniqueDiffOn_closedStrip
        (hmem ξ hξ) hw2.contDiffAt)

/-- Twice continuous differentiability of `auxPieceG ... n` and `auxPieceP ... n` on their
respective characteristic intervals. -/
theorem contDiffOn_two_auxPieceGP (h : IsCurvilinearHalfStrip a l γ)
    (hsmooth : SmoothDataHyp l γ φ ψ μ₁ μ₂ f) (b C₁ : ℝ) : ∀ n : ℕ,
      ContDiffOn ℝ 2 (auxPieceG a l b γ φ ψ μ₁ μ₂ f C₁ n) (charIntervalG a l γ n) ∧
      ContDiffOn ℝ 2 (auxPieceP a l b γ φ ψ μ₁ μ₂ f C₁ n) (charIntervalP a l γ n)
  | 0 => by
    have hint := contDiffOn_two_primitive_Icc h.l_pos hsmooth.2.1
    exact ⟨by rw [charIntervalG_zero h]; exact (((hsmooth.1.div_const 2).sub
      (contDiffOn_const.mul hint)).add contDiffOn_const).congr fun x _ ↦ auxPieceG_zero ..,
      by rw [charIntervalP_zero]; exact (((hsmooth.1.div_const 2).add
      (contDiffOn_const.mul hint)).sub contDiffOn_const).congr fun x _ ↦ auxPieceP_zero ..⟩
  | n + 1 => by
    obtain ⟨ihG, ihP⟩ := contDiffOn_two_auxPieceGP h hsmooth b C₁ n; have hγ2 := hsmooth.2.2.2.2.1
    have hG_sub : charIntervalG a l γ (n + 1) ⊆ Iic 0 :=
      fun _ hz ↦ nonpos_of_mem_charIntervalG_succ h hz
    refine ⟨(((hsmooth.2.2.1.comp (contDiffOn_two_phiMinus h hγ2)
          fun _ hz ↦ phiMinus_nonneg h hz).mono hG_sub).sub
        (ihP.comp ((contDiffOn_two_gammaPlus_phiMinus h hγ2).mono hG_sub)
          fun _ hz ↦ gammaPlus_phiMinus_mem_charIntervalP h hz) |>.sub
        ((contDiffOn_two_particular_boundary_trace h hγ2 hsmooth.2.2.2.2.2).mono hG_sub)).congr
        fun z _ ↦ auxPieceG_succ .., ?_⟩
    have h_rhs := continuousOn_auxPieceP_rhs h hsmooth n ihG b; rw [charIntervalP_def] at h_rhs ⊢
    exact (contDiffOn_two_boundaryOdeSol (knotP_lt_succ h (n + 1)) h.a_pos.ne' h_rhs).congr
      fun z _ ↦ auxPieceP_succ ..

private lemma derivWithin_base_piece {l : ℝ} (hl : 0 < l) {φ ψ g : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Icc 0 l)) (hψ : ContDiffOn ℝ 1 ψ (Icc 0 l)) (σ c : ℝ)
    (hg : EqOn g (fun x ↦ φ x / 2 + σ * (∫ ξ in (0 : ℝ)..x, ψ ξ) + c) (Icc 0 l))
    {x : ℝ} (hx : x ∈ Icc 0 l) :
    derivWithin g (Icc 0 l) x = derivWithin φ (Icc 0 l) x / 2 + σ * ψ x ∧
    derivWithin (derivWithin g (Icc 0 l)) (Icc 0 l) x =
      derivWithin (derivWithin φ (Icc 0 l)) (Icc 0 l) x / 2 + σ * derivWithin ψ (Icc 0 l) x := by
  have huniq := uniqueDiffOn_Icc hl; have hprim := contDiffOn_two_primitive_Icc hl hψ
  have hd1 : ∀ y ∈ Icc 0 l, derivWithin g (Icc 0 l) y = derivWithin φ (Icc 0 l) y / 2 + σ * ψ y :=
    fun y hy ↦ by
      rw [derivWithin_congr hg (hg hy), derivWithin_add_const,
        derivWithin_fun_add ((hφ.differentiableOn (by norm_num) y hy).div_const 2)
          ((hprim.differentiableOn (by norm_num) y hy).const_mul σ),
        derivWithin_div_const, derivWithin_const_mul_field,
        (hasDerivWithinAt_primitive_Icc hl hψ.continuousOn hy).derivWithin (huniq y hy)]
  refine ⟨hd1 x hx, ?_⟩
  rw [derivWithin_congr hd1 (hd1 x hx), derivWithin_fun_add (((hφ.derivWithin huniq (m := 1)
    (by norm_num)).differentiableOn one_ne_zero x hx).div_const 2)
    ((hψ.differentiableOn one_ne_zero x hx).const_mul σ),
    derivWithin_div_const, derivWithin_const_mul_field]

/-- First and second `derivWithin` formulas for `auxPieceG ... 0` and `auxPieceP ... 0` on
$[0, l]$. -/
theorem derivWithin_auxPieceGP_zero (h : IsCurvilinearHalfStrip a l γ)
    (hsmooth : SmoothDataHyp l γ φ ψ μ₁ μ₂ f) (b C₁ : ℝ) {x : ℝ} (hx : x ∈ Icc 0 l) :
    (derivWithin (auxPieceG a l b γ φ ψ μ₁ μ₂ f C₁ 0) (charIntervalG a l γ 0) x =
        derivWithin φ (Icc 0 l) x / 2 - (1 / (2 * a)) * ψ x ∧
      derivWithin (derivWithin (auxPieceG a l b γ φ ψ μ₁ μ₂ f C₁ 0) (charIntervalG a l γ 0))
          (charIntervalG a l γ 0) x =
        derivWithin (derivWithin φ (Icc 0 l)) (Icc 0 l) x / 2 -
          (1 / (2 * a)) * derivWithin ψ (Icc 0 l) x) ∧
    (derivWithin (auxPieceP a l b γ φ ψ μ₁ μ₂ f C₁ 0) (charIntervalP a l γ 0) x =
        derivWithin φ (Icc 0 l) x / 2 + (1 / (2 * a)) * ψ x ∧
      derivWithin (derivWithin (auxPieceP a l b γ φ ψ μ₁ μ₂ f C₁ 0) (charIntervalP a l γ 0))
          (charIntervalP a l γ 0) x =
        derivWithin (derivWithin φ (Icc 0 l)) (Icc 0 l) x / 2 +
          (1 / (2 * a)) * derivWithin ψ (Icc 0 l) x) := by
  have hG := derivWithin_base_piece (g := auxPieceG a l b γ φ ψ μ₁ μ₂ f C₁ 0)
    h.l_pos hsmooth.1 hsmooth.2.1 (-(1 / (2 * a))) C₁ (fun y _ ↦ by rw [auxPieceG_zero]; ring) hx
  have hP := derivWithin_base_piece (g := auxPieceP a l b γ φ ψ μ₁ μ₂ f C₁ 0)
    h.l_pos hsmooth.1 hsmooth.2.1 (1 / (2 * a)) (-C₁) (fun y _ ↦ by rw [auxPieceP_zero]; ring) hx
  rw [charIntervalG_zero h, charIntervalP_zero]
  exact ⟨⟨by linarith [hG.1], by linarith [hG.2]⟩, hP⟩

/-- Boundary ODE satisfied by `auxPieceP ... (k + 1)` on `charIntervalP a l γ (k + 1)`. -/
theorem auxPieceP_succ_ode_at_knot (h : IsCurvilinearHalfStrip a l γ)
    (hsmooth : SmoothDataHyp l γ φ ψ μ₁ μ₂ f) (b C₁ : ℝ) (k : ℕ) {z : ℝ}
    (hz : z ∈ charIntervalP a l γ (k + 1)) :
    a ^ 2 * derivWithin (derivWithin (auxPieceP a l b γ φ ψ μ₁ μ₂ f C₁ (k + 1))
        (charIntervalP a l γ (k + 1))) (charIntervalP a l γ (k + 1)) z +
      b * derivWithin (auxPieceP a l b γ φ ψ μ₁ μ₂ f C₁ (k + 1)) (charIntervalP a l γ (k + 1)) z =
      μ₂ ((z - l) / a) - a ^ 2 * derivWithin (derivWithin (auxPieceG a l b γ φ ψ μ₁ μ₂ f C₁ k)
          (charIntervalG a l γ k)) (charIntervalG a l γ k) (2 * l - z) -
        b * derivWithin (auxPieceG a l b γ φ ψ μ₁ μ₂ f C₁ k) (charIntervalG a l γ k) (2 * l - z) -
        b * partialSndWithin (curvilinearParticularSol a l γ f) (closedStrip l γ) ((z - l) / a, l) -
        partialFstWithin (partialFstWithin (curvilinearParticularSol a l γ f) (closedStrip l γ))
          (closedStrip l γ) ((z - l) / a, l) := by
  have h_rhs :=
    continuousOn_auxPieceP_rhs h hsmooth k (contDiffOn_two_auxPieceGP h hsmooth b C₁ k).1 b
  rw [charIntervalP_def] at h_rhs
  have heq : EqOn (auxPieceP a l b γ φ ψ μ₁ μ₂ f C₁ (k + 1)) _ (charIntervalP a l γ (k + 1)) :=
    fun y _ ↦ auxPieceP_succ ..
  rw [derivWithin_congr (fun y hy ↦ derivWithin_congr heq (heq hy))
      (derivWithin_congr heq (heq hz)),
    derivWithin_congr heq (heq hz), charIntervalP_def]
  exact boundaryOdeSol_ode (knotP_lt_succ h (k + 1)) h.a_pos.ne' h_rhs z hz

end PiecewiseRegularity

end Papers.arxiv_2507_08859
