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

public import Papers.arxiv_2507_08859.AuxiliaryJumps
public import Papers.arxiv_2507_08859.AuxiliaryPieces
public import Papers.arxiv_2507_08859.AuxiliaryProblem
public import Papers.arxiv_2507_08859.CellDAlembert
public import Papers.arxiv_2507_08859.CharacteristicCells
public import Papers.arxiv_2507_08859.CharacteristicReflections
public import Papers.arxiv_2507_08859.CurvilinearDomain
public import Papers.arxiv_2507_08859.DiscontinuousPart
public import Papers.arxiv_2507_08859.DiscontinuousPieces
public import Papers.arxiv_2507_08859.DuhamelExtension
public import Papers.arxiv_2507_08859.PiecewiseGluing
public import Papers.arxiv_2507_08859.WaveParticular

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Main Problem: Classical Solutions and Physically Correct Impact Solutions

This module formalizes Sections 4 and 5 of Korzyuk, Rudzko, and Kolyachko (`arXiv:2507.08859v1`,
pp. 7–9):

1. Characteristic jump locus $\Gamma$ (`charSetΓ`) and equivalence between solving
   $(\partial_t^2 - a^2 \partial_x^2) u = f$ on $Q \setminus \Gamma$ and on all tridiagonal open
   partition cells $Q^{(i, j)}$ ($|i - j| \le 1$).
2. Classical solution in the sense of Definition 1 (`IsClassicalSol`), explicit construction
   `classicalSol`, existence/uniqueness/solvability equivalence **Theorem 2**, **Remark 1**
   (non-uniqueness without fixing $C^{(0)}, C^{(2)}, \dots$, including when only positive even
   indices $i \in \mathrm{Even}[\mathbb{N}]$ are fixed), and **Remark 2** (uniqueness once
   $C^{(i)}$ is fixed for all $i \in \mathrm{Even}[\mathbb{N} \cup \{0\}]$).
3. Physically correct longitudinal-impact solution (`IsPhysicallyCorrectSol`), physical jump
   constants `physicalJumpConst` (Eq. (44)), **Theorem 3** (existence, uniqueness, and
   characteristic velocity jump propagation along odd reflected and even left-going
   characteristics), and **Assertion 8** (counterexample `printed_assertion_8_counterexample`
   showing that vanishing of $\gamma'(r_j)$ for $j \in \mathrm{Even}[\mathbb{N}]$ is insufficient,
   together with the repaired sufficient condition `assertion_8_repaired` for
   $j \in \mathrm{Odd}[\mathbb{N}]$).

## Source correspondence

* `KRK_preprint_vesti.tex` (`arXiv:2507.08859v1`):
  * Section 4, Definition 1, Eqs. (31)–(33), Theorem 2, Remarks 1–2 (pp. 7–8, lines 342–424).
  * Section 5, Assertion 8, Theorem 3, Eq. (44) (pp. 8–9, lines 425–471).

## Formalization Notes

* Section 4, Remarks 1 & 2 (p. 8, lines 421–423): the text writes $i \in \mathrm{Even}[\mathbb{N}]$
  where $i \in \mathrm{Even}[\mathbb{N} \cup \{0\}]$ is required because $C^{(0)}$ governs the
  initial shock along $x = l - a t$ (`remark1_even_pos_counterexample`, `remark2_unique_of_even_C`).
* Section 5, Assertion 8 (p. 8, line 427): the text assumes $D\gamma(r_j) = 0$ for
  $j \in \mathrm{Even}[\mathbb{N}]$, whereas Eq. (44) depends on $\gamma'(r_{2j-1})$ at odd
  indices (`printed_assertion_8_counterexample`, `assertion_8_repaired`).
-/

public section

namespace Papers.arxiv_2507_08859

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Interval Topology

/-! ### 1. Characteristic Jump Locus $\Gamma$ and Cell Decomposition of $Q \setminus \Gamma$ -/

section CharacteristicJumpSet

/-- Characteristic discontinuity set $\Gamma \subset \overline{Q}$ consisting of all right-going
characteristics $x - a t = \gamma_-(r_i)$ ($i \ge 0$, including $x = a t$ at $i = 0$) and all
left-going characteristics $x + a t = l + a l_j$ ($j \ge 0$) (Section 4, p. 7, line 342). -/
def charSetΓ (a l : ℝ) (γ : ℝ → ℝ) : Set (ℝ × ℝ) :=
  { q ∈ closedStrip l γ |
    (∃ i : ℕ, q.2 - a * q.1 = knotG a l γ (i + 1)) ∨
    (∃ j : ℕ, q.2 + a * q.1 = knotP a l γ (j + 1)) }

/-- Definitional unfolding of `Papers.arxiv_2507_08859.charSetΓ`. -/
theorem charSetΓ_def (a l : ℝ) (γ : ℝ → ℝ) :
    charSetΓ a l γ =
      { q ∈ closedStrip l γ |
        (∃ i : ℕ, q.2 - a * q.1 = knotG a l γ (i + 1)) ∨
        (∃ j : ℕ, q.2 + a * q.1 = knotP a l γ (j + 1)) } := by
  rfl

@[simp, grind =]
theorem mem_charSetΓ_iff {a l : ℝ} {γ : ℝ → ℝ} {q : ℝ × ℝ} :
    q ∈ charSetΓ a l γ ↔
      q ∈ closedStrip l γ ∧
      ((∃ i : ℕ, q.2 - a * q.1 = knotG a l γ (i + 1)) ∨
       (∃ j : ℕ, q.2 + a * q.1 = knotP a l γ (j + 1))) := by
  exact Iff.rfl

variable {a l : ℝ} {γ : ℝ → ℝ}

/-- Every open partition cell `interiorCell a l γ i j` is disjoint from $\Gamma$ and contained in
$Q \setminus \Gamma$. -/
theorem interiorCell_subset_openStrip_diff_charSetΓ (h : IsCurvilinearHalfStrip a l γ) (i j : ℕ) :
    interiorCell a l γ i j ⊆ openStrip l γ \ charSetΓ a l γ := by
  intro q hq
  refine ⟨hq.1, fun hγ ↦ ?_⟩
  rcases (mem_charSetΓ_iff.mp hγ).2 with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hmem : knotG a l γ (m + 1) ∈ Ioo (knotG a l γ (i + 1)) (knotG a l γ i) := hm ▸ hq.2.1
    have hlt1 : i < m + 1 := (strictAnti_knotG h).lt_iff_gt.mp hmem.2
    have hlt2 : m + 1 < i + 1 := (strictAnti_knotG h).lt_iff_gt.mp hmem.1
    omega
  · have hmem : knotP a l γ (m + 1) ∈ Ioo (knotP a l γ j) (knotP a l γ (j + 1)) := hm ▸ hq.2.2
    have hlt1 : j < m + 1 := (strictMono_knotP h).lt_iff_lt.mp hmem.1
    have hlt2 : m + 1 < j + 1 := (strictMono_knotP h).lt_iff_lt.mp hmem.2
    omega

/-- Every point of $Q \setminus \Gamma$ lies in some tridiagonal open cell `interiorCell a l γ i j`
with $|i - j| \le 1$. -/
theorem openStrip_diff_charSetΓ_subset_iUnion_tridiag_interiorCell
    (h : IsCurvilinearHalfStrip a l γ) :
    openStrip l γ \ charSetΓ a l γ ⊆
      ⋃ (i : ℕ) (j : ℕ) (_ : |(i : ℤ) - (j : ℤ)| ≤ 1), interiorCell a l γ i j := by
  intro q ⟨hq_open, hq_notΓ⟩
  have hq_cl : q ∈ ⋃ (i : ℕ) (j : ℕ) (_ : |(i : ℤ) - (j : ℤ)| ≤ 1), closedCell a l γ i j := by
    rw [iUnion_tridiag_closedCell h]; exact openStrip_subset_closedStrip hq_open
  obtain ⟨i, j, hij, hq_cell⟩ := by simpa only [mem_iUnion] using hq_cl
  have hnotG : ∀ m : ℕ, q.2 - a * q.1 ≠ knotG a l γ (m + 1) :=
    fun m hm ↦ hq_notΓ (mem_charSetΓ_iff.mpr ⟨hq_cell.1, Or.inl ⟨m, hm⟩⟩)
  have hnotP : ∀ m : ℕ, q.2 + a * q.1 ≠ knotP a l γ (m + 1) :=
    fun m hm ↦ hq_notΓ (mem_charSetΓ_iff.mpr ⟨hq_cell.1, Or.inr ⟨m, hm⟩⟩)
  have hG_icc : q.2 - a * q.1 ∈ Icc (knotG a l γ (i + 1)) (knotG a l γ i) :=
    charIntervalG_def .. ▸ hq_cell.2.1
  have hP_icc : q.2 + a * q.1 ∈ Icc (knotP a l γ j) (knotP a l γ (j + 1)) :=
    charIntervalP_def .. ▸ hq_cell.2.2
  have hG_oo : q.2 - a * q.1 ∈ Ioo (knotG a l γ (i + 1)) (knotG a l γ i) := by
    refine ⟨lt_of_le_of_ne hG_icc.1 (Ne.symm (hnotG i)), lt_of_le_of_ne hG_icc.2 ?_⟩
    cases i with
    | zero => rw [knotG_zero]; obtain ⟨ht0, _, hxl⟩ := hq_open; nlinarith [h.a_pos]
    | succ m => exact hnotG m
  have hP_oo : q.2 + a * q.1 ∈ Ioo (knotP a l γ j) (knotP a l γ (j + 1)) := by
    refine ⟨lt_of_le_of_ne hP_icc.1 ?_, lt_of_le_of_ne hP_icc.2 (hnotP j)⟩
    cases j with
    | zero =>
      rw [knotP_zero]; obtain ⟨ht0, hγx, _⟩ := hq_open
      have hgp := (strictMonoOn_gammaPlus h) self_mem_Ici ht0.le ht0
      rw [gammaPlus_apply, gammaPlus_apply, h.gamma_zero, mul_zero, add_zero] at hgp
      linarith
    | succ m => exact Ne.symm (hnotP m)
  exact mem_iUnion₂.mpr ⟨i, j, mem_iUnion.mpr ⟨hij, hq_open, hG_oo, hP_oo⟩⟩

/-- The wave equation on $Q \setminus \Gamma$ is equivalent to the wave equation on all
tridiagonal open partition cells $Q^{(i, j)}$ ($|i - j| \le 1$). -/
theorem waveOp_eq_zero_on_openStrip_diff_charSetΓ_iff (h : IsCurvilinearHalfStrip a l γ)
    (u₂ : ℝ × ℝ → ℝ) :
    (∀ q ∈ openStrip l γ \ charSetΓ a l γ, waveOp a u₂ q = 0) ↔
      (∀ i j : ℕ, |(i : ℤ) - (j : ℤ)| ≤ 1 → ∀ p ∈ interiorCell a l γ i j, waveOp a u₂ p = 0) := by
  refine ⟨fun hΓ i j _ p hp ↦ hΓ p (interiorCell_subset_openStrip_diff_charSetΓ h i j hp),
    fun hcell q hq ↦ ?_⟩
  obtain ⟨i, j, hij, hp⟩ := by
    simpa only [mem_iUnion] using openStrip_diff_charSetΓ_subset_iUnion_tridiag_interiorCell h hq
  exact hcell i j hij q hp

end CharacteristicJumpSet

/-! ### 2. Classical Solution (Definition 1), Theorem 2, and Remarks 1–2 -/

section Theorem2AndRemarks

/-- **Definition 1** (`arXiv:2507.08859v1`, Section 4, p. 7, lines 344–356): a function $u$ is a
*classical solution* of the mixed problem (1)–(4) with characteristic velocity jump parameters
$(C^{(i)})_{i \ge 0}$ if $u = u_1 + u_2$ on $\overline{Q}$, where $u_1$ is a classical
$C^2(\overline{Q})$ solution of the auxiliary problem ($v = 0$) and $u_2$ is a piecewise
$C^2(\overline{Q^{(i, j)}})$ solution of the homogeneous problem satisfying the characteristic
conjugation and jump conditions (31)–(33). -/
def IsClassicalSol (a l b : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (C : ℕ → ℝ)
    (u : ℝ × ℝ → ℝ) : Prop :=
  ∃ u₁ u₂ : ℝ × ℝ → ℝ,
    (∀ q ∈ closedStrip l γ, u q = u₁ q + u₂ q) ∧
    IsClassicalAuxSol a l b γ φ ψ μ₁ μ₂ f u₁ ∧
    IsDiscontinuousSol a l b γ C u₂

/-- Definitional unfolding of `Papers.arxiv_2507_08859.IsClassicalSol`. -/
theorem IsClassicalSol_def (a l b : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (C : ℕ → ℝ)
    (u : ℝ × ℝ → ℝ) :
    IsClassicalSol a l b γ φ ψ μ₁ μ₂ f C u ↔
      ∃ u₁ u₂ : ℝ × ℝ → ℝ,
        (∀ q ∈ closedStrip l γ, u q = u₁ q + u₂ q) ∧
        IsClassicalAuxSol a l b γ φ ψ μ₁ μ₂ f u₁ ∧
        IsDiscontinuousSol a l b γ C u₂ := by
  exact Iff.rfl

@[simp, grind =]
theorem isClassicalSol_iff {a l b : ℝ} {γ φ ψ μ₁ μ₂ : ℝ → ℝ} {f : ℝ × ℝ → ℝ} {C : ℕ → ℝ}
    {u : ℝ × ℝ → ℝ} :
    IsClassicalSol a l b γ φ ψ μ₁ μ₂ f C u ↔
      ∃ u₁ u₂ : ℝ × ℝ → ℝ,
        (∀ q ∈ closedStrip l γ, u q = u₁ q + u₂ q) ∧
        IsClassicalAuxSol a l b γ φ ψ μ₁ μ₂ f u₁ ∧
        IsDiscontinuousSol a l b γ C u₂ := by
  exact Iff.rfl

/-- Explicit analytical classical solution $u = u_1 + u_2$ constructed in Theorems 1 and 2
(Eqs. (9), (11)–(15), (18)–(19), (34)–(37)). -/
noncomputable def classicalSol (a l b : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (C : ℕ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  auxSol a l b γ φ ψ μ₁ μ₂ f 0 p + discontinuousPart a l b γ C p

/-- Definitional unfolding of `Papers.arxiv_2507_08859.classicalSol`. -/
theorem classicalSol_def (a l b : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (C : ℕ → ℝ)
    (p : ℝ × ℝ) :
    classicalSol a l b γ φ ψ μ₁ μ₂ f C p =
      auxSol a l b γ φ ψ μ₁ μ₂ f 0 p + discontinuousPart a l b γ C p := by
  rfl

variable {a l : ℝ} {γ φ ψ μ₁ μ₂ : ℝ → ℝ} {f : ℝ × ℝ → ℝ}

/-- **Theorem 2 (existence)**: Under `IsCurvilinearHalfStrip`, `SmoothDataHyp`, and
`MatchingConds`, `classicalSol a l b γ φ ψ μ₁ μ₂ f C` is a classical solution in the sense of
Definition 1 (`IsClassicalSol`). -/
theorem classicalSol_isClassicalSol {b : ℝ} (h : IsCurvilinearHalfStrip a l γ)
    (hsmooth : SmoothDataHyp l γ φ ψ μ₁ μ₂ f) (hmatch : MatchingConds a l b γ φ ψ μ₁ μ₂ f)
    (C : ℕ → ℝ) :
    IsClassicalSol a l b γ φ ψ μ₁ μ₂ f C (classicalSol a l b γ φ ψ μ₁ μ₂ f C) := by
  obtain ⟨_, _, _, _, hγ2, _⟩ := smoothDataHyp_iff.mp hsmooth
  exact isClassicalSol_iff.mpr ⟨auxSol a l b γ φ ψ μ₁ μ₂ f 0, discontinuousPart a l b γ C,
    fun _ _ ↦ rfl, auxSol_isClassicalAuxSol a l b γ φ ψ μ₁ μ₂ f h hsmooth hmatch 0,
    isDiscontinuousSol_discontinuousPart h hγ2 b C⟩

/-- **Theorem 2 (uniqueness for fixed $C$ and necessity of matching conditions)**: Under
`IsCurvilinearHalfStrip` and `SmoothDataHyp`, any solution `u` satisfying `IsClassicalSol` with
parameters `C` agrees with `classicalSol a l b γ φ ψ μ₁ μ₂ f C` everywhere on $\overline{Q}$,
and forces `MatchingConds` (Eqs. (25)–(28)) to hold. -/
theorem classicalSol_eqOn_of_isClassicalSol (h : IsCurvilinearHalfStrip a l γ)
    (hsmooth : SmoothDataHyp l γ φ ψ μ₁ μ₂ f) {b : ℝ} {C : ℕ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsClassicalSol a l b γ φ ψ μ₁ μ₂ f C u) :
    EqOn u (classicalSol a l b γ φ ψ μ₁ μ₂ f C) (closedStrip l γ) ∧
      MatchingConds a l b γ φ ψ μ₁ μ₂ f := by
  obtain ⟨_, _, _, _, hγ2, _⟩ := smoothDataHyp_iff.mp hsmooth
  obtain ⟨u₁, u₂, hsum, hu₁, hu₂⟩ := isClassicalSol_iff.mp hu
  obtain ⟨heq₁, hmatch⟩ := classicalAuxSol_eqOn_auxSol a l b γ φ ψ μ₁ μ₂ f h hsmooth hu₁ 0
  have heq₂ := eq_discontinuousPart_of_isDiscontinuousSol h hγ2 hu₂
  refine ⟨fun q hq ↦ ?_, hmatch⟩
  rw [hsum q hq, heq₁ hq, heq₂ hq, classicalSol_def]

/-- **Theorem 2 (solvability equivalence)**: Under `IsCurvilinearHalfStrip` and `SmoothDataHyp`,
a classical solution in the sense of Definition 1 exists for prescribed $(C^{(i)})$ if and only if
the corner matching conditions (25)–(28) (`MatchingConds`) hold. -/
theorem exists_classicalSol_iff (h : IsCurvilinearHalfStrip a l γ)
    (hsmooth : SmoothDataHyp l γ φ ψ μ₁ μ₂ f) (b : ℝ) (C : ℕ → ℝ) :
    (∃ u : ℝ × ℝ → ℝ, IsClassicalSol a l b γ φ ψ μ₁ μ₂ f C u) ↔
      MatchingConds a l b γ φ ψ μ₁ μ₂ f :=
  ⟨fun ⟨_, hu⟩ ↦ (classicalSol_eqOn_of_isClassicalSol h hsmooth hu).2,
   fun hm ↦ ⟨classicalSol a l b γ φ ψ μ₁ μ₂ f C,
     classicalSol_isClassicalSol h hsmooth hm C⟩⟩

/-- Every classical solution $u$ in the sense of Definition 1 satisfies the inhomogeneous wave
equation $(\partial_t^2 - a^2 \partial_x^2) u = f$ in the standard sense on $Q \setminus \Gamma$,
as well as the initial displacement $u(0, x) = \varphi(x)$ and left boundary condition
$u(t, \gamma(t)) = \mu_1(t)$ (Section 4, p. 7, line 342). -/
theorem isClassicalSol_waveOp_and_dirichlet (h : IsCurvilinearHalfStrip a l γ)
    (hsmooth : SmoothDataHyp l γ φ ψ μ₁ μ₂ f) {b : ℝ} {C : ℕ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsClassicalSol a l b γ φ ψ μ₁ μ₂ f C u) :
    (∀ q ∈ openStrip l γ \ charSetΓ a l γ, waveOp a u q = f q) ∧
    (∀ x ∈ Icc 0 l, u (0, x) = φ x) ∧
    (∀ t ∈ Ici 0, u (t, γ t) = μ₁ t) := by
  obtain ⟨_, _, _, _, hγ2, _⟩ := smoothDataHyp_iff.mp hsmooth
  obtain ⟨u₁, u₂, hsum, hu₁, hu₂⟩ := isClassicalSol_iff.mp hu
  obtain ⟨hu₁_c2, hu₁_wave, hu₁_init, hu₁_left, _⟩ := isClassicalAuxSol_iff.mp hu₁
  obtain ⟨hu₂_c2, hu₂_wave, hu₂_init, _, hu₂_left, _, _⟩ := isDiscontinuousSol_iff.mp hu₂
  refine ⟨fun q hq ↦ ?_, fun x hx ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨i, j, hij, hp⟩ := by
      simpa only [mem_iUnion] using openStrip_diff_charSetΓ_subset_iUnion_tridiag_interiorCell h hq
    have hopen_cell := isOpen_interiorCell h i j
    have hsub_cl : interiorCell a l γ i j ⊆ closedStrip l γ :=
      fun _ hr ↦ (interiorCell_subset_closedCell hr).1
    have hu₁_cell : ContDiffOn ℝ 2 u₁ (interiorCell a l γ i j) := hu₁_c2.mono hsub_cl
    have hu₂_cell : ContDiffOn ℝ 2 u₂ (interiorCell a l γ i j) :=
      (hu₂_c2 i j hij).mono interiorCell_subset_closedCell
    have heq_cell : EqOn u (fun r ↦ u₁ r + u₂ r) (interiorCell a l γ i j) :=
      fun r hr ↦ hsum r (hsub_cl hr)
    rw [← waveOpWithin_eq_waveOp_of_isOpen_subset Subset.rfl hopen_cell
          ((hu₁_cell.add hu₂_cell).congr
            (fun (_ : ℝ × ℝ) (hr : _ ∈ interiorCell a l γ i j) ↦ heq_cell hr)) hp,
      waveOpWithin_congr heq_cell hp,
      waveOpWithin_eq_waveOp_of_isOpen_subset Subset.rfl hopen_cell
        (hu₁_cell.add hu₂_cell) hp,
      waveOp_add (hu₁_cell.contDiffAt (hopen_cell.mem_nhds hp))
        (hu₂_cell.contDiffAt (hopen_cell.mem_nhds hp)),
      hu₁_wave q hq.1, hu₂_wave i j hij q hp, add_zero]
  · have h0x : ((0 : ℝ), x) ∈ closedStrip l γ := ⟨le_rfl, by rw [h.gamma_zero]; exact hx.1, hx.2⟩
    rw [hsum _ h0x, (hu₁_init x hx).1, hu₂_init x hx, add_zero]
  · have htγ : (t, γ t) ∈ closedStrip l γ := ⟨ht, le_rfl, (h.gamma_lt_l t ht).le⟩
    rw [hsum _ htγ, hu₁_left t ht, hu₂_left t ht, add_zero]

private lemma jumpPiece_eq_of_even_C_eq (a l b : ℝ) (γ : ℝ → ℝ) {C₁ C₂ : ℕ → ℝ}
    (heven : ∀ k : ℕ, C₁ (2 * k) = C₂ (2 * k)) :
    ∀ n : ℕ, jumpPieceG a l b γ C₁ n = jumpPieceG a l b γ C₂ n ∧
      jumpPieceP a l b γ C₁ n = jumpPieceP a l b γ C₂ n
  | 0 => ⟨funext fun x ↦ by simp, funext fun x ↦ by simp⟩
  | n + 1 => by
    obtain ⟨hg, hp⟩ := jumpPiece_eq_of_even_C_eq a l b γ heven n
    refine ⟨funext fun z ↦ by rw [jumpPieceG_succ, jumpPieceG_succ, hp], funext fun z ↦ ?_⟩
    have hc_eq : C₁ n * oddIndicator (n + 1) = C₂ n * oddIndicator (n + 1) := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [show k + k = 2 * k by ring, heven k]
      · simp
    rw [jumpPieceP_succ, jumpPieceP_succ, hp, hg]
    congr 2; linear_combination a⁻¹ * hc_eq

/-- **Remark 2 (repaired for $i \in \mathrm{Even}[\mathbb{N} \cup \{0\}]$)**: Any choice of the
even-indexed constants $C^{(2k)}$ ($k \ge 0$) uniquely determines the classical solution of
Definition 1 on $\overline{Q}$ (odd-indexed constants $C^{(2k+1)}$ have no effect because
$\chi_{\mathrm{Odd}}(2k + 2) = 0$). -/
theorem remark2_unique_of_even_C (h : IsCurvilinearHalfStrip a l γ)
    (hsmooth : SmoothDataHyp l γ φ ψ μ₁ μ₂ f) {b : ℝ} {C₁ C₂ : ℕ → ℝ}
    (heven : ∀ k : ℕ, C₁ (2 * k) = C₂ (2 * k)) {u₁ u₂ : ℝ × ℝ → ℝ}
    (hu₁ : IsClassicalSol a l b γ φ ψ μ₁ μ₂ f C₁ u₁)
    (hu₂ : IsClassicalSol a l b γ φ ψ μ₁ μ₂ f C₂ u₂) :
    EqOn u₁ u₂ (closedStrip l γ) := by
  have h1 := (classicalSol_eqOn_of_isClassicalSol h hsmooth hu₁).1
  have h2 := (classicalSol_eqOn_of_isClassicalSol h hsmooth hu₂).1
  have hp_eq : discontinuousPart a l b γ C₁ = discontinuousPart a l b γ C₂ := by
    ext q; rw [discontinuousPart_def, discontinuousPart_def, jumpProfileG_def, jumpProfileG_def,
      jumpProfileP_def, jumpProfileP_def]
    have hG : jumpPieceG a l b γ C₁ = jumpPieceG a l b γ C₂ :=
      funext fun i ↦ (jumpPiece_eq_of_even_C_eq a l b γ heven i).1
    have hP : jumpPieceP a l b γ C₁ = jumpPieceP a l b γ C₂ :=
      funext fun j ↦ (jumpPiece_eq_of_even_C_eq a l b γ heven j).2
    rw [hG, hP]
  intro q hq
  rw [h1 hq, h2 hq, classicalSol_def, classicalSol_def, hp_eq]

/-- **Remark 1 & Remark 2 boundary-case counterexample**: fixing $C^{(i)}$ only for positive
even indices $i \in \mathrm{Even}[\mathbb{N}]$ (omitting $i = 0$) does NOT uniquely determine the
classical solution of Definition 1: for $a = l = b = 1$ and zero data, $C^{(0)} = 0$ and
$C^{(0)} = 1$ produce two classical solutions agreeing on all $i > 0$ that differ strictly at
$(1/2, 1) \in \overline{Q}$. -/
theorem remark1_even_pos_counterexample :
    ∃ (a l b : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (C₁ C₂ : ℕ → ℝ) (u₁ u₂ : ℝ × ℝ → ℝ),
      IsCurvilinearHalfStrip a l γ ∧ SmoothDataHyp l γ φ ψ μ₁ μ₂ f ∧
      (∀ i : ℕ, 0 < i → Even i → C₁ i = C₂ i) ∧
      IsClassicalSol a l b γ φ ψ μ₁ μ₂ f C₁ u₁ ∧
      IsClassicalSol a l b γ φ ψ μ₁ μ₂ f C₂ u₂ ∧
      ∃ p ∈ closedStrip l γ, u₁ p ≠ u₂ p := by
  let γ : ℝ → ℝ := fun _ ↦ 0
  let z0 : ℝ → ℝ := fun _ ↦ 0
  let f0 : ℝ × ℝ → ℝ := fun _ ↦ 0
  let C₁ : ℕ → ℝ := fun _ ↦ 0
  let C₂ : ℕ → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hstrip := isCurvilinearHalfStrip_zero zero_lt_one zero_lt_one
  have hsmooth : SmoothDataHyp 1 γ z0 z0 z0 z0 f0 :=
    smoothDataHyp_iff.mpr
      ⟨contDiffOn_const, contDiffOn_const, contDiffOn_const, continuousOn_const, contDiffOn_const,
       contDiffOn_const⟩
  have hmatch : MatchingConds 1 1 1 γ z0 z0 z0 z0 f0 :=
    matchingConds_iff.mpr ⟨by simp [z0], by simp [z0, γ], by simp [z0, γ, f0], by simp [z0, f0]⟩
  have hp_mem : ((1 / 2 : ℝ), (1 : ℝ)) ∈ closedCell 1 1 γ 0 1 := by
    refine rightBoundary_mem_closedCell hstrip 0 ?_
    rw [lSeq_succ, lSeq_zero, rSeq_zero]; norm_num [γ]
  have hdiff : classicalSol 1 1 1 γ z0 z0 z0 z0 f0 C₁ (1 / 2, 1) ≠
      classicalSol 1 1 1 γ z0 z0 z0 z0 f0 C₂ (1 / 2, 1) := by
    rw [classicalSol_def, classicalSol_def,
      discontinuousPart_eq_discontinuousCell hstrip 1 C₁ 0 1 hp_mem,
      discontinuousPart_eq_discontinuousCell hstrip 1 C₂ 0 1 hp_mem,
      discontinuousCell_def, discontinuousCell_def,
      funext (jumpPieceG_zero 1 1 1 γ C₁), funext (jumpPieceG_zero 1 1 1 γ C₂),
      jumpPieceP_succ, jumpPieceP_succ,
      funext (jumpPieceP_zero 1 1 1 γ C₁), funext (jumpPieceP_zero 1 1 1 γ C₂), knotP_one]
    dsimp only [γ, C₁, C₂]
    rw [funext (jumpPieceG_zero 1 1 1 (fun _ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ))),
      funext (jumpPieceG_zero 1 1 1 (fun _ ↦ (0 : ℝ)) (fun i ↦ if i = 0 then (1 : ℝ) else 0))]
    simp only [↓reduceIte, oddIndicator_one, mul_zero, zero_mul, add_zero, zero_add,
      inv_one, one_mul]
    rw [boundaryOdeSol_def, boundaryOdeSol_def]
    simp only [one_div]
    norm_num
    have hpos : 0 < ∫ x in -(1 / 2 : ℝ)..0, Real.exp x :=
      intervalIntegral.integral_pos (by norm_num) (by fun_prop)
        (fun x _ ↦ (Real.exp_pos _).le) ⟨0, ⟨by norm_num, le_rfl⟩, Real.exp_pos _⟩
    linarith
  refine ⟨1, 1, 1, γ, z0, z0, z0, z0, f0, C₁, C₂,
    classicalSol 1 1 1 γ z0 z0 z0 z0 f0 C₁, classicalSol 1 1 1 γ z0 z0 z0 z0 f0 C₂,
    hstrip, hsmooth, fun i hi _ ↦ by simp [C₁, C₂, hi.ne'],
    classicalSol_isClassicalSol hstrip hsmooth hmatch C₁,
    classicalSol_isClassicalSol hstrip hsmooth hmatch C₂,
    (1 / 2, 1), hp_mem.1, hdiff⟩

end Theorem2AndRemarks

/-! ### 3. Physically Correct Longitudinal-Impact Solutions (Section 5, Theorem 3, Assertion 8) -/

section PhysicallyCorrectSolutions

/-- Physical jump constants $C^{(i)}$ determined by the initial right-end impact velocity jump
$v$ and the successive reflection factors $\frac{a + \gamma'(r_{2j+1})}{a - \gamma'(r_{2j+1})}$ at
the left moving boundary $x = \gamma(t)$ (`arXiv:2507.08859v1`, Section 5, Eq. (44), p. 8,
line 435). -/
noncomputable def physicalJumpConst (a l : ℝ) (γ : ℝ → ℝ) (v : ℝ) (i : ℕ) : ℝ :=
  if Even i then
    v * ∏ j ∈ Finset.range (i / 2),
      (a + derivWithin γ (Ici 0) (rSeq a l γ (2 * j + 1))) /
        (a - derivWithin γ (Ici 0) (rSeq a l γ (2 * j + 1)))
  else 0

/-- Definitional unfolding of `Papers.arxiv_2507_08859.physicalJumpConst`. -/
theorem physicalJumpConst_def (a l : ℝ) (γ : ℝ → ℝ) (v : ℝ) (i : ℕ) :
    physicalJumpConst a l γ v i =
      if Even i then
        v * ∏ j ∈ Finset.range (i / 2),
          (a + derivWithin γ (Ici 0) (rSeq a l γ (2 * j + 1))) /
            (a - derivWithin γ (Ici 0) (rSeq a l γ (2 * j + 1)))
      else 0 := by
  rfl

@[simp]
theorem physicalJumpConst_zero (a l : ℝ) (γ : ℝ → ℝ) (v : ℝ) :
    physicalJumpConst a l γ v 0 = v := by
  simp [physicalJumpConst_def]

@[simp]
theorem physicalJumpConst_two_mul (a l : ℝ) (γ : ℝ → ℝ) (v : ℝ) (k : ℕ) :
    physicalJumpConst a l γ v (2 * k) =
      v * ∏ j ∈ Finset.range k,
        (a + derivWithin γ (Ici 0) (rSeq a l γ (2 * j + 1))) /
          (a - derivWithin γ (Ici 0) (rSeq a l γ (2 * j + 1))) := by
  simp [physicalJumpConst_def]

@[simp]
theorem physicalJumpConst_two_mul_add_one (a l : ℝ) (γ : ℝ → ℝ) (v : ℝ) (k : ℕ) :
    physicalJumpConst a l γ v (2 * k + 1) = 0 := by
  simp [physicalJumpConst_def, Nat.not_even_iff_odd.mpr ⟨k, rfl⟩]

theorem physicalJumpConst_two_mul_succ (a l : ℝ) (γ : ℝ → ℝ) (v : ℝ) (k : ℕ) :
    physicalJumpConst a l γ v (2 * (k + 1)) =
      physicalJumpConst a l γ v (2 * k) *
        ((a + derivWithin γ (Ici 0) (rSeq a l γ (2 * k + 1))) /
          (a - derivWithin γ (Ici 0) (rSeq a l γ (2 * k + 1)))) := by
  rw [physicalJumpConst_two_mul, physicalJumpConst_two_mul, Finset.prod_range_succ]; ring

/-- **Physically correct classical solution** (`arXiv:2507.08859v1`, Section 5, pp. 8–9,
lines 425–471): a classical solution $u = u_1 + u_2$ in the sense of Definition 1 such that:
1. At the initial impact instant $t = 0$ at $x = l$, the post-impact velocity in cell $(0, 1)$
   equals $\psi(l) + v$ (equivalently $[(\partial_t u)^+ - (\partial_t u)^-](t, x = l - a t) = v$,
   Eq. (2) and line 441).
2. At every positive right-boundary reflection time $t = l_{m+1} > 0$ ($m \in \mathbb{N}$), no
   unphysical external impact impulse is injected at $x = l$, i.e., $\partial_t u_2(t, l)$ is
   continuous across $(l_{m+1}, l)$ between $\overline{Q^{(m, m+1)}}$ and
   $\overline{Q^{(m+1, m+2)}}$ (lines 448–470). -/
def IsPhysicallyCorrectSol (a l b : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (v : ℝ)
    (u : ℝ × ℝ → ℝ) : Prop :=
  ∃ C : ℕ → ℝ,
    IsClassicalSol a l b γ φ ψ μ₁ μ₂ f C u ∧
    (∃ u₁ u₂ : ℝ × ℝ → ℝ,
      (∀ q ∈ closedStrip l γ, u q = u₁ q + u₂ q) ∧
      IsClassicalAuxSol a l b γ φ ψ μ₁ μ₂ f u₁ ∧
      IsDiscontinuousSol a l b γ C u₂ ∧
      partialFstWithin u₂ (closedCell a l γ 0 1) (0, l) = v ∧
      ∀ m : ℕ,
        partialFstWithin u₂ (closedCell a l γ (m + 1) (m + 2)) (lSeq a l γ (m + 1), l) =
          partialFstWithin u₂ (closedCell a l γ m (m + 1)) (lSeq a l γ (m + 1), l))

/-- Definitional unfolding of `Papers.arxiv_2507_08859.IsPhysicallyCorrectSol`. -/
theorem IsPhysicallyCorrectSol_def (a l b : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (v : ℝ)
    (u : ℝ × ℝ → ℝ) :
    IsPhysicallyCorrectSol a l b γ φ ψ μ₁ μ₂ f v u ↔
      ∃ C : ℕ → ℝ,
        IsClassicalSol a l b γ φ ψ μ₁ μ₂ f C u ∧
        (∃ u₁ u₂ : ℝ × ℝ → ℝ,
          (∀ q ∈ closedStrip l γ, u q = u₁ q + u₂ q) ∧
          IsClassicalAuxSol a l b γ φ ψ μ₁ μ₂ f u₁ ∧
          IsDiscontinuousSol a l b γ C u₂ ∧
          partialFstWithin u₂ (closedCell a l γ 0 1) (0, l) = v ∧
          ∀ m : ℕ,
            partialFstWithin u₂ (closedCell a l γ (m + 1) (m + 2)) (lSeq a l γ (m + 1), l) =
              partialFstWithin u₂ (closedCell a l γ m (m + 1)) (lSeq a l γ (m + 1), l)) := by
  exact Iff.rfl

@[simp, grind =]
theorem isPhysicallyCorrectSol_iff {a l b : ℝ} {γ φ ψ μ₁ μ₂ : ℝ → ℝ} {f : ℝ × ℝ → ℝ} {v : ℝ}
    {u : ℝ × ℝ → ℝ} :
    IsPhysicallyCorrectSol a l b γ φ ψ μ₁ μ₂ f v u ↔
      ∃ C : ℕ → ℝ,
        IsClassicalSol a l b γ φ ψ μ₁ μ₂ f C u ∧
        (∃ u₁ u₂ : ℝ × ℝ → ℝ,
          (∀ q ∈ closedStrip l γ, u q = u₁ q + u₂ q) ∧
          IsClassicalAuxSol a l b γ φ ψ μ₁ μ₂ f u₁ ∧
          IsDiscontinuousSol a l b γ C u₂ ∧
          partialFstWithin u₂ (closedCell a l γ 0 1) (0, l) = v ∧
          ∀ m : ℕ,
            partialFstWithin u₂ (closedCell a l γ (m + 1) (m + 2)) (lSeq a l γ (m + 1), l) =
              partialFstWithin u₂ (closedCell a l γ m (m + 1)) (lSeq a l γ (m + 1), l)) := by
  exact Iff.rfl

variable {a l : ℝ} {γ φ ψ μ₁ μ₂ : ℝ → ℝ} {f : ℝ × ℝ → ℝ}

private lemma partialFstWithin_discontinuousPart_zero_l (h : IsCurvilinearHalfStrip a l γ)
    (hγ2 : ContDiffOn ℝ 2 γ (Ici 0)) (b : ℝ) (C : ℕ → ℝ) :
    partialFstWithin (discontinuousPart a l b γ C) (closedCell a l γ 0 1) (0, l) = C 0 := by
  have hp : ((0 : ℝ), l) ∈ closedCell a l γ 0 1 :=
    rightBoundary_mem_closedCell h 0 ⟨le_rfl, (strictMono_lSeq h zero_lt_one).le⟩
  rw [partialFstWithin_congr
        (fun (_ : ℝ × ℝ) (hq : _ ∈ closedCell a l γ 0 1) ↦
          discontinuousPart_eq_discontinuousCell h b C 0 1 hq) hp,
    discontinuousCell_eq_fun,
    partialFstWithin_travelingWave a (uniqueDiffOn_closedCell h (by norm_num))
      ((contDiffOn_two_jumpPieceG h hγ2 b C 0).of_le (by norm_num))
      ((contDiffOn_two_jumpPieceP h hγ2 b C 1).of_le (by norm_num))
      (fun (_ : ℝ × ℝ) hr ↦ ⟨hr.2.1, hr.2.2⟩) hp]
  have hdP := derivWithin_jumpPieceP_knot_sub h hγ2 b C 0
  rw [show (0 : ℕ) + 1 = 1 from rfl, knotP_one, oddIndicator_one, mul_one] at hdP
  have hG0 :
      derivWithin (jumpPieceG a l b γ C 0) (charIntervalG a l γ 0)
        (((0 : ℝ), l).2 - a * ((0 : ℝ), l).1) = 0 := by
    rw [funext (jumpPieceG_zero a l b γ C)]; simp
  have hP0 : derivWithin (jumpPieceP a l b γ C 0) (charIntervalP a l γ 0) l = 0 := by
    rw [funext (jumpPieceP_zero a l b γ C)]; simp
  have hl1 : ((0 : ℝ), l).2 + a * ((0 : ℝ), l).1 = l := by simp
  rw [hG0, hl1]
  rw [hP0] at hdP
  have hd1 : derivWithin (jumpPieceP a l b γ C 1) (charIntervalP a l γ 1) l = a⁻¹ * C 0 := by
    linarith
  rw [hd1]; field_simp [h.a_pos.ne']; ring

/-- **Theorem 3 (existence of physically correct solution)**: Setting $C^{(i)}$ according to
Eq. (44) (`physicalJumpConst a l γ v`) yields a physically correct classical solution of the
mixed problem (1)–(4). -/
theorem theorem3_physicallyCorrect {b : ℝ} (h : IsCurvilinearHalfStrip a l γ)
    (hsmooth : SmoothDataHyp l γ φ ψ μ₁ μ₂ f) (hmatch : MatchingConds a l b γ φ ψ μ₁ μ₂ f)
    (v : ℝ) :
    IsPhysicallyCorrectSol a l b γ φ ψ μ₁ μ₂ f v
      (classicalSol a l b γ φ ψ μ₁ μ₂ f (physicalJumpConst a l γ v)) := by
  obtain ⟨_, _, _, _, hγ2, _⟩ := smoothDataHyp_iff.mp hsmooth
  let C := physicalJumpConst a l γ v
  refine isPhysicallyCorrectSol_iff.mpr
    ⟨C, classicalSol_isClassicalSol h hsmooth hmatch C,
     auxSol a l b γ φ ψ μ₁ μ₂ f 0, discontinuousPart a l b γ C, fun _ _ ↦ rfl,
     auxSol_isClassicalAuxSol a l b γ φ ψ μ₁ μ₂ f h hsmooth hmatch 0,
     isDiscontinuousSol_discontinuousPart h hγ2 b C, ?_, fun m ↦ ?_⟩
  · rw [partialFstWithin_discontinuousPart_zero_l h hγ2 b C]; exact physicalJumpConst_zero a l γ v
  · rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by ring]
      exact sub_eq_zero.mp (discontinuousPart_rightBoundary_knot_jump_odd h hγ2 b C k)
    · have hj := discontinuousPart_rightBoundary_knot_jump_even h hγ2 b C k
      dsimp only at hj
      have hrec := physicalJumpConst_two_mul_succ a l γ v k
      rw [show 2 * (k + 1) = 2 * k + 2 by ring] at hrec
      dsimp only [C]; linarith

/-- **Theorem 3 (necessity and uniqueness of the physically correct solution)**: Every physically
correct solution forces $C^{(2k)}$ to satisfy Eq. (44) (`physicalJumpConst a l γ v (2 * k)`) and
agrees on $\overline{Q}$ with `classicalSol a l b γ φ ψ μ₁ μ₂ f (physicalJumpConst a l γ v)`. -/
theorem theorem3_unique (h : IsCurvilinearHalfStrip a l γ)
    (hsmooth : SmoothDataHyp l γ φ ψ μ₁ μ₂ f) {b v : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsPhysicallyCorrectSol a l b γ φ ψ μ₁ μ₂ f v u) :
    EqOn u (classicalSol a l b γ φ ψ μ₁ μ₂ f (physicalJumpConst a l γ v)) (closedStrip l γ) ∧
      MatchingConds a l b γ φ ψ μ₁ μ₂ f := by
  obtain ⟨_, _, _, _, hγ2, _⟩ := smoothDataHyp_iff.mp hsmooth
  obtain ⟨C, hcl, u₁, u₂, _, _, hu₂, hv0, hknots⟩ := isPhysicallyCorrectSol_iff.mp hu
  have heq₂ := eq_discontinuousPart_of_isDiscontinuousSol h hγ2 hu₂
  have hC0 : C 0 = v := by
    have hp : ((0 : ℝ), l) ∈ closedCell a l γ 0 1 :=
      rightBoundary_mem_closedCell h 0 ⟨le_rfl, (strictMono_lSeq h zero_lt_one).le⟩
    rw [partialFstWithin_congr
          (fun (_ : ℝ × ℝ) (hq : _ ∈ closedCell a l γ 0 1) ↦ heq₂ hq.1) hp,
      partialFstWithin_discontinuousPart_zero_l h hγ2 b C] at hv0
    exact hv0
  have heven : ∀ k : ℕ, C (2 * k) = physicalJumpConst a l γ v (2 * k) := by
    intro k; induction k with
    | zero => simpa using hC0
    | succ m ih =>
      have hk := hknots (2 * m + 1)
      have hp1 : (lSeq a l γ (2 * m + 2), l) ∈ closedCell a l γ (2 * m + 2) (2 * m + 3) :=
        rightBoundary_mem_closedCell h (2 * m + 2)
          ⟨le_rfl, (strictMono_lSeq h (Nat.lt_succ_self (2 * m + 2))).le⟩
      have hp0 : (lSeq a l γ (2 * m + 2), l) ∈ closedCell a l γ (2 * m + 1) (2 * m + 2) :=
        rightBoundary_mem_closedCell h (2 * m + 1)
          ⟨(strictMono_lSeq h (Nat.lt_succ_self (2 * m + 1))).le, le_rfl⟩
      rw [show (2 * m + 1) + 1 = 2 * m + 2 by ring,
        show (2 * m + 1) + 2 = 2 * m + 3 by ring] at hk
      rw [partialFstWithin_congr
            (fun (_ : ℝ × ℝ) (hq : _ ∈ closedCell a l γ (2 * m + 2) (2 * m + 3)) ↦ heq₂ hq.1) hp1,
        partialFstWithin_congr
            (fun (_ : ℝ × ℝ) (hq : _ ∈ closedCell a l γ (2 * m + 1) (2 * m + 2)) ↦ heq₂ hq.1) hp0]
        at hk
      have hj := discontinuousPart_rightBoundary_knot_jump_even h hγ2 b C m
      dsimp only at hj
      have hrec := physicalJumpConst_two_mul_succ a l γ v m
      rw [show 2 * (m + 1) = 2 * m + 2 by ring] at hrec ⊢
      rw [ih] at hj; linarith
  have hcl_phys := classicalSol_isClassicalSol h hsmooth
    (classicalSol_eqOn_of_isClassicalSol h hsmooth hcl).2 (physicalJumpConst a l γ v)
  exact ⟨remark2_unique_of_even_C h hsmooth heven hcl hcl_phys,
    (classicalSol_eqOn_of_isClassicalSol h hsmooth hcl).2⟩

/-- Characteristic velocity jump propagation in Theorem 3 (`arXiv:2507.08859v1`, Section 5,
pp. 8–9, lines 441–470) for $u_2 = \mathrm{discontinuousPart}\;(\mathrm{physicalJumpConst}\;v)$:
1. Initial shock along $x = l - a t$: jump equals $v$ (line 441).
2. Even left-going characteristics $x = l + a l_{2k} - a t$: jump equals $C^{(2k)}$ given by
   Eq. (44) (lines 450, 456, 464).
3. Odd reflected right-going characteristics $x = \gamma_-(r_{2k+1}) + a t$: spatial
   right-minus-left jump equals $C^{(2(k+1))}$ (lines 446, 460).
4. Even right-going characteristics $x = \gamma_-(r_{2k}) + a t$ and odd left-going
   characteristics $x = l + a l_{2k+1} - a t$: jump equals $0$ (lines 468–470). -/
theorem theorem3_char_jumps (h : IsCurvilinearHalfStrip a l γ)
    (hγ2 : ContDiffOn ℝ 2 γ (Ici 0)) (b v : ℝ) :
    let C := physicalJumpConst a l γ v
    (∀ ξ ∈ charIntervalG a l γ 0,
      let p := ((knotP a l γ 1 - ξ) / (2 * a), (ξ + knotP a l γ 1) / 2)
      partialFstWithin (discontinuousCell a l b γ C 0 1) (closedCell a l γ 0 1) p -
        partialFstWithin (discontinuousCell a l b γ C 0 0) (closedCell a l γ 0 0) p = v) ∧
    (∀ k : ℕ, ∀ ξ ∈ charIntervalG a l γ (2 * k),
      let p := ((knotP a l γ (2 * k + 1) - ξ) / (2 * a), (ξ + knotP a l γ (2 * k + 1)) / 2)
      partialFstWithin (discontinuousCell a l b γ C (2 * k) (2 * k + 1))
          (closedCell a l γ (2 * k) (2 * k + 1)) p -
        partialFstWithin (discontinuousCell a l b γ C (2 * k) (2 * k))
          (closedCell a l γ (2 * k) (2 * k)) p = physicalJumpConst a l γ v (2 * k)) ∧
    (∀ k : ℕ, ∀ η ∈ charIntervalP a l γ (2 * k + 1),
      let p := ((η - knotG a l γ (2 * k + 2)) / (2 * a), (knotG a l γ (2 * k + 2) + η) / 2)
      partialFstWithin (discontinuousCell a l b γ C (2 * k + 1) (2 * k + 1))
          (closedCell a l γ (2 * k + 1) (2 * k + 1)) p -
        partialFstWithin (discontinuousCell a l b γ C (2 * k + 2) (2 * k + 1))
          (closedCell a l γ (2 * k + 2) (2 * k + 1)) p =
        physicalJumpConst a l γ v (2 * (k + 1))) ∧
    (∀ k : ℕ, ∀ η ∈ charIntervalP a l γ (2 * k),
      let p := ((η - knotG a l γ (2 * k + 1)) / (2 * a), (knotG a l γ (2 * k + 1) + η) / 2)
      partialFstWithin (discontinuousCell a l b γ C (2 * k + 1) (2 * k))
          (closedCell a l γ (2 * k + 1) (2 * k)) p -
        partialFstWithin (discontinuousCell a l b γ C (2 * k) (2 * k))
          (closedCell a l γ (2 * k) (2 * k)) p = 0) ∧
    (∀ k : ℕ, ∀ ξ ∈ charIntervalG a l γ (2 * k + 1),
      let p := ((knotP a l γ (2 * k + 2) - ξ) / (2 * a), (ξ + knotP a l γ (2 * k + 2)) / 2)
      partialFstWithin (discontinuousCell a l b γ C (2 * k + 1) (2 * k + 2))
          (closedCell a l γ (2 * k + 1) (2 * k + 2)) p -
        partialFstWithin (discontinuousCell a l b γ C (2 * k + 1) (2 * k + 1))
          (closedCell a l γ (2 * k + 1) (2 * k + 1)) p = 0) := by
  intro C
  refine ⟨fun ξ hξ ↦ ?_, fun k ξ hξ ↦ ?_, fun k η hη ↦ ?_,
    fun k η hη ↦ discontinuousCell_jump_charG_even_partialFst h hγ2 b C k hη,
    fun k ξ hξ ↦ ?_⟩
  · simpa [C] using discontinuousCell_jump_charP_partialFst h hγ2 b C 0 hξ
  · simpa [C] using discontinuousCell_jump_charP_partialFst h hγ2 b C (2 * k) hξ
  · have hj := discontinuousCell_jump_charG_spatial_partialFst h hγ2 b C
      (i := 2 * k + 1) (by omega) hη
    intro p; dsimp only at hj
    simp only [show Odd (2 * k + 1) from ⟨k, rfl⟩, ite_true, Nat.add_sub_cancel] at hj
    rw [hj, ← physicalJumpConst_two_mul_succ]
  · simpa [C, Nat.not_even_iff_odd.mpr (⟨k, rfl⟩ : Odd (2 * k + 1))] using
      discontinuousCell_jump_charP_partialFst h hγ2 b C (2 * k + 1) hξ

/-- **Assertion 8 (repaired)**: If $D\gamma(r_j) = 0$ for all odd indices
$j \in \mathrm{Odd}[\mathbb{N}]$ (i.e., $r_{2m+1}$ for $m \ge 0$), then
`physicalJumpConst a l γ v (2 * k) = v` for all $k \ge 0$, so setting $C^{(j)} = v$ for all
$j \in \mathrm{Even}[\mathbb{N} \cup \{0\}]$ (and $0$ for odd $j$) yields a physically correct
solution in Theorem 2. -/
theorem assertion_8_repaired {b : ℝ} (h : IsCurvilinearHalfStrip a l γ)
    (hsmooth : SmoothDataHyp l γ φ ψ μ₁ μ₂ f) (hmatch : MatchingConds a l b γ φ ψ μ₁ μ₂ f)
    (v : ℝ) (hγ_odd : ∀ m : ℕ, derivWithin γ (Ici 0) (rSeq a l γ (2 * m + 1)) = 0) :
    (∀ k : ℕ, physicalJumpConst a l γ v (2 * k) = v) ∧
    IsPhysicallyCorrectSol a l b γ φ ψ μ₁ μ₂ f v
      (classicalSol a l b γ φ ψ μ₁ μ₂ f (fun j ↦ if Even j then v else 0)) := by
  have ha := h.a_pos.ne'
  have hconst : ∀ k : ℕ, physicalJumpConst a l γ v (2 * k) = v := fun k ↦ by
    rw [physicalJumpConst_two_mul]
    have hprod : ∏ j ∈ Finset.range k,
        (a + derivWithin γ (Ici 0) (rSeq a l γ (2 * j + 1))) /
          (a - derivWithin γ (Ici 0) (rSeq a l γ (2 * j + 1))) = 1 :=
      Finset.prod_eq_one fun j _ ↦ by rw [hγ_odd j, add_zero, sub_zero, div_self ha]
    rw [hprod, mul_one]
  refine ⟨hconst, ?_⟩
  have hsol := theorem3_physicallyCorrect h hsmooth hmatch v
  have hC_eq : physicalJumpConst a l γ v = fun j ↦ if Even j then v else 0 := by
    ext j; rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by ring, hconst k]; simp
    · simp [Nat.not_even_iff_odd.mpr ⟨k, rfl⟩]
  rwa [hC_eq] at hsol

/-- **Counterexample to printed Assertion 8** (`arXiv:2507.08859v1`, Section 5, p. 8, line 427):
assuming $D\gamma(r_j) = 0$ only for even indices $j \in \mathrm{Even}[\mathbb{N}]$ does NOT allow
setting $C^{(2k)} = v$ in a physically correct solution. For $a = l = b = v = 1$, zero smooth
data, and $\gamma(t) = \frac{1}{10} \sin^2(\frac{\pi t}{2}) \sin(\pi t)$, we have $r_j = l_j = j$
for all $j \in \mathbb{N}$ and $D\gamma(r_j) = 0$ for every even $j$, yet
$D\gamma(r_1) = -\pi/10 \ne 0$, so $C^{(2)} = \frac{10 - \pi}{10 + \pi} \ne 1 = v$ and setting
$C^{(j)} = 1$ violates `IsPhysicallyCorrectSol`. -/
theorem printed_assertion_8_counterexample :
    ∃ (a l b v : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ),
      IsCurvilinearHalfStrip a l γ ∧ SmoothDataHyp l γ φ ψ μ₁ μ₂ f ∧
      MatchingConds a l b γ φ ψ μ₁ μ₂ f ∧
      (∀ j : ℕ, 0 < j → Even j → derivWithin γ (Ici 0) (rSeq a l γ j) = 0) ∧
      physicalJumpConst a l γ v 2 ≠ v ∧
      ¬ IsPhysicallyCorrectSol a l b γ φ ψ μ₁ μ₂ f v
        (classicalSol a l b γ φ ψ μ₁ μ₂ f (fun j ↦ if Even j then v else 0)) := by
  let γ : ℝ → ℝ :=
    fun t ↦ (1 / 10 : ℝ) * (Real.sin (Real.pi * t / 2)) ^ 2 * Real.sin (Real.pi * t)
  let γ' : ℝ → ℝ := fun t ↦
    (Real.pi / 10) *
      (Real.sin (Real.pi * t / 2) * Real.cos (Real.pi * t / 2) * Real.sin (Real.pi * t) +
        (Real.sin (Real.pi * t / 2)) ^ 2 * Real.cos (Real.pi * t))
  let z0 : ℝ → ℝ := fun _ ↦ 0
  let f0 : ℝ × ℝ → ℝ := fun _ ↦ 0
  have hd_γ : ∀ t : ℝ, HasDerivAt γ (γ' t) t := fun t ↦ by
    have hlin1 : HasDerivAt (fun s : ℝ ↦ Real.pi * s / 2) (Real.pi / 2) t := by
      simpa using ((hasDerivAt_id t).const_mul Real.pi).div_const 2
    have hlin2 : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi t := by
      simpa using (hasDerivAt_id t).const_mul Real.pi
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.sin (Real.pi * s / 2))
        (Real.cos (Real.pi * t / 2) * (Real.pi / 2)) t := hlin1.sin
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.sin (Real.pi * s))
        (Real.cos (Real.pi * t) * Real.pi) t := hlin2.sin
    have hsq : HasDerivAt (fun s : ℝ ↦ (Real.sin (Real.pi * s / 2)) ^ 2)
        (2 * Real.sin (Real.pi * t / 2) * (Real.cos (Real.pi * t / 2) * (Real.pi / 2))) t := by
      convert h1.mul h1 using 1
      · ext s; simp [sq]
      · ring
    convert ((hsq.const_mul (1 / 10 : ℝ)).mul h2) using 1
    dsimp [γ']; ring
  have hγ_bound : ∀ t : ℝ, |γ t| ≤ 1 / 10 := fun t ↦ by
    have h1 : |Real.sin (Real.pi * t / 2)| ≤ 1 := Real.abs_sin_le_one _
    have h2 : |Real.sin (Real.pi * t)| ≤ 1 := Real.abs_sin_le_one _
    dsimp [γ]; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10), abs_pow]
    have hsq1 : |Real.sin (Real.pi * t / 2)| ^ 2 ≤ 1 := by
      nlinarith [abs_nonneg (Real.sin (Real.pi * t / 2))]
    nlinarith [abs_nonneg (Real.sin (Real.pi * t))]
  have hγ'_bound : ∀ t : ℝ, |γ' t| < 1 := fun t ↦ by
    have hs1 := Real.abs_sin_le_one (Real.pi * t / 2)
    have hc1 := Real.abs_cos_le_one (Real.pi * t / 2)
    have hs2 := Real.abs_sin_le_one (Real.pi * t)
    have hc2 := Real.abs_cos_le_one (Real.pi * t)
    have ht1 :
        |Real.sin (Real.pi * t / 2) * Real.cos (Real.pi * t / 2) * Real.sin (Real.pi * t)| ≤ 1 := by
      calc |Real.sin (Real.pi * t / 2) * Real.cos (Real.pi * t / 2) * Real.sin (Real.pi * t)|
          = |Real.sin (Real.pi * t / 2)| * |Real.cos (Real.pi * t / 2)| *
              |Real.sin (Real.pi * t)| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul hs1 hc1 (abs_nonneg _) zero_le_one)
            hs2 (abs_nonneg _) (by norm_num)
        _ = 1 := by ring
    have ht2 : |(Real.sin (Real.pi * t / 2)) ^ 2 * Real.cos (Real.pi * t)| ≤ 1 := by
      have hsq : |Real.sin (Real.pi * t / 2)| ^ 2 ≤ 1 := by
        nlinarith [abs_nonneg (Real.sin (Real.pi * t / 2))]
      calc |(Real.sin (Real.pi * t / 2)) ^ 2 * Real.cos (Real.pi * t)|
          = |Real.sin (Real.pi * t / 2)| ^ 2 * |Real.cos (Real.pi * t)| := by rw [abs_mul, abs_pow]
        _ ≤ 1 * 1 := mul_le_mul hsq hc2 (abs_nonneg _) zero_le_one
        _ = 1 := by ring
    have htri : |γ' t| ≤ (Real.pi / 10) * 2 := by
      dsimp [γ']; rw [abs_mul, abs_of_pos (div_pos Real.pi_pos (by norm_num))]
      nlinarith [abs_add_le
        (Real.sin (Real.pi * t / 2) * Real.cos (Real.pi * t / 2) * Real.sin (Real.pi * t))
        ((Real.sin (Real.pi * t / 2)) ^ 2 * Real.cos (Real.pi * t)), Real.pi_pos]
    linarith [Real.pi_le_four]
  have hγ_c2 : ContDiff ℝ 2 γ := by dsimp [γ]; fun_prop
  have hstrip : IsCurvilinearHalfStrip 1 1 γ :=
    { a_pos := zero_lt_one
      l_pos := zero_lt_one
      gamma_zero := by simp [γ]
      contDiffOn_gamma := (hγ_c2.of_le (by norm_num)).contDiffOn
      deriv_gamma_mem := fun t ht ↦ by
        rw [(hd_γ t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)]
        exact abs_lt.mp (hγ'_bound t)
      tendsto_gammaPlus := tendsto_atTop_mono
        (fun t ↦ by dsimp only [id_eq]; linarith [(abs_le.mp (hγ_bound t)).1])
        (tendsto_id.atTop_add (tendsto_const_nhds (x := -(1 / 10 : ℝ))))
      tendsto_gammaMinus := tendsto_atBot_mono
        (fun t ↦ by linarith [(abs_le.mp (hγ_bound t)).2])
        (tendsto_neg_atTop_atBot.atBot_add (tendsto_const_nhds (x := (1 / 10 : ℝ))))
      gamma_ne_l := fun t _ ↦ by linarith [(abs_le.mp (hγ_bound t)).2] }
  have hγ_nat : ∀ k : ℕ, γ (k : ℝ) = 0 := fun k ↦ by
    dsimp [γ]; rw [show Real.pi * (k : ℝ) = (k : ℝ) * Real.pi by ring, Real.sin_nat_mul_pi]; ring
  have hrl_nat : ∀ k : ℕ, rSeq 1 1 γ k = k ∧ lSeq 1 1 γ k = k := by
    intro k; induction k with
    | zero => simp
    | succ m ih =>
      have hl : lSeq 1 1 γ (m + 1) = ((m + 1 : ℕ) : ℝ) := by
        rw [lSeq_succ, ih.1, hγ_nat m]; push_cast; ring
      refine ⟨?_, hl⟩
      rw [rSeq_succ, ih.2]
      have hgp : gammaPlus 1 γ ((m + 1 : ℕ) : ℝ) = 1 + 1 * (m : ℝ) := by
        rw [gammaPlus_apply, hγ_nat (m + 1)]; push_cast; ring
      rw [← hgp]; exact phiPlus_gammaPlus hstrip (Nat.cast_nonneg (m + 1))
  have hγ'_even : ∀ j : ℕ, 0 < j → Even j → derivWithin γ (Ici 0) (rSeq 1 1 γ j) = 0 := by
    rintro j _ ⟨m, rfl⟩
    rw [show m + m = 2 * m by ring, (hrl_nat (2 * m)).1,
      (hd_γ (2 * m : ℕ)).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ici 0 _ (Nat.cast_nonneg (2 * m)))]
    dsimp [γ']
    have hs : Real.sin (Real.pi * ((2 * m : ℕ) : ℝ) / 2) = 0 := by
      rw [show Real.pi * ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_nat_mul_pi m
    rw [hs]; ring
  have hγ'_one : derivWithin γ (Ici 0) (rSeq 1 1 γ 1) = -(Real.pi / 10) := by
    rw [(hrl_nat 1).1, Nat.cast_one,
      (hd_γ 1).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 1 zero_le_one)]
    dsimp [γ']; rw [mul_one, Real.sin_pi_div_two, Real.sin_pi, Real.cos_pi]; ring
  have hC2_ne : physicalJumpConst 1 1 γ 1 2 ≠ 1 := by
    rw [show (2 : ℕ) = 2 * 1 by ring, physicalJumpConst_two_mul, Finset.prod_range_one, hγ'_one]
    have hden : 1 - -(Real.pi / 10) ≠ 0 := by linarith [Real.pi_pos]
    intro heq
    have hmul := congrArg (· * (1 - -(Real.pi / 10))) heq
    rw [one_mul, div_mul_cancel₀ _ hden] at hmul
    linarith [Real.pi_pos]
  have hsmooth : SmoothDataHyp 1 γ z0 z0 z0 z0 f0 :=
    smoothDataHyp_iff.mpr
      ⟨contDiffOn_const, contDiffOn_const, contDiffOn_const, continuousOn_const,
       hγ_c2.contDiffOn, contDiffOn_const⟩
  have hmatch : MatchingConds 1 1 1 γ z0 z0 z0 z0 f0 :=
    matchingConds_iff.mpr ⟨by simp [z0], by simp [z0, γ], by simp [z0, γ, f0], by simp [z0, f0]⟩
  refine ⟨1, 1, 1, 1, γ, z0, z0, z0, z0, f0,
    hstrip, hsmooth, hmatch, hγ'_even, hC2_ne, fun hphys ↦ ?_⟩
  have heq := (theorem3_unique hstrip hsmooth hphys).1
  have hjump1 := discontinuousPart_rightBoundary_knot_jump_even hstrip hγ_c2.contDiffOn 1
    (fun j ↦ if Even j then (1 : ℝ) else 0) 0
  have hjump2 := discontinuousPart_rightBoundary_knot_jump_even hstrip hγ_c2.contDiffOn 1
    (physicalJumpConst 1 1 γ 1) 0
  dsimp only at hjump1 hjump2
  have hcongr_jump :
      partialFstWithin (discontinuousPart 1 1 1 γ (fun j ↦ if Even j then (1 : ℝ) else 0))
          (closedCell 1 1 γ 2 3) (lSeq 1 1 γ 2, 1) -
        partialFstWithin (discontinuousPart 1 1 1 γ (fun j ↦ if Even j then (1 : ℝ) else 0))
          (closedCell 1 1 γ 1 2) (lSeq 1 1 γ 2, 1) =
      partialFstWithin (discontinuousPart 1 1 1 γ (physicalJumpConst 1 1 γ 1))
          (closedCell 1 1 γ 2 3) (lSeq 1 1 γ 2, 1) -
        partialFstWithin (discontinuousPart 1 1 1 γ (physicalJumpConst 1 1 γ 1))
          (closedCell 1 1 γ 1 2) (lSeq 1 1 γ 2, 1) := by
    have hdis_eq : EqOn (discontinuousPart 1 1 1 γ (fun j ↦ if Even j then (1 : ℝ) else 0))
        (discontinuousPart 1 1 1 γ (physicalJumpConst 1 1 γ 1)) (closedStrip 1 γ) := by
      intro q hq
      have hq' := heq hq
      rw [classicalSol_def, classicalSol_def] at hq'
      linarith
    have hp23 : (lSeq 1 1 γ 2, (1 : ℝ)) ∈ closedCell 1 1 γ 2 3 :=
      rightBoundary_mem_closedCell hstrip 2
        ⟨le_rfl, (strictMono_lSeq hstrip (Nat.lt_succ_self 2)).le⟩
    have hp12 : (lSeq 1 1 γ 2, (1 : ℝ)) ∈ closedCell 1 1 γ 1 2 :=
      rightBoundary_mem_closedCell hstrip 1
        ⟨(strictMono_lSeq hstrip (Nat.lt_succ_self 1)).le, le_rfl⟩
    rw [partialFstWithin_congr
          (fun (_ : ℝ × ℝ) (hq : _ ∈ closedCell 1 1 γ 2 3) ↦ hdis_eq hq.1) hp23,
      partialFstWithin_congr
          (fun (_ : ℝ × ℝ) (hq : _ ∈ closedCell 1 1 γ 1 2) ↦ hdis_eq hq.1) hp12]
  rw [hjump1, hjump2] at hcongr_jump
  simp only [Nat.mul_zero, zero_add, Even.zero, ↓reduceIte, physicalJumpConst_zero,
    hγ'_one] at hcongr_jump
  have hev2 : Even (2 : ℕ) := ⟨1, rfl⟩
  simp only [hev2, ↓reduceIte] at hcongr_jump
  exact hC2_ne (by linarith)

end PhysicallyCorrectSolutions

end Papers.arxiv_2507_08859
