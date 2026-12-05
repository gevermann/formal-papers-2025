module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amaury Lambert, Emmanuel Schertzer, Yannic
   Wenzel, "Geometry and stability of species complexes: larger species speciate less often",
   arXiv:2503.22784 (v3), https://arxiv.org/abs/2503.22784. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.22784/README.md.
-/

public import PaperLib.Analysis.ODE.LocalStability
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Proximity Vector Field, Jacobian, Local Stability, and Two-Population Bistability

This module formalizes the unordered-pair coordinate formulation, Fréchet derivative / Jacobian,
Poincaré–Lyapunov local exponential stability, and two-population bistability analysis for
genetic proximities `(P_{i j})_{1 ≤ i, j ≤ N}`:

1. **Unordered-pair coordinates, proximity ODE vector field, and Jacobian**:
   `SymPair N` of unordered pairs `{i, j}` (`i < j`), embedding `pairToMatrix` into symmetric
   matrices with unit diagonal, proximity drift `proximityDrift` and `pairDrift`, equilibrium
   predicate `IsProximityEquilibrium`, explicit Jacobian `pairJacobian`, Fréchet differentiability
   `hasFDerivAt_pairDrift`, and Poincaré–Lyapunov local exponential stability.
2. **Two-population case and bistability**:
   reduction to the scalar ODE `2 * m * h p * (1 - p) - 2 * μ * p`, fixed-point equivalence
   `p = m * h p / (μ + m * h p)`, instability vs. irreversibility at `p = 0` (`m * h' 0 / μ > 1`
   vs. `h' 0 = 0`), and bistability with three equilibria `0 < p₀ < p₁ < 1` for `h(x) = x ^ a`
   (`a ≥ 2`) when `μ / m < (a - 1) ^ (a - 1) / a ^ a`.

## Main declarations

* `Papers.«arxiv-2503.22784».SymPair`, `Papers.«arxiv-2503.22784».mkSymPair`,
  `Papers.«arxiv-2503.22784».pairToMatrix`, `Papers.«arxiv-2503.22784».matrixToPair`,
  `Papers.«arxiv-2503.22784».proximityDrift`, `Papers.«arxiv-2503.22784».pairDrift`,
  `Papers.«arxiv-2503.22784».IsProximityEquilibrium`, `Papers.«arxiv-2503.22784».pairJacobian`,
  `Papers.«arxiv-2503.22784».hasFDerivAt_pairDrift`,
  `Papers.«arxiv-2503.22784».exists_ball_localExpDecay_pairDrift`,
  `Papers.«arxiv-2503.22784».exists_ball_localExpDecay_of_isProximityEquilibrium`.
* `Papers.«arxiv-2503.22784».pairDrift_twoPop`,
  `Papers.«arxiv-2503.22784».pairDrift_twoPop_eq_zero_iff`,
  `Papers.«arxiv-2503.22784».pairJacobian_twoPop_zero_isHurwitzStable_iff`,
  `Papers.«arxiv-2503.22784».not_isHurwitzStable_pairJacobian_twoPop_zero_of_div_gt_one`,
  `Papers.«arxiv-2503.22784».isHurwitzStable_pairJacobian_twoPop_zero_of_deriv_zero`,
  `Papers.«arxiv-2503.22784».exists_ball_localExpDecay_twoPop_zero`,
  `Papers.«arxiv-2503.22784».exists_bistable_equilibria_twoPop_pow`.

## Source correspondence

- `main.tex` (`arXiv:2503.22784v3`):
  - Section `\label{chap:ODE_Dual}`, `\eqref{eq:ODE}`–`\eqref{eq:ODE_dim2}`:
    `proximityDrift`, `pairDrift`, `pairDrift_twoPop`.
  - Section `\label{sec:2pop}`, `\eqref{eq:FxPtPb_dim2}`–`\eqref{eq:irrev}` and bistability for
    `h(x) = x ^ a`: `pairDrift_twoPop_eq_zero_iff`,
    `pairJacobian_twoPop_zero_isHurwitzStable_iff`,
    `not_isHurwitzStable_pairJacobian_twoPop_zero_of_div_gt_one`,
    `isHurwitzStable_pairJacobian_twoPop_zero_of_deriv_zero`,
    `exists_bistable_equilibria_twoPop_pow`.
  - Section `\label{sec:eq_stab}` (Supporting Information), `\eqref{eq:LinSysGenProx}` and
    Jacobian formulas: `pairJacobian`, `hasFDerivAt_pairDrift`,
    `exists_ball_localExpDecay_pairDrift`.
-/

@[expose] public section

open Filter MeasureTheory Topology

namespace Papers.arxiv_2503_22784

/-! ### 1. Unordered-Pair Coordinates, Proximity Vector Field, and Jacobian -/

section UnorderedPairs

/-- Ordered index pairs `(i, j)` with `i < j`, parameterizing the `N * (N - 1) / 2` unordered
distinct pairs of `N` populations. -/
abbrev SymPair (N : ℕ) := { p : Fin N × Fin N // p.1 < p.2 }

private lemma card_fin_lt {N : ℕ} (j : Fin N) :
    (Finset.univ.filter fun i : Fin N ↦ i < j).card = j.val := by
  have hbij : (Finset.univ.filter fun i : Fin N ↦ i < j) =
      (Finset.univ : Finset (Fin j.val)).image (fun k ↦ ⟨k.val, k.isLt.trans j.isLt⟩) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hij
      exact ⟨⟨i.val, hij⟩, by ext; rfl⟩
    · rintro ⟨k, _, rfl⟩
      exact k.isLt
  rw [hbij, Finset.card_image_of_injective]
  · rw [Finset.card_univ, Fintype.card_fin]
  · intro a b h
    dsimp only at h
    exact Fin.ext (congrArg (Fin.val (n := N)) h)

/-- The number of unordered distinct population pairs in `Fin N` is `N * (N - 1) / 2`. -/
theorem card_symPair (N : ℕ) : Fintype.card (SymPair N) = N * (N - 1) / 2 := by
  rw [Fintype.card_subtype]
  have hsum : (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2).card =
      ∑ j : Fin N, (Finset.univ.filter fun i : Fin N ↦ i < j).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.card_filter]
  rw [hsum]
  simp_rw [card_fin_lt]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) N, Finset.sum_range_id]

/-- Canonical unordered pair associated to two distinct population indices `i ≠ j`. -/
def mkSymPair {N : ℕ} (i j : Fin N) (hij : i ≠ j) : SymPair N :=
  if h : i < j then ⟨(i, j), h⟩
  else ⟨(j, i), lt_of_le_of_ne (not_lt.mp h) hij.symm⟩

private lemma mkSymPair_of_lt {N : ℕ} {i j : Fin N} (hij : i < j) :
    mkSymPair i j hij.ne = ⟨(i, j), hij⟩ :=
  dite_eq_left hij

private lemma mkSymPair_of_gt {N : ℕ} {i j : Fin N} (hji : j < i) :
    mkSymPair i j hji.ne' = ⟨(j, i), hji⟩ :=
  dite_eq_right (not_lt.mpr hji.le)

private lemma mkSymPair_comm {N : ℕ} (i j : Fin N) (hij : i ≠ j) :
    mkSymPair i j hij = mkSymPair j i hij.symm := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [mkSymPair_of_lt hlt, mkSymPair_of_gt hlt]
  · exact absurd rfl hij
  · rw [mkSymPair_of_gt hgt, mkSymPair_of_lt hgt]

/-- Characterization of equality `mkSymPair i j hij = e` in terms of ordered endpoints. -/
theorem mkSymPair_eq_iff {N : ℕ} (i j : Fin N) (hij : i ≠ j) (e : SymPair N) :
    mkSymPair i j hij = e ↔ (i = e.1.1 ∧ j = e.1.2) ∨ (i = e.1.2 ∧ j = e.1.1) := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [mkSymPair_of_lt hlt]
    constructor
    · intro h
      have h1 : i = e.1.1 := congrArg (fun z : SymPair N ↦ z.1.1) h
      have h2 : j = e.1.2 := congrArg (fun z : SymPair N ↦ z.1.2) h
      exact Or.inl ⟨h1, h2⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · exact absurd hlt (lt_asymm e.2)
  · exact absurd rfl hij
  · rw [mkSymPair_of_gt hgt]
    constructor
    · intro h
      have h1 : j = e.1.1 := congrArg (fun z : SymPair N ↦ z.1.1) h
      have h2 : i = e.1.2 := congrArg (fun z : SymPair N ↦ z.1.2) h
      exact Or.inr ⟨h2, h1⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact absurd hgt (lt_asymm e.2)
      · rfl

/-- Embeds a vector `x : SymPair N → ℝ` of off-diagonal genetic proximities into a symmetric
`N × N` matrix with `1` on the diagonal. -/
def pairToMatrix {N : ℕ} (x : SymPair N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j ↦ if hij : i = j then 1 else x (mkSymPair i j hij)

/-- Definitional expansion of `pairToMatrix`. -/
theorem pairToMatrix_def {N : ℕ} (x : SymPair N → ℝ) (i j : Fin N) :
    pairToMatrix x i j = if hij : i = j then 1 else x (mkSymPair i j hij) := rfl

/-- Diagonal entries of `pairToMatrix x` equal `1`. -/
@[simp, grind =]
theorem pairToMatrix_diag {N : ℕ} (x : SymPair N → ℝ) (i : Fin N) :
    pairToMatrix x i i = 1 :=
  dite_eq_left rfl

/-- Off-diagonal evaluation of `pairToMatrix x` for `i ≠ j`. -/
theorem pairToMatrix_apply_of_ne {N : ℕ} (x : SymPair N → ℝ) {i j : Fin N} (hij : i ≠ j) :
    pairToMatrix x i j = x (mkSymPair i j hij) :=
  dite_eq_right hij

/-- Upper-triangular entries `i < j` of `pairToMatrix x` recover `x ⟨(i, j), hij⟩`. -/
@[simp]
theorem pairToMatrix_of_lt {N : ℕ} (x : SymPair N → ℝ) {i j : Fin N} (hij : i < j) :
    pairToMatrix x i j = x ⟨(i, j), hij⟩ := by
  rw [pairToMatrix_apply_of_ne x hij.ne, mkSymPair_of_lt hij]

/-- Lower-triangular entries `j < i` of `pairToMatrix x` recover `x ⟨(j, i), hji⟩`. -/
@[simp]
theorem pairToMatrix_of_gt {N : ℕ} (x : SymPair N → ℝ) {i j : Fin N} (hji : j < i) :
    pairToMatrix x i j = x ⟨(j, i), hji⟩ := by
  rw [pairToMatrix_apply_of_ne x hji.ne', mkSymPair_of_gt hji]

/-- Symmetry of `pairToMatrix x`. -/
theorem pairToMatrix_symm {N : ℕ} (x : SymPair N → ℝ) (i j : Fin N) :
    pairToMatrix x i j = pairToMatrix x j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · rw [pairToMatrix_apply_of_ne x hij, pairToMatrix_apply_of_ne x (Ne.symm hij),
      mkSymPair_comm i j hij]

/-- Extracts the unordered-pair vector `(P_{i j})_{i < j}` from a proximity matrix `P`. -/
def matrixToPair {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) : SymPair N → ℝ :=
  fun e ↦ P e.1.1 e.1.2

/-- Definitional expansion of `matrixToPair`. -/
theorem matrixToPair_def {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (e : SymPair N) :
    matrixToPair P e = P e.1.1 e.1.2 := rfl

/-- Evaluation of `matrixToPair`. -/
@[simp, grind =]
theorem matrixToPair_apply {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (e : SymPair N) :
    matrixToPair P e = P e.1.1 e.1.2 := rfl

/-- `matrixToPair` is a left inverse to `pairToMatrix`. -/
@[simp, grind =]
theorem matrixToPair_pairToMatrix {N : ℕ} (x : SymPair N → ℝ) :
    matrixToPair (pairToMatrix x) = x := by
  ext e
  exact pairToMatrix_of_lt x e.2

/-- `pairToMatrix` inverts `matrixToPair` on symmetric matrices with unit diagonal. -/
theorem pairToMatrix_matrixToPair {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hdiag : ∀ i, P i i = 1) (hsymm : ∀ i j, P i j = P j i) :
    pairToMatrix (matrixToPair P) = P := by
  ext i j
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact pairToMatrix_of_lt (matrixToPair P) hlt
  · rw [pairToMatrix_diag, hdiag]
  · rw [pairToMatrix_of_gt (matrixToPair P) hgt, matrixToPair_apply, hsymm]

/-- Deterministic ODE vector field `F(P)_{i j}` for genetic proximities under mutation rate `μ`,
migration matrix `M`, and divergence-feedback function `h`. -/
def proximityDrift {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (P : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) : ℝ :=
  if i = j then 0
  else (∑ k : Fin N, (M k i * h (P k i) * P k j + M k j * h (P k j) * P k i)) -
    P i j * ((∑ k : Fin N, (M k i * h (P k i) + M k j * h (P k j))) + 2 * μ)

/-- Definitional expansion of `proximityDrift`. -/
theorem proximityDrift_def {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (P : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    proximityDrift μ M h P i j =
      if i = j then 0
      else (∑ k : Fin N, (M k i * h (P k i) * P k j + M k j * h (P k j) * P k i)) -
        P i j * ((∑ k : Fin N, (M k i * h (P k i) + M k j * h (P k j))) + 2 * μ) := rfl

/-- Diagonal entries of `proximityDrift` vanish identically. -/
@[simp, grind =]
theorem proximityDrift_diag {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (P : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    proximityDrift μ M h P i i = 0 :=
  ite_eq_left rfl

/-- Off-diagonal evaluation of `proximityDrift`. -/
theorem proximityDrift_of_ne {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (P : Matrix (Fin N) (Fin N) ℝ) {i j : Fin N} (hij : i ≠ j) :
    proximityDrift μ M h P i j =
      (∑ k : Fin N, (M k i * h (P k i) * P k j + M k j * h (P k j) * P k i)) -
        P i j * ((∑ k : Fin N, (M k i * h (P k i) + M k j * h (P k j))) + 2 * μ) :=
  ite_eq_right hij

/-- Symmetry of `proximityDrift` on symmetric proximity matrices. -/
theorem proximityDrift_symm {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    {P : Matrix (Fin N) (Fin N) ℝ} (hsymm : ∀ i j, P i j = P j i) (i j : Fin N) :
    proximityDrift μ M h P i j = proximityDrift μ M h P j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · rw [proximityDrift_of_ne μ M h P hij, proximityDrift_of_ne μ M h P (Ne.symm hij), hsymm i j]
    have hs1 : (∑ k : Fin N, (M k i * h (P k i) * P k j + M k j * h (P k j) * P k i)) =
        ∑ k : Fin N, (M k j * h (P k j) * P k i + M k i * h (P k i) * P k j) :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    have hs2 : (∑ k : Fin N, (M k i * h (P k i) + M k j * h (P k j))) =
        ∑ k : Fin N, (M k j * h (P k j) + M k i * h (P k i)) :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hs1, hs2]

/-- Difference-form expansion of `proximityDrift` for `i ≠ j`. -/
theorem proximityDrift_eq_sum_sub {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (P : Matrix (Fin N) (Fin N) ℝ) {i j : Fin N} (hij : i ≠ j) :
    proximityDrift μ M h P i j =
      (∑ k : Fin N, (M k i * h (P k i) * (P k j - P i j) + M k j * h (P k j) * (P k i - P i j))) -
        2 * μ * P i j := by
  rw [proximityDrift_of_ne μ M h P hij]
  have hsum : (∑ k : Fin N, (M k i * h (P k i) * P k j + M k j * h (P k j) * P k i)) -
      P i j * (∑ k : Fin N, (M k i * h (P k i) + M k j * h (P k j))) =
      ∑ k : Fin N, (M k i * h (P k i) * (P k j - P i j) +
        M k j * h (P k j) * (P k i - P i j)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  linarith

/-- Decomposition of `proximityDrift` isolating the direct `(i, j)` interaction from the sum over
third populations `k ∉ {i, j}`. -/
theorem proximityDrift_eq_sum_erase {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    {P : Matrix (Fin N) (Fin N) ℝ} (hdiag : ∀ k, P k k = 1) (hsymm : ∀ a b, P a b = P b a)
    {i j : Fin N} (hij : i ≠ j) :
    proximityDrift μ M h P i j =
      (M i j + M j i) * h (P i j) * (1 - P i j) +
        (∑ k ∈ (Finset.univ.erase i).erase j,
          (M k i * h (P k i) * (P k j - P i j) + M k j * h (P k j) * (P k i - P i j))) -
        2 * μ * P i j := by
  rw [proximityDrift_eq_sum_sub μ M h P hij]
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) _ hj_mem]
  have hi_term : M i i * h (P i i) * (P i j - P i j) + M i j * h (P i j) * (P i i - P i j) =
      M i j * h (P i j) * (1 - P i j) := by
    rw [hdiag i]; ring
  have hj_term : M j i * h (P j i) * (P j j - P i j) + M j j * h (P j j) * (P j i - P i j) =
      M j i * h (P i j) * (1 - P i j) := by
    rw [hdiag j, hsymm j i]; ring
  rw [hi_term, hj_term]
  ring

/-- Proximity ODE vector field restricted to the reduced unordered-pair coordinates
`SymPair N → ℝ`. -/
def pairDrift {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (x : SymPair N → ℝ) (e : SymPair N) : ℝ :=
  proximityDrift μ M h (pairToMatrix x) e.1.1 e.1.2

/-- Definitional expansion of `pairDrift`. -/
theorem pairDrift_def {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (x : SymPair N → ℝ) (e : SymPair N) :
    pairDrift μ M h x e = proximityDrift μ M h (pairToMatrix x) e.1.1 e.1.2 := rfl

/-- Coordinate evaluation of `pairDrift`. -/
@[simp, grind =]
theorem pairDrift_apply {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (x : SymPair N → ℝ) (e : SymPair N) :
    pairDrift μ M h x e = proximityDrift μ M h (pairToMatrix x) e.1.1 e.1.2 := rfl

/-- A matrix `P` is a **proximity equilibrium** if it has unit diagonal, is symmetric, and
annihilates `proximityDrift μ M h P` off the diagonal. -/
def IsProximityEquilibrium {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (P : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  (∀ i, P i i = 1) ∧ (∀ i j, P i j = P j i) ∧ ∀ i j, i ≠ j → proximityDrift μ M h P i j = 0

/-- Definitional expansion of `IsProximityEquilibrium`. -/
theorem isProximityEquilibrium_def {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (P : Matrix (Fin N) (Fin N) ℝ) :
    IsProximityEquilibrium μ M h P =
      ((∀ i, P i i = 1) ∧ (∀ i j, P i j = P j i) ∧ ∀ i j, i ≠ j → proximityDrift μ M h P i j = 0) :=
  rfl

/-- Characterization of `IsProximityEquilibrium`. -/
@[grind =]
theorem isProximityEquilibrium_iff {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (P : Matrix (Fin N) (Fin N) ℝ) :
    IsProximityEquilibrium μ M h P ↔
      (∀ i, P i i = 1) ∧ (∀ i j, P i j = P j i) ∧ ∀ i j, i ≠ j → proximityDrift μ M h P i j = 0 :=
  Iff.rfl

/-- `x : SymPair N → ℝ` is a zero of `pairDrift μ M h` if and only if `pairToMatrix x` is a
proximity equilibrium. -/
theorem pairDrift_eq_zero_iff_isProximityEquilibrium {N : ℕ} (μ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ) (x : SymPair N → ℝ) :
    pairDrift μ M h x = 0 ↔ IsProximityEquilibrium μ M h (pairToMatrix x) := by
  refine ⟨fun hx ↦ ⟨pairToMatrix_diag x, pairToMatrix_symm x, fun i j hij ↦ ?_⟩,
    fun hP ↦ funext fun e ↦ hP.2.2 e.1.1 e.1.2 e.2.ne⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact congrFun hx ⟨(i, j), hlt⟩
  · exact absurd rfl hij
  · rw [proximityDrift_symm μ M h (pairToMatrix_symm x) i j]
    exact congrFun hx ⟨(j, i), hgt⟩

/-- A matrix `P` is a proximity equilibrium if and only if it has unit diagonal, is symmetric, and
`pairDrift μ M h (matrixToPair P) = 0`. -/
theorem isProximityEquilibrium_iff_pairDrift_eq_zero {N : ℕ} (μ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ) (P : Matrix (Fin N) (Fin N) ℝ) :
    IsProximityEquilibrium μ M h P ↔
      (∀ i, P i i = 1) ∧ (∀ i j, P i j = P j i) ∧ pairDrift μ M h (matrixToPair P) = 0 := by
  refine ⟨fun hP ↦ ⟨hP.1, hP.2.1, funext fun e ↦ ?_⟩, fun h_eq ↦ ?_⟩
  · rw [pairDrift_apply, pairToMatrix_matrixToPair hP.1 hP.2.1]
    exact hP.2.2 e.1.1 e.1.2 e.2.ne
  · rcases h_eq with ⟨hd, hs, hx⟩
    rw [← pairToMatrix_matrixToPair hd hs]
    exact (pairDrift_eq_zero_iff_isProximityEquilibrium μ M h (matrixToPair P)).mp hx

/-- Explicit Jacobian matrix of `pairDrift μ M h` with respect to unordered-pair coordinates. -/
def pairJacobian {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h h' : ℝ → ℝ)
    (P : Matrix (Fin N) (Fin N) ℝ) : Matrix (SymPair N) (SymPair N) ℝ :=
  fun e₁ e₂ ↦
    let i := e₁.1.1
    let j := e₁.1.2
    let a := e₂.1.1
    let b := e₂.1.2
    if e₁ = e₂ then
      (M i j + M j i) * h' (P i j) * (1 - P i j) -
        ((∑ k : Fin N, (M k i * h (P k i) + M k j * h (P k j))) + 2 * μ)
    else if a = i then
      M b i * h' (P b i) * (P b j - P i j) + M b j * h (P b j)
    else if b = i then
      M a i * h' (P a i) * (P a j - P i j) + M a j * h (P a j)
    else if a = j then
      M b j * h' (P b j) * (P b i - P i j) + M b i * h (P b i)
    else if b = j then
      M a j * h' (P a j) * (P a i - P i j) + M a i * h (P a i)
    else 0

/-- Definitional expansion of `pairJacobian`. -/
theorem pairJacobian_def {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h h' : ℝ → ℝ)
    (P : Matrix (Fin N) (Fin N) ℝ) (e₁ e₂ : SymPair N) :
    pairJacobian μ M h h' P e₁ e₂ =
      if e₁ = e₂ then
        (M e₁.1.1 e₁.1.2 + M e₁.1.2 e₁.1.1) * h' (P e₁.1.1 e₁.1.2) * (1 - P e₁.1.1 e₁.1.2) -
          ((∑ k : Fin N, (M k e₁.1.1 * h (P k e₁.1.1) + M k e₁.1.2 * h (P k e₁.1.2))) + 2 * μ)
      else if e₂.1.1 = e₁.1.1 then
        M e₂.1.2 e₁.1.1 * h' (P e₂.1.2 e₁.1.1) * (P e₂.1.2 e₁.1.2 - P e₁.1.1 e₁.1.2) +
          M e₂.1.2 e₁.1.2 * h (P e₂.1.2 e₁.1.2)
      else if e₂.1.2 = e₁.1.1 then
        M e₂.1.1 e₁.1.1 * h' (P e₂.1.1 e₁.1.1) * (P e₂.1.1 e₁.1.2 - P e₁.1.1 e₁.1.2) +
          M e₂.1.1 e₁.1.2 * h (P e₂.1.1 e₁.1.2)
      else if e₂.1.1 = e₁.1.2 then
        M e₂.1.2 e₁.1.2 * h' (P e₂.1.2 e₁.1.2) * (P e₂.1.2 e₁.1.1 - P e₁.1.1 e₁.1.2) +
          M e₂.1.2 e₁.1.1 * h (P e₂.1.2 e₁.1.1)
      else if e₂.1.2 = e₁.1.2 then
        M e₂.1.1 e₁.1.2 * h' (P e₂.1.1 e₁.1.2) * (P e₂.1.1 e₁.1.1 - P e₁.1.1 e₁.1.2) +
          M e₂.1.1 e₁.1.1 * h (P e₂.1.1 e₁.1.1)
      else 0 := rfl

/-- Diagonal entry of `pairJacobian`. -/
@[simp]
theorem pairJacobian_diag {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h h' : ℝ → ℝ)
    (P : Matrix (Fin N) (Fin N) ℝ) (e : SymPair N) :
    pairJacobian μ M h h' P e e =
      (M e.1.1 e.1.2 + M e.1.2 e.1.1) * h' (P e.1.1 e.1.2) * (1 - P e.1.1 e.1.2) -
        ((∑ k : Fin N, (M k e.1.1 * h (P k e.1.1) + M k e.1.2 * h (P k e.1.2))) + 2 * μ) :=
  ite_eq_left rfl

private lemma pairJacobian_of_eq_fst {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h h' : ℝ → ℝ)
    (P : Matrix (Fin N) (Fin N) ℝ) {e₁ e₂ : SymPair N} (hne : e₁ ≠ e₂) (h1 : e₂.1.1 = e₁.1.1) :
    pairJacobian μ M h h' P e₁ e₂ =
      M e₂.1.2 e₁.1.1 * h' (P e₂.1.2 e₁.1.1) * (P e₂.1.2 e₁.1.2 - P e₁.1.1 e₁.1.2) +
        M e₂.1.2 e₁.1.2 * h (P e₂.1.2 e₁.1.2) := by
  rw [pairJacobian_def, ite_eq_right hne, ite_eq_left h1]

private lemma pairJacobian_of_snd_eq_fst {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (h h' : ℝ → ℝ) (P : Matrix (Fin N) (Fin N) ℝ) {e₁ e₂ : SymPair N} (hne : e₁ ≠ e₂)
    (h1 : e₂.1.2 = e₁.1.1) :
    pairJacobian μ M h h' P e₁ e₂ =
      M e₂.1.1 e₁.1.1 * h' (P e₂.1.1 e₁.1.1) * (P e₂.1.1 e₁.1.2 - P e₁.1.1 e₁.1.2) +
        M e₂.1.1 e₁.1.2 * h (P e₂.1.1 e₁.1.2) := by
  have ha : e₂.1.1 ≠ e₁.1.1 := (e₂.2.trans_eq h1).ne
  rw [pairJacobian_def, ite_eq_right hne, ite_eq_right ha, ite_eq_left h1]

private lemma pairJacobian_of_fst_eq_snd {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (h h' : ℝ → ℝ) (P : Matrix (Fin N) (Fin N) ℝ) {e₁ e₂ : SymPair N} (hne : e₁ ≠ e₂)
    (h1 : e₂.1.1 = e₁.1.2) :
    pairJacobian μ M h h' P e₁ e₂ =
      M e₂.1.2 e₁.1.2 * h' (P e₂.1.2 e₁.1.2) * (P e₂.1.2 e₁.1.1 - P e₁.1.1 e₁.1.2) +
        M e₂.1.2 e₁.1.1 * h (P e₂.1.2 e₁.1.1) := by
  have ha : e₂.1.1 ≠ e₁.1.1 := by rw [h1]; exact e₁.2.ne'
  have hb : e₂.1.2 ≠ e₁.1.1 := (e₁.2.trans (h1 ▸ e₂.2)).ne'
  rw [pairJacobian_def, ite_eq_right hne, ite_eq_right ha, ite_eq_right hb, ite_eq_left h1]

private lemma pairJacobian_of_eq_snd {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h h' : ℝ → ℝ)
    (P : Matrix (Fin N) (Fin N) ℝ) {e₁ e₂ : SymPair N} (hne : e₁ ≠ e₂) (h1 : e₂.1.2 = e₁.1.2) :
    pairJacobian μ M h h' P e₁ e₂ =
      M e₂.1.1 e₁.1.2 * h' (P e₂.1.1 e₁.1.2) * (P e₂.1.1 e₁.1.1 - P e₁.1.1 e₁.1.2) +
        M e₂.1.1 e₁.1.1 * h (P e₂.1.1 e₁.1.1) := by
  have ha : e₂.1.1 ≠ e₁.1.1 := fun h_eq ↦ hne (Subtype.ext (Prod.ext h_eq.symm h1.symm))
  have hb : e₂.1.2 ≠ e₁.1.1 := by rw [h1]; exact e₁.2.ne'
  have hc : e₂.1.1 ≠ e₁.1.2 := (e₂.2.trans_eq h1).ne
  rw [pairJacobian_def, ite_eq_right hne, ite_eq_right ha, ite_eq_right hb, ite_eq_right hc,
    ite_eq_left h1]

/-- Off-diagonal entry of `pairJacobian` vanishes when the two unordered pairs share no endpoint. -/
theorem pairJacobian_of_disjoint {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h h' : ℝ → ℝ)
    (P : Matrix (Fin N) (Fin N) ℝ) {e₁ e₂ : SymPair N}
    (ha₁ : e₂.1.1 ≠ e₁.1.1) (hb₁ : e₂.1.2 ≠ e₁.1.1)
    (ha₂ : e₂.1.1 ≠ e₁.1.2) (hb₂ : e₂.1.2 ≠ e₁.1.2) :
    pairJacobian μ M h h' P e₁ e₂ = 0 := by
  have hne : e₁ ≠ e₂ := fun heq ↦ ha₁ (congrArg (fun z : SymPair N ↦ z.1.1) heq.symm)
  rw [pairJacobian_def, ite_eq_right hne, ite_eq_right ha₁, ite_eq_right hb₁,
    ite_eq_right ha₂, ite_eq_right hb₂]

/-- Distinct second endpoints yield distinct unordered pairs
`mkSymPair k i hki ≠ mkSymPair k j hkj`. -/
theorem mkSymPair_ne_of_ne_endpoints {N : ℕ} {i j k : Fin N} (hij : i ≠ j)
    (hki : k ≠ i) (hkj : k ≠ j) :
    mkSymPair k i hki ≠ mkSymPair k j hkj := by
  intro h_eq
  rcases (mkSymPair_eq_iff k i hki (mkSymPair k j hkj)).mp h_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases (mkSymPair_eq_iff k j hkj (mkSymPair k j hkj)).mp rfl with ⟨_, h4⟩ | ⟨_, h4⟩
    · exact hij (h2.trans h4.symm)
    · exact hkj (h4.trans h1.symm).symm
  · rcases (mkSymPair_eq_iff k j hkj (mkSymPair k j hkj)).mp rfl with ⟨h3, _⟩ | ⟨_, h4⟩
    · exact hki (h3.trans h2.symm)
    · exact hij (h2.trans h4.symm)

private lemma sum_attach_ite_mkSymPair {N : ℕ} {i j : Fin N} (e₂ : SymPair N) (f : Fin N → ℝ) :
    (∑ k ∈ ((Finset.univ.erase i).erase j).attach,
      if mkSymPair k.1 i (Finset.mem_erase.mp (Finset.mem_erase.mp k.2).2).1 = e₂ then
        f k.1
      else 0) =
    if e₂.1.1 = i ∧ e₂.1.2 ≠ j then f e₂.1.2
    else if e₂.1.2 = i ∧ e₂.1.1 ≠ j then f e₂.1.1
    else 0 := by
  set S : Finset (Fin N) := (Finset.univ.erase i).erase j
  by_cases h1 : e₂.1.1 = i ∧ e₂.1.2 ≠ j
  · have hb_ne_i : e₂.1.2 ≠ i := (h1.1 ▸ e₂.2).ne'
    let k₀ : S := ⟨e₂.1.2, Finset.mem_erase.mpr
      ⟨h1.2, Finset.mem_erase.mpr ⟨hb_ne_i, Finset.mem_univ _⟩⟩⟩
    have hk₀_eq : mkSymPair k₀.1 i (Finset.mem_erase.mp (Finset.mem_erase.mp k₀.2).2).1 = e₂ :=
      (mkSymPair_eq_iff k₀.1 i _ e₂).mpr (Or.inr ⟨rfl, h1.1.symm⟩)
    rw [ite_eq_left h1, Finset.sum_eq_single k₀]
    · exact ite_eq_left hk₀_eq
    · intro k _ hk_ne
      refine ite_eq_right fun heq ↦ ?_
      rcases (mkSymPair_eq_iff k.1 i _ e₂).mp heq with ⟨hk1, _⟩ | ⟨hk1, _⟩
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp k.2).2).1 (hk1.trans h1.1)
      · exact hk_ne (Subtype.ext hk1)
    · intro hnot; exact absurd (Finset.mem_univ k₀) hnot
  · rw [ite_eq_right h1]
    by_cases h2 : e₂.1.2 = i ∧ e₂.1.1 ≠ j
    · have ha_ne_i : e₂.1.1 ≠ i := (e₂.2.trans_eq h2.1).ne
      let k₀ : S := ⟨e₂.1.1, Finset.mem_erase.mpr
        ⟨h2.2, Finset.mem_erase.mpr ⟨ha_ne_i, Finset.mem_univ _⟩⟩⟩
      have hk₀_eq : mkSymPair k₀.1 i (Finset.mem_erase.mp (Finset.mem_erase.mp k₀.2).2).1 = e₂ :=
        (mkSymPair_eq_iff k₀.1 i _ e₂).mpr (Or.inl ⟨rfl, h2.1.symm⟩)
      rw [ite_eq_left h2, Finset.sum_eq_single k₀]
      · exact ite_eq_left hk₀_eq
      · intro k _ hk_ne
        refine ite_eq_right fun heq ↦ ?_
        rcases (mkSymPair_eq_iff k.1 i _ e₂).mp heq with ⟨hk1, _⟩ | ⟨hk1, _⟩
        · exact hk_ne (Subtype.ext hk1)
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp k.2).2).1 (hk1.trans h2.1)
      · intro hnot; exact absurd (Finset.mem_univ k₀) hnot
    · rw [ite_eq_right h2]
      refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun heq ↦ ?_
      have hkj : k.1 ≠ j := (Finset.mem_erase.mp k.2).1
      rcases (mkSymPair_eq_iff k.1 i _ e₂).mp heq with ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩
      · exact h2 ⟨hk2.symm, by rw [← hk1]; exact hkj⟩
      · exact h1 ⟨hk2.symm, by rw [← hk1]; exact hkj⟩

/-- Off-diagonal entry `pairJacobian μ M h h' P e₁ e₂` (`e₁ ≠ e₂`) as a sum over third
populations. -/
theorem pairJacobian_of_ne_eq_sum {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (h h' : ℝ → ℝ) (P : Matrix (Fin N) (Fin N) ℝ) {e₁ e₂ : SymPair N} (hne : e₁ ≠ e₂) :
    pairJacobian μ M h h' P e₁ e₂ =
      ∑ k ∈ ((Finset.univ.erase e₁.1.1).erase e₁.1.2).attach,
        ((if mkSymPair k.1 e₁.1.1 (Finset.mem_erase.mp (Finset.mem_erase.mp k.2).2).1 = e₂ then
            M k.1 e₁.1.1 * h' (P k.1 e₁.1.1) * (P k.1 e₁.1.2 - P e₁.1.1 e₁.1.2) +
              M k.1 e₁.1.2 * h (P k.1 e₁.1.2)
          else 0) +
         (if mkSymPair k.1 e₁.1.2 (Finset.mem_erase.mp k.2).1 = e₂ then
            M k.1 e₁.1.2 * h' (P k.1 e₁.1.2) * (P k.1 e₁.1.1 - P e₁.1.1 e₁.1.2) +
              M k.1 e₁.1.1 * h (P k.1 e₁.1.1)
          else 0)) := by
  rw [Finset.sum_add_distrib, sum_attach_ite_mkSymPair e₂
    (fun k ↦ M k e₁.1.1 * h' (P k e₁.1.1) * (P k e₁.1.2 - P e₁.1.1 e₁.1.2) +
      M k e₁.1.2 * h (P k e₁.1.2))]
  have herase : ((Finset.univ.erase e₁.1.1).erase e₁.1.2).attach.map
      ⟨fun k ↦ ⟨k.1, Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp k.2).2).1,
         Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp k.2).1, Finset.mem_univ k.1⟩⟩⟩,
        fun a b hab ↦ by
          dsimp only at hab
          exact Subtype.ext (congrArg (Subtype.val :
            ↥((Finset.univ.erase e₁.1.2).erase e₁.1.1) → Fin N) hab)⟩ =
      ((Finset.univ.erase e₁.1.2).erase e₁.1.1).attach := by
    ext k
    simp only [Finset.mem_map, Finset.mem_attach, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦
      ⟨⟨k.1, Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp k.2).2).1,
         Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp k.2).1, Finset.mem_univ k.1⟩⟩⟩,
       Subtype.ext rfl⟩⟩
  have hsum2 : (∑ k ∈ ((Finset.univ.erase e₁.1.1).erase e₁.1.2).attach,
      if mkSymPair k.1 e₁.1.2 (Finset.mem_erase.mp k.2).1 = e₂ then
        M k.1 e₁.1.2 * h' (P k.1 e₁.1.2) * (P k.1 e₁.1.1 - P e₁.1.1 e₁.1.2) +
          M k.1 e₁.1.1 * h (P k.1 e₁.1.1)
      else 0) =
      ∑ k ∈ ((Finset.univ.erase e₁.1.2).erase e₁.1.1).attach,
        if mkSymPair k.1 e₁.1.2 (Finset.mem_erase.mp (Finset.mem_erase.mp k.2).2).1 = e₂ then
          M k.1 e₁.1.2 * h' (P k.1 e₁.1.2) * (P k.1 e₁.1.1 - P e₁.1.1 e₁.1.2) +
            M k.1 e₁.1.1 * h (P k.1 e₁.1.1)
        else 0 := by
    rw [← herase, Finset.sum_map]
    rfl
  rw [hsum2, sum_attach_ite_mkSymPair e₂
    (fun k ↦ M k e₁.1.2 * h' (P k e₁.1.2) * (P k e₁.1.1 - P e₁.1.1 e₁.1.2) +
      M k e₁.1.1 * h (P k e₁.1.1))]
  have hlt1 := e₁.2
  have hlt2 := e₂.2
  by_cases h1 : e₂.1.1 = e₁.1.1
  · rw [pairJacobian_of_eq_fst μ M h h' P hne h1]
    have h2 : e₂.1.2 ≠ e₁.1.2 := fun h2 ↦ hne (Subtype.ext (Prod.ext h1.symm h2.symm))
    have hc1 : e₂.1.1 = e₁.1.1 ∧ e₂.1.2 ≠ e₁.1.2 := ⟨h1, h2⟩
    have hc3 : ¬ (e₂.1.1 = e₁.1.2 ∧ e₂.1.2 ≠ e₁.1.1) :=
      fun h_and ↦ hlt1.ne (h1.symm.trans h_and.1)
    have hc4 : ¬ (e₂.1.2 = e₁.1.2 ∧ e₂.1.1 ≠ e₁.1.1) := fun h_and ↦ h2 h_and.1
    rw [ite_eq_left hc1, ite_eq_right hc3, ite_eq_right hc4, add_zero]
  · by_cases h2 : e₂.1.2 = e₁.1.1
    · rw [pairJacobian_of_snd_eq_fst μ M h h' P hne h2]
      have h3 : e₂.1.1 ≠ e₁.1.2 := ((hlt2.trans_eq h2).trans hlt1).ne
      have hc1 : ¬ (e₂.1.1 = e₁.1.1 ∧ e₂.1.2 ≠ e₁.1.2) := fun h_and ↦ h1 h_and.1
      have hc2 : e₂.1.2 = e₁.1.1 ∧ e₂.1.1 ≠ e₁.1.2 := ⟨h2, h3⟩
      have hc3 : ¬ (e₂.1.1 = e₁.1.2 ∧ e₂.1.2 ≠ e₁.1.1) := fun h_and ↦ h3 h_and.1
      have hc4 : ¬ (e₂.1.2 = e₁.1.2 ∧ e₂.1.1 ≠ e₁.1.1) :=
        fun h_and ↦ hlt1.ne (h2.symm.trans h_and.1)
      rw [ite_eq_right hc1, ite_eq_left hc2, ite_eq_right hc3, ite_eq_right hc4, add_zero]
    · by_cases h3 : e₂.1.1 = e₁.1.2
      · rw [pairJacobian_of_fst_eq_snd μ M h h' P hne h3]
        have hc1 : ¬ (e₂.1.1 = e₁.1.1 ∧ e₂.1.2 ≠ e₁.1.2) := fun h_and ↦ h1 h_and.1
        have hc2 : ¬ (e₂.1.2 = e₁.1.1 ∧ e₂.1.1 ≠ e₁.1.2) := fun h_and ↦ h2 h_and.1
        have hc3 : e₂.1.1 = e₁.1.2 ∧ e₂.1.2 ≠ e₁.1.1 := ⟨h3, h2⟩
        rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_left hc3, zero_add]
      · by_cases h4 : e₂.1.2 = e₁.1.2
        · rw [pairJacobian_of_eq_snd μ M h h' P hne h4]
          have hc1 : ¬ (e₂.1.1 = e₁.1.1 ∧ e₂.1.2 ≠ e₁.1.2) := fun h_and ↦ h1 h_and.1
          have hc2 : ¬ (e₂.1.2 = e₁.1.1 ∧ e₂.1.1 ≠ e₁.1.2) := fun h_and ↦ h2 h_and.1
          have hc3 : ¬ (e₂.1.1 = e₁.1.2 ∧ e₂.1.2 ≠ e₁.1.1) := fun h_and ↦ h3 h_and.1
          have hc4 : e₂.1.2 = e₁.1.2 ∧ e₂.1.1 ≠ e₁.1.1 := ⟨h4, h1⟩
          rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3, ite_eq_left hc4, zero_add]
        · rw [pairJacobian_of_disjoint μ M h h' P h1 h2 h3 h4]
          have hc1 : ¬ (e₂.1.1 = e₁.1.1 ∧ e₂.1.2 ≠ e₁.1.2) := fun h_and ↦ h1 h_and.1
          have hc2 : ¬ (e₂.1.2 = e₁.1.1 ∧ e₂.1.1 ≠ e₁.1.2) := fun h_and ↦ h2 h_and.1
          have hc3 : ¬ (e₂.1.1 = e₁.1.2 ∧ e₂.1.2 ≠ e₁.1.1) := fun h_and ↦ h3 h_and.1
          have hc4 : ¬ (e₂.1.2 = e₁.1.2 ∧ e₂.1.1 ≠ e₁.1.1) := fun h_and ↦ h4 h_and.1
          rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3, ite_eq_right hc4, add_zero]

private def pairCoordCLM {N : ℕ} (e : SymPair N) : (SymPair N → ℝ) →L[ℝ] ℝ :=
  { toLinearMap := LinearMap.proj (R := ℝ) e
    cont := continuous_apply e }

private lemma pairCoordCLM_apply {N : ℕ} (e : SymPair N) (y : SymPair N → ℝ) :
    pairCoordCLM e y = y e := rfl

private lemma pairCoord_hasFDerivAt {N : ℕ} (x : SymPair N → ℝ) (u v : Fin N) (huv : u ≠ v) :
    HasFDerivAt (fun y : SymPair N → ℝ ↦ pairToMatrix y u v)
      (pairCoordCLM (mkSymPair u v huv)) x := by
  have hfun : (fun y : SymPair N → ℝ ↦ pairToMatrix y u v) =
      pairCoordCLM (mkSymPair u v huv) :=
    funext fun y ↦ pairToMatrix_apply_of_ne y huv
  rw [hfun]
  exact ContinuousLinearMap.hasFDerivAt _

private lemma proj_mkSymPair_single {N : ℕ} (u v : Fin N) (huv : u ≠ v) (e : SymPair N) :
    pairCoordCLM (mkSymPair u v huv) (Pi.single e (1 : ℝ)) =
      if mkSymPair u v huv = e then 1 else 0 := by
  rw [pairCoordCLM_apply, Pi.single_apply, eq_comm]

/-- Fréchet differentiability of `pairDrift μ M h` with Jacobian `pairJacobian μ M h h'`
when the migration matrix `M` has zero diagonal (`∀ i, M i i = 0`). -/
theorem hasFDerivAt_pairDrift {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (hM_diag : ∀ i, M i i = 0) {h h' : ℝ → ℝ} {x : SymPair N → ℝ}
    (hh : ∀ a b, a ≠ b → HasDerivAt h (h' (pairToMatrix x a b)) (pairToMatrix x a b)) :
    HasFDerivAt (pairDrift μ M h)
      (LinearMap.toContinuousLinearMap (pairJacobian μ M h h' (pairToMatrix x)).mulVecLin) x := by
  set P : Matrix (Fin N) (Fin N) ℝ := pairToMatrix x
  let φ : ∀ (u v : Fin N), u ≠ v → (SymPair N → ℝ) →L[ℝ] ℝ :=
    fun u v huv ↦ pairCoordCLM (mkSymPair u v huv)
  let L : SymPair N → (SymPair N → ℝ) →L[ℝ] ℝ := fun e₁ ↦
    let i := e₁.1.1
    let j := e₁.1.2
    let hij : i ≠ j := e₁.2.ne
    let S : Finset (Fin N) := (Finset.univ.erase i).erase j
    (M i j + M j i) •
      (h (P i j) • (-φ i j hij) + (1 - P i j) • (h' (P i j) • φ i j hij)) +
    (∑ k ∈ S.attach,
      (M k.1 i • (h (P k.1 i) • (φ k.1 j (Finset.mem_erase.mp k.2).1 - φ i j hij) +
          (P k.1 j - P i j) • (h' (P k.1 i) •
            φ k.1 i (Finset.mem_erase.mp (Finset.mem_erase.mp k.2).2).1)) +
       M k.1 j • (h (P k.1 j) • (φ k.1 i (Finset.mem_erase.mp (Finset.mem_erase.mp k.2).2).1 -
            φ i j hij) +
          (P k.1 i - P i j) • (h' (P k.1 j) • φ k.1 j (Finset.mem_erase.mp k.2).1)))) -
    (2 * μ) • φ i j hij
  have hcomp : ∀ e₁ : SymPair N, HasFDerivAt (fun y ↦ pairDrift μ M h y e₁) (L e₁) x := by
    intro e₁
    set i := e₁.1.1
    set j := e₁.1.2
    have hij : i ≠ j := e₁.2.ne
    set S : Finset (Fin N) := (Finset.univ.erase i).erase j
    have hd_ij := pairCoord_hasFDerivAt x i j hij
    have hd_hij := (hh i j hij).comp_hasFDerivAt x hd_ij
    have hd_term1 :=
      (hd_hij.mul ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).sub hd_ij)).const_mul (M i j + M j i)
    have hd_k : ∀ k ∈ S.attach, HasFDerivAt (fun y : SymPair N → ℝ ↦
        M k.1 i * (h (pairToMatrix y k.1 i) * (pairToMatrix y k.1 j - pairToMatrix y i j)) +
          M k.1 j * (h (pairToMatrix y k.1 j) * (pairToMatrix y k.1 i - pairToMatrix y i j)))
        (M k.1 i • (h (P k.1 i) • (φ k.1 j (Finset.mem_erase.mp k.2).1 - φ i j hij) +
            (P k.1 j - P i j) • (h' (P k.1 i) •
              φ k.1 i (Finset.mem_erase.mp (Finset.mem_erase.mp k.2).2).1)) +
         M k.1 j • (h (P k.1 j) • (φ k.1 i (Finset.mem_erase.mp (Finset.mem_erase.mp k.2).2).1 -
              φ i j hij) +
            (P k.1 i - P i j) • (h' (P k.1 j) • φ k.1 j (Finset.mem_erase.mp k.2).1))) x := by
      intro k _
      have hkj : k.1 ≠ j := (Finset.mem_erase.mp k.2).1
      have hki : k.1 ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp k.2).2).1
      have hd_ki := pairCoord_hasFDerivAt x k.1 i hki
      have hd_kj := pairCoord_hasFDerivAt x k.1 j hkj
      have hd_hki := (hh k.1 i hki).comp_hasFDerivAt x hd_ki
      have hd_hkj := (hh k.1 j hkj).comp_hasFDerivAt x hd_kj
      exact ((hd_hki.mul (hd_kj.sub hd_ij)).const_mul (M k.1 i)).add
        ((hd_hkj.mul (hd_ki.sub hd_ij)).const_mul (M k.1 j))
    have hd_sum := HasFDerivAt.sum hd_k
    have hd_raw : HasFDerivAt _ (L e₁) x :=
      ((hd_term1.add hd_sum).sub (hd_ij.const_mul (2 * μ))).congr_fderiv (by
        dsimp only [L, φ, P, S, i, j]
        simp only [zero_sub, Function.comp_apply, Pi.sub_apply])
    refine hd_raw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Function.comp_apply]
    rw [Finset.sum_apply, pairDrift_apply, proximityDrift_eq_sum_erase μ M h (pairToMatrix_diag y)
      (pairToMatrix_symm y) hij, ← Finset.sum_attach S]
    simp only [mul_assoc]
  have hpi : HasFDerivAt (pairDrift μ M h) (ContinuousLinearMap.pi L) x :=
    hasFDerivAt_pi.mpr hcomp
  suffices hlin : ContinuousLinearMap.pi L =
      LinearMap.toContinuousLinearMap (pairJacobian μ M h h' P).mulVecLin by
    rwa [hlin] at hpi
  ext v e₁
  have hv : v = ∑ e₂ : SymPair N, v e₂ • Pi.single e₂ (1 : ℝ) := by
    ext e
    simp [Finset.sum_apply, Pi.single_apply]
  have hL_single : ∀ e₂ : SymPair N,
      L e₁ (Pi.single e₂ (1 : ℝ)) = pairJacobian μ M h h' P e₁ e₂ := by
    intro e₂
    set i := e₁.1.1
    set j := e₁.1.2
    have hij : i ≠ j := e₁.2.ne
    set S : Finset (Fin N) := (Finset.univ.erase i).erase j
    have hij_single : φ i j hij (Pi.single e₂ (1 : ℝ)) = if e₁ = e₂ then 1 else 0 := by
      dsimp only [φ]
      rw [pairCoordCLM_apply, mkSymPair_of_lt e₁.2, Pi.single_apply, eq_comm]
    by_cases heq : e₁ = e₂
    · subst heq
      rw [pairJacobian_diag]
      have hk0_i : ∀ (k : Fin N) (hk : k ∈ S) (hki : k ≠ i),
          φ k i hki (Pi.single e₁ (1 : ℝ)) = 0 := by
        intro k hk hki
        rw [proj_mkSymPair_single k i hki e₁]
        refine ite_eq_right fun h_eq ↦ ?_
        rcases (mkSymPair_eq_iff k i hki e₁).mp h_eq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hki h1
        · exact (Finset.mem_erase.mp hk).1 h1
      have hk0_j : ∀ (k : Fin N) (hk : k ∈ S) (hkj : k ≠ j),
          φ k j hkj (Pi.single e₁ (1 : ℝ)) = 0 := by
        intro k hk hkj
        rw [proj_mkSymPair_single k j hkj e₁]
        refine ite_eq_right fun h_eq ↦ ?_
        rcases (mkSymPair_eq_iff k j hkj e₁).mp h_eq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 h1
        · exact hkj h1
      have hsum_val : (∑ k ∈ S.attach,
          (M k.1 i • (h (P k.1 i) • (φ k.1 j (Finset.mem_erase.mp k.2).1 - φ i j hij) +
              (P k.1 j - P i j) • (h' (P k.1 i) •
                φ k.1 i (Finset.mem_erase.mp (Finset.mem_erase.mp k.2).2).1)) +
           M k.1 j • (h (P k.1 j) • (φ k.1 i (Finset.mem_erase.mp (Finset.mem_erase.mp k.2).2).1 -
                φ i j hij) +
              (P k.1 i - P i j) • (h' (P k.1 j) • φ k.1 j (Finset.mem_erase.mp k.2).1))))
          (Pi.single e₁ (1 : ℝ)) =
          - ∑ k ∈ S, (M k i * h (P k i) + M k j * h (P k j)) := by
        simp only [sum_apply, add_apply, sub_apply, smul_apply, smul_eq_mul]
        rw [← Finset.sum_neg_distrib, ← Finset.sum_attach S]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hk0_i k.1 k.2 _, hk0_j k.1 k.2 _, hij_single, ite_eq_left rfl]
        ring
      have htot : (∑ k : Fin N, (M k i * h (P k i) + M k j * h (P k j))) =
          (M i i * h (P i i) + M i j * h (P i j)) +
          (M j i * h (P j i) + M j j * h (P j j)) +
          ∑ k ∈ S, (M k i * h (P k i) + M k j * h (P k j)) := by
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase (Finset.univ.erase i) _ hj_mem]
        ring
      have hPii : P i i = 1 := pairToMatrix_diag x i
      have hPjj : P j j = 1 := pairToMatrix_diag x j
      have hPji : P j i = P i j := pairToMatrix_symm x j i
      dsimp only [L]
      simp only [sub_apply, add_apply, neg_apply, smul_apply, smul_eq_mul]
      rw [hsum_val, hij_single, ite_eq_left rfl, htot, hPii, hPjj, hPji, hM_diag i, hM_diag j]
      dsimp only [i, j]
      ring
    · have hij0 : φ i j hij (Pi.single e₂ (1 : ℝ)) = 0 := by
        rw [hij_single, ite_eq_right heq]
      rw [pairJacobian_of_ne_eq_sum μ M h h' P heq]
      dsimp only [L, i, j] at hij0 ⊢
      simp only [sub_apply, add_apply, neg_apply, sum_apply, smul_apply, smul_eq_mul]
      rw [hij0]
      simp only [neg_zero, mul_zero, zero_add, add_zero, sub_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hkj := (Finset.mem_erase.mp k.2).1
      have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp k.2).2).1
      rw [proj_mkSymPair_single, proj_mkSymPair_single]
      split_ifs with h1 h2 h2
      · exact absurd (h2.trans h1.symm) (mkSymPair_ne_of_ne_endpoints hij hki hkj)
      · ring
      · ring
      · ring
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  simp only [ContinuousLinearMap.pi_apply, map_sum, map_smul, smul_eq_mul, Finset.sum_apply,
    Pi.smul_apply]
  refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
  rw [hL_single e₂]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]

/-- Convenience specialization of `hasFDerivAt_pairDrift` when `h` has derivative `h'` everywhere
on `ℝ`. -/
theorem hasFDerivAt_pairDrift_of_forall {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (hM_diag : ∀ i, M i i = 0) {h h' : ℝ → ℝ} (hh : ∀ r : ℝ, HasDerivAt h (h' r) r)
    (x : SymPair N → ℝ) :
    HasFDerivAt (pairDrift μ M h)
      (LinearMap.toContinuousLinearMap (pairJacobian μ M h h' (pairToMatrix x)).mulVecLin) x :=
  hasFDerivAt_pairDrift μ M hM_diag fun a b _ ↦ hh (pairToMatrix x a b)

/-- Poincaré–Lyapunov local exponential stability for `pairDrift μ M h` at any equilibrium `x₀`
whose Jacobian `pairJacobian μ M h h' (pairToMatrix x₀)` is Hurwitz stable. -/
theorem exists_ball_localExpDecay_pairDrift {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (hM_diag : ∀ i, M i i = 0) {h h' : ℝ → ℝ} {x₀ : SymPair N → ℝ} {r : ℝ} (hr : 0 < r)
    (hx₀ : pairDrift μ M h x₀ = 0)
    (hh : ∀ a b, a ≠ b → HasDerivAt h (h' (pairToMatrix x₀ a b)) (pairToMatrix x₀ a b))
    (hJ : (pairJacobian μ M h h' (pairToMatrix x₀)).IsHurwitzStable) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → SymPair N → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (pairDrift μ M h (x t)) (Set.Ici 0) t) →
        ‖x 0 - x₀‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - x₀‖ < r ∧
          ‖x t - x₀‖ ≤ K * Real.exp (-α * t) * ‖x 0 - x₀‖ :=
  ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr hx₀
    (hasFDerivAt_pairDrift μ M hM_diag hh) hJ

/-- Poincaré–Lyapunov local exponential stability at a symmetric proximity equilibrium `P₀` with
Hurwitz-stable Jacobian `pairJacobian μ M h h' P₀`. -/
theorem exists_ball_localExpDecay_of_isProximityEquilibrium {N : ℕ} (μ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (hM_diag : ∀ i, M i i = 0) {h h' : ℝ → ℝ}
    {P₀ : Matrix (Fin N) (Fin N) ℝ} {r : ℝ}
    (hr : 0 < r) (hP₀ : IsProximityEquilibrium μ M h P₀)
    (hh : ∀ a b, a ≠ b → HasDerivAt h (h' (P₀ a b)) (P₀ a b))
    (hJ : (pairJacobian μ M h h' P₀).IsHurwitzStable) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → SymPair N → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (pairDrift μ M h (x t)) (Set.Ici 0) t) →
        ‖x 0 - matrixToPair P₀‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - matrixToPair P₀‖ < r ∧
          ‖x t - matrixToPair P₀‖ ≤ K * Real.exp (-α * t) * ‖x 0 - matrixToPair P₀‖ := by
  have hmat : pairToMatrix (matrixToPair P₀) = P₀ := pairToMatrix_matrixToPair hP₀.1 hP₀.2.1
  have hx₀ : pairDrift μ M h (matrixToPair P₀) = 0 :=
    ((isProximityEquilibrium_iff_pairDrift_eq_zero μ M h P₀).mp hP₀).2.2
  refine exists_ball_localExpDecay_pairDrift μ M hM_diag (h' := h') hr hx₀ ?_ ?_
  · intro a b hab; rw [hmat]; exact hh a b hab
  · rwa [hmat]

end UnorderedPairs

/-! ### 2. Two-Population System and Bistability -/

section TwoPopulations

private def symPairTwoDefault : SymPair 2 := ⟨(0, 1), by decide⟩

private lemma symPairTwo_eq_default (e : SymPair 2) : e = symPairTwoDefault := by
  rcases e with ⟨⟨i, j⟩, hij⟩
  fin_cases i <;> fin_cases j
  · exact absurd hij (lt_irrefl _)
  · rfl
  · exact absurd hij (by decide)
  · exact absurd hij (lt_irrefl _)

private lemma isHurwitzStable_of_unique_index {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e₀ : ι) (huniq : ∀ e : ι, e = e₀) (A : Matrix ι ι ℝ) :
    A.IsHurwitzStable ↔ A e₀ e₀ < 0 := by
  constructor
  · intro hA
    rw [Matrix.isHurwitzStable_iff_forall_eigenvector] at hA
    let v : ι → ℂ := fun _ ↦ 1
    have hv : v ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 e₀)
    have hmv : Matrix.mulVec (A.map (algebraMap ℝ ℂ)) v = ((A e₀ e₀ : ℝ) : ℂ) • v := by
      ext e
      rw [huniq e]
      simp only [Matrix.mulVec, dotProduct, v, Pi.smul_apply, smul_eq_mul, mul_one,
        Matrix.map_apply]
      have huniv : (Finset.univ : Finset ι) = {e₀} := by
        ext e'; simp [huniq e']
      rw [huniv, Finset.sum_singleton]
      simp
    have hre := hA ((A e₀ e₀ : ℝ) : ℂ) v hv hmv
    simpa using hre
  · intro hneg
    refine Matrix.isHurwitzStable_of_add_offDiagRowSum_neg fun e ↦ ?_
    rw [huniq e]
    have herase : (Finset.univ.erase e₀ : Finset ι) = ∅ := by
      ext e'; simp [huniq e']
    rw [Matrix.offDiagRowSum_def, herase, Finset.sum_empty, add_zero]
    exact hneg

/-- For `N = 2` with `M 0 1 = M 1 0 = m`, `pairDrift` reduces to
`2 * m * h p * (1 - p) - 2 * μ * p`. -/
theorem pairDrift_twoPop (μ m : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) (h : ℝ → ℝ)
    (hM01 : M 0 1 = m) (hM10 : M 1 0 = m) (x : SymPair 2 → ℝ) (e : SymPair 2) :
    pairDrift μ M h x e = 2 * m * h (x e) * (1 - x e) - 2 * μ * x e := by
  rw [symPairTwo_eq_default e]
  dsimp only [symPairTwoDefault]
  rw [pairDrift_apply,
    proximityDrift_eq_sum_erase μ M h (pairToMatrix_diag x) (pairToMatrix_symm x) (by decide)]
  have hempty : ((Finset.univ.erase (0 : Fin 2)).erase 1) = ∅ := by decide
  rw [hempty, Finset.sum_empty, add_zero, pairToMatrix_of_lt x (by decide), hM01, hM10]
  ring

/-- Fixed-point characterization `p = m * h p / (μ + m * h p)` of two-population equilibria. -/
theorem pairDrift_twoPop_eq_zero_iff (μ m : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) (h : ℝ → ℝ)
    (hμ : 0 < μ) (hm : 0 < m) (hM01 : M 0 1 = m) (hM10 : M 1 0 = m)
    (x : SymPair 2 → ℝ) (e : SymPair 2) (hh : 0 ≤ h (x e)) :
    pairDrift μ M h x e = 0 ↔ x e = (m * h (x e)) / (μ + m * h (x e)) := by
  rw [pairDrift_twoPop μ m M h hM01 hM10 x e]
  have hden : 0 < μ + m * h (x e) := by positivity
  rw [eq_div_iff hden.ne']
  constructor
  · intro heq; linarith
  · intro heq; linarith

/-- Hurwitz stability characterization of the trivial equilibrium `0` in the two-population
system. -/
theorem pairJacobian_twoPop_zero_isHurwitzStable_iff (μ m : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (h h' : ℝ → ℝ) (hM_diag : ∀ i, M i i = 0) (hM01 : M 0 1 = m) (hM10 : M 1 0 = m)
    (hh0 : h 0 = 0) :
    (pairJacobian μ M h h' (pairToMatrix (0 : SymPair 2 → ℝ))).IsHurwitzStable ↔
      m * h' 0 < μ := by
  rw [isHurwitzStable_of_unique_index symPairTwoDefault symPairTwo_eq_default]
  rw [pairJacobian_diag]
  have hP01 : pairToMatrix (0 : SymPair 2 → ℝ) 0 1 = 0 := pairToMatrix_of_lt 0 (by decide)
  have hP10 : pairToMatrix (0 : SymPair 2 → ℝ) 1 0 = 0 := pairToMatrix_of_gt 0 (by decide)
  change (M 0 1 + M 1 0) * h' (pairToMatrix 0 0 1) * (1 - pairToMatrix 0 0 1) -
    ((∑ k : Fin 2, (M k 0 * h (pairToMatrix 0 k 0) + M k 1 * h (pairToMatrix 0 k 1))) + 2 * μ) < 0 ↔
    _
  rw [Fin.sum_univ_two, hP01, hP10, hM_diag 0, hM_diag 1, hM01, hM10, hh0]
  simp only [zero_mul, mul_zero, add_zero, zero_add, sub_zero, mul_one]
  constructor <;> intro hlt <;> linarith

/-- Instability of total reproductive isolation `0` when `m * h' 0 / μ > 1`. -/
theorem not_isHurwitzStable_pairJacobian_twoPop_zero_of_div_gt_one (μ m : ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (h h' : ℝ → ℝ) (hμ : 0 < μ)
    (hM_diag : ∀ i, M i i = 0) (hM01 : M 0 1 = m) (hM10 : M 1 0 = m) (hh0 : h 0 = 0)
    (hgt : 1 < m * h' 0 / μ) :
    ¬ (pairJacobian μ M h h' (pairToMatrix (0 : SymPair 2 → ℝ))).IsHurwitzStable := by
  rw [pairJacobian_twoPop_zero_isHurwitzStable_iff μ m M h h' hM_diag hM01 hM10 hh0, not_lt]
  linarith [(lt_div_iff₀ hμ).mp hgt]

/-- Irreversibility of total reproductive isolation `0` when `h' 0 = 0` and `0 < μ`. -/
theorem isHurwitzStable_pairJacobian_twoPop_zero_of_deriv_zero (μ m : ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (h h' : ℝ → ℝ) (hμ : 0 < μ)
    (hM_diag : ∀ i, M i i = 0) (hM01 : M 0 1 = m) (hM10 : M 1 0 = m) (hh0 : h 0 = 0)
    (hh'0 : h' 0 = 0) :
    (pairJacobian μ M h h' (pairToMatrix (0 : SymPair 2 → ℝ))).IsHurwitzStable := by
  rw [pairJacobian_twoPop_zero_isHurwitzStable_iff μ m M h h' hM_diag hM01 hM10 hh0, hh'0, mul_zero]
  exact hμ

/-- Local exponential stability of total reproductive isolation `0` when `h 0 = 0` and
`h' 0 = 0`. -/
theorem exists_ball_localExpDecay_twoPop_zero (μ m : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (h h' : ℝ → ℝ) {r : ℝ} (hr : 0 < r) (hμ : 0 < μ)
    (hM_diag : ∀ i, M i i = 0) (hM01 : M 0 1 = m) (hM10 : M 1 0 = m)
    (hh0 : h 0 = 0) (hh'0 : h' 0 = 0) (hh_deriv : HasDerivAt h (h' 0) 0) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → SymPair 2 → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (pairDrift μ M h (x t)) (Set.Ici 0) t) →
        ‖x 0 - 0‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - 0‖ < r ∧
          ‖x t - 0‖ ≤ K * Real.exp (-α * t) * ‖x 0 - 0‖ := by
  have hx0 : pairDrift μ M h (0 : SymPair 2 → ℝ) = 0 := by
    ext e
    rw [pairDrift_twoPop μ m M h hM01 hM10 0 e]
    simp [hh0]
  have hd : ∀ a b : Fin 2, a ≠ b →
      HasDerivAt h (h' (pairToMatrix (0 : SymPair 2 → ℝ) a b))
        (pairToMatrix (0 : SymPair 2 → ℝ) a b) := by
    intro a b hab
    rw [pairToMatrix_apply_of_ne 0 hab]
    simpa using hh_deriv
  exact exists_ball_localExpDecay_pairDrift μ M hM_diag hr hx0 hd
    (isHurwitzStable_pairJacobian_twoPop_zero_of_deriv_zero μ m M h h' hμ hM_diag hM01 hM10 hh0
      hh'0)

/-- **Bistability for `h(x) = x ^ a` (`a ≥ 2`) in the two-population model**: when
`μ / m < (a - 1) ^ (a - 1) / a ^ a`, the system has **exactly three** nonnegative equilibria
`0 < p₀ < p₁ < 1`, where `0` and `p₁` have strictly negative Jacobian derivative (hence are locally
exponentially stable) while `p₀` has strictly positive Jacobian derivative (hence is unstable). -/
theorem exists_bistable_equilibria_twoPop_pow {a : ℕ} (ha : 2 ≤ a) {μ m : ℝ}
    (hμ : 0 < μ) (hm : 0 < m)
    (hthresh : μ / m < ((a - 1 : ℝ) ^ (a - 1)) / ((a : ℝ) ^ a))
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hM_diag : ∀ i, M i i = 0)
    (hM01 : M 0 1 = m) (hM10 : M 1 0 = m) :
    let h : ℝ → ℝ := fun x ↦ x ^ a
    let h' : ℝ → ℝ := fun x ↦ (a : ℝ) * x ^ (a - 1)
    let x_eq : ℝ → SymPair 2 → ℝ := fun p _ ↦ p
    ∃ p₀ p₁ : ℝ,
      0 < p₀ ∧ p₀ < p₁ ∧ p₁ < 1 ∧
      (0 : ℝ) ^ a * (1 - 0) - (μ / m) * 0 = 0 ∧
      p₀ ^ a * (1 - p₀) - (μ / m) * p₀ = 0 ∧
      p₁ ^ a * (1 - p₁) - (μ / m) * p₁ = 0 ∧
      pairDrift μ M h (x_eq 0) = 0 ∧
      pairDrift μ M h (x_eq p₀) = 0 ∧
      pairDrift μ M h (x_eq p₁) = 0 ∧
      (∀ q ≥ (0 : ℝ), q ^ a * (1 - q) - (μ / m) * q = 0 → q = 0 ∨ q = p₀ ∨ q = p₁) ∧
      (∀ x : SymPair 2 → ℝ, (∀ e, 0 ≤ x e) → pairDrift μ M h x = 0 →
        x = x_eq 0 ∨ x = x_eq p₀ ∨ x = x_eq p₁) ∧
      2 * m * ((a : ℝ) * (0 : ℝ) ^ (a - 1) * (1 - 0) - (0 : ℝ) ^ a - μ / m) < 0 ∧
      0 < 2 * m * ((a : ℝ) * p₀ ^ (a - 1) * (1 - p₀) - p₀ ^ a - μ / m) ∧
      2 * m * ((a : ℝ) * p₁ ^ (a - 1) * (1 - p₁) - p₁ ^ a - μ / m) < 0 ∧
      (pairJacobian μ M h h' (pairToMatrix (x_eq 0))).IsHurwitzStable ∧
      ¬ (pairJacobian μ M h h' (pairToMatrix (x_eq p₀))).IsHurwitzStable ∧
      (pairJacobian μ M h h' (pairToMatrix (x_eq p₁))).IsHurwitzStable := by
  dsimp only
  let h : ℝ → ℝ := fun x ↦ x ^ a
  let h' : ℝ → ℝ := fun x ↦ (a : ℝ) * x ^ (a - 1)
  let x_eq : ℝ → SymPair 2 → ℝ := fun p _ ↦ p
  let g : ℝ → ℝ := fun p ↦ p ^ (a - 1) * (1 - p)
  have ha1 : 1 ≤ a := by omega
  have ha_sub : a - 1 ≠ 0 := by omega
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  let p_star : ℝ := ((a : ℝ) - 1) / (a : ℝ)
  have hp_star_pos : 0 < p_star :=
    div_pos (by linarith [show (2 : ℝ) ≤ a by exact_mod_cast ha]) ha_pos
  have hp_star_lt_one : p_star < 1 := by
    rw [div_lt_one ha_pos]
    linarith
  have hg_star : g p_star = ((a - 1 : ℝ) ^ (a - 1)) / ((a : ℝ) ^ a) := by
    have h1sub : 1 - p_star = 1 / (a : ℝ) := by
      dsimp only [p_star]
      field_simp [ha_pos.ne']
      ring
    dsimp only [g, p_star]
    rw [h1sub, div_pow, div_mul_div_comm, mul_one, ← pow_succ, Nat.sub_add_cancel ha1]
  have hg_cont : Continuous g :=
    (continuous_pow (a - 1)).mul (continuous_const.sub continuous_id)
  have hg0 : g 0 = 0 := by simp [g, ha_sub]
  have hg1 : g 1 = 0 := by simp [g]
  have hratio_pos : 0 < μ / m := div_pos hμ hm
  have hratio_lt : μ / m < g p_star := hg_star ▸ hthresh
  obtain ⟨p₀, hp₀_mem, hp₀_eq⟩ := intermediate_value_Icc hp_star_pos.le hg_cont.continuousOn
    ⟨by linarith [hg0], hratio_lt.le⟩
  obtain ⟨p₁, hp₁_mem, hp₁_eq⟩ := intermediate_value_Icc' hp_star_lt_one.le hg_cont.continuousOn
    ⟨by linarith [hg1], hratio_lt.le⟩
  have hp₀_pos : 0 < p₀ := by
    rcases eq_or_lt_of_le hp₀_mem.1 with rfl | hlt
    · linarith [hg0, hp₀_eq]
    · exact hlt
  have hp₀_lt_star : p₀ < p_star := by
    rcases eq_or_lt_of_le hp₀_mem.2 with rfl | hlt
    · linarith [hp₀_eq, hratio_lt]
    · exact hlt
  have hstar_lt_p₁ : p_star < p₁ := by
    rcases eq_or_lt_of_le hp₁_mem.1 with rfl | hlt
    · linarith [hp₁_eq, hratio_lt]
    · exact hlt
  have hp₁_lt_one : p₁ < 1 := by
    rcases eq_or_lt_of_le hp₁_mem.2 with rfl | hlt
    · linarith [hg1, hp₁_eq]
    · exact hlt
  have hpow_succ : ∀ p : ℝ, p ^ a = p ^ (a - 1) * p := fun p ↦ by
    conv_lhs => rw [← Nat.sub_add_cancel ha1, pow_succ]
  have hroot_of_g : ∀ p : ℝ, g p = μ / m → p ^ a * (1 - p) - (μ / m) * p = 0 := by
    intro p hgp
    have hmul : g p * p = (μ / m) * p := congrArg (· * p) hgp
    have hid : p ^ a * (1 - p) = g p * p := by
      dsimp only [g]; rw [hpow_succ p]; ring
    linarith
  have hdrift_of_root : ∀ p : ℝ, p ^ a * (1 - p) - (μ / m) * p = 0 →
      pairDrift μ M h (x_eq p) = 0 := by
    intro p hroot
    ext e
    rw [pairDrift_twoPop μ m M h hM01 hM10 (x_eq p) e]
    simp only [Pi.zero_apply]
    dsimp only [h, x_eq]
    have hmul := congrArg (2 * m * ·) hroot
    have hdiv : 2 * m * ((μ / m) * p) = 2 * μ * p := by field_simp [hm.ne']
    linarith
  have hg_deriv (p : ℝ) : HasDerivAt g (p ^ (a - 2) * ((a : ℝ) - 1 - (a : ℝ) * p)) p := by
    have hd := (hasDerivAt_pow (a - 1) p).mul ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p))
    refine hd.congr_deriv ?_
    have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub ha1, Nat.cast_one]
    have hsub1 : a - 1 - 1 = a - 2 := by omega
    have hpow_m : p ^ (a - 1) = p ^ (a - 2) * p := by
      rw [show a - 1 = (a - 2) + 1 by omega, pow_succ]
    rw [hcast, hsub1, hpow_m]
    simp only [Pi.sub_apply, id_eq]
    ring
  have hg_mono : StrictMonoOn g (Set.Icc (0 : ℝ) p_star) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 p_star) hg_cont.continuousOn
      (fun p _ ↦ (hg_deriv p).hasDerivWithinAt) fun p hp ↦ ?_
    rw [interior_Icc] at hp
    have hlt : p * (a : ℝ) < (a : ℝ) - 1 := (lt_div_iff₀ ha_pos).mp hp.2
    exact mul_pos (pow_pos hp.1 _) (by linarith)
  have hg_anti : StrictAntiOn g (Set.Icc p_star 1) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc p_star 1) hg_cont.continuousOn
      (fun p _ ↦ (hg_deriv p).hasDerivWithinAt) fun p hp ↦ ?_
    rw [interior_Icc] at hp
    have hgt : (a : ℝ) - 1 < p * (a : ℝ) := (div_lt_iff₀ ha_pos).mp hp.1
    exact mul_neg_of_pos_of_neg (pow_pos (hp_star_pos.trans hp.1) _) (by linarith)
  have huniq_scalar :
      ∀ q ≥ (0 : ℝ), q ^ a * (1 - q) - (μ / m) * q = 0 → q = 0 ∨ q = p₀ ∨ q = p₁ := by
    intro q hq0 hq_root
    rcases eq_or_lt_of_le hq0 with rfl | hq_pos
    · exact Or.inl rfl
    · right
      have hgq : g q = μ / m := by
        have hid : q ^ a * (1 - q) - (μ / m) * q = (g q - μ / m) * q := by
          dsimp only [g]; rw [hpow_succ q]; ring
        rw [hid, mul_eq_zero] at hq_root
        linarith [hq_root.resolve_right hq_pos.ne']
      have hq_lt1 : q < 1 := by
        by_contra hge
        have hle0 : g q ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hq_pos.le _) (sub_nonpos.mpr (not_lt.mp hge))
        linarith [hratio_pos]
      rcases lt_trichotomy q p_star with hlt | rfl | hgt
      · left
        exact hg_mono.injOn ⟨hq_pos.le, hlt.le⟩ hp₀_mem (hgq.trans hp₀_eq.symm)
      · exact False.elim ((lt_irrefl (μ / m)) (hgq ▸ hratio_lt))
      · right
        exact hg_anti.injOn ⟨hgt.le, hq_lt1.le⟩ hp₁_mem (hgq.trans hp₁_eq.symm)
  have huniq_vec : ∀ x : SymPair 2 → ℝ, (∀ e, 0 ≤ x e) → pairDrift μ M h x = 0 →
      x = x_eq 0 ∨ x = x_eq p₀ ∨ x = x_eq p₁ := by
    intro x hx_nn hx_drift
    have hd := congrFun hx_drift symPairTwoDefault
    rw [pairDrift_twoPop μ m M h hM01 hM10 x symPairTwoDefault, Pi.zero_apply] at hd
    have hmul : 2 * m * ((x symPairTwoDefault) ^ a * (1 - x symPairTwoDefault) -
        (μ / m) * x symPairTwoDefault) = 0 := by
      have hdiv : 2 * m * ((μ / m) * x symPairTwoDefault) = 2 * μ * x symPairTwoDefault := by
        field_simp [hm.ne']
      dsimp only [h] at hd
      linarith
    have hroot := (mul_eq_zero.mp hmul).resolve_left (by positivity)
    rcases huniq_scalar (x symPairTwoDefault) (hx_nn symPairTwoDefault) hroot with
      h0 | h0 | h0
    · exact Or.inl (funext fun e ↦ (symPairTwo_eq_default e).symm ▸ h0)
    · exact Or.inr (Or.inl (funext fun e ↦ (symPairTwo_eq_default e).symm ▸ h0))
    · exact Or.inr (Or.inr (funext fun e ↦ (symPairTwo_eq_default e).symm ▸ h0))
  have hderiv_id : ∀ p : ℝ, g p = μ / m →
      (a : ℝ) * p ^ (a - 1) * (1 - p) - p ^ a - μ / m =
        (a : ℝ) * p ^ (a - 1) * (p_star - p) := by
    intro p hgp
    have hpstar_mul : (a : ℝ) * p_star = (a : ℝ) - 1 := by
      dsimp only [p_star]; field_simp [ha_pos.ne']
    have h1 : (a : ℝ) * p ^ (a - 1) * (p_star - p) =
        p ^ (a - 1) * ((a : ℝ) - 1 - (a : ℝ) * p) := by
      calc (a : ℝ) * p ^ (a - 1) * (p_star - p)
          = p ^ (a - 1) * ((a : ℝ) * p_star - (a : ℝ) * p) := by ring
        _ = p ^ (a - 1) * ((a : ℝ) - 1 - (a : ℝ) * p) := by rw [hpstar_mul]
    rw [h1, ← hgp, hpow_succ p]
    dsimp only [g]
    ring
  have hjac_diag : ∀ p : ℝ,
      pairJacobian μ M h h' (pairToMatrix (x_eq p)) symPairTwoDefault symPairTwoDefault =
        2 * m * ((a : ℝ) * p ^ (a - 1) * (1 - p) - p ^ a - μ / m) := by
    intro p
    rw [pairJacobian_diag]
    have hP01 : pairToMatrix (x_eq p) 0 1 = p := pairToMatrix_of_lt (x_eq p) (by decide)
    have hP10 : pairToMatrix (x_eq p) 1 0 = p := pairToMatrix_of_gt (x_eq p) (by decide)
    have hP00 : pairToMatrix (x_eq p) 0 0 = 1 := pairToMatrix_diag (x_eq p) 0
    have hP11 : pairToMatrix (x_eq p) 1 1 = 1 := pairToMatrix_diag (x_eq p) 1
    change (M 0 1 + M 1 0) * h' (pairToMatrix (x_eq p) 0 1) * (1 - pairToMatrix (x_eq p) 0 1) -
      ((∑ k : Fin 2, (M k 0 * h (pairToMatrix (x_eq p) k 0) +
        M k 1 * h (pairToMatrix (x_eq p) k 1))) + 2 * μ) = _
    rw [Fin.sum_univ_two, hP00, hP11, hP01, hP10, hM_diag 0, hM_diag 1, hM01, hM10]
    dsimp only [h, h']
    have hdiv : 2 * m * (μ / m) = 2 * μ := by field_simp [hm.ne']
    linarith [show (m + m) * ((a : ℝ) * p ^ (a - 1)) * (1 - p) -
      ((0 * (1 : ℝ) ^ a + m * p ^ a) + (m * p ^ a + 0 * (1 : ℝ) ^ a) + 2 * μ) =
      2 * m * ((a : ℝ) * p ^ (a - 1) * (1 - p) - p ^ a) - 2 * μ by ring]
  have hd0 : 2 * m * ((a : ℝ) * (0 : ℝ) ^ (a - 1) * (1 - 0) - (0 : ℝ) ^ a - μ / m) < 0 := by
    have h0a : (0 : ℝ) ^ a = 0 := zero_pow (by omega)
    have h0a1 : (0 : ℝ) ^ (a - 1) = 0 := zero_pow ha_sub
    rw [h0a, h0a1]
    have hdiv : 2 * m * (μ / m) = 2 * μ := by field_simp [hm.ne']
    linarith [show 2 * m * ((a : ℝ) * 0 * (1 - 0) - 0 - μ / m) = -(2 * m * (μ / m)) by ring]
  have hdp₀ : 0 < 2 * m * ((a : ℝ) * p₀ ^ (a - 1) * (1 - p₀) - p₀ ^ a - μ / m) := by
    rw [hderiv_id p₀ hp₀_eq]
    have hp₀_pow : 0 < p₀ ^ (a - 1) := pow_pos hp₀_pos _
    have hdiff : 0 < p_star - p₀ := sub_pos.mpr hp₀_lt_star
    positivity
  have hdp₁ : 2 * m * ((a : ℝ) * p₁ ^ (a - 1) * (1 - p₁) - p₁ ^ a - μ / m) < 0 := by
    rw [hderiv_id p₁ hp₁_eq]
    have hp₁_pow : 0 < p₁ ^ (a - 1) := pow_pos (hp₀_pos.trans (hp₀_lt_star.trans hstar_lt_p₁)) _
    have hdiff : p_star - p₁ < 0 := sub_neg.mpr hstar_lt_p₁
    nlinarith [mul_pos hm (mul_pos ha_pos hp₁_pow)]
  have hroot0 : (0 : ℝ) ^ a * (1 - 0) - (μ / m) * 0 = 0 := by
    rw [zero_pow (by omega)]; ring
  refine ⟨p₀, p₁, hp₀_pos, hp₀_lt_star.trans hstar_lt_p₁, hp₁_lt_one,
    hroot0, hroot_of_g p₀ hp₀_eq, hroot_of_g p₁ hp₁_eq,
    hdrift_of_root 0 hroot0, hdrift_of_root p₀ (hroot_of_g p₀ hp₀_eq),
    hdrift_of_root p₁ (hroot_of_g p₁ hp₁_eq), huniq_scalar, huniq_vec,
    hd0, hdp₀, hdp₁, ?_, ?_, ?_⟩
  · rw [isHurwitzStable_of_unique_index symPairTwoDefault symPairTwo_eq_default, hjac_diag 0]
    exact hd0
  · rw [isHurwitzStable_of_unique_index symPairTwoDefault symPairTwo_eq_default, hjac_diag p₀,
      not_lt]
    exact hdp₀.le
  · rw [isHurwitzStable_of_unique_index symPairTwoDefault symPairTwo_eq_default, hjac_diag p₁]
    exact hdp₁

end TwoPopulations

end Papers.arxiv_2503_22784
