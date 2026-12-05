module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishnupriya Anupindi, Peter Kritzer,
   "Reduced digital nets", arXiv:2501.13659, https://arxiv.org/abs/2501.13659. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.DigitalNet

import Mathlib.Tactic.Ring

/-!
# Core Definitions for Reduced Digital Nets

This module defines the problem-specific constructions from Anupindi and Kritzer,
*Reduced digital nets* (`arXiv:2501.13659v1`): QMC quadrature approximation and node matrices,
non-decreasing reduction index sequences, row-reduced, column-reduced, column-row-reduced, and
asymmetric column-row-reduced generating matrices, active coordinate sets, projected digital net
quality parameter families, and positive non-increasing product weights.

## Main declarations

- `Papers.arxiv_2501_13659.qmcApprox`, `Papers.arxiv_2501_13659.nodeMatrix`:
  quasi-Monte Carlo rule for `∫ f(xᵀ A) dx` and the `N × s` node matrix `X`.
- `Papers.arxiv_2501_13659.IsReductionIndices`:
  monotone reduction index condition `0 = w_0 ≤ w_1 ≤ … ≤ w_{s-1}`.
- `Papers.arxiv_2501_13659.rowReduceMatrix`, `Papers.arxiv_2501_13659.rowReduceMatrices`,
  `Papers.arxiv_2501_13659.colReduceMatrix`, `Papers.arxiv_2501_13659.colReduceMatrices`,
  `Papers.arxiv_2501_13659.colRowReduceMatrix`, `Papers.arxiv_2501_13659.colRowReduceMatrices`,
  `Papers.arxiv_2501_13659.asymmetricColRowReduceMatrix`,
  `Papers.arxiv_2501_13659.asymmetricColRowReduceMatrices`:
  row, column, symmetric column-row, and asymmetric column-row reduced generating matrices.
- `Papers.arxiv_2501_13659.activeCoordSet`, `Papers.arxiv_2501_13659.activeCoordCount`:
  coordinates `j` with `w_j < m` and the active dimension cutoff `s*`.
- `Papers.arxiv_2501_13659.IsProjectedDigitalNet`,
  `Papers.arxiv_2501_13659.projMinQualityParam`, `Papers.arxiv_2501_13659.IsProductWeights`:
  projected `((t_u), m, s)`-nets, minimal projection quality parameters, and product weights.

## Source correspondence

- `Row_red_250123_arXiv.tex`:
  `\eqref{AKeq:QMC_approx}`, `\eqref{AKeq:def_mat_X}`, `\eqref{AKeq:def_Ci_red}`,
  Section 2.2 (`((t_u), m, s)`-nets), Section 2.3 (product weights),
  `\eqref{AKeq:def_Ci_cr_red}`, and Section 3 Remark 4.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2501_13659

/-! ### 1. QMC quadrature rule and node matrix -/

/-- Quasi-Monte Carlo approximation `Q_N(f) = (1 / N) ∑_{k=0}^{N-1} f(x_kᵀ A)` of
`∫_{[0,1]^s} f(xᵀ A) dx` for an `s × τ` real matrix `A`. -/
noncomputable def qmcApprox {N s τ : ℕ} (f : (Fin τ → ℝ) → ℝ) (x : Fin N → Fin s → ℝ)
    (A : Matrix (Fin s) (Fin τ) ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ k : Fin N, f (A.vecMul (x k))

/-- Definitional unfolding of `qmcApprox`. -/
lemma qmcApprox_def {N s τ : ℕ} (f : (Fin τ → ℝ) → ℝ) (x : Fin N → Fin s → ℝ)
    (A : Matrix (Fin s) (Fin τ) ℝ) :
    qmcApprox f x A = (1 / (N : ℝ)) * ∑ k : Fin N, f (A.vecMul (x k)) := by
  unfold qmcApprox; rfl

/-- The `N × s` node matrix `X` whose `k`-th row is the `k`-th quadrature point `x_kᵀ`. -/
def nodeMatrix {N s : ℕ} (x : Fin N → Fin s → ℝ) : Matrix (Fin N) (Fin s) ℝ :=
  Matrix.of fun k j ↦ x k j

/-- Definitional unfolding of `nodeMatrix`. -/
lemma nodeMatrix_def {N s : ℕ} (x : Fin N → Fin s → ℝ) :
    nodeMatrix x = Matrix.of fun k j ↦ x k j := by
  unfold nodeMatrix; rfl

/-- Entry `(k, j)` of `nodeMatrix x` is `x k j`. -/
@[simp, grind =]
lemma nodeMatrix_apply {N s : ℕ} (x : Fin N → Fin s → ℝ) (k : Fin N) (j : Fin s) :
    nodeMatrix x k j = x k j := by
  unfold nodeMatrix; rfl

/-! ### 2. Reduction indices and reduced generating matrices -/

/-- Reduction indices `0 = w_0 ≤ w_1 ≤ … ≤ w_{s-1}` for `s`-dimensional generating matrices. -/
def IsReductionIndices {s : ℕ} (w : Fin s → ℕ) : Prop :=
  (∀ h : 0 < s, w ⟨0, h⟩ = 0) ∧ Monotone w

/-- Definitional characterization of `IsReductionIndices`. -/
lemma isReductionIndices_iff {s : ℕ} (w : Fin s → ℕ) :
    IsReductionIndices w ↔ (∀ h : 0 < s, w ⟨0, h⟩ = 0) ∧ Monotone w := by
  unfold IsReductionIndices; rfl

/-- Row-reduced `m × m` generating matrix obtained by zeroing the last `min(m, w)` rows of `C`. -/
def rowReduceMatrix {m : ℕ} {R : Type*} [Zero R] (w : ℕ)
    (C : Matrix (Fin m) (Fin m) R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i r ↦ if i.1 < m - min m w then C i r else 0

/-- Definitional unfolding of `rowReduceMatrix`. -/
lemma rowReduceMatrix_def {m : ℕ} {R : Type*} [Zero R] (w : ℕ)
    (C : Matrix (Fin m) (Fin m) R) :
    rowReduceMatrix w C = Matrix.of fun i r ↦ if i.1 < m - min m w then C i r else 0 := by
  unfold rowReduceMatrix; rfl

/-- Entry `(i, r)` of `rowReduceMatrix w C`. -/
@[simp, grind =]
lemma rowReduceMatrix_apply {m : ℕ} {R : Type*} [Zero R] (w : ℕ)
    (C : Matrix (Fin m) (Fin m) R) (i r : Fin m) :
    rowReduceMatrix w C i r = if i.1 < m - min m w then C i r else 0 := by
  unfold rowReduceMatrix; rfl

/-- When `m ≤ w`, `rowReduceMatrix w C` is the zero matrix. -/
lemma rowReduceMatrix_eq_zero {m : ℕ} {R : Type*} [Zero R] {w : ℕ} (hw : m ≤ w)
    (C : Matrix (Fin m) (Fin m) R) :
    rowReduceMatrix w C = 0 := by
  ext i r
  simp [Nat.min_eq_left hw]

/-- Family of row-reduced generating matrices for reduction indices `w : Fin s → ℕ`. -/
def rowReduceMatrices {m s : ℕ} {R : Type*} [Zero R] (w : Fin s → ℕ)
    (C : Fin s → Matrix (Fin m) (Fin m) R) : Fin s → Matrix (Fin m) (Fin m) R :=
  fun j ↦ rowReduceMatrix (w j) (C j)

/-- Definitional unfolding of `rowReduceMatrices`. -/
lemma rowReduceMatrices_def {m s : ℕ} {R : Type*} [Zero R] (w : Fin s → ℕ)
    (C : Fin s → Matrix (Fin m) (Fin m) R) :
    rowReduceMatrices w C = fun j ↦ rowReduceMatrix (w j) (C j) := by
  unfold rowReduceMatrices; rfl

/-- Coordinate `j` of `rowReduceMatrices w C`. -/
@[simp, grind =]
lemma rowReduceMatrices_apply {m s : ℕ} {R : Type*} [Zero R] (w : Fin s → ℕ)
    (C : Fin s → Matrix (Fin m) (Fin m) R) (j : Fin s) :
    rowReduceMatrices w C j = rowReduceMatrix (w j) (C j) := by
  unfold rowReduceMatrices; rfl

/-- Column-reduced `m × m` generating matrix obtained by zeroing the last `min(m, w)` columns
of `C`. -/
def colReduceMatrix {m : ℕ} {R : Type*} [Zero R] (w : ℕ)
    (C : Matrix (Fin m) (Fin m) R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i r ↦ if r.1 < m - min m w then C i r else 0

/-- Definitional unfolding of `colReduceMatrix`. -/
lemma colReduceMatrix_def {m : ℕ} {R : Type*} [Zero R] (w : ℕ)
    (C : Matrix (Fin m) (Fin m) R) :
    colReduceMatrix w C = Matrix.of fun i r ↦ if r.1 < m - min m w then C i r else 0 := by
  unfold colReduceMatrix; rfl

/-- Entry `(i, r)` of `colReduceMatrix w C`. -/
@[simp, grind =]
lemma colReduceMatrix_apply {m : ℕ} {R : Type*} [Zero R] (w : ℕ)
    (C : Matrix (Fin m) (Fin m) R) (i r : Fin m) :
    colReduceMatrix w C i r = if r.1 < m - min m w then C i r else 0 := by
  unfold colReduceMatrix; rfl

/-- Family of column-reduced generating matrices for reduction indices `w : Fin s → ℕ`. -/
def colReduceMatrices {m s : ℕ} {R : Type*} [Zero R] (w : Fin s → ℕ)
    (C : Fin s → Matrix (Fin m) (Fin m) R) : Fin s → Matrix (Fin m) (Fin m) R :=
  fun j ↦ colReduceMatrix (w j) (C j)

/-- Coordinate `j` of `colReduceMatrices w C`. -/
@[simp, grind =]
lemma colReduceMatrices_apply {m s : ℕ} {R : Type*} [Zero R] (w : Fin s → ℕ)
    (C : Fin s → Matrix (Fin m) (Fin m) R) (j : Fin s) :
    colReduceMatrices w C j = colReduceMatrix (w j) (C j) := by
  unfold colReduceMatrices; rfl

/-- Symmetric column-row-reduced `m × m` generating matrix obtained by zeroing both the last
`min(m, w)` rows and the last `min(m, w)` columns of `C`. -/
def colRowReduceMatrix {m : ℕ} {R : Type*} [Zero R] (w : ℕ)
    (C : Matrix (Fin m) (Fin m) R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i r ↦ if i.1 < m - min m w ∧ r.1 < m - min m w then C i r else 0

/-- Definitional unfolding of `colRowReduceMatrix`. -/
lemma colRowReduceMatrix_def {m : ℕ} {R : Type*} [Zero R] (w : ℕ)
    (C : Matrix (Fin m) (Fin m) R) :
    colRowReduceMatrix w C =
      Matrix.of fun i r ↦ if i.1 < m - min m w ∧ r.1 < m - min m w then C i r else 0 := by
  unfold colRowReduceMatrix; rfl

/-- Entry `(i, r)` of `colRowReduceMatrix w C`. -/
@[simp, grind =]
lemma colRowReduceMatrix_apply {m : ℕ} {R : Type*} [Zero R] (w : ℕ)
    (C : Matrix (Fin m) (Fin m) R) (i r : Fin m) :
    colRowReduceMatrix w C i r =
      if i.1 < m - min m w ∧ r.1 < m - min m w then C i r else 0 := by
  unfold colRowReduceMatrix; rfl

/-- When `m ≤ w`, `colRowReduceMatrix w C` is the zero matrix. -/
lemma colRowReduceMatrix_eq_zero {m : ℕ} {R : Type*} [Zero R] {w : ℕ} (hw : m ≤ w)
    (C : Matrix (Fin m) (Fin m) R) :
    colRowReduceMatrix w C = 0 := by
  ext i r
  simp [Nat.min_eq_left hw]

/-- Family of symmetric column-row-reduced generating matrices. -/
def colRowReduceMatrices {m s : ℕ} {R : Type*} [Zero R] (w : Fin s → ℕ)
    (C : Fin s → Matrix (Fin m) (Fin m) R) : Fin s → Matrix (Fin m) (Fin m) R :=
  fun j ↦ colRowReduceMatrix (w j) (C j)

/-- Coordinate `j` of `colRowReduceMatrices w C`. -/
@[simp, grind =]
lemma colRowReduceMatrices_apply {m s : ℕ} {R : Type*} [Zero R] (w : Fin s → ℕ)
    (C : Fin s → Matrix (Fin m) (Fin m) R) (j : Fin s) :
    colRowReduceMatrices w C j = colRowReduceMatrix (w j) (C j) := by
  unfold colRowReduceMatrices; rfl

/-- Asymmetric column-row-reduced `m × m` generating matrix obtained by zeroing the last
`min(m, wr)` rows and the last `min(m, wc)` columns of `C`. -/
def asymmetricColRowReduceMatrix {m : ℕ} {R : Type*} [Zero R] (wr wc : ℕ)
    (C : Matrix (Fin m) (Fin m) R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i r ↦ if i.1 < m - min m wr ∧ r.1 < m - min m wc then C i r else 0

/-- Definitional unfolding of `asymmetricColRowReduceMatrix`. -/
lemma asymmetricColRowReduceMatrix_def {m : ℕ} {R : Type*} [Zero R] (wr wc : ℕ)
    (C : Matrix (Fin m) (Fin m) R) :
    asymmetricColRowReduceMatrix wr wc C =
      Matrix.of fun i r ↦ if i.1 < m - min m wr ∧ r.1 < m - min m wc then C i r else 0 := by
  unfold asymmetricColRowReduceMatrix; rfl

/-- Entry `(i, r)` of `asymmetricColRowReduceMatrix wr wc C`. -/
@[simp, grind =]
lemma asymmetricColRowReduceMatrix_apply {m : ℕ} {R : Type*} [Zero R] (wr wc : ℕ)
    (C : Matrix (Fin m) (Fin m) R) (i r : Fin m) :
    asymmetricColRowReduceMatrix wr wc C i r =
      if i.1 < m - min m wr ∧ r.1 < m - min m wc then C i r else 0 := by
  unfold asymmetricColRowReduceMatrix; rfl

/-- Family of asymmetric column-row-reduced generating matrices. -/
def asymmetricColRowReduceMatrices {m s : ℕ} {R : Type*} [Zero R] (wr wc : Fin s → ℕ)
    (C : Fin s → Matrix (Fin m) (Fin m) R) : Fin s → Matrix (Fin m) (Fin m) R :=
  fun j ↦ asymmetricColRowReduceMatrix (wr j) (wc j) (C j)

/-- Coordinate `j` of `asymmetricColRowReduceMatrices wr wc C`. -/
@[simp, grind =]
lemma asymmetricColRowReduceMatrices_apply {m s : ℕ} {R : Type*} [Zero R] (wr wc : Fin s → ℕ)
    (C : Fin s → Matrix (Fin m) (Fin m) R) (j : Fin s) :
    asymmetricColRowReduceMatrices wr wc C j =
      asymmetricColRowReduceMatrix (wr j) (wc j) (C j) := by
  unfold asymmetricColRowReduceMatrices; rfl

/-! ### 3. Active coordinate set `s*`, projected nets, and product weights -/

/-- Set of active coordinates `j ∈ Fin s` with `w j < m` (where the reduced generating matrix is
not forced to vanish identically). -/
def activeCoordSet {s : ℕ} (m : ℕ) (w : Fin s → ℕ) : Finset (Fin s) :=
  Finset.univ.filter fun j ↦ w j < m

/-- Definitional unfolding of `activeCoordSet`. -/
lemma activeCoordSet_def {s : ℕ} (m : ℕ) (w : Fin s → ℕ) :
    activeCoordSet m w = Finset.univ.filter fun j ↦ w j < m := by
  unfold activeCoordSet; rfl

/-- Membership in `activeCoordSet m w`. -/
@[simp, grind =]
lemma mem_activeCoordSet {s : ℕ} {m : ℕ} {w : Fin s → ℕ} {j : Fin s} :
    j ∈ activeCoordSet m w ↔ w j < m := by
  simp [activeCoordSet]

/-- Number `s*` of active coordinates `j` with `w j < m`. -/
def activeCoordCount {s : ℕ} (m : ℕ) (w : Fin s → ℕ) : ℕ :=
  (activeCoordSet m w).card

/-- Definitional unfolding of `activeCoordCount`. -/
lemma activeCoordCount_def {s : ℕ} (m : ℕ) (w : Fin s → ℕ) :
    activeCoordCount m w = (activeCoordSet m w).card := by
  unfold activeCoordCount; rfl

/-- For monotone `w`, the active coordinates `w j < m` form the initial segment
`j.1 < activeCoordCount m w`. -/
lemma mem_activeCoordSet_iff_val_lt {s : ℕ} {m : ℕ} {w : Fin s → ℕ} (hw : Monotone w)
    (j : Fin s) :
    j ∈ activeCoordSet m w ↔ j.1 < activeCoordCount m w := by
  have heq : activeCoordSet m w =
      Finset.univ.filter fun i : Fin s ↦ i.1 < activeCoordCount m w := by
    ext i
    simp only [mem_activeCoordSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hi
      have hsub : Finset.univ.filter (fun l : Fin s ↦ l.1 ≤ i.1) ⊆ activeCoordSet m w := by
        intro l hl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
        rw [mem_activeCoordSet]
        exact lt_of_le_of_lt (hw (Fin.le_def.2 hl)) hi
      have hcard := Finset.card_le_card hsub
      have hcard_le : (Finset.univ.filter (fun l : Fin s ↦ l.1 ≤ i.1)).card = i.1 + 1 := by
        have hbij : Finset.univ.filter (fun l : Fin s ↦ l.1 ≤ i.1) =
            (Finset.range (i.1 + 1)).attachFin (fun n hn ↦
              lt_of_lt_of_le (Finset.mem_range.1 hn) (Nat.succ_le_of_lt i.2)) := by
          ext l
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
            Finset.mem_range]
          omega
        rw [hbij, Finset.card_attachFin, Finset.card_range]
      rw [activeCoordCount_def]
      omega
    · intro hi
      by_contra hnot
      have hsub : activeCoordSet m w ⊆ Finset.univ.filter (fun l : Fin s ↦ l.1 < i.1) := by
        intro l hl
        rw [mem_activeCoordSet] at hl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hge
        have hle : w i ≤ w l := hw (Fin.le_def.2 (by omega))
        omega
      have hcard := Finset.card_le_card hsub
      have hcard_lt : (Finset.univ.filter (fun l : Fin s ↦ l.1 < i.1)).card = i.1 := by
        have hbij : Finset.univ.filter (fun l : Fin s ↦ l.1 < i.1) =
            (Finset.range i.1).attachFin (fun n hn ↦
              lt_trans (Finset.mem_range.1 hn) i.2) := by
          ext l
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
            Finset.mem_range]
        rw [hbij, Finset.card_attachFin, Finset.card_range]
      rw [activeCoordCount_def] at hi
      omega
  rw [heq]
  simp

/-- A digital `((t_u)_{\emptyset \neq u \subseteq [s]}, m, s)`-net over `ZMod b`: every nonempty
coordinate projection onto `u` is a `(tProj u, m, |u|)`-net in base `b`. -/
def IsProjectedDigitalNet (b m s : ℕ) (tProj : Finset (Fin s) → ℕ)
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod b)) : Prop :=
  1 ≤ s ∧ ∀ u : Finset (Fin s), u.Nonempty →
    QMC.IsTMSNet b (tProj u) m u.card (QMC.projPoints (QMC.digitalNetPoint b m s C) u)

/-- Definitional characterization of `IsProjectedDigitalNet`. -/
lemma isProjectedDigitalNet_iff (b m s : ℕ) (tProj : Finset (Fin s) → ℕ)
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod b)) :
    IsProjectedDigitalNet b m s tProj C ↔
      1 ≤ s ∧ ∀ u : Finset (Fin s), u.Nonempty →
        QMC.IsTMSNet b (tProj u) m u.card (QMC.projPoints (QMC.digitalNetPoint b m s C) u) := by
  unfold IsProjectedDigitalNet; rfl

/-- Minimal quality parameter of the coordinate projection of a `b^m`-point set onto `u`. -/
noncomputable def projMinQualityParam (b m s : ℕ) (P : Fin (b ^ m) → Fin s → ℝ)
    (u : Finset (Fin s)) : ℕ :=
  QMC.minQualityParam b m u.card (QMC.projPoints P u)

/-- Definitional unfolding of `projMinQualityParam`. -/
lemma projMinQualityParam_def (b m s : ℕ) (P : Fin (b ^ m) → Fin s → ℝ)
    (u : Finset (Fin s)) :
    projMinQualityParam b m s P u = QMC.minQualityParam b m u.card (QMC.projPoints P u) := by
  unfold projMinQualityParam; rfl

/-- Positive non-increasing product weights `γ_u = ∏_{j ∈ u} γ_j` with `0 < γ_{s-1} ≤ … ≤ γ_0`. -/
def IsProductWeights {s : ℕ} (γ1 : Fin s → ℝ) (γ : Finset (Fin s) → ℝ) : Prop :=
  (∀ j, 0 < γ1 j) ∧ Antitone γ1 ∧ ∀ u : Finset (Fin s), γ u = ∏ j ∈ u, γ1 j

/-- Definitional characterization of `IsProductWeights`. -/
lemma isProductWeights_iff {s : ℕ} (γ1 : Fin s → ℝ) (γ : Finset (Fin s) → ℝ) :
    IsProductWeights γ1 γ ↔
      (∀ j, 0 < γ1 j) ∧ Antitone γ1 ∧ ∀ u : Finset (Fin s), γ u = ∏ j ∈ u, γ1 j := by
  unfold IsProductWeights; rfl

/-- Product weights are strictly positive on every subset `u`. -/
lemma IsProductWeights.pos {s : ℕ} {γ1 : Fin s → ℝ} {γ : Finset (Fin s) → ℝ}
    (hγ : IsProductWeights γ1 γ) (u : Finset (Fin s)) :
    0 < γ u := by
  rw [hγ.2.2 u]
  exact Finset.prod_pos fun j _ ↦ hγ.1 j

/-- Product weights are non-negative on every subset `u`. -/
lemma IsProductWeights.nonneg {s : ℕ} {γ1 : Fin s → ℝ} {γ : Finset (Fin s) → ℝ}
    (hγ : IsProductWeights γ1 γ) (u : Finset (Fin s)) :
    0 ≤ γ u :=
  (hγ.pos u).le

end Papers.arxiv_2501_13659
