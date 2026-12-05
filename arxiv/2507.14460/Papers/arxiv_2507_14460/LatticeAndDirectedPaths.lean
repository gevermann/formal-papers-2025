module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Díaz, "A Continuous Analogue for
   Young Diagrams", arXiv:2507.14460 (v1), https://arxiv.org/abs/2507.14460v1. Original paper
   copyright (c) 2025 Rafael Díaz, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2507_14460.CompositionsAndSimplex

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discrete Young Diagrams, Lattice Paths, and Directed Paths

This module formalizes Section 4 of Rafael Díaz, *A Continuous Analogue for Young Diagrams*
(`arXiv:2507.14460v1`, `cafd.tex`, lines 228–312, Figure `\label{fig:yd}`, Remark 8) in Lean 4 with
standard Lean axioms:

- Discrete Young diagrams $\mathrm{Y}(m, n)$ and $\mathrm{Y}(m, n, a)$ on `YoungDiagram`, their
  area-sum decomposition $|\mathrm{Y}(m, n)| = \sum_{a = m + n - 1}^{n m} |\mathrm{Y}(m, n, a)|$,
  conjugation symmetry $|\mathrm{Y}(m, n, a)| = |\mathrm{Y}(n, m, a)|$,
  $|\mathrm{Y}(m, n)| = |\mathrm{Y}(n, m)|$, and Figure 1's partition $(6, 5, 3, 3, 1)$
  (`sortedGE_fig1`, `ydExampleFig1`) and its conjugate `(5, 4, 4, 2, 2, 1)`
  (`ydExampleFig1_transpose_rowLens`) together with its $11$-step lattice path `latticePathFig1`.
- East-north unit lattice paths $\mathrm{L}(m, n)$ (`EastNorthLatticePath`) and their explicit
  area-preserving bijections with $\mathrm{Y}(m, n)$ (`youngDiagramLatticePathEquiv`) and
  $\mathrm{Y}(m, n, a)$ (`youngDiagramLatticePathAreaEquiv`).
- Continuous east-north directed paths $\mathrm{P}_n(x, y)$ (`DirectedPath`), Remark 8's explicit
  $8$-step directed path bounding the partition $(6, 5, 3, 3, 1)$, the Cartesian coordinate
  bijection `directedPathCoordEquiv : DirectedPath n x y ≃ diagramCoordPolytope n x y`,
  its polytope volume $\frac{x^{n-1}}{(n-1)!}\frac{y^{n-1}}{(n-1)!}$, and recursive integral.

## Formalization Notes

- None in Section 4.
-/

@[expose] public section

namespace Papers.arxiv_2507_14460

open MeasureTheory Set
open scoped Topology Interval

/-! ### Discrete Young Diagrams `Y(m, n)` and `Y(m, n, a)` -/

lemma isLowerSet_iff_finset (s : Finset (ℕ × ℕ)) :
    IsLowerSet (s : Set (ℕ × ℕ)) ↔
      ∀ c ∈ s, ∀ i ∈ Finset.range (c.1 + 1), ∀ j ∈ Finset.range (c.2 + 1), (i, j) ∈ s := by
  constructor
  · intro hs c hc i hi j hj
    rw [Finset.mem_range, Nat.lt_succ_iff] at hi hj
    exact hs (Prod.mk_le_mk.mpr ⟨hi, hj⟩) hc
  · rintro hs ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ ⟨hi, hj⟩ hc
    exact hs (i₂, j₂) hc i₁ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
      j₁ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

/-- Decidable instance for lower-set membership of finite grid-cell sets. -/
local instance decidableIsLowerSetCoe (s : Finset (ℕ × ℕ)) :
    Decidable (IsLowerSet (s : Set (ℕ × ℕ))) :=
  decidable_of_iff' _ (isLowerSet_iff_finset s)

/-- Convert a finite set of grid cells into a `YoungDiagram` when it is a lower set. -/
def toYoungDiagram (s : Finset (ℕ × ℕ)) : Option YoungDiagram :=
  if hs : IsLowerSet (s : Set (ℕ × ℕ)) then some ⟨s, hs⟩ else none

private lemma toYoungDiagram_eq_some_iff {s : Finset (ℕ × ℕ)} {μ : YoungDiagram} :
    toYoungDiagram s = some μ ↔ μ.cells = s := by
  unfold toYoungDiagram
  split_ifs with hs
  · constructor
    · intro h
      injection h with h'
      subst h'
      rfl
    · intro h
      subst h
      rfl
  · exact ⟨by simp, fun h ↦ absurd (h ▸ μ.isLowerSet) hs⟩

lemma toYoungDiagram_inj (s₁ s₂ : Finset (ℕ × ℕ)) (μ : YoungDiagram)
    (h₁ : toYoungDiagram s₁ = some μ) (h₂ : toYoungDiagram s₂ = some μ) : s₁ = s₂ := by
  rw [toYoungDiagram_eq_some_iff] at h₁ h₂
  exact h₁.symm.trans h₂

/-- The finite set $\mathrm{Y}(m, n)$ of discrete Young diagrams of width $m$ (`rowLen 0 = m`) and
height $n$ (`colLen 0 = n`). -/
def youngDiagramsOfShape (m n : ℕ) : Finset YoungDiagram :=
  (((Finset.range n ×ˢ Finset.range m).powerset).filterMap
    toYoungDiagram toYoungDiagram_inj).filter
    (fun μ ↦ μ.rowLen 0 = m ∧ μ.colLen 0 = n)

/-- The finite set $\mathrm{Y}(m, n, a)$ of discrete Young diagrams of width $m$, height $n$, and
area (number of cells) $a$. -/
def youngDiagramsOfShapeArea (m n a : ℕ) : Finset YoungDiagram :=
  (youngDiagramsOfShape m n).filter (fun μ ↦ μ.card = a)

theorem youngDiagramsOfShapeArea_def (m n a : ℕ) :
    youngDiagramsOfShapeArea m n a =
      (youngDiagramsOfShape m n).filter (fun μ ↦ μ.card = a) := rfl

private lemma cells_subset_range_prod_of_shape {μ : YoungDiagram} {m n : ℕ}
    (hm : μ.rowLen 0 = m) (hn : μ.colLen 0 = n) :
    μ.cells ⊆ Finset.range n ×ˢ Finset.range m := by
  rintro ⟨i, j⟩ hij
  rw [YoungDiagram.mem_cells] at hij
  have hi0 : (i, 0) ∈ μ := μ.up_left_mem le_rfl (Nat.zero_le j) hij
  have hj0 : (0, j) ∈ μ := μ.up_left_mem (Nat.zero_le i) le_rfl hij
  rw [YoungDiagram.mem_iff_lt_colLen, hn] at hi0
  rw [YoungDiagram.mem_iff_lt_rowLen, hm] at hj0
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi0, Finset.mem_range.mpr hj0⟩

@[simp]
theorem mem_youngDiagramsOfShape {m n : ℕ} {μ : YoungDiagram} :
    μ ∈ youngDiagramsOfShape m n ↔ μ.rowLen 0 = m ∧ μ.colLen 0 = n := by
  unfold youngDiagramsOfShape
  simp only [Finset.mem_filter, Finset.mem_filterMap,
    toYoungDiagram_eq_some_iff, Finset.mem_powerset]
  refine ⟨fun h ↦ h.2, fun ⟨hm, hn⟩ ↦
    ⟨⟨μ.cells, cells_subset_range_prod_of_shape hm hn, rfl⟩, hm, hn⟩⟩

theorem mem_youngDiagramsOfShapeArea {m n a : ℕ} {μ : YoungDiagram} :
    μ ∈ youngDiagramsOfShapeArea m n a ↔ μ.rowLen 0 = m ∧ μ.colLen 0 = n ∧ μ.card = a :=
  (Finset.mem_filter.trans (and_congr_left' mem_youngDiagramsOfShape)).trans and_assoc

/-- Any Young diagram of positive width $m$ and positive height $n$ has at least $m + n - 1$
cells and at most $n m$ cells. -/
theorem card_bounds_of_mem_youngDiagramsOfShape {m n : ℕ} (hm : 1 ≤ m) (_hn : 1 ≤ n)
    {μ : YoungDiagram} (hμ : μ ∈ youngDiagramsOfShape m n) :
    m + n - 1 ≤ μ.card ∧ μ.card ≤ n * m := by
  obtain ⟨hrow, hcol⟩ := mem_youngDiagramsOfShape.mp hμ
  constructor
  · have hsub : μ.row 0 ∪ μ.col 0 ⊆ μ.cells :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hinter : μ.row 0 ∩ μ.col 0 = {(0, 0)} := by
      ext ⟨i, j⟩
      simp only [Finset.mem_inter, YoungDiagram.mem_row_iff, YoungDiagram.mem_col_iff,
        Finset.mem_singleton, Prod.mk.injEq]
      refine ⟨fun h ↦ ⟨h.1.2, h.2.2⟩, ?_⟩
      rintro ⟨rfl, rfl⟩
      have h00 : (0, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
      exact ⟨⟨h00, rfl⟩, ⟨h00, rfl⟩⟩
    have hcard := Finset.card_union_add_card_inter (μ.row 0) (μ.col 0)
    rw [hinter, Finset.card_singleton, ← μ.rowLen_eq_card, ← μ.colLen_eq_card, hrow, hcol] at hcard
    have hle : (μ.row 0 ∪ μ.col 0).card ≤ μ.card := Finset.card_le_card hsub
    omega
  · calc
      μ.card ≤ (Finset.range n ×ˢ Finset.range m).card :=
        Finset.card_le_card (cells_subset_range_prod_of_shape hrow hcol)
      _ = n * m := by simp

/-- The total number of Young diagrams of width $m \ge 1$ and height $n \ge 1$ decomposes over
all possible areas $m + n - 1 \le a \le n m$. -/
theorem card_youngDiagramsOfShape_eq_sum {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (youngDiagramsOfShape m n).card =
      ∑ a ∈ Finset.Icc (m + n - 1) (n * m), (youngDiagramsOfShapeArea m n a).card := by
  refine Finset.card_eq_sum_card_fiberwise fun μ hμ ↦ ?_
  exact Finset.mem_Icc.mpr (card_bounds_of_mem_youngDiagramsOfShape hm hn hμ)

/-- Conjugation (`YoungDiagram.transpose`) maps $\mathrm{Y}(m, n)$ bijectively onto
$\mathrm{Y}(n, m)$. -/
def youngDiagramsOfShapeTransposeEquiv (m n : ℕ) :
    {μ // μ ∈ youngDiagramsOfShape m n} ≃ {μ // μ ∈ youngDiagramsOfShape n m} where
  toFun μ := ⟨μ.1.transpose, by
    obtain ⟨hr, hc⟩ := mem_youngDiagramsOfShape.mp μ.2
    exact mem_youngDiagramsOfShape.mpr ⟨by simp [hc], by simp [hr]⟩⟩
  invFun μ := ⟨μ.1.transpose, by
    obtain ⟨hr, hc⟩ := mem_youngDiagramsOfShape.mp μ.2
    exact mem_youngDiagramsOfShape.mpr ⟨by simp [hc], by simp [hr]⟩⟩
  left_inv μ := Subtype.ext μ.1.transpose_transpose
  right_inv μ := Subtype.ext μ.1.transpose_transpose

/-- Conjugation (`YoungDiagram.transpose`) maps $\mathrm{Y}(m, n, a)$ bijectively onto
$\mathrm{Y}(n, m, a)$. -/
def youngDiagramsOfShapeAreaTransposeEquiv (m n a : ℕ) :
    {μ // μ ∈ youngDiagramsOfShapeArea m n a} ≃ {μ // μ ∈ youngDiagramsOfShapeArea n m a} where
  toFun μ := ⟨μ.1.transpose, by
    obtain ⟨hr, hc, ha⟩ := mem_youngDiagramsOfShapeArea.mp μ.2
    exact mem_youngDiagramsOfShapeArea.mpr ⟨by simp [hc], by simp [hr], by simp [ha]⟩⟩
  invFun μ := ⟨μ.1.transpose, by
    obtain ⟨hr, hc, ha⟩ := mem_youngDiagramsOfShapeArea.mp μ.2
    exact mem_youngDiagramsOfShapeArea.mpr ⟨by simp [hc], by simp [hr], by simp [ha]⟩⟩
  left_inv μ := Subtype.ext μ.1.transpose_transpose
  right_inv μ := Subtype.ext μ.1.transpose_transpose

/-- Conjugation symmetry $|\mathrm{Y}(m, n, a)| = |\mathrm{Y}(n, m, a)|$. -/
theorem card_youngDiagramsOfShapeArea_comm (m n a : ℕ) :
    (youngDiagramsOfShapeArea m n a).card = (youngDiagramsOfShapeArea n m a).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (youngDiagramsOfShapeAreaTransposeEquiv m n a)

/-- Conjugation symmetry $|\mathrm{Y}(m, n)| = |\mathrm{Y}(n, m)|$. -/
theorem card_youngDiagramsOfShape_comm (m n : ℕ) :
    (youngDiagramsOfShape m n).card = (youngDiagramsOfShape n m).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (youngDiagramsOfShapeTransposeEquiv m n)

/-! ### East-North Unit Lattice Paths `L(m, n)` and Bijection with `Y(m, n)` -/

/-- A discrete east-north unit lattice path in $\mathrm{L}(m, n)$ from $(0, 0)$ to $(m, n)$ of
length $m + n$ whose first step moves east and whose last step moves north (when $m + n > 0$). -/
@[ext]
structure EastNorthLatticePath (m n : ℕ) where
  /-- The $m + n + 1$ lattice vertices along the path. -/
  pts : Fin (m + n + 1) → ℕ × ℕ
  /-- The path starts at $(0, 0)$. -/
  pts_zero : pts 0 = (0, 0)
  /-- The path ends at $(m, n)$. -/
  pts_last : pts (Fin.last (m + n)) = (m, n)
  /-- Each step moves either one unit east $(1, 0)$ or one unit north $(0, 1)$. -/
  step_unit : ∀ k : Fin (m + n),
    pts k.succ = ((pts k.castSucc).1 + 1, (pts k.castSucc).2) ∨
      pts k.succ = ((pts k.castSucc).1, (pts k.castSucc).2 + 1)
  /-- When $m + n > 0$, the initial step moves east to $(1, 0)$. -/
  first_east : ∀ h : 0 < m + n, pts ⟨1, Nat.succ_lt_succ h⟩ = (1, 0)
  /-- When $m + n > 0$, the final step moves north. -/
  last_north : ∀ h : 0 < m + n,
    pts (Fin.last (m + n)) =
      ((pts ⟨m + n - 1, by omega⟩).1, (pts ⟨m + n - 1, by omega⟩).2 + 1)

/-- The integer area enclosed between the left-top boundary $(0, 0)-(0, n)-(m, n)$ and a discrete
east-north lattice path $p \in \mathrm{L}(m, n)$, computed by summing horizontal abscissas across
north steps. -/
def latticePathArea {m n : ℕ} (p : EastNorthLatticePath m n) : ℕ :=
  ∑ k : Fin (m + n), (p.pts k.castSucc).1 * ((p.pts k.succ).2 - (p.pts k.castSucc).2)

theorem latticePathArea_def {m n : ℕ} (p : EastNorthLatticePath m n) :
    latticePathArea p =
      ∑ k : Fin (m + n), (p.pts k.castSucc).1 * ((p.pts k.succ).2 - (p.pts k.castSucc).2) := rfl

private lemma eastNorthLatticePath_coord_sum {m n : ℕ} (p : EastNorthLatticePath m n)
    (t : Fin (m + n + 1)) : (p.pts t).1 + (p.pts t).2 = t.val := by
  obtain ⟨v, hv⟩ := t
  induction v with
  | zero =>
    have h0 : (⟨0, hv⟩ : Fin (m + n + 1)) = 0 := rfl
    rw [h0, p.pts_zero]
    simp
  | succ k ih =>
    have hk : k < m + n := by omega
    have hih := ih (by omega)
    have hstep := p.step_unit ⟨k, hk⟩
    have hsucc : (⟨k + 1, hv⟩ : Fin (m + n + 1)) = (⟨k, hk⟩ : Fin (m + n)).succ := rfl
    have hcast : (⟨k, by omega⟩ : Fin (m + n + 1)) = (⟨k, hk⟩ : Fin (m + n)).castSucc := rfl
    rw [hsucc]
    rw [hcast] at hih
    simp only [Fin.val_castSucc] at hih
    rcases hstep with h1 | h2
    · rw [h1]; dsimp at hih ⊢; omega
    · rw [h2]; dsimp at hih ⊢; omega

private lemma eastNorthLatticePath_snd_mono {m n : ℕ} (p : EastNorthLatticePath m n) :
    Monotone (fun t : Fin (m + n + 1) ↦ (p.pts t).2) := by
  refine Fin.monotone_iff_le_succ.mpr fun k ↦ ?_
  rcases p.step_unit k with h1 | h2
  · rw [h1]
  · rw [h2]; dsimp; omega

private lemma eastNorthLatticePath_fst_mono {m n : ℕ} (p : EastNorthLatticePath m n) :
    Monotone (fun t : Fin (m + n + 1) ↦ (p.pts t).1) := by
  refine Fin.monotone_iff_le_succ.mpr fun k ↦ ?_
  rcases p.step_unit k with h1 | h2
  · rw [h1]; dsimp; omega
  · rw [h2]

/-- Index of the unique north step crossing from height $r$ to $r + 1$ in an east-north unit
lattice path $p \in \mathrm{L}(m, n)$. -/
def northStepIndex {m n : ℕ} (p : EastNorthLatticePath m n) (r : Fin n) : Fin (m + n) :=
  let S := Finset.univ.filter (fun t : Fin (m + n + 1) ↦ r.val + 1 ≤ (p.pts t).2)
  have hS : S.Nonempty :=
    ⟨Fin.last (m + n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [p.pts_last]; exact r.isLt⟩⟩
  let t₀ := S.min' hS
  have ht₀_pos : 0 < t₀.val := by
    have ht₀_mem : S.min' hS ∈ S := Finset.min'_mem S hS
    rw [Finset.mem_filter] at ht₀_mem
    by_contra h0
    have hz : S.min' hS = 0 := Fin.ext (Nat.eq_zero_of_not_pos h0)
    rw [hz, p.pts_zero] at ht₀_mem
    dsimp at ht₀_mem
    omega
  ⟨t₀.val - 1, by omega⟩

private lemma northStepIndex_spec {m n : ℕ} (p : EastNorthLatticePath m n) (r : Fin n) :
    (p.pts (northStepIndex p r).castSucc).2 = r.val ∧
      (p.pts (northStepIndex p r).succ).2 = r.val + 1 := by
  dsimp only [northStepIndex]
  set S := Finset.univ.filter (fun t : Fin (m + n + 1) ↦ r.val + 1 ≤ (p.pts t).2)
  have hS : S.Nonempty :=
    ⟨Fin.last (m + n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [p.pts_last]; exact r.isLt⟩⟩
  have ht₀_mem : S.min' hS ∈ S := Finset.min'_mem S hS
  rw [Finset.mem_filter] at ht₀_mem
  have ht₀_pos : 0 < (S.min' hS).val := by
    by_contra h0
    have hz : S.min' hS = 0 := Fin.ext (Nat.eq_zero_of_not_pos h0)
    rw [hz, p.pts_zero] at ht₀_mem
    dsimp at ht₀_mem
    omega
  set k₀ : Fin (m + n) := ⟨(S.min' hS).val - 1, by omega⟩
  have hk₀_succ : k₀.succ = S.min' hS := Fin.ext (by simp [k₀]; omega)
  have hnot : ¬ (r.val + 1 ≤ (p.pts k₀.castSucc).2) := by
    intro hle
    have hlt : k₀.castSucc < S.min' hS := hk₀_succ ▸ Fin.castSucc_lt_succ
    exact not_le_of_gt hlt (Finset.min'_le S _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
  have hstep := p.step_unit k₀
  rw [hk₀_succ] at hstep ⊢
  rcases hstep with h1 | h2
  · rw [h1] at ht₀_mem ⊢; dsimp at ht₀_mem ⊢; omega
  · rw [h2] at ht₀_mem ⊢; dsimp at ht₀_mem ⊢; omega

private lemma northStepIndex_unique {m n : ℕ} (p : EastNorthLatticePath m n) (r : Fin n)
    (k : Fin (m + n)) (hk : (p.pts k.castSucc).2 = r.val ∧ (p.pts k.succ).2 = r.val + 1) :
    k = northStepIndex p r := by
  have hk₀ := northStepIndex_spec p r
  by_contra hne
  rcases lt_trichotomy k (northStepIndex p r) with hlt | heq | hgt
  · have hm : (p.pts k.succ).2 ≤ (p.pts (northStepIndex p r).castSucc).2 :=
      eastNorthLatticePath_snd_mono p (Fin.succ_le_castSucc_iff.mpr hlt)
    omega
  · exact hne heq
  · have hm : (p.pts (northStepIndex p r).succ).2 ≤ (p.pts k.castSucc).2 :=
      eastNorthLatticePath_snd_mono p (Fin.succ_le_castSucc_iff.mpr hgt)
    omega

/-- Vertical coordinate at step $t$ of the east-north lattice path reconstructed from monotone row
lengths $L : \mathrm{Fin}\, n \to \mathbb{N}$. -/
def latticePathY (n : ℕ) (L : Fin n → ℕ) (t : ℕ) : ℕ :=
  (Finset.univ.filter (fun r : Fin n ↦ L r + r.val < t)).card

private lemma latticePathY_le {n : ℕ} {L : Fin n → ℕ} (hmono : Monotone L) (t : ℕ) :
    latticePathY n L t ≤ t := by
  have hstrict : StrictMono (fun r : Fin n ↦ L r + r.val) :=
    fun r₁ r₂ hr ↦ Nat.add_lt_add_of_le_of_lt (hmono hr.le) hr
  calc
    latticePathY n L t =
        ((Finset.univ.filter (fun r : Fin n ↦ L r + r.val < t)).image
          (fun r : Fin n ↦ L r + r.val)).card :=
      (Finset.card_image_of_injective _ hstrict.injective).symm
    _ ≤ (Finset.range t).card := by
      refine Finset.card_le_card fun x hx ↦ ?_
      rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
    _ = t := Finset.card_range t

private lemma latticePathY_at_level {n : ℕ} {L : Fin n → ℕ} (hmono : Monotone L) (r : Fin n) :
    latticePathY n L (L r + r.val) = r.val ∧
      latticePathY n L (L r + r.val + 1) = r.val + 1 := by
  have hstrict : StrictMono (fun i : Fin n ↦ L i + i.val) :=
    fun i₁ i₂ hi ↦ Nat.add_lt_add_of_le_of_lt (hmono hi.le) hi
  have hf₁ : Finset.univ.filter (fun i : Fin n ↦ L i + i.val < L r + r.val) = Finset.Iio r := by
    ext i
    simp [hstrict.lt_iff_lt]
  have hf₂ : Finset.univ.filter (fun i : Fin n ↦ L i + i.val < L r + r.val + 1) =
      Finset.Iic r := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Nat.lt_succ_iff]
    exact hstrict.le_iff_le
  rw [latticePathY, latticePathY, hf₁, hf₂]
  simp

private lemma latticePathY_step_of_forall_ne {n : ℕ} {L : Fin n → ℕ} {k : ℕ}
    (hne : ∀ r : Fin n, L r + r.val ≠ k) :
    latticePathY n L (k + 1) = latticePathY n L k := by
  unfold latticePathY
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have := hne r
  omega

/-- Construct an east-north unit lattice path in $\mathrm{L}(m, n)$ from a monotone list of row
lengths $L : \mathrm{Fin}\, n \to \mathbb{N}$ starting at least at $1$ and ending at $m$. -/
def latticePathFromLevels {m n : ℕ} (hn : 1 ≤ n)
    (L : Fin n → ℕ) (hmono : Monotone L) (hpos : 1 ≤ L ⟨0, hn⟩)
    (hlast : L ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = m) : EastNorthLatticePath m n where
  pts t := (t.val - latticePathY n L t.val, latticePathY n L t.val)
  pts_zero := by simp [latticePathY]
  pts_last := by
    have hall : Finset.univ.filter (fun r : Fin n ↦ L r + r.val < m + n) = Finset.univ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hle : L r ≤ m := hlast ▸ hmono (Fin.le_def.mpr (by dsimp; omega))
      omega
    simp [latticePathY, hall]
  step_unit k := by
    by_cases hex : ∃ r : Fin n, L r + r.val = k.val
    · right
      rcases hex with ⟨r, hr⟩
      have ⟨hy₀, hy₁⟩ := latticePathY_at_level hmono r
      simp only [Fin.val_succ, Fin.val_castSucc]
      rw [← hr, hy₀, hy₁]
      ext <;> dsimp; omega
    · left
      push Not at hex
      have hyeq := latticePathY_step_of_forall_ne hex
      have hyle := latticePathY_le hmono k.val
      simp only [Fin.val_succ, Fin.val_castSucc, hyeq]
      ext <;> dsimp; omega
  first_east _ := by
    have h0 : latticePathY n L 1 = 0 := by
      unfold latticePathY
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r _
      have hm0 : L ⟨0, hn⟩ ≤ L r := hmono (Fin.le_def.mpr (Nat.zero_le r.val))
      omega
    simp [h0]
  last_north _ := by
    let r_last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    have hr_eq : L r_last + r_last.val = m + n - 1 := by
      dsimp [r_last]
      omega
    have ⟨hy₀, hy₁⟩ := latticePathY_at_level hmono r_last
    have hm1 : m + n - 1 + 1 = m + n := by omega
    rw [hr_eq] at hy₀ hy₁
    rw [hm1] at hy₁
    simp only [Fin.val_last, hy₀, hy₁]
    ext <;> dsimp; omega

private lemma latticePathY_northStepIndex {m n : ℕ} (p : EastNorthLatticePath m n)
    (t : Fin (m + n + 1)) :
    (Finset.univ.filter (fun r : Fin n ↦ (northStepIndex p r).val < t.val)).card =
      (p.pts t).2 := by
  have hy_le_n : (p.pts t).2 ≤ n := by
    have hm : (p.pts t).2 ≤ (p.pts (Fin.last (m + n))).2 :=
      eastNorthLatticePath_snd_mono p (Fin.le_last t)
    simpa [p.pts_last] using hm
  have hiff : ∀ r : Fin n, (northStepIndex p r).val < t.val ↔ r.val < (p.pts t).2 := by
    intro r
    have ⟨hc, hs⟩ := northStepIndex_spec p r
    constructor
    · intro hlt
      have hle : (northStepIndex p r).succ ≤ t := Fin.le_def.mpr (by dsimp; omega)
      have hm : (p.pts (northStepIndex p r).succ).2 ≤ (p.pts t).2 :=
        eastNorthLatticePath_snd_mono p hle
      omega
    · intro hlt
      by_contra hge
      push Not at hge
      have hle : t ≤ (northStepIndex p r).castSucc := Fin.le_def.mpr hge
      have hm : (p.pts t).2 ≤ (p.pts (northStepIndex p r).castSucc).2 :=
        eastNorthLatticePath_snd_mono p hle
      omega
  calc
    (Finset.univ.filter (fun r : Fin n ↦ (northStepIndex p r).val < t.val)).card =
        (Finset.univ.filter (fun r : Fin n ↦ r.val < (p.pts t).2)).card := by
      congr 1; ext r; simp [hiff]
    _ = ((Finset.univ.filter (fun r : Fin n ↦ r.val < (p.pts t).2)).map
          ⟨Fin.val, Fin.val_injective⟩).card := (Finset.card_map _).symm
    _ = (Finset.range (p.pts t).2).card := by
      congr 1
      ext k
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_range]
      exact ⟨fun ⟨r, hr, hval⟩ ↦ hval ▸ hr, fun hk ↦ ⟨⟨k, by omega⟩, hk, rfl⟩⟩
    _ = (p.pts t).2 := Finset.card_range _

/-- The antitone list of row lengths extracted from the horizontal abscissas of the north steps
of an east-north unit lattice path $p \in \mathrm{L}(m, n)$. -/
theorem latticePathRowList_sortedGE {m n : ℕ} (p : EastNorthLatticePath m n) :
    (List.ofFn (fun i : Fin n ↦
      (p.pts (northStepIndex p ⟨n - 1 - i.val, by omega⟩).castSucc).1)).SortedGE := by
  refine List.sortedGE_iff_pairwise.mpr (List.pairwise_ofFn.mpr fun i j hij ↦ ?_)
  refine eastNorthLatticePath_fst_mono p (Fin.castSucc_le_castSucc_iff.mpr ?_)
  by_contra hlt
  push Not at hlt
  have hle_snd :
      (p.pts (northStepIndex p ⟨n - 1 - i.val, by omega⟩).succ).2 ≤
        (p.pts (northStepIndex p ⟨n - 1 - j.val, by omega⟩).castSucc).2 :=
    eastNorthLatticePath_snd_mono p (Fin.succ_le_castSucc_iff.mpr hlt)
  have hs₁ := (northStepIndex_spec p ⟨n - 1 - i.val, by omega⟩).2
  have hs₂ := (northStepIndex_spec p ⟨n - 1 - j.val, by omega⟩).1
  dsimp only at hs₁ hs₂
  have hij_val : i.val < j.val := hij
  omega

/-- Explicit bijection between discrete Young diagrams $\mathrm{Y}(m, n)$ of positive width $m$
and positive height $n$ and east-north unit lattice paths $\mathrm{L}(m, n)$. -/
def youngDiagramLatticePathEquiv {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    {μ // μ ∈ youngDiagramsOfShape m n} ≃ EastNorthLatticePath m n where
  toFun μ :=
    latticePathFromLevels hn
      (fun r : Fin n ↦ μ.1.rowLen (n - 1 - r.val))
      (fun _ _ hr ↦ μ.1.rowLen_anti _ _ (by omega))
      (by
        obtain ⟨_, hcol⟩ := mem_youngDiagramsOfShape.mp μ.2
        have hmem : (n - 1, 0) ∈ μ.1 := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
        have hpos : 0 < μ.1.rowLen (n - 1) := YoungDiagram.mem_iff_lt_rowLen.mp hmem
        dsimp; omega)
      (by
        obtain ⟨hrow, _⟩ := mem_youngDiagramsOfShape.mp μ.2
        have hsub : n - 1 - (n - 1) = 0 := by omega
        simpa [hsub] using hrow)
  invFun p :=
    let w : List ℕ := List.ofFn (fun i : Fin n ↦
      (p.pts (northStepIndex p ⟨n - 1 - i.val, by omega⟩).castSucc).1)
    have hw_sorted : w.SortedGE := latticePathRowList_sortedGE p
    have hw_pos : ∀ x ∈ w, 0 < x := by
      intro x hx
      rw [List.mem_ofFn] at hx
      rcases hx with ⟨i, rfl⟩
      have hmn_pos : 0 < m + n := Nat.add_pos_left hm n
      set k := northStepIndex p ⟨n - 1 - i.val, by omega⟩
      have hk_pos : 0 < k.val := by
        by_contra hk0
        have hkeq : k.succ = ⟨1, Nat.succ_lt_succ hmn_pos⟩ := Fin.ext (by simp; omega)
        have hs := (northStepIndex_spec p ⟨n - 1 - i.val, by omega⟩).2
        rw [hkeq, p.first_east hmn_pos] at hs
        dsimp at hs
        omega
      have h1le : (⟨1, Nat.succ_lt_succ hmn_pos⟩ : Fin (m + n + 1)) ≤ k.castSucc :=
        Fin.le_def.mpr hk_pos
      have hfst : (p.pts ⟨1, Nat.succ_lt_succ hmn_pos⟩).1 ≤ (p.pts k.castSucc).1 :=
        eastNorthLatticePath_fst_mono p h1le
      rw [p.first_east hmn_pos] at hfst
      dsimp at hfst
      omega
    ⟨YoungDiagram.ofRowLens w hw_sorted, by
      refine mem_youngDiagramsOfShape.mpr ⟨?_, ?_⟩
      · have hlen : w.length = n := List.length_ofFn
        have h0 := YoungDiagram.rowLen_ofRowLens (hw := hw_sorted) ⟨0, by omega⟩
        have h0' : (YoungDiagram.ofRowLens w hw_sorted).rowLen 0 =
            (p.pts (northStepIndex p ⟨n - 1 - 0, by omega⟩).castSucc).1 := by
          simpa [w] using h0
        rw [h0']
        have hlast_north := p.last_north (by omega)
        have hlast_eq := p.pts_last
        let k_last : Fin (m + n) := ⟨m + n - 1, by omega⟩
        have hk_spec : (p.pts k_last.castSucc).2 = n - 1 ∧ (p.pts k_last.succ).2 = n - 1 + 1 := by
          have hk_succ : k_last.succ = Fin.last (m + n) := Fin.ext (by simp [k_last]; omega)
          rw [hk_succ]
          have hln := hlast_north
          rw [hlast_eq] at hln ⊢
          have hpair := Prod.mk.inj hln
          have hcast_eq : (p.pts k_last.castSucc).2 = (p.pts ⟨m + n - 1, by omega⟩).2 := rfl
          exact ⟨by omega, by dsimp; omega⟩
        have hkeq : northStepIndex p ⟨n - 1 - 0, by omega⟩ = k_last :=
          (northStepIndex_unique p ⟨n - 1 - 0, by omega⟩ k_last hk_spec).symm
        rw [hkeq]
        rw [hlast_eq] at hlast_north
        exact (Prod.mk.inj hlast_north).1.symm
      · have hlen := YoungDiagram.rowLens_length_ofRowLens (hw := hw_sorted) hw_pos
        rw [YoungDiagram.length_rowLens, List.length_ofFn] at hlen
        exact hlen⟩
  left_inv μ := by
    obtain ⟨hrow, hcol⟩ := mem_youngDiagramsOfShape.mp μ.2
    apply Subtype.ext
    rw [← YoungDiagram.equivListRowLens.apply_eq_iff_eq]
    apply Subtype.ext
    simp only [YoungDiagram.equivListRowLens_apply_coe]
    let L : Fin n → ℕ := fun r ↦ μ.1.rowLen (n - 1 - r.val)
    have hmono : Monotone L := fun _ _ hr ↦ μ.1.rowLen_anti _ _ (by omega)
    have hpos₀ : 1 ≤ L ⟨0, hn⟩ := by
      have hmem : (n - 1, 0) ∈ μ.1 := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
      have hpos : 0 < μ.1.rowLen (n - 1) := YoungDiagram.mem_iff_lt_rowLen.mp hmem
      dsimp [L]; omega
    have hlast₀ : L ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = m := by
      have hsub : n - 1 - (n - 1) = 0 := by omega
      simpa [L, hsub] using hrow
    set p := latticePathFromLevels hn L hmono hpos₀ hlast₀
    have hn_idx : ∀ r : Fin n, (p.pts (northStepIndex p r).castSucc).1 = L r := by
      intro r
      have hLr_lt : L r + r.val < m + n := by
        have hle : L r ≤ m := hlast₀ ▸ hmono (Fin.le_def.mpr (by dsimp; omega))
        omega
      let k : Fin (m + n) := ⟨L r + r.val, hLr_lt⟩
      have ⟨hy₀, hy₁⟩ := latticePathY_at_level hmono r
      have hk_spec : (p.pts k.castSucc).2 = r.val ∧ (p.pts k.succ).2 = r.val + 1 := by
        simp [p, latticePathFromLevels, k, hy₀, hy₁]
      rw [← northStepIndex_unique p r k hk_spec]
      simp only [p, latticePathFromLevels, k, Fin.val_castSucc, hy₀]
      omega
    have hw_eq := YoungDiagram.rowLens_ofRowLens_eq_self
      (w := List.ofFn (fun i : Fin n ↦
        (p.pts (northStepIndex p ⟨n - 1 - i.val, by omega⟩).castSucc).1))
      (hw := latticePathRowList_sortedGE p) (by
        intro x hx
        rw [List.mem_ofFn] at hx
        rcases hx with ⟨i, rfl⟩
        rw [hn_idx]
        have hm0 : L ⟨0, hn⟩ ≤ L ⟨n - 1 - i.val, by omega⟩ :=
          hmono (Fin.le_def.mpr (Nat.zero_le _))
        omega)
    rw [hw_eq]
    apply List.ext_getElem
    · simp [hcol]
    · intro i hi₁ hi₂
      simp only [List.length_ofFn] at hi₁
      simp only [List.getElem_ofFn, YoungDiagram.get_rowLens, hn_idx]
      have hsub : n - 1 - (n - 1 - i) = i := by omega
      simp [L, hsub]
  right_inv p := by
    let w : List ℕ := List.ofFn (fun i : Fin n ↦
      (p.pts (northStepIndex p ⟨n - 1 - i.val, by omega⟩).castSucc).1)
    have hw_sorted : w.SortedGE := latticePathRowList_sortedGE p
    have hL_eq : ∀ r : Fin n,
        (YoungDiagram.ofRowLens w hw_sorted).rowLen (n - 1 - r.val) + r.val =
          (northStepIndex p r).val := by
      intro r
      have hlen : n - 1 - r.val < w.length := by simp [w]; omega
      have hrl := YoungDiagram.rowLen_ofRowLens (hw := hw_sorted) ⟨n - 1 - r.val, hlen⟩
      dsimp only [w] at hrl
      rw [Fin.getElem_fin, List.getElem_ofFn] at hrl
      have hsub : n - 1 - (n - 1 - r.val) = r.val := by omega
      have hfin : (⟨n - 1 - (n - 1 - r.val), by omega⟩ : Fin n) = r := Fin.ext hsub
      rw [hfin] at hrl
      rw [hrl]
      have hs := (northStepIndex_spec p r).1
      have hcs := eastNorthLatticePath_coord_sum p (northStepIndex p r).castSucc
      simp only [Fin.val_castSucc] at hcs
      omega
    have h_card : ∀ t : Fin (m + n + 1),
        latticePathY n (fun r : Fin n ↦
          (YoungDiagram.ofRowLens w hw_sorted).rowLen (n - 1 - r.val)) t.val = (p.pts t).2 := by
      intro t
      unfold latticePathY
      have hfilt : Finset.univ.filter (fun r : Fin n ↦
          (YoungDiagram.ofRowLens w hw_sorted).rowLen (n - 1 - r.val) + r.val < t.val) =
          Finset.univ.filter (fun r : Fin n ↦ (northStepIndex p r).val < t.val) := by
        ext r
        simp [hL_eq r]
      rw [hfilt]
      exact latticePathY_northStepIndex p t
    ext t
    · have hsum₁ := eastNorthLatticePath_coord_sum p t
      calc
        ((latticePathFromLevels hn _ _ _ _).pts t).1 =
            t.val - latticePathY n (fun r : Fin n ↦
              (YoungDiagram.ofRowLens w hw_sorted).rowLen (n - 1 - r.val)) t.val := rfl
        _ = t.val - (p.pts t).2 := by rw [h_card t]
        _ = (p.pts t).1 := by omega
    · exact h_card t

/-- Area preservation under the bijection $\mathrm{Y}(m, n) \simeq \mathrm{L}(m, n)$: the enclosed
lattice-path area equals the number of boxes of the Young diagram. -/
theorem latticePathArea_youngDiagramLatticePathEquiv {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (μ : {μ // μ ∈ youngDiagramsOfShape m n}) :
    latticePathArea (youngDiagramLatticePathEquiv hm hn μ) = μ.1.card := by
  obtain ⟨hrow, hcol⟩ := mem_youngDiagramsOfShape.mp μ.2
  set p := youngDiagramLatticePathEquiv hm hn μ
  let L : Fin n → ℕ := fun r ↦ μ.1.rowLen (n - 1 - r.val)
  have hmono : Monotone L := fun _ _ hr ↦ μ.1.rowLen_anti _ _ (by omega)
  let emb : Fin n ↪ Fin (m + n) :=
    ⟨fun r ↦ ⟨L r + r.val, by
      have hle : L r ≤ m := by
        have hsub : n - 1 - (n - 1) = 0 := by omega
        have hlast : L ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = m := by simpa [L, hsub] using hrow
        exact hlast ▸ hmono (Fin.le_def.mpr (by dsimp; omega))
      omega⟩,
    fun r₁ r₂ h ↦ by
      have hstrict : StrictMono (fun r : Fin n ↦ L r + r.val) :=
        fun a b hab ↦ Nat.add_lt_add_of_le_of_lt (hmono hab.le) hab
      exact hstrict.injective (congrArg Fin.val h)⟩
  rw [latticePathArea]
  have hsum_eq :
      ∑ k : Fin (m + n), (p.pts k.castSucc).1 * ((p.pts k.succ).2 - (p.pts k.castSucc).2) =
      ∑ k ∈ Finset.univ.map emb,
        (p.pts k.castSucc).1 * ((p.pts k.succ).2 - (p.pts k.castSucc).2) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
    have hne : ∀ r : Fin n, L r + r.val ≠ k.val := by
      intro r hr
      apply hk
      rw [Finset.mem_map]
      exact ⟨r, Finset.mem_univ r, Fin.ext hr⟩
    have hyeq := latticePathY_step_of_forall_ne hne
    have hdiff : (p.pts k.succ).2 - (p.pts k.castSucc).2 = 0 := by
      change latticePathY n L (k.val + 1) - latticePathY n L k.val = 0
      rw [hyeq, Nat.sub_self]
    rw [hdiff, mul_zero]
  rw [hsum_eq, Finset.sum_map]
  have hterm : ∀ r : Fin n,
      (p.pts (emb r).castSucc).1 * ((p.pts (emb r).succ).2 - (p.pts (emb r).castSucc).2) =
        μ.1.rowLen (n - 1 - r.val) := by
    intro r
    have ⟨hy₀, hy₁⟩ := latticePathY_at_level hmono r
    change (L r + r.val - latticePathY n L (L r + r.val)) *
      (latticePathY n L (L r + r.val + 1) - latticePathY n L (L r + r.val)) = L r
    rw [hy₀, hy₁]
    have h1 : L r + r.val - r.val = L r := by omega
    have h2 : r.val + 1 - r.val = 1 := by omega
    rw [h1, h2, mul_one]
  simp_rw [hterm]
  rw [← μ.1.sum_rowLens_eq_card, YoungDiagram.rowLens, hcol]
  have hsum_range : ∀ (k : ℕ) (f : ℕ → ℕ),
      ((List.range k).map f).sum = ∑ i : Fin k, f i.val := by
    intro k f
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, ih, Fin.sum_univ_castSucc]
      rfl
  rw [hsum_range]
  have hrev : ∀ i : Fin n, μ.1.rowLen (n - 1 - i.val) = μ.1.rowLen (Fin.revPerm i).val := by
    intro i
    congr 1
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  simp_rw [hrev]
  exact Equiv.sum_comp Fin.revPerm (fun i : Fin n ↦ μ.1.rowLen i.val)

/-- Bijection between discrete Young diagrams $\mathrm{Y}(m, n, a)$ and fixed-area east-north
unit lattice paths $\mathrm{L}(m, n, a)$ for positive $m$ and $n$. -/
def youngDiagramLatticePathAreaEquiv {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (a : ℕ) :
    {μ // μ ∈ youngDiagramsOfShapeArea m n a} ≃
      {p : EastNorthLatticePath m n // latticePathArea p = a} where
  toFun μ := ⟨youngDiagramLatticePathEquiv hm hn ⟨μ.1, mem_youngDiagramsOfShape.mpr
      ⟨(mem_youngDiagramsOfShapeArea.mp μ.2).1, (mem_youngDiagramsOfShapeArea.mp μ.2).2.1⟩⟩,
    (latticePathArea_youngDiagramLatticePathEquiv hm hn _).trans
      (mem_youngDiagramsOfShapeArea.mp μ.2).2.2⟩
  invFun p :=
    let μ := (youngDiagramLatticePathEquiv hm hn).symm p.1
    ⟨μ.1, mem_youngDiagramsOfShapeArea.mpr
      ⟨(mem_youngDiagramsOfShape.mp μ.2).1, (mem_youngDiagramsOfShape.mp μ.2).2, by
        have harea := latticePathArea_youngDiagramLatticePathEquiv hm hn μ
        have heq : youngDiagramLatticePathEquiv hm hn μ = p.1 :=
          (youngDiagramLatticePathEquiv hm hn).apply_symm_apply p.1
        rw [heq, p.2] at harea
        exact harea.symm⟩⟩
  left_inv μ := by
    apply Subtype.ext
    dsimp only
    exact congrArg Subtype.val ((youngDiagramLatticePathEquiv hm hn).symm_apply_apply _)
  right_inv p := Subtype.ext ((youngDiagramLatticePathEquiv hm hn).apply_symm_apply p.1)

/-! ### Continuous East-North Directed Paths `P_n(x, y)` and Cartesian Coordinates -/

/-- A $2n$-step east-north directed path $p \in \mathrm{P}_n(x, y)$ from $(0, 0)$ to $(x, y)$
given by $2n + 1$ vertices $p_0, \dots, p_{2n} \in \mathbb{R}_{\ge 0}^2$ alternating between
nonnegative east steps ($p_{2i+1} = p_{2i} + (t, 0)$, $t \ge 0$) and nonnegative north steps
($p_{2i+2} = p_{2i+1} + (0, t)$, $t \ge 0$). -/
@[ext]
structure DirectedPath (n : ℕ) (x y : ℝ) where
  /-- The $2n + 1$ vertices along the directed path. -/
  pts : Fin (2 * n + 1) → ℝ × ℝ
  /-- All vertices lie in the nonnegative quadrant $\mathbb{R}_{\ge 0}^2$. -/
  pts_nonneg : ∀ k, 0 ≤ (pts k).1 ∧ 0 ≤ (pts k).2
  /-- The path starts at $(0, 0)$. -/
  pts_zero : pts 0 = (0, 0)
  /-- The path ends at $(x, y)$. -/
  pts_last : pts (Fin.last (2 * n)) = (x, y)
  /-- Odd-indexed steps move east by a nonnegative horizontal increment. -/
  east_step : ∀ i : Fin n,
    (pts ⟨2 * i.val + 1, by omega⟩).2 = (pts ⟨2 * i.val, by omega⟩).2 ∧
      (pts ⟨2 * i.val, by omega⟩).1 ≤ (pts ⟨2 * i.val + 1, by omega⟩).1
  /-- Even-indexed positive steps move north by a nonnegative vertical increment. -/
  north_step : ∀ i : Fin n,
    (pts ⟨2 * i.val + 2, by omega⟩).1 = (pts ⟨2 * i.val + 1, by omega⟩).1 ∧
      (pts ⟨2 * i.val + 1, by omega⟩).2 ≤ (pts ⟨2 * i.val + 2, by omega⟩).2

theorem sortedGE_fig1 : ([6, 5, 3, 3, 1] : List ℕ).SortedGE := by decide

/-- The Young diagram $\lambda = (6, 5, 3, 3, 1)$ of width $6$, height $5$, and area $18$. -/
def ydExampleFig1 : YoungDiagram :=
  YoungDiagram.ofRowLens [6, 5, 3, 3, 1] sortedGE_fig1

theorem ydExampleFig1_mem : ydExampleFig1 ∈ youngDiagramsOfShapeArea 6 5 18 := by
  rw [mem_youngDiagramsOfShapeArea]
  have hrow0 : ydExampleFig1.rowLen 0 = 6 :=
    YoungDiagram.rowLen_ofRowLens (w := [6, 5, 3, 3, 1]) (hw := sortedGE_fig1) ⟨0, by decide⟩
  have hlen : ydExampleFig1.rowLens.length = 5 := by
    rw [ydExampleFig1, YoungDiagram.rowLens_ofRowLens_eq_self (hw := sortedGE_fig1) (by decide)]
    rfl
  have hcol0 : ydExampleFig1.colLen 0 = 5 := by
    simpa [YoungDiagram.length_rowLens] using hlen
  have hcard : ydExampleFig1.card = 18 := by
    rw [← ydExampleFig1.sum_rowLens_eq_card, ydExampleFig1,
      YoungDiagram.rowLens_ofRowLens_eq_self (hw := sortedGE_fig1) (by decide)]
    decide
  exact ⟨hrow0, hcol0, hcard⟩

/-- The conjugate partition of $\lambda = (6, 5, 3, 3, 1)$ is $(5, 4, 4, 2, 2, 1)$. -/
theorem ydExampleFig1_transpose_rowLens :
    ydExampleFig1.transpose.rowLens = [5, 4, 4, 2, 2, 1] := by
  have hlen : ydExampleFig1.transpose.rowLens.length = 6 := by
    rw [YoungDiagram.length_rowLens, YoungDiagram.colLen_transpose]
    exact (mem_youngDiagramsOfShapeArea.mp ydExampleFig1_mem).1
  have hrow_i : ∀ i : Fin 5, ydExampleFig1.rowLen i.val = [6, 5, 3, 3, 1][i.val] := fun i ↦
    YoungDiagram.rowLen_ofRowLens (w := [6, 5, 3, 3, 1]) (hw := sortedGE_fig1) i
  have hcol0 : ydExampleFig1.colLen 0 = 5 := (mem_youngDiagramsOfShapeArea.mp ydExampleFig1_mem).2.1
  have hcol_pos : ∀ (j k : ℕ) (hk : k < 5), j < [6, 5, 3, 3, 1][k] →
      k + 1 ≤ ydExampleFig1.colLen j := by
    intro j k hk hlt
    rw [Nat.succ_le_iff, ← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen,
      hrow_i ⟨k, hk⟩]
    exact hlt
  have hcol_ub : ∀ (j k : ℕ) (hk : k < 5), [6, 5, 3, 3, 1][k] ≤ j →
      ydExampleFig1.colLen j ≤ k := by
    intro j k hk hle
    by_contra hgt
    push Not at hgt
    have hmem : (k, j) ∈ ydExampleFig1 := YoungDiagram.mem_iff_lt_colLen.mpr hgt
    rw [YoungDiagram.mem_iff_lt_rowLen, hrow_i ⟨k, hk⟩] at hmem
    dsimp only at hmem
    omega
  have hrow : ∀ j : Fin 6, ydExampleFig1.transpose.rowLen j.val = [5, 4, 4, 2, 2, 1][j.val] := by
    intro j
    rw [YoungDiagram.rowLen_transpose]
    fin_cases j
    · exact le_antisymm ((ydExampleFig1.colLen_anti 0 0 le_rfl).trans hcol0.le)
        (hcol_pos 0 4 (by decide) (by decide))
    · exact le_antisymm (hcol_ub 1 4 (by decide) (by decide)) (hcol_pos 1 3 (by decide) (by decide))
    · exact le_antisymm (hcol_ub 2 4 (by decide) (by decide)) (hcol_pos 2 3 (by decide) (by decide))
    · exact le_antisymm (hcol_ub 3 2 (by decide) (by decide)) (hcol_pos 3 1 (by decide) (by decide))
    · exact le_antisymm (hcol_ub 4 2 (by decide) (by decide)) (hcol_pos 4 1 (by decide) (by decide))
    · exact le_antisymm (hcol_ub 5 1 (by decide) (by decide)) (hcol_pos 5 0 (by decide) (by decide))
  refine List.ext_getElem (by simp [hlen]) fun i hi _ ↦ ?_
  rw [YoungDiagram.get_rowLens]
  exact hrow ⟨i, by omega⟩

/-- The $11$-step east-north lattice path $p_\lambda \in \mathrm{L}(6, 5)$ bounding $\lambda =
(6, 5, 3, 3, 1)$. -/
def latticePathFig1 : EastNorthLatticePath 6 5 where
  pts := ![ (0, 0), (1, 0), (1, 1), (2, 1), (3, 1), (3, 2),
    (3, 3), (4, 3), (5, 3), (5, 4), (6, 4), (6, 5) ]
  pts_zero := rfl
  pts_last := rfl
  step_unit k := by fin_cases k <;> simp
  first_east _ := rfl
  last_north _ := rfl

theorem latticePathFig1_eq_youngDiagramLatticePathEquiv :
    youngDiagramLatticePathEquiv (by decide : 1 ≤ 6) (by decide : 1 ≤ 5)
      ⟨ydExampleFig1, (mem_youngDiagramsOfShapeArea.mp ydExampleFig1_mem).1 |> fun h ↦
        mem_youngDiagramsOfShape.mpr
          ⟨h, (mem_youngDiagramsOfShapeArea.mp ydExampleFig1_mem).2.1⟩⟩ =
      latticePathFig1 := by
  have hL : ∀ r : Fin 5, ydExampleFig1.rowLen (5 - 1 - r.val) = ![1, 3, 3, 5, 6] r := by
    intro r
    have hrow : ∀ i : Fin 5, ydExampleFig1.rowLen i.val = [6, 5, 3, 3, 1][i.val] := fun i ↦
      YoungDiagram.rowLen_ofRowLens (w := [6, 5, 3, 3, 1]) (hw := sortedGE_fig1) i
    fin_cases r
    · exact (hrow ⟨4, by decide⟩).trans (by decide)
    · exact (hrow ⟨3, by decide⟩).trans (by decide)
    · exact (hrow ⟨2, by decide⟩).trans (by decide)
    · exact (hrow ⟨1, by decide⟩).trans (by decide)
    · exact (hrow ⟨0, by decide⟩).trans (by decide)
  ext t
  · change t.val - (Finset.univ.filter fun r : Fin 5 ↦
        ydExampleFig1.rowLen (5 - 1 - r.val) + r.val < t.val).card =
      (latticePathFig1.pts t).1
    simp_rw [hL]
    fin_cases t <;> decide
  · change (Finset.univ.filter fun r : Fin 5 ↦
        ydExampleFig1.rowLen (5 - 1 - r.val) + r.val < t.val).card =
      (latticePathFig1.pts t).2
    simp_rw [hL]
    fin_cases t <;> decide

/-- The $8$-step east-north directed path $(0,0) \to (1,0) \to (1,1) \to (3,1) \to (3,3) \to
(5,3) \to (5,4) \to (6,4) \to (6,5)$ in $\mathrm{P}_4(6, 5)$ bounding $\lambda = (6, 5, 3, 3, 1)$.
-/
def remark8DirectedPath : DirectedPath 4 6 5 where
  pts := ![ (0, 0), (1, 0), (1, 1), (3, 1), (3, 3), (5, 3), (5, 4), (6, 4), (6, 5) ]
  pts_nonneg k := by fin_cases k <;> norm_num
  pts_zero := rfl
  pts_last := rfl
  east_step i := by fin_cases i <;> norm_num
  north_step i := by fin_cases i <;> norm_num

theorem remark8DirectedPath_pts :
    remark8DirectedPath.pts =
      ![ (0, 0), (1, 0), (1, 1), (3, 1), (3, 3), (5, 3), (5, 4), (6, 4), (6, 5) ] := rfl

/-- The Cartesian coordinate polytope $\Delta^{n-1}_x \times \Delta^{n-1}_y$ of monotone pairs
$0 \le x_1 \le \dots \le x_{n-1} \le x$ and $0 \le y_1 \le \dots \le y_{n-1} \le y$. -/
def diagramCoordPolytope (n : ℕ) (x y : ℝ) :
    Set ((Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ)) :=
  orderedSimplex (n - 1) x ×ˢ orderedSimplex (n - 1) y

theorem diagramCoordPolytope_def (n : ℕ) (x y : ℝ) :
    diagramCoordPolytope n x y = orderedSimplex (n - 1) x ×ˢ orderedSimplex (n - 1) y := rfl

@[simp]
theorem mem_diagramCoordPolytope {n : ℕ} {x y : ℝ}
    {c : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ)} :
    c ∈ diagramCoordPolytope n x y ↔
      c.1 ∈ orderedSimplex (n - 1) x ∧ c.2 ∈ orderedSimplex (n - 1) y := Iff.rfl

/-- Volume formula for the directed-path coordinate polytope: for $n \ge 1$ and $x, y \ge 0$,
$\mathrm{vol}(\mathrm{P}_n(x, y)) = \mathrm{vol}(\Delta^{n-1}_x \times \Delta^{n-1}_y) =
\frac{x^{n-1}}{(n-1)!} \frac{y^{n-1}}{(n-1)!}$. -/
theorem volume_real_diagramCoordPolytope (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    MeasureTheory.volume.real (diagramCoordPolytope n x y) =
      (x ^ (n - 1) / ((n - 1).factorial : ℝ)) * (y ^ (n - 1) / ((n - 1).factorial : ℝ)) := by
  rw [diagramCoordPolytope_def, Measure.volume_eq_prod, MeasureTheory.Measure.real,
    Measure.prod_prod, ENNReal.toReal_mul, ← MeasureTheory.Measure.real,
    ← MeasureTheory.Measure.real, volume_real_orderedSimplex (n - 1) hx,
    volume_real_orderedSimplex (n - 1) hy]

private lemma continuous_fin_snoc (k : ℕ) (r : ℝ) :
    Continuous (fun u : Fin k → ℝ ↦ (Fin.snoc u r : Fin (k + 1) → ℝ)) :=
  continuous_pi fun i ↦ Fin.lastCases
    (by simpa [Fin.snoc_last] using (continuous_const : Continuous fun _ : Fin k → ℝ ↦ r))
    (fun j ↦ by
      simpa [Fin.snoc_castSucc] using (continuous_apply j : Continuous fun u : Fin k → ℝ ↦ u j))
    i

/-- Recursive integration formula on $\mathrm{P}_{k+2}(x, y) \simeq
\Delta^{k+1}_x \times \Delta^{k+1}_y$:
$\int_{\mathrm{P}_{k+2}(x, y)} f(u, v)\, du\, dv =
\int_0^x \int_0^y \left(\int_{\mathrm{P}_{k+1}(s, t)}
f(\mathrm{snoc}\, u'\, s, \mathrm{snoc}\, v'\, t)\, du'\, dv'\right) dt\, ds$. -/
theorem integral_diagramCoordPolytope_succ (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {f : (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) → ℝ} (hf : Continuous f) :
    (∫ uv in diagramCoordPolytope (k + 2) x y, f uv) =
      ∫ s in (0 : ℝ)..x, ∫ t in (0 : ℝ)..y,
        ∫ uv in diagramCoordPolytope (k + 1) s t,
          f (Fin.snoc uv.1 s, Fin.snoc uv.2 t) := by
  have hint_prod : IntegrableOn f (orderedSimplex (k + 1) x ×ˢ orderedSimplex (k + 1) y)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hf.continuousOn.integrableOn_compact
      ((isCompact_orderedSimplex (k + 1) x).prod (isCompact_orderedSimplex (k + 1) y))
  have hvol_prod : (∫ uv in orderedSimplex (k + 1) x ×ˢ orderedSimplex (k + 1) y, f uv) =
      ∫ u in orderedSimplex (k + 1) x, ∫ v in orderedSimplex (k + 1) y, f (u, v) := by
    rw [Measure.volume_eq_prod]
    exact MeasureTheory.setIntegral_prod f hint_prod
  have hcont_u :
      Continuous fun u : Fin (k + 1) → ℝ ↦ ∫ v in orderedSimplex (k + 1) y, f (u, v) := by
    rw [continuous_iff_continuousAt]
    intro u₀
    have hK : IsCompact (Metric.closedBall u₀ 1 ×ˢ orderedSimplex (k + 1) y) :=
      (isCompact_closedBall u₀ 1).prod (isCompact_orderedSimplex (k + 1) y)
    have hne : (Metric.closedBall u₀ 1 ×ˢ orderedSimplex (k + 1) y).Nonempty :=
      ⟨(u₀, fun _ ↦ 0), Metric.mem_closedBall_self zero_le_one,
        ⟨fun _ ↦ le_rfl, fun _ _ _ ↦ le_rfl, fun _ ↦ hy⟩⟩
    obtain ⟨M, _, hM⟩ := hK.exists_isMaxOn hne hf.continuousOn.norm
    have hint_M : Integrable (fun _ : Fin (k + 1) → ℝ ↦ ‖f M‖)
        (volume.restrict (orderedSimplex (k + 1) y)) :=
      integrableOn_const (hs := (isCompact_orderedSimplex (k + 1) y).measure_lt_top.ne)
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ ‖f M‖) ?_ ?_ hint_M ?_
    · exact Filter.Eventually.of_forall fun u ↦
        (hf.comp (Continuous.prodMk_right u)).aestronglyMeasurable
    · refine Filter.Eventually.mono (Metric.closedBall_mem_nhds u₀ zero_lt_one) fun u hu ↦ ?_
      filter_upwards [ae_restrict_mem (measurableSet_orderedSimplex (k + 1) y)] with v hv
      exact hM (Set.mk_mem_prod hu hv)
    · filter_upwards with v
      exact (hf.comp (Continuous.prodMk_left v)).continuousAt
  change (∫ uv in orderedSimplex (k + 1) x ×ˢ orderedSimplex (k + 1) y, f uv) = _
  rw [hvol_prod, integral_orderedSimplex_succ k hx hcont_u]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le hx] at hs
  have hs0 : 0 ≤ s := hs.1
  let g : (Fin k → ℝ) × (Fin (k + 1) → ℝ) → ℝ := fun p ↦ f (Fin.snoc p.1 s, p.2)
  have hg_cont : Continuous g :=
    hf.comp (((continuous_fin_snoc k s).comp continuous_fst).prodMk continuous_snd)
  have hhint_prod : IntegrableOn g (orderedSimplex k s ×ˢ orderedSimplex (k + 1) y)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hg_cont.continuousOn.integrableOn_compact
      ((isCompact_orderedSimplex k s).prod (isCompact_orderedSimplex (k + 1) y))
  have hhint_rest : Integrable g
      ((volume.restrict (orderedSimplex k s)).prod
        (volume.restrict (orderedSimplex (k + 1) y))) := by
    rw [Measure.prod_restrict]; exact hhint_prod
  have hvol_prod2 : (∫ p in orderedSimplex k s ×ˢ orderedSimplex (k + 1) y, g p) =
      ∫ u' in orderedSimplex k s, ∫ v in orderedSimplex (k + 1) y, g (u', v) := by
    rw [Measure.volume_eq_prod]
    exact MeasureTheory.setIntegral_prod g hhint_prod
  have hswap : (∫ u' in orderedSimplex k s, ∫ v in orderedSimplex (k + 1) y, g (u', v)) =
      ∫ v in orderedSimplex (k + 1) y, ∫ u' in orderedSimplex k s, g (u', v) := by
    rw [← hvol_prod2, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact MeasureTheory.integral_prod_symm g hhint_rest
  have hcont_v : Continuous fun v : Fin (k + 1) → ℝ ↦ ∫ u' in orderedSimplex k s, g (u', v) := by
    rw [continuous_iff_continuousAt]
    intro v₀
    have hK : IsCompact (orderedSimplex k s ×ˢ Metric.closedBall v₀ 1) :=
      (isCompact_orderedSimplex k s).prod (isCompact_closedBall v₀ 1)
    have hne : (orderedSimplex k s ×ˢ Metric.closedBall v₀ 1).Nonempty :=
      ⟨(fun _ ↦ 0, v₀), ⟨fun _ ↦ le_rfl, fun _ _ _ ↦ le_rfl, fun _ ↦ hs0⟩,
        Metric.mem_closedBall_self zero_le_one⟩
    obtain ⟨M, _, hM⟩ := hK.exists_isMaxOn hne hg_cont.continuousOn.norm
    have hint_M : Integrable (fun _ : Fin k → ℝ ↦ ‖g M‖) (volume.restrict (orderedSimplex k s)) :=
      integrableOn_const (hs := (isCompact_orderedSimplex k s).measure_lt_top.ne)
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ ‖g M‖) ?_ ?_ hint_M ?_
    · exact Filter.Eventually.of_forall fun v ↦
        (hg_cont.comp (Continuous.prodMk_left v)).aestronglyMeasurable
    · refine Filter.Eventually.mono (Metric.closedBall_mem_nhds v₀ zero_lt_one) fun v hv ↦ ?_
      filter_upwards [ae_restrict_mem (measurableSet_orderedSimplex k s)] with u' hu'
      exact hM (Set.mk_mem_prod hu' hv)
    · filter_upwards with u'
      exact (hg_cont.comp (Continuous.prodMk_right u')).continuousAt
  change (∫ u' in orderedSimplex k s, ∫ v in orderedSimplex (k + 1) y, g (u', v)) = _
  rw [hswap, integral_orderedSimplex_succ k hy hcont_v]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hy] at ht
  have ht0 : 0 ≤ t := ht.1
  let h : (Fin k → ℝ) × (Fin k → ℝ) → ℝ := fun uv ↦ f (Fin.snoc uv.1 s, Fin.snoc uv.2 t)
  have hh_cont : Continuous h :=
    hf.comp (((continuous_fin_snoc k s).comp continuous_fst).prodMk
      ((continuous_fin_snoc k t).comp continuous_snd))
  have hh_int : IntegrableOn h (orderedSimplex k s ×ˢ orderedSimplex k t)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hh_cont.continuousOn.integrableOn_compact
      ((isCompact_orderedSimplex k s).prod (isCompact_orderedSimplex k t))
  have hh_rest : Integrable h
      ((volume.restrict (orderedSimplex k s)).prod (volume.restrict (orderedSimplex k t))) := by
    rw [Measure.prod_restrict]; exact hh_int
  have hprod_eq : (∫ uv in orderedSimplex k s ×ˢ orderedSimplex k t, h uv) =
      ∫ u' in orderedSimplex k s, ∫ v' in orderedSimplex k t, h (u', v') := by
    rw [Measure.volume_eq_prod]
    exact MeasureTheory.setIntegral_prod h hh_int
  have hswap2 : (∫ v' in orderedSimplex k t, ∫ u' in orderedSimplex k s, h (u', v')) =
      ∫ u' in orderedSimplex k s, ∫ v' in orderedSimplex k t, h (u', v') := by
    rw [← MeasureTheory.integral_prod_symm h hh_rest, Measure.prod_restrict,
      ← Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact MeasureTheory.setIntegral_prod h hh_int
  change (∫ v' in orderedSimplex k t, ∫ u' in orderedSimplex k s, h (u', v')) =
    ∫ uv in orderedSimplex k s ×ˢ orderedSimplex k t, h uv
  rw [hswap2, ← hprod_eq]

/-- Extended $x$-coordinate $x_k$ of a directed path $p \in \mathrm{P}_n(x, y)$ with $x_0 = 0$ and
$x_k = x$ for $k \ge n$. -/
def directedPathX {n : ℕ} {x y : ℝ} (p : DirectedPath n x y) (k : ℕ) : ℝ :=
  if hk : k < n then
    if k = 0 then 0 else (p.pts ⟨2 * k - 1, by omega⟩).1
  else x

/-- Extended $y$-coordinate $y_k$ of a directed path $p \in \mathrm{P}_n(x, y)$ with $y_0 = 0$ and
$y_k = y$ for $k \ge n$. -/
def directedPathY {n : ℕ} {x y : ℝ} (p : DirectedPath n x y) (k : ℕ) : ℝ :=
  if hk : k < n then
    if k = 0 then 0 else (p.pts ⟨2 * k, by omega⟩).2
  else y

private lemma directedPath_even_pt {n : ℕ} {x y : ℝ} (p : DirectedPath n x y) (k : ℕ)
    (hk : k ≤ n) :
    p.pts ⟨2 * k, by omega⟩ = (directedPathX p k, directedPathY p k) := by
  induction k with
  | zero =>
    have h0 : (⟨0, by omega⟩ : Fin (2 * n + 1)) = 0 := rfl
    by_cases hn : 0 < n
    · simp [directedPathX, directedPathY, h0, p.pts_zero, hn]
    · have hlast0 : (0 : Fin (2 * n + 1)) = Fin.last (2 * n) := Fin.ext (by dsimp; omega)
      have hxy : (0, 0) = (x, y) := p.pts_zero.symm.trans (hlast0 ▸ p.pts_last)
      simp [directedPathX, directedPathY, h0, p.pts_zero, hn, hxy]
  | succ j ih =>
    have hj : j < n := Nat.lt_of_succ_le hk
    have hprev := ih hj.le
    have he := (p.east_step ⟨j, hj⟩).1
    have hn := (p.north_step ⟨j, hj⟩).1
    have h1 : (⟨2 * j + 1, by omega⟩ : Fin (2 * n + 1)).1 =
        (⟨2 * (j + 1) - 1, by omega⟩ : Fin (2 * n + 1)).1 := by dsimp; omega
    have h2 : (⟨2 * j + 2, by omega⟩ : Fin (2 * n + 1)).1 =
        (⟨2 * (j + 1), by omega⟩ : Fin (2 * n + 1)).1 := by dsimp; omega
    ext
    · rw [show (⟨2 * (j + 1), by omega⟩ : Fin (2 * n + 1)) = ⟨2 * j + 2, by omega⟩ from
        Fin.ext h2, hn, show (⟨2 * j + 1, by omega⟩ : Fin (2 * n + 1)) =
        ⟨2 * (j + 1) - 1, by omega⟩ from Fin.ext h1]
      by_cases hjn : j + 1 < n
      · simp [directedPathX, hjn]
      · have hlast : (⟨2 * (j + 1) - 1, by omega⟩ : Fin (2 * n + 1)) =
            ⟨2 * j + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hlast2 : (⟨2 * j + 2, by omega⟩ : Fin (2 * n + 1)) = Fin.last (2 * n) :=
          Fin.ext (by dsimp; omega)
        have hlast_x : (p.pts ⟨2 * j + 1, by omega⟩).1 = x := by
          rw [← hn, hlast2, p.pts_last]
        simp [directedPathX, hjn, hlast, hlast_x]
    · by_cases hjn : j + 1 < n
      · have hidx : (⟨2 * (j + 1), by omega⟩ : Fin (2 * n + 1)) = ⟨2 * j + 2, by omega⟩ :=
          Fin.ext h2
        simp [directedPathY, hjn, hidx]
      · have hlast2 : (⟨2 * (j + 1), by omega⟩ : Fin (2 * n + 1)) = Fin.last (2 * n) :=
          Fin.ext (by dsimp; omega)
        simp [directedPathY, hjn, hlast2, p.pts_last]

private lemma directedPath_odd_pt {n : ℕ} {x y : ℝ} (p : DirectedPath n x y) (i : Fin n) :
    p.pts ⟨2 * i.val + 1, by omega⟩ =
      (directedPathX p (i.val + 1), directedPathY p i.val) := by
  have he := (p.east_step i).1
  have heven := directedPath_even_pt p i.val i.isLt.le
  ext
  · by_cases hin : i.val + 1 < n
    · have hidx : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n + 1)) =
          ⟨2 * (i.val + 1) - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      simp [directedPathX, hin, hidx]
    · have hn := (p.north_step i).1
      have hlast2 : (⟨2 * i.val + 2, by omega⟩ : Fin (2 * n + 1)) = Fin.last (2 * n) :=
        Fin.ext (by dsimp; omega)
      have hlast_x : (p.pts ⟨2 * i.val + 1, by omega⟩).1 = x := by
        rw [← hn, hlast2, p.pts_last]
      simp [directedPathX, hin, hlast_x]
  · rw [he, heven]

private lemma directedPathX_mono {n : ℕ} {x y : ℝ} (p : DirectedPath n x y) :
    ∀ a b, a ≤ b → b ≤ n → directedPathX p a ≤ directedPathX p b := by
  suffices hstep : ∀ k < n, directedPathX p k ≤ directedPathX p (k + 1) by
    intro a b hab hb
    induction hab with
    | refl => exact le_rfl
    | @step m hm ih => exact (ih (Nat.le_of_succ_le hb)).trans (hstep m (Nat.lt_of_succ_le hb))
  intro k hk
  have he := (p.east_step ⟨k, hk⟩).2
  have heven := directedPath_even_pt p k hk.le
  have hodd := directedPath_odd_pt p ⟨k, hk⟩
  dsimp only at heven hodd
  rw [heven, hodd] at he
  exact he

private lemma directedPathY_mono {n : ℕ} {x y : ℝ} (p : DirectedPath n x y) :
    ∀ a b, a ≤ b → b ≤ n → directedPathY p a ≤ directedPathY p b := by
  suffices hstep : ∀ k < n, directedPathY p k ≤ directedPathY p (k + 1) by
    intro a b hab hb
    induction hab with
    | refl => exact le_rfl
    | @step m hm ih => exact (ih (Nat.le_of_succ_le hb)).trans (hstep m (Nat.lt_of_succ_le hb))
  intro k hk
  have hn := (p.north_step ⟨k, hk⟩).2
  have hodd := directedPath_odd_pt p ⟨k, hk⟩
  have heven : p.pts ⟨2 * k + 2, by omega⟩ = (directedPathX p (k + 1), directedPathY p (k + 1)) :=
    directedPath_even_pt p (k + 1) hk
  dsimp only at hodd
  rw [hodd, heven] at hn
  exact hn

/-- Extend a tuple `xs : Fin (n - 1) → ℝ` by `0` at index `0` and `x` at index `n`. -/
def coordExtX {n : ℕ} (x : ℝ) (xs : Fin (n - 1) → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else if hk : k - 1 < n - 1 then xs ⟨k - 1, hk⟩ else x

/-- Extend a tuple `ys : Fin (n - 1) → ℝ` by `0` at index `0` and `y` at index `n`. -/
def coordExtY {n : ℕ} (y : ℝ) (ys : Fin (n - 1) → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else if hk : k - 1 < n - 1 then ys ⟨k - 1, hk⟩ else y

private lemma coordExtX_mono {n : ℕ} {x : ℝ} (hx0_nonneg : 0 ≤ x) {xs : Fin (n - 1) → ℝ}
    (h0 : ∀ i, 0 ≤ xs i) (hm : Monotone xs) (hx : ∀ i, xs i ≤ x) :
    ∀ a b, a ≤ b → b ≤ n → coordExtX x xs a ≤ coordExtX x xs b := by
  intro a b hab _
  dsimp only [coordExtX]
  split_ifs with ha0 ha1 hb0 hb1 hb0' hb1'
  · exact le_rfl
  · exact h0 _
  · exact hx0_nonneg
  · omega
  · exact hm (Fin.le_def.mpr (by dsimp; omega))
  · exact hx _
  · omega
  · omega
  · exact le_rfl

private lemma coordExtY_mono {n : ℕ} {y : ℝ} (hy0_nonneg : 0 ≤ y) {ys : Fin (n - 1) → ℝ}
    (h0 : ∀ i, 0 ≤ ys i) (hm : Monotone ys) (hy : ∀ i, ys i ≤ y) :
    ∀ a b, a ≤ b → b ≤ n → coordExtY y ys a ≤ coordExtY y ys b := by
  intro a b hab _
  dsimp only [coordExtY]
  split_ifs with ha0 ha1 hb0 hb1 hb0' hb1'
  · exact le_rfl
  · exact h0 _
  · exact hy0_nonneg
  · omega
  · exact hm (Fin.le_def.mpr (by dsimp; omega))
  · exact hy _
  · omega
  · omega
  · exact le_rfl

/-- Explicit Cartesian coordinate bijection $\mathrm{P}_n(x, y) \simeq \Delta^{n-1}_x \times
\Delta^{n-1}_y$ for $n \ge 1$ and $x, y \ge 0$. -/
def directedPathCoordEquiv {n : ℕ} (hn : 1 ≤ n) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    DirectedPath n x y ≃ diagramCoordPolytope n x y where
  toFun p :=
    ⟨(fun i : Fin (n - 1) ↦ (p.pts ⟨2 * (i.val + 1) - 1, by omega⟩).1,
      fun i : Fin (n - 1) ↦ (p.pts ⟨2 * (i.val + 1), by omega⟩).2),
    by
      have hx_eq : ∀ i : Fin (n - 1),
          (p.pts ⟨2 * (i.val + 1) - 1, by omega⟩).1 = directedPathX p (i.val + 1) := by
        intro i; simp [directedPathX, show i.val + 1 < n by omega]
      have hy_eq : ∀ i : Fin (n - 1),
          (p.pts ⟨2 * (i.val + 1), by omega⟩).2 = directedPathY p (i.val + 1) := by
        intro i; simp [directedPathY, show i.val + 1 < n by omega]
      refine ⟨⟨fun i ↦ (p.pts_nonneg _).1, fun i j hij ↦ ?_, fun i ↦ ?_⟩,
        ⟨fun i ↦ (p.pts_nonneg _).2, fun i j hij ↦ ?_, fun i ↦ ?_⟩⟩
      · dsimp only
        rw [hx_eq i, hx_eq j]
        exact directedPathX_mono p (i.val + 1) (j.val + 1) (Nat.succ_le_succ hij) (by omega)
      · dsimp only
        rw [hx_eq i]
        simpa [directedPathX] using
          directedPathX_mono p (i.val + 1) n (by omega) le_rfl
      · dsimp only
        rw [hy_eq i, hy_eq j]
        exact directedPathY_mono p (i.val + 1) (j.val + 1) (Nat.succ_le_succ hij) (by omega)
      · dsimp only
        rw [hy_eq i]
        simpa [directedPathY] using
          directedPathY_mono p (i.val + 1) n (by omega) le_rfl⟩
  invFun c :=
    let xs := c.1.1
    let ys := c.1.2
    let ⟨⟨hx0, hxm, hxx⟩, ⟨hy0, hym, hyy⟩⟩ := c.2
    have hcx0 : coordExtX x xs 0 = 0 := rfl
    have hcy0 : coordExtY y ys 0 = 0 := rfl
    { pts := fun t ↦ if Even t.val then
        (coordExtX x xs (t.val / 2), coordExtY y ys (t.val / 2))
      else
        (coordExtX x xs (t.val / 2 + 1), coordExtY y ys (t.val / 2))
      pts_nonneg := fun t ↦ by
        have ht_lt : t.val < 2 * n + 1 := t.isLt
        have ht : t.val / 2 ≤ n := by omega
        split_ifs with hev
        · exact ⟨hcx0 ▸ coordExtX_mono hx hx0 hxm hxx 0 (t.val / 2) (Nat.zero_le _) ht,
            hcy0 ▸ coordExtY_mono hy hy0 hym hyy 0 (t.val / 2) (Nat.zero_le _) ht⟩
        · have hne2n : t.val ≠ 2 * n := fun h ↦ by rw [h] at hev; exact hev (even_two_mul n)
          have ht1 : t.val / 2 + 1 ≤ n := by omega
          exact ⟨hcx0 ▸ coordExtX_mono hx hx0 hxm hxx 0 (t.val / 2 + 1) (Nat.zero_le _) ht1,
            hcy0 ▸ coordExtY_mono hy hy0 hym hyy 0 (t.val / 2) (Nat.zero_le _) ht⟩
      pts_zero := by simp [coordExtX, coordExtY]
      pts_last := by
        have hev : Even (2 * n) := even_two_mul n
        have hdiv : (2 * n) / 2 = n := Nat.mul_div_right n two_pos
        simp [Fin.val_last, hev, hdiv, coordExtX, coordExtY, show n ≠ 0 by omega]
      east_step := fun i ↦ by
        have hev : Even (2 * i.val) := even_two_mul i.val
        have hodd : ¬ Even (2 * i.val + 1) := by simp
        have hd1 : (2 * i.val) / 2 = i.val := Nat.mul_div_right i.val two_pos
        have hd2 : (2 * i.val + 1) / 2 = i.val := by omega
        simp only [hev, hodd, hd1, hd2, ↓reduceIte]
        exact ⟨trivial, coordExtX_mono hx hx0 hxm hxx i.val (i.val + 1) (Nat.le_succ _) i.isLt⟩
      north_step := fun i ↦ by
        have hodd : ¬ Even (2 * i.val + 1) := by simp
        have hev : Even (2 * i.val + 2) := ⟨i.val + 1, by omega⟩
        have hd1 : (2 * i.val + 1) / 2 = i.val := by omega
        have hd2 : (2 * i.val + 2) / 2 = i.val + 1 := by omega
        simp only [hodd, hev, hd1, hd2, ↓reduceIte]
        exact ⟨trivial, coordExtY_mono hy hy0 hym hyy i.val (i.val + 1) (Nat.le_succ _) i.isLt⟩ }
  left_inv p := by
    have hcx : ∀ k ≤ n,
        coordExtX x (fun i : Fin (n - 1) ↦ (p.pts ⟨2 * (i.val + 1) - 1, by omega⟩).1) k =
          directedPathX p k := by
      intro k hk
      dsimp only [coordExtX, directedPathX]
      split_ifs <;> first | rfl | omega | (congr 2; ext; dsimp; omega)
    have hcy : ∀ k ≤ n,
        coordExtY y (fun i : Fin (n - 1) ↦ (p.pts ⟨2 * (i.val + 1), by omega⟩).2) k =
          directedPathY p k := by
      intro k hk
      dsimp only [coordExtY, directedPathY]
      split_ifs <;> first | rfl | omega | (congr 2; ext; dsimp; omega)
    ext t
    · by_cases hev : Even t.val
      · obtain ⟨k, hk⟩ := hev
        have hk_le : k ≤ n := by omega
        have ht_eq : t = ⟨2 * k, by omega⟩ := Fin.ext (by dsimp; omega)
        have hev2 : Even (2 * k) := even_two_mul k
        have hd2 : (2 * k) / 2 = k := Nat.mul_div_right k two_pos
        rw [ht_eq, directedPath_even_pt p k hk_le]
        simp only [hev2, hd2, ↓reduceIte, hcx k hk_le]
      · have hodd : t.val % 2 = 1 := Nat.not_even_iff.mp hev
        set k := t.val / 2
        have hk_lt : k < n := by omega
        have ht_eq : t = ⟨2 * k + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hodd2 : ¬ Even (2 * k + 1) := by simp
        have hd2 : (2 * k + 1) / 2 = k := by omega
        rw [ht_eq, directedPath_odd_pt p ⟨k, hk_lt⟩]
        simp only [hodd2, hd2, ↓reduceIte, hcx (k + 1) (by omega)]
    · by_cases hev : Even t.val
      · obtain ⟨k, hk⟩ := hev
        have hk_le : k ≤ n := by omega
        have ht_eq : t = ⟨2 * k, by omega⟩ := Fin.ext (by dsimp; omega)
        have hev2 : Even (2 * k) := even_two_mul k
        have hd2 : (2 * k) / 2 = k := Nat.mul_div_right k two_pos
        rw [ht_eq, directedPath_even_pt p k hk_le]
        simp only [hev2, hd2, ↓reduceIte, hcy k hk_le]
      · have hodd : t.val % 2 = 1 := Nat.not_even_iff.mp hev
        set k := t.val / 2
        have hk_lt : k < n := by omega
        have ht_eq : t = ⟨2 * k + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hodd2 : ¬ Even (2 * k + 1) := by simp
        have hd2 : (2 * k + 1) / 2 = k := by omega
        rw [ht_eq, directedPath_odd_pt p ⟨k, hk_lt⟩]
        simp only [hodd2, hd2, ↓reduceIte, hcy k hk_lt.le]
  right_inv c := by
    apply Subtype.ext
    ext i
    · have hodd : ¬ Even (2 * (i.val + 1) - 1) := by
        rw [Nat.not_even_iff]; omega
      have hd : (2 * (i.val + 1) - 1) / 2 + 1 = i.val + 1 := by omega
      simp [hodd, hd, coordExtX, i.isLt]
    · have hev : Even (2 * (i.val + 1)) := even_two_mul (i.val + 1)
      have hd : (2 * (i.val + 1)) / 2 = i.val + 1 := Nat.mul_div_right (i.val + 1) two_pos
      simp [hev, hd, coordExtY, i.isLt]

end Papers.arxiv_2507_14460
