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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2507_14460.LatticeAndDirectedPaths

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Prod
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Continuous Young Diagrams, Tessellations, Stair Diagrams, and Duality

This module formalizes Section 5 (tessellations, stair diagrams, Theorem 9, and Example 10) and
computes the area of Remark 8's directed path from Rafael Díaz, *A Continuous Analogue for Young
Diagrams* (`arXiv:2507.14460v1`, `cafd.tex`, lines 280–285 and 314–455) in Lean 4 with standard
Lean axioms:

- **Remark 8 & Continuous diagrams / tessellations (§5)**: `diagramArea_remark8DirectedPath`,
  `diagramHorizRect`, `diagramRegion`, `diagramArea`, `coordDiagramArea`, `diagramVertRect`,
  `diagramRegion_eq_iUnion_vert`, `diagramArea_eq_sum_vert`, `stairPathPts`, `stairHorizRect`,
  `stairDiagramRegion`, `stairDiagramArea`, and `stairDiagramArea_eq`.
- **Dual diagram & Theorem 9 (§5)**: `dualCoord`, `dualDirectedPath`,
  `directedPathCoordEquiv_dualDirectedPath`, `diagramArea_dualDirectedPath`, smoothness
  (`contDiff_dualCoordMap`), volume preservation (`measurePreserving_dualCoordMap_polytope`), and
  Jacobian determinant `(-1 : ℝ) ^ ((n - 1) ^ 2)` (`det_fderiv_dualCoordMap`,
  orientation-preserving iff `Odd n`).
- **Example 10 (§5)**: `example10Path` of area `461 / 100` and dual coordinates
  `(0.2, 1.8, 2 ; 1.2, 1.6, 1.8)`.
-/

@[expose] public section

namespace Papers.arxiv_2507_14460

open MeasureTheory Set
open scoped Topology Interval Pointwise

/-! ### Path Coordinate Accessors and Monotonicity -/

lemma directedPathX_apply {n : ℕ} {x y : ℝ} (p : DirectedPath n x y) (k : ℕ) :
    directedPathX p k =
      if hk : k < n then if k = 0 then 0 else (p.pts ⟨2 * k - 1, by omega⟩).1 else x := rfl

lemma directedPathY_apply {n : ℕ} {x y : ℝ} (p : DirectedPath n x y) (k : ℕ) :
    directedPathY p k =
      if hk : k < n then if k = 0 then 0 else (p.pts ⟨2 * k, by omega⟩).2 else y := rfl

lemma coordExtX_apply {n : ℕ} (x : ℝ) (u : Fin (n - 1) → ℝ) (k : ℕ) :
    coordExtX x u k =
      if k = 0 then 0 else if hk : k - 1 < n - 1 then u ⟨k - 1, hk⟩ else x := rfl

lemma coordExtY_apply {n : ℕ} (y : ℝ) (v : Fin (n - 1) → ℝ) (k : ℕ) :
    coordExtY y v k =
      if k = 0 then 0 else if hk : k - 1 < n - 1 then v ⟨k - 1, hk⟩ else y := rfl

lemma mem_diagramCoordPolytope_iff {n : ℕ} {x y : ℝ}
    {uv : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ)} :
    uv ∈ diagramCoordPolytope n x y ↔
      ((∀ i, 0 ≤ uv.1 i) ∧ Monotone uv.1 ∧ ∀ i, uv.1 i ≤ x) ∧
        ((∀ i, 0 ≤ uv.2 i) ∧ Monotone uv.2 ∧ ∀ i, uv.2 i ≤ y) := Iff.rfl

lemma directedPathCoordEquiv_apply {n : ℕ} (hn : 1 ≤ n) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (p : DirectedPath n x y) :
    (directedPathCoordEquiv hn hx hy p).1 =
      (fun i : Fin (n - 1) ↦ (p.pts ⟨2 * (i.val + 1) - 1, by omega⟩).1,
       fun i : Fin (n - 1) ↦ (p.pts ⟨2 * (i.val + 1), by omega⟩).2) := rfl

lemma directedPath_even_eq {n : ℕ} {x y : ℝ} (p : DirectedPath n x y) (k : ℕ)
    (hk : k ≤ n) : p.pts ⟨2 * k, by omega⟩ = (directedPathX p k, directedPathY p k) := by
  induction k with
  | zero =>
    by_cases hn : 0 < n
    · simp [directedPathX_apply, directedPathY_apply,
        (show (⟨0, by omega⟩ : Fin (2 * n + 1)) = 0 from rfl), p.pts_zero, hn]
    · have h0 : (0 : Fin (2 * n + 1)) = Fin.last (2 * n) := Fin.ext (by dsimp; omega)
      simp [directedPathX_apply, directedPathY_apply,
        (show (⟨0, by omega⟩ : Fin (2 * n + 1)) = 0 from rfl),
        p.pts_zero, hn, p.pts_zero.symm.trans (h0 ▸ p.pts_last)]
  | succ j ih =>
    have hn := (p.north_step ⟨j, Nat.lt_of_succ_le hk⟩).1
    have h2 : (⟨2 * j + 2, by omega⟩ : Fin (2 * n + 1)) = ⟨2 * (j + 1), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    ext
    · rw [← h2, hn, show (⟨2 * j + 1, by omega⟩ : Fin (2 * n + 1)) =
        ⟨2 * (j + 1) - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
      by_cases hjn : j + 1 < n
      · simp [directedPathX_apply, hjn]
      · have hlast2 : (⟨2 * j + 2, by omega⟩ : Fin (2 * n + 1)) = Fin.last (2 * n) :=
          Fin.ext (by dsimp; omega)
        have hlast_x : (p.pts ⟨2 * j + 1, by omega⟩).1 = x := by rw [← hn, hlast2, p.pts_last]
        simp [directedPathX_apply, hjn, hlast_x,
          (show (⟨2 * (j + 1) - 1, by omega⟩ : Fin (2 * n + 1)) = ⟨2 * j + 1, by omega⟩ from
            Fin.ext (by dsimp; omega))]
    · by_cases hjn : j + 1 < n
      · simp [directedPathY_apply, hjn, ← h2]
      · simp [directedPathY_apply, hjn, ← h2,
          (show (⟨2 * j + 2, by omega⟩ : Fin (2 * n + 1)) = Fin.last (2 * n) from
            Fin.ext (by dsimp; omega)), p.pts_last]

lemma directedPath_odd_eq {n : ℕ} {x y : ℝ} (p : DirectedPath n x y) (i : Fin n) :
    p.pts ⟨2 * i.val + 1, by omega⟩ = (directedPathX p (i.val + 1), directedPathY p i.val) := by
  have he := (p.east_step i).1
  have heven := directedPath_even_eq p i.val i.isLt.le
  ext
  · by_cases hin : i.val + 1 < n
    · simp [directedPathX_apply, hin,
        (show (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n + 1)) = ⟨2 * (i.val + 1) - 1, by omega⟩ from
          Fin.ext (by dsimp; omega))]
    · have hn := (p.north_step i).1
      have hlast2 : (⟨2 * i.val + 2, by omega⟩ : Fin (2 * n + 1)) = Fin.last (2 * n) :=
        Fin.ext (by dsimp; omega)
      have hlast_x : (p.pts ⟨2 * i.val + 1, by omega⟩).1 = x := by rw [← hn, hlast2, p.pts_last]
      simp [directedPathX_apply, hin, hlast_x]
  · rw [he, heven]

lemma directedPathX_zero {n : ℕ} {x y : ℝ} (p : DirectedPath n x y) :
    directedPathX p 0 = 0 := by
  by_cases hn : 0 < n
  · simp [directedPathX_apply, hn]
  · have h0 : (0 : Fin (2 * n + 1)) = Fin.last (2 * n) := Fin.ext (by dsimp; omega)
    simp [directedPathX_apply, hn, (Prod.mk.inj (p.pts_zero.symm.trans (h0 ▸ p.pts_last))).1]

lemma directedPathY_zero {n : ℕ} {x y : ℝ} (p : DirectedPath n x y) :
    directedPathY p 0 = 0 := by
  by_cases hn : 0 < n
  · simp [directedPathY_apply, hn]
  · have h0 : (0 : Fin (2 * n + 1)) = Fin.last (2 * n) := Fin.ext (by dsimp; omega)
    simp [directedPathY_apply, hn, (Prod.mk.inj (p.pts_zero.symm.trans (h0 ▸ p.pts_last))).2]

lemma directedPathX_ge {n : ℕ} {x y : ℝ} (p : DirectedPath n x y) {k : ℕ} (hk : n ≤ k) :
    directedPathX p k = x := by simp [directedPathX_apply, Nat.not_lt.mpr hk]

lemma directedPathY_ge {n : ℕ} {x y : ℝ} (p : DirectedPath n x y) {k : ℕ} (hk : n ≤ k) :
    directedPathY p k = y := by simp [directedPathY_apply, Nat.not_lt.mpr hk]

lemma directedPathX_mono_le {n : ℕ} {x y : ℝ} (p : DirectedPath n x y) :
    Monotone (directedPathX p) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  by_cases hk : k < n
  · have he := (p.east_step ⟨k, hk⟩).2
    have h0 := directedPath_even_eq p k hk.le; have h1 := directedPath_odd_eq p ⟨k, hk⟩
    dsimp only at h0 h1; rw [h0, h1] at he; exact he
  · simp [directedPathX_ge p (by omega : n ≤ k), directedPathX_ge p (by omega : n ≤ k + 1)]

lemma directedPathY_mono_le {n : ℕ} {x y : ℝ} (p : DirectedPath n x y) :
    Monotone (directedPathY p) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  by_cases hk : k < n
  · have hn := (p.north_step ⟨k, hk⟩).2
    have h1 := directedPath_odd_eq p ⟨k, hk⟩
    have h2 : p.pts ⟨2 * k + 2, by omega⟩ = (directedPathX p (k + 1), directedPathY p (k + 1)) := by
      have h2' := directedPath_even_eq p (k + 1) hk
      rwa [show (⟨2 * (k + 1), by omega⟩ : Fin (2 * n + 1)) = ⟨2 * k + 2, by omega⟩ from
        Fin.ext (by dsimp; omega)] at h2'
    dsimp only at h1; rw [h1, h2] at hn; exact hn
  · simp [directedPathY_ge p (by omega : n ≤ k), directedPathY_ge p (by omega : n ≤ k + 1)]

lemma exists_interval_of_monotone {f : ℕ → ℝ} (_hf : Monotone f) {m : ℕ} (hm0 : 0 < m) {t : ℝ}
    (h0 : f 0 ≤ t) (hm : t ≤ f m) : ∃ j : Fin m, f j.val ≤ t ∧ t ≤ f (j.val + 1) := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; exact ⟨⟨0, hm0⟩, h0, hm⟩
    · by_cases htk : t ≤ f k
      · obtain ⟨j, hj1, hj2⟩ := ih (by omega) htk; exact ⟨j.castSucc, hj1, hj2⟩
      · push Not at htk; exact ⟨Fin.last k, htk.le, hm⟩

lemma exists_interval_ge_of_monotone {f : ℕ → ℝ} (hf : Monotone f) {i m : ℕ}
    (him : i < m) {t : ℝ} (hi : f i ≤ t) (hm : t ≤ f m) :
    ∃ j : Fin m, i ≤ j.val ∧ f j.val ≤ t ∧ t ≤ f (j.val + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le him.le
  obtain ⟨r, hr1, hr2⟩ :=
    exists_interval_of_monotone (fun _ _ hab ↦ hf (Nat.add_le_add_left hab i)) (by omega) hi hm
  exact ⟨⟨i + r.val, by omega⟩, Nat.le_add_right i r.val, hr1, hr2⟩

lemma coordExtX_zero {n : ℕ} (x : ℝ) (u : Fin (n - 1) → ℝ) : coordExtX x u 0 = 0 := rfl
lemma coordExtY_zero {n : ℕ} (y : ℝ) (v : Fin (n - 1) → ℝ) : coordExtY y v 0 = 0 := rfl
lemma coordExtX_ge {n : ℕ} (hn : 1 ≤ n) (x : ℝ) (u : Fin (n - 1) → ℝ) {k : ℕ} (hk : n ≤ k) :
    coordExtX x u k = x := by
  rw [coordExtX_apply]; split_ifs with h1 h2 <;> first | rfl | omega
lemma coordExtY_ge {n : ℕ} (hn : 1 ≤ n) (y : ℝ) (v : Fin (n - 1) → ℝ) {k : ℕ} (hk : n ≤ k) :
    coordExtY y v k = y := by
  rw [coordExtY_apply]; split_ifs with h1 h2 <;> first | rfl | omega

lemma coordExtX_mono_of_mem {n : ℕ} {x y : ℝ} (hx : 0 ≤ x)
    {uv : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ)}
    (h : uv ∈ diagramCoordPolytope n x y) : Monotone (coordExtX x uv.1) := by
  obtain ⟨⟨hu0, hum, hux⟩, _⟩ := h
  intro a b hab; rw [coordExtX_apply, coordExtX_apply]
  split_ifs with ha0 ha1 hb0 hb1 hb0' hb1'
  · exact le_rfl
  · exact hu0 _
  · exact hx
  · omega
  · exact hum (Fin.le_def.mpr (by dsimp; omega))
  · exact hux _
  · omega
  · omega
  · exact le_rfl

lemma coordExtY_mono_of_mem {n : ℕ} {x y : ℝ} (hy : 0 ≤ y)
    {uv : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ)}
    (h : uv ∈ diagramCoordPolytope n x y) : Monotone (coordExtY y uv.2) := by
  obtain ⟨_, ⟨hv0, hvm, hvy⟩⟩ := h
  intro a b hab; rw [coordExtY_apply, coordExtY_apply]
  split_ifs with ha0 ha1 hb0 hb1 hb0' hb1'
  · exact le_rfl
  · exact hv0 _
  · exact hy
  · omega
  · exact hvm (Fin.le_def.mpr (by dsimp; omega))
  · exact hvy _
  · omega
  · omega
  · exact le_rfl

/-! ### Section 5: Continuous Diagrams, Tessellations, and Stair Diagrams -/

/-- Horizontal rectangle $D_{p,i} = [0, x_i] \times [y_{i-1}, y_i]$ ($0$-indexed by `i : Fin n`). -/
def diagramHorizRect {n : ℕ} (x y : ℝ) (p : DirectedPath n x y) (i : Fin n) : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.1 ∧ q.1 ≤ directedPathX p (i.val + 1) ∧
    directedPathY p i.val ≤ q.2 ∧ q.2 ≤ directedPathY p (i.val + 1)}

theorem mem_diagramHorizRect_iff {n : ℕ} (x y : ℝ) (p : DirectedPath n x y) (i : Fin n)
    (q : ℝ × ℝ) :
    q ∈ diagramHorizRect x y p i ↔
      0 ≤ q.1 ∧ q.1 ≤ directedPathX p (i.val + 1) ∧
        directedPathY p i.val ≤ q.2 ∧ q.2 ≤ directedPathY p (i.val + 1) := Iff.rfl

/-- Underlying planar region $D_p = \bigcup_{i=1}^n D_{p,i}$ of a directed path
$p \in \mathrm{P}_n(x, y)$. -/
def diagramRegion {n : ℕ} {x y : ℝ} (p : DirectedPath n x y) : Set (ℝ × ℝ) :=
  ⋃ i : Fin n, diagramHorizRect x y p i

theorem mem_diagramRegion_iff {n : ℕ} {x y : ℝ} (p : DirectedPath n x y) (q : ℝ × ℝ) :
    q ∈ diagramRegion p ↔ ∃ i : Fin n, q ∈ diagramHorizRect x y p i := Set.mem_iUnion

/-- Area $\mathrm{area}(D_p) = \sum_{i=1}^n x_i (y_i - y_{i-1})$ of a continuous diagram. -/
def diagramArea {n : ℕ} {x y : ℝ} (p : DirectedPath n x y) : ℝ :=
  ∑ i : Fin n, directedPathX p (i.val + 1) * (directedPathY p (i.val + 1) - directedPathY p i.val)

theorem diagramArea_def {n : ℕ} {x y : ℝ} (p : DirectedPath n x y) :
    diagramArea p =
      ∑ i : Fin n,
        directedPathX p (i.val + 1) * (directedPathY p (i.val + 1) - directedPathY p i.val) :=
  rfl

/-- Area function on Cartesian coordinates $(u, v) \in \mathbb{R}^{n-1} \times \mathbb{R}^{n-1}$. -/
def coordDiagramArea {n : ℕ} (x y : ℝ) (u : Fin (n - 1) → ℝ) (v : Fin (n - 1) → ℝ) : ℝ :=
  ∑ i : Fin n, coordExtX x u (i.val + 1) * (coordExtY y v (i.val + 1) - coordExtY y v i.val)

theorem coordDiagramArea_def {n : ℕ} (x y : ℝ) (u : Fin (n - 1) → ℝ) (v : Fin (n - 1) → ℝ) :
    coordDiagramArea x y u v =
      ∑ i : Fin n, coordExtX x u (i.val + 1) * (coordExtY y v (i.val + 1) - coordExtY y v i.val) :=
  rfl

/-- `diagramArea p` agrees with `coordDiagramArea` evaluated on the Cartesian coordinates of `p`. -/
theorem diagramArea_eq_coordDiagramArea {n : ℕ} (hn : 1 ≤ n) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (p : DirectedPath n x y) :
    diagramArea p =
      coordDiagramArea x y (directedPathCoordEquiv hn hx hy p).1.1
        (directedPathCoordEquiv hn hx hy p).1.2 := by
  have hcx : ∀ k ≤ n,
      coordExtX x (directedPathCoordEquiv hn hx hy p).1.1 k = directedPathX p k := by
    intro k hk
    rw [directedPathCoordEquiv_apply, coordExtX_apply, directedPathX_apply]
    dsimp only
    split_ifs
    all_goals first
      | rfl
      | omega
      | exact congrArg (fun idx ↦ (p.pts idx).1) (Fin.ext (by dsimp; omega))
  have hcy : ∀ k ≤ n,
      coordExtY y (directedPathCoordEquiv hn hx hy p).1.2 k = directedPathY p k := by
    intro k hk
    rw [directedPathCoordEquiv_apply, coordExtY_apply, directedPathY_apply]
    dsimp only
    split_ifs
    all_goals first
      | rfl
      | omega
      | exact congrArg (fun idx ↦ (p.pts idx).2) (Fin.ext (by dsimp; omega))
  unfold diagramArea coordDiagramArea
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hcx (i.val + 1) i.isLt, hcy (i.val + 1) i.isLt, hcy i.val i.isLt.le]

/-- Vertical rectangle $D^v_{p,i} = [x_{i-1}, x_i] \times [y_{i-1}, y]$
($0$-indexed by `i : Fin n`). -/
def diagramVertRect {n : ℕ} (x y : ℝ) (p : DirectedPath n x y) (i : Fin n) : Set (ℝ × ℝ) :=
  {q | directedPathX p i.val ≤ q.1 ∧ q.1 ≤ directedPathX p (i.val + 1) ∧
    directedPathY p i.val ≤ q.2 ∧ q.2 ≤ y}

/-- The underlying region $D_p$ equals the union of the vertical tessellation rectangles
$D^v_{p,i}$, holding unconditionally for all $x, y \in \mathbb{R}$. -/
theorem diagramRegion_eq_iUnion_vert {n : ℕ} {x y : ℝ} (p : DirectedPath n x y) :
    diagramRegion p = ⋃ i : Fin n, diagramVertRect x y p i := by
  ext ⟨s, t⟩
  simp only [diagramRegion, Set.mem_iUnion, diagramHorizRect, diagramVertRect, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, hs0, hsi, hti0, hti1⟩
    obtain ⟨j, _, hjs0, hjs1⟩ := exists_interval_ge_of_monotone (directedPathX_mono_le p)
      (Nat.zero_lt_succ i.val) (by simpa [directedPathX_zero] using hs0) hsi
    exact ⟨⟨j.val, by omega⟩, hjs0, hjs1,
      (directedPathY_mono_le p (by omega : j.val ≤ i.val)).trans hti0,
      hti1.trans ((directedPathY_mono_le p i.isLt).trans (directedPathY_ge p le_rfl).le)⟩
  · rintro ⟨i, hsi0, hsi1, hti, hty⟩
    obtain ⟨j, hij, hjt0, hjt1⟩ := exists_interval_ge_of_monotone (directedPathY_mono_le p)
      i.isLt hti (by simpa [directedPathY_ge p le_rfl] using hty)
    exact ⟨j, (directedPathX_zero p ▸ directedPathX_mono_le p (Nat.zero_le i.val)).trans hsi0,
      hsi1.trans (directedPathX_mono_le p (Nat.succ_le_succ hij)), hjt0, hjt1⟩

private lemma sum_sub_eq (a : ℕ → ℝ) (ha0 : a 0 = 0) (k : ℕ) :
    (∑ i : Fin k, (a (i.val + 1) - a i.val)) = a k := by
  induction k with
  | zero => simp [ha0]
  | succ m ihm =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ihm]; ring

private lemma sum_abel_telescoping (a b : ℕ → ℝ) (ha0 : a 0 = 0) (n : ℕ) :
    (∑ i : Fin n, a (i.val + 1) * (b (i.val + 1) - b i.val)) =
      ∑ i : Fin n, (a (i.val + 1) - a i.val) * (b n - b i.val) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hsplit : (∑ i : Fin k, (a (i.val + 1) - a i.val) * (b (k + 1) - b i.val)) =
        (∑ i : Fin k, (a (i.val + 1) - a i.val) * (b k - b i.val)) +
          (∑ i : Fin k, (a (i.val + 1) - a i.val)) * (b (k + 1) - b k) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit, sum_sub_eq a ha0 k]; ring

/-- Vertical tessellation area identity
$\mathrm{area}(D_p) = \sum_{i=1}^n (x_i - x_{i-1})(y - y_{i-1})$. -/
theorem diagramArea_eq_sum_vert {n : ℕ} {x y : ℝ} (p : DirectedPath n x y) :
    diagramArea p =
      ∑ i : Fin n,
        (directedPathX p (i.val + 1) - directedPathX p i.val) * (y - directedPathY p i.val) := by
  unfold diagramArea
  rw [sum_abel_telescoping (directedPathX p) (directedPathY p) (directedPathX_zero p) n]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [directedPathY_ge p le_rfl]

/-- Area of the $8$-step directed path bounding the partition $(6, 5, 3, 3, 1)$ is $18$. -/
theorem diagramArea_remark8DirectedPath : diagramArea remark8DirectedPath = 18 := by
  simp only [diagramArea, Fin.sum_univ_four, directedPathX_apply, directedPathY_apply,
    remark8DirectedPath_pts]
  norm_num

/-- Vertices $q_k = (\pi_x(p_k), y - \pi_y(p_k))$ of the east-south stair path bounding $D_p^s$. -/
def stairPathPts {n : ℕ} {x y : ℝ} (p : DirectedPath n x y) (k : Fin (2 * n + 1)) : ℝ × ℝ :=
  ((p.pts k).1, y - (p.pts k).2)

/-- Horizontal brick rectangle $[0, \pi_x(q_{2i+1})] \times [\pi_y(q_{2i+2}), \pi_y(q_{2i+1})]$
($0$-indexed by `i : Fin n`) in the stair diagram $D_p^s$. -/
def stairHorizRect {n : ℕ} {x y : ℝ} (p : DirectedPath n x y) (i : Fin n) : Set (ℝ × ℝ) :=
  {pt | 0 ≤ pt.1 ∧ pt.1 ≤ (stairPathPts p ⟨2 * i.val + 1, by omega⟩).1 ∧
    (stairPathPts p ⟨2 * i.val + 2, by omega⟩).2 ≤ pt.2 ∧
    pt.2 ≤ (stairPathPts p ⟨2 * i.val + 1, by omega⟩).2}

/-- Underlying planar region $D_p^s = \bigcup_{i=0}^{n-1} \mathrm{stairHorizRect}\, p\, i$ of the
stair diagram associated to $p \in \mathrm{P}_n(x, y)$. -/
def stairDiagramRegion {n : ℕ} {x y : ℝ} (p : DirectedPath n x y) : Set (ℝ × ℝ) :=
  ⋃ i : Fin n, stairHorizRect p i

/-- The stair diagram region $D_p^s$ is the vertical reflection $(s, t) \mapsto (s, y - t)$ of
$D_p$. -/
theorem mem_stairDiagramRegion_iff_refl {n : ℕ} {x y : ℝ} (p : DirectedPath n x y) (s t : ℝ) :
    (s, y - t) ∈ stairDiagramRegion p ↔ (s, t) ∈ diagramRegion p := by
  simp only [stairDiagramRegion, diagramRegion, Set.mem_iUnion, stairHorizRect,
    diagramHorizRect, stairPathPts, Set.mem_ofPred_eq]
  refine exists_congr fun i ↦ ?_
  have h1 := directedPath_odd_eq p i
  have h2 : p.pts ⟨2 * i.val + 2, by omega⟩ =
      (directedPathX p (i.val + 1), directedPathY p (i.val + 1)) := by
    have h2' := directedPath_even_eq p (i.val + 1) i.isLt
    rwa [show (⟨2 * (i.val + 1), by omega⟩ : Fin (2 * n + 1)) = ⟨2 * i.val + 2, by omega⟩ from
      Fin.ext (by dsimp; omega)] at h2'
  rw [h1, h2]
  dsimp only
  constructor
  · rintro ⟨hs0, hsx, hty1, hty0⟩
    exact ⟨hs0, hsx, by linarith, by linarith⟩
  · rintro ⟨hs0, hsx, hty0, hty1⟩
    exact ⟨hs0, hsx, by linarith, by linarith⟩

/-- Area of the stair diagram $D_p^s$ summed over its horizontal stair bricks. -/
def stairDiagramArea {n : ℕ} {x y : ℝ} (p : DirectedPath n x y) : ℝ :=
  ∑ i : Fin n,
    (stairPathPts p ⟨2 * i.val + 1, by omega⟩).1 *
      ((stairPathPts p ⟨2 * i.val + 1, by omega⟩).2 - (stairPathPts p ⟨2 * i.val + 2, by omega⟩).2)

/-- The stair diagram $D_p^s$ has the same area as $D_p$. -/
theorem stairDiagramArea_eq {n : ℕ} {x y : ℝ} (p : DirectedPath n x y) :
    stairDiagramArea p = diagramArea p := by
  unfold stairDiagramArea diagramArea stairPathPts
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 := directedPath_odd_eq p i
  have h2 : p.pts ⟨2 * i.val + 2, by omega⟩ =
      (directedPathX p (i.val + 1), directedPathY p (i.val + 1)) := by
    have h2' := directedPath_even_eq p (i.val + 1) i.isLt
    rwa [show (⟨2 * (i.val + 1), by omega⟩ : Fin (2 * n + 1)) = ⟨2 * i.val + 2, by omega⟩ from
      Fin.ext (by dsimp; omega)] at h2'
  rw [h1, h2]; ring

/-! ### Dual Diagram and Theorem 9 -/

/-- Dual Cartesian coordinate map
$(u, v)^t = (y - v_{n-1}, \dots, y - v_1 ; x - u_{n-1}, \dots, x - u_1)$. -/
def dualCoord {n : ℕ} (x y : ℝ) (u : Fin (n - 1) → ℝ) (v : Fin (n - 1) → ℝ) :
    (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ) :=
  (fun i ↦ y - v (Fin.rev i), fun i ↦ x - u (Fin.rev i))

/-- `dualCoord` is an involution (`(u, v)^t^t = (u, v)`). -/
theorem dualCoord_involutive {n : ℕ} (x y : ℝ) (u : Fin (n - 1) → ℝ) (v : Fin (n - 1) → ℝ) :
    dualCoord y x (dualCoord x y u v).1 (dualCoord x y u v).2 = (u, v) := by
  ext i <;> simp [dualCoord]

/-- `dualCoord x y` maps `diagramCoordPolytope n x y` into `diagramCoordPolytope n y x`. -/
theorem dualCoord_mem_polytope {n : ℕ} {x y : ℝ} {uv : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ)}
    (huv : uv ∈ diagramCoordPolytope n x y) :
    dualCoord x y uv.1 uv.2 ∈ diagramCoordPolytope n y x := by
  obtain ⟨⟨hu0, hum, hux⟩, ⟨hv0, hvm, hvy⟩⟩ := huv
  exact ⟨⟨fun _ ↦ sub_nonneg.mpr (hvy _),
      fun _ _ hij ↦ sub_le_sub_left (hvm (Fin.rev_le_rev.mpr hij)) y,
      fun _ ↦ sub_le_self y (hv0 _)⟩,
    ⟨fun _ ↦ sub_nonneg.mpr (hux _),
      fun _ _ hij ↦ sub_le_sub_left (hum (Fin.rev_le_rev.mpr hij)) x,
      fun _ ↦ sub_le_self x (hu0 _)⟩⟩

/-- Dual east-north directed path $p^t \in \mathrm{P}_n(y, x)$. -/
def dualDirectedPath {n : ℕ} {x y : ℝ} (p : DirectedPath n x y) : DirectedPath n y x where
  pts k := (y - (p.pts (Fin.rev k)).2, x - (p.pts (Fin.rev k)).1)
  pts_nonneg k := by
    have hm : ∀ a b : Fin (2 * n + 1), a ≤ b →
        (p.pts a).1 ≤ (p.pts b).1 ∧ (p.pts a).2 ≤ (p.pts b).2 := by
      intro a b hab
      obtain ⟨va, ha⟩ := a; obtain ⟨vb, hb⟩ := b; change va ≤ vb at hab
      induction hab with
      | refl => exact ⟨le_rfl, le_rfl⟩
      | @step m _ ih =>
        obtain ⟨ih1, ih2⟩ := ih (by omega)
        rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
        · have he := p.east_step ⟨r, by omega⟩
          rw [show (⟨m, by omega⟩ : Fin (2 * n + 1)) = ⟨2 * r, by omega⟩ from
            Fin.ext (by dsimp; omega)] at ih1 ih2
          rw [show (⟨m + 1, hb⟩ : Fin (2 * n + 1)) = ⟨2 * r + 1, by omega⟩ from
            Fin.ext (by dsimp; omega)]
          exact ⟨ih1.trans he.2, he.1 ▸ ih2⟩
        · have hn := p.north_step ⟨r, by omega⟩
          rw [show (⟨m, by omega⟩ : Fin (2 * n + 1)) = ⟨2 * r + 1, by omega⟩ from
            Fin.ext (by dsimp; omega)] at ih1 ih2
          rw [show (⟨m + 1, hb⟩ : Fin (2 * n + 1)) = ⟨2 * r + 2, by omega⟩ from
            Fin.ext (by dsimp; omega)]
          exact ⟨hn.1 ▸ ih1, ih2.trans hn.2⟩
    have hle := hm (Fin.rev k) (Fin.last (2 * n)) (Fin.le_last _)
    rw [p.pts_last] at hle
    exact ⟨sub_nonneg.mpr hle.2, sub_nonneg.mpr hle.1⟩
  pts_zero := by simp [Fin.rev_zero, p.pts_last]
  pts_last := by simp [Fin.rev_last, p.pts_zero]
  east_step i := by
    let j : Fin n := ⟨n - 1 - i.val, by omega⟩
    rw [show Fin.rev (⟨2 * i.val, by omega⟩ : Fin (2 * n + 1)) = ⟨2 * j.val + 2, by omega⟩ from
        Fin.ext (by simp [Fin.val_rev, j]; omega),
      show Fin.rev (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n + 1)) = ⟨2 * j.val + 1, by omega⟩ from
        Fin.ext (by simp [Fin.val_rev, j]; omega)]
    obtain ⟨hn1, hn2⟩ := p.north_step j
    exact ⟨by simp [hn1], sub_le_sub_left hn2 y⟩
  north_step i := by
    let j : Fin n := ⟨n - 1 - i.val, by omega⟩
    rw [show Fin.rev (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n + 1)) = ⟨2 * j.val + 1, by omega⟩ from
        Fin.ext (by simp [Fin.val_rev, j]; omega),
      show Fin.rev (⟨2 * i.val + 2, by omega⟩ : Fin (2 * n + 1)) = ⟨2 * j.val, by omega⟩ from
        Fin.ext (by simp [Fin.val_rev, j]; omega)]
    obtain ⟨he1, he2⟩ := p.east_step j
    exact ⟨by simp [he1], sub_le_sub_left he2 x⟩

/-- Duality is an involution on directed paths: `(p^t)^t = p`. -/
theorem dualDirectedPath_involutive {n : ℕ} {x y : ℝ} (p : DirectedPath n x y) :
    dualDirectedPath (dualDirectedPath p) = p := by
  ext k <;> simp [dualDirectedPath]

/-- The dual diagram $D_{p^t}$ has the same area as $D_p$. -/
theorem diagramArea_dualDirectedPath {n : ℕ} {x y : ℝ} (p : DirectedPath n x y) :
    diagramArea (dualDirectedPath p) = diagramArea p := by
  rw [diagramArea_eq_sum_vert p]; unfold diagramArea
  have hterm : ∀ i : Fin n,
      directedPathX (dualDirectedPath p) (i.val + 1) *
        (directedPathY (dualDirectedPath p) (i.val + 1) -
          directedPathY (dualDirectedPath p) i.val) =
      (directedPathX p ((Fin.revPerm i).val + 1) - directedPathX p (Fin.revPerm i).val) *
        (y - directedPathY p (Fin.revPerm i).val) := by
    intro i
    let j := Fin.revPerm i
    have hx_dual : directedPathX (dualDirectedPath p) (i.val + 1) = y - directedPathY p j.val := by
      have hodd := directedPath_odd_eq (dualDirectedPath p) i
      dsimp only [dualDirectedPath] at hodd
      rw [show Fin.rev (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n + 1)) =
          ⟨2 * j.val + 1, by omega⟩ from Fin.ext (by simp [j, Fin.val_rev]; omega)] at hodd
      have h1 := (Prod.mk.inj hodd).1; rw [directedPath_odd_eq p j] at h1; exact h1.symm
    have hy_succ : directedPathY (dualDirectedPath p) (i.val + 1) = x - directedPathX p j.val := by
      have heven := directedPath_even_eq (dualDirectedPath p) (i.val + 1) i.isLt
      dsimp only [dualDirectedPath] at heven
      rw [show Fin.rev (⟨2 * (i.val + 1), by omega⟩ : Fin (2 * n + 1)) =
          ⟨2 * j.val, by omega⟩ from Fin.ext (by simp [j, Fin.val_rev]; omega)] at heven
      have h2 := (Prod.mk.inj heven).2
      rw [directedPath_even_eq p j.val j.isLt.le] at h2; exact h2.symm
    have hy_curr : directedPathY (dualDirectedPath p) i.val = x - directedPathX p (j.val + 1) := by
      have heven := directedPath_even_eq (dualDirectedPath p) i.val i.isLt.le
      dsimp only [dualDirectedPath] at heven
      rw [show Fin.rev (⟨2 * i.val, by omega⟩ : Fin (2 * n + 1)) =
          ⟨2 * (j.val + 1), by omega⟩ from
        Fin.ext (by simp [j, Fin.val_rev]; omega)] at heven
      have h2 := (Prod.mk.inj heven).2
      rw [directedPath_even_eq p (j.val + 1) j.isLt] at h2; exact h2.symm
    rw [hx_dual, hy_succ, hy_curr]; dsimp only [j]; ring
  exact (Finset.sum_congr rfl fun i _ ↦ hterm i).trans
    (Equiv.sum_comp Fin.revPerm
      (fun j : Fin n ↦
        (directedPathX p (j.val + 1) - directedPathX p j.val) * (y - directedPathY p j.val)))

/-- Bundled dual coordinate map on `(Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ)`. -/
def dualCoordMap (n : ℕ) (x y : ℝ)
    (uv : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ)) :
    (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ) :=
  dualCoord x y uv.1 uv.2

/-- Compatibility between path duality and Cartesian coordinate duality under
`directedPathCoordEquiv`. -/
theorem directedPathCoordEquiv_dualDirectedPath {n : ℕ} (hn : 1 ≤ n) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (p : DirectedPath n x y) :
    (directedPathCoordEquiv hn hy hx (dualDirectedPath p)).1 =
      dualCoordMap n x y (directedPathCoordEquiv hn hx hy p).1 := by
  rw [directedPathCoordEquiv_apply, directedPathCoordEquiv_apply]
  ext i
  · dsimp only [dualCoordMap, dualCoord, dualDirectedPath]
    have hj_lt : (Fin.rev i).val + 1 < n := by
      have hi := i.isLt
      simp only [Fin.val_rev]
      omega
    have he := (p.east_step ⟨(Fin.rev i).val + 1, hj_lt⟩).1
    have hidx1 : Fin.rev (⟨2 * (i.val + 1) - 1, by omega⟩ : Fin (2 * n + 1)) =
        ⟨2 * ((Fin.rev i).val + 1) + 1, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    rw [hidx1]
    change y - (p.pts ⟨2 * ((Fin.rev i).val + 1) + 1, by omega⟩).2 =
      y - (p.pts ⟨2 * ((Fin.rev i).val + 1), by omega⟩).2
    rw [he]
  · dsimp only [dualCoordMap, dualCoord, dualDirectedPath]
    have hj_lt : (Fin.rev i).val + 1 < n := by
      have hi := i.isLt
      simp only [Fin.val_rev]
      omega
    have hn_step := (p.north_step ⟨(Fin.rev i).val, by omega⟩).1
    have hidx1 : Fin.rev (⟨2 * (i.val + 1), by omega⟩ : Fin (2 * n + 1)) =
        ⟨2 * ((Fin.rev i).val) + 2, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    rw [hidx1]
    change x - (p.pts ⟨2 * (Fin.rev i).val + 2, by omega⟩).1 =
      x - (p.pts ⟨2 * ((Fin.rev i).val + 1) - 1, by omega⟩).1
    rw [hn_step, show (⟨2 * (Fin.rev i).val + 1, by omega⟩ : Fin (2 * n + 1)) =
      ⟨2 * ((Fin.rev i).val + 1) - 1, by omega⟩ from Fin.ext (by dsimp; omega)]

private def dualLinearEquiv (n : ℕ) :
    ((Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ)) ≃ₗ[ℝ]
      ((Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ)) where
  toFun uv := (fun i ↦ uv.2 (Fin.rev i), fun i ↦ uv.1 (Fin.rev i))
  invFun uv := (fun i ↦ uv.2 (Fin.rev i), fun i ↦ uv.1 (Fin.rev i))
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl
  left_inv uv := by ext <;> simp
  right_inv uv := by ext <;> simp

private lemma dualCoordMap_eq_add_neg_linear (n : ℕ) (x y : ℝ) :
    dualCoordMap n x y =
      fun uv ↦ (fun _ ↦ y, fun _ ↦ x) + (-(dualLinearEquiv n).toLinearMap) uv := by
  ext uv i <;> simp [dualCoordMap, dualCoord, dualLinearEquiv, sub_eq_add_neg]

/-- Smoothness ($C^\infty$) of the dual coordinate map. -/
theorem contDiff_dualCoordMap (n : ℕ) (x y : ℝ) : ContDiff ℝ ⊤ (dualCoordMap n x y) := by
  rw [dualCoordMap_eq_add_neg_linear]
  exact ContDiff.add contDiff_const (-(dualLinearEquiv n).toContinuousLinearMap).contDiff

/-- The dual coordinate map preserves ambient Lebesgue volume on
`(Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ)`. -/
theorem measurePreserving_dualCoordMap (n : ℕ) (x y : ℝ) :
    MeasurePreserving (dualCoordMap n x y) volume volume := by
  rw [dualCoordMap_eq_add_neg_linear]
  have hrev := MeasureTheory.volume_preserving_arrowCongr'
    (Fin.revPerm (n := n - 1)) (MeasurableEquiv.refl ℝ) (MeasurePreserving.id volume)
  have hneg_real : MeasurePreserving Neg.neg (volume : Measure ℝ) (volume : Measure ℝ) := by
    refine ⟨measurable_neg, ?_⟩
    ext s hs
    rw [Measure.map_apply measurable_neg hs]
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' s = ((-1 : ℝ) • ·) ⁻¹' s := by ext x; simp
    rw [hpre, Measure.addHaar_preimage_smul volume (by norm_num : (-1 : ℝ) ≠ 0)]
    simp
  have hadd_pi : ∀ c : ℝ,
      MeasurePreserving (fun u : Fin (n - 1) → ℝ ↦ fun i ↦ c + u i) volume volume := fun c ↦
    MeasureTheory.volume_preserving_pi fun _ ↦ measurePreserving_add_left volume c
  have hneg_pi :
      MeasurePreserving (fun u : Fin (n - 1) → ℝ ↦ fun i ↦ -u i) volume volume :=
    MeasureTheory.volume_preserving_pi fun _ ↦ hneg_real
  have hadd : MeasurePreserving
      (fun uv : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ) ↦ (fun _ ↦ y, fun _ ↦ x) + uv)
      volume volume := by
    rw [Measure.volume_eq_prod]
    exact (hadd_pi y).prod (hadd_pi x)
  have hneg : MeasurePreserving
      (fun uv : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ) ↦ -uv) volume volume := by
    rw [Measure.volume_eq_prod]
    exact hneg_pi.prod hneg_pi
  have hcomp : (fun uv : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ) ↦
      (-(dualLinearEquiv n).toLinearMap) uv) =
      (fun uv ↦ -uv) ∘ Prod.swap ∘
        Prod.map (MeasurableEquiv.arrowCongr' (Fin.revPerm (n := n - 1)) (MeasurableEquiv.refl ℝ))
          (MeasurableEquiv.arrowCongr' (Fin.revPerm (n := n - 1)) (MeasurableEquiv.refl ℝ)) := by
    ext uv i <;> simp [dualLinearEquiv, MeasurableEquiv.arrowCongr', Fin.revPerm]
  have hlin : MeasurePreserving
      (fun uv : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ) ↦ (-(dualLinearEquiv n).toLinearMap) uv)
      volume volume := by
    rw [hcomp]
    refine hneg.comp ?_
    rw [Measure.volume_eq_prod]
    exact (MeasureTheory.Measure.measurePreserving_swap (μ := volume) (ν := volume)).comp
      (hrev.prod hrev)
  exact hadd.comp hlin

/-- The dual coordinate map restricts to a measure-preserving map from
`diagramCoordPolytope n x y` to `diagramCoordPolytope n y x`. -/
theorem measurePreserving_dualCoordMap_polytope (n : ℕ) (x y : ℝ) :
    MeasurePreserving (dualCoordMap n x y)
      (volume.restrict (diagramCoordPolytope n x y))
      (volume.restrict (diagramCoordPolytope n y x)) := by
  have hpre : dualCoordMap n x y ⁻¹' diagramCoordPolytope n y x = diagramCoordPolytope n x y := by
    ext uv; simp only [Set.mem_preimage]
    refine ⟨fun h ↦ ?_, dualCoord_mem_polytope⟩
    have h2 := dualCoord_mem_polytope h
    change dualCoord y x (dualCoord x y uv.1 uv.2).1 (dualCoord x y uv.1 uv.2).2 ∈
      diagramCoordPolytope n x y at h2
    rwa [dualCoord_involutive x y uv.1 uv.2] at h2
  have hmeas : MeasurableSet (diagramCoordPolytope n y x) := by
    have hset : diagramCoordPolytope n y x =
        ((⋂ i : Fin (n - 1), {uv : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ) | 0 ≤ uv.1 i}) ∩
         ((⋂ i : Fin (n - 1), ⋂ j : Fin (n - 1),
            {uv : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ) | i ≤ j → uv.1 i ≤ uv.1 j}) ∩
          (⋂ i : Fin (n - 1), {uv : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ) | uv.1 i ≤ y}))) ∩
        ((⋂ i : Fin (n - 1), {uv : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ) | 0 ≤ uv.2 i}) ∩
         ((⋂ i : Fin (n - 1), ⋂ j : Fin (n - 1),
            {uv : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ) | i ≤ j → uv.2 i ≤ uv.2 j}) ∩
          (⋂ i : Fin (n - 1), {uv : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ) | uv.2 i ≤ x}))) := by
      ext uv; simp [Monotone]
    rw [hset]
    refine MeasurableSet.inter (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))
      (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))
    · exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const
        ((measurable_pi_apply i).comp measurable_fst)
    · refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
      by_cases hij : i ≤ j
      · simpa [hij] using measurableSet_le ((measurable_pi_apply i).comp measurable_fst)
          ((measurable_pi_apply j).comp measurable_fst)
      · simp [hij]
    · exact MeasurableSet.iInter fun i ↦ measurableSet_le
        ((measurable_pi_apply i).comp measurable_fst) measurable_const
    · exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const
        ((measurable_pi_apply i).comp measurable_snd)
    · refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
      by_cases hij : i ≤ j
      · simpa [hij] using measurableSet_le ((measurable_pi_apply i).comp measurable_snd)
          ((measurable_pi_apply j).comp measurable_snd)
      · simp [hij]
    · exact MeasurableSet.iInter fun i ↦ measurableSet_le
        ((measurable_pi_apply i).comp measurable_snd) measurable_const
  simpa [hpre] using (measurePreserving_dualCoordMap n x y).restrict_preimage hmeas

private def swapRevPerm (k : ℕ) : Equiv.Perm (Fin k ⊕ Fin k) where
  toFun
    | Sum.inl i => Sum.inr (Fin.rev i)
    | Sum.inr i => Sum.inl (Fin.rev i)
  invFun
    | Sum.inl i => Sum.inr (Fin.rev i)
    | Sum.inr i => Sum.inl (Fin.rev i)
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp

private lemma sign_swapRevPerm : ∀ k : ℕ, Equiv.Perm.sign (swapRevPerm k) = (-1 : ℤˣ) ^ k
  | 0 => by
    have h1 : swapRevPerm 0 = 1 := Subsingleton.elim _ _
    simp [h1]
  | k + 1 => by
    let p0 : Fin (k + 1) ⊕ Fin (k + 1) := Sum.inl 0
    let p1 : Fin (k + 1) ⊕ Fin (k + 1) := Sum.inr (Fin.last k)
    have hp : p0 ≠ p1 := by simp [p0, p1]
    let s : Equiv.Perm (Fin (k + 1) ⊕ Fin (k + 1)) := Equiv.swap p0 p1
    have hs : Equiv.Perm.sign s = -1 := Equiv.Perm.sign_swap hp
    let emb : Fin k ⊕ Fin k → Fin (k + 1) ⊕ Fin (k + 1)
      | Sum.inl i => Sum.inl i.succ
      | Sum.inr i => Sum.inr i.castSucc
    have hemb_inj : Function.Injective emb := by
      intro x y hxy; cases x <;> cases y <;> simp only [emb, reduceCtorEq] at hxy
      · exact congrArg Sum.inl (Fin.succ_injective _ (Sum.inl.inj hxy))
      · exact congrArg Sum.inr (Fin.castSucc_injective _ (Sum.inr.inj hxy))
    have hbij : Equiv.Perm.sign (swapRevPerm k) = Equiv.Perm.sign (s * swapRevPerm (k + 1)) := by
      refine Equiv.Perm.sign_bij (fun x _ ↦ emb x) (fun x _ _ ↦ ?_)
        (fun x₁ x₂ _ _ h ↦ hemb_inj h) (fun y hy ↦ ?_)
      · cases x with
        | inl i =>
          have hne1 : (Sum.inr (Fin.rev i.succ) : Fin (k + 1) ⊕ Fin (k + 1)) ≠ p0 := by simp [p0]
          have hne2 : (Sum.inr (Fin.rev i.succ) : Fin (k + 1) ⊕ Fin (k + 1)) ≠ p1 := by
            simp only [p1, ne_eq, Sum.inr.injEq, Fin.ext_iff, Fin.val_rev, Fin.val_succ,
              Fin.val_last]
            omega
          simp only [emb, swapRevPerm, Equiv.coe_fn_mk, Equiv.Perm.coe_mul, Function.comp_apply, s,
            Equiv.swap_apply_of_ne_of_ne hne1 hne2, Sum.inr.injEq]
          ext; simp [Fin.val_rev]
        | inr i =>
          have hne1 : (Sum.inl (Fin.rev i.castSucc) : Fin (k + 1) ⊕ Fin (k + 1)) ≠ p0 := by
            simp only [p0, ne_eq, Sum.inl.injEq, Fin.ext_iff, Fin.val_rev, Fin.val_castSucc,
              Fin.val_zero]
            omega
          have hne2 : (Sum.inl (Fin.rev i.castSucc) : Fin (k + 1) ⊕ Fin (k + 1)) ≠ p1 := by
            simp [p1]
          simp only [emb, swapRevPerm, Equiv.coe_fn_mk, Equiv.Perm.coe_mul, Function.comp_apply, s,
            Equiv.swap_apply_of_ne_of_ne hne1 hne2, Sum.inl.injEq]
          ext; simp [Fin.val_rev]; omega
      · cases y with
        | inl j =>
          by_cases hj0 : j.val = 0
          · exfalso; apply hy
            have hj_eq : j = 0 := Fin.ext hj0
            subst hj_eq; simp [s, p0, p1, swapRevPerm, Fin.rev_zero]
          · refine ⟨Sum.inl ⟨j.val - 1, by omega⟩, by simp [swapRevPerm], ?_⟩
            simp only [emb, Sum.inl.injEq]; ext; simp; omega
        | inr j =>
          by_cases hjl : j.val = k
          · exfalso; apply hy
            have hj_eq : j = Fin.last k := Fin.ext hjl
            subst hj_eq; simp [s, p0, p1, swapRevPerm, Fin.rev_last]
          · refine ⟨Sum.inr ⟨j.val, by omega⟩, by simp [swapRevPerm], ?_⟩
            simp only [emb, Sum.inr.injEq]; ext; simp
    rw [map_mul, hs, sign_swapRevPerm k] at hbij
    calc
      Equiv.Perm.sign (swapRevPerm (k + 1))
        = (-1 : ℤˣ) * ((-1 : ℤˣ) * Equiv.Perm.sign (swapRevPerm (k + 1))) := by simp
      _ = (-1 : ℤˣ) * (-1 : ℤˣ) ^ k := by rw [← hbij]
      _ = (-1 : ℤˣ) ^ (k + 1) := by rw [pow_succ']

/-- Jacobian determinant of the dual coordinate map: $\det D((\cdot)^t) = (-1)^{(n-1)^2}$. -/
theorem det_fderiv_dualCoordMap (n : ℕ) (x y : ℝ)
    (uv : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ)) :
    (fderiv ℝ (dualCoordMap n x y) uv).toLinearMap.det = (-1 : ℝ) ^ ((n - 1) ^ 2) := by
  have hfderiv : fderiv ℝ (dualCoordMap n x y) uv = -(dualLinearEquiv n).toContinuousLinearMap := by
    rw [dualCoordMap_eq_add_neg_linear]
    exact (-(dualLinearEquiv n).toContinuousLinearMap).hasFDerivAt.const_add _ |>.fderiv
  rw [hfderiv]; set k := n - 1
  let e : ((Fin k → ℝ) × (Fin k → ℝ)) ≃ₗ[ℝ] (Fin k ⊕ Fin k → ℝ) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin k) (Fin k) ℝ ℝ).symm
  let M : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
    -(Equiv.Perm.permMatrix ℝ (swapRevPerm k))
  have hconj : (-(dualLinearEquiv n).toContinuousLinearMap).toLinearMap =
      (e.symm : (Fin k ⊕ Fin k → ℝ) →ₗ[ℝ] ((Fin k → ℝ) × (Fin k → ℝ))) ∘ₗ
        Matrix.toLin' M ∘ₗ
        (e.symm.symm : ((Fin k → ℝ) × (Fin k → ℝ)) →ₗ[ℝ] (Fin k ⊕ Fin k → ℝ)) := by
    refine LinearMap.ext fun uv ↦ Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · simp only [ContinuousLinearMap.toLinearMap_neg, LinearMap.neg_apply,
        ContinuousLinearMap.coe_coe, LinearEquiv.coe_coe, LinearMap.comp_apply,
        Matrix.toLin'_apply]
      dsimp only [M]
      rw [Matrix.neg_mulVec, Matrix.permMatrix_mulVec]
      simp [e, dualLinearEquiv, swapRevPerm]
      rfl
    · simp only [ContinuousLinearMap.toLinearMap_neg, LinearMap.neg_apply,
        ContinuousLinearMap.coe_coe, LinearEquiv.coe_coe, LinearMap.comp_apply,
        Matrix.toLin'_apply]
      dsimp only [M]
      rw [Matrix.neg_mulVec, Matrix.permMatrix_mulVec]
      simp [e, dualLinearEquiv, swapRevPerm]
      rfl
  rw [hconj, LinearMap.det_conj (Matrix.toLin' M) e.symm, LinearMap.det_toLin', Matrix.det_neg,
    Matrix.det_permutation, sign_swapRevPerm, Fintype.card_sum, Fintype.card_fin]
  push_cast
  have h2k : (-1 : ℝ) ^ (k + k) = 1 := by rw [← two_mul, pow_mul]; norm_num
  have hsq : (-1 : ℝ) ^ (k ^ 2) = (-1 : ℝ) ^ k := by
    rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
    · rw [hr]
      have h1 : (-1 : ℝ) ^ ((r + r) ^ 2) = 1 := by
        rw [show (r + r) ^ 2 = 2 * (2 * r ^ 2) by ring, pow_mul]; norm_num
      have h2 : (-1 : ℝ) ^ (r + r) = 1 := by rw [← two_mul, pow_mul]; norm_num
      rw [h1, h2]
    · rw [hr]
      have h1 : (-1 : ℝ) ^ ((2 * r + 1) ^ 2) = -1 := by
        rw [show (2 * r + 1) ^ 2 = 2 * (2 * r ^ 2 + 2 * r) + 1 by ring, pow_succ, pow_mul]
        norm_num
      have h2 : (-1 : ℝ) ^ (2 * r + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [h1, h2]
  rw [h2k, one_mul, hsq]

/-- For $n \ge 1$, the dual coordinate map preserves orientation if and only if $n$ is odd. -/
theorem det_fderiv_dualCoordMap_eq_one_iff {n : ℕ} (hn : 1 ≤ n) (x y : ℝ)
    (uv : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ)) :
    (fderiv ℝ (dualCoordMap n x y) uv).toLinearMap.det = 1 ↔ Odd n := by
  rw [det_fderiv_dualCoordMap, neg_one_pow_eq_one_iff_even (by norm_num)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  simp only [Nat.add_sub_cancel_left]
  rw [sq, Nat.even_mul, or_self, Nat.even_iff, Nat.odd_iff]
  omega

/-! ### Example 10 -/

/-- Canonical $8$-step directed path in $\mathrm{P}_4(3.1, 2.5)$. -/
noncomputable def example10Path : DirectedPath 4 (31 / 10) (5 / 2) where
  pts := ![
    (0, 0), (13 / 10, 0), (13 / 10, 1 / 2), (3 / 2, 1 / 2),
    (3 / 2, 7 / 10), (19 / 10, 7 / 10), (19 / 10, 23 / 10), (31 / 10, 23 / 10),
    (31 / 10, 5 / 2)
  ]
  pts_nonneg k := by fin_cases k <;> norm_num
  pts_zero := rfl
  pts_last := rfl
  east_step i := by fin_cases i <;> norm_num
  north_step i := by fin_cases i <;> norm_num

/-- Area of `example10Path`: $\mathrm{area}(D_p) = 4.61 = 461 / 100$. -/
theorem diagramArea_example10Path : diagramArea example10Path = 461 / 100 := by
  simp only [diagramArea, Fin.sum_univ_four, directedPathX_apply, directedPathY_apply,
    example10Path]
  norm_num

/-- Dual Cartesian coordinates of `example10Path`: $(0.2, 1.8, 2 ; 1.2, 1.6, 1.8)$. -/
theorem dualDirectedPath_example10Path_coord :
    (directedPathCoordEquiv (by omega : 1 ≤ 4) (by norm_num : (0 : ℝ) ≤ 5 / 2)
      (by norm_num : (0 : ℝ) ≤ 31 / 10) (dualDirectedPath example10Path)).1 =
      (![1 / 5, 9 / 5, 2], ![6 / 5, 8 / 5, 9 / 5]) := by
  rw [directedPathCoordEquiv_apply]
  ext i <;> fin_cases i <;> norm_num [dualDirectedPath, example10Path, Fin.rev]

/-- Cartesian coordinates of `example10Path`: $(1.3, 1.5, 1.9 ; 0.5, 0.7, 2.3)$. -/
theorem example10Path_coord :
    (directedPathCoordEquiv (by omega : 1 ≤ 4) (by norm_num : (0 : ℝ) ≤ 31 / 10)
      (by norm_num : (0 : ℝ) ≤ 5 / 2) example10Path).1 =
      (![13 / 10, 3 / 2, 19 / 10], ![1 / 2, 7 / 10, 23 / 10]) := by
  rw [directedPathCoordEquiv_apply]
  ext i <;> fin_cases i <;> norm_num [example10Path]

/-- East-south stair vertices of `example10Path`:
$(0, 2.5) \to (1.3, 2.5) \to (1.3, 2) \to (1.5, 2) \to (1.5, 1.8) \to (1.9, 1.8) \to (1.9, 0.2)
\to (3.1, 0.2) \to (3.1, 0)$. -/
theorem stairPathPts_example10Path :
    (fun k : Fin 9 ↦ stairPathPts example10Path k) = ![
      (0, 5 / 2), (13 / 10, 5 / 2), (13 / 10, 2), (3 / 2, 2),
      (3 / 2, 9 / 5), (19 / 10, 9 / 5), (19 / 10, 1 / 5), (31 / 10, 1 / 5), (31 / 10, 0)
    ] := by
  ext k
  · fin_cases k <;> norm_num [stairPathPts, example10Path]
  · fin_cases k <;> norm_num [stairPathPts, example10Path]

end Papers.arxiv_2507_14460
