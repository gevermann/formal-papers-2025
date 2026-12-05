module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuzhi Xu, Yifan Guo, Hiroki Kawabe,
   Kentaro Yaji, "Data-driven multifidelity and multiscale topology optimization based on
   phasor-based evolutionary de-homogenization", arXiv:2510.08830 (v1),
   https://arxiv.org/abs/2510.08830. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Explicit Geometry Extraction, Equal Arc-Length Resampling, and Geometric Deviation

This module formalizes the Marching Squares Algorithm (MSA), Equal Arc-Length Resampling (EAR),
and geometric deviation / accuracy evaluation on 2D polylines in `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- **Marching Squares Algorithm (MSA)**:
  - `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.binarizeCorner`: corner binarization at
    threshold $c$.
  - `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.msaCaseCode`: 4-bit cell intersection
    case code in `Fin 16`.
  - `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.HasIsoCrossing`: active edge crossing
    predicate.
  - `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.msaEdgeInterp`: linear edge interface
    interpolation, together with segment membership (`msaEdgeInterp_mem_segment`), symmetry
    (`msaEdgeInterp_symm`), exact isovalue interpolation (`msaEdgeInterp_linear_eval`), and
    binary-midpoint specialization (`msaEdgeInterp_binary_midpoint`).
- **Equal Arc-Length Resampling (EAR)**:
  - `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.cumArcLength`,
    `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.totalArcLength`: cumulative and total
    polyline arc length, monotonicity, nonnegativity, and chord lower bound.
  - `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.arcLengthParam`: piecewise-linear
    arc-length parameterization with endpoint agreement (`arcLengthParam_zero`,
    `arcLengthParam_totalArcLength`), segment membership (`arcLengthParam_mem_segment`), and
    $1$-Lipschitz continuity (`norm_arcLengthParam_sub_le`).
  - `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.earStep`,
    `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.earResample`: uniform arc-length
    interval and resampled polyline, with adjacent chord bound (`norm_earResample_succ_sub_le`),
    length contraction (`totalArcLength_earResample_le`), curve Hausdorff approximation bound
    (`hausdorffDist_earResample_curve_le`), and vertex-set Hausdorff bound
    (`hausdorffDist_earResample_vertices_le`).
- **Geometric Deviation & Relative Geometric Accuracy**:
  - `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.shapeDeviation`: symmetric Hausdorff
    distance between finite planar point sets, proved equal to the minimax $\max\min$ formula
    (`shapeDeviation_eq_max_sup_inf`) and satisfying metric properties.
  - `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.geomAccuracy`: relative geometric
    accuracy percentage, with upper bound (`geomAccuracy_le_hundred`), exact $100\%$
    characterization (`geomAccuracy_eq_hundred_iff`), antitonicity
    (`geomAccuracy_antitone_shapeDeviation`), and EAR curve accuracy lower bound
    (`geomAccuracy_ear_curve_lower_bound`).
- **Concrete witness**:
  - `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.lShapedPolyline`: L-shaped 3-vertex
    polyline $(0,0) \to (1,0) \to (1,1)$ of total length $2$, verifying MSA crossing, EAR
    resampling with $5$ points ($\Delta s = 1/2$), geometric deviation, and accuracy.

## Source correspondence

- Compiled source `main2.tex` (`arXiv:2510.08830v1`),
  Section 2.2.2 (explicit geometry extraction and postprocessing; Eqs. 12–20):
  - Corner binarization, 4-bit Marching Squares cell case code, and active edge crossings:
    `binarizeCorner`, `msaCaseCode`, `HasIsoCrossing`.
  - Linear edge interface interpolation and MSA polyline properties: `msaEdgeInterp`,
    `msaEdgeInterp_param_mem_Icc`, `msaEdgeInterp_mem_segment`, `msaEdgeInterp_symm`,
    `msaEdgeInterp_linear_eval`, `msaEdgeInterp_binary_midpoint`.
  - Cumulative arc length, uniform resampling interval, and Equal Arc-Length Resampling (EAR):
    `cumArcLength`, `totalArcLength`, `arcLengthParam`, `earStep`, `earResample`,
    `norm_arcLengthParam_sub_le`, `norm_earResample_succ_sub_le`, `totalArcLength_earResample_le`,
    `hausdorffDist_earResample_curve_le`, `hausdorffDist_earResample_vertices_le`.
  - Symmetric Hausdorff shape deviation and relative geometric accuracy: `shapeDeviation`,
    `shapeDeviation_eq_max_sup_inf`, `geomAccuracy`, `geomAccuracy_ear_curve_lower_bound`.
-/

@[expose] public section

namespace Papers.arxiv_2510_08830.EvolutionaryDehomogenization

open scoped Real

/-! ### Marching Squares Algorithm (MSA) -/

section MarchingSquares

/-- Corner binarization at threshold $c$: returns $1$ when $c \le \varphi$ and $0$ when
$\varphi < c$. -/
noncomputable def binarizeCorner (c φ : ℝ) : Fin 2 :=
  if c ≤ φ then 1 else 0

/-- Definitional unfolding of `binarizeCorner`. -/
lemma binarizeCorner_def (c φ : ℝ) :
    binarizeCorner c φ = if c ≤ φ then 1 else 0 := rfl

@[simp, grind =]
lemma binarizeCorner_eq_one_iff (c φ : ℝ) :
    binarizeCorner c φ = 1 ↔ c ≤ φ := by
  unfold binarizeCorner
  split_ifs with h
  · simp [h]
  · simp [h]

@[simp, grind =]
lemma binarizeCorner_eq_zero_iff (c φ : ℝ) :
    binarizeCorner c φ = 0 ↔ φ < c := by
  unfold binarizeCorner
  split_ifs with h
  · constructor
    · intro h0
      exact absurd h0 (by decide)
    · intro hlt
      exact absurd h (not_le_of_gt hlt)
  · simp [not_le.mp h]

@[simp]
lemma binarizeCorner_of_le {c φ : ℝ} (h : c ≤ φ) : binarizeCorner c φ = 1 :=
  (binarizeCorner_eq_one_iff c φ).mpr h

@[simp]
lemma binarizeCorner_of_lt {c φ : ℝ} (h : φ < c) : binarizeCorner c φ = 0 :=
  (binarizeCorner_eq_zero_iff c φ).mpr h

/-- 4-bit Marching Squares cell case code in `Fin 16` encoding the binarized bottom-left,
bottom-right, top-left, and top-right corner states
$(b_{00}, b_{10}, b_{01}, b_{11}) \mapsto b_{00} + 2 b_{10} + 4 b_{01} + 8 b_{11}$. -/
noncomputable def msaCaseCode (c φ00 φ10 φ01 φ11 : ℝ) : Fin 16 :=
  ⟨(binarizeCorner c φ00).val + 2 * (binarizeCorner c φ10).val +
      4 * (binarizeCorner c φ01).val + 8 * (binarizeCorner c φ11).val, by
    have h00 := (binarizeCorner c φ00).isLt
    have h10 := (binarizeCorner c φ10).isLt
    have h01 := (binarizeCorner c φ01).isLt
    have h11 := (binarizeCorner c φ11).isLt
    omega⟩

/-- Definitional unfolding of the numerical value of `msaCaseCode`. -/
lemma msaCaseCode_val (c φ00 φ10 φ01 φ11 : ℝ) :
    (msaCaseCode c φ00 φ10 φ01 φ11).val =
      (binarizeCorner c φ00).val + 2 * (binarizeCorner c φ10).val +
        4 * (binarizeCorner c φ01).val + 8 * (binarizeCorner c φ11).val := rfl

/-- Exact recovery of bit 0 (bottom-left corner) from `msaCaseCode`. -/
lemma msaCaseCode_bit0 (c φ00 φ10 φ01 φ11 : ℝ) :
    (msaCaseCode c φ00 φ10 φ01 φ11).val % 2 = (binarizeCorner c φ00).val := by
  rw [msaCaseCode_val]
  have h00 := (binarizeCorner c φ00).isLt
  omega

/-- Exact recovery of bit 1 (bottom-right corner) from `msaCaseCode`. -/
lemma msaCaseCode_bit1 (c φ00 φ10 φ01 φ11 : ℝ) :
    ((msaCaseCode c φ00 φ10 φ01 φ11).val / 2) % 2 = (binarizeCorner c φ10).val := by
  rw [msaCaseCode_val]
  have h00 := (binarizeCorner c φ00).isLt
  have h10 := (binarizeCorner c φ10).isLt
  omega

/-- Exact recovery of bit 2 (top-left corner) from `msaCaseCode`. -/
lemma msaCaseCode_bit2 (c φ00 φ10 φ01 φ11 : ℝ) :
    ((msaCaseCode c φ00 φ10 φ01 φ11).val / 4) % 2 = (binarizeCorner c φ01).val := by
  rw [msaCaseCode_val]
  have h00 := (binarizeCorner c φ00).isLt
  have h10 := (binarizeCorner c φ10).isLt
  have h01 := (binarizeCorner c φ01).isLt
  omega

/-- Exact recovery of bit 3 (top-right corner) from `msaCaseCode`. -/
lemma msaCaseCode_bit3 (c φ00 φ10 φ01 φ11 : ℝ) :
    (msaCaseCode c φ00 φ10 φ01 φ11).val / 8 = (binarizeCorner c φ11).val := by
  rw [msaCaseCode_val]
  have h00 := (binarizeCorner c φ00).isLt
  have h10 := (binarizeCorner c φ10).isLt
  have h01 := (binarizeCorner c φ01).isLt
  have h11 := (binarizeCorner c φ11).isLt
  omega

/-- A cell has case code `0` (all-void, no crossing) if and only if every corner lies strictly
below the threshold $c$. -/
@[simp, grind =]
lemma msaCaseCode_eq_zero_iff (c φ00 φ10 φ01 φ11 : ℝ) :
    msaCaseCode c φ00 φ10 φ01 φ11 = 0 ↔ φ00 < c ∧ φ10 < c ∧ φ01 < c ∧ φ11 < c := by
  rw [Fin.ext_iff, msaCaseCode_val, Fin.val_zero]
  have h00 := (binarizeCorner c φ00).isLt
  have h10 := (binarizeCorner c φ10).isLt
  have h01 := (binarizeCorner c φ01).isLt
  have h11 := (binarizeCorner c φ11).isLt
  have h0 : ∀ x : Fin 2, x.val = 0 ↔ x = 0 := fun x ↦ by rw [Fin.ext_iff, Fin.val_zero]
  simp only [← binarizeCorner_eq_zero_iff, ← h0]
  omega

/-- A cell has case code `15` (all-solid, no crossing) if and only if every corner satisfies
$c \le \varphi$. -/
@[simp, grind =]
lemma msaCaseCode_eq_fifteen_iff (c φ00 φ10 φ01 φ11 : ℝ) :
    msaCaseCode c φ00 φ10 φ01 φ11 = ⟨15, by decide⟩ ↔
      c ≤ φ00 ∧ c ≤ φ10 ∧ c ≤ φ01 ∧ c ≤ φ11 := by
  rw [Fin.ext_iff, msaCaseCode_val]
  have h00 := (binarizeCorner c φ00).isLt
  have h10 := (binarizeCorner c φ10).isLt
  have h01 := (binarizeCorner c φ01).isLt
  have h11 := (binarizeCorner c φ11).isLt
  have h1 : ∀ x : Fin 2, x.val = 1 ↔ x = 1 := fun x ↦ by rw [Fin.ext_iff]; rfl
  simp only [← binarizeCorner_eq_one_iff, ← h1]
  omega

/-- Active-edge condition in the Marching Squares Algorithm: the two corner states across the edge
differ under binarization at threshold $c$. -/
def HasIsoCrossing (c φ₁ φ₂ : ℝ) : Prop :=
  binarizeCorner c φ₁ ≠ binarizeCorner c φ₂

/-- Definitional unfolding of `HasIsoCrossing`. -/
lemma hasIsoCrossing_def (c φ₁ φ₂ : ℝ) :
    HasIsoCrossing c φ₁ φ₂ ↔ binarizeCorner c φ₁ ≠ binarizeCorner c φ₂ := Iff.rfl

/-- Characterization of `HasIsoCrossing`: one endpoint lies strictly below $c$ and the other lies
at or above $c$. -/
@[simp, grind =]
lemma hasIsoCrossing_iff (c φ₁ φ₂ : ℝ) :
    HasIsoCrossing c φ₁ φ₂ ↔ (φ₁ < c ∧ c ≤ φ₂) ∨ (φ₂ < c ∧ c ≤ φ₁) := by
  rw [hasIsoCrossing_def, binarizeCorner_def, binarizeCorner_def]
  split_ifs with h1 h2 h2
  · simp [not_lt_of_ge h1, not_lt_of_ge h2]
  · simp [h1, not_le.mp h2]
  · simp [h2, not_le.mp h1]
  · simp [h1, h2]

/-- `HasIsoCrossing` is symmetric in the two endpoint scalar values. -/
lemma HasIsoCrossing.symm {c φ₁ φ₂ : ℝ} (h : HasIsoCrossing c φ₁ φ₂) :
    HasIsoCrossing c φ₂ φ₁ :=
  Ne.symm h

/-- An active edge crossing implies distinct scalar values $\varphi_1 \neq \varphi_2$, ensuring
that the linear interpolation denominator $\varphi_2 - \varphi_1$ is nonzero. -/
lemma HasIsoCrossing.ne {c φ₁ φ₂ : ℝ} (h : HasIsoCrossing c φ₁ φ₂) : φ₁ ≠ φ₂ := by
  intro heq
  exact h (congrArg (binarizeCorner c) heq)

/-- Linear edge interpolation for an active Marching Squares edge:
$\mathbf{p}_{\mathrm{int}} = \mathbf{p}_1 + \frac{c - \varphi_1}{\varphi_2 - \varphi_1}
(\mathbf{p}_2 - \mathbf{p}_1)$. -/
noncomputable def msaEdgeInterp (c φ₁ φ₂ : ℝ) (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  p₁ + ((c - φ₁) / (φ₂ - φ₁)) • (p₂ - p₁)

/-- Definitional unfolding of `msaEdgeInterp`. -/
lemma msaEdgeInterp_def (c φ₁ φ₂ : ℝ) (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    msaEdgeInterp c φ₁ φ₂ p₁ p₂ = p₁ + ((c - φ₁) / (φ₂ - φ₁)) • (p₂ - p₁) := rfl

/-- On an active crossing edge, the interpolation weight
$\frac{c - \varphi_1}{\varphi_2 - \varphi_1}$ lies in $[0, 1]$. -/
theorem msaEdgeInterp_param_mem_Icc {c φ₁ φ₂ : ℝ} (h : HasIsoCrossing c φ₁ φ₂) :
    (c - φ₁) / (φ₂ - φ₁) ∈ Set.Icc (0 : ℝ) 1 := by
  rw [hasIsoCrossing_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩
  · have hden : 0 < φ₂ - φ₁ := by linarith
    refine ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩
  · have hden : φ₂ - φ₁ < 0 := by linarith
    refine ⟨div_nonneg_of_nonpos (by linarith) hden.le,
      (div_le_one_of_neg hden).mpr (by linarith)⟩

/-- On an active crossing edge, the interpolated interface point lies on the closed line segment
connecting $\mathbf{p}_1$ and $\mathbf{p}_2$. -/
theorem msaEdgeInterp_mem_segment {c φ₁ φ₂ : ℝ} (h : HasIsoCrossing c φ₁ φ₂)
    (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    msaEdgeInterp c φ₁ φ₂ p₁ p₂ ∈ segment ℝ p₁ p₂ := by
  rw [segment_eq_image']
  exact ⟨(c - φ₁) / (φ₂ - φ₁), msaEdgeInterp_param_mem_Icc h, rfl⟩

/-- Linear edge interpolation is invariant under swapping the two endpoints when
$\varphi_1 \neq \varphi_2$. -/
theorem msaEdgeInterp_symm {c φ₁ φ₂ : ℝ} (hne : φ₁ ≠ φ₂)
    (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    msaEdgeInterp c φ₂ φ₁ p₂ p₁ = msaEdgeInterp c φ₁ φ₂ p₁ p₂ := by
  have h12 : φ₂ - φ₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have h21 : φ₁ - φ₂ ≠ 0 := sub_ne_zero.mpr hne
  have hsum : (c - φ₂) / (φ₁ - φ₂) = 1 - (c - φ₁) / (φ₂ - φ₁) := by
    field_simp [h12, h21]
    ring
  rw [msaEdgeInterp_def, msaEdgeInterp_def, hsum, sub_smul, one_smul, smul_sub, smul_sub]
  abel

/-- The affine scalar interpolant along the edge evaluates to the exact threshold $c$ at the
Marching Squares parameter $t = (c - \varphi_1)/(\varphi_2 - \varphi_1)$ whenever
$\varphi_1 \neq \varphi_2$. -/
theorem msaEdgeInterp_linear_eval {c φ₁ φ₂ : ℝ} (hne : φ₁ ≠ φ₂) :
    (1 - (c - φ₁) / (φ₂ - φ₁)) * φ₁ + ((c - φ₁) / (φ₂ - φ₁)) * φ₂ = c := by
  have h12 : φ₂ - φ₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  field_simp [h12]
  ring

/-- For a binary field ($\varphi_1 = 0, \varphi_2 = 1$) at threshold $c = 1/2$, linear edge
interpolation recovers the exact edge midpoint $\frac{1}{2}(\mathbf{p}_1 + \mathbf{p}_2)$. -/
theorem msaEdgeInterp_binary_midpoint (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    msaEdgeInterp (1 / 2) 0 1 p₁ p₂ = (1 / 2 : ℝ) • (p₁ + p₂) := by
  rw [msaEdgeInterp_def]
  have hcoef : ((1 / 2 : ℝ) - 0) / (1 - 0) = (1 / 2 : ℝ) := by norm_num
  rw [hcoef]
  ext i
  simp
  ring

end MarchingSquares

/-! ### Equal Arc-Length Resampling (EAR) -/

section EqualArcLengthResampling

/-- Cumulative arc length $s_i = \sum_{j=0}^{i-1} \|\mathbf{p}_{j+1} - \mathbf{p}_j\|$ along a
2D polyline `p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def cumArcLength {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (i : Fin (n + 1)) : ℝ :=
  ∑ j : Fin i.val, ‖p ⟨j.val + 1, by omega⟩ - p ⟨j.val, by omega⟩‖

/-- Definitional unfolding of `cumArcLength`. -/
lemma cumArcLength_def {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (i : Fin (n + 1)) :
    cumArcLength p i = ∑ j : Fin i.val, ‖p ⟨j.val + 1, by omega⟩ - p ⟨j.val, by omega⟩‖ := rfl

/-- Total arc length $L = s_n$ of a 2D polyline `p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def totalArcLength {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  cumArcLength p (Fin.last n)

/-- Definitional unfolding of `totalArcLength`. -/
lemma totalArcLength_def {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    totalArcLength p = cumArcLength p (Fin.last n) := rfl

@[simp, grind =]
lemma cumArcLength_zero {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    cumArcLength p 0 = 0 := by
  rw [cumArcLength_def]
  simp only [Fin.val_zero]
  exact Finset.sum_empty

@[simp, grind =]
lemma cumArcLength_last {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    cumArcLength p (Fin.last n) = totalArcLength p := rfl

/-- Step recurrence for cumulative arc length:
$s_{i+1} = s_i + \|\mathbf{p}_{i+1} - \mathbf{p}_i\|$. -/
@[simp, grind =]
lemma cumArcLength_succ {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (i : Fin n) :
    cumArcLength p i.succ = cumArcLength p i.castSucc + ‖p i.succ - p i.castSucc‖ := by
  simp only [cumArcLength_def, Fin.val_succ, Fin.val_castSucc]
  rw [Fin.sum_univ_castSucc]
  congr 1

private lemma cumArcLength_add_of_le {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    {i j : Fin (n + 1)} (hij : i ≤ j) :
    cumArcLength p j = cumArcLength p i +
      ∑ k : Fin (j.val - i.val),
        ‖p ⟨i.val + k.val + 1, by omega⟩ - p ⟨i.val + k.val, by omega⟩‖ := by
  rcases j with ⟨jv, hjv⟩
  rcases i with ⟨iv, hiv⟩
  have hle : iv ≤ jv := hij
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    have hsub0 : iv - iv = 0 := Nat.sub_self iv
    have hsum0 :
        (∑ k : Fin (iv - iv),
            ‖p ⟨iv + k.val + 1, by omega⟩ - p ⟨iv + k.val, by omega⟩‖) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk := k.isLt
      omega
    change cumArcLength p ⟨iv, hjv⟩ =
      cumArcLength p ⟨iv, hiv⟩ +
        ∑ k : Fin (iv - iv), ‖p ⟨iv + k.val + 1, by omega⟩ - p ⟨iv + k.val, by omega⟩‖
    rw [hsum0, add_zero]
  | succ d ih =>
    have hlt : iv + d < n := by omega
    have hstep := cumArcLength_succ p ⟨iv + d, hlt⟩
    have hsucc : (⟨iv + (d + 1), hjv⟩ : Fin (n + 1)) = (⟨iv + d, hlt⟩ : Fin n).succ := by
      ext; simp [Nat.add_assoc]
    have hcast : (⟨iv + d, by omega⟩ : Fin (n + 1)) = (⟨iv + d, hlt⟩ : Fin n).castSucc := by
      ext; rfl
    have ih' := ih (by omega) (Nat.le_add_right iv d) (Nat.le_add_right iv d)
    conv_lhs => rw [hsucc, hstep, ← hcast, ih']
    have hsub : iv + (d + 1) - iv = d + 1 := by omega
    have hsub' : iv + d - iv = d := by omega
    have hsum :
        (∑ k : Fin (iv + (d + 1) - iv),
            ‖p ⟨iv + k.val + 1, by omega⟩ - p ⟨iv + k.val, by omega⟩‖) =
          (∑ k : Fin (iv + d - iv),
              ‖p ⟨iv + k.val + 1, by omega⟩ - p ⟨iv + k.val, by omega⟩‖) +
            ‖p (⟨iv + d, hlt⟩ : Fin n).succ - p (⟨iv + d, hlt⟩ : Fin n).castSucc‖ := by
      let f : ℕ → ℝ := fun k ↦
        if hk : iv + k + 1 < n + 1 then
          ‖p ⟨iv + k + 1, hk⟩ - p ⟨iv + k, by omega⟩‖
        else 0
      have h1 :
          (∑ k : Fin (iv + (d + 1) - iv),
              ‖p ⟨iv + k.val + 1, by omega⟩ - p ⟨iv + k.val, by omega⟩‖) =
            ∑ k ∈ Finset.range (d + 1), f k := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_equiv (finCongr hsub) (by simp) fun k _ ↦ ?_
        simp only [f, finCongr_apply, Fin.val_cast,
          dite_eq_left (show iv + k.val + 1 < n + 1 by omega)]
      have h2 :
          (∑ k : Fin (iv + d - iv),
              ‖p ⟨iv + k.val + 1, by omega⟩ - p ⟨iv + k.val, by omega⟩‖) =
            ∑ k ∈ Finset.range d, f k := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_equiv (finCongr hsub') (by simp) fun k _ ↦ ?_
        simp only [f, finCongr_apply, Fin.val_cast,
          dite_eq_left (show iv + k.val + 1 < n + 1 by omega)]
      rw [h1, h2, Finset.sum_range_succ]
      congr 1
      simp only [f, dite_eq_left (show iv + d + 1 < n + 1 by omega)]
      rfl
    change cumArcLength p ⟨iv, hiv⟩ +
        (∑ k : Fin (iv + d - iv),
            ‖p ⟨iv + k.val + 1, by omega⟩ - p ⟨iv + k.val, by omega⟩‖) +
        ‖p (⟨iv + d, hlt⟩ : Fin n).succ - p ⟨iv + d, _⟩‖ =
      cumArcLength p ⟨iv, hiv⟩ +
        ∑ k : Fin (iv + (d + 1) - iv),
          ‖p ⟨iv + k.val + 1, by omega⟩ - p ⟨iv + k.val, by omega⟩‖
    rw [hcast, hsum, add_assoc]

/-- Cumulative arc length is monotone nondecreasing in the vertex index. -/
theorem cumArcLength_mono {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    Monotone (cumArcLength p) := by
  intro i j hij
  rw [cumArcLength_add_of_le p hij]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- Cumulative arc length is nonnegative at every vertex. -/
lemma cumArcLength_nonneg {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (i : Fin (n + 1)) : 0 ≤ cumArcLength p i := by
  simpa using cumArcLength_mono p (Fin.zero_le i)

/-- Total arc length of any polyline is nonnegative. -/
lemma totalArcLength_nonneg {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ totalArcLength p :=
  cumArcLength_nonneg p (Fin.last n)

/-- Cumulative arc length at every vertex is bounded above by the total arc length. -/
lemma cumArcLength_le_totalArcLength {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (i : Fin (n + 1)) : cumArcLength p i ≤ totalArcLength p :=
  cumArcLength_mono p (Fin.le_last i)

/-- Chord-length lower bound: the Euclidean distance between two vertices does not exceed the
elapsed polyline arc length between them. -/
theorem dist_le_cumArcLength_sub {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    {i j : Fin (n + 1)} (hij : i ≤ j) :
    dist (p i) (p j) ≤ cumArcLength p j - cumArcLength p i := by
  rcases j with ⟨jv, hjv⟩
  rcases i with ⟨iv, hiv⟩
  have hle : iv ≤ jv := hij
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle hij
  induction d with
  | zero =>
    simp
  | succ d ih =>
    have hlt : iv + d < n := by omega
    have hstep := cumArcLength_succ p ⟨iv + d, hlt⟩
    have hsucc : (⟨iv + (d + 1), hjv⟩ : Fin (n + 1)) = (⟨iv + d, hlt⟩ : Fin n).succ := by
      ext; simp [Nat.add_assoc]
    have hcast : (⟨iv + d, by omega⟩ : Fin (n + 1)) = (⟨iv + d, hlt⟩ : Fin n).castSucc := by
      ext; rfl
    have htri := dist_triangle (p ⟨iv, hiv⟩) (p ((⟨iv + d, hlt⟩ : Fin n).castSucc))
      (p ((⟨iv + d, hlt⟩ : Fin n).succ))
    have hseg : dist (p ((⟨iv + d, hlt⟩ : Fin n).castSucc)) (p ((⟨iv + d, hlt⟩ : Fin n).succ)) =
        ‖p (⟨iv + d, hlt⟩ : Fin n).succ - p (⟨iv + d, hlt⟩ : Fin n).castSucc‖ := by
      rw [dist_comm, dist_eq_norm]
    have ih' : dist (p ⟨iv, hiv⟩) (p ((⟨iv + d, hlt⟩ : Fin n).castSucc)) ≤
        cumArcLength p ((⟨iv + d, hlt⟩ : Fin n).castSucc) - cumArcLength p ⟨iv, hiv⟩ := by
      rw [← hcast]
      exact ih (by omega)
    rw [hsucc, hstep]
    linarith

/-- If consecutive polyline vertices are distinct, cumulative arc length is strictly increasing. -/
theorem cumArcLength_strictMono_of_adj_ne {n : ℕ}
    (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (hne : ∀ i : Fin n, p i.succ ≠ p i.castSucc) :
    StrictMono (cumArcLength p) := by
  intro i j hij
  have hlt_i : i.val < n := by omega
  have hle : (⟨i.val, hlt_i⟩ : Fin n).succ ≤ j := by
    change i.val + 1 ≤ j.val
    exact hij
  have hcast : (⟨i.val, hlt_i⟩ : Fin n).castSucc = i := by ext; rfl
  have hpos : 0 < ‖p (⟨i.val, hlt_i⟩ : Fin n).succ - p i‖ := by
    have hne_seg := hne ⟨i.val, hlt_i⟩
    rw [hcast] at hne_seg
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hne_seg)
  have hmono := cumArcLength_mono p hle
  have hstep := cumArcLength_succ p ⟨i.val, hlt_i⟩
  rw [hcast] at hstep
  linarith

/-- Maximum segment length of a polyline (`0` if $n = 0$). -/
noncomputable def maxSegLen {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if h : 0 < n then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩)
      fun i : Fin n ↦ ‖p i.succ - p i.castSucc‖
  else 0

/-- Definitional unfolding of `maxSegLen`. -/
lemma maxSegLen_def {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    maxSegLen p =
      if h : 0 < n then
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩)
          fun i : Fin n ↦ ‖p i.succ - p i.castSucc‖
      else 0 := rfl

/-- `maxSegLen` is nonnegative. -/
lemma maxSegLen_nonneg {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ maxSegLen p := by
  rw [maxSegLen_def]
  split_ifs with h
  · exact le_trans (norm_nonneg _)
      (Finset.le_sup' (f := fun i : Fin n ↦ ‖p i.succ - p i.castSucc‖)
        (Finset.mem_univ (⟨0, h⟩ : Fin n)))
  · exact le_rfl

/-- Every polyline segment length is bounded above by `maxSegLen p`. -/
lemma norm_seg_le_maxSegLen {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (i : Fin n) :
    ‖p i.succ - p i.castSucc‖ ≤ maxSegLen p := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  rw [maxSegLen_def, dite_eq_left hn]
  exact Finset.le_sup' (f := fun j : Fin n ↦ ‖p j.succ - p j.castSucc‖) (Finset.mem_univ i)

/-- Every parameter $s \in [0, L)$ lies inside a half-open segment interval $[s_i, s_{i+1})$. -/
lemma exists_seg_of_mem_Ico {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    {s : ℝ} (hs0 : 0 ≤ s) (hsL : s < totalArcLength p) :
    ∃ i : Fin n, cumArcLength p i.castSucc ≤ s ∧ s < cumArcLength p i.succ := by
  classical
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun j ↦ cumArcLength p j ≤ s
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa⟩⟩
  let m : Fin (n + 1) := S.max' hS
  have hm_mem : m ∈ S := Finset.max'_mem S hS
  have hm_le : cumArcLength p m ≤ s := (Finset.mem_filter.mp hm_mem).2
  have hm_lt : m.val < n := by
    by_contra hge
    have hm_last : m = Fin.last n := by
      ext
      simp only [Fin.val_last]
      have := m.isLt
      omega
    rw [hm_last, cumArcLength_last] at hm_le
    linarith
  refine ⟨⟨m.val, hm_lt⟩, ?_, ?_⟩
  · simpa using hm_le
  · by_contra hnot
    push Not at hnot
    have hsucc_mem : (⟨m.val, hm_lt⟩ : Fin n).succ ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
    have hle := Finset.le_max' S _ hsucc_mem
    change m.val + 1 ≤ m.val at hle
    omega

/-- Arc-length parameterization $\gamma_p(s)$ of a 2D polyline
`p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)`. For $s \in [0, L)$ it linearly interpolates on
the active segment $[s_i, s_{i+1})$ containing $s$; for $s \ge L$ it returns the terminal vertex
$\mathbf{p}_n$; and for $s < 0$ it returns $\mathbf{p}_0$. -/
noncomputable def arcLengthParam {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (s : ℝ) : EuclideanSpace ℝ (Fin 2) := by
  classical
  exact
    if h : 0 ≤ s ∧ s < totalArcLength p then
      let i := (exists_seg_of_mem_Ico p h.1 h.2).choose
      p i.castSucc +
        ((s - cumArcLength p i.castSucc) /
          (cumArcLength p i.succ - cumArcLength p i.castSucc)) • (p i.succ - p i.castSucc)
    else if totalArcLength p ≤ s then
      p (Fin.last n)
    else
      p 0

/-- Piecewise-linear interpolation along segment $i$ at arc-length parameter $s$. -/
private noncomputable def segInterp {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (i : Fin n) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  p i.castSucc +
    ((s - cumArcLength p i.castSucc) /
      (cumArcLength p i.succ - cumArcLength p i.castSucc)) • (p i.succ - p i.castSucc)

private lemma segInterp_eq_of_mem_Icc {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    {i j : Fin n} {s : ℝ}
    (hi : cumArcLength p i.castSucc ≤ s ∧ s ≤ cumArcLength p i.succ)
    (hj : cumArcLength p j.castSucc ≤ s ∧ s ≤ cumArcLength p j.succ) :
    segInterp p i s = segInterp p j s := by
  have hzero_seg : ∀ (k : Fin n), cumArcLength p k.succ = cumArcLength p k.castSucc →
      p k.succ = p k.castSucc := fun k hk ↦ by
    have hstep := cumArcLength_succ p k
    have hn0 : ‖p k.succ - p k.castSucc‖ = 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp hn0)
  have hconst_between : ∀ {a b : Fin (n + 1)}, a ≤ b →
      cumArcLength p a = cumArcLength p b → p a = p b := fun {a b} hab heq ↦ by
    have hdist := dist_le_cumArcLength_sub p hab
    rw [heq, sub_self] at hdist
    exact dist_eq_zero.mp (le_antisymm hdist dist_nonneg)
  have hat_left : ∀ (k : Fin n), s = cumArcLength p k.castSucc → segInterp p k s = p k.castSucc :=
    fun k hk ↦ by simp [segInterp, hk]
  have hat_right : ∀ (k : Fin n), s = cumArcLength p k.succ → segInterp p k s = p k.succ :=
    fun k hk ↦ by
      dsimp only [segInterp]
      by_cases hden : cumArcLength p k.succ - cumArcLength p k.castSucc = 0
      · have heq : cumArcLength p k.succ = cumArcLength p k.castSucc := sub_eq_zero.mp hden
        have hp : p k.succ = p k.castSucc := hzero_seg k heq
        rw [hden, div_zero, zero_smul, add_zero, hp]
      · rw [hk, div_self hden, one_smul, add_sub_cancel]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hle : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val
      exact hij
    have hmono := cumArcLength_mono p hle
    have hs1 : s = cumArcLength p i.succ := le_antisymm hi.2 (by linarith)
    have hs2 : s = cumArcLength p j.castSucc := le_antisymm (by linarith) hj.1
    rw [hat_right i hs1, hat_left j hs2]
    exact hconst_between hle (hs1.symm.trans hs2)
  · rfl
  · have hle : j.succ ≤ i.castSucc := by
      change j.val + 1 ≤ i.val
      exact hji
    have hmono := cumArcLength_mono p hle
    have hs1 : s = cumArcLength p j.succ := le_antisymm hj.2 (by linarith)
    have hs2 : s = cumArcLength p i.castSucc := le_antisymm (by linarith) hi.1
    rw [hat_left i hs2, hat_right j hs1]
    exact (hconst_between hle (hs1.symm.trans hs2)).symm

/-- On any segment $[s_i, s_{i+1}]$ containing $s$, `arcLengthParam p s` agrees with the linear
interpolation formula on that segment. -/
theorem arcLengthParam_eq_seg_interp {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (i : Fin n) {s : ℝ}
    (hs1 : cumArcLength p i.castSucc ≤ s) (hs2 : s ≤ cumArcLength p i.succ) :
    arcLengthParam p s =
      p i.castSucc +
        ((s - cumArcLength p i.castSucc) /
          (cumArcLength p i.succ - cumArcLength p i.castSucc)) • (p i.succ - p i.castSucc) := by
  classical
  have hs0 : 0 ≤ s := (cumArcLength_nonneg p i.castSucc).trans hs1
  have hsL : s ≤ totalArcLength p := hs2.trans (cumArcLength_le_totalArcLength p i.succ)
  by_cases hlt : s < totalArcLength p
  · have hcond : 0 ≤ s ∧ s < totalArcLength p := ⟨hs0, hlt⟩
    rw [arcLengthParam, dite_eq_left hcond]
    have hspec := (exists_seg_of_mem_Ico p hcond.1 hcond.2).choose_spec
    exact segInterp_eq_of_mem_Icc p ⟨hspec.1, hspec.2.le⟩ ⟨hs1, hs2⟩
  · have hs_eq : s = totalArcLength p := le_antisymm hsL (not_lt.mp hlt)
    have hcond : ¬ (0 ≤ s ∧ s < totalArcLength p) := fun hc ↦ hlt hc.2
    rw [arcLengthParam, dite_eq_right hcond, ite_eq_left hs_eq.ge]
    have hsi_eq : cumArcLength p i.succ = totalArcLength p :=
      le_antisymm (cumArcLength_le_totalArcLength p i.succ) (hs_eq ▸ hs2)
    have hp_last : p i.succ = p (Fin.last n) := by
      have hdist := dist_le_cumArcLength_sub p (Fin.le_last i.succ)
      rw [cumArcLength_last, hsi_eq, sub_self] at hdist
      exact dist_eq_zero.mp (le_antisymm hdist dist_nonneg)
    have hs_eq' : s = cumArcLength p i.succ := hs_eq.trans hsi_eq.symm
    by_cases hden : cumArcLength p i.succ - cumArcLength p i.castSucc = 0
    · have heq : cumArcLength p i.succ = cumArcLength p i.castSucc := sub_eq_zero.mp hden
      have hstep := cumArcLength_succ p i
      have hp_eq : p i.succ = p i.castSucc :=
        sub_eq_zero.mp (norm_eq_zero.mp (by linarith))
      rw [hden, div_zero, zero_smul, add_zero, ← hp_eq, hp_last]
    · rw [hs_eq', div_self hden, one_smul, add_sub_cancel, hp_last]

/-- At each vertex arc-length parameter $s_i$, `arcLengthParam` recovers vertex $\mathbf{p}_i$. -/
@[simp, grind =]
theorem arcLengthParam_cumArcLength {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (i : Fin (n + 1)) :
    arcLengthParam p (cumArcLength p i) = p i := by
  by_cases hi : i.val < n
  · let j : Fin n := ⟨i.val, hi⟩
    have hj : j.castSucc = i := by ext; rfl
    have hle : cumArcLength p j.castSucc ≤ cumArcLength p j.succ :=
      cumArcLength_mono p (by change j.val ≤ j.val + 1; omega)
    rw [← hj, arcLengthParam_eq_seg_interp p j le_rfl hle]
    simp
  · have hi_last : i = Fin.last n := by
      ext
      simp only [Fin.val_last]
      have := i.isLt
      omega
    rw [hi_last, cumArcLength_last]
    classical
    rw [arcLengthParam, dite_eq_right (fun h ↦ lt_irrefl _ h.2), ite_eq_left le_rfl]

/-- At $s = 0$, `arcLengthParam` equals the initial vertex $\mathbf{p}_0$ (whenever $L = 0$, all
vertices coincide so $\mathbf{p}_0 = \mathbf{p}_n$). -/
@[simp, grind =]
theorem arcLengthParam_zero {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    arcLengthParam p 0 = p 0 := by
  simpa using arcLengthParam_cumArcLength p 0

/-- At $s = L$, `arcLengthParam` equals the terminal vertex $\mathbf{p}_n$. -/
@[simp, grind =]
theorem arcLengthParam_totalArcLength {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    arcLengthParam p (totalArcLength p) = p (Fin.last n) := by
  simpa using arcLengthParam_cumArcLength p (Fin.last n)

/-- Every point `arcLengthParam p s` with $s \in [0, L]$ lies on some segment
$[\mathbf{p}_i, \mathbf{p}_{i+1}]$ (for $n \ge 1$) or equals $\mathbf{p}_0$ (for $n = 0$). -/
theorem arcLengthParam_mem_segment {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    {s : ℝ} (hs : s ∈ Set.Icc 0 (totalArcLength p)) :
    (n = 0 ∧ arcLengthParam p s = p 0) ∨
      ∃ i : Fin n, arcLengthParam p s ∈ segment ℝ (p i.castSucc) (p i.succ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · left
    refine ⟨rfl, ?_⟩
    have hL : totalArcLength p = 0 := by simp [totalArcLength_def, cumArcLength_def]
    have hs0 : s = 0 := le_antisymm (hL ▸ hs.2) hs.1
    rw [hs0, arcLengthParam_zero]
  · right
    by_cases hlt : s < totalArcLength p
    · obtain ⟨i, hi1, hi2⟩ := exists_seg_of_mem_Ico p hs.1 hlt
      refine ⟨i, ?_⟩
      rw [arcLengthParam_eq_seg_interp p i hi1 hi2.le, segment_eq_image']
      have hden : 0 < cumArcLength p i.succ - cumArcLength p i.castSucc := by linarith
      exact ⟨(s - cumArcLength p i.castSucc) /
          (cumArcLength p i.succ - cumArcLength p i.castSucc),
        ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩, rfl⟩
    · have hsL : s = totalArcLength p := le_antisymm hs.2 (not_lt.mp hlt)
      refine ⟨⟨n - 1, by omega⟩, ?_⟩
      rw [hsL, arcLengthParam_totalArcLength]
      have hsucc : (⟨n - 1, by omega⟩ : Fin n).succ = Fin.last n := by ext; simp; omega
      rw [← hsucc]
      exact right_mem_segment ℝ _ _

private lemma norm_segInterp_sub_le {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (i : Fin n) {s t : ℝ}
    (hs1 : cumArcLength p i.castSucc ≤ s) (hs2 : s ≤ cumArcLength p i.succ)
    (ht1 : cumArcLength p i.castSucc ≤ t) (ht2 : t ≤ cumArcLength p i.succ) :
    ‖arcLengthParam p s - arcLengthParam p t‖ ≤ |s - t| := by
  rw [arcLengthParam_eq_seg_interp p i hs1 hs2, arcLengthParam_eq_seg_interp p i ht1 ht2]
  have hstep := cumArcLength_succ p i
  have hden_eq : cumArcLength p i.succ - cumArcLength p i.castSucc =
      ‖p i.succ - p i.castSucc‖ := by linarith
  by_cases hden : ‖p i.succ - p i.castSucc‖ = 0
  · have hp : p i.succ = p i.castSucc := sub_eq_zero.mp (norm_eq_zero.mp hden)
    simp [hp]
  · have hdiff :
        (p i.castSucc +
            ((s - cumArcLength p i.castSucc) /
              (cumArcLength p i.succ - cumArcLength p i.castSucc)) •
                (p i.succ - p i.castSucc)) -
          (p i.castSucc +
            ((t - cumArcLength p i.castSucc) /
              (cumArcLength p i.succ - cumArcLength p i.castSucc)) •
                (p i.succ - p i.castSucc)) =
        ((s - t) / ‖p i.succ - p i.castSucc‖) • (p i.succ - p i.castSucc) := by
      rw [hden_eq, add_sub_add_left_eq_sub, ← sub_smul]
      congr 1
      field_simp [hden]
      ring
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (norm_nonneg _),
      div_mul_cancel₀ _ hden]

/-- The arc-length parameterization is $1$-Lipschitz on $[0, L]$:
$\|\gamma_p(s) - \gamma_p(t)\| \le |s - t|$. -/
theorem norm_arcLengthParam_sub_le {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    {s t : ℝ} (hs : s ∈ Set.Icc 0 (totalArcLength p))
    (ht : t ∈ Set.Icc 0 (totalArcLength p)) :
    ‖arcLengthParam p s - arcLengthParam p t‖ ≤ |s - t| := by
  have hordered : ∀ {a b : ℝ}, a ∈ Set.Icc 0 (totalArcLength p) →
      b ∈ Set.Icc 0 (totalArcLength p) → a ≤ b →
      ‖arcLengthParam p a - arcLengthParam p b‖ ≤ b - a := by
    intro a b ha hb hab
    by_cases hbe : b = totalArcLength p ∧ a = totalArcLength p
    · rw [hbe.1, hbe.2, sub_self, norm_zero, sub_self]
    by_cases hab_eq : a = b
    · rw [hab_eq, sub_self, norm_zero, sub_self]
    have hab_lt : a < b := lt_of_le_of_ne hab hab_eq
    have ha_lt : a < totalArcLength p := lt_of_lt_of_le hab_lt hb.2
    obtain ⟨i, hi1, hi2⟩ := exists_seg_of_mem_Ico p ha.1 ha_lt
    by_cases hb_in : b ≤ cumArcLength p i.succ
    · have hseg := norm_segInterp_sub_le p i hi1 hi2.le (hi1.trans hab) hb_in
      rwa [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub] at hseg
    · push Not at hb_in
      by_cases hb_lt : b < totalArcLength p
      · obtain ⟨j, hj1, hj2⟩ := exists_seg_of_mem_Ico p hb.1 hb_lt
        have hij : i.succ ≤ j.castSucc := by
          by_contra hnot
          push Not at hnot
          have hnot' : j.val < i.val + 1 := hnot
          have hji : j.val ≤ i.val := by omega
          have hmono : cumArcLength p j.succ ≤ cumArcLength p i.succ :=
            cumArcLength_mono p (by change j.val + 1 ≤ i.val + 1; omega)
          linarith
        have h1 : ‖arcLengthParam p a - p i.succ‖ ≤ cumArcLength p i.succ - a := by
          have h := norm_segInterp_sub_le p i hi1 hi2.le
            (cumArcLength_mono p (by change i.val ≤ i.val + 1; omega)) le_rfl
          rw [arcLengthParam_cumArcLength, abs_of_nonpos (by linarith), neg_sub] at h
          exact h
        have h2 : ‖p i.succ - p j.castSucc‖ ≤
            cumArcLength p j.castSucc - cumArcLength p i.succ := by
          rw [← dist_eq_norm]
          exact dist_le_cumArcLength_sub p hij
        have h3 : ‖p j.castSucc - arcLengthParam p b‖ ≤ b - cumArcLength p j.castSucc := by
          have h := norm_segInterp_sub_le p j le_rfl
            (cumArcLength_mono p (by change j.val ≤ j.val + 1; omega)) hj1 hj2.le
          rw [arcLengthParam_cumArcLength, abs_of_nonpos (by linarith), neg_sub] at h
          exact h
        have htri : ‖arcLengthParam p a - arcLengthParam p b‖ ≤
            ‖arcLengthParam p a - p i.succ‖ + ‖p i.succ - p j.castSucc‖ +
              ‖p j.castSucc - arcLengthParam p b‖ := by
          calc
            ‖arcLengthParam p a - arcLengthParam p b‖
                = ‖(arcLengthParam p a - p i.succ) + (p i.succ - p j.castSucc) +
                    (p j.castSucc - arcLengthParam p b)‖ := by abel_nf
            _ ≤ ‖(arcLengthParam p a - p i.succ) + (p i.succ - p j.castSucc)‖ +
                  ‖p j.castSucc - arcLengthParam p b‖ := norm_add_le _ _
            _ ≤ ‖arcLengthParam p a - p i.succ‖ + ‖p i.succ - p j.castSucc‖ +
                  ‖p j.castSucc - arcLengthParam p b‖ := by
              gcongr
              exact norm_add_le _ _
        linarith
      · have hbL : b = totalArcLength p := le_antisymm hb.2 (not_lt.mp hb_lt)
        have h1 : ‖arcLengthParam p a - p i.succ‖ ≤ cumArcLength p i.succ - a := by
          have h := norm_segInterp_sub_le p i hi1 hi2.le
            (cumArcLength_mono p (by change i.val ≤ i.val + 1; omega)) le_rfl
          rw [arcLengthParam_cumArcLength, abs_of_nonpos (by linarith), neg_sub] at h
          exact h
        have h2 : ‖p i.succ - p (Fin.last n)‖ ≤ totalArcLength p - cumArcLength p i.succ := by
          rw [← dist_eq_norm, ← cumArcLength_last]
          exact dist_le_cumArcLength_sub p (Fin.le_last i.succ)
        rw [hbL, arcLengthParam_totalArcLength]
        have htri : ‖arcLengthParam p a - p (Fin.last n)‖ ≤
            ‖arcLengthParam p a - p i.succ‖ + ‖p i.succ - p (Fin.last n)‖ := by
          calc
            ‖arcLengthParam p a - p (Fin.last n)‖
                = ‖(arcLengthParam p a - p i.succ) + (p i.succ - p (Fin.last n))‖ := by abel_nf
            _ ≤ ‖arcLengthParam p a - p i.succ‖ + ‖p i.succ - p (Fin.last n)‖ := norm_add_le _ _
        linarith
  rcases le_total s t with hst | hts
  · rw [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
    exact hordered hs ht hst
  · rw [abs_of_nonneg (sub_nonneg.mpr hts), norm_sub_rev]
    exact hordered ht hs hts

/-- Uniform arc-length resampling interval $\Delta s = L / (N_{\mathrm{ear}} - 1)$. -/
noncomputable def earStep (L : ℝ) (N_ear : ℕ) : ℝ :=
  L / ((N_ear : ℝ) - 1)

/-- Definitional unfolding of `earStep`. -/
lemma earStep_def (L : ℝ) (N_ear : ℕ) :
    earStep L N_ear = L / ((N_ear : ℝ) - 1) := rfl

/-- For $N_{\mathrm{ear}} = m + 2$, the uniform arc-length interval simplifies to
$L / (m + 1)$. -/
@[simp, grind =]
lemma earStep_add_two (L : ℝ) (m : ℕ) :
    earStep L (m + 2) = L / ((m : ℝ) + 1) := by
  rw [earStep_def]
  push_cast
  ring

/-- Equal Arc-Length Resampling (EAR) producing $m + 2$ uniformly spaced points along the
polyline `p`, indexed by $k \in \mathrm{Fin}\,(m + 2)$ at arc lengths
$k \cdot L / (m + 1)$. -/
noncomputable def earResample {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (m : ℕ)
    (k : Fin (m + 2)) : EuclideanSpace ℝ (Fin 2) :=
  arcLengthParam p ((k.val : ℝ) * (totalArcLength p / (m + 1 : ℝ)))

/-- Definitional unfolding of `earResample`. -/
lemma earResample_def {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (m : ℕ)
    (k : Fin (m + 2)) :
    earResample p m k = arcLengthParam p ((k.val : ℝ) * (totalArcLength p / (m + 1 : ℝ))) := rfl

/-- The first EAR resampled point coincides with the initial vertex $\mathbf{p}_0$. -/
@[simp, grind =]
theorem earResample_zero {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (m : ℕ) :
    earResample p m 0 = p 0 := by
  simp [earResample_def]

/-- The final EAR resampled point coincides with the terminal vertex $\mathbf{p}_n$. -/
@[simp, grind =]
theorem earResample_last {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (m : ℕ) :
    earResample p m (Fin.last (m + 1)) = p (Fin.last n) := by
  rw [earResample_def, Fin.val_last]
  have hm : (m + 1 : ℝ) ≠ 0 := by positivity
  have heq : (((m + 1 : ℕ) : ℝ) * (totalArcLength p / ((m : ℝ) + 1))) = totalArcLength p := by
    push_cast
    exact mul_div_cancel₀ _ hm
  rw [heq, arcLengthParam_totalArcLength]

private lemma earSampleParam_mem_Icc {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (m : ℕ) (k : Fin (m + 2)) :
    (k.val : ℝ) * (totalArcLength p / (m + 1 : ℝ)) ∈ Set.Icc 0 (totalArcLength p) := by
  have hL : 0 ≤ totalArcLength p := totalArcLength_nonneg p
  have hm : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (div_nonneg hL hm.le), ?_⟩
  have hk : (k.val : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  calc
    (k.val : ℝ) * (totalArcLength p / (m + 1 : ℝ))
        ≤ (m + 1 : ℝ) * (totalArcLength p / (m + 1 : ℝ)) :=
      mul_le_mul_of_nonneg_right hk (div_nonneg hL hm.le)
    _ = totalArcLength p := mul_div_cancel₀ _ hm.ne'

/-- Adjacent EAR resampled points have Euclidean chord length at most $\Delta s = L / (m + 1)$. -/
theorem norm_earResample_succ_sub_le {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (m : ℕ) (k : Fin (m + 1)) :
    ‖earResample p m k.succ - earResample p m k.castSucc‖ ≤
      totalArcLength p / (m + 1 : ℝ) := by
  rw [earResample_def, earResample_def]
  have hlip := norm_arcLengthParam_sub_le p
    (earSampleParam_mem_Icc p m k.succ) (earSampleParam_mem_Icc p m k.castSucc)
  have hdiff :
      ((k.succ.val : ℝ) * (totalArcLength p / (m + 1 : ℝ)) -
        (k.castSucc.val : ℝ) * (totalArcLength p / (m + 1 : ℝ))) =
        totalArcLength p / (m + 1 : ℝ) := by
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  rw [hdiff, abs_of_nonneg (div_nonneg (totalArcLength_nonneg p) (by positivity))] at hlip
  exact hlip

/-- Total arc-length contraction: the EAR resampled polyline never exceeds the total arc length
of the original polyline. -/
theorem totalArcLength_earResample_le {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (m : ℕ) :
    totalArcLength (earResample p m) ≤ totalArcLength p := by
  have hbound : ∀ i : Fin (m + 2),
      cumArcLength (earResample p m) i ≤
        (i.val : ℝ) * (totalArcLength p / (m + 1 : ℝ)) := by
    intro i
    refine Fin.induction ?_ ?_ i
    · simp
    · intro k ih
      rw [cumArcLength_succ]
      have hstep := norm_earResample_succ_sub_le p m k
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one] at ih ⊢
      linarith
  have hlast := hbound (Fin.last (m + 1))
  rw [cumArcLength_last, Fin.val_last] at hlast
  have hm : (m + 1 : ℝ) ≠ 0 := by positivity
  have hmul : (((m + 1 : ℕ) : ℝ) * (totalArcLength p / (m + 1 : ℝ))) = totalArcLength p := by
    push_cast
    exact mul_div_cancel₀ _ hm
  linarith

/-- Every point on the interval $[0, L]$ lies within arc-length distance $L / (2(m + 1))$ of
some uniform EAR grid parameter $k \cdot L / (m + 1)$. -/
private lemma exists_earGrid_dist_le (L : ℝ) (hL : 0 ≤ L) (m : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc 0 L) :
    ∃ k : Fin (m + 2), |s - (k.val : ℝ) * (L / (m + 1 : ℝ))| ≤ L / (2 * (m + 1 : ℝ)) := by
  have hm : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · have hs0 : s = 0 := le_antisymm hs.2 hs.1
    refine ⟨0, ?_⟩
    simp [hs0]
  · set Δ : ℝ := L / (m + 1 : ℝ)
    have hΔ : 0 < Δ := div_pos hL_pos hm
    have hmul : (m + 1 : ℝ) * Δ = L := mul_div_cancel₀ L hm.ne'
    let q : ℕ := Nat.floor (s / Δ)
    have hq_le_real : (q : ℝ) ≤ s / Δ := Nat.floor_le (div_nonneg hs.1 hΔ.le)
    have hs_lt_succ : s / Δ < (q : ℝ) + 1 := Nat.lt_floor_add_one (s / Δ)
    have hq_le_m1 : q ≤ m + 1 := by
      have hdiv : s / Δ ≤ (m + 1 : ℝ) := by
        rw [div_le_iff₀ hΔ, hmul]
        exact hs.2
      exact_mod_cast hq_le_real.trans hdiv
    have hΔ2 : Δ / 2 = L / (2 * (m + 1 : ℝ)) := by
      change (L / (m + 1 : ℝ)) / 2 = L / (2 * (m + 1 : ℝ))
      rw [div_div, mul_comm]
    by_cases hq_eq : q = m + 1
    · refine ⟨Fin.last (m + 1), ?_⟩
      have hL_le_s : L ≤ s := by
        have := (le_div_iff₀ hΔ).mp (hq_eq ▸ hq_le_real)
        push_cast at this
        linarith
      have hsL : s = L := le_antisymm hs.2 hL_le_s
      rw [Fin.val_last, hsL]
      push_cast
      rw [hmul, sub_self, abs_zero]
      exact div_nonneg hL (by positivity)
    · have hq_lt : q < m + 1 := lt_of_le_of_ne hq_le_m1 hq_eq
      have hlo : (q : ℝ) * Δ ≤ s := (le_div_iff₀ hΔ).mp hq_le_real
      have hhi : s < ((q : ℝ) + 1) * Δ := (div_lt_iff₀ hΔ).mp hs_lt_succ
      by_cases hmid : s - (q : ℝ) * Δ ≤ Δ / 2
      · refine ⟨⟨q, by omega⟩, ?_⟩
        rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
        linarith
      · refine ⟨⟨q + 1, by omega⟩, ?_⟩
        have hle' : s ≤ ((q + 1 : ℕ) : ℝ) * Δ := by push_cast; linarith
        rw [abs_of_nonpos (sub_nonpos.mpr hle'), neg_sub]
        push_cast
        linarith

/-- Hausdorff approximation bound between the EAR resampled point set and the continuous
polyline curve: the Hausdorff distance is at most $\frac{L}{2(m + 1)} = \frac{\Delta s}{2}$. -/
theorem hausdorffDist_earResample_curve_le {n : ℕ}
    (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (m : ℕ) :
    Metric.hausdorffDist (Set.range (earResample p m))
      (arcLengthParam p '' Set.Icc 0 (totalArcLength p)) ≤
      totalArcLength p / (2 * (m + 1 : ℝ)) := by
  have hr : 0 ≤ totalArcLength p / (2 * (m + 1 : ℝ)) :=
    div_nonneg (totalArcLength_nonneg p) (by positivity)
  refine Metric.hausdorffDist_le_of_mem_dist hr ?_ ?_
  · rintro _ ⟨k, rfl⟩
    refine ⟨earResample p m k,
      ⟨(k.val : ℝ) * (totalArcLength p / (m + 1 : ℝ)), earSampleParam_mem_Icc p m k, rfl⟩, ?_⟩
    simpa using hr
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨k, hk⟩ := exists_earGrid_dist_le (totalArcLength p) (totalArcLength_nonneg p) m hs
    refine ⟨earResample p m k, ⟨k, rfl⟩, ?_⟩
    rw [dist_eq_norm, earResample_def]
    exact (norm_arcLengthParam_sub_le p hs (earSampleParam_mem_Icc p m k)).trans hk

/-- Every point on the continuous polyline curve lies within distance `maxSegLen p / 2` of some
original polyline vertex. -/
private lemma exists_vertex_dist_le_half_maxSegLen {n : ℕ}
    (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) {s : ℝ}
    (hs : s ∈ Set.Icc 0 (totalArcLength p)) :
    ∃ i : Fin (n + 1), dist (arcLengthParam p s) (p i) ≤ maxSegLen p / 2 := by
  rcases arcLengthParam_mem_segment p hs with ⟨rfl, h0⟩ | ⟨j, hj⟩
  · exact ⟨0, by rw [h0, dist_self]; exact div_nonneg (maxSegLen_nonneg p) (by norm_num)⟩
  · rw [segment_eq_image'] at hj
    rcases hj with ⟨t, ⟨ht0, ht1⟩, hpt⟩
    have hseg := norm_seg_le_maxSegLen p j
    by_cases ht : t ≤ 1 / 2
    · refine ⟨j.castSucc, ?_⟩
      rw [← hpt, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht0]
      nlinarith [norm_nonneg (p j.succ - p j.castSucc)]
    · refine ⟨j.succ, ?_⟩
      rw [← hpt, dist_eq_norm]
      have hdiff : p j.castSucc + t • (p j.succ - p j.castSucc) - p j.succ =
          (t - 1) • (p j.succ - p j.castSucc) := by
        rw [sub_smul, one_smul]
        abel
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ht1), neg_sub]
      nlinarith [norm_nonneg (p j.succ - p j.castSucc)]

/-- Hausdorff distance bound between the EAR resampled vertex set and the original polyline vertex
set: $\mathrm{d}_H(\tilde{\mathcal{P}}, \mathcal{P}) \le
\max\!\left(\frac{\max_i \|\mathbf{p}_{i+1} - \mathbf{p}_i\|}{2},\;
\frac{L}{2(m + 1)}\right)$. -/
theorem hausdorffDist_earResample_vertices_le {n : ℕ}
    (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (m : ℕ) :
    Metric.hausdorffDist (Set.range (earResample p m)) (Set.range p) ≤
      max (maxSegLen p / 2) (totalArcLength p / (2 * (m + 1 : ℝ))) := by
  have hr : 0 ≤ max (maxSegLen p / 2) (totalArcLength p / (2 * (m + 1 : ℝ))) :=
    le_trans (div_nonneg (maxSegLen_nonneg p) (by norm_num)) (le_max_left _ _)
  refine Metric.hausdorffDist_le_of_mem_dist hr ?_ ?_
  · rintro _ ⟨k, rfl⟩
    obtain ⟨i, hi⟩ := exists_vertex_dist_le_half_maxSegLen p (earSampleParam_mem_Icc p m k)
    exact ⟨p i, ⟨i, rfl⟩, hi.trans (le_max_left _ _)⟩
  · rintro _ ⟨i, rfl⟩
    have hsi : cumArcLength p i ∈ Set.Icc 0 (totalArcLength p) :=
      ⟨cumArcLength_nonneg p i, cumArcLength_le_totalArcLength p i⟩
    obtain ⟨k, hk⟩ := exists_earGrid_dist_le (totalArcLength p) (totalArcLength_nonneg p) m hsi
    refine ⟨earResample p m k, ⟨k, rfl⟩, ?_⟩
    rw [dist_eq_norm, earResample_def, ← arcLengthParam_cumArcLength p i]
    exact ((norm_arcLengthParam_sub_le p hsi (earSampleParam_mem_Icc p m k)).trans hk).trans
      (le_max_right _ _)

end EqualArcLengthResampling

/-! ### Geometric Deviation and Relative Geometric Accuracy -/

section GeometricDeviation

/-- Geometric shape deviation $\varepsilon_{\mathrm{shape}}(P, Q)$ between two finite planar point
sets, defined as their symmetric Hausdorff distance `Metric.hausdorffDist`. -/
noncomputable def shapeDeviation (P Q : Finset (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  Metric.hausdorffDist (P : Set (EuclideanSpace ℝ (Fin 2))) (Q : Set (EuclideanSpace ℝ (Fin 2)))

/-- Definitional unfolding of `shapeDeviation`. -/
lemma shapeDeviation_def (P Q : Finset (EuclideanSpace ℝ (Fin 2))) :
    shapeDeviation P Q =
      Metric.hausdorffDist (P : Set (EuclideanSpace ℝ (Fin 2)))
        (Q : Set (EuclideanSpace ℝ (Fin 2))) := rfl

private lemma infDist_coe_finset_eq_inf' {x : EuclideanSpace ℝ (Fin 2)}
    {Q : Finset (EuclideanSpace ℝ (Fin 2))} (hQ : Q.Nonempty) :
    Metric.infDist x (Q : Set (EuclideanSpace ℝ (Fin 2))) =
      Q.inf' hQ fun q ↦ ‖x - q‖ := by
  have h1 : (dist x ·) '' (Q : Set (EuclideanSpace ℝ (Fin 2))) =
      (fun q ↦ ‖x - q‖) '' (Q : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext r
    simp [dist_eq_norm]
  rw [Finset.inf'_eq_csInf_image Q hQ (fun q ↦ ‖x - q‖), ← h1]
  exact ((Metric.isGLB_infDist hQ.to_set).csInf_eq (hQ.to_set.image (dist x ·))).symm

/-- Exact minimax formula for the geometric shape deviation between nonempty finite point sets:
$\varepsilon_{\mathrm{shape}}(P, Q) = \max\bigl(\max_{p \in P} \min_{q \in Q} \|p - q\|,\;
\max_{q \in Q} \min_{p \in P} \|q - p\|\bigr)$. -/
theorem shapeDeviation_eq_max_sup_inf {P Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : P.Nonempty) (hQ : Q.Nonempty) :
    shapeDeviation P Q =
      max (P.sup' hP fun p ↦ Q.inf' hQ fun q ↦ ‖p - q‖)
        (Q.sup' hQ fun q ↦ P.inf' hP fun p ↦ ‖q - p‖) := by
  have hfinPQ : Metric.hausdorffEDist (P : Set (EuclideanSpace ℝ (Fin 2)))
      (Q : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hP.to_set hQ.to_set
      P.finite_toSet.isBounded Q.finite_toSet.isBounded
  have hfinQP : Metric.hausdorffEDist (Q : Set (EuclideanSpace ℝ (Fin 2)))
      (P : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hQ.to_set hP.to_set
      Q.finite_toSet.isBounded P.finite_toSet.isBounded
  refine le_antisymm ?_ ?_
  · have ⟨p₀, hp₀⟩ : ∃ p₀, p₀ ∈ P := hP
    have h0 : 0 ≤ Q.inf' hQ fun q ↦ ‖p₀ - q‖ :=
      Finset.le_inf' _ _ fun q _ ↦ norm_nonneg (p₀ - q)
    have hr : 0 ≤ max (P.sup' hP fun p ↦ Q.inf' hQ fun q ↦ ‖p - q‖)
        (Q.sup' hQ fun q ↦ P.inf' hP fun p ↦ ‖q - p‖) :=
      h0.trans ((Finset.le_sup' (f := fun p ↦ Q.inf' hQ fun q ↦ ‖p - q‖) hp₀).trans
        (le_max_left _ _))
    rw [shapeDeviation_def]
    refine Metric.hausdorffDist_le_of_mem_dist hr ?_ ?_
    · intro p hp
      have hp' : p ∈ P := Finset.mem_coe.mp hp
      obtain ⟨q, hq, hmin⟩ := Finset.exists_mem_eq_inf' hQ (fun q ↦ ‖p - q‖)
      refine ⟨q, Finset.mem_coe.mpr hq, ?_⟩
      rw [dist_eq_norm, ← hmin]
      exact (Finset.le_sup' (f := fun p ↦ Q.inf' hQ fun q ↦ ‖p - q‖) hp').trans
        (le_max_left _ _)
    · intro q hq
      have hq' : q ∈ Q := Finset.mem_coe.mp hq
      obtain ⟨p, hp, hmin⟩ := Finset.exists_mem_eq_inf' hP (fun p ↦ ‖q - p‖)
      refine ⟨p, Finset.mem_coe.mpr hp, ?_⟩
      rw [dist_eq_norm, ← hmin]
      exact (Finset.le_sup' (f := fun q ↦ P.inf' hP fun p ↦ ‖q - p‖) hq').trans
        (le_max_right _ _)
  · refine max_le ?_ ?_
    · refine Finset.sup'_le _ _ fun p hp ↦ ?_
      rw [← infDist_coe_finset_eq_inf' hQ, shapeDeviation_def]
      exact Metric.infDist_le_hausdorffDist_of_mem (Finset.mem_coe.mpr hp) hfinPQ
    · refine Finset.sup'_le _ _ fun q hq ↦ ?_
      rw [← infDist_coe_finset_eq_inf' hP, shapeDeviation_def, Metric.hausdorffDist_comm]
      exact Metric.infDist_le_hausdorffDist_of_mem (Finset.mem_coe.mpr hq) hfinQP

/-- `shapeDeviation` is nonnegative. -/
lemma shapeDeviation_nonneg (P Q : Finset (EuclideanSpace ℝ (Fin 2))) :
    0 ≤ shapeDeviation P Q :=
  Metric.hausdorffDist_nonneg

/-- `shapeDeviation` is symmetric. -/
lemma shapeDeviation_symm (P Q : Finset (EuclideanSpace ℝ (Fin 2))) :
    shapeDeviation P Q = shapeDeviation Q P :=
  Metric.hausdorffDist_comm

/-- The geometric shape deviation of a point set from itself vanishes. -/
@[simp, grind =]
lemma shapeDeviation_self (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    shapeDeviation P P = 0 :=
  Metric.hausdorffDist_self_zero

/-- Two nonempty finite point sets have zero geometric shape deviation if and only if they
coincide. -/
theorem shapeDeviation_eq_zero_iff {P Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : P.Nonempty) (hQ : Q.Nonempty) :
    shapeDeviation P Q = 0 ↔ P = Q := by
  have hfin : Metric.hausdorffEDist (P : Set (EuclideanSpace ℝ (Fin 2)))
      (Q : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hP.to_set hQ.to_set
      P.finite_toSet.isBounded Q.finite_toSet.isBounded
  rw [shapeDeviation_def,
    IsClosed.hausdorffDist_zero_iff_eq P.finite_toSet.isClosed Q.finite_toSet.isClosed hfin,
    Finset.coe_inj]

/-- Triangle inequality for geometric shape deviation on nonempty finite point sets. -/
theorem shapeDeviation_triangle {P Q R : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : P.Nonempty) (hQ : Q.Nonempty) :
    shapeDeviation P R ≤ shapeDeviation P Q + shapeDeviation Q R := by
  have hfin : Metric.hausdorffEDist (P : Set (EuclideanSpace ℝ (Fin 2)))
      (Q : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hP.to_set hQ.to_set
      P.finite_toSet.isBounded Q.finite_toSet.isBounded
  exact Metric.hausdorffDist_triangle hfin

/-- Relative geometric accuracy percentage
$\varepsilon_{\mathrm{acc}} = (1 - \varepsilon_{\mathrm{shape}} / L) \times 100$. -/
noncomputable def geomAccuracy (L ε_shape : ℝ) : ℝ :=
  (1 - ε_shape / L) * 100

/-- Definitional unfolding of `geomAccuracy`. -/
lemma geomAccuracy_def (L ε_shape : ℝ) :
    geomAccuracy L ε_shape = (1 - ε_shape / L) * 100 := rfl

/-- Relative geometric accuracy never exceeds $100\%$ whenever $L > 0$ and
$\varepsilon_{\mathrm{shape}} \ge 0$. -/
theorem geomAccuracy_le_hundred {L ε_shape : ℝ} (hL : 0 < L) (hε : 0 ≤ ε_shape) :
    geomAccuracy L ε_shape ≤ 100 := by
  rw [geomAccuracy_def]
  have hdiv : 0 ≤ ε_shape / L := div_nonneg hε hL.le
  linarith

/-- For $L > 0$, relative geometric accuracy equals $100\%$ if and only if the geometric shape
deviation vanishes. -/
theorem geomAccuracy_eq_hundred_iff {L ε_shape : ℝ} (hL : 0 < L) :
    geomAccuracy L ε_shape = 100 ↔ ε_shape = 0 := by
  rw [geomAccuracy_def]
  constructor
  · intro h
    have hdiv : ε_shape / L = 0 := by linarith
    exact (div_eq_zero_iff.mp hdiv).resolve_right hL.ne'
  · intro h
    simp [h]

/-- For fixed positive arc length $L > 0$, relative geometric accuracy is antitone in the
geometric shape deviation. -/
theorem geomAccuracy_antitone_shapeDeviation {L ε₁ ε₂ : ℝ} (hL : 0 < L) (h : ε₁ ≤ ε₂) :
    geomAccuracy L ε₂ ≤ geomAccuracy L ε₁ := by
  rw [geomAccuracy_def, geomAccuracy_def]
  have hdiv : ε₁ / L ≤ ε₂ / L := div_le_div_of_nonneg_right h hL.le
  linarith

/-- Curve-level EAR geometric accuracy guarantee: for any polyline of positive total length $L > 0$
resampled with $m + 2$ uniform points, the relative geometric accuracy against the continuous
polyline curve is at least $\bigl(1 - \frac{1}{2(m + 1)}\bigr) \times 100\%$. -/
theorem geomAccuracy_ear_curve_lower_bound {n : ℕ}
    (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (m : ℕ) (hL : 0 < totalArcLength p) :
    (1 - 1 / (2 * (m + 1 : ℝ))) * 100 ≤
      geomAccuracy (totalArcLength p)
        (Metric.hausdorffDist (Set.range (earResample p m))
          (arcLengthParam p '' Set.Icc 0 (totalArcLength p))) := by
  have hbound := hausdorffDist_earResample_curve_le p m
  have hmono := geomAccuracy_antitone_shapeDeviation hL hbound
  have hsimp :
      geomAccuracy (totalArcLength p) (totalArcLength p / (2 * (m + 1 : ℝ))) =
        (1 - 1 / (2 * (m + 1 : ℝ))) * 100 := by
    rw [geomAccuracy_def]
    have hLne : totalArcLength p ≠ 0 := hL.ne'
    have hmne : (2 * (m + 1 : ℝ)) ≠ 0 := by positivity
    congr 2
    field_simp [hLne, hmne]
  linarith

end GeometricDeviation

/-! ### Concrete Non-Vacuity Witness: L-Shaped Polyline -/

section ConcreteWitness

private lemma norm_toLp2_sub (x₁ y₁ x₂ y₂ : ℝ) :
    ‖(WithLp.toLp 2 ![x₁, y₁] : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![x₂, y₂]‖ =
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs]

/-- Concrete 3-vertex L-shaped polyline $(0, 0) \to (1, 0) \to (1, 1)$ in $\mathbb{R}^2$. -/
noncomputable def lShapedPolyline : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => WithLp.toLp 2 ![0, 0]
  | ⟨1, _⟩ => WithLp.toLp 2 ![1, 0]
  | ⟨2, _⟩ => WithLp.toLp 2 ![1, 1]

@[simp]
lemma lShapedPolyline_zero :
    lShapedPolyline 0 = WithLp.toLp 2 ![0, 0] := rfl

@[simp]
lemma lShapedPolyline_one :
    lShapedPolyline 1 = WithLp.toLp 2 ![1, 0] := rfl

@[simp]
lemma lShapedPolyline_two :
    lShapedPolyline 2 = WithLp.toLp 2 ![1, 1] := rfl

@[simp]
lemma lShapedPolyline_last :
    lShapedPolyline (Fin.last 2) = WithLp.toLp 2 ![1, 1] := rfl

/-- The L-shaped polyline has cumulative arc length $s_1 = 1$ at its corner vertex. -/
lemma lShapedPolyline_cumArcLength_one :
    cumArcLength lShapedPolyline 1 = 1 := by
  have hstep := cumArcLength_succ lShapedPolyline 0
  have h1 : (0 : Fin 2).succ = (1 : Fin 3) := rfl
  have h0 : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
  rw [h1, h0, cumArcLength_zero, zero_add] at hstep
  rw [hstep, lShapedPolyline_one, lShapedPolyline_zero, norm_toLp2_sub]
  norm_num

/-- The L-shaped polyline has total arc length $L = 2$. -/
theorem lShapedPolyline_totalArcLength :
    totalArcLength lShapedPolyline = 2 := by
  rw [totalArcLength_def]
  have hstep := cumArcLength_succ lShapedPolyline 1
  have h2 : (1 : Fin 2).succ = Fin.last 2 := rfl
  have h1 : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
  rw [h2, h1, lShapedPolyline_cumArcLength_one] at hstep
  rw [hstep]
  have hnorm : ‖lShapedPolyline (Fin.last 2) - lShapedPolyline 1‖ = 1 := by
    rw [lShapedPolyline_last, lShapedPolyline_one, norm_toLp2_sub]
    norm_num
  linarith

/-- Witnessing MSA on a binary cell crossing: with corner values $(0, 1, 0, 1)$ and threshold
$c = 1/2$, the cell has case code `10`, the bottom edge is active, and linear edge interpolation
produces $(1/2, 0)$. -/
theorem lShapedPolyline_msa_witness :
    msaCaseCode (1 / 2) 0 1 0 1 = ⟨10, by decide⟩ ∧
      HasIsoCrossing (1 / 2) 0 1 ∧
      msaEdgeInterp (1 / 2) 0 1 (lShapedPolyline 0) (lShapedPolyline 1) =
        WithLp.toLp 2 ![(1 / 2 : ℝ), 0] := by
  refine ⟨?_, ?_, ?_⟩
  · apply Fin.ext
    rw [msaCaseCode_val]
    have h0 : binarizeCorner (1 / 2) 0 = 0 := binarizeCorner_of_lt (by norm_num)
    have h1 : binarizeCorner (1 / 2) 1 = 1 := binarizeCorner_of_le (by norm_num)
    rw [h0, h1]
    rfl
  · rw [hasIsoCrossing_iff]
    left
    norm_num
  · rw [msaEdgeInterp_binary_midpoint, lShapedPolyline_zero, lShapedPolyline_one]
    ext i
    fin_cases i <;> simp

/-- Witnessing EAR resampling on the L-shaped polyline with $m = 3$ ($N_{\mathrm{ear}} = 5$
points, uniform spacing $\Delta s = 1/2$): the resampled points are
$(0,0), (1/2,0), (1,0), (1,1/2), (1,1)$, the curve Hausdorff error is at most $1/4$, and the
relative geometric accuracy against the curve is at least $87.5\%$. -/
theorem lShapedPolyline_ear_witness :
    earStep (totalArcLength lShapedPolyline) 5 = 1 / 2 ∧
      earResample lShapedPolyline 3 0 = WithLp.toLp 2 ![(0 : ℝ), 0] ∧
      earResample lShapedPolyline 3 ⟨1, by decide⟩ = WithLp.toLp 2 ![(1 / 2 : ℝ), 0] ∧
      earResample lShapedPolyline 3 ⟨2, by decide⟩ = WithLp.toLp 2 ![(1 : ℝ), 0] ∧
      earResample lShapedPolyline 3 ⟨3, by decide⟩ = WithLp.toLp 2 ![(1 : ℝ), 1 / 2] ∧
      earResample lShapedPolyline 3 ⟨4, by decide⟩ = WithLp.toLp 2 ![(1 : ℝ), 1] ∧
      Metric.hausdorffDist (Set.range (earResample lShapedPolyline 3))
        (arcLengthParam lShapedPolyline '' Set.Icc 0 (totalArcLength lShapedPolyline)) ≤ 1 / 4 ∧
      (175 / 2 : ℝ) ≤ geomAccuracy (totalArcLength lShapedPolyline)
        (Metric.hausdorffDist (Set.range (earResample lShapedPolyline 3))
          (arcLengthParam lShapedPolyline '' Set.Icc 0 (totalArcLength lShapedPolyline))) := by
  have hL : totalArcLength lShapedPolyline = 2 := lShapedPolyline_totalArcLength
  have hs0 : cumArcLength lShapedPolyline (0 : Fin 2).castSucc = 0 := cumArcLength_zero _
  have hs1 : cumArcLength lShapedPolyline (0 : Fin 2).succ = 1 := lShapedPolyline_cumArcLength_one
  have hs1' : cumArcLength lShapedPolyline (1 : Fin 2).castSucc = 1 :=
    lShapedPolyline_cumArcLength_one
  have hs2 : cumArcLength lShapedPolyline (1 : Fin 2).succ = 2 := by
    simpa [totalArcLength_def] using hL
  have hc0 : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
  have hsc0 : (0 : Fin 2).succ = (1 : Fin 3) := rfl
  have hc1 : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
  have hsc1 : (1 : Fin 2).succ = Fin.last 2 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (5 : ℕ) = 3 + 2 from rfl, earStep_add_two, hL]
    norm_num
  · rw [earResample_zero, lShapedPolyline_zero]
  · rw [earResample_def, hL]
    have hp : ((1 : ℕ) : ℝ) * (2 / ((3 : ℕ) + 1 : ℝ)) = 1 / 2 := by norm_num
    rw [hp, arcLengthParam_eq_seg_interp lShapedPolyline 0 (by rw [hs0]; norm_num)
      (by rw [hs1]; norm_num), hs0, hs1, hc0, hsc0, lShapedPolyline_zero, lShapedPolyline_one]
    ext i
    fin_cases i <;> simp
  · rw [earResample_def, hL]
    have hp : ((2 : ℕ) : ℝ) * (2 / ((3 : ℕ) + 1 : ℝ)) = cumArcLength lShapedPolyline 1 := by
      rw [lShapedPolyline_cumArcLength_one]; norm_num
    rw [hp, arcLengthParam_cumArcLength, lShapedPolyline_one]
  · rw [earResample_def, hL]
    have hp : ((3 : ℕ) : ℝ) * (2 / ((3 : ℕ) + 1 : ℝ)) = 3 / 2 := by norm_num
    rw [hp, arcLengthParam_eq_seg_interp lShapedPolyline 1 (by rw [hs1']; norm_num)
      (by rw [hs2]; norm_num), hs1', hs2, hc1, hsc1, lShapedPolyline_one, lShapedPolyline_last]
    ext i
    fin_cases i <;> simp; norm_num
  · rw [show (⟨4, by decide⟩ : Fin 5) = Fin.last 4 from rfl, earResample_last,
      lShapedPolyline_last]
  · have hb := hausdorffDist_earResample_curve_le lShapedPolyline 3
    have hval : totalArcLength lShapedPolyline / (2 * ((3 : ℕ) + 1 : ℝ)) = 1 / 4 := by
      rw [hL]; norm_num
    exact hb.trans_eq hval
  · have ha := geomAccuracy_ear_curve_lower_bound lShapedPolyline 3 (by rw [hL]; norm_num)
    have hval : (1 - 1 / (2 * ((3 : ℕ) + 1 : ℝ))) * 100 = (175 / 2 : ℝ) := by norm_num
    linarith

/-- Witnessing geometric deviation and accuracy between finite point sets: the vertex sets of the
original L-shaped polyline and its $5$-point EAR resampling have `shapeDeviation ≤ 1/2` and
`geomAccuracy ≥ 75%`. -/
theorem lShapedPolyline_shapeDeviation_witness :
    let P : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image lShapedPolyline
    let Q : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image (earResample lShapedPolyline 3)
    shapeDeviation Q P ≤ 1 / 2 ∧
      (75 : ℝ) ≤ geomAccuracy (totalArcLength lShapedPolyline) (shapeDeviation Q P) := by
  intro P Q
  have hP : (P : Set (EuclideanSpace ℝ (Fin 2))) = Set.range lShapedPolyline := by
    simp [P]
  have hQ : (Q : Set (EuclideanSpace ℝ (Fin 2))) = Set.range (earResample lShapedPolyline 3) := by
    simp [Q]
  have hmax : maxSegLen lShapedPolyline ≤ 1 := by
    rw [maxSegLen_def, dite_eq_left (by decide : 0 < 2)]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    fin_cases i
    · have hc : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
      have hs : (0 : Fin 2).succ = (1 : Fin 3) := rfl
      change ‖lShapedPolyline (0 : Fin 2).succ - lShapedPolyline (0 : Fin 2).castSucc‖ ≤ 1
      rw [hs, hc, lShapedPolyline_one, lShapedPolyline_zero, norm_toLp2_sub]
      norm_num
    · have hc : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
      have hs : (1 : Fin 2).succ = Fin.last 2 := rfl
      change ‖lShapedPolyline (1 : Fin 2).succ - lShapedPolyline (1 : Fin 2).castSucc‖ ≤ 1
      rw [hs, hc, lShapedPolyline_last, lShapedPolyline_one, norm_toLp2_sub]
      norm_num
  have hL : totalArcLength lShapedPolyline = 2 := lShapedPolyline_totalArcLength
  have hLpos : 0 < totalArcLength lShapedPolyline := by rw [hL]; norm_num
  have hdev : shapeDeviation Q P ≤ 1 / 2 := by
    rw [shapeDeviation_def, hQ, hP]
    have hb := hausdorffDist_earResample_vertices_le lShapedPolyline 3
    have hval : totalArcLength lShapedPolyline / (2 * ((3 : ℕ) + 1 : ℝ)) = 1 / 4 := by
      rw [hL]; norm_num
    rw [hval] at hb
    refine hb.trans (max_le (by linarith) (by norm_num))
  refine ⟨hdev, ?_⟩
  have hacc := geomAccuracy_antitone_shapeDeviation hLpos hdev
  have hval : geomAccuracy (totalArcLength lShapedPolyline) (1 / 2) = 75 := by
    rw [geomAccuracy_def, hL]
    norm_num
  linarith

end ConcreteWitness

end Papers.arxiv_2510_08830.EvolutionaryDehomogenization
