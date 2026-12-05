/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bisna Mary Eldo, Sarbendu Rakshit, Naoki
   Masuda, "Dimensional reduction of dynamical systems on graphons", arXiv:2503.17268 (v2),
   https://arxiv.org/abs/2503.17268. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17268.Defs
public import Papers.arxiv_2503_17268.ExamplesModels
public import Papers.arxiv_2503_17268.InvariantDomain

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Bounded-Domain Lipschitz Continuity and Positive Invariance for Section 5.1 Models (v2)

This module formalizes Remark 5 (`arXiv_v2.tex:752–754`) and bounded-domain Assumptions 1–2
(`IsSelfLipschitzOn`, `IsCouplingLipschitzOn`, `IsPositivelyInvariantDomain`) for all six
dynamical system models of Section 5.1 in *Dimensional reduction of dynamical systems on graphons*
(`arXiv:2503.17268v2`).

## Main declarations

- **Bounded-interval Lipschitz estimates (v2 Assumption 1)**:
  - SIS (`\eqref{eq_21}`): `isSelfLipschitzOn_sisSelf`, `isCouplingLipschitzOn_sisCoupling_Icc`,
    `isCouplingLipschitzOn_sisCoupling`, `isCouplingLipschitzOn_sisCoupling_Icc01`,
    `not_isCouplingLipschitz_sisCoupling`.
  - Coupled double-well (`\eqref{eq_22}`): `isSelfLipschitzOn_doubleWellSelf`,
    `isCouplingLipschitzOn_doubleWellCoupling`.
  - Gene-regulatory (`\eqref{eq_25}`): `isSelfLipschitzOn_geneRegSelf`,
    `isCouplingLipschitzOn_geneRegCoupling`, `isCouplingLipschitzOn_geneRegCoupling_Icc`.
  - Generalized Lotka-Volterra (`\eqref{eq_51}`): `isSelfLipschitzOn_glvSelf`,
    `isSelfLipschitzOn_glvSelf_Icc`, `isCouplingLipschitzOn_glvCoupling`,
    `isCouplingLipschitzOn_glvCoupling_Icc`.
  - Mutualistic (`\eqref{eq_27}`): `isSelfLipschitzOn_mutualisticSelf`,
    `isCouplingLipschitzOn_mutualisticCoupling`.
  - Wilson-Cowan (`\eqref{eq_29}`): `isSelfLipschitzOn_wilsonCowanSelf`,
    `isCouplingLipschitzOn_wilsonCowanCoupling`.
- **Positive invariance for all six models (v2 Remark 5 & Assumption 2)**:
  `sis_positivelyInvariant`, `doubleWell_positivelyInvariant`, `geneReg_positivelyInvariant`,
  `glv_positivelyInvariant`, `glv_positivelyInvariant_erGraphon`,
  `graphonWeightedDegree_ringGraphon`, `graphonWeightedDegree_ringGraphon_third`,
  `glv_positivelyInvariant_ringGraphon`, `glv_positivelyInvariant_ringGraphon_third`,
  `mutualistic_positivelyInvariant`, `wilsonCowan_positivelyInvariant`.
- **End-to-end v2 non-vacuity witness**: `witness_v2_sis_modularGraphon`.
- **Sharpness counterexamples**: `glv_bipartite_no_nondegenerate_invariant_interval`,
  `geneReg_ten_not_in_invariant_box`.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti.DenseGraphLimits TauCeti.unitInterval
open scoped ENNReal unitInterval

namespace Papers.arxiv_2503_17268

/-! ### 1. Euclidean-Norm and Interval Helpers -/

private lemma linear_abs_le_sqrt_sq_add_sq {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (u v : ℝ) :
    A * |u| + B * |v| ≤ (A + B) * Real.sqrt (u ^ 2 + v ^ 2) := by
  have hu : |u| ≤ Real.sqrt (u ^ 2 + v ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs u]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg v))
  have hv : |v| ≤ Real.sqrt (u ^ 2 + v ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs v]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg u))
  linarith [mul_le_mul_of_nonneg_left hu hA, mul_le_mul_of_nonneg_left hv hB]

private lemma abs_le_max_abs_of_mem_Icc {a b x : ℝ} (hx : x ∈ Icc a b) :
    |x| ≤ max |a| |b| :=
  abs_le.mpr
    ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le a) hx.1),
      le_trans hx.2 (le_trans (le_abs_self b) (le_max_right _ _))⟩

private lemma isCouplingLipschitzOn_sisCoupling_of_bound {Ω : Set ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (D : ℝ)
    (h1 : ∀ x ∈ Ω, |1 - x| ≤ A) (h2 : ∀ y ∈ Ω, |y| ≤ B) :
    IsCouplingLipschitzOn Ω (sisCoupling D) (|D| * (B + A)) := by
  rw [isCouplingLipschitzOn_iff]
  refine ⟨by positivity, fun x₁ hx₁ y₁ _ x₂ _ y₂ hy₂ ↦ ?_⟩
  simp only [sisCoupling_apply]
  have hdiff : D * (1 - x₁) * y₁ - D * (1 - x₂) * y₂ =
      D * ((1 - x₁) * (y₁ - y₂) - y₂ * (x₁ - x₂)) := by ring
  have hlin : |y₂| * |x₁ - x₂| + |1 - x₁| * |y₁ - y₂| ≤
      (B + A) * Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
    have h1 : |y₂| * |x₁ - x₂| + |1 - x₁| * |y₁ - y₂| ≤ B * |x₁ - x₂| + A * |y₁ - y₂| :=
      add_le_add (mul_le_mul_of_nonneg_right (h2 y₂ hy₂) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (h1 x₁ hx₁) (abs_nonneg _))
    exact h1.trans (linear_abs_le_sqrt_sq_add_sq hB hA (x₁ - x₂) (y₁ - y₂) |>.trans_eq (by ring))
  rw [hdiff, abs_mul]
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg D)).trans
    ((mul_le_mul_of_nonneg_left hlin (abs_nonneg D)).trans_eq (by ring))
  simp only [abs_mul]; linarith

/-! ### 2. Bounded-Interval Lipschitz Continuity for All Six Section 5.1 Models -/

section BoundedModelLipschitz

/-- On any interval `[a, b]`, `sisSelf μ` satisfies `IsSelfLipschitzOn` with constant `|μ|`. -/
theorem isSelfLipschitzOn_sisSelf (a b μ : ℝ) :
    IsSelfLipschitzOn (Icc a b) (sisSelf μ) |μ| :=
  (isSelfLipschitz_sisSelf μ).isSelfLipschitzOn (Icc a b)

/-- On any interval `[a, b]`, `sisCoupling D` satisfies `IsCouplingLipschitzOn` with constant
`|D| * (1 + 2 * max |a| |b|)`. -/
theorem isCouplingLipschitzOn_sisCoupling_Icc (a b D : ℝ) :
    IsCouplingLipschitzOn (Icc a b) (sisCoupling D) (|D| * (1 + 2 * max |a| |b|)) := by
  let M : ℝ := max |a| |b|
  have hM : 0 ≤ M := le_trans (abs_nonneg a) (le_max_left _ _)
  have h := isCouplingLipschitzOn_sisCoupling_of_bound (Ω := Icc a b) (by positivity : 0 ≤ 1 + M)
    hM D
    (fun x hx ↦ (abs_sub 1 x).trans (by
      simpa only [abs_one] using add_le_add le_rfl (abs_le_max_abs_of_mem_Icc hx)))
    (fun y hy ↦ abs_le_max_abs_of_mem_Icc hy)
  simpa only [show M + (1 + M) = 1 + 2 * M by ring] using h

/-- On `[-M, M]` (`0 ≤ M`), `sisCoupling D` satisfies `IsCouplingLipschitzOn` with constant
`|D| * (1 + 2 * M)`. -/
theorem isCouplingLipschitzOn_sisCoupling {M : ℝ} (hM : 0 ≤ M) (D : ℝ) :
    IsCouplingLipschitzOn (Icc (-M) M) (sisCoupling D) (|D| * (1 + 2 * M)) := by
  simpa only [abs_neg, max_self, abs_of_nonneg hM] using
    isCouplingLipschitzOn_sisCoupling_Icc (-M) M D

/-- On `[0, 1]`, `sisCoupling D` satisfies `IsCouplingLipschitzOn` with constant `|D| * 2`. -/
theorem isCouplingLipschitzOn_sisCoupling_Icc01 (D : ℝ) :
    IsCouplingLipschitzOn (Icc (0 : ℝ) 1) (sisCoupling D) (|D| * 2) := by
  have h := isCouplingLipschitzOn_sisCoupling_of_bound (Ω := Icc (0 : ℝ) 1) zero_le_one zero_le_one
    D (fun x hx ↦ abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    (fun y hy ↦ abs_le.mpr ⟨by linarith [hy.1], hy.2⟩)
  simpa only [one_add_one_eq_two] using h

/-- When `D ≠ 0`, `sisCoupling D` is not globally Lipschitz on `ℝ^2`. -/
theorem not_isCouplingLipschitz_sisCoupling {D : ℝ} (hD : D ≠ 0) :
    ¬ ∃ LG, IsCouplingLipschitz (sisCoupling D) LG := by
  rintro ⟨LG, hLG⟩
  let n : ℝ := (LG + 1) / |D|
  have h := (isCouplingLipschitz_iff _ _).mp hLG 0 n 1 n
  simp only [sisCoupling_apply, sub_zero, sub_self, mul_zero, zero_mul, mul_one, zero_sub,
    neg_sq, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Real.sqrt_one] at h
  have hDpos : 0 < |D| := abs_pos.mpr hD
  rw [abs_mul, abs_of_nonneg (div_nonneg (by linarith [hLG.nonneg]) hDpos.le),
    mul_div_cancel₀ (LG + 1) hDpos.ne'] at h
  linarith

/-- On `[a, b]`, `doubleWellSelf r₁ r₂ r₃` satisfies `IsSelfLipschitzOn` with explicit
cubic-difference Lipschitz constant `3 * (max |a| |b| + max |r₁| (max |r₂| |r₃|)) ^ 2`. -/
theorem isSelfLipschitzOn_doubleWellSelf (a b r₁ r₂ r₃ : ℝ) :
    IsSelfLipschitzOn (Icc a b) (doubleWellSelf r₁ r₂ r₃)
      (3 * (max |a| |b| + max |r₁| (max |r₂| |r₃|)) ^ 2) := by
  rw [isSelfLipschitzOn_iff]
  refine ⟨by positivity, fun x hx x' hx' ↦ ?_⟩
  simp only [doubleWellSelf_apply]
  let M : ℝ := max |a| |b|
  let R : ℝ := max |r₁| (max |r₂| |r₃|)
  have hdiff : -(x - r₁) * (x - r₂) * (x - r₃) - -(x' - r₁) * (x' - r₂) * (x' - r₃) =
      -(x - x') * ((x - r₂) * (x - r₃) + (x' - r₁) * (x - r₃) +
        (x' - r₁) * (x' - r₂)) := by ring
  have hx_le : |x| ≤ M := abs_le_max_abs_of_mem_Icc hx
  have hx'_le : |x'| ≤ M := abs_le_max_abs_of_mem_Icc hx'
  have hr1 : |x' - r₁| ≤ M + R := (abs_sub x' r₁).trans (add_le_add hx'_le (le_max_left _ _))
  have hr2 : |x - r₂| ≤ M + R :=
    (abs_sub x r₂).trans (add_le_add hx_le ((le_max_left _ _).trans (le_max_right _ _)))
  have hr2' : |x' - r₂| ≤ M + R :=
    (abs_sub x' r₂).trans (add_le_add hx'_le ((le_max_left _ _).trans (le_max_right _ _)))
  have hr3 : |x - r₃| ≤ M + R :=
    (abs_sub x r₃).trans (add_le_add hx_le ((le_max_right _ _).trans (le_max_right _ _)))
  have hMR : 0 ≤ M + R := add_nonneg (le_trans (abs_nonneg a) (le_max_left _ _))
    (le_trans (abs_nonneg r₁) (le_max_left _ _))
  have hsq : ∀ {u v : ℝ}, |u| ≤ M + R → |v| ≤ M + R → |u * v| ≤ (M + R) ^ 2 := by
    intro u v hu hv; rw [abs_mul, sq]; exact mul_le_mul hu hv (abs_nonneg _) hMR
  have hfac : |(x - r₂) * (x - r₃) + (x' - r₁) * (x - r₃) + (x' - r₁) * (x' - r₂)| ≤
      3 * (M + R) ^ 2 :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl) |>.trans
      (by linarith [hsq hr2 hr3, hsq hr1 hr3, hsq hr1 hr2'])
  rw [hdiff, abs_mul, abs_neg]
  exact (mul_le_mul_of_nonneg_left hfac (abs_nonneg _)).trans_eq (mul_comm _ _)

/-- On any interval `[a, b]`, `doubleWellCoupling D` satisfies `IsCouplingLipschitzOn` with
constant `|D|`. -/
theorem isCouplingLipschitzOn_doubleWellCoupling (a b D : ℝ) :
    IsCouplingLipschitzOn (Icc a b) (doubleWellCoupling D) |D| :=
  (isCouplingLipschitz_doubleWellCoupling D).isCouplingLipschitzOn (Icc a b)

/-- On any interval `[a, b]`, `geneRegSelf B` satisfies `IsSelfLipschitzOn` with constant `|B|`. -/
theorem isSelfLipschitzOn_geneRegSelf (a b B : ℝ) :
    IsSelfLipschitzOn (Icc a b) (geneRegSelf B) |B| :=
  (isSelfLipschitz_geneRegSelf B).isSelfLipschitzOn (Icc a b)

/-- On `[0, M]` (`0 ≤ M`), `geneRegCoupling D` satisfies `IsCouplingLipschitzOn` with constant
`|D| * (2 * M + 2 * M ^ 3)`. -/
theorem isCouplingLipschitzOn_geneRegCoupling {M : ℝ} (hM : 0 ≤ M) (D : ℝ) :
    IsCouplingLipschitzOn (Icc 0 M) (geneRegCoupling D) (|D| * (2 * M + 2 * M ^ 3)) := by
  rw [isCouplingLipschitzOn_iff]
  refine ⟨by positivity, fun x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ ↦ ?_⟩
  simp only [geneRegCoupling_apply]
  have hd1 : 1 ≤ 1 + y₁ ^ 2 := le_add_of_nonneg_right (sq_nonneg y₁)
  have hd1_pos : 0 < 1 + y₁ ^ 2 := by linarith
  have hd2_pos : 0 < 1 + y₂ ^ 2 := by linarith [sq_nonneg y₂]
  have h12 : 1 ≤ (1 + y₁ ^ 2) * (1 + y₂ ^ 2) := by nlinarith [sq_nonneg y₁, sq_nonneg y₂]
  have hdiff : D * x₁ ^ 2 / (1 + y₁ ^ 2) - D * x₂ ^ 2 / (1 + y₂ ^ 2) =
      D * ((x₁ - x₂) * (x₁ + x₂) / (1 + y₁ ^ 2) +
        x₂ ^ 2 * (y₂ - y₁) * (y₂ + y₁) / ((1 + y₁ ^ 2) * (1 + y₂ ^ 2))) := by
    field_simp; ring
  have hx12 : |x₁ + x₂| ≤ 2 * M := by
    rw [abs_of_nonneg (add_nonneg hx₁.1 hx₂.1)]; linarith [hx₁.2, hx₂.2]
  have hy12 : |y₂ + y₁| ≤ 2 * M := by
    rw [abs_of_nonneg (add_nonneg hy₂.1 hy₁.1)]; linarith [hy₁.2, hy₂.2]
  have hterm1 : |(x₁ - x₂) * (x₁ + x₂) / (1 + y₁ ^ 2)| ≤ 2 * M * |x₁ - x₂| := by
    rw [abs_div, abs_of_pos hd1_pos]
    refine (div_le_self (abs_nonneg _) hd1).trans ?_
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hx12 (abs_nonneg _)).trans_eq (mul_comm _ _)
  have hterm2 : |x₂ ^ 2 * (y₂ - y₁) * (y₂ + y₁) / ((1 + y₁ ^ 2) * (1 + y₂ ^ 2))| ≤
      2 * M ^ 3 * |y₁ - y₂| := by
    rw [abs_div, abs_of_pos (mul_pos hd1_pos hd2_pos)]
    refine (div_le_self (abs_nonneg _) h12).trans ?_
    simp only [abs_mul, abs_sq, abs_sub_comm y₂ y₁]
    have hx2_sq : x₂ ^ 2 ≤ M ^ 2 := by nlinarith [hx₂.1, hx₂.2]
    have hm : x₂ ^ 2 * |y₁ - y₂| * |y₂ + y₁| ≤ M ^ 2 * |y₁ - y₂| * (2 * M) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hx2_sq (abs_nonneg _)) hy12
        (abs_nonneg _) (mul_nonneg (sq_nonneg _) (abs_nonneg _))
    exact hm.trans_eq (by ring)
  have hlin := linear_abs_le_sqrt_sq_add_sq (by positivity : 0 ≤ 2 * M)
    (by positivity : 0 ≤ 2 * M ^ 3) (x₁ - x₂) (y₁ - y₂)
  rw [hdiff, abs_mul]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hterm1 hterm2))
    (abs_nonneg D)).trans ?_
  exact (mul_le_mul_of_nonneg_left hlin (abs_nonneg D)).trans_eq (by ring)

/-- On any interval `[a, b]`, `geneRegCoupling D` satisfies `IsCouplingLipschitzOn` with constant
`|D| * (2 * max |a| |b| + 2 * max |a| |b| ^ 3)` since `1 + y ^ 2 ≥ 1` everywhere. -/
theorem isCouplingLipschitzOn_geneRegCoupling_Icc (a b D : ℝ) :
    IsCouplingLipschitzOn (Icc a b) (geneRegCoupling D)
      (|D| * (2 * max |a| |b| + 2 * max |a| |b| ^ 3)) := by
  let M : ℝ := max |a| |b|
  have hM : 0 ≤ M := le_trans (abs_nonneg a) (le_max_left _ _)
  rw [isCouplingLipschitzOn_iff]
  refine ⟨by positivity, fun x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ ↦ ?_⟩
  simp only [geneRegCoupling_apply]
  have hd1 : 1 ≤ 1 + y₁ ^ 2 := le_add_of_nonneg_right (sq_nonneg y₁)
  have hd1_pos : 0 < 1 + y₁ ^ 2 := by linarith
  have hd2_pos : 0 < 1 + y₂ ^ 2 := by linarith [sq_nonneg y₂]
  have h12 : 1 ≤ (1 + y₁ ^ 2) * (1 + y₂ ^ 2) := by nlinarith [sq_nonneg y₁, sq_nonneg y₂]
  have hdiff : D * x₁ ^ 2 / (1 + y₁ ^ 2) - D * x₂ ^ 2 / (1 + y₂ ^ 2) =
      D * ((x₁ - x₂) * (x₁ + x₂) / (1 + y₁ ^ 2) +
        x₂ ^ 2 * (y₂ - y₁) * (y₂ + y₁) / ((1 + y₁ ^ 2) * (1 + y₂ ^ 2))) := by
    field_simp; ring
  have hx1 : |x₁| ≤ M := abs_le_max_abs_of_mem_Icc hx₁
  have hx2 : |x₂| ≤ M := abs_le_max_abs_of_mem_Icc hx₂
  have hy1 : |y₁| ≤ M := abs_le_max_abs_of_mem_Icc hy₁
  have hy2 : |y₂| ≤ M := abs_le_max_abs_of_mem_Icc hy₂
  have hx12 : |x₁ + x₂| ≤ 2 * M := (abs_add_le x₁ x₂).trans (by linarith)
  have hy12 : |y₂ + y₁| ≤ 2 * M := (abs_add_le y₂ y₁).trans (by linarith)
  have hterm1 : |(x₁ - x₂) * (x₁ + x₂) / (1 + y₁ ^ 2)| ≤ 2 * M * |x₁ - x₂| := by
    rw [abs_div, abs_of_pos hd1_pos]
    refine (div_le_self (abs_nonneg _) hd1).trans ?_
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hx12 (abs_nonneg _)).trans_eq (mul_comm _ _)
  have hterm2 : |x₂ ^ 2 * (y₂ - y₁) * (y₂ + y₁) / ((1 + y₁ ^ 2) * (1 + y₂ ^ 2))| ≤
      2 * M ^ 3 * |y₁ - y₂| := by
    rw [abs_div, abs_of_pos (mul_pos hd1_pos hd2_pos)]
    refine (div_le_self (abs_nonneg _) h12).trans ?_
    simp only [abs_mul, abs_sq, abs_sub_comm y₂ y₁]
    have hx2_sq : x₂ ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs x₂]; nlinarith [abs_nonneg x₂, hx2]
    have hm : x₂ ^ 2 * |y₁ - y₂| * |y₂ + y₁| ≤ M ^ 2 * |y₁ - y₂| * (2 * M) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hx2_sq (abs_nonneg _)) hy12
        (abs_nonneg _) (mul_nonneg (sq_nonneg _) (abs_nonneg _))
    exact hm.trans_eq (by ring)
  have hlin := linear_abs_le_sqrt_sq_add_sq (by positivity : 0 ≤ 2 * M)
    (by positivity : 0 ≤ 2 * M ^ 3) (x₁ - x₂) (y₁ - y₂)
  rw [hdiff, abs_mul]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hterm1 hterm2))
    (abs_nonneg D)).trans ?_
  exact (mul_le_mul_of_nonneg_left hlin (abs_nonneg D)).trans_eq (by ring)

/-- On `[0, M]` (`0 ≤ M`), `glvSelf αTilde c` satisfies `IsSelfLipschitzOn` with constant
`|αTilde| + 2 * |c| * M`. -/
theorem isSelfLipschitzOn_glvSelf {M : ℝ} (hM : 0 ≤ M) (αTilde c : ℝ) :
    IsSelfLipschitzOn (Icc 0 M) (glvSelf αTilde c) (|αTilde| + 2 * |c| * M) := by
  rw [isSelfLipschitzOn_iff]
  refine ⟨by positivity, fun x hx x' hx' ↦ ?_⟩
  simp only [glvSelf_apply]
  have hdiff : αTilde * x - c * x ^ 2 - (αTilde * x' - c * x' ^ 2) =
      (x - x') * (αTilde - c * (x + x')) := by ring
  have hsum : |x + x'| ≤ 2 * M := by
    rw [abs_of_nonneg (add_nonneg hx.1 hx'.1)]; linarith [hx.2, hx'.2]
  have hfac : |αTilde - c * (x + x')| ≤ |αTilde| + 2 * |c| * M :=
    (abs_sub _ _).trans (by
      rw [abs_mul]; linarith [mul_le_mul_of_nonneg_left hsum (abs_nonneg c)])
  rw [hdiff, abs_mul]
  exact (mul_le_mul_of_nonneg_left hfac (abs_nonneg _)).trans_eq (mul_comm _ _)

/-- On any interval `[a, b]`, `glvSelf αTilde c` satisfies `IsSelfLipschitzOn` with constant
`|αTilde| + 2 * |c| * max |a| |b|`. -/
theorem isSelfLipschitzOn_glvSelf_Icc (a b αTilde c : ℝ) :
    IsSelfLipschitzOn (Icc a b) (glvSelf αTilde c) (|αTilde| + 2 * |c| * max |a| |b|) := by
  let M : ℝ := max |a| |b|
  have hM : 0 ≤ M := le_trans (abs_nonneg a) (le_max_left _ _)
  rw [isSelfLipschitzOn_iff]
  refine ⟨by positivity, fun x hx x' hx' ↦ ?_⟩
  simp only [glvSelf_apply]
  have hdiff : αTilde * x - c * x ^ 2 - (αTilde * x' - c * x' ^ 2) =
      (x - x') * (αTilde - c * (x + x')) := by ring
  have hsum : |x + x'| ≤ 2 * M :=
    (abs_add_le x x').trans (by
      linarith [abs_le_max_abs_of_mem_Icc hx, abs_le_max_abs_of_mem_Icc hx'])
  have hfac : |αTilde - c * (x + x')| ≤ |αTilde| + 2 * |c| * M :=
    (abs_sub _ _).trans (by
      rw [abs_mul]; linarith [mul_le_mul_of_nonneg_left hsum (abs_nonneg c)])
  rw [hdiff, abs_mul]
  exact (mul_le_mul_of_nonneg_left hfac (abs_nonneg _)).trans_eq (mul_comm _ _)

/-- On `[0, M]` (`0 ≤ M`), `glvCoupling D` satisfies `IsCouplingLipschitzOn` with constant
`2 * |D| * M`. -/
theorem isCouplingLipschitzOn_glvCoupling {M : ℝ} (hM : 0 ≤ M) (D : ℝ) :
    IsCouplingLipschitzOn (Icc 0 M) (glvCoupling D) (2 * |D| * M) := by
  rw [isCouplingLipschitzOn_iff]
  refine ⟨by positivity, fun x₁ _ y₁ hy₁ x₂ hx₂ y₂ _ ↦ ?_⟩
  simp only [glvCoupling_apply]
  have hdiff : D * x₁ * y₁ - D * x₂ * y₂ = D * ((x₁ - x₂) * y₁ + x₂ * (y₁ - y₂)) := by ring
  have hy₁_le : |y₁| ≤ M := by rw [abs_of_nonneg hy₁.1]; exact hy₁.2
  have hx₂_le : |x₂| ≤ M := by rw [abs_of_nonneg hx₂.1]; exact hx₂.2
  have hlin := linear_abs_le_sqrt_sq_add_sq hM hM (x₁ - x₂) (y₁ - y₂)
  rw [hdiff, abs_mul]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg D)).trans
    ((mul_le_mul_of_nonneg_left hlin (abs_nonneg D)).trans_eq (by ring))
  simp only [abs_mul]
  linarith [mul_le_mul_of_nonneg_right hy₁_le (abs_nonneg (x₁ - x₂)),
    mul_le_mul_of_nonneg_right hx₂_le (abs_nonneg (y₁ - y₂))]

/-- On any interval `[a, b]`, `glvCoupling D` satisfies `IsCouplingLipschitzOn` with constant
`2 * |D| * max |a| |b|`. -/
theorem isCouplingLipschitzOn_glvCoupling_Icc (a b D : ℝ) :
    IsCouplingLipschitzOn (Icc a b) (glvCoupling D) (2 * |D| * max |a| |b|) := by
  let M : ℝ := max |a| |b|
  have hM : 0 ≤ M := le_trans (abs_nonneg a) (le_max_left _ _)
  rw [isCouplingLipschitzOn_iff]
  refine ⟨by positivity, fun x₁ _ y₁ hy₁ x₂ hx₂ y₂ _ ↦ ?_⟩
  simp only [glvCoupling_apply]
  have hdiff : D * x₁ * y₁ - D * x₂ * y₂ = D * ((x₁ - x₂) * y₁ + x₂ * (y₁ - y₂)) := by ring
  have hy₁_le : |y₁| ≤ M := abs_le_max_abs_of_mem_Icc hy₁
  have hx₂_le : |x₂| ≤ M := abs_le_max_abs_of_mem_Icc hx₂
  have hlin := linear_abs_le_sqrt_sq_add_sq hM hM (x₁ - x₂) (y₁ - y₂)
  rw [hdiff, abs_mul]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg D)).trans
    ((mul_le_mul_of_nonneg_left hlin (abs_nonneg D)).trans_eq (by ring))
  simp only [abs_mul]
  linarith [mul_le_mul_of_nonneg_right hy₁_le (abs_nonneg (x₁ - x₂)),
    mul_le_mul_of_nonneg_right hx₂_le (abs_nonneg (y₁ - y₂))]

/-- On `[0, M]` (`0 ≤ M`), `mutualisticSelf B K cTilde` satisfies `IsSelfLipschitzOn` with
explicit polynomial Lipschitz constant
`1 + 2 * (|K⁻¹| + |cTilde⁻¹|) * M + 3 * |K⁻¹ * cTilde⁻¹| * M ^ 2`. -/
theorem isSelfLipschitzOn_mutualisticSelf (B K cTilde : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    IsSelfLipschitzOn (Icc 0 M) (mutualisticSelf B K cTilde)
      (1 + 2 * (|K⁻¹| + |cTilde⁻¹|) * M + 3 * |K⁻¹ * cTilde⁻¹| * M ^ 2) := by
  rw [isSelfLipschitzOn_iff]
  refine ⟨by positivity, fun x hx x' hx' ↦ ?_⟩
  simp only [mutualisticSelf_apply]
  have hdiff : (B + x * (1 - x / K) * (x / cTilde - 1)) -
      (B + x' * (1 - x' / K) * (x' / cTilde - 1)) =
      (x - x') * (-1 + (K⁻¹ + cTilde⁻¹) * (x + x') -
        (K⁻¹ * cTilde⁻¹) * (x ^ 2 + x * x' + x' ^ 2)) := by
    simp only [div_eq_mul_inv]; ring
  have hsum : |x + x'| ≤ 2 * M := by
    rw [abs_of_nonneg (add_nonneg hx.1 hx'.1)]; linarith [hx.2, hx'.2]
  have hquad : |x ^ 2 + x * x' + x' ^ 2| ≤ 3 * M ^ 2 := by
    rw [abs_of_nonneg (by nlinarith [hx.1, hx'.1])]; nlinarith [hx.1, hx.2, hx'.1, hx'.2]
  have hfac : |-1 + (K⁻¹ + cTilde⁻¹) * (x + x') -
      (K⁻¹ * cTilde⁻¹) * (x ^ 2 + x * x' + x' ^ 2)| ≤
      1 + 2 * (|K⁻¹| + |cTilde⁻¹|) * M + 3 * |K⁻¹ * cTilde⁻¹| * M ^ 2 := by
    refine ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    simp only [abs_neg, abs_one, abs_mul]
    linarith [mul_le_mul (abs_add_le K⁻¹ cTilde⁻¹) hsum (abs_nonneg _) (by positivity),
      mul_le_mul_of_nonneg_left hquad (mul_nonneg (abs_nonneg K⁻¹) (abs_nonneg cTilde⁻¹))]
  rw [hdiff, abs_mul]
  exact (mul_le_mul_of_nonneg_left hfac (abs_nonneg _)).trans_eq (mul_comm _ _)

/-- On `[0, M]` (`0 ≤ M`), `mutualisticCoupling D dTilde E H` (with `0 < dTilde`, `0 ≤ E`, `0 ≤ H`)
satisfies `IsCouplingLipschitzOn` with explicit constant
`|D| * (2 * dTilde * M + (E + H) * M ^ 2) / dTilde ^ 2`. -/
theorem isCouplingLipschitzOn_mutualisticCoupling (D : ℝ) {M dTilde E H : ℝ}
    (hM : 0 ≤ M) (hd : 0 < dTilde) (hE : 0 ≤ E) (hH : 0 ≤ H) :
    IsCouplingLipschitzOn (Icc 0 M) (mutualisticCoupling D dTilde E H)
      (|D| * (2 * dTilde * M + (E + H) * M ^ 2) / dTilde ^ 2) := by
  rw [isCouplingLipschitzOn_iff]
  refine ⟨by positivity, fun x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ ↦ ?_⟩
  simp only [mutualisticCoupling_apply]
  let u₁ : ℝ := dTilde + E * x₁ + H * y₁
  let u₂ : ℝ := dTilde + E * x₂ + H * y₂
  have hu1 : dTilde ≤ u₁ := by dsimp only [u₁]; linarith [mul_nonneg hE hx₁.1, mul_nonneg hH hy₁.1]
  have hu2 : dTilde ≤ u₂ := by dsimp only [u₂]; linarith [mul_nonneg hE hx₂.1, mul_nonneg hH hy₂.1]
  have hu1_pos : 0 < u₁ := hd.trans_le hu1
  have hu2_pos : 0 < u₂ := hd.trans_le hu2
  have hu12 : dTilde ^ 2 ≤ u₁ * u₂ := by rw [sq]; exact mul_le_mul hu1 hu2 hd.le hu1_pos.le
  have hdiff : D * x₁ * y₁ / u₁ - D * x₂ * y₂ / u₂ =
      D * ((x₁ - x₂) * (dTilde * y₁ + H * y₁ * y₂) +
        (y₁ - y₂) * (dTilde * x₂ + E * x₁ * x₂)) / (u₁ * u₂) := by
    field_simp [hu1_pos.ne', hu2_pos.ne']; dsimp only [u₁, u₂]; ring
  have hc1_nn : 0 ≤ dTilde * y₁ + H * y₁ * y₂ := by have := hy₁.1; have := hy₂.1; positivity
  have hc1_le : dTilde * y₁ + H * y₁ * y₂ ≤ dTilde * M + H * M ^ 2 := by
    have hy12 : y₁ * y₂ ≤ M ^ 2 := by rw [sq]; exact mul_le_mul hy₁.2 hy₂.2 hy₂.1 hM
    nlinarith [mul_le_mul_of_nonneg_left hy₁.2 hd.le, mul_le_mul_of_nonneg_left hy12 hH]
  have hc2_nn : 0 ≤ dTilde * x₂ + E * x₁ * x₂ := by have := hx₁.1; have := hx₂.1; positivity
  have hc2_le : dTilde * x₂ + E * x₁ * x₂ ≤ dTilde * M + E * M ^ 2 := by
    have hx12 : x₁ * x₂ ≤ M ^ 2 := by rw [sq]; exact mul_le_mul hx₁.2 hx₂.2 hx₂.1 hM
    nlinarith [mul_le_mul_of_nonneg_left hx₂.2 hd.le, mul_le_mul_of_nonneg_left hx12 hE]
  have hlin := linear_abs_le_sqrt_sq_add_sq (by positivity : 0 ≤ dTilde * M + H * M ^ 2)
    (by positivity : 0 ≤ dTilde * M + E * M ^ 2) (x₁ - x₂) (y₁ - y₂)
  have hnum : |(x₁ - x₂) * (dTilde * y₁ + H * y₁ * y₂) +
      (y₁ - y₂) * (dTilde * x₂ + E * x₁ * x₂)| ≤
      (2 * dTilde * M + (E + H) * M ^ 2) * Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
    refine ((abs_add_le _ _).trans ?_).trans (hlin.trans_eq (by ring))
    simp only [abs_mul, abs_of_nonneg hc1_nn, abs_of_nonneg hc2_nn]
    linarith [mul_le_mul_of_nonneg_left hc1_le (abs_nonneg (x₁ - x₂)),
      mul_le_mul_of_nonneg_left hc2_le (abs_nonneg (y₁ - y₂))]
  rw [hdiff, abs_div, abs_mul, abs_of_pos (mul_pos hu1_pos hu2_pos)]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (abs_nonneg D))
    (mul_pos hu1_pos hu2_pos).le).trans ?_
  exact (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hd) hu12).trans_eq (by ring)

/-- On any interval `[a, b]`, `wilsonCowanSelf` satisfies `IsSelfLipschitzOn` with constant `1`. -/
theorem isSelfLipschitzOn_wilsonCowanSelf (a b : ℝ) :
    IsSelfLipschitzOn (Icc a b) wilsonCowanSelf 1 :=
  isSelfLipschitz_wilsonCowanSelf.isSelfLipschitzOn (Icc a b)

/-- On any interval `[a, b]`, `wilsonCowanCoupling D μ δ` satisfies `IsCouplingLipschitzOn` with
constant `|D| * |δ| / 4`. -/
theorem isCouplingLipschitzOn_wilsonCowanCoupling (a b D μ δ : ℝ) :
    IsCouplingLipschitzOn (Icc a b) (wilsonCowanCoupling D μ δ) (|D| * |δ| / 4) :=
  (isCouplingLipschitz_wilsonCowanCoupling D μ δ).isCouplingLipschitzOn (Icc a b)

end BoundedModelLipschitz

/-! ### 3. Positive Invariance for All Six Section 5.1 Models (v2 Remark 5) -/

section ModelsPositiveInvariance

/-- v2 Remark 5 (`arXiv_v2.tex:752–754`) for the SIS model `\eqref{eq_21}`: for `0 ≤ μ` and
`0 ≤ D`, `Ω = [0, 1]` induces a positively invariant domain `S ⊂ L^q(I)` for any graphon `W`. -/
theorem sis_positivelyInvariant {μ D : ℝ} (hμ : 0 ≤ μ) (hD : 0 ≤ D)
    (W : Graphon I (volume : Measure I)) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    IsPositivelyInvariantDomain 0 1 zero_le_one (sisSelf μ) (sisCoupling D)
      (isSelfLipschitzOn_sisSelf 0 1 μ) (isCouplingLipschitzOn_sisCoupling_Icc01 D) W q := by
  refine isPositivelyInvariantDomain_of_inward_pointwise zero_le_one (sisSelf μ) (sisCoupling D)
    (isSelfLipschitzOn_sisSelf 0 1 μ) (isCouplingLipschitzOn_sisCoupling_Icc01 D) W q ?_ ?_
  · intro s hs v hv
    simp only [sisSelf_apply, sisCoupling_apply, mul_zero, sub_zero, mul_one, zero_add]
    have := hs.1; have := hv.1; positivity
  · intro s _ v _
    simp only [sisSelf_apply, sisCoupling_apply, mul_one, sub_self, mul_zero, zero_mul, add_zero]
    linarith

/-- v2 Remark 5 (`arXiv_v2.tex:752–754`) for the coupled double-well model `\eqref{eq_22}` with
paper parameters `r₁ = 1, r₂ = 2, r₃ = 5`: for `0 ≤ D`, `Ω = [0, 6 + D]` induces a positively
invariant domain `S ⊂ L^q(I)` for any graphon `W`. -/
theorem doubleWell_positivelyInvariant {D : ℝ} (hD : 0 ≤ D)
    (W : Graphon I (volume : Measure I)) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    IsPositivelyInvariantDomain 0 (6 + D) (by positivity)
      (doubleWellSelf 1 2 5) (doubleWellCoupling D)
      (isSelfLipschitzOn_doubleWellSelf 0 (6 + D) 1 2 5)
      (isCouplingLipschitzOn_doubleWellCoupling 0 (6 + D) D) W q := by
  refine isPositivelyInvariantDomain_of_inward_pointwise (by positivity)
    (doubleWellSelf 1 2 5) (doubleWellCoupling D)
    (isSelfLipschitzOn_doubleWellSelf 0 (6 + D) 1 2 5)
    (isCouplingLipschitzOn_doubleWellCoupling 0 (6 + D) D) W q ?_ ?_
  · intro s hs v hv
    simp only [doubleWellSelf_apply, doubleWellCoupling_apply, zero_sub]
    have h0 : -(-1 : ℝ) * -2 * -5 = 10 := by norm_num
    have hnonneg : 0 ≤ s * (D * v) := by have := hs.1; have := hv.1; positivity
    linarith
  · intro s hs v hv
    simp only [doubleWellSelf_apply, doubleWellCoupling_apply]
    have hsv : s * (D * v) ≤ D * (6 + D) :=
      (mul_le_of_le_one_left (mul_nonneg hD hv.1) hs.2).trans (mul_le_mul_of_nonneg_left hv.2 hD)
    nlinarith [sq_nonneg D]

/-- v2 Remark 5 (`arXiv_v2.tex:752–754`) for the gene-regulatory model `\eqref{eq_25}`: for
`0 < B` and `0 ≤ D`, the non-degenerate interval `Ω = [0, B / (D + 1)]` induces a positively
invariant domain `S ⊂ L^q(I)` for any graphon `W`. -/
theorem geneReg_positivelyInvariant {B D : ℝ} (hB : 0 < B) (hD : 0 ≤ D)
    (W : Graphon I (volume : Measure I)) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    IsPositivelyInvariantDomain 0 (B / (D + 1)) (by positivity)
      (geneRegSelf B) (geneRegCoupling D)
      (isSelfLipschitzOn_geneRegSelf 0 (B / (D + 1)) B)
      (isCouplingLipschitzOn_geneRegCoupling (by positivity) D) W q := by
  refine isPositivelyInvariantDomain_of_inward_pointwise (by positivity)
    (geneRegSelf B) (geneRegCoupling D)
    (isSelfLipschitzOn_geneRegSelf 0 (B / (D + 1)) B)
    (isCouplingLipschitzOn_geneRegCoupling (by positivity) D) W q ?_ ?_
  · intro s _ v _
    simp [geneRegSelf_apply, geneRegCoupling_apply]
  · intro s hs v _
    simp only [geneRegSelf_apply, geneRegCoupling_apply]
    let b : ℝ := B / (D + 1)
    have hb_nn : 0 ≤ b := by dsimp only [b]; positivity
    have hG : D * b ^ 2 / (1 + v ^ 2) ≤ D * b ^ 2 :=
      div_le_self (mul_nonneg hD (sq_nonneg b)) (le_add_of_nonneg_right (sq_nonneg v))
    have hsG : s * (D * b ^ 2 / (1 + v ^ 2)) ≤ D * b ^ 2 :=
      (mul_le_of_le_one_left (div_nonneg (mul_nonneg hD (sq_nonneg b)) (by linarith [sq_nonneg v]))
        hs.2).trans hG
    have hpoly : -B * b + D * b ^ 2 ≤ 0 := by
      have heq : -B * b + D * b ^ 2 = -(B ^ 2 / (D + 1) ^ 2) := by
        dsimp only [b]; have hD1 : D + 1 ≠ 0 := by linarith
        field_simp; ring
      rw [heq]
      exact neg_nonpos.mpr (by positivity)
    exact (add_le_add_right hsG (-B * b)).trans hpoly

/-- v2 Remark 5 (`arXiv_v2.tex:752–754`) for the generalized Lotka-Volterra model `\eqref{eq_51}`:
whenever `0 ≤ αTilde`, `0 ≤ D`, `M_deg < c`, and `D * graphonWeightedDegree W y ≤ M_deg` for all
`y : I`, `Ω = [0, αTilde / (c - M_deg)]` induces a positively invariant domain `S ⊂ L^q(I)`. -/
theorem glv_positivelyInvariant {αTilde c D M_deg : ℝ} (hα : 0 ≤ αTilde) (hD : 0 ≤ D)
    (hMc : M_deg < c) (W : Graphon I (volume : Measure I))
    (hW : ∀ y : I, D * graphonWeightedDegree W y ≤ M_deg)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    IsPositivelyInvariantDomain 0 (αTilde / (c - M_deg)) (div_nonneg hα (sub_nonneg.mpr hMc.le))
      (glvSelf αTilde c) (glvCoupling D)
      (isSelfLipschitzOn_glvSelf (div_nonneg hα (sub_nonneg.mpr hMc.le)) αTilde c)
      (isCouplingLipschitzOn_glvCoupling (div_nonneg hα (sub_nonneg.mpr hMc.le)) D) W q := by
  let b : ℝ := αTilde / (c - M_deg)
  have hb_nn : 0 ≤ b := div_nonneg hα (sub_nonneg.mpr hMc.le)
  refine isPositivelyInvariantDomain_of_inward_bounds hb_nn (glvSelf αTilde c) (glvCoupling D)
    (isSelfLipschitzOn_glvSelf hb_nn αTilde c) (isCouplingLipschitzOn_glvCoupling hb_nn D)
    W q 0 (D * b ^ 2) (fun v _ ↦ by simp [glvCoupling_apply]) (fun y ↦ by simp [glvSelf_apply])
    (fun v hv ↦ by
      simp only [glvCoupling_apply]
      calc D * b * v ≤ D * b * b := mul_le_mul_of_nonneg_left hv.2 (mul_nonneg hD hb_nn)
        _ = D * b ^ 2 := by ring)
    (fun y ↦ ?_)
  simp only [glvSelf_apply]
  have hWy : graphonWeightedDegree W y * (D * b ^ 2) ≤ M_deg * b ^ 2 :=
    (show graphonWeightedDegree W y * (D * b ^ 2) = (D * graphonWeightedDegree W y) * b ^ 2 by
      ring).symm ▸ mul_le_mul_of_nonneg_right (hW y) (sq_nonneg b)
  have hzero : αTilde * b - c * b ^ 2 + M_deg * b ^ 2 = 0 := by
    dsimp only [b]; have hne : c - M_deg ≠ 0 := sub_ne_zero.mpr hMc.ne'
    field_simp; ring
  linarith

/-- Concrete GLV positive invariance corollary on `erGraphon p` with paper parameters
`αTilde = 1 / 2`, `c = 11 / 10`, `0 ≤ D`, and `D * (p : ℝ) ≤ 1`, on `Ω = [0, 5]`. -/
theorem glv_positivelyInvariant_erGraphon (p : I) {D : ℝ} (hD : 0 ≤ D)
    (hDp : D * (p : ℝ) ≤ 1) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    IsPositivelyInvariantDomain 0 5 (by norm_num)
      (glvSelf (1 / 2) (11 / 10)) (glvCoupling D)
      (isSelfLipschitzOn_glvSelf (by norm_num) (1 / 2) (11 / 10))
      (isCouplingLipschitzOn_glvCoupling (by norm_num) D) (erGraphon p) q := by
  have hdeg : ∀ y : I, D * graphonWeightedDegree (erGraphon p) y ≤ 1 := fun y ↦ by
    rw [graphonWeightedDegree_def]
    simp only [erGraphon_apply, integral_const, smul_eq_mul, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_mul]
    exact hDp
  have h := glv_positivelyInvariant (αTilde := 1 / 2) (c := 11 / 10) (D := D) (M_deg := 1)
    (by norm_num) hD (by norm_num) (erGraphon p) hdeg q
  simpa only [show (1 / 2 : ℝ) / (11 / 10 - 1) = 5 by norm_num] using h

private lemma intervalIntegral_eq_of_eqOn_Ioo {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Ioo a b, f t = c) :
    IntervalIntegrable f volume a b ∧ ∫ t in a..b, f t = (b - a) * c := by
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ b := ae_iff.mpr (by simp)
  have hae : ∀ᵐ t : ℝ ∂volume, t ∈ uIoc a b → f t = c := by
    filter_upwards [hne] with t ht hmem
    rw [uIoc_of_le hab] at hmem
    exact hf t ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩
  have hint : IntervalIntegrable f volume a b :=
    (intervalIntegrable_const (c := c)).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr hae |>.mono fun _ h ↦ h.symm)
  have heq : ∫ t in a..b, f t = (b - a) * c := by
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]
  exact ⟨hint, heq⟩

/-- Exact weighted degree of `ringGraphon r` for `0 ≤ r ≤ 1 / 2`: `s(y) = 2 * r` for all
`y : I`. -/
theorem graphonWeightedDegree_ringGraphon {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (y : I) :
    graphonWeightedDegree (ringGraphon r) y = 2 * r := by
  let g : ℝ → ℝ := fun t ↦ if min |(y : ℝ) - t| (1 - |(y : ℝ) - t|) ≤ r then 1 else 0
  have hdeg_int : graphonWeightedDegree (ringGraphon r) y = ∫ t in (0 : ℝ)..1, g t := by
    rw [graphonWeightedDegree_def]
    calc ∫ y' : I, ringGraphon r y y' = ∫ y' : I, g (y' : ℝ) := by
          simp only [ringGraphon_apply, g]
      _ = ∫ t in (0 : ℝ)..1, g t := (TauCeti.intervalIntegral_eq_integral_unitInterval g).symm
  rw [hdeg_int]
  have hy0 : 0 ≤ (y : ℝ) := y.2.1
  have hy1 : (y : ℝ) ≤ 1 := y.2.2
  rcases lt_or_ge (y : ℝ) r with hy_lt | hy_ge
  · have h1 := intervalIntegral_eq_of_eqOn_Ioo (f := g) (a := 0) (b := (y : ℝ) + r) (c := 1)
      (by linarith) fun t ht ↦ by
        dsimp only [g]
        have hle : |(y : ℝ) - t| ≤ r := abs_sub_le_iff.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        split_ifs with h
        · rfl
        · exact (h ((min_le_left _ _).trans hle)).elim
    have h2 := intervalIntegral_eq_of_eqOn_Ioo (f := g)
      (a := (y : ℝ) + r) (b := (y : ℝ) + 1 - r) (c := 0) (by linarith) fun t ht ↦ by
        dsimp only [g]
        have habs : |(y : ℝ) - t| = t - (y : ℝ) := by
          rw [abs_sub_comm, abs_of_pos (by linarith [ht.1])]
        rw [habs]
        split_ifs with h
        · exact (not_le_of_gt (lt_min (by linarith [ht.1]) (by linarith [ht.2])) h).elim
        · rfl
    have h3 := intervalIntegral_eq_of_eqOn_Ioo (f := g) (a := (y : ℝ) + 1 - r) (b := 1) (c := 1)
      (by linarith) fun t ht ↦ by
        dsimp only [g]
        have habs : |(y : ℝ) - t| = t - (y : ℝ) := by
          rw [abs_sub_comm, abs_of_pos (by linarith [ht.1])]
        rw [habs]
        split_ifs with h
        · rfl
        · exact (h ((min_le_right _ _).trans (by linarith [ht.1]))).elim
    have h01 := intervalIntegral.integral_add_adjacent_intervals h1.1 h2.1
    have h02 := intervalIntegral.integral_add_adjacent_intervals (h1.1.trans h2.1) h3.1
    linarith [h1.2, h2.2, h3.2]
  · rcases le_or_gt (y : ℝ) (1 - r) with hy_mid | hy_gt
    · have h1 := intervalIntegral_eq_of_eqOn_Ioo (f := g) (a := 0) (b := (y : ℝ) - r) (c := 0)
        (by linarith) fun t ht ↦ by
          dsimp only [g]
          have habs : |(y : ℝ) - t| = (y : ℝ) - t := abs_of_nonneg (by linarith [ht.2])
          rw [habs]
          split_ifs with h
          · exact (not_le_of_gt (lt_min (by linarith [ht.2]) (by linarith [ht.1])) h).elim
          · rfl
      have h2 := intervalIntegral_eq_of_eqOn_Ioo (f := g)
        (a := (y : ℝ) - r) (b := (y : ℝ) + r) (c := 1) (by linarith) fun t ht ↦ by
          dsimp only [g]
          have hle : |(y : ℝ) - t| ≤ r :=
            abs_sub_le_iff.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
          split_ifs with h
          · rfl
          · exact (h ((min_le_left _ _).trans hle)).elim
      have h3 := intervalIntegral_eq_of_eqOn_Ioo (f := g) (a := (y : ℝ) + r) (b := 1) (c := 0)
        (by linarith) fun t ht ↦ by
          dsimp only [g]
          have habs : |(y : ℝ) - t| = t - (y : ℝ) := by
            rw [abs_sub_comm, abs_of_pos (by linarith [ht.1])]
          rw [habs]
          split_ifs with h
          · exact (not_le_of_gt (lt_min (by linarith [ht.1]) (by linarith [ht.2])) h).elim
          · rfl
      have h01 := intervalIntegral.integral_add_adjacent_intervals h1.1 h2.1
      have h02 := intervalIntegral.integral_add_adjacent_intervals (h1.1.trans h2.1) h3.1
      linarith [h1.2, h2.2, h3.2]
    · have h1 := intervalIntegral_eq_of_eqOn_Ioo (f := g)
        (a := 0) (b := (y : ℝ) - 1 + r) (c := 1) (by linarith) fun t ht ↦ by
          dsimp only [g]
          have habs : |(y : ℝ) - t| = (y : ℝ) - t := abs_of_nonneg (by linarith [ht.2])
          rw [habs]
          split_ifs with h
          · rfl
          · exact (h ((min_le_right _ _).trans (by linarith [ht.2]))).elim
      have h2 := intervalIntegral_eq_of_eqOn_Ioo (f := g)
        (a := (y : ℝ) - 1 + r) (b := (y : ℝ) - r) (c := 0) (by linarith) fun t ht ↦ by
          dsimp only [g]
          have habs : |(y : ℝ) - t| = (y : ℝ) - t := abs_of_nonneg (by linarith [ht.2])
          rw [habs]
          split_ifs with h
          · exact (not_le_of_gt (lt_min (by linarith [ht.2]) (by linarith [ht.1])) h).elim
          · rfl
      have h3 := intervalIntegral_eq_of_eqOn_Ioo (f := g) (a := (y : ℝ) - r) (b := 1) (c := 1)
        (by linarith) fun t ht ↦ by
          dsimp only [g]
          have hle : |(y : ℝ) - t| ≤ r :=
            abs_sub_le_iff.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
          split_ifs with h
          · rfl
          · exact (h ((min_le_left _ _).trans hle)).elim
      have h01 := intervalIntegral.integral_add_adjacent_intervals h1.1 h2.1
      have h02 := intervalIntegral.integral_add_adjacent_intervals (h1.1.trans h2.1) h3.1
      linarith [h1.2, h2.2, h3.2]

/-- Weighted degree of the paper's ring graphon `ringGraphon (1 / 3)` (`arXiv_v2.tex:781`):
`s(y) = 2 / 3` identically for all `y : I`. -/
theorem graphonWeightedDegree_ringGraphon_third (y : I) :
    graphonWeightedDegree (ringGraphon (1 / 3)) y = 2 / 3 := by
  simpa only [show (2 : ℝ) * (1 / 3) = 2 / 3 by norm_num] using
    graphonWeightedDegree_ringGraphon (r := 1 / 3) (by norm_num) (by norm_num) y

/-- Concrete GLV positive invariance corollary on `ringGraphon r` for arbitrary threshold `r : ℝ`:
whenever `0 ≤ αTilde`, `0 ≤ D`, and `D < c`, `Ω = [0, αTilde / (c - D)]` induces a positively
invariant domain `S ⊂ L^q(I)` since `graphonWeightedDegree (ringGraphon r) y ≤ 1`. -/
theorem glv_positivelyInvariant_ringGraphon (r : ℝ) {αTilde c D : ℝ} (hα : 0 ≤ αTilde)
    (hD : 0 ≤ D) (hDc : D < c) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    IsPositivelyInvariantDomain 0 (αTilde / (c - D))
      (div_nonneg hα (sub_nonneg.mpr hDc.le))
      (glvSelf αTilde c) (glvCoupling D)
      (isSelfLipschitzOn_glvSelf (div_nonneg hα (sub_nonneg.mpr hDc.le)) αTilde c)
      (isCouplingLipschitzOn_glvCoupling (div_nonneg hα (sub_nonneg.mpr hDc.le)) D)
      (ringGraphon r) q :=
  glv_positivelyInvariant hα hD hDc (ringGraphon r)
    (fun y ↦ mul_le_of_le_one_right hD (graphonWeightedDegree_le_one _ y)) q

/-- Concrete GLV positive invariance corollary on the paper's ring graphon `ringGraphon (1 / 3)`
(`arXiv_v2.tex:781`) with `αTilde = 1 / 2`, `c = 11 / 10`, `0 ≤ D`, and `D * (2 / 3) ≤ 1`,
on `Ω = [0, 5]`. -/
theorem glv_positivelyInvariant_ringGraphon_third {D : ℝ} (hD : 0 ≤ D)
    (hD_le : D * (2 / 3) ≤ 1) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    IsPositivelyInvariantDomain 0 5 (by norm_num)
      (glvSelf (1 / 2) (11 / 10)) (glvCoupling D)
      (isSelfLipschitzOn_glvSelf (by norm_num) (1 / 2) (11 / 10))
      (isCouplingLipschitzOn_glvCoupling (by norm_num) D) (ringGraphon (1 / 3)) q := by
  have hdeg : ∀ y : I, D * graphonWeightedDegree (ringGraphon (1 / 3)) y ≤ 1 := fun y ↦ by
    rw [graphonWeightedDegree_ringGraphon_third y]
    exact hD_le
  have h := glv_positivelyInvariant (αTilde := 1 / 2) (c := 11 / 10) (D := D) (M_deg := 1)
    (by norm_num) hD (by norm_num) (ringGraphon (1 / 3)) hdeg q
  simpa only [show (1 / 2 : ℝ) / (11 / 10 - 1) = 5 by norm_num] using h

/-- v2 Remark 5 (`arXiv_v2.tex:752–754`) for the mutualistic model `\eqref{eq_27}` with paper
parameters `B = 1 / 10, K = 5, cTilde = 1, dTilde = 5, E = 9 / 10, H = 1 / 10`: for `0 ≤ D`,
`Ω = [0, 10 + 2 * D]` induces a positively invariant domain `S ⊂ L^q(I)` for any graphon `W`. -/
theorem mutualistic_positivelyInvariant {D : ℝ} (hD : 0 ≤ D)
    (W : Graphon I (volume : Measure I)) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    IsPositivelyInvariantDomain 0 (10 + 2 * D) (by positivity)
      (mutualisticSelf (1 / 10) 5 1) (mutualisticCoupling D 5 (9 / 10) (1 / 10))
      (isSelfLipschitzOn_mutualisticSelf (1 / 10) 5 1 (by positivity))
      (isCouplingLipschitzOn_mutualisticCoupling D (by positivity) (by norm_num)
        (by norm_num) (by norm_num)) W q := by
  refine isPositivelyInvariantDomain_of_inward_pointwise (by positivity)
    (mutualisticSelf (1 / 10) 5 1) (mutualisticCoupling D 5 (9 / 10) (1 / 10))
    (isSelfLipschitzOn_mutualisticSelf (1 / 10) 5 1 (by positivity))
    (isCouplingLipschitzOn_mutualisticCoupling D (by positivity) (by norm_num)
      (by norm_num) (by norm_num)) W q
    (fun s _ v _ ↦ by simp [mutualisticSelf_apply, mutualisticCoupling_apply]) (fun s hs v hv ↦ ?_)
  simp only [mutualisticSelf_apply, mutualisticCoupling_apply]
  let b : ℝ := 10 + 2 * D
  have hb_pos : 0 < b := by dsimp only [b]; linarith
  have hG_nn : 0 ≤ D * b * v / (5 + 9 / 10 * b + 1 / 10 * v) :=
    div_nonneg (mul_nonneg (mul_nonneg hD hb_pos.le) hv.1) (by linarith [hv.1])
  have hG_le : D * b * v / (5 + 9 / 10 * b + 1 / 10 * v) ≤ 10 / 9 * D * b := by
    have h1 : D * b * v / (5 + 9 / 10 * b + 1 / 10 * v) ≤ D * b * b / (9 / 10 * b) :=
      div_le_div₀ (mul_nonneg (mul_nonneg hD hb_pos.le) hb_pos.le)
        (mul_le_mul_of_nonneg_left hv.2 (mul_nonneg hD hb_pos.le))
        (by positivity) (by linarith [hv.1])
    exact h1.trans_eq (by have hne : b ≠ 0 := hb_pos.ne'; field_simp)
  have hsG : s * (D * b * v / (5 + 9 / 10 * b + 1 / 10 * v)) ≤ 10 / 9 * D * b :=
    (mul_le_of_le_one_left hG_nn hs.2).trans hG_le
  have hpoly : 1 / 10 + b * (1 - b / 5) * (b / 1 - 1) + 10 / 9 * D * b ≤ 0 := by
    have heq : 1 / 10 + b * (1 - b / 5) * (b / 1 - 1) + 10 / 9 * D * b =
        -(899 / 10 + 566 / 9 * D + 764 / 45 * D ^ 2 + 8 / 5 * D ^ 3) := by
      dsimp only [b]; ring
    rw [heq]; exact neg_nonpos.mpr (by positivity)
  exact (add_le_add_right hsG _).trans hpoly

/-- v2 Remark 5 (`arXiv_v2.tex:752–754`) for the Wilson-Cowan model `\eqref{eq_29}`: for `0 ≤ D`
and arbitrary `μ, δ : ℝ`, `Ω = [0, max 8 D]` induces a positively invariant domain `S ⊂ L^q(I)`
for any graphon `W`. -/
theorem wilsonCowan_positivelyInvariant {D : ℝ} (hD : 0 ≤ D) (μ δ : ℝ)
    (W : Graphon I (volume : Measure I)) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    IsPositivelyInvariantDomain 0 (max 8 D) (le_max_of_le_left (by norm_num))
      wilsonCowanSelf (wilsonCowanCoupling D μ δ)
      (isSelfLipschitzOn_wilsonCowanSelf 0 (max 8 D))
      (isCouplingLipschitzOn_wilsonCowanCoupling 0 (max 8 D) D μ δ) W q := by
  refine isPositivelyInvariantDomain_of_inward_pointwise (le_max_of_le_left (by norm_num))
    wilsonCowanSelf (wilsonCowanCoupling D μ δ)
    (isSelfLipschitzOn_wilsonCowanSelf 0 (max 8 D))
    (isCouplingLipschitzOn_wilsonCowanCoupling 0 (max 8 D) D μ δ) W q ?_ ?_
  · intro s hs v _
    simp only [wilsonCowanSelf_apply, wilsonCowanCoupling_apply, neg_zero, zero_add]
    exact mul_nonneg hs.1 (div_nonneg hD (by positivity))
  · intro s hs v _
    simp only [wilsonCowanSelf_apply, wilsonCowanCoupling_apply]
    have hsG : s * (D / (1 + Real.exp (μ - δ * v))) ≤ D :=
      (mul_le_of_le_one_left (div_nonneg hD (by positivity)) hs.2).trans
        (div_le_self hD (le_add_of_nonneg_right (Real.exp_pos _).le))
    linarith [le_max_right (8 : ℝ) D]

end ModelsPositiveInvariance

/-! ### 4. End-to-End v2 Non-Vacuity Witness on the SIS + Modular Graphon Model -/

section NonVacuityWitness

private lemma isPositivelyInvariantDomain_congr_const {a b : ℝ} (hab : a ≤ b)
    (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf₁ Lf₂ LG₁ LG₂ : ℝ}
    (hf₁ : IsSelfLipschitzOn (Icc a b) f Lf₁) (hG₁ : IsCouplingLipschitzOn (Icc a b) G LG₁)
    (hf₂ : IsSelfLipschitzOn (Icc a b) f Lf₂) (hG₂ : IsCouplingLipschitzOn (Icc a b) G LG₂)
    (hLf : Lf₁ = Lf₂) (hLG : LG₁ = LG₂)
    (W : Graphon I (volume : Measure I)) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (h : IsPositivelyInvariantDomain a b hab f G hf₁ hG₁ W q) :
    IsPositivelyInvariantDomain a b hab f G hf₂ hG₂ W q := by
  subst hLf hLG; exact h

/-- End-to-end v2 non-vacuity witness instantiating bounded-domain Lipschitz continuity,
positive invariance, graphon assumptions, a non-constant step initial datum in `S`, v2 Theorem 1
(`theorem_1_exists_unique_invariant_conj` at `p = 2`), and v2 Remark 1
(`remark_1_uniform_linfty_bound`) on the non-globally-Lipschitz SIS model (`μ = 1`, `D = 2`) and
the two-community modular graphon (`γ = 1 / 3`, `pIn = 1 / 5`, `pOut = 1 / 100`). -/
theorem witness_v2_sis_modularGraphon :
    let W : Graphon I (volume : Measure I) :=
      modularGraphon (1 / 3) ⟨1 / 5, by norm_num, by norm_num⟩
        ⟨1 / 100, by norm_num, by norm_num⟩
    let g : Lp ℝ 2 (volume : Measure I) :=
      stepFunLp 2 (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1)
    ∃ (hf : IsSelfLipschitzOn (Icc (0 : ℝ) 1) (sisSelf 1) 1)
      (hG : IsCouplingLipschitzOn (Icc (0 : ℝ) 1) (sisCoupling 2) 4),
      ¬ (∃ LG, IsCouplingLipschitz (sisCoupling 2) LG) ∧
      IsPositivelyInvariantDomain 0 1 zero_le_one (sisSelf 1) (sisCoupling 2) hf hG W 2 ∧
      IsGraphonAEContinuous W ∧
      0 < ∫ p : I × I, W p.1 p.2 ∂((volume : Measure I).prod (volume : Measure I)) ∧
      MemLp (Function.uncurry ⇑W) 2 ((volume : Measure I).prod volume) ∧
      g ∈ invariantDomain (Icc (0 : ℝ) 1) 2 ∧
      (∀ c : ℝ, ¬ ((g : I → ℝ) =ᵐ[volume] fun _ ↦ c)) ∧
      (let x := graphonSolutionOn 0 1 zero_le_one (sisSelf 1) (sisCoupling 2) hf hG W 2 g
       IsGraphonSolutionOn (Icc 0 1) (sisSelf 1) (sisCoupling 2) W 2 1 g x ∧
       IsGraphonSolutionOnIci (Icc 0 1) (sisSelf 1) (sisCoupling 2) W 2 g x ∧
       (∀ y : ℝ → Lp ℝ 2 (volume : Measure I),
         IsGraphonSolutionOn (Icc 0 1) (sisSelf 1) (sisCoupling 2) W 2 1 g y →
           Set.EqOn y x (Icc 0 1)) ∧
       ContDiff ℝ 1 x ∧
       (∀ t ≥ (0 : ℝ), x t ∈ invariantDomain (Icc (0 : ℝ) 1) 2) ∧
       (∀ g₁ g₂ : Lp ℝ 2 (volume : Measure I), ∀ t : ℝ,
         dist (graphonSolutionOn 0 1 zero_le_one (sisSelf 1) (sisCoupling 2) hf hG W 2 g₁ t)
           (graphonSolutionOn 0 1 zero_le_one (sisSelf 1) (sisCoupling 2) hf hG W 2 g₂ t) ≤
             dist g₁ g₂ * Real.exp ((1 + 2 * 4) * |t|)) ∧
       (∀ t ∈ Icc (0 : ℝ) 1, eLpNorm (x t : I → ℝ) ∞ (volume : Measure I) ≤ 1)) := by
  intro W g
  have hf : IsSelfLipschitzOn (Icc (0 : ℝ) 1) (sisSelf 1) 1 := by
    simpa only [abs_one] using isSelfLipschitzOn_sisSelf 0 1 1
  have hG : IsCouplingLipschitzOn (Icc (0 : ℝ) 1) (sisCoupling 2) 4 := by
    simpa only [show |(2 : ℝ)| * 2 = 4 by norm_num] using
      isCouplingLipschitzOn_sisCoupling_Icc01 2
  have hinv_of : ∀ (q : ℝ≥0∞) [Fact (1 ≤ q)],
      IsPositivelyInvariantDomain 0 1 zero_le_one (sisSelf 1) (sisCoupling 2) hf hG W q :=
    fun q _ ↦ isPositivelyInvariantDomain_congr_const zero_le_one (sisSelf 1) (sisCoupling 2)
      (isSelfLipschitzOn_sisSelf 0 1 1) (isCouplingLipschitzOn_sisCoupling_Icc01 2) hf hG
      abs_one (by norm_num) W q
      (sis_positivelyInvariant (μ := 1) (D := 2) (by norm_num) (by norm_num) W q)
  have hinv2 := hinv_of 2
  have hg_mem : g ∈ invariantDomain (Icc (0 : ℝ) 1) 2 := by
    rw [mem_invariantDomain_iff]
    filter_upwards [coeFn_stepFunLp 2 (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1)] with y hy
    rw [hy, stepFun_apply]
    split_ifs <;> exact ⟨by norm_num, by norm_num⟩
  have hg_nonconst : ∀ c : ℝ, ¬ ((g : I → ℝ) =ᵐ[volume] fun _ ↦ c) := by
    intro c hc
    let u : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    have hcell : ∀ i : Fin 2, (2 : ℝ)⁻¹ * u i = (2 : ℝ)⁻¹ * c := fun i ↦ by
      let s : Set I := cellFin 2 ⁻¹' {i}
      have hs : MeasurableSet s := measurable_cellFin (measurableSet_singleton i)
      have hvol : (volume : Measure I).real s = (2 : ℝ)⁻¹ := by
        dsimp only [s]
        rw [measureReal_def, preimage_cellFin_singleton, volume_preimage_cellIdx i.isLt,
          ENNReal.toReal_inv, ENNReal.toReal_natCast]; norm_num
      have h1 : ∫ y in s, (g : I → ℝ) y = (2 : ℝ)⁻¹ * u i := by
        rw [setIntegral_congr_ae hs ((coeFn_stepFunLp 2 u).mono fun y hy _ ↦ hy)]
        exact setIntegral_cell_stepFun u i
      have h2 : ∫ y in s, (g : I → ℝ) y = (2 : ℝ)⁻¹ * c := by
        rw [setIntegral_congr_ae hs (hc.mono fun y hy _ ↦ hy), setIntegral_const, smul_eq_mul, hvol]
      exact h1.symm.trans h2
    have h0 := hcell 0; have h1 := hcell 1
    simp only [u, ↓reduceIte, Fin.isValue, one_ne_zero] at h0 h1; linarith
  have hq_fact : Fact (1 ≤ ENNReal.ofReal ((2 : ℝ) / (2 - 1))) :=
    fact_one_le_conjExponent (by norm_num)
  have hT1_conj :=
    theorem_1_exists_unique_invariant_conj zero_le_one (sisSelf 1) (sisCoupling 2) hf hG W
      (p := 2) le_rfl one_pos (hinv_of (ENNReal.ofReal ((2 : ℝ) / (2 - 1))))
  have hW_memLp : MemLp (Function.uncurry ⇑W) 2 ((volume : Measure I).prod volume) := by
    simpa only [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num] using hT1_conj.1
  have hT1 :=
    theorem_1_exists_unique_invariant_lq zero_le_one (sisSelf 1) (sisCoupling 2) hf hG W 2
      hinv2 one_pos
  have hx_sol := (hT1.1 g hg_mem).1
  have hR1 := remark_1_uniform_linfty_bound 0 1 (sisSelf 1) (sisCoupling 2) W 2 one_pos g
    (graphonSolutionOn 0 1 zero_le_one (sisSelf 1) (sisCoupling 2) hf hG W 2 g) hx_sol
  refine ⟨hf, hG, not_isCouplingLipschitz_sisCoupling (by norm_num), hinv2,
    isGraphonAEContinuous_modularGraphon _ _ _,
    integral_modularGraphon_pos (by norm_num) (by norm_num) (Or.inl (by norm_num)),
    hW_memLp, hg_mem, hg_nonconst, hx_sol, (hT1.1 g hg_mem).2, hT1.2.1 g hg_mem,
    hT1.2.2.1 g hg_mem, fun t ht ↦ hT1.2.2.2.1 g hg_mem t ht, hT1.2.2.2.2.1, fun t ht ↦ ?_⟩
  simpa only [abs_zero, abs_one, max_eq_right zero_le_one, ENNReal.ofReal_one] using
    hR1.2.1 t ht

end NonVacuityWitness

/-! ### 5. Sharpness Counterexamples for Invariant-Domain Hypotheses (Section 5.1 / Remark 5) -/

section SharpnessCounterexamples

open scoped InnerProductSpace

private lemma deriv_nonpos_of_nonpos_on_nonneg {φ : ℝ → ℝ} {d : ℝ} (h0 : φ 0 = 0)
    (hd : HasDerivAt φ d 0) (hnonpos : ∀ t ≥ 0, φ t ≤ 0) : d ≤ 0 := by
  rw [hasDerivAt_iff_tendsto_slope] at hd
  have hle : nhdsWithin (0 : ℝ) (Ioi 0) ≤ nhdsWithin (0 : ℝ) ({0}ᶜ : Set ℝ) :=
    nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht
  have hlim : Filter.Tendsto (slope φ 0) (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds d) :=
    hd.mono_left hle
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), slope φ 0 t ≤ 0 :=
    eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
      rw [slope_def_field, h0, sub_zero, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg (hnonpos t ht.le) ht.le
  exact le_of_tendsto hlim hev

private lemma deriv_nonneg_of_nonneg_on_nonneg {φ : ℝ → ℝ} {d : ℝ} (h0 : φ 0 = 0)
    (hd : HasDerivAt φ d 0) (hnonneg : ∀ t ≥ 0, 0 ≤ φ t) : 0 ≤ d := by
  rw [hasDerivAt_iff_tendsto_slope] at hd
  have hle : nhdsWithin (0 : ℝ) (Ioi 0) ≤ nhdsWithin (0 : ℝ) ({0}ᶜ : Set ℝ) :=
    nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht
  have hlim : Filter.Tendsto (slope φ 0) (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds d) :=
    hd.mono_left hle
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), 0 ≤ slope φ 0 t :=
    eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
      rw [slope_def_field, h0, sub_zero, sub_zero]
      exact div_nonneg (hnonneg t ht.le) ht.le
  exact ge_of_tendsto hlim hev

private lemma hasDerivAt_inner_sub_graphonSolutionOn {a b : ℝ} (hab : a ≤ b)
    (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitzOn (Icc a b) f Lf) (hG : IsCouplingLipschitzOn (Icc a b) G LG)
    (W : Graphon I (volume : Measure I)) {g : Lp ℝ 2 (volume : Measure I)}
    (hg : g ∈ invariantDomain (Icc a b) 2) (ψ : Lp ℝ 2 (volume : Measure I)) :
    HasDerivAt
      (fun t ↦ ⟪ψ, graphonSolution (extendSelfIcc a b f) (extendCouplingIcc a b G)
        (isSelfLipschitz_extendSelfIcc hab hf) (isCouplingLipschitz_extendCouplingIcc hab hG)
        W 2 g t - g⟫_ℝ)
      (∫ y : I, (ψ : I → ℝ) y * graphonRHSMap f G W g y) 0 := by
  have hderiv_x : HasDerivAt
      (fun t ↦ graphonSolution (extendSelfIcc a b f) (extendCouplingIcc a b G)
        (isSelfLipschitz_extendSelfIcc hab hf) (isCouplingLipschitz_extendCouplingIcc hab hG)
        W 2 g t - g)
      (graphonRHSLp (extendSelfIcc a b f) (extendCouplingIcc a b G)
        (isSelfLipschitz_extendSelfIcc hab hf) (isCouplingLipschitz_extendCouplingIcc hab hG)
        W 2 g) 0 := by
    have h := (hasDerivAt_graphonSolution (extendSelfIcc a b f) (extendCouplingIcc a b G)
      (isSelfLipschitz_extendSelfIcc hab hf) (isCouplingLipschitz_extendCouplingIcc hab hG)
      W 2 g 0).sub_const g
    rwa [graphonSolution_zero] at h
  have hL := (innerSL ℝ ψ).hasFDerivAt.comp_hasDerivAt 0 hderiv_x
  have hval : (innerSL ℝ ψ)
      (graphonRHSLp (extendSelfIcc a b f) (extendCouplingIcc a b G)
        (isSelfLipschitz_extendSelfIcc hab hf) (isCouplingLipschitz_extendCouplingIcc hab hG)
        W 2 g) = ∫ y : I, (ψ : I → ℝ) y * graphonRHSMap f G W g y := by
    rw [innerSL_apply_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_graphonRHSLp (extendSelfIcc a b f) (extendCouplingIcc a b G)
        (isSelfLipschitz_extendSelfIcc hab hf) (isCouplingLipschitz_extendCouplingIcc hab hG)
        W 2 g, graphonRHSMap_congr_invariant f G W hg] with y hy1 hy2
    rw [RCLike.inner_apply, conj_trivial, mul_comm, hy1, hy2]
  simpa only [Function.comp_def, innerSL_apply_apply, hval] using hL

private lemma integral_piecewise_third (f : I → ℝ) {c₁ c₂ : ℝ}
    (h1 : ∀ y : I, (y : ℝ) < 1 / 3 → f y = c₁)
    (h2 : ∀ y : I, 1 / 3 ≤ (y : ℝ) → f y = c₂) :
    ∫ y : I, f y = (1 / 3 : ℝ) * c₁ + (2 / 3 : ℝ) * c₂ := by
  let b₀ : I := ⟨1 / 3, by norm_num, by norm_num⟩
  have hdisj : f = fun y : I ↦ (Iio b₀).indicator (fun _ ↦ c₁) y +
      (Ici b₀).indicator (fun _ ↦ c₂) y := by
    funext y
    by_cases hy : (y : ℝ) < 1 / 3
    · have hy1 : y ∈ Iio b₀ := hy
      have hy2 : y ∉ Ici b₀ := not_le_of_gt hy
      rw [Set.indicator_of_mem hy1, Set.indicator_of_notMem hy2, add_zero, h1 y hy]
    · have hy' : 1 / 3 ≤ (y : ℝ) := le_of_not_gt hy
      have hy1 : y ∉ Iio b₀ := not_lt_of_ge hy'
      have hy2 : y ∈ Ici b₀ := hy'
      rw [Set.indicator_of_notMem hy1, Set.indicator_of_mem hy2, zero_add, h2 y hy']
  have hint1 : Integrable ((Iio b₀).indicator (fun _ : I ↦ c₁)) volume :=
    (integrable_const c₁).indicator measurableSet_Iio
  have hint2 : Integrable ((Ici b₀).indicator (fun _ : I ↦ c₂)) volume :=
    (integrable_const c₂).indicator measurableSet_Ici
  rw [hdisj, integral_add hint1 hint2, integral_indicator_const _ measurableSet_Iio,
    integral_indicator_const _ measurableSet_Ici, smul_eq_mul, smul_eq_mul, measureReal_def,
    measureReal_def, unitInterval.volume_Iio, unitInterval.volume_Ici,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  norm_num [b₀]

private lemma bipartite_third_lt_lt {y y' : I} (hy : (y : ℝ) < 1 / 3) (hy' : (y' : ℝ) < 1 / 3) :
    bipartiteGraphon (1 / 3) ⟨1 / 10, by norm_num, by norm_num⟩ y y' = 0 := by
  rw [bipartiteGraphon_apply]
  exact ite_eq_right_iff.mpr fun h ↦ by rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith

private lemma bipartite_third_lt_ge {y y' : I} (hy : (y : ℝ) < 1 / 3) (hy' : 1 / 3 ≤ (y' : ℝ)) :
    bipartiteGraphon (1 / 3) ⟨1 / 10, by norm_num, by norm_num⟩ y y' = 1 / 10 := by
  rw [bipartiteGraphon_apply]
  exact ite_eq_left_iff.mpr fun h ↦ (h (Or.inl ⟨hy, hy'⟩)).elim

private lemma bipartite_third_ge_lt {y y' : I} (hy : 1 / 3 ≤ (y : ℝ)) (hy' : (y' : ℝ) < 1 / 3) :
    bipartiteGraphon (1 / 3) ⟨1 / 10, by norm_num, by norm_num⟩ y y' = 1 / 10 := by
  rw [bipartiteGraphon_apply]
  exact ite_eq_left_iff.mpr fun h ↦ (h (Or.inr ⟨hy', hy⟩)).elim

private lemma bipartite_third_ge_ge {y y' : I} (hy : 1 / 3 ≤ (y : ℝ)) (hy' : 1 / 3 ≤ (y' : ℝ)) :
    bipartiteGraphon (1 / 3) ⟨1 / 10, by norm_num, by norm_num⟩ y y' = 0 := by
  rw [bipartiteGraphon_apply]
  exact ite_eq_right_iff.mpr fun h ↦ by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith

private lemma graphonRHSMap_bipartite_const_glv (c : ℝ) (g : Lp ℝ 2 (volume : Measure I))
    (hg : (g : I → ℝ) =ᵐ[volume] fun _ ↦ c) {y : I} (hyg : (g : I → ℝ) y = c) :
    graphonRHSMap (glvSelf (1 / 2) (11 / 10)) (glvCoupling 21)
        (bipartiteGraphon (1 / 3) ⟨1 / 10, by norm_num, by norm_num⟩) g y =
      if (y : ℝ) < 1 / 3 then (1 / 2) * c + (3 / 10) * c ^ 2
      else (1 / 2) * c - (2 / 5) * c ^ 2 := by
  let W : Graphon I (volume : Measure I) :=
    bipartiteGraphon (1 / 3) ⟨1 / 10, by norm_num, by norm_num⟩
  rw [graphonRHSMap_def, graphonCouplingMap_def]
  dsimp only
  have hcongr : (fun y' : I ↦ W y y' * glvCoupling 21 (g y) (g y')) =ᵐ[volume]
      fun y' : I ↦ W y y' * (21 * c * c) := by
    filter_upwards [hg] with y' hy'
    rw [hyg, hy', glvCoupling_apply]
  rw [integral_congr_ae hcongr, hyg, glvSelf_apply]
  by_cases hy : (y : ℝ) < 1 / 3
  · have hcoupl : ∫ y' : I, W y y' * (21 * c * c) = (7 / 5) * c ^ 2 := by
      have hint := integral_piecewise_third (fun y' : I ↦ W y y' * (21 * c * c)) (c₁ := 0)
        (c₂ := (1 / 10 : ℝ) * (21 * c * c))
        (fun y' hy' ↦ by dsimp only [W]; rw [bipartite_third_lt_lt hy hy', zero_mul])
        (fun y' hy' ↦ by dsimp only [W]; rw [bipartite_third_lt_ge hy hy'])
      linarith
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hy).elim), hcoupl]
    ring
  · have hy' : 1 / 3 ≤ (y : ℝ) := le_of_not_gt hy
    have hcoupl : ∫ y' : I, W y y' * (21 * c * c) = (7 / 10) * c ^ 2 := by
      have hint := integral_piecewise_third (fun y' : I ↦ W y y' * (21 * c * c))
        (c₁ := (1 / 10 : ℝ) * (21 * c * c)) (c₂ := 0)
        (fun y₀ hy₀ ↦ by dsimp only [W]; rw [bipartite_third_ge_lt hy' hy₀])
        (fun y₀ hy₀ ↦ by dsimp only [W]; rw [bipartite_third_ge_ge hy' hy₀, zero_mul])
      linarith
    rw [ite_eq_right_iff.mpr (fun h ↦ (hy h).elim), hcoupl]
    ring

/-- Case-1 sharpness counterexample for `glv_positivelyInvariant` (`arXiv_v2.tex:723`):
for the paper's bipartite graphon `W = bipartiteGraphon (1 / 3) (1 / 10)` (`p = 1 / 10`,
`γ = 1 / 3`), principal eigenvalue `α = Real.sqrt 2 / 30` with strictly positive normalized
eigenfunction `a_bip`, and `D = 21`, the spectral condition `0 ≤ D * α < 1 < 11 / 10 = c` holds,
yet NO nondegenerate interval `[a, b]` (`a < b`) induces a positively invariant domain in `L^2(I)`
because `D * s(y) = 7 / 5 > 11 / 10` on `[0, 1 / 3)`. -/
theorem glv_bipartite_no_nondegenerate_invariant_interval :
    let W : Graphon I (volume : Measure I) :=
      bipartiteGraphon (1 / 3) ⟨1 / 10, by norm_num, by norm_num⟩
    let α : ℝ := Real.sqrt 2 / 30
    let D : ℝ := 21
    ∃ a_bip : I → ℝ,
      (IsGraphonEigenpair W α a_bip ∧ ∀ y : I, 0 < a_bip y) ∧
      (0 ≤ D * α ∧ D * α < 1 ∧ D * α < 11 / 10) ∧
      (∀ (a b : ℝ) (hab : a < b),
        ¬ IsPositivelyInvariantDomain a b hab.le
          (glvSelf (1 / 2) (11 / 10)) (glvCoupling 21)
          (isSelfLipschitzOn_glvSelf_Icc a b (1 / 2) (11 / 10))
          (isCouplingLipschitzOn_glvCoupling_Icc a b 21) W 2) := by
  intro W α D
  let s2 : ℝ := Real.sqrt 2
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_gt1 : 1 < s2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs2_lt2 : s2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  let c₁ : ℝ := 3 * (s2 - 1)
  let c₂ : ℝ := 3 * (2 - s2) / 2
  let a_bip : I → ℝ := fun y ↦ if (y : ℝ) < 1 / 3 then c₁ else c₂
  refine ⟨a_bip, ?_, ?_, ?_⟩
  · have hc1_pos : 0 < c₁ := by dsimp only [c₁]; linarith
    have hc2_pos : 0 < c₂ := by dsimp only [c₂]; linarith
    have ha_pos : ∀ y : I, 0 < a_bip y := fun y ↦ by
      dsimp only [a_bip]
      split_ifs <;> assumption
    have ha_meas : Measurable a_bip :=
      Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const)
        measurable_const measurable_const
    have ha_int : Integrable a_bip volume :=
      Integrable.of_bound ha_meas.aestronglyMeasurable (max c₁ c₂) (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (ha_pos y)]
        dsimp only [a_bip]
        split_ifs
        · exact le_max_left _ _
        · exact le_max_right _ _)
    have ha_norm : ∫ y : I, a_bip y = 1 := by
      have h := integral_piecewise_third a_bip (c₁ := c₁) (c₂ := c₂)
        (fun y hy ↦ by dsimp only [a_bip]; exact ite_eq_left_iff.mpr fun h ↦ (h hy).elim)
        (fun y hy ↦ by dsimp only [a_bip]; exact ite_eq_right_iff.mpr fun h ↦ by linarith)
      dsimp only [c₁, c₂] at h
      linarith
    have ha_eig : ∀ᵐ y' : I ∂volume, ∫ y : I, W y y' * a_bip y = α * a_bip y' := by
      refine Filter.Eventually.of_forall fun y' ↦ ?_
      by_cases hy' : (y' : ℝ) < 1 / 3
      · have h := integral_piecewise_third (fun y : I ↦ W y y' * a_bip y) (c₁ := 0)
          (c₂ := (1 / 10 : ℝ) * c₂)
          (fun y hy ↦ by dsimp only [W]; rw [bipartite_third_lt_lt hy hy', zero_mul])
          (fun y hy ↦ by
            dsimp only [W, a_bip]
            rw [bipartite_third_ge_lt hy hy', ite_eq_right_iff.mpr fun h ↦ by linarith])
        rw [h]
        have heq : a_bip y' = c₁ := by
          dsimp only [a_bip]; exact ite_eq_left_iff.mpr fun h ↦ (h hy').elim
        rw [heq]
        dsimp only [α, c₁, c₂, s2]
        nlinarith [hs2_sq]
      · have hy'_ge : 1 / 3 ≤ (y' : ℝ) := le_of_not_gt hy'
        have h := integral_piecewise_third (fun y : I ↦ W y y' * a_bip y)
          (c₁ := (1 / 10 : ℝ) * c₁) (c₂ := 0)
          (fun y hy ↦ by
            dsimp only [W, a_bip]
            rw [bipartite_third_lt_ge hy hy'_ge, ite_eq_left_iff.mpr fun h ↦ (h hy).elim])
          (fun y hy ↦ by dsimp only [W]; rw [bipartite_third_ge_ge hy hy'_ge, zero_mul])
        rw [h]
        have heq : a_bip y' = c₂ := by
          dsimp only [a_bip]; exact ite_eq_right_iff.mpr fun h ↦ (hy' h).elim
        rw [heq]
        dsimp only [α, c₁, c₂, s2]
        nlinarith [hs2_sq]
    exact ⟨(isGraphonEigenpair_iff W α a_bip).mpr ⟨ha_int, ha_norm, ha_eig⟩, ha_pos⟩
  · have hs2_lt_10_7 : s2 < 10 / 7 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hDα_nn : 0 ≤ D * α := by dsimp only [D, α]; positivity
    have hDα_lt1 : D * α < 1 := by dsimp only [D, α]; linarith
    exact ⟨hDα_nn, hDα_lt1, by linarith⟩
  · intro a b hab hinv
    rw [isPositivelyInvariantDomain_iff] at hinv
    let b₀ : I := ⟨1 / 3, by norm_num, by norm_num⟩
    by_cases hb : 0 < b
    · let g : Lp ℝ 2 (volume : Measure I) := Lp.const 2 volume b
      have hg_ae : (g : I → ℝ) =ᵐ[volume] fun _ ↦ b := Lp.coeFn_const 2 volume b
      have hg_mem : g ∈ invariantDomain (Icc a b) 2 := by
        rw [mem_invariantDomain_iff]
        filter_upwards [hg_ae] with y hy
        rw [hy]
        exact ⟨hab.le, le_rfl⟩
      let ψ : Lp ℝ 2 (volume : Measure I) :=
        indicatorConstLp 2 measurableSet_Iio (measure_ne_top volume (Iio b₀)) (1 : ℝ)
      have hψ_ae : (ψ : I → ℝ) =ᵐ[volume] (Iio b₀).indicator (fun _ ↦ (1 : ℝ)) :=
        indicatorConstLp_coeFn
      let x := graphonSolution (extendSelfIcc a b (glvSelf (1 / 2) (11 / 10)))
        (extendCouplingIcc a b (glvCoupling 21))
        (isSelfLipschitz_extendSelfIcc hab.le (isSelfLipschitzOn_glvSelf_Icc a b (1 / 2) (11 / 10)))
        (isCouplingLipschitz_extendCouplingIcc hab.le
          (isCouplingLipschitzOn_glvCoupling_Icc a b 21))
        W 2 g
      have hd := hasDerivAt_inner_sub_graphonSolutionOn hab.le (glvSelf (1 / 2) (11 / 10))
        (glvCoupling 21) (isSelfLipschitzOn_glvSelf_Icc a b (1 / 2) (11 / 10))
        (isCouplingLipschitzOn_glvCoupling_Icc a b 21) W hg_mem ψ
      have hd_val : ∫ y : I, (ψ : I → ℝ) y *
          graphonRHSMap (glvSelf (1 / 2) (11 / 10)) (glvCoupling 21) W g y =
          (1 / 3 : ℝ) * ((1 / 2) * b + (3 / 10) * b ^ 2) := by
        let rhs0 : ℝ := (1 / 2) * b + (3 / 10) * b ^ 2
        have hcongr : (fun y : I ↦ (ψ : I → ℝ) y *
              graphonRHSMap (glvSelf (1 / 2) (11 / 10)) (glvCoupling 21) W g y) =ᵐ[volume]
            fun y : I ↦ if (y : ℝ) < 1 / 3 then rhs0 else 0 := by
          filter_upwards [hψ_ae, hg_ae] with y hyψ hyg
          rw [hyψ]
          by_cases hy : (y : ℝ) < 1 / 3
          · have hy_mem : y ∈ Iio b₀ := hy
            rw [Set.indicator_of_mem hy_mem, one_mul,
              graphonRHSMap_bipartite_const_glv b g hg_ae hyg,
              ite_eq_left_iff.mpr fun h ↦ (h hy).elim,
              ite_eq_left_iff.mpr fun h ↦ (h hy).elim]
          · have hy_nmem : y ∉ Iio b₀ := fun h ↦ hy h
            rw [Set.indicator_of_notMem hy_nmem, zero_mul,
              ite_eq_right_iff.mpr fun h ↦ (hy h).elim]
        rw [integral_congr_ae hcongr,
          integral_piecewise_third (fun y : I ↦ if (y : ℝ) < 1 / 3 then rhs0 else 0)
            (c₁ := rhs0) (c₂ := 0)
            (fun _ h ↦ ite_eq_left_iff.mpr fun h' ↦ (h' h).elim)
            (fun _ h ↦ ite_eq_right_iff.mpr fun h' ↦ by linarith)]
        ring
      have hnonpos : ∀ t ≥ (0 : ℝ), ⟪ψ, x t - g⟫_ℝ ≤ 0 := fun t ht ↦ by
        have hxt : x t ∈ invariantDomain (Icc a b) 2 := hinv g hg_mem t ht
        rw [mem_invariantDomain_iff] at hxt
        rw [L2.inner_def]
        refine integral_nonpos_of_ae ?_
        filter_upwards [hψ_ae, Lp.coeFn_sub (x t) g, hxt, hg_ae] with y hyψ hsub hxt_y hyg
        change _ ≤ (0 : ℝ)
        rw [RCLike.inner_apply, conj_trivial, hsub, Pi.sub_apply, hyg, hyψ, mul_comm]
        by_cases hy : y ∈ Iio b₀
        · rw [Set.indicator_of_mem hy, one_mul]
          linarith [hxt_y.2]
        · rw [Set.indicator_of_notMem hy, zero_mul]
      have h0 : ⟪ψ, x 0 - g⟫_ℝ = 0 := by
        simp only [x, graphonSolution_zero, sub_self, inner_zero_right]
      have hle : ∫ y : I, (ψ : I → ℝ) y *
          graphonRHSMap (glvSelf (1 / 2) (11 / 10)) (glvCoupling 21) W g y ≤ 0 :=
        deriv_nonpos_of_nonpos_on_nonneg h0 hd hnonpos
      rw [hd_val] at hle
      nlinarith [sq_nonneg b]
    · have ha_neg : a < 0 := by linarith
      let g : Lp ℝ 2 (volume : Measure I) := Lp.const 2 volume a
      have hg_ae : (g : I → ℝ) =ᵐ[volume] fun _ ↦ a := Lp.coeFn_const 2 volume a
      have hg_mem : g ∈ invariantDomain (Icc a b) 2 := by
        rw [mem_invariantDomain_iff]
        filter_upwards [hg_ae] with y hy
        rw [hy]
        exact ⟨le_rfl, hab.le⟩
      let ψ : Lp ℝ 2 (volume : Measure I) :=
        indicatorConstLp 2 measurableSet_Ici (measure_ne_top volume (Ici b₀)) (1 : ℝ)
      have hψ_ae : (ψ : I → ℝ) =ᵐ[volume] (Ici b₀).indicator (fun _ ↦ (1 : ℝ)) :=
        indicatorConstLp_coeFn
      let x := graphonSolution (extendSelfIcc a b (glvSelf (1 / 2) (11 / 10)))
        (extendCouplingIcc a b (glvCoupling 21))
        (isSelfLipschitz_extendSelfIcc hab.le (isSelfLipschitzOn_glvSelf_Icc a b (1 / 2) (11 / 10)))
        (isCouplingLipschitz_extendCouplingIcc hab.le
          (isCouplingLipschitzOn_glvCoupling_Icc a b 21))
        W 2 g
      have hd := hasDerivAt_inner_sub_graphonSolutionOn hab.le (glvSelf (1 / 2) (11 / 10))
        (glvCoupling 21) (isSelfLipschitzOn_glvSelf_Icc a b (1 / 2) (11 / 10))
        (isCouplingLipschitzOn_glvCoupling_Icc a b 21) W hg_mem ψ
      have hd_val : ∫ y : I, (ψ : I → ℝ) y *
          graphonRHSMap (glvSelf (1 / 2) (11 / 10)) (glvCoupling 21) W g y =
          (2 / 3 : ℝ) * ((1 / 2) * a - (2 / 5) * a ^ 2) := by
        let rhs0 : ℝ := (1 / 2) * a - (2 / 5) * a ^ 2
        have hcongr : (fun y : I ↦ (ψ : I → ℝ) y *
              graphonRHSMap (glvSelf (1 / 2) (11 / 10)) (glvCoupling 21) W g y) =ᵐ[volume]
            fun y : I ↦ if (y : ℝ) < 1 / 3 then 0 else rhs0 := by
          filter_upwards [hψ_ae, hg_ae] with y hyψ hyg
          rw [hyψ]
          by_cases hy : (y : ℝ) < 1 / 3
          · have hy_nmem : y ∉ Ici b₀ := not_le_of_gt hy
            rw [Set.indicator_of_notMem hy_nmem, zero_mul,
              ite_eq_left_iff.mpr fun h ↦ (h hy).elim]
          · have hy_mem : y ∈ Ici b₀ := le_of_not_gt hy
            rw [Set.indicator_of_mem hy_mem, one_mul,
              graphonRHSMap_bipartite_const_glv a g hg_ae hyg,
              ite_eq_right_iff.mpr fun h ↦ (hy h).elim,
              ite_eq_right_iff.mpr fun h ↦ (hy h).elim]
        rw [integral_congr_ae hcongr,
          integral_piecewise_third (fun y : I ↦ if (y : ℝ) < 1 / 3 then 0 else rhs0)
            (c₁ := 0) (c₂ := rhs0)
            (fun _ h ↦ ite_eq_left_iff.mpr fun h' ↦ (h' h).elim)
            (fun _ h ↦ ite_eq_right_iff.mpr fun h' ↦ by linarith)]
        ring
      have hnonneg : ∀ t ≥ (0 : ℝ), 0 ≤ ⟪ψ, x t - g⟫_ℝ := fun t ht ↦ by
        have hxt : x t ∈ invariantDomain (Icc a b) 2 := hinv g hg_mem t ht
        rw [mem_invariantDomain_iff] at hxt
        rw [L2.inner_def]
        refine integral_nonneg_of_ae ?_
        filter_upwards [hψ_ae, Lp.coeFn_sub (x t) g, hxt, hg_ae] with y hyψ hsub hxt_y hyg
        change (0 : ℝ) ≤ _
        rw [RCLike.inner_apply, conj_trivial, hsub, Pi.sub_apply, hyg, hyψ, mul_comm]
        by_cases hy : y ∈ Ici b₀
        · rw [Set.indicator_of_mem hy, one_mul]
          linarith [hxt_y.1]
        · rw [Set.indicator_of_notMem hy, zero_mul]
      have h0 : ⟪ψ, x 0 - g⟫_ℝ = 0 := by
        simp only [x, graphonSolution_zero, sub_self, inner_zero_right]
      have hge : 0 ≤ ∫ y : I, (ψ : I → ℝ) y *
          graphonRHSMap (glvSelf (1 / 2) (11 / 10)) (glvCoupling 21) W g y :=
        deriv_nonneg_of_nonneg_on_nonneg h0 hd hnonneg
      rw [hd_val] at hge
      nlinarith [sq_nonneg a]

/-- Case-1 sharpness counterexample for `geneReg_positivelyInvariant` (`arXiv_v2.tex:714`):
for `W = erGraphon 1`, `B = 1`, `D = 1`, no interval `[a, b]` with `a ≤ 0` and `10 ≤ b`
(covering the paper's upper initialization `x(0) = 10`) induces a positively invariant domain in
`L^2(I)` (unlike `[0, 1 / 2]` from `geneReg_positivelyInvariant`), witnessed by the two-block
step initial condition `b` on `[0, 1 / 2)` and `0` on `[1 / 2, 1]`. -/
theorem geneReg_ten_not_in_invariant_box :
    let W : Graphon I (volume : Measure I) := erGraphon 1
    ∀ (a b : ℝ) (ha : a ≤ 0) (hb : 10 ≤ b),
      ¬ IsPositivelyInvariantDomain a b (by linarith)
        (geneRegSelf 1) (geneRegCoupling 1)
        (isSelfLipschitzOn_geneRegSelf a b 1)
        (isCouplingLipschitzOn_geneRegCoupling_Icc a b 1) W 2 := by
  intro W a b ha hb hinv
  rw [isPositivelyInvariantDomain_iff] at hinv
  have hab : a ≤ b := by linarith
  let u : Fin 2 → ℝ := fun i ↦ if i = 0 then b else 0
  let g : Lp ℝ 2 (volume : Measure I) := stepFunLp 2 u
  have hg_ae : (g : I → ℝ) =ᵐ[volume] stepFun u := coeFn_stepFunLp 2 u
  have hg_mem : g ∈ invariantDomain (Icc a b) 2 := by
    rw [mem_invariantDomain_iff]
    filter_upwards [hg_ae] with y hy
    rw [hy, stepFun_apply]
    dsimp only [u]
    split_ifs <;> exact ⟨by linarith, by linarith⟩
  let v₀ : Fin 2 → ℝ := Pi.single 0 1
  let ψ : Lp ℝ 2 (volume : Measure I) := stepFunLp 2 v₀
  have hψ_ae : (ψ : I → ℝ) =ᵐ[volume] stepFun v₀ := coeFn_stepFunLp 2 v₀
  let x := graphonSolution (extendSelfIcc a b (geneRegSelf 1))
    (extendCouplingIcc a b (geneRegCoupling 1))
    (isSelfLipschitz_extendSelfIcc hab (isSelfLipschitzOn_geneRegSelf a b 1))
    (isCouplingLipschitz_extendCouplingIcc hab (isCouplingLipschitzOn_geneRegCoupling_Icc a b 1))
    W 2 g
  have hd := hasDerivAt_inner_sub_graphonSolutionOn hab (geneRegSelf 1) (geneRegCoupling 1)
    (isSelfLipschitzOn_geneRegSelf a b 1) (isCouplingLipschitzOn_geneRegCoupling_Icc a b 1)
    W hg_mem ψ
  have hd_val : ∫ y : I, (ψ : I → ℝ) y *
      graphonRHSMap (geneRegSelf 1) (geneRegCoupling 1) W g y =
      (2 : ℝ)⁻¹ * (-b + (2 : ℝ)⁻¹ * (b ^ 2 / (1 + b ^ 2) + b ^ 2)) := by
    have hcongr : (fun y : I ↦ (ψ : I → ℝ) y *
          graphonRHSMap (geneRegSelf 1) (geneRegCoupling 1) W g y) =ᵐ[volume]
        stepFun (fun i : Fin 2 ↦ v₀ i * (-u i + (2 : ℝ)⁻¹ * (u i ^ 2 / (1 + b ^ 2) +
          u i ^ 2))) := by
      filter_upwards [hψ_ae, hg_ae] with y hyψ hyg
      rw [hyψ, graphonRHSMap_def, graphonCouplingMap_def]
      dsimp only
      rw [hyg, geneRegSelf_apply]
      have hsub : (fun y' : I ↦ W y y' * geneRegCoupling 1 (stepFun u y) (g y')) =ᵐ[volume]
          stepFun (fun j : Fin 2 ↦ (stepFun u y) ^ 2 / (1 + u j ^ 2)) := by
        filter_upwards [hg_ae] with y' hy'
        rw [hy', erGraphon_apply, geneRegCoupling_apply]
        simp only [Set.Icc.coe_one, one_mul, stepFun_apply]
      have hcoup : ∫ y' : I, W y y' * geneRegCoupling 1 (stepFun u y) (g y') =
          (2 : ℝ)⁻¹ * (stepFun u y ^ 2 / (1 + b ^ 2) + stepFun u y ^ 2) := by
        rw [integral_congr_ae hsub, integral_stepFun, Fin.sum_univ_two]
        simp [u]
      rw [hcoup, stepFun_apply, stepFun_apply, stepFun_apply]
      ring
    rw [integral_congr_ae hcongr, integral_stepFun, Fin.sum_univ_two]
    simp [v₀, u]
  have hnonpos : ∀ t ≥ (0 : ℝ), ⟪ψ, x t - g⟫_ℝ ≤ 0 := fun t ht ↦ by
    have hxt : x t ∈ invariantDomain (Icc a b) 2 := hinv g hg_mem t ht
    rw [mem_invariantDomain_iff] at hxt
    rw [L2.inner_def]
    refine integral_nonpos_of_ae ?_
    filter_upwards [hψ_ae, Lp.coeFn_sub (x t) g, hxt, hg_ae] with y hyψ hsub hxt_y hyg
    change _ ≤ (0 : ℝ)
    rw [RCLike.inner_apply, conj_trivial, hsub, Pi.sub_apply, hyg, hyψ, stepFun_apply,
      stepFun_apply, mul_comm]
    by_cases hcell : cellFin 2 y = 0
    · simp only [v₀, u, hcell, Fin.isValue, Pi.single_eq_same, ↓reduceIte, one_mul]
      linarith [hxt_y.2]
    · simp [v₀, Pi.single_eq_of_ne hcell]
  have h0 : ⟪ψ, x 0 - g⟫_ℝ = 0 := by
    simp only [x, graphonSolution_zero, sub_self, inner_zero_right]
  have hle : ∫ y : I, (ψ : I → ℝ) y *
      graphonRHSMap (geneRegSelf 1) (geneRegCoupling 1) W g y ≤ 0 :=
    deriv_nonpos_of_nonpos_on_nonneg h0 hd hnonpos
  rw [hd_val] at hle
  have hpos_frac : 0 ≤ b ^ 2 / (1 + b ^ 2) := by positivity
  nlinarith [sq_nonneg b]

end SharpnessCounterexamples

end Papers.arxiv_2503_17268
