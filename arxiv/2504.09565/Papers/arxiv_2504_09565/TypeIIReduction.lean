module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borui Miao, Yi Zhu, "Zero-energy Edge
   States of Tight-Binding Models for Generalized Honeycomb-Structured Materials",
   arXiv:2504.09565 (v2), https://arxiv.org/abs/2504.09565. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09565.TypeIISymmetry
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Type-II Kernel Splitting, $v$-Reduction, and $3 \times 3$ Transfer Matrices

Symmetric kernel splitting $\ker \widehat{H}_{\mathrm{II}}(k) = \ker_A \oplus \ker_B$,
$\widehat{R}(k)$-invariant reduction, phase-reduced system `eqn:ZeroIIEdgeR`, and $3 \times 3$
transfer matrices $Q_{A,n}(k), Q_{B,n}(k), Q(b, \varepsilon, k)$ with determinants and
invertibility in Borui Miao and Yi Zhu, *Zero-energy Edge States of Tight-Binding Models for
Generalized Honeycomb-Structured Materials* (`arXiv:2504.09565v2`,
`Manuscript_rev2.tex`, Section 4 and Subsection 4.1,
`L997–1152`).

## Main declarations

* `Papers.«arxiv-2504.09565».kerIISubA`, `Papers.«arxiv-2504.09565».kerIISubB`,
  `Papers.«arxiv-2504.09565».ker_hamII_eq_sup`,
  `Papers.«arxiv-2504.09565».exists_fixed_typeIITimeRev_of_mem_kerII`: sublattice splitting of
  $\ker \widehat{H}_{\mathrm{II}}(k)$ and $\widehat{R}(k)$-invariant reduction.
* `Papers.«arxiv-2504.09565».vReduceII`, `Papers.«arxiv-2504.09565».SolvesZeroIIEdgeRA`,
  `Papers.«arxiv-2504.09565».SolvesZeroIIEdgeRB`,
  `Papers.«arxiv-2504.09565».SolvesZeroIIEdgeR`,
  `Papers.«arxiv-2504.09565».mem_ker_hamII_iff_solvesZeroIIEdgeR`: phase reduction `L1016–1042`.
* `Papers.«arxiv-2504.09565».qMatA`, `Papers.«arxiv-2504.09565».qMatB`,
  `Papers.«arxiv-2504.09565».qMat`, `Papers.«arxiv-2504.09565».qMatAM1`,
  `Papers.«arxiv-2504.09565».qMatAM2`, `Papers.«arxiv-2504.09565».qMatB0`,
  `Papers.«arxiv-2504.09565».qMatBM1`: $3 \times 3$ transfer matrices and boundary blocks with
  exact determinants and invertibility for $\cos(k/2) \ne 0$.

## Source correspondence

Corresponds to `Manuscript_rev2.tex`, Section 4
(`\label{sec:TypeII}`):
- `L997–1043`: `kerIISubA`, `kerIISubB`, `vReduceII`, `SolvesZeroIIEdgeR`
  (`\label{eqn:Inversion}`, `\label{eqn:ZeroIIEdgeR}`).
- `L1070–1152`: `qMatA`, `qMatB`, `qMat`, `qMatAM1`–`qMatBM1`, determinants and invertibility.

## Formalization notes

Lines `L1045, 1070, 1073, 1096, 1105–1152` (`Manuscript_rev2.tex`, `arXiv:2504.09565v2`) state
$k \in [-\pi, \pi)$ while $\det Q(b, \varepsilon, k) = -2 \cos(k/2)$ vanishes at $k = -\pi$
(`not_isUnit_qMat_neg_pi`), so transfer-matrix invertibility holds for $\cos(k/2) \ne 0$
(in particular $k \in (-\pi, \pi)$).
-/

public section

noncomputable section

open Complex Matrix
open scoped ENNReal InnerProduct InnerProductSpace lp

namespace Papers.arxiv_2504_09565

/-! ### 1. Phase-exponential helpers -/

private lemma star_cexp_I_mul_real (x : ℝ) :
    star (Complex.exp (Complex.I * (x : ℂ))) = Complex.exp (-Complex.I * (x : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp

private lemma cexp_half_add_neg_half (k : ℂ) :
    Complex.exp (Complex.I * k / 2) + Complex.exp (-Complex.I * k / 2) =
      2 * Complex.cos (k / 2) := by
  rw [Complex.cos]
  have h1 : Complex.I * k / 2 = (k / 2) * Complex.I := by ring
  have h2 : -Complex.I * k / 2 = -(k / 2) * Complex.I := by ring
  rw [h1, h2]
  ring

private lemma cexp_half_mul_neg_half (k : ℂ) :
    Complex.exp (Complex.I * k / 2) * Complex.exp (-Complex.I * k / 2) = 1 := by
  rw [← Complex.exp_add]
  convert Complex.exp_zero using 2
  ring

/-! ### 2. Symmetric kernel splitting and $v$-reduction -/

/-- Zero-energy eigenspace of $\widehat{H}_{\mathrm{II}}(k)$ supported on $\{3, 4, 5\}$
(paper sublattices $\{4, 5, 6\}$). -/
def kerIISubA (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) : Submodule ℂ EdgeState where
  carrier := {w | w ∈ LinearMap.ker (hamII bPlus δPlus bMinus δMinus c k).toLinearMap ∧
    ∀ n : ℤ, w n 0 = 0 ∧ w n 1 = 0 ∧ w n 2 = 0}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ ↦ ⟨rfl, rfl, rfl⟩⟩
  add_mem' := by
    rintro u v ⟨hu, hu0⟩ ⟨hv, hv0⟩
    refine ⟨Submodule.add_mem _ hu hv, fun n ↦ ?_⟩
    simp [(hu0 n).1, (hv0 n).1, (hu0 n).2.1, (hv0 n).2.1, (hu0 n).2.2, (hv0 n).2.2]
  smul_mem' := by
    rintro c' u ⟨hu, hu0⟩
    refine ⟨Submodule.smul_mem _ c' hu, fun n ↦ ?_⟩
    simp [(hu0 n).1, (hu0 n).2.1, (hu0 n).2.2]

/-- Zero-energy eigenspace of $\widehat{H}_{\mathrm{II}}(k)$ supported on $\{0, 1, 2\}$
(paper sublattices $\{1, 2, 3\}$). -/
def kerIISubB (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) : Submodule ℂ EdgeState where
  carrier := {w | w ∈ LinearMap.ker (hamII bPlus δPlus bMinus δMinus c k).toLinearMap ∧
    ∀ n : ℤ, w n 3 = 0 ∧ w n 4 = 0 ∧ w n 5 = 0}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ ↦ ⟨rfl, rfl, rfl⟩⟩
  add_mem' := by
    rintro u v ⟨hu, hu0⟩ ⟨hv, hv0⟩
    refine ⟨Submodule.add_mem _ hu hv, fun n ↦ ?_⟩
    simp [(hu0 n).1, (hv0 n).1, (hu0 n).2.1, (hv0 n).2.1, (hu0 n).2.2, (hv0 n).2.2]
  smul_mem' := by
    rintro c' u ⟨hu, hu0⟩
    refine ⟨Submodule.smul_mem _ c' hu, fun n ↦ ?_⟩
    simp [(hu0 n).1, (hu0 n).2.1, (hu0 n).2.2]

/-- Membership characterization for `kerIISubA`: $\widehat{H}_{\mathrm{II}}(k) w = 0$ and
vanishing on sublattices $\{0, 1, 2\}$. -/
@[simp]
theorem mem_kerIISubA_iff (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) (w : EdgeState) :
    w ∈ kerIISubA bPlus δPlus bMinus δMinus c k ↔
      hamII bPlus δPlus bMinus δMinus c k w = 0 ∧
        ∀ n : ℤ, w n 0 = 0 ∧ w n 1 = 0 ∧ w n 2 = 0 := by
  unfold kerIISubA; rfl

/-- Membership characterization for `kerIISubB`: $\widehat{H}_{\mathrm{II}}(k) w = 0$ and
vanishing on sublattices $\{3, 4, 5\}$. -/
@[simp]
theorem mem_kerIISubB_iff (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) (w : EdgeState) :
    w ∈ kerIISubB bPlus δPlus bMinus δMinus c k ↔
      hamII bPlus δPlus bMinus δMinus c k w = 0 ∧
        ∀ n : ℤ, w n 3 = 0 ∧ w n 4 = 0 ∧ w n 5 = 0 := by
  unfold kerIISubB; rfl

/-- The sublattice zero-energy eigenspaces `kerIISubA` and `kerIISubB` are disjoint. -/
theorem disjoint_kerIISubA_kerIISubB (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) :
    Disjoint (kerIISubA bPlus δPlus bMinus δMinus c k)
      (kerIISubB bPlus δPlus bMinus δMinus c k) := by
  rw [disjoint_iff]
  ext w
  simp only [Submodule.mem_inf, mem_kerIISubA_iff, mem_kerIISubB_iff, Submodule.mem_bot]
  constructor
  · rintro ⟨⟨_, hA⟩, ⟨_, hB⟩⟩
    ext n j
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hA n).1
    · exact (hA n).2.1
    · exact (hA n).2.2
    · exact (hB n).1
    · exact (hB n).2.1
    · exact (hB n).2.2
  · rintro rfl
    simp

/-- Sublattice splitting $\ker \widehat{H}_{\mathrm{II}}(k) = \ker_A \oplus \ker_B$. -/
theorem ker_hamII_eq_sup (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) :
    LinearMap.ker (hamII bPlus δPlus bMinus δMinus c k).toLinearMap =
      kerIISubA bPlus δPlus bMinus δMinus c k ⊔ kerIISubB bPlus δPlus bMinus δMinus c k := by
  apply le_antisymm
  · intro w hw
    rw [LinearMap.mem_ker] at hw
    change hamII bPlus δPlus bMinus δMinus c k w = 0 at hw
    let wA : EdgeState := (1 / 2 : ℂ) • (w - edgeSiteChiralV w)
    let wB : EdgeState := (1 / 2 : ℂ) • (w + edgeSiteChiralV w)
    have hsum : wA + wB = w := by dsimp [wA, wB]; module
    have hkerV : hamII bPlus δPlus bMinus δMinus c k (edgeSiteChiralV w) = 0 := by
      rw [hamII_anticomm_siteChiralV, hw, map_zero, neg_zero]
    have hwA : wA ∈ kerIISubA bPlus δPlus bMinus δMinus c k := by
      rw [mem_kerIISubA_iff]
      refine ⟨by dsimp [wA]; rw [map_smul, map_sub, hw, hkerV, sub_zero, smul_zero], fun n ↦ ?_⟩
      refine ⟨?_, ?_, ?_⟩
      · change (1 / 2 : ℂ) * (w n 0 - edgeSiteChiralV w n 0) = 0; simp [siteChiralV_apply]
      · change (1 / 2 : ℂ) * (w n 1 - edgeSiteChiralV w n 1) = 0; simp [siteChiralV_apply]
      · change (1 / 2 : ℂ) * (w n 2 - edgeSiteChiralV w n 2) = 0; simp [siteChiralV_apply]
    have hwB : wB ∈ kerIISubB bPlus δPlus bMinus δMinus c k := by
      rw [mem_kerIISubB_iff]
      refine ⟨by dsimp [wB]; rw [map_smul, map_add, hw, hkerV, add_zero, smul_zero], fun n ↦ ?_⟩
      refine ⟨?_, ?_, ?_⟩
      · change (1 / 2 : ℂ) * (w n 3 + edgeSiteChiralV w n 3) = 0; simp [siteChiralV_apply]
      · change (1 / 2 : ℂ) * (w n 4 + edgeSiteChiralV w n 4) = 0; simp [siteChiralV_apply]
      · change (1 / 2 : ℂ) * (w n 5 + edgeSiteChiralV w n 5) = 0; simp [siteChiralV_apply]
    rw [← hsum]
    exact Submodule.add_mem_sup hwA hwB
  · refine sup_le ?_ ?_
    · exact fun w hw ↦ ((mem_kerIISubA_iff _ _ _ _ _ _ _).mp hw).1
    · exact fun w hw ↦ ((mem_kerIISubB_iff _ _ _ _ _ _ _).mp hw).1

/-- Spatial reflection `unitaryFlipII` maps `kerIISubB` at $-k$ with swapped parameters onto
`kerIISubA` at $k$. -/
theorem unitaryFlipII_mem_kerIISubA_iff (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ)
    (w : EdgeState) :
    unitaryFlipII w ∈ kerIISubA bPlus δPlus bMinus δMinus c k ↔
      w ∈ kerIISubB bMinus δMinus bPlus δPlus c (-k) := by
  have hconj : hamII bPlus δPlus bMinus δMinus c k (unitaryFlipII w) =
      unitaryFlipII (hamII bMinus δMinus bPlus δPlus c (-k) w) := by
    simpa [neg_neg] using (unitaryFlipII_conj_hamII bMinus δMinus bPlus δPlus c (-k) w).symm
  simp only [mem_kerIISubA_iff, mem_kerIISubB_iff, hconj]
  constructor
  · rintro ⟨hker, hsup⟩
    refine ⟨unitaryFlipII.injective (by simpa using hker), fun n ↦ ?_⟩
    have hn := hsup (-1 - n)
    simp only [unitaryFlipII_apply, show -1 - (-1 - n) = n by omega] at hn
    exact ⟨hn.2.2, hn.2.1, hn.1⟩
  · rintro ⟨hker, hsup⟩
    refine ⟨by rw [hker, map_zero], fun n ↦ ?_⟩
    have hn := hsup (-1 - n)
    simp only [unitaryFlipII_apply]
    exact ⟨hn.2.2, hn.2.1, hn.1⟩

/-- Spatial reflection `unitaryFlipII` maps `kerIISubA` at $-k$ with swapped parameters onto
`kerIISubB` at $k$. -/
theorem unitaryFlipII_mem_kerIISubB_iff (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ)
    (w : EdgeState) :
    unitaryFlipII w ∈ kerIISubB bPlus δPlus bMinus δMinus c k ↔
      w ∈ kerIISubA bMinus δMinus bPlus δPlus c (-k) := by
  simpa [unitaryFlipII_involutive, neg_neg] using
    (unitaryFlipII_mem_kerIISubA_iff bMinus δMinus bPlus δPlus c (-k) (unitaryFlipII w)).symm

/-- Time-reversal symmetry `typeIITimeRev k` preserves `kerIISubA` for real $k$. -/
theorem typeIITimeRev_mem_kerIISubA (bPlus δPlus bMinus δMinus c k : ℝ) {w : EdgeState}
    (hw : w ∈ kerIISubA bPlus δPlus bMinus δMinus c (k : ℂ)) :
    typeIITimeRev k w ∈ kerIISubA bPlus δPlus bMinus δMinus c (k : ℂ) := by
  rw [mem_kerIISubA_iff] at hw ⊢
  refine ⟨by rw [hamII_comm_typeIITimeRev, hw.1, typeIITimeRev_zero], fun n ↦ ?_⟩
  refine ⟨?_, ?_, ?_⟩ <;> simp [(hw.2 n).1, (hw.2 n).2.1, (hw.2 n).2.2]

/-- Time-reversal symmetry `typeIITimeRev k` preserves `kerIISubB` for real $k$. -/
theorem typeIITimeRev_mem_kerIISubB (bPlus δPlus bMinus δMinus c k : ℝ) {w : EdgeState}
    (hw : w ∈ kerIISubB bPlus δPlus bMinus δMinus c (k : ℂ)) :
    typeIITimeRev k w ∈ kerIISubB bPlus δPlus bMinus δMinus c (k : ℂ) := by
  rw [mem_kerIISubB_iff] at hw ⊢
  refine ⟨by rw [hamII_comm_typeIITimeRev, hw.1, typeIITimeRev_zero], fun n ↦ ?_⟩
  refine ⟨?_, ?_, ?_⟩ <;> simp [(hw.2 n).1, (hw.2 n).2.1, (hw.2 n).2.2]

private lemma typeIITimeRev_add_fixed (k : ℝ) (w : EdgeState) :
    typeIITimeRev k (w + typeIITimeRev k w) = w + typeIITimeRev k w := by
  rw [typeIITimeRev_add, typeIITimeRev_involutive, add_comm]

private lemma typeIITimeRev_i_sub_fixed (k : ℝ) (w : EdgeState) :
    typeIITimeRev k (Complex.I • (w - typeIITimeRev k w)) =
      Complex.I • (w - typeIITimeRev k w) := by
  rw [typeIITimeRev_smul, typeIITimeRev_sub, typeIITimeRev_involutive]
  have hI : star Complex.I = -Complex.I := by simp
  rw [hI, neg_smul, ← smul_neg, neg_sub]

private lemma fixed_parts_ne_zero {w : EdgeState} (hw : w ≠ 0) (k : ℝ) :
    w + typeIITimeRev k w ≠ 0 ∨ Complex.I • (w - typeIITimeRev k w) ≠ 0 := by
  by_contra h
  push Not at h
  have hsub : w - typeIITimeRev k w = 0 := smul_right_injective EdgeState Complex.I_ne_zero (by
    simpa using h.2)
  have h2 : (2 : ℂ) • w = 0 := by
    have hsum := congrArg₂ (· + ·) h.1 hsub
    simpa [two_smul] using hsum
  exact hw (by simpa using h2)

/-- Every nonzero element of `kerIISubA` or `kerIISubB` yields a nonzero $\widehat{R}(k)$-fixed
element in the same sublattice kernel. -/
theorem exists_fixed_typeIITimeRev_of_mem_kerII (bPlus δPlus bMinus δMinus c k : ℝ) :
    (∀ w ∈ kerIISubA bPlus δPlus bMinus δMinus c (k : ℂ), w ≠ 0 →
      ∃ w₀ ∈ kerIISubA bPlus δPlus bMinus δMinus c (k : ℂ),
        w₀ ≠ 0 ∧ typeIITimeRev k w₀ = w₀ ∧
        (w₀ = w + typeIITimeRev k w ∨ w₀ = Complex.I • (w - typeIITimeRev k w))) ∧
    (∀ w ∈ kerIISubB bPlus δPlus bMinus δMinus c (k : ℂ), w ≠ 0 →
      ∃ w₀ ∈ kerIISubB bPlus δPlus bMinus δMinus c (k : ℂ),
        w₀ ≠ 0 ∧ typeIITimeRev k w₀ = w₀ ∧
        (w₀ = w + typeIITimeRev k w ∨ w₀ = Complex.I • (w - typeIITimeRev k w))) := by
  refine ⟨fun w hw hne ↦ ?_, fun w hw hne ↦ ?_⟩
  · have hRw := typeIITimeRev_mem_kerIISubA bPlus δPlus bMinus δMinus c k hw
    rcases fixed_parts_ne_zero hne k with h1 | h2
    · exact ⟨w + typeIITimeRev k w, Submodule.add_mem _ hw hRw, h1,
        typeIITimeRev_add_fixed k w, Or.inl rfl⟩
    · exact ⟨Complex.I • (w - typeIITimeRev k w),
        Submodule.smul_mem _ _ (Submodule.sub_mem _ hw hRw), h2,
        typeIITimeRev_i_sub_fixed k w, Or.inr rfl⟩
  · have hRw := typeIITimeRev_mem_kerIISubB bPlus δPlus bMinus δMinus c k hw
    rcases fixed_parts_ne_zero hne k with h1 | h2
    · exact ⟨w + typeIITimeRev k w, Submodule.add_mem _ hw hRw, h1,
        typeIITimeRev_add_fixed k w, Or.inl rfl⟩
    · exact ⟨Complex.I • (w - typeIITimeRev k w),
        Submodule.smul_mem _ _ (Submodule.sub_mem _ hw hRw), h2,
        typeIITimeRev_i_sub_fixed k w, Or.inr rfl⟩

/-- Phase-reduced amplitude `v_{j,n} = e^{-i n k / 2} w_{j,n}`. -/
def vReduceII (k : ℝ) (w : EdgeState) (n : ℤ) (j : Fin 6) : ℂ :=
  Complex.exp (-Complex.I * (n : ℂ) * (k : ℂ) / 2) * w n j

/-- Definition unfolding for `vReduceII`: $v_{j,n} = e^{-i n k / 2} w_{j,n}$. -/
@[simp]
theorem vReduceII_apply (k : ℝ) (w : EdgeState) (n : ℤ) (j : Fin 6) :
    vReduceII k w n j = Complex.exp (-Complex.I * (n : ℂ) * (k : ℂ) / 2) * w n j := by
  unfold vReduceII; rfl

/-- Inversion formula recovering $w_{j,n} = e^{i n k / 2} v_{j,n}$ from `vReduceII`. -/
theorem eq_exp_mul_vReduceII (k : ℝ) (w : EdgeState) (n : ℤ) (j : Fin 6) :
    w n j = Complex.exp (Complex.I * (n : ℂ) * (k : ℂ) / 2) * vReduceII k w n j := by
  rw [vReduceII_apply, ← mul_assoc, ← Complex.exp_add]
  have h0 : Complex.I * (n : ℂ) * (k : ℂ) / 2 + -Complex.I * (n : ℂ) * (k : ℂ) / 2 = 0 := by
    ring
  rw [h0, Complex.exp_zero, one_mul]

private lemma typeIITimeRev_vReduceII_coord (k : ℝ) (w : EdgeState) (n : ℤ) (j : Fin 6) :
    typeIITimeRev k w n j =
      Complex.exp (Complex.I * (n : ℂ) * (k : ℂ) / 2) *
        star (vReduceII k w n (swapTypeII j)) := by
  rw [typeIITimeRev_apply, eq_exp_mul_vReduceII k w n (swapTypeII j), star_mul]
  have hs : star (Complex.exp (Complex.I * (n : ℂ) * (k : ℂ) / 2)) =
      Complex.exp (-Complex.I * (n : ℂ) * (k : ℂ) / 2) := by
    have h : Complex.I * (n : ℂ) * (k : ℂ) / 2 = Complex.I * (((n : ℝ) * k / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [h, star_cexp_I_mul_real]
    congr 1; push_cast; ring
  have he : Complex.exp (Complex.I * (n : ℂ) * (k : ℂ)) *
      Complex.exp (-Complex.I * (n : ℂ) * (k : ℂ) / 2) =
      Complex.exp (Complex.I * (n : ℂ) * (k : ℂ) / 2) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hs]
  linear_combination star (vReduceII k w n (swapTypeII j)) * he

/-- On $A$-supported states, $\widehat{R}(k)$-invariance holds iff
$v_{5,n} = \overline{v_{3,n}}$ and $\mathrm{Im}\, v_{4,n} = 0$ for all $n \in \mathbb{Z}$. -/
theorem typeIITimeRev_eq_self_iff_vReduceII_A (k : ℝ) (w : EdgeState)
    (hsupp : ∀ n : ℤ, w n 0 = 0 ∧ w n 1 = 0 ∧ w n 2 = 0) :
    typeIITimeRev k w = w ↔
      ∀ n : ℤ, vReduceII k w n 5 = star (vReduceII k w n 3) ∧
        (vReduceII k w n 4).im = 0 := by
  constructor
  · intro hfix n
    have h5 : typeIITimeRev k w n 5 = w n 5 := congrArg (fun u : EdgeState ↦ u n 5) hfix
    have h4 : typeIITimeRev k w n 4 = w n 4 := congrArg (fun u : EdgeState ↦ u n 4) hfix
    rw [typeIITimeRev_vReduceII_coord, eq_exp_mul_vReduceII k w n 5, swapTypeII_five] at h5
    rw [typeIITimeRev_vReduceII_coord, eq_exp_mul_vReduceII k w n 4, swapTypeII_four] at h4
    have hexp : Complex.exp (Complex.I * (n : ℂ) * (k : ℂ) / 2) ≠ 0 := Complex.exp_ne_zero _
    refine ⟨(mul_left_cancel₀ hexp h5).symm, Complex.conj_eq_iff_im.mp ?_⟩
    exact mul_left_cancel₀ hexp h4
  · intro hv
    ext n j
    rw [typeIITimeRev_vReduceII_coord, eq_exp_mul_vReduceII k w n j]
    congr 1
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · simp [(hsupp n).1, (hsupp n).2.2]
    · simp [(hsupp n).2.1]
    · simp [(hsupp n).1, (hsupp n).2.2]
    · rw [swapTypeII_three, (hv n).1, star_star]
    · rw [swapTypeII_four, Complex.star_def, Complex.conj_eq_iff_im.mpr (hv n).2]
    · rw [swapTypeII_five, (hv n).1]

/-- On $B$-supported states, $\widehat{R}(k)$-invariance holds iff
$v_{2,n} = \overline{v_{0,n}}$ and $\mathrm{Im}\, v_{1,n} = 0$ for all $n \in \mathbb{Z}$. -/
theorem typeIITimeRev_eq_self_iff_vReduceII_B (k : ℝ) (w : EdgeState)
    (hsupp : ∀ n : ℤ, w n 3 = 0 ∧ w n 4 = 0 ∧ w n 5 = 0) :
    typeIITimeRev k w = w ↔
      ∀ n : ℤ, vReduceII k w n 2 = star (vReduceII k w n 0) ∧
        (vReduceII k w n 1).im = 0 := by
  constructor
  · intro hfix n
    have h2 : typeIITimeRev k w n 2 = w n 2 := congrArg (fun u : EdgeState ↦ u n 2) hfix
    have h1 : typeIITimeRev k w n 1 = w n 1 := congrArg (fun u : EdgeState ↦ u n 1) hfix
    rw [typeIITimeRev_vReduceII_coord, eq_exp_mul_vReduceII k w n 2, swapTypeII_two] at h2
    rw [typeIITimeRev_vReduceII_coord, eq_exp_mul_vReduceII k w n 1, swapTypeII_one] at h1
    have hexp : Complex.exp (Complex.I * (n : ℂ) * (k : ℂ) / 2) ≠ 0 := Complex.exp_ne_zero _
    refine ⟨(mul_left_cancel₀ hexp h2).symm, Complex.conj_eq_iff_im.mp ?_⟩
    exact mul_left_cancel₀ hexp h1
  · intro hv
    ext n j
    rw [typeIITimeRev_vReduceII_coord, eq_exp_mul_vReduceII k w n j]
    congr 1
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · rw [swapTypeII_zero, (hv n).1, star_star]
    · rw [swapTypeII_one, Complex.star_def, Complex.conj_eq_iff_im.mpr (hv n).2]
    · rw [swapTypeII_two, (hv n).1]
    · simp [(hsupp n).1, (hsupp n).2.2]
    · simp [(hsupp n).2.1]
    · simp [(hsupp n).1, (hsupp n).2.2]

/-- Reduced zero-energy equations for the $A$-sublattice ($j \in \{3,4,5\}$). -/
def SolvesZeroIIEdgeRA (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ)
    (v : ℤ → Fin 6 → ℂ) : Prop :=
  ∀ n : ℤ,
    (-(bII bPlus bMinus n : ℂ) * v n 3 - (bII bPlus bMinus n : ℂ) * v n 4 -
      (cII bPlus δPlus bMinus δMinus c n : ℂ) * Complex.exp (-Complex.I * k / 2) *
        star (v (n + 1) 3) = 0) ∧
    (-(bII bPlus bMinus n : ℂ) * v n 3 -
      (dII bPlus δPlus bMinus δMinus c (n - 2) : ℂ) * v (n - 2) 4 -
      (bII bPlus bMinus n : ℂ) * star (v n 3) = 0) ∧
    (-(cII bPlus δPlus bMinus δMinus c n : ℂ) * Complex.exp (Complex.I * k / 2) * v (n + 1) 3 -
      (bII bPlus bMinus n : ℂ) * v n 4 - (bII bPlus bMinus n : ℂ) * star (v n 3) = 0)

/-- Reduced zero-energy equations for the $B$-sublattice ($j \in \{0,1,2\}$). -/
def SolvesZeroIIEdgeRB (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ)
    (v : ℤ → Fin 6 → ℂ) : Prop :=
  ∀ n : ℤ,
    (-(bII bPlus bMinus n : ℂ) * v n 0 - (bII bPlus bMinus n : ℂ) * v n 1 -
      (cII bPlus δPlus bMinus δMinus c (n - 1) : ℂ) * Complex.exp (-Complex.I * k / 2) *
        star (v (n - 1) 0) = 0) ∧
    (-(bII bPlus bMinus n : ℂ) * v n 0 -
      (dII bPlus δPlus bMinus δMinus c n : ℂ) * v (n + 2) 1 -
      (bII bPlus bMinus n : ℂ) * star (v n 0) = 0) ∧
    (-(cII bPlus δPlus bMinus δMinus c (n - 1) : ℂ) * Complex.exp (Complex.I * k / 2) *
      v (n - 1) 0 - (bII bPlus bMinus n : ℂ) * v n 1 -
      (bII bPlus bMinus n : ℂ) * star (v n 0) = 0)

/-- Full reduced zero-energy system `eqn:ZeroIIEdgeR`. -/
def SolvesZeroIIEdgeR (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ)
    (v : ℤ → Fin 6 → ℂ) : Prop :=
  SolvesZeroIIEdgeRA bPlus δPlus bMinus δMinus c k v ∧
    SolvesZeroIIEdgeRB bPlus δPlus bMinus δMinus c k v

/-- Unfolded characterization of the reduced $A$-sublattice system `SolvesZeroIIEdgeRA`. -/
theorem solvesZeroIIEdgeRA_iff (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ)
    (v : ℤ → Fin 6 → ℂ) :
    SolvesZeroIIEdgeRA bPlus δPlus bMinus δMinus c k v ↔
      ∀ n : ℤ,
        (-(bII bPlus bMinus n : ℂ) * v n 3 - (bII bPlus bMinus n : ℂ) * v n 4 -
          (cII bPlus δPlus bMinus δMinus c n : ℂ) * Complex.exp (-Complex.I * k / 2) *
            star (v (n + 1) 3) = 0) ∧
        (-(bII bPlus bMinus n : ℂ) * v n 3 -
          (dII bPlus δPlus bMinus δMinus c (n - 2) : ℂ) * v (n - 2) 4 -
          (bII bPlus bMinus n : ℂ) * star (v n 3) = 0) ∧
        (-(cII bPlus δPlus bMinus δMinus c n : ℂ) * Complex.exp (Complex.I * k / 2) *
          v (n + 1) 3 - (bII bPlus bMinus n : ℂ) * v n 4 -
          (bII bPlus bMinus n : ℂ) * star (v n 3) = 0) := by
  unfold SolvesZeroIIEdgeRA; rfl

/-- Unfolded characterization of the reduced $B$-sublattice system `SolvesZeroIIEdgeRB`. -/
theorem solvesZeroIIEdgeRB_iff (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ)
    (v : ℤ → Fin 6 → ℂ) :
    SolvesZeroIIEdgeRB bPlus δPlus bMinus δMinus c k v ↔
      ∀ n : ℤ,
        (-(bII bPlus bMinus n : ℂ) * v n 0 - (bII bPlus bMinus n : ℂ) * v n 1 -
          (cII bPlus δPlus bMinus δMinus c (n - 1) : ℂ) * Complex.exp (-Complex.I * k / 2) *
            star (v (n - 1) 0) = 0) ∧
        (-(bII bPlus bMinus n : ℂ) * v n 0 -
          (dII bPlus δPlus bMinus δMinus c n : ℂ) * v (n + 2) 1 -
          (bII bPlus bMinus n : ℂ) * star (v n 0) = 0) ∧
        (-(cII bPlus δPlus bMinus δMinus c (n - 1) : ℂ) * Complex.exp (Complex.I * k / 2) *
          v (n - 1) 0 - (bII bPlus bMinus n : ℂ) * v n 1 -
          (bII bPlus bMinus n : ℂ) * star (v n 0) = 0) := by
  unfold SolvesZeroIIEdgeRB; rfl

/-- Unfolded characterization of the full reduced system `SolvesZeroIIEdgeR`. -/
theorem solvesZeroIIEdgeR_iff (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ)
    (v : ℤ → Fin 6 → ℂ) :
    SolvesZeroIIEdgeR bPlus δPlus bMinus δMinus c k v ↔
      SolvesZeroIIEdgeRA bPlus δPlus bMinus δMinus c k v ∧
        SolvesZeroIIEdgeRB bPlus δPlus bMinus δMinus c k v := by
  unfold SolvesZeroIIEdgeR; rfl

private lemma vReduceII_fix_components (k : ℝ) {w : EdgeState} (hfix : typeIITimeRev k w = w)
    (n : ℤ) :
    vReduceII k w n 5 = star (vReduceII k w n 3) ∧
      vReduceII k w n 2 = star (vReduceII k w n 0) := by
  have h5 : typeIITimeRev k w n 5 = w n 5 := congrArg (fun u : EdgeState ↦ u n 5) hfix
  have h2 : typeIITimeRev k w n 2 = w n 2 := congrArg (fun u : EdgeState ↦ u n 2) hfix
  rw [typeIITimeRev_vReduceII_coord, eq_exp_mul_vReduceII k w n 5, swapTypeII_five] at h5
  rw [typeIITimeRev_vReduceII_coord, eq_exp_mul_vReduceII k w n 2, swapTypeII_two] at h2
  have hexp : Complex.exp (Complex.I * (n : ℂ) * (k : ℂ) / 2) ≠ 0 := Complex.exp_ne_zero _
  exact ⟨(mul_left_cancel₀ hexp h5).symm, (mul_left_cancel₀ hexp h2).symm⟩

private lemma hamII_vReduceII_rows (bPlus δPlus bMinus δMinus c k : ℝ) {w : EdgeState}
    (hfix : typeIITimeRev k w = w) (n : ℤ) :
    let v := vReduceII k w
    let e := Complex.exp (Complex.I * (n : ℂ) * (k : ℂ) / 2)
    (hamII bPlus δPlus bMinus δMinus c (k : ℂ) w n 0 =
      e * (-(bII bPlus bMinus n : ℂ) * v n 3 - (bII bPlus bMinus n : ℂ) * v n 4 -
        (cII bPlus δPlus bMinus δMinus c n : ℂ) * Complex.exp (-Complex.I * (k : ℂ) / 2) *
          star (v (n + 1) 3))) ∧
    (hamII bPlus δPlus bMinus δMinus c (k : ℂ) w n 1 =
      e * (-(bII bPlus bMinus n : ℂ) * v n 3 -
        (dII bPlus δPlus bMinus δMinus c (n - 2) : ℂ) * v (n - 2) 4 -
        (bII bPlus bMinus n : ℂ) * star (v n 3))) ∧
    (hamII bPlus δPlus bMinus δMinus c (k : ℂ) w n 2 =
      e * (-(cII bPlus δPlus bMinus δMinus c n : ℂ) * Complex.exp (Complex.I * (k : ℂ) / 2) *
        v (n + 1) 3 - (bII bPlus bMinus n : ℂ) * v n 4 -
        (bII bPlus bMinus n : ℂ) * star (v n 3))) ∧
    (hamII bPlus δPlus bMinus δMinus c (k : ℂ) w n 3 =
      e * (-(bII bPlus bMinus n : ℂ) * v n 0 - (bII bPlus bMinus n : ℂ) * v n 1 -
        (cII bPlus δPlus bMinus δMinus c (n - 1) : ℂ) * Complex.exp (-Complex.I * (k : ℂ) / 2) *
          star (v (n - 1) 0))) ∧
    (hamII bPlus δPlus bMinus δMinus c (k : ℂ) w n 4 =
      e * (-(bII bPlus bMinus n : ℂ) * v n 0 -
        (dII bPlus δPlus bMinus δMinus c n : ℂ) * v (n + 2) 1 -
        (bII bPlus bMinus n : ℂ) * star (v n 0))) ∧
    (hamII bPlus δPlus bMinus δMinus c (k : ℂ) w n 5 =
      e * (-(cII bPlus δPlus bMinus δMinus c (n - 1) : ℂ) * Complex.exp (Complex.I * (k : ℂ) / 2) *
        v (n - 1) 0 - (bII bPlus bMinus n : ℂ) * v n 1 -
        (bII bPlus bMinus n : ℂ) * star (v n 0))) := by
  have hH := hamII_apply bPlus δPlus bMinus δMinus c (k : ℂ) w n
  have hf_n := vReduceII_fix_components k hfix n
  have hf_p1 := vReduceII_fix_components k hfix (n + 1)
  have hf_m1 := vReduceII_fix_components k hfix (n - 1)
  have e0 : Complex.exp (-Complex.I * (k : ℂ)) *
      Complex.exp (Complex.I * ((n + 1 : ℤ) : ℂ) * (k : ℂ) / 2) =
      Complex.exp (Complex.I * (n : ℂ) * (k : ℂ) / 2) *
        Complex.exp (-Complex.I * (k : ℂ) / 2) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have e1 : Complex.exp (Complex.I * (k : ℂ)) *
      Complex.exp (Complex.I * ((n - 2 : ℤ) : ℂ) * (k : ℂ) / 2) =
      Complex.exp (Complex.I * (n : ℂ) * (k : ℂ) / 2) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : Complex.exp (Complex.I * ((n + 1 : ℤ) : ℂ) * (k : ℂ) / 2) =
      Complex.exp (Complex.I * (n : ℂ) * (k : ℂ) / 2) *
        Complex.exp (Complex.I * (k : ℂ) / 2) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e3 : Complex.exp (Complex.I * ((n - 1 : ℤ) : ℂ) * (k : ℂ) / 2) =
      Complex.exp (Complex.I * (n : ℂ) * (k : ℂ) / 2) *
        Complex.exp (-Complex.I * (k : ℂ) / 2) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e4 : Complex.exp (-Complex.I * (k : ℂ)) *
      Complex.exp (Complex.I * ((n + 2 : ℤ) : ℂ) * (k : ℂ) / 2) =
      Complex.exp (Complex.I * (n : ℂ) * (k : ℂ) / 2) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e5 : Complex.exp (Complex.I * (k : ℂ)) *
      Complex.exp (Complex.I * ((n - 1 : ℤ) : ℂ) * (k : ℂ) / 2) =
      Complex.exp (Complex.I * (n : ℂ) * (k : ℂ) / 2) *
        Complex.exp (Complex.I * (k : ℂ) / 2) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hH.1, eq_exp_mul_vReduceII k w n 3, eq_exp_mul_vReduceII k w n 4,
      eq_exp_mul_vReduceII k w (n + 1) 5, hf_p1.1]
    calc _ = -(bII bPlus bMinus n : ℂ) * (Complex.exp (Complex.I * (n : ℂ) * (k : ℂ) / 2) *
          vReduceII k w n 3) -
          (bII bPlus bMinus n : ℂ) * (Complex.exp (Complex.I * (n : ℂ) * (k : ℂ) / 2) *
          vReduceII k w n 4) -
          (cII bPlus δPlus bMinus δMinus c n : ℂ) *
          (Complex.exp (-Complex.I * (k : ℂ)) *
            Complex.exp (Complex.I * ((n + 1 : ℤ) : ℂ) * (k : ℂ) / 2)) *
          star (vReduceII k w (n + 1) 3) := by ring
      _ = _ := by rw [e0]; ring
  · rw [hH.2.1, eq_exp_mul_vReduceII k w n 3, eq_exp_mul_vReduceII k w (n - 2) 4,
      eq_exp_mul_vReduceII k w n 5, hf_n.1]
    calc _ = -(bII bPlus bMinus n : ℂ) * (Complex.exp (Complex.I * (n : ℂ) * (k : ℂ) / 2) *
          vReduceII k w n 3) -
          (dII bPlus δPlus bMinus δMinus c (n - 2) : ℂ) *
          (Complex.exp (Complex.I * (k : ℂ)) *
            Complex.exp (Complex.I * ((n - 2 : ℤ) : ℂ) * (k : ℂ) / 2)) *
          vReduceII k w (n - 2) 4 -
          (bII bPlus bMinus n : ℂ) * (Complex.exp (Complex.I * (n : ℂ) * (k : ℂ) / 2) *
          star (vReduceII k w n 3)) := by ring
      _ = _ := by rw [e1]; ring
  · rw [hH.2.2.1, eq_exp_mul_vReduceII k w (n + 1) 3, eq_exp_mul_vReduceII k w n 4,
      eq_exp_mul_vReduceII k w n 5, hf_n.1, e2]
    ring
  · rw [hH.2.2.2.1, eq_exp_mul_vReduceII k w n 0, eq_exp_mul_vReduceII k w n 1,
      eq_exp_mul_vReduceII k w (n - 1) 2, hf_m1.2, e3]
    ring
  · rw [hH.2.2.2.2.1, eq_exp_mul_vReduceII k w n 0, eq_exp_mul_vReduceII k w (n + 2) 1,
      eq_exp_mul_vReduceII k w n 2, hf_n.2]
    calc _ = -(bII bPlus bMinus n : ℂ) * (Complex.exp (Complex.I * (n : ℂ) * (k : ℂ) / 2) *
          vReduceII k w n 0) -
          (dII bPlus δPlus bMinus δMinus c n : ℂ) *
          (Complex.exp (-Complex.I * (k : ℂ)) *
            Complex.exp (Complex.I * ((n + 2 : ℤ) : ℂ) * (k : ℂ) / 2)) *
          vReduceII k w (n + 2) 1 -
          (bII bPlus bMinus n : ℂ) * (Complex.exp (Complex.I * (n : ℂ) * (k : ℂ) / 2) *
          star (vReduceII k w n 0)) := by ring
      _ = _ := by rw [e4]; ring
  · rw [hH.2.2.2.2.2, eq_exp_mul_vReduceII k w (n - 1) 0, eq_exp_mul_vReduceII k w n 1,
      eq_exp_mul_vReduceII k w n 2, hf_n.2]
    calc _ = -(cII bPlus δPlus bMinus δMinus c (n - 1) : ℂ) *
          (Complex.exp (Complex.I * (k : ℂ)) *
            Complex.exp (Complex.I * ((n - 1 : ℤ) : ℂ) * (k : ℂ) / 2)) *
          vReduceII k w (n - 1) 0 -
          (bII bPlus bMinus n : ℂ) * (Complex.exp (Complex.I * (n : ℂ) * (k : ℂ) / 2) *
          vReduceII k w n 1) -
          (bII bPlus bMinus n : ℂ) * (Complex.exp (Complex.I * (n : ℂ) * (k : ℂ) / 2) *
          star (vReduceII k w n 0)) := by ring
      _ = _ := by rw [e5]; ring

/-- An $\widehat{R}(k)$-invariant `EdgeState` lies in $\ker \widehat{H}_{\mathrm{II}}(k)$ iff
its phase reduction `vReduceII k w` solves `SolvesZeroIIEdgeR`. -/
theorem mem_ker_hamII_iff_solvesZeroIIEdgeR (bPlus δPlus bMinus δMinus c k : ℝ) {w : EdgeState}
    (hfix : typeIITimeRev k w = w) :
    w ∈ LinearMap.ker (hamII bPlus δPlus bMinus δMinus c (k : ℂ)).toLinearMap ↔
      SolvesZeroIIEdgeR bPlus δPlus bMinus δMinus c (k : ℂ) (vReduceII k w) := by
  rw [LinearMap.mem_ker]
  change hamII bPlus δPlus bMinus δMinus c (k : ℂ) w = 0 ↔ _
  rw [lp.ext_iff, funext_iff, solvesZeroIIEdgeR_iff, solvesZeroIIEdgeRA_iff,
    solvesZeroIIEdgeRB_iff]
  simp_rw [PiLp.ext_iff]
  constructor
  · intro hw
    refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
    · have hr := hamII_vReduceII_rows bPlus δPlus bMinus δMinus c k hfix n
      have hexp : Complex.exp (Complex.I * (n : ℂ) * (k : ℂ) / 2) ≠ 0 := Complex.exp_ne_zero _
      refine ⟨mul_left_cancel₀ hexp ?_, mul_left_cancel₀ hexp ?_, mul_left_cancel₀ hexp ?_⟩
      · simpa [mul_zero, hw n 0] using hr.1.symm
      · simpa [mul_zero, hw n 1] using hr.2.1.symm
      · simpa [mul_zero, hw n 2] using hr.2.2.1.symm
    · have hr := hamII_vReduceII_rows bPlus δPlus bMinus δMinus c k hfix n
      have hexp : Complex.exp (Complex.I * (n : ℂ) * (k : ℂ) / 2) ≠ 0 := Complex.exp_ne_zero _
      refine ⟨mul_left_cancel₀ hexp ?_, mul_left_cancel₀ hexp ?_, mul_left_cancel₀ hexp ?_⟩
      · simpa [mul_zero, hw n 3] using hr.2.2.2.1.symm
      · simpa [mul_zero, hw n 4] using hr.2.2.2.2.1.symm
      · simpa [mul_zero, hw n 5] using hr.2.2.2.2.2.symm
  · rintro ⟨hA, hB⟩ n j
    have hr := hamII_vReduceII_rows bPlus δPlus bMinus δMinus c k hfix n
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hr.1, (hA n).1, mul_zero]; rfl
    · rw [hr.2.1, (hA n).2.1, mul_zero]; rfl
    · rw [hr.2.2.1, (hA n).2.2, mul_zero]; rfl
    · rw [hr.2.2.2.1, (hB n).1, mul_zero]; rfl
    · rw [hr.2.2.2.2.1, (hB n).2.1, mul_zero]; rfl
    · rw [hr.2.2.2.2.2, (hB n).2.2, mul_zero]; rfl

/-! ### 3. $3 \times 3$ transfer matrices and determinants -/

private def qTemplate (α β k : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => -α * Complex.exp (-Complex.I * k / 2)
    | 0, 2 => α * Complex.exp (-Complex.I * k / 2)
    | 1, 0 => -α * Complex.exp (Complex.I * k / 2)
    | 1, 1 => 0
    | 1, 2 => α * Complex.exp (Complex.I * k / 2)
    | 2, 0 => β * Complex.exp (Complex.I * k / 2)
    | 2, 1 => β * Complex.exp (-Complex.I * k / 2)
    | 2, 2 => 0

private lemma qTemplate_mulVec_apply (α β k : ℂ) (z : Fin 3 → ℂ) :
    ((qTemplate α β k *ᵥ z) 0 = -α * Complex.exp (-Complex.I * k / 2) * z 1 +
      α * Complex.exp (-Complex.I * k / 2) * z 2) ∧
    ((qTemplate α β k *ᵥ z) 1 = -α * Complex.exp (Complex.I * k / 2) * z 0 +
      α * Complex.exp (Complex.I * k / 2) * z 2) ∧
    ((qTemplate α β k *ᵥ z) 2 = β * Complex.exp (Complex.I * k / 2) * z 0 +
      β * Complex.exp (-Complex.I * k / 2) * z 1) := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, qTemplate]

private lemma det_qTemplate (α β k : ℂ) :
    (qTemplate α β k).det = -2 * α ^ 2 * β * Complex.cos (k / 2) := by
  rw [Matrix.det_fin_three]
  simp only [qTemplate, Matrix.of_apply, zero_mul, mul_zero, sub_zero, zero_add]
  have h1 : (-α * Complex.exp (-Complex.I * k / 2)) *
      (α * Complex.exp (Complex.I * k / 2)) * (β * Complex.exp (Complex.I * k / 2)) +
      (α * Complex.exp (-Complex.I * k / 2)) *
      (-α * Complex.exp (Complex.I * k / 2)) * (β * Complex.exp (-Complex.I * k / 2)) =
      -α ^ 2 * β * (Complex.exp (Complex.I * k / 2) * Complex.exp (-Complex.I * k / 2)) *
        (Complex.exp (Complex.I * k / 2) + Complex.exp (-Complex.I * k / 2)) := by ring
  rw [h1, cexp_half_mul_neg_half, cexp_half_add_neg_half]
  ring

private lemma isUnit_det_qTemplate {α β : ℂ} {k : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hcos : Real.cos (k / 2) ≠ 0) : IsUnit (qTemplate α β (k : ℂ)).det := by
  rw [det_qTemplate, isUnit_iff_ne_zero]
  have hcc : Complex.cos ((k : ℂ) / 2) ≠ 0 := by
    have heq : Complex.cos ((k : ℂ) / 2) = (Real.cos (k / 2) : ℂ) := by simp
    rw [heq]
    exact Complex.ofReal_ne_zero.mpr hcos
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hα)) hβ) hcc

/-- Constant-bulk $3 \times 3$ transfer matrix $Q(b, \varepsilon, k)$. -/
def qMat (b ε : ℝ) (k : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let α : ℂ := ((b + ε : ℝ) : ℂ) / (b : ℂ)
  let β : ℂ := (b : ℂ) ^ 2 / ((b + ε : ℝ) : ℂ) ^ 2
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => -α * Complex.exp (-Complex.I * k / 2)
    | 0, 2 => α * Complex.exp (-Complex.I * k / 2)
    | 1, 0 => -α * Complex.exp (Complex.I * k / 2)
    | 1, 1 => 0
    | 1, 2 => α * Complex.exp (Complex.I * k / 2)
    | 2, 0 => β * Complex.exp (Complex.I * k / 2)
    | 2, 1 => β * Complex.exp (-Complex.I * k / 2)
    | 2, 2 => 0

/-- Cell-$n$ $A$-sublattice transfer matrix $Q_{A,n}(k)$. -/
def qMatA (bPlus δPlus bMinus δMinus c : ℝ) (n : ℤ) (k : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let α : ℂ := (cII bPlus δPlus bMinus δMinus c n : ℂ) / (bII bPlus bMinus n : ℂ)
  let β : ℂ := ((bII bPlus bMinus (n + 2) : ℂ) * (bII bPlus bMinus (n + 1) : ℂ)) /
    ((cII bPlus δPlus bMinus δMinus c (n + 1) : ℂ) * (dII bPlus δPlus bMinus δMinus c n : ℂ))
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => -α * Complex.exp (-Complex.I * k / 2)
    | 0, 2 => α * Complex.exp (-Complex.I * k / 2)
    | 1, 0 => -α * Complex.exp (Complex.I * k / 2)
    | 1, 1 => 0
    | 1, 2 => α * Complex.exp (Complex.I * k / 2)
    | 2, 0 => β * Complex.exp (Complex.I * k / 2)
    | 2, 1 => β * Complex.exp (-Complex.I * k / 2)
    | 2, 2 => 0

/-- Cell-$n$ $B$-sublattice transfer matrix $Q_{B,n}(k)$. -/
def qMatB (bPlus δPlus bMinus δMinus c : ℝ) (n : ℤ) (k : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let α : ℂ := (cII bPlus δPlus bMinus δMinus c n : ℂ) / (bII bPlus bMinus (n + 1) : ℂ)
  let β : ℂ := ((bII bPlus bMinus (n - 1) : ℂ) * (bII bPlus bMinus n : ℂ)) /
    ((cII bPlus δPlus bMinus δMinus c (n - 1) : ℂ) *
      (dII bPlus δPlus bMinus δMinus c (n - 1) : ℂ))
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => -α * Complex.exp (-Complex.I * k / 2)
    | 0, 2 => α * Complex.exp (-Complex.I * k / 2)
    | 1, 0 => -α * Complex.exp (Complex.I * k / 2)
    | 1, 1 => 0
    | 1, 2 => α * Complex.exp (Complex.I * k / 2)
    | 2, 0 => β * Complex.exp (Complex.I * k / 2)
    | 2, 1 => β * Complex.exp (-Complex.I * k / 2)
    | 2, 2 => 0

/-- Interface matrix $Q_{A,-1}(k)$. -/
def qMatAM1 (bPlus δPlus bMinus _δMinus c : ℝ) (k : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let α : ℂ := (c : ℂ) / (bMinus : ℂ)
  let β : ℂ := (bPlus : ℂ) ^ 2 / (((bPlus + δPlus : ℝ) : ℂ) * (c : ℂ))
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => -α * Complex.exp (-Complex.I * k / 2)
    | 0, 2 => α * Complex.exp (-Complex.I * k / 2)
    | 1, 0 => -α * Complex.exp (Complex.I * k / 2)
    | 1, 1 => 0
    | 1, 2 => α * Complex.exp (Complex.I * k / 2)
    | 2, 0 => β * Complex.exp (Complex.I * k / 2)
    | 2, 1 => β * Complex.exp (-Complex.I * k / 2)
    | 2, 2 => 0

/-- Interface matrix $Q_{A,-2}(k)$. -/
def qMatAM2 (bPlus _δPlus bMinus δMinus c : ℝ) (k : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let α : ℂ := ((bMinus + δMinus : ℝ) : ℂ) / (bMinus : ℂ)
  let β : ℂ := (bPlus : ℂ) * (bMinus : ℂ) / (c : ℂ) ^ 2
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => -α * Complex.exp (-Complex.I * k / 2)
    | 0, 2 => α * Complex.exp (-Complex.I * k / 2)
    | 1, 0 => -α * Complex.exp (Complex.I * k / 2)
    | 1, 1 => 0
    | 1, 2 => α * Complex.exp (Complex.I * k / 2)
    | 2, 0 => β * Complex.exp (Complex.I * k / 2)
    | 2, 1 => β * Complex.exp (-Complex.I * k / 2)
    | 2, 2 => 0

/-- Interface matrix $Q_{B,0}(k)$. -/
def qMatB0 (bPlus δPlus bMinus _δMinus c : ℝ) (k : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let α : ℂ := ((bPlus + δPlus : ℝ) : ℂ) / (bPlus : ℂ)
  let β : ℂ := (bPlus : ℂ) * (bMinus : ℂ) / (c : ℂ) ^ 2
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => -α * Complex.exp (-Complex.I * k / 2)
    | 0, 2 => α * Complex.exp (-Complex.I * k / 2)
    | 1, 0 => -α * Complex.exp (Complex.I * k / 2)
    | 1, 1 => 0
    | 1, 2 => α * Complex.exp (Complex.I * k / 2)
    | 2, 0 => β * Complex.exp (Complex.I * k / 2)
    | 2, 1 => β * Complex.exp (-Complex.I * k / 2)
    | 2, 2 => 0

/-- Interface matrix $Q_{B,-1}(k)$. -/
def qMatBM1 (bPlus _δPlus bMinus δMinus c : ℝ) (k : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let α : ℂ := (c : ℂ) / (bPlus : ℂ)
  let β : ℂ := (bMinus : ℂ) ^ 2 / (((bMinus + δMinus : ℝ) : ℂ) * (c : ℂ))
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => -α * Complex.exp (-Complex.I * k / 2)
    | 0, 2 => α * Complex.exp (-Complex.I * k / 2)
    | 1, 0 => -α * Complex.exp (Complex.I * k / 2)
    | 1, 1 => 0
    | 1, 2 => α * Complex.exp (Complex.I * k / 2)
    | 2, 0 => β * Complex.exp (Complex.I * k / 2)
    | 2, 1 => β * Complex.exp (-Complex.I * k / 2)
    | 2, 2 => 0

private lemma qMat_eq_qTemplate (b ε : ℝ) (k : ℂ) :
    qMat b ε k = qTemplate (((b + ε : ℝ) : ℂ) / (b : ℂ))
      ((b : ℂ) ^ 2 / ((b + ε : ℝ) : ℂ) ^ 2) k := rfl

private lemma qMatA_eq_qTemplate (bPlus δPlus bMinus δMinus c : ℝ) (n : ℤ) (k : ℂ) :
    qMatA bPlus δPlus bMinus δMinus c n k = qTemplate
      ((cII bPlus δPlus bMinus δMinus c n : ℂ) / (bII bPlus bMinus n : ℂ))
      (((bII bPlus bMinus (n + 2) : ℂ) * (bII bPlus bMinus (n + 1) : ℂ)) /
        ((cII bPlus δPlus bMinus δMinus c (n + 1) : ℂ) *
          (dII bPlus δPlus bMinus δMinus c n : ℂ))) k := rfl

private lemma qMatB_eq_qTemplate (bPlus δPlus bMinus δMinus c : ℝ) (n : ℤ) (k : ℂ) :
    qMatB bPlus δPlus bMinus δMinus c n k = qTemplate
      ((cII bPlus δPlus bMinus δMinus c n : ℂ) / (bII bPlus bMinus (n + 1) : ℂ))
      (((bII bPlus bMinus (n - 1) : ℂ) * (bII bPlus bMinus n : ℂ)) /
        ((cII bPlus δPlus bMinus δMinus c (n - 1) : ℂ) *
          (dII bPlus δPlus bMinus δMinus c (n - 1) : ℂ))) k := rfl

private lemma qMatAM1_eq_qTemplate (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) :
    qMatAM1 bPlus δPlus bMinus δMinus c k = qTemplate ((c : ℂ) / (bMinus : ℂ))
      ((bPlus : ℂ) ^ 2 / (((bPlus + δPlus : ℝ) : ℂ) * (c : ℂ))) k := rfl

private lemma qMatAM2_eq_qTemplate (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) :
    qMatAM2 bPlus δPlus bMinus δMinus c k = qTemplate (((bMinus + δMinus : ℝ) : ℂ) / (bMinus : ℂ))
      ((bPlus : ℂ) * (bMinus : ℂ) / (c : ℂ) ^ 2) k := rfl

private lemma qMatB0_eq_qTemplate (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) :
    qMatB0 bPlus δPlus bMinus δMinus c k = qTemplate (((bPlus + δPlus : ℝ) : ℂ) / (bPlus : ℂ))
      ((bPlus : ℂ) * (bMinus : ℂ) / (c : ℂ) ^ 2) k := rfl

private lemma qMatBM1_eq_qTemplate (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) :
    qMatBM1 bPlus δPlus bMinus δMinus c k = qTemplate ((c : ℂ) / (bPlus : ℂ))
      ((bMinus : ℂ) ^ 2 / (((bMinus + δMinus : ℝ) : ℂ) * (c : ℂ))) k := rfl

/-- Componentwise matrix-vector action of the constant-bulk transfer matrix `qMat`. -/
theorem qMat_mulVec_apply (b ε : ℝ) (k : ℂ) (z : Fin 3 → ℂ) :
    let α : ℂ := ((b + ε : ℝ) : ℂ) / (b : ℂ)
    let β : ℂ := (b : ℂ) ^ 2 / ((b + ε : ℝ) : ℂ) ^ 2
    ((qMat b ε k *ᵥ z) 0 = -α * Complex.exp (-Complex.I * k / 2) * z 1 +
      α * Complex.exp (-Complex.I * k / 2) * z 2) ∧
    ((qMat b ε k *ᵥ z) 1 = -α * Complex.exp (Complex.I * k / 2) * z 0 +
      α * Complex.exp (Complex.I * k / 2) * z 2) ∧
    ((qMat b ε k *ᵥ z) 2 = β * Complex.exp (Complex.I * k / 2) * z 0 +
      β * Complex.exp (-Complex.I * k / 2) * z 1) := by
  rw [qMat_eq_qTemplate]
  exact qTemplate_mulVec_apply _ _ k z

/-- Componentwise matrix-vector action of the $A$-sublattice transfer matrix `qMatA`. -/
theorem qMatA_mulVec_apply (bPlus δPlus bMinus δMinus c : ℝ) (n : ℤ) (k : ℂ) (z : Fin 3 → ℂ) :
    let α : ℂ := (cII bPlus δPlus bMinus δMinus c n : ℂ) / (bII bPlus bMinus n : ℂ)
    let β : ℂ := ((bII bPlus bMinus (n + 2) : ℂ) * (bII bPlus bMinus (n + 1) : ℂ)) /
      ((cII bPlus δPlus bMinus δMinus c (n + 1) : ℂ) * (dII bPlus δPlus bMinus δMinus c n : ℂ))
    ((qMatA bPlus δPlus bMinus δMinus c n k *ᵥ z) 0 =
      -α * Complex.exp (-Complex.I * k / 2) * z 1 +
        α * Complex.exp (-Complex.I * k / 2) * z 2) ∧
    ((qMatA bPlus δPlus bMinus δMinus c n k *ᵥ z) 1 =
      -α * Complex.exp (Complex.I * k / 2) * z 0 +
        α * Complex.exp (Complex.I * k / 2) * z 2) ∧
    ((qMatA bPlus δPlus bMinus δMinus c n k *ᵥ z) 2 =
      β * Complex.exp (Complex.I * k / 2) * z 0 +
        β * Complex.exp (-Complex.I * k / 2) * z 1) := by
  rw [qMatA_eq_qTemplate]
  exact qTemplate_mulVec_apply _ _ k z

/-- Componentwise matrix-vector action of the $B$-sublattice transfer matrix `qMatB`. -/
theorem qMatB_mulVec_apply (bPlus δPlus bMinus δMinus c : ℝ) (n : ℤ) (k : ℂ) (z : Fin 3 → ℂ) :
    let α : ℂ := (cII bPlus δPlus bMinus δMinus c n : ℂ) / (bII bPlus bMinus (n + 1) : ℂ)
    let β : ℂ := ((bII bPlus bMinus (n - 1) : ℂ) * (bII bPlus bMinus n : ℂ)) /
      ((cII bPlus δPlus bMinus δMinus c (n - 1) : ℂ) *
        (dII bPlus δPlus bMinus δMinus c (n - 1) : ℂ))
    ((qMatB bPlus δPlus bMinus δMinus c n k *ᵥ z) 0 =
      -α * Complex.exp (-Complex.I * k / 2) * z 1 +
        α * Complex.exp (-Complex.I * k / 2) * z 2) ∧
    ((qMatB bPlus δPlus bMinus δMinus c n k *ᵥ z) 1 =
      -α * Complex.exp (Complex.I * k / 2) * z 0 +
        α * Complex.exp (Complex.I * k / 2) * z 2) ∧
    ((qMatB bPlus δPlus bMinus δMinus c n k *ᵥ z) 2 =
      β * Complex.exp (Complex.I * k / 2) * z 0 +
        β * Complex.exp (-Complex.I * k / 2) * z 1) := by
  rw [qMatB_eq_qTemplate]
  exact qTemplate_mulVec_apply _ _ k z

/-- For $n \ge 0$, `qMatA` reduces to the right-bulk matrix `qMat bPlus δPlus k`. -/
theorem qMatA_of_nonneg (bPlus δPlus bMinus δMinus c : ℝ) {n : ℤ} (hn : 0 ≤ n) (k : ℂ) :
    qMatA bPlus δPlus bMinus δMinus c n k = qMat bPlus δPlus k := by
  rw [qMatA_eq_qTemplate, qMat_eq_qTemplate, cII_of_nonneg _ _ _ _ _ hn,
    bII_of_nonneg _ _ hn, bII_of_nonneg _ _ (by omega), bII_of_nonneg _ _ (by omega),
    cII_of_nonneg _ _ _ _ _ (by omega), dII_of_nonneg _ _ _ _ _ hn]
  congr 1; ring

/-- At $n = -1$, `qMatA` equals the interface matrix `qMatAM1`. -/
theorem qMatA_neg_one (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) :
    qMatA bPlus δPlus bMinus δMinus c (-1) k = qMatAM1 bPlus δPlus bMinus δMinus c k := by
  rw [qMatA_eq_qTemplate, qMatAM1_eq_qTemplate]
  simp
  congr 1; ring

/-- At $n = -2$, `qMatA` equals the interface matrix `qMatAM2`. -/
theorem qMatA_neg_two (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) :
    qMatA bPlus δPlus bMinus δMinus c (-2) k = qMatAM2 bPlus δPlus bMinus δMinus c k := by
  rw [qMatA_eq_qTemplate, qMatAM2_eq_qTemplate]
  simp
  congr 1; ring

/-- For $n \le -3$, `qMatA` reduces to the left-bulk matrix `qMat bMinus δMinus k`. -/
theorem qMatA_of_le_neg_three (bPlus δPlus bMinus δMinus c : ℝ) {n : ℤ} (hn : n ≤ -3)
    (k : ℂ) :
    qMatA bPlus δPlus bMinus δMinus c n k = qMat bMinus δMinus k := by
  rw [qMatA_eq_qTemplate, qMat_eq_qTemplate, cII_of_le_neg_two _ _ _ _ _ (by omega),
    bII_of_neg _ _ (by omega), bII_of_neg _ _ (by omega), bII_of_neg _ _ (by omega),
    cII_of_le_neg_two _ _ _ _ _ (by omega), dII_of_le_neg_three _ _ _ _ _ hn]
  congr 1; ring

/-- For $n \ge 1$, `qMatB` reduces to the right-bulk matrix `qMat bPlus δPlus k`. -/
theorem qMatB_of_one_le (bPlus δPlus bMinus δMinus c : ℝ) {n : ℤ} (hn : 1 ≤ n) (k : ℂ) :
    qMatB bPlus δPlus bMinus δMinus c n k = qMat bPlus δPlus k := by
  rw [qMatB_eq_qTemplate, qMat_eq_qTemplate, cII_of_nonneg _ _ _ _ _ (by omega),
    bII_of_nonneg _ _ (by omega), bII_of_nonneg _ _ (by omega), bII_of_nonneg _ _ (by omega),
    cII_of_nonneg _ _ _ _ _ (by omega), dII_of_nonneg _ _ _ _ _ (by omega)]
  congr 1; ring

/-- At $n = 0$, `qMatB` equals the interface matrix `qMatB0`. -/
theorem qMatB_zero (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) :
    qMatB bPlus δPlus bMinus δMinus c 0 k = qMatB0 bPlus δPlus bMinus δMinus c k := by
  rw [qMatB_eq_qTemplate, qMatB0_eq_qTemplate]
  simp
  congr 1; ring

/-- At $n = -1$, `qMatB` equals the interface matrix `qMatBM1`. -/
theorem qMatB_neg_one (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) :
    qMatB bPlus δPlus bMinus δMinus c (-1) k = qMatBM1 bPlus δPlus bMinus δMinus c k := by
  rw [qMatB_eq_qTemplate, qMatBM1_eq_qTemplate]
  simp [dII_neg_two]
  congr 1; ring

/-- For $n \le -2$, `qMatB` reduces to the left-bulk matrix `qMat bMinus δMinus k`. -/
theorem qMatB_of_le_neg_two (bPlus δPlus bMinus δMinus c : ℝ) {n : ℤ} (hn : n ≤ -2) (k : ℂ) :
    qMatB bPlus δPlus bMinus δMinus c n k = qMat bMinus δMinus k := by
  rw [qMatB_eq_qTemplate, qMat_eq_qTemplate, cII_of_le_neg_two _ _ _ _ _ hn,
    bII_of_neg _ _ (by omega), bII_of_neg _ _ (by omega), bII_of_neg _ _ (by omega),
    cII_of_le_neg_two _ _ _ _ _ (by omega), dII_of_le_neg_three _ _ _ _ _ (by omega)]
  congr 1; ring

/-- Exact determinant formula $\det Q(b, \varepsilon, k) = -2 \cos(k / 2)$ for nonzero
$b, b + \varepsilon$. -/
theorem det_qMat {b ε : ℝ} (hb : b ≠ 0) (hbe : b + ε ≠ 0) (k : ℂ) :
    (qMat b ε k).det = -2 * Complex.cos (k / 2) := by
  rw [qMat_eq_qTemplate, det_qTemplate]
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have hbeC : ((b + ε : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbe
  field_simp [hbC, hbeC]

/-- Nonvanishing of $\cos(k / 2)$ for $k \in (-\pi, \pi)$. -/
theorem cos_half_ne_zero_of_mem_Ioo {k : ℝ} (hk : k ∈ Set.Ioo (-Real.pi) Real.pi) :
    Real.cos (k / 2) ≠ 0 :=
  (Real.cos_pos_of_mem_Ioo ⟨by linarith [hk.1], by linarith [hk.2]⟩).ne'

/-- Invertibility of $\det Q(b, \varepsilon, k)$ when $b \ne 0$, $b + \varepsilon \ne 0$, and
$\cos(k / 2) \ne 0$. -/
theorem isUnit_det_qMat {b ε k : ℝ} (hb : b ≠ 0) (hbe : b + ε ≠ 0)
    (hcos : Real.cos (k / 2) ≠ 0) : IsUnit (qMat b ε (k : ℂ)).det := by
  rw [det_qMat hb hbe, isUnit_iff_ne_zero]
  have hcc : Complex.cos ((k : ℂ) / 2) ≠ 0 := by
    have heq : Complex.cos ((k : ℂ) / 2) = (Real.cos (k / 2) : ℂ) := by simp
    rw [heq]; exact Complex.ofReal_ne_zero.mpr hcos
  exact mul_ne_zero (by norm_num) hcc

/-- Invertibility of the matrix $Q(b, \varepsilon, k)$ when $b \ne 0$, $b + \varepsilon \ne 0$,
and $\cos(k / 2) \ne 0$. -/
theorem isUnit_qMat {b ε k : ℝ} (hb : b ≠ 0) (hbe : b + ε ≠ 0)
    (hcos : Real.cos (k / 2) ≠ 0) : IsUnit (qMat b ε (k : ℂ)) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_qMat hb hbe hcos)

/-- Singularity of $Q(b, \varepsilon, k)$ at the Brillouin-zone endpoint
$k = -\pi \in [-\pi, \pi)$ (`Manuscript_rev2.tex:1045,1070,1073,1096,1105–1152`,
`arXiv:2504.09565v2`): $\det Q(b, \varepsilon, -\pi) = 0$, so $Q(b, \varepsilon, -\pi)$ is
not invertible. -/
theorem not_isUnit_qMat_neg_pi {b ε : ℝ} (hb : b ≠ 0) (hbe : b + ε ≠ 0) :
    (-Real.pi : ℝ) ∈ Set.Ico (-Real.pi) Real.pi ∧
    (qMat b ε ((-Real.pi : ℝ) : ℂ)).det = 0 ∧
    ¬ IsUnit (qMat b ε ((-Real.pi : ℝ) : ℂ)) := by
  have hdet : (qMat b ε ((-Real.pi : ℝ) : ℂ)).det = 0 := by
    rw [det_qMat hb hbe]
    have hcos : Complex.cos (((-Real.pi : ℝ) : ℂ) / 2) = 0 := by
      have : ((-Real.pi : ℝ) : ℂ) / 2 = -((Real.pi : ℂ) / 2) := by push_cast; ring
      rw [this, Complex.cos_neg, Complex.cos_pi_div_two]
    rw [hcos, mul_zero]
  refine ⟨⟨le_rfl, by linarith [Real.pi_pos]⟩, hdet, ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, hdet]
  exact not_isUnit_zero

private lemma bII_ne_zero {bPlus bMinus : ℝ} (hbP : bPlus ≠ 0) (hbM : bMinus ≠ 0) (n : ℤ) :
    (bII bPlus bMinus n : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero, bII_def]
  split_ifs <;> assumption

private lemma cII_ne_zero {bPlus δPlus bMinus δMinus c : ℝ} (hbeP : bPlus + δPlus ≠ 0)
    (hbeM : bMinus + δMinus ≠ 0) (hc : c ≠ 0) (n : ℤ) :
    (cII bPlus δPlus bMinus δMinus c n : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero, cII_def, aII_def]
  split_ifs <;> assumption

private lemma dII_ne_zero {bPlus δPlus bMinus δMinus c : ℝ} (hbeP : bPlus + δPlus ≠ 0)
    (hbeM : bMinus + δMinus ≠ 0) (hc : c ≠ 0) (n : ℤ) :
    (dII bPlus δPlus bMinus δMinus c n : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero, dII_def]
  split_ifs <;> assumption

/-- Invertibility of $\det Q_{A,-1}(k)$ under nonvanishing hoppings and $\cos(k/2) \ne 0$. -/
theorem isUnit_det_qMatAM1 {bPlus δPlus bMinus δMinus c k : ℝ} (hbeP : bPlus + δPlus ≠ 0)
    (hbP : bPlus ≠ 0) (hbM : bMinus ≠ 0) (hc : c ≠ 0) (hcos : Real.cos (k / 2) ≠ 0) :
    IsUnit (qMatAM1 bPlus δPlus bMinus δMinus c (k : ℂ)).det := by
  rw [qMatAM1_eq_qTemplate]
  have hbP' : (bPlus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbP
  have hbeP' : ((bPlus + δPlus : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbeP
  have hbM' : (bMinus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbM
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  exact isUnit_det_qTemplate (div_ne_zero hc' hbM')
    (div_ne_zero (pow_ne_zero 2 hbP') (mul_ne_zero hbeP' hc')) hcos

/-- Invertibility of $\det Q_{A,-2}(k)$ under nonvanishing hoppings and $\cos(k/2) \ne 0$. -/
theorem isUnit_det_qMatAM2 {bPlus δPlus bMinus δMinus c k : ℝ} (hbP : bPlus ≠ 0)
    (hbM : bMinus ≠ 0) (hbeM : bMinus + δMinus ≠ 0) (hc : c ≠ 0)
    (hcos : Real.cos (k / 2) ≠ 0) :
    IsUnit (qMatAM2 bPlus δPlus bMinus δMinus c (k : ℂ)).det := by
  rw [qMatAM2_eq_qTemplate]
  have hbP' : (bPlus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbP
  have hbM' : (bMinus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbM
  have hbeM' : ((bMinus + δMinus : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbeM
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  exact isUnit_det_qTemplate (div_ne_zero hbeM' hbM')
    (div_ne_zero (mul_ne_zero hbP' hbM') (pow_ne_zero 2 hc')) hcos

/-- Invertibility of $\det Q_{B,0}(k)$ under nonvanishing hoppings and $\cos(k/2) \ne 0$. -/
theorem isUnit_det_qMatB0 {bPlus δPlus bMinus δMinus c k : ℝ} (hbP : bPlus ≠ 0)
    (hbeP : bPlus + δPlus ≠ 0) (hbM : bMinus ≠ 0) (hc : c ≠ 0)
    (hcos : Real.cos (k / 2) ≠ 0) :
    IsUnit (qMatB0 bPlus δPlus bMinus δMinus c (k : ℂ)).det := by
  rw [qMatB0_eq_qTemplate]
  have hbP' : (bPlus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbP
  have hbeP' : ((bPlus + δPlus : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbeP
  have hbM' : (bMinus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbM
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  exact isUnit_det_qTemplate (div_ne_zero hbeP' hbP')
    (div_ne_zero (mul_ne_zero hbP' hbM') (pow_ne_zero 2 hc')) hcos

/-- Invertibility of $\det Q_{B,-1}(k)$ under nonvanishing hoppings and $\cos(k/2) \ne 0$. -/
theorem isUnit_det_qMatBM1 {bPlus δPlus bMinus δMinus c k : ℝ} (hbP : bPlus ≠ 0)
    (hbM : bMinus ≠ 0) (hbeM : bMinus + δMinus ≠ 0) (hc : c ≠ 0)
    (hcos : Real.cos (k / 2) ≠ 0) :
    IsUnit (qMatBM1 bPlus δPlus bMinus δMinus c (k : ℂ)).det := by
  rw [qMatBM1_eq_qTemplate]
  have hbP' : (bPlus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbP
  have hbM' : (bMinus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbM
  have hbeM' : ((bMinus + δMinus : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbeM
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  exact isUnit_det_qTemplate (div_ne_zero hc' hbP')
    (div_ne_zero (pow_ne_zero 2 hbM') (mul_ne_zero hbeM' hc')) hcos

/-- Invertibility of $\det Q_{A,n}(k)$ for every cell $n \in \mathbb{Z}$ under nonvanishing
hoppings and $\cos(k / 2) \ne 0$. -/
theorem isUnit_det_qMatA {bPlus δPlus bMinus δMinus c k : ℝ} (hbP : bPlus ≠ 0)
    (hbeP : bPlus + δPlus ≠ 0) (hbM : bMinus ≠ 0) (hbeM : bMinus + δMinus ≠ 0) (hc : c ≠ 0)
    (hcos : Real.cos (k / 2) ≠ 0) (n : ℤ) :
    IsUnit (qMatA bPlus δPlus bMinus δMinus c n (k : ℂ)).det := by
  rw [qMatA_eq_qTemplate]
  exact isUnit_det_qTemplate
    (div_ne_zero (cII_ne_zero hbeP hbeM hc n) (bII_ne_zero hbP hbM n))
    (div_ne_zero (mul_ne_zero (bII_ne_zero hbP hbM (n + 2)) (bII_ne_zero hbP hbM (n + 1)))
      (mul_ne_zero (cII_ne_zero hbeP hbeM hc (n + 1)) (dII_ne_zero hbeP hbeM hc n))) hcos

/-- Invertibility of $\det Q_{B,n}(k)$ for every cell $n \in \mathbb{Z}$ under nonvanishing
hoppings and $\cos(k / 2) \ne 0$. -/
theorem isUnit_det_qMatB {bPlus δPlus bMinus δMinus c k : ℝ} (hbP : bPlus ≠ 0)
    (hbeP : bPlus + δPlus ≠ 0) (hbM : bMinus ≠ 0) (hbeM : bMinus + δMinus ≠ 0) (hc : c ≠ 0)
    (hcos : Real.cos (k / 2) ≠ 0) (n : ℤ) :
    IsUnit (qMatB bPlus δPlus bMinus δMinus c n (k : ℂ)).det := by
  rw [qMatB_eq_qTemplate]
  exact isUnit_det_qTemplate
    (div_ne_zero (cII_ne_zero hbeP hbeM hc n) (bII_ne_zero hbP hbM (n + 1)))
    (div_ne_zero (mul_ne_zero (bII_ne_zero hbP hbM (n - 1)) (bII_ne_zero hbP hbM n))
      (mul_ne_zero (cII_ne_zero hbeP hbeM hc (n - 1)) (dII_ne_zero hbeP hbeM hc (n - 1)))) hcos

end Papers.arxiv_2504_09565

end
