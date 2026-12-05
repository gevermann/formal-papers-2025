module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamanth Sreekanth, "Contraction Mapping:
   Case Studies", arXiv:2512.01050 (v1), https://arxiv.org/abs/2512.01050v1. Dedicated to the
   public domain (2025) under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see Section 4(b) of
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import PaperLib.Dynamics.Hyperbolic.HartmanGrobman
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Cutoff Bounds, Split Hyperbolic Maps, and Perko's Hölder Decay Estimates

This module formalizes the analytic estimates and discrete-time iteration setup from Section 2
of Shamanth Sreekanth, *"Contraction Mapping: Case Studies"* (`arXiv:2512.01050v1`), including
Euclidean-sum and Mean Value Theorem cutoff error bounds, discrete exponential dichotomy of
`L(y, z) = (B y, C z)`, backward-time inversion of `T(y, z) = (B y + Y(y, z), C z + Z(y, z))`,
repaired global `δ`-Hölder difference bounds for Perko's successive approximations `(Φ_k, Ψ_k)`,
and a concrete second-iterate support-separation witness.

## Main declarations

* **Euclidean-sum and Mean Value Theorem cutoff bounds**:
  `sqrt_norm_sq_add_le_add_norm`, `sqrt_norm_sq_add_lt_add_norm_iff`,
  `norm_prod_le_sqrt_norm_sq_add`, `sqrt_norm_sq_add_le_sqrt_two_mul_norm`,
  `norm_apply_le_mul_norm_of_norm_fderiv_le`, `norm_apply_le_mul_sqrt_of_norm_fderiv_le`,
  `norm_apply_le_mul_add_norm_of_norm_fderiv_le`, `lipschitzWith_prod_of_norm_fderiv_le`,
  `apply_eq_zero_of_two_mul_lt_add_norm`, `norm_apply_le_mul_radius_of_sq_supp`.
* **Split linear/nonlinear maps, discrete dichotomy, and inverse `T⁻¹`**:
  `linearSplitCLE`, `linearSplitCLE_def`, `linearSplitCLE_apply`, `linearSplitCLE_symm_apply`,
  `stableProjCLM`, `stableProjCLM_def`, `stableProjCLM_apply`,
  `hasDiscreteDichotomyWith_linearSplitCLE`, `nonlinearSplitMap`, `nonlinearSplitMap_def`,
  `nonlinearSplitMap_apply`, `nonlinearSplitMap_eq_perturbedHyperbolicMap`,
  `semiconj_nonlinearSplitMap_iff`, `unstable_conj_iff_inv_eq`, `stable_conj_iff_inv_eq`,
  `nonlinearSplitHomeomorph`, `nonlinearSplitHomeomorph_def`, `nonlinearSplitHomeomorph_apply`,
  `backwardStableErr`, `backwardStableErr_def`, `backwardStableErr_apply`,
  `backwardUnstableErr`, `backwardUnstableErr_def`, `backwardUnstableErr_apply`,
  `nonlinearSplitHomeomorph_symm_eq_add_backwardErr`,
  `nonlinearSplitHomeomorph_symm_eq_nonlinearSplitMap`.
* **Perko's successive approximations and repaired Hölder decay**:
  `perkoPhiIter`, `perkoPhiIter_zero`, `perkoPhiIter_succ`, `continuous_perkoPhiIter`,
  `perkoPhiIter_zero_pt`, `perkoSteepness`, `perkoSteepness_def`,
  `exists_delta_perkoSteepness_lt_one`, `perkoHolderConst`, `perkoHolderConst_def`,
  `perkoPsiIter`, `perkoPsiIter_zero`, `perkoPsiIter_succ`, `continuous_perkoPsiIter`,
  `perkoPsiIter_zero_pt`, `perkoPsiIter_one_eq_snd_of_two_mul_lt`, `norm_perkoPsiIter_sub_le`,
  `perkoPhiIter_nonlinearSplitMap_eq_perkoPsiIter_swap`,
  `norm_perkoPhiIter_nonlinearSplitMap_sub_le`, `backwardErrConst`, `backwardErrConst_def`,
  `backwardSuppRadius`, `backwardSuppRadius_def`, `norm_perkoPhiIter_sub_le`,
  `exists_perkoPsiIter_two_ne_snd_of_two_mul_lt`.

## Source correspondence

Corresponds to `arXiv:2512.01050v1`, Section 2 (`ContractionMapping-2.tex`, lines 558–707):
- Equation (7), lines 583–595: `sqrt_norm_sq_add_le_add_norm`, `sqrt_norm_sq_add_lt_add_norm_iff`,
  `norm_prod_le_sqrt_norm_sq_add`, `sqrt_norm_sq_add_le_sqrt_two_mul_norm`,
  `norm_apply_le_mul_norm_of_norm_fderiv_le`, `norm_apply_le_mul_sqrt_of_norm_fderiv_le`,
  `norm_apply_le_mul_add_norm_of_norm_fderiv_le`, `lipschitzWith_prod_of_norm_fderiv_le`,
  `apply_eq_zero_of_two_mul_lt_add_norm`, `norm_apply_le_mul_radius_of_sq_supp`.
- Equations (8)–(10), lines 601–635, 698–707: `linearSplitCLE`, `stableProjCLM`,
  `hasDiscreteDichotomyWith_linearSplitCLE`, `nonlinearSplitMap`,
  `nonlinearSplitMap_eq_perturbedHyperbolicMap`, `semiconj_nonlinearSplitMap_iff`,
  `unstable_conj_iff_inv_eq`, `stable_conj_iff_inv_eq`, `nonlinearSplitHomeomorph`,
  `backwardStableErr`, `backwardUnstableErr`, `nonlinearSplitHomeomorph_symm_eq_add_backwardErr`,
  `nonlinearSplitHomeomorph_symm_eq_nonlinearSplitMap`.
- Equations (11)–(12), lines 638–707: `perkoPsiIter`, `perkoPhiIter`, `continuous_perkoPsiIter`,
  `continuous_perkoPhiIter`, `perkoPsiIter_zero_pt`, `perkoPhiIter_zero_pt`,
  `perkoPsiIter_one_eq_snd_of_two_mul_lt`, `perkoSteepness`, `exists_delta_perkoSteepness_lt_one`,
  `perkoHolderConst`, `norm_perkoPsiIter_sub_le`,
  `perkoPhiIter_nonlinearSplitMap_eq_perkoPsiIter_swap`,
  `norm_perkoPhiIter_nonlinearSplitMap_sub_le`, `backwardErrConst`, `backwardSuppRadius`,
  `norm_perkoPhiIter_sub_le`, `exists_perkoPsiIter_two_ne_snd_of_two_mul_lt`.

## Formalization Notes

In `arXiv:2512.01050v1`, Section 2 (`ContractionMapping-2.tex`):
- Line 590 writes `√(|y₀|² + |z₀|²) < |y₀| + |z₀|` strictly, whereas equality holds when `y₀ = 0`
  or `z₀ = 0` (`sqrt_norm_sq_add_le_add_norm`, `sqrt_norm_sq_add_lt_add_norm_iff`).
- Line 646 remarks that `ψ_k(y, z) = z` for `|y| + |z| ≥ 2 S₀` for all `k`; this holds for
  `k ∈ {0, 1}` (`perkoPsiIter_one_eq_snd_of_two_mul_lt`), whereas for `k ≥ 2` the contraction `B`
  can map points with `‖y‖ > 2 S₀` and `z = 0` into the support of `Z`
  (`exists_perkoPsiIter_two_ne_snd_of_two_mul_lt`). The Hölder bound for `j ≥ 1` still holds on all
  of `Es × Eu` because the support condition on `Z` is used only in the base step `j = 1`.
- Equation (12) (line 676) and lines 690–693 bound `|C z|` by `c |z|` (`c = ‖C⁻¹‖ < 1`) rather than
  `‖C‖ |z|` and `(b + 2a)|y| + (‖C‖ + 2a)|z|` using `2 max(a, b, c)` rather than
  `2 max(2a, b, ‖C‖)` (cf. line 678). Using `‖C‖` and `max (2 * a) (max b ‖C‖)` in
  `perkoSteepness` restores the inductive bound while preserving `r < 1` for small `δ ∈ (0, 1)`;
  symmetrically, `norm_perkoPhiIter_sub_le` uses the dual backward parameters induced by `T⁻¹`.
-/

@[expose] public section

namespace Papers.arxiv_2512_01050

open Dynamics Function Set Filter
open scoped BoundedContinuousFunction NNReal Topology

/-! ### Section 1: Euclidean-sum and Mean Value Theorem cutoff error bounds -/

section NormInequalities

variable {Es Eu : Type*} [SeminormedAddCommGroup Es] [SeminormedAddCommGroup Eu]

/-- Subadditivity of the Euclidean norm combination: `√(‖y‖ ^ 2 + ‖z‖ ^ 2) ≤ ‖y‖ + ‖z‖`. -/
theorem sqrt_norm_sq_add_le_add_norm (y : Es) (z : Eu) : √(‖y‖ ^ 2 + ‖z‖ ^ 2) ≤ ‖y‖ + ‖z‖ :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg y, norm_nonneg z]⟩

/-- The product norm `‖(y, z)‖ = max ‖y‖ ‖z‖` is bounded above by `√(‖y‖ ^ 2 + ‖z‖ ^ 2)`. -/
theorem norm_prod_le_sqrt_norm_sq_add (y : Es) (z : Eu) : ‖(y, z)‖ ≤ √(‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  rw [Prod.norm_def]
  exact max_le (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖z‖]))
    (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖y‖]))

/-- The Euclidean norm combination `√(‖y‖ ^ 2 + ‖z‖ ^ 2)` is at most `√2 * ‖(y, z)‖`. -/
theorem sqrt_norm_sq_add_le_sqrt_two_mul_norm (y : Es) (z : Eu) :
    √(‖y‖ ^ 2 + ‖z‖ ^ 2) ≤ √2 * ‖(y, z)‖ := by
  have hy : ‖y‖ ≤ ‖(y, z)‖ := le_max_left ‖y‖ ‖z‖
  have hz : ‖z‖ ≤ ‖(y, z)‖ := le_max_right ‖y‖ ‖z‖
  exact (Real.sqrt_le_sqrt (by nlinarith [norm_nonneg y, norm_nonneg z] :
    ‖y‖ ^ 2 + ‖z‖ ^ 2 ≤ 2 * ‖(y, z)‖ ^ 2)).trans_eq
    (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)])

end NormInequalities

section StrictNormInequality

variable {Es Eu : Type*} [NormedAddCommGroup Es] [NormedAddCommGroup Eu]

/-- Strict inequality `√(‖y‖ ^ 2 + ‖z‖ ^ 2) < ‖y‖ + ‖z‖` holds iff `y ≠ 0` and `z ≠ 0`. -/
theorem sqrt_norm_sq_add_lt_add_norm_iff (y : Es) (z : Eu) :
    √(‖y‖ ^ 2 + ‖z‖ ^ 2) < ‖y‖ + ‖z‖ ↔ y ≠ 0 ∧ z ≠ 0 := by
  refine ⟨fun hlt ↦ ⟨fun hy ↦ ?_, fun hz ↦ ?_⟩, fun ⟨hy, hz⟩ ↦ ?_⟩
  · simp only [hy, norm_zero, sq, zero_mul, zero_add, Real.sqrt_mul_self (norm_nonneg z),
      lt_irrefl] at hlt
  · simp only [hz, norm_zero, sq, zero_mul, add_zero, Real.sqrt_mul_self (norm_nonneg y),
      lt_irrefl] at hlt
  · have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
    exact (Real.sqrt_lt' (by positivity)).mpr (by nlinarith)

end StrictNormInequality

section CutoffMeanValueBounds

variable {Es Eu F : Type*} [NormedAddCommGroup Es] [NormedSpace ℝ Es]
  [NormedAddCommGroup Eu] [NormedSpace ℝ Eu] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Mean Value Theorem bound `‖Y p‖ ≤ a * ‖p‖` when `Y 0 = 0` and `‖fderiv ℝ Y p‖ ≤ a`. -/
theorem norm_apply_le_mul_norm_of_norm_fderiv_le {Y : Es × Eu → F} {a : ℝ}
    (hY0 : Y 0 = 0) (hDiff : Differentiable ℝ Y) (ha : ∀ p, ‖fderiv ℝ Y p‖ ≤ a) (p : Es × Eu) :
    ‖Y p‖ ≤ a * ‖p‖ := by
  simpa only [hY0, sub_zero] using Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ)
    (fun q _ ↦ hDiff q) (fun q _ ↦ ha q) convex_univ (mem_univ (0 : Es × Eu)) (mem_univ p)

/-- Mean Value Theorem Euclidean-radius bound `‖Y (y, z)‖ ≤ a * √(‖y‖ ^ 2 + ‖z‖ ^ 2)`. -/
theorem norm_apply_le_mul_sqrt_of_norm_fderiv_le {Y : Es × Eu → F} {a : ℝ}
    (hY0 : Y 0 = 0) (hDiff : Differentiable ℝ Y) (ha : ∀ p, ‖fderiv ℝ Y p‖ ≤ a)
    (y : Es) (z : Eu) : ‖Y (y, z)‖ ≤ a * √(‖y‖ ^ 2 + ‖z‖ ^ 2) :=
  (norm_apply_le_mul_norm_of_norm_fderiv_le hY0 hDiff ha (y, z)).trans
    (mul_le_mul_of_nonneg_left (norm_prod_le_sqrt_norm_sq_add y z) ((norm_nonneg _).trans (ha 0)))

/-- Mean Value Theorem component-sum bound `‖Y (y, z)‖ ≤ a * (‖y‖ + ‖z‖)`. -/
theorem norm_apply_le_mul_add_norm_of_norm_fderiv_le {Y : Es × Eu → F} {a : ℝ}
    (hY0 : Y 0 = 0) (hDiff : Differentiable ℝ Y) (ha : ∀ p, ‖fderiv ℝ Y p‖ ≤ a)
    (y : Es) (z : Eu) : ‖Y (y, z)‖ ≤ a * (‖y‖ + ‖z‖) :=
  (norm_apply_le_mul_sqrt_of_norm_fderiv_le hY0 hDiff ha y z).trans
    (mul_le_mul_of_nonneg_left (sqrt_norm_sq_add_le_add_norm y z) ((norm_nonneg _).trans (ha 0)))

/-- If `Y` and `Z` have Fréchet derivatives bounded by `a`, `(Y, Z)` is `a.toNNReal`-Lipschitz. -/
theorem lipschitzWith_prod_of_norm_fderiv_le {Y : Es × Eu → Es} {Z : Es × Eu → Eu} {a : ℝ}
    (hDiffY : Differentiable ℝ Y) (hDiffZ : Differentiable ℝ Z)
    (haY : ∀ p, ‖fderiv ℝ Y p‖ ≤ a) (haZ : ∀ p, ‖fderiv ℝ Z p‖ ≤ a) :
    LipschitzWith (Real.toNNReal a) (fun p ↦ (Y p, Z p)) := by
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (haY 0)
  have hLY : LipschitzWith (Real.toNNReal a) Y := lipschitzWith_of_nnNorm_fderiv_le hDiffY fun p ↦
    Subtype.mk_le_mk.mpr ((haY p).trans_eq (Real.coe_toNNReal a ha0).symm)
  have hLZ : LipschitzWith (Real.toNNReal a) Z := lipschitzWith_of_nnNorm_fderiv_le hDiffZ fun p ↦
    Subtype.mk_le_mk.mpr ((haZ p).trans_eq (Real.coe_toNNReal a ha0).symm)
  simpa only [max_self] using LipschitzWith.prodMk hLY hLZ

end CutoffMeanValueBounds

section CutoffSupportBounds

variable {Es Eu F : Type*} [SeminormedAddCommGroup Es] [SeminormedAddCommGroup Eu]
  [SeminormedAddCommGroup F]

/-- Vanishing on `{s₀ ^ 2 < ‖y‖ ^ 2 + ‖z‖ ^ 2}` (`0 < s₀`) implies vanishing on
`{2 * s₀ < ‖y‖ + ‖z‖}`. -/
theorem apply_eq_zero_of_two_mul_lt_add_norm {Y : Es × Eu → F} {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hsupp : ∀ y z, s₀ ^ 2 < ‖y‖ ^ 2 + ‖z‖ ^ 2 → Y (y, z) = 0) {y : Es} {z : Eu}
    (hyz : 2 * s₀ < ‖y‖ + ‖z‖) : Y (y, z) = 0 :=
  hsupp y z (by nlinarith [sq_nonneg (‖y‖ - ‖z‖), sq_pos_of_pos hs₀])

/-- Global uniform bound `‖Y p‖ ≤ a * s₀` from Euclidean support radius `s₀` and linear growth. -/
theorem norm_apply_le_mul_radius_of_sq_supp {Y : Es × Eu → F} {a s₀ : ℝ}
    (ha : 0 ≤ a) (hs₀ : 0 < s₀) (hsupp : ∀ y z, s₀ ^ 2 < ‖y‖ ^ 2 + ‖z‖ ^ 2 → Y (y, z) = 0)
    (hbound : ∀ y z, ‖Y (y, z)‖ ≤ a * √(‖y‖ ^ 2 + ‖z‖ ^ 2)) (p : Es × Eu) : ‖Y p‖ ≤ a * s₀ := by
  rcases lt_or_ge (s₀ ^ 2) (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) with hlt | hle
  · rw [show p = (p.1, p.2) from rfl, hsupp p.1 p.2 hlt, norm_zero]
    exact mul_nonneg ha hs₀.le
  · exact (hbound p.1 p.2).trans
      (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq hs₀.le)) ha)

end CutoffSupportBounds

/-! ### Section 2: Split linear map, discrete dichotomy, nonlinear split map, and inverse `T⁻¹` -/

section SplitLinearAndNonlinearMaps

variable {Es Eu : Type*} [NormedAddCommGroup Es] [NormedSpace ℝ Es]
  [NormedAddCommGroup Eu] [NormedSpace ℝ Eu]

/-- Block-diagonal continuous linear automorphism `L(y, z) = (B y, C z)` on `Es × Eu`. -/
def linearSplitCLE (B : Es ≃L[ℝ] Es) (C : Eu ≃L[ℝ] Eu) : (Es × Eu) ≃L[ℝ] (Es × Eu) :=
  B.prodCongr C

/-- Definitional unfolding of `linearSplitCLE`. -/
lemma linearSplitCLE_def (B : Es ≃L[ℝ] Es) (C : Eu ≃L[ℝ] Eu) :
    linearSplitCLE B C = B.prodCongr C := rfl

@[simp, grind =]
lemma linearSplitCLE_apply (B : Es ≃L[ℝ] Es) (C : Eu ≃L[ℝ] Eu) (p : Es × Eu) :
    linearSplitCLE B C p = (B p.1, C p.2) := rfl

@[simp, grind =]
lemma linearSplitCLE_symm_apply (B : Es ≃L[ℝ] Es) (C : Eu ≃L[ℝ] Eu) (p : Es × Eu) :
    (linearSplitCLE B C).symm p = (B.symm p.1, C.symm p.2) := rfl

private lemma linearSplitCLE_pow_apply (B : Es ≃L[ℝ] Es) (C : Eu ≃L[ℝ] Eu) (n : ℕ) (p : Es × Eu) :
    ((linearSplitCLE B C) ^ n) p = ((B ^ n) p.1, (C ^ n) p.2) := by
  induction n generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', pow_succ']
    change (B (((linearSplitCLE B C) ^ k) p).1, C (((linearSplitCLE B C) ^ k) p).2) = _
    rw [ih]
    rfl

private lemma norm_cle_pow_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E ≃L[ℝ] E) (n : ℕ) (x : E) : ‖(A ^ n) x‖ ≤ ‖(A : E →L[ℝ] E)‖ ^ n * ‖x‖ := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, one_mul]
    exact le_rfl
  | succ k ih =>
    rw [pow_succ']
    change ‖A ((A ^ k) x)‖ ≤ _
    exact ((A : E →L[ℝ] E).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left ih (norm_nonneg _)).trans_eq (by rw [pow_succ', mul_assoc]))

/-- Canonical continuous linear projection `(y, z) ↦ (y, 0)` onto the stable factor `Es × {0}`. -/
def stableProjCLM : (Es × Eu) →L[ℝ] (Es × Eu) :=
  (ContinuousLinearMap.inl ℝ Es Eu).comp (ContinuousLinearMap.fst ℝ Es Eu)

/-- Definitional unfolding of `stableProjCLM`. -/
lemma stableProjCLM_def : (stableProjCLM : (Es × Eu) →L[ℝ] (Es × Eu)) =
    (ContinuousLinearMap.inl ℝ Es Eu).comp (ContinuousLinearMap.fst ℝ Es Eu) := rfl

@[simp, grind =]
lemma stableProjCLM_apply (p : Es × Eu) : stableProjCLM p = (p.1, 0) := rfl

/-- When `‖B‖ < 1` and `‖C⁻¹‖ < 1`, `linearSplitCLE B C` admits a discrete exponential dichotomy
with projection `stableProjCLM`, constant `1`, and rate `max (max ‖B‖ ‖C⁻¹‖) (1 / 2)`. -/
theorem hasDiscreteDichotomyWith_linearSplitCLE (B : Es ≃L[ℝ] Es) (C : Eu ≃L[ℝ] Eu)
    (hB : ‖(B : Es →L[ℝ] Es)‖ < 1) (hC : ‖(C.symm : Eu →L[ℝ] Eu)‖ < 1) :
    HasDiscreteDichotomyWith (linearSplitCLE B C) stableProjCLM 1
      (max (max ‖(B : Es →L[ℝ] Es)‖ ‖(C.symm : Eu →L[ℝ] Eu)‖) (1 / 2)) := by
  set lam := max (max ‖(B : Es →L[ℝ] Es)‖ ‖(C.symm : Eu →L[ℝ] Eu)‖) (1 / 2)
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  refine hasDiscreteDichotomyWith_iff.mpr
    ⟨ContinuousLinearMap.ext fun p ↦ by simp, ContinuousLinearMap.ext fun p ↦ by simp,
      le_rfl, hlam_pos, max_lt (max_lt hB hC) (by norm_num), fun n v ↦ ?_, fun n v ↦ ?_⟩
  · rw [stableProjCLM_apply, linearSplitCLE_pow_apply, map_zero, Prod.norm_def, norm_zero,
      max_eq_left (norm_nonneg _), one_mul]
    exact (norm_cle_pow_apply_le B n v.1).trans (mul_le_mul
      (pow_le_pow_left₀ (norm_nonneg _) ((le_max_left _ _).trans (le_max_left _ _)) n)
      (le_max_left ‖v.1‖ ‖v.2‖) (norm_nonneg _) (pow_nonneg hlam_pos.le n))
  · have hsub : v - stableProjCLM v = (0, v.2) := by ext <;> simp
    have hsymm : (linearSplitCLE B C).symm = linearSplitCLE B.symm C.symm := rfl
    rw [hsub, hsymm, linearSplitCLE_pow_apply, map_zero, Prod.norm_def, norm_zero,
      max_eq_right (norm_nonneg _), one_mul]
    exact (norm_cle_pow_apply_le C.symm n v.2).trans (mul_le_mul
      (pow_le_pow_left₀ (norm_nonneg _) ((le_max_right _ _).trans (le_max_left _ _)) n)
      (le_max_right ‖v.1‖ ‖v.2‖) (norm_nonneg _) (pow_nonneg hlam_pos.le n))

/-- Perturbed nonlinear split map `T(y, z) = (B y + Y(y, z), C z + Z(y, z))` on `Es × Eu`. -/
def nonlinearSplitMap (B : Es ≃L[ℝ] Es) (C : Eu ≃L[ℝ] Eu)
    (Y : Es × Eu → Es) (Z : Es × Eu → Eu) (p : Es × Eu) : Es × Eu :=
  (B p.1 + Y p, C p.2 + Z p)

/-- Definitional unfolding of `nonlinearSplitMap`. -/
lemma nonlinearSplitMap_def (B : Es ≃L[ℝ] Es) (C : Eu ≃L[ℝ] Eu)
    (Y : Es × Eu → Es) (Z : Es × Eu → Eu) :
    nonlinearSplitMap B C Y Z = fun p ↦ (B p.1 + Y p, C p.2 + Z p) := rfl

@[simp, grind =]
lemma nonlinearSplitMap_apply (B : Es ≃L[ℝ] Es) (C : Eu ≃L[ℝ] Eu)
    (Y : Es × Eu → Es) (Z : Es × Eu → Eu) (p : Es × Eu) :
    nonlinearSplitMap B C Y Z p = (B p.1 + Y p, C p.2 + Z p) := rfl

/-- `nonlinearSplitMap B C Y Z` coincides with `perturbedHyperbolicMap (linearSplitCLE B C)`
applied to `p ↦ (Y p, Z p)`. -/
theorem nonlinearSplitMap_eq_perturbedHyperbolicMap (B : Es ≃L[ℝ] Es) (C : Eu ≃L[ℝ] Eu)
    (Y : Es × Eu → Es) (Z : Es × Eu → Eu) :
    nonlinearSplitMap B C Y Z =
      perturbedHyperbolicMap (linearSplitCLE B C) (fun p ↦ (Y p, Z p)) :=
  funext fun p ↦ by simp

/-- Block decomposition of the semiconjugacy identity `H ∘ T = L ∘ H` for `H = (Φ, Ψ)` into coupled
stable and unstable functional equations. -/
theorem semiconj_nonlinearSplitMap_iff (B : Es ≃L[ℝ] Es) (C : Eu ≃L[ℝ] Eu)
    (Y : Es × Eu → Es) (Z : Es × Eu → Eu) (Φ : Es × Eu → Es) (Ψ : Es × Eu → Eu) :
    (∀ p, (Φ (nonlinearSplitMap B C Y Z p), Ψ (nonlinearSplitMap B C Y Z p)) =
        linearSplitCLE B C (Φ p, Ψ p)) ↔
      (∀ y z, Φ (B y + Y (y, z), C z + Z (y, z)) = B (Φ (y, z))) ∧
        (∀ y z, Ψ (B y + Y (y, z), C z + Z (y, z)) = C (Ψ (y, z))) := by
  simp only [Prod.forall, nonlinearSplitMap_apply, linearSplitCLE_apply, Prod.mk.injEq]
  exact ⟨fun h ↦ ⟨fun y z ↦ (h y z).1, fun y z ↦ (h y z).2⟩,
    fun ⟨h1, h2⟩ y z ↦ ⟨h1 y z, h2 y z⟩⟩

end SplitLinearAndNonlinearMaps

section ConjRearrangements

/-- Forward-time fixed-point rearrangement `Ψ (T p) = C (Ψ p) ↔ Ψ p = C⁻¹ (Ψ (T p))`. -/
theorem unstable_conj_iff_inv_eq {Es Eu : Type*} [NormedAddCommGroup Eu] [NormedSpace ℝ Eu]
    (C : Eu ≃L[ℝ] Eu) (T : Es × Eu → Es × Eu) (Ψ : Es × Eu → Eu) (p : Es × Eu) :
    Ψ (T p) = C (Ψ p) ↔ Ψ p = C.symm (Ψ (T p)) :=
  ⟨fun h ↦ by rw [h, C.symm_apply_apply], fun h ↦ by rw [h, C.apply_symm_apply]⟩

/-- Backward-time rearrangement `(∀ p, Φ (T p) = B (Φ p)) ↔ (∀ p, Φ p = B (Φ (T⁻¹ p)))` along a
homeomorphism `T : (Es × Eu) ≃ₜ (Es × Eu)`. -/
theorem stable_conj_iff_inv_eq {Es Eu : Type*} [NormedAddCommGroup Es] [NormedSpace ℝ Es]
    [TopologicalSpace Eu] (B : Es ≃L[ℝ] Es) (T : (Es × Eu) ≃ₜ (Es × Eu)) (Φ : Es × Eu → Es) :
    (∀ p, Φ (T p) = B (Φ p)) ↔ ∀ p, Φ p = B (Φ (T.symm p)) :=
  ⟨fun h p ↦ by simpa only [T.apply_symm_apply] using h (T.symm p),
    fun h p ↦ by simpa only [T.symm_apply_apply] using h (T p)⟩

end ConjRearrangements

section NonlinearSplitInverse

variable {Es Eu : Type*} [NormedAddCommGroup Es] [NormedSpace ℝ Es] [CompleteSpace Es]
  [NormedAddCommGroup Eu] [NormedSpace ℝ Eu] [CompleteSpace Eu]
  (B : Es ≃L[ℝ] Es) (C : Eu ≃L[ℝ] Eu) {Y : Es × Eu → Es} {Z : Es × Eu → Eu} {L_YZ : ℝ≥0}
  (hYZ : LipschitzWith L_YZ (fun p ↦ (Y p, Z p)))
  (hLT : (L_YZ : ℝ) * ‖((linearSplitCLE B C).symm : (Es × Eu) →L[ℝ] (Es × Eu))‖ < 1)

/-- Global bi-Lipschitz homeomorphism `(Es × Eu) ≃ₜ (Es × Eu)` induced by `nonlinearSplitMap`. -/
noncomputable def nonlinearSplitHomeomorph : (Es × Eu) ≃ₜ (Es × Eu) :=
  perturbedHyperbolicHomeomorph (linearSplitCLE B C) hYZ hLT

/-- Definitional unfolding of `nonlinearSplitHomeomorph`. -/
lemma nonlinearSplitHomeomorph_def : nonlinearSplitHomeomorph B C hYZ hLT =
    perturbedHyperbolicHomeomorph (linearSplitCLE B C) hYZ hLT := rfl

@[simp, grind =]
lemma nonlinearSplitHomeomorph_apply (p : Es × Eu) :
    nonlinearSplitHomeomorph B C hYZ hLT p = nonlinearSplitMap B C Y Z p := by
  rw [nonlinearSplitHomeomorph_def, perturbedHyperbolicHomeomorph_apply,
    nonlinearSplitMap_eq_perturbedHyperbolicMap, perturbedHyperbolicMap_apply]

/-- Backward-time stable nonlinear error `Y₁(p) = -B⁻¹(Y(T⁻¹ p))` of `nonlinearSplitHomeomorph`. -/
noncomputable def backwardStableErr (p : Es × Eu) : Es :=
  -B.symm (Y ((nonlinearSplitHomeomorph B C hYZ hLT).symm p))

/-- Definitional unfolding of `backwardStableErr`. -/
lemma backwardStableErr_def : backwardStableErr B C hYZ hLT =
    fun p ↦ -B.symm (Y ((nonlinearSplitHomeomorph B C hYZ hLT).symm p)) := rfl

@[simp, grind =]
lemma backwardStableErr_apply (p : Es × Eu) :
    backwardStableErr B C hYZ hLT p =
      -B.symm (Y ((nonlinearSplitHomeomorph B C hYZ hLT).symm p)) := rfl

/-- Backward-time unstable nonlinear error `Z₁(p) = -C⁻¹(Z(T⁻¹ p))` of `T`. -/
noncomputable def backwardUnstableErr (p : Es × Eu) : Eu :=
  -C.symm (Z ((nonlinearSplitHomeomorph B C hYZ hLT).symm p))

/-- Definitional unfolding of `backwardUnstableErr`. -/
lemma backwardUnstableErr_def : backwardUnstableErr B C hYZ hLT =
    fun p ↦ -C.symm (Z ((nonlinearSplitHomeomorph B C hYZ hLT).symm p)) := rfl

@[simp, grind =]
lemma backwardUnstableErr_apply (p : Es × Eu) :
    backwardUnstableErr B C hYZ hLT p =
      -C.symm (Z ((nonlinearSplitHomeomorph B C hYZ hLT).symm p)) := rfl

/-- Explicit block decomposition `T⁻¹(y, z) = (B⁻¹ y + Y₁(y, z), C⁻¹ z + Z₁(y, z))` of `T⁻¹`. -/
theorem nonlinearSplitHomeomorph_symm_eq_add_backwardErr (y : Es) (z : Eu) :
    (nonlinearSplitHomeomorph B C hYZ hLT).symm (y, z) =
      (B.symm y + backwardStableErr B C hYZ hLT (y, z),
       C.symm z + backwardUnstableErr B C hYZ hLT (y, z)) := by
  set T := nonlinearSplitHomeomorph B C hYZ hLT
  set q := T.symm (y, z)
  have hTq : nonlinearSplitMap B C Y Z q = (y, z) :=
    nonlinearSplitHomeomorph_apply B C hYZ hLT q ▸ T.apply_symm_apply (y, z)
  have hBy : B.symm y = q.1 + B.symm (Y q) := by
    rw [← (Prod.mk.inj hTq).1, map_add, B.symm_apply_apply]
  have hCz : C.symm z = q.2 + C.symm (Z q) := by
    rw [← (Prod.mk.inj hTq).2, map_add, C.symm_apply_apply]
  exact Prod.ext
    (by
      rw [backwardStableErr_apply, hBy]
      change q.1 = q.1 + B.symm (Y q) + -B.symm (Y q)
      abel)
    (by
      rw [backwardUnstableErr_apply, hCz]
      change q.2 = q.2 + C.symm (Z q) + -C.symm (Z q)
      abel)

/-- `(nonlinearSplitHomeomorph B C hYZ hLT).symm` equals `nonlinearSplitMap B.symm C.symm` with
perturbations `backwardStableErr` and `backwardUnstableErr`. -/
theorem nonlinearSplitHomeomorph_symm_eq_nonlinearSplitMap :
    ⇑(nonlinearSplitHomeomorph B C hYZ hLT).symm =
      nonlinearSplitMap B.symm C.symm (backwardStableErr B C hYZ hLT)
        (backwardUnstableErr B C hYZ hLT) :=
  funext fun ⟨y, z⟩ ↦ nonlinearSplitHomeomorph_symm_eq_add_backwardErr B C hYZ hLT y z

end NonlinearSplitInverse

/-! ### Section 3: Perko's successive approximations `Ψ_k, Φ_k` and repaired Hölder decay -/

section PerkoPhiIterBasic

variable {Es Eu : Type*} [NormedAddCommGroup Es] [NormedSpace ℝ Es]

/-- Perko's backward successive approximations `Φ_0(y, z) = y`, `Φ_{k+1}(p) = B(Φ_k(Tinv p))`. -/
def perkoPhiIter (B : Es ≃L[ℝ] Es) (Tinv : Es × Eu → Es × Eu) : ℕ → Es × Eu → Es
  | 0 => fun p ↦ p.1
  | k + 1 => fun p ↦ B (perkoPhiIter B Tinv k (Tinv p))

@[simp, grind =]
lemma perkoPhiIter_zero (B : Es ≃L[ℝ] Es) (Tinv : Es × Eu → Es × Eu) (p : Es × Eu) :
    perkoPhiIter B Tinv 0 p = p.1 := rfl

@[simp, grind =]
lemma perkoPhiIter_succ (B : Es ≃L[ℝ] Es) (Tinv : Es × Eu → Es × Eu) (k : ℕ) (p : Es × Eu) :
    perkoPhiIter B Tinv (k + 1) p = B (perkoPhiIter B Tinv k (Tinv p)) := rfl

/-- Continuity of `perkoPhiIter B Tinv k` for every `k : ℕ` when `Tinv` is continuous. -/
theorem continuous_perkoPhiIter [TopologicalSpace Eu] (B : Es ≃L[ℝ] Es) {Tinv : Es × Eu → Es × Eu}
    (hTinv : Continuous Tinv) (k : ℕ) : Continuous (perkoPhiIter B Tinv k) := by
  induction k with
  | zero => exact continuous_fst
  | succ _ ih => exact (B : Es →L[ℝ] Es).continuous.comp (ih.comp hTinv)

/-- Every iterate `perkoPhiIter B Tinv k` maps `0` to `0` when `Tinv 0 = 0`. -/
theorem perkoPhiIter_zero_pt [Zero Eu] (B : Es ≃L[ℝ] Es) {Tinv : Es × Eu → Es × Eu}
    (hTinv0 : Tinv 0 = 0) (k : ℕ) : perkoPhiIter B Tinv k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ _ ih => rw [perkoPhiIter_succ, hTinv0, ih, map_zero]

end PerkoPhiIterBasic

section PerkoSteepnessScalars

/-- Repaired steepness ratio `r = c * (2 * max (2 * a) (max b Cnorm)) ^ δ`. -/
noncomputable def perkoSteepness (a b c Cnorm δ : ℝ) : ℝ :=
  c * (2 * max (2 * a) (max b Cnorm)) ^ δ

/-- Definitional unfolding of `perkoSteepness`. -/
lemma perkoSteepness_def (a b c Cnorm δ : ℝ) :
    perkoSteepness a b c Cnorm δ = c * (2 * max (2 * a) (max b Cnorm)) ^ δ := rfl

private lemma perkoSteepness_nonneg {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (b Cnorm δ : ℝ) :
    0 ≤ perkoSteepness a b c Cnorm δ :=
  mul_nonneg hc (Real.rpow_nonneg
    (mul_nonneg zero_le_two (le_trans (by positivity) (le_max_left (2 * a) (max b Cnorm)))) δ)

/-- Whenever `0 ≤ a, b, Cnorm` and `0 ≤ c < 1`, some `δ ∈ (0, 1)` satisfies
`perkoSteepness a b c Cnorm δ < 1`. -/
theorem exists_delta_perkoSteepness_lt_one {a b c Cnorm : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hCnorm : 0 ≤ Cnorm) (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1, perkoSteepness a b c Cnorm δ < 1 := by
  set M := 2 * max (2 * a) (max b Cnorm)
  set K := 2 * (2 * a + b + Cnorm) + 1
  have hM0 : 0 ≤ M := mul_nonneg zero_le_two (le_trans (by positivity) (le_max_left _ _))
  have hMK : M ≤ K := by
    have : max b Cnorm ≤ 2 * a + b + Cnorm := max_le (by linarith) (by linarith)
    have := max_le (by linarith : 2 * a ≤ 2 * a + b + Cnorm) this
    linarith
  have hcont : ContinuousAt (fun δ : ℝ ↦ c * K ^ δ) 0 :=
    continuousAt_const.mul (Real.continuousAt_const_rpow (by linarith : (0 : ℝ) < K).ne')
  have h0 : c * K ^ (0 : ℝ) < 1 := by simpa only [Real.rpow_zero, mul_one] using hc1
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually (gt_mem_nhds h0))
  set δ := min (r / 2) (1 / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hr_pos) (by norm_num)
  have hdist : dist δ 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]
    exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  exact ⟨δ, ⟨hδ0, (min_le_right _ _).trans_lt (by norm_num)⟩,
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hM0 hMK hδ0.le) hc0).trans_lt (hr hdist)⟩

/-- Starting Hölder constant `M = a * c * (2 * s₀) ^ (1 - δ) / r` (or `0` when `r = 0`). -/
noncomputable def perkoHolderConst (a s₀ c r δ : ℝ) : ℝ :=
  if r = 0 then 0 else a * c * (2 * s₀) ^ (1 - δ) / r

/-- Definitional unfolding of `perkoHolderConst`. -/
lemma perkoHolderConst_def (a s₀ c r δ : ℝ) :
    perkoHolderConst a s₀ c r δ = if r = 0 then 0 else a * c * (2 * s₀) ^ (1 - δ) / r := rfl

end PerkoSteepnessScalars

section PerkoPsiAndHolderBounds

variable {Es Eu : Type*} [NormedAddCommGroup Es] [NormedSpace ℝ Es]
  [NormedAddCommGroup Eu] [NormedSpace ℝ Eu] (B : Es ≃L[ℝ] Es) (C : Eu ≃L[ℝ] Eu)

/-- Perko's forward successive approximations `Ψ_0(y, z) = z`, `Ψ_{k+1}(p) = C⁻¹(Ψ_k(T p))`. -/
def perkoPsiIter (Y : Es × Eu → Es) (Z : Es × Eu → Eu) : ℕ → Es × Eu → Eu
  | 0 => fun p ↦ p.2
  | k + 1 => fun p ↦ C.symm (perkoPsiIter Y Z k (nonlinearSplitMap B C Y Z p))

@[simp, grind =]
lemma perkoPsiIter_zero (Y : Es × Eu → Es) (Z : Es × Eu → Eu) (p : Es × Eu) :
    perkoPsiIter B C Y Z 0 p = p.2 := rfl

@[simp, grind =]
lemma perkoPsiIter_succ (Y : Es × Eu → Es) (Z : Es × Eu → Eu) (k : ℕ) (p : Es × Eu) :
    perkoPsiIter B C Y Z (k + 1) p =
      C.symm (perkoPsiIter B C Y Z k (nonlinearSplitMap B C Y Z p)) := rfl

/-- Continuity of `perkoPsiIter B C Y Z k` for every `k : ℕ` when `Y` and `Z` are continuous. -/
theorem continuous_perkoPsiIter {Y : Es × Eu → Es} {Z : Es × Eu → Eu}
    (hY : Continuous Y) (hZ : Continuous Z) (k : ℕ) : Continuous (perkoPsiIter B C Y Z k) := by
  have hT : Continuous (nonlinearSplitMap B C Y Z) :=
    (((B : Es →L[ℝ] Es).continuous.comp continuous_fst).add hY).prodMk
      (((C : Eu →L[ℝ] Eu).continuous.comp continuous_snd).add hZ)
  induction k with
  | zero => exact continuous_snd
  | succ _ ih => exact (C.symm : Eu →L[ℝ] Eu).continuous.comp (ih.comp hT)

/-- Every iterate `perkoPsiIter B C Y Z k` maps `0` to `0` when `Y 0 = 0` and `Z 0 = 0`. -/
theorem perkoPsiIter_zero_pt {Y : Es × Eu → Es} {Z : Es × Eu → Eu}
    (hY0 : Y 0 = 0) (hZ0 : Z 0 = 0) (k : ℕ) : perkoPsiIter B C Y Z k 0 = 0 := by
  have hT0 : nonlinearSplitMap B C Y Z 0 = 0 := by simp [hY0, hZ0]
  induction k with
  | zero => rfl
  | succ _ ih => rw [perkoPsiIter_succ, hT0, ih, map_zero]

/-- Outside the cutoff support (`2 * s₀ < ‖y‖ + ‖z‖`), `perkoPsiIter B C Y Z 1 (y, z) = z`. -/
theorem perkoPsiIter_one_eq_snd_of_two_mul_lt (Y : Es × Eu → Es) {Z : Es × Eu → Eu} {s₀ : ℝ}
    (hZ_supp : ∀ y z, 2 * s₀ < ‖y‖ + ‖z‖ → Z (y, z) = 0) {y : Es} {z : Eu}
    (hyz : 2 * s₀ < ‖y‖ + ‖z‖) : perkoPsiIter B C Y Z 1 (y, z) = z := by
  simp [hZ_supp y z hyz]

/-- Repaired inductive `δ`-Hölder difference bound for Perko's forward-unstable iterates `Ψ_j`. -/
theorem norm_perkoPsiIter_sub_le {Y : Es × Eu → Es} {Z : Es × Eu → Eu} {a s₀ δ : ℝ}
    (hs₀ : 0 < s₀) (ha : 0 ≤ a) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hY : ∀ y z, ‖Y (y, z)‖ ≤ a * (‖y‖ + ‖z‖)) (hZ : ∀ y z, ‖Z (y, z)‖ ≤ a * (‖y‖ + ‖z‖))
    (hZ_supp : ∀ y z, 2 * s₀ < ‖y‖ + ‖z‖ → Z (y, z) = 0)
    {j : ℕ} (hj : 1 ≤ j) (y : Es) (z : Eu) :
    ‖perkoPsiIter B C Y Z j (y, z) - perkoPsiIter B C Y Z (j - 1) (y, z)‖ ≤
      perkoHolderConst a s₀ ‖(C.symm : Eu →L[ℝ] Eu)‖
        (perkoSteepness a ‖(B : Es →L[ℝ] Es)‖ ‖(C.symm : Eu →L[ℝ] Eu)‖ ‖(C : Eu →L[ℝ] Eu)‖ δ) δ *
        (perkoSteepness a ‖(B : Es →L[ℝ] Es)‖ ‖(C.symm : Eu →L[ℝ] Eu)‖ ‖(C : Eu →L[ℝ] Eu)‖ δ) ^ j *
        (‖y‖ + ‖z‖) ^ δ := by
  set b := ‖(B : Es →L[ℝ] Es)‖
  set c := ‖(C.symm : Eu →L[ℝ] Eu)‖
  set Cnorm := ‖(C : Eu →L[ℝ] Eu)‖
  set S := 2 * max (2 * a) (max b Cnorm)
  set r := perkoSteepness a b c Cnorm δ
  set M := perkoHolderConst a s₀ c r δ
  have hc0 : 0 ≤ c := norm_nonneg _
  have hS0 : 0 ≤ S := mul_nonneg zero_le_two (le_trans (by positivity) (le_max_left _ _))
  have hr0 : 0 ≤ r := perkoSteepness_nonneg ha hc0 b Cnorm δ
  rcases eq_or_lt_of_le hr0 with hr_zero | hr_pos
  · have hw0 : ∀ w : Eu, w = 0 := fun w ↦ by
      rcases mul_eq_zero.mp hr_zero.symm with hc_zero | hS_pow_zero
      · rw [← C.symm_apply_apply w]
        refine norm_le_zero_iff.mp (((C.symm : Eu →L[ℝ] Eu).le_opNorm (C w)).trans_eq ?_)
        change c * ‖C w‖ = 0
        rw [hc_zero, zero_mul]
      · have hS_zero : S = 0 := by
          by_contra hSne
          exact absurd hS_pow_zero
            (Real.rpow_pos_of_pos (lt_of_le_of_ne hS0 (Ne.symm hSne)) δ).ne'
        have hC_le : Cnorm ≤ 0 := by
          have h1 : Cnorm ≤ max (2 * a) (max b Cnorm) :=
            (le_max_right b Cnorm).trans (le_max_right _ _)
          linarith
        rw [← C.apply_symm_apply w]
        exact norm_le_zero_iff.mp (((C : Eu →L[ℝ] Eu).le_opNorm (C.symm w)).trans
          (mul_nonpos_of_nonpos_of_nonneg hC_le (norm_nonneg _)))
    rw [hw0 (perkoPsiIter B C Y Z j (y, z)), hw0 (perkoPsiIter B C Y Z (j - 1) (y, z)),
      sub_self, norm_zero]
    have hM_zero : M = 0 := by simp only [M, perkoHolderConst_def, ← hr_zero, ↓reduceIte]
    rw [hM_zero, zero_mul, zero_mul]
  · have hM_eq : M = a * c * (2 * s₀) ^ (1 - δ) / r := by
      simp only [M, perkoHolderConst_def, hr_pos.ne', ↓reduceIte]
    have hM0 : 0 ≤ M := hM_eq ▸ div_nonneg
      (mul_nonneg (mul_nonneg ha hc0) (Real.rpow_nonneg (by positivity) _)) hr_pos.le
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    simp only [Nat.add_sub_cancel]
    induction k generalizing y z with
    | zero =>
      have hdiff : perkoPsiIter B C Y Z 1 (y, z) - perkoPsiIter B C Y Z 0 (y, z) =
          C.symm (Z (y, z)) := by
        rw [perkoPsiIter_succ, perkoPsiIter_zero, perkoPsiIter_zero, nonlinearSplitMap_apply,
          map_add, C.symm_apply_apply, add_sub_cancel_left]
      rw [Nat.zero_add, hdiff, pow_one, hM_eq, div_mul_cancel₀ _ hr_pos.ne']
      rcases lt_or_ge (2 * s₀) (‖y‖ + ‖z‖) with hgt | hle
      · rw [hZ_supp y z hgt, map_zero, norm_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg ha hc0) (Real.rpow_nonneg (by positivity) _))
          (Real.rpow_nonneg (by positivity) _)
      · set u := ‖y‖ + ‖z‖
        have hu0 : 0 ≤ u := by positivity
        rcases eq_or_lt_of_le hu0 with hu_zero | hu_pos
        · have hZ0 : Z (y, z) = 0 := norm_le_zero_iff.mp
            ((hZ y z).trans_eq (by change a * u = 0; rw [← hu_zero, mul_zero]))
          rw [hZ0, map_zero, norm_zero]
          exact mul_nonneg (mul_nonneg (mul_nonneg ha hc0) (Real.rpow_nonneg (by positivity) _))
            (Real.rpow_nonneg hu0 _)
        · have hu_split : u = u ^ (1 - δ) * u ^ δ := by
            rw [← Real.rpow_add hu_pos, sub_add_cancel, Real.rpow_one]
          have hnormZ : ‖C.symm (Z (y, z))‖ ≤ a * c * u ^ (1 - δ) * u ^ δ :=
            (((C.symm : Eu →L[ℝ] Eu).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left (hZ y z) hc0)).trans_eq
              (by
                change c * (a * u) = a * c * u ^ (1 - δ) * u ^ δ
                rw [mul_assoc (a * c), ← hu_split]
                ring)
          exact hnormZ.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu0 hle (sub_nonneg.mpr hδ1.le))
              (mul_nonneg ha hc0)) (Real.rpow_nonneg hu0 δ))
    | succ k ih =>
      set y' := B y + Y (y, z)
      set z' := C z + Z (y, z)
      have ha1 : perkoPsiIter B C Y Z (k + 1 + 1) (y, z) =
          C.symm (perkoPsiIter B C Y Z (k + 1) (y', z')) := rfl
      have ha2 : perkoPsiIter B C Y Z (k + 1) (y, z) =
          C.symm (perkoPsiIter B C Y Z k (y', z')) := rfl
      have hstep1 : ‖perkoPsiIter B C Y Z (k + 1 + 1) (y, z) -
            perkoPsiIter B C Y Z (k + 1) (y, z)‖ ≤ c * (M * r ^ (k + 1) * (‖y'‖ + ‖z'‖) ^ δ) := by
        rw [ha1, ha2, ← map_sub]
        exact ((C.symm : Eu →L[ℝ] Eu).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (ih y' z' (Nat.le_add_left 1 k)) hc0)
      have hsum_le : ‖y'‖ + ‖z'‖ ≤ S * (‖y‖ + ‖z‖) := by
        have hy' := (norm_add_le (B y) (Y (y, z))).trans
          (add_le_add ((B : Es →L[ℝ] Es).le_opNorm y) (hY y z))
        have hz' := (norm_add_le (C z) (Z (y, z))).trans
          (add_le_add ((C : Eu →L[ℝ] Eu).le_opNorm z) (hZ y z))
        have := (le_max_left b Cnorm).trans (le_max_right (2 * a) _)
        have := (le_max_right b Cnorm).trans (le_max_right (2 * a) _)
        have := le_max_left (2 * a) (max b Cnorm)
        nlinarith [norm_nonneg y, norm_nonneg z]
      have hrpow_le : (‖y'‖ + ‖z'‖) ^ δ ≤ S ^ δ * (‖y‖ + ‖z‖) ^ δ :=
        (Real.rpow_le_rpow (by positivity) hsum_le hδ0.le).trans_eq
          (Real.mul_rpow hS0 (by positivity))
      exact hstep1.trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hrpow_le (mul_nonneg hM0 (pow_nonneg hr0 _))) hc0).trans_eq
        (by
          simp only [pow_succ]
          change _ = M * (r ^ k * r * (c * S ^ δ)) * _
          ring))

/-- Exact block-swap duality between `perkoPhiIter` along `nonlinearSplitMap B.symm C.symm Y₁ Z₁`
and `perkoPsiIter C.symm B.symm`. -/
theorem perkoPhiIter_nonlinearSplitMap_eq_perkoPsiIter_swap
    (Y₁ : Es × Eu → Es) (Z₁ : Es × Eu → Eu) (k : ℕ) (y : Es) (z : Eu) :
    perkoPhiIter B (nonlinearSplitMap B.symm C.symm Y₁ Z₁) k (y, z) =
      perkoPsiIter C.symm B.symm (fun q ↦ Z₁ q.swap) (fun q ↦ Y₁ q.swap) k (z, y) := by
  induction k generalizing y z with
  | zero => rfl
  | succ _ ih =>
    rw [perkoPhiIter_succ, perkoPsiIter_succ, nonlinearSplitMap_apply, nonlinearSplitMap_apply, ih]
    rfl

/-- Symmetric inductive `δ`-Hölder difference bound for `perkoPhiIter` along any backward split map
`nonlinearSplitMap B.symm C.symm Y₁ Z₁` satisfying linear-growth and cutoff-support bounds. -/
theorem norm_perkoPhiIter_nonlinearSplitMap_sub_le {Y₁ : Es × Eu → Es} {Z₁ : Es × Eu → Eu}
    {a₁ s₁ δ : ℝ} (hs₁ : 0 < s₁) (ha₁ : 0 ≤ a₁) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hY₁ : ∀ y z, ‖Y₁ (y, z)‖ ≤ a₁ * (‖y‖ + ‖z‖)) (hZ₁ : ∀ y z, ‖Z₁ (y, z)‖ ≤ a₁ * (‖y‖ + ‖z‖))
    (hY₁_supp : ∀ y z, 2 * s₁ < ‖y‖ + ‖z‖ → Y₁ (y, z) = 0)
    {j : ℕ} (hj : 1 ≤ j) (y : Es) (z : Eu) :
    ‖perkoPhiIter B (nonlinearSplitMap B.symm C.symm Y₁ Z₁) j (y, z) -
        perkoPhiIter B (nonlinearSplitMap B.symm C.symm Y₁ Z₁) (j - 1) (y, z)‖ ≤
      perkoHolderConst a₁ s₁ ‖(B : Es →L[ℝ] Es)‖
        (perkoSteepness a₁ ‖(C.symm : Eu →L[ℝ] Eu)‖ ‖(B : Es →L[ℝ] Es)‖ ‖(B.symm : Es →L[ℝ] Es)‖ δ)
        δ * (perkoSteepness a₁ ‖(C.symm : Eu →L[ℝ] Eu)‖ ‖(B : Es →L[ℝ] Es)‖
          ‖(B.symm : Es →L[ℝ] Es)‖ δ) ^ j * (‖y‖ + ‖z‖) ^ δ := by
  rw [perkoPhiIter_nonlinearSplitMap_eq_perkoPsiIter_swap,
    perkoPhiIter_nonlinearSplitMap_eq_perkoPsiIter_swap, add_comm ‖y‖ ‖z‖]
  exact norm_perkoPsiIter_sub_le C.symm B.symm hs₁ ha₁ hδ0 hδ1
    (fun z' y' ↦ by simpa only [Prod.swap_prod_mk, add_comm ‖z'‖ ‖y'‖] using hZ₁ y' z')
    (fun z' y' ↦ by simpa only [Prod.swap_prod_mk, add_comm ‖z'‖ ‖y'‖] using hY₁ y' z')
    (fun z' y' hgt ↦ hY₁_supp y' z' (by linarith)) hj z y

/-- Linear-growth constant for `backwardStableErr` and `backwardUnstableErr` along `T⁻¹`. -/
noncomputable def backwardErrConst (L_YZ : ℝ≥0) (a : ℝ) : ℝ :=
  2 * a * max ‖(B.symm : Es →L[ℝ] Es)‖ ‖(C.symm : Eu →L[ℝ] Eu)‖ *
    (‖((linearSplitCLE B C).symm : (Es × Eu) →L[ℝ] (Es × Eu))‖ /
      (1 - (L_YZ : ℝ) * ‖((linearSplitCLE B C).symm : (Es × Eu) →L[ℝ] (Es × Eu))‖))

/-- Definitional unfolding of `backwardErrConst`. -/
lemma backwardErrConst_def (L_YZ : ℝ≥0) (a : ℝ) :
    backwardErrConst B C L_YZ a = 2 * a * max ‖(B.symm : Es →L[ℝ] Es)‖ ‖(C.symm : Eu →L[ℝ] Eu)‖ *
      (‖((linearSplitCLE B C).symm : (Es × Eu) →L[ℝ] (Es × Eu))‖ /
        (1 - (L_YZ : ℝ) * ‖((linearSplitCLE B C).symm : (Es × Eu) →L[ℝ] (Es × Eu))‖)) := rfl

/-- Support radius `max 1 (max ‖B‖ ‖C‖ + 2 * a) * s₀` for `backwardStableErr`. -/
noncomputable def backwardSuppRadius (a s₀ : ℝ) : ℝ :=
  max 1 (max ‖(B : Es →L[ℝ] Es)‖ ‖(C : Eu →L[ℝ] Eu)‖ + 2 * a) * s₀

/-- Definitional unfolding of `backwardSuppRadius`. -/
lemma backwardSuppRadius_def (a s₀ : ℝ) : backwardSuppRadius B C a s₀ =
    max 1 (max ‖(B : Es →L[ℝ] Es)‖ ‖(C : Eu →L[ℝ] Eu)‖ + 2 * a) * s₀ := rfl

end PerkoPsiAndHolderBounds

section BackwardPerkoHolderBounds

variable {Es Eu : Type*} [NormedAddCommGroup Es] [NormedSpace ℝ Es] [CompleteSpace Es]
  [NormedAddCommGroup Eu] [NormedSpace ℝ Eu] [CompleteSpace Eu]
  (B : Es ≃L[ℝ] Es) (C : Eu ≃L[ℝ] Eu) {Y : Es × Eu → Es} {Z : Es × Eu → Eu} {L_YZ : ℝ≥0}
  (hYZ : LipschitzWith L_YZ (fun p ↦ (Y p, Z p)))
  (hLT : (L_YZ : ℝ) * ‖((linearSplitCLE B C).symm : (Es × Eu) →L[ℝ] (Es × Eu))‖ < 1)

private lemma norm_symm_add_le_two_mul_lip {a : ℝ}
    (hY : ∀ y z, ‖Y (y, z)‖ ≤ a * (‖y‖ + ‖z‖)) (hZ : ∀ y z, ‖Z (y, z)‖ ≤ a * (‖y‖ + ‖z‖))
    (y : Es) (z : Eu) :
    ‖((nonlinearSplitHomeomorph B C hYZ hLT).symm (y, z)).1‖ +
        ‖((nonlinearSplitHomeomorph B C hYZ hLT).symm (y, z)).2‖ ≤
      2 * (‖((linearSplitCLE B C).symm : (Es × Eu) →L[ℝ] (Es × Eu))‖ /
        (1 - (L_YZ : ℝ) * ‖((linearSplitCLE B C).symm : (Es × Eu) →L[ℝ] (Es × Eu))‖)) *
        (‖y‖ + ‖z‖) := by
  set T := nonlinearSplitHomeomorph B C hYZ hLT
  set M := ‖((linearSplitCLE B C).symm : (Es × Eu) →L[ℝ] (Es × Eu))‖
  have hden : 0 < 1 - (L_YZ : ℝ) * M := sub_pos.mpr hLT
  have hY0 : Y 0 = 0 := norm_le_zero_iff.mp ((hY 0 0).trans_eq (by simp))
  have hZ0 : Z 0 = 0 := norm_le_zero_iff.mp ((hZ 0 0).trans_eq (by simp))
  have hT0 : T 0 = 0 := by
    rw [nonlinearSplitHomeomorph_apply, nonlinearSplitMap_apply, hY0, hZ0]
    exact Prod.ext (by simp) (by simp)
  have hsymm0 : T.symm 0 = 0 := T.injective (by rw [T.apply_symm_apply, hT0])
  have hlip := (lipschitzWith_perturbedHyperbolicHomeomorph_symm (linearSplitCLE B C) hYZ
    hLT).dist_le_mul (y, z) 0
  rw [Real.coe_toNNReal _ (div_nonneg (norm_nonneg _) hden.le), ← nonlinearSplitHomeomorph_def,
    hsymm0, dist_zero_right, dist_zero_right] at hlip
  set q := T.symm (y, z)
  have hq : ‖q.1‖ + ‖q.2‖ ≤ 2 * ‖q‖ := by
    have h1 : ‖q.1‖ ≤ ‖q‖ := le_max_left ‖q.1‖ ‖q.2‖
    have h2 : ‖q.2‖ ≤ ‖q‖ := le_max_right ‖q.1‖ ‖q.2‖
    linarith
  have hp : ‖(y, z)‖ ≤ ‖y‖ + ‖z‖ :=
    max_le (by linarith [norm_nonneg z]) (by linarith [norm_nonneg y])
  exact (by linarith : ‖q.1‖ + ‖q.2‖ ≤ 2 * (M / (1 - (L_YZ : ℝ) * M) * ‖(y, z)‖)).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp
      (div_nonneg (norm_nonneg _) hden.le)) zero_le_two).trans_eq (by ring))

private lemma norm_neg_clm_symm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : F →L[ℝ] F) {W : Es × Eu → F} {a : ℝ} (ha : 0 ≤ a)
    (hA : ‖A‖ ≤ max ‖(B.symm : Es →L[ℝ] Es)‖ ‖(C.symm : Eu →L[ℝ] Eu)‖)
    (hW : ∀ y z, ‖W (y, z)‖ ≤ a * (‖y‖ + ‖z‖))
    (hY : ∀ y z, ‖Y (y, z)‖ ≤ a * (‖y‖ + ‖z‖)) (hZ : ∀ y z, ‖Z (y, z)‖ ≤ a * (‖y‖ + ‖z‖))
    (y : Es) (z : Eu) : ‖-A (W ((nonlinearSplitHomeomorph B C hYZ hLT).symm (y, z)))‖ ≤
      backwardErrConst B C L_YZ a * (‖y‖ + ‖z‖) := by
  set q := (nonlinearSplitHomeomorph B C hYZ hLT).symm (y, z)
  rw [norm_neg]
  exact (((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hW q.1 q.2) (norm_nonneg _))).trans
    (mul_le_mul_of_nonneg_right hA (mul_nonneg ha (by positivity)))).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (norm_symm_add_le_two_mul_lip B C hYZ hLT hY hZ y z) ha)
      (le_trans (norm_nonneg _) hA)).trans_eq (by rw [backwardErrConst_def]; ring))

private lemma backwardStableErr_eq_zero_of_two_mul_lt {a s₀ : ℝ}
    (hY : ∀ y z, ‖Y (y, z)‖ ≤ a * (‖y‖ + ‖z‖)) (hZ : ∀ y z, ‖Z (y, z)‖ ≤ a * (‖y‖ + ‖z‖))
    (hY_supp : ∀ y z, 2 * s₀ < ‖y‖ + ‖z‖ → Y (y, z) = 0)
    {y : Es} {z : Eu} (hgt : 2 * backwardSuppRadius B C a s₀ < ‖y‖ + ‖z‖) :
    backwardStableErr B C hYZ hLT (y, z) = 0 := by
  set q := (nonlinearSplitHomeomorph B C hYZ hLT).symm (y, z)
  have hTq : nonlinearSplitMap B C Y Z q = (y, z) := by
    rw [← nonlinearSplitHomeomorph_apply B C hYZ hLT q]
    exact (nonlinearSplitHomeomorph B C hYZ hLT).apply_symm_apply (y, z)
  have hq_gt : 2 * s₀ < ‖q.1‖ + ‖q.2‖ := by
    by_contra hle
    push Not at hle
    have hy_le : ‖y‖ ≤ ‖(B : Es →L[ℝ] Es)‖ * ‖q.1‖ + a * (‖q.1‖ + ‖q.2‖) :=
      (Prod.mk.inj hTq).1 ▸ (norm_add_le _ _).trans
        (add_le_add ((B : Es →L[ℝ] Es).le_opNorm q.1) (hY q.1 q.2))
    have hz_le : ‖z‖ ≤ ‖(C : Eu →L[ℝ] Eu)‖ * ‖q.2‖ + a * (‖q.1‖ + ‖q.2‖) :=
      (Prod.mk.inj hTq).2 ▸ (norm_add_le _ _).trans
        (add_le_add ((C : Eu →L[ℝ] Eu).le_opNorm q.2) (hZ q.1 q.2))
    have := le_max_left ‖(B : Es →L[ℝ] Es)‖ ‖(C : Eu →L[ℝ] Eu)‖
    have := le_max_right ‖(B : Es →L[ℝ] Es)‖ ‖(C : Eu →L[ℝ] Eu)‖
    have := le_max_right 1 (max ‖(B : Es →L[ℝ] Es)‖ ‖(C : Eu →L[ℝ] Eu)‖ + 2 * a)
    have := zero_le_one.trans (le_max_left 1 (max ‖(B : Es →L[ℝ] Es)‖ ‖(C : Eu →L[ℝ] Eu)‖ + 2 * a))
    rw [backwardSuppRadius_def] at hgt
    nlinarith [norm_nonneg q.1, norm_nonneg q.2]
  have hYq : Y q = 0 := hY_supp q.1 q.2 hq_gt
  rw [backwardStableErr_apply]
  change -B.symm (Y q) = 0
  rw [hYq, map_zero, neg_zero]

/-- Inductive `δ`-Hölder difference bound for Perko's backward-stable iterates `Φ_j` along `T⁻¹`. -/
theorem norm_perkoPhiIter_sub_le {a s₀ δ : ℝ} (hs₀ : 0 < s₀) (ha : 0 ≤ a) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hY : ∀ y z, ‖Y (y, z)‖ ≤ a * (‖y‖ + ‖z‖))
    (hZ : ∀ y z, ‖Z (y, z)‖ ≤ a * (‖y‖ + ‖z‖)) (hY_supp : ∀ y z, 2 * s₀ < ‖y‖ + ‖z‖ → Y (y, z) = 0)
    {j : ℕ} (hj : 1 ≤ j) (y : Es) (z : Eu) :
    ‖perkoPhiIter B ⇑(nonlinearSplitHomeomorph B C hYZ hLT).symm j (y, z) -
        perkoPhiIter B ⇑(nonlinearSplitHomeomorph B C hYZ hLT).symm (j - 1) (y, z)‖ ≤
      perkoHolderConst (backwardErrConst B C L_YZ a) (backwardSuppRadius B C a s₀)
        ‖(B : Es →L[ℝ] Es)‖
        (perkoSteepness (backwardErrConst B C L_YZ a) ‖(C.symm : Eu →L[ℝ] Eu)‖
          ‖(B : Es →L[ℝ] Es)‖ ‖(B.symm : Es →L[ℝ] Es)‖ δ) δ *
        (perkoSteepness (backwardErrConst B C L_YZ a) ‖(C.symm : Eu →L[ℝ] Eu)‖
          ‖(B : Es →L[ℝ] Es)‖ ‖(B.symm : Es →L[ℝ] Es)‖ δ) ^ j * (‖y‖ + ‖z‖) ^ δ := by
  have hs₁ : 0 < backwardSuppRadius B C a s₀ :=
    mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hs₀
  have ha₁ : 0 ≤ backwardErrConst B C L_YZ a := backwardErrConst_def B C L_YZ a ▸
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two ha) (le_trans (norm_nonneg _) (le_max_left _ _)))
      (div_nonneg (norm_nonneg _) (sub_pos.mpr hLT).le)
  rw [nonlinearSplitHomeomorph_symm_eq_nonlinearSplitMap]
  exact norm_perkoPhiIter_nonlinearSplitMap_sub_le B C hs₁ ha₁ hδ0 hδ1
    (norm_neg_clm_symm_le B C hYZ hLT (B.symm : Es →L[ℝ] Es) ha (le_max_left _ _) hY hY hZ)
    (norm_neg_clm_symm_le B C hYZ hLT (C.symm : Eu →L[ℝ] Eu) ha (le_max_right _ _) hZ hY hZ)
    (fun _ _ hgt ↦ backwardStableErr_eq_zero_of_two_mul_lt B C hYZ hLT hY hZ hY_supp hgt) hj y z

end BackwardPerkoHolderBounds

/-! ### Section 4: Concrete cutoff witness for second-iterate support separation -/

section ConcreteWitnesses

private noncomputable def realScaleCLE (r : ℝ) (hr : r ≠ 0) : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.equivOfInverse (r • ContinuousLinearMap.id ℝ ℝ)
    (r⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    (fun x ↦ by simp [inv_mul_cancel_left₀ hr]) (fun x ↦ by simp [mul_inv_cancel_left₀ hr])

private lemma realScaleCLE_apply (r : ℝ) (hr : r ≠ 0) (x : ℝ) : realScaleCLE r hr x = r * x := rfl

private lemma realScaleCLE_symm_apply (r : ℝ) (hr : r ≠ 0) (x : ℝ) :
    (realScaleCLE r hr).symm x = r⁻¹ * x := rfl

/-- Concrete witness on `ℝ × ℝ` showing that while `Y` and `Z` vanish for
`1 ^ 2 < ‖y‖ ^ 2 + ‖z‖ ^ 2` (hence for `2 < ‖y‖ + ‖z‖`), `perkoPsiIter B C Y Z 2 (3, 0) ≠ 0`
because the stable contraction `B` maps `(3, 0)` into the cutoff support. -/
theorem exists_perkoPsiIter_two_ne_snd_of_two_mul_lt :
    ∃ (B C : ℝ ≃L[ℝ] ℝ) (Y Z : ℝ × ℝ → ℝ),
      ‖(B : ℝ →L[ℝ] ℝ)‖ < 1 ∧ ‖(C.symm : ℝ →L[ℝ] ℝ)‖ < 1 ∧
      (∀ y z : ℝ, (1 : ℝ) ^ 2 < ‖y‖ ^ 2 + ‖z‖ ^ 2 → Y (y, z) = 0 ∧ Z (y, z) = 0) ∧
      2 * (1 : ℝ) < ‖(3 : ℝ)‖ + ‖(0 : ℝ)‖ ∧ perkoPsiIter B C Y Z 2 (3, 0) ≠ (0 : ℝ) := by
  let B : ℝ ≃L[ℝ] ℝ := realScaleCLE (1 / 4) (by norm_num)
  let C : ℝ ≃L[ℝ] ℝ := realScaleCLE 2 (by norm_num)
  let Z : ℝ × ℝ → ℝ := fun p ↦ max 0 (1 - (p.1 ^ 2 + p.2 ^ 2)) * p.1
  have hB : ‖(B : ℝ →L[ℝ] ℝ)‖ < 1 := by
    refine (ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0 : ℝ) ≤ 1 / 4)
      fun x ↦ ?_).trans_lt (by norm_num)
    change ‖(1 / 4 : ℝ) * x‖ ≤ (1 / 4 : ℝ) * ‖x‖
    rw [norm_mul, Real.norm_of_nonneg (by norm_num)]
  have hC : ‖(C.symm : ℝ →L[ℝ] ℝ)‖ < 1 := by
    refine (ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      fun x ↦ ?_).trans_lt (by norm_num)
    change ‖(2 : ℝ)⁻¹ * x‖ ≤ (1 / 2 : ℝ) * ‖x‖
    rw [norm_mul, Real.norm_of_nonneg (by norm_num)]
    norm_num
  refine ⟨B, C, 0, Z, hB, hC, fun y z hgt ↦ ⟨rfl, ?_⟩, by norm_num, ?_⟩
  · simp only [Real.norm_eq_abs, sq_abs] at hgt
    simp only [Z, max_eq_left (by linarith : 1 - (y ^ 2 + z ^ 2) ≤ 0), zero_mul]
  · simp only [perkoPsiIter_succ, perkoPsiIter_zero, nonlinearSplitMap_apply, Pi.zero_apply,
      add_zero, B, C, Z, realScaleCLE_apply, realScaleCLE_symm_apply]
    norm_num

end ConcreteWitnesses

end Papers.arxiv_2512_01050
