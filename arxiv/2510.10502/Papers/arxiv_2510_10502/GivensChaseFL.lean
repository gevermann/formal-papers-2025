module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Huang, Jungong Xue, "Exact deflation
   for accurate SVD computation of nonnegative bidiagonal products of arbitrary rank",
   arXiv:2510.10502, https://arxiv.org/abs/2510.10502v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10502.RoundingModel
public import Papers.arxiv_2510_10502.DeflationCore

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Floating-Point Backward Givens QR, Stage Factorization, and Zero-Column Chasing

This module formalizes additive singular-value relative accuracy budgets (`SVRelApprox`),
`RelApprox` hypot helpers, the algebraic factorization and minor-perturbation lifting of
`deflateStageMatrix` via `stageTrailFactor`, backward-stable floating-point Givens QR
(`givensQRDataFL`), and floating-point zero-column bulge chasing (`chaseZeroColFL`) for Rong
Huang and Jungong Xue (`arXiv:2510.10502v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_10502.SVRelApprox`, `Papers.arxiv_2510_10502.SVRelApprox.of_minorPerturb`,
  `Papers.arxiv_2510_10502.SVRelApprox.of_bidiagSingularValuesFL`: additive singular-value
  relative error budget and bridges from Koev minor perturbations and `bidiagSingularValuesFL`.
* `Papers.arxiv_2510_10502.stageTrailFactor`,
  `Papers.arxiv_2510_10502.deflateStageMatrix_eq_stageTrailFactor_mul_biupp`,
  `Papers.arxiv_2510_10502.deflateStageMatrix_isTotallyNonnegRect`,
  `Papers.arxiv_2510_10502.hasRelMinorPerturb_deflateStageMatrix`: exact factorization,
  compound nonnegativity, minor perturbation lifting, and orthogonal invariance of
  `deflateStageMatrix`.
* `Papers.arxiv_2510_10502.givensQRDataFL`,
  `Papers.arxiv_2510_10502.givensQRDataFL_backward_spec`: floating-point backward Givens QR
  recurrence with constant-step backward error and minor-perturbation bridges.
* `Papers.arxiv_2510_10502.chaseZeroColStepFL`, `Papers.arxiv_2510_10502.chaseZeroColLoopFL`,
  `Papers.arxiv_2510_10502.chaseZeroColFL`, `Papers.arxiv_2510_10502.chaseZeroColFL_spec`:
  floating-point zero-column bulge chasing preserving positivity and quadratic minor bounds.

## Source correspondence

* `JOMP-FinalVersion.tex` (`arXiv:2510.10502v1`), Section 4.3
  (lines 853–908).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_10502

open Matrix Finset
open FloatingPoint (flAdd flMul flAdd_def flMul_def)

noncomputable section

/-! ### 1. Additive Singular-Value Relative Budget (`SVRelApprox`) and Hypot Helpers -/

section SVRelApproxAndHypot

/-- Additive singular-value relative error budget: `σHat = α * σ` with
`1 - 2 * N * μ ≤ α ≤ (1 - 2 * N * μ)⁻¹`. -/
def SVRelApprox (N : ℕ) (μ σ σHat : ℝ) : Prop :=
  ∃ α : ℝ, 1 - 2 * (N : ℝ) * μ ≤ α ∧ α ≤ (1 - 2 * (N : ℝ) * μ)⁻¹ ∧ σHat = α * σ

/-- Definitional expansion of `SVRelApprox`. -/
theorem svRelApprox_def (N : ℕ) (μ σ σHat : ℝ) :
    SVRelApprox N μ σ σHat =
      (∃ α : ℝ, 1 - 2 * (N : ℝ) * μ ≤ α ∧ α ≤ (1 - 2 * (N : ℝ) * μ)⁻¹ ∧ σHat = α * σ) := by rfl

/-- Logical equivalence expanding `SVRelApprox`. -/
@[simp] theorem svRelApprox_iff (N : ℕ) (μ σ σHat : ℝ) :
    SVRelApprox N μ σ σHat ↔
      ∃ α : ℝ, 1 - 2 * (N : ℝ) * μ ≤ α ∧ α ≤ (1 - 2 * (N : ℝ) * μ)⁻¹ ∧ σHat = α * σ := Iff.rfl

/-- Reflexivity of `SVRelApprox` at budget `0`. -/
theorem SVRelApprox.refl (μ σ : ℝ) : SVRelApprox 0 μ σ σ := ⟨1, by simp, by simp, by ring⟩

/-- Monotonicity of `SVRelApprox` in the step count `N` when `0 ≤ μ` and `2 * N₂ * μ < 1`. -/
theorem SVRelApprox.mono {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) {μ σ σHat : ℝ} (hμ0 : 0 ≤ μ)
    (h2Nμ : 2 * (N₂ : ℝ) * μ < 1) : SVRelApprox N₁ μ σ σHat → SVRelApprox N₂ μ σ σHat := by
  rintro ⟨α, hlo, hhi, rfl⟩
  have hN_le : (N₁ : ℝ) ≤ (N₂ : ℝ) := Nat.cast_le.mpr hN
  have h12 : 1 - 2 * (N₂ : ℝ) * μ ≤ 1 - 2 * (N₁ : ℝ) * μ := by nlinarith
  exact ⟨α, h12.trans hlo, hhi.trans (inv_anti₀ (by linarith) h12), rfl⟩

/-- Multiplicative composition of `SVRelApprox` adding step counts when
`2 * (N₁ + N₂) * μ < 1`. -/
theorem SVRelApprox.trans {N₁ N₂ : ℕ} {μ x y z : ℝ} (hμ0 : 0 ≤ μ)
    (h2Nμ : 2 * ((N₁ + N₂ : ℕ) : ℝ) * μ < 1) :
    SVRelApprox N₁ μ x y → SVRelApprox N₂ μ y z → SVRelApprox (N₁ + N₂) μ x z := by
  rintro ⟨α₁, hlo₁, hhi₁, rfl⟩ ⟨α₂, hlo₂, hhi₂, rfl⟩
  set a₁ : ℝ := 2 * (N₁ : ℝ) * μ; set a₂ : ℝ := 2 * (N₂ : ℝ) * μ
  have ha₁ : 0 ≤ a₁ := by positivity
  have ha₂ : 0 ≤ a₂ := by positivity
  have hsum : a₁ + a₂ = 2 * ((N₁ + N₂ : ℕ) : ℝ) * μ := by push_cast; ring
  have h12 : 0 < 1 - (a₁ + a₂) := by linarith
  have h1 : 0 < 1 - a₁ := by linarith
  have h2 : 0 < 1 - a₂ := by linarith
  have hprod : 1 - (a₁ + a₂) ≤ (1 - a₁) * (1 - a₂) := by nlinarith
  refine ⟨α₂ * α₁, ?_, ?_, by ring⟩
  · have hmul : (1 - a₂) * (1 - a₁) ≤ α₂ * α₁ := mul_le_mul hlo₂ hlo₁ h1.le (h2.le.trans hlo₂)
    rw [← hsum]; exact hprod.trans (by rw [mul_comm (1 - a₁)]; exact hmul)
  · rw [← hsum]; have hinv : (1 - a₂)⁻¹ * (1 - a₁)⁻¹ ≤ (1 - (a₁ + a₂))⁻¹ := by
      rw [mul_comm, ← mul_inv]; exact inv_anti₀ h12 hprod
    exact (mul_le_mul hhi₂ hhi₁ (h1.le.trans hlo₁) (inv_nonneg.mpr h2.le)).trans hinv

/-- Convert `SVRelApprox N μ σ σHat` into a bounded relative error
`|η| ≤ 2 * N * μ / (1 - 2 * N * μ)`. -/
theorem SVRelApprox.to_rel_error {N : ℕ} {μ σ σHat : ℝ} (hμ0 : 0 ≤ μ)
    (h2Nμ : 2 * (N : ℝ) * μ < 1) (h : SVRelApprox N μ σ σHat) :
    ∃ η : ℝ, |η| ≤ 2 * (N : ℝ) * μ / (1 - 2 * (N : ℝ) * μ) ∧ σHat = (1 + η) * σ := by
  obtain ⟨α, hlo, hhi, rfl⟩ := h; set E : ℝ := 2 * (N : ℝ) * μ
  have hE0 : 0 ≤ E := by positivity
  have h1E : 0 < 1 - E := by linarith
  have hE_le : E ≤ E / (1 - E) := (le_div_iff₀ h1E).mpr (by nlinarith)
  have hinv_eq : (1 - E)⁻¹ - 1 = E / (1 - E) := by field_simp [h1E.ne']; ring
  exact ⟨α - 1, abs_le.mpr ⟨by linarith, by linarith⟩, by ring⟩

private lemma svRelApprox_of_rel_error_half {N : ℕ} {μ σ σHat : ℝ} (hμ0 : 0 ≤ μ)
    (h2Nμ : 2 * (N : ℝ) * μ < 1)
    (h : ∃ ζ : ℝ, |ζ| ≤ (N : ℝ) * μ / (1 - (N : ℝ) * μ) ∧ σHat = (1 + ζ) * σ) :
    SVRelApprox N μ σ σHat := by
  obtain ⟨ζ, hζ, rfl⟩ := h; set E : ℝ := (N : ℝ) * μ
  have hE0 : 0 ≤ E := by positivity
  have h1E : 0 < 1 - E := by linarith
  have h12E : 0 < 1 - 2 * E := by linarith
  obtain ⟨hlo, hhi⟩ := abs_le.mp hζ
  have h1 : 1 - E / (1 - E) = (1 - 2 * E) / (1 - E) := by field_simp [h1E.ne']; ring
  have h2 : 1 - 2 * E ≤ (1 - 2 * E) / (1 - E) := (le_div_iff₀ h1E).mpr (by nlinarith)
  have h3 : 1 + E / (1 - E) = (1 - E)⁻¹ := by field_simp [h1E.ne']; ring
  have h4 : (1 - E)⁻¹ ≤ (1 - 2 * E)⁻¹ := inv_anti₀ h12E (by linarith)
  exact ⟨1 + ζ, by linarith, by rw [show 2 * (N : ℝ) * μ = 2 * E by dsimp [E]; ring]; linarith, rfl⟩

/-- Bridge from compound-nonnegative minor perturbation
`HasRelMinorPerturb (stepRelBound N μ) A AHat` to exact rank equality and `SVRelApprox N μ` on
every singular value. -/
theorem SVRelApprox.of_minorPerturb {m n N : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ)
    (h2Nμ : 2 * (N : ℝ) * μ < 1) {A AHat : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsTotallyNonnegRect) (hp : HasRelMinorPerturb (stepRelBound N μ) A AHat) :
    AHat.rank = A.rank ∧
      ∀ i : Fin (min m n), SVRelApprox N μ ((A.toEuclideanLin).singularValues i)
        ((AHat.toEuclideanLin).singularValues i) := by
  set η : ℝ := stepRelBound N μ
  have hη0 : 0 ≤ η := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [η]
    · have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      exact stepRelBound_nonneg N hμ0 (by nlinarith)
  have hη1 : η < 1 := (two_mul_stepRelBound_div_le hμ0 h2Nμ).1
  have hrank : AHat.rank = A.rank := hp.rank_eq hη1
  refine ⟨hrank, fun i ↦ ?_⟩
  have h1sub : 0 < 1 - η := by linarith
  have h1add : 0 < 1 + η := by linarith
  have hpos_sv : ∀ (M : Matrix (Fin m) (Fin n) ℝ) (j : Fin (min m n)),
      0 < (M.toEuclideanLin).singularValues j ↔ (j : ℕ) < M.rank := fun M j ↦ by
    have hthin := isOrderedThinSVD_canonicalThinSVD M
    rw [← hthin.singularValues_eq j]; exact hthin.singularValues_pos_iff_lt_rank j
  by_cases hi : (i : ℕ) < A.rank
  · have hprod_bounds : ∀ d : ℕ, d ≤ min m n →
        (1 - η) * (∏ j : Fin d, (A.toEuclideanLin).singularValues j) ≤
          (∏ j : Fin d, (AHat.toEuclideanLin).singularValues j) ∧
        (∏ j : Fin d, (AHat.toEuclideanLin).singularValues j) ≤
          (1 + η) * (∏ j : Fin d, (A.toEuclideanLin).singularValues j) := fun d hd ↦ by
      let M := Matrix.compound d A; let M' := Matrix.compound d AHat
      have hAnn := isTotallyNonnegRect_iff_compound_nonneg.mp hA d
      have hrel : ∀ r c, |M' r c - M r c| ≤ η * M r c := fun r c ↦ by
        obtain ⟨θ, hθ, heq⟩ := hp d r c
        rw [show M' r c - M r c = θ * M r c by dsimp [M', M]; rw [heq]; ring,
          abs_mul, abs_of_nonneg (hAnn r c)]
        exact mul_le_mul_of_nonneg_right hθ (hAnn r c)
      have hmap : (M' - M).toEuclideanLin.toContinuousLinearMap =
          M'.toEuclideanLin.toContinuousLinearMap - M.toEuclideanLin.toContinuousLinearMap := by
        ext x r; simp [Matrix.toEuclideanLin]
      have habs := (abs_norm_sub_norm_le _ _).trans
        (hmap ▸ l2_opNorm_sub_le_of_entrywise_rel hη0 hrel)
      rw [l2_opNorm_compound_eq_prod_singularValues AHat hd,
        l2_opNorm_compound_eq_prod_singularValues A hd] at habs
      obtain ⟨h1, h2⟩ := abs_le.mp habs; exact ⟨by linarith, by linarith⟩
    let k : ℕ := i; let Pk : ℝ := ∏ j : Fin k, (A.toEuclideanLin).singularValues j
    let Pk' : ℝ := ∏ j : Fin k, (AHat.toEuclideanLin).singularValues j
    let si : ℝ := (A.toEuclideanLin).singularValues i
    let si' : ℝ := (AHat.toEuclideanLin).singularValues i
    have hPk_pos : 0 < Pk := Finset.prod_pos fun j _ ↦
      (hpos_sv A ⟨j, lt_trans j.2 i.2⟩).mpr (lt_trans j.2 hi)
    have hsi_pos : 0 < si := (hpos_sv A i).mpr hi
    have hsi'_nn : 0 ≤ si' := (AHat.toEuclideanLin).singularValues_nonneg i
    obtain ⟨hk_lo, hk_hi⟩ := hprod_bounds k i.2.le
    obtain ⟨hk1_lo, hk1_hi⟩ := hprod_bounds (k + 1) i.2
    rw [show (∏ j : Fin (k + 1), (A.toEuclideanLin).singularValues j) = Pk * si from
          Fin.prod_univ_castSucc _,
        show (∏ j : Fin (k + 1), (AHat.toEuclideanLin).singularValues j) = Pk' * si' from
          Fin.prod_univ_castSucc _] at hk1_lo hk1_hi
    have hdiv_lo : (1 - η) / (1 + η) ≤ si' / si := by
      have h1 : Pk * ((1 - η) * si) ≤ Pk * ((1 + η) * si') := by
        nlinarith [mul_le_mul_of_nonneg_right hk_hi hsi'_nn]
      rw [div_le_div_iff₀ h1add hsi_pos]; exact le_of_mul_le_mul_left (by linarith) hPk_pos
    have hdiv_hi : si' / si ≤ (1 + η) / (1 - η) := by
      have h1 : Pk * ((1 - η) * si') ≤ Pk * ((1 + η) * si) := by
        nlinarith [mul_le_mul_of_nonneg_right hk_lo hsi'_nn]
      rw [div_le_div_iff₀ hsi_pos h1sub]; exact le_of_mul_le_mul_left (by linarith) hPk_pos
    set x : ℝ := (N : ℝ) * μ
    have hx0 : 0 ≤ x := by positivity
    have h1x : 0 < 1 - x := by linarith
    have h12x : 0 < 1 - 2 * x := by linarith
    have hη_mul : η * (1 - x) ≤ x := (le_div_iff₀ h1x).mp (stepRelBound_le_div hμ0 (by linarith))
    have h1add_le : 1 + η ≤ (1 - x)⁻¹ := by rw [inv_eq_one_div, le_div_iff₀ h1x]; nlinarith
    have h1sub_ge : (1 - 2 * x) / (1 - x) ≤ 1 - η := (div_le_iff₀ h1x).mpr (by linarith)
    have h2x_eq : 2 * (N : ℝ) * μ = 2 * x := by dsimp [x]; ring
    refine ⟨si' / si, ?_, ?_, (div_mul_cancel₀ _ hsi_pos.ne').symm⟩
    · rw [h2x_eq]; exact (le_trans (le_of_eq (by field_simp [h1x.ne']))
        (div_le_div₀ (by positivity) h1sub_ge (by positivity) h1add_le)).trans hdiv_lo
    · rw [h2x_eq]; exact hdiv_hi.trans ((div_le_div₀ (by positivity) h1add_le (by positivity)
        h1sub_ge).trans (le_of_eq (by field_simp [h1x.ne', h12x.ne'])))
  · have h0_A : (A.toEuclideanLin).singularValues i = 0 := le_antisymm
      (le_of_not_gt (mt (hpos_sv A i).mp hi)) ((A.toEuclideanLin).singularValues_nonneg i)
    have h0_A' : (AHat.toEuclideanLin).singularValues i = 0 := le_antisymm
      (le_of_not_gt (mt (hpos_sv AHat i).mp (hrank ▸ hi)))
      ((AHat.toEuclideanLin).singularValues_nonneg i)
    have hE0 : 0 ≤ 2 * (N : ℝ) * μ := by positivity
    have h1E : 0 < 1 - 2 * (N : ℝ) * μ := by linarith
    exact ⟨1, by linarith, (one_le_inv₀ h1E).mpr (by linarith), by rw [h0_A, h0_A', mul_zero]⟩

/-- Bridge from `bidiagSingularValuesFL` to `SVRelApprox (32 * rBar ^ 2) μ`. -/
theorem SVRelApprox.of_bidiagSingularValuesFL {rBar : ℕ}
    {d : Fin rBar → ℝ} (hd : ∀ p, 0 < d p) {e : Fin (rBar - 1) → ℝ} (he : ∀ p, 0 ≤ e p)
    {μ : ℝ} (hμ : 0 < μ) (hμ_small : 64 * (rBar ^ 2 : ℝ) * μ < 1)
    {δ : ℕ → ℝ} (hδ : ∀ k, |δ k| ≤ μ) (i : Fin rBar) :
    SVRelApprox (32 * rBar ^ 2) μ
      (((Matrix.upperBidiag d e).toEuclideanLin).singularValues i)
      (bidiagSingularValuesFL μ d e δ i) := by
  have h32 : 32 * (rBar ^ 2 : ℝ) * μ < 1 := by
    have : 0 ≤ (rBar ^ 2 : ℝ) * μ := by positivity
    linarith
  have h2N : 2 * ((32 * rBar ^ 2 : ℕ) : ℝ) * μ < 1 := by push_cast; linarith
  refine svRelApprox_of_rel_error_half hμ.le h2N ?_
  have hrel := bidiagSingularValuesFL_singularValues_rel hd he hμ h32 hδ i
  push_cast; simpa only [mul_assoc] using hrel

/-- Perturbing the left argument in `√(x² + a²)` preserves `RelApprox k μ`. -/
lemma relApprox_hypot_left {k : ℕ} {μ x xHat a : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (h : RelApprox k μ x xHat) :
    RelApprox k μ (Real.sqrt (x ^ 2 + a ^ 2)) (Real.sqrt (xHat ^ 2 + a ^ 2)) := by
  obtain ⟨α, hlo, hhi, rfl⟩ := (relApprox_def k μ x xHat).mp h
  have h1s : 0 < 1 - μ := by linarith
  set c : ℝ := (1 - μ) ^ k; set C : ℝ := (1 - μ)⁻¹ ^ k
  have hc_pos : 0 < c := pow_pos h1s k
  have hc1 : c ≤ 1 := pow_le_one₀ h1s.le (by linarith)
  have hC1 : 1 ≤ C := one_le_pow₀ ((one_le_inv₀ h1s).mpr (by linarith))
  have hα_nn : 0 ≤ α := hc_pos.le.trans hlo
  have hlo_r : c * Real.sqrt (x ^ 2 + a ^ 2) ≤ Real.sqrt ((α * x) ^ 2 + a ^ 2) := by
    rw [← Real.sqrt_sq hc_pos.le, ← Real.sqrt_mul (sq_nonneg c)]
    have h1 : c ^ 2 ≤ α ^ 2 := by nlinarith
    have h2 : c ^ 2 ≤ 1 := by nlinarith
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x, sq_nonneg a])
  have hhi_r : Real.sqrt ((α * x) ^ 2 + a ^ 2) ≤ C * Real.sqrt (x ^ 2 + a ^ 2) := by
    rw [← Real.sqrt_sq (zero_lt_one.trans_le hC1).le, ← Real.sqrt_mul (sq_nonneg C)]
    have h1 : α ^ 2 ≤ C ^ 2 := by nlinarith
    have h2 : 1 ≤ C ^ 2 := by nlinarith
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x, sq_nonneg a])
  rcases eq_or_lt_of_le (show 0 ≤ x ^ 2 + a ^ 2 by positivity) with hr0 | hr_pos
  · have hx0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg a]
    have ha0 : a = 0 := by nlinarith [sq_nonneg x, sq_nonneg a]
    rw [hx0, ha0]; simpa using relApprox_mono (Nat.zero_le k) hμ0 hμ1 (relApprox_refl μ 0)
  · have hs_pos : 0 < Real.sqrt (x ^ 2 + a ^ 2) := Real.sqrt_pos.mpr hr_pos
    exact (relApprox_def _ _ _ _).mpr
      ⟨Real.sqrt ((α * x) ^ 2 + a ^ 2) / Real.sqrt (x ^ 2 + a ^ 2),
        (le_div_iff₀ hs_pos).mpr hlo_r, (div_le_iff₀ hs_pos).mpr hhi_r,
        (div_mul_cancel₀ _ hs_pos.ne').symm⟩

/-- Perturbing the right argument in `√(x² + a²)` preserves `RelApprox k μ`. -/
lemma relApprox_hypot_right {k : ℕ} {μ x a aHat : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (h : RelApprox k μ a aHat) :
    RelApprox k μ (Real.sqrt (x ^ 2 + a ^ 2)) (Real.sqrt (x ^ 2 + aHat ^ 2)) := by
  rw [add_comm (x ^ 2) (a ^ 2), add_comm (x ^ 2) (aHat ^ 2)]
  exact relApprox_hypot_left hμ0 hμ1 ha hx h

/-- Perturbing the left argument in `x / √(x² + a²)` preserves `RelApprox k μ`. -/
lemma relApprox_hypot_div_left {k : ℕ} {μ x xHat a : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hx : 0 ≤ x) (_ha : 0 ≤ a) (h : RelApprox k μ x xHat) :
    RelApprox k μ (x / Real.sqrt (x ^ 2 + a ^ 2)) (xHat / Real.sqrt (xHat ^ 2 + a ^ 2)) := by
  obtain ⟨α, hlo, hhi, rfl⟩ := (relApprox_def k μ x xHat).mp h
  have h1s : 0 < 1 - μ := by linarith
  set c : ℝ := (1 - μ) ^ k; set C : ℝ := (1 - μ)⁻¹ ^ k
  have hc_pos : 0 < c := pow_pos h1s k
  have hc1 : c ≤ 1 := pow_le_one₀ h1s.le (by linarith)
  have hC1 : 1 ≤ C := one_le_pow₀ ((one_le_inv₀ h1s).mpr (by linarith))
  have hα_pos : 0 < α := hc_pos.trans_le hlo
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp only [mul_zero, zero_div]
    exact relApprox_mono (Nat.zero_le k) hμ0 hμ1 (relApprox_refl μ 0)
  · have hr : 0 < Real.sqrt (x ^ 2 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hr' : 0 < Real.sqrt ((α * x) ^ 2 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hms : ∀ β : ℝ, 0 ≤ β → ∀ y : ℝ, β * Real.sqrt y = Real.sqrt (β ^ 2 * y) :=
      fun β hβ y ↦ by rw [Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ]
    have hcr' : c * Real.sqrt ((α * x) ^ 2 + a ^ 2) ≤ α * Real.sqrt (x ^ 2 + a ^ 2) := by
      rw [hms c hc_pos.le, hms α hα_pos.le]
      have h1 : c ^ 2 ≤ α ^ 2 := by nlinarith
      have h2 : c ^ 2 ≤ 1 := by nlinarith
      exact Real.sqrt_le_sqrt (by rw [mul_pow]; nlinarith [sq_nonneg (α * x), sq_nonneg a])
    have hαr : α * Real.sqrt (x ^ 2 + a ^ 2) ≤ C * Real.sqrt ((α * x) ^ 2 + a ^ 2) := by
      rw [hms α hα_pos.le, hms C (zero_lt_one.trans_le hC1).le]
      have h1 : α ^ 2 ≤ C ^ 2 := by nlinarith
      have h2 : 1 ≤ C ^ 2 := by nlinarith
      exact Real.sqrt_le_sqrt (by rw [mul_pow]; nlinarith [sq_nonneg (α * x), sq_nonneg a])
    refine (relApprox_def _ _ _ _).mpr ⟨α * Real.sqrt (x ^ 2 + a ^ 2) /
      Real.sqrt ((α * x) ^ 2 + a ^ 2), (le_div_iff₀ hr').mpr hcr', (div_le_iff₀ hr').mpr hαr, ?_⟩
    field_simp [hr.ne', hr'.ne']

/-- Perturbing the right argument in `a / √(x² + a²)` preserves `RelApprox k μ`. -/
lemma relApprox_hypot_div_right {k : ℕ} {μ x a aHat : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (h : RelApprox k μ a aHat) :
    RelApprox k μ (a / Real.sqrt (x ^ 2 + a ^ 2)) (aHat / Real.sqrt (x ^ 2 + aHat ^ 2)) := by
  rw [add_comm (x ^ 2) (a ^ 2), add_comm (x ^ 2) (aHat ^ 2)]
  exact relApprox_hypot_div_left hμ0 hμ1 ha hx h

end SVRelApproxAndHypot

/-! ### 2. `deflateStageMatrix` Factorization, Compound Nonnegativity, and Minor Lifting -/

section StageMatrixPerturbation

/-- Trailing-block deflation stage factor with unit prefix diagonal `1` and zero coupling `0`. -/
def stageTrailFactor (n₀ n_K t n' m' : ℕ) (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K)
    (A_trail : Matrix (Fin n') (Fin m') ℝ) : Matrix (Fin n₀) (Fin n_K) ℝ :=
  deflateStageMatrix n₀ n_K t n' m' htn htm (fun _ ↦ 1) (fun _ ↦ 0) A_trail

/-- Definitional expansion of `stageTrailFactor`. -/
theorem stageTrailFactor_def (n₀ n_K t n' m' : ℕ) (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K)
    (A_trail : Matrix (Fin n') (Fin m') ℝ) :
    stageTrailFactor n₀ n_K t n' m' htn htm A_trail =
      deflateStageMatrix n₀ n_K t n' m' htn htm (fun _ ↦ 1) (fun _ ↦ 0) A_trail := by rfl

@[simp, grind =]
theorem stageTrailFactor_apply (n₀ n_K t n' m' : ℕ) (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K)
    (A_trail : Matrix (Fin n') (Fin m') ℝ) (i : Fin n₀) (j : Fin n_K) :
    stageTrailFactor n₀ n_K t n' m' htn htm A_trail i j =
      deflateStageMatrix n₀ n_K t n' m' htn htm (fun _ ↦ 1) (fun _ ↦ 0) A_trail i j := by rfl

/-- Exact algebraic factorization `deflateStageMatrix = stageTrailFactor * biupp n_K 0 t d e`. -/
theorem deflateStageMatrix_eq_stageTrailFactor_mul_biupp {n₀ n_K t n' m' : ℕ}
    (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K)
    (d e : Fin t → ℝ) (A_trail : Matrix (Fin n') (Fin m') ℝ) :
    deflateStageMatrix n₀ n_K t n' m' htn htm d e A_trail =
      stageTrailFactor n₀ n_K t n' m' htn htm A_trail *
        biupp n_K 0 t (fun p ↦ if hp : p < t then d ⟨p, hp⟩ else 1)
          (fun p ↦ if hp : p < t then e ⟨p, hp⟩ else 0) := by
  ext i j; rw [Matrix.mul_apply, stageTrailFactor_def, deflateStageMatrix_apply]
  by_cases hi : (i : ℕ) < t
  · rw [dite_eq_left hi, Finset.sum_eq_single ⟨i, by omega⟩
      (fun k _ hk ↦ by
        rw [deflateStageMatrix_apply, dite_eq_left hi, ite_eq_right (fun h ↦ hk (Fin.ext h))]
        split_ifs <;> simp) (by simp),
      deflateStageMatrix_apply, dite_eq_left hi, ite_eq_left rfl, one_mul, biupp_apply]
    simp only [Nat.zero_le, true_and]; split_ifs <;> first | simp | (exfalso; omega)
  · rw [dite_eq_right hi]
    by_cases hi' : (i : ℕ) < t + n'
    · rw [dite_eq_left hi']
      by_cases hj : t ≤ (j : ℕ) ∧ (j : ℕ) < t + m'
      · rw [dite_eq_left hj, Finset.sum_eq_single j (fun k _ hk ↦ by
            rw [deflateStageMatrix_apply, dite_eq_right hi, dite_eq_left hi']
            split_ifs with hkc
            · rw [biupp_apply, ite_eq_right (fun h ↦ hk (Fin.ext h)), ite_eq_right (by omega),
                mul_zero]
            · exact zero_mul _) (by simp),
          deflateStageMatrix_apply, dite_eq_right hi, dite_eq_left hi', dite_eq_left hj,
          biupp_apply, ite_eq_left rfl, ite_eq_right (by omega), mul_one]
      · rw [dite_eq_right hj]
        exact (Finset.sum_eq_zero fun k _ ↦ by
          rw [deflateStageMatrix_apply, dite_eq_right hi, dite_eq_left hi']
          split_ifs with hkc
          · rw [biupp_apply, ite_eq_right (fun h ↦ hj (by omega)), ite_eq_right (by omega),
              mul_zero]
          · exact zero_mul _).symm
    · rw [dite_eq_right hi']
      exact (Finset.sum_eq_zero fun k _ ↦ by
        rw [deflateStageMatrix_apply, dite_eq_right hi, dite_eq_right hi', zero_mul]).symm

private def tailShiftOrderEmb {k n : ℕ} (α : Fin (k + 1) ↪o Fin (n + 1)) (h0 : (α 0 : ℕ) = 0) :
    Fin k ↪o Fin n :=
  OrderEmbedding.ofStrictMono
    (fun i ↦ ⟨(α i.succ : ℕ) - 1, by
      have := α.strictMono (Fin.succ_pos i); have := (α i.succ).2; omega⟩)
    (fun i j hij ↦ by
      have hi : 0 < (α i.succ : ℕ) := h0 ▸ α.strictMono (Fin.succ_pos i)
      have hj : 0 < (α j.succ : ℕ) := h0 ▸ α.strictMono (Fin.succ_pos j)
      have hlt : (α i.succ : ℕ) < (α j.succ : ℕ) := α.strictMono (Fin.strictMono_succ hij)
      simp only [Fin.lt_def]; omega)

private def shiftDownOrderEmb {k n : ℕ} (α : Fin k ↪o Fin (n + 1))
    (hpos : ∀ i : Fin k, 0 < (α i : ℕ)) : Fin k ↪o Fin n :=
  OrderEmbedding.ofStrictMono
    (fun i ↦ ⟨(α i : ℕ) - 1, by have := hpos i; have := (α i).2; omega⟩)
    (fun i j hij ↦ by
      have := hpos i; have := hpos j; have hlt : (α i : ℕ) < (α j : ℕ) := α.strictMono hij
      simp only [Fin.lt_def]; omega)

private lemma padOneTopLeft_submatrix_zero_zero {n m k : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin m) R) (α : Fin (k + 1) ↪o Fin (n + 1))
    (β : Fin (k + 1) ↪o Fin (m + 1)) (hα : (α 0 : ℕ) = 0) (hβ : (β 0 : ℕ) = 0) :
    ((padOneTopLeft M).submatrix α β).det =
      (M.submatrix (tailShiftOrderEmb α hα) (tailShiftOrderEmb β hβ)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have h00 : (padOneTopLeft M).submatrix α β 0 0 = 1 := by
    rw [Matrix.submatrix_apply, padOneTopLeft_apply, dite_eq_left hα, ite_eq_left hβ]
  have hrest : (∑ x : Fin k, (-1 : R) ^ (x.succ : ℕ) *
      (padOneTopLeft M).submatrix α β 0 x.succ *
      (((padOneTopLeft M).submatrix α β).submatrix Fin.succ x.succ.succAbove).det) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      have hβx : 0 < (β x.succ : ℕ) := hβ ▸ β.strictMono (Fin.succ_pos x)
      rw [Matrix.submatrix_apply, padOneTopLeft_apply, dite_eq_left hα, ite_eq_right (by omega),
        mul_zero, zero_mul]
  rw [hrest, add_zero, Fin.val_zero, pow_zero, one_mul, h00, one_mul, Fin.succAbove_zero]
  congr 1; ext i j
  have hαi : 0 < (α i.succ : ℕ) := hα ▸ α.strictMono (Fin.succ_pos i)
  have hβj : 0 < (β j.succ : ℕ) := hβ ▸ β.strictMono (Fin.succ_pos j)
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply, Matrix.submatrix_apply,
    padOneTopLeft_apply, dite_eq_right (by omega), dite_eq_right (by omega)]; rfl

private lemma padOneTopLeft_submatrix_pos_pos {n m k : ℕ} {R : Type*} [Zero R] [One R]
    (M : Matrix (Fin n) (Fin m) R) (α : Fin k ↪o Fin (n + 1)) (β : Fin k ↪o Fin (m + 1))
    (hα : ∀ i, 0 < (α i : ℕ)) (hβ : ∀ j, 0 < (β j : ℕ)) :
    (padOneTopLeft M).submatrix α β =
      M.submatrix (shiftDownOrderEmb α hα) (shiftDownOrderEmb β hβ) := by
  ext i j; rw [Matrix.submatrix_apply, Matrix.submatrix_apply, padOneTopLeft_apply,
    dite_eq_right (by have := hα i; omega), dite_eq_right (by have := hβ j; omega)]; rfl

private lemma padOneTopLeft_det_zero_row0 {n m k : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin m) R) (α : Fin (k + 1) ↪o Fin (n + 1))
    (β : Fin (k + 1) ↪o Fin (m + 1)) (hα : (α 0 : ℕ) = 0) (hβ : 0 < (β 0 : ℕ)) :
    ((padOneTopLeft M).submatrix α β).det = 0 :=
  Matrix.det_eq_zero_of_row_eq_zero 0 fun j ↦ by
    have := lt_of_lt_of_le hβ (β.monotone (Fin.zero_le j))
    rw [Matrix.submatrix_apply, padOneTopLeft_apply, dite_eq_left hα, ite_eq_right (by omega)]

private lemma padOneTopLeft_det_zero_col0 {n m k : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin m) R) (α : Fin (k + 1) ↪o Fin (n + 1))
    (β : Fin (k + 1) ↪o Fin (m + 1)) (hα : 0 < (α 0 : ℕ)) (hβ : (β 0 : ℕ) = 0) :
    ((padOneTopLeft M).submatrix α β).det = 0 :=
  Matrix.det_eq_zero_of_column_eq_zero 0 fun i ↦ by
    have := lt_of_lt_of_le hα (α.monotone (Fin.zero_le i))
    rw [Matrix.submatrix_apply, padOneTopLeft_apply, dite_eq_right (by omega), dite_eq_left hβ]

/-- `padOneTopLeft` preserves compound nonnegativity. -/
theorem isTotallyNonnegRect_padOneTopLeft {n m : ℕ} {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {M : Matrix (Fin n) (Fin m) R} (hM : M.IsTotallyNonnegRect) :
    (padOneTopLeft M).IsTotallyNonnegRect := by
  rw [isTotallyNonnegRect_iff_forall_orderEmb] at hM ⊢; intro p α β
  cases p with
  | zero => simp
  | succ k =>
    rcases Nat.eq_zero_or_pos (α 0 : ℕ) with hα0 | hαpos <;>
      rcases Nat.eq_zero_or_pos (β 0 : ℕ) with hβ0 | hβpos
    · rw [padOneTopLeft_submatrix_zero_zero M α β hα0 hβ0]; exact hM k _ _
    · rw [padOneTopLeft_det_zero_row0 M α β hα0 hβpos]
    · rw [padOneTopLeft_det_zero_col0 M α β hαpos hβ0]
    · rw [padOneTopLeft_submatrix_pos_pos M α β
        (fun i ↦ lt_of_lt_of_le hαpos (α.monotone (Fin.zero_le i)))
        (fun j ↦ lt_of_lt_of_le hβpos (β.monotone (Fin.zero_le j)))]
      exact hM (k + 1) _ _

/-- `padOneTopLeft` preserves `HasRelMinorPerturb ε` whenever `0 ≤ ε`. -/
theorem hasRelMinorPerturb_padOneTopLeft {n m : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {M MHat : Matrix (Fin n) (Fin m) ℝ} (hM : HasRelMinorPerturb ε M MHat) :
    HasRelMinorPerturb ε (padOneTopLeft M) (padOneTopLeft MHat) := by
  rw [hasRelMinorPerturb_iff_forall_orderEmb] at hM ⊢; intro p α β
  cases p with
  | zero => exact ⟨0, by rwa [abs_zero], by simp⟩
  | succ k =>
    rcases Nat.eq_zero_or_pos (α 0 : ℕ) with hα0 | hαpos <;>
      rcases Nat.eq_zero_or_pos (β 0 : ℕ) with hβ0 | hβpos
    · rw [padOneTopLeft_submatrix_zero_zero M α β hα0 hβ0,
        padOneTopLeft_submatrix_zero_zero MHat α β hα0 hβ0]; exact hM k _ _
    · exact ⟨0, by rwa [abs_zero], by rw [padOneTopLeft_det_zero_row0 M α β hα0 hβpos,
        padOneTopLeft_det_zero_row0 MHat α β hα0 hβpos, mul_zero]⟩
    · exact ⟨0, by rwa [abs_zero], by rw [padOneTopLeft_det_zero_col0 M α β hαpos hβ0,
        padOneTopLeft_det_zero_col0 MHat α β hαpos hβ0, mul_zero]⟩
    · let hα' := fun i ↦ lt_of_lt_of_le hαpos (α.monotone (Fin.zero_le i))
      let hβ' := fun j ↦ lt_of_lt_of_le hβpos (β.monotone (Fin.zero_le j))
      rw [padOneTopLeft_submatrix_pos_pos M α β hα' hβ',
        padOneTopLeft_submatrix_pos_pos MHat α β hα' hβ']
      exact hM (k + 1) _ _

private lemma stageTrailFactor_succ_eq_padOneTopLeft {n₀ n_K t n' m' : ℕ}
    (htn : (t + 1) + n' ≤ n₀) (htm : (t + 1) + m' ≤ n_K)
    (A_trail : Matrix (Fin n') (Fin m') ℝ) :
    stageTrailFactor n₀ n_K (t + 1) n' m' htn htm A_trail =
      (padOneTopLeft (stageTrailFactor (n₀ - 1) (n_K - 1) t n' m' (by omega) (by omega)
        A_trail)).submatrix (Fin.cast (by omega)) (Fin.cast (by omega)) := by
  ext i j; simp only [Matrix.submatrix_apply, stageTrailFactor_apply, deflateStageMatrix_apply,
    padOneTopLeft_apply, Fin.val_cast]
  by_cases hi0 : (i : ℕ) = 0 <;> by_cases hj0 : (j : ℕ) = 0
  · simp [hi0, hj0]
  · rw [dite_eq_left hi0, ite_eq_right hj0, dite_eq_left (by omega : (i : ℕ) < t + 1)]
    split_ifs <;> first | rfl | (exfalso; omega)
  · rw [dite_eq_right hi0, dite_eq_left hj0]
    split_ifs <;> first | rfl | (exfalso; omega)
  · rw [dite_eq_right hi0, dite_eq_right hj0]
    split_ifs <;> first | rfl | (exfalso; omega) | (congr 1 <;> exact Fin.ext (by dsimp; omega))

private def finCastOrderEmb {n m : ℕ} (h : n = m) : Fin n ↪o Fin m :=
  OrderEmbedding.ofStrictMono (Fin.cast h) fun _ _ hij ↦ hij

private lemma stageTrailFactor_zero_submatrix_cases {n₀ n_K n' m' k : ℕ}
    (htn : 0 + n' ≤ n₀) (htm : 0 + m' ≤ n_K) (α : Fin k ↪o Fin n₀) (β : Fin k ↪o Fin n_K) :
    (∃ i : Fin k, ∀ (M : Matrix (Fin n') (Fin m') ℝ) (j : Fin k),
      (stageTrailFactor n₀ n_K 0 n' m' htn htm M).submatrix α β i j = 0) ∨
    (∃ j : Fin k, ∀ (M : Matrix (Fin n') (Fin m') ℝ) (i : Fin k),
      (stageTrailFactor n₀ n_K 0 n' m' htn htm M).submatrix α β i j = 0) ∨
    ∃ (α' : Fin k ↪o Fin n') (β' : Fin k ↪o Fin m'), ∀ M : Matrix (Fin n') (Fin m') ℝ,
      (stageTrailFactor n₀ n_K 0 n' m' htn htm M).submatrix α β = M.submatrix α' β' := by
  by_cases hexR : ∃ i : Fin k, n' ≤ (α i : ℕ)
  · obtain ⟨i, hi⟩ := hexR; exact Or.inl ⟨i, fun M j ↦ by
      rw [Matrix.submatrix_apply, stageTrailFactor_apply, deflateStageMatrix_apply,
        dite_eq_right (Nat.not_lt_zero _), dite_eq_right (by omega)]⟩
  · by_cases hexC : ∃ j : Fin k, m' ≤ (β j : ℕ)
    · obtain ⟨j, hj⟩ := hexC; exact Or.inr (Or.inl ⟨j, fun M i ↦ by
        rw [Matrix.submatrix_apply, stageTrailFactor_apply, deflateStageMatrix_apply,
          dite_eq_right (Nat.not_lt_zero _)]
        split_ifs <;> first | rfl | (exfalso; omega)⟩)
    · push Not at hexR hexC
      refine Or.inr (Or.inr ⟨OrderEmbedding.ofStrictMono (fun i ↦ ⟨α i, hexR i⟩)
          fun _ _ h ↦ α.strictMono h,
        OrderEmbedding.ofStrictMono (fun j ↦ ⟨β j, hexC j⟩) fun _ _ h ↦ β.strictMono h, fun M ↦ ?_⟩)
      ext i j; rw [Matrix.submatrix_apply, Matrix.submatrix_apply, stageTrailFactor_apply,
        deflateStageMatrix_apply, dite_eq_right (Nat.not_lt_zero _),
        dite_eq_left (by have := hexR i; omega),
        dite_eq_left ⟨Nat.zero_le _, by have := hexC j; omega⟩]
      exact congrArg₂ M (Fin.ext (Nat.sub_zero _)) (Fin.ext (Nat.sub_zero _))

/-- `stageTrailFactor` preserves compound nonnegativity of the trailing block. -/
theorem stageTrailFactor_isTotallyNonnegRect {n₀ n_K t n' m' : ℕ}
    (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K) {A_trail : Matrix (Fin n') (Fin m') ℝ}
    (hA : A_trail.IsTotallyNonnegRect) :
    (stageTrailFactor n₀ n_K t n' m' htn htm A_trail).IsTotallyNonnegRect := by
  induction t generalizing n₀ n_K with
  | zero =>
    rw [isTotallyNonnegRect_iff_forall_orderEmb]; intro k α β
    rcases stageTrailFactor_zero_submatrix_cases htn htm α β with
      ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨α', β', hsub⟩
    · exact le_of_eq (Matrix.det_eq_zero_of_row_eq_zero i (hi A_trail)).symm
    · exact le_of_eq (Matrix.det_eq_zero_of_column_eq_zero j (hj A_trail)).symm
    · rw [hsub]; exact isTotallyNonnegRect_iff_forall_orderEmb.mp hA k α' β'
  | succ t ih =>
    rw [stageTrailFactor_succ_eq_padOneTopLeft htn htm]
    exact (isTotallyNonnegRect_padOneTopLeft (ih (by omega) (by omega))).submatrix
      (finCastOrderEmb (by omega)).strictMono (finCastOrderEmb (by omega)).strictMono

/-- `stageTrailFactor` lifts `HasRelMinorPerturb ε` from the trailing block to the stage matrix. -/
theorem hasRelMinorPerturb_stageTrailFactor {n₀ n_K t n' m' : ℕ} {ε : ℝ}
    (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K)
    {A_trail A_trailHat : Matrix (Fin n') (Fin m') ℝ}
    (hp : HasRelMinorPerturb ε A_trail A_trailHat) :
    HasRelMinorPerturb ε (stageTrailFactor n₀ n_K t n' m' htn htm A_trail)
      (stageTrailFactor n₀ n_K t n' m' htn htm A_trailHat) := by
  have hε0 : 0 ≤ ε := by
    obtain ⟨δ, hδ, heq⟩ := hasRelMinorPerturb_iff_forall_orderEmb.mp hp 0
      (OrderEmbedding.ofStrictMono Fin.elim0 fun i ↦ Fin.elim0 i)
      (OrderEmbedding.ofStrictMono Fin.elim0 fun i ↦ Fin.elim0 i)
    simp only [Matrix.det_isEmpty] at heq; have hδ0 : δ = 0 := by linarith
    simpa [hδ0] using hδ
  induction t generalizing n₀ n_K with
  | zero =>
    rw [hasRelMinorPerturb_iff_forall_orderEmb]; intro k α β
    rcases stageTrailFactor_zero_submatrix_cases htn htm α β with
      ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨α', β', hsub⟩
    · exact ⟨0, by rwa [abs_zero], by
        rw [Matrix.det_eq_zero_of_row_eq_zero i (hi A_trail),
          Matrix.det_eq_zero_of_row_eq_zero i (hi A_trailHat), mul_zero]⟩
    · exact ⟨0, by rwa [abs_zero], by
        rw [Matrix.det_eq_zero_of_column_eq_zero j (hj A_trail),
          Matrix.det_eq_zero_of_column_eq_zero j (hj A_trailHat), mul_zero]⟩
    · rw [hsub A_trail, hsub A_trailHat]; exact hasRelMinorPerturb_iff_forall_orderEmb.mp hp k α' β'
  | succ t ih =>
    rw [stageTrailFactor_succ_eq_padOneTopLeft htn htm,
      stageTrailFactor_succ_eq_padOneTopLeft htn htm]
    exact (hasRelMinorPerturb_padOneTopLeft hε0 (ih (by omega) (by omega))).submatrix
      (finCastOrderEmb (by omega)) (finCastOrderEmb (by omega))

/-- `deflateStageMatrix` is compound-nonnegative whenever `d ≥ 0`, `e ≥ 0`, and `A_trail` is
compound-nonnegative. -/
theorem deflateStageMatrix_isTotallyNonnegRect {n₀ n_K t n' m' : ℕ}
    (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K)
    {d e : Fin t → ℝ} (hd : ∀ p, 0 ≤ d p) (he : ∀ p, 0 ≤ e p)
    {A_trail : Matrix (Fin n') (Fin m') ℝ} (hA : A_trail.IsTotallyNonnegRect) :
    (deflateStageMatrix n₀ n_K t n' m' htn htm d e A_trail).IsTotallyNonnegRect := by
  rw [deflateStageMatrix_eq_stageTrailFactor_mul_biupp]
  exact (stageTrailFactor_isTotallyNonnegRect htn htm hA).mul (isTotallyNonnegRect_biupp n_K 0 t
    (fun p _ hp ↦ by rw [dite_eq_left hp]; exact hd _)
    (fun p _ hp ↦ by rw [dite_eq_left hp]; exact he _))

/-- Minor-perturbation lifting on `deflateStageMatrix` combining `A_trail` error `k_A` and `t`
bidiagonal factor pairs of step bound `k_de`. -/
theorem hasRelMinorPerturb_deflateStageMatrix {n₀ n_K t n' m' k_A k_de : ℕ} {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K)
    {d e dHat eHat : Fin t → ℝ} (hd_nn : ∀ p, 0 ≤ d p) (he_nn : ∀ p, 0 ≤ e p)
    {A_trail A_trailHat : Matrix (Fin n') (Fin m') ℝ} (hA_cn : A_trail.IsTotallyNonnegRect)
    (hd_rel : ∀ p, RelApprox k_de μ (d p) (dHat p))
    (he_rel : ∀ p, RelApprox k_de μ (e p) (eHat p))
    (hA_rel : HasRelMinorPerturb (stepRelBound k_A μ) A_trail A_trailHat) :
    HasRelMinorPerturb (stepRelBound (k_A + k_de * t) μ)
      (deflateStageMatrix n₀ n_K t n' m' htn htm d e A_trail)
      (deflateStageMatrix n₀ n_K t n' m' htn htm dHat eHat A_trailHat) := by
  rw [deflateStageMatrix_eq_stageTrailFactor_mul_biupp,
    deflateStageMatrix_eq_stageTrailFactor_mul_biupp]
  let dExt : ℕ → ℝ := fun p ↦ if hp : p < t then d ⟨p, hp⟩ else 1
  let eExt : ℕ → ℝ := fun p ↦ if hp : p < t then e ⟨p, hp⟩ else 0
  let dHatExt : ℕ → ℝ := fun p ↦ if hp : p < t then dHat ⟨p, hp⟩ else 1
  let eHatExt : ℕ → ℝ := fun p ↦ if hp : p < t then eHat ⟨p, hp⟩ else 0
  have hbi_cn : (biupp n_K 0 t dExt eExt).IsTotallyNonnegRect :=
    isTotallyNonnegRect_biupp n_K 0 t
      (fun p _ hp ↦ by simp only [dExt, dite_eq_left hp]; exact hd_nn _)
      (fun p _ hp ↦ by simp only [eExt, dite_eq_left hp]; exact he_nn _)
  have hbi_pert : HasRelMinorPerturb (stepRelBound (k_de * t) μ)
      (biupp n_K 0 t dExt eExt) (biupp n_K 0 t dHatExt eHatExt) := by
    have hraw := hasRelMinorPerturb_biupp n_K 0 t (stepRelBound_nonneg k_de hμ0 hμ1)
      (yBar := dExt) (y := eExt) (yBar' := dHatExt) (y' := eHatExt)
      (fun p _ hp ↦ by simp only [dExt, dite_eq_left hp]; exact hd_nn _)
      (fun p _ hp ↦ by simp only [eExt, dite_eq_left hp]; exact he_nn _)
      (fun p _ hp ↦ by
        simp only [dExt, dHatExt, dite_eq_left hp]
        exact relApprox_to_rel_pert hμ1 (hd_rel ⟨p, hp⟩))
      (fun p _ hp ↦ by
        simp only [eExt, eHatExt, dite_eq_left hp]
        exact relApprox_to_rel_pert hμ1 (he_rel ⟨p, hp⟩))
    rwa [show (1 + stepRelBound k_de μ) ^ (min t n_K - 0) - 1 = stepRelBound (k_de * t) μ by
      rw [min_eq_left (by omega : t ≤ n_K), Nat.sub_zero, stepRelBound_def, stepRelBound_def,
        add_sub_cancel, ← pow_mul]] at hraw
  exact HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1
    (stageTrailFactor_isTotallyNonnegRect htn htm hA_cn) hbi_cn
    (hasRelMinorPerturb_stageTrailFactor htn htm hA_rel) hbi_pert

private lemma norm_toEuclideanLin_orthog {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    ‖U.toEuclideanLin x‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial,
    show Uᵀ.toEuclideanLin (U.toEuclideanLin x) = (Uᵀ * U).toEuclideanLin x by
      simp [Matrix.toEuclideanLin], (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU]
  simp [Matrix.toEuclideanLin]

/-- Left multiplication by an orthogonal matrix preserves all singular values. -/
theorem singularValues_orthogonal_mul_eq {m n : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    ((U * A).toEuclideanLin).singularValues = (A.toEuclideanLin).singularValues :=
  LinearMap.singularValues_eq_of_norm_apply_eq fun x ↦ by
    rw [show (U * A).toEuclideanLin x = U.toEuclideanLin (A.toEuclideanLin x) by
      simp [Matrix.toEuclideanLin]]; exact norm_toEuclideanLin_orthog hU _

/-- Right multiplication by an orthogonal matrix preserves all singular values. -/
theorem singularValues_mul_orthogonal_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ((A * V).toEuclideanLin).singularValues = (A.toEuclideanLin).singularValues := by
  have hVt : Vᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  have hadj : ∀ M : Matrix (Fin m) (Fin n) ℝ,
      LinearMap.adjoint M.toEuclideanLin = (Mᵀ).toEuclideanLin := fun M ↦ by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [← LinearMap.singularValues_adjoint (A * V).toEuclideanLin, hadj, Matrix.transpose_mul,
    singularValues_orthogonal_mul_eq hVt Aᵀ, ← hadj, LinearMap.singularValues_adjoint]

end StageMatrixPerturbation

/-! ### 3. Backward-Stable Floating-Point `givensQRDataFL` -/

section GivensQRFL

/-- Downward floating-point intermediate diagonal recurrence for `givensQRDataFL`. -/
def givensQRZRevFL (n : ℕ) (x : ℕ → ℝ) (ρ : RoundEnv) : ℕ → ℝ
  | 0 => 1
  | d + 1 =>
    let q := n - 1 - d
    let zq := givensQRZRevFL n x ρ d
    let ρp := ρ.sub (q - 1)
    let r := flSqrt (flAdd (flMul zq zq (ρp.pert 0))
      (flMul (x (q - 1)) (x (q - 1)) (ρp.pert 1)) (ρp.pert 2)) (ρp.pert 3)
    if r = 0 then 1 else flDiv zq r (ρp.pert 4)

/-- Floating-point backward Givens QR scalar recurrence from `n - 1` down to `k` on unit-diagonal
lower bidiagonal `bilow n k n (fun _ ↦ 1) (-x)`. -/
def givensQRDataFL (n k : ℕ) (x : ℕ → ℝ) (ρ : RoundEnv) : GivensQROut :=
  let z : ℕ → ℝ := fun p ↦ if p < n then givensQRZRevFL n x ρ (n - 1 - p) else 0
  let rHat : ℕ → ℝ := fun q ↦
    let ρp := ρ.sub (q - 1)
    flSqrt (flAdd (flMul (z q) (z q) (ρp.pert 0))
      (flMul (x (q - 1)) (x (q - 1)) (ρp.pert 1)) (ρp.pert 2)) (ρp.pert 3)
  let c : ℕ → ℝ := fun q ↦
    if k < q ∧ q < n then
      if rHat q = 0 then 1 else flDiv (z q) (rHat q) ((ρ.sub (q - 1)).pert 4)
    else 1
  let s : ℕ → ℝ := fun q ↦
    if k < q ∧ q < n then
      if rHat q = 0 then 0 else flDiv (x (q - 1)) (rHat q) ((ρ.sub (q - 1)).pert 5)
    else 0
  let yBar : ℕ → ℝ := fun p ↦
    if k ≤ p ∧ p < n then if k < p then rHat p else z k else 1
  let y : ℕ → ℝ := fun p ↦ if k ≤ p ∧ p + 1 < n then s (p + 1) else 0
  { z, yBar, y, c, s }

/-- Definitional expansion of `givensQRDataFL`. -/
theorem givensQRDataFL_def (n k : ℕ) (x : ℕ → ℝ) (ρ : RoundEnv) :
    givensQRDataFL n k x ρ =
      let z : ℕ → ℝ := fun p ↦ if p < n then givensQRZRevFL n x ρ (n - 1 - p) else 0
      let rHat : ℕ → ℝ := fun q ↦ let ρp := ρ.sub (q - 1)
        flSqrt (flAdd (flMul (z q) (z q) (ρp.pert 0))
          (flMul (x (q - 1)) (x (q - 1)) (ρp.pert 1)) (ρp.pert 2)) (ρp.pert 3)
      let c : ℕ → ℝ := fun q ↦ if k < q ∧ q < n then
        if rHat q = 0 then 1 else flDiv (z q) (rHat q) ((ρ.sub (q - 1)).pert 4) else 1
      let s : ℕ → ℝ := fun q ↦ if k < q ∧ q < n then
        if rHat q = 0 then 0 else flDiv (x (q - 1)) (rHat q) ((ρ.sub (q - 1)).pert 5) else 0
      let yBar : ℕ → ℝ := fun p ↦ if k ≤ p ∧ p < n then if k < p then rHat p else z k else 1
      let y : ℕ → ℝ := fun p ↦ if k ≤ p ∧ p + 1 < n then s (p + 1) else 0
      { z, yBar, y, c, s } := by rfl

private lemma one_add_sub_pos {ρ : RoundEnv} {μ : ℝ} (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ)
    (tag j : ℕ) : 0 < 1 + (ρ.sub tag).pert j := by
  linarith [neg_le_abs ((ρ.sub tag).pert j), (hρ.sub tag).apply j]

private lemma relApprox_one_add_sub {ρ : RoundEnv} {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hρ : ρ.BoundedBy μ) (tag j : ℕ) : RelApprox 1 μ 1 (1 + (ρ.sub tag).pert j) := by
  simpa only [one_mul] using relApprox_one_round (x := 1) hμ0 hμ1 ((hρ.sub tag).apply j)

private lemma givensQRData_c_s_eq_div_yBar {n k q : ℕ} (hkq : k < q) (hqn : q < n)
    {xBar x : ℕ → ℝ} (hxBar : ∀ p, k ≤ p → p < n → 0 < xBar p) :
    let out := givensQRData n k xBar x
    out.c q = out.z q / out.yBar q ∧ out.s q = x (q - 1) / out.yBar q := by
  intro out
  have hy_pos : 0 < out.yBar q :=
    (givensQRData_yBar_pos (n := n) (k := k) (x := x) hxBar).2 q (by omega) hqn
  have hy_eq : out.yBar q = Real.sqrt (out.z q ^ 2 + x (q - 1) ^ 2) :=
    givensQRData_yBar_of_gt hkq hqn xBar x
  have hne : Real.sqrt (out.z q ^ 2 + x (q - 1) ^ 2) ≠ 0 := hy_eq ▸ hy_pos.ne'
  dsimp only [out]; have hcond : k < q ∧ q < n := ⟨hkq, hqn⟩
  rw [givensQRData_c_eq, givensQRData_s_eq, ite_eq_left hcond, ite_eq_left hcond]
  dsimp only; rw [ite_eq_right hne, ite_eq_right hne, hy_eq]; exact ⟨rfl, rfl⟩

private lemma givensQRDataFL_r_eq_step {n : ℕ} (x : ℕ → ℝ) (ρ : RoundEnv) (d : ℕ) :
    let q := n - 1 - d; let zq := givensQRZRevFL n x ρ d; let ρp := ρ.sub (q - 1)
    let r := flSqrt (flAdd (flMul zq zq (ρp.pert 0))
      (flMul (x (q - 1)) (x (q - 1)) (ρp.pert 1)) (ρp.pert 2)) (ρp.pert 3)
    givensQRZRevFL n x ρ (d + 1) = if r = 0 then 1 else flDiv zq r (ρp.pert 4) := rfl

private noncomputable def rHatFL (n : ℕ) (x : ℕ → ℝ) (ρ : RoundEnv) (q : ℕ) : ℝ :=
  let zq := if q < n then givensQRZRevFL n x ρ (n - 1 - q) else 0
  let ρp := ρ.sub (q - 1)
  flSqrt (flAdd (flMul zq zq (ρp.pert 0))
    (flMul (x (q - 1)) (x (q - 1)) (ρp.pert 1)) (ρp.pert 2)) (ρp.pert 3)

/-- At `RoundEnv.zero`, `givensQRDataFL n k x RoundEnv.zero` coincides with
`givensQRData n k (fun _ ↦ 1) x` across all active indices `k ≤ p < n` and `k < q < n`
(plus terminal `y (n - 1)`). -/
theorem givensQRDataFL_zero_eq (n k : ℕ) (x : ℕ → ℝ) :
    let outFL := givensQRDataFL n k x RoundEnv.zero
    let out := givensQRData n k (fun _ ↦ 1) x
    (∀ p, k ≤ p → p < n → outFL.z p = out.z p) ∧
    (∀ p, k ≤ p → p < n → outFL.yBar p = out.yBar p) ∧
    (∀ p, k ≤ p → p + 1 < n → outFL.y p = out.y p) ∧
    outFL.y (n - 1) = out.y (n - 1) ∧
    (∀ q, k < q → q < n → outFL.c q = out.c q ∧ outFL.s q = out.s q) := by
  intro outFL out
  have hx1 : ∀ p, k ≤ p → p < n → (0 : ℝ) < (fun _ : ℕ ↦ (1 : ℝ)) p := fun _ _ _ ↦ zero_lt_one
  have hy_pos := (givensQRData_yBar_pos (n := n) (k := k) (x := x) hx1).2
  have hz_aux : ∀ d < n, k ≤ n - 1 - d →
      givensQRZRevFL n x RoundEnv.zero d = out.z (n - 1 - d) := fun d ↦ by
    induction d with
    | zero => intro hn _; rw [Nat.sub_zero, givensQRZRevFL, givensQRData_z_last hn]
    | succ d ih =>
      intro hdn hk; let p := n - 1 - (d + 1); have hp1 : p + 1 < n := by omega
      have hzp1 : givensQRZRevFL n x RoundEnv.zero d = out.z (p + 1) := by
        rw [show p + 1 = n - 1 - d by omega]; exact ih (by omega) (by omega)
      have hcs := givensQRData_c_s_eq_div_yBar (x := x) (by omega : k < p + 1) hp1 hx1
      have hyb : out.yBar (p + 1) = Real.sqrt (out.z (p + 1) ^ 2 + x p ^ 2) := by
        simpa using givensQRData_yBar_of_gt (by omega : k < p + 1) hp1 (fun _ ↦ 1) x
      have hyb_ne : out.yBar (p + 1) ≠ 0 := (hy_pos (p + 1) (by omega) hp1).ne'
      change givensQRZRevFL n x RoundEnv.zero (d + 1) = out.z p
      rw [givensQRDataFL_r_eq_step x RoundEnv.zero d]
      simp only [RoundEnv.sub_zero, RoundEnv.zero_pert, flMul_zero_pert, flAdd_zero_pert,
        flSqrt_zero_pert, flDiv_zero_pert, show n - 1 - d = p + 1 by omega,
        show p + 1 - 1 = p by omega, hzp1, ← sq, ← hyb, ite_eq_right hyb_ne]
      rw [givensQRData_z_step hk hp1, mul_one, hcs.1]
  have hz : ∀ p, k ≤ p → p < n → outFL.z p = out.z p := fun p hkp hpn ↦ by
    dsimp [outFL, givensQRDataFL]; rw [ite_eq_left hpn]
    have h := hz_aux (n - 1 - p) (by omega) (by omega)
    rwa [show n - 1 - (n - 1 - p) = p by omega] at h
  have hrHat : ∀ q, k < q → q < n → rHatFL n x RoundEnv.zero q = out.yBar q := fun q hkq hqn ↦ by
    change flSqrt (flAdd (flMul (outFL.z q) (outFL.z q) _) _ _) _ = _
    simp only [RoundEnv.sub_zero, RoundEnv.zero_pert, flMul_zero_pert, flAdd_zero_pert,
      flSqrt_zero_pert, hz q (by omega) hqn, ← sq]
    exact (givensQRData_yBar_of_gt hkq hqn (fun _ ↦ 1) x).symm
  have hcs_fl : ∀ q, k < q → q < n → outFL.c q = out.c q ∧ outFL.s q = out.s q := fun q hkq hqn ↦ by
    have hcs := givensQRData_c_s_eq_div_yBar (x := x) hkq hqn hx1
    have hyne : out.yBar q ≠ 0 := (hy_pos q (by omega) hqn).ne'
    have hr : rHatFL n x RoundEnv.zero q = out.yBar q := hrHat q hkq hqn
    have hcond : k < q ∧ q < n := ⟨hkq, hqn⟩
    dsimp only [outFL, givensQRDataFL]; rw [ite_eq_left hcond, ite_eq_left hcond]
    have h0 : rHatFL n x RoundEnv.zero q ≠ 0 := fun h ↦ hyne (hr.symm.trans h)
    change (if rHatFL n x RoundEnv.zero q = 0 then 1
        else flDiv (outFL.z q) (rHatFL n x RoundEnv.zero q) _) = _ ∧
      (if rHatFL n x RoundEnv.zero q = 0 then 0
        else flDiv (x (q - 1)) (rHatFL n x RoundEnv.zero q) _) = _
    rw [ite_eq_right h0, ite_eq_right h0, hr]
    simp only [RoundEnv.sub_zero, RoundEnv.zero_pert, flDiv_zero_pert, hz q (by omega) hqn]
    dsimp only at hcs; exact ⟨hcs.1.symm, hcs.2.symm⟩
  refine ⟨hz, fun p hkp hpn ↦ ?_, fun p hkp hp1 ↦ ?_, ?_, hcs_fl⟩
  · dsimp only [outFL, givensQRDataFL]; rw [ite_eq_left ⟨hkp, hpn⟩]
    rcases eq_or_lt_of_le hkp with rfl | hlt
    · rw [ite_eq_right (lt_irrefl _), givensQRData_yBar_first hpn, ← hz _ le_rfl hpn]; rfl
    · rw [ite_eq_left hlt]; exact hrHat p hlt hpn
  · dsimp only [outFL, givensQRDataFL]
    rw [ite_eq_left ⟨hkp, hp1⟩, givensQRData_y_of_lt hkp hp1, mul_one]
    exact (hcs_fl (p + 1) (by omega) hp1).2
  · dsimp only [outFL, givensQRDataFL]; rw [ite_eq_right (by omega), givensQRData_y_last]

private noncomputable def xBarBack (n : ℕ) (ρ : RoundEnv) (p : ℕ) : ℝ :=
  if p + 1 < n then (1 + (ρ.sub p).pert 4) /
    ((1 + (ρ.sub p).pert 3) * Real.sqrt (1 + (ρ.sub p).pert 0) * Real.sqrt (1 + (ρ.sub p).pert 2))
  else 1

private noncomputable def xBack (x : ℕ → ℝ) (ρ : RoundEnv) (p : ℕ) : ℝ :=
  x p * Real.sqrt ((1 + (ρ.sub p).pert 1) / (1 + (ρ.sub p).pert 0))

private lemma xBarBack_pos {n : ℕ} {ρ : RoundEnv} {μ : ℝ} (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ)
    (p : ℕ) : 0 < xBarBack n ρ p := by
  have hp := one_add_sub_pos hμ1 hρ p; dsimp [xBarBack]; split_ifs
  · exact div_pos (hp 4) (mul_pos (mul_pos (hp 3) (Real.sqrt_pos.mpr (hp 0)))
      (Real.sqrt_pos.mpr (hp 2)))
  · exact zero_lt_one

private lemma rHatFL_eq_scale_yBar {n k p : ℕ} (hkp : k ≤ p) (hp1 : p + 1 < n) (x : ℕ → ℝ)
    {ρ : RoundEnv} {μ : ℝ} (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ)
    (hz : (givensQRData n k (xBarBack n ρ) (xBack x ρ)).z (p + 1) =
      (givensQRDataFL n k x ρ).z (p + 1)) :
    let outBack := givensQRData n k (xBarBack n ρ) (xBack x ρ)
    rHatFL n x ρ (p + 1) = (1 + (ρ.sub p).pert 3) * Real.sqrt (1 + (ρ.sub p).pert 0) *
      Real.sqrt (1 + (ρ.sub p).pert 2) * outBack.yBar (p + 1) := by
  intro outBack; have hpos := one_add_sub_pos hμ1 hρ p
  have hyBar_eq : outBack.yBar (p + 1) =
      Real.sqrt ((givensQRDataFL n k x ρ).z (p + 1) ^ 2 + (xBack x ρ p) ^ 2) := by
    rw [← hz]; simpa using givensQRData_yBar_of_gt (by omega : k < p + 1) hp1
      (xBarBack n ρ) (xBack x ρ)
  have hxback_sq : (xBack x ρ p) ^ 2 =
      x p ^ 2 * ((1 + (ρ.sub p).pert 1) / (1 + (ρ.sub p).pert 0)) := by
    dsimp [xBack]; rw [mul_pow, Real.sq_sqrt (div_nonneg (hpos 1).le (hpos 0).le)]
  have hdiv : (1 + (ρ.sub p).pert 0) *
      ((1 + (ρ.sub p).pert 1) / (1 + (ρ.sub p).pert 0)) = 1 + (ρ.sub p).pert 1 :=
    mul_div_cancel₀ _ (hpos 0).ne'
  have hadd_eq : flAdd (flMul ((givensQRDataFL n k x ρ).z (p + 1))
        ((givensQRDataFL n k x ρ).z (p + 1)) ((ρ.sub p).pert 0))
      (flMul (x p) (x p) ((ρ.sub p).pert 1)) ((ρ.sub p).pert 2) =
      ((1 + (ρ.sub p).pert 0) * (1 + (ρ.sub p).pert 2)) *
        ((givensQRDataFL n k x ρ).z (p + 1) ^ 2 + (xBack x ρ p) ^ 2) := by
    rw [flAdd_def, flMul_def, flMul_def, hxback_sq]
    linear_combination -((1 + (ρ.sub p).pert 2) * x p ^ 2) * hdiv
  dsimp [rHatFL]
  have hz_fl : (if p + 1 < n then givensQRZRevFL n x ρ (n - 1 - (p + 1)) else 0) =
      (givensQRDataFL n k x ρ).z (p + 1) := rfl
  rw [hz_fl, flSqrt_def, hadd_eq, Real.sqrt_mul (mul_nonneg (hpos 0).le (hpos 2).le),
    Real.sqrt_mul (hpos 0).le, hyBar_eq]; ring

private lemma relApprox_scale3_sub {ρ : RoundEnv} {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hρ : ρ.BoundedBy μ) (tag i j l : ℕ) :
    RelApprox 3 μ 1 ((1 + (ρ.sub tag).pert i) *
      Real.sqrt (1 + (ρ.sub tag).pert j) * Real.sqrt (1 + (ρ.sub tag).pert l)) := by
  have hr := relApprox_one_add_sub hμ0 hμ1 hρ tag
  have h1 := relApprox_sqrt hμ0 hμ1 (hr j); rw [Real.sqrt_one] at h1
  have h2 := relApprox_sqrt hμ0 hμ1 (hr l); rw [Real.sqrt_one] at h2
  have h := relApprox_mul hμ1 (relApprox_mul hμ1 (hr i) h1) h2
  rwa [one_mul, one_mul, show 1 + 1 + 1 = 3 by norm_num] at h

/-- **Backward-error specification for `givensQRDataFL`.** Under `0 ≤ μ < 1` and `ρ.BoundedBy μ`,
`givensQRDataFL n k x ρ` equals exact `givensQRData n k xBar_back x_back` up to constant-step
`RelApprox` perturbations on inputs, output diagonal/superdiagonal `(yBar, y)`, and inverse entries
`(1 / yBar, y / yBar)` (`arXiv:2510.10502v1`, Section 4.3, lines 880–895). -/
theorem givensQRDataFL_backward_spec (n k : ℕ) (x : ℕ → ℝ) (ρ : RoundEnv) {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ) :
    let outHat := givensQRDataFL n k x ρ
    ∃ xBar_back x_back : ℕ → ℝ,
      let outBack := givensQRData n k xBar_back x_back
      ((∀ p, RelApprox 4 μ 1 (xBar_back p)) ∧ (∀ p, RelApprox 2 μ (x p) (x_back p)) ∧
        (∀ p, 0 < xBar_back p) ∧ (∀ p, 0 ≤ x p → 0 ≤ x_back p)) ∧
      (∀ p, k ≤ p → p < n → 0 < outBack.yBar p ∧ 0 < outHat.yBar p) ∧
      (∀ p, k ≤ p → p < n → RelApprox 3 μ (outBack.yBar p) (outHat.yBar p)) ∧
      (∀ p, k ≤ p → p + 1 < n → RelApprox 4 μ (outBack.y p) (outHat.y p)) ∧
      (∀ p, k ≤ p → p < n →
        let uHat := flDiv 1 (outHat.yBar p) ((ρ.sub p).pert 6)
        let vHat := if p + 1 < n then flDiv (outHat.y p) (outHat.yBar p) ((ρ.sub p).pert 7) else 0
        RelApprox 4 μ (1 / outBack.yBar p) uHat ∧
          RelApprox 8 μ (outBack.y p / outBack.yBar p) vHat) := by
  intro outHat; refine ⟨xBarBack n ρ, xBack x ρ, ?_, ?_⟩
  · refine ⟨fun p ↦ ?_, fun p ↦ ?_, xBarBack_pos hμ1 hρ,
      fun p hp ↦ mul_nonneg hp (Real.sqrt_nonneg _)⟩
    · dsimp [xBarBack]; split_ifs
      · have h := relApprox_div hμ1 (relApprox_one_add_sub hμ0 hμ1 hρ p 4)
          (relApprox_scale3_sub hμ0 hμ1 hρ p 3 0 2)
        rwa [div_one, show 1 + 3 = 4 by norm_num] at h
      · exact relApprox_mono (Nat.zero_le 4) hμ0 hμ1 (relApprox_refl μ 1)
    · have hdiv := relApprox_div hμ1 (relApprox_one_add_sub hμ0 hμ1 hρ p 1)
        (relApprox_one_add_sub hμ0 hμ1 hρ p 0)
      rw [div_one, show 1 + 1 = 2 by norm_num] at hdiv
      have hsq := relApprox_sqrt hμ0 hμ1 hdiv; rw [Real.sqrt_one] at hsq
      have hm := relApprox_mul hμ1 (relApprox_refl μ (x p)) hsq; rwa [mul_one, zero_add] at hm
  · set outBack := givensQRData n k (xBarBack n ρ) (xBack x ρ)
    have hxBar_pos : ∀ p, k ≤ p → p < n → 0 < xBarBack n ρ p := fun p _ _ ↦ xBarBack_pos hμ1 hρ p
    have hyBar_pos := (givensQRData_yBar_pos (n := n) (k := k) (x := xBack x ρ) hxBar_pos).2
    have hscale_pos : ∀ q, k ≤ q → q + 1 < n →
        0 < (1 + (ρ.sub q).pert 3) * Real.sqrt (1 + (ρ.sub q).pert 0) *
          Real.sqrt (1 + (ρ.sub q).pert 2) * outBack.yBar (q + 1) := fun q hkq hq1 ↦ by
      have hp := one_add_sub_pos hμ1 hρ q
      exact mul_pos (mul_pos (mul_pos (hp 3) (Real.sqrt_pos.mpr (hp 0)))
        (Real.sqrt_pos.mpr (hp 2))) (hyBar_pos (q + 1) (by omega) hq1)
    have hz_aux : ∀ d < n, k ≤ n - 1 - d →
        0 < givensQRZRevFL n x ρ d ∧ outBack.z (n - 1 - d) = givensQRZRevFL n x ρ d := fun d ↦ by
      induction d with
      | zero =>
        intro hn _; rw [Nat.sub_zero, givensQRZRevFL, givensQRData_z_last hn]
        refine ⟨zero_lt_one, ?_⟩; dsimp [xBarBack]; rw [ite_eq_right (by omega)]
      | succ d ih =>
        intro hdn hk; let p := n - 1 - (d + 1); have hp1 : p + 1 < n := by omega
        have hih := ih (by omega) (by omega); rw [show n - 1 - d = p + 1 by omega] at hih
        have hzp1_hat : outHat.z (p + 1) = givensQRZRevFL n x ρ d := by
          dsimp [outHat, givensQRDataFL]; rw [ite_eq_left hp1, show n - 1 - (p + 1) = d by omega]
        have hzp1_eq : outBack.z (p + 1) = outHat.z (p + 1) := hih.2.trans hzp1_hat.symm
        have hr_eq := rHatFL_eq_scale_yBar (by omega : k ≤ p) hp1 x hμ1 hρ hzp1_eq
        have hr_pos : 0 < rHatFL n x ρ (p + 1) := hr_eq ▸ hscale_pos p (by omega) hp1
        have hcs := givensQRData_c_s_eq_div_yBar (x := xBack x ρ)
          (by omega : k < p + 1) hp1 hxBar_pos
        change 0 < givensQRZRevFL n x ρ (d + 1) ∧ outBack.z p = givensQRZRevFL n x ρ (d + 1)
        rw [givensQRDataFL_r_eq_step x ρ d]
        have hr_match : flSqrt (flAdd (flMul (givensQRZRevFL n x ρ d) (givensQRZRevFL n x ρ d)
              ((ρ.sub (n - 1 - d - 1)).pert 0))
            (flMul (x (n - 1 - d - 1)) (x (n - 1 - d - 1)) ((ρ.sub (n - 1 - d - 1)).pert 1))
            ((ρ.sub (n - 1 - d - 1)).pert 2)) ((ρ.sub (n - 1 - d - 1)).pert 3) =
            rHatFL n x ρ (p + 1) := by
          dsimp [rHatFL]; rw [ite_eq_left hp1, show n - 1 - (p + 1) = d by omega,
            show n - 1 - d - 1 = p by omega]
        rw [hr_match, ite_eq_right hr_pos.ne']
        refine ⟨flDiv_pos hih.1 hr_pos ((hρ.sub _).apply 4) hμ1, ?_⟩
        rw [givensQRData_z_step hk hp1, hcs.1, hzp1_eq, hzp1_hat, flDiv_def, hr_eq]
        dsimp [xBarBack]; rw [ite_eq_left hp1, show n - 1 - d - 1 = p by omega,
          show n - 1 - (d + 1) = p from rfl]
        have hpos := one_add_sub_pos hμ1 hρ p
        have h0 := Real.sqrt_pos.mpr (hpos 0); have h2 := Real.sqrt_pos.mpr (hpos 2)
        have h3 := hpos 3; have hy := hyBar_pos (p + 1) (by omega) hp1; field_simp
    have hz_eq : ∀ p, k ≤ p → p < n → outBack.z p = outHat.z p ∧ 0 < outHat.z p :=
      fun p hkp hpn ↦ by
        have h := hz_aux (n - 1 - p) (by omega) (by omega)
        rw [show n - 1 - (n - 1 - p) = p by omega] at h
        have hhat : outHat.z p = givensQRZRevFL n x ρ (n - 1 - p) := by
          dsimp [outHat, givensQRDataFL]; rw [ite_eq_left hpn]
        exact ⟨h.2.trans hhat.symm, hhat ▸ h.1⟩
    have hyBar_rel : ∀ p, k ≤ p → p < n → (0 < outBack.yBar p ∧ 0 < outHat.yBar p) ∧
        RelApprox 3 μ (outBack.yBar p) (outHat.yBar p) := fun p hkp hpn ↦ by
      rcases eq_or_lt_of_le hkp with rfl | hlt
      · have hb : outBack.yBar k = outBack.z k := givensQRData_yBar_first hpn _ _
        have hh : outHat.yBar k = outHat.z k := by
          dsimp [outHat, givensQRDataFL]; rw [ite_eq_left ⟨le_rfl, hpn⟩, ite_eq_right (lt_irrefl k)]
        rw [hb, hh, (hz_eq k le_rfl hpn).1]
        exact ⟨⟨(hz_eq k le_rfl hpn).2, (hz_eq k le_rfl hpn).2⟩,
          relApprox_mono (Nat.zero_le 3) hμ0 hμ1 (relApprox_refl μ _)⟩
      · have hgt : outHat.yBar p = rHatFL n x ρ p := by
          dsimp [outHat, givensQRDataFL]; rw [ite_eq_left ⟨hkp, hpn⟩, ite_eq_left hlt]; rfl
        have hr_eq : rHatFL n x ρ p = (1 + (ρ.sub (p - 1)).pert 3) *
            Real.sqrt (1 + (ρ.sub (p - 1)).pert 0) * Real.sqrt (1 + (ρ.sub (p - 1)).pert 2) *
            outBack.yBar p := by
          simpa [Nat.sub_add_cancel (by omega : 1 ≤ p)] using rHatFL_eq_scale_yBar (p := p - 1)
            (by omega) (by omega) x hμ1 hρ
            (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ p)] using (hz_eq p hkp hpn).1)
        have hpos_p : 0 < outHat.yBar p := by
          rw [hgt, hr_eq]; simpa [Nat.sub_add_cancel (by omega : 1 ≤ p)] using
            hscale_pos (p - 1) (by omega) (by omega)
        refine ⟨⟨hyBar_pos p hkp hpn, hpos_p⟩, ?_⟩
        rw [hgt, hr_eq]; simpa only [one_mul, add_zero] using relApprox_mul hμ1
          (relApprox_scale3_sub hμ0 hμ1 hρ (p - 1) 3 0 2) (relApprox_refl μ (outBack.yBar p))
    have hy_rel : ∀ p, k ≤ p → p + 1 < n → RelApprox 4 μ (outBack.y p) (outHat.y p) :=
      fun p hkp hp1 ↦ by
        have hcs := givensQRData_c_s_eq_div_yBar (x := xBack x ρ)
          (by omega : k < p + 1) hp1 hxBar_pos
        have hr_eq := rHatFL_eq_scale_yBar hkp hp1 x hμ1 hρ (hz_eq (p + 1) (by omega) hp1).1
        have hpos := one_add_sub_pos hμ1 hρ p
        have hr_pos : 0 < rHatFL n x ρ (p + 1) := hr_eq ▸ hscale_pos p hkp hp1
        have hy_hat : outHat.y p = (x p / rHatFL n x ρ (p + 1)) * (1 + (ρ.sub p).pert 5) := by
          dsimp [outHat, givensQRDataFL]
          rw [ite_eq_left ⟨hkp, hp1⟩, ite_eq_left ⟨by omega, hp1⟩]
          change (if rHatFL n x ρ (p + 1) = 0 then 0 else
            flDiv (x p) (rHatFL n x ρ (p + 1)) ((ρ.sub p).pert 5)) = _
          rw [ite_eq_right hr_pos.ne', flDiv_def]
        let α : ℝ := ((1 + (ρ.sub p).pert 5) * Real.sqrt (1 + (ρ.sub p).pert 0)) /
          ((1 + (ρ.sub p).pert 4) * Real.sqrt (1 + (ρ.sub p).pert 1))
        have hy_eq : outHat.y p = α * outBack.y p := by
          rw [hy_hat, givensQRData_y_of_lt hkp hp1, hcs.2, hr_eq]
          dsimp [α, xBack, xBarBack]; rw [ite_eq_left hp1, Real.sqrt_div (hpos 1).le]
          have h0 := Real.sqrt_pos.mpr (hpos 0); have h1 := Real.sqrt_pos.mpr (hpos 1)
          have h2 := Real.sqrt_pos.mpr (hpos 2); have h3 := hpos 3; have h4 := hpos 4
          have hy := hyBar_pos (p + 1) (by omega) hp1; field_simp
        have hr1 := relApprox_one_add_sub hμ0 hμ1 hρ p
        have hs0 := relApprox_sqrt hμ0 hμ1 (hr1 0); rw [Real.sqrt_one] at hs0
        have hs1 := relApprox_sqrt hμ0 hμ1 (hr1 1); rw [Real.sqrt_one] at hs1
        have hn := relApprox_mul hμ1 (hr1 5) hs0; rw [one_mul] at hn
        have hd := relApprox_mul hμ1 (hr1 4) hs1; rw [one_mul] at hd
        have hα := relApprox_div hμ1 hn hd; rw [div_one, show 1 + 1 + (1 + 1) = 4 by norm_num] at hα
        have hm := relApprox_mul hμ1 hα (relApprox_refl μ (outBack.y p))
        rwa [one_mul, add_zero, ← hy_eq] at hm
    refine ⟨fun p hkp hpn ↦ (hyBar_rel p hkp hpn).1, fun p hkp hpn ↦ (hyBar_rel p hkp hpn).2,
      hy_rel, fun p hkp hpn ↦ ⟨?_, ?_⟩⟩
    · rw [flDiv_def, one_div, one_div]; exact relApprox_trans hμ1
        (relApprox_inv hμ1 (hyBar_rel p hkp hpn).2)
        (relApprox_one_round hμ0 hμ1 ((hρ.sub p).apply 6))
    · by_cases hp1 : p + 1 < n
      · rw [ite_eq_left hp1, flDiv_def]; exact relApprox_trans hμ1
          (relApprox_div hμ1 (hy_rel p hkp hp1) (hyBar_rel p hkp hpn).2)
          (relApprox_one_round hμ0 hμ1 ((hρ.sub p).apply 7))
      · rw [ite_eq_right hp1, show p = n - 1 by omega, givensQRData_y_last, zero_div]
        exact relApprox_mono (Nat.zero_le 8) hμ0 hμ1 (relApprox_refl μ 0)

/-- Minor-perturbation bridge from the backward elementary lower-bidiagonal inverse product to the
unperturbed inverse product on `[k, n)`. -/
theorem hasRelMinorPerturb_rangeProdDesc_elemLow_back {n k : ℕ} {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) {x xBar_back x_back : ℕ → ℝ}
    (hx_nn : ∀ p, k ≤ p → p < n → 0 ≤ x p)
    (hxBar_pos : ∀ p, k ≤ p → p < n → 0 < xBar_back p)
    (hxBar_rel : ∀ p, k ≤ p → p < n → RelApprox 4 μ 1 (xBar_back p))
    (hx_rel : ∀ p, k ≤ p → p < n → RelApprox 2 μ (x p) (x_back p)) :
    HasRelMinorPerturb (stepRelBound (6 * (n - k)) μ)
      (rangeProdDesc k n (fun p ↦ elemLow n p (1 / xBar_back p) (x_back p / xBar_back p)))
      (rangeProdDesc k n (fun p ↦ elemLow n p 1 (x p))) := by
  have hsum := hasRelMinorPerturb_rangeProdDesc_sum (n := n) (a := k) (b := n) hμ0 hμ1 (fun _ ↦ 6)
    (fun p hkp hpn ↦ isTotallyNonnegRect_elemLow n p
      (div_nonneg zero_le_one (hxBar_pos p hkp hpn).le)
      (div_nonneg (relApprox_nonneg hμ1 (hx_nn p hkp hpn) (hx_rel p hkp hpn))
        (hxBar_pos p hkp hpn).le))
    (fun p hkp hpn ↦ by
      have hbar_inv : RelApprox 6 μ (1 / xBar_back p) 1 := by
        simpa using relApprox_mono (by omega : 4 ≤ 6) hμ0 hμ1
          (relApprox_inv hμ1 (relApprox_symm hμ1 (hxBar_rel p hkp hpn)))
      have hoff : RelApprox 6 μ (x_back p / xBar_back p) (x p) := by
        have h := relApprox_div hμ1 (relApprox_symm hμ1 (hx_rel p hkp hpn))
          (relApprox_symm hμ1 (hxBar_rel p hkp hpn))
        simpa [show (2 : ℕ) + 4 = 6 by norm_num] using h
      exact hasRelMinorPerturb_elemLow_rel n p hμ0 hμ1 hbar_inv hoff)
  rwa [show (∑ _p ∈ Finset.Ico k n, 6) = 6 * (n - k) by
    rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_comm]] at hsum

/-- Transpose minor-perturbation bridge from the backward elementary upper-bidiagonal inverse
product to the unperturbed inverse product on `[k, n)`. -/
theorem hasRelMinorPerturb_rangeProdAsc_elemUpp_back {n k : ℕ} {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) {x xBar_back x_back : ℕ → ℝ}
    (hx_nn : ∀ p, k ≤ p → p < n → 0 ≤ x p)
    (hxBar_pos : ∀ p, k ≤ p → p < n → 0 < xBar_back p)
    (hxBar_rel : ∀ p, k ≤ p → p < n → RelApprox 4 μ 1 (xBar_back p))
    (hx_rel : ∀ p, k ≤ p → p < n → RelApprox 2 μ (x p) (x_back p)) :
    HasRelMinorPerturb (stepRelBound (6 * (n - k)) μ)
      (rangeProdAsc k n (fun p ↦ elemUpp n p (1 / xBar_back p) (x_back p / xBar_back p)))
      (rangeProdAsc k n (fun p ↦ elemUpp n p 1 (x p))) := by
  rw [← hasRelMinorPerturb_transpose_iff, transpose_rangeProdAsc, transpose_rangeProdAsc]
  simp only [transpose_elemUpp]
  exact hasRelMinorPerturb_rangeProdDesc_elemLow_back hμ0 hμ1 hx_nn hxBar_pos hxBar_rel hx_rel

end GivensQRFL

/-! ### 4. Floating-Point Zero-Column Bulge Chasing (`chaseZeroColFL`) -/

section ChaseZeroColFL

/-- Single floating-point bulge-chasing reflection step `(r, c, s)` on `(dp, b)` using
perturbations `0..5` of `ρ`. -/
def chaseZeroColStepFL (dp b : ℝ) (ρ : RoundEnv) : ℝ × ℝ × ℝ :=
  let r := flSqrt (flAdd (flMul dp dp (ρ.pert 0))
    (flMul b b (ρ.pert 1)) (ρ.pert 2)) (ρ.pert 3)
  (r, if r = 0 then 1 else flDiv dp r (ρ.pert 4), if r = 0 then 0 else flDiv b r (ρ.pert 5))

/-- Definitional expansion of `chaseZeroColStepFL`. -/
theorem chaseZeroColStepFL_def (dp b : ℝ) (ρ : RoundEnv) :
    chaseZeroColStepFL dp b ρ =
      let r := flSqrt (flAdd (flMul dp dp (ρ.pert 0))
        (flMul b b (ρ.pert 1)) (ρ.pert 2)) (ρ.pert 3)
      (r, if r = 0 then 1 else flDiv dp r (ρ.pert 4),
        if r = 0 then 0 else flDiv b r (ρ.pert 5)) := by rfl

@[simp]
theorem chaseZeroColStepFL_zero (dp b : ℝ) :
    chaseZeroColStepFL dp b RoundEnv.zero = chaseZeroColStep dp b := by
  simp [chaseZeroColStepFL_def, chaseZeroColStep_def, sq]

/-- Structural downward recursion for floating-point zero-column bulge chasing from `k < t` down
to `0`. -/
def chaseZeroColLoopFL (t : ℕ) :
    ∀ (k : ℕ), k < t → (Fin t → ℝ) → (Fin t → ℝ) → ℝ → RoundEnv → (Fin t → ℝ) × (Fin t → ℝ)
  | 0, hk, d, e, b, ρ =>
    let p0 : Fin t := ⟨0, hk⟩
    let (r, _, _) := chaseZeroColStepFL (d p0) b (ρ.sub 0)
    (Function.update d p0 r, e)
  | k' + 1, hk, d, e, b, ρ =>
    let pk : Fin t := ⟨k' + 1, hk⟩
    let pk' : Fin t := ⟨k', by omega⟩
    let ρk := ρ.sub (k' + 1)
    let (r, c, s) := chaseZeroColStepFL (d pk) b ρk
    chaseZeroColLoopFL t k' (by omega)
      (Function.update d pk r) (Function.update e pk' (flMul c (e pk') (ρk.pert 6)))
      (flMul s (e pk') (ρk.pert 7)) ρ

/-- Floating-point zero-column bulge-chasing routine updating `(d, e)` across `p = t - 1` down to
`0`. -/
def chaseZeroColFL (t : ℕ) (d e : Fin t → ℝ) (ρ : RoundEnv) : (Fin t → ℝ) × (Fin t → ℝ) :=
  if ht : 0 < t then
    chaseZeroColLoopFL t (t - 1) (by omega) d
      (Function.update e ⟨t - 1, by omega⟩ 0) (e ⟨t - 1, by omega⟩) ρ
  else (d, e)

/-- Definitional expansion of `chaseZeroColFL`. -/
theorem chaseZeroColFL_def (t : ℕ) (d e : Fin t → ℝ) (ρ : RoundEnv) :
    chaseZeroColFL t d e ρ =
      if ht : 0 < t then
        chaseZeroColLoopFL t (t - 1) (by omega) d
          (Function.update e ⟨t - 1, by omega⟩ 0) (e ⟨t - 1, by omega⟩) ρ
      else (d, e) := by rfl

@[simp]
theorem chaseZeroColFL_zero (d e : Fin 0 → ℝ) (ρ : RoundEnv) :
    chaseZeroColFL 0 d e ρ = (d, e) := by rfl

private lemma chaseZeroColLoopFL_zero_eq (n_K t : ℕ) (ht1 : t + 1 ≤ n_K) :
    ∀ (k : ℕ) (hk : k < t) (d e : Fin t → ℝ) (b : ℝ) (R : Matrix (Fin n_K) (Fin n_K) ℝ),
      chaseZeroColLoopFL t k hk d e b RoundEnv.zero =
        ((chaseZeroColLoop n_K t ht1 k hk d e b R).1,
          (chaseZeroColLoop n_K t ht1 k hk d e b R).2.1)
  | 0, hk, d, e, b, _ => by
    rw [chaseZeroColLoop_zero]; dsimp only [chaseZeroColLoopFL]
    rw [RoundEnv.sub_zero, chaseZeroColStepFL_zero]
  | k' + 1, hk, d, e, b, _ => by
    rw [chaseZeroColLoop_succ]; dsimp only [chaseZeroColLoopFL]
    rw [RoundEnv.sub_zero, chaseZeroColStepFL_zero]
    rcases chaseZeroColStep (d ⟨k' + 1, hk⟩) b with ⟨r, c, s⟩
    simp only [RoundEnv.zero_pert, flMul_zero_pert]
    exact chaseZeroColLoopFL_zero_eq n_K t ht1 k' (by omega) _ _ _ _

/-- At `RoundEnv.zero`, `chaseZeroColFL t d e RoundEnv.zero` agrees with the `(d', e')` output of
exact `chaseZeroCol n_K t ht1 d e`. -/
theorem chaseZeroColFL_zero_eq (n_K t : ℕ) (ht1 : t + 1 ≤ n_K) (d e : Fin t → ℝ) :
    chaseZeroColFL t d e RoundEnv.zero =
      ((chaseZeroCol n_K t ht1 d e).1, (chaseZeroCol n_K t ht1 d e).2.1) := by
  rw [chaseZeroColFL_def, chaseZeroCol_def]
  split_ifs with ht
  · exact chaseZeroColLoopFL_zero_eq n_K t ht1 (t - 1) (by omega) d _ _ 1
  · rfl

private lemma relApprox_sqrt_pair {ρ : RoundEnv} {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hρ : ρ.BoundedBy μ) (i j : ℕ) :
    RelApprox 1 μ 1 (Real.sqrt ((1 + ρ.pert i) * (1 + ρ.pert j))) := by
  have hi : RelApprox 1 μ 1 (1 + ρ.pert i) := by
    simpa only [one_mul] using relApprox_one_round (x := 1) hμ0 hμ1 (hρ.apply i)
  have hj : RelApprox 1 μ 1 (1 + ρ.pert j) := by
    simpa only [one_mul] using relApprox_one_round (x := 1) hμ0 hμ1 (hρ.apply j)
  obtain ⟨α, hlo, hhi, heq⟩ := (relApprox_def 2 μ 1 _).mp (by
    simpa only [one_mul] using relApprox_mul hμ1 hi hj)
  have h1s : 0 < 1 - μ := by linarith
  refine (relApprox_def 1 μ 1 _).mpr ⟨Real.sqrt α, ?_, ?_, by rw [mul_one, heq, mul_one]⟩
  · rw [pow_one, ← Real.sqrt_sq h1s.le]; exact Real.sqrt_le_sqrt hlo
  · rw [pow_one, ← Real.sqrt_sq (inv_nonneg.mpr h1s.le)]; exact Real.sqrt_le_sqrt hhi

/-- Single-step floating-point error propagation for `chaseZeroColStepFL` when `dp > 0` is exact
and `bHat` is a `K`-step relative approximation of `b ≥ 0`. -/
theorem chaseZeroColStepFL_rel {K : ℕ} {μ dp b bHat : ℝ} {ρ : RoundEnv}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ)
    (hdp : 0 < dp) (hb : 0 ≤ b) (hb_rel : RelApprox K μ b bHat) :
    let (r, c, s) := chaseZeroColStep dp b
    let (rHat, cHat, sHat) := chaseZeroColStepFL dp bHat ρ
    0 < rHat ∧ RelApprox (K + 3) μ r rHat ∧ RelApprox (K + 4) μ c cHat ∧
      RelApprox (K + 6) μ s sHat := by
  rw [chaseZeroColStep_def]; dsimp only [chaseZeroColStepFL]
  have ht_pos : ∀ j, 0 < 1 + ρ.pert j := fun j ↦ by linarith [neg_le_abs (ρ.pert j), hρ.apply j]
  have ht_rel : ∀ j, RelApprox 1 μ 1 (1 + ρ.pert j) := fun j ↦ by
    simpa only [one_mul] using relApprox_one_round (x := 1) hμ0 hμ1 (hρ.apply j)
  let u := Real.sqrt ((1 + ρ.pert 0) * (1 + ρ.pert 2))
  let v := Real.sqrt ((1 + ρ.pert 1) * (1 + ρ.pert 2))
  let dp₁ := dp * u; let b₁ := bHat * v
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (mul_pos (ht_pos 0) (ht_pos 2))
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (mul_pos (ht_pos 1) (ht_pos 2))
  have hadd_eq : flAdd (flMul dp dp (ρ.pert 0)) (flMul bHat bHat (ρ.pert 1)) (ρ.pert 2) =
      dp₁ ^ 2 + b₁ ^ 2 := by
    rw [flAdd_def, flMul_def, flMul_def]; dsimp only [dp₁, b₁]
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg (ht_pos 0).le (ht_pos 2).le),
      Real.sq_sqrt (mul_nonneg (ht_pos 1).le (ht_pos 2).le)]; ring
  rw [hadd_eq]
  set r := Real.sqrt (dp ^ 2 + b ^ 2); set r₀ := Real.sqrt (dp₁ ^ 2 + b₁ ^ 2)
  set rHat := flSqrt (dp₁ ^ 2 + b₁ ^ 2) (ρ.pert 3)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hdp₁_pos : 0 < dp₁ := mul_pos hdp hu_pos
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (by positivity)
  have hrHat_eq : rHat = r₀ * (1 + ρ.pert 3) := flSqrt_def _ _
  have hrHat_pos : 0 < rHat := hrHat_eq ▸ mul_pos hr₀_pos (ht_pos 3)
  rw [ite_eq_right hr_pos.ne', ite_eq_right hr_pos.ne',
    ite_eq_right hrHat_pos.ne', ite_eq_right hrHat_pos.ne']
  have hdp₁_rel : RelApprox 1 μ dp dp₁ := by
    simpa [dp₁] using relApprox_mul hμ1 (relApprox_refl μ dp) (relApprox_sqrt_pair hμ0 hμ1 hρ 0 2)
  have hb₁_rel : RelApprox (K + 1) μ b b₁ := by
    simpa [b₁] using relApprox_mul hμ1 hb_rel (relApprox_sqrt_pair hμ0 hμ1 hρ 1 2)
  have hr_hyp_l := relApprox_hypot_left hμ0 hμ1 hdp.le hb hdp₁_rel
  have hr₀_rel : RelApprox (1 + (K + 1)) μ r r₀ :=
    relApprox_trans hμ1 hr_hyp_l (relApprox_hypot_right hμ0 hμ1 hdp₁_pos.le hb hb₁_rel)
  have hr_rel : RelApprox (K + 3) μ r rHat := by
    have h := relApprox_mul hμ1 hr₀_rel (ht_rel 3)
    rwa [mul_one, ← hrHat_eq, show 1 + (K + 1) + 1 = K + 3 by omega] at h
  have hc_rel : RelApprox (K + 4) μ (dp / r) (flDiv dp rHat (ρ.pert 4)) := by
    rw [flDiv_def]
    have h := relApprox_mul hμ1 (relApprox_div hμ1 (relApprox_refl μ dp) hr_rel) (ht_rel 4)
    rwa [mul_one, zero_add] at h
  have hs_mid : RelApprox 1 μ (b / r) (b / Real.sqrt (dp₁ ^ 2 + b ^ 2)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    simpa only [zero_add] using relApprox_mul hμ1 (relApprox_refl μ b) (relApprox_inv hμ1 hr_hyp_l)
  have hs₀_rel : RelApprox (1 + (K + 1)) μ (b / r) (b₁ / r₀) :=
    relApprox_trans hμ1 hs_mid (relApprox_hypot_div_right hμ0 hμ1 hdp₁_pos.le hb hb₁_rel)
  have hs_scale : RelApprox (1 + (1 + 1)) μ 1 ((1 + ρ.pert 5) / (v * (1 + ρ.pert 3))) := by
    have h := relApprox_div hμ1 (ht_rel 5)
      (relApprox_mul hμ1 (relApprox_sqrt_pair hμ0 hμ1 hρ 1 2) (ht_rel 3))
    rwa [mul_one, div_one] at h
  have hs_rel : RelApprox (K + 6) μ (b / r) (flDiv bHat rHat (ρ.pert 5)) := by
    have hs_eq : flDiv bHat rHat (ρ.pert 5) =
        (b₁ / r₀) * ((1 + ρ.pert 5) / (v * (1 + ρ.pert 3))) := by
      rw [flDiv_def, hrHat_eq]; dsimp only [b₁]
      field_simp [hv_pos.ne', hr₀_pos.ne', (ht_pos 3).ne']
    rw [hs_eq]
    have h := relApprox_mul hμ1 hs₀_rel hs_scale; rw [mul_one] at h
    exact relApprox_mono (by omega : 1 + (K + 1) + (1 + (1 + 1)) ≤ K + 6) hμ0 hμ1 h
  exact ⟨hrHat_pos, hr_rel, hc_rel, hs_rel⟩

private lemma forall_update_pos {n : ℕ} {f : Fin n → ℝ} (hf : ∀ q, 0 < f q) (p : Fin n) {v : ℝ}
    (hv : 0 < v) (q : Fin n) : 0 < Function.update f p v q := by
  by_cases hq : q = p
  · subst hq; simp [hv]
  · simp [hq, hf q]

private lemma forall_update_nonneg {n : ℕ} {f : Fin n → ℝ} (hf : ∀ q, 0 ≤ f q) (p : Fin n)
    {v : ℝ} (hv : 0 ≤ v) (q : Fin n) : 0 ≤ Function.update f p v q := by
  by_cases hq : q = p
  · subst hq; simp [hv]
  · simp [hq, hf q]

private lemma chaseZeroColLoopFL_spec (n_K t : ℕ) (ht1 : t + 1 ≤ n_K) {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) {ρ : RoundEnv} (hρ : ρ.BoundedBy μ) :
    ∀ (k : ℕ) (hk : k < t) (d e d_fl e_fl : Fin t → ℝ) (b bHat : ℝ)
      (R : Matrix (Fin n_K) (Fin n_K) ℝ),
      (∀ q, 0 < d q) → (∀ q, 0 < d_fl q) →
      (∀ q, 0 ≤ e q) → (∀ q, 0 ≤ e_fl q) →
      e ⟨t - 1, by omega⟩ = 0 → e_fl ⟨t - 1, by omega⟩ = 0 → 0 ≤ b →
      (∀ q : Fin t, (q : ℕ) ≤ k → d_fl q = d q) →
      (∀ q : Fin t, (q : ℕ) < k → e_fl q = e q) →
      (∀ q : Fin t, k < (q : ℕ) → RelApprox (7 * (t - (q : ℕ))) μ (d q) (d_fl q)) →
      (∀ q : Fin t, k ≤ (q : ℕ) → RelApprox (7 * (t - (q : ℕ))) μ (e q) (e_fl q)) →
      RelApprox (7 * (t - 1 - k)) μ b bHat →
      let (d', e', _) := chaseZeroColLoop n_K t ht1 k hk d e b R
      let (dHat, eHat) := chaseZeroColLoopFL t k hk d_fl e_fl bHat ρ
      (∀ q, 0 < dHat q) ∧ (∀ q, 0 ≤ eHat q) ∧ eHat ⟨t - 1, by omega⟩ = 0 ∧
        (∀ q : Fin t, RelApprox (7 * (t - (q : ℕ))) μ (d' q) (dHat q)) ∧
        (∀ q : Fin t, RelApprox (7 * (t - (q : ℕ))) μ (e' q) (eHat q))
  | 0, hk, d, e, d_fl, e_fl, b, bHat, _, hd, hd_fl, _, he_fl, _, he_fl_last, hb,
      hd_pre, _, hd_suf, he_suf, hb_rel => by
    rw [chaseZeroColLoop_zero]; dsimp only [chaseZeroColLoopFL]
    rw [hd_pre ⟨0, hk⟩ le_rfl]
    have hstep := chaseZeroColStepFL_rel (ρ := ρ.sub 0) hμ0 hμ1 (hρ.sub 0) (hd ⟨0, hk⟩) hb hb_rel
    rcases hst : chaseZeroColStep (d ⟨0, hk⟩) b with ⟨r, c, s⟩
    rcases hst_fl : chaseZeroColStepFL (d ⟨0, hk⟩) bHat (ρ.sub 0) with ⟨rHat, cHat, sHat⟩
    rw [hst] at hstep; rw [hst_fl] at hstep; rcases hstep with ⟨hrHat_pos, hr_rel, _, _⟩
    dsimp only
    refine ⟨forall_update_pos hd_fl ⟨0, hk⟩ hrHat_pos, he_fl, he_fl_last, fun q ↦ ?_,
      fun q ↦ he_suf q (Nat.zero_le _)⟩
    by_cases hq : q = ⟨0, hk⟩
    · subst hq; simp only [Function.update_self]
      exact relApprox_mono (by dsimp; omega) hμ0 hμ1 hr_rel
    · simp only [Function.update_of_ne hq]
      exact hd_suf q (Nat.pos_of_ne_zero fun h ↦ hq (Fin.ext h))
  | k' + 1, hk, d, e, d_fl, e_fl, b, bHat, _, hd, hd_fl, he, he_fl, he_last, he_fl_last, hb,
      hd_pre, he_pre, hd_suf, he_suf, hb_rel => by
    rw [chaseZeroColLoop_succ]; dsimp only [chaseZeroColLoopFL]
    let pk : Fin t := ⟨k' + 1, hk⟩; let pk' : Fin t := ⟨k', by omega⟩; let ρk := ρ.sub (k' + 1)
    rw [hd_pre pk le_rfl, he_pre pk' (by dsimp [pk']; omega)]
    have hstep := chaseZeroColStepFL_rel (ρ := ρk) hμ0 hμ1 (hρ.sub (k' + 1)) (hd pk) hb hb_rel
    have hprops := chaseZeroColStep_props (dp := d pk) (b := b)
    rcases hst : chaseZeroColStep (d pk) b with ⟨r, c, s⟩
    rcases hst_fl : chaseZeroColStepFL (d pk) bHat ρk with ⟨rHat, cHat, sHat⟩
    rw [hst] at hprops hstep; rw [hst_fl] at hstep
    rcases hstep with ⟨hrHat_pos, hr_rel, hc_rel, hs_rel⟩
    rcases hprops with ⟨_, _, _, hr_pos, hc_nn, hs_nn⟩
    dsimp only
    have hpk'_ne : pk' ≠ ⟨t - 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp [pk'] at this; omega
    have he_mul_rel : RelApprox (7 * (t - 1 - (k' + 1)) + 5) μ (c * e pk')
        (flMul cHat (e pk') (ρk.pert 6)) := by
      rw [flMul_def]
      have h := relApprox_mul hμ1 (relApprox_mul hμ1 hc_rel (relApprox_refl μ (e pk')))
        (relApprox_one_round (x := 1) hμ0 hμ1 ((hρ.sub (k' + 1)).apply 6))
      rwa [mul_one, add_zero, one_mul] at h
    have hb_mul_rel : RelApprox (7 * (t - 1 - k')) μ (s * e pk')
        (flMul sHat (e pk') (ρk.pert 7)) := by
      rw [flMul_def]
      have h := relApprox_mul hμ1 (relApprox_mul hμ1 hs_rel (relApprox_refl μ (e pk')))
        (relApprox_one_round (x := 1) hμ0 hμ1 ((hρ.sub (k' + 1)).apply 7))
      rwa [mul_one, add_zero, one_mul,
        show 7 * (t - 1 - (k' + 1)) + 6 + 1 = 7 * (t - 1 - k') by omega] at h
    refine chaseZeroColLoopFL_spec n_K t ht1 hμ0 hμ1 hρ k' (by omega) _ _ _ _ _ _ _
      (forall_update_pos hd pk (hr_pos (hd pk))) (forall_update_pos hd_fl pk hrHat_pos)
      (forall_update_nonneg he pk' (mul_nonneg (hc_nn (hd pk).le) (he pk')))
      (forall_update_nonneg he_fl pk' (flMul_nonneg (relApprox_nonneg hμ1 (hc_nn (hd pk).le) hc_rel)
        (he pk') ((hρ.sub (k' + 1)).apply 6) hμ1))
      (by rw [Function.update_of_ne hpk'_ne.symm, he_last])
      (by rw [Function.update_of_ne hpk'_ne.symm, he_fl_last]) (mul_nonneg (hs_nn hb) (he pk'))
      (fun q hq ↦ by
        have hne : q ≠ pk := fun h ↦ by have := congrArg Fin.val h; dsimp [pk] at this; omega
        rw [Function.update_of_ne hne, Function.update_of_ne hne]; exact hd_pre q (by omega))
      (fun q hq ↦ by
        have hne : q ≠ pk' := fun h ↦ by have := congrArg Fin.val h; dsimp [pk'] at this; omega
        rw [Function.update_of_ne hne, Function.update_of_ne hne]; exact he_pre q (by omega))
      (fun q hq ↦ if hq_pk : q = pk then by
          subst hq_pk; simp only [pk, Function.update_self]
          exact relApprox_mono (by omega) hμ0 hμ1 hr_rel
        else by
          have hne : q ≠ (⟨k' + 1, hk⟩ : Fin t) := hq_pk
          simp only [Function.update_of_ne hne]
          exact hd_suf q (by have : (q : ℕ) ≠ k' + 1 := fun h ↦ hq_pk (Fin.ext h); omega))
      (fun q hq ↦ if hq_pk' : q = pk' then by
          subst hq_pk'; simp only [pk', Function.update_self]
          exact relApprox_mono (by omega) hμ0 hμ1 he_mul_rel
        else by
          have hne : q ≠ (⟨k', by omega⟩ : Fin t) := hq_pk'
          simp only [Function.update_of_ne hne]
          exact he_suf q (by have : (q : ℕ) ≠ k' := fun h ↦ hq_pk' (Fin.ext h); omega))
      hb_mul_rel

/-- **Floating-point accuracy and positivity specification for `chaseZeroColFL`.** Under
`0 ≤ μ < 1`, `ρ.BoundedBy μ`, `hd : ∀ p, 0 < d p`, and `he : ∀ p, 0 ≤ e p`, `chaseZeroColFL`
preserves positivity `dHat > 0`, nonnegativity `eHat ≥ 0`, and vanishing terminal coupling
`eHat ⟨t - 1, _⟩ = 0`, achieves `RelApprox (8 * (t - p)) μ` entrywise relative to exact
`chaseZeroCol`, and induces `stepRelBound (8 * t * t) μ` relative compound-minor perturbations on
both `deflateStageMatrix` and `Matrix.upperBidiag` (`arXiv:2510.10502v1`, Section 4.3, lines
896–908). -/
theorem chaseZeroColFL_spec {n_K t : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    {ρ : RoundEnv} (hρ : ρ.BoundedBy μ) (ht1 : t + 1 ≤ n_K)
    {d e : Fin t → ℝ} (hd : ∀ p, 0 < d p) (he : ∀ p, 0 ≤ e p) :
    let (d', e', _) := chaseZeroCol n_K t ht1 d e
    let (dHat, eHat) := chaseZeroColFL t d e ρ
    ((∀ p, 0 < dHat p) ∧ (∀ p, 0 ≤ eHat p) ∧ (∀ ht : 0 < t, eHat ⟨t - 1, by omega⟩ = 0)) ∧
      (∀ p : Fin t, RelApprox (8 * (t - (p : ℕ))) μ (d' p) (dHat p) ∧
        RelApprox (8 * (t - (p : ℕ))) μ (e' p) (eHat p)) ∧
      (∀ {n₀ n_K' n' m' : ℕ} (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K')
        {A_trail : Matrix (Fin n') (Fin m') ℝ}, A_trail.IsTotallyNonnegRect →
          HasRelMinorPerturb (stepRelBound (8 * t * t) μ)
            (deflateStageMatrix n₀ n_K' t n' m' htn htm d' e' A_trail)
            (deflateStageMatrix n₀ n_K' t n' m' htn htm dHat eHat A_trail)) ∧
      HasRelMinorPerturb (stepRelBound (8 * t * t) μ)
        (Matrix.upperBidiag d' (fun p : Fin (t - 1) ↦ e' ⟨p, by omega⟩))
        (Matrix.upperBidiag dHat (fun p : Fin (t - 1) ↦ eHat ⟨p, by omega⟩)) := by
  have hexact := chaseZeroCol_spec (n₀ := t) (n_K := n_K) (t := t) (n' := 0) (m' := 0)
    (by omega) (by omega) ht1 d e 0 hd he (fun _ hm' ↦ absurd hm' (lt_irrefl 0))
  rcases hch : chaseZeroCol n_K t ht1 d e with ⟨d', e', R_chase⟩
  rcases hfl : chaseZeroColFL t d e ρ with ⟨dHat, eHat⟩
  rw [hch] at hexact; dsimp only at hexact ⊢
  have h12 : ((∀ p, 0 < dHat p) ∧ (∀ p, 0 ≤ eHat p) ∧
      (∀ ht : 0 < t, eHat ⟨t - 1, by omega⟩ = 0)) ∧
      (∀ p : Fin t, RelApprox (8 * (t - (p : ℕ))) μ (d' p) (dHat p) ∧
        RelApprox (8 * (t - (p : ℕ))) μ (e' p) (eHat p)) := by
    by_cases ht : 0 < t
    · rw [chaseZeroCol_def, dite_eq_left ht] at hch
      rw [chaseZeroColFL_def, dite_eq_left ht] at hfl
      have hloop := chaseZeroColLoopFL_spec n_K t ht1 hμ0 hμ1 hρ (t - 1) (by omega)
        d (Function.update e ⟨t - 1, by omega⟩ 0) d (Function.update e ⟨t - 1, by omega⟩ 0)
        (e ⟨t - 1, by omega⟩) (e ⟨t - 1, by omega⟩) 1 hd hd
        (forall_update_nonneg he ⟨t - 1, by omega⟩ le_rfl)
        (forall_update_nonneg he ⟨t - 1, by omega⟩ le_rfl)
        (by simp) (by simp) (he _) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun q hq ↦ absurd hq (by omega))
        (fun q hq ↦ by
          have hfin : q = ⟨t - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hfin, Function.update_self]
          exact relApprox_mono (Nat.zero_le _) hμ0 hμ1 (relApprox_refl μ 0))
        (by rw [Nat.sub_self, Nat.mul_zero]; exact relApprox_refl μ _)
      rcases hlex : chaseZeroColLoop n_K t ht1 (t - 1) (by omega) d
        (Function.update e ⟨t - 1, by omega⟩ 0) (e ⟨t - 1, by omega⟩) 1 with ⟨d'', e'', R''⟩
      rw [hlex] at hch hloop; rw [hfl] at hloop; dsimp only at hloop
      have hd_eq : d'' = d' := (Prod.mk.inj hch).1
      have he_eq : e'' = e' := (Prod.mk.inj (Prod.mk.inj hch).2).1
      subst hd_eq he_eq; rcases hloop with ⟨hdHat, heHat, heHat_last, hd_rel7, he_rel7⟩
      exact ⟨⟨hdHat, heHat, fun _ ↦ heHat_last⟩, fun p ↦
        ⟨relApprox_mono (by omega : 7 * (t - (p : ℕ)) ≤ 8 * (t - (p : ℕ))) hμ0 hμ1 (hd_rel7 p),
         relApprox_mono (by omega : 7 * (t - (p : ℕ)) ≤ 8 * (t - (p : ℕ))) hμ0 hμ1 (he_rel7 p)⟩⟩
    · rw [chaseZeroCol_def, dite_eq_right ht] at hch
      rw [chaseZeroColFL_def, dite_eq_right ht] at hfl
      have hd_eq : d = d' := (Prod.mk.inj hch).1
      have he_eq : e = e' := (Prod.mk.inj (Prod.mk.inj hch).2).1
      have hdH_eq : d = dHat := (Prod.mk.inj hfl).1
      have heH_eq : e = eHat := (Prod.mk.inj hfl).2
      subst hd_eq he_eq hdH_eq heH_eq
      exact ⟨⟨hd, he, fun h ↦ absurd h ht⟩, fun p ↦ absurd p.2 (by omega)⟩
  have hstage : ∀ {n₀ n_K' n' m' : ℕ} (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K')
      {A_trail : Matrix (Fin n') (Fin m') ℝ}, A_trail.IsTotallyNonnegRect →
        HasRelMinorPerturb (stepRelBound (8 * t * t) μ)
          (deflateStageMatrix n₀ n_K' t n' m' htn htm d' e' A_trail)
          (deflateStageMatrix n₀ n_K' t n' m' htn htm dHat eHat A_trail) := by
    intro n₀ n_K' n' m' htn htm A_trail hA_cn
    have hpert := hasRelMinorPerturb_deflateStageMatrix hμ0 hμ1 htn htm
      (fun p ↦ (hexact.2.1 p).le) hexact.2.2.1 hA_cn
      (fun p ↦ relApprox_mono (by omega : 8 * (t - (p : ℕ)) ≤ 8 * t) hμ0 hμ1 (h12.2 p).1)
      (fun p ↦ relApprox_mono (by omega : 8 * (t - (p : ℕ)) ≤ 8 * t) hμ0 hμ1 (h12.2 p).2)
      (k_A := 0) (by rw [stepRelBound_zero_left]; exact HasRelMinorPerturb.refl le_rfl A_trail)
    rwa [zero_add] at hpert
  have hA0 : (0 : Matrix (Fin 0) (Fin 0) ℝ).IsTotallyNonnegRect := by
    rw [isTotallyNonnegRect_iff_forall_orderEmb]; intro p α _
    cases p with | zero => simp | succ k => exact Fin.elim0 (α 0)
  have h0 := hstage (n₀ := t) (n_K' := t) (n' := 0) (m' := 0) (by omega) (by omega) hA0
  have hd1 := (deflateStageMatrix_done (n₀ := t) (n_K := t) (t := t) (n' := 0) (m' := 0)
    (by omega) (by omega) d' e' 0 (Or.inl rfl) hexact.2.2.2.1).1
  have hd2 := (deflateStageMatrix_done (n₀ := t) (n_K := t) (t := t) (n' := 0) (m' := 0)
    (by omega) (by omega) dHat eHat 0 (Or.inl rfl) h12.1.2.2).1
  have hsub := h0.submatrix (Fin.castLEOrderEmb (le_refl t)) (Fin.castLEOrderEmb (le_refl t))
  change HasRelMinorPerturb _
    ((deflateStageMatrix t t t 0 0 (by omega) (by omega) d' e' 0).submatrix
      (Fin.castLE (le_refl t)) (Fin.castLE (le_refl t)))
    ((deflateStageMatrix t t t 0 0 (by omega) (by omega) dHat eHat 0).submatrix
      (Fin.castLE (le_refl t)) (Fin.castLE (le_refl t))) at hsub
  rw [hd1, hd2] at hsub
  exact ⟨h12.1, h12.2, hstage, hsub⟩

end ChaseZeroColFL

end

end Papers.arxiv_2510_10502
