module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zdzislaw Burda, Desmond A. Johnston,
   "Partition Function Zeros of Paths and Normalization Zeros of ASEPS", arXiv:2501.14953 (v1),
   https://arxiv.org/abs/2501.14953v1, DOI: https://doi.org/10.3390/e27020183. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14953.Defs
public import Mathlib.MeasureTheory.Integral.CircleIntegral

import Papers.arxiv_2501_14953.AsepSteadyState
import Papers.arxiv_2501_14953.DyckLimits
import Papers.arxiv_2501_14953.DyckPaths
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# ASEP Exact Normalization, Dyck Convolution, and Contour Representation

Formalization of the Dyck-walk equivalence and contour-integral representation for the
open-boundary TASEP steady-state normalization $Z_N(\alpha, \beta)$ from Section 6 of
`arXiv:2501.14953v1` (Equations (57)--(59)):

1. **Symmetry, base case, difference quotient, and positivity (Eq. (57))**:
   `asepNormPoly_symm`, `asepNormPoly_one`, `asepNormPoly_eq_diff`,
   `asepNormPoly_im_zero_ofReal`, `asepNormPoly_pos`.
2. **Dyck-walk convolution equivalence (Eqs. (57)--(58))**:
   `dyck_convolution_eq_ballotTriangle`, `asepNormPoly_eq_dyck_conv`,
   `asepNormPoly_re_eq_dyck_conv`.
3. **Grand-canonical generating function and contour integral (Eqs. (58)--(59))**:
   `hasSum_asepNormPoly_eq_grandCanonical`, `asepNormPoly_circleIntegral` on the full
   non-vacuous analyticity disc `‖z‖ < min (asepConvRadius α) (asepConvRadius β)` for all
   nonzero `α, β : ℂ`.

## Source correspondence

- `arxiv-final.tex` (`arXiv:2501.14953v1`), Section 6,
  Equations (57) `\label{asepZ}`, (58) `\label{xaxb}`, and (59) `\label{abzeros}`
  (lines 638--685).
-/

public section

namespace Papers.arxiv_2501_14953

open scoped BigOperators NNReal ENNReal Topology
open Filter MeasureTheory

/-! ### 1. Symmetry, Difference Quotient, and Positivity of `Z_N(α, β)` -/

/-- Symmetry `Z_N(α, β) = Z_N(β, α)` of the ASEP normalization polynomial. -/
theorem asepNormPoly_symm (N : ℕ) (α β : ℂ) :
    asepNormPoly N α β = asepNormPoly N β α := by
  rw [asepNormPoly_def, asepNormPoly_def]
  refine Finset.sum_congr rfl fun p _ ↦ congr_arg _ ?_
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show p + 1 - 1 - k = p - k by omega, show p - (p - k) = k by omega, mul_comm]

/-- Single-site normalization `Z_1(α, β) = α⁻¹ + β⁻¹` (Eq. (57)). -/
theorem asepNormPoly_one (α β : ℂ) : asepNormPoly 1 α β = α⁻¹ + β⁻¹ := by
  rw [asepNormPoly_def, Finset.Icc_self, Finset.sum_singleton, ballotTriangle_diag le_rfl,
    Nat.cast_one, one_mul, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, pow_zero, pow_one, one_mul, mul_one, Nat.sub_self]
  ring

/-- Difference-quotient form of `Z_N(α, β)` for `α ≠ β` (Equation (57) `\label{asepZ}` of
`arXiv:2501.14953v1`). -/
theorem asepNormPoly_eq_diff (N : ℕ) {α β : ℂ} (hαβ : α ≠ β) :
    asepNormPoly N α β =
      ∑ p ∈ Finset.Icc 1 N,
        (ballotTriangle N p : ℂ) * ((β⁻¹ ^ (p + 1) - α⁻¹ ^ (p + 1)) / (β⁻¹ - α⁻¹)) := by
  have hne : β⁻¹ - α⁻¹ ≠ 0 := fun h0 ↦ hαβ (inv_injective (sub_eq_zero.mp h0).symm)
  rw [asepNormPoly_def]
  refine Finset.sum_congr rfl fun p _ ↦ congr_arg _ ?_
  rw [eq_div_iff hne, ← Finset.sum_range_reflect]
  convert geom_sum₂_mul β⁻¹ α⁻¹ (p + 1) using 2
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show p + 1 - 1 - k = p - k by omega, show p - (p - k) = k by omega, mul_comm]

/-- Vanishing imaginary part of `asepNormPoly N α β` for real parameters `α, β : ℝ`. -/
theorem asepNormPoly_im_zero_ofReal {N : ℕ} {α β : ℝ} :
    (asepNormPoly N α β).im = 0 := by
  rw [asepNormPoly_def, Complex.im_sum]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  have hreal : (ballotTriangle N p : ℂ) *
      ∑ k ∈ Finset.range (p + 1), (α : ℂ)⁻¹ ^ k * (β : ℂ)⁻¹ ^ (p - k) =
      (((ballotTriangle N p : ℝ) *
        ∑ k ∈ Finset.range (p + 1), α⁻¹ ^ k * β⁻¹ ^ (p - k) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hreal, Complex.ofReal_im]

/-- Strict positivity of `Z_N(α, β)` for `N ≥ 1` and `α, β > 0` (Equation (57)). -/
theorem asepNormPoly_pos {N : ℕ} (hN : 1 ≤ N) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    0 < (asepNormPoly N α β).re := by
  rw [← dehpWeight_sum_eq hN α β]
  exact dehpNormalizationSum_pos hα hβ N

/-! ### 2. Dyck-Walk Convolution Equivalence -/

private lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ∑ s ∈ Finset.Icc 1 n, f s = ∑ k ∈ Finset.range n, f (k + 1) :=
  Finset.sum_nbij' (fun s ↦ s - 1) (fun k ↦ k + 1)
    (fun _ hs ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hs ⊢; omega)
    (fun _ hk ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega)
    (fun _ hs ↦ by simp only [Finset.mem_Icc] at hs; omega) (fun _ _ ↦ by omega)
    (fun _ hs ↦ by simp only [Finset.mem_Icc] at hs; congr 1; omega)

private lemma canonicalPartition_conv (w : ℕ → ℂ) (S n₁ n₂ : ℕ) :
    ∑ s₁ ∈ Finset.range (S + 1),
      canonicalPartition w s₁ n₁ * canonicalPartition w (S - s₁) n₂ =
        canonicalPartition w S (n₁ + n₂) := by
  induction n₂ generalizing S with
  | zero =>
    rw [Finset.sum_range_succ, Nat.sub_self, canonicalPartition_zero_zero, mul_one,
      Finset.sum_eq_zero fun s₁ hs₁ ↦ by
        have := Finset.mem_range.mp hs₁
        rw [show S - s₁ = (S - s₁ - 1) + 1 by omega, canonicalPartition_succ_zero, mul_zero],
      zero_add, Nat.add_zero]
  | succ n₂ ih =>
    simp_rw [canonicalPartition_succ_boxes_Icc w _ n₂, Finset.mul_sum]
    rw [Finset.sum_sigma']
    have hswap :
        (∑ x ∈ (Finset.range (S + 1)).sigma fun s₁ ↦ Finset.Icc 1 (S - s₁),
          canonicalPartition w x.1 n₁ * (w x.2 * canonicalPartition w (S - x.1 - x.2) n₂)) =
        ∑ y ∈ (Finset.Icc 1 S).sigma fun s ↦ Finset.range (S - s + 1),
          w y.1 * (canonicalPartition w y.2 n₁ * canonicalPartition w (S - y.1 - y.2) n₂) :=
      Finset.sum_nbij' (fun x ↦ ⟨x.2, x.1⟩) (fun y ↦ ⟨y.2, y.1⟩)
        (fun _ hx ↦ by
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hx ⊢; omega)
        (fun _ hy ↦ by
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hy ⊢; omega)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun x hx ↦ by
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hx
          dsimp only; rw [show S - x.1 - x.2 = S - x.2 - x.1 by omega]; ring)
    rw [hswap, Finset.sum_sigma, show n₁ + (n₂ + 1) = (n₁ + n₂) + 1 by omega,
      canonicalPartition_succ_boxes_Icc]
    dsimp only
    exact Finset.sum_congr rfl fun s _ ↦ by rw [← Finset.mul_sum, ih (S - s)]

private lemma canonicalPartition_dyck_one_eq (K : ℕ) :
    canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) (K + 1) 1 = (catalan K : ℂ) := by
  apply Complex.ext
  · rw [canonicalPartition_dyck_one (Nat.succ_pos K), dyckExcursionWeight_succ,
      Complex.natCast_re]
  · rw [canonicalPartition_dyck_im_zero, Complex.natCast_im]

private lemma canonicalPartition_dyck_diag (K : ℕ) :
    canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) K K = 1 := by
  induction K with
  | zero => exact canonicalPartition_zero_zero _
  | succ K ih =>
    rw [canonicalPartition_succ_boxes, show K + 1 - K = 1 by omega, Finset.Icc_self,
      Finset.sum_singleton, dyckExcursionWeight_succ, catalan_zero, Nat.cast_one,
      Nat.add_sub_cancel, ih, mul_one]

private lemma canonicalPartition_dyck_two_term {M q : ℕ} (hqM : q ≤ M) :
    canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) (M + 1) (q + 1) =
      canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) M q +
        canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) (M + 1) (q + 2) := by
  let wD : ℕ → ℂ := fun s ↦ (dyckExcursionWeight s : ℂ)
  change canonicalPartition wD (M + 1) (q + 1) =
    canonicalPartition wD M q + canonicalPartition wD (M + 1) (q + 2)
  rw [canonicalPartition_succ_boxes wD (M + 1) q,
    ← Finset.insert_Icc_add_one_left_eq_Icc (show 1 ≤ M + 1 - q by omega),
    Finset.sum_insert (by simp), show (1 : ℕ) + 1 = 2 from rfl,
    show wD 1 = 1 by simp [wD], one_mul, Nat.add_sub_cancel]
  congr 1
  have hshift :
      (∑ s ∈ Finset.Icc 2 (M + 1 - q), wD s * canonicalPartition wD (M + 1 - s) q) =
      ∑ j ∈ Finset.range (M - q),
        (catalan (j + 1) : ℂ) * canonicalPartition wD (M - 1 - j) q :=
    Finset.sum_nbij' (fun s ↦ s - 2) (fun j ↦ j + 2)
      (fun _ hs ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hs ⊢; omega)
      (fun _ hj ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega)
      (fun _ hs ↦ by simp only [Finset.mem_Icc] at hs; omega) (fun _ _ ↦ by omega)
      (fun s hs ↦ by
        simp only [Finset.mem_Icc] at hs
        obtain ⟨j, rfl⟩ : ∃ j : ℕ, s = j + 2 := ⟨s - 2, by omega⟩
        simp only [Nat.add_sub_cancel, show M + 1 - (j + 2) = M - 1 - j by omega,
          wD, dyckExcursionWeight_succ])
  have hcat : ∀ j : ℕ, (catalan (j + 1) : ℂ) =
      ∑ a ∈ Finset.range (j + 1), (catalan a : ℂ) * (catalan (j - a) : ℂ) := fun j ↦ by
    rw [catalan_succ, Fin.sum_univ_eq_sum_range (fun a ↦ catalan a * catalan (j - a))]
    push_cast; rfl
  rw [hshift]; simp_rw [hcat, Finset.sum_mul]; rw [Finset.sum_sigma']
  have hswap :
      (∑ x ∈ (Finset.range (M - q)).sigma fun j ↦ Finset.range (j + 1),
        (catalan x.2 : ℂ) * (catalan (x.1 - x.2) : ℂ) * canonicalPartition wD (M - 1 - x.1) q) =
      ∑ y ∈ (Finset.range (M - q)).sigma fun a ↦ Finset.range (M - q - a),
        (catalan y.1 : ℂ) * ((catalan y.2 : ℂ) * canonicalPartition wD (M - 1 - y.1 - y.2) q) :=
    Finset.sum_nbij' (fun x ↦ ⟨x.2, x.1 - x.2⟩) (fun y ↦ ⟨y.1 + y.2, y.1⟩)
      (fun _ hx ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢; omega)
      (fun _ hy ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at hy ⊢; omega)
      (fun _ hx ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range] at hx
        exact Sigma.ext (by dsimp only; omega) (heq_of_eq rfl))
      (fun _ _ ↦ Sigma.ext rfl (heq_of_eq (by dsimp only; omega)))
      (fun x hx ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range] at hx; dsimp only
        rw [show M - 1 - x.1 = M - 1 - x.2 - (x.1 - x.2) by omega, mul_assoc])
  rw [hswap, Finset.sum_sigma, canonicalPartition_succ_boxes wD (M + 1) (q + 1),
    sum_Icc_one_eq_sum_range]
  dsimp only
  refine Finset.sum_congr (by congr 1; omega) fun a _ ↦ ?_
  rw [← Finset.mul_sum, canonicalPartition_succ_boxes wD (M + 1 - (a + 1)) q,
    sum_Icc_one_eq_sum_range, show wD (a + 1) = (catalan a : ℂ) by simp [wD]]
  congr 1
  exact Finset.sum_congr (by congr 1; omega) fun b _ ↦ by
    rw [show wD (b + 1) = (catalan b : ℂ) by simp [wD],
      show M - 1 - a - b = M + 1 - (a + 1) - (b + 1) by omega]

private lemma canonicalPartition_dyck_eq_ballotTriangle :
    ∀ {N p : ℕ}, 1 ≤ p → p ≤ N →
      canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) N p = (ballotTriangle N p : ℂ)
  | 0, _, hp1, hpN => by omega
  | 1, p, hp1, hpN => by
    have hp_eq : p = 1 := by omega
    subst hp_eq
    simpa [ballotTriangle_one_eq_catalan 0] using canonicalPartition_dyck_one_eq 0
  | M + 2, p, hp1, hpN => by
    obtain ⟨d, hd⟩ : ∃ d : ℕ, p + d = M + 2 := ⟨M + 2 - p, by omega⟩
    induction d generalizing p with
    | zero =>
      have hp_eq : p = M + 2 := by omega
      subst hp_eq
      rw [canonicalPartition_dyck_diag (M + 2), ballotTriangle_diag (by omega), Nat.cast_one]
    | succ d ih =>
      by_cases hp_eq : p = 1
      · subst hp_eq
        rw [canonicalPartition_dyck_one_eq (M + 1), ballotTriangle_one_eq_catalan (M + 1)]
      · obtain ⟨q, rfl⟩ : ∃ q : ℕ, p = q + 1 := ⟨p - 1, by omega⟩
        have hM2 : M + 1 + 1 = M + 2 := by omega
        have hbt := ballotTriangle_two_term (N := M + 1) (m := q + 1)
          (by omega) (by omega) (by omega)
        rw [ite_eq_right_iff.mpr (fun _ ↦ by omega), Nat.add_sub_cancel, hM2] at hbt
        rw [canonicalPartition_dyck_two_term (by omega),
          canonicalPartition_dyck_eq_ballotTriangle (by omega) (by omega), hM2,
          ih (p := q + 2) (by omega) (by omega) (by omega), hbt, Nat.cast_add]

/-- Convolution of two non-interacting adsorbing Dyck-walk ensembles yields the ASEP ballot
triangle coefficient (Equations (57)--(58) of `arXiv:2501.14953v1`). -/
theorem dyck_convolution_eq_ballotTriangle {N p n₁ n₂ : ℕ}
    (hp1 : 1 ≤ p) (hpN : p ≤ N) (hn : n₁ + n₂ = p) :
    ∑ s₁ ∈ Finset.range (N + 1),
      canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) s₁ n₁ *
        canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) (N - s₁) n₂ =
      (ballotTriangle N p : ℂ) := by
  rw [canonicalPartition_conv, hn]
  exact canonicalPartition_dyck_eq_ballotTriangle hp1 hpN

private lemma dyck_sum_range_eq (S : ℕ) (u : ℂ) :
    (∑ n ∈ Finset.range (S + 1),
      canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S n * u ^ n) =
    if S = 0 then 1
    else fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S u := by
  cases S with
  | zero => simp [canonicalPartition_zero_zero]
  | succ K =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      fixedParticlePartition_def]
    rw [Finset.sum_range_succ', canonicalPartition_succ_zero, zero_mul, add_zero]
    exact Finset.sum_nbij' (fun k ↦ k + 1) (fun n ↦ n - 1)
      (fun _ hk ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega)
      (fun _ hn ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hn ⊢; omega)
      (fun _ _ ↦ by omega) (fun _ hn ↦ by simp only [Finset.mem_Icc] at hn; omega)
      (fun _ _ ↦ rfl)

/-- Convolution identity expressing `Z_N(α, β)` as the Cauchy product of two fixed-particle
Dyck walk partition functions (Equations (57)--(58) of `arXiv:2501.14953v1`). -/
theorem asepNormPoly_eq_dyck_conv {N : ℕ} (hN : 1 ≤ N) (α β : ℂ) :
    asepNormPoly N α β =
      ∑ s₁ ∈ Finset.range (N + 1),
        (if s₁ = 0 then 1
         else fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ)) s₁ α⁻¹) *
        (if N - s₁ = 0 then 1
         else fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ)) (N - s₁) β⁻¹) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [Nat.add_comm 1 M]
  let wD : ℕ → ℂ := fun s ↦ (dyckExcursionWeight s : ℂ)
  symm
  have hexpand : ∀ s₁ ∈ Finset.range (M + 2),
      (if s₁ = 0 then 1 else fixedParticlePartition wD s₁ α⁻¹) *
        (if M + 1 - s₁ = 0 then 1 else fixedParticlePartition wD (M + 1 - s₁) β⁻¹) =
      (∑ i ∈ Finset.range (M + 2), canonicalPartition wD s₁ i * α⁻¹ ^ i) *
        (∑ j ∈ Finset.range (M + 2), canonicalPartition wD (M + 1 - s₁) j * β⁻¹ ^ j) := by
    intro s₁ hs₁
    have hs₁' : s₁ ≤ M + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs₁)
    rw [← dyck_sum_range_eq s₁ α⁻¹, ← dyck_sum_range_eq (M + 1 - s₁) β⁻¹]
    congr 1
    · refine Finset.sum_subset (Finset.range_mono (by omega)) fun n₁ _ hnot ↦ ?_
      simp only [Finset.mem_range, not_lt] at hnot
      rw [canonicalPartition_eq_zero_of_lt wD (by omega), zero_mul]
    · refine Finset.sum_subset (Finset.range_mono (by omega)) fun n₂ _ hnot ↦ ?_
      simp only [Finset.mem_range, not_lt] at hnot
      rw [canonicalPartition_eq_zero_of_lt wD (by omega), zero_mul]
  rw [Finset.sum_congr rfl hexpand, asepNormPoly_def]
  have hinner : ∀ s₁ : ℕ,
      (∑ i ∈ Finset.range (M + 2), ∑ j ∈ Finset.range (M + 2),
        canonicalPartition wD s₁ i * α⁻¹ ^ i *
          (canonicalPartition wD (M + 1 - s₁) j * β⁻¹ ^ j)) =
      ∑ x ∈ Finset.range (M + 2) ×ˢ Finset.range (M + 2),
        canonicalPartition wD s₁ x.1 * α⁻¹ ^ x.1 *
          (canonicalPartition wD (M + 1 - s₁) x.2 * β⁻¹ ^ x.2) :=
    fun s₁ ↦ (Finset.sum_product (Finset.range (M + 2)) (Finset.range (M + 2))
      (fun x : ℕ × ℕ ↦ canonicalPartition wD s₁ x.1 * α⁻¹ ^ x.1 *
        (canonicalPartition wD (M + 1 - s₁) x.2 * β⁻¹ ^ x.2))).symm
  simp_rw [Finset.sum_mul_sum, hinner]
  rw [Finset.sum_comm]
  have hzero_outside :
      ∀ x ∈ Finset.range (M + 2) ×ˢ Finset.range (M + 2),
        x.1 + x.2 ∉ Finset.Icc 1 (M + 1) →
          (∑ s₁ ∈ Finset.range (M + 2),
            canonicalPartition wD s₁ x.1 * α⁻¹ ^ x.1 *
              (canonicalPartition wD (M + 1 - s₁) x.2 * β⁻¹ ^ x.2)) = 0 := fun x _ hnot ↦ by
    refine Finset.sum_eq_zero fun s₁ hs₁ ↦ ?_
    have hs₁' : s₁ ≤ M + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs₁)
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases (show x.1 + x.2 < 1 ∨ M + 1 < x.1 + x.2 by omega) with h0 | hgt
    · rw [show x.1 = 0 by omega, show x.2 = 0 by omega]
      by_cases hs0 : s₁ = 0
      · subst hs0; rw [show M + 1 - 0 = M + 1 from rfl, canonicalPartition_succ_zero,
          zero_mul, mul_zero]
      · obtain ⟨K, rfl⟩ : ∃ K : ℕ, s₁ = K + 1 := ⟨s₁ - 1, by omega⟩
        rw [canonicalPartition_succ_zero, zero_mul, zero_mul]
    · rcases (show s₁ < x.1 ∨ M + 1 - s₁ < x.2 by omega) with hlt1 | hlt2
      · rw [canonicalPartition_eq_zero_of_lt wD hlt1, zero_mul, zero_mul]
      · rw [canonicalPartition_eq_zero_of_lt wD hlt2, zero_mul, mul_zero]
  rw [← Finset.sum_filter_of_ne (p := fun x : ℕ × ℕ ↦ x.1 + x.2 ∈ Finset.Icc 1 (M + 1))
    (fun x hx hne ↦ by by_contra hnot; exact hne (hzero_outside x hx hnot))]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma' (s := Finset.Icc 1 (M + 1))]
  refine Finset.sum_nbij' (fun x : ℕ × ℕ ↦ (⟨x.1 + x.2, x.1⟩ : Σ _ : ℕ, ℕ))
    (fun y : Σ _ : ℕ, ℕ ↦ (y.2, y.1 - y.2))
    (fun _ hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc,
        Finset.mem_sigma] at hx ⊢; omega)
    (fun _ hy ↦ by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc,
        Finset.mem_sigma] at hy ⊢; omega)
    (fun _ _ ↦ by ext <;> simp)
    (fun ⟨p, k⟩ hy ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at hy; dsimp only
      rw [show k + (p - k) = p by omega])
    (fun x hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_Icc] at hx; dsimp only
      have hfactor :
          (∑ s₁ ∈ Finset.range (M + 2),
            canonicalPartition wD s₁ x.1 * α⁻¹ ^ x.1 *
              (canonicalPartition wD (M + 1 - s₁) x.2 * β⁻¹ ^ x.2)) =
          (∑ s₁ ∈ Finset.range (M + 2),
            canonicalPartition wD s₁ x.1 * canonicalPartition wD (M + 1 - s₁) x.2) *
            (α⁻¹ ^ x.1 * β⁻¹ ^ (x.1 + x.2 - x.1)) := by
        rw [Finset.sum_mul, show x.1 + x.2 - x.1 = x.2 by omega]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hfactor, dyck_convolution_eq_ballotTriangle hx.2.1 hx.2.2 rfl, mul_comm])

private lemma fixedParticlePartition_dyck_im_zero (S : ℕ) (x : ℝ) :
    (fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S (x : ℂ)⁻¹).im = 0 := by
  rw [fixedParticlePartition_def, Complex.im_sum]
  refine Finset.sum_eq_zero fun N _ ↦ ?_
  rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, Complex.mul_im,
    canonicalPartition_dyck_im_zero, Complex.ofReal_im, mul_zero, zero_mul, add_zero]

/-- Real-valued Dyck-walk convolution formula for `(asepNormPoly N α β).re` with real
`α, β : ℝ` (Equations (57)--(58)). -/
theorem asepNormPoly_re_eq_dyck_conv {N : ℕ} (hN : 1 ≤ N) (α β : ℝ) :
    (asepNormPoly N α β).re =
      ∑ s₁ ∈ Finset.range (N + 1),
        (if s₁ = 0 then (1 : ℝ)
         else (fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ)) s₁
           (α⁻¹ : ℂ)).re) *
        (if N - s₁ = 0 then (1 : ℝ)
         else (fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ)) (N - s₁)
           (β⁻¹ : ℂ)).re) := by
  rw [asepNormPoly_eq_dyck_conv hN (α : ℂ) (β : ℂ), Complex.re_sum]
  refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
  have him : ∀ (s : ℕ) (x : ℝ),
      (if s = 0 then (1 : ℂ)
       else fixedParticlePartition (fun k ↦ (dyckExcursionWeight k : ℂ)) s (x : ℂ)⁻¹).im = 0 :=
    fun s x ↦ by split_ifs <;> simp [fixedParticlePartition_dyck_im_zero]
  have hre : ∀ (s : ℕ) (x : ℝ),
      (if s = 0 then (1 : ℂ)
       else fixedParticlePartition (fun k ↦ (dyckExcursionWeight k : ℂ)) s (x : ℂ)⁻¹).re =
      if s = 0 then (1 : ℝ)
      else (fixedParticlePartition (fun k ↦ (dyckExcursionWeight k : ℂ)) s (x⁻¹ : ℂ)).re :=
    fun s x ↦ by split_ifs <;> simp
  rw [Complex.mul_re, him s₁ α, him (N - s₁) β, mul_zero, sub_zero, hre s₁ α, hre (N - s₁) β]

/-! ### 3. Grand-Canonical Generating Function and Contour Integral -/

/-- Grand-canonical ASEP normalization generating function
`𝒵(z, α, β) = ∑_{N ≥ 0} Z_N(α, β) z^N = F_D(z, 1/α) F_D(z, 1/β)` on the full analyticity disc
`‖z‖ < min (asepConvRadius α) (asepConvRadius β)` for all `α ≠ 0`, `β ≠ 0`
(Equation (58) `\label{xaxb}` of `arXiv:2501.14953v1`). -/
theorem hasSum_asepNormPoly_eq_grandCanonical {z α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hz : ‖z‖ < min (asepConvRadius α) (asepConvRadius β)) :
    HasSum (fun N : ℕ ↦ (if N = 0 then 1 else asepNormPoly N α β) * z ^ N)
      (asepGrandCanonicalNorm z α β) := by
  have hzα : ‖z‖ < asepConvRadius (α⁻¹)⁻¹ := by
    rw [inv_inv]; exact lt_of_lt_of_le hz (min_le_left _ _)
  have hzβ : ‖z‖ < asepConvRadius (β⁻¹)⁻¹ := by
    rw [inv_inv]; exact lt_of_lt_of_le hz (min_le_right _ _)
  have hprod := hasSum_sum_range_mul_of_summable_norm
    (summable_dyckEnsemble_norm (inv_ne_zero hα) hzα)
    (summable_dyckEnsemble_norm (inv_ne_zero hβ) hzβ)
  rw [(hasSum_dyckExcursionEnsembleGenFun (inv_ne_zero hα) hzα).tsum_eq,
    (hasSum_dyckExcursionEnsembleGenFun (inv_ne_zero hβ) hzβ).tsum_eq,
    ← asepGrandCanonicalNorm_apply] at hprod
  refine hprod.congr_fun fun N ↦ ?_
  cases N with
  | zero => simp [canonicalPartition_zero_zero]
  | succ M =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hsplit : ∀ s₁ ∈ Finset.range (M + 2),
        ((∑ n₁ ∈ Finset.range (s₁ + 1),
          canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) s₁ n₁ * α⁻¹ ^ n₁) * z ^ s₁) *
          ((∑ n₂ ∈ Finset.range (M + 1 - s₁ + 1),
            canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) (M + 1 - s₁) n₂ *
              β⁻¹ ^ n₂) * z ^ (M + 1 - s₁)) =
        ((if s₁ = 0 then 1
          else fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ)) s₁ α⁻¹) *
          (if M + 1 - s₁ = 0 then 1
           else fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ))
             (M + 1 - s₁) β⁻¹)) * z ^ (M + 1) := fun s₁ hs₁ ↦ by
      have hs₁' : s₁ ≤ M + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs₁)
      rw [dyck_sum_range_eq s₁ α⁻¹, dyck_sum_range_eq (M + 1 - s₁) β⁻¹,
        show (if s₁ = 0 then 1
          else fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ)) s₁ α⁻¹) * z ^ s₁ *
          ((if M + 1 - s₁ = 0 then 1
            else fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ))
              (M + 1 - s₁) β⁻¹) * z ^ (M + 1 - s₁)) =
          ((if s₁ = 0 then 1
            else fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ)) s₁ α⁻¹) *
            (if M + 1 - s₁ = 0 then 1
             else fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ))
               (M + 1 - s₁) β⁻¹)) * (z ^ s₁ * z ^ (M + 1 - s₁)) by ring,
        ← pow_add, Nat.add_sub_cancel' hs₁']
    rw [Finset.sum_congr rfl hsplit, ← Finset.sum_mul,
      ← asepNormPoly_eq_dyck_conv (Nat.succ_pos M) α β]

/-- Circular contour integral representation of `Z_N(α, β)` for `N ≥ 1` on any circle of radius
`0 < ε < min (asepConvRadius α) (asepConvRadius β)` for `α ≠ 0`, `β ≠ 0`
(Equation (59) `\label{abzeros}` of `arXiv:2501.14953v1`). -/
theorem asepNormPoly_circleIntegral {N : ℕ} (hN : 1 ≤ N) {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < min (asepConvRadius α) (asepConvRadius β)) :
    (2 * Real.pi * Complex.I)⁻¹ •
      (∮ z in C(0, ε), asepGrandCanonicalNorm z α β / z ^ (N + 1)) =
    asepNormPoly N α β := by
  let R : ℝ := min (asepConvRadius α) (asepConvRadius β)
  have hR : 0 < R := lt_trans hε0 hε
  let a : ℕ → ℂ := fun n ↦ if n = 0 then 1 else asepNormPoly n α β
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ a
  have hrad_nnreal : ∀ r' : ℝ≥0, (r' : ℝ≥0∞) < ENNReal.ofReal R → (r' : ℝ≥0∞) ≤ p.radius := by
    intro r' hr'
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hR] at hr'
    refine p.le_radius_of_summable_norm (r := r') ?_
    simp only [p, FormalMultilinearSeries.ofScalars_norm]
    let r'' : ℝ := (r' + R) / 2
    have hr'_nonneg : (0 : ℝ) ≤ r' := r'.2
    have hr''_pos : 0 < r'' := by dsimp [r'']; linarith
    have hr'_lt : (r' : ℝ) < r'' := by dsimp [r'']; linarith
    have hr''_lt : r'' < R := by dsimp [r'']; linarith
    have hs := (hasSum_asepNormPoly_eq_grandCanonical (z := (r'' : ℂ)) hα hβ
      (by simpa [R, abs_of_pos hr''_pos] using hr''_lt)).summable
    have htend : Tendsto (fun n : ℕ ↦ ‖a n‖ * r'' ^ n) atTop (𝓝 0) :=
      (by simpa [a] using hs.tendsto_atTop_zero.norm :
        Tendsto (fun n : ℕ ↦ ‖a n * (r'' : ℂ) ^ n‖) atTop (𝓝 0)).congr fun n ↦ by
        simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr''_pos]
    obtain ⟨C, hC⟩ := htend.isBoundedUnder_le
    rw [Filter.eventually_map] at hC
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hC
    let M : ℝ := max C (∑ n ∈ Finset.range N₀, ‖a n‖ * r'' ^ n)
    have hM : ∀ n : ℕ, ‖a n‖ * r'' ^ n ≤ M := fun n ↦
      if hn : N₀ ≤ n then le_trans (hN₀ n hn) (le_max_left _ _)
      else le_trans (Finset.single_le_sum (f := fun k ↦ ‖a k‖ * r'' ^ k)
        (fun _ _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr''_pos.le _))
        (Finset.mem_range.mpr (by omega))) (le_max_right _ _)
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg r'.2 _))
      (fun n ↦ ?_) ((summable_geometric_of_lt_one (div_nonneg r'.2 hr''_pos.le)
        ((div_lt_one hr''_pos).mpr hr'_lt)).mul_left M)
    calc ‖a n‖ * (r' : ℝ) ^ n = (‖a n‖ * r'' ^ n) * ((r' : ℝ) / r'') ^ n := by
          rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ (ne_of_gt hr''_pos)]
      _ ≤ M * ((r' : ℝ) / r'') ^ n :=
          mul_le_mul_of_nonneg_right (hM n) (pow_nonneg (div_nonneg r'.2 hr''_pos.le) _)
  have hfps : HasFPowerSeriesOnBall (fun z ↦ asepGrandCanonicalNorm z α β)
      p 0 (ENNReal.ofReal R) := by
    refine { r_le := ?_, r_pos := ENNReal.ofReal_pos.mpr hR, hasSum := ?_ }
    · by_contra hnot; push Not at hnot
      let r₁ : ℝ≥0 := p.radius.toNNReal
      have hr₁_eq : (r₁ : ℝ≥0∞) = p.radius := ENNReal.coe_toNNReal (ne_top_of_lt hnot)
      have hr₁_lt : (r₁ : ℝ) < R := by
        have hlt : (r₁ : ℝ≥0∞) < ENNReal.ofReal R := hr₁_eq.symm ▸ hnot
        rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hR] at hlt
      have hr₁_nonneg : (0 : ℝ) ≤ r₁ := r₁.2
      let r' : ℝ≥0 := ⟨((r₁ : ℝ) + R) / 2, by linarith⟩
      have hle := hrad_nnreal r' (by
        rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hR]
        change ((r₁ : ℝ) + R) / 2 < R; linarith)
      rw [← hr₁_eq, ENNReal.coe_le_coe] at hle
      change ((r₁ : ℝ) + R) / 2 ≤ (r₁ : ℝ) at hle; linarith
    · intro y hy
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hR] at hy
      rw [zero_add]
      exact (hasSum_asepNormPoly_eq_grandCanonical hα hβ hy).congr_fun fun n ↦ by
        simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, a]; split_ifs <;> ring
  have hdiff :
      DifferentiableOn ℂ (fun z ↦ asepGrandCanonicalNorm z α β) (Metric.closedBall 0 ε) := by
    refine hfps.analyticOnNhd.differentiableOn.mono fun z hz ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hR]
    exact lt_of_le_of_lt hz hε
  have hcauchy := DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul hε0 N hdiff
  simp only [sub_zero, one_div, smul_eq_mul, inv_mul_eq_div] at hcauchy
  have hiter :
      iteratedDeriv N (fun z ↦ asepGrandCanonicalNorm z α β) 0 = (N.factorial : ℂ) * a N := by
    rw [iteratedDeriv_eq_iteratedFDeriv]
    have hfac := hfps.factorial_smul 1 N
    simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, one_pow, nsmul_eq_mul,
      smul_eq_mul, mul_one] at hfac
    exact hfac.symm
  rw [hcauchy, hiter]
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hfac_ne : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  dsimp [a]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]; field_simp [hpi, hfac_ne]

end Papers.arxiv_2501_14953
