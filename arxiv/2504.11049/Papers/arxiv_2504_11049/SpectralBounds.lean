module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vittorio Giovannetti, Seth Lloyd, Lorenzo
   Maccone, "A quantum algorithm for estimating the determinant", arXiv:2504.11049,
   https://arxiv.org/abs/2504.11049. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_11049.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Spectral Mean and Variance Bounds for Rescaled Positive Definite Matrices

This module formalizes the spectral mean and variance inequalities from Appendix A
(Eq. `\label{UPMU}`, `main.tex:384-390`) and the sharpness characterization from the main text
(`main.tex:202-207`) of Vittorio Giovannetti, Seth Lloyd, and Lorenzo Maccone,
*"A quantum algorithm for estimating the determinant"* (`arXiv:2504.11049`).

## Main results

- `popoviciu_defect_eq`: exact Popoviciu defect identity
  `((b - a) / 2)^2 - Δ_f^2 = (1 / n) ∑_j (b - f(λ_j))(f(λ_j) - a) + (μ_f - (a + b) / 2)^2`.
- `spectralVariance_le_sq_of_bounded`, `spectralStdDev_le_of_bounded`: Popoviciu variance bound
  for any bounded spectral observable `f`.
- `log_two_le_abs_logSpecMean`, `abs_logSpecMean_le_log_two_mul_kappa`:
  `log 2 ≤ |μ| ≤ log (2 * κ)` (Eq. `\label{UPMU}`, `main.tex:386`).
- `logSpecVar_le_sq_log_kappa_div_two`, `logSpecStdDev_le_log_kappa_div_two`:
  `Δ ≤ (log κ) / 2` (Eq. `\label{UPMU}`, `main.tex:204, 388`).
- `logSpecVar_eq_sq_log_kappa_div_two_iff`, `logSpecStdDev_eq_log_kappa_div_two_iff`:
  exact equality characterization showing `Δ = (log κ) / 2` (for `κ > 1`) if and only if half
  the eigenvalues equal `1 / (2 * κ)` and half equal `1 / 2` (`main.tex:205-207`).
- `logSpecVar_div_abs_logSpecMean_cube_le`: `Δ^2 / |μ|^3 ≤ (log κ)^2 / (4 * (log 2)^3)`
  linking Eq. `\eqref{sec1}` to Eq. `\eqref{sec}` (`main.tex:202-207`).
- `exists_extremal_rescaled_matrix`: explicit `2r × 2r` diagonal matrix attaining `Δ = (log κ) / 2`
  for every `r ≥ 1` and `κ > 1`.
-/

public section

namespace Papers.arxiv_2504_11049

open scoped BigOperators

section GeneralBoundedSpectrum

variable {ι 𝕜 : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [RCLike 𝕜]

/-- Exact Popoviciu defect identity for any spectral observable `f` on a Hermitian matrix `A`:
`((b - a) / 2)^2 - Δ_f^2 = (1 / n) ∑_j (b - f(λ_j))(f(λ_j) - a) + (μ_f - (a + b) / 2)^2`. -/
theorem popoviciu_defect_eq {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) (a b : ℝ) :
    ((b - a) / 2) ^ 2 - spectralVariance hA f =
      (∑ j : ι, (b - f (hA.eigenvalues j)) * (f (hA.eigenvalues j) - a)) / (Fintype.card ι : ℝ) +
        (spectralMean hA f - (a + b) / 2) ^ 2 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [spectralVariance_eq_mean_sq_sub_sq_mean]
  have hsum :
      ∑ j : ι, (b - f (hA.eigenvalues j)) * (f (hA.eigenvalues j) - a) =
        (a + b) * (∑ j : ι, f (hA.eigenvalues j)) -
          (∑ j : ι, f (hA.eigenvalues j) ^ 2) - (Fintype.card ι : ℝ) * (a * b) := by
    calc ∑ j : ι, (b - f (hA.eigenvalues j)) * (f (hA.eigenvalues j) - a)
        = ∑ j : ι, ((a + b) * f (hA.eigenvalues j) - f (hA.eigenvalues j) ^ 2 - a * b) :=
          Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ j : ι, (a + b) * f (hA.eigenvalues j)) -
            (∑ j : ι, f (hA.eigenvalues j) ^ 2) - (∑ _j : ι, a * b) := by
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      _ = (a + b) * (∑ j : ι, f (hA.eigenvalues j)) -
            (∑ j : ι, f (hA.eigenvalues j) ^ 2) - (Fintype.card ι : ℝ) * (a * b) := by
          rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum]
  have hmean : ∑ j : ι, f (hA.eigenvalues j) = (Fintype.card ι : ℝ) * spectralMean hA f := by
    rw [← spectralSum_eq_sum]
    exact spectralSum_eq_card_mul_spectralMean hA f
  rw [hmean]
  field_simp [hcard]
  ring

/-- General Popoviciu variance bound for any Hermitian matrix observable `f` taking values in
`[a, b]` on the spectrum of `A`. -/
theorem spectralVariance_le_sq_of_bounded {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    {f : ℝ → ℝ} {a b : ℝ} (hbound : ∀ j : ι, f (hA.eigenvalues j) ∈ Set.Icc a b) :
    spectralVariance hA f ≤ ((b - a) / 2) ^ 2 := by
  have hdef := popoviciu_defect_eq hA f a b
  have hterm1 : 0 ≤ (∑ j : ι, (b - f (hA.eigenvalues j)) * (f (hA.eigenvalues j) - a)) /
      (Fintype.card ι : ℝ) :=
    div_nonneg
      (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (sub_nonneg.mpr (hbound j).2) (sub_nonneg.mpr (hbound j).1))
      (Nat.cast_nonneg _)
  have hterm2 : 0 ≤ (spectralMean hA f - (a + b) / 2) ^ 2 := sq_nonneg _
  linarith

/-- General Popoviciu standard-deviation bound `Δ_f ≤ (b - a) / 2`. -/
theorem spectralStdDev_le_of_bounded {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hbound : ∀ j : ι, f (hA.eigenvalues j) ∈ Set.Icc a b) :
    spectralStdDev hA f ≤ (b - a) / 2 := by
  rw [spectralStdDev_eq_sqrt]
  have hnn : 0 ≤ (b - a) / 2 := by linarith
  calc Real.sqrt (spectralVariance hA f)
      ≤ Real.sqrt (((b - a) / 2) ^ 2) :=
        Real.sqrt_le_sqrt (spectralVariance_le_sq_of_bounded hA hbound)
    _ = (b - a) / 2 := Real.sqrt_sq hnn

/-- Popoviciu equality characterization for any bounded observable `f` with `a < b`:
`Δ_f^2 = ((b - a) / 2)^2` holds if and only if half the indices attain `a` and half attain `b`. -/
theorem spectralVariance_eq_sq_of_bounded_iff {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hbound : ∀ j : ι, f (hA.eigenvalues j) ∈ Set.Icc a b) :
    spectralVariance hA f = ((b - a) / 2) ^ 2 ↔
      (2 * Nat.card {j : ι // f (hA.eigenvalues j) = a} = Fintype.card ι) ∧
      (2 * Nat.card {j : ι // f (hA.eigenvalues j) = b} = Fintype.card ι) := by
  classical
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hdef := popoviciu_defect_eq hA f a b
  have hterm_nn (j : ι) : 0 ≤ (b - f (hA.eigenvalues j)) * (f (hA.eigenvalues j) - a) :=
    mul_nonneg (sub_nonneg.mpr (hbound j).2) (sub_nonneg.mpr (hbound j).1)
  have hA_card : Nat.card {j : ι // f (hA.eigenvalues j) = a} =
      (Finset.univ.filter fun j : ι ↦ f (hA.eigenvalues j) = a).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hB_card : Nat.card {j : ι // f (hA.eigenvalues j) = b} =
      (Finset.univ.filter fun j : ι ↦ f (hA.eigenvalues j) = b).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let Sa := Finset.univ.filter fun j : ι ↦ f (hA.eigenvalues j) = a
  let Sb := Finset.univ.filter fun j : ι ↦ f (hA.eigenvalues j) = b
  have hdisj : Disjoint Sa Sb := by
    rw [Finset.disjoint_left]
    intro j hjA hjB
    simp only [Sa, Sb, Finset.mem_filter, Finset.mem_univ, true_and] at hjA hjB
    linarith
  constructor
  · intro hvar
    have hzero : (∑ j : ι, (b - f (hA.eigenvalues j)) * (f (hA.eigenvalues j) - a)) /
        (Fintype.card ι : ℝ) + (spectralMean hA f - (a + b) / 2) ^ 2 = 0 := by linarith
    have h1_nn : 0 ≤ (∑ j : ι, (b - f (hA.eigenvalues j)) * (f (hA.eigenvalues j) - a)) /
        (Fintype.card ι : ℝ) := div_nonneg (Finset.sum_nonneg fun j _ ↦ hterm_nn j) hcard_pos.le
    obtain ⟨hsum_div, hmean_sq⟩ := (add_eq_zero_iff_of_nonneg h1_nn (sq_nonneg _)).mp hzero
    have hmean : spectralMean hA f = (a + b) / 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp hmean_sq)
    have hsum_zero : ∑ j : ι, (b - f (hA.eigenvalues j)) * (f (hA.eigenvalues j) - a) = 0 :=
      (div_eq_zero_iff.mp hsum_div).resolve_right hcard_pos.ne'
    have hall : ∀ j : ι, f (hA.eigenvalues j) = a ∨ f (hA.eigenvalues j) = b := by
      intro j
      have hj := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hterm_nn k).mp hsum_zero j
        (Finset.mem_univ j)
      rcases mul_eq_zero.mp hj with hb | ha
      · exact Or.inr (sub_eq_zero.mp hb).symm
      · exact Or.inl (sub_eq_zero.mp ha)
    have hunion : Sa ∪ Sb = Finset.univ := by
      ext j
      simp only [Sa, Sb, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hall j
    have hcard_add : Sa.card + Sb.card = Fintype.card ι := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have hsum_f : ∑ j : ι, f (hA.eigenvalues j) = (Sa.card : ℝ) * a + (Sb.card : ℝ) * b := by
      rw [← hunion, Finset.sum_union hdisj]
      have hSa : ∑ j ∈ Sa, f (hA.eigenvalues j) = (Sa.card : ℝ) * a := by
        calc ∑ j ∈ Sa, f (hA.eigenvalues j)
            = ∑ _j ∈ Sa, a := Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2
          _ = (Sa.card : ℝ) * a := by rw [Finset.sum_const, nsmul_eq_mul]
      have hSb : ∑ j ∈ Sb, f (hA.eigenvalues j) = (Sb.card : ℝ) * b := by
        calc ∑ j ∈ Sb, f (hA.eigenvalues j)
            = ∑ _j ∈ Sb, b := Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2
          _ = (Sb.card : ℝ) * b := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [hSa, hSb]
    have hcard_add_real : (Sa.card : ℝ) + (Sb.card : ℝ) = (Fintype.card ι : ℝ) := by
      exact_mod_cast hcard_add
    have hmean_mul : (Sa.card : ℝ) * a + (Sb.card : ℝ) * b =
        (Fintype.card ι : ℝ) * ((a + b) / 2) := by
      rw [← hsum_f, ← spectralSum_eq_sum, ← hmean]
      exact spectralSum_eq_card_mul_spectralMean hA f
    have hdiff : ((Sb.card : ℝ) - (Sa.card : ℝ)) * (b - a) = 0 := by
      calc ((Sb.card : ℝ) - (Sa.card : ℝ)) * (b - a)
          = 2 * ((Sa.card : ℝ) * a + (Sb.card : ℝ) * b) -
              ((Sa.card : ℝ) + (Sb.card : ℝ)) * (a + b) := by ring
        _ = 2 * ((Fintype.card ι : ℝ) * ((a + b) / 2)) - (Fintype.card ι : ℝ) * (a + b) := by
            rw [hmean_mul, hcard_add_real]
        _ = 0 := by ring
    have heq_real : (Sa.card : ℝ) = (Sb.card : ℝ) := by
      have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
      linarith [(mul_eq_zero.mp hdiff).resolve_right hba]
    have heq_nat : Sa.card = Sb.card := by exact_mod_cast heq_real
    rw [hA_card, hB_card]
    change 2 * Sa.card = Fintype.card ι ∧ 2 * Sb.card = Fintype.card ι
    omega
  · rintro ⟨hA_half, hB_half⟩
    rw [hA_card] at hA_half
    rw [hB_card] at hB_half
    change 2 * Sa.card = Fintype.card ι at hA_half
    change 2 * Sb.card = Fintype.card ι at hB_half
    have hunion_card : (Sa ∪ Sb).card = (Finset.univ : Finset ι).card := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ]
      omega
    have hunion : Sa ∪ Sb = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hunion_card.ge
    have hprod_zero :
        ∑ j : ι, (b - f (hA.eigenvalues j)) * (f (hA.eigenvalues j) - a) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : j ∈ Sa ∪ Sb := by rw [hunion]; exact Finset.mem_univ j
      rcases Finset.mem_union.mp hj with hjA | hjB
      · simp [(Finset.mem_filter.mp hjA).2]
      · simp [(Finset.mem_filter.mp hjB).2]
    have hsum_f : ∑ j : ι, f (hA.eigenvalues j) = (Sa.card : ℝ) * a + (Sb.card : ℝ) * b := by
      rw [← hunion, Finset.sum_union hdisj]
      have hSa : ∑ j ∈ Sa, f (hA.eigenvalues j) = (Sa.card : ℝ) * a := by
        calc ∑ j ∈ Sa, f (hA.eigenvalues j)
            = ∑ _j ∈ Sa, a := Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2
          _ = (Sa.card : ℝ) * a := by rw [Finset.sum_const, nsmul_eq_mul]
      have hSb : ∑ j ∈ Sb, f (hA.eigenvalues j) = (Sb.card : ℝ) * b := by
        calc ∑ j ∈ Sb, f (hA.eigenvalues j)
            = ∑ _j ∈ Sb, b := Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2
          _ = (Sb.card : ℝ) * b := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [hSa, hSb]
    have hmean : spectralMean hA f = (a + b) / 2 := by
      rw [spectralMean_eq_spectralSum_div, spectralSum_eq_sum, hsum_f]
      have hA_r : 2 * (Sa.card : ℝ) = (Fintype.card ι : ℝ) := by exact_mod_cast hA_half
      have hB_r : 2 * (Sb.card : ℝ) = (Fintype.card ι : ℝ) := by exact_mod_cast hB_half
      field_simp [hcard_pos.ne']
      calc ((Sa.card : ℝ) * a + (Sb.card : ℝ) * b) * 2
          = (2 * (Sa.card : ℝ)) * a + (2 * (Sb.card : ℝ)) * b := by ring
        _ = (Fintype.card ι : ℝ) * (a + b) := by rw [hA_r, hB_r]; ring
    rw [hprod_zero, zero_div, hmean, sub_self, zero_pow two_ne_zero, add_zero] at hdef
    linarith

end GeneralBoundedSpectrum

section RescaledLogSpectrum

variable {ι 𝕜 : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [RCLike 𝕜]

omit [Nonempty ι] in
private lemma log_eigenvalues_mem_Icc {A : Matrix ι ι 𝕜} {hA : A.IsHermitian} {κ : ℝ}
    (h : HasRescaledSpectrum hA κ) (j : ι) :
    Real.log (hA.eigenvalues j) ∈ Set.Icc (-Real.log (2 * κ)) (-Real.log 2) := by
  have hκ_pos : 0 < κ := by linarith [h.one_le_kappa]
  have hlam_pos : 0 < hA.eigenvalues j := h.eigenvalues_pos j
  constructor
  · have h1 : Real.log (1 / (2 * κ)) ≤ Real.log (hA.eigenvalues j) :=
      Real.log_le_log (by positivity) (h.eigenvalues_mem_Icc j).1
    rwa [one_div, Real.log_inv] at h1
  · have h2 : Real.log (hA.eigenvalues j) ≤ Real.log (1 / 2) :=
      Real.log_le_log hlam_pos (h.eigenvalues_mem_Icc j).2
    rwa [one_div, Real.log_inv] at h2

/-- Under `HasRescaledSpectrum hA κ`, the log-spectrum mean satisfies
`-log (2 * κ) ≤ μ ≤ -log 2`. -/
theorem logSpecMean_mem_Icc {A : Matrix ι ι 𝕜} {hA : A.IsHermitian} {κ : ℝ}
    (h : HasRescaledSpectrum hA κ) :
    logSpecMean hA ∈ Set.Icc (-Real.log (2 * κ)) (-Real.log 2) := by
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [logSpecMean_eq_logDet_div, logDet_eq_spectralSum, spectralSum_eq_sum]
  constructor
  · rw [le_div_iff₀ hcard_pos]
    calc -Real.log (2 * κ) * (Fintype.card ι : ℝ)
        = ∑ _j : ι, -Real.log (2 * κ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ j : ι, Real.log (hA.eigenvalues j) :=
          Finset.sum_le_sum fun j _ ↦ (log_eigenvalues_mem_Icc h j).1
  · rw [div_le_iff₀ hcard_pos]
    calc ∑ j : ι, Real.log (hA.eigenvalues j)
        ≤ ∑ _j : ι, -Real.log 2 :=
          Finset.sum_le_sum fun j _ ↦ (log_eigenvalues_mem_Icc h j).2
      _ = -Real.log 2 * (Fintype.card ι : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- Under `HasRescaledSpectrum hA κ`, `logSpecMean hA < 0`. -/
theorem logSpecMean_neg {A : Matrix ι ι 𝕜} {hA : A.IsHermitian} {κ : ℝ}
    (h : HasRescaledSpectrum hA κ) :
    logSpecMean hA < 0 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith [(logSpecMean_mem_Icc h).2]

/-- Under `HasRescaledSpectrum hA κ`, `logDet hA < 0`. -/
theorem logDet_neg {A : Matrix ι ι 𝕜} {hA : A.IsHermitian} {κ : ℝ}
    (h : HasRescaledSpectrum hA κ) :
    logDet hA < 0 := by
  rw [logDet_eq_card_mul_logSpecMean]
  exact mul_neg_of_pos_of_neg (Nat.cast_pos.mpr Fintype.card_pos) (logSpecMean_neg h)

/-- Lower bound `log 2 ≤ |μ|` (Eq. `\label{UPMU}` left, `main.tex:203, 386`). -/
theorem log_two_le_abs_logSpecMean {A : Matrix ι ι 𝕜} {hA : A.IsHermitian} {κ : ℝ}
    (h : HasRescaledSpectrum hA κ) :
    Real.log 2 ≤ |logSpecMean hA| := by
  rw [abs_of_neg (logSpecMean_neg h)]
  linarith [(logSpecMean_mem_Icc h).2]

/-- Upper bound `|μ| ≤ log (2 * κ)` (Eq. `\label{UPMU}` left, `main.tex:386`). -/
theorem abs_logSpecMean_le_log_two_mul_kappa {A : Matrix ι ι 𝕜} {hA : A.IsHermitian} {κ : ℝ}
    (h : HasRescaledSpectrum hA κ) :
    |logSpecMean hA| ≤ Real.log (2 * κ) := by
  rw [abs_of_neg (logSpecMean_neg h)]
  linarith [(logSpecMean_mem_Icc h).1]

/-- Combined mean bound `log 2 ≤ |μ| ≤ log (2 * κ)` (Eq. `\label{UPMU}`, `main.tex:386`). -/
theorem abs_logSpecMean_mem_Icc {A : Matrix ι ι 𝕜} {hA : A.IsHermitian} {κ : ℝ}
    (h : HasRescaledSpectrum hA κ) :
    |logSpecMean hA| ∈ Set.Icc (Real.log 2) (Real.log (2 * κ)) :=
  ⟨log_two_le_abs_logSpecMean h, abs_logSpecMean_le_log_two_mul_kappa h⟩

/-- Positivity of `|μ|` under `HasRescaledSpectrum`. -/
theorem abs_logSpecMean_pos {A : Matrix ι ι 𝕜} {hA : A.IsHermitian} {κ : ℝ}
    (h : HasRescaledSpectrum hA κ) :
    0 < |logSpecMean hA| :=
  lt_of_lt_of_le (Real.log_pos (by norm_num)) (log_two_le_abs_logSpecMean h)

/-- `|α| = n * |μ|` for any Hermitian matrix. -/
theorem abs_logDet_eq_card_mul_abs_logSpecMean {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    |logDet hA| = (Fintype.card ι : ℝ) * |logSpecMean hA| := by
  rw [logDet_eq_card_mul_logSpecMean, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]

/-- Variance bound `Δ^2 ≤ (log κ / 2)^2` (Eq. `\label{UPMU}` right, `main.tex:204, 388`). -/
theorem logSpecVar_le_sq_log_kappa_div_two {A : Matrix ι ι 𝕜} {hA : A.IsHermitian} {κ : ℝ}
    (h : HasRescaledSpectrum hA κ) :
    logSpecVar hA ≤ (Real.log κ / 2) ^ 2 := by
  have hκ_pos : 0 < κ := by linarith [h.one_le_kappa]
  have hdiff : -Real.log 2 - (-Real.log (2 * κ)) = Real.log κ := by
    rw [Real.log_mul (by norm_num) hκ_pos.ne']
    ring
  rw [logSpecVar_eq_spectralVariance]
  have hpop := spectralVariance_le_sq_of_bounded hA (fun j ↦ log_eigenvalues_mem_Icc h j)
  simpa [hdiff] using hpop

/-- Standard-deviation bound `Δ ≤ (log κ) / 2` (Eq. `\label{UPMU}` right, `main.tex:204, 388`). -/
theorem logSpecStdDev_le_log_kappa_div_two {A : Matrix ι ι 𝕜} {hA : A.IsHermitian} {κ : ℝ}
    (h : HasRescaledSpectrum hA κ) :
    logSpecStdDev hA ≤ Real.log κ / 2 := by
  have hlogκ : 0 ≤ Real.log κ := Real.log_nonneg h.one_le_kappa
  rw [logSpecStdDev_eq_sqrt]
  calc Real.sqrt (logSpecVar hA)
      ≤ Real.sqrt ((Real.log κ / 2) ^ 2) :=
        Real.sqrt_le_sqrt (logSpecVar_le_sq_log_kappa_div_two h)
    _ = Real.log κ / 2 := Real.sqrt_sq (by linarith)

/-- Ratio bound `Δ^2 / |μ|^3 ≤ (log κ)^2 / (4 * (log 2)^3)` connecting Eq. `\eqref{sec1}` to
Eq. `\eqref{sec}` (`main.tex:202-207`). -/
theorem logSpecVar_div_abs_logSpecMean_cube_le {A : Matrix ι ι 𝕜} {hA : A.IsHermitian} {κ : ℝ}
    (h : HasRescaledSpectrum hA κ) :
    logSpecVar hA / |logSpecMean hA| ^ 3 ≤ Real.log κ ^ 2 / (4 * Real.log 2 ^ 3) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hμ_ge : Real.log 2 ≤ |logSpecMean hA| := log_two_le_abs_logSpecMean h
  have hcube : Real.log 2 ^ 3 ≤ |logSpecMean hA| ^ 3 :=
    pow_le_pow_left₀ hlog2_pos.le hμ_ge 3
  have hnum : logSpecVar hA ≤ (Real.log κ / 2) ^ 2 := logSpecVar_le_sq_log_kappa_div_two h
  calc logSpecVar hA / |logSpecMean hA| ^ 3
      ≤ (Real.log κ / 2) ^ 2 / Real.log 2 ^ 3 :=
        div_le_div₀ (sq_nonneg _) hnum (pow_pos hlog2_pos 3) hcube
    _ = Real.log κ ^ 2 / (4 * Real.log 2 ^ 3) := by ring

/-- Sharpness characterization of Popoviciu equality (`main.tex:205-207`): for `κ > 1`,
`Δ^2 = (log κ / 2)^2` holds if and only if exactly half the eigenvalues equal `1 / (2 * κ)` and
exactly half equal `1 / 2`. -/
theorem logSpecVar_eq_sq_log_kappa_div_two_iff {A : Matrix ι ι 𝕜} {hA : A.IsHermitian} {κ : ℝ}
    (h : HasRescaledSpectrum hA κ) (hκ : 1 < κ) :
    logSpecVar hA = (Real.log κ / 2) ^ 2 ↔
      (2 * Nat.card {j : ι // hA.eigenvalues j = 1 / (2 * κ)} = Fintype.card ι) ∧
      (2 * Nat.card {j : ι // hA.eigenvalues j = 1 / 2} = Fintype.card ι) := by
  have hκ_pos : 0 < κ := by linarith
  have hdiff : -Real.log 2 - (-Real.log (2 * κ)) = Real.log κ := by
    rw [Real.log_mul (by norm_num) hκ_pos.ne']
    ring
  have hab : -Real.log (2 * κ) < -Real.log 2 := by
    have hlogκ : 0 < Real.log κ := Real.log_pos hκ
    linarith
  have hiff := spectralVariance_eq_sq_of_bounded_iff hA (f := Real.log) hab
    (fun j ↦ log_eigenvalues_mem_Icc h j)
  rw [hdiff, ← logSpecVar_eq_spectralVariance] at hiff
  rw [hiff]
  have hcard_eq (c : ℝ) (hc : 0 < c) :
      Nat.card {j : ι // Real.log (hA.eigenvalues j) = Real.log c} =
        Nat.card {j : ι // hA.eigenvalues j = c} := by
    refine Nat.card_congr
      { toFun := fun ⟨j, hj⟩ ↦ ⟨j, Real.log_injOn_pos (h.eigenvalues_pos j) hc hj⟩
        invFun := fun ⟨j, hj⟩ ↦ ⟨j, by rw [hj]⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  have h1 := hcard_eq (1 / (2 * κ)) (by positivity)
  have h2 := hcard_eq (1 / 2) (by norm_num)
  rw [show Real.log (1 / (2 * κ)) = -Real.log (2 * κ) by rw [one_div, Real.log_inv]] at h1
  rw [show Real.log (1 / 2) = -Real.log 2 by rw [one_div, Real.log_inv]] at h2
  rw [h1, h2]

/-- Standard-deviation form of Popoviciu equality characterization (`main.tex:205-207`). -/
theorem logSpecStdDev_eq_log_kappa_div_two_iff {A : Matrix ι ι 𝕜} {hA : A.IsHermitian} {κ : ℝ}
    (h : HasRescaledSpectrum hA κ) (hκ : 1 < κ) :
    logSpecStdDev hA = Real.log κ / 2 ↔
      (2 * Nat.card {j : ι // hA.eigenvalues j = 1 / (2 * κ)} = Fintype.card ι) ∧
      (2 * Nat.card {j : ι // hA.eigenvalues j = 1 / 2} = Fintype.card ι) := by
  have hlogκ : 0 ≤ Real.log κ / 2 := div_nonneg (Real.log_nonneg h.one_le_kappa) (by norm_num)
  rw [← logSpecVar_eq_sq_log_kappa_div_two_iff h hκ]
  constructor
  · intro heq
    have hsq := congrArg (· ^ 2) heq
    rwa [sq_logSpecStdDev] at hsq
  · intro hvar
    rw [logSpecStdDev_eq_sqrt, hvar, Real.sqrt_sq hlogκ]

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] [RCLike 𝕜] in
/-- Explicit extremal witness (`main.tex:205-207`): for every `r ≥ 1` and `κ > 1`, the
`2r × 2r` diagonal matrix with `r` entries equal to `1 / (2 * κ)` and `r` entries equal to `1 / 2`
satisfies `HasRescaledSpectrum` and attains `Δ = (log κ) / 2`. -/
theorem exists_extremal_rescaled_matrix (r : ℕ) (hr : 1 ≤ r) {κ : ℝ} (hκ : 1 < κ) :
    ∃ (A : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ) (hA : A.IsHermitian),
      IsSparse 1 A ∧
      HasRescaledSpectrum hA κ ∧
      logSpecStdDev hA = Real.log κ / 2 := by
  have h2r : 0 < 2 * r := by omega
  have : Nonempty (Fin (2 * r)) := ⟨⟨0, h2r⟩⟩
  let d : Fin (2 * r) → ℝ := fun i ↦ if i.val < r then 1 / (2 * κ) else 1 / 2
  let A : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ := Matrix.diagonal fun i ↦ (d i : ℂ)
  have hA : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    congr 1
    ext i
    simp [d]
  have hsparse : IsSparse 1 A := by
    rw [isSparse_iff_card_filter]
    constructor
    · intro i
      calc (Finset.univ.filter fun j : Fin (2 * r) ↦ A i j ≠ 0).card
          ≤ ({i} : Finset (Fin (2 * r))).card := by
            refine Finset.card_le_card fun j hj ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hj ⊢
            by_contra hne
            exact hj (Matrix.diagonal_apply_ne _ (Ne.symm hne))
        _ = 1 := Finset.card_singleton i
    · intro j
      calc (Finset.univ.filter fun i : Fin (2 * r) ↦ A i j ≠ 0).card
          ≤ ({j} : Finset (Fin (2 * r))).card := by
            refine Finset.card_le_card fun i hi ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hi ⊢
            by_contra hne
            exact hi (Matrix.diagonal_apply_ne _ hne)
        _ = 1 := Finset.card_singleton j
  have hκ_pos : 0 < κ := by linarith
  have hmult : Multiset.map hA.eigenvalues Finset.univ.val = Multiset.map d Finset.univ.val := by
    have hchar : A.charpoly = ∏ i : Fin (2 * r), (Polynomial.X - Polynomial.C (d i : ℂ)) :=
      Matrix.charpoly_diagonal _
    have hroots1 := hA.roots_charpoly_eq_eigenvalues
    rw [hchar] at hroots1
    have hroots2 : (∏ i : Fin (2 * r), (Polynomial.X - Polynomial.C (d i : ℂ))).roots =
        Multiset.map (fun i ↦ (d i : ℂ)) Finset.univ.val := by
      rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦
        Polynomial.X_sub_C_ne_zero _)]
      simp [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    have hcmap : Multiset.map (fun x : ℝ ↦ (x : ℂ)) (Multiset.map hA.eigenvalues Finset.univ.val) =
        Multiset.map (fun x : ℝ ↦ (x : ℂ)) (Multiset.map d Finset.univ.val) := by
      rw [Multiset.map_map, Multiset.map_map]
      simpa [Function.comp_def] using hroots1.symm.trans hroots2
    exact Multiset.map_injective Complex.ofReal_injective hcmap
  have hspec : HasRescaledSpectrum hA κ := by
    refine ⟨hκ.le, fun j ↦ ?_⟩
    have hmem : hA.eigenvalues j ∈ Multiset.map d Finset.univ.val := by
      rw [← hmult]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ j)
    rcases Multiset.mem_map.mp hmem with ⟨i, _, hi⟩
    rw [← hi]
    dsimp only [d]
    split_ifs
    · refine ⟨le_rfl, ?_⟩
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    · refine ⟨?_, le_rfl⟩
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
  have hcount_eq (c : ℝ) :
      Nat.card {j : Fin (2 * r) // hA.eigenvalues j = c} =
        (Finset.univ.filter fun i : Fin (2 * r) ↦ d i = c).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have h1 (f : Fin (2 * r) → ℝ) :
        (Finset.univ.filter fun i : Fin (2 * r) ↦ f i = c).card =
          Multiset.count c (Multiset.map f Finset.univ.val) := by
      rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
      change (Multiset.filter (fun i : Fin (2 * r) ↦ f i = c) Finset.univ.val).card = _
      congr 1
      refine Multiset.filter_congr fun i _ ↦ ?_
      exact eq_comm
    rw [h1 hA.eigenvalues, h1 d, hmult]
  have hlow_lt : (Finset.univ.filter fun i : Fin (2 * r) ↦ i.val < r).card = r := by
    have hequiv : {i : Fin (2 * r) // i.val < r} ≃ Fin r :=
      { toFun := fun ⟨i, hi⟩ ↦ ⟨i.val, hi⟩
        invFun := fun i ↦ ⟨⟨i.val, by omega⟩, i.isLt⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr hequiv, Fintype.card_fin]
  have hlow : (Finset.univ.filter fun i : Fin (2 * r) ↦ d i = 1 / (2 * κ)).card = r := by
    have hfilt : (Finset.univ.filter fun i : Fin (2 * r) ↦ d i = 1 / (2 * κ)) =
        Finset.univ.filter fun i : Fin (2 * r) ↦ i.val < r := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, d]
      split_ifs with hi
      · simp [hi]
      · simp [hi, hκ.ne']
    rw [hfilt, hlow_lt]
  have hhigh : (Finset.univ.filter fun i : Fin (2 * r) ↦ d i = 1 / 2).card = r := by
    have hfilt : (Finset.univ.filter fun i : Fin (2 * r) ↦ d i = 1 / 2) =
        Finset.univ.filter fun i : Fin (2 * r) ↦ ¬ (i.val < r) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, d]
      split_ifs with hi
      · simp [hi, hκ.ne']
      · simp [hi]
    rw [hfilt]
    have hcompl := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * r)))) (p := fun i : Fin (2 * r) ↦ i.val < r)
    rw [Finset.card_univ, Fintype.card_fin, hlow_lt] at hcompl
    omega
  refine ⟨A, hA, hsparse, hspec, ?_⟩
  rw [logSpecStdDev_eq_log_kappa_div_two_iff hspec hκ, hcount_eq, hcount_eq, hlow, hhigh,
    Fintype.card_fin]
  exact ⟨rfl, rfl⟩

end RescaledLogSpectrum

end Papers.arxiv_2504_11049

end
