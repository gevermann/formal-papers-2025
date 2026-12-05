module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amlan Sinha, Ryne Beeson, "Bi-Level Optimal
   Control Framework For Missed-Thrust-Design With First-Order Bounds On Maximum
   Missed-Thrust-Duration", arXiv:2512.18984, https://arxiv.org/abs/2512.18984v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Central Finite-Difference Jacobian Verification (`10⁻⁶` Error Bound)

Formalizes the second-order central finite-difference verification of automatic-differentiation (AD)
constraint Jacobians from `arXiv:2512.18984v1` (Section 5.3, `fig:jacobian_sparsity_ad_vs_fd`),
under standard Lean axioms:

* **Central difference quotient and relative difference**: `realCentralDiff` and
  `adFdRelDiff` (`‖J_AD - J_FD‖ / (1 + ‖J_FD‖)`).
* **Exact symmetric cubic Taylor remainder**: `realCentralDiff_sub_deriv_eq_integral`.
* **Second-order truncation bounds**: `(M₃ / 6) * ε ^ 2` for Banach-space maps
  (`norm_realCentralDiff_sub_deriv_le`), scalar maps (`abs_realCentralDiff_sub_deriv_le`), and
  AD vs. FD directional Jacobian columns (`relDiff_fderiv_centralDiff_le`), benchmark specialization
  at `ε = 10⁻⁶` (`adFdRelDiff_fderiv_centralDiff_le_ten_pow_neg_six`), and cubic sharpness witness
  (`realCentralDiff_cubic_sharp`).

## Source correspondence & errata

* `sections/experimental_results.tex` (Section 5.3, `fig:jacobian_sparsity_ad_vs_fd`).
* Source discrepancies: None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2512_18984

section CentralDifferenceVerification

/-- Symmetric second-order central finite-difference quotient
`(2 * ε)⁻¹ • (φ (s + ε) - φ (s - ε))` approximating `deriv φ s`. -/
noncomputable def realCentralDiff {F : Type*} [Sub F] [SMul ℝ F] (φ : ℝ → F) (s ε : ℝ) : F :=
  (2 * ε)⁻¹ • (φ (s + ε) - φ (s - ε))
theorem realCentralDiff_def {F : Type*} [Sub F] [SMul ℝ F] (φ : ℝ → F) (s ε : ℝ) :
    realCentralDiff φ s ε = (2 * ε)⁻¹ • (φ (s + ε) - φ (s - ε)) := by rfl
@[simp, grind =] theorem realCentralDiff_apply {F : Type*} [Sub F] [SMul ℝ F]
    (φ : ℝ → F) (s ε : ℝ) : realCentralDiff φ s ε = (2 * ε)⁻¹ • (φ (s + ε) - φ (s - ε)) := by rfl
theorem realCentralDiff_real_apply (φ : ℝ → ℝ) (s ε : ℝ) :
    realCentralDiff φ s ε = (φ (s + ε) - φ (s - ε)) / (2 * ε) := by
  rw [realCentralDiff_apply, smul_eq_mul, inv_mul_eq_div]

/-- Relative difference metric `‖J_AD - J_FD‖ / (1 + ‖J_FD‖)` comparing automatic differentiation
(`J_AD`) against finite differences (`J_FD`). -/
noncomputable def adFdRelDiff {F : Type*} [Norm F] [Sub F] (J_AD J_FD : F) : ℝ :=
  ‖J_AD - J_FD‖ / (1 + ‖J_FD‖)
theorem adFdRelDiff_def {F : Type*} [Norm F] [Sub F] (J_AD J_FD : F) :
    adFdRelDiff J_AD J_FD = ‖J_AD - J_FD‖ / (1 + ‖J_FD‖) := by rfl
@[simp, grind =] theorem adFdRelDiff_apply {F : Type*} [Norm F] [Sub F] (J_AD J_FD : F) :
    adFdRelDiff J_AD J_FD = ‖J_AD - J_FD‖ / (1 + ‖J_FD‖) := by rfl
theorem adFdRelDiff_real_apply (J_AD J_FD : ℝ) :
    adFdRelDiff J_AD J_FD = |J_AD - J_FD| / (1 + |J_FD|) := by
  simp [adFdRelDiff_apply, Real.norm_eq_abs]

/-- Nonnegativity of `adFdRelDiff`. -/
theorem adFdRelDiff_nonneg {F : Type*} [SeminormedAddCommGroup F] (J_AD J_FD : F) :
    0 ≤ adFdRelDiff J_AD J_FD := by
  rw [adFdRelDiff_apply]; exact div_nonneg (norm_nonneg _) (by positivity)

/-- Vanishing of `adFdRelDiff` iff `J_AD = J_FD`. -/
theorem adFdRelDiff_eq_zero_iff {F : Type*} [NormedAddCommGroup F] (J_AD J_FD : F) :
    adFdRelDiff J_AD J_FD = 0 ↔ J_AD = J_FD := by
  rw [adFdRelDiff_apply, div_eq_zero_iff]
  have hden : 1 + ‖J_FD‖ ≠ 0 := by positivity
  simp [hden, sub_eq_zero]

/-- Pointwise dominance `adFdRelDiff J_AD J_FD ≤ ‖J_AD - J_FD‖`. -/
theorem adFdRelDiff_le_norm_sub {F : Type*} [SeminormedAddCommGroup F] (J_AD J_FD : F) :
    adFdRelDiff J_AD J_FD ≤ ‖J_AD - J_FD‖ := by
  rw [adFdRelDiff_apply]
  exact div_le_self (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))

private lemma iteratedFDeriv_three_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : ℝ → F) (z c : ℝ) :
    iteratedFDeriv ℝ 3 φ z (fun _ ↦ c) = (c ^ 3) • (deriv^[3] φ z) := by
  have h1 : (fun _ : Fin 3 ↦ c) = fun _ : Fin 3 ↦ c • (1 : ℝ) :=
    funext fun _ ↦ ((smul_eq_mul c 1).trans (mul_one c)).symm
  rw [h1, ContinuousMultilinearMap.map_smul_univ]; simp only [Fin.prod_const]
  rw [← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iterate]

private lemma interval_mem_Icc_abs {s ε t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    s + t * ε ∈ Icc (s - |ε|) (s + |ε|) ∧ s - t * ε ∈ Icc (s - |ε|) (s + |ε|) := by
  have habs : |t * ε| ≤ |ε| := by
    rw [abs_mul, abs_of_nonneg ht.1]; exact mul_le_of_le_one_left (abs_nonneg ε) ht.2
  obtain ⟨hlo, hhi⟩ := abs_le.1 habs
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma intervalIntegrable_one_sub_sq_deriv3 {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {φ : ℝ → F} {s ε ε' : ℝ}
    (hφ : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 3 φ (s + t * ε')) :
    IntervalIntegrable
      (fun t ↦ (1 - t) ^ 2 • ((ε ^ 3) • deriv^[3] φ (s + t * ε'))) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le zero_le_one]; intro t ht
  have hcont3 : ContinuousAt (iteratedFDeriv ℝ 3 φ) (s + t * ε') :=
    ((hφ t ht).iteratedFDeriv_right (i := 3) (m := 0) (by norm_num)).continuousAt
  have hev : ContinuousAt (fun r ↦ iteratedFDeriv ℝ 3 φ (s + r * ε') (fun _ ↦ (1 : ℝ))) t :=
    (hcont3.comp (x := t) (by fun_prop)).eval_const _
  have h3 : deriv^[3] φ = fun z ↦ iteratedFDeriv ℝ 3 φ z (fun _ : Fin 3 ↦ (1 : ℝ)) :=
    funext fun z ↦ by rw [← iteratedDeriv_eq_iterate, iteratedDeriv_eq_iteratedFDeriv]
  have hev3 : ContinuousAt (fun r ↦ deriv^[3] φ (s + r * ε')) t := by rw [h3]; exact hev
  exact (((continuousAt_const.sub continuousAt_id).pow 2).smul
    (continuousAt_const.smul hev3)).continuousWithinAt

/-- Exact symmetric integral remainder formula for central differences of a `C^3` Banach-valued
function: `realCentralDiff φ s ε - deriv φ s = (ε ^ 2 / 2) • ∫_0^1 ((1 - t)^2 / 2) •
(φ'''(s + tε) + φ'''(s - tε)) dt`. -/
theorem realCentralDiff_sub_deriv_eq_integral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (φ : ℝ → F) (s ε : ℝ) (hε : ε ≠ 0)
    (hφ : ∀ z ∈ Icc (s - |ε|) (s + |ε|), ContDiffAt ℝ 3 φ z) :
    realCentralDiff φ s ε - deriv φ s =
      (ε ^ 2 / 2) • ∫ t in (0 : ℝ)..1,
        ((1 - t) ^ 2 / 2 : ℝ) • (deriv^[3] φ (s + t * ε) + deriv^[3] φ (s - t * ε)) := by
  have hφ_p : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 3 φ (s + t • ε) :=
    fun t ht ↦ hφ _ (interval_mem_Icc_abs (s := s) (ε := ε) ht).1
  have hφ_m : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 3 φ (s + t • (-ε)) := fun t ht ↦ by
    simpa only [smul_eq_mul, mul_neg, sub_eq_add_neg] using
      hφ _ (interval_mem_Icc_abs (s := s) (ε := ε) ht).2
  have hplus :=
    map_add_eq_sum_add_integral_iteratedFDeriv (f := φ) (x := s) (y := ε) (n := 2) hφ_p
  have hminus :=
    map_add_eq_sum_add_integral_iteratedFDeriv (f := φ) (x := s) (y := -ε) (n := 2) hφ_m
  have h1_apply : ∀ c : ℝ, iteratedFDeriv ℝ 1 φ s (fun _ ↦ c) = c • deriv φ s := fun c ↦ by
    rw [iteratedFDeriv_one_apply, ← toSpanSingleton_deriv,
      ContinuousLinearMap.toSpanSingleton_apply]
  have hsub_tay : φ (s + ε) - φ (s - ε) = (2 * ε) • deriv φ s + (1 / 2 : ℝ) • ∫ t in (0 : ℝ)..1,
      (1 - t) ^ 2 • ((ε ^ 3) • (deriv^[3] φ (s + t * ε) + deriv^[3] φ (s - t * ε))) := by
    have hsum_plus : ∑ k ∈ Finset.range 3,
        (Nat.factorial k : ℝ)⁻¹ • iteratedFDeriv ℝ k φ s (fun _ ↦ ε) =
        φ s + ε • deriv φ s + ((2 : ℝ)⁻¹ • iteratedFDeriv ℝ 2 φ s (fun _ ↦ ε)) := by
      simp [Finset.sum_range_succ, iteratedFDeriv_zero_apply, h1_apply, Nat.factorial]
    have hsum_minus : ∑ k ∈ Finset.range 3,
        (Nat.factorial k : ℝ)⁻¹ • iteratedFDeriv ℝ k φ s (fun _ ↦ -ε) =
        φ s - ε • deriv φ s + ((2 : ℝ)⁻¹ • iteratedFDeriv ℝ 2 φ s (fun _ ↦ -ε)) := by
      simp [Finset.sum_range_succ, iteratedFDeriv_zero_apply, h1_apply, Nat.factorial,
        neg_smul, sub_eq_add_neg]
    have heven2 : iteratedFDeriv ℝ 2 φ s (fun _ ↦ -ε) = iteratedFDeriv ℝ 2 φ s (fun _ ↦ ε) := by
      rw [show (fun _ : Fin 2 ↦ -ε) = fun _ ↦ (-1 : ℝ) • ε from funext fun _ ↦ by ring,
        ContinuousMultilinearMap.map_smul_univ]; norm_num
    have hderiv3_p : ∀ t, (1 - t) ^ 2 • iteratedFDeriv ℝ (2 + 1) φ (s + t • ε) (fun _ ↦ ε) =
        (1 - t) ^ 2 • ((ε ^ 3) • deriv^[3] φ (s + t * ε)) := fun t ↦ by
      rw [iteratedFDeriv_three_const]; simp [smul_eq_mul]
    have hderiv3_m : ∀ t, (1 - t) ^ 2 • iteratedFDeriv ℝ (2 + 1) φ (s + t • (-ε)) (fun _ ↦ -ε) =
        -((1 - t) ^ 2 • ((ε ^ 3) • deriv^[3] φ (s + t * (-ε)))) := fun t ↦ by
      rw [iteratedFDeriv_three_const, show (-ε) ^ 3 = -(ε ^ 3) by ring,
        neg_smul, smul_neg, smul_eq_mul]
    have h_int_p := intervalIntegrable_one_sub_sq_deriv3 (ε := ε) hφ_p
    have h_int_m := intervalIntegrable_one_sub_sq_deriv3 (ε := ε) (ε' := -ε)
      (fun t ht ↦ by simpa only [smul_eq_mul] using hφ_m t ht)
    rw [hplus, show s - ε = s + (-ε) from sub_eq_add_neg s ε, hminus, hsum_plus, hsum_minus,
      heven2]
    simp_rw [hderiv3_p, hderiv3_m, intervalIntegral.integral_neg, Nat.factorial]
    rw [show (((2 : ℕ) : ℝ))⁻¹ = (1 / 2 : ℝ) by norm_num, smul_neg,
      show ∀ a b c d : F, (a + b) - (c + -d) = (a - c) + (b + d) from fun _ _ _ _ ↦ by abel,
      ← smul_add, ← intervalIntegral.integral_add h_int_p h_int_m,
      show (fun t ↦ (1 - t) ^ 2 • ((ε ^ 3) • deriv^[3] φ (s + t * ε)) +
          (1 - t) ^ 2 • ((ε ^ 3) • deriv^[3] φ (s + t * (-ε)))) = fun t ↦ (1 - t) ^ 2 •
          ((ε ^ 3) • (deriv^[3] φ (s + t * ε) + deriv^[3] φ (s - t * ε))) from
        funext fun t ↦ by simp [smul_add, mul_neg, sub_eq_add_neg]]
    simp [two_mul, smul_add, add_smul]
  rw [realCentralDiff_apply, hsub_tay, smul_add, smul_smul,
    inv_mul_cancel₀ (mul_ne_zero two_ne_zero hε), one_smul, add_sub_cancel_left,
    show (fun t ↦ (1 - t) ^ 2 • ((ε ^ 3) •
        (deriv^[3] φ (s + t * ε) + deriv^[3] φ (s - t * ε)))) = fun t ↦ (2 * ε ^ 3) •
        (((1 - t) ^ 2 / 2 : ℝ) • (deriv^[3] φ (s + t * ε) + deriv^[3] φ (s - t * ε))) from
      funext fun t ↦ by rw [smul_smul, smul_smul]; congr 1; ring,
    intervalIntegral.integral_smul, smul_smul, smul_smul]
  congr 1; field_simp [hε]

/-- **Second-order central-difference error bound (smooth neighborhood form)**: for `φ : ℝ → F`
that is `C^3` at every point of `[s - |ε|, s + |ε|]` (`ε ≠ 0`) with `‖deriv^[3] φ z‖ ≤ M₃`,
`‖realCentralDiff φ s ε - deriv φ s‖ ≤ (M₃ / 6) * ε ^ 2`. -/
theorem norm_realCentralDiff_sub_deriv_le_of_contDiffAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (φ : ℝ → F) (s ε M₃ : ℝ) (hε : ε ≠ 0)
    (hφ : ∀ z ∈ Icc (s - |ε|) (s + |ε|), ContDiffAt ℝ 3 φ z)
    (hM₃ : ∀ z ∈ Icc (s - |ε|) (s + |ε|), ‖deriv^[3] φ z‖ ≤ M₃) :
    ‖realCentralDiff φ s ε - deriv φ s‖ ≤ (M₃ / 6) * ε ^ 2 := by
  rw [realCentralDiff_sub_deriv_eq_integral φ s ε hε hφ, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  have hbound : ‖∫ t in (0 : ℝ)..1,
      ((1 - t) ^ 2 / 2 : ℝ) • (deriv^[3] φ (s + t * ε) + deriv^[3] φ (s - t * ε))‖ ≤
      ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * M₃ := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun t ht ↦ ?_)
      (((continuous_const.sub continuous_id).pow 2 |>.mul continuous_const).intervalIntegrable
        0 1)
    have hmem := interval_mem_Icc_abs (s := s) (ε := ε) (Ioc_subset_Icc_self ht)
    have hn1 := hM₃ _ hmem.1; have hn2 := hM₃ _ hmem.2
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc ((1 - t) ^ 2 / 2) * ‖deriv^[3] φ (s + t * ε) + deriv^[3] φ (s - t * ε)‖
        ≤ ((1 - t) ^ 2 / 2) * (‖deriv^[3] φ (s + t * ε)‖ + ‖deriv^[3] φ (s - t * ε)‖) := by
          gcongr; exact norm_add_le _ _
      _ ≤ ((1 - t) ^ 2 / 2) * (M₃ + M₃) := by gcongr
      _ = (1 - t) ^ 2 * M₃ := by ring
  have hint_sq : ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * M₃ = M₃ / 3 := by
    rw [intervalIntegral.integral_mul_const, show ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 =
        ∫ t in (0 : ℝ)..1, t ^ 2 by simpa only [sub_zero, sub_self] using
          intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ 2) (1 : ℝ) (a := 0) (b := 1),
      integral_pow]; norm_num; ring
  linarith [mul_le_mul_of_nonneg_left (hbound.trans_eq hint_sq) (by positivity : 0 ≤ ε ^ 2 / 2)]

private lemma tendsto_shift_eval_Icc {F : Type*} [TopologicalSpace F]
    {φ : ℝ → F} {s ε : ℝ} {θ : ℕ → ℝ} (hθ_lim : Tendsto θ atTop (𝓝 1))
    (hcont : ContinuousOn φ (Icc (s - |ε|) (s + |ε|)))
    (hmem : ∀ n : ℕ, s + θ n * ε ∈ Icc (s - |ε|) (s + |ε|))
    (hend : s + ε ∈ Icc (s - |ε|) (s + |ε|)) :
    Tendsto (fun n : ℕ ↦ φ (s + θ n * ε)) atTop (𝓝 (φ (s + ε))) :=
  (hcont (s + ε) hend).tendsto.comp <| tendsto_nhdsWithin_iff.2
    ⟨by simpa using tendsto_const_nhds.add (hθ_lim.mul_const ε), Filter.Eventually.of_forall hmem⟩

/-- **Second-order central-difference error bound**: for any `φ : ℝ → F` into a real Banach space
that is `ContDiffOn ℝ 3 φ (Icc (s - |ε|) (s + |ε|))` with `‖deriv^[3] φ z‖ ≤ M₃` throughout
`[s - |ε|, s + |ε|]` (`ε ≠ 0`), `‖realCentralDiff φ s ε - deriv φ s‖ ≤ (M₃ / 6) * ε ^ 2`. -/
theorem norm_realCentralDiff_sub_deriv_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (φ : ℝ → F) (s ε M₃ : ℝ) (hε : ε ≠ 0)
    (hφ : ContDiffOn ℝ 3 φ (Icc (s - |ε|) (s + |ε|)))
    (hM₃ : ∀ z ∈ Icc (s - |ε|) (s + |ε|), ‖deriv^[3] φ z‖ ≤ M₃) :
    ‖realCentralDiff φ s ε - deriv φ s‖ ≤ (M₃ / 6) * ε ^ 2 := by
  let θ : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hθ_pos : ∀ n : ℕ, 0 < θ n := fun n ↦ by
    dsimp [θ]; rw [sub_pos, div_lt_one (by positivity)]; linarith
  have hθ_lt : ∀ n : ℕ, θ n < 1 := fun n ↦ by dsimp [θ]; rw [sub_lt_self_iff]; positivity
  have hbound_n : ∀ n : ℕ, ‖realCentralDiff φ s (θ n * ε) - deriv φ s‖ ≤
      (M₃ / 6) * (θ n * ε) ^ 2 := fun n ↦ by
    have hsub : Icc (s - |θ n * ε|) (s + |θ n * ε|) ⊆ Ioo (s - |ε|) (s + |ε|) := fun z hz ↦ by
      have hlt : |θ n * ε| < |ε| := by
        rw [abs_mul, abs_of_pos (hθ_pos n)]; exact mul_lt_of_lt_one_left (abs_pos.2 hε) (hθ_lt n)
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    refine norm_realCentralDiff_sub_deriv_le_of_contDiffAt φ s (θ n * ε) M₃
      (mul_ne_zero (hθ_pos n).ne' hε)
      (fun z hz ↦ (hφ.mono Ioo_subset_Icc_self).contDiffAt (isOpen_Ioo.mem_nhds (hsub hz)))
      (fun z hz ↦ hM₃ z (Ioo_subset_Icc_self (hsub hz)))
  have hθ_lim : Tendsto θ atTop (𝓝 1) := by
    simpa [θ] using tendsto_const_nhds.sub
      ((tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
        (f₂ := fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) fun n ↦ by
          dsimp [Function.comp_def]; push_cast; ring)
  have hp_lim := tendsto_shift_eval_Icc (ε := ε) hθ_lim hφ.continuousOn
    (fun n ↦ (interval_mem_Icc_abs (s := s) (ε := ε) ⟨(hθ_pos n).le, (hθ_lt n).le⟩).1)
    ⟨by linarith [neg_abs_le ε], by linarith [le_abs_self ε]⟩
  have hm_lim := tendsto_shift_eval_Icc (ε := -ε) hθ_lim
    (by simpa only [abs_neg] using hφ.continuousOn)
    (fun n ↦ by
      simpa only [abs_neg, mul_neg, sub_eq_add_neg] using
        (interval_mem_Icc_abs (s := s) (ε := ε) ⟨(hθ_pos n).le, (hθ_lt n).le⟩).2)
    (by rw [abs_neg]; exact ⟨by linarith [le_abs_self ε], by linarith [neg_abs_le ε]⟩)
  have hlhs : Tendsto (fun n : ℕ ↦ ‖realCentralDiff φ s (θ n * ε) - deriv φ s‖) atTop
      (𝓝 ‖realCentralDiff φ s ε - deriv φ s‖) := by
    have hinv : Tendsto (fun n : ℕ ↦ (2 * (θ n * ε))⁻¹) atTop (𝓝 (2 * ε)⁻¹) := by
      simpa using (tendsto_const_nhds.mul (hθ_lim.mul_const ε)).inv₀
        (mul_ne_zero two_ne_zero (mul_ne_zero one_ne_zero hε))
    have hm_lim' : Tendsto (fun n : ℕ ↦ φ (s - θ n * ε)) atTop (𝓝 (φ (s - ε))) := by
      simpa only [mul_neg, sub_eq_add_neg] using hm_lim
    simpa [realCentralDiff_apply] using
      ((hinv.smul (hp_lim.sub hm_lim')).sub tendsto_const_nhds).norm
  exact le_of_tendsto_of_tendsto' hlhs
    (by simpa using tendsto_const_nhds.mul ((hθ_lim.mul_const ε).pow 2)) hbound_n

/-- Real-valued scalar specialization of `norm_realCentralDiff_sub_deriv_le`. -/
theorem abs_realCentralDiff_sub_deriv_le (φ : ℝ → ℝ) (s ε M₃ : ℝ) (hε : ε ≠ 0)
    (hφ : ContDiffOn ℝ 3 φ (Icc (s - |ε|) (s + |ε|)))
    (hM₃ : ∀ z ∈ Icc (s - |ε|) (s + |ε|), |deriv^[3] φ z| ≤ M₃) :
    |(φ (s + ε) - φ (s - ε)) / (2 * ε) - deriv φ s| ≤ (M₃ / 6) * ε ^ 2 := by
  simpa only [realCentralDiff_real_apply, Real.norm_eq_abs] using
    norm_realCentralDiff_sub_deriv_le φ s ε M₃ hε hφ fun z hz ↦
      by simpa [Real.norm_eq_abs] using hM₃ z hz

/-- Pointwise relative difference bound:
`‖deriv φ s - realCentralDiff φ s ε‖ / (1 + ‖realCentralDiff φ s ε‖) ≤ (M₃ / 6) * ε ^ 2`. -/
theorem relDiff_centralDiff_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (φ : ℝ → F) (s ε M₃ : ℝ) (hε : ε ≠ 0)
    (hφ : ContDiffOn ℝ 3 φ (Icc (s - |ε|) (s + |ε|)))
    (hM₃ : ∀ z ∈ Icc (s - |ε|) (s + |ε|), ‖deriv^[3] φ z‖ ≤ M₃) :
    ‖deriv φ s - realCentralDiff φ s ε‖ / (1 + ‖realCentralDiff φ s ε‖) ≤ (M₃ / 6) * ε ^ 2 := by
  rw [norm_sub_rev]
  exact (div_le_self (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))).trans
    (norm_realCentralDiff_sub_deriv_le φ s ε M₃ hε hφ hM₃)

/-- Directional/Jacobian-column relative difference bound comparing the exact AD directional
derivative `J_AD = fderiv ℝ c z v` against the central-difference FD approximation
`J_FD = (2 * ε)⁻¹ • (c (z + ε • v) - c (z - ε • v))`. -/
theorem relDiff_fderiv_centralDiff_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (c : E → F) (z v : E) (ε M₃ : ℝ) (hε : ε ≠ 0)
    (hc_diff : DifferentiableAt ℝ c z)
    (hc_c3 : ContDiffOn ℝ 3 (fun t : ℝ ↦ c (z + t • v)) (Icc (-|ε|) |ε|))
    (hM₃ : ∀ t ∈ Icc (-|ε|) |ε|, ‖deriv^[3] (fun r : ℝ ↦ c (z + r • v)) t‖ ≤ M₃) :
    let J_AD := fderiv ℝ c z v
    let J_FD := (2 * ε)⁻¹ • (c (z + ε • v) - c (z - ε • v))
    ‖J_AD - J_FD‖ / (1 + ‖J_FD‖) ≤ (M₃ / 6) * ε ^ 2 := by
  intro J_AD J_FD
  let φ : ℝ → F := fun t ↦ c (z + t • v)
  have hc_at : HasFDerivAt c (fderiv ℝ c z) (z + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hc_diff.hasFDerivAt
  have had : deriv φ 0 = J_AD :=
    (hc_at.comp_hasDerivAt 0
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z)).deriv
  have hfd : realCentralDiff φ 0 ε = J_FD := by
    simp [φ, J_FD, realCentralDiff_apply, neg_smul, sub_eq_add_neg]
  have hrel := relDiff_centralDiff_le φ 0 ε M₃ hε
    (by simpa only [zero_sub, zero_add] using hc_c3)
    (by simpa only [zero_sub, zero_add] using hM₃)
  rwa [had, hfd] at hrel

/-- Specialization of `adFdRelDiff` to the central-difference step size
`ε = (10 : ℝ) ^ (-6 : ℤ)` (`10⁻⁶`), yielding the `(M₃ / 6) * 10⁻¹²` truncation envelope. -/
theorem adFdRelDiff_fderiv_centralDiff_le_ten_pow_neg_six
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (c : E → F) (z v : E) (M₃ : ℝ)
    (hc_diff : DifferentiableAt ℝ c z)
    (hc_c3 : ContDiffOn ℝ 3 (fun t : ℝ ↦ c (z + t • v))
      (Icc (-|(10 : ℝ) ^ (-6 : ℤ)|) |(10 : ℝ) ^ (-6 : ℤ)|))
    (hM₃ : ∀ t ∈ Icc (-|(10 : ℝ) ^ (-6 : ℤ)|) |(10 : ℝ) ^ (-6 : ℤ)|,
      ‖deriv^[3] (fun r : ℝ ↦ c (z + r • v)) t‖ ≤ M₃) :
    let ε : ℝ := (10 : ℝ) ^ (-6 : ℤ)
    let J_AD := fderiv ℝ c z v
    let J_FD := (2 * ε)⁻¹ • (c (z + ε • v) - c (z - ε • v))
    adFdRelDiff J_AD J_FD ≤ (M₃ / 6) * (10 : ℝ) ^ (-12 : ℤ) := by
  intro ε J_AD J_FD
  have hε : ε ≠ 0 := by positivity
  have hle := relDiff_fderiv_centralDiff_le c z v ε M₃ hε hc_diff hc_c3 hM₃
  have hsq : ε ^ 2 = (10 : ℝ) ^ (-12 : ℤ) := by dsimp [ε]; norm_num
  rwa [adFdRelDiff_apply, ← hsq]

/-- Sharpness of the `(M₃ / 6) * ε ^ 2` central-difference error constant: for `φ(t) = t ^ 3` at
`s = 0` (`φ''' = 6`, `M₃ = 6`), `|realCentralDiff φ 0 ε - deriv φ 0| = (6 / 6) * ε ^ 2` for every
`ε ≠ 0`. -/
theorem realCentralDiff_cubic_sharp (ε : ℝ) (hε : ε ≠ 0) :
    let φ : ℝ → ℝ := fun t ↦ t ^ 3
    |realCentralDiff φ 0 ε - deriv φ 0| = (6 / 6 : ℝ) * ε ^ 2 := by
  intro φ
  have hd0 : deriv φ 0 = 0 := by simp [φ]
  rw [hd0, sub_zero, realCentralDiff_real_apply]
  have hquot : (φ (0 + ε) - φ (0 - ε)) / (2 * ε) = ε ^ 2 := by
    dsimp [φ]; field_simp [hε]; ring
  rw [hquot, abs_of_nonneg (sq_nonneg ε)]; ring

end CentralDifferenceVerification

end Papers.arxiv_2512_18984
