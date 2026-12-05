module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anik Burman, Elizabeth L. Ogburn, Abhirup
   Datta, "Robust Spatial Confounding Adjustment via Basis Voting", arXiv:2510.22464 (v2),
   https://arxiv.org/abs/2510.22464. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22464.DropOneCounterexamples
public import Papers.arxiv_2510_22464.TruncatedVariance

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Finite-Sample Unbiasedness Transition, Nonzero-Tail Witness, and Legendre Threshold Decay

Non-vacuity and sharpness witnesses for repaired Theorem 3(c)
(`integral_dropOneCandidateEst_of_integrable`), Lemma 6 (Section S3,
`integral_sq_mul_basisTail_lt_of_truncation`), and Theorem 4
(`\label{thm:asm-var-comparison}`, `dropOneAsympVar_lt_projAsympVar`), together with
shifted-Legendre growth and `O(1 / d)` threshold-decay theorems substantiating why the
uniform-in-`j` Lemma 6 invocation at `arxiv.tex:1498` breaks down as `d → ∞`.

## Main declarations

* `Papers.arxiv_2510_22464.shiftedLegendre_dropOne_unbiased_three`: `n = 3, d = 2`
  phase-transition and non-vacuity witness on `unitIntervalVolume` with
  `Polynomial.shiftedLegendreOrthonormal`, showing all hypotheses of
  `integral_dropOneCandidateEst_of_integrable` hold and `∫ ω, dropOneCandidateEst ... ∂P = β`.
* `Papers.arxiv_2510_22464.walshTruncWitnessX`,
  `Papers.arxiv_2510_22464.walshTruncWitnessU`,
  `Papers.arxiv_2510_22464.walsh_truncatedVariance_nonzeroTail_witness`: Walsh-basis witness at
  `d = 5, j = 3` in the nonzero-tail regime (`λ_5 = 0`, `tailResidualVar = 1 / 16`), verifying all
  hypotheses of Lemma 6 (Section S3) and Theorem 4 and proving `dropOneAsympVar < projAsympVar`.
* `Papers.arxiv_2510_22464.shiftedLegendre_sup_norm_ge`,
  `Papers.arxiv_2510_22464.shiftedLegendre_minBasisCrossQuadForm_le`,
  `Papers.arxiv_2510_22464.shiftedLegendre_lemma6_threshold_tendsto_zero`: sup-norm lower bound
  `M(d) ≥ √(2 d - 1)`, explicit `O(1 / d)` decay bound `c_*(2 m + 1) ≤ 3 / (4 m + 3)` via the
  symmetrized test polynomial `(4 x (1 - x)) ^ m`, and convergence `c_*(2 m + 1) → 0` and
  `c_*(2 m + 1) / (4 M(2 m + 1)²) → 0` as `m → ∞`.

## Source correspondence

From `arxiv.tex` (`arXiv:2510.22464v2`):
* `\label{thm:drop-est-prop}` (c): `shiftedLegendre_dropOne_unbiased_three`.
* `\label{lem:truncated-variance}` (Lemma 6, Section S3),
  `\label{thm:asm-var-comparison}` (Theorem 4): `walshTruncWitnessX`, `walshTruncWitnessU`,
  `walsh_truncatedVariance_nonzeroTail_witness`.
* `\label{thm:asm-var-comparison-proof}` (`arxiv.tex:1498`), `\label{lem:truncated-variance}`:
  `shiftedLegendre_sup_norm_ge`, `shiftedLegendre_minBasisCrossQuadForm_le`,
  `shiftedLegendre_lemma6_threshold_tendsto_zero`.

## Formalization notes

See `Papers/arxiv_2510_22464/README.md` (`## Formalization Notes`):
* `shiftedLegendre_dropOne_unbiased_three` complements `shiftedLegendre_dropOneCounterexample` by
  proving that `n = 3` restores Bochner integrability and exact finite-sample unbiasedness
  `𝔼[β̂_{-1,3}] = β`.
* `shiftedLegendre_sup_norm_ge`, `shiftedLegendre_minBasisCrossQuadForm_le`, and
  `shiftedLegendre_lemma6_threshold_tendsto_zero` witness why the uniform-in-`j` Lemma 6
  invocation in Theorem 4 (`arxiv.tex:1498`) breaks down as `d → ∞` for the shifted Legendre basis
  on `(0, 1)`, complementing the fixed-`j` eventual-in-`d` argument in `TruncatedVariance.lean`.
-/

public section

namespace Papers.arxiv_2510_22464

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Matrix RealInnerProductSpace Papers.arxiv_2510_22464

/-! ### 1. Finite-Sample Unbiasedness at `n = 3, d = 2` (Shifted Legendre Basis) -/

section ShiftedLegendreThree

private lemma shiftedLegendre_one_sub (x y : ℝ) :
    Polynomial.shiftedLegendreOrthonormal 1 x - Polynomial.shiftedLegendreOrthonormal 1 y =
      2 * Real.sqrt 3 * (x - y) := by
  simp only [Polynomial.shiftedLegendreOrthonormal_apply, Polynomial.legendre_one,
    Polynomial.eval_X]
  norm_num; ring

private lemma prod_unitInterval_diag_zero :
    (unitIntervalVolume.prod unitIntervalVolume) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
  rw [Measure.measure_prod_null (measurableSet_eq_fun measurable_fst measurable_snd)]
  filter_upwards with x
  have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
  rw [hpre, unitIntervalVolume_def, Measure.restrict_apply (measurableSet_singleton x)]
  exact measure_mono_null Set.inter_subset_left Real.volume_singleton

private lemma dropOne_nonsingular_three_of_ne {α Ω : Type*} (β : ℝ) {h : ℕ → α → ℝ}
    (hh0 : ∀ s, h 0 s = 1) (S : ℕ → Ω → α) (ε : ℕ → Ω → ℝ) {ω : Ω}
    (hne : h 1 (S 0 ω) ≠ h 1 (S 1 ω)) :
    IsUnit ((basisEvalMatrix h S 3 2 ω)ᵀ * basisEvalMatrix h S 3 2 ω) ∧
      IsUnit ((dropOneBasisMatrix h S 3 2 ⟨1, by decide⟩ ω)ᵀ *
        dropOneBasisMatrix h S 3 2 ⟨1, by decide⟩ ω) ∧
      dotProduct (projExposureVec (h 1) h S 3 2 ω)
        (((1 : Matrix (Fin 3) (Fin 3) ℝ) - dropOneProjMatrix h S 3 2 ⟨1, by decide⟩ ω) *ᵥ
          projExposureVec (h 1) h S 3 2 ω) ≠ 0 ∧
      dropOneCandidateEst β (h 1) (h 0) h S ε 2 ⟨1, by decide⟩ 3 ω =
        β + (∑ i : Fin 3, (h 1 (S i ω) - (h 1 (S 0 ω) + h 1 (S 1 ω) + h 1 (S 2 ω)) / 3) *
            ε i ω) /
          (∑ i : Fin 3, (h 1 (S i ω) - (h 1 (S 0 ω) + h 1 (S 1 ω) + h 1 (S 2 ω)) / 3) ^ 2) := by
  set j : Fin 2 := ⟨1, by decide⟩
  set x : Fin 3 → ℝ := fun i ↦ h 1 (S i ω)
  set xbar : ℝ := (x 0 + x 1 + x 2) / 3
  set Sxx : ℝ := ∑ i : Fin 3, (x i - xbar) ^ 2
  have hSxx_eq : 3 * Sxx = (x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2 - x 0) ^ 2 := by
    simp only [Sxx, Fin.sum_univ_three, xbar]; ring
  have hSxx_pos : 0 < Sxx := by
    have h01 : 0 < (x 0 - x 1) ^ 2 := sq_pos_iff.mpr (sub_ne_zero.mpr hne)
    nlinarith [hSxx_eq, sq_nonneg (x 1 - x 2), sq_nonneg (x 2 - x 0)]
  set Hd := basisEvalMatrix h S 3 2 ω; set G := Hdᵀ * Hd
  have hG_det : G.det = 3 * Sxx := by
    rw [Matrix.det_fin_two G]
    have hG : ∀ u v : Fin 2, G u v = h u.1 (S 0 ω) * h v.1 (S 0 ω) +
        h u.1 (S 1 ω) * h v.1 (S 1 ω) + h u.1 (S 2 ω) * h v.1 (S 2 ω) := fun u v ↦ by
      simp [G, Hd, Matrix.mul_apply, Fin.sum_univ_three, basisEvalMatrix_apply]
    rw [hG 0 0, hG 1 1, hG 0 1, hG 1 0, hSxx_eq]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hh0, x]; ring
  have hG_unit : IsUnit G := by
    rw [G.isUnit_iff_isUnit_det, hG_det, isUnit_iff_ne_zero]; linarith
  let u₀ : {u : Fin 2 // u ≠ j} := ⟨0, by decide⟩
  have hu_uniq : ∀ u : {u : Fin 2 // u ≠ j}, u = u₀ := by
    rintro ⟨⟨u, hlt⟩, hu⟩
    have hu_ne : u ≠ 1 := fun h1 ↦ hu (Fin.ext (by subst h1; rfl))
    exact Subtype.ext (Fin.ext (by dsimp [u₀]; omega))
  have huniv : (Finset.univ : Finset {u : Fin 2 // u ≠ j}) = {u₀} :=
    Finset.ext fun u ↦ ⟨fun _ ↦ Finset.mem_singleton.mpr (hu_uniq u), fun _ ↦ Finset.mem_univ u⟩
  set Hmj := dropOneBasisMatrix h S 3 2 j ω; set D := Hmjᵀ * Hmj
  have hHmj_entry : ∀ (i : Fin 3) (u : {u : Fin 2 // u ≠ j}), Hmj i u = 1 := fun i u ↦ by
    rw [hu_uniq u]; simp [Hmj, u₀, dropOneBasisMatrix_apply, hh0]
  have hD_entry : ∀ u v : {u : Fin 2 // u ≠ j}, D u v = 3 := fun u v ↦ by
    simp only [D, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      hHmj_entry]; norm_num
  have hmul3 : D * ((1 / 3 : ℝ) • (1 : Matrix _ _ ℝ)) = 1 := by
    ext a b; rw [hu_uniq a, hu_uniq b, Matrix.mul_apply, huniv, Finset.sum_singleton,
      hD_entry]; simp
  have hD_unit : IsUnit D := ⟨⟨D, (1 / 3 : ℝ) • 1, hmul3, by
    ext a b; rw [hu_uniq a, hu_uniq b, Matrix.mul_apply, huniv, Finset.sum_singleton,
      hD_entry]; simp⟩,
    rfl⟩
  have hD_inv : ∀ u v : {u : Fin 2 // u ≠ j}, D⁻¹ u v = 1 / 3 := fun u v ↦ by
    have hinv : D⁻¹ = (1 / 3 : ℝ) • (1 : Matrix _ _ ℝ) :=
      calc D⁻¹ = (D⁻¹ * D) * ((1 / 3 : ℝ) • 1) := by rw [Matrix.mul_assoc, hmul3, Matrix.mul_one]
        _ = (1 / 3 : ℝ) • 1 := by
            rw [Matrix.nonsing_inv_mul _ (D.isUnit_iff_isUnit_det.mp hD_unit), Matrix.one_mul]
    rw [hinv, hu_uniq u, hu_uniq v]; simp
  have hPmj_entry : ∀ i₁ i₂ : Fin 3, dropOneProjMatrix h S 3 2 j ω i₁ i₂ = 1 / 3 := fun i₁ i₂ ↦ by
    rw [dropOneProjMatrix_def, colProjMatrix_def]; change (Hmj * D⁻¹ * Hmjᵀ) i₁ i₂ = 1 / 3
    rw [Matrix.mul_apply, huniv, Finset.sum_singleton, Matrix.mul_apply, huniv,
      Finset.sum_singleton, Matrix.transpose_apply, hHmj_entry, hD_inv, hHmj_entry]; ring
  set R := (1 : Matrix (Fin 3) (Fin 3) ℝ) - dropOneProjMatrix h S 3 2 j ω
  have hXnd : projExposureVec (h 1) h S 3 2 ω = x := by
    rw [projExposureVec_def, show exposureVec (h 1) S 3 ω = basisEvalVec h S 3 j ω from
      funext fun i ↦ by simp [j], basisProjMatrix_mulVec_basisEvalVec j hG_unit]
    ext i; simp [x, j]
  have hRX_eq : R.mulVec x = fun i ↦ x i - xbar := funext fun i ↦ by
    fin_cases i <;>
    · simp only [R, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.sub_apply,
        Matrix.one_apply, hPmj_entry, Fin.isValue, xbar]; norm_num; ring
  have hP2_RX : (basisProjMatrix h S 3 2 ω).mulVec (R.mulVec x) = R.mulVec x := by
    rw [show R.mulVec x = Hd.mulVec (fun u : Fin 2 ↦ if u = 0 then -xbar else 1) from
      funext fun i ↦ by
        rw [hRX_eq]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Hd, basisEvalMatrix_apply,
          Fin.val_zero, Fin.val_one, hh0, Fin.isValue, ↓reduceIte, one_ne_zero, x]; ring,
      basisProjMatrix_def]
    exact colProjMatrix_mulVec_mulVec_eq_self hG_unit _
  have hdenom_val : dotProduct (projExposureVec (h 1) h S 3 2 ω)
      (R.mulVec (projExposureVec (h 1) h S 3 2 ω)) = Sxx := by
    rw [hXnd, hRX_eq]; simp only [dotProduct, Sxx, Fin.sum_univ_three, xbar]; ring
  have hnum_val : dotProduct (projExposureVec (h 1) h S 3 2 ω)
      (R.mulVec (projOutcomeVec β (h 1) (h 0) h S ε 3 2 ω)) =
      β * Sxx + ∑ i : Fin 3, (x i - xbar) * ε i ω := by
    rw [hXnd, projOutcomeVec_def, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      show Rᵀ = R from by simp only [R, Matrix.transpose_sub, Matrix.transpose_one,
        dropOneProjMatrix_def, colProjMatrix_transpose],
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, basisProjMatrix_def,
      colProjMatrix_transpose, ← basisProjMatrix_def, hP2_RX, hRX_eq]
    simp only [dotProduct, Sxx, Fin.sum_univ_three, outcomeVec_apply, hh0, x, xbar]; ring
  refine ⟨hG_unit, hD_unit, by rw [hdenom_val]; exact hSxx_pos.ne', ?_⟩
  rw [dropOneCandidateEst_def]; dsimp only
  rw [show (1 : Matrix (Fin 3) (Fin 3) ℝ) - dropOneProjMatrix h S 3 2 ⟨1, by decide⟩ ω = R
    from rfl, hdenom_val, hnum_val]
  have hne0 : Sxx ≠ 0 := hSxx_pos.ne'
  rw [mul_add, mul_comm Sxx⁻¹ (β * Sxx), mul_inv_cancel_right₀ hne0, ← div_eq_inv_mul]
  rfl

private lemma lintegral_inv_sqrt_Ioc_le {c : ℝ} (hc : 0 < c) :
    ∫⁻ t in Set.Ioc (0 : ℝ) c, ENNReal.ofReal (Real.sqrt t)⁻¹ ≤
      ENNReal.ofReal (2 * Real.sqrt c) := by
  let S : ℕ → Set ℝ := fun n ↦ Set.Ioc (c / ((n : ℝ) + 2)) c
  have hS_mono : Monotone S := fun m n hmn t ht ↦
    ⟨lt_of_le_of_lt (div_le_div_of_nonneg_left hc.le (by positivity) (by gcongr)) ht.1, ht.2⟩
  have hS_union : (⋃ n : ℕ, S n) = Set.Ioc (0 : ℝ) c := by
    ext t; simp only [Set.mem_iUnion, Set.mem_Ioc, S]
    refine ⟨fun ⟨_, h1, h2⟩ ↦ ⟨lt_trans (by positivity) h1, h2⟩, fun ⟨ht0, htc⟩ ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (c / t)
    have h1 : c < (n : ℝ) * t := (div_lt_iff₀ ht0).mp hn
    exact ⟨n, (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).mpr (by nlinarith), htc⟩
  have hstep : ∀ n : ℕ,
      ∫⁻ t in S n, ENNReal.ofReal (Real.sqrt t)⁻¹ ≤ ENNReal.ofReal (2 * Real.sqrt c) := fun n ↦ by
    set δ : ℝ := c / ((n : ℝ) + 2); have hδ_pos : 0 < δ := by positivity
    have hδ_lt : δ < c := (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).mpr (by nlinarith)
    have hcont : ContinuousOn (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (Set.uIcc δ c) := by
      rw [Set.uIcc_of_le hδ_lt.le]; intro t ht
      exact (Real.continuous_sqrt.continuousAt.inv₀
        (Real.sqrt_pos.mpr (lt_of_lt_of_le hδ_pos ht.1)).ne').continuousWithinAt
    have hderiv : ∀ t ∈ Set.uIcc δ c,
        HasDerivAt (fun x : ℝ ↦ 2 * Real.sqrt x) (Real.sqrt t)⁻¹ t := fun t ht ↦ by
      rw [Set.uIcc_of_le hδ_lt.le] at ht; have ht_pos : 0 < t := lt_of_lt_of_le hδ_pos ht.1
      have hsr : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
      have hsimp : 2 * (1 / (2 * Real.sqrt t)) = (Real.sqrt t)⁻¹ := by field_simp [hsr]
      simpa only [hsimp] using (Real.hasDerivAt_sqrt ht_pos.ne').const_mul 2
    have hle_real : ∫ t in δ..c, (Real.sqrt t)⁻¹ ≤ 2 * Real.sqrt c := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
      linarith [Real.sqrt_nonneg δ]
    rw [show S n = Set.Ioc δ c from rfl, show ∫⁻ t in Set.Ioc δ c, ENNReal.ofReal (Real.sqrt t)⁻¹ =
        ENNReal.ofReal (∫ t in δ..c, (Real.sqrt t)⁻¹) from by
      rw [intervalIntegral.integral_of_le hδ_lt.le]
      exact (ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_lt.le).mp hcont.intervalIntegrable)
        (ae_of_all _ fun t ↦ inv_nonneg.mpr (Real.sqrt_nonneg t))).symm]
    exact ENNReal.ofReal_le_ofReal hle_real
  have hmeas_f : Measurable (fun t : ℝ ↦ ENNReal.ofReal (Real.sqrt t)⁻¹) :=
    ENNReal.measurable_ofReal.comp Real.continuous_sqrt.measurable.inv
  have hind_eq : (Set.Ioc (0 : ℝ) c).indicator (fun t : ℝ ↦ ENNReal.ofReal (Real.sqrt t)⁻¹) =
      fun t ↦ ⨆ n : ℕ, (S n).indicator (fun x : ℝ ↦ ENNReal.ofReal (Real.sqrt x)⁻¹) t := by
    ext t; by_cases ht : t ∈ Set.Ioc (0 : ℝ) c
    · rw [Set.indicator_of_mem ht]; obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp (hS_union.symm ▸ ht)
      refine le_antisymm (le_iSup_of_le n₀ (by rw [Set.indicator_of_mem hn₀])) (iSup_le fun n ↦ ?_)
      by_cases htn : t ∈ S n <;> [rw [Set.indicator_of_mem htn];
        (rw [Set.indicator_of_notMem htn]; exact zero_le)]
    · rw [Set.indicator_of_notMem ht]
      simp [show ∀ n, t ∉ S n from fun n hn ↦ ht (hS_union ▸ Set.mem_iUnion.mpr ⟨n, hn⟩)]
  rw [← lintegral_indicator measurableSet_Ioc, hind_eq, lintegral_iSup
    (fun n ↦ hmeas_f.indicator measurableSet_Ioc) fun m n hmn t ↦ by
      dsimp only; by_cases htm : t ∈ S m <;>
        [rw [Set.indicator_of_mem htm, Set.indicator_of_mem (hS_mono hmn htm)];
         (rw [Set.indicator_of_notMem htm]; exact zero_le)]]
  exact iSup_le fun n ↦ by rw [lintegral_indicator measurableSet_Ioc]; exact hstep n

private lemma lintegral_inv_sqrt_abs_sub_unitInterval {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) 1) :
    ∫⁻ s, ENNReal.ofReal (Real.sqrt |s - s₀|)⁻¹ ∂unitIntervalVolume ≤ ENNReal.ofReal 4 := by
  rw [unitIntervalVolume_def]; let f : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (Real.sqrt |s - s₀|)⁻¹
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ (Set.Ioo (0 : ℝ) s₀ ∪ {s₀}) ∪ Set.Ioo s₀ 1 := fun x hx ↦ by
    rcases lt_trichotomy x s₀ with hlt | rfl | hgt
    · exact Or.inl (Or.inl ⟨hx.1, hlt⟩)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr ⟨hgt, hx.2⟩
  have hsplit : ∫⁻ s in Set.Ioo (0 : ℝ) 1, f s ≤
      (∫⁻ s in Set.Ioo (0 : ℝ) s₀, f s) + (∫⁻ s in ({s₀} : Set ℝ), f s) +
        (∫⁻ s in Set.Ioo s₀ 1, f s) :=
    (lintegral_mono_set hsub).trans
      ((lintegral_union_le _ _ _).trans (add_le_add (lintegral_union_le _ _ _) le_rfl))
  have hbound : ∀ c : ℝ, 0 < c → c ≤ 1 →
      ∫⁻ t in Set.Ioo (0 : ℝ) c, ENNReal.ofReal (Real.sqrt t)⁻¹ ≤ ENNReal.ofReal 2 :=
    fun c hc hc1 ↦
      ((lintegral_mono_set Set.Ioo_subset_Ioc_self).trans (lintegral_inv_sqrt_Ioc_le hc)).trans
        (ENNReal.ofReal_le_ofReal (by
          have : Real.sqrt c ≤ 1 := (Real.sqrt_le_sqrt hc1).trans_eq Real.sqrt_one; linarith))
  have hleft : ∫⁻ s in Set.Ioo (0 : ℝ) s₀, f s ≤ ENNReal.ofReal 2 := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_sub_left_eq_self _ s₀,
      show (fun t : ℝ ↦ (Set.Ioo (0 : ℝ) s₀).indicator f (s₀ - t)) =
          (Set.Ioo (0 : ℝ) s₀).indicator (fun t ↦ ENNReal.ofReal (Real.sqrt t)⁻¹) from
        funext fun t ↦ by
          by_cases ht : t ∈ Set.Ioo (0 : ℝ) s₀
          · have hst : s₀ - t ∈ Set.Ioo (0 : ℝ) s₀ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
            rw [Set.indicator_of_mem hst, Set.indicator_of_mem ht]
            simp only [f, sub_sub_cancel_left, abs_neg, abs_of_pos ht.1]
          · rw [Set.indicator_of_notMem (fun h ↦ ht ⟨by linarith [h.2], by linarith [h.1]⟩),
              Set.indicator_of_notMem ht],
      lintegral_indicator measurableSet_Ioo]
    exact hbound s₀ hs₀.1 hs₀.2.le
  have hright : ∫⁻ s in Set.Ioo s₀ 1, f s ≤ ENNReal.ofReal 2 := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_add_left_eq_self _ s₀,
      show (fun t : ℝ ↦ (Set.Ioo s₀ 1).indicator f (s₀ + t)) =
          (Set.Ioo (0 : ℝ) (1 - s₀)).indicator (fun t ↦ ENNReal.ofReal (Real.sqrt t)⁻¹) from
        funext fun t ↦ by
          by_cases ht : t ∈ Set.Ioo (0 : ℝ) (1 - s₀)
          · have hst : s₀ + t ∈ Set.Ioo s₀ 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
            rw [Set.indicator_of_mem hst, Set.indicator_of_mem ht]
            simp only [f, add_sub_cancel_left, abs_of_pos ht.1]
          · rw [Set.indicator_of_notMem (fun h ↦ ht ⟨by linarith [h.1], by linarith [h.2]⟩),
              Set.indicator_of_notMem ht],
      lintegral_indicator measurableSet_Ioo]
    exact hbound (1 - s₀) (sub_pos.mpr hs₀.2) (by linarith [hs₀.1])
  calc ∫⁻ s in Set.Ioo (0 : ℝ) 1, f s
      ≤ (∫⁻ s in Set.Ioo (0 : ℝ) s₀, f s) + (∫⁻ s in ({s₀} : Set ℝ), f s) +
          (∫⁻ s in Set.Ioo s₀ 1, f s) := hsplit
    _ ≤ ENNReal.ofReal 2 + 0 + ENNReal.ofReal 2 := by
        rw [setLIntegral_measure_zero ({s₀} : Set ℝ) f Real.volume_singleton]
        exact add_le_add (add_le_add hleft le_rfl) hright
    _ = ENNReal.ofReal 4 := by
        rw [add_zero, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

private lemma map_three_locCoord (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (unitIntervalRademacherMeasure μ).map
        (fun ω ↦ (locCoord 0 ω, (locCoord 1 ω, locCoord 2 ω))) =
      μ.prod (μ.prod μ) := by
  have hS := isIIDSample_locCoord_unitIntervalRademacherMeasure μ
  have hmap_pi : (unitIntervalRademacherMeasure μ).map (fun ω (i : Fin 3) ↦ locCoord i ω) =
      Measure.pi (fun _ : Fin 3 ↦ μ) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i : Fin 3 ↦ (hS.measurable i).aemeasurable)).mp
      (hS.iIndepFun.precomp Fin.val_injective)]
    congr 1; funext i; exact hS.map_eq i
  have he12 : MeasurePreserving
      ((Prod.map id (MeasurableEquiv.finTwoArrow (α := ℝ))) ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0))
      (Measure.pi fun _ : Fin 3 ↦ μ) (μ.prod (μ.prod μ)) :=
    ((MeasurePreserving.id μ).prod (measurePreserving_finTwoArrow μ)).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin 3 ↦ μ) 0)
  rw [show (fun ω ↦ (locCoord 0 ω, (locCoord 1 ω, locCoord 2 ω))) =
      ((Prod.map id (MeasurableEquiv.finTwoArrow (α := ℝ))) ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0)) ∘
        (fun ω (i : Fin 3) ↦ locCoord i ω) from by ext ω <;> rfl,
    ← Measure.map_map he12.measurable (measurable_pi_iff.mpr fun (i : Fin 3) ↦ hS.measurable i),
    hmap_pi, he12.map_eq]

private lemma ae_locCoord_ne_of_pairMap {i k : ℕ}
    (hmap : (unitIntervalRademacherMeasure unitIntervalVolume).map
      (fun ω ↦ (locCoord i ω, locCoord k ω)) = unitIntervalVolume.prod unitIntervalVolume) :
    ∀ᵐ ω ∂unitIntervalRademacherMeasure unitIntervalVolume, locCoord i ω ≠ locCoord k ω := by
  have hS := isIIDSample_locCoord_unitIntervalRademacherMeasure unitIntervalVolume
  have hae_prod : ∀ᵐ p ∂(unitIntervalVolume.prod unitIntervalVolume), p.1 ≠ p.2 := by
    rw [ae_iff]; simpa only [Classical.not_not] using prod_unitInterval_diag_zero
  exact ae_of_ae_map ((hS.measurable i).prodMk (hS.measurable k)).aemeasurable
    (hmap ▸ hae_prod)

private lemma ae_locCoord_01_ne :
    ∀ᵐ ω ∂unitIntervalRademacherMeasure unitIntervalVolume, locCoord 0 ω ≠ locCoord 1 ω := by
  set μ := unitIntervalVolume; have hS := isIIDSample_locCoord_unitIntervalRademacherMeasure μ
  apply ae_locCoord_ne_of_pairMap
  have hmp : MeasurePreserving (fun p : ℝ × (ℝ × ℝ) ↦ (p.1, p.2.1)) (μ.prod (μ.prod μ))
      (μ.prod μ) := (MeasurePreserving.id μ).prod measurePreserving_fst
  change (unitIntervalRademacherMeasure μ).map ((fun p : ℝ × (ℝ × ℝ) ↦ (p.1, p.2.1)) ∘
    (fun ω ↦ (locCoord 0 ω, (locCoord 1 ω, locCoord 2 ω)))) = μ.prod μ
  rw [← Measure.map_map hmp.measurable
    ((hS.measurable 0).prodMk ((hS.measurable 1).prodMk (hS.measurable 2))),
    map_three_locCoord μ, hmp.map_eq]

private lemma shiftedLegendre_three_diff_le (β : ℝ) {ω : (ℕ → ℝ) × (ℕ → ℝ)}
    (h01 : locCoord 0 ω ≠ locCoord 1 ω) (h02 : locCoord 0 ω ≠ locCoord 2 ω)
    (hrad : ∀ i : Fin 3, |radNoiseCoord i ω| = 1) :
    |dropOneCandidateEst β (Polynomial.shiftedLegendreOrthonormal 1)
        (Polynomial.shiftedLegendreOrthonormal 0) Polynomial.shiftedLegendreOrthonormal
        locCoord radNoiseCoord 2 ⟨1, by decide⟩ 3 ω - β| ≤
      (Real.sqrt 3 / Real.sqrt 8) *
        (Real.sqrt |locCoord 1 ω - locCoord 0 ω|)⁻¹ *
        (Real.sqrt |locCoord 2 ω - locCoord 0 ω|)⁻¹ := by
  set h := Polynomial.shiftedLegendreOrthonormal
  set s0 := locCoord 0 ω; set s1 := locCoord 1 ω; set s2 := locCoord 2 ω
  have hne_h1 : h 1 s0 ≠ h 1 s1 := fun heq ↦ h01 (sub_eq_zero.mp
    (((mul_eq_zero.mp (by rw [← shiftedLegendre_one_sub]; exact sub_eq_zero.mpr heq)).resolve_left
      (by positivity))))
  have hval := (dropOne_nonsingular_three_of_ne β Polynomial.shiftedLegendreOrthonormal_zero
    locCoord radNoiseCoord hne_h1).2.2.2
  set x : Fin 3 → ℝ := fun i ↦ h 1 (locCoord i ω); set xbar : ℝ := (x 0 + x 1 + x 2) / 3
  set a : Fin 3 → ℝ := fun i ↦ x i - xbar; set Sxx : ℝ := ∑ i : Fin 3, (a i) ^ 2
  have hSxx_eq : Sxx = 4 * ((s0 - s1) ^ 2 + (s1 - s2) ^ 2 + (s2 - s0) ^ 2) := by
    have h3 : 3 * Sxx = (x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2 - x 0) ^ 2 := by
      simp only [Sxx, a, Fin.sum_univ_three, xbar]; ring
    have hsq : ∀ u v : ℝ, (h 1 u - h 1 v) ^ 2 = 12 * (u - v) ^ 2 := fun u v ↦ by
      rw [shiftedLegendre_one_sub, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
    have hd01 := hsq s0 s1; have hd12 := hsq s1 s2; have hd20 := hsq s2 s0
    change (x 0 - x 1) ^ 2 = _ at hd01; change (x 1 - x 2) ^ 2 = _ at hd12
    change (x 2 - x 0) ^ 2 = _ at hd20; linarith
  have hSxx_lb : 8 * |s1 - s0| * |s2 - s0| ≤ Sxx := by
    nlinarith [hSxx_eq, show (s0 - s1) ^ 2 = |s1 - s0| ^ 2 from by rw [sq_abs]; ring,
      (sq_abs (s2 - s0)).symm, sq_nonneg (s1 - s2), sq_nonneg (|s1 - s0| - |s2 - s0|)]
  have hd1_pos : 0 < |s1 - s0| := abs_pos.mpr (sub_ne_zero.mpr h01.symm)
  have hd2_pos : 0 < |s2 - s0| := abs_pos.mpr (sub_ne_zero.mpr h02.symm)
  have hSxx_pos : 0 < Sxx := lt_of_lt_of_le (by positivity) hSxx_lb
  have hnum_abs : |∑ i : Fin 3, a i * radNoiseCoord i ω| ≤ Real.sqrt 3 * Real.sqrt Sxx := by
    have htri : |∑ i : Fin 3, a i * radNoiseCoord i ω| ≤ |a 0| + |a 1| + |a 2| :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq
        (by simp only [Fin.sum_univ_three, abs_mul, hrad, mul_one])
    have hcs_sq : (|a 0| + |a 1| + |a 2|) ^ 2 ≤ 3 * Sxx := by
      have hSxx_exp : Sxx = |a 0| ^ 2 + |a 1| ^ 2 + |a 2| ^ 2 := by
        simp only [Sxx, Fin.sum_univ_three, sq_abs]
      nlinarith [hSxx_exp, sq_nonneg (|a 0| - |a 1|), sq_nonneg (|a 1| - |a 2|),
        sq_nonneg (|a 2| - |a 0|)]
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    exact htri.trans (Real.le_sqrt_of_sq_le hcs_sq)
  change dropOneCandidateEst β (h 1) (h 0) h locCoord radNoiseCoord 2 ⟨1, by decide⟩ 3 ω =
      β + (∑ i : Fin 3, a i * radNoiseCoord i ω) / Sxx at hval
  rw [hval, add_sub_cancel_left, abs_div, abs_of_pos hSxx_pos]
  have hstep1 : |∑ i : Fin 3, a i * radNoiseCoord i ω| / Sxx ≤ Real.sqrt 3 / Real.sqrt Sxx :=
    (div_le_div_of_nonneg_right hnum_abs hSxx_pos.le).trans_eq (by
      rw [div_eq_div_iff hSxx_pos.ne' (Real.sqrt_pos.mpr hSxx_pos).ne', mul_assoc,
        Real.mul_self_sqrt hSxx_pos.le])
  have hsr_lb : Real.sqrt 8 * Real.sqrt |s1 - s0| * Real.sqrt |s2 - s0| ≤ Real.sqrt Sxx := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hSxx_lb
  exact hstep1.trans
    ((div_le_div_of_nonneg_left (Real.sqrt_nonneg 3) (by positivity) hsr_lb).trans_eq (by ring))

private lemma measurable_ofReal_inv_sqrt_sub {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ}
    (hf : Measurable f) : Measurable (fun ω ↦ ENNReal.ofReal (Real.sqrt |f ω|)⁻¹) :=
  ENNReal.measurable_ofReal.comp
    (Real.continuous_sqrt.measurable.comp (continuous_abs.measurable.comp hf)).inv

private lemma integrable_shiftedLegendre_three_est (β : ℝ) :
    Integrable
      (dropOneCandidateEst β (Polynomial.shiftedLegendreOrthonormal 1)
        (Polynomial.shiftedLegendreOrthonormal 0) Polynomial.shiftedLegendreOrthonormal
        locCoord radNoiseCoord 2 ⟨1, by decide⟩ 3)
      (unitIntervalRademacherMeasure unitIntervalVolume) := by
  set μ := unitIntervalVolume; set P := unitIntervalRademacherMeasure μ
  set h := Polynomial.shiftedLegendreOrthonormal; set j : Fin 2 := ⟨1, by decide⟩
  set est := dropOneCandidateEst β (h 1) (h 0) h locCoord radNoiseCoord 2 j 3
  have hb := isSpatialL4Basis_shiftedLegendre
  rcases radNoiseCoord_properties μ with ⟨hS, _, hε_meas, _, _, _, _, _⟩
  let Φ₃ : ((ℕ → ℝ) × (ℕ → ℝ)) → ℝ × (ℝ × ℝ) :=
    fun ω ↦ (locCoord 0 ω, (locCoord 1 ω, locCoord 2 ω))
  have hΦ₃_meas : Measurable Φ₃ :=
    (hS.measurable 0).prodMk ((hS.measurable 1).prodMk (hS.measurable 2))
  have hS02_ne : ∀ᵐ ω ∂P, locCoord 0 ω ≠ locCoord 2 ω := by
    apply ae_locCoord_ne_of_pairMap
    have hmp : MeasurePreserving (fun p : ℝ × (ℝ × ℝ) ↦ (p.1, p.2.2)) (μ.prod (μ.prod μ))
        (μ.prod μ) := (MeasurePreserving.id μ).prod measurePreserving_snd
    change P.map ((fun p : ℝ × (ℝ × ℝ) ↦ (p.1, p.2.2)) ∘ Φ₃) = μ.prod μ
    rw [← Measure.map_map hmp.measurable hΦ₃_meas, map_three_locCoord μ, hmp.map_eq]
  have hrad_abs : ∀ᵐ ω ∂P, ∀ i : Fin 3, |radNoiseCoord i ω| = 1 := ae_all_iff.mpr fun i ↦ by
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      ((isIIDSample_radNoiseCoord_unitIntervalRademacherMeasure μ).map_eq i)] with ω hω
    rcases hω with h1 | hneg1 <;> [rw [h1]; rw [hneg1]] <;> norm_num
  have hsub_int : Integrable (fun ω ↦ est ω - β) P := by
    refine ⟨((measurable_dropOneCandidateEst (hb.measurable 1) (hb.measurable 0) hb.measurable
      hS.measurable hε_meas β 2 j 3).sub measurable_const).aestronglyMeasurable, ?_⟩
    let C : ℝ := Real.sqrt 3 / Real.sqrt 8
    let k : ℝ → ℝ → ℝ≥0∞ := fun s₀ s ↦ ENNReal.ofReal (Real.sqrt |s - s₀|)⁻¹
    let g : ℝ × (ℝ × ℝ) → ℝ≥0∞ := fun p ↦ ENNReal.ofReal C * k p.1 p.2.1 * k p.1 p.2.2
    have hk_meas : ∀ s₀ : ℝ, Measurable (k s₀) := fun s₀ ↦
      measurable_ofReal_inv_sqrt_sub (measurable_id.sub measurable_const)
    have hg_meas : Measurable g :=
      (measurable_const.mul (measurable_ofReal_inv_sqrt_sub
        ((measurable_fst.comp measurable_snd).sub measurable_fst))).mul
        (measurable_ofReal_inv_sqrt_sub ((measurable_snd.comp measurable_snd).sub measurable_fst))
    have hbound_ae : ∀ᵐ ω ∂P, ‖est ω - β‖ₑ ≤ g (Φ₃ ω) := by
      filter_upwards [ae_locCoord_01_ne, hS02_ne, hrad_abs] with ω h01 h02 hrad
      rw [Real.eNorm_eq_ofReal_abs, show g (Φ₃ ω) = ENNReal.ofReal (C *
          (Real.sqrt |locCoord 1 ω - locCoord 0 ω|)⁻¹ *
          (Real.sqrt |locCoord 2 ω - locCoord 0 ω|)⁻¹) from by
        simp only [g, k, Φ₃]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]]
      exact ENNReal.ofReal_le_ofReal (shiftedLegendre_three_diff_le β h01 h02 hrad)
    have hlin_le : ∫⁻ ω, ‖est ω - β‖ₑ ∂P ≤ ∫⁻ p, g p ∂(μ.prod (μ.prod μ)) :=
      (lintegral_mono_ae hbound_ae).trans_eq
        ((lintegral_map hg_meas hΦ₃_meas).symm.trans (by rw [map_three_locCoord μ]))
    have hlin_fin : ∫⁻ p, g p ∂(μ.prod (μ.prod μ)) < ⊤ := by
      rw [lintegral_prod _ hg_meas.aemeasurable]
      have hae_s0 : ∀ᵐ s₀ ∂μ, s₀ ∈ Set.Ioo (0 : ℝ) 1 := by
        change ∀ᵐ s₀ ∂unitIntervalVolume, s₀ ∈ Set.Ioo (0 : ℝ) 1
        rw [unitIntervalVolume_def]; exact ae_restrict_mem measurableSet_Ioo
      have hinner_le : ∀ᵐ s₀ ∂μ, ∫⁻ q, g (s₀, q) ∂(μ.prod μ) ≤
          ENNReal.ofReal C * ENNReal.ofReal 4 * ENNReal.ofReal 4 := by
        filter_upwards [hae_s0] with s₀ hs₀
        have hg_s0 : Measurable (fun q : ℝ × ℝ ↦ g (s₀, q)) :=
          hg_meas.comp (measurable_const.prodMk measurable_id)
        rw [lintegral_prod _ hg_s0.aemeasurable]
        have hm_s1 : ∀ s₁ : ℝ, ∫⁻ s₂, g (s₀, (s₁, s₂)) ∂μ =
            (ENNReal.ofReal C * k s₀ s₁) * ∫⁻ s₂, k s₀ s₂ ∂μ := fun s₁ ↦ by
          change (∫⁻ s₂, (ENNReal.ofReal C * k s₀ s₁) * k s₀ s₂ ∂μ) = _
          exact lintegral_const_mul (ENNReal.ofReal C * k s₀ s₁) (hk_meas s₀)
        simp_rw [hm_s1]
        have hck_meas : Measurable (fun s₁ : ℝ ↦ ENNReal.ofReal C * k s₀ s₁) :=
          measurable_const.mul (hk_meas s₀)
        rw [lintegral_mul_const _ hck_meas, lintegral_const_mul (ENNReal.ofReal C) (hk_meas s₀)]
        have hb1 := lintegral_inv_sqrt_abs_sub_unitInterval hs₀
        exact mul_le_mul' (mul_le_mul' le_rfl hb1) hb1
      exact lt_of_le_of_lt ((lintegral_mono_ae hinner_le).trans_eq
          (by rw [lintegral_const, measure_univ, mul_one]))
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
          ENNReal.ofReal_lt_top)
    exact lt_of_le_of_lt hlin_le hlin_fin
  exact (hsub_int.add (integrable_const β)).congr (ae_of_all _ fun ω ↦ sub_add_cancel _ _)

/-- **Non-vacuity and `n = 3` phase transition for repaired Theorem 3(c)**: on `unitIntervalVolume`
with `Polynomial.shiftedLegendreOrthonormal`, `X = h 1`, `U = h 0`, `d = 2`, `j = 1`, and `n = 3`,
all hypotheses of `integral_dropOneCandidateEst_of_integrable` — including a.s. nonsingularity
and Bochner integrability — hold simultaneously, and `∫ ω, dropOneCandidateEst ... ∂P = β`. -/
theorem shiftedLegendre_dropOne_unbiased_three (β : ℝ) :
    IsSpatialL4Basis unitIntervalVolume Polynomial.shiftedLegendreOrthonormal ∧
      finiteSupportIndicator unitIntervalVolume Polynomial.shiftedLegendreOrthonormal
        (Polynomial.shiftedLegendreOrthonormal 0) 2 = 1 ∧
      (⟨1, by decide⟩ : Fin 2) ∈
        unconfoundedIndices unitIntervalVolume Polynomial.shiftedLegendreOrthonormal
          (Polynomial.shiftedLegendreOrthonormal 1)
          (Polynomial.shiftedLegendreOrthonormal 0) 2 ∧
      (∀ᵐ ω ∂unitIntervalRademacherMeasure unitIntervalVolume,
        IsUnit ((basisEvalMatrix Polynomial.shiftedLegendreOrthonormal locCoord 3 2 ω)ᵀ *
            basisEvalMatrix Polynomial.shiftedLegendreOrthonormal locCoord 3 2 ω) ∧
          IsUnit ((dropOneBasisMatrix Polynomial.shiftedLegendreOrthonormal locCoord 3 2
              ⟨1, by decide⟩ ω)ᵀ *
            dropOneBasisMatrix Polynomial.shiftedLegendreOrthonormal locCoord 3 2
              ⟨1, by decide⟩ ω) ∧
          dotProduct (projExposureVec (Polynomial.shiftedLegendreOrthonormal 1)
              Polynomial.shiftedLegendreOrthonormal locCoord 3 2 ω)
            (((1 : Matrix (Fin 3) (Fin 3) ℝ) -
              dropOneProjMatrix Polynomial.shiftedLegendreOrthonormal locCoord 3 2
                ⟨1, by decide⟩ ω) *ᵥ
              projExposureVec (Polynomial.shiftedLegendreOrthonormal 1)
                Polynomial.shiftedLegendreOrthonormal locCoord 3 2 ω) ≠ 0) ∧
      Integrable
        (dropOneCandidateEst β (Polynomial.shiftedLegendreOrthonormal 1)
          (Polynomial.shiftedLegendreOrthonormal 0) Polynomial.shiftedLegendreOrthonormal
          locCoord radNoiseCoord 2 ⟨1, by decide⟩ 3)
        (unitIntervalRademacherMeasure unitIntervalVolume) ∧
      ∫ ω, dropOneCandidateEst β (Polynomial.shiftedLegendreOrthonormal 1)
          (Polynomial.shiftedLegendreOrthonormal 0) Polynomial.shiftedLegendreOrthonormal
          locCoord radNoiseCoord 2 ⟨1, by decide⟩ 3 ω
          ∂unitIntervalRademacherMeasure unitIntervalVolume = β := by
  set μ := unitIntervalVolume; set P := unitIntervalRademacherMeasure μ
  set h := Polynomial.shiftedLegendreOrthonormal; set j : Fin 2 := ⟨1, by decide⟩
  have hb := isSpatialL4Basis_shiftedLegendre
  have hlam : finiteSupportIndicator μ h (h 0) 2 = 1 :=
    (shiftedLegendre_dropOneCounterexample β).2.1
  have hj : j ∈ unconfoundedIndices μ h (h 1) (h 0) 2 :=
    (shiftedLegendre_dropOneCounterexample β).2.2.1
  rcases radNoiseCoord_properties μ with
    ⟨hS, hε_indep, hε_meas, hε_ident, hSε, hε0_int, hε0_mean, _⟩
  have hae_nonsing : ∀ᵐ ω ∂P,
      IsUnit ((basisEvalMatrix h locCoord 3 2 ω)ᵀ * basisEvalMatrix h locCoord 3 2 ω) ∧
        IsUnit ((dropOneBasisMatrix h locCoord 3 2 j ω)ᵀ *
          dropOneBasisMatrix h locCoord 3 2 j ω) ∧
        dotProduct (projExposureVec (h 1) h locCoord 3 2 ω)
          (((1 : Matrix (Fin 3) (Fin 3) ℝ) - dropOneProjMatrix h locCoord 3 2 j ω) *ᵥ
            projExposureVec (h 1) h locCoord 3 2 ω) ≠ 0 := by
    filter_upwards [ae_locCoord_01_ne] with ω hne_s
    have hne_h1 : h 1 (locCoord 0 ω) ≠ h 1 (locCoord 1 ω) := fun heq ↦ hne_s (sub_eq_zero.mp
      (((mul_eq_zero.mp (by rw [← shiftedLegendre_one_sub]; exact sub_eq_zero.mpr heq)).resolve_left
        (by positivity))))
    obtain ⟨h1, h2, h3, _⟩ := dropOne_nonsingular_three_of_ne β
      Polynomial.shiftedLegendreOrthonormal_zero locCoord radNoiseCoord hne_h1
    exact ⟨h1, h2, h3⟩
  have hest_int := integrable_shiftedLegendre_three_est β
  exact ⟨hb, hlam, hj, hae_nonsing, hest_int,
    integral_dropOneCandidateEst_of_integrable hb.measurable (hb.measurable 1) (hb.measurable 0)
      hS hε_indep hε_meas hε_ident hSε hε0_int hε0_mean β (by decide : 1 ≤ 3) hlam hj
      (hae_nonsing.mono fun _ hω ↦ hω.1) (hae_nonsing.mono fun _ hω ↦ hω.2.1)
      (hae_nonsing.mono fun _ hω ↦ hω.2.2) hest_int⟩

end ShiftedLegendreThree

/-! ### 2. Nonzero-Tail (`λ_d = 0`) Non-Vacuity Witness for Lemma 6 and Theorem 4 -/

section WalshTruncatedVarianceWitness

/-- Exposure witness `X(s) = 2 w_1(s) + 3 w_2(s) + w_3(s) + w_4(s)` on `(0, 1)` in the Walsh
basis. -/
@[expose]
noncomputable def walshTruncWitnessX (s : ℝ) : ℝ :=
  2 * walshFun 1 s + 3 * walshFun 2 s + walshFun 3 s + walshFun 4 s

/-- Unfolding identity for `walshTruncWitnessX`. -/
theorem walshTruncWitnessX_def :
    walshTruncWitnessX =
      fun s ↦ 2 * walshFun 1 s + 3 * walshFun 2 s + walshFun 3 s + walshFun 4 s := rfl

@[simp, grind =]
theorem walshTruncWitnessX_apply (s : ℝ) :
    walshTruncWitnessX s =
      2 * walshFun 1 s + 3 * walshFun 2 s + walshFun 3 s + walshFun 4 s := rfl

/-- Confounder witness `U(s) = w_0(s) + w_1(s) + 2 w_2(s) + (1 / 4) w_5(s)` on `(0, 1)` in the
Walsh basis, having a nonzero truncation tail `(1 / 4) w_5` beyond `d = 5`. -/
@[expose]
noncomputable def walshTruncWitnessU (s : ℝ) : ℝ :=
  walshFun 0 s + walshFun 1 s + 2 * walshFun 2 s + (1 / 4 : ℝ) * walshFun 5 s

/-- Unfolding identity for `walshTruncWitnessU`. -/
theorem walshTruncWitnessU_def :
    walshTruncWitnessU =
      fun s ↦ walshFun 0 s + walshFun 1 s + 2 * walshFun 2 s + (1 / 4 : ℝ) * walshFun 5 s := rfl

@[simp, grind =]
theorem walshTruncWitnessU_apply (s : ℝ) :
    walshTruncWitnessU s =
      walshFun 0 s + walshFun 1 s + 2 * walshFun 2 s + (1 / 4 : ℝ) * walshFun 5 s := rfl

private lemma basisCoeff_walsh_four_sum (c₀ c₁ c₂ c₃ : ℝ) (m₀ m₁ m₂ m₃ k : ℕ) :
    basisCoeff unitIntervalVolume walshFun
      (fun s ↦ c₀ * walshFun m₀ s + c₁ * walshFun m₁ s + c₂ * walshFun m₂ s +
        c₃ * walshFun m₃ s) k =
      (if m₀ = k then c₀ else 0) + (if m₁ = k then c₁ else 0) +
        (if m₂ = k then c₂ else 0) + (if m₃ = k then c₃ else 0) := by
  have hb := isSpatialL4Basis_walshFun
  have hint : ∀ (c : ℝ) (m : ℕ),
      Integrable (fun s ↦ c * (walshFun m s * walshFun k s)) unitIntervalVolume :=
    fun c m ↦ ((hb.memLp_two m).integrable_mul (hb.memLp_two k)).const_mul c
  have h01 := (hint c₀ m₀).add (hint c₁ m₁)
  have hsum : (fun s ↦ (c₀ * walshFun m₀ s + c₁ * walshFun m₁ s + c₂ * walshFun m₂ s +
        c₃ * walshFun m₃ s) * walshFun k s) =
      (((fun s ↦ c₀ * (walshFun m₀ s * walshFun k s)) +
        (fun s ↦ c₁ * (walshFun m₁ s * walshFun k s))) +
        (fun s ↦ c₂ * (walshFun m₂ s * walshFun k s))) +
        (fun s ↦ c₃ * (walshFun m₃ s * walshFun k s)) := by
    ext s; simp only [Pi.add_apply]; ring
  rw [basisCoeff_def, hsum, integral_add' (h01.add (hint c₂ m₂)) (hint c₃ m₃),
    integral_add' h01 (hint c₂ m₂), integral_add' (hint c₀ m₀) (hint c₁ m₁),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    hb.integral_mul m₀ k, hb.integral_mul m₁ k, hb.integral_mul m₂ k, hb.integral_mul m₃ k]
  split_ifs <;> ring

private lemma basisCoeff_walshTruncWitnessX (k : ℕ) :
    basisCoeff unitIntervalVolume walshFun walshTruncWitnessX k =
      (if 1 = k then 2 else 0) + (if 2 = k then 3 else 0) +
        (if 3 = k then 1 else 0) + (if 4 = k then 1 else 0) := by
  rw [show walshTruncWitnessX =
      fun s ↦ (2 : ℝ) * walshFun 1 s + 3 * walshFun 2 s + 1 * walshFun 3 s + 1 * walshFun 4 s from
    funext fun s ↦ by rw [walshTruncWitnessX_apply]; ring]
  exact basisCoeff_walsh_four_sum 2 3 1 1 1 2 3 4 k

private lemma basisCoeff_walshTruncWitnessU (k : ℕ) :
    basisCoeff unitIntervalVolume walshFun walshTruncWitnessU k =
      (if 0 = k then 1 else 0) + (if 1 = k then 1 else 0) +
        (if 2 = k then 2 else 0) + (if 5 = k then (1 / 4 : ℝ) else 0) := by
  rw [show walshTruncWitnessU =
      fun s ↦ (1 : ℝ) * walshFun 0 s + 1 * walshFun 1 s + 2 * walshFun 2 s +
        (1 / 4 : ℝ) * walshFun 5 s from
    funext fun s ↦ by rw [walshTruncWitnessU_apply]; ring]
  exact basisCoeff_walsh_four_sum 1 1 2 (1 / 4) 0 1 2 5 k

private lemma basisTail_walshTruncWitnessU_five (s : ℝ) :
    basisTail unitIntervalVolume walshFun walshTruncWitnessU 5 s = (1 / 4 : ℝ) * walshFun 5 s := by
  rw [basisTail_apply, basisTrunc_apply, walshTruncWitnessU_apply]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, basisCoeff_walshTruncWitnessU]
  norm_num

private lemma minBasisCrossQuadForm_walshFun {d : ℕ} (hd : 2 ≤ d) :
    minBasisCrossQuadForm unitIntervalVolume walshFun d = 1 := by
  have hcj : ∀ j : Fin d, basisCrossQuadInf unitIntervalVolume walshFun d j = 1 := fun j ↦ by
    rw [basisCrossQuadInf_def]
    have himg : ((fun v : ℝ → ℝ ↦ ∫ s, (walshFun j s) ^ 2 * (v s) ^ 2 ∂unitIntervalVolume) ''
        dropOneUnitSphere unitIntervalVolume walshFun d j) = {1} := by
      ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨v, hv, rfl⟩
        rw [dropOneUnitSphere_def] at hv
        rw [show (fun s ↦ (walshFun j s) ^ 2 * (v s) ^ 2) = fun s ↦ (v s) ^ 2 from
          funext fun s ↦ by rw [walshFun_sq, one_mul], hv.2]
      · rintro rfl
        have hu : ∃ u : Fin d, u ≠ j := by
          by_cases hj0 : (j : ℕ) = 0
          · exact ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; simp at this; omega⟩
          · exact ⟨⟨0, by omega⟩, fun h ↦ by have := congrArg Fin.val h; simp at this; omega⟩
        obtain ⟨u, huj⟩ := hu
        refine ⟨walshFun u, ?_, ?_⟩
        · rw [dropOneUnitSphere_def]
          refine ⟨?_, by simp_rw [walshFun_sq]; rw [integral_const, probReal_univ, smul_eq_mul,
            mul_one]⟩
          rw [dropOneSubspace_def]; exact Submodule.subset_span ⟨⟨u, huj⟩, rfl⟩
        · simp_rw [walshFun_sq, one_mul]
          rw [integral_const, probReal_univ, smul_eq_mul, mul_one]
    rw [himg, csInf_singleton]
  have hne : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  rw [minBasisCrossQuadForm_def, show Set.range (basisCrossQuadInf unitIntervalVolume walshFun d) =
    {1} from Set.ext fun y ↦ by simp [hcj, eq_comm], csInf_singleton]

/-- **Nonzero-tail (`λ_d = 0`) non-vacuity witness for Lemma 6 (Section S3) and Theorem 4**: on
`unitIntervalVolume` with `walshFun`, `X = walshTruncWitnessX`, `U = walshTruncWitnessU`, `d = 5`,
and `j = 3`, we have `λ_5 = 0`, `tailResidualVar = 1 / 16 > 0`, `minBasisCrossQuadForm = 1`,
`M = 1`, `ε = 1 / 16`, `S_in = 6`, all hypotheses of `integral_sq_mul_basisTail_lt_of_truncation`
and `dropOneAsympVar_lt_projAsympVar` hold, and `dropOneAsympVar < projAsympVar`. -/
theorem walsh_truncatedVariance_nonzeroTail_witness (σ_ε : ℝ) :
    IsSpatialL4Basis unitIntervalVolume walshFun ∧
      MemLp walshTruncWitnessU 4 unitIntervalVolume ∧
      finiteSupportIndicator unitIntervalVolume walshFun walshTruncWitnessU 5 = 0 ∧
      tailResidualVar unitIntervalVolume walshFun walshTruncWitnessU 5 3 = 1 / 16 ∧
      minBasisCrossQuadForm unitIntervalVolume walshFun 5 = 1 ∧
      (⟨3, by decide⟩ : Fin 5) ∈
        unconfoundedIndices unitIntervalVolume walshFun walshTruncWitnessX
          walshTruncWitnessU 5 ∧
      (∀ k : Fin 5, ∀ᵐ s ∂unitIntervalVolume, |walshFun k s| ≤ 1) ∧
      (∀ k : Fin 5, unitIntervalVolume {s | walshFun k s = 0} = 0) ∧
      (∫ s, (basisTail unitIntervalVolume walshFun walshTruncWitnessU 5 s) ^ 2
        ∂unitIntervalVolume ≤ 1 / 16) ∧
      ((1 / 16 : ℝ) <
        (minBasisCrossQuadForm unitIntervalVolume walshFun 5 / (4 * (1 : ℝ) ^ 2)) *
          (∑ k : Fin 5, (basisCoeff unitIntervalVolume walshFun walshTruncWitnessU k) ^ 2)) ∧
      tailResidualVar unitIntervalVolume walshFun walshTruncWitnessU 5 3 <
        basisProductVar unitIntervalVolume walshFun walshTruncWitnessU 3 ∧
      dropOneAsympVar unitIntervalVolume walshFun walshTruncWitnessX walshTruncWitnessU σ_ε 5 3 <
        projAsympVar unitIntervalVolume walshFun walshTruncWitnessX walshTruncWitnessU σ_ε 3 := by
  set μ := unitIntervalVolume; set h := walshFun
  set X := walshTruncWitnessX; set U := walshTruncWitnessU; set j : Fin 5 := ⟨3, by decide⟩
  have hb := isSpatialL4Basis_walshFun
  have hU_memLp : MemLp U 4 μ := by
    rw [show U = fun s ↦ ((walshFun 0 s + walshFun 1 s) + 2 * walshFun 2 s) +
        (1 / 4 : ℝ) * walshFun 5 s from funext fun s ↦ by simp [U]]
    exact (((hb.memLp_four 0).add (hb.memLp_four 1)).add ((hb.memLp_four 2).const_mul 2)).add
      ((hb.memLp_four 5).const_mul (1 / 4))
  have hlam0 : finiteSupportIndicator μ h U 5 = 0 := by
    rw [finiteSupportIndicator_eq_zero_iff]; intro hae0; obtain ⟨s, hs⟩ := hae0.exists
    have hpt : basisTail μ h U 5 s = 0 := hs
    have habs : |(1 / 4 : ℝ) * walshFun 5 s| = 0 := by
      rw [← basisTail_walshTruncWitnessU_five, hpt, abs_zero]
    rw [abs_mul, abs_walshFun, mul_one] at habs; norm_num at habs
  have htailVar : tailResidualVar μ h U 5 3 = 1 / 16 := by
    rw [tailResidualVar_def,
      show (fun s ↦ (walshFun 3 s * basisTail μ h U 5 s) ^ 2) = fun _ ↦ (1 / 16 : ℝ) from
        funext fun s ↦ by
          rw [basisTail_walshTruncWitnessU_five]
          calc (walshFun 3 s * ((1 / 4 : ℝ) * walshFun 5 s)) ^ 2
              = (1 / 16 : ℝ) * (walshFun 3 s) ^ 2 * (walshFun 5 s) ^ 2 := by ring
            _ = 1 / 16 := by rw [walshFun_sq, walshFun_sq]; ring,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hcstar : minBasisCrossQuadForm μ h 5 = 1 := minBasisCrossQuadForm_walshFun (by decide)
  have hj : j ∈ unconfoundedIndices μ h X U 5 :=
    mem_unconfoundedIndices_iff.mpr
      ⟨by change basisCoeff μ h X 3 ≠ 0; rw [basisCoeff_walshTruncWitnessX]; norm_num,
       by change basisCoeff μ h U 3 = 0; rw [basisCoeff_walshTruncWitnessU]; norm_num⟩
  have hM : ∀ k : Fin 5, ∀ᵐ s ∂μ, |h k s| ≤ (1 : ℝ) :=
    fun k ↦ ae_of_all _ fun s ↦ by rw [abs_walshFun]
  have hpos : ∀ k : Fin 5, μ {s | h k s = 0} = 0 := fun k ↦ by
    rw [show {s : ℝ | h k s = 0} = ∅ from Set.ext fun s ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h0; have h1 := abs_walshFun k s; dsimp only [h] at h0
      rw [h0, abs_zero] at h1; norm_num at h1, measure_empty]
  have hε_le : ∫ s, (basisTail μ h U 5 s) ^ 2 ∂μ ≤ (1 / 16 : ℝ) := by
    rw [show (fun s ↦ (basisTail μ h U 5 s) ^ 2) = fun _ ↦ (1 / 16 : ℝ) from funext fun s ↦ by
      rw [basisTail_walshTruncWitnessU_five, mul_pow, walshFun_sq]; norm_num,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hSin : ∑ k : Fin 5, (basisCoeff μ h U k) ^ 2 = 6 := by
    change ∑ k : Fin 5, (basisCoeff unitIntervalVolume walshFun walshTruncWitnessU k) ^ 2 = 6
    rw [Fin.sum_univ_five]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, basisCoeff_walshTruncWitnessU]
    norm_num
  have hε_lt : (1 / 16 : ℝ) <
      (minBasisCrossQuadForm μ h 5 / (4 * (1 : ℝ) ^ 2)) *
        (∑ k : Fin 5, (basisCoeff μ h U k) ^ 2) := by rw [hcstar, hSin]; norm_num
  exact ⟨hb, hU_memLp, hlam0, htailVar, hcstar, hj, hM, hpos, hε_le, hε_lt,
    tailResidualVar_lt_basisProductVar_of_truncation hb hU_memLp hM hpos hε_le hε_lt
      (mem_unconfoundedIndices_iff.mp hj).2,
    dropOneAsympVar_lt_projAsympVar hb hU_memLp hM hpos hε_le hε_lt hj σ_ε⟩

end WalshTruncatedVarianceWitness

/-! ### 3. Shifted-Legendre Breakdown of the Uniform-in-`j` Lemma 6 Threshold -/

section ShiftedLegendreThresholdDecay

/-- Pointwise growth of the orthonormal shifted Legendre basis on `[0, 1]`: for every `d ≥ 1`,
some `k : Fin d` achieves `√(2 d - 1) ≤ |shiftedLegendreOrthonormal k s|` at `s = 1 ∈ [0, 1]`. -/
theorem shiftedLegendre_sup_norm_ge (d : ℕ) (hd : 1 ≤ d) :
    ∃ k : Fin d, ∃ s ∈ Set.Icc (0 : ℝ) 1,
      Real.sqrt (2 * (d : ℝ) - 1) ≤ |Polynomial.shiftedLegendreOrthonormal k s| := by
  refine ⟨⟨d - 1, by omega⟩, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
  change Real.sqrt (2 * (d : ℝ) - 1) ≤ |Polynomial.shiftedLegendreOrthonormal (d - 1) 1|
  rw [Polynomial.shiftedLegendreOrthonormal_one, Nat.cast_sub hd, Nat.cast_one]
  rw [show 2 * ((d : ℝ) - 1) + 1 = 2 * (d : ℝ) - 1 by ring, abs_of_nonneg (Real.sqrt_nonneg _)]

private lemma integral_unitIntervalVolume_eq_intervalIntegral (f : ℝ → ℝ) :
    ∫ x, f x ∂unitIntervalVolume = ∫ x in (0 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one, unitIntervalVolume_def,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]

private noncomputable def betaSymmInt (k : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ k * (1 - x) ^ k

private lemma betaSymmInt_pos (k : ℕ) : 0 < betaSymmInt k := by
  rw [betaSymmInt]
  refine intervalIntegral.integral_pos zero_lt_one
    ((continuous_pow k).mul ((continuous_const.sub continuous_id).pow k)).continuousOn ?_ ?_
  · intro x hx
    exact mul_nonneg (pow_nonneg hx.1.le k) (pow_nonneg (sub_nonneg.mpr hx.2) k)
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hhalf : (0 : ℝ) < 1 - 1 / 2 := by norm_num
    positivity

private lemma two_mul_integral_pow_succ_mul (k : ℕ) :
    2 * ∫ x in (0 : ℝ)..1, x ^ (k + 1) * (1 - x) ^ k = betaSymmInt k := by
  have hsymm :
      ∫ x in (0 : ℝ)..1, x ^ k * (1 - x) ^ (k + 1) =
        ∫ x in (0 : ℝ)..1, x ^ (k + 1) * (1 - x) ^ k := by
    have hcomp := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
      (fun x : ℝ ↦ x ^ (k + 1) * (1 - x) ^ k) 1
    simp only [sub_zero, sub_self, sub_sub_cancel] at hcomp
    rw [← hcomp]
    congr 1; ext x; ring
  have hi1 : IntervalIntegrable (fun x : ℝ ↦ x ^ (k + 1) * (1 - x) ^ k) volume 0 1 :=
    ((continuous_pow (k + 1)).mul
      ((continuous_const.sub continuous_id).pow k)).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ x ^ k * (1 - x) ^ (k + 1)) volume 0 1 :=
    ((continuous_pow k).mul
      ((continuous_const.sub continuous_id).pow (k + 1))).intervalIntegrable 0 1
  have hsum : (fun x : ℝ ↦ x ^ (k + 1) * (1 - x) ^ k + x ^ k * (1 - x) ^ (k + 1)) =
      fun x ↦ x ^ k * (1 - x) ^ k := by
    ext x; ring
  calc 2 * ∫ x in (0 : ℝ)..1, x ^ (k + 1) * (1 - x) ^ k
      = (∫ x in (0 : ℝ)..1, x ^ (k + 1) * (1 - x) ^ k) +
          ∫ x in (0 : ℝ)..1, x ^ k * (1 - x) ^ (k + 1) := by rw [hsymm]; ring
    _ = ∫ x in (0 : ℝ)..1, (x ^ (k + 1) * (1 - x) ^ k + x ^ k * (1 - x) ^ (k + 1)) :=
          (intervalIntegral.integral_add hi1 hi2).symm
    _ = betaSymmInt k := by rw [hsum, betaSymmInt]

private lemma betaSymmInt_succ (k : ℕ) :
    2 * (2 * (k : ℝ) + 3) * betaSymmInt (k + 1) = ((k : ℝ) + 1) * betaSymmInt k := by
  let u : ℝ → ℝ := fun x ↦ (1 - x) ^ (k + 1)
  let u' : ℝ → ℝ := fun x ↦ -(((k : ℝ) + 1) * (1 - x) ^ k)
  let v : ℝ → ℝ := fun x ↦ x ^ (k + 2) / ((k : ℝ) + 2)
  let v' : ℝ → ℝ := fun x ↦ x ^ (k + 1)
  have hu : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' x) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).congr_deriv (by ring)
    refine ((hasDerivAt_pow (k + 1) (1 - x)).comp x h1).congr_deriv ?_
    rw [Nat.add_sub_cancel]; push_cast; ring
  have hv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt v (v' x) x := fun x _ ↦ by
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have h1 := (hasDerivAt_pow (k + 2) x).div_const ((k : ℝ) + 2)
    have hpow : (k + 2 : ℕ) - 1 = k + 1 := by omega
    have hcoeff : ((k + 2 : ℕ) : ℝ) / ((k : ℝ) + 2) = 1 := by push_cast; exact div_self hk2
    refine h1.congr_deriv ?_
    change (((k + 2 : ℕ) : ℝ) * x ^ ((k + 2) - 1)) / ((k : ℝ) + 2) = x ^ (k + 1)
    rw [hpow, mul_div_right_comm, hcoeff, one_mul]
  have hu'_int : IntervalIntegrable u' volume 0 1 :=
    (Continuous.neg
      (continuous_const.mul ((continuous_const.sub continuous_id).pow k))).intervalIntegrable 0 1
  have hv'_int : IntervalIntegrable v' volume 0 1 :=
    (continuous_pow (k + 1)).intervalIntegrable 0 1
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
  have hlhs : ∫ x in (0 : ℝ)..1, u x * v' x = betaSymmInt (k + 1) := by
    rw [betaSymmInt]; congr 1; ext x; dsimp [u, v']; ring
  have hbd : u 1 * v 1 - u 0 * v 0 = 0 := by
    dsimp [u, v]; simp
  have hrhs_fn : (fun x : ℝ ↦ u' x * v x) =
      fun x ↦ -(((k : ℝ) + 1) / ((k : ℝ) + 2)) *
        (x ^ (k + 1) * (1 - x) ^ k - x ^ (k + 1) * (1 - x) ^ (k + 1)) := by
    ext x; dsimp [u', v]; ring
  have hiA : IntervalIntegrable (fun x : ℝ ↦ x ^ (k + 1) * (1 - x) ^ k) volume 0 1 :=
    ((continuous_pow (k + 1)).mul
      ((continuous_const.sub continuous_id).pow k)).intervalIntegrable 0 1
  have hiB : IntervalIntegrable (fun x : ℝ ↦ x ^ (k + 1) * (1 - x) ^ (k + 1)) volume 0 1 :=
    ((continuous_pow (k + 1)).mul
      ((continuous_const.sub continuous_id).pow (k + 1))).intervalIntegrable 0 1
  rw [hlhs, hbd, zero_sub, hrhs_fn, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hiA hiB] at hibp
  have hhalf := two_mul_integral_pow_succ_mul k
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  change betaSymmInt (k + 1) =
    -(-(((k : ℝ) + 1) / ((k : ℝ) + 2)) *
      ((∫ x in (0 : ℝ)..1, x ^ (k + 1) * (1 - x) ^ k) - betaSymmInt (k + 1))) at hibp
  rw [show ∫ x in (0 : ℝ)..1, x ^ (k + 1) * (1 - x) ^ k = betaSymmInt k / 2 by linarith] at hibp
  field_simp [hk2] at hibp
  linear_combination hibp

private noncomputable def weightFourInt (k : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (4 * x * (1 - x)) ^ k

private lemma weightFourInt_eq (k : ℕ) :
    weightFourInt k = (4 : ℝ) ^ k * betaSymmInt k := by
  rw [weightFourInt, betaSymmInt, ← intervalIntegral.integral_const_mul]
  congr 1; ext x; rw [mul_pow, mul_pow]; ring

private lemma weightFourInt_pos (k : ℕ) : 0 < weightFourInt k := by
  rw [weightFourInt_eq]; exact mul_pos (by positivity) (betaSymmInt_pos k)

private lemma weightFourInt_succ (k : ℕ) :
    weightFourInt (k + 1) = ((2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 3)) * weightFourInt k := by
  have hden : 2 * (k : ℝ) + 3 ≠ 0 := by positivity
  rw [weightFourInt_eq (k + 1), weightFourInt_eq k, pow_succ]
  have hrec := betaSymmInt_succ k
  field_simp [hden]
  linear_combination 2 * hrec

private lemma shiftedLegendre_one_one_sub (x : ℝ) :
    Polynomial.shiftedLegendreOrthonormal 1 (1 - x) =
      -Polynomial.shiftedLegendreOrthonormal 1 x := by
  simp only [Polynomial.shiftedLegendreOrthonormal_apply, Polynomial.legendre_one,
    Polynomial.eval_X]
  ring

private lemma shiftedLegendre_one_sq (x : ℝ) :
    (Polynomial.shiftedLegendreOrthonormal 1 x) ^ 2 = 3 * (1 - 4 * x * (1 - x)) := by
  simp only [Polynomial.shiftedLegendreOrthonormal_apply, Polynomial.legendre_one,
    Polynomial.eval_X]
  have hsq : (Real.sqrt (2 * ((1 : ℕ) : ℝ) + 1)) ^ 2 = 3 := by
    rw [show 2 * ((1 : ℕ) : ℝ) + 1 = 3 by norm_num, Real.sq_sqrt (by norm_num)]
  calc (Real.sqrt (2 * ((1 : ℕ) : ℝ) + 1) * (2 * x - 1)) ^ 2
      = (Real.sqrt (2 * ((1 : ℕ) : ℝ) + 1)) ^ 2 * (2 * x - 1) ^ 2 := by ring
    _ = 3 * (1 - 4 * x * (1 - x)) := by rw [hsq]; ring

private noncomputable def symmBetaPoly (m : ℕ) : Polynomial ℝ :=
  (Polynomial.C (4 : ℝ) * Polynomial.X * (1 - Polynomial.X)) ^ m

private lemma symmBetaPoly_eval (m : ℕ) (x : ℝ) :
    (symmBetaPoly m).eval x = (4 * x * (1 - x)) ^ m := by
  simp [symmBetaPoly]

private lemma symmBetaPoly_mem_dropOneSubspace (m : ℕ) (hm : 1 ≤ m) :
    (fun x ↦ (symmBetaPoly m).eval x) ∈
      dropOneSubspace Polynomial.shiftedLegendreOrthonormal (2 * m + 1) ⟨1, by omega⟩ := by
  set h := Polynomial.shiftedLegendreOrthonormal
  let j : Fin (2 * m + 1) := ⟨1, by omega⟩
  have hnatDeg : (symmBetaPoly m).natDegree ≤ 2 * m := by
    rw [symmBetaPoly]
    refine (Polynomial.natDegree_pow_le).trans ?_
    have hbase : (Polynomial.C (4 : ℝ) * Polynomial.X * (1 - Polynomial.X)).natDegree ≤ 2 := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      have h1 : (Polynomial.C (4 : ℝ) * Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_mul_le).trans (by simp)
      have h2 : (1 - Polynomial.X : Polynomial ℝ).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (by simp)
      omega
    nlinarith
  have hp_deg : (symmBetaPoly m).degree < ((2 * m + 1 : ℕ) : WithBot ℕ) :=
    lt_of_le_of_lt Polynomial.degree_le_natDegree (Nat.cast_lt.mpr (by omega))
  obtain ⟨c, hc⟩ := Polynomial.exists_eq_sum_shiftedLegendreOrthonormal hp_deg
  have horth : ∫ x in (0 : ℝ)..1, h 1 x * (symmBetaPoly m).eval x = 0 := by
    have hcomp := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
      (fun x : ℝ ↦ h 1 x * (symmBetaPoly m).eval x) 1
    simp only [sub_zero, sub_self] at hcomp
    have hneg : ∫ x in (0 : ℝ)..1, h 1 (1 - x) * (symmBetaPoly m).eval (1 - x) =
        -∫ x in (0 : ℝ)..1, h 1 x * (symmBetaPoly m).eval x := by
      rw [← intervalIntegral.integral_neg]
      congr 1; ext x
      dsimp only [h]
      rw [shiftedLegendre_one_one_sub, symmBetaPoly_eval, symmBetaPoly_eval]
      ring
    linarith
  have hc1 : c 1 = 0 := by
    have hint_sum : ∫ x in (0 : ℝ)..1, (symmBetaPoly m).eval x * h 1 x = c 1 := by
      have hpt : (fun x : ℝ ↦ (symmBetaPoly m).eval x * h 1 x) =
          fun x ↦ ∑ k ∈ Finset.range (2 * m + 1), c k * (h k x * h 1 x) := by
        ext x; rw [hc x, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hi : ∀ k ∈ Finset.range (2 * m + 1),
          IntervalIntegrable (fun x ↦ c k * (h k x * h 1 x)) volume 0 1 := fun k _ ↦
        (continuous_const.mul ((Polynomial.continuous_shiftedLegendreOrthonormal k).mul
          (Polynomial.continuous_shiftedLegendreOrthonormal 1))).intervalIntegrable 0 1
      rw [hpt, intervalIntegral.integral_finsetSum hi]
      have hmul_int : ∀ k : ℕ, ∫ x in (0 : ℝ)..1, c k * (h k x * h 1 x) =
          c k * if k = 1 then 1 else 0 := fun k ↦ by
        rw [intervalIntegral.integral_const_mul]
        exact congrArg (c k * ·) (Polynomial.integral_shiftedLegendreOrthonormal_mul k 1)
      simp_rw [hmul_int]
      rw [Finset.sum_eq_single 1 (fun k _ hk ↦ by simp [hk])
        (fun h1 ↦ absurd (Finset.mem_range.mpr (by omega)) h1)]
      simp
    rw [← hint_sum, show (fun x ↦ (symmBetaPoly m).eval x * h 1 x) =
      fun x ↦ h 1 x * (symmBetaPoly m).eval x from funext fun x ↦ mul_comm _ _]
    exact horth
  have hsum_eq : (fun x ↦ (symmBetaPoly m).eval x) =
      ∑ u : {u : Fin (2 * m + 1) // u ≠ j}, c u.1.1 • h u.1.1 := by
    ext x
    rw [hc x, ← Fin.sum_univ_eq_sum_range (fun k ↦ c k * h k x) (2 * m + 1)]
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun k : Fin (2 * m + 1) ↦ c k * h k x) (Finset.mem_univ j)
    have hj1 : (j : ℕ) = 1 := rfl
    rw [hj1, hc1, zero_mul, zero_add] at hsplit
    rw [← hsplit, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_subtype (Finset.univ.erase j) (p := fun k ↦ k ≠ j) (fun _ ↦ by simp)
      (fun k ↦ c k.1 * h k.1 x)
  rw [hsum_eq, dropOneSubspace_def]
  exact Submodule.sum_mem _ fun u _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)

/-- `O(1 / d)` decay of the leave-one-out cross-moment infimum `c_*` for the orthonormal shifted
Legendre basis on `(0, 1)`: for every `m ≥ 1`,
`minBasisCrossQuadForm unitIntervalVolume Polynomial.shiftedLegendreOrthonormal (2 * m + 1) ≤`
`3 / (4 * m + 3)`, witnessed by normalizing `(4 x (1 - x)) ^ m ∈ V_1`. -/
theorem shiftedLegendre_minBasisCrossQuadForm_le (m : ℕ) (hm : 1 ≤ m) :
    minBasisCrossQuadForm unitIntervalVolume Polynomial.shiftedLegendreOrthonormal (2 * m + 1) ≤
      3 / (4 * (m : ℝ) + 3) := by
  set h := Polynomial.shiftedLegendreOrthonormal
  let j : Fin (2 * m + 1) := ⟨1, by omega⟩
  have hp_mem : (fun x ↦ (symmBetaPoly m).eval x) ∈ dropOneSubspace h (2 * m + 1) j :=
    symmBetaPoly_mem_dropOneSubspace m hm
  let I2m : ℝ := weightFourInt (2 * m)
  have hI2m_pos : 0 < I2m := weightFourInt_pos (2 * m)
  let α : ℝ := (Real.sqrt I2m)⁻¹
  let v : ℝ → ℝ := α • fun x ↦ (symmBetaPoly m).eval x
  have hv_mem : v ∈ dropOneSubspace h (2 * m + 1) j := Submodule.smul_mem _ α hp_mem
  have hα_sq : α ^ 2 = I2m⁻¹ := by
    dsimp [α]; rw [inv_pow, Real.sq_sqrt hI2m_pos.le]
  have hp_sq_int : ∫ x, ((symmBetaPoly m).eval x) ^ 2 ∂unitIntervalVolume = I2m := by
    rw [integral_unitIntervalVolume_eq_intervalIntegral]
    change ∫ x in (0 : ℝ)..1, ((symmBetaPoly m).eval x) ^ 2 = weightFourInt (2 * m)
    rw [weightFourInt]; congr 1; ext x; rw [symmBetaPoly_eval]; ring
  have hv_norm : ∫ x, (v x) ^ 2 ∂unitIntervalVolume = 1 := by
    have hpt : (fun x ↦ (v x) ^ 2) = fun x ↦ α ^ 2 * ((symmBetaPoly m).eval x) ^ 2 := by
      ext x; dsimp [v, Pi.smul_apply, smul_eq_mul]; ring
    rw [hpt, integral_const_mul, hp_sq_int, hα_sq, inv_mul_cancel₀ hI2m_pos.ne']
  have hv_sphere : v ∈ dropOneUnitSphere unitIntervalVolume h (2 * m + 1) j := by
    rw [dropOneUnitSphere_def]; exact ⟨hv_mem, hv_norm⟩
  have hv_cross : ∫ x, (h j x) ^ 2 * (v x) ^ 2 ∂unitIntervalVolume = 3 / (4 * (m : ℝ) + 3) := by
    have hpt : (fun x ↦ (h j x) ^ 2 * (v x) ^ 2) = fun x ↦ α ^ 2 *
        (3 * ((4 * x * (1 - x)) ^ (2 * m) - (4 * x * (1 - x)) ^ (2 * m + 1))) := by
      ext x
      change (h 1 x) ^ 2 * (α * (symmBetaPoly m).eval x) ^ 2 = _
      rw [shiftedLegendre_one_sq, symmBetaPoly_eval]; ring
    have hi0 : IntervalIntegrable (fun x : ℝ ↦ (4 * x * (1 - x)) ^ (2 * m)) volume 0 1 :=
      (((continuous_const.mul continuous_id).mul
        (continuous_const.sub continuous_id)).pow (2 * m)).intervalIntegrable 0 1
    have hi1 : IntervalIntegrable (fun x : ℝ ↦ (4 * x * (1 - x)) ^ (2 * m + 1)) volume 0 1 :=
      (((continuous_const.mul continuous_id).mul
        (continuous_const.sub continuous_id)).pow (2 * m + 1)).intervalIntegrable 0 1
    rw [hpt, integral_const_mul, integral_unitIntervalVolume_eq_intervalIntegral,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi0 hi1]
    change α ^ 2 * (3 * (weightFourInt (2 * m) - weightFourInt (2 * m + 1))) = _
    rw [weightFourInt_succ (2 * m), hα_sq]
    have hden : 4 * (m : ℝ) + 3 ≠ 0 := by positivity
    change I2m⁻¹ * (3 * (I2m -
        ((2 * ((2 * m : ℕ) : ℝ) + 2) / (2 * ((2 * m : ℕ) : ℝ) + 3)) * I2m)) = _
    push_cast
    field_simp [hI2m_pos.ne', hden]
    ring
  have hbdd : BddBelow ((fun w : ℝ → ℝ ↦ ∫ x, (h j x) ^ 2 * (w x) ^ 2 ∂unitIntervalVolume) ''
      dropOneUnitSphere unitIntervalVolume h (2 * m + 1) j) := by
    refine ⟨0, ?_⟩
    rintro y ⟨w, _, rfl⟩
    exact integral_nonneg fun s ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hcj_le : basisCrossQuadInf unitIntervalVolume h (2 * m + 1) j ≤ 3 / (4 * (m : ℝ) + 3) := by
    rw [basisCrossQuadInf_def]
    exact csInf_le hbdd ⟨v, hv_sphere, hv_cross⟩
  have hcstar_le : minBasisCrossQuadForm unitIntervalVolume h (2 * m + 1) ≤
      basisCrossQuadInf unitIntervalVolume h (2 * m + 1) j := by
    rw [minBasisCrossQuadForm_def]
    refine csInf_le ?_ ⟨j, rfl⟩
    exact ⟨0, Set.forall_mem_range.mpr fun k ↦ basisCrossQuadInf_nonneg _ _ _ k⟩
  exact hcstar_le.trans hcj_le

/-- Breakdown of the uniform-in-`j` Lemma 6 truncation threshold for the shifted Legendre basis on
`(0, 1)` (`arxiv.tex:1498`): both `c_*(2 m + 1)` and `c_*(2 m + 1) / (4 M(2 m + 1)²)` converge to
`0` as `m → ∞` (with `M(d)² = 2 d - 1` from `shiftedLegendre_sup_norm_ge`). -/
theorem shiftedLegendre_lemma6_threshold_tendsto_zero :
    Filter.Tendsto
        (fun m : ℕ ↦
          minBasisCrossQuadForm unitIntervalVolume Polynomial.shiftedLegendreOrthonormal
            (2 * m + 1))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun m : ℕ ↦
          minBasisCrossQuadForm unitIntervalVolume Polynomial.shiftedLegendreOrthonormal
              (2 * m + 1) /
            (4 * (2 * ((2 * m + 1 : ℕ) : ℝ) - 1)))
        Filter.atTop (nhds 0) := by
  have hnonneg : ∀ m : ℕ,
      0 ≤ minBasisCrossQuadForm unitIntervalVolume Polynomial.shiftedLegendreOrthonormal
        (2 * m + 1) := fun m ↦ by
    rw [minBasisCrossQuadForm_def]
    exact Real.sInf_nonneg (Set.forall_mem_range.mpr fun k ↦ basisCrossQuadInf_nonneg _ _ _ k)
  have hlim_ub : Filter.Tendsto (fun m : ℕ ↦ (3 : ℝ) / (4 * (m : ℝ) +
    3)) Filter.atTop (nhds 0) := by
    have hden : Filter.Tendsto (fun m : ℕ ↦ 4 * (m : ℝ) + 3) Filter.atTop Filter.atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4)).atTop_add
        tendsto_const_nhds
    have hinv : Filter.Tendsto (fun m : ℕ ↦ (4 * (m : ℝ) + 3)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hden
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (3 : ℝ))).mul hinv
  have hmain : Filter.Tendsto
      (fun m : ℕ ↦
        minBasisCrossQuadForm unitIntervalVolume Polynomial.shiftedLegendreOrthonormal (2 * m + 1))
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_ub
      (Eventually.of_forall hnonneg)
      (eventually_atTop.mpr ⟨1, fun m hm ↦ shiftedLegendre_minBasisCrossQuadForm_le m hm⟩)
  refine ⟨hmain, ?_⟩
  have hden_ge : ∀ m : ℕ, 1 ≤ 4 * (2 * ((2 * m + 1 : ℕ) : ℝ) - 1) := fun m ↦ by
    push_cast
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmain
    (fun m ↦ div_nonneg (hnonneg m) (by linarith [hden_ge m]))
    (fun m ↦ div_le_self (hnonneg m) (hden_ge m))

end ShiftedLegendreThresholdDecay

end Papers.arxiv_2510_22464
