module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudipa Das, Sushant Kala, Arunabha
   Mukhopadhyay, Anwesh Ray, "On the distribution of shapes of pure quartic number fields",
   arXiv:2506.23766 (v2), https://arxiv.org/abs/2506.23766, DOI:
   https://doi.org/10.1017/S0013091526101515. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23766.CarefreeLocal
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Dimensional Dirac-Product Measure on the Torus Parameter Space

This file constructs the continuous-times-discrete product measure
`hatMu = (dx₁ / x₁) ⊗ ∑_{n ≥ 1} α(n) δ_n` on `[1, ∞)^2` appearing in Theorem 1.4
(`Apr_14.tex:434, 449`) and proves its box integral identities.

## Main definitions

* `Papers.arxiv_2506_23766.muX1`: the `dx₁ / x₁` measure on `[1, ∞)`.
* `Papers.arxiv_2506_23766.muAlpha`: the discrete weighted Dirac sum `∑_{n} α(n) δ_n`.
* `Papers.arxiv_2506_23766.hatMu`: the 2D product measure `muX1.prod muAlpha`.

## Main results

* `Papers.arxiv_2506_23766.sigmaFinite_muX1`, `sigmaFinite_muAlpha`, `sigmaFinite_hatMu`:
  `SigmaFinite` lemmas for `muX1`, `muAlpha`, and `hatMu`.
* `Papers.arxiv_2506_23766.muX1_Ioc`, `muX1_Ico`, `muX1_Icc`, `muX1_real_Ioc`,
  `muX1_real_Ico`, `muX1_real_Icc`: exact logarithmic measure of intervals in `[1, ∞)`.
* `Papers.arxiv_2506_23766.setIntegral_muAlpha_Ioc`, `setIntegral_muAlpha_Icc`: exact
  finite-sum evaluation of `muAlpha` set integrals of `w ⌊x⌋₊`.
* `Papers.arxiv_2506_23766.setIntegral_hatMu_prod`, `setIntegral_hatMu_Ico_Ioc`,
  `setIntegral_hatMu_Ioc_Ioc`, `setIntegral_hatMu_Icc_Ioc`, `setIntegral_hatMu_Icc_Icc`,
  `integral_hatMu_typeDensity_Ico_Ioc`, `integral_hatMu_typeDensity_Ioc_Ioc`,
  `integral_hatMu_typeDensity_Icc_Ioc`: 2D Fubini and `hatMu` box integral identities.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* Theorem 1.4 measure setup (`Apr_14.tex:426-449`) of `Apr_14.tex` (`arXiv:2506.23766v2`).
-/

public section

namespace Papers.arxiv_2506_23766

/-! ### Section 1: Basic properties of `alphaTrue` and measure definitions -/

/-- `alphaTrue 0 = 0` since `0` is not squarefree. -/
theorem alphaTrue_zero : alphaTrue 0 = 0 :=
  alphaTrue_of_not_squarefree not_squarefree_zero

/-- `alphaTrue n` is nonnegative for every natural number `n`. -/
theorem alphaTrue_nonneg (n : ℕ) : 0 ≤ alphaTrue n := by
  by_cases hn : Squarefree n
  · rw [alphaTrue_of_squarefree hn]
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (Finset.prod_nonneg fun ℓ _ ↦ by positivity)
  · rw [alphaTrue_of_not_squarefree hn]

/-- The continuous `dx₁ / x₁` measure restricted to `[1, ∞)`. -/
noncomputable def muX1 : MeasureTheory.Measure ℝ :=
  (MeasureTheory.volume.restrict (Set.Ici (1 : ℝ))).withDensity
    (fun x ↦ ENNReal.ofReal (1 / x))

/-- The discrete Dirac-sum measure `∑_{n ≥ 0} α(n) δ_n` on `ℝ`. -/
noncomputable def muAlpha : MeasureTheory.Measure ℝ :=
  MeasureTheory.Measure.sum
    (fun n : ℕ ↦ ENNReal.ofReal (alphaTrue n) • MeasureTheory.Measure.dirac (n : ℝ))

/-- The 2D continuous-times-discrete product measure `hatMu = muX1 ⊗ muAlpha`. -/
noncomputable def hatMu : MeasureTheory.Measure (ℝ × ℝ) :=
  muX1.prod muAlpha

/-- Definitional equation for `hatMu`. -/
theorem hatMu_def : hatMu = muX1.prod muAlpha := by
  rfl

/-! ### Section 2: `SigmaFinite` lemmas -/

/-- `muX1` is `σ`-finite. -/
lemma sigmaFinite_muX1 : MeasureTheory.SigmaFinite muX1 := by
  change MeasureTheory.SigmaFinite
    ((MeasureTheory.volume.restrict (Set.Ici (1 : ℝ))).withDensity
      (fun x ↦ ((Real.toNNReal (1 / x) : NNReal) : ENNReal)))
  exact MeasureTheory.SigmaFinite.withDensity (fun x ↦ Real.toNNReal (1 / x))

/-- `muAlpha` is `σ`-finite. -/
lemma sigmaFinite_muAlpha : MeasureTheory.SigmaFinite muAlpha := by
  refine MeasureTheory.Measure.sigmaFinite_of_countable
    (S := Set.range (fun N : ℕ ↦ Set.Iic (N : ℝ))) (Set.countable_range _) ?_ ?_
  · rintro _ ⟨N, rfl⟩
    rw [muAlpha, MeasureTheory.Measure.sum_apply _ measurableSet_Iic]
    have htsum :
        (∑' n : ℕ,
          (ENNReal.ofReal (alphaTrue n) • MeasureTheory.Measure.dirac (n : ℝ))
            (Set.Iic (N : ℝ))) =
          ∑ n ∈ Finset.range (N + 1),
            (ENNReal.ofReal (alphaTrue n) • MeasureTheory.Measure.dirac (n : ℝ))
              (Set.Iic (N : ℝ)) := by
      refine tsum_eq_sum fun n hn ↦ ?_
      rw [Finset.mem_range, not_lt] at hn
      have hnot : (n : ℝ) ∉ Set.Iic (N : ℝ) := by
        rw [Set.mem_Iic, not_le]
        exact_mod_cast (by omega : N < n)
      rw [smul_apply, smul_eq_mul, MeasureTheory.Measure.dirac_apply' _ measurableSet_Iic,
        Set.indicator_of_notMem hnot, mul_zero]
    rw [htsum]
    refine ENNReal.sum_lt_top.mpr fun n _ ↦ ?_
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (MeasureTheory.measure_lt_top (MeasureTheory.Measure.dirac (n : ℝ)) _)
  · ext x
    simp only [Set.mem_sUnion, Set.mem_range, exists_exists_eq_and, Set.mem_Iic,
      Set.mem_univ, iff_true]
    exact ⟨⌈x⌉₊, Nat.le_ceil x⟩

/-- `hatMu` is `σ`-finite. -/
lemma sigmaFinite_hatMu : MeasureTheory.SigmaFinite hatMu := by
  rw [hatMu_def]
  have : MeasureTheory.SigmaFinite muX1 := sigmaFinite_muX1
  have : MeasureTheory.SigmaFinite muAlpha := sigmaFinite_muAlpha
  exact inferInstance

/-! ### Section 3: Exact `muX1` measure of intervals in `[1, ∞)` -/

private lemma muX1_apply_of_subset_Ici {s : Set ℝ} (hs : MeasurableSet s)
    (hsub : s ⊆ Set.Ici (1 : ℝ)) :
    muX1 s = ∫⁻ x in s, ENNReal.ofReal (1 / x) ∂MeasureTheory.volume := by
  rw [muX1, MeasureTheory.withDensity_apply _ hs, MeasureTheory.Measure.restrict_restrict hs,
    Set.inter_eq_left.mpr hsub]

/-- `muX1 (Set.Ioc R₁' R₁) = ENNReal.ofReal (Real.log (R₁ / R₁'))` for `1 ≤ R₁' ≤ R₁`. -/
theorem muX1_Ioc {R₁' R₁ : ℝ} (hR₁' : 1 ≤ R₁') (hR₁ : R₁' ≤ R₁) :
    muX1 (Set.Ioc R₁' R₁) = ENNReal.ofReal (Real.log (R₁ / R₁')) := by
  have hsub : Set.Ioc R₁' R₁ ⊆ Set.Ici (1 : ℝ) := fun _ hx ↦ hR₁'.trans hx.1.le
  rw [muX1_apply_of_subset_Ici measurableSet_Ioc hsub]
  have hcont : ContinuousOn (fun x : ℝ ↦ 1 / x) (Set.Icc R₁' R₁) :=
    continuousOn_const.div continuousOn_id (fun x hx ↦ ne_of_gt (by linarith [hx.1]))
  have hint :
      MeasureTheory.IntegrableOn (fun x : ℝ ↦ 1 / x) (Set.Ioc R₁' R₁) MeasureTheory.volume :=
    hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hnn : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioc R₁' R₁), (0 : ℝ) ≤ 1 / x :=
    (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun x hx ↦ one_div_nonneg.mpr (by linarith [hx.1]))
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← intervalIntegral.integral_of_le hR₁]
  have h0 : (0 : ℝ) ∉ Set.uIcc R₁' R₁ := by
    rw [Set.uIcc_of_le hR₁]
    rintro ⟨h1, _⟩
    linarith
  simp only [one_div]
  rw [integral_inv h0]

/-- `muX1 (Set.Ico R₁' R₁) = ENNReal.ofReal (Real.log (R₁ / R₁'))` for `1 ≤ R₁' ≤ R₁`. -/
theorem muX1_Ico {R₁' R₁ : ℝ} (hR₁' : 1 ≤ R₁') (hR₁ : R₁' ≤ R₁) :
    muX1 (Set.Ico R₁' R₁) = ENNReal.ofReal (Real.log (R₁ / R₁')) := by
  have hsub : Set.Ico R₁' R₁ ⊆ Set.Ici (1 : ℝ) := fun _ hx ↦ hR₁'.trans hx.1
  rw [muX1_apply_of_subset_Ici measurableSet_Ico hsub,
    MeasureTheory.setLIntegral_congr MeasureTheory.Ico_ae_eq_Ioc,
    ← muX1_apply_of_subset_Ici measurableSet_Ioc (fun _ hx ↦ hR₁'.trans hx.1.le)]
  exact muX1_Ioc hR₁' hR₁

/-- `muX1 (Set.Icc R₁' R₁) = ENNReal.ofReal (Real.log (R₁ / R₁'))` for `1 ≤ R₁' ≤ R₁`. -/
theorem muX1_Icc {R₁' R₁ : ℝ} (hR₁' : 1 ≤ R₁') (hR₁ : R₁' ≤ R₁) :
    muX1 (Set.Icc R₁' R₁) = ENNReal.ofReal (Real.log (R₁ / R₁')) := by
  have hsub : Set.Icc R₁' R₁ ⊆ Set.Ici (1 : ℝ) := fun _ hx ↦ hR₁'.trans hx.1
  rw [muX1_apply_of_subset_Ici measurableSet_Icc hsub,
    MeasureTheory.setLIntegral_congr MeasureTheory.Ioc_ae_eq_Icc.symm,
    ← muX1_apply_of_subset_Ici measurableSet_Ioc (fun _ hx ↦ hR₁'.trans hx.1.le)]
  exact muX1_Ioc hR₁' hR₁

/-- `muX1.real (Set.Ioc R₁' R₁) = Real.log (R₁ / R₁')` for `1 ≤ R₁' ≤ R₁`. -/
theorem muX1_real_Ioc {R₁' R₁ : ℝ} (hR₁' : 1 ≤ R₁') (hR₁ : R₁' ≤ R₁) :
    muX1.real (Set.Ioc R₁' R₁) = Real.log (R₁ / R₁') := by
  rw [MeasureTheory.measureReal_def, muX1_Ioc hR₁' hR₁,
    ENNReal.toReal_ofReal (Real.log_nonneg ((one_le_div (by linarith)).mpr hR₁))]

/-- `muX1.real (Set.Ico R₁' R₁) = Real.log (R₁ / R₁')` for `1 ≤ R₁' ≤ R₁`. -/
theorem muX1_real_Ico {R₁' R₁ : ℝ} (hR₁' : 1 ≤ R₁') (hR₁ : R₁' ≤ R₁) :
    muX1.real (Set.Ico R₁' R₁) = Real.log (R₁ / R₁') := by
  rw [MeasureTheory.measureReal_def, muX1_Ico hR₁' hR₁,
    ENNReal.toReal_ofReal (Real.log_nonneg ((one_le_div (by linarith)).mpr hR₁))]

/-- `muX1.real (Set.Icc R₁' R₁) = Real.log (R₁ / R₁')` for `1 ≤ R₁' ≤ R₁`. -/
theorem muX1_real_Icc {R₁' R₁ : ℝ} (hR₁' : 1 ≤ R₁') (hR₁ : R₁' ≤ R₁) :
    muX1.real (Set.Icc R₁' R₁) = Real.log (R₁ / R₁') := by
  rw [MeasureTheory.measureReal_def, muX1_Icc hR₁' hR₁,
    ENNReal.toReal_ofReal (Real.log_nonneg ((one_le_div (by linarith)).mpr hR₁))]

/-! ### Section 4: `muAlpha` set integrals -/

private lemma setIntegral_muAlpha_of_subset_Iic (w : ℕ → ℝ) {s : Set ℝ} {R : ℝ}
    [DecidablePred fun b : ℕ ↦ (b : ℝ) ∈ s] (hs : s ⊆ Set.Iic R) :
    ∫ x in s, w ⌊x⌋₊ ∂muAlpha =
      ∑ b ∈ Finset.Icc 1 ⌊R⌋₊, if (b : ℝ) ∈ s then w b * alphaTrue b else 0 := by
  let μ : ℕ → MeasureTheory.Measure ℝ := fun n ↦
    (ENNReal.ofReal (alphaTrue n) • MeasureTheory.Measure.dirac (n : ℝ)).restrict s
  have hrestrict : muAlpha.restrict s = MeasureTheory.Measure.sum μ := by
    rw [muAlpha, MeasureTheory.Measure.restrict_sum_of_countable]
  have hnot : ∀ n : ℕ, n ∉ Finset.range (⌊R⌋₊ + 1) → (n : ℝ) ∉ s := fun n hn hmem ↦ by
    rw [Finset.mem_range, not_lt] at hn
    have hlt : R < (⌊R⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one R
    have hle : (⌊R⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    exact absurd (hs hmem) (not_le_of_gt (lt_of_lt_of_le hlt hle))
  have hint_each : ∀ n : ℕ, MeasureTheory.Integrable (fun x : ℝ ↦ w ⌊x⌋₊) (μ n) := fun n ↦
    ((MeasureTheory.integrable_dirac (eNorm_lt_top)).smul_measure
      ENNReal.ofReal_ne_top).restrict
  have hnorm_each : ∀ n : ℕ,
      ∫ x : ℝ, ‖w ⌊x⌋₊‖ ∂(μ n) =
        if (n : ℝ) ∈ s then |w n| * alphaTrue n else 0 := fun n ↦ by
    dsimp only [μ]
    rw [MeasureTheory.Measure.restrict_smul, MeasureTheory.integral_smul_measure,
      MeasureTheory.setIntegral_dirac, ENNReal.toReal_ofReal (alphaTrue_nonneg n),
      Nat.floor_natCast, Real.norm_eq_abs, smul_eq_mul]
    split_ifs <;> ring
  have hsum_norm : Summable (fun n : ℕ ↦ ∫ x : ℝ, ‖w ⌊x⌋₊‖ ∂(μ n)) := by
    refine summable_of_ne_finset_zero (s := Finset.range (⌊R⌋₊ + 1)) fun n hn ↦ ?_
    rw [hnorm_each, ite_eq_right_iff.mpr (fun h ↦ absurd h (hnot n hn))]
  have hint : MeasureTheory.Integrable (fun x : ℝ ↦ w ⌊x⌋₊) (MeasureTheory.Measure.sum μ) :=
    MeasureTheory.integrable_sum_measure hint_each hsum_norm
  have hval_each : ∀ n : ℕ,
      ∫ x : ℝ, w ⌊x⌋₊ ∂(μ n) =
        if (n : ℝ) ∈ s then w n * alphaTrue n else 0 := fun n ↦ by
    dsimp only [μ]
    rw [MeasureTheory.Measure.restrict_smul, MeasureTheory.integral_smul_measure,
      MeasureTheory.setIntegral_dirac, ENNReal.toReal_ofReal (alphaTrue_nonneg n),
      Nat.floor_natCast, smul_eq_mul]
    split_ifs <;> ring
  rw [hrestrict, MeasureTheory.integral_sum_measure hint]
  have htsum : (∑' n : ℕ, ∫ x : ℝ, w ⌊x⌋₊ ∂(μ n)) =
      ∑ n ∈ Finset.range (⌊R⌋₊ + 1), ∫ x : ℝ, w ⌊x⌋₊ ∂(μ n) :=
    tsum_eq_sum fun n hn ↦ by rw [hval_each, ite_eq_right_iff.mpr (fun h ↦ absurd h (hnot n hn))]
  rw [htsum]
  simp_rw [hval_each]
  have h0_mem : 0 ∈ Finset.range (⌊R⌋₊ + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
  rw [← Finset.add_sum_erase _ _ h0_mem]
  have h0_val : (if ((0 : ℕ) : ℝ) ∈ s then w 0 * alphaTrue 0 else 0) = 0 := by
    rw [alphaTrue_zero, mul_zero, ite_self]
  have herase : (Finset.range (⌊R⌋₊ + 1)).erase 0 = Finset.Icc 1 ⌊R⌋₊ := by
    ext n; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]; omega
  rw [h0_val, zero_add, herase]

/-- Exact evaluation of `∫ x in Set.Ioc R₂' R₂, w ⌊x⌋₊ ∂muAlpha` for `1 ≤ R₂' ≤ R₂`. -/
theorem setIntegral_muAlpha_Ioc (w : ℕ → ℝ) {R₂' R₂ : ℝ} (hR₂' : 1 ≤ R₂') (hR₂ : R₂' ≤ R₂) :
    ∫ x in Set.Ioc R₂' R₂, w ⌊x⌋₊ ∂muAlpha =
      ∑ b ∈ Finset.Ioc ⌊R₂'⌋₊ ⌊R₂⌋₊, w b * alphaTrue b := by
  classical
  rw [setIntegral_muAlpha_of_subset_Iic w Set.Ioc_subset_Iic_self, ← Finset.sum_filter]
  congr 1
  ext b
  have hR₂'_nn : 0 ≤ R₂' := by linarith
  have hR₂_nn : 0 ≤ R₂ := by linarith
  simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_Ioc, Finset.mem_Ioc,
    ← Nat.floor_lt hR₂'_nn, ← Nat.le_floor_iff hR₂_nn]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨Nat.one_le_of_lt h.1, h.2⟩, h⟩⟩

/-- Exact evaluation of `∫ x in Set.Icc R₂' R₂, w ⌊x⌋₊ ∂muAlpha` for `1 ≤ R₂' ≤ R₂`. -/
theorem setIntegral_muAlpha_Icc (w : ℕ → ℝ) {R₂' R₂ : ℝ} (hR₂' : 1 ≤ R₂') (hR₂ : R₂' ≤ R₂) :
    ∫ x in Set.Icc R₂' R₂, w ⌊x⌋₊ ∂muAlpha =
      ∑ b ∈ Finset.Icc ⌈R₂'⌉₊ ⌊R₂⌋₊, w b * alphaTrue b := by
  classical
  rw [setIntegral_muAlpha_of_subset_Iic w Set.Icc_subset_Iic_self, ← Finset.sum_filter]
  congr 1
  ext b
  have hR₂_nn : 0 ≤ R₂ := by linarith
  have h1_ceil : 1 ≤ ⌈R₂'⌉₊ := Nat.one_le_cast.mp (hR₂'.trans (Nat.le_ceil R₂'))
  simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_Icc, ← Nat.ceil_le,
    ← Nat.le_floor_iff hR₂_nn]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨h1_ceil.trans h.1, h.2⟩, h⟩⟩

/-! ### Section 5: Two-dimensional `hatMu` box integral identities -/

/-- Fubini factorization for `hatMu` integrals of weights depending only on `⌊x.2⌋₊`. -/
theorem setIntegral_hatMu_prod (w : ℕ → ℝ) (S₁ S₂ : Set ℝ) :
    ∫ x in S₁ ×ˢ S₂, w ⌊x.2⌋₊ ∂hatMu =
      muX1.real S₁ * ∫ y in S₂, w ⌊y⌋₊ ∂muAlpha := by
  have : MeasureTheory.SigmaFinite muX1 := sigmaFinite_muX1
  have : MeasureTheory.SigmaFinite muAlpha := sigmaFinite_muAlpha
  have heq : (fun x : ℝ × ℝ ↦ w ⌊x.2⌋₊) = fun x : ℝ × ℝ ↦ (1 : ℝ) * w ⌊x.2⌋₊ := by
    ext x; ring
  rw [hatMu, heq,
    MeasureTheory.setIntegral_prod_mul (fun _ : ℝ ↦ (1 : ℝ)) (fun y : ℝ ↦ w ⌊y⌋₊) S₁ S₂,
    MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]

/-- Exact 2D `hatMu` integral over `[R₁', R₁) × (R₂', R₂]` for `1 ≤ R₁' ≤ R₁` and `1 ≤ R₂' ≤ R₂`. -/
theorem setIntegral_hatMu_Ico_Ioc (w : ℕ → ℝ) {R₁' R₁ R₂' R₂ : ℝ}
    (hR₁' : 1 ≤ R₁') (hR₁ : R₁' ≤ R₁) (hR₂' : 1 ≤ R₂') (hR₂ : R₂' ≤ R₂) :
    ∫ x in Set.Ico R₁' R₁ ×ˢ Set.Ioc R₂' R₂, w ⌊x.2⌋₊ ∂hatMu =
      Real.log (R₁ / R₁') * ∑ b ∈ Finset.Ioc ⌊R₂'⌋₊ ⌊R₂⌋₊, w b * alphaTrue b := by
  rw [setIntegral_hatMu_prod, muX1_real_Ico hR₁' hR₁, setIntegral_muAlpha_Ioc w hR₂' hR₂]

/-- Exact 2D `hatMu` integral over `(R₁', R₁] × (R₂', R₂]` for `1 ≤ R₁' ≤ R₁` and `1 ≤ R₂' ≤ R₂`. -/
theorem setIntegral_hatMu_Ioc_Ioc (w : ℕ → ℝ) {R₁' R₁ R₂' R₂ : ℝ}
    (hR₁' : 1 ≤ R₁') (hR₁ : R₁' ≤ R₁) (hR₂' : 1 ≤ R₂') (hR₂ : R₂' ≤ R₂) :
    ∫ x in Set.Ioc R₁' R₁ ×ˢ Set.Ioc R₂' R₂, w ⌊x.2⌋₊ ∂hatMu =
      Real.log (R₁ / R₁') * ∑ b ∈ Finset.Ioc ⌊R₂'⌋₊ ⌊R₂⌋₊, w b * alphaTrue b := by
  rw [setIntegral_hatMu_prod, muX1_real_Ioc hR₁' hR₁, setIntegral_muAlpha_Ioc w hR₂' hR₂]

/-- Exact 2D `hatMu` integral over `[R₁', R₁] × (R₂', R₂]` for `1 ≤ R₁' ≤ R₁` and `1 ≤ R₂' ≤ R₂`. -/
theorem setIntegral_hatMu_Icc_Ioc (w : ℕ → ℝ) {R₁' R₁ R₂' R₂ : ℝ}
    (hR₁' : 1 ≤ R₁') (hR₁ : R₁' ≤ R₁) (hR₂' : 1 ≤ R₂') (hR₂ : R₂' ≤ R₂) :
    ∫ x in Set.Icc R₁' R₁ ×ˢ Set.Ioc R₂' R₂, w ⌊x.2⌋₊ ∂hatMu =
      Real.log (R₁ / R₁') * ∑ b ∈ Finset.Ioc ⌊R₂'⌋₊ ⌊R₂⌋₊, w b * alphaTrue b := by
  rw [setIntegral_hatMu_prod, muX1_real_Icc hR₁' hR₁, setIntegral_muAlpha_Ioc w hR₂' hR₂]

/-- Exact 2D `hatMu` integral over `[R₁', R₁] × [R₂', R₂]` for `1 ≤ R₁' ≤ R₁` and `1 ≤ R₂' ≤ R₂`. -/
theorem setIntegral_hatMu_Icc_Icc (w : ℕ → ℝ) {R₁' R₁ R₂' R₂ : ℝ}
    (hR₁' : 1 ≤ R₁') (hR₁ : R₁' ≤ R₁) (hR₂' : 1 ≤ R₂') (hR₂ : R₂' ≤ R₂) :
    ∫ x in Set.Icc R₁' R₁ ×ˢ Set.Icc R₂' R₂, w ⌊x.2⌋₊ ∂hatMu =
      Real.log (R₁ / R₁') * ∑ b ∈ Finset.Icc ⌈R₂'⌉₊ ⌊R₂⌋₊, w b * alphaTrue b := by
  rw [setIntegral_hatMu_prod, muX1_real_Icc hR₁' hR₁, setIntegral_muAlpha_Icc w hR₂' hR₂]

private lemma psiTrue_sub_eq_sum_Ioc (t : QuarticType) {R₂' R₂ : ℝ} (hR₂ : R₂' ≤ R₂) :
    psiTrue t R₂ - psiTrue t R₂' =
      ∑ b ∈ Finset.Ioc ⌊R₂'⌋₊ ⌊R₂⌋₊, typeDensity t b * alphaTrue b := by
  have hfl_le : ⌊R₂'⌋₊ ≤ ⌊R₂⌋₊ := Nat.floor_mono hR₂
  have hsdiff : Finset.Icc 1 ⌊R₂⌋₊ \ Finset.Icc 1 ⌊R₂'⌋₊ = Finset.Ioc ⌊R₂'⌋₊ ⌊R₂⌋₊ := by
    ext b; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [psiTrue_def, psiTrue_def, ← Finset.sum_sdiff (Finset.Icc_subset_Icc_right hfl_le),
    hsdiff]
  ring

/-- Exact `hatMu` integral of `typeDensity t ⌊x.2⌋₊` over `[R₁', R₁) × (R₂', R₂]`. -/
theorem integral_hatMu_typeDensity_Ico_Ioc (t : QuarticType) {R₁' R₁ R₂' R₂ : ℝ}
    (hR₁' : 1 ≤ R₁') (hR₁ : R₁' ≤ R₁) (hR₂' : 1 ≤ R₂') (hR₂ : R₂' ≤ R₂) :
    ∫ x in Set.Ico R₁' R₁ ×ˢ Set.Ioc R₂' R₂, typeDensity t ⌊x.2⌋₊ ∂hatMu =
      Real.log (R₁ / R₁') * (psiTrue t R₂ - psiTrue t R₂') := by
  rw [setIntegral_hatMu_Ico_Ioc (typeDensity t) hR₁' hR₁ hR₂' hR₂,
    psiTrue_sub_eq_sum_Ioc t hR₂]

/-- Exact `hatMu` integral of `typeDensity t ⌊x.2⌋₊` over `(R₁', R₁] × (R₂', R₂]`. -/
theorem integral_hatMu_typeDensity_Ioc_Ioc (t : QuarticType) {R₁' R₁ R₂' R₂ : ℝ}
    (hR₁' : 1 ≤ R₁') (hR₁ : R₁' ≤ R₁) (hR₂' : 1 ≤ R₂') (hR₂ : R₂' ≤ R₂) :
    ∫ x in Set.Ioc R₁' R₁ ×ˢ Set.Ioc R₂' R₂, typeDensity t ⌊x.2⌋₊ ∂hatMu =
      Real.log (R₁ / R₁') * (psiTrue t R₂ - psiTrue t R₂') := by
  rw [setIntegral_hatMu_Ioc_Ioc (typeDensity t) hR₁' hR₁ hR₂' hR₂,
    psiTrue_sub_eq_sum_Ioc t hR₂]

/-- Exact `hatMu` integral of `typeDensity t ⌊x.2⌋₊` over `[R₁', R₁] × (R₂', R₂]`. -/
theorem integral_hatMu_typeDensity_Icc_Ioc (t : QuarticType) {R₁' R₁ R₂' R₂ : ℝ}
    (hR₁' : 1 ≤ R₁') (hR₁ : R₁' ≤ R₁) (hR₂' : 1 ≤ R₂') (hR₂ : R₂' ≤ R₂) :
    ∫ x in Set.Icc R₁' R₁ ×ˢ Set.Ioc R₂' R₂, typeDensity t ⌊x.2⌋₊ ∂hatMu =
      Real.log (R₁ / R₁') * (psiTrue t R₂ - psiTrue t R₂') := by
  rw [setIntegral_hatMu_Icc_Ioc (typeDensity t) hR₁' hR₁ hR₂' hR₂,
    psiTrue_sub_eq_sum_Ioc t hR₂]

end Papers.arxiv_2506_23766
