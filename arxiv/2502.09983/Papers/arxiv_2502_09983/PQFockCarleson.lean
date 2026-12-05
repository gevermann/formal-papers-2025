module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sui Huang, Xin Hu, "Toeplitz Operators on
   Fock Space $F_{\alpha}^{\infty}$", arXiv:2502.09983v1, https://arxiv.org/abs/2502.09983.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09983.ReproducingKernel

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# $(p, q)$ Fock-Carleson Measures for $0 < q < p < \infty$ (Lemma 1.4)

This module formalizes the pointwise sub-mean bound on `F_α^P` (`0 < P ≤ ∞`), the general
vanishing-implies-bounded criterion for `(P, q)` Fock-Carleson measures, and Lemma 1.4 (`0 < q <
p < ∞`) from Sui Huang and Xin Hu, *Toeplitz Operators on Fock Space $F_{\alpha}^{\infty}$*
(`arXiv:2502.09983v1`).

## Main declarations

- `Papers.arxiv_2502_09983.exists_norm_apply_mul_exp_le_fockAlphaNorm_all`
- `Papers.arxiv_2502_09983.isFockCarlesonMeasure_of_isPQVanishing`
- `Papers.arxiv_2502_09983.isPQFockCarleson_tfae` (Lemma 1.4)

## Source correspondence

From `main.tex` (`arXiv:2502.09983v1`):

- Lemma 1.4 (`main.tex:150-156`): `isPQFockCarleson_tfae`.

## Formalization Notes

- Lemma 1.4 (`main.tex:156`) writes `\mu(B(z, \delta)) \in l^{s'}` in condition `(5)` instead of
  the lattice ball sequence `{\mu(B(a_k, r))}_{k=1}^\infty \in \ell^{s'}` for a planar
  `r`-lattice `{a_k}`.
-/

public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology
open scoped Real ENNReal NNReal ComplexConjugate

namespace Papers.arxiv_2502_09983

/-! ### 1. Sub-Mean Bound and Vanishing-Implies-Bounded Criterion -/

/-- Pointwise weighted growth bound `‖f z‖ * fockWeightAlpha α z ≤ C * fockAlphaNorm α P f` for
all `0 < α`, `P ≠ 0`, and `f ∈ F_α^P`. -/
theorem exists_norm_apply_mul_exp_le_fockAlphaNorm_all {α : ℝ} (hα : 0 < α)
    {P : ℝ≥0∞} (hP0 : P ≠ 0) :
    ∃ C > 0, ∀ {f : ℂ → ℂ}, Complex.MemFockLp α P f → ∀ z : ℂ,
      ‖f z‖ * Complex.fockWeightAlpha α z ≤ C * Complex.fockAlphaNorm α P f := by
  rcases eq_or_ne P ∞ with rfl | hPtop
  · exact ⟨1, zero_lt_one, fun hf z ↦ by
      rw [one_mul]; exact Complex.norm_apply_mul_exp_le_fockAlphaNorm_top hf z⟩
  have hp_pos : 0 < P.toReal := ENNReal.toReal_pos hP0 hPtop
  let C : ℝ := ((1 / π) * Real.exp (P.toReal * α / 2) * (2 * π / (P.toReal * α))) ^ (1 / P.toReal)
  refine ⟨C, by positivity, fun {f} hf z ↦ ?_⟩
  have hm : AEStronglyMeasurable (Complex.fockWeightedAlpha α f) volume := by
    have hfc := hf.1.continuous
    have hcont : Continuous (Complex.fockWeightedAlpha α f) := by
      change Continuous fun w : ℂ ↦ f w * (Complex.fockWeightAlpha α w : ℂ)
      fun_prop
    exact hcont.aestronglyMeasurable
  have hint_all : Integrable (fun w : ℂ ↦ ‖Complex.fockWeightedAlpha α f w‖ ^ P.toReal) volume :=
    (integrable_norm_rpow_iff hm hP0 hPtop).mpr hf.2
  have hsub := submean_norm_apply_mul_exp_rpow_le hα hp_pos zero_lt_one le_rfl hf.1 z
  have hball_le : (∫ w in ball z 1, ‖f w * (Complex.fockWeightAlpha α w : ℂ)‖ ^ P.toReal) ≤
      ∫ w : ℂ, ‖Complex.fockWeightedAlpha α f w‖ ^ P.toReal := by
    have heq : (fun w : ℂ ↦ ‖f w * (Complex.fockWeightAlpha α w : ℂ)‖ ^ P.toReal) =
        fun w : ℂ ↦ ‖Complex.fockWeightedAlpha α f w‖ ^ P.toReal := by
      ext w; simp only [Complex.fockWeightedAlpha_apply]
    rw [heq]
    exact setIntegral_le_integral hint_all (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have hnorm_eq : (∫ w : ℂ, ‖Complex.fockWeightedAlpha α f w‖ ^ P.toReal) =
      (2 * π / (P.toReal * α)) * Complex.fockAlphaNorm α P f ^ P.toReal := by
    have hl : (∫⁻ w : ℂ, ‖Complex.fockWeightedAlpha α f w‖ₑ ^ P.toReal) =
        ∫⁻ w : ℂ, ENNReal.ofReal (‖Complex.fockWeightedAlpha α f w‖ ^ P.toReal) :=
      lintegral_congr fun w ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
    have hfn : Complex.fockAlphaNorm α P f =
        ((P.toReal * α / (2 * π)) *
          ∫ w : ℂ, ‖Complex.fockWeightedAlpha α f w‖ ^ P.toReal) ^ (1 / P.toReal) := by
      change (Complex.fockAlphaENorm α P f).toReal = _
      rw [Complex.fockAlphaENorm_of_ne_top α hPtop, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity),
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hP0 hPtop hm, ← ENNReal.toReal_rpow, hl,
        integral_eq_lintegral_of_nonneg_ae
          (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hint_all.aestronglyMeasurable,
        ← Real.mul_rpow (by positivity) ENNReal.toReal_nonneg]
    rw [hfn, ← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    field_simp [hp_pos.ne', hα.ne', Real.pi_pos.ne']
  have hprod_eq : ‖f z * (Complex.fockWeightAlpha α z : ℂ)‖ =
      ‖f z‖ * Complex.fockWeightAlpha α z := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Complex.fockWeightAlpha_nonneg α z)]
  have hpow_le : (‖f z‖ * Complex.fockWeightAlpha α z) ^ P.toReal ≤
      (C * Complex.fockAlphaNorm α P f) ^ P.toReal := by
    rw [← hprod_eq]
    calc ‖f z * (Complex.fockWeightAlpha α z : ℂ)‖ ^ P.toReal
        ≤ ((1 / π) * Real.exp (P.toReal * α * 1 ^ 2 / 2) / 1 ^ 2) *
            ∫ w in ball z 1, ‖f w * (Complex.fockWeightAlpha α w : ℂ)‖ ^ P.toReal := hsub
      _ ≤ ((1 / π) * Real.exp (P.toReal * α / 2)) *
            ((2 * π / (P.toReal * α)) * Complex.fockAlphaNorm α P f ^ P.toReal) := by
            have h1 : (1 / π) * Real.exp (P.toReal * α * 1 ^ 2 / 2) / 1 ^ 2 =
                (1 / π) * Real.exp (P.toReal * α / 2) := by norm_num
            rw [h1]
            exact mul_le_mul_of_nonneg_left (hball_le.trans_eq hnorm_eq) (by positivity)
      _ = (C * Complex.fockAlphaNorm α P f) ^ P.toReal := by
            dsimp only [C]
            rw [Real.mul_rpow (by positivity) (Complex.fockAlphaNorm_nonneg α P f),
              ← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
            ring
  exact (Real.rpow_le_rpow_iff
    (mul_nonneg (norm_nonneg _) (Complex.fockWeightAlpha_nonneg α z))
    (mul_nonneg (by positivity) (Complex.fockAlphaNorm_nonneg α P f)) hp_pos).mp hpow_le

/-- Every `(P, q)` vanishing Fock-Carleson measure is a `(P, q)` Fock-Carleson measure (`α > 0`,
`P ≠ 0`). -/
theorem isFockCarlesonMeasure_of_isPQVanishing {α q : ℝ} (hα : 0 < α)
    {P : ℝ≥0∞} (hP0 : P ≠ 0) {μ : Measure ℂ}
    (hvan : IsPQVanishingFockCarlesonMeasure α μ P (ENNReal.ofReal q)) :
    IsFockCarlesonMeasure α μ P (ENNReal.ofReal q) := by
  by_contra hnot
  rw [isFockCarlesonMeasure_iff] at hnot
  push Not at hnot
  obtain ⟨C₀, hC₀, hpt_all⟩ := exists_norm_apply_mul_exp_le_fockAlphaNorm_all hα (P := P) hP0
  have hex : ∀ n : ℕ, ∃ g : ℂ → ℂ, Complex.MemFockLp α P g ∧
      ENNReal.ofReal ((n : ℝ) + 1) * Complex.fockAlphaENorm α P g <
        weightedFockENorm α μ (ENNReal.ofReal q) g :=
    fun n ↦ hnot ((n : ℝ) + 1) (by positivity)
  choose g hg_mem hg_gt using hex
  have hg_pos : ∀ n : ℕ, 0 < Complex.fockAlphaNorm α P (g n) := by
    intro n
    have hgt := hg_gt n
    by_contra hle
    have h0 : Complex.fockAlphaNorm α P (g n) = 0 :=
      le_antisymm (not_lt.mp hle) (Complex.fockAlphaNorm_nonneg α P (g n))
    have hg_zero : g n = 0 := by
      ext z
      have hpt := hpt_all (hg_mem n) z
      rw [h0, mul_zero] at hpt
      have hprod : ‖g n z‖ * Complex.fockWeightAlpha α z = 0 :=
        le_antisymm hpt (mul_nonneg (norm_nonneg _) (Complex.fockWeightAlpha_nonneg α z))
      rcases mul_eq_zero.mp hprod with hfz | hw
      · exact norm_eq_zero.mp hfz
      · exact absurd hw (Complex.fockWeightAlpha_pos α z).ne'
    have hw_zero : weightedFockENorm α μ (ENNReal.ofReal q) (g n) = 0 := by
      have hw0 : Complex.fockWeightedAlpha α 0 = 0 := by ext z; simp
      rw [weightedFockENorm_apply, Complex.weightedFockLpENorm_def, hg_zero, hw0, eLpNorm_zero]
    rw [hw_zero] at hgt
    exact not_lt_zero hgt
  let c : ℕ → ℝ := fun n ↦ (((n : ℝ) + 1) * Complex.fockAlphaNorm α P (g n))⁻¹
  have hc_pos : ∀ n : ℕ, 0 < c n := fun n ↦ by
    have := hg_pos n; dsimp only [c]; positivity
  let f : ℕ → ℂ → ℂ := fun n z ↦ (c n : ℂ) * g n z
  have hf_mem : ∀ n : ℕ, Complex.MemFockLp α P (f n) := by
    intro n
    refine ⟨(hg_mem n).1.const_mul _, ?_⟩
    have heq : Complex.fockWeightedAlpha α (f n) =
        (c n : ℂ) • Complex.fockWeightedAlpha α (g n) := by
      ext z; simp only [f, Complex.fockWeightedAlpha_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [heq]
    exact (hg_mem n).2.const_smul (c n : ℂ)
  have hf_norm : ∀ n : ℕ, Complex.fockAlphaNorm α P (f n) = ((n : ℝ) + 1)⁻¹ := by
    intro n
    have heq : Complex.fockWeightedAlpha α (f n) =
        (c n : ℂ) • Complex.fockWeightedAlpha α (g n) := by
      ext z; simp only [f, Complex.fockWeightedAlpha_apply, Pi.smul_apply, smul_eq_mul]; ring
    have h1 : Complex.fockAlphaENorm α P (f n) =
        ENNReal.ofReal (c n) * Complex.fockAlphaENorm α P (g n) := by
      rcases eq_or_ne P ∞ with rfl | hPtop
      · rw [Complex.fockAlphaENorm_top, Complex.fockAlphaENorm_top, heq, eLpNorm_const_smul,
          eNorm_eq_nnNorm, Complex.nnNorm_real, Real.nnNorm_of_nonneg (hc_pos n).le]
        simp [ENNReal.ofReal, Real.toNNReal_of_nonneg (hc_pos n).le]
      · rw [Complex.fockAlphaENorm_of_ne_top α hPtop, Complex.fockAlphaENorm_of_ne_top α hPtop,
          heq, eLpNorm_const_smul, eNorm_eq_nnNorm, Complex.nnNorm_real,
          Real.nnNorm_of_nonneg (hc_pos n).le]
        simp only [ENNReal.ofReal, Real.toNNReal_of_nonneg (hc_pos n).le]
        ring
    change (Complex.fockAlphaENorm α P (f n)).toReal = ((n : ℝ) + 1)⁻¹
    rw [h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hc_pos n).le]
    change c n * Complex.fockAlphaNorm α P (g n) = ((n : ℝ) + 1)⁻¹
    have hA0 : Complex.fockAlphaNorm α P (g n) ≠ 0 := (hg_pos n).ne'
    dsimp only [c]; field_simp [hA0]
  have hf_loc : TendstoLocallyUniformly f 0 atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hK
    obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall 0
    let s : ℝ := max R 0
    have hs : 0 ≤ s := le_max_right R 0
    have hlim : Tendsto
        (fun n : ℕ ↦ C₀ * Real.exp ((α / 2) * s ^ 2) * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa using (tendsto_const_nhds (x := C₀ * Real.exp ((α / 2) * s ^ 2))).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(tendsto_order.mp hlim).2 ε hε] with n hn z hz
    rw [Pi.zero_apply, dist_zero_left]
    have hzs : ‖z‖ ≤ s := (mem_closedBall_zero_iff.mp (hKR hz)).trans (le_max_left R 0)
    have hpt := hpt_all (hf_mem n) z
    rw [hf_norm n] at hpt
    have hw0 : 0 < Complex.fockWeightAlpha α z := Complex.fockWeightAlpha_pos α z
    calc ‖f n z‖
        = (‖f n z‖ * Complex.fockWeightAlpha α z) * (Complex.fockWeightAlpha α z)⁻¹ := by
            field_simp [hw0.ne']
      _ ≤ (C₀ * ((n : ℝ) + 1)⁻¹) * Real.exp ((α / 2) * s ^ 2) := by
            refine mul_le_mul hpt ?_ (by positivity) (by positivity)
            rw [Complex.fockWeightAlpha_apply, ← Real.exp_neg, Real.exp_le_exp]
            have hsq : ‖z‖ ^ 2 ≤ s ^ 2 := by nlinarith [norm_nonneg z]
            nlinarith
      _ = C₀ * Real.exp ((α / 2) * s ^ 2) * ((n : ℝ) + 1)⁻¹ := by ring
      _ < ε := hn
  have hbln : BoundedLocallyNull α P f := by
    rw [boundedLocallyNull_iff]
    refine ⟨hf_mem, ⟨1, fun n ↦ ?_⟩, hf_loc⟩
    rw [hf_norm n, inv_le_one_iff₀]
    right; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlim0 := hvan f hbln
  have hge1 : ∀ n : ℕ, (1 : ℝ≥0∞) ≤ weightedFockENorm α μ (ENNReal.ofReal q) (f n) := by
    intro n
    have hgt := hg_gt n
    have heq_f : weightedFockENorm α μ (ENNReal.ofReal q) (f n) =
        ENNReal.ofReal (c n) * weightedFockENorm α μ (ENNReal.ofReal q) (g n) := by
      have hw : Complex.fockWeightedAlpha α (f n) =
          (c n : ℂ) • Complex.fockWeightedAlpha α (g n) := by
        ext z; simp only [f, Complex.fockWeightedAlpha_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [weightedFockENorm_apply, weightedFockENorm_apply, Complex.weightedFockLpENorm_def,
        Complex.weightedFockLpENorm_def, hw, eLpNorm_const_smul, eNorm_eq_nnNorm,
        Complex.nnNorm_real, Real.nnNorm_of_nonneg (hc_pos n).le]
      simp [ENNReal.ofReal, Real.toNNReal_of_nonneg (hc_pos n).le]
    have hlt_top : Complex.fockAlphaENorm α P (g n) < ∞ := (hg_mem n).fockAlphaENorm_lt_top
    have hA_eq : ENNReal.ofReal (Complex.fockAlphaNorm α P (g n)) =
        Complex.fockAlphaENorm α P (g n) :=
      ENNReal.ofReal_toReal hlt_top.ne
    have h1 : ENNReal.ofReal (c n) *
        (ENNReal.ofReal ((n : ℝ) + 1) * Complex.fockAlphaENorm α P (g n)) = 1 := by
      rw [← hA_eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (hc_pos n).le]
      have hA0 : Complex.fockAlphaNorm α P (g n) ≠ 0 := (hg_pos n).ne'
      have hprod : c n * (((n : ℝ) + 1) * Complex.fockAlphaNorm α P (g n)) = 1 := by
        dsimp only [c]; field_simp [hA0]
      rw [hprod, ENNReal.ofReal_one]
    calc (1 : ℝ≥0∞)
        = ENNReal.ofReal (c n) *
            (ENNReal.ofReal ((n : ℝ) + 1) * Complex.fockAlphaENorm α P (g n)) := h1.symm
      _ ≤ ENNReal.ofReal (c n) * weightedFockENorm α μ (ENNReal.ofReal q) (g n) :=
            mul_le_mul_right hgt.le _
      _ = weightedFockENorm α μ (ENNReal.ofReal q) (f n) := heq_f.symm
  exact not_le_of_gt zero_lt_one (ge_of_tendsto' hlim0 hge1)

/-! ### 2. $(p, q)$ Fock-Carleson Measures for $0 < q < p < \infty$ (Lemma 1.4) -/

private lemma eLpNorm_eq_lintegral_rpow_enorm_pos {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℂ} (hf : AEStronglyMeasurable f μ) {q : ℝ} (hq : 0 < q) :
    eLpNorm f (ENNReal.ofReal q) μ = (∫⁻ x : α, ‖f x‖ₑ ^ q ∂μ) ^ (1 / q) := by
  have htr := eLpNorm_eq_lintegral_rpow_eNorm_toReal
    (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top hf
  rwa [ENNReal.toReal_ofReal hq.le] at htr

private lemma integrable_exp_neg_mul_norm_sub_sq_planar {β : ℝ} (hβ : 0 < β) (z : ℂ) :
    Integrable (fun w : ℂ ↦ Real.exp (-β * ‖z - w‖ ^ 2)) volume := by
  have h0 : Integrable (fun w : ℂ ↦ (β / π) * Real.exp (-β * ‖w‖ ^ 2)) volume := by
    simpa using (Complex.integrable_gaussianPlanarMeasure_iff hβ.le).mp
      (Complex.integrable_norm_pow_gaussianPlanarMeasure hβ 0)
  have hc : β / π ≠ 0 := by positivity
  exact (((integrable_const_mul_iff hc.isUnit _).mp h0).comp_sub_right z).congr
    (.of_forall fun w ↦ by dsimp only; rw [norm_sub_rev])

private lemma integral_exp_neg_mul_norm_sub_sq_planar {β : ℝ} (hβ : 0 < β) (z : ℂ) :
    (∫ w : ℂ, Real.exp (-β * ‖z - w‖ ^ 2)) = π / β := by
  have : IsProbabilityMeasure (Complex.gaussianPlanarMeasure β) :=
    ⟨Complex.gaussianPlanarMeasure_univ hβ⟩
  have hprob : (∫ w : ℂ, (1 : ℝ) ∂Complex.gaussianPlanarMeasure β) = 1 := by simp
  rw [Complex.integral_gaussianPlanarMeasure hβ.le] at hprob
  simp only [smul_eq_mul, mul_one, integral_const_mul] at hprob
  have h0 : (∫ w : ℂ, Real.exp (-β * ‖w‖ ^ 2)) = π / β := by
    field_simp [hβ.ne', Real.pi_pos.ne'] at hprob ⊢; linarith
  exact (integral_congr_ae (.of_forall fun w ↦ by simp only [norm_sub_rev])).trans
    ((integral_sub_right_eq_self (fun u : ℂ ↦ Real.exp (-β * ‖u‖ ^ 2)) z).trans h0)

private lemma integrable_finset_sum_planar {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x : α ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have heq : (fun x : α ↦ ∑ i ∈ insert a s, f i x) =
          fun x : α ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_planar {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x : α, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x : α, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have heq : (fun x : α ↦ ∑ i ∈ insert a s, f i x) =
          fun x : α ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [heq, integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_planar s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma rpow_finset_sum_le_sum_rpow {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp0.ne']
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      have hi0 : 0 ≤ f i := hf i (Finset.mem_insert_self i s)
      have hs0 : 0 ≤ ∑ j ∈ s, f j :=
        Finset.sum_nonneg fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      exact (Real.rpow_add_le_add_rpow hi0 hs0 hp0.le hp1).trans
        (add_le_add le_rfl (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

private lemma memFockLp_fockNormKernelFun_pos {α p : ℝ} (hα : 0 < α) (hp : 0 < p) (z : ℂ) :
    Complex.MemFockLp α (ENNReal.ofReal p) (Complex.fockNormKernelFun α z) := by
  have hdiff : Differentiable ℂ (Complex.fockNormKernelFun α z) :=
    (Complex.memFockLp_fockNormKernelFun hα le_rfl z).1
  have hcont : Continuous (Complex.fockWeightedAlpha α (Complex.fockNormKernelFun α z)) := by
    have hc := hdiff.continuous
    change Continuous fun w : ℂ ↦
      Complex.fockNormKernelFun α z w * (Complex.fockWeightAlpha α w : ℂ)
    fun_prop
  have hint : Integrable
      (fun w : ℂ ↦ ‖Complex.fockWeightedAlpha α (Complex.fockNormKernelFun α z) w‖ ^ p)
      volume := by
    have heq : (fun w : ℂ ↦
        ‖Complex.fockWeightedAlpha α (Complex.fockNormKernelFun α z) w‖ ^ p) =
        fun w : ℂ ↦ Real.exp (-(p * α / 2) * ‖z - w‖ ^ 2) := by
      ext w
      rw [Complex.norm_fockWeightedAlpha_fockNormKernelFun, ← Real.exp_mul, norm_sub_rev]
      congr 1; ring
    rw [heq]
    exact integrable_exp_neg_mul_norm_sub_sq_planar (by positivity) z
  refine ⟨hdiff, ?_⟩
  rw [← integrable_norm_rpow_iff hcont.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
  exact hint

private lemma rademacher_fock_upper_bound {α p r : ℝ} (hα : 0 < α) (hp : 0 < p)
    {a : ℕ → ℂ} (ha : Complex.IsPlanarLattice r a) :
    ∃ C_p > 0, ∀ (F : Finset ℕ) (c : ℕ → ℝ) (ε : F → Bool),
      let g : ℂ → ℂ := ∑ k : F,
        (PolydiscHardy.radSign ℂ (ε k) * (c k : ℂ)) • Complex.fockNormKernelFun α (a k)
      Complex.MemFockLp α (ENNReal.ofReal p) g ∧
        Complex.fockAlphaENorm α (ENNReal.ofReal p) g ≤
          ENNReal.ofReal C_p * ENNReal.ofReal ((∑ k ∈ F, |c k| ^ p) ^ (1 / p)) := by
  obtain ⟨M_lat, hM_lat, htsum⟩ := Complex.exists_tsum_exp_le_of_isPlanarLattice ha (half_pos hα)
  let C_p : ℝ := if p ≤ 1 then 1 else (p * M_lat ^ (p - 1)) ^ (1 / p)
  have hCp_pos : 0 < C_p := by dsimp [C_p]; split_ifs <;> positivity
  refine ⟨C_p, hCp_pos, fun F c ε ↦ ?_⟩
  dsimp only
  let g : ℂ → ℂ := ∑ k : F,
    (PolydiscHardy.radSign ℂ (ε k) * (c k : ℂ)) • Complex.fockNormKernelFun α (a k)
  have hg_diff : Differentiable ℂ g := Differentiable.sum fun k _ ↦
    (Complex.memFockLp_fockNormKernelFun hα le_rfl (a k)).1.const_smul _
  have hg_cont : Continuous (Complex.fockWeightedAlpha α g) := by
    have hc := hg_diff.continuous
    change Continuous fun w : ℂ ↦ g w * (Complex.fockWeightAlpha α w : ℂ)
    fun_prop
  have hg_pt : ∀ w : ℂ, ‖Complex.fockWeightedAlpha α g w‖ ≤
      ∑ k ∈ F, |c k| * Real.exp (-(α / 2) * ‖w - a k‖ ^ 2) := fun w ↦ by
    rw [Complex.norm_fockWeightedAlpha_apply]
    simp only [g, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc ‖∑ k : F, (PolydiscHardy.radSign ℂ (ε k) * (c k : ℂ)) *
            Complex.fockNormKernelFun α (a k) w‖ * Complex.fockWeightAlpha α w
        = ‖(∑ k : F, (PolydiscHardy.radSign ℂ (ε k) * (c k : ℂ)) *
              Complex.fockNormKernelFun α (a k) w) *
              (Complex.fockWeightAlpha α w : ℂ)‖ := by
            rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (Complex.fockWeightAlpha_nonneg α w)]
      _ = ‖∑ k : F, (PolydiscHardy.radSign ℂ (ε k) * (c k : ℂ)) *
              Complex.fockNormKernelFun α (a k) w *
              (Complex.fockWeightAlpha α w : ℂ)‖ := by
            rw [Finset.sum_mul]
      _ ≤ ∑ k : F, ‖(PolydiscHardy.radSign ℂ (ε k) * (c k : ℂ)) *
              Complex.fockNormKernelFun α (a k) w *
              (Complex.fockWeightAlpha α w : ℂ)‖ :=
            norm_sum_le _ _
      _ = ∑ k : F, |c k| * Real.exp (-(α / 2) * ‖w - a k‖ ^ 2) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [mul_assoc, norm_mul, norm_mul, PolydiscHardy.norm_radSign, one_mul,
              Complex.norm_real, Real.norm_eq_abs,
              ← Complex.fockWeightedAlpha_apply,
              Complex.norm_fockWeightedAlpha_fockNormKernelFun]
      _ = ∑ k ∈ F, |c k| * Real.exp (-(α / 2) * ‖w - a k‖ ^ 2) :=
            Finset.sum_coe_sort F (fun k ↦ |c k| * Real.exp (-(α / 2) * ‖w - a k‖ ^ 2))
  have hint_g : Integrable (fun w : ℂ ↦ ‖Complex.fockWeightedAlpha α g w‖ ^ p) volume ∧
      (∫ w : ℂ, ‖Complex.fockWeightedAlpha α g w‖ ^ p) ≤
        (2 * π / (p * α)) * (C_p ^ p * ∑ k ∈ F, |c k| ^ p) := by
    by_cases hp1 : p ≤ 1
    · let H : ℂ → ℝ := fun w ↦ ∑ k ∈ F, |c k| ^ p * Real.exp (-(p * α / 2) * ‖w - a k‖ ^ 2)
      have hH_int_k : ∀ k ∈ F,
          Integrable (fun w : ℂ ↦ |c k| ^ p * Real.exp (-(p * α / 2) * ‖w - a k‖ ^ 2)) volume :=
        fun k _ ↦ ((integrable_exp_neg_mul_norm_sub_sq_planar (β := p * α / 2)
          (by positivity) (a k)).congr
          (.of_forall fun w ↦ by dsimp only; rw [norm_sub_rev])).const_mul _
      have hH_int : Integrable H volume := integrable_finset_sum_planar F hH_int_k
      have hg_dom : Integrable (fun w : ℂ ↦ ‖Complex.fockWeightedAlpha α g w‖ ^ p) volume := by
        refine hH_int.mono' (hg_cont.norm.rpow_const fun _ ↦ Or.inr hp.le).aestronglyMeasurable
          (.of_forall fun w ↦ ?_)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        calc ‖Complex.fockWeightedAlpha α g w‖ ^ p
            ≤ (∑ k ∈ F, |c k| * Real.exp (-(α / 2) * ‖w - a k‖ ^ 2)) ^ p :=
                Real.rpow_le_rpow (norm_nonneg _) (hg_pt w) hp.le
          _ ≤ ∑ k ∈ F, (|c k| * Real.exp (-(α / 2) * ‖w - a k‖ ^ 2)) ^ p :=
                rpow_finset_sum_le_sum_rpow F (fun _ _ ↦ by positivity) hp hp1
          _ = H w := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [Real.mul_rpow (abs_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul]
                congr 2; ring
      have hH_val : (∫ w : ℂ, H w) = (2 * π / (p * α)) * ∑ k ∈ F, |c k| ^ p := by
        dsimp only [H]
        rw [integral_finset_sum_planar F hH_int_k, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_const_mul,
          show (∫ w : ℂ, Real.exp (-(p * α / 2) * ‖w - a k‖ ^ 2)) =
              ∫ w : ℂ, Real.exp (-(p * α / 2) * ‖a k - w‖ ^ 2) by
            refine integral_congr_ae (.of_forall fun w ↦ ?_)
            dsimp only; rw [norm_sub_rev],
          integral_exp_neg_mul_norm_sub_sq_planar (by positivity : 0 < p * α / 2) (a k)]
        field_simp [hp.ne', hα.ne']
      have hg_int_le : (∫ w : ℂ, ‖Complex.fockWeightedAlpha α g w‖ ^ p) ≤ ∫ w : ℂ, H w := by
        refine integral_mono hg_dom hH_int fun w ↦ ?_
        calc ‖Complex.fockWeightedAlpha α g w‖ ^ p
            ≤ (∑ k ∈ F, |c k| * Real.exp (-(α / 2) * ‖w - a k‖ ^ 2)) ^ p :=
                Real.rpow_le_rpow (norm_nonneg _) (hg_pt w) hp.le
          _ ≤ ∑ k ∈ F, (|c k| * Real.exp (-(α / 2) * ‖w - a k‖ ^ 2)) ^ p :=
                rpow_finset_sum_le_sum_rpow F (fun _ _ ↦ by positivity) hp hp1
          _ = H w := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [Real.mul_rpow (abs_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul]
                congr 2; ring
      have hCp_eq : C_p ^ p = 1 := by simp [C_p, hp1]
      refine ⟨hg_dom, hg_int_le.trans_eq ?_⟩
      rw [hH_val, hCp_eq, one_mul]
    · have hp_gt : 1 < p := lt_of_not_ge hp1
      let H : ℂ → ℝ := fun w ↦
        M_lat ^ (p - 1) * ∑ k ∈ F, |c k| ^ p * Real.exp (-(α / 2) * ‖w - a k‖ ^ 2)
      have hH_int_k : ∀ k ∈ F,
          Integrable (fun w : ℂ ↦ |c k| ^ p * Real.exp (-(α / 2) * ‖w - a k‖ ^ 2)) volume :=
        fun k _ ↦ ((integrable_exp_neg_mul_norm_sub_sq_planar (half_pos hα) (a k)).congr
          (.of_forall fun w ↦ by dsimp only; rw [norm_sub_rev])).const_mul _
      have hH_int : Integrable H volume := (integrable_finset_sum_planar F hH_int_k).const_mul _
      have hpt_H : ∀ w : ℂ, ‖Complex.fockWeightedAlpha α g w‖ ^ p ≤ H w := fun w ↦ by
        let v : ℕ → ℝ := fun k ↦ Real.exp (-(α / 2) * ‖w - a k‖ ^ 2)
        let u : ℕ → ℝ := fun k ↦ |c k|
        have hv_sum : ∑ k ∈ F, v k ≤ M_lat :=
          ((htsum w).1.sum_le_tsum F fun _ _ ↦ (Real.exp_pos _).le).trans (htsum w).2
        have hhold := Real.inner_le_weight_mul_Lp_of_nonneg F hp_gt.le v u
          (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ abs_nonneg _)
        have hpow := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hhold hp.le
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
          ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
          show (1 - p⁻¹) * p = p - 1 by field_simp [hp.ne'],
          inv_mul_cancel₀ hp.ne', Real.rpow_one] at hpow
        have hsum_eq : (∑ k ∈ F, v k * u k) =
            ∑ k ∈ F, |c k| * Real.exp (-(α / 2) * ‖w - a k‖ ^ 2) :=
          Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
        have hsum_eq2 : (∑ k ∈ F, v k * u k ^ p) =
            ∑ k ∈ F, |c k| ^ p * Real.exp (-(α / 2) * ‖w - a k‖ ^ 2) :=
          Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
        rw [hsum_eq, hsum_eq2] at hpow
        calc ‖Complex.fockWeightedAlpha α g w‖ ^ p
            ≤ (∑ k ∈ F, |c k| * Real.exp (-(α / 2) * ‖w - a k‖ ^ 2)) ^ p :=
                Real.rpow_le_rpow (norm_nonneg _) (hg_pt w) hp.le
          _ ≤ (∑ k ∈ F, v k) ^ (p - 1) *
                ∑ k ∈ F, |c k| ^ p * Real.exp (-(α / 2) * ‖w - a k‖ ^ 2) := hpow
          _ ≤ H w := by
                dsimp only [H]
                exact mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
                    hv_sum (sub_nonneg.mpr hp_gt.le))
                  (Finset.sum_nonneg fun _ _ ↦ by positivity)
      have hg_dom : Integrable (fun w : ℂ ↦ ‖Complex.fockWeightedAlpha α g w‖ ^ p) volume :=
        hH_int.mono' (hg_cont.norm.rpow_const fun _ ↦ Or.inr hp.le).aestronglyMeasurable
          (.of_forall fun w ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact hpt_H w)
      have hH_val : (∫ w : ℂ, H w) =
          (2 * π / (p * α)) * ((p * M_lat ^ (p - 1)) * ∑ k ∈ F, |c k| ^ p) := by
        dsimp only [H]
        rw [integral_const_mul, integral_finset_sum_planar F hH_int_k]
        have hsum_val : (∑ k ∈ F, ∫ w : ℂ, |c k| ^ p * Real.exp (-(α / 2) * ‖w - a k‖ ^ 2)) =
            (2 * π / α) * ∑ k ∈ F, |c k| ^ p := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [integral_const_mul,
            show (∫ w : ℂ, Real.exp (-(α / 2) * ‖w - a k‖ ^ 2)) =
                ∫ w : ℂ, Real.exp (-(α / 2) * ‖a k - w‖ ^ 2) by
              refine integral_congr_ae (.of_forall fun w ↦ ?_)
              dsimp only; rw [norm_sub_rev],
            integral_exp_neg_mul_norm_sub_sq_planar (half_pos hα) (a k)]
          field_simp [hα.ne']
        rw [hsum_val]; field_simp [hp.ne', hα.ne']
      have hCp_eq : C_p ^ p = p * M_lat ^ (p - 1) := by
        simp only [C_p, hp1, ↓reduceIte]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one]
      refine ⟨hg_dom, (integral_mono hg_dom hH_int hpt_H).trans_eq ?_⟩
      rw [hH_val, hCp_eq]
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hg_memLp : MemLp (Complex.fockWeightedAlpha α g) (ENNReal.ofReal p) volume := by
    rw [← integrable_norm_rpow_iff hg_cont.aestronglyMeasurable hp_ne
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
    exact hint_g.1
  refine ⟨⟨hg_diff, hg_memLp⟩, ?_⟩
  have hl_eq : ENNReal.ofReal (∫ w : ℂ, ‖Complex.fockWeightedAlpha α g w‖ ^ p) =
      ∫⁻ w : ℂ, ‖Complex.fockWeightedAlpha α g w‖ₑ ^ p ∂volume := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_g.1
      (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    refine lintegral_congr fun w ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  have hCp_rpow : (C_p ^ p) ^ (1 / p) = C_p := by
    rw [← Real.rpow_mul hCp_pos.le, mul_one_div_cancel hp.ne', Real.rpow_one]
  rw [Complex.fockAlphaENorm_of_ne_top α ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le,
    eLpNorm_eq_lintegral_rpow_enorm_pos hg_cont.aestronglyMeasurable hp, ← hl_eq,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  conv_rhs =>
    rw [← ENNReal.ofReal_mul hCp_pos.le, ← hCp_rpow,
      ← Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ (by positivity))
  calc (p * α / (2 * π)) * ∫ w : ℂ, ‖Complex.fockWeightedAlpha α g w‖ ^ p
      ≤ (p * α / (2 * π)) * ((2 * π / (p * α)) * (C_p ^ p * ∑ k ∈ F, |c k| ^ p)) :=
          mul_le_mul_of_nonneg_left hint_g.2 (by positivity)
    _ = C_p ^ p * ∑ k ∈ F, |c k| ^ p := by field_simp [hp.ne', hα.ne', Real.pi_pos.ne']

/-- Lemma 1.4 (`main.tex:150-156`): for `0 < q < p < ∞`, `α > 0`, `t > 0`, `δ > 0`, and any
planar `r`-lattice `a`, with conjugate exponent `s' = p / (p - q)` (`1 / (p / q) + 1 / s' = 1`),
the following are equivalent:
1. `μ` is a `(p, q)` Fock-Carleson measure;
2. `μ` is a `(p, q)` vanishing Fock-Carleson measure;
3. `Complex.berezinMeasure α t μ ∈ L^{s'}(ℂ, dA)` (with `HasFiniteBerezinMeasure α t μ`);
4. `z ↦ (μ (ball z δ)).toReal ∈ L^{s'}(ℂ, dA)` (with `IsLocallyFiniteMeasure μ`);
5. `{k ↦ (μ (ball (a k) r)).toReal} ∈ ℓ^{s'}` (with finite lattice ball masses). -/
theorem isPQFockCarleson_tfae {α p q t δ r : ℝ} {a : ℕ → ℂ} (hα : 0 < α) (hq : 0 < q)
    (hqp : q < p) (ht : 0 < t) (hδ : 0 < δ) (ha : IsRLattice r a) (μ : Measure ℂ) :
    List.TFAE
      [IsFockCarlesonMeasure α μ (ENNReal.ofReal p) (ENNReal.ofReal q),
       IsPQVanishingFockCarlesonMeasure α μ (ENNReal.ofReal p) (ENNReal.ofReal q),
       Complex.HasFiniteBerezinMeasure α t μ ∧
         MemLp (Complex.berezinMeasure α t μ) (ENNReal.ofReal (p / (p - q))) volume,
       IsLocallyFiniteMeasure μ ∧
         MemLp (fun z : ℂ ↦ (μ (ball z δ)).toReal) (ENNReal.ofReal (p / (p - q))) volume,
       (∀ k : ℕ, μ (ball (a k) r) < ∞) ∧
         Memℓp (fun k : ℕ ↦ (μ (ball (a k) r)).toReal) (ENNReal.ofReal (p / (p - q)))] := by
  have hp : 0 < p := hq.trans hqp
  have hpq_pos : 0 < p - q := sub_pos.mpr hqp
  let s : ℝ := p / q
  let s' : ℝ := p / (p - q)
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hs'_pos : 0 < s' := by dsimp [s']; positivity
  have hs'_gt1 : 1 < s' := by dsimp [s']; rw [one_lt_div hpq_pos]; linarith
  have hs'_ge1_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal s' := by
    simpa using ENNReal.ofReal_le_ofReal hs'_gt1.le
  have hconj : s'.HolderConjugate s :=
    { inv_add_inv_eq_inv := by
        dsimp [s, s']; field_simp [hp.ne', hq.ne', hpq_pos.ne']; ring
      left_pos := hs'_pos
      right_pos := hs_pos }
  have h35 : List.TFAE
      [Complex.HasFiniteBerezinMeasure α t μ ∧
         MemLp (Complex.berezinMeasure α t μ) (ENNReal.ofReal s') volume,
       IsLocallyFiniteMeasure μ ∧
         MemLp (fun z : ℂ ↦ (μ (ball z δ)).toReal) (ENNReal.ofReal s') volume,
       (∀ k : ℕ, μ (ball (a k) r) < ∞) ∧
         Memℓp (fun k : ℕ ↦ (μ (ball (a k) r)).toReal) (ENNReal.ofReal s')] :=
    berezin_memLp_tfae hα ht hδ ha hs'_ge1_enn μ
  have h1_to_5 : IsFockCarlesonMeasure α μ (ENNReal.ofReal p) (ENNReal.ofReal q) →
      ((∀ k : ℕ, μ (ball (a k) r) < ∞) ∧
        Memℓp (fun k : ℕ ↦ (μ (ball (a k) r)).toReal) (ENNReal.ofReal s')) := by
    intro hcar
    rw [isFockCarlesonMeasure_iff] at hcar
    rcases hcar with ⟨C, hC, hbound⟩
    have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
    have hqtop : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
    have hball_fin : ∀ k : ℕ, μ (ball (a k) r) < ∞ := fun k ↦ by
      have hk_mem := memFockLp_fockNormKernelFun_pos hα hp (a k)
      have hb := hbound _ hk_mem
      have hm_k : AEStronglyMeasurable
          (Complex.fockWeightedAlpha α (Complex.fockNormKernelFun α (a k))) μ := by
        have hfc := hk_mem.1.continuous
        have hc : Continuous
            (Complex.fockWeightedAlpha α (Complex.fockNormKernelFun α (a k))) := by
          change Continuous fun z : ℂ ↦
            Complex.fockNormKernelFun α (a k) z * (Complex.fockWeightAlpha α z : ℂ)
          fun_prop
        exact hc.aestronglyMeasurable
      rw [weightedFockENorm_apply, Complex.weightedFockLpENorm_def,
        eLpNorm_eq_lintegral_rpow_enorm_pos hm_k hq] at hb
      have h_top : (∫⁻ z : ℂ, ‖Complex.fockWeightedAlpha α
          (Complex.fockNormKernelFun α (a k)) z‖ₑ ^ q ∂μ) < ∞ := by
        have hb_lt : (∫⁻ z : ℂ, ‖Complex.fockWeightedAlpha α
            (Complex.fockNormKernelFun α (a k)) z‖ₑ ^ q ∂μ) ^ (1 / q) < ∞ :=
          hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hk_mem.fockAlphaENorm_lt_top)
        exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hq)).mp hb_lt
      let c₀ : ℝ := Real.exp (-(α * q * r ^ 2 / 2))
      have hc₀ : 0 < c₀ := Real.exp_pos _
      have hlow : ENNReal.ofReal c₀ * μ (ball (a k) r) ≤
          ∫⁻ z : ℂ, ‖Complex.fockWeightedAlpha α
            (Complex.fockNormKernelFun α (a k)) z‖ₑ ^ q ∂μ := by
        calc ENNReal.ofReal c₀ * μ (ball (a k) r)
            = ∫⁻ _ in ball (a k) r, ENNReal.ofReal c₀ ∂μ := (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ z in ball (a k) r, ‖Complex.fockWeightedAlpha α
                (Complex.fockNormKernelFun α (a k)) z‖ₑ ^ q ∂μ := by
                refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ?_
                rw [← ofReal_norm, Complex.norm_fockWeightedAlpha_fockNormKernelFun,
                  ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hq.le, ← Real.exp_mul]
                refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
                have hdist : ‖z - a k‖ < r := by simpa [mem_ball, dist_eq_norm] using hz
                have hsq : ‖z - a k‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg (z - a k)]
                nlinarith [mul_pos hα hq]
          _ ≤ ∫⁻ z : ℂ, ‖Complex.fockWeightedAlpha α
                (Complex.fockNormKernelFun α (a k)) z‖ₑ ^ q ∂μ :=
                setLIntegral_le_lintegral _ _
      by_contra hinf
      rw [not_lt, top_le_iff] at hinf
      have htop_eq : ENNReal.ofReal c₀ * μ (ball (a k) r) = ∞ := by
        rw [hinf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc₀).ne']
      exact h_top.ne (top_le_iff.mp (htop_eq ▸ hlow))
    refine ⟨hball_fin, ?_⟩
    have hs'_to : (ENNReal.ofReal s').toReal = s' := ENNReal.toReal_ofReal hs'_pos.le
    rw [memℓp_gen_iff (by rw [hs'_to]; exact hs'_pos), hs'_to]
    let c : ℕ → ℝ := fun k ↦ (μ (ball (a k) r)).toReal
    have hc_nn : ∀ k : ℕ, 0 ≤ c k := fun _ ↦ ENNReal.toReal_nonneg
    have hnorm_eq : (fun k : ℕ ↦ ‖c k‖ ^ s') = fun k : ℕ ↦ c k ^ s' :=
      funext fun k ↦ by rw [Real.norm_of_nonneg (hc_nn k)]
    rw [hnorm_eq]
    obtain ⟨κ, hκ, hrad⟩ := rademacher_lattice_lower_bound hα hq ha
    obtain ⟨C_p, hCp, hup⟩ := rademacher_fock_upper_bound hα hp ha
    refine summable_of_sum_range_le (c := ((C * C_p) ^ q / κ) ^ s')
      (fun _ ↦ by positivity) fun N ↦ ?_
    let F : Finset ℕ := Finset.range N
    let lam : ℕ → ℝ := fun k ↦ c k ^ (1 / (p - q))
    let S : ℝ := ∑ k ∈ F, c k ^ s'
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hlam_q : ∀ k : ℕ, |lam k| ^ q * c k = c k ^ s' := fun k ↦ by
      have hlam_nn : 0 ≤ lam k := Real.rpow_nonneg (hc_nn k) _
      rw [abs_of_nonneg hlam_nn]
      rcases eq_or_lt_of_le (hc_nn k) with h0 | hk_pos
      · simp [lam, ← h0, Real.zero_rpow hs'_pos.ne']
      · dsimp only [lam, s']
        rw [← Real.rpow_mul hk_pos.le]
        conv_lhs => rhs; rw [← Real.rpow_one (c k)]
        rw [← Real.rpow_add hk_pos, one_div_mul_eq_div]
        congr 1; field_simp [hpq_pos.ne']; ring
    have hlam_p : ∀ k : ℕ, |lam k| ^ p = c k ^ s' := fun k ↦ by
      have hlam_nn : 0 ≤ lam k := Real.rpow_nonneg (hc_nn k) _
      rw [abs_of_nonneg hlam_nn]
      dsimp only [lam, s']
      rw [← Real.rpow_mul (hc_nn k), one_div_mul_eq_div]
    let g : (F → Bool) → ℂ → ℂ := fun ε ↦ ∑ k : F,
      (PolydiscHardy.radSign ℂ (ε k) * (lam k : ℂ)) • Complex.fockNormKernelFun α (a k)
    have hg_int : ∀ ε : F → Bool,
        Integrable (fun z : ℂ ↦ ‖Complex.fockWeightedAlpha α (g ε) z‖ ^ q) μ ∧
        (∫ z : ℂ, ‖Complex.fockWeightedAlpha α (g ε) z‖ ^ q ∂μ) ≤
          (C * C_p) ^ q * S ^ (q / p) := fun ε ↦ by
      obtain ⟨hg_mem, hg_enorm⟩ := hup F lam ε
      have hb := hbound _ hg_mem
      have hm : AEStronglyMeasurable (Complex.fockWeightedAlpha α (g ε)) μ := by
        have hfc := hg_mem.1.continuous
        have hc : Continuous (Complex.fockWeightedAlpha α (g ε)) := by
          change Continuous fun z : ℂ ↦ g ε z * (Complex.fockWeightAlpha α z : ℂ); fun_prop
        exact hc.aestronglyMeasurable
      have hlt_top : eLpNorm (Complex.fockWeightedAlpha α (g ε)) (ENNReal.ofReal q) μ < ∞ := by
        rw [← Complex.weightedFockLpENorm_def, ← weightedFockENorm_apply]
        exact hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg_mem.fockAlphaENorm_lt_top)
      have hint_q : Integrable (fun z : ℂ ↦ ‖Complex.fockWeightedAlpha α (g ε) z‖ ^ q) μ := by
        have h1 := (integrable_norm_rpow_iff hm hq0 hqtop).mpr hlt_top
        rwa [ENNReal.toReal_ofReal hq.le] at h1
      refine ⟨hint_q, ?_⟩
      rw [weightedFockENorm_apply, Complex.weightedFockLpENorm_def,
        eLpNorm_eq_lintegral_rpow_enorm_pos hm hq] at hb
      have hl_eq : ENNReal.ofReal (∫ z : ℂ, ‖Complex.fockWeightedAlpha α (g ε) z‖ ^ q ∂μ) =
          ∫⁻ z : ℂ, ‖Complex.fockWeightedAlpha α (g ε) z‖ₑ ^ q ∂μ := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_q
          (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
        refine lintegral_congr fun z ↦ ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
      have hsum_lam : (∑ k ∈ F, |lam k| ^ p) = S := Finset.sum_congr rfl fun k _ ↦ hlam_p k
      have hpow : ENNReal.ofReal (∫ z : ℂ, ‖Complex.fockWeightedAlpha α (g ε) z‖ ^ q ∂μ) ≤
          ENNReal.ofReal ((C * C_p) ^ q * S ^ (q / p)) := by
        calc ENNReal.ofReal (∫ z : ℂ, ‖Complex.fockWeightedAlpha α (g ε) z‖ ^ q ∂μ)
            = (((∫⁻ z : ℂ, ‖Complex.fockWeightedAlpha α (g ε) z‖ₑ ^ q ∂μ) ^ (1 / q)) ^ q) := by
                rw [hl_eq, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]
          _ ≤ (ENNReal.ofReal C * Complex.fockAlphaENorm α (ENNReal.ofReal p) (g ε)) ^ q :=
                ENNReal.rpow_le_rpow hb hq.le
          _ ≤ (ENNReal.ofReal C *
                (ENNReal.ofReal C_p * ENNReal.ofReal (S ^ (1 / p)))) ^ q := by
                rw [hsum_lam] at hg_enorm
                exact ENNReal.rpow_le_rpow (mul_le_mul_right hg_enorm _) hq.le
          _ = ENNReal.ofReal ((C * C_p) ^ q * S ^ (q / p)) := by
                rw [← mul_assoc, ← ENNReal.ofReal_mul hC.le,
                  ← ENNReal.ofReal_mul (by positivity),
                  ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le,
                  Real.mul_rpow (by positivity) (by positivity),
                  ← Real.rpow_mul hS_nn, one_div_mul_eq_div]
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hpow
    have hrad_int : κ * S ≤ (C * C_p) ^ q * S ^ (q / p) := by
      have hind_int : ∀ k ∈ F, Integrable ((ball (a k) r).indicator (fun _ ↦ (1 : ℝ))) μ :=
        fun k _ ↦ (integrableOn_const (hs := (hball_fin k).ne)).integrable_indicator
          measurableSet_ball
      have hsum_int : Integrable (fun z : ℂ ↦
          κ * ∑ k ∈ F, |lam k| ^ q * (ball (a k) r).indicator (fun _ ↦ (1 : ℝ)) z) μ :=
        (integrable_finset_sum_planar F fun k hk ↦ (hind_int k hk).const_mul _).const_mul κ
      have hrhs_int : Integrable (fun z : ℂ ↦ ((2 : ℝ) ^ F.card)⁻¹ *
          ∑ ε : F → Bool, ‖Complex.fockWeightedAlpha α (g ε) z‖ ^ q) μ :=
        (integrable_finset_sum_planar Finset.univ fun ε _ ↦ (hg_int ε).1).const_mul _
      have hint_mono := integral_mono hsum_int hrhs_int fun z ↦ by
        simpa [g, Complex.fockWeightedAlpha_apply] using hrad F lam z
      rw [integral_const_mul,
        integral_finset_sum_planar F (fun k hk ↦ (hind_int k hk).const_mul _)] at hint_mono
      have hlhs_eq : (∑ k ∈ F, ∫ z : ℂ,
          |lam k| ^ q * (ball (a k) r).indicator (fun _ ↦ (1 : ℝ)) z ∂μ) = S := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_const_mul, integral_indicator measurableSet_ball, setIntegral_const,
          Measure.real, smul_eq_mul, mul_one]
        exact hlam_q k
      rw [hlhs_eq, integral_const_mul,
        integral_finset_sum_planar Finset.univ (fun ε _ ↦ (hg_int ε).1)] at hint_mono
      have hrhs_le : ((2 : ℝ) ^ F.card)⁻¹ *
          ∑ ε : F → Bool, ∫ z : ℂ, ‖Complex.fockWeightedAlpha α (g ε) z‖ ^ q ∂μ ≤
          (C * C_p) ^ q * S ^ (q / p) := by
        calc ((2 : ℝ) ^ F.card)⁻¹ *
                ∑ ε : F → Bool, ∫ z : ℂ, ‖Complex.fockWeightedAlpha α (g ε) z‖ ^ q ∂μ
            ≤ ((2 : ℝ) ^ F.card)⁻¹ * ∑ _ : F → Bool, (C * C_p) ^ q * S ^ (q / p) :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun ε _ ↦ (hg_int ε).2) (by positivity)
          _ = (C * C_p) ^ q * S ^ (q / p) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                  Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
                field_simp [pow_ne_zero F.card (two_ne_zero : (2 : ℝ) ≠ 0)]
      exact hint_mono.trans hrhs_le
    rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
    · change S ≤ ((C * C_p) ^ q / κ) ^ s'
      rw [← hS0]; positivity
    · have hpow_split : S = S ^ (1 / s') * S ^ (q / p) := by
        conv_lhs => rw [← Real.rpow_one S]
        rw [← Real.rpow_add hS_pos]
        congr 1; dsimp [s']; field_simp [hp.ne', hpq_pos.ne']; ring
      have hSq_pos : 0 < S ^ (q / p) := Real.rpow_pos_of_pos hS_pos _
      have hle_mul : S ^ (1 / s') * S ^ (q / p) ≤ ((C * C_p) ^ q / κ) * S ^ (q / p) := by
        rw [← hpow_split]
        calc S = κ⁻¹ * (κ * S) := by field_simp [hκ.ne']
          _ ≤ κ⁻¹ * ((C * C_p) ^ q * S ^ (q / p)) :=
              mul_le_mul_of_nonneg_left hrad_int (by positivity)
          _ = ((C * C_p) ^ q / κ) * S ^ (q / p) := by ring
      have hS_inv : S ^ (1 / s') ≤ (C * C_p) ^ q / κ :=
        le_of_mul_le_mul_right hle_mul hSq_pos
      calc S = (S ^ (1 / s')) ^ s' := by
            rw [← Real.rpow_mul hS_nn, one_div_mul_cancel hs'_pos.ne', Real.rpow_one]
        _ ≤ ((C * C_p) ^ q / κ) ^ s' :=
            Real.rpow_le_rpow (Real.rpow_nonneg hS_nn _) hS_inv hs'_pos.le
  have h5_to_2 : ((∀ k : ℕ, μ (ball (a k) r) < ∞) ∧
      Memℓp (fun k : ℕ ↦ (μ (ball (a k) r)).toReal) (ENNReal.ofReal s')) →
      IsPQVanishingFockCarlesonMeasure α μ (ENNReal.ofReal p) (ENNReal.ofReal q) := by
    classical
    rintro ⟨hball_fin, hℓ⟩
    have hs'_to : (ENNReal.ofReal s').toReal = s' := ENNReal.toReal_ofReal hs'_pos.le
    rw [memℓp_gen_iff (by rw [hs'_to]; exact hs'_pos), hs'_to] at hℓ
    let c : ℕ → ℝ := fun k ↦ (μ (ball (a k) r)).toReal
    have hc_nn : ∀ k : ℕ, 0 ≤ c k := fun _ ↦ ENNReal.toReal_nonneg
    have hsumm_c : Summable (fun k : ℕ ↦ c k ^ s') :=
      hℓ.congr fun k ↦ by rw [Real.norm_of_nonneg (hc_nn k)]
    have htail_c : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, c (k + N) ^ s') atTop (𝓝 0) := by
      have hpart : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, c k ^ s') atTop
          (𝓝 (∑' k : ℕ, c k ^ s')) := hsumm_c.hasSum.tendsto_sum_nat
      have hdiff : Tendsto (fun N : ℕ ↦ (∑' k : ℕ, c k ^ s') - ∑ k ∈ Finset.range N, c k ^ s')
          atTop (𝓝 0) := by
        simpa [sub_self] using (tendsto_const_nhds (x := ∑' k : ℕ, c k ^ s')).sub hpart
      refine hdiff.congr fun N ↦ ?_
      linarith [hsumm_c.sum_add_tsum_nat_add N]
    rw [isPQVanishingFockCarlesonMeasure_iff]
    intro f hf
    rcases hf with ⟨hf_mem, ⟨M, hM⟩, hf_loc⟩
    let M₁ : ℝ := max M 0
    have hM₁ : 0 ≤ M₁ := le_max_right M 0
    let m₂ : ℕ := ⌊((2 * r + r / 2) / (r / 2)) ^ 2⌋₊
    let B_u : ℝ := ((m₂ : ℝ) * (2 * π / (p * α)) * M₁ ^ p) ^ (1 / s)
    have hBu_nn : 0 ≤ B_u := by positivity
    let C_sub : ℝ := (1 / π) * Real.exp (p * α * r ^ 2 / 2) / r ^ 2
    have hCsub_pos : 0 < C_sub := by have := ha.pos; positivity
    let u : ℕ → ℕ → ℝ := fun n k ↦
      ∫ w in ball (a k) (2 * r), ‖Complex.fockWeightedAlpha α (f n) w‖ ^ p
    have hu_nn : ∀ n k : ℕ, 0 ≤ u n k := fun n k ↦
      setIntegral_nonneg measurableSet_ball fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hu_sum : ∀ n : ℕ, Summable (u n) ∧
        (∑' k : ℕ, u n k) ≤ (m₂ : ℝ) * (2 * π / (p * α)) * M₁ ^ p := fun n ↦ by
      have hm_n : AEStronglyMeasurable (Complex.fockWeightedAlpha α (f n)) volume := by
        have hc := (hf_mem n).1.continuous
        have hcont : Continuous (Complex.fockWeightedAlpha α (f n)) := by
          change Continuous fun w : ℂ ↦ f n w * (Complex.fockWeightAlpha α w : ℂ); fun_prop
        exact hcont.aestronglyMeasurable
      have hint_n : Integrable (fun w : ℂ ↦ ‖Complex.fockWeightedAlpha α (f n) w‖ ^ p) volume := by
        have h1 := (integrable_norm_rpow_iff hm_n
          (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mpr (hf_mem n).2
        rwa [ENNReal.toReal_ofReal hp.le] at h1
      have hnorm_val : (∫ w : ℂ, ‖Complex.fockWeightedAlpha α (f n) w‖ ^ p) ≤
          (2 * π / (p * α)) * M₁ ^ p := by
        have hl : (∫⁻ w : ℂ, ‖Complex.fockWeightedAlpha α (f n) w‖ₑ ^ p) =
            ∫⁻ w : ℂ, ENNReal.ofReal (‖Complex.fockWeightedAlpha α (f n) w‖ ^ p) :=
          lintegral_congr fun w ↦ by
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
        have hfn : Complex.fockAlphaNorm α (ENNReal.ofReal p) (f n) =
            ((p * α / (2 * π)) *
              ∫ w : ℂ, ‖Complex.fockWeightedAlpha α (f n) w‖ ^ p) ^ (1 / p) := by
          change (Complex.fockAlphaENorm α (ENNReal.ofReal p) (f n)).toReal = _
          rw [Complex.fockAlphaENorm_of_ne_top α ENNReal.ofReal_ne_top,
            ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le,
            ENNReal.toReal_ofReal (by positivity),
            eLpNorm_eq_lintegral_rpow_enorm_pos hm_n hp, ← ENNReal.toReal_rpow, hl,
            integral_eq_lintegral_of_nonneg_ae
              (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              hint_n.aestronglyMeasurable,
            ← Real.mul_rpow (by positivity) ENNReal.toReal_nonneg]
        have hpow : (p * α / (2 * π)) *
            ∫ w : ℂ, ‖Complex.fockWeightedAlpha α (f n) w‖ ^ p =
            Complex.fockAlphaNorm α (ENNReal.ofReal p) (f n) ^ p := by
          rw [hfn, ← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one]
        have hM_le : Complex.fockAlphaNorm α (ENNReal.ofReal p) (f n) ^ p ≤ M₁ ^ p :=
          Real.rpow_le_rpow (Complex.fockAlphaNorm_nonneg _ _ _)
            ((hM n).trans (le_max_left M 0)) hp.le
        calc (∫ w : ℂ, ‖Complex.fockWeightedAlpha α (f n) w‖ ^ p)
            = (2 * π / (p * α)) * ((p * α / (2 * π)) *
                ∫ w : ℂ, ‖Complex.fockWeightedAlpha α (f n) w‖ ^ p) := by
                field_simp [hp.ne', hα.ne', Real.pi_pos.ne']
          _ ≤ (2 * π / (p * α)) * M₁ ^ p :=
                mul_le_mul_of_nonneg_left (hpow ▸ hM_le) (by positivity)
      have hfin_bound : ∀ t_set : Finset ℕ,
          (∑ k ∈ t_set, u n k) ≤ (m₂ : ℝ) * (2 * π / (p * α)) * M₁ ^ p := fun t_set ↦ by
        have hind_int : ∀ k ∈ t_set, Integrable ((ball (a k) (2 * r)).indicator
            (fun w : ℂ ↦ ‖Complex.fockWeightedAlpha α (f n) w‖ ^ p)) volume :=
          fun k _ ↦ hint_n.indicator measurableSet_ball
        have hsum_eq : (∑ k ∈ t_set, u n k) = ∫ w : ℂ, ∑ k ∈ t_set,
            (ball (a k) (2 * r)).indicator
              (fun w : ℂ ↦ ‖Complex.fockWeightedAlpha α (f n) w‖ ^ p) w := by
          rw [integral_finset_sum_planar t_set hind_int]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          exact (integral_indicator measurableSet_ball).symm
        have hpt_le : ∀ w : ℂ, (∑ k ∈ t_set, (ball (a k) (2 * r)).indicator
            (fun z : ℂ ↦ ‖Complex.fockWeightedAlpha α (f n) z‖ ^ p) w) ≤
            (m₂ : ℝ) * ‖Complex.fockWeightedAlpha α (f n) w‖ ^ p := fun w ↦ by
          have hfin_w := ha.finite_mem_ball (2 * r) w
          let S_w : Finset ℕ := t_set.filter fun k ↦ w ∈ ball (a k) (2 * r)
          have hS_card : S_w.card ≤ m₂ := by
            have hsub : S_w ⊆ hfin_w.toFinset := fun k hk ↦
              hfin_w.mem_toFinset.mpr (Finset.mem_filter.mp hk).2
            exact (Finset.card_le_card hsub).trans
              (by rw [← Set.ncard_eq_toFinset_card _ hfin_w]
                  exact ha.ncard_mem_ball_le (mul_pos two_pos ha.pos) w)
          calc (∑ k ∈ t_set, (ball (a k) (2 * r)).indicator
                  (fun z : ℂ ↦ ‖Complex.fockWeightedAlpha α (f n) z‖ ^ p) w)
              = ∑ _ ∈ S_w, ‖Complex.fockWeightedAlpha α (f n) w‖ ^ p := by
                  dsimp only [S_w]
                  rw [Finset.sum_filter]
                  refine Finset.sum_congr rfl fun k _ ↦ ?_
                  by_cases hwk : w ∈ ball (a k) (2 * r) <;> simp [hwk]
            _ = (S_w.card : ℝ) * ‖Complex.fockWeightedAlpha α (f n) w‖ ^ p := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (m₂ : ℝ) * ‖Complex.fockWeightedAlpha α (f n) w‖ ^ p := by
                  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS_card)
                    (Real.rpow_nonneg (norm_nonneg _) _)
        calc (∑ k ∈ t_set, u n k)
            ≤ ∫ w : ℂ, (m₂ : ℝ) * ‖Complex.fockWeightedAlpha α (f n) w‖ ^ p := by
                rw [hsum_eq]
                exact integral_mono (integrable_finset_sum_planar t_set hind_int)
                  (hint_n.const_mul _) hpt_le
          _ = (m₂ : ℝ) * ∫ w : ℂ, ‖Complex.fockWeightedAlpha α (f n) w‖ ^ p :=
                integral_const_mul _ _
          _ ≤ (m₂ : ℝ) * ((2 * π / (p * α)) * M₁ ^ p) :=
                mul_le_mul_of_nonneg_left hnorm_val (Nat.cast_nonneg _)
          _ = (m₂ : ℝ) * (2 * π / (p * α)) * M₁ ^ p := by ring
      have hsumm := summable_of_sum_le (fun k ↦ hu_nn n k) hfin_bound
      exact ⟨hsumm, hsumm.tsum_le_of_sum_le hfin_bound⟩
    have hu_lim : ∀ k : ℕ, Tendsto (fun n : ℕ ↦ u n k) atTop (𝓝 0) := fun k ↦ by
      have hunif := (tendstoLocallyUniformly_iff_forall_isCompact.mp hf_loc)
        (closedBall (a k) (2 * r)) (isCompact_closedBall (a k) (2 * r))
      rw [Metric.tendstoUniformlyOn_iff] at hunif
      rw [Metric.tendsto_nhds]; intro ε hε
      let V : ℝ := (volume (ball (a k) (2 * r))).toReal + 1
      have hV_pos : 0 < V := by positivity
      let η : ℝ := (ε / V) ^ (1 / p)
      have hη_pos : 0 < η := by positivity
      filter_upwards [hunif η hη_pos] with n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu_nn n k)]
      have hcont : Continuous (fun w : ℂ ↦ ‖Complex.fockWeightedAlpha α (f n) w‖ ^ p) := by
        have hc := (hf_mem n).1.continuous
        have hcw : Continuous (Complex.fockWeightedAlpha α (f n)) := by
          change Continuous fun w : ℂ ↦ f n w * (Complex.fockWeightAlpha α w : ℂ); fun_prop
        exact hcw.norm.rpow_const fun _ ↦ Or.inr hp.le
      have hball_lt : (volume (ball (a k) (2 * r))) < ∞ := measure_ball_lt_top
      have hmono : u n k ≤ ∫ _ in ball (a k) (2 * r), ε / V := setIntegral_mono_on
        ((hcont.continuousOn.integrableOn_compact (isCompact_closedBall (a k) (2 * r))).mono_set
          ball_subset_closedBall)
        (integrableOn_const (hs := hball_lt.ne)) measurableSet_ball fun w hw ↦ by
          have hw_le : ‖Complex.fockWeightedAlpha α (f n) w‖ ≤ η := by
            rw [Complex.norm_fockWeightedAlpha_apply]
            have hfn_lt : ‖f n w‖ < η := by
              simpa [dist_zero_left] using hn w (ball_subset_closedBall hw)
            calc ‖f n w‖ * Complex.fockWeightAlpha α w
                ≤ ‖f n w‖ * 1 := mul_le_mul_of_nonneg_left
                    (Complex.fockWeightAlpha_le_one hα.le w) (norm_nonneg _)
              _ ≤ η := by linarith
          have hpow : ‖Complex.fockWeightedAlpha α (f n) w‖ ^ p ≤ η ^ p :=
            Real.rpow_le_rpow (norm_nonneg _) hw_le hp.le
          have hηp : η ^ p = ε / V := by
            dsimp only [η]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne',
              Real.rpow_one]
          exact hpow.trans_eq hηp
      calc u n k ≤ ∫ _ in ball (a k) (2 * r), ε / V := hmono
        _ = (volume (ball (a k) (2 * r))).toReal * (ε / V) := by
              simp [Measure.real, smul_eq_mul]
        _ < V * (ε / V) := by
              refine mul_lt_mul_of_pos_right ?_ (by positivity)
              dsimp only [V]; linarith
        _ = ε := by field_simp [hV_pos.ne']
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    let ε₁ : ℝ := if ε = ∞ then 1 else min 1 (ε.toReal / 2)
    have hε₁_pos : 0 < ε₁ := by
      dsimp only [ε₁]; split_ifs with hinf
      · exact zero_lt_one
      · have : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hinf; positivity
    have hε₁_lt : ENNReal.ofReal ε₁ < ε := by
      dsimp only [ε₁]; split_ifs with hinf
      · rw [hinf]; exact ENNReal.ofReal_lt_top
      · have hpos_tr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hinf
        calc ENNReal.ofReal (min 1 (ε.toReal / 2))
            ≤ ENNReal.ofReal (ε.toReal / 2) := ENNReal.ofReal_le_ofReal (min_le_right _ _)
          _ < ENNReal.ofReal ε.toReal :=
              (ENNReal.ofReal_lt_ofReal_iff hpos_tr).mpr (by linarith)
          _ = ε := ENNReal.ofReal_toReal hinf
    let η : ℝ := ε₁ ^ q / (C_sub ^ (q / p) + 1)
    have hη_pos : 0 < η := by positivity
    have htail_val : Tendsto (fun N : ℕ ↦ (∑' k : ℕ, c (k + N) ^ s') ^ (1 / s') * B_u)
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun N : ℕ ↦ (∑' k : ℕ, c (k + N) ^ s') ^ (1 / s')) atTop (𝓝 0) := by
        have ht0 :=
          ((Real.continuous_rpow_const (by positivity : 0 ≤ 1 / s')).tendsto 0).comp htail_c
        rw [Real.zero_rpow (by positivity : (1 / s') ≠ 0)] at ht0
        exact ht0
      simpa using h0.mul_const B_u
    obtain ⟨N, hN_tail⟩ :=
      ((Metric.tendsto_nhds.mp htail_val) (η / 2) (half_pos hη_pos)).exists
    have hN_tail_le : (∑' k : ℕ, c (k + N) ^ s') ^ (1 / s') * B_u < η / 2 := by
      have hnn : 0 ≤ (∑' k : ℕ, c (k + N) ^ s') ^ (1 / s') * B_u := by
        exact mul_nonneg (Real.rpow_nonneg (tsum_nonneg fun _ ↦ by positivity) _) hBu_nn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hN_tail
      exact hN_tail
    have hhead_lim : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range N, c k * (u n k) ^ (q / p))
        atTop (𝓝 0) := by
      have hterm : ∀ k ∈ Finset.range N,
          Tendsto (fun n : ℕ ↦ c k * (u n k) ^ (q / p)) atTop (𝓝 0) := fun k _ ↦ by
        have hp_lim : Tendsto (fun n : ℕ ↦ (u n k) ^ (q / p)) atTop (𝓝 0) := by
          have ht0 :=
            ((Real.continuous_rpow_const (by positivity : 0 ≤ q / p)).tendsto 0).comp (hu_lim k)
          rw [Real.zero_rpow (by positivity : (q / p) ≠ 0)] at ht0
          exact ht0
        simpa using hp_lim.const_mul (c k)
      simpa using tendsto_finsetSum (Finset.range N) hterm
    filter_upwards [(Metric.tendsto_nhds.mp hhead_lim) (η / 2) (half_pos hη_pos)] with n hn_head
    have hn_head_lt : (∑ k ∈ Finset.range N, c k * (u n k) ^ (q / p)) < η / 2 := by
      have hnn : 0 ≤ ∑ k ∈ Finset.range N, c k * (u n k) ^ (q / p) :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc_nn k) (Real.rpow_nonneg (hu_nn n k) _)
      simpa [Real.dist_eq, abs_of_nonneg hnn] using hn_head
    have hsumm_c_tail : Summable (fun k : ℕ ↦ c (k + N) ^ s') :=
      hsumm_c.comp_injective (add_left_injective N)
    have hsumm_u_tail : Summable (fun k : ℕ ↦ ((u n (k + N)) ^ (q / p)) ^ s) := by
      have heq : (fun k : ℕ ↦ ((u n (k + N)) ^ (q / p)) ^ s) = fun k : ℕ ↦ u n (k + N) := by
        ext k; dsimp only [s]; rw [← Real.rpow_mul (hu_nn n _)]
        have hqp_eq : (q / p) * (p / q) = 1 := by field_simp [hp.ne', hq.ne']
        rw [hqp_eq, Real.rpow_one]
      rw [heq]
      exact (hu_sum n).1.comp_injective (add_left_injective N)
    have hhold_all := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg hconj hc_nn
      (fun k ↦ Real.rpow_nonneg (hu_nn n k) _) hsumm_c
      (by
        have heq : (fun k : ℕ ↦ ((u n k) ^ (q / p)) ^ s) = fun k : ℕ ↦ u n k := by
          ext k; dsimp only [s]; rw [← Real.rpow_mul (hu_nn n k)]
          have hqp_eq : (q / p) * (p / q) = 1 := by field_simp [hp.ne', hq.ne']
          rw [hqp_eq, Real.rpow_one]
        rw [heq]; exact (hu_sum n).1)
    have hhold_tail := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg hconj
      (fun k ↦ hc_nn (k + N)) (fun k ↦ Real.rpow_nonneg (hu_nn n (k + N)) _)
      hsumm_c_tail hsumm_u_tail
    have htsum_u_tail_le : (∑' k : ℕ, ((u n (k + N)) ^ (q / p)) ^ s) ^ (1 / s) ≤ B_u := by
      have heq : (fun k : ℕ ↦ ((u n (k + N)) ^ (q / p)) ^ s) = fun k : ℕ ↦ u n (k + N) := by
        ext k; dsimp only [s]; rw [← Real.rpow_mul (hu_nn n _)]
        have hqp_eq : (q / p) * (p / q) = 1 := by field_simp [hp.ne', hq.ne']
        rw [hqp_eq, Real.rpow_one]
      rw [heq]
      have hle_all : (∑' k : ℕ, u n (k + N)) ≤ ∑' k : ℕ, u n k := by
        rw [← (hu_sum n).1.sum_add_tsum_nat_add N]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun k _ ↦ hu_nn n k)
      exact Real.rpow_le_rpow (tsum_nonneg fun _ ↦ hu_nn n _) (hle_all.trans (hu_sum n).2)
        (by positivity)
    have htail_lt : (∑' k : ℕ, c (k + N) * (u n (k + N)) ^ (q / p)) < η / 2 := by
      calc (∑' k : ℕ, c (k + N) * (u n (k + N)) ^ (q / p))
          ≤ (∑' k : ℕ, c (k + N) ^ s') ^ (1 / s') *
              (∑' k : ℕ, ((u n (k + N)) ^ (q / p)) ^ s) ^ (1 / s) := hhold_tail
        _ ≤ (∑' k : ℕ, c (k + N) ^ s') ^ (1 / s') * B_u :=
              mul_le_mul_of_nonneg_left htsum_u_tail_le
                (Real.rpow_nonneg (tsum_nonneg fun _ ↦ by positivity) _)
        _ < η / 2 := hN_tail_le
    have hsum_all_lt : (∑' k : ℕ, c k * (u n k) ^ (q / p)) < η := by
      rw [← hhold_all.1.sum_add_tsum_nat_add N]
      exact (add_lt_add hn_head_lt htail_lt).trans_eq (add_halves η)
    have hm_n : AEStronglyMeasurable (Complex.fockWeightedAlpha α (f n)) μ := by
      have hc := (hf_mem n).1.continuous
      have hcw : Continuous (Complex.fockWeightedAlpha α (f n)) := by
        change Continuous fun w : ℂ ↦ f n w * (Complex.fockWeightAlpha α w : ℂ); fun_prop
      exact hcw.aestronglyMeasurable
    have hpt_ball : ∀ (k : ℕ) (z : ℂ), z ∈ ball (a k) r →
        ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q ≤
          ENNReal.ofReal C_sub ^ (q / p) * ENNReal.ofReal ((u n k) ^ (q / p)) := by
      intro k z hz
      have hsub := submean_norm_apply_mul_exp_rpow_le hα hp ha.pos le_rfl (hf_mem n).1 z
      have hball_sub : ball z r ⊆ ball (a k) (2 * r) := fun w hw ↦ by
        rw [mem_ball, dist_eq_norm] at hz hw ⊢
        calc ‖w - a k‖ = ‖(w - z) + (z - a k)‖ := by ring_nf
          _ ≤ ‖w - z‖ + ‖z - a k‖ := norm_add_le _ _
          _ < r + r := add_lt_add hw hz
          _ = 2 * r := by ring
      have hcont_fn : Continuous (fun w : ℂ ↦ ‖Complex.fockWeightedAlpha α (f n) w‖ ^ p) := by
        have hc := (hf_mem n).1.continuous
        have hcw : Continuous (Complex.fockWeightedAlpha α (f n)) := by
          change Continuous fun w : ℂ ↦ f n w * (Complex.fockWeightAlpha α w : ℂ); fun_prop
        exact hcw.norm.rpow_const fun _ ↦ Or.inr hp.le
      have hint_sub : (∫ w in ball z r, ‖f n w * (Complex.fockWeightAlpha α w : ℂ)‖ ^ p) ≤
          u n k := setIntegral_mono_set
        ((hcont_fn.continuousOn.integrableOn_compact
          (isCompact_closedBall (a k) (2 * r))).mono_set ball_subset_closedBall)
        (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hball_sub.eventuallySubset
      have hp_bound : ‖Complex.fockWeightedAlpha α (f n) z‖ ^ p ≤ C_sub * u n k := by
        calc ‖Complex.fockWeightedAlpha α (f n) z‖ ^ p
            ≤ C_sub * ∫ w in ball z r,
                ‖f n w * (Complex.fockWeightAlpha α w : ℂ)‖ ^ p := hsub
          _ ≤ C_sub * u n k := mul_le_mul_of_nonneg_left hint_sub hCsub_pos.le
      have hq_bound : ‖Complex.fockWeightedAlpha α (f n) z‖ ^ q ≤
          (C_sub * u n k) ^ (q / p) := by
        calc ‖Complex.fockWeightedAlpha α (f n) z‖ ^ q
            = (‖Complex.fockWeightedAlpha α (f n) z‖ ^ p) ^ (q / p) := by
                rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ q hp.ne']
          _ ≤ (C_sub * u n k) ^ (q / p) :=
                Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hp_bound (by positivity)
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le,
        ENNReal.ofReal_rpow_of_nonneg hCsub_pos.le (by positivity),
        ← ENNReal.ofReal_mul (by positivity),
        ← Real.mul_rpow hCsub_pos.le (hu_nn n k)]
      exact ENNReal.ofReal_le_ofReal hq_bound
    have hint_mu : (∫⁻ z : ℂ, ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q ∂μ) < ε ^ q := by
      calc (∫⁻ z : ℂ, ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q ∂μ)
          = ∫⁻ z in (⋃ k : ℕ, ball (a k) r),
              ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q ∂μ := by
              rw [ha.iUnion_ball_eq_univ, Measure.restrict_univ]
        _ ≤ ∑' k : ℕ, ∫⁻ z in ball (a k) r,
              ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q ∂μ := lintegral_iUnion_le _ _
        _ ≤ ∑' k : ℕ, (ENNReal.ofReal C_sub ^ (q / p) * ENNReal.ofReal ((u n k) ^ (q / p))) *
              μ (ball (a k) r) := by
              refine tsum_le_tsum fun k ↦ ?_
              calc (∫⁻ z in ball (a k) r, ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q ∂μ)
                  ≤ ∫⁻ _ in ball (a k) r,
                      ENNReal.ofReal C_sub ^ (q / p) * ENNReal.ofReal ((u n k) ^ (q / p)) ∂μ :=
                      setLIntegral_mono' measurableSet_ball (hpt_ball k)
                _ = (ENNReal.ofReal C_sub ^ (q / p) * ENNReal.ofReal ((u n k) ^ (q / p))) *
                      μ (ball (a k) r) := setLIntegral_const _ _
        _ = ENNReal.ofReal (C_sub ^ (q / p)) *
              ∑' k : ℕ, ENNReal.ofReal (c k * (u n k) ^ (q / p)) := by
              rw [← ENNReal.tsum_mul_left,
                ENNReal.ofReal_rpow_of_nonneg hCsub_pos.le (by positivity)]
              refine tsum_congr fun k ↦ ?_
              rw [← ENNReal.ofReal_toReal (hball_fin k).ne, mul_assoc,
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1; congr 1; dsimp only [c]; ring
        _ = ENNReal.ofReal (C_sub ^ (q / p)) *
              ENNReal.ofReal (∑' k : ℕ, c k * (u n k) ^ (q / p)) := by
              rw [ENNReal.ofReal_tsum_of_nonneg
                (fun k ↦ mul_nonneg (hc_nn k) (Real.rpow_nonneg (hu_nn n k) _)) hhold_all.1]
        _ ≤ ENNReal.ofReal (C_sub ^ (q / p) * η) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              exact ENNReal.ofReal_le_ofReal
                (mul_le_mul_of_nonneg_left hsum_all_lt.le (by positivity))
        _ < ENNReal.ofReal (ε₁ ^ q) := by
              refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
              dsimp only [η]
              rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < C_sub ^ (q / p) + 1)]
              nlinarith [show 0 < ε₁ ^ q by positivity]
        _ < ε ^ q := by
              rw [← ENNReal.ofReal_rpow_of_nonneg hε₁_pos.le hq.le]
              exact ENNReal.rpow_lt_rpow hε₁_lt hq
    rw [weightedFockENorm_apply, Complex.weightedFockLpENorm_def,
      eLpNorm_eq_lintegral_rpow_enorm_pos hm_n hq]
    exact (calc ((∫⁻ z : ℂ, ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q ∂μ) ^ (1 / q))
        < (ε ^ q) ^ (1 / q) := ENNReal.rpow_lt_rpow hint_mu (by positivity)
      _ = ε := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]).le
  dsimp only [s'] at h35
  tfae_have 2 → 1 := isFockCarlesonMeasure_of_isPQVanishing hα (ENNReal.ofReal_pos.mpr hp).ne'
  tfae_have 1 → 5 := h1_to_5
  tfae_have 5 → 2 := h5_to_2
  tfae_have 3 ↔ 4 := h35.out 1 2
  tfae_have 4 ↔ 5 := h35.out 2 3
  tfae_finish

end Papers.arxiv_2502_09983
