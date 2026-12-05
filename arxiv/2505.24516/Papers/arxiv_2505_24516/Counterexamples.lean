/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo M. de Carvalho-Neto, Cícero L.
   Frota, Pedro G. P. Torelli, "A General Version of Carathéodory's Existence and Uniqueness
   Theorem", arXiv:2505.24516 (v1), https://arxiv.org/abs/2505.24516v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_24516.ClassicalCaratheodory
public import Papers.arxiv_2505_24516.VolterraFormulation

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fractional and Classical Non-Uniqueness Counterexamples

Proves under standard Lean axioms universal and concrete counterexamples to the unamended
fractional uniqueness claim in Theorem `\ref{202504011725}` when the Lipschitz weight is only
assumed to lie in $L^1(0, T)$, together with the Section 1 classical Carathéodory non-uniqueness
example (both the discontinuity at $t = 1 / 2$ of the printed formula and the repaired continuous
piecewise trajectory) from `arXiv:2505.24516v1`.

## Main declarations

- `Papers.arxiv_2505_24516.exists_isLpCaratheodory_multiple_fractionalCauchySolutions`,
  `Papers.arxiv_2505_24516.not_forall_existsUnique_fractionalCauchySolution_literal`: universal
  and concrete counterexamples showing that $L^p$-Carathéodory regularity with an $L^1$ Lipschitz
  weight does not imply uniqueness whenever some order satisfies $\alpha_{j_0} < 1$.
- `Papers.arxiv_2505_24516.sec1LiteralCandidate`,
  `Papers.arxiv_2505_24516.not_continuousOn_sec1LiteralCandidate`,
  `Papers.arxiv_2505_24516.not_absolutelyContinuousOnInterval_sec1LiteralCandidate`:
  discontinuity and failure of absolute continuity of the printed Section 1 candidate.
- `Papers.arxiv_2505_24516.sec1VectorField`, `Papers.arxiv_2505_24516.sec1RepairedSol`,
  `Papers.arxiv_2505_24516.sec1VectorField_isCaratheodory_and_multiple_solutions`: the Section 1
  Carathéodory vector field and two distinct classical Carathéodory solutions from $\xi = 0$.

## Source correspondence

- `Fract_Carath10.tex` (`arXiv:2505.24516v1`):
  - Section 1 non-uniqueness example (L125–134): `sec1LiteralCandidate`,
    `not_continuousOn_sec1LiteralCandidate`,
    `not_absolutelyContinuousOnInterval_sec1LiteralCandidate`, `sec1VectorField`,
    `sec1RepairedSol`, `sec1VectorField_isCaratheodory_and_multiple_solutions`.
  - Section 3 Theorem `\ref{202504011725}` (L463–465):
    `exists_isLpCaratheodory_multiple_fractionalCauchySolutions`,
    `not_forall_existsUnique_fractionalCauchySolution_literal`.

## Formalization Notes

See `README.md#formalization-notes` for Theorem `\ref{202504011725}` and the Section 1
non-uniqueness example.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2505_24516

/-! ### Non-Uniqueness Counterexamples Under an $L^1$ Lipschitz Weight -/

section FractionalNonUniqueness

private noncomputable def singleCLM {n : ℕ} (j₀ : Fin n) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single j₀ 1)

private lemma singleCLM_apply {n : ℕ} (j₀ : Fin n) (r : ℝ) :
    singleCLM j₀ r = EuclideanSpace.single j₀ r := by
  ext k
  simp only [singleCLM, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
    PiLp.smul_apply, smul_eq_mul, PiLp.ofLp_single]
  by_cases h : k = j₀ <;> simp [h]

private lemma abs_clamp_sub_le (u v : ℝ) :
    |min 1 (max 0 u) - min 1 (max 0 v)| ≤ |u - v| := by
  have hmax : |max 0 u - max 0 v| ≤ |u - v| := by
    rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
    · rw [max_eq_right hu, max_eq_right hv]
    · rw [max_eq_right hu, max_eq_left hv, sub_zero, abs_of_nonneg hu, abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left hu, max_eq_right hv, zero_sub, abs_neg, abs_of_nonneg hv,
        abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left hu, max_eq_left hv, sub_self, abs_zero]; exact abs_nonneg _
  have hmin : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := fun a b ↦ by
    rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb
    · rw [min_eq_right ha, min_eq_right hb]
    · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
  exact (hmin _ _).trans hmax

private lemma clamp_mem_Icc (u : ℝ) : min 1 (max 0 u) ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left 0 u), min_le_left 1 _⟩

/-- Universal non-uniqueness counterexample when the Lipschitz weight is only required to lie in
`L^1(0, T)`: for every `n : ℕ`, `T > 0`, orders `α : Fin n → ℝ` in `(0, 1]` with `1 / α j < p` for
all `j`, every index `j₀ : Fin n` with `α j₀ < 1`, and every initial state `ξ ∈ ℝ^n`, there exist
an `L^p`-Carathéodory vector field `f` and two solutions `φ₁, φ₂` of the fractional Cauchy problem
from `ξ` satisfying `φ₁ T ≠ φ₂ T` and `¬ EqOn φ₂ φ₁ (Icc 0 T)`. -/
theorem exists_isLpCaratheodory_multiple_fractionalCauchySolutions {n : ℕ} {T p : ℝ}
    {α : Fin n → ℝ} (hT : 0 < T) (hα : ∀ j, α j ∈ Ioc 0 1) (hp : ∀ j, 1 / α j < p)
    {j₀ : Fin n} (hj₀ : α j₀ < 1) (ξ : EuclideanSpace ℝ (Fin n)) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n),
      IsLpCaratheodory (ENNReal.ofReal p) T f ∧
      ∃ φ₁ φ₂ : ℝ → EuclideanSpace ℝ (Fin n),
        IsFractionalCauchySolution T α (ENNReal.ofReal p) f ξ φ₁ ∧
        IsFractionalCauchySolution T α (ENNReal.ofReal p) f ξ φ₂ ∧
        φ₁ T ≠ φ₂ T ∧ ¬ EqOn φ₂ φ₁ (Icc 0 T) := by
  let ρ : ℝ := α j₀
  have hρ0 : 0 < ρ := (hα j₀).1
  have hρ1 : ρ < 1 := hj₀
  let c : ℝ := Real.Gamma (ρ + 1)
  have hc_pos : 0 < c := Real.Gamma_pos_of_pos (by linarith)
  let g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun x t ↦ if 0 < t then c * min 1 (max 0 ((x j₀ - ξ j₀) / t ^ ρ)) else 0
  let f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) :=
    fun x t ↦ EuclideanSpace.single j₀ (g x t)
  have hcar : IsCaratheodory T f := by
    rw [isCaratheodory_iff]
    refine ⟨Filter.Eventually.of_forall fun t ↦ ?_, fun x ↦ ?_⟩
    · have hg_cont : Continuous (fun x ↦ g x t) := by
        by_cases ht : 0 < t
        · simp only [g, ht, ↓reduceIte]
          exact continuous_const.mul (continuous_const.min (continuous_const.max
            ((((EuclideanSpace.proj j₀).continuous.sub continuous_const).div_const _))))
        · simp only [g, ht, ↓reduceIte]; exact continuous_const
      have hf_eq : (fun x ↦ f x t) = fun x ↦ singleCLM j₀ (g x t) :=
        funext fun x ↦ (singleCLM_apply j₀ (g x t)).symm
      rw [hf_eq]
      exact (singleCLM j₀).continuous.comp hg_cont
    · have hg_meas : Measurable (fun t ↦ g x t) :=
        Measurable.ite measurableSet_Ioi
          (measurable_const.mul (measurable_const.min (measurable_const.max
            (measurable_const.div (measurable_id.pow_const ρ)))))
          measurable_const
      have hf_eq : (fun t ↦ f x t) = fun t ↦ singleCLM j₀ (g x t) :=
        funext fun t ↦ (singleCLM_apply j₀ (g x t)).symm
      rw [hf_eq]
      exact ((singleCLM j₀).continuous.measurable.comp hg_meas).aestronglyMeasurable
  have hgr : SatisfiesGrowthLp (ENNReal.ofReal p) T f := by
    rw [satisfiesGrowthLp_iff]
    refine ⟨fun _ ↦ c, memLp_const c, 1, zero_lt_one,
      fun x ↦ Filter.Eventually.of_forall fun t ↦ ?_⟩
    have hnorm : ‖f x t‖ ≤ c := by
      rw [PiLp.norm_single, Real.norm_eq_abs]
      by_cases ht : 0 < t
      · simp only [g, ht, ↓reduceIte]
        have hcl := clamp_mem_Icc ((x j₀ - ξ j₀) / t ^ ρ)
        rw [abs_of_nonneg (mul_nonneg hc_pos.le hcl.1)]
        exact mul_le_of_le_one_right hc_pos.le hcl.2
      · simp [g, ht, hc_pos.le]
    linarith [norm_nonneg x]
  have hlip : SatisfiesLipschitzLp 1 T f := by
    rw [satisfiesLipschitzLp_iff]
    let l : ℝ → ℝ := fun t ↦ c * t ^ (-ρ)
    have hl_int : IntegrableOn l (Ioo 0 T) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul c
    refine ⟨l, memLp_one_iff_integrable.mpr hl_int, fun x y ↦ ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 : 0 < t := ht.1
    have htρ : 0 < t ^ ρ := Real.rpow_pos_of_pos ht0 ρ
    have hsub : f x t - f y t = EuclideanSpace.single j₀ (g x t - g y t) := by
      ext k; simp only [f, PiLp.sub_apply, PiLp.ofLp_single]
      by_cases hk : k = j₀ <;> simp [hk]
    rw [hsub, PiLp.norm_single, Real.norm_eq_abs]
    simp only [g, ht0, ↓reduceIte, ← mul_sub, abs_mul, abs_of_pos hc_pos]
    have hcoord : |x j₀ - y j₀| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) j₀
    calc c * |min 1 (max 0 ((x j₀ - ξ j₀) / t ^ ρ)) -
            min 1 (max 0 ((y j₀ - ξ j₀) / t ^ ρ))|
        ≤ c * |(x j₀ - ξ j₀) / t ^ ρ - (y j₀ - ξ j₀) / t ^ ρ| :=
          mul_le_mul_of_nonneg_left (abs_clamp_sub_le _ _) hc_pos.le
      _ = c * (t ^ (-ρ) * |x j₀ - y j₀|) := by
          rw [← sub_div, show x j₀ - ξ j₀ - (y j₀ - ξ j₀) = x j₀ - y j₀ by ring, abs_div,
            abs_of_pos htρ, div_eq_mul_inv, Real.rpow_neg ht0.le, mul_comm (|x j₀ - y j₀|)]
      _ ≤ l t * ‖x - y‖ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left hcoord (mul_nonneg hc_pos.le (Real.rpow_nonneg ht0.le _))
  let φ₁ : ℝ → EuclideanSpace ℝ (Fin n) := fun _ ↦ ξ
  let φ₂ : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun t ↦ ξ + EuclideanSpace.single j₀ ((max t 0) ^ ρ)
  have hsol₁ : IsFractionalCauchySolution T α (ENNReal.ofReal p) f ξ φ₁ := by
    rw [isFractionalCauchySolution_iff_continuousOn_and_volterra hT.le hα hp hcar hgr]
    refine ⟨continuousOn_const, fun t _ ↦ ?_⟩
    ext j
    have hf0 : (fun s ↦ f (φ₁ s) s j) = (0 : ℝ → ℝ) := funext fun s ↦ by
      simp only [f, φ₁, g, sub_self, zero_div, max_self, min_eq_right zero_le_one, mul_zero,
        ite_self, PiLp.ofLp_single, Pi.zero_apply]
      by_cases hj : j = j₀ <;> simp [hj]
    rw [volterraOperator_apply, hf0, riemannLiouvilleIntegral_zero, add_zero]
  have hsol₂ : IsFractionalCauchySolution T α (ENNReal.ofReal p) f ξ φ₂ := by
    rw [isFractionalCauchySolution_iff_continuousOn_and_volterra hT.le hα hp hcar hgr]
    have hφ₂_cont : ContinuousOn φ₂ (Icc 0 T) := by
      have hpow : Continuous fun t : ℝ ↦ (max t 0) ^ ρ :=
        (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hρ0.le
      have hφ₂_eq : φ₂ = fun t ↦ ξ + singleCLM j₀ ((max t 0) ^ ρ) :=
        funext fun t ↦ by dsimp [φ₂]; rw [singleCLM_apply]
      rw [hφ₂_eq]
      exact (continuous_const.add ((singleCLM j₀).continuous.comp hpow)).continuousOn
    refine ⟨hφ₂_cont, fun t ht ↦ ?_⟩
    ext j
    rw [volterraOperator_apply]
    by_cases hj : j = j₀
    · subst hj
      have hcongr : EqOn (fun s ↦ f (φ₂ s) s j) (fun _ ↦ c) (Ioo 0 t) := fun s hs ↦ by
        have hs0 : 0 < s := hs.1
        have hval : φ₂ s j - ξ j = s ^ ρ := by
          simp [φ₂, max_eq_left hs0.le]
        simp only [f, g, hs0, ↓reduceIte, PiLp.single_apply, ↓reduceIte, hval,
          div_self (Real.rpow_pos_of_pos hs0 ρ).ne', max_eq_right zero_le_one, min_self, mul_one]
      rw [riemannLiouvilleIntegral_congr hcongr, riemannLiouvilleIntegral_const hρ0 ht.1 c,
        sub_zero, smul_eq_mul, div_mul_cancel₀ _ hc_pos.ne']
      simp [φ₂, max_eq_left ht.1]
    · have hzero : EqOn (fun s ↦ f (φ₂ s) s j) (0 : ℝ → ℝ) (Ioo 0 t) := fun s _ ↦ by
        simp [f, hj]
      rw [riemannLiouvilleIntegral_congr hzero, riemannLiouvilleIntegral_zero, add_zero]
      simp [φ₂, hj]
  have hne : φ₁ T ≠ φ₂ T := by
    intro h
    have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j₀) h
    simp only [φ₁, φ₂, PiLp.add_apply, PiLp.single_apply, ↓reduceIte, max_eq_left hT.le] at hcoord
    linarith [Real.rpow_pos_of_pos hT ρ]
  refine ⟨f, (isLpCaratheodory_iff _ _ _).mpr ⟨hcar, hgr, hlip⟩, φ₁, φ₂, hsol₁, hsol₂, hne, ?_⟩
  exact fun heq ↦ hne (heq ⟨hT.le, le_rfl⟩).symm

/-- Concrete counterexample at `n = 1`, `T = 1`, `α = 1 / 2`, `p = 3`, `ξ = 0` disproving the
universal uniqueness claim for `L^p`-Carathéodory fractional Cauchy problems with an `L^1`
Lipschitz weight. -/
theorem not_forall_existsUnique_fractionalCauchySolution_literal :
    ¬ (∀ f : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1),
        IsLpCaratheodory (ENNReal.ofReal 3) 1 f →
        ∃ φ : ℝ → EuclideanSpace ℝ (Fin 1),
          IsFractionalCauchySolution 1 (fun _ ↦ (1 / 2 : ℝ)) (ENNReal.ofReal 3) f 0 φ ∧
          ∀ ψ : ℝ → EuclideanSpace ℝ (Fin 1),
            IsFractionalCauchySolution 1 (fun _ ↦ (1 / 2 : ℝ)) (ENNReal.ofReal 3) f 0 ψ →
              EqOn ψ φ (Icc 0 1)) := by
  intro hall
  obtain ⟨f, hf, φ₁, φ₂, hsol₁, hsol₂, hne, _⟩ :=
    exists_isLpCaratheodory_multiple_fractionalCauchySolutions (n := 1) (T := 1) (p := 3)
      (α := fun _ : Fin 1 ↦ (1 / 2 : ℝ)) zero_lt_one (fun _ ↦ ⟨by norm_num, by norm_num⟩)
      (fun _ ↦ by norm_num) (j₀ := 0) (by norm_num) 0
  obtain ⟨φ, _, huniq⟩ := hall f hf
  exact hne ((huniq φ₁ hsol₁ ⟨zero_le_one, le_rfl⟩).trans
    (huniq φ₂ hsol₂ ⟨zero_le_one, le_rfl⟩).symm)

end FractionalNonUniqueness

/-! ### Classical Carathéodory Non-Uniqueness Example -/

section ClassicalNonUniqueness

/-- The piecewise trajectory `t ↦ if t ≤ 1 / 2 then t ^ 2 else t ^ 2 / 4`, which jumps from
`1 / 4` to `1 / 16` at `t = 1 / 2`. -/
noncomputable def sec1LiteralCandidate (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then t ^ 2 else t ^ 2 / 4

/-- Definitional unfolding of `sec1LiteralCandidate`. -/
theorem sec1LiteralCandidate_def (t : ℝ) :
    sec1LiteralCandidate t = if t ≤ 1 / 2 then t ^ 2 else t ^ 2 / 4 := by
  rfl

/-- `sec1LiteralCandidate` is discontinuous at `t = 1 / 2`, hence not continuous on `[0, 1]`. -/
theorem not_continuousOn_sec1LiteralCandidate :
    ¬ ContinuousOn sec1LiteralCandidate (Icc (0 : ℝ) 1) := by
  intro hcont
  have h12 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmem : Icc (0 : ℝ) 1 ∈ 𝓝[>] (1 / 2 : ℝ) :=
    mem_of_superset (Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 1))
      fun _ ht ↦ ⟨by linarith [ht.1], ht.2.le⟩
  have ht1 : Tendsto sec1LiteralCandidate (𝓝[>] (1 / 2 : ℝ)) (𝓝 (sec1LiteralCandidate (1 / 2))) :=
    (hcont (1 / 2) h12).tendsto.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hmem))
  have ht2 : Tendsto sec1LiteralCandidate (𝓝[>] (1 / 2 : ℝ)) (𝓝 ((1 / 2 : ℝ) ^ 2 / 4)) := by
    have hc : Continuous (fun t : ℝ ↦ t ^ 2 / 4) := (continuous_pow 2).div_const 4
    refine (hc.continuousWithinAt (s := Ioi (1 / 2)) (x := 1 / 2)).tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : (1 / 2 : ℝ) < t)
    rw [sec1LiteralCandidate_def, ite_eq_right (not_le.mpr ht)]
  have heq : sec1LiteralCandidate (1 / 2) = (1 / 2 : ℝ) ^ 2 / 4 := tendsto_nhds_unique ht1 ht2
  norm_num [sec1LiteralCandidate_def] at heq

/-- Since `sec1LiteralCandidate` is not continuous on `[0, 1]`, it is not absolutely continuous
on `[0, 1]`. -/
theorem not_absolutelyContinuousOnInterval_sec1LiteralCandidate :
    ¬ AbsolutelyContinuousOnInterval sec1LiteralCandidate 0 1 := fun hac ↦
  not_continuousOn_sec1LiteralCandidate (by simpa [uIcc_of_le zero_le_one] using hac.continuousOn)

/-- The scalar Carathéodory vector field `f(x, t) = 2 √(max x₀ 0)` for `t ≤ 1 / 2` and
`√(max x₀ 0)` for `t > 1 / 2`, extending the `[0, 1] × [0, 1]` square-root vector field to
`EuclideanSpace ℝ (Fin 1) × ℝ`. -/
noncomputable def sec1VectorField (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦
    if t ≤ 1 / 2 then 2 * Real.sqrt (max (x 0) 0) else Real.sqrt (max (x 0) 0)

/-- Definitional unfolding of `sec1VectorField`. -/
theorem sec1VectorField_def (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    sec1VectorField x t =
      WithLp.toLp 2 fun _ ↦
        if t ≤ 1 / 2 then 2 * Real.sqrt (max (x 0) 0) else Real.sqrt (max (x 0) 0) := by
  rfl

/-- Coordinate evaluation of `sec1VectorField`. -/
@[simp, grind =]
theorem sec1VectorField_apply (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) (j : Fin 1) :
    sec1VectorField x t j =
      if t ≤ 1 / 2 then 2 * Real.sqrt (max (x 0) 0) else Real.sqrt (max (x 0) 0) := by
  rfl

/-- On nonnegative states `0 ≤ x 0`, `sec1VectorField x t j` evaluates directly to `2 * √(x 0)`
for `t ≤ 1 / 2` and `√(x 0)` for `t > 1 / 2`. -/
theorem sec1VectorField_apply_of_nonneg {x : EuclideanSpace ℝ (Fin 1)} (hx : 0 ≤ x 0)
    (t : ℝ) (j : Fin 1) :
    sec1VectorField x t j = if t ≤ 1 / 2 then 2 * Real.sqrt (x 0) else Real.sqrt (x 0) := by
  rw [sec1VectorField_apply, max_eq_left hx]

/-- Continuous piecewise trajectory pasting `t ^ 2` on `[0, 1 / 2]` with `(t + 1 / 2) ^ 2 / 4`
on `(1 / 2, 1]`, solving `u'(t) = sec1VectorField (u t) t` with `u(0) = 0`. -/
noncomputable def sec1RepairedSol (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ if t ≤ 0 then 0 else if t ≤ 1 / 2 then t ^ 2 else (t + 1 / 2) ^ 2 / 4

/-- Definitional unfolding of `sec1RepairedSol`. -/
theorem sec1RepairedSol_def (t : ℝ) :
    sec1RepairedSol t = WithLp.toLp 2 fun _ ↦
      if t ≤ 0 then 0 else if t ≤ 1 / 2 then t ^ 2 else (t + 1 / 2) ^ 2 / 4 := by
  rfl

/-- Coordinate evaluation of `sec1RepairedSol`. -/
@[simp, grind =]
theorem sec1RepairedSol_apply (t : ℝ) (j : Fin 1) :
    sec1RepairedSol t j =
      if t ≤ 0 then 0 else if t ≤ 1 / 2 then t ^ 2 else (t + 1 / 2) ^ 2 / 4 := by
  rfl

private lemma toLp_fin1_eq_singleCLM (r : ℝ) :
    (WithLp.toLp 2 fun _ : Fin 1 ↦ r) = singleCLM (0 : Fin 1) r := by
  ext j; fin_cases j; rw [singleCLM_apply]; simp

private lemma sec1RepairedSol_nonneg (t : ℝ) (j : Fin 1) : 0 ≤ sec1RepairedSol t j := by
  rw [sec1RepairedSol_apply]
  split_ifs <;> positivity

private lemma sec1RepairedSol_eq_add_intervalIntegral :
    ∀ t ∈ Icc (0 : ℝ) 1,
      sec1RepairedSol t =
        sec1RepairedSol 0 + ∫ s in (0 : ℝ)..t, sec1VectorField (sec1RepairedSol s) s := by
  let g_scal : ℝ → ℝ := fun s ↦ if s ≤ 1 / 2 then 2 * s else (s + 1 / 2) / 2
  have hcomp_eq : ∀ s ∈ Icc (0 : ℝ) 1,
      sec1VectorField (sec1RepairedSol s) s = singleCLM (0 : Fin 1) (g_scal s) := by
    intro s hs
    rw [← toLp_fin1_eq_singleCLM]
    ext j
    rw [sec1VectorField_apply_of_nonneg (sec1RepairedSol_nonneg s 0)]
    simp only [sec1RepairedSol_apply, g_scal]
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · norm_num
    · have hns0 : ¬ s ≤ 0 := not_le.mpr hs0
      by_cases h12 : s ≤ 1 / 2
      · simp only [hns0, h12, ↓reduceIte, Real.sqrt_sq hs0.le]
      · simp only [hns0, h12, ↓reduceIte]
        have hpos : 0 ≤ (s + 1 / 2) / 2 := by linarith
        rw [show (s + 1 / 2) ^ 2 / 4 = ((s + 1 / 2) / 2) ^ 2 by ring, Real.sqrt_sq hpos]
  have hg_int : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b →
      IntervalIntegrable g_scal volume a b := fun a b ha hb hab ↦ by
    have hg_meas : Measurable g_scal :=
      Measurable.ite measurableSet_Iic (measurable_const.mul measurable_id)
        ((measurable_id.add measurable_const).div_const 2)
    refine (intervalIntegrable_const (c := (4 : ℝ))).mono_fun' hg_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    rw [uIoc_of_le hab] at hs
    have hs0 : 0 ≤ s := ha.1.trans hs.1.le
    have hs1 : s ≤ 1 := hs.2.trans hb.2
    rw [Real.norm_eq_abs]
    by_cases h12 : s ≤ 1 / 2
    · simp only [g_scal, h12, ↓reduceIte, abs_of_nonneg (by linarith : 0 ≤ 2 * s)]; linarith
    · simp only [g_scal, h12, ↓reduceIte, abs_of_nonneg (by linarith : 0 ≤ (s + 1 / 2) / 2)]
      linarith
  intro t ht
  have hint_vec : IntervalIntegrable (fun s ↦ sec1VectorField (sec1RepairedSol s) s)
      volume 0 t := by
    have hclm_int : IntervalIntegrable (fun s ↦ singleCLM (0 : Fin 1) (g_scal s)) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
      exact (singleCLM (0 : Fin 1)).integrable_comp
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
          (hg_int 0 t ⟨le_rfl, zero_le_one⟩ ht ht.1))
    exact hclm_int.congr fun s hs ↦ by
      rw [uIoc_of_le ht.1] at hs
      exact (hcomp_eq s ⟨hs.1.le, hs.2.trans ht.2⟩).symm
  have hclm : (EuclideanSpace.proj (0 : Fin 1))
      (∫ s in (0 : ℝ)..t, sec1VectorField (sec1RepairedSol s) s) =
      ∫ s in (0 : ℝ)..t, g_scal s := by
    rw [← (EuclideanSpace.proj (0 : Fin 1)).intervalIntegral_comp_comm hint_vec]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    rw [hcomp_eq s ⟨hs.1, hs.2.trans ht.2⟩, singleCLM_apply]
    simp
  ext j; fin_cases j
  have h0 : sec1RepairedSol 0 0 = 0 := by simp [sec1RepairedSol_apply]
  change sec1RepairedSol t 0 = sec1RepairedSol 0 0 +
    (EuclideanSpace.proj (0 : Fin 1)) (∫ s in (0 : ℝ)..t, sec1VectorField (sec1RepairedSol s) s)
  rw [h0, zero_add, hclm, sec1RepairedSol_apply]
  by_cases ht12 : t ≤ 1 / 2
  · have hEq : EqOn g_scal (fun s ↦ 2 * s) (uIcc 0 t) := fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs
      simp only [g_scal, hs.2.trans ht12, ↓reduceIte]
    rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_const_mul,
      integral_id, zero_pow two_ne_zero, sub_zero]
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · norm_num
    · simp only [not_le.mpr ht0, ht12, ↓reduceIte]; ring
  · have h12t : 1 / 2 ≤ t := le_of_not_ge ht12
    have h12_mem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_int 0 (1 / 2) ⟨le_rfl, zero_le_one⟩ h12_mem (by norm_num))
      (hg_int (1 / 2) t h12_mem ht h12t)]
    have hI1 : (∫ s in (0 : ℝ)..(1 / 2), g_scal s) = 1 / 4 := by
      have hEq1 : EqOn g_scal (fun s ↦ 2 * s) (uIcc 0 (1 / 2)) := fun s hs ↦ by
        rw [uIcc_of_le (by norm_num)] at hs
        simp only [g_scal, hs.2, ↓reduceIte]
      rw [intervalIntegral.integral_congr hEq1, intervalIntegral.integral_const_mul, integral_id]
      norm_num
    have hI2 : (∫ s in (1 / 2 : ℝ)..t, g_scal s) = (t + 1 / 2) ^ 2 / 4 - 1 / 4 := by
      have hcongr2 : (∫ s in (1 / 2 : ℝ)..t, g_scal s) =
          ∫ s in (1 / 2 : ℝ)..t, (s + 1 / 2) / 2 := by
        rw [intervalIntegral.integral_of_le h12t, intervalIntegral.integral_of_le h12t,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          simp only [g_scal, not_le.mpr hs.1, ↓reduceIte]
      rw [hcongr2]
      have hd : ∀ s ∈ uIcc (1 / 2 : ℝ) t,
          HasDerivAt (fun r : ℝ ↦ (r + 1 / 2) ^ 2 / 4) ((s + 1 / 2) / 2) s := fun s _ ↦
        ((((hasDerivAt_id s).add_const (1 / 2)).pow 2).div_const 4).congr_deriv (by
          simp only [id_eq]; ring)
      have hint2 : IntervalIntegrable (fun s : ℝ ↦ (s + 1 / 2) / 2) volume (1 / 2) t :=
        ((continuous_id.add continuous_const).div_const 2).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint2]
      ring
    have hnt0 : ¬ t ≤ 0 := by linarith
    simp only [hnt0, ht12, ↓reduceIte, hI1, hI2]; ring

/-- The piecewise square-root Carathéodory vector field `sec1VectorField` is Carathéodory on
`[0, 1]`, satisfies the $L^1$ affine growth condition `SatisfiesGrowthLp 1 1`, and admits two
distinct classical Carathéodory solutions from `ξ = 0`, namely `sec1RepairedSol` and `0`, with
`sec1RepairedSol (1 / 2) ≠ 0` and `sec1RepairedSol 1 ≠ 0`. -/
theorem sec1VectorField_isCaratheodory_and_multiple_solutions :
    IsCaratheodory 1 sec1VectorField ∧
    SatisfiesGrowthLp 1 1 sec1VectorField ∧
    IsClassicalCaratheodorySolution 1 sec1VectorField 0 sec1RepairedSol ∧
    IsClassicalCaratheodorySolution 1 sec1VectorField 0 0 ∧
    sec1RepairedSol (1 / 2) ≠ 0 ∧ sec1RepairedSol 1 ≠ 0 := by
  have hcar : IsCaratheodory 1 sec1VectorField := by
    rw [isCaratheodory_iff]
    refine ⟨Filter.Eventually.of_forall fun t ↦ ?_, fun x ↦ ?_⟩
    · have hc_sqrt : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.sqrt (max (x 0) 0) :=
        Real.continuous_sqrt.comp ((EuclideanSpace.proj 0).continuous.max continuous_const)
      have hc : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦
          if t ≤ 1 / 2 then 2 * Real.sqrt (max (x 0) 0) else Real.sqrt (max (x 0) 0) := by
        by_cases ht : t ≤ 1 / 2 <;> simp only [ht, ↓reduceIte]
        · exact continuous_const.mul hc_sqrt
        · exact hc_sqrt
      have hrepr : (fun x ↦ sec1VectorField x t) = fun x ↦ singleCLM (0 : Fin 1)
          (if t ≤ 1 / 2 then 2 * Real.sqrt (max (x 0) 0) else Real.sqrt (max (x 0) 0)) :=
        funext fun x ↦ by rw [sec1VectorField_def, toLp_fin1_eq_singleCLM]
      rw [hrepr]
      exact (singleCLM (0 : Fin 1)).continuous.comp hc
    · have hm : Measurable fun t : ℝ ↦
          if t ≤ 1 / 2 then 2 * Real.sqrt (max (x 0) 0) else Real.sqrt (max (x 0) 0) :=
        Measurable.ite measurableSet_Iic measurable_const measurable_const
      have hrepr : (fun t ↦ sec1VectorField x t) = fun t ↦ singleCLM (0 : Fin 1)
          (if t ≤ 1 / 2 then 2 * Real.sqrt (max (x 0) 0) else Real.sqrt (max (x 0) 0)) :=
        funext fun t ↦ by rw [sec1VectorField_def, toLp_fin1_eq_singleCLM]
      rw [hrepr]
      exact ((singleCLM (0 : Fin 1)).continuous.measurable.comp hm).aestronglyMeasurable
  have hgr : SatisfiesGrowthLp 1 1 sec1VectorField := by
    rw [satisfiesGrowthLp_iff]
    refine ⟨fun _ ↦ 2, memLp_const (2 : ℝ), 2, by norm_num,
      fun x ↦ Filter.Eventually.of_forall fun t ↦ ?_⟩
    let u : ℝ := max (x 0) 0
    have hu_nn : 0 ≤ u := le_max_right (x 0) 0
    have hu_le : u ≤ |x 0| := max_le (le_abs_self (x 0)) (abs_nonneg (x 0))
    have hsqrt : Real.sqrt u ≤ |x 0| + 1 := by
      have h1 : Real.sqrt u ≤ u + 1 :=
        (Real.sqrt_le_iff).mpr ⟨by linarith, by nlinarith⟩
      linarith
    have hcoord : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
    have hnorm : ‖sec1VectorField x t‖ =
        |if t ≤ 1 / 2 then 2 * Real.sqrt u else Real.sqrt u| := by
      rw [sec1VectorField_def, toLp_fin1_eq_singleCLM, singleCLM_apply, PiLp.norm_single,
        Real.norm_eq_abs]
    rw [hnorm]
    by_cases ht : t ≤ 1 / 2
    · simp only [ht, ↓reduceIte, abs_of_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg u))]
      linarith
    · simp only [ht, ↓reduceIte, abs_of_nonneg (Real.sqrt_nonneg u)]
      linarith [Real.sqrt_nonneg u]
  have hsol_rep : IsClassicalCaratheodorySolution 1 sec1VectorField 0 sec1RepairedSol := by
    rw [isClassicalCaratheodorySolution_iff_Icc]
    have hg_int : IntegrableOn (fun s ↦ sec1VectorField (sec1RepairedSol s) s) (Icc 0 1) := by
      have hmeas : AEStronglyMeasurable (fun s ↦ sec1VectorField (sec1RepairedSol s) s)
          (volume.restrict (Ioo 0 1)) := by
        have hrep_meas : AEStronglyMeasurable sec1RepairedSol (volume.restrict (Ioo 0 1)) := by
          have hm : Measurable fun t : ℝ ↦
              if t ≤ 0 then (0 : ℝ) else if t ≤ 1 / 2 then t ^ 2 else (t + 1 / 2) ^ 2 / 4 :=
            Measurable.ite measurableSet_Iic measurable_const
              (Measurable.ite measurableSet_Iic (measurable_id.pow_const 2)
                (((measurable_id.add measurable_const).pow_const 2).div_const 4))
          have hrepr : sec1RepairedSol = fun t ↦ singleCLM (0 : Fin 1)
              (if t ≤ 0 then 0 else if t ≤ 1 / 2 then t ^ 2 else (t + 1 / 2) ^ 2 / 4) :=
            funext fun t ↦ by rw [sec1RepairedSol_def, toLp_fin1_eq_singleCLM]
          rw [hrepr]
          exact ((singleCLM (0 : Fin 1)).continuous.measurable.comp hm).aestronglyMeasurable
        simpa only [funext (nemytskii_apply sec1VectorField sec1RepairedSol)] using
          nemytskii_aestronglyMeasurable_of_isCaratheodory hcar hrep_meas
      rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      refine (integrableOn_const (C := (4 : ℝ)) (hs := measure_Ioo_lt_top.ne)).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [sec1VectorField_def, toLp_fin1_eq_singleCLM, singleCLM_apply, PiLp.norm_single,
        Real.norm_eq_abs, max_eq_left (sec1RepairedSol_nonneg s 0)]
      have hs0 : ¬ s ≤ 0 := not_le.mpr hs.1
      by_cases h12 : s ≤ 1 / 2
      · simp only [h12, ↓reduceIte, sec1RepairedSol_apply, hs0, Real.sqrt_sq hs.1.le,
          abs_of_nonneg (by linarith : 0 ≤ 2 * s)]
        linarith [hs.2]
      · simp only [h12, ↓reduceIte, sec1RepairedSol_apply, hs0]
        rw [show (s + 1 / 2) ^ 2 / 4 = ((s + 1 / 2) / 2) ^ 2 by ring,
          Real.sqrt_sq (by linarith [hs.1]), abs_of_nonneg (by linarith [hs.1])]
        linarith [hs.2]
    obtain ⟨hac, hderiv⟩ :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        zero_le_one hg_int).mpr sec1RepairedSol_eq_add_intervalIntegral
    exact ⟨hac, by ext j; fin_cases j; simp [sec1RepairedSol_apply], hderiv⟩
  have hsol_zero : IsClassicalCaratheodorySolution 1 sec1VectorField 0 0 := by
    rw [isClassicalCaratheodorySolution_iff]
    refine ⟨(LipschitzWith.const (0 : EuclideanSpace ℝ (Fin 1))).lipschitzOnWith
        |>.absolutelyContinuousOnInterval, rfl, Filter.Eventually.of_forall fun t ↦ ?_⟩
    have hf0 : sec1VectorField 0 t = 0 := by ext j; fin_cases j; simp [sec1VectorField_apply]
    rw [Pi.zero_apply, hf0]
    exact hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 1))
  have hne_half : sec1RepairedSol (1 / 2) ≠ 0 := fun h ↦ by
    have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    norm_num [sec1RepairedSol_apply] at hc
  have hne_one : sec1RepairedSol 1 ≠ 0 := fun h ↦ by
    have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    norm_num [sec1RepairedSol_apply] at hc
  exact ⟨hcar, hgr, hsol_rep, hsol_zero, hne_half, hne_one⟩

end ClassicalNonUniqueness

end Papers.arxiv_2505_24516
