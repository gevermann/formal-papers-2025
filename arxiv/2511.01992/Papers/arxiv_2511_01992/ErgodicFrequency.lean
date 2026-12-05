module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shreyas Singh, Zhuo Zhang, and AJ Hildebrand, "An Elementary Characterization of the
Gauss--Kuzmin Measure in the Theory of Continued Fractions", arXiv:2511.01992 (v1),
https://arxiv.org/abs/2511.01992v1 (Integers 25 (2025), Paper No. A89, 32 pp.). Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Dynamics.BirkhoffSum.Average
public import Papers.arxiv_2511_01992.GaussKuzmin

import PaperLib.Algebra.GeneralisedGaussKuzmin.Ergodicity
import PaperLib.Dynamics.Birkhoff.BochnerErgodic

/-!
# Ergodic Block Frequencies and the Classical and Generalized Gauss--Kuzmin Theorems

Asymptotic continued-fraction digit and digit-block frequencies for Lebesgue-almost-every real
number via Birkhoff's pointwise ergodic theorem for the Gauss map `(ℝ, gaussMeasure, gaussMap)`
under standard Lean axioms:
(1) empirical block occurrence counts `cfBlockCount x a N`, fractional-part and integer-shift
invariance, single-digit specialization on `Finset.Icc 1 N`, and exact Birkhoff-sum and
Birkhoff-average identities against `(cfCylinder a).indicator 1` on `[0, 1)`; (2) mutual absolute
continuity between `gaussMeasure` and `volume.restrict [0, 1)`, simultaneous convergence of all
empirical block frequencies on `[0, 1)` and across all of `ℝ`
(`ae_tendsto_cfBlockCount_div_gaussKuzminProb`, `ae_restrict_Ico_tendsto_cfDigit_block_freq`);
(3) the classical single-digit Gauss--Kuzmin
frequency theorem (`ae_tendsto_cfPartQuotNat_freq`, `ae_restrict_Ico_tendsto_cfDigit_freq`);
(4) normalization of fixed-length Gauss--Kuzmin cylinder probabilities as a discrete probability
distribution on `{d : ℕ // 1 ≤ d}^n` (`hasSum_gaussKuzminProb_of_length`,
`tsum_gaussKuzminProb_of_length`); and (5) golden-ratio block-count evaluation and non-generic
irrational witness showing sharpness of the almost-everywhere quantifier.

## Main declarations

`cfPartQuotNat_succ_eq_cfDigit_fract`, `cfDigit_iterate_gaussMap`, `cfBlockCount`,
`cfBlockCount_fract`, `cfBlockCount_add_int`, `cfBlockCount_singleton_eq_Icc`,
`iterate_gaussMap_mem_cfCylinder_iff`, `cfBlockCount_eq_birkhoffSum`,
`cfBlockCount_div_eq_birkhoffAverage`, `ae_gaussMeasure_tendsto_cfBlockCount_div`,
`ae_gaussMeasure_iff_ae_volume_restrict_Ico`, `ae_restrict_Ico_tendsto_cfDigit_block_freq`,
`ae_tendsto_cfBlockCount_div_gaussKuzminProb`, `ae_tendsto_cfPartQuotNat_freq`,
`ae_restrict_Ico_tendsto_cfDigit_freq`, `hasSum_gaussKuzminProb_of_length`,
`summable_gaussKuzminProb_of_length`, `tsum_gaussKuzminProb_of_length`,
`golden_ratio_cfBlockCount_witness`.

## Source correspondence

In `cf-uniqueness-final-revised2.tex` (`arXiv:2511.01992v1`):
- `\label{eq:cf-def}`, `\label{eq:Ibfa-def}`: `cfPartQuotNat_succ_eq_cfDigit_fract`, `cfBlockCount`,
  `cfBlockCount_fract`, `cfBlockCount_add_int`, `cfBlockCount_singleton_eq_Icc`,
  `cfBlockCount_div_eq_birkhoffAverage`.
- Gauss--Kuzmin Theorem (lines 265--277) and `\label{eq:gk-distribution-def}`:
  `ae_tendsto_cfPartQuotNat_freq`, `ae_restrict_Ico_tendsto_cfDigit_freq`.
- Generalized Gauss--Kuzmin Theorem (lines 329--340) and `\label{eq:Pbfa-formula}`:
  `ae_gaussMeasure_tendsto_cfBlockCount_div`, `ae_gaussMeasure_iff_ae_volume_restrict_Ico`,
  `ae_restrict_Ico_tendsto_cfDigit_block_freq`, `ae_tendsto_cfBlockCount_div_gaussKuzminProb`.
- Discrete probability law on fixed-length positive-integer strings (lines 345--347):
  `hasSum_gaussKuzminProb_of_length`, `summable_gaussKuzminProb_of_length`,
  `tsum_gaussKuzminProb_of_length`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_01992

open Filter Function GenContFract MeasureTheory Set
open scoped ENNReal Topology

/-! ### 1. Block Occurrence Counting and Birkhoff-Average Bridge -/

section BlockCounting

/-- For every `x : ℝ` and `k : ℕ`, the `(k + 1)`-st natural partial quotient
`Dynamics.cfPartQuotNat x (k + 1)` coincides with `cfDigit (Int.fract x) (k + 1)`. -/
theorem cfPartQuotNat_succ_eq_cfDigit_fract (x : ℝ) (k : ℕ) :
    Dynamics.cfPartQuotNat x (k + 1) = cfDigit (Int.fract x) (k + 1) := by
  rw [Dynamics.cfPartQuotNat_succ, cfDigit_succ]

/-- Iterating `gaussMap` `i` times shifts `cfDigit` by `i` places:
`cfDigit (gaussMap^[i] x) (k + 1) = cfDigit x (i + k + 1)`. -/
theorem cfDigit_iterate_gaussMap (x : ℝ) (i k : ℕ) :
    cfDigit (gaussMap^[i] x) (k + 1) = cfDigit x (i + k + 1) := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply, ih (gaussMap x), show i + k + 1 = (i + k) + 1 by omega,
      cfDigit_gaussMap]
    congr 1
    omega

/-- Number of starting indices `0 ≤ i < N` at which the continued-fraction partial quotients
`Dynamics.cfPartQuotNat x` match the finite digit block `a : List ℕ`, i.e.,
`#{0 ≤ i < N : ∀ j < a.length, a_{i+j+1}(x) = a[j]}`. -/
noncomputable def cfBlockCount (x : ℝ) (a : List ℕ) (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun i ↦
    ∀ (j : ℕ) (hj : j < a.length), Dynamics.cfPartQuotNat x (i + j + 1) = a[j]).card

theorem cfBlockCount_def (x : ℝ) (a : List ℕ) (N : ℕ) :
    cfBlockCount x a N = ((Finset.range N).filter fun i ↦
      ∀ (j : ℕ) (hj : j < a.length), Dynamics.cfPartQuotNat x (i + j + 1) = a[j]).card := by
  rfl

@[simp, grind =]
theorem cfBlockCount_zero (x : ℝ) (a : List ℕ) : cfBlockCount x a 0 = 0 := by
  simp [cfBlockCount_def]

@[simp, grind =]
theorem cfBlockCount_nil (x : ℝ) (N : ℕ) : cfBlockCount x [] N = N := by
  simp [cfBlockCount_def]

/-- `cfBlockCount x a N` depends on `x : ℝ` only through its fractional part `Int.fract x`. -/
@[simp, grind =]
theorem cfBlockCount_fract (x : ℝ) (a : List ℕ) (N : ℕ) :
    cfBlockCount (Int.fract x) a N = cfBlockCount x a N := by
  rw [cfBlockCount_def, cfBlockCount_def]
  congr 1
  refine Finset.filter_congr fun i _ ↦ forall₂_congr fun j _ ↦ ?_
  rw [cfPartQuotNat_succ_eq_cfDigit_fract, cfPartQuotNat_succ_eq_cfDigit_fract, Int.fract_fract]

/-- `cfBlockCount` is invariant under integer translations `x ↦ x + m` (`m : ℤ`). -/
theorem cfBlockCount_add_int (x : ℝ) (m : ℤ) (a : List ℕ) (N : ℕ) :
    cfBlockCount (x + m) a N = cfBlockCount x a N := by
  rw [← cfBlockCount_fract (x + m), Int.fract_add_intCast, cfBlockCount_fract]

/-- On single-digit blocks `[d]`, `cfBlockCount x [d] N` counts indices `1 ≤ i ≤ N` with
`Dynamics.cfPartQuotNat x i = d`. -/
theorem cfBlockCount_singleton_eq_Icc (x : ℝ) (d N : ℕ) :
    cfBlockCount x [d] N =
      ((Finset.Icc 1 N).filter fun i ↦ Dynamics.cfPartQuotNat x i = d).card := by
  rw [cfBlockCount_def]
  refine Finset.card_bij (fun i _ ↦ i + 1) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    simpa using hi.2 0 (by simp)
  · intro i₁ _ i₂ _ h
    omega
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    refine ⟨k - 1, ?_, by omega⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, fun j hj ↦ ?_⟩
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simpa [show k - 1 + 0 + 1 = k by omega] using hk.2

/-- Symbolic orbit characterization on `[0, 1)`: the `i`-th Gauss-map iterate `gaussMap^[i] x`
belongs to `cfCylinder a` iff `Dynamics.cfPartQuotNat x` matches `a` starting at `i + 1`. -/
theorem iterate_gaussMap_mem_cfCylinder_iff {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (a : List ℕ)
    (i : ℕ) :
    gaussMap^[i] x ∈ cfCylinder a ↔
      ∀ (j : ℕ) (hj : j < a.length), Dynamics.cfPartQuotNat x (i + j + 1) = a[j] := by
  rw [mem_cfCylinder_iff]
  refine ⟨fun h j hj ↦ ?_, fun h ↦ ⟨iterate_gaussMap_mem_Ico hx i, fun j hj ↦ ?_⟩⟩
  · rw [← cfDigit_eq_cfPartQuotNat hx (i + j), ← cfDigit_iterate_gaussMap x i j]
    exact h.2 j hj
  · rw [cfDigit_iterate_gaussMap x i j, cfDigit_eq_cfPartQuotNat hx (i + j)]
    exact h j hj

/-- For `x ∈ [0, 1)`, the block count `cfBlockCount x a N` equals the `N`-step Birkhoff sum of
`(cfCylinder a).indicator 1` along `gaussMap`. -/
theorem cfBlockCount_eq_birkhoffSum {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (a : List ℕ) (N : ℕ) :
    (cfBlockCount x a N : ℝ) =
      birkhoffSum gaussMap ((cfCylinder a).indicator (1 : ℝ → ℝ)) N x := by
  rw [birkhoffSum, cfBlockCount_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  split_ifs with hp
  · rw [indicator_of_mem ((iterate_gaussMap_mem_cfCylinder_iff hx a i).mpr hp), Pi.one_apply]
  · rw [indicator_of_notMem fun h ↦ hp ((iterate_gaussMap_mem_cfCylinder_iff hx a i).mp h)]

/-- Birkhoff-average bridge on `[0, 1)`: `(cfBlockCount x a N : ℝ) / N` coincides with the `N`-step
Birkhoff average of `(cfCylinder a).indicator 1` under `gaussMap`. -/
theorem cfBlockCount_div_eq_birkhoffAverage {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (a : List ℕ)
    (N : ℕ) :
    (cfBlockCount x a N : ℝ) / (N : ℝ) =
      birkhoffAverage ℝ gaussMap ((cfCylinder a).indicator (1 : ℝ → ℝ)) N x := by
  rw [birkhoffAverage, ← cfBlockCount_eq_birkhoffSum hx a N, smul_eq_mul, inv_mul_eq_div]

end BlockCounting

/-! ### 2. Generalized Gauss--Kuzmin Ergodic Theorem -/

section GeneralizedGaussKuzmin

private lemma ae_gaussMeasure_mem_Ico : ∀ᵐ x : ℝ ∂gaussMeasure, x ∈ Ico (0 : ℝ) 1 := by
  rw [ae_iff]
  have hsub : {x : ℝ | x ∉ Ico (0 : ℝ) 1} ⊆ (Icc (0 : ℝ) 1)ᶜ ∪ {1} := fun x hx ↦ by
    by_cases hxIcc : x ∈ Icc (0 : ℝ) 1
    · refine Or.inr (mem_singleton_iff.mpr ?_)
      have hge : 1 ≤ x := not_lt.mp fun hlt ↦ hx ⟨hxIcc.1, hlt⟩
      exact le_antisymm hxIcc.2 hge
    · exact Or.inl hxIcc
  exact measure_mono_null hsub
    (measure_union_null gaussMeasure_compl_Icc (gaussMeasure_singleton 1))

/-- For any finite digit list `a : List ℕ` and `gaussMeasure`-almost-every `x : ℝ`, the empirical
block frequency `(cfBlockCount x a N : ℝ) / N` converges to `gaussKuzminProb a`. -/
theorem ae_gaussMeasure_tendsto_cfBlockCount_div (a : List ℕ) :
    ∀ᵐ x : ℝ ∂gaussMeasure,
      Tendsto (fun N : ℕ ↦ (cfBlockCount x a N : ℝ) / (N : ℝ)) atTop (𝓝 (gaussKuzminProb a)) := by
  have hf : Integrable ((cfCylinder a).indicator (1 : ℝ → ℝ)) gaussMeasure :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_cfCylinder a)
  have havg :
      (⨍ y, (cfCylinder a).indicator (1 : ℝ → ℝ) y ∂gaussMeasure) = gaussKuzminProb a := by
    rw [average_eq_integral, integral_indicator_one (measurableSet_cfCylinder a),
      ← gaussKuzminProb_def]
  filter_upwards [ergodic_gaussMap.ae_tendsto_bochner_birkhoffAverage_average hf,
    ae_gaussMeasure_mem_Ico] with x hx hxIco
  rw [havg] at hx
  exact hx.congr'
    (Eventually.of_forall fun N ↦ (cfBlockCount_div_eq_birkhoffAverage hxIco a N).symm)

/-- Mutual absolute continuity of `gaussMeasure` and `volume.restrict [0, 1)`: a property holds
`gaussMeasure`-almost everywhere iff it holds `volume.restrict [0, 1)`-almost everywhere. -/
theorem ae_gaussMeasure_iff_ae_volume_restrict_Ico {p : ℝ → Prop} :
    (∀ᵐ x : ℝ ∂gaussMeasure, p x) ↔ ∀ᵐ x : ℝ ∂volume.restrict (Ico (0 : ℝ) 1), p x := by
  have hrest : volume.restrict (Ico (0 : ℝ) 1) = volume.restrict (Icc (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ico_ae_eq_Icc
  rw [hrest, gaussMeasure_def, genGaussMeasure_def,
    ae_withDensity_iff (measurable_genGaussDensity 1).ennreal_ofReal]
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono fun x hx _ ↦ hx⟩
  filter_upwards [h, ae_restrict_mem measurableSet_Icc] with x hx hxIcc
  exact hx (ENNReal.ofReal_pos.mpr (genGaussDensity_pos zero_lt_one hxIcc.1)).ne'

private lemma ae_restrict_Ico_tendsto_cfBlockCount_div_all :
    ∀ᵐ x : ℝ ∂volume.restrict (Ico (0 : ℝ) 1), ∀ a : List ℕ,
      Tendsto (fun N : ℕ ↦ (cfBlockCount x a N : ℝ) / (N : ℝ)) atTop (𝓝 (gaussKuzminProb a)) :=
  ae_all_iff.mpr fun a ↦
    ae_gaussMeasure_iff_ae_volume_restrict_Ico.mp (ae_gaussMeasure_tendsto_cfBlockCount_div a)

private lemma ae_volume_of_ae_restrict_Ico_of_add_int {p : ℝ → Prop}
    (hper : ∀ (x : ℝ) (m : ℤ), p (x + m) ↔ p x)
    (hIco : ∀ᵐ x : ℝ ∂volume.restrict (Ico (0 : ℝ) 1), p x) :
    ∀ᵐ x : ℝ ∂volume, p x := by
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ico] at hIco
  rw [ae_iff]
  set B : Set ℝ := {x : ℝ | ¬ p x}
  have hcov : B = ⋃ m : ℤ, B ∩ Ico (m : ℝ) ((m : ℝ) + 1) := by
    ext x
    simp only [mem_inter_iff, mem_iUnion, mem_Ico]
    exact ⟨fun hx ↦ ⟨⌊x⌋, hx, Int.floor_le x, Int.lt_floor_add_one x⟩,
      fun ⟨_, hx, _⟩ ↦ hx⟩
  rw [hcov]
  refine measure_iUnion_null fun m ↦ ?_
  have hpre : B ∩ Ico (m : ℝ) ((m : ℝ) + 1) =
      (fun y : ℝ ↦ y + ((-m : ℤ) : ℝ)) ⁻¹' (B ∩ Ico (0 : ℝ) 1) := by
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_Ico, B, mem_ofPred_eq]
    rw [hper y (-m), Int.cast_neg]
    exact and_congr_right fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [hpre, measure_preimage_add_right]
  exact hIco

/-- For Lebesgue-almost-every `x ∈ [0, 1)` and every nonempty finite string `a` of positive
integers, the empirical block frequency of `a` in `cfDigit x` converges to `gaussKuzminProb a`. -/
theorem ae_restrict_Ico_tendsto_cfDigit_block_freq :
    ∀ᵐ x : ℝ ∂MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1),
      ∀ a : List ℕ, a ≠ [] → (∀ d ∈ a, 1 ≤ d) →
        Filter.Tendsto
          (fun N : ℕ ↦
            (((Finset.range N).filter fun i ↦
              ∀ (j : ℕ) (hj : j < a.length), cfDigit x (i + j + 1) = a[j]).card : ℝ) / (N : ℝ))
          Filter.atTop (nhds (gaussKuzminProb a)) := by
  filter_upwards [ae_restrict_Ico_tendsto_cfBlockCount_div_all,
    ae_restrict_mem measurableSet_Ico] with x hx hxIco a _ _
  refine (hx a).congr' (Eventually.of_forall fun N ↦ ?_)
  rw [cfBlockCount_def]
  congr 3
  refine Finset.filter_congr fun i _ ↦ forall₂_congr fun j _ ↦ ?_
  rw [cfDigit_eq_cfPartQuotNat hxIco (i + j)]

/-- **Generalized Gauss--Kuzmin Theorem**: for Lebesgue-almost-every `x : ℝ` and every nonempty
finite string `a` of positive integers, the asymptotic frequency `(cfBlockCount x a N : ℝ) / N`
with which `a` appears in the continued-fraction expansion of `x` equals `gaussKuzminProb a`. -/
theorem ae_tendsto_cfBlockCount_div_gaussKuzminProb :
    ∀ᵐ x : ℝ ∂MeasureTheory.volume, ∀ a : List ℕ, a ≠ [] → (∀ d ∈ a, 1 ≤ d) →
      Filter.Tendsto (fun N : ℕ ↦ (cfBlockCount x a N : ℝ) / (N : ℝ))
        Filter.atTop (nhds (gaussKuzminProb a)) := by
  refine ae_volume_of_ae_restrict_Ico_of_add_int (fun x m ↦ ?_) ?_
  · simp_rw [cfBlockCount_add_int]
  · filter_upwards [ae_restrict_Ico_tendsto_cfBlockCount_div_all] with x hx a _ _ using hx a

end GeneralizedGaussKuzmin

/-! ### 3. Classical Single-Digit Gauss--Kuzmin Theorem -/

section ClassicalGaussKuzmin

/-- **Gauss--Kuzmin Theorem**: for Lebesgue-almost-every `x : ℝ` and every positive integer
`1 ≤ d`, the asymptotic frequency `#{1 ≤ i ≤ N : a_i(x) = d} / N` of `d` among the partial
quotients of `x` equals `log₂(1 + 1 / (d (d + 2)))`. -/
theorem ae_tendsto_cfPartQuotNat_freq :
    ∀ᵐ x : ℝ ∂MeasureTheory.volume, ∀ d : ℕ, 1 ≤ d →
      Filter.Tendsto
        (fun N : ℕ ↦
          (((Finset.Icc 1 N).filter fun i ↦ Dynamics.cfPartQuotNat x i = d).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds (Real.logb 2 (1 + 1 / ((d : ℝ) * ((d : ℝ) + 2))))) := by
  filter_upwards [ae_tendsto_cfBlockCount_div_gaussKuzminProb] with x hx d hd
  have h1 := hx [d] (List.cons_ne_nil d []) (by simp [hd])
  rw [gaussKuzminProb_singleton hd, gaussKuzminDigitProb_def] at h1
  simpa only [cfBlockCount_singleton_eq_Icc] using h1

/-- Unit-interval `cfDigit` specialization of the single-digit Gauss--Kuzmin frequency law. -/
theorem ae_restrict_Ico_tendsto_cfDigit_freq :
    ∀ᵐ x : ℝ ∂MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1), ∀ d : ℕ, 1 ≤ d →
      Filter.Tendsto
        (fun N : ℕ ↦ (((Finset.Icc 1 N).filter fun i ↦ cfDigit x i = d).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds (Real.logb 2 (1 + 1 / ((d : ℝ) * ((d : ℝ) + 2))))) := by
  filter_upwards [ae_restrict_of_ae ae_tendsto_cfPartQuotNat_freq,
    ae_restrict_mem measurableSet_Ico] with x hx hxIco d hd
  refine (hx d hd).congr' (Eventually.of_forall fun N ↦ ?_)
  congr 3
  refine Finset.filter_congr fun i hi ↦ ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hi).1
  rw [cfDigit_eq_cfPartQuotNat hxIco k]

end ClassicalGaussKuzmin

/-! ### 4. Discrete Probability Distribution on Fixed-Length Strings -/

section FixedLengthProbability

private lemma gaussMeasure_iUnion_cfCylinder_of_length (n : ℕ) :
    gaussMeasure (⋃ f : Fin n → {d : ℕ // 1 ≤ d}, cfCylinder (List.ofFn fun i ↦ (f i).1)) = 1 := by
  set U : Set ℝ := ⋃ f : Fin n → {d : ℕ // 1 ≤ d}, cfCylinder (List.ofFn fun i ↦ (f i).1)
  have hU_meas : MeasurableSet U :=
    MeasurableSet.iUnion fun f ↦ measurableSet_cfCylinder (List.ofFn fun i ↦ (f i).1)
  have hsub : Uᶜ ⊆ (Icc (0 : ℝ) 1)ᶜ ∪ range (Rat.cast : ℚ → ℝ) := fun x hxU ↦ by
    by_cases hxIcc : x ∈ Icc (0 : ℝ) 1
    · refine Or.inr ?_
      rcases hxIcc.2.eq_or_lt with rfl | hlt
      · exact ⟨1, Rat.cast_one⟩
      · by_contra hrat
        have hxIco : x ∈ Ico (0 : ℝ) 1 := ⟨hxIcc.1, hlt⟩
        have hd := (irrational_iff_forall_one_le_cfDigit hxIco).mp hrat
        let f : Fin n → {d : ℕ // 1 ≤ d} := fun i ↦ ⟨cfDigit x (i.1 + 1), hd (i.1 + 1) (by omega)⟩
        refine hxU (mem_iUnion.mpr ⟨f, mem_cfCylinder_iff.mpr ⟨hxIco, fun j hj ↦ ?_⟩⟩)
        rw [List.getElem_ofFn]
    · exact Or.inl hxIcc
  have hcompl_zero : gaussMeasure Uᶜ = 0 :=
    measure_mono_null hsub
      (measure_union_null gaussMeasure_compl_Icc
        ((countable_range (Rat.cast : ℚ → ℝ)).measure_zero gaussMeasure))
  have htot := measure_add_measure_compl (μ := gaussMeasure) hU_meas
  rwa [hcompl_zero, add_zero, measure_univ] at htot

/-- For every fixed length `n : ℕ`, the Gauss--Kuzmin block probabilities `gaussKuzminProb`
indexed by `f : Fin n → {d : ℕ // 1 ≤ d}` sum to `1`, forming a discrete probability distribution
on `{d : ℕ // 1 ≤ d}^n`. -/
theorem hasSum_gaussKuzminProb_of_length (n : ℕ) :
    HasSum (fun f : Fin n → {d : ℕ // 1 ≤ d} ↦ gaussKuzminProb (List.ofFn fun i ↦ (f i).1)) 1 := by
  let S : (Fin n → {d : ℕ // 1 ≤ d}) → Set ℝ := fun f ↦ cfCylinder (List.ofFn fun i ↦ (f i).1)
  have hdisj : Pairwise (Disjoint on S) := fun f g hfg ↦ by
    refine disjoint_cfCylinder_of_ne (by simp) fun heq ↦ hfg (funext fun i ↦ Subtype.ext ?_)
    have hi := congrArg (fun l : List ℕ ↦ l[i.1]?) heq
    simpa [List.getElem?_ofFn] using hi
  have htsum : (∑' f : Fin n → {d : ℕ // 1 ≤ d}, gaussMeasure (S f)) = 1 := by
    rw [← measure_iUnion hdisj fun f ↦ measurableSet_cfCylinder _,
      gaussMeasure_iUnion_cfCylinder_of_length n]
  have hne : (∑' f : Fin n → {d : ℕ // 1 ≤ d}, gaussMeasure (S f)) ≠ ∞ := by
    rw [htsum]; exact ENNReal.one_ne_top
  have hreal := ENNReal.hasSum_toReal hne
  rw [← ENNReal.tsum_toReal_eq fun f ↦ measure_ne_top gaussMeasure (S f), htsum,
    ENNReal.toReal_one] at hreal
  exact hreal.congr_fun fun f ↦ by rw [gaussKuzminProb_def, measureReal_def]

/-- Summability of the Gauss--Kuzmin block probabilities over all positive-integer tuples of length
`n`. -/
theorem summable_gaussKuzminProb_of_length (n : ℕ) :
    Summable (fun f : Fin n → {d : ℕ // 1 ≤ d} ↦ gaussKuzminProb (List.ofFn fun i ↦ (f i).1)) :=
  (hasSum_gaussKuzminProb_of_length n).summable

/-- Total-mass normalization `∑' f : Fin n → {d : ℕ // 1 ≤ d}, gaussKuzminProb (ofFn f) = 1`. -/
theorem tsum_gaussKuzminProb_of_length (n : ℕ) :
    (∑' f : Fin n → {d : ℕ // 1 ≤ d}, gaussKuzminProb (List.ofFn fun i ↦ (f i).1)) = 1 :=
  (hasSum_gaussKuzminProb_of_length n).tsum_eq

end FixedLengthProbability

/-! ### 5. Concrete Evaluation and Exceptional-Set Witnesses -/

section Witnesses

/-- At the golden ratio `(1 + √5) / 2 ∉ [0, 1)`, `cfBlockCount ((1 + √5) / 2) [1, 1] N = N` and
`cfBlockCount ((1 + √5) / 2) [2] N = 0` for all `N`, witnessing both integer-shift block counting
outside `[0, 1)` and an irrational point where empirical frequencies differ from
`gaussKuzminProb`. -/
theorem golden_ratio_cfBlockCount_witness :
    (∀ N : ℕ, cfBlockCount ((1 + √5) / 2) [1, 1] N = N) ∧
      (∀ N : ℕ, cfBlockCount ((1 + √5) / 2) [2] N = 0) ∧
      Irrational ((1 + √5) / 2) ∧
      ¬ Tendsto (fun N : ℕ ↦ (cfBlockCount ((1 + √5) / 2) [2] N : ℝ) / (N : ℝ))
          atTop (𝓝 (gaussKuzminProb [2])) := by
  obtain ⟨hx_eq, hphi_eq, hlo, hhi, hirr_sub, hdig⟩ := golden_ratio_infEval_witness
  rw [hx_eq] at hlo hhi
  have hxIco : (√5 - 1) / 2 ∈ Ico (0 : ℝ) 1 := ⟨by linarith, hhi⟩
  have hshift : (1 + √5) / 2 = (√5 - 1) / 2 + ((1 : ℤ) : ℝ) := by push_cast; ring
  have hpart1 : ∀ k : ℕ, Dynamics.cfPartQuotNat ((√5 - 1) / 2) (k + 1) = 1 := fun k ↦ by
    rw [← cfDigit_eq_cfPartQuotNat hxIco k, hdig (k + 1) (by omega)]
  have hc11 : ∀ N : ℕ, cfBlockCount ((1 + √5) / 2) [1, 1] N = N := fun N ↦ by
    rw [hshift, cfBlockCount_add_int, cfBlockCount_def]
    have hfilt : ((Finset.range N).filter fun i ↦
        ∀ (j : ℕ) (hj : j < ([1, 1] : List ℕ).length),
          Dynamics.cfPartQuotNat ((√5 - 1) / 2) (i + j + 1) = ([1, 1] : List ℕ)[j]) =
        Finset.range N := by
      refine Finset.filter_eq_self.mpr fun i _ j hj ↦ ?_
      rw [hpart1 (i + j)]
      rcases j with _ | _ | j <;> [rfl; rfl; simp at hj]
    rw [hfilt, Finset.card_range]
  have hc2 : ∀ N : ℕ, cfBlockCount ((1 + √5) / 2) [2] N = 0 := fun N ↦ by
    rw [hshift, cfBlockCount_add_int, cfBlockCount_def, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro i _ hall
    have h0 := hall 0 (by simp)
    rw [hpart1 (i + 0)] at h0
    norm_num at h0
  have hirr_phi : Irrational ((1 + √5) / 2) := by
    rw [← hphi_eq]
    exact irrational_infEval fun _ _ ↦ le_rfl
  refine ⟨hc11, hc2, hirr_phi, fun htend ↦ ?_⟩
  have hzero : Tendsto (fun N : ℕ ↦ (cfBlockCount ((1 + √5) / 2) [2] N : ℝ) / (N : ℝ))
      atTop (𝓝 0) := by
    simp_rw [hc2, Nat.cast_zero, zero_div]
    exact tendsto_const_nhds
  exact (gaussKuzminProb_pos (a := [2]) (by simp)).ne' (tendsto_nhds_unique htend hzero)

end Witnesses

end Papers.arxiv_2511_01992
