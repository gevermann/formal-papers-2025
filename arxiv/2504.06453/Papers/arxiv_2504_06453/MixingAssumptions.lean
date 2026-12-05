module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Nino G. Tinio, Mokhtar Z. Alaya, Salim
   Bouzebda, "Bounds in Wasserstein Distance for Locally Stationary Functional Time Series",
   arXiv:2504.06453 (v1), https://arxiv.org/abs/2504.06453. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06453.BetaMixing
public import Papers.arxiv_2504_06453.KernelBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Arithmetic $\beta$-Mixing Assumption, Centered Numerator Sums, and Lag-Sum Bounds

This module formalizes Assumption 6 (`\label{Assumption: mixing}`) on arithmetically $\beta$-mixing
triangular arrays, its data-processing transfer under coordinatewise measurable maps and additive
regression models, the normalized centered empirical CDF numerator `nwZ` (`Z_{t,T}(y, x)`), and
reusable finite lag-sum bounds under summable weighted mixing series under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2504.06453».IsArithmeticBetaMixing`: Assumption 6 (`β(k) ≤ A * k ^ (-γ)` with
  `A > 0`, `γ > 2`, `p > 2`, `ζ > 1 - 2 / p`, and `∑_{k ≥ 1} k ^ ζ β(k) ^ (1 - 2 / p) < ∞`),
  together with `isBetaMixingArray`, `comp_measurable`, `fst`, `snd`, `pair_add_of_pair`, and
  `of_iIndepFun`.
* `Papers.«arxiv-2504.06453».nwZTerm`, `Papers.«arxiv-2504.06453».nwZ`,
  `Papers.«arxiv-2504.06453».nwCdfSum_sub_eq_nwZ_div_nwJ`: centered spatial-kernel indicator terms
  `Z_{a,t,T}(y, x)` and normalized spatio-temporal numerator sum `Z_{t,T}(y, x)`.
* `Papers.«arxiv-2504.06453».sum_offDiag_lag_le`, `Papers.«arxiv-2504.06453».sum_far_lag_le`:
  within-subset (`|a - b| > 0`) and separated-pair (`|a - b| > g`) finite lag-sum bounds.

## Source correspondence

Corresponds to `wasslsfts.tex` (`arXiv:2504.06453v1`):
* Section 3.1, Assumption 6 (`\label{Assumption: mixing}`,
  `\label{eqn: infinite sum of betas is finite}`, lines 366–371).
* Appendix B, Proposition 5 definition (`\label{prop: control of square of sums}`, lines 830–833)
  and Appendix B.1, Eq. (`\label{eqn: Fhat - Fstar}`, lines 856–860).
* Appendix C.3, Proof of Proposition 5 (`\label{eqn: Z tT}`, lines 1063–1066, 1180–1189,
  1257–1264).

## Formalization notes

None in this module.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2504_06453

/-! ### 1. Arithmetic $\beta$-Mixing Assumption and Data-Processing Transfer -/

/-- Arithmetic $\beta$-mixing condition on a measurable triangular array `W`:
`arrayBetaMixing W μ k ≤ A * k ^ (-γ)` for `k ≥ 1` with `A > 0`, `γ > 2`, `p > 2`,
`ζ > 1 - 2 / p`, and `∑_{k ≥ 1} k ^ ζ * β(k) ^ (1 - 2 / p) < ∞`. -/
structure IsArithmeticBetaMixing {E : Type*} [MeasurableSpace E]
    {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    (W : ∀ T : ℕ, Fin T → Ω T → E) (μ : ∀ T : ℕ, Measure (Ω T))
    (A γ p ζ : ℝ) : Prop where
  /-- Every observation `W T t` is measurable. -/
  measurable_W : ∀ (T : ℕ) (t : Fin T), Measurable (W T t)
  /-- Positivity of the decay prefactor `A`. -/
  A_pos : 0 < A
  /-- Arithmetic decay exponent satisfies `2 < γ`. -/
  two_lt_γ : 2 < γ
  /-- Davydov moment exponent satisfies `2 < p`. -/
  two_lt_p : 2 < p
  /-- Weight exponent satisfies `1 - 2 / p < ζ`. -/
  ζ_gt : 1 - 2 / p < ζ
  /-- Polynomial upper bound `β(k) ≤ A * k ^ (-γ)` for every positive lag `k ≥ 1`. -/
  beta_le : ∀ k : ℕ, 1 ≤ k → arrayBetaMixing W μ k ≤ A * (k : ℝ) ^ (-γ)
  /-- Summability of `∑_{k ≥ 1} k ^ ζ * β(k) ^ (1 - 2 / p)`. -/
  summable_beta : Summable fun k : ℕ ↦
    ((k + 1 : ℕ) : ℝ) ^ ζ * (arrayBetaMixing W μ (k + 1)) ^ (1 - 2 / p)

section ArithmeticBetaMixingAPI

variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
  {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
  {W : ∀ T : ℕ, Fin T → Ω T → E} {μ : ∀ T : ℕ, Measure (Ω T)}
  {A γ p ζ : ℝ}

/-- Under `IsArithmeticBetaMixing`, the Davydov exponent `1 - 2 / p` is strictly positive. -/
theorem IsArithmeticBetaMixing.one_sub_two_div_pos
    (hmix : IsArithmeticBetaMixing W μ A γ p ζ) : 0 < 1 - 2 / p := by
  have hp : 2 < p := hmix.two_lt_p
  have hdiv : 2 / p < 1 := (div_lt_one (by linarith)).mpr hp
  linarith

/-- Under `IsArithmeticBetaMixing`, the lag-weight exponent `ζ` is strictly positive. -/
theorem IsArithmeticBetaMixing.ζ_pos (hmix : IsArithmeticBetaMixing W μ A γ p ζ) : 0 < ζ :=
  hmix.one_sub_two_div_pos.trans hmix.ζ_gt

/-- Nonnegativity of the weighted Davydov $\beta$-mixing series sum. -/
theorem tsum_weighted_arrayBetaMixing_nonneg
    (W : ∀ T : ℕ, Fin T → Ω T → E) (μ : ∀ T : ℕ, Measure (Ω T)) (p ζ : ℝ) :
    0 ≤ ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ ζ * (arrayBetaMixing W μ (k + 1)) ^ (1 - 2 / p) :=
  tsum_nonneg fun k ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (Real.rpow_nonneg (arrayBetaMixing_nonneg W μ (k + 1)) _)

/-- Every arithmetically $\beta$-mixing array satisfies `IsBetaMixingArray` (`β(k) → 0`). -/
theorem IsArithmeticBetaMixing.isBetaMixingArray
    (hmix : IsArithmeticBetaMixing W μ A γ p ζ) : IsBetaMixingArray W μ := by
  rw [isBetaMixingArray_iff]
  have hγ : 0 < γ := by linarith [hmix.two_lt_γ]
  have hlim : Tendsto (fun k : ℕ ↦ A * (k : ℝ) ^ (-γ)) atTop (𝓝 0) := by
    simpa [mul_zero] using
      ((tendsto_rpow_neg_atTop hγ).comp tendsto_natCast_atTop_atTop).const_mul A
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun k ↦ arrayBetaMixing_nonneg W μ k) ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact hmix.beta_le k hk

/-- Row-level data-processing monotonicity: applying measurable maps `Φ s` to each coordinate `Z s`
can only shrink `rowBetaMixing`. -/
theorem rowBetaMixing_comp_le {Ω₀ : Type*} [mΩ : MeasurableSpace Ω₀] {T : ℕ}
    {Z : Fin T → Ω₀ → E} {ν : Measure Ω₀} [IsProbabilityMeasure ν]
    (hZ : ∀ s : Fin T, Measurable (Z s)) {Φ : Fin T → E → F} (hΦ : ∀ s : Fin T, Measurable (Φ s))
    (k : ℕ) :
    rowBetaMixing (fun s ω ↦ Φ s (Z s ω)) ν k ≤ rowBetaMixing Z ν k := by
  refine rowBetaMixing_le_of_forall (rowBetaMixing_nonneg Z ν k) fun t htk ↦ ?_
  have hp_le : rowPastSigma (fun s ω ↦ Φ s (Z s ω)) t ≤ rowPastSigma Z t := by
    rw [rowPastSigma_def]
    refine sSup_le fun _ ⟨s, hs, hm⟩ ↦ hm ▸ ?_
    have hcomp : MeasurableSpace.comap (fun ω ↦ Φ s (Z s ω)) inferInstance ≤
        MeasurableSpace.comap (Z s) inferInstance := by
      change MeasurableSpace.comap (Φ s ∘ Z s) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (hΦ s).comap_le
    exact hcomp.trans (measurable_rowPastSigma_of_le Z hs).comap_le
  have hf_le : rowFutureSigma (fun s ω ↦ Φ s (Z s ω)) (t + k) ≤ rowFutureSigma Z (t + k) := by
    rw [rowFutureSigma_def]
    refine sSup_le fun _ ⟨s, hs, hm⟩ ↦ hm ▸ ?_
    have hcomp : MeasurableSpace.comap (fun ω ↦ Φ s (Z s ω)) inferInstance ≤
        MeasurableSpace.comap (Z s) inferInstance := by
      change MeasurableSpace.comap (Φ s ∘ Z s) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (hΦ s).comap_le
    exact hcomp.trans (measurable_rowFutureSigma_of_le Z hs).comap_le
  exact (betaMixing_mono (rowPastSigma_le hZ t) (rowFutureSigma_le hZ (t + k)) hp_le hf_le).trans
    (betaMixing_rowPastSigma_rowFutureSigma_le hZ htk)

/-- Array-level data-processing monotonicity: coordinatewise measurable transformations shrink
`arrayBetaMixing`. -/
theorem arrayBetaMixing_comp_le [∀ T, IsProbabilityMeasure (μ T)]
    (hW : ∀ (T : ℕ) (t : Fin T), Measurable (W T t))
    {Φ : ∀ T : ℕ, Fin T → E → F} (hΦ : ∀ (T : ℕ) (t : Fin T), Measurable (Φ T t)) (k : ℕ) :
    arrayBetaMixing (fun T t ω ↦ Φ T t (W T t ω)) μ k ≤ arrayBetaMixing W μ k := by
  rw [arrayBetaMixing_def]
  refine Real.sSup_le (fun _ ⟨T, hr⟩ ↦ hr ▸ ?_) (arrayBetaMixing_nonneg W μ k)
  exact (rowBetaMixing_comp_le (hW T) (hΦ T) k).trans (rowBetaMixing_le_arrayBetaMixing hW T k)

/-- `IsArithmeticBetaMixing` is preserved under any coordinatewise measurable map `Φ` with the
exact same parameters `(A, γ, p, ζ)`. -/
theorem IsArithmeticBetaMixing.comp_measurable [∀ T, IsProbabilityMeasure (μ T)]
    (hmix : IsArithmeticBetaMixing W μ A γ p ζ)
    {Φ : ∀ T : ℕ, Fin T → E → F} (hΦ : ∀ (T : ℕ) (t : Fin T), Measurable (Φ T t)) :
    IsArithmeticBetaMixing (fun T t ω ↦ Φ T t (W T t ω)) μ A γ p ζ where
  measurable_W T t := (hΦ T t).comp (hmix.measurable_W T t)
  A_pos := hmix.A_pos
  two_lt_γ := hmix.two_lt_γ
  two_lt_p := hmix.two_lt_p
  ζ_gt := hmix.ζ_gt
  beta_le k hk := (arrayBetaMixing_comp_le hmix.measurable_W hΦ k).trans (hmix.beta_le k hk)
  summable_beta := by
    have hexp : 0 ≤ 1 - 2 / p := hmix.one_sub_two_div_pos.le
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (arrayBetaMixing_nonneg _ μ (k + 1)) _)) (fun k ↦ ?_) hmix.summable_beta
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (arrayBetaMixing_nonneg _ μ (k + 1))
        (arrayBetaMixing_comp_le hmix.measurable_W hΦ (k + 1)) hexp)
      (Real.rpow_nonneg (by positivity) _)

/-- First-coordinate projection of an arithmetically $\beta$-mixing product array. -/
theorem IsArithmeticBetaMixing.fst {E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
    [∀ T, IsProbabilityMeasure (μ T)] {W₁₂ : ∀ T : ℕ, Fin T → Ω T → E₁ × E₂}
    (hmix : IsArithmeticBetaMixing W₁₂ μ A γ p ζ) :
    IsArithmeticBetaMixing (fun T t ω ↦ (W₁₂ T t ω).1) μ A γ p ζ :=
  hmix.comp_measurable fun _ _ ↦ measurable_fst

/-- Second-coordinate projection of an arithmetically $\beta$-mixing product array. -/
theorem IsArithmeticBetaMixing.snd {E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
    [∀ T, IsProbabilityMeasure (μ T)] {W₁₂ : ∀ T : ℕ, Fin T → Ω T → E₁ × E₂}
    (hmix : IsArithmeticBetaMixing W₁₂ μ A γ p ζ) :
    IsArithmeticBetaMixing (fun T t ω ↦ (W₁₂ T t ω).2) μ A γ p ζ :=
  hmix.comp_measurable fun _ _ ↦ measurable_snd

/-- Additive-regression transfer: if `(X, ε)` satisfies `IsArithmeticBetaMixing` and each spatial
slice `mStar (rescaledTime T t)` is measurable, then `(X, mStar + ε)` satisfies
`IsArithmeticBetaMixing` with the same parameters `(A, γ, p, ζ)`. -/
theorem IsArithmeticBetaMixing.pair_add_of_pair {ℋ : Type*} [MeasurableSpace ℋ]
    [∀ T, IsProbabilityMeasure (μ T)]
    {X : ∀ T : ℕ, Fin T → Ω T → ℋ} {ε : ∀ T : ℕ, Fin T → Ω T → ℝ}
    (hmix : IsArithmeticBetaMixing (fun T t ω ↦ (X T t ω, ε T t ω)) μ A γ p ζ)
    {mStar : ℝ → ℋ → ℝ}
    (hm : ∀ (T : ℕ) (t : Fin T), Measurable fun x : ℋ ↦ mStar (rescaledTime T t) x) :
    IsArithmeticBetaMixing
      (fun T t ω ↦ (X T t ω, mStar (rescaledTime T t) (X T t ω) + ε T t ω)) μ A γ p ζ :=
  hmix.comp_measurable (Φ := fun T t p ↦ (p.1, mStar (rescaledTime T t) p.1 + p.2)) fun T t ↦
    measurable_fst.prodMk (((hm T t).comp measurable_fst).add measurable_snd)

/-- Any measurable triangular array with mutually independent coordinates in each row satisfies
`IsArithmeticBetaMixing` (with `β(k) = 0` for all `k ≥ 1`). -/
theorem IsArithmeticBetaMixing.of_iIndepFun [∀ T, IsProbabilityMeasure (μ T)]
    (hW : ∀ (T : ℕ) (t : Fin T), Measurable (W T t))
    (hindep : ∀ T : ℕ, iIndepFun (W T) (μ T)) :
    IsArithmeticBetaMixing W μ 1 3 4 1 where
  measurable_W := hW
  A_pos := zero_lt_one
  two_lt_γ := by norm_num
  two_lt_p := by norm_num
  ζ_gt := by norm_num
  beta_le k hk := by
    rw [arrayBetaMixing_eq_zero_of_iIndepFun hW hindep hk, one_mul]
    exact Real.rpow_nonneg (Nat.cast_nonneg k) (-3)
  summable_beta := by
    have hzero : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (1 : ℝ) *
        (arrayBetaMixing W μ (k + 1)) ^ (1 - 2 / (4 : ℝ))) = 0 := by
      ext k
      rw [arrayBetaMixing_eq_zero_of_iIndepFun hW hindep (Nat.succ_le_succ (Nat.zero_le k)),
        Real.zero_rpow (by norm_num), mul_zero, Pi.zero_apply]
    rw [hzero]
    exact summable_zero

end ArithmeticBetaMixingAPI

/-! ### 2. Centered Empirical CDF Numerator `nwZTerm` and `nwZ` -/

section NumeratorDefs

variable {ℋ : Type*} [PseudoMetricSpace ℋ]

/-- Single-observation centered spatial-kernel indicator term
`Z_{a,t,T}(y, x) = K_{h,2}(dist x X_a) * (1_{Y_a ≤ y} - F)`. -/
def nwZTerm (K₂ : ℝ → ℝ) (h : ℝ) (x Xa : ℋ) (Ya y F : ℝ) : ℝ :=
  scaledKernel K₂ h (dist x Xa) * ((if Ya ≤ y then (1 : ℝ) else 0) - F)

/-- Definitional unfolding of `nwZTerm`. -/
theorem nwZTerm_def (K₂ : ℝ → ℝ) (h : ℝ) (x Xa : ℋ) (Ya y F : ℝ) :
    nwZTerm K₂ h x Xa Ya y F =
      scaledKernel K₂ h (dist x Xa) * ((if Ya ≤ y then (1 : ℝ) else 0) - F) := by
  rfl

/-- Evaluation of `nwZTerm`. -/
@[simp, grind =]
theorem nwZTerm_apply (K₂ : ℝ → ℝ) (h : ℝ) (x Xa : ℋ) (Ya y F : ℝ) :
    nwZTerm K₂ h x Xa Ya y F =
      scaledKernel K₂ h (dist x Xa) * ((if Ya ≤ y then (1 : ℝ) else 0) - F) := by
  rfl

/-- Pointwise bound `|nwZTerm K₂ h x Xa Ya y F| ≤ scaledKernel K₂ h (dist x Xa)` when `F ∈ [0, 1]`
and `K₂ ≥ 0`. -/
theorem abs_nwZTerm_le {K₂ : ℝ → ℝ} (hK₂ : ∀ v, 0 ≤ K₂ v) (h : ℝ) (x Xa : ℋ) (Ya y : ℝ)
    {F : ℝ} (hF0 : 0 ≤ F) (hF1 : F ≤ 1) :
    |nwZTerm K₂ h x Xa Ya y F| ≤ scaledKernel K₂ h (dist x Xa) := by
  have hKnn : 0 ≤ scaledKernel K₂ h (dist x Xa) := by rw [scaledKernel_apply]; exact hK₂ _
  rw [nwZTerm_apply, abs_mul, abs_of_nonneg hKnn]
  refine mul_le_of_le_one_right hKnn ?_
  by_cases hY : Ya ≤ y <;> simp only [hY, ↓reduceIte, abs_le] <;> constructor <;> linarith

/-- Normalized empirical CDF numerator
`Z_{t,T}(y, x) = (1 / (T * h * φh)) * ∑_{a < T} K_{h,1}(u - (a+1)/T) * Z_{a,t,T}(y, x)`. -/
def nwZ (K₁ K₂ : ℝ → ℝ) (h φh : ℝ) {T : ℕ} (X : Fin T → ℋ) (Y : Fin T → ℝ)
    (u : ℝ) (x : ℋ) (y F : ℝ) : ℝ :=
  (1 / ((T : ℝ) * h * φh)) * ∑ a : Fin T,
    scaledKernel K₁ h (u - rescaledTime T a) * nwZTerm K₂ h x (X a) (Y a) y F

/-- Definitional unfolding of `nwZ`. -/
theorem nwZ_def (K₁ K₂ : ℝ → ℝ) (h φh : ℝ) {T : ℕ} (X : Fin T → ℋ) (Y : Fin T → ℝ)
    (u : ℝ) (x : ℋ) (y F : ℝ) :
    nwZ K₁ K₂ h φh X Y u x y F = (1 / ((T : ℝ) * h * φh)) * ∑ a : Fin T,
      scaledKernel K₁ h (u - rescaledTime T a) * nwZTerm K₂ h x (X a) (Y a) y F := by
  rfl

/-- Evaluation of `nwZ`. -/
@[simp, grind =]
theorem nwZ_apply (K₁ K₂ : ℝ → ℝ) (h φh : ℝ) {T : ℕ} (X : Fin T → ℋ) (Y : Fin T → ℝ)
    (u : ℝ) (x : ℋ) (y F : ℝ) :
    nwZ K₁ K₂ h φh X Y u x y F = (1 / ((T : ℝ) * h * φh)) * ∑ a : Fin T,
      scaledKernel K₁ h (u - rescaledTime T a) * nwZTerm K₂ h x (X a) (Y a) y F := by
  rfl

/-- Exact algebraic ratio `nwCdfSum - F = nwZ / nwJ` whenever `0 < nwDenomSum` and
`T * h * φh ≠ 0`. -/
theorem nwCdfSum_sub_eq_nwZ_div_nwJ {K₁ K₂ : ℝ → ℝ} {h φh : ℝ} {T : ℕ} {X : Fin T → ℋ}
    (Y : Fin T → ℝ) {u : ℝ} {x : ℋ} (hpos : 0 < nwDenomSum K₁ K₂ h X u x)
    (hscale : (T : ℝ) * h * φh ≠ 0) (y F : ℝ) :
    nwCdfSum K₁ K₂ h X Y u x y - F = nwZ K₁ K₂ h φh X Y u x y F / nwJ K₁ K₂ h φh X u x := by
  rw [nwCdfSum_sub_eq_div_nwJ Y hpos hscale y F, nwZ_def]
  congr 2
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [nwZTerm_def, mul_assoc]

end NumeratorDefs

/-! ### 3. Reusable Finite Lag-Sum Bounds -/

section LagSums

private lemma sum_filter_lt_lag_le {T : ℕ} (S : Finset (Fin T)) (a : Fin T) (g : ℕ)
    {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k) (hsum : Summable fun k : ℕ ↦ w (k + 1)) :
    (∑ b ∈ S.filter (fun b : Fin T ↦ b.1 < a.1 ∧ g < a.1 - b.1),
        w (Int.natAbs ((a : ℤ) - (b : ℤ)))) ≤
      ∑' k : ℕ, if g ≤ k then w (k + 1) else 0 := by
  let f : Fin T → ℕ := fun b ↦ a.1 - b.1 - 1
  let G : ℕ → ℝ := fun k ↦ if g ≤ k then w (k + 1) else 0
  have hinj : Set.InjOn f (S.filter fun b : Fin T ↦ b.1 < a.1 ∧ g < a.1 - b.1) := by
    intro b₁ hb₁ b₂ hb₂ hfeq
    simp only [Finset.mem_coe, Finset.mem_filter] at hb₁ hb₂
    apply Fin.ext
    dsimp [f] at hfeq
    omega
  have heq : ∑ b ∈ S.filter (fun b : Fin T ↦ b.1 < a.1 ∧ g < a.1 - b.1),
        w (Int.natAbs ((a : ℤ) - (b : ℤ))) =
      ∑ b ∈ S.filter (fun b : Fin T ↦ b.1 < a.1 ∧ g < a.1 - b.1), G (f b) := by
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    simp only [Finset.mem_filter] at hb
    have h1 : Int.natAbs ((a.1 : ℤ) - (b.1 : ℤ)) = f b + 1 := by dsimp [f]; omega
    have h2 : g ≤ f b := by dsimp [f]; omega
    change w (Int.natAbs ((a.1 : ℤ) - (b.1 : ℤ))) = if g ≤ f b then w (f b + 1) else 0
    simp [h1, h2]
  rw [heq, ← Finset.sum_image hinj]
  have hsum_ite : Summable G :=
    Summable.of_nonneg_of_le (fun k ↦ by dsimp [G]; split_ifs <;> [exact hw _; exact le_rfl])
      (fun k ↦ by dsimp [G]; split_ifs <;> [exact le_rfl; exact hw _]) hsum
  exact hsum_ite.sum_le_tsum _ fun k _ ↦ by dsimp [G]; split_ifs <;> [exact hw _; exact le_rfl]

private lemma sum_filter_gt_lag_le {T : ℕ} (S : Finset (Fin T)) (a : Fin T) (g : ℕ)
    {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k) (hsum : Summable fun k : ℕ ↦ w (k + 1)) :
    (∑ b ∈ S.filter (fun b : Fin T ↦ a.1 < b.1 ∧ g < b.1 - a.1),
        w (Int.natAbs ((a : ℤ) - (b : ℤ)))) ≤
      ∑' k : ℕ, if g ≤ k then w (k + 1) else 0 := by
  let f : Fin T → ℕ := fun b ↦ b.1 - a.1 - 1
  let G : ℕ → ℝ := fun k ↦ if g ≤ k then w (k + 1) else 0
  have hinj : Set.InjOn f (S.filter fun b : Fin T ↦ a.1 < b.1 ∧ g < b.1 - a.1) := by
    intro b₁ hb₁ b₂ hb₂ hfeq
    simp only [Finset.mem_coe, Finset.mem_filter] at hb₁ hb₂
    apply Fin.ext
    dsimp [f] at hfeq
    omega
  have heq : ∑ b ∈ S.filter (fun b : Fin T ↦ a.1 < b.1 ∧ g < b.1 - a.1),
        w (Int.natAbs ((a : ℤ) - (b : ℤ))) =
      ∑ b ∈ S.filter (fun b : Fin T ↦ a.1 < b.1 ∧ g < b.1 - a.1), G (f b) := by
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    simp only [Finset.mem_filter] at hb
    have h1 : Int.natAbs ((a.1 : ℤ) - (b.1 : ℤ)) = f b + 1 := by dsimp [f]; omega
    have h2 : g ≤ f b := by dsimp [f]; omega
    change w (Int.natAbs ((a.1 : ℤ) - (b.1 : ℤ))) = if g ≤ f b then w (f b + 1) else 0
    simp [h1, h2]
  rw [heq, ← Finset.sum_image hinj]
  have hsum_ite : Summable G :=
    Summable.of_nonneg_of_le (fun k ↦ by dsimp [G]; split_ifs <;> [exact hw _; exact le_rfl])
      (fun k ↦ by dsimp [G]; split_ifs <;> [exact le_rfl; exact hw _]) hsum
  exact hsum_ite.sum_le_tsum _ fun k _ ↦ by dsimp [G]; split_ifs <;> [exact hw _; exact le_rfl]

private lemma sum_single_row_gt_lag_le {T : ℕ} (S : Finset (Fin T)) (a : Fin T) (g : ℕ)
    {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k) (hsum : Summable fun k : ℕ ↦ w (k + 1)) :
    (∑ b ∈ S.filter (fun b : Fin T ↦ g < Int.natAbs ((a : ℤ) - (b : ℤ))),
        w (Int.natAbs ((a : ℤ) - (b : ℤ)))) ≤
      2 * ∑' k : ℕ, if g ≤ k then w (k + 1) else 0 := by
  let S₁ := S.filter fun b : Fin T ↦ b.1 < a.1 ∧ g < a.1 - b.1
  let S₂ := S.filter fun b : Fin T ↦ a.1 < b.1 ∧ g < b.1 - a.1
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun b _ h1 h2 ↦ by omega
  have hunion : S.filter (fun b : Fin T ↦ g < Int.natAbs ((a : ℤ) - (b : ℤ))) = S₁ ∪ S₂ := by
    ext b
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hb, hgt⟩
      rcases lt_or_ge b.1 a.1 with hlt | hge
      · exact Or.inl ⟨hb, hlt, by omega⟩
      · exact Or.inr ⟨hb, by omega, by omega⟩
    · rintro (⟨hb, h1, h2⟩ | ⟨hb, h1, h2⟩) <;> exact ⟨hb, by omega⟩
  rw [hunion, Finset.sum_union hdisj]
  have h1 := sum_filter_lt_lag_le S a g hw hsum
  have h2 := sum_filter_gt_lag_le S a g hw hsum
  linarith

/-- Off-diagonal finite lag-sum bound on any subset `S : Finset (Fin T)`:
for `0 ≤ ζ` and nonnegative `w : ℕ → ℝ` with `∑_{k ≥ 1} k ^ ζ * w(k) < ∞`,
`∑_{a ∈ S} ∑_{b ∈ S, b ≠ a} w(|a - b|) ≤ 2 * |S| * ∑_{k ≥ 1} k ^ ζ * w(k)`. -/
theorem sum_offDiag_lag_le {T : ℕ} (S : Finset (Fin T)) {w : ℕ → ℝ} {ζ : ℝ}
    (hζ : 0 ≤ ζ) (hw : ∀ k, 0 ≤ w k)
    (hsum_ζ : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ ζ * w (k + 1)) :
    (∑ a ∈ S, ∑ b ∈ S.erase a, w (Int.natAbs ((a : ℤ) - (b : ℤ)))) ≤
      2 * (S.card : ℝ) * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ ζ * w (k + 1) := by
  have hw_le : ∀ k : ℕ, w (k + 1) ≤ ((k + 1 : ℕ) : ℝ) ^ ζ * w (k + 1) := fun k ↦ by
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    exact le_mul_of_one_le_left (hw _)
      (by simpa using Real.rpow_le_rpow zero_le_one hk1 hζ)
  have hsum_w : Summable (fun k : ℕ ↦ w (k + 1)) :=
    Summable.of_nonneg_of_le (fun k ↦ hw _) hw_le hsum_ζ
  have htsum_le : (∑' k : ℕ, w (k + 1)) ≤ ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ ζ * w (k + 1) :=
    hsum_w.tsum_le_tsum hw_le hsum_ζ
  have hrow : ∀ a ∈ S, (∑ b ∈ S.erase a, w (Int.natAbs ((a : ℤ) - (b : ℤ)))) ≤
      2 * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ ζ * w (k + 1) := fun a _ ↦ by
    have herase : S.erase a = S.filter (fun b : Fin T ↦ 0 < Int.natAbs ((a : ℤ) - (b : ℤ))) := by
      ext b; simp only [Finset.mem_erase, Finset.mem_filter]
      constructor
      · rintro ⟨hba, hb⟩; refine ⟨hb, ?_⟩
        have hne : b.1 ≠ a.1 := Fin.val_ne_of_ne hba
        change 0 < Int.natAbs ((a.1 : ℤ) - (b.1 : ℤ)); omega
      · rintro ⟨hb, hgt⟩; refine ⟨?_, hb⟩
        intro rfl; simp at hgt
    rw [herase]
    refine (sum_single_row_gt_lag_le S a 0 hw hsum_w).trans ?_
    simp only [Nat.zero_le, ↓reduceIte]
    linarith
  calc (∑ a ∈ S, ∑ b ∈ S.erase a, w (Int.natAbs ((a : ℤ) - (b : ℤ))))
      ≤ ∑ _ ∈ S, (2 * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ ζ * w (k + 1)) := Finset.sum_le_sum hrow
    _ = 2 * (S.card : ℝ) * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ ζ * w (k + 1) := by simp; ring

/-- Separated-pair finite lag-sum bound on any subset `S : Finset (Fin T)`:
for `1 ≤ g`, `0 ≤ ζ`, and nonnegative `w : ℕ → ℝ` with `∑_{k ≥ 1} k ^ ζ * w(k) < ∞`,
`∑_{a ∈ S} ∑_{b ∈ S, g < |a - b|} w(|a - b|) ≤ (2 * |S| / g ^ ζ) * ∑_{k ≥ 1} k ^ ζ * w(k)`. -/
theorem sum_far_lag_le {T : ℕ} (S : Finset (Fin T)) {g : ℕ} (hg : 1 ≤ g) {w : ℕ → ℝ} {ζ : ℝ}
    (hζ : 0 ≤ ζ) (hw : ∀ k, 0 ≤ w k)
    (hsum_ζ : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ ζ * w (k + 1)) :
    (∑ a ∈ S, ∑ b ∈ S.filter (fun b : Fin T ↦ g < Int.natAbs ((a : ℤ) - (b : ℤ))),
        w (Int.natAbs ((a : ℤ) - (b : ℤ)))) ≤
      (2 * (S.card : ℝ) / (g : ℝ) ^ ζ) * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ ζ * w (k + 1) := by
  have hg_pos : (0 : ℝ) < (g : ℝ) ^ ζ := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hg) ζ
  have hw_le : ∀ k : ℕ, w (k + 1) ≤ ((k + 1 : ℕ) : ℝ) ^ ζ * w (k + 1) := fun k ↦ by
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    exact le_mul_of_one_le_left (hw _) (by simpa using Real.rpow_le_rpow zero_le_one hk1 hζ)
  have hsum_w : Summable (fun k : ℕ ↦ w (k + 1)) :=
    Summable.of_nonneg_of_le (fun k ↦ hw _) hw_le hsum_ζ
  have hite_le : ∀ k : ℕ, (if g ≤ k then w (k + 1) else 0) ≤
      (1 / (g : ℝ) ^ ζ) * (((k + 1 : ℕ) : ℝ) ^ ζ * w (k + 1)) := fun k ↦ by
    split_ifs with hgk
    · have hpow : (g : ℝ) ^ ζ ≤ ((k + 1 : ℕ) : ℝ) ^ ζ :=
        Real.rpow_le_rpow (Nat.cast_nonneg g) (by exact_mod_cast (by omega : g ≤ k + 1)) hζ
      have hmul := mul_le_mul_of_nonneg_right hpow (hw (k + 1))
      exact (le_div_iff₀ hg_pos).mpr (by linarith) |>.trans_eq (one_div_mul_eq_div _ _).symm
    · exact mul_nonneg (by positivity)
        (mul_nonneg (Real.rpow_nonneg (by positivity) _) (hw _))
  have hsum_ite : Summable (fun k : ℕ ↦ if g ≤ k then w (k + 1) else 0) :=
    Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> [exact hw _; exact le_rfl])
      (fun k ↦ by split_ifs <;> [exact le_rfl; exact hw _]) hsum_w
  have htsum_le : (∑' k : ℕ, if g ≤ k then w (k + 1) else 0) ≤
      (1 / (g : ℝ) ^ ζ) * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ ζ * w (k + 1) :=
    (hsum_ite.tsum_le_tsum hite_le (hsum_ζ.mul_left _)).trans_eq (tsum_mul_left)
  have hrow : ∀ a ∈ S,
      (∑ b ∈ S.filter (fun b : Fin T ↦ g < Int.natAbs ((a : ℤ) - (b : ℤ))),
        w (Int.natAbs ((a : ℤ) - (b : ℤ)))) ≤
      (2 / (g : ℝ) ^ ζ) * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ ζ * w (k + 1) := fun a _ ↦
    (sum_single_row_gt_lag_le S a g hw hsum_w).trans (by
      have h2 := mul_le_mul_of_nonneg_left htsum_le zero_le_two
      exact h2.trans_eq (by ring))
  calc (∑ a ∈ S, ∑ b ∈ S.filter (fun b : Fin T ↦ g < Int.natAbs ((a : ℤ) - (b : ℤ))),
          w (Int.natAbs ((a : ℤ) - (b : ℤ))))
      ≤ ∑ _ ∈ S, ((2 / (g : ℝ) ^ ζ) * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ ζ * w (k + 1)) :=
        Finset.sum_le_sum hrow
    _ = (2 * (S.card : ℝ) / (g : ℝ) ^ ζ) * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ ζ * w (k + 1) := by
        simp; ring

/-- Weighted single-row off-diagonal lag-sum bound: for `0 ≤ ζ`, nonnegative weights `α : Fin T → ℝ`
bounded above by `M` (`0 ≤ M`), and nonnegative `w : ℕ → ℝ` with `∑_{k ≥ 1} k ^ ζ * w(k) < ∞`,
`∑_{a ∈ S} ∑_{b ∈ S, b ≠ a} α a * α b * w(|a - b|)` is bounded by
`2 * M * (∑_{a ∈ S} α a) * ∑_{k ≥ 1} k ^ ζ * w(k)`. -/
theorem sum_weighted_offDiag_lag_le {T : ℕ} (S : Finset (Fin T)) {α : Fin T → ℝ} {M : ℝ}
    (hα_nn : ∀ a ∈ S, 0 ≤ α a) (hα_le : ∀ a ∈ S, α a ≤ M) (hM : 0 ≤ M)
    {w : ℕ → ℝ} {ζ : ℝ} (hζ : 0 ≤ ζ) (hw : ∀ k, 0 ≤ w k)
    (hsum_ζ : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ ζ * w (k + 1)) :
    (∑ a ∈ S, ∑ b ∈ S.erase a, α a * α b * w (Int.natAbs ((a : ℤ) - (b : ℤ)))) ≤
      2 * M * (∑ a ∈ S, α a) * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ ζ * w (k + 1) := by
  have hw_le : ∀ k : ℕ, w (k + 1) ≤ ((k + 1 : ℕ) : ℝ) ^ ζ * w (k + 1) := fun k ↦ by
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    exact le_mul_of_one_le_left (hw _) (by simpa using Real.rpow_le_rpow zero_le_one hk1 hζ)
  have hsum_w : Summable (fun k : ℕ ↦ w (k + 1)) :=
    Summable.of_nonneg_of_le (fun k ↦ hw _) hw_le hsum_ζ
  have htsum_le : (∑' k : ℕ, w (k + 1)) ≤ ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ ζ * w (k + 1) :=
    hsum_w.tsum_le_tsum hw_le hsum_ζ
  have hrow : ∀ a ∈ S,
      (∑ b ∈ S.erase a, α a * α b * w (Int.natAbs ((a : ℤ) - (b : ℤ)))) ≤
        α a * (2 * M * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ ζ * w (k + 1)) := fun a ha ↦ by
    have h1 : (∑ b ∈ S.erase a, α a * α b * w (Int.natAbs ((a : ℤ) - (b : ℤ)))) ≤
        ∑ b ∈ S.erase a, (α a * M) * w (Int.natAbs ((a : ℤ) - (b : ℤ))) := by
      refine Finset.sum_le_sum fun b hb ↦ ?_
      have hbS : b ∈ S := Finset.mem_of_mem_erase hb
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hα_le b hbS) (hα_nn a ha)) (hw _)
    rw [← Finset.mul_sum] at h1
    have herase : S.erase a = S.filter (fun b : Fin T ↦ 0 < Int.natAbs ((a : ℤ) - (b : ℤ))) := by
      ext b; simp only [Finset.mem_erase, Finset.mem_filter]
      constructor
      · rintro ⟨hba, hb⟩; refine ⟨hb, ?_⟩
        have hne : b.1 ≠ a.1 := Fin.val_ne_of_ne hba
        change 0 < Int.natAbs ((a.1 : ℤ) - (b.1 : ℤ)); omega
      · rintro ⟨hb, hgt⟩; exact ⟨fun h ↦ by subst h; simp at hgt, hb⟩
    have h2 : (∑ b ∈ S.erase a, w (Int.natAbs ((a : ℤ) - (b : ℤ)))) ≤
        2 * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ ζ * w (k + 1) := by
      rw [herase]
      refine (sum_single_row_gt_lag_le S a 0 hw hsum_w).trans ?_
      simp only [Nat.zero_le, ↓reduceIte]; linarith
    calc (∑ b ∈ S.erase a, α a * α b * w (Int.natAbs ((a : ℤ) - (b : ℤ))))
        ≤ (α a * M) * ∑ b ∈ S.erase a, w (Int.natAbs ((a : ℤ) - (b : ℤ))) := h1
      _ ≤ (α a * M) * (2 * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ ζ * w (k + 1)) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (hα_nn a ha) hM)
      _ = α a * (2 * M * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ ζ * w (k + 1)) := by ring
  calc (∑ a ∈ S, ∑ b ∈ S.erase a, α a * α b * w (Int.natAbs ((a : ℤ) - (b : ℤ))))
      ≤ ∑ a ∈ S, α a * (2 * M * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ ζ * w (k + 1)) :=
        Finset.sum_le_sum hrow
    _ = (∑ a ∈ S, α a) * (2 * M * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ ζ * w (k + 1)) :=
        (Finset.sum_mul _ _ _).symm
    _ = 2 * M * (∑ a ∈ S, α a) * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ ζ * w (k + 1) := by ring

end LagSums

/-! ### 4. Asymptotic Stochastic Order `O_P` and `o_P` along `T → ∞` -/

section AsymptoticStochasticOrder

/-- Asymptotic stochastic boundedness `X_T = O_P(a_T)` along `T → ∞`: for every `ε > 0`, there
exist `C > 0` and a sample-size threshold `T₀` (`∀ᶠ T in atTop`) such that
`(μ T).real {ω | C * |a T| < |X T ω|} < ε`. -/
def IsAsymptoticBigOInProbability {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    (μ : ∀ T : ℕ, Measure (Ω T)) (X : ∀ T : ℕ, Ω T → ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in atTop,
    (μ T).real {ω | C * |a T| < |X T ω|} < ε

/-- Definitional unfolding of `IsAsymptoticBigOInProbability`. -/
theorem isAsymptoticBigOInProbability_def {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    (μ : ∀ T : ℕ, Measure (Ω T)) (X : ∀ T : ℕ, Ω T → ℝ) (a : ℕ → ℝ) :
    IsAsymptoticBigOInProbability μ X a = (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in atTop,
      (μ T).real {ω | C * |a T| < |X T ω|} < ε) := by
  rfl

/-- Characterization of `IsAsymptoticBigOInProbability`. -/
@[simp, grind =]
theorem isAsymptoticBigOInProbability_iff {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {μ : ∀ T : ℕ, Measure (Ω T)} {X : ∀ T : ℕ, Ω T → ℝ} {a : ℕ → ℝ} :
    IsAsymptoticBigOInProbability μ X a ↔ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in atTop,
      (μ T).real {ω | C * |a T| < |X T ω|} < ε := Iff.rfl

/-- Uniform asymptotic stochastic boundedness across a row-indexed parameter family `ι T`:
for every `ε > 0`, a single constant `C > 0` and threshold `T₀` control all `i : ι T`. -/
def IsUniformBigOInProbability {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {ι : ℕ → Type*} (μ : ∀ T : ℕ, Measure (Ω T))
    (X : ∀ T : ℕ, ι T → Ω T → ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in atTop, ∀ i : ι T,
    (μ T).real {ω | C * |a T| < |X T i ω|} < ε

/-- Definitional unfolding of `IsUniformBigOInProbability`. -/
theorem isUniformBigOInProbability_def {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {ι : ℕ → Type*} (μ : ∀ T : ℕ, Measure (Ω T))
    (X : ∀ T : ℕ, ι T → Ω T → ℝ) (a : ℕ → ℝ) :
    IsUniformBigOInProbability μ X a = (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in atTop,
      ∀ i : ι T, (μ T).real {ω | C * |a T| < |X T i ω|} < ε) := by
  rfl

/-- Characterization of `IsUniformBigOInProbability`. -/
@[simp, grind =]
theorem isUniformBigOInProbability_iff {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {ι : ℕ → Type*} {μ : ∀ T : ℕ, Measure (Ω T)}
    {X : ∀ T : ℕ, ι T → Ω T → ℝ} {a : ℕ → ℝ} :
    IsUniformBigOInProbability μ X a ↔ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in atTop,
      ∀ i : ι T, (μ T).real {ω | C * |a T| < |X T i ω|} < ε := Iff.rfl

/-- Asymptotic convergence in probability `X_T = o_P(a_T)` along `T → ∞`. -/
def IsLittleOInProbability {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    (μ : ∀ T : ℕ, Measure (Ω T)) (X : ∀ T : ℕ, Ω T → ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun T : ℕ ↦ (μ T).real {ω | ε * |a T| < |X T ω|}) atTop (𝓝 0)

/-- Characterization of `IsLittleOInProbability`. -/
@[simp, grind =]
theorem isLittleOInProbability_iff {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {μ : ∀ T : ℕ, Measure (Ω T)} {X : ∀ T : ℕ, Ω T → ℝ} {a : ℕ → ℝ} :
    IsLittleOInProbability μ X a ↔ ∀ ε : ℝ, 0 < ε →
      Tendsto (fun T : ℕ ↦ (μ T).real {ω | ε * |a T| < |X T ω|}) atTop (𝓝 0) := Iff.rfl

/-- Any uniform `L¹` expectation bound `𝔼[|X_{T,i}|] ≤ C₀ * |a_T|` eventually implies
`IsUniformBigOInProbability` by Markov's inequality. -/
theorem isUniformBigOInProbability_of_eventually_integral_abs_le
    {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)] {ι : ℕ → Type*}
    {μ : ∀ T : ℕ, Measure (Ω T)} [∀ T, IsFiniteMeasure (μ T)]
    {X : ∀ T : ℕ, ι T → Ω T → ℝ} {a : ℕ → ℝ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hint : ∀ᶠ T in atTop, ∀ i : ι T, Integrable (X T i) (μ T))
    (hle : ∀ᶠ T in atTop, ∀ i : ι T, ∫ ω, |X T i ω| ∂(μ T) ≤ C₀ * |a T|) :
    IsUniformBigOInProbability μ X a := by
  intro ε hε
  let C : ℝ := (C₀ + 1) / (ε / 2)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [hint, hle] with T hT_int hT_le i
  rcases eq_or_lt_of_le (abs_nonneg (a T)) with ha0 | ha_pos
  · have hzero : ∫ ω, |X T i ω| ∂(μ T) ≤ 0 := by simpa [← ha0] using hT_le i
    have hae0 : (fun ω ↦ |X T i ω|) =ᵐ[μ T] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (hT_int i).abs).mp (le_antisymm hzero (integral_nonneg fun _ ↦ abs_nonneg _))
    have hsub : {ω | C * |a T| < |X T i ω|} ⊆ {ω | |X T i ω| ≠ 0} := fun ω hω ↦ by
      have hω' : C * |a T| < |X T i ω| := hω
      rw [← ha0, mul_zero] at hω'; exact hω'.ne'
    have hnull : (μ T) {ω | C * |a T| < |X T i ω|} = 0 :=
      measure_mono_null hsub (ae_iff.mp hae0)
    simpa [Measure.real, hnull] using hε
  · have hCa_pos : 0 < C * |a T| := mul_pos hC_pos ha_pos
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (hT_int i).abs (C * |a T|)
    have hstrict_sub : {ω | C * |a T| < |X T i ω|} ⊆ {ω | C * |a T| ≤ |X T i ω|} :=
      fun ω (hω : C * |a T| < |X T i ω|) ↦ show C * |a T| ≤ |X T i ω| from le_of_lt hω
    have h1 : (C * |a T|) * (μ T).real {ω | C * |a T| < |X T i ω|} ≤ C₀ * |a T| :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hstrict_sub) hCa_pos.le).trans
        (hmarkov.trans (hT_le i))
    have h2 : (μ T).real {ω | C * |a T| < |X T i ω|} ≤ C₀ / C := by
      rw [le_div_iff₀ hC_pos]
      exact le_of_mul_le_mul_right
        (by linarith [h1] : (μ T).real {ω | C * |a T| < |X T i ω|} * C * |a T| ≤ C₀ * |a T|)
        ha_pos
    have h3 : C₀ / C ≤ ε / 2 := by
      dsimp [C]
      rw [div_div_eq_mul_div, div_le_iff₀ (by linarith : (0 : ℝ) < C₀ + 1)]
      nlinarith
    linarith

end AsymptoticStochasticOrder

end Papers.arxiv_2504_06453

end
