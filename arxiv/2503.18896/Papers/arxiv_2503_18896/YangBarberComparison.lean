module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Delong, Selim Gatti, Mario V.
   Wüthrich, "Calibration Bands for Mean Estimates within the Exponential Dispersion Family",
   arXiv:2503.18896, https://arxiv.org/abs/2503.18896. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_18896.ContinuousBands
import PaperLib.Statistics.IsotonicRegression.MinMax
import Mathlib.Data.Fin.Rev
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Quantile

/-!
# Comparison with Yang–Barber's Isotonic Calibration Bands

This module formalizes Yang–Barber's sub-Gaussian isotonic calibration bands on `Fin n`, proves the
strict-jump argmin/argmax characterization of isotonic partial-mean penalized objectives, derives
level-set partial-mean inequalities for unweighted isotonic regression, bounds standard Gaussian
quantiles by sub-Gaussian concentration radii, and establishes that the Normal EDF calibration
bands over `fullOrderedPairs n` are pointwise at least as narrow as Yang–Barber's bands while
transferring simultaneous `1 - α` coverage for `arXiv:2503.18896` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2503.18896».isotonicPartialMean`, `yangBarberLowerBand`, `yangBarberUpperBand`,
  `two_mul_card_fullOrderedPairs`, `yangBarberLowerBand_eq_coe_sup'`,
  `yangBarberUpperBand_eq_coe_inf'`: isotonic partial averages and Yang–Barber calibration bands.
* `Papers.«arxiv-2503.18896».exists_isotonicPartialMean_add_div_sqrt_isMin`,
  `exists_isotonicPartialMean_sub_div_sqrt_isMax`: attainment of penalized isotonic partial-mean
  extrema at strict-jump (or boundary) indices.
* `Papers.«arxiv-2503.18896».weightedPartialMean_le_isotonicPartialMean`,
  `isotonicPartialMean_le_weightedPartialMean`: raw-to-isotonic partial-mean inequalities at
  strict-jump or boundary indices.
* `Papers.«arxiv-2503.18896».neg_quantile_gaussianReal_le_sqrt_two_log`,
  `quantile_gaussianReal_one_sub_le_sqrt_two_log`: standard Gaussian quantile vs. `√(2 log(1 / δ))`.
* `Papers.«arxiv-2503.18896».yangBarberLowerBand_le_normalEDF_calibrationLowerBand`,
  `normalEDF_calibrationUpperBand_le_yangBarberUpperBand`, `yangBarberBand_coverage`,
  `normalEDF_and_yangBarber_band_coverage`: pointwise tightness of Normal EDF bands over
  Yang–Barber bands and simultaneous `1 - α` coverage.

## Source correspondence

* Section 5.3, `\label{L_i YB}`, `\label{U_i YB}` (`Manuscript_ArXiv.tex`, lines 584–605):
  `isotonicPartialMean`, `two_mul_card_fullOrderedPairs`, `yangBarberLowerBand`,
  `yangBarberUpperBand`, `yangBarberBand_coverage`.
* Section 5.3, Theorem 5.4, `\label{our bands better}` and Appendix proof (`Manuscript_ArXiv.tex`,
  lines 613–624, 1887–1914): `exists_isotonicPartialMean_add_div_sqrt_isMin`,
  `exists_isotonicPartialMean_sub_div_sqrt_isMax`, `weightedPartialMean_le_isotonicPartialMean`,
  `isotonicPartialMean_le_weightedPartialMean`, `neg_quantile_gaussianReal_le_sqrt_two_log`,
  `yangBarberLowerBand_le_normalEDF_calibrationLowerBand`,
  `normalEDF_calibrationUpperBand_le_yangBarberUpperBand`,
  `normalEDF_and_yangBarber_band_coverage`.

-/

public section

namespace Papers.arxiv_2503_18896

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

private lemma card_Icc_fin_real {n : ℕ} {j k : Fin n} (hjk : j ≤ k) :
    ((Finset.Icc j k).card : ℝ) = (k.1 : ℝ) - (j.1 : ℝ) + 1 := by
  have hjle : j.1 ≤ k.1 := Fin.le_def.mp hjk
  rw [Fin.card_Icc, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring

private lemma aggVolume_ones_eq {n : ℕ} {j k : Fin n} (hjk : j ≤ k) :
    aggVolume (fun _ : Fin n ↦ (1 : ℝ)) j k = (k.1 : ℝ) - (j.1 : ℝ) + 1 := by
  rw [aggVolume_def, Finset.sum_const, nsmul_eq_mul, mul_one, card_Icc_fin_real hjk]

/-! ### Isotonic Partial Means and Yang–Barber Calibration Bands -/

/-- Unweighted partial average `Z^{Iso}_{j:k}` of `isotonicMeanEstimator y (fun _ ↦ 1)` over
`Finset.Icc j k`. -/
noncomputable def isotonicPartialMean {n : ℕ} (y : Fin n → ℝ) (j k : Fin n) : ℝ :=
  weightedPartialMean (fun _ ↦ 1) (isotonicMeanEstimator y (fun _ ↦ 1)) j k

lemma isotonicPartialMean_def {n : ℕ} (y : Fin n → ℝ) (j k : Fin n) :
    isotonicPartialMean y j k =
      weightedPartialMean (fun _ ↦ 1) (isotonicMeanEstimator y (fun _ ↦ 1)) j k := by rfl

/-- Explicit arithmetic-mean formula for `isotonicPartialMean y j k` when `j ≤ k`. -/
theorem isotonicPartialMean_eq_of_le {n : ℕ} (y : Fin n → ℝ) {j k : Fin n} (hjk : j ≤ k) :
    isotonicPartialMean y j k =
      (1 / ((k.1 : ℝ) - (j.1 : ℝ) + 1)) *
        ∑ i ∈ Finset.Icc j k, isotonicMeanEstimator y (fun _ ↦ 1) i := by
  rw [isotonicPartialMean_def, weightedPartialMean_def, aggVolume_ones_eq hjk]
  simp only [one_mul]

/-- Twice the cardinality of `fullOrderedPairs n` in `ℝ` equals `n ^ 2 + n`. -/
theorem two_mul_card_fullOrderedPairs (n : ℕ) :
    2 * ((fullOrderedPairs n).card : ℝ) = (n : ℝ) ^ 2 + n := by
  have hdiv : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
  have hcast : (2 * (fullOrderedPairs n).card : ℝ) = (n * (n + 1) : ℕ) := by
    rw [card_fullOrderedPairs]; exact_mod_cast hdiv
  push_cast at hcast ⊢; linarith

/-- Yang–Barber simultaneous lower calibration band `L^{α, YB}_{Y, i}` in `EReal` over
`fullOrderedPairs n` at `δ = α / (2 * |(fullOrderedPairs n)|)`. -/
noncomputable def yangBarberLowerBand {n : ℕ} (r y : Fin n → ℝ) (σ α : ℝ) (i : Fin n) : EReal :=
  ((fullOrderedPairs n).filter fun p ↦ r p.2 ≤ r i).sup fun p ↦
    ((isotonicPartialMean y p.1 p.2 -
      √(2 * σ ^ 2 * Real.log (1 / (α / (2 * ((fullOrderedPairs n).card : ℝ))))) /
        √((p.2.1 : ℝ) - (p.1.1 : ℝ) + 1) : ℝ) : EReal)

lemma yangBarberLowerBand_def {n : ℕ} (r y : Fin n → ℝ) (σ α : ℝ) (i : Fin n) :
    yangBarberLowerBand r y σ α i =
      ((fullOrderedPairs n).filter fun p ↦ r p.2 ≤ r i).sup fun p ↦
        ((isotonicPartialMean y p.1 p.2 -
          √(2 * σ ^ 2 * Real.log (1 / (α / (2 * ((fullOrderedPairs n).card : ℝ))))) /
            √((p.2.1 : ℝ) - (p.1.1 : ℝ) + 1) : ℝ) : EReal) := by rfl

/-- Yang–Barber simultaneous upper calibration band `U^{α, YB}_{Y, i}` in `EReal` over
`fullOrderedPairs n` at `δ = α / (2 * |(fullOrderedPairs n)|)`. -/
noncomputable def yangBarberUpperBand {n : ℕ} (r y : Fin n → ℝ) (σ α : ℝ) (i : Fin n) : EReal :=
  ((fullOrderedPairs n).filter fun p ↦ r i ≤ r p.1).inf fun p ↦
    ((isotonicPartialMean y p.1 p.2 +
      √(2 * σ ^ 2 * Real.log (1 / (α / (2 * ((fullOrderedPairs n).card : ℝ))))) /
        √((p.2.1 : ℝ) - (p.1.1 : ℝ) + 1) : ℝ) : EReal)

lemma yangBarberUpperBand_def {n : ℕ} (r y : Fin n → ℝ) (σ α : ℝ) (i : Fin n) :
    yangBarberUpperBand r y σ α i =
      ((fullOrderedPairs n).filter fun p ↦ r i ≤ r p.1).inf fun p ↦
        ((isotonicPartialMean y p.1 p.2 +
          √(2 * σ ^ 2 * Real.log (1 / (α / (2 * ((fullOrderedPairs n).card : ℝ))))) /
            √((p.2.1 : ℝ) - (p.1.1 : ℝ) + 1) : ℝ) : EReal) := by rfl

/-- Real-valued `Finset.sup'` representation of `yangBarberLowerBand` (every slice contains
`(i, i)`). -/
theorem yangBarberLowerBand_eq_coe_sup' {n : ℕ} (r y : Fin n → ℝ) (σ α : ℝ) (i : Fin n) :
    yangBarberLowerBand r y σ α i =
      ((((fullOrderedPairs n).filter fun p ↦ r p.2 ≤ r i).sup'
        ⟨(i, i), Finset.mem_filter.mpr ⟨mem_fullOrderedPairs_iff.mpr le_rfl, le_rfl⟩⟩ fun p ↦
          isotonicPartialMean y p.1 p.2 -
            √(2 * σ ^ 2 * Real.log (1 / (α / ((n : ℝ) ^ 2 + n)))) /
              √((p.2.1 : ℝ) - (p.1.1 : ℝ) + 1) : ℝ) : EReal) := by
  rw [yangBarberLowerBand_def, ← two_mul_card_fullOrderedPairs]
  let hne : ((fullOrderedPairs n).filter fun p ↦ r p.2 ≤ r i).Nonempty :=
    ⟨(i, i), Finset.mem_filter.mpr ⟨mem_fullOrderedPairs_iff.mpr le_rfl, le_rfl⟩⟩
  rw [← Finset.sup'_eq_sup hne]
  refine (Finset.apply_sup'_eq_sup'_comp hne Real.toEReal fun a b ↦ ?_).symm
  rcases le_total a b with h | h
  · rw [sup_of_le_right h, sup_of_le_right (EReal.coe_le_coe_iff.mpr h)]
  · rw [sup_of_le_left h, sup_of_le_left (EReal.coe_le_coe_iff.mpr h)]

/-- Real-valued `Finset.inf'` representation of `yangBarberUpperBand` (every slice contains
`(i, i)`). -/
theorem yangBarberUpperBand_eq_coe_inf' {n : ℕ} (r y : Fin n → ℝ) (σ α : ℝ) (i : Fin n) :
    yangBarberUpperBand r y σ α i =
      ((((fullOrderedPairs n).filter fun p ↦ r i ≤ r p.1).inf'
        ⟨(i, i), Finset.mem_filter.mpr ⟨mem_fullOrderedPairs_iff.mpr le_rfl, le_rfl⟩⟩ fun p ↦
          isotonicPartialMean y p.1 p.2 +
            √(2 * σ ^ 2 * Real.log (1 / (α / ((n : ℝ) ^ 2 + n)))) /
              √((p.2.1 : ℝ) - (p.1.1 : ℝ) + 1) : ℝ) : EReal) := by
  rw [yangBarberUpperBand_def, ← two_mul_card_fullOrderedPairs]
  let hne : ((fullOrderedPairs n).filter fun p ↦ r i ≤ r p.1).Nonempty :=
    ⟨(i, i), Finset.mem_filter.mpr ⟨mem_fullOrderedPairs_iff.mpr le_rfl, le_rfl⟩⟩
  rw [← Finset.inf'_eq_inf hne]
  refine (Finset.apply_inf'_eq_inf'_comp hne Real.toEReal fun a b ↦ ?_).symm
  rcases le_total a b with h | h
  · rw [inf_of_le_left h, inf_of_le_left (EReal.coe_le_coe_iff.mpr h)]
  · rw [inf_of_le_right h, inf_of_le_right (EReal.coe_le_coe_iff.mpr h)]

/-! ### Strict-Jump Attainment of Penalized Isotonic Partial Means -/

private lemma exists_partialMean_add_div_sqrt_min {n : ℕ} {g : Fin n → ℝ} (hg : Monotone g)
    (j : Fin n) {τ : ℝ} (hτ : 0 < τ) :
    ∃ k : Fin n, j ≤ k ∧ (∀ hkn : k.1 + 1 < n, g k < g ⟨k.1 + 1, hkn⟩) ∧
      ∀ k' : Fin n, j ≤ k' →
        weightedPartialMean (fun _ ↦ 1) g j k + τ / √((k.1 : ℝ) - (j.1 : ℝ) + 1) ≤
          weightedPartialMean (fun _ ↦ 1) g j k' + τ / √((k'.1 : ℝ) - (j.1 : ℝ) + 1) := by
  let φ : Fin n → ℝ := fun k ↦
    weightedPartialMean (fun _ ↦ 1) g j k + τ / √((k.1 : ℝ) - (j.1 : ℝ) + 1)
  obtain ⟨k, hk_mem, hk_min⟩ :=
    Finset.exists_min_image (Finset.Ici j) φ ⟨j, Finset.mem_Ici.mpr le_rfl⟩
  have hjk : j ≤ k := Finset.mem_Ici.mp hk_mem
  refine ⟨k, hjk, fun hkn ↦ ?_, fun k' hk' ↦ hk_min k' (Finset.mem_Ici.mpr hk')⟩
  let kp : Fin n := ⟨k.1 + 1, hkn⟩
  have hkkp : k ≤ kp := Fin.le_def.mpr (Nat.le_succ k.1)
  refine lt_of_le_of_ne (hg hkkp) fun hgk ↦ ?_
  set c := g k
  have hgkp : g kp = c := hgk.symm
  have hminp : φ k ≤ φ kp := hk_min kp (Finset.mem_Ici.mpr (hjk.trans hkkp))
  rcases eq_or_lt_of_le hjk with rfl | hjlt
  · have hφ0 : φ j = c + τ := by
      simp only [φ, weightedPartialMean_self (v := fun _ ↦ 1) g one_ne_zero, sub_self, zero_add,
        Real.sqrt_one, div_one, c]
    have hpair : Finset.Icc j kp = {j, kp} := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, Fin.le_def,
        Fin.ext_iff, kp]; omega
    have hjne : j ≠ kp := fun h ↦ by have := congrArg Fin.val h; dsimp [kp] at this; omega
    have hlen : (kp.1 : ℝ) - (j.1 : ℝ) + 1 = 2 := by dsimp [kp]; push_cast; ring
    have hφ1 : φ kp = c + τ / √2 := by
      simp only [φ, weightedPartialMean_def, aggVolume_ones_eq hkkp, hlen, hpair, one_mul,
        Finset.sum_pair hjne, hgkp, c]
      ring
    have hlt2 : 1 < √2 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    linarith [div_lt_self hτ hlt2]
  · have hjlt_val : j.1 < k.1 := Fin.lt_def.mp hjlt
    let km : Fin n := ⟨k.1 - 1, by omega⟩
    have hjkm : j ≤ km := Fin.le_def.mpr (by dsimp [km]; omega)
    have hminm : φ k ≤ φ km := hk_min km (Finset.mem_Ici.mpr hjkm)
    set m : ℝ := (k.1 : ℝ) - (j.1 : ℝ) + 1
    have hm2 : 2 ≤ m := by
      dsimp [m]; have : (j.1 + 1 : ℝ) ≤ k.1 := by exact_mod_cast hjlt_val
      linarith
    have hm1_pos : 0 < m - 1 := by linarith
    have hm_pos : 0 < m := by linarith
    have hmp1_pos : 0 < m + 1 := by linarith
    have hIcc_k : Finset.Icc j k = insert k (Finset.Icc j km) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert, Fin.le_def, Fin.ext_iff, km]; omega
    have hk_notMem : k ∉ Finset.Icc j km := by
      simp only [Finset.mem_Icc, Fin.le_def, km]; omega
    have hIcc_kp : Finset.Icc j kp = insert kp (Finset.Icc j k) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert, Fin.le_def, Fin.ext_iff, kp]; omega
    have hkp_notMem : kp ∉ Finset.Icc j k := by
      simp only [Finset.mem_Icc, Fin.le_def, kp]; omega
    set S0 := ∑ r ∈ Finset.Icc j km, g r
    have hlenm : (km.1 : ℝ) - (j.1 : ℝ) + 1 = m - 1 := by
      dsimp [km, m]; rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    have hlenp : (kp.1 : ℝ) - (j.1 : ℝ) + 1 = m + 1 := by
      dsimp [kp, m]; push_cast; ring
    have hD_nonneg : 0 ≤ (m - 1) * c - S0 := by
      have hcard : ((Finset.Icc j km).card : ℝ) = m - 1 :=
        (card_Icc_fin_real hjkm).trans hlenm
      have hle : S0 ≤ ∑ _r ∈ Finset.Icc j km, c := Finset.sum_le_sum fun r hr ↦
        hg ((Finset.mem_Icc.mp hr).2.trans (Fin.le_def.mpr (by dsimp [km]; omega)))
      rw [Finset.sum_const, nsmul_eq_mul, hcard] at hle; linarith
    set D := (m - 1) * c - S0
    set um := 1 / √(m - 1); set u0 := 1 / √m; set up := 1 / √(m + 1)
    have hup_lt_u0 : up < u0 := one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr hm_pos)
      (Real.sqrt_lt_sqrt hm_pos.le (by linarith))
    have hu0_lt_um : u0 < um := one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr hm1_pos)
      (Real.sqrt_lt_sqrt hm1_pos.le (by linarith))
    have hum_sq : um ^ 2 = 1 / (m - 1) := by simp only [um, one_div_pow, Real.sq_sqrt hm1_pos.le]
    have hu0_sq : u0 ^ 2 = 1 / m := by simp only [u0, one_div_pow, Real.sq_sqrt hm_pos.le]
    have hup_sq : up ^ 2 = 1 / (m + 1) := by simp only [up, one_div_pow, Real.sq_sqrt hmp1_pos.le]
    have hS0_eq : S0 = (m - 1) * c - D := by simp [D]
    have hφm : φ km = c - D * um ^ 2 + τ * um := by
      simp only [φ, weightedPartialMean_def, aggVolume_ones_eq hjkm, hlenm, one_mul,
        div_eq_mul_one_div τ]
      change 1 / (m - 1) * S0 + τ * um = c - D * um ^ 2 + τ * um
      congr 1; rw [hS0_eq, hum_sq]; field_simp [hm1_pos.ne']
    have hφ0 : φ k = c - D * u0 ^ 2 + τ * u0 := by
      simp only [φ, weightedPartialMean_def, aggVolume_ones_eq hjk, one_mul, div_eq_mul_one_div τ]
      rw [hIcc_k, Finset.sum_insert hk_notMem]
      change 1 / m * (c + S0) + τ * u0 = c - D * u0 ^ 2 + τ * u0
      congr 1; rw [hS0_eq, hu0_sq]; field_simp [hm_pos.ne']; ring
    have hφp : φ kp = c - D * up ^ 2 + τ * up := by
      simp only [φ, weightedPartialMean_def, aggVolume_ones_eq (hjk.trans hkkp), hlenp, one_mul,
        div_eq_mul_one_div τ]
      rw [hIcc_kp, Finset.sum_insert hkp_notMem, hIcc_k, Finset.sum_insert hk_notMem, hgkp]
      change 1 / (m + 1) * (c + (c + S0)) + τ * up = c - D * up ^ 2 + τ * up
      congr 1; rw [hS0_eq, hup_sq]; field_simp [hmp1_pos.ne']; ring
    have hid : (um - u0) * (φ k - φ kp) + (u0 - up) * (φ k - φ km) =
        D * ((um - u0) * (u0 - up) * (um - up)) := by rw [hφm, hφ0, hφp]; ring
    have hpos3 : 0 < (um - u0) * (u0 - up) * (um - up) :=
      mul_pos (mul_pos (sub_pos.mpr hu0_lt_um) (sub_pos.mpr hup_lt_u0))
        (sub_pos.mpr (hup_lt_u0.trans hu0_lt_um))
    have h1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu0_lt_um.le) (sub_nonpos.mpr hminp)
    have h2 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hup_lt_u0.le) (sub_nonpos.mpr hminm)
    have hD0 : D = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_left (by linarith [hid]) hpos3) hD_nonneg
    rw [hφ0, hφp, hD0] at hminp; simp only [zero_mul, sub_zero] at hminp
    linarith [mul_lt_mul_of_pos_left hup_lt_u0 hτ]

/-- For any `j : Fin n`, `y : Fin n → ℝ`, and `0 < τ`, the minimum over `k ≥ j` of
`isotonicPartialMean y j k + τ / √(k - j + 1)` is attained at some `k ≥ j` where either
`k.1 + 1 = n` or `μ̂ k < μ̂ ⟨k.1 + 1, _⟩`. -/
theorem exists_isotonicPartialMean_add_div_sqrt_isMin {n : ℕ} (j : Fin n) (y : Fin n → ℝ)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ k : Fin n, j ≤ k ∧
      (∀ hkn : k.1 + 1 < n,
        isotonicMeanEstimator y (fun _ ↦ 1) k <
          isotonicMeanEstimator y (fun _ ↦ 1) ⟨k.1 + 1, hkn⟩) ∧
      ∀ k' : Fin n, j ≤ k' →
        isotonicPartialMean y j k + τ / √((k.1 : ℝ) - (j.1 : ℝ) + 1) ≤
          isotonicPartialMean y j k' + τ / √((k'.1 : ℝ) - (j.1 : ℝ) + 1) :=
  exists_partialMean_add_div_sqrt_min (monotone_isotonicMeanEstimator y (fun _ ↦ 1)) j hτ

private lemma weightedPartialMean_rev_neg {n : ℕ} (g : Fin n → ℝ) {j k : Fin n} (hjk : j ≤ k) :
    weightedPartialMean (fun _ ↦ 1) (fun i ↦ -g i.rev) k.rev j.rev =
      -weightedPartialMean (fun _ ↦ 1) g j k := by
  have hrev : k.rev ≤ j.rev := Fin.rev_le_rev.mpr hjk
  have hlen : (j.rev.1 : ℝ) - (k.rev.1 : ℝ) + 1 = (k.1 : ℝ) - (j.1 : ℝ) + 1 := by
    have hj := j.isLt; have hk := k.isLt; have hle := Fin.le_def.mp hjk
    simp only [Fin.val_rev]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hsum : (∑ r ∈ Finset.Icc k.rev j.rev, -g r.rev) = -∑ i ∈ Finset.Icc j k, g i := by
    rw [Finset.sum_neg_distrib]; congr 1
    refine Finset.sum_equiv Fin.revPerm (fun r ↦ ?_) fun _ _ ↦ rfl
    simp only [Finset.mem_Icc, Fin.revPerm_apply, Fin.le_rev_iff, Fin.rev_le_iff, and_comm]
  rw [weightedPartialMean_def, weightedPartialMean_def, aggVolume_ones_eq hrev,
    aggVolume_ones_eq hjk, hlen]
  simp only [one_mul, hsum, mul_neg]

/-- Dual attainment: for any `k : Fin n`, `y : Fin n → ℝ`, and `0 < τ`, the maximum over `j ≤ k`
of `isotonicPartialMean y j k - τ / √(k - j + 1)` is attained at some `j ≤ k` where either
`j.1 = 0` or `μ̂ ⟨j.1 - 1, _⟩ < μ̂ j`. -/
theorem exists_isotonicPartialMean_sub_div_sqrt_isMax {n : ℕ} (k : Fin n) (y : Fin n → ℝ)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ j : Fin n, j ≤ k ∧
      (∀ hj0 : 0 < j.1,
        isotonicMeanEstimator y (fun _ ↦ 1) ⟨j.1 - 1, by omega⟩ <
          isotonicMeanEstimator y (fun _ ↦ 1) j) ∧
      ∀ j' : Fin n, j' ≤ k →
        isotonicPartialMean y j' k - τ / √((k.1 : ℝ) - (j'.1 : ℝ) + 1) ≤
          isotonicPartialMean y j k - τ / √((k.1 : ℝ) - (j.1 : ℝ) + 1) := by
  let g := isotonicMeanEstimator y (fun _ ↦ 1)
  have hg' : Monotone (fun i : Fin n ↦ -g i.rev) := fun a b hab ↦
    neg_le_neg (monotone_isotonicMeanEstimator y (fun _ ↦ 1) (Fin.rev_le_rev.mpr hab))
  obtain ⟨m, hkm, hjump, hmin⟩ := exists_partialMean_add_div_sqrt_min hg' k.rev hτ
  let j := m.rev
  have hjk : j ≤ k := Fin.rev_le_iff.mp hkm
  have hm_eq : m = j.rev := (Fin.rev_rev m).symm
  have hlen : ∀ a : Fin n, a ≤ k →
      (a.rev.1 : ℝ) - (k.rev.1 : ℝ) + 1 = (k.1 : ℝ) - (a.1 : ℝ) + 1 := fun a hak ↦ by
    have ha := a.isLt; have hk := k.isLt; have hle := Fin.le_def.mp hak
    simp only [Fin.val_rev]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  refine ⟨j, hjk, fun hj0 ↦ ?_, fun j' hj'k ↦ ?_⟩
  · have hmn : m.1 + 1 < n := by have := j.isLt; simp only [hm_eq, Fin.val_rev]; omega
    have hj_step := hjump hmn
    have hrev_idx : (⟨m.1 + 1, hmn⟩ : Fin n).rev = ⟨j.1 - 1, by omega⟩ := by
      ext; have := j.isLt; simp only [Fin.val_rev, hm_eq]; omega
    rw [hrev_idx, neg_lt_neg_iff] at hj_step; exact hj_step
  · have hstep := hmin j'.rev (Fin.rev_le_rev.mpr hj'k)
    rw [hm_eq, weightedPartialMean_rev_neg g hjk, weightedPartialMean_rev_neg g hj'k,
      hlen j hjk, hlen j' hj'k] at hstep
    simp only [isotonicPartialMean_def]; linarith

/-! ### Level-Set Partial-Mean Inequalities for Isotonic Regression -/

/-- Whenever `j ≤ k` and either `k.1 + 1 = n` or `μ̂ k < μ̂ ⟨k.1 + 1, _⟩`, the raw partial mean is
at most `isotonicPartialMean y j k`. -/
theorem weightedPartialMean_le_isotonicPartialMean {n : ℕ} {j k : Fin n} (hjk : j ≤ k)
    (y : Fin n → ℝ)
    (hjump : ∀ hkn : k.1 + 1 < n,
      isotonicMeanEstimator y (fun _ ↦ 1) k <
        isotonicMeanEstimator y (fun _ ↦ 1) ⟨k.1 + 1, hkn⟩) :
    weightedPartialMean (fun _ ↦ 1) y j k ≤ isotonicPartialMean y j k := by
  let w : Fin n → ℝ := fun _ ↦ 1
  have hw : ∀ i, 0 < w i := fun _ ↦ one_pos
  let x_dual : Fin n → (Fin n)ᵒᵈ := OrderDual.toDual ∘ id
  let f := ProbabilityTheory.antitoneLSE x_dual w y
  have hf_eq : isotonicMeanEstimator y w = f := by
    rw [isotonicMeanEstimator_def, ProbabilityTheory.isotoneLSE_eq_antitoneLSE_toDual]
  have hf_mono : Monotone f := hf_eq ▸ monotone_isotonicMeanEstimator y w
  have hL : Finset.Ici j ∈ ProbabilityTheory.inducedLowerSets x_dual :=
    ProbabilityTheory.mem_inducedLowerSets_iff.mpr fun a b hb hba ↦
      Finset.mem_Ici.mpr ((Finset.mem_Ici.mp hb).trans (OrderDual.toDual_le_toDual.mp hba))
  have hsum_le : ∑ m ∈ Finset.Icc j k, w m * y m ≤ ∑ m ∈ Finset.Icc j k, w m * f m := by
    rw [ProbabilityTheory.sum_eq_sum_image_inter_levelFinset f (Finset.Icc j k),
      ProbabilityTheory.sum_eq_sum_image_inter_levelFinset f (Finset.Icc j k)]
    refine Finset.sum_le_sum fun ξ _ ↦ ?_
    set S := Finset.Icc j k ∩ ProbabilityTheory.levelFinset f ξ
    rcases S.eq_empty_or_nonempty with hemp | ⟨m₀, hm₀⟩
    · simp [hemp]
    · obtain ⟨hm₀_Icc, hm₀_lvl⟩ := Finset.mem_inter.mp hm₀
      have hS_eq : S = Finset.Ici j ∩ ProbabilityTheory.levelFinset f ξ := by
        ext m; simp only [S, Finset.mem_inter, Finset.mem_Icc, Finset.mem_Ici,
          ProbabilityTheory.mem_levelFinset_iff]
        refine ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨hjm, hfm⟩ ↦ ⟨⟨hjm, ?_⟩, hfm⟩⟩
        by_contra! hkm
        have hkn : k.1 + 1 < n := by have := m.isLt; have := Fin.lt_def.mp hkm; omega
        let kp : Fin n := ⟨k.1 + 1, hkn⟩
        have hkpm : kp ≤ m := Fin.le_def.mpr (by have := Fin.lt_def.mp hkm; dsimp [kp]; omega)
        have hlt : f k < f kp := by rw [← hf_eq]; exact hjump hkn
        linarith [ProbabilityTheory.mem_levelFinset_iff.mp hm₀_lvl,
          hf_mono (Finset.mem_Icc.mp hm₀_Icc).2, hf_mono hkpm]
      have hwm := ProbabilityTheory.weightedMean_inter_levelFinset_antitoneLSE_le (z := y) hw hL
        ⟨m₀, hS_eq ▸ hm₀⟩
      rw [← hS_eq] at hwm
      have h1 := ProbabilityTheory.setWeight_mul_weightedMean hw y S
      have h2 : ProbabilityTheory.setWeight w S * ξ = ∑ m ∈ S, w m * f m := by
        rw [ProbabilityTheory.setWeight_def, Finset.sum_mul]
        exact Finset.sum_congr rfl fun m hm ↦ by
          rw [ProbabilityTheory.mem_levelFinset_iff.mp (Finset.mem_inter.mp hm).2]
      have hpos := (ProbabilityTheory.setWeight_pos hw ⟨m₀, hm₀⟩).le
      linarith [mul_le_mul_of_nonneg_left hwm hpos]
  rw [isotonicPartialMean_def, hf_eq, weightedPartialMean_def, weightedPartialMean_def]
  exact mul_le_mul_of_nonneg_left hsum_le
    (one_div_nonneg.mpr (aggVolume_pos hjk fun _ _ ↦ one_pos).le)

/-- Dual inequality: whenever `j ≤ k` and either `j.1 = 0` or `μ̂ ⟨j.1 - 1, _⟩ < μ̂ j`,
`isotonicPartialMean y j k` is at most the raw partial mean. -/
theorem isotonicPartialMean_le_weightedPartialMean {n : ℕ} {j k : Fin n} (hjk : j ≤ k)
    (y : Fin n → ℝ)
    (hjump : ∀ hj0 : 0 < j.1,
      isotonicMeanEstimator y (fun _ ↦ 1) ⟨j.1 - 1, by omega⟩ <
        isotonicMeanEstimator y (fun _ ↦ 1) j) :
    isotonicPartialMean y j k ≤ weightedPartialMean (fun _ ↦ 1) y j k := by
  let w : Fin n → ℝ := fun _ ↦ 1
  have hw : ∀ i, 0 < w i := fun _ ↦ one_pos
  let x_dual : Fin n → (Fin n)ᵒᵈ := OrderDual.toDual ∘ id
  let f := ProbabilityTheory.antitoneLSE x_dual w y
  have hf_eq : isotonicMeanEstimator y w = f := by
    rw [isotonicMeanEstimator_def, ProbabilityTheory.isotoneLSE_eq_antitoneLSE_toDual]
  have hf_mono : Monotone f := hf_eq ▸ monotone_isotonicMeanEstimator y w
  have hU : Finset.Iic k ∈ ProbabilityTheory.inducedUpperSets x_dual :=
    ProbabilityTheory.mem_inducedUpperSets_iff.mpr fun a b ha hba ↦
      Finset.mem_Iic.mpr ((OrderDual.toDual_le_toDual.mp hba).trans (Finset.mem_Iic.mp ha))
  have hsum_ge : ∑ m ∈ Finset.Icc j k, w m * f m ≤ ∑ m ∈ Finset.Icc j k, w m * y m := by
    rw [ProbabilityTheory.sum_eq_sum_image_inter_levelFinset f (Finset.Icc j k),
      ProbabilityTheory.sum_eq_sum_image_inter_levelFinset f (Finset.Icc j k)]
    refine Finset.sum_le_sum fun ξ _ ↦ ?_
    set S := Finset.Icc j k ∩ ProbabilityTheory.levelFinset f ξ
    rcases S.eq_empty_or_nonempty with hemp | ⟨m₀, hm₀⟩
    · simp [hemp]
    · obtain ⟨hm₀_Icc, hm₀_lvl⟩ := Finset.mem_inter.mp hm₀
      have hS_eq : S = Finset.Iic k ∩ ProbabilityTheory.levelFinset f ξ := by
        ext m; simp only [S, Finset.mem_inter, Finset.mem_Icc, Finset.mem_Iic,
          ProbabilityTheory.mem_levelFinset_iff]
        refine ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h2, h3⟩, fun ⟨hmk, hfm⟩ ↦ ⟨⟨?_, hmk⟩, hfm⟩⟩
        by_contra! hmj
        have hj0 : 0 < j.1 := by have := Fin.lt_def.mp hmj; omega
        let jm : Fin n := ⟨j.1 - 1, by omega⟩
        have hmjm : m ≤ jm := Fin.le_def.mpr (by have := Fin.lt_def.mp hmj; dsimp [jm]; omega)
        have hlt : f jm < f j := by rw [← hf_eq]; exact hjump hj0
        linarith [ProbabilityTheory.mem_levelFinset_iff.mp hm₀_lvl,
          hf_mono (Finset.mem_Icc.mp hm₀_Icc).1, hf_mono hmjm]
      have hwm := ProbabilityTheory.weightedMean_inter_levelFinset_antitoneLSE_ge (z := y) hw hU
        ⟨m₀, hS_eq ▸ hm₀⟩
      rw [← hS_eq] at hwm
      have h1 := ProbabilityTheory.setWeight_mul_weightedMean hw y S
      have h2 : ProbabilityTheory.setWeight w S * ξ = ∑ m ∈ S, w m * f m := by
        rw [ProbabilityTheory.setWeight_def, Finset.sum_mul]
        exact Finset.sum_congr rfl fun m hm ↦ by
          rw [ProbabilityTheory.mem_levelFinset_iff.mp (Finset.mem_inter.mp hm).2]
      have hpos := (ProbabilityTheory.setWeight_pos hw ⟨m₀, hm₀⟩).le
      linarith [mul_le_mul_of_nonneg_left hwm hpos]
  rw [isotonicPartialMean_def, hf_eq, weightedPartialMean_def, weightedPartialMean_def]
  exact mul_le_mul_of_nonneg_left hsum_ge
    (one_div_nonneg.mpr (aggVolume_pos hjk fun _ _ ↦ one_pos).le)

/-! ### Standard Gaussian Quantile vs. Sub-Gaussian Concentration Radius -/

/-- For every `δ ∈ (0, 1)`, `-(gaussianReal 0 1).quantile δ ≤ √(2 * log (1 / δ))`. -/
theorem neg_quantile_gaussianReal_le_sqrt_two_log {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    -(ProbabilityTheory.gaussianReal 0 1).quantile δ ≤ √(2 * Real.log (1 / δ)) := by
  have hsub_id : HasSubgaussianMGF id 1 (gaussianReal 0 1) :=
    ⟨integrable_exp_mul_gaussianReal, fun t ↦ by rw [mgf_id_gaussianReal]; simp⟩
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ.1 hδ.2)
  set ε := √(2 * Real.log (1 / δ))
  have htail := hsub_id.neg.measure_ge_le (Real.sqrt_nonneg _) (ε := ε)
  have hset : {x : ℝ | ε ≤ (-id : ℝ → ℝ) x} = Set.Iic (-ε) := by
    ext x; simp only [mem_ofPred_eq, Pi.neg_apply, id_eq, mem_Iic]; constructor <;> intro h <;>
      linarith
  rw [hset, ← ProbabilityTheory.cdf_eq_real, NNReal.coe_one, mul_one,
    show -ε ^ 2 / 2 = Real.log δ by
      dsimp [ε]; rw [Real.sq_sqrt (by positivity), one_div, Real.log_inv]; ring,
    Real.exp_log hδ.1] at htail
  have := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) one_ne_zero
  rw [← Measure.cdf_quantile_of_noAtoms (gaussianReal 0 1) hδ.1 hδ.2,
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le] at htail
  linarith

/-- Reflection form: `(gaussianReal 0 1).quantile (1 - δ) ≤ √(2 * log (1 / δ))` for `δ ∈ (0, 1)`. -/
theorem quantile_gaussianReal_one_sub_le_sqrt_two_log {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    (ProbabilityTheory.gaussianReal 0 1).quantile (1 - δ) ≤ √(2 * Real.log (1 / δ)) := by
  rw [quantile_gaussianReal_one_sub hδ]
  exact neg_quantile_gaussianReal_le_sqrt_two_log hδ

/-! ### Pointwise Tightness of Normal EDF Bands over Yang–Barber Bands and Coverage -/

private lemma delta_fullOrderedPairs_mem_Ioo {n : ℕ} {α : ℝ} (hα : 1 - α ∈ Set.Ioo 0 1)
    (i : Fin n) : α / (2 * ((fullOrderedPairs n).card : ℝ)) ∈ Set.Ioo 0 1 := by
  have hpos : 0 < (fullOrderedPairs n).card :=
    Finset.Nonempty.card_pos ⟨(i, i), mem_fullOrderedPairs_iff.mpr le_rfl⟩
  have hk_ge : (1 : ℝ) ≤ (fullOrderedPairs n).card := Nat.one_le_cast.mpr hpos
  exact ⟨div_pos (by linarith [hα.2]) (by positivity),
    (div_lt_one (by positivity)).mpr (by linarith [hα.1])⟩

/-- Pointwise lower-band comparison: `yangBarberLowerBand` is at most
`normalEDF.calibrationLowerBand` over `fullOrderedPairs n` for every `i : Fin n`. -/
theorem yangBarberLowerBand_le_normalEDF_calibrationLowerBand {n : ℕ} (r y : Fin n → ℝ)
    {σ α : ℝ} (hσ : 0 < σ) (hα : 1 - α ∈ Set.Ioo 0 1) (i : Fin n) :
    yangBarberLowerBand r y σ α i ≤
      normalEDF.calibrationLowerBand (fullOrderedPairs n) r (fun _ ↦ 1) y (σ ^ 2) α i := by
  rw [yangBarberLowerBand_def, normalEDF_calibrationLowerBand (isOrderedPairSet_fullOrderedPairs n)
    r (fun _ ↦ one_pos) y (pow_pos hσ 2) hα i]
  set δ := α / (2 * ((fullOrderedPairs n).card : ℝ))
  have hδ : δ ∈ Set.Ioo 0 1 := delta_fullOrderedPairs_mem_Ioo hα i
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ.1 hδ.2)
  set τ := √(2 * σ ^ 2 * Real.log (1 / δ))
  have hτ : 0 < τ := Real.sqrt_pos.mpr (by positivity)
  have hτ_eq : τ = σ * √(2 * Real.log (1 / δ)) := by
    dsimp [τ]; rw [show 2 * σ ^ 2 * Real.log (1 / δ) = σ ^ 2 * (2 * Real.log (1 / δ)) by ring,
      Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
  refine Finset.sup_le fun p hp ↦ ?_
  obtain ⟨hp_full, hrp⟩ := Finset.mem_filter.mp hp
  have hjk : p.1 ≤ p.2 := mem_fullOrderedPairs_iff.mp hp_full
  obtain ⟨j', hj'k, hjump, hmax⟩ := exists_isotonicPartialMean_sub_div_sqrt_isMax p.2 y hτ
  have hp' : (j', p.2) ∈ (fullOrderedPairs n).filter fun q ↦ r q.2 ≤ r i :=
    Finset.mem_filter.mpr ⟨mem_fullOrderedPairs_iff.mpr hj'k, hrp⟩
  refine le_trans ?_ (Finset.le_sup hp')
  rw [EReal.coe_le_coe_iff]
  have hiso := isotonicPartialMean_le_weightedPartialMean hj'k y hjump
  have hq := mul_le_mul_of_nonneg_left (quantile_gaussianReal_one_sub_le_sqrt_two_log hδ) hσ.le
  rw [← hτ_eq] at hq
  set len := (p.2.1 : ℝ) - (j'.1 : ℝ) + 1
  have hlen_pos : 0 < len := by
    dsimp [len]; linarith [show (j'.1 : ℝ) ≤ p.2.1 from Nat.cast_le.mpr (Fin.le_def.mp hj'k)]
  have hrad : (gaussianReal 0 1).quantile (1 - δ) / √(aggVolume (fun _ ↦ 1) j' p.2 / σ ^ 2) ≤
      τ / √len := by
    rw [aggVolume_ones_eq hj'k, Real.sqrt_div hlen_pos.le, Real.sqrt_sq hσ.le, div_div_eq_mul_div,
      mul_comm _ σ]
    exact div_le_div_of_nonneg_right hq (Real.sqrt_nonneg _)
  linarith [hmax p.1 hjk]

/-- Pointwise upper-band comparison: `normalEDF.calibrationUpperBand` over `fullOrderedPairs n` is
at most `yangBarberUpperBand` for every `i : Fin n`. -/
theorem normalEDF_calibrationUpperBand_le_yangBarberUpperBand {n : ℕ} (r y : Fin n → ℝ)
    {σ α : ℝ} (hσ : 0 < σ) (hα : 1 - α ∈ Set.Ioo 0 1) (i : Fin n) :
    normalEDF.calibrationUpperBand (fullOrderedPairs n) r (fun _ ↦ 1) y (σ ^ 2) α i ≤
      yangBarberUpperBand r y σ α i := by
  rw [yangBarberUpperBand_def, normalEDF_calibrationUpperBand (isOrderedPairSet_fullOrderedPairs n)
    r (fun _ ↦ one_pos) y (pow_pos hσ 2) hα i]
  set δ := α / (2 * ((fullOrderedPairs n).card : ℝ))
  have hδ : δ ∈ Set.Ioo 0 1 := delta_fullOrderedPairs_mem_Ioo hα i
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ.1 hδ.2)
  set τ := √(2 * σ ^ 2 * Real.log (1 / δ))
  have hτ : 0 < τ := Real.sqrt_pos.mpr (by positivity)
  have hτ_eq : τ = σ * √(2 * Real.log (1 / δ)) := by
    dsimp [τ]; rw [show 2 * σ ^ 2 * Real.log (1 / δ) = σ ^ 2 * (2 * Real.log (1 / δ)) by ring,
      Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
  refine Finset.le_inf fun p hp ↦ ?_
  obtain ⟨hp_full, hrp⟩ := Finset.mem_filter.mp hp
  have hjk : p.1 ≤ p.2 := mem_fullOrderedPairs_iff.mp hp_full
  obtain ⟨k', hjk', hjump, hmin⟩ := exists_isotonicPartialMean_add_div_sqrt_isMin p.1 y hτ
  have hp' : (p.1, k') ∈ (fullOrderedPairs n).filter fun q ↦ r i ≤ r q.1 :=
    Finset.mem_filter.mpr ⟨mem_fullOrderedPairs_iff.mpr hjk', hrp⟩
  refine (Finset.inf_le hp').trans ?_
  rw [EReal.coe_le_coe_iff]
  have hiso := weightedPartialMean_le_isotonicPartialMean hjk' y hjump
  have hq := mul_le_mul_of_nonneg_left (neg_quantile_gaussianReal_le_sqrt_two_log hδ) hσ.le
  rw [← hτ_eq] at hq
  set len := (k'.1 : ℝ) - (p.1.1 : ℝ) + 1
  have hlen_pos : 0 < len := by
    dsimp [len]; linarith [show (p.1.1 : ℝ) ≤ k'.1 from Nat.cast_le.mpr (Fin.le_def.mp hjk')]
  have hrad : -(gaussianReal 0 1).quantile δ / √(aggVolume (fun _ ↦ 1) p.1 k' / σ ^ 2) ≤
      τ / √len := by
    rw [aggVolume_ones_eq hjk', Real.sqrt_div hlen_pos.le, Real.sqrt_sq hσ.le, div_div_eq_mul_div,
      mul_comm _ σ]
    exact div_le_div_of_nonneg_right hq (Real.sqrt_nonneg _)
  have hneg_div : ∀ a b : ℝ, a - b / √(aggVolume (fun _ ↦ 1) p.1 k' / σ ^ 2) =
      a + (-b) / √(aggVolume (fun _ ↦ 1) p.1 k' / σ ^ 2) := fun a b ↦ by ring
  rw [hneg_div]
  linarith [hmin p.2 hjk]

/-- Inverse-variance weight formulation of the lower-band comparison (`v = 1 / σ ^ 2`, `φ = 1`). -/
theorem yangBarberLowerBand_le_normalEDF_calibrationLowerBand_inv_sq {n : ℕ} (r y : Fin n → ℝ)
    {σ α : ℝ} (hσ : 0 < σ) (hα : 1 - α ∈ Set.Ioo 0 1) (i : Fin n) :
    yangBarberLowerBand r y σ α i ≤
      normalEDF.calibrationLowerBand (fullOrderedPairs n) r (fun _ ↦ 1 / σ ^ 2) y 1 α i := by
  rw [normalEDF_calibrationLowerBand_inv_sq_eq (isOrderedPairSet_fullOrderedPairs n) r y hσ hα i]
  exact yangBarberLowerBand_le_normalEDF_calibrationLowerBand r y hσ hα i

/-- Inverse-variance weight formulation of the upper-band comparison (`v = 1 / σ ^ 2`, `φ = 1`). -/
theorem normalEDF_calibrationUpperBand_inv_sq_le_yangBarberUpperBand {n : ℕ} (r y : Fin n → ℝ)
    {σ α : ℝ} (hσ : 0 < σ) (hα : 1 - α ∈ Set.Ioo 0 1) (i : Fin n) :
    normalEDF.calibrationUpperBand (fullOrderedPairs n) r (fun _ ↦ 1 / σ ^ 2) y 1 α i ≤
      yangBarberUpperBand r y σ α i := by
  rw [normalEDF_calibrationUpperBand_inv_sq_eq (isOrderedPairSet_fullOrderedPairs n) r y hσ hα i]
  exact normalEDF_calibrationUpperBand_le_yangBarberUpperBand r y hσ hα i

/-- Joint nested comparison and simultaneous `1 - α` coverage for independent homoscedastic
Gaussian responses `Y i ~ gaussianReal (μ i) ⟨σ ^ 2, sq_nonneg _⟩` with `Monotone μ`: with
probability at least `1 - α`, `L^{YB}_i ≤ L^{EDF}_i ≤ μ_i ≤ U^{EDF}_i ≤ U^{YB}_i` for all `i`. -/
theorem normalEDF_and_yangBarber_band_coverage {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Fin n → ℝ} {σ α : ℝ} (hσ : 0 < σ) (hα : 1 - α ∈ Set.Ioo 0 1)
    (hmono : Monotone μ) {Y : Fin n → Ω → ℝ} (hindep : iIndepFun Y P)
    (hlaw : ∀ i, HasLaw (Y i)
      (ProbabilityTheory.gaussianReal (μ i) (NNReal.mk (σ ^ 2) (sq_nonneg _))) P) :
    1 - α ≤ P.real {ω | ∀ i : Fin n,
      yangBarberLowerBand μ (fun m ↦ Y m ω) σ α i ≤
        normalEDF.calibrationLowerBand (fullOrderedPairs n) μ (fun _ ↦ 1)
          (fun m ↦ Y m ω) (σ ^ 2) α i ∧
      normalEDF.calibrationLowerBand (fullOrderedPairs n) μ (fun _ ↦ 1)
          (fun m ↦ Y m ω) (σ ^ 2) α i ≤ ((μ i : ℝ) : EReal) ∧
      ((μ i : ℝ) : EReal) ≤
        normalEDF.calibrationUpperBand (fullOrderedPairs n) μ (fun _ ↦ 1)
          (fun m ↦ Y m ω) (σ ^ 2) α i ∧
      normalEDF.calibrationUpperBand (fullOrderedPairs n) μ (fun _ ↦ 1)
          (fun m ↦ Y m ω) (σ ^ 2) α i ≤
        yangBarberUpperBand μ (fun m ↦ Y m ω) σ α i} := by
  have := hindep.isProbabilityMeasure
  have hcov : 1 - α ≤ P.real {ω | ∀ i : Fin n,
      normalEDF.calibrationLowerBand (fullOrderedPairs n) μ (fun _ ↦ 1)
          (fun m ↦ Y m ω) (σ ^ 2) α i ≤ ((μ i : ℝ) : EReal) ∧
      ((μ i : ℝ) : EReal) ≤
        normalEDF.calibrationUpperBand (fullOrderedPairs n) μ (fun _ ↦ 1)
          (fun m ↦ Y m ω) (σ ^ 2) α i} := by
    refine normalEDF_calibrationBand_coverage (isOrderedPairSet_fullOrderedPairs n)
      (pow_pos hσ 2) hα (fun _ ↦ one_pos) hmono hindep fun i ↦ ?_
    convert hlaw i using 2; ext; simp
  exact hcov.trans (measureReal_mono fun ω hω i ↦
    ⟨yangBarberLowerBand_le_normalEDF_calibrationLowerBand μ _ hσ hα i, (hω i).1, (hω i).2,
      normalEDF_calibrationUpperBand_le_yangBarberUpperBand μ _ hσ hα i⟩)

/-- Simultaneous finite-sample `1 - α` coverage of `(yangBarberLowerBand, yangBarberUpperBand)` for
independent homoscedastic Gaussian responses with `Monotone μ`. -/
theorem yangBarberBand_coverage {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Fin n → ℝ} {σ α : ℝ} (hσ : 0 < σ) (hα : 1 - α ∈ Set.Ioo 0 1) (hmono : Monotone μ)
    {Y : Fin n → Ω → ℝ} (hindep : iIndepFun Y P)
    (hlaw : ∀ i, HasLaw (Y i)
      (ProbabilityTheory.gaussianReal (μ i) (NNReal.mk (σ ^ 2) (sq_nonneg _))) P) :
    1 - α ≤ P.real {ω | ∀ i : Fin n,
      yangBarberLowerBand μ (fun m ↦ Y m ω) σ α i ≤ ((μ i : ℝ) : EReal) ∧
      ((μ i : ℝ) : EReal) ≤ yangBarberUpperBand μ (fun m ↦ Y m ω) σ α i} := by
  have := hindep.isProbabilityMeasure
  exact (normalEDF_and_yangBarber_band_coverage hσ hα hmono hindep hlaw).trans
    (measureReal_mono fun _ hω i ↦
      ⟨(hω i).1.trans (hω i).2.1, (hω i).2.2.1.trans (hω i).2.2.2⟩)

end Papers.arxiv_2503_18896
