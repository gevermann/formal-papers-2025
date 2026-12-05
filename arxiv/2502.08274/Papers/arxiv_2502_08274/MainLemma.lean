module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Kuba,
   "A note on mixed Poisson distributions", arXiv:2502.08274 (v1),
   https://arxiv.org/abs/2502.08274v1. Original paper copyright (c) 2025 Markus Kuba, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2502_08274.MixedPoissonDefs
public import Papers.arxiv_2502_08274.PoissonCentralMoments
public import PaperLib.Probability.Moments.CarlemanWeakConvergence
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

import TauCeti.MeasureTheory.Function.TendstoInDistribution
import Mathlib.Analysis.Asymptotics.Defs

/-!
# Carleman Determinacy Preservation and the Mixed Poisson Factorial-Moment Limit Lemma

This module formalizes Lemma 1 of Markus Kuba, *A note on mixed
Poisson distributions* (`arXiv:2502.08274v1`), together with an elementary proof that Carleman's
condition is preserved when passing from a nonnegative mixing law $\mu_X$ to any mixed Poisson
distribution $\mathrm{MPo}(\rho X)$.

## Main declarations

- `Papers.arxiv_2502_08274.integrable_pow_map_cast_mixedPoissonRealLaw`,
  `Papers.arxiv_2502_08274.integral_pow_map_cast_mixedPoissonRealLaw`.
- `Papers.arxiv_2502_08274.satisfiesCarlemanSeries_mixedPoissonRealLaw_of_carleman`,
  `Papers.arxiv_2502_08274.isMomentDeterminate_mixedPoissonRealLaw_of_carleman`,
  `Papers.arxiv_2502_08274.satisfiesCarlemanSeries_of_hasLaw_mixedPoissonRealLaw_of_carleman`,
  `Papers.arxiv_2502_08274.isMomentDeterminate_of_hasLaw_mixedPoissonRealLaw_of_carleman`.
- `Papers.arxiv_2502_08274.mainLemma_div_tendsto_of_lam_tendsto_atTop`,
  `Papers.arxiv_2502_08274.mainLemma_div_tendsto_of_lam_tendsto_atTop_of_carleman`,
  `Papers.arxiv_2502_08274.mainLemma_div_tendsto_of_littleO`.
- `Papers.arxiv_2502_08274.mainLemma_tendsto_mixedPoisson_of_lam_tendsto_pos`,
  `Papers.arxiv_2502_08274.mainLemma_tendsto_mixedPoisson_of_littleO`.
- `Papers.arxiv_2502_08274.mainLemma_mixedPoisson_div_tendsto`,
  `Papers.arxiv_2502_08274.mainLemma_mixedPoisson_div_tendsto_of_carleman`.

## Source correspondence

Source file: `MomSeqLimit.tex` (`arXiv:2502.08274v1`),
Section 2, Lemma 1 (`\label{MOMSEQMainLemma}`, lines 157–172).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal MeasureTheory NNReal Nat ProbabilityTheory Topology

namespace Papers.arxiv_2502_08274

private lemma measurable_natCast : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete

private lemma map_natCast_eq_of_hasLaw {Ω'' : Type*} [MeasurableSpace Ω'']
    {P_Y : Measure Ω''} {Y : Ω'' → ℕ} {μ : Measure ℕ} (hY : HasLaw Y μ P_Y) :
    μ.map (Nat.cast : ℕ → ℝ) = P_Y.map (fun ω ↦ (Y ω : ℝ)) := by
  rw [← hY.map_eq,
    AEMeasurable.map_map_of_aemeasurable measurable_natCast.aemeasurable hY.aemeasurable]
  rfl

private lemma isMomentDeterminate_map_of_carleman {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : Ω' → ℝ} (hX : AEMeasurable X P')
    (hint_X : ∀ s : ℕ, Integrable (fun ω ↦ X ω ^ s) P')
    (hcarl : SatisfiesCarlemanSeries (fun n : ℕ ↦ Real.sqrt (∫ ω, X ω ^ (2 * n) ∂P'))) :
    IsMomentDeterminate ((P'.map X).toProbabilityMeasure) := by
  have hint_map : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (P'.map X) := fun k ↦
    (integrable_map_measure (continuous_pow k).aestronglyMeasurable hX).mpr (hint_X k)
  have hcarl_map : SatisfiesCarlemanSeries (fun n : ℕ ↦
      Real.sqrt (∫ x : ℝ, x ^ (2 * n) ∂((P'.map X).toProbabilityMeasure : Measure ℝ))) := by
    convert hcarl using 3 with n
    exact integral_map hX (continuous_pow (2 * n)).aestronglyMeasurable
  exact isMomentDeterminate_of_carleman hint_map hcarl_map

private lemma tendsto_div_of_littleO {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} {X_seq : (n : ℕ) → Ω n → ℝ} {lam : ℕ → ℝ}
    (hlam_pos : ∀ n, 0 < lam n) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {X : Ω' → ℝ} {μ : ℕ → ℝ} (hμ : ∀ s : ℕ, ∫ ω, X ω ^ s ∂P' = μ s)
    (hfac : ∀ s : ℕ, 1 ≤ s → ∃ eps : ℕ → ℝ, Tendsto eps atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, factorialMoment (X_seq n) s (P n) = lam n ^ s * μ s * (1 + eps n))
    {s : ℕ} (hs : 1 ≤ s) :
    Tendsto (fun n ↦ factorialMoment (X_seq n) s (P n) / lam n ^ s) atTop
      (𝓝 (∫ ω, X ω ^ s ∂P')) := by
  obtain ⟨eps, heps_zero, heps_eq⟩ := hfac s hs
  have hlim : Tendsto (fun n ↦ μ s * (1 + eps n)) atTop (𝓝 (∫ ω, X ω ^ s ∂P')) := by
    rw [hμ s]
    simpa only [add_zero, mul_one] using
      (tendsto_const_nhds (x := μ s)).mul ((tendsto_const_nhds (x := (1 : ℝ))).add heps_zero)
  refine hlim.congr' (heps_eq.mono fun n hn ↦ ?_)
  dsimp only; symm; rw [hn, mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero s (hlam_pos n).ne')]

private lemma tendsto_stirling_tail_zero {ι : Type*} {l : Filter ι} {s : ℕ} (S : Finset ℕ)
    (hS : ∀ k ∈ S, k < s) {g : ι → ℝ} (hg : Tendsto g l atTop)
    {c : ℕ → ι → ℝ} (hc : ∀ k ∈ S, ∃ L : ℝ, Tendsto (c k) l (𝓝 L)) :
    Tendsto (fun i ↦ ∑ k ∈ S, (Nat.stirlingSecond s k : ℝ) * (c k i * (g i ^ (s - k))⁻¹))
      l (𝓝 0) := by
  have h0 := tendsto_finsetSum S fun k hk ↦ by
    obtain ⟨L, hL⟩ := hc k hk
    have hinv : Tendsto (fun i ↦ (g i ^ (s - k))⁻¹) l (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (Nat.sub_ne_zero_of_lt (hS k hk))).comp hg)
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := (Nat.stirlingSecond s k : ℝ))).mul (hL.mul hinv)
  simpa only [Finset.sum_const, smul_zero] using h0

private lemma tendstoInDistribution_of_tendsto_pow {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Z : (n : ℕ) → Ω n → ℝ} (hZ : ∀ n, AEMeasurable (Z n) (P n))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → ℝ} (hW : AEMeasurable W P')
    (hdet : IsMomentDeterminate ((P'.map W).toProbabilityMeasure))
    (hint_Z : ∀ k : ℕ, ∀ᶠ n in atTop, Integrable (fun ω ↦ Z n ω ^ k) (P n))
    (hmom : ∀ k : ℕ, Tendsto (fun n ↦ ∫ ω, Z n ω ^ k ∂P n) atTop (𝓝 (∫ ω, W ω ^ k ∂P'))) :
    TendstoInDistribution Z atTop W P P' := by
  let μs : ℕ → ProbabilityMeasure ℝ := fun n ↦ ((P n).map (Z n)).toProbabilityMeasure
  have hμs_int : ∀ k : ℕ, ∀ᶠ n in atTop, Integrable (fun x : ℝ ↦ x ^ k) (μs n : Measure ℝ) :=
    fun k ↦ (hint_Z k).mono fun n hn ↦
      (integrable_map_measure (continuous_pow k).aestronglyMeasurable (hZ n)).mpr hn
  have hμs_mom : ∀ k : ℕ, Tendsto (fun n ↦ ∫ x : ℝ, x ^ k ∂(μs n : Measure ℝ)) atTop
      (𝓝 (∫ x : ℝ, x ^ k ∂((P'.map W).toProbabilityMeasure : Measure ℝ))) := fun k ↦ by
    change Tendsto (fun n ↦ ∫ x : ℝ, x ^ k ∂((P n).map (Z n))) atTop
      (𝓝 (∫ x : ℝ, x ^ k ∂(P'.map W)))
    rw [integral_map hW (continuous_pow k).aestronglyMeasurable]
    exact (hmom k).congr fun n ↦ (integral_map (hZ n) (continuous_pow k).aestronglyMeasurable).symm
  exact ⟨hZ, hW, tendsto_of_tendsto_integral_pow_of_isMomentDeterminate hdet hμs_int hμs_mom⟩

/-! ### Moments and Carleman preservation for mixed Poisson laws -/

section CarlemanPreservation

/-- Every polynomial moment is integrable under `(mixedPoissonRealLaw ρ μX).map Nat.cast`
whenever all polynomial moments of the probability measure `μX` are finite. -/
theorem integrable_pow_map_cast_mixedPoissonRealLaw {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hint : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μX) (ρ : ℝ≥0) (s : ℕ) :
    Integrable (fun y : ℝ ↦ y ^ s) ((mixedPoissonRealLaw ρ μX).map (Nat.cast : ℕ → ℝ)) := by
  let P_prod : Measure (ℝ × ℕ) := μX.prod (mixedPoissonRealLaw ρ μX)
  have hY_law : HasLaw Prod.snd (mixedPoissonRealLaw ρ (P_prod.map Prod.fst)) P_prod :=
    ⟨measurable_snd.aemeasurable, by
      rw [measurePreserving_fst.map_eq, measurePreserving_snd.map_eq]⟩
  have hXs : Integrable (fun ω : ℝ × ℕ ↦ ω.1 ^ s) P_prod :=
    (integrable_map_measure (continuous_pow s).aestronglyMeasurable
      measurable_fst.aemeasurable).mp (by rw [measurePreserving_fst.map_eq]; exact hint s)
  have hYs := (integrable_pow_natCast_of_hasLaw_mixedPoissonRealLaw hY_law
    measurable_fst.aemeasurable hXs).1
  have h1 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ s) (P_prod.map Prod.snd) :=
    (integrable_map_measure
      (Measurable.of_discrete : Measurable fun k : ℕ ↦ (k : ℝ) ^ s).aestronglyMeasurable
      measurable_snd.aemeasurable).mpr hYs
  rw [measurePreserving_snd.map_eq] at h1
  exact (integrable_map_measure (continuous_pow s).aestronglyMeasurable
    measurable_natCast.aemeasurable).mpr h1

/-- Stirling raw-moment formula for `(mixedPoissonRealLaw ρ μX).map Nat.cast` when `μX` is a
probability measure supported on `[0, ∞)` with all moments finite. -/
theorem integral_pow_map_cast_mixedPoissonRealLaw {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hnn : 0 ≤ᵐ[μX] (id : ℝ → ℝ)) (hint : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μX)
    (ρ : ℝ≥0) (s : ℕ) :
    ∫ y : ℝ, y ^ s ∂((mixedPoissonRealLaw ρ μX).map (Nat.cast : ℕ → ℝ)) =
      ∑ j ∈ Finset.range (s + 1),
        (Nat.stirlingSecond s j : ℝ) * (ρ : ℝ) ^ j * ∫ x : ℝ, x ^ j ∂μX := by
  let P_prod : Measure (ℝ × ℕ) := μX.prod (mixedPoissonRealLaw ρ μX)
  have hY_law :
      HasLaw Prod.snd (mixedPoissonRealLaw (ρ : ℝ).toNNReal (P_prod.map Prod.fst)) P_prod :=
    ⟨measurable_snd.aemeasurable, by
      rw [Real.toNNReal_coe, measurePreserving_fst.map_eq, measurePreserving_snd.map_eq]⟩
  have hXs : Integrable (fun ω : ℝ × ℕ ↦ ω.1 ^ s) P_prod :=
    (integrable_map_measure (continuous_pow s).aestronglyMeasurable
      measurable_fst.aemeasurable).mp (by rw [measurePreserving_fst.map_eq]; exact hint s)
  have hmom := integral_pow_natCast_of_hasLaw_mixedPoissonRealLaw hY_law
    measurable_fst.aemeasurable (NNReal.coe_nonneg ρ)
    (Measure.quasiMeasurePreserving_fst.ae hnn) hXs
  have hlhs : ∫ y : ℝ, y ^ s ∂((mixedPoissonRealLaw ρ μX).map (Nat.cast : ℕ → ℝ)) =
      ∫ ω : ℝ × ℕ, (ω.2 : ℝ) ^ s ∂P_prod := by
    rw [integral_map measurable_natCast.aemeasurable (continuous_pow s).aestronglyMeasurable]
    have h2 : ∫ k : ℕ, (k : ℝ) ^ s ∂(P_prod.map Prod.snd) =
        ∫ ω : ℝ × ℕ, (ω.2 : ℝ) ^ s ∂P_prod :=
      integral_map measurable_snd.aemeasurable
        (Measurable.of_discrete : Measurable fun k : ℕ ↦ (k : ℝ) ^ s).aestronglyMeasurable
    rwa [measurePreserving_snd.map_eq] at h2
  rw [hlhs, hmom]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : ∫ ω : ℝ × ℕ, ω.1 ^ j ∂P_prod = ∫ x : ℝ, x ^ j ∂μX := by
    rw [← (measurePreserving_fst (μ := μX) (ν := mixedPoissonRealLaw ρ μX)).map_eq]
    exact (integral_map measurable_fst.aemeasurable
      (continuous_pow j).aestronglyMeasurable).symm
  rw [hj]

private lemma integral_pow_natCast_of_hasLaw_separate {Ω' Ω'' : Type*} [MeasurableSpace Ω']
    [MeasurableSpace Ω''] {P' : Measure Ω'} [IsProbabilityMeasure P'] {P_Y : Measure Ω''}
    {X : Ω' → ℝ} (hX : AEMeasurable X P') (hX_nn : 0 ≤ᵐ[P'] X)
    (hint_X : ∀ k : ℕ, Integrable (fun ω ↦ X ω ^ k) P')
    {ρ : ℝ} (hρ : 0 ≤ ρ) {Y : Ω'' → ℕ}
    (hY : HasLaw Y (mixedPoissonRealLaw ρ.toNNReal (P'.map X)) P_Y) (s : ℕ) :
    ∫ ω, (Y ω : ℝ) ^ s ∂P_Y = ∑ j ∈ Finset.range (s + 1),
      (Nat.stirlingSecond s j : ℝ) * ρ ^ j * ∫ ω, X ω ^ j ∂P' := by
  have hst := integral_pow_map_cast_mixedPoissonRealLaw
    ((ae_map_iff hX measurableSet_Ici).mpr hX_nn)
    (fun k ↦ (integrable_map_measure (continuous_pow k).aestronglyMeasurable hX).mpr
      (hint_X k)) ρ.toNNReal s
  have hlhs : ∫ y : ℝ, y ^ s ∂((mixedPoissonRealLaw ρ.toNNReal (P'.map X)).map
      (Nat.cast : ℕ → ℝ)) = ∫ ω, (Y ω : ℝ) ^ s ∂P_Y := by
    rw [map_natCast_eq_of_hasLaw hY]
    exact integral_map (measurable_natCast.comp_aemeasurable hY.aemeasurable)
      (continuous_pow s).aestronglyMeasurable
  rw [← hlhs, hst]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.coe_toNNReal ρ hρ, integral_map hX (continuous_pow j).aestronglyMeasurable]

private lemma measure_eq_dirac_zero_of_integral_even_pow_eq_zero {μX : Measure ℝ}
    [IsProbabilityMeasure μX] {n : ℕ} (hint : Integrable (fun x : ℝ ↦ x ^ (2 * (n + 1))) μX)
    (hzero : ∫ x : ℝ, x ^ (2 * (n + 1)) ∂μX = 0) : μX = Measure.dirac (0 : ℝ) := by
  have hae_pow : (fun x : ℝ ↦ x ^ (2 * (n + 1))) =ᵐ[μX] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun x ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) (n + 1)) hint).mp hzero
  calc μX = μX.map id := Measure.map_id.symm
    _ = μX.map (fun _ : ℝ ↦ (0 : ℝ)) :=
        Measure.map_congr (hae_pow.mono fun _ hx ↦ eq_zero_of_pow_eq_zero hx)
    _ = Measure.dirac 0 := by simp

private lemma monotone_even_moment_root {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hint : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μX)
    (hpos : ∀ n : ℕ, 0 < ∫ x : ℝ, x ^ (2 * (n + 1)) ∂μX) :
    Monotone (fun n : ℕ ↦
      (Real.sqrt (∫ x : ℝ, x ^ (2 * (n + 1)) ∂μX)) ^ ((1 : ℝ) / ((n : ℝ) + 1))) := by
  let m : ℕ → ℝ := fun k ↦ ∫ x : ℝ, x ^ k ∂μX
  let M : ℕ → ℝ := fun n ↦ Real.sqrt (m (2 * n))
  have hrep : RepresentsHamburgerMoment μX m := ⟨inferInstance, fun k ↦ ⟨hint k, rfl⟩⟩
  have hM0 : M 0 = 1 := by simp [M, m]
  have hM_pos : ∀ n : ℕ, 0 < M n | 0 => by simp [hM0] | n + 1 => Real.sqrt_pos.mpr (hpos n)
  have hlog : ∀ n : ℕ, M (n + 1) ^ 2 ≤ M n * M (n + 2) := fun n ↦ by
    have hcs := hrep.isHankelPosSemidef.sq_add_le_mul n (n + 2)
    rw [show n + (n + 2) = 2 * (n + 1) by omega] at hcs
    dsimp only [M]
    rw [Real.sq_sqrt (integral_nonneg fun x ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) _),
      ← Real.sqrt_mul (integral_nonneg fun x ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) _)]
    exact Real.le_sqrt_of_sq_le hcs
  let r : ℕ → ℝ := fun k ↦ M (k + 1) / M k
  have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ div_pos (hM_pos (k + 1)) (hM_pos k)
  have hr_mono : Monotone r := monotone_nat_of_le_succ fun k ↦ by
    dsimp only [r]; rw [div_le_div_iff₀ (hM_pos k) (hM_pos (k + 1))]
    simpa [sq, add_assoc, mul_comm (M k)] using hlog k
  have hM_prod : ∀ n : ℕ, M (n + 1) = ∏ k ∈ Finset.range (n + 1), r k := fun n ↦ by
    induction n with
    | zero => simp [r, hM0]
    | succ n ih =>
      rw [Finset.prod_range_succ, ← ih]; dsimp only [r]; field_simp [(hM_pos (n + 1)).ne']
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have hM_le : M (n + 1) ≤ r (n + 1) ^ (n + 1) := by
    rw [hM_prod n, show r (n + 1) ^ (n + 1) = ∏ _k ∈ Finset.range (n + 1), r (n + 1) by simp]
    gcongr with k hk; exact hr_mono (by simp only [Finset.mem_range] at hk; omega)
  have hpow_le : M (n + 1) ^ (n + 2) ≤ M (n + 2) ^ (n + 1) := calc
    M (n + 1) ^ (n + 2) = M (n + 1) * M (n + 1) ^ (n + 1) := by ring
    _ ≤ r (n + 1) ^ (n + 1) * M (n + 1) ^ (n + 1) :=
        mul_le_mul_of_nonneg_right hM_le (pow_nonneg (hM_pos (n + 1)).le _)
    _ = M (n + 2) ^ (n + 1) := by
        rw [← mul_pow]; dsimp only [r]; rw [div_mul_cancel₀ _ (hM_pos (n + 1)).ne']
  have hrpow := Real.rpow_le_rpow (pow_nonneg (hM_pos (n + 1)).le _) hpow_le
    (by positivity : (0 : ℝ) ≤ (((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹)
  have hpow_rpow : ∀ (x : ℝ) (a b : ℕ), 0 ≤ x → a ≠ 0 → b ≠ 0 →
      (x ^ b) ^ (((a : ℝ) * (b : ℝ))⁻¹) = x ^ ((1 : ℝ) / (a : ℝ)) := fun x a b hx ha hb ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    congr 1; field_simp [Nat.cast_ne_zero.mpr ha, Nat.cast_ne_zero.mpr hb]
  have h1 := hpow_rpow (M (n + 1)) (n + 1) (n + 2) (hM_pos (n + 1)).le (by omega) (by omega)
  have h2 := hpow_rpow (M (n + 2)) (n + 2) (n + 1) (hM_pos (n + 2)).le (by omega) (by omega)
  push_cast at h1 h2; rw [h1, mul_comm ((n : ℝ) + 1), h2] at hrpow
  simpa only [M, m, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hrpow

private lemma not_summable_inv_max_two_mul_succ_of_monotone {a : ℕ → ℝ} (ha_mono : Monotone a)
    (ha_pos : ∀ n : ℕ, 0 < a n) (ha_nsum : ¬ Summable (fun n : ℕ ↦ (a n)⁻¹)) :
    ¬ Summable (fun n : ℕ ↦ (max (2 * ((n : ℝ) + 1)) (a n))⁻¹) := by
  let u : ℕ → ℝ := fun n ↦ (max (2 * ((n : ℝ) + 1)) (a n))⁻¹
  intro hsum
  by_cases hev : ∀ᶠ n : ℕ in atTop, 2 * ((n : ℝ) + 1) ≤ a n
  · exact ha_nsum (hsum.congr_atTop (hev.mono fun n hn ↦ by simp [max_eq_right hn]))
  · have hfreq : ∃ᶠ m : ℕ in atTop, a m < 2 * ((m : ℝ) + 1) := by
      simpa only [not_eventually, not_le] using hev
    have hcauchy : CauchySeq (fun N : ℕ ↦ ∑ n ∈ Finset.range N, u n) :=
      ((hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ by positivity) _).mp hsum.hasSum).cauchySeq
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hcauchy (1 / 4 : ℝ) (by norm_num)
    obtain ⟨m, hmK, hma⟩ := (frequently_atTop.mp hfreq) (2 * K)
    have hdist := hK (m + 1) (by omega) (m / 2) (by omega)
    rw [Real.dist_eq, ← Finset.sum_Ico_eq_sub _ (show m / 2 ≤ m + 1 by omega),
      abs_of_nonneg (Finset.sum_nonneg fun n _ ↦ by positivity)] at hdist
    have hcard : ((m : ℝ) + 1) / 2 ≤ ((Finset.Ico (m / 2) (m + 1)).card : ℝ) := by
      rw [Nat.card_Ico]
      have hcast : ((m + 1 : ℕ) : ℝ) ≤ 2 * ((m + 1 - m / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : m + 1 ≤ 2 * (m + 1 - m / 2))
      push_cast at hcast; linarith
    have hsum_ge : (1 / 4 : ℝ) ≤ ∑ n ∈ Finset.Ico (m / 2) (m + 1), u n := calc
      (1 / 4 : ℝ) = (((m : ℝ) + 1) / 2) * (2 * ((m : ℝ) + 1))⁻¹ := by
          have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          field_simp [hm1.ne']; norm_num
      _ ≤ ((Finset.Ico (m / 2) (m + 1)).card : ℝ) * (2 * ((m : ℝ) + 1))⁻¹ :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ∑ _n ∈ Finset.Ico (m / 2) (m + 1), (2 * ((m : ℝ) + 1))⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ Finset.Ico (m / 2) (m + 1), u n :=
          Finset.sum_le_sum fun n hn ↦ by
            have hnm : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hn).2
            exact inv_anti₀ (lt_of_lt_of_le (ha_pos n) (le_max_right _ _))
              (max_le (by gcongr) ((ha_mono hnm).trans hma.le))
    linarith

private lemma integral_pow_le_two_mul_even_root_pow {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hnn : 0 ≤ᵐ[μX] (id : ℝ → ℝ)) (hint : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μX)
    (hpos : ∀ n : ℕ, 0 < ∫ x : ℝ, x ^ (2 * (n + 1)) ∂μX) {s j : ℕ} (hs : 1 ≤ s)
    (hjs : j ≤ 2 * s) :
    let A := (Real.sqrt (∫ x : ℝ, x ^ (2 * s) ∂μX)) ^ ((1 : ℝ) / (s : ℝ))
    ∫ x : ℝ, x ^ j ∂μX ≤ 2 * A ^ j := by
  intro A
  have hm2s_pos : 0 < ∫ x : ℝ, x ^ (2 * s) ∂μX := by
    have h := hpos (s - 1); rwa [show s - 1 + 1 = s by omega] at h
  have hA_pos : 0 < A := Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hm2s_pos) _
  have hA_pow : A ^ (2 * s) = ∫ x : ℝ, x ^ (2 * s) ∂μX := by
    have hAs : A ^ s = Real.sqrt (∫ x : ℝ, x ^ (2 * s) ∂μX) := by
      dsimp only [A]; rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg _),
        one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    conv_lhs => rw [show 2 * s = s * 2 by ring, pow_mul, hAs, Real.sq_sqrt hm2s_pos.le]
  have hpt : ∀ x : ℝ, 0 ≤ x → x ^ j ≤ A ^ j + (A ^ j / A ^ (2 * s)) * x ^ (2 * s) := fun x hx ↦ by
    rcases le_or_gt x A with hle | hgt
    · have : 0 ≤ (A ^ j / A ^ (2 * s)) * x ^ (2 * s) := by positivity
      linarith [pow_le_pow_left₀ hx hle j]
    · have hmul := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ ((one_le_div hA_pos).mpr hgt.le) hjs) (pow_nonneg hA_pos.le j)
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero j hA_pos.ne'), div_pow] at hmul
      linarith [pow_nonneg hA_pos.le j, show A ^ j * (x ^ (2 * s) / A ^ (2 * s)) =
        (A ^ j / A ^ (2 * s)) * x ^ (2 * s) by ring]
  calc ∫ x : ℝ, x ^ j ∂μX
    _ ≤ ∫ x : ℝ, (A ^ j + (A ^ j / A ^ (2 * s)) * x ^ (2 * s)) ∂μX :=
        integral_mono_ae (hint j) ((integrable_const _).add ((hint (2 * s)).const_mul _))
          (hnn.mono fun x hx ↦ hpt x hx)
    _ = 2 * A ^ j := by
        rw [integral_add (integrable_const _) ((hint (2 * s)).const_mul _), integral_const,
          probReal_univ, one_smul, integral_const_mul, ← hA_pow,
          div_mul_cancel₀ _ (pow_ne_zero (2 * s) hA_pos.ne')]; ring

/-- **Carleman preservation for mixed Poisson distributions**: if `μX` is a Borel probability
measure on `ℝ` supported on `[0, ∞)` with all moments finite and satisfying Carleman's divergence
criterion, then for every `ρ : ℝ≥0`, `(mixedPoissonRealLaw ρ (μX : Measure ℝ)).map Nat.cast`
also satisfies Carleman's divergence criterion. -/
theorem satisfiesCarlemanSeries_mixedPoissonRealLaw_of_carleman (μX : ProbabilityMeasure ℝ)
    (hnn : 0 ≤ᵐ[(μX : Measure ℝ)] (id : ℝ → ℝ))
    (hint : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (μX : Measure ℝ))
    (hcarl : SatisfiesCarlemanSeries
      (fun n : ℕ ↦ Real.sqrt (∫ x : ℝ, x ^ (2 * n) ∂(μX : Measure ℝ))))
    (ρ : ℝ≥0) :
    SatisfiesCarlemanSeries (fun n : ℕ ↦ Real.sqrt (∫ y : ℝ, y ^ (2 * n)
      ∂((mixedPoissonRealLaw ρ (μX : Measure ℝ)).map (Nat.cast : ℕ → ℝ)))) := by
  let ν : Measure ℝ := (mixedPoissonRealLaw ρ (μX : Measure ℝ)).map (Nat.cast : ℕ → ℝ)
  have hμ_nn : ∀ k : ℕ, 0 ≤ ∫ x : ℝ, x ^ (2 * k) ∂(μX : Measure ℝ) := fun k ↦
    integral_nonneg fun x ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) k
  by_cases hzero : ∃ n : ℕ, ∫ x : ℝ, x ^ (2 * (n + 1)) ∂(μX : Measure ℝ) = 0
  · obtain ⟨n, hn⟩ := hzero
    have hdirac := measure_eq_dirac_zero_of_integral_even_pow_eq_zero (hint (2 * (n + 1))) hn
    refine satisfiesCarlemanSeries_of_exists_nonpos ⟨0, ?_⟩
    have hmom2 : ∫ y : ℝ, y ^ (2 * (0 + 1)) ∂ν = 0 := by
      dsimp only [ν]; rw [integral_pow_map_cast_mixedPoissonRealLaw hnn hint ρ 2, hdirac]
      simp [Finset.sum_range_succ, Nat.stirlingSecond]
    change Real.sqrt (∫ y : ℝ, y ^ (2 * (0 + 1)) ∂ν) ≤ 0; rw [hmom2, Real.sqrt_zero]
  · push Not at hzero
    have hpos : ∀ n : ℕ, 0 < ∫ x : ℝ, x ^ (2 * (n + 1)) ∂(μX : Measure ℝ) := fun n ↦
      lt_of_le_of_ne (hμ_nn (n + 1)) (Ne.symm (hzero n))
    let a : ℕ → ℝ := fun n ↦
      (Real.sqrt (∫ x : ℝ, x ^ (2 * (n + 1)) ∂(μX : Measure ℝ))) ^ ((1 : ℝ) / ((n : ℝ) + 1))
    have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ Real.rpow_pos_of_pos (Real.sqrt_pos.mpr (hpos n)) _
    have ha_nsum : ¬ Summable (fun n : ℕ ↦ (a n)⁻¹) := by
      rcases hcarl with ⟨n, hn⟩ | hnsum
      · exact absurd hn (Real.sqrt_pos.mpr (hpos n)).not_ge
      · refine fun hs ↦ hnsum (hs.congr_atTop (Eventually.of_forall fun n ↦ ?_))
        dsimp only [a]; rw [← Real.rpow_neg (Real.sqrt_nonneg _), ← neg_div]
    have hmax_nsum := not_summable_inv_max_two_mul_succ_of_monotone
      (monotone_even_moment_root hint hpos) ha_pos ha_nsum
    by_cases hν_zero : ∃ n : ℕ, Real.sqrt (∫ y : ℝ, y ^ (2 * (n + 1)) ∂ν) ≤ 0
    · exact satisfiesCarlemanSeries_of_exists_nonpos hν_zero
    · push Not at hν_zero
      refine Or.inr fun hsum ↦ ?_
      let C : ℝ := 8 * Real.exp 1 * max (ρ : ℝ) 1
      have hC_pos : 0 < C := by positivity
      have hmom_bound : ∀ n : ℕ, ∫ y : ℝ, y ^ (2 * (n + 1)) ∂ν ≤
          (C * max (2 * ((n : ℝ) + 1)) (a n)) ^ (2 * (n + 1)) := fun n ↦ by
        let s : ℕ := n + 1
        let B : ℝ := max (2 * ((n : ℝ) + 1)) (a n)
        have hB_pos : 0 < B := lt_of_lt_of_le (ha_pos n) (le_max_right _ _)
        have h2s_le_B : ((2 * s : ℕ) : ℝ) ≤ B := by
          rw [show ((2 * s : ℕ) : ℝ) = 2 * ((n : ℝ) + 1) by dsimp only [s]; push_cast; ring]
          exact le_max_left _ _
        have hA_le_B : (Real.sqrt (∫ x : ℝ, x ^ (2 * s) ∂(μX : Measure ℝ))) ^ ((1 : ℝ) / (s : ℝ)) ≤
            B := by
          have : (Real.sqrt (∫ x : ℝ, x ^ (2 * s) ∂(μX : Measure ℝ))) ^ ((1 : ℝ) / (s : ℝ)) =
              a n := by dsimp only [a, s]; push_cast; rfl
          exact this ▸ le_max_right _ _
        have hS0 : Nat.stirlingSecond (2 * s) 0 = 0 := by
          rw [show 2 * s = (2 * s - 1) + 1 by omega, Nat.stirlingSecond_succ_zero]
        rw [integral_pow_map_cast_mixedPoissonRealLaw hnn hint ρ (2 * s),
          Finset.sum_range_eq_add_Ico _ (Nat.succ_pos (2 * s)), hS0,
          Nat.cast_zero, zero_mul, zero_mul, zero_add]
        have hterm_le : ∀ j ∈ Finset.Ico 1 (2 * s + 1),
            (Nat.stirlingSecond (2 * s) j : ℝ) * (ρ : ℝ) ^ j * ∫ x : ℝ, x ^ j ∂(μX : Measure ℝ) ≤
              2 * (2 * Real.exp 1 * max (ρ : ℝ) 1 * B) ^ (2 * s) := fun j hj ↦ by
          have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
          have hjs : j ≤ 2 * s := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
          have hS : (Nat.stirlingSecond (2 * s) j : ℝ) ≤
              (2 : ℝ) ^ (2 * s) * B ^ (2 * s - j) * (Real.exp 1) ^ (2 * s) := by
            have hB1 : ((2 * s : ℕ) : ℝ) ^ (2 * s - j) ≤ B ^ (2 * s - j) :=
              pow_le_pow_left₀ (by positivity) h2s_le_B _
            have hexp1 : (Real.exp 1) ^ j ≤ (Real.exp 1) ^ (2 * s) :=
              pow_le_pow_right₀ (by linarith [Real.add_one_lt_exp (one_ne_zero)]) hjs
            exact (stirlingSecond_two_mul_le (Nat.succ_pos n) hj1 hjs).trans (by gcongr)
          have hρ_le : (ρ : ℝ) ^ j ≤ (max (ρ : ℝ) 1) ^ (2 * s) :=
            (pow_le_pow_left₀ (NNReal.coe_nonneg ρ) (le_max_left _ _) j).trans
              (pow_le_pow_right₀ (le_max_right _ _) hjs)
          have hμ_le : ∫ x : ℝ, x ^ j ∂(μX : Measure ℝ) ≤ 2 * B ^ j :=
            (integral_pow_le_two_mul_even_root_pow hnn hint hpos (Nat.succ_pos n) hjs).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hA_le_B j) zero_le_two)
          have hμ_nn : 0 ≤ ∫ x : ℝ, x ^ j ∂(μX : Measure ℝ) :=
            integral_nonneg_of_ae (hnn.mono fun x hx ↦ pow_nonneg hx j)
          calc (Nat.stirlingSecond (2 * s) j : ℝ) * (ρ : ℝ) ^ j *
                ∫ x : ℝ, x ^ j ∂(μX : Measure ℝ)
            _ ≤ ((2 : ℝ) ^ (2 * s) * B ^ (2 * s - j) * (Real.exp 1) ^ (2 * s)) *
                  (max (ρ : ℝ) 1) ^ (2 * s) * (2 * B ^ j) := by gcongr
            _ = 2 * (2 * Real.exp 1 * max (ρ : ℝ) 1 * B) ^ (2 * s) := by
                have hpow : B ^ (2 * s - j) * B ^ j = B ^ (2 * s) := by
                  rw [← pow_add, show 2 * s - j + j = 2 * s by omega]
                rw [mul_pow, mul_pow, mul_pow, ← hpow]; ring
        have hcount : ((Finset.Ico 1 (2 * s + 1)).card : ℝ) * 2 ≤ (4 : ℝ) ^ (2 * s) := by
          rw [Nat.card_Ico, show 2 * s + 1 - 1 = 2 * s by omega]
          have h2_le : 2 ≤ 2 ^ (2 * s) := by
            calc 2 = 2 ^ 1 := (pow_one 2).symm
              _ ≤ 2 ^ (2 * s) := Nat.pow_le_pow_right (by decide) (by omega)
          have hnat : 2 * s * 2 ≤ 4 ^ (2 * s) := calc
            2 * s * 2 ≤ 2 ^ (2 * s) * 2 ^ (2 * s) :=
              Nat.mul_le_mul (Nat.lt_two_pow_self (n := 2 * s)).le h2_le
            _ = (2 * 2) ^ (2 * s) := (mul_pow 2 2 (2 * s)).symm
            _ = 4 ^ (2 * s) := by norm_num
          exact_mod_cast hnat
        calc ∑ j ∈ Finset.Ico 1 (2 * s + 1),
              (Nat.stirlingSecond (2 * s) j : ℝ) * (ρ : ℝ) ^ j *
                ∫ x : ℝ, x ^ j ∂(μX : Measure ℝ)
          _ ≤ ∑ _j ∈ Finset.Ico 1 (2 * s + 1),
                2 * (2 * Real.exp 1 * max (ρ : ℝ) 1 * B) ^ (2 * s) :=
              Finset.sum_le_sum hterm_le
          _ = (((Finset.Ico 1 (2 * s + 1)).card : ℝ) * 2) *
                (2 * Real.exp 1 * max (ρ : ℝ) 1 * B) ^ (2 * s) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ (4 : ℝ) ^ (2 * s) * (2 * Real.exp 1 * max (ρ : ℝ) 1 * B) ^ (2 * s) := by gcongr
          _ = (C * B) ^ (2 * s) := by rw [← mul_pow]; congr 1; dsimp only [C]; ring
      have hterm_ge : ∀ n : ℕ, C⁻¹ * (max (2 * ((n : ℝ) + 1)) (a n))⁻¹ ≤
          (Real.sqrt (∫ y : ℝ, y ^ (2 * (n + 1)) ∂ν)) ^ (-(1 : ℝ) / ((n : ℝ) + 1)) := fun n ↦ by
        have hB_pos : 0 < max (2 * ((n : ℝ) + 1)) (a n) :=
          lt_of_lt_of_le (ha_pos n) (le_max_right _ _)
        have hsqrt_le : Real.sqrt (∫ y : ℝ, y ^ (2 * (n + 1)) ∂ν) ≤
            (C * max (2 * ((n : ℝ) + 1)) (a n)) ^ (n + 1) := Real.sqrt_le_iff.mpr
          ⟨by positivity, by rw [← pow_mul, mul_comm (n + 1) 2]; exact hmom_bound n⟩
        have hrhs_eq : ((C * max (2 * ((n : ℝ) + 1)) (a n)) ^ (n + 1) : ℝ) ^
            (-(1 : ℝ) / ((n : ℝ) + 1)) = C⁻¹ * (max (2 * ((n : ℝ) + 1)) (a n))⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            show ((n + 1 : ℕ) : ℝ) * (-(1 : ℝ) / ((n : ℝ) + 1)) = -1 by push_cast; field_simp,
            Real.rpow_neg_one, mul_inv]
        rw [← hrhs_eq]
        exact Real.rpow_le_rpow_of_nonpos (hν_zero n) hsqrt_le
          (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
      have hsum_max : Summable (fun n : ℕ ↦ (max (2 * ((n : ℝ) + 1)) (a n))⁻¹) := by
        simpa [← mul_assoc, mul_inv_cancel₀ hC_pos.ne'] using
          (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_ge hsum).mul_left C
      exact hmax_nsum (by convert hsum_max using 2)

/-- **Moment determinacy of mixed Poisson laws under Carleman's condition**: if `μX` is a
probability measure on `ℝ` supported on `[0, ∞)` with all moments finite and satisfying Carleman's
condition, then `((mixedPoissonRealLaw ρ (μX : Measure ℝ)).map Nat.cast).toProbabilityMeasure` is
`IsMomentDeterminate` for every `ρ : ℝ≥0`. -/
theorem isMomentDeterminate_mixedPoissonRealLaw_of_carleman (μX : ProbabilityMeasure ℝ)
    (hnn : 0 ≤ᵐ[(μX : Measure ℝ)] (id : ℝ → ℝ))
    (hint : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (μX : Measure ℝ))
    (hcarl : SatisfiesCarlemanSeries
      (fun n : ℕ ↦ Real.sqrt (∫ x : ℝ, x ^ (2 * n) ∂(μX : Measure ℝ))))
    (ρ : ℝ≥0) :
    IsMomentDeterminate
      (((mixedPoissonRealLaw ρ (μX : Measure ℝ)).map (Nat.cast : ℕ → ℝ)).toProbabilityMeasure) :=
  isMomentDeterminate_of_carleman
    (fun k ↦ integrable_pow_map_cast_mixedPoissonRealLaw hint ρ k)
    (satisfiesCarlemanSeries_mixedPoissonRealLaw_of_carleman μX hnn hint hcarl ρ)

/-- Random-variable Carleman preservation for `Y ~ mixedPoissonRealLaw ρ (P'.map X)`. -/
theorem satisfiesCarlemanSeries_of_hasLaw_mixedPoissonRealLaw_of_carleman
    {Ω' Ω'' : Type*} [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {P_Y : Measure Ω''}
    {X : Ω' → ℝ} (hX : AEMeasurable X P') (hX_nn : 0 ≤ᵐ[P'] X)
    (hint_X : ∀ k : ℕ, Integrable (fun ω ↦ X ω ^ k) P')
    (hcarl_X : SatisfiesCarlemanSeries (fun n : ℕ ↦ Real.sqrt (∫ ω, X ω ^ (2 * n) ∂P')))
    {ρ : ℝ≥0} {Y : Ω'' → ℕ} (hY : HasLaw Y (mixedPoissonRealLaw ρ (P'.map X)) P_Y) :
    SatisfiesCarlemanSeries (fun n : ℕ ↦ Real.sqrt (∫ ω, (Y ω : ℝ) ^ (2 * n) ∂P_Y)) := by
  let μX : ProbabilityMeasure ℝ := (P'.map X).toProbabilityMeasure
  have hcarl_map :
      SatisfiesCarlemanSeries (fun n : ℕ ↦ Real.sqrt (∫ x : ℝ, x ^ (2 * n) ∂(μX : Measure ℝ))) := by
    convert hcarl_X using 3 with n
    exact integral_map hX (continuous_pow (2 * n)).aestronglyMeasurable
  have hcarl_mp := satisfiesCarlemanSeries_mixedPoissonRealLaw_of_carleman μX
    ((ae_map_iff hX measurableSet_Ici).mpr hX_nn)
    (fun k ↦ (integrable_map_measure (continuous_pow k).aestronglyMeasurable hX).mpr (hint_X k))
    hcarl_map ρ
  convert hcarl_mp using 3 with n
  change ∫ ω, (Y ω : ℝ) ^ (2 * n) ∂P_Y =
    ∫ y : ℝ, y ^ (2 * n) ∂((mixedPoissonRealLaw ρ (P'.map X)).map (Nat.cast : ℕ → ℝ))
  rw [map_natCast_eq_of_hasLaw hY]
  exact (integral_map (measurable_natCast.comp_aemeasurable hY.aemeasurable)
    (continuous_pow (2 * n)).aestronglyMeasurable).symm

/-- Random-variable moment determinacy for `Y ~ mixedPoissonRealLaw ρ (P'.map X)` under
Carleman's condition on `X`. -/
theorem isMomentDeterminate_of_hasLaw_mixedPoissonRealLaw_of_carleman
    {Ω' Ω'' : Type*} [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {P_Y : Measure Ω''} [IsProbabilityMeasure P_Y]
    {X : Ω' → ℝ} (hX : AEMeasurable X P') (hX_nn : 0 ≤ᵐ[P'] X)
    (hint_X : ∀ k : ℕ, Integrable (fun ω ↦ X ω ^ k) P')
    (hcarl_X : SatisfiesCarlemanSeries (fun n : ℕ ↦ Real.sqrt (∫ ω, X ω ^ (2 * n) ∂P')))
    {ρ : ℝ≥0} {Y : Ω'' → ℕ} (hY : HasLaw Y (mixedPoissonRealLaw ρ (P'.map X)) P_Y) :
    IsMomentDeterminate ((P_Y.map (fun ω ↦ (Y ω : ℝ))).toProbabilityMeasure) := by
  let μX : ProbabilityMeasure ℝ := (P'.map X).toProbabilityMeasure
  have hcarl_map :
      SatisfiesCarlemanSeries (fun n : ℕ ↦ Real.sqrt (∫ x : ℝ, x ^ (2 * n) ∂(μX : Measure ℝ))) := by
    convert hcarl_X using 3 with n
    exact integral_map hX (continuous_pow (2 * n)).aestronglyMeasurable
  have hdet := isMomentDeterminate_mixedPoissonRealLaw_of_carleman μX
    ((ae_map_iff hX measurableSet_Ici).mpr hX_nn)
    (fun k ↦ (integrable_map_measure (continuous_pow k).aestronglyMeasurable hX).mpr (hint_X k))
    hcarl_map ρ
  convert hdet using 1
  exact Subtype.ext (map_natCast_eq_of_hasLaw hY).symm

end CarlemanPreservation

/-! ### Lemma 1(i): Scaling Limit `X_n / λ_n → X` When `λ_n → ∞` -/

section PartOne

/-- **Lemma 1(i)**: if `λ_n > 0` with `λ_n → ∞` and the rescaled
falling-factorial moments `E[(X_n)_s] / λ_n^s` converge to `E[X^s]` for all `s ≥ 1`, where the
law of `X` is moment-determinate, then all raw moments of `X_n / λ_n` converge to those of `X`
and `X_n / λ_n` converges in distribution to `X`. -/
theorem mainLemma_div_tendsto_of_lam_tendsto_atTop
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X_seq : (n : ℕ) → Ω n → ℝ) (hX_seq : ∀ n, AEMeasurable (X_seq n) (P n))
    (lam : ℕ → ℝ) (hlam_pos : ∀ n, 0 < lam n) (hlam_top : Tendsto lam atTop atTop)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (X : Ω' → ℝ) (hX : AEMeasurable X P')
    (hdet : IsMomentDeterminate ((P'.map X).toProbabilityMeasure))
    (hint_Xn : ∀ s : ℕ, ∀ᶠ n in atTop, Integrable (fun ω ↦ X_seq n ω ^ s) (P n))
    (hfac : ∀ s : ℕ, 1 ≤ s →
      Tendsto (fun n ↦ factorialMoment (X_seq n) s (P n) / lam n ^ s) atTop
        (𝓝 (∫ ω, X ω ^ s ∂P'))) :
    (∀ s : ℕ, Tendsto (fun n ↦ ∫ ω, (X_seq n ω / lam n) ^ s ∂P n) atTop
      (𝓝 (∫ ω, X ω ^ s ∂P'))) ∧
      TendstoInDistribution (fun n ω ↦ X_seq n ω / lam n) atTop X P P' := by
  have hmom : ∀ s : ℕ,
      Tendsto (fun n ↦ ∫ ω, (X_seq n ω / lam n) ^ s ∂P n) atTop (𝓝 (∫ ω, X ω ^ s ∂P')) := by
    intro s
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp only [pow_zero, integral_const, probReal_univ, one_smul]; exact tendsto_const_nhds
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
      have hev_int := (eventually_all_finite (Set.finite_Iic (t + 1))).mpr fun k _ ↦ hint_Xn k
      have hev_eq : ∀ᶠ n in atTop, ∫ ω, (X_seq n ω / lam n) ^ (t + 1) ∂P n =
          factorialMoment (X_seq n) (t + 1) (P n) / lam n ^ (t + 1) +
            ∑ k ∈ Finset.Ico 1 (t + 1), (Nat.stirlingSecond (t + 1) k : ℝ) *
              ((factorialMoment (X_seq n) k (P n) / lam n ^ k) * (lam n ^ (t + 1 - k))⁻¹) := by
        filter_upwards [hev_int] with n hn_int
        have hdiv : ∫ ω, (X_seq n ω / lam n) ^ (t + 1) ∂P n =
            moment (X_seq n) (t + 1) (P n) / lam n ^ (t + 1) := by
          simp_rw [div_pow, div_eq_mul_inv, mul_comm _ ((lam n ^ (t + 1))⁻¹)]
          rw [integral_const_mul, moment_def]; simp only [Pi.pow_apply, mul_comm ((lam n ^ _)⁻¹)]
        rw [hdiv, moment_eq_sum_stirlingSecond_factorialMoment hn_int, Finset.sum_div,
          Finset.sum_range_succ, Nat.stirlingSecond_self, Nat.cast_one, one_mul,
          Finset.sum_range_eq_add_Ico _ (Nat.succ_pos t), Nat.stirlingSecond_succ_zero,
          Nat.cast_zero, zero_mul, zero_div, zero_add, add_comm]
        congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [mul_div_assoc, show lam n ^ (t + 1) = lam n ^ k * lam n ^ (t + 1 - k) by
          rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Ico.mp hk).2.le]]
        field_simp [(hlam_pos n).ne']
      have hsum_zero := tendsto_stirling_tail_zero (s := t + 1) (Finset.Ico 1 (t + 1))
        (fun k hk ↦ (Finset.mem_Ico.mp hk).2) hlam_top
        (c := fun k n ↦ factorialMoment (X_seq n) k (P n) / lam n ^ k)
        (fun k hk ↦ ⟨∫ ω, X ω ^ k ∂P', hfac k (Finset.mem_Ico.mp hk).1⟩)
      have hadd := (hfac (t + 1) hs).add hsum_zero
      rw [add_zero] at hadd; exact hadd.congr' (hev_eq.mono fun _ h ↦ h.symm)
  refine ⟨hmom, tendstoInDistribution_of_tendsto_pow (fun n ↦ (hX_seq n).div_const (lam n))
    hX hdet (fun k ↦ (hint_Xn k).mono fun n hn ↦ ?_) hmom⟩
  rw [show (fun ω ↦ (X_seq n ω / lam n) ^ k) = fun ω ↦ X_seq n ω ^ k / lam n ^ k from
    funext fun _ ↦ div_pow _ _ _]
  exact hn.div_const (lam n ^ k)

/-- Carleman-condition variant of `mainLemma_div_tendsto_of_lam_tendsto_atTop`. -/
theorem mainLemma_div_tendsto_of_lam_tendsto_atTop_of_carleman
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X_seq : (n : ℕ) → Ω n → ℝ) (hX_seq : ∀ n, AEMeasurable (X_seq n) (P n))
    (lam : ℕ → ℝ) (hlam_pos : ∀ n, 0 < lam n) (hlam_top : Tendsto lam atTop atTop)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (X : Ω' → ℝ) (hX : AEMeasurable X P')
    (hint_X : ∀ s : ℕ, Integrable (fun ω ↦ X ω ^ s) P')
    (hcarl : SatisfiesCarlemanSeries (fun n : ℕ ↦ Real.sqrt (∫ ω, X ω ^ (2 * n) ∂P')))
    (hint_Xn : ∀ s : ℕ, ∀ᶠ n in atTop, Integrable (fun ω ↦ X_seq n ω ^ s) (P n))
    (hfac : ∀ s : ℕ, 1 ≤ s →
      Tendsto (fun n ↦ factorialMoment (X_seq n) s (P n) / lam n ^ s) atTop
        (𝓝 (∫ ω, X ω ^ s ∂P'))) :
    (∀ s : ℕ, Tendsto (fun n ↦ ∫ ω, (X_seq n ω / lam n) ^ s ∂P n) atTop
      (𝓝 (∫ ω, X ω ^ s ∂P'))) ∧
      TendstoInDistribution (fun n ω ↦ X_seq n ω / lam n) atTop X P P' :=
  mainLemma_div_tendsto_of_lam_tendsto_atTop P X_seq hX_seq lam hlam_pos hlam_top P' X hX
    (isMomentDeterminate_map_of_carleman hX hint_X hcarl) hint_Xn hfac

/-- Literal `1 + o(1)` asymptotic variant of `mainLemma_div_tendsto_of_lam_tendsto_atTop` matching
the paper hypothesis `E[(X_n)_s] = λ_n^s * μ_s * (1 + o(1))`. -/
theorem mainLemma_div_tendsto_of_littleO
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X_seq : (n : ℕ) → Ω n → ℝ) (hX_seq : ∀ n, AEMeasurable (X_seq n) (P n))
    (lam : ℕ → ℝ) (hlam_pos : ∀ n, 0 < lam n) (hlam_top : Tendsto lam atTop atTop)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (X : Ω' → ℝ) (hX : AEMeasurable X P')
    (hint_X : ∀ s : ℕ, Integrable (fun ω ↦ X ω ^ s) P')
    (μ : ℕ → ℝ) (hμ : ∀ s : ℕ, ∫ ω, X ω ^ s ∂P' = μ s)
    (hcarl : SatisfiesCarlemanSeries (fun n : ℕ ↦ Real.sqrt (μ (2 * n))))
    (hint_Xn : ∀ s : ℕ, ∀ᶠ n in atTop, Integrable (fun ω ↦ X_seq n ω ^ s) (P n))
    (hfac : ∀ s : ℕ, 1 ≤ s → ∃ eps : ℕ → ℝ, Tendsto eps atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, factorialMoment (X_seq n) s (P n) = lam n ^ s * μ s * (1 + eps n)) :
    (∀ s : ℕ, Tendsto (fun n ↦ ∫ ω, (X_seq n ω / lam n) ^ s ∂P n) atTop
      (𝓝 (∫ ω, X ω ^ s ∂P'))) ∧
      TendstoInDistribution (fun n ω ↦ X_seq n ω / lam n) atTop X P P' :=
  mainLemma_div_tendsto_of_lam_tendsto_atTop_of_carleman P X_seq hX_seq lam hlam_pos hlam_top
    P' X hX hint_X (by simpa only [hμ] using hcarl) hint_Xn
    fun _ hs ↦ tendsto_div_of_littleO hlam_pos hμ hfac hs

end PartOne

/-! ### Lemma 1(ii): Mixed Poisson Limit `X_n → MPo(ρ X)` When `λ_n → ρ ∈ (0, ∞)` -/

section PartTwo

/-- **Lemma 1(ii)**: if `λ_n > 0` with `λ_n → ρ ∈ (0, ∞)` and
`E[(X_n)_s] / λ_n^s → E[X^s]` for all `s ≥ 1`, where `X ≥ 0` a.e. has all finite moments and
satisfies Carleman's condition, then all raw moments of `X_n` converge to those of
`Y ~ MPo(ρ X)` and `X_n → Y` in distribution. -/
theorem mainLemma_tendsto_mixedPoisson_of_lam_tendsto_pos
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X_seq : (n : ℕ) → Ω n → ℝ) (hX_seq : ∀ n, AEMeasurable (X_seq n) (P n))
    (lam : ℕ → ℝ) (hlam_pos : ∀ n, 0 < lam n)
    {ρ : ℝ} (hρ : 0 < ρ) (hlam_rho : Tendsto lam atTop (𝓝 ρ))
    {Ω' Ω'' : Type*} [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    (P' : Measure Ω') [IsProbabilityMeasure P']
    (P_Y : Measure Ω'') [IsProbabilityMeasure P_Y]
    (X : Ω' → ℝ) (hX : AEMeasurable X P') (hX_nn : 0 ≤ᵐ[P'] X)
    (hint_X : ∀ s : ℕ, Integrable (fun ω ↦ X ω ^ s) P')
    (hcarl : SatisfiesCarlemanSeries (fun n : ℕ ↦ Real.sqrt (∫ ω, X ω ^ (2 * n) ∂P')))
    (Y : Ω'' → ℕ) (hY : HasLaw Y (mixedPoissonRealLaw ρ.toNNReal (P'.map X)) P_Y)
    (hint_Xn : ∀ s : ℕ, ∀ᶠ n in atTop, Integrable (fun ω ↦ X_seq n ω ^ s) (P n))
    (hfac : ∀ s : ℕ, 1 ≤ s →
      Tendsto (fun n ↦ factorialMoment (X_seq n) s (P n) / lam n ^ s) atTop
        (𝓝 (∫ ω, X ω ^ s ∂P'))) :
    (∀ s : ℕ, Tendsto (fun n ↦ ∫ ω, X_seq n ω ^ s ∂P n) atTop
      (𝓝 (∫ ω, (Y ω : ℝ) ^ s ∂P_Y))) ∧
      TendstoInDistribution X_seq atTop (fun ω ↦ (Y ω : ℝ)) P P_Y := by
  have hfac_unscaled : ∀ j : ℕ,
      Tendsto (fun n ↦ factorialMoment (X_seq n) j (P n)) atTop
        (𝓝 (ρ ^ j * ∫ ω, X ω ^ j ∂P')) := fun j ↦ by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp only [factorialMoment_zero_right_prob, pow_zero, integral_const, probReal_univ,
        one_smul, mul_one]; exact tendsto_const_nhds
    · have hmul := (hfac j hj).mul (hlam_rho.pow j)
      rw [mul_comm (∫ ω, X ω ^ j ∂P') (ρ ^ j)] at hmul
      exact hmul.congr fun n ↦ div_mul_cancel₀ _ (pow_ne_zero j (hlam_pos n).ne')
  have hmom : ∀ s : ℕ,
      Tendsto (fun n ↦ ∫ ω, X_seq n ω ^ s ∂P n) atTop (𝓝 (∫ ω, (Y ω : ℝ) ^ s ∂P_Y)) := fun s ↦ by
    rw [integral_pow_natCast_of_hasLaw_separate hX hX_nn hint_X hρ.le hY s]
    have hev_int := (eventually_all_finite (Set.finite_Iic s)).mpr fun k _ ↦ hint_Xn k
    have hsum : Tendsto (fun n ↦ ∑ j ∈ Finset.range (s + 1),
        (Nat.stirlingSecond s j : ℝ) * factorialMoment (X_seq n) j (P n)) atTop
        (𝓝 (∑ j ∈ Finset.range (s + 1),
          (Nat.stirlingSecond s j : ℝ) * ρ ^ j * ∫ ω, X ω ^ j ∂P')) := by
      simpa only [mul_assoc] using tendsto_finsetSum (Finset.range (s + 1)) fun j _ ↦
        (tendsto_const_nhds (x := (Nat.stirlingSecond s j : ℝ))).mul (hfac_unscaled j)
    refine hsum.congr' (hev_int.mono fun n hn_int ↦ ?_)
    rw [← moment_eq_sum_stirlingSecond_factorialMoment hn_int, moment_def]; rfl
  exact ⟨hmom, tendstoInDistribution_of_tendsto_pow hX_seq
    (measurable_natCast.comp_aemeasurable hY.aemeasurable)
    (isMomentDeterminate_of_hasLaw_mixedPoissonRealLaw_of_carleman hX hX_nn hint_X hcarl hY)
    hint_Xn hmom⟩

/-- Literal `1 + o(1)` asymptotic variant of `mainLemma_tendsto_mixedPoisson_of_lam_tendsto_pos`.
-/
theorem mainLemma_tendsto_mixedPoisson_of_littleO
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X_seq : (n : ℕ) → Ω n → ℝ) (hX_seq : ∀ n, AEMeasurable (X_seq n) (P n))
    (lam : ℕ → ℝ) (hlam_pos : ∀ n, 0 < lam n)
    {ρ : ℝ} (hρ : 0 < ρ) (hlam_rho : Tendsto lam atTop (𝓝 ρ))
    {Ω' Ω'' : Type*} [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    (P' : Measure Ω') [IsProbabilityMeasure P']
    (P_Y : Measure Ω'') [IsProbabilityMeasure P_Y]
    (X : Ω' → ℝ) (hX : AEMeasurable X P') (hX_nn : 0 ≤ᵐ[P'] X)
    (hint_X : ∀ s : ℕ, Integrable (fun ω ↦ X ω ^ s) P')
    (μ : ℕ → ℝ) (hμ : ∀ s : ℕ, ∫ ω, X ω ^ s ∂P' = μ s)
    (hcarl : SatisfiesCarlemanSeries (fun n : ℕ ↦ Real.sqrt (μ (2 * n))))
    (Y : Ω'' → ℕ) (hY : HasLaw Y (mixedPoissonRealLaw ρ.toNNReal (P'.map X)) P_Y)
    (hint_Xn : ∀ s : ℕ, ∀ᶠ n in atTop, Integrable (fun ω ↦ X_seq n ω ^ s) (P n))
    (hfac : ∀ s : ℕ, 1 ≤ s → ∃ eps : ℕ → ℝ, Tendsto eps atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, factorialMoment (X_seq n) s (P n) = lam n ^ s * μ s * (1 + eps n)) :
    (∀ s : ℕ, Tendsto (fun n ↦ ∫ ω, X_seq n ω ^ s ∂P n) atTop
      (𝓝 (∫ ω, (Y ω : ℝ) ^ s ∂P_Y))) ∧
      TendstoInDistribution X_seq atTop (fun ω ↦ (Y ω : ℝ)) P P_Y :=
  mainLemma_tendsto_mixedPoisson_of_lam_tendsto_pos P X_seq hX_seq lam hlam_pos hρ hlam_rho P' P_Y
    X hX hX_nn hint_X (by simpa only [hμ] using hcarl) Y hY hint_Xn
    fun _ hs ↦ tendsto_div_of_littleO hlam_pos hμ hfac hs

end PartTwo

/-! ### Lemma 1 Final Clause: Mixed Poisson Scaling Limit `Y_ρ / ρ → X` as `ρ → ∞` -/

section FinalClause

/-- **Lemma 1, final clause**: if `Y ρ ~ MPo(ρ X)` eventually as
`ρ → ∞` (`ρ : ℝ`), where `X ≥ 0` a.e. has all finite moments and its law is moment-determinate,
then all raw moments of `Y ρ / ρ` converge to those of `X` and `Y ρ / ρ → X` in distribution as
`ρ → ∞`. -/
theorem mainLemma_mixedPoisson_div_tendsto
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (X : Ω' → ℝ) (hX : AEMeasurable X P') (hX_nn : 0 ≤ᵐ[P'] X)
    (hdet : IsMomentDeterminate ((P'.map X).toProbabilityMeasure))
    {Ω'' : ℝ → Type*} [∀ ρ, MeasurableSpace (Ω'' ρ)]
    (P_Y : (ρ : ℝ) → Measure (Ω'' ρ)) [∀ ρ, IsProbabilityMeasure (P_Y ρ)]
    (Y : (ρ : ℝ) → Ω'' ρ → ℕ) (hY_meas : ∀ ρ : ℝ, AEMeasurable (Y ρ) (P_Y ρ))
    (hY_law : ∀ᶠ ρ in atTop,
      HasLaw (Y ρ) (mixedPoissonRealLaw ρ.toNNReal (P'.map X)) (P_Y ρ)) :
    (∀ s : ℕ, Tendsto (fun ρ ↦ ∫ ω, ((Y ρ ω : ℝ) / ρ) ^ s ∂P_Y ρ) atTop
      (𝓝 (∫ ω, X ω ^ s ∂P'))) ∧
      TendstoInDistribution (fun ρ ω ↦ (Y ρ ω : ℝ) / ρ) atTop X P_Y P' := by
  have hint_X : ∀ s : ℕ, Integrable (fun ω ↦ X ω ^ s) P' := fun s ↦
    (integrable_map_measure (continuous_pow s).aestronglyMeasurable hX).mp (hdet.integrable_pow s)
  have hev_int : ∀ s : ℕ, ∀ᶠ ρ in atTop,
      Integrable (fun ω ↦ ((Y ρ ω : ℝ) / ρ) ^ s) (P_Y ρ) := fun s ↦ by
    filter_upwards [hY_law, eventually_gt_atTop (0 : ℝ)] with ρ hρ_law _
    have hint_cast : Integrable (fun y : ℝ ↦ y ^ s) ((P_Y ρ).map (fun ω ↦ (Y ρ ω : ℝ))) := by
      rw [← map_natCast_eq_of_hasLaw hρ_law]
      exact integrable_pow_map_cast_mixedPoissonRealLaw
        (fun k ↦ (integrable_map_measure (continuous_pow k).aestronglyMeasurable hX).mpr
          (hint_X k)) ρ.toNNReal s
    have hYs : Integrable (fun ω ↦ (Y ρ ω : ℝ) ^ s) (P_Y ρ) :=
      (integrable_map_measure (continuous_pow s).aestronglyMeasurable
        (measurable_natCast.comp_aemeasurable (hY_meas ρ))).mp hint_cast
    rw [show (fun ω ↦ ((Y ρ ω : ℝ) / ρ) ^ s) = fun ω ↦ (Y ρ ω : ℝ) ^ s / ρ ^ s from
      funext fun _ ↦ div_pow _ _ _]
    exact hYs.div_const (ρ ^ s)
  have hmom : ∀ s : ℕ,
      Tendsto (fun ρ ↦ ∫ ω, ((Y ρ ω : ℝ) / ρ) ^ s ∂P_Y ρ) atTop (𝓝 (∫ ω, X ω ^ s ∂P')) := by
    intro s
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp only [pow_zero, integral_const, probReal_univ, one_smul]; exact tendsto_const_nhds
    · have hev_eq : ∀ᶠ ρ in atTop, ∫ ω, ((Y ρ ω : ℝ) / ρ) ^ s ∂P_Y ρ =
          ∫ ω, X ω ^ s ∂P' + ∑ j ∈ Finset.range s,
            (Nat.stirlingSecond s j : ℝ) * (∫ ω, X ω ^ j ∂P') * (ρ ^ (s - j))⁻¹ := by
        filter_upwards [hY_law, eventually_gt_atTop (0 : ℝ)] with ρ hρ_law hρ_pos
        have hY_pow := integral_pow_natCast_of_hasLaw_separate hX hX_nn hint_X hρ_pos.le hρ_law s
        have hdiv :
            ∫ ω, ((Y ρ ω : ℝ) / ρ) ^ s ∂P_Y ρ = (∫ ω, (Y ρ ω : ℝ) ^ s ∂P_Y ρ) / ρ ^ s := by
          simp_rw [div_pow, div_eq_mul_inv, mul_comm _ ((ρ ^ s)⁻¹)]
          rw [integral_const_mul, mul_comm ((ρ ^ s)⁻¹)]
        rw [hdiv, hY_pow, Finset.sum_div, Finset.sum_range_succ, Nat.stirlingSecond_self,
          Nat.cast_one, one_mul, mul_div_cancel_left₀ _ (pow_ne_zero s hρ_pos.ne'), add_comm]
        congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [show ρ ^ s = ρ ^ j * ρ ^ (s - j) by
          rw [← pow_add, Nat.add_sub_of_le (Finset.mem_range.mp hj).le]]
        field_simp [hρ_pos.ne']
      have hsum_zero : Tendsto (fun ρ : ℝ ↦ ∑ j ∈ Finset.range s,
          (Nat.stirlingSecond s j : ℝ) * (∫ ω, X ω ^ j ∂P') * (ρ ^ (s - j))⁻¹) atTop (𝓝 0) := by
        simpa only [mul_assoc, id_eq] using tendsto_stirling_tail_zero (Finset.range s)
          (fun _ hj ↦ Finset.mem_range.mp hj) tendsto_id
          (c := fun j _ ↦ ∫ ω, X ω ^ j ∂P') (fun j _ ↦ ⟨_, tendsto_const_nhds⟩)
      have hadd := (tendsto_const_nhds (x := ∫ ω, X ω ^ s ∂P')).add hsum_zero
      rw [add_zero] at hadd; exact hadd.congr' (hev_eq.mono fun _ h ↦ h.symm)
  refine ⟨hmom, ?_⟩
  have hmeas_div : ∀ ρ : ℝ, AEMeasurable (fun ω ↦ (Y ρ ω : ℝ) / ρ) (P_Y ρ) := fun ρ ↦
    (measurable_natCast.comp_aemeasurable (hY_meas ρ)).div_const ρ
  refine (tendstoInDistribution_iff_forall_seq_tendsto hmeas_div hX).mpr fun u hu ↦ ?_
  exact tendstoInDistribution_of_tendsto_pow (fun n ↦ hmeas_div (u n)) hX hdet
    (fun k ↦ hu.eventually (hev_int k)) (fun k ↦ (hmom k).comp hu)

/-- Carleman-condition variant of `mainLemma_mixedPoisson_div_tendsto`. -/
theorem mainLemma_mixedPoisson_div_tendsto_of_carleman
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (X : Ω' → ℝ) (hX : AEMeasurable X P') (hX_nn : 0 ≤ᵐ[P'] X)
    (hint_X : ∀ s : ℕ, Integrable (fun ω ↦ X ω ^ s) P')
    (hcarl : SatisfiesCarlemanSeries (fun n : ℕ ↦ Real.sqrt (∫ ω, X ω ^ (2 * n) ∂P')))
    {Ω'' : ℝ → Type*} [∀ ρ, MeasurableSpace (Ω'' ρ)]
    (P_Y : (ρ : ℝ) → Measure (Ω'' ρ)) [∀ ρ, IsProbabilityMeasure (P_Y ρ)]
    (Y : (ρ : ℝ) → Ω'' ρ → ℕ) (hY_meas : ∀ ρ : ℝ, AEMeasurable (Y ρ) (P_Y ρ))
    (hY_law : ∀ᶠ ρ in atTop,
      HasLaw (Y ρ) (mixedPoissonRealLaw ρ.toNNReal (P'.map X)) (P_Y ρ)) :
    (∀ s : ℕ, Tendsto (fun ρ ↦ ∫ ω, ((Y ρ ω : ℝ) / ρ) ^ s ∂P_Y ρ) atTop
      (𝓝 (∫ ω, X ω ^ s ∂P'))) ∧
      TendstoInDistribution (fun ρ ω ↦ (Y ρ ω : ℝ) / ρ) atTop X P_Y P' :=
  mainLemma_mixedPoisson_div_tendsto P' X hX hX_nn
    (isMomentDeterminate_map_of_carleman hX hint_X hcarl) P_Y Y hY_meas hY_law

end FinalClause

end Papers.arxiv_2502_08274
