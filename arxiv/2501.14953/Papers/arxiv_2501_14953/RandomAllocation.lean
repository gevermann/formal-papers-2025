module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zdzislaw Burda, Desmond A. Johnston,
   "Partition Function Zeros of Paths and Normalization Zeros of ASEPS", arXiv:2501.14953 (v1),
   https://arxiv.org/abs/2501.14953v1, DOI: https://doi.org/10.3390/e27020183. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14953.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.MeasureTheory.Integral.CircleIntegral

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Random Allocation Model: Cauchy Extraction and Ensemble Generating Functions

Formalization of Section 2 (Equations (9)--(10), (12)) and Sections 3--4 (Equations (15)--(18),
(23)--(24), (28)--(31)) of `arXiv:2501.14953v1`, covering Cauchy coefficient extraction (with the
repaired exponentiated formula in Equation (10)), power-series rescaling, canonical tuple-sum
equivalence, ensemble generating function identities, and contour integral representations.

## Main declarations

- `Papers.arxiv_2501_14953.cauchy_coeff_extraction`,
  `Papers.arxiv_2501_14953.cauchy_coeff_extraction_of_diffContOnCl`,
  `Papers.arxiv_2501_14953.cauchy_coeff_extraction_exp_log`,
  `Papers.arxiv_2501_14953.series_coeff_rescale`,
  `Papers.arxiv_2501_14953.series_coeff_eq_inv_pow_mul_rescale`,
  `Papers.arxiv_2501_14953.hasFPowerSeriesOnBall_ofScalars_of_summable`,
  `Papers.arxiv_2501_14953.boxWeight_circleIntegral`: Cauchy extraction and rescaling.
- `Papers.arxiv_2501_14953.canonicalPartition_one_box`,
  `Papers.arxiv_2501_14953.canonicalPartition_diag`,
  `Papers.arxiv_2501_14953.canonicalPartition_eq_sum_tuples`,
  `Papers.arxiv_2501_14953.fixedBoxPartition_eq_pow`,
  `Papers.arxiv_2501_14953.grandCanonicalPartition_eq_inv`,
  `Papers.arxiv_2501_14953.grandCanonicalPartition_eq_fixedParticle`,
  `Papers.arxiv_2501_14953.canonicalPartition_circleIntegral`,
  `Papers.arxiv_2501_14953.fixedParticlePartition_circleIntegral`: ensemble identities and
  contour integrals.

## Source correspondence

- `arxiv-final.tex` (`arXiv:2501.14953v1`), Sections 2--4
  (Equations (9)--(10), (12), (15)--(18), (23)--(24), (28)--(31)).
-/

public section

namespace Papers.arxiv_2501_14953

open scoped BigOperators NNReal ENNReal Topology
open Filter

/-! ### 1. Cauchy Coefficient Extraction and Power-Series Rescaling -/

/-- Shared Cauchy integral step from `cauchyPowerSeries g 0 ε = p`. -/
private lemma cauchy_coeff_of_cauchyPowerSeries_eq {g : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {ε : ℝ≥0} (hε0 : 0 < ε) (hp_eq : cauchyPowerSeries g 0 ε = p) (n : ℕ) :
    (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, (ε : ℝ)), g z / z ^ (n + 1)) =
      p n fun _ ↦ 1 := by
  have happly := congr_arg (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q n fun _ ↦ (1 : ℂ)) hp_eq
  rw [cauchyPowerSeries_apply] at happly
  rw [← happly]
  simp only [smul_eq_mul, sub_zero]
  congr 1
  refine circleIntegral.integral_congr hε0.le fun z _ ↦ ?_
  rw [one_div, inv_pow, pow_succ', div_eq_mul_inv, mul_inv]; ring

/-- Cauchy coefficient extraction on a circle `C(0, ε)` inside a ball of analyticity
`HasFPowerSeriesOnBall g p 0 r` (Equation (9)). -/
theorem cauchy_coeff_extraction {g : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {r : ℝ≥0∞} {ε : ℝ≥0} (hε0 : 0 < ε) (hεr : (ε : ℝ≥0∞) < r)
    (hg : HasFPowerSeriesOnBall g p 0 r) (n : ℕ) :
    (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, (ε : ℝ)), g z / z ^ (n + 1)) =
      p n fun _ ↦ 1 := by
  have hsub : Metric.closedBall (0 : ℂ) ε ⊆ Metric.eball (0 : ℂ) r := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    exact lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hz) hεr
  have hball := (hg.differentiableOn.mono hsub).hasFPowerSeriesOnBall hε0
  exact cauchy_coeff_of_cauchyPowerSeries_eq hε0
    (hball.hasFPowerSeriesAt.eq_formalMultilinearSeries hg.hasFPowerSeriesAt) n

/-- Cauchy coefficient extraction from `DiffContOnCl ℂ g (Metric.ball 0 ε)` for `0 < ε`. -/
theorem cauchy_coeff_extraction_of_diffContOnCl {g : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {ε : ℝ≥0} (hε0 : 0 < ε) (hg_diff : DiffContOnCl ℂ g (Metric.ball 0 ε))
    (hg_fps : HasFPowerSeriesAt g p 0) (n : ℕ) :
    (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, (ε : ℝ)), g z / z ^ (n + 1)) =
      p n fun _ ↦ 1 :=
  cauchy_coeff_of_cauchyPowerSeries_eq hε0
    ((hg_diff.hasFPowerSeriesOnBall hε0).hasFPowerSeriesAt.eq_formalMultilinearSeries hg_fps) n

/-- Repaired exponentiated Cauchy integral formula (Equation (10)):
`exp(ln g(z) - (n + 1) ln z)` equals `g(z) / z^{n+1}` on `Metric.sphere 0 ε` away from zeros of
`g`, without restricting `z` to `Complex.slitPlane`. -/
theorem cauchy_coeff_extraction_exp_log {g : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {r : ℝ≥0∞} {ε : ℝ≥0} (hε0 : 0 < ε) (hεr : (ε : ℝ≥0∞) < r)
    (hg : HasFPowerSeriesOnBall g p 0 r) (hg_ne : ∀ z ∈ Metric.sphere (0 : ℂ) ε, g z ≠ 0)
    (n : ℕ) :
    (2 * Real.pi * Complex.I)⁻¹ *
        (∮ z in C(0, (ε : ℝ)), Complex.exp (Complex.log (g z) - (n + 1 : ℂ) * Complex.log z)) =
      p n fun _ ↦ 1 := by
  rw [← cauchy_coeff_extraction hε0 hεr hg n]; congr 1
  refine circleIntegral.integral_congr hε0.le fun z hz ↦ ?_
  have hz_ne : z ≠ 0 := by
    rw [Metric.mem_sphere, dist_zero_right] at hz
    exact norm_ne_zero_iff.mp (hz ▸ (NNReal.coe_pos.mpr hε0).ne')
  have hcast : (n + 1 : ℂ) = ((n + 1 : ℕ) : ℂ) := by push_cast; rfl
  rw [Complex.exp_sub, Complex.exp_log (hg_ne z hz), hcast, Complex.exp_nat_mul,
    Complex.exp_log hz_ne]

/-- Power-series coefficient rescaling under `z ↦ σ * z` (Equation (12)). -/
theorem series_coeff_rescale {g : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {r : ℝ≥0∞} (hg : HasFPowerSeriesOnBall g p 0 r) (σ : ℂ) :
    HasFPowerSeriesOnBall (fun z ↦ g (σ * z))
      (p.compContinuousLinearMap (σ • ContinuousLinearMap.id ℂ ℂ)) 0
      (r / ‖σ • ContinuousLinearMap.id ℂ ℂ‖ₑ) ∧
    ∀ n : ℕ,
      (p.compContinuousLinearMap (σ • ContinuousLinearMap.id ℂ ℂ)) n (fun _ ↦ 1) =
        σ ^ n * p n (fun _ ↦ 1) := by
  let L : ℂ →L[ℂ] ℂ := σ • ContinuousLinearMap.id ℂ ℂ
  have hcomp : HasFPowerSeriesOnBall (g ∘ L) (p.compContinuousLinearMap L) 0 (r / ‖L‖ₑ) := by
    rw [← map_zero L] at hg; exact hg.compContinuousLinearMap
  have hfn : (g ∘ L) = fun z ↦ g (σ * z) := by ext z; simp [L]
  rw [hfn] at hcomp; refine ⟨hcomp, fun n ↦ ?_⟩
  change p n (fun _ ↦ L 1) = σ ^ n * p n (fun _ ↦ 1)
  simp [L, smul_eq_mul]

/-- Explicit coefficient extraction rescaling formula `[z^n] g(z) = σ^{-n} [z^n] g(σ z)` for
`σ ≠ 0` (Equation (12)). -/
theorem series_coeff_eq_inv_pow_mul_rescale (p : FormalMultilinearSeries ℂ ℂ ℂ)
    {σ : ℂ} (hσ : σ ≠ 0) (n : ℕ) :
    p n (fun _ ↦ 1) =
      σ ^ (-(n : ℤ)) *
        ((p.compContinuousLinearMap (σ • ContinuousLinearMap.id ℂ ℂ)) n fun _ ↦ 1) := by
  have hcomp :
      (p.compContinuousLinearMap (σ • ContinuousLinearMap.id ℂ ℂ)) n (fun _ ↦ 1) =
        σ ^ n * p n (fun _ ↦ 1) := by
    change p n (fun _ ↦ (σ • ContinuousLinearMap.id ℂ ℂ) 1) = σ ^ n * p n (fun _ ↦ 1)
    simp [smul_eq_mul]
  rw [hcomp, zpow_neg, zpow_natCast, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hσ), one_mul]

/-- A scalar sequence `c : ℕ → ℂ` with `Summable (fun n ↦ ‖c n‖ * (R : ℝ) ^ n)` for `0 < R`
defines a power series `HasFPowerSeriesOnBall` at `0` of radius `R`. -/
theorem hasFPowerSeriesOnBall_ofScalars_of_summable {c : ℕ → ℂ} {R : ℝ≥0} (hR : 0 < R)
    (hc : Summable (fun n : ℕ ↦ ‖c n‖ * (R : ℝ) ^ n)) :
    HasFPowerSeriesOnBall (fun z : ℂ ↦ ∑' n : ℕ, c n * z ^ n)
      (FormalMultilinearSeries.ofScalars ℂ c) 0 R := by
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hp_sum : Summable (fun n : ℕ ↦ ‖p n‖ * (R : ℝ) ^ n) := by
    simpa [p, FormalMultilinearSeries.ofScalars_norm] using hc
  have hrad : (R : ℝ≥0∞) ≤ p.radius := p.le_radius_of_summable_norm hp_sum
  have hball := (p.hasFPowerSeriesOnBall (lt_of_lt_of_le (ENNReal.coe_pos.mpr hR) hrad)).mono
    (ENNReal.coe_pos.mpr hR) hrad
  have hsum_eq : p.sum = fun z : ℂ ↦ ∑' n : ℕ, c n * z ^ n := by
    ext z; change FormalMultilinearSeries.ofScalarsSum c z = ∑' n : ℕ, c n * z ^ n
    simpa [smul_eq_mul] using FormalMultilinearSeries.ofScalars_sum_eq c z
  rwa [hsum_eq] at hball

/-- Contour integral extraction of single-box weights `w s` from `boxGeneratingFun w`
(Equation (17)). -/
theorem boxWeight_circleIntegral {w : ℕ → ℂ} {R ε : ℝ≥0} (hR : 0 < R) (hε0 : 0 < ε) (hεR : ε < R)
    (hw : Summable (fun s : ℕ ↦ ‖w (s + 1)‖ * (R : ℝ) ^ (s + 1))) {s : ℕ} (hs : 1 ≤ s) :
    (2 * Real.pi * Complex.I)⁻¹ *
        (∮ z in C(0, (ε : ℝ)), boxGeneratingFun w z / z ^ (s + 1)) = w s := by
  let c : ℕ → ℂ := fun n ↦ if n = 0 then 0 else w n
  have hc_sum : Summable (fun n : ℕ ↦ ‖c n‖ * (R : ℝ) ^ n) := by
    rw [← summable_nat_add_iff 1]; simpa [c] using hw
  have hfps := hasFPowerSeriesOnBall_ofScalars_of_summable hR hc_sum
  have hfg_eq : (fun z : ℂ ↦ ∑' n : ℕ, c n * z ^ n) = boxGeneratingFun w := by
    ext z; rw [boxGeneratingFun_def]
    by_cases hz : Summable (fun n : ℕ ↦ c n * z ^ n)
    · rw [hz.tsum_eq_zero_add]; simp [c]
    · have hz' : ¬ Summable (fun k : ℕ ↦ w (k + 1) * z ^ (k + 1)) := fun hsum ↦
        hz ((summable_nat_add_iff 1).mp (by simpa [c] using hsum))
      rw [tsum_eq_zero_of_not_summable hz, tsum_eq_zero_of_not_summable hz']
  rw [hfg_eq] at hfps
  rw [cauchy_coeff_extraction hε0 (ENNReal.coe_lt_coe.mpr hεR) hfps s,
    FormalMultilinearSeries.ofScalars_apply_eq]; simp [c, Nat.ne_of_gt hs]

/-! ### 2. Canonical Partition Function Properties and Tuple-Sum Equivalence -/

/-- Index shift `∑ s ∈ Icc 1 K, g s = ∑ k ∈ range K, g (k + 1)`. -/
private lemma sum_Icc_one_eq_range {M : Type*} [AddCommMonoid M] (g : ℕ → M) (K : ℕ) :
    ∑ s ∈ Finset.Icc 1 K, g s = ∑ k ∈ Finset.range K, g (k + 1) := by
  refine Finset.sum_bij (fun s _ ↦ s - 1) ?_ ?_ ?_ ?_
  · intro s hs; rw [Finset.mem_Icc] at hs; rw [Finset.mem_range]; omega
  · intro s₁ hs₁ s₂ hs₂ h; rw [Finset.mem_Icc] at hs₁ hs₂; omega
  · intro k hk; rw [Finset.mem_range] at hk
    exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
  · intro s hs; rw [Finset.mem_Icc] at hs; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs.1
    simp [Nat.add_comm 1 k]

/-- For a single box (`N = 1`) and `S ≥ 1`, `canonicalPartition w S 1 = w S`. -/
theorem canonicalPartition_one_box (w : ℕ → ℂ) {S : ℕ} (hS : 1 ≤ S) :
    canonicalPartition w S 1 = w S := by
  rw [canonicalPartition_succ_boxes, Nat.sub_zero, Finset.sum_eq_single S]
  · simp
  · intro s hs _; rw [Finset.mem_Icc] at hs
    cases hdiff : S - s with | zero => exact absurd hdiff (by omega) | succ k => simp
  · intro hnot; exact (hnot (Finset.mem_Icc.mpr ⟨hS, le_rfl⟩)).elim

/-- Along the diagonal `S = N`, every box receives `1` particle: `Z_{S,S} = w(1)^S`. -/
theorem canonicalPartition_diag (w : ℕ → ℂ) (S : ℕ) :
    canonicalPartition w S S = w 1 ^ S := by
  induction S with
  | zero => simp
  | succ S ih =>
    rw [canonicalPartition_succ_boxes, show S + 1 - S = 1 by omega, Finset.Icc_self,
      Finset.sum_singleton, Nat.add_sub_cancel, ih, pow_succ']

/-- Equivalence between `canonicalPartition` and the constrained tuple sum over positive
occupancies `(s_1, ..., s_N) ∈ {1, ..., S}^N` with `∑ i, s_i = S` (Equation (15)). -/
theorem canonicalPartition_eq_sum_tuples (w : ℕ → ℂ) {N : ℕ} (hN : 1 ≤ N) (S : ℕ) :
    canonicalPartition w S N =
      ∑ s ∈ (Fintype.piFinset (fun _ : Fin N ↦ Finset.Icc 1 S)).filter
          (fun s : Fin N → ℕ ↦ ∑ i, s i = S),
        ∏ i, w (s i) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hN; rw [Nat.add_comm]
  induction M generalizing S with
  | zero =>
    rw [Nat.zero_add]
    by_cases hS : S = 0
    · subst hS; rw [canonicalPartition_eq_zero_of_lt w zero_lt_one]; simp
    · have hS1 : 1 ≤ S := Nat.one_le_iff_ne_zero.mpr hS
      rw [canonicalPartition_one_box w hS1]; symm
      have hmem0 : (fun _ : Fin 1 ↦ S) ∈ (Fintype.piFinset (fun _ : Fin 1 ↦ Finset.Icc 1 S)).filter
          (fun s : Fin 1 → ℕ ↦ ∑ i, s i = S) := by
        simp [Finset.mem_filter, Fintype.mem_piFinset, hS1]
      rw [Finset.sum_eq_single_of_mem _ hmem0]
      · simp
      · intro s hmem hsne; exfalso; apply hsne; ext i; fin_cases i
        simpa using (Finset.mem_filter.mp hmem).2
  | succ M ih =>
    rw [canonicalPartition_succ_boxes]
    have hext : ∑ s₀ ∈ Finset.Icc 1 (S - (M + 1)), w s₀ * canonicalPartition w (S - s₀) (M + 1) =
        ∑ s₀ ∈ Finset.Icc 1 S, w s₀ * canonicalPartition w (S - s₀) (M + 1) := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.sub_le S (M + 1))) ?_
      intro s₀ hs₀ hnot; rw [Finset.mem_Icc] at hs₀ hnot
      rw [canonicalPartition_eq_zero_of_lt w (by omega), mul_zero]
    rw [hext]; simp_rw [ih _ (by omega), Finset.mul_sum]; rw [Finset.sum_sigma']; symm
    refine Finset.sum_bij (fun (s : Fin (M + 2) → ℕ) _ ↦
        (⟨s 0, Fin.tail s⟩ : Σ _ : ℕ, Fin (M + 1) → ℕ)) ?_ ?_ ?_ ?_
    · intro s hs; rw [Finset.mem_filter, Fintype.mem_piFinset] at hs
      have hsum_tail : ∑ i : Fin (M + 1), Fin.tail s i = S - s 0 := by
        have := hs.2; rw [Fin.sum_univ_succ] at this
        change s 0 + ∑ i : Fin (M + 1), Fin.tail s i = S at this; omega
      refine Finset.mem_sigma.mpr ⟨hs.1 0, ?_⟩
      dsimp only; rw [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun i ↦ ?_, hsum_tail⟩
      have hi_mem := Finset.mem_Icc.mp (hs.1 i.succ)
      have hle : Fin.tail s i ≤ ∑ j : Fin (M + 1), Fin.tail s j :=
        Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      exact Finset.mem_Icc.mpr ⟨hi_mem.1, le_trans hle (by omega)⟩
    · intro s₁ _ s₂ _ heq
      obtain ⟨h0, htail_heq⟩ := Sigma.mk.inj_iff.mp heq
      have htail := eq_of_heq htail_heq
      ext i; exact Fin.cases h0 (fun j ↦ congr_fun htail j) i
    · intro p hp
      rw [Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset] at hp
      rcases hp with ⟨hs0, ⟨htail_mem, htail_sum⟩⟩; rw [Finset.mem_Icc] at hs0
      refine ⟨Fin.cons p.1 p.2, ?_, by ext <;> simp⟩
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun i ↦ Fin.cases (Finset.mem_Icc.mpr hs0) (fun j ↦
        let hj := Finset.mem_Icc.mp (htail_mem j)
        Finset.mem_Icc.mpr ⟨hj.1, le_trans hj.2 (Nat.sub_le S p.1)⟩) i, ?_⟩
      rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; omega
    · intro s _; rw [Fin.prod_univ_succ]; rfl

/-! ### 3. Ensemble Generating Functions and Contour Integral Representations -/

/-- Shared Cauchy-product fiber identity for `canonicalPartition` at `N + 1` boxes. -/
private lemma canonicalPartition_fiber_sum (w : ℕ → ℂ) (z : ℂ) (N K : ℕ) :
    ∑ k ∈ Finset.range (K + 1),
        (w (k + 1) * z ^ (k + 1)) * (canonicalPartition w (K - k + N) N * z ^ (K - k + N)) =
      canonicalPartition w (K + (N + 1)) (N + 1) * z ^ (K + (N + 1)) := by
  rw [canonicalPartition_succ_boxes, show K + (N + 1) - N = K + 1 by omega, Finset.sum_mul,
    sum_Icc_one_eq_range]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [show K + (N + 1) - (k + 1) = K - k + N by omega,
    ← show k + 1 + (K - k + N) = K + (N + 1) by omega, pow_add]; ring

/-- Auxiliary simultaneous induction proving norm summability of `fixedBoxPartition w N z` and
`fixedBoxPartition w N z = (boxGeneratingFun w z) ^ N` (Equation (28)). -/
private lemma fixedBoxPartition_summable_and_eq_pow {w : ℕ → ℂ} {z : ℂ}
    (hf : Summable (fun s : ℕ ↦ ‖w (s + 1) * z ^ (s + 1)‖)) (N : ℕ) :
    Summable (fun S : ℕ ↦ ‖canonicalPartition w (S + N) N * z ^ (S + N)‖) ∧
      fixedBoxPartition w N z = (boxGeneratingFun w z) ^ N := by
  induction N with
  | zero =>
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun S hS ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.mem_singleton.not.mp hS); simp, ?_⟩
    rw [fixedBoxPartition_def, pow_zero, tsum_eq_single 0]
    · simp
    · intro S hS; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hS; simp
  | succ N ih =>
    rcases ih with ⟨hg_sum, hg_eq⟩
    let f : ℕ → ℂ := fun s ↦ w (s + 1) * z ^ (s + 1)
    let g : ℕ → ℂ := fun T ↦ canonicalPartition w (T + N) N * z ^ (T + N)
    have hsum_succ :
        Summable (fun K : ℕ ↦
          ‖canonicalPartition w (K + (N + 1)) (N + 1) * z ^ (K + (N + 1))‖) :=
      (summable_norm_sum_mul_range_of_summable_norm (f := f) (g := g) hf hg_sum).congr
        fun K ↦ by rw [canonicalPartition_fiber_sum]
    have heq_succ : fixedBoxPartition w (N + 1) z = (boxGeneratingFun w z) ^ (N + 1) := by
      have hcauchy := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (f := f) (g := g) hf hg_sum
      dsimp only [f, g] at hcauchy; simp_rw [canonicalPartition_fiber_sum] at hcauchy
      rw [fixedBoxPartition_def, ← hcauchy,
        show (∑' n, f n) = boxGeneratingFun w z from (boxGeneratingFun_def w z).symm,
        show (∑' n, g n) = fixedBoxPartition w N z from (fixedBoxPartition_def w N z).symm,
        hg_eq, pow_succ']
    exact ⟨hsum_succ, heq_succ⟩

/-- Fixed-box `(z, N)`-ensemble generating function identity `Z̃_N(z) = f(z)^N` (Equation (28)). -/
theorem fixedBoxPartition_eq_pow (w : ℕ → ℂ) {z : ℂ}
    (hf : Summable (fun s : ℕ ↦ ‖w (s + 1) * z ^ (s + 1)‖)) (N : ℕ) :
    fixedBoxPartition w N z = (boxGeneratingFun w z) ^ N :=
  (fixedBoxPartition_summable_and_eq_pow hf N).2

/-- Shifting `S` by `N` in `canonicalPartition w (S + 1) (N + 1) * z ^ (S + 1)`. -/
private lemma tsum_shift_canonical_boxes (w : ℕ → ℂ) {z : ℂ}
    (hf : Summable (fun s : ℕ ↦ ‖w (s + 1) * z ^ (s + 1)‖)) (N : ℕ) :
    (∑' S : ℕ, canonicalPartition w (S + 1) (N + 1) * z ^ (S + 1)) =
      (boxGeneratingFun w z) ^ (N + 1) := by
  have hsumm : Summable (fun S : ℕ ↦ canonicalPartition w (S + 1) (N + 1) * z ^ (S + 1)) := by
    rw [← summable_nat_add_iff N]
    exact ((fixedBoxPartition_summable_and_eq_pow hf (N + 1)).1.congr fun K ↦ by
      rw [show K + N + 1 = K + (N + 1) by omega]).of_norm
  rw [← hsumm.sum_add_tsum_nat_add N, Finset.sum_eq_zero fun i hi ↦ by
    rw [canonicalPartition_eq_zero_of_lt w (by rw [Finset.mem_range] at hi; omega), zero_mul],
    zero_add, tsum_congr fun K ↦ by rw [show K + N + 1 = K + (N + 1) by omega],
    ← fixedBoxPartition_def, fixedBoxPartition_eq_pow w hf (N + 1)]

/-- Grand-canonical `(z, u)`-ensemble generating function identity `F(z, u) = (1 - u f(z))⁻¹`
(Equation (29)). -/
theorem grandCanonicalPartition_eq_inv (w : ℕ → ℂ) {z u : ℂ}
    (hf : Summable (fun s : ℕ ↦ ‖w (s + 1) * z ^ (s + 1)‖))
    (hu : ‖u * boxGeneratingFun w z‖ < 1) :
    grandCanonicalPartition w z u = (1 - u * boxGeneratingFun w z)⁻¹ := by
  rw [grandCanonicalPartition_def]
  simp_rw [fun N : ℕ ↦ show
      (∑' S : ℕ, canonicalPartition w (S + 1) (N + 1) * z ^ (S + 1) * u ^ (N + 1)) =
        (u * boxGeneratingFun w z) ^ (N + 1) by
    rw [tsum_mul_right, tsum_shift_canonical_boxes w hf N, mul_comm, mul_pow]]
  have hgeom := (hasSum_geometric_of_norm_lt_one hu).tsum_eq
  rwa [((hasSum_geometric_of_norm_lt_one hu).summable).tsum_eq_zero_add, pow_zero] at hgeom

/-- Auxiliary norm bound on the fixed-box partition function sum. -/
private lemma tsum_norm_fixedBoxPartition_le {w : ℕ → ℂ} {z : ℂ}
    (hf : Summable (fun s : ℕ ↦ ‖w (s + 1) * z ^ (s + 1)‖)) (N : ℕ) :
    (∑' K : ℕ, ‖canonicalPartition w (K + N) N * z ^ (K + N)‖) ≤
      (∑' s : ℕ, ‖w (s + 1) * z ^ (s + 1)‖) ^ N := by
  induction N with
  | zero =>
    rw [pow_zero, tsum_eq_single 0]
    · simp
    · intro K hK; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK; simp
  | succ N ih =>
    let a : ℕ → ℝ := fun s ↦ ‖w (s + 1) * z ^ (s + 1)‖
    let b : ℕ → ℝ := fun T ↦ ‖canonicalPartition w (T + N) N * z ^ (T + N)‖
    have hb_sum : Summable b := (fixedBoxPartition_summable_and_eq_pow hf N).1
    have hpt : ∀ K : ℕ,
        ‖canonicalPartition w (K + (N + 1)) (N + 1) * z ^ (K + (N + 1))‖ ≤
          ∑ k ∈ Finset.range (K + 1), a k * b (K - k) := fun K ↦ by
      rw [← canonicalPartition_fiber_sum w z N K]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ ↦ ?_)
      simp only [a, b, norm_mul]; rfl
    have ha_n : Summable (fun s : ℕ ↦ ‖a s‖) :=
      hf.congr fun s ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm
    have hb_n : Summable (fun T : ℕ ↦ ‖b T‖) :=
      hb_sum.congr fun T ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm
    have hsum_r : Summable (fun K : ℕ ↦ ∑ k ∈ Finset.range (K + 1), a k * b (K - k)) :=
      (summable_norm_sum_mul_range_of_summable_norm ha_n hb_n).congr fun K ↦
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
    calc
      (∑' K : ℕ, ‖canonicalPartition w (K + (N + 1)) (N + 1) * z ^ (K + (N + 1))‖)
          ≤ ∑' K : ℕ, ∑ k ∈ Finset.range (K + 1), a k * b (K - k) :=
            ((fixedBoxPartition_summable_and_eq_pow hf (N + 1)).1).tsum_le_tsum hpt hsum_r
      _ = (∑' s : ℕ, a s) * (∑' T : ℕ, b T) :=
            (tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha_n hb_n).symm
      _ ≤ (∑' s : ℕ, a s) * (∑' s : ℕ, a s) ^ N :=
            mul_le_mul_of_nonneg_left ih (tsum_nonneg fun _ ↦ norm_nonneg _)
      _ = (∑' s : ℕ, a s) ^ (N + 1) := (pow_succ' _ N).symm

/-- Joint norm summability of `Z_{S+1, N+1} z^{S+1} u^{N+1}` over `ℕ × ℕ`. -/
private lemma summable_norm_canonical_prod (w : ℕ → ℂ) {z u : ℂ}
    (hf : Summable (fun s : ℕ ↦ ‖w (s + 1) * z ^ (s + 1)‖))
    (hu : ‖u‖ * (∑' s : ℕ, ‖w (s + 1) * z ^ (s + 1)‖) < 1) :
    Summable (fun p : ℕ × ℕ ↦
      ‖canonicalPartition w (p.2 + 1) (p.1 + 1) * z ^ (p.2 + 1) * u ^ (p.1 + 1)‖) := by
  let G : ℕ × ℕ → ℝ := fun p ↦
    ‖canonicalPartition w (p.2 + 1) (p.1 + 1) * z ^ (p.2 + 1) * u ^ (p.1 + 1)‖
  have hrow_sum : ∀ N : ℕ, Summable (fun S : ℕ ↦ G (N, S)) := fun N ↦ by
    rw [← summable_nat_add_iff N]
    exact ((fixedBoxPartition_summable_and_eq_pow hf (N + 1)).1.mul_right (‖u‖ ^ (N + 1))).congr
      fun K ↦ by simp only [G, show K + N + 1 = K + (N + 1) by omega, norm_mul, norm_pow]
  have hrow_le : ∀ N : ℕ,
      (∑' S : ℕ, G (N, S)) ≤ (‖u‖ * (∑' s : ℕ, ‖w (s + 1) * z ^ (s + 1)‖)) ^ (N + 1) := fun N ↦ by
    rw [← (hrow_sum N).sum_add_tsum_nat_add N]
    have hzero : ∑ i ∈ Finset.range N, G (N, i) = 0 := Finset.sum_eq_zero fun i hi ↦ by
      simp only [G]; rw [canonicalPartition_eq_zero_of_lt w (by rw [Finset.mem_range] at hi; omega)]
      simp
    have hshift : (∑' K : ℕ, G (N, K + N)) =
        (∑' K : ℕ, ‖canonicalPartition w (K + (N + 1)) (N + 1) * z ^ (K + (N + 1))‖) *
          ‖u‖ ^ (N + 1) := by
      rw [← tsum_mul_right]; exact tsum_congr fun K ↦ by
        simp only [G, show K + N + 1 = K + (N + 1) by omega, norm_mul, norm_pow]
    rw [hzero, zero_add, hshift, mul_comm, mul_pow]
    exact mul_le_mul_of_nonneg_left (tsum_norm_fixedBoxPartition_le hf (N + 1)) (by positivity)
  have hgeom_r : Summable (fun N : ℕ ↦
      (‖u‖ * (∑' s : ℕ, ‖w (s + 1) * z ^ (s + 1)‖)) ^ (N + 1)) := by
    rw [summable_nat_add_iff 1]
    exact summable_geometric_of_lt_one
      (mul_nonneg (norm_nonneg _) (tsum_nonneg fun _ ↦ norm_nonneg _)) hu
  exact (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨hrow_sum,
    Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) hrow_le hgeom_r⟩

/-- Grand-canonical expansion in terms of fixed-particle partition functions
`F(z, u) = 1 + ∑'_{S ≥ 1} Z_S(u) z^S` (Equation (30)). -/
theorem grandCanonicalPartition_eq_fixedParticle (w : ℕ → ℂ) {z u : ℂ}
    (hf : Summable (fun s : ℕ ↦ ‖w (s + 1) * z ^ (s + 1)‖))
    (hu : ‖u‖ * (∑' s : ℕ, ‖w (s + 1) * z ^ (s + 1)‖) < 1) :
    grandCanonicalPartition w z u =
      1 + ∑' S : ℕ, fixedParticlePartition w (S + 1) u * z ^ (S + 1) := by
  rw [grandCanonicalPartition_def]; congr 1
  let F : ℕ × ℕ → ℂ := fun p ↦
    canonicalPartition w (p.2 + 1) (p.1 + 1) * z ^ (p.2 + 1) * u ^ (p.1 + 1)
  have hprod_f : Summable (Function.uncurry fun N S ↦ F (N, S)) :=
    (summable_norm_canonical_prod w hf hu).of_norm
  change ∑' (N : ℕ) (S : ℕ), F (N, S) = _
  rw [← hprod_f.tsum_comm]; refine tsum_congr fun S ↦ ?_
  rw [tsum_eq_sum (s := Finset.range (S + 1))]
  · rw [fixedParticlePartition_def, Finset.sum_mul, sum_Icc_one_eq_range]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [F]; ring
  · intro N hN; rw [Finset.mem_range, not_lt] at hN; dsimp only [F]
    rw [canonicalPartition_eq_zero_of_lt w (by omega), zero_mul, zero_mul]

/-- Bound `‖a * z ^ k‖ ≤ ‖a‖ * (R : ℝ) ^ k` for `z ∈ Metric.eball 0 R`. -/
private lemma norm_mul_pow_le_coe {z : ℂ} {R : ℝ≥0} (hz : z ∈ Metric.eball (0 : ℂ) R)
    (a : ℂ) (k : ℕ) : ‖a * z ^ k‖ ≤ ‖a‖ * (R : ℝ) ^ k := by
  rw [Metric.mem_eball, edist_zero_right] at hz
  have hzR : ‖z‖ < (R : ℝ) := by exact_mod_cast (by simpa [eNorm_eq_nnNorm] using hz : ‖z‖₊ < R)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzR.le _) (norm_nonneg _)

/-- Rewriting `‖a * (R : ℂ)^k‖` as `‖a‖ * (R : ℝ)^k` for `R : ℝ≥0`. -/
private lemma norm_mul_coe_pow (a : ℂ) (R : ℝ≥0) (k : ℕ) :
    ‖a * (R : ℂ) ^ k‖ = ‖a‖ * (R : ℝ) ^ k := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg R.coe_nonneg]

/-- Contour integral representation of the canonical partition function `Z_{S,N}`
(Equation (18)): `Z_{S,N} = (2π i)⁻¹ ∮_{|z|=ε} f(z)^N / z^{S+1} dz`. -/
theorem canonicalPartition_circleIntegral {w : ℕ → ℂ} {R ε : ℝ≥0} (hR : 0 < R) (hε0 : 0 < ε)
    (hεR : ε < R) (hw : Summable (fun s : ℕ ↦ ‖w (s + 1)‖ * (R : ℝ) ^ (s + 1))) (S N : ℕ) :
    (2 * Real.pi * Complex.I)⁻¹ *
        (∮ z in C(0, (ε : ℝ)), (boxGeneratingFun w z) ^ N / z ^ (S + 1)) =
      canonicalPartition w S N := by
  have hwR : Summable (fun s : ℕ ↦ ‖w (s + 1) * (R : ℂ) ^ (s + 1)‖) :=
    hw.congr fun s ↦ (norm_mul_coe_pow (w (s + 1)) R (s + 1)).symm
  have hsum_R : Summable (fun K : ℕ ↦ ‖canonicalPartition w K N‖ * (R : ℝ) ^ K) := by
    rw [← summable_nat_add_iff N]
    exact (fixedBoxPartition_summable_and_eq_pow hwR N).1.congr fun K ↦
      norm_mul_coe_pow _ R (K + N)
  have hfps : HasFPowerSeriesOnBall (fun z : ℂ ↦ (boxGeneratingFun w z) ^ N)
      (FormalMultilinearSeries.ofScalars ℂ fun K ↦ canonicalPartition w K N) 0 R := by
    refine (hasFPowerSeriesOnBall_ofScalars_of_summable hR hsum_R).congr fun z hz ↦ ?_
    dsimp only
    have hz_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun s ↦ norm_mul_pow_le_coe hz _ _) hw
    rw [← fixedBoxPartition_eq_pow w hz_sum N, fixedBoxPartition_def]
    have hsumm : Summable (fun K : ℕ ↦ canonicalPartition w K N * z ^ K) := by
      rw [← summable_nat_add_iff N]
      exact (fixedBoxPartition_summable_and_eq_pow hz_sum N).1.of_norm
    rw [← hsumm.sum_add_tsum_nat_add N, Finset.sum_eq_zero fun i hi ↦ by
      rw [canonicalPartition_eq_zero_of_lt w (Finset.mem_range.mp hi), zero_mul], zero_add]
  rw [cauchy_coeff_extraction hε0 (ENNReal.coe_lt_coe.mpr hεR) hfps S,
    FormalMultilinearSeries.ofScalars_apply_eq]; simp

/-- Contour integral representation of the fixed-particle partition function `Z_S(u)`
(Equation (31)): `Z_S(u) = (2π i)⁻¹ ∮_{|z|=ε} (1 - u f(z))⁻¹ / z^{S+1} dz` for `S ≥ 1`. -/
theorem fixedParticlePartition_circleIntegral {w : ℕ → ℂ} {u : ℂ} {R ε : ℝ≥0}
    (hR : 0 < R) (hε0 : 0 < ε) (hεR : ε < R)
    (hw : Summable (fun s : ℕ ↦ ‖w (s + 1)‖ * (R : ℝ) ^ (s + 1)))
    (hu : ‖u‖ * (∑' s : ℕ, ‖w (s + 1)‖ * (R : ℝ) ^ (s + 1)) < 1)
    {S : ℕ} (hS : 1 ≤ S) :
    (2 * Real.pi * Complex.I)⁻¹ *
        (∮ z in C(0, (ε : ℝ)), (1 - u * boxGeneratingFun w z)⁻¹ / z ^ (S + 1)) =
      fixedParticlePartition w S u := by
  have hwR : Summable (fun s : ℕ ↦ ‖w (s + 1) * (R : ℂ) ^ (s + 1)‖) :=
    hw.congr fun s ↦ (norm_mul_coe_pow (w (s + 1)) R (s + 1)).symm
  have huR : ‖u‖ * (∑' s : ℕ, ‖w (s + 1) * (R : ℂ) ^ (s + 1)‖) < 1 := by
    rwa [tsum_congr fun s ↦ norm_mul_coe_pow _ R (s + 1)]
  let c : ℕ → ℂ := fun K ↦ if K = 0 then 1 else fixedParticlePartition w K u
  have hc_sum : Summable (fun K : ℕ ↦ ‖c K‖ * (R : ℝ) ^ K) := by
    rw [← summable_nat_add_iff 1]
    have hbound : ∀ K : ℕ, ‖c (K + 1)‖ * (R : ℝ) ^ (K + 1) ≤ ∑ N ∈ Finset.range (K + 1),
        ‖canonicalPartition w (K + 1) (N + 1) * (R : ℂ) ^ (K + 1) * u ^ (N + 1)‖ := fun K ↦ by
      simp only [c, Nat.succ_ne_zero, ↓reduceIte, fixedParticlePartition_def]
      refine le_trans (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)) ?_
      rw [Finset.sum_mul, sum_Icc_one_eq_range]
      exact Finset.sum_le_sum fun N _ ↦ le_of_eq (by
        simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg R.coe_nonneg]; ring)
    have hcol : Summable (fun K : ℕ ↦ ∑' N : ℕ,
        ‖canonicalPartition w (K + 1) (N + 1) * (R : ℂ) ^ (K + 1) * u ^ (N + 1)‖) :=
      ((summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mp
        (summable_norm_canonical_prod w hwR huR).prod_symm).2
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) hbound (hcol.congr fun K ↦ ?_)
    rw [tsum_eq_sum (s := Finset.range (K + 1))]; intro N hN
    rw [canonicalPartition_eq_zero_of_lt w (by rw [Finset.mem_range, not_lt] at hN; omega),
      zero_mul, zero_mul, norm_zero]
  have hfps : HasFPowerSeriesOnBall (fun z : ℂ ↦ (1 - u * boxGeneratingFun w z)⁻¹)
      (FormalMultilinearSeries.ofScalars ℂ c) 0 R := by
    refine (hasFPowerSeriesOnBall_ofScalars_of_summable hR hc_sum).congr fun z hz ↦ ?_
    dsimp only
    have hz_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun s ↦ norm_mul_pow_le_coe hz _ _) hw
    have hu_z : ‖u‖ * (∑' s : ℕ, ‖w (s + 1) * z ^ (s + 1)‖) < 1 := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (hz_sum.tsum_le_tsum (fun s ↦ norm_mul_pow_le_coe hz _ _) hw)
        (norm_nonneg u)) hu
    have hu_box : ‖u * boxGeneratingFun w z‖ < 1 := by
      rw [norm_mul, boxGeneratingFun_def]; exact lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hz_sum) (norm_nonneg u)) hu_z
    rw [← grandCanonicalPartition_eq_inv w hz_sum hu_box,
      grandCanonicalPartition_eq_fixedParticle w hz_sum hu_z]
    have hsumm_c : Summable (fun K : ℕ ↦ c K * z ^ K) := Summable.of_norm
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun K ↦ norm_mul_pow_le_coe hz _ _)
        hc_sum)
    rw [hsumm_c.tsum_eq_zero_add]; simp [c]
  rw [cauchy_coeff_extraction hε0 (ENNReal.coe_lt_coe.mpr hεR) hfps S,
    FormalMultilinearSeries.ofScalars_apply_eq]; simp [c, Nat.ne_of_gt hS]

end Papers.arxiv_2501_14953
