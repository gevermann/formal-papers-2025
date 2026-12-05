module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolong Liu, Matey Neykov, "Robust density
   estimation over star-shaped density classes", arXiv:2501.10025,
   https://arxiv.org/abs/2501.10025. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10025.ZeroLowerBoundClass
public import Papers.arxiv_2501_10025.ZeroLowerBoundCoupling

/-!
# Repaired Zero-Lower-Bound Minimax Upper Bound and Two-Sided Rate (`arxiv-2501.10025`)

Completes the sharp Case-1 repair of Proposition `Extending results to zero lower bound`
(`main.tex:605-607`; remark `main.tex:190-192, 611-613`) in `arXiv:2501.10025v1`:

1. Combines the coupled tail bound `halfEstKernel_sieve_risk_bound` (`ZeroLowerBoundCoupling`)
   with the four-case stopping-level reduction of `UpperBound.lean` and `MinimaxRate.lean`
   to prove `robust_minimax_rate_zero_lower_bound_upper`: when `F ⊆ ambientDensityClass μ 0 β`
   is star-shaped around a density `f_α ∈ F` with `∀ x, α ≤ f_α x` (`0 < α`), the randomized
   coin-flip sieve estimator `coinFlipSieveKernel` on `G := halfLiftClass f_α F` achieves the
   minimax upper bound `4 * minimaxUpperConst (α / 2) β c φ * rate_F`.
2. Combines this with `robust_minimax_rate_zero_lower_bound_lower` (`ZeroLowerBoundReduction`)
   to establish the full two-sided repaired minimax rate theorem
   `robust_minimax_rate_zero_lower_bound_repaired` under standard Lean axioms.
3. Exhibits a concrete non-vacuity witness `zeroLowerBoundRepair_nonvacuity` on
   `ambientDensityClass unitIntervalProbMeasure 0 2` (genuinely containing `zeroCenterDensity`
   which vanishes on `(1 / 2, 1]`, star-shaped around `constOneDensity ≥ 1`).

## Formalization Notes

See `README.md#formalization-notes`: Proposition `Extending results to zero lower bound`
(`main.tex:605-607`) requires `f_α ∈ F` to be a star center of `F` (`StarConvex ℝ f_α F`);
without that hypothesis, `proposition_zero_lower_bound_counterexample`
(`ZeroLowerBoundCounterexample`) refutes the unpatched statement. All results in this module
are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2501_10025

private lemma sieveUpperBoundConst_ge_one' (α β C φ : ℝ) :
    1 ≤ sieveUpperBoundConst α β C φ := by
  rw [sieveUpperBoundConst_def]
  exact (le_max_left _ _).trans (le_max_left _ _)

section ZeroLowerBoundUpper

variable {B : Type*} [MeasurableSpace B]

private lemma l2Diam_le_four_mul_tauStar' {μ : Measure B} [IsProbabilityMeasure μ] {α β : ℝ}
    (hα : 0 ≤ α) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β)
    {f₀ : B → ℝ} (hf₀ : f₀ ∈ F) (hstar : StarConvex ℝ f₀ F)
    {N : ℕ} (hN : 1 ≤ N) {c : ℝ} (hc : 131072 < c)
    (hτ_small : (N : ℝ) * tauStar μ F N c ^ 2 ≤ 4 * Real.log 2) :
    l2Diam μ F ≤ 4 * tauStar μ F N c := by
  rcases eq_or_lt_of_le (l2Diam_nonneg μ F) with hd0 | hd_pos
  · rw [← hd0]; exact mul_nonneg (by norm_num) (tauStar_nonneg μ F N c)
  have hc2 : 2 < c := by linarith
  have hτ_pos : 0 < tauStar μ F N c :=
    tauStar_pos_of_l2Diam_pos hα hF hf₀ hstar hN hc2 hd_pos
  by_contra! hgt
  have h2τ_lt_d : 2 * tauStar μ F N c < l2Diam μ F := by linarith
  have hpack : ((65537 : ℕ) : ℕ∞) ≤ localPackingNumber μ F (2 * tauStar μ F N c) c :=
    segment_localPackingNumber_ge hα hF hf₀ hstar (by linarith) h2τ_lt_d (M := 65537)
      (by omega) (by norm_num; linarith)
  have hent_ge : ((Real.log 65537 : ℝ) : EReal) ≤
      localMetricEntropy μ F (2 * tauStar μ F N c) c := by
    rw [localMetricEntropy_def]
    have hl := monotone_enatLog hpack
    rw [enatLog_coe_pos (by omega)] at hl
    simpa using hl
  have hent_lt : localMetricEntropy μ F (2 * tauStar μ F N c) c <
      (((N : ℝ) * (2 * tauStar μ F N c) ^ 2 : ℝ) : EReal) :=
    localMetricEntropy_lt_of_gt_tauStar hα hF ⟨f₀, hf₀⟩ hN (by linarith) (by linarith)
  have hlog_lt := EReal.coe_lt_coe_iff.mp (hent_ge.trans_lt hent_lt)
  have h16 : (Real.log 65536 : ℝ) = 16 * Real.log 2 := by
    rw [show (65536 : ℝ) = (2 : ℝ) ^ (16 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlog_strict : (16 * Real.log 2 : ℝ) < Real.log 65537 := by
    rw [← h16]; exact Real.log_lt_log (by norm_num) (by norm_num)
  linarith [show (N : ℝ) * (2 * tauStar μ F N c) ^ 2 =
    4 * ((N : ℝ) * tauStar μ F N c ^ 2) by ring]

private lemma halfEstKernel_sieve_risk_single {μ : Measure B} [IsProbabilityMeasure μ]
    {αG αF β C φ ε : ℝ} (hαG : 0 < αG) (hαβG : αG < β) (hαF : 0 ≤ αF)
    (hC : 1 + Real.sqrt (1 / (αG * klLowerConst αG β)) < C) (hφ1 : 1 < φ) (hφ32 : φ < 3 / 2)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) {G F : Set (B → ℝ)}
    (hG : G ⊆ ambientDensityClass μ αG β) (hF : F ⊆ ambientDensityClass μ αF β)
    {f₀ : B → ℝ} (hf₀ : f₀ ∈ G) (hstarG : StarConvex ℝ f₀ G)
    {ν₁ : B → ℝ} {J_max : ℕ} (T : PrunedSieveTree μ G ν₁ (2 * (C + 1)) J_max)
    {N : ℕ} (hN : 1 ≤ N)
    (hJbM : sieveStopLevel μ G αG β C φ N (4 * (C + 1)) ≤ J_max)
    {f_α : B → ℝ} (hf_α : f_α ∈ ambientDensityClass μ 0 β)
    {f : B → ℝ} (hf : f ∈ F) (hg : halfLiftMap f_α f ∈ G)
    (κ_c : Kernel (Fin N → B) (Fin N → B)) (hκc : IsRandCorrupt N ε κ_c) :
    corruptedKernelRisk μ hαF F hF N (coinFlipSieveKernel hαG.le hG T N ε f_α hf_α) κ_c
        ⟨f, hf⟩ ≤
      ENNReal.ofReal (4 * sieveUpperBoundConst αG β C φ *
        min (max (sieveRateThreshold μ G αG β C φ
          (sieveStopLevel μ G αG β C φ N (4 * (C + 1))) ^ 2) ε) (l2Diam μ G ^ 2)) := by
  set J_bar := sieveStopLevel μ G αG β C φ N (4 * (C + 1))
  set C₁ := corruptDeltaConst αG β C φ
  set C₁₀ := corruptRate αG β C φ
  set τ_Jb := sieveRateThreshold μ G αG β C φ J_bar
  have hc_pos : 0 < 4 * (C + 1) := by linarith [Real.sqrt_nonneg (1 / (αG * klLowerConst αG β))]
  have hC1 : -1 < C := by linarith [Real.sqrt_nonneg (1 / (αG * klLowerConst αG β))]
  have hC0 : 0 < C + 1 := by linarith
  have hrate := corruptRate_pos hαG hαβG hC hφ32
  have hC₁_pos := corruptDeltaConst_pos (φ := φ) hαG hαβG hC
  have hJb1 : 1 ≤ J_bar := one_le_sieveStopLevel μ G αG β C φ N (4 * (C + 1))
  have hdiam_bound :
      corruptedKernelRisk μ hαF F hF N (coinFlipSieveKernel hαG.le hG T N ε f_α hf_α) κ_c
          ⟨f, hf⟩ ≤
        ENNReal.ofReal (4 * l2Diam μ G ^ 2) :=
    corruptedKernelRisk_coinFlipSieveKernel_le_diam_sq hαG.le hαF hG hF T N ε hf_α hf hg κ_c hκc
  have htriv_d : ENNReal.ofReal (4 * l2Diam μ G ^ 2) ≤
      ENNReal.ofReal (4 * sieveUpperBoundConst αG β C φ * l2Diam μ G ^ 2) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := le_mul_of_one_le_left (sq_nonneg (l2Diam μ G))
      (sieveUpperBoundConst_ge_one' αG β C φ)
    linarith [mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4)]
  have hle_d : l2Diam μ G ^ 2 ≤ max (τ_Jb ^ 2) ε →
      corruptedKernelRisk μ hαF F hF N (coinFlipSieveKernel hαG.le hG T N ε f_α hf_α) κ_c
          ⟨f, hf⟩ ≤
        ENNReal.ofReal (4 * sieveUpperBoundConst αG β C φ *
          min (max (τ_Jb ^ 2) ε) (l2Diam μ G ^ 2)) :=
      fun h ↦ by
    rw [min_eq_right h]; exact hdiam_bound.trans htriv_d
  by_cases hd0 : l2Diam μ G = 0
  · refine hle_d ?_; rw [hd0, zero_pow two_ne_zero]; exact le_max_of_le_right hε0
  have hd_pos : 0 < l2Diam μ G := lt_of_le_of_ne (l2Diam_nonneg μ G) (Ne.symm hd0)
  by_cases hJb_eq1 : J_bar = 1
  · have hτ1_eq : τ_Jb = Real.sqrt C₁₀ * l2Diam μ G / (C + 1) := by
      dsimp only [τ_Jb, C₁₀]
      simp only [sieveRateThreshold_def, hJb_eq1, Nat.sub_self, pow_zero, one_mul]
    have hconst_d : l2Diam μ G ^ 2 = ((C + 1) ^ 2 / C₁₀) * τ_Jb ^ 2 := by
      rw [hτ1_eq, div_pow, mul_pow, Real.sq_sqrt hrate.le]; dsimp only [C₁₀]
      field_simp [hrate.ne', hC0.ne']
    have hcoeff_le : (C + 1) ^ 2 / C₁₀ ≤ sieveUpperBoundConst αG β C φ := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hexp_nn : 0 ≤ 4 / Real.log 2 * Real.exp (-(Real.log 2 / 2)) := by positivity
      have h1_le : 1 ≤ 1 + 4 / Real.log 2 * Real.exp (-(Real.log 2 / 2)) := by linarith
      have hC_sq : (C + 1) ^ 2 ≤ (10 * C + 12) ^ 2 :=
        pow_le_pow_left₀ hC0.le (by linarith) 2
      have hmul : (C + 1) ^ 2 / C₁₀ ≤ (10 * C + 12) ^ 2 / C₁₀ :=
        div_le_div_of_nonneg_right hC_sq hrate.le
      have h2 := le_mul_of_one_le_right (a := (10 * C + 12) ^ 2 / C₁₀)
        (div_nonneg (sq_nonneg _) hrate.le) h1_le
      rw [sieveUpperBoundConst_def]
      exact (hmul.trans h2).trans ((le_max_left _ _).trans (le_max_right _ _))
    refine hdiam_bound.trans (ENNReal.ofReal_le_ofReal ?_)
    rcases le_total (max (τ_Jb ^ 2) ε) (l2Diam μ G ^ 2) with hmin | hmin
    · rw [min_eq_left hmin, hconst_d]
      have h1 := mul_le_mul hcoeff_le (le_max_left (τ_Jb ^ 2) ε) (sq_nonneg _)
        (sieveUpperBoundConst_pos hαG hαβG hC hφ32).le
      linarith [mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4)]
    · rw [min_eq_right hmin]
      have h1 := le_mul_of_one_le_left (sq_nonneg (l2Diam μ G))
        (sieveUpperBoundConst_ge_one' αG β C φ)
      linarith [mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4)]
  have hJb_gt1 : 1 < J_bar := lt_of_le_of_ne hJb1 (Ne.symm hJb_eq1)
  have hcond_Jb : sieveCondProp μ G αG β C φ N (4 * (C + 1)) J_bar :=
    sieveCondProp_of_le_stopLevel hαG hαβG hG hf₀ hstarG hC hφ32 hc_pos hd_pos hJb_gt1 hJb1 le_rfl
  by_cases hAll : C₁ * Real.sqrt ε ≤ sieveStepDelta μ G C J_bar
  · have hrisk := halfEstKernel_sieve_risk_bound hαG hαβG hαF hC hφ1 hφ32 hε0 hε1 hG hF hf₀ hstarG
      T hN hf_α hf hg hJb1 le_rfl hJbM hcond_Jb hAll κ_c hκc
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hJb_gt1 h] at hrisk
    have hlog2 := sieveCondProp_imp_log_two_lt hcond_Jb
    have h1N_le : 1 / (N : ℝ) ≤ τ_Jb ^ 2 / Real.log 2 := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hNpos : (0 : ℝ) < N := by positivity
      rw [one_div, le_div_iff₀ hlog2_pos, inv_mul_le_iff₀ hNpos]
      linarith
    have hexp_le : Real.exp (-(N : ℝ) * τ_Jb ^ 2 / 2) ≤ Real.exp (-(Real.log 2 / 2)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hterm_le : ((10 * C + 12) ^ 2 / C₁₀) * τ_Jb ^ 2 +
        (4 * (10 * C + 12) ^ 2 / C₁₀) * (1 / (N : ℝ)) * Real.exp (-(N : ℝ) * τ_Jb ^ 2 / 2) ≤
        sieveUpperBoundConst αG β C φ * τ_Jb ^ 2 := by
      have hsub1 : (4 * (10 * C + 12) ^ 2 / C₁₀) * (1 / (N : ℝ)) *
          Real.exp (-(N : ℝ) * τ_Jb ^ 2 / 2) ≤
          ((10 * C + 12) ^ 2 / C₁₀) * (4 / Real.log 2 * Real.exp (-(Real.log 2 / 2))) *
            τ_Jb ^ 2 := by
        have hmul1 : (1 / (N : ℝ)) * Real.exp (-(N : ℝ) * τ_Jb ^ 2 / 2) ≤
            (τ_Jb ^ 2 / Real.log 2) * Real.exp (-(Real.log 2 / 2)) :=
          mul_le_mul h1N_le hexp_le (Real.exp_pos _).le (div_nonneg (sq_nonneg _)
            (Real.log_pos (by norm_num)).le)
        have hnn : 0 ≤ 4 * (10 * C + 12) ^ 2 / C₁₀ := by positivity
        calc (4 * (10 * C + 12) ^ 2 / C₁₀) * (1 / (N : ℝ)) *
              Real.exp (-(N : ℝ) * τ_Jb ^ 2 / 2)
            = (4 * (10 * C + 12) ^ 2 / C₁₀) *
                ((1 / (N : ℝ)) * Real.exp (-(N : ℝ) * τ_Jb ^ 2 / 2)) := by ring
          _ ≤ (4 * (10 * C + 12) ^ 2 / C₁₀) *
                ((τ_Jb ^ 2 / Real.log 2) * Real.exp (-(Real.log 2 / 2))) :=
              mul_le_mul_of_nonneg_left hmul1 hnn
          _ = ((10 * C + 12) ^ 2 / C₁₀) * (4 / Real.log 2 * Real.exp (-(Real.log 2 / 2))) *
                τ_Jb ^ 2 := by ring
      have hfactor : ((10 * C + 12) ^ 2 / C₁₀) *
          (1 + 4 / Real.log 2 * Real.exp (-(Real.log 2 / 2))) ≤
          sieveUpperBoundConst αG β C φ := by
        rw [sieveUpperBoundConst_def]
        exact (le_max_left _ _).trans (le_max_right _ _)
      calc ((10 * C + 12) ^ 2 / C₁₀) * τ_Jb ^ 2 +
            (4 * (10 * C + 12) ^ 2 / C₁₀) * (1 / (N : ℝ)) * Real.exp (-(N : ℝ) * τ_Jb ^ 2 / 2)
          ≤ ((10 * C + 12) ^ 2 / C₁₀) *
              (1 + 4 / Real.log 2 * Real.exp (-(Real.log 2 / 2))) * τ_Jb ^ 2 := by linarith
        _ ≤ sieveUpperBoundConst αG β C φ * τ_Jb ^ 2 :=
            mul_le_mul_of_nonneg_right hfactor (sq_nonneg _)
    rcases le_total (max (τ_Jb ^ 2) ε) (l2Diam μ G ^ 2) with hmin | hmin
    · rw [min_eq_left hmin]
      refine hrisk.trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : sieveUpperBoundConst αG β C φ * τ_Jb ^ 2 ≤
          sieveUpperBoundConst αG β C φ * max (τ_Jb ^ 2) ε :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (sieveUpperBoundConst_pos hαG hαβG hC hφ32).le
      linarith [mul_le_mul_of_nonneg_left (hterm_le.trans h1) (by norm_num : (0 : ℝ) ≤ 4)]
    · exact hle_d hmin
  · push Not at hAll
    let Sbad := (Finset.Icc 1 J_bar).filter fun j ↦ sieveStepDelta μ G C j < C₁ * Real.sqrt ε
    have hSbad_ne : Sbad.Nonempty := ⟨J_bar, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hJb1, le_rfl⟩, hAll⟩⟩
    let j₀ := Sbad.min' hSbad_ne
    have hj₀_mem := Finset.mem_filter.mp (Finset.min'_mem Sbad hSbad_ne)
    have hj₀_Icc := Finset.mem_Icc.mp hj₀_mem.1
    have hj₀_lt : sieveStepDelta μ G C j₀ < C₁ * Real.sqrt ε := hj₀_mem.2
    have hε_pos : 0 < ε := by
      have h0 : 0 < sieveStepDelta μ G C j₀ := sieveStepDelta_pos μ G hC1 hd_pos j₀
      exact Real.sqrt_pos.mp (by nlinarith [hC₁_pos])
    have hj₀_sq : sieveStepDelta μ G C j₀ ^ 2 < C₁ ^ 2 * ε := by
      have h := pow_lt_pow_left₀ hj₀_lt (sieveStepDelta_pos μ G hC1 hd_pos j₀).le two_ne_zero
      rwa [mul_pow, Real.sq_sqrt hε0] at h
    by_cases hj₀_le2 : j₀ ≤ 2
    · have hd_sq_le : l2Diam μ G ^ 2 ≤ 4 * (C + 1) ^ 2 * sieveStepDelta μ G C j₀ ^ 2 := by
        rw [sieveStepDelta_def, div_pow, mul_pow]
        have hpow : (2 : ℝ) ^ (j₀ - 1) ≤ 2 := by
          have : j₀ - 1 ≤ 1 := by omega
          have h1 : (2 : ℝ) ^ (j₀ - 1) ≤ (2 : ℝ) ^ (1 : ℕ) :=
            pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) this
          simpa using h1
        have hsq : ((2 : ℝ) ^ (j₀ - 1)) ^ 2 ≤ 4 := by
          nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (j₀ - 1) by positivity]
        have h1 : l2Diam μ G ^ 2 = ((2 : ℝ) ^ (j₀ - 1)) ^ 2 * (C + 1) ^ 2 *
            (l2Diam μ G ^ 2 / (((2 : ℝ) ^ (j₀ - 1)) ^ 2 * (C + 1) ^ 2)) := by
          field_simp [hC0.ne']
        have hle := mul_le_mul_of_nonneg_right (a := (C + 1) ^ 2 *
            (l2Diam μ G ^ 2 / (((2 : ℝ) ^ (j₀ - 1)) ^ 2 * (C + 1) ^ 2))) hsq
          (by positivity)
        linarith
      have hcoef : 4 * (C + 1) ^ 2 * C₁ ^ 2 ≤ sieveUpperBoundConst αG β C φ := by
        rw [sieveUpperBoundConst_def]
        exact (le_max_right 1 _).trans (le_max_left _ _)
      refine hdiam_bound.trans (ENNReal.ofReal_le_ofReal ?_)
      rcases le_total (max (τ_Jb ^ 2) ε) (l2Diam μ G ^ 2) with hmin | hmin
      · rw [min_eq_left hmin]
        have hde : l2Diam μ G ^ 2 ≤ (4 * (C + 1) ^ 2 * C₁ ^ 2) * ε := by
          calc l2Diam μ G ^ 2 ≤ 4 * (C + 1) ^ 2 * sieveStepDelta μ G C j₀ ^ 2 := hd_sq_le
            _ ≤ 4 * (C + 1) ^ 2 * (C₁ ^ 2 * ε) :=
                mul_le_mul_of_nonneg_left hj₀_sq.le (by positivity)
            _ = (4 * (C + 1) ^ 2 * C₁ ^ 2) * ε := by ring
        have h1 := hde.trans (mul_le_mul hcoef (le_max_right (τ_Jb ^ 2) ε) hε0
          (sieveUpperBoundConst_pos hαG hαβG hC hφ32).le)
        linarith [mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4)]
      · rw [min_eq_right hmin]
        have h1 := le_mul_of_one_le_left (sq_nonneg (l2Diam μ G))
          (sieveUpperBoundConst_ge_one' αG β C φ)
        linarith [mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4)]
    · have hj₀_ge3 : 3 ≤ j₀ := by omega
      let J_tilde : ℕ := j₀ - 1
      have hJt1 : 1 ≤ J_tilde := by omega
      have hJtJb : J_tilde ≤ J_bar := by omega
      have hdelta_Jt : C₁ * Real.sqrt ε ≤ sieveStepDelta μ G C J_tilde := by
        by_contra! hlt
        have hmem : J_tilde ∈ Sbad := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hJt1, hJtJb⟩, hlt⟩
        have := Finset.min'_le Sbad J_tilde hmem
        omega
      have hrisk := halfEstKernel_sieve_risk_bound hαG hαβG hαF hC hφ1 hφ32 hε0 hε1 hG hF hf₀
        hstarG T hN hf_α hf hg hJt1 hJtJb hJbM hcond_Jb hdelta_Jt κ_c hκc
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hJb_gt1 h] at hrisk
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog2_Jb : Real.log 2 < (N : ℝ) * τ_Jb ^ 2 := sieveCondProp_imp_log_two_lt hcond_Jb
      have hτJt_eq : sieveRateThreshold μ G αG β C φ J_tilde =
          2 * sieveRateThreshold μ G αG β C φ j₀ := by
        have := sieveRateThreshold_succ (μ := μ) (F := G) (α := αG) (β := β) (C := C) (φ := φ)
          (j := J_tilde) hJt1
        rwa [show J_tilde + 1 = j₀ by omega] at this
      have hτJt_ge_τJb : τ_Jb ≤ sieveRateThreshold μ G αG β C φ J_tilde :=
        sieveRateThreshold_anti hC1 hJt1 hJtJb
      have hNτJt_ge : Real.log 2 ≤ (N : ℝ) * sieveRateThreshold μ G αG β C φ J_tilde ^ 2 := by
        have hsq : τ_Jb ^ 2 ≤ sieveRateThreshold μ G αG β C φ J_tilde ^ 2 :=
          pow_le_pow_left₀ (sieveRateThreshold_nonneg μ G hC1 J_bar) hτJt_ge_τJb 2
        nlinarith [Nat.cast_nonneg (α := ℝ) N]
      have hNpos : (0 : ℝ) < N := by positivity
      have hexp_le : Real.exp (-(N : ℝ) * sieveRateThreshold μ G αG β C φ J_tilde ^ 2 / 2) ≤
          Real.exp (-(Real.log 2 / 2)) :=
        Real.exp_le_exp.mpr (by linarith)
      have hτJt_sq_le : sieveRateThreshold μ G αG β C φ J_tilde ^ 2 ≤ 4 * C₁₀ * C₁ ^ 2 * ε := by
        have hj₀_tau : sieveRateThreshold μ G αG β C φ j₀ ^ 2 =
            C₁₀ * sieveStepDelta μ G C j₀ ^ 2 := by
          rw [sieveRateThreshold_eq_sqrt_mul_delta, mul_pow, Real.sq_sqrt hrate.le]
        rw [hτJt_eq, mul_pow, hj₀_tau]
        calc (2 : ℝ) ^ 2 * (C₁₀ * sieveStepDelta μ G C j₀ ^ 2)
            ≤ 4 * (C₁₀ * (C₁ ^ 2 * ε)) := by nlinarith [hj₀_sq.le, hrate.le]
          _ = 4 * C₁₀ * C₁ ^ 2 * ε := by ring
      have h1N_le : 1 / (N : ℝ) ≤ (4 * C₁₀ * C₁ ^ 2 / Real.log 2) * ε := by
        have h1 : (N : ℝ) * sieveRateThreshold μ G αG β C φ J_tilde ^ 2 ≤
            (N : ℝ) * (4 * C₁₀ * C₁ ^ 2 * ε) :=
          mul_le_mul_of_nonneg_left hτJt_sq_le hNpos.le
        have h2 : Real.log 2 ≤ (N : ℝ) * (4 * C₁₀ * C₁ ^ 2 * ε) := hNτJt_ge.trans h1
        rw [one_div, inv_le_iff_one_le_mul₀ hNpos]
        have h3 : 1 ≤ (4 * C₁₀ * C₁ ^ 2 * ε * (N : ℝ)) / Real.log 2 :=
          (one_le_div hlog2_pos).mpr (by linarith)
        exact h3.trans_eq (by ring)
      have hsum_le : ((10 * C + 12) ^ 2 / C₁₀) *
            sieveRateThreshold μ G αG β C φ J_tilde ^ 2 +
          (4 * (10 * C + 12) ^ 2 / C₁₀) * (1 / (N : ℝ)) *
            Real.exp (-(N : ℝ) * sieveRateThreshold μ G αG β C φ J_tilde ^ 2 / 2) ≤
          sieveUpperBoundConst αG β C φ * ε := by
        have hterm1 : ((10 * C + 12) ^ 2 / C₁₀) * sieveRateThreshold μ G αG β C φ J_tilde ^ 2 ≤
            4 * (10 * C + 12) ^ 2 * C₁ ^ 2 * ε := by
          calc ((10 * C + 12) ^ 2 / C₁₀) * sieveRateThreshold μ G αG β C φ J_tilde ^ 2
              ≤ ((10 * C + 12) ^ 2 / C₁₀) * (4 * C₁₀ * C₁ ^ 2 * ε) :=
                mul_le_mul_of_nonneg_left hτJt_sq_le (by positivity)
            _ = 4 * (10 * C + 12) ^ 2 * C₁ ^ 2 * ε := by
                have hne : C₁₀ ≠ 0 := hrate.ne'
                field_simp [hne]
        have hterm2 : (4 * (10 * C + 12) ^ 2 / C₁₀) * (1 / (N : ℝ)) *
            Real.exp (-(N : ℝ) * sieveRateThreshold μ G αG β C φ J_tilde ^ 2 / 2) ≤
            (4 * (10 * C + 12) ^ 2 * C₁ ^ 2 *
              (4 * Real.exp (-(Real.log 2 / 2)) / Real.log 2)) * ε := by
          have hmul1 : (1 / (N : ℝ)) *
              Real.exp (-(N : ℝ) * sieveRateThreshold μ G αG β C φ J_tilde ^ 2 / 2) ≤
              ((4 * C₁₀ * C₁ ^ 2 / Real.log 2) * ε) * Real.exp (-(Real.log 2 / 2)) :=
            mul_le_mul h1N_le hexp_le (Real.exp_pos _).le (by positivity)
          have hnn : 0 ≤ 4 * (10 * C + 12) ^ 2 / C₁₀ := by positivity
          have hmul2 := mul_le_mul_of_nonneg_left hmul1 hnn
          calc (4 * (10 * C + 12) ^ 2 / C₁₀) * (1 / (N : ℝ)) *
                Real.exp (-(N : ℝ) * sieveRateThreshold μ G αG β C φ J_tilde ^ 2 / 2)
              = (4 * (10 * C + 12) ^ 2 / C₁₀) * ((1 / (N : ℝ)) *
                  Real.exp (-(N : ℝ) * sieveRateThreshold μ G αG β C φ J_tilde ^ 2 / 2)) := by ring
            _ ≤ (4 * (10 * C + 12) ^ 2 / C₁₀) *
                  (((4 * C₁₀ * C₁ ^ 2 / Real.log 2) * ε) * Real.exp (-(Real.log 2 / 2))) := hmul2
            _ = (4 * (10 * C + 12) ^ 2 * C₁ ^ 2 *
                  (4 * Real.exp (-(Real.log 2 / 2)) / Real.log 2)) * ε := by
                have hne : C₁₀ ≠ 0 := hrate.ne'
                field_simp [hne]
        have hfactor : 4 * (10 * C + 12) ^ 2 * C₁ ^ 2 *
            (1 + 4 * Real.exp (-(Real.log 2 / 2)) / Real.log 2) ≤
            sieveUpperBoundConst αG β C φ := by
          rw [sieveUpperBoundConst_def]
          exact (le_max_right _ _).trans (le_max_right _ _)
        calc ((10 * C + 12) ^ 2 / C₁₀) * sieveRateThreshold μ G αG β C φ J_tilde ^ 2 +
              (4 * (10 * C + 12) ^ 2 / C₁₀) * (1 / (N : ℝ)) *
                Real.exp (-(N : ℝ) * sieveRateThreshold μ G αG β C φ J_tilde ^ 2 / 2)
            ≤ 4 * (10 * C + 12) ^ 2 * C₁ ^ 2 * ε +
                (4 * (10 * C + 12) ^ 2 * C₁ ^ 2 *
                  (4 * Real.exp (-(Real.log 2 / 2)) / Real.log 2)) * ε :=
              add_le_add hterm1 hterm2
          _ = (4 * (10 * C + 12) ^ 2 * C₁ ^ 2 *
                (1 + 4 * Real.exp (-(Real.log 2 / 2)) / Real.log 2)) * ε := by ring
          _ ≤ sieveUpperBoundConst αG β C φ * ε := mul_le_mul_of_nonneg_right hfactor hε0
      rcases le_total (max (τ_Jb ^ 2) ε) (l2Diam μ G ^ 2) with hmin | hmin
      · rw [min_eq_left hmin]
        refine hrisk.trans (ENNReal.ofReal_le_ofReal ?_)
        have h1 : sieveUpperBoundConst αG β C φ * ε ≤
            sieveUpperBoundConst αG β C φ * max (τ_Jb ^ 2) ε :=
          mul_le_mul_of_nonneg_left (le_max_right _ _)
            (sieveUpperBoundConst_pos hαG hαβG hC hφ32).le
        linarith [mul_le_mul_of_nonneg_left (hsum_le.trans h1) (by norm_num : (0 : ℝ) ≤ 4)]
      · exact hle_d hmin

/-- **Minimax upper bound for zero-lower-bounded classes** (repaired half-lift direction of
Proposition `Extending results to zero lower bound`, `main.tex:605-607`): when
`F ⊆ ambientDensityClass μ 0 β` is star-shaped around an `α`-lower-bounded density `f_α ∈ F`
(`0 < α`), there exists a pruned sieve tree `T` on the half-lifted class `G := halfLiftClass f_α F`
such that `coinFlipSieveKernel` achieves worst-case corrupted squared-$L_2$ risk bounded by
`4 * minimaxUpperConst (α / 2) β c φ * rate_F`, matching both `robustMinimaxRiskRand` and
`robustMinimaxRiskDet`. -/
theorem robust_minimax_rate_zero_lower_bound_upper {μ : Measure B} [IsProbabilityMeasure μ]
    [MeasurableSingletonClass B] {α β c φ ε : ℝ} (hα : 0 < α)
    (hc_C : 8 + 4 * Real.sqrt (1 / ((α / 2) * klLowerConst (α / 2) β)) < c)
    (hc_13 : 131072 < c) (hφ1 : 1 < φ) (hφ32 : φ < 3 / 2) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3)
    {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ 0 β) {f_α : B → ℝ} (hf_α : f_α ∈ F)
    (hα_lb : ∀ x, α ≤ f_α x) (hstar : StarConvex ℝ f_α F) (N : ℕ) (hN : 1 ≤ N) :
    let G := halfLiftClass f_α F
    let C := c / 4 - 1
    let J_bar := sieveStopLevel μ G (α / 2) β C φ N c
    let rate := max (min (tauStar μ F N c ^ 2) (l2Diam μ F ^ 2)) (min ε (l2Diam μ F ^ 2))
    ∃ T : PrunedSieveTree μ G f_α (2 * (C + 1)) J_bar,
      (∀ (f : F) (κ_c : Kernel (Fin N → B) (Fin N → B)), IsRandCorrupt N ε κ_c →
        corruptedKernelRisk μ le_rfl F hF N
            (coinFlipSieveKernel (half_pos hα).le
              (halfLiftClass_subset_ambient hF (hF hf_α) hα_lb) T N ε f_α (hF hf_α)) κ_c f ≤
          ENNReal.ofReal (4 * minimaxUpperConst (α / 2) β c φ * rate)) ∧
      robustMinimaxRiskRand μ le_rfl F hF N ε ≤
        ENNReal.ofReal (4 * minimaxUpperConst (α / 2) β c φ * rate) ∧
      robustMinimaxRiskDet μ le_rfl F hF N ε ≤
        ENNReal.ofReal (4 * minimaxUpperConst (α / 2) β c φ * rate) := by
  intro G C J_bar rate
  have hα2 : 0 < α / 2 := half_pos hα
  have hαβ : α / 2 < β := half_alpha_lt_beta hα (hF hf_α) hα_lb
  have hC : 1 + Real.sqrt (1 / ((α / 2) * klLowerConst (α / 2) β)) < C := by
    dsimp [C]; linarith
  have h4C : 4 * (C + 1) = c := by dsimp [C]; ring
  have hG : G ⊆ ambientDensityClass μ (α / 2) β :=
    halfLiftClass_subset_ambient hF (hF hf_α) hα_lb
  have hf_αG : f_α ∈ G := f_alpha_mem_halfLiftClass hf_α
  have hstarG : StarConvex ℝ f_α G := starConvex_halfLiftClass hstar
  obtain ⟨T, -, -, -⟩ := multistage_sieve_upper_bound_tree_uncond hα2 hαβ hC
    hφ1 hφ32 hε0 hε1 hG hf_αG hstarG N hN
  revert T; rw [h4C]; intro T
  have hsingle : ∀ (f : F) (κ_c : Kernel (Fin N → B) (Fin N → B)), IsRandCorrupt N ε κ_c →
      corruptedKernelRisk μ le_rfl F hF N
          (coinFlipSieveKernel hα2.le hG T N ε f_α (hF hf_α)) κ_c f ≤
        ENNReal.ofReal (4 * sieveUpperBoundConst (α / 2) β C φ *
          min (max (sieveRateThreshold μ G (α / 2) β C φ J_bar ^ 2) ε) (l2Diam μ G ^ 2)) := by
    intro f κ_c hκc
    have hJbM : sieveStopLevel μ G (α / 2) β C φ N (4 * (C + 1)) ≤ J_bar := by
      dsimp only [J_bar]; rw [h4C]
    have hrisk := halfEstKernel_sieve_risk_single hα2 hαβ le_rfl hC hφ1 hφ32 hε0 hε1 hG hF
      hf_αG hstarG T hN hJbM (hF hf_α) f.2 ⟨f.1, f.2, rfl⟩ κ_c hκc
    simpa [J_bar, h4C] using hrisk
  set dG := l2Diam μ G
  set τ_starG := tauStar μ G N c
  set τ_JbG := sieveRateThreshold μ G (α / 2) β C φ J_bar
  set targetG := max (min (τ_starG ^ 2) (dG ^ 2)) (min ε (dG ^ 2))
  have hboundG : sieveUpperBoundConst (α / 2) β C φ * min (max (τ_JbG ^ 2) ε) (dG ^ 2) ≤
      minimaxUpperConst (α / 2) β c φ * targetG := by
    set K := max 16 ((8 * max 1 (2 * Real.sqrt (corruptRate (α / 2) β C φ) / c)) ^ 2)
    have hK16 : 16 ≤ K := le_max_left _ _
    have hK1 : 1 ≤ K := by linarith
    have hs_pos : 0 < sieveUpperBoundConst (α / 2) β C φ :=
      sieveUpperBoundConst_pos hα2 hαβ hC hφ32
    have hmin_eq : min (max (τ_JbG ^ 2) ε) (dG ^ 2) =
        max (min (τ_JbG ^ 2) (dG ^ 2)) (min ε (dG ^ 2)) :=
      min_max_distrib_right _ _ _
    have hK_target : min (max (τ_JbG ^ 2) ε) (dG ^ 2) ≤ K * targetG := by
      rcases eq_or_lt_of_le (l2Diam_nonneg μ G) with hd0 | hd_pos
      · have : dG ^ 2 = 0 := by dsimp [dG]; rw [← hd0, zero_pow two_ne_zero]
        have h1 : min (max (τ_JbG ^ 2) ε) (dG ^ 2) ≤ 0 := (min_le_right _ _).trans_eq this
        have h2 : 0 ≤ targetG := le_max_of_le_left (le_min (sq_nonneg _) (sq_nonneg _))
        exact h1.trans (mul_nonneg (by positivity) h2)
      have hc0 : 0 < c := by linarith
      have hc2 : 2 < c := by linarith
      have hτ_pos : 0 < τ_starG := tauStar_pos_of_l2Diam_pos hα2.le hG hf_αG hstarG hN hc2 hd_pos
      by_cases hbig : 4 * Real.log 2 < (N : ℝ) * τ_starG ^ 2
      · set M₀ := max 1 (2 * Real.sqrt (corruptRate (α / 2) β C φ) / c)
        set τ_tilde := 4 * M₀ * τ_starG
        have hM₀_ge1 : 1 ≤ M₀ := le_max_left _ _
        have hM₀_pos : 0 < M₀ := by linarith
        have hrate_pos : 0 < corruptRate (α / 2) β C φ := corruptRate_pos hα2 hαβ hC hφ32
        have hsqrt_pos : 0 < Real.sqrt (corruptRate (α / 2) β C φ) := Real.sqrt_pos.mpr hrate_pos
        have hr_ge : 2 * τ_starG ≤
            τ_tilde * (2 * (C + 1)) / Real.sqrt (corruptRate (α / 2) β C φ) := by
          have hM₀_ge2 : 2 * Real.sqrt (corruptRate (α / 2) β C φ) / c ≤ M₀ := le_max_right _ _
          have hfac : 1 ≤ M₀ * (c / (2 * Real.sqrt (corruptRate (α / 2) β C φ))) := by
            have hnn : 0 ≤ c / (2 * Real.sqrt (corruptRate (α / 2) β C φ)) := by positivity
            have := mul_le_mul_of_nonneg_right hM₀_ge2 hnn
            rwa [show 2 * Real.sqrt (corruptRate (α / 2) β C φ) / c *
                (c / (2 * Real.sqrt (corruptRate (α / 2) β C φ))) = 1 by
              field_simp [hc0.ne', hsqrt_pos.ne']] at this
          have h2C : 2 * (C + 1) = c / 2 := by dsimp [C]; ring
          have hr_eq : τ_tilde * (2 * (C + 1)) / Real.sqrt (corruptRate (α / 2) β C φ) =
              4 * (M₀ * (c / (2 * Real.sqrt (corruptRate (α / 2) β C φ)))) * τ_starG := by
            rw [h2C]; dsimp [τ_tilde]; ring
          rw [hr_eq]; nlinarith
        have hpack : localPackingNumber μ G
            (τ_tilde * (2 * (C + 1)) / Real.sqrt (corruptRate (α / 2) β C φ)) c ≤
            localPackingNumber μ G (2 * τ_starG) c :=
          localPackingNumber_anti_tau hα2.le hG hf_αG hstarG (by linarith) hr_ge hc0
        have hent_le := monotone_enatLog hpack
        rw [← localMetricEntropy_def, ← localMetricEntropy_def] at hent_le
        have hent_lt := localMetricEntropy_lt_of_gt_tauStar hα2.le hG ⟨f_α, hf_αG⟩ hN hc0
          (by linarith : τ_starG < 2 * τ_starG)
        have h4ent_lt : 4 * localMetricEntropy μ G
            (τ_tilde * (2 * (C + 1)) / Real.sqrt (corruptRate (α / 2) β C φ)) c <
            (((N : ℝ) * τ_tilde ^ 2 : ℝ) : EReal) := by
          have h4τ : (4 * τ_starG) ^ 2 ≤ τ_tilde ^ 2 := by
            dsimp [τ_tilde]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2
          have hN4 : (N : ℝ) * (4 * τ_starG) ^ 2 ≤ (N : ℝ) * τ_tilde ^ 2 :=
            mul_le_mul_of_nonneg_left h4τ (Nat.cast_nonneg _)
          cases hr : localMetricEntropy μ G
              (τ_tilde * (2 * (C + 1)) / Real.sqrt (corruptRate (α / 2) β C φ)) c with
          | bot => rw [EReal.mul_bot_of_pos (by norm_num)]; exact EReal.bot_lt_coe _
          | top => exact absurd ((hr ▸ hent_le).trans_lt hent_lt) (not_lt_of_ge le_top)
          | coe r =>
            cases hs : localMetricEntropy μ G (2 * τ_starG) c with
            | bot =>
              have hbot := hent_le
              rw [hr, hs] at hbot
              exact absurd hbot (by simp)
            | top => rw [hs] at hent_lt; exact absurd hent_lt (not_lt_of_ge le_top)
            | coe s =>
              have hrs : r ≤ s := EReal.coe_le_coe_iff.mp (by simpa [hr, hs] using hent_le)
              have hs_lt : s < (N : ℝ) * (2 * τ_starG) ^ 2 :=
                EReal.coe_lt_coe_iff.mp (by simpa [hs] using hent_lt)
              rw [show (4 : EReal) = ((4 : ℝ) : EReal) from rfl, ← EReal.coe_mul,
                EReal.coe_lt_coe_iff]
              have h4eq : (N : ℝ) * (4 * τ_starG) ^ 2 = 4 * ((N : ℝ) * (2 * τ_starG) ^ 2) := by
                ring
              linarith
        have hlog_lt : ((Real.log 2 : ℝ) : EReal) < (((N : ℝ) * τ_tilde ^ 2 : ℝ) : EReal) := by
          rw [EReal.coe_lt_coe_iff]
          have h1 : Real.log 2 < 4 * Real.log 2 := by
            linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
          have h4τ : (4 * τ_starG) ^ 2 ≤ τ_tilde ^ 2 := by
            dsimp [τ_tilde]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2
          have hN4 : (N : ℝ) * τ_starG ^ 2 ≤ (N : ℝ) * τ_tilde ^ 2 :=
            mul_le_mul_of_nonneg_left (by linarith [sq_nonneg τ_starG]) (Nat.cast_nonneg _)
          linarith
        have hτ_tilde_pos : 0 < τ_tilde := by dsimp [τ_tilde]; positivity
        have hJb_le := sieveRateThreshold_stopLevel_le_two_mul_of_cond hα2 hαβ hG hf_αG hstarG
          hC hφ32 hc0 hd_pos hτ_tilde_pos (max_lt h4ent_lt hlog_lt)
        have hτJb_sq : τ_JbG ^ 2 ≤ K * τ_starG ^ 2 := by
          have hle1 : τ_JbG ≤ (8 * M₀) * τ_starG := by
            have h2τ : 2 * τ_tilde = (8 * M₀) * τ_starG := by dsimp [τ_tilde]; ring
            dsimp [τ_JbG, J_bar]; linarith
          have hsq := pow_le_pow_left₀
            (sieveRateThreshold_nonneg μ G (by linarith) J_bar) hle1 2
          have hK_ge : (8 * M₀) ^ 2 ≤ K := le_max_right _ _
          calc τ_JbG ^ 2 ≤ ((8 * M₀) * τ_starG) ^ 2 := hsq
            _ = (8 * M₀) ^ 2 * τ_starG ^ 2 := by ring
            _ ≤ K * τ_starG ^ 2 := mul_le_mul_of_nonneg_right hK_ge (sq_nonneg _)
        rw [hmin_eq]
        refine max_le ?_ ?_
        · refine (min_le_min_right (dG ^ 2) hτJb_sq).trans ?_
          have hmin_le : min (K * τ_starG ^ 2) (dG ^ 2) ≤ K * min (τ_starG ^ 2) (dG ^ 2) := by
            rcases le_total (τ_starG ^ 2) (dG ^ 2) with h | h
            · rw [min_eq_left h]; exact min_le_left _ _
            · rw [min_eq_right h]
              exact (min_le_right _ _).trans (le_mul_of_one_le_left (sq_nonneg _) hK1)
          exact hmin_le.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
        · refine (le_mul_of_one_le_left (le_min hε0 (sq_nonneg _)) hK1).trans ?_
          exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      · push Not at hbig
        have hd_le := l2Diam_le_four_mul_tauStar' hα2.le hG hf_αG hstarG hN hc_13 hbig
        have hd_sq : dG ^ 2 ≤ 16 * τ_starG ^ 2 := by
          have := pow_le_pow_left₀ hd_pos.le hd_le 2
          linarith
        have hmin_d : dG ^ 2 ≤ 16 * min (τ_starG ^ 2) (dG ^ 2) := by
          rcases le_total (τ_starG ^ 2) (dG ^ 2) with h | h
          · rw [min_eq_left h]; exact hd_sq
          · rw [min_eq_right h]; nlinarith [sq_nonneg dG]
        exact (min_le_right _ _).trans (hmin_d.trans ((mul_le_mul_of_nonneg_right hK16
          (le_min (sq_nonneg _) (sq_nonneg _))).trans
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))))
    have hmul := mul_le_mul_of_nonneg_left hK_target hs_pos.le
    simpa [minimaxUpperConst_def, C, K, mul_assoc] using hmul
  have hrateG_le : targetG ≤ rate := by
    have hc0 : 0 < c := by linarith
    have htau_le : τ_starG ≤ tauStar μ F N c :=
      tauStar_halfLiftClass_le hF hf_α hstar (hF hf_α) hN hc0
    have htau_sq : τ_starG ^ 2 ≤ tauStar μ F N c ^ 2 :=
      pow_le_pow_left₀ (tauStar_nonneg μ G N c) htau_le 2
    have hdiam_le : dG ≤ l2Diam μ F := by
      dsimp only [dG]; rw [l2Diam_halfLiftClass hF f_α]
      linarith [l2Diam_nonneg μ F]
    have hdiam_sq : dG ^ 2 ≤ l2Diam μ F ^ 2 :=
      pow_le_pow_left₀ (l2Diam_nonneg μ G) hdiam_le 2
    exact max_le
      ((min_le_min htau_sq hdiam_sq).trans (le_max_left _ _))
      ((min_le_min_left ε hdiam_sq).trans (le_max_right _ _))
  have hconst_pos : 0 < minimaxUpperConst (α / 2) β c φ :=
    minimaxUpperConst_pos hα2 hαβ hc_C hφ32
  have hfinal_le : 4 * sieveUpperBoundConst (α / 2) β C φ *
        min (max (τ_JbG ^ 2) ε) (dG ^ 2) ≤
      4 * minimaxUpperConst (α / 2) β c φ * rate := by
    calc 4 * sieveUpperBoundConst (α / 2) β C φ * min (max (τ_JbG ^ 2) ε) (dG ^ 2)
        ≤ 4 * (minimaxUpperConst (α / 2) β c φ * targetG) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hboundG (by norm_num)
      _ ≤ 4 * (minimaxUpperConst (α / 2) β c φ * rate) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrateG_le hconst_pos.le)
            (by norm_num)
      _ = 4 * minimaxUpperConst (α / 2) β c φ * rate := by ring
  have hrisk_all : ∀ (f : F) (κ_c : Kernel (Fin N → B) (Fin N → B)), IsRandCorrupt N ε κ_c →
      corruptedKernelRisk μ le_rfl F hF N
          (coinFlipSieveKernel hα2.le hG T N ε f_α (hF hf_α)) κ_c f ≤
        ENNReal.ofReal (4 * minimaxUpperConst (α / 2) β c φ * rate) := fun f κ_c hκc ↦
    (hsingle f κ_c hκc).trans (ENNReal.ofReal_le_ofReal hfinal_le)
  have hrand : robustMinimaxRiskRand μ le_rfl F hF N ε ≤
      ENNReal.ofReal (4 * minimaxUpperConst (α / 2) β c φ * rate) := by
    rw [robustMinimaxRiskRand_def]
    refine iInf₂_le_of_le (coinFlipSieveKernel hα2.le hG T N ε f_α (hF hf_α))
      (isMarkovKernel_coinFlipSieveKernel hα2.le hG T N ε f_α (hF hf_α)) ?_
    exact iSup_le fun f ↦ iSup₂_le fun κ_c hκc ↦ hrisk_all f κ_c hκc
  exact ⟨T, hrisk_all, hrand,
    (robustMinimaxRiskDet_le_robustMinimaxRiskRand μ le_rfl F hF N ε).trans hrand⟩

/-- **Repaired Proposition `Extending results to zero lower bound`** (`main.tex:605-607`;
remark `main.tex:190-192, 611-613`): assuming `F ⊆ ambientDensityClass μ 0 β` is star-shaped
around an `α`-lower-bounded density `f_α ∈ F` (`0 < α`, `∀ x, α ≤ f_α x`) and satisfies
`IsConditionOptimal μ F N ε c₀ k` (`k > 7`, `0 ≤ ε ≤ 1 / 3`), both the deterministic and
randomized robust minimax squared-$L_2$ risks satisfy the optimal rate sandwich
`rate := max (min (tauStar^2) (d^2)) (min ε (d^2))` up to explicit positive constants depending
only on `(α, β, c, c₀)`. -/
theorem robust_minimax_rate_zero_lower_bound_repaired {μ : Measure B} [IsProbabilityMeasure μ]
    [MeasurableSingletonClass B] {α β c ε c₀ k : ℝ} (hα : 0 < α)
    (hc : minimaxThresholdC (α / 2) β k < c) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3)
    {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ 0 β) {f_α : B → ℝ} (hf_α : f_α ∈ F)
    (hα_lb : ∀ x, α ≤ f_α x) (hstar : StarConvex ℝ f_α F) (N : ℕ) (hN : 1 ≤ N)
    (hopt : IsConditionOptimal μ F N ε c₀ k) :
    let rate := max (min (tauStar μ F N c ^ 2) (l2Diam μ F ^ 2)) (min ε (l2Diam μ F ^ 2))
    ENNReal.ofReal ((1 / 4 : ℝ) * minimaxLowerConst (α / 2) c (c₀ / 4) * rate) ≤
        robustMinimaxRiskDet μ le_rfl F hF N ε ∧
      robustMinimaxRiskDet μ le_rfl F hF N ε ≤ robustMinimaxRiskRand μ le_rfl F hF N ε ∧
      robustMinimaxRiskRand μ le_rfl F hF N ε ≤
        ENNReal.ofReal (4 * minimaxUpperConst (α / 2) β c (5 / 4) * rate) := by
  have hc_unfold := hc
  rw [minimaxThresholdC_def] at hc_unfold
  have hc_C : 8 + 4 * Real.sqrt (1 / ((α / 2) * klLowerConst (α / 2) β)) < c :=
    lt_of_le_of_lt (le_max_left _ _) hc_unfold
  have hc_13 : 131072 < c :=
    lt_of_le_of_lt ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      hc_unfold
  obtain ⟨hdet_lo, hdet_rand⟩ := robust_minimax_rate_zero_lower_bound_lower hα hc hε0 hε1 hF hf_α
    hα_lb hstar N hN hopt
  obtain ⟨_, _, hrand_up, _⟩ := robust_minimax_rate_zero_lower_bound_upper (φ := 5 / 4) hα
    hc_C hc_13 (by norm_num) (by norm_num) hε0 hε1 hF hf_α hα_lb hstar N hN
  exact ⟨hdet_lo, hdet_rand, hrand_up⟩

end ZeroLowerBoundUpper

section Nonvacuity

/-- Joint non-vacuity witness for `robust_minimax_rate_zero_lower_bound_repaired` on
`F := ambientDensityClass unitIntervalProbMeasure 0 2` (`N = 32`, `ε = 1 / 4`, `α = 1`, `β = 2`):
`F` genuinely contains `zeroCenterDensity` (vanishing on `(1 / 2, 1]`), is star-shaped around
`constOneDensity ≥ 1`, satisfies `IsConditionOptimal` with `c₀ = 1 / 4, k = 8`, and has strictly
positive rate and explicit constants. -/
theorem zeroLowerBoundRepair_nonvacuity :
    let F : Set (Set.Icc (0 : ℝ) 1 → ℝ) := ambientDensityClass unitIntervalProbMeasure 0 2
    let hF : F ⊆ ambientDensityClass unitIntervalProbMeasure 0 2 := Subset.rfl
    let c : ℝ := minimaxThresholdC (1 / 2) 2 8 + 1
    let rate := max (min (tauStar unitIntervalProbMeasure F 32 c ^ 2)
      (l2Diam unitIntervalProbMeasure F ^ 2))
      (min (1 / 4 : ℝ) (l2Diam unitIntervalProbMeasure F ^ 2))
    (zeroCenterDensity ∈ F ∧ zeroCenterDensity ⟨3 / 4, by norm_num, by norm_num⟩ = 0) ∧
      (constOneDensity ∈ F ∧ (∀ x, (1 : ℝ) ≤ constOneDensity x) ∧
        StarConvex ℝ constOneDensity F) ∧
      IsConditionOptimal unitIntervalProbMeasure F 32 (1 / 4) (1 / 4) 8 ∧
      0 < (1 / 4 : ℝ) * minimaxLowerConst (1 / 2) c (1 / 16) ∧
      0 < 4 * minimaxUpperConst (1 / 2) 2 c (5 / 4) ∧
      0 < rate ∧
      ENNReal.ofReal ((1 / 4 : ℝ) * minimaxLowerConst (1 / 2) c (1 / 16) * rate) ≤
        robustMinimaxRiskDet unitIntervalProbMeasure le_rfl F hF 32 (1 / 4) ∧
      robustMinimaxRiskRand unitIntervalProbMeasure le_rfl F hF 32 (1 / 4) ≤
        ENNReal.ofReal (4 * minimaxUpperConst (1 / 2) 2 c (5 / 4) * rate) := by
  intro F hF c rate
  have hf0_mem : zeroCenterDensity ∈ F := zeroCenterDensity_mem_ambient
  have hf0_zero : zeroCenterDensity ⟨3 / 4, by norm_num, by norm_num⟩ = 0 := by
    simp [zeroCenterDensity_apply]; norm_num
  have h1_mem : constOneDensity ∈ F := constOneDensity_mem_ambient
  have h1_lb : ∀ x, (1 : ℝ) ≤ constOneDensity x := fun x ↦ by rw [constOneDensity_apply]
  have hstar : StarConvex ℝ constOneDensity F :=
    (convex_ambientDensityClass unitIntervalProbMeasure 0 2).starConvex h1_mem
  obtain ⟨_, hmono_sub, hopt_mono⟩ := isConditionOptimal_piecewiseOptimal (N := 32) (by omega)
    (ε := 1 / 4) (by norm_num) (by norm_num)
  let F_mono : Set (Set.Icc (0 : ℝ) 1 → ℝ) :=
    {f | f ∈ ambientDensityClass unitIntervalProbMeasure (1 / 2) (3 / 2) ∧ Monotone f}
  have hsub_F : F_mono ⊆ F := fun f hf ↦ by
    have hm := hmono_sub hf
    exact ⟨hm.1, fun x ↦ ⟨by linarith [(hm.2.1 x).1], by linarith [(hm.2.1 x).2]⟩, hm.2.2⟩
  have hxi_mono : xiEpsilon unitIntervalProbMeasure F_mono 32 (1 / 4) ≤
      xiEpsilon unitIntervalProbMeasure F 32 (1 / 4) := by
    let S_mono := {r : ℝ | ∃ f₁ ∈ F_mono, ∃ f₂ ∈ F_mono,
      probTvDist (densityMeasure unitIntervalProbMeasure f₁)
        (densityMeasure unitIntervalProbMeasure f₂) ≤
          (1 / 4 - 1 / (32 : ℝ)) / (1 - (1 / 4 - 1 / (32 : ℝ))) ∧
        r = l2Norm unitIntervalProbMeasure (f₁ - f₂) ^ 2}
    rcases S_mono.eq_empty_or_nonempty with hS | hSne
    · rw [xiEpsilon_def]; change sSup S_mono ≤ _; rw [hS, Real.sSup_empty]
      exact xiEpsilon_nonneg unitIntervalProbMeasure F 32 (1 / 4)
    · rw [xiEpsilon_def]
      refine csSup_le hSne ?_
      rintro _ ⟨f₁, hf₁, f₂, hf₂, htv, rfl⟩
      exact le_csSup (bddAbove_xiEpsilon_set hF 32 (1 / 4))
        ⟨f₁, hsub_F hf₁, f₂, hsub_F hf₂, htv, rfl⟩
  have hopt : IsConditionOptimal unitIntervalProbMeasure F 32 (1 / 4) (1 / 4) 8 := by
    rw [isConditionOptimal_iff] at hopt_mono ⊢
    exact ⟨hopt_mono.1, hopt_mono.2.1, fun hεk ↦ (hopt_mono.2.2 hεk).trans hxi_mono⟩
  have hc : minimaxThresholdC (1 / 2 : ℝ) 2 8 < c := by dsimp [c]; linarith
  have hc_unfold := hc
  rw [minimaxThresholdC_def] at hc_unfold
  have hc_C : 8 + 4 * Real.sqrt (1 / ((1 / 2 : ℝ) * klLowerConst (1 / 2) 2)) < c :=
    lt_of_le_of_lt (le_max_left _ _) hc_unfold
  have hc0 : 0 < c := by
    have := Real.sqrt_nonneg (1 / ((1 / 2 : ℝ) * klLowerConst (1 / 2) 2))
    linarith
  have hd_ge : (1 : ℝ) ≤ l2Diam unitIntervalProbMeasure F :=
    l2Norm_constOne_sub_zeroCenter.symm.trans_le
      (l2Norm_sub_le_l2Diam hF h1_mem hf0_mem)
  have hd_sq_pos : 0 < l2Diam unitIntervalProbMeasure F ^ 2 := by nlinarith
  have hrate_pos : 0 < rate :=
    lt_of_lt_of_le (lt_min (by norm_num) hd_sq_pos) (le_max_right _ _)
  obtain ⟨hdet_lo, _, hrand_up⟩ := robust_minimax_rate_zero_lower_bound_repaired
    (μ := unitIntervalProbMeasure) (α := 1) (β := 2) (c := c) (ε := 1 / 4) (c₀ := 1 / 4)
    (k := 8) one_pos (by norm_num; exact hc) (by norm_num) (by norm_num) hF h1_mem h1_lb hstar
    32 (by omega) hopt
  refine ⟨⟨hf0_mem, hf0_zero⟩, ⟨h1_mem, h1_lb, hstar⟩, hopt, ?_, ?_, hrate_pos, ?_, ?_⟩
  · exact mul_pos (by norm_num) (minimaxLowerConst_pos (by norm_num) hc0 (by norm_num))
  · exact mul_pos (by norm_num)
      (minimaxUpperConst_pos (by norm_num) (by norm_num) hc_C (by norm_num))
  · rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ) / 4 by norm_num]
    exact hdet_lo
  · exact hrand_up

end Nonvacuity

end Papers.arxiv_2501_10025
