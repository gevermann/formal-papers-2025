module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Elokhin, "Asymptotics for a class of
   singular integrals of quotients with highly degenerate denominators", arXiv:2509.21604 (v1),
   https://arxiv.org/abs/2509.21604. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_21604/README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2509_21604.TubularVolume

import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Radial Shell Integrals and Hypersurface Estimates (`Lemma 2.3`)

Geometric and analytic radial shell estimates on the regular zero hypersurface $\Sigma_0 \subset D$
and on dyadic shells in $D \subset \mathbb{R}^d$, following Alexey Elokhin, *Asymptotics for a
class of singular integrals of quotients with highly degenerate denominators*
(`arXiv:2509.21604v1`), Section 2 (`Lemma 2.3`).

## Main declarations

* `Papers.arxiv_2509_21604.dyadic_outer_rpow_lintegral_le`: dyadic shell upper bound
  `\int_{B_R \setminus B_r} \|x\|^{-\alpha}\,dx \leq C \chi_{d, \alpha}(r)`.
* `Papers.arxiv_2509_21604.dyadic_inner_rpow_lintegral_le`: dyadic ball upper bound
  `\int_{B_\rho \setminus \{0\}} \|x\|^{-\alpha}\,dx \leq C \rho^{d - \alpha}`.
* `Papers.arxiv_2509_21604.lintegral_regularZeroEuclidean_sdiff_ball_le`: outer radial shell
  bound `\int_{\Sigma_0 \cap K \setminus B_\delta} \|x_\xi\|^{-p}\,dm(\xi) \leq
  C \chi_{d, p+q}(\delta)` for `p \leq d - q` and `\delta \in (0, 1/2]` (`Lemma 2.3`,
  `\eqref{int_lemm}`).
* `Papers.arxiv_2509_21604.lintegral_regularZeroEuclidean_inter_ball_le`: inner radial ball
  bound `\int_{\Sigma_0 \cap K \cap B_\delta} \|x_\xi\|^{-p}\,dm(\xi) \leq
  C_1 \delta^{d - q - p}` for `p < d - q` and `\delta \in (0, 1/2]` (`Lemma 2.3`,
  `\eqref{int_lemm_2}`).
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff Interval ENNReal NNReal Topology

noncomputable section

namespace Papers.arxiv_2509_21604

section DyadicRadialShells

variable {d : ℕ}

/-- Dyadic shell decomposition bound for outer radial power integrals
`\int_{B_R \setminus B_r} \|x\|^{-\alpha}\,dx \leq C \chi_{d, \alpha}(r)`
when `1 \leq d`, `\alpha \leq d`, `0 < R`, and `0 < r \leq min (1/2) (R/2)`. -/
theorem dyadic_outer_rpow_lintegral_le (hd : 1 ≤ d) {α R : ℝ}
    (hα : α ≤ (d : ℝ)) (hR : 0 < R) :
    ∃ C > 0, ∀ r ∈ Ioc (0 : ℝ) (min (1 / 2) (R / 2)),
      ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R \ Metric.ball 0 r,
        ENNReal.ofReal (‖x‖ ^ (-α)) ≤ ENNReal.ofReal (C * chiFactor (d : ℝ) α r) := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]
    omega
  have hV_lt : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) < ⊤ := measure_ball_lt_top
  let V : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hV_nonneg : 0 ≤ V := ENNReal.toReal_nonneg
  by_cases hα0 : α ≤ 0
  · let C₀ : ℝ := (V + 1) * (R ^ (-α) * R ^ d + 1)
    refine ⟨C₀, by positivity, fun r _ ↦ ?_⟩
    have hchi : chiFactor (d : ℝ) α r = 1 := by
      apply chiFactor_of_ne
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    rw [hchi, mul_one]
    calc ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R \ Metric.ball 0 r,
          ENNReal.ofReal (‖x‖ ^ (-α))
        ≤ ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
            ENNReal.ofReal (‖x‖ ^ (-α)) := lintegral_mono_set sdiff_subset
      _ ≤ ∫⁻ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
            ENNReal.ofReal (R ^ (-α)) := by
          refine setLIntegral_mono' measurableSet_ball fun x hx ↦ ?_
          rw [Metric.mem_ball, dist_zero_right] at hx
          exact ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow (norm_nonneg x) hx.le (by linarith))
      _ = ENNReal.ofReal (R ^ (-α)) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) := by
          simp
      _ = ENNReal.ofReal (R ^ (-α)) *
            (ENNReal.ofReal (R ^ d) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
          rw [Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin d)) hR,
            finrank_euclideanSpace_fin]
      _ = ENNReal.ofReal (R ^ (-α) * (R ^ d * V)) := by
          rw [← ENNReal.ofReal_toReal hV_lt.ne,
            ← ENNReal.ofReal_mul (pow_nonneg hR.le d),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le (-α))]
      _ ≤ ENNReal.ofReal C₀ := by
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp only [C₀]
          nlinarith [mul_nonneg (Real.rpow_nonneg hR.le (-α)) (pow_nonneg hR.le d)]
  · push Not at hα0
    let M₀ : ℝ := 2 ^ d * V + 1
    have hM₀_pos : 0 < M₀ := by positivity
    by_cases hαd : α = (d : ℝ)
    · let C_eq : ℝ := M₀ * (((|Real.log R| + 2) / Real.log 2) / Real.log 2)
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      refine ⟨C_eq, by positivity, fun r hr ↦ ?_⟩
      have hr_pos : 0 < r := hr.1
      have hr_half : r ≤ 1 / 2 := le_trans hr.2 (min_le_left _ _)
      have hr_R : r ≤ R / 2 := le_trans hr.2 (min_le_right _ _)
      have hchi : chiFactor (d : ℝ) α r = |Real.log r| := by
        rw [hαd]; exact chiFactor_self (d : ℝ) r
      have hex : ∃ n : ℕ, R / r < (2 : ℝ) ^ n :=
        pow_unbounded_of_one_lt (R / r) (by norm_num : (1 : ℝ) < 2)
      let K : ℕ := Nat.find hex
      have hK_spec : R / r < (2 : ℝ) ^ K := Nat.find_spec hex
      have hK_pos : 1 ≤ K := by
        by_contra hK0
        have h0 : K = 0 := by omega
        rw [h0, pow_zero] at hK_spec
        have h2le : (2 : ℝ) ≤ R / r := (le_div_iff₀ hr_pos).mpr (by linarith)
        linarith
      have hKm1 : (2 : ℝ) ^ (K - 1) ≤ R / r := by
        have hlt : K - 1 < K := by omega
        exact not_lt.mp (Nat.find_min hex hlt)
      have hK_log : (K : ℝ) ≤ (((|Real.log R| + 2) / Real.log 2) / Real.log 2) * |Real.log r| := by
        have hr1 : r < 1 := by linarith
        have hlogr_neg : Real.log r < 0 := Real.log_neg hr_pos hr1
        have habs_logr : |Real.log r| = -Real.log r := abs_of_neg hlogr_neg
        have hlog2_le : Real.log 2 ≤ |Real.log r| := by
          rw [habs_logr, ← Real.log_inv]
          exact Real.log_le_log (by norm_num)
            ((le_inv_comm₀ (by norm_num) hr_pos).mpr (by linarith))
        have h1_le : 1 ≤ |Real.log r| / Real.log 2 := (one_le_div hlog2).mpr hlog2_le
        have hpow_log : ((K - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (R / r) := by
          rw [← Real.log_pow]
          exact Real.log_le_log (by positivity) hKm1
        rw [Real.log_div hR.ne' hr_pos.ne', sub_eq_add_neg, ← habs_logr] at hpow_log
        have hKm1_cast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
          rw [Nat.cast_sub hK_pos]; norm_num
        rw [hKm1_cast] at hpow_log
        have hK_bound : (K : ℝ) ≤ (Real.log R + |Real.log r|) / Real.log 2 + 1 := by
          have := (le_div_iff₀ hlog2).mpr hpow_log
          linarith
        have hlogR_le : Real.log R ≤ |Real.log R| := le_abs_self _
        have hlog2_le1 : Real.log 2 ≤ 1 := by
          rw [Real.log_le_iff_le_exp zero_lt_two]
          linarith [Real.add_one_le_exp (1 : ℝ)]
        calc (K : ℝ) ≤ (|Real.log R| + |Real.log r|) / Real.log 2 + 1 := by
              have : (Real.log R + |Real.log r|) / Real.log 2 ≤
                  (|Real.log R| + |Real.log r|) / Real.log 2 :=
                div_le_div_of_nonneg_right (by linarith) hlog2.le
              linarith
          _ = (|Real.log R| / Real.log 2 + 1) * 1 + |Real.log r| / Real.log 2 := by ring
          _ ≤ (|Real.log R| / Real.log 2 + 1) * (|Real.log r| / Real.log 2) +
                |Real.log r| / Real.log 2 := by
              gcongr
          _ = ((|Real.log R| + 2 * Real.log 2) / Real.log 2) * (|Real.log r| / Real.log 2) := by
              field_simp [hlog2.ne']; ring
          _ ≤ ((|Real.log R| + 2) / Real.log 2) * (|Real.log r| / Real.log 2) := by
              have hnum : |Real.log R| + 2 * Real.log 2 ≤ |Real.log R| + 2 := by linarith
              gcongr
          _ = (((|Real.log R| + 2) / Real.log 2) / Real.log 2) * |Real.log r| := by ring
      let shell : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦
        Metric.ball 0 (r * (2 : ℝ) ^ (k + 1)) \ Metric.ball 0 (r * (2 : ℝ) ^ k)
      have hcover : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R \ Metric.ball 0 r ⊆
          ⋃ k ∈ Finset.range K, shell k := by
        intro x hx
        rw [mem_sdiff, Metric.mem_ball, Metric.mem_ball, not_lt] at hx
        simp only [dist_zero_right] at hx
        have hxK : ‖x‖ < r * (2 : ℝ) ^ K := by
          linarith [hx.1, (div_lt_iff₀ hr_pos).mp hK_spec]
        have hex_k : ∃ j : ℕ, ‖x‖ < r * (2 : ℝ) ^ (j + 1) :=
          ⟨K - 1, by rwa [Nat.sub_add_cancel hK_pos]⟩
        let k := Nat.find hex_k
        have hk_lt : ‖x‖ < r * (2 : ℝ) ^ (k + 1) := Nat.find_spec hex_k
        have hk_range : k ∈ Finset.range K := by
          rw [Finset.mem_range]
          have hle : k ≤ K - 1 := Nat.find_min' hex_k (by rwa [Nat.sub_add_cancel hK_pos])
          omega
        have hk_ge : r * (2 : ℝ) ^ k ≤ ‖x‖ := by
          rcases Nat.eq_zero_or_pos k with hk0 | hkpos
          · simpa [hk0] using hx.2
          · have hprev : k - 1 < k := by omega
            have hnot := Nat.find_min hex_k hprev
            rw [Nat.sub_add_cancel hkpos] at hnot
            exact not_lt.mp hnot
        refine mem_iUnion₂.mpr ⟨k, hk_range, ?_⟩
        rw [mem_sdiff, Metric.mem_ball, Metric.mem_ball, not_lt]
        simp only [dist_zero_right]
        exact ⟨hk_lt, hk_ge⟩
      have hshell_bound : ∀ k : ℕ,
          ∫⁻ x in shell k, ENNReal.ofReal (‖x‖ ^ (-α)) ≤ ENNReal.ofReal M₀ := by
        intro k
        have hrk_pos : 0 < r * (2 : ℝ) ^ k := by positivity
        have hrk1_pos : 0 < r * (2 : ℝ) ^ (k + 1) := by positivity
        calc ∫⁻ x in shell k, ENNReal.ofReal (‖x‖ ^ (-α))
            ≤ ∫⁻ _ in shell k, ENNReal.ofReal ((r * (2 : ℝ) ^ k) ^ (-α)) := by
              refine setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) fun x hx ↦ ?_
              rw [mem_sdiff] at hx
              have hx_ge : r * (2 : ℝ) ^ k ≤ ‖x‖ :=
                not_lt.mp (by simpa [Metric.mem_ball] using hx.2)
              exact ENNReal.ofReal_le_ofReal
                (Real.rpow_le_rpow_of_nonpos hrk_pos hx_ge (by linarith))
          _ = ENNReal.ofReal ((r * (2 : ℝ) ^ k) ^ (-α)) * volume (shell k) := by simp
          _ ≤ ENNReal.ofReal ((r * (2 : ℝ) ^ k) ^ (-α)) *
                volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r * (2 : ℝ) ^ (k + 1))) := by
              gcongr
              exact sdiff_subset
          _ = ENNReal.ofReal ((r * (2 : ℝ) ^ k) ^ (-α)) *
                (ENNReal.ofReal ((r * (2 : ℝ) ^ (k + 1)) ^ d) *
                  volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
              rw [Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin d)) hrk1_pos,
                finrank_euclideanSpace_fin]
          _ = ENNReal.ofReal ((r * (2 : ℝ) ^ k) ^ (-α) * ((r * (2 : ℝ) ^ (k + 1)) ^ d * V)) := by
              rw [← ENNReal.ofReal_toReal hV_lt.ne,
                ← ENNReal.ofReal_mul (pow_nonneg hrk1_pos.le d),
                ← ENNReal.ofReal_mul (Real.rpow_nonneg hrk_pos.le (-α))]
          _ ≤ ENNReal.ofReal M₀ := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hpow_eq : (r * (2 : ℝ) ^ k) ^ (-α) * (r * (2 : ℝ) ^ (k + 1)) ^ d =
                  2 ^ d := by
                rw [hαd, ← Real.rpow_natCast (r * (2 : ℝ) ^ (k + 1)) d,
                  Real.mul_rpow hr_pos.le (by positivity),
                  Real.mul_rpow hr_pos.le (by positivity),
                  pow_succ, Real.mul_rpow (by positivity) (by norm_num)]
                have h1 : r ^ (-(d : ℝ)) * r ^ (d : ℝ) = 1 := by
                  rw [← Real.rpow_add hr_pos, neg_add_cancel, Real.rpow_zero]
                have h2 : ((2 : ℝ) ^ k) ^ (-(d : ℝ)) * ((2 : ℝ) ^ k) ^ (d : ℝ) = 1 := by
                  rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
                rw [Real.rpow_natCast (2 : ℝ) d]
                calc r ^ (-(d : ℝ)) * ((2 : ℝ) ^ k) ^ (-(d : ℝ)) *
                        (r ^ (d : ℝ) * (((2 : ℝ) ^ k) ^ (d : ℝ) * (2 : ℝ) ^ d))
                    = (r ^ (-(d : ℝ)) * r ^ (d : ℝ)) *
                        (((2 : ℝ) ^ k) ^ (-(d : ℝ)) * ((2 : ℝ) ^ k) ^ (d : ℝ)) * (2 : ℝ) ^ d := by
                      ring
                  _ = 2 ^ d := by rw [h1, h2, one_mul, one_mul]
              calc (r * (2 : ℝ) ^ k) ^ (-α) * ((r * (2 : ℝ) ^ (k + 1)) ^ d * V)
                  = ((r * (2 : ℝ) ^ k) ^ (-α) * (r * (2 : ℝ) ^ (k + 1)) ^ d) * V := by ring
                _ = 2 ^ d * V := by rw [hpow_eq]
                _ ≤ M₀ := by dsimp only [M₀]; linarith
      have hbi_le : ∫⁻ x in ⋃ k ∈ Finset.range K, shell k, ENNReal.ofReal (‖x‖ ^ (-α)) ≤
          ∑ k ∈ Finset.range K, ∫⁻ x in shell k, ENNReal.ofReal (‖x‖ ^ (-α)) := by
        have huniv_eq : (⋃ k ∈ Finset.range K, shell k) =
            ⋃ k : {k // k ∈ Finset.range K}, shell k.1 := by
          ext x; simp
        rw [huniv_eq]
        calc ∫⁻ x in ⋃ k : {k // k ∈ Finset.range K}, shell k.1, ENNReal.ofReal (‖x‖ ^ (-α))
            ≤ ∑' k : {k // k ∈ Finset.range K},
                ∫⁻ x in shell k.1, ENNReal.ofReal (‖x‖ ^ (-α)) := lintegral_iUnion_le _ _
          _ = ∑ k ∈ Finset.range K, ∫⁻ x in shell k, ENNReal.ofReal (‖x‖ ^ (-α)) := by
              rw [tsum_fintype, ← Finset.sum_coe_sort (Finset.range K)]
      calc ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R \ Metric.ball 0 r,
            ENNReal.ofReal (‖x‖ ^ (-α))
          ≤ ∫⁻ x in ⋃ k ∈ Finset.range K, shell k, ENNReal.ofReal (‖x‖ ^ (-α)) :=
            lintegral_mono_set hcover
        _ ≤ ∑ k ∈ Finset.range K, ∫⁻ x in shell k, ENNReal.ofReal (‖x‖ ^ (-α)) := hbi_le
        _ ≤ ∑ _ ∈ Finset.range K, ENNReal.ofReal M₀ :=
            Finset.sum_le_sum fun k _ ↦ hshell_bound k
        _ = ENNReal.ofReal ((K : ℝ) * M₀) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg K)]
        _ ≤ ENNReal.ofReal (C_eq * chiFactor (d : ℝ) α r) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [hchi]
            dsimp only [C_eq]
            calc (K : ℝ) * M₀ ≤
                  ((((|Real.log R| + 2) / Real.log 2) / Real.log 2) * |Real.log r|) * M₀ := by
                    gcongr
              _ = M₀ * (((|Real.log R| + 2) / Real.log 2) / Real.log 2) * |Real.log r| := by ring
    · have hβ_pos : 0 < (d : ℝ) - α :=
        lt_of_le_of_ne (sub_nonneg.mpr hα) (Ne.symm (sub_ne_zero.mpr (Ne.symm hαd)))
      let β : ℝ := (d : ℝ) - α
      let b : ℝ := (2 : ℝ) ^ β
      have hb_gt1 : 1 < b := Real.one_lt_rpow (by norm_num) hβ_pos
      let C_lt : ℝ := M₀ * (b / (b - 1)) * R ^ β
      refine ⟨C_lt, by positivity, fun r hr ↦ ?_⟩
      have hr_pos : 0 < r := hr.1
      have hr_R : r ≤ R / 2 := le_trans hr.2 (min_le_right _ _)
      have hchi : chiFactor (d : ℝ) α r = 1 :=
        chiFactor_of_ne (Ne.symm hαd) r
      rw [hchi, mul_one]
      have hex : ∃ n : ℕ, R / r < (2 : ℝ) ^ n :=
        pow_unbounded_of_one_lt (R / r) (by norm_num : (1 : ℝ) < 2)
      let K : ℕ := Nat.find hex
      have hK_spec : R / r < (2 : ℝ) ^ K := Nat.find_spec hex
      have hK_pos : 1 ≤ K := by
        by_contra hK0
        have h0 : K = 0 := by omega
        rw [h0, pow_zero] at hK_spec
        have h2le : (2 : ℝ) ≤ R / r := (le_div_iff₀ hr_pos).mpr (by linarith)
        linarith
      have hKm1 : (2 : ℝ) ^ (K - 1) ≤ R / r := by
        have hlt : K - 1 < K := by omega
        exact not_lt.mp (Nat.find_min hex hlt)
      let shell : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦
        Metric.ball 0 (r * (2 : ℝ) ^ (k + 1)) \ Metric.ball 0 (r * (2 : ℝ) ^ k)
      have hcover : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R \ Metric.ball 0 r ⊆
          ⋃ k ∈ Finset.range K, shell k := by
        intro x hx
        rw [mem_sdiff, Metric.mem_ball, Metric.mem_ball, not_lt] at hx
        simp only [dist_zero_right] at hx
        have hxK : ‖x‖ < r * (2 : ℝ) ^ K := by
          linarith [hx.1, (div_lt_iff₀ hr_pos).mp hK_spec]
        have hex_k : ∃ j : ℕ, ‖x‖ < r * (2 : ℝ) ^ (j + 1) :=
          ⟨K - 1, by rwa [Nat.sub_add_cancel hK_pos]⟩
        let k := Nat.find hex_k
        have hk_lt : ‖x‖ < r * (2 : ℝ) ^ (k + 1) := Nat.find_spec hex_k
        have hk_range : k ∈ Finset.range K := by
          rw [Finset.mem_range]
          have hle : k ≤ K - 1 := Nat.find_min' hex_k (by rwa [Nat.sub_add_cancel hK_pos])
          omega
        have hk_ge : r * (2 : ℝ) ^ k ≤ ‖x‖ := by
          rcases Nat.eq_zero_or_pos k with hk0 | hkpos
          · simpa [hk0] using hx.2
          · have hprev : k - 1 < k := by omega
            have hnot := Nat.find_min hex_k hprev
            rw [Nat.sub_add_cancel hkpos] at hnot
            exact not_lt.mp hnot
        refine mem_iUnion₂.mpr ⟨k, hk_range, ?_⟩
        rw [mem_sdiff, Metric.mem_ball, Metric.mem_ball, not_lt]
        simp only [dist_zero_right]
        exact ⟨hk_lt, hk_ge⟩
      have hshell_bound : ∀ k : ℕ,
          ∫⁻ x in shell k, ENNReal.ofReal (‖x‖ ^ (-α)) ≤
            ENNReal.ofReal (M₀ * r ^ β * b ^ k) := by
        intro k
        have hrk_pos : 0 < r * (2 : ℝ) ^ k := by positivity
        have hrk1_pos : 0 < r * (2 : ℝ) ^ (k + 1) := by positivity
        calc ∫⁻ x in shell k, ENNReal.ofReal (‖x‖ ^ (-α))
            ≤ ∫⁻ _ in shell k, ENNReal.ofReal ((r * (2 : ℝ) ^ k) ^ (-α)) := by
              refine setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) fun x hx ↦ ?_
              rw [mem_sdiff] at hx
              have hx_ge : r * (2 : ℝ) ^ k ≤ ‖x‖ :=
                not_lt.mp (by simpa [Metric.mem_ball] using hx.2)
              exact ENNReal.ofReal_le_ofReal
                (Real.rpow_le_rpow_of_nonpos hrk_pos hx_ge (by linarith))
          _ = ENNReal.ofReal ((r * (2 : ℝ) ^ k) ^ (-α)) * volume (shell k) := by simp
          _ ≤ ENNReal.ofReal ((r * (2 : ℝ) ^ k) ^ (-α)) *
                volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r * (2 : ℝ) ^ (k + 1))) := by
              gcongr
              exact sdiff_subset
          _ = ENNReal.ofReal ((r * (2 : ℝ) ^ k) ^ (-α) * ((r * (2 : ℝ) ^ (k + 1)) ^ d * V)) := by
              rw [Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin d)) hrk1_pos,
                finrank_euclideanSpace_fin, ← ENNReal.ofReal_toReal hV_lt.ne,
                ← ENNReal.ofReal_mul (pow_nonneg hrk1_pos.le d),
                ← ENNReal.ofReal_mul (Real.rpow_nonneg hrk_pos.le (-α))]
          _ ≤ ENNReal.ofReal (M₀ * r ^ β * b ^ k) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hpow_eq : (r * (2 : ℝ) ^ k) ^ (-α) * (r * (2 : ℝ) ^ (k + 1)) ^ (d : ℝ) =
                  2 ^ d * r ^ β * b ^ k := by
                rw [Real.mul_rpow hr_pos.le (by positivity),
                  Real.mul_rpow hr_pos.le (by positivity),
                  pow_succ, Real.mul_rpow (by positivity) (by norm_num),
                  Real.rpow_natCast (2 : ℝ) d]
                have hr_comb : r ^ (-α) * r ^ (d : ℝ) = r ^ β := by
                  rw [← Real.rpow_add hr_pos]
                  congr 1; dsimp only [β]; ring
                have h2_comb : ((2 : ℝ) ^ k) ^ (-α) * ((2 : ℝ) ^ k) ^ (d : ℝ) = b ^ k := by
                  rw [← Real.rpow_add (by positivity), ← Real.rpow_natCast (2 : ℝ) k,
                    ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast b k]
                  dsimp only [b, β]
                  rw [← Real.rpow_mul (by norm_num)]
                  congr 1; ring
                calc r ^ (-α) * ((2 : ℝ) ^ k) ^ (-α) *
                        (r ^ (d : ℝ) * (((2 : ℝ) ^ k) ^ (d : ℝ) * (2 : ℝ) ^ d))
                    = (2 : ℝ) ^ d * (r ^ (-α) * r ^ (d : ℝ)) *
                        (((2 : ℝ) ^ k) ^ (-α) * ((2 : ℝ) ^ k) ^ (d : ℝ)) := by ring
                  _ = 2 ^ d * r ^ β * b ^ k := by rw [hr_comb, h2_comb]
              have hrb_nonneg : 0 ≤ r ^ β * b ^ k := by positivity
              have hM_le : (2 : ℝ) ^ d * V ≤ M₀ := by dsimp only [M₀]; linarith
              calc (r * (2 : ℝ) ^ k) ^ (-α) * ((r * (2 : ℝ) ^ (k + 1)) ^ d * V)
                  = ((r * (2 : ℝ) ^ k) ^ (-α) * (r * (2 : ℝ) ^ (k + 1)) ^ (d : ℝ)) * V := by
                      rw [Real.rpow_natCast]; ring
                _ = (2 ^ d * r ^ β * b ^ k) * V := by rw [hpow_eq]
                _ = ((2 : ℝ) ^ d * V) * (r ^ β * b ^ k) := by ring
                _ ≤ M₀ * (r ^ β * b ^ k) :=
                    mul_le_mul_of_nonneg_right hM_le hrb_nonneg
                _ = M₀ * r ^ β * b ^ k := by ring
      have hbi_le : ∫⁻ x in ⋃ k ∈ Finset.range K, shell k, ENNReal.ofReal (‖x‖ ^ (-α)) ≤
          ∑ k ∈ Finset.range K, ∫⁻ x in shell k, ENNReal.ofReal (‖x‖ ^ (-α)) := by
        have huniv_eq : (⋃ k ∈ Finset.range K, shell k) =
            ⋃ k : {k // k ∈ Finset.range K}, shell k.1 := by
          ext x; simp
        rw [huniv_eq]
        calc ∫⁻ x in ⋃ k : {k // k ∈ Finset.range K}, shell k.1, ENNReal.ofReal (‖x‖ ^ (-α))
            ≤ ∑' k : {k // k ∈ Finset.range K},
                ∫⁻ x in shell k.1, ENNReal.ofReal (‖x‖ ^ (-α)) := lintegral_iUnion_le _ _
          _ = ∑ k ∈ Finset.range K, ∫⁻ x in shell k, ENNReal.ofReal (‖x‖ ^ (-α)) := by
              rw [tsum_fintype, ← Finset.sum_coe_sort (Finset.range K)]
      calc ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R \ Metric.ball 0 r,
            ENNReal.ofReal (‖x‖ ^ (-α))
          ≤ ∫⁻ x in ⋃ k ∈ Finset.range K, shell k, ENNReal.ofReal (‖x‖ ^ (-α)) :=
            lintegral_mono_set hcover
        _ ≤ ∑ k ∈ Finset.range K, ∫⁻ x in shell k, ENNReal.ofReal (‖x‖ ^ (-α)) := hbi_le
        _ ≤ ∑ k ∈ Finset.range K, ENNReal.ofReal (M₀ * r ^ β * b ^ k) :=
            Finset.sum_le_sum fun k _ ↦ hshell_bound k
        _ = ENNReal.ofReal (∑ k ∈ Finset.range K, M₀ * r ^ β * b ^ k) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by positivity)]
        _ ≤ ENNReal.ofReal C_lt := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← Finset.mul_sum, geom_sum_eq hb_gt1.ne' K]
            have hbK : b ^ K = b * b ^ (K - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hK_pos, pow_succ']
            have hbKm1 : b ^ (K - 1) ≤ (R / r) ^ β := by
              have : b ^ (K - 1) = ((2 : ℝ) ^ (K - 1)) ^ β := by
                rw [← Real.rpow_natCast b (K - 1), ← Real.rpow_natCast (2 : ℝ) (K - 1)]
                dsimp only [b]
                rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
                congr 1; ring
              rw [this]
              exact Real.rpow_le_rpow (by positivity) hKm1 hβ_pos.le
            have hgeom_le : (b ^ K - 1) / (b - 1) ≤ (b / (b - 1)) * (R / r) ^ β := by
              rw [div_mul_eq_mul_div]
              refine div_le_div_of_nonneg_right ?_ (by linarith)
              calc b ^ K - 1 ≤ b ^ K := by linarith
                _ = b * b ^ (K - 1) := hbK
                _ ≤ b * (R / r) ^ β := mul_le_mul_of_nonneg_left hbKm1 (by linarith)
            calc M₀ * r ^ β * ((b ^ K - 1) / (b - 1))
                ≤ M₀ * r ^ β * ((b / (b - 1)) * (R / r) ^ β) :=
                  mul_le_mul_of_nonneg_left hgeom_le (by positivity)
              _ = M₀ * (b / (b - 1)) * (r ^ β * (R / r) ^ β) := by ring
              _ = M₀ * (b / (b - 1)) * R ^ β := by
                  rw [Real.div_rpow hR.le hr_pos.le,
                    mul_div_cancel₀ _ (Real.rpow_pos_of_pos hr_pos β).ne']

/-- Dyadic inward ball decomposition bound for inner radial power integrals
`\int_{B_\rho \setminus \{0\}} \|x\|^{-\alpha}\,dx \leq C \rho^{d - \alpha}`
when `1 \leq d`, `\alpha < d`, and `0 < \rho`. -/
theorem dyadic_inner_rpow_lintegral_le (hd : 1 ≤ d) {α : ℝ} (hα : α < (d : ℝ)) :
    ∃ C > 0, ∀ ρ > 0,
      ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ \ {0},
        ENNReal.ofReal (‖x‖ ^ (-α)) ≤ ENNReal.ofReal (C * ρ ^ ((d : ℝ) - α)) := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]
    omega
  have hV_lt : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) < ⊤ := measure_ball_lt_top
  let V : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hV_nonneg : 0 ≤ V := ENNReal.toReal_nonneg
  let β : ℝ := (d : ℝ) - α
  have hβ_pos : 0 < β := sub_pos.mpr hα
  by_cases hα0 : α ≤ 0
  · refine ⟨V + 1, by positivity, fun ρ hρ ↦ ?_⟩
    calc ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ \ {0},
          ENNReal.ofReal (‖x‖ ^ (-α))
        ≤ ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ,
            ENNReal.ofReal (‖x‖ ^ (-α)) := lintegral_mono_set sdiff_subset
      _ ≤ ∫⁻ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ,
            ENNReal.ofReal (ρ ^ (-α)) := by
          refine setLIntegral_mono' measurableSet_ball fun x hx ↦ ?_
          rw [Metric.mem_ball, dist_zero_right] at hx
          exact ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow (norm_nonneg x) hx.le (by linarith))
      _ = ENNReal.ofReal (ρ ^ (-α)) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ) := by
          simp
      _ = ENNReal.ofReal (ρ ^ (-α) * (ρ ^ d * V)) := by
          rw [Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin d)) hρ,
            finrank_euclideanSpace_fin, ← ENNReal.ofReal_toReal hV_lt.ne,
            ← ENNReal.ofReal_mul (pow_nonneg hρ.le d),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hρ.le (-α))]
      _ ≤ ENNReal.ofReal ((V + 1) * ρ ^ β) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hr_comb : ρ ^ (-α) * ρ ^ d = ρ ^ β := by
            rw [← Real.rpow_natCast ρ d, ← Real.rpow_add hρ]
            congr 1; dsimp only [β]; ring
          calc ρ ^ (-α) * (ρ ^ d * V) = V * (ρ ^ (-α) * ρ ^ d) := by ring
            _ = V * ρ ^ β := by rw [hr_comb]
            _ ≤ (V + 1) * ρ ^ β := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · push Not at hα0
    let q_geom : ℝ := (1 / 2 : ℝ) ^ β
    have hq_nonneg : 0 ≤ q_geom := by positivity
    have hq_lt1 : q_geom < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hβ_pos
    let M₁ : ℝ := 2 ^ α * V + 1
    refine ⟨M₁ / (1 - q_geom), by positivity, fun ρ hρ ↦ ?_⟩
    let shell : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦
      Metric.ball 0 (ρ * (1 / 2 : ℝ) ^ k) \ Metric.ball 0 (ρ * (1 / 2 : ℝ) ^ (k + 1))
    have hcover : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ \ {0} ⊆ ⋃ k : ℕ, shell k := by
      intro x hx
      rw [mem_sdiff, mem_singleton_iff, Metric.mem_ball, dist_zero_right] at hx
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx.2
      have hex : ∃ n : ℕ, (1 / 2 : ℝ) ^ n < ‖x‖ / ρ :=
        exists_pow_lt_of_lt_one (div_pos hx_pos hρ) (by norm_num)
      have hex_k : ∃ k : ℕ, ρ * (1 / 2 : ℝ) ^ (k + 1) ≤ ‖x‖ := by
        obtain ⟨n, hn⟩ := hex
        refine ⟨n, ?_⟩
        have hstep : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ n :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
        calc ρ * (1 / 2 : ℝ) ^ (n + 1) ≤ ρ * (1 / 2 : ℝ) ^ n :=
              mul_le_mul_of_nonneg_left hstep hρ.le
          _ ≤ ‖x‖ := ((lt_div_iff₀' hρ).mp hn).le
      let k := Nat.find hex_k
      have hk_ge : ρ * (1 / 2 : ℝ) ^ (k + 1) ≤ ‖x‖ := Nat.find_spec hex_k
      have hk_lt : ‖x‖ < ρ * (1 / 2 : ℝ) ^ k := by
        rcases Nat.eq_zero_or_pos k with hk0 | hkpos
        · simpa [hk0] using hx.1
        · have hprev : k - 1 < k := by omega
          have hnot := Nat.find_min hex_k hprev
          rw [Nat.sub_add_cancel hkpos] at hnot
          exact lt_of_not_ge hnot
      refine mem_iUnion.mpr ⟨k, ?_⟩
      rw [mem_sdiff, Metric.mem_ball, Metric.mem_ball, not_lt]
      simp only [dist_zero_right]
      exact ⟨hk_lt, hk_ge⟩
    have hshell_bound : ∀ k : ℕ,
        ∫⁻ x in shell k, ENNReal.ofReal (‖x‖ ^ (-α)) ≤
          ENNReal.ofReal (M₁ * ρ ^ β * q_geom ^ k) := by
      intro k
      have hrk_pos : 0 < ρ * (1 / 2 : ℝ) ^ k := by positivity
      have hrk1_pos : 0 < ρ * (1 / 2 : ℝ) ^ (k + 1) := by positivity
      calc ∫⁻ x in shell k, ENNReal.ofReal (‖x‖ ^ (-α))
          ≤ ∫⁻ _ in shell k, ENNReal.ofReal ((ρ * (1 / 2 : ℝ) ^ (k + 1)) ^ (-α)) := by
            refine setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) fun x hx ↦ ?_
            rw [mem_sdiff] at hx
            have hx_ge : ρ * (1 / 2 : ℝ) ^ (k + 1) ≤ ‖x‖ :=
              not_lt.mp (by simpa [Metric.mem_ball, dist_zero_right] using hx.2)
            exact ENNReal.ofReal_le_ofReal
              (Real.rpow_le_rpow_of_nonpos hrk1_pos hx_ge (by linarith))
        _ = ENNReal.ofReal ((ρ * (1 / 2 : ℝ) ^ (k + 1)) ^ (-α)) * volume (shell k) := by simp
        _ ≤ ENNReal.ofReal ((ρ * (1 / 2 : ℝ) ^ (k + 1)) ^ (-α)) *
              volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ * (1 / 2 : ℝ) ^ k)) := by
            gcongr
            exact sdiff_subset
        _ = ENNReal.ofReal ((ρ * (1 / 2 : ℝ) ^ (k + 1)) ^ (-α) *
              ((ρ * (1 / 2 : ℝ) ^ k) ^ d * V)) := by
            rw [Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin d)) hrk_pos,
              finrank_euclideanSpace_fin, ← ENNReal.ofReal_toReal hV_lt.ne,
              ← ENNReal.ofReal_mul (pow_nonneg hrk_pos.le d),
              ← ENNReal.ofReal_mul (Real.rpow_nonneg hrk1_pos.le (-α))]
        _ ≤ ENNReal.ofReal (M₁ * ρ ^ β * q_geom ^ k) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hpow_eq : (ρ * (1 / 2 : ℝ) ^ (k + 1)) ^ (-α) * ((ρ * (1 / 2 : ℝ) ^ k) ^ d * V) =
                2 ^ α * V * ρ ^ β * q_geom ^ k := by
              rw [← Real.rpow_natCast (ρ * (1 / 2 : ℝ) ^ k) d,
                Real.mul_rpow hρ.le (by positivity),
                Real.mul_rpow hρ.le (by positivity),
                pow_succ, Real.mul_rpow (by positivity) (by norm_num)]
              have hr_comb : ρ ^ (-α) * ρ ^ (d : ℝ) = ρ ^ β := by
                rw [← Real.rpow_add hρ]
                congr 1; dsimp only [β]; ring
              have hhalf_α : (1 / 2 : ℝ) ^ (-α) = 2 ^ α := by
                rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
              have hhalf_k :
                  ((1 / 2 : ℝ) ^ k) ^ (-α) * ((1 / 2 : ℝ) ^ k) ^ (d : ℝ) = q_geom ^ k := by
                rw [← Real.rpow_add (by positivity), ← Real.rpow_natCast (1 / 2 : ℝ) k,
                  ← Real.rpow_mul (by norm_num)]
                dsimp only [q_geom, β]
                rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ ((d : ℝ) - α)) k,
                  ← Real.rpow_mul (by norm_num)]
                congr 1; ring
              calc ρ ^ (-α) * (((1 / 2 : ℝ) ^ k) ^ (-α) * (1 / 2 : ℝ) ^ (-α)) *
                      (ρ ^ (d : ℝ) * ((1 / 2 : ℝ) ^ k) ^ (d : ℝ) * V)
                  = (1 / 2 : ℝ) ^ (-α) * V * (ρ ^ (-α) * ρ ^ (d : ℝ)) *
                      (((1 / 2 : ℝ) ^ k) ^ (-α) * ((1 / 2 : ℝ) ^ k) ^ (d : ℝ)) := by ring
                _ = 2 ^ α * V * ρ ^ β * q_geom ^ k := by rw [hhalf_α, hr_comb, hhalf_k]
            rw [hpow_eq]
            have hrq_nonneg : 0 ≤ ρ ^ β * q_geom ^ k := by positivity
            have hM_le : 2 ^ α * V ≤ M₁ := by dsimp only [M₁]; linarith
            calc 2 ^ α * V * ρ ^ β * q_geom ^ k
                = (2 ^ α * V) * (ρ ^ β * q_geom ^ k) := by ring
              _ ≤ M₁ * (ρ ^ β * q_geom ^ k) := mul_le_mul_of_nonneg_right hM_le hrq_nonneg
              _ = M₁ * ρ ^ β * q_geom ^ k := by ring
    calc ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ \ {0},
          ENNReal.ofReal (‖x‖ ^ (-α))
        ≤ ∫⁻ x in ⋃ k : ℕ, shell k, ENNReal.ofReal (‖x‖ ^ (-α)) := lintegral_mono_set hcover
      _ ≤ ∑' k : ℕ, ∫⁻ x in shell k, ENNReal.ofReal (‖x‖ ^ (-α)) := lintegral_iUnion_le _ _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (M₁ * ρ ^ β * q_geom ^ k) :=
          tsum_le_tsum hshell_bound
      _ = ENNReal.ofReal (∑' k : ℕ, M₁ * ρ ^ β * q_geom ^ k) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
            ((summable_geometric_of_lt_one hq_nonneg hq_lt1).mul_left _)]
      _ = ENNReal.ofReal ((M₁ / (1 - q_geom)) * ρ ^ β) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nonneg hq_lt1]
          congr 1; ring

end DyadicRadialShells

section HypersurfaceRadialBounds

variable {d : ℕ}

/-- **Lemma 2.3 (`\label{lemm_int_over_sigma}`, `\eqref{int_lemm}`)**: Outer radial shell integral
estimate over the regular zero hypersurface `\Sigma_0`: for `p \leq d - q` and
`\delta \in (0, 1/2]`,
`\int_{\Sigma_0 \cap K \setminus B_\delta} \|x_\xi\|^{-p}\,dm(\xi) \leq C \chi_{d, p+q}(\delta)`. -/
theorem lintegral_regularZeroEuclidean_sdiff_ball_le
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    (hD_unit : ∀ x ∈ D, ‖x‖ < 1) {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω)
    (hd : 1 ≤ d) {q c_low c_up : ℝ} (hq : 1 ≤ q) (hc_low : 0 < c_low) (hc_up : 0 < c_up)
    (hgrad_lower : ∀ x ∈ D, c_low * ‖x‖ ^ q ≤ ‖gradient Ω x‖)
    (hgrad_upper : ∀ x ∈ D, ‖gradient Ω x‖ ≤ c_up * ‖x‖)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_comp : IsCompact K) (hK_sub : K ⊆ D)
    {p : ℝ} (hp : p ≤ (d : ℝ) - q) :
    let _ := euclideanHypersurfaceChartedSpace hD_open hΩ
    ∃ C > 0, ∀ δ ∈ Ioc (0 : ℝ) (1 / 2),
      ∫⁻ y in {y : regularZeroEuclidean D Ω | y.1 ∈ K \ Metric.ball 0 δ},
        ENNReal.ofReal (‖y.1‖ ^ (-p)) ∂euclideanHypersurfaceMeasure hD_open hΩ ≤
        ENNReal.ofReal (C * chiFactor (d : ℝ) (p + q) δ) := by
  let _ := euclideanHypersurfaceChartedSpace hD_open hΩ
  let _ : MeasurableSpace (regularZeroEuclidean D Ω) := borel (regularZeroEuclidean D Ω)
  have _ : BorelSpace (regularZeroEuclidean D Ω) := ⟨rfl⟩
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · refine ⟨1, zero_lt_one, fun δ hδ ↦ ?_⟩
    have hemp : {y : regularZeroEuclidean D Ω | y.1 ∈ (∅ : Set _) \ Metric.ball 0 δ} = ∅ := by
      ext y; simp
    rw [hemp, setLIntegral_empty]
    exact bot_le
  · obtain ⟨r_K, hr_K_pos, hr_K_sub⟩ := hK_comp.exists_thickening_subset_open hD_open hK_sub
    obtain ⟨Θ₁, hΘ₁_mem, htub⟩ := tubular_lintegral_eq hD_open hD_bdd hΩ hd
    obtain ⟨Θ₂, hΘ₂_mem, C_μ, hC_μ1, hμ_bounds⟩ := normalJacobianFactor_bounds hD_bdd hΩ
    let Θ : ℝ := (1 / 2) * min Θ₁ (min Θ₂ (min (1 / (2 * (c_up + 1))) (r_K / (c_up + 1))))
    have hΘ_pos : 0 < Θ := by
      have : 0 < min Θ₁ (min Θ₂ (min (1 / (2 * (c_up + 1))) (r_K / (c_up + 1)))) :=
        lt_min hΘ₁_mem.1 (lt_min hΘ₂_mem.1 (lt_min (by positivity) (by positivity)))
      dsimp only [Θ]; linarith
    have hΘ_lt1 : Θ < Θ₁ := by
      have hle : min Θ₁ (min Θ₂ (min (1 / (2 * (c_up + 1))) (r_K / (c_up + 1)))) ≤ Θ₁ :=
        min_le_left _ _
      dsimp only [Θ]; linarith [hΘ₁_mem.1]
    have hΘ_lt2 : Θ < Θ₂ := by
      have hle : min Θ₁ (min Θ₂ (min (1 / (2 * (c_up + 1))) (r_K / (c_up + 1)))) ≤ Θ₂ :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      dsimp only [Θ]; linarith [hΘ₂_mem.1]
    have hΘ_half : Θ ≤ 1 / (2 * (c_up + 1)) := by
      have hle : min Θ₁ (min Θ₂ (min (1 / (2 * (c_up + 1))) (r_K / (c_up + 1)))) ≤
          1 / (2 * (c_up + 1)) :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      dsimp only [Θ]; linarith [show (0 : ℝ) ≤ 1 / (2 * (c_up + 1)) by positivity]
    have hΘ_rK : Θ < r_K / (c_up + 1) := by
      have hle : min Θ₁ (min Θ₂ (min (1 / (2 * (c_up + 1))) (r_K / (c_up + 1)))) ≤
          r_K / (c_up + 1) :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
      have h1 : Θ ≤ (1 / 2) * (r_K / (c_up + 1)) := by
        dsimp only [Θ]; exact mul_le_mul_of_nonneg_left hle (by norm_num)
      have h2 : 0 < r_K / (c_up + 1) := by positivity
      linarith
    obtain ⟨C_rad, hC_rad_pos, hrad_bound⟩ :=
      dyadic_outer_rpow_lintegral_le hd (α := p + q) (R := 2) (by linarith) (by norm_num)
    let C_pt : ℝ := (max (2 ^ p) (2 ^ (-p))) * (c_low⁻¹ * (3 / 2 : ℝ) ^ q)
    let C_tot : ℝ := 2 * (C_μ / (2 * Θ)) * C_pt * C_rad + 1
    refine ⟨C_tot, by positivity, fun δ hδ ↦ ?_⟩
    have hδ_pos : 0 < δ := hδ.1
    have hδ_half : δ ≤ 1 / 2 := hδ.2
    let f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦
      if ‖x‖ ∈ Ico (δ / 2) 2 then ENNReal.ofReal (C_pt * ‖x‖ ^ (-(p + q))) else 0
    have hf_meas : Measurable f := by
      refine Measurable.ite ?_ (ENNReal.measurable_ofReal.comp
        (measurable_const.mul (measurable_norm.pow_const _))) measurable_const
      exact measurableSet_Ico.preimage measurable_norm
    have htub_eq := htub Θ ⟨hΘ_pos, hΘ_lt1⟩ f hf_meas
    let S_sub : Set (regularZeroEuclidean D Ω) :=
      {y : regularZeroEuclidean D Ω | y.1 ∈ K \ Metric.ball 0 δ}
    have hS_meas : MeasurableSet S_sub :=
      (hK_comp.isClosed.measurableSet.diff measurableSet_ball).preimage
        continuous_subtype_val.measurable
    have hfiber_bound : ∀ y ∈ S_sub,
        ENNReal.ofReal (‖y.1‖ ^ (-p)) ≤
          ENNReal.ofReal (C_μ / (2 * Θ)) *
            ∫⁻ θ in Ioo (-Θ) Θ,
              D.indicator (fun z ↦
                ENNReal.ofReal (‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ) * f z)
                (normalParamMap Ω (y.1, θ)) ∂volume := by
      intro y hyS
      obtain ⟨hyK, hy_not_ball⟩ := hyS
      rw [Metric.mem_ball, dist_zero_right, not_lt] at hy_not_ball
      have hyD : y.1 ∈ D := hK_sub hyK
      have hy_norm_pos : 0 < ‖y.1‖ := lt_of_lt_of_le hδ_pos hy_not_ball
      have hy_norm_lt1 : ‖y.1‖ < 1 := hD_unit y.1 hyD
      have hinner_pt : ∀ θ ∈ Ioo (-Θ) Θ,
          ENNReal.ofReal (‖y.1‖ ^ (-p)) ≤
            ENNReal.ofReal (C_μ) *
              D.indicator (fun z ↦
                ENNReal.ofReal (‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ) * f z)
                (normalParamMap Ω (y.1, θ)) := by
        intro θ hθ
        have habs_θ : |θ| < Θ := abs_lt.mpr hθ
        have hgrad_up : ‖normalVec Ω y.1‖ ≤ c_up * ‖y.1‖ := hgrad_upper y.1 hyD
        have hstep_le : |θ| * ‖normalVec Ω y.1‖ ≤ (1 / 2) * ‖y.1‖ := by
          calc |θ| * ‖normalVec Ω y.1‖
              ≤ Θ * (c_up * ‖y.1‖) :=
                mul_le_mul habs_θ.le hgrad_up (norm_nonneg _) hΘ_pos.le
            _ = (Θ * c_up) * ‖y.1‖ := by ring
            _ ≤ (1 / 2) * ‖y.1‖ := by
                have hΘc : Θ * c_up ≤ 1 / 2 := by
                  have h1 : Θ * (2 * (c_up + 1)) ≤ 1 :=
                    (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (c_up + 1))).mp hΘ_half
                  have h2 : Θ * c_up ≤ Θ * (c_up + 1) :=
                    mul_le_mul_of_nonneg_left (by linarith) hΘ_pos.le
                  linarith
                exact mul_le_mul_of_nonneg_right hΘc (norm_nonneg _)
        have hdist_rK : dist (normalParamMap Ω (y.1, θ)) y.1 < r_K := by
          rw [normalParamMap_def, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
          calc |θ| * ‖normalVec Ω y.1‖
              ≤ Θ * (c_up * ‖y.1‖) :=
                mul_le_mul habs_θ.le hgrad_up (norm_nonneg _) hΘ_pos.le
            _ ≤ Θ * (c_up + 1) := by
                have : c_up * ‖y.1‖ ≤ c_up + 1 := by nlinarith
                exact mul_le_mul_of_nonneg_left this hΘ_pos.le
            _ < r_K := (lt_div_iff₀ (by linarith : (0 : ℝ) < c_up + 1)).mp hΘ_rK
        have hzD : normalParamMap Ω (y.1, θ) ∈ D :=
          hr_K_sub (Metric.mem_thickening_iff.mpr ⟨y.1, hyK, hdist_rK⟩)
        rw [indicator_of_mem hzD]
        set z := normalParamMap Ω (y.1, θ)
        have hz_diff : ‖z - y.1‖ ≤ (1 / 2) * ‖y.1‖ := by
          simpa [z, normalParamMap_def, norm_smul, Real.norm_eq_abs] using hstep_le
        have hz_lo : (1 / 2) * ‖y.1‖ ≤ ‖z‖ := by
          have := norm_sub_norm_le y.1 z
          rw [norm_sub_rev] at this
          linarith
        have hz_hi : ‖z‖ ≤ (3 / 2) * ‖y.1‖ := by
          have := norm_add_le y.1 (z - y.1)
          rw [add_sub_cancel] at this
          linarith
        have hz_pos : 0 < ‖z‖ := by linarith
        have hz_ico : ‖z‖ ∈ Ico (δ / 2) 2 := ⟨by linarith, by linarith⟩
        simp only [f, hz_ico, ↓reduceIte]
        have hμ_lo : C_μ⁻¹ ≤ normalJacobianFactor Ω y.1 θ :=
          (hμ_bounds Θ ⟨hΘ_pos, hΘ_lt2⟩ y.1 hyD θ hθ).1
        have hN_lo : c_low * ‖y.1‖ ^ q ≤ ‖normalVec Ω y.1‖ := hgrad_lower y.1 hyD
        have hyp_le : ‖y.1‖ ^ (-p) ≤ max (2 ^ p) (2 ^ (-p)) * ‖z‖ ^ (-p) := by
          by_cases hp0 : 0 ≤ p
          · have h1 : ‖z‖ ^ p ≤ (2 * ‖y.1‖) ^ p :=
              Real.rpow_le_rpow hz_pos.le (by linarith) hp0
            rw [Real.mul_rpow (by norm_num) hy_norm_pos.le] at h1
            have h2 : ‖y.1‖ ^ (-p) ≤ 2 ^ p * ‖z‖ ^ (-p) := by
              rw [Real.rpow_neg hy_norm_pos.le, Real.rpow_neg hz_pos.le,
                inv_le_comm₀ (Real.rpow_pos_of_pos hy_norm_pos p) (by positivity)]
              calc (2 ^ p * (‖z‖ ^ p)⁻¹)⁻¹ = (2 ^ p)⁻¹ * ‖z‖ ^ p := by rw [mul_inv, inv_inv]
                _ ≤ ‖y.1‖ ^ p := by
                    rw [inv_mul_le_iff₀ (by positivity)]
                    exact h1
            exact le_trans h2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
          · push Not at hp0
            have h1 : ‖y.1‖ ^ (-p) ≤ (2 * ‖z‖) ^ (-p) :=
              Real.rpow_le_rpow hy_norm_pos.le (by linarith) (by linarith)
            rw [Real.mul_rpow (by norm_num) hz_pos.le] at h1
            exact le_trans h1 (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        have hyq_le : ‖z‖ ^ q ≤ ((3 / 2 : ℝ) * ‖y.1‖) ^ q :=
          Real.rpow_le_rpow hz_pos.le hz_hi (by linarith)
        rw [Real.mul_rpow (by norm_num) hy_norm_pos.le] at hyq_le
        have hN_z : (c_low⁻¹ * (3 / 2 : ℝ) ^ q)⁻¹ * ‖z‖ ^ q ≤ ‖normalVec Ω y.1‖ := by
          rw [mul_inv, inv_inv]
          calc c_low * ((3 / 2 : ℝ) ^ q)⁻¹ * ‖z‖ ^ q
              ≤ c_low * ((3 / 2 : ℝ) ^ q)⁻¹ * ((3 / 2 : ℝ) ^ q * ‖y.1‖ ^ q) :=
                mul_le_mul_of_nonneg_left hyq_le (by positivity)
            _ = c_low * ‖y.1‖ ^ q := by
                rw [← mul_assoc, mul_assoc c_low, inv_mul_cancel₀ (by positivity), mul_one]
            _ ≤ ‖normalVec Ω y.1‖ := hN_lo
        have hprod_ge : ‖y.1‖ ^ (-p) ≤
            C_μ * (‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ *
              (C_pt * ‖z‖ ^ (-(p + q)))) := by
          have hz_split : ‖z‖ ^ (-(p + q)) = ‖z‖ ^ (-p) * ‖z‖ ^ (-q) := by
            rw [← Real.rpow_add hz_pos]; congr 1; ring
          rw [hz_split]
          have h1 : 1 ≤ C_μ * normalJacobianFactor Ω y.1 θ := by
            calc (1 : ℝ) = C_μ * C_μ⁻¹ := (mul_inv_cancel₀ (by linarith)).symm
              _ ≤ C_μ * normalJacobianFactor Ω y.1 θ :=
                mul_le_mul_of_nonneg_left hμ_lo (by linarith)
          have h2 : 1 ≤ ‖normalVec Ω y.1‖ * (c_low⁻¹ * (3 / 2 : ℝ) ^ q * ‖z‖ ^ (-q)) := by
            rw [Real.rpow_neg hz_pos.le]
            calc (1 : ℝ) = ((c_low⁻¹ * (3 / 2 : ℝ) ^ q)⁻¹ * ‖z‖ ^ q) *
                  (c_low⁻¹ * (3 / 2 : ℝ) ^ q * (‖z‖ ^ q)⁻¹) := by
                    field_simp
              _ ≤ ‖normalVec Ω y.1‖ * (c_low⁻¹ * (3 / 2 : ℝ) ^ q * (‖z‖ ^ q)⁻¹) :=
                  mul_le_mul_of_nonneg_right hN_z (by positivity)
          dsimp only [C_pt]
          calc ‖y.1‖ ^ (-p)
              ≤ max (2 ^ p) (2 ^ (-p)) * ‖z‖ ^ (-p) := hyp_le
            _ = (max (2 ^ p) (2 ^ (-p)) * ‖z‖ ^ (-p)) * 1 * 1 := by ring
            _ ≤ (max (2 ^ p) (2 ^ (-p)) * ‖z‖ ^ (-p)) *
                  (C_μ * normalJacobianFactor Ω y.1 θ) *
                  (‖normalVec Ω y.1‖ * (c_low⁻¹ * (3 / 2 : ℝ) ^ q * ‖z‖ ^ (-q))) := by
                gcongr
            _ = C_μ * (‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ *
                  (max (2 ^ p) (2 ^ (-p)) * (c_low⁻¹ * (3 / 2 : ℝ) ^ q) *
                    (‖z‖ ^ (-p) * ‖z‖ ^ (-q)))) := by ring
        have hC_pt_nn : 0 ≤ C_pt := by dsimp only [C_pt]; positivity
        have hμ_nn : 0 ≤ normalJacobianFactor Ω y.1 θ := le_trans (by positivity) hμ_lo
        rw [← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) hμ_nn),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ C_μ)]
        exact ENNReal.ofReal_le_ofReal hprod_ge
      have hvol_Ioo : volume (Ioo (-Θ) Θ) = ENNReal.ofReal (2 * Θ) := by
        rw [Real.volume_Ioo]
        congr 1; ring
      have hint_θ : ENNReal.ofReal (2 * Θ) * ENNReal.ofReal (‖y.1‖ ^ (-p)) ≤
          ENNReal.ofReal C_μ *
            ∫⁻ θ in Ioo (-Θ) Θ,
              D.indicator (fun z ↦
                ENNReal.ofReal (‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ) * f z)
                (normalParamMap Ω (y.1, θ)) ∂volume := by
        calc ENNReal.ofReal (2 * Θ) * ENNReal.ofReal (‖y.1‖ ^ (-p))
            = ∫⁻ _ in Ioo (-Θ) Θ, ENNReal.ofReal (‖y.1‖ ^ (-p)) ∂volume := by
              rw [setLIntegral_const, hvol_Ioo, mul_comm]
          _ ≤ ∫⁻ θ in Ioo (-Θ) Θ,
                ENNReal.ofReal C_μ *
                  D.indicator (fun z ↦
                    ENNReal.ofReal (‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ) * f z)
                    (normalParamMap Ω (y.1, θ)) ∂volume :=
              setLIntegral_mono' measurableSet_Ioo hinner_pt
          _ = ENNReal.ofReal C_μ *
                ∫⁻ θ in Ioo (-Θ) Θ,
                  D.indicator (fun z ↦
                    ENNReal.ofReal (‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ) * f z)
                    (normalParamMap Ω (y.1, θ)) ∂volume :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      have h2Θ_ne : ENNReal.ofReal (2 * Θ) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      rw [show C_μ / (2 * Θ) = (2 * Θ)⁻¹ * C_μ by ring,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by linarith), mul_assoc]
      calc ENNReal.ofReal (‖y.1‖ ^ (-p))
          = (ENNReal.ofReal (2 * Θ))⁻¹ *
              (ENNReal.ofReal (2 * Θ) * ENNReal.ofReal (‖y.1‖ ^ (-p))) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel h2Θ_ne ENNReal.ofReal_ne_top, one_mul]
        _ ≤ (ENNReal.ofReal (2 * Θ))⁻¹ *
              (ENNReal.ofReal C_μ *
                ∫⁻ θ in Ioo (-Θ) Θ,
                  D.indicator (fun z ↦
                    ENNReal.ofReal (‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ) * f z)
                    (normalParamMap Ω (y.1, θ)) ∂volume) :=
            mul_le_mul_of_nonneg_left hint_θ bot_le
    calc ∫⁻ y in S_sub, ENNReal.ofReal (‖y.1‖ ^ (-p))
          ∂euclideanHypersurfaceMeasure hD_open hΩ
        ≤ ∫⁻ y in S_sub,
            ENNReal.ofReal (C_μ / (2 * Θ)) *
              (∫⁻ θ in Ioo (-Θ) Θ,
                D.indicator (fun z ↦
                  ENNReal.ofReal (‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ) * f z)
                  (normalParamMap Ω (y.1, θ)) ∂volume)
            ∂euclideanHypersurfaceMeasure hD_open hΩ :=
          setLIntegral_mono' hS_meas hfiber_bound
      _ = ENNReal.ofReal (C_μ / (2 * Θ)) *
            ∫⁻ y in S_sub,
              (∫⁻ θ in Ioo (-Θ) Θ,
                D.indicator (fun z ↦
                  ENNReal.ofReal (‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ) * f z)
                  (normalParamMap Ω (y.1, θ)) ∂volume)
              ∂euclideanHypersurfaceMeasure hD_open hΩ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (C_μ / (2 * Θ)) *
            ∫⁻ y : regularZeroEuclidean D Ω,
              (∫⁻ θ in Ioo (-Θ) Θ,
                D.indicator (fun z ↦
                  ENNReal.ofReal (‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ) * f z)
                  (normalParamMap Ω (y.1, θ)) ∂volume)
              ∂euclideanHypersurfaceMeasure hD_open hΩ :=
          mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral S_sub _) bot_le
      _ = ENNReal.ofReal (C_μ / (2 * Θ)) * ∫⁻ x in tubularNeighborhood D Ω Θ, f x := by
          rw [← htub_eq]
      _ ≤ ENNReal.ofReal (C_μ / (2 * Θ)) * ∫⁻ x, f x :=
          mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral (tubularNeighborhood D Ω Θ) f) bot_le
      _ = ENNReal.ofReal (C_μ / (2 * Θ)) *
            ∫⁻ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ∈ Ico (δ / 2) 2},
              ENNReal.ofReal (C_pt * ‖x‖ ^ (-(p + q))) := by
          congr 1
          have hmeas_ico : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ∈ Ico (δ / 2) 2} :=
            measurableSet_Ico.preimage measurable_norm
          rw [← lintegral_indicator hmeas_ico]
          refine lintegral_congr fun x ↦ ?_
          by_cases hx : ‖x‖ ∈ Ico (δ / 2) 2
          · simp only [f, hx, ↓reduceIte]
            exact (indicator_of_mem (show x ∈ {x | ‖x‖ ∈ Ico (δ / 2) 2} from hx)
              (fun x ↦ ENNReal.ofReal (C_pt * ‖x‖ ^ (-(p + q))))).symm
          · simp only [f, hx, ↓reduceIte]
            exact (indicator_of_notMem (show x ∉ {x | ‖x‖ ∈ Ico (δ / 2) 2} from hx)
              (fun x ↦ ENNReal.ofReal (C_pt * ‖x‖ ^ (-(p + q))))).symm
      _ ≤ ENNReal.ofReal (C_μ / (2 * Θ)) *
            (ENNReal.ofReal C_pt *
              ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 \ Metric.ball 0 (δ / 2),
                ENNReal.ofReal (‖x‖ ^ (-(p + q)))) := by
          gcongr
          have hsub_ico : {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ∈ Ico (δ / 2) 2} ⊆
              Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 \ Metric.ball 0 (δ / 2) := by
            intro x hx
            rw [mem_sdiff, Metric.mem_ball, dist_zero_right]
            exact ⟨hx.2, by rw [Metric.mem_ball, dist_zero_right]; exact not_lt.mpr hx.1⟩
          calc ∫⁻ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ∈ Ico (δ / 2) 2},
                ENNReal.ofReal (C_pt * ‖x‖ ^ (-(p + q)))
              ≤ ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 \ Metric.ball 0 (δ / 2),
                  ENNReal.ofReal (C_pt * ‖x‖ ^ (-(p + q))) := lintegral_mono_set hsub_ico
            _ = ENNReal.ofReal C_pt *
                  ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 \ Metric.ball 0 (δ / 2),
                    ENNReal.ofReal (‖x‖ ^ (-(p + q))) := by
                simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ C_pt)]
                exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (C_μ / (2 * Θ)) *
            (ENNReal.ofReal C_pt * ENNReal.ofReal (C_rad * chiFactor (d : ℝ) (p + q) (δ / 2))) := by
          gcongr
          exact hrad_bound (δ / 2) ⟨by linarith, le_min (by linarith) (by linarith)⟩
      _ ≤ ENNReal.ofReal (C_tot * chiFactor (d : ℝ) (p + q) δ) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hchi_half : chiFactor (d : ℝ) (p + q) (δ / 2) ≤ 2 * chiFactor (d : ℝ) (p + q) δ := by
            by_cases heq : (d : ℝ) = p + q
            · rw [heq, chiFactor_self, chiFactor_self]
              have hlogr_neg : Real.log δ < 0 := Real.log_neg hδ_pos (by linarith)
              have hlog2_le : Real.log 2 ≤ |Real.log δ| := by
                rw [abs_of_neg hlogr_neg, ← Real.log_inv]
                exact Real.log_le_log (by norm_num)
                  ((le_inv_comm₀ (by norm_num) hδ_pos).mpr (by linarith))
              rw [abs_of_neg hlogr_neg] at hlog2_le
              have hlog_div : Real.log (δ / 2) = Real.log δ - Real.log 2 :=
                Real.log_div hδ_pos.ne' (by norm_num)
              rw [hlog_div, abs_of_neg (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]),
                abs_of_neg hlogr_neg]
              linarith
            · rw [chiFactor_of_ne heq, chiFactor_of_ne heq]; norm_num
          have hchi_ge : min 1 (Real.log 2) ≤ chiFactor (d : ℝ) (p + q) δ := by
            by_cases heq : (d : ℝ) = p + q
            · rw [heq, chiFactor_self]
              have hlogr_neg : Real.log δ < 0 := Real.log_neg hδ_pos (by linarith)
              have hlog2_le : Real.log 2 ≤ |Real.log δ| := by
                rw [abs_of_neg hlogr_neg, ← Real.log_inv]
                exact Real.log_le_log (by norm_num)
                  ((le_inv_comm₀ (by norm_num) hδ_pos).mpr (by linarith))
              exact le_trans (min_le_right _ _) hlog2_le
            · rw [chiFactor_of_ne heq]; exact min_le_left _ _
          have hchi_nonneg : 0 ≤ chiFactor (d : ℝ) (p + q) δ :=
            chiFactor_nonneg (d : ℝ) (p + q) δ
          dsimp only [C_tot]
          calc (C_μ / (2 * Θ)) * (C_pt * (C_rad * chiFactor (d : ℝ) (p + q) (δ / 2)))
              ≤ (C_μ / (2 * Θ)) * (C_pt * (C_rad * (2 * chiFactor (d : ℝ) (p + q) δ))) := by
                gcongr
            _ = (2 * (C_μ / (2 * Θ)) * C_pt * C_rad) * chiFactor (d : ℝ) (p + q) δ := by ring
            _ ≤ ((2 * (C_μ / (2 * Θ)) * C_pt * C_rad) + 1) * chiFactor (d : ℝ) (p + q) δ := by
                nlinarith

/-- **Lemma 2.3 (`\label{lemm_int_over_sigma}`, `\eqref{int_lemm_2}`)**: Inner radial ball integral
estimate over the regular zero hypersurface `\Sigma_0`: for `p < d - q` and `\delta \in (0, 1/2]`,
`\int_{\Sigma_0 \cap K \cap B_\delta} \|x_\xi\|^{-p}\,dm(\xi) \leq C_1 \delta^{d - q - p}`. -/
theorem lintegral_regularZeroEuclidean_inter_ball_le
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    (hD_unit : ∀ x ∈ D, ‖x‖ < 1) {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω)
    (hd : 1 ≤ d) {q c_low c_up : ℝ} (hq : 1 ≤ q) (hc_low : 0 < c_low) (hc_up : 0 < c_up)
    (hgrad_lower : ∀ x ∈ D, c_low * ‖x‖ ^ q ≤ ‖gradient Ω x‖)
    (hgrad_upper : ∀ x ∈ D, ‖gradient Ω x‖ ≤ c_up * ‖x‖)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_comp : IsCompact K) (hK_sub : K ⊆ D)
    {p : ℝ} (hp : p < (d : ℝ) - q) :
    let _ := euclideanHypersurfaceChartedSpace hD_open hΩ
    ∃ C₁ > 0, ∀ δ ∈ Ioc (0 : ℝ) (1 / 2),
      ∫⁻ y in {y : regularZeroEuclidean D Ω | y.1 ∈ K ∩ Metric.ball 0 δ},
        ENNReal.ofReal (‖y.1‖ ^ (-p)) ∂euclideanHypersurfaceMeasure hD_open hΩ ≤
        ENNReal.ofReal (C₁ * δ ^ ((d : ℝ) - q - p)) := by
  let _ := euclideanHypersurfaceChartedSpace hD_open hΩ
  let _ : MeasurableSpace (regularZeroEuclidean D Ω) := borel (regularZeroEuclidean D Ω)
  have _ : BorelSpace (regularZeroEuclidean D Ω) := ⟨rfl⟩
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · refine ⟨1, zero_lt_one, fun δ hδ ↦ ?_⟩
    have hemp : {y : regularZeroEuclidean D Ω | y.1 ∈ (∅ : Set _) ∩ Metric.ball 0 δ} = ∅ := by
      ext y; simp
    rw [hemp, setLIntegral_empty]
    exact bot_le
  · obtain ⟨r_K, hr_K_pos, hr_K_sub⟩ := hK_comp.exists_thickening_subset_open hD_open hK_sub
    obtain ⟨Θ₁, hΘ₁_mem, htub⟩ := tubular_lintegral_eq hD_open hD_bdd hΩ hd
    obtain ⟨Θ₂, hΘ₂_mem, C_μ, _, hμ_bounds⟩ := normalJacobianFactor_bounds hD_bdd hΩ
    let Θ : ℝ := (1 / 2) * min Θ₁ (min Θ₂ (min (1 / (2 * (c_up + 1))) (r_K / (c_up + 1))))
    have hΘ_pos : 0 < Θ := by
      have : 0 < min Θ₁ (min Θ₂ (min (1 / (2 * (c_up + 1))) (r_K / (c_up + 1)))) :=
        lt_min hΘ₁_mem.1 (lt_min hΘ₂_mem.1 (lt_min (by positivity) (by positivity)))
      dsimp only [Θ]; linarith
    have hΘ_lt1 : Θ < Θ₁ := by
      have hle : min Θ₁ (min Θ₂ (min (1 / (2 * (c_up + 1))) (r_K / (c_up + 1)))) ≤ Θ₁ :=
        min_le_left _ _
      dsimp only [Θ] at hΘ_pos ⊢; linarith
    have hΘ_lt2 : Θ < Θ₂ := by
      have hle : min Θ₁ (min Θ₂ (min (1 / (2 * (c_up + 1))) (r_K / (c_up + 1)))) ≤ Θ₂ :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      dsimp only [Θ] at hΘ_pos ⊢; linarith
    have hΘ_half : Θ ≤ 1 / (2 * (c_up + 1)) := by
      have hle : min Θ₁ (min Θ₂ (min (1 / (2 * (c_up + 1))) (r_K / (c_up + 1)))) ≤
          1 / (2 * (c_up + 1)) :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      dsimp only [Θ] at hΘ_pos ⊢; linarith
    have hΘ_rK : Θ < r_K / (c_up + 1) := by
      have hle : min Θ₁ (min Θ₂ (min (1 / (2 * (c_up + 1))) (r_K / (c_up + 1)))) ≤
          r_K / (c_up + 1) :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
      have h1 : Θ ≤ (1 / 2) * (r_K / (c_up + 1)) := by
        dsimp only [Θ]; exact mul_le_mul_of_nonneg_left hle (by norm_num)
      have h2 : 0 < r_K / (c_up + 1) := by positivity
      linarith
    obtain ⟨C_rad, hC_rad_pos, hrad_bound⟩ :=
      dyadic_inner_rpow_lintegral_le hd (α := p + q) (by linarith)
    let C_pt : ℝ := (max (2 ^ p) (2 ^ (-p))) * (c_low⁻¹ * (3 / 2 : ℝ) ^ q)
    let C_tot : ℝ := (C_μ / (2 * Θ)) * C_pt * C_rad * (3 / 2 : ℝ) ^ ((d : ℝ) - (p + q)) + 1
    refine ⟨C_tot, by positivity, fun δ hδ ↦ ?_⟩
    classical
    have hδ_pos : 0 < δ := hδ.1
    let f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦
      if x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((3 / 2) * δ) \ {0} then
        ENNReal.ofReal (C_pt * ‖x‖ ^ (-(p + q)))
      else 0
    have hf_meas : Measurable f :=
      Measurable.ite (measurableSet_ball.diff (measurableSet_singleton 0))
        (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_norm.pow_const _)))
        measurable_const
    have htub_eq := htub Θ ⟨hΘ_pos, hΘ_lt1⟩ f hf_meas
    let S_sub : Set (regularZeroEuclidean D Ω) :=
      {y : regularZeroEuclidean D Ω | y.1 ∈ K ∩ Metric.ball 0 δ}
    have hS_meas : MeasurableSet S_sub :=
      (hK_comp.isClosed.measurableSet.inter measurableSet_ball).preimage
        continuous_subtype_val.measurable
    have hfiber_bound : ∀ y ∈ S_sub,
        ENNReal.ofReal (‖y.1‖ ^ (-p)) ≤
          ENNReal.ofReal (C_μ / (2 * Θ)) *
            ∫⁻ θ in Ioo (-Θ) Θ,
              D.indicator (fun z ↦
                ENNReal.ofReal (‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ) * f z)
                (normalParamMap Ω (y.1, θ)) ∂volume := by
      intro y hyS
      obtain ⟨hyK, hy_ball⟩ := hyS
      rw [Metric.mem_ball, dist_zero_right] at hy_ball
      have hyD : y.1 ∈ D := hK_sub hyK
      have hy_ne : y.1 ≠ 0 := by
        intro hy0
        have hN0 := (mem_regularZeroEuclidean.mp y.2).2.2
        have hup0 := hgrad_upper y.1 hyD
        rw [hy0, norm_zero, mul_zero, norm_le_zero_iff] at hup0
        rw [hy0] at hN0
        exact hN0 hup0
      have hy_norm_pos : 0 < ‖y.1‖ := norm_pos_iff.mpr hy_ne
      have hinner_pt : ∀ θ ∈ Ioo (-Θ) Θ,
          ENNReal.ofReal (‖y.1‖ ^ (-p)) ≤
            ENNReal.ofReal (C_μ) *
              D.indicator (fun z ↦
                ENNReal.ofReal (‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ) * f z)
                (normalParamMap Ω (y.1, θ)) := by
        intro θ hθ
        have habs_θ : |θ| < Θ := abs_lt.mpr hθ
        have hgrad_up : ‖normalVec Ω y.1‖ ≤ c_up * ‖y.1‖ := hgrad_upper y.1 hyD
        have hstep_le : |θ| * ‖normalVec Ω y.1‖ ≤ (1 / 2) * ‖y.1‖ := by
          calc |θ| * ‖normalVec Ω y.1‖
              ≤ Θ * (c_up * ‖y.1‖) :=
                mul_le_mul habs_θ.le hgrad_up (norm_nonneg _) hΘ_pos.le
            _ = (Θ * c_up) * ‖y.1‖ := by ring
            _ ≤ (1 / 2) * ‖y.1‖ := by
                have hΘc : Θ * c_up ≤ 1 / 2 := by
                  have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (c_up + 1))).mp hΘ_half
                  nlinarith
                exact mul_le_mul_of_nonneg_right hΘc (norm_nonneg _)
        have hdist_rK : dist (normalParamMap Ω (y.1, θ)) y.1 < r_K := by
          rw [normalParamMap_def, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
          calc |θ| * ‖normalVec Ω y.1‖
              ≤ Θ * (c_up * ‖y.1‖) :=
                mul_le_mul habs_θ.le hgrad_up (norm_nonneg _) hΘ_pos.le
            _ ≤ Θ * (c_up + 1) := by
                have : c_up * ‖y.1‖ ≤ c_up + 1 := by nlinarith [hD_unit y.1 hyD]
                exact mul_le_mul_of_nonneg_left this hΘ_pos.le
            _ < r_K := (lt_div_iff₀ (by linarith : (0 : ℝ) < c_up + 1)).mp hΘ_rK
        have hzD : normalParamMap Ω (y.1, θ) ∈ D :=
          hr_K_sub (Metric.mem_thickening_iff.mpr ⟨y.1, hyK, hdist_rK⟩)
        rw [indicator_of_mem hzD]
        set z := normalParamMap Ω (y.1, θ)
        have hz_diff : ‖z - y.1‖ ≤ (1 / 2) * ‖y.1‖ := by
          simpa [z, normalParamMap_def, norm_smul, Real.norm_eq_abs] using hstep_le
        have hz_lo : (1 / 2) * ‖y.1‖ ≤ ‖z‖ := by
          have := norm_sub_norm_le y.1 z
          rw [norm_sub_rev] at this
          linarith
        have hz_hi : ‖z‖ ≤ (3 / 2) * ‖y.1‖ := by
          have := norm_add_le y.1 (z - y.1)
          rw [add_sub_cancel] at this
          linarith
        have hz_pos : 0 < ‖z‖ := by linarith
        have hz_mem : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((3 / 2) * δ) \ {0} := by
          rw [mem_sdiff, mem_singleton_iff, Metric.mem_ball, dist_zero_right]
          exact ⟨by linarith, norm_pos_iff.mp hz_pos⟩
        simp only [f, hz_mem, ↓reduceIte]
        have hμ_lo : C_μ⁻¹ ≤ normalJacobianFactor Ω y.1 θ :=
          (hμ_bounds Θ ⟨hΘ_pos, hΘ_lt2⟩ y.1 hyD θ hθ).1
        have hN_lo : c_low * ‖y.1‖ ^ q ≤ ‖normalVec Ω y.1‖ := hgrad_lower y.1 hyD
        have hyp_le : ‖y.1‖ ^ (-p) ≤ max (2 ^ p) (2 ^ (-p)) * ‖z‖ ^ (-p) := by
          by_cases hp0 : 0 ≤ p
          · have h1 : ‖z‖ ^ p ≤ (2 * ‖y.1‖) ^ p :=
              Real.rpow_le_rpow hz_pos.le (by linarith) hp0
            rw [Real.mul_rpow (by norm_num) hy_norm_pos.le] at h1
            have h2 : ‖y.1‖ ^ (-p) ≤ 2 ^ p * ‖z‖ ^ (-p) := by
              rw [Real.rpow_neg hy_norm_pos.le, Real.rpow_neg hz_pos.le,
                inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hy_norm_pos p),
                show 2 ^ p * (‖z‖ ^ p)⁻¹ * ‖y.1‖ ^ p = (2 ^ p * ‖y.1‖ ^ p) * (‖z‖ ^ p)⁻¹ by ring,
                le_mul_inv_iff₀ (Real.rpow_pos_of_pos hz_pos p), one_mul]
              exact h1
            exact le_trans h2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
          · push Not at hp0
            have h1 : ‖y.1‖ ^ (-p) ≤ (2 * ‖z‖) ^ (-p) :=
              Real.rpow_le_rpow hy_norm_pos.le (by linarith) (by linarith)
            rw [Real.mul_rpow (by norm_num) hz_pos.le] at h1
            exact le_trans h1 (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        have hyq_le : ‖z‖ ^ q ≤ ((3 / 2 : ℝ) * ‖y.1‖) ^ q :=
          Real.rpow_le_rpow hz_pos.le hz_hi (by linarith)
        rw [Real.mul_rpow (by norm_num) hy_norm_pos.le] at hyq_le
        have hN_z : (c_low⁻¹ * (3 / 2 : ℝ) ^ q)⁻¹ * ‖z‖ ^ q ≤ ‖normalVec Ω y.1‖ := by
          rw [mul_inv, inv_inv]
          calc c_low * ((3 / 2 : ℝ) ^ q)⁻¹ * ‖z‖ ^ q
              ≤ c_low * ((3 / 2 : ℝ) ^ q)⁻¹ * ((3 / 2 : ℝ) ^ q * ‖y.1‖ ^ q) :=
                mul_le_mul_of_nonneg_left hyq_le (by positivity)
            _ = c_low * ‖y.1‖ ^ q := by
                rw [← mul_assoc, mul_assoc c_low, inv_mul_cancel₀ (by positivity), mul_one]
            _ ≤ ‖normalVec Ω y.1‖ := hN_lo
        have hprod_ge : ‖y.1‖ ^ (-p) ≤
            C_μ * (‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ *
              (C_pt * ‖z‖ ^ (-(p + q)))) := by
          have hz_split : ‖z‖ ^ (-(p + q)) = ‖z‖ ^ (-p) * ‖z‖ ^ (-q) := by
            rw [← Real.rpow_add hz_pos]; congr 1; ring
          rw [hz_split]
          have h1 : 1 ≤ C_μ * normalJacobianFactor Ω y.1 θ := by
            calc (1 : ℝ) = C_μ * C_μ⁻¹ := (mul_inv_cancel₀ (by linarith)).symm
              _ ≤ C_μ * normalJacobianFactor Ω y.1 θ :=
                mul_le_mul_of_nonneg_left hμ_lo (by linarith)
          have h2 : 1 ≤ ‖normalVec Ω y.1‖ * (c_low⁻¹ * (3 / 2 : ℝ) ^ q * ‖z‖ ^ (-q)) := by
            rw [Real.rpow_neg hz_pos.le]
            calc (1 : ℝ) = ((c_low⁻¹ * (3 / 2 : ℝ) ^ q)⁻¹ * ‖z‖ ^ q) *
                  (c_low⁻¹ * (3 / 2 : ℝ) ^ q * (‖z‖ ^ q)⁻¹) := by
                    field_simp
              _ ≤ ‖normalVec Ω y.1‖ * (c_low⁻¹ * (3 / 2 : ℝ) ^ q * (‖z‖ ^ q)⁻¹) :=
                  mul_le_mul_of_nonneg_right hN_z (by positivity)
          dsimp only [C_pt]
          calc ‖y.1‖ ^ (-p)
              ≤ max (2 ^ p) (2 ^ (-p)) * ‖z‖ ^ (-p) := hyp_le
            _ = (max (2 ^ p) (2 ^ (-p)) * ‖z‖ ^ (-p)) * 1 * 1 := by ring
            _ ≤ (max (2 ^ p) (2 ^ (-p)) * ‖z‖ ^ (-p)) *
                  (C_μ * normalJacobianFactor Ω y.1 θ) *
                  (‖normalVec Ω y.1‖ * (c_low⁻¹ * (3 / 2 : ℝ) ^ q * ‖z‖ ^ (-q))) := by
                gcongr
            _ = C_μ * (‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ *
                  (max (2 ^ p) (2 ^ (-p)) * (c_low⁻¹ * (3 / 2 : ℝ) ^ q) *
                    (‖z‖ ^ (-p) * ‖z‖ ^ (-q)))) := by ring
        have hC_μ_nn : 0 ≤ C_μ := by linarith
        have hfac_nn : 0 ≤ ‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ :=
          mul_nonneg (norm_nonneg _) (le_trans (by positivity) hμ_lo)
        calc ENNReal.ofReal (‖y.1‖ ^ (-p))
            ≤ ENNReal.ofReal (C_μ * (‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ *
                (C_pt * ‖z‖ ^ (-(p + q))))) := ENNReal.ofReal_le_ofReal hprod_ge
          _ = ENNReal.ofReal C_μ *
                (ENNReal.ofReal (‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ) *
                  ENNReal.ofReal (C_pt * ‖z‖ ^ (-(p + q)))) := by
              rw [ENNReal.ofReal_mul hC_μ_nn, ENNReal.ofReal_mul hfac_nn]
      have hvol_Ioo : volume (Ioo (-Θ) Θ) = ENNReal.ofReal (2 * Θ) := by
        rw [Real.volume_Ioo]; congr 1; ring
      have hint_θ : ENNReal.ofReal (2 * Θ) * ENNReal.ofReal (‖y.1‖ ^ (-p)) ≤
          ENNReal.ofReal C_μ *
            ∫⁻ θ in Ioo (-Θ) Θ,
              D.indicator (fun z ↦
                ENNReal.ofReal (‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ) * f z)
                (normalParamMap Ω (y.1, θ)) ∂volume := by
        calc ENNReal.ofReal (2 * Θ) * ENNReal.ofReal (‖y.1‖ ^ (-p))
            = ∫⁻ _ in Ioo (-Θ) Θ, ENNReal.ofReal (‖y.1‖ ^ (-p)) ∂volume := by
              rw [setLIntegral_const, hvol_Ioo, mul_comm]
          _ ≤ ∫⁻ θ in Ioo (-Θ) Θ,
                ENNReal.ofReal C_μ *
                  D.indicator (fun z ↦
                    ENNReal.ofReal (‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ) * f z)
                    (normalParamMap Ω (y.1, θ)) ∂volume :=
              setLIntegral_mono' measurableSet_Ioo hinner_pt
          _ = ENNReal.ofReal C_μ *
                ∫⁻ θ in Ioo (-Θ) Θ,
                  D.indicator (fun z ↦
                    ENNReal.ofReal (‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ) * f z)
                    (normalParamMap Ω (y.1, θ)) ∂volume :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      have h2Θ_pos : 0 < 2 * Θ := mul_pos two_pos hΘ_pos
      calc ENNReal.ofReal (‖y.1‖ ^ (-p))
          = ENNReal.ofReal ((2 * Θ)⁻¹ * (2 * Θ)) * ENNReal.ofReal (‖y.1‖ ^ (-p)) := by
            rw [inv_mul_cancel₀ h2Θ_pos.ne', ENNReal.ofReal_one, one_mul]
        _ = ENNReal.ofReal (2 * Θ)⁻¹ *
              (ENNReal.ofReal (2 * Θ) * ENNReal.ofReal (‖y.1‖ ^ (-p))) := by
            rw [ENNReal.ofReal_mul (inv_nonneg.mpr h2Θ_pos.le), mul_assoc]
        _ ≤ ENNReal.ofReal (2 * Θ)⁻¹ *
              (ENNReal.ofReal C_μ *
                ∫⁻ θ in Ioo (-Θ) Θ,
                  D.indicator (fun z ↦
                    ENNReal.ofReal (‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ) * f z)
                    (normalParamMap Ω (y.1, θ)) ∂volume) :=
            mul_le_mul_of_nonneg_left hint_θ bot_le
        _ = ENNReal.ofReal (C_μ / (2 * Θ)) *
              ∫⁻ θ in Ioo (-Θ) Θ,
                D.indicator (fun z ↦
                  ENNReal.ofReal (‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ) * f z)
                  (normalParamMap Ω (y.1, θ)) ∂volume := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr h2Θ_pos.le),
              show (2 * Θ)⁻¹ * C_μ = C_μ / (2 * Θ) by ring]
    calc ∫⁻ y in S_sub, ENNReal.ofReal (‖y.1‖ ^ (-p))
          ∂euclideanHypersurfaceMeasure hD_open hΩ
        ≤ ∫⁻ y in S_sub,
            ENNReal.ofReal (C_μ / (2 * Θ)) *
              (∫⁻ θ in Ioo (-Θ) Θ,
                D.indicator (fun z ↦
                  ENNReal.ofReal (‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ) * f z)
                  (normalParamMap Ω (y.1, θ)) ∂volume)
            ∂euclideanHypersurfaceMeasure hD_open hΩ :=
          setLIntegral_mono' hS_meas hfiber_bound
      _ = ENNReal.ofReal (C_μ / (2 * Θ)) *
            ∫⁻ y in S_sub,
              (∫⁻ θ in Ioo (-Θ) Θ,
                D.indicator (fun z ↦
                  ENNReal.ofReal (‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ) * f z)
                  (normalParamMap Ω (y.1, θ)) ∂volume)
              ∂euclideanHypersurfaceMeasure hD_open hΩ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (C_μ / (2 * Θ)) *
            ∫⁻ y : regularZeroEuclidean D Ω,
              (∫⁻ θ in Ioo (-Θ) Θ,
                D.indicator (fun z ↦
                  ENNReal.ofReal (‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ) * f z)
                  (normalParamMap Ω (y.1, θ)) ∂volume)
              ∂euclideanHypersurfaceMeasure hD_open hΩ :=
          mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) bot_le
      _ = ENNReal.ofReal (C_μ / (2 * Θ)) * ∫⁻ x in tubularNeighborhood D Ω Θ, f x := by
          rw [← htub_eq]
      _ ≤ ENNReal.ofReal (C_μ / (2 * Θ)) * ∫⁻ x, f x :=
          mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) bot_le
      _ = ENNReal.ofReal (C_μ / (2 * Θ)) *
            (ENNReal.ofReal C_pt *
              ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((3 / 2) * δ) \ {0},
                ENNReal.ofReal (‖x‖ ^ (-(p + q)))) := by
          congr 1
          have hmeas_b : MeasurableSet
              (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((3 / 2) * δ) \ {0}) :=
            measurableSet_ball.diff (measurableSet_singleton 0)
          have hC_pt_nn : 0 ≤ C_pt := by dsimp only [C_pt]; positivity
          rw [← lintegral_indicator hmeas_b, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun x ↦ ?_
          dsimp only [f]
          by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((3 / 2) * δ) \ {0}
          · simp [hx, ENNReal.ofReal_mul hC_pt_nn]
          · simp [hx]
      _ ≤ ENNReal.ofReal (C_μ / (2 * Θ)) *
            (ENNReal.ofReal C_pt *
              ENNReal.ofReal (C_rad * ((3 / 2) * δ) ^ ((d : ℝ) - (p + q)))) := by
          gcongr
          exact hrad_bound ((3 / 2) * δ) (by positivity)
      _ ≤ ENNReal.ofReal (C_tot * δ ^ ((d : ℝ) - q - p)) := by
          have hC_pt_nn : 0 ≤ C_pt := by dsimp only [C_pt]; positivity
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hexp : (d : ℝ) - (p + q) = (d : ℝ) - q - p := by ring
          rw [Real.mul_rpow (by norm_num) hδ_pos.le]
          dsimp only [C_tot]
          simp_rw [hexp]
          calc (C_μ / (2 * Θ)) *
                  (C_pt * (C_rad * ((3 / 2 : ℝ) ^ ((d : ℝ) - q - p) * δ ^ ((d : ℝ) - q - p))))
              = ((C_μ / (2 * Θ)) * C_pt * C_rad * (3 / 2 : ℝ) ^ ((d : ℝ) - q - p)) *
                  δ ^ ((d : ℝ) - q - p) := by ring
            _ ≤ ((C_μ / (2 * Θ)) * C_pt * C_rad * (3 / 2 : ℝ) ^ ((d : ℝ) - q - p) + 1) *
                  δ ^ ((d : ℝ) - q - p) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end HypersurfaceRadialBounds

end Papers.arxiv_2509_21604
