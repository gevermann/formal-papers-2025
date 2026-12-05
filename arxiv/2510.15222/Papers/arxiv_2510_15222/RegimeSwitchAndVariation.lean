module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Nixon Raj, "Stress-Aware Learning
   under KL Drift via Trust-Decayed Mirror Descent", arXiv:2510.15222 (v1),
   https://arxiv.org/abs/2510.15222v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_2510_15222.MirrorDescentAndDuality
public import Papers.arxiv_2510_15222.RobustnessHierarchy

import PaperLib.InformationTheory.Entropy.DistributedTesting.IProjection
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian

/-!
# Regime-Switch Dynamics, Disbelief Tails, and KL-Variation Incomparability

Formalizes Sections 4 and 6 and Appendices D and I of `arXiv:2510.15222v1`:
- Two-expert log-odds `twoExpertLogOdds` and recurrence `tdmdStep_two_expert_log_odds`.
- Brittleness of stress-free EG (`λ_t ≡ 0`) (`eg_brittleness_lower_bound`, Prop. 1).
- Disbelief-tail truncation and constant per-switch regret under stress-triggered TD-MD
  (`tdmd_cuts_disbelief_tails`, Thm. 4; `tdmd_per_switch_const_regret`,
  Lemma I), plus pre-switch log-odds counterexample
  `tdmd_tails_preswitch_counterexample`.
- Counterexample to Corollary 1 (`\label{cor:fi-lower}`, Section 4 & App. I):
  `tdmd_single_switch_any_eta_regret_lb` and `cor_fi_lower_counterexample`.
- Gaussian KL path-length dominance over `ℓ₁` comparator variation
  (`gaussian_klPathLength_dominates_variation`,
  `gaussian_klPathLength_dominates_variation_of_stronglyConvex`, Lemma 3)
  and bidirectional separation (`exists_klPathLength_large_variation_zero`,
  `exists_klPathLength_zero_variation_large`).

## Main declarations

- `Papers.arxiv_2510_15222.twoExpertLogOdds`, `Papers.arxiv_2510_15222.twoExpertLogOdds_def`,
  `Papers.arxiv_2510_15222.tdmdStep_two_expert_log_odds`,
  `Papers.arxiv_2510_15222.twoExpertLinearRegret`: two-expert log-odds and linear regret.
- `Papers.arxiv_2510_15222.eg_brittleness_lower_bound`: `Ω(K)` brittleness
  (`\label{prop:brittleness}`, Prop. 1).
- `Papers.arxiv_2510_15222.tdmd_cuts_disbelief_tails`,
  `Papers.arxiv_2510_15222.tdmd_per_switch_const_regret`,
  `Papers.arxiv_2510_15222.tdmd_tails_preswitch_counterexample`: `O(1)` per-switch bound
  (Thm. 4, Lemma I) and necessity of the pre-switch log-odds bound.
- `Papers.arxiv_2510_15222.tdmdSimplexLearner`,
  `Papers.arxiv_2510_15222.tdmdSimplexLearner_apply`: canonical TD-MD simplex learner.
- `Papers.arxiv_2510_15222.tdmd_single_switch_any_eta_regret_lb`,
  `Papers.arxiv_2510_15222.cor_fi_lower_counterexample`: counterexample to
  `\label{cor:fi-lower}` (Cor. 1).
- `Papers.arxiv_2510_15222.simplexComparatorVariation`,
  `Papers.arxiv_2510_15222.gaussian_klPathLength_dominates_variation`,
  `Papers.arxiv_2510_15222.gaussian_klPathLength_dominates_variation_of_stronglyConvex`,
  `Papers.arxiv_2510_15222.exists_klPathLength_large_variation_zero`,
  `Papers.arxiv_2510_15222.exists_klPathLength_zero_variation_large`:
  KL path-length vs. comparator variation (Lemma 3).

## Source correspondence

- `\label{cor:fi-lower}` (Cor. 1): Sec. 4 (`main.tex:278-285`) and App. I (`main.tex:1148-1166`).
- `\label{prop:brittleness}` (Prop. 1), `\label{thm:tails}` (Thm. 4),
  `\label{lem:variation}` (Lemma 3): Sec. 6.
- `\label{app:variation}`: Appendix D (`main.tex:1018-1037`).
- `\label{lem:per-switch-const}` (Lemma I): Appendix I (`main.tex:1153-1160`).

## Formalization Notes

- **Pre-switch log-odds bound**:
  `tdmd_tails_preswitch_counterexample` proves that without the pre-switch log-odds bound `L₀`
  and threshold `L₀ ≤ η (1 + 2 λ)`, running `τ` steps on `![0, 1]` builds log-odds `-τ η`,
  causing arbitrary post-switch regret `> C` even with active stress `σ = ![1, -1]` and `λ ≥ 0`.
- **Counterexample to Corollary 1 (`\label{cor:fi-lower}`, `main.tex:278-285`, App. I
  `main.tex:1148-1166`, `arXiv:2510.15222v1`)**: The source corollary claims `FI_α(TD-MD, T) ≥ c √T`
  via `\label{thm:tdmd-regret}` and Lemma I. Under the paper's setup (`σ ≡ 0` satisfies
  `‖σ_t‖_* ≤ B`), TD-MD reduces to stress-free EG for every `η ≥ 0` and (fixed or adaptive)
  `lam`. On a single switch `Bernoulli(1/4) → Bernoulli(3/4)` at `t = m` (`T = 2m`, `S_T ≤ 1`),
  `tdmd_single_switch_any_eta_regret_lb` proves
  `Optimization.dynamicRegret ... (2 * m) ≥ m s / 4 = Ω(T)` for all `η ≥ 0` and `lam`. Hence
  `cor_fi_lower_counterexample` proves
  `fragilityIndex ell Set.univ (...) α T ≤ ENNReal.ofReal 1 < ENNReal.ofReal (c * √T)` for every
  `η ≥ 0` and `lam` (note `FI` can be `> 0` for `η = √(log 2 / T)` and large `α` at tiny drift
  `S_T ≤ 1 / (2 T^2 + 1)`, so the falsity of `\label{cor:fi-lower}` is the `O(1)` upper bound
  `< ENNReal.ofReal (c * √T)`).
- **Gaussian KL path-length constant and bidirectional separation (`\label{lem:variation}`,
  `main.tex:1028, 1032`, `arXiv:2510.15222v1`)**: Substituting
  `ε_t = (1/2) ‖μ_t - μ_{t-1}‖_{Σ⁻¹}^2` into `S_T = ∑ √(ε_t / 2)` gives factor `1/2` (rather
  than `1/√2`), yielding exact constant `2 C` in `gaussian_klPathLength_dominates_variation` and
  `2 * ((d : ℝ)^2 * L / μ_sc)` in `gaussian_klPathLength_dominates_variation_of_stronglyConvex`.
  For bidirectional separation, `exists_klPathLength_large_variation_zero` constructs a coupled
  bounded `[0, 1]` measurable `ell` and `f_t(x) = expectedLoss ell (D_t) x = fRaw_t(x)` with
  `simplexComparatorVariation xStar T = 0` and `M ≤ klDriftPathLength D T`, while
  `exists_klPathLength_zero_variation_large` uses stationary `D_t ≡ D_0` and alternating linear
  losses `(f, fRaw)` where `f t x = fRaw t x.weights` satisfies
  `IsConvexLipschitzLoss Set.univ 1 fRaw`, `1`-`ℓ₁`-Lipschitzness, and unique alternating
  minimizers, achieving `klDriftPathLength D T = 0` and `M ≤ simplexComparatorVariation xStar T`.
-/

public section

open Convexity Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2510_15222

/-! ### Section 6.1 & Appendix I: Two-expert log-odds, EG brittleness, and disbelief tails -/

/-- Log-odds `log (x_1 / x_0)` of expert `1` versus expert `0` on `StdSimplex ℝ (Fin 2)`. -/
@[expose] noncomputable def twoExpertLogOdds (x : StdSimplex ℝ (Fin 2)) : ℝ :=
  Real.log (x.weights 1 / x.weights 0)

theorem twoExpertLogOdds_def (x : StdSimplex ℝ (Fin 2)) :
    twoExpertLogOdds x = Real.log (x.weights 1 / x.weights 0) := rfl

/-- Exact one-step log-odds recurrence for `tdmdStep` on `StdSimplex ℝ (Fin 2)`:
`log(x'_{1} / x'_{0}) = log(x_{1} / x_{0}) + η ((g_0 - g_1) + λ (σ_0 - σ_1))`. -/
theorem tdmdStep_two_expert_log_odds {x : StdSimplex ℝ (Fin 2)}
    (hx : ∀ i : Fin 2, 0 < x.weights i) (g σ : Fin 2 → ℝ) (η lam : ℝ) :
    twoExpertLogOdds (tdmdStep x g σ η lam) =
      twoExpertLogOdds x + η * ((g 0 - g 1) + lam * (σ 0 - σ 1)) := by
  have hZ : 0 < tdmdPartition x g σ η lam := tdmdPartition_pos x g σ η lam
  have hx0 : 0 < x.weights 0 := hx 0
  have hx1 : 0 < x.weights 1 := hx 1
  have hratio :
      (tdmdStep x g σ η lam).weights 1 / (tdmdStep x g σ η lam).weights 0 =
        (x.weights 1 / x.weights 0) * Real.exp (η * ((g 0 - g 1) + lam * (σ 0 - σ 1))) := by
    rw [tdmdStep_weights_apply, tdmdStep_weights_apply]
    have hexp : Real.exp (-η * (g 1 + lam * σ 1)) / Real.exp (-η * (g 0 + lam * σ 0)) =
        Real.exp (η * ((g 0 - g 1) + lam * (σ 0 - σ 1))) := by
      rw [← Real.exp_sub]; congr 1; ring
    calc (x.weights 1 * Real.exp (-η * (g 1 + lam * σ 1)) / tdmdPartition x g σ η lam) /
          (x.weights 0 * Real.exp (-η * (g 0 + lam * σ 0)) / tdmdPartition x g σ η lam)
        = (x.weights 1 / x.weights 0) *
            (Real.exp (-η * (g 1 + lam * σ 1)) / Real.exp (-η * (g 0 + lam * σ 0))) := by
            field_simp [hZ.ne', hx0.ne']
      _ = (x.weights 1 / x.weights 0) * Real.exp (η * ((g 0 - g 1) + lam * (σ 0 - σ 1))) := by
            rw [hexp]
  rw [twoExpertLogOdds_def, twoExpertLogOdds_def, hratio,
    Real.log_mul (div_pos hx1 hx0).ne' (Real.exp_pos _).ne', Real.log_exp]

private lemma weight_one_of_twoExpertLogOdds {x : StdSimplex ℝ (Fin 2)}
    (hx : ∀ i : Fin 2, 0 < x.weights i) :
    x.weights 1 =
      Real.exp (twoExpertLogOdds x) / (1 + Real.exp (twoExpertLogOdds x)) := by
  have hx0 : 0 < x.weights 0 := hx 0
  have hsum := x.total_fin_two
  rw [twoExpertLogOdds_def, Real.exp_log (div_pos (hx 1) hx0)]
  have hden : 1 + x.weights 1 / x.weights 0 = 1 / x.weights 0 := by field_simp [hx0.ne']; linarith
  rw [hden]; field_simp [hx0.ne']

private lemma weight_zero_of_twoExpertLogOdds {x : StdSimplex ℝ (Fin 2)}
    (hx : ∀ i : Fin 2, 0 < x.weights i) :
    x.weights 0 = 1 / (1 + Real.exp (twoExpertLogOdds x)) := by
  have hsum := x.total_fin_two
  rw [weight_one_of_twoExpertLogOdds hx] at hsum
  have hpos : 0 < 1 + Real.exp (twoExpertLogOdds x) := by positivity
  have h0 : x.weights 0 =
      1 - Real.exp (twoExpertLogOdds x) / (1 + Real.exp (twoExpertLogOdds x)) := by linarith
  rw [h0]; field_simp [hpos.ne']; ring

private lemma weight_one_ge_half_of_logOdds_nonneg {x : StdSimplex ℝ (Fin 2)}
    (hx : ∀ i : Fin 2, 0 < x.weights i) (hL : 0 ≤ twoExpertLogOdds x) :
    (1 / 2 : ℝ) ≤ x.weights 1 := by
  rw [weight_one_of_twoExpertLogOdds hx]
  have hexp : 1 ≤ Real.exp (twoExpertLogOdds x) := Real.one_le_exp hL
  have hden : 0 < 1 + Real.exp (twoExpertLogOdds x) := by positivity
  rw [div_le_div_iff₀ (by norm_num) hden]; linarith

private lemma weight_zero_ge_half_of_logOdds_nonpos {x : StdSimplex ℝ (Fin 2)}
    (hx : ∀ i : Fin 2, 0 < x.weights i) (hL : twoExpertLogOdds x ≤ 0) :
    (1 / 2 : ℝ) ≤ x.weights 0 := by
  rw [weight_zero_of_twoExpertLogOdds hx]
  have hexp : Real.exp (twoExpertLogOdds x) ≤ 1 := Real.exp_le_one_iff.mpr hL
  have hden : 0 < 1 + Real.exp (twoExpertLogOdds x) := by positivity
  rw [div_le_div_iff₀ (by norm_num) hden]; linarith

private lemma weight_one_le_exp_logOdds {x : StdSimplex ℝ (Fin 2)}
    (hx : ∀ i : Fin 2, 0 < x.weights i) :
    x.weights 1 ≤ Real.exp (twoExpertLogOdds x) := by
  rw [weight_one_of_twoExpertLogOdds hx]
  exact div_le_self (Real.exp_pos _).le (by linarith [Real.exp_pos (twoExpertLogOdds x)])

private lemma weight_zero_le_exp_neg_logOdds {x : StdSimplex ℝ (Fin 2)}
    (hx : ∀ i : Fin 2, 0 < x.weights i) :
    x.weights 0 ≤ Real.exp (-twoExpertLogOdds x) := by
  rw [weight_zero_of_twoExpertLogOdds hx, Real.exp_neg, one_div]
  exact inv_anti₀ (Real.exp_pos _) (by linarith [Real.exp_pos (twoExpertLogOdds x)])

/-- One-step regret under linear loss `r : Fin 2 → ℝ` (`⟨r, x⟩ - ⟨r, xStar⟩`). -/
@[expose] noncomputable def twoExpertLinearRegret (r : Fin 2 → ℝ)
    (x xStar : StdSimplex ℝ (Fin 2)) : ℝ :=
  (∑ i : Fin 2, r i * x.weights i) - (∑ i : Fin 2, r i * xStar.weights i)

private lemma twoExpertLinearRegret_zero {x : StdSimplex ℝ (Fin 2)} :
    twoExpertLinearRegret ![0, 1] x (StdSimplex.single 0) = x.weights 1 := by
  simp [twoExpertLinearRegret, Fin.sum_univ_two]

private lemma twoExpertLinearRegret_one {x : StdSimplex ℝ (Fin 2)} :
    twoExpertLinearRegret ![1, 0] x (StdSimplex.single 1) = x.weights 0 := by
  simp [twoExpertLinearRegret, Fin.sum_univ_two]

/-- Proposition 1: on a two-expert sequence with `K` regime switches
at `τ_k = (k + 1) * L` (`(K + 1) * L ≤ T`, block length `L ≥ 1`) where losses alternate between
`![1, 0]` on even blocks and `![0, 1]` on odd blocks, standard exponentiated gradient
(`λ_t ≡ 0`, constant `η > 0`) started from `uniformSimplex 2` incurs total dynamic regret
`≥ (1 / 2) * K` (`Ω(K)`). -/
theorem eg_brittleness_lower_bound {T K L : ℕ} (hL : 1 ≤ L) (hT : (K + 1) * L ≤ T)
    (r : ℕ → Fin 2 → ℝ) (xStar : ℕ → StdSimplex ℝ (Fin 2))
    (hr : ∀ t, r t = if Even (t / L) then ![1, 0] else ![0, 1])
    (hxStar : ∀ t, xStar t = if Even (t / L) then StdSimplex.single 1 else StdSimplex.single 0)
    {η : ℝ} (hη : 0 < η) :
    (1 / 2 : ℝ) * (K : ℝ) ≤
      Optimization.dynamicRegret (fun t x ↦ ∑ i : Fin 2, r t i * x.weights i)
        (tdmdTrajectory (uniformSimplex 2) r (fun _ _ ↦ 0) (fun _ ↦ η) (fun _ ↦ 0))
        xStar T := by
  let x := tdmdTrajectory (uniformSimplex 2) r (fun _ _ ↦ 0) (fun _ ↦ η) (fun _ ↦ 0)
  have hx_pos : ∀ t i, 0 < (x t).weights i :=
    tdmdTrajectory_weights_pos (uniformSimplex_weights_pos 2) r _ _ _
  have hL_pos : 0 < L := by omega
  have hblock : ∀ m : ℕ,
      twoExpertLogOdds (x (m * L)) = if Even m then 0 else (L : ℝ) * η := by
    intro m
    induction m with
    | zero => simp [x, twoExpertLogOdds_def, uniformSimplex_weights_apply]
    | succ m ih =>
      have hinner : ∀ j ≤ L,
          twoExpertLogOdds (x (m * L + j)) =
            if Even m then (j : ℝ) * η else ((L - j : ℕ) : ℝ) * η := by
        intro j hj
        induction j with
        | zero => simpa using ih
        | succ j ihj =>
          have hj_lt : j < L := Nat.lt_of_succ_le hj
          have hdiv : (m * L + j) / L = m := by
            rw [mul_comm m L, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt hj_lt, add_zero]
          have hstep := tdmdStep_two_expert_log_odds (hx_pos (m * L + j))
            (r (m * L + j)) (fun _ ↦ 0) η 0
          rw [show m * L + (j + 1) = (m * L + j) + 1 by omega]
          change twoExpertLogOdds (tdmdStep (x (m * L + j)) (r (m * L + j)) (fun _ ↦ 0) η 0) = _
          rw [hstep, ihj hj_lt.le, hr (m * L + j), hdiv]
          by_cases hev : Even m
          · simp only [hev, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one]; push_cast; ring
          · simp only [hev, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one]
            rw [show ((L - (j + 1) : ℕ) : ℝ) = ((L - j : ℕ) : ℝ) - 1 by
              rw [Nat.cast_sub (by omega : j + 1 ≤ L), Nat.cast_sub hj_lt.le]; push_cast; ring]
            ring
      rw [show (m + 1) * L = m * L + L by ring, hinner L le_rfl]
      by_cases hev : Even m
      · have hnot : ¬ Even (m + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hev
        simp [hev, hnot]
      · simp [hev, Nat.even_add_one.mpr hev]
  have hround_nonneg : ∀ t : ℕ, 0 ≤ twoExpertLinearRegret (r t) (x t) (xStar t) := fun t ↦ by
    rw [hr t, hxStar t]
    by_cases hev : Even (t / L)
    · simp only [hev, ↓reduceIte, twoExpertLinearRegret_one]; exact (hx_pos t 0).le
    · simp only [hev, ↓reduceIte, twoExpertLinearRegret_zero]; exact (hx_pos t 1).le
  have hswitch_ge : ∀ k ∈ Finset.range K,
      (1 / 2 : ℝ) ≤
        twoExpertLinearRegret (r ((k + 1) * L)) (x ((k + 1) * L)) (xStar ((k + 1) * L)) := by
    intro k _
    have hdiv : ((k + 1) * L) / L = k + 1 := Nat.mul_div_cancel (k + 1) hL_pos
    have hlog_k := hblock (k + 1)
    rw [hr ((k + 1) * L), hxStar ((k + 1) * L), hdiv]
    by_cases hev : Even k
    · have hnot : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hev
      simp only [hnot, ↓reduceIte] at hlog_k
      simp only [hnot, ↓reduceIte, twoExpertLinearRegret_zero]
      exact weight_one_ge_half_of_logOdds_nonneg (hx_pos _) (by rw [hlog_k]; positivity)
    · have hev' : Even (k + 1) := Nat.even_add_one.mpr hev
      simp only [hev', ↓reduceIte] at hlog_k
      simp only [hev', ↓reduceIte, twoExpertLinearRegret_one]
      exact weight_zero_ge_half_of_logOdds_nonpos (hx_pos _) (by rw [hlog_k])
  let f_img : ℕ → ℕ := fun k ↦ (k + 1) * L
  have hf_inj : Set.InjOn f_img (Finset.range K) := fun a _ b _ hab ↦ by
    have hmul := Nat.eq_of_mul_eq_mul_right hL_pos hab; omega
  have hf_maps : ∀ k ∈ Finset.range K, f_img k ∈ Finset.range T := fun k hk ↦ by
    have hk_lt : k < K := Finset.mem_range.mp hk
    have hle : (k + 1) * L ≤ K * L := Nat.mul_le_mul_right L (by omega)
    have hlt : K * L < (K + 1) * L := by have : (K + 1) * L = K * L + L := (by ring); omega
    exact Finset.mem_range.mpr (by dsimp [f_img]; omega)
  have hsum_img :
      (∑ k ∈ Finset.range K, twoExpertLinearRegret (r (f_img k)) (x (f_img k)) (xStar (f_img k))) =
        ∑ t ∈ (Finset.range K).image f_img, twoExpertLinearRegret (r t) (x t) (xStar t) :=
    (Finset.sum_image (g := f_img)
      (f := fun t ↦ twoExpertLinearRegret (r t) (x t) (xStar t)) hf_inj).symm
  calc (1 / 2 : ℝ) * (K : ℝ)
      = ∑ _k ∈ Finset.range K, (1 / 2 : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ k ∈ Finset.range K, twoExpertLinearRegret (r (f_img k)) (x (f_img k)) (xStar (f_img k)) :=
        Finset.sum_le_sum hswitch_ge
    _ = ∑ t ∈ (Finset.range K).image f_img, twoExpertLinearRegret (r t) (x t) (xStar t) := hsum_img
    _ ≤ ∑ t ∈ Finset.range T, twoExpertLinearRegret (r t) (x t) (xStar t) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hf_maps)
          fun t _ _ ↦ hround_nonneg t
    _ = Optimization.dynamicRegret (fun t x ↦ ∑ i : Fin 2, r t i * x.weights i) x xStar T := rfl

private lemma geom_sum_le_one_div_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    (∑ j ∈ Finset.range n, q ^ j) ≤ 1 / (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hmul : (1 - q) * (∑ j ∈ Finset.range n, q ^ j) = 1 - q ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  rw [le_div_iff₀ h1q, mul_comm, hmul]
  linarith [pow_nonneg hq0 n]

private lemma sum_min_one_exp_le {L₀ γ : ℝ} (hL₀ : 0 ≤ L₀) (hγ : 0 < γ) (H : ℕ) :
    (∑ m ∈ Finset.range H, min 1 (Real.exp (L₀ - (m : ℝ) * γ))) ≤
      (L₀ / γ + 1) + 1 / (1 - Real.exp (-γ)) := by
  let m₀ : ℕ := Nat.ceil (L₀ / γ)
  have hsplit : (∑ m ∈ Finset.range H, min 1 (Real.exp (L₀ - (m : ℝ) * γ))) =
      (∑ m ∈ (Finset.range H).filter (fun m ↦ m < m₀), min 1 (Real.exp (L₀ - (m : ℝ) * γ))) +
        (∑ m ∈ (Finset.range H).filter (fun m ↦ ¬ m < m₀),
          min 1 (Real.exp (L₀ - (m : ℝ) * γ))) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range H) (fun m ↦ m < m₀) _).symm
  have hhead : (∑ m ∈ (Finset.range H).filter (fun m ↦ m < m₀),
      min 1 (Real.exp (L₀ - (m : ℝ) * γ))) ≤ L₀ / γ + 1 :=
    calc _ ≤ ∑ _m ∈ (Finset.range H).filter (fun m ↦ m < m₀), (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
      _ ≤ ∑ _m ∈ Finset.range m₀, (1 : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg
            (fun m hm ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hm).2) (fun _ _ _ ↦ zero_le_one)
      _ = (m₀ : ℝ) := by simp
      _ ≤ L₀ / γ + 1 := (Nat.ceil_lt_add_one (div_nonneg hL₀ hγ.le)).le
  have hq_nonneg : 0 ≤ Real.exp (-γ) := (Real.exp_pos _).le
  have hq_lt_one : Real.exp (-γ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ)
  let g_idx : ℕ → ℕ := fun m ↦ m - m₀
  have htail : (∑ m ∈ (Finset.range H).filter (fun m ↦ ¬ m < m₀),
      min 1 (Real.exp (L₀ - (m : ℝ) * γ))) ≤ 1 / (1 - Real.exp (-γ)) :=
    calc _ ≤ ∑ m ∈ (Finset.range H).filter (fun m ↦ ¬ m < m₀), (Real.exp (-γ)) ^ g_idx m := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hge : m₀ ≤ m := Nat.not_lt.mp (Finset.mem_filter.mp hm).2
          have hm₀_ge : L₀ ≤ (m₀ : ℝ) * γ := (div_le_iff₀ hγ).mp (Nat.le_ceil (L₀ / γ))
          have hexp_le : L₀ - (m : ℝ) * γ ≤ ((m - m₀ : ℕ) : ℝ) * (-γ) := by
            rw [Nat.cast_sub hge]; nlinarith
          exact (min_le_right _ _).trans ((Real.exp_le_exp.mpr hexp_le).trans_eq
            (Real.exp_nat_mul (-γ) (g_idx m)))
      _ = ∑ j ∈ ((Finset.range H).filter (fun m ↦ ¬ m < m₀)).image g_idx,
            (Real.exp (-γ)) ^ j := (Finset.sum_image fun a ha b hb hab ↦ by
            have ha' : m₀ ≤ a := Nat.not_lt.mp (Finset.mem_filter.mp ha).2
            have hb' : m₀ ≤ b := Nat.not_lt.mp (Finset.mem_filter.mp hb).2
            have : a - m₀ = b - m₀ := hab; omega).symm
      _ ≤ ∑ j ∈ Finset.range (H + 1), (Real.exp (-γ)) ^ j :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by
              rcases Finset.mem_image.mp hj with ⟨m, hm, rfl⟩
              have hm' : m < H := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
              exact Finset.mem_range.mpr (by dsimp [g_idx]; omega))
              (fun _ _ _ ↦ pow_nonneg hq_nonneg _)
      _ ≤ 1 / (1 - Real.exp (-γ)) := geom_sum_le_one_div_sub hq_nonneg hq_lt_one (H + 1)
  linarith

/-- Theorem 4 and Lemma I: on
`StdSimplex ℝ (Fin 2)` with linear losses `r_t ∈ {![0, 1], ![1, 0]}` and stress
`σ_t ∈ {![-1, 1], ![1, -1]}` triggered during the recovery window `τ ≤ t < τ + H` with constant
`(η, λ)` (`η > 0`, `λ > 0`), the disbelief tail decays geometrically and the cumulative regret over
any window of length `H` is bounded by the `T`- and `K`-independent constant
`(L₀ / (η (1 + 2 λ)) + 1) + 1 / (1 - exp(-η (1 + 2 λ)))`. -/
theorem tdmd_cuts_disbelief_tails {x₀ : StdSimplex ℝ (Fin 2)}
    (hx₀ : ∀ i : Fin 2, 0 < x₀.weights i)
    (r σ : ℕ → Fin 2 → ℝ) (η_seq lam_seq : ℕ → ℝ) (xStar : ℕ → StdSimplex ℝ (Fin 2))
    (τ H : ℕ) {η lam L₀ : ℝ} (hη : 0 < η) (hlam : 0 < lam) (hL₀ : 0 ≤ L₀)
    (h_params : ∀ m < H, η_seq (τ + m) = η ∧ lam_seq (τ + m) = lam)
    (h_regime :
      ((∀ m < H, r (τ + m) = ![0, 1] ∧ σ (τ + m) = ![-1, 1] ∧ xStar (τ + m) = StdSimplex.single 0) ∧
        twoExpertLogOdds (tdmdTrajectory x₀ r σ η_seq lam_seq τ) ≤ L₀) ∨
      ((∀ m < H, r (τ + m) = ![1, 0] ∧ σ (τ + m) = ![1, -1] ∧ xStar (τ + m) = StdSimplex.single 1) ∧
        -twoExpertLogOdds (tdmdTrajectory x₀ r σ η_seq lam_seq τ) ≤ L₀)) :
    (∑ m ∈ Finset.range H,
      twoExpertLinearRegret (r (τ + m))
        (tdmdTrajectory x₀ r σ η_seq lam_seq (τ + m)) (xStar (τ + m))) ≤
      (L₀ / (η * (1 + 2 * lam)) + 1) + 1 / (1 - Real.exp (-(η * (1 + 2 * lam)))) := by
  let x := tdmdTrajectory x₀ r σ η_seq lam_seq
  have hx_pos : ∀ t i, 0 < (x t).weights i := tdmdTrajectory_weights_pos hx₀ r σ η_seq lam_seq
  have hγ : 0 < η * (1 + 2 * lam) := by positivity
  rcases h_regime with ⟨h0, hinit0⟩ | ⟨h1, hinit1⟩
  · have hlog_m : ∀ m ≤ H,
        twoExpertLogOdds (x (τ + m)) = twoExpertLogOdds (x τ) - (m : ℝ) * (η * (1 + 2 * lam)) := by
      intro m hm; induction m with
      | zero => simp
      | succ m ih =>
        have hm' : m < H := Nat.lt_of_succ_le hm
        obtain ⟨hr_m, hσ_m, _⟩ := h0 m hm'; obtain ⟨hη_m, hlam_m⟩ := h_params m hm'
        have hstep := tdmdStep_two_expert_log_odds (hx_pos (τ + m))
          (r (τ + m)) (σ (τ + m)) (η_seq (τ + m)) (lam_seq (τ + m))
        rw [show τ + (m + 1) = (τ + m) + 1 by omega]
        change twoExpertLogOdds (tdmdStep (x (τ + m)) (r (τ + m)) (σ (τ + m))
          (η_seq (τ + m)) (lam_seq (τ + m))) = _
        rw [hstep, ih hm'.le, hr_m, hσ_m, hη_m, hlam_m]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        push_cast; ring
    calc (∑ m ∈ Finset.range H, twoExpertLinearRegret (r (τ + m)) (x (τ + m)) (xStar (τ + m)))
        ≤ ∑ m ∈ Finset.range H, min 1 (Real.exp (L₀ - (m : ℝ) * (η * (1 + 2 * lam)))) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hm' : m < H := Finset.mem_range.mp hm
            obtain ⟨hr_m, _, hxStar_m⟩ := h0 m hm'
            rw [hr_m, hxStar_m, twoExpertLinearRegret_zero]
            refine le_min ((x (τ + m)).weights_apply_le_one 1)
              ((weight_one_le_exp_logOdds (hx_pos (τ + m))).trans (Real.exp_le_exp.mpr ?_))
            rw [hlog_m m hm'.le]; linarith
      _ ≤ _ := sum_min_one_exp_le hL₀ hγ H
  · have hlog_m : ∀ m ≤ H,
        twoExpertLogOdds (x (τ + m)) = twoExpertLogOdds (x τ) + (m : ℝ) * (η * (1 + 2 * lam)) := by
      intro m hm; induction m with
      | zero => simp
      | succ m ih =>
        have hm' : m < H := Nat.lt_of_succ_le hm
        obtain ⟨hr_m, hσ_m, _⟩ := h1 m hm'; obtain ⟨hη_m, hlam_m⟩ := h_params m hm'
        have hstep := tdmdStep_two_expert_log_odds (hx_pos (τ + m))
          (r (τ + m)) (σ (τ + m)) (η_seq (τ + m)) (lam_seq (τ + m))
        rw [show τ + (m + 1) = (τ + m) + 1 by omega]
        change twoExpertLogOdds (tdmdStep (x (τ + m)) (r (τ + m)) (σ (τ + m))
          (η_seq (τ + m)) (lam_seq (τ + m))) = _
        rw [hstep, ih hm'.le, hr_m, hσ_m, hη_m, hlam_m]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        push_cast; ring
    calc (∑ m ∈ Finset.range H, twoExpertLinearRegret (r (τ + m)) (x (τ + m)) (xStar (τ + m)))
        ≤ ∑ m ∈ Finset.range H, min 1 (Real.exp (L₀ - (m : ℝ) * (η * (1 + 2 * lam)))) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hm' : m < H := Finset.mem_range.mp hm
            obtain ⟨hr_m, _, hxStar_m⟩ := h1 m hm'
            rw [hr_m, hxStar_m, twoExpertLinearRegret_one]
            refine le_min ((x (τ + m)).weights_apply_le_one 0)
              ((weight_zero_le_exp_neg_logOdds (hx_pos (τ + m))).trans (Real.exp_le_exp.mpr ?_))
            rw [hlog_m m hm'.le]; linarith
      _ ≤ _ := sum_min_one_exp_le hL₀ hγ H

/-- Lemma I (`\label{lem:per-switch-const}`, Appendix I): choosing `λ ≥ (L₀ / η - 1) / 2`
(equivalently `L₀ ≤ η (1 + 2 λ)`, independent of `T` and `K`) collapses the initial disbelief
phase to at most `1` step, giving cumulative regret at most `2 + 1 / (1 - exp(-η (1 + 2 λ)))`
over any post-switch window `H`. -/
theorem tdmd_per_switch_const_regret {x₀ : StdSimplex ℝ (Fin 2)}
    (hx₀ : ∀ i : Fin 2, 0 < x₀.weights i)
    (r σ : ℕ → Fin 2 → ℝ) (η_seq lam_seq : ℕ → ℝ) (xStar : ℕ → StdSimplex ℝ (Fin 2))
    (τ H : ℕ) {η lam L₀ : ℝ} (hη : 0 < η) (hlam : 0 < lam) (hL₀ : 0 ≤ L₀)
    (h_thresh : L₀ ≤ η * (1 + 2 * lam))
    (h_params : ∀ m < H, η_seq (τ + m) = η ∧ lam_seq (τ + m) = lam)
    (h_regime :
      ((∀ m < H, r (τ + m) = ![0, 1] ∧ σ (τ + m) = ![-1, 1] ∧ xStar (τ + m) = StdSimplex.single 0) ∧
        twoExpertLogOdds (tdmdTrajectory x₀ r σ η_seq lam_seq τ) ≤ L₀) ∨
      ((∀ m < H, r (τ + m) = ![1, 0] ∧ σ (τ + m) = ![1, -1] ∧ xStar (τ + m) = StdSimplex.single 1) ∧
        -twoExpertLogOdds (tdmdTrajectory x₀ r σ η_seq lam_seq τ) ≤ L₀)) :
    (∑ m ∈ Finset.range H,
      twoExpertLinearRegret (r (τ + m))
        (tdmdTrajectory x₀ r σ η_seq lam_seq (τ + m)) (xStar (τ + m))) ≤
      2 + 1 / (1 - Real.exp (-(η * (1 + 2 * lam)))) := by
  have hγ : 0 < η * (1 + 2 * lam) := by positivity
  have hdiv : L₀ / (η * (1 + 2 * lam)) ≤ 1 := (div_le_one hγ).mpr h_thresh
  have h1 := tdmd_cuts_disbelief_tails hx₀ r σ η_seq lam_seq xStar τ H hη hlam hL₀ h_params h_regime
  linarith

example :
    ∃ (r σ : ℕ → Fin 2 → ℝ) (η_seq lam_seq : ℕ → ℝ) (xStar : ℕ → StdSimplex ℝ (Fin 2)),
      (∀ m < 2, η_seq (1 + m) = 1 ∧ lam_seq (1 + m) = 1) ∧
      ((∀ m < 2, r (1 + m) = ![1, 0] ∧ σ (1 + m) = ![1, -1] ∧
          xStar (1 + m) = StdSimplex.single 1) ∧
        -twoExpertLogOdds (tdmdTrajectory (uniformSimplex 2) r σ η_seq lam_seq 1) ≤ 1) ∧
      (∑ m ∈ Finset.range 2,
        twoExpertLinearRegret (r (1 + m))
          (tdmdTrajectory (uniformSimplex 2) r σ η_seq lam_seq (1 + m)) (xStar (1 + m))) ≤
        2 + 1 / (1 - Real.exp (-(1 * (1 + 2 * 1)))) := by
  let r : ℕ → Fin 2 → ℝ := fun t ↦ if t < 1 then ![0, 1] else ![1, 0]
  let σ : ℕ → Fin 2 → ℝ := fun t ↦ if t < 1 then ![-1, 1] else ![1, -1]
  let η_seq : ℕ → ℝ := fun _ ↦ 1
  let lam_seq : ℕ → ℝ := fun t ↦ if t < 1 then 0 else 1
  let xStar : ℕ → StdSimplex ℝ (Fin 2) :=
    fun t ↦ if t < 1 then StdSimplex.single 0 else StdSimplex.single 1
  have h_params : ∀ m < 2, η_seq (1 + m) = 1 ∧ lam_seq (1 + m) = 1 := fun m _ ↦ by
    simp [η_seq, lam_seq]
  have hlog : -twoExpertLogOdds (tdmdTrajectory (uniformSimplex 2) r σ η_seq lam_seq 1) ≤ 1 := by
    rw [tdmdTrajectory_succ _ _ _ _ _ 0, tdmdTrajectory_zero,
      tdmdStep_two_expert_log_odds (uniformSimplex_weights_pos 2)]
    simp [r, σ, η_seq, lam_seq, twoExpertLogOdds_def, uniformSimplex_weights_apply]
  have h_reg : (∀ m < 2, r (1 + m) = ![1, 0] ∧ σ (1 + m) = ![1, -1] ∧
      xStar (1 + m) = StdSimplex.single 1) ∧
      -twoExpertLogOdds (tdmdTrajectory (uniformSimplex 2) r σ η_seq lam_seq 1) ≤ 1 :=
    ⟨fun m _ ↦ by simp [r, σ, xStar], hlog⟩
  exact ⟨r, σ, η_seq, lam_seq, xStar, h_params, h_reg,
    tdmd_per_switch_const_regret (uniformSimplex_weights_pos 2) r σ η_seq lam_seq xStar 1 2
      zero_lt_one zero_lt_one zero_le_one (by norm_num) h_params (Or.inr h_reg)⟩

/-- Counterexample showing necessity of the pre-switch log-odds bound `L₀` and threshold
`L₀ ≤ η * (1 + 2 * lam)` in `\label{thm:tails}` and `\label{lem:per-switch-const}`: for any
`η > 0`, `lam ≥ 0`, and `C : ℝ`, running `τ` pre-switch rounds under `r = ![0, 1]` and
`lam_seq = 0` drives the log-odds to `-(τ * η)`, so switching at `τ` to `r = ![1, 0]`,
`σ = ![1, -1]`, `lam_seq = lam` for `H` rounds still incurs cumulative regret `> C`. -/
theorem tdmd_tails_preswitch_counterexample {η lam : ℝ} (hη : 0 < η) (hlam : 0 ≤ lam) (C : ℝ) :
    ∃ (τ H : ℕ) (r σ : ℕ → Fin 2 → ℝ) (lam_seq : ℕ → ℝ) (xStar : ℕ → StdSimplex ℝ (Fin 2)),
      1 ≤ τ ∧ 1 ≤ H ∧
      (∀ t < τ, r t = ![0, 1] ∧ σ t = ![-1, 1] ∧ lam_seq t = 0 ∧
        xStar t = StdSimplex.single 0) ∧
      (∀ m < H, r (τ + m) = ![1, 0] ∧ σ (τ + m) = ![1, -1] ∧ lam_seq (τ + m) = lam ∧
        xStar (τ + m) = StdSimplex.single 1) ∧
      C < ∑ m ∈ Finset.range H,
        twoExpertLinearRegret (r (τ + m))
          (tdmdTrajectory (uniformSimplex 2) r σ (fun _ ↦ η) lam_seq (τ + m))
          (xStar (τ + m)) := by
  let H : ℕ := Nat.ceil (2 * max C 0) + 1
  let τ : ℕ := Nat.ceil ((H : ℝ) * (1 + 2 * lam)) + 1
  let r : ℕ → Fin 2 → ℝ := fun t ↦ if t < τ then ![0, 1] else ![1, 0]
  let σ : ℕ → Fin 2 → ℝ := fun t ↦ if t < τ then ![-1, 1] else ![1, -1]
  let lam_seq : ℕ → ℝ := fun t ↦ if t < τ then 0 else lam
  let xStar : ℕ → StdSimplex ℝ (Fin 2) :=
    fun t ↦ if t < τ then StdSimplex.single 0 else StdSimplex.single 1
  let x := tdmdTrajectory (uniformSimplex 2) r σ (fun _ ↦ η) lam_seq
  have hx_pos : ∀ t i, 0 < (x t).weights i :=
    tdmdTrajectory_weights_pos (uniformSimplex_weights_pos 2) r σ (fun _ ↦ η) lam_seq
  have hpre : ∀ t ≤ τ, twoExpertLogOdds (x t) = -((t : ℝ) * η) := fun t ht ↦ by
    induction t with
    | zero => simp [x, twoExpertLogOdds_def, uniformSimplex_weights_apply]
    | succ t ih =>
      have ht_lt : t < τ := Nat.lt_of_succ_le ht
      dsimp only [x] at ih ⊢
      rw [tdmdTrajectory_succ, tdmdStep_two_expert_log_odds (hx_pos t), ih ht_lt.le]
      simp only [r, lam_seq, ht_lt, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_mul, add_zero, Nat.cast_add, Nat.cast_one]
      ring
  have hpost : ∀ m : ℕ, twoExpertLogOdds (x (τ + m)) =
      -((τ : ℝ) * η) + (m : ℝ) * η * (1 + 2 * lam) := fun m ↦ by
    induction m with
    | zero => simp [hpre τ le_rfl]
    | succ m ih =>
      have hnot : ¬ τ + m < τ := by omega
      dsimp only [x] at ih ⊢
      rw [show τ + (m + 1) = (τ + m) + 1 by omega, tdmdTrajectory_succ,
        tdmdStep_two_expert_log_odds (hx_pos (τ + m)), ih]
      simp only [r, σ, lam_seq, hnot, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Nat.cast_add, Nat.cast_one]
      ring
  have hτ_ge : (H : ℝ) * (1 + 2 * lam) ≤ (τ : ℝ) := by
    have h1 := Nat.le_ceil ((H : ℝ) * (1 + 2 * lam))
    have h2 : (τ : ℝ) = (Nat.ceil ((H : ℝ) * (1 + 2 * lam)) : ℝ) + 1 := by push_cast [τ]; rfl
    linarith
  have hterm : ∀ m ∈ Finset.range H,
      (1 / 2 : ℝ) ≤ twoExpertLinearRegret (r (τ + m)) (x (τ + m)) (xStar (τ + m)) := fun m hm ↦ by
    have hm_lt : m < H := Finset.mem_range.mp hm
    have hnot : ¬ τ + m < τ := by omega
    simp only [r, xStar, hnot, ↓reduceIte, twoExpertLinearRegret_one]
    refine weight_zero_ge_half_of_logOdds_nonpos (hx_pos (τ + m)) ?_
    rw [hpost m]
    have hm_le : (m : ℝ) ≤ (H : ℝ) := by exact_mod_cast hm_lt.le
    have hmul : (m : ℝ) * (1 + 2 * lam) ≤ (τ : ℝ) :=
      (mul_le_mul_of_nonneg_right hm_le (by linarith)).trans hτ_ge
    nlinarith [mul_le_mul_of_nonneg_right hmul hη.le]
  refine ⟨τ, H, r, σ, lam_seq, xStar, by omega, by omega,
    fun t ht ↦ by simp [r, σ, lam_seq, xStar, ht],
    fun m _ ↦ by simp [r, σ, lam_seq, xStar, show ¬ τ + m < τ by omega], ?_⟩
  have hH_gt : 2 * C < (H : ℝ) := by
    have h1 := Nat.le_ceil (2 * max C 0)
    have h2 : (H : ℝ) = (Nat.ceil (2 * max C 0) : ℝ) + 1 := by push_cast [H]; rfl
    linarith [le_max_left C 0]
  calc C < (H : ℝ) * (1 / 2 : ℝ) := by linarith
    _ = ∑ _m ∈ Finset.range H, (1 / 2 : ℝ) := by simp [nsmul_eq_mul]
    _ ≤ ∑ m ∈ Finset.range H,
          twoExpertLinearRegret (r (τ + m)) (x (τ + m)) (xStar (τ + m)) :=
        Finset.sum_le_sum hterm

/-- Canonical TD-MD online learner on `StdSimplex ℝ (Fin d)` evaluating per-arm losses
`g t i = f t (StdSimplex.single i)` and executing `tdmdTrajectory` from `uniformSimplex d`
with step-size schedule `η : ℕ → ℝ` and adaptive trust-decay schedule
`lam : (ℕ → StdSimplex ℝ (Fin d) → ℝ) → ℕ → ℝ`. -/
@[expose] noncomputable def tdmdSimplexLearner {d : ℕ} [NeZero d]
    (σ : ℕ → Fin d → ℝ) (η : ℕ → ℝ)
    (lam : (ℕ → StdSimplex ℝ (Fin d) → ℝ) → ℕ → ℝ) :
    (ℕ → StdSimplex ℝ (Fin d) → ℝ) → ℕ → StdSimplex ℝ (Fin d) :=
  fun f ↦ tdmdTrajectory (uniformSimplex d) (fun t i ↦ f t (StdSimplex.single i)) σ η (lam f)

theorem tdmdSimplexLearner_apply {d : ℕ} [NeZero d]
    (σ : ℕ → Fin d → ℝ) (η : ℕ → ℝ)
    (lam : (ℕ → StdSimplex ℝ (Fin d) → ℝ) → ℕ → ℝ)
    (f : ℕ → StdSimplex ℝ (Fin d) → ℝ) :
    tdmdSimplexLearner σ η lam f =
      tdmdTrajectory (uniformSimplex d) (fun t i ↦ f t (StdSimplex.single i)) σ η (lam f) :=
  rfl

private noncomputable def twoPointBoolPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then p else 1 - p)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1),
      add_sub_cancel, ENNReal.ofReal_one])

private lemma twoPointBoolPMF_real {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (twoPointBoolPMF p hp0 hp1).toMeasure.real {true} = p ∧
      (twoPointBoolPMF p hp0 hp1).toMeasure.real {false} = 1 - p := by
  simp [Measure.real, twoPointBoolPMF, ENNReal.toReal_ofReal hp0,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

private noncomputable def singleSwitchLinearLoss (s : ℝ)
    (x : StdSimplex ℝ (Fin 2)) (b : Bool) : ℝ :=
  s * (if b then x.weights 0 else x.weights 1)

private lemma singleSwitchLinearLoss_props {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    (∀ x, Measurable (singleSwitchLinearLoss s x)) ∧
    (∀ x z, singleSwitchLinearLoss s x z ∈ Icc (0 : ℝ) 1) ∧
    (∀ x z, singleSwitchLinearLoss s x z ∈ Icc (0 : ℝ) s) ∧
    (∀ (μ : Measure Bool) [IsProbabilityMeasure μ] (x : StdSimplex ℝ (Fin 2)),
      expectedLoss (singleSwitchLinearLoss s) μ x =
        ∑ i : Fin 2, expectedLoss (singleSwitchLinearLoss s) μ (StdSimplex.single i) *
          x.weights i) ∧
    (∀ (μ : Measure Bool) [IsProbabilityMeasure μ] (i : Fin 2),
      |expectedLoss (singleSwitchLinearLoss s) μ (StdSimplex.single i)| ≤ s) ∧
    (∀ (μ : Measure Bool) [IsProbabilityMeasure μ] (x y : StdSimplex ℝ (Fin 2)),
      |expectedLoss (singleSwitchLinearLoss s) μ x -
          expectedLoss (singleSwitchLinearLoss s) μ y| ≤
        s * ∑ i : Fin 2, |x.weights i - y.weights i|) ∧
    (∀ (μ : Measure Bool) [IsProbabilityMeasure μ],
      IsConvexLipschitzLoss Set.univ s (fun _ (x : Fin 2 → ℝ) ↦
        ∑ i : Fin 2, expectedLoss (singleSwitchLinearLoss s) μ (StdSimplex.single i) * x i)) := by
  let ell := singleSwitchLinearLoss s
  have hell_mem_s : ∀ x z, ell x z ∈ Icc (0 : ℝ) s := fun x z ↦ by
    cases z <;> simp only [ell, singleSwitchLinearLoss, Bool.false_eq_true, ↓reduceIte, mem_Icc] <;>
      exact ⟨mul_nonneg hs.le (x.weights_nonneg _),
        mul_le_of_le_one_right hs.le (x.weights_apply_le_one _)⟩
  have hprob_sum : ∀ (μ : Measure Bool) [IsProbabilityMeasure μ],
      μ.real {true} + μ.real {false} = 1 := fun μ _ ↦ by
    have h1 : (∫ _ : Bool, (1 : ℝ) ∂μ) = 1 := by
      rw [integral_const, smul_eq_mul, mul_one, probReal_univ]
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool] at h1
    simpa only [smul_eq_mul, mul_one] using h1
  have hs0_eq : ∀ (μ : Measure Bool) [IsProbabilityMeasure μ],
      expectedLoss ell μ (StdSimplex.single 0) = s * μ.real {true} := fun μ _ ↦ by
    rw [expectedLoss_def, integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp [ell, singleSwitchLinearLoss, StdSimplex.weights_single, mul_comm]
  have hs1_eq : ∀ (μ : Measure Bool) [IsProbabilityMeasure μ],
      expectedLoss ell μ (StdSimplex.single 1) = s * μ.real {false} := fun μ _ ↦ by
    rw [expectedLoss_def, integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp [ell, singleSwitchLinearLoss, StdSimplex.weights_single, mul_comm]
  have hexp_any : ∀ (μ : Measure Bool) [IsProbabilityMeasure μ] (x : StdSimplex ℝ (Fin 2)),
      expectedLoss ell μ x =
        ∑ i : Fin 2, expectedLoss ell μ (StdSimplex.single i) * x.weights i := fun μ _ x ↦ by
    rw [expectedLoss_def, integral_fintype Integrable.of_finite, Fintype.sum_bool,
      Fin.sum_univ_two, hs0_eq μ, hs1_eq μ]
    simp only [ell, singleSwitchLinearLoss, ↓reduceIte, Bool.false_eq_true, smul_eq_mul]; ring
  have hsum_abs_any : ∀ (μ : Measure Bool) [IsProbabilityMeasure μ],
      ∑ i : Fin 2, |expectedLoss ell μ (StdSimplex.single i)| = s := fun μ _ ↦ by
    rw [Fin.sum_univ_two, hs0_eq μ, hs1_eq μ,
      abs_of_nonneg (mul_nonneg hs.le measureReal_nonneg),
      abs_of_nonneg (mul_nonneg hs.le measureReal_nonneg), ← mul_add, hprob_sum μ, mul_one]
  have hbound_any : ∀ (μ : Measure Bool) [IsProbabilityMeasure μ] (i : Fin 2),
      |expectedLoss ell μ (StdSimplex.single i)| ≤ s := fun μ _ i ↦ by
    linarith [hsum_abs_any μ, Finset.single_le_sum
      (fun j _ ↦ abs_nonneg (expectedLoss ell μ (StdSimplex.single j))) (Finset.mem_univ i)]
  have hlip_any : ∀ (μ : Measure Bool) [IsProbabilityMeasure μ] (x y : StdSimplex ℝ (Fin 2)),
      |expectedLoss ell μ x - expectedLoss ell μ y| ≤
        s * ∑ i : Fin 2, |x.weights i - y.weights i| := fun μ _ x y ↦ by
    rw [hexp_any μ x, hexp_any μ y, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_right (hbound_any μ i) (abs_nonneg _)
  have hconv_any : ∀ (μ : Measure Bool) [IsProbabilityMeasure μ],
      IsConvexLipschitzLoss Set.univ s (fun _ (x : Fin 2 → ℝ) ↦
        ∑ i : Fin 2, expectedLoss ell μ (StdSimplex.single i) * x i) := fun μ _ ↦
    ⟨hs.le, fun _ ↦ ⟨({
        toFun := fun x : Fin 2 → ℝ ↦ ∑ i : Fin 2, expectedLoss ell μ (StdSimplex.single i) * x i
        map_add' := fun u v ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c u ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      } : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).convexOn convex_univ, fun x _ y _ ↦ by
        rw [← Finset.sum_sub_distrib, ← hsum_abs_any μ, Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - y) i) (abs_nonneg _)⟩⟩
  exact ⟨fun _ ↦ measurable_of_finite _,
    fun x z ↦ ⟨(hell_mem_s x z).1, (hell_mem_s x z).2.trans hs1⟩,
    hell_mem_s, hexp_any, hbound_any, hlip_any, hconv_any⟩

private lemma singleSwitchLinearLoss_switch {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) :
    let ell := singleSwitchLinearLoss s
    ∃ (D : ℕ → Measure Bool) (g : ℕ → Fin 2 → ℝ) (xStar : ℕ → StdSimplex ℝ (Fin 2)),
      (∀ t, IsProbabilityMeasure (D t)) ∧ (∀ t, klDiv (D (t + 1)) (D t) ≠ ∞) ∧
      klDriftPathLength D (2 * m) ≤ 1 ∧
      (∑ t ∈ Finset.range (2 * m - 1), Real.sqrt (klDrift D t)) ≤ 1 ∧
      (∀ t x y, |expectedLoss ell (D t) x - expectedLoss ell (D t) y| ≤
        s * ∑ i : Fin 2, |x.weights i - y.weights i|) ∧
      IsConvexLipschitzLoss Set.univ s (fun t (x : Fin 2 → ℝ) ↦ ∑ i : Fin 2, g t i * x i) ∧
      (∀ t (x : StdSimplex ℝ (Fin 2)),
        expectedLoss ell (D t) x = ∑ i : Fin 2, g t i * x.weights i) ∧
      (∀ t, IsMinOn (expectedLoss ell (D t)) Set.univ (xStar t)) ∧
      (∀ t (x u : StdSimplex ℝ (Fin 2)),
        expectedLoss ell (D t) x - expectedLoss ell (D t) u =
          ∑ i : Fin 2, g t i * (x.weights i - u.weights i)) ∧
      (∀ t i, |g t i| ≤ s) ∧
      ∀ {η : ℝ}, 0 ≤ η → ∀ (lam : ℕ → ℝ),
        (m : ℝ) * s / 4 ≤ Optimization.dynamicRegret (fun t ↦ expectedLoss ell (D t))
          (tdmdTrajectory (uniformSimplex 2) g (fun _ _ ↦ 0) (fun _ ↦ η) lam)
          xStar (2 * m) := by
  let ell := singleSwitchLinearLoss s
  obtain ⟨_, _, _, _, hbound_any, hlip_any, hconv_any⟩ := singleSwitchLinearLoss_props hs hs1
  let p0 := twoPointBoolPMF (1 / 4) (by norm_num) (by norm_num)
  let p1 := twoPointBoolPMF (3 / 4) (by norm_num) (by norm_num)
  have hp0 := twoPointBoolPMF_real (p := 1 / 4) (by norm_num) (by norm_num)
  have hp1 := twoPointBoolPMF_real (p := 3 / 4) (by norm_num) (by norm_num)
  have hp10_supp : ∀ b : Bool, p1 b ≠ 0 → p0 b ≠ 0 := fun b _ ↦ by
    cases b <;> simp [p0, twoPointBoolPMF]; norm_num
  have hkl10_fin : klDiv p1.toMeasure p0.toMeasure ≠ ∞ := by
    rw [PaperLib.InformationTheory.klDiv_pmf_eq_ofReal_sum hp10_supp]
    exact ENNReal.ofReal_ne_top
  have hkl10_le : (klDiv p1.toMeasure p0.toMeasure).toReal ≤ 1 := by
    rw [PaperLib.InformationTheory.toReal_klDiv_pmf hp10_supp, Fintype.sum_bool]
    have h0t : (p0 true).toReal = 1 / 4 := by simp [p0, twoPointBoolPMF]
    have h0f : (p0 false).toReal = 3 / 4 := by simp [p0, twoPointBoolPMF]; norm_num
    have h1t : (p1 true).toReal = 3 / 4 := by simp [p1, twoPointBoolPMF]; norm_num
    have h1f : (p1 false).toReal = 1 / 4 := by simp [p1, twoPointBoolPMF]; norm_num
    rw [h0t, h0f, h1t, h1f, show (3 / 4 : ℝ) / (1 / 4) = 3 by norm_num,
      show (1 / 4 : ℝ) / (3 / 4) = 3⁻¹ by norm_num, Real.log_inv]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  let T : ℕ := 2 * m
  let D : ℕ → Measure Bool := fun t ↦ if t < m then p0.toMeasure else p1.toMeasure
  let g : ℕ → Fin 2 → ℝ := fun t ↦ if t < m then ![s / 4, 3 * s / 4] else ![3 * s / 4, s / 4]
  let σ : ℕ → Fin 2 → ℝ := fun _ _ ↦ 0
  let xStar : ℕ → StdSimplex ℝ (Fin 2) :=
    fun t ↦ if t < m then StdSimplex.single 0 else StdSimplex.single 1
  have hD_prob : ∀ t, IsProbabilityMeasure (D t) := fun t ↦ by
    dsimp [D]; split_ifs <;> exact inferInstance
  have hD_fin : ∀ t, klDiv (D (t + 1)) (D t) ≠ ∞ := fun t ↦ by
    by_cases h1 : t + 1 < m
    · simp only [D, h1, show t < m by omega, ↓reduceIte, klDiv_self]; exact ENNReal.zero_ne_top
    · by_cases h2 : t < m <;> simp only [D, h1, h2, ↓reduceIte, klDiv_self]
      · exact hkl10_fin
      · exact ENNReal.zero_ne_top
  have hdrift_zero : ∀ t, t ≠ m - 1 → klDrift D t = 0 := fun t ht ↦ by
    rw [klDrift_def]; dsimp [D]; split_ifs <;> first | simp [klDiv_self] | omega
  have hdrift_le1 : klDrift D (m - 1) ≤ 1 := by
    rw [klDrift_def]; simp only [D, show ¬ (m - 1 + 1 < m) by omega, ↓reduceIte,
      show m - 1 < m by omega]; exact hkl10_le
  have hpath_le : klDriftPathLength D T ≤ 1 := by
    rw [klDriftPathLength_def, Finset.sum_eq_single (m - 1) (fun t _ ht ↦ by
      simp [hdrift_zero t ht]) (fun h ↦ absurd (Finset.mem_range.mpr (by dsimp [T]; omega)) h)]
    exact (Real.sqrt_le_sqrt (by linarith)).trans_eq Real.sqrt_one
  have hsum_sqrt_le : ∑ t ∈ Finset.range (T - 1), Real.sqrt (klDrift D t) ≤ 1 := by
    rw [Finset.sum_eq_single (m - 1) (fun t _ ht ↦ by simp [hdrift_zero t ht])
      (fun h ↦ absurd (Finset.mem_range.mpr (by dsimp [T]; omega)) h)]
    exact (Real.sqrt_le_sqrt hdrift_le1).trans_eq Real.sqrt_one
  have hexp_loss : ∀ (t : ℕ) (x : StdSimplex ℝ (Fin 2)),
      expectedLoss ell (D t) x = ∑ i : Fin 2, g t i * x.weights i := fun t x ↦ by
    rw [expectedLoss_def, integral_fintype Integrable.of_finite, Fintype.sum_bool, Fin.sum_univ_two]
    by_cases ht : t < m <;>
      · simp only [ht, ↓reduceIte, Bool.false_eq_true, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, D, ell, singleSwitchLinearLoss, g]
        first | (rw [hp0.1, hp0.2]; ring) | (rw [hp1.1, hp1.2]; ring)
  have hg_single : ∀ t i, expectedLoss (singleSwitchLinearLoss s) (D t) (StdSimplex.single i) =
      g t i := fun t i ↦ by
    change expectedLoss ell (D t) (StdSimplex.single i) = g t i
    rw [hexp_loss]; fin_cases i <;> simp [StdSimplex.weights_single]
  have hg_bound : ∀ t i, |g t i| ≤ s := fun t i ↦ by
    rw [← hg_single t i]; exact hbound_any (D t) i
  have hlip_g :
      IsConvexLipschitzLoss Set.univ s (fun t (x : Fin 2 → ℝ) ↦ ∑ i : Fin 2, g t i * x i) :=
    ⟨hs.le, fun t ↦ by have hc := (hconv_any (D t)).2 0; simp only [hg_single] at hc; exact hc⟩
  have hmin : ∀ t, IsMinOn (expectedLoss ell (D t)) Set.univ (xStar t) := fun t x _ ↦ by
    change expectedLoss ell (D t) (xStar t) ≤ expectedLoss ell (D t) x
    rw [hexp_loss, hexp_loss, Fin.sum_univ_two, Fin.sum_univ_two]; have hsum := x.total_fin_two
    by_cases ht : t < m <;>
      · simp only [Fin.isValue, ht, ↓reduceIte, Matrix.cons_val_zero, StdSimplex.weights_single,
          Finsupp.single_eq_same, mul_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, ne_eq,
          one_ne_zero, zero_ne_one, not_false_eq_true, Finsupp.single_eq_of_ne, mul_zero,
          add_zero, zero_add, g, xStar]
        have := x.weights_nonneg 0; have := x.weights_nonneg 1; nlinarith
  have hsubg : ∀ t (x u : StdSimplex ℝ (Fin 2)),
      expectedLoss ell (D t) x - expectedLoss ell (D t) u =
        ∑ i : Fin 2, g t i * (x.weights i - u.weights i) := fun t x u ↦ by
    rw [hexp_loss, hexp_loss, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨D, g, xStar, hD_prob, hD_fin, hpath_le, hsum_sqrt_le, fun t x y ↦ hlip_any (D t) x y,
    hlip_g, hexp_loss, hmin, hsubg, hg_bound, ?_⟩
  intro η hη lam
  let xSeq := tdmdTrajectory (uniformSimplex 2) g σ (fun _ ↦ η) lam
  by_cases hη0 : η = 0
  · subst hη0
    have hx_const : ∀ t, xSeq t = uniformSimplex 2 := fun t ↦ by
      induction t with
      | zero => exact tdmdTrajectory_zero _ _ _ _ _
      | succ t ih => dsimp only [xSeq] at ih ⊢; rw [tdmdTrajectory_succ, ih, tdmdStep_zero_step]
    have hterm : ∀ t : ℕ,
        expectedLoss ell (D t) (xSeq t) - expectedLoss ell (D t) (xStar t) = s / 4 := fun t ↦ by
      rw [hx_const t, hexp_loss, hexp_loss, Fin.sum_univ_two, Fin.sum_univ_two,
        uniformSimplex_weights_apply, uniformSimplex_weights_apply]
      by_cases ht : t < m <;>
        · simp only [ht, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, StdSimplex.weights_single, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
            mul_one, mul_zero, add_zero, zero_add, g, xStar]; norm_num; ring
    rw [Optimization.dynamicRegret_def]
    calc (m : ℝ) * s / 4 ≤ (m : ℝ) * s / 2 := by
          have : (0 : ℝ) ≤ (m : ℝ) * s := mul_nonneg (Nat.cast_nonneg m) hs.le; linarith
      _ = ∑ t ∈ Finset.range (2 * m),
            (expectedLoss ell (D t) (xSeq t) - expectedLoss ell (D t) (xStar t)) := by
          simp only [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul,
            Nat.cast_ofNat]; ring
  · have hη_pos : 0 < η := lt_of_le_of_ne hη (Ne.symm hη0)
    have hx_pos := tdmdTrajectory_weights_pos (uniformSimplex_weights_pos 2) g σ (fun _ ↦ η) lam
    have hlog_le_m : ∀ t ≤ m, twoExpertLogOdds (xSeq t) = -((t : ℝ) * s / 2) * η := fun t ht ↦ by
      induction t with
      | zero => simp [xSeq, twoExpertLogOdds_def, uniformSimplex_weights_apply]
      | succ t ih =>
        have ht_lt : t < m := Nat.lt_of_succ_le ht
        dsimp only [xSeq] at ih ⊢
        rw [tdmdTrajectory_succ, tdmdStep_two_expert_log_odds (hx_pos t), ih ht_lt.le,
          show g t 0 - g t 1 = -s / 2 by simp [g, ht_lt]; ring]
        simp only [σ, sub_self, mul_zero, add_zero, Nat.cast_add, Nat.cast_one]; ring
    have hlog_ge_m : ∀ j : ℕ, twoExpertLogOdds (xSeq (m + j)) =
        -(((m : ℝ) - (j : ℝ)) * s / 2) * η := fun j ↦ by
      induction j with
      | zero => rw [add_zero, Nat.cast_zero, sub_zero]; exact hlog_le_m m le_rfl
      | succ j ih =>
        have hnot : ¬ m + j < m := by omega
        dsimp only [xSeq] at ih ⊢
        rw [show m + (j + 1) = (m + j) + 1 by omega, tdmdTrajectory_succ,
          tdmdStep_two_expert_log_odds (hx_pos (m + j)), ih,
          show g (m + j) 0 - g (m + j) 1 = s / 2 by simp [g, hnot]; ring]
        simp only [σ, sub_self, mul_zero, add_zero, Nat.cast_add, Nat.cast_one]; ring
    have hx_half : ∀ j < m, 1 / 2 ≤ (xSeq (m + j)).weights 0 := fun j hj ↦ by
      refine weight_zero_ge_half_of_logOdds_nonpos (hx_pos (m + j)) ?_
      rw [hlog_ge_m j]; have hjm : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj.le
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
        (div_nonneg (mul_nonneg (sub_nonneg.mpr hjm) hs.le) (by norm_num))) hη_pos.le
    have hreg1 : 0 ≤ ∑ t ∈ Finset.range m,
        (expectedLoss ell (D t) (xSeq t) - expectedLoss ell (D t) (xStar t)) :=
      Finset.sum_nonneg fun t _ ↦ sub_nonneg.mpr (hmin t (Set.mem_univ _))
    have hreg2 : (m : ℝ) * s / 4 ≤ ∑ j ∈ Finset.range m,
        (expectedLoss ell (D (m + j)) (xSeq (m + j)) -
          expectedLoss ell (D (m + j)) (xStar (m + j))) :=
      calc (m : ℝ) * s / 4 = ∑ _j ∈ Finset.range m, (s / 4 : ℝ) := by simp; ring
        _ ≤ _ := Finset.sum_le_sum fun j hj ↦ by
          have hjm := Finset.mem_range.mp hj; have hnot : ¬ m + j < m := by omega
          rw [hexp_loss, hexp_loss, Fin.sum_univ_two, Fin.sum_univ_two]
          have hsum := (xSeq (m + j)).total_fin_two
          simp only [Fin.isValue, hnot, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, StdSimplex.weights_single, ne_eq, zero_ne_one,
            not_false_eq_true, Finsupp.single_eq_of_ne, mul_zero, Finsupp.single_eq_same, mul_one,
            zero_add, g, xStar]
          have := mul_le_mul_of_nonneg_left (hx_half j hjm) (by positivity : 0 ≤ s / 2); nlinarith
    rw [Optimization.dynamicRegret_def, show (2 * m : ℕ) = m + m by ring, Finset.sum_range_add]
    linarith

/-- Single-switch lower bound for every `η ≥ 0` and every trust-decay schedule `lam : ℕ → ℝ`
when `σ ≡ 0`: for any `s ∈ (0, 1]`, there is a `[0, s]`-bounded measurable linear loss `ell` on
`StdSimplex ℝ (Fin 2) × Bool` such that for every `m ≥ 1` (`T = 2 * m`), switching from
`Bernoulli(1/4)` to `Bernoulli(3/4)` at round `m` yields finite KL drift, `S_T ≤ 1`,
`IsConvexLipschitzLoss Set.univ s`, `|g t i| ≤ s`, and
`Optimization.dynamicRegret ... (2 * m) ≥ m * s / 4` for every `η ≥ 0` and `lam : ℕ → ℝ`
(covering both `η = 0` and `η > 0`). -/
theorem tdmd_single_switch_any_eta_regret_lb {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    ∃ ell : StdSimplex ℝ (Fin 2) → Bool → ℝ,
      (∀ x, Measurable (ell x)) ∧ (∀ x z, ell x z ∈ Icc (0 : ℝ) 1) ∧
      (∀ x z, ell x z ∈ Icc (0 : ℝ) s) ∧
      ∀ {m : ℕ}, 1 ≤ m →
        ∃ (D : ℕ → Measure Bool) (g : ℕ → Fin 2 → ℝ) (xStar : ℕ → StdSimplex ℝ (Fin 2)),
          (∀ t, IsProbabilityMeasure (D t)) ∧ (∀ t, klDiv (D (t + 1)) (D t) ≠ ∞) ∧
          klDriftPathLength D (2 * m) ≤ 1 ∧
          (∑ t ∈ Finset.range (2 * m - 1), Real.sqrt (klDrift D t)) ≤ 1 ∧
          (∀ t x y, |expectedLoss ell (D t) x - expectedLoss ell (D t) y| ≤
            s * ∑ i : Fin 2, |x.weights i - y.weights i|) ∧
          IsConvexLipschitzLoss Set.univ s (fun t (x : Fin 2 → ℝ) ↦ ∑ i : Fin 2, g t i * x i) ∧
          (∀ t (x : StdSimplex ℝ (Fin 2)),
            expectedLoss ell (D t) x = ∑ i : Fin 2, g t i * x.weights i) ∧
          (∀ t, IsMinOn (expectedLoss ell (D t)) Set.univ (xStar t)) ∧
          (∀ t (x u : StdSimplex ℝ (Fin 2)),
            expectedLoss ell (D t) x - expectedLoss ell (D t) u =
              ∑ i : Fin 2, g t i * (x.weights i - u.weights i)) ∧
          (∀ t i, |g t i| ≤ s) ∧
          ∀ {η : ℝ}, 0 ≤ η → ∀ (lam : ℕ → ℝ),
            (m : ℝ) * s / 4 ≤ Optimization.dynamicRegret (fun t ↦ expectedLoss ell (D t))
              (tdmdTrajectory (uniformSimplex 2) g (fun _ _ ↦ 0) (fun _ ↦ η) lam)
              xStar (2 * m) := by
  obtain ⟨hm, ho, hms, _, _, _, _⟩ := singleSwitchLinearLoss_props hs hs1
  exact ⟨singleSwitchLinearLoss s, hm, ho, hms,
    fun {_} hm1 ↦ singleSwitchLinearLoss_switch hs hs1 hm1⟩

/-- Counterexample to Corollary 1 (`\label{cor:fi-lower}`, `main.tex:278-285`, Appendix I
`main.tex:1148-1166`): for every `G > 0`, `B ≥ 0`, `α > 0`, and `c > 0`, there exist `T ≥ 1` and a
`[0, 1]`-bounded measurable linear loss `ell` on `StdSimplex ℝ (Fin 2) × Bool` (`G`-Lipschitz
affine expected losses, `|expectedLoss ell μ (single i)| ≤ G`, and `σ ≡ 0` satisfying
`|σ t i| ≤ B`) such that for **every** `η ≥ 0` and **every** `lam : ℕ → ℝ` (and equally every
adaptive `lamAdapt : (ℕ → StdSimplex ℝ (Fin 2) → ℝ) → ℕ → ℝ` in `tdmdSimplexLearner`), there
exists a single-switch sequence `D` with `klDriftPathLength D T ≤ 1 ≤ c √T` incurring regret
`> α √T`, hence `fragilityIndex ell Set.univ (...) α T ≤ ENNReal.ofReal 1 <
ENNReal.ofReal (c √T)`. -/
theorem cor_fi_lower_counterexample :
    ∀ {G B α c : ℝ}, 0 < G → 0 ≤ B → 0 < α → 0 < c →
      ∃ (T : ℕ) (ell : StdSimplex ℝ (Fin 2) → Bool → ℝ),
        1 ≤ T ∧ (∀ x, Measurable (ell x)) ∧ (∀ x z, ell x z ∈ Icc (0 : ℝ) 1) ∧
        (∀ (μ : Measure Bool) [IsProbabilityMeasure μ] (x y : StdSimplex ℝ (Fin 2)),
          |expectedLoss ell μ x - expectedLoss ell μ y| ≤
            G * ∑ i : Fin 2, |x.weights i - y.weights i|) ∧
        (∀ (μ : Measure Bool) [IsProbabilityMeasure μ],
          IsConvexLipschitzLoss Set.univ G (fun _ (x : Fin 2 → ℝ) ↦
            ∑ i : Fin 2, expectedLoss ell μ (StdSimplex.single i) * x i)) ∧
        (∀ (μ : Measure Bool) [IsProbabilityMeasure μ] (x : StdSimplex ℝ (Fin 2)),
          expectedLoss ell μ x =
            ∑ i : Fin 2, expectedLoss ell μ (StdSimplex.single i) * x.weights i) ∧
        (∀ (μ : Measure Bool) [IsProbabilityMeasure μ] (i : Fin 2),
          |expectedLoss ell μ (StdSimplex.single i)| ≤ G) ∧
        (∀ (t : ℕ) (i : Fin 2), |(fun _ _ ↦ (0 : ℝ)) t i| ≤ B) ∧
        (∀ {η : ℝ}, 0 ≤ η → ∀ (lam : ℕ → ℝ),
          (∃ (D : ℕ → Measure Bool) (xStar : ℕ → StdSimplex ℝ (Fin 2)),
            (∀ t, IsProbabilityMeasure (D t)) ∧ (∀ t, klDiv (D (t + 1)) (D t) ≠ ∞) ∧
            klDriftPathLength D T ≤ 1 ∧ klDriftPathLength D T ≤ c * Real.sqrt (T : ℝ) ∧
            (∀ t, IsMinOn (expectedLoss ell (D t)) Set.univ (xStar t)) ∧
            α * Real.sqrt (T : ℝ) < Optimization.dynamicRegret (fun t ↦ expectedLoss ell (D t))
              (tdmdTrajectory (uniformSimplex 2)
                (fun t i ↦ expectedLoss ell (D t) (StdSimplex.single i))
                (fun _ _ ↦ 0) (fun _ ↦ η) lam) xStar T) ∧
          fragilityIndex ell Set.univ (fun f ↦ tdmdTrajectory (uniformSimplex 2)
            (fun t i ↦ f t (StdSimplex.single i)) (fun _ _ ↦ 0) (fun _ ↦ η) lam) α T ≤
            ENNReal.ofReal 1 ∧
          fragilityIndex ell Set.univ (fun f ↦ tdmdTrajectory (uniformSimplex 2)
            (fun t i ↦ f t (StdSimplex.single i)) (fun _ _ ↦ 0) (fun _ ↦ η) lam) α T <
            ENNReal.ofReal (c * Real.sqrt (T : ℝ))) ∧
        (∀ {η : ℝ}, 0 ≤ η → ∀ (lamAdapt : (ℕ → StdSimplex ℝ (Fin 2) → ℝ) → ℕ → ℝ),
          fragilityIndex ell Set.univ
            (tdmdSimplexLearner (fun _ _ ↦ 0) (fun _ ↦ η) lamAdapt) α T ≤ ENNReal.ofReal 1 ∧
          fragilityIndex ell Set.univ
            (tdmdSimplexLearner (fun _ _ ↦ 0) (fun _ ↦ η) lamAdapt) α T <
            ENNReal.ofReal (c * Real.sqrt (T : ℝ))) := by
  intro G B α c hG hB hα hc
  let s : ℝ := min 1 G
  have hs_pos : 0 < s := lt_min zero_lt_one hG
  have hs1 : s ≤ 1 := min_le_left 1 G
  have hsG : s ≤ G := min_le_right 1 G
  obtain ⟨k, hk⟩ := exists_nat_gt (max (1 : ℝ) (max (2 / c) (8 * α / s)))
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
  have hk_gtc : 2 / c < (k : ℝ) :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hk
  have hk_gtα : 8 * α / s < (k : ℝ) :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  let m : ℕ := k ^ 2
  let T : ℕ := 2 * m
  have hm1 : 1 ≤ m := by
    have hk1 : 1 ≤ k := by exact_mod_cast hk_gt1.le
    exact Nat.one_le_pow 2 k hk1
  have hsqrtT_eq : Real.sqrt (T : ℝ) = (k : ℝ) * Real.sqrt 2 := by
    rw [show (T : ℝ) = (k : ℝ) ^ 2 * 2 by dsimp [T, m]; push_cast; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk_pos.le]
  have hsqrt2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hcT_gt1 : 1 < c * Real.sqrt (T : ℝ) := by
    have h2 : 2 < c * (k : ℝ) := by linarith [(div_lt_iff₀ hc).mp hk_gtc]
    have hk_le : (k : ℝ) ≤ Real.sqrt (T : ℝ) := by
      rw [hsqrtT_eq]; exact le_mul_of_one_le_right hk_pos.le hsqrt2_ge1
    nlinarith
  have hm_gt_alpha : α * Real.sqrt (T : ℝ) < (m : ℝ) * s / 4 := by
    have h8 : 8 * α < (k : ℝ) * s := (div_lt_iff₀ hs_pos).mp hk_gtα
    have hsqrt2_le2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hmul := mul_lt_mul_of_pos_left (by nlinarith : α * Real.sqrt 2 < (k : ℝ) * s / 4) hk_pos
    rw [show (k : ℝ) * (α * Real.sqrt 2) = α * Real.sqrt (T : ℝ) by rw [hsqrtT_eq]; ring,
      show (k : ℝ) * ((k : ℝ) * s / 4) = (m : ℝ) * s / 4 by dsimp [m]; push_cast; ring] at hmul
    exact hmul
  let ell := singleSwitchLinearLoss s
  obtain ⟨hell_meas, hell_one, _, hexp_any, hbound_any, hlip_any, hconv_any⟩ :=
    singleSwitchLinearLoss_props hs_pos hs1
  obtain ⟨D, g, xStar, hD, hfin, hpath, _, _, _, hexp, hmin, _, _, hreg⟩ :=
    singleSwitchLinearLoss_switch hs_pos hs1 hm1
  have hg_single : (fun t i ↦ expectedLoss ell (D t) (StdSimplex.single i)) = g := by
    funext t i; rw [hexp t]; fin_cases i <;> simp [StdSimplex.weights_single]
  have hadapt : ∀ {η : ℝ}, 0 ≤ η → ∀ (lamAdapt : (ℕ → StdSimplex ℝ (Fin 2) → ℝ) → ℕ → ℝ),
      (α * Real.sqrt (T : ℝ) < Optimization.dynamicRegret (fun t ↦ expectedLoss ell (D t))
        (tdmdSimplexLearner (fun _ _ ↦ 0) (fun _ ↦ η) lamAdapt
          (fun t ↦ expectedLoss ell (D t))) xStar T) ∧
      fragilityIndex ell Set.univ
        (tdmdSimplexLearner (fun _ _ ↦ 0) (fun _ ↦ η) lamAdapt) α T ≤ ENNReal.ofReal 1 ∧
      fragilityIndex ell Set.univ
        (tdmdSimplexLearner (fun _ _ ↦ 0) (fun _ ↦ η) lamAdapt) α T <
        ENNReal.ofReal (c * Real.sqrt (T : ℝ)) := by
    intro η hη lamAdapt
    let A := tdmdSimplexLearner (fun _ _ ↦ 0) (fun _ ↦ η) lamAdapt
    have hreg_lam : α * Real.sqrt (T : ℝ) <
        Optimization.dynamicRegret (fun t ↦ expectedLoss ell (D t))
          (A (fun t ↦ expectedLoss ell (D t))) xStar T := by
      dsimp [A]; rw [tdmdSimplexLearner_apply, hg_single]
      exact lt_of_lt_of_le hm_gt_alpha (hreg hη (lamAdapt (fun t ↦ expectedLoss ell (D t))))
    have hle1 : fragilityIndex ell Set.univ A α T ≤ ENNReal.ofReal 1 := by
      refine sSup_le ?_; rintro S ⟨r, _, rfl, hr⟩; by_contra! hgt
      have hr1 : (1 : ℝ) < r := by
        by_contra! hr_le; exact absurd hgt (not_lt_of_ge (ENNReal.ofReal_le_ofReal hr_le))
      have hle := hr D hD hfin xStar (fun _ _ ↦ Set.mem_univ _) (fun t _ ↦ hmin t)
        (hpath.trans hr1.le)
      linarith
    exact ⟨hreg_lam, hle1, lt_of_le_of_lt hle1
      ((ENNReal.ofReal_lt_ofReal_iff (lt_trans zero_lt_one hcT_gt1)).mpr hcT_gt1)⟩
  refine ⟨T, ell, by omega, hell_meas, hell_one, ?_, ?_, hexp_any, ?_, ?_, ?_, ?_⟩
  · intro μ _ x y; exact (hlip_any μ x y).trans
      (mul_le_mul_of_nonneg_right hsG (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  · intro μ _; refine ⟨hG.le, fun t ↦ ⟨((hconv_any μ).2 t).1, fun x hx y hy ↦ ?_⟩⟩
    exact (((hconv_any μ).2 t).2 x hx y hy).trans (mul_le_mul_of_nonneg_right hsG (norm_nonneg _))
  · intro μ _ i; exact (hbound_any μ i).trans hsG
  · intro _ _; simpa only [abs_zero] using hB
  · intro η hη lam; obtain ⟨hreg_lam, hfi_le, hfi_lt⟩ := hadapt hη (fun _ ↦ lam)
    exact ⟨⟨D, xStar, hD, hfin, hpath, hpath.trans hcT_gt1.le, hmin, hreg_lam⟩, hfi_le, hfi_lt⟩
  · intro η hη lamAdapt; exact ⟨(hadapt hη lamAdapt).2.1, (hadapt hη lamAdapt).2.2⟩

/-! ### Section 6.2 & Appendix D: KL path-length vs. comparator variation -/

/-- `ℓ₁` comparator path-length `∑_{t < T - 1} ∑_i |xStar_t(i) - xStar_{t+1}(i)|`
on `StdSimplex ℝ (Fin d)`. -/
noncomputable def simplexComparatorVariation {d : ℕ}
    (xStar : ℕ → StdSimplex ℝ (Fin d)) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (T - 1),
    ∑ i : Fin d, |(xStar t).weights i - (xStar (t + 1)).weights i|

/-- Lemma 3, Part 1 (`\label{lem:variation}`, Appendix D): for multivariate Gaussian location
families `D_t = 𝒩(μ_t, Σ)` with fixed positive-definite covariance `Σ`, if `ℓ₁` comparator
movement is controlled by the `Σ⁻¹`-Mahalanobis shift
`∑_i |xStar_t(i) - xStar_{t+1}(i)| ≤ C √⟨μ_t - μ_{t+1}, Σ⁻¹ (μ_t - μ_{t+1})⟩`, then the Gaussian
KL path-length dominates the comparator variation up to `2 C`:
`simplexComparatorVariation xStar T ≤ 2 * C * klDriftPathLength D T`. -/
theorem gaussian_klPathLength_dominates_variation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (μ : ℕ → EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (xStar : ℕ → StdSimplex ℝ (Fin d)) {C : ℝ}
    (hstab : ∀ t : ℕ,
      (∑ i : Fin d, |(xStar t).weights i - (xStar (t + 1)).weights i|) ≤
        C * Real.sqrt (inner ℝ (μ t - μ (t + 1)) (S⁻¹.toEuclideanLin (μ t - μ (t + 1)))))
    (T : ℕ) :
    simplexComparatorVariation xStar T ≤
      2 * C * klDriftPathLength (fun s ↦ multivariateGaussian (μ s) S) T := by
  rw [simplexComparatorVariation, klDriftPathLength_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have hdiv : klDrift (fun s ↦ multivariateGaussian (μ s) S) t / 2 =
      (1 / 4 : ℝ) * inner ℝ (μ t - μ (t + 1)) (S⁻¹.toEuclideanLin (μ t - μ (t + 1))) := by
    rw [gaussian_klDrift_eq μ hS t]; ring
  have hsq : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [show 2 * C * Real.sqrt (klDrift (fun s ↦ multivariateGaussian (μ s) S) t / 2) =
      C * Real.sqrt (inner ℝ (μ t - μ (t + 1)) (S⁻¹.toEuclideanLin (μ t - μ (t + 1)))) by
    rw [hdiv, Real.sqrt_mul (by norm_num), hsq]; ring]
  exact hstab t

private lemma strongConvexOn_sub_min_ge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {m : ℝ} {f : E → ℝ} (hf : StrongConvexOn s m f)
    {xStar y : E} (hxStar : xStar ∈ s) (hy : y ∈ s) (hmin : IsMinOn f s xStar) :
    (m / 2) * ‖y - xStar‖ ^ 2 ≤ f y - f xStar := by
  have hdiff_nonneg : 0 ≤ f y - f xStar := sub_nonneg.mpr (hmin hy)
  by_cases hm : m ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hm (by norm_num))
      (sq_nonneg _)).trans hdiff_nonneg
  · push Not at hm
    by_cases hyx : ‖y - xStar‖ = 0
    · simpa [hyx] using hdiff_nonneg
    · have _hnorm_pos : 0 < ‖y - xStar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hyx)
      let Δ : ℝ := (m / 2) * ‖y - xStar‖ ^ 2
      have _hΔ_pos : 0 < Δ := by positivity
      by_contra! hlt
      let θ : ℝ := min (1 / 2 : ℝ) ((Δ - (f y - f xStar)) / (2 * Δ))
      have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos (sub_pos.mpr hlt) (by positivity))
      have hθ_le : θ ≤ 1 / 2 := min_le_left _ _
      have hθ_lt : θ * Δ < Δ - (f y - f xStar) := by
        have hmul : θ * (2 * Δ) ≤ Δ - (f y - f xStar) :=
          (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
        have : 0 < θ * Δ := by positivity
        linarith
      have ha0 : 0 ≤ 1 - θ := by linarith
      have hmin_le : f xStar ≤ f ((1 - θ) • xStar + θ • y) :=
        hmin (hf.1 hxStar hy ha0 hθ_pos.le (by ring))
      have hsc := hf.2 hxStar hy ha0 hθ_pos.le (by ring)
      rw [norm_sub_rev xStar y, smul_eq_mul, smul_eq_mul] at hsc
      have hdiv : (1 - θ) * Δ ≤ f y - f xStar :=
        le_of_mul_le_mul_left (by dsimp [Δ]; linarith) hθ_pos
      linarith

/-- Lemma 3, Part 1 (`\label{lem:variation}`, Appendix D `main.tex:1030`), derived from
`μ_sc`-strong convexity of `f_t` on `StdSimplex ℝ (Fin d)` and Lipschitzness of loss differences
`(f t x - f t y) - (f (t + 1) x - f (t + 1) y)` in the `Σ⁻¹`-Mahalanobis shift
`√⟨μ_t - μ_{t+1}, Σ⁻¹ (μ_t - μ_{t+1})⟩`: the induced minimizer sequence `xStar_t` satisfies
the comparator-stability bound with `C = d ^ 2 * L / μ_sc`, whence
`simplexComparatorVariation xStar T ≤ 2 * ((d : ℝ) ^ 2 * L / μ_sc) * klDriftPathLength D T`. -/
theorem gaussian_klPathLength_dominates_variation_of_stronglyConvex
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (μ : ℕ → EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (f : ℕ → (Fin d → ℝ) → ℝ) (xStar : ℕ → StdSimplex ℝ (Fin d))
    {μ_sc L : ℝ} (hμ_sc : 0 < μ_sc) (hL : 0 ≤ L)
    (hf_sc : ∀ t : ℕ, StrongConvexOn
      (Set.range (fun p : StdSimplex ℝ (Fin d) ↦ (p.weights : Fin d → ℝ))) μ_sc (f t))
    (hmin : ∀ t : ℕ, IsMinOn (f t)
      (Set.range (fun p : StdSimplex ℝ (Fin d) ↦ (p.weights : Fin d → ℝ)))
      ((xStar t).weights : Fin d → ℝ))
    (hdiff_lip : ∀ t : ℕ, ∀ x y : StdSimplex ℝ (Fin d),
      |(f t x.weights - f t y.weights) - (f (t + 1) x.weights - f (t + 1) y.weights)| ≤
        L * (∑ i : Fin d, |x.weights i - y.weights i|) *
          Real.sqrt (inner ℝ (μ t - μ (t + 1)) (S⁻¹.toEuclideanLin (μ t - μ (t + 1)))))
    (T : ℕ) :
    simplexComparatorVariation xStar T ≤
      2 * ((d : ℝ) ^ 2 * L / μ_sc) *
        klDriftPathLength (fun s ↦ multivariateGaussian (μ s) S) T := by
  refine gaussian_klPathLength_dominates_variation μ hS xStar (fun t ↦ ?_) T
  let u : Fin d → ℝ := (xStar t).weights
  let v : Fin d → ℝ := (xStar (t + 1)).weights
  let l1 : ℝ := ∑ i : Fin d, |(xStar t).weights i - (xStar (t + 1)).weights i|
  let Δ : ℝ := Real.sqrt (inner ℝ (μ t - μ (t + 1)) (S⁻¹.toEuclideanLin (μ t - μ (t + 1))))
  have hsc_t := strongConvexOn_sub_min_ge (hf_sc t) ⟨xStar t, rfl⟩ ⟨xStar (t + 1), rfl⟩ (hmin t)
  have hsc_t1 :=
    strongConvexOn_sub_min_ge (hf_sc (t + 1)) ⟨xStar (t + 1), rfl⟩ ⟨xStar t, rfl⟩ (hmin (t + 1))
  rw [norm_sub_rev u v] at hsc_t1
  have hquad : μ_sc * ‖v - u‖ ^ 2 ≤ (f t v - f t u) - (f (t + 1) v - f (t + 1) u) := by
    change (μ_sc / 2) * ‖v - u‖ ^ 2 ≤ f t v - f t u at hsc_t
    change (μ_sc / 2) * ‖v - u‖ ^ 2 ≤ f (t + 1) u - f (t + 1) v at hsc_t1; linarith
  have hdiff := hdiff_lip t (xStar (t + 1)) (xStar t)
  rw [show (∑ i : Fin d, |(xStar (t + 1)).weights i - (xStar t).weights i|) = l1 from
    Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _] at hdiff
  have hquad_ub : μ_sc * ‖v - u‖ ^ 2 ≤ L * l1 * Δ := hquad.trans (le_trans (le_abs_self _) hdiff)
  have hl1_le_d : l1 ≤ (d : ℝ) * ‖v - u‖ :=
    calc l1 = ∑ i : Fin d, ‖(v - u) i‖ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, Pi.sub_apply, abs_sub_comm]
      _ ≤ ∑ _i : Fin d, ‖v - u‖ := Finset.sum_le_sum fun i _ ↦ norm_le_pi_norm (v - u) i
      _ = (d : ℝ) * ‖v - u‖ := by simp [Finset.sum_const, nsmul_eq_mul]
  by_cases hl1_zero : l1 = 0
  · change l1 ≤ _
    rw [hl1_zero]; have : 0 ≤ Δ := Real.sqrt_nonneg _; positivity
  · have hl1_pos : 0 < l1 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Ne.symm hl1_zero)
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      by_contra! hd0; have := mul_nonpos_of_nonpos_of_nonneg hd0 (norm_nonneg (v - u)); linarith
    have hsq_le : (l1 / (d : ℝ)) ^ 2 ≤ ‖v - u‖ ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hl1_pos.le hd_pos.le) ((div_le_iff₀' hd_pos).mpr hl1_le_d) 2
    have hmul_le : μ_sc * (l1 / (d : ℝ)) ^ 2 ≤ L * l1 * Δ :=
      (mul_le_mul_of_nonneg_left hsq_le hμ_sc.le).trans hquad_ub
    rw [show μ_sc * (l1 / (d : ℝ)) ^ 2 = l1 * (μ_sc * l1 / (d : ℝ) ^ 2) by ring,
      show L * l1 * Δ = l1 * (L * Δ) by ring] at hmul_le
    have hstep1 := le_of_mul_le_mul_left hmul_le hl1_pos
    have hstep2 : μ_sc * l1 ≤ (d : ℝ) ^ 2 * (L * Δ) := by
      linarith [(div_le_iff₀ (sq_pos_of_pos hd_pos)).mp hstep1]
    exact ((le_div_iff₀' hμ_sc).mpr hstep2).trans_eq (by ring)

/-- Lemma 3, Part 2 (`\label{lem:variation}`, Appendix D): for every `T ≥ 2` and `M : ℝ`, there
exist a Gaussian location sequence `D_t = 𝒩(μ_t, I)` on `EuclideanSpace ℝ (Fin 1)` with finite
stepwise KL divergence and a `[0, 1]`-bounded measurable loss `ell` whose induced expected losses
`f_t(x) = expectedLoss ell (D_t) x = fRaw_t(x)` satisfy `IsConvexLipschitzLoss Set.univ 1 fRaw`
and `1`-`ℓ₁`-Lipschitzness on `StdSimplex ℝ (Fin 2)` and admit the unique minimizer
`xStar_t = StdSimplex.single 0` (so `simplexComparatorVariation xStar T = 0`), while
`klDriftPathLength D T ≥ M`. -/
theorem exists_klPathLength_large_variation_zero {T : ℕ} (hT : 2 ≤ T) (M : ℝ) :
    ∃ (D : ℕ → Measure (EuclideanSpace ℝ (Fin 1)))
      (ell : StdSimplex ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (f : ℕ → StdSimplex ℝ (Fin 2) → ℝ)
      (fRaw : ℕ → (Fin 2 → ℝ) → ℝ)
      (xStar : ℕ → StdSimplex ℝ (Fin 2)),
      (∀ t, IsProbabilityMeasure (D t)) ∧
      (∀ t, klDiv (D (t + 1)) (D t) ≠ ∞) ∧
      (∀ x, Measurable (ell x)) ∧
      (∀ x z, ell x z ∈ Icc (0 : ℝ) 1) ∧
      (∀ t x, f t x = expectedLoss ell (D t) x) ∧
      (∀ t (x : StdSimplex ℝ (Fin 2)), f t x = fRaw t x.weights) ∧
      IsConvexLipschitzLoss Set.univ 1 fRaw ∧
      (∀ t x y, |f t x - f t y| ≤ 1 * ∑ i : Fin 2, |x.weights i - y.weights i|) ∧
      (∀ t, IsMinOn (f t) Set.univ (xStar t) ∧
        ∀ y : StdSimplex ℝ (Fin 2), IsMinOn (f t) Set.univ y → y = xStar t) ∧
      simplexComparatorVariation xStar T = 0 ∧
      M ≤ klDriftPathLength D T := by
  let a : ℝ := 2 * max M 1
  let v : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ a
  let μ : ℕ → EuclideanSpace ℝ (Fin 1) := fun t ↦ if Even t then 0 else v
  let S : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hS : S.PosDef := Matrix.PosDef.one
  let D : ℕ → Measure (EuclideanSpace ℝ (Fin 1)) := fun t ↦ multivariateGaussian (μ t) S
  let wFn : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ if (0 : ℝ) < z (0 : Fin 1) then 1 else 1 / 2
  have hw_meas : Measurable wFn :=
    Measurable.ite
      (measurableSet_lt measurable_const
        (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).measurable)
      measurable_const measurable_const
  have hw_mem : ∀ z, wFn z ∈ Icc (1 / 2 : ℝ) 1 := fun z ↦ by
    dsimp [wFn]; split_ifs <;> constructor <;> norm_num
  let ell : StdSimplex ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → ℝ := fun x z ↦ wFn z * x.weights 1
  let c : ℕ → ℝ := fun t ↦ ∫ z, wFn z ∂(D t)
  let f : ℕ → StdSimplex ℝ (Fin 2) → ℝ := fun t x ↦ expectedLoss ell (D t) x
  let fRaw : ℕ → (Fin 2 → ℝ) → ℝ := fun t w ↦ c t * w 1
  have hD_prob : ∀ t, IsProbabilityMeasure (D t) := fun _ ↦ inferInstance
  have hw_int : ∀ t, Integrable wFn (D t) := fun t ↦
    Integrable.of_mem_Icc (1 / 2) 1 hw_meas.aemeasurable (ae_of_all _ hw_mem)
  have hc_ge : ∀ t, (1 / 2 : ℝ) ≤ c t := fun t ↦ by
    have hconst : (1 / 2 : ℝ) = ∫ _z, (1 / 2 : ℝ) ∂(D t) := by
      rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
    rw [hconst]
    exact integral_mono (integrable_const (1 / 2 : ℝ)) (hw_int t) fun z ↦ (hw_mem z).1
  have hc_le : ∀ t, c t ≤ 1 := fun t ↦ by
    have hconst : ∫ _z, (1 : ℝ) ∂(D t) = 1 := by
      rw [integral_const, smul_eq_mul, probReal_univ, mul_one]
    rw [← hconst]
    exact integral_mono (hw_int t) (integrable_const (1 : ℝ)) fun z ↦ (hw_mem z).2
  have hf_eq : ∀ t (x : StdSimplex ℝ (Fin 2)), f t x = fRaw t x.weights := fun t x ↦ by
    dsimp only [f, fRaw, c]
    rw [expectedLoss_def]
    dsimp only [ell]
    exact integral_mul_const (x.weights 1) wFn
  refine ⟨D, ell, f, fRaw, fun _ ↦ StdSimplex.single 0, hD_prob,
    fun t ↦ klDiv_multivariateGaussian_ne_top (m₁ := μ (t + 1)) (m₂ := μ t) hS hS,
    fun x ↦ hw_meas.mul measurable_const,
    fun x z ↦ ⟨mul_nonneg (by linarith [(hw_mem z).1]) (x.weights_nonneg 1),
      (mul_le_mul_of_nonneg_right (hw_mem z).2 (x.weights_nonneg 1)).trans
        (by simpa only [one_mul] using x.weights_apply_le_one 1)⟩,
    fun _ _ ↦ rfl, hf_eq, ?_, ?_, ?_, by simp [simplexComparatorVariation], ?_⟩
  · refine ⟨zero_le_one, fun t ↦ ⟨({
        toFun := fRaw t
        map_add' := fun u v ↦ by dsimp only [fRaw]; simp only [Pi.add_apply]; ring
        map_smul' := fun r u ↦ by
          dsimp only [fRaw]; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
      } : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).convexOn convex_univ, fun x _ y _ ↦ ?_⟩⟩
    have hc0 : 0 ≤ c t := by linarith [hc_ge t]
    calc |fRaw t x - fRaw t y|
        = |c t * (x - y) 1| := by dsimp only [fRaw]; rw [Pi.sub_apply, mul_sub]
      _ = c t * ‖(x - y) 1‖ := by rw [abs_mul, abs_of_nonneg hc0, ← Real.norm_eq_abs]
      _ ≤ 1 * ‖x - y‖ :=
          mul_le_mul (hc_le t) (norm_le_pi_norm (x - y) 1) (norm_nonneg _) zero_le_one
  · intro t x y
    rw [hf_eq t x, hf_eq t y]
    have hc0 : 0 ≤ c t := by linarith [hc_ge t]
    calc |fRaw t x.weights - fRaw t y.weights|
        = |c t * (x.weights 1 - y.weights 1)| := by dsimp only [fRaw]; rw [mul_sub]
      _ = c t * |x.weights 1 - y.weights 1| := by rw [abs_mul, abs_of_nonneg hc0]
      _ ≤ 1 * |x.weights 1 - y.weights 1| := mul_le_mul_of_nonneg_right (hc_le t) (abs_nonneg _)
      _ ≤ 1 * ∑ i : Fin 2, |x.weights i - y.weights i| :=
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun i _ ↦ abs_nonneg (x.weights i - y.weights i))
              (Finset.mem_univ (1 : Fin 2))) zero_le_one
  · intro t
    have hc_pos : 0 < c t := by linarith [hc_ge t]
    have hf0 : f t (StdSimplex.single 0) = 0 := by
      rw [hf_eq t _]
      dsimp only [fRaw]
      simp [StdSimplex.weights_single]
    have hmin0 : IsMinOn (f t) Set.univ (StdSimplex.single 0) := fun y _ ↦ by
      change f t (StdSimplex.single 0) ≤ f t y
      rw [hf0, hf_eq t y]; exact mul_nonneg hc_pos.le (y.weights_nonneg 1)
    refine ⟨hmin0, fun y hy ↦ ?_⟩
    have hy_le : f t y ≤ 0 := (hy (Set.mem_univ (StdSimplex.single 0))).trans_eq hf0
    rw [hf_eq t y] at hy_le
    have hy1_le : y.weights 1 ≤ 0 := nonpos_of_mul_nonpos_right hy_le hc_pos
    have hy1 : y.weights 1 = 0 := le_antisymm hy1_le (y.weights_nonneg 1)
    have hsum := y.total_fin_two
    have hy0 : y.weights 0 = 1 := by linarith
    ext i
    fin_cases i
    · simp [hy0, StdSimplex.weights_single]
    · simp [hy1, StdSimplex.weights_single]
  · have hv_norm_sq : ‖v‖ ^ 2 = a ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [v, Real.norm_eq_abs, sq_abs]
    have hone_lin : S⁻¹.toEuclideanLin v = v := by ext i; simp [S, Matrix.toEuclideanLin]
    have hinner_step : ∀ t : ℕ,
        inner ℝ (μ t - μ (t + 1)) (S⁻¹.toEuclideanLin (μ t - μ (t + 1))) = a ^ 2 := fun t ↦ by
      by_cases hev : Even t
      · simp only [μ, hev, Nat.even_add_one.not.mpr (not_not.mpr hev), ↓reduceIte, zero_sub,
          map_neg, inner_neg_left, inner_neg_right, neg_neg, hone_lin,
          real_inner_self_eq_norm_sq, hv_norm_sq]
      · simp only [μ, hev, Nat.even_add_one.mpr hev, ↓reduceIte, sub_zero, hone_lin,
          real_inner_self_eq_norm_sq, hv_norm_sq]
    have ha_pos : 0 < a := by have := lt_of_lt_of_le zero_lt_one (le_max_right M 1); linarith
    have hstep : ∀ t ∈ Finset.range (T - 1),
        Real.sqrt (klDrift (fun s ↦ multivariateGaussian (μ s) S) t / 2) = a / 2 := fun t _ ↦ by
      rw [gaussian_klDrift_eq μ hS t, hinner_step t,
        show (1 / 2 : ℝ) * a ^ 2 / 2 = (a / 2) ^ 2 by ring]
      exact Real.sqrt_sq (by positivity)
    rw [klDriftPathLength_def, Finset.sum_congr rfl hstep, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    have hT1 : (1 : ℝ) ≤ ((T - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ T - 1)
    have ha_ge : 2 * M ≤ a := by have := le_max_left M 1; linarith
    nlinarith

/-- Lemma 3, Part 3 (`\label{lem:variation}`, Appendix D): for every `M : ℝ`, choosing horizon
`T = Nat.ceil M + 2` yields a stationary distribution sequence `D_t ≡ δ_0` (so
`klDiv (D (t + 1)) (D t) ≠ ∞` and `klDriftPathLength D T = 0`) and alternating linear losses
`f_t(x) = fRaw_t(x)` satisfying `IsConvexLipschitzLoss Set.univ 1 fRaw` and `1`-`ℓ₁`-Lipschitzness
on `StdSimplex ℝ (Fin 2)` whose unique minimizers `xStar_t` alternate between `e_0` and `e_1`,
incurring `ℓ₁` comparator path-length `≥ M`. -/
theorem exists_klPathLength_zero_variation_large (M : ℝ) :
    ∃ (T : ℕ) (D : ℕ → Measure ℝ)
      (f : ℕ → StdSimplex ℝ (Fin 2) → ℝ)
      (fRaw : ℕ → (Fin 2 → ℝ) → ℝ)
      (xStar : ℕ → StdSimplex ℝ (Fin 2)),
      2 ≤ T ∧
      (∀ t, IsProbabilityMeasure (D t)) ∧
      (∀ t, D t = D 0) ∧
      (∀ t, klDiv (D (t + 1)) (D t) ≠ ∞) ∧
      (∀ t (x : StdSimplex ℝ (Fin 2)), f t x = fRaw t x.weights) ∧
      IsConvexLipschitzLoss Set.univ 1 fRaw ∧
      (∀ t x y, |f t x - f t y| ≤ 1 * ∑ i : Fin 2, |x.weights i - y.weights i|) ∧
      (∀ t, IsMinOn (f t) Set.univ (xStar t) ∧
        ∀ y : StdSimplex ℝ (Fin 2), IsMinOn (f t) Set.univ y → y = xStar t) ∧
      klDriftPathLength D T = 0 ∧
      M ≤ simplexComparatorVariation xStar T := by
  let T : ℕ := Nat.ceil M + 2
  let D : ℕ → Measure ℝ := fun _ ↦ Measure.dirac 0
  let fRaw : ℕ → (Fin 2 → ℝ) → ℝ := fun t w ↦ if Even t then w 1 else w 0
  let f : ℕ → StdSimplex ℝ (Fin 2) → ℝ := fun t x ↦ fRaw t x.weights
  let xStar : ℕ → StdSimplex ℝ (Fin 2) :=
    fun t ↦ if Even t then StdSimplex.single 0 else StdSimplex.single 1
  refine ⟨T, D, f, fRaw, xStar, by omega, fun _ ↦ inferInstance, fun _ ↦ rfl,
    fun _ ↦ by dsimp only [D]; rw [klDiv_self]; exact ENNReal.zero_ne_top,
    fun _ _ ↦ rfl, ?_, ?_, ?_,
    by dsimp only [D]; simp [klDriftPathLength_def, klDrift_def], ?_⟩
  · refine ⟨zero_le_one, fun t ↦ ?_⟩
    by_cases hev : Even t
    · refine ⟨({
          toFun := fRaw t
          map_add' := fun u v ↦ by dsimp only [fRaw]; simp [hev]
          map_smul' := fun r u ↦ by dsimp only [fRaw]; simp [hev]
        } : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).convexOn convex_univ, fun x _ y _ ↦ ?_⟩
      have h1 : |fRaw t x - fRaw t y| = ‖(x - y) 1‖ := by
        simp only [fRaw, hev, ↓reduceIte, Real.norm_eq_abs, Pi.sub_apply]
      rw [h1, one_mul]; exact norm_le_pi_norm (x - y) 1
    · refine ⟨({
          toFun := fRaw t
          map_add' := fun u v ↦ by dsimp only [fRaw]; simp [hev]
          map_smul' := fun r u ↦ by dsimp only [fRaw]; simp [hev]
        } : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).convexOn convex_univ, fun x _ y _ ↦ ?_⟩
      have h1 : |fRaw t x - fRaw t y| = ‖(x - y) 0‖ := by
        simp only [fRaw, hev, ↓reduceIte, Real.norm_eq_abs, Pi.sub_apply]
      rw [h1, one_mul]; exact norm_le_pi_norm (x - y) 0
  · intro t x y
    rw [one_mul, Fin.sum_univ_two]
    by_cases hev : Even t <;> simp only [f, fRaw, hev, ↓reduceIte]
    · linarith [abs_nonneg (x.weights 0 - y.weights 0)]
    · linarith [abs_nonneg (x.weights 1 - y.weights 1)]
  · intro t
    by_cases hev : Even t
    · have hf0 : f t (StdSimplex.single 0) = 0 := by
        simp only [f, fRaw, hev, ↓reduceIte, StdSimplex.weights_single,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      have hmin : IsMinOn (f t) Set.univ (xStar t) := fun y _ ↦ by
        change f t (xStar t) ≤ f t y
        have hx : xStar t = StdSimplex.single 0 := by simp only [xStar, hev, ↓reduceIte]
        have hy_eq : f t y = y.weights 1 := by simp only [f, fRaw, hev, ↓reduceIte]
        rw [hx, hf0, hy_eq]
        exact y.weights_nonneg 1
      refine ⟨hmin, fun y hy ↦ ?_⟩
      have hy1_le : y.weights 1 ≤ 0 := by
        have h1 : f t y ≤ 0 := (hy (Set.mem_univ (StdSimplex.single 0))).trans_eq hf0
        simpa only [f, fRaw, hev, ↓reduceIte] using h1
      have hy1 : y.weights 1 = 0 := le_antisymm hy1_le (y.weights_nonneg 1)
      have hsum := y.total_fin_two
      have hy0 : y.weights 0 = 1 := by linarith
      simp only [xStar, hev, ↓reduceIte]
      ext i
      fin_cases i
      · simp [hy0, StdSimplex.weights_single]
      · simp [hy1, StdSimplex.weights_single]
    · have hf1 : f t (StdSimplex.single 1) = 0 := by
        simp only [f, fRaw, hev, ↓reduceIte, StdSimplex.weights_single,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      have hmin : IsMinOn (f t) Set.univ (xStar t) := fun y _ ↦ by
        change f t (xStar t) ≤ f t y
        have hx : xStar t = StdSimplex.single 1 := by simp only [xStar, hev, ↓reduceIte]
        have hy_eq : f t y = y.weights 0 := by simp only [f, fRaw, hev, ↓reduceIte]
        rw [hx, hf1, hy_eq]
        exact y.weights_nonneg 0
      refine ⟨hmin, fun y hy ↦ ?_⟩
      have hy0_le : y.weights 0 ≤ 0 := by
        have h1 : f t y ≤ 0 := (hy (Set.mem_univ (StdSimplex.single 1))).trans_eq hf1
        simpa only [f, fRaw, hev, ↓reduceIte] using h1
      have hy0 : y.weights 0 = 0 := le_antisymm hy0_le (y.weights_nonneg 0)
      have hsum := y.total_fin_two
      have hy1 : y.weights 1 = 1 := by linarith
      simp only [xStar, hev, ↓reduceIte]
      ext i
      fin_cases i
      · simp [hy0, StdSimplex.weights_single]
      · simp [hy1, StdSimplex.weights_single]
  · have hstep_two : ∀ t ∈ Finset.range (T - 1),
        (2 : ℝ) ≤ ∑ i : Fin 2,
          |((if Even t then StdSimplex.single (R := ℝ) (0 : Fin 2)
              else StdSimplex.single (1 : Fin 2)).weights i) -
           ((if Even (t + 1) then StdSimplex.single (R := ℝ) (0 : Fin 2)
              else StdSimplex.single (1 : Fin 2)).weights i)| := fun t _ ↦ by
      rw [Fin.sum_univ_two]; by_cases hev : Even t
      · simp only [hev, Nat.even_add_one.not.mpr (not_not.mpr hev), ↓reduceIte,
          StdSimplex.weights_single]; norm_num
      · simp only [hev, Nat.even_add_one.mpr hev, ↓reduceIte, StdSimplex.weights_single]; norm_num
    calc M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
      _ ≤ ((T - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : Nat.ceil M ≤ T - 1)
      _ ≤ ∑ _t ∈ Finset.range (T - 1), (2 : ℝ) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; nlinarith
      _ ≤ simplexComparatorVariation xStar T := Finset.sum_le_sum hstep_two

end Papers.arxiv_2510_15222
