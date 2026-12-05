module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eloy Mosig, Andrea Agazzi, Dario Trevisan,
   "Quantitative convergence of trained single layer neural networks to Gaussian processes",
   arXiv:2509.24544 (v1), https://arxiv.org/abs/2509.24544. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24544.Counterexamples
public import Papers.arxiv_2509_24544.LinearConvergence
public import Papers.arxiv_2509_24544.QuasiMainConvergence

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Main Quantitative GP Convergence Theorem and Polynomial-Time Wide-Limit Corollary

Main quantitative $2$-Wasserstein convergence theorem (`\label{thm:main}`, Theorem 3.4),
polynomial-time wide-limit convergence corollary (`\label{rem:time}`, Remark 3.5), and concrete
intended-domain joint instantiation in `arXiv:2509.24544v1`, proved under standard Lean axioms:

1. **Main convergence theorem**: `main_convergence` and its isometric
   `EuclideanSpace ℝ (Fin 1)` companion `main_convergence_euclid`, combining the nonlinear-to-linear
   lazy-training bound (`quasi_main_convergence`, Proposition 3.6) with the linear-to-GP bound
   (`linear_test_wasserstein_two_sq_le_add_tail`, Proposition 3.7) via the squared $2$-Wasserstein
   triangle inequality (`wasserstein_two_sq_triangle_le`).
2. **Polynomial-time wide-limit corollary**:
   `tendsto_wasserstein_shallowNet_gpTestLaw_sq_of_polyTime` and
   `tendsto_wasserstein_shallowNet_gpTestLaw_of_polyTime`, proving quantitative convergence
   $\mathcal{W}_2(f(x; \theta_{t(n_1)}), G_{t(n_1)}(x)) \to 0$ as $n_1 \to \infty$ along any
   polynomial training-time horizon $0 \le t(n_1) \le C_t n_1^k$ by choosing $r = 32 k + 8 \ge 5$
   and invoking `eventually_isOverparametrizedRegime`.
3. **Intended-domain joint witness**: `cos_two_points_main_convergence_witness`, instantiating all
   main-theorem hypotheses jointly on `(Real.cos, -Real.sin)` over two distinct training inputs
   `𝒳₂ = ![0, ![1]]`, target vector `y = ![1, -1]`, and non-training test input `x = ![1 / 2]`.

## Source correspondence

- `versione_finale.tex` (`arXiv:2509.24544v1`):
  - Theorem 3.4 (`\label{thm:main}`, lines 696–706, proof lines 1946–1955):
    `main_convergence`, `main_convergence_euclid`.
  - Remark 3.5 (`\label{rem:time}`, lines 708–721):
    `tendsto_wasserstein_shallowNet_gpTestLaw_sq_of_polyTime`,
    `tendsto_wasserstein_shallowNet_gpTestLaw_of_polyTime`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2509_24544

section MainTheorem

private lemma one_add_sq_le_two_mul_one_add_pow_eight {t : ℝ} (ht : 0 ≤ t) :
    1 + t ^ 2 ≤ 2 * (1 + t ^ 8) := by
  rcases le_total t 1 with ht1 | ht1
  · have : t ^ 2 ≤ 1 := by nlinarith [sq_nonneg t]
    linarith [pow_nonneg ht 8]
  · have ht8 : t ^ 2 ≤ t ^ 8 := pow_le_pow_right₀ ht1 (by omega)
    linarith [pow_nonneg ht 8]

private lemma isProbabilityMeasure_map_linearizedNet_linParamFlow {n₀ n₁ n : ℕ} {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (x : EuclideanSpace ℝ (Fin n₀))
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : 0 ≤ t) :
    IsProbabilityMeasure ((gaussianInitMeasure n₀ n₁).map
      (fun θ₀ ↦ linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t))) :=
  { measure_univ := by
      have hm :=
        (memLp_linearizedNet_linParamFlow_two (n₁ := n₁) hΦ x 𝒳 y ht).aestronglyMeasurable
      rw [Measure.map_apply_of_aemeasurable hm.aemeasurable .univ, Set.preimage_univ,
        measure_univ] }

/-- Quantitative squared $2$-Wasserstein bound between the trained shallow neural network and the
limiting Gaussian process: under `1 ≤ n₀`, bounded-Lipschitz activation regularity
`IsBoundedLipActivation Φ Φ'`, positive definiteness `0 < symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)`,
and `5 ≤ r`, for each test point `x` there exist `a₁, a₂ > 0` independent of `n₁` and `t` such that
whenever `IsOverparametrizedRegime Φ Φ' 𝒳 y n₁ r` holds and `0 ≤ t`,
$$\mathcal{W}_2^2\bigl(f(x; \theta_t), G_t(x)\bigr) \le
r \left(\frac{a_1 \log n_1}{(\lambda_{\min}^\infty)^3 n_1 n_0} +
\frac{a_2 n_0}{(\lambda_{\min}^\infty)^r n_1^{r / 4}} (1 + t^8)\right).$$ -/
theorem main_convergence {n₀ n : ℕ} (hn₀ : 1 ≤ n₀) {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (hlam : 0 < symmLamMin (limitingNTKMatrix Φ Φ' 𝒳))
    (x : EuclideanSpace ℝ (Fin n₀)) {r : ℝ} (hr : 5 ≤ r) :
    ∃ a₁ a₂ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ ∀ {n₁ : ℕ},
      IsOverparametrizedRegime Φ Φ' 𝒳 y n₁ r → ∀ {t : ℝ}, 0 ≤ t →
        TauCeti.wassersteinEDist 2
          ((gaussianInitMeasure n₀ n₁).map
            (fun θ₀ ↦ shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ t)))
          (gpTestLaw Φ Φ' 𝒳 y t x) ^ (2 : ℝ) ≤
        ENNReal.ofReal (r * (a₁ * Real.log (n₁ : ℝ) /
            ((symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)) ^ 3 * (n₁ : ℝ) * (n₀ : ℝ)) +
          a₂ * (n₀ : ℝ) /
            ((symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)) ^ r * (n₁ : ℝ) ^ (r / 4)) *
            (1 + t ^ 8))) := by
  set lam := symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)
  obtain ⟨α₁, α₂, hα₁_pos, hα₂_pos, hquasi⟩ :=
    quasi_main_convergence hn₀ hΦ 𝒳 y hlam x hr
  let p : ℕ := Nat.ceil r
  have hp_ge_one : 1 ≤ p := Nat.ceil_pos.mpr (by linarith)
  obtain ⟨C_bar, C_tail, hC_bar_pos, hC_tail_pos, hlin⟩ :=
    linear_test_wasserstein_two_sq_le_add_tail hΦ x hlam y (p := p) hp_ge_one
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast hn₀
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr_pos : 0 < r := by linarith
  let β₁ : ℝ := 2 * C_bar * lam ^ 3 * (n₀ : ℝ) / (r * Real.log 2)
  let β₂ : ℝ := 4 * C_tail * lam ^ r / (r * (n₀ : ℝ) * lam ^ p)
  have hβ₁_pos : 0 < β₁ := by positivity
  have hβ₂_pos : 0 < β₂ := by positivity
  refine ⟨2 * α₁ + β₁, 2 * α₂ + β₂, by positivity, by positivity, fun {n₁} hover {t} ht ↦ ?_⟩
  let μ_f := (gaussianInitMeasure n₀ n₁).map
    (fun θ₀ ↦ shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ t))
  let μ_lin := (gaussianInitMeasure n₀ n₁).map
    (fun θ₀ ↦ linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t))
  let μ_G := gpTestLaw Φ Φ' 𝒳 y t x
  have : IsProbabilityMeasure μ_lin :=
    isProbabilityMeasure_map_linearizedNet_linParamFlow hΦ x 𝒳 y ht
  have htri := wasserstein_two_sq_triangle_le μ_f μ_lin μ_G
  have hq := hquasi hover ht
  have hl := hlin hover.one_le_n₁ ht
  have hsum : TauCeti.wassersteinEDist 2 μ_f μ_G ^ (2 : ℝ) ≤
      ENNReal.ofReal (2 * (r * (α₁ * Real.log (n₁ : ℝ) / (lam ^ 3 * (n₁ : ℝ) * (n₀ : ℝ)) +
          α₂ * (n₀ : ℝ) / (lam ^ r * (n₁ : ℝ) ^ (r / 4)) * (1 + t ^ 8))) +
        2 * (C_bar / (n₁ : ℝ) +
          C_tail * (1 + t ^ 2) / (lam ^ p * (n₁ : ℝ) ^ ((p : ℝ) / 2)))) := by
    refine htri.trans ?_
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    have hq_nn : 0 ≤ r * (α₁ * Real.log (n₁ : ℝ) / (lam ^ 3 * (n₁ : ℝ) * (n₀ : ℝ)) +
        α₂ * (n₀ : ℝ) / (lam ^ r * (n₁ : ℝ) ^ (r / 4)) * (1 + t ^ 8)) := by
      have hn₁_ge_two : (2 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hover.hn₁
      have hlog_nn : 0 ≤ Real.log (n₁ : ℝ) := (Real.log_pos (by linarith)).le
      positivity
    have hl_nn : 0 ≤ C_bar / (n₁ : ℝ) +
        C_tail * (1 + t ^ 2) / (lam ^ p * (n₁ : ℝ) ^ ((p : ℝ) / 2)) := by
      have : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast hover.one_le_n₁
      positivity
    calc 2 * TauCeti.wassersteinEDist 2 μ_f μ_lin ^ (2 : ℝ) +
          2 * TauCeti.wassersteinEDist 2 μ_lin μ_G ^ (2 : ℝ)
        ≤ ENNReal.ofReal 2 * ENNReal.ofReal (r * (α₁ * Real.log (n₁ : ℝ) /
              (lam ^ 3 * (n₁ : ℝ) * (n₀ : ℝ)) +
            α₂ * (n₀ : ℝ) / (lam ^ r * (n₁ : ℝ) ^ (r / 4)) * (1 + t ^ 8))) +
          ENNReal.ofReal 2 * ENNReal.ofReal (C_bar / (n₁ : ℝ) +
            C_tail * (1 + t ^ 2) / (lam ^ p * (n₁ : ℝ) ^ ((p : ℝ) / 2))) := by
          rw [← h2]; gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
            ← ENNReal.ofReal_add (mul_nonneg zero_le_two hq_nn) (mul_nonneg zero_le_two hl_nn)]
  refine hsum.trans (ENNReal.ofReal_le_ofReal ?_)
  have hn₁_ge_two : (2 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hover.hn₁
  have hn₁_ge_one : (1 : ℝ) ≤ (n₁ : ℝ) := by linarith
  have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := by linarith
  have hlog_ge : Real.log 2 ≤ Real.log (n₁ : ℝ) := Real.log_le_log zero_lt_two hn₁_ge_two
  have hbar_le : 2 * (C_bar / (n₁ : ℝ)) ≤
      r * (β₁ * Real.log (n₁ : ℝ) / (lam ^ 3 * (n₁ : ℝ) * (n₀ : ℝ))) := by
    have h1 : 1 ≤ Real.log (n₁ : ℝ) / Real.log 2 := (one_le_div hlog2_pos).mpr hlog_ge
    calc 2 * (C_bar / (n₁ : ℝ))
        = (2 * C_bar / (n₁ : ℝ)) * 1 := by ring
      _ ≤ (2 * C_bar / (n₁ : ℝ)) * (Real.log (n₁ : ℝ) / Real.log 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = r * (β₁ * Real.log (n₁ : ℝ) / (lam ^ 3 * (n₁ : ℝ) * (n₀ : ℝ))) := by
          dsimp only [β₁]
          field_simp [hr_pos.ne', hlog2_pos.ne', hlam.ne', hn₁_pos.ne', hn₀_pos.ne']
  have hp_exp : r / 4 ≤ (p : ℝ) / 2 := by
    have hceil : r ≤ (p : ℝ) := Nat.le_ceil r
    linarith
  have hrpow_le : (n₁ : ℝ) ^ (r / 4) ≤ (n₁ : ℝ) ^ ((p : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hn₁_ge_one hp_exp
  have hrpow_pos : 0 < (n₁ : ℝ) ^ (r / 4) := Real.rpow_pos_of_pos hn₁_pos _
  have htail_le : 2 * (C_tail * (1 + t ^ 2) / (lam ^ p * (n₁ : ℝ) ^ ((p : ℝ) / 2))) ≤
      r * (β₂ * (n₀ : ℝ) / (lam ^ r * (n₁ : ℝ) ^ (r / 4)) * (1 + t ^ 8)) := by
    have h1 : 2 * (C_tail * (1 + t ^ 2) / (lam ^ p * (n₁ : ℝ) ^ ((p : ℝ) / 2))) ≤
        2 * (C_tail * (2 * (1 + t ^ 8)) / (lam ^ p * (n₁ : ℝ) ^ (r / 4))) := by
      have ht2 := one_add_sq_le_two_mul_one_add_pow_eight ht
      gcongr
    refine h1.trans_eq ?_
    dsimp only [β₂]
    have hlam_r_pos : 0 < lam ^ r := Real.rpow_pos_of_pos hlam r
    field_simp [hr_pos.ne', hn₀_pos.ne', hlam.ne', hlam_r_pos.ne', hrpow_pos.ne']
    ring
  have hsplit : r * ((2 * α₁ + β₁) * Real.log (n₁ : ℝ) / (lam ^ 3 * (n₁ : ℝ) * (n₀ : ℝ)) +
        (2 * α₂ + β₂) * (n₀ : ℝ) / (lam ^ r * (n₁ : ℝ) ^ (r / 4)) * (1 + t ^ 8)) =
      2 * (r * (α₁ * Real.log (n₁ : ℝ) / (lam ^ 3 * (n₁ : ℝ) * (n₀ : ℝ)) +
          α₂ * (n₀ : ℝ) / (lam ^ r * (n₁ : ℝ) ^ (r / 4)) * (1 + t ^ 8))) +
        r * (β₁ * Real.log (n₁ : ℝ) / (lam ^ 3 * (n₁ : ℝ) * (n₀ : ℝ))) +
        r * (β₂ * (n₀ : ℝ) / (lam ^ r * (n₁ : ℝ) ^ (r / 4)) * (1 + t ^ 8)) := by ring
  linarith

/-- Isometric `EuclideanSpace ℝ (Fin 1)` companion of `main_convergence` stated against
`gpTestLawEuclid`. -/
theorem main_convergence_euclid {n₀ n : ℕ} (hn₀ : 1 ≤ n₀) {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (hlam : 0 < symmLamMin (limitingNTKMatrix Φ Φ' 𝒳))
    (x : EuclideanSpace ℝ (Fin n₀)) {r : ℝ} (hr : 5 ≤ r) :
    ∃ a₁ a₂ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ ∀ {n₁ : ℕ},
      IsOverparametrizedRegime Φ Φ' 𝒳 y n₁ r → ∀ {t : ℝ}, 0 ≤ t →
        TauCeti.wassersteinEDist 2
          ((gaussianInitMeasure n₀ n₁).map (fun θ₀ ↦
            ProbabilityTheory.euclideanSpaceFinOneEquiv
              (shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ t))))
          (gpTestLawEuclid Φ Φ' 𝒳 y t x) ^ (2 : ℝ) ≤
        ENNReal.ofReal (r * (a₁ * Real.log (n₁ : ℝ) /
            ((symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)) ^ 3 * (n₁ : ℝ) * (n₀ : ℝ)) +
          a₂ * (n₀ : ℝ) /
            ((symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)) ^ r * (n₁ : ℝ) ^ (r / 4)) *
            (1 + t ^ 8))) := by
  obtain ⟨a₁, a₂, ha₁_pos, ha₂_pos, hmain⟩ := main_convergence hn₀ hΦ 𝒳 y hlam x hr
  refine ⟨a₁, a₂, ha₁_pos, ha₂_pos, fun {n₁} hover {t} ht ↦ ?_⟩
  have hf_ae :=
    (memLp_shallowNet_paramFlow_two (n₁ := n₁) hΦ x 𝒳 y ht).aestronglyMeasurable.aemeasurable
  have hmap : (gaussianInitMeasure n₀ n₁).map (fun θ₀ ↦
        ProbabilityTheory.euclideanSpaceFinOneEquiv
          (shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ t))) =
      ((gaussianInitMeasure n₀ n₁).map
        (fun θ₀ ↦ shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ t))).map
          ProbabilityTheory.euclideanSpaceFinOneEquiv :=
    (AEMeasurable.map_map_of_aemeasurable
      ProbabilityTheory.euclideanSpaceFinOneEquiv.continuous.measurable.aemeasurable hf_ae).symm
  rw [hmap, wassersteinEDist_gpTestLawEuclid]
  exact hmain hover ht

end MainTheorem

section PolynomialTimeHorizon

private lemma tendsto_log_div_natCast_atTop :
    Tendsto (fun n₁ : ℕ ↦ Real.log (n₁ : ℝ) / (n₁ : ℝ)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
  simpa only [Real.rpow_one, Function.comp_def] using h.comp tendsto_natCast_atTop_atTop

/-- Squared $2$-Wasserstein wide-limit convergence along polynomial training horizons: for any
polynomial training-time schedule $0 \le t(n_1) \le C_t n_1^k$, the squared $2$-Wasserstein
distance between $f(x; \theta_{t(n_1)})$ and $G_{t(n_1)}(x)$ converges to $0$ as
$n_1 \to \infty$. -/
theorem tendsto_wasserstein_shallowNet_gpTestLaw_sq_of_polyTime {n₀ n : ℕ} (hn₀ : 1 ≤ n₀)
    {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (hlam : 0 < symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)) (x : EuclideanSpace ℝ (Fin n₀))
    {t : ℕ → ℝ} {C_t : ℝ} {k : ℕ} (ht_nn : ∀ n₁, 0 ≤ t n₁)
    (ht_poly : ∀ n₁, 1 ≤ n₁ → t n₁ ≤ C_t * (n₁ : ℝ) ^ k) :
    Tendsto (fun n₁ : ℕ ↦
      TauCeti.wassersteinEDist 2
        ((gaussianInitMeasure n₀ n₁).map
          (fun θ₀ ↦ shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ (t n₁))))
        (gpTestLaw Φ Φ' 𝒳 y (t n₁) x) ^ (2 : ℝ)) atTop (𝓝 0) := by
  let r : ℝ := 32 * (k : ℝ) + 8
  have hr : 5 ≤ r := by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨N₀, hN₀⟩ := eventually_isOverparametrizedRegime hn₀ hΦ 𝒳 y hlam hr
  obtain ⟨a₁, a₂, ha₁_pos, ha₂_pos, hmain⟩ := main_convergence hn₀ hΦ 𝒳 y hlam x hr
  set lam := symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)
  have hlam_r_pos : 0 < lam ^ r := Real.rpow_pos_of_pos hlam r
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast hn₀
  have hCt8_nn : 0 ≤ C_t ^ 8 := by
    rw [show C_t ^ 8 = (C_t ^ 4) ^ 2 by ring]; exact sq_nonneg _
  let B : ℕ → ℝ := fun n₁ ↦
    r * (a₁ / (lam ^ 3 * (n₀ : ℝ)) * (Real.log (n₁ : ℝ) / (n₁ : ℝ)) +
      a₂ * (n₀ : ℝ) * (1 + C_t ^ 8) / lam ^ r * (n₁ : ℝ) ^ (-2 : ℝ))
  have hB_tendsto : Tendsto B atTop (𝓝 0) := by
    have h1 : Tendsto (fun n₁ : ℕ ↦
        a₁ / (lam ^ 3 * (n₀ : ℝ)) * (Real.log (n₁ : ℝ) / (n₁ : ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_log_div_natCast_atTop.const_mul (a₁ / (lam ^ 3 * (n₀ : ℝ)))
    have h2 : Tendsto (fun n₁ : ℕ ↦
        a₂ * (n₀ : ℝ) * (1 + C_t ^ 8) / lam ^ r * (n₁ : ℝ) ^ (-2 : ℝ)) atTop (𝓝 0) := by
      have hrp := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp
        tendsto_natCast_atTop_atTop
      simpa using hrp.const_mul (a₂ * (n₀ : ℝ) * (1 + C_t ^ 8) / lam ^ r)
    simpa [B] using (h1.add h2).const_mul r
  have hB_ofReal : Tendsto (fun n₁ : ℕ ↦ ENNReal.ofReal (B n₁)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hB_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB_ofReal
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [Filter.eventually_ge_atTop (max N₀ 2)] with n₁ hn₁
  have hover : IsOverparametrizedRegime Φ Φ' 𝒳 y n₁ r := hN₀ n₁ ((le_max_left _ _).trans hn₁)
  refine (hmain hover (ht_nn n₁)).trans (ENNReal.ofReal_le_ofReal ?_)
  have hn₁_ge_one : 1 ≤ n₁ := by omega
  have hn₁_real_ge_one : (1 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hn₁_ge_one
  have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := by positivity
  have ht_pow : (t n₁) ^ 8 ≤ C_t ^ 8 * (n₁ : ℝ) ^ (8 * k) := by
    calc (t n₁) ^ 8 ≤ (C_t * (n₁ : ℝ) ^ k) ^ 8 :=
          pow_le_pow_left₀ (ht_nn n₁) (ht_poly n₁ hn₁_ge_one) 8
      _ = C_t ^ 8 * (n₁ : ℝ) ^ (8 * k) := by rw [mul_pow, ← pow_mul, mul_comm k 8]
  have h1_t8 : 1 + (t n₁) ^ 8 ≤ (1 + C_t ^ 8) * (n₁ : ℝ) ^ (8 * k) := by
    have hk_ge : (1 : ℝ) ≤ (n₁ : ℝ) ^ (8 * k) := one_le_pow₀ hn₁_real_ge_one
    nlinarith
  have hr4_eq : r / 4 = 8 * (k : ℝ) + 2 := by dsimp [r]; ring
  have hdiv_le : (1 + (t n₁) ^ 8) / (n₁ : ℝ) ^ (r / 4) ≤
      (1 + C_t ^ 8) * (n₁ : ℝ) ^ (-2 : ℝ) := by
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hn₁_pos _), hr4_eq, mul_assoc]
    have hexp : (n₁ : ℝ) ^ (-2 : ℝ) * (n₁ : ℝ) ^ (8 * (k : ℝ) + 2) = (n₁ : ℝ) ^ (8 * k) := by
      rw [← Real.rpow_add hn₁_pos, show (-2 : ℝ) + (8 * (k : ℝ) + 2) = ((8 * k : ℕ) : ℝ) by
        push_cast; ring, Real.rpow_natCast]
    rw [hexp]; exact h1_t8
  have hterm1 : a₁ * Real.log (n₁ : ℝ) / (lam ^ 3 * (n₁ : ℝ) * (n₀ : ℝ)) =
      a₁ / (lam ^ 3 * (n₀ : ℝ)) * (Real.log (n₁ : ℝ) / (n₁ : ℝ)) := by ring
  have hterm2 : a₂ * (n₀ : ℝ) / (lam ^ r * (n₁ : ℝ) ^ (r / 4)) * (1 + (t n₁) ^ 8) ≤
      a₂ * (n₀ : ℝ) * (1 + C_t ^ 8) / lam ^ r * (n₁ : ℝ) ^ (-2 : ℝ) := by
    calc a₂ * (n₀ : ℝ) / (lam ^ r * (n₁ : ℝ) ^ (r / 4)) * (1 + (t n₁) ^ 8)
        = (a₂ * (n₀ : ℝ) / lam ^ r) * ((1 + (t n₁) ^ 8) / (n₁ : ℝ) ^ (r / 4)) := by ring
      _ ≤ (a₂ * (n₀ : ℝ) / lam ^ r) * ((1 + C_t ^ 8) * (n₁ : ℝ) ^ (-2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv_le (by positivity)
      _ = a₂ * (n₀ : ℝ) * (1 + C_t ^ 8) / lam ^ r * (n₁ : ℝ) ^ (-2 : ℝ) := by ring
  dsimp only [B]
  rw [hterm1]
  exact mul_le_mul_of_nonneg_left (add_le_add_right hterm2 _) (by positivity)

/-- Wide-limit $2$-Wasserstein convergence along polynomial training horizons:
$\mathcal{W}_2(f(x; \theta_{t(n_1)}), G_{t(n_1)}(x)) \to 0$ as $n_1 \to \infty$ whenever
$0 \le t(n_1) \le C_t n_1^k$. -/
theorem tendsto_wasserstein_shallowNet_gpTestLaw_of_polyTime {n₀ n : ℕ} (hn₀ : 1 ≤ n₀)
    {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (hlam : 0 < symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)) (x : EuclideanSpace ℝ (Fin n₀))
    {t : ℕ → ℝ} {C_t : ℝ} {k : ℕ} (ht_nn : ∀ n₁, 0 ≤ t n₁)
    (ht_poly : ∀ n₁, 1 ≤ n₁ → t n₁ ≤ C_t * (n₁ : ℝ) ^ k) :
    Tendsto (fun n₁ : ℕ ↦
      TauCeti.wassersteinEDist 2
        ((gaussianInitMeasure n₀ n₁).map
          (fun θ₀ ↦ shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ (t n₁))))
        (gpTestLaw Φ Φ' 𝒳 y (t n₁) x)) atTop (𝓝 0) := by
  have hsq := tendsto_wasserstein_shallowNet_gpTestLaw_sq_of_polyTime
    hn₀ hΦ 𝒳 y hlam x ht_nn ht_poly
  have hcont : Continuous (fun z : ℝ≥0∞ ↦ z ^ (1 / 2 : ℝ)) :=
    ENNReal.continuous_rpow_const
  have h0 : (0 : ℝ≥0∞) ^ (1 / 2 : ℝ) = 0 := ENNReal.zero_rpow_of_pos (by positivity)
  have hcomp := (hcont.tendsto 0).comp hsq
  rw [h0] at hcomp
  refine hcomp.congr fun n₁ ↦ ?_
  dsimp only [Function.comp_def]
  rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by ring, ENNReal.rpow_one]

end PolynomialTimeHorizon

section IntendedDomainWitness

/-- Concrete intended-domain joint non-vacuity witness for `main_convergence` and
`tendsto_wasserstein_shallowNet_gpTestLaw_of_polyTime`: smooth trigonometric activation
`(Real.cos, -Real.sin)`, two distinct training inputs `𝒳₂ = ![0, ![1]]`, non-zero labels
`y = ![1, -1]`, and non-training test input `x = ![1 / 2]`. -/
theorem cos_two_points_main_convergence_witness :
    let 𝒳₂ : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![(0 : EuclideanSpace ℝ (Fin 1)), WithLp.toLp 2 ![(1 : ℝ)]]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), -1]
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 / 2 : ℝ)]
    IsBoundedLipActivation Real.cos (-Real.sin) ∧
    0 < symmLamMin (limitingNTKMatrix Real.cos (-Real.sin) 𝒳₂) ∧
    (∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ n₁ : ℕ, N₀ ≤ n₁ →
      IsOverparametrizedRegime Real.cos (-Real.sin) 𝒳₂ y n₁ 5) ∧
    (∃ a₁ a₂ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ ∀ {n₁ : ℕ},
      IsOverparametrizedRegime Real.cos (-Real.sin) 𝒳₂ y n₁ 5 → ∀ {t : ℝ}, 0 ≤ t →
        TauCeti.wassersteinEDist 2
          ((gaussianInitMeasure 1 n₁).map
            (fun θ₀ ↦ shallowNet Real.cos x (paramFlow Real.cos (-Real.sin) 𝒳₂ y θ₀ t)))
          (gpTestLaw Real.cos (-Real.sin) 𝒳₂ y t x) ^ (2 : ℝ) ≤
        ENNReal.ofReal (5 * (a₁ * Real.log (n₁ : ℝ) /
            ((symmLamMin (limitingNTKMatrix Real.cos (-Real.sin) 𝒳₂)) ^ 3 * (n₁ : ℝ) * 1) +
          a₂ * 1 /
            ((symmLamMin (limitingNTKMatrix Real.cos (-Real.sin) 𝒳₂)) ^ (5 : ℝ) *
              (n₁ : ℝ) ^ ((5 : ℝ) / 4)) * (1 + t ^ 8)))) ∧
    Tendsto (fun n₁ : ℕ ↦
      TauCeti.wassersteinEDist 2
        ((gaussianInitMeasure 1 n₁).map
          (fun θ₀ ↦ shallowNet Real.cos x
            (paramFlow Real.cos (-Real.sin) 𝒳₂ y θ₀ (n₁ : ℝ))))
        (gpTestLaw Real.cos (-Real.sin) 𝒳₂ y (n₁ : ℝ) x)) atTop (𝓝 0) := by
  intro 𝒳₂ y x
  have hΦ := isBoundedLipActivation_cos
  have hlam : 0 < symmLamMin (limitingNTKMatrix Real.cos (-Real.sin) 𝒳₂) :=
    symmLamMin_limitingNTKMatrix_cos_two_points_pos
  obtain ⟨N₀, hN₀⟩ :=
    eventually_isOverparametrizedRegime (Nat.le_refl 1) hΦ 𝒳₂ y hlam (le_refl (5 : ℝ))
  refine ⟨hΦ, hlam, ⟨max N₀ 2, le_max_right _ _, fun n₁ hn₁ ↦ hN₀ n₁ ((le_max_left _ _).trans hn₁)⟩,
    ?_, ?_⟩
  · simpa only [Nat.cast_one] using
      main_convergence (Nat.le_refl 1) hΦ 𝒳₂ y hlam x (le_refl (5 : ℝ))
  · exact tendsto_wasserstein_shallowNet_gpTestLaw_of_polyTime (Nat.le_refl 1) hΦ 𝒳₂ y hlam x
      (C_t := 1) (k := 1) (fun n₁ ↦ Nat.cast_nonneg n₁) (fun n₁ _ ↦ by simp)

end IntendedDomainWitness

end Papers.arxiv_2509_24544
