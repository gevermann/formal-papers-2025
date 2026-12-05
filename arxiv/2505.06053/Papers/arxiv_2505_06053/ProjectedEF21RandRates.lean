module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rustem Islamov, Yarden As, Ilyas Fatkhullin,
   "Safe-EF: Error Feedback for Nonsmooth Constrained Optimization", arXiv:2505.06053 (v1),
   https://arxiv.org/abs/2505.06053v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06053.ProjectedEF21Rand
import Mathlib.Probability.Independence.InfinitePi

/-!
# Expectation Convergence Rates for Randomized Projected-EF21

Formalization of the expected Lyapunov recursion, Theorem C.1 in
expectation, mutually independent seed wrappers, and Bernoulli intended-domain convergence witness
for randomized `Projected-EF21` (`arXiv:2505.06053v1`, Appendix C), building on
`ProjectedEF21Rand.lean` inside `namespace Papers.arxiv_2505_06053`:

1. **Expected Lyapunov recursion & Theorem C.1** (`projEF21Rand_lyapunov_step_le`,
   `projEF21Rand_lyapunov_iter_le`, `projEF21Rand_smooth_convex_convergence`,
   `projEF21Rand_smooth_convex_convergence_min`).
2. **Mutual-independence wrappers & Bernoulli witness**
   (`projEF21Rand_smooth_convex_convergence_of_iIndepFun`,
   `projEF21Rand_smooth_convex_convergence_min_of_iIndepFun`,
   `exists_projEF21Rand_bernoulli_convergence`).

Source (`main.tex`, lines 683–689 & 741–758): `\label{thm:Proj_EF21}`. Errata: see
`README.md#formalization-notes` for Theorem C.1's omitted $\exp(-\delta T / 4)\Lambda_0$
term, worker-averaged $V_0$ vs. $\|g^0 - \nabla f(x^0)\|^2$, and the small-$\Lambda_0$
($\max\{0, \log(\cdot)\}$ / $\min\{\Lambda_0, \cdot\}$) regime.
-/

@[expose] public section

open Finset BigOperators MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2505_06053

section RandRates

variable {Ω α E : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-! ### 1. Expected Lyapunov recursion and convergence theorems -/

private lemma projEF21Rand_step_coeff_nonneg {γ δ L : ℝ} (hγ : 0 < γ) (hδ : δ ∈ Set.Ioc 0 1)
    (hL : 0 ≤ L) (hγL : γ ≤ δ / (2 * Real.sqrt 6 * L)) :
    0 ≤ (2 * γ)⁻¹ - L / 2 - 6 * γ * L ^ 2 / δ ^ 2 := by
  have hδ_pos := hδ.1; set u : ℝ := γ * L
  have hmul : γ * (2 * Real.sqrt 6 * L) ≤ δ := by
    rcases eq_or_lt_of_le hL with rfl | _
    · simp [hδ_pos.le]
    · exact (le_div_iff₀ (by positivity)).mp hγL
  have hsqrt6_ge_one : (1 : ℝ) ≤ Real.sqrt 6 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hu_nonneg : 0 ≤ u := mul_nonneg hγ.le hL; have hu_half : u ≤ 1 / 2 := by nlinarith [hδ.2]
  have hsq : 24 * u ^ 2 ≤ δ ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * Real.sqrt 6 * u)
      (by linarith : 2 * Real.sqrt 6 * u ≤ δ) 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)] at h1; norm_num at h1; linarith
  have hquad_half : 12 * u ^ 2 / δ ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hδ_pos)]; linarith
  rw [show (2 * γ)⁻¹ - L / 2 - 6 * γ * L ^ 2 / δ ^ 2 =
      (1 - u - 12 * u ^ 2 / δ ^ 2) / (2 * γ) by dsimp [u]; field_simp [hγ.ne', hδ_pos.ne']; ring]
  exact div_nonneg (by linarith) (by positivity)

/-- **One-step expected Lyapunov recursion for randomized Projected-EF21**:
under $L_i$-smoothness, convex distributed average, $0 < \gamma \le \frac{\delta}{2 \sqrt{6} L}$,
and $\lambda \in [0, \delta / 4]$,
$\mathbb{E}[\Lambda_{t+1}] \le (1 - \lambda)\mathbb{E}[\Lambda_t] +
  \frac{\lambda^2 R_{\mathcal{X}}^2}{\gamma}$. -/
theorem projEF21Rand_lyapunov_step_le {n : ℕ} (hn : 0 < n) {γ δ RX lam : ℝ} {X : Set E}
    (hX : Convex ℝ X) (hX_closed : IsClosed X) {proj : E → E} (hproj : IsEuclideanProjOn X proj)
    (hproj_meas : Measurable proj) {C : α → Fin n → E → E}
    (hC_meas : ∀ j, Measurable (fun p : α × E ↦ C p.1 j p.2)) {L : Fin n → ℝ}
    {f : Fin n → E → ℝ} {gradF : Fin n → E → E}
    (hf : ∀ j, IsLSmoothOn X (L j) (f j) (gradF j))
    (hfAvg_conv : ∀ x ∈ X, ∀ y ∈ X,
      distAverage n f x + ⟪(n : ℝ)⁻¹ • ∑ i : Fin n, gradF i x, y - x⟫_ℝ ≤ distAverage n f y)
    (hf_meas : ∀ j, Measurable (f j)) (hgrad_meas : ∀ j, Measurable (gradF j))
    {s0 : EF21State n E} (hx0 : s0.x ∈ X) {xStar : E} (hxStar : xStar ∈ X)
    (hRX : ∀ x ∈ X, ‖x - xStar‖ ≤ RX) {ξ : ℕ → Ω → α} (hξ_meas : ∀ k, Measurable (ξ k))
    {P : Measure Ω} [IsProbabilityMeasure P] (h_indep : ∀ t, IndepFun (ξ t)
      (fun ω ↦ ef21StateToProd (projEF21RandIter n γ proj C gradF s0 ξ ω t)) P)
    (hC : ∀ t i, IsRandContractiveCompressor δ (fun ω ↦ C (ξ t ω) i) P) (hγ : 0 < γ)
    (hγL : γ ≤ δ / (2 * Real.sqrt 6 * projEF21QuadMeanL n L)) (hlam : lam ∈ Set.Icc 0 (δ / 4))
    (t : ℕ) :
    let s := projEF21RandIter n γ proj C gradF s0 ξ
    (∫ ω, projEF21Lyapunov n γ δ f gradF xStar (s ω (t + 1)) ∂P) ≤
      (1 - lam) * (∫ ω, projEF21Lyapunov n γ δ f gradF xStar (s ω t) ∂P) +
        lam ^ 2 * RX ^ 2 / γ := by
  intro s
  have hδ : δ ∈ Set.Ioc 0 1 := (hC t ⟨0, hn⟩).1; have hδ_pos := hδ.1
  have hlam01 : lam ∈ Set.Icc 0 1 := ⟨hlam.1, by linarith [hlam.2, hδ.2]⟩
  set Lbar : ℝ := projEF21QuadMeanL n L
  have hf_int : ∀ k, Integrable (fun ω ↦ distAverage n f (s ω k).x - distAverage n f xStar) P :=
    fun k ↦ integrable_distAverage_sub_projEF21RandIter n hn γ hproj hproj_meas hC_meas hf
      hfAvg_conv hf_meas hgrad_meas hx0 hxStar hRX hξ_meas (P := P) k
  have hV_int : ∀ k, Integrable (fun ω ↦ projEF21Distortion gradF (s ω k)) P := fun k ↦
    (integrable_projEF21RandIter_distortion hX_closed hproj hproj_meas hC_meas hf hgrad_meas hx0
      hRX hξ_meas h_indep hC k).2
  have hdx_int := integrable_projEF21RandIter_step_diff_sq n γ hproj hproj_meas hC_meas
    hgrad_meas hx0 hRX hξ_meas (P := P) t
  dsimp only at hdx_int
  have hpt : ∀ ω : Ω, distAverage n f (s ω (t + 1)).x - distAverage n f xStar ≤
      (1 - lam) * (distAverage n f (s ω t).x - distAverage n f xStar) + lam ^ 2 * RX ^ 2 / γ +
        γ / 2 * projEF21Distortion gradF (s ω t) -
        ((2 * γ)⁻¹ - Lbar / 2) * ‖(s ω (t + 1)).x - (s ω t).x‖ ^ 2 := fun ω ↦ by
    have hxt := projEF21RandIter_x_mem hproj n γ C gradF hx0 ξ ω t
    have hdesc := projEF21_one_step_descent hn hX hproj (C (ξ t ω)) hf hfAvg_conv hxt hxStar hγ
      hlam01
    dsimp only at hdesc
    have hsucc_s : projEF21Step n γ proj (C (ξ t ω)) gradF (s ω t) = s ω (t + 1) := rfl
    rw [hsucc_s] at hdesc
    have hlam_sq : lam ^ 2 * ‖(s ω t).x - xStar‖ ^ 2 / γ ≤ lam ^ 2 * RX ^ 2 / γ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hRX _ hxt) 2) (sq_nonneg lam)) hγ.le
    dsimp only [Lbar]; linarith
  have h12 : Integrable (fun ω ↦
      (1 - lam) * (distAverage n f (s ω t).x - distAverage n f xStar) + lam ^ 2 * RX ^ 2 / γ) P :=
    ((hf_int t).const_mul (1 - lam)).add (integrable_const _)
  have h123 : Integrable (fun ω ↦
      (1 - lam) * (distAverage n f (s ω t).x - distAverage n f xStar) + lam ^ 2 * RX ^ 2 / γ +
        γ / 2 * projEF21Distortion gradF (s ω t)) P := h12.add ((hV_int t).const_mul (γ / 2))
  have hsub : Integrable (fun ω ↦
      (1 - lam) * (distAverage n f (s ω t).x - distAverage n f xStar) + lam ^ 2 * RX ^ 2 / γ +
        γ / 2 * projEF21Distortion gradF (s ω t) -
        ((2 * γ)⁻¹ - Lbar / 2) * ‖(s ω (t + 1)).x - (s ω t).x‖ ^ 2) P :=
    h123.sub (hdx_int.const_mul _)
  have hdesc_int := integral_mono (hf_int (t + 1)) hsub hpt
  rw [integral_sub h123 (hdx_int.const_mul _), integral_add h12 ((hV_int t).const_mul _),
    integral_add ((hf_int t).const_mul _) (integrable_const _), integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one, smul_eq_mul, one_mul] at hdesc_int
  have hdist_scaled := mul_le_mul_of_nonneg_left
    (projEF21Rand_distortion_step_le hn hX_closed hproj hproj_meas hC_meas hf hgrad_meas hx0 hRX
      hξ_meas h_indep hC t) (by positivity : 0 ≤ 2 * γ / δ)
  have hdrop : 0 ≤ ((2 * γ)⁻¹ - Lbar / 2 - 6 * γ * Lbar ^ 2 / δ ^ 2) *
      ∫ ω, ‖(s ω (t + 1)).x - (s ω t).x‖ ^ 2 ∂P :=
    mul_nonneg (projEF21Rand_step_coeff_nonneg hγ hδ (projEF21QuadMeanL_nonneg n L) hγL)
      (integral_nonneg fun _ ↦ sq_nonneg _)
  have hV_le : γ / 2 * (∫ ω, projEF21Distortion gradF (s ω t) ∂P) +
        2 * γ / δ * ((1 - δ / 2) * ∫ ω, projEF21Distortion gradF (s ω t) ∂P) ≤
      (1 - lam) * ((2 * γ / δ) * ∫ ω, projEF21Distortion gradF (s ω t) ∂P) := by
    rw [show γ / 2 * (∫ ω, projEF21Distortion gradF (s ω t) ∂P) +
          2 * γ / δ * ((1 - δ / 2) * ∫ ω, projEF21Distortion gradF (s ω t) ∂P) =
        (1 - δ / 4) * ((2 * γ / δ) * ∫ ω, projEF21Distortion gradF (s ω t) ∂P) by
      field_simp [hδ_pos.ne']; ring]
    exact mul_le_mul_of_nonneg_right (by linarith [hlam.2]) (mul_nonneg (by positivity)
      (integral_nonneg fun ω ↦ projEF21Distortion_nonneg gradF (s ω t)))
  have hdx_eq : (2 * γ / δ) * (3 * Lbar ^ 2 / δ * ∫ ω, ‖(s ω (t + 1)).x - (s ω t).x‖ ^ 2 ∂P) =
      (6 * γ * Lbar ^ 2 / δ ^ 2) * ∫ ω, ‖(s ω (t + 1)).x - (s ω t).x‖ ^ 2 ∂P := by ring
  have hlyap : ∀ k, (∫ ω, projEF21Lyapunov n γ δ f gradF xStar (s ω k) ∂P) =
      (∫ ω, distAverage n f (s ω k).x - distAverage n f xStar ∂P) +
        2 * γ / δ * ∫ ω, projEF21Distortion gradF (s ω k) ∂P := fun k ↦ by
    simp_rw [projEF21Lyapunov_def]; rw [integral_add (hf_int k) ((hV_int k).const_mul _),
      integral_const_mul]
  have hlyap_t := hlyap t; have hlyap_succ := hlyap (t + 1)
  dsimp only [s, Lbar] at hdesc_int hdist_scaled hdrop hdx_eq hV_le hlyap_t hlyap_succ ⊢
  rw [hlyap_succ, hlyap_t]; linarith

/-- **Unrolled expected Lyapunov recursion for randomized Projected-EF21**:
for any $T : \mathbb{N}$ and $\lambda \in [0, \delta / 4]$,
1. $\mathbb{E}[f(x^T) - f(x_*)] \le \mathbb{E}[\Lambda_T]$,
2. $\mathbb{E}[\Lambda_T] \le (1 - \lambda)^T \Lambda_0 +
   \frac{\lambda R_{\mathcal{X}}^2}{\gamma}$, and
3. when $f(x_*) \le f(x^0)$, $(1 - \lambda)^T \Lambda_0 +
   \frac{\lambda R_{\mathcal{X}}^2}{\gamma} \le \exp(-\lambda T) \Lambda_0 +
   \frac{\lambda R_{\mathcal{X}}^2}{\gamma}$. -/
theorem projEF21Rand_lyapunov_iter_le {n : ℕ} (hn : 0 < n) {γ δ RX lam : ℝ} {X : Set E}
    (hX : Convex ℝ X) (hX_closed : IsClosed X) {proj : E → E} (hproj : IsEuclideanProjOn X proj)
    (hproj_meas : Measurable proj) {C : α → Fin n → E → E}
    (hC_meas : ∀ j, Measurable (fun p : α × E ↦ C p.1 j p.2)) {L : Fin n → ℝ}
    {f : Fin n → E → ℝ} {gradF : Fin n → E → E}
    (hf : ∀ j, IsLSmoothOn X (L j) (f j) (gradF j))
    (hfAvg_conv : ∀ x ∈ X, ∀ y ∈ X,
      distAverage n f x + ⟪(n : ℝ)⁻¹ • ∑ i : Fin n, gradF i x, y - x⟫_ℝ ≤ distAverage n f y)
    (hf_meas : ∀ j, Measurable (f j)) (hgrad_meas : ∀ j, Measurable (gradF j))
    {s0 : EF21State n E} (hx0 : s0.x ∈ X) {xStar : E} (hxStar : xStar ∈ X)
    (hmin0 : distAverage n f xStar ≤ distAverage n f s0.x)
    (hRX : ∀ x ∈ X, ‖x - xStar‖ ≤ RX) {ξ : ℕ → Ω → α} (hξ_meas : ∀ k, Measurable (ξ k))
    {P : Measure Ω} [IsProbabilityMeasure P] (h_indep : ∀ t, IndepFun (ξ t)
      (fun ω ↦ ef21StateToProd (projEF21RandIter n γ proj C gradF s0 ξ ω t)) P)
    (hC : ∀ t i, IsRandContractiveCompressor δ (fun ω ↦ C (ξ t ω) i) P) (hγ : 0 < γ)
    (hγL : γ ≤ δ / (2 * Real.sqrt 6 * projEF21QuadMeanL n L)) (hlam : lam ∈ Set.Icc 0 (δ / 4))
    (T : ℕ) :
    let s := projEF21RandIter n γ proj C gradF s0 ξ
    let Λ0 := projEF21Lyapunov n γ δ f gradF xStar s0
    (∫ ω, distAverage n f (s ω T).x - distAverage n f xStar ∂P) ≤
        (∫ ω, projEF21Lyapunov n γ δ f gradF xStar (s ω T) ∂P) ∧
      (∫ ω, projEF21Lyapunov n γ δ f gradF xStar (s ω T) ∂P) ≤
        (1 - lam) ^ T * Λ0 + lam * RX ^ 2 / γ ∧
      (1 - lam) ^ T * Λ0 + lam * RX ^ 2 / γ ≤
        Real.exp (-lam * (T : ℝ)) * Λ0 + lam * RX ^ 2 / γ := by
  intro s Λ0
  have hδ : δ ∈ Set.Ioc 0 1 := (hC 0 ⟨0, hn⟩).1
  have h1lam : 0 ≤ 1 - lam := by linarith [hlam.2, hδ.2]
  have h1 : (∫ ω, distAverage n f (s ω T).x - distAverage n f xStar ∂P) ≤
      ∫ ω, projEF21Lyapunov n γ δ f gradF xStar (s ω T) ∂P := integral_mono
    (integrable_distAverage_sub_projEF21RandIter n hn γ hproj hproj_meas hC_meas hf hfAvg_conv
      hf_meas hgrad_meas hx0 hxStar hRX hξ_meas (P := P) T)
    (integrable_projEF21RandIter_lyapunov hn hX_closed hproj hproj_meas hC_meas hf hfAvg_conv
      hf_meas hgrad_meas hx0 hxStar hRX hξ_meas h_indep hC T)
    (fun ω ↦ sub_le_projEF21Lyapunov hγ.le hδ.1.le f gradF xStar (s ω T))
  have hind : ∀ t : ℕ, (∫ ω, projEF21Lyapunov n γ δ f gradF xStar (s ω t) ∂P) ≤
      (1 - lam) ^ t * Λ0 + (1 - (1 - lam) ^ t) * (lam * RX ^ 2 / γ) := fun t ↦ by
    induction t with
    | zero =>
        simp only [s, projEF21RandIter_zero, integral_const, measureReal_def, measure_univ,
          ENNReal.toReal_one, smul_eq_mul, pow_zero, one_mul, sub_self, zero_mul, add_zero, Λ0]
        exact le_rfl
    | succ m ih =>
        have hstep := projEF21Rand_lyapunov_step_le hn hX hX_closed hproj hproj_meas hC_meas hf
          hfAvg_conv hf_meas hgrad_meas hx0 hxStar hRX hξ_meas h_indep hC hγ hγL hlam m
        have hmul := mul_le_mul_of_nonneg_left ih h1lam
        have hid : (1 - lam) * ((1 - lam) ^ m * Λ0 + (1 - (1 - lam) ^ m) * (lam * RX ^ 2 / γ)) +
            lam ^ 2 * RX ^ 2 / γ =
            (1 - lam) ^ (m + 1) * Λ0 + (1 - (1 - lam) ^ (m + 1)) * (lam * RX ^ 2 / γ) := by ring
        linarith
  have h2 : (∫ ω, projEF21Lyapunov n γ δ f gradF xStar (s ω T) ∂P) ≤
      (1 - lam) ^ T * Λ0 + lam * RX ^ 2 / γ := by
    have hp : 0 ≤ (1 - lam) ^ T := pow_nonneg h1lam T
    have ht : 0 ≤ lam * RX ^ 2 / γ := div_nonneg (mul_nonneg hlam.1 (sq_nonneg RX)) hγ.le
    exact (hind T).trans (by nlinarith)
  have h3 : (1 - lam) ^ T * Λ0 + lam * RX ^ 2 / γ ≤
      Real.exp (-lam * (T : ℝ)) * Λ0 + lam * RX ^ 2 / γ := by
    have hpow_exp : (1 - lam) ^ T ≤ Real.exp (-lam * (T : ℝ)) :=
      (pow_le_pow_left₀ h1lam (show 1 - lam ≤ Real.exp (-lam) by
        linarith [Real.add_one_le_exp (-lam)]) T).trans_eq (by rw [← Real.exp_nat_mul, mul_comm])
    linarith [mul_le_mul_of_nonneg_right hpow_exp
      (projEF21Lyapunov_nonneg hγ.le hδ.1.le gradF hmin0)]
  exact ⟨h1, h2, h3⟩

/-- **Theorem C.1 in expectation for randomized Projected-EF21**:
when $T \ge 1$ and $\frac{1}{T}\log\frac{\gamma \Lambda_0 T}{R_{\mathcal{X}}^2} \le \delta/4$,
for every $\Lambda_0 \ge 0$ (without assuming $1 < \gamma \Lambda_0 T / R_{\mathcal{X}}^2$),
$\mathbb{E}[f(x^T) - f(x_*)] \le \min\left\{\Lambda_0,\; \frac{R_{\mathcal{X}}^2}{\gamma T}
  \left(1 + \max\left\{0, \log\frac{\gamma \Lambda_0 T}{R_{\mathcal{X}}^2}\right\}\right)
  \right\}$. -/
theorem projEF21Rand_smooth_convex_convergence {n : ℕ} (hn : 0 < n) {γ δ RX : ℝ} {X : Set E}
    (hX : Convex ℝ X) (hX_closed : IsClosed X) {proj : E → E} (hproj : IsEuclideanProjOn X proj)
    (hproj_meas : Measurable proj) {C : α → Fin n → E → E}
    (hC_meas : ∀ j, Measurable (fun p : α × E ↦ C p.1 j p.2)) {L : Fin n → ℝ}
    {f : Fin n → E → ℝ} {gradF : Fin n → E → E}
    (hf : ∀ j, IsLSmoothOn X (L j) (f j) (gradF j))
    (hfAvg_conv : ∀ x ∈ X, ∀ y ∈ X,
      distAverage n f x + ⟪(n : ℝ)⁻¹ • ∑ i : Fin n, gradF i x, y - x⟫_ℝ ≤ distAverage n f y)
    (hf_meas : ∀ j, Measurable (f j)) (hgrad_meas : ∀ j, Measurable (gradF j))
    {s0 : EF21State n E} (hx0 : s0.x ∈ X) {xStar : E} (hxStar : xStar ∈ X)
    (hmin0 : distAverage n f xStar ≤ distAverage n f s0.x)
    (hRX_pos : 0 < RX) (hRX : ∀ x ∈ X, ‖x - xStar‖ ≤ RX) {ξ : ℕ → Ω → α}
    (hξ_meas : ∀ k, Measurable (ξ k)) {P : Measure Ω} [IsProbabilityMeasure P]
    (h_indep : ∀ t, IndepFun (ξ t)
      (fun ω ↦ ef21StateToProd (projEF21RandIter n γ proj C gradF s0 ξ ω t)) P)
    (hC : ∀ t i, IsRandContractiveCompressor δ (fun ω ↦ C (ξ t ω) i) P) (hγ : 0 < γ)
    (hγL : γ ≤ δ / (2 * Real.sqrt 6 * projEF21QuadMeanL n L)) {T : ℕ} (hT : 1 ≤ T)
    (hlam_le : (T : ℝ)⁻¹ *
      Real.log (γ * projEF21Lyapunov n γ δ f gradF xStar s0 * (T : ℝ) / RX ^ 2) ≤ δ / 4) :
    let s := projEF21RandIter n γ proj C gradF s0 ξ
    let Λ0 := projEF21Lyapunov n γ δ f gradF xStar s0
    (∫ ω, distAverage n f (s ω T).x - distAverage n f xStar ∂P) ≤
      min Λ0 (RX ^ 2 / (γ * (T : ℝ)) *
        (1 + max 0 (Real.log (γ * Λ0 * (T : ℝ) / RX ^ 2)))) := by
  intro s Λ0
  have hδ : δ ∈ Set.Ioc 0 1 := (hC 0 ⟨0, hn⟩).1
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hT)
  set A : ℝ := γ * Λ0 * (T : ℝ) / RX ^ 2
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 (δ / 4) := ⟨le_rfl, by linarith [hδ.1]⟩
  obtain ⟨h0_1, h0_2, _⟩ := projEF21Rand_lyapunov_iter_le hn hX hX_closed hproj hproj_meas hC_meas
    hf hfAvg_conv hf_meas hgrad_meas hx0 hxStar hmin0 hRX hξ_meas h_indep hC hγ hγL h0_mem T
  have hΛ0_bound : (∫ ω, distAverage n f (s ω T).x - distAverage n f xStar ∂P) ≤ Λ0 := by
    have h0' : (1 - (0 : ℝ)) ^ T * Λ0 + (0 : ℝ) * RX ^ 2 / γ = Λ0 := by simp
    linarith
  refine le_min hΛ0_bound ?_
  by_cases hA_gt : 1 < A
  · have hA_pos : 0 < A := zero_lt_one.trans hA_gt
    have hΛ0_pos : 0 < Λ0 := pos_of_mul_pos_right
      (by linarith [(div_pos_iff_of_pos_right (sq_pos_of_pos hRX_pos)).mp hA_pos] :
        0 < (γ * (T : ℝ)) * Λ0) (by positivity)
    set lam : ℝ := (T : ℝ)⁻¹ * Real.log A
    have hlam_pos : 0 < lam := mul_pos (inv_pos.mpr hT_pos) (Real.log_pos hA_gt)
    obtain ⟨h1, h2, h3⟩ := projEF21Rand_lyapunov_iter_le hn hX hX_closed hproj hproj_meas hC_meas
      hf hfAvg_conv hf_meas hgrad_meas hx0 hxStar hmin0 hRX hξ_meas h_indep hC hγ hγL
      ⟨hlam_pos.le, hlam_le⟩ T
    have hexp_eval : Real.exp (-lam * (T : ℝ)) * Λ0 = RX ^ 2 / (γ * (T : ℝ)) := by
      rw [show -lam * (T : ℝ) = -Real.log A by dsimp [lam]; field_simp [hT_pos.ne'],
        Real.exp_neg, Real.exp_log hA_pos]; dsimp [A]
      field_simp [hγ.ne', hΛ0_pos.ne', hT_pos.ne', hRX_pos.ne']
    have hlin_eval : lam * RX ^ 2 / γ = RX ^ 2 / (γ * (T : ℝ)) * Real.log A := by
      dsimp [lam]; field_simp [hγ.ne', hT_pos.ne']
    rw [max_eq_right (Real.log_pos hA_gt).le]
    linarith
  · have hA_le : A ≤ 1 := not_lt.mp hA_gt
    have hΛ0_le : Λ0 ≤ RX ^ 2 / (γ * (T : ℝ)) := by
      have hnum : γ * Λ0 * (T : ℝ) ≤ RX ^ 2 := (div_le_one (sq_pos_of_pos hRX_pos)).mp hA_le
      exact (le_div_iff₀ (mul_pos hγ hT_pos)).mpr (by linarith)
    have hlog_le : (0 : ℝ) ≤ max 0 (Real.log A) := le_max_left _ _
    have hcoeff_nn : 0 ≤ RX ^ 2 / (γ * (T : ℝ)) := by positivity
    nlinarith

/-- **Theorem C.1 in expectation with minimum tuning**
$\lambda = \min\{\delta / 4, \max\{0,
  \frac{1}{T}\log(\frac{\gamma \Lambda_0 T}{R_{\mathcal{X}}^2})\}\}$:
for every $T \ge 1$, $\Lambda_0 \ge 0$, and $0 < \gamma \le \frac{\delta}{2 \sqrt{6} L}$,
$\mathbb{E}[f(x^T) - f(x_*)] \le \min\left\{\Lambda_0,\; \exp(-\delta T / 4)\Lambda_0 +
  \frac{R_{\mathcal{X}}^2}{\gamma T}\left(1 + \max\left\{0,
  \log\frac{\gamma \Lambda_0 T}{R_{\mathcal{X}}^2}\right\}\right)\right\}$. -/
theorem projEF21Rand_smooth_convex_convergence_min {n : ℕ} (hn : 0 < n) {γ δ RX : ℝ} {X : Set E}
    (hX : Convex ℝ X) (hX_closed : IsClosed X) {proj : E → E} (hproj : IsEuclideanProjOn X proj)
    (hproj_meas : Measurable proj) {C : α → Fin n → E → E}
    (hC_meas : ∀ j, Measurable (fun p : α × E ↦ C p.1 j p.2)) {L : Fin n → ℝ}
    {f : Fin n → E → ℝ} {gradF : Fin n → E → E}
    (hf : ∀ j, IsLSmoothOn X (L j) (f j) (gradF j))
    (hfAvg_conv : ∀ x ∈ X, ∀ y ∈ X,
      distAverage n f x + ⟪(n : ℝ)⁻¹ • ∑ i : Fin n, gradF i x, y - x⟫_ℝ ≤ distAverage n f y)
    (hf_meas : ∀ j, Measurable (f j)) (hgrad_meas : ∀ j, Measurable (gradF j))
    {s0 : EF21State n E} (hx0 : s0.x ∈ X) {xStar : E} (hxStar : xStar ∈ X)
    (hmin0 : distAverage n f xStar ≤ distAverage n f s0.x)
    (hRX_pos : 0 < RX) (hRX : ∀ x ∈ X, ‖x - xStar‖ ≤ RX) {ξ : ℕ → Ω → α}
    (hξ_meas : ∀ k, Measurable (ξ k)) {P : Measure Ω} [IsProbabilityMeasure P]
    (h_indep : ∀ t, IndepFun (ξ t)
      (fun ω ↦ ef21StateToProd (projEF21RandIter n γ proj C gradF s0 ξ ω t)) P)
    (hC : ∀ t i, IsRandContractiveCompressor δ (fun ω ↦ C (ξ t ω) i) P) (hγ : 0 < γ)
    (hγL : γ ≤ δ / (2 * Real.sqrt 6 * projEF21QuadMeanL n L)) {T : ℕ} (hT : 1 ≤ T) :
    let s := projEF21RandIter n γ proj C gradF s0 ξ
    let Λ0 := projEF21Lyapunov n γ δ f gradF xStar s0
    (∫ ω, distAverage n f (s ω T).x - distAverage n f xStar ∂P) ≤
      min Λ0 (Real.exp (-δ * (T : ℝ) / 4) * Λ0 +
        RX ^ 2 / (γ * (T : ℝ)) * (1 + max 0 (Real.log (γ * Λ0 * (T : ℝ) / RX ^ 2)))) := by
  intro s Λ0
  have hδ : δ ∈ Set.Ioc 0 1 := (hC 0 ⟨0, hn⟩).1
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hT)
  set A : ℝ := γ * Λ0 * (T : ℝ) / RX ^ 2
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 (δ / 4) := ⟨le_rfl, by linarith [hδ.1]⟩
  obtain ⟨h0_1, h0_2, _⟩ := projEF21Rand_lyapunov_iter_le hn hX hX_closed hproj hproj_meas hC_meas
    hf hfAvg_conv hf_meas hgrad_meas hx0 hxStar hmin0 hRX hξ_meas h_indep hC hγ hγL h0_mem T
  have hΛ0_bound : (∫ ω, distAverage n f (s ω T).x - distAverage n f xStar ∂P) ≤ Λ0 := by
    have h0' : (1 - (0 : ℝ)) ^ T * Λ0 + (0 : ℝ) * RX ^ 2 / γ = Λ0 := by simp
    linarith
  refine le_min hΛ0_bound ?_
  by_cases hA_gt : 1 < A
  · have hA_pos : 0 < A := zero_lt_one.trans hA_gt
    have hΛ0_pos : 0 < Λ0 := pos_of_mul_pos_right
      (by linarith [(div_pos_iff_of_pos_right (sq_pos_of_pos hRX_pos)).mp hA_pos] :
        0 < (γ * (T : ℝ)) * Λ0) (by positivity)
    set lam : ℝ := min (δ / 4) ((T : ℝ)⁻¹ * Real.log A)
    have hlam_pos : 0 < lam :=
      lt_min (by linarith [hδ.1]) (mul_pos (inv_pos.mpr hT_pos) (Real.log_pos hA_gt))
    obtain ⟨h1, h2, h3⟩ := projEF21Rand_lyapunov_iter_le hn hX hX_closed hproj hproj_meas hC_meas
      hf hfAvg_conv hf_meas hgrad_meas hx0 hxStar hmin0 hRX hξ_meas h_indep hC hγ hγL
      ⟨hlam_pos.le, min_le_left _ _⟩ T
    have hlin_le : lam * RX ^ 2 / γ ≤ RX ^ 2 / (γ * (T : ℝ)) * Real.log A :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg RX))
        hγ.le).trans_eq (by field_simp [hγ.ne', hT_pos.ne'])
    have hexp_le : Real.exp (-lam * (T : ℝ)) * Λ0 ≤
        Real.exp (-δ * (T : ℝ) / 4) * Λ0 + RX ^ 2 / (γ * (T : ℝ)) := by
      rcases min_choice (δ / 4) ((T : ℝ)⁻¹ * Real.log A) with hmin_eq | hmin_eq
      · rw [show -lam * (T : ℝ) = -δ * (T : ℝ) / 4 by dsimp [lam]; rw [hmin_eq]; ring]
        linarith [show (0 : ℝ) ≤ RX ^ 2 / (γ * (T : ℝ)) by positivity]
      · have heval : Real.exp (-lam * (T : ℝ)) * Λ0 = RX ^ 2 / (γ * (T : ℝ)) := by
          rw [show -lam * (T : ℝ) = -Real.log A by
                dsimp [lam]; rw [hmin_eq]; field_simp [hT_pos.ne'],
            Real.exp_neg, Real.exp_log hA_pos]
          dsimp [A]; field_simp [hγ.ne', hΛ0_pos.ne', hT_pos.ne', hRX_pos.ne']
        linarith [show (0 : ℝ) ≤ Real.exp (-δ * (T : ℝ) / 4) * Λ0 by positivity]
    rw [max_eq_right (Real.log_pos hA_gt).le]
    linarith
  · have hA_le : A ≤ 1 := not_lt.mp hA_gt
    have hΛ0_nn : 0 ≤ Λ0 := projEF21Lyapunov_nonneg hγ.le hδ.1.le gradF hmin0
    have hΛ0_le : Λ0 ≤ RX ^ 2 / (γ * (T : ℝ)) := by
      have hnum : γ * Λ0 * (T : ℝ) ≤ RX ^ 2 := (div_le_one (sq_pos_of_pos hRX_pos)).mp hA_le
      exact (le_div_iff₀ (mul_pos hγ hT_pos)).mpr (by linarith)
    have hlog_le : (0 : ℝ) ≤ max 0 (Real.log A) := le_max_left _ _
    have hexp_nn : 0 ≤ Real.exp (-δ * (T : ℝ) / 4) * Λ0 :=
      mul_nonneg (Real.exp_pos _).le hΛ0_nn
    have hcoeff_nn : 0 ≤ RX ^ 2 / (γ * (T : ℝ)) := by positivity
    nlinarith

/-! ### 2. Mutually independent seed wrappers and Bernoulli witness -/

/-- Wrapper of `projEF21Rand_smooth_convex_convergence` assuming `iIndepFun ξ P`. -/
theorem projEF21Rand_smooth_convex_convergence_of_iIndepFun {n : ℕ} (hn : 0 < n) {γ δ RX : ℝ}
    {X : Set E} (hX : Convex ℝ X) (hX_closed : IsClosed X) {proj : E → E}
    (hproj : IsEuclideanProjOn X proj) (hproj_meas : Measurable proj) {C : α → Fin n → E → E}
    (hC_meas : ∀ j, Measurable (fun p : α × E ↦ C p.1 j p.2)) {L : Fin n → ℝ}
    {f : Fin n → E → ℝ} {gradF : Fin n → E → E}
    (hf : ∀ j, IsLSmoothOn X (L j) (f j) (gradF j))
    (hfAvg_conv : ∀ x ∈ X, ∀ y ∈ X,
      distAverage n f x + ⟪(n : ℝ)⁻¹ • ∑ i : Fin n, gradF i x, y - x⟫_ℝ ≤ distAverage n f y)
    (hf_meas : ∀ j, Measurable (f j)) (hgrad_meas : ∀ j, Measurable (gradF j))
    {s0 : EF21State n E} (hx0 : s0.x ∈ X) {xStar : E} (hxStar : xStar ∈ X)
    (hmin0 : distAverage n f xStar ≤ distAverage n f s0.x)
    (hRX_pos : 0 < RX) (hRX : ∀ x ∈ X, ‖x - xStar‖ ≤ RX) {ξ : ℕ → Ω → α}
    (hξ_meas : ∀ k, Measurable (ξ k)) {P : Measure Ω} (h_iIndep : iIndepFun ξ P)
    (hC : ∀ t i, IsRandContractiveCompressor δ (fun ω ↦ C (ξ t ω) i) P) (hγ : 0 < γ)
    (hγL : γ ≤ δ / (2 * Real.sqrt 6 * projEF21QuadMeanL n L)) {T : ℕ} (hT : 1 ≤ T)
    (hlam_le : (T : ℝ)⁻¹ *
      Real.log (γ * projEF21Lyapunov n γ δ f gradF xStar s0 * (T : ℝ) / RX ^ 2) ≤ δ / 4) :
    let s := projEF21RandIter n γ proj C gradF s0 ξ
    let Λ0 := projEF21Lyapunov n γ δ f gradF xStar s0
    (∫ ω, distAverage n f (s ω T).x - distAverage n f xStar ∂P) ≤
      min Λ0 (RX ^ 2 / (γ * (T : ℝ)) *
        (1 + max 0 (Real.log (γ * Λ0 * (T : ℝ) / RX ^ 2)))) := by
  have := h_iIndep.isProbabilityMeasure
  exact projEF21Rand_smooth_convex_convergence hn hX hX_closed hproj hproj_meas hC_meas hf
    hfAvg_conv hf_meas hgrad_meas hx0 hxStar hmin0 hRX_pos hRX hξ_meas (fun t ↦
      indepFun_seed_projEF21RandIter_of_iIndepFun n γ hproj_meas hC_meas hgrad_meas s0 h_iIndep
        hξ_meas t) hC hγ hγL hT hlam_le

/-- Wrapper of `projEF21Rand_smooth_convex_convergence_min` assuming `iIndepFun ξ P`. -/
theorem projEF21Rand_smooth_convex_convergence_min_of_iIndepFun {n : ℕ} (hn : 0 < n)
    {γ δ RX : ℝ} {X : Set E} (hX : Convex ℝ X) (hX_closed : IsClosed X) {proj : E → E}
    (hproj : IsEuclideanProjOn X proj) (hproj_meas : Measurable proj) {C : α → Fin n → E → E}
    (hC_meas : ∀ j, Measurable (fun p : α × E ↦ C p.1 j p.2)) {L : Fin n → ℝ}
    {f : Fin n → E → ℝ} {gradF : Fin n → E → E}
    (hf : ∀ j, IsLSmoothOn X (L j) (f j) (gradF j))
    (hfAvg_conv : ∀ x ∈ X, ∀ y ∈ X,
      distAverage n f x + ⟪(n : ℝ)⁻¹ • ∑ i : Fin n, gradF i x, y - x⟫_ℝ ≤ distAverage n f y)
    (hf_meas : ∀ j, Measurable (f j)) (hgrad_meas : ∀ j, Measurable (gradF j))
    {s0 : EF21State n E} (hx0 : s0.x ∈ X) {xStar : E} (hxStar : xStar ∈ X)
    (hmin0 : distAverage n f xStar ≤ distAverage n f s0.x)
    (hRX_pos : 0 < RX) (hRX : ∀ x ∈ X, ‖x - xStar‖ ≤ RX) {ξ : ℕ → Ω → α}
    (hξ_meas : ∀ k, Measurable (ξ k)) {P : Measure Ω} (h_iIndep : iIndepFun ξ P)
    (hC : ∀ t i, IsRandContractiveCompressor δ (fun ω ↦ C (ξ t ω) i) P) (hγ : 0 < γ)
    (hγL : γ ≤ δ / (2 * Real.sqrt 6 * projEF21QuadMeanL n L)) {T : ℕ} (hT : 1 ≤ T) :
    let s := projEF21RandIter n γ proj C gradF s0 ξ
    let Λ0 := projEF21Lyapunov n γ δ f gradF xStar s0
    (∫ ω, distAverage n f (s ω T).x - distAverage n f xStar ∂P) ≤
      min Λ0 (Real.exp (-δ * (T : ℝ) / 4) * Λ0 +
        RX ^ 2 / (γ * (T : ℝ)) * (1 + max 0 (Real.log (γ * Λ0 * (T : ℝ) / RX ^ 2)))) := by
  have := h_iIndep.isProbabilityMeasure
  exact projEF21Rand_smooth_convex_convergence_min hn hX hX_closed hproj hproj_meas hC_meas hf
    hfAvg_conv hf_meas hgrad_meas hx0 hxStar hmin0 hRX_pos hRX hξ_meas (fun t ↦
      indepFun_seed_projEF21RandIter_of_iIndepFun n γ hproj_meas hC_meas hgrad_meas s0 h_iIndep
        hξ_meas t) hC hγ hγL hT

/-- Joint satisfiability witness for `projEF21Rand_smooth_convex_convergence_min_of_iIndepFun`
with $n = 2$ workers on $E = \mathbb{R}$, $\mathcal{X} = [0, 1]$, a nonconvex local objective
$f_0(x) = -x^2 / 2$ paired with $f_1(x) = x^2$ (so $f = (f_0 + f_1) / 2$ is convex), and an
i.i.d. Bernoulli compressor of contraction factor $\delta = 1 / 2$. -/
theorem exists_projEF21Rand_bernoulli_convergence :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ξ : ℕ → Ω → Bool)
      (C : Bool → Fin 2 → ℝ → ℝ) (proj : ℝ → ℝ) (X : Set ℝ) (L : Fin 2 → ℝ)
      (f : Fin 2 → ℝ → ℝ) (gradF : Fin 2 → ℝ → ℝ) (s0 : EF21State 2 ℝ) (xStar : ℝ)
      (RX δ γ : ℝ) (T : ℕ), let _ : MeasurableSpace Bool := ⊤
      IsProbabilityMeasure P ∧ iIndepFun ξ P ∧ (∀ k, Measurable (ξ k)) ∧
        (∀ t i, IsRandContractiveCompressor δ (fun ω ↦ C (ξ t ω) i) P) ∧ δ < 1 ∧
        Convex ℝ X ∧ IsClosed X ∧ IsEuclideanProjOn X proj ∧ Measurable proj ∧
        (∀ j, Measurable (fun p : Bool × ℝ ↦ C p.1 j p.2)) ∧
        (∀ i, IsLSmoothOn X (L i) (f i) (gradF i)) ∧
        (∀ x ∈ X, ∀ y ∈ X,
          distAverage 2 f x + ⟪(2 : ℝ)⁻¹ • ∑ i : Fin 2, gradF i x, y - x⟫_ℝ ≤
            distAverage 2 f y) ∧
        ¬ ConvexOn ℝ X (f 0) ∧
        (∀ j, Measurable (f j)) ∧ (∀ j, Measurable (gradF j)) ∧
        s0.x ∈ X ∧ xStar ∈ X ∧ s0.x ≠ xStar ∧
        (∀ x ∈ X, distAverage 2 f xStar ≤ distAverage 2 f x) ∧
        0 < RX ∧ (∀ x ∈ X, ‖x - xStar‖ ≤ RX) ∧
        0 < γ ∧ γ ≤ δ / (2 * Real.sqrt 6 * projEF21QuadMeanL 2 L) ∧ 1 ≤ T ∧
        (∫ ω, distAverage 2 f (projEF21RandIter 2 γ proj C gradF s0 ξ ω T).x -
            distAverage 2 f xStar ∂P) ≤
          min (projEF21Lyapunov 2 γ δ f gradF xStar s0)
            (Real.exp (-δ * (T : ℝ) / 4) * projEF21Lyapunov 2 γ δ f gradF xStar s0 +
              RX ^ 2 / (γ * (T : ℝ)) *
                (1 + max 0 (Real.log (γ * projEF21Lyapunov 2 γ δ f gradF xStar s0 *
                  (T : ℝ) / RX ^ 2)))) := by
  let _ : MeasurableSpace Bool := ⊤
  let Ω := ℕ → Bool
  let P : Measure Ω := Measure.infinitePi (fun _ : ℕ ↦ Optimization.fairCoinMeasure)
  let ξ : ℕ → Ω → Bool := fun t ω ↦ ω t
  let C : Bool → Fin 2 → ℝ → ℝ := fun b _ ↦ Optimization.bernoulliSparsifier b
  let proj : ℝ → ℝ := fun x ↦ max 0 (min 1 x); let X : Set ℝ := Set.Icc 0 1
  let L : Fin 2 → ℝ := ![1, 2]
  let f : Fin 2 → ℝ → ℝ := fun i x ↦ if i = 0 then -(x ^ 2) / 2 else x ^ 2
  let gradF : Fin 2 → ℝ → ℝ := fun i x ↦ if i = 0 then -x else 2 * x
  let s0 : EF21State 2 ℝ := ⟨1, fun _ ↦ 0⟩
  let xStar : ℝ := 0; let RX : ℝ := 1; let δ : ℝ := 1 / 2; let γ : ℝ := 1 / 20; let T : ℕ := 20
  have hξ_meas : ∀ t, Measurable (ξ t) := fun t ↦ measurable_pi_apply t
  have h_iIndep : iIndepFun ξ P := ProbabilityTheory.iIndepFun_infinitePi
    (X := fun (_ : ℕ) (b : Bool) ↦ b) (fun _ ↦ measurable_id)
  have hC : ∀ t i, IsRandContractiveCompressor δ (fun ω ↦ C (ξ t ω) i) P := fun t i ↦ by
    refine isRandContractiveCompressor_of_optimization ⟨by norm_num [δ], by norm_num [δ]⟩ ?_
    have hmap : P.map (ξ t) = Optimization.fairCoinMeasure :=
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ Optimization.fairCoinMeasure) t
    have hB : Optimization.IsContractiveCompressor (Optimization.bernoulliSparsifier (H := ℝ))
        Optimization.fairCoinMeasure δ := by
      simpa [show δ = (2⁻¹ : ℝ) by norm_num [δ]] using
        (Optimization.isContractiveCompressor_bernoulliSparsifier (H := ℝ))
    have hmp : MeasurePreserving (ξ t) P Optimization.fairCoinMeasure := ⟨hξ_meas t, hmap⟩
    refine ⟨fun x ↦ (hB.memLp_apply x).comp_measurePreserving hmp, fun x ↦ ?_⟩
    have h_meas : AEStronglyMeasurable
        (fun b ↦ ‖Optimization.bernoulliSparsifier b x - x‖ ^ 2) (P.map (ξ t)) :=
      (((Optimization.stronglyMeasurable_bernoulliSparsifier x).sub
        stronglyMeasurable_const).norm.pow 2).aestronglyMeasurable
    have hint : (∫ ω, ‖C (ξ t ω) i x - x‖ ^ 2 ∂P) =
        ∫ b, ‖Optimization.bernoulliSparsifier b x - x‖ ^ 2 ∂Optimization.fairCoinMeasure := by
      rw [← hmap, integral_map (hξ_meas t).aemeasurable h_meas]
    rw [hint]
    exact hB.integral_norm_sub_sq_le x
  have hproj : IsEuclideanProjOn X proj := fun y ↦
    ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, fun z hz ↦ by
      rw [Real.inner_apply]; rcases le_total y 0 with hy0 | hy0
      · rw [show proj y = 0 by simp [proj, min_eq_right (hy0.trans zero_le_one), hy0]]
        nlinarith [hz.1]
      · rcases le_total y 1 with hy1 | hy1
        · rw [show proj y = y by simp [proj, min_eq_right hy1, max_eq_right hy0]]; simp
        · rw [show proj y = 1 by simp [proj, min_eq_left hy1]]; nlinarith [hz.2]⟩
  have hproj_meas : Measurable proj :=
    (continuous_const.max (continuous_const.min continuous_id)).measurable
  have hC_meas : ∀ j, Measurable (fun p : Bool × ℝ ↦ C p.1 j p.2) := fun _ ↦
    Optimization.stronglyMeasurable_uncurry_bernoulliSparsifier.measurable
  have hf : ∀ i : Fin 2, IsLSmoothOn X (L i) (f i) (gradF i) := fun i ↦ by
    fin_cases i
    · refine ⟨by norm_num [L], fun x _ y _ ↦ ?_, fun x _ y _ ↦ ?_⟩
      · change |(-x) - (-y)| ≤ (1 : ℝ) * |x - y|
        rw [neg_sub_neg, abs_sub_comm, one_mul]
      · rw [Real.inner_apply, Real.norm_eq_abs, sq_abs]
        change -(y ^ 2) / 2 ≤ -(x ^ 2) / 2 + (-x) * (y - x) + (1 : ℝ) / 2 * (y - x) ^ 2
        nlinarith [sq_nonneg (x - y)]
    · refine ⟨by norm_num [L], fun x _ y _ ↦ ?_, fun x _ y _ ↦ ?_⟩
      · change |2 * x - 2 * y| ≤ (2 : ℝ) * |x - y|
        rw [← mul_sub, abs_mul]; norm_num
      · rw [Real.inner_apply, Real.norm_eq_abs, sq_abs]
        change y ^ 2 ≤ x ^ 2 + (2 * x) * (y - x) + (2 : ℝ) / 2 * (y - x) ^ 2
        nlinarith
  have hfAvg_conv : ∀ x ∈ X, ∀ y ∈ X,
      distAverage 2 f x + ⟪(2 : ℝ)⁻¹ • ∑ i : Fin 2, gradF i x, y - x⟫_ℝ ≤
        distAverage 2 f y := fun x _ y _ ↦ by
    simp only [distAverage_apply, Fin.sum_univ_two, f, gradF, Fin.isValue, ↓reduceIte,
      one_ne_zero, smul_eq_mul, Real.inner_apply]
    nlinarith [sq_nonneg (y - x)]
  have hf_not_conv : ¬ ConvexOn ℝ X (f 0) := fun hconv ↦ by
    have h := hconv.2 (show (0 : ℝ) ∈ X by norm_num [X]) (show (1 : ℝ) ∈ X by norm_num [X])
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, f, ↓reduceIte] at h
    norm_num at h
  have hf_meas : ∀ j, Measurable (f j) := fun j ↦ by
    fin_cases j
    · exact ((continuous_id.pow 2).neg.div_const 2).measurable
    · exact (continuous_id.pow 2).measurable
  have hgrad_meas : ∀ j, Measurable (gradF j) := fun j ↦ by
    fin_cases j
    · exact continuous_id.neg.measurable
    · exact (continuous_const.mul continuous_id).measurable
  have hmin : ∀ x ∈ X, distAverage 2 f xStar ≤ distAverage 2 f x := fun x _ ↦ by
    simp only [distAverage_apply, Fin.sum_univ_two, f, xStar, Fin.isValue, ↓reduceIte, one_ne_zero]
    nlinarith [sq_nonneg x]
  have hRX : ∀ x ∈ X, ‖x - xStar‖ ≤ RX := fun x hx ↦ by
    rw [show x - xStar = x by simp [xStar], Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hx.1], hx.2⟩
  have hγL : γ ≤ δ / (2 * Real.sqrt 6 * projEF21QuadMeanL 2 L) := by
    have hLbar_sq : (projEF21QuadMeanL 2 L) ^ 2 = 5 / 2 := by
      rw [sq_projEF21QuadMeanL, Fin.sum_univ_two]; norm_num [L]
    have hLbar_pos : 0 < projEF21QuadMeanL 2 L := by
      rw [← Real.sqrt_sq (projEF21QuadMeanL_nonneg 2 L), hLbar_sq]
      exact Real.sqrt_pos.mpr (by norm_num)
    have hprod_le : 2 * Real.sqrt 6 * projEF21QuadMeanL 2 L ≤ 10 := by
      have hsq : (2 * Real.sqrt 6 * projEF21QuadMeanL 2 L) ^ 2 ≤ 10 ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), hLbar_sq]; norm_num
      exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
    rw [le_div_iff₀ (mul_pos (by positivity) hLbar_pos)]
    have hmul := mul_le_mul_of_nonneg_left hprod_le (show (0 : ℝ) ≤ γ by norm_num [γ])
    refine hmul.trans_eq ?_
    norm_num [γ, δ]
  have hconv := projEF21Rand_smooth_convex_convergence_min_of_iIndepFun (by norm_num)
    (convex_Icc 0 1) isClosed_Icc hproj hproj_meas hC_meas hf hfAvg_conv hf_meas hgrad_meas
    (s0 := s0) ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ (hmin _ ⟨zero_le_one, le_rfl⟩)
    (by norm_num [RX]) hRX hξ_meas h_iIndep hC (by norm_num [γ]) hγL (T := T) (by norm_num [T])
  exact ⟨Ω, inferInstance, P, ξ, C, proj, X, L, f, gradF, s0, xStar, RX, δ, γ, T,
    inferInstance, h_iIndep, hξ_meas, hC, by norm_num [δ], convex_Icc 0 1, isClosed_Icc, hproj,
    hproj_meas, hC_meas, hf, hfAvg_conv, hf_not_conv, hf_meas, hgrad_meas,
    ⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩, by norm_num [s0, xStar], hmin,
    by norm_num [RX], hRX, by norm_num [γ], hγL, by norm_num [T], hconv⟩

end RandRates

end Papers.arxiv_2505_06053
