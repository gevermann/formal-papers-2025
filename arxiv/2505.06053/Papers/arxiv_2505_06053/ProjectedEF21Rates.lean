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

public import Papers.arxiv_2505_06053.ProjectedEF21

/-!
# Lyapunov Recursion and Convergence Rates for Projected-EF21

Formalization of the Lyapunov recursion and Theorem C.1 from Appendix C
("Convergence Upper Bound for EF21 in Smooth Convex Setting") of `arXiv:2505.06053v1`, building on
`ProjectedEF21.lean`:

1. **Lyapunov potential and one-step recursion**: `projEF21Lyapunov`, `sub_le_projEF21Lyapunov`,
   `projEF21Lyapunov_nonneg`, `projEF21Lyapunov_step_le_of_mul_le`, and `projEF21Lyapunov_step_le`.
2. **Unrolled recursion and Theorem C.1**: geometric and exponential
   unrolling `projEF21Lyapunov_iter_le` and the $\widetilde{\mathcal{O}}(1/T)$ function-value
   convergence bounds `projEF21_smooth_convex_convergence` and
   `projEF21_smooth_convex_convergence_min`.

All declarations live in `namespace Papers.arxiv_2505_06053`.

## Main declarations

- **Lyapunov potential and one-step recursion**:
  `projEF21Lyapunov`, `projEF21Lyapunov_def`, `sub_le_projEF21Lyapunov`,
  `projEF21Lyapunov_nonneg`, `projEF21Lyapunov_step_le_of_mul_le`, `projEF21Lyapunov_step_le`.
- **Unrolled recursion and Theorem C.1**:
  `projEF21Lyapunov_iter_le`, `projEF21_smooth_convex_convergence`,
  `projEF21_smooth_convex_convergence_min`.

## Source correspondence

From `main.tex` (`arXiv:2505.06053v1`, Appendix C, lines 683–689 &
741–758):

- Lyapunov recursion (lines 741–750): `projEF21Lyapunov`, `projEF21Lyapunov_step_le_of_mul_le`,
  `projEF21Lyapunov_step_le`.
- `\label{thm:Proj_EF21}` (Theorem C.1, lines 683–689 & 751–757):
  `projEF21Lyapunov_iter_le`, `projEF21_smooth_convex_convergence`,
  `projEF21_smooth_convex_convergence_min`.

## Formalization Notes

See `Papers/arxiv_2505_06053/ErrataProjEF21.lean` and `README.md#formalization-notes`
for Theorem C.1's omitted $\exp(-\delta T / 4) \Lambda_0$ decay term, worker-averaged initial
distortion $V_0$ vs. $\|g^0 - \nabla f(x^0)\|^2$, and the small-$\Lambda_0$
($\max\{0, \log(\cdot)\}$ / $\min\{\Lambda_0, \cdot\}$) regime when
$\gamma \Lambda_0 T / R_{\mathcal{X}}^2 \le 1$.
-/

@[expose] public section

open Finset BigOperators Optimization
open scoped InnerProductSpace

namespace Papers.arxiv_2505_06053

/-! ### 1. Lyapunov potential and one-step Lyapunov recursion -/

section LyapunovRecursion

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Lyapunov function $\Lambda_t = (f(x^t) - f(x_*)) + \frac{2\gamma}{\delta} V_t$ for
`Projected-EF21` (`arXiv:2505.06053v1`, line 744). -/
noncomputable def projEF21Lyapunov (n : ℕ) (γ δ : ℝ) (f : Fin n → E → ℝ)
    (gradF : Fin n → E → E) (xStar : E) (s : EF21State n E) : ℝ :=
  (distAverage n f s.x - distAverage n f xStar) + 2 * γ / δ * projEF21Distortion gradF s

omit [InnerProductSpace ℝ E] in
/-- Definitional unfolding of `projEF21Lyapunov`. -/
theorem projEF21Lyapunov_def (n : ℕ) (γ δ : ℝ) (f : Fin n → E → ℝ)
    (gradF : Fin n → E → E) (xStar : E) (s : EF21State n E) :
    projEF21Lyapunov n γ δ f gradF xStar s =
      (distAverage n f s.x - distAverage n f xStar) +
        2 * γ / δ * projEF21Distortion gradF s := rfl

omit [InnerProductSpace ℝ E] in
/-- When $\gamma > 0$ and $\delta > 0$, the suboptimality gap $f(x^t) - f(x_*)$ is bounded above
by the Lyapunov potential $\Lambda_t$. -/
theorem sub_le_projEF21Lyapunov {n : ℕ} {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (f : Fin n → E → ℝ) (gradF : Fin n → E → E) (xStar : E) (s : EF21State n E) :
    distAverage n f s.x - distAverage n f xStar ≤
      projEF21Lyapunov n γ δ f gradF xStar s := by
  rw [projEF21Lyapunov_def]
  have : 0 ≤ 2 * γ / δ * projEF21Distortion gradF s :=
    mul_nonneg (div_nonneg (by positivity) hδ) (projEF21Distortion_nonneg gradF s)
  linarith

omit [InnerProductSpace ℝ E] in
/-- When $f(x_*) \le f(x^t)$, $\gamma \ge 0$, and $\delta \ge 0$, the Lyapunov potential
$\Lambda_t$ is nonnegative. -/
theorem projEF21Lyapunov_nonneg {n : ℕ} {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    {f : Fin n → E → ℝ} (gradF : Fin n → E → E) {xStar : E} {s : EF21State n E}
    (hmin : distAverage n f xStar ≤ distAverage n f s.x) :
    0 ≤ projEF21Lyapunov n γ δ f gradF xStar s :=
  (sub_nonneg.mpr hmin).trans (sub_le_projEF21Lyapunov hγ hδ f gradF xStar s)

private lemma projEF21_step_coeff_nonneg_of_mul_le {γ δ L : ℝ} (hγ : 0 < γ)
    (hδ : δ ∈ Set.Ioc 0 1) (hL : 0 ≤ L) (hγL : γ * (2 * Real.sqrt 6 * L) ≤ δ) :
    0 ≤ (2 * γ)⁻¹ - L / 2 - 6 * γ * L ^ 2 / δ ^ 2 := by
  have hδ_pos : 0 < δ := hδ.1
  have hδ_le : δ ≤ 1 := hδ.2
  set u : ℝ := γ * L
  have hu_nonneg : 0 ≤ u := mul_nonneg hγ.le hL
  have h2s6 : 2 * Real.sqrt 6 * u ≤ δ := by linarith
  have hsqrt6_ge_one : (1 : ℝ) ≤ Real.sqrt 6 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hu_half : u ≤ 1 / 2 := by nlinarith
  have hsq : 24 * u ^ 2 ≤ δ ^ 2 := by
    have h1 : (2 * Real.sqrt 6 * u) ^ 2 ≤ δ ^ 2 :=
      sq_le_sq' (by linarith [show 0 ≤ 2 * Real.sqrt 6 * u by positivity]) h2s6
    have h2 : (2 * Real.sqrt 6 * u) ^ 2 = 24 * u ^ 2 := by
      calc (2 * Real.sqrt 6 * u) ^ 2 = 4 * (Real.sqrt 6) ^ 2 * u ^ 2 := by ring
        _ = 4 * 6 * u ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
        _ = 24 * u ^ 2 := by ring
    linarith
  have hquad_half : 12 * u ^ 2 / δ ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hδ_pos)]
    linarith
  have hnum : 0 ≤ 1 - u - 12 * u ^ 2 / δ ^ 2 := by linarith
  have hid : (2 * γ)⁻¹ - L / 2 - 6 * γ * L ^ 2 / δ ^ 2 =
      (1 - u - 12 * u ^ 2 / δ ^ 2) / (2 * γ) := by
    dsimp [u]; field_simp [hγ.ne', hδ_pos.ne']; ring
  rw [hid]
  exact div_nonneg hnum (by positivity)

private lemma projEF21_step_coeff_nonneg {γ δ L : ℝ} (hγ : 0 < γ)
    (hδ : δ ∈ Set.Ioc 0 1) (hL : 0 ≤ L) (hγL : γ ≤ δ / (2 * Real.sqrt 6 * L)) :
    0 ≤ (2 * γ)⁻¹ - L / 2 - 6 * γ * L ^ 2 / δ ^ 2 := by
  refine projEF21_step_coeff_nonneg_of_mul_le hγ hδ hL ?_
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · simp [hδ.1.le]
  · exact (le_div_iff₀ (by positivity)).mp hγL

/-- **One-step Lyapunov recursion for Projected-EF21 (`arXiv:2505.06053v1`, lines 741–750)**:
when $0 < \gamma$, $2 \sqrt{6} L \gamma \le \delta$, and $\lambda \in [0, \delta / 4]$,
$\Lambda_{t+1} \le (1 - \lambda) \Lambda_t + \frac{\lambda^2 \|x^t - x_*\|^2}{\gamma}$. -/
theorem projEF21Lyapunov_step_le_of_mul_le {n : ℕ} (hn : 0 < n) {X : Set E} (hX : Convex ℝ X)
    {proj : E → E} (hproj : IsEuclideanProjOn X proj) {δ : ℝ} {C : Fin n → E → E}
    (hC : ∀ i : Fin n, IsContractiveCompressor δ (C i))
    {L : Fin n → ℝ} {f : Fin n → E → ℝ} {gradF : Fin n → E → E}
    (hf : ∀ i : Fin n, IsLSmoothOn X (L i) (f i) (gradF i))
    (hfAvg_conv : ∀ x ∈ X, ∀ y ∈ X,
      distAverage n f x + ⟪(n : ℝ)⁻¹ • ∑ i : Fin n, gradF i x, y - x⟫_ℝ ≤ distAverage n f y)
    {s : EF21State n E} (hsx : s.x ∈ X) {xStar : E} (hxStar : xStar ∈ X)
    {γ : ℝ} (hγ : 0 < γ) (hγL : γ * (2 * Real.sqrt 6 * projEF21QuadMeanL n L) ≤ δ)
    {lam : ℝ} (hlam : lam ∈ Set.Icc 0 (δ / 4)) :
    projEF21Lyapunov n γ δ f gradF xStar (projEF21Step n γ proj C gradF s) ≤
      (1 - lam) * projEF21Lyapunov n γ δ f gradF xStar s +
        lam ^ 2 * ‖s.x - xStar‖ ^ 2 / γ := by
  have i0 : Fin n := ⟨0, hn⟩
  have hδ : δ ∈ Set.Ioc 0 1 := (hC i0).1
  have hδ_pos : 0 < δ := hδ.1
  have hlam01 : lam ∈ Set.Icc 0 1 := ⟨hlam.1, by linarith [hlam.2, hδ.2]⟩
  set s' := projEF21Step n γ proj C gradF s
  set Lbar := projEF21QuadMeanL n L
  have hdesc := projEF21_one_step_descent hn hX hproj C hf hfAvg_conv hsx hxStar hγ hlam01
  have hdist := projEF21Distortion_step_le hproj hC hf hsx γ
  have hdist_scaled := mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ 2 * γ / δ)
  have hcoeff_nonneg : 0 ≤ (2 * γ)⁻¹ - Lbar / 2 - 6 * γ * Lbar ^ 2 / δ ^ 2 :=
    projEF21_step_coeff_nonneg_of_mul_le hγ hδ (projEF21QuadMeanL_nonneg n L) hγL
  have hdrop : 0 ≤ ((2 * γ)⁻¹ - Lbar / 2 - 6 * γ * Lbar ^ 2 / δ ^ 2) * ‖s'.x - s.x‖ ^ 2 :=
    mul_nonneg hcoeff_nonneg (sq_nonneg _)
  have hV_nonneg : 0 ≤ (2 * γ / δ) * projEF21Distortion gradF s :=
    mul_nonneg (by positivity) (projEF21Distortion_nonneg gradF s)
  have hV_coeff : γ / 2 * projEF21Distortion gradF s +
      2 * γ / δ * ((1 - δ / 2) * projEF21Distortion gradF s) =
      (1 - δ / 4) * ((2 * γ / δ) * projEF21Distortion gradF s) := by
    field_simp [hδ_pos.ne']; ring
  have hV_le : (1 - δ / 4) * ((2 * γ / δ) * projEF21Distortion gradF s) ≤
      (1 - lam) * ((2 * γ / δ) * projEF21Distortion gradF s) :=
    mul_le_mul_of_nonneg_right (by linarith [hlam.2]) hV_nonneg
  have hdx_eq : (2 * γ / δ) * (3 * Lbar ^ 2 / δ * ‖s'.x - s.x‖ ^ 2) =
      (6 * γ * Lbar ^ 2 / δ ^ 2) * ‖s'.x - s.x‖ ^ 2 := by ring
  rw [projEF21Lyapunov_def, projEF21Lyapunov_def]
  linarith

/-- **One-step Lyapunov recursion for Projected-EF21 (`arXiv:2505.06053v1`, line 748)**:
under the step-size bound $0 < \gamma \le \frac{\delta}{2 \sqrt{6} L}$ and
$\lambda \in [0, \delta / 4]$,
$\Lambda_{t+1} \le (1 - \lambda) \Lambda_t + \frac{\lambda^2 \|x^t - x_*\|^2}{\gamma}$. -/
theorem projEF21Lyapunov_step_le {n : ℕ} (hn : 0 < n) {X : Set E} (hX : Convex ℝ X)
    {proj : E → E} (hproj : IsEuclideanProjOn X proj) {δ : ℝ} {C : Fin n → E → E}
    (hC : ∀ i : Fin n, IsContractiveCompressor δ (C i))
    {L : Fin n → ℝ} {f : Fin n → E → ℝ} {gradF : Fin n → E → E}
    (hf : ∀ i : Fin n, IsLSmoothOn X (L i) (f i) (gradF i))
    (hfAvg_conv : ∀ x ∈ X, ∀ y ∈ X,
      distAverage n f x + ⟪(n : ℝ)⁻¹ • ∑ i : Fin n, gradF i x, y - x⟫_ℝ ≤ distAverage n f y)
    {s : EF21State n E} (hsx : s.x ∈ X) {xStar : E} (hxStar : xStar ∈ X)
    {γ : ℝ} (hγ : 0 < γ) (hγL : γ ≤ δ / (2 * Real.sqrt 6 * projEF21QuadMeanL n L))
    {lam : ℝ} (hlam : lam ∈ Set.Icc 0 (δ / 4)) :
    projEF21Lyapunov n γ δ f gradF xStar (projEF21Step n γ proj C gradF s) ≤
      (1 - lam) * projEF21Lyapunov n γ δ f gradF xStar s +
        lam ^ 2 * ‖s.x - xStar‖ ^ 2 / γ := by
  have hmul : γ * (2 * Real.sqrt 6 * projEF21QuadMeanL n L) ≤ δ := by
    rcases eq_or_lt_of_le (projEF21QuadMeanL_nonneg n L) with h0 | hpos
    · simp [← h0, (hC ⟨0, hn⟩).delta_pos.le]
    · exact (le_div_iff₀ (by positivity)).mp hγL
  exact projEF21Lyapunov_step_le_of_mul_le hn hX hproj hC hf hfAvg_conv hsx hxStar hγ hmul hlam

end LyapunovRecursion

/-! ### 2. Unrolled recursion and Theorem C.1 -/

section SmoothConvexConvergence

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Unrolled Lyapunov recursion for Projected-EF21 (`arXiv:2505.06053v1`, lines 751–754)**:
along the `projEF21Iter` trajectory on a convex set $\mathcal{X}$ of diameter bound
$R_{\mathcal{X}}$ around $x_* \in \mathcal{X}$ ($\|x - x_*\| \le R_{\mathcal{X}}$ for all
$x \in \mathcal{X}$), for any $T : \mathbb{N}$ and $\lambda \in [0, \delta / 4]$,
1. $f(x^T) - f(x_*) \le \Lambda_T$,
2. $\Lambda_T \le (1 - \lambda)^T \Lambda_0 + \frac{\lambda R_{\mathcal{X}}^2}{\gamma}$, and
3. when $f(x_*) \le f(x^0)$,
   $(1 - \lambda)^T \Lambda_0 + \frac{\lambda R_{\mathcal{X}}^2}{\gamma} \le
     \exp(-\lambda T) \Lambda_0 + \frac{\lambda R_{\mathcal{X}}^2}{\gamma}$. -/
theorem projEF21Lyapunov_iter_le {n : ℕ} (hn : 0 < n) {X : Set E} (hX : Convex ℝ X)
    {proj : E → E} (hproj : IsEuclideanProjOn X proj) {δ : ℝ} {C : Fin n → E → E}
    (hC : ∀ i : Fin n, IsContractiveCompressor δ (C i))
    {L : Fin n → ℝ} {f : Fin n → E → ℝ} {gradF : Fin n → E → E}
    (hf : ∀ i : Fin n, IsLSmoothOn X (L i) (f i) (gradF i))
    (hfAvg_conv : ∀ x ∈ X, ∀ y ∈ X,
      distAverage n f x + ⟪(n : ℝ)⁻¹ • ∑ i : Fin n, gradF i x, y - x⟫_ℝ ≤ distAverage n f y)
    {s0 : EF21State n E} (hx0 : s0.x ∈ X) {xStar : E} (hxStar : xStar ∈ X)
    (hmin0 : distAverage n f xStar ≤ distAverage n f s0.x)
    {RX : ℝ} (hRX : ∀ x ∈ X, ‖x - xStar‖ ≤ RX) {γ : ℝ} (hγ : 0 < γ)
    (hγL : γ ≤ δ / (2 * Real.sqrt 6 * projEF21QuadMeanL n L))
    {lam : ℝ} (hlam : lam ∈ Set.Icc 0 (δ / 4)) (T : ℕ) :
    let s := projEF21Iter n γ proj C gradF s0
    let Λ0 := projEF21Lyapunov n γ δ f gradF xStar s0
    distAverage n f (s T).x - distAverage n f xStar ≤
        projEF21Lyapunov n γ δ f gradF xStar (s T) ∧
      projEF21Lyapunov n γ δ f gradF xStar (s T) ≤
        (1 - lam) ^ T * Λ0 + lam * RX ^ 2 / γ ∧
      (1 - lam) ^ T * Λ0 + lam * RX ^ 2 / γ ≤
        Real.exp (-lam * (T : ℝ)) * Λ0 + lam * RX ^ 2 / γ := by
  intro s Λ0
  have i0 : Fin n := ⟨0, hn⟩
  have hδ : δ ∈ Set.Ioc 0 1 := (hC i0).1
  have h1lam : 0 ≤ 1 - lam := by linarith [hlam.2, hδ.2]
  have h1 : distAverage n f (s T).x - distAverage n f xStar ≤
      projEF21Lyapunov n γ δ f gradF xStar (s T) :=
    sub_le_projEF21Lyapunov hγ.le hδ.1.le f gradF xStar (s T)
  have hind : ∀ t : ℕ,
      projEF21Lyapunov n γ δ f gradF xStar (s t) ≤
        (1 - lam) ^ t * Λ0 + (1 - (1 - lam) ^ t) * (lam * RX ^ 2 / γ) := by
    intro t
    induction t with
    | zero => simp [s, Λ0]
    | succ m ih =>
      have hxm : (s m).x ∈ X := projEF21Iter_x_mem hproj n γ C gradF hx0 m
      have hstep := projEF21Lyapunov_step_le hn hX hproj hC hf hfAvg_conv hxm hxStar hγ hγL hlam
      have hRX0 : 0 ≤ RX := by simpa using hRX xStar hxStar
      have hnorm_sq : ‖(s m).x - xStar‖ ^ 2 ≤ RX ^ 2 :=
        sq_le_sq' (by linarith [hRX0, norm_nonneg ((s m).x - xStar)]) (hRX _ hxm)
      have hlam_sq : lam ^ 2 * ‖(s m).x - xStar‖ ^ 2 / γ ≤ lam ^ 2 * RX ^ 2 / γ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm_sq (sq_nonneg lam)) hγ.le
      have hmul := mul_le_mul_of_nonneg_left ih h1lam
      have hid : (1 - lam) * ((1 - lam) ^ m * Λ0 + (1 - (1 - lam) ^ m) * (lam * RX ^ 2 / γ)) +
          lam ^ 2 * RX ^ 2 / γ =
          (1 - lam) ^ (m + 1) * Λ0 + (1 - (1 - lam) ^ (m + 1)) * (lam * RX ^ 2 / γ) := by
        ring
      change projEF21Lyapunov n γ δ f gradF xStar (projEF21Step n γ proj C gradF (s m)) ≤ _
      linarith
  have h2 : projEF21Lyapunov n γ δ f gradF xStar (s T) ≤
      (1 - lam) ^ T * Λ0 + lam * RX ^ 2 / γ := by
    have hpow_nonneg : 0 ≤ (1 - lam) ^ T := pow_nonneg h1lam T
    have hterm_nonneg : 0 ≤ lam * RX ^ 2 / γ :=
      div_nonneg (mul_nonneg hlam.1 (sq_nonneg RX)) hγ.le
    have hdrop : (1 - (1 - lam) ^ T) * (lam * RX ^ 2 / γ) ≤ lam * RX ^ 2 / γ := by
      nlinarith
    exact (hind T).trans (by linarith)
  have h3 : (1 - lam) ^ T * Λ0 + lam * RX ^ 2 / γ ≤
      Real.exp (-lam * (T : ℝ)) * Λ0 + lam * RX ^ 2 / γ := by
    have hΛ0_nonneg : 0 ≤ Λ0 := projEF21Lyapunov_nonneg hγ.le hδ.1.le gradF hmin0
    have hexp1 : 1 - lam ≤ Real.exp (-lam) := by
      linarith [Real.add_one_le_exp (-lam)]
    have hpow_exp : (1 - lam) ^ T ≤ Real.exp (-lam * (T : ℝ)) := by
      calc (1 - lam) ^ T ≤ (Real.exp (-lam)) ^ T := pow_le_pow_left₀ h1lam hexp1 T
        _ = Real.exp ((T : ℝ) * (-lam)) := (Real.exp_nat_mul (-lam) T).symm
        _ = Real.exp (-lam * (T : ℝ)) := by ring_nf
    have hmul_Λ0 := mul_le_mul_of_nonneg_right hpow_exp hΛ0_nonneg
    linarith
  exact ⟨h1, h2, h3⟩

/-- **Theorem C.1 (`\label{thm:Proj_EF21}`, lines 683–689 & 751–757)**:
when $T \ge 1$ and $\frac{1}{T} \log\left(\frac{\gamma \Lambda_0 T}{R_{\mathcal{X}}^2}\right)
\le \delta / 4$, `Projected-EF21` with $L_i$-smooth local objectives, convex distributed average,
and step size $0 < \gamma \le \frac{\delta}{2 \sqrt{6} L}$ satisfies unconditionally for all
$\Lambda_0 \ge 0$:
$f(x^T) - f(x_*) \le \min\left\{\Lambda_0,\; \frac{R_{\mathcal{X}}^2}{\gamma T}
  \left(1 + \max\left\{0, \log\left(\frac{\gamma \Lambda_0 T}{R_{\mathcal{X}}^2}\right)
  \right\}\right)\right\}$. -/
theorem projEF21_smooth_convex_convergence {n : ℕ} (hn : 0 < n) {X : Set E} (hX : Convex ℝ X)
    {proj : E → E} (hproj : IsEuclideanProjOn X proj) {δ : ℝ} {C : Fin n → E → E}
    (hC : ∀ i : Fin n, IsContractiveCompressor δ (C i))
    {L : Fin n → ℝ} {f : Fin n → E → ℝ} {gradF : Fin n → E → E}
    (hf : ∀ i : Fin n, IsLSmoothOn X (L i) (f i) (gradF i))
    (hfAvg_conv : ∀ x ∈ X, ∀ y ∈ X,
      distAverage n f x + ⟪(n : ℝ)⁻¹ • ∑ i : Fin n, gradF i x, y - x⟫_ℝ ≤ distAverage n f y)
    {s0 : EF21State n E} (hx0 : s0.x ∈ X) {xStar : E} (hxStar : xStar ∈ X)
    (hmin0 : distAverage n f xStar ≤ distAverage n f s0.x)
    {RX : ℝ} (hRX_pos : 0 < RX) (hRX : ∀ x ∈ X, ‖x - xStar‖ ≤ RX)
    {γ : ℝ} (hγ : 0 < γ)
    (hγL : γ ≤ δ / (2 * Real.sqrt 6 * projEF21QuadMeanL n L))
    {T : ℕ} (hT : 1 ≤ T)
    (hlam_le : (T : ℝ)⁻¹ *
      Real.log (γ * projEF21Lyapunov n γ δ f gradF xStar s0 * (T : ℝ) / RX ^ 2) ≤ δ / 4) :
    let s := projEF21Iter n γ proj C gradF s0
    let Λ0 := projEF21Lyapunov n γ δ f gradF xStar s0
    distAverage n f (s T).x - distAverage n f xStar ≤
      min Λ0 (RX ^ 2 / (γ * (T : ℝ)) *
        (1 + max 0 (Real.log (γ * Λ0 * (T : ℝ) / RX ^ 2)))) := by
  intro s Λ0
  have hδ : δ ∈ Set.Ioc 0 1 := (hC ⟨0, hn⟩).1
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hT)
  set A : ℝ := γ * Λ0 * (T : ℝ) / RX ^ 2
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 (δ / 4) := ⟨le_rfl, by linarith [hδ.1]⟩
  obtain ⟨h0_1, h0_2, _⟩ :=
    projEF21Lyapunov_iter_le hn hX hproj hC hf hfAvg_conv hx0 hxStar hmin0 hRX hγ hγL h0_mem T
  have hΛ0_bound : distAverage n f (s T).x - distAverage n f xStar ≤ Λ0 := by
    have h0' : (1 - (0 : ℝ)) ^ T * Λ0 + (0 : ℝ) * RX ^ 2 / γ = Λ0 := by simp
    linarith
  refine le_min hΛ0_bound ?_
  by_cases hA_gt : 1 < A
  · have hA_pos : 0 < A := zero_lt_one.trans hA_gt
    have hΛ0_pos : 0 < Λ0 := by
      have hnum_pos : 0 < γ * Λ0 * (T : ℝ) :=
        (div_pos_iff_of_pos_right (sq_pos_of_pos hRX_pos)).mp hA_pos
      exact pos_of_mul_pos_right (by linarith : 0 < (γ * (T : ℝ)) * Λ0) (by positivity)
    set lam : ℝ := (T : ℝ)⁻¹ * Real.log A
    have hlam_pos : 0 < lam := mul_pos (inv_pos.mpr hT_pos) (Real.log_pos hA_gt)
    obtain ⟨h1, h2, h3⟩ := projEF21Lyapunov_iter_le hn hX hproj hC hf hfAvg_conv hx0 hxStar hmin0
      hRX hγ hγL ⟨hlam_pos.le, hlam_le⟩ T
    have hexp_eval : Real.exp (-lam * (T : ℝ)) * Λ0 = RX ^ 2 / (γ * (T : ℝ)) := by
      have hmul_T : -lam * (T : ℝ) = -Real.log A := by dsimp [lam]; field_simp [hT_pos.ne']
      rw [hmul_T, Real.exp_neg, Real.exp_log hA_pos]
      dsimp [A]; field_simp [hγ.ne', hΛ0_pos.ne', hT_pos.ne', hRX_pos.ne']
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

/-- **Theorem C.1 with minimum tuning**
$\lambda = \min\{\delta / 4, \max\{0,
  \frac{1}{T}\log(\frac{\gamma \Lambda_0 T}{R_{\mathcal{X}}^2})\}\}$
(`arXiv:2505.06053v1`, lines 683–689 & 751–756):
for every $T \ge 1$ and $\Lambda_0 \ge 0$, `Projected-EF21` with $L_i$-smooth local objectives,
convex distributed average, and step size $0 < \gamma \le \frac{\delta}{2 \sqrt{6} L}$ satisfies
$f(x^T) - f(x_*) \le \min\left\{\Lambda_0,\; \exp(-\delta T / 4) \Lambda_0 +
  \frac{R_{\mathcal{X}}^2}{\gamma T}\left(1 + \max\left\{0,
  \log\left(\frac{\gamma \Lambda_0 T}{R_{\mathcal{X}}^2}\right)\right\}\right)\right\}$. -/
theorem projEF21_smooth_convex_convergence_min {n : ℕ} (hn : 0 < n) {X : Set E} (hX : Convex ℝ X)
    {proj : E → E} (hproj : IsEuclideanProjOn X proj) {δ : ℝ} {C : Fin n → E → E}
    (hC : ∀ i : Fin n, IsContractiveCompressor δ (C i))
    {L : Fin n → ℝ} {f : Fin n → E → ℝ} {gradF : Fin n → E → E}
    (hf : ∀ i : Fin n, IsLSmoothOn X (L i) (f i) (gradF i))
    (hfAvg_conv : ∀ x ∈ X, ∀ y ∈ X,
      distAverage n f x + ⟪(n : ℝ)⁻¹ • ∑ i : Fin n, gradF i x, y - x⟫_ℝ ≤ distAverage n f y)
    {s0 : EF21State n E} (hx0 : s0.x ∈ X) {xStar : E} (hxStar : xStar ∈ X)
    (hmin0 : distAverage n f xStar ≤ distAverage n f s0.x)
    {RX : ℝ} (hRX_pos : 0 < RX) (hRX : ∀ x ∈ X, ‖x - xStar‖ ≤ RX)
    {γ : ℝ} (hγ : 0 < γ)
    (hγL : γ ≤ δ / (2 * Real.sqrt 6 * projEF21QuadMeanL n L))
    {T : ℕ} (hT : 1 ≤ T) :
    let s := projEF21Iter n γ proj C gradF s0
    let Λ0 := projEF21Lyapunov n γ δ f gradF xStar s0
    distAverage n f (s T).x - distAverage n f xStar ≤
      min Λ0 (Real.exp (-δ * (T : ℝ) / 4) * Λ0 +
        RX ^ 2 / (γ * (T : ℝ)) * (1 + max 0 (Real.log (γ * Λ0 * (T : ℝ) / RX ^ 2)))) := by
  intro s Λ0
  have hδ : δ ∈ Set.Ioc 0 1 := (hC ⟨0, hn⟩).1
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hT)
  set A : ℝ := γ * Λ0 * (T : ℝ) / RX ^ 2
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 (δ / 4) := ⟨le_rfl, by linarith [hδ.1]⟩
  obtain ⟨h0_1, h0_2, _⟩ :=
    projEF21Lyapunov_iter_le hn hX hproj hC hf hfAvg_conv hx0 hxStar hmin0 hRX hγ hγL h0_mem T
  have hΛ0_bound : distAverage n f (s T).x - distAverage n f xStar ≤ Λ0 := by
    have h0' : (1 - (0 : ℝ)) ^ T * Λ0 + (0 : ℝ) * RX ^ 2 / γ = Λ0 := by simp
    linarith
  refine le_min hΛ0_bound ?_
  by_cases hA_gt : 1 < A
  · have hA_pos : 0 < A := zero_lt_one.trans hA_gt
    have hΛ0_pos : 0 < Λ0 := by
      have hnum_pos : 0 < γ * Λ0 * (T : ℝ) :=
        (div_pos_iff_of_pos_right (sq_pos_of_pos hRX_pos)).mp hA_pos
      exact pos_of_mul_pos_right (by linarith : 0 < (γ * (T : ℝ)) * Λ0) (by positivity)
    set lam : ℝ := min (δ / 4) ((T : ℝ)⁻¹ * Real.log A)
    have hlam_pos : 0 < lam := lt_min (by linarith [hδ.1])
      (mul_pos (inv_pos.mpr hT_pos) (Real.log_pos hA_gt))
    obtain ⟨h1, h2, h3⟩ := projEF21Lyapunov_iter_le hn hX hproj hC hf hfAvg_conv hx0 hxStar hmin0
      hRX hγ hγL ⟨hlam_pos.le, min_le_left _ _⟩ T
    have hlin_le : lam * RX ^ 2 / γ ≤ RX ^ 2 / (γ * (T : ℝ)) * Real.log A := by
      have hle : lam ≤ (T : ℝ)⁻¹ * Real.log A := min_le_right _ _
      calc lam * RX ^ 2 / γ
        _ ≤ ((T : ℝ)⁻¹ * Real.log A) * RX ^ 2 / γ :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle (sq_nonneg RX)) hγ.le
        _ = RX ^ 2 / (γ * (T : ℝ)) * Real.log A := by field_simp [hγ.ne', hT_pos.ne']
    have hexp_le : Real.exp (-lam * (T : ℝ)) * Λ0 ≤
        Real.exp (-δ * (T : ℝ) / 4) * Λ0 + RX ^ 2 / (γ * (T : ℝ)) := by
      rcases min_choice (δ / 4) ((T : ℝ)⁻¹ * Real.log A) with hmin_eq | hmin_eq
      · have hrew : -lam * (T : ℝ) = -δ * (T : ℝ) / 4 := by
          change -(min (δ / 4) ((T : ℝ)⁻¹ * Real.log A)) * (T : ℝ) = _
          rw [hmin_eq]; ring
        rw [hrew]
        linarith [show 0 ≤ RX ^ 2 / (γ * (T : ℝ)) by positivity]
      · have hmul_T : -lam * (T : ℝ) = -Real.log A := by
          change -(min (δ / 4) ((T : ℝ)⁻¹ * Real.log A)) * (T : ℝ) = _
          rw [hmin_eq]; field_simp [hT_pos.ne']
        have heval : Real.exp (-lam * (T : ℝ)) * Λ0 = RX ^ 2 / (γ * (T : ℝ)) := by
          rw [hmul_T, Real.exp_neg, Real.exp_log hA_pos]
          dsimp [A]; field_simp [hγ.ne', hΛ0_pos.ne', hT_pos.ne', hRX_pos.ne']
        linarith [show 0 ≤ Real.exp (-δ * (T : ℝ) / 4) * Λ0 by positivity]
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

end SmoothConvexConvergence

end Papers.arxiv_2505_06053
