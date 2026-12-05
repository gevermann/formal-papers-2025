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

public import Papers.arxiv_2505_06053.SafeEFErrorBounds

/-!
# Convergence Upper Bound for Safe-EF with Bidirectional Compression

Formalization of Section 4.3 (Theorem 4.2) and Appendix D (Lemma D.2, Theorem D.3, Corollary D.4)
of `arXiv:2505.06053v1`, building on `SafeEFErrorBounds` to establish the
$\mathcal{O}(RM / \sqrt{\delta_s \delta T})$ functional suboptimality and constraint violation rate
of `Safe-EF` with bidirectional contractive compression:

1. **Threshold dichotomy and non-emptiness of $\mathcal{B}$ (Lemma D.2)**: cumulative regret upper
   bound (`safeEFBidirectionalBound`, `safeEF_bidirectional_regret_le`), abstract threshold
   dichotomy (`safeEF_feasibleSteps_dichotomy_of_bound`), and instantiated bidirectional dichotomy
   (`safeEF_lemma2_bidirectional_dichotomy`).
2. **General stepsize and threshold upper bound (Theorem D.3)**: ergodic suboptimality and
   constraint violation guarantee (`safeEF_bidirectional_upper_bound`).
3. **Explicit stepsize/threshold choice and main convergence rate (Corollary D.4 & Theorem 4.2)**:
   numerical coefficient inequalities (`safeEF_bidirectional_coeff_lt_sixteen`,
   `safeEF_bidirectional_rate_coeff_le_thirty_two`), explicit rate guarantee
   (`safeEF_stepsize_choice`), existential convergence theorem
   (`safeEF_bidirectional_convergence`), and intended-domain non-vacuity witness
   (`exists_safeEF_bidirectional_convergence`).

All declarations live in `namespace Papers.arxiv_2505_06053` under standard Lean axioms.

## Main declarations

- **Cumulative regret and feasible-step dichotomy (Lemma D.2)**:
  `safeEFBidirectionalBound`, `safeEFBidirectionalBound_def`, `safeEF_bidirectional_regret_le`,
  `safeEF_feasibleSteps_dichotomy_of_bound`, `safeEF_lemma2_bidirectional_dichotomy`.
- **Parameterized and explicit convergence guarantees (Theorem D.3, Corollary D.4, Theorem 4.2)**:
  `safeEF_bidirectional_upper_bound`, `safeEF_bidirectional_coeff_lt_sixteen`,
  `safeEF_bidirectional_rate_coeff_le_thirty_two`, `safeEF_stepsize_choice`,
  `safeEF_bidirectional_convergence`, `exists_safeEF_bidirectional_convergence`.

## Source correspondence

From `main.tex` (`arXiv:2505.06053v1`):

- `\label{eq:dnqwjdnqwqwdw}`, `\label{eq:ytrewq}` (Appendix D, Lemma D.2,
  lines 1298–1418): `safeEFBidirectionalBound`, `safeEF_bidirectional_regret_le`,
  `safeEF_feasibleSteps_dichotomy_of_bound`, `safeEF_lemma2_bidirectional_dichotomy`.
- `\label{th:ef14_bi_proof_in_exp}` (Appendix D, Theorem D.3, lines 1421–1459):
  `safeEF_bidirectional_upper_bound`.
- `\label{cor:stepsize_choice}` (Appendix D, Corollary D.4, lines 1462–1504) and
  `\label{th:ef14_bidirectional}` (Section 4.3, Theorem 4.2, lines 309–317):
  `safeEF_stepsize_choice`, `safeEF_bidirectional_convergence`.

## Formalization Notes

See `Papers/arxiv_2505_06053/ErrataSafeEFAndLowerBound.lean` and `README.md#formalization-notes`
for Corollary D.4's omitted $\delta_s$ factor in the stated $\sqrt{\delta T}$ denominator and the
deterministic-compressor restriction needed for almost-sure nonemptiness of $\mathcal{B}$.
-/

public section

open Finset BigOperators Optimization
open scoped InnerProductSpace

namespace Papers.arxiv_2505_06053

/-! ### 1. Cumulative regret bound and threshold dichotomy (Lemma D.2) -/

section LemmaD2

/-- Bidirectional cumulative regret upper bound from `\eqref{eq:ytrewq}` in Lemma D.2 of
`arXiv:2505.06053v1`:
$$\frac{1}{2} R^2 + \frac{1}{2} M^2 \gamma^2 T +
  M^2 \gamma^2 \frac{2\sqrt{1 - \delta}}{\delta} T +
  M^2 \gamma^2 \frac{4\sqrt{10(1 - \delta_s)}}{\delta_s \delta} T.$$ -/
noncomputable def safeEFBidirectionalBound (R M γ δs δ : ℝ) (T : ℕ) : ℝ :=
  2⁻¹ * R ^ 2 + 2⁻¹ * M ^ 2 * γ ^ 2 * (T : ℝ) +
    M ^ 2 * γ ^ 2 * (2 * Real.sqrt (1 - δ) / δ) * (T : ℝ) +
    M ^ 2 * γ ^ 2 * (4 * Real.sqrt (10 * (1 - δs)) / (δs * δ)) * (T : ℝ)

/-- Definitional unfolding of `safeEFBidirectionalBound`. -/
theorem safeEFBidirectionalBound_def (R M γ δs δ : ℝ) (T : ℕ) :
    safeEFBidirectionalBound R M γ δs δ T =
      2⁻¹ * R ^ 2 + 2⁻¹ * M ^ 2 * γ ^ 2 * (T : ℝ) +
        M ^ 2 * γ ^ 2 * (2 * Real.sqrt (1 - δ) / δ) * (T : ℝ) +
        M ^ 2 * γ ^ 2 * (4 * Real.sqrt (10 * (1 - δs)) / (δs * δ)) * (T : ℝ) := by rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Lemma D.2 cumulative regret bound** of `arXiv:2505.06053v1`:
Under convex $M$-bounded subgradient oracles, $\|x^0 - x^*\| \le R$, a $\delta_s$-contractive
server compressor $\mathcal{C}_0$, and $\delta$-contractive worker compressors $\mathcal{C}_i$,
$$\sum_{t \in \mathcal{B}} \gamma (f(x^t) - f(x^*)) +
  \sum_{t \in \mathcal{N}} \gamma (c - g(x^*)) \le
  \mathrm{safeEFBidirectionalBound}(R, M, \gamma, \delta_s, \delta, T).$$ -/
theorem safeEF_bidirectional_regret_le {n : ℕ} (hn : 0 < n) {R M γ c δs δ : ℝ} (hγ : 0 ≤ γ)
    {C0 : E → E} {Ci : Fin n → E → E} {f g : Fin n → E → ℝ} {f' g' : Fin n → E → E}
    (hf : ∀ i : Fin n, IsConvexSubgradOracle (f i) (f' i))
    (hg : ∀ i : Fin n, IsConvexSubgradOracle (g i) (g' i))
    (hf' : ∀ i : Fin n, HasBoundedSubgradOracle M (f' i))
    (hg' : ∀ i : Fin n, HasBoundedSubgradOracle M (g' i))
    (hC0 : IsContractiveCompressor δs C0)
    (hCi : ∀ i : Fin n, IsContractiveCompressor δ (Ci i))
    {x0 xStar : E} (hR : ‖x0 - xStar‖ ≤ R) (T : ℕ) :
    let s := safeEFIter n γ c C0 Ci g f' g' x0
    let xSeq := fun t ↦ (s t).x
    (∑ t ∈ safeEFFeasibleSteps n c g xSeq T,
        γ * (distAverage n f (xSeq t) - distAverage n f xStar)) +
      (∑ _t ∈ safeEFInfeasibleSteps n c g xSeq T,
        γ * (c - distAverage n g xStar)) ≤
      safeEFBidirectionalBound R M γ δs δ T := by
  intro s xSeq
  have i0 : Fin n := ⟨0, hn⟩
  have hM : 0 ≤ M := (hf' i0).nonneg
  have hδ_pos : 0 < δ := (hCi i0).delta_pos
  have h1δ : 0 ≤ 1 - δ := (hCi i0).one_sub_delta_nonneg
  have hδs_pos : 0 < δs := hC0.delta_pos
  have h1δs : 0 ≤ 1 - δs := hC0.one_sub_delta_nonneg
  have hlem1 :
      (∑ t ∈ safeEFFeasibleSteps n c g xSeq T,
          γ * (distAverage n f (xSeq t) - distAverage n f xStar)) +
        (∑ _t ∈ safeEFInfeasibleSteps n c g xSeq T,
          γ * (c - distAverage n g xStar)) ≤
        2⁻¹ * ‖x0 - xStar‖ ^ 2 +
        2⁻¹ * (∑ t ∈ Finset.range T, γ ^ 2 * ‖safeEFDirAvg n c g f' g' (xSeq t)‖ ^ 2) +
        (∑ t ∈ Finset.range T,
          γ ^ 2 * ‖safeEFDirAvg n c g f' g' (xSeq t)‖ * ‖safeEFWorkerErrorAvg (s t)‖) +
        (∑ t ∈ Finset.range T,
          γ * ‖safeEFDirAvg n c g f' g' (xSeq t)‖ * ‖safeEFServerError (s t)‖) :=
    safeEF_lemma2_bi (c := c) (C0 := C0) (Ci := Ci) hγ hf hg x0 xStar T
  have hR_sq : ‖x0 - xStar‖ ^ 2 ≤ R ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg (x0 - xStar)) hR 2
  have hsum1 :
      ∑ t ∈ Finset.range T, γ ^ 2 * ‖safeEFDirAvg n c g f' g' (xSeq t)‖ ^ 2 ≤
        M ^ 2 * γ ^ 2 * (T : ℝ) := by
    calc ∑ t ∈ Finset.range T, γ ^ 2 * ‖safeEFDirAvg n c g f' g' (xSeq t)‖ ^ 2
      _ ≤ ∑ _t ∈ Finset.range T, γ ^ 2 * M ^ 2 := by
        refine sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg γ)
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_safeEFDirAvg_le hn hf' hg' (xSeq t)) 2
      _ = M ^ 2 * γ ^ 2 * (T : ℝ) := by simp; ring
  have hsum2 :
      ∑ t ∈ Finset.range T,
          γ ^ 2 * ‖safeEFDirAvg n c g f' g' (xSeq t)‖ * ‖safeEFWorkerErrorAvg (s t)‖ ≤
        M ^ 2 * γ ^ 2 * (2 * Real.sqrt (1 - δ) / δ) * (T : ℝ) := by
    calc ∑ t ∈ Finset.range T,
          γ ^ 2 * ‖safeEFDirAvg n c g f' g' (xSeq t)‖ * ‖safeEFWorkerErrorAvg (s t)‖
      _ ≤ ∑ _t ∈ Finset.range T, (γ ^ 2 * M) * (2 * Real.sqrt (1 - δ) / δ * M) := by
        refine sum_le_sum fun t _ ↦ ?_
        have hh := norm_safeEFDirAvg_le (c := c) (g := g) hn hf' hg' (xSeq t)
        have he := norm_safeEFWorkerErrorAvg_le
          (γ := γ) (c := c) (C0 := C0) (g := g) hn hCi hf' hg' x0 t
        exact mul_le_mul (mul_le_mul_of_nonneg_left hh (sq_nonneg γ)) he
          (norm_nonneg _) (by positivity)
      _ = M ^ 2 * γ ^ 2 * (2 * Real.sqrt (1 - δ) / δ) * (T : ℝ) := by
        simp; ring
  have hsum3 :
      ∑ t ∈ Finset.range T,
          γ * ‖safeEFDirAvg n c g f' g' (xSeq t)‖ * ‖safeEFServerError (s t)‖ ≤
        M ^ 2 * γ ^ 2 * (4 * Real.sqrt (10 * (1 - δs)) / (δs * δ)) * (T : ℝ) := by
    calc ∑ t ∈ Finset.range T,
          γ * ‖safeEFDirAvg n c g f' g' (xSeq t)‖ * ‖safeEFServerError (s t)‖
      _ ≤ ∑ _t ∈ Finset.range T,
            (γ * M) * (γ * (4 * Real.sqrt (10 * (1 - δs)) / (δs * δ) * M)) := by
        refine sum_le_sum fun t _ ↦ ?_
        have hh := norm_safeEFDirAvg_le (c := c) (g := g) hn hf' hg' (xSeq t)
        have he := norm_safeEFServerError_le (c := c) (g := g) hn hγ hC0 hCi hf' hg' x0 t
        exact mul_le_mul (mul_le_mul_of_nonneg_left hh hγ) he (norm_nonneg _) (by positivity)
      _ = M ^ 2 * γ ^ 2 * (4 * Real.sqrt (10 * (1 - δs)) / (δs * δ)) * (T : ℝ) := by
        simp; ring
  rw [safeEFBidirectionalBound_def]
  linarith

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- General threshold dichotomy for switching subgradient regret bounds:
whenever the cumulative feasible plus infeasible regret is bounded by $U < \frac{T}{2} \gamma c$
with $\gamma \ge 0$, $c \ge 0$, and $g(x^*) \le 0$:
1. the feasible step index set $\mathcal{B}$ is nonempty, and
2. either $|\mathcal{B}| \ge T / 2$ or $\sum_{t \in \mathcal{B}} \gamma (f(x^t) - f(x^*)) \le 0$. -/
theorem safeEF_feasibleSteps_dichotomy_of_bound {n : ℕ} {γ c U : ℝ} (hγ : 0 ≤ γ) (hc : 0 ≤ c)
    {f g : Fin n → E → ℝ} {xSeq : ℕ → E} {xStar : E} (hxStar : xStar ∈ feasibleSet n g)
    {T : ℕ}
    (hRegret :
      (∑ t ∈ safeEFFeasibleSteps n c g xSeq T,
          γ * (distAverage n f (xSeq t) - distAverage n f xStar)) +
        (∑ _t ∈ safeEFInfeasibleSteps n c g xSeq T,
          γ * (c - distAverage n g xStar)) ≤ U)
    (hU : U < (T : ℝ) / 2 * γ * c) :
    (safeEFFeasibleSteps n c g xSeq T).Nonempty ∧
      ((T : ℝ) / 2 ≤ (#(safeEFFeasibleSteps n c g xSeq T) : ℝ) ∨
        ∑ t ∈ safeEFFeasibleSteps n c g xSeq T,
          γ * (distAverage n f (xSeq t) - distAverage n f xStar) ≤ 0) := by
  set B := safeEFFeasibleSteps n c g xSeq T
  set N := safeEFInfeasibleSteps n c g xSeq T
  have hg_star : distAverage n g xStar ≤ 0 := mem_feasibleSet_iff.mp hxStar
  have hN_lower : (#N : ℝ) * (γ * c) ≤ ∑ _t ∈ N, γ * (c - distAverage n g xStar) := by
    calc (#N : ℝ) * (γ * c)
      _ = ∑ _t ∈ N, γ * c := by simp
      _ ≤ ∑ _t ∈ N, γ * (c - distAverage n g xStar) :=
        sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left (by linarith) hγ
  have hcard : (#B : ℝ) + (#N : ℝ) = (T : ℝ) := by
    exact_mod_cast card_safeEFFeasibleSteps_add_card_safeEFInfeasibleSteps n c g xSeq T
  have hne : B.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hB_sum : ∑ t ∈ B, γ * (distAverage n f (xSeq t) - distAverage n f xStar) = 0 := by
      simp [hemp]
    have hB_card : (#B : ℝ) = 0 := by simp [hemp]
    have hN_card : (#N : ℝ) = (T : ℝ) := by linarith
    have hN_eq : (#N : ℝ) * (γ * c) = (T : ℝ) * (γ * c) := by rw [hN_card]
    have hThalf : (T : ℝ) / 2 * γ * c = 2⁻¹ * ((T : ℝ) * (γ * c)) := by ring
    have hT_nonneg : 0 ≤ (T : ℝ) * (γ * c) := by positivity
    linarith
  refine ⟨hne, ?_⟩
  rcases le_or_gt (∑ t ∈ B, γ * (distAverage n f (xSeq t) - distAverage n f xStar)) 0 with hle | hgt
  · exact Or.inr hle
  · refine Or.inl ?_
    have hN_lt : (#N : ℝ) * (γ * c) < (T : ℝ) / 2 * (γ * c) := by linarith
    have hγc_pos : 0 < γ * c := by
      rcases eq_or_lt_of_le (mul_nonneg hγ hc) with h0 | hpos
      · rw [← h0, mul_zero, mul_zero] at hN_lt
        exact (lt_irrefl 0 hN_lt).elim
      · exact hpos
    have hN_card_lt : (#N : ℝ) < (T : ℝ) / 2 := lt_of_mul_lt_mul_right hN_lt hγc_pos.le
    linarith

/-- **Lemma D.2** of
`arXiv:2505.06053v1`:
If $\mathrm{safeEFBidirectionalBound}(R, M, \gamma, \delta_s, \delta, T) < \frac{T}{2} \gamma c$,
then the feasible step set $\mathcal{B}$ is nonempty and either $|\mathcal{B}| \ge T / 2$ or
$\sum_{t \in \mathcal{B}} \gamma (f(x^t) - f(x^*)) \le 0$. -/
theorem safeEF_lemma2_bidirectional_dichotomy {n : ℕ} (hn : 0 < n) {R M γ c δs δ : ℝ}
    (hγ : 0 ≤ γ) (hc : 0 ≤ c) {C0 : E → E} {Ci : Fin n → E → E}
    {f g : Fin n → E → ℝ} {f' g' : Fin n → E → E}
    (hf : ∀ i : Fin n, IsConvexSubgradOracle (f i) (f' i))
    (hg : ∀ i : Fin n, IsConvexSubgradOracle (g i) (g' i))
    (hf' : ∀ i : Fin n, HasBoundedSubgradOracle M (f' i))
    (hg' : ∀ i : Fin n, HasBoundedSubgradOracle M (g' i))
    (hC0 : IsContractiveCompressor δs C0)
    (hCi : ∀ i : Fin n, IsContractiveCompressor δ (Ci i))
    {x0 xStar : E} (hxStar : xStar ∈ feasibleSet n g) (hR : ‖x0 - xStar‖ ≤ R) (T : ℕ)
    (hBound : safeEFBidirectionalBound R M γ δs δ T < (T : ℝ) / 2 * γ * c) :
    let s := safeEFIter n γ c C0 Ci g f' g' x0
    let xSeq := fun t ↦ (s t).x
    (safeEFFeasibleSteps n c g xSeq T).Nonempty ∧
      ((T : ℝ) / 2 ≤ (#(safeEFFeasibleSteps n c g xSeq T) : ℝ) ∨
        ∑ t ∈ safeEFFeasibleSteps n c g xSeq T,
          γ * (distAverage n f (xSeq t) - distAverage n f xStar) ≤ 0) :=
  safeEF_feasibleSteps_dichotomy_of_bound hγ hc hxStar
    (safeEF_bidirectional_regret_le hn hγ hf hg hf' hg' hC0 hCi hR T) hBound

end LemmaD2

/-! ### 2. Parameterized ergodic convergence upper bound (Theorem D.3) -/

section TheoremD3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Theorem D.3** of `arXiv:2505.06053v1`:
Suppose $\gamma > 0$, $c \ge 0$, and $T > 0$ satisfy condition `\eqref{eq:dnqwjdnqwqwdw}`
($\mathrm{safeEFBidirectionalBound}(R, M, \gamma, \delta_s, \delta, T) < \frac{T}{2} \gamma c$).
Then the ergodic iterate $\overline{x}^T = \frac{1}{|\mathcal{B}|} \sum_{t \in \mathcal{B}} x^t$
of `Safe-EF` satisfies
$$f(\overline{x}^T) - f(x^*) \le
  \frac{R^2}{\gamma T} + M^2 \gamma +
  4 M^2 \gamma \frac{\sqrt{1 - \delta}}{\delta} +
  8 M^2 \gamma \frac{\sqrt{10(1 - \delta_s)}}{\delta_s \delta}
  \quad \text{and} \quad g(\overline{x}^T) \le c.$$ -/
theorem safeEF_bidirectional_upper_bound {n : ℕ} (hn : 0 < n) {R M γ c δs δ : ℝ}
    (hγ : 0 < γ) (hc : 0 ≤ c) {C0 : E → E} {Ci : Fin n → E → E}
    {f g : Fin n → E → ℝ} {f' g' : Fin n → E → E}
    (hf : ∀ i : Fin n, IsConvexSubgradOracle (f i) (f' i))
    (hg : ∀ i : Fin n, IsConvexSubgradOracle (g i) (g' i))
    (hf' : ∀ i : Fin n, HasBoundedSubgradOracle M (f' i))
    (hg' : ∀ i : Fin n, HasBoundedSubgradOracle M (g' i))
    (hC0 : IsContractiveCompressor δs C0)
    (hCi : ∀ i : Fin n, IsContractiveCompressor δ (Ci i))
    {x0 xStar : E} (hxStar : xStar ∈ feasibleSet n g) (hR : ‖x0 - xStar‖ ≤ R)
    {T : ℕ} (hT : 0 < T)
    (hBound : safeEFBidirectionalBound R M γ δs δ T < (T : ℝ) / 2 * γ * c) :
    let s := safeEFIter n γ c C0 Ci g f' g' x0
    let xSeq := fun t ↦ (s t).x
    distAverage n f (safeEFAvgIter n c g xSeq T) - distAverage n f xStar ≤
      R ^ 2 / (γ * (T : ℝ)) + M ^ 2 * γ +
        4 * M ^ 2 * γ * (Real.sqrt (1 - δ) / δ) +
        8 * M ^ 2 * γ * (Real.sqrt (10 * (1 - δs)) / (δs * δ)) ∧
    distAverage n g (safeEFAvgIter n c g xSeq T) ≤ c := by
  intro s xSeq
  set B := safeEFFeasibleSteps n c g xSeq T
  set N := safeEFInfeasibleSteps n c g xSeq T
  have i0 : Fin n := ⟨0, hn⟩
  have hδ_pos : 0 < δ := (hCi i0).delta_pos
  have h1δ : 0 ≤ 1 - δ := (hCi i0).one_sub_delta_nonneg
  have hδs_pos : 0 < δs := hC0.delta_pos
  have h1δs : 0 ≤ 1 - δs := hC0.one_sub_delta_nonneg
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  obtain ⟨hB_ne, hDich⟩ :=
    safeEF_lemma2_bidirectional_dichotomy hn hγ.le hc hf hg hf' hg' hC0 hCi hxStar hR T hBound
  have hg_bound : distAverage n g (safeEFAvgIter n c g xSeq T) ≤ c :=
    distAverage_g_safeEFAvgIter_le (fun i ↦ (hg i).convexOn_univ) hB_ne
  refine ⟨?_, hg_bound⟩
  have hcardB_pos : (0 : ℝ) < #B := Nat.cast_pos.mpr hB_ne.card_pos
  have hjensen :
      distAverage n f (safeEFAvgIter n c g xSeq T) ≤
        (#B : ℝ)⁻¹ * ∑ t ∈ B, distAverage n f (xSeq t) :=
    convexOn_apply_safeEFAvgIter_le
      (convexOn_distAverage convex_univ (fun i ↦ (hf i).convexOn_univ)) hB_ne
  have havg_sub :
      (#B : ℝ)⁻¹ * (∑ t ∈ B, distAverage n f (xSeq t)) - distAverage n f xStar =
        (γ * (#B : ℝ))⁻¹ * ∑ t ∈ B, γ * (distAverage n f (xSeq t) - distAverage n f xStar) := by
    rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
    field_simp [hγ.ne', hcardB_pos.ne']
  have hjensen_sub :
      distAverage n f (safeEFAvgIter n c g xSeq T) - distAverage n f xStar ≤
        (γ * (#B : ℝ))⁻¹ * ∑ t ∈ B, γ * (distAverage n f (xSeq t) - distAverage n f xStar) := by
    linarith
  have hrhs_eq :
      2 / (γ * (T : ℝ)) * safeEFBidirectionalBound R M γ δs δ T =
        R ^ 2 / (γ * (T : ℝ)) + M ^ 2 * γ +
          4 * M ^ 2 * γ * (Real.sqrt (1 - δ) / δ) +
          8 * M ^ 2 * γ * (Real.sqrt (10 * (1 - δs)) / (δs * δ)) := by
    rw [safeEFBidirectionalBound_def]
    field_simp [hγ.ne', hT_pos.ne']
    ring
  have hbound_nonneg : 0 ≤ safeEFBidirectionalBound R M γ δs δ T := by
    rw [safeEFBidirectionalBound_def]
    positivity
  rcases hDich with hcard_ge | hsum_le
  · have hRegret :
        (∑ t ∈ B, γ * (distAverage n f (xSeq t) - distAverage n f xStar)) +
          (∑ _t ∈ N, γ * (c - distAverage n g xStar)) ≤
        safeEFBidirectionalBound R M γ δs δ T :=
      safeEF_bidirectional_regret_le (c := c) (C0 := C0) (Ci := Ci) hn hγ.le hf hg hf' hg'
        hC0 hCi hR T
    have hg_star : distAverage n g xStar ≤ 0 := mem_feasibleSet_iff.mp hxStar
    have hN_nonneg : 0 ≤ ∑ _t ∈ N, γ * (c - distAverage n g xStar) :=
      sum_nonneg fun _ _ ↦ mul_nonneg hγ.le (by linarith)
    have hB_le :
        ∑ t ∈ B, γ * (distAverage n f (xSeq t) - distAverage n f xStar) ≤
          safeEFBidirectionalBound R M γ δs δ T := by
      linarith
    have hinv_le : (γ * (#B : ℝ))⁻¹ ≤ 2 / (γ * (T : ℝ)) := by
      have h1 : γ * ((T : ℝ) / 2) ≤ γ * (#B : ℝ) :=
        mul_le_mul_of_nonneg_left hcard_ge hγ.le
      have h2 : (γ * (#B : ℝ))⁻¹ ≤ (γ * ((T : ℝ) / 2))⁻¹ :=
        inv_anti₀ (by positivity) h1
      have h3 : (γ * ((T : ℝ) / 2))⁻¹ = 2 / (γ * (T : ℝ)) := by field_simp
      linarith
    calc distAverage n f (safeEFAvgIter n c g xSeq T) - distAverage n f xStar
      _ ≤ (γ * (#B : ℝ))⁻¹ * ∑ t ∈ B, γ * (distAverage n f (xSeq t) - distAverage n f xStar) :=
        hjensen_sub
      _ ≤ (γ * (#B : ℝ))⁻¹ * safeEFBidirectionalBound R M γ δs δ T :=
        mul_le_mul_of_nonneg_left hB_le (by positivity)
      _ ≤ 2 / (γ * (T : ℝ)) * safeEFBidirectionalBound R M γ δs δ T :=
        mul_le_mul_of_nonneg_right hinv_le hbound_nonneg
      _ = R ^ 2 / (γ * (T : ℝ)) + M ^ 2 * γ +
            4 * M ^ 2 * γ * (Real.sqrt (1 - δ) / δ) +
            8 * M ^ 2 * γ * (Real.sqrt (10 * (1 - δs)) / (δs * δ)) := hrhs_eq
  · have hle_zero :
        (γ * (#B : ℝ))⁻¹ * ∑ t ∈ B, γ * (distAverage n f (xSeq t) - distAverage n f xStar) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hsum_le
    have hrhs_nonneg :
        0 ≤ R ^ 2 / (γ * (T : ℝ)) + M ^ 2 * γ +
            4 * M ^ 2 * γ * (Real.sqrt (1 - δ) / δ) +
            8 * M ^ 2 * γ * (Real.sqrt (10 * (1 - δs)) / (δs * δ)) := by
      rw [← hrhs_eq]
      positivity
    linarith

end TheoremD3

/-! ### 3. Explicit stepsize choice (Corollary D.4) and main rate (Theorem 4.2) -/

section CorollaryD4AndTheorem42

/-- For contraction parameters $\delta_s, \delta \in (0, 1]$, the normalized coefficient in the
bidirectional cumulative regret bound is strictly less than $16$:
$$\frac{1}{2} + \frac{1}{2} \delta \delta_s + 2 \sqrt{1 - \delta} \, \delta_s +
  4 \sqrt{10(1 - \delta_s)} < 16.$$ -/
theorem safeEF_bidirectional_coeff_lt_sixteen {δs δ : ℝ}
    (hδs : δs ∈ Set.Ioc 0 1) (hδ : δ ∈ Set.Ioc 0 1) :
    2⁻¹ + 2⁻¹ * (δ * δs) + 2 * Real.sqrt (1 - δ) * δs + 4 * Real.sqrt (10 * (1 - δs)) < 16 := by
  have hδs_pos : 0 < δs := hδs.1
  have hδs_le : δs ≤ 1 := hδs.2
  have hδ_pos : 0 < δ := hδ.1
  have hδ_le : δ ≤ 1 := hδ.2
  have hprod : δ * δs ≤ 1 := by nlinarith
  have hsqrt_δ : Real.sqrt (1 - δ) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hterm2 : 2 * Real.sqrt (1 - δ) * δs ≤ 2 := by
    nlinarith [Real.sqrt_nonneg (1 - δ)]
  have hsqrt_10 : Real.sqrt (10 * (1 - δs)) < 13 / 4 := by
    have hlt : 10 * (1 - δs) < (13 / 4 : ℝ) ^ 2 := by linarith
    have hsq := (Real.sqrt_lt_sqrt_iff (by linarith)).mpr hlt
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 13 / 4)] using hsq
  linarith

/-- For contraction parameters $\delta_s, \delta \in (0, 1]$, the normalized rate constant satisfies
$$1 + \delta_s \delta + 4 \sqrt{(1 - \delta) \delta_s} + 8 \sqrt{10(1 - \delta_s)} \le 32.$$ -/
theorem safeEF_bidirectional_rate_coeff_le_thirty_two {δs δ : ℝ}
    (hδs : δs ∈ Set.Ioc 0 1) (hδ : δ ∈ Set.Ioc 0 1) :
    1 + δs * δ + 4 * Real.sqrt ((1 - δ) * δs) + 8 * Real.sqrt (10 * (1 - δs)) ≤ 32 := by
  have hδs_pos : 0 < δs := hδs.1
  have hδs_le : δs ≤ 1 := hδs.2
  have hδ_pos : 0 < δ := hδ.1
  have hδ_le : δ ≤ 1 := hδ.2
  have hprod : δs * δ ≤ 1 := by nlinarith
  have hsqrt1 : Real.sqrt ((1 - δ) * δs) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  have hsqrt_10 : Real.sqrt (10 * (1 - δs)) < 13 / 4 := by
    have hlt : 10 * (1 - δs) < (13 / 4 : ℝ) ^ 2 := by linarith
    have hsq := (Real.sqrt_lt_sqrt_iff (by linarith)).mpr hlt
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 13 / 4)] using hsq
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Corollary D.4** of `arXiv:2505.06053v1`:
With the explicit stepsize $\gamma = \frac{R\sqrt{\delta_s \delta}}{M\sqrt{T}}$ and threshold
$c = \frac{32 R M}{\sqrt{\delta_s \delta T}}$, condition `\eqref{eq:dnqwjdnqwqwdw}` holds strictly
($\mathrm{safeEFBidirectionalBound}(R, M, \gamma, \delta_s, \delta, T) < 16 R^2 =
\frac{T}{2} \gamma c$),
the feasible step set $\mathcal{B}$ is nonempty, and the ergodic iterate $\overline{x}^T$ of
`Safe-EF` satisfies
$$f(\overline{x}^T) - f(x^*) \le \frac{32 M R}{\sqrt{\delta_s \delta T}}
  \quad \text{and} \quad
  g(\overline{x}^T) \le \frac{32 M R}{\sqrt{\delta_s \delta T}}.$$ -/
theorem safeEF_stepsize_choice {n : ℕ} (hn : 0 < n) {R M δs δ : ℝ} (hR_pos : 0 < R)
    (hM_pos : 0 < M) {C0 : E → E} {Ci : Fin n → E → E}
    {f g : Fin n → E → ℝ} {f' g' : Fin n → E → E}
    (hf : ∀ i : Fin n, IsConvexSubgradOracle (f i) (f' i))
    (hg : ∀ i : Fin n, IsConvexSubgradOracle (g i) (g' i))
    (hf' : ∀ i : Fin n, HasBoundedSubgradOracle M (f' i))
    (hg' : ∀ i : Fin n, HasBoundedSubgradOracle M (g' i))
    (hC0 : IsContractiveCompressor δs C0)
    (hCi : ∀ i : Fin n, IsContractiveCompressor δ (Ci i))
    {x0 xStar : E} (hxStar : xStar ∈ feasibleSet n g) (hR : ‖x0 - xStar‖ ≤ R)
    {T : ℕ} (hT : 0 < T) :
    let γ := R * Real.sqrt (δs * δ) / (M * Real.sqrt (T : ℝ))
    let c := 32 * M * R / Real.sqrt (δs * δ * (T : ℝ))
    let s := safeEFIter n γ c C0 Ci g f' g' x0
    let xSeq := fun t ↦ (s t).x
    safeEFBidirectionalBound R M γ δs δ T < (T : ℝ) / 2 * γ * c ∧
      (safeEFFeasibleSteps n c g xSeq T).Nonempty ∧
      distAverage n f (safeEFAvgIter n c g xSeq T) - distAverage n f xStar ≤
        32 * M * R / Real.sqrt (δs * δ * (T : ℝ)) ∧
      distAverage n g (safeEFAvgIter n c g xSeq T) ≤
        32 * M * R / Real.sqrt (δs * δ * (T : ℝ)) := by
  intro γ c s xSeq
  have i0 : Fin n := ⟨0, hn⟩
  have hδs_pos : 0 < δs := hC0.delta_pos
  have hδ_pos : 0 < δ := (hCi i0).delta_pos
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqrt_T_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hsqrt_δ_pos : 0 < Real.sqrt (δs * δ) := Real.sqrt_pos.mpr (mul_pos hδs_pos hδ_pos)
  have hsqrt_all_pos : 0 < Real.sqrt (δs * δ * (T : ℝ)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hγ_sq : M ^ 2 * γ ^ 2 * (T : ℝ) = R ^ 2 * (δs * δ) := by
    dsimp [γ]
    have hsq1 : (Real.sqrt (δs * δ)) ^ 2 = δs * δ := Real.sq_sqrt (by positivity)
    have hsq2 : (Real.sqrt (T : ℝ)) ^ 2 = (T : ℝ) := Real.sq_sqrt hT_pos.le
    calc M ^ 2 * (R * Real.sqrt (δs * δ) / (M * Real.sqrt (T : ℝ))) ^ 2 * (T : ℝ)
      _ = M ^ 2 * (R ^ 2 * (Real.sqrt (δs * δ)) ^ 2 / (M ^ 2 * (Real.sqrt (T : ℝ)) ^ 2)) *
            (T : ℝ) := by ring
      _ = M ^ 2 * (R ^ 2 * (δs * δ) / (M ^ 2 * (T : ℝ))) * (T : ℝ) := by rw [hsq1, hsq2]
      _ = R ^ 2 * (δs * δ) := by
        field_simp [hM_pos.ne', hT_pos.ne']
  have hbound_rew :
      safeEFBidirectionalBound R M γ δs δ T =
        R ^ 2 * (2⁻¹ + 2⁻¹ * (δ * δs) + 2 * Real.sqrt (1 - δ) * δs +
          4 * Real.sqrt (10 * (1 - δs))) := by
    calc safeEFBidirectionalBound R M γ δs δ T
      _ = 2⁻¹ * R ^ 2 + 2⁻¹ * (M ^ 2 * γ ^ 2 * (T : ℝ)) +
            (M ^ 2 * γ ^ 2 * (T : ℝ)) * (2 * Real.sqrt (1 - δ) / δ) +
            (M ^ 2 * γ ^ 2 * (T : ℝ)) * (4 * Real.sqrt (10 * (1 - δs)) / (δs * δ)) := by
        rw [safeEFBidirectionalBound_def]; ring
      _ = 2⁻¹ * R ^ 2 + 2⁻¹ * (R ^ 2 * (δs * δ)) +
            (R ^ 2 * (δs * δ)) * (2 * Real.sqrt (1 - δ) / δ) +
            (R ^ 2 * (δs * δ)) * (4 * Real.sqrt (10 * (1 - δs)) / (δs * δ)) := by
        rw [hγ_sq]
      _ = R ^ 2 * (2⁻¹ + 2⁻¹ * (δ * δs) + 2 * Real.sqrt (1 - δ) * δs +
            4 * Real.sqrt (10 * (1 - δs))) := by
        field_simp [hδ_pos.ne', hδs_pos.ne']
  have hTγc : (T : ℝ) / 2 * γ * c = 16 * R ^ 2 := by
    dsimp [γ, c]
    rw [Real.sqrt_mul (by positivity : 0 ≤ δs * δ)]
    have hsq_T : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) :=
      Real.mul_self_sqrt hT_pos.le
    field_simp [hM_pos.ne', hsqrt_T_pos.ne', hsqrt_δ_pos.ne']
    nlinarith [hsq_T]
  have hBound : safeEFBidirectionalBound R M γ δs δ T < (T : ℝ) / 2 * γ * c := by
    rw [hbound_rew, hTγc]
    have hcoeff := safeEF_bidirectional_coeff_lt_sixteen hC0.1 (hCi i0).1
    nlinarith [sq_pos_of_pos hR_pos]
  obtain ⟨hB_ne, _⟩ :=
    safeEF_lemma2_bidirectional_dichotomy hn hγ_pos.le hc_pos.le hf hg hf' hg' hC0 hCi hxStar hR
      T hBound
  obtain ⟨hf_upper, hg_upper⟩ :=
    safeEF_bidirectional_upper_bound hn hγ_pos hc_pos.le hf hg hf' hg' hC0 hCi hxStar hR hT hBound
  have hrhs_le_c :
      R ^ 2 / (γ * (T : ℝ)) + M ^ 2 * γ +
        4 * M ^ 2 * γ * (Real.sqrt (1 - δ) / δ) +
        8 * M ^ 2 * γ * (Real.sqrt (10 * (1 - δs)) / (δs * δ)) ≤ c := by
    have hrhs_eq :
        R ^ 2 / (γ * (T : ℝ)) + M ^ 2 * γ +
          4 * M ^ 2 * γ * (Real.sqrt (1 - δ) / δ) +
          8 * M ^ 2 * γ * (Real.sqrt (10 * (1 - δs)) / (δs * δ)) =
          2 / (γ * (T : ℝ)) * safeEFBidirectionalBound R M γ δs δ T := by
      rw [safeEFBidirectionalBound_def]
      field_simp [hγ_pos.ne', hT_pos.ne']
      ring
    have hc_eq : 2 / (γ * (T : ℝ)) * ((T : ℝ) / 2 * γ * c) = c := by
      field_simp [hγ_pos.ne', hT_pos.ne']
    rw [hrhs_eq, ← hc_eq]
    exact mul_le_mul_of_nonneg_left hBound.le (by positivity)
  exact ⟨hBound, hB_ne, hf_upper.trans hrhs_le_c, hg_upper⟩

/-- **Theorem 4.2** of `arXiv:2505.06053v1`:
For any distributed constrained problem instance in `InProblemClassRM n R M f g f' g' x0 xStar`
with $R > 0$, $M > 0$, $n > 0$, $T > 0$, server compressor $\mathcal{C}_0 \in \mathbb{C}(\delta_s)$,
and worker compressors $\{\mathcal{C}_i\}_{i=1}^n \subseteq \mathbb{C}(\delta)$, there exist a
stepsize $\gamma > 0$ and threshold $c > 0$ such that the feasible step set $\mathcal{B}$ of
`Safe-EF` is nonempty and its ergodic output $\overline{x}^T$ satisfies
$$f(\overline{x}^T) - f(x^*) \le \frac{32 R M}{\sqrt{\delta_s \delta T}}
  \quad \text{and} \quad
  g(\overline{x}^T) \le \frac{32 R M}{\sqrt{\delta_s \delta T}}.$$ -/
theorem safeEF_bidirectional_convergence {n : ℕ} (hn : 0 < n) {R M δs δ : ℝ} (hR_pos : 0 < R)
    (hM_pos : 0 < M) {C0 : E → E} {Ci : Fin n → E → E}
    {f g : Fin n → E → ℝ} {f' g' : Fin n → E → E} {x0 xStar : E}
    (hProb : InProblemClassRM n R M f g f' g' x0 xStar)
    (hC0 : IsContractiveCompressor δs C0)
    (hCi : ∀ i : Fin n, IsContractiveCompressor δ (Ci i))
    {T : ℕ} (hT : 0 < T) :
    ∃ γ > 0, ∃ c > 0,
      let s := safeEFIter n γ c C0 Ci g f' g' x0
      let xSeq := fun t ↦ (s t).x
      (safeEFFeasibleSteps n c g xSeq T).Nonempty ∧
        distAverage n f (safeEFAvgIter n c g xSeq T) - distAverage n f xStar ≤
          32 * R * M / Real.sqrt (δs * δ * (T : ℝ)) ∧
        distAverage n g (safeEFAvgIter n c g xSeq T) ≤
          32 * R * M / Real.sqrt (δs * δ * (T : ℝ)) := by
  rcases inProblemClassRM_iff.mp hProb with ⟨hf, hg, hf', hg', hxStar, _, hR⟩
  have i0 : Fin n := ⟨0, hn⟩
  have hδs_pos : 0 < δs := hC0.delta_pos
  have hδ_pos : 0 < δ := (hCi i0).delta_pos
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  refine ⟨R * Real.sqrt (δs * δ) / (M * Real.sqrt (T : ℝ)), by positivity,
    32 * M * R / Real.sqrt (δs * δ * (T : ℝ)), by positivity, ?_⟩
  obtain ⟨_, hB_ne, hf_le, hg_le⟩ :=
    safeEF_stepsize_choice hn hR_pos hM_pos hf hg hf' hg' hC0 hCi hxStar hR hT
  have hcomm : 32 * M * R / Real.sqrt (δs * δ * (T : ℝ)) =
      32 * R * M / Real.sqrt (δs * δ * (T : ℝ)) := by ring
  exact ⟨hB_ne, hcomm ▸ hf_le, hcomm ▸ hg_le⟩

/-- Joint intended-domain non-vacuity witness for `safeEF_stepsize_choice` and
`safeEF_bidirectional_convergence` on $E = \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) with $n = 2$
heterogeneous nonsmooth workers ($f_0(x) = |x_0|$, $f_1(x) = |x_1|$, $g_0(x) = |x_0| - 1$,
$g_1(x) = |x_1| - 1$), strictly contractive Top-$1$ compression ($\delta_s = \delta = 1/2 < 1$) on
both the server and workers, and non-optimal initial iterate $x^0 = (2, 0) \ne (0, 0) = x^*$. -/
theorem exists_safeEF_bidirectional_convergence :
    ∃ (R M δs δ : ℝ) (C0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (Ci : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (f g : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (f' g' : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x0 xStar : EuclideanSpace ℝ (Fin 2)) (T : ℕ),
      0 < R ∧ 0 < M ∧ δs < 1 ∧ δ < 1 ∧ 0 < T ∧ x0 ≠ xStar ∧ f 0 ≠ f 1 ∧ g 0 ≠ g 1 ∧
      InProblemClassRM 2 R M f g f' g' x0 xStar ∧
      IsContractiveCompressor δs C0 ∧
      (∀ i : Fin 2, IsContractiveCompressor δ (Ci i)) ∧
      ∃ γ > 0, ∃ c > 0,
        let s := safeEFIter 2 γ c C0 Ci g f' g' x0
        let xSeq := fun t ↦ (s t).x
        (safeEFFeasibleSteps 2 c g xSeq T).Nonempty ∧
          distAverage 2 f (safeEFAvgIter 2 c g xSeq T) - distAverage 2 f xStar ≤
            32 * R * M / Real.sqrt (δs * δ * (T : ℝ)) ∧
          distAverage 2 g (safeEFAvgIter 2 c g xSeq T) ≤
            32 * R * M / Real.sqrt (δs * δ * (T : ℝ)) := by
  let signR : ℝ → ℝ := fun r ↦ if 0 ≤ r then 1 else -1
  have hsign_conv : ∀ r s : ℝ, |r| + signR r * (s - r) ≤ |s| := fun r s ↦ by
    dsimp only [signR]; split_ifs with hr
    · rw [abs_of_nonneg hr]; linarith [le_abs_self s]
    · rw [abs_of_neg (not_le.mp hr)]; linarith [neg_le_abs s]
  have hsign_sq : ∀ r : ℝ, (signR r) ^ 2 = 1 := fun r ↦ by
    dsimp only [signR]; split_ifs <;> norm_num
  let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦ |x i|
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦ |x i| - 1
  let f' : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun i x ↦ EuclideanSpace.single i (signR (x i))
  let x0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
  let xStar : EuclideanSpace ℝ (Fin 2) := 0
  let C0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := topKCompressor 1
  let Ci : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ C0
  have hsingle_inner : ∀ (i : Fin 2) (a : ℝ) (z : EuclideanSpace ℝ (Fin 2)),
      ⟪(EuclideanSpace.single i a : EuclideanSpace ℝ (Fin 2)), z⟫_ℝ = a * z i := fun i a z ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    fin_cases i <;> simp [dotProduct, EuclideanSpace.single, mul_comm]
  have hf : ∀ i : Fin 2, IsConvexSubgradOracle (f i) (f' i) := fun i x y ↦ by
    dsimp only [f, f']; rw [hsingle_inner, PiLp.sub_apply]; exact hsign_conv (x i) (y i)
  have hg : ∀ i : Fin 2, IsConvexSubgradOracle (g i) (f' i) := fun i x y ↦ by
    dsimp only [g, f']; rw [hsingle_inner, PiLp.sub_apply]; linarith [hsign_conv (x i) (y i)]
  have hf' : ∀ i : Fin 2, HasBoundedSubgradOracle 1 (f' i) := fun i x ↦ by
    have hsq : ‖f' i x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      fin_cases i <;> simp [f', EuclideanSpace.single, PiLp.single_apply, hsign_sq]
    exact (abs_le_of_sq_le_sq' (by linarith) zero_le_one).2
  have hxStar_feas : xStar ∈ feasibleSet 2 g := by
    simp [feasibleSet_def, distAverage_apply, Fin.sum_univ_two, g, xStar]
  have hmin : ∀ x ∈ feasibleSet 2 g, distAverage 2 f xStar ≤ distAverage 2 f x := fun x _ ↦ by
    have h0 : distAverage 2 f xStar = 0 := by simp [distAverage_apply, f, xStar]
    rw [h0, distAverage_apply, Fin.sum_univ_two]; dsimp only [f]; positivity
  have hR : ‖x0 - xStar‖ ≤ 2 := by
    have hsq : ‖x0 - xStar‖ ^ 2 = 4 := by
      rw [sub_zero, EuclideanSpace.norm_sq_eq]
      simp [x0, EuclideanSpace.single, PiLp.single_apply]
      norm_num
    exact (abs_le_of_sq_le_sq' (by linarith) (by norm_num)).2
  have hProb : InProblemClassRM 2 2 1 f g f' f' x0 xStar :=
    ⟨hf, hg, hf', hf', hxStar_feas, hmin, hR⟩
  have hC0 : IsContractiveCompressor (1 / 2 : ℝ) C0 := by
    simpa [C0] using isContractiveCompressor_topKCompressor (d := 2) (K := 1) le_rfl (by decide)
  have hx0_ne : x0 ≠ xStar := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [x0, xStar, EuclideanSpace.single] at h0
  have hf_ne : f 0 ≠ f 1 := fun h ↦ by
    have h0 := congrFun h x0
    simp [f, x0, EuclideanSpace.single] at h0
  have hg_ne : g 0 ≠ g 1 := fun h ↦ by
    have h0 := congrFun h x0
    simp [g, x0, EuclideanSpace.single] at h0
  refine ⟨2, 1, 1 / 2, 1 / 2, C0, Ci, f, g, f', f', x0, xStar, 10, by norm_num, by norm_num,
    by norm_num, by norm_num, by decide, hx0_ne, hf_ne, hg_ne, hProb, hC0, fun _ ↦ hC0,
    safeEF_bidirectional_convergence (by decide) (by norm_num) (by norm_num) hProb hC0
      (fun _ ↦ hC0) (by decide)⟩

end CorollaryD4AndTheorem42

end Papers.arxiv_2505_06053
