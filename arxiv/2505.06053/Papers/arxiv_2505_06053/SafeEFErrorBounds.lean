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

public import Papers.arxiv_2505_06053.AlgorithmDefs

/-!
# Virtual-Iterate Regret and Compression Error Bounds for Safe-EF

Formalization of Appendix D (Lemma D.1 and server error bounds) and Appendix F (Lemma F.2) of
`arXiv:2505.06053v1`, establishing the deterministic one-step virtual-iterate expansion,
telescoped subgradient regret inequality, and uniform worker/server compression error bounds for
bidirectional `Safe-EF`:

1. **Virtual-iterate expansion and regret bound (Lemma D.1)**: one-step and telescoped
   virtual-iterate distance bounds (`safeEF_one_step_inner_le`, `safeEF_sum_inner_le`) and split
   feasible/infeasible subgradient regret inequality (`safeEF_lemma2_bi`).
2. **Worker and server compression error bounds (Lemma F.2 and Appendix D)**: uniform bounds on
   local worker error memories (`norm_safeEFIter_workerError_sq_le`,
   `norm_safeEFIter_workerError_le`, `norm_safeEFWorkerErrorAvg_le`), compressed worker messages
   (`IsContractiveCompressor.norm_apply_sq_le`, `norm_safeEFWorkerMsg_sq_le`,
   `norm_safeEFWorkerMsg_le`, `norm_safeEFWorkerMsgAvg_le`, `norm_safeEFWorkerMsgAvg_sq_le`), and
   downlink server compression errors (`norm_safeEFServerError_sq_le`,
   `norm_safeEFServerError_le`).

All declarations live in `namespace Papers.arxiv_2505_06053` under standard Lean axioms.

## Main declarations

- **Virtual-iterate regret bound (Lemma D.1)**:
  `safeEF_one_step_inner_le`, `safeEF_sum_inner_le`, `safeEF_lemma2_bi`.
- **Worker and server compression error bounds (Lemma F.2 & Appendix D)**:
  `norm_safeEFIter_workerError_sq_le`, `norm_safeEFIter_workerError_le`,
  `norm_safeEFWorkerErrorAvg_le`, `IsContractiveCompressor.norm_apply_sq_le`,
  `norm_safeEFWorkerMsg_sq_le`, `norm_safeEFWorkerMsg_le`, `norm_safeEFWorkerMsgAvg_le`,
  `norm_safeEFWorkerMsgAvg_sq_le`, `norm_safeEFServerError_sq_le`, `norm_safeEFServerError_le`.

## Source correspondence

From `main.tex` (`arXiv:2505.06053v1`):

- `\label{lem:lemma2_bi}` (Appendix D, Lemma D.1, lines 1211–1292):
  `safeEF_one_step_inner_le`, `safeEF_sum_inner_le`, `safeEF_lemma2_bi`.
- `\label{lem:bound_et}` (Appendix F, Lemma F.2, lines 1778–1797) and Appendix D lines 1328–1371:
  `norm_safeEFIter_workerError_sq_le`, `norm_safeEFIter_workerError_le`,
  `norm_safeEFWorkerErrorAvg_le`, `norm_safeEFWorkerMsg_sq_le`, `norm_safeEFWorkerMsgAvg_sq_le`,
  `norm_safeEFServerError_sq_le`, `norm_safeEFServerError_le`.

## Formalization Notes

None.
-/

public section

open Finset BigOperators Optimization
open scoped InnerProductSpace

namespace Papers.arxiv_2505_06053

/-! ### 1. Virtual-iterate expansion and Lemma D.1 -/

section LemmaD1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One-step virtual-iterate distance expansion for `Safe-EF`:
since $\hat{x}^{t+1} = \hat{x}^t - \gamma h^t$ and
$x^t - x = (\hat{x}^t - x) - \hat{e}^t + \gamma e^t$, for $\gamma \ge 0$ we have
$$2 \gamma \langle h^t, x^t - x \rangle \le
  \|\hat{x}^t - x\|^2 - \|\hat{x}^{t+1} - x\|^2 + \gamma^2 \|h^t\|^2 +
  2 \gamma^2 \|h^t\| \|e^t\| + 2 \gamma \|h^t\| \|\hat{e}^t\|.$$ -/
theorem safeEF_one_step_inner_le {n : ℕ} {γ c : ℝ} (hγ : 0 ≤ γ) (C0 : E → E)
    (Ci : Fin n → E → E) (g : Fin n → E → ℝ) (f' g' : Fin n → E → E)
    (s : SafeEFState n E) (x : E) :
    2 * γ * ⟪safeEFDirAvg n c g f' g' s.x, s.x - x⟫_ℝ ≤
      ‖safeEFVirtualIter γ s - x‖ ^ 2 -
        ‖safeEFVirtualIter γ (safeEFStep n γ c C0 Ci g f' g' s) - x‖ ^ 2 +
      γ ^ 2 * ‖safeEFDirAvg n c g f' g' s.x‖ ^ 2 +
      2 * γ ^ 2 * ‖safeEFDirAvg n c g f' g' s.x‖ * ‖safeEFWorkerErrorAvg s‖ +
      2 * γ * ‖safeEFDirAvg n c g f' g' s.x‖ * ‖safeEFServerError s‖ := by
  set h := safeEFDirAvg n c g f' g' s.x
  set xhat := safeEFVirtualIter γ s
  set eAvg := safeEFWorkerErrorAvg s
  set eHat := safeEFServerError s
  have hstep :
      safeEFVirtualIter γ (safeEFStep n γ c C0 Ci g f' g' s) - x = (xhat - x) - γ • h := by
    rw [safeEFVirtualIter_step, sub_right_comm]
  have hnorm_sq :
      ‖safeEFVirtualIter γ (safeEFStep n γ c C0 Ci g f' g' s) - x‖ ^ 2 =
        ‖xhat - x‖ ^ 2 - 2 * γ * ⟪h, xhat - x⟫_ℝ + γ ^ 2 * ‖h‖ ^ 2 := by
    rw [hstep, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (xhat - x) h,
      norm_smul, Real.norm_of_nonneg hγ, mul_pow]
    ring
  have hdecomp : s.x - x = (xhat - x) + γ • eAvg - eHat := by
    dsimp [xhat, eAvg, eHat]
    rw [safeEFVirtualIter_def, safeEFServerError_def]
    abel
  have hinner_split :
      2 * γ * ⟪h, s.x - x⟫_ℝ =
        2 * γ * ⟪h, xhat - x⟫_ℝ + 2 * γ ^ 2 * ⟪h, eAvg⟫_ℝ + 2 * γ * ⟪h, -eHat⟫_ℝ := by
    rw [hdecomp, sub_eq_add_neg, inner_add_right, inner_add_right, real_inner_smul_right]
    ring
  have hcs_e : ⟪h, eAvg⟫_ℝ ≤ ‖h‖ * ‖eAvg‖ := real_inner_le_norm h eAvg
  have hcs_ehat : ⟪h, -eHat⟫_ℝ ≤ ‖h‖ * ‖eHat‖ := by
    simpa only [norm_neg] using real_inner_le_norm h (-eHat)
  have h1 : 2 * γ ^ 2 * ⟪h, eAvg⟫_ℝ ≤ 2 * γ ^ 2 * ‖h‖ * ‖eAvg‖ := by
    have := mul_le_mul_of_nonneg_left hcs_e (by positivity : 0 ≤ 2 * γ ^ 2)
    linarith
  have h2 : 2 * γ * ⟪h, -eHat⟫_ℝ ≤ 2 * γ * ‖h‖ * ‖eHat‖ := by
    have := mul_le_mul_of_nonneg_left hcs_ehat (by positivity : 0 ≤ 2 * γ)
    linarith
  linarith

/-- Telescoped virtual-iterate inner-product bound over $t \in \{0, \dots, T - 1\}$ along the
`Safe-EF` trajectory `safeEFIter`. -/
theorem safeEF_sum_inner_le {n : ℕ} {γ c : ℝ} (hγ : 0 ≤ γ) (C0 : E → E)
    (Ci : Fin n → E → E) (g : Fin n → E → ℝ) (f' g' : Fin n → E → E) (x0 x : E) (T : ℕ) :
    let s := safeEFIter n γ c C0 Ci g f' g' x0
    let xSeq := fun t ↦ (s t).x
    ∑ t ∈ Finset.range T, γ * ⟪safeEFDirAvg n c g f' g' (xSeq t), xSeq t - x⟫_ℝ ≤
      2⁻¹ * ‖x0 - x‖ ^ 2 +
      2⁻¹ * (∑ t ∈ Finset.range T, γ ^ 2 * ‖safeEFDirAvg n c g f' g' (xSeq t)‖ ^ 2) +
      (∑ t ∈ Finset.range T,
        γ ^ 2 * ‖safeEFDirAvg n c g f' g' (xSeq t)‖ * ‖safeEFWorkerErrorAvg (s t)‖) +
      (∑ t ∈ Finset.range T,
        γ * ‖safeEFDirAvg n c g f' g' (xSeq t)‖ * ‖safeEFServerError (s t)‖) := by
  intro s xSeq
  have hstep : ∀ t ∈ Finset.range T,
      2 * (γ * ⟪safeEFDirAvg n c g f' g' (xSeq t), xSeq t - x⟫_ℝ) ≤
        (‖safeEFVirtualIter γ (s t) - x‖ ^ 2 - ‖safeEFVirtualIter γ (s (t + 1)) - x‖ ^ 2) +
        γ ^ 2 * ‖safeEFDirAvg n c g f' g' (xSeq t)‖ ^ 2 +
        2 * (γ ^ 2 * ‖safeEFDirAvg n c g f' g' (xSeq t)‖ * ‖safeEFWorkerErrorAvg (s t)‖) +
        2 * (γ * ‖safeEFDirAvg n c g f' g' (xSeq t)‖ * ‖safeEFServerError (s t)‖) := by
    intro t _
    have h := safeEF_one_step_inner_le (c := c) hγ C0 Ci g f' g' (s t) x
    dsimp [xSeq, s] at h ⊢
    linarith
  have hsum := sum_le_sum hstep
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib] at hsum
  have hmul_lhs :
      (∑ t ∈ Finset.range T, 2 * (γ * ⟪safeEFDirAvg n c g f' g' (xSeq t), xSeq t - x⟫_ℝ)) =
        2 * ∑ t ∈ Finset.range T, γ * ⟪safeEFDirAvg n c g f' g' (xSeq t), xSeq t - x⟫_ℝ := by
    rw [← mul_sum]
  have hmul_e :
      (∑ t ∈ Finset.range T,
          2 * (γ ^ 2 * ‖safeEFDirAvg n c g f' g' (xSeq t)‖ * ‖safeEFWorkerErrorAvg (s t)‖)) =
        2 * ∑ t ∈ Finset.range T,
          γ ^ 2 * ‖safeEFDirAvg n c g f' g' (xSeq t)‖ * ‖safeEFWorkerErrorAvg (s t)‖ := by
    rw [← mul_sum]
  have hmul_ehat :
      (∑ t ∈ Finset.range T,
          2 * (γ * ‖safeEFDirAvg n c g f' g' (xSeq t)‖ * ‖safeEFServerError (s t)‖)) =
        2 * ∑ t ∈ Finset.range T,
          γ * ‖safeEFDirAvg n c g f' g' (xSeq t)‖ * ‖safeEFServerError (s t)‖ := by
    rw [← mul_sum]
  have htele :
      ∑ t ∈ Finset.range T,
          (‖safeEFVirtualIter γ (s t) - x‖ ^ 2 - ‖safeEFVirtualIter γ (s (t + 1)) - x‖ ^ 2) =
        ‖x0 - x‖ ^ 2 - ‖safeEFVirtualIter γ (s T) - x‖ ^ 2 := by
    have hsub := sum_range_sub' (fun t ↦ ‖safeEFVirtualIter γ (s t) - x‖ ^ 2) T
    simpa [s] using hsub
  have hnonneg : 0 ≤ ‖safeEFVirtualIter γ (s T) - x‖ ^ 2 := sq_nonneg _
  linarith

/-- **Lemma D.1** of `arXiv:2505.06053v1`:
For any reference point $x \in E$, the iterates $x^t$ of `Safe-EF` satisfy
$$\sum_{t \in \mathcal{B}} \gamma (f(x^t) - f(x)) + \sum_{t \in \mathcal{N}} \gamma (c - g(x)) \le
  \frac{1}{2} \|x^0 - x\|^2 + \frac{1}{2} \sum_{t=0}^{T-1} \gamma^2 \|h^t\|^2 +
  \sum_{t=0}^{T-1} \gamma^2 \|h^t\| \|e^t\| + \sum_{t=0}^{T-1} \gamma \|h^t\| \|\hat{e}^t\|.$$ -/
theorem safeEF_lemma2_bi {n : ℕ} {γ c : ℝ} (hγ : 0 ≤ γ) {C0 : E → E} {Ci : Fin n → E → E}
    {f g : Fin n → E → ℝ} {f' g' : Fin n → E → E}
    (hf : ∀ i : Fin n, IsConvexSubgradOracle (f i) (f' i))
    (hg : ∀ i : Fin n, IsConvexSubgradOracle (g i) (g' i))
    (x0 x : E) (T : ℕ) :
    let s := safeEFIter n γ c C0 Ci g f' g' x0
    let xSeq := fun t ↦ (s t).x
    (∑ t ∈ safeEFFeasibleSteps n c g xSeq T,
        γ * (distAverage n f (xSeq t) - distAverage n f x)) +
      (∑ _t ∈ safeEFInfeasibleSteps n c g xSeq T,
        γ * (c - distAverage n g x)) ≤
      2⁻¹ * ‖x0 - x‖ ^ 2 +
      2⁻¹ * (∑ t ∈ Finset.range T, γ ^ 2 * ‖safeEFDirAvg n c g f' g' (xSeq t)‖ ^ 2) +
      (∑ t ∈ Finset.range T,
        γ ^ 2 * ‖safeEFDirAvg n c g f' g' (xSeq t)‖ * ‖safeEFWorkerErrorAvg (s t)‖) +
      (∑ t ∈ Finset.range T,
        γ * ‖safeEFDirAvg n c g f' g' (xSeq t)‖ * ‖safeEFServerError (s t)‖) := by
  intro s xSeq
  have hB :
      ∑ t ∈ safeEFFeasibleSteps n c g xSeq T,
          γ * (distAverage n f (xSeq t) - distAverage n f x) ≤
        ∑ t ∈ safeEFFeasibleSteps n c g xSeq T,
          γ * ⟪safeEFDirAvg n c g f' g' (xSeq t), xSeq t - x⟫_ℝ := by
    refine sum_le_sum fun t ht ↦ ?_
    have hle : distAverage n g (xSeq t) ≤ c := (mem_safeEFFeasibleSteps_iff.mp ht).2
    rw [safeEFDirAvg_of_le hle]
    exact mul_le_mul_of_nonneg_left
      ((IsConvexSubgradOracle.distAverage hf).sub_le_inner (xSeq t) x) hγ
  have hN :
      ∑ _t ∈ safeEFInfeasibleSteps n c g xSeq T, γ * (c - distAverage n g x) ≤
        ∑ t ∈ safeEFInfeasibleSteps n c g xSeq T,
          γ * ⟪safeEFDirAvg n c g f' g' (xSeq t), xSeq t - x⟫_ℝ := by
    refine sum_le_sum fun t ht ↦ ?_
    have hgt : c < distAverage n g (xSeq t) := (mem_safeEFInfeasibleSteps_iff.mp ht).2
    rw [safeEFDirAvg_of_gt hgt]
    have hsub := (IsConvexSubgradOracle.distAverage hg).sub_le_inner (xSeq t) x
    exact mul_le_mul_of_nonneg_left (by linarith) hγ
  have hsplit :=
    sum_range_eq_sum_safeEFFeasibleSteps_add_sum_safeEFInfeasibleSteps n c g xSeq T
      (fun t ↦ γ * ⟪safeEFDirAvg n c g f' g' (xSeq t), xSeq t - x⟫_ℝ)
  have htot :
      ∑ t ∈ Finset.range T, γ * ⟪safeEFDirAvg n c g f' g' (xSeq t), xSeq t - x⟫_ℝ ≤
        2⁻¹ * ‖x0 - x‖ ^ 2 +
        2⁻¹ * (∑ t ∈ Finset.range T, γ ^ 2 * ‖safeEFDirAvg n c g f' g' (xSeq t)‖ ^ 2) +
        (∑ t ∈ Finset.range T,
          γ ^ 2 * ‖safeEFDirAvg n c g f' g' (xSeq t)‖ * ‖safeEFWorkerErrorAvg (s t)‖) +
        (∑ t ∈ Finset.range T,
          γ * ‖safeEFDirAvg n c g f' g' (xSeq t)‖ * ‖safeEFServerError (s t)‖) :=
    safeEF_sum_inner_le (c := c) hγ C0 Ci g f' g' x0 x T
  linarith

end LemmaD1

/-! ### 2. Worker and server compression error bounds (Lemma F.2 & Appendix D) -/

section CompressionErrorBounds

/-- **Lemma F.2** of `arXiv:2505.06053v1`:
If worker $i$'s compressor $\mathcal{C}_i$ is $\delta$-contractive and its local subgradient
oracles $f'_i, g'_i$ are $M$-bounded, then for every iteration $t \ge 0$,
$$\|e_i^t\|^2 \le \frac{4(1 - \delta)}{\delta^2} M^2.$$ -/
theorem norm_safeEFIter_workerError_sq_le {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {n : ℕ} {γ c δ M : ℝ} {C0 : E → E} {Ci : Fin n → E → E}
    {g : Fin n → E → ℝ} {f' g' : Fin n → E → E} {i : Fin n}
    (hCi : IsContractiveCompressor δ (Ci i))
    (hf' : HasBoundedSubgradOracle M (f' i))
    (hg' : HasBoundedSubgradOracle M (g' i)) (x0 : E) (t : ℕ) :
    ‖(safeEFIter n γ c C0 Ci g f' g' x0 t).e i‖ ^ 2 ≤ 4 * (1 - δ) / δ ^ 2 * M ^ 2 := by
  have hδ_pos : 0 < δ := hCi.delta_pos
  have h1δ : 0 ≤ 1 - δ := hCi.one_sub_delta_nonneg
  induction t with
  | zero =>
    simp only [safeEFIter_zero, safeEFInit_e, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    positivity
  | succ t ih =>
    set s := safeEFIter n γ c C0 Ci g f' g' x0 t
    set h := safeEFDir n c g f' g' s.x i
    simp only [safeEFIter_succ, safeEFStep_e]
    have hstep := hCi.norm_add_sub_sq_le (s.e i) h
    have hh : ‖h‖ ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg h) (norm_safeEFDir_le hf' hg' s.x) 2
    have hcoef1 : 0 ≤ 1 - δ / 2 := by linarith [hCi.delta_le_one]
    have hcoef2 : 0 ≤ 2 * (1 - δ) / δ := by positivity
    have hcomb :
        (1 - δ / 2) * ‖s.e i‖ ^ 2 + (2 * (1 - δ) / δ) * ‖h‖ ^ 2 ≤
          (1 - δ / 2) * (4 * (1 - δ) / δ ^ 2 * M ^ 2) + (2 * (1 - δ) / δ) * M ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left ih hcoef1) (mul_le_mul_of_nonneg_left hh hcoef2)
    have hid :
        (1 - δ / 2) * (4 * (1 - δ) / δ ^ 2 * M ^ 2) + (2 * (1 - δ) / δ) * M ^ 2 =
          4 * (1 - δ) / δ ^ 2 * M ^ 2 := by
      field_simp [hδ_pos.ne']
      ring
    linarith

/-- Norm bound on worker $i$'s local error memory:
$$\|e_i^t\| \le \frac{2\sqrt{1 - \delta}}{\delta} M.$$ -/
theorem norm_safeEFIter_workerError_le {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {n : ℕ} {γ c δ M : ℝ} {C0 : E → E} {Ci : Fin n → E → E}
    {g : Fin n → E → ℝ} {f' g' : Fin n → E → E} {i : Fin n}
    (hCi : IsContractiveCompressor δ (Ci i))
    (hf' : HasBoundedSubgradOracle M (f' i))
    (hg' : HasBoundedSubgradOracle M (g' i)) (x0 : E) (t : ℕ) :
    ‖(safeEFIter n γ c C0 Ci g f' g' x0 t).e i‖ ≤ 2 * Real.sqrt (1 - δ) / δ * M := by
  have hδ_pos : 0 < δ := hCi.delta_pos
  have h1δ : 0 ≤ 1 - δ := hCi.one_sub_delta_nonneg
  have hM : 0 ≤ M := hf'.nonneg
  have hsq :=
    norm_safeEFIter_workerError_sq_le (γ := γ) (c := c) (C0 := C0) (g := g) hCi hf' hg' x0 t
  have hrhs_sq : (2 * Real.sqrt (1 - δ) / δ * M) ^ 2 = 4 * (1 - δ) / δ ^ 2 * M ^ 2 := by
    calc (2 * Real.sqrt (1 - δ) / δ * M) ^ 2
      _ = 4 * (Real.sqrt (1 - δ)) ^ 2 / δ ^ 2 * M ^ 2 := by ring
      _ = 4 * (1 - δ) / δ ^ 2 * M ^ 2 := by rw [Real.sq_sqrt h1δ]
  rw [← hrhs_sq] at hsq
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- Norm bound on the averaged worker compression error $e^t = \frac{1}{n} \sum_{i=1}^n e_i^t$:
for $0 < n$,
$$\|e^t\| \le \frac{2\sqrt{1 - \delta}}{\delta} M.$$ -/
theorem norm_safeEFWorkerErrorAvg_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (hn : 0 < n) {γ c δ M : ℝ} {C0 : E → E} {Ci : Fin n → E → E}
    {g : Fin n → E → ℝ} {f' g' : Fin n → E → E}
    (hCi : ∀ i : Fin n, IsContractiveCompressor δ (Ci i))
    (hf' : ∀ i : Fin n, HasBoundedSubgradOracle M (f' i))
    (hg' : ∀ i : Fin n, HasBoundedSubgradOracle M (g' i)) (x0 : E) (t : ℕ) :
    ‖safeEFWorkerErrorAvg (safeEFIter n γ c C0 Ci g f' g' x0 t)‖ ≤
      2 * Real.sqrt (1 - δ) / δ * M := by
  rw [safeEFWorkerErrorAvg_def]
  exact HasBoundedSubgradOracle.avg_norm_le hn
    (f' := fun i (_ : E) ↦ (safeEFIter n γ c C0 Ci g f' g' x0 t).e i)
    (fun i _ ↦ norm_safeEFIter_workerError_le (hCi i) (hf' i) (hg' i) x0 t) x0

/-- Any $\delta$-contractive compressor $\mathcal{C}$ satisfies
$\|\mathcal{C}(u)\|^2 \le 4 \|u\|^2$ for all $u \in E$. -/
theorem IsContractiveCompressor.norm_apply_sq_le {E : Type*} [SeminormedAddCommGroup E]
    {δ : ℝ} {C : E → E} (hC : IsContractiveCompressor δ C) (u : E) :
    ‖C u‖ ^ 2 ≤ 4 * ‖u‖ ^ 2 := by
  have hδ_pos : 0 < δ := hC.delta_pos
  have htri : ‖C u‖ ≤ ‖C u - u‖ + ‖u‖ := by
    simpa only [sub_add_cancel] using norm_add_le (C u - u) u
  have hsq1 : ‖C u‖ ^ 2 ≤ (‖C u - u‖ + ‖u‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg (C u)) htri 2
  have hsq2 : (‖C u - u‖ + ‖u‖) ^ 2 ≤ 2 * ‖C u - u‖ ^ 2 + 2 * ‖u‖ ^ 2 := by
    nlinarith [sq_nonneg (‖C u - u‖ - ‖u‖)]
  have hcontr : ‖C u - u‖ ^ 2 ≤ (1 - δ) * ‖u‖ ^ 2 := hC.norm_sub_sq_le u
  have hδ_nonneg : 0 ≤ δ * ‖u‖ ^ 2 := mul_nonneg hδ_pos.le (sq_nonneg _)
  linarith

/-- Squared norm bound on worker $i$'s compressed message
$v_i^t = \mathcal{C}_i(e_i^t + h_i^t)$ along the `Safe-EF` trajectory:
$$\|v_i^t\|^2 \le \frac{40 M^2}{\delta^2}.$$ -/
theorem norm_safeEFWorkerMsg_sq_le {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {n : ℕ} {γ c δ M : ℝ} {C0 : E → E} {Ci : Fin n → E → E}
    {g : Fin n → E → ℝ} {f' g' : Fin n → E → E} {i : Fin n}
    (hCi : IsContractiveCompressor δ (Ci i))
    (hf' : HasBoundedSubgradOracle M (f' i))
    (hg' : HasBoundedSubgradOracle M (g' i)) (x0 : E) (t : ℕ) :
    let s := safeEFIter n γ c C0 Ci g f' g' x0 t
    ‖Ci i (s.e i + safeEFDir n c g f' g' s.x i)‖ ^ 2 ≤ 40 * M ^ 2 / δ ^ 2 := by
  intro s
  set h := safeEFDir n c g f' g' s.x i
  have hδ_pos : 0 < δ := hCi.delta_pos
  have h1δ : 0 ≤ 1 - δ := hCi.one_sub_delta_nonneg
  have hC_sq : ‖Ci i (s.e i + h)‖ ^ 2 ≤ 4 * ‖s.e i + h‖ ^ 2 := hCi.norm_apply_sq_le (s.e i + h)
  have hsum_sq : ‖s.e i + h‖ ^ 2 ≤ 2 * ‖s.e i‖ ^ 2 + 2 * ‖h‖ ^ 2 := by
    have htri : ‖s.e i + h‖ ^ 2 ≤ (‖s.e i‖ + ‖h‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg (s.e i + h)) (norm_add_le (s.e i) h) 2
    nlinarith [sq_nonneg (‖s.e i‖ - ‖h‖)]
  have he_sq : ‖s.e i‖ ^ 2 ≤ 4 * (1 - δ) / δ ^ 2 * M ^ 2 :=
    norm_safeEFIter_workerError_sq_le hCi hf' hg' x0 t
  have hh_sq : ‖h‖ ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg h) (norm_safeEFDir_le hf' hg' s.x) 2
  have hcomb :
      8 * (4 * (1 - δ) / δ ^ 2 * M ^ 2) + 8 * M ^ 2 ≤ 40 * M ^ 2 / δ ^ 2 := by
    have hdiff :
        40 * M ^ 2 / δ ^ 2 - (8 * (4 * (1 - δ) / δ ^ 2 * M ^ 2) + 8 * M ^ 2) =
          8 * M ^ 2 * (1 + 3 * δ + δ * (1 - δ)) / δ ^ 2 := by
      field_simp [hδ_pos.ne']
      ring
    have hnonneg : 0 ≤ 8 * M ^ 2 * (1 + 3 * δ + δ * (1 - δ)) / δ ^ 2 := by positivity
    linarith
  linarith

/-- Norm bound on worker $i$'s compressed message $v_i^t = \mathcal{C}_i(e_i^t + h_i^t)$:
$$\|v_i^t\| \le \frac{\sqrt{40} M}{\delta}.$$ -/
theorem norm_safeEFWorkerMsg_le {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {n : ℕ} {γ c δ M : ℝ} {C0 : E → E} {Ci : Fin n → E → E}
    {g : Fin n → E → ℝ} {f' g' : Fin n → E → E} {i : Fin n}
    (hCi : IsContractiveCompressor δ (Ci i))
    (hf' : HasBoundedSubgradOracle M (f' i))
    (hg' : HasBoundedSubgradOracle M (g' i)) (x0 : E) (t : ℕ) :
    let s := safeEFIter n γ c C0 Ci g f' g' x0 t
    ‖Ci i (s.e i + safeEFDir n c g f' g' s.x i)‖ ≤ Real.sqrt 40 * M / δ := by
  intro s
  have hδ_pos : 0 < δ := hCi.delta_pos
  have hM : 0 ≤ M := hf'.nonneg
  have hsq : ‖Ci i (s.e i + safeEFDir n c g f' g' s.x i)‖ ^ 2 ≤ 40 * M ^ 2 / δ ^ 2 :=
    norm_safeEFWorkerMsg_sq_le hCi hf' hg' x0 t
  have hrhs_sq : (Real.sqrt 40 * M / δ) ^ 2 = 40 * M ^ 2 / δ ^ 2 := by
    calc (Real.sqrt 40 * M / δ) ^ 2
      _ = (Real.sqrt 40) ^ 2 * M ^ 2 / δ ^ 2 := by ring
      _ = 40 * M ^ 2 / δ ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
  rw [← hrhs_sq] at hsq
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- Norm bound on the aggregated worker message $v^t = \frac{1}{n} \sum_{i=1}^n v_i^t$:
for $0 < n$,
$$\|v^t\| \le \frac{\sqrt{40} M}{\delta}.$$ -/
theorem norm_safeEFWorkerMsgAvg_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (hn : 0 < n) {γ c δ M : ℝ} {C0 : E → E} {Ci : Fin n → E → E}
    {g : Fin n → E → ℝ} {f' g' : Fin n → E → E}
    (hCi : ∀ i : Fin n, IsContractiveCompressor δ (Ci i))
    (hf' : ∀ i : Fin n, HasBoundedSubgradOracle M (f' i))
    (hg' : ∀ i : Fin n, HasBoundedSubgradOracle M (g' i)) (x0 : E) (t : ℕ) :
    let s := safeEFIter n γ c C0 Ci g f' g' x0 t
    ‖(n : ℝ)⁻¹ • ∑ i : Fin n, Ci i (s.e i + safeEFDir n c g f' g' s.x i)‖ ≤
      Real.sqrt 40 * M / δ := by
  intro s
  exact HasBoundedSubgradOracle.avg_norm_le hn
    (f' := fun i (_ : E) ↦ Ci i (s.e i + safeEFDir n c g f' g' s.x i))
    (fun i _ ↦ norm_safeEFWorkerMsg_le (hCi i) (hf' i) (hg' i) x0 t) x0

/-- Squared norm bound on the aggregated worker message $v^t = \frac{1}{n} \sum_{i=1}^n v_i^t$:
for $0 < n$,
$$\|v^t\|^2 \le \frac{40 M^2}{\delta^2}.$$ -/
theorem norm_safeEFWorkerMsgAvg_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (hn : 0 < n) {γ c δ M : ℝ} {C0 : E → E} {Ci : Fin n → E → E}
    {g : Fin n → E → ℝ} {f' g' : Fin n → E → E}
    (hCi : ∀ i : Fin n, IsContractiveCompressor δ (Ci i))
    (hf' : ∀ i : Fin n, HasBoundedSubgradOracle M (f' i))
    (hg' : ∀ i : Fin n, HasBoundedSubgradOracle M (g' i)) (x0 : E) (t : ℕ) :
    let s := safeEFIter n γ c C0 Ci g f' g' x0 t
    ‖(n : ℝ)⁻¹ • ∑ i : Fin n, Ci i (s.e i + safeEFDir n c g f' g' s.x i)‖ ^ 2 ≤
      40 * M ^ 2 / δ ^ 2 := by
  intro s
  have hle :
      ‖(n : ℝ)⁻¹ • ∑ i : Fin n, Ci i (s.e i + safeEFDir n c g f' g' s.x i)‖ ≤
        Real.sqrt 40 * M / δ :=
    norm_safeEFWorkerMsgAvg_le (γ := γ) (c := c) (C0 := C0) (g := g) hn hCi hf' hg' x0 t
  have hsq :
      ‖(n : ℝ)⁻¹ • ∑ i : Fin n, Ci i (s.e i + safeEFDir n c g f' g' s.x i)‖ ^ 2 ≤
        (Real.sqrt 40 * M / δ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hrhs_sq : (Real.sqrt 40 * M / δ) ^ 2 = 40 * M ^ 2 / δ ^ 2 := by
    calc (Real.sqrt 40 * M / δ) ^ 2
      _ = (Real.sqrt 40) ^ 2 * M ^ 2 / δ ^ 2 := by ring
      _ = 40 * M ^ 2 / δ ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
  linarith

/-- Squared norm bound on the downlink server compression error $\hat{e}^t = w^t - x^t$
(Appendix D, lines 1341–1370 of `arXiv:2505.06053v1`):
$$\|\hat{e}^t\|^2 \le \gamma^2 \frac{160 (1 - \delta_s) M^2}{\delta_s^2 \delta^2}.$$ -/
theorem norm_safeEFServerError_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (hn : 0 < n) {γ c δs δ M : ℝ} {C0 : E → E} {Ci : Fin n → E → E}
    {g : Fin n → E → ℝ} {f' g' : Fin n → E → E}
    (hC0 : IsContractiveCompressor δs C0)
    (hCi : ∀ i : Fin n, IsContractiveCompressor δ (Ci i))
    (hf' : ∀ i : Fin n, HasBoundedSubgradOracle M (f' i))
    (hg' : ∀ i : Fin n, HasBoundedSubgradOracle M (g' i)) (x0 : E) (t : ℕ) :
    ‖safeEFServerError (safeEFIter n γ c C0 Ci g f' g' x0 t)‖ ^ 2 ≤
      γ ^ 2 * (160 * (1 - δs) * M ^ 2 / (δs ^ 2 * δ ^ 2)) := by
  have i0 : Fin n := ⟨0, hn⟩
  have hδs_pos : 0 < δs := hC0.delta_pos
  have h1δs : 0 ≤ 1 - δs := hC0.one_sub_delta_nonneg
  have hδ_pos : 0 < δ := (hCi i0).delta_pos
  induction t with
  | zero =>
    simp only [safeEFIter_zero, safeEFServerError_init, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    positivity
  | succ t ih =>
    set s := safeEFIter n γ c C0 Ci g f' g' x0 t
    set vAvg : E := (n : ℝ)⁻¹ • ∑ i : Fin n, Ci i (s.e i + safeEFDir n c g f' g' s.x i)
    rw [safeEFIter_succ, safeEFServerError_step]
    have hw_sub :
        (safeEFStep n γ c C0 Ci g f' g' s).w - s.x = safeEFServerError s + -(γ • vAvg) := by
      rw [safeEFStep_w, safeEFServerError_def]
      abel
    rw [hw_sub]
    have hstep := hC0.norm_add_sub_sq_le (safeEFServerError s) (-(γ • vAvg))
    have hv_sq : ‖-(γ • vAvg)‖ ^ 2 ≤ γ ^ 2 * (40 * M ^ 2 / δ ^ 2) := by
      rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_left
        (norm_safeEFWorkerMsgAvg_sq_le (γ := γ) (c := c) (C0 := C0) (g := g) hn hCi hf' hg' x0 t)
        (sq_nonneg γ)
    have hcoef1 : 0 ≤ 1 - δs / 2 := by linarith [hC0.delta_le_one]
    have hcoef2 : 0 ≤ 2 * (1 - δs) / δs := by positivity
    have hcomb :
        (1 - δs / 2) * ‖safeEFServerError s‖ ^ 2 + (2 * (1 - δs) / δs) * ‖-(γ • vAvg)‖ ^ 2 ≤
          (1 - δs / 2) * (γ ^ 2 * (160 * (1 - δs) * M ^ 2 / (δs ^ 2 * δ ^ 2))) +
            (2 * (1 - δs) / δs) * (γ ^ 2 * (40 * M ^ 2 / δ ^ 2)) :=
      add_le_add (mul_le_mul_of_nonneg_left ih hcoef1) (mul_le_mul_of_nonneg_left hv_sq hcoef2)
    have hid :
        (1 - δs / 2) * (γ ^ 2 * (160 * (1 - δs) * M ^ 2 / (δs ^ 2 * δ ^ 2))) +
          (2 * (1 - δs) / δs) * (γ ^ 2 * (40 * M ^ 2 / δ ^ 2)) =
          γ ^ 2 * (160 * (1 - δs) * M ^ 2 / (δs ^ 2 * δ ^ 2)) := by
      field_simp [hδs_pos.ne', hδ_pos.ne']
      ring
    linarith

/-- Norm bound on the downlink server compression error $\hat{e}^t = w^t - x^t$:
for $0 < n$ and $\gamma \ge 0$,
$$\|\hat{e}^t\| \le \gamma \frac{4 \sqrt{10(1 - \delta_s)}}{\delta_s \delta} M.$$ -/
theorem norm_safeEFServerError_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (hn : 0 < n) {γ c δs δ M : ℝ} (hγ : 0 ≤ γ) {C0 : E → E} {Ci : Fin n → E → E}
    {g : Fin n → E → ℝ} {f' g' : Fin n → E → E}
    (hC0 : IsContractiveCompressor δs C0)
    (hCi : ∀ i : Fin n, IsContractiveCompressor δ (Ci i))
    (hf' : ∀ i : Fin n, HasBoundedSubgradOracle M (f' i))
    (hg' : ∀ i : Fin n, HasBoundedSubgradOracle M (g' i)) (x0 : E) (t : ℕ) :
    ‖safeEFServerError (safeEFIter n γ c C0 Ci g f' g' x0 t)‖ ≤
      γ * (4 * Real.sqrt (10 * (1 - δs)) / (δs * δ) * M) := by
  have i0 : Fin n := ⟨0, hn⟩
  have hδs_pos : 0 < δs := hC0.delta_pos
  have h1δs : 0 ≤ 1 - δs := hC0.one_sub_delta_nonneg
  have hδ_pos : 0 < δ := (hCi i0).delta_pos
  have hM : 0 ≤ M := (hf' i0).nonneg
  have hsq := norm_safeEFServerError_sq_le (γ := γ) (c := c) (g := g) hn hC0 hCi hf' hg' x0 t
  have hrhs_sq :
      (γ * (4 * Real.sqrt (10 * (1 - δs)) / (δs * δ) * M)) ^ 2 =
        γ ^ 2 * (160 * (1 - δs) * M ^ 2 / (δs ^ 2 * δ ^ 2)) := by
    calc (γ * (4 * Real.sqrt (10 * (1 - δs)) / (δs * δ) * M)) ^ 2
      _ = γ ^ 2 * (16 * (Real.sqrt (10 * (1 - δs))) ^ 2 * M ^ 2 / (δs ^ 2 * δ ^ 2)) := by ring
      _ = γ ^ 2 * (160 * (1 - δs) * M ^ 2 / (δs ^ 2 * δ ^ 2)) := by
        rw [Real.sq_sqrt (by positivity)]
        ring
  rw [← hrhs_sq] at hsq
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

end CompressionErrorBounds

end Papers.arxiv_2505_06053
