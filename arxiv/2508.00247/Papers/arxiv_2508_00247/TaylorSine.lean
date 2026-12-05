module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei Gleyzer, Hanh Nguyen, Dinesh P.
   Ramakrishnan, Eric A. F. Reinhardt, "Sinusoidal Approximation Theorem for Kolmogorov-Arnold
   Networks", arXiv:2508.00247 (v1), https://arxiv.org/abs/2508.00247. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Taylor Polynomials and Remainder Bounds for Sinusoidal Functions

This module formalizes the degree-$N$ Taylor polynomial $T_N(\omega, \alpha, x)$ of
$x \mapsto \sin(\omega x + \alpha)$ centered at $x = 0$ and proves the uniform remainder estimates
on $[0, 1]$ and compact intervals $[-R, R]$ from Section 2 of `arXiv:2508.00247v1`.

## Main declarations

* `Papers.arxiv_2508_00247.sinTaylorPoly`: the degree-$N$ Taylor polynomial
  $T_N(\omega, \alpha, x) = \sum_{l=0}^N \frac{\omega^l \sin(\alpha + l\pi/2) x^l}{l!}$.
* `Papers.arxiv_2508_00247.iteratedDeriv_sinAffine`: closed form for the $l$-th derivative of
  $x \mapsto \sin(\omega x + \alpha)$.
* `Papers.arxiv_2508_00247.sinTaylorPoly_eq_taylorWithinEval`: identification of `sinTaylorPoly`
  with Mathlib's `taylorWithinEval` centered at $0$.
* `Papers.arxiv_2508_00247.sSup_abs_sin_sub_sinTaylorPoly_le`: uniform Taylor remainder bound on
  $[0, 1]$ (Lemma 1).
* `Papers.arxiv_2508_00247.sSup_abs_sum_sin_sub_sinTaylorPoly_le`: quantitative weighted sum
  remainder bound on $[0, 1]$ from the proof of Lemma 2.
* `Papers.arxiv_2508_00247.exists_sSup_abs_sum_sin_sub_sinTaylorPoly_lt`: asymptotic uniform
  convergence of weighted sinusoidal Taylor sums under a uniform amplitude bound (Lemma 2, Eq. (4)).
* `Papers.arxiv_2508_00247.not_forall_unbounded_sum_sin_sub_sinTaylorPoly_lt_of_pos`,
  `Papers.arxiv_2508_00247.not_forall_unbounded_sum_sin_sub_sinTaylorPoly_lt`: counterexamples
  to the literal unbounded-amplitude quantifier ordering of Lemma 2 when
  $A_k \in \mathbb{R}$ is chosen after $N_0$.

## Source correspondence

* Eq. (3) (`sinusoidal_approximation.tex:171`): `sinTaylorPoly`
* Lemma 1 (`sinusoidal_approximation.tex:163`): `sin_sub_sinTaylorPoly_abs_le`,
  `sSup_abs_sin_sub_sinTaylorPoly_le`
* Lemma 2, Eq. (4) (`sinusoidal_approximation.tex:192`):
  `sSup_abs_sum_sin_sub_sinTaylorPoly_le`, `exists_sSup_abs_sum_sin_sub_sinTaylorPoly_lt`,
  `not_forall_unbounded_sum_sin_sub_sinTaylorPoly_lt`
-/

public section

namespace Papers.arxiv_2508_00247

open Filter Set
open scoped Topology Nat

/-- The shifted-phase sinusoidal function $x \mapsto \sin(\omega x + \alpha)$. -/
noncomputable def sinAffine (ω α x : ℝ) : ℝ :=
  Real.sin (ω * x + α)

@[simp]
lemma sinAffine_apply (ω α x : ℝ) : sinAffine ω α x = Real.sin (ω * x + α) := by
  rfl

/-- Evaluation of `sinAffine ω α` at $x = 0$. -/
lemma sinAffine_zero (ω α : ℝ) : sinAffine ω α 0 = Real.sin α := by
  simp [sinAffine]

/-- The degree-$N$ Taylor polynomial of $x \mapsto \sin(\omega x + \alpha)$ centered at $x = 0$,
$$T_N(\omega, \alpha, x) = \sum_{l=0}^N \frac{\omega^l \sin(\alpha + \frac{l\pi}{2}) x^l}{l!}.$$ -/
noncomputable def sinTaylorPoly (N : ℕ) (ω α x : ℝ) : ℝ :=
  ∑ l ∈ Finset.range (N + 1), ω ^ l * Real.sin (α + (l : ℝ) * Real.pi / 2) * x ^ l / (l ! : ℝ)

lemma sinTaylorPoly_def (N : ℕ) (ω α x : ℝ) :
    sinTaylorPoly N ω α x =
      ∑ l ∈ Finset.range (N + 1),
        ω ^ l * Real.sin (α + (l : ℝ) * Real.pi / 2) * x ^ l / (l ! : ℝ) := by
  rfl

@[simp]
lemma sinTaylorPoly_zero_degree (ω α x : ℝ) :
    sinTaylorPoly 0 ω α x = Real.sin α := by
  simp [sinTaylorPoly]

@[simp]
lemma sinTaylorPoly_eval_zero (N : ℕ) (ω α : ℝ) :
    sinTaylorPoly N ω α 0 = Real.sin α := by
  rw [sinTaylorPoly, Finset.sum_range_succ']
  simp

/-- Recursive increment of `sinTaylorPoly` from degree $N$ to $N + 1$. -/
lemma sinTaylorPoly_succ (N : ℕ) (ω α x : ℝ) :
    sinTaylorPoly (N + 1) ω α x =
      sinTaylorPoly N ω α x +
        ω ^ (N + 1) * Real.sin (α + ((N + 1 : ℕ) : ℝ) * Real.pi / 2) *
          x ^ (N + 1) / ((N + 1)! : ℝ) := by
  rw [sinTaylorPoly, Finset.sum_range_succ, ← sinTaylorPoly]

/-- First derivative of $x \mapsto \sin(\omega x + \alpha)$ written as a phase shift by $\pi/2$. -/
lemma hasDerivAt_sinAffine (ω α x : ℝ) :
    HasDerivAt (sinAffine ω α) (ω * Real.sin (ω * x + α + Real.pi / 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ ω * t + α) ω x := by
    simpa using (hasDerivAt_id x |>.const_mul ω).add_const α
  have h2 : HasDerivAt Real.sin (Real.cos (ω * x + α)) (ω * x + α) :=
    Real.hasDerivAt_sin (ω * x + α)
  have h3 : HasDerivAt (sinAffine ω α) (Real.cos (ω * x + α) * ω) x :=
    HasDerivAt.comp x h2 h1
  rw [Real.sin_add_pi_div_two, mul_comm]
  exact h3

private lemma deriv_sinAffine (ω α : ℝ) :
    deriv (sinAffine ω α) = fun x ↦ ω * sinAffine ω (α + Real.pi / 2) x := by
  ext x
  rw [(hasDerivAt_sinAffine ω α x).deriv]
  simp [sinAffine, add_assoc]

/-- Smoothness of $x \mapsto \sin(\omega x + \alpha)$ of all orders. -/
lemma contDiff_sinAffine (ω α : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (sinAffine ω α) := by
  unfold sinAffine
  fun_prop

/-- The $l$-th iterated derivative of $x \mapsto \sin(\omega x + \alpha)$ is
$x \mapsto \omega^l \sin(\omega x + \alpha + l\pi/2)$. -/
theorem iteratedDeriv_sinAffine (l : ℕ) (ω α x : ℝ) :
    iteratedDeriv l (sinAffine ω α) x =
      ω ^ l * Real.sin (ω * x + α + (l : ℝ) * Real.pi / 2) := by
  induction l generalizing α with
  | zero =>
    simp [sinAffine]
  | succ l ih =>
    rw [iteratedDeriv_succ', deriv_sinAffine,
      iteratedDeriv_const_mul ω (contDiff_sinAffine ω _).contDiffAt,
      ih (α + Real.pi / 2)]
    push_cast
    ring_nf

private lemma iteratedDerivWithin_sinAffine_Icc {a b : ℝ} (hab : a < b) (l : ℕ) (ω α : ℝ)
    {x : ℝ} (hx : x ∈ Icc a b) :
    iteratedDerivWithin l (sinAffine ω α) (Icc a b) x =
      ω ^ l * Real.sin (ω * x + α + (l : ℝ) * Real.pi / 2) := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
    (contDiff_sinAffine ω α).contDiffAt hx, iteratedDeriv_sinAffine]

/-- The explicit polynomial `sinTaylorPoly N ω α x` coincides with Mathlib's `taylorWithinEval`
of `sinAffine ω α` on $[a, b]$ centered at $0 \in [a, b]$. -/
theorem sinTaylorPoly_eq_taylorWithinEval {a b : ℝ} (hab : a < b) (h0 : (0 : ℝ) ∈ Icc a b)
    (N : ℕ) (ω α x : ℝ) :
    sinTaylorPoly N ω α x = taylorWithinEval (sinAffine ω α) N (Icc a b) 0 x := by
  rw [taylor_within_apply, sinTaylorPoly]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [iteratedDerivWithin_sinAffine_Icc hab l ω α h0]
  simp only [mul_zero, zero_add, sub_zero, smul_eq_mul]
  ring

/-- Pointwise Taylor remainder estimate for $\sin(\omega x + \alpha)$ on $[-R, R]$ for any
$\omega \ge 0$ and $R \ge 0$. -/
theorem abs_sin_sub_sinTaylorPoly_le_of_abs_le {R : ℝ} {ω : ℝ} (hω : 0 ≤ ω)
    (α : ℝ) (N : ℕ) {x : ℝ} (hx : |x| ≤ R) :
    |Real.sin (ω * x + α) - sinTaylorPoly N ω α x| ≤
      (ω * R) ^ (N + 1) / ((N + 1)! : ℝ) := by
  have hR : 0 ≤ R := (abs_nonneg x).trans hx
  rcases eq_or_ne x 0 with rfl | hx0
  · simp only [mul_zero, zero_add, sinTaylorPoly_eval_zero, sub_self, abs_zero, ge_iff_le]
    positivity
  have h0x : (0 : ℝ) ≠ x := hx0.symm
  have hcd : ContDiffOn ℝ (N + 1) (sinAffine ω α) (uIcc 0 x) :=
    (contDiff_sinAffine ω α).contDiffOn
  obtain ⟨ξ, _, hrem⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv h0x hcd
  have hmin_lt_max : min 0 x < max 0 x := min_lt_max.mpr h0x
  have h0_mem : (0 : ℝ) ∈ Icc (min 0 x) (max 0 x) := ⟨min_le_left 0 x, le_max_left 0 x⟩
  have h_eval : taylorWithinEval (sinAffine ω α) N (uIcc 0 x) 0 x = sinTaylorPoly N ω α x := by
    rw [uIcc, ← sinTaylorPoly_eq_taylorWithinEval hmin_lt_max h0_mem]
  rw [← sinAffine_apply, ← h_eval, hrem, iteratedDeriv_sinAffine]
  have hfact_pos : (0 : ℝ) < ((N + 1)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [sub_zero, abs_div, abs_of_pos hfact_pos, abs_mul, abs_mul, abs_pow, abs_pow,
    abs_of_nonneg hω]
  have hsin_le : |Real.sin (ω * ξ + α + ((N + 1 : ℕ) : ℝ) * Real.pi / 2)| ≤ 1 :=
    Real.abs_sin_le_one _
  calc
    ω ^ (N + 1) * |Real.sin (ω * ξ + α + ((N + 1 : ℕ) : ℝ) * Real.pi / 2)| *
        |x| ^ (N + 1) / ((N + 1)! : ℝ)
      ≤ ω ^ (N + 1) * 1 * R ^ (N + 1) / ((N + 1)! : ℝ) := by
        gcongr
    _ = (ω * R) ^ (N + 1) / ((N + 1)! : ℝ) := by
        rw [mul_one, mul_pow]

/-- Pointwise Taylor remainder estimate for $\sin(\omega x + \alpha)$ on $[0, R]$ with
$\omega \ge 0$. -/
theorem abs_sin_sub_sinTaylorPoly_le_of_mem_Icc {R : ℝ} {ω : ℝ} (hω : 0 ≤ ω)
    (α : ℝ) (N : ℕ) {x : ℝ} (hx : x ∈ Icc 0 R) :
    |Real.sin (ω * x + α) - sinTaylorPoly N ω α x| ≤
      (ω * x) ^ (N + 1) / ((N + 1)! : ℝ) := by
  have habs : |x| ≤ x := by rw [abs_of_nonneg hx.1]
  exact abs_sin_sub_sinTaylorPoly_le_of_abs_le hω α N habs

/-- Pointwise Taylor remainder estimate on $[0, 1]$: for $\omega \in [0, 2\pi]$,
$\alpha \in \mathbb{R}$, $N \in \mathbb{N}$, and $x \in [0, 1]$,
$$\left|\sin(\omega x + \alpha) - T_N(\omega, \alpha, x)\right|
  \le \frac{(2\pi)^{N+1}}{(N+1)!}.$$ -/
theorem sin_sub_sinTaylorPoly_abs_le {ω : ℝ} (hω : ω ∈ Icc 0 (2 * Real.pi))
    (α : ℝ) (N : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |Real.sin (ω * x + α) - sinTaylorPoly N ω α x| ≤
      (2 * Real.pi) ^ (N + 1) / ((N + 1)! : ℝ) := by
  have h1 : |Real.sin (ω * x + α) - sinTaylorPoly N ω α x| ≤
      (ω * x) ^ (N + 1) / ((N + 1)! : ℝ) :=
    abs_sin_sub_sinTaylorPoly_le_of_mem_Icc hω.1 α N hx
  have hωx_nonneg : 0 ≤ ω * x := mul_nonneg hω.1 hx.1
  have hωx_le : ω * x ≤ 2 * Real.pi := by
    calc
      ω * x ≤ (2 * Real.pi) * 1 := mul_le_mul hω.2 hx.2 hx.1 (by positivity)
      _ = 2 * Real.pi := mul_one _
  refine h1.trans ?_
  gcongr

/-- Uniform Taylor remainder estimate on $[0, 1]$: for $\omega \in [0, 2\pi]$,
$\alpha \in \mathbb{R}$, and $N \in \mathbb{N}$,
$$\sup_{0 \le x \le 1} \left|\sin(\omega x + \alpha) - T_N(\omega, \alpha, x)\right|
  \le \frac{(2\pi)^{N+1}}{(N+1)!}.$$ -/
theorem sSup_abs_sin_sub_sinTaylorPoly_le {ω : ℝ} (hω : ω ∈ Icc 0 (2 * Real.pi))
    (α : ℝ) (N : ℕ) :
    sSup ((fun x ↦ |Real.sin (ω * x + α) - sinTaylorPoly N ω α x|) '' Icc (0 : ℝ) 1) ≤
      (2 * Real.pi) ^ (N + 1) / ((N + 1)! : ℝ) := by
  refine csSup_le (Set.nonempty_Icc.mpr zero_le_one |>.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact sin_sub_sinTaylorPoly_abs_le hω α N hx

/-- Pointwise weighted Taylor remainder estimate on $[0, 1]$: for $\omega_k \in [0, 2\pi]$,
$\alpha_k, A_k \in \mathbb{R}$, and $x \in [0, 1]$,
$$\left|\sum_{k=0}^N A_k \sin(\omega_k x + \alpha_k) -
  \sum_{k=0}^N A_k T_N(\omega_k, \alpha_k, x)\right|
  \le \sum_{k=0}^N \frac{(2\pi)^{N+1} |A_k|}{(N+1)!}.$$ -/
theorem abs_sum_sin_sub_sinTaylorPoly_le (N : ℕ) (ω α A : ℕ → ℝ)
    (hω : ∀ k ≤ N, ω k ∈ Icc 0 (2 * Real.pi)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |(∑ k ∈ Finset.range (N + 1), A k * Real.sin (ω k * x + α k)) -
        ∑ k ∈ Finset.range (N + 1), A k * sinTaylorPoly N (ω k) (α k) x| ≤
      ∑ k ∈ Finset.range (N + 1), (2 * Real.pi) ^ (N + 1) * |A k| / ((N + 1)! : ℝ) := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [Finset.mem_range_succ_iff] at hk
  rw [← mul_sub, abs_mul]
  have h_rem := sin_sub_sinTaylorPoly_abs_le (hω k hk) (α k) N hx
  calc
    |A k| * |Real.sin (ω k * x + α k) - sinTaylorPoly N (ω k) (α k) x|
      ≤ |A k| * ((2 * Real.pi) ^ (N + 1) / ((N + 1)! : ℝ)) := by gcongr
    _ = (2 * Real.pi) ^ (N + 1) * |A k| / ((N + 1)! : ℝ) := by ring

/-- Supremum form of the weighted Taylor remainder estimate on $[0, 1]$. -/
theorem sSup_abs_sum_sin_sub_sinTaylorPoly_le (N : ℕ) (ω α A : ℕ → ℝ)
    (hω : ∀ k ≤ N, ω k ∈ Icc 0 (2 * Real.pi)) :
    sSup ((fun x ↦ |(∑ k ∈ Finset.range (N + 1), A k * Real.sin (ω k * x + α k)) -
        ∑ k ∈ Finset.range (N + 1), A k * sinTaylorPoly N (ω k) (α k) x|) '' Icc (0 : ℝ) 1) ≤
      ∑ k ∈ Finset.range (N + 1), (2 * Real.pi) ^ (N + 1) * |A k| / ((N + 1)! : ℝ) := by
  refine csSup_le (Set.nonempty_Icc.mpr zero_le_one |>.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact abs_sum_sin_sub_sinTaylorPoly_le N ω α A hω hx

/-- Under a uniform amplitude bound $|A_k| \le M$, the weighted Taylor remainder on $[0, 1]$
is bounded by $\frac{(2\pi)^{N+1}}{N!} M$. -/
theorem sSup_abs_sum_sin_sub_sinTaylorPoly_le_of_abs_le (N : ℕ) (ω α A : ℕ → ℝ) (M : ℝ)
    (hω : ∀ k ≤ N, ω k ∈ Icc 0 (2 * Real.pi))
    (hA : ∀ k ≤ N, |A k| ≤ M) :
    sSup ((fun x ↦ |(∑ k ∈ Finset.range (N + 1), A k * Real.sin (ω k * x + α k)) -
        ∑ k ∈ Finset.range (N + 1), A k * sinTaylorPoly N (ω k) (α k) x|) '' Icc (0 : ℝ) 1) ≤
      (2 * Real.pi) ^ (N + 1) / (N ! : ℝ) * M := by
  refine (sSup_abs_sum_sin_sub_sinTaylorPoly_le N ω α A hω).trans ?_
  calc
    ∑ k ∈ Finset.range (N + 1), (2 * Real.pi) ^ (N + 1) * |A k| / ((N + 1)! : ℝ)
      ≤ ∑ _k ∈ Finset.range (N + 1), (2 * Real.pi) ^ (N + 1) * M / ((N + 1)! : ℝ) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_range_succ_iff] at hk
        have := hA k hk
        gcongr
    _ = ((N + 1 : ℕ) : ℝ) * ((2 * Real.pi) ^ (N + 1) * M / ((N + 1)! : ℝ)) := by
        simp [Finset.sum_const, Finset.card_range]
    _ = (2 * Real.pi) ^ (N + 1) / (N ! : ℝ) * M := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp

private lemma tendsto_two_pi_pow_succ_div_factorial :
    Tendsto (fun N : ℕ ↦ (2 * Real.pi) ^ (N + 1) / (N ! : ℝ)) atTop (𝓝 0) := by
  have hsum : Summable (fun N : ℕ ↦ (2 * Real.pi) ^ N / (N ! : ℝ)) :=
    Real.summable_pow_div_factorial (2 * Real.pi)
  have h0 : Tendsto (fun N : ℕ ↦ (2 * Real.pi) ^ N / (N ! : ℝ)) atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero
  simpa [pow_succ', mul_div_assoc] using h0.const_mul (2 * Real.pi)

/-- Uniform convergence of weighted sinusoidal Taylor approximations on $[0, 1]$ under a uniform
amplitude bound $|A_k| \le M$: for every $\epsilon > 0$ and every $M \in \mathbb{R}$, there exists
$N_0 \in \mathbb{N}$ such that for all $N > N_0$ and all $\omega, \alpha, A : \mathbb{N} \to
\mathbb{R}$ with $\omega_k \in [0, 2\pi]$ and $|A_k| \le M$ for $0 \le k \le N$,
$$\sup_{0 \le x \le 1} \left|\sum_{k=0}^N A_k \sin(\omega_k x + \alpha_k) -
  \sum_{k=0}^N A_k T_N(\omega_k, \alpha_k, x)\right| < \epsilon.$$ -/
theorem exists_sSup_abs_sum_sin_sub_sinTaylorPoly_lt {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∃ N₀ : ℕ, ∀ N > N₀, ∀ (ω α A : ℕ → ℝ),
      (∀ k ≤ N, ω k ∈ Icc 0 (2 * Real.pi)) →
      (∀ k ≤ N, |A k| ≤ M) →
      sSup ((fun x ↦ |(∑ k ∈ Finset.range (N + 1), A k * Real.sin (ω k * x + α k)) -
          ∑ k ∈ Finset.range (N + 1), A k * sinTaylorPoly N (ω k) (α k) x|) '' Icc (0 : ℝ) 1) <
        ε := by
  have h_tendsto :
      Tendsto (fun N : ℕ ↦ (2 * Real.pi) ^ (N + 1) / (N ! : ℝ) * M) atTop (𝓝 0) := by
    simpa using tendsto_two_pi_pow_succ_div_factorial.mul_const M
  have h_ev : ∀ᶠ N : ℕ in atTop, (2 * Real.pi) ^ (N + 1) / (N ! : ℝ) * M < ε :=
    h_tendsto.eventually (gt_mem_nhds hε)
  rw [eventually_atTop] at h_ev
  obtain ⟨N₀, hN₀⟩ := h_ev
  refine ⟨N₀, fun N hN ω α A hω hA ↦ ?_⟩
  exact (sSup_abs_sum_sin_sub_sinTaylorPoly_le_of_abs_le N ω α A M hω hA).trans_lt
    (hN₀ N (le_of_lt hN))

/-- Disproof of the unbounded-amplitude quantifier ordering for weighted sinusoidal Taylor
remainders for any $\varepsilon > 0$: if $N_0 \in \mathbb{N}$ is chosen before
$A : \mathbb{N} \to \mathbb{R}$ without a uniform bound on $|A_k|$, then for $N = N_0 + 1$,
scaling $A_0$ makes the supremum error equal $2\varepsilon > \varepsilon$. -/
theorem not_forall_unbounded_sum_sin_sub_sinTaylorPoly_lt_of_pos {ε : ℝ} (hε : 0 < ε) :
    ¬ (∃ N₀ : ℕ, ∀ N > N₀, ∀ (ω α A : ℕ → ℝ),
        (∀ k ≤ N, ω k ∈ Icc 0 (2 * Real.pi)) →
        sSup ((fun x ↦ |(∑ k ∈ Finset.range (N + 1), A k * Real.sin (ω k * x + α k)) -
            ∑ k ∈ Finset.range (N + 1), A k * sinTaylorPoly N (ω k) (α k) x|) '' Icc (0 : ℝ) 1) <
          ε) := by
  rintro ⟨N₀, hN₀⟩
  let N : ℕ := N₀ + 1
  have hN : N > N₀ := Nat.lt_succ_self N₀
  have h_exists_phase : ∃ α₀ : ℝ, Real.sin (1 * 1 + α₀) - sinTaylorPoly N 1 α₀ 1 ≠ 0 := by
    by_contra h_all
    push Not at h_all
    obtain ⟨ξ, hξ, hrem⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (x₀ := (0 : ℝ)) (x := (1 : ℝ)) zero_ne_one
        (contDiff_sinAffine 1 (-((N + 1 : ℕ) : ℝ) * Real.pi / 2 + Real.pi / 2)).contDiffOn
    have huIcc : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
    have h_eval :
        taylorWithinEval (sinAffine 1 (-((N + 1 : ℕ) : ℝ) * Real.pi / 2 + Real.pi / 2)) N
          (uIcc 0 1) 0 1 =
        sinTaylorPoly N 1 (-((N + 1 : ℕ) : ℝ) * Real.pi / 2 + Real.pi / 2) 1 := by
      rw [huIcc, ← sinTaylorPoly_eq_taylorWithinEval zero_lt_one ⟨le_rfl, zero_le_one⟩]
    rw [sinAffine_apply, h_eval, h_all (-((N + 1 : ℕ) : ℝ) * Real.pi / 2 + Real.pi / 2),
      iteratedDeriv_sinAffine] at hrem
    rw [uIoo_of_le zero_le_one] at hξ
    have h_arg :
        1 * ξ + (-((N + 1 : ℕ) : ℝ) * Real.pi / 2 + Real.pi / 2) +
          ((N + 1 : ℕ) : ℝ) * Real.pi / 2 = ξ + Real.pi / 2 := by ring
    rw [h_arg, Real.sin_add_pi_div_two] at hrem
    have hcos_pos : 0 < Real.cos ξ := by
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
      · linarith [hξ.1, Real.pi_pos]
      · linarith [hξ.2, Real.two_le_pi]
    have h_rhs_pos :
        0 < 1 ^ (N + 1) * Real.cos ξ * (1 - 0) ^ (N + 1) / ((N + 1)! : ℝ) := by
      positivity
    linarith
  obtain ⟨α₀, hα₀⟩ := h_exists_phase
  let d : ℝ := Real.sin (1 * 1 + α₀) - sinTaylorPoly N 1 α₀ 1
  have hd : |d| > 0 := abs_pos.mpr hα₀
  let ω : ℕ → ℝ := fun _ ↦ 1
  let α : ℕ → ℝ := fun _ ↦ α₀
  let A : ℕ → ℝ := fun k ↦ if k = 0 then (2 * ε) / |d| else 0
  have hω : ∀ k ≤ N, ω k ∈ Icc 0 (2 * Real.pi) := by
    intro k _
    refine ⟨zero_le_one, ?_⟩
    linarith [Real.two_le_pi]
  have h_lt := hN₀ N hN ω α A hω
  have h_mem :
      |(∑ k ∈ Finset.range (N + 1), A k * Real.sin (ω k * 1 + α k)) -
          ∑ k ∈ Finset.range (N + 1), A k * sinTaylorPoly N (ω k) (α k) 1| ∈
        (fun x ↦ |(∑ k ∈ Finset.range (N + 1), A k * Real.sin (ω k * x + α k)) -
            ∑ k ∈ Finset.range (N + 1), A k * sinTaylorPoly N (ω k) (α k) x|) '' Icc (0 : ℝ) 1 :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have h_bdd :
      BddAbove ((fun x ↦ |(∑ k ∈ Finset.range (N + 1), A k * Real.sin (ω k * x + α k)) -
          ∑ k ∈ Finset.range (N + 1), A k * sinTaylorPoly N (ω k) (α k) x|) '' Icc (0 : ℝ) 1) := by
    refine ⟨∑ k ∈ Finset.range (N + 1), (2 * Real.pi) ^ (N + 1) * |A k| / ((N + 1)! : ℝ), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact abs_sum_sin_sub_sinTaylorPoly_le N ω α A hω hx
  have h_le_sSup := le_csSup h_bdd h_mem
  have h_val :
      |(∑ k ∈ Finset.range (N + 1), A k * Real.sin (ω k * 1 + α k)) -
          ∑ k ∈ Finset.range (N + 1), A k * sinTaylorPoly N (ω k) (α k) 1| = 2 * ε := by
    rw [← Finset.sum_sub_distrib]
    have h_sum :
        (∑ k ∈ Finset.range (N + 1),
          (A k * Real.sin (ω k * 1 + α k) - A k * sinTaylorPoly N (ω k) (α k) 1)) =
        ((2 * ε) / |d|) * d := by
      simp_rw [← mul_sub]
      simp only [A, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range,
        Nat.zero_lt_succ, ↓reduceIte, ω, α, d]
    rw [h_sum, abs_mul, abs_of_pos (div_pos (by positivity) hd),
      div_mul_cancel₀ (2 * ε) (ne_of_gt hd)]
  linarith

/-- Disproof of the literal unbounded-amplitude quantifier ordering for weighted sinusoidal Taylor
remainders: one cannot choose $N_0 \in \mathbb{N}$ before an arbitrary family
$A : \mathbb{N} \to \mathbb{R}$ without a uniform amplitude bound. -/
theorem not_forall_unbounded_sum_sin_sub_sinTaylorPoly_lt :
    ¬ (∀ ε > 0, ∃ N₀ : ℕ, ∀ N > N₀, ∀ (ω α A : ℕ → ℝ),
        (∀ k ≤ N, ω k ∈ Icc 0 (2 * Real.pi)) →
        sSup ((fun x ↦ |(∑ k ∈ Finset.range (N + 1), A k * Real.sin (ω k * x + α k)) -
            ∑ k ∈ Finset.range (N + 1), A k * sinTaylorPoly N (ω k) (α k) x|) '' Icc (0 : ℝ) 1) <
          ε) :=
  fun h ↦ not_forall_unbounded_sum_sin_sub_sinTaylorPoly_lt_of_pos zero_lt_one (h 1 zero_lt_one)

end Papers.arxiv_2508_00247
