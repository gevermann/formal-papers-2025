module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natsuki Akaishi, Koki Yamada, Kohei Yatabe,
   "Sparse Regularization by Smooth Non-separable Non-convex Penalty Function Based on
   Ultra-discretization Formula", arXiv:2509.19886, https://arxiv.org/abs/2509.19886v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Natsuki Akaishi, Koki Yamada, and Kohei Yatabe,
"Sparse Regularization by Smooth Non-separable Non-convex Penalty Function
Based on Ultra-discretization Formula",
arXiv:2509.19886 (v1), https://arxiv.org/abs/2509.19886v1.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2509_19886/README.md.
-/

public import Papers.arxiv_2509_19886.Preliminaries
public import Papers.arxiv_2509_19886.SmoothApproximations

import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# The ULPENS Penalty, Adaptive Weights, Approximation Limits, and Structured Sparsity

This module formalizes the definition, Euclidean calculus, asymptotic interpolation limits,
structured-sparsity extension, and ordered adaptive-weight properties of the Ultra-discretization
Formula-based Penalty for Enhancing Sparsity (ULPENS) from Natsuki Akaishi, Koki Yamada, and Kohei
Yatabe, *Sparse Regularization by Smooth Non-separable Non-convex Penalty Function Based on
Ultra-discretization Formula* (`arXiv:2509.19886v1`,
`main_arXiv.tex`, lines 480–815):

1. **ULPENS and its Euclidean gradient (`ulpens`, `adaptiveWeight`)**: closed-form penalty
   definition, composite representation via `smoothMin` and `smoothAbs`, even symmetry, evaluations
   at the origin and in dimension `1`, $C^\infty$ smoothness, softmax representation and gradient of
   `adaptiveWeight`, and the closed-form Euclidean gradient of `ulpens`.
2. **Approximation and continuity properties**: uniform sandwich bounds around `(N : ℝ) * minAbs x`,
   joint small-parameter convergence of `ulpens` to `(N : ℝ) * minAbs x` along
   `𝓝[>] 0 ×ˢ 𝓝[>] 0`, convergence of `adaptiveWeight` to `1 / (N : ℝ)` and of `∇ (ulpens · ·) x`
   to `Real.sign` along `𝓝[>] 0 ×ˢ atTop`, continuity of `adaptiveWeight` in `mu` on `(0, ∞)`, and
   divergence of `ulpens` to `-∞` as `mu → +∞` for `1 < N`.
3. **Structured-sparsity ULPENS (`groupSmoothL2Vec`, `structuredUlpens`)**: composition of `ulpens`
   with blockwise `smoothL2` group norms across a `GroupPartition`, $C^\infty$ regularity, and the
   chain-rule Euclidean gradient formula.
4. **Ordered adaptive-weight properties**: positivity, unit-simplex normalization, strict interior
   bounds `(0, 1)` for `1 < N`, magnitude-reversing order characterizations, and exact zero-`mu`
   concentration onto the uniform distribution over minimum-magnitude coordinates.

## Main declarations

- `Papers.arxiv_2509_19886.ulpens`, `Papers.arxiv_2509_19886.ulpens_def`,
`Papers.arxiv_2509_19886.ulpens_neg`,
  `Papers.arxiv_2509_19886.ulpens_zero`, `Papers.arxiv_2509_19886.ulpens_zero_fin_two`,
  `Papers.arxiv_2509_19886.ulpens_fin_one`,
  `Papers.arxiv_2509_19886.ulpens_eq_mul_smoothMin_smoothAbs`,
  `Papers.arxiv_2509_19886.contDiff_ulpens`: ULPENS penalty, special evaluations, composite
  `smoothMin`–`smoothAbs` factorization, and $C^\infty$ regularity.
- `Papers.arxiv_2509_19886.adaptiveWeight`, `Papers.arxiv_2509_19886.adaptiveWeight_def`,
  `Papers.arxiv_2509_19886.adaptiveWeight_neg`,
  `Papers.arxiv_2509_19886.adaptiveWeight_eq_div_sum_rpow`,
  `Papers.arxiv_2509_19886.adaptiveWeight_eq_exp_smoothAbs_div`,
  `Papers.arxiv_2509_19886.adaptiveWeight_eq_softmax_smoothAbs`,
  `Papers.arxiv_2509_19886.contDiff_adaptiveWeight`,
  `Papers.arxiv_2509_19886.hasGradientAt_adaptiveWeight`,
  `Papers.arxiv_2509_19886.hasGradientAt_ulpens`,
  `Papers.arxiv_2509_19886.gradient_ulpens_apply`: adaptive
  weights and closed-form Euclidean gradients.
- `Papers.arxiv_2509_19886.mul_minAbs_sub_le_ulpens`,
`Papers.arxiv_2509_19886.ulpens_le_mul_minAbs_add`,
  `Papers.arxiv_2509_19886.tendsto_ulpens_minAbs`,
  `Papers.arxiv_2509_19886.tendsto_adaptiveWeight_atTop`,
  `Papers.arxiv_2509_19886.tendsto_adaptiveWeight_nhdsGT_prod_atTop`,
  `Papers.arxiv_2509_19886.tendsto_gradient_ulpens_sign`,
  `Papers.arxiv_2509_19886.continuousOn_adaptiveWeight_mu_apply`,
  `Papers.arxiv_2509_19886.continuousOn_adaptiveWeight_mu`,
  `Papers.arxiv_2509_19886.tendsto_ulpens_mu_atTop_atBot`: uniform bounds, limits, and continuity.
- `Papers.arxiv_2509_19886.groupSmoothL2Vec`, `Papers.arxiv_2509_19886.structuredUlpens`,
  `Papers.arxiv_2509_19886.contDiff_structuredUlpens`,
  `Papers.arxiv_2509_19886.hasGradientAt_structuredUlpens`,
  `Papers.arxiv_2509_19886.gradient_structuredUlpens_apply`,
  `Papers.arxiv_2509_19886.gradient_structuredUlpens_apply_of_mem`: structured-sparsity ULPENS and
  its
  blockwise chain-rule gradient.
- `Papers.arxiv_2509_19886.adaptiveWeight_pos`, `Papers.arxiv_2509_19886.adaptiveWeight_le_one`,
  `Papers.arxiv_2509_19886.adaptiveWeight_mem_Ioc`,
  `Papers.arxiv_2509_19886.adaptiveWeight_lt_one`,
  `Papers.arxiv_2509_19886.adaptiveWeight_mem_Ioo`,
  `Papers.arxiv_2509_19886.adaptiveWeight_fin_one`,
  `Papers.arxiv_2509_19886.sum_adaptiveWeight`,
  `Papers.arxiv_2509_19886.adaptiveWeight_eq_of_abs_eq`,
  `Papers.arxiv_2509_19886.adaptiveWeight_le_adaptiveWeight_iff`,
  `Papers.arxiv_2509_19886.adaptiveWeight_lt_adaptiveWeight_iff`,
  `Papers.arxiv_2509_19886.adaptiveWeight_le_adaptiveWeight_of_abs_le`,
  `Papers.arxiv_2509_19886.adaptiveWeight_le_of_eq_minAbs`,
  `Papers.arxiv_2509_19886.adaptiveWeight_le_one_div_card_minAbs`,
  `Papers.arxiv_2509_19886.sup'_adaptiveWeight_le_one_div_card_minAbs`,
  `Papers.arxiv_2509_19886.tendsto_adaptiveWeight_mu_nhdsGT_zero`: simplex, ordered-weighting, and
  minimum-multiplicity properties of `adaptiveWeight`.

## Source correspondence

Read against `main_arXiv.tex` (`arXiv:2509.19886v1`):

- Section III-D,
  `\label{eq:phi}` (lines 482–513), and Footnote 2 (line 624): `Papers.arxiv_2509_19886.ulpens`,
  `Papers.arxiv_2509_19886.ulpens_zero`, `Papers.arxiv_2509_19886.ulpens_zero_fin_two`,
  `Papers.arxiv_2509_19886.ulpens_fin_one`,
  `Papers.arxiv_2509_19886.ulpens_eq_mul_smoothMin_smoothAbs`,
  `Papers.arxiv_2509_19886.contDiff_ulpens`, `Papers.arxiv_2509_19886.adaptiveWeight`,
  `Papers.arxiv_2509_19886.adaptiveWeight_eq_div_sum_rpow`,
  `Papers.arxiv_2509_19886.adaptiveWeight_eq_exp_smoothAbs_div`,
  `Papers.arxiv_2509_19886.adaptiveWeight_eq_softmax_smoothAbs`,
  `Papers.arxiv_2509_19886.contDiff_adaptiveWeight`,
  `Papers.arxiv_2509_19886.hasGradientAt_adaptiveWeight`,
  `Papers.arxiv_2509_19886.hasGradientAt_ulpens`,
  `Papers.arxiv_2509_19886.gradient_ulpens_apply`.
- Section III-E, and line 610
  (lines 517–631): `Papers.arxiv_2509_19886.mul_minAbs_sub_le_ulpens`,
  `Papers.arxiv_2509_19886.ulpens_le_mul_minAbs_add`,
  `Papers.arxiv_2509_19886.tendsto_ulpens_minAbs`,
  `Papers.arxiv_2509_19886.tendsto_adaptiveWeight_atTop`,
  `Papers.arxiv_2509_19886.tendsto_adaptiveWeight_nhdsGT_prod_atTop`,
  `Papers.arxiv_2509_19886.tendsto_gradient_ulpens_sign`,
  `Papers.arxiv_2509_19886.continuousOn_adaptiveWeight_mu_apply`,
  `Papers.arxiv_2509_19886.continuousOn_adaptiveWeight_mu`,
  `Papers.arxiv_2509_19886.tendsto_ulpens_mu_atTop_atBot`.
- Section III-F, `\label{eq:gradPsiG}` (lines 686–706):
  `Papers.arxiv_2509_19886.groupSmoothL2Vec`, `Papers.arxiv_2509_19886.structuredUlpens`,
  `Papers.arxiv_2509_19886.contDiff_structuredUlpens`,
  `Papers.arxiv_2509_19886.hasGradientAt_structuredUlpens`,
  `Papers.arxiv_2509_19886.gradient_structuredUlpens_apply`,
  `Papers.arxiv_2509_19886.gradient_structuredUlpens_apply_of_mem`.
- Section IV-A, and Footnote 3 (lines 722–808):
  `Papers.arxiv_2509_19886.adaptiveWeight_pos`, `Papers.arxiv_2509_19886.adaptiveWeight_le_one`,
  `Papers.arxiv_2509_19886.adaptiveWeight_mem_Ioc`,
  `Papers.arxiv_2509_19886.adaptiveWeight_lt_one`,
  `Papers.arxiv_2509_19886.adaptiveWeight_mem_Ioo`,
  `Papers.arxiv_2509_19886.adaptiveWeight_fin_one`,
  `Papers.arxiv_2509_19886.sum_adaptiveWeight`,
  `Papers.arxiv_2509_19886.adaptiveWeight_eq_of_abs_eq`,
  `Papers.arxiv_2509_19886.adaptiveWeight_le_adaptiveWeight_iff`,
  `Papers.arxiv_2509_19886.adaptiveWeight_lt_adaptiveWeight_iff`,
  `Papers.arxiv_2509_19886.adaptiveWeight_le_adaptiveWeight_of_abs_le`,
  `Papers.arxiv_2509_19886.adaptiveWeight_le_of_eq_minAbs`,
  `Papers.arxiv_2509_19886.adaptiveWeight_le_one_div_card_minAbs`,
  `Papers.arxiv_2509_19886.sup'_adaptiveWeight_le_one_div_card_minAbs`,
  `Papers.arxiv_2509_19886.tendsto_adaptiveWeight_mu_nhdsGT_zero`.

## Formalization Notes

- **Footnote 2 (`main_arXiv.tex`, line 624)**: For $N = 2$ and $\mu > 0$, one has
  $\psi(\mathbf{0}) = 2(\lambda - \mu)\ln 2 = -2(\mu - \lambda)\ln 2$
  (`Papers.arxiv_2509_19886.ulpens_zero_fin_two`), so the additive offset $-\psi(\mathbf{0})$ that
  shifts the penalty value at the origin to $0$ is $2(\mu - \lambda)\ln 2$ rather than
  $-2(\mu - \lambda)\ln 2$.
- **Section III-E remark (`main_arXiv.tex`, line 610)**: Divergence $\psi(\mathbf{x}) \to -\infty$
  as $\mu \to +\infty$ holds for $N > 1$
  (`Papers.arxiv_2509_19886.tendsto_ulpens_mu_atTop_atBot`); in
  the degenerate case $N = 1$ with $\mu > 0$, $\psi(x)$ coincides identically with
  $h^\lambda_{\mathrm{abs}}(x_1)$ (`Papers.arxiv_2509_19886.ulpens_fin_one`), independent of
  $\mu$.
-/

@[expose] public section

namespace Papers.arxiv_2509_19886

open Filter InnerProductSpace
open scoped Gradient RealInnerProductSpace Topology

private lemma tendsto_sum_finset {κ α : Type*} {l : Filter α} (s : Finset κ) (g : κ → α → ℝ)
    (b : κ → ℝ) (hg : ∀ n ∈ s, Tendsto (g n) l (𝓝 (b n))) :
    Tendsto (fun a ↦ ∑ n ∈ s, g n a) l (𝓝 (∑ n ∈ s, b n)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | insert i u hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i u)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-! ### 1. ULPENS Penalty, Adaptive Weights, and Euclidean Gradient -/

section UlpensAndGradient

/-- The Ultra-discretization Formula-based Penalty for Enhancing Sparsity (ULPENS)
$\psi(\mathbf{x}) = -N\mu \ln\left(\sum_{n=1}^N \left(e^{x_n / \lambda} +
e^{-x_n / \lambda}\right)^{-\lambda / \mu}\right)$ on `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def ulpens {N : ℕ} (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  -(N : ℝ) * mu *
    Real.log (∑ n : Fin N, (Real.exp (x n / lam) + Real.exp (-x n / lam)) ^ (-lam / mu))

/-- Definitional formula for `ulpens`. -/
lemma ulpens_def {N : ℕ} (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    ulpens lam mu x =
      -(N : ℝ) * mu *
        Real.log (∑ n : Fin N, (Real.exp (x n / lam) + Real.exp (-x n / lam)) ^ (-lam / mu)) :=
  rfl

/-- `ulpens` is even under negation of `x`. -/
@[simp, grind =]
theorem ulpens_neg {N : ℕ} (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    ulpens lam mu (-x) = ulpens lam mu x := by
  simp only [ulpens_def, PiLp.neg_apply, neg_neg, add_comm]

/-- Value of `ulpens` at the origin in `EuclideanSpace ℝ (Fin N)` for `N ≠ 0` and `0 < mu`:
$\psi(\mathbf{0}) = N(\lambda \ln 2 - \mu \ln N)$. -/
theorem ulpens_zero {N : ℕ} [NeZero N] {lam mu : ℝ} (hmu : 0 < mu) :
    ulpens lam mu (0 : EuclideanSpace ℝ (Fin N)) =
      (N : ℝ) * (lam * Real.log 2 - mu * Real.log N) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hrpow_pos : 0 < (2 : ℝ) ^ (-lam / mu) := Real.rpow_pos_of_pos two_pos (-lam / mu)
  rw [ulpens_def]
  simp only [PiLp.zero_apply, zero_div, neg_zero, Real.exp_zero, one_add_one_eq_two,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.log_mul hN hrpow_pos.ne', Real.log_rpow two_pos]
  calc
    -(N : ℝ) * mu * (Real.log N + -lam / mu * Real.log 2)
      = -(N : ℝ) * mu * Real.log N - (N : ℝ) * (mu * (-lam / mu)) * Real.log 2 := by ring
    _ = (N : ℝ) * (lam * Real.log 2 - mu * Real.log N) := by
      rw [mul_div_cancel₀ (-lam) hmu.ne']
      ring

/-- Value of two-dimensional `ulpens` at the origin for `0 < mu`:
$\psi(\mathbf{0}) = 2(\lambda - \mu)\ln 2$. -/
theorem ulpens_zero_fin_two {lam mu : ℝ} (hmu : 0 < mu) :
    ulpens lam mu (0 : EuclideanSpace ℝ (Fin 2)) = 2 * (lam - mu) * Real.log 2 := by
  rw [ulpens_zero hmu]
  push_cast
  ring

/-- In dimension `N = 1`, for `0 < mu`, `ulpens lam mu x` coincides with `smoothAbs lam (x 0)`. -/
theorem ulpens_fin_one {lam mu : ℝ} (hmu : 0 < mu) (x : EuclideanSpace ℝ (Fin 1)) :
    ulpens lam mu x = smoothAbs lam (x 0) := by
  have hpos : 0 < Real.exp (x 0 / lam) + Real.exp (-x 0 / lam) := by positivity
  rw [ulpens_def, smoothAbs_def, Fin.sum_univ_one, Real.log_rpow hpos]
  push_cast
  calc
    -1 * mu * (-lam / mu * Real.log (Real.exp (x 0 / lam) + Real.exp (-x 0 / lam)))
      = -(mu * (-lam / mu)) * Real.log (Real.exp (x 0 / lam) + Real.exp (-x 0 / lam)) := by ring
    _ = lam * Real.log (Real.exp (x 0 / lam) + Real.exp (-x 0 / lam)) := by
      rw [mul_div_cancel₀ (-lam) hmu.ne', neg_neg]

/-- Composite representation of `ulpens`: for `0 < lam`, `ulpens lam mu x` equals `N` times
`smoothMin mu` applied to the coordinatewise `smoothAbs lam` vector of `x`. -/
theorem ulpens_eq_mul_smoothMin_smoothAbs {N : ℕ} {lam mu : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin N)) :
    ulpens lam mu x =
      (N : ℝ) * smoothMin mu ((WithLp.equiv 2 (Fin N → ℝ)).symm fun n ↦ smoothAbs lam (x n)) := by
  rw [ulpens_def, smoothMin_def]
  simp only [WithLp.equiv_symm_apply]
  have hsum :
      (∑ n : Fin N, Real.exp (-smoothAbs lam (x n) / mu)) =
        ∑ n : Fin N, (Real.exp (x n / lam) + Real.exp (-x n / lam)) ^ (-lam / mu) :=
    Finset.sum_congr rfl fun n _ ↦ exp_neg_div_smoothAbs hlam (x n)
  rw [hsum]
  ring

/-- For `0 < lam` and `0 < mu`, `ulpens lam mu` is infinitely differentiable (`C^∞`) on
`EuclideanSpace ℝ (Fin N)`. -/
theorem contDiff_ulpens {N : ℕ} {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    ContDiff ℝ ⊤ (ulpens lam mu : EuclideanSpace ℝ (Fin N) → ℝ) := by
  rw [funext (ulpens_eq_mul_smoothMin_smoothAbs (mu := mu) hlam)]
  have hvec :
      ContDiff ℝ ⊤
        (fun x : EuclideanSpace ℝ (Fin N) ↦
          (WithLp.equiv 2 (Fin N → ℝ)).symm fun n ↦ smoothAbs lam (x n)) := by
    change ContDiff ℝ ⊤
      (fun x : EuclideanSpace ℝ (Fin N) ↦
        (EuclideanSpace.equiv (Fin N) ℝ).symm fun n ↦ smoothAbs lam (x n))
    exact (EuclideanSpace.equiv (Fin N) ℝ).symm.contDiff.comp
      (contDiff_pi.mpr fun n ↦
        (contDiff_smoothAbs hlam).comp (EuclideanSpace.proj (𝕜 := ℝ) n).contDiff)
  exact contDiff_const.mul ((contDiff_smoothMin hmu).comp hvec)

/-- The adaptive weight
$\varphi_n^{(\mathbf{x})} = \left(\sum_{k=1}^N \left(\frac{e^{x_n / \lambda} +
e^{-x_n / \lambda}}{e^{x_k / \lambda} + e^{-x_k / \lambda}}\right)^{\lambda / \mu}\right)^{-1}$
appearing in the Euclidean gradient of `ulpens`. -/
noncomputable def adaptiveWeight {N : ℕ} (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin N))
    (n : Fin N) : ℝ :=
  (∑ k : Fin N,
    ((Real.exp (x n / lam) + Real.exp (-x n / lam)) /
      (Real.exp (x k / lam) + Real.exp (-x k / lam))) ^ (lam / mu))⁻¹

/-- Definitional formula for `adaptiveWeight`. -/
lemma adaptiveWeight_def {N : ℕ} (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    adaptiveWeight lam mu x n =
      (∑ k : Fin N,
        ((Real.exp (x n / lam) + Real.exp (-x n / lam)) /
          (Real.exp (x k / lam) + Real.exp (-x k / lam))) ^ (lam / mu))⁻¹ :=
  rfl

/-- `adaptiveWeight` is invariant under negation of `x`. -/
@[simp, grind =]
theorem adaptiveWeight_neg {N : ℕ} (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    adaptiveWeight lam mu (-x) n = adaptiveWeight lam mu x n := by
  simp only [adaptiveWeight_def, PiLp.neg_apply, neg_neg, add_comm]

/-- Normalized negative-power quotient representation of `adaptiveWeight`, valid for all real
parameters `lam` and `mu`. -/
theorem adaptiveWeight_eq_div_sum_rpow {N : ℕ} (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin N))
    (n : Fin N) :
    adaptiveWeight lam mu x n =
      (Real.exp (x n / lam) + Real.exp (-x n / lam)) ^ (-lam / mu) /
        ∑ k : Fin N, (Real.exp (x k / lam) + Real.exp (-x k / lam)) ^ (-lam / mu) := by
  set a : Fin N → ℝ := fun k ↦ Real.exp (x k / lam) + Real.exp (-x k / lam)
  have ha_nonneg (k : Fin N) : 0 ≤ a k := by positivity
  have hterm (k : Fin N) :
      (a n / a k) ^ (lam / mu) = a n ^ (lam / mu) * a k ^ (-lam / mu) := by
    rw [Real.div_rpow (ha_nonneg n) (ha_nonneg k), div_eq_mul_inv,
      ← Real.rpow_neg (ha_nonneg k), neg_div]
  rw [adaptiveWeight_def]
  change (∑ k : Fin N, (a n / a k) ^ (lam / mu))⁻¹ =
    a n ^ (-lam / mu) / ∑ k : Fin N, a k ^ (-lam / mu)
  simp_rw [hterm, ← Finset.mul_sum]
  rw [mul_inv, ← Real.rpow_neg (ha_nonneg n), neg_div, ← div_eq_mul_inv]

/-- Exponential `smoothAbs` quotient representation of `adaptiveWeight` when `0 < lam`. -/
theorem adaptiveWeight_eq_exp_smoothAbs_div {N : ℕ} {lam mu : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    adaptiveWeight lam mu x n =
      Real.exp (-smoothAbs lam (x n) / mu) /
        ∑ k : Fin N, Real.exp (-smoothAbs lam (x k) / mu) := by
  rw [adaptiveWeight_eq_div_sum_rpow, exp_neg_div_smoothAbs hlam (x n)]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ (exp_neg_div_smoothAbs hlam (x k)).symm

/-- Softmax representation of `adaptiveWeight` in terms of `smoothAbs` when `0 < lam`. -/
theorem adaptiveWeight_eq_softmax_smoothAbs {N : ℕ} {lam mu : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    adaptiveWeight lam mu x n = Finset.univ.softmax (fun k ↦ -smoothAbs lam (x k) / mu) n := by
  rw [adaptiveWeight_eq_exp_smoothAbs_div hlam, Finset.softmax_apply]

/-- For `0 < lam`, the `n`-th adaptive weight `x ↦ adaptiveWeight lam mu x n` is infinitely
differentiable (`C^∞`) on `EuclideanSpace ℝ (Fin N)`. -/
theorem contDiff_adaptiveWeight {N : ℕ} {lam mu : ℝ} (hlam : 0 < lam) (n : Fin N) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin N) ↦ adaptiveWeight lam mu x n) := by
  rw [funext fun x ↦ adaptiveWeight_eq_exp_smoothAbs_div hlam x n]
  have hexp (k : Fin N) :
      ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin N) ↦ Real.exp (-smoothAbs lam (x k) / mu)) :=
    Real.contDiff_exp.comp
      ((((contDiff_smoothAbs hlam).comp (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff).neg).div_const
        mu)
  refine (hexp n).div (ContDiff.sum fun k _ ↦ hexp k) fun _ ↦ ?_
  exact (Finset.sum_pos (fun k _ ↦ Real.exp_pos _) ⟨n, Finset.mem_univ n⟩).ne'

/-- Explicit `HasGradientAt` formula for the `n`-th adaptive weight `y ↦ adaptiveWeight lam mu y n`
when `0 < lam`. -/
theorem hasGradientAt_adaptiveWeight {N : ℕ} {lam mu : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    HasGradientAt (fun y ↦ adaptiveWeight lam mu y n)
      ((WithLp.equiv 2 (Fin N → ℝ)).symm fun m ↦
        (1 / mu) * Real.tanh (x m / lam) * adaptiveWeight lam mu x n *
          (adaptiveWeight lam mu x m - if m = n then 1 else 0))
      x := by
  set E : Fin N → EuclideanSpace ℝ (Fin N) → ℝ := fun k y ↦ Real.exp (-smoothAbs lam (y k) / mu)
  set S : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ∑ k : Fin N, E k y
  have hS_pos_all (y : EuclideanSpace ℝ (Fin N)) : 0 < S y :=
    Finset.sum_pos (fun k _ ↦ Real.exp_pos _) ⟨n, Finset.mem_univ n⟩
  have heq : (fun y : EuclideanSpace ℝ (Fin N) ↦ adaptiveWeight lam mu y n) =
      fun y ↦ Real.exp (-smoothAbs lam (y n) / mu - Real.log (S y)) :=
    funext fun y ↦ by
      rw [adaptiveWeight_eq_exp_smoothAbs_div hlam y n, Real.exp_sub, Real.exp_log (hS_pos_all y)]
  rw [heq]
  have hterm_lin (k : Fin N) :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ -smoothAbs lam (y k) / mu)
        ((-(1 / mu) * Real.tanh (x k / lam)) • EuclideanSpace.proj (𝕜 := ℝ) k) x := by
    have hd : HasDerivAt (fun t : ℝ ↦ -smoothAbs lam t / mu)
        (-(1 / mu) * Real.tanh (x k / lam)) (x k) :=
      (((hasDerivAt_smoothAbs hlam (x k)).neg).div_const mu).congr_deriv (by ring)
    refine (hd.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt).congr_fderiv ?_
    ext v; simp only [_root_.smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
  have hE (k : Fin N) : HasFDerivAt (E k)
      ((E k x * (-(1 / mu) * Real.tanh (x k / lam))) • EuclideanSpace.proj (𝕜 := ℝ) k) x := by
    refine (hterm_lin k).exp.congr_fderiv ?_
    ext v; simp only [_root_.smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, E]; ring
  have hS : HasFDerivAt S
      (∑ k : Fin N,
        (E k x * (-(1 / mu) * Real.tanh (x k / lam))) • EuclideanSpace.proj (𝕜 := ℝ) k) x :=
    HasFDerivAt.fun_sum fun k _ ↦ hE k
  have hdiff := ((hterm_lin n).fun_sub (hS.log (hS_pos_all x).ne')).exp
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hdiff.congr_fderiv ?_
  ext v
  have hexp_eq : Real.exp (-smoothAbs lam (x n) / mu - Real.log (S x)) =
      adaptiveWeight lam mu x n := by
    rw [adaptiveWeight_eq_exp_smoothAbs_div hlam x n, Real.exp_sub, Real.exp_log (hS_pos_all x)]
  simp only [_root_.smul_apply, _root_.sub_apply, _root_.sum_apply, EuclideanSpace.coe_proj,
    smul_eq_mul, toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    WithLp.equiv_symm_apply, hexp_eq]
  have hvn : -(1 / mu) * Real.tanh (x n / lam) * v n =
      ∑ m : Fin N, (if m = n then -(1 / mu) * Real.tanh (x m / lam) * v m else 0) := by
    rw [Finset.sum_ite_eq' Finset.univ n]; simp only [Finset.mem_univ, ↓reduceIte]
  rw [hvn, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hφm : (S x)⁻¹ * E m x = adaptiveWeight lam mu x m := by
    rw [adaptiveWeight_eq_exp_smoothAbs_div hlam x m, div_eq_mul_inv, mul_comm]
  have hrew : (S x)⁻¹ * (E m x * (-(1 / mu) * Real.tanh (x m / lam)) * v m) =
      adaptiveWeight lam mu x m * (-(1 / mu) * Real.tanh (x m / lam)) * v m := by
    calc (S x)⁻¹ * (E m x * (-(1 / mu) * Real.tanh (x m / lam)) * v m)
      _ = ((S x)⁻¹ * E m x) * (-(1 / mu) * Real.tanh (x m / lam)) * v m := by ring
      _ = adaptiveWeight lam mu x m * (-(1 / mu) * Real.tanh (x m / lam)) * v m := by rw [hφm]
  rw [hrew]; split_ifs <;> ring

/-- Explicit `HasGradientAt` formula for `ulpens lam mu` when `0 < lam` and `0 < mu`: the `n`-th
coordinate of the gradient at `x` is
`(N : ℝ) * adaptiveWeight lam mu x n * Real.tanh (x n / lam)`. -/
theorem hasGradientAt_ulpens {N : ℕ} {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (x : EuclideanSpace ℝ (Fin N)) :
    HasGradientAt (ulpens lam mu)
      ((WithLp.equiv 2 (Fin N → ℝ)).symm fun n ↦
        (N : ℝ) * adaptiveWeight lam mu x n * Real.tanh (x n / lam))
      x := by
  rw [funext (ulpens_eq_mul_smoothMin_smoothAbs (mu := mu) hlam)]
  set z : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun y ↦ (WithLp.equiv 2 (Fin N → ℝ)).symm fun n ↦ smoothAbs lam (y n)
  have hz_coord (n : Fin N) :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ smoothAbs lam (y n))
        (Real.tanh (x n / lam) • EuclideanSpace.proj (𝕜 := ℝ) n) x := by
    refine ((hasDerivAt_smoothAbs hlam (x n)).comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) n).hasFDerivAt).congr_fderiv ?_
    ext v
    simp only [_root_.smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
  let L₀ : EuclideanSpace ℝ (Fin N) →L[ℝ] (Fin N → ℝ) :=
    ContinuousLinearMap.pi fun n ↦ Real.tanh (x n / lam) • EuclideanSpace.proj (𝕜 := ℝ) n
  have hz :
      HasFDerivAt z ((EuclideanSpace.equiv (Fin N) ℝ).symm.toContinuousLinearMap.comp L₀) x := by
    change HasFDerivAt
      (fun y ↦ (EuclideanSpace.equiv (Fin N) ℝ).symm fun n ↦ smoothAbs lam (y n)) _ x
    exact (EuclideanSpace.equiv (Fin N) ℝ).symm.hasFDerivAt.comp x (hasFDerivAt_pi.mpr hz_coord)
  have hmin := (hasGradientAt_smoothMin hmu (z x)).hasFDerivAt
  have hcomp := (hmin.comp x hz).const_mul (N : ℝ)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, WithLp.equiv_symm_apply, smul_eq_mul, z]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hL₀ : ((EuclideanSpace.equiv (Fin N) ℝ).symm (L₀ v)) n = Real.tanh (x n / lam) * v n :=
    rfl
  rw [hL₀, ← adaptiveWeight_eq_exp_smoothAbs_div hlam x n]
  ring

/-- Coordinate formula for the Euclidean gradient `∇ (ulpens lam mu) x` when `0 < lam` and
`0 < mu`. -/
theorem gradient_ulpens_apply {N : ℕ} {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    (∇ (ulpens lam mu) x) n =
      (N : ℝ) * adaptiveWeight lam mu x n * Real.tanh (x n / lam) := by
  rw [(hasGradientAt_ulpens hlam hmu x).gradient]
  rfl

end UlpensAndGradient

/-! ### 2. Approximation and Continuity Properties -/

section ApproximationAndContinuity

/-- Uniform lower bound for `ulpens`: when `N ≠ 0`, `0 < lam`, and `0 < mu`,
$N \min(|\mathbf{x}|) - N \mu \ln N \le \psi(\mathbf{x})$. -/
theorem mul_minAbs_sub_le_ulpens {N : ℕ} [NeZero N] {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (x : EuclideanSpace ℝ (Fin N)) :
    (N : ℝ) * minAbs x - (N : ℝ) * mu * Real.log N ≤ ulpens lam mu x := by
  set z : EuclideanSpace ℝ (Fin N) :=
    (WithLp.equiv 2 (Fin N → ℝ)).symm fun n ↦ smoothAbs lam (x n)
  rw [ulpens_eq_mul_smoothMin_smoothAbs hlam x]
  have hmin_le : minAbs x ≤ Finset.univ.inf' Finset.univ_nonempty fun n ↦ z n :=
    Finset.le_inf' Finset.univ_nonempty _ fun n _ ↦
      (minAbs_le_abs x n).trans (abs_lt_smoothAbs hlam (x n)).le
  have hsm := inf'_sub_le_smoothMin hmu z
  rw [Fintype.card_fin] at hsm
  have hbound : minAbs x - mu * Real.log N ≤ smoothMin mu z := by linarith
  calc
    (N : ℝ) * minAbs x - (N : ℝ) * mu * Real.log N
      = (N : ℝ) * (minAbs x - mu * Real.log N) := by ring
    _ ≤ (N : ℝ) * smoothMin mu z := mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg N)

/-- Uniform upper bound for `ulpens`: when `N ≠ 0`, `0 < lam`, and `0 < mu`,
$\psi(\mathbf{x}) \le N \min(|\mathbf{x}|) + N \lambda \ln 2$. -/
theorem ulpens_le_mul_minAbs_add {N : ℕ} [NeZero N] {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (x : EuclideanSpace ℝ (Fin N)) :
    ulpens lam mu x ≤ (N : ℝ) * minAbs x + (N : ℝ) * lam * Real.log 2 := by
  set z : EuclideanSpace ℝ (Fin N) :=
    (WithLp.equiv 2 (Fin N → ℝ)).symm fun n ↦ smoothAbs lam (x n)
  rw [ulpens_eq_mul_smoothMin_smoothAbs hlam x]
  obtain ⟨n₀, hn₀⟩ := exists_eq_minAbs x
  have hinf_le : (Finset.univ.inf' Finset.univ_nonempty fun n ↦ z n) ≤
      minAbs x + lam * Real.log 2 := by
    calc
      (Finset.univ.inf' Finset.univ_nonempty fun n ↦ z n) ≤ z n₀ :=
        Finset.inf'_le (fun n ↦ z n) (Finset.mem_univ n₀)
      _ = smoothAbs lam (x n₀) := rfl
      _ ≤ |x n₀| + lam * Real.log 2 := smoothAbs_le_abs_add hlam (x n₀)
      _ = minAbs x + lam * Real.log 2 := by rw [hn₀]
  have hbound : smoothMin mu z ≤ minAbs x + lam * Real.log 2 :=
    (smoothMin_le_inf' hmu z).trans hinf_le
  calc
    (N : ℝ) * smoothMin mu z ≤ (N : ℝ) * (minAbs x + lam * Real.log 2) :=
      mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg N)
    _ = (N : ℝ) * minAbs x + (N : ℝ) * lam * Real.log 2 := by ring

/-- Joint small-parameter convergence of `ulpens`: for `N ≠ 0`, as `(lam, mu) → (0, 0)` through
positive reals (`𝓝[>] 0 ×ˢ 𝓝[>] 0`), `ulpens lam mu x` converges to `(N : ℝ) * minAbs x`. -/
theorem tendsto_ulpens_minAbs {N : ℕ} [NeZero N] (x : EuclideanSpace ℝ (Fin N)) :
    Tendsto (fun p : ℝ × ℝ ↦ ulpens p.1 p.2 x) (𝓝[>] 0 ×ˢ 𝓝[>] 0)
      (𝓝 ((N : ℝ) * minAbs x)) := by
  have hle_nhds : 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ) ≤ 𝓝 (0, 0) :=
    (Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds).trans nhds_prod_eq.ge
  have hlow :
      Tendsto (fun p : ℝ × ℝ ↦ (N : ℝ) * minAbs x - (N : ℝ) * p.2 * Real.log N)
        (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 ((N : ℝ) * minAbs x)) := by
    have hcont : Continuous fun p : ℝ × ℝ ↦ (N : ℝ) * minAbs x - (N : ℝ) * p.2 * Real.log N := by
      fun_prop
    simpa using (hcont.tendsto (0, 0)).mono_left hle_nhds
  have hup :
      Tendsto (fun p : ℝ × ℝ ↦ (N : ℝ) * minAbs x + (N : ℝ) * p.1 * Real.log 2)
        (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 ((N : ℝ) * minAbs x)) := by
    have hcont : Continuous fun p : ℝ × ℝ ↦ (N : ℝ) * minAbs x + (N : ℝ) * p.1 * Real.log 2 := by
      fun_prop
    simpa using (hcont.tendsto (0, 0)).mono_left hle_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
    exact mul_minAbs_sub_le_ulpens hp.1 hp.2 x
  · filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
    exact ulpens_le_mul_minAbs_add hp.1 hp.2 x

/-- For any fixed `lam : ℝ`, as `mu → +∞` (`atTop`), `adaptiveWeight lam mu x n` converges to the
uniform weight `1 / (N : ℝ)`. -/
theorem tendsto_adaptiveWeight_atTop {N : ℕ} (lam : ℝ) (x : EuclideanSpace ℝ (Fin N))
    (n : Fin N) :
    Tendsto (fun mu ↦ adaptiveWeight lam mu x n) atTop (𝓝 (1 / (N : ℝ))) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp n.pos)
  have hdiv : Tendsto (fun mu : ℝ ↦ lam / mu) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hterm (k : Fin N) : Tendsto (fun mu : ℝ ↦
      ((Real.exp (x n / lam) + Real.exp (-x n / lam)) /
        (Real.exp (x k / lam) + Real.exp (-x k / lam))) ^ (lam / mu)) atTop (𝓝 1) := by
    set c : ℝ := (Real.exp (x n / lam) + Real.exp (-x n / lam)) /
      (Real.exp (x k / lam) + Real.exp (-x k / lam))
    have hc : c ≠ 0 := by positivity
    simpa [Function.comp_def] using (Real.continuousAt_const_rpow hc).tendsto.comp hdiv
  have hsum : Tendsto (fun mu : ℝ ↦ ∑ k : Fin N,
      ((Real.exp (x n / lam) + Real.exp (-x n / lam)) /
        (Real.exp (x k / lam) + Real.exp (-x k / lam))) ^ (lam / mu)) atTop (𝓝 (N : ℝ)) := by
    simpa using tendsto_sum_finset Finset.univ _ (fun _ ↦ (1 : ℝ)) fun k _ ↦ hterm k
  simpa only [adaptiveWeight_def, one_div] using hsum.inv₀ hN

private lemma tendsto_exp_neg_smoothAbs_div (t : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ Real.exp (-smoothAbs p.1 t / p.2)) (𝓝[>] 0 ×ˢ atTop) (𝓝 1) := by
  have hdiv : Tendsto (fun p : ℝ × ℝ ↦ -(|t| + Real.log 2) / p.2) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_id).comp tendsto_snd
  have hlow : Tendsto (fun p : ℝ × ℝ ↦ Real.exp (-(|t| + Real.log 2) / p.2))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 1) := by
    have hcomp := Real.continuous_exp.continuousAt.tendsto.comp hdiv
    rwa [Real.exp_zero] at hcomp
  have hmem : Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) ×ˢ (atTop : Filter ℝ) :=
    Filter.prod_mem_prod (Ioo_mem_nhdsGT zero_lt_one) (eventually_gt_atTop 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hmem] with p hp
    have hle := smoothAbs_le_abs_add hp.1.1 t
    have hlog := mul_le_mul_of_nonneg_right hp.1.2.le (Real.log_nonneg one_le_two)
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (by linarith)) hp.2.le)
  · filter_upwards [hmem] with p hp
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (smoothAbs_pos hp.1.1 t).le) hp.2.le)

/-- Joint limit of `adaptiveWeight`: as `(lam, mu) → (0⁺, +∞)` (`𝓝[>] 0 ×ˢ atTop`),
`adaptiveWeight lam mu x n` converges to `1 / (N : ℝ)`. -/
theorem tendsto_adaptiveWeight_nhdsGT_prod_atTop {N : ℕ} (x : EuclideanSpace ℝ (Fin N))
    (n : Fin N) :
    Tendsto (fun p : ℝ × ℝ ↦ adaptiveWeight p.1 p.2 x n) (𝓝[>] 0 ×ˢ atTop)
      (𝓝 (1 / (N : ℝ))) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp n.pos)
  have hsum : Tendsto (fun p : ℝ × ℝ ↦ ∑ k : Fin N, Real.exp (-smoothAbs p.1 (x k) / p.2))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (N : ℝ)) := by
    simpa using tendsto_sum_finset Finset.univ
      (fun (k : Fin N) (p : ℝ × ℝ) ↦ Real.exp (-smoothAbs p.1 (x k) / p.2)) (fun _ ↦ (1 : ℝ))
      fun k _ ↦ tendsto_exp_neg_smoothAbs_div (x k)
  refine ((tendsto_exp_neg_smoothAbs_div (x n)).div hsum hN).congr' ?_
  filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin Filter.univ_mem] with p hp
  exact (adaptiveWeight_eq_exp_smoothAbs_div hp.1 x n).symm

/-- Asymptotic $\ell_1$-subgradient recovery: as `(lam, mu) → (0⁺, +∞)` (`𝓝[>] 0 ×ˢ atTop`), the
`n`-th coordinate `(∇ (ulpens lam mu) x) n` converges to `Real.sign (x n)`. -/
theorem tendsto_gradient_ulpens_sign {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    Tendsto (fun p : ℝ × ℝ ↦ (∇ (ulpens p.1 p.2) x) n) (𝓝[>] 0 ×ˢ atTop)
      (𝓝 (Real.sign (x n))) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp n.pos)
  have htanh : Tendsto (fun p : ℝ × ℝ ↦ Real.tanh (x n / p.1)) (𝓝[>] 0 ×ˢ atTop)
      (𝓝 (Real.sign (x n))) := (tendsto_tanh_div_sign (x n)).comp tendsto_fst
  have hprod := (((tendsto_const_nhds (x := (N : ℝ))).mul
    (tendsto_adaptiveWeight_nhdsGT_prod_atTop x n)).mul htanh)
  rw [mul_one_div_cancel hN, one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin (eventually_gt_atTop (0 : ℝ))]
    with p hp
  exact (gradient_ulpens_apply hp.1 hp.2 x n).symm

private lemma continuousOn_sum_finset {κ : Type*} (s : Finset κ) (g : κ → ℝ → ℝ) {u : Set ℝ}
    (hg : ∀ k ∈ s, ContinuousOn (g k) u) :
    ContinuousOn (fun a ↦ ∑ k ∈ s, g k a) u := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuousOn_const
  | insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- For fixed `lam : ℝ` and `x : EuclideanSpace ℝ (Fin N)`, `mu ↦ adaptiveWeight lam mu x n` is
continuous on `Set.Ioi 0`. -/
theorem continuousOn_adaptiveWeight_mu_apply {N : ℕ} (lam : ℝ) (x : EuclideanSpace ℝ (Fin N))
    (n : Fin N) :
    ContinuousOn (fun mu ↦ adaptiveWeight lam mu x n) (Set.Ioi 0) := by
  have hdiv : ContinuousOn (fun mu : ℝ ↦ lam / mu) (Set.Ioi 0) :=
    continuousOn_const.div continuousOn_id fun _ hmu ↦ ne_of_gt hmu
  have hterm (k : Fin N) : ContinuousOn (fun mu : ℝ ↦
      ((Real.exp (x n / lam) + Real.exp (-x n / lam)) /
        (Real.exp (x k / lam) + Real.exp (-x k / lam))) ^ (lam / mu)) (Set.Ioi 0) := by
    set c : ℝ := (Real.exp (x n / lam) + Real.exp (-x n / lam)) /
      (Real.exp (x k / lam) + Real.exp (-x k / lam))
    have hc : 0 < c := by positivity
    have hcont : Continuous (fun t : ℝ ↦ Real.exp (Real.log c * t)) := by fun_prop
    exact (hcont.comp_continuousOn hdiv).congr fun mu _ ↦ by
      dsimp only [Function.comp_apply]; rw [Real.rpow_def_of_pos hc]
  have hsum := continuousOn_sum_finset Finset.univ _ fun k _ ↦ hterm k
  exact hsum.inv₀ fun mu _ ↦
    (Finset.sum_pos (fun k _ ↦ Real.rpow_pos_of_pos (by positivity) _) ⟨n, Finset.mem_univ n⟩).ne'

/-- For fixed `lam : ℝ` and `x : EuclideanSpace ℝ (Fin N)`, the adaptive weight tuple
`mu ↦ adaptiveWeight lam mu x` is continuous on `Set.Ioi 0`. -/
theorem continuousOn_adaptiveWeight_mu {N : ℕ} (lam : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    ContinuousOn (fun mu ↦ adaptiveWeight lam mu x) (Set.Ioi 0) :=
  continuousOn_pi.mpr fun n ↦ continuousOn_adaptiveWeight_mu_apply lam x n

/-- When `1 < N`, for any `lam : ℝ` and `x : EuclideanSpace ℝ (Fin N)`, `ulpens lam mu x` diverges
to `-∞` (`atBot`) as `mu → +∞` (`atTop`). -/
theorem tendsto_ulpens_mu_atTop_atBot {N : ℕ} (hN : 1 < N) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    Tendsto (fun mu ↦ ulpens lam mu x) atTop atBot := by
  have hN_one : (1 : ℝ) < (N : ℝ) := Nat.one_lt_cast.mpr hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans hN_one
  have hdiv : Tendsto (fun mu : ℝ ↦ -lam / mu) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hterm (n : Fin N) :
      Tendsto (fun mu : ℝ ↦ (Real.exp (x n / lam) + Real.exp (-x n / lam)) ^ (-lam / mu))
        atTop (𝓝 1) := by
    have hc : Real.exp (x n / lam) + Real.exp (-x n / lam) ≠ 0 := by positivity
    have hcomp := (Real.continuousAt_const_rpow hc).tendsto.comp hdiv
    rwa [Real.rpow_zero] at hcomp
  have hsum : Tendsto
      (fun mu : ℝ ↦ ∑ n : Fin N, (Real.exp (x n / lam) + Real.exp (-x n / lam)) ^ (-lam / mu))
      atTop (𝓝 (N : ℝ)) := by
    simpa using tendsto_sum_finset Finset.univ
      (fun (n : Fin N) (mu : ℝ) ↦ (Real.exp (x n / lam) + Real.exp (-x n / lam)) ^ (-lam / mu))
      (fun _ ↦ (1 : ℝ)) fun n _ ↦ hterm n
  have hlog : Tendsto (fun mu : ℝ ↦ (N : ℝ) *
      Real.log (∑ n : Fin N, (Real.exp (x n / lam) + Real.exp (-x n / lam)) ^ (-lam / mu)))
      atTop (𝓝 ((N : ℝ) * Real.log N)) :=
    tendsto_const_nhds.mul ((Real.continuousAt_log hN_pos.ne').tendsto.comp hsum)
  set c : ℝ := (N : ℝ) * Real.log N
  have hc : 0 < c := mul_pos hN_pos (Real.log_pos hN_one)
  have hev := hlog.eventually (Ici_mem_nhds (half_lt_self hc))
  have hlin : Tendsto (fun mu : ℝ ↦ -(c / 2 * mu)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop (half_pos hc) tendsto_id)
  refine tendsto_atBot_mono' atTop ?_ hlin
  filter_upwards [hev, eventually_ge_atTop (0 : ℝ)] with mu hmu_c hmu_nonneg
  rw [ulpens_def]
  have hmul := mul_le_mul_of_nonneg_right hmu_c hmu_nonneg
  linarith

end ApproximationAndContinuity

/-! ### 3. ULPENS for Inducing Structured Sparsity -/

section StructuredSparsity

/-- Vector of smoothly approximated group $\ell_2$ norms
$[h^\lambda_{\ell_2}(\mathbf{x}_{\mathcal{G}_1}), \dots,
h^\lambda_{\ell_2}(\mathbf{x}_{\mathcal{G}_M})]^{\mathsf{T}} \in \mathbb{R}^M$ associated with a
partition `𝒢 : GroupPartition N M`. -/
noncomputable def groupSmoothL2Vec {N M : ℕ} (lam : ℝ) (𝒢 : GroupPartition N M)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin M) :=
  (WithLp.equiv 2 (Fin M → ℝ)).symm fun m ↦ smoothL2 lam (restrictGroup x (𝒢.groups m))

/-- Definitional formula for `groupSmoothL2Vec`. -/
lemma groupSmoothL2Vec_def {N M : ℕ} (lam : ℝ) (𝒢 : GroupPartition N M)
    (x : EuclideanSpace ℝ (Fin N)) :
    groupSmoothL2Vec lam 𝒢 x =
      (WithLp.equiv 2 (Fin M → ℝ)).symm fun m ↦ smoothL2 lam (restrictGroup x (𝒢.groups m)) :=
  rfl

/-- Coordinate evaluation of `groupSmoothL2Vec`. -/
@[simp, grind =]
lemma groupSmoothL2Vec_apply {N M : ℕ} (lam : ℝ) (𝒢 : GroupPartition N M)
    (x : EuclideanSpace ℝ (Fin N)) (m : Fin M) :
    groupSmoothL2Vec lam 𝒢 x m = smoothL2 lam (restrictGroup x (𝒢.groups m)) :=
  rfl

/-- `groupSmoothL2Vec` is even under negation of `x`. -/
@[simp, grind =]
theorem groupSmoothL2Vec_neg {N M : ℕ} (lam : ℝ) (𝒢 : GroupPartition N M)
    (x : EuclideanSpace ℝ (Fin N)) :
    groupSmoothL2Vec lam 𝒢 (-x) = groupSmoothL2Vec lam 𝒢 x := by
  ext m
  simp only [groupSmoothL2Vec_apply, restrictGroup_neg, smoothL2_eq_sqrt_sum_smoothAbs_sq,
    PiLp.neg_apply, smoothAbs_neg]

/-- Structured-sparsity ULPENS penalty
$\psi^{\mathcal{G}}(\mathbf{x}) =
\psi([h^\lambda_{\ell_2}(\mathbf{x}_{\mathcal{G}_1}), \dots,
h^\lambda_{\ell_2}(\mathbf{x}_{\mathcal{G}_M})]^{\mathsf{T}})$ associated with `𝒢`. -/
noncomputable def structuredUlpens {N M : ℕ} (lam mu : ℝ) (𝒢 : GroupPartition N M)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ulpens lam mu (groupSmoothL2Vec lam 𝒢 x)

/-- Definitional formula for `structuredUlpens`. -/
lemma structuredUlpens_def {N M : ℕ} (lam mu : ℝ) (𝒢 : GroupPartition N M)
    (x : EuclideanSpace ℝ (Fin N)) :
    structuredUlpens lam mu 𝒢 x = ulpens lam mu (groupSmoothL2Vec lam 𝒢 x) :=
  rfl

/-- `structuredUlpens` is even under negation of `x`. -/
@[simp, grind =]
theorem structuredUlpens_neg {N M : ℕ} (lam mu : ℝ) (𝒢 : GroupPartition N M)
    (x : EuclideanSpace ℝ (Fin N)) :
    structuredUlpens lam mu 𝒢 (-x) = structuredUlpens lam mu 𝒢 x := by
  rw [structuredUlpens_def, structuredUlpens_def, groupSmoothL2Vec_neg]

/-- For `0 < lam` and `0 < mu`, `structuredUlpens lam mu 𝒢` is infinitely differentiable (`C^∞`) on
`EuclideanSpace ℝ (Fin N)`. -/
theorem contDiff_structuredUlpens {N M : ℕ} {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (𝒢 : GroupPartition N M) :
    ContDiff ℝ ⊤ (structuredUlpens lam mu 𝒢) := by
  have hvec : ContDiff ℝ ⊤ (groupSmoothL2Vec lam 𝒢) := by
    change ContDiff ℝ ⊤
      (fun x : EuclideanSpace ℝ (Fin N) ↦
        (EuclideanSpace.equiv (Fin M) ℝ).symm fun m ↦
          smoothL2 lam (restrictGroupCLM (𝒢.groups m) x))
    exact (EuclideanSpace.equiv (Fin M) ℝ).symm.contDiff.comp
      (contDiff_pi.mpr fun m ↦
        (contDiff_smoothL2 hlam).comp (restrictGroupCLM (𝒢.groups m)).contDiff)
  exact (contDiff_ulpens hlam hmu).comp hvec

/-- Explicit chain-rule `HasGradientAt` formula for `structuredUlpens lam mu 𝒢` when `0 < lam` and
`0 < mu`. -/
theorem hasGradientAt_structuredUlpens {N M : ℕ} {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (𝒢 : GroupPartition N M) (x : EuclideanSpace ℝ (Fin N)) :
    HasGradientAt (structuredUlpens lam mu 𝒢)
      ((WithLp.equiv 2 (Fin N → ℝ)).symm fun n ↦
        (∇ (ulpens lam mu) (groupSmoothL2Vec lam 𝒢 x)) (𝒢.groupOf n) *
          (∇ (smoothL2 lam) (restrictGroup x (𝒢.groups (𝒢.groupOf n))))
            ⟨n, mem_groups_groupOf 𝒢 n⟩)
      x := by
  set u := groupSmoothL2Vec lam 𝒢 x
  have hΨ : HasGradientAt (ulpens lam mu) (∇ (ulpens lam mu) u) u := by
    rw [(hasGradientAt_ulpens hlam hmu u).gradient]; exact hasGradientAt_ulpens hlam hmu u
  let gm : Fin M → EuclideanSpace ℝ (Fin N) := fun m ↦
    (WithLp.equiv 2 (Fin N → ℝ)).symm fun n : Fin N ↦
      if hn : n ∈ 𝒢.groups m then (∇ (smoothL2 lam) (restrictGroup x (𝒢.groups m))) ⟨n, hn⟩ else 0
  have hgm (m : Fin M) :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ smoothL2 lam (restrictGroup y (𝒢.groups m)))
        (toDual ℝ (EuclideanSpace ℝ (Fin N)) (gm m)) x := by
    have hl2 : HasGradientAt (smoothL2 lam)
        (∇ (smoothL2 lam) (restrictGroup x (𝒢.groups m))) (restrictGroup x (𝒢.groups m)) := by
      rw [(hasGradientAt_smoothL2 hlam (restrictGroup x (𝒢.groups m))).gradient]
      exact hasGradientAt_smoothL2 hlam (restrictGroup x (𝒢.groups m))
    exact (hasGradientAt_comp_restrictGroup hl2).hasFDerivAt
  let L₀ : EuclideanSpace ℝ (Fin N) →L[ℝ] (Fin M → ℝ) :=
    ContinuousLinearMap.pi fun m ↦ toDual ℝ (EuclideanSpace ℝ (Fin N)) (gm m)
  have hu : HasFDerivAt (groupSmoothL2Vec lam 𝒢)
      ((EuclideanSpace.equiv (Fin M) ℝ).symm.toContinuousLinearMap.comp L₀) x := by
    change HasFDerivAt (fun y ↦ (EuclideanSpace.equiv (Fin M) ℝ).symm fun m ↦
      smoothL2 lam (restrictGroup y (𝒢.groups m))) _ x
    exact (EuclideanSpace.equiv (Fin M) ℝ).symm.hasFDerivAt.comp x (hasFDerivAt_pi.mpr hgm)
  have hcomp : HasFDerivAt (structuredUlpens lam mu 𝒢) _ x := hΨ.hasFDerivAt.comp x hu
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, toDual_apply_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, WithLp.equiv_symm_apply]
  have hL₀ (m : Fin M) : ((EuclideanSpace.equiv (Fin M) ℝ).symm (L₀ v)) m =
      ∑ n : Fin N, v n * (if hn : n ∈ 𝒢.groups m then
        (∇ (smoothL2 lam) (restrictGroup x (𝒢.groups m))) ⟨n, hn⟩ else 0) := by
    change (toDual ℝ (EuclideanSpace ℝ (Fin N)) (gm m)) v = _
    simp only [toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      WithLp.equiv_symm_apply, gm]
  simp_rw [hL₀, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_eq_single (𝒢.groupOf n)]
  · simp only [mem_groups_groupOf 𝒢 n, ↓reduceDIte]; ring
  · intro m _ hm
    have hn : n ∉ 𝒢.groups m := fun hmem ↦ hm (eq_groupOf_of_mem hmem)
    simp only [hn, ↓reduceDIte]; ring
  · exact fun habs ↦ False.elim (habs (Finset.mem_univ (𝒢.groupOf n)))

/-- Coordinate formula for `∇ (structuredUlpens lam mu 𝒢) x` at `n : Fin N` when `0 < lam` and
`0 < mu`. -/
theorem gradient_structuredUlpens_apply {N M : ℕ} {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (𝒢 : GroupPartition N M) (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    (∇ (structuredUlpens lam mu 𝒢) x) n =
      (∇ (ulpens lam mu) (groupSmoothL2Vec lam 𝒢 x)) (𝒢.groupOf n) *
        (∇ (smoothL2 lam) (restrictGroup x (𝒢.groups (𝒢.groupOf n))))
          ⟨n, mem_groups_groupOf 𝒢 n⟩ := by
  rw [(hasGradientAt_structuredUlpens hlam hmu 𝒢 x).gradient]; rfl

/-- Coordinate formula for `∇ (structuredUlpens lam mu 𝒢) x` at `n ∈ 𝒢.groups m` when `0 < lam` and
`0 < mu`. -/
theorem gradient_structuredUlpens_apply_of_mem {N M : ℕ} {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (𝒢 : GroupPartition N M) (x : EuclideanSpace ℝ (Fin N))
    {n : Fin N} {m : Fin M} (hn : n ∈ 𝒢.groups m) :
    (∇ (structuredUlpens lam mu 𝒢) x) n =
      (∇ (ulpens lam mu) (groupSmoothL2Vec lam 𝒢 x)) m *
        (∇ (smoothL2 lam) (restrictGroup x (𝒢.groups m))) ⟨n, hn⟩ := by
  obtain rfl := eq_groupOf_of_mem hn
  exact gradient_structuredUlpens_apply hlam hmu 𝒢 x n

end StructuredSparsity

/-! ### 4. Ordered Weighting and Simplex Properties of Adaptive Weights -/

section AdaptiveWeightProperties

/-- Every adaptive weight `adaptiveWeight lam mu x n` is strictly positive. -/
theorem adaptiveWeight_pos {N : ℕ} (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    0 < adaptiveWeight lam mu x n := by
  rw [adaptiveWeight_def]
  exact inv_pos.mpr
    (Finset.sum_pos (fun k _ ↦ Real.rpow_pos_of_pos (by positivity) _) ⟨n, Finset.mem_univ n⟩)

/-- Every adaptive weight `adaptiveWeight lam mu x n` is at most `1`. -/
theorem adaptiveWeight_le_one {N : ℕ} (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    adaptiveWeight lam mu x n ≤ 1 := by
  rw [adaptiveWeight_def]
  refine inv_le_one_of_one_le₀ ?_
  have hpos : 0 < Real.exp (x n / lam) + Real.exp (-x n / lam) := by positivity
  have hself : ((Real.exp (x n / lam) + Real.exp (-x n / lam)) /
      (Real.exp (x n / lam) + Real.exp (-x n / lam))) ^ (lam / mu) = 1 := by
    rw [div_self hpos.ne', Real.one_rpow]
  rw [← hself]
  exact Finset.single_le_sum
    (f := fun k : Fin N ↦ ((Real.exp (x n / lam) + Real.exp (-x n / lam)) /
      (Real.exp (x k / lam) + Real.exp (-x k / lam))) ^ (lam / mu))
    (fun k _ ↦ (Real.rpow_pos_of_pos (by positivity) _).le) (Finset.mem_univ n)

/-- Every adaptive weight lies in the half-open interval `(0, 1]`. -/
theorem adaptiveWeight_mem_Ioc {N : ℕ} (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    adaptiveWeight lam mu x n ∈ Set.Ioc 0 1 :=
  ⟨adaptiveWeight_pos lam mu x n, adaptiveWeight_le_one lam mu x n⟩

/-- When `1 < N`, every adaptive weight `adaptiveWeight lam mu x n` is strictly less than `1`. -/
theorem adaptiveWeight_lt_one {N : ℕ} (hN : 1 < N) (lam mu : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    adaptiveWeight lam mu x n < 1 := by
  rw [adaptiveWeight_def]
  refine inv_lt_one_of_one_lt₀ ?_
  have hcard : 1 < (Finset.univ : Finset (Fin N)).card := by
    simpa only [Finset.card_univ, Fintype.card_fin] using hN
  obtain ⟨m, -, hmn⟩ := Finset.exists_mem_ne hcard n
  set f : Fin N → ℝ := fun k ↦ ((Real.exp (x n / lam) + Real.exp (-x n / lam)) /
    (Real.exp (x k / lam) + Real.exp (-x k / lam))) ^ (lam / mu)
  have hpos : 0 < Real.exp (x n / lam) + Real.exp (-x n / lam) := by positivity
  have hfn : f n = 1 := by dsimp only [f]; rw [div_self hpos.ne', Real.one_rpow]
  have hfm : 0 < f m := Real.rpow_pos_of_pos (by positivity) _
  have hpair : ∑ k ∈ ({n, m} : Finset (Fin N)), f k ≤ ∑ k : Fin N, f k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun k _ _ ↦ (Real.rpow_pos_of_pos (by positivity) _).le
  rw [Finset.sum_pair hmn.symm, hfn] at hpair; linarith

/-- When `1 < N`, every adaptive weight lies in the open interval `(0, 1)`. -/
theorem adaptiveWeight_mem_Ioo {N : ℕ} (hN : 1 < N) (lam mu : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    adaptiveWeight lam mu x n ∈ Set.Ioo 0 1 :=
  ⟨adaptiveWeight_pos lam mu x n, adaptiveWeight_lt_one hN lam mu x n⟩

/-- In dimension `N = 1`, the unique adaptive weight `adaptiveWeight lam mu x 0` equals `1`. -/
@[simp, grind =]
theorem adaptiveWeight_fin_one (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    adaptiveWeight lam mu x 0 = 1 := by
  have hpos : 0 < Real.exp (x 0 / lam) + Real.exp (-x 0 / lam) := by positivity
  rw [adaptiveWeight_def, Fin.sum_univ_one, div_self hpos.ne', Real.one_rpow, inv_one]

/-- For `N ≠ 0`, the adaptive weights sum to `1`: $\sum_{n=1}^N \varphi_n^{(\mathbf{x})} = 1$. -/
theorem sum_adaptiveWeight {N : ℕ} [NeZero N] (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    ∑ n : Fin N, adaptiveWeight lam mu x n = 1 := by
  simp_rw [adaptiveWeight_eq_div_sum_rpow, ← Finset.sum_div]
  exact div_self
    (Finset.sum_pos (fun k _ ↦ Real.rpow_pos_of_pos (by positivity) _) Finset.univ_nonempty).ne'

/-- Coordinates of `x` with equal absolute values receive equal adaptive weights. -/
theorem adaptiveWeight_eq_of_abs_eq {N : ℕ} (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin N))
    {n m : Fin N} (h : |x n| = |x m|) :
    adaptiveWeight lam mu x n = adaptiveWeight lam mu x m := by
  have hexp : Real.exp (x n / lam) + Real.exp (-x n / lam) =
      Real.exp (x m / lam) + Real.exp (-x m / lam) := by
    rcases abs_eq_abs.mp h with hnm | hnm
    · rw [hnm]
    · rw [hnm, neg_neg, add_comm]
  rw [adaptiveWeight_def, adaptiveWeight_def, hexp]

/-- Ordered-weighting equivalence (`≤`): for `0 < lam` and `0 < mu`,
`adaptiveWeight lam mu x m ≤ adaptiveWeight lam mu x n` if and only if `|x n| ≤ |x m|`. -/
theorem adaptiveWeight_le_adaptiveWeight_iff {N : ℕ} {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (x : EuclideanSpace ℝ (Fin N)) (n m : Fin N) :
    adaptiveWeight lam mu x m ≤ adaptiveWeight lam mu x n ↔ |x n| ≤ |x m| := by
  have hS : 0 < ∑ k : Fin N, Real.exp (-smoothAbs lam (x k) / mu) :=
    Finset.sum_pos (fun k _ ↦ Real.exp_pos _) ⟨n, Finset.mem_univ n⟩
  rw [adaptiveWeight_eq_exp_smoothAbs_div hlam x m, adaptiveWeight_eq_exp_smoothAbs_div hlam x n,
    div_le_div_iff_of_pos_right hS, Real.exp_le_exp, div_le_div_iff_of_pos_right hmu,
    neg_le_neg_iff, smoothAbs_le_smoothAbs_iff hlam]

/-- Strict ordered-weighting equivalence (`<`): for `0 < lam` and `0 < mu`,
`adaptiveWeight lam mu x m < adaptiveWeight lam mu x n` if and only if `|x n| < |x m|`. -/
theorem adaptiveWeight_lt_adaptiveWeight_iff {N : ℕ} {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (x : EuclideanSpace ℝ (Fin N)) (n m : Fin N) :
    adaptiveWeight lam mu x m < adaptiveWeight lam mu x n ↔ |x n| < |x m| := by
  have hS : 0 < ∑ k : Fin N, Real.exp (-smoothAbs lam (x k) / mu) :=
    Finset.sum_pos (fun k _ ↦ Real.exp_pos _) ⟨n, Finset.mem_univ n⟩
  rw [adaptiveWeight_eq_exp_smoothAbs_div hlam x m, adaptiveWeight_eq_exp_smoothAbs_div hlam x n,
    div_lt_div_iff_of_pos_right hS, Real.exp_lt_exp, div_lt_div_iff_of_pos_right hmu,
    neg_lt_neg_iff, smoothAbs_lt_smoothAbs_iff hlam]

/-- Ordered weighting of `adaptiveWeight`: for `0 < lam` and `0 < mu`, smaller coordinate magnitude
`|x n| ≤ |x m|` yields larger adaptive weight
`adaptiveWeight lam mu x m ≤ adaptiveWeight lam mu x n`. -/
theorem adaptiveWeight_le_adaptiveWeight_of_abs_le {N : ℕ} {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (x : EuclideanSpace ℝ (Fin N)) {n m : Fin N} (h : |x n| ≤ |x m|) :
    adaptiveWeight lam mu x m ≤ adaptiveWeight lam mu x n :=
  (adaptiveWeight_le_adaptiveWeight_iff hlam hmu x n m).mpr h

/-- Any coordinate `n` attaining `minAbs x` maximizes `adaptiveWeight lam mu x` across all
coordinates when `0 < lam` and `0 < mu`. -/
theorem adaptiveWeight_le_of_eq_minAbs {N : ℕ} [NeZero N] {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) {x : EuclideanSpace ℝ (Fin N)} {n : Fin N} (hn : |x n| = minAbs x)
    (m : Fin N) :
    adaptiveWeight lam mu x m ≤ adaptiveWeight lam mu x n :=
  adaptiveWeight_le_adaptiveWeight_of_abs_le hlam hmu x (hn.trans_le (minAbs_le_abs x m))

/-- Multiplicity cap at minimum-magnitude coordinates: if `|x n| = minAbs x`, then
`adaptiveWeight lam mu x n` is at most `1 / J`, where `J` is the number of coordinates attaining
`minAbs x`. -/
theorem adaptiveWeight_le_one_div_card_minAbs {N : ℕ} [NeZero N] (lam mu : ℝ)
    {x : EuclideanSpace ℝ (Fin N)} {n : Fin N} (hn : |x n| = minAbs x) :
    adaptiveWeight lam mu x n ≤
      1 / ((Finset.univ.filter fun k : Fin N ↦ |x k| = minAbs x).card : ℝ) := by
  let s₀ := Finset.univ.filter fun k : Fin N ↦ |x k| = minAbs x
  have hn_mem : n ∈ s₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ n, hn⟩
  have hcard_pos : 0 < (s₀.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨n, hn_mem⟩)
  rw [le_div_iff₀ hcard_pos, mul_comm]
  calc (s₀.card : ℝ) * adaptiveWeight lam mu x n
    _ = ∑ _k ∈ s₀, adaptiveWeight lam mu x n := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ k ∈ s₀, adaptiveWeight lam mu x k :=
      Finset.sum_congr rfl fun k hk ↦
        adaptiveWeight_eq_of_abs_eq lam mu x (hn.trans (Finset.mem_filter.mp hk).2.symm)
    _ ≤ ∑ k : Fin N, adaptiveWeight lam mu x k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun k _ _ ↦ (adaptiveWeight_pos lam mu x k).le
    _ = 1 := sum_adaptiveWeight lam mu x

/-- For `N ≠ 0`, `0 < lam`, and `0 < mu`, the maximum adaptive weight across all coordinates is
bounded above by `1 / J`, where `J` is the multiplicity of `minAbs x`. -/
theorem sup'_adaptiveWeight_le_one_div_card_minAbs {N : ℕ} [NeZero N] {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (x : EuclideanSpace ℝ (Fin N)) :
    (Finset.univ.sup' Finset.univ_nonempty fun m ↦ adaptiveWeight lam mu x m) ≤
      1 / ((Finset.univ.filter fun k : Fin N ↦ |x k| = minAbs x).card : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := exists_eq_minAbs x
  exact Finset.sup'_le Finset.univ_nonempty _ fun m _ ↦
    (adaptiveWeight_le_of_eq_minAbs hlam hmu hn₀ m).trans
      (adaptiveWeight_le_one_div_card_minAbs lam mu hn₀)

/-- Zero-`mu` concentration of `adaptiveWeight`: for `N ≠ 0` and `0 < lam`, as `mu → 0` through
positive reals (`𝓝[>] 0`), `adaptiveWeight lam mu x n` converges to `1 / J` when `|x n| = minAbs x`
(where `J` is the multiplicity of `minAbs x`) and to `0` otherwise. -/
theorem tendsto_adaptiveWeight_mu_nhdsGT_zero {N : ℕ} [NeZero N] {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    Tendsto (fun mu ↦ adaptiveWeight lam mu x n) (𝓝[>] 0)
      (𝓝 (if |x n| = minAbs x then
        1 / ((Finset.univ.filter fun k : Fin N ↦ |x k| = minAbs x).card : ℝ) else 0)) := by
  set H : Fin N → ℝ := fun k ↦ smoothAbs lam (x k)
  obtain ⟨n₀, hn₀⟩ := exists_eq_minAbs x
  have hinf : Finset.univ.inf' Finset.univ_nonempty H = smoothAbs lam (minAbs x) := by
    refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty H fun k _ ↦ ?_)
    · calc Finset.univ.inf' Finset.univ_nonempty H ≤ H n₀ := Finset.inf'_le H (Finset.mem_univ n₀)
        _ = smoothAbs lam |x n₀| := (smoothAbs_abs lam (x n₀)).symm
        _ = smoothAbs lam (minAbs x) := by rw [hn₀]
    · rw [smoothAbs_le_smoothAbs_iff hlam, abs_of_nonneg (minAbs_nonneg x)]
      exact minAbs_le_abs x k
  have hiff (k : Fin N) : H k = Finset.univ.inf' Finset.univ_nonempty H ↔ |x k| = minAbs x := by
    rw [hinf, le_antisymm_iff, smoothAbs_le_smoothAbs_iff hlam, smoothAbs_le_smoothAbs_iff hlam,
      abs_of_nonneg (minAbs_nonneg x), ← le_antisymm_iff]
  have hrew (mu : ℝ) :
      adaptiveWeight lam mu x n = Finset.univ.softmax (fun k ↦ -(mu⁻¹ * H k)) n := by
    rw [adaptiveWeight_eq_softmax_smoothAbs hlam x n]; congr 1; ext k; ring
  simp_rw [hrew]
  by_cases hn : |x n| = minAbs x
  · simp only [hn, ↓reduceIte, one_div]
    have hset : {k ∈ ((Finset.univ : Finset (Fin N)) : Set (Fin N)) |
        H k = Finset.univ.inf' Finset.univ_nonempty H} =
        ((Finset.univ.filter fun k : Fin N ↦ |x k| = minAbs x) : Set (Fin N)) := by
      ext k
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_univ, true_and, Finset.mem_filter,
        hiff]
    rw [← Set.ncard_coe_finset, ← hset]
    exact (Finset.tendsto_softmax_neg_mul_atTop_of_eq_inf' Finset.univ_nonempty H
      ((hiff n).mpr hn)).comp tendsto_inv_nhdsGT_zero
  · simp only [hn, ↓reduceIte]
    have hlt : Finset.univ.inf' Finset.univ_nonempty H < H n :=
      lt_of_le_of_ne (Finset.inf'_le H (Finset.mem_univ n)) fun heq ↦ hn ((hiff n).mp heq.symm)
    exact (Finset.tendsto_softmax_neg_mul_atTop_of_gt Finset.univ_nonempty H hlt).comp
      tendsto_inv_nhdsGT_zero

end AdaptiveWeightProperties

end Papers.arxiv_2509_19886
