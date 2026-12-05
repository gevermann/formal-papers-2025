module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nurgül Gökgöz, "Generalized Chebyshev
   Acceleration on the unit disc", arXiv:2512.18848 (v1), https://arxiv.org/abs/2512.18848v1.
   Original paper copyright (c) 2025 Nurgül Gökgöz, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.SteinerDeltoid
public import Papers.arxiv_2512_18848.StationaryIteration

import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# Generalized $A_2$ Chebyshev Acceleration

Formalization of Section 2.2 of Nurgül Gökgöz, *Generalized Chebyshev Acceleration on the unit
disc* (`arXiv:2512.18848v1`, `chebydisc.tex`):

1. **Scalar $A_2$ semi-iterative error function and denominator non-vanishing**: for any complex
   scale $\lambda_1$ with $0 < \|\lambda_1\| < 1$, we have $1 / \lambda_1 \notin \Delta$,
   $f_m(1 / \lambda_1) \ne 0$ for every $m \in \mathbb{N}$, and $\|f_m(1 / \lambda_1)\| \to \infty$.
   The normalized scalar residual function $p_m(\mu) = f_m(\mu / \lambda_1) / f_m(1 / \lambda_1)$
   satisfies $p_0(\mu) = 1$, $p_1(\mu) = \mu$, $p_m(1) = 1$, and the three-term recurrence.
2. **Bivariate matrix $A_2$ operator polynomial**: the matrix recursion $F_m(X, Y)$ with
   diagonalization and similarity equivariance, and the normalized bivariate operator polynomial
   $P_m(M, \widetilde{M}; \lambda_1) = f_m(1 / \lambda_1)^{-1}
   F_m(\lambda_1^{-1} M, \bar{\lambda}_1^{-1} \widetilde{M})$.
3. **Generalized $A_2$ Chebyshev semi-iterative method**: step weights summing to
   $1$ (`Papers.arxiv_2512_18848.a2Weight_sum_eq_one`), the general three-term vector iteration
   `Papers.arxiv_2512_18848.a2ChebyshevIter`, both the simplified initialization
   `Papers.arxiv_2512_18848.a2ChebyshevSimpleIter` ($\mathbf{y}^{(0)} = \mathbf{x}^{(0)},
   \mathbf{y}^{(1)} = \mathbf{x}^{(1)}, \mathbf{y}^{(2)} = \mathbf{x}^{(2)}$) and the
   $f_2$-weighted exact initialization `Papers.arxiv_2512_18848.a2ChebyshevExactIter` restoring
   the operator error identity
   $\mathbf{x} - \mathbf{y}^{(m)} = P_m(M, \widetilde{M}; \lambda_1)(\mathbf{x} - \mathbf{x}^{(0)})$
   for all $m \in \mathbb{N}$, and the global deltoid convergence theorem proving
   $\mathbf{y}^{(m)} \to \mathbf{x}$ for every initial triple whenever
   `Papers.arxiv_2512_18848.IsConjugateEigenPartner M Mtilde` and $\mu / \lambda_1 \in \Delta$ for
   all $\mu \in \sigma(M)$, including the normal-matrix specialization $\widetilde{M} = M^*$.
4. **Verified discrepancy witnesses**: explicit Lean counterexamples documenting the non-real
   $\mathbb{C}^2$ conjugation discrepancy in , the step-$2$ error-identity
   discrepancy under simplified initialization $\mathbf{y}^{(2)} = \mathbf{x}^{(2)}$, and the
   conjugate-spectrum distinction $\sigma(M^*) \ne \sigma(M)$ for non-self-conjugate normal
   matrices.

## Main declarations

- `Papers.arxiv_2512_18848.one_div_notMem_steinerDeltoid`,
  `Papers.arxiv_2512_18848.chebyshevA2_one_div_ne_zero`,
  `Papers.arxiv_2512_18848.tendsto_norm_chebyshevA2_one_div_atTop`.
- `Papers.arxiv_2512_18848.a2SemiScalar`,
  `Papers.arxiv_2512_18848.a2SemiScalar_zero`,
  `Papers.arxiv_2512_18848.a2SemiScalar_one_left`,
  `Papers.arxiv_2512_18848.a2SemiScalar_apply_one`,
  `Papers.arxiv_2512_18848.a2SemiScalar_key_recursion`.
- `Papers.arxiv_2512_18848.a2Weight1`,
  `Papers.arxiv_2512_18848.a2Weight2`,
  `Papers.arxiv_2512_18848.a2Weight3`,
  `Papers.arxiv_2512_18848.a2Weight_sum_eq_one`.
- `Papers.arxiv_2512_18848.chebyshevA2MatrixBivar`,
  `Papers.arxiv_2512_18848.chebyshevA2MatrixBivar_diagonal`,
  `Papers.arxiv_2512_18848.chebyshevA2MatrixBivar_conj`,
  `Papers.arxiv_2512_18848.a2SemiMatrixPoly`,
  `Papers.arxiv_2512_18848.a2SemiMatrixPoly_zero`,
  `Papers.arxiv_2512_18848.a2SemiMatrixPoly_one`,
  `Papers.arxiv_2512_18848.a2SemiMatrixPoly_eq_conj_diagonal`.
- `Papers.arxiv_2512_18848.a2ChebyshevIter`,
  `Papers.arxiv_2512_18848.a2ChebyshevSimpleIter`,
  `Papers.arxiv_2512_18848.a2ChebyshevInitTwo`,
  `Papers.arxiv_2512_18848.a2ChebyshevExactIter`,
  `Papers.arxiv_2512_18848.a2ChebyshevIter_fixed`,
  `Papers.arxiv_2512_18848.chebyshevA2_smul_sub_a2ChebyshevIter_add_three`,
  `Papers.arxiv_2512_18848.sub_a2ChebyshevExactIter_eq_a2SemiMatrixPoly_mulVec`.
- `Papers.arxiv_2512_18848.tendsto_a2ChebyshevIter_of_mem_steinerDeltoid`,
  `Papers.arxiv_2512_18848.tendsto_a2ChebyshevSimpleIter_of_mem_steinerDeltoid`,
  `Papers.arxiv_2512_18848.tendsto_a2ChebyshevExactIter_of_mem_steinerDeltoid`,
  `Papers.arxiv_2512_18848.tendsto_a2ChebyshevSimpleIter_conjTranspose_of_isStarNormal`.
- `Papers.arxiv_2512_18848.exists_a2Cosine_conj_ne_doubling`,
  `Papers.arxiv_2512_18848.exists_a2ChebyshevSimpleIter_two_sub_ne_a2SemiMatrixPoly`,
  `Papers.arxiv_2512_18848.exists_isStarNormal_spectrum_conjTranspose_ne`.

## Source correspondence

- `chebydisc.tex` (`arXiv:2512.18848v1`):
  - Section 2.2 (, , , lines 133–166):
    `Papers.arxiv_2512_18848.exists_a2Cosine_conj_ne_doubling`.
  - Section 2.2 (, lines 167–178):
    `Papers.arxiv_2512_18848.one_div_notMem_steinerDeltoid`,
    `Papers.arxiv_2512_18848.chebyshevA2_one_div_ne_zero`,
    `Papers.arxiv_2512_18848.tendsto_norm_chebyshevA2_one_div_atTop`,
    `Papers.arxiv_2512_18848.a2SemiScalar`,
    `Papers.arxiv_2512_18848.a2SemiScalar_one_left`,
    `Papers.arxiv_2512_18848.a2SemiScalar_apply_one`,
    `Papers.arxiv_2512_18848.a2SemiScalar_key_recursion`.
  - Section 2.2 (, , lines 179–191):
    `Papers.arxiv_2512_18848.chebyshevA2MatrixBivar`,
    `Papers.arxiv_2512_18848.a2SemiMatrixPoly`,
    `Papers.arxiv_2512_18848.a2Weight1`,
    `Papers.arxiv_2512_18848.a2Weight2`,
    `Papers.arxiv_2512_18848.a2Weight3`,
    `Papers.arxiv_2512_18848.a2Weight_sum_eq_one`,
    `Papers.arxiv_2512_18848.a2ChebyshevIter`,
    `Papers.arxiv_2512_18848.a2ChebyshevSimpleIter`,
    `Papers.arxiv_2512_18848.a2ChebyshevInitTwo`,
    `Papers.arxiv_2512_18848.a2ChebyshevExactIter`,
    `Papers.arxiv_2512_18848.a2ChebyshevIter_fixed`,
    `Papers.arxiv_2512_18848.chebyshevA2_smul_sub_a2ChebyshevIter_add_three`,
    `Papers.arxiv_2512_18848.sub_a2ChebyshevExactIter_eq_a2SemiMatrixPoly_mulVec`,
    `Papers.arxiv_2512_18848.tendsto_a2ChebyshevIter_of_mem_steinerDeltoid`,
    `Papers.arxiv_2512_18848.tendsto_a2ChebyshevSimpleIter_of_mem_steinerDeltoid`,
    `Papers.arxiv_2512_18848.tendsto_a2ChebyshevExactIter_of_mem_steinerDeltoid`,
    `Papers.arxiv_2512_18848.tendsto_a2ChebyshevSimpleIter_conjTranspose_of_isStarNormal`,
    `Papers.arxiv_2512_18848.exists_a2ChebyshevSimpleIter_two_sub_ne_a2SemiMatrixPoly`,
    `Papers.arxiv_2512_18848.exists_isStarNormal_spectrum_conjTranspose_ne`.

## Formalization Notes

- Formalization notes on `arXiv:2512.18848v1`:
  - In Section 2.2 (lines 138–148), the identity
    $f_m(\varphi_1(\theta), \overline{\varphi_1(\theta)}) = \varphi_1(m\theta)$ holds for
    $\theta \in \mathbb{R}^2$ (and for $\theta \in \mathbb{C}^2$ when the second argument is
    $\varphi_1(-\theta)$), whereas $\overline{\varphi_1(\theta)}$ fails
    the doubling law at non-real $\theta \in \mathbb{C}^2$
    (`Papers.arxiv_2512_18848.exists_a2Cosine_conj_ne_doubling`).
  - In Section 2.2 (lines 181–189), choosing $\mathbf{y}^{(2)} = \mathbf{x}^{(2)}$ does not
    satisfy  at step $m = 2$
    (`Papers.arxiv_2512_18848.exists_a2ChebyshevSimpleIter_two_sub_ne_a2SemiMatrixPoly`);
     holds for all $m \in \mathbb{N}$ under the $f_2$-weighted initialization
    `Papers.arxiv_2512_18848.a2ChebyshevInitTwo`
    (`Papers.arxiv_2512_18848.sub_a2ChebyshevExactIter_eq_a2SemiMatrixPoly_mulVec`), while
    convergence still holds for all initial triples
    (`Papers.arxiv_2512_18848.tendsto_a2ChebyshevIter_of_mem_steinerDeltoid`).
  - In Section 2.2 (line 179) and Section 4.2 (line 394), $\widetilde{M} = M^*$ has spectrum
    $\overline{\sigma(M)}$, which can differ from $\sigma(M)$ even for normal matrices with
    $\rho(M) < 1$ (`Papers.arxiv_2512_18848.exists_isStarNormal_spectrum_conjTranspose_ne`).
-/

public section

namespace Papers.arxiv_2512_18848

open Filter Matrix Complex
open scoped NNReal ENNReal Topology

private lemma nat_ind3_helper (P : ℕ → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (hstep : ∀ m, P m → P (m + 1) → P (m + 2) → P (m + 3)) (m : ℕ) : P m := by
  suffices hall : ∀ n, P n ∧ P (n + 1) ∧ P (n + 2) from (hall m).1
  intro n
  induction n with
  | zero => exact ⟨h0, h1, h2⟩
  | succ k ih => exact ⟨ih.2.1, ih.2.2, hstep k ih.1 ih.2.1 ih.2.2⟩

/-! ### Scalar $A_2$ semi-iterative residual function and denominator non-vanishing -/

/-- If $0 < \|\lambda_1\| < 1$, then $1 / \lambda_1$ lies strictly outside the Steiner deltoid
`Complex.steinerDeltoid`. -/
theorem one_div_notMem_steinerDeltoid {lam₁ : ℂ} (h0 : 0 < ‖lam₁‖) (h1 : ‖lam₁‖ < 1) :
    1 / lam₁ ∉ steinerDeltoid := by
  intro hmem
  have hle := norm_le_one_of_mem_steinerDeltoid hmem
  rw [norm_div, norm_one] at hle
  have hgt : 1 < 1 / ‖lam₁‖ := (one_lt_div h0).mpr h1
  linarith

/-- If $0 < \|\lambda_1\| < 1$, then $f_m(1 / \lambda_1) \ne 0$ for every $m \in \mathbb{N}$. -/
theorem chebyshevA2_one_div_ne_zero {lam₁ : ℂ} (h0 : 0 < ‖lam₁‖) (h1 : ‖lam₁‖ < 1) (m : ℕ) :
    chebyshevA2 m (1 / lam₁) ≠ 0 :=
  chebyshevA2_ne_zero_of_notMem_steinerDeltoid (one_div_notMem_steinerDeltoid h0 h1) m

/-- If $0 < \|\lambda_1\| < 1$, then $\|f_m(1 / \lambda_1)\| \to \infty$ as $m \to \infty$. -/
theorem tendsto_norm_chebyshevA2_one_div_atTop {lam₁ : ℂ} (h0 : 0 < ‖lam₁‖) (h1 : ‖lam₁‖ < 1) :
    Tendsto (fun m : ℕ ↦ ‖chebyshevA2 m (1 / lam₁)‖) atTop atTop :=
  tendsto_norm_chebyshevA2_atTop_of_notMem_steinerDeltoid (one_div_notMem_steinerDeltoid h0 h1)

/-- Normalized scalar $A_2$ semi-iterative residual function
$p_m(\mu) = f_m(\mu / \lambda_1) / f_m(1 / \lambda_1)$. -/
noncomputable def a2SemiScalar (lam₁ : ℂ) (m : ℕ) (μ : ℂ) : ℂ :=
  chebyshevA2 m (μ / lam₁) / chebyshevA2 m (1 / lam₁)

/-- Definitional formula for `Papers.arxiv_2512_18848.a2SemiScalar`. -/
theorem a2SemiScalar_def (lam₁ : ℂ) (m : ℕ) (μ : ℂ) :
    a2SemiScalar lam₁ m μ = chebyshevA2 m (μ / lam₁) / chebyshevA2 m (1 / lam₁) := by
  rfl

@[simp, grind =]
theorem a2SemiScalar_zero (lam₁ μ : ℂ) : a2SemiScalar lam₁ 0 μ = 1 := by
  simp [a2SemiScalar_def]

/-- For $0 < \|\lambda_1\| < 1$, the degree-$1$ semi-iterative scalar function is
$p_1(\mu) = \mu$. -/
theorem a2SemiScalar_one_left {lam₁ : ℂ} (h0 : 0 < ‖lam₁‖) (h1 : ‖lam₁‖ < 1) (μ : ℂ) :
    a2SemiScalar lam₁ 1 μ = μ := by
  have hlam : lam₁ ≠ 0 := norm_pos_iff.mp h0
  have hne : chebyshevA2 1 (1 / lam₁) ≠ 0 := chebyshevA2_one_div_ne_zero h0 h1 1
  rw [a2SemiScalar_def, chebyshevA2_one_left, chebyshevA2_one_left]
  rw [chebyshevA2_one_left] at hne
  field_simp [hlam, hne]

/-- Consistency condition for `Papers.arxiv_2512_18848.a2SemiScalar`: when
$0 < \|\lambda_1\| < 1$, $p_m(1) = 1$ for every $m \in \mathbb{N}$. -/
theorem a2SemiScalar_apply_one {lam₁ : ℂ} (h0 : 0 < ‖lam₁‖) (h1 : ‖lam₁‖ < 1) (m : ℕ) :
    a2SemiScalar lam₁ m 1 = 1 := by
  rw [a2SemiScalar_def, div_self (chebyshevA2_one_div_ne_zero h0 h1 m)]

/-- Three-term scalar recurrence for `Papers.arxiv_2512_18848.a2SemiScalar`: for
$0 < \|\lambda_1\| < 1$,
$$f_{m+3}(1/\lambda_1) p_{m+3}(\mu) =
  3 \frac{\mu}{\lambda_1} f_{m+2}(1/\lambda_1) p_{m+2}(\mu) -
  3 \frac{\bar{\mu}}{\bar{\lambda}_1} f_{m+1}(1/\lambda_1) p_{m+1}(\mu) +
  f_m(1/\lambda_1) p_m(\mu).$$ -/
theorem a2SemiScalar_key_recursion {lam₁ : ℂ} (h0 : 0 < ‖lam₁‖) (h1 : ‖lam₁‖ < 1)
    (m : ℕ) (μ : ℂ) :
    chebyshevA2 (m + 3) (1 / lam₁) * a2SemiScalar lam₁ (m + 3) μ =
      3 * (μ / lam₁) * chebyshevA2 (m + 2) (1 / lam₁) * a2SemiScalar lam₁ (m + 2) μ -
        3 * (star μ / star lam₁) * chebyshevA2 (m + 1) (1 / lam₁) * a2SemiScalar lam₁ (m + 1) μ +
        chebyshevA2 m (1 / lam₁) * a2SemiScalar lam₁ m μ := by
  have hc : ∀ k : ℕ, chebyshevA2 k (1 / lam₁) * a2SemiScalar lam₁ k μ = chebyshevA2 k (μ / lam₁) :=
    fun k ↦ by
      rw [a2SemiScalar_def, mul_div_cancel₀ _ (chebyshevA2_one_div_ne_zero h0 h1 k)]
  rw [hc (m + 3), mul_assoc (3 * (μ / lam₁)), hc (m + 2),
    mul_assoc (3 * (star μ / star lam₁)), hc (m + 1), hc m, ← star_div₀, ← chebyshevA2_add_three]

/-! ### Step weights for the generalized $A_2$ semi-iterative method -/

/-- First scalar step weight $\frac{3 f_{m-1}(1/\lambda_1)}{\lambda_1 f_m(1/\lambda_1)}$ of the
generalized $A_2$ Chebyshev semi-iterative method. -/
noncomputable def a2Weight1 (lam₁ : ℂ) (m : ℕ) : ℂ :=
  3 * chebyshevA2 (m - 1) (1 / lam₁) / (lam₁ * chebyshevA2 m (1 / lam₁))

/-- Definitional formula for `Papers.arxiv_2512_18848.a2Weight1`. -/
theorem a2Weight1_def (lam₁ : ℂ) (m : ℕ) :
    a2Weight1 lam₁ m = 3 * chebyshevA2 (m - 1) (1 / lam₁) / (lam₁ * chebyshevA2 m (1 / lam₁)) := by
  rfl

/-- Second scalar step weight $\frac{3 f_{m-2}(1/\lambda_1)}{\bar{\lambda}_1 f_m(1/\lambda_1)}$
of the generalized $A_2$ Chebyshev semi-iterative method. -/
noncomputable def a2Weight2 (lam₁ : ℂ) (m : ℕ) : ℂ :=
  3 * chebyshevA2 (m - 2) (1 / lam₁) / (star lam₁ * chebyshevA2 m (1 / lam₁))

/-- Definitional formula for `Papers.arxiv_2512_18848.a2Weight2`. -/
theorem a2Weight2_def (lam₁ : ℂ) (m : ℕ) :
    a2Weight2 lam₁ m =
      3 * chebyshevA2 (m - 2) (1 / lam₁) / (star lam₁ * chebyshevA2 m (1 / lam₁)) := by
  rfl

/-- Third scalar step weight $\frac{f_{m-3}(1/\lambda_1)}{f_m(1/\lambda_1)}$ of the generalized
$A_2$ Chebyshev semi-iterative method. -/
noncomputable def a2Weight3 (lam₁ : ℂ) (m : ℕ) : ℂ :=
  chebyshevA2 (m - 3) (1 / lam₁) / chebyshevA2 m (1 / lam₁)

/-- Definitional formula for `Papers.arxiv_2512_18848.a2Weight3`. -/
theorem a2Weight3_def (lam₁ : ℂ) (m : ℕ) :
    a2Weight3 lam₁ m = chebyshevA2 (m - 3) (1 / lam₁) / chebyshevA2 m (1 / lam₁) := by
  rfl

/-- Consistency identity for the generalized $A_2$ step weights: when $0 < \|\lambda_1\| < 1$ and
$m \ge 3$, the alternating sum of the three weights equals $1$. -/
theorem a2Weight_sum_eq_one {lam₁ : ℂ} (h0 : 0 < ‖lam₁‖) (h1 : ‖lam₁‖ < 1) {m : ℕ}
    (hm : 3 ≤ m) :
    a2Weight1 lam₁ m - a2Weight2 lam₁ m + a2Weight3 lam₁ m = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hfk : chebyshevA2 (k + 3) (1 / lam₁) ≠ 0 := chebyshevA2_one_div_ne_zero h0 h1 (k + 3)
  have hrec := chebyshevA2_add_three k (1 / lam₁)
  have hstar : star (1 / lam₁) = 1 / star lam₁ := by rw [one_div, star_inv₀, one_div]
  rw [hstar] at hrec
  have h1 : a2Weight1 lam₁ (k + 3) =
      3 * (1 / lam₁) * chebyshevA2 (k + 2) (1 / lam₁) / chebyshevA2 (k + 3) (1 / lam₁) := by
    rw [a2Weight1_def, show k + 3 - 1 = k + 2 by omega]
    ring
  have h2 : a2Weight2 lam₁ (k + 3) =
      3 * (1 / star lam₁) * chebyshevA2 (k + 1) (1 / lam₁) / chebyshevA2 (k + 3) (1 / lam₁) := by
    rw [a2Weight2_def, show k + 3 - 2 = k + 1 by omega]
    ring
  have h3 : a2Weight3 lam₁ (k + 3) =
      chebyshevA2 k (1 / lam₁) / chebyshevA2 (k + 3) (1 / lam₁) := by
    rw [a2Weight3_def, Nat.add_sub_cancel]
  rw [h1, h2, h3, ← sub_div, ← add_div, ← hrec, div_self hfk]

/-- On $\mathbb{C}^2 \setminus \mathbb{R}^2$, substituting the complex conjugate
$\overline{\varphi_1(\theta)}$ (rather than the dual Weyl invariant $\varphi_1(-\theta)$) into the
second variable of $F_2$ does not in general reproduce the doubling value $\varphi_1(2\theta)$. -/
theorem exists_a2Cosine_conj_ne_doubling :
    ∃ θ : ℂ × ℂ,
      chebyshevA2Bivar 2 (a2Cosine θ) (star (a2Cosine θ)) ≠ a2Cosine (2 * θ.1, 2 * θ.2) := by
  let θ : ℂ × ℂ := (-I / (2 * Real.pi), I / (2 * Real.pi))
  refine ⟨θ, ?_⟩
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have ha1 : 2 * Real.pi * I * θ.1 = 1 := by
    dsimp [θ]; field_simp [hpi]; simp [I_sq]
  have ha2 : -2 * Real.pi * I * θ.2 = 1 := by
    dsimp [θ]; field_simp [hpi]; simp [I_sq]
  have ha3 : 2 * Real.pi * I * (θ.2 - θ.1) = -2 := by
    dsimp [θ]; field_simp [hpi]; rw [show I ^ 2 = -1 from I_sq]; ring
  have hb1 : 2 * Real.pi * I * (2 * θ.1) = 2 := by
    calc
      2 * Real.pi * I * (2 * θ.1) = 2 * (2 * Real.pi * I * θ.1) := by ring
      _ = 2 := by rw [ha1, mul_one]
  have hb2 : -2 * Real.pi * I * (2 * θ.2) = 2 := by
    calc
      -2 * Real.pi * I * (2 * θ.2) = 2 * (-2 * Real.pi * I * θ.2) := by ring
      _ = 2 := by rw [ha2, mul_one]
  have hb3 : 2 * Real.pi * I * (2 * θ.2 - 2 * θ.1) = -4 := by
    calc
      2 * Real.pi * I * (2 * θ.2 - 2 * θ.1) = 2 * (2 * Real.pi * I * (θ.2 - θ.1)) := by ring
      _ = -4 := by rw [ha3]; ring
  set t : ℝ := Real.exp 1
  have ht1 : 1 < t := Real.one_lt_exp_iff.mpr one_pos
  have ht0 : t ≠ 0 := (zero_lt_one.trans ht1).ne'
  have hexp1 : exp (1 : ℂ) = (t : ℂ) := by
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, ← ofReal_exp]
  have hexp2 : exp (2 : ℂ) = ((t ^ 2 : ℝ) : ℂ) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← ofReal_exp, show (2 : ℝ) = 1 + 1 by norm_num,
      Real.exp_add, sq]
  have hexpm2 : exp (-2 : ℂ) = ((t⁻¹ ^ 2 : ℝ) : ℂ) := by
    rw [show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num, ← ofReal_exp,
      show (-2 : ℝ) = -(((2 : ℕ) : ℝ) * 1) by norm_num, Real.exp_neg, Real.exp_nat_mul]
    simp [t, inv_pow]
  have hexpm4 : exp (-4 : ℂ) = ((t⁻¹ ^ 4 : ℝ) : ℂ) := by
    rw [show (-4 : ℂ) = ((-4 : ℝ) : ℂ) by norm_num, ← ofReal_exp,
      show (-4 : ℝ) = -(((4 : ℕ) : ℝ) * 1) by norm_num, Real.exp_neg, Real.exp_nat_mul]
    simp [t, inv_pow]
  have hcos1 : a2Cosine θ = (((2 * t + t⁻¹ ^ 2) / 3 : ℝ) : ℂ) := by
    rw [a2Cosine_def, ha1, ha2, ha3, hexp1, hexpm2]
    push_cast
    ring
  have hcos2 : a2Cosine (2 * θ.1, 2 * θ.2) = (((2 * t ^ 2 + t⁻¹ ^ 4) / 3 : ℝ) : ℂ) := by
    rw [a2Cosine_def, hb1, hb2, hb3, hexp2, hexpm4]
    push_cast
    ring
  have hstar : star (a2Cosine θ) = a2Cosine θ := by
    rw [hcos1, Complex.star_def, conj_ofReal]
  rw [chebyshevA2Bivar_two, hstar, hcos1, hcos2]
  intro heq
  have hre : 3 * ((2 * t + t⁻¹ ^ 2) / 3) ^ 2 - 2 * ((2 * t + t⁻¹ ^ 2) / 3) =
      (2 * t ^ 2 + t⁻¹ ^ 4) / 3 := by
    apply ofReal_injective
    exact_mod_cast heq
  have hdiff_pos : 0 < 2 * (t ^ 2 - 1) * (t - 1) ^ 2 / (3 * t ^ 2) := by
    have h1 : 0 < t - 1 := sub_pos.mpr ht1
    have h2 : 0 < t ^ 2 - 1 := by nlinarith
    positivity
  have hdiff_eq :
      3 * ((2 * t + t⁻¹ ^ 2) / 3) ^ 2 - 2 * ((2 * t + t⁻¹ ^ 2) / 3) -
          (2 * t ^ 2 + t⁻¹ ^ 4) / 3 =
        2 * (t ^ 2 - 1) * (t - 1) ^ 2 / (3 * t ^ 2) := by
    field_simp [ht0]
    ring
  linarith

/-! ### Bivariate matrix $A_2$ Chebyshev operator polynomial -/

section BivarMatrixPoly

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Bivariate matrix $A_2$ Chebyshev recursion $F_m(X, Y)$ defined by $F_0 = I$, $F_1 = X$,
$F_2 = 3X^2 - 2Y$, and $F_{m+3}(X, Y) = 3X F_{m+2}(X, Y) - 3Y F_{m+1}(X, Y) + F_m(X, Y)$. -/
def chebyshevA2MatrixBivar : ℕ → Matrix n n ℂ → Matrix n n ℂ → Matrix n n ℂ
  | 0, _, _ => 1
  | 1, X, _ => X
  | 2, X, Y => (3 : ℂ) • X ^ 2 - (2 : ℂ) • Y
  | m + 3, X, Y =>
      (3 : ℂ) • (X * chebyshevA2MatrixBivar (m + 2) X Y) -
        (3 : ℂ) • (Y * chebyshevA2MatrixBivar (m + 1) X Y) +
        chebyshevA2MatrixBivar m X Y

@[simp, grind =]
theorem chebyshevA2MatrixBivar_zero (X Y : Matrix n n ℂ) :
    chebyshevA2MatrixBivar 0 X Y = 1 := by
  rfl

@[simp, grind =]
theorem chebyshevA2MatrixBivar_one (X Y : Matrix n n ℂ) :
    chebyshevA2MatrixBivar 1 X Y = X := by
  rfl

@[simp, grind =]
theorem chebyshevA2MatrixBivar_two (X Y : Matrix n n ℂ) :
    chebyshevA2MatrixBivar 2 X Y = (3 : ℂ) • X ^ 2 - (2 : ℂ) • Y := by
  rfl

/-- Explicit degree-three expansion of `Papers.arxiv_2512_18848.chebyshevA2MatrixBivar`. -/
theorem chebyshevA2MatrixBivar_three (X Y : Matrix n n ℂ) :
    chebyshevA2MatrixBivar 3 X Y =
      (9 : ℂ) • X ^ 3 - (6 : ℂ) • (X * Y) - (3 : ℂ) • (Y * X) + 1 := by
  change (3 : ℂ) • (X * ((3 : ℂ) • X ^ 2 - (2 : ℂ) • Y)) - (3 : ℂ) • (Y * X) + 1 = _
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, smul_sub, smul_smul, smul_smul,
    ← pow_succ']
  norm_num

@[simp, grind =]
theorem chebyshevA2MatrixBivar_add_three (m : ℕ) (X Y : Matrix n n ℂ) :
    chebyshevA2MatrixBivar (m + 3) X Y =
      (3 : ℂ) • (X * chebyshevA2MatrixBivar (m + 2) X Y) -
        (3 : ℂ) • (Y * chebyshevA2MatrixBivar (m + 1) X Y) +
        chebyshevA2MatrixBivar m X Y := by
  rfl

/-- Evaluating `Papers.arxiv_2512_18848.chebyshevA2MatrixBivar` on diagonal matrices acts
entrywise via `Complex.chebyshevA2Bivar`. -/
theorem chebyshevA2MatrixBivar_diagonal (m : ℕ) (d₁ d₂ : n → ℂ) :
    chebyshevA2MatrixBivar m (diagonal d₁) (diagonal d₂) =
      diagonal fun i ↦ Complex.chebyshevA2Bivar m (d₁ i) (d₂ i) := by
  refine nat_ind3_helper
    (fun k ↦ chebyshevA2MatrixBivar k (diagonal d₁) (diagonal d₂) =
      diagonal fun i ↦ Complex.chebyshevA2Bivar k (d₁ i) (d₂ i)) ?_ ?_ ?_
    (fun k hk0 hk1 hk2 ↦ ?_) m
  · simp [diagonal_one]
  · simp
  · simp only [chebyshevA2MatrixBivar_two, diagonal_pow, Complex.chebyshevA2Bivar_two]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  · rw [chebyshevA2MatrixBivar_add_three, hk2, hk1, hk0]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Complex.chebyshevA2Bivar_add_three, diagonal_mul_diagonal]
      ring
    · simp [diagonal_mul_diagonal, hij]

/-- Similarity equivariance of `Papers.arxiv_2512_18848.chebyshevA2MatrixBivar`: conjugating both
matrix arguments by an invertible matrix $P$ conjugates the output by $P$. -/
theorem chebyshevA2MatrixBivar_conj {P : Matrix n n ℂ} (hP : IsUnit P) (m : ℕ)
    (X Y : Matrix n n ℂ) :
    chebyshevA2MatrixBivar m (P * X * P⁻¹) (P * Y * P⁻¹) =
      P * chebyshevA2MatrixBivar m X Y * P⁻¹ := by
  have hdet : IsUnit P.det := P.isUnit_iff_isUnit_det.mp hP
  have hPP : P * P⁻¹ = 1 := mul_nonsing_inv P hdet
  have hPiP : P⁻¹ * P = 1 := nonsing_inv_mul P hdet
  refine nat_ind3_helper
    (fun k ↦ chebyshevA2MatrixBivar k (P * X * P⁻¹) (P * Y * P⁻¹) =
      P * chebyshevA2MatrixBivar k X Y * P⁻¹) ?_ ?_ ?_ (fun k hk0 hk1 hk2 ↦ ?_) m
  · simp [hPP]
  · simp
  · rw [chebyshevA2MatrixBivar_two, chebyshevA2MatrixBivar_two, sq, sq]
    calc
      (3 : ℂ) • ((P * X * P⁻¹) * (P * X * P⁻¹)) - (2 : ℂ) • (P * Y * P⁻¹)
        = (3 : ℂ) • (P * (X * (P⁻¹ * P) * X) * P⁻¹) - (2 : ℂ) • (P * Y * P⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = (3 : ℂ) • (P * (X * X) * P⁻¹) - (2 : ℂ) • (P * Y * P⁻¹) := by
            rw [hPiP, Matrix.mul_one]
      _ = P * ((3 : ℂ) • (X * X) - (2 : ℂ) • Y) * P⁻¹ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  · rw [chebyshevA2MatrixBivar_add_three, chebyshevA2MatrixBivar_add_three, hk2, hk1, hk0]
    have hmulX :
        (P * X * P⁻¹) * (P * chebyshevA2MatrixBivar (k + 2) X Y * P⁻¹) =
          P * (X * chebyshevA2MatrixBivar (k + 2) X Y) * P⁻¹ := by
      calc
        (P * X * P⁻¹) * (P * chebyshevA2MatrixBivar (k + 2) X Y * P⁻¹)
          = P * (X * (P⁻¹ * P) * chebyshevA2MatrixBivar (k + 2) X Y) * P⁻¹ := by
              simp only [Matrix.mul_assoc]
        _ = P * (X * chebyshevA2MatrixBivar (k + 2) X Y) * P⁻¹ := by
              rw [hPiP, Matrix.mul_one]
    have hmulY :
        (P * Y * P⁻¹) * (P * chebyshevA2MatrixBivar (k + 1) X Y * P⁻¹) =
          P * (Y * chebyshevA2MatrixBivar (k + 1) X Y) * P⁻¹ := by
      calc
        (P * Y * P⁻¹) * (P * chebyshevA2MatrixBivar (k + 1) X Y * P⁻¹)
          = P * (Y * (P⁻¹ * P) * chebyshevA2MatrixBivar (k + 1) X Y) * P⁻¹ := by
              simp only [Matrix.mul_assoc]
        _ = P * (Y * chebyshevA2MatrixBivar (k + 1) X Y) * P⁻¹ := by
              rw [hPiP, Matrix.mul_one]
    rw [hmulX, hmulY]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul]

/-- Normalized bivariate matrix $A_2$ semi-iterative operator polynomial
$P_m(M, \widetilde{M}; \lambda_1) = f_m(1 / \lambda_1)^{-1}
F_m(\lambda_1^{-1} M, \bar{\lambda}_1^{-1} \widetilde{M})$. -/
noncomputable def a2SemiMatrixPoly (M Mtilde : Matrix n n ℂ) (lam₁ : ℂ) (m : ℕ) :
    Matrix n n ℂ :=
  (Complex.chebyshevA2 m (1 / lam₁))⁻¹ •
    chebyshevA2MatrixBivar m (lam₁⁻¹ • M) ((star lam₁)⁻¹ • Mtilde)

/-- Definitional formula for `Papers.arxiv_2512_18848.a2SemiMatrixPoly`. -/
theorem a2SemiMatrixPoly_def (M Mtilde : Matrix n n ℂ) (lam₁ : ℂ) (m : ℕ) :
    a2SemiMatrixPoly M Mtilde lam₁ m =
      (Complex.chebyshevA2 m (1 / lam₁))⁻¹ •
        chebyshevA2MatrixBivar m (lam₁⁻¹ • M) ((star lam₁)⁻¹ • Mtilde) := by
  rfl

@[simp, grind =]
theorem a2SemiMatrixPoly_zero (M Mtilde : Matrix n n ℂ) (lam₁ : ℂ) :
    a2SemiMatrixPoly M Mtilde lam₁ 0 = 1 := by
  simp [a2SemiMatrixPoly_def]

/-- For $0 < \|\lambda_1\| < 1$, the degree-$1$ matrix semi-iterative polynomial reduces to $M$. -/
theorem a2SemiMatrixPoly_one {M Mtilde : Matrix n n ℂ} {lam₁ : ℂ} (h0 : 0 < ‖lam₁‖)
    (h1 : ‖lam₁‖ < 1) :
    a2SemiMatrixPoly M Mtilde lam₁ 1 = M := by
  have hlam : lam₁ ≠ 0 := norm_pos_iff.mp h0
  have hne : Complex.chebyshevA2 1 (1 / lam₁) ≠ 0 := chebyshevA2_one_div_ne_zero h0 h1 1
  rw [a2SemiMatrixPoly_def, Complex.chebyshevA2_one_left, chebyshevA2MatrixBivar_one, smul_smul]
  rw [Complex.chebyshevA2_one_left] at hne
  have hsc : (1 / lam₁)⁻¹ * lam₁⁻¹ = 1 := by field_simp [hlam]
  rw [hsc, one_smul]

/-- Simultaneous diagonalization formula for `Papers.arxiv_2512_18848.a2SemiMatrixPoly`: if $P$
is invertible with $P^{-1} M P = \mathrm{diag}(d)$ and $\widetilde{M} = P \mathrm{diag}(\bar{d})
P^{-1}$, then $P_m(M, \widetilde{M}; \lambda_1) = P \mathrm{diag}(p_m(d_i)) P^{-1}$. -/
theorem a2SemiMatrixPoly_eq_conj_diagonal {M Mtilde P : Matrix n n ℂ} (hP : IsUnit P)
    {d : n → ℂ} (hM : P⁻¹ * M * P = diagonal d)
    (hMtilde : Mtilde = P * diagonal (star d) * P⁻¹) (lam₁ : ℂ) (m : ℕ) :
    a2SemiMatrixPoly M Mtilde lam₁ m =
      P * diagonal (fun i ↦ a2SemiScalar lam₁ m (d i)) * P⁻¹ := by
  have hdet : IsUnit P.det := P.isUnit_iff_isUnit_det.mp hP
  have hMeq : M = P * diagonal d * P⁻¹ := by
    calc
      M = (P * P⁻¹) * M * (P * P⁻¹) := by
            rw [mul_nonsing_inv P hdet, Matrix.one_mul, Matrix.mul_one]
      _ = P * (P⁻¹ * M * P) * P⁻¹ := by simp only [Matrix.mul_assoc]
      _ = P * diagonal d * P⁻¹ := by rw [hM]
  have hX : lam₁⁻¹ • M = P * diagonal (fun i ↦ d i / lam₁) * P⁻¹ := by
    rw [hMeq, ← smul_mul_assoc, ← mul_smul_comm]
    congr 1; congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij, div_eq_inv_mul]
  have hY : (star lam₁)⁻¹ • Mtilde = P * diagonal (fun i ↦ star (d i / lam₁)) * P⁻¹ := by
    rw [hMtilde, ← smul_mul_assoc, ← mul_smul_comm]
    congr 1; congr 1
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [div_eq_inv_mul, star_mul, mul_comm]
    · simp [hij]
  rw [a2SemiMatrixPoly_def, hX, hY, chebyshevA2MatrixBivar_conj hP,
    chebyshevA2MatrixBivar_diagonal, ← smul_mul_assoc, ← mul_smul_comm]
  congr 1; congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.smul_apply, diagonal_apply_eq, diagonal_apply_eq, smul_eq_mul,
      a2SemiScalar_def, Complex.chebyshevA2_def, Complex.chebyshevA2_def]
    simp only [div_eq_inv_mul]
  · simp [hij]

end BivarMatrixPoly

/-! ### Generalized $A_2$ Chebyshev semi-iterative process and convergence -/

section GeneralizedChebyshevDef

variable {n : Type*} [Fintype n]

/-- General three-step generalized $A_2$ Chebyshev semi-iterative vector sequence starting from an
arbitrary initial triple `(y₀, y₁, y₂)`. -/
noncomputable def a2ChebyshevIter (M Mtilde : Matrix n n ℂ) (g gtilde : n → ℂ) (lam₁ : ℂ)
    (y₀ y₁ y₂ : n → ℂ) : ℕ → n → ℂ
  | 0 => y₀
  | 1 => y₁
  | 2 => y₂
  | m + 3 =>
      a2Weight1 lam₁ (m + 3) •
          (M *ᵥ a2ChebyshevIter M Mtilde g gtilde lam₁ y₀ y₁ y₂ (m + 2) + g) -
        a2Weight2 lam₁ (m + 3) •
          (Mtilde *ᵥ a2ChebyshevIter M Mtilde g gtilde lam₁ y₀ y₁ y₂ (m + 1) + gtilde) +
        a2Weight3 lam₁ (m + 3) •
          a2ChebyshevIter M Mtilde g gtilde lam₁ y₀ y₁ y₂ m

@[simp, grind =]
theorem a2ChebyshevIter_zero (M Mtilde : Matrix n n ℂ) (g gtilde : n → ℂ) (lam₁ : ℂ)
    (y₀ y₁ y₂ : n → ℂ) :
    a2ChebyshevIter M Mtilde g gtilde lam₁ y₀ y₁ y₂ 0 = y₀ := by
  rfl

@[simp, grind =]
theorem a2ChebyshevIter_one (M Mtilde : Matrix n n ℂ) (g gtilde : n → ℂ) (lam₁ : ℂ)
    (y₀ y₁ y₂ : n → ℂ) :
    a2ChebyshevIter M Mtilde g gtilde lam₁ y₀ y₁ y₂ 1 = y₁ := by
  rfl

@[simp, grind =]
theorem a2ChebyshevIter_two (M Mtilde : Matrix n n ℂ) (g gtilde : n → ℂ) (lam₁ : ℂ)
    (y₀ y₁ y₂ : n → ℂ) :
    a2ChebyshevIter M Mtilde g gtilde lam₁ y₀ y₁ y₂ 2 = y₂ := by
  rfl

@[simp, grind =]
theorem a2ChebyshevIter_add_three (M Mtilde : Matrix n n ℂ) (g gtilde : n → ℂ) (lam₁ : ℂ)
    (y₀ y₁ y₂ : n → ℂ) (m : ℕ) :
    a2ChebyshevIter M Mtilde g gtilde lam₁ y₀ y₁ y₂ (m + 3) =
      a2Weight1 lam₁ (m + 3) •
          (M *ᵥ a2ChebyshevIter M Mtilde g gtilde lam₁ y₀ y₁ y₂ (m + 2) + g) -
        a2Weight2 lam₁ (m + 3) •
          (Mtilde *ᵥ a2ChebyshevIter M Mtilde g gtilde lam₁ y₀ y₁ y₂ (m + 1) + gtilde) +
        a2Weight3 lam₁ (m + 3) •
          a2ChebyshevIter M Mtilde g gtilde lam₁ y₀ y₁ y₂ m := by
  rfl

/-- Simplified initialization of the generalized $A_2$ Chebyshev semi-iterative method with
$\mathbf{y}^{(0)} = \mathbf{x}^{(0)}$, $\mathbf{y}^{(1)} = \mathbf{x}^{(1)}$, and
$\mathbf{y}^{(2)} = \mathbf{x}^{(2)}$. -/
noncomputable def a2ChebyshevSimpleIter (M Mtilde : Matrix n n ℂ) (g gtilde : n → ℂ) (lam₁ : ℂ)
    (x₀ : n → ℂ) : ℕ → n → ℂ :=
  a2ChebyshevIter M Mtilde g gtilde lam₁ x₀ (stationaryIter M g x₀ 1) (stationaryIter M g x₀ 2)

/-- Definitional formula for `Papers.arxiv_2512_18848.a2ChebyshevSimpleIter`. -/
theorem a2ChebyshevSimpleIter_def (M Mtilde : Matrix n n ℂ) (g gtilde : n → ℂ) (lam₁ : ℂ)
    (x₀ : n → ℂ) :
    a2ChebyshevSimpleIter M Mtilde g gtilde lam₁ x₀ =
      a2ChebyshevIter M Mtilde g gtilde lam₁ x₀ (stationaryIter M g x₀ 1)
        (stationaryIter M g x₀ 2) := by
  rfl

@[simp, grind =]
theorem a2ChebyshevSimpleIter_zero (M Mtilde : Matrix n n ℂ) (g gtilde : n → ℂ) (lam₁ : ℂ)
    (x₀ : n → ℂ) :
    a2ChebyshevSimpleIter M Mtilde g gtilde lam₁ x₀ 0 = x₀ := by
  rfl

/-- First iterate of `Papers.arxiv_2512_18848.a2ChebyshevSimpleIter`. -/
theorem a2ChebyshevSimpleIter_one (M Mtilde : Matrix n n ℂ) (g gtilde : n → ℂ) (lam₁ : ℂ)
    (x₀ : n → ℂ) :
    a2ChebyshevSimpleIter M Mtilde g gtilde lam₁ x₀ 1 = stationaryIter M g x₀ 1 := by
  rfl

/-- Second iterate of `Papers.arxiv_2512_18848.a2ChebyshevSimpleIter`. -/
theorem a2ChebyshevSimpleIter_two (M Mtilde : Matrix n n ℂ) (g gtilde : n → ℂ) (lam₁ : ℂ)
    (x₀ : n → ℂ) :
    a2ChebyshevSimpleIter M Mtilde g gtilde lam₁ x₀ 2 = stationaryIter M g x₀ 2 := by
  rfl

/-- Three-term recurrence for `Papers.arxiv_2512_18848.a2ChebyshevSimpleIter`. -/
theorem a2ChebyshevSimpleIter_add_three (M Mtilde : Matrix n n ℂ) (g gtilde : n → ℂ) (lam₁ : ℂ)
    (x₀ : n → ℂ) (m : ℕ) :
    a2ChebyshevSimpleIter M Mtilde g gtilde lam₁ x₀ (m + 3) =
      a2Weight1 lam₁ (m + 3) •
          (M *ᵥ a2ChebyshevSimpleIter M Mtilde g gtilde lam₁ x₀ (m + 2) + g) -
        a2Weight2 lam₁ (m + 3) •
          (Mtilde *ᵥ a2ChebyshevSimpleIter M Mtilde g gtilde lam₁ x₀ (m + 1) + gtilde) +
        a2Weight3 lam₁ (m + 3) •
          a2ChebyshevSimpleIter M Mtilde g gtilde lam₁ x₀ m := by
  rfl

/-- Exact $f_2$-weighted step-$2$ initializer
$$\mathbf{y}^{(2)} = \frac{3}{\lambda_1^2 f_2(1/\lambda_1)} \mathbf{x}^{(2)} -
  \frac{2}{\bar{\lambda}_1 f_2(1/\lambda_1)} (\widetilde{M} \mathbf{x}^{(0)} +
  \widetilde{\mathbf{g}})$$
required to realize $\mathbf{x} - \mathbf{y}^{(2)} = P_2(M, \widetilde{M}; \lambda_1)
(\mathbf{x} - \mathbf{x}^{(0)})$. -/
noncomputable def a2ChebyshevInitTwo (Mtilde : Matrix n n ℂ) (gtilde : n → ℂ) (lam₁ : ℂ)
    (x₀ x₂ : n → ℂ) : n → ℂ :=
  (3 / (lam₁ ^ 2 * Complex.chebyshevA2 2 (1 / lam₁))) • x₂ -
    (2 / (star lam₁ * Complex.chebyshevA2 2 (1 / lam₁))) • (Mtilde *ᵥ x₀ + gtilde)

/-- Definitional formula for `Papers.arxiv_2512_18848.a2ChebyshevInitTwo`. -/
theorem a2ChebyshevInitTwo_def (Mtilde : Matrix n n ℂ) (gtilde : n → ℂ) (lam₁ : ℂ)
    (x₀ x₂ : n → ℂ) :
    a2ChebyshevInitTwo Mtilde gtilde lam₁ x₀ x₂ =
      (3 / (lam₁ ^ 2 * Complex.chebyshevA2 2 (1 / lam₁))) • x₂ -
        (2 / (star lam₁ * Complex.chebyshevA2 2 (1 / lam₁))) • (Mtilde *ᵥ x₀ + gtilde) := by
  rfl

/-- Exact generalized $A_2$ Chebyshev semi-iterative sequence using
`Papers.arxiv_2512_18848.a2ChebyshevInitTwo` at step $2$, matching the normalized $A_2$ operator
error at every step $m \in \mathbb{N}$. -/
noncomputable def a2ChebyshevExactIter (M Mtilde : Matrix n n ℂ) (g gtilde : n → ℂ) (lam₁ : ℂ)
    (x₀ : n → ℂ) : ℕ → n → ℂ :=
  a2ChebyshevIter M Mtilde g gtilde lam₁ x₀ (stationaryIter M g x₀ 1)
    (a2ChebyshevInitTwo Mtilde gtilde lam₁ x₀ (stationaryIter M g x₀ 2))

/-- Definitional formula for `Papers.arxiv_2512_18848.a2ChebyshevExactIter`. -/
theorem a2ChebyshevExactIter_def (M Mtilde : Matrix n n ℂ) (g gtilde : n → ℂ) (lam₁ : ℂ)
    (x₀ : n → ℂ) :
    a2ChebyshevExactIter M Mtilde g gtilde lam₁ x₀ =
      a2ChebyshevIter M Mtilde g gtilde lam₁ x₀ (stationaryIter M g x₀ 1)
        (a2ChebyshevInitTwo Mtilde gtilde lam₁ x₀ (stationaryIter M g x₀ 2)) := by
  rfl

@[simp, grind =]
theorem a2ChebyshevExactIter_zero (M Mtilde : Matrix n n ℂ) (g gtilde : n → ℂ) (lam₁ : ℂ)
    (x₀ : n → ℂ) :
    a2ChebyshevExactIter M Mtilde g gtilde lam₁ x₀ 0 = x₀ := by
  rfl

/-- First iterate of `Papers.arxiv_2512_18848.a2ChebyshevExactIter`. -/
theorem a2ChebyshevExactIter_one (M Mtilde : Matrix n n ℂ) (g gtilde : n → ℂ) (lam₁ : ℂ)
    (x₀ : n → ℂ) :
    a2ChebyshevExactIter M Mtilde g gtilde lam₁ x₀ 1 = stationaryIter M g x₀ 1 := by
  rfl

/-- Second iterate of `Papers.arxiv_2512_18848.a2ChebyshevExactIter`. -/
theorem a2ChebyshevExactIter_two (M Mtilde : Matrix n n ℂ) (g gtilde : n → ℂ) (lam₁ : ℂ)
    (x₀ : n → ℂ) :
    a2ChebyshevExactIter M Mtilde g gtilde lam₁ x₀ 2 =
      a2ChebyshevInitTwo Mtilde gtilde lam₁ x₀ (stationaryIter M g x₀ 2) := by
  rfl

/-- Three-term recurrence for `Papers.arxiv_2512_18848.a2ChebyshevExactIter`. -/
theorem a2ChebyshevExactIter_add_three (M Mtilde : Matrix n n ℂ) (g gtilde : n → ℂ) (lam₁ : ℂ)
    (x₀ : n → ℂ) (m : ℕ) :
    a2ChebyshevExactIter M Mtilde g gtilde lam₁ x₀ (m + 3) =
      a2Weight1 lam₁ (m + 3) •
          (M *ᵥ a2ChebyshevExactIter M Mtilde g gtilde lam₁ x₀ (m + 2) + g) -
        a2Weight2 lam₁ (m + 3) •
          (Mtilde *ᵥ a2ChebyshevExactIter M Mtilde g gtilde lam₁ x₀ (m + 1) + gtilde) +
        a2Weight3 lam₁ (m + 3) •
          a2ChebyshevExactIter M Mtilde g gtilde lam₁ x₀ m := by
  rfl

/-- Fixed-point preservation for `Papers.arxiv_2512_18848.a2ChebyshevIter`: if
$0 < \|\lambda_1\| < 1$, $\mathbf{x} = M\mathbf{x} + \mathbf{g}$, and $\mathbf{x} =
\widetilde{M}\mathbf{x} + \widetilde{\mathbf{g}}$, then starting from $(\mathbf{x}, \mathbf{x},
\mathbf{x})$ keeps the iterate constant at $\mathbf{x}$. -/
theorem a2ChebyshevIter_fixed {M Mtilde : Matrix n n ℂ} {g gtilde x : n → ℂ} {lam₁ : ℂ}
    (h0 : 0 < ‖lam₁‖) (h1 : ‖lam₁‖ < 1) (hx : x = M *ᵥ x + g)
    (hxtilde : x = Mtilde *ᵥ x + gtilde) (m : ℕ) :
    a2ChebyshevIter M Mtilde g gtilde lam₁ x x x m = x := by
  refine nat_ind3_helper
    (fun k ↦ a2ChebyshevIter M Mtilde g gtilde lam₁ x x x k = x)
    rfl rfl rfl (fun k hk0 hk1 hk2 ↦ ?_) m
  rw [a2ChebyshevIter_add_three, hk2, hk1, hk0, ← hx, ← hxtilde, ← sub_smul, ← add_smul,
    a2Weight_sum_eq_one h0 h1 (Nat.le_add_left 3 k), one_smul]

/-- Weighted error recurrence for `Papers.arxiv_2512_18848.a2ChebyshevIter`: for any initial
triple `(y₀, y₁, y₂)` and shared fixed point $\mathbf{x} = M\mathbf{x} + \mathbf{g} =
\widetilde{M}\mathbf{x} + \widetilde{\mathbf{g}}$, the weighted error vectors
$w_k \boldsymbol{\eta}^{(k)} = f_k(1/\lambda_1)(\mathbf{x} - \mathbf{y}^{(k)})$ satisfy
$$w_{m+3} \boldsymbol{\eta}^{(m+3)} =
  \frac{3}{\lambda_1} M (w_{m+2} \boldsymbol{\eta}^{(m+2)}) -
  \frac{3}{\bar{\lambda}_1} \widetilde{M} (w_{m+1} \boldsymbol{\eta}^{(m+1)}) +
  w_m \boldsymbol{\eta}^{(m)}.$$ -/
theorem chebyshevA2_smul_sub_a2ChebyshevIter_add_three {M Mtilde : Matrix n n ℂ}
    {g gtilde x : n → ℂ} {lam₁ : ℂ} (h0 : 0 < ‖lam₁‖) (h1 : ‖lam₁‖ < 1)
    (hx : x = M *ᵥ x + g) (hxtilde : x = Mtilde *ᵥ x + gtilde)
    (y₀ y₁ y₂ : n → ℂ) (m : ℕ) :
    Complex.chebyshevA2 (m + 3) (1 / lam₁) •
        (x - a2ChebyshevIter M Mtilde g gtilde lam₁ y₀ y₁ y₂ (m + 3)) =
      (3 / lam₁) • (M *ᵥ (Complex.chebyshevA2 (m + 2) (1 / lam₁) •
          (x - a2ChebyshevIter M Mtilde g gtilde lam₁ y₀ y₁ y₂ (m + 2)))) -
        (3 / star lam₁) • (Mtilde *ᵥ (Complex.chebyshevA2 (m + 1) (1 / lam₁) •
          (x - a2ChebyshevIter M Mtilde g gtilde lam₁ y₀ y₁ y₂ (m + 1)))) +
        Complex.chebyshevA2 m (1 / lam₁) •
          (x - a2ChebyshevIter M Mtilde g gtilde lam₁ y₀ y₁ y₂ m) := by
  set y := a2ChebyshevIter M Mtilde g gtilde lam₁ y₀ y₁ y₂
  have hsum : a2Weight1 lam₁ (m + 3) - a2Weight2 lam₁ (m + 3) +
      a2Weight3 lam₁ (m + 3) = 1 :=
    a2Weight_sum_eq_one h0 h1 (Nat.le_add_left 3 m)
  have herr1 : x - (M *ᵥ y (m + 2) + g) = M *ᵥ (x - y (m + 2)) := by
    conv_lhs => rw [hx]
    rw [add_sub_add_right_eq_sub, ← mulVec_sub]
  have herr2 : x - (Mtilde *ᵥ y (m + 1) + gtilde) = Mtilde *ᵥ (x - y (m + 1)) := by
    conv_lhs => rw [hxtilde]
    rw [add_sub_add_right_eq_sub, ← mulVec_sub]
  have hsplit : x - y (m + 3) =
      a2Weight1 lam₁ (m + 3) • (M *ᵥ (x - y (m + 2))) -
        a2Weight2 lam₁ (m + 3) • (Mtilde *ᵥ (x - y (m + 1))) +
        a2Weight3 lam₁ (m + 3) • (x - y m) := by
    rw [show y (m + 3) =
        a2Weight1 lam₁ (m + 3) • (M *ᵥ y (m + 2) + g) -
          a2Weight2 lam₁ (m + 3) • (Mtilde *ᵥ y (m + 1) + gtilde) +
          a2Weight3 lam₁ (m + 3) • y m from a2ChebyshevIter_add_three ..]
    rw [← herr1, ← herr2]
    conv_lhs => rw [show x = (a2Weight1 lam₁ (m + 3) - a2Weight2 lam₁ (m + 3) +
        a2Weight3 lam₁ (m + 3)) • x by rw [hsum, one_smul]]
    rw [add_smul, sub_smul, smul_sub, smul_sub, smul_sub]
    abel
  have hlam : lam₁ ≠ 0 := norm_pos_iff.mp h0
  have hslam : star lam₁ ≠ 0 := star_ne_zero.mpr hlam
  have hfk3 : Complex.chebyshevA2 (m + 3) (1 / lam₁) ≠ 0 :=
    chebyshevA2_one_div_ne_zero h0 h1 (m + 3)
  have hc1 : Complex.chebyshevA2 (m + 3) (1 / lam₁) * a2Weight1 lam₁ (m + 3) =
      (3 / lam₁) * Complex.chebyshevA2 (m + 2) (1 / lam₁) := by
    rw [a2Weight1_def, show m + 3 - 1 = m + 2 by omega]
    field_simp [hlam, hfk3]
  have hc2 : Complex.chebyshevA2 (m + 3) (1 / lam₁) * a2Weight2 lam₁ (m + 3) =
      (3 / star lam₁) * Complex.chebyshevA2 (m + 1) (1 / lam₁) := by
    rw [a2Weight2_def, show m + 3 - 2 = m + 1 by omega]
    field_simp [hslam, hfk3]
  have hc3 : Complex.chebyshevA2 (m + 3) (1 / lam₁) * a2Weight3 lam₁ (m + 3) =
      Complex.chebyshevA2 m (1 / lam₁) := by
    rw [a2Weight3_def]
    simp only [Nat.add_sub_cancel]
    field_simp [hfk3]
  rw [hsplit, smul_add, smul_sub, smul_smul, smul_smul, smul_smul, hc1, hc2, hc3]
  simp only [mulVec_smul, smul_smul]

end GeneralizedChebyshevDef

section GeneralizedChebyshevError

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Exact operator error identity for `Papers.arxiv_2512_18848.a2ChebyshevExactIter`: when
$0 < \|\lambda_1\| < 1$, $\mathbf{x} = M\mathbf{x} + \mathbf{g}$, and
$\mathbf{x} = \widetilde{M}\mathbf{x} + \widetilde{\mathbf{g}}$, every iterate $m \in \mathbb{N}$
satisfies $\mathbf{x} - \mathbf{y}^{(m)} = P_m(M, \widetilde{M}; \lambda_1)
(\mathbf{x} - \mathbf{x}^{(0)})$. -/
theorem sub_a2ChebyshevExactIter_eq_a2SemiMatrixPoly_mulVec {M Mtilde : Matrix n n ℂ}
    {g gtilde x : n → ℂ} {lam₁ : ℂ} (h0 : 0 < ‖lam₁‖) (h1 : ‖lam₁‖ < 1)
    (hx : x = M *ᵥ x + g) (hxtilde : x = Mtilde *ᵥ x + gtilde) (x₀ : n → ℂ) (m : ℕ) :
    x - a2ChebyshevExactIter M Mtilde g gtilde lam₁ x₀ m =
      a2SemiMatrixPoly M Mtilde lam₁ m *ᵥ (x - x₀) := by
  have hbase2 :
      x - a2ChebyshevExactIter M Mtilde g gtilde lam₁ x₀ 2 =
        a2SemiMatrixPoly M Mtilde lam₁ 2 *ᵥ (x - x₀) := by
    have hf2 : Complex.chebyshevA2 2 (1 / lam₁) ≠ 0 :=
      chebyshevA2_one_div_ne_zero h0 h1 2
    set c₁ : ℂ := 3 / (lam₁ ^ 2 * Complex.chebyshevA2 2 (1 / lam₁))
    set c₂ : ℂ := 2 / (star lam₁ * Complex.chebyshevA2 2 (1 / lam₁))
    have hc12 : c₁ - c₂ = 1 := by
      have hstar : star (1 / lam₁) = 1 / star lam₁ := by rw [one_div, star_inv₀, one_div]
      have hf2eq : Complex.chebyshevA2 2 (1 / lam₁) = 3 / lam₁ ^ 2 - 2 / star lam₁ := by
        rw [Complex.chebyshevA2_two, hstar]
        ring
      have hsub : c₁ - c₂ = (3 / lam₁ ^ 2 - 2 / star lam₁) / Complex.chebyshevA2 2 (1 / lam₁) := by
        dsimp [c₁, c₂]
        ring
      rw [hsub, ← hf2eq, div_self hf2]
    have herr2 : x - stationaryIter M g x₀ 2 = (M ^ 2) *ᵥ (x - x₀) :=
      stationaryIter_sub_eq_pow_mulVec hx x₀ 2
    have herrt : x - (Mtilde *ᵥ x₀ + gtilde) = Mtilde *ᵥ (x - x₀) := by
      conv_lhs => rw [hxtilde]
      rw [add_sub_add_right_eq_sub, ← mulVec_sub]
    rw [a2ChebyshevExactIter_two, a2ChebyshevInitTwo_def]
    change x - (c₁ • stationaryIter M g x₀ 2 - c₂ • (Mtilde *ᵥ x₀ + gtilde)) = _
    have hsplit2 : x - (c₁ • stationaryIter M g x₀ 2 - c₂ • (Mtilde *ᵥ x₀ + gtilde)) =
        c₁ • (x - stationaryIter M g x₀ 2) - c₂ • (x - (Mtilde *ᵥ x₀ + gtilde)) := by
      conv_lhs => rw [show x = (c₁ - c₂) • x by rw [hc12, one_smul]]
      rw [sub_smul, smul_sub, smul_sub]
      abel
    rw [hsplit2, herr2, herrt, a2SemiMatrixPoly_def, chebyshevA2MatrixBivar_two, smul_sub,
      smul_smul, smul_smul, sub_mulVec, smul_mulVec, smul_mulVec, smul_pow]
    simp only [smul_mulVec, smul_smul]
    have hs1 : c₁ = (Complex.chebyshevA2 2 (1 / lam₁))⁻¹ * 3 * lam₁⁻¹ ^ 2 := by
      dsimp [c₁]
      ring
    have hs2 : c₂ = (Complex.chebyshevA2 2 (1 / lam₁))⁻¹ * 2 * (star lam₁)⁻¹ := by
      dsimp [c₂]
      ring
    rw [hs1, hs2]
  refine nat_ind3_helper
    (fun k ↦ x - a2ChebyshevExactIter M Mtilde g gtilde lam₁ x₀ k =
      a2SemiMatrixPoly M Mtilde lam₁ k *ᵥ (x - x₀)) ?_ ?_ hbase2 (fun k hk0 hk1 hk2 ↦ ?_) m
  · simp
  · rw [a2ChebyshevExactIter_one, stationaryIter_one, a2SemiMatrixPoly_one h0 h1]
    conv_lhs => rw [hx]
    rw [add_sub_add_right_eq_sub, ← mulVec_sub]
  · have hfk : ∀ j : ℕ,
        Complex.chebyshevA2 j (1 / lam₁) • a2SemiMatrixPoly M Mtilde lam₁ j =
          chebyshevA2MatrixBivar j (lam₁⁻¹ • M) ((star lam₁)⁻¹ • Mtilde) := fun j ↦ by
      rw [a2SemiMatrixPoly_def, smul_smul,
        mul_inv_cancel₀ (chebyshevA2_one_div_ne_zero h0 h1 j), one_smul]
    have hmul_fk : ∀ j : ℕ,
        Complex.chebyshevA2 j (1 / lam₁) • (a2SemiMatrixPoly M Mtilde lam₁ j *ᵥ (x - x₀)) =
          chebyshevA2MatrixBivar j (lam₁⁻¹ • M) ((star lam₁)⁻¹ • Mtilde) *ᵥ (x - x₀) :=
      fun j ↦ by rw [← smul_mulVec, hfk j]
    have hrec := chebyshevA2_smul_sub_a2ChebyshevIter_add_three h0 h1 hx hxtilde x₀
      (stationaryIter M g x₀ 1)
      (a2ChebyshevInitTwo Mtilde gtilde lam₁ x₀ (stationaryIter M g x₀ 2)) k
    simp only [← a2ChebyshevExactIter_def] at hrec
    rw [hk0, hk1, hk2, hmul_fk k, hmul_fk (k + 1), hmul_fk (k + 2)] at hrec
    have hpoly :
        Complex.chebyshevA2 (k + 3) (1 / lam₁) •
            (x - a2ChebyshevExactIter M Mtilde g gtilde lam₁ x₀ (k + 3)) =
          (Complex.chebyshevA2 (k + 3) (1 / lam₁) • a2SemiMatrixPoly M Mtilde lam₁ (k + 3)) *ᵥ
            (x - x₀) := by
      have hdiv1 : (3 : ℂ) / lam₁ = 3 * lam₁⁻¹ := div_eq_mul_inv 3 lam₁
      have hdiv2 : (3 : ℂ) / star lam₁ = 3 * (star lam₁)⁻¹ := div_eq_mul_inv 3 (star lam₁)
      rw [hrec, hfk (k + 3), chebyshevA2MatrixBivar_add_three, hdiv1, hdiv2]
      simp only [add_mulVec, sub_mulVec, smul_mul_assoc, smul_mulVec, mulVec_mulVec, smul_smul]
    rw [smul_mulVec] at hpoly
    have hne : Complex.chebyshevA2 (k + 3) (1 / lam₁) ≠ 0 :=
      chebyshevA2_one_div_ne_zero h0 h1 (k + 3)
    have hfin := congr_arg ((Complex.chebyshevA2 (k + 3) (1 / lam₁))⁻¹ • ·) hpoly
    simpa only [smul_smul, inv_mul_cancel₀ hne, one_smul] using hfin

end GeneralizedChebyshevError

/-! ### Global deltoid convergence theorem and normal-matrix specialization -/

section DeltoidConvergence

private lemma norm_chebyshevA2_ge_of_steinerCubic_factors {z u₁ u₃ : ℂ} (hu₁ : 1 < ‖u₁‖)
    (hu₃ : ‖u₃‖ = 1)
    (hfac : Complex.steinerCubic z =
      (Polynomial.X - Polynomial.C u₁) * (Polynomial.X - Polynomial.C (star u₁)⁻¹) *
        (Polynomial.X - Polynomial.C u₃))
    (m : ℕ) :
    (‖u₁‖ ^ m - 2) / 3 ≤ ‖Complex.chebyshevA2 m z‖ := by
  let u₂ : ℂ := (star u₁)⁻¹
  have hexpand :
      (Polynomial.X - Polynomial.C u₁) * (Polynomial.X - Polynomial.C u₂) *
          (Polynomial.X - Polynomial.C u₃) =
        Polynomial.X ^ 3 - Polynomial.C (u₁ + u₂ + u₃) * Polynomial.X ^ 2 +
          Polynomial.C (u₁ * u₂ + u₂ * u₃ + u₃ * u₁) * Polynomial.X -
          Polynomial.C (u₁ * u₂ * u₃) := by
    simp only [map_add, map_mul]
    ring
  have hpoly : Complex.steinerCubic z =
      Polynomial.X ^ 3 - Polynomial.C (u₁ + u₂ + u₃) * Polynomial.X ^ 2 +
        Polynomial.C (u₁ * u₂ + u₂ * u₃ + u₃ * u₁) * Polynomial.X -
        Polynomial.C (u₁ * u₂ * u₃) := by
    dsimp [u₂]
    exact hfac.trans hexpand
  rw [Complex.steinerCubic_def] at hpoly
  have hc2 := congr_arg (fun p : Polynomial ℂ ↦ p.coeff 2) hpoly
  have hc1 := congr_arg (fun p : Polynomial ℂ ↦ p.coeff 1) hpoly
  have hc0 := congr_arg (fun p : Polynomial ℂ ↦ p.coeff 0) hpoly
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_one,
    Polynomial.coeff_C] at hc2 hc1 hc0
  norm_num at hc2 hc1 hc0
  have h₁ : u₁ + u₂ + u₃ = 3 * z := by linear_combination hc2
  have h₂ : u₁ * u₂ + u₂ * u₃ + u₃ * u₁ = 3 * star z := hc1.symm
  have h₃ : u₁ * u₂ * u₃ = 1 := hc0.symm
  have hfm : Complex.chebyshevA2 m z = (u₁ ^ m + u₂ ^ m + u₃ ^ m) / 3 := by
    rw [Complex.chebyshevA2_def]
    exact Complex.chebyshevA2Bivar_eq_power_sum m h₁ h₂ h₃
  rw [hfm, norm_div, Complex.norm_ofNat]
  have hu₂_le : ‖u₂ ^ m‖ ≤ 1 := by
    dsimp [u₂]
    rw [norm_pow, norm_inv, Complex.norm_conj]
    exact pow_le_one₀ (inv_nonneg.mpr (norm_nonneg u₁)) (inv_le_one_of_one_le₀ hu₁.le)
  have hu₃_eq : ‖u₃ ^ m‖ = 1 := by rw [norm_pow, hu₃, one_pow]
  have hsum23 : ‖u₂ ^ m + u₃ ^ m‖ ≤ 2 := by
    have htri := norm_add_le (u₂ ^ m) (u₃ ^ m)
    linarith
  have hrev : ‖u₁‖ ^ m - ‖u₂ ^ m + u₃ ^ m‖ ≤ ‖u₁ ^ m + u₂ ^ m + u₃ ^ m‖ := by
    rw [add_assoc, ← norm_pow u₁ m]
    have h := norm_sub_norm_le (u₁ ^ m) (-(u₂ ^ m + u₃ ^ m))
    simpa only [norm_neg, sub_neg_eq_add] using h
  linarith

private lemma norm_seq_le_quadratic_of_mem_steinerDeltoid {z : ℂ}
    (hz : z ∈ Complex.steinerDeltoid) {q : ℕ → ℂ}
    (hq : ∀ m : ℕ, q (m + 3) = 3 * z * q (m + 2) - 3 * star z * q (m + 1) + q m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ‖q m‖ ≤ C * ((m : ℝ) + 1) ^ 2 := by
  rcases Complex.mem_steinerDeltoid_iff.mp hz with ⟨θ₁, θ₂, rfl⟩
  let u₁ : ℂ := Complex.exp (2 * Real.pi * Complex.I * θ₁)
  let u₂ : ℂ := Complex.exp (-2 * Real.pi * Complex.I * θ₂)
  let u₃ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((θ₂ : ℂ) - θ₁))
  have hn1 : ‖u₁‖ = 1 := by
    dsimp [u₁]
    rw [show (2 : ℂ) * Real.pi * Complex.I * θ₁ = ((2 * Real.pi * θ₁ : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hn2 : ‖u₂‖ = 1 := by
    dsimp [u₂]
    rw [show (-2 : ℂ) * Real.pi * Complex.I * θ₂ = ((-2 * Real.pi * θ₂ : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hn3 : ‖u₃‖ = 1 := by
    dsimp [u₃]
    rw [show (2 : ℂ) * Real.pi * Complex.I * ((θ₂ : ℂ) - θ₁) =
      ((2 * Real.pi * (θ₂ - θ₁) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hv1 : u₁ + u₂ + u₃ = 3 * Complex.a2Cosine (θ₁, θ₂) := by
    rw [Complex.a2Cosine_def]
    dsimp [u₁, u₂, u₃]
    ring
  have hv2 : u₁ * u₂ + u₂ * u₃ + u₃ * u₁ = 3 * star (Complex.a2Cosine (θ₁, θ₂)) := by
    rw [← Complex.a2Cosine_neg_real, Complex.a2Cosine_def]
    have h12 : u₁ * u₂ = Complex.exp (2 * Real.pi * Complex.I * (-(θ₂ : ℂ) - -(θ₁ : ℂ))) := by
      dsimp [u₁, u₂]; rw [← Complex.exp_add]; congr 1; ring
    have h23 : u₂ * u₃ = Complex.exp (2 * Real.pi * Complex.I * -(θ₁ : ℂ)) := by
      dsimp [u₂, u₃]; rw [← Complex.exp_add]; congr 1; ring
    have h31 : u₃ * u₁ = Complex.exp (-2 * Real.pi * Complex.I * -(θ₂ : ℂ)) := by
      dsimp [u₃, u₁]; rw [← Complex.exp_add]; congr 1; ring
    rw [h12, h23, h31]
    ring
  have hv3 : u₁ * u₂ * u₃ = 1 := by
    dsimp [u₁, u₂, u₃]
    rw [← Complex.exp_add, ← Complex.exp_add]
    have h0 : 2 * Real.pi * Complex.I * (θ₁ : ℂ) + -2 * Real.pi * Complex.I * θ₂ +
        2 * Real.pi * Complex.I * ((θ₂ : ℂ) - θ₁) = 0 := by
      ring
    rw [h0, Complex.exp_zero]
  let r : ℕ → ℂ := fun m ↦ q (m + 1) - u₁ * q m
  let s : ℕ → ℂ := fun m ↦ r (m + 1) - u₂ * r m
  have hs_step : ∀ m : ℕ, s (m + 1) = u₃ * s m := fun m ↦ by
    have hrec := hq m
    dsimp [s, r]
    linear_combination hrec - q (m + 2) * hv1 + q (m + 1) * hv2 - q m * hv3
  have hs_norm : ∀ m : ℕ, ‖s m‖ = ‖s 0‖ := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [hs_step m, norm_mul, hn3, one_mul, ih]
  have hr_norm : ∀ m : ℕ, ‖r m‖ ≤ ‖r 0‖ + (m : ℝ) * ‖s 0‖ := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have heq : r (m + 1) = u₂ * r m + s m := by dsimp [s]; ring
      have htri : ‖r (m + 1)‖ ≤ ‖u₂ * r m‖ + ‖s m‖ := heq ▸ norm_add_le _ _
      rw [norm_mul, hn2, one_mul, hs_norm m] at htri
      push_cast
      linarith
  have hq_norm : ∀ m : ℕ, ‖q m‖ ≤ ‖q 0‖ + (m : ℝ) * ‖r 0‖ + (m : ℝ) ^ 2 * ‖s 0‖ := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have heq : q (m + 1) = u₁ * q m + r m := by dsimp [r]; ring
      have htri : ‖q (m + 1)‖ ≤ ‖u₁ * q m‖ + ‖r m‖ := heq ▸ norm_add_le _ _
      rw [norm_mul, hn1, one_mul] at htri
      have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hs0_nn : 0 ≤ ‖s 0‖ := norm_nonneg _
      have hsq : ((m : ℝ) ^ 2 + (m : ℝ)) * ‖s 0‖ ≤ ((m : ℝ) + 1) ^ 2 * ‖s 0‖ := by
        refine mul_le_mul_of_nonneg_right ?_ hs0_nn
        nlinarith
      have hrm := hr_norm m
      push_cast
      linarith
  refine ⟨‖q 0‖ + ‖r 0‖ + ‖s 0‖, by positivity, fun m ↦ ?_⟩
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1_le : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith
  have hm_le : (m : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith
  have hm2_le : (m : ℝ) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith
  have hq_le := hq_norm m
  have h01 : ‖q 0‖ * 1 ≤ ‖q 0‖ * ((m : ℝ) + 1) ^ 2 :=
    mul_le_mul_of_nonneg_left h1_le (norm_nonneg _)
  have h02 : (m : ℝ) * ‖r 0‖ ≤ ‖r 0‖ * ((m : ℝ) + 1) ^ 2 := by
    rw [mul_comm (m : ℝ) ‖r 0‖]
    exact mul_le_mul_of_nonneg_left hm_le (norm_nonneg _)
  have h03 : (m : ℝ) ^ 2 * ‖s 0‖ ≤ ‖s 0‖ * ((m : ℝ) + 1) ^ 2 := by
    rw [mul_comm ((m : ℝ) ^ 2) ‖s 0‖]
    exact mul_le_mul_of_nonneg_left hm2_le (norm_nonneg _)
  linarith

private lemma tendsto_quadratic_div_pow_nhds_zero {r : ℝ} (hr : 1 < r) :
    Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) ^ 2 / r ^ m) atTop (nhds 0) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hbase := (tendsto_pow_const_div_const_pow_of_one_lt 2 hr).comp (tendsto_add_atTop_nat 1)
  have hmul := hbase.const_mul r
  rw [mul_zero] at hmul
  refine hmul.congr fun m ↦ ?_
  dsimp [Function.comp_def]
  have hpow : r ^ (m + 1) = r * r ^ m := pow_succ' r m
  rw [hpow]
  push_cast
  field_simp [hr0.ne']

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Global deltoid convergence theorem**: if $0 < \|\lambda_1\| < 1$,
`Papers.arxiv_2512_18848.IsConjugateEigenPartner M Mtilde`, $\mu / \lambda_1 \in \Delta$ for
every $\mu \in \sigma(M)$, and $\mathbf{x}$ is a common fixed point $\mathbf{x} = M\mathbf{x} +
\mathbf{g} = \widetilde{M}\mathbf{x} + \widetilde{\mathbf{g}}$, then the generalized $A_2$
Chebyshev semi-iterative sequence `Papers.arxiv_2512_18848.a2ChebyshevIter` converges to
$\mathbf{x}$ for **every** initial triple `(y₀, y₁, y₂)`. -/
theorem tendsto_a2ChebyshevIter_of_mem_steinerDeltoid {M Mtilde : Matrix n n ℂ}
    {g gtilde x : n → ℂ} {lam₁ : ℂ} (h0 : 0 < ‖lam₁‖) (h1 : ‖lam₁‖ < 1)
    (hpartner : IsConjugateEigenPartner M Mtilde)
    (hdeltoid : ∀ μ ∈ spectrum ℂ M, μ / lam₁ ∈ Complex.steinerDeltoid)
    (hx : x = M *ᵥ x + g) (hxtilde : x = Mtilde *ᵥ x + gtilde)
    (y₀ y₁ y₂ : n → ℂ) :
    Tendsto (a2ChebyshevIter M Mtilde g gtilde lam₁ y₀ y₁ y₂) atTop (nhds x) := by
  rcases isEmpty_or_nonempty n with hEmpty | hNonempty
  · have hconst : a2ChebyshevIter M Mtilde g gtilde lam₁ y₀ y₁ y₂ = fun _ ↦ x := by
      funext m
      exact Subsingleton.elim _ _
    rw [hconst]
    exact tendsto_const_nhds
  · obtain ⟨P, hP, d, hM, hMtilde⟩ := isConjugateEigenPartner_iff.mp hpartner
    have hdet : IsUnit P.det := P.isUnit_iff_isUnit_det.mp hP
    let u : (Matrix n n ℂ)ˣ := ⟨P, P⁻¹, mul_nonsing_inv P hdet, nonsing_inv_mul P hdet⟩
    have hspecM : spectrum ℂ M = Set.range d := by
      have h1 : spectrum ℂ (((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) * M *
          (u : Matrix n n ℂ)) = spectrum ℂ (diagonal d) := by
        change spectrum ℂ (P⁻¹ * M * P) = _
        rw [hM]
      simpa only [spectrum.units_conjugate', spectrum_diagonal] using h1
    have hPM : P⁻¹ * M = diagonal d * P⁻¹ := by
      calc
        P⁻¹ * M = (P⁻¹ * M) * (P * P⁻¹) := by
            rw [mul_nonsing_inv P hdet, Matrix.mul_one]
        _ = (P⁻¹ * M * P) * P⁻¹ := by simp only [Matrix.mul_assoc]
        _ = diagonal d * P⁻¹ := by rw [hM]
    have hPMt : P⁻¹ * Mtilde = diagonal (star d) * P⁻¹ := by
      rw [hMtilde]
      calc
        P⁻¹ * (P * diagonal (star d) * P⁻¹) =
            (P⁻¹ * P) * diagonal (star d) * P⁻¹ := by simp only [Matrix.mul_assoc]
        _ = diagonal (star d) * P⁻¹ := by rw [nonsing_inv_mul P hdet, Matrix.one_mul]
    set y := a2ChebyshevIter M Mtilde g gtilde lam₁ y₀ y₁ y₂
    let η : ℕ → n → ℂ := fun m ↦ x - y m
    let w : ℕ → ℂ := fun m ↦ Complex.chebyshevA2 m (1 / lam₁)
    obtain ⟨v₁, v₃, hv₁, hv₃, hfac⟩ :=
      Complex.exists_roots_steinerCubic_of_notMem_steinerDeltoid
        (one_div_notMem_steinerDeltoid h0 h1)
    have hcoord : ∀ i : n, Tendsto (fun m : ℕ ↦ (P⁻¹ *ᵥ η m) i) atTop (nhds 0) := by
      intro i
      let z := d i / lam₁
      have hz_mem : z ∈ Complex.steinerDeltoid :=
        hdeltoid (d i) (hspecM ▸ Set.mem_range_self i)
      let q : ℕ → ℂ := fun m ↦ w m * (P⁻¹ *ᵥ η m) i
      have hMv : ∀ v : n → ℂ, P⁻¹ *ᵥ (M *ᵥ v) = diagonal d *ᵥ (P⁻¹ *ᵥ v) := fun v ↦ by
        rw [mulVec_mulVec, hPM, ← mulVec_mulVec]
      have hMtv : ∀ v : n → ℂ, P⁻¹ *ᵥ (Mtilde *ᵥ v) = diagonal (star d) *ᵥ (P⁻¹ *ᵥ v) := fun v ↦ by
        rw [mulVec_mulVec, hPMt, ← mulVec_mulVec]
      have hq_rec : ∀ m : ℕ, q (m + 3) = 3 * z * q (m + 2) - 3 * star z * q (m + 1) + q m := by
        intro m
        have hstep := chebyshevA2_smul_sub_a2ChebyshevIter_add_three h0 h1 hx hxtilde y₀ y₁ y₂ m
        have hmul := congr_arg (P⁻¹ *ᵥ ·) hstep
        simp only [mulVec_smul, mulVec_add, mulVec_sub, hMv, hMtv] at hmul
        have hev := congr_fun hmul i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_diagonal] at hev
        have hst : star z = star (d i) / star lam₁ := star_div₀ (d i) lam₁
        rw [hst]
        dsimp [q, z]
        simp only [w, η, mulVec_sub, Pi.sub_apply, Pi.star_apply, Complex.star_def] at hev ⊢
        linear_combination hev
      obtain ⟨C, hC_nn, hC_bound⟩ := norm_seq_le_quadratic_of_mem_steinerDeltoid hz_mem hq_rec
      have hw_lb : ∀ m : ℕ, (‖v₁‖ ^ m - 2) / 3 ≤ ‖w m‖ :=
        norm_chebyshevA2_ge_of_steinerCubic_factors hv₁ hv₃ hfac
      have hev_ge4 : ∀ᶠ m : ℕ in atTop, (4 : ℝ) ≤ ‖v₁‖ ^ m :=
        (tendsto_pow_atTop_atTop_of_one_lt hv₁).eventually_ge_atTop 4
      have hupper : ∀ᶠ m : ℕ in atTop,
          ‖(P⁻¹ *ᵥ η m) i‖ ≤ 6 * C * (((m : ℝ) + 1) ^ 2 / ‖v₁‖ ^ m) := by
        refine hev_ge4.mono fun m hm ↦ ?_
        have hpow_pos : 0 < ‖v₁‖ ^ m := pow_pos (zero_lt_one.trans hv₁) m
        have hw_ge : ‖v₁‖ ^ m / 6 ≤ ‖w m‖ := by linarith [hw_lb m]
        have hw_pos : 0 < ‖w m‖ := lt_of_lt_of_le (by positivity) hw_ge
        have hqm_norm : ‖q m‖ = ‖w m‖ * ‖(P⁻¹ *ᵥ η m) i‖ := norm_mul _ _
        have hq_le := hC_bound m
        rw [hqm_norm] at hq_le
        have hdiv1 : ‖(P⁻¹ *ᵥ η m) i‖ ≤ C * ((m : ℝ) + 1) ^ 2 / ‖w m‖ :=
          (le_div_iff₀' hw_pos).mpr hq_le
        have hdiv2 : C * ((m : ℝ) + 1) ^ 2 / ‖w m‖ ≤ C * ((m : ℝ) + 1) ^ 2 / (‖v₁‖ ^ m / 6) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hw_ge
        refine hdiv1.trans (hdiv2.trans_eq ?_)
        ring
      have hlim_rhs : Tendsto (fun m : ℕ ↦ 6 * C * (((m : ℝ) + 1) ^ 2 / ‖v₁‖ ^ m))
          atTop (nhds 0) := by
        simpa using (tendsto_quadratic_div_pow_nhds_zero hv₁).const_mul (6 * C)
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hupper
    have hPi : Tendsto (fun m : ℕ ↦ P⁻¹ *ᵥ η m) atTop (nhds 0) :=
      tendsto_pi_nhds.mpr hcoord
    have hcont : Continuous (fun v : n → ℂ ↦ P *ᵥ v) := by
      refine continuous_pi fun i ↦ ?_
      simp only [mulVec, dotProduct]
      fun_prop
    have hη_lim : Tendsto η atTop (nhds 0) := by
      have hmul := (hcont.tendsto 0).comp hPi
      rw [mulVec_zero] at hmul
      refine hmul.congr fun m ↦ ?_
      dsimp [Function.comp_def]
      rw [mulVec_mulVec, mul_nonsing_inv P hdet, one_mulVec]
    have hy_lim : Tendsto (fun m ↦ x - η m) atTop (nhds x) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := x)).sub hη_lim
    simpa [η, sub_sub_cancel] using hy_lim

/-- Global deltoid convergence for the simplified initialization
`Papers.arxiv_2512_18848.a2ChebyshevSimpleIter`. -/
theorem tendsto_a2ChebyshevSimpleIter_of_mem_steinerDeltoid {M Mtilde : Matrix n n ℂ}
    {g gtilde x : n → ℂ} {lam₁ : ℂ} (h0 : 0 < ‖lam₁‖) (h1 : ‖lam₁‖ < 1)
    (hpartner : IsConjugateEigenPartner M Mtilde)
    (hdeltoid : ∀ μ ∈ spectrum ℂ M, μ / lam₁ ∈ Complex.steinerDeltoid)
    (hx : x = M *ᵥ x + g) (hxtilde : x = Mtilde *ᵥ x + gtilde) (x₀ : n → ℂ) :
    Tendsto (a2ChebyshevSimpleIter M Mtilde g gtilde lam₁ x₀) atTop (nhds x) :=
  tendsto_a2ChebyshevIter_of_mem_steinerDeltoid h0 h1 hpartner hdeltoid hx hxtilde x₀
    (stationaryIter M g x₀ 1) (stationaryIter M g x₀ 2)

/-- Global deltoid convergence for the exact $f_2$-weighted initialization
`Papers.arxiv_2512_18848.a2ChebyshevExactIter`. -/
theorem tendsto_a2ChebyshevExactIter_of_mem_steinerDeltoid {M Mtilde : Matrix n n ℂ}
    {g gtilde x : n → ℂ} {lam₁ : ℂ} (h0 : 0 < ‖lam₁‖) (h1 : ‖lam₁‖ < 1)
    (hpartner : IsConjugateEigenPartner M Mtilde)
    (hdeltoid : ∀ μ ∈ spectrum ℂ M, μ / lam₁ ∈ Complex.steinerDeltoid)
    (hx : x = M *ᵥ x + g) (hxtilde : x = Mtilde *ᵥ x + gtilde) (x₀ : n → ℂ) :
    Tendsto (a2ChebyshevExactIter M Mtilde g gtilde lam₁ x₀) atTop (nhds x) :=
  tendsto_a2ChebyshevIter_of_mem_steinerDeltoid h0 h1 hpartner hdeltoid hx hxtilde x₀
    (stationaryIter M g x₀ 1) (a2ChebyshevInitTwo Mtilde gtilde lam₁ x₀ (stationaryIter M g x₀ 2))

/-- Normal-matrix specialization of global deltoid convergence using $\widetilde{M} = M^*$. -/
theorem tendsto_a2ChebyshevSimpleIter_conjTranspose_of_isStarNormal (M : Matrix n n ℂ)
    [IsStarNormal M] {g gtilde x : n → ℂ} {lam₁ : ℂ} (h0 : 0 < ‖lam₁‖) (h1 : ‖lam₁‖ < 1)
    (hdeltoid : ∀ μ ∈ spectrum ℂ M, μ / lam₁ ∈ Complex.steinerDeltoid)
    (hx : x = M *ᵥ x + g) (hxtilde : x = Mᴴ *ᵥ x + gtilde) (x₀ : n → ℂ) :
    Tendsto (a2ChebyshevSimpleIter M Mᴴ g gtilde lam₁ x₀) atTop (nhds x) :=
  tendsto_a2ChebyshevSimpleIter_of_mem_steinerDeltoid h0 h1
    (isConjugateEigenPartner_conjTranspose_of_isStarNormal M) hdeltoid hx hxtilde x₀

end DeltoidConvergence

/-! ### Verified compiled-source discrepancy witnesses -/

section DiscrepancyWitnesses

/-- There exist a $2 \times 2$ normal matrix $M$ with $0 < \rho(M) < 1$, dominant eigenvalue
$\lambda_1 \ne 0$ satisfying $\mu / \lambda_1 \in \Delta$ for all $\mu \in \sigma(M)$, and vectors
$g, x_0$ such that the simplified second iterate $\mathbf{y}^{(2)} = \mathbf{x}^{(2)}$ of
`Papers.arxiv_2512_18848.a2ChebyshevSimpleIter` differs from the exact $P_2(M, M^*; \lambda_1)$
operator error. -/
theorem exists_a2ChebyshevSimpleIter_two_sub_ne_a2SemiMatrixPoly :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℂ) (g x₀ : Fin 2 → ℂ) (lam₁ : ℂ),
      IsStarNormal M ∧ 0 < spectralRadius ℂ M ∧ spectralRadius ℂ M < 1 ∧
        lam₁ ∈ dominantEigenvalues M ∧ lam₁ ≠ 0 ∧
        (∀ μ ∈ spectrum ℂ M, μ / lam₁ ∈ Complex.steinerDeltoid) ∧
        stationarySol M g - a2ChebyshevSimpleIter M Mᴴ g g lam₁ x₀ 2 ≠
          a2SemiMatrixPoly M Mᴴ lam₁ 2 *ᵥ (stationarySol M g - x₀) := by
  let d : Fin 2 → ℂ := fun _ ↦ (1 / 2 : ℂ)
  let M : Matrix (Fin 2) (Fin 2) ℂ := diagonal d
  let lam₁ : ℂ := (1 / 2 : ℂ)
  let g : Fin 2 → ℂ := 0
  let x₀ : Fin 2 → ℂ := ![1, 0]
  have hMH : Mᴴ = M := by
    rw [diagonal_conjTranspose]
    congr 1; ext i; simp [d]
  have hnorm : IsStarNormal M := by
    refine ⟨?_⟩
    rw [commute_iff_eq, star_eq_conjTranspose, hMH]
  have hspec : spectrum ℂ M = Set.range d := spectrum_diagonal d
  have hlammem : lam₁ ∈ spectrum ℂ M := by
    rw [hspec]
    exact ⟨0, rfl⟩
  have hlamdom : lam₁ ∈ dominantEigenvalues M := by
    rw [mem_dominantEigenvalues_iff]
    refine ⟨hlammem, ?_⟩
    intro ν hν
    rw [hspec] at hν
    rcases hν with ⟨i, rfl⟩
    exact le_rfl
  have hρ_eq : (‖lam₁‖₊ : ℝ≥0∞) = spectralRadius ℂ M :=
    (mem_dominantEigenvalues_iff_spectralRadius.mp hlamdom).2
  have hρ_pos : 0 < spectralRadius ℂ M := by
    rw [← hρ_eq]
    exact ENNReal.coe_pos.mpr (nnNorm_pos.mpr (by norm_num [lam₁]))
  have hρ_lt : spectralRadius ℂ M < 1 := by
    rw [← hρ_eq]
    have hnn : ‖lam₁‖₊ < 1 := by norm_num [lam₁]
    exact_mod_cast hnn
  have hdeltoid : ∀ μ ∈ spectrum ℂ M, μ / lam₁ ∈ Complex.steinerDeltoid := by
    intro μ hμ
    rw [hspec] at hμ
    rcases hμ with ⟨i, rfl⟩
    have hdiv : d i / lam₁ = 1 := by norm_num [d, lam₁]
    rw [hdiv]
    exact Complex.one_mem_steinerDeltoid
  refine ⟨M, g, x₀, lam₁, hnorm, hρ_pos, hρ_lt, hlamdom, by norm_num [lam₁], hdeltoid, ?_⟩
  have hsol : stationarySol M g = 0 := stationarySol_zero M
  have hMeq : M = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [M, d, hij]
  have hsimple2 : a2ChebyshevSimpleIter M Mᴴ g g lam₁ x₀ 2 = (1 / 4 : ℂ) • x₀ := by
    rw [a2ChebyshevSimpleIter_two, stationaryIter_succ, stationaryIter_succ, stationaryIter_zero]
    simp only [g, add_zero, hMeq, smul_mulVec, one_mulVec, smul_smul]
    norm_num
  have hf2 : Complex.chebyshevA2 2 (1 / lam₁) = 8 := by
    rw [Complex.chebyshevA2_two]
    norm_num [lam₁]
  have hpoly2 : a2SemiMatrixPoly M Mᴴ lam₁ 2 = (1 / 8 : ℂ) • 1 := by
    rw [a2SemiMatrixPoly_def, hMH, hf2, hMeq, chebyshevA2MatrixBivar_two]
    have hX : lam₁⁻¹ • ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
      rw [smul_smul]
      norm_num [lam₁]
    have hY : (star lam₁)⁻¹ • ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
      rw [smul_smul]
      norm_num [lam₁]
    rw [hX, hY, one_pow, smul_sub, smul_smul, smul_smul, ← sub_smul]
    norm_num
  intro heq
  rw [hsol, hsimple2, hpoly2, zero_sub, zero_sub, smul_mulVec, one_mulVec] at heq
  have h0_coord := congr_fun heq 0
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, x₀, cons_val_zero] at h0_coord
  norm_num at h0_coord

/-- A normal $2 \times 2$ complex matrix $M$ with $0 < \rho(M) < 1$ can satisfy
$\sigma(M^*) \ne \sigma(M)$ whenever $\sigma(M)$ is not invariant under complex conjugation. -/
theorem exists_isStarNormal_spectrum_conjTranspose_ne :
    ∃ M : Matrix (Fin 2) (Fin 2) ℂ,
      IsStarNormal M ∧ 0 < spectralRadius ℂ M ∧ spectralRadius ℂ M < 1 ∧
        spectrum ℂ Mᴴ ≠ spectrum ℂ M := by
  let d : Fin 2 → ℂ := ![(1 / 2 : ℂ) * Complex.I, 1 / 2]
  let M : Matrix (Fin 2) (Fin 2) ℂ := diagonal d
  have hnorm : IsStarNormal M := by
    refine ⟨?_⟩
    rw [commute_iff_eq, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      diagonal_mul_diagonal]
    congr 1; ext i; exact mul_comm _ _
  have hspec : spectrum ℂ M = Set.range d := spectrum_diagonal d
  have hspecH : spectrum ℂ Mᴴ = Set.range (star d) := by
    rw [diagonal_conjTranspose, spectrum_diagonal]
  have hmem1 : (1 / 2 : ℂ) ∈ spectrum ℂ M := by
    rw [hspec]
    exact ⟨1, rfl⟩
  have hρ_pos : 0 < spectralRadius ℂ M := by
    rw [spectralRadius_eq_of_unital]
    have hle : (‖(1 / 2 : ℂ)‖₊ : ℝ≥0∞) ≤
        ⨆ k ∈ spectrum ℂ M, (‖k‖₊ : ℝ≥0∞) :=
      le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ M) ↦ (‖k‖₊ : ℝ≥0∞)) (1 / 2 : ℂ) hmem1
    have hpos : (0 : ℝ≥0∞) < (‖(1 / 2 : ℂ)‖₊ : ℝ≥0∞) :=
      ENNReal.coe_pos.mpr (nnNorm_pos.mpr (by norm_num))
    exact lt_of_lt_of_le hpos hle
  have hρ_lt : spectralRadius ℂ M < 1 := by
    have hdom : (1 / 2 : ℂ) ∈ dominantEigenvalues M := by
      rw [mem_dominantEigenvalues_iff]
      refine ⟨hmem1, ?_⟩
      intro ν hν
      rw [hspec] at hν
      rcases hν with ⟨i, rfl⟩
      fin_cases i
      · simp [d]
      · simp [d]
    have hρ_eq := (mem_dominantEigenvalues_iff_spectralRadius.mp hdom).2
    rw [← hρ_eq]
    have hnn : ‖(1 / 2 : ℂ)‖₊ < 1 := by norm_num
    exact_mod_cast hnn
  refine ⟨M, hnorm, hρ_pos, hρ_lt, ?_⟩
  intro heq
  have hmemH : -(1 / 2 : ℂ) * Complex.I ∈ spectrum ℂ Mᴴ := by
    rw [hspecH]
    refine ⟨0, ?_⟩
    simp [d]
  rw [heq, hspec] at hmemH
  rcases hmemH with ⟨i, hi⟩
  fin_cases i
  · have him := congr_arg Complex.im hi
    norm_num [d] at him
  · have him := congr_arg Complex.im hi
    norm_num [d] at him

end DiscrepancyWitnesses

end Papers.arxiv_2512_18848
