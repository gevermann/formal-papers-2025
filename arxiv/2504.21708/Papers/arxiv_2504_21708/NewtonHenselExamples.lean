module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Xuan Vu, "Computing Polynomial
   Representation in Subrings of Multivariate Polynomial Rings", arXiv:2504.21708 (v1),
   https://arxiv.org/abs/2504.21708. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21708.NewtonHensel
public import Papers.arxiv_2504_21708.NewtonHenselCircuit

import Mathlib.Data.Nat.Log

/-!
# Worked Example and Truncation-Convention Witnesses for Newton-Hensel Lifting

This module formalizes Example 2.2 (`main.tex:346–368`), a concrete straight-line program and
Proposition 2.1 / circuit-grounded Proposition 2.1 joint non-vacuity witness on Example 2.2, and
the compiling counterexample witnesses for Section 2 of
Thi Xuan Vu, *Computing Polynomial Representation in Subrings of Multivariate Polynomial Rings*
(`arXiv:2504.21708v1`).

## Main declarations

- `Papers.«arxiv-2504.21708».example2_1_P`, `Papers.«arxiv-2504.21708».example2_1_α`,
  `Papers.«arxiv-2504.21708».example2_1_root_at_zero`,
  `Papers.«arxiv-2504.21708».example2_1_det_jacobian`,
  `Papers.«arxiv-2504.21708».example2_1_rank_jacobian`,
  `Papers.«arxiv-2504.21708».example2_1_approx2`,
  `Papers.«arxiv-2504.21708».example2_1_coeff_sol_eq_coeff_approx2`: worked bivariate example
  system over $\mathbb{Q}$ and verification of its degree-$\le 2$ lifted expansion.
- `Papers.«arxiv-2504.21708».example2_1_γ`,
  `Papers.«arxiv-2504.21708».example2_1_γ_computesFamily`,
  `Papers.«arxiv-2504.21708».example2_1_proposition_2_1`: concrete $8$-gate straight-line program
  computing `systemPolyRename example2_1_P` and joint instantiation of `proposition_2_1` and
  `proposition_2_1_circuit` on `example2_1_P`, `example2_1_α`, `example2_1_γ`, and
  `kroneckerSeriesMulCostModel`.
- `Papers.«arxiv-2504.21708».errata_lemma2_2_k0_degree_one_nonzero`,
  `Papers.«arxiv-2504.21708».errata_prop2_1_delta2_clog_one_degree_two_mismatch`: counterexamples on
  Example 2.2 documenting the off-by-one ideal exponent shift in $\langle \mathbf{u} \rangle^\delta$
  relative to Lemma 2.3(b) and Proposition 2.1.

## Source correspondence

- `main.tex` (Section 2, lines 274–298, 346–377):
  - Proposition 2.1 (lines 281–298) joint witness: `example2_1_γ`,
    `example2_1_γ_computesFamily`, `example2_1_proposition_2_1`.
  - Example 2.2 (lines 346–368): `example2_1_P`, `example2_1_α`, `example2_1_root_at_zero`,
    `example2_1_det_jacobian`, `example2_1_rank_jacobian`, `example2_1_approx2`,
    `example2_1_evalSeries_P0_approx2`, `example2_1_three_le_order_evalSeries_P1_approx2`,
    `example2_1_coeff_sol_eq_coeff_approx2`.
  - Truncation-convention witnesses (lines 274–278, 291, 377):
    `errata_lemma2_2_k0_degree_one_nonzero`,
    `errata_prop2_1_delta2_clog_one_degree_two_mismatch`.
-/

public section

namespace Papers.arxiv_2504_21708

open Matrix

/-! ### Example 2.2 and Truncation-Convention Counterexamples for $\langle \mathbf{u}
\rangle^\delta$ -/

section Example2_1

/-- The polynomial system $P = (p_1, p_2) = (x_1 + x_2 - u_1 - 2, x_1^2 + x_2^2 - u_2 - 10)$ in
$\mathbb{Q}[x_1, x_2, u_1, u_2]$ from the worked bivariate lifting example. -/
noncomputable def example2_1_P : Fin 2 → MvPolynomial (Fin 2 ⊕ Fin 2) ℚ :=
  ![MvPolynomial.X (Sum.inl 0) + MvPolynomial.X (Sum.inl 1) -
      MvPolynomial.X (Sum.inr 0) - MvPolynomial.C 2,
    MvPolynomial.X (Sum.inl 0) ^ 2 + MvPolynomial.X (Sum.inl 1) ^ 2 -
      MvPolynomial.X (Sum.inr 1) - MvPolynomial.C 10]

/-- Definitional expansion of `example2_1_P`. -/
theorem example2_1_P_def :
    example2_1_P =
      ![MvPolynomial.X (Sum.inl 0) + MvPolynomial.X (Sum.inl 1) -
          MvPolynomial.X (Sum.inr 0) - MvPolynomial.C 2,
        MvPolynomial.X (Sum.inl 0) ^ 2 + MvPolynomial.X (Sum.inl 1) ^ 2 -
          MvPolynomial.X (Sum.inr 1) - MvPolynomial.C 10] := by rfl

/-- First polynomial $p_1 = x_1 + x_2 - u_1 - 2$ of `example2_1_P`. -/
@[simp, grind =] theorem example2_1_P_zero :
    example2_1_P 0 =
      MvPolynomial.X (Sum.inl 0) + MvPolynomial.X (Sum.inl 1) -
        MvPolynomial.X (Sum.inr 0) - MvPolynomial.C 2 := by rfl

/-- Second polynomial $p_2 = x_1^2 + x_2^2 - u_2 - 10$ of `example2_1_P`. -/
@[simp, grind =] theorem example2_1_P_one :
    example2_1_P 1 =
      MvPolynomial.X (Sum.inl 0) ^ 2 + MvPolynomial.X (Sum.inl 1) ^ 2 -
        MvPolynomial.X (Sum.inr 1) - MvPolynomial.C 10 := by rfl

/-- The initial base root $\alpha = (-1, 3) \in \mathbb{Q}^2$ for `example2_1_P`. -/
def example2_1_α : Fin 2 → ℚ := ![-1, 3]

/-- First coordinate $\alpha_1 = -1$ of `example2_1_α`. -/
@[simp, grind =] theorem example2_1_α_zero : example2_1_α 0 = -1 := by rfl

/-- Second coordinate $\alpha_2 = 3$ of `example2_1_α`. -/
@[simp, grind =] theorem example2_1_α_one : example2_1_α 1 = 3 := by rfl

/-- Verification that $\alpha = (-1, 3)$ is a root of $P(x_1, x_2, 0, 0) = 0$. -/
theorem example2_1_root_at_zero : ∀ i : Fin 2, evalAtZeroU (example2_1_P i) example2_1_α = 0 := by
  intro i; fin_cases i <;> simp [evalAtZeroU_def, example2_1_P, example2_1_α] <;> norm_num

/-- Entries of the partial Jacobian matrix $\mathrm{Jac}_{\mathbf{x}}(P)(-1, 3, 0, 0) =
\begin{pmatrix} 1 & 1 \\ -2 & 6 \end{pmatrix}$. -/
theorem example2_1_jacobianXAtZero :
    jacobianXAtZero example2_1_P example2_1_α = !![(1 : ℚ), 1; -2, 6] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jacobianXAtZero_apply, example2_1_P, example2_1_α, MvPolynomial.pderiv_X, sq] <;>
    norm_num

/-- The partial Jacobian determinant of `example2_1_P` at $\alpha = (-1, 3)$ equals $8 \neq 0$. -/
theorem example2_1_det_jacobian :
    (jacobianXAtZero example2_1_P example2_1_α).det = 8 ∧
      IsUnit (jacobianXAtZero example2_1_P example2_1_α).det := by
  have hdet : (jacobianXAtZero example2_1_P example2_1_α).det = 8 := by
    rw [example2_1_jacobianXAtZero, Matrix.det_fin_two]; norm_num
  exact ⟨hdet, hdet ▸ isUnit_iff_ne_zero.mpr (by norm_num)⟩

/-- The degree-$2$ truncated power series expansion $(v_{1, \le 2}, v_{2, \le 2}) \in
\mathbb{Q}[[u_1, u_2]]^2$ of the root of `example2_1_P` around $\alpha = (-1, 3)$:
$v_{1, \le 2} = -1 + \frac{3}{4} u_1 - \frac{1}{8} u_2 + \frac{5}{64} u_1^2 -
\frac{1}{64} u_1 u_2 + \frac{1}{256} u_2^2$ and
$v_{2, \le 2} = 3 + \frac{1}{4} u_1 + \frac{1}{8} u_2 - \frac{5}{64} u_1^2 +
\frac{1}{64} u_1 u_2 - \frac{1}{256} u_2^2$. -/
noncomputable def example2_1_approx2 : Fin 2 → MvPowerSeries (Fin 2) ℚ :=
  ![MvPowerSeries.C (-1) + MvPowerSeries.C (3 / 4) * MvPowerSeries.X 0 -
      MvPowerSeries.C (1 / 8) * MvPowerSeries.X 1 +
      MvPowerSeries.C (5 / 64) * MvPowerSeries.X 0 ^ 2 -
      MvPowerSeries.C (1 / 64) * MvPowerSeries.X 0 * MvPowerSeries.X 1 +
      MvPowerSeries.C (1 / 256) * MvPowerSeries.X 1 ^ 2,
    MvPowerSeries.C 3 + MvPowerSeries.C (1 / 4) * MvPowerSeries.X 0 +
      MvPowerSeries.C (1 / 8) * MvPowerSeries.X 1 -
      MvPowerSeries.C (5 / 64) * MvPowerSeries.X 0 ^ 2 +
      MvPowerSeries.C (1 / 64) * MvPowerSeries.X 0 * MvPowerSeries.X 1 -
      MvPowerSeries.C (1 / 256) * MvPowerSeries.X 1 ^ 2]

/-- Definitional expansion of `example2_1_approx2`. -/
theorem example2_1_approx2_def :
    example2_1_approx2 =
      ![MvPowerSeries.C (-1) + MvPowerSeries.C (3 / 4) * MvPowerSeries.X 0 -
          MvPowerSeries.C (1 / 8) * MvPowerSeries.X 1 +
          MvPowerSeries.C (5 / 64) * MvPowerSeries.X 0 ^ 2 -
          MvPowerSeries.C (1 / 64) * MvPowerSeries.X 0 * MvPowerSeries.X 1 +
          MvPowerSeries.C (1 / 256) * MvPowerSeries.X 1 ^ 2,
        MvPowerSeries.C 3 + MvPowerSeries.C (1 / 4) * MvPowerSeries.X 0 +
          MvPowerSeries.C (1 / 8) * MvPowerSeries.X 1 -
          MvPowerSeries.C (5 / 64) * MvPowerSeries.X 0 ^ 2 +
          MvPowerSeries.C (1 / 64) * MvPowerSeries.X 0 * MvPowerSeries.X 1 -
          MvPowerSeries.C (1 / 256) * MvPowerSeries.X 1 ^ 2] := by rfl

/-- First component $v_{1, \le 2}$ of `example2_1_approx2`. -/
@[simp, grind =] theorem example2_1_approx2_zero :
    example2_1_approx2 0 =
      MvPowerSeries.C (-1) + MvPowerSeries.C (3 / 4) * MvPowerSeries.X 0 -
        MvPowerSeries.C (1 / 8) * MvPowerSeries.X 1 +
        MvPowerSeries.C (5 / 64) * MvPowerSeries.X 0 ^ 2 -
        MvPowerSeries.C (1 / 64) * MvPowerSeries.X 0 * MvPowerSeries.X 1 +
        MvPowerSeries.C (1 / 256) * MvPowerSeries.X 1 ^ 2 := by rfl

/-- Second component $v_{2, \le 2}$ of `example2_1_approx2`. -/
@[simp, grind =] theorem example2_1_approx2_one :
    example2_1_approx2 1 =
      MvPowerSeries.C 3 + MvPowerSeries.C (1 / 4) * MvPowerSeries.X 0 +
        MvPowerSeries.C (1 / 8) * MvPowerSeries.X 1 -
        MvPowerSeries.C (5 / 64) * MvPowerSeries.X 0 ^ 2 +
        MvPowerSeries.C (1 / 64) * MvPowerSeries.X 0 * MvPowerSeries.X 1 -
        MvPowerSeries.C (1 / 256) * MvPowerSeries.X 1 ^ 2 := by rfl

/-- The constant coefficient vector of `example2_1_approx2` equals $\alpha = (-1, 3)$. -/
@[simp] theorem constantCoeff_example2_1_approx2 (i : Fin 2) :
    MvPowerSeries.constantCoeff (example2_1_approx2 i) = example2_1_α i := by
  fin_cases i <;> simp

/-- The degree-$2$ expansion `example2_1_approx2` satisfies $p_1(v_{1, \le 2}, v_{2, \le 2},
u_1, u_2) = 0$ identically. -/
theorem example2_1_evalSeries_P0_approx2 :
    evalSeries (example2_1_P 0) example2_1_approx2 = 0 := by
  simp only [example2_1_P_zero, evalSeries_sub, evalSeries_add, evalSeries_X_inl,
    evalSeries_X_inr, evalSeries_C, example2_1_approx2_zero, example2_1_approx2_one]
  have hC : (MvPowerSeries.C (-1 : ℚ) : MvPowerSeries (Fin 2) ℚ) + MvPowerSeries.C 3 -
      MvPowerSeries.C 2 = 0 := by rw [← map_add, ← map_sub]; norm_num
  have hX0 : (MvPowerSeries.C (3 / 4 : ℚ) : MvPowerSeries (Fin 2) ℚ) +
      MvPowerSeries.C (1 / 4) = 1 := by rw [← map_add]; norm_num
  linear_combination hC + (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) * hX0

/-- The degree-$2$ expansion `example2_1_approx2` satisfies $p_2(v_{1, \le 2}, v_{2, \le 2},
u_1, u_2) \equiv 0 \pmod{\langle u_1, u_2 \rangle^3}$, i.e., its residual has order at least $3$
(all terms of total degree $\le 2$ vanish). -/
theorem example2_1_three_le_order_evalSeries_P1_approx2 :
    (3 : ℕ∞) ≤ (evalSeries (example2_1_P 1) example2_1_approx2).order := by
  set U0 : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 0
  set U1 : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 1
  set c : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.C (1 / 256)
  set Q : MvPowerSeries (Fin 2) ℚ :=
    MvPowerSeries.C (5 / 64) * U0 ^ 2 - MvPowerSeries.C (1 / 64) * U0 * U1 + c * U1 ^ 2
  set L : MvPowerSeries (Fin 2) ℚ :=
    MvPowerSeries.C (1 / 2) * U0 - MvPowerSeries.C (1 / 4) * U1 + Q
  have hfact : evalSeries (example2_1_P 1) example2_1_approx2 = L * (MvPowerSeries.C 2 * Q) := by
    have hc : 256 * c = 1 := by
      dsimp [c]; rw [← map_ofNat MvPowerSeries.C 256, ← map_mul, ← map_one MvPowerSeries.C]
      congr 1; norm_num
    have h3_4 : (MvPowerSeries.C (3 / 4 : ℚ) : MvPowerSeries (Fin 2) ℚ) = 192 * c := by
      dsimp [c]; rw [← map_ofNat MvPowerSeries.C 192, ← map_mul]; congr 1; norm_num
    have h1_4 : (MvPowerSeries.C (1 / 4 : ℚ) : MvPowerSeries (Fin 2) ℚ) = 64 * c := by
      dsimp [c]; rw [← map_ofNat MvPowerSeries.C 64, ← map_mul]; congr 1; norm_num
    have h1_2 : (MvPowerSeries.C (1 / 2 : ℚ) : MvPowerSeries (Fin 2) ℚ) = 128 * c := by
      dsimp [c]; rw [← map_ofNat MvPowerSeries.C 128, ← map_mul]; congr 1; norm_num
    have h1_8 : (MvPowerSeries.C (1 / 8 : ℚ) : MvPowerSeries (Fin 2) ℚ) = 32 * c := by
      dsimp [c]; rw [← map_ofNat MvPowerSeries.C 32, ← map_mul]; congr 1; norm_num
    have h5_64 : (MvPowerSeries.C (5 / 64 : ℚ) : MvPowerSeries (Fin 2) ℚ) = 20 * c := by
      dsimp [c]; rw [← map_ofNat MvPowerSeries.C 20, ← map_mul]; congr 1; norm_num
    have h1_64 : (MvPowerSeries.C (1 / 64 : ℚ) : MvPowerSeries (Fin 2) ℚ) = 4 * c := by
      dsimp [c]; rw [← map_ofNat MvPowerSeries.C 4, ← map_mul]; congr 1; norm_num
    have hm1 : (MvPowerSeries.C (-1 : ℚ) : MvPowerSeries (Fin 2) ℚ) = -1 := by
      rw [map_neg, map_one]
    have h3 : (MvPowerSeries.C (3 : ℚ) : MvPowerSeries (Fin 2) ℚ) = 3 := map_ofNat _ 3
    have h2 : (MvPowerSeries.C (2 : ℚ) : MvPowerSeries (Fin 2) ℚ) = 2 := map_ofNat _ 2
    have h10 : (MvPowerSeries.C (10 : ℚ) : MvPowerSeries (Fin 2) ℚ) = 10 := map_ofNat _ 10
    simp only [example2_1_P_one, evalSeries_sub, evalSeries_add, evalSeries_pow,
      evalSeries_X_inl, evalSeries_X_inr, evalSeries_C, example2_1_approx2_zero,
      example2_1_approx2_one, L, Q, U0, U1, c,
      h3_4, h1_4, h1_2, h1_8, h5_64, h1_64, hm1, h3, h2, h10]
    linear_combination (U1 + 8 * (20 * c * U0 ^ 2 - 4 * c * U0 * U1 + c * U1 ^ 2)) * hc
  have hU0 : (1 : ℕ∞) ≤ U0.order :=
    MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (by simp [U0])
  have hU1 : (1 : ℕ∞) ≤ U1.order :=
    MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (by simp [U1])
  have le_order_mul_left : ∀ {k : ℕ∞} (f g : MvPowerSeries (Fin 2) ℚ),
      k ≤ g.order → k ≤ (f * g).order := fun f g hg ↦ by
    simpa using (add_le_add (zero_le : (0 : ℕ∞) ≤ f.order) hg).trans MvPowerSeries.le_order_mul
  have hQ : (2 : ℕ∞) ≤ Q.order := by
    have h00 : (2 : ℕ∞) ≤ (MvPowerSeries.C (5 / 64) * U0 ^ 2).order := by
      rw [sq]; exact le_order_mul_left _ _ ((add_le_add hU0 hU0).trans MvPowerSeries.le_order_mul)
    have h01 : (2 : ℕ∞) ≤ (MvPowerSeries.C (1 / 64) * U0 * U1).order := by
      rw [mul_assoc]
      exact le_order_mul_left _ _ ((add_le_add hU0 hU1).trans MvPowerSeries.le_order_mul)
    have h11 : (2 : ℕ∞) ≤ (c * U1 ^ 2).order := by
      rw [sq]; exact le_order_mul_left _ _ ((add_le_add hU1 hU1).trans MvPowerSeries.le_order_mul)
    exact MvPowerSeries.le_order_add (MvPowerSeries.le_order_sub h00 h01) h11
  have hL : (1 : ℕ∞) ≤ L.order :=
    MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (by simp [L, Q, U0, U1, c])
  rw [hfact]
  exact (add_le_add hL (le_order_mul_left _ _ hQ)).trans MvPowerSeries.le_order_mul

/-- The degree-$2$ polynomial approximation `example2_1_approx2` agrees with the exact formal power
series solution `newtonPowerSeriesSol example2_1_P example2_1_α` up to order at least $3$ (so all
coefficients of total degree $\le 2$ coincide). -/
theorem example2_1_three_le_order_approx2_sub_sol (i : Fin 2) :
    (3 : ℕ∞) ≤
      (example2_1_approx2 i - newtonPowerSeriesSol example2_1_P example2_1_α i).order := by
  refine le_order_sub_sol_of_le_order_evalSeries example2_1_root_at_zero
    example2_1_det_jacobian.2 constantCoeff_example2_1_approx2 (fun j ↦ ?_) i
  fin_cases j
  · rw [Fin.zero_eta, example2_1_evalSeries_P0_approx2]; simp
  · exact example2_1_three_le_order_evalSeries_P1_approx2

/-- For every multi-index $e \in \mathrm{Fin}\, 2 \to_0 \mathbb{N}$ of total degree $\le 2$, the
coefficient of $\mathbf{u}^e$ in the unique solution
`newtonPowerSeriesSol example2_1_P example2_1_α` equals the coefficient of $\mathbf{u}^e$ in
`example2_1_approx2`. -/
theorem example2_1_coeff_sol_eq_coeff_approx2 (i : Fin 2) {e : Fin 2 →₀ ℕ}
    (he : e.degree ≤ 2) :
    MvPowerSeries.coeff e (newtonPowerSeriesSol example2_1_P example2_1_α i) =
      MvPowerSeries.coeff e (example2_1_approx2 i) := by
  have hzero :
      MvPowerSeries.coeff e
        (example2_1_approx2 i - newtonPowerSeriesSol example2_1_P example2_1_α i) = 0 :=
    MvPowerSeries.coeff_of_lt_order
      (lt_of_lt_of_le (by exact_mod_cast (by omega : e.degree < 3))
        (example2_1_three_le_order_approx2_sub_sol i))
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero.symm

/-- **Source erratum witness for $k = 0$**: at $k = 0$ on the worked example system
`example2_1_P`, $p_1(\mathbf{v}^{(0)}, \mathbf{u}) = -u_1$ has coefficient $-1 \neq 0$ at the
degree-$1$ monomial $u_1$ (`Finsupp.single 0 1`, of total degree $1 \le 2^0$), so the
degree-$\le 2^0$ truncation of $p_1(\mathbf{v}^{(0)}, \mathbf{u})$ is nonzero. -/
theorem errata_lemma2_2_k0_degree_one_nonzero :
    (Finsupp.single (0 : Fin 2) 1).degree ≤ 2 ^ 0 ∧
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1)
        (evalSeries (example2_1_P 0) (newtonLiftSeq example2_1_P example2_1_α 0)) = -1 ∧
      MvPowerSeries.truncTotal (2 ^ 0 + 1)
        (evalSeries (example2_1_P 0) (newtonLiftSeq example2_1_P example2_1_α 0)) ≠ 0 := by
  set e : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) 1
  have hdeg : e.degree = 1 := by simp [e, Finsupp.degree_single]
  have he0 : e ≠ 0 := by intro h; have hd := congrArg Finsupp.degree h; simp [hdeg] at hd
  have hcoeff : MvPowerSeries.coeff e
      (evalSeries (example2_1_P 0) (newtonLiftSeq example2_1_P example2_1_α 0)) = -1 := by
    simp [example2_1_P_zero, example2_1_α_zero, example2_1_α_one,
      MvPowerSeries.coeff_C, MvPowerSeries.coeff_one, MvPowerSeries.coeff_X, he0, e]
  refine ⟨by omega, hcoeff, fun htrunc ↦ ?_⟩
  have hc := congrArg (fun p ↦ p.coeff e) htrunc
  simp only [MvPowerSeries.coeff_truncTotal _ (by omega : e.degree < 2 ^ 0 + 1),
    hcoeff, AddMonoidAlgebra.coeff_zero] at hc
  norm_num at hc

/-- Explicit closed form of the first Newton-Hensel iterate $\mathbf{v}^{(1)}$ on the worked
example: $v^{(1)}_1 = -1 + \frac{3}{4} u_1 - \frac{1}{8} u_2$ and
$v^{(1)}_2 = 3 + \frac{1}{4} u_1 + \frac{1}{8} u_2$. -/
theorem example2_1_newtonLiftSeq_one :
    newtonLiftSeq example2_1_P example2_1_α 1 =
      ![MvPowerSeries.C (-1) + MvPowerSeries.C (3 / 4) * MvPowerSeries.X 0 -
          MvPowerSeries.C (1 / 8) * MvPowerSeries.X 1,
        MvPowerSeries.C 3 + MvPowerSeries.C (1 / 4) * MvPowerSeries.X 0 +
          MvPowerSeries.C (1 / 8) * MvPowerSeries.X 1] := by
  set v0 := newtonLiftSeq example2_1_P example2_1_α 0
  set v1 := newtonLiftSeq example2_1_P example2_1_α 1
  set w : Fin 2 → MvPowerSeries (Fin 2) ℚ :=
    ![MvPowerSeries.C (-1) + MvPowerSeries.C (3 / 4) * MvPowerSeries.X 0 -
        MvPowerSeries.C (1 / 8) * MvPowerSeries.X 1,
      MvPowerSeries.C 3 + MvPowerSeries.C (1 / 4) * MvPowerSeries.X 0 +
        MvPowerSeries.C (1 / 8) * MvPowerSeries.X 1]
  have hdet0 : IsUnit (jacobianXSeries example2_1_P v0).det :=
    isUnit_det_jacobianXSeries_newtonLiftSeq example2_1_root_at_zero example2_1_det_jacobian.2 0
  have hv1 : (jacobianXSeries example2_1_P v0).mulVec (v1 - v0) =
      -evalSeriesVec example2_1_P v0 := by
    rw [newtonLiftSeq_succ_sub, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet0, Matrix.one_mulVec]
  have hJ0 : jacobianXSeries example2_1_P v0 = !![(1 : MvPowerSeries (Fin 2) ℚ), 1; -2, 6] := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [jacobianXSeries_apply, example2_1_P, v0, example2_1_α,
        MvPolynomial.pderiv_X, sq, map_ofNat MvPowerSeries.C 3] <;>
      norm_num
  have hw : (jacobianXSeries example2_1_P v0).mulVec (w - v0) =
      -evalSeriesVec example2_1_P v0 := by
    set c : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.C (1 / 8)
    have hc : 8 * c = 1 := by
      dsimp [c]; rw [← map_ofNat MvPowerSeries.C 8, ← map_mul, ← map_one MvPowerSeries.C]
      congr 1; norm_num
    have h3_4 : (MvPowerSeries.C (3 / 4 : ℚ) : MvPowerSeries (Fin 2) ℚ) = 6 * c := by
      dsimp [c]; rw [← map_ofNat MvPowerSeries.C 6, ← map_mul]; congr 1; norm_num
    have h1_4 : (MvPowerSeries.C (1 / 4 : ℚ) : MvPowerSeries (Fin 2) ℚ) = 2 * c := by
      dsimp [c]; rw [← map_ofNat MvPowerSeries.C 2, ← map_mul]; congr 1; norm_num
    have hm1 : (MvPowerSeries.C (-1 : ℚ) : MvPowerSeries (Fin 2) ℚ) = -1 := by
      rw [map_neg, map_one]
    have h2 : (MvPowerSeries.C (2 : ℚ) : MvPowerSeries (Fin 2) ℚ) = 2 := map_ofNat _ 2
    have h3 : (MvPowerSeries.C (3 : ℚ) : MvPowerSeries (Fin 2) ℚ) = 3 := map_ofNat _ 3
    have h10 : (MvPowerSeries.C (10 : ℚ) : MvPowerSeries (Fin 2) ℚ) = 10 := map_ofNat _ 10
    rw [hJ0]; funext i; fin_cases i
    · rw [Fin.zero_eta]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Pi.sub_apply, Pi.neg_apply, evalSeriesVec_apply, example2_1_P_zero,
        evalSeries_sub, evalSeries_add, evalSeries_X_inl, evalSeries_X_inr, evalSeries_C,
        w, v0, newtonLiftSeq_zero_apply, example2_1_α_zero, example2_1_α_one,
        h3_4, h1_4, c, hm1, h2, h3]
      linear_combination (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℚ) * hc
    · rw [Fin.mk_one]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Pi.sub_apply, Pi.neg_apply, evalSeriesVec_apply, example2_1_P_one,
        evalSeries_sub, evalSeries_add, evalSeries_pow, evalSeries_X_inl, evalSeries_X_inr,
        evalSeries_C, w, v0, newtonLiftSeq_zero_apply, example2_1_α_zero, example2_1_α_one,
        h3_4, h1_4, c, hm1, h3, h10]
      linear_combination (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℚ) * hc
  have hsub_eq : v1 - v0 = w - v0 := by
    calc
      v1 - v0 = (jacobianXSeries example2_1_P v0)⁻¹.mulVec
          ((jacobianXSeries example2_1_P v0).mulVec (v1 - v0)) := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet0, Matrix.one_mulVec]
      _ = (jacobianXSeries example2_1_P v0)⁻¹.mulVec
          ((jacobianXSeries example2_1_P v0).mulVec (w - v0)) := by rw [hv1, hw]
      _ = w - v0 := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet0, Matrix.one_mulVec]
  exact sub_left_inj.mp hsub_eq

/-- **Source erratum witness for $\delta = 2$ and $\lceil \log_2(\delta) \rceil = 1$**: at
$\delta = 2$, $\lceil \log_2(2) \rceil = 1$, and for the degree-$2$ monomial $u_1^2$
(`Finsupp.single 0 2`, of total degree $2 \le \delta$), the coefficient of $u_1^2$ in
`liftingAlgRaw example2_1_P example2_1_α 2 0` ($\mathbf{v}^{(1)}_1$) is $0$, whereas in the unique
solution `newtonPowerSeriesSol example2_1_P example2_1_α 0` (and in `liftingAlg example2_1_P
example2_1_α 2 0` at $k = \lceil \log_2(2 + 1) \rceil = 2$) it is $5/64 \neq 0$. -/
theorem errata_prop2_1_delta2_clog_one_degree_two_mismatch :
    Nat.clog 2 2 = 1 ∧
      (Finsupp.single (0 : Fin 2) 2).degree = 2 ∧
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 2)
        (liftingAlgRaw example2_1_P example2_1_α 2 0) = 0 ∧
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 2)
        (newtonPowerSeriesSol example2_1_P example2_1_α 0) = 5 / 64 ∧
      MvPowerSeries.truncTotal (2 + 1) (liftingAlgRaw example2_1_P example2_1_α 2 0) ≠
        MvPowerSeries.truncTotal (2 + 1) (newtonPowerSeriesSol example2_1_P example2_1_α 0) := by
  set e : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) 2
  have hclog : Nat.clog 2 2 = 1 := by decide
  have hdeg : e.degree = 2 := by simp [e, Finsupp.degree_single]
  have he0 : e ≠ 0 := by intro h; have hd := congrArg Finsupp.degree h; simp [hdeg] at hd
  have heX0 : e ≠ Finsupp.single (0 : Fin 2) 1 := by
    intro h; have hd := congrArg Finsupp.degree h; simp [hdeg, Finsupp.degree_single] at hd
  have heX1 : e ≠ Finsupp.single (1 : Fin 2) 1 := by
    intro h; have hd := congrArg Finsupp.degree h; simp [hdeg, Finsupp.degree_single] at hd
  have hraw : MvPowerSeries.coeff e (liftingAlgRaw example2_1_P example2_1_α 2 0) = 0 := by
    rw [liftingAlgRaw_apply, hclog, example2_1_newtonLiftSeq_one]
    simp [MvPowerSeries.coeff_one, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X,
      he0, heX0, heX1]
  have hsol :
      MvPowerSeries.coeff e (newtonPowerSeriesSol example2_1_P example2_1_α 0) = 5 / 64 := by
    rw [example2_1_coeff_sol_eq_coeff_approx2 0 (by omega), example2_1_approx2_zero]
    have heX1_2 : e ≠ Finsupp.single (1 : Fin 2) 2 := by
      intro h; have h0 := congrFun (congrArg DFunLike.coe h) (0 : Fin 2); simp [e] at h0
    have hX01 : MvPowerSeries.coeff e
        (MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2) :
          MvPowerSeries (Fin 2) ℚ) = 0 := by
      rw [MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [MvPowerSeries.coeff_X, MvPowerSeries.coeff_X]
      split_ifs with h1 h2
      · rw [Finset.mem_antidiagonal, h1, h2] at hp
        have h0 := congrFun (congrArg DFunLike.coe hp) (1 : Fin 2); simp [e] at h0
      · exact mul_zero _
      · exact zero_mul _
      · exact mul_zero _
    simp [MvPowerSeries.coeff_one, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X,
      MvPowerSeries.coeff_X_pow, mul_assoc, hX01, he0, heX0, heX1, heX1_2, e]
  refine ⟨hclog, hdeg, hraw, hsol, fun htrunc ↦ ?_⟩
  have hc := congrArg (fun p ↦ p.coeff e) htrunc
  simp only [MvPowerSeries.coeff_truncTotal _ (by omega : e.degree < 2 + 1), hraw, hsol] at hc
  norm_num at hc

/-- The partial Jacobian matrix $\mathrm{Jac}_{\mathbf{x}}(P)(-1, 3, 0, 0)$ of `example2_1_P`
has full rank $2$. -/
theorem example2_1_rank_jacobian :
    (jacobianXAtZero example2_1_P example2_1_α).rank = 2 := by
  have hsurj : (jacobianXAtZero example2_1_P example2_1_α).mulVec.Surjective :=
    Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
      ⟨(jacobianXAtZero example2_1_P example2_1_α)⁻¹,
        Matrix.mul_nonsing_inv _ example2_1_det_jacobian.2⟩
  simpa using Matrix.mulVec_surjective_iff_rank_eq_card.mp hsurj

/-- A concrete $8$-gate division-free straight-line program over $\mathbb{Q}$ in $2 + 2$ variables
computing the reindexed bivariate lifting system `systemPolyRename example2_1_P`:
nodes $4, 5, 6$ compute $x_1 + x_2$, $x_1 + x_2 - u_1$, and $x_1 + x_2 - u_1 - 2$, while nodes
$7, 8, 9, 10, 11$ compute $x_1^2$, $x_2^2$, $x_1^2 + x_2^2$, $x_1^2 + x_2^2 - u_2$, and
$x_1^2 + x_2^2 - u_2 - 10$. -/
def example2_1_γ : StraightLineProgram ℚ (2 + 2) 8 :=
  ((((((((Computability.StraightLineProgram.nil.snoc
    (.binaryOp .add ⟨0, by omega⟩ ⟨1, by omega⟩)).snoc
    (.binaryOp .sub ⟨4, by omega⟩ ⟨2, by omega⟩)).snoc
    (.scalarOp .add (-2) ⟨5, by omega⟩)).snoc
    (.binaryOp .mul ⟨0, by omega⟩ ⟨0, by omega⟩)).snoc
    (.binaryOp .mul ⟨1, by omega⟩ ⟨1, by omega⟩)).snoc
    (.binaryOp .add ⟨7, by omega⟩ ⟨8, by omega⟩)).snoc
    (.binaryOp .sub ⟨9, by omega⟩ ⟨3, by omega⟩)).snoc
    (.scalarOp .add (-10) ⟨10, by omega⟩))

/-- Definitional expansion of `example2_1_γ`. -/
theorem example2_1_γ_def :
    example2_1_γ =
      ((((((((Computability.StraightLineProgram.nil.snoc
        (.binaryOp .add ⟨0, by omega⟩ ⟨1, by omega⟩)).snoc
        (.binaryOp .sub ⟨4, by omega⟩ ⟨2, by omega⟩)).snoc
        (.scalarOp .add (-2) ⟨5, by omega⟩)).snoc
        (.binaryOp .mul ⟨0, by omega⟩ ⟨0, by omega⟩)).snoc
        (.binaryOp .mul ⟨1, by omega⟩ ⟨1, by omega⟩)).snoc
        (.binaryOp .add ⟨7, by omega⟩ ⟨8, by omega⟩)).snoc
        (.binaryOp .sub ⟨9, by omega⟩ ⟨3, by omega⟩)).snoc
        (.scalarOp .add (-10) ⟨10, by omega⟩)) := by rfl

private theorem polyNodes_snoc_lt {K : Type*} [CommRing K] {n L : ℕ}
    (prog : StraightLineProgram K n L) (instr : Computability.SLPInstr K (n + L))
    (k : ℕ) (hk : k < n + L) (hk' : k < n + (L + 1) := by omega) :
    (prog.snoc instr).polyNodes ⟨k, hk'⟩ = prog.polyNodes ⟨k, hk⟩ :=
  prog.polyNodes_snoc_castLE instr ⟨k, hk⟩

private theorem polyNodes_snoc_eq {K : Type*} [CommRing K] {n L : ℕ}
    (prog : StraightLineProgram K n L) (instr : Computability.SLPInstr K (n + L))
    (k : ℕ) (hk : k = n + L) (hk' : k < n + (L + 1) := by omega) :
    (prog.snoc instr).polyNodes ⟨k, hk'⟩ = instr.eval prog.polyNodes := by
  subst hk
  rw [← Computability.StraightLineProgram.lastIdx_def n L,
    Computability.StraightLineProgram.polyNodes_snoc_last]

/-- The $8$-gate straight-line program `example2_1_γ` computes the bivariate polynomial system
`systemPolyRename example2_1_P` (at node indices $6$ and $11$). -/
theorem example2_1_γ_computesFamily :
    example2_1_γ.ComputesFamily (systemPolyRename example2_1_P) := by
  rw [Computability.StraightLineProgram.computesFamily_iff]
  intro i
  rw [Computability.StraightLineProgram.computesPoly_iff]
  fin_cases i
  · refine ⟨⟨6, by omega⟩, ?_⟩
    dsimp only
    rw [example2_1_γ_def,
      polyNodes_snoc_lt _ _ 6 (by omega), polyNodes_snoc_lt _ _ 6 (by omega),
      polyNodes_snoc_lt _ _ 6 (by omega), polyNodes_snoc_lt _ _ 6 (by omega),
      polyNodes_snoc_lt _ _ 6 (by omega), polyNodes_snoc_eq _ _ 6 (by omega),
      Computability.SLPInstr.eval_scalarOp, Computability.ArithOp.eval_add,
      polyNodes_snoc_eq _ _ 5 (by omega),
      Computability.SLPInstr.eval_binaryOp, Computability.ArithOp.eval_sub,
      polyNodes_snoc_lt _ _ 2 (by omega), polyNodes_snoc_eq _ _ 4 (by omega),
      Computability.SLPInstr.eval_binaryOp, Computability.ArithOp.eval_add,
      Computability.StraightLineProgram.polyNodes_nil,
      Computability.StraightLineProgram.polyNodes_nil,
      Computability.StraightLineProgram.polyNodes_nil,
      MvPolynomial.algebraMap_eq, systemPolyRename_apply]
    rw [show (⟨0, by omega⟩ : Fin 2) = 0 from rfl, example2_1_P_zero]
    simp only [map_sub, map_add, MvPolynomial.rename_X, MvPolynomial.rename_C,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
    have h2 : (MvPolynomial.C (-2 : ℚ) : MvPolynomial (Fin (2 + 2)) ℚ) = -MvPolynomial.C 2 :=
      map_neg MvPolynomial.C 2
    rw [h2]
    change -(MvPolynomial.C (2 : ℚ) : MvPolynomial (Fin (2 + 2)) ℚ) +
        (MvPolynomial.X 0 + MvPolynomial.X 1 - MvPolynomial.X 2) =
      MvPolynomial.X 0 + MvPolynomial.X 1 - MvPolynomial.X 2 - MvPolynomial.C 2
    ring
  · refine ⟨⟨11, by omega⟩, ?_⟩
    dsimp only
    rw [example2_1_γ_def,
      polyNodes_snoc_eq _ _ 11 (by omega),
      Computability.SLPInstr.eval_scalarOp, Computability.ArithOp.eval_add,
      polyNodes_snoc_eq _ _ 10 (by omega),
      Computability.SLPInstr.eval_binaryOp, Computability.ArithOp.eval_sub,
      polyNodes_snoc_lt _ _ 3 (by omega), polyNodes_snoc_lt _ _ 3 (by omega),
      polyNodes_snoc_lt _ _ 3 (by omega), polyNodes_snoc_lt _ _ 3 (by omega),
      polyNodes_snoc_lt _ _ 3 (by omega), polyNodes_snoc_lt _ _ 3 (by omega),
      polyNodes_snoc_eq _ _ 9 (by omega),
      Computability.SLPInstr.eval_binaryOp, Computability.ArithOp.eval_add,
      polyNodes_snoc_lt _ _ 7 (by omega), polyNodes_snoc_eq _ _ 8 (by omega),
      Computability.SLPInstr.eval_binaryOp, Computability.ArithOp.eval_mul,
      polyNodes_snoc_lt _ _ 1 (by omega), polyNodes_snoc_lt _ _ 1 (by omega),
      polyNodes_snoc_lt _ _ 1 (by omega), polyNodes_snoc_lt _ _ 1 (by omega),
      polyNodes_snoc_eq _ _ 7 (by omega),
      Computability.SLPInstr.eval_binaryOp, Computability.ArithOp.eval_mul,
      polyNodes_snoc_lt _ _ 0 (by omega), polyNodes_snoc_lt _ _ 0 (by omega),
      polyNodes_snoc_lt _ _ 0 (by omega),
      Computability.StraightLineProgram.polyNodes_nil,
      Computability.StraightLineProgram.polyNodes_nil,
      Computability.StraightLineProgram.polyNodes_nil,
      MvPolynomial.algebraMap_eq, systemPolyRename_apply]
    rw [show (⟨1, by omega⟩ : Fin 2) = 1 from rfl, example2_1_P_one]
    simp only [map_sub, map_add, map_pow, MvPolynomial.rename_X, MvPolynomial.rename_C,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
    have h10 : (MvPolynomial.C (-10 : ℚ) : MvPolynomial (Fin (2 + 2)) ℚ) = -MvPolynomial.C 10 :=
      map_neg MvPolynomial.C 10
    rw [h10]
    change -(MvPolynomial.C (10 : ℚ) : MvPolynomial (Fin (2 + 2)) ℚ) +
        (MvPolynomial.X 0 * MvPolynomial.X 0 + MvPolynomial.X 1 * MvPolynomial.X 1 -
          MvPolynomial.X 3) =
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - MvPolynomial.X 3 - MvPolynomial.C 10
    ring

/-- **Joint non-vacuity witness for Proposition 2.1 and circuit-grounded Proposition 2.1**:
instantiates both `proposition_2_1` and `proposition_2_1_circuit` on the concrete bivariate
system `example2_1_P`, base root `example2_1_α`, $8$-gate straight-line program `example2_1_γ`,
and Kronecker series multiplication cost model `kroneckerSeriesMulCostModel`. -/
theorem example2_1_proposition_2_1 :
    (∃! v : Fin 2 → MvPowerSeries (Fin 2) ℚ,
      (∀ i, MvPowerSeries.constantCoeff (v i) = example2_1_α i) ∧
        (∀ i, evalSeries (example2_1_P i) v = 0)) ∧
      (∀ (δ : ℕ) (i : Fin 2),
        liftingAlg example2_1_P example2_1_α δ i =
          MvPowerSeries.truncTotal (δ + 1) (newtonPowerSeriesSol example2_1_P example2_1_α i) ∧
        MvPowerSeries.truncTotal δ (liftingAlgRaw example2_1_P example2_1_α δ i) =
          MvPowerSeries.truncTotal δ (newtonPowerSeriesSol example2_1_P example2_1_α i)) ∧
      (∃ (L' : ℕ) (_ : L' ≤ 12 * (2 * 8 + 2 ^ 4))
        (γ' : StraightLineProgram ℚ (2 + 2) L') (detIdx : Fin (2 + 2 + L'))
        (adjMulIdx : Fin 2 → Fin (2 + 2 + L')),
        (∀ k : ℕ, L' * kroneckerSeriesMulCostModel.M (2 ^ (k + 1)) 2 ≤
          12 * liftingStepCost 2 8 2 kroneckerSeriesMulCostModel.M k) ∧
        (∀ δ : ℕ, liftingCircuitTruncatedCost L' 2 kroneckerSeriesMulCostModel.M δ ≤
          12 * liftingTruncatedCost 2 8 2 kroneckerSeriesMulCostModel.M δ) ∧
        ∀ w : Fin 2 → MvPowerSeries (Fin 2) ℚ,
          γ'.evalNodes (seriesInputVec w) detIdx = (jacobianXSeries example2_1_P w).det ∧
          (∀ i : Fin 2, γ'.evalNodes (seriesInputVec w) (adjMulIdx i) =
            ((jacobianXSeries example2_1_P w).adjugate *ᵥ evalSeriesVec example2_1_P w) i) ∧
          (∀ (hUnit : IsUnit (jacobianXSeries example2_1_P w).det) (i : Fin 2),
            newtonHenselStep example2_1_P w i =
              w i - ((hUnit.unit⁻¹ : (MvPowerSeries (Fin 2) ℚ)ˣ) : MvPowerSeries (Fin 2) ℚ) *
                γ'.evalNodes (seriesInputVec w) (adjMulIdx i))) ∧
      IsSoftONat
        (fun p : ℕ × ℕ × ℕ+ × ℕ ↦
          liftingTruncatedCost p.1 p.2.1 p.2.2.1.val kroneckerSeriesMulCostModel.M p.2.2.2)
        (fun p : ℕ × ℕ × ℕ+ × ℕ ↦
          (p.1 * p.2.1 + p.1 ^ 4) * kroneckerSeriesMulCostModel.M (max 1 p.2.2.2) p.2.2.1.val) ∧
      IsSoftONat
        (fun p : { q : ℕ × ℕ × ℕ × ℕ+ × ℕ // q.2.2.1 ≤ 12 * (q.1 * q.2.1 + q.1 ^ 4) } ↦
          liftingCircuitTruncatedCost p.1.2.2.1 p.1.2.2.2.1.val kroneckerSeriesMulCostModel.M
            p.1.2.2.2.2)
        (fun p : { q : ℕ × ℕ × ℕ × ℕ+ × ℕ // q.2.2.1 ≤ 12 * (q.1 * q.2.1 + q.1 ^ 4) } ↦
          (p.1.1 * p.1.2.1 + p.1.1 ^ 4) *
            kroneckerSeriesMulCostModel.M (max 1 p.1.2.2.2.2) p.1.2.2.2.1.val) := by
  have hP_pt : ∀ i : Fin 2,
      MvPolynomial.map (algebraMap ℚ ℚ) (example2_1_P i) = example2_1_P i :=
    fun i ↦ MvPolynomial.map_id (example2_1_P i)
  have hP_map := funext hP_pt
  have hroot : ∀ i : Fin 2,
      evalAtZeroU (MvPolynomial.map (algebraMap ℚ ℚ) (example2_1_P i)) example2_1_α = 0 := by
    intro i
    rw [hP_pt i]
    exact example2_1_root_at_zero i
  have hrank : (jacobianXAtZero
      (fun i : Fin 2 ↦ MvPolynomial.map (algebraMap ℚ ℚ) (example2_1_P i))
      example2_1_α).rank = 2 := by
    rw [hP_map]
    exact example2_1_rank_jacobian
  have hprop := proposition_2_1 example2_1_P example2_1_α hroot hrank
    kroneckerSeriesMulCostModel kroneckerSeriesMulCostModel_ge_deg
  have hcirc := proposition_2_1_circuit (by decide : 0 < 2) example2_1_P example2_1_γ
    example2_1_γ_computesFamily example2_1_α hroot hrank
    kroneckerSeriesMulCostModel kroneckerSeriesMulCostModel_ge_deg
  dsimp only at hprop hcirc
  simp only [hP_pt] at hprop hcirc
  rcases hprop with ⟨huniq, htrunc, hsoft⟩
  rcases hcirc with ⟨_, _, ⟨L', hL', γ', detIdx, adjMulIdx, hstep, htrcost, _, heval⟩, _,
    hsoft_circ⟩
  exact ⟨huniq, htrunc, ⟨L', hL', γ', detIdx, adjMulIdx, hstep, htrcost, heval⟩, hsoft,
    hsoft_circ⟩

end Example2_1

end Papers.arxiv_2504_21708
