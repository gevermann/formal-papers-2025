module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szymon Pliś, Emil Zak, "Quantum Discrete
   Variable Representations", arXiv:2504.15841, https://arxiv.org/abs/2504.15841. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian Discrete Variable Representations (Section 2 and Appendix A)

Formalizes the core theory of Gaussian Discrete Variable Representations (DVRs) from
Section 2 (`sec:gaussian-dvr`) and Appendix A (`sec:AppendixA`) of arXiv:2504.15841
("Quantum Discrete Variable Representations" by Szymon Pliś and Emil Zak).

## Main definitions

- `OrthogonalPolySystem`: an orthogonal polynomial family `{p_n}` with respect to a Borel
  measure `μ` on `ℝ`, with exact degree `n`, polynomial integrability, positive `L²(μ)`
  norms, and pairwise orthogonality.
- `GaussianQuadrature`: an `N`-point Gaussian quadrature rule `(x_k, w_k)` with positive
  weights at the `N` distinct roots of `p_N`, exact for all polynomials of degree `≤ 2N - 1`.
- `dvrMatrix`: the Gaussian DVR transformation matrix `T_{pq} = N_q √(w_p) p_q(x_p)`
  (eq. `eq:dvr-definition`).
- `dvrBasisFunction`: localized DVR basis functions `d_l(x) = ∑_q T_{lq} φ_q(x)`.
- `positionVBRMatrix`, `positionDVRMatrix`, `potentialDVRMatrix`: VBR/DVR operator matrices.
- `multiDimDVRMatrix`: `D`-dimensional direct-product DVR transformation matrix.

## Main results

- `GaussianQuadrature.weight_eq`: exact Christoffel–Darboux quadrature weight identity
  `w_k = (k_N / k_{N-1}) * ‖p_{N-1}‖²_{L²(μ)} / (p_N'(x_k) p_{N-1}(x_k))` (repairing the
  missing square on `‖p_{N-1}‖_{L²(μ)}` in `main.tex:78`).
- `dvrMatrix_mem_orthogonalGroup` & `dvrMatrix_complex_mem_unitaryGroup`: orthogonality
  and unitarity of the FBR-to-DVR matrix `T` (`main.tex:111-112`).
- `dvrMatrix_recurrence`: three-term column recurrence `eq:dvr-recurrence` from
  `eq:three-term`.
- `dvrBasisFunction_eval_node`: localization / Kronecker-delta property
  `d_l(x_k) = √(ω(x_k) / w_l) δ_{lk}` (`main.tex:104-109`).
- `dvrMatrix_parity_symmetry`: parity symmetry `T_{p, q} = (-1)^q T_{N - 1 - p, q}` for
  symmetric polynomial systems (`main.tex:314`, with 0-indexed `N - 1 - p`).
- `potentialDVR_eq_diagonal`: diagonal form `V^{DVR}_{ij} = V(x_i) δ_{ij}` (`eq:dvrkey`).
- `positionVBR_eq_dvr_conj`, `positionDVR_eq_diagonal`, `positionVBR_tridiagonal`,
  `positionVBR_mulVec_row`: Golub–Welsch diagonalization of the tridiagonal position
  operator `X^{VBR}` by `T` (`X`, `X1`).
- `schrodinger_fbr_iff_dvr` & `multiDim_schrodinger_fbr_iff_dvr`: exact 1D and
  `D`-dimensional FBR-to-DVR Schrödinger equation transformations (`eq:FBR1DSE`,
  `eq:DVR1DSE`, `eq:FBRDDSE`).
-/

public section

namespace Papers.arxiv_2504_15841

open MeasureTheory Polynomial Matrix BigOperators
open scoped Kronecker

/-- An orthogonal polynomial system `{p_n}_{n ≥ 0}` with respect to a Borel measure `μ` on `ℝ`. -/
structure OrthogonalPolySystem (μ : Measure ℝ) where
  /-- The degree-`n` orthogonal polynomial `p_n ∈ ℝ[X]`. -/
  poly : ℕ → ℝ[X]
  /-- Each polynomial `p_n` has exact degree `n`. -/
  natDegree_eq : ∀ n, (poly n).natDegree = n
  /-- Every real polynomial is integrable with respect to `μ`. -/
  integrable_poly : ∀ f : ℝ[X], Integrable (fun x ↦ f.eval x) μ
  /-- Each `p_n` has strictly positive squared `L²(μ)` norm. -/
  normSq_pos : ∀ n, 0 < ∫ x, (poly n).eval x * (poly n).eval x ∂μ
  /-- Distinct polynomials are orthogonal in `L²(μ)`. -/
  orthogonal : ∀ {m n}, m ≠ n → ∫ x, (poly m).eval x * (poly n).eval x ∂μ = 0

/-- An `N`-point Gaussian quadrature rule associated to an orthogonal polynomial system `S`. -/
structure GaussianQuadrature {μ : Measure ℝ} (S : OrthogonalPolySystem μ) (N : ℕ) where
  /-- The `N` quadrature nodes `x_0, ..., x_{N-1}`. -/
  node : Fin N → ℝ
  /-- The `N` positive quadrature weights `w_0, ..., w_{N-1}`. -/
  weight : Fin N → ℝ
  /-- Every quadrature weight is strictly positive. -/
  weight_pos : ∀ k, 0 < weight k
  /-- The quadrature nodes are pairwise distinct. -/
  node_inj : Function.Injective node
  /-- Each quadrature node is a root of the degree-`N` orthogonal polynomial `p_N`. -/
  isRoot_node : ∀ k, (S.poly N).IsRoot (node k)
  /-- Exactness of the quadrature rule for all polynomials of degree at most `2N - 1`. -/
  quadrature_exact : ∀ f : ℝ[X], f.natDegree ≤ 2 * N - 1 →
    ∫ x, f.eval x ∂μ = ∑ k : Fin N, weight k * f.eval (node k)

namespace OrthogonalPolySystem

variable {μ : Measure ℝ} (S : OrthogonalPolySystem μ)

/-- The squared `L²(μ)` norm `‖p_n‖²_{L²(μ)} = ∫ p_n(x)² dμ(x)`. -/
noncomputable def normSq (n : ℕ) : ℝ :=
  ∫ x, (S.poly n).eval x * (S.poly n).eval x ∂μ

/-- The `L²(μ)` norm `‖p_n‖_{L²(μ)} = √(∫ p_n(x)² dμ(x))`. -/
noncomputable def l2Norm (n : ℕ) : ℝ :=
  Real.sqrt (S.normSq n)

/-- The normalization constant `N_q = ‖p_q‖_{L²(μ)}⁻¹` (`main.tex:73`). -/
noncomputable def normConst (n : ℕ) : ℝ :=
  (S.l2Norm n)⁻¹

/-- `‖p_n‖²_{L²(μ)} > 0`. -/
theorem normSq_pos' (n : ℕ) : 0 < S.normSq n := S.normSq_pos n

/-- `‖p_n‖_{L²(μ)} > 0`. -/
theorem l2Norm_pos (n : ℕ) : 0 < S.l2Norm n :=
  Real.sqrt_pos.mpr (S.normSq_pos' n)

/-- `N_n > 0`. -/
theorem normConst_pos (n : ℕ) : 0 < S.normConst n :=
  inv_pos.mpr (S.l2Norm_pos n)

/-- `N_n ≠ 0`. -/
theorem normConst_ne_zero (n : ℕ) : S.normConst n ≠ 0 :=
  (S.normConst_pos n).ne'

/-- `N_n² * ‖p_n‖²_{L²(μ)} = 1`. -/
theorem normConst_sq_mul_normSq (n : ℕ) : S.normConst n ^ 2 * S.normSq n = 1 := by
  have hpos : 0 < S.normSq n := S.normSq_pos' n
  simp only [normConst, l2Norm, inv_pow]
  rw [Real.sq_sqrt hpos.le]
  exact inv_mul_cancel₀ hpos.ne'

/-- Explicit integral formula for `S.normSq n`. -/
theorem normSq_eq_integral (n : ℕ) :
    S.normSq n = ∫ x, (S.poly n).eval x * (S.poly n).eval x ∂μ := by rfl

/-- Explicit inverse-square-root formula for `S.normConst n`. -/
theorem normConst_eq_inv_sqrt (n : ℕ) :
    S.normConst n = (Real.sqrt (∫ x, (S.poly n).eval x * (S.poly n).eval x ∂μ))⁻¹ := by rfl

/-- Every orthogonal polynomial `p_n` is nonzero. -/
theorem poly_ne_zero (n : ℕ) : S.poly n ≠ 0 := by
  intro h
  have hpos := S.normSq_pos n
  simp [h] at hpos

/-- Every orthogonal polynomial `p_n` has nonzero leading coefficient. -/
theorem leadingCoeff_ne_zero (n : ℕ) : (S.poly n).leadingCoeff ≠ 0 :=
  Polynomial.leadingCoeff_ne_zero.mpr (S.poly_ne_zero n)

/-- Every polynomial of degree strictly less than `n` is orthogonal to `p_n` in `L²(μ)`. -/
theorem integral_mul_poly_eq_zero_of_natDegree_lt {n : ℕ} {f : ℝ[X]}
    (hf : f.natDegree < n) :
    ∫ x, f.eval x * (S.poly n).eval x ∂μ = 0 := by
  induction hd : f.natDegree using Nat.strong_induction_on generalizing f with
  | ind d ih =>
    by_cases hf0 : f = 0
    · simp [hf0]
    · set c : ℝ := f.leadingCoeff / (S.poly d).leadingCoeff
      set r : ℝ[X] := f - C c * S.poly d
      have hdeg_cd : (C c * S.poly d).natDegree = d := by
        have hc : c ≠ 0 := div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf0)
          (S.leadingCoeff_ne_zero d)
        rw [Polynomial.natDegree_C_mul hc, S.natDegree_eq d]
      have hf_c : f.coeff d = f.leadingCoeff := by
        rw [← hd]
        exact Polynomial.coeff_natDegree (p := f)
      have hp_c : (S.poly d).coeff d = (S.poly d).leadingCoeff := by
        simpa only [S.natDegree_eq d] using Polynomial.coeff_natDegree (p := S.poly d)
      have hlead_eq : f.coeff d = (C c * S.poly d).coeff d := by
        rw [Polynomial.coeff_C_mul, hf_c, hp_c]
        exact (div_mul_cancel₀ _ (S.leadingCoeff_ne_zero d)).symm
      have hr_zero_or_lt : r = 0 ∨ r.natDegree < d := by
        by_cases hr0 : r = 0
        · exact Or.inl hr0
        · refine Or.inr ?_
          have hle : r.natDegree ≤ d := by
            calc r.natDegree
                ≤ max f.natDegree (C c * S.poly d).natDegree := Polynomial.natDegree_sub_le _ _
              _ = d := by rw [hd, hdeg_cd, max_self]
          refine lt_of_le_of_ne hle ?_
          intro heq
          have hcoeff_ne : r.coeff d ≠ 0 := by
            rw [← heq]
            exact Polynomial.leadingCoeff_ne_zero.mpr hr0
          have hcoeff_eq : r.coeff d = 0 := by
            simp [r, hlead_eq]
          exact hcoeff_ne hcoeff_eq
      have hsplit : ∀ x, f.eval x * (S.poly n).eval x =
          r.eval x * (S.poly n).eval x + c * ((S.poly d).eval x * (S.poly n).eval x) := by
        intro x
        simp only [r, eval_sub, eval_mul, eval_C]
        ring
      have hint_r : Integrable (fun x ↦ r.eval x * (S.poly n).eval x) μ := by
        simpa [Polynomial.eval_mul] using S.integrable_poly (r * S.poly n)
      have hint_d : Integrable (fun x ↦ c * ((S.poly d).eval x * (S.poly n).eval x)) μ := by
        have h1 : Integrable (fun x ↦ (S.poly d).eval x * (S.poly n).eval x) μ := by
          simpa [Polynomial.eval_mul] using S.integrable_poly (S.poly d * S.poly n)
        exact h1.const_mul c
      rw [show (fun x ↦ f.eval x * (S.poly n).eval x) =
          (fun x ↦ r.eval x * (S.poly n).eval x +
            c * ((S.poly d).eval x * (S.poly n).eval x)) from funext hsplit]
      rw [integral_add hint_r hint_d, integral_const_mul]
      have hdn : d ≠ n := by omega
      rw [S.orthogonal hdn, mul_zero, add_zero]
      rcases hr_zero_or_lt with hr0 | hrlt
      · simp [hr0]
      · exact ih r.natDegree hrlt (lt_trans hrlt (hd ▸ hf)) rfl

end OrthogonalPolySystem

namespace GaussianQuadrature

variable {μ : Measure ℝ} {S : OrthogonalPolySystem μ} {N : ℕ}

/-- Any Gaussian quadrature rule has strictly positive size `N > 0`. -/
theorem pos_size (Q : GaussianQuadrature S N) : 0 < N := by
  by_contra h
  have hN : N = 0 := Nat.eq_zero_of_not_pos h
  subst hN
  have h0 : ∫ x, (S.poly 0).eval x * (S.poly 0).eval x ∂μ = 0 := by
    have hdeg : (S.poly 0 * S.poly 0).natDegree ≤ 2 * 0 - 1 := by
      calc (S.poly 0 * S.poly 0).natDegree
          ≤ (S.poly 0).natDegree + (S.poly 0).natDegree := Polynomial.natDegree_mul_le
        _ = 0 := by rw [S.natDegree_eq 0]
    have hq := Q.quadrature_exact (S.poly 0 * S.poly 0) hdeg
    simpa [Polynomial.eval_mul] using hq
  exact (S.normSq_pos 0).ne' h0

/-- Christoffel–Darboux weight identity (`main.tex:78`, with exact squared `L²(μ)` norm):
for every node `x_k` (`k : Fin N`),
`w_k * p_N'(x_k) * p_{N-1}(x_k) = (k_N / k_{N-1}) * ‖p_{N-1}‖²_{L²(μ)}`. -/
theorem weight_mul_deriv_mul_prev (Q : GaussianQuadrature S N) (k : Fin N) :
    Q.weight k * (S.poly N).derivative.eval (Q.node k) * (S.poly (N - 1)).eval (Q.node k) =
      ((S.poly N).leadingCoeff / (S.poly (N - 1)).leadingCoeff) * S.normSq (N - 1) := by
  have hNpos : 0 < N := Q.pos_size
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr (Q.isRoot_node k)
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq
    exact S.poly_ne_zero N hq
  have hX_monic : (X - C (Q.node k) : ℝ[X]).Monic := Polynomial.monic_X_sub_C (Q.node k)
  have hq_deg : q.natDegree = N - 1 := by
    have h1 : (S.poly N).natDegree = (X - C (Q.node k)).natDegree + q.natDegree := by
      rw [hq, hX_monic.natDegree_mul' hq_ne]
    rw [S.natDegree_eq N, Polynomial.natDegree_X_sub_C] at h1
    omega
  have hq_lead : q.leadingCoeff = (S.poly N).leadingCoeff := by
    have h1 := congrArg Polynomial.leadingCoeff hq
    rw [Polynomial.leadingCoeff_mul, hX_monic.leadingCoeff, one_mul] at h1
    exact h1.symm
  have hq_eval_k : q.eval (Q.node k) = (S.poly N).derivative.eval (Q.node k) := by
    have hd := congrArg Polynomial.derivative hq
    rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul] at hd
    have hev := congrArg (Polynomial.eval (Q.node k)) hd
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at hev
    exact hev.symm
  have hq_eval_ne : ∀ j : Fin N, j ≠ k → q.eval (Q.node j) = 0 := by
    intro j hjk
    have hroot : (S.poly N).eval (Q.node j) = 0 := Q.isRoot_node j
    rw [hq, eval_mul, eval_sub, eval_X, eval_C] at hroot
    have hdiff : Q.node j - Q.node k ≠ 0 :=
      sub_ne_zero.mpr (fun heq ↦ hjk (Q.node_inj heq))
    exact (mul_eq_zero.mp hroot).resolve_left hdiff
  -- Compute ∫ q * p_{N-1} dμ via Gaussian quadrature (degree ≤ 2N - 2 ≤ 2N - 1)
  have hdeg_qp : (q * S.poly (N - 1)).natDegree ≤ 2 * N - 1 := by
    calc (q * S.poly (N - 1)).natDegree
        ≤ q.natDegree + (S.poly (N - 1)).natDegree := Polynomial.natDegree_mul_le
      _ = (N - 1) + (N - 1) := by rw [hq_deg, S.natDegree_eq (N - 1)]
      _ ≤ 2 * N - 1 := by omega
  have hint_quad : ∫ x, q.eval x * (S.poly (N - 1)).eval x ∂μ =
      Q.weight k * (S.poly N).derivative.eval (Q.node k) * (S.poly (N - 1)).eval (Q.node k) := by
    have h1 := Q.quadrature_exact (q * S.poly (N - 1)) hdeg_qp
    simp only [eval_mul] at h1
    rw [h1, Finset.sum_eq_single k]
    · rw [hq_eval_k]; ring
    · intro j _ hjk
      rw [hq_eval_ne j hjk, zero_mul, mul_zero]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  -- Decompose q = c * p_{N-1} + r with deg r < N - 1
  set c : ℝ := (S.poly N).leadingCoeff / (S.poly (N - 1)).leadingCoeff
  set r : ℝ[X] := q - C c * S.poly (N - 1)
  have hc_ne : c ≠ 0 := div_ne_zero (S.leadingCoeff_ne_zero N) (S.leadingCoeff_ne_zero (N - 1))
  have hr_orth : ∫ x, r.eval x * (S.poly (N - 1)).eval x ∂μ = 0 := by
    by_cases hr0 : r = 0
    · simp [hr0]
    · have hr_lt : r.natDegree < N - 1 := by
        have hdeg_cp : (C c * S.poly (N - 1)).natDegree = N - 1 := by
          rw [Polynomial.natDegree_C_mul hc_ne, S.natDegree_eq (N - 1)]
        have hle : r.natDegree ≤ N - 1 := by
          calc r.natDegree
              ≤ max q.natDegree (C c * S.poly (N - 1)).natDegree :=
                Polynomial.natDegree_sub_le _ _
            _ = N - 1 := by rw [hq_deg, hdeg_cp, max_self]
        refine lt_of_le_of_ne hle ?_
        intro heq
        have hcoeff_ne : r.coeff (N - 1) ≠ 0 := by
          rw [← heq]; exact Polynomial.leadingCoeff_ne_zero.mpr hr0
        have hq_c : q.coeff (N - 1) = (S.poly N).leadingCoeff := by
          rw [← hq_deg, Polynomial.coeff_natDegree, hq_lead]
        have hp_c : (S.poly (N - 1)).coeff (N - 1) = (S.poly (N - 1)).leadingCoeff := by
          simpa only [S.natDegree_eq (N - 1)] using Polynomial.coeff_natDegree (p := S.poly (N - 1))
        have hcoeff_eq : r.coeff (N - 1) = 0 := by
          simp only [r, coeff_sub, coeff_C_mul, hq_c, hp_c, c]
          rw [div_mul_cancel₀ _ (S.leadingCoeff_ne_zero (N - 1)), sub_self]
        exact hcoeff_ne hcoeff_eq
      exact S.integral_mul_poly_eq_zero_of_natDegree_lt hr_lt
  have hsplit : ∀ x, q.eval x * (S.poly (N - 1)).eval x =
      r.eval x * (S.poly (N - 1)).eval x +
        c * ((S.poly (N - 1)).eval x * (S.poly (N - 1)).eval x) := by
    intro x
    simp only [r, eval_sub, eval_mul, eval_C]
    ring
  have hint_r : Integrable (fun x ↦ r.eval x * (S.poly (N - 1)).eval x) μ := by
    simpa [eval_mul] using S.integrable_poly (r * S.poly (N - 1))
  have hint_p : Integrable (fun x ↦ c * ((S.poly (N - 1)).eval x * (S.poly (N - 1)).eval x)) μ := by
    have h1 : Integrable (fun x ↦ (S.poly (N - 1)).eval x * (S.poly (N - 1)).eval x) μ := by
      simpa [eval_mul] using S.integrable_poly (S.poly (N - 1) * S.poly (N - 1))
    exact h1.const_mul c
  have hint_alg : ∫ x, q.eval x * (S.poly (N - 1)).eval x ∂μ = c * S.normSq (N - 1) := by
    rw [show (fun x ↦ q.eval x * (S.poly (N - 1)).eval x) =
        (fun x ↦ r.eval x * (S.poly (N - 1)).eval x +
          c * ((S.poly (N - 1)).eval x * (S.poly (N - 1)).eval x)) from funext hsplit]
    rw [integral_add hint_r hint_p, hr_orth, zero_add, integral_const_mul]
    rfl
  linarith

/-- At every Gaussian quadrature node `x_k`, the denominator `p_N'(x_k) * p_{N-1}(x_k)` is
nonzero. -/
theorem deriv_mul_prev_ne_zero (Q : GaussianQuadrature S N) (k : Fin N) :
    (S.poly N).derivative.eval (Q.node k) * (S.poly (N - 1)).eval (Q.node k) ≠ 0 := by
  intro h0
  have h := Q.weight_mul_deriv_mul_prev k
  rw [mul_assoc, h0, mul_zero] at h
  have hne : ((S.poly N).leadingCoeff / (S.poly (N - 1)).leadingCoeff) * S.normSq (N - 1) ≠ 0 :=
    mul_ne_zero (div_ne_zero (S.leadingCoeff_ne_zero N) (S.leadingCoeff_ne_zero (N - 1)))
      (S.normSq_pos' (N - 1)).ne'
  exact hne h.symm

/-- Exact Gaussian quadrature weight formula (`main.tex:78`, repaired with `‖p_{N-1}‖²_{L²(μ)}`):
`w_k = (leadingCoeff p_N / leadingCoeff p_{N-1}) * (‖p_{N-1}‖²_{L²(μ)} / (p_N'(x_k) p_{N-1}(x_k)))`.
-/
theorem weight_eq (Q : GaussianQuadrature S N) (k : Fin N) :
    Q.weight k =
      ((S.poly N).leadingCoeff / (S.poly (N - 1)).leadingCoeff) *
        (S.normSq (N - 1) /
          ((S.poly N).derivative.eval (Q.node k) * (S.poly (N - 1)).eval (Q.node k))) := by
  have hden := Q.deriv_mul_prev_ne_zero k
  have h := Q.weight_mul_deriv_mul_prev k
  rw [mul_assoc] at h
  rw [mul_div_assoc', eq_div_iff hden]
  exact h

end GaussianQuadrature

section DVRMatrix

variable {μ : Measure ℝ} {S : OrthogonalPolySystem μ} {N : ℕ}

/-- The Gaussian DVR transformation matrix `T_{pq} = N_q √(w_p) p_q(x_p)` for `p, q : Fin N`
(`eq:dvr-definition`, `main.tex:70`). -/
noncomputable def dvrMatrix (Q : GaussianQuadrature S N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun p q ↦ S.normConst q.1 * Real.sqrt (Q.weight p) * (S.poly q.1).eval (Q.node p)

/-- Entry evaluation of `dvrMatrix`. -/
@[simp]
theorem dvrMatrix_apply (Q : GaussianQuadrature S N) (p q : Fin N) :
    dvrMatrix Q p q =
      S.normConst q.1 * Real.sqrt (Q.weight p) * (S.poly q.1).eval (Q.node p) := by
  rfl

/-- `Tᵀ * T = 1` for every Gaussian DVR matrix (`main.tex:111-112`), proved from exactness of
`N`-point Gaussian quadrature on polynomials of degree `≤ 2N - 2 ≤ 2N - 1`. -/
theorem dvrMatrix_transpose_mul_self (Q : GaussianQuadrature S N) :
    (dvrMatrix Q)ᵀ * dvrMatrix Q = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dvrMatrix_apply, Matrix.one_apply]
  have hterm : ∀ p : Fin N,
      S.normConst i.1 * Real.sqrt (Q.weight p) * (S.poly i.1).eval (Q.node p) *
        (S.normConst j.1 * Real.sqrt (Q.weight p) * (S.poly j.1).eval (Q.node p)) =
      S.normConst i.1 * S.normConst j.1 *
        (Q.weight p * ((S.poly i.1 * S.poly j.1).eval (Q.node p))) := by
    intro p
    rw [Polynomial.eval_mul]
    have hsq : Real.sqrt (Q.weight p) * Real.sqrt (Q.weight p) = Q.weight p :=
      Real.mul_self_sqrt (Q.weight_pos p).le
    calc S.normConst i.1 * Real.sqrt (Q.weight p) * (S.poly i.1).eval (Q.node p) *
          (S.normConst j.1 * Real.sqrt (Q.weight p) * (S.poly j.1).eval (Q.node p))
        = S.normConst i.1 * S.normConst j.1 *
            ((Real.sqrt (Q.weight p) * Real.sqrt (Q.weight p)) *
              ((S.poly i.1).eval (Q.node p) * (S.poly j.1).eval (Q.node p))) := by ring
      _ = S.normConst i.1 * S.normConst j.1 *
            (Q.weight p * ((S.poly i.1).eval (Q.node p) * (S.poly j.1).eval (Q.node p))) := by
          rw [hsq]
  simp_rw [hterm, ← Finset.mul_sum]
  have hdeg : (S.poly i.1 * S.poly j.1).natDegree ≤ 2 * N - 1 := by
    calc (S.poly i.1 * S.poly j.1).natDegree
        ≤ (S.poly i.1).natDegree + (S.poly j.1).natDegree := Polynomial.natDegree_mul_le
      _ = i.1 + j.1 := by rw [S.natDegree_eq i.1, S.natDegree_eq j.1]
      _ ≤ 2 * N - 1 := by omega
  rw [← Q.quadrature_exact (S.poly i.1 * S.poly j.1) hdeg]
  simp only [Polynomial.eval_mul]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    have h := S.normConst_sq_mul_normSq i.1
    rw [sq, OrthogonalPolySystem.normSq] at h
    simpa [mul_assoc] using h
  · simp only [hij, ite_false]
    have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    rw [S.orthogonal hne, mul_zero]

/-- `T * Tᵀ = 1` for every Gaussian DVR matrix (`main.tex:112`). -/
theorem dvrMatrix_mul_transpose (Q : GaussianQuadrature S N) :
    dvrMatrix Q * (dvrMatrix Q)ᵀ = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin N))).mp (dvrMatrix_transpose_mul_self Q)

/-- The Gaussian DVR transformation matrix `T` belongs to the real orthogonal group `O(N)`. -/
theorem dvrMatrix_mem_orthogonalGroup (Q : GaussianQuadrature S N) :
    dvrMatrix Q ∈ Matrix.orthogonalGroup (Fin N) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  exact dvrMatrix_transpose_mul_self Q

/-- The complexified Gaussian DVR matrix `T` belongs to the unitary group `U(N, ℂ)`
(`main.tex:111-112`). -/
theorem dvrMatrix_complex_mem_unitaryGroup (Q : GaussianQuadrature S N) :
    (dvrMatrix Q).map (algebraMap ℝ ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hstar : ((dvrMatrix Q).map (algebraMap ℝ ℂ))ᴴ = (dvrMatrix Q)ᵀ.map (algebraMap ℝ ℂ) := by
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  rw [hstar, ← Matrix.map_mul, dvrMatrix_transpose_mul_self Q,
    Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)]

/-- Three-term recurrence for columns of the Gaussian DVR matrix (`eq:dvr-recurrence`,
`main.tex:82-90`): if `p_q(x) = (a_q + b_q x) p_{q-1}(x) + c_q p_{q-2}(x)` for `q ≥ 2`, then
`T_{p, q} = (A_q + B_q x_p) T_{p, q-1} + C_q T_{p, q-2}` where `A_q = (N_q / N_{q-1}) a_q`,
`B_q = (N_q / N_{q-1}) b_q`, and `C_q = (N_q / N_{q-2}) c_q`. -/
theorem dvrMatrix_recurrence (Q : GaussianQuadrature S N)
    {q : Fin N} (hq : 2 ≤ q.1) {a b c : ℝ}
    (hrec : ∀ x : ℝ, (S.poly q.1).eval x =
      (a + b * x) * (S.poly (q.1 - 1)).eval x + c * (S.poly (q.1 - 2)).eval x)
    (p : Fin N) :
    let A := S.normConst q.1 / S.normConst (q.1 - 1) * a
    let B := S.normConst q.1 / S.normConst (q.1 - 1) * b
    let C := S.normConst q.1 / S.normConst (q.1 - 2) * c
    dvrMatrix Q p q =
      (A + B * Q.node p) * dvrMatrix Q p ⟨q.1 - 1, by omega⟩ +
        C * dvrMatrix Q p ⟨q.1 - 2, by omega⟩ := by
  intro A B C
  simp only [dvrMatrix_apply, hrec (Q.node p), A, B, C]
  have h1 : S.normConst (q.1 - 1) ≠ 0 := S.normConst_ne_zero (q.1 - 1)
  have h2 : S.normConst (q.1 - 2) ≠ 0 := S.normConst_ne_zero (q.1 - 2)
  field_simp [h1, h2]

/-- The `q`-th normalized FBR basis function `φ_q(x) = N_q √(ω(x)) p_q(x)` associated to a
weight density `ω : ℝ → ℝ` (`main.tex:94-105`). -/
noncomputable def fbrBasisFunction (S : OrthogonalPolySystem μ) (ω : ℝ → ℝ) (q : ℕ) (x : ℝ) : ℝ :=
  S.normConst q * Real.sqrt (ω x) * (S.poly q).eval x

/-- The `l`-th DVR basis function `d_l(x) = ∑_{q=0}^{N-1} T_{lq} φ_q(x)` (`main.tex:100`). -/
noncomputable def dvrBasisFunction (Q : GaussianQuadrature S N) (ω : ℝ → ℝ) (l : Fin N)
    (x : ℝ) : ℝ :=
  ∑ q : Fin N, dvrMatrix Q l q * fbrBasisFunction S ω q.1 x

/-- Localization (Kronecker-delta) property of Gaussian DVR basis functions (`main.tex:104-109`):
`d_l(x_k) = √(ω(x_k) / w_l) δ_{lk}` for every pair of grid points `l, k : Fin N`. -/
theorem dvrBasisFunction_eval_node (Q : GaussianQuadrature S N) (ω : ℝ → ℝ)
    (hω : ∀ k, 0 ≤ ω (Q.node k)) (l k : Fin N) :
    dvrBasisFunction Q ω l (Q.node k) =
      if l = k then Real.sqrt (ω (Q.node k) / Q.weight l) else 0 := by
  have hwk_pos : 0 < Q.weight k := Q.weight_pos k
  have hsqwk_ne : Real.sqrt (Q.weight k) ≠ 0 := (Real.sqrt_pos.mpr hwk_pos).ne'
  have hfactor : ∀ q : Fin N,
      dvrMatrix Q l q * fbrBasisFunction S ω q.1 (Q.node k) =
        (Real.sqrt (ω (Q.node k)) / Real.sqrt (Q.weight k)) *
          (dvrMatrix Q l q * dvrMatrix Q k q) := by
    intro q
    simp only [dvrMatrix_apply, fbrBasisFunction]
    field_simp [hsqwk_ne]
  simp only [dvrBasisFunction]
  simp_rw [hfactor, ← Finset.mul_sum]
  have hmul : ∑ q : Fin N, dvrMatrix Q l q * dvrMatrix Q k q =
      (dvrMatrix Q * (dvrMatrix Q)ᵀ) l k := by
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  rw [hmul, dvrMatrix_mul_transpose Q, Matrix.one_apply]
  split_ifs with hlk
  · subst hlk
    rw [mul_one, Real.sqrt_div (hω l)]
  · rw [mul_zero]

/-- Parity symmetry of the Gaussian DVR matrix (`main.tex:314`, with 0-based index `N - 1 - p`):
if `p_q(-x) = (-1)^q p_q(x)`, `x_{N - 1 - p} = -x_p`, and `w_{N - 1 - p} = w_p`, then
`T_{p, q} = (-1)^q T_{N - 1 - p, q}`. -/
theorem dvrMatrix_parity_symmetry (Q : GaussianQuadrature S N)
    (hpoly : ∀ q x, (S.poly q).eval (-x) = (-1 : ℝ) ^ q * (S.poly q).eval x)
    (hnode : ∀ p : Fin N, Q.node ⟨N - 1 - p.1, by omega⟩ = -Q.node p)
    (hweight : ∀ p : Fin N, Q.weight ⟨N - 1 - p.1, by omega⟩ = Q.weight p)
    (p q : Fin N) :
    dvrMatrix Q p q = (-1 : ℝ) ^ q.1 * dvrMatrix Q ⟨N - 1 - p.1, by omega⟩ q := by
  simp only [dvrMatrix_apply, hnode p, hweight p, hpoly q.1 (Q.node p)]
  have hsign : (-1 : ℝ) ^ q.1 * (-1 : ℝ) ^ q.1 = 1 := by
    rw [← mul_pow]
    norm_num
  calc S.normConst q.1 * Real.sqrt (Q.weight p) * (S.poly q.1).eval (Q.node p)
      = ((-1 : ℝ) ^ q.1 * (-1 : ℝ) ^ q.1) *
          (S.normConst q.1 * Real.sqrt (Q.weight p) * (S.poly q.1).eval (Q.node p)) := by
        rw [hsign, one_mul]
    _ = (-1 : ℝ) ^ q.1 *
          (S.normConst q.1 * Real.sqrt (Q.weight p) *
            ((-1 : ℝ) ^ q.1 * (S.poly q.1).eval (Q.node p))) := by ring

end DVRMatrix

section AppendixA

variable {μ : Measure ℝ} {S : OrthogonalPolySystem μ} {N : ℕ}

/-- Quadrature-approximated potential matrix in the DVR basis (`eq:dvrkey`, `main.tex:491-496`):
`V^{DVR}_{ij} = ∑_k (w_k / ω(x_k)) d_i(x_k) V(x_k) d_j(x_k)`. -/
noncomputable def potentialDVRMatrix (Q : GaussianQuadrature S N) (ω V : ℝ → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    ∑ k : Fin N, (Q.weight k / ω (Q.node k)) *
      dvrBasisFunction Q ω i (Q.node k) * V (Q.node k) * dvrBasisFunction Q ω j (Q.node k)

/-- Diagonal representation of local potential operators in Gaussian DVR (`eq:dvrkey`,
`main.tex:491-496`): `V^{DVR}_{ij} = V(x_i) δ_{ij}`, i.e. `V^{DVR} = diag(V(x_0), ..., V(x_{N-1}))`.
-/
theorem potentialDVR_eq_diagonal (Q : GaussianQuadrature S N) (ω V : ℝ → ℝ)
    (hω : ∀ k, 0 < ω (Q.node k)) :
    potentialDVRMatrix Q ω V = Matrix.diagonal (fun i ↦ V (Q.node i)) := by
  ext i j
  simp only [potentialDVRMatrix, Matrix.of_apply, Matrix.diagonal_apply]
  have hω_nonneg : ∀ k, 0 ≤ ω (Q.node k) := fun k ↦ (hω k).le
  simp_rw [dvrBasisFunction_eval_node Q ω hω_nonneg]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      have hsq : Real.sqrt (ω (Q.node i) / Q.weight i) *
          Real.sqrt (ω (Q.node i) / Q.weight i) = ω (Q.node i) / Q.weight i :=
        Real.mul_self_sqrt (div_nonneg (hω_nonneg i) (Q.weight_pos i).le)
      have hwi : Q.weight i ≠ 0 := (Q.weight_pos i).ne'
      have hωi : ω (Q.node i) ≠ 0 := (hω i).ne'
      calc Q.weight i / ω (Q.node i) * Real.sqrt (ω (Q.node i) / Q.weight i) * V (Q.node i) *
            Real.sqrt (ω (Q.node i) / Q.weight i)
          = (Q.weight i / ω (Q.node i)) *
              (Real.sqrt (ω (Q.node i) / Q.weight i) *
                Real.sqrt (ω (Q.node i) / Q.weight i)) * V (Q.node i) := by ring
        _ = (Q.weight i / ω (Q.node i)) * (ω (Q.node i) / Q.weight i) * V (Q.node i) := by
            rw [hsq]
        _ = V (Q.node i) := by field_simp [hwi, hωi]
    · simp [hij, Ne.symm hij]
  · intro k _ hki
    simp [Ne.symm hki]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The VBR/FBR position operator matrix (`X`, `main.tex:506`):
`(X^{VBR})_{ij} = N_i N_j ∫ p_i(x) x p_j(x) dμ(x)`. -/
noncomputable def positionVBRMatrix (S : OrthogonalPolySystem μ) (N : ℕ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    S.normConst i.1 * S.normConst j.1 *
      ∫ x, (S.poly i.1).eval x * x * (S.poly j.1).eval x ∂μ

/-- The DVR position operator matrix `X^{DVR} = T X^{VBR} Tᵀ` (`X1`, `main.tex:510`). -/
noncomputable def positionDVRMatrix (Q : GaussianQuadrature S N) :
    Matrix (Fin N) (Fin N) ℝ :=
  dvrMatrix Q * positionVBRMatrix S N * (dvrMatrix Q)ᵀ

/-- Exact quadrature identity for the position operator (`X`, `main.tex:506-508`): because
`deg(p_i(x) x p_j(x)) = i + j + 1 ≤ 2N - 1`, Gaussian quadrature is exact and yields
`X^{VBR} = Tᵀ * diag(x_0, ..., x_{N-1}) * T`. -/
theorem positionVBR_eq_dvr_conj (Q : GaussianQuadrature S N) :
    positionVBRMatrix S N =
      (dvrMatrix Q)ᵀ * Matrix.diagonal Q.node * dvrMatrix Q := by
  ext i j
  simp only [positionVBRMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have hdeg : (S.poly i.1 * X * S.poly j.1).natDegree ≤ 2 * N - 1 := by
    calc (S.poly i.1 * X * S.poly j.1).natDegree
        ≤ (S.poly i.1 * X).natDegree + (S.poly j.1).natDegree := Polynomial.natDegree_mul_le
      _ ≤ (S.poly i.1).natDegree + (X : ℝ[X]).natDegree + (S.poly j.1).natDegree := by
          gcongr; exact Polynomial.natDegree_mul_le
      _ = i.1 + 1 + j.1 := by rw [S.natDegree_eq i.1, Polynomial.natDegree_X, S.natDegree_eq j.1]
      _ ≤ 2 * N - 1 := by omega
  have hquad := Q.quadrature_exact (S.poly i.1 * X * S.poly j.1) hdeg
  simp only [Polynomial.eval_mul, Polynomial.eval_X] at hquad
  rw [hquad, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hdiag : (∑ x : Fin N, dvrMatrix Q x i * Matrix.diagonal Q.node x k) =
      dvrMatrix Q k i * Q.node k := by
    simp [Matrix.diagonal_apply]
  rw [hdiag]
  simp only [dvrMatrix_apply]
  have hsq : Real.sqrt (Q.weight k) * Real.sqrt (Q.weight k) = Q.weight k :=
    Real.mul_self_sqrt (Q.weight_pos k).le
  calc S.normConst i.1 * S.normConst j.1 *
        (Q.weight k * ((S.poly i.1).eval (Q.node k) * Q.node k * (S.poly j.1).eval (Q.node k)))
      = S.normConst i.1 * S.normConst j.1 *
          ((Real.sqrt (Q.weight k) * Real.sqrt (Q.weight k)) *
            ((S.poly i.1).eval (Q.node k) * Q.node k * (S.poly j.1).eval (Q.node k))) := by
        rw [hsq]
    _ = S.normConst i.1 * Real.sqrt (Q.weight k) * (S.poly i.1).eval (Q.node k) * Q.node k *
          (S.normConst j.1 * Real.sqrt (Q.weight k) * (S.poly j.1).eval (Q.node k)) := by ring

/-- Golub–Welsch diagonalization (`X1`, `main.tex:508-512`): `X^{DVR} = T X^{VBR} Tᵀ = diag(x)`. -/
theorem positionDVR_eq_diagonal (Q : GaussianQuadrature S N) :
    positionDVRMatrix Q = Matrix.diagonal Q.node := by
  simp only [positionDVRMatrix, positionVBR_eq_dvr_conj Q]
  calc dvrMatrix Q * ((dvrMatrix Q)ᵀ * Matrix.diagonal Q.node * dvrMatrix Q) * (dvrMatrix Q)ᵀ
      = (dvrMatrix Q * (dvrMatrix Q)ᵀ) * Matrix.diagonal Q.node *
          (dvrMatrix Q * (dvrMatrix Q)ᵀ) := by simp [Matrix.mul_assoc]
    _ = Matrix.diagonal Q.node := by rw [dvrMatrix_mul_transpose Q, one_mul, mul_one]

/-- The VBR position operator matrix `X^{VBR}` is symmetric. -/
theorem positionVBR_isSymm (S : OrthogonalPolySystem μ) (N : ℕ) :
    (positionVBRMatrix S N).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, positionVBRMatrix, Matrix.of_apply]
  have hfn : (fun x ↦ (S.poly j.1).eval x * x * (S.poly i.1).eval x) =
      (fun x ↦ (S.poly i.1).eval x * x * (S.poly j.1).eval x) := by
    ext x; ring
  rw [hfn]
  ring

/-- The VBR position operator matrix `X^{VBR}` is tridiagonal (`main.tex:513`):
`(X^{VBR})_{ij} = 0` whenever `i + 1 < j` or `j + 1 < i`. -/
theorem positionVBR_tridiagonal (S : OrthogonalPolySystem μ) (N : ℕ) {i j : Fin N}
    (h : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) :
    positionVBRMatrix S N i j = 0 := by
  simp only [positionVBRMatrix, Matrix.of_apply]
  rcases h with hij | hji
  · have hdeg : (S.poly i.1 * X).natDegree < j.1 := by
      calc (S.poly i.1 * X).natDegree
          ≤ (S.poly i.1).natDegree + (X : ℝ[X]).natDegree := Polynomial.natDegree_mul_le
        _ = i.1 + 1 := by rw [S.natDegree_eq i.1, Polynomial.natDegree_X]
        _ < j.1 := hij
    have hint := S.integral_mul_poly_eq_zero_of_natDegree_lt hdeg
    simp only [Polynomial.eval_mul, Polynomial.eval_X] at hint
    rw [hint, mul_zero]
  · have hdeg : (S.poly j.1 * X).natDegree < i.1 := by
      calc (S.poly j.1 * X).natDegree
          ≤ (S.poly j.1).natDegree + (X : ℝ[X]).natDegree := Polynomial.natDegree_mul_le
        _ = j.1 + 1 := by rw [S.natDegree_eq j.1, Polynomial.natDegree_X]
        _ < i.1 := hji
    have hint := S.integral_mul_poly_eq_zero_of_natDegree_lt hdeg
    have hcomm : (fun x ↦ (S.poly i.1).eval x * x * (S.poly j.1).eval x) =
        (fun x ↦ (S.poly j.1 * X).eval x * (S.poly i.1).eval x) := by
      ext x
      simp only [Polynomial.eval_mul, Polynomial.eval_X]
      ring
    rw [hcomm, hint, mul_zero]

/-- Each Gaussian quadrature node `x_k` is an eigenvalue of `X^{VBR}` with normalized
eigenvector given by the `k`-th row of `T` (`main.tex:508`). -/
theorem positionVBR_mulVec_row (Q : GaussianQuadrature S N) (k : Fin N) :
    positionVBRMatrix S N *ᵥ (fun j ↦ dvrMatrix Q k j) =
      Q.node k • (fun j ↦ dvrMatrix Q k j) := by
  have hcol : (fun j ↦ dvrMatrix Q k j) = (dvrMatrix Q)ᵀ *ᵥ Pi.single k 1 := by
    ext j
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply]
  rw [hcol, positionVBR_eq_dvr_conj Q]
  have h1 : (dvrMatrix Q) *ᵥ ((dvrMatrix Q)ᵀ *ᵥ Pi.single k (1 : ℝ)) = Pi.single k 1 := by
    rw [Matrix.mulVec_mulVec, dvrMatrix_mul_transpose Q, Matrix.one_mulVec]
  have h2 : Matrix.diagonal Q.node *ᵥ Pi.single k (1 : ℝ) = Q.node k • Pi.single k 1 := by
    ext j
    by_cases hjk : j = k
    · subst hjk; simp [Matrix.mulVec_diagonal]
    · simp [Matrix.mulVec_diagonal, hjk]
  calc ((dvrMatrix Q)ᵀ * Matrix.diagonal Q.node * dvrMatrix Q) *ᵥ ((dvrMatrix Q)ᵀ *ᵥ Pi.single k 1)
      = (dvrMatrix Q)ᵀ *ᵥ (Matrix.diagonal Q.node *ᵥ
          (dvrMatrix Q *ᵥ ((dvrMatrix Q)ᵀ *ᵥ Pi.single k 1))) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = (dvrMatrix Q)ᵀ *ᵥ (Matrix.diagonal Q.node *ᵥ Pi.single k 1) := by rw [h1]
    _ = (dvrMatrix Q)ᵀ *ᵥ (Q.node k • Pi.single k 1) := by rw [h2]
    _ = Q.node k • ((dvrMatrix Q)ᵀ *ᵥ Pi.single k 1) := Matrix.mulVec_smul _ _ _

/-- Equivalence of the FBR and DVR matrix Schrödinger equations (`eq:FBR1DSE` and `eq:DVR1DSE`,
`main.tex:523-531`) for any invertible FBR-to-DVR transformation matrix `T`: setting `Z = T U`,
`(K^{VBR} + Tᵀ V^{diag} T) U = Tᵀ T U E` iff `(T⁻ᵀ K^{VBR} T⁻¹ + V^{diag}) Z = Z E`. -/
theorem schrodinger_fbr_iff_dvr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T K Vdiag U E : Matrix ι ι ℝ) (hT : IsUnit T) :
    (K + Tᵀ * Vdiag * T) * U = Tᵀ * T * U * E ↔
      ((Tᵀ)⁻¹ * K * T⁻¹ + Vdiag) * (T * U) = (T * U) * E := by
  have hTdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hT_inv_mul : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hTdet
  have hTt_det : IsUnit Tᵀ.det := by
    rw [Matrix.det_transpose]
    exact hTdet
  have hTt_inv_mul : (Tᵀ)⁻¹ * Tᵀ = 1 := Matrix.nonsing_inv_mul Tᵀ hTt_det
  have hTt_mul_inv : Tᵀ * (Tᵀ)⁻¹ = 1 := Matrix.mul_nonsing_inv Tᵀ hTt_det
  constructor
  · intro h
    have hmul := congrArg (fun M ↦ (Tᵀ)⁻¹ * M) h
    simp only [Matrix.add_mul, Matrix.mul_add] at hmul ⊢
    have hL1 : (Tᵀ)⁻¹ * (K * U) = (Tᵀ)⁻¹ * K * T⁻¹ * (T * U) := by
      calc (Tᵀ)⁻¹ * (K * U)
          = (Tᵀ)⁻¹ * K * (1 * U) := by simp [Matrix.mul_assoc]
        _ = (Tᵀ)⁻¹ * K * ((T⁻¹ * T) * U) := by rw [hT_inv_mul]
        _ = (Tᵀ)⁻¹ * K * T⁻¹ * (T * U) := by simp [Matrix.mul_assoc]
    have hL2 : (Tᵀ)⁻¹ * (Tᵀ * Vdiag * T * U) = Vdiag * (T * U) := by
      calc (Tᵀ)⁻¹ * (Tᵀ * Vdiag * T * U)
          = ((Tᵀ)⁻¹ * Tᵀ) * (Vdiag * (T * U)) := by simp [Matrix.mul_assoc]
        _ = Vdiag * (T * U) := by rw [hTt_inv_mul, one_mul]
    have hR : (Tᵀ)⁻¹ * (Tᵀ * T * U * E) = T * U * E := by
      calc (Tᵀ)⁻¹ * (Tᵀ * T * U * E)
          = ((Tᵀ)⁻¹ * Tᵀ) * (T * U * E) := by simp [Matrix.mul_assoc]
        _ = T * U * E := by rw [hTt_inv_mul, one_mul]
    rw [← hL1, ← hL2, ← hR]
    exact hmul
  · intro h
    have hmul := congrArg (fun M ↦ Tᵀ * M) h
    simp only [Matrix.add_mul, Matrix.mul_add] at hmul ⊢
    have hL1 : Tᵀ * ((Tᵀ)⁻¹ * K * T⁻¹ * (T * U)) = K * U := by
      calc Tᵀ * ((Tᵀ)⁻¹ * K * T⁻¹ * (T * U))
          = (Tᵀ * (Tᵀ)⁻¹) * K * ((T⁻¹ * T) * U) := by simp [Matrix.mul_assoc]
        _ = K * U := by rw [hTt_mul_inv, hT_inv_mul, one_mul, one_mul]
    have hL2 : Tᵀ * (Vdiag * (T * U)) = Tᵀ * Vdiag * T * U := by simp [Matrix.mul_assoc]
    have hR : Tᵀ * (T * U * E) = Tᵀ * T * U * E := by simp [Matrix.mul_assoc]
    rw [← hL1, ← hL2, ← hR]
    exact hmul

/-- Specialization of `schrodinger_fbr_iff_dvr` to an orthogonal DVR matrix (`Tᵀ T = 1`,
`T Tᵀ = 1`): `(K^{VBR} + Tᵀ V^{diag} T) U = U E` iff `(T K^{VBR} Tᵀ + V^{diag}) (T U) = (T U) E`.
-/
theorem schrodinger_fbr_iff_dvr_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T K Vdiag U E : Matrix ι ι ℝ) (hT : T ∈ Matrix.orthogonalGroup ι ℝ) :
    (K + Tᵀ * Vdiag * T) * U = U * E ↔
      (T * K * Tᵀ + Vdiag) * (T * U) = (T * U) * E := by
  have hTtT : Tᵀ * T = 1 := (Matrix.mem_orthogonalGroup_iff' ι ℝ).mp hT
  have hTTt : T * Tᵀ = 1 := (Matrix.mem_orthogonalGroup_iff ι ℝ).mp hT
  have hunit : IsUnit T := isUnit_iff_exists.mpr ⟨Tᵀ, hTTt, hTtT⟩
  have hTinv : T⁻¹ = Tᵀ := Matrix.inv_eq_right_inv hTTt
  have hTtinv : (Tᵀ)⁻¹ = T := Matrix.inv_eq_right_inv hTtT
  have hiff := schrodinger_fbr_iff_dvr T K Vdiag U E hunit
  rw [hTtT, one_mul, hTinv, hTtinv] at hiff
  exact hiff

/-- Binary Kronecker product of orthogonal matrices is orthogonal (`eq:FBRDDSE`, `main.tex:547`). -/
theorem kronecker_mem_orthogonalGroup {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {T₁ : Matrix ι₁ ι₁ ℝ} {T₂ : Matrix ι₂ ι₂ ℝ}
    (h₁ : T₁ ∈ Matrix.orthogonalGroup ι₁ ℝ) (h₂ : T₂ ∈ Matrix.orthogonalGroup ι₂ ℝ) :
    T₁ ⊗ₖ T₂ ∈ Matrix.orthogonalGroup (ι₁ × ι₂) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff'] at h₁ h₂ ⊢
  rw [← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul, h₁, h₂, Matrix.one_kronecker_one]

/-- `D`-dimensional direct-product DVR matrix `T = ^{(1)}T ⊗ ... ⊗ ^{(D)}T` (`main.tex:542-547`),
acting on the direct-product grid index type `∀ c : Fin D, Fin (N c)`. -/
def multiDimDVRMatrix {D : ℕ} {N : Fin D → ℕ}
    (T : ∀ c : Fin D, Matrix (Fin (N c)) (Fin (N c)) ℝ) :
    Matrix (∀ c : Fin D, Fin (N c)) (∀ c : Fin D, Fin (N c)) ℝ :=
  Matrix.of fun p q ↦ ∏ c : Fin D, T c (p c) (q c)

/-- Entry formula for `multiDimDVRMatrix`. -/
@[simp]
theorem multiDimDVRMatrix_apply {D : ℕ} {N : Fin D → ℕ}
    (T : ∀ c : Fin D, Matrix (Fin (N c)) (Fin (N c)) ℝ)
    (p q : ∀ c : Fin D, Fin (N c)) :
    multiDimDVRMatrix T p q = ∏ c : Fin D, T c (p c) (q c) := by
  rfl

/-- The `D`-dimensional direct-product DVR matrix is orthogonal whenever every 1D factor is
orthogonal (`main.tex:547`). -/
theorem multiDimDVRMatrix_mem_orthogonalGroup {D : ℕ} {N : Fin D → ℕ}
    (T : ∀ c : Fin D, Matrix (Fin (N c)) (Fin (N c)) ℝ)
    (hT : ∀ c : Fin D, T c ∈ Matrix.orthogonalGroup (Fin (N c)) ℝ) :
    multiDimDVRMatrix T ∈ Matrix.orthogonalGroup (∀ c : Fin D, Fin (N c)) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  ext q₁ q₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, multiDimDVRMatrix_apply, Matrix.one_apply]
  have hprod : ∀ p : (∀ c : Fin D, Fin (N c)),
      (∏ c : Fin D, T c (p c) (q₁ c)) * (∏ c : Fin D, T c (p c) (q₂ c)) =
        ∏ c : Fin D, (T c (p c) (q₁ c) * T c (p c) (q₂ c)) := fun p ↦
    (Finset.prod_mul_distrib).symm
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun c p_c ↦ T c p_c (q₁ c) * T c p_c (q₂ c))]
  have hfactor : ∀ c : Fin D,
      (∑ p_c : Fin (N c), T c p_c (q₁ c) * T c p_c (q₂ c)) =
        if q₁ c = q₂ c then 1 else 0 := by
    intro c
    have hc := congrFun
      (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin (N c)) ℝ).mp (hT c)) (q₁ c)) (q₂ c)
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hc
  simp_rw [hfactor]
  by_cases hq : q₁ = q₂
  · subst hq
    simp
  · simp only [hq, ite_false]
    have hex : ∃ c : Fin D, q₁ c ≠ q₂ c := by
      by_contra hall
      push Not at hall
      exact hq (funext hall)
    obtain ⟨c, hc⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp [hc])

/-- Multi-dimensional FBR-to-DVR Schrödinger equation equivalence (`eq:FBRDDSE`, `main.tex:544-547`)
for a `D`-dimensional direct-product Gaussian DVR transformation. -/
theorem multiDim_schrodinger_fbr_iff_dvr {D : ℕ} {N : Fin D → ℕ}
    (T : ∀ c : Fin D, Matrix (Fin (N c)) (Fin (N c)) ℝ)
    (hT : ∀ c : Fin D, T c ∈ Matrix.orthogonalGroup (Fin (N c)) ℝ)
    (K Vdiag U E : Matrix (∀ c : Fin D, Fin (N c)) (∀ c : Fin D, Fin (N c)) ℝ) :
    (K + (multiDimDVRMatrix T)ᵀ * Vdiag * multiDimDVRMatrix T) * U = U * E ↔
      (multiDimDVRMatrix T * K * (multiDimDVRMatrix T)ᵀ + Vdiag) *
          (multiDimDVRMatrix T * U) =
        (multiDimDVRMatrix T * U) * E :=
  schrodinger_fbr_iff_dvr_orthogonal (multiDimDVRMatrix T) K Vdiag U E
    (multiDimDVRMatrix_mem_orthogonalGroup T hT)

end AppendixA

end Papers.arxiv_2504_15841
