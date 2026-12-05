module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, Linh Nguyen, Tuan K. Do,
   Tzu-Chieh Wei, Trung V. Phan, "Quantum Algorithm for Estimating Ollivier-Ricci Curvature",
   arXiv:2512.09822, https://arxiv.org/abs/2512.09822. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2512_09822.BlockEncoding
public import Papers.arxiv_2512_09822.ChebyshevLifting
public import Papers.arxiv_2512_09822.QSVT

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix Pseudoinversion (Lemma B.5) and Quantum Power Method (Lemma 3.6)

This module builds on `QSVT` to give unconditional standard-axiom proofs of:

* **Lemma B.5** (`lemma: matrixinversion`, `main.tex:733-735`): Hermitian matrix inversion and
  Moore–Penrose pseudoinversion via the odd Childs–Kothari–Somma (CKS) Chebyshev polynomial
  `x · P_b(x) = 1 - (1 - x^2)^b`.
* **Lemma 3.6** (`lemma: powermethod`, `main.tex:528-533`): iterated matrix-power block encoding
  (`powBlockEncoding`), Rayleigh-quotient spectral convergence (`powerMethod_rayleigh_error`),
  overlap-perturbation stability (`powerMethod_approx_error`), and the shifted contraction
  extension to general Hermitian contractions (`shiftedBlockEncoding`,
  `powerMethod_hermitian_error`).

## Main definitions

* `hermPseudoinv`: Moore–Penrose pseudoinverse of a Hermitian matrix via functional calculus.
* `cksTailWeight`, `cksRealCoeffs`, `cksCoeffs`, `cksNorm`, `cksParamB`, `cksParamM`,
  `pseudoinvBlockEncoding`: explicit odd Chebyshev-LCU circuit implementing `A⁺ / L` with
  `2 * m₀ + 1 = O(κ log(κ / ε))` controlled calls to `U_A` / `U_Aᴴ`.
* `PowAnc`, `powAncZero`, `powBlockEncoding`: `k`-fold Lemma B.1 product block encoding of `A^k`.
* `shiftedBlockEncoding`: Lemma B.3 LCU block encoding of `(A + I) / 2`.

## Main results

* `mul_cksFullPoly_eq` and `isApproxBlockEncoding_pseudoinv`: **Lemma B.5**
  (`lemma: matrixinversion`).
* `IsExactBlockEncoding.pow`, `IsApproxBlockEncoding.pow`: exact and approximate block encodings
  of `A^k`.
* `powerMethod_rayleigh_error`, `powerMethod_approx_error`, `powerMethod_hermitian_error`:
  **Lemma 3.6** (`lemma: powermethod`).
-/

public section

namespace Papers.arxiv_2512_09822

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

private lemma sum_fin_odd_only {M : Type*} [AddCommMonoid M] {m₀ : ℕ}
    (f : ℕ → M) (g : Fin (2 * m₀ + 2) → M)
    (hodd : ∀ m (hm : m ≤ m₀), g ⟨2 * m + 1, by omega⟩ = f m)
    (heven : ∀ j : Fin (2 * m₀ + 2), j.1 % 2 ≠ 1 → g j = 0) :
    ∑ j : Fin (2 * m₀ + 2), g j = ∑ m ∈ Finset.range (m₀ + 1), f m := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j : Fin (2 * m₀ + 2) ↦ j.1 % 2 = 1)]
  have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m₀ + 2) ↦ ¬j.1 % 2 = 1), g j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ heven j (Finset.mem_filter.mp hj).2
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun j _ ↦ j.1 / 2) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_range.mpr (by omega)
  · intro j₁ hj₁ j₂ hj₂ h
    have h1 := (Finset.mem_filter.mp hj₁).2
    have h2 := (Finset.mem_filter.mp hj₂).2
    exact Fin.ext (by omega)
  · intro m hm
    rw [Finset.mem_range] at hm
    exact ⟨⟨2 * m + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
      by dsimp; omega⟩
  · intro j hj
    have h1 := (Finset.mem_filter.mp hj).2
    have hmk : j = ⟨2 * (j.1 / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    conv_lhs => rw [hmk]
    exact hodd (j.1 / 2) (by omega)

/-! ### Diagonal Hermitian functional calculus helpers -/

/-- For a real diagonal Hermitian matrix `A = diag(g)`, functional calculus acts entrywise:
`hA.cfc f = diag(f ∘ g)`. -/
theorem cfc_diagonal {σ : Type*} [Fintype σ] [DecidableEq σ] (g : σ → ℝ)
    (hA : (Matrix.diagonal fun i : σ ↦ (g i : ℂ)).IsHermitian) (f : ℝ → ℝ) :
    hA.cfc f = Matrix.diagonal fun i : σ ↦ (f (g i) : ℂ) := by
  let A : Matrix σ σ ℂ := Matrix.diagonal fun i ↦ (g i : ℂ)
  let D : Matrix σ σ ℂ := Matrix.diagonal fun i ↦ (f (g i) : ℂ)
  let U : Matrix σ σ ℂ := (hA.eigenvectorUnitary : Matrix σ σ ℂ)
  have hUU' : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
  have hAU : A * U = U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues : σ → ℂ) := by
    have hspec := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    calc A * U
        = U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues : σ → ℂ) *
            (star hA.eigenvectorUnitary : Matrix σ σ ℂ) * U :=
            congrArg (· * U) hspec
      _ = U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues : σ → ℂ) *
            ((star hA.eigenvectorUnitary : Matrix σ σ ℂ) * U) := by
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues : σ → ℂ) := by
            have hU'U : (star hA.eigenvectorUnitary : Matrix σ σ ℂ) * U = 1 := by
              simp [U]
            rw [hU'U, Matrix.mul_one]
  have hDU : D * U = U * Matrix.diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues : σ → ℂ) := by
    ext i k
    simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal, Function.comp_apply]
    by_cases hUik : U i k = 0
    · simp [hUik]
    · have hentry := congrFun (congrFun hAU i) k
      simp only [A, Matrix.diagonal_mul, Matrix.mul_diagonal, Function.comp_apply] at hentry
      have hge : (g i : ℂ) = (hA.eigenvalues k : ℂ) := by
        have h1 : ((g i : ℂ) - (hA.eigenvalues k : ℂ)) * U i k = 0 := by
          rw [sub_mul]; rw [mul_comm (U i k)] at hentry; exact sub_eq_zero.mpr hentry
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hUik)
      have hgr : g i = hA.eigenvalues k := Complex.ofReal_injective hge
      simp [hgr, mul_comm]
  calc hA.cfc f
      = U * Matrix.diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues : σ → ℂ) * Uᴴ := by
        rw [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
    _ = (D * U) * Uᴴ := by rw [← hDU]
    _ = D * (U * Uᴴ) := Matrix.mul_assoc D U Uᴴ
    _ = D := by rw [hUU', Matrix.mul_one]

/-- Every eigenvalue of a real diagonal Hermitian matrix `diag(g)` equals `g i` for some `i`. -/
theorem eigenvalues_diagonal_mem {σ : Type*} [Fintype σ] [DecidableEq σ] (g : σ → ℝ)
    (hA : (Matrix.diagonal fun i : σ ↦ (g i : ℂ)).IsHermitian) (k : σ) :
    ∃ i : σ, hA.eigenvalues k = g i := by
  let v := hA.eigenvectorBasis k
  have hv1 : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.1 k
  have hne : ∃ i : σ, v.ofLp i ≠ 0 := by
    by_contra hall
    push Not at hall
    have hv0 : v = 0 := by ext i; exact hall i
    rw [hv0, norm_zero] at hv1
    norm_num at hv1
  obtain ⟨i, hi⟩ := hne
  have heig := congrFun (hA.mulVec_eigenvectorBasis k) i
  simp only [Matrix.mulVec_diagonal, Pi.smul_apply] at heig
  have heq : (g i : ℂ) = (hA.eigenvalues k : ℂ) :=
    mul_right_cancel₀ hi (by simpa [v] using heig)
  exact ⟨i, (Complex.ofReal_injective heq).symm⟩

/-- For any diagonal Hermitian matrix `diag(g)`, the spectral weight of a vector `ψ` on the
`lam`-eigenspace equals the coordinate weight `∑ i with g i = lam, ‖ψ i‖²`. -/
theorem sum_eigenbasis_weight_diagonal {σ : Type*} [Fintype σ] [DecidableEq σ] (g : σ → ℝ)
    (hA : (Matrix.diagonal fun i : σ ↦ (g i : ℂ)).IsHermitian) (lam : ℝ)
    (ψ : EuclideanSpace ℂ σ) :
    ∑ k ∈ Finset.univ.filter (fun k ↦ hA.eigenvalues k = lam),
        ‖inner ℂ (hA.eigenvectorBasis k) ψ‖ ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i ↦ g i = lam), ‖ψ.ofLp i‖ ^ 2 := by
  let ind : ℝ → ℝ := fun x ↦ if x = lam then 1 else 0
  have hP : hA.cfc ind = Matrix.diagonal fun i : σ ↦ (ind (g i) : ℂ) := cfc_diagonal g hA ind
  have hdiag_re : Complex.re (inner ℂ ψ (matCLM (hA.cfc ind) ψ)) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ g i = lam), ‖ψ.ofLp i‖ ^ 2 := by
    rw [hP]
    have hinner : inner ℂ ψ (matCLM (Matrix.diagonal fun i ↦ (ind (g i) : ℂ)) ψ) =
        ∑ i : σ, ((ind (g i) * ‖ψ.ofLp i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.ofLp_toEuclideanCLM,
        Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmul : starRingEnd ℂ (ψ.ofLp i) * ((ind (g i) : ℂ) * ψ.ofLp i) =
          (ind (g i) : ℂ) * (ψ.ofLp i * starRingEnd ℂ (ψ.ofLp i)) := by ring
      rw [mul_comm, hmul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; rfl
    rw [hinner, Complex.re_sum]
    simp only [Complex.ofReal_re, ind]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : σ ↦ g i = lam)]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬g i = lam),
        (if g i = lam then (1 : ℝ) else 0) * ‖ψ.ofLp i‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
  have heig_re : Complex.re (inner ℂ ψ (matCLM (hA.cfc ind) ψ)) =
      ∑ k ∈ Finset.univ.filter (fun k ↦ hA.eigenvalues k = lam),
        ‖inner ℂ (hA.eigenvectorBasis k) ψ‖ ^ 2 := by
    have hPv : ∀ k : σ, matCLM (hA.cfc ind) (hA.eigenvectorBasis k) =
        (ind (hA.eigenvalues k) : ℂ) • hA.eigenvectorBasis k := by
      intro k
      rw [hP]
      ext i
      simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, PiLp.smul_apply, smul_eq_mul]
      by_cases hv : (hA.eigenvectorBasis k).ofLp i = 0
      · simp [hv]
      · have heig := congrFun (hA.mulVec_eigenvectorBasis k) i
        simp only [Matrix.mulVec_diagonal, Pi.smul_apply] at heig
        have hgi : g i = hA.eigenvalues k :=
          Complex.ofReal_injective (mul_right_cancel₀ hv (by simpa using heig))
        rw [hgi]
    have hrepr : ψ = ∑ k : σ, inner ℂ (hA.eigenvectorBasis k) ψ • hA.eigenvectorBasis k :=
      (hA.eigenvectorBasis.sum_repr' ψ).symm
    have hPψ : matCLM (hA.cfc ind) ψ =
        ∑ k : σ, (inner ℂ (hA.eigenvectorBasis k) ψ * (ind (hA.eigenvalues k) : ℂ)) •
          hA.eigenvectorBasis k := by
      conv_lhs => rw [hrepr]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, hPv k, smul_smul, mul_comm]
    have hinner : inner ℂ ψ (matCLM (hA.cfc ind) ψ) =
        ∑ k : σ, ((‖inner ℂ (hA.eigenvectorBasis k) ψ‖ ^ 2 * ind (hA.eigenvalues k) : ℝ) : ℂ) := by
      rw [hPψ, inner_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_smul_right]
      have hconj : inner ℂ ψ (hA.eigenvectorBasis k) =
          starRingEnd ℂ (inner ℂ (hA.eigenvectorBasis k) ψ) := by simp
      rw [hconj, mul_right_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; rfl
    rw [hinner, Complex.re_sum]
    simp only [Complex.ofReal_re, ind]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : σ ↦ hA.eigenvalues k = lam)]
    have h0 : ∑ k ∈ Finset.univ.filter (fun k ↦ ¬hA.eigenvalues k = lam),
        ‖inner ℂ (hA.eigenvectorBasis k) ψ‖ ^ 2 * (if hA.eigenvalues k = lam then (1 : ℝ) else 0) =
        0 :=
      Finset.sum_eq_zero fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2]
  rw [← heig_re, hdiag_re]

/-! ### Part 1: Lemma B.5 (`lemma: matrixinversion`, `main.tex:733-735`) via CKS polynomial -/

/-- Moore–Penrose pseudoinverse of a Hermitian matrix `A`: acts as `λ⁻¹` on nonzero eigenvalues
and `0` on `ker(A)`. -/
noncomputable def hermPseudoinv {σ : Type*} [Fintype σ] [DecidableEq σ]
    {A : Matrix σ σ ℂ} (hA : A.IsHermitian) : Matrix σ σ ℂ :=
  hA.cfc fun x ↦ if x = 0 then 0 else x⁻¹

theorem hermPseudoinv_diagonal {σ : Type*} [Fintype σ] [DecidableEq σ] (g : σ → ℝ)
    (hA : (Matrix.diagonal fun i : σ ↦ (g i : ℂ)).IsHermitian) :
    hermPseudoinv hA =
      Matrix.diagonal fun i : σ ↦ ((if g i = 0 then 0 else (g i)⁻¹ : ℝ) : ℂ) :=
  cfc_diagonal g hA fun x ↦ if x = 0 then 0 else x⁻¹

theorem hermPseudoinv_isHermitian {σ : Type*} [Fintype σ] [DecidableEq σ]
    {A : Matrix σ σ ℂ} (hA : A.IsHermitian) : (hermPseudoinv hA).IsHermitian :=
  cfc_isHermitian hA _

theorem mul_hermPseudoinv_mul {σ : Type*} [Fintype σ] [DecidableEq σ]
    {A : Matrix σ σ ℂ} (hA : A.IsHermitian) :
    A * hermPseudoinv hA * A = A := by
  rw [hermPseudoinv]
  conv_lhs => arg 1; arg 1; rw [← cfc_id_eq hA]
  conv_lhs => arg 2; rw [← cfc_id_eq hA]
  rw [cfc_mul_cfc, cfc_mul_cfc]
  conv_rhs => rw [← cfc_id_eq hA]
  congr 1; ext x; by_cases hx : x = 0 <;> simp [hx]

theorem hermPseudoinv_mul_hermPseudoinv {σ : Type*} [Fintype σ] [DecidableEq σ]
    {A : Matrix σ σ ℂ} (hA : A.IsHermitian) :
    hermPseudoinv hA * A * hermPseudoinv hA = hermPseudoinv hA := by
  rw [hermPseudoinv]
  conv_lhs => arg 1; arg 2; rw [← cfc_id_eq hA]
  rw [cfc_mul_cfc, cfc_mul_cfc]
  congr 1; ext x; by_cases hx : x = 0 <;> simp [hx]

theorem hermPseudoinv_mul_eq_one_of_nonsingular {σ : Type*} [Fintype σ] [DecidableEq σ]
    {A : Matrix σ σ ℂ} (hA : A.IsHermitian) (hne : ∀ i, hA.eigenvalues i ≠ 0) :
    hermPseudoinv hA * A = 1 := by
  rw [hermPseudoinv]
  conv_lhs => arg 2; rw [← cfc_id_eq hA]
  rw [cfc_mul_cfc, Matrix.IsHermitian.cfc]
  have h1 : Matrix.diagonal
      (RCLike.ofReal ∘ (fun x ↦ (if x = 0 then 0 else x⁻¹) * id x) ∘ hA.eigenvalues : σ → ℂ) =
      (1 : Matrix σ σ ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [hne i]
    · simp [hij]
  rw [h1, map_one]

/-- Tail weight `∑_{j=m+1}^b binomChebWeight b j` in the Childs–Kothari–Somma (CKS) Chebyshev
polynomial for `1 / x`. -/
noncomputable def cksTailWeight (b m : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico (m + 1) (b + 1), binomChebWeight b j

theorem cksTailWeight_nonneg (b m : ℕ) : 0 ≤ cksTailWeight b m :=
  Finset.sum_nonneg fun j _ ↦ binomChebWeight_nonneg b j

theorem cksTailWeight_le_one (b m : ℕ) : cksTailWeight b m ≤ 1 := by
  rw [cksTailWeight, ← sum_binomChebWeight b]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ ↦ binomChebWeight_nonneg b j)
  intro j hj; rw [Finset.mem_Ico] at hj; exact Finset.mem_range.mpr hj.2

theorem cksTailWeight_zero (b : ℕ) : cksTailWeight b 0 = 1 - binomChebWeight b 0 := by
  have htot := sum_binomChebWeight b
  have hsplit := Finset.sum_range_add_sum_Ico (fun j ↦ binomChebWeight b j)
    (show 1 ≤ b + 1 by omega)
  simp only [Finset.sum_range_one] at hsplit
  rw [cksTailWeight]; linarith

theorem cksTailWeight_sub_succ (b m : ℕ) :
    cksTailWeight b m - cksTailWeight b (m + 1) = binomChebWeight b (m + 1) := by
  by_cases hm : m + 1 ≤ b
  · have hsplit : Finset.Ico (m + 1) (b + 1) = insert (m + 1) (Finset.Ico (m + 2) (b + 1)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [cksTailWeight, cksTailWeight, hsplit, Finset.sum_insert (by simp)]
    ring
  · have h1 : Finset.Ico (m + 1) (b + 1) = ∅ := Finset.Ico_eq_empty (by omega)
    have h2 : Finset.Ico (m + 2) (b + 1) = ∅ := Finset.Ico_eq_empty (by omega)
    rw [cksTailWeight, cksTailWeight, h1, h2, Finset.sum_empty, sub_self,
      binomChebWeight_eq_zero_of_gt (by omega)]

theorem cksTailWeight_eq_zero_of_ge {b m : ℕ} (h : b ≤ m) : cksTailWeight b m = 0 := by
  rw [cksTailWeight, Finset.Ico_eq_empty (by omega), Finset.sum_empty]

/-- Exact CKS telescoping identity: for every `b ≥ 1` and `x : ℝ`,
`x * (2 * ∑_{m=0}^{b-1} (-1)^m cksTailWeight b m · T_{2m+1}(x)) = 1 - (1 - x^2)^b`. -/
theorem mul_cksFullPoly_eq {b : ℕ} (hb : 1 ≤ b) (x : ℝ) :
    x * (2 * ∑ m ∈ Finset.range b,
        (-1 : ℝ) ^ m * cksTailWeight b m *
          (Polynomial.Chebyshev.T ℝ ((2 * m + 1 : ℕ) : ℤ)).eval x) =
      1 - (1 - x ^ 2) ^ b := by
  have hmulT : ∀ m : ℕ, 2 * x * (Polynomial.Chebyshev.T ℝ ((2 * m + 1 : ℕ) : ℤ)).eval x =
      (Polynomial.Chebyshev.T ℝ ((2 * m + 2 : ℕ) : ℤ)).eval x +
        (Polynomial.Chebyshev.T ℝ ((2 * m : ℕ) : ℤ)).eval x := fun m ↦ by
    have h := congrArg (Polynomial.eval x)
      (Polynomial.Chebyshev.T_mul_T ℝ 1 ((2 * m + 1 : ℕ) : ℤ))
    simp only [Polynomial.Chebyshev.T_one, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, Polynomial.eval_add] at h
    have h1 : (1 : ℤ) + ((2 * m + 1 : ℕ) : ℤ) = ((2 * m + 2 : ℕ) : ℤ) := by omega
    have h2 : (1 : ℤ) - ((2 * m + 1 : ℕ) : ℤ) = -((2 * m : ℕ) : ℤ) := by omega
    rw [h1, h2, Polynomial.Chebyshev.T_neg] at h
    linarith
  have hLHS : x * (2 * ∑ m ∈ Finset.range b,
      (-1 : ℝ) ^ m * cksTailWeight b m *
        (Polynomial.Chebyshev.T ℝ ((2 * m + 1 : ℕ) : ℤ)).eval x) =
      (∑ m ∈ Finset.range b,
        (-1 : ℝ) ^ m * cksTailWeight b m *
          (Polynomial.Chebyshev.T ℝ ((2 * m : ℕ) : ℤ)).eval x) +
      (∑ m ∈ Finset.range b,
        (-1 : ℝ) ^ m * cksTailWeight b m *
          (Polynomial.Chebyshev.T ℝ ((2 * (m + 1) : ℕ) : ℤ)).eval x) := by
    rw [← mul_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have h2m : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h2m]
    linear_combination (-1 : ℝ) ^ m * cksTailWeight b m * hmulT m
  rw [hLHS, one_sub_sq_pow_eq_chebyshev b x]
  have hsum1 : ∑ m ∈ Finset.range b,
      (-1 : ℝ) ^ m * cksTailWeight b m *
        (Polynomial.Chebyshev.T ℝ ((2 * m : ℕ) : ℤ)).eval x =
      cksTailWeight b 0 +
      ∑ m ∈ Finset.range (b - 1),
        (-1 : ℝ) ^ (m + 1) * cksTailWeight b (m + 1) *
          (Polynomial.Chebyshev.T ℝ ((2 * (m + 1) : ℕ) : ℤ)).eval x := by
    have hb1 : b = (b - 1) + 1 := by omega
    conv_lhs => arg 1; rw [hb1]
    rw [Finset.sum_range_succ']
    simp [Polynomial.Chebyshev.T_zero, add_comm]
  have hsum2 : ∑ m ∈ Finset.range b,
      (-1 : ℝ) ^ m * cksTailWeight b m *
        (Polynomial.Chebyshev.T ℝ ((2 * (m + 1) : ℕ) : ℤ)).eval x =
      (∑ m ∈ Finset.range (b - 1),
        (-1 : ℝ) ^ m * cksTailWeight b m *
          (Polynomial.Chebyshev.T ℝ ((2 * (m + 1) : ℕ) : ℤ)).eval x) +
      (-1 : ℝ) ^ (b - 1) * cksTailWeight b (b - 1) *
        (Polynomial.Chebyshev.T ℝ ((2 * b : ℕ) : ℤ)).eval x := by
    have hb1 : b = (b - 1) + 1 := by omega
    conv_lhs => rw [hb1]
    rw [Finset.sum_range_succ, ← hb1]
  have hcomb : (∑ m ∈ Finset.range (b - 1),
        (-1 : ℝ) ^ (m + 1) * cksTailWeight b (m + 1) *
          (Polynomial.Chebyshev.T ℝ ((2 * (m + 1) : ℕ) : ℤ)).eval x) +
      (∑ m ∈ Finset.range (b - 1),
        (-1 : ℝ) ^ m * cksTailWeight b m *
          (Polynomial.Chebyshev.T ℝ ((2 * (m + 1) : ℕ) : ℤ)).eval x) =
      -∑ m ∈ Finset.range (b - 1),
        (-1 : ℝ) ^ (m + 1) * binomChebWeight b (m + 1) *
          (Polynomial.Chebyshev.T ℝ ((2 * (m + 1) : ℕ) : ℤ)).eval x := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hdiff := cksTailWeight_sub_succ b m
    have hp : (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ m) := by ring
    rw [← hdiff, hp]; ring
  have hlast : (-1 : ℝ) ^ (b - 1) * cksTailWeight b (b - 1) *
      (Polynomial.Chebyshev.T ℝ ((2 * b : ℕ) : ℤ)).eval x =
      -((-1 : ℝ) ^ b * binomChebWeight b b *
        (Polynomial.Chebyshev.T ℝ ((2 * b : ℕ) : ℤ)).eval x) := by
    have hlast_w : cksTailWeight b (b - 1) = binomChebWeight b b := by
      have h := cksTailWeight_sub_succ b (b - 1)
      have hb1 : b - 1 + 1 = b := by omega
      rw [hb1, cksTailWeight_eq_zero_of_ge le_rfl, sub_zero] at h
      exact h
    have hp : (-1 : ℝ) ^ b = -((-1 : ℝ) ^ (b - 1)) := by
      have hb1 : b = (b - 1) + 1 := by omega
      conv_lhs => rw [hb1]
      ring
    rw [hlast_w, hp]; ring
  have hrhs_split : ∑ m ∈ Finset.range (b + 1),
      (-1 : ℝ) ^ m * binomChebWeight b m *
        (Polynomial.Chebyshev.T ℝ ((2 * m : ℕ) : ℤ)).eval x =
      binomChebWeight b 0 +
      (∑ m ∈ Finset.range (b - 1),
        (-1 : ℝ) ^ (m + 1) * binomChebWeight b (m + 1) *
          (Polynomial.Chebyshev.T ℝ ((2 * (m + 1) : ℕ) : ℤ)).eval x) +
      (-1 : ℝ) ^ b * binomChebWeight b b *
        (Polynomial.Chebyshev.T ℝ ((2 * b : ℕ) : ℤ)).eval x := by
    rw [Finset.sum_range_succ']
    have hb1 : b = (b - 1) + 1 := by omega
    conv_lhs => arg 1; rw [hb1]
    rw [Finset.sum_range_succ, ← hb1]
    simp [Polynomial.Chebyshev.T_zero]; ring
  rw [hsum1, hsum2, hrhs_split, cksTailWeight_zero]
  linarith [hcomb, hlast]

/-- Real odd Chebyshev coefficients of the truncated CKS matrix-inversion polynomial. -/
noncomputable def cksRealCoeffs (b m₀ : ℕ) : Fin (2 * m₀ + 2) → ℝ := fun j ↦
  if j.1 % 2 = 1 then
    2 * (-1 : ℝ) ^ (j.1 / 2) * cksTailWeight b (j.1 / 2)
  else 0

/-- Complex Chebyshev coefficients for `pseudoinvBlockEncoding`. -/
noncomputable def cksCoeffs (b m₀ : ℕ) : Fin (2 * m₀ + 2) → ℂ := fun j ↦ (cksRealCoeffs b m₀ j : ℂ)

/-- Explicit ℓ₁-normalization constant `L = ∑ |c_j|` of `pseudoinvBlockEncoding`. -/
noncomputable def cksNorm (b m₀ : ℕ) : ℝ :=
  ∑ j : Fin (2 * m₀ + 2), ‖cksCoeffs b m₀ j‖

theorem cksNorm_bounds {b : ℕ} (hb : 1 ≤ b) (m₀ : ℕ) :
    1 ≤ cksNorm b m₀ ∧ cksNorm b m₀ ≤ 2 * ((m₀ : ℝ) + 1) := by
  have heq : cksNorm b m₀ = ∑ m ∈ Finset.range (m₀ + 1), 2 * cksTailWeight b m := by
    rw [cksNorm]
    refine sum_fin_odd_only (m₀ := m₀)
      (f := fun m ↦ 2 * cksTailWeight b m)
      (g := fun j ↦ ‖cksCoeffs b m₀ j‖)
      (fun m _ ↦ by
        have hmod : (2 * m + 1) % 2 = 1 := by omega
        have hdiv : (2 * m + 1) / 2 = m := by omega
        simp only [cksCoeffs, cksRealCoeffs, hmod, hdiv, ↓reduceIte, Complex.norm_real,
          Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (cksTailWeight_nonneg b m)])
      (fun j hj ↦ by simp [cksCoeffs, cksRealCoeffs, hj])
  rw [heq]
  constructor
  · have h0 : 1 ≤ 2 * cksTailWeight b 0 := by
      rw [cksTailWeight_zero]
      linarith [binomChebWeight_zero_le_half hb]
    exact h0.trans (Finset.single_le_sum (f := fun m ↦ 2 * cksTailWeight b m)
      (fun m _ ↦ by linarith [cksTailWeight_nonneg b m])
      (Finset.mem_range.mpr (Nat.zero_lt_succ m₀)))
  · calc ∑ m ∈ Finset.range (m₀ + 1), 2 * cksTailWeight b m
        ≤ ∑ _m ∈ Finset.range (m₀ + 1), (2 : ℝ) :=
          Finset.sum_le_sum fun m _ ↦ by linarith [cksTailWeight_le_one b m]
      _ = 2 * ((m₀ : ℝ) + 1) := by simp; ring

/-- Scalar evaluation of the truncated odd CKS polynomial. -/
noncomputable def cksPolyEval (b m₀ : ℕ) (x : ℝ) : ℝ :=
  ∑ j : Fin (2 * m₀ + 2),
    cksRealCoeffs b m₀ j * (Polynomial.Chebyshev.T ℝ (j.1 : ℤ)).eval x

theorem cksPolyEval_zero (b m₀ : ℕ) : cksPolyEval b m₀ 0 = 0 := by
  rw [cksPolyEval]
  rw [sum_fin_odd_only (m₀ := m₀)
    (f := fun m ↦ 2 * (-1 : ℝ) ^ m * cksTailWeight b m *
      (Polynomial.Chebyshev.T ℝ ((2 * m + 1 : ℕ) : ℤ)).eval 0)
    (g := fun j ↦ cksRealCoeffs b m₀ j * (Polynomial.Chebyshev.T ℝ (j.1 : ℤ)).eval 0)
    (fun m _ ↦ by
      have hmod : (2 * m + 1) % 2 = 1 := by omega
      have hdiv : (2 * m + 1) / 2 = m := by omega
      simp [cksRealCoeffs, hmod, hdiv])
    (fun j hj ↦ by simp [cksRealCoeffs, hj])]
  refine Finset.sum_eq_zero fun m _ ↦ by simp

/-- Pointwise approximation error of `cksPolyEval b m₀ x` to `x⁻¹` for `κ⁻¹ ≤ |x| ≤ 1`. -/
theorem abs_cksPolyEval_sub_inv_le {κ : ℝ} (hκ : 1 ≤ κ) {b : ℕ} (hb : 1 ≤ b) (m₀ : ℕ)
    {x : ℝ} (hx_lo : κ⁻¹ ≤ |x|) (hx_hi : |x| ≤ 1) :
    |cksPolyEval b m₀ x - x⁻¹| ≤
      κ * Real.exp (-(b : ℝ) / κ ^ 2) +
        4 * (b : ℝ) * Real.exp (-((m₀ + 1 : ℝ) ^ 2) / (b : ℝ)) := by
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hx_ne : x ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hx_lo
    linarith [inv_pos.mpr hκ_pos]
  have hpoly_eq : cksPolyEval b m₀ x =
      ∑ m ∈ Finset.range (m₀ + 1),
        2 * (-1 : ℝ) ^ m * cksTailWeight b m *
          (Polynomial.Chebyshev.T ℝ ((2 * m + 1 : ℕ) : ℤ)).eval x := by
    rw [cksPolyEval]
    exact sum_fin_odd_only (m₀ := m₀)
      (f := fun m ↦ 2 * (-1 : ℝ) ^ m * cksTailWeight b m *
        (Polynomial.Chebyshev.T ℝ ((2 * m + 1 : ℕ) : ℤ)).eval x)
      (g := fun j ↦ cksRealCoeffs b m₀ j * (Polynomial.Chebyshev.T ℝ (j.1 : ℤ)).eval x)
      (fun m _ ↦ by
        have hmod : (2 * m + 1) % 2 = 1 := by omega
        have hdiv : (2 * m + 1) / 2 = m := by omega
        simp [cksRealCoeffs, hmod, hdiv])
      (fun j hj ↦ by simp [cksRealCoeffs, hj])
  set Pfull : ℝ := 2 * ∑ m ∈ Finset.range b,
    (-1 : ℝ) ^ m * cksTailWeight b m *
      (Polynomial.Chebyshev.T ℝ ((2 * m + 1 : ℕ) : ℤ)).eval x
  have hfull_err : |Pfull - x⁻¹| ≤ κ * Real.exp (-(b : ℝ) / κ ^ 2) := by
    have hid := mul_cksFullPoly_eq hb x
    have hdiff : Pfull - x⁻¹ = -((1 - x ^ 2) ^ b / x) := by
      have h1 : x * (Pfull - x⁻¹) = -(1 - x ^ 2) ^ b := by
        rw [mul_sub, mul_inv_cancel₀ hx_ne, hid]; ring
      field_simp [hx_ne]
      linarith
    rw [hdiff, abs_neg, abs_div]
    have hx_sq_le : x ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg x]
    have hx_sq_ge : κ⁻¹ ^ 2 ≤ x ^ 2 := by
      conv_rhs => rw [← sq_abs]
      exact pow_le_pow_left₀ (inv_nonneg.mpr hκ_pos.le) hx_lo 2
    have hu0 : 0 ≤ 1 - x ^ 2 := by linarith
    have hu_le : 1 - x ^ 2 ≤ Real.exp (-(1 / κ ^ 2)) := by
      have hinv : 1 / κ ^ 2 = κ⁻¹ ^ 2 := by rw [one_div, inv_pow]
      have hexp := Real.add_one_le_exp (-(1 / κ ^ 2))
      linarith
    have hpow_le : (1 - x ^ 2) ^ b ≤ Real.exp (-(b : ℝ) / κ ^ 2) := by
      calc (1 - x ^ 2) ^ b
          ≤ (Real.exp (-(1 / κ ^ 2))) ^ b := pow_le_pow_left₀ hu0 hu_le b
        _ = Real.exp ((b : ℝ) * -(1 / κ ^ 2)) := (Real.exp_nat_mul _ b).symm
        _ = Real.exp (-(b : ℝ) / κ ^ 2) := by congr 1; ring
    rw [abs_of_nonneg (pow_nonneg hu0 b), div_eq_mul_inv, mul_comm]
    have hinv_le : |x|⁻¹ ≤ κ := by
      rw [inv_le_comm₀ (abs_pos.mpr hx_ne) hκ_pos]; exact hx_lo
    exact mul_le_mul hinv_le hpow_le (pow_nonneg hu0 b) hκ_pos.le
  have htrunc_err : |cksPolyEval b m₀ x - Pfull| ≤
      4 * (b : ℝ) * Real.exp (-((m₀ + 1 : ℝ) ^ 2) / (b : ℝ)) := by
    have hPfull' : Pfull = ∑ m ∈ Finset.range b,
        2 * (-1 : ℝ) ^ m * cksTailWeight b m *
          (Polynomial.Chebyshev.T ℝ ((2 * m + 1 : ℕ) : ℤ)).eval x := by
      simp only [Pfull, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hpoly_eq, hPfull']
    by_cases hmb : m₀ + 1 ≤ b
    · have hsplit := Finset.sum_range_add_sum_Ico
        (fun m ↦ 2 * (-1 : ℝ) ^ m * cksTailWeight b m *
          (Polynomial.Chebyshev.T ℝ ((2 * m + 1 : ℕ) : ℤ)).eval x) hmb
      have hsub : (∑ m ∈ Finset.range (m₀ + 1),
            2 * (-1 : ℝ) ^ m * cksTailWeight b m *
              (Polynomial.Chebyshev.T ℝ ((2 * m + 1 : ℕ) : ℤ)).eval x) -
          (∑ m ∈ Finset.range b,
            2 * (-1 : ℝ) ^ m * cksTailWeight b m *
              (Polynomial.Chebyshev.T ℝ ((2 * m + 1 : ℕ) : ℤ)).eval x) =
          -(∑ m ∈ Finset.Ico (m₀ + 1) b,
            2 * (-1 : ℝ) ^ m * cksTailWeight b m *
              (Polynomial.Chebyshev.T ℝ ((2 * m + 1 : ℕ) : ℤ)).eval x) := by linarith
      rw [hsub, abs_neg]
      calc |∑ m ∈ Finset.Ico (m₀ + 1) b,
            2 * (-1 : ℝ) ^ m * cksTailWeight b m *
              (Polynomial.Chebyshev.T ℝ ((2 * m + 1 : ℕ) : ℤ)).eval x|
          ≤ ∑ m ∈ Finset.Ico (m₀ + 1) b,
              |2 * (-1 : ℝ) ^ m * cksTailWeight b m *
                (Polynomial.Chebyshev.T ℝ ((2 * m + 1 : ℕ) : ℤ)).eval x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.Ico (m₀ + 1) b,
              4 * Real.exp (-((m₀ + 1 : ℝ) ^ 2) / (b : ℝ)) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            rw [Finset.mem_Ico] at hm
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_pow, abs_neg, abs_one, one_pow, mul_one,
              abs_of_nonneg (cksTailWeight_nonneg b m)]
            have hT1 := abs_chebyshev_T_le_one (2 * m + 1) hx_hi
            have hwt_le : cksTailWeight b m ≤ 2 * Real.exp (-((m₀ + 1 : ℝ) ^ 2) / (b : ℝ)) := by
              calc cksTailWeight b m
                  ≤ ∑ j ∈ Finset.Ico (m₀ + 1) (b + 1), binomChebWeight b j := by
                    refine Finset.sum_le_sum_of_subset_of_nonneg ?_
                      (fun j _ _ ↦ binomChebWeight_nonneg b j)
                    intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
                _ ≤ 2 * Real.exp (-(((m₀ + 1 : ℕ) : ℝ) ^ 2) / (b : ℝ)) :=
                    sum_binomChebWeight_tail_le hb (by omega)
                _ = 2 * Real.exp (-((m₀ + 1 : ℝ) ^ 2) / (b : ℝ)) := by push_cast; rfl
            calc 2 * cksTailWeight b m *
                  |(Polynomial.Chebyshev.T ℝ ((2 * m + 1 : ℕ) : ℤ)).eval x|
                ≤ 2 * cksTailWeight b m * 1 :=
                  mul_le_mul_of_nonneg_left hT1 (by linarith [cksTailWeight_nonneg b m])
              _ ≤ 4 * Real.exp (-((m₀ + 1 : ℝ) ^ 2) / (b : ℝ)) := by linarith
        _ = ((Finset.Ico (m₀ + 1) b).card : ℝ) *
              (4 * Real.exp (-((m₀ + 1 : ℝ) ^ 2) / (b : ℝ))) := by
            simp
        _ ≤ (b : ℝ) * (4 * Real.exp (-((m₀ + 1 : ℝ) ^ 2) / (b : ℝ))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast
              (show (Finset.Ico (m₀ + 1) b).card ≤ b by rw [Nat.card_Ico]; exact Nat.sub_le _ _)
        _ = 4 * (b : ℝ) * Real.exp (-((m₀ + 1 : ℝ) ^ 2) / (b : ℝ)) := by ring
    · have hbm : b ≤ m₀ + 1 := by omega
      have heq : (∑ m ∈ Finset.range (m₀ + 1),
            2 * (-1 : ℝ) ^ m * cksTailWeight b m *
              (Polynomial.Chebyshev.T ℝ ((2 * m + 1 : ℕ) : ℤ)).eval x) =
          (∑ m ∈ Finset.range b,
            2 * (-1 : ℝ) ^ m * cksTailWeight b m *
              (Polynomial.Chebyshev.T ℝ ((2 * m + 1 : ℕ) : ℤ)).eval x) := by
        refine (Finset.sum_subset (Finset.range_mono hbm) fun m _ hm ↦ ?_).symm
        rw [Finset.mem_range] at hm
        simp [cksTailWeight_eq_zero_of_ge (show b ≤ m by omega)]
      rw [heq, sub_self, abs_zero]
      positivity
  calc |cksPolyEval b m₀ x - x⁻¹|
      = |(cksPolyEval b m₀ x - Pfull) + (Pfull - x⁻¹)| := by ring_nf
    _ ≤ |cksPolyEval b m₀ x - Pfull| + |Pfull - x⁻¹| := abs_add_le _ _
    _ ≤ 4 * (b : ℝ) * Real.exp (-((m₀ + 1 : ℝ) ^ 2) / (b : ℝ)) +
        κ * Real.exp (-(b : ℝ) / κ ^ 2) := add_le_add htrunc_err hfull_err
    _ = κ * Real.exp (-(b : ℝ) / κ ^ 2) +
        4 * (b : ℝ) * Real.exp (-((m₀ + 1 : ℝ) ^ 2) / (b : ℝ)) := add_comm _ _

/-- CKS iteration parameter `b = max 1 ⌈κ^2 log(4 κ / ε)⌉`. -/
noncomputable def cksParamB (κ ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (κ ^ 2 * Real.log (4 * κ / ε)))

theorem one_le_cksParamB (κ ε : ℝ) : 1 ≤ cksParamB κ ε := le_max_left 1 _

theorem cksParamB_le {κ ε : ℝ} (hκ : 1 ≤ κ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (cksParamB κ ε : ℝ) ≤ κ ^ 2 * Real.log (4 * κ / ε) + 1 := by
  have hlog : 0 ≤ Real.log (4 * κ / ε) := Real.log_nonneg (by rw [one_le_div hε0]; linarith)
  have hnn : 0 ≤ κ ^ 2 * Real.log (4 * κ / ε) := by positivity
  rw [cksParamB, Nat.cast_max, Nat.cast_one]
  exact max_le (by linarith) (Nat.ceil_lt_add_one hnn).le

/-- CKS Chebyshev truncation parameter `m₀ = ⌈√(b · log(16 b / ε))⌉` (degree `2 m₀ + 1`). -/
noncomputable def cksParamM (κ ε : ℝ) : ℕ :=
  Nat.ceil (Real.sqrt ((cksParamB κ ε : ℝ) * Real.log (16 * (cksParamB κ ε : ℝ) / ε)))

theorem cksParamM_le (κ ε : ℝ) :
    (cksParamM κ ε : ℝ) ≤
      Real.sqrt ((cksParamB κ ε : ℝ) * Real.log (16 * (cksParamB κ ε : ℝ) / ε)) + 1 :=
  (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le

theorem abs_cksPolyEval_le_cksNorm (b m₀ : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |cksPolyEval b m₀ x| ≤ cksNorm b m₀ := by
  rw [cksPolyEval, cksNorm]
  calc |∑ j : Fin (2 * m₀ + 2),
          cksRealCoeffs b m₀ j * (Polynomial.Chebyshev.T ℝ (j.1 : ℤ)).eval x|
      ≤ ∑ j : Fin (2 * m₀ + 2),
          |cksRealCoeffs b m₀ j * (Polynomial.Chebyshev.T ℝ (j.1 : ℤ)).eval x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin (2 * m₀ + 2), ‖cksCoeffs b m₀ j‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, cksCoeffs, Complex.norm_real, Real.norm_eq_abs]
        calc |cksRealCoeffs b m₀ j| * |(Polynomial.Chebyshev.T ℝ (j.1 : ℤ)).eval x|
            ≤ |cksRealCoeffs b m₀ j| * 1 :=
              mul_le_mul_of_nonneg_left (abs_chebyshev_T_le_one j.1 hx) (abs_nonneg _)
          _ = |cksRealCoeffs b m₀ j| := mul_one _

theorem abs_cksPolyEval_sub_inv_le_half {κ ε : ℝ} (hκ : 1 ≤ κ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {x : ℝ} (hx_lo : κ⁻¹ ≤ |x|) (hx_hi : |x| ≤ 1) :
    |cksPolyEval (cksParamB κ ε) (cksParamM κ ε) x - x⁻¹| ≤ ε / 2 := by
  set b := cksParamB κ ε
  set m₀ := cksParamM κ ε
  have hb : 1 ≤ b := one_le_cksParamB κ ε
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have h1 : κ * Real.exp (-(b : ℝ) / κ ^ 2) ≤ ε / 4 := by
    have hb_ge : κ ^ 2 * Real.log (4 * κ / ε) ≤ (b : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have harg : -(b : ℝ) / κ ^ 2 ≤ -Real.log (4 * κ / ε) := by
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
      linarith
    calc κ * Real.exp (-(b : ℝ) / κ ^ 2)
        ≤ κ * Real.exp (-Real.log (4 * κ / ε)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hκ_pos.le
      _ = κ * (4 * κ / ε)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = ε / 4 := by field_simp [hκ_pos.ne', hε0.ne']
  have h2 : 4 * (b : ℝ) * Real.exp (-((m₀ + 1 : ℝ) ^ 2) / (b : ℝ)) ≤ ε / 4 := by
    have h16 : 1 < 16 * (b : ℝ) / ε := by
      rw [one_lt_div hε0]
      have : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr hb
      linarith
    have hlog_pos : 0 < Real.log (16 * (b : ℝ) / ε) := Real.log_pos h16
    have hm_ge : Real.sqrt ((b : ℝ) * Real.log (16 * (b : ℝ) / ε)) ≤ (m₀ : ℝ) + 1 := by
      have hceil : Real.sqrt ((b : ℝ) * Real.log (16 * (b : ℝ) / ε)) ≤ (m₀ : ℝ) := Nat.le_ceil _
      linarith
    have hsq : (b : ℝ) * Real.log (16 * (b : ℝ) / ε) ≤ ((m₀ : ℝ) + 1) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hm_ge 2
      rwa [Real.sq_sqrt (by positivity)] at this
    have harg : -((m₀ + 1 : ℝ) ^ 2) / (b : ℝ) ≤ -Real.log (16 * (b : ℝ) / ε) := by
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ hb_pos]
      linarith
    calc 4 * (b : ℝ) * Real.exp (-((m₀ + 1 : ℝ) ^ 2) / (b : ℝ))
        ≤ 4 * (b : ℝ) * Real.exp (-Real.log (16 * (b : ℝ) / ε)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by positivity)
      _ = 4 * (b : ℝ) * (16 * (b : ℝ) / ε)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = ε / 4 := by field_simp [hb_pos.ne', hε0.ne']; ring
  exact (abs_cksPolyEval_sub_inv_le hκ hb m₀ hx_lo hx_hi).trans (by linarith)

/-- For every `1 ≤ κ` and `0 < ε ≤ 1`, the CKS ℓ₁-norm satisfies `κ ≤ 2 * cksNorm b m₀`,
so scaling `pseudoinvBlockEncoding` by `2` unconditionally produces a contraction of norm `≤ 1`. -/
theorem kappa_le_two_mul_cksNorm {κ ε : ℝ} (hκ : 1 ≤ κ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    κ ≤ 2 * cksNorm (cksParamB κ ε) (cksParamM κ ε) := by
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hinv_nn : 0 ≤ κ⁻¹ := inv_nonneg.mpr hκ_pos.le
  have habs_inv : |κ⁻¹| = κ⁻¹ := abs_of_nonneg hinv_nn
  have hlo : κ⁻¹ ≤ |κ⁻¹| := by rw [habs_inv]
  have hhi : |κ⁻¹| ≤ 1 := by rw [habs_inv]; exact inv_le_one_of_one_le₀ hκ
  have herr := abs_cksPolyEval_sub_inv_le_half hκ hε0 hε1 hlo hhi
  rw [inv_inv] at herr
  have hval := abs_cksPolyEval_le_cksNorm (cksParamB κ ε) (cksParamM κ ε) hhi
  have hL1 : 1 ≤ cksNorm (cksParamB κ ε) (cksParamM κ ε) :=
    (cksNorm_bounds (one_le_cksParamB κ ε) _).1
  linarith [(abs_le.mp herr).1, le_abs_self (cksPolyEval (cksParamB κ ε) (cksParamM κ ε) κ⁻¹)]

/-- Explicit unitary circuit for **Lemma B.5 (`lemma: matrixinversion`, `main.tex:733-735`)**
implementing the odd CKS Chebyshev polynomial `(cksNorm b m₀)⁻¹ • P_{b, m₀}(B)` using `2 * m₀ + 1`
controlled calls to `U` / `Uᴴ`. -/
noncomputable def pseudoinvBlockEncoding {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] (a₀ : α) (b m₀ : ℕ)
    (U : Matrix (α × σ) (α × σ) ℂ) :
    Matrix ((Fin (2 * m₀ + 2) × (Fin 2 × α)) × σ)
           ((Fin (2 * m₀ + 2) × (Fin 2 × α)) × σ) ℂ :=
  chebyshevPolyBlockEncoding ((0 : Fin 2), a₀) (2 * m₀ + 1) (cksCoeffs b m₀)
    (hermitianizeBlockEncoding U)

/-- **Lemma B.5 (`lemma: matrixinversion`, `main.tex:733-735`)**: Given an `ε₀`-approximate unitary
block encoding `U` of a Hermitian contraction `A` whose nonzero eigenvalues satisfy `κ⁻¹ ≤ |λ|`,
`pseudoinvBlockEncoding` produces an `ε`-approximate unitary block encoding of
`(cksNorm b m₀)⁻¹ • hermPseudoinv hA` using `2 * m₀ + 1 = O(κ log(κ / ε))` calls to `U` / `Uᴴ`,
whenever `3 * (2 * m₀ + 1) * √ε₀ ≤ ε / 2`. When `A` is nonsingular, `hermPseudoinv hA` is `A⁻¹`. -/
theorem isApproxBlockEncoding_pseudoinv {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] {a₀ : α} {κ ε ε₀ : ℝ}
    (hκ : 1 ≤ κ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {U : Matrix (α × σ) (α × σ) ℂ} {A : Matrix σ σ ℂ}
    (hU : IsApproxBlockEncoding a₀ ε₀ U A) (hA : A.IsHermitian) (hAn : ‖A‖ ≤ 1)
    (hspec : ∀ i, hA.eigenvalues i = 0 ∨ κ⁻¹ ≤ |hA.eigenvalues i|)
    (hε₀ : 3 * ((2 * cksParamM κ ε + 1 : ℕ) : ℝ) * Real.sqrt ε₀ ≤ ε / 2) :
    IsApproxBlockEncoding ((0 : Fin (2 * cksParamM κ ε + 2)), ((0 : Fin 2), a₀)) ε
      (pseudoinvBlockEncoding a₀ (cksParamB κ ε) (cksParamM κ ε) U)
      (((cksNorm (cksParamB κ ε) (cksParamM κ ε) : ℝ) : ℂ)⁻¹ • hermPseudoinv hA) where
  unitary :=
    chebyshevPolyBlockEncoding_mem_unitaryGroup ((0 : Fin 2), a₀) _ _
      (hermitianizeBlockEncoding_mem_unitaryGroup hU.unitary)
  error_nonneg := hε0.le
  norm_sub_le := by
    set b := cksParamB κ ε
    set m₀ := cksParamM κ ε
    have hb : 1 ≤ b := le_max_left _ _
    have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
    have hL := cksNorm_bounds hb m₀
    have hL_pos : 0 < cksNorm b m₀ := lt_of_lt_of_le zero_lt_one hL.1
    have hUH := hU.hermitianize hA
    set B := topLeftBlock ((0 : Fin 2), a₀) (hermitianizeBlockEncoding U)
    have hB_herm : B.IsHermitian := isHermitian_topLeftBlock_hermitianize a₀ U
    have hB_norm : ‖B‖ ≤ 1 :=
      (l2_opNorm_topLeftBlock_le _ _).trans (l2_opNorm_le_one_of_unitary hUH.unitary)
    have hBA : ‖B - A‖ ≤ ε₀ := hUH.norm_sub_le
    rw [pseudoinvBlockEncoding, topLeftBlock_chebyshevPolyBlockEncoding ((0 : Fin 2), a₀)
      (2 * m₀ + 1) (cksCoeffs b m₀) hL_pos hUH.unitary hB_herm, ← cksNorm, ← smul_sub,
      norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hL_pos.le]
    have hcfc_A : ∑ j : Fin (2 * m₀ + 2),
        cksCoeffs b m₀ j • Polynomial.aeval A (Polynomial.Chebyshev.T ℂ (j.1 : ℤ)) =
        hA.cfc (cksPolyEval b m₀) :=
      sum_real_chebyshev_eq_cfc hA (cksRealCoeffs b m₀)
    have hpert : ‖(∑ j : Fin (2 * m₀ + 2),
          cksCoeffs b m₀ j • Polynomial.aeval B (Polynomial.Chebyshev.T ℂ (j.1 : ℤ))) -
        hA.cfc (cksPolyEval b m₀)‖ ≤
        cksNorm b m₀ * (3 * ((2 * m₀ + 1 : ℕ) : ℝ) * Real.sqrt ε₀) := by
      rw [← hcfc_A, ← Finset.sum_sub_distrib]
      simp_rw [← smul_sub]
      calc ‖∑ j : Fin (2 * m₀ + 2),
              cksCoeffs b m₀ j •
                (Polynomial.aeval B (Polynomial.Chebyshev.T ℂ (j.1 : ℤ)) -
                  Polynomial.aeval A (Polynomial.Chebyshev.T ℂ (j.1 : ℤ)))‖
          ≤ ∑ j : Fin (2 * m₀ + 2),
              ‖cksCoeffs b m₀ j‖ *
                ‖Polynomial.aeval B (Polynomial.Chebyshev.T ℂ (j.1 : ℤ)) -
                  Polynomial.aeval A (Polynomial.Chebyshev.T ℂ (j.1 : ℤ))‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
            rw [norm_smul]
        _ ≤ ∑ j : Fin (2 * m₀ + 2),
              ‖cksCoeffs b m₀ j‖ * (3 * (j.1 : ℝ) * Real.sqrt ‖B - A‖) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
              (l2_opNorm_aeval_chebyshev_sub_le hA hB_herm hAn hB_norm j.1) (norm_nonneg _)
        _ ≤ ∑ j : Fin (2 * m₀ + 2),
              ‖cksCoeffs b m₀ j‖ * (3 * ((2 * m₀ + 1 : ℕ) : ℝ) * Real.sqrt ε₀) := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            have hj : (j.1 : ℝ) ≤ ((2 * m₀ + 1 : ℕ) : ℝ) := by
              exact_mod_cast (show j.1 ≤ 2 * m₀ + 1 by omega)
            exact mul_le_mul (by linarith) (Real.sqrt_le_sqrt hBA) (Real.sqrt_nonneg _)
              (by positivity)
        _ = cksNorm b m₀ * (3 * ((2 * m₀ + 1 : ℕ) : ℝ) * Real.sqrt ε₀) :=
            (Finset.sum_mul _ _ _).symm
    have hpoly_err : ‖hA.cfc (cksPolyEval b m₀) - hermPseudoinv hA‖ ≤ ε / 2 := by
      rw [hermPseudoinv, cfc_sub_cfc]
      refine l2_opNorm_cfc_le hA _ (by linarith) fun i ↦ ?_
      rcases hspec i with h0 | hlo
      · simp [h0, cksPolyEval_zero]; linarith
      · have hne : hA.eigenvalues i ≠ 0 := by
          intro hz; rw [hz, abs_zero] at hlo; linarith [inv_pos.mpr hκ_pos]
        simp only [hne, ↓reduceIte]
        have hhi : |hA.eigenvalues i| ≤ 1 := (abs_eigenvalues_le_l2_opNorm hA i).trans hAn
        exact abs_cksPolyEval_sub_inv_le_half hκ hε0 hε1 hlo hhi
    have htri : ‖(∑ j : Fin (2 * m₀ + 2),
          cksCoeffs b m₀ j • Polynomial.aeval B (Polynomial.Chebyshev.T ℂ (j.1 : ℤ))) -
        hermPseudoinv hA‖ ≤
        cksNorm b m₀ * (3 * ((2 * m₀ + 1 : ℕ) : ℝ) * Real.sqrt ε₀) + ε / 2 := by
      calc ‖(∑ j : Fin (2 * m₀ + 2),
              cksCoeffs b m₀ j • Polynomial.aeval B (Polynomial.Chebyshev.T ℂ (j.1 : ℤ))) -
            hermPseudoinv hA‖
          = ‖((∑ j : Fin (2 * m₀ + 2),
                cksCoeffs b m₀ j • Polynomial.aeval B (Polynomial.Chebyshev.T ℂ (j.1 : ℤ))) -
              hA.cfc (cksPolyEval b m₀)) +
            (hA.cfc (cksPolyEval b m₀) - hermPseudoinv hA)‖ := by abel_nf
        _ ≤ ‖(∑ j : Fin (2 * m₀ + 2),
                cksCoeffs b m₀ j • Polynomial.aeval B (Polynomial.Chebyshev.T ℂ (j.1 : ℤ))) -
              hA.cfc (cksPolyEval b m₀)‖ +
            ‖hA.cfc (cksPolyEval b m₀) - hermPseudoinv hA‖ := norm_add_le _ _
        _ ≤ cksNorm b m₀ * (3 * ((2 * m₀ + 1 : ℕ) : ℝ) * Real.sqrt ε₀) + ε / 2 :=
            add_le_add hpert hpoly_err
    have hinv_le : (cksNorm b m₀)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL.1
    calc (cksNorm b m₀)⁻¹ *
          ‖(∑ j : Fin (2 * m₀ + 2),
              cksCoeffs b m₀ j • Polynomial.aeval B (Polynomial.Chebyshev.T ℂ (j.1 : ℤ))) -
            hermPseudoinv hA‖
        ≤ (cksNorm b m₀)⁻¹ *
            (cksNorm b m₀ * (3 * ((2 * m₀ + 1 : ℕ) : ℝ) * Real.sqrt ε₀) + ε / 2) :=
          mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hL_pos.le)
      _ = 3 * ((2 * m₀ + 1 : ℕ) : ℝ) * Real.sqrt ε₀ + (cksNorm b m₀)⁻¹ * (ε / 2) := by
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hL_pos.ne', one_mul]
      _ ≤ ε / 2 + 1 * (ε / 2) :=
          add_le_add hε₀ (mul_le_mul_of_nonneg_right hinv_le (by linarith))
      _ = ε := by ring

/-! ### Part 2: Lemma 3.6 (`lemma: powermethod`, `main.tex:528-533`) -/

/-- Recursive ancilla index type for the `k`-fold product block encoding `powBlockEncoding`. -/
abbrev PowAnc.{u} (α : Type u) : ℕ → Type u
  | 0 => PUnit.{u + 1}
  | k + 1 => α × PowAnc α k

instance instFintypePowAnc.{u} {α : Type u} [Fintype α] : ∀ k, Fintype (PowAnc α k)
  | 0 => inferInstanceAs (Fintype PUnit.{u + 1})
  | k + 1 => let _ := instFintypePowAnc (α := α) k; inferInstanceAs (Fintype (α × PowAnc α k))

instance instDecidableEqPowAnc.{u} {α : Type u} [DecidableEq α] : ∀ k, DecidableEq (PowAnc α k)
  | 0 => inferInstanceAs (DecidableEq PUnit.{u + 1})
  | k + 1 =>
    let _ := instDecidableEqPowAnc (α := α) k
    inferInstanceAs (DecidableEq (α × PowAnc α k))

/-- Distinguished zero ancilla state in `PowAnc α k`. -/
def powAncZero.{u} {α : Type u} (a₀ : α) : ∀ k, PowAnc α k
  | 0 => PUnit.unit
  | k + 1 => (a₀, powAncZero a₀ k)

/-- `k`-fold product block encoding of `A^k` built by iterating Lemma B.1 (`prodBlockEncoding`),
using exactly `k` calls to `U`. -/
def powBlockEncoding {α σ : Type*} [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]
    (U : Matrix (α × σ) (α × σ) ℂ) :
    ∀ k, Matrix (PowAnc α k × σ) (PowAnc α k × σ) ℂ
  | 0 => (1 : Matrix (PUnit × σ) (PUnit × σ) ℂ)
  | k + 1 => prodBlockEncoding U (powBlockEncoding U k)

theorem IsExactBlockEncoding.pow {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] {a₀ : α} {U : Matrix (α × σ) (α × σ) ℂ}
    {A : Matrix σ σ ℂ} (hU : IsExactBlockEncoding a₀ U A) :
    ∀ k : ℕ, IsExactBlockEncoding (powAncZero a₀ k) (powBlockEncoding U k) (A ^ k)
  | 0 =>
    { unitary := one_mem _
      block_eq := by ext i j; by_cases h : i = j <;> simp [h, powBlockEncoding] }
  | k + 1 => by
    simpa [pow_succ', powAncZero, powBlockEncoding] using
      hU.prod (hU.pow k)

theorem l2_opNorm_pow_le_one {σ : Type*} [Fintype σ] [DecidableEq σ]
    {A : Matrix σ σ ℂ} (hAn : ‖A‖ ≤ 1) : ∀ k : ℕ, ‖A ^ k‖ ≤ 1
  | 0 => by simpa using l2_opNorm_le_one_of_unitary (one_mem (Matrix.unitaryGroup σ ℂ))
  | k + 1 => by
    rw [pow_succ']
    calc ‖A * A ^ k‖ ≤ ‖A‖ * ‖A ^ k‖ := Matrix.l2_opNorm_mul A (A ^ k)
      _ ≤ 1 * 1 := mul_le_mul hAn (l2_opNorm_pow_le_one hAn k) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

theorem IsApproxBlockEncoding.pow {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] {a₀ : α} {ε : ℝ} {U : Matrix (α × σ) (α × σ) ℂ}
    {A : Matrix σ σ ℂ} (hU : IsApproxBlockEncoding a₀ ε U A) (hAn : ‖A‖ ≤ 1) :
    ∀ k : ℕ, IsApproxBlockEncoding (powAncZero a₀ k) ((k : ℝ) * ε) (powBlockEncoding U k) (A ^ k)
  | 0 =>
    { unitary := one_mem _
      error_nonneg := by simp
      norm_sub_le := by
        have h1 : topLeftBlock (powAncZero a₀ 0) (powBlockEncoding U 0) =
            (1 : Matrix σ σ ℂ) := by
          ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply, powBlockEncoding]
        simp [h1] }
  | k + 1 => by
    have ih := hU.pow hAn k
    have hprod := hU.prod ih
    have hpow_n : ‖A ^ k‖ ≤ 1 := l2_opNorm_pow_le_one hAn k
    refine
      { unitary := hprod.unitary
        error_nonneg := mul_nonneg (Nat.cast_nonneg _) hU.error_nonneg
        norm_sub_le := ?_ }
    rw [pow_succ']
    refine hprod.norm_sub_le.trans ?_
    have hmul : ε * ‖A ^ k‖ ≤ ε * 1 := mul_le_mul_of_nonneg_left hpow_n hU.error_nonneg
    push_cast; linarith

/-- Spectral expansion of `Re ⟨ψ, A^m ψ⟩` in the eigenbasis of a Hermitian matrix `A`. -/
theorem re_inner_pow_eq_sum_eigenvalues {σ : Type*} [Fintype σ] [DecidableEq σ]
    {A : Matrix σ σ ℂ} (hA : A.IsHermitian) (ψ : EuclideanSpace ℂ σ) (m : ℕ) :
    Complex.re (inner ℂ ψ (matCLM (A ^ m) ψ)) =
      ∑ i : σ, ‖inner ℂ (hA.eigenvectorBasis i) ψ‖ ^ 2 * (hA.eigenvalues i) ^ m := by
  have heig : ∀ (r : ℕ) (i : σ),
      matCLM (A ^ r) (hA.eigenvectorBasis i) =
        (((hA.eigenvalues i) ^ r : ℝ) : ℂ) • hA.eigenvectorBasis i := by
    intro r i
    induction r with
    | zero =>
      simp only [pow_zero, Complex.ofReal_one, one_smul]
      ext j; simp
    | succ s ih =>
      rw [pow_succ']
      have hmul : matCLM (A * A ^ s) (hA.eigenvectorBasis i) =
          matCLM A (matCLM (A ^ s) (hA.eigenvectorBasis i)) := by
        change Matrix.toEuclideanCLM (𝕜 := ℂ) (A * A ^ s) _ = _
        rw [map_mul]; rfl
      rw [hmul, ih, map_smul]
      have hAv : matCLM A (hA.eigenvectorBasis i) =
          (hA.eigenvalues i : ℂ) • hA.eigenvectorBasis i := by
        ext j
        simpa [Matrix.ofLp_toEuclideanCLM] using congrFun (hA.mulVec_eigenvectorBasis i) j
      rw [hAv, smul_smul, pow_succ', Complex.ofReal_mul, mul_comm]
  have hrepr : ψ = ∑ i : σ, inner ℂ (hA.eigenvectorBasis i) ψ • hA.eigenvectorBasis i :=
    (hA.eigenvectorBasis.sum_repr' ψ).symm
  have hAmψ : matCLM (A ^ m) ψ =
      ∑ i : σ, (inner ℂ (hA.eigenvectorBasis i) ψ * (((hA.eigenvalues i) ^ m : ℝ) : ℂ)) •
        hA.eigenvectorBasis i := by
    conv_lhs => rw [hrepr]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, heig m i, smul_smul, mul_comm]
  have hinner : inner ℂ ψ (matCLM (A ^ m) ψ) =
      ∑ i : σ, (‖inner ℂ (hA.eigenvectorBasis i) ψ‖ ^ 2 : ℂ) *
        (((hA.eigenvalues i) ^ m : ℝ) : ℂ) := by
    rw [hAmψ, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right]
    have hconj : inner ℂ ψ (hA.eigenvectorBasis i) =
        starRingEnd ℂ (inner ℂ (hA.eigenvectorBasis i) ψ) := by simp
    rw [hconj, mul_right_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  rw [hinner, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **Lemma 3.6 (Rayleigh quotient convergence for PSD contractions, `main.tex:528-533`)**:
For a PSD contraction `A` with largest eigenvalue `lamMax ∈ (0, 1]`, spectral gap `Δ ≥ 0`, and unit
initial state `ψ₀` with overlap `γ > 0` on the `lamMax`-eigenspace, the Rayleigh quotient
`p_{2k+1} / p_{2k}` satisfies `0 ≤ lamMax - p_{2k+1} / p_{2k} ≤ γ⁻² exp(-2 k Δ)`. -/
theorem powerMethod_rayleigh_error {σ : Type*} [Fintype σ] [DecidableEq σ]
    {A : Matrix σ σ ℂ} (hA : A.IsHermitian)
    (hA_nn : ∀ i, 0 ≤ hA.eigenvalues i)
    {lamMax Δ γ : ℝ} (hlam_pos : 0 < lamMax) (hlam_le : lamMax ≤ 1) (hΔ : 0 ≤ Δ)
    (hmax : ∀ i, hA.eigenvalues i ≤ lamMax)
    (hgap : ∀ i, hA.eigenvalues i = lamMax ∨ hA.eigenvalues i ≤ lamMax - Δ)
    {ψ₀ : EuclideanSpace ℂ σ} (hψ₀ : ‖ψ₀‖ = 1) (hγ : 0 < γ)
    (hoverlap : γ ^ 2 ≤
      ∑ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i = lamMax),
        ‖inner ℂ (hA.eigenvectorBasis i) ψ₀‖ ^ 2)
    (k : ℕ) :
    let p_even := Complex.re (inner ℂ ψ₀ (matCLM (A ^ (2 * k)) ψ₀))
    let p_odd := Complex.re (inner ℂ ψ₀ (matCLM (A ^ (2 * k + 1)) ψ₀))
    γ ^ 2 * lamMax ^ (2 * k) ≤ p_even ∧
    0 ≤ lamMax - p_odd / p_even ∧
    lamMax - p_odd / p_even ≤ γ⁻¹ ^ 2 * Real.exp (-2 * (k : ℝ) * Δ) := by
  intro p_even p_odd
  let Emax := Finset.univ.filter fun i : σ ↦ hA.eigenvalues i = lamMax
  let w : σ → ℝ := fun i ↦ ‖inner ℂ (hA.eigenvectorBasis i) ψ₀‖ ^ 2
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ sq_nonneg _
  have hw_sum : ∑ i : σ, w i = 1 := by
    have h0 := re_inner_pow_eq_sum_eigenvalues hA ψ₀ 0
    have h1 : matCLM (A ^ 0) ψ₀ = ψ₀ := by ext j; simp
    rw [h1, inner_self_eq_norm_sq_to_K, hψ₀] at h0
    simpa [w] using h0.symm
  have hpe : p_even = ∑ i : σ, w i * (hA.eigenvalues i) ^ (2 * k) :=
    re_inner_pow_eq_sum_eigenvalues hA ψ₀ (2 * k)
  have hpo : p_odd = ∑ i : σ, w i * (hA.eigenvalues i) ^ (2 * k + 1) :=
    re_inner_pow_eq_sum_eigenvalues hA ψ₀ (2 * k + 1)
  have hpe_lb : γ ^ 2 * lamMax ^ (2 * k) ≤ p_even := by
    rw [hpe]
    calc γ ^ 2 * lamMax ^ (2 * k)
        ≤ (∑ i ∈ Emax, w i) * lamMax ^ (2 * k) :=
          mul_le_mul_of_nonneg_right hoverlap (pow_nonneg hlam_pos.le _)
      _ = ∑ i ∈ Emax, w i * (hA.eigenvalues i) ^ (2 * k) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [(Finset.mem_filter.mp hi).2]
      _ ≤ ∑ i : σ, w i * (hA.eigenvalues i) ^ (2 * k) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun i _ _ ↦ mul_nonneg (hw_nn i) (pow_nonneg (hA_nn i) _)
  have hpe_pos : 0 < p_even := lt_of_lt_of_le (by positivity) hpe_lb
  have hnum_eq : lamMax * p_even - p_odd =
      ∑ i : σ, w i * (hA.eigenvalues i) ^ (2 * k) * (lamMax - hA.eigenvalues i) := by
    rw [hpe, hpo, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ]; ring
  have hnum_nn : 0 ≤ lamMax * p_even - p_odd := by
    rw [hnum_eq]
    refine Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (hw_nn i) (pow_nonneg (hA_nn i) _)) (sub_nonneg.mpr (hmax i))
  have hdiff_eq : lamMax - p_odd / p_even = (lamMax * p_even - p_odd) / p_even := by
    field_simp [hpe_pos.ne']
  have hdiff_nn : 0 ≤ lamMax - p_odd / p_even := by
    rw [hdiff_eq]; exact div_nonneg hnum_nn hpe_pos.le
  have hdiff_ub : lamMax - p_odd / p_even ≤ γ⁻¹ ^ 2 * Real.exp (-2 * (k : ℝ) * Δ) := by
    rw [hdiff_eq]
    have hnum_split : lamMax * p_even - p_odd =
        ∑ i ∈ Finset.univ.filter (fun i ↦ ¬hA.eigenvalues i = lamMax),
          w i * (hA.eigenvalues i) ^ (2 * k) * (lamMax - hA.eigenvalues i) := by
      rw [hnum_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : σ ↦ hA.eigenvalues i = lamMax)]
      have h0 : ∑ i ∈ Emax, w i * (hA.eigenvalues i) ^ (2 * k) * (lamMax - hA.eigenvalues i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, sub_self, mul_zero]
      rw [h0, zero_add]
    by_cases hnonempty : (Finset.univ.filter (fun i : σ ↦ ¬hA.eigenvalues i = lamMax)).Nonempty
    · obtain ⟨i₀, hi₀⟩ := hnonempty
      have hne₀ := (Finset.mem_filter.mp hi₀).2
      have hle₀ : hA.eigenvalues i₀ ≤ lamMax - Δ := (hgap i₀).resolve_left hne₀
      have hΔ_le : 0 ≤ lamMax - Δ := (hA_nn i₀).trans hle₀
      have hnum_le : lamMax * p_even - p_odd ≤ (lamMax - Δ) ^ (2 * k) * lamMax := by
        rw [hnum_split]
        calc ∑ i ∈ Finset.univ.filter (fun i ↦ ¬hA.eigenvalues i = lamMax),
              w i * (hA.eigenvalues i) ^ (2 * k) * (lamMax - hA.eigenvalues i)
            ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ ¬hA.eigenvalues i = lamMax),
                w i * ((lamMax - Δ) ^ (2 * k) * lamMax) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hne := (Finset.mem_filter.mp hi).2
              have hle : hA.eigenvalues i ≤ lamMax - Δ := (hgap i).resolve_left hne
              have hpow : (hA.eigenvalues i) ^ (2 * k) ≤ (lamMax - Δ) ^ (2 * k) :=
                pow_le_pow_left₀ (hA_nn i) hle (2 * k)
              have hsub : lamMax - hA.eigenvalues i ≤ lamMax := by linarith [hA_nn i]
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul hpow hsub (sub_nonneg.mpr (hmax i)) (pow_nonneg hΔ_le _)) (hw_nn i)
          _ ≤ ∑ i : σ, w i * ((lamMax - Δ) ^ (2 * k) * lamMax) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun i _ _ ↦ mul_nonneg (hw_nn i) (mul_nonneg (pow_nonneg hΔ_le _) hlam_pos.le)
          _ = (∑ i : σ, w i) * ((lamMax - Δ) ^ (2 * k) * lamMax) := (Finset.sum_mul _ _ _).symm
          _ = (lamMax - Δ) ^ (2 * k) * lamMax := by rw [hw_sum, one_mul]
      have hratio_le : (lamMax - Δ) / lamMax ≤ Real.exp (-Δ) := by
        have h1 : (lamMax - Δ) / lamMax = 1 - Δ / lamMax := by field_simp [hlam_pos.ne']
        have h2 : Δ ≤ Δ / lamMax := by rw [le_div_iff₀ hlam_pos]; nlinarith
        have h3 : (lamMax - Δ) / lamMax ≤ Real.exp (-(Δ / lamMax)) := by
          rw [h1]; linarith [Real.add_one_le_exp (-(Δ / lamMax))]
        exact h3.trans (Real.exp_le_exp.mpr (by linarith))
      have hpow_ratio : ((lamMax - Δ) / lamMax) ^ (2 * k) ≤ Real.exp (-2 * (k : ℝ) * Δ) := by
        calc ((lamMax - Δ) / lamMax) ^ (2 * k)
            ≤ (Real.exp (-Δ)) ^ (2 * k) :=
              pow_le_pow_left₀ (div_nonneg hΔ_le hlam_pos.le) hratio_le (2 * k)
          _ = Real.exp (((2 * k : ℕ) : ℝ) * (-Δ)) := (Real.exp_nat_mul (-Δ) (2 * k)).symm
          _ = Real.exp (-2 * (k : ℝ) * Δ) := by congr 1; push_cast; ring
      have hden_pos : 0 < γ ^ 2 * lamMax ^ (2 * k) := by positivity
      calc (lamMax * p_even - p_odd) / p_even
          ≤ ((lamMax - Δ) ^ (2 * k) * lamMax) / (γ ^ 2 * lamMax ^ (2 * k)) :=
            div_le_div₀ (by positivity) hnum_le hden_pos hpe_lb
        _ = γ⁻¹ ^ 2 * lamMax * ((lamMax - Δ) / lamMax) ^ (2 * k) := by
            rw [div_pow, inv_pow]; field_simp [hγ.ne', hlam_pos.ne']
        _ ≤ γ⁻¹ ^ 2 * 1 * Real.exp (-2 * (k : ℝ) * Δ) := by
            have h1 : γ⁻¹ ^ 2 * lamMax ≤ γ⁻¹ ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left hlam_le (sq_nonneg _)
            exact mul_le_mul h1 hpow_ratio
              (pow_nonneg (div_nonneg hΔ_le hlam_pos.le) _) (by positivity)
        _ = γ⁻¹ ^ 2 * Real.exp (-2 * (k : ℝ) * Δ) := by ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hnonempty
      rw [hnum_split, hnonempty, Finset.sum_empty, zero_div]
      positivity
  exact ⟨hpe_lb, hdiff_nn, hdiff_ub⟩

/-- **Perturbation bound for approximate Rayleigh quotient overlaps (Lemma 3.6)**:
If `r_odd` and `r_even` estimate `p_{2k+1}` and `p_{2k}` to additive error `δ ≤ p_{2k} / 2`
(for example via `powBlockEncoding` and the Hadamard test), then
`|r_odd / r_even - lamMax| ≤ γ⁻² exp(-2 k Δ) + 4 δ / (γ² lamMax^(2k))`. -/
theorem powerMethod_approx_error {σ : Type*} [Fintype σ] [DecidableEq σ]
    {A : Matrix σ σ ℂ} (hA : A.IsHermitian)
    (hA_nn : ∀ i, 0 ≤ hA.eigenvalues i)
    {lamMax Δ γ δ r_odd r_even : ℝ} (hlam_pos : 0 < lamMax) (hlam_le : lamMax ≤ 1) (hΔ : 0 ≤ Δ)
    (hmax : ∀ i, hA.eigenvalues i ≤ lamMax)
    (hgap : ∀ i, hA.eigenvalues i = lamMax ∨ hA.eigenvalues i ≤ lamMax - Δ)
    {ψ₀ : EuclideanSpace ℂ σ} (hψ₀ : ‖ψ₀‖ = 1) (hγ : 0 < γ)
    (hoverlap : γ ^ 2 ≤
      ∑ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i = lamMax),
        ‖inner ℂ (hA.eigenvectorBasis i) ψ₀‖ ^ 2)
    (k : ℕ) (hδ_nn : 0 ≤ δ)
    (hr_odd : |r_odd - Complex.re (inner ℂ ψ₀ (matCLM (A ^ (2 * k + 1)) ψ₀))| ≤ δ)
    (hr_even : |r_even - Complex.re (inner ℂ ψ₀ (matCLM (A ^ (2 * k)) ψ₀))| ≤ δ)
    (hδ_half : δ ≤ Complex.re (inner ℂ ψ₀ (matCLM (A ^ (2 * k)) ψ₀)) / 2) :
    |r_odd / r_even - lamMax| ≤
      γ⁻¹ ^ 2 * Real.exp (-2 * (k : ℝ) * Δ) + 4 * δ / (γ ^ 2 * lamMax ^ (2 * k)) := by
  set p_even := Complex.re (inner ℂ ψ₀ (matCLM (A ^ (2 * k)) ψ₀))
  set p_odd := Complex.re (inner ℂ ψ₀ (matCLM (A ^ (2 * k + 1)) ψ₀))
  have hpm := powerMethod_rayleigh_error hA hA_nn hlam_pos hlam_le hΔ hmax hgap hψ₀ hγ hoverlap k
  rcases hpm with ⟨hpe_lb, hdiff_nn, hdiff_ub⟩
  have hpe_pos : 0 < p_even := lt_of_lt_of_le (by positivity) hpe_lb
  have hpo_nn : 0 ≤ p_odd := by
    rw [show p_odd =
        ∑ i : σ, ‖inner ℂ (hA.eigenvectorBasis i) ψ₀‖ ^ 2 * (hA.eigenvalues i) ^ (2 * k + 1)
      from re_inner_pow_eq_sum_eigenvalues hA ψ₀ (2 * k + 1)]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg (hA_nn i) _)
  have hpo_le : p_odd / p_even ≤ 1 := by linarith
  have hre_lb : p_even / 2 ≤ r_even := by linarith [(abs_le.mp hr_even).1]
  have hre_pos : 0 < r_even := by linarith
  have hrat_diff : |r_odd / r_even - p_odd / p_even| ≤ 4 * δ / (γ ^ 2 * lamMax ^ (2 * k)) := by
    have hid : r_odd / r_even - p_odd / p_even =
        ((r_odd - p_odd) + (p_odd / p_even) * (p_even - r_even)) / r_even := by
      field_simp [hre_pos.ne', hpe_pos.ne']; ring
    rw [hid, abs_div, abs_of_pos hre_pos]
    have hnum_le : |(r_odd - p_odd) + (p_odd / p_even) * (p_even - r_even)| ≤ 2 * δ := by
      calc |(r_odd - p_odd) + (p_odd / p_even) * (p_even - r_even)|
          ≤ |r_odd - p_odd| + |(p_odd / p_even) * (p_even - r_even)| := abs_add_le _ _
        _ = |r_odd - p_odd| + (p_odd / p_even) * |r_even - p_even| := by
            rw [abs_mul, abs_of_nonneg (div_nonneg hpo_nn hpe_pos.le), abs_sub_comm p_even r_even]
        _ ≤ δ + 1 * δ := add_le_add hr_odd (mul_le_mul hpo_le hr_even (abs_nonneg _) zero_le_one)
        _ = 2 * δ := by ring
    calc |(r_odd - p_odd) + (p_odd / p_even) * (p_even - r_even)| / r_even
        ≤ (2 * δ) / (p_even / 2) := div_le_div₀ (by positivity) hnum_le (by linarith) hre_lb
      _ = 4 * δ / p_even := by field_simp [hpe_pos.ne']; ring
      _ ≤ 4 * δ / (γ ^ 2 * lamMax ^ (2 * k)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpe_lb
  have hray_abs : |p_odd / p_even - lamMax| ≤ γ⁻¹ ^ 2 * Real.exp (-2 * (k : ℝ) * Δ) := by
    rw [abs_sub_comm, abs_of_nonneg hdiff_nn]
    exact hdiff_ub
  calc |r_odd / r_even - lamMax|
      = |(r_odd / r_even - p_odd / p_even) + (p_odd / p_even - lamMax)| := by ring_nf
    _ ≤ |r_odd / r_even - p_odd / p_even| + |p_odd / p_even - lamMax| := abs_add_le _ _
    _ ≤ 4 * δ / (γ ^ 2 * lamMax ^ (2 * k)) + γ⁻¹ ^ 2 * Real.exp (-2 * (k : ℝ) * Δ) :=
        add_le_add hrat_diff hray_abs
    _ = γ⁻¹ ^ 2 * Real.exp (-2 * (k : ℝ) * Δ) + 4 * δ / (γ ^ 2 * lamMax ^ (2 * k)) := add_comm _ _

/-- Shifted contraction block encoding of `(A + I) / 2` built via Lemma B.3 (`lcuBlockEncoding`)
using 1 call to `U`. Used to extend the PSD power method to arbitrary Hermitian contractions
(Lemma 3.6, `main.tex:528-533`). -/
noncomputable def shiftedBlockEncoding {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] (U : Matrix (α × σ) (α × σ) ℂ) :
    Matrix ((Fin 2 × α) × σ) ((Fin 2 × α) × σ) ℂ :=
  lcuBlockEncoding ![1, 1] ![U, (1 : Matrix (α × σ) (α × σ) ℂ)]

theorem IsApproxBlockEncoding.shifted {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] {a₀ : α} {ε : ℝ} {U : Matrix (α × σ) (α × σ) ℂ}
    {A : Matrix σ σ ℂ} (hU : IsApproxBlockEncoding a₀ ε U A) :
    IsApproxBlockEncoding ((0 : Fin 2), a₀) ε (shiftedBlockEncoding U)
      ((2⁻¹ : ℂ) • (A + 1)) := by
  have h1 : IsApproxBlockEncoding a₀ ε (1 : Matrix (α × σ) (α × σ) ℂ) (1 : Matrix σ σ ℂ) :=
    { unitary := one_mem _
      error_nonneg := hU.error_nonneg
      norm_sub_le := by
        have htl : topLeftBlock a₀ (1 : Matrix (α × σ) (α × σ) ℂ) = (1 : Matrix σ σ ℂ) := by
          ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
        simp [htl, hU.error_nonneg] }
  have hpair : ∀ k : Fin 2,
      IsApproxBlockEncoding a₀ ε (![U, (1 : Matrix (α × σ) (α × σ) ℂ)] k) (![A, 1] k) := by
    intro k; fin_cases k
    · exact hU
    · exact h1
  have hlcu := IsApproxBlockEncoding.lcu (s := ![(1 : ℂ), 1])
    (fun k ↦ by fin_cases k <;> simp) hpair
  have havg : ((2 : ℕ) : ℂ)⁻¹ • ∑ k : Fin 2, (![(1 : ℂ), 1] k) • (![A, 1] k) =
      (2⁻¹ : ℂ) • (A + 1) := by
    simp [Fin.sum_univ_two]
  rw [havg] at hlcu
  exact hlcu

/-- **Lemma 3.6 (General Hermitian contraction via shift `B = (A + I) / 2`, `main.tex:528-533`)**:
For any Hermitian matrix `A` with `‖A‖ ≤ 1`, largest eigenvalue `lamMax > -1`, spectral gap `Δ ≥ 0`,
and initial overlap `γ > 0`, applying the Rayleigh quotient to the PSD shift `B = (A + I) / 2`
yields `|2 (p_odd / p_even) - 1 - lamMax| ≤ 2 γ⁻² exp(-k Δ)`. -/
theorem powerMethod_hermitian_error {σ : Type*} [Fintype σ] [DecidableEq σ]
    {A : Matrix σ σ ℂ} (hA : A.IsHermitian) (hAn : ‖A‖ ≤ 1)
    {lamMax Δ γ : ℝ} (hlam_gt : -1 < lamMax) (hlam_le : lamMax ≤ 1) (hΔ : 0 ≤ Δ)
    (hmax : ∀ i, hA.eigenvalues i ≤ lamMax)
    (hgap : ∀ i, hA.eigenvalues i = lamMax ∨ hA.eigenvalues i ≤ lamMax - Δ)
    {ψ₀ : EuclideanSpace ℂ σ} (hψ₀ : ‖ψ₀‖ = 1) (hγ : 0 < γ)
    (hoverlap : γ ^ 2 ≤
      ∑ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i = lamMax),
        ‖inner ℂ (hA.eigenvectorBasis i) ψ₀‖ ^ 2)
    (k : ℕ) :
    let B : Matrix σ σ ℂ := (2⁻¹ : ℂ) • (A + 1)
    let p_even := Complex.re (inner ℂ ψ₀ (matCLM (B ^ (2 * k)) ψ₀))
    let p_odd := Complex.re (inner ℂ ψ₀ (matCLM (B ^ (2 * k + 1)) ψ₀))
    0 < p_even ∧
    |(2 * (p_odd / p_even) - 1) - lamMax| ≤ 2 * γ⁻¹ ^ 2 * Real.exp (-(k : ℝ) * Δ) := by
  intro B p_even p_odd
  have hBv : ∀ i : σ, matCLM B (hA.eigenvectorBasis i) =
      (((hA.eigenvalues i + 1) / 2 : ℝ) : ℂ) • hA.eigenvectorBasis i := by
    intro i
    have hAv : matCLM A (hA.eigenvectorBasis i) =
        (hA.eigenvalues i : ℂ) • hA.eigenvectorBasis i := by
      ext j
      simpa [Matrix.ofLp_toEuclideanCLM] using congrFun (hA.mulVec_eigenvectorBasis i) j
    have h1v : matCLM (1 : Matrix σ σ ℂ) (hA.eigenvectorBasis i) = hA.eigenvectorBasis i := by
      ext j; simp
    change Matrix.toEuclideanCLM (𝕜 := ℂ) ((2⁻¹ : ℂ) • (A + 1)) (hA.eigenvectorBasis i) = _
    rw [map_smul, map_add, smul_apply, add_apply]
    change (2⁻¹ : ℂ) • (matCLM A (hA.eigenvectorBasis i) +
      matCLM (1 : Matrix σ σ ℂ) (hA.eigenvectorBasis i)) = _
    rw [hAv, h1v]
    ext j; simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; push_cast; ring
  have hre_pow : ∀ m : ℕ, Complex.re (inner ℂ ψ₀ (matCLM (B ^ m) ψ₀)) =
      ∑ i : σ, ‖inner ℂ (hA.eigenvectorBasis i) ψ₀‖ ^ 2 * ((hA.eigenvalues i + 1) / 2) ^ m := by
    intro m
    have heig : ∀ (r : ℕ) (i : σ), matCLM (B ^ r) (hA.eigenvectorBasis i) =
        ((((hA.eigenvalues i + 1) / 2) ^ r : ℝ) : ℂ) • hA.eigenvectorBasis i := by
      intro r i
      induction r with
      | zero =>
        simp only [pow_zero, Complex.ofReal_one, one_smul]
        ext j; simp
      | succ s ih =>
        rw [pow_succ']
        have hmul : matCLM (B * B ^ s) (hA.eigenvectorBasis i) =
            matCLM B (matCLM (B ^ s) (hA.eigenvectorBasis i)) := by
          change Matrix.toEuclideanCLM (𝕜 := ℂ) (B * B ^ s) _ = _
          rw [map_mul]; rfl
        rw [hmul, ih, map_smul, hBv i, smul_smul, pow_succ', Complex.ofReal_mul, mul_comm]
    have hrepr : ψ₀ = ∑ i : σ, inner ℂ (hA.eigenvectorBasis i) ψ₀ • hA.eigenvectorBasis i :=
      (hA.eigenvectorBasis.sum_repr' ψ₀).symm
    have hBmψ : matCLM (B ^ m) ψ₀ =
        ∑ i : σ, (inner ℂ (hA.eigenvectorBasis i) ψ₀ *
            ((((hA.eigenvalues i + 1) / 2) ^ m : ℝ) : ℂ)) • hA.eigenvectorBasis i := by
      conv_lhs => rw [hrepr]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, heig m i, smul_smul, mul_comm]
    have hinner : inner ℂ ψ₀ (matCLM (B ^ m) ψ₀) =
        ∑ i : σ, (‖inner ℂ (hA.eigenvectorBasis i) ψ₀‖ ^ 2 : ℂ) *
          ((((hA.eigenvalues i + 1) / 2) ^ m : ℝ) : ℂ) := by
      rw [hBmψ, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_right]
      have hconj : inner ℂ ψ₀ (hA.eigenvectorBasis i) =
          starRingEnd ℂ (inner ℂ (hA.eigenvectorBasis i) ψ₀) := by simp
      rw [hconj, mul_right_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; rfl
    rw [hinner, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  let μ : σ → ℝ := fun i ↦ (hA.eigenvalues i + 1) / 2
  let μ_max : ℝ := (lamMax + 1) / 2
  let Emax := Finset.univ.filter fun i : σ ↦ hA.eigenvalues i = lamMax
  let w : σ → ℝ := fun i ↦ ‖inner ℂ (hA.eigenvectorBasis i) ψ₀‖ ^ 2
  have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦ by
    have hle := (abs_le.mp ((abs_eigenvalues_le_l2_opNorm hA i).trans hAn)).1
    dsimp [μ]; linarith
  have hμ_le : ∀ i, μ i ≤ μ_max := fun i ↦ by dsimp [μ, μ_max]; linarith [hmax i]
  have hμ_max_pos : 0 < μ_max := by dsimp [μ_max]; linarith
  have hμ_max_le : μ_max ≤ 1 := by dsimp [μ_max]; linarith
  have hw_sum : ∑ i : σ, w i = 1 := by
    have h0 := hre_pow 0
    have h1 : matCLM (B ^ 0) ψ₀ = ψ₀ := by ext j; simp
    rw [h1, inner_self_eq_norm_sq_to_K, hψ₀] at h0
    simpa [w] using h0.symm
  have hpe_lb : γ ^ 2 * μ_max ^ (2 * k) ≤ p_even := by
    rw [show p_even = ∑ i : σ, w i * (μ i) ^ (2 * k) from hre_pow (2 * k)]
    calc γ ^ 2 * μ_max ^ (2 * k)
        ≤ (∑ i ∈ Emax, w i) * μ_max ^ (2 * k) :=
          mul_le_mul_of_nonneg_right hoverlap (pow_nonneg hμ_max_pos.le _)
      _ = ∑ i ∈ Emax, w i * (μ i) ^ (2 * k) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          dsimp [μ, μ_max]; rw [(Finset.mem_filter.mp hi).2]
      _ ≤ ∑ i : σ, w i * (μ i) ^ (2 * k) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun i _ _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg (hμ_nn i) _)
  have hpe_pos : 0 < p_even := lt_of_lt_of_le (by positivity) hpe_lb
  have hnum_eq : μ_max * p_even - p_odd =
      ∑ i : σ, w i * (μ i) ^ (2 * k) * (μ_max - μ i) := by
    rw [show p_even = ∑ i : σ, w i * (μ i) ^ (2 * k) from hre_pow (2 * k),
      show p_odd = ∑ i : σ, w i * (μ i) ^ (2 * k + 1) from hre_pow (2 * k + 1),
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ]; ring
  have hnum_nn : 0 ≤ μ_max * p_even - p_odd := by
    rw [hnum_eq]
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (hμ_nn i) _)) (sub_nonneg.mpr (hμ_le i))
  have hdiff_eq : μ_max - p_odd / p_even = (μ_max * p_even - p_odd) / p_even := by
    field_simp [hpe_pos.ne']
  have hdiff_nn : 0 ≤ μ_max - p_odd / p_even := by
    rw [hdiff_eq]; exact div_nonneg hnum_nn hpe_pos.le
  have hdiff_ub : μ_max - p_odd / p_even ≤ γ⁻¹ ^ 2 * Real.exp (-(k : ℝ) * Δ) := by
    rw [hdiff_eq]
    have hnum_split : μ_max * p_even - p_odd =
        ∑ i ∈ Finset.univ.filter (fun i ↦ ¬hA.eigenvalues i = lamMax),
          w i * (μ i) ^ (2 * k) * (μ_max - μ i) := by
      rw [hnum_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : σ ↦ hA.eigenvalues i = lamMax)]
      have h0 : ∑ i ∈ Emax, w i * (μ i) ^ (2 * k) * (μ_max - μ i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          dsimp [μ, μ_max]; rw [(Finset.mem_filter.mp hi).2, sub_self, mul_zero]
      rw [h0, zero_add]
    by_cases hnonempty : (Finset.univ.filter (fun i : σ ↦ ¬hA.eigenvalues i = lamMax)).Nonempty
    · obtain ⟨i₀, hi₀⟩ := hnonempty
      have hne₀ := (Finset.mem_filter.mp hi₀).2
      have hle₀ : μ i₀ ≤ μ_max - Δ / 2 := by
        dsimp [μ, μ_max]; linarith [(hgap i₀).resolve_left hne₀]
      have hΔ_le : 0 ≤ μ_max - Δ / 2 := (hμ_nn i₀).trans hle₀
      have hnum_le : μ_max * p_even - p_odd ≤ (μ_max - Δ / 2) ^ (2 * k) * μ_max := by
        rw [hnum_split]
        calc ∑ i ∈ Finset.univ.filter (fun i ↦ ¬hA.eigenvalues i = lamMax),
              w i * (μ i) ^ (2 * k) * (μ_max - μ i)
            ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ ¬hA.eigenvalues i = lamMax),
                w i * ((μ_max - Δ / 2) ^ (2 * k) * μ_max) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hne := (Finset.mem_filter.mp hi).2
              have hle : μ i ≤ μ_max - Δ / 2 := by
                dsimp [μ, μ_max]; linarith [(hgap i).resolve_left hne]
              have hpow := pow_le_pow_left₀ (hμ_nn i) hle (2 * k)
              have hsub : μ_max - μ i ≤ μ_max := by linarith [hμ_nn i]
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul hpow hsub (sub_nonneg.mpr (hμ_le i)) (pow_nonneg hΔ_le _)) (sq_nonneg _)
          _ ≤ ∑ i : σ, w i * ((μ_max - Δ / 2) ^ (2 * k) * μ_max) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun i _ _ ↦ mul_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg hΔ_le _) hμ_max_pos.le)
          _ = (μ_max - Δ / 2) ^ (2 * k) * μ_max := by rw [← Finset.sum_mul, hw_sum, one_mul]
      have hratio_le : (μ_max - Δ / 2) / μ_max ≤ Real.exp (-(Δ / 2)) := by
        have h1 : (μ_max - Δ / 2) / μ_max = 1 - (Δ / 2) / μ_max := by field_simp [hμ_max_pos.ne']
        have h2 : Δ / 2 ≤ (Δ / 2) / μ_max := by rw [le_div_iff₀ hμ_max_pos]; nlinarith
        have h3 : (μ_max - Δ / 2) / μ_max ≤ Real.exp (-((Δ / 2) / μ_max)) := by
          rw [h1]; linarith [Real.add_one_le_exp (-((Δ / 2) / μ_max))]
        exact h3.trans (Real.exp_le_exp.mpr (by linarith))
      have hpow_ratio : ((μ_max - Δ / 2) / μ_max) ^ (2 * k) ≤ Real.exp (-(k : ℝ) * Δ) := by
        calc ((μ_max - Δ / 2) / μ_max) ^ (2 * k)
            ≤ (Real.exp (-(Δ / 2))) ^ (2 * k) :=
              pow_le_pow_left₀ (div_nonneg hΔ_le hμ_max_pos.le) hratio_le (2 * k)
          _ = Real.exp (((2 * k : ℕ) : ℝ) * (-(Δ / 2))) := (Real.exp_nat_mul _ (2 * k)).symm
          _ = Real.exp (-(k : ℝ) * Δ) := by congr 1; push_cast; ring
      have hden_pos : 0 < γ ^ 2 * μ_max ^ (2 * k) := by positivity
      calc (μ_max * p_even - p_odd) / p_even
          ≤ ((μ_max - Δ / 2) ^ (2 * k) * μ_max) / (γ ^ 2 * μ_max ^ (2 * k)) :=
            div_le_div₀ (by positivity) hnum_le hden_pos hpe_lb
        _ = γ⁻¹ ^ 2 * μ_max * ((μ_max - Δ / 2) / μ_max) ^ (2 * k) := by
            conv_rhs => rw [div_pow, inv_pow]
            have hdiv : ∀ a b c d : ℝ, (a * b) / (c * d) = c⁻¹ * b * (a / d) := fun a b c d ↦ by
              rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
            exact hdiv _ _ _ _
        _ ≤ γ⁻¹ ^ 2 * 1 * Real.exp (-(k : ℝ) * Δ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hμ_max_le (sq_nonneg _)) hpow_ratio
              (pow_nonneg (div_nonneg hΔ_le hμ_max_pos.le) _) (by positivity)
        _ = γ⁻¹ ^ 2 * Real.exp (-(k : ℝ) * Δ) := by ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hnonempty
      rw [hnum_split, hnonempty, Finset.sum_empty, zero_div]
      positivity
  refine ⟨hpe_pos, ?_⟩
  have hshift : (2 * (p_odd / p_even) - 1) - lamMax = -2 * (μ_max - p_odd / p_even) := by
    dsimp [μ_max]; ring
  rw [hshift, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hdiff_nn]
  linarith

end Papers.arxiv_2512_09822
