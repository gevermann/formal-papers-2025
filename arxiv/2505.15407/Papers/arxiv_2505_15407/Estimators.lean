module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naiqi Li, Yuqiu Xie, Peiyuan Liu, Tao Dai,
   Yong Jiang, Shu-Tao Xia, "Efficient Differentiable Approximation of Generalized Low-rank
   Regularization", arXiv:2505.15407 (v1), https://arxiv.org/abs/2505.15407. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_15407.DeterministicApprox
public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Group.Hom
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Matrix Norm Equivalence, Differentiable Estimators, and Nonconvex Penalty Functions

Formalizes Sections `\label{prop:eq_norm}` and the estimator/penalty constructions of
Li, Xie, Liu, Dai, Jiang, and Xia (*Efficient Differentiable Approximation of Generalized
Low-rank Regularization*, `arXiv:2505.15407v1`):

1. **Equivalence of matrix norms (`prop_eq_norm`, `prop_eq_norm_at`)**:
   Uniform and pointwise equivalence between any two definite real matrix norms (modeled as
   definite `Seminorm ℝ (Matrix (Fin m) (Fin n) ℝ)` instances).
2. **Monte Carlo & series estimators (`schattenNormEst`, `exactSchattenNormEst`,
   `tayLRREst`, `lagLRREst`)**:
   - Algorithm 1 (`SchattenNorm(S, p, k₁, k₂)`): `schattenNormEst`
   - Exact-subroutine estimator: `exactSchattenNormEst`
   - Algorithm 4 (`TayLRR(S, h, T, k₁, k₂)`): `tayLRREst`
   - Algorithm 5 (`LagLRR(S, h, K, k₁, k₂)`): `lagLRREst`, with Laguerre polynomials
     `laguerrePoly`, monomial coefficients `laguerreCoeff`, and expansion integrals
     `laguerreExpansionCoeff`.
3. **Laplace rank relaxation penalty**:
   `laplacePenalty`, `laplacePenalty_zero`, and `iteratedDeriv_laplacePenalty_zero`.
-/

@[expose] public section

open Filter Finset
open scoped Matrix ComplexOrder MatrixOrder InnerProductSpace Topology Polynomial

namespace Papers.arxiv_2505_15407

/-! ### 1. Equivalence of Matrix Norms -/

section NormEquivalence

private lemma seminorm_map_sum_le {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (N : Seminorm ℝ E) (s : Finset ι) (f : ι → E) :
    N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (map_add_le_add N _ _).trans (by gcongr)

open scoped Matrix.Norms.L2Operator in
private lemma seminorm_le_const_mul_l2_opNorm {m n : ℕ}
    (N : Seminorm ℝ (Matrix (Fin m) (Fin n) ℝ)) :
    ∃ s > 0, ∀ A : Matrix (Fin m) (Fin n) ℝ, N A ≤ s * ‖A‖ := by
  let E := fun (i : Fin m) (j : Fin n) ↦ Matrix.of fun i' j' : Fin _ ↦
    if i' = i ∧ j' = j then (1 : ℝ) else 0
  have hdecomp (A : Matrix (Fin m) (Fin n) ℝ) :
      A = ∑ i : Fin m, ∑ j : Fin n, A i j • E i j := by
    ext i' j'
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, E]
    rw [Finset.sum_eq_single i'
      (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hi])
      (fun hi ↦ absurd (Finset.mem_univ _) hi)]
    rw [Finset.sum_eq_single j'
      (fun j _ hj ↦ by simp [Ne.symm hj])
      (fun hj ↦ absurd (Finset.mem_univ _) hj)]
    simp
  let C : ℝ := ∑ i : Fin m, ∑ j : Fin n, N (E i j)
  refine ⟨C + 1, by
    have hC_nn : 0 ≤ C :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ apply_nonneg N _
    linarith, fun A ↦ ?_⟩
  have hrow (i : Fin m) :
      (∑ j : Fin n, ‖A‖ * N (E i j)) = ‖A‖ * ∑ j : Fin n, N (E i j) :=
    (Finset.mul_sum _ _ _).symm
  have hbound : N A ≤ C * ‖A‖ := by
    calc
      N A = N (∑ i : Fin m, ∑ j : Fin n, A i j • E i j) := congrArg N (hdecomp A)
      _ ≤ ∑ i : Fin m, N (∑ j : Fin n, A i j • E i j) := seminorm_map_sum_le N _ _
      _ ≤ ∑ i : Fin m, ∑ j : Fin n, N (A i j • E i j) :=
          Finset.sum_le_sum fun i _ ↦ seminorm_map_sum_le N _ _
      _ = ∑ i : Fin m, ∑ j : Fin n, |A i j| * N (E i j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul_eq_mul, Real.norm_eq_abs]
      _ ≤ ∑ i : Fin m, ∑ j : Fin n, ‖A‖ * N (E i j) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_right
            (by simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm A i j)
            (apply_nonneg N _)
      _ = ‖A‖ * C := by
          simp_rw [hrow]
          rw [← Finset.mul_sum]
      _ = C * ‖A‖ := mul_comm _ _
  exact hbound.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg A))

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_le_const_mul_seminorm {m n : ℕ}
    (N : Seminorm ℝ (Matrix (Fin m) (Fin n) ℝ))
    (hN : ∀ A, N A = 0 → A = 0) :
    ∃ s > 0, ∀ A : Matrix (Fin m) (Fin n) ℝ, ‖A‖ ≤ s * N A := by
  by_cases hm0 : m = 0
  · subst hm0
    refine ⟨1, zero_lt_one, fun A ↦ ?_⟩
    rw [Subsingleton.elim A 0, norm_zero, map_zero, mul_zero]
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨1, zero_lt_one, fun A ↦ ?_⟩
    rw [Subsingleton.elim A 0, norm_zero, map_zero, mul_zero]
  obtain ⟨C, hC, hN_le⟩ := seminorm_le_const_mul_l2_opNorm N
  have habs_sub (A B : Matrix (Fin m) (Fin n) ℝ) : |N A - N B| ≤ N (A - B) := by
    rw [abs_le]
    constructor
    · have h1 : N B ≤ N A + N (A - B) := by
        calc
          N B = N (A + -(A - B)) := by abel_nf
          _ ≤ N A + N (-(A - B)) := map_add_le_add N _ _
          _ = N A + N (A - B) := by rw [map_neg_eq_map]
      linarith
    · have h1 : N A ≤ N B + N (A - B) := by
        calc
          N A = N (B + (A - B)) := by abel_nf
          _ ≤ N B + N (A - B) := map_add_le_add N _ _
      linarith
  have hcont : Continuous N := by
    rw [continuous_iff_continuousAt]
    intro A₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / C, div_pos hε hC, fun A hA ↦ ?_⟩
    rw [Real.dist_eq]
    calc
      |N A - N A₀| ≤ N (A - A₀) := habs_sub A A₀
      _ ≤ C * ‖A - A₀‖ := hN_le (A - A₀)
      _ < C * (ε / C) := mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hA) hC
      _ = ε := mul_div_cancel₀ ε hC.ne'
  let i₀ : Fin m := ⟨0, Nat.pos_of_ne_zero hm0⟩
  let j₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn0⟩
  let B₀ : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ if i = i₀ ∧ j = j₀ then 1 else 0
  have hmulVec (v : Fin n → ℝ) (i : Fin m) :
      (B₀ *ᵥ v) i = if i = i₀ then v j₀ else 0 := by
    by_cases hi : i = i₀ <;> simp [B₀, Matrix.mulVec, dotProduct, hi]
  have hB₀_norm : ‖B₀‖ = 1 := by
    refine le_antisymm ?_ ?_
    · rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      have hvec : ∀ i : Fin m,
          ((B₀.toEuclideanLin x).ofLp i) ^ 2 = if i = i₀ then (x.ofLp j₀) ^ 2 else 0 := by
        intro i
        have h1 : (B₀.toEuclideanLin x).ofLp i = (B₀ *ᵥ x.ofLp) i := rfl
        rw [h1, hmulVec]
        by_cases hi : i = i₀
        · simp [hi]
        · simp [hi]
      change ∑ i : Fin m, ((B₀.toEuclideanLin x).ofLp i) ^ 2 ≤ ∑ j : Fin n, (x.ofLp j) ^ 2
      rw [Finset.sum_congr rfl fun i _ ↦ hvec i]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x.ofLp j)) (Finset.mem_univ j₀)
    · let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j₀ (1 : ℝ)
      have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
      have he₀_j₀ : e₀.ofLp j₀ = 1 := by simp [e₀]
      have hBe₀ : ‖B₀.toEuclideanLin e₀‖ = 1 := by
        have hsq : ‖B₀.toEuclideanLin e₀‖ ^ 2 = 1 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          have hvec : ∀ i : Fin m,
              ((B₀.toEuclideanLin e₀).ofLp i) ^ 2 = if i = i₀ then 1 else 0 := by
            intro i
            have h1 : (B₀.toEuclideanLin e₀).ofLp i = (B₀ *ᵥ e₀.ofLp) i := rfl
            rw [h1, hmulVec, he₀_j₀]
            by_cases hi : i = i₀
            · simp [hi]
            · simp [hi]
          rw [Finset.sum_congr rfl fun i _ ↦ hvec i]
          simp
        exact (sq_eq_one_iff.mp hsq).resolve_right
          (by linarith [norm_nonneg (B₀.toEuclideanLin e₀)])
      have hle := B₀.l2_opNorm_mulVec e₀
      change ‖B₀.toEuclideanLin e₀‖ ≤ ‖B₀‖ * ‖e₀‖ at hle
      rwa [hBe₀, he₀_norm, mul_one] at hle
  have hB₀_mem : B₀ ∈ Metric.sphere (0 : Matrix (Fin m) (Fin n) ℝ) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hB₀_norm
  obtain ⟨Bmin, hBmin_mem, hBmin_min⟩ :=
    (isCompact_sphere (0 : Matrix (Fin m) (Fin n) ℝ) 1).exists_isMinOn ⟨B₀, hB₀_mem⟩
      hcont.continuousOn
  have hBmin_norm : ‖Bmin‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hBmin_mem
  have hBmin_ne : Bmin ≠ 0 := fun h0 ↦ by simp [h0] at hBmin_norm
  have hmin_pos : 0 < N Bmin :=
    lt_of_le_of_ne (apply_nonneg N Bmin) (Ne.symm fun h0 ↦ hBmin_ne (hN Bmin h0))
  refine ⟨(N Bmin)⁻¹, inv_pos.mpr hmin_pos, fun A ↦ ?_⟩
  rcases eq_or_ne A 0 with rfl | hAne
  · simp
  · have hAnorm_pos : 0 < ‖A‖ := norm_pos_iff.mpr hAne
    have hunit_mem : (‖A‖⁻¹ • A) ∈ Metric.sphere (0 : Matrix (Fin m) (Fin n) ℝ) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hAnorm_pos.ne']
    have hle : N Bmin ≤ N (‖A‖⁻¹ • A) := hBmin_min hunit_mem
    rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hAnorm_pos.le)] at hle
    have hmul : ‖A‖ * N Bmin ≤ N A := by
      calc
        ‖A‖ * N Bmin ≤ ‖A‖ * (‖A‖⁻¹ * N A) := mul_le_mul_of_nonneg_left hle hAnorm_pos.le
        _ = N A := by field_simp [hAnorm_pos.ne']
    rw [inv_mul_eq_div, le_div_iff₀ hmin_pos]
    exact hmul

open scoped Matrix.Norms.L2Operator in
/-- **Proposition 5 (`prop:eq_norm`)**, uniform form: any two definite matrix norms (represented
as definite real seminorms `N₁` and `N₂` on `Matrix (Fin m) (Fin n) ℝ`) are equivalent: there exist
`r, s > 0` such that `r * N₁ A ≤ N₂ A ≤ s * N₁ A` for all `A`. -/
theorem prop_eq_norm {m n : ℕ} (N₁ N₂ : Seminorm ℝ (Matrix (Fin m) (Fin n) ℝ))
    (hN₁ : ∀ A, N₁ A = 0 → A = 0) (hN₂ : ∀ A, N₂ A = 0 → A = 0) :
    ∃ r > 0, ∃ s > 0, ∀ A : Matrix (Fin m) (Fin n) ℝ, r * N₁ A ≤ N₂ A ∧ N₂ A ≤ s * N₁ A := by
  obtain ⟨c₁, hc₁, h1_le⟩ := l2_opNorm_le_const_mul_seminorm N₁ hN₁
  obtain ⟨d₁, hd₁, hle_1⟩ := seminorm_le_const_mul_l2_opNorm N₁
  obtain ⟨c₂, hc₂, h2_le⟩ := l2_opNorm_le_const_mul_seminorm N₂ hN₂
  obtain ⟨d₂, hd₂, hle_2⟩ := seminorm_le_const_mul_l2_opNorm N₂
  refine ⟨(d₁ * c₂)⁻¹, inv_pos.mpr (mul_pos hd₁ hc₂), d₂ * c₁, mul_pos hd₂ hc₁, fun A ↦ ?_⟩
  constructor
  · rw [inv_mul_eq_div, div_le_iff₀ (mul_pos hd₁ hc₂)]
    calc
      N₁ A ≤ d₁ * ‖A‖ := hle_1 A
      _ ≤ d₁ * (c₂ * N₂ A) := mul_le_mul_of_nonneg_left (h2_le A) hd₁.le
      _ = N₂ A * (d₁ * c₂) := by ring
  · calc
      N₂ A ≤ d₂ * ‖A‖ := hle_2 A
      _ ≤ d₂ * (c₁ * N₁ A) := mul_le_mul_of_nonneg_left (h1_le A) hd₂.le
      _ = d₂ * c₁ * N₁ A := by ring

/-- Pointwise form of Proposition 5 (`prop:eq_norm`) at a given matrix `S`. -/
theorem prop_eq_norm_at {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (N₁ N₂ : Seminorm ℝ (Matrix (Fin m) (Fin n) ℝ))
    (hN₁ : ∀ A, N₁ A = 0 → A = 0) (hN₂ : ∀ A, N₂ A = 0 → A = 0) :
    ∃ r > 0, ∃ s > 0, r * N₁ S ≤ N₂ S ∧ N₂ S ≤ s * N₁ S := by
  obtain ⟨r, hr, s, hs, h⟩ := prop_eq_norm N₁ N₂ hN₁ hN₂
  exact ⟨r, hr, s, hs, h S⟩

end NormEquivalence

/-! ### 2. Differentiable Estimator Algorithms and Laplace Penalty -/

section EstimatorsAndPenalties

/-- **Algorithm 1 (`SchattenNorm(S, p, k₁, k₂)`)**: empirical Monte Carlo estimator of
`∑_{i=1}^r σ_i(S)^p` using `N` sample vectors `g : Fin N → EuclideanSpace ℝ (Fin m)` and
iterative subroutines `approxProject` (`k₁` steps) and `approxRoot` (`k₂` steps). -/
noncomputable def schattenNormEst {m n N : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (p : ℕ) (α : ℝ) (k₁ k₂ : ℕ) (g : Fin N → EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / (N : ℝ)) *
    ∑ j : Fin N, ⟪approxProject S (g j) α k₁, (approxRoot (S * Sᵀ) p k₂).toEuclideanLin (g j)⟫_ℝ

/-- Definitional expansion of `schattenNormEst`. -/
theorem schattenNormEst_def {m n N : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (p : ℕ) (α : ℝ) (k₁ k₂ : ℕ) (g : Fin N → EuclideanSpace ℝ (Fin m)) :
    schattenNormEst S p α k₁ k₂ g =
      (1 / (N : ℝ)) *
        ∑ j : Fin N,
          ⟪approxProject S (g j) α k₁, (approxRoot (S * Sᵀ) p k₂).toEuclideanLin (g j)⟫_ℝ :=
  rfl

/-- Exact-subroutine Monte Carlo estimator of `∑_{i=1}^r σ_i(S)^p` with `N` sample vectors:
`(1 / N) ∑_{j=1}^N ⟨rangeProj S (g j), (CFC.sqrt (S * Sᵀ)) ^ p (g j)⟩`. -/
noncomputable def exactSchattenNormEst {m n N : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (p : ℕ) (g : Fin N → EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / (N : ℝ)) *
    ∑ j : Fin N,
      ⟪rangeProj S (g j), ((CFC.sqrt (S * Sᵀ)) ^ p).toEuclideanLin (g j)⟫_ℝ

/-- Definitional expansion of `exactSchattenNormEst`. -/
theorem exactSchattenNormEst_def {m n N : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (p : ℕ) (g : Fin N → EuclideanSpace ℝ (Fin m)) :
    exactSchattenNormEst S p g =
      (1 / (N : ℝ)) *
        ∑ j : Fin N,
          ⟪rangeProj S (g j), ((CFC.sqrt (S * Sᵀ)) ^ p).toEuclideanLin (g j)⟫_ℝ :=
  rfl

/-- **Algorithm 4 (`TayLRR(S, h, T, k₁, k₂)`)**: truncated Taylor expansion estimator of
`generalizedLRR h S`:
`∑ p ∈ Finset.range (T + 1), (h^{(p)}(0) / p!) * schattenNormEst S p α k₁ k₂ g`. -/
noncomputable def tayLRREst {m n N : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (h : ℝ → ℝ) (T : ℕ) (α : ℝ) (k₁ k₂ : ℕ)
    (g : Fin N → EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ p ∈ Finset.range (T + 1),
    (iteratedDeriv p h 0 / (Nat.factorial p : ℝ)) * schattenNormEst S p α k₁ k₂ g

/-- Definitional expansion of `tayLRREst`. -/
theorem tayLRREst_def {m n N : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (h : ℝ → ℝ) (T : ℕ) (α : ℝ) (k₁ k₂ : ℕ)
    (g : Fin N → EuclideanSpace ℝ (Fin m)) :
    tayLRREst S h T α k₁ k₂ g =
      ∑ p ∈ Finset.range (T + 1),
        (iteratedDeriv p h 0 / (Nat.factorial p : ℝ)) * schattenNormEst S p α k₁ k₂ g :=
  rfl

/-- The `k`-th standard Laguerre polynomial `L_k ∈ ℝ[X]`, mapped from
`PaperLib.Polynomial.laguerre k`. -/
noncomputable def laguerrePoly (k : ℕ) : ℝ[X] :=
  (PaperLib.Polynomial.laguerre k).map (algebraMap ℚ ℝ)

/-- Definitional expansion of `laguerrePoly`. -/
theorem laguerrePoly_def (k : ℕ) :
    laguerrePoly k = (PaperLib.Polynomial.laguerre k).map (algebraMap ℚ ℝ) :=
  rfl

/-- `laguerrePoly k` coincides with `Polynomial.genLaguerre ℝ 0 k`. -/
theorem laguerrePoly_eq_genLaguerre (k : ℕ) :
    laguerrePoly k = Polynomial.genLaguerre ℝ 0 k := by
  rw [laguerrePoly_def, ← Polynomial.genLaguerre_zero_eq_laguerre k]
  ext i
  simp [Polynomial.coeff_genLaguerre]

/-- Monomial coefficient `a_{k, p}` of `x^p` in the `k`-th Laguerre polynomial `L_k(x)`. -/
noncomputable def laguerreCoeff (k p : ℕ) : ℝ :=
  (laguerrePoly k).coeff p

/-- Definitional expansion of `laguerreCoeff`. -/
theorem laguerreCoeff_def (k p : ℕ) :
    laguerreCoeff k p = (laguerrePoly k).coeff p :=
  rfl

/-- `laguerreCoeff k p` vanishes for `k < p`. -/
theorem laguerreCoeff_eq_zero_of_lt {k p : ℕ} (hkp : k < p) :
    laguerreCoeff k p = 0 := by
  rw [laguerreCoeff_def, laguerrePoly_eq_genLaguerre]
  exact Polynomial.coeff_genLaguerre_of_lt ℝ 0 hkp

/-- Polynomial expansion `L_k(x) = ∑ p ∈ Finset.range (k + 1), laguerreCoeff k p * x ^ p`. -/
theorem laguerrePoly_eval_eq_sum (k : ℕ) (x : ℝ) :
    (laguerrePoly k).eval x = ∑ p ∈ Finset.range (k + 1), laguerreCoeff k p * x ^ p := by
  have hdeg : (laguerrePoly k).natDegree ≤ k := by
    rw [laguerrePoly_eq_genLaguerre, Polynomial.natDegree_genLaguerre]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  rfl

/-- The `k`-th Laguerre expansion coefficient `c_k = ∫_0^∞ L_k(x) e^{-x} h(x) dx`. -/
noncomputable def laguerreExpansionCoeff (h : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), (laguerrePoly k).eval x * Real.exp (-x) * h x

/-- Definitional expansion of `laguerreExpansionCoeff`. -/
theorem laguerreExpansionCoeff_def (h : ℝ → ℝ) (k : ℕ) :
    laguerreExpansionCoeff h k =
      ∫ x in Set.Ioi (0 : ℝ), (laguerrePoly k).eval x * Real.exp (-x) * h x :=
  rfl

/-- **Algorithm 5 (`LagLRR(S, h, K, k₁, k₂)`)**: truncated Laguerre expansion estimator of
`generalizedLRR h S`:
`∑ k ≤ K, ∑ p ≤ k, laguerreExpansionCoeff h k * laguerreCoeff k p * schattenNormEst S p α k₁ k₂ g`.
-/
noncomputable def lagLRREst {m n N : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (h : ℝ → ℝ) (K : ℕ) (α : ℝ) (k₁ k₂ : ℕ)
    (g : Fin N → EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ k ∈ Finset.range (K + 1), ∑ p ∈ Finset.range (k + 1),
    laguerreExpansionCoeff h k * laguerreCoeff k p * schattenNormEst S p α k₁ k₂ g

/-- Definitional expansion of `lagLRREst`. -/
theorem lagLRREst_def {m n N : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (h : ℝ → ℝ) (K : ℕ) (α : ℝ) (k₁ k₂ : ℕ)
    (g : Fin N → EuclideanSpace ℝ (Fin m)) :
    lagLRREst S h K α k₁ k₂ g =
      ∑ k ∈ Finset.range (K + 1), ∑ p ∈ Finset.range (k + 1),
        laguerreExpansionCoeff h k * laguerreCoeff k p * schattenNormEst S p α k₁ k₂ g :=
  rfl

/-- Laplace rank relaxation penalty `h(σ) = 1 - exp(-σ / γ)` (`γ > 0`). -/
noncomputable def laplacePenalty (γ σ : ℝ) : ℝ :=
  1 - Real.exp (-σ / γ)

/-- Definitional expansion of `laplacePenalty`. -/
theorem laplacePenalty_def (γ σ : ℝ) :
    laplacePenalty γ σ = 1 - Real.exp (-σ / γ) :=
  rfl

/-- `laplacePenalty γ 0 = 0` for every `γ : ℝ`. -/
@[simp]
theorem laplacePenalty_zero (γ : ℝ) : laplacePenalty γ 0 = 0 := by
  simp [laplacePenalty_def]

/-- Iterated derivative of `laplacePenalty γ` at `0`:
`iteratedDeriv p (laplacePenalty γ) 0 = if p = 0 then 0 else -((-γ⁻¹) ^ p)`. -/
theorem iteratedDeriv_laplacePenalty_zero (γ : ℝ) (p : ℕ) :
    iteratedDeriv p (laplacePenalty γ) 0 = if p = 0 then 0 else -((-γ⁻¹) ^ p) := by
  have hfun : laplacePenalty γ = (fun _ : ℝ ↦ (1 : ℝ)) - fun σ : ℝ ↦ Real.exp (-γ⁻¹ * σ) := by
    ext σ
    rw [laplacePenalty_def, Pi.sub_apply]
    ring_nf
  have hsm1 : ContDiff ℝ p (fun _ : ℝ ↦ (1 : ℝ)) := contDiff_const
  have hsm2 : ContDiff ℝ p (fun σ : ℝ ↦ Real.exp (-γ⁻¹ * σ)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  rw [hfun, iteratedDeriv_sub hsm1.contDiffAt hsm2.contDiffAt, iteratedDeriv_const,
    iteratedDeriv_exp_const_mul]
  simp only [mul_zero, Real.exp_zero, mul_one]
  cases p with
  | zero => simp
  | succ k => simp

end EstimatorsAndPenalties

end Papers.arxiv_2505_15407
