module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Emilio Allem, Konstantin Avrachenkov,
   Carlos Hoppen, Hariprasad Manjunath, Lucas Siviero Sibemberg, "Multi-Community Spectral
   Clustering for Geometric Graphs", arXiv:2508.00893 (v1), https://arxiv.org/abs/2508.00893.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2508_00893.Defs

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import PaperLib.Probability.Concentration.MultiplicativeChernoff

/-!
# Spectral Structure of `B_σ`, Chernoff, and Davis–Kahan Perturbation

Section 4 (`\label{sec:daviskahan}`, `main.tex:778-986`) of *Multi-Community Spectral Clustering
for Geometric Graphs* (`arXiv:2508.00893v1`), proved under standard Lean axioms: Property 4.1
(`mulVec_kronecker`, `mulVec_kronecker_of_eigenvector`,
`expectedBlockMatrix_submatrix_eq_kronecker`), Lemma 4.1 (`expectedBlockMatrix_mulVec_ones`,
`paperEigVecU`, `helmertOrthonormalMatrix`, eigenbasis classification), Lemma 4.2, Lemma 4.3,
Theorem 4.1, repaired `(903)` (`davisKahan_frobenius_repaired`), Lemma 4.4, and Lemma 4.5.
Source discrepancies: `main.tex:860` (`errata_lemma41_nonorthogonal_U`) and `main.tex:901-904`
(`errata_frobenius_norm_orth_cols`, `davisKahan_frobenius_repaired`).
-/

public section
noncomputable section
namespace Papers.arxiv_2508_00893

open MeasureTheory ProbabilityTheory Matrix
open scoped Kronecker

/-! ### 1. Kronecker Product Eigenpairs and Block Factorization -/

/-- Action of `A ⊗ₖ B` on a separable vector `fun ij ↦ v ij.1 * u ij.2`. -/
theorem mulVec_kronecker {l m n p R : Type*} [Fintype m] [Fintype p] [CommSemiring R]
    (A : Matrix l m R) (B : Matrix n p R) (v : m → R) (u : p → R) :
    (A ⊗ₖ B) *ᵥ (fun ij : m × p ↦ v ij.1 * u ij.2) =
      fun ab : l × n ↦ (A *ᵥ v) ab.1 * (B *ᵥ u) ab.2 := by
  ext ⟨a, b⟩; simp only [mulVec, dotProduct, kronecker_apply, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Kronecker eigenpair identity: `(A ⊗ₖ B) *ᵥ (v ⊗ u) = (μ * ν) • (v ⊗ u)`. -/
theorem mulVec_kronecker_of_eigenvector {m p R : Type*} [Fintype m] [Fintype p] [CommSemiring R]
    {A : Matrix m m R} {B : Matrix p p R} {v : m → R} {u : p → R} {μ ν : R}
    (hv : A *ᵥ v = μ • v) (hu : B *ᵥ u = ν • u) :
    (A ⊗ₖ B) *ᵥ (fun ij : m × p ↦ v ij.1 * u ij.2) =
      (μ * ν) • (fun ij : m × p ↦ v ij.1 * u ij.2) := by
  rw [mulVec_kronecker, hv, hu]; ext ⟨i, j⟩; simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Kronecker block factorization of `expectedBlockMatrix` for contiguous balanced blocks. -/
theorem expectedBlockMatrix_submatrix_eq_kronecker {k m : ℕ} (σ : Fin (k * m) → Fin k)
    (hσ : ∀ q : Fin k, ∀ r : Fin m, σ (finProdFinEquiv (q, r)) = q) (μ_in μ_out : ℝ) :
    (expectedBlockMatrix μ_in μ_out σ).submatrix finProdFinEquiv finProdFinEquiv =
      ((μ_in - μ_out) • (1 : Matrix (Fin k) (Fin k) ℝ) +
        μ_out • Matrix.of (fun _ _ : Fin k ↦ (1 : ℝ))) ⊗ₖ
        Matrix.of (fun _ _ : Fin m ↦ (1 : ℝ)) := by
  ext ⟨q₁, r₁⟩ ⟨q₂, r₂⟩
  simp only [submatrix_apply, expectedBlockMatrix_apply, hσ, kronecker_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hq : q₁ = q₂ <;> simp [hq]

/-! ### 2. Balanced Assignment Sums, Explicit Eigenvectors, Erratum, and Helmert Basis -/

private lemma isBalancedAssignment_card_real {n k : ℕ} {σ : Fin n → Fin k}
    (hσ : IsBalancedAssignment σ) (hk : 0 < k) (c : Fin k) :
    ((Finset.univ.filter fun i : Fin n ↦ σ i = c).card : ℝ) = (n : ℝ) / (k : ℝ) := by
  rw [isBalancedAssignment_def] at hσ
  exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr hk.ne') (by exact_mod_cast hσ c)

private lemma exists_preimage_of_isBalanced {n k : ℕ} {σ : Fin n → Fin k}
    (hσ : IsBalancedAssignment σ) (hn : 0 < n) (c : Fin k) : ∃ i : Fin n, σ i = c := by
  have hne : (Finset.univ.filter fun i : Fin n ↦ σ i = c).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr fun he ↦ by
      rw [isBalancedAssignment_def] at hσ; have := hσ c; simp [he] at this; omega
  exact ⟨hne.choose, (Finset.mem_filter.mp hne.choose_spec).2⟩

/-- Summing `fun i ↦ g (σ i)` over a balanced assignment multiplies `∑ c, g c` by `n / k`. -/
theorem sum_comp_assignment_eq {n k : ℕ} {σ : Fin n → Fin k} (hσ : IsBalancedAssignment σ)
    (hk : 0 < k) (g : Fin k → ℝ) :
    ∑ i : Fin n, g (σ i) = ((n : ℝ) / (k : ℝ)) * ∑ c : Fin k, g c := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := σ) (fun _ _ ↦ Finset.mem_univ _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_congr rfl fun i hi ↦ congrArg g (Finset.mem_filter.mp hi).2,
    Finset.sum_const, nsmul_eq_mul, isBalancedAssignment_card_real hσ hk c]

/-- Action of `expectedBlockMatrix μ_in μ_out σ` on any community-constant vector `g ∘ σ`. -/
theorem expectedBlockMatrix_mulVec_comp {n k : ℕ} {σ : Fin n → Fin k}
    (hσ : IsBalancedAssignment σ) (hk : 0 < k) (μ_in μ_out : ℝ) (g : Fin k → ℝ) :
    expectedBlockMatrix μ_in μ_out σ *ᵥ (fun i ↦ g (σ i)) =
      fun i ↦ ((n : ℝ) / (k : ℝ)) * ((μ_in - μ_out) * g (σ i) + μ_out * ∑ c : Fin k, g c) := by
  ext i; simp only [mulVec, dotProduct, expectedBlockMatrix_apply]
  rw [sum_comp_assignment_eq hσ hk fun c ↦ (if σ i = c then μ_in else μ_out) * g c]; congr 1
  simp_rw [show ∀ c, (if σ i = c then μ_in else μ_out) * g c =
    (if σ i = c then (μ_in - μ_out) * g c else 0) + μ_out * g c from fun c ↦ by split_ifs <;> ring]
  simp [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- The all-ones vector is an eigenvector of `expectedBlockMatrix μ_in μ_out σ`. -/
theorem expectedBlockMatrix_mulVec_ones {n k : ℕ} {σ : Fin n → Fin k}
    (hσ : IsBalancedAssignment σ) (hk : 0 < k) (μ_in μ_out : ℝ) :
    expectedBlockMatrix μ_in μ_out σ *ᵥ (fun _ ↦ (1 : ℝ)) =
      (((n : ℝ) / (k : ℝ)) * (μ_in + ((k - 1 : ℕ) : ℝ) * μ_out)) • (fun _ ↦ (1 : ℝ)) := by
  ext i; have hi := congrFun (expectedBlockMatrix_mulVec_comp hσ hk μ_in μ_out (fun _ ↦ 1)) i
  simp only [Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hi ⊢; rw [hi, Nat.cast_sub hk]; push_cast; ring

private lemma expectedBlockMatrix_mul_rep {n k : ℕ} {σ : Fin n → Fin k}
    (hσ : IsBalancedAssignment σ) (rep : Fin (k - 1) → Fin k → ℝ)
    (hsum : ∀ j, ∑ c : Fin k, rep j c = 0) (μ_in μ_out μ : ℝ)
    (hμ : μ = ((n : ℝ) / (k : ℝ)) * (μ_in - μ_out)) :
    expectedBlockMatrix μ_in μ_out σ * Matrix.of (fun i j ↦ rep j (σ i)) =
      μ • Matrix.of (fun i j ↦ rep j (σ i)) := by
  ext i j; have hk : 2 ≤ k := by have := j.isLt; omega
  have hvec := congrFun (expectedBlockMatrix_mulVec_comp hσ (by omega) μ_in μ_out (rep j)) i
  change (expectedBlockMatrix μ_in μ_out σ *ᵥ (fun r ↦ rep j (σ r))) i = _
  rw [hvec, hsum j, mul_zero, add_zero, hμ]; simp [mul_assoc]

private def paperRep (n k : ℕ) (j : Fin (k - 1)) (c : Fin k) : ℝ :=
  if c.1 = 0 then Real.sqrt ((k : ℝ) / (2 * (n : ℝ)))
  else if c.1 = j.1 + 1 then -Real.sqrt ((k : ℝ) / (2 * (n : ℝ))) else 0

private lemma paperRep_zero {n k : ℕ} (j : Fin (k - 1)) {c : Fin k} (hc : c.1 = 0) :
    paperRep n k j c = Real.sqrt ((k : ℝ) / (2 * (n : ℝ))) := by simp [paperRep, hc]
private lemma paperRep_succ {n k : ℕ} (j : Fin (k - 1)) {c : Fin k} (hc : c.1 = j.1 + 1) :
    paperRep n k j c = -Real.sqrt ((k : ℝ) / (2 * (n : ℝ))) := by simp [paperRep, hc]
private lemma paperRep_else {n k : ℕ} (j : Fin (k - 1)) {c : Fin k} (h0 : c.1 ≠ 0)
    (h1 : c.1 ≠ j.1 + 1) : paperRep n k j c = 0 := by simp [paperRep, h0, h1]

/-- Explicit eigenvector matrix `U` of `B_σ` on communities `0` and `j + 1`. -/
def paperEigVecU {n k : ℕ} (σ : Fin n → Fin k) : Matrix (Fin n) (Fin (k - 1)) ℝ :=
  Matrix.of fun i j ↦ if (σ i).1 = 0 then Real.sqrt ((k : ℝ) / (2 * (n : ℝ)))
    else if (σ i).1 = j.1 + 1 then -Real.sqrt ((k : ℝ) / (2 * (n : ℝ))) else 0

/-- Definitional expansion of `paperEigVecU`. -/
theorem paperEigVecU_def {n k : ℕ} (σ : Fin n → Fin k) :
    paperEigVecU σ = Matrix.of fun i j ↦ if (σ i).1 = 0 then Real.sqrt ((k : ℝ) / (2 * (n : ℝ)))
      else if (σ i).1 = j.1 + 1 then -Real.sqrt ((k : ℝ) / (2 * (n : ℝ))) else 0 := by rfl

/-- Entry formula for `paperEigVecU`. -/
@[simp] theorem paperEigVecU_apply {n k : ℕ} (σ : Fin n → Fin k) (i : Fin n)
    (j : Fin (k - 1)) : paperEigVecU σ i j =
      if (σ i).1 = 0 then Real.sqrt ((k : ℝ) / (2 * (n : ℝ)))
      else if (σ i).1 = j.1 + 1 then -Real.sqrt ((k : ℝ) / (2 * (n : ℝ))) else 0 := by rfl

private lemma sum_paperRep {n k : ℕ} (j : Fin (k - 1)) : ∑ c : Fin k, paperRep n k j c = 0 := by
  have hk : 2 ≤ k := by have := j.isLt; omega
  let c0 : Fin k := ⟨0, by omega⟩; let c1 : Fin k := ⟨j.1 + 1, by omega⟩
  rw [← Finset.sum_subset (s₁ := ({c0, c1} : Finset (Fin k))) (Finset.subset_univ _) (fun c _ hc ↦
      by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
         exact paperRep_else j (fun h ↦ hc.1 (Fin.ext h)) (fun h ↦ hc.2 (Fin.ext h))),
    Finset.sum_pair (by simp [c0, c1, Fin.ext_iff]), paperRep_zero j rfl,
    paperRep_succ j rfl, add_neg_cancel]

/-- Matrix eigen-equation `B_σ * paperEigVecU σ = ((n / k) * (μ_in - μ_out)) • paperEigVecU σ`. -/
theorem expectedBlockMatrix_mul_paperEigVecU {n k : ℕ} {σ : Fin n → Fin k}
    (hσ : IsBalancedAssignment σ) (μ_in μ_out : ℝ) :
    expectedBlockMatrix μ_in μ_out σ * paperEigVecU σ =
      (((n : ℝ) / (k : ℝ)) * (μ_in - μ_out)) • paperEigVecU σ :=
  expectedBlockMatrix_mul_rep hσ (paperRep n k) sum_paperRep μ_in μ_out _ rfl

/-- Gram entries of `paperEigVecU σ`: diagonal entries are `1`, off-diagonal are `1 / 2`. -/
theorem paperEigVecU_transpose_mul_self_apply {n k : ℕ} {σ : Fin n → Fin k}
    (hσ : IsBalancedAssignment σ) (hn : 0 < n) (j₁ j₂ : Fin (k - 1)) :
    ((paperEigVecU σ)ᵀ * paperEigVecU σ) j₁ j₂ = if j₁ = j₂ then 1 else 1 / 2 := by
  have hk : 2 ≤ k := by have := j₁.isLt; omega
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsq : Real.sqrt ((k : ℝ) / (2 * (n : ℝ))) ^ 2 = (k : ℝ) / (2 * (n : ℝ)) :=
    Real.sq_sqrt (by positivity)
  rw [Matrix.mul_apply]; change ∑ i, paperRep n k j₁ (σ i) * paperRep n k j₂ (σ i) = _
  rw [sum_comp_assignment_eq hσ (by omega) fun c ↦ paperRep n k j₁ c * paperRep n k j₂ c]
  let c0 : Fin k := ⟨0, by omega⟩; let c1 : Fin k := ⟨j₁.1 + 1, by omega⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c0),
    paperRep_zero j₁ rfl, paperRep_zero j₂ rfl, ← sq, hsq]
  by_cases hj : j₁ = j₂
  · subst hj; rw [Finset.sum_eq_single c1 (fun c hc hne ↦ by
        rw [paperRep_else j₁ (fun h ↦ (Finset.mem_erase.mp hc).1 (Fin.ext h))
          (fun h ↦ hne (Fin.ext h)), zero_mul]) (fun h ↦ absurd (Finset.mem_erase.mpr
          ⟨by simp [c0, c1, Fin.ext_iff], Finset.mem_univ _⟩) h),
      paperRep_succ j₁ rfl, neg_mul_neg, ← sq, hsq]
    simp; field_simp [hk0, hn0]; ring
  · rw [Finset.sum_eq_zero fun c hc ↦ by
      have hc0 : c.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hc).1 (Fin.ext h)
      by_cases h1 : c.1 = j₁.1 + 1
      · rw [paperRep_else j₂ hc0 (fun h ↦ hj (Fin.ext (by omega))), mul_zero]
      · rw [paperRep_else j₁ hc0 h1, zero_mul], add_zero]
    simp [hj]; field_simp [hk0, hn0]

/-- Each column of `paperEigVecU σ` has unit Euclidean norm when `0 < n`. -/
theorem paperEigVecU_col_norm {n k : ℕ} {σ : Fin n → Fin k}
    (hσ : IsBalancedAssignment σ) (hn : 0 < n) (j : Fin (k - 1)) :
    ‖WithLp.toLp 2 (fun i : Fin n ↦ paperEigVecU σ i j)‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, one_pow]
  have h := paperEigVecU_transpose_mul_self_apply hσ hn j j
  simp only [↓reduceIte, Matrix.mul_apply, transpose_apply, ← sq] at h
  simpa only [Real.norm_eq_abs, sq_abs] using h

/-- For `k ≥ 3` and any balanced `σ` with `0 < n`, `paperEigVecU σ` fails orthogonality. -/
theorem errata_lemma41_nonorthogonal_U {n k : ℕ} {σ : Fin n → Fin k}
    (hσ : IsBalancedAssignment σ) (hn : 0 < n) (hk : 3 ≤ k) :
    (paperEigVecU σ)ᵀ * paperEigVecU σ ≠ 1 := by
  intro heq; let j0 : Fin (k - 1) := ⟨0, by omega⟩; let j1 : Fin (k - 1) := ⟨1, by omega⟩
  have hne : j0 ≠ j1 := by simp [j0, j1, Fin.ext_iff]
  have h01 := congrFun (congrFun heq j0) j1
  rw [paperEigVecU_transpose_mul_self_apply hσ hn j0 j1, ite_eq_right_iff.mpr (absurd · hne),
    Matrix.one_apply_ne hne] at h01; norm_num at h01

/-- For `k = 2`, `paperEigVecU σ` has one unit column and hence satisfies `Uᵀ * U = 1`. -/
theorem paperEigVecU_orthogonal_of_k_eq_two {n k : ℕ} {σ : Fin n → Fin k}
    (hσ : IsBalancedAssignment σ) (hn : 0 < n) (hk : k = 2) :
    (paperEigVecU σ)ᵀ * paperEigVecU σ = 1 := by
  ext j₁ j₂; obtain rfl : j₁ = j₂ := Fin.ext (by omega)
  rw [paperEigVecU_transpose_mul_self_apply hσ hn j₁ j₁]; simp

private def helmertRep (n k : ℕ) (j : Fin (k - 1)) (c : Fin k) : ℝ :=
  let s := Real.sqrt ((k : ℝ) / ((n : ℝ) * ((j.1 : ℝ) + 1) * ((j.1 : ℝ) + 2)))
  if c.1 ≤ j.1 then s else if c.1 = j.1 + 1 then -(((j.1 : ℝ) + 1) * s) else 0

/-- Orthonormal Helmert matrix `H` spanning the `λ_*`-eigenspace of `B_σ`. -/
def helmertOrthonormalMatrix {n k : ℕ} (σ : Fin n → Fin k) :
    Matrix (Fin n) (Fin (k - 1)) ℝ :=
  Matrix.of fun i j ↦
    let s := Real.sqrt ((k : ℝ) / ((n : ℝ) * ((j.1 : ℝ) + 1) * ((j.1 : ℝ) + 2)))
    if (σ i).1 ≤ j.1 then s else if (σ i).1 = j.1 + 1 then -(((j.1 : ℝ) + 1) * s) else 0

/-- Definitional expansion of `helmertOrthonormalMatrix`. -/
theorem helmertOrthonormalMatrix_def {n k : ℕ} (σ : Fin n → Fin k) :
    helmertOrthonormalMatrix σ = Matrix.of fun i j ↦
      let s := Real.sqrt ((k : ℝ) / ((n : ℝ) * ((j.1 : ℝ) + 1) * ((j.1 : ℝ) + 2)))
      if (σ i).1 ≤ j.1 then s
      else if (σ i).1 = j.1 + 1 then -(((j.1 : ℝ) + 1) * s) else 0 := by rfl

/-- Entry formula for `helmertOrthonormalMatrix`. -/
@[simp] theorem helmertOrthonormalMatrix_apply {n k : ℕ} (σ : Fin n → Fin k) (i : Fin n)
    (j : Fin (k - 1)) : helmertOrthonormalMatrix σ i j =
      let s := Real.sqrt ((k : ℝ) / ((n : ℝ) * ((j.1 : ℝ) + 1) * ((j.1 : ℝ) + 2)))
      if (σ i).1 ≤ j.1 then s
      else if (σ i).1 = j.1 + 1 then -(((j.1 : ℝ) + 1) * s) else 0 := by rfl

private lemma sum_helmert_cut {k : ℕ} (j : Fin (k - 1)) (f : ℕ → ℝ)
    (h0 : ∀ m ≤ j.1, f m = f 0) (hf : ∀ m, j.1 + 2 ≤ m → f m = 0) :
    ∑ c : Fin k, f c.1 = ((j.1 : ℝ) + 1) * f 0 + f (j.1 + 1) := by
  have hle : j.1 + 2 ≤ k := by have := j.isLt; omega
  rw [Fin.sum_univ_eq_sum_range f, ← Finset.sum_subset (s₁ := Finset.range (j.1 + 2))
    (Finset.range_mono hle) fun m hm1 hm2 ↦ hf m (by rw [Finset.mem_range] at hm1 hm2; omega),
    Finset.sum_range_succ, Finset.sum_congr rfl fun m hm ↦
      h0 m (by rw [Finset.mem_range] at hm; omega), Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]; push_cast; rfl

private lemma sum_helmertRep {n k : ℕ} (j : Fin (k - 1)) :
    ∑ c : Fin k, helmertRep n k j c = 0 := by
  let s := Real.sqrt ((k : ℝ) / ((n : ℝ) * ((j.1 : ℝ) + 1) * ((j.1 : ℝ) + 2)))
  let f : ℕ → ℝ := fun m ↦ if m ≤ j.1 then s else if m = j.1 + 1 then -(((j.1 : ℝ) + 1) * s) else 0
  have heq := sum_helmert_cut j f (fun m hm ↦ by simp [f, hm])
    (fun m hm ↦ by simp [f, show ¬ m ≤ j.1 by omega, show m ≠ j.1 + 1 by omega])
  simp only [f, Nat.zero_le, ↓reduceIte, show ¬ j.1 + 1 ≤ j.1 by omega] at heq
  exact heq.trans (by ring)

private lemma sum_helmertRep_mul {n k : ℕ} (hn : 0 < n) (j₁ j₂ : Fin (k - 1)) :
    ∑ c : Fin k, helmertRep n k j₁ c * helmertRep n k j₂ c =
      if j₁ = j₂ then (k : ℝ) / (n : ℝ) else 0 := by
  have hlt {a b : Fin (k - 1)} (hab : a < b) :
      ∑ c : Fin k, helmertRep n k a c * helmertRep n k b c = 0 := by
    let sb := Real.sqrt ((k : ℝ) / ((n : ℝ) * ((b.1 : ℝ) + 1) * ((b.1 : ℝ) + 2)))
    have hcon : ∑ c : Fin k, helmertRep n k a c * helmertRep n k b c =
        ∑ c : Fin k, helmertRep n k a c * sb := Finset.sum_congr rfl fun c _ ↦ by
      by_cases hc : c.1 ≤ a.1 + 1
      · simp [helmertRep, Nat.le_trans hc hab, sb]
      · simp [helmertRep, show ¬ c.1 ≤ a.1 by omega, show c.1 ≠ a.1 + 1 by omega]
    rw [hcon, ← Finset.sum_mul, sum_helmertRep a, zero_mul]
  rcases lt_trichotomy j₁ j₂ with h | rfl | h
  · simp [h.ne, hlt h]
  · let s := Real.sqrt ((k : ℝ) / ((n : ℝ) * ((j₁.1 : ℝ) + 1) * ((j₁.1 : ℝ) + 2)))
    let f : ℕ → ℝ := fun m ↦
      (if m ≤ j₁.1 then s else if m = j₁.1 + 1 then -(((j₁.1 : ℝ) + 1) * s) else 0) ^ 2
    have heq := sum_helmert_cut j₁ f (fun m hm ↦ by simp [f, hm])
      (fun m hm ↦ by simp [f, show ¬ m ≤ j₁.1 by omega, show m ≠ j₁.1 + 1 by omega])
    simp only [f, Nat.zero_le, ↓reduceIte, show ¬ j₁.1 + 1 ≤ j₁.1 by omega] at heq
    have hsum : ∑ c : Fin k, helmertRep n k j₁ c * helmertRep n k j₁ c =
        ((j₁.1 : ℝ) + 1) * ((j₁.1 : ℝ) + 2) * s ^ 2 := by
      simpa only [← sq, helmertRep, f] using heq.trans (by ring)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hsum, Real.sq_sqrt (by positivity)]
    have h1 : (j₁.1 : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (j₁.1 : ℝ) + 2 ≠ 0 := by positivity
    field_simp [Nat.cast_ne_zero.mpr hn.ne', h1, h2]
  · simp only [h.ne', ↓reduceIte]
    rw [Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]; exact hlt h

/-- Orthonormality of the columns of `helmertOrthonormalMatrix σ`. -/
theorem helmertOrthonormalMatrix_transpose_mul_self {n k : ℕ} {σ : Fin n → Fin k}
    (hσ : IsBalancedAssignment σ) (hn : 0 < n) :
    (helmertOrthonormalMatrix σ)ᵀ * helmertOrthonormalMatrix σ = 1 := by
  ext j₁ j₂; have hk : 2 ≤ k := by have := j₁.isLt; omega
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Matrix.mul_apply]; change ∑ i, helmertRep n k j₁ (σ i) * helmertRep n k j₂ (σ i) = _
  rw [sum_comp_assignment_eq hσ (by omega) fun c ↦ helmertRep n k j₁ c * helmertRep n k j₂ c,
    sum_helmertRep_mul hn j₁ j₂]
  by_cases hj : j₁ = j₂
  · subst hj; simp; field_simp [hk0, hn0]
  · simp [hj]

/-- Columns of `helmertOrthonormalMatrix σ` are `λ_*`-eigenvectors of `B_σ`. -/
theorem expectedBlockMatrix_mul_helmert {n k : ℕ} {σ : Fin n → Fin k}
    (hσ : IsBalancedAssignment σ) (μ_in μ_out : ℝ) :
    expectedBlockMatrix μ_in μ_out σ * helmertOrthonormalMatrix σ =
      ((μ_in - μ_out) / (k : ℝ) * (n : ℝ)) • helmertOrthonormalMatrix σ :=
  expectedBlockMatrix_mul_rep hσ (helmertRep n k) sum_helmertRep μ_in μ_out _ (by ring)

private def helmertExtended (n k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun c m ↦ if hm : m.1 = 0 then 1 / Real.sqrt (k : ℝ)
    else Real.sqrt ((n : ℝ) / (k : ℝ)) * helmertRep n k ⟨m.1 - 1, by omega⟩ c

private lemma helmertExtended_transpose_mul_self {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) :
    (helmertExtended n k)ᵀ * helmertExtended n k = 1 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  ext m₁ m₂; rw [Matrix.mul_apply]
  by_cases h1 : m₁.1 = 0 <;> by_cases h2 : m₂.1 = 0
  · obtain rfl : m₁ = m₂ := Fin.ext (by omega)
    simp [helmertExtended, h1, ← sq, Real.sq_sqrt (Nat.cast_nonneg k), hk0]
  · rw [Matrix.one_apply_ne fun h ↦ h2 (by rw [← h]; exact h1)]
    simp only [transpose_apply, helmertExtended, Matrix.of_apply, h1, ↓reduceDIte, h2]
    rw [← Finset.mul_sum, ← Finset.mul_sum, sum_helmertRep, mul_zero, mul_zero]
  · rw [Matrix.one_apply_ne fun h ↦ h1 (by rw [h]; exact h2)]
    simp only [transpose_apply, helmertExtended, Matrix.of_apply, h1, ↓reduceDIte, h2]
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_helmertRep, mul_zero, zero_mul]
  · let j₁ : Fin (k - 1) := ⟨m₁.1 - 1, by omega⟩; let j₂ : Fin (k - 1) := ⟨m₂.1 - 1, by omega⟩
    simp only [transpose_apply, helmertExtended, Matrix.of_apply, h1, ↓reduceDIte, h2]
    have hmul (a b : ℝ) : (Real.sqrt ((n : ℝ) / (k : ℝ)) * a) *
        (Real.sqrt ((n : ℝ) / (k : ℝ)) * b) = ((n : ℝ) / (k : ℝ)) * (a * b) := by
      rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (by positivity)]
    simp_rw [hmul, ← Finset.mul_sum]; rw [sum_helmertRep_mul hn j₁ j₂]
    by_cases heq : m₁ = m₂
    · subst heq; simp [j₁, j₂]; field_simp [hk0, hn0]
    · have hj : j₁ ≠ j₂ := fun h ↦ heq (Fin.ext (by
        have := congrArg Fin.val h; simp only [j₁, j₂] at this; omega))
      simp [hj, heq]

/-- Exact entry formula for the orthogonal projector `H * Hᵀ` of `helmertOrthonormalMatrix σ`. -/
theorem helmertOrthonormalMatrix_mul_transpose_apply {n k : ℕ} (σ : Fin n → Fin k)
    (hn : 0 < n) (hk : 2 ≤ k) (i ℓ : Fin n) :
    (helmertOrthonormalMatrix σ * (helmertOrthonormalMatrix σ)ᵀ) i ℓ =
      if σ i = σ ℓ then ((k : ℝ) - 1) / (n : ℝ) else -(1 : ℝ) / (n : ℝ) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hQQ := _root_.mul_eq_one_comm.mp (helmertExtended_transpose_mul_self (n := n) (k := k) hn hk)
  have hEntry := congrFun (congrFun hQQ (σ i)) (σ ℓ)
  let e : Fin ((k - 1) + 1) ≃ Fin k := finCongr (by omega)
  change ∑ m : Fin k, helmertExtended n k (σ i) m * (helmertExtended n k)ᵀ m (σ ℓ) = _ at hEntry
  rw [← e.sum_comp, Fin.sum_univ_succ] at hEntry
  have h0 : helmertExtended n k (σ i) (e 0) * (helmertExtended n k)ᵀ (e 0) (σ ℓ) = 1 / (k : ℝ) := by
    have he0 : (e 0).1 = 0 := by simp [e]
    simp [helmertExtended, he0, ← sq, Real.sq_sqrt (Nat.cast_nonneg k)]
  have htail : ∑ m : Fin (k - 1),
      helmertExtended n k (σ i) (e m.succ) * (helmertExtended n k)ᵀ (e m.succ) (σ ℓ) =
      ((n : ℝ) / (k : ℝ)) * (helmertOrthonormalMatrix σ * (helmertOrthonormalMatrix σ)ᵀ) i ℓ := by
    rw [Matrix.mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hem : (e m.succ).1 = m.1 + 1 := by simp [e]
    simp only [helmertExtended, transpose_apply, Matrix.of_apply, hem, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
    change _ = _ * (helmertRep n k m (σ i) * helmertRep n k m (σ ℓ))
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (by positivity)]
  rw [h0, htail] at hEntry
  by_cases hσeq : σ i = σ ℓ
  · rw [hσeq, Matrix.one_apply_eq] at hEntry; simp only [hσeq, ↓reduceIte]
    field_simp [hk0, hn0] at hEntry ⊢; linarith
  · rw [Matrix.one_apply_ne hσeq] at hEntry; simp only [hσeq, ↓reduceIte]
    field_simp [hk0, hn0] at hEntry ⊢; linarith

/-- Every vector constant on communities and orthogonal to `1` lies in `range H`. -/
theorem mem_range_helmert_of_const_of_sum_eq_zero {n k : ℕ} {σ : Fin n → Fin k}
    (hσ : IsBalancedAssignment σ) (hn : 0 < n) (hk : 2 ≤ k) {v : Fin n → ℝ}
    (hconst : ∀ i ℓ : Fin n, σ i = σ ℓ → v i = v ℓ) (hsum : ∑ i : Fin n, v i = 0) :
    helmertOrthonormalMatrix σ *ᵥ ((helmertOrthonormalMatrix σ)ᵀ *ᵥ v) = v := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Matrix.mulVec_mulVec]; ext i
  simp only [Matrix.mulVec, dotProduct, helmertOrthonormalMatrix_mul_transpose_apply σ hn hk]
  have hterm : ∑ ℓ : Fin n,
      (if σ i = σ ℓ then ((k : ℝ) - 1) / (n : ℝ) else -(1 : ℝ) / (n : ℝ)) * v ℓ =
      ∑ ℓ : Fin n, ((if σ ℓ = σ i then ((k : ℝ) / (n : ℝ)) * v i else 0) -
        (1 / (n : ℝ)) * v ℓ) := Finset.sum_congr rfl fun ℓ _ ↦ by
    by_cases h : σ i = σ ℓ
    · simp only [h, ↓reduceIte, hconst i ℓ h]; ring
    · simp only [h, ↓reduceIte, Ne.symm h]; ring
  rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_zero, sub_zero,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    isBalancedAssignment_card_real hσ (by omega) (σ i)]
  field_simp [hk0, hn0]

/-- The column space of `helmertOrthonormalMatrix σ` has dimension `k - 1`. -/
theorem finrank_range_helmert {n k : ℕ} {σ : Fin n → Fin k} (hσ : IsBalancedAssignment σ)
    (hn : 0 < n) :
    Module.finrank ℝ (LinearMap.range (helmertOrthonormalMatrix σ).mulVecLin) = k - 1 := by
  have hinj : Function.Injective (helmertOrthonormalMatrix σ).mulVecLin := fun x y hxy ↦ by
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      helmertOrthonormalMatrix_transpose_mul_self hσ hn, Matrix.one_mulVec] using
      congrArg ((helmertOrthonormalMatrix σ)ᵀ *ᵥ ·) hxy
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

private lemma const_of_expectedBlockMatrix_mulVec {n k : ℕ} {σ : Fin n → Fin k}
    {μ_in μ_out μ : ℝ} {v : Fin n → ℝ} (hμ0 : μ ≠ 0)
    (hv : expectedBlockMatrix μ_in μ_out σ *ᵥ v = μ • v) :
    ∀ i ℓ : Fin n, σ i = σ ℓ → v i = v ℓ := fun i ℓ hiℓ ↦ by
  have hi := congrFun hv i; have hℓ := congrFun hv ℓ
  simp only [mulVec, dotProduct, expectedBlockMatrix_apply, hiℓ, Pi.smul_apply, smul_eq_mul]
    at hi hℓ
  exact mul_left_cancel₀ hμ0 (hi.symm.trans hℓ)

private lemma dot_ones_of_mulVec {n k : ℕ} {σ : Fin n → Fin k} (hσ : IsBalancedAssignment σ)
    (hk : 0 < k) {μ_in μ_out μ : ℝ} {v : Fin n → ℝ}
    (hv : expectedBlockMatrix μ_in μ_out σ *ᵥ v = μ • v) :
    (μ - ((n : ℝ) / (k : ℝ)) * (μ_in + ((k - 1 : ℕ) : ℝ) * μ_out)) * ∑ i : Fin n, v i = 0 := by
  have hsym : (expectedBlockMatrix μ_in μ_out σ)ᵀ = expectedBlockMatrix μ_in μ_out σ := by
    simpa using (isHermitian_expectedBlockMatrix μ_in μ_out σ).eq
  have hdot : (fun _ : Fin n ↦ (1 : ℝ)) ⬝ᵥ (expectedBlockMatrix μ_in μ_out σ *ᵥ v) =
      (expectedBlockMatrix μ_in μ_out σ *ᵥ (fun _ ↦ (1 : ℝ))) ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym]
  rw [hv, expectedBlockMatrix_mulVec_ones hσ hk μ_in μ_out] at hdot
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, one_mul, ← Finset.mul_sum] at hdot; linarith

private lemma col_mulVec_of_mul_smul {n d : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin n) (Fin d) ℝ} {μ : ℝ} (hBU : B * U = μ • U) (j : Fin d) :
    B *ᵥ (fun i ↦ U i j) = μ • (fun i ↦ U i j) := by
  ext i; simpa only [Matrix.mul_apply, mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply,
    smul_eq_mul] using congrFun (congrFun hBU i) j

/-- When `μ_in > μ_out > 0`, any `λ_*`-eigenvector of `B_σ` is community-constant, sums to
zero, and lies in `range (helmertOrthonormalMatrix σ)`. -/
theorem expectedBlockMatrix_eigenvector_lamStar {n k : ℕ} {σ : Fin n → Fin k}
    (hσ : IsBalancedAssignment σ) (hn : 0 < n) (hk : 2 ≤ k) {μ_in μ_out : ℝ}
    (hμ : μ_out < μ_in) (hμ_out : 0 < μ_out) {v : Fin n → ℝ}
    (hv : expectedBlockMatrix μ_in μ_out σ *ᵥ v = ((μ_in - μ_out) / (k : ℝ) * (n : ℝ)) • v) :
    (∀ i ℓ : Fin n, σ i = σ ℓ → v i = v ℓ) ∧ ∑ i : Fin n, v i = 0 ∧
      helmertOrthonormalMatrix σ *ᵥ ((helmertOrthonormalMatrix σ)ᵀ *ᵥ v) = v := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlam_pos : 0 < (μ_in - μ_out) / (k : ℝ) * (n : ℝ) :=
    mul_pos (div_pos (sub_pos.mpr hμ) (Nat.cast_pos.mpr (by omega))) (Nat.cast_pos.mpr hn)
  have hconst := const_of_expectedBlockMatrix_mulVec hlam_pos.ne' hv
  have hfac := dot_ones_of_mulVec hσ (by omega) hv
  rw [show ((μ_in - μ_out) / (k : ℝ) * (n : ℝ) -
      ((n : ℝ) / (k : ℝ)) * (μ_in + ((k - 1 : ℕ) : ℝ) * μ_out)) = -((n : ℝ) * μ_out) by
    rw [Nat.cast_sub (by omega)]; push_cast; field_simp [hk0]; ring] at hfac
  have hsum : ∑ i, v i = 0 := (mul_eq_zero.mp hfac).resolve_left
    (neg_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hμ_out.ne'))
  exact ⟨hconst, hsum, mem_range_helmert_of_const_of_sum_eq_zero hσ hn hk hconst hsum⟩

/-- Complete classification of eigenpairs of `B_σ` when `μ_in > μ_out > 0`. -/
theorem expectedBlockMatrix_eigenpair_trichotomy {n k : ℕ} {σ : Fin n → Fin k}
    (hσ : IsBalancedAssignment σ) (hn : 0 < n) (hk : 2 ≤ k) {μ_in μ_out : ℝ}
    (hμ : μ_out < μ_in) (hμ_out : 0 < μ_out) {v : Fin n → ℝ} {μ : ℝ}
    (hv : expectedBlockMatrix μ_in μ_out σ *ᵥ v = μ • v) (hv0 : v ≠ 0) :
    (μ = ((n : ℝ) / (k : ℝ)) * (μ_in + ((k - 1 : ℕ) : ℝ) * μ_out) ∧
        ∃ α : ℝ, v = fun _ ↦ α) ∨
      (μ = (μ_in - μ_out) / (k : ℝ) * (n : ℝ) ∧
        v ∈ LinearMap.range (helmertOrthonormalMatrix σ).mulVecLin) ∨
      (μ = 0 ∧ ∀ c : Fin k, ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ σ i = c), v i = 0) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hfac := dot_ones_of_mulVec hσ (by omega) hv
  by_cases hμ0 : μ = 0
  · right; right; refine ⟨hμ0, fun c ↦ ?_⟩
    obtain ⟨i, hi⟩ := exists_preimage_of_isBalanced hσ hn c
    have hlam_pos : 0 < ((n : ℝ) / (k : ℝ)) * (μ_in + ((k - 1 : ℕ) : ℝ) * μ_out) :=
      mul_pos (div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr (by omega)))
        (add_pos_of_pos_of_nonneg (hμ_out.trans hμ) (by positivity))
    rw [hμ0, zero_sub] at hfac
    have hsum_all : ∑ j, v j = 0 :=
      (mul_eq_zero.mp hfac).resolve_left (neg_ne_zero.mpr hlam_pos.ne')
    have hsplit : (expectedBlockMatrix μ_in μ_out σ *ᵥ v) i =
        (μ_in - μ_out) * ∑ j ∈ Finset.univ.filter (fun j ↦ σ j = c), v j + μ_out * ∑ j, v j := by
      simp only [mulVec, dotProduct, expectedBlockMatrix_apply, hi, eq_comm (a := c)]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    rw [show (expectedBlockMatrix μ_in μ_out σ *ᵥ v) i = 0 by simpa [hμ0] using congrFun hv i,
      hsum_all, mul_zero, add_zero] at hsplit
    exact (mul_eq_zero.mp hsplit.symm).resolve_left (sub_ne_zero.mpr hμ.ne')
  · have hconst := const_of_expectedBlockMatrix_mulVec hμ0 hv
    rcases mul_eq_zero.mp hfac with hlam_diff | hsum
    · left; have hlam := sub_eq_zero.mp hlam_diff
      refine ⟨hlam, (∑ j : Fin n, v j) / (n : ℝ), funext fun i ↦ ?_⟩
      let g : Fin k → ℝ := fun c ↦ v (exists_preimage_of_isBalanced hσ hn c).choose
      have hv_eq (j : Fin n) : v j = g (σ j) :=
        hconst j _ (exists_preimage_of_isBalanced hσ hn (σ j)).choose_spec.symm
      have hcomp := congrFun (expectedBlockMatrix_mulVec_comp hσ (by omega) μ_in μ_out g) i
      rw [show (fun j ↦ g (σ j)) = v from (funext hv_eq).symm, hv, hlam] at hcomp
      simp only [Pi.smul_apply, smul_eq_mul, hv_eq i] at hcomp
      have hinner := mul_left_cancel₀ (div_ne_zero hn0 hk0) (by simpa only [mul_assoc] using hcomp)
      rw [Nat.cast_sub (by omega)] at hinner; push_cast at hinner
      have hzero : (k : ℝ) * g (σ i) - ∑ c : Fin k, g c = 0 := (mul_eq_zero.mp
        (show μ_out * ((k : ℝ) * g (σ i) - ∑ c : Fin k, g c) = 0 by linarith)).resolve_left
        hμ_out.ne'
      have hsum_g : ∑ j, v j = ((n : ℝ) / (k : ℝ)) * ∑ c, g c := by
        simpa only [hv_eq] using sum_comp_assignment_eq hσ (by omega) g
      rw [hv_eq i, hsum_g]; field_simp [hk0, hn0]; linarith
    · right; left
      have hH := mem_range_helmert_of_const_of_sum_eq_zero hσ hn hk hconst hsum
      have hBH := congrArg (expectedBlockMatrix μ_in μ_out σ *ᵥ ·) hH
      rw [Matrix.mulVec_mulVec, expectedBlockMatrix_mul_helmert hσ μ_in μ_out,
        Matrix.smul_mulVec, hH, hv] at hBH
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv0
      have hpt := congrFun hBH i₀; simp only [Pi.smul_apply, smul_eq_mul] at hpt
      exact ⟨mul_right_cancel₀ hi₀ hpt.symm, (helmertOrthonormalMatrix σ)ᵀ *ᵥ v, hH⟩

/-- Any orthonormal `λ_*`-eigenbasis `U` of `B_σ` factors uniquely as `U = H * R`. -/
theorem orthonormal_eigenbasis_eq_helmert_mul {n k : ℕ} {σ : Fin n → Fin k}
    (hσ : IsBalancedAssignment σ) (hn : 0 < n) (hk : 2 ≤ k) {μ_in μ_out : ℝ}
    (hμ : μ_out < μ_in) (hμ_out : 0 < μ_out) {U : Matrix (Fin n) (Fin (k - 1)) ℝ}
    (hUtU : Uᵀ * U = 1)
    (hBU : expectedBlockMatrix μ_in μ_out σ * U = ((μ_in - μ_out) / (k : ℝ) * (n : ℝ)) • U) :
    ∃! R : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ,
      Rᵀ * R = 1 ∧ U = helmertOrthonormalMatrix σ * R := by
  let H := helmertOrthonormalMatrix σ; let R₀ := Hᵀ * U
  have hHR : H * R₀ = U := by
    ext i j; simpa only [R₀, mulVec_mulVec, mulVec, dotProduct, Matrix.mul_apply, H] using
      congrFun (expectedBlockMatrix_eigenvector_lamStar hσ hn hk hμ hμ_out
        (col_mulVec_of_mul_smul hBU j)).2.2 i
  have hRtR : R₀ᵀ * R₀ = 1 := by
    simpa only [R₀, transpose_mul, transpose_transpose, Matrix.mul_assoc, hHR] using hUtU
  refine ⟨R₀, ⟨hRtR, hHR.symm⟩, fun R ⟨_, hR⟩ ↦ ?_⟩
  rw [← Matrix.one_mul R, ← helmertOrthonormalMatrix_transpose_mul_self hσ hn,
    Matrix.mul_assoc, ← hR]

/-- Structural properties of any orthonormal `λ_*`-eigenbasis `U` of `B_σ`. -/
theorem orthonormal_eigenbasis_structure {n k : ℕ} {σ : Fin n → Fin k}
    (hσ : IsBalancedAssignment σ) (hn : 0 < n) (hk : 2 ≤ k) {μ_in μ_out : ℝ}
    (hμ : μ_out < μ_in) (hμ_out : 0 < μ_out) {U : Matrix (Fin n) (Fin (k - 1)) ℝ}
    (hUtU : Uᵀ * U = 1)
    (hBU : expectedBlockMatrix μ_in μ_out σ * U = ((μ_in - μ_out) / (k : ℝ) * (n : ℝ)) • U) :
    (∀ i ℓ : Fin n, ∀ j : Fin (k - 1), σ i = σ ℓ → U i j = U ℓ j) ∧
      U * Uᵀ = helmertOrthonormalMatrix σ * (helmertOrthonormalMatrix σ)ᵀ ∧
      (∃ rep : Fin (k - 1) → Fin k → ℝ, (∀ i j, U i j = rep j (σ i)) ∧
        (∀ j, ∑ c : Fin k, ((n : ℝ) / (k : ℝ)) * rep j c ^ 2 = 1) ∧
        (∀ j c, rep j c ^ 2 ≤ (k : ℝ) / (n : ℝ))) ∧
      (∀ i j, U i j ^ 2 ≤ (k : ℝ) / (n : ℝ) ∧ |Real.sqrt (n : ℝ) * U i j| < Real.sqrt (k : ℝ)) := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨R, ⟨hR_orth, hUR⟩, _⟩ := orthonormal_eigenbasis_eq_helmert_mul hσ hn hk hμ hμ_out hUtU hBU
  have hUUt : U * Uᵀ = helmertOrthonormalMatrix σ * (helmertOrthonormalMatrix σ)ᵀ := by
    rw [hUR, transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (helmertOrthonormalMatrix σ),
      _root_.mul_eq_one_comm.mp hR_orth, Matrix.mul_one]
  have hconst (i ℓ : Fin n) (j : Fin (k - 1)) (hiℓ : σ i = σ ℓ) : U i j = U ℓ j :=
    (expectedBlockMatrix_eigenvector_lamStar hσ hn hk hμ hμ_out
      (col_mulVec_of_mul_smul hBU j)).1 i ℓ hiℓ
  let rep : Fin (k - 1) → Fin k → ℝ :=
    fun j c ↦ U (exists_preimage_of_isBalanced hσ hn c).choose j
  have hrep_eq (i : Fin n) (j : Fin (k - 1)) : U i j = rep j (σ i) :=
    hconst i _ j (exists_preimage_of_isBalanced hσ hn (σ i)).choose_spec.symm
  have hrep_norm (j : Fin (k - 1)) : ∑ c : Fin k, ((n : ℝ) / (k : ℝ)) * rep j c ^ 2 = 1 := by
    have hjj := congrFun (congrFun hUtU j) j; rw [Matrix.mul_apply, Matrix.one_apply_eq] at hjj
    have hsum : ∑ i : Fin n, Uᵀ j i * U i j = ((n : ℝ) / (k : ℝ)) * ∑ c : Fin k, rep j c ^ 2 := by
      simpa only [transpose_apply, hrep_eq, ← sq] using
        sum_comp_assignment_eq hσ (by omega) fun c ↦ rep j c ^ 2
    rwa [hsum, Finset.mul_sum] at hjj
  have hrep_bd (j : Fin (k - 1)) (c : Fin k) : rep j c ^ 2 ≤ (k : ℝ) / (n : ℝ) := by
    have hle := Finset.single_le_sum (f := fun c' ↦ ((n : ℝ) / (k : ℝ)) * rep j c' ^ 2)
      (fun _ _ ↦ by positivity) (Finset.mem_univ c)
    rw [hrep_norm j, div_mul_eq_mul_div, div_le_iff₀ hk0, one_mul] at hle
    exact (le_div_iff₀ hn0).mpr (by linarith)
  have hdiag (i : Fin n) : ∑ j : Fin (k - 1), U i j ^ 2 = ((k : ℝ) - 1) / (n : ℝ) := by
    have hii := congrFun (congrFun hUUt i) i
    simpa [helmertOrthonormalMatrix_mul_transpose_apply σ hn hk i i, Matrix.mul_apply, ← sq]
      using hii
  refine ⟨hconst, hUUt, ⟨rep, hrep_eq, hrep_norm, hrep_bd⟩, fun i j ↦ ?_⟩
  have hle1 : U i j ^ 2 ≤ ((k : ℝ) - 1) / (n : ℝ) :=
    (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans_eq (hdiag i)
  have hlt_kn : ((k : ℝ) - 1) / (n : ℝ) < (k : ℝ) / (n : ℝ) :=
    div_lt_div_of_pos_right (by linarith) hn0
  refine ⟨hle1.trans hlt_kn.le, abs_lt.mpr (abs_lt_of_sq_lt_sq' ?_ (Real.sqrt_nonneg _))⟩
  rw [mul_pow, Real.sq_sqrt hn0.le, Real.sq_sqrt hk0.le]
  have hmul := mul_lt_mul_of_pos_left (hle1.trans_lt hlt_kn) hn0
  rwa [mul_div_cancel₀ _ hn0.ne'] at hmul

/-! ### 3. Row Centroid Separation (Lemma 4.2 `\label{distancecentroids}`) -/

private lemma paperRep_row_dist_sq_ge {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) {a b : Fin k}
    (hab : a ≠ b) :
    (k : ℝ) / (n : ℝ) ≤ ∑ j : Fin (k - 1), (paperRep n k j a - paperRep n k j b) ^ 2 := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k; have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq : Real.sqrt ((k : ℝ) / (2 * (n : ℝ))) ^ 2 = (k : ℝ) / (2 * (n : ℝ)) :=
    Real.sq_sqrt (by positivity)
  wlog hb0 : b.1 ≠ 0 generalizing a b
  · rw [Finset.sum_congr rfl fun j _ ↦ sub_sq_comm _ _]
    exact this hab.symm fun ha0 ↦ hab (Fin.ext (ha0.trans (not_not.mp hb0).symm))
  by_cases ha0 : a.1 = 0
  · let j : Fin (k - 1) := ⟨b.1 - 1, by omega⟩
    have hle := Finset.single_le_sum (f := fun m ↦ (paperRep n k m a - paperRep n k m b) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    rw [paperRep_zero j ha0, paperRep_succ j (by simp only [j]; omega),
      show ∀ s : ℝ, (s - -s) ^ 2 = 4 * s ^ 2 from fun _ ↦ by ring, hsq] at hle
    have h4 : 4 * ((k : ℝ) / (2 * (n : ℝ))) = 2 * ((k : ℝ) / (n : ℝ)) := by ring
    linarith [hle, h4, div_nonneg hk0 hn0.le]
  · let j₁ : Fin (k - 1) := ⟨a.1 - 1, by omega⟩; let j₂ : Fin (k - 1) := ⟨b.1 - 1, by omega⟩
    have hjne : j₁ ≠ j₂ := fun h ↦ hab (Fin.ext (by
      have := congrArg Fin.val h; simp only [j₁, j₂] at this; omega))
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (s := ({j₁, j₂} : Finset (Fin (k - 1))))
      (f := fun m ↦ (paperRep n k m a - paperRep n k m b) ^ 2)
      (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)
    have hj₁ : a.1 = j₁.1 + 1 := by simp only [j₁]; omega
    have hj₂ : b.1 = j₂.1 + 1 := by simp only [j₂]; omega
    rw [Finset.sum_pair hjne, paperRep_succ j₁ hj₁,
      paperRep_else j₁ hb0 (fun h ↦ hab (Fin.ext (hj₁.trans h.symm))),
      paperRep_else j₂ ha0 (fun h ↦ hab (Fin.ext (h.trans hj₂.symm))), paperRep_succ j₂ hj₂,
      sub_zero, zero_sub, neg_neg, hsq] at hle
    have h2 : (k : ℝ) / (2 * (n : ℝ)) + (k : ℝ) / (2 * (n : ℝ)) = (k : ℝ) / (n : ℝ) := by ring
    linarith

/-- Lower bound `√(k / n)` on Euclidean row separation for `paperEigVecU σ`. -/
theorem paperEigVecU_row_dist_ge {n k : ℕ} (σ : Fin n → Fin k) (hn : 0 < n) (hk : 2 ≤ k)
    {i ℓ : Fin n} (hneq : σ i ≠ σ ℓ) :
    Real.sqrt ((k : ℝ) / (n : ℝ)) ≤
      ‖WithLp.toLp 2 (paperEigVecU σ i) - WithLp.toLp 2 (paperEigVecU σ ℓ)‖ := by
  refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
  rw [EuclideanSpace.norm_sq_eq]; simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  exact paperRep_row_dist_sq_ge hn hk hneq

/-- Exact squared Euclidean distance `2 * k / n` between distinct-community rows of any
orthonormal `λ_*`-eigenbasis `U` of `B_σ`. -/
theorem orthonormal_eigenbasis_row_dist_sq_eq {n k : ℕ} {σ : Fin n → Fin k}
    (hσ : IsBalancedAssignment σ) (hn : 0 < n) (hk : 2 ≤ k) {μ_in μ_out : ℝ}
    (hμ : μ_out < μ_in) (hμ_out : 0 < μ_out) {U : Matrix (Fin n) (Fin (k - 1)) ℝ}
    (hUtU : Uᵀ * U = 1)
    (hBU : expectedBlockMatrix μ_in μ_out σ * U = ((μ_in - μ_out) / (k : ℝ) * (n : ℝ)) • U)
    {i ℓ : Fin n} (hneq : σ i ≠ σ ℓ) :
    ‖WithLp.toLp 2 (U i) - WithLp.toLp 2 (U ℓ)‖ ^ 2 = 2 * (k : ℝ) / (n : ℝ) := by
  have hUUt := (orthonormal_eigenbasis_structure hσ hn hk hμ hμ_out hUtU hBU).2.1
  have hdiag (x : Fin n) : (U * Uᵀ) x x = ((k : ℝ) - 1) / (n : ℝ) := by
    simp [hUUt, helmertOrthonormalMatrix_mul_transpose_apply σ hn hk x x]
  have hiℓ : (U * Uᵀ) i ℓ = -(1 : ℝ) / (n : ℝ) := by
    simp [hUUt, helmertOrthonormalMatrix_mul_transpose_apply σ hn hk i ℓ, hneq]
  rw [EuclideanSpace.norm_sq_eq]; simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  change ∑ j : Fin (k - 1), (U i j - U ℓ j) ^ 2 = _
  rw [show (fun j ↦ (U i j - U ℓ j) ^ 2) =
      fun j ↦ U i j * Uᵀ j i + U ℓ j * Uᵀ j ℓ - 2 * (U i j * Uᵀ j ℓ) from
    funext fun j ↦ by simp only [transpose_apply]; ring,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Matrix.mul_apply, ← Matrix.mul_apply, ← Matrix.mul_apply, hdiag i, hdiag ℓ, hiℓ]; ring

/-- Lower bound `√(k / n)` on Euclidean row separation for any orthonormal `λ_*`-eigenbasis. -/
theorem orthonormal_eigenbasis_row_dist_ge {n k : ℕ} {σ : Fin n → Fin k}
    (hσ : IsBalancedAssignment σ) (hn : 0 < n) (hk : 2 ≤ k) {μ_in μ_out : ℝ}
    (hμ : μ_out < μ_in) (hμ_out : 0 < μ_out) {U : Matrix (Fin n) (Fin (k - 1)) ℝ}
    (hUtU : Uᵀ * U = 1)
    (hBU : expectedBlockMatrix μ_in μ_out σ * U = ((μ_in - μ_out) / (k : ℝ) * (n : ℝ)) • U)
    {i ℓ : Fin n} (hneq : σ i ≠ σ ℓ) :
    Real.sqrt ((k : ℝ) / (n : ℝ)) ≤ ‖WithLp.toLp 2 (U i) - WithLp.toLp 2 (U ℓ)‖ := by
  refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
  rw [orthonormal_eigenbasis_row_dist_sq_eq hσ hn hk hμ hμ_out hUtU hBU hneq]
  have h2k : 2 * (k : ℝ) / (n : ℝ) = (k : ℝ) / (n : ℝ) + (k : ℝ) / (n : ℝ) := by ring
  linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_pos.mpr hn).le]

/-! ### 4. Two-Sided Multiplicative Chernoff Bound (Lemma 4.3 `\label{chernoff}`) -/

/-- Two-sided multiplicative Chernoff bound for independent `[0, 1]`-valued random variables. -/
theorem twoSided_chernoff_Icc {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : ι → Ω → ℝ} {s : Finset ι} {γ : ℝ} (h_indep : iIndepFun X P)
    (hX : ∀ i ∈ s, AEMeasurable (X i) P)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    P.real {ω | γ * (∑ i ∈ s, P[X i]) ≤ |∑ i ∈ s, X i ω - ∑ i ∈ s, P[X i]|} ≤
      2 * Real.exp (-γ ^ 2 * (∑ i ∈ s, P[X i]) / 3) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  set m : ℝ := ∑ i ∈ s, P[X i]
  have hm : 0 ≤ m := Finset.sum_nonneg fun i hi ↦
    integral_nonneg_of_ae ((h01 i hi).mono fun _ hω ↦ hω.1)
  have hsub : {ω | γ * m ≤ |∑ i ∈ s, X i ω - m|} ⊆
      {ω | (1 + γ) * m ≤ ∑ i ∈ s, X i ω} ∪ {ω | ∑ i ∈ s, X i ω ≤ (1 - γ) * m} := by
    intro ω hω; rw [Set.mem_ofPred_eq] at hω
    rcases le_abs.mp hω with h | h
    · left; exact show (1 + γ) * m ≤ ∑ i ∈ s, X i ω by linarith
    · right; exact show ∑ i ∈ s, X i ω ≤ (1 - γ) * m by linarith
  have hlo : Real.exp (-m * γ ^ 2 / 2) ≤ Real.exp (-m * γ ^ 2 / 3) :=
    Real.exp_le_exp.mpr (by have hnn : 0 ≤ m * γ ^ 2 := mul_nonneg hm (sq_nonneg γ); linarith)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  have hsum := add_le_add
    (h_indep.measureReal_sum_ge_one_add_mul_le_exp_div_three hX h01 hγ0 hγ1)
    ((h_indep.measureReal_sum_le_one_sub_mul_le_exp hX h01 hγ0).trans hlo)
  rwa [show Real.exp (-m * γ ^ 2 / 3) + Real.exp (-m * γ ^ 2 / 3) =
      2 * Real.exp (-γ ^ 2 * m / 3) by ring_nf] at hsum

/-- Two-sided multiplicative Chernoff bound for independent `{0, 1}`-valued random variables. -/
theorem twoSided_chernoff_zero_one {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : ι → Ω → ℝ} {s : Finset ι} {γ : ℝ} (h_indep : iIndepFun X P)
    (hX : ∀ i ∈ s, AEMeasurable (X i) P)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω = 0 ∨ X i ω = 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    P.real {ω | γ * (∑ i ∈ s, P[X i]) < |∑ i ∈ s, X i ω - ∑ i ∈ s, P[X i]|} ≤
      2 * Real.exp (-γ ^ 2 * (∑ i ∈ s, P[X i]) / 3) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hIcc : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1 := fun i hi ↦
    (h01 i hi).mono fun _ hω ↦ by rcases hω with h | h <;> rw [h] <;> norm_num
  have hsub : {ω | γ * (∑ i ∈ s, P[X i]) < |∑ i ∈ s, X i ω - ∑ i ∈ s, P[X i]|} ⊆
      {ω | γ * (∑ i ∈ s, P[X i]) ≤ |∑ i ∈ s, X i ω - ∑ i ∈ s, P[X i]|} := by
    intro ω hω; rw [Set.mem_ofPred_eq] at hω ⊢; exact hω.le
  exact (measureReal_mono hsub).trans (twoSided_chernoff_Icc h_indep hX hIcc hγ0.le hγ1.le)

/-! ### 5. Davis–Kahan Perturbation, Repaired Projection Bound, and Orthogonal Procrustes -/

section L2OpHelper
open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_transpose_mul_le_one {n d : Type*} [Fintype n] [Fintype d] [DecidableEq d]
    {E₀ F₀ : Matrix n d ℝ} (hE₀ : E₀ᵀ * E₀ = 1) (hF₀ : F₀ᵀ * F₀ = 1) : ‖E₀ᵀ * F₀‖ ≤ 1 := by
  classical
  have hnorm (A : Matrix n d ℝ) (hA : Aᵀ * A = 1) : ‖A‖ ≤ 1 := by
    rw [← Matrix.posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one,
      Matrix.conjTranspose_eq_transpose_of_trivial, hA, sub_self]; exact Matrix.PosSemidef.zero
  have hEt : ‖E₀ᵀ‖ ≤ 1 := by
    simpa only [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
      using hnorm E₀ hE₀
  exact (Matrix.l2_opNorm_mul E₀ᵀ F₀).trans
    ((mul_le_mul hEt (hnorm F₀ hF₀) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

end L2OpHelper

section DavisKahanAndProcrustes
open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_sq_eq_card {n d : Type*} [Fintype n] [Fintype d] [DecidableEq d]
    {A : Matrix n d ℝ} (hA : Aᵀ * A = 1) : ‖A‖ ^ 2 = (Fintype.card d : ℝ) := by
  rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, hA, trace_one]

private lemma hermitian_eigenvectorUnitary_diag {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : A.IsHermitian) :
    star (hA.eigenvectorUnitary : Matrix d d ℝ) * A * (hA.eigenvectorUnitary : Matrix d d ℝ) =
      diagonal hA.eigenvalues := by
  have h := hA.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at h
  simpa only [Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] using h

private lemma davisKahan_frobenius_sylvester {n d m : Type*} [Fintype n] [Fintype d] [Fintype m]
    [DecidableEq d] [DecidableEq m] {Mtilde : Matrix n n ℝ} (hMtilde : Mtilde.IsHermitian)
    {M : Matrix n n ℝ} {E₀ : Matrix n d ℝ} {F₁ : Matrix n m ℝ} {Λ₀ : Matrix d d ℝ}
    {Γ₁ : Matrix m m ℝ} (hΛ₀ : Λ₀.IsHermitian) (hΓ₁ : Γ₁.IsHermitian)
    (hME : M * E₀ = E₀ * Λ₀) (hMF : Mtilde * F₁ = F₁ * Γ₁) (V : unitaryGroup m ℝ) (γ : m → ℝ)
    (hV_diag : star (V : Matrix m m ℝ) * Γ₁ * (V : Matrix m m ℝ) = diagonal γ) {a b ε : ℝ}
    (hε : 0 < ε) (hΛ_spec : ∀ c : d, hΛ₀.eigenvalues c ∈ Set.Icc a b)
    (hγ_spec : ∀ r : m, γ r ∉ Set.Ioo (a - ε) (b + ε)) :
    ‖F₁ᵀ * E₀‖ ≤ ‖F₁ᵀ * (Mtilde - M) * E₀‖ / ε := by
  let W := hΛ₀.eigenvectorUnitary
  have hVV : (V : Matrix m m ℝ) * star (V : Matrix m m ℝ) = 1 := by
    rw [← Unitary.coe_star]; exact Unitary.coe_mul_star_self V
  have hWW : (W : Matrix d d ℝ) * star (W : Matrix d d ℝ) = 1 := by
    rw [← Unitary.coe_star]; exact Unitary.coe_mul_star_self W
  have hVΓ : star (V : Matrix m m ℝ) * Γ₁ = diagonal γ * star (V : Matrix m m ℝ) := by
    rw [← hV_diag, Matrix.mul_assoc (star _ * Γ₁), hVV, Matrix.mul_one]
  have hΛW : Λ₀ * (W : Matrix d d ℝ) = (W : Matrix d d ℝ) * diagonal hΛ₀.eigenvalues := by
    rw [← hermitian_eigenvectorUnitary_diag hΛ₀, Matrix.mul_assoc (star _) Λ₀,
      ← Matrix.mul_assoc (W : Matrix d d ℝ) (star _), hWW, Matrix.one_mul]
  have hFtM : F₁ᵀ * Mtilde = Γ₁ * F₁ᵀ := by
    have h := congrArg transpose hMF.symm; simp only [transpose_mul] at h
    simpa only [show Mtildeᵀ = Mtilde from by simpa using hMtilde.eq,
      show Γ₁ᵀ = Γ₁ from by simpa using hΓ₁.eq] using h.symm
  have hsylv : F₁ᵀ * (Mtilde - M) * E₀ = Γ₁ * (F₁ᵀ * E₀) - (F₁ᵀ * E₀) * Λ₀ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hFtM, Matrix.mul_assoc F₁ᵀ M E₀, hME]
    simp only [Matrix.mul_assoc]
  let X := star (V : Matrix m m ℝ) * (F₁ᵀ * E₀) * (W : Matrix d d ℝ)
  let Y := star (V : Matrix m m ℝ) * (F₁ᵀ * (Mtilde - M) * E₀) * (W : Matrix d d ℝ)
  have hY_eq : Y = diagonal γ * X - X * diagonal hΛ₀.eigenvalues := by
    dsimp only [Y, X]; rw [hsylv, Matrix.mul_sub, Matrix.sub_mul]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star _) Γ₁, hVΓ, hΛW]; simp only [Matrix.mul_assoc]
  have hnorm (A : Matrix m d ℝ) :
      ‖star (V : Matrix m m ℝ) * A * (W : Matrix d d ℝ)‖ = ‖A‖ := by
    rw [Matrix.frobenius_norm_mul_unitary, ← Unitary.coe_star,
      Matrix.frobenius_norm_unitary_mul (star V)]
  rw [← hnorm (F₁ᵀ * E₀), ← hnorm (F₁ᵀ * (Mtilde - M) * E₀)]
  have hgap (r : m) (c : d) : ε ^ 2 ≤ (γ r - hΛ₀.eigenvalues c) ^ 2 := by
    have hac := (hΛ_spec c).1; have hcb := (hΛ_spec c).2
    have hnot : γ r ≤ a - ε ∨ b + ε ≤ γ r := by by_contra h; push Not at h; exact hγ_spec r h
    have habs : ε ≤ |γ r - hΛ₀.eigenvalues c| := by
      rcases hnot with hlo | hhi
      · exact le_trans (by linarith) (neg_le_abs _)
      · exact le_trans (by linarith) (le_abs_self _)
    simpa only [sq_abs] using pow_le_pow_left₀ hε.le habs 2
  have hsq : (ε * ‖X‖) ^ 2 ≤ ‖Y‖ ^ 2 := by
    have hsum_sq (A : Matrix m d ℝ) : ‖A‖ ^ 2 = ∑ r : m, ∑ c : d, A r c ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
    rw [mul_pow, hsum_sq, hsum_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun c _ ↦ ?_
    rw [show Y r c = (γ r - hΛ₀.eigenvalues c) * X r c by
        rw [hY_eq, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring, mul_pow]
    exact mul_le_mul_of_nonneg_right (hgap r c) (sq_nonneg _)
  exact (le_div_iff₀' hε).mpr
    ((sq_le_sq₀ (mul_nonneg hε.le (norm_nonneg _)) (norm_nonneg _)).mp hsq)

/-- Frobenius Davis–Kahan subspace perturbation bound. -/
theorem davisKahan_frobenius {n d m : Type*} [Fintype n] [Fintype d] [Fintype m] [DecidableEq d]
    [DecidableEq m] {M Mtilde : Matrix n n ℝ} (hMtilde : Mtilde.IsHermitian)
    {E₀ : Matrix n d ℝ} {F₁ : Matrix n m ℝ} {Λ₀ : Matrix d d ℝ} {Γ₁ : Matrix m m ℝ}
    (hΛ₀ : Λ₀.IsHermitian) (hΓ₁ : Γ₁.IsHermitian) (hME : M * E₀ = E₀ * Λ₀)
    (hMF : Mtilde * F₁ = F₁ * Γ₁) {a b ε : ℝ} (hε : 0 < ε)
    (hΛ_spec : ∀ c : d, hΛ₀.eigenvalues c ∈ Set.Icc a b)
    (hΓ_spec : ∀ r : m, hΓ₁.eigenvalues r ∉ Set.Ioo (a - ε) (b + ε)) :
    ‖F₁ᵀ * E₀‖ ≤ ‖F₁ᵀ * (Mtilde - M) * E₀‖ / ε :=
  davisKahan_frobenius_sylvester hMtilde hΛ₀ hΓ₁ hME hMF hΓ₁.eigenvectorUnitary
    hΓ₁.eigenvalues (hermitian_eigenvectorUnitary_diag hΓ₁) hε hΛ_spec hΓ_spec

/-- Diagonal-`Γ₁` Frobenius Davis–Kahan bound when `Mtilde * F₁ = F₁ * diagonal γ₁`. -/
theorem davisKahan_frobenius_diagonal {n d m : Type*} [Fintype n] [Fintype d] [Fintype m]
    [DecidableEq d] [DecidableEq m] {M Mtilde : Matrix n n ℝ} (hMtilde : Mtilde.IsHermitian)
    {E₀ : Matrix n d ℝ} {F₁ : Matrix n m ℝ} {Λ₀ : Matrix d d ℝ} (γ₁ : m → ℝ)
    (hΛ₀ : Λ₀.IsHermitian) (hME : M * E₀ = E₀ * Λ₀) (hMF : Mtilde * F₁ = F₁ * diagonal γ₁)
    {a b ε : ℝ} (hε : 0 < ε) (hΛ_spec : ∀ c : d, hΛ₀.eigenvalues c ∈ Set.Icc a b)
    (hγ_spec : ∀ r : m, γ₁ r ∉ Set.Ioo (a - ε) (b + ε)) :
    ‖F₁ᵀ * E₀‖ ≤ ‖F₁ᵀ * (Mtilde - M) * E₀‖ / ε := by
  have hΓ₁ : (diagonal γ₁).IsHermitian := by
    ext i j; simp only [conjTranspose_apply, star_trivial, diagonal_apply]
    split_ifs with h₁ h₂ <;> simp_all
  exact davisKahan_frobenius_sylvester hMtilde hΛ₀ hΓ₁ hME hMF 1 γ₁ (by simp) hε hΛ_spec hγ_spec

/-- Block-eigendecomposition form of `davisKahan_frobenius_diagonal`. -/
theorem davisKahan_frobenius_of_blockDecomp {n d m : Type*} [Fintype n] [Fintype d] [Fintype m]
    [DecidableEq d] [DecidableEq m] {M Mtilde : Matrix n n ℝ} (hMtilde : Mtilde.IsHermitian)
    {E₀ F₀ : Matrix n d ℝ} {E₁ F₁ : Matrix n m ℝ} {Λ₀ Γ₀ : Matrix d d ℝ} {Λ₁ : Matrix m m ℝ}
    (γ₁ : m → ℝ) (hΛ₀ : Λ₀.IsHermitian) (hE₀ : E₀ᵀ * E₀ = 1) (hE₁₀ : E₁ᵀ * E₀ = 0)
    (hF₁ : F₁ᵀ * F₁ = 1) (hF₀₁ : F₀ᵀ * F₁ = 0) (hM_eq : M = E₀ * Λ₀ * E₀ᵀ + E₁ * Λ₁ * E₁ᵀ)
    (hMtilde_eq : Mtilde = F₀ * Γ₀ * F₀ᵀ + F₁ * diagonal γ₁ * F₁ᵀ) {a b ε : ℝ} (hε : 0 < ε)
    (hΛ_spec : ∀ c : d, hΛ₀.eigenvalues c ∈ Set.Icc a b)
    (hγ_spec : ∀ r : m, γ₁ r ∉ Set.Ioo (a - ε) (b + ε)) :
    ‖F₁ᵀ * E₀‖ ≤ ‖F₁ᵀ * (Mtilde - M) * E₀‖ / ε := by
  have hME : M * E₀ = E₀ * Λ₀ := by
    rw [hM_eq, Matrix.add_mul]
    simp only [Matrix.mul_assoc, hE₀, hE₁₀, Matrix.mul_one, Matrix.mul_zero, add_zero]
  have hMF : Mtilde * F₁ = F₁ * diagonal γ₁ := by
    rw [hMtilde_eq, Matrix.add_mul]
    simp only [Matrix.mul_assoc, hF₀₁, hF₁, Matrix.mul_zero, zero_add, Matrix.mul_one]
  exact davisKahan_frobenius_diagonal hMtilde γ₁ hΛ₀ hME hMF hε hΛ_spec hγ_spec

/-- Orthogonal left-projection contraction in Frobenius norm (`‖F₁ᵀ * X‖ ≤ ‖X‖`). -/
theorem frobenius_norm_transpose_mul_le_of_orth {n m r : Type*} [Fintype n] [Fintype m]
    [Fintype r] [DecidableEq m] {F₁ : Matrix n m ℝ} (hF₁ : F₁ᵀ * F₁ = 1) (X : Matrix n r ℝ) :
    ‖F₁ᵀ * X‖ ≤ ‖X‖ := by
  classical
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  let Q : Matrix n n ℝ := 1 - F₁ * F₁ᵀ
  have hQ : Qᵀ * Q = Q := by
    simp only [Q, transpose_sub, transpose_one, transpose_mul, transpose_transpose,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc, ← Matrix.mul_assoc F₁ᵀ F₁, hF₁, Matrix.one_mul]; abel
  have hdiff : ‖X‖ ^ 2 - ‖F₁ᵀ * X‖ ^ 2 = ‖Q * X‖ ^ 2 := by
    simp only [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, transpose_mul,
      transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q, hQ]
    rw [show Xᵀ * (Q * X) = Xᵀ * X - Xᵀ * (F₁ * (F₁ᵀ * X)) by
      simp only [Q, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc], trace_sub]
  linarith [sq_nonneg ‖Q * X‖]

/-- Repaired Davis–Kahan bound `‖F₁ᵀ * E₀‖ ≤ ‖(Mtilde - M) * E₀‖ / ε` via projection
contraction (`F₁ᵀ * F₁ = 1`). -/
theorem davisKahan_frobenius_repaired {n d m : Type*} [Fintype n] [Fintype d] [Fintype m]
    [DecidableEq d] [DecidableEq m] {M Mtilde : Matrix n n ℝ} (hMtilde : Mtilde.IsHermitian)
    {E₀ : Matrix n d ℝ} {F₁ : Matrix n m ℝ} {Λ₀ : Matrix d d ℝ} (γ₁ : m → ℝ)
    (hΛ₀ : Λ₀.IsHermitian) (hF₁ : F₁ᵀ * F₁ = 1) (hME : M * E₀ = E₀ * Λ₀)
    (hMF : Mtilde * F₁ = F₁ * diagonal γ₁) {a b ε : ℝ} (hε : 0 < ε)
    (hΛ_spec : ∀ c : d, hΛ₀.eigenvalues c ∈ Set.Icc a b)
    (hγ_spec : ∀ r : m, γ₁ r ∉ Set.Ioo (a - ε) (b + ε)) :
    ‖F₁ᵀ * E₀‖ ≤ ‖(Mtilde - M) * E₀‖ / ε := by
  have h1 := davisKahan_frobenius_diagonal hMtilde γ₁ hΛ₀ hME hMF hε hΛ_spec hγ_spec
  have h2 := frobenius_norm_transpose_mul_le_of_orth hF₁ ((Mtilde - M) * E₀)
  rw [← Matrix.mul_assoc] at h2; exact h1.trans (div_le_div_of_nonneg_right h2 hε.le)

/-- Exact Frobenius norm `‖F₁‖ = √|m|` for any matrix `F₁ : Matrix n m ℝ` with `F₁ᵀ * F₁ = 1`. -/
theorem errata_frobenius_norm_orth_cols {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    {F₁ : Matrix n m ℝ} (hF₁ : F₁ᵀ * F₁ = 1) : ‖F₁‖ = Real.sqrt (Fintype.card m : ℝ) := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), frobenius_norm_sq_eq_card hF₁,
    Real.sq_sqrt (Nat.cast_nonneg _)]

private lemma frobenius_norm_sq_transpose_mul {n d m : Type*} [Fintype n] [Fintype d] [Fintype m]
    [DecidableEq n] [DecidableEq d] {E₀ F₀ : Matrix n d ℝ} {F₁ : Matrix n m ℝ}
    (hE₀ : E₀ᵀ * E₀ = 1) (hF : F₀ * F₀ᵀ + F₁ * F₁ᵀ = 1) :
    ‖F₁ᵀ * E₀‖ ^ 2 = (Fintype.card d : ℝ) - (E₀ᵀ * F₀ * F₀ᵀ * E₀).trace := by
  have hF₁Ft : F₁ * F₁ᵀ = 1 - F₀ * F₀ᵀ := eq_sub_of_add_eq' hF
  rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, transpose_mul, transpose_transpose,
    show E₀ᵀ * F₁ * (F₁ᵀ * E₀) = E₀ᵀ * (1 - F₀ * F₀ᵀ) * E₀ by
      simp only [Matrix.mul_assoc, ← hF₁Ft], Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    trace_sub, hE₀, trace_one]; simp only [Matrix.mul_assoc]

/-- Subspace projector identity: `‖F₁ᵀ * E₀‖ = ‖E₀ * E₀ᵀ - F₀ * F₀ᵀ‖ / √2`. -/
theorem frobenius_norm_transpose_mul_eq_proj_diff {n d m : Type*} [Fintype n] [Fintype d]
    [Fintype m] [DecidableEq n] [DecidableEq d] {E₀ F₀ : Matrix n d ℝ} {F₁ : Matrix n m ℝ}
    (hE₀ : E₀ᵀ * E₀ = 1) (hF₀ : F₀ᵀ * F₀ = 1) (hF : F₀ * F₀ᵀ + F₁ * F₁ᵀ = 1) :
    ‖F₁ᵀ * E₀‖ = ‖E₀ * E₀ᵀ - F₀ * F₀ᵀ‖ / Real.sqrt 2 := by
  have hsq1 := frobenius_norm_sq_transpose_mul hE₀ hF
  have hidem (A : Matrix n d ℝ) (hA : Aᵀ * A = 1) : (A * Aᵀ * (A * Aᵀ)).trace = Fintype.card d := by
    rw [Matrix.mul_assoc A Aᵀ (A * Aᵀ), ← Matrix.mul_assoc Aᵀ A Aᵀ, hA, Matrix.one_mul,
      trace_mul_comm, hA, trace_one]
  have hEF : (E₀ * E₀ᵀ * (F₀ * F₀ᵀ)).trace = (E₀ᵀ * F₀ * F₀ᵀ * E₀).trace := by
    rw [Matrix.mul_assoc E₀ E₀ᵀ (F₀ * F₀ᵀ), trace_mul_comm]; simp only [Matrix.mul_assoc]
  have hsq2 : ‖E₀ * E₀ᵀ - F₀ * F₀ᵀ‖ ^ 2 = 2 * ‖F₁ᵀ * E₀‖ ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, show (E₀ * E₀ᵀ - F₀ * F₀ᵀ)ᵀ =
        E₀ * E₀ᵀ - F₀ * F₀ᵀ by simp only [transpose_sub, transpose_mul, transpose_transpose],
      Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, trace_sub, trace_sub, trace_sub,
      hidem E₀ hE₀, hidem F₀ hF₀, hEF, trace_mul_comm (F₀ * F₀ᵀ), hEF, hsq1]; ring
  rw [← sq_eq_sq₀ (norm_nonneg _) (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg 2)),
    div_pow, Real.sq_sqrt (by norm_num), hsq2]; ring

private lemma procrustes_bound_of_mem_traceMaximizerSet {n d m : Type*} [Fintype n] [Fintype d]
    [Fintype m] [DecidableEq n] [DecidableEq d] {E₀ F₀ : Matrix n d ℝ} {F₁ : Matrix n m ℝ}
    (hE₀ : E₀ᵀ * E₀ = 1) (hF₀ : F₀ᵀ * F₀ = 1) (hF : F₀ * F₀ᵀ + F₁ * F₁ᵀ = 1)
    {Qtilde : Matrix d d ℝ} (hQt : Qtildeᵀ * Qtilde = 1)
    (hQmax : Qtilde ∈ Matrix.traceMaximizerSet (E₀ᵀ * F₀)) :
    (∀ Q : Matrix d d ℝ, Qᵀ * Q = 1 → ‖F₀ * Qtilde - E₀‖ ≤ ‖F₀ * Q - E₀‖) ∧
      ‖F₀ * Qtilde - E₀‖ ≤ Real.sqrt 2 * ‖F₁ᵀ * E₀‖ := by
  have hmin := (Matrix.frobenius_sub_mul_sq_eq_iff_mem_traceMaximizerSet E₀ F₀ hQt).mpr hQmax
  have hopt (Q : Matrix d d ℝ) (hQ : Qᵀ * Q = 1) : ‖F₀ * Qtilde - E₀‖ ≤ ‖F₀ * Q - E₀‖ := by
    rw [norm_sub_rev (F₀ * Qtilde) E₀, norm_sub_rev (F₀ * Q) E₀]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (hmin.symm ▸ Matrix.frobenius_sub_mul_sq_ge E₀ F₀ hQ)
  have hFE_sq : 2 * ‖F₁ᵀ * E₀‖ ^ 2 = 2 * (Fintype.card d : ℝ) - 2 * ‖E₀ᵀ * F₀‖ ^ 2 := by
    have h1 := frobenius_norm_sq_transpose_mul hE₀ hF
    have h2 : ‖E₀ᵀ * F₀‖ ^ 2 = (E₀ᵀ * F₀ * F₀ᵀ * E₀).trace := by
      rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, transpose_mul, transpose_transpose,
        trace_mul_comm]; simp only [Matrix.mul_assoc]
    linarith
  have h_op : @Norm.norm (Matrix d d ℝ) instL2OpNormedAddCommGroup.toNorm (E₀ᵀ * F₀) ≤ 1 :=
    l2_opNorm_transpose_mul_le_one hE₀ hF₀
  have h_nuc : ‖E₀ᵀ * F₀‖ ^ 2 ≤ Matrix.nuclearNorm (E₀ᵀ * F₀) :=
    (Matrix.frobeniusNorm_sq_le_l2_opNorm_mul_nuclearNorm (E₀ᵀ * F₀)).trans <|
      (mul_le_mul_of_nonneg_right h_op (Matrix.nuclearNorm_nonneg _)).trans_eq (one_mul _)
  have hbd_sq : ‖F₀ * Qtilde - E₀‖ ^ 2 ≤ (Real.sqrt 2 * ‖F₁ᵀ * E₀‖) ^ 2 := by
    rw [norm_sub_rev, hmin, frobenius_norm_sq_eq_card hE₀, frobenius_norm_sq_eq_card hF₀,
      mul_pow, Real.sq_sqrt (by norm_num), hFE_sq]; linarith
  exact ⟨hopt, (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    hbd_sq⟩

/-- Orthogonal Procrustes subspace bound: `∃ Qtilde` minimizing `‖F₀ * Q - E₀‖` with
`‖F₀ * Qtilde - E₀‖ ≤ √2 * ‖F₁ᵀ * E₀‖`. -/
theorem orthogonalProcrustes_davisKahan_bound {n d m : Type*} [Fintype n] [Fintype d] [Fintype m]
    [DecidableEq n] [DecidableEq d] {E₀ F₀ : Matrix n d ℝ} {F₁ : Matrix n m ℝ}
    (hE₀ : E₀ᵀ * E₀ = 1) (hF₀ : F₀ᵀ * F₀ = 1) (hF : F₀ * F₀ᵀ + F₁ * F₁ᵀ = 1) :
    ∃ Qtilde : Matrix d d ℝ, Qtildeᵀ * Qtilde = 1 ∧
      (∀ Q : Matrix d d ℝ, Qᵀ * Q = 1 → ‖F₀ * Qtilde - E₀‖ ≤ ‖F₀ * Q - E₀‖) ∧
      ‖F₀ * Qtilde - E₀‖ ≤ Real.sqrt 2 * ‖F₁ᵀ * E₀‖ := by
  obtain ⟨Qtilde, hQt, hQmax⟩ := Matrix.exists_orthogonal_mem_traceMaximizerSet (E₀ᵀ * F₀)
  exact ⟨Qtilde, hQt, procrustes_bound_of_mem_traceMaximizerSet hE₀ hF₀ hF hQt hQmax⟩

/-- Explicit SVD witness form of `orthogonalProcrustes_davisKahan_bound` (`Qtilde = P * Sᵀ`). -/
theorem orthogonalProcrustes_svd_minimizer_bound {n d m : Type*} [Fintype n] [Fintype d]
    [Fintype m] [DecidableEq n] [DecidableEq d] {E₀ F₀ : Matrix n d ℝ} {F₁ : Matrix n m ℝ}
    {S P : Matrix d d ℝ} {σ : d → ℝ} (hE₀ : E₀ᵀ * E₀ = 1) (hF₀ : F₀ᵀ * F₀ = 1)
    (hF : F₀ * F₀ᵀ + F₁ * F₁ᵀ = 1) (hS : Sᵀ * S = 1) (hP : Pᵀ * P = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hSVD : E₀ᵀ * F₀ = S * diagonal σ * Pᵀ) :
    let Qtilde := P * Sᵀ
    Qtildeᵀ * Qtilde = 1 ∧
      (∀ Q : Matrix d d ℝ, Qᵀ * Q = 1 → ‖F₀ * Qtilde - E₀‖ ≤ ‖F₀ * Q - E₀‖) ∧
      ‖F₀ * Qtilde - E₀‖ ≤ Real.sqrt 2 * ‖F₁ᵀ * E₀‖ := by
  intro Qtilde
  have hQt : Qtildeᵀ * Qtilde = 1 := by
    simp only [Qtilde, transpose_mul, transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Pᵀ P, hP, Matrix.one_mul, _root_.mul_eq_one_comm.mp hS]
  exact ⟨hQt, procrustes_bound_of_mem_traceMaximizerSet hE₀ hF₀ hF hQt
    (Matrix.mul_transpose_mem_traceMaximizerSet_of_svd hS hP hσ hSVD)⟩

end DavisKahanAndProcrustes
end Papers.arxiv_2508_00893
end
