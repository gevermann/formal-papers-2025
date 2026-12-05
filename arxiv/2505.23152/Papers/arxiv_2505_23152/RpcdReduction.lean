module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghwa Kim, Jaewook Lee, Chulhee Yun,
   "Provable Benefit of Random Permutations over Uniform Sampling in Stochastic Coordinate
   Descent", arXiv:2505.23152, https://arxiv.org/abs/2505.23152. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_23152.Operators
public import PaperLib.LinearAlgebra.Matrix.JointSpectralRadius

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sort

/-!
# RPCD Structural Reduction and Block-Diagonal Asymptotic Rate Bound

Formalizes Appendix B.2 (`secb.tex:120-505`) of `arXiv:2505.23152`: expected permutation
conjugation (`lem:expectedperm`), explicit $\Gamma^{-1}$ and $C = I - \Gamma^{-1} A$ (`eq:cij`),
the $2 \times 2$ matrix $M_A^{\mathrm{RPCD}}$ on $\mathrm{span}\{I, \mathbf{1}\mathbf{1}^\top\}$,
entrywise nonnegativity (`lem:taunonnegative`), Gelfand's formula (`lem:gelfand`), block-diagonal
reduction (`lem:rpcdperm`), and asymptotic convergence rate existence with the
$\|M_{A_k}^{\mathrm{RPCD}}\|_\infty$ upper bound. All results are proved under standard Lean axioms.

## Formalization Notes

None.
-/

open Filter
open scoped Matrix BigOperators Topology Matrix.Norms.Operator

namespace Papers.arxiv_2505_23152

public section

/-! ### Private summation helpers -/

private lemma sum_range_geom_diff (σ : ℝ) (d : ℕ) :
    ∑ r ∈ Finset.range d, (1 - σ) * σ ^ r = 1 - σ ^ d := by
  have h : ∀ r : ℕ, (1 - σ) * σ ^ r = σ ^ r - σ ^ (r + 1) := fun r ↦ by rw [pow_succ]; ring
  simp_rw [h]; simpa [pow_zero] using Finset.sum_range_sub' (fun r ↦ σ ^ r) d

private lemma sum_fin_Ico {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) (g : ℕ → ℝ) :
    ∑ k : Fin n, (if a ≤ (k : ℕ) ∧ (k : ℕ) < b then g ((k : ℕ) - a) else 0) =
      ∑ r ∈ Finset.range (b - a), g r := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun k _ ↦ (k : ℕ) - a)
    (fun k hk ↦ Finset.mem_range.mpr (by simp only [Finset.mem_filter] at hk; omega))
    (fun k₁ hk₁ k₂ hk₂ heq ↦ Fin.ext (by simp only [Finset.mem_filter] at hk₁ hk₂; omega))
    (fun r hr ↦ ⟨⟨a + r, by rw [Finset.mem_range] at hr; omega⟩, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [Finset.mem_range] at hr; omega,
      by simp⟩) (fun _ _ ↦ rfl)

private lemma sum_fin_of_lt {n k : ℕ} (hkn : k ≤ n) (f : Fin n → ℝ)
    (hf : ∀ r : Fin n, k ≤ (r : ℕ) → f r = 0) :
    ∑ r : Fin n, f r = ∑ r : Fin k, f (Fin.castLE hkn r) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun r : Fin n ↦ (r : ℕ) < k))
    (fun r _ hr ↦ hf r (not_lt.mp (by simpa using hr)))]
  refine Finset.sum_bij (fun r hr ↦ ⟨r, (Finset.mem_filter.mp hr).2⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h))
    (fun r _ ↦ ⟨Fin.castLE hkn r, by simp [r.isLt], Fin.ext rfl⟩) (fun _ _ ↦ rfl)

private lemma sum_erase_eq_sub_trace {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Q i j = (∑ i, ∑ j, Q i j) - Q.trace := by
  rw [Matrix.trace, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  linarith [Finset.add_sum_erase Finset.univ (fun j ↦ Q i j) (Finset.mem_univ i),
    Matrix.diag_apply Q i]

/-! ### 1. Expected permutation conjugation (`lem:expectedperm`) -/

/-- Expected conjugation of a matrix by a uniformly random permutation matrix (Lee–Wright 2019,
`lem:expectedperm`). -/
theorem expected_perm_conj (n : ℕ) (hn : 2 ≤ n) (Q : Matrix (Fin n) (Fin n) ℝ) :
    ((Nat.factorial n : ℝ))⁻¹ •
      ∑ p : Equiv.Perm (Fin n), rpcdPermMatrix p * Q * (rpcdPermMatrix p)ᵀ =
    ((Q.trace / (n : ℝ) - ((∑ i, ∑ j, Q i j) - Q.trace) / ((n : ℝ) * ((n : ℝ) - 1)))) •
      (1 : Matrix (Fin n) (Fin n) ℝ) +
    (((∑ i, ∑ j, Q i j) - Q.trace) / ((n : ℝ) * ((n : ℝ) - 1))) • onesMat n := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hfac : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  let e0 : Fin n := ⟨0, by omega⟩; let e1 : Fin n := ⟨1, by omega⟩
  let S := ∑ p : Equiv.Perm (Fin n), rpcdPermMatrix p * Q * (rpcdPermMatrix p)ᵀ
  have hS : ∀ r c : Fin n, S r c = ∑ p : Equiv.Perm (Fin n), Q (p r) (p c) := fun r c ↦ by
    simp only [S, Matrix.sum_apply, rpcdPermMatrix_mul_mul_transpose]
    exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n))) (fun p ↦ Q (p r) (p c))
  have hS_inv : ∀ (σ : Equiv.Perm (Fin n)) (r c : Fin n), S (σ r) (σ c) = S r c := fun σ r c ↦ by
    rw [hS, hS]; simpa [Equiv.Perm.mul_apply] using
      Equiv.sum_comp (Equiv.mulRight σ) (fun p ↦ Q (p r) (p c))
  have hdiag : ∀ r : Fin n, S r r = S e0 e0 := fun r ↦ by simpa using hS_inv (Equiv.swap e0 r) e0 e0
  have hoff : ∀ r c : Fin n, r ≠ c → S r c = S e0 e1 := fun r c hrc ↦ by
    let σ₁ := Equiv.swap e0 r; let σ := Equiv.swap (σ₁ e1) c * σ₁
    have hσ₁ : σ₁ e1 ≠ r := fun h ↦ by
      have h' : e1 = e0 := σ₁.injective (h.trans (Equiv.swap_apply_left e0 r).symm)
      simp [e0, e1] at h'
    have h0 : σ e0 = r := by
      simp only [σ, Equiv.Perm.mul_apply, σ₁, Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne hσ₁.symm hrc
    rw [← h0, ← show σ e1 = c by simp [σ], hS_inv]
  have htr : (n : ℝ) * S e0 e0 = (Nat.factorial n : ℝ) * Q.trace := by
    rw [← show ∑ r : Fin n, S r r = (n : ℝ) * S e0 e0 by
      rw [Finset.sum_congr rfl fun r _ ↦ hdiag r]; simp]
    simp_rw [hS]; rw [Finset.sum_comm]
    simp_rw [show ∀ p : Equiv.Perm (Fin n), ∑ r : Fin n, Q (p r) (p r) = Q.trace from
      fun p ↦ by simpa [Matrix.trace] using Equiv.sum_comp p (fun r ↦ Q r r)]
    simp [Fintype.card_perm]
  have htot : (n : ℝ) * S e0 e0 + (n : ℝ) * ((n : ℝ) - 1) * S e0 e1 =
      (Nat.factorial n : ℝ) * ∑ i, ∑ j, Q i j := by
    have hsum1 : ∑ i, ∑ j, S i j = (n : ℝ) * S e0 e0 + (n : ℝ) * ((n : ℝ) - 1) * S e0 e1 := by
      have hsplit := sum_erase_eq_sub_trace S
      have htrS : S.trace = (n : ℝ) * S e0 e0 := by
        rw [Matrix.trace]; simp_rw [Matrix.diag_apply, hdiag]; simp
      have her : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, S i j =
          (n : ℝ) * ((n : ℝ) - 1) * S e0 e1 := by
        rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦
          hoff i j (Finset.mem_erase.mp hj).1.symm]
        simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
      linarith
    rw [← hsum1]; simp_rw [hS]
    calc ∑ i : Fin n, ∑ j : Fin n, ∑ p : Equiv.Perm (Fin n), Q (p i) (p j)
        = ∑ p : Equiv.Perm (Fin n), ∑ i : Fin n, ∑ j : Fin n, Q (p i) (p j) := by
          rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
      _ = ∑ _p : Equiv.Perm (Fin n), ∑ i : Fin n, ∑ j : Fin n, Q i j :=
          Finset.sum_congr rfl fun p _ ↦ by
            rw [Equiv.sum_comp p (fun i ↦ ∑ j : Fin n, Q i (p j))]
            exact Finset.sum_congr rfl fun i _ ↦ Equiv.sum_comp p (fun j ↦ Q i j)
      _ = (Nat.factorial n : ℝ) * ∑ i : Fin n, ∑ j : Fin n, Q i j := by simp [Fintype.card_perm]
  ext r c; change ((Nat.factorial n : ℝ))⁻¹ * S r c = _
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, onesMat_apply, smul_eq_mul,
    mul_one]
  by_cases hrc : r = c
  · subst hrc; rw [hdiag r]; simp only [↓reduceIte, mul_one, sub_add_cancel]
    field_simp [hfac, hn0]; linarith
  · rw [hoff r c hrc]; simp only [hrc, ↓reduceIte, mul_zero, zero_add]
    field_simp [hfac, hn0, hn1]; linarith

/-! ### 2. Explicit $\Gamma^{-1}$, matrix $C = I - \Gamma^{-1} A$, and row/column sums -/

/-- Explicit inverse $\Gamma^{-1}$ of
$\mathrm{tril}(\sigma I_n + (1-\sigma)\mathbf{1}\mathbf{1}^\top)$ (`secb.tex:178-185`). -/
def piGammaInv (n : ℕ) (σ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun (i j : Fin n) ↦
    if (i : ℕ) < (j : ℕ) then 0 else if i = j then 1
    else -(1 - σ) * σ ^ ((i : ℕ) - (j : ℕ) - 1)

theorem piGammaInv_def (n : ℕ) (σ : ℝ) :
    piGammaInv n σ = Matrix.of fun (i j : Fin n) ↦
      if (i : ℕ) < (j : ℕ) then 0 else if i = j then 1
      else -(1 - σ) * σ ^ ((i : ℕ) - (j : ℕ) - 1) := by rfl

@[simp]
theorem piGammaInv_apply (n : ℕ) (σ : ℝ) (i j : Fin n) :
    piGammaInv n σ i j = if (i : ℕ) < (j : ℕ) then 0 else if i = j then 1
      else -(1 - σ) * σ ^ ((i : ℕ) - (j : ℕ) - 1) := by rfl

private lemma tril_piMatrix_geom_sum {n : ℕ} (σ : ℝ) (i : Fin n) (a : ℕ) :
    ∑ k : Fin n, tril (piMatrix n σ) i k *
      (if a ≤ (k : ℕ) then (1 - σ) * σ ^ ((k : ℕ) - a) else 0) =
      if a ≤ (i : ℕ) then 1 - σ else 0 := by
  by_cases hai : a ≤ (i : ℕ)
  · simp only [hai, ↓reduceIte]
    have hterm : ∀ k : Fin n,
        tril (piMatrix n σ) i k * (if a ≤ (k : ℕ) then (1 - σ) * σ ^ ((k : ℕ) - a) else 0) =
          (if k = i then (1 - σ) * σ ^ ((i : ℕ) - a) else 0) +
          (if a ≤ (k : ℕ) ∧ (k : ℕ) < (i : ℕ) then
            (1 - σ) * ((1 - σ) * σ ^ ((k : ℕ) - a)) else 0) := fun k ↦ by
      by_cases hki : k = i
      · subst hki; simp [hai]
      · by_cases hmid : a ≤ (k : ℕ) ∧ (k : ℕ) < (i : ℕ)
        · simp only [tril_apply, Fin.le_def.mpr (le_of_lt hmid.2), ↓reduceIte, piMatrix_apply,
            Ne.symm hki, hmid.1, hki, hmid, and_self, zero_add]
        · have h0 : tril (piMatrix n σ) i k *
              (if a ≤ (k : ℕ) then (1 - σ) * σ ^ ((k : ℕ) - a) else 0) = 0 := by
            by_cases hle : k ≤ i
            · have hna : ¬ (a ≤ (k : ℕ)) := fun h ↦
                hmid ⟨h, Fin.lt_def.mp (lt_of_le_of_ne hle hki)⟩
              simp [hna]
            · simp [hle]
          rw [h0]; simp only [hki, hmid, ↓reduceIte, add_zero]
    simp_rw [hterm, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [sum_fin_Ico hai (le_of_lt i.isLt) (fun r ↦ (1 - σ) * ((1 - σ) * σ ^ r)),
      ← Finset.mul_sum, sum_range_geom_diff]; ring
  · simp only [hai, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hle : k ≤ i
    · simp [show ¬ (a ≤ (k : ℕ)) by have := Fin.le_def.mp hle; omega]
    · simp [hle]

theorem tril_piMatrix_mul_piGammaInv (n : ℕ) (σ : ℝ) :
    tril (piMatrix n σ) * piGammaInv n σ = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ k : Fin n, tril (piMatrix n σ) i k * piGammaInv n σ k j =
      (if k = j then tril (piMatrix n σ) i j else 0) - tril (piMatrix n σ) i k *
        (if (j : ℕ) + 1 ≤ (k : ℕ) then (1 - σ) * σ ^ ((k : ℕ) - ((j : ℕ) + 1)) else 0) := fun k ↦ by
    by_cases hkj : k = j
    · subst hkj; simp
    · by_cases hgt : (j : ℕ) + 1 ≤ (k : ℕ)
      · simp only [piGammaInv_apply, show ¬ ((k : ℕ) < (j : ℕ)) by omega, ↓reduceIte, hkj, hgt,
          show (k : ℕ) - (j : ℕ) - 1 = (k : ℕ) - ((j : ℕ) + 1) by omega, zero_sub]; ring
      · simp [hkj, hgt, show (k : ℕ) < (j : ℕ) by
          have : (k : ℕ) ≠ (j : ℕ) := fun h ↦ hkj (Fin.ext h); omega]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, tril_piMatrix_geom_sum σ i ((j : ℕ) + 1)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, tril_apply, piMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hji : j ≤ i
    · simp [hij, hji, show (j : ℕ) + 1 ≤ (i : ℕ) by
        have := Fin.le_def.mp hji; have : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h); omega]
    · simp [hij, hji, show ¬ ((j : ℕ) + 1 ≤ (i : ℕ)) by
        have := Fin.lt_def.mp (not_le.mp hji); omega]

theorem tril_piMatrix_inv_eq (n : ℕ) (σ : ℝ) : (tril (piMatrix n σ))⁻¹ = piGammaInv n σ :=
  Matrix.inv_eq_right_inv (tril_piMatrix_mul_piGammaInv n σ)

theorem piGammaInv_mul_tril_piMatrix (n : ℕ) (σ : ℝ) :
    piGammaInv n σ * tril (piMatrix n σ) = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp (tril_piMatrix_mul_piGammaInv n σ)

/-- The canonical RPCD epoch factor $C = I - \Gamma^{-1} A$ (`secb.tex:127, 189-195`). -/
def piCMatrix (n : ℕ) (σ : ℝ) : Matrix (Fin n) (Fin n) ℝ := 1 - piGammaInv n σ * piMatrix n σ

theorem piCMatrix_def (n : ℕ) (σ : ℝ) : piCMatrix n σ = 1 - piGammaInv n σ * piMatrix n σ := by rfl

private lemma piCMatrix_apply_decomp (n : ℕ) (σ : ℝ) (i j : Fin n) :
    piCMatrix n σ i j =
      (if j ≤ i then (1 - σ) * σ ^ ((i : ℕ) - (j : ℕ)) else 0) - (1 - σ) * σ ^ (i : ℕ) := by
  let C : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun (r c : Fin n) ↦
    (if c ≤ r then (1 - σ) * σ ^ ((r : ℕ) - (c : ℕ)) else 0) - (1 - σ) * σ ^ (r : ℕ)
  have hGC : tril (piMatrix n σ) * C = tril (piMatrix n σ) - piMatrix n σ := by
    ext r c; rw [Matrix.mul_apply, Matrix.sub_apply, tril_apply, piMatrix_apply]
    simp only [C, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ k : Fin n, tril (piMatrix n σ) r k *
        (if c ≤ k then (1 - σ) * σ ^ ((k : ℕ) - (c : ℕ)) else 0) = if c ≤ r then 1 - σ else 0 := by
      simpa only [Fin.le_def] using tril_piMatrix_geom_sum σ r (c : ℕ)
    have h2 : ∑ k : Fin n, tril (piMatrix n σ) r k * ((1 - σ) * σ ^ (k : ℕ)) = 1 - σ := by
      simpa using tril_piMatrix_geom_sum σ r 0
    rw [h1, h2]
    by_cases hcr : c ≤ r
    · simp [hcr]
    · simp [hcr, show r ≠ c from fun h ↦ hcr (h ▸ le_rfl)]
  have hC : piCMatrix n σ = C := by
    calc piCMatrix n σ = piGammaInv n σ * (tril (piMatrix n σ) - piMatrix n σ) := by
          rw [piCMatrix_def, Matrix.mul_sub, piGammaInv_mul_tril_piMatrix]
      _ = (piGammaInv n σ * tril (piMatrix n σ)) * C := by rw [← hGC, Matrix.mul_assoc]
      _ = C := by rw [piGammaInv_mul_tril_piMatrix, Matrix.one_mul]
  rw [hC]; rfl

/-- Explicit entry formula (`eq:cij`, `secb.tex:189-195`) for $C = I - \Gamma^{-1} A$. -/
theorem piCMatrix_apply (n : ℕ) (σ : ℝ) (i j : Fin n) :
    piCMatrix n σ i j =
      if (i : ℕ) < (j : ℕ) then -(1 - σ) * σ ^ (i : ℕ)
      else (1 - σ) * (σ ^ ((i : ℕ) - (j : ℕ)) - σ ^ (i : ℕ)) := by
  rw [piCMatrix_apply_decomp]
  by_cases hij : i < j
  · simp only [Fin.lt_def.mp hij, ↓reduceIte, not_le.mpr hij, zero_sub]; ring
  · simp only [show ¬ ((i : ℕ) < (j : ℕ)) from fun h ↦ hij (Fin.lt_def.mpr h), ↓reduceIte,
      not_lt.mp hij]; ring

private lemma piCMatrix_of_lt {n : ℕ} (σ : ℝ) {i j : Fin n} (h : (i : ℕ) < (j : ℕ)) :
    piCMatrix n σ i j = -(1 - σ) * σ ^ (i : ℕ) := by simp only [piCMatrix_apply, h, ↓reduceIte]

private lemma piCMatrix_of_le {n : ℕ} (σ : ℝ) {i j : Fin n} (h : (j : ℕ) ≤ (i : ℕ)) :
    piCMatrix n σ i j = (1 - σ) * (σ ^ ((i : ℕ) - (j : ℕ)) - σ ^ (i : ℕ)) := by
  simp only [piCMatrix_apply, not_lt.mpr h, ↓reduceIte]

theorem rpcdPermMatrix_conj_piMatrix (n : ℕ) (σ : ℝ) (p : Equiv.Perm (Fin n)) :
    (rpcdPermMatrix p)ᵀ * piMatrix n σ * rpcdPermMatrix p = piMatrix n σ := by
  ext i j; rw [rpcdPermMatrix_transpose_mul_mul, piMatrix_apply, piMatrix_apply]
  simp [p.injective.eq_iff]

theorem rpcdEpochMatrix_piMatrix (n : ℕ) (σ : ℝ) (p : Equiv.Perm (Fin n)) :
    rpcdEpochMatrix (piMatrix n σ) p = rpcdPermMatrix p * piCMatrix n σ * (rpcdPermMatrix p)ᵀ := by
  rw [rpcdEpochMatrix_def, gammaMatrix_def, rpcdPermMatrix_conj_piMatrix, tril_piMatrix_inv_eq,
    piCMatrix_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, rpcdPermMatrix_mul_transpose]
  congr 1
  have hA : piMatrix n σ * (rpcdPermMatrix p)ᵀ = (rpcdPermMatrix p)ᵀ * piMatrix n σ := by
    conv_lhs => rw [← rpcdPermMatrix_conj_piMatrix n σ p]
    rw [Matrix.mul_assoc ((rpcdPermMatrix p)ᵀ * piMatrix n σ), rpcdPermMatrix_mul_transpose,
      Matrix.mul_one]
  calc rpcdPermMatrix p * piGammaInv n σ * (rpcdPermMatrix p)ᵀ * piMatrix n σ
      = rpcdPermMatrix p * piGammaInv n σ * ((rpcdPermMatrix p)ᵀ * piMatrix n σ) := by
        simp only [Matrix.mul_assoc]
    _ = rpcdPermMatrix p * (piGammaInv n σ * piMatrix n σ) * (rpcdPermMatrix p)ᵀ := by
        rw [← hA]; simp only [Matrix.mul_assoc]

/-- The largest eigenvalue $L = n - (n - 1)\sigma$ (`secb.tex:197`). -/
def piL (n : ℕ) (σ : ℝ) : ℝ := (n : ℝ) - ((n : ℝ) - 1) * σ

theorem piL_def (n : ℕ) (σ : ℝ) : piL n σ = (n : ℝ) - ((n : ℝ) - 1) * σ := by rfl

/-- Exact coordinate formula for $v = C \mathbf{1}$ (`secb.tex:199-206`). -/
theorem piCMatrix_mulVec_ones (n : ℕ) (σ : ℝ) (i : Fin n) :
    (piCMatrix n σ *ᵥ fun _ ↦ 1) i = 1 - piL n σ * σ ^ (i : ℕ) := by
  simp only [Matrix.mulVec, dotProduct, mul_one, piCMatrix_apply_decomp, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 : ∑ j : Fin n, (if j ≤ i then (1 - σ) * σ ^ ((i : ℕ) - (j : ℕ)) else 0) =
      1 - σ ^ ((i : ℕ) + 1) := by
    simp_rw [show ∀ j : Fin n, (if j ≤ i then (1 - σ) * σ ^ ((i : ℕ) - (j : ℕ)) else 0) =
        if 0 ≤ (j : ℕ) ∧ (j : ℕ) < (i : ℕ) + 1 then (1 - σ) * σ ^ ((i : ℕ) - ((j : ℕ) - 0))
        else 0 from fun j ↦ by
      have : j ≤ i ↔ 0 ≤ (j : ℕ) ∧ (j : ℕ) < (i : ℕ) + 1 := by rw [Fin.le_def]; omega
      simp only [this, Nat.sub_zero]]
    rw [sum_fin_Ico (Nat.zero_le _) i.isLt (fun r ↦ (1 - σ) * σ ^ ((i : ℕ) - r)), Nat.sub_zero,
      ← sum_range_geom_diff σ ((i : ℕ) + 1), ← Finset.sum_range_reflect]
    exact Finset.sum_congr rfl fun r hr ↦ by rw [Finset.mem_range] at hr; congr 2; omega
  rw [h1, piL_def, pow_succ]; ring

/-- Exact coordinate formula for $w = C^\top \mathbf{1}$ (`secb.tex:207-214`). -/
theorem piCMatrix_transpose_mulVec_ones (n : ℕ) (σ : ℝ) (i : Fin n) :
    ((piCMatrix n σ)ᵀ *ᵥ fun _ ↦ 1) i = σ ^ n - σ ^ (n - (i : ℕ)) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one, piCMatrix_apply_decomp,
    Finset.sum_sub_distrib]
  have h1 : ∑ r : Fin n, (if i ≤ r then (1 - σ) * σ ^ ((r : ℕ) - (i : ℕ)) else 0) =
      1 - σ ^ (n - (i : ℕ)) := by
    simp_rw [show ∀ r : Fin n, (if i ≤ r then (1 - σ) * σ ^ ((r : ℕ) - (i : ℕ)) else 0) =
        if (i : ℕ) ≤ (r : ℕ) ∧ (r : ℕ) < n then (1 - σ) * σ ^ ((r : ℕ) - (i : ℕ)) else 0 from
      fun r ↦ by simp only [show i ≤ r ↔ (i : ℕ) ≤ (r : ℕ) ∧ (r : ℕ) < n by
        rw [Fin.le_def]; exact ⟨fun h ↦ ⟨h, r.isLt⟩, fun h ↦ h.1⟩]]
    rw [sum_fin_Ico (le_of_lt i.isLt) le_rfl (fun k ↦ (1 - σ) * σ ^ k), sum_range_geom_diff]
  have h2 : ∑ r : Fin n, (1 - σ) * σ ^ (r : ℕ) = 1 - σ ^ n := by
    rw [← sum_range_geom_diff σ n]; exact Fin.sum_univ_eq_sum_range (fun k ↦ (1 - σ) * σ ^ k) n
  rw [h1, h2]; ring

/-! ### 3. Quantities $\alpha, \beta, \gamma, \delta$ and $M_A^{\mathrm{RPCD}}$ -/

/-- $\alpha = \mathbf{1}^\top C^\top C \mathbf{1}$ (`secb.tex:167`). -/
def rpcdAlpha (n : ℕ) (σ : ℝ) : ℝ :=
  (fun _ ↦ (1 : ℝ)) ⬝ᵥ (((piCMatrix n σ)ᵀ * piCMatrix n σ) *ᵥ fun _ ↦ 1)

theorem rpcdAlpha_def (n : ℕ) (σ : ℝ) :
    rpcdAlpha n σ =
      (fun _ ↦ (1 : ℝ)) ⬝ᵥ (((piCMatrix n σ)ᵀ * piCMatrix n σ) *ᵥ fun _ ↦ 1) := by rfl

/-- $\beta = \mathrm{tr}(C^\top C)$ (`secb.tex:167`). -/
def rpcdBeta (n : ℕ) (σ : ℝ) : ℝ := ((piCMatrix n σ)ᵀ * piCMatrix n σ).trace

theorem rpcdBeta_def (n : ℕ) (σ : ℝ) :
    rpcdBeta n σ = ((piCMatrix n σ)ᵀ * piCMatrix n σ).trace := by rfl

/-- $\gamma = (\mathbf{1}^\top C \mathbf{1})^2$ (`secb.tex:167`). -/
def rpcdGamma (n : ℕ) (σ : ℝ) : ℝ := (∑ i : Fin n, (piCMatrix n σ *ᵥ fun _ ↦ 1) i) ^ 2

theorem rpcdGamma_def (n : ℕ) (σ : ℝ) :
    rpcdGamma n σ = (∑ i : Fin n, (piCMatrix n σ *ᵥ fun _ ↦ 1) i) ^ 2 := by rfl

/-- $\delta = \mathrm{tr}(C^\top \mathbf{1}\mathbf{1}^\top C)$ (`secb.tex:167`). -/
def rpcdDelta (n : ℕ) (σ : ℝ) : ℝ := ((piCMatrix n σ)ᵀ * onesMat n * piCMatrix n σ).trace

theorem rpcdDelta_def (n : ℕ) (σ : ℝ) :
    rpcdDelta n σ = ((piCMatrix n σ)ᵀ * onesMat n * piCMatrix n σ).trace := by rfl

theorem rpcdAlpha_eq_sum (n : ℕ) (σ : ℝ) :
    rpcdAlpha n σ = ∑ i : Fin n, (1 - piL n σ * σ ^ (i : ℕ)) ^ 2 := by
  rw [rpcdAlpha_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [dotProduct, piCMatrix_mulVec_ones, sq]

theorem rpcdBeta_eq_sum (n : ℕ) (σ : ℝ) :
    rpcdBeta n σ = ∑ i : Fin n, ∑ j : Fin n, (piCMatrix n σ i j) ^ 2 := by
  rw [rpcdBeta_def, Matrix.trace, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

theorem rpcdGamma_eq_sum (n : ℕ) (σ : ℝ) :
    rpcdGamma n σ = (∑ i : Fin n, (1 - piL n σ * σ ^ (i : ℕ))) ^ 2 := by
  simp only [rpcdGamma_def, piCMatrix_mulVec_ones]

private lemma rpcdDelta_eq_sum_col (n : ℕ) (σ : ℝ) :
    rpcdDelta n σ = ∑ j : Fin n, (((piCMatrix n σ)ᵀ *ᵥ fun _ ↦ 1) j) ^ 2 := by
  rw [rpcdDelta_def, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, onesMat_apply, mul_one,
    Matrix.mulVec, dotProduct, sq]
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem rpcdDelta_eq_sum (n : ℕ) (σ : ℝ) :
    rpcdDelta n σ = ∑ i : Fin n, (σ ^ n - σ ^ ((i : ℕ) + 1)) ^ 2 := by
  rw [rpcdDelta_eq_sum_col]; simp_rw [piCMatrix_transpose_mulVec_ones]
  rw [← Equiv.sum_comp Fin.revPerm]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [show n - (Fin.revPerm i : ℕ) = (i : ℕ) + 1 by
      simp only [Fin.revPerm_apply, Fin.val_rev]; omega]

/-- The $2 \times 2$ matrix representation $M_A^{\mathrm{RPCD}}$ of $\mathcal{M}_A^{\mathrm{RPCD}}$
on $\mathrm{span}\{I, \mathbf{1}\mathbf{1}^\top\}$ (`secb.tex:151-174`). -/
noncomputable def rpcdMat2x2 (n : ℕ) (σ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![((n : ℝ) * rpcdBeta n σ - rpcdAlpha n σ) / ((n : ℝ) * ((n : ℝ) - 1)),
      ((n : ℝ) * rpcdDelta n σ - rpcdGamma n σ) / ((n : ℝ) * ((n : ℝ) - 1))],
    ![(rpcdAlpha n σ - rpcdBeta n σ) / ((n : ℝ) * ((n : ℝ) - 1)),
      (rpcdGamma n σ - rpcdDelta n σ) / ((n : ℝ) * ((n : ℝ) - 1))]]

theorem rpcdMat2x2_def (n : ℕ) (σ : ℝ) :
    rpcdMat2x2 n σ =
      ![![((n : ℝ) * rpcdBeta n σ - rpcdAlpha n σ) / ((n : ℝ) * ((n : ℝ) - 1)),
          ((n : ℝ) * rpcdDelta n σ - rpcdGamma n σ) / ((n : ℝ) * ((n : ℝ) - 1))],
        ![(rpcdAlpha n σ - rpcdBeta n σ) / ((n : ℝ) * ((n : ℝ) - 1)),
          (rpcdGamma n σ - rpcdDelta n σ) / ((n : ℝ) * ((n : ℝ) - 1))]] := by rfl

theorem rpcdMat2x2_row0_sum (n : ℕ) (σ : ℝ) :
    rpcdMat2x2 n σ 0 0 + rpcdMat2x2 n σ 0 1 =
      ((n : ℝ) * (rpcdBeta n σ + rpcdDelta n σ) - (rpcdAlpha n σ + rpcdGamma n σ)) /
        ((n : ℝ) * ((n : ℝ) - 1)) := by
  simp only [rpcdMat2x2_def, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

theorem rpcdMat2x2_row1_sum (n : ℕ) (σ : ℝ) :
    rpcdMat2x2 n σ 1 0 + rpcdMat2x2 n σ 1 1 =
      ((rpcdAlpha n σ + rpcdGamma n σ) - (rpcdBeta n σ + rpcdDelta n σ)) /
        ((n : ℝ) * ((n : ℝ) - 1)) := by
  simp only [rpcdMat2x2_def, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma rpcdOp_piMatrix_of_perm_inv {n : ℕ} (hn : 2 ≤ n) (σ : ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ)
    (hX : ∀ p : Equiv.Perm (Fin n), (rpcdPermMatrix p)ᵀ * X * rpcdPermMatrix p = X) :
    let Q := (piCMatrix n σ)ᵀ * X * piCMatrix n σ
    rpcdOp (piMatrix n σ) X =
      (((n : ℝ) * Q.trace - ∑ i, ∑ j, Q i j) / ((n : ℝ) * ((n : ℝ) - 1))) •
        (1 : Matrix (Fin n) (Fin n) ℝ) +
      (((∑ i, ∑ j, Q i j) - Q.trace) / ((n : ℝ) * ((n : ℝ) - 1))) • onesMat n := by
  intro Q
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  rw [rpcdOp_apply]
  have hterm : ∀ p : Equiv.Perm (Fin n),
      (rpcdEpochMatrix (piMatrix n σ) p)ᵀ * X * rpcdEpochMatrix (piMatrix n σ) p =
        rpcdPermMatrix p * Q * (rpcdPermMatrix p)ᵀ := fun p ↦ by
    rw [rpcdEpochMatrix_piMatrix, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    calc rpcdPermMatrix p * ((piCMatrix n σ)ᵀ * (rpcdPermMatrix p)ᵀ) * X *
          (rpcdPermMatrix p * piCMatrix n σ * (rpcdPermMatrix p)ᵀ)
        = rpcdPermMatrix p * (piCMatrix n σ)ᵀ *
            ((rpcdPermMatrix p)ᵀ * X * rpcdPermMatrix p) *
            piCMatrix n σ * (rpcdPermMatrix p)ᵀ := by simp only [Matrix.mul_assoc]
      _ = rpcdPermMatrix p * Q * (rpcdPermMatrix p)ᵀ := by rw [hX]; simp only [Q, Matrix.mul_assoc]
  simp_rw [hterm]; rw [expected_perm_conj n hn Q]; congr 2; field_simp [hn0, hn1]; ring

theorem rpcdOp_piMatrix_one {n : ℕ} (hn : 2 ≤ n) (σ : ℝ) :
    rpcdOp (piMatrix n σ) 1 =
      rpcdMat2x2 n σ 0 0 • (1 : Matrix (Fin n) (Fin n) ℝ) + rpcdMat2x2 n σ 1 0 • onesMat n := by
  have h := rpcdOp_piMatrix_of_perm_inv hn σ 1 fun p ↦ by
    rw [Matrix.mul_one, rpcdPermMatrix_transpose_mul]
  have hsum : ∑ i : Fin n, ∑ j : Fin n, ((piCMatrix n σ)ᵀ * piCMatrix n σ) i j = rpcdAlpha n σ := by
    rw [rpcdAlpha_def]; simp [dotProduct, Matrix.mulVec]
  simpa only [Matrix.mul_one, hsum, ← rpcdBeta_def, rpcdMat2x2_def, Matrix.cons_val_zero,
    Matrix.cons_val_one] using h

theorem rpcdOp_piMatrix_onesMat {n : ℕ} (hn : 2 ≤ n) (σ : ℝ) :
    rpcdOp (piMatrix n σ) (onesMat n) =
      rpcdMat2x2 n σ 0 1 • (1 : Matrix (Fin n) (Fin n) ℝ) + rpcdMat2x2 n σ 1 1 • onesMat n := by
  have h := rpcdOp_piMatrix_of_perm_inv hn σ (onesMat n) fun p ↦ by
    ext i j; rw [rpcdPermMatrix_transpose_mul_mul, onesMat_apply, onesMat_apply]
  have hsum : ∑ i, ∑ j, ((piCMatrix n σ)ᵀ * onesMat n * piCMatrix n σ) i j = rpcdGamma n σ := by
    have hdot : ∑ i, ∑ j, ((piCMatrix n σ)ᵀ * onesMat n * piCMatrix n σ) i j =
        (fun _ ↦ (1 : ℝ)) ⬝ᵥ (((piCMatrix n σ)ᵀ * onesMat n * piCMatrix n σ) *ᵥ fun _ ↦ 1) := by
      simp [dotProduct, Matrix.mulVec]
    rw [hdot, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec, rpcdGamma_def, sq]
    simp only [dotProduct, Matrix.mulVec, onesMat_apply, one_mul, ← Finset.sum_mul]
  simpa only [hsum, ← rpcdDelta_def, rpcdMat2x2_def, Matrix.cons_val_zero,
    Matrix.cons_val_one] using h

/-- Action of $\mathcal{M}_A^{\mathrm{RPCD}}$ on $\mathrm{span}\{I, \mathbf{1}\mathbf{1}^\top\}$
(`secb.tex:150-166`). -/
theorem rpcdOp_piMatrix_span {n : ℕ} (hn : 2 ≤ n) (σ a b : ℝ) :
    rpcdOp (piMatrix n σ) (a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • onesMat n) =
      (rpcdMat2x2 n σ *ᵥ ![a, b]) 0 • (1 : Matrix (Fin n) (Fin n) ℝ) +
      (rpcdMat2x2 n σ *ᵥ ![a, b]) 1 • onesMat n := by
  rw [map_add, map_smul, map_smul, rpcdOp_piMatrix_one hn, rpcdOp_piMatrix_onesMat hn]
  simp only [smul_add, smul_smul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, add_smul]
  rw [mul_comm a (rpcdMat2x2 n σ 0 0), mul_comm b (rpcdMat2x2 n σ 0 1),
    mul_comm a (rpcdMat2x2 n σ 1 0), mul_comm b (rpcdMat2x2 n σ 1 1)]; abel

/-- Iterated action $(\mathcal{M}_A^{\mathrm{RPCD}})^K(I)$ via powers of $M_A^{\mathrm{RPCD}}$
(`secb.tex:345-355`). -/
theorem rpcdOp_piMatrix_pow_one {n : ℕ} (hn : 2 ≤ n) (σ : ℝ) (K : ℕ) :
    (rpcdOp (piMatrix n σ) ^ K) (1 : Matrix (Fin n) (Fin n) ℝ) =
      (rpcdMat2x2 n σ ^ K *ᵥ ![1, 0]) 0 • (1 : Matrix (Fin n) (Fin n) ℝ) +
      (rpcdMat2x2 n σ ^ K *ᵥ ![1, 0]) 1 • onesMat n := by
  induction K with
  | zero =>
    rw [pow_apply_eq_iterate, Function.iterate_zero, id_eq, pow_zero, Matrix.one_mulVec]; simp
  | succ K ih =>
    rw [pow_apply_eq_iterate, Function.iterate_succ_apply', ← pow_apply_eq_iterate, ih,
      rpcdOp_piMatrix_span hn,
      show ![((rpcdMat2x2 n σ ^ K *ᵥ ![1, 0]) 0), ((rpcdMat2x2 n σ ^ K *ᵥ ![1, 0]) 1)] =
        rpcdMat2x2 n σ ^ K *ᵥ ![1, 0] by ext i; fin_cases i <;> rfl,
      Matrix.mulVec_mulVec, ← pow_succ']

/-! ### 4. Entrywise nonnegativity and positivity of $M_A^{\mathrm{RPCD}}$ (`lem:taunonnegative`) -/

private lemma fin_geom_tail_nonneg {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) {σ c : ℝ}
    (hσ0 : 0 ≤ σ) (hc : 0 ≤ c) (k₀ : Fin n) :
    0 ≤ ∑ k : Fin n, ((if k = k₀ then c else 0) +
      (if a ≤ (k : ℕ) ∧ (k : ℕ) < b then -c * (σ * (1 - σ) * σ ^ (2 * ((k : ℕ) - a))) else 0)) := by
  rw [Finset.sum_add_distrib]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [sum_fin_Ico hab hbn (fun r ↦ -c * (σ * (1 - σ) * σ ^ (2 * r)))]; simp_rw [← Finset.mul_sum]
  rw [show c + -c * (σ * (1 - σ) * ∑ r ∈ Finset.range (b - a), σ ^ (2 * r)) =
      c * (1 - σ * (1 - σ) * ∑ r ∈ Finset.range (b - a), σ ^ (2 * r)) by ring]
  refine mul_nonneg hc ?_
  have hsum : (1 - σ ^ 2) * ∑ r ∈ Finset.range (b - a), (σ ^ 2) ^ r = 1 - (σ ^ 2) ^ (b - a) := by
    rw [Finset.mul_sum]; exact sum_range_geom_diff (σ ^ 2) (b - a)
  have hmul : (1 + σ) * (1 - σ * (1 - σ) * ∑ r ∈ Finset.range (b - a), σ ^ (2 * r)) =
      1 + σ * (σ ^ 2) ^ (b - a) := by
    rw [Finset.sum_congr rfl fun r _ ↦ pow_mul σ 2 r]
    calc _ = 1 + σ - σ * ((1 - σ ^ 2) * ∑ r ∈ Finset.range (b - a), (σ ^ 2) ^ r) := by ring
      _ = _ := by rw [hsum]; ring
  nlinarith [show 0 < 1 + σ by linarith, show 0 ≤ 1 + σ * (σ ^ 2) ^ (b - a) by positivity]

private lemma piCMatrix_col_diff {n : ℕ} (σ : ℝ) (k j j' : Fin n) (hj : (j' : ℕ) = (j : ℕ) + 1) :
    piCMatrix n σ k j - piCMatrix n σ k j' =
      if (k : ℕ) < (j : ℕ) then 0 else if k = j then 1 - σ
      else -(1 - σ) ^ 2 * σ ^ ((k : ℕ) - (j : ℕ) - 1) := by
  by_cases hkj : (k : ℕ) < (j : ℕ)
  · simp [hkj, piCMatrix_of_lt σ hkj, piCMatrix_of_lt σ (by omega : (k : ℕ) < (j' : ℕ))]
  · by_cases heq : k = j
    · subst heq; rw [piCMatrix_of_le σ le_rfl, piCMatrix_of_lt σ (by omega : (k : ℕ) < (j' : ℕ))]
      simp only [hkj, ↓reduceIte, Nat.sub_self, pow_zero]; ring
    · have hgt : (j : ℕ) < (k : ℕ) := lt_of_le_of_ne (not_lt.mp hkj) (fun h ↦ heq (Fin.ext h.symm))
      rw [piCMatrix_of_le σ (le_of_lt hgt), piCMatrix_of_le σ (by omega : (j' : ℕ) ≤ (k : ℕ))]
      have hpow : σ ^ ((k : ℕ) - (j : ℕ)) = σ ^ ((k : ℕ) - (j : ℕ) - 1) * σ := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ (k : ℕ) - (j : ℕ))]
      simp only [hkj, ↓reduceIte, heq, show (k : ℕ) - (j' : ℕ) = (k : ℕ) - (j : ℕ) - 1 by omega,
        hpow]; ring

private lemma piCMatrix_col_step_right {n : ℕ} {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    {i j j' : Fin n} (hij : (i : ℕ) < (j : ℕ)) (hj' : (j' : ℕ) = (j : ℕ) + 1) :
    ((piCMatrix n σ)ᵀ * piCMatrix n σ) i j' ≤ ((piCMatrix n σ)ᵀ * piCMatrix n σ) i j := by
  rw [← sub_nonneg, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  have hc : 0 ≤ (1 - σ) ^ 2 * (1 - σ ^ (i : ℕ)) * σ ^ ((j : ℕ) - (i : ℕ)) := by
    have : 0 ≤ 1 - σ ^ (i : ℕ) := sub_nonneg.mpr (pow_le_one₀ hσ0 hσ1); positivity
  refine (fin_geom_tail_nonneg (a := (j : ℕ) + 1) (b := n) (by omega) le_rfl hσ0 hc j).trans_eq ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.transpose_apply, ← mul_sub, piCMatrix_col_diff σ k j j' hj']
  by_cases hkj : (k : ℕ) < (j : ℕ)
  · simp [hkj, show k ≠ j from fun h ↦ by subst h; omega, show ¬ ((j : ℕ) + 1 ≤ (k : ℕ)) by omega]
  · by_cases heq : k = j
    · subst heq; rw [piCMatrix_of_le σ (le_of_lt hij)]
      have hpow : σ ^ (k : ℕ) = σ ^ ((k : ℕ) - (i : ℕ)) * σ ^ (i : ℕ) := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hij)]
      simp only [hkj, ↓reduceIte, show ¬ ((k : ℕ) + 1 ≤ (k : ℕ)) by omega, false_and, add_zero,
        hpow]; ring
    · have hgt : (j : ℕ) + 1 ≤ (k : ℕ) := by
        have : (k : ℕ) ≠ (j : ℕ) := fun h ↦ heq (Fin.ext h); omega
      rw [piCMatrix_of_le σ (by omega : (i : ℕ) ≤ (k : ℕ))]
      have h1 : σ ^ (k : ℕ) = σ ^ ((k : ℕ) - (i : ℕ)) * σ ^ (i : ℕ) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega : (i : ℕ) ≤ (k : ℕ))]
      have h2 : σ ^ ((j : ℕ) - (i : ℕ)) * (σ * σ ^ (2 * ((k : ℕ) - ((j : ℕ) + 1)))) =
          σ ^ ((k : ℕ) - (i : ℕ)) * σ ^ ((k : ℕ) - (j : ℕ) - 1) := by
        rw [← pow_succ', ← pow_add, ← pow_add]; congr 1; omega
      simp only [hkj, ↓reduceIte, heq, hgt, k.isLt, and_self, zero_add]
      rw [h1]; linear_combination -(1 - σ) ^ 3 * (1 - σ ^ (i : ℕ)) * h2

private lemma piCMatrix_col_step_left {n : ℕ} {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    {i' i j : Fin n} (hi' : (i : ℕ) = (i' : ℕ) + 1) (hij : (i : ℕ) < (j : ℕ)) :
    ((piCMatrix n σ)ᵀ * piCMatrix n σ) i' j ≤ ((piCMatrix n σ)ᵀ * piCMatrix n σ) i j := by
  rw [← sub_nonneg, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  refine (fin_geom_tail_nonneg (a := (i : ℕ)) (b := (j : ℕ)) (le_of_lt hij) (le_of_lt j.isLt)
    hσ0 (mul_nonneg (sq_nonneg (1 - σ)) (pow_nonneg hσ0 (i' : ℕ))) i').trans ?_
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [Matrix.transpose_apply, Matrix.transpose_apply, ← sub_mul,
    show piCMatrix n σ k i - piCMatrix n σ k i' = -(piCMatrix n σ k i' - piCMatrix n σ k i) by ring,
    piCMatrix_col_diff σ k i' i hi']
  by_cases hki' : (k : ℕ) < (i' : ℕ)
  · simp [hki', show k ≠ i' from fun h ↦ by subst h; omega, show ¬ ((i : ℕ) ≤ (k : ℕ)) by omega]
  · by_cases heq : k = i'
    · subst heq; rw [piCMatrix_of_lt σ (by omega : (k : ℕ) < (j : ℕ))]
      simp only [hki', ↓reduceIte, show ¬ ((i : ℕ) ≤ (k : ℕ)) by omega, false_and, add_zero]
      exact le_of_eq (by ring)
    · have hgt : (i : ℕ) ≤ (k : ℕ) := by
        have : (k : ℕ) ≠ (i' : ℕ) := fun h ↦ heq (Fin.ext h); omega
      by_cases hkj : (k : ℕ) < (j : ℕ)
      · rw [piCMatrix_of_lt σ hkj]
        have hpow : σ ^ (i' : ℕ) * (σ * σ ^ (2 * ((k : ℕ) - (i : ℕ)))) =
            σ ^ ((k : ℕ) - (i' : ℕ) - 1) * σ ^ (k : ℕ) := by
          rw [← pow_succ', ← pow_add, ← pow_add]; congr 1; omega
        simp only [hki', ↓reduceIte, heq, hgt, hkj, and_self, zero_add]
        exact le_of_eq (by linear_combination -(1 - σ) ^ 3 * hpow)
      · simp only [hki', ↓reduceIte, heq, hkj, and_false, add_zero]
        rw [piCMatrix_of_le σ (not_lt.mp hkj)]
        have h2 : 0 ≤ (1 - σ) * (σ ^ ((k : ℕ) - (j : ℕ)) - σ ^ (k : ℕ)) :=
          mul_nonneg (sub_nonneg.mpr hσ1)
            (sub_nonneg.mpr (pow_le_pow_of_le_one hσ0 hσ1 (Nat.sub_le _ _)))
        nlinarith [show 0 ≤ (1 - σ) ^ 2 * σ ^ ((k : ℕ) - (i' : ℕ) - 1) by positivity]

private lemma piCMatrix_col_one_last_nonneg {n : ℕ} (hn : 3 ≤ n) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) :
    0 ≤ ((piCMatrix n σ)ᵀ * piCMatrix n σ) ⟨1, by omega⟩ ⟨n - 1, by omega⟩ := by
  rw [Matrix.mul_apply]; let e0 : Fin n := ⟨0, by omega⟩
  refine (fin_geom_tail_nonneg (a := 1) (b := n - 1) (by omega) (by omega) hσ0 (sq_nonneg (1 - σ))
    e0).trans ?_
  refine Finset.sum_le_sum fun k _ ↦ ?_; rw [Matrix.transpose_apply]
  by_cases hk0 : k = e0
  · subst hk0
    rw [piCMatrix_of_lt σ (show (e0 : ℕ) < 1 by simp [e0]),
      piCMatrix_of_lt σ (show (e0 : ℕ) < n - 1 by simp [e0]; omega)]
    simp only [e0, ↓reduceIte, Nat.not_le.mpr zero_lt_one, false_and, add_zero, pow_zero]
    exact le_of_eq (by ring)
  · have hk1 : 1 ≤ (k : ℕ) := by have : (k : ℕ) ≠ 0 := fun h ↦ hk0 (Fin.ext h); omega
    by_cases hmid : (k : ℕ) < n - 1
    · rw [piCMatrix_of_le σ hk1, piCMatrix_of_lt σ hmid]
      simp only [hk0, ↓reduceIte, hk1, hmid, and_self, zero_add]
      have h1 : σ ^ (k : ℕ) = σ ^ ((k : ℕ) - 1) * σ := by rw [← pow_succ, Nat.sub_add_cancel hk1]
      have h2 : σ * σ ^ (2 * ((k : ℕ) - 1)) = σ ^ ((k : ℕ) - 1) * (σ ^ ((k : ℕ) - 1) * σ) := by
        rw [← pow_succ', ← pow_succ, ← pow_add]; congr 1; omega
      exact le_of_eq (by rw [h1]; linear_combination -(1 - σ) ^ 3 * h2)
    · rw [piCMatrix_of_le σ hk1, piCMatrix_of_le σ (not_lt.mp hmid)]
      simp only [hk0, ↓reduceIte, hmid, and_false, add_zero]
      exact mul_nonneg
        (mul_nonneg (sub_nonneg.mpr hσ1) (sub_nonneg.mpr (pow_le_pow_of_le_one hσ0 hσ1 (by omega))))
        (mul_nonneg (sub_nonneg.mpr hσ1) (sub_nonneg.mpr (pow_le_pow_of_le_one hσ0 hσ1 (by omega))))

/-- All entries of $C^\top C$ are nonnegative for $\sigma \in [0, 1]$ (`secb.tex:255-330`). -/
theorem piCMatrix_transpose_mul_self_nonneg {n : ℕ} {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (i j : Fin n) : 0 ≤ ((piCMatrix n σ)ᵀ * piCMatrix n σ) i j := by
  have hlt_case : ∀ a b : Fin n, 1 ≤ (a : ℕ) → (a : ℕ) < (b : ℕ) →
      0 ≤ ((piCMatrix n σ)ᵀ * piCMatrix n σ) a b := fun a b ha hab ↦ by
    have hb_lt := b.isLt; have hn3 : 3 ≤ n := by omega
    have hstep1 : ∀ m : ℕ, (hm : 1 + m < (b : ℕ)) →
        ((piCMatrix n σ)ᵀ * piCMatrix n σ) ⟨1, by omega⟩ b ≤
          ((piCMatrix n σ)ᵀ * piCMatrix n σ) ⟨1 + m, by omega⟩ b := fun m ↦ by
      induction m with
      | zero => exact fun _ ↦ le_rfl
      | succ m ih =>
        intro hm
        exact (ih (by omega)).trans
          (piCMatrix_col_step_left hσ0 hσ1 (i' := ⟨1 + m, by omega⟩) (i := ⟨1 + (m + 1), by omega⟩)
            (by simp; omega) (by simp; omega))
    have hstep2 : ∀ m : ℕ, (hm : 1 < n - 1 - m) →
        ((piCMatrix n σ)ᵀ * piCMatrix n σ) ⟨1, by omega⟩ ⟨n - 1, by omega⟩ ≤
          ((piCMatrix n σ)ᵀ * piCMatrix n σ) ⟨1, by omega⟩ ⟨n - 1 - m, by omega⟩ := fun m ↦ by
      induction m with
      | zero => exact fun _ ↦ le_rfl
      | succ m ih =>
        intro hm
        exact (ih (by omega)).trans
          (piCMatrix_col_step_right hσ0 hσ1 (i := ⟨1, by omega⟩)
            (j := ⟨n - 1 - (m + 1), by omega⟩) (j' := ⟨n - 1 - m, by omega⟩)
            (by simp; omega) (by simp; omega))
    have hmid : ((piCMatrix n σ)ᵀ * piCMatrix n σ) ⟨1, by omega⟩ ⟨n - 1, by omega⟩ ≤
        ((piCMatrix n σ)ᵀ * piCMatrix n σ) ⟨1, by omega⟩ b := by
      convert hstep2 (n - 1 - (b : ℕ)) (by omega) using 2; exact Fin.ext (by simp; omega)
    have hfin : ((piCMatrix n σ)ᵀ * piCMatrix n σ) ⟨1, by omega⟩ b ≤
        ((piCMatrix n σ)ᵀ * piCMatrix n σ) a b := by
      convert hstep1 ((a : ℕ) - 1) (by omega) using 2; exact Fin.ext (by simp; omega)
    exact (piCMatrix_col_one_last_nonneg hn3 hσ0 hσ1).trans (hmid.trans hfin)
  by_cases hi0 : (i : ℕ) = 0
  · rw [Matrix.mul_apply]; exact le_of_eq (Finset.sum_eq_zero fun k _ ↦ by
      rw [Matrix.transpose_apply, piCMatrix_apply]; simp [hi0]).symm
  · by_cases hj0 : (j : ℕ) = 0
    · rw [Matrix.mul_apply]; exact le_of_eq (Finset.sum_eq_zero fun k _ ↦ by
        rw [piCMatrix_apply]; simp [hj0]).symm
    · by_cases hij : i = j
      · subst hij; rw [Matrix.mul_apply]
        exact Finset.sum_nonneg fun k _ ↦ by rw [Matrix.transpose_apply]; exact mul_self_nonneg _
      · rcases lt_or_gt_of_ne (fun h ↦ hij (Fin.ext h)) with hlt | hgt
        · exact hlt_case i j (by omega) hlt
        · rw [show ((piCMatrix n σ)ᵀ * piCMatrix n σ) i j =
              ((piCMatrix n σ)ᵀ * piCMatrix n σ) j i by
                simp only [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]]
          exact hlt_case j i (by omega) hgt

/-- Entrywise nonnegativity of $M_A^{\mathrm{RPCD}}$ (`lem:taunonnegative`, `secb.tex:231-338`):
all four entries of $M_A^{\mathrm{RPCD}}$ are nonnegative for $n \ge 2$ and $\sigma \in (0, 1]$. -/
theorem rpcdMat2x2_nonneg {n : ℕ} (hn : 2 ≤ n) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (r c : Fin 2) : 0 ≤ rpcdMat2x2 n σ r c := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  have hpsd_eval : ∀ a b : ℝ,
      (a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • onesMat n).PosSemidef → 0 ≤ a := fun a b hM ↦ by
    let e0 : Fin n := ⟨0, by omega⟩; let e1 : Fin n := ⟨1, by omega⟩
    have he01 : e0 ≠ e1 := by simp [e0, e1]
    let u : Fin n → ℝ := Pi.single e0 (1 : ℝ) - Pi.single e1 1
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 u
    simp only [star_trivial] at hq
    have hu1 : onesMat n *ᵥ u = 0 := by
      ext k; simp [Matrix.mulVec, dotProduct, u, Finset.sum_sub_distrib, Pi.single_apply]
    have huu : u ⬝ᵥ u = 2 := by
      simp [u, dotProduct_sub, dotProduct_single, Pi.single_eq_of_ne he01,
        Pi.single_eq_of_ne he01.symm]; norm_num
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hu1,
      smul_zero, add_zero, dotProduct_smul, smul_eq_mul, huu] at hq; linarith
  fin_cases r <;> fin_cases c
  · exact hpsd_eval _ _ (rpcdOp_piMatrix_one hn σ ▸ rpcdOp_posSemidef _ Matrix.PosSemidef.one)
  · exact hpsd_eval _ _ (rpcdOp_piMatrix_onesMat hn σ ▸ rpcdOp_posSemidef _ onesMat_posSemidef)
  · rw [rpcdMat2x2_def]; refine div_nonneg ?_ hden.le
    rw [show rpcdAlpha n σ = ∑ i, ∑ j, ((piCMatrix n σ)ᵀ * piCMatrix n σ) i j by
      rw [rpcdAlpha_def]; simp [dotProduct, Matrix.mulVec], rpcdBeta_def, ← sum_erase_eq_sub_trace]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      piCMatrix_transpose_mul_self_nonneg hσ0.le hσ1 i j
  · rw [rpcdMat2x2_def]; refine div_nonneg ?_ hden.le
    let w : Fin n → ℝ := fun j ↦ ((piCMatrix n σ)ᵀ *ᵥ fun _ ↦ 1) j
    have hw : ∀ j : Fin n, w j ≤ 0 := fun j ↦ by
      simp only [w, piCMatrix_transpose_mulVec_ones]
      exact sub_nonpos.mpr (pow_le_pow_of_le_one hσ0.le hσ1 (Nat.sub_le n j.val))
    have hgam : rpcdGamma n σ = (∑ j : Fin n, w j) ^ 2 := by
      rw [rpcdGamma_def]; congr 1
      simp only [w, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one]
      exact Finset.sum_comm
    have hdiff : rpcdGamma n σ - rpcdDelta n σ =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, w i * w j := by
      rw [hgam, rpcdDelta_eq_sum_col, sq, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
      linarith [Finset.add_sum_erase Finset.univ (fun j ↦ w i * w j) (Finset.mem_univ i), sq (w i)]
    rw [hdiff]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg_of_nonpos_of_nonpos (hw i) (hw j)

/-- Strict positivity of the $(0, 0)$ entry of $M_A^{\mathrm{RPCD}}$ for $n \ge 2$ and
$\sigma < 1$, via strict Cauchy–Schwarz (Lagrange's identity) on row 0 of $C$. -/
theorem rpcdMat2x2_zero_zero_pos {n : ℕ} (hn : 2 ≤ n) {σ : ℝ} (hσ1 : σ < 1) :
    0 < rpcdMat2x2 n σ 0 0 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  rw [rpcdMat2x2_def]; simp only [Matrix.cons_val_zero]; refine div_pos ?_ hden
  have hα : rpcdAlpha n σ = ∑ i : Fin n, (∑ j : Fin n, piCMatrix n σ i j) ^ 2 := by
    rw [rpcdAlpha_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp [dotProduct, Matrix.mulVec, sq]
  have hlagrange : 2 * ((n : ℝ) * rpcdBeta n σ - rpcdAlpha n σ) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (piCMatrix n σ i j - piCMatrix n σ i k) ^ 2 := by
    rw [rpcdBeta_eq_sum, hα, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hexp : ∀ j k : Fin n, (piCMatrix n σ i j - piCMatrix n σ i k) ^ 2 =
        piCMatrix n σ i j ^ 2 - 2 * (piCMatrix n σ i j * piCMatrix n σ i k) +
          piCMatrix n σ i k ^ 2 := fun _ _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← Finset.sum_mul, ← sq]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]; ring
  let e0 : Fin n := ⟨0, by omega⟩; let e1 : Fin n := ⟨1, by omega⟩
  have hpos : 0 < (piCMatrix n σ e0 e0 - piCMatrix n σ e0 e1) ^ 2 := by
    rw [piCMatrix_of_le σ le_rfl, piCMatrix_of_lt σ (by simp [e0, e1])]
    simp only [e0, Nat.sub_self, pow_zero, sub_self, mul_zero, mul_one, zero_sub, neg_neg]
    exact sq_pos_of_pos (sub_pos.mpr hσ1)
  have hsum : 0 < ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      (piCMatrix n σ i j - piCMatrix n σ i k) ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      ⟨e0, Finset.mem_univ _, Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        ⟨e0, Finset.mem_univ _, Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
          ⟨e1, Finset.mem_univ _, hpos⟩⟩⟩
  linarith

/-! ### 5. Gelfand's formula (`lem:gelfand`) -/

/-- Gelfand's spectral radius formula (`lem:gelfand`, `secb.tex:369-372`):
$\lim_{K \to \infty} \|M^K\|_\infty^{1/K} = \rho(M)$. -/
theorem gelfand_formula {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    Tendsto (fun K : ℕ ↦ ‖M ^ K‖ ^ ((K : ℝ)⁻¹)) atTop (𝓝 M.perronRoot) := by
  by_cases hm : 0 < m
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have h := Matrix.tendsto_jointSpectralRadius_opNorm ({M} : Set (Matrix (Fin m) (Fin m) ℝ))
    rw [Matrix.jointSpectralRadius_singleton] at h
    exact h.congr fun K ↦ by rw [Matrix.jointProductOpNormSup_singleton]
  · obtain rfl : m = 0 := by omega
    rw [← Matrix.jointSpectralRadius_singleton, Matrix.jointSpectralRadius_of_isEmpty]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    rw [Subsingleton.elim (M ^ K) 0, norm_zero,
      Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hK.ne'))]

/-- Spectral radius upper bound $\rho(M) \le \|M\|_\infty$ (`secb.tex:497`). -/
theorem perronRoot_le_opNorm {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : M.perronRoot ≤ ‖M‖ := by
  by_cases hm : 0 < m
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have h := Matrix.jointSpectralRadius_le_jointProductOpNormSup_rpow
      ({M} : Set (Matrix (Fin m) (Fin m) ℝ)) Nat.zero_lt_one
    rw [Matrix.jointSpectralRadius_singleton, Matrix.jointProductOpNormSup_singleton] at h
    simpa using h
  · obtain rfl : m = 0 := by omega
    rw [← Matrix.jointSpectralRadius_singleton, Matrix.jointSpectralRadius_of_isEmpty]
    exact norm_nonneg M

/-! ### 6. Induced block permutations and block-diagonal reduction (`lem:rpcdperm`) -/

/-- Embeds $q_k \in S_k$ into $S_n$ acting on $\{0, \dots, k-1\}$ and fixing $\{k, \dots, n-1\}$. -/
def embedBlockPerm {n k : ℕ} (hkn : k ≤ n) (q : Equiv.Perm (Fin k)) : Equiv.Perm (Fin n) where
  toFun x := if hx : (x : ℕ) < k then Fin.castLE hkn (q ⟨x, hx⟩) else x
  invFun x := if hx : (x : ℕ) < k then Fin.castLE hkn (q⁻¹ ⟨x, hx⟩) else x
  left_inv x := by by_cases hx : (x : ℕ) < k <;> simp [hx, Fin.eta]
  right_inv x := by by_cases hx : (x : ℕ) < k <;> simp [hx, Fin.eta]

@[simp]
theorem embedBlockPerm_castLE {n k : ℕ} (hkn : k ≤ n) (q : Equiv.Perm (Fin k)) (i : Fin k) :
    embedBlockPerm hkn q (Fin.castLE hkn i) = Fin.castLE hkn (q i) := by
  simp [embedBlockPerm, i.isLt]

theorem embedBlockPerm_of_ge {n k : ℕ} (hkn : k ≤ n) (q : Equiv.Perm (Fin k)) {x : Fin n}
    (hx : k ≤ (x : ℕ)) : embedBlockPerm hkn q x = x := by simp [embedBlockPerm, not_lt.mpr hx]

@[simp]
theorem embedBlockPerm_inv {n k : ℕ} (hkn : k ≤ n) (q : Equiv.Perm (Fin k)) :
    (embedBlockPerm hkn q)⁻¹ = embedBlockPerm hkn q⁻¹ := by ext x; rfl

private lemma embedBlockPerm_mul {n k : ℕ} (hkn : k ≤ n) (q₁ q₂ : Equiv.Perm (Fin k)) :
    embedBlockPerm hkn (q₁ * q₂) = embedBlockPerm hkn q₁ * embedBlockPerm hkn q₂ := by
  apply Equiv.ext; intro x
  by_cases hx : (x : ℕ) < k
  · have h1 : embedBlockPerm hkn q₂ x = Fin.castLE hkn (q₂ ⟨x, hx⟩) := by
      simpa [Fin.eta] using embedBlockPerm_castLE hkn q₂ ⟨x, hx⟩
    have h2 : embedBlockPerm hkn (q₁ * q₂) x = Fin.castLE hkn ((q₁ * q₂) ⟨x, hx⟩) := by
      simpa [Fin.eta] using embedBlockPerm_castLE hkn (q₁ * q₂) ⟨x, hx⟩
    rw [h2, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h1, embedBlockPerm_castLE]
  · simp only [Equiv.Perm.mul_apply, embedBlockPerm_of_ge hkn _ (not_lt.mp hx)]

private lemma card_preimage_block {n k : ℕ} (hkn : k ≤ n) (p : Equiv.Perm (Fin n)) :
    (Finset.univ.image fun i : Fin k ↦ p⁻¹ (Fin.castLE hkn i)).card = k := by
  rw [Finset.card_image_of_injective _ fun _ _ h ↦ Fin.castLE_injective hkn (p⁻¹.injective h)]; simp

/-- The canonical $k$-element permutation $q_k \in S_k$ induced by $p \in S_n$ ordering
$\{0, \dots, k-1\}$ in increasing order of $p^{-1}$ (`secb.tex:385, 433`). -/
noncomputable def restrictBlockPermFin {n k : ℕ} (hkn : k ≤ n) (p : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin k) :=
  let S : Finset (Fin n) := Finset.univ.image fun i : Fin k ↦ p⁻¹ (Fin.castLE hkn i)
  let e : Fin k ↪o Fin n := S.orderEmbOfFin (card_preimage_block hkn p)
  have hlt : ∀ ℓ : Fin k, (p (e ℓ) : ℕ) < k := fun ℓ ↦ by
    rcases Finset.mem_image.mp (Finset.orderEmbOfFin_mem S (card_preimage_block hkn p) ℓ) with
      ⟨i, _, hi⟩
    rw [show p (e ℓ) = Fin.castLE hkn i by rw [← hi, Equiv.Perm.inv_def, p.apply_symm_apply]]
    exact i.isLt
  Equiv.ofBijective (fun ℓ : Fin k ↦ ⟨(p (e ℓ) : ℕ), hlt ℓ⟩)
    (Finite.injective_iff_bijective.mp fun _ _ h ↦
      e.injective (p.injective (Fin.ext (by simpa using congr_arg Fin.val h))))

/-- The canonical block-diagonal permutation $q \in S_n$ associated with $p \in S_n$ in
`lem:rpcdperm` (`secb.tex:385`). -/
noncomputable def restrictBlockPerm {n k : ℕ} (hkn : k ≤ n) (p : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) :=
  embedBlockPerm hkn (restrictBlockPermFin hkn p)

private lemma restrictBlockPermFin_castLE_apply {n k : ℕ} (hkn : k ≤ n) (p : Equiv.Perm (Fin n))
    (ℓ : Fin k) :
    Fin.castLE hkn (restrictBlockPermFin hkn p ℓ) =
      p ((Finset.univ.image fun i : Fin k ↦ p⁻¹ (Fin.castLE hkn i)).orderEmbOfFin
        (card_preimage_block hkn p) ℓ) := by ext; rfl

private lemma orderEmbOfFin_congr {α : Type*} [LinearOrder α] {k : ℕ} {s t : Finset α}
    (hs : s.card = k) (ht : t.card = k) (hst : s = t) (ℓ : Fin k) :
    s.orderEmbOfFin hs ℓ = t.orderEmbOfFin ht ℓ := by subst hst; rfl

/-- Block-permutation reduction (`lem:rpcdperm`, `secb.tex:383-432`): for
$A = \mathrm{diag}\{A_k, I_{n-k}\}$, $P \Gamma_P P^\top$ depends on $p \in S_n$ only through its
induced block permutation $q$. -/
theorem rpcd_perm_block_eq {n k : ℕ} (hkn : k ≤ n) (σ : ℝ) (p : Equiv.Perm (Fin n)) :
    rpcdPermMatrix p * gammaMatrix (blockPiMatrix n k σ) p * (rpcdPermMatrix p)ᵀ =
      rpcdPermMatrix (restrictBlockPerm hkn p) *
        gammaMatrix (blockPiMatrix n k σ) (restrictBlockPerm hkn p) *
        (rpcdPermMatrix (restrictBlockPerm hkn p))ᵀ := by
  let S : Finset (Fin n) := Finset.univ.image fun r : Fin k ↦ p⁻¹ (Fin.castLE hkn r)
  let e : Fin k ↪o Fin n := S.orderEmbOfFin (card_preimage_block hkn p)
  have he : ∀ r : Fin k, p⁻¹ (Fin.castLE hkn r) = e ((restrictBlockPermFin hkn p)⁻¹ r) := fun r ↦ by
    have h := restrictBlockPermFin_castLE_apply hkn p ((restrictBlockPermFin hkn p)⁻¹ r)
    rw [Equiv.Perm.inv_def, (restrictBlockPermFin hkn p).apply_symm_apply] at h
    exact Equiv.Perm.inv_eq_iff_eq.mpr h
  ext i j
  simp only [rpcdPermMatrix_mul_mul_transpose, gammaMatrix_apply, Equiv.Perm.inv_def,
    Equiv.apply_symm_apply]
  by_cases hlt : (i : ℕ) < k ∧ (j : ℕ) < k
  · have hiff : p.symm j ≤ p.symm i ↔
        (restrictBlockPerm hkn p).symm j ≤ (restrictBlockPerm hkn p).symm i := by
      let i' : Fin k := ⟨i, hlt.1⟩; let j' : Fin k := ⟨j, hlt.2⟩
      have hi : i = Fin.castLE hkn i' := Fin.ext rfl
      have hj : j = Fin.castLE hkn j' := Fin.ext rfl
      change p⁻¹ j ≤ p⁻¹ i ↔ (restrictBlockPerm hkn p)⁻¹ j ≤ (restrictBlockPerm hkn p)⁻¹ i
      rw [hi, hj, restrictBlockPerm, embedBlockPerm_inv, embedBlockPerm_castLE,
        embedBlockPerm_castLE, Fin.castLE_le_castLE_iff, he i', he j', e.le_iff_le]
    simp only [hiff]
  · by_cases hij : i = j
    · subst hij; simp
    · simp [blockPiMatrix_apply, hlt, hij]

/-- Fiber counting (`secb.tex:433`): each $q_k \in S_k$ arises from exactly $n! / k!$ permutations
$p \in S_n$. -/
theorem card_restrictBlockPermFin_fiber {n k : ℕ} (hkn : k ≤ n) (q : Equiv.Perm (Fin k)) :
    (Finset.univ.filter fun p : Equiv.Perm (Fin n) ↦ restrictBlockPermFin hkn p = q).card =
      Nat.factorial n / Nat.factorial k := by
  have hmul : ∀ (r : Equiv.Perm (Fin k)) (p : Equiv.Perm (Fin n)),
      restrictBlockPermFin hkn (embedBlockPerm hkn r * p) = r * restrictBlockPermFin hkn p := by
    intro r p
    let S₁ := Finset.univ.image fun i : Fin k ↦ (embedBlockPerm hkn r * p)⁻¹ (Fin.castLE hkn i)
    let S₂ := Finset.univ.image fun i : Fin k ↦ p⁻¹ (Fin.castLE hkn i)
    have hS : S₁ = S₂ := by
      ext x; simp only [S₁, S₂, Finset.mem_image, Finset.mem_univ, true_and, mul_inv_rev,
        Equiv.Perm.mul_apply, embedBlockPerm_inv, embedBlockPerm_castLE]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨r⁻¹ i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨r i, by simpa using hi⟩⟩
    ext ℓ; refine congr_arg Fin.val (Fin.castLE_injective hkn ?_)
    rw [restrictBlockPermFin_castLE_apply]
    change (embedBlockPerm hkn r * p)
        (S₁.orderEmbOfFin (card_preimage_block hkn (embedBlockPerm hkn r * p)) ℓ) = _
    rw [orderEmbOfFin_congr _ (card_preimage_block hkn p) hS ℓ, Equiv.Perm.mul_apply,
      ← restrictBlockPermFin_castLE_apply, embedBlockPerm_castLE]; rfl
  have heq_card : ∀ q₁ q₂ : Equiv.Perm (Fin k),
      (Finset.univ.filter fun p : Equiv.Perm (Fin n) ↦ restrictBlockPermFin hkn p = q₁).card =
        (Finset.univ.filter fun p : Equiv.Perm (Fin n) ↦ restrictBlockPermFin hkn p = q₂).card :=
    fun q₁ q₂ ↦ Finset.card_bij (fun p _ ↦ embedBlockPerm hkn (q₂ * q₁⁻¹) * p)
      (fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rw [hmul, hp, mul_assoc, inv_mul_cancel, mul_one])
      (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨embedBlockPerm hkn (q₁ * q₂⁻¹) * p, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hmul, hp, mul_assoc, inv_mul_cancel, mul_one]
        · rw [← mul_assoc, ← embedBlockPerm_mul, show q₂ * q₁⁻¹ * (q₁ * q₂⁻¹) = 1 by group,
            show embedBlockPerm hkn (1 : Equiv.Perm (Fin k)) = 1 by
              apply Equiv.ext; intro x; simp [embedBlockPerm], one_mul])
  let c := (Finset.univ.filter fun p : Equiv.Perm (Fin n) ↦ restrictBlockPermFin hkn p = q).card
  have hfib := Finset.card_eq_sum_card_fiberwise (f := restrictBlockPermFin hkn)
    (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  have hprod : Nat.factorial k * c = Nat.factorial n := by
    have h1 : ∑ q' : Equiv.Perm (Fin k),
        (Finset.univ.filter fun p : Equiv.Perm (Fin n) ↦ restrictBlockPermFin hkn p = q').card =
        Nat.factorial k * c := by
      rw [Finset.sum_congr rfl fun q' _ ↦ heq_card q' q]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        smul_eq_mul]; rfl
    have h2 : ∑ q' : Equiv.Perm (Fin k),
        (Finset.univ.filter fun p : Equiv.Perm (Fin n) ↦ restrictBlockPermFin hkn p = q').card =
        Nat.factorial n := by simpa [Fintype.card_perm] using hfib.symm
    omega
  rw [← hprod, Nat.mul_div_cancel_left _ (Nat.factorial_pos k)]

/-- Top-left block embedding $\mathrm{diag}\{M, 0_{n-k, n-k}\}$. -/
def blockEmbed (n : ℕ) {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun (i j : Fin n) ↦
    if h : (i : ℕ) < k ∧ (j : ℕ) < k then M ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

theorem blockEmbed_def (n : ℕ) {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) :
    blockEmbed n M = Matrix.of fun (i j : Fin n) ↦
      if h : (i : ℕ) < k ∧ (j : ℕ) < k then M ⟨i, h.1⟩ ⟨j, h.2⟩ else 0 := by rfl

@[simp]
theorem blockEmbed_apply (n : ℕ) {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (i j : Fin n) :
    blockEmbed n M i j =
      if h : (i : ℕ) < k ∧ (j : ℕ) < k then M ⟨i, h.1⟩ ⟨j, h.2⟩ else 0 := by rfl

private lemma blockEmbed_add {n k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ) :
    blockEmbed n (A + B) = blockEmbed n A + blockEmbed n B := by
  ext i j; simp only [blockEmbed_apply, Matrix.add_apply]; split_ifs <;> simp

private lemma blockEmbed_mul {n k : ℕ} (hkn : k ≤ n) (A B : Matrix (Fin k) (Fin k) ℝ) :
    blockEmbed n A * blockEmbed n B = blockEmbed n (A * B) := by
  ext i j; rw [Matrix.mul_apply, blockEmbed_apply]
  by_cases h : (i : ℕ) < k ∧ (j : ℕ) < k
  · rw [sum_fin_of_lt hkn _ fun r hr ↦ by simp [blockEmbed_apply, not_lt.mpr hr]]
    simp only [h, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [blockEmbed_apply, h.1, h.2, r.isLt]
  · simp only [h, ↓reduceDIte]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hi : (i : ℕ) < k
    · simp [blockEmbed_apply, show ¬ ((j : ℕ) < k) from fun hj ↦ h ⟨hi, hj⟩]
    · simp [blockEmbed_apply, hi]

private def blockDiagEmbed (n : ℕ) {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  1 + blockEmbed n (M - 1)

private lemma blockDiagEmbed_apply (n : ℕ) {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (i j : Fin n) :
    blockDiagEmbed n M i j =
      if h : (i : ℕ) < k ∧ (j : ℕ) < k then M ⟨i, h.1⟩ ⟨j, h.2⟩ else if i = j then 1 else 0 := by
  simp only [blockDiagEmbed, Matrix.add_apply, Matrix.one_apply, blockEmbed_apply, Matrix.sub_apply]
  by_cases h : (i : ℕ) < k ∧ (j : ℕ) < k
  · by_cases hij : i = j
    · subst hij; simp [h]
    · simp [h, hij, show (⟨i, h.1⟩ : Fin k) ≠ ⟨j, h.2⟩ from
        fun e ↦ hij (Fin.ext (by simpa using congr_arg Fin.val e))]
  · simp [h]

private lemma blockDiagEmbed_mul {n k : ℕ} (hkn : k ≤ n) (A B : Matrix (Fin k) (Fin k) ℝ) :
    blockDiagEmbed n A * blockDiagEmbed n B = blockDiagEmbed n (A * B) := by
  simp only [blockDiagEmbed, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    blockEmbed_mul hkn, add_assoc, ← blockEmbed_add]
  congr 2; noncomm_ring

private lemma blockDiagEmbed_tril {n k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) :
    tril (blockDiagEmbed n M) = blockDiagEmbed n (tril M) := by
  ext i j; simp only [tril_apply, blockDiagEmbed_apply]
  by_cases h : (i : ℕ) < k ∧ (j : ℕ) < k
  · simp only [h, and_self, ↓reduceDIte, show j ≤ i ↔ (⟨j, h.2⟩ : Fin k) ≤ ⟨i, h.1⟩ from Iff.rfl]
  · by_cases hij : i = j
    · subst hij; simp [show ¬ ((i : ℕ) < k) from fun hx ↦ h ⟨hx, hx⟩]
    · simp [h, hij]

/-- Block-diagonal decomposition of the one-epoch RPCD matrix for
$A = \mathrm{diag}\{A_k, I_{n-k}\}$ (`secb.tex:437-444`). -/
theorem rpcdEpochMatrix_blockPiMatrix {n k : ℕ} (hkn : k ≤ n) (σ : ℝ) (p : Equiv.Perm (Fin n)) :
    rpcdEpochMatrix (blockPiMatrix n k σ) p =
      blockEmbed n (rpcdEpochMatrix (piMatrix k σ) (restrictBlockPermFin hkn p)) := by
  let q := restrictBlockPerm hkn p; let qk := restrictBlockPermFin hkn p
  have hdiagA : ∀ i : Fin n, blockPiMatrix n k σ i i ≠ 0 := fun i ↦ by
    rw [(blockPiMatrix_isUnitDiag n k σ).apply i]; norm_num
  have hdet : ∀ r : Equiv.Perm (Fin n),
      IsUnit (gammaMatrix (blockPiMatrix n k σ) r).det := fun r ↦
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gammaMatrix_of_diag_ne_zero hdiagA r)
  have hunitQk := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_gammaMatrix_of_diag_ne_zero (A := piMatrix k σ)
      (fun i ↦ by rw [(piMatrix_isUnitDiag k σ).apply i]; norm_num) qk)
  have hinv_eq :
      rpcdPermMatrix p * (gammaMatrix (blockPiMatrix n k σ) p)⁻¹ * (rpcdPermMatrix p)ᵀ =
      rpcdPermMatrix q * (gammaMatrix (blockPiMatrix n k σ) q)⁻¹ * (rpcdPermMatrix q)ᵀ := by
    have hmul_inv : ∀ r : Equiv.Perm (Fin n),
        (rpcdPermMatrix r * gammaMatrix (blockPiMatrix n k σ) r * (rpcdPermMatrix r)ᵀ) *
        (rpcdPermMatrix r * (gammaMatrix (blockPiMatrix n k σ) r)⁻¹ * (rpcdPermMatrix r)ᵀ) = 1 :=
      fun r ↦ by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (rpcdPermMatrix r)ᵀ, rpcdPermMatrix_transpose_mul, Matrix.one_mul,
          ← Matrix.mul_assoc _ (gammaMatrix _ r)⁻¹, Matrix.mul_nonsing_inv _ (hdet r),
          Matrix.one_mul, rpcdPermMatrix_mul_transpose]
    exact Matrix.right_inv_eq_right_inv (hmul_inv p)
      (by rw [rpcd_perm_block_eq hkn σ p]; exact hmul_inv q)
  have hA : blockPiMatrix n k σ = blockDiagEmbed n (piMatrix k σ) := by
    ext i j; simp only [blockPiMatrix_apply, blockDiagEmbed_apply, piMatrix_apply]
    by_cases h : (i : ℕ) < k ∧ (j : ℕ) < k
    · by_cases hij : i = j
      · subst hij; simp [h]
      · simp [h, hij, show (⟨i, h.1⟩ : Fin k) ≠ ⟨j, h.2⟩ from
          fun e ↦ hij (Fin.ext (by simpa using congr_arg Fin.val e))]
    · simp [h]
  have hQ : rpcdPermMatrix q = blockDiagEmbed n (rpcdPermMatrix qk) := by
    ext i j; simp only [rpcdPermMatrix_apply, blockDiagEmbed_apply]
    by_cases hj : (j : ℕ) < k
    · have hqj : q j = Fin.castLE hkn (qk ⟨j, hj⟩) := by
        simpa [q, restrictBlockPerm, Fin.eta] using embedBlockPerm_castLE hkn qk ⟨j, hj⟩
      by_cases hi : (i : ℕ) < k
      · simp only [hi, hj, and_self, ↓reduceDIte, hqj]
        by_cases h : i = Fin.castLE hkn (qk ⟨j, hj⟩)
        · subst h; simp
        · simp [h, show (⟨i, hi⟩ : Fin k) ≠ qk ⟨j, hj⟩ from
            fun e ↦ h (Fin.ext (by simpa using congr_arg Fin.val e))]
      · simp [hi, hj, show i ≠ q j from fun h ↦ hi (by rw [h, hqj]; exact (qk ⟨j, hj⟩).isLt),
          show i ≠ j from fun h ↦ hi (h ▸ hj)]
    · rw [show q j = j from embedBlockPerm_of_ge hkn qk (not_lt.mp hj)]; simp [hj]
  have hQT : (rpcdPermMatrix q)ᵀ = blockDiagEmbed n (rpcdPermMatrix qk)ᵀ := by
    rw [hQ]; ext i j; simp only [Matrix.transpose_apply, blockDiagEmbed_apply]
    by_cases h : (i : ℕ) < k ∧ (j : ℕ) < k
    · simp [h]
    · simp [h, show ¬ ((j : ℕ) < k ∧ (i : ℕ) < k) from fun ⟨a, b⟩ ↦ h ⟨b, a⟩, eq_comm]
  have hG : gammaMatrix (blockPiMatrix n k σ) q =
      blockDiagEmbed n (gammaMatrix (piMatrix k σ) qk) := by
    rw [gammaMatrix_def, gammaMatrix_def, hQT, hQ, hA, blockDiagEmbed_mul hkn,
      blockDiagEmbed_mul hkn, blockDiagEmbed_tril]
  have hGinv : (gammaMatrix (blockPiMatrix n k σ) q)⁻¹ =
      blockDiagEmbed n (gammaMatrix (piMatrix k σ) qk)⁻¹ :=
    Matrix.inv_eq_right_inv <| by
      rw [hG, blockDiagEmbed_mul hkn, Matrix.mul_nonsing_inv _ hunitQk, blockDiagEmbed, sub_self]
      ext i j; simp
  rw [rpcdEpochMatrix_def, hinv_eq, hQT, hQ, hGinv, hA, blockDiagEmbed_mul hkn,
    blockDiagEmbed_mul hkn, blockDiagEmbed_mul hkn, rpcdEpochMatrix_def, blockDiagEmbed,
    sub_add_cancel_left]
  ext i j; simp only [Matrix.neg_apply, blockEmbed_apply, Matrix.sub_apply]; split_ifs <;> ring

/-- One-step block reduction of $\mathcal{M}_A^{\mathrm{RPCD}}$ (`secb.tex:446-476`). -/
theorem rpcdOp_blockPiMatrix {n k : ℕ} (hkn : k ≤ n) (σ : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    rpcdOp (blockPiMatrix n k σ) X =
      blockEmbed n (rpcdOp (piMatrix k σ)
        (Matrix.of fun i j : Fin k ↦ X (Fin.castLE hkn i) (Fin.castLE hkn j))) := by
  let X₁₁ : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.of fun i j : Fin k ↦ X (Fin.castLE hkn i) (Fin.castLE hkn j)
  have hconj : ∀ T : Matrix (Fin k) (Fin k) ℝ,
      (blockEmbed n T)ᵀ * X * blockEmbed n T = blockEmbed n (Tᵀ * X₁₁ * T) := fun T ↦ by
    ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, blockEmbed_apply]
    by_cases hlt : (i : ℕ) < k ∧ (j : ℕ) < k
    · rw [sum_fin_of_lt hkn _ fun s hs ↦ by simp [not_lt.mpr hs]]; simp only [hlt]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [sum_fin_of_lt hkn _ fun r hr ↦ by simp [not_lt.mpr hr]]; simp [s.isLt, X₁₁]
    · simp only [hlt, ↓reduceDIte]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      by_cases hj : (j : ℕ) < k
      · rw [Finset.sum_eq_zero fun r _ ↦ by simp [show ¬ ((i : ℕ) < k) from fun h ↦ hlt ⟨h, hj⟩],
          zero_mul]
      · simp [hj]
  rw [rpcdOp_apply, rpcdOp_apply]; simp_rw [rpcdEpochMatrix_blockPiMatrix hkn σ, hconj]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := restrictBlockPermFin hkn) (fun _ _ ↦ Finset.mem_univ _)]
  simp_rw [show ∀ qk : Equiv.Perm (Fin k),
      ∑ p ∈ Finset.univ.filter (fun p : Equiv.Perm (Fin n) ↦ restrictBlockPermFin hkn p = qk),
        blockEmbed n ((rpcdEpochMatrix (piMatrix k σ) (restrictBlockPermFin hkn p))ᵀ *
          X₁₁ * rpcdEpochMatrix (piMatrix k σ) (restrictBlockPermFin hkn p)) =
      ((Nat.factorial n / Nat.factorial k : ℕ) : ℝ) •
        blockEmbed n ((rpcdEpochMatrix (piMatrix k σ) qk)ᵀ * X₁₁ *
          rpcdEpochMatrix (piMatrix k σ) qk) from fun qk ↦ by
    rw [Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2],
      Finset.sum_const, card_restrictBlockPermFin_fiber hkn qk, Nat.cast_smul_eq_nsmul],
    ← Finset.smul_sum, smul_smul]
  have hratio : ((Nat.factorial n : ℝ))⁻¹ * ((Nat.factorial n / Nat.factorial k : ℕ) : ℝ) =
      ((Nat.factorial k : ℝ))⁻¹ := by
    have hmul : (Nat.factorial k : ℝ) * ((Nat.factorial n / Nat.factorial k : ℕ) : ℝ) =
        (Nat.factorial n : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.factorial_dvd_factorial hkn)
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]; linarith
  rw [hratio]; ext i j
  simp only [Matrix.smul_apply, Matrix.sum_apply, blockEmbed_apply, smul_eq_mul]
  by_cases hlt : (i : ℕ) < k ∧ (j : ℕ) < k
  · simp only [hlt]; rfl
  · simp only [hlt, ↓reduceDIte, Finset.sum_const_zero, mul_zero]

/-- Multi-epoch block reduction (`secb.tex:478-485`): for $K \ge 1$,
$(\mathcal{M}_A^{\mathrm{RPCD}})^K(I_n) =
\mathrm{diag}\{(\mathcal{M}_{A_k}^{\mathrm{RPCD}})^K(I_k), 0\}$. -/
theorem rpcdOp_blockPiMatrix_pow_one {n k : ℕ} (hkn : k ≤ n) (σ : ℝ) {K : ℕ} (hK : 1 ≤ K) :
    (rpcdOp (blockPiMatrix n k σ) ^ K) (1 : Matrix (Fin n) (Fin n) ℝ) =
      blockEmbed n ((rpcdOp (piMatrix k σ) ^ K) (1 : Matrix (Fin k) (Fin k) ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK; clear hK
  induction m with
  | zero =>
    simp only [Nat.zero_add, pow_one]; rw [rpcdOp_blockPiMatrix hkn σ]
    congr 2; ext i j; simp only [Matrix.of_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, show Fin.castLE hkn i ≠ Fin.castLE hkn j from fun e ↦ h (Fin.castLE_injective hkn e)]
  | succ m ih =>
    have hstep : ∀ {r : ℕ} (A X : Matrix (Fin r) (Fin r) ℝ),
        (rpcdOp A ^ (m + 1 + 1)) X = rpcdOp A ((rpcdOp A ^ (m + 1)) X) := fun A X ↦ by
      rw [pow_apply_eq_iterate, Function.iterate_succ_apply', ← pow_apply_eq_iterate]
    rw [hstep, ih, rpcdOp_blockPiMatrix hkn σ, hstep]; congr 2; ext i j; simp

/-! ### 7. Asymptotic limit existence and $\|M_{A_k}^{\mathrm{RPCD}}\|_\infty$ upper bound -/

private lemma tendsto_const_rpow_inv_nat {c : ℝ} (hc : 0 < c) :
    Tendsto (fun K : ℕ ↦ c ^ ((K : ℝ)⁻¹)) atTop (𝓝 1) := by
  simpa [Function.comp_def] using
    (Real.continuousAt_const_rpow hc.ne').tendsto.comp tendsto_inv_atTop_nhds_zero_nat

private lemma tendsto_nat_rpow_inv_atTop :
    Tendsto (fun K : ℕ ↦ (K : ℝ) ^ ((K : ℝ)⁻¹)) atTop (𝓝 1) := by
  have hlog : Tendsto (fun K : ℕ ↦ Real.log (K : ℝ) / (K : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
  have hexp : Tendsto (fun K : ℕ ↦ Real.exp (Real.log (K : ℝ) / (K : ℝ))) atTop (𝓝 1) := by
    simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hlog
  refine hexp.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with K hK
  rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr hK), div_eq_mul_inv]

private lemma tendsto_rpow_inv_of_bounds {f lo hi : ℕ → ℝ} {L : ℝ} (hL : 0 < L)
    (hlo : Tendsto (fun K : ℕ ↦ lo K ^ ((K : ℝ)⁻¹)) atTop (𝓝 1))
    (hhi : Tendsto (fun K : ℕ ↦ hi K ^ ((K : ℝ)⁻¹)) atTop (𝓝 1))
    (h : ∀ᶠ K : ℕ in atTop, 0 ≤ lo K ∧ lo K * L ^ K ≤ f K ∧ f K ≤ hi K * L ^ K) :
    Tendsto (fun K : ℕ ↦ f K ^ ((K : ℝ)⁻¹)) atTop (𝓝 L) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hlo.mul_const L)
    (by simpa using hhi.mul_const L) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0, h] with K hK ⟨hnn, h1, _⟩
    have hpow := Real.rpow_le_rpow (by positivity) h1 (inv_nonneg.mpr (Nat.cast_nonneg K))
    rwa [Real.mul_rpow hnn (pow_nonneg hL.le K), Real.pow_rpow_inv_natCast hL.le hK.ne'] at hpow
  · filter_upwards [eventually_gt_atTop 0, h] with K hK ⟨hnn, h1, h2⟩
    have hhi_nn : 0 ≤ hi K := by nlinarith [mul_nonneg hnn (pow_nonneg hL.le K), pow_pos hL K]
    have hpow := Real.rpow_le_rpow (le_trans (by positivity) h1) h2
      (inv_nonneg.mpr (Nat.cast_nonneg K))
    rwa [Real.mul_rpow hhi_nn (pow_nonneg hL.le K), Real.pow_rpow_inv_natCast hL.le hK.ne'] at hpow

private lemma linear_rec2_unique {s t : ℝ} {f g : ℕ → ℝ}
    (hf : ∀ K, f (K + 2) = s * f (K + 1) - t * f K)
    (hg : ∀ K, g (K + 2) = s * g (K + 1) - t * g K)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (K : ℕ) : f K = g K := by
  have h : ∀ n : ℕ, f n = g n ∧ f (n + 1) = g (n + 1) := fun n ↦ by
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih => exact ⟨ih.2, by rw [hf, hg, ih.1, ih.2]⟩
  exact (h K).1

/-- Exact $K$-th root limit existence and maximum-row-sum bound for powers of a $2 \times 2$
nonnegative matrix with positive $(0, 0)$ entry (`secb.tex:345-381`). -/
theorem mat2x2_nonneg_pow_rpow_limit (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : ∀ r c : Fin 2, 0 ≤ M r c) (hM00 : 0 < M 0 0) {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    ∃ L : ℝ, 0 ≤ L ∧
      Tendsto (fun K : ℕ ↦ (p * (M ^ K *ᵥ ![1, 0]) 0 + q * (M ^ K *ᵥ ![1, 0]) 1) ^ ((K : ℝ)⁻¹))
        atTop (𝓝 L) ∧
      L ≤ max (M 0 0 + M 0 1) (M 1 0 + M 1 1) := by
  set a : ℝ := M 0 0; set b : ℝ := M 0 1; set c : ℝ := M 1 0; set d : ℝ := M 1 1
  have ha : 0 < a := hM00; have hb : 0 ≤ b := hM 0 1
  have hc : 0 ≤ c := hM 1 0; have hd : 0 ≤ d := hM 1 1
  let v : ℕ → Fin 2 → ℝ := fun K ↦ M ^ K *ᵥ ![1, 0]
  let f : ℕ → ℝ := fun K ↦ p * v K 0 + q * v K 1
  set R : ℝ := max (a + b) (c + d)
  have hR_pos : 0 < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hv_step : ∀ K : ℕ, v (K + 1) 0 = a * v K 0 + b * v K 1 ∧
      v (K + 1) 1 = c * v K 0 + d * v K 1 := fun K ↦ by
    have hv' : v (K + 1) = M *ᵥ v K := by simp only [v, pow_succ', Matrix.mulVec_mulVec]
    rw [hv']; exact ⟨by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, a, b],
      by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, c, d]⟩
  have hv_bounds : ∀ K : ℕ, a ^ K ≤ v K 0 ∧ 0 ≤ v K 1 ∧ v K 0 ≤ R ^ K ∧ v K 1 ≤ R ^ K := fun K ↦ by
    induction K with
    | zero => simp [v]
    | succ K ih =>
      obtain ⟨h0, h1⟩ := hv_step K; rw [h0, h1, pow_succ', pow_succ']
      exact ⟨by nlinarith, by nlinarith [pow_nonneg ha.le K],
        by nlinarith [pow_nonneg hR_pos.le K, le_max_left (a + b) (c + d)],
        by nlinarith [pow_nonneg hR_pos.le K, le_max_right (a + b) (c + d)]⟩
  have hf_pos : ∀ K : ℕ, 0 < f K := fun K ↦ by
    dsimp [f]; nlinarith [(hv_bounds K).1, (hv_bounds K).2.1, pow_pos ha K]
  have hf0 : f 0 = p := by simp [f, v]
  have hf1 : f 1 = p * a + q * c := by
    obtain ⟨h0, h1⟩ := hv_step 0; dsimp [f]; rw [h0, h1]; simp [v]
  have hbound : ∀ L : ℝ, Tendsto (fun K : ℕ ↦ f K ^ ((K : ℝ)⁻¹)) atTop (𝓝 L) → 0 ≤ L ∧ L ≤ R :=
    fun L hL ↦ by
      refine ⟨ge_of_tendsto' hL fun K ↦ Real.rpow_nonneg (hf_pos K).le _,
        le_of_tendsto_of_tendsto hL
          (by simpa using (tendsto_const_rpow_inv_nat (by linarith : 0 < p + q)).mul_const R) ?_⟩
      filter_upwards [eventually_gt_atTop 0] with K hK
      have hf_le : f K ≤ (p + q) * R ^ K := by
        dsimp [f]; nlinarith [(hv_bounds K).2.2.1, (hv_bounds K).2.2.2]
      have h1 := Real.rpow_le_rpow (hf_pos K).le hf_le (inv_nonneg.mpr (Nat.cast_nonneg K))
      rwa [Real.mul_rpow (by linarith) (pow_nonneg hR_pos.le K),
        Real.pow_rpow_inv_natCast hR_pos.le hK.ne'] at h1
  have hCH : M ^ 2 = (a + d) • M - (a * d - b * c) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sq, Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d] <;> ring
  have hrec : ∀ K : ℕ, f (K + 2) = (a + d) * f (K + 1) - (a * d - b * c) * f K := fun K ↦ by
    have hv2 : v (K + 2) = (a + d) • v (K + 1) - (a * d - b * c) • v K := by
      have hpow : M ^ (K + 2) = M ^ 2 * M ^ K := by rw [← pow_add, add_comm]
      simp only [v, hpow, hCH, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.sub_mulVec, Matrix.smul_mulVec, pow_succ']
    have h0 := congr_fun hv2 0; have h1 := congr_fun hv2 1
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h0 h1; dsimp [f]; rw [h0, h1]; ring
  set Δ : ℝ := (a - d) ^ 2 + 4 * b * c
  have hΔ_nn : 0 ≤ Δ := by positivity
  by_cases hΔ : Δ = 0
  · have had : a = d := by nlinarith [sq_nonneg (a - d), mul_nonneg hb hc]
    have hbc : b * c = 0 := by nlinarith [hΔ, had]
    set r : ℝ := q * c / a; have hr : 0 ≤ r := by positivity
    have hf_form : ∀ K : ℕ, f K = (p + (K : ℝ) * r) * a ^ K :=
      linear_rec2_unique hrec (fun K ↦ by
        rw [← had, hbc]; simp only [Nat.cast_add, Nat.cast_one, pow_succ]; ring)
        (by simp [hf0]) (by simp [hf1, r]; field_simp [ha.ne'])
    have hhi_lim : Tendsto (fun K : ℕ ↦ ((p + r) * (K : ℝ)) ^ ((K : ℝ)⁻¹)) atTop (𝓝 1) := by
      have h := (tendsto_const_rpow_inv_nat (by linarith : 0 < p + r)).mul
        tendsto_nat_rpow_inv_atTop
      simpa using h.congr fun K ↦ (Real.mul_rpow (by positivity) (Nat.cast_nonneg K)).symm
    have hlim : Tendsto (fun K : ℕ ↦ f K ^ ((K : ℝ)⁻¹)) atTop (𝓝 a) := by
      refine tendsto_rpow_inv_of_bounds ha (tendsto_const_rpow_inv_nat hp) hhi_lim ?_
      filter_upwards [eventually_gt_atTop 0] with K hK
      have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
      rw [hf_form K]
      exact ⟨hp.le, mul_le_mul_of_nonneg_right (by linarith [mul_nonneg (Nat.cast_nonneg K) hr])
        (pow_nonneg ha.le K), mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg ha.le K)⟩
    exact ⟨a, (hbound a hlim).1, hlim, (hbound a hlim).2⟩
  · set s : ℝ := Real.sqrt Δ
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (lt_of_le_of_ne hΔ_nn (Ne.symm hΔ))
    have hs_ge : |a - d| ≤ s := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by dsimp [Δ]; nlinarith [mul_nonneg hb hc])
    set lam1 : ℝ := (a + d + s) / 2; set lam2 : ℝ := (a + d - s) / 2
    have hsum : lam1 + lam2 = a + d := by dsimp [lam1, lam2]; ring
    have hdiff : lam1 - lam2 = s := by dsimp [lam1, lam2]; ring
    have hprod : lam1 * lam2 = a * d - b * c := by
      have hsq : s ^ 2 = (a - d) ^ 2 + 4 * b * c := Real.sq_sqrt hΔ_nn
      dsimp [lam1, lam2]; nlinarith
    have hlam1_pos : 0 < lam1 := by dsimp [lam1]; linarith [le_abs_self (a - d)]
    have habs_lt : |lam2| < lam1 := abs_lt.mpr ⟨by dsimp [lam1, lam2]; linarith,
      by dsimp [lam1, lam2]; linarith⟩
    set c1 : ℝ := (f 1 - lam2 * f 0) / s; set c2 : ℝ := (lam1 * f 0 - f 1) / s
    have hf_closed : ∀ K : ℕ, f K = c1 * lam1 ^ K + c2 * lam2 ^ K :=
      linear_rec2_unique hrec (fun K ↦ by rw [← hsum, ← hprod]; ring)
        (by dsimp [c1, c2]; field_simp [hs_pos.ne']; rw [← hdiff]; ring)
        (by dsimp [c1, c2]; field_simp [hs_pos.ne']; rw [← hdiff]; ring)
    have hc1_nn : 0 ≤ c1 := by
      refine div_nonneg ?_ hs_pos.le
      have : lam2 ≤ a := by dsimp [lam2]; linarith [neg_le_abs (a - d)]
      rw [hf0, hf1]; nlinarith [mul_nonneg hq hc]
    by_cases hc1 : 0 < c1
    · have hratio : Tendsto (fun K : ℕ ↦ (lam2 / lam1) ^ K) atTop (𝓝 0) := by
        have hlt : |lam2 / lam1| < 1 := by
          rw [abs_div, abs_of_pos hlam1_pos, div_lt_one hlam1_pos]; exact habs_lt
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simpa only [Real.norm_eq_abs, abs_pow] using
          tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) hlt
      have hfac : Tendsto (fun K : ℕ ↦ c1 + c2 * (lam2 / lam1) ^ K) atTop (𝓝 c1) := by
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hratio)
      have hlim : Tendsto (fun K : ℕ ↦ f K ^ ((K : ℝ)⁻¹)) atTop (𝓝 lam1) := by
        refine tendsto_rpow_inv_of_bounds hlam1_pos
          (tendsto_const_rpow_inv_nat (by linarith : 0 < c1 / 2))
          (tendsto_const_rpow_inv_nat (by linarith : 0 < 2 * c1)) ?_
        filter_upwards [hfac.eventually (Ici_mem_nhds (by linarith : c1 / 2 < c1)),
          hfac.eventually (Iic_mem_nhds (by linarith : c1 < 2 * c1))] with K hlo hhi
        rw [show f K = (c1 + c2 * (lam2 / lam1) ^ K) * lam1 ^ K by
          rw [hf_closed K, add_mul, mul_assoc, ← mul_pow, div_mul_cancel₀ _ hlam1_pos.ne']]
        exact ⟨by linarith, mul_le_mul_of_nonneg_right hlo (pow_nonneg hlam1_pos.le K),
          mul_le_mul_of_nonneg_right hhi (pow_nonneg hlam1_pos.le K)⟩
      exact ⟨lam1, (hbound lam1 hlim).1, hlim, (hbound lam1 hlim).2⟩
    · have hc1_0 : c1 = 0 := le_antisymm (not_lt.mp hc1) hc1_nn
      have hc2_eq : c2 = p := by have h0 := hf_closed 0; simp [hc1_0, hf0] at h0; exact h0.symm
      have hlam2_pos : 0 < lam2 := by
        have h1 := hf_closed 1; rw [hc1_0, hc2_eq] at h1; simp at h1; nlinarith [hf_pos 1]
      have hlim : Tendsto (fun K : ℕ ↦ f K ^ ((K : ℝ)⁻¹)) atTop (𝓝 lam2) := by
        refine tendsto_rpow_inv_of_bounds hlam2_pos (tendsto_const_rpow_inv_nat hp)
          (tendsto_const_rpow_inv_nat hp) ?_
        filter_upwards with K
        rw [hf_closed K, hc1_0, hc2_eq, zero_mul, zero_add]; exact ⟨hp.le, le_rfl, le_rfl⟩
      exact ⟨lam2, (hbound lam2 hlim).1, hlim, (hbound lam2 hlim).2⟩

/-- Existence of the asymptotic RPCD convergence rate on sign-flipped block-diagonal Hessians
$A = \mathrm{diag}\{A_k, I_{n-k}\} \odot v v^\top \in \mathcal{A}_\sigma$, together with the
maximum row-sum upper bound $\|M_{A_k}^{\mathrm{RPCD}}\|_\infty$ (`secb.tex:340-503`). -/
theorem rpcd_asymp_rate_exists_and_le_rowSums {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) {v : Fin n → ℝ} (hv : IsSignVec v)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ≠ 0) :
    ∃ L : ℝ, 0 ≤ L ∧
      Filter.Tendsto
        (fun K : ℕ ↦
          (rpcdExpNormSq (blockPiMatrix n k σ ⊙ signFlipMat v) x₀ K / ‖x₀‖ ^ 2) ^ ((K : ℝ)⁻¹))
        Filter.atTop (nhds L) ∧
      L ≤ max (rpcdMat2x2 k σ 0 0 + rpcdMat2x2 k σ 0 1)
              (rpcdMat2x2 k σ 1 0 + rpcdMat2x2 k σ 1 1) := by
  let x' : EuclideanSpace ℝ (Fin n) := (Matrix.diagonal v).toEuclideanLin x₀
  let y : Fin k → ℝ := fun i ↦ x' (Fin.castLE hkn i)
  have hnorm_pos : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx₀)
  have hMnn := rpcdMat2x2_nonneg hk2 hσ0 hσ1
  have hrow_nn : 0 ≤ max (rpcdMat2x2 k σ 0 0 + rpcdMat2x2 k σ 0 1)
      (rpcdMat2x2 k σ 1 0 + rpcdMat2x2 k σ 1 1) :=
    le_trans (add_nonneg (hMnn 0 0) (hMnn 0 1)) (le_max_left _ _)
  have hquad_eq : ∀ K : ℕ, 1 ≤ K →
      rpcdExpNormSq (blockPiMatrix n k σ ⊙ signFlipMat v) x₀ K =
        (rpcdMat2x2 k σ ^ K *ᵥ ![1, 0]) 0 * (∑ i : Fin k, y i ^ 2) +
        (rpcdMat2x2 k σ ^ K *ᵥ ![1, 0]) 1 * (∑ i : Fin k, y i) ^ 2 := fun K hK ↦ by
    rw [rpcdExpNormSq_hadamard_signFlip _ hv,
      rpcdExpNormSq_eq_dotProduct
        (fun i ↦ by rw [(blockPiMatrix_isUnitDiag n k σ).apply i]; norm_num),
      rpcdOp_blockPiMatrix_pow_one hkn σ hK, rpcdOp_piMatrix_pow_one hk2 σ K]
    have hblock_quad : ∀ M : Matrix (Fin k) (Fin k) ℝ,
        WithLp.ofLp x' ⬝ᵥ (blockEmbed n M *ᵥ WithLp.ofLp x') = y ⬝ᵥ (M *ᵥ y) := fun M ↦ by
      simp only [dotProduct, Matrix.mulVec]
      rw [sum_fin_of_lt hkn _ fun i hi ↦ by
        rw [Finset.sum_eq_zero fun j _ ↦ by simp [blockEmbed_apply, not_lt.mpr hi], mul_zero]]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
      rw [sum_fin_of_lt hkn _ fun j hj ↦ by simp [blockEmbed_apply, not_lt.mpr hj]]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [blockEmbed_apply, i.isLt, j.isLt, y]
    rw [hblock_quad, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      show y ⬝ᵥ y = ∑ i : Fin k, y i ^ 2 by simp [dotProduct, sq],
      show y ⬝ᵥ (onesMat k *ᵥ y) = (∑ i : Fin k, y i) ^ 2 by
        simp only [dotProduct, Matrix.mulVec, onesMat_apply, one_mul, sq, ← Finset.sum_mul]]
  by_cases hy : y = 0
  · refine ⟨0, le_rfl, tendsto_const_nhds.congr' ?_, hrow_nn⟩
    filter_upwards [eventually_gt_atTop 0] with K hK
    rw [hquad_eq K hK, hy]; simp [Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hK.ne'))]
  · by_cases hσ_eq : σ = 1
    · subst hσ_eq
      have hC0 : piCMatrix k 1 = 0 := by ext i j; rw [piCMatrix_apply]; split_ifs <;> simp
      have hM0 : rpcdMat2x2 k 1 = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [rpcdMat2x2_def, rpcdAlpha_def, rpcdBeta_def, rpcdGamma_def, rpcdDelta_def, hC0]
      refine ⟨0, le_rfl, tendsto_const_nhds.congr' ?_, hrow_nn⟩
      filter_upwards [eventually_gt_atTop 0] with K hK
      rw [hquad_eq K hK, hM0, zero_pow hK.ne', Matrix.zero_mulVec]
      simp [Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hK.ne'))]
    · have hy_sq_pos : 0 < ∑ i : Fin k, y i ^ 2 := by
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
        exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ _, sq_pos_of_ne_zero hi₀⟩
      obtain ⟨L, hL0, hL_tend, hL_le⟩ := mat2x2_nonneg_pow_rpow_limit (rpcdMat2x2 k σ) hMnn
        (rpcdMat2x2_zero_zero_pos hk2 (lt_of_le_of_ne hσ1 hσ_eq))
        (div_pos hy_sq_pos hnorm_pos) (div_nonneg (sq_nonneg (∑ i : Fin k, y i)) hnorm_pos.le)
      refine ⟨L, hL0, hL_tend.congr' ?_, hL_le⟩
      filter_upwards [eventually_gt_atTop 0] with K hK
      rw [hquad_eq K hK]; congr 1; ring

end

end Papers.arxiv_2505_23152
