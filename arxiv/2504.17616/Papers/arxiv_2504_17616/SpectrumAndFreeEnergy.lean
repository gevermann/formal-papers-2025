module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hasan Akin, "One-dimensional $q$-state
   modified Potts model and its thermodynamic functions", arXiv:2504.17616 (v1),
   https://arxiv.org/abs/2504.17616. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17616.Model
public import TauCeti.Analysis.Matrix.Spectrum

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Transfer Matrix Spectrum, Partition Trace Expansion, and Bulk Free Energy

This module formalizes Section 3 of Hasan Akın,
*One-dimensional $q$-state modified Potts model and its thermodynamic functions*
(`arXiv:2504.17616v1`), proving the exact characteristic polynomial and spectrum of the $q \times q$
transfer matrix `transferMatrix`, the eigenvalue power-sum formula for `periodicPartitionFn`,
the spectral-gap dominance $|\lambda_1 / \lambda_q| < 1$ for $q \ge 2$, the thermodynamic-limit
free energy formula `freeEnergy`, the equivalence of periodic and open-chain bulk free energies,
and strict anti-monotonicity of the free energy in $q$.

## Main declarations

- `Papers.arxiv_2504_17616.subEigenvalue`,
  `Papers.arxiv_2504_17616.largestEigenvalue`: eigenvalues (`TMEVs1`) of `transferMatrix`.
- `Papers.arxiv_2504_17616.onesProj`,
  `Papers.arxiv_2504_17616.pow_transferMatrix_eq`: orthogonal-projection spectral
  decomposition $\mathbf{M}^N = \lambda_q^N P + \lambda_1^N (I - P)$.
- `Papers.arxiv_2504_17616.charpoly_transferMatrix`,
  `Papers.arxiv_2504_17616.map_eigenvalues_transferMatrix`: exact characteristic polynomial
  and Hermitian eigenvalue multiset of `transferMatrix`, plus `ruelleEigenvalue_transferMatrix_eq`.
- `Papers.arxiv_2504_17616.periodicPartitionFn_eq_eigenvalue_sum`,
  `Papers.arxiv_2504_17616.periodicPartitionFn_eq_sum_eigenvalues_pow`: trace power expansions
  (`TPF-3a`) bridged to `Matrix.IsHermitian.trace_pow_eq_sum_eigenvalues_pow`.
- `Papers.arxiv_2504_17616.not_exists_boundaryVec_periodicPartitionFn_eq_sum_partialPartitionVec`:
  sharp finite-$N$ obstruction for `\eqref{Tot-PF-2}`.
- `Papers.arxiv_2504_17616.abs_subEigenvalue_div_largestEigenvalue_lt_one`,
  `Papers.arxiv_2504_17616.tendsto_periodicPartitionFn_div_largestEigenvalue_pow`: spectral
  dominance and rigorous thermodynamic asymptotic `Z^{(N)} / λ_q^N → 1` (`TPF-3a1`).
- `Papers.arxiv_2504_17616.freeEnergy`,
  `Papers.arxiv_2504_17616.tendsto_freeEnergy_periodicPartitionFn`,
  `Papers.arxiv_2504_17616.tendsto_helmholtzFreeEnergy_div_nat_eq_freeEnergy`,
  `Papers.arxiv_2504_17616.tendsto_freeEnergy_openPartitionFn`,
  `Papers.arxiv_2504_17616.strictAnti_freeEnergy_nat`: bulk free energy (`FE-FORMULA-1`,
  `FEF-q1`), periodic/open limit repair, and strict $q$-monotonicity.

## Source correspondence

Corresponds to `Modified-Potts-Model-JSTAT.tex`, Section 3:
- `\eqref{TPF-3a}`: `periodicPartitionFn_eq_eigenvalue_sum`.
- `\eqref{TPF-3a1}`: `tendsto_periodicPartitionFn_div_largestEigenvalue_pow`.
- `\eqref{TMEVs1}`: `subEigenvalue`, `largestEigenvalue`, `charpoly_transferMatrix`.
- `\eqref{FE-FORMULA-1}`, `\eqref{FEF-q1}`: `freeEnergy`,
  `tendsto_freeEnergy_periodicPartitionFn`, `tendsto_helmholtzFreeEnergy_div_nat_eq_freeEnergy`.
- Section 3 $q$-ordering (lines 504–509): `strictAnti_freeEnergy_nat`,
  `freeEnergy_q_chain_lt`.

## Formalization Notes

See `README.md#formalization-notes`: the finite-$N$ obstruction
`not_exists_boundaryVec_periodicPartitionFn_eq_sum_partialPartitionVec` shows no fixed boundary
vector `v₀` makes the open partial-sum formula match periodic `periodicPartitionFn` for all
finite $N \ge 1$ when $q \ge 2$ and $h + J\beta \neq 0$, while `tendsto_freeEnergy_openPartitionFn`
proves both give the same thermodynamic limit `freeEnergy`.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_17616

open Filter Topology
open scoped Matrix

/-! ### 1. Eigenvalues and Orthogonal-Projection Decomposition (`TMEVs1`) -/

section Spectrum

/-- The `(q - 1)`-fold degenerate eigenvalue $\lambda_i = e^{-h - J\beta}(1 - e^{2h + 2J\beta})$
of the $q \times q$ transfer matrix (`TMEVs1`). -/
def subEigenvalue (β h J : ℝ) : ℝ :=
  Real.exp (-h - J * β) * (1 - Real.exp (2 * h + 2 * J * β))

/-- Definitional unfolding of `subEigenvalue`. -/
lemma subEigenvalue_def (β h J : ℝ) :
    subEigenvalue β h J = Real.exp (-h - J * β) * (1 - Real.exp (2 * h + 2 * J * β)) := by rfl

/-- Expanded difference form $\lambda_1 = e^{-h - J\beta} - e^{h + J\beta}$. -/
theorem subEigenvalue_eq_sub (β h J : ℝ) :
    subEigenvalue β h J = Real.exp (-h - J * β) - Real.exp (h + J * β) := by
  rw [subEigenvalue_def, mul_sub, mul_one, ← Real.exp_add]
  congr 2
  ring

/-- `subEigenvalue β h J = 0` if and only if `h + J * β = 0`. -/
theorem subEigenvalue_eq_zero_iff (β h J : ℝ) :
    subEigenvalue β h J = 0 ↔ h + J * β = 0 := by
  rw [subEigenvalue_eq_sub, sub_eq_zero, Real.exp_eq_exp]
  constructor <;> intro h0 <;> linarith

/-- The simple Perron eigenvalue $\lambda_q = e^{-h - J\beta}(1 + (q-1) e^{2h + 2J\beta})$ of the
$q \times q$ transfer matrix (`TMEVs1`). -/
def largestEigenvalue (q : ℕ) (β h J : ℝ) : ℝ :=
  Real.exp (-h - J * β) * (1 + ((q : ℝ) - 1) * Real.exp (2 * h + 2 * J * β))

/-- Definitional unfolding of `largestEigenvalue`. -/
lemma largestEigenvalue_def (q : ℕ) (β h J : ℝ) :
    largestEigenvalue q β h J =
      Real.exp (-h - J * β) * (1 + ((q : ℝ) - 1) * Real.exp (2 * h + 2 * J * β)) := by rfl

/-- Expanded sum form $\lambda_q = e^{-h - J\beta} + (q - 1) e^{h + J\beta}$. -/
theorem largestEigenvalue_eq_add (q : ℕ) (β h J : ℝ) :
    largestEigenvalue q β h J = Real.exp (-h - J * β) + ((q : ℝ) - 1) * Real.exp (h + J * β) := by
  rw [largestEigenvalue_def, mul_add, mul_one]
  congr 1
  rw [mul_left_comm, ← Real.exp_add, show (-h - J * β) + (2 * h + 2 * J * β) = h + J * β by ring]

/-- Quotient form $\lambda_q = (1 + (q - 1)e^{2h + 2J\beta}) / e^{h + J\beta}$ matching
`\eqref{FEF-q1}`. -/
theorem largestEigenvalue_eq_div (q : ℕ) (β h J : ℝ) :
    largestEigenvalue q β h J =
      (1 + ((q : ℝ) - 1) * Real.exp (2 * h + 2 * J * β)) / Real.exp (h + J * β) := by
  rw [largestEigenvalue_def, div_eq_mul_inv, ← Real.exp_neg, mul_comm]
  congr 2
  ring

/-- For `1 ≤ q`, `largestEigenvalue q β h J` is strictly positive. -/
theorem largestEigenvalue_pos {q : ℕ} (hq : 1 ≤ q) (β h J : ℝ) :
    0 < largestEigenvalue q β h J := by
  rw [largestEigenvalue_eq_add]
  have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hp1 : 0 < Real.exp (-h - J * β) := Real.exp_pos _
  have hp2 : 0 ≤ ((q : ℝ) - 1) * Real.exp (h + J * β) := mul_nonneg hq1 (Real.exp_pos _).le
  linarith

/-- For `2 ≤ q`, `subEigenvalue β h J < largestEigenvalue q β h J`. -/
theorem subEigenvalue_lt_largestEigenvalue {q : ℕ} (hq : 2 ≤ q) (β h J : ℝ) :
    subEigenvalue β h J < largestEigenvalue q β h J := by
  rw [subEigenvalue_eq_sub, largestEigenvalue_eq_add]
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hexp : 0 < Real.exp (h + J * β) := Real.exp_pos _
  nlinarith

/-- The rank-one orthogonal projection $P = q^{-1} \mathbf{1}\mathbf{1}^T$ onto the constant
vectors in $\mathbb{R}^q$. -/
def onesProj (q : ℕ) : Matrix (Fin q) (Fin q) ℝ :=
  ((q : ℝ)⁻¹) • onesMatrix q

/-- Definitional unfolding of `onesProj`. -/
lemma onesProj_def (q : ℕ) : onesProj q = ((q : ℝ)⁻¹) • onesMatrix q := by rfl

/-- Entrywise evaluation of `onesProj`. -/
@[simp, grind =]
theorem onesProj_apply (q : ℕ) (a b : Fin q) : onesProj q a b = (q : ℝ)⁻¹ := by
  simp [onesProj_def, onesMatrix_apply]

/-- `onesProj q` is idempotent for `1 ≤ q`. -/
theorem onesProj_sq {q : ℕ} (hq : 1 ≤ q) : onesProj q * onesProj q = onesProj q := by
  ext a b
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Matrix.mul_apply, onesProj_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hq0]

/-- Trace of `onesProj q` equals `1` for `1 ≤ q`. -/
theorem trace_onesProj {q : ℕ} (hq : 1 ≤ q) : (onesProj q).trace = 1 := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, onesProj_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hq0]

/-- Trace of `1 - onesProj q` equals `q - 1` for `1 ≤ q`. -/
theorem trace_one_sub_onesProj {q : ℕ} (hq : 1 ≤ q) : (1 - onesProj q).trace = (q : ℝ) - 1 := by
  rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, trace_onesProj hq]

/-- `onesProj q * (1 - onesProj q) = 0` for `1 ≤ q`. -/
theorem onesProj_mul_one_sub {q : ℕ} (hq : 1 ≤ q) :
    onesProj q * (1 - onesProj q) = 0 := by
  rw [mul_sub, mul_one, onesProj_sq hq, sub_self]

/-- `(1 - onesProj q) * onesProj q = 0` for `1 ≤ q`. -/
theorem one_sub_onesProj_mul {q : ℕ} (hq : 1 ≤ q) :
    (1 - onesProj q) * onesProj q = 0 := by
  rw [sub_mul, one_mul, onesProj_sq hq, sub_self]

/-- `(1 - onesProj q) ^ 2 = 1 - onesProj q` for `1 ≤ q`. -/
theorem one_sub_onesProj_sq {q : ℕ} (hq : 1 ≤ q) :
    (1 - onesProj q) * (1 - onesProj q) = 1 - onesProj q := by
  rw [mul_sub, mul_one, one_sub_onesProj_mul hq, sub_zero]

/-- Spectral projection decomposition of `transferMatrix`:
$\mathbf{M}^{(q)} = \lambda_q P + \lambda_1 (I - P)$ for `1 ≤ q`. -/
theorem transferMatrix_eq_proj_decomp {q : ℕ} (hq : 1 ≤ q) (β h J : ℝ) :
    transferMatrix q β h J =
      largestEigenvalue q β h J • onesProj q + subEigenvalue β h J • (1 - onesProj q) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    onesProj_apply, smul_eq_mul]
  rw [largestEigenvalue_eq_add, subEigenvalue_eq_sub]
  by_cases hab : a = b
  · subst hab
    rw [transferMatrix_apply_eq q β h J rfl]
    simp only [↓reduceIte]
    field_simp [hq0]
    ring
  · rw [transferMatrix_apply_ne q β h J hab]
    simp only [hab, ↓reduceIte]
    field_simp [hq0]
    ring

/-- Closed-form power formula for `1 ≤ q` and `1 ≤ N`:
$(\mathbf{M}^{(q)})^N = \lambda_q^N P + \lambda_1^N (I - P)$. -/
theorem pow_transferMatrix_eq {q N : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ N) (β h J : ℝ) :
    transferMatrix q β h J ^ N =
      (largestEigenvalue q β h J ^ N) • onesProj q +
        (subEigenvalue β h J ^ N) • (1 - onesProj q) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  induction m with
  | zero =>
    simpa using transferMatrix_eq_proj_decomp hq β h J
  | succ k ih =>
    rw [pow_succ, ih (by omega), transferMatrix_eq_proj_decomp hq β h J]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    rw [onesProj_sq hq, onesProj_mul_one_sub hq, one_sub_onesProj_mul hq, one_sub_onesProj_sq hq]
    simp only [smul_zero, add_zero, zero_add, smul_smul, ← pow_succ']

/-- The constant vector `1` is an eigenvector of `transferMatrix` with eigenvalue
`largestEigenvalue q β h J`. -/
theorem transferMatrix_mulVec_ones {q : ℕ} (hq : 1 ≤ q) (β h J : ℝ) :
    transferMatrix q β h J *ᵥ (fun _ ↦ 1) =
      largestEigenvalue q β h J • (fun _ ↦ 1) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [transferMatrix_eq_proj_decomp hq β h J, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
  have hP1 : onesProj q *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := by
    ext i
    simp [Matrix.mulVec, dotProduct, onesProj_apply, hq0]
  rw [hP1, sub_self, smul_zero, add_zero]

/-- Any zero-sum vector `v : Fin q → ℝ` is an eigenvector of `transferMatrix` with eigenvalue
`subEigenvalue β h J`. -/
theorem transferMatrix_mulVec_of_sum_eq_zero {q : ℕ} (β h J : ℝ) {v : Fin q → ℝ}
    (hv : ∑ i : Fin q, v i = 0) :
    transferMatrix q β h J *ᵥ v = subEigenvalue β h J • v := by
  cases q with
  | zero =>
    ext i
    exact Fin.elim0 i
  | succ m =>
    have hq : 1 ≤ m + 1 := Nat.succ_pos m
    rw [transferMatrix_eq_proj_decomp hq β h J, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
    have hPv : onesProj (m + 1) *ᵥ v = 0 := by
      ext i
      simp [Matrix.mulVec, dotProduct, onesProj_apply, ← Finset.mul_sum, hv]
    rw [hPv, smul_zero, zero_add, sub_zero]

/-- The `q × q` all-ones matrix `onesMatrix q` is irreducible when `1 ≤ q`. -/
theorem onesMatrix_isIrreducible {q : ℕ} (hq : 1 ≤ q) :
    let _ : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
    (onesMatrix q).IsIrreducible := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  rw [onesMatrix_def]
  exact Matrix.isIrreducible_ones

/-- Identification of the Perron-Frobenius Ruelle eigenvalue `Matrix.ruelleEigenvalue` of
`transferMatrix` with `largestEigenvalue q β h J`. -/
theorem ruelleEigenvalue_transferMatrix_eq {q : ℕ} (hq : 1 ≤ q) (β h J : ℝ) :
    let _ : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
    Matrix.ruelleEigenvalue (onesMatrix_isIrreducible hq) (pairPotential q β h J) =
      largestEigenvalue q β h J := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have heig :
      Matrix.ruelleMatrix (onesMatrix q) (pairPotential q β h J) *ᵥ (fun _ : Fin q ↦ (1 : ℝ)) =
        largestEigenvalue q β h J • (fun _ : Fin q ↦ (1 : ℝ)) := by
    rw [← transferMatrix_eq_ruelleMatrix]
    exact transferMatrix_mulVec_ones hq β h J
  have hv_nn : (0 : Fin q → ℝ) ≤ fun _ ↦ (1 : ℝ) := fun _ ↦ zero_le_one
  have hv_ne : (fun _ : Fin q ↦ (1 : ℝ)) ≠ 0 := fun h ↦ by
    have h0 := congrFun h ⟨0, hq⟩
    norm_num at h0
  exact (Matrix.eq_ruelleEigenvalue_of_mulVec_eq_smul_of_nonneg (onesMatrix_isIrreducible hq)
    (pairPotential q β h J) hv_nn hv_ne heig).symm

/-- Exact characteristic polynomial of `transferMatrix` (`det (M^{(q)} - λ I) = 0`, Eq.
`\eqref{TMEVs1}`): `(X - C λ_q) * (X - C λ_1) ^ (q - 1)`. -/
theorem charpoly_transferMatrix {q : ℕ} (hq : 1 ≤ q) (β h J : ℝ) :
    (transferMatrix q β h J).charpoly =
      (Polynomial.X - Polynomial.C (largestEigenvalue q β h J)) *
        (Polynomial.X - Polynomial.C (subEigenvalue β h J)) ^ (q - 1) := by
  let B : Matrix (Fin q) (Fin q) ℝ := Matrix.of fun i j ↦
    if j.1 = 0 then 1 else if i = j then 1 else if i.1 = 0 then -1 else 0
  let C : Matrix (Fin q) (Fin q) ℝ := Matrix.of fun i j ↦
    if i.1 = 0 then (q : ℝ)⁻¹ else (if i = j then 1 else 0) - (q : ℝ)⁻¹
  let d : Fin q → ℝ := fun i ↦ if i.1 = 0 then largestEigenvalue q β h J else subEigenvalue β h J
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hCB : C * B = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
    · have hij : i = j := Fin.ext (by omega)
      subst hij
      simp [C, B, hi, hq0]
    · have hij : i ≠ j := fun h ↦ hj (by simpa [h] using hi)
      have h0j : (⟨0, hq⟩ : Fin q) ≠ j := fun h ↦ hj (by simpa [Fin.ext_iff] using h.symm)
      simp only [hij, ↓reduceIte]
      have hc : ∑ k : Fin q, C i k * B k j =
          C i ⟨0, hq⟩ * B ⟨0, hq⟩ j + C i j * B j j := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
          ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨h0j, Finset.mem_univ _⟩)]
        have hrest :
            ∑ k ∈ (Finset.univ.erase j).erase ⟨0, hq⟩, C i k * B k j = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hk0 : k.1 ≠ 0 := fun h ↦
            (Finset.mem_erase.mp hk).1 (Fin.ext (by simpa using h))
          have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [B, hj, hkj, hk0]
        rw [hrest, zero_add, add_comm]
      rw [hc]
      simp only [C, B, Matrix.of_apply, hi, hj, ↓reduceIte, h0j]
      ring
    · have hij : i ≠ j := fun h ↦ hi (by simpa [← h] using hj)
      simp only [hij, ↓reduceIte]
      have hc : ∑ k : Fin q, C i k * B k j =
          C i i * B i j + ∑ k ∈ Finset.univ.erase i, C i k * B k j := by
        rw [add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      have hrest : ∑ k ∈ Finset.univ.erase i, C i k * B k j =
          ((q : ℝ) - 1) * (-(q : ℝ)⁻¹) := by
        have ht : ∀ k ∈ Finset.univ.erase i, C i k * B k j = -(q : ℝ)⁻¹ := by
          intro k hk
          have hik : i ≠ k := (Finset.mem_erase.mp hk).1.symm
          simp [C, B, hi, hj, hik]
        rw [Finset.sum_congr rfl ht, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_sub hq, Nat.cast_one]
      rw [hc, hrest]
      simp only [C, B, Matrix.of_apply, hi, hj, ↓reduceIte]
      field_simp [hq0]
      ring
    · have h0j : (⟨0, hq⟩ : Fin q) ≠ j := fun h ↦ hj (by simpa [Fin.ext_iff] using h.symm)
      have h0i : (⟨0, hq⟩ : Fin q) ≠ i := fun h ↦ hi (by simpa [Fin.ext_iff] using h.symm)
      by_cases hij : i = j
      · subst hij
        have hc : ∑ k : Fin q, C i k * B k i =
            C i ⟨0, hq⟩ * B ⟨0, hq⟩ i + C i i * B i i := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
            ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨h0i, Finset.mem_univ _⟩)]
          have hrest :
              ∑ k ∈ (Finset.univ.erase i).erase ⟨0, hq⟩, C i k * B k i = 0 := by
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            have hk0 : k.1 ≠ 0 := fun h ↦
              (Finset.mem_erase.mp hk).1 (Fin.ext (by simpa using h))
            have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [B, hi, hki, hk0]
          rw [hrest, zero_add, add_comm]
        rw [hc]
        simp only [C, B, Matrix.of_apply, hi, ↓reduceIte, h0i, h0i.symm]
        ring
      · have hc : ∑ k : Fin q, C i k * B k j =
            C i ⟨0, hq⟩ * B ⟨0, hq⟩ j + C i j * B j j := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
            ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨h0j, Finset.mem_univ _⟩)]
          have hrest :
              ∑ k ∈ (Finset.univ.erase j).erase ⟨0, hq⟩, C i k * B k j = 0 := by
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            have hk0 : k.1 ≠ 0 := fun h ↦
              (Finset.mem_erase.mp hk).1 (Fin.ext (by simpa using h))
            have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [B, hj, hkj, hk0]
          rw [hrest, zero_add, add_comm]
        rw [hc]
        simp only [C, B, Matrix.of_apply, hi, hj, hij, ↓reduceIte, h0i.symm, h0j]
        ring
  have hMB : transferMatrix q β h J * B = B * Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    change (transferMatrix q β h J *ᵥ fun k ↦ B k j) i = B i j * d j
    by_cases hj : j.1 = 0
    · have hcol : (fun k ↦ B k j) = fun _ ↦ 1 := by
        ext k
        simp [B, hj]
      rw [hcol, transferMatrix_mulVec_ones hq β h J]
      simp [B, d, hj]
    · have hsum : ∑ k : Fin q, B k j = 0 := by
        have h0j : (⟨0, hq⟩ : Fin q) ≠ j := fun h ↦ hj (by simpa [Fin.ext_iff] using h.symm)
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
          ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨h0j, Finset.mem_univ _⟩)]
        have hrest : ∑ k ∈ (Finset.univ.erase j).erase ⟨0, hq⟩, B k j = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hk0 : k.1 ≠ 0 := fun h ↦
            (Finset.mem_erase.mp hk).1 (Fin.ext (by simpa using h))
          have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [B, hj, hkj, hk0]
        rw [hrest, zero_add]
        simp [B, hj, h0j]
      rw [transferMatrix_mulVec_of_sum_eq_zero β h J hsum]
      simp [d, hj, mul_comm]
  have hBC : B * C = 1 := mul_eq_one_comm.mp hCB
  have hM : transferMatrix q β h J = (B * Matrix.diagonal d) * C := by
    rw [← hMB, Matrix.mul_assoc, hBC, mul_one]
  rw [hM, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hCB, one_mul, Matrix.charpoly_diagonal]
  have h0mem : (⟨0, hq⟩ : Fin q) ∈ (Finset.univ : Finset (Fin q)) := Finset.mem_univ _
  rw [← Finset.mul_prod_erase _ _ h0mem]
  have hfirst : Polynomial.X - Polynomial.C (d (⟨0, hq⟩ : Fin q)) =
      Polynomial.X - Polynomial.C (largestEigenvalue q β h J) := by simp [d]
  have hrest :
      ∏ i ∈ Finset.univ.erase (⟨0, hq⟩ : Fin q), (Polynomial.X - Polynomial.C (d i)) =
        (Polynomial.X - Polynomial.C (subEigenvalue β h J)) ^ (q - 1) := by
    have hcongr :
        ∏ i ∈ Finset.univ.erase (⟨0, hq⟩ : Fin q), (Polynomial.X - Polynomial.C (d i)) =
          ∏ _i ∈ Finset.univ.erase (⟨0, hq⟩ : Fin q),
            (Polynomial.X - Polynomial.C (subEigenvalue β h J)) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hi0 : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext (by simpa using h))
      simp [d, hi0]
    rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem h0mem, Finset.card_univ,
      Fintype.card_fin]
  rw [hfirst, hrest]

/-- Exact multiset of Hermitian eigenvalues of `transferMatrix q β h J` (`1 ≤ q`):
one copy of `largestEigenvalue q β h J` and `q - 1` copies of `subEigenvalue β h J`. -/
theorem map_eigenvalues_transferMatrix {q : ℕ} (hq : 1 ≤ q) (β h J : ℝ) :
    Finset.univ.val.map (isHermitian_transferMatrix q β h J).eigenvalues =
      largestEigenvalue q β h J ::ₘ Multiset.replicate (q - 1) (subEigenvalue β h J) := by
  have hchar := (isHermitian_transferMatrix q β h J).charpoly_eq
  rw [charpoly_transferMatrix hq β h J] at hchar
  have hroots := congrArg Polynomial.roots hchar
  have hneL : Polynomial.X - Polynomial.C (largestEigenvalue q β h J) ≠ 0 :=
    (Polynomial.monic_X_sub_C _).ne_zero
  have hneR : (Polynomial.X - Polynomial.C (subEigenvalue β h J)) ^ (q - 1) ≠ 0 :=
    ((Polynomial.monic_X_sub_C _).pow (q - 1)).ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero hneL hneR), Polynomial.roots_X_sub_C,
    Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton] at hroots
  have hprod :
      (∏ i : Fin q, (Polynomial.X -
          Polynomial.C ((isHermitian_transferMatrix q β h J).eigenvalues i))).roots =
        Finset.univ.val.map (isHermitian_transferMatrix q β h J).eigenvalues := by
    have hne : ∀ i ∈ (Finset.univ : Finset (Fin q)),
        Polynomial.X - Polynomial.C ((isHermitian_transferMatrix q β h J).eigenvalues i) ≠ 0 :=
      fun i _ ↦ (Polynomial.monic_X_sub_C _).ne_zero
    rw [Polynomial.roots_prod _ Finset.univ (Finset.prod_ne_zero_iff.mpr hne)]
    simp [Polynomial.roots_X_sub_C]
  change _ = (∏ i : Fin q,
      (Polynomial.X - Polynomial.C ((isHermitian_transferMatrix q β h J).eigenvalues i))).roots
    at hroots
  rw [hprod] at hroots
  simpa using hroots.symm

/-- Trace-eigenvalue power-sum identity (`Z^{(N)} = ∑_j λ_j^N`) via `TauCeti`'s
`Matrix.IsHermitian.trace_pow_eq_sum_eigenvalues_pow`. -/
theorem periodicPartitionFn_eq_sum_eigenvalues_pow {q N : ℕ} (hN : 1 ≤ N) (β h J : ℝ) :
    periodicPartitionFn q N β h J =
      ∑ j : Fin q, (isHermitian_transferMatrix q β h J).eigenvalues j ^ N := by
  rw [periodicPartitionFn_eq_trace_pow q hN β h J]
  exact (isHermitian_transferMatrix q β h J).trace_pow_eq_sum_eigenvalues_pow N

/-- Exact closed-form eigenvalue expansion of `periodicPartitionFn` (`TPF-3a`) for `1 ≤ q` and
`1 ≤ N`. -/
theorem periodicPartitionFn_eq_eigenvalue_sum {q N : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ N)
    (β h J : ℝ) :
    periodicPartitionFn q N β h J =
      ((q : ℝ) - 1) * subEigenvalue β h J ^ N + largestEigenvalue q β h J ^ N := by
  rw [periodicPartitionFn_eq_trace_pow q hN β h J, pow_transferMatrix_eq hq hN β h J,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_onesProj hq,
    trace_one_sub_onesProj hq, smul_eq_mul, smul_eq_mul, mul_one, add_comm, mul_comm]

/-- Factored `TPF-3a` representation:
$Z^{(N)} = \lambda_q^N \left[1 + (q - 1)(\lambda_1 / \lambda_q)^N\right]$. -/
theorem periodicPartitionFn_eq_largestEigenvalue_pow_mul {q N : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ N)
    (β h J : ℝ) :
    periodicPartitionFn q N β h J =
      largestEigenvalue q β h J ^ N *
        (1 + ((q : ℝ) - 1) * (subEigenvalue β h J / largestEigenvalue q β h J) ^ N) := by
  have hlam : largestEigenvalue q β h J ≠ 0 := (largestEigenvalue_pos hq β h J).ne'
  rw [periodicPartitionFn_eq_eigenvalue_sum hq hN β h J, div_pow]
  field_simp [pow_ne_zero N hlam]
  ring

/-- Closed-form open-chain partition function for `1 ≤ q`:
`openPartitionFn q N β h J = q * largestEigenvalue q β h J ^ N`. -/
theorem openPartitionFn_eq_mul_largestEigenvalue_pow {q : ℕ} (hq : 1 ≤ q) (N : ℕ)
    (β h J : ℝ) :
    openPartitionFn q N β h J = (q : ℝ) * largestEigenvalue q β h J ^ N := by
  rw [openPartitionFn_def]
  have hpow :
      (transferMatrix q β h J ^ N) *ᵥ (fun _ : Fin q ↦ (1 : ℝ)) =
        largestEigenvalue q β h J ^ N • (fun _ : Fin q ↦ (1 : ℝ)) := by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, transferMatrix_mulVec_ones hq β h J,
        Matrix.mulVec_smul, ih, smul_smul, mul_comm, ← pow_succ]
  simp_rw [partialPartitionVec_def, hpow, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- When `2 ≤ q` and `h + J * β ≠ 0`, **no** fixed boundary vector `v₀ : Fin q → ℝ` can make the
open partial-sum formula match `periodicPartitionFn` for all finite `N ≥ 1`. -/
theorem not_exists_boundaryVec_periodicPartitionFn_eq_sum_partialPartitionVec
    {q : ℕ} (hq : 2 ≤ q) {β h J : ℝ} (hne : h + J * β ≠ 0) :
    ¬ ∃ v₀ : Fin q → ℝ, ∀ N : ℕ, 1 ≤ N →
      periodicPartitionFn q N β h J = ∑ x : Fin q, partialPartitionVec q β h J v₀ N x := by
  rintro ⟨v₀, hv⟩
  have hq1 : 1 ≤ q := by omega
  have hvec (N : ℕ) :
      (transferMatrix q β h J ^ N) *ᵥ (fun _ : Fin q ↦ (1 : ℝ)) =
        largestEigenvalue q β h J ^ N • (fun _ : Fin q ↦ (1 : ℝ)) := by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, transferMatrix_mulVec_ones hq1 β h J,
        Matrix.mulVec_smul, ih, smul_smul, mul_comm, ← pow_succ]
  have hsum_step (N : ℕ) :
      ∑ x : Fin q, partialPartitionVec q β h J v₀ N x =
        (∑ x : Fin q, v₀ x) * largestEigenvalue q β h J ^ N := by
    have hdot :
        ∑ x : Fin q, ((transferMatrix q β h J ^ N) *ᵥ v₀) x =
          (fun _ : Fin q ↦ (1 : ℝ)) ⬝ᵥ ((transferMatrix q β h J ^ N) *ᵥ v₀) := by
      simp [dotProduct]
    have hT : (transferMatrix q β h J ^ N)ᵀ = transferMatrix q β h J ^ N := by
      rw [Matrix.transpose_pow, (isSymm_transferMatrix q β h J).eq]
    rw [partialPartitionVec_def, hdot, Matrix.dotProduct_mulVec]
    conv_lhs =>
      lhs
      rw [← hT]
    rw [Matrix.vecMul_transpose, hvec N, smul_dotProduct, smul_eq_mul]
    simp [dotProduct, mul_comm]
  have h1 := hv 1 (by omega)
  have h2 := hv 2 (by omega)
  rw [periodicPartitionFn_eq_eigenvalue_sum hq1 (by omega), hsum_step 1, pow_one, pow_one] at h1
  rw [periodicPartitionFn_eq_eigenvalue_sum hq1 (by omega), hsum_step 2] at h2
  set c := ∑ x : Fin q, v₀ x
  set l1 := subEigenvalue β h J
  set lq := largestEigenvalue q β h J
  have hdiff : ((q : ℝ) - 1) * l1 * (l1 - lq) = 0 := by
    have h1m := congrArg (· * lq) h1
    linarith
  have hqpos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hl1 : l1 ≠ 0 := mt (subEigenvalue_eq_zero_iff β h J).mp hne
  have hlt : l1 - lq ≠ 0 := sub_ne_zero.mpr (subEigenvalue_lt_largestEigenvalue hq β h J).ne
  exact absurd hdiff (mul_ne_zero (mul_ne_zero hqpos.ne' hl1) hlt)

end Spectrum

/-! ### 2. Spectral Dominance and Bulk Free Energy (`FE-FORMULA-1`, `TPF-3a1`, `FEF-q1`) -/

section FreeEnergy

/-- For `2 ≤ q`, `subEigenvalue β h J / largestEigenvalue q β h J < 1` (line 450). -/
theorem subEigenvalue_div_largestEigenvalue_lt_one {q : ℕ} (hq : 2 ≤ q) (β h J : ℝ) :
    subEigenvalue β h J / largestEigenvalue q β h J < 1 :=
  (div_lt_one (largestEigenvalue_pos (by omega) β h J)).mpr
    (subEigenvalue_lt_largestEigenvalue hq β h J)

/-- Sharp spectral dominance for `2 ≤ q`:
$|\lambda_1 / \lambda_q| < 1$ for all `β, h, J : ℝ`. -/
theorem abs_subEigenvalue_div_largestEigenvalue_lt_one {q : ℕ} (hq : 2 ≤ q) (β h J : ℝ) :
    |subEigenvalue β h J / largestEigenvalue q β h J| < 1 := by
  have hpos := largestEigenvalue_pos (by omega : 1 ≤ q) β h J
  rw [abs_div, abs_of_pos hpos, div_lt_one hpos, abs_lt]
  refine ⟨?_, subEigenvalue_lt_largestEigenvalue hq β h J⟩
  rw [subEigenvalue_eq_sub, largestEigenvalue_eq_add]
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hexp1 : 0 < Real.exp (-h - J * β) := Real.exp_pos _
  have hexp2 : 0 < Real.exp (h + J * β) := Real.exp_pos _
  nlinarith

/-- For `2 ≤ q`, $(\lambda_i / \lambda_q)^N \to 0$ as $N \to \infty$ (lines 448–450). -/
theorem tendsto_subEigenvalue_div_largestEigenvalue_pow {q : ℕ} (hq : 2 ≤ q) (β h J : ℝ) :
    Tendsto (fun N : ℕ ↦ (subEigenvalue β h J / largestEigenvalue q β h J) ^ N)
      atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_abs_lt_one
    (abs_subEigenvalue_div_largestEigenvalue_lt_one hq β h J)

/-- Rigorous asymptotic limit corresponding to `\eqref{TPF-3a1}`:
$Z^{(N)}(\beta, h, J) / \lambda_q^N \to 1$ as $N \to \infty$ for all `1 ≤ q`. -/
theorem tendsto_periodicPartitionFn_div_largestEigenvalue_pow {q : ℕ} (hq : 1 ≤ q)
    (β h J : ℝ) :
    Tendsto (fun N : ℕ ↦ periodicPartitionFn q N β h J / largestEigenvalue q β h J ^ N)
      atTop (nhds 1) := by
  have hpos := largestEigenvalue_pos hq β h J
  rcases Nat.eq_or_lt_of_le hq with rfl | hq2
  · have hev : ∀ᶠ N : ℕ in atTop,
        periodicPartitionFn 1 N β h J / largestEigenvalue 1 β h J ^ N = 1 := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      rw [periodicPartitionFn_eq_eigenvalue_sum hq hN β h J]
      have hpow : largestEigenvalue 1 β h J ^ N ≠ 0 := pow_ne_zero N hpos.ne'
      simp [div_self hpow]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  · have hlim : Tendsto (fun N : ℕ ↦
        1 + ((q : ℝ) - 1) * (subEigenvalue β h J / largestEigenvalue q β h J) ^ N)
        atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add
        (tendsto_const_nhds.mul (tendsto_subEigenvalue_div_largestEigenvalue_pow hq2 β h J))
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [periodicPartitionFn_eq_largestEigenvalue_pow_mul hq hN β h J,
      mul_div_cancel_left₀ _ (pow_ne_zero N hpos.ne')]

/-- The bulk free energy per site (`FEF-q1`):
$f(\beta, h, J, q) = -\frac{1}{\beta} \ln\left(\frac{1 + (q-1)e^{2h + 2J\beta}}{e^{h +
J\beta}}\right)$. -/
def freeEnergy (β h J : ℝ) (q : ℕ) : ℝ :=
  -(1 / β) *
    Real.log ((1 + ((q : ℝ) - 1) * Real.exp (2 * h + 2 * J * β)) / Real.exp (h + J * β))

/-- Definitional unfolding of `freeEnergy`. -/
lemma freeEnergy_def (β h J : ℝ) (q : ℕ) :
    freeEnergy β h J q =
      -(1 / β) *
        Real.log ((1 + ((q : ℝ) - 1) * Real.exp (2 * h + 2 * J * β)) / Real.exp (h + J * β)) := by
  rfl

/-- Equivalence of `freeEnergy β h J q` with $-\frac{1}{\beta} \ln \lambda_{\max}$. -/
theorem freeEnergy_eq_neg_inv_beta_mul_log_largestEigenvalue (β h J : ℝ) (q : ℕ) :
    freeEnergy β h J q = -(1 / β) * Real.log (largestEigenvalue q β h J) := by
  rw [freeEnergy_def, largestEigenvalue_eq_div]

/-- Expanded form $f(\beta, h, J, q) = -\beta^{-1}(-h - J\beta + \ln(1 + (q-1)e^{2(h+J\beta)}))$
for `1 ≤ q`. -/
theorem freeEnergy_eq_neg_inv_beta_mul_add_log {q : ℕ} (hq : 1 ≤ q) (β h J : ℝ) :
    freeEnergy β h J q =
      -(1 / β) * (-h - J * β + Real.log (1 + ((q : ℝ) - 1) * Real.exp (2 * h + 2 * J * β))) := by
  rw [freeEnergy_eq_neg_inv_beta_mul_log_largestEigenvalue, largestEigenvalue_def]
  have h1 : (0 : ℝ) < 1 + ((q : ℝ) - 1) * Real.exp (2 * h + 2 * J * β) := by
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    positivity
  rw [Real.log_mul (Real.exp_pos _).ne' h1.ne', Real.log_exp]

/-- Bridge between `freeEnergy` and `Matrix.spectralPressure` from
`PaperLib.Dynamics.ThermodynamicFormalism.TransferOperator`. -/
theorem freeEnergy_eq_neg_inv_beta_mul_spectralPressure {q : ℕ} (hq : 1 ≤ q) (β h J : ℝ) :
    let _ : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
    freeEnergy β h J q =
      -(1 / β) *
        Matrix.spectralPressure (onesMatrix_isIrreducible hq) (pairPotential q β h J) := by
  dsimp only
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  rw [Matrix.spectralPressure_def, ruelleEigenvalue_transferMatrix_eq hq β h J,
    freeEnergy_eq_neg_inv_beta_mul_log_largestEigenvalue]

/-- Bulk thermodynamic limit (`FE-FORMULA-1`):
$-\frac{1}{\beta} \frac{\ln Z^{(N)}(\beta, h, J)}{N} \to f(\beta, h, J, q)$ as $N \to \infty$
for all `1 ≤ q` and `β : ℝ`. -/
theorem tendsto_freeEnergy_periodicPartitionFn {q : ℕ} (hq : 1 ≤ q) (β h J : ℝ) :
    Tendsto (fun N : ℕ ↦ -(1 / β) * (Real.log (periodicPartitionFn q N β h J) / (N : ℝ)))
      atTop (nhds (freeEnergy β h J q)) := by
  have hlam : 0 < largestEigenvalue q β h J := largestEigenvalue_pos hq β h J
  have hratio := tendsto_periodicPartitionFn_div_largestEigenvalue_pow hq β h J
  have hlog_ratio :
      Tendsto (fun N : ℕ ↦ Real.log (periodicPartitionFn q N β h J / largestEigenvalue q β h J ^ N))
        atTop (nhds 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
  have hdiv_N :
      Tendsto (fun N : ℕ ↦
        Real.log (periodicPartitionFn q N β h J / largestEigenvalue q β h J ^ N) / (N : ℝ))
        atTop (nhds 0) := by
    have hinvN : Tendsto (fun N : ℕ ↦ ((N : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [div_eq_mul_inv] using hlog_ratio.mul hinvN
  have hadd :
      Tendsto (fun N : ℕ ↦ Real.log (largestEigenvalue q β h J) +
        Real.log (periodicPartitionFn q N β h J / largestEigenvalue q β h J ^ N) / (N : ℝ))
        atTop (nhds (Real.log (largestEigenvalue q β h J))) := by
    simpa using tendsto_const_nhds.add hdiv_N
  have hlog_Z :
      Tendsto (fun N : ℕ ↦ Real.log (periodicPartitionFn q N β h J) / (N : ℝ))
        atTop (nhds (Real.log (largestEigenvalue q β h J))) := by
    refine hadd.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hZpos : 0 < periodicPartitionFn q N β h J := periodicPartitionFn_pos hq N β h J
    have hpow : 0 < largestEigenvalue q β h J ^ N := pow_pos hlam N
    rw [Real.log_div hZpos.ne' hpow.ne', Real.log_pow]
    field_simp [hNpos.ne']
    ring
  rw [freeEnergy_eq_neg_inv_beta_mul_log_largestEigenvalue]
  simpa using tendsto_const_nhds.mul hlog_Z

/-- Bridge to `MeasureTheory.helmholtzFreeEnergy`
(`PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy`):
`helmholtzFreeEnergy Measure.count β (interactionEnergy q N β h J) / N → freeEnergy β h J q`. -/
theorem tendsto_helmholtzFreeEnergy_div_nat_eq_freeEnergy {q : ℕ} (hq : 1 ≤ q) {β : ℝ}
    (hβ : β ≠ 0) (h J : ℝ) :
    Tendsto (fun N : ℕ ↦
        MeasureTheory.helmholtzFreeEnergy MeasureTheory.Measure.count β
          (@interactionEnergy q N β h J) / (N : ℝ))
      atTop (nhds (freeEnergy β h J q)) := by
  refine (tendsto_freeEnergy_periodicPartitionFn hq β h J).congr fun N ↦ ?_
  rw [MeasureTheory.helmholtzFreeEnergy_def, MeasureTheory.logPartition_def,
    ← periodicPartitionFn_eq_gibbsPartition q N hβ h J]
  ring

/-- Case-1 repair of `\eqref{Tot-PF-2}`: although the open-chain partition function
`openPartitionFn` differs from `periodicPartitionFn` at finite `N`, both converge to the exact
same bulk free energy `freeEnergy β h J q` as `N → ∞`. -/
theorem tendsto_freeEnergy_openPartitionFn {q : ℕ} (hq : 1 ≤ q) (β h J : ℝ) :
    Tendsto (fun N : ℕ ↦ -(1 / β) * (Real.log (openPartitionFn q N β h J) / (N : ℝ)))
      atTop (nhds (freeEnergy β h J q)) := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hruelle := Matrix.tendsto_log_ruellePartitionFunction_div
    (onesMatrix_isIrreducible hq) (pairPotential q β h J)
  rw [freeEnergy_eq_neg_inv_beta_mul_spectralPressure hq β h J]
  refine (tendsto_const_nhds.mul hruelle).congr fun N ↦ ?_
  rw [openPartitionFn_eq_ruellePartitionFunction]

/-- For fixed `β > 0`, `h`, and `J`, `freeEnergy β h J q` is strictly decreasing in `q ≥ 1`
(lines 504–509). -/
theorem strictAnti_freeEnergy_nat {β : ℝ} (hβ : 0 < β) (h J : ℝ) {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁)
    (hq : q₁ < q₂) :
    freeEnergy β h J q₂ < freeEnergy β h J q₁ := by
  rw [freeEnergy_eq_neg_inv_beta_mul_log_largestEigenvalue,
    freeEnergy_eq_neg_inv_beta_mul_log_largestEigenvalue]
  have h1 : 0 < largestEigenvalue q₁ β h J := largestEigenvalue_pos hq₁ β h J
  have hlt : largestEigenvalue q₁ β h J < largestEigenvalue q₂ β h J := by
    rw [largestEigenvalue_eq_add, largestEigenvalue_eq_add]
    have hq_cast : (q₁ : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq
    have hexp : 0 < Real.exp (h + J * β) := Real.exp_pos _
    nlinarith
  have hlog : Real.log (largestEigenvalue q₁ β h J) < Real.log (largestEigenvalue q₂ β h J) :=
    Real.log_lt_log h1 hlt
  have hneg : -(1 / β) < 0 := neg_neg_of_pos (one_div_pos.mpr hβ)
  nlinarith

/-- Explicit chain of strict free-energy inequalities stated on lines 506–509 for
`q = 3, 4, 5, 6, 7, 8, 9, 21`. -/
theorem freeEnergy_q_chain_lt {β : ℝ} (hβ : 0 < β) (h J : ℝ) :
    freeEnergy β h J 21 < freeEnergy β h J 9 ∧
      freeEnergy β h J 9 < freeEnergy β h J 8 ∧
      freeEnergy β h J 8 < freeEnergy β h J 7 ∧
      freeEnergy β h J 7 < freeEnergy β h J 6 ∧
      freeEnergy β h J 6 < freeEnergy β h J 5 ∧
      freeEnergy β h J 5 < freeEnergy β h J 4 ∧
      freeEnergy β h J 4 < freeEnergy β h J 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact strictAnti_freeEnergy_nat hβ h J (by omega) (by omega)

end FreeEnergy

end Papers.arxiv_2504_17616
