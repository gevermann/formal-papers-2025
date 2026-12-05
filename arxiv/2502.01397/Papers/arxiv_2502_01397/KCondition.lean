module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav Trifonov, Ekaterina Muravleva,
   Ivan Oseledets, "Message-Passing GNNs Fail to Approximate Sparse Triangular Factorizations",
   arXiv:2502.01397 (v3), https://arxiv.org/abs/2502.01397 (Transactions on Machine Learning
   Research, 2026). Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Kaporin K-Condition Number and Logarithmic Objective

Formalizes Section 3 and the first half of Section 4 of Trifonov, Muravleva, and Oseledets
(`arXiv:2502.01397v3`, Transactions on Machine Learning Research, 2026):
1. The Kaporin K-condition number `K(A) = ((1 / n) Tr(A)) / (det A)^{1 / n}` (Eq. (3)),
   its positivity on positive definite matrices, positive scalar invariance `K(c • A) = K(A)`,
   congruence scaling invariance `K((α • X)ᵀ B (α • X)) = K(Xᵀ B X)`, the AM-GM lower bound
   `K(A) ≥ 1`, and the equality characterization `K(A) = 1 ↔ ∃ c > 0, A = c • 1`.
2. The logarithmic objective `Φ(X) = log K(Xᵀ B X)` (`main.tex:224`) and its explicit
   decomposition into `log((1/n) Tr(Xᵀ B X)) - (2/n) ∑ᵢ log |Xᵢᵢ| - (1/n) log det B`,
   together with its directional derivative / gradient formula (`main.tex:248`) and the
   trace-inverse formula `Tr(X⁻¹ E_{ii}) = 1 / X_{ii}` for lower triangular `X`
   (`main.tex:267–269`).

## Main declarations

* `Papers.arxiv_2502_01397.kConditionNumber`: Kaporin K-condition number `K(A)`.
* `Papers.arxiv_2502_01397.one_le_kConditionNumber`: AM-GM lower bound `1 ≤ K(A)` for `A.PosDef`.
* `Papers.arxiv_2502_01397.kConditionNumber_eq_one_iff`: `K(A) = 1 ↔ ∃ c > 0, A = c • 1`.
* `Papers.arxiv_2502_01397.kConditionNumber_smul`,
  `Papers.arxiv_2502_01397.kConditionNumber_conj_smul`: scaling and congruence invariance.
* `Papers.arxiv_2502_01397.logKConditionObj`,
  `Papers.arxiv_2502_01397.log_kConditionNumber_conj_eq`: logarithmic objective identity.
* `Papers.arxiv_2502_01397.trace_inv_mul_single_eq_of_isLowerTriangular`,
  `Papers.arxiv_2502_01397.hasDerivAt_logKConditionObj_line`: trace-inverse formula for lower
  triangular matrices and directional gradient formula for `Φ(X)` (`main.tex:248, 269`).

## Source correspondence

Corresponds to `main.tex`, Section 3 (`Constructive Approach`, lines 180–197, Equations (3) and (4))
and Section 4.1 (`Solution of the Optimization Problem`, lines 208–249, 267–269, Equations (6)
and (7)).
-/

public section

open scoped Matrix
open Finset

namespace Papers.arxiv_2502_01397

/-! ### 1. Kaporin K-condition number and AM-GM bounds -/

/-- The Kaporin K-condition number `K(A) = ((1 / n) Tr(A)) / (det A)^{1 / n}` of an `n × n`
real matrix `A` (meaningful for `n ≥ 1`; totalized to `0` at `n = 0`). -/
noncomputable def kConditionNumber {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (A.trace / (n : ℝ)) / (A.det ^ ((1 : ℝ) / (n : ℝ)))

/-- Definitional expansion of `kConditionNumber`. -/
theorem kConditionNumber_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    kConditionNumber A = (A.trace / (n : ℝ)) / (A.det ^ ((1 : ℝ) / (n : ℝ))) := by
  simp [kConditionNumber]

/-- For any positive definite matrix `A` in positive dimension `n ≥ 1`, `0 < kConditionNumber A`.
-/
theorem kConditionNumber_pos {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    0 < kConditionNumber A := by
  rw [kConditionNumber_def]
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have htr : 0 < A.trace := hA.trace_pos
  have hdet : 0 < A.det := hA.det_pos
  positivity

/-- The K-condition number of the identity matrix in positive dimension `n ≥ 1` is `1`. -/
@[simp]
theorem kConditionNumber_one {n : ℕ} [NeZero n] :
    kConditionNumber (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  rw [kConditionNumber_def, Matrix.trace_one, Fintype.card_fin, Matrix.det_one, Real.one_rpow]
  have hn : ((n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp

/-- Positive scalar invariance `K(c • A) = K(A)` for `n ≥ 1`, `0 < c`, and `0 < A.det`. -/
theorem kConditionNumber_smul {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hdet : 0 < A.det) {c : ℝ} (hc : 0 < c) :
    kConditionNumber (c • A) = kConditionNumber A := by
  rw [kConditionNumber_def, kConditionNumber_def, Matrix.trace_smul, smul_eq_mul,
    Matrix.det_smul, Fintype.card_fin]
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hpow : (c ^ n * A.det) ^ ((1 : ℝ) / (n : ℝ)) = c * (A.det ^ ((1 : ℝ) / (n : ℝ))) := by
    rw [Real.mul_rpow (pow_nonneg hc.le n) hdet.le, ← Real.rpow_natCast c n,
      ← Real.rpow_mul hc.le]
    have hmul : (n : ℝ) * ((1 : ℝ) / (n : ℝ)) = 1 := mul_one_div_cancel hn.ne'
    rw [hmul, Real.rpow_one]
  rw [hpow]
  have hden : A.det ^ ((1 : ℝ) / (n : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hdet _).ne'
  field_simp

/-- Congruence scaling invariance `K((α • X)ᵀ * B * (α • X)) = K(Xᵀ * B * X)` for `α ≠ 0`. -/
theorem kConditionNumber_conj_smul {n : ℕ} [NeZero n] {B X : Matrix (Fin n) (Fin n) ℝ}
    (hdet : 0 < (Xᵀ * B * X).det) {α : ℝ} (hα : α ≠ 0) :
    kConditionNumber ((α • X)ᵀ * B * (α • X)) = kConditionNumber (Xᵀ * B * X) := by
  have hmat : (α • X)ᵀ * B * (α • X) = (α ^ 2) • (Xᵀ * B * X) := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, sq]
  rw [hmat]
  exact kConditionNumber_smul hdet (sq_pos_of_ne_zero hα)

private lemma prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (p : ℝ) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- **AM-GM Lower Bound (`main.tex:187`)**: for every positive definite matrix `A`
(`n ≥ 1`), `1 ≤ kConditionNumber A`. -/
theorem one_le_kConditionNumber {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    1 ≤ kConditionNumber A := by
  rw [kConditionNumber_def]
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hdet : 0 < A.det := hA.det_pos
  have hden_pos : 0 < A.det ^ ((1 : ℝ) / (n : ℝ)) := Real.rpow_pos_of_pos hdet _
  rw [one_le_div hden_pos]
  let ev : Fin n → ℝ := hA.isHermitian.eigenvalues
  have hev_pos : ∀ i : Fin n, 0 < ev i := fun i ↦ Matrix.PosDef.eigenvalues_pos hA i
  have htr : A.trace = ∑ i : Fin n, ev i := by
    simpa [ev] using hA.isHermitian.trace_eq_sum_eigenvalues
  have hdet_eq : A.det = ∏ i : Fin n, ev i := by
    simpa [ev] using hA.isHermitian.det_eq_prod_eigenvalues
  have hgm : (∏ i : Fin n, ev i) ^ ((1 : ℝ) / (n : ℝ)) =
      ∏ i : Fin n, ev i ^ ((1 : ℝ) / (n : ℝ)) :=
    prod_rpow_nonneg univ ev (fun i _ ↦ (hev_pos i).le) _
  have hamgm := Real.geom_mean_le_arith_mean_weighted univ
    (fun _ : Fin n ↦ (1 : ℝ) / (n : ℝ)) ev
    (fun _ _ ↦ by positivity)
    (by simp [Finset.sum_const, Finset.card_univ])
    (fun i _ ↦ (hev_pos i).le)
  rw [hdet_eq, hgm, htr]
  calc ∏ i : Fin n, ev i ^ ((1 : ℝ) / (n : ℝ))
      ≤ ∑ i : Fin n, ((1 : ℝ) / (n : ℝ)) * ev i := hamgm
    _ = ((1 : ℝ) / (n : ℝ)) * ∑ i : Fin n, ev i := by rw [← Finset.mul_sum]
    _ = (∑ i : Fin n, ev i) / (n : ℝ) := by ring

/-- **Equality Characterization (`main.tex:187`)**: for a positive definite matrix `A`
(`n ≥ 1`), `kConditionNumber A = 1` if and only if `A = c • 1` for some `c > 0`. -/
theorem kConditionNumber_eq_one_iff {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) :
    kConditionNumber A = 1 ↔ ∃ c : ℝ, 0 < c ∧ A = c • 1 := by
  constructor
  · intro hk
    rw [kConditionNumber_def] at hk
    have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have hdet : 0 < A.det := hA.det_pos
    have hden_pos : 0 < A.det ^ ((1 : ℝ) / (n : ℝ)) := Real.rpow_pos_of_pos hdet _
    rw [div_eq_one_iff_eq hden_pos.ne'] at hk
    let ev : Fin n → ℝ := hA.isHermitian.eigenvalues
    have hev_pos : ∀ i : Fin n, 0 < ev i := fun i ↦ Matrix.PosDef.eigenvalues_pos hA i
    have htr : A.trace = ∑ i : Fin n, ev i := by
      simpa [ev] using hA.isHermitian.trace_eq_sum_eigenvalues
    have hdet_eq : A.det = ∏ i : Fin n, ev i := by
      simpa [ev] using hA.isHermitian.det_eq_prod_eigenvalues
    have hgm : (∏ i : Fin n, ev i) ^ ((1 : ℝ) / (n : ℝ)) =
        ∏ i : Fin n, ev i ^ ((1 : ℝ) / (n : ℝ)) :=
      prod_rpow_nonneg univ ev (fun i _ ↦ (hev_pos i).le) _
    have heq_amgm : ∏ i : Fin n, ev i ^ ((1 : ℝ) / (n : ℝ)) =
        ∑ i : Fin n, ((1 : ℝ) / (n : ℝ)) * ev i := by
      rw [← hgm, ← hdet_eq, ← hk, htr, ← Finset.mul_sum]
      ring
    have hall_eq := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos univ
      (fun _ : Fin n ↦ (1 : ℝ) / (n : ℝ)) ev
      (fun _ _ ↦ by positivity)
      (by simp [Finset.sum_const, Finset.card_univ])
      (fun i _ ↦ (hev_pos i).le)).mp heq_amgm
    let i₀ : Fin n := ⟨0, NeZero.pos n⟩
    refine ⟨ev i₀, hev_pos i₀, ?_⟩
    have hspec := hA.isHermitian.spectral_theorem
    have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) =
        ev i₀ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext a b
      by_cases hab : a = b
      · subst hab
        simp [Matrix.diagonal, ev, hall_eq a (mem_univ a) i₀ (mem_univ i₀)]
      · simp [Matrix.diagonal, hab]
    rw [hspec, hdiag, map_smul, map_one]
  · rintro ⟨c, hc, rfl⟩
    rw [kConditionNumber_smul (by simp) hc, kConditionNumber_one]

/-! ### 2. Logarithmic objective, gradient, and lower-triangular trace-inverse formula -/

/-- Logarithmic objective `Φ(X) = log((1/n) Tr(Xᵀ B X)) - (2/n) ∑ᵢ log |Xᵢᵢ| - (1/n) log det B`
from `main.tex:224` (meaningful for `n ≥ 1`; totalized to `0` at `n = 0`). -/
noncomputable def logKConditionObj {n : ℕ} (B X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.log ((Xᵀ * B * X).trace / (n : ℝ)) -
    (2 / (n : ℝ)) * ∑ i : Fin n, Real.log |X i i| -
    (1 / (n : ℝ)) * Real.log B.det

/-- Identity `log K(Xᵀ B X) = logKConditionObj B X` for positive definite `B` and nonsingular
lower triangular `X` (`main.tex:224`). -/
theorem log_kConditionNumber_conj_eq {n : ℕ} [NeZero n] {B X : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) (hX : X.IsLowerTriangular) (hXdiag : ∀ i : Fin n, X i i ≠ 0) :
    Real.log (kConditionNumber (Xᵀ * B * X)) = logKConditionObj B X := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hdetX : X.det = ∏ i : Fin n, X i i := Matrix.det_of_isLowerTriangular X hX
  have hunitX : IsUnit X := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hdetX]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hXdiag i
  have hinjX : Function.Injective X.mulVec := Matrix.mulVec_injective_of_isUnit hunitX
  have hconj_pos : (Xᵀ * B * X).PosDef := by
    simpa using Matrix.PosDef.conjTranspose_mul_mul_same hB hinjX
  have htr_pos : 0 < (Xᵀ * B * X).trace / (n : ℝ) := div_pos hconj_pos.trace_pos hn
  have hdet_conj : (Xᵀ * B * X).det = B.det * (∏ i : Fin n, |X i i|) ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetX]
    have hsq : (∏ i : Fin n, X i i) * B.det * ∏ i : Fin n, X i i =
        B.det * (∏ i : Fin n, X i i) ^ 2 := by ring
    rw [hsq, ← Finset.prod_pow, ← Finset.prod_pow]
    simp_rw [sq_abs]
  have hdetB_pos : 0 < B.det := hB.det_pos
  have hprod_pos : 0 < ∏ i : Fin n, |X i i| :=
    Finset.prod_pos fun i _ ↦ abs_pos.mpr (hXdiag i)
  have hdet_conj_pos : 0 < (Xᵀ * B * X).det := hconj_pos.det_pos
  rw [kConditionNumber_def, Real.log_div htr_pos.ne' (Real.rpow_pos_of_pos hdet_conj_pos _).ne',
    Real.log_rpow hdet_conj_pos, hdet_conj,
    Real.log_mul hdetB_pos.ne' (pow_pos hprod_pos 2).ne',
    Real.log_pow, Real.log_prod (fun i _ ↦ (abs_pos.mpr (hXdiag i)).ne'),
    logKConditionObj]
  push_cast
  ring

/-- For an invertible lower-triangular matrix `X`, `X⁻¹` is lower triangular with diagonal entries
`X⁻¹ i i = (X i i)⁻¹`, so `Tr(X⁻¹ * Matrix.single i j 1)` vanishes for strict lower-triangular
directions `j < i` and equals `(X i i)⁻¹` on diagonal directions `j = i`
(`main.tex:267–269`). -/
theorem trace_inv_mul_single_eq_of_isLowerTriangular {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsLowerTriangular) (hXdiag : ∀ k : Fin n, X k k ≠ 0) (i j : Fin n) (hji : j ≤ i) :
    (X⁻¹ * Matrix.single i j (1 : ℝ)).trace = if i = j then (X i i)⁻¹ else 0 := by
  have hdetX : X.det = ∏ k : Fin n, X k k := Matrix.det_of_isLowerTriangular X hX
  have hunitX : IsUnit X.det := isUnit_iff_ne_zero.mpr (by
    rw [hdetX]; exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ hXdiag k)
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun k : Fin n ↦ (X k k)⁻¹
  let Dinv : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun k : Fin n ↦ X k k
  let U : Matrix (Fin n) (Fin n) ℝ := D * Xᵀ
  have hU_unit : U.IsUpperUnitriangular := by
    rw [Matrix.isUpperUnitriangular_def]
    refine ⟨?_, fun k ↦ ?_⟩
    · intro a b hab
      have hba : X b a = 0 := hX hab
      simp [U, D, Matrix.diagonal_mul, Matrix.transpose_apply, hba]
    · simp [U, D, Matrix.diagonal_mul, Matrix.transpose_apply, inv_mul_cancel₀ (hXdiag k)]
  have hU_inv_tri : U⁻¹.IsUpperTriangular := hU_unit.inv.isUpperTriangular
  have hDinvD : Dinv * D = 1 := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp [Dinv, D, mul_inv_cancel₀ (hXdiag a)]
    · simp [Dinv, D, hab]
  have hDX : Dinv * U = Xᵀ := by
    rw [show U = D * Xᵀ from rfl, ← Matrix.mul_assoc, hDinvD, Matrix.one_mul]
  have hXT_inv_eq : (Xᵀ)⁻¹ = U⁻¹ * D := by
    apply Matrix.inv_eq_right_inv
    calc Xᵀ * (U⁻¹ * D) = (Dinv * U) * (U⁻¹ * D) := by rw [hDX]
      _ = Dinv * ((U * U⁻¹) * D) := by simp only [Matrix.mul_assoc]
      _ = Dinv * (1 * D) := by rw [Matrix.mul_nonsing_inv U hU_unit.isUnit_det]
      _ = 1 := by rw [Matrix.one_mul, hDinvD]
  have hinv_tri : X⁻¹.IsLowerTriangular := by
    intro a b hab
    have hlt : a < b := hab
    have hb : ((X⁻¹)ᵀ) b a = 0 := by
      rw [Matrix.transpose_nonsing_inv, hXT_inv_eq, Matrix.mul_diagonal]
      have hU0 : U⁻¹ b a = 0 := hU_inv_tri hlt
      rw [hU0, zero_mul]
    simpa [Matrix.transpose_apply] using hb
  have htr_entry : (X⁻¹ * Matrix.single i j (1 : ℝ)).trace = X⁻¹ j i := by
    rw [Matrix.trace]
    have hsingle : ∀ k : Fin n, (X⁻¹ * Matrix.single i j (1 : ℝ)).diag k =
        if k = j then X⁻¹ j i else 0 := by
      intro k
      simp only [Matrix.diag_apply, Matrix.mul_apply]
      by_cases hkj : k = j
      · subst hkj
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single i]
        · simp [Matrix.single]
        · intro a _ hai
          simp [Matrix.single, Ne.symm hai]
        · intro h; exact False.elim (h (Finset.mem_univ i))
      · simp only [hkj, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro a _
        simp [Matrix.single, Ne.symm hkj]
    have hsum : (∑ k : Fin n, (X⁻¹ * Matrix.single i j (1 : ℝ)).diag k) =
        ∑ k : Fin n, (if k = j then X⁻¹ j i else 0) :=
      Finset.sum_congr rfl fun k _ ↦ hsingle k
    rw [hsum, Finset.sum_ite_eq']
    simp
  rw [htr_entry]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hmul : (X⁻¹ * X) i i = 1 := by
      rw [Matrix.nonsing_inv_mul X hunitX, Matrix.one_apply_eq]
    rw [Matrix.mul_apply] at hmul
    have hsum : ∑ k : Fin n, X⁻¹ i k * X k i = X⁻¹ i i * X i i := by
      rw [Finset.sum_eq_single i]
      · intro k _ hki
        rcases lt_trichotomy k i with hlt | heq | hgt
        · rw [hX hlt, mul_zero]
        · exact False.elim (hki heq)
        · rw [hinv_tri hgt, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ i))
    rw [hsum] at hmul
    exact eq_inv_of_mul_eq_one_left hmul
  · simp only [hij, ↓reduceIte]
    have hji_lt : j < i := lt_of_le_of_ne hji (Ne.symm hij)
    exact hinv_tri hji_lt

/-- **Directional Derivative / Gradient Formula (`main.tex:248`)**:
Along `s ↦ X + s • Ψ` for symmetric `B`, positive definite `B`, and invertible `X`, the
derivative of `log K((X + s • Ψ)ᵀ B (X + s • Ψ))` at `s = 0` equals
`(2 / Tr(Xᵀ B X)) * Tr(Ψᵀ B X) - (2 / n) * Tr(X⁻¹ Ψ)`. -/
theorem hasDerivAt_logKConditionObj_line {n : ℕ} [NeZero n]
    {B X Ψ : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) (hX : IsUnit X) :
    HasDerivAt (fun s : ℝ ↦ Real.log (kConditionNumber ((X + s • Ψ)ᵀ * B * (X + s • Ψ))))
      ((2 / (Xᵀ * B * X).trace) * (Ψᵀ * B * X).trace - (2 / (n : ℝ)) * (X⁻¹ * Ψ).trace) 0 := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hinjX : Function.Injective X.mulVec := Matrix.mulVec_injective_of_isUnit hX
  have hconj_pos : (Xᵀ * B * X).PosDef := by
    simpa using Matrix.PosDef.conjTranspose_mul_mul_same hB hinjX
  have htr_pos : 0 < (Xᵀ * B * X).trace := hconj_pos.trace_pos
  let f : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ X + s • Ψ
  have hBsym : Bᵀ = B := Matrix.isHermitian_iff_isSelfAdjoint.mp hB.isHermitian
  have hquad_eq : ∀ s : ℝ, ((f s)ᵀ * B * (f s)).trace =
      (Xᵀ * B * X).trace + 2 * (Ψᵀ * B * X).trace * s + (Ψᵀ * B * Ψ).trace * s ^ 2 := by
    intro s
    have hcross : (Xᵀ * B * Ψ).trace = (Ψᵀ * B * X).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hBsym, Matrix.mul_assoc]
    have hmat : (X + s • Ψ)ᵀ * B * (X + s • Ψ) =
        Xᵀ * B * X + s • (Ψᵀ * B * X) + s • (Xᵀ * B * Ψ) + (s * s) • (Ψᵀ * B * Ψ) := by
      rw [Matrix.transpose_add, Matrix.transpose_smul]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
        smul_smul]
      abel
    rw [show f s = X + s • Ψ from rfl, hmat]
    simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hcross]
    ring
  have hnum_deriv : HasDerivAt (fun s : ℝ ↦ ((f s)ᵀ * B * (f s)).trace / (n : ℝ))
      ((2 * (Ψᵀ * B * X).trace) / (n : ℝ)) 0 := by
    simp_rw [hquad_eq]
    have hpoly : HasDerivAt
        (fun s : ℝ ↦ (Xᵀ * B * X).trace + 2 * (Ψᵀ * B * X).trace * s +
          (Ψᵀ * B * Ψ).trace * s ^ 2)
        (2 * (Ψᵀ * B * X).trace) 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (Xᵀ * B * X).trace + 2 * (Ψᵀ * B * X).trace * s)
          (0 + 2 * (Ψᵀ * B * X).trace * 1) 0 :=
        (hasDerivAt_const (0 : ℝ) _).add ((hasDerivAt_id (0 : ℝ)).const_mul _)
      have h2 : HasDerivAt (fun s : ℝ ↦ (Ψᵀ * B * Ψ).trace * s ^ 2)
          ((Ψᵀ * B * Ψ).trace * ((2 : ℕ) * (0 : ℝ) ^ (2 - 1))) 0 :=
        (hasDerivAt_pow 2 (0 : ℝ)).const_mul (Ψᵀ * B * Ψ).trace
      convert h1.add h2 using 1
      ring
    exact hpoly.div_const (n : ℝ)
  have hlog_num : HasDerivAt (fun s : ℝ ↦ Real.log (((f s)ᵀ * B * (f s)).trace / (n : ℝ)))
      ((2 / (Xᵀ * B * X).trace) * (Ψᵀ * B * X).trace) 0 := by
    have h0 : ((f 0)ᵀ * B * (f 0)).trace / (n : ℝ) ≠ 0 := by
      simp only [f, zero_smul, add_zero]
      exact (div_pos htr_pos hn).ne'
    have hcomp := (Real.hasDerivAt_log h0).comp 0 hnum_deriv
    have hval : (((f 0)ᵀ * B * (f 0)).trace / (n : ℝ))⁻¹ * ((2 * (Ψᵀ * B * X).trace) / (n : ℝ)) =
        (2 / (Xᵀ * B * X).trace) * (Ψᵀ * B * X).trace := by
      simp only [f, zero_smul, add_zero]
      have hn0 : (n : ℝ) ≠ 0 := hn.ne'
      have htr0 : (Xᵀ * B * X).trace ≠ 0 := htr_pos.ne'
      field_simp
    rwa [hval] at hcomp
  have hunitX_det : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX
  have hdetX_ne : X.det ≠ 0 := hunitX_det.ne_zero
  have hdet_deriv : HasDerivAt (fun s : ℝ ↦ (f s).det) (X.det * (X⁻¹ * Ψ).trace) 0 := by
    have hdet_factor : (fun s : ℝ ↦ (f s).det) =
        fun s : ℝ ↦ X.det * (1 + s • (X⁻¹ * Ψ)).det := by
      funext s
      have hmat : f s = X * (1 + s • (X⁻¹ * Ψ)) := by
        calc f s = X + s • Ψ := rfl
          _ = X * 1 + s • (1 * Ψ) := by rw [Matrix.mul_one, Matrix.one_mul]
          _ = X * 1 + s • ((X * X⁻¹) * Ψ) := by rw [Matrix.mul_nonsing_inv X hunitX_det]
          _ = X * 1 + X * (s • (X⁻¹ * Ψ)) := by rw [Matrix.mul_assoc, Matrix.mul_smul]
          _ = X * (1 + s • (X⁻¹ * Ψ)) := by rw [← Matrix.mul_add]
      rw [hmat, Matrix.det_mul]
    rw [hdet_factor]
    exact (Matrix.hasDerivAt_det_one_add_smul (X⁻¹ * Ψ)).const_mul X.det
  have hlog_det : HasDerivAt (fun s : ℝ ↦ (2 / (n : ℝ)) * Real.log |(f s).det|)
      ((2 / (n : ℝ)) * (X⁻¹ * Ψ).trace) 0 := by
    have h0 : (f 0).det ≠ 0 := by simpa [f] using hdetX_ne
    have habs := (hasDerivAt_abs h0).comp 0 hdet_deriv
    have hlog := (Real.hasDerivAt_log (abs_ne_zero.mpr h0)).comp 0 habs
    have hmul := hlog.const_mul (2 / (n : ℝ))
    have hval : (2 / (n : ℝ)) * (|(f 0).det|⁻¹ * ((SignType.sign (f 0).det : ℝ) *
        (X.det * (X⁻¹ * Ψ).trace))) = (2 / (n : ℝ)) * (X⁻¹ * Ψ).trace := by
      simp only [f, zero_smul, add_zero]
      rcases hdetX_ne.lt_or_gt with hneg | hpos
      · have hsgn : (SignType.sign X.det : ℝ) = -1 := by simp [sign_neg hneg]
        rw [abs_of_neg hneg, hsgn]
        field_simp
      · have hsgn : (SignType.sign X.det : ℝ) = 1 := by simp [sign_pos hpos]
        rw [abs_of_pos hpos, hsgn]
        field_simp
    rwa [hval] at hmul
  have hconst_deriv : HasDerivAt (fun _ : ℝ ↦ (1 / (n : ℝ)) * Real.log B.det) 0 0 :=
    hasDerivAt_const 0 _
  have hobj_deriv : HasDerivAt
      (fun s : ℝ ↦ Real.log (((f s)ᵀ * B * (f s)).trace / (n : ℝ)) -
        (2 / (n : ℝ)) * Real.log |(f s).det| - (1 / (n : ℝ)) * Real.log B.det)
      ((2 / (Xᵀ * B * X).trace) * (Ψᵀ * B * X).trace - (2 / (n : ℝ)) * (X⁻¹ * Ψ).trace) 0 := by
    convert (hlog_num.sub hlog_det).sub hconst_deriv using 1
    ring
  have heq_nhds : ∀ᶠ s in nhds (0 : ℝ),
      Real.log (kConditionNumber ((f s)ᵀ * B * (f s))) =
        Real.log (((f s)ᵀ * B * (f s)).trace / (n : ℝ)) -
          (2 / (n : ℝ)) * Real.log |(f s).det| - (1 / (n : ℝ)) * Real.log B.det := by
    have hdet_ev : ∀ᶠ s in nhds (0 : ℝ), (f s).det ≠ 0 :=
      hdet_deriv.continuousAt.eventually_ne (by simpa [f] using hdetX_ne)
    filter_upwards [hdet_ev] with s hs
    have hunit_s : IsUnit (f s) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hs)
    have hinj_s : Function.Injective (f s).mulVec := Matrix.mulVec_injective_of_isUnit hunit_s
    have hconj_s : ((f s)ᵀ * B * (f s)).PosDef := by
      simpa using Matrix.PosDef.conjTranspose_mul_mul_same hB hinj_s
    have htr_s : 0 < ((f s)ᵀ * B * (f s)).trace / (n : ℝ) := div_pos hconj_s.trace_pos hn
    have hdet_conj_s : ((f s)ᵀ * B * (f s)).det = B.det * |(f s).det| ^ 2 := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, sq_abs]
      ring
    have hdet_conj_pos_s : 0 < ((f s)ᵀ * B * (f s)).det := hconj_s.det_pos
    rw [kConditionNumber_def,
      Real.log_div htr_s.ne' (Real.rpow_pos_of_pos hdet_conj_pos_s _).ne',
      Real.log_rpow hdet_conj_pos_s, hdet_conj_s,
      Real.log_mul hB.det_pos.ne' (sq_pos_of_ne_zero (abs_ne_zero.mpr hs)).ne',
      Real.log_pow]
    push_cast
    ring
  exact hobj_deriv.congr_of_eventuallyEq heq_nhds

end Papers.arxiv_2502_01397
