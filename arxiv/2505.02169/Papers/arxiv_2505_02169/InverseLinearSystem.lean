module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav V. Kravchenko, "Spectral
   parameter power series for Zakharov-Shabat direct and inverse scattering problems",
   arXiv:2505.02169 (v1), https://arxiv.org/abs/2505.02169, DOI:
   https://doi.org/10.1002/mma.11205. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2505_02169.InverseScattering

/-!
# Section 5: Linear Algebraic System `A X = B` and Wronskian Diagnostic

Formalization of the linear algebraic inverse scattering system `(935)–(950)` and the Wronskian
diagnostic `(967)–(970)` from Section 5 of Vladislav V. Kravchenko, *Spectral parameter power
series for Zakharov-Shabat direct and inverse scattering problems* (`arXiv:2505.02169v1`), under
standard Lean axioms:

1. Coefficient vector `zsInverseCoeffVec`, matrix `zsInverseMatrix`, and RHS `zsInverseRHS`.
2. Row-by-row residual identities `zsInverseMatrix_mulVec_sub_rhs_cont` (for continuous-spectrum
   rows) and `zsInverseMatrix_mulVec_sub_rhs_disc` (for discrete-spectrum rows), plus pointwise
   discrete row convergence `tendsto_zsInverseMatrix_mulVec_sub_rhs_disc`.
3. Exact satisfaction `zsInverseMatrix_mulVec_qEx1_one` on the one-soliton potential `qEx1 1`.
4. Wronskian diagnostic `(967)–(970)` at `ρ = i / 2` (`wronskian_half_I_eq_scatteringA` and
   `deriv_wronskian_half_I_eq_zero`).
-/

public section

namespace Papers.arxiv_2505_02169

open MeasureTheory Filter Set Complex Finset
open scoped Matrix Topology

/-! ### 1. Linear algebraic system `A X = B` (`(935)–(950)`) -/

/-- Unknown coefficient vector `X(x) ∈ ℝ^{4(N+1)}` of `(939)–(942)` packed in blocks
`[Re b_0..N, Im b_0..N, Re a_0..N, Im a_0..N]`. -/
@[nolint defsWithUnderscore]
noncomputable def zsInverseCoeffVec (q : ℝ → ℝ) (x : ℝ) (N : ℕ) : Fin (4 * (N + 1)) → ℝ :=
  fun j ↦
    let blk := j.1 / (N + 1)
    let n := j.1 % (N + 1)
    if blk = 0 then (zsLeftSPPSCoeff q x n).re
    else if blk = 1 then (zsLeftSPPSCoeff q x n).im
    else if blk = 2 then (zsRightSPPSCoeff q x n).re
    else (zsRightSPPSCoeff q x n).im

theorem zsInverseCoeffVec_def : zsInverseCoeffVec = fun q x N j ↦
    let blk := j.1 / (N + 1)
    let n := j.1 % (N + 1)
    if blk = 0 then (zsLeftSPPSCoeff q x n).re
    else if blk = 1 then (zsLeftSPPSCoeff q x n).im
    else if blk = 2 then (zsRightSPPSCoeff q x n).re
    else (zsRightSPPSCoeff q x n).im := by rfl

@[simp] theorem zsInverseCoeffVec_apply (q : ℝ → ℝ) (x : ℝ) (N : ℕ) (j : Fin (4 * (N + 1))) :
    zsInverseCoeffVec q x N j =
      let blk := j.1 / (N + 1)
      let n := j.1 % (N + 1)
      if blk = 0 then (zsLeftSPPSCoeff q x n).re
      else if blk = 1 then (zsLeftSPPSCoeff q x n).im
      else if blk = 2 then (zsRightSPPSCoeff q x n).re
      else (zsRightSPPSCoeff q x n).im := by rfl

/-- Complex entry at row `row`, block `blk`, mode `n` of the linear inverse system `A X = B`. -/
@[nolint defsWithUnderscore]
noncomputable def zsInvMatrixComplexEntry (data : ScatteringData) {K M : ℕ}
    (rGrid : Fin K → ℝ) (eigPairs : Fin M → DiscreteEigenpair) (x : ℝ)
    (row blk n : ℕ) : ℂ :=
  if hrow : row < 4 * K then
    let r := rGrid ⟨row / 4, Nat.div_lt_of_lt_mul hrow⟩
    let z := Complex.cayleyUpperToDisk (r : ℂ)
    let tNeg := Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)) * (z + 1) * ((-1 : ℂ) ^ n * z ^ n)
    let tConj := Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)) *
      (star z + 1) * ((-1 : ℂ) ^ n * (star z) ^ n)
    let tPos := Complex.exp (Complex.I * (r : ℂ) * (x : ℂ)) * (z + 1) * ((-1 : ℂ) ^ n * z ^ n)
    if row % 4 < 2 then
      if blk = 0 then tNeg else if blk = 1 then 0
      else if blk = 2 then -(data.coeffA r * tConj) else data.coeffB r * tPos
    else
      if blk = 0 then 0 else if blk = 1 then tNeg
      else if blk = 2 then -(data.coeffB r * tPos) else -(data.coeffA r * tConj)
  else
    let mIdx := (row - 4 * K) / 4
    if hm : mIdx < M then
      let p := eigPairs ⟨mIdx, hm⟩
      let z := Complex.cayleyUpperToDisk p.eigenvalue
      let eNeg := Complex.exp (-Complex.I * p.eigenvalue * (x : ℂ)) *
        (z + 1) * ((-1 : ℂ) ^ n * z ^ n)
      let ePos := Complex.exp (Complex.I * p.eigenvalue * (x : ℂ)) *
        (z + 1) * ((-1 : ℂ) ^ n * z ^ n)
      if (row - 4 * K) % 4 < 2 then
        if blk = 0 then eNeg else if blk = 1 then 0 else if blk = 2 then 0 else p.norming * ePos
      else
        if blk = 0 then 0 else if blk = 1 then eNeg else if blk = 2 then -(p.norming * ePos) else 0
    else 0

/-- Complex right-hand side entry at row `row` of the linear inverse system `A X = B`. -/
@[nolint defsWithUnderscore]
noncomputable def zsInvRHSComplexEntry (data : ScatteringData) {K M : ℕ}
    (rGrid : Fin K → ℝ) (eigPairs : Fin M → DiscreteEigenpair) (x : ℝ) (row : ℕ) : ℂ :=
  if hrow : row < 4 * K then
    let r := rGrid ⟨row / 4, Nat.div_lt_of_lt_mul hrow⟩
    if row % 4 < 2 then (data.coeffA r - 1) * Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ))
    else data.coeffB r * Complex.exp (Complex.I * (r : ℂ) * (x : ℂ))
  else
    let mIdx := (row - 4 * K) / 4
    if hm : mIdx < M then
      let p := eigPairs ⟨mIdx, hm⟩
      if (row - 4 * K) % 4 < 2 then -Complex.exp (-Complex.I * p.eigenvalue * (x : ℂ))
      else p.norming * Complex.exp (Complex.I * p.eigenvalue * (x : ℂ))
    else 0

/-- Coefficient matrix `A(x) ∈ ℝ^{4(K+M) × 4(N+1)}` of the linear algebraic inverse scattering
system `(935)–(950)`: rows `0..4K-1` encode `Re/Im` parts of `(s1)–(s2)` on `rGrid`, and rows
`4K..4(K+M)-1` encode `Re/Im` parts of `(s3)–(s4)` on `eigPairs`. -/
@[nolint defsWithUnderscore]
noncomputable def zsInverseMatrix (data : ScatteringData) {K M : ℕ}
    (rGrid : Fin K → ℝ) (eigPairs : Fin M → DiscreteEigenpair) (N : ℕ) (x : ℝ) :
    Matrix (Fin (4 * (K + M))) (Fin (4 * (N + 1))) ℝ :=
  Matrix.of fun i j ↦
    let c := zsInvMatrixComplexEntry data rGrid eigPairs x i.1 (j.1 / (N + 1)) (j.1 % (N + 1))
    if i.1 % 2 = 0 then c.re else c.im

theorem zsInverseMatrix_def :
    zsInverseMatrix = fun (data : ScatteringData) {K M : ℕ} (rGrid : Fin K → ℝ)
        (eigPairs : Fin M → DiscreteEigenpair) (N : ℕ) (x : ℝ) ↦
      Matrix.of fun i j ↦
        let c := zsInvMatrixComplexEntry data rGrid eigPairs x i.1 (j.1 / (N + 1)) (j.1 % (N + 1))
        if i.1 % 2 = 0 then c.re else c.im := by rfl

@[simp] theorem zsInverseMatrix_apply (data : ScatteringData) {K M : ℕ}
    (rGrid : Fin K → ℝ) (eigPairs : Fin M → DiscreteEigenpair) (N : ℕ) (x : ℝ)
    (i : Fin (4 * (K + M))) (j : Fin (4 * (N + 1))) :
    zsInverseMatrix data rGrid eigPairs N x i j =
      let c := zsInvMatrixComplexEntry data rGrid eigPairs x i.1 (j.1 / (N + 1)) (j.1 % (N + 1))
      if i.1 % 2 = 0 then c.re else c.im := by rfl

/-- Right-hand side vector `B(x) ∈ ℝ^{4(K+M)}` of the linear algebraic inverse scattering system
`(935)–(950)`. -/
@[nolint defsWithUnderscore]
noncomputable def zsInverseRHS (data : ScatteringData) {K M : ℕ}
    (rGrid : Fin K → ℝ) (eigPairs : Fin M → DiscreteEigenpair) (x : ℝ) :
    Fin (4 * (K + M)) → ℝ :=
  fun i ↦
    let b := zsInvRHSComplexEntry data rGrid eigPairs x i.1
    if i.1 % 2 = 0 then b.re else b.im

theorem zsInverseRHS_def :
    zsInverseRHS = fun (data : ScatteringData) {K M : ℕ} (rGrid : Fin K → ℝ)
        (eigPairs : Fin M → DiscreteEigenpair) (x : ℝ) (i : Fin (4 * (K + M))) ↦
      let b := zsInvRHSComplexEntry data rGrid eigPairs x i.1
      if i.1 % 2 = 0 then b.re else b.im := by rfl

@[simp] theorem zsInverseRHS_apply (data : ScatteringData) {K M : ℕ}
    (rGrid : Fin K → ℝ) (eigPairs : Fin M → DiscreteEigenpair) (x : ℝ)
    (i : Fin (4 * (K + M))) :
    zsInverseRHS data rGrid eigPairs x i =
      let b := zsInvRHSComplexEntry data rGrid eigPairs x i.1
      if i.1 % 2 = 0 then b.re else b.im := by rfl

/-! ### 2. Row-by-row residual identities and discrete-row convergence -/

private lemma mulVec_row_eq_sum_blocks {K M : ℕ} (data : ScatteringData)
    (rGrid : Fin K → ℝ) (eigPairs : Fin M → DiscreteEigenpair) (q : ℝ → ℝ) (N : ℕ) (x : ℝ)
    (i : Fin (4 * (K + M))) :
    (zsInverseMatrix data rGrid eigPairs N x *ᵥ zsInverseCoeffVec q x N) i =
      let rowVal : ℕ → ℂ := fun n ↦
        zsInvMatrixComplexEntry data rGrid eigPairs x i.1 0 n * ((zsLeftSPPSCoeff q x n).re : ℂ) +
        zsInvMatrixComplexEntry data rGrid eigPairs x i.1 1 n * ((zsLeftSPPSCoeff q x n).im : ℂ) +
        zsInvMatrixComplexEntry data rGrid eigPairs x i.1 2 n * ((zsRightSPPSCoeff q x n).re : ℂ) +
        zsInvMatrixComplexEntry data rGrid eigPairs x i.1 3 n * ((zsRightSPPSCoeff q x n).im : ℂ)
      let S := ∑ n ∈ Finset.range (N + 1), rowVal n
      if i.1 % 2 = 0 then S.re else S.im := by
  have hsum : (zsInverseMatrix data rGrid eigPairs N x *ᵥ zsInverseCoeffVec q x N) i =
      ∑ p : Fin 4 × Fin (N + 1),
        zsInverseMatrix data rGrid eigPairs N x i (finProdFinEquiv p) *
          zsInverseCoeffVec q x N (finProdFinEquiv p) := by
    rw [Matrix.mulVec_apply, dotProduct]
    exact (Equiv.sum_comp (finProdFinEquiv (m := 4) (n := N + 1)) _).symm
  rw [hsum, Fintype.sum_prod_type, Fin.sum_univ_four]
  have hdiv : ∀ (b : Fin 4) (n : Fin (N + 1)),
      (finProdFinEquiv (b, n)).1 / (N + 1) = b.1 ∧ (finProdFinEquiv (b, n)).1 % (N + 1) = n.1 :=
    fun b n ↦ by
      have hval : (finProdFinEquiv (b, n)).1 = n.1 + (N + 1) * b.1 := rfl
      rw [hval, Nat.add_mul_div_left _ _ (Nat.succ_pos N), Nat.div_eq_of_lt n.2, zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt n.2]
      exact ⟨rfl, rfl⟩
  simp_rw [zsInverseMatrix_apply, zsInverseCoeffVec_apply]
  have hblk (b : Fin 4) (val : ℕ → ℝ) (hval : ∀ n : ℕ, (if b.1 = 0 then (zsLeftSPPSCoeff q x n).re
      else if b.1 = 1 then (zsLeftSPPSCoeff q x n).im
      else if b.1 = 2 then (zsRightSPPSCoeff q x n).re
      else (zsRightSPPSCoeff q x n).im) = val n) :
      (∑ n : Fin (N + 1),
        (if i.1 % 2 = 0 then
          (zsInvMatrixComplexEntry data rGrid eigPairs x i.1
            ((finProdFinEquiv (b, n)).1 / (N + 1)) ((finProdFinEquiv (b, n)).1 % (N + 1))).re
        else
          (zsInvMatrixComplexEntry data rGrid eigPairs x i.1
            ((finProdFinEquiv (b, n)).1 / (N + 1)) ((finProdFinEquiv (b, n)).1 % (N + 1))).im) *
        (let blk := (finProdFinEquiv (b, n)).1 / (N + 1)
         let m := (finProdFinEquiv (b, n)).1 % (N + 1)
         if blk = 0 then (zsLeftSPPSCoeff q x m).re
         else if blk = 1 then (zsLeftSPPSCoeff q x m).im
         else if blk = 2 then (zsRightSPPSCoeff q x m).re
         else (zsRightSPPSCoeff q x m).im)) =
      if i.1 % 2 = 0 then
        (∑ n ∈ Finset.range (N + 1),
          zsInvMatrixComplexEntry data rGrid eigPairs x i.1 b.1 n * (val n : ℂ)).re
      else
        (∑ n ∈ Finset.range (N + 1),
          zsInvMatrixComplexEntry data rGrid eigPairs x i.1 b.1 n * (val n : ℂ)).im := by
    have hpt : ∀ n : Fin (N + 1),
        (if i.1 % 2 = 0 then
          (zsInvMatrixComplexEntry data rGrid eigPairs x i.1
            ((finProdFinEquiv (b, n)).1 / (N + 1)) ((finProdFinEquiv (b, n)).1 % (N + 1))).re
        else
          (zsInvMatrixComplexEntry data rGrid eigPairs x i.1
            ((finProdFinEquiv (b, n)).1 / (N + 1)) ((finProdFinEquiv (b, n)).1 % (N + 1))).im) *
        (let blk := (finProdFinEquiv (b, n)).1 / (N + 1)
         let m := (finProdFinEquiv (b, n)).1 % (N + 1)
         if blk = 0 then (zsLeftSPPSCoeff q x m).re
         else if blk = 1 then (zsLeftSPPSCoeff q x m).im
         else if blk = 2 then (zsRightSPPSCoeff q x m).re
         else (zsRightSPPSCoeff q x m).im) =
        if i.1 % 2 = 0 then
          (zsInvMatrixComplexEntry data rGrid eigPairs x i.1 b.1 n.1 * (val n.1 : ℂ)).re
        else
          (zsInvMatrixComplexEntry data rGrid eigPairs x i.1 b.1 n.1 * (val n.1 : ℂ)).im := by
      intro n; obtain ⟨hd, hm⟩ := hdiv b n; dsimp only; rw [hd, hm, hval n.1]
      split_ifs <;> simp [Complex.ofReal_re, Complex.ofReal_im]
    simp_rw [hpt]
    by_cases he : i.1 % 2 = 0
    · simp only [ite_eq_left he, Complex.re_sum]
      exact Fin.sum_univ_eq_sum_range (fun m ↦
        (zsInvMatrixComplexEntry data rGrid eigPairs x i.1 b.1 m * (val m : ℂ)).re) (N + 1)
    · simp only [ite_eq_right he, Complex.im_sum]
      exact Fin.sum_univ_eq_sum_range (fun m ↦
        (zsInvMatrixComplexEntry data rGrid eigPairs x i.1 b.1 m * (val m : ℂ)).im) (N + 1)
  rw [hblk 0 (fun n ↦ (zsLeftSPPSCoeff q x n).re) (fun _ ↦ rfl),
    hblk 1 (fun n ↦ (zsLeftSPPSCoeff q x n).im) (fun _ ↦ rfl),
    hblk 2 (fun n ↦ (zsRightSPPSCoeff q x n).re) (fun _ ↦ rfl),
    hblk 3 (fun n ↦ (zsRightSPPSCoeff q x n).im) (fun _ ↦ rfl)]
  split_ifs <;> simp [Finset.sum_add_distrib, Complex.re_sum, Complex.im_sum]

private lemma zsInvMatrixComplexEntry_cont_lt {K M : ℕ} (data : ScatteringData) (rGrid : Fin K → ℝ)
    (eigPairs : Fin M → DiscreteEigenpair) (x : ℝ) (k : Fin K) {off : ℕ} (hoff : off < 2)
    (n : ℕ) :
    let r := rGrid k
    let z := Complex.cayleyUpperToDisk (r : ℂ)
    let tNeg := Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)) * (z + 1) * ((-1 : ℂ) ^ n * z ^ n)
    let tConj := Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)) *
      (star z + 1) * ((-1 : ℂ) ^ n * (star z) ^ n)
    let tPos := Complex.exp (Complex.I * (r : ℂ) * (x : ℂ)) * (z + 1) * ((-1 : ℂ) ^ n * z ^ n)
    zsInvMatrixComplexEntry data rGrid eigPairs x (4 * k.1 + off) 0 n = tNeg ∧
    zsInvMatrixComplexEntry data rGrid eigPairs x (4 * k.1 + off) 1 n = 0 ∧
    zsInvMatrixComplexEntry data rGrid eigPairs x (4 * k.1 + off) 2 n = -(data.coeffA r * tConj) ∧
    zsInvMatrixComplexEntry data rGrid eigPairs x (4 * k.1 + off) 3 n = data.coeffB r * tPos := by
  have hlt : 4 * k.1 + off < 4 * K := by omega
  have hd : (4 * k.1 + off) / 4 = k.1 := by omega
  have hk_eq : (⟨(4 * k.1 + off) / 4, Nat.div_lt_of_lt_mul hlt⟩ : Fin K) = k := Fin.ext hd
  have hmod : (4 * k.1 + off) % 4 < 2 := by omega
  simp only [zsInvMatrixComplexEntry, dite_eq_left hlt, hk_eq, ite_eq_left hmod]
  refine ⟨by simp, by simp, by simp, by simp⟩

private lemma zsInvMatrixComplexEntry_cont_ge {K M : ℕ} (data : ScatteringData) (rGrid : Fin K → ℝ)
    (eigPairs : Fin M → DiscreteEigenpair) (x : ℝ) (k : Fin K) {off : ℕ}
    (hoff1 : 2 ≤ off) (hoff2 : off < 4) (n : ℕ) :
    let r := rGrid k
    let z := Complex.cayleyUpperToDisk (r : ℂ)
    let tNeg := Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)) * (z + 1) * ((-1 : ℂ) ^ n * z ^ n)
    let tConj := Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)) *
      (star z + 1) * ((-1 : ℂ) ^ n * (star z) ^ n)
    let tPos := Complex.exp (Complex.I * (r : ℂ) * (x : ℂ)) * (z + 1) * ((-1 : ℂ) ^ n * z ^ n)
    zsInvMatrixComplexEntry data rGrid eigPairs x (4 * k.1 + off) 0 n = 0 ∧
    zsInvMatrixComplexEntry data rGrid eigPairs x (4 * k.1 + off) 1 n = tNeg ∧
    zsInvMatrixComplexEntry data rGrid eigPairs x (4 * k.1 + off) 2 n = -(data.coeffB r * tPos) ∧
    zsInvMatrixComplexEntry data rGrid eigPairs x (4 * k.1 + off) 3 n =
      -(data.coeffA r * tConj) := by
  have hlt : 4 * k.1 + off < 4 * K := by omega
  have hd : (4 * k.1 + off) / 4 = k.1 := by omega
  have hk_eq : (⟨(4 * k.1 + off) / 4, Nat.div_lt_of_lt_mul hlt⟩ : Fin K) = k := Fin.ext hd
  have hnlt : ¬((4 * k.1 + off) % 4 < 2) := by omega
  simp only [zsInvMatrixComplexEntry, dite_eq_left hlt, hk_eq, ite_eq_right hnlt]
  refine ⟨by simp, by simp, by simp, by simp⟩

private lemma zsInvRHSComplexEntry_cont {K M : ℕ} (data : ScatteringData) (rGrid : Fin K → ℝ)
    (eigPairs : Fin M → DiscreteEigenpair) (x : ℝ) (k : Fin K) {off : ℕ} (hoff : off < 4) :
    (off < 2 → zsInvRHSComplexEntry data rGrid eigPairs x (4 * k.1 + off) =
      (data.coeffA (rGrid k) - 1) * Complex.exp (-Complex.I * (rGrid k : ℂ) * (x : ℂ))) ∧
    (2 ≤ off → zsInvRHSComplexEntry data rGrid eigPairs x (4 * k.1 + off) =
      data.coeffB (rGrid k) * Complex.exp (Complex.I * (rGrid k : ℂ) * (x : ℂ))) := by
  have hlt : 4 * k.1 + off < 4 * K := by omega
  have hd : (4 * k.1 + off) / 4 = k.1 := by omega
  have hk_eq : (⟨(4 * k.1 + off) / 4, Nat.div_lt_of_lt_mul hlt⟩ : Fin K) = k := Fin.ext hd
  constructor
  · intro h2; have hm : (4 * k.1 + off) % 4 < 2 := by omega
    simp only [zsInvRHSComplexEntry, dite_eq_left hlt, hk_eq, ite_eq_left hm]
  · intro h2; have hm : ¬((4 * k.1 + off) % 4 < 2) := by omega
    simp only [zsInvRHSComplexEntry, dite_eq_left hlt, hk_eq, ite_eq_right hm]

private lemma zsInvMatrixComplexEntry_disc_lt {K M : ℕ} (data : ScatteringData) (rGrid : Fin K → ℝ)
    (eigPairs : Fin M → DiscreteEigenpair) (x : ℝ) (m : Fin M) {off : ℕ} (hoff : off < 2)
    (n : ℕ) :
    let p := eigPairs m
    let z := Complex.cayleyUpperToDisk p.eigenvalue
    let eNeg := Complex.exp (-Complex.I * p.eigenvalue * (x : ℂ)) * (z + 1) * ((-1 : ℂ) ^ n * z ^ n)
    let ePos := Complex.exp (Complex.I * p.eigenvalue * (x : ℂ)) * (z + 1) * ((-1 : ℂ) ^ n * z ^ n)
    zsInvMatrixComplexEntry data rGrid eigPairs x (4 * K + 4 * m.1 + off) 0 n = eNeg ∧
    zsInvMatrixComplexEntry data rGrid eigPairs x (4 * K + 4 * m.1 + off) 1 n = 0 ∧
    zsInvMatrixComplexEntry data rGrid eigPairs x (4 * K + 4 * m.1 + off) 2 n = 0 ∧
    zsInvMatrixComplexEntry data rGrid eigPairs x (4 * K + 4 * m.1 + off) 3 n =
      p.norming * ePos := by
  have hnlt : ¬(4 * K + 4 * m.1 + off < 4 * K) := by omega
  have hd : (4 * K + 4 * m.1 + off - 4 * K) / 4 = m.1 := by omega
  have hm_lt : (4 * K + 4 * m.1 + off - 4 * K) / 4 < M := by rw [hd]; exact m.2
  have hm_eq : (⟨(4 * K + 4 * m.1 + off - 4 * K) / 4, hm_lt⟩ : Fin M) = m := Fin.ext hd
  have hmod : (4 * K + 4 * m.1 + off - 4 * K) % 4 < 2 := by omega
  simp only [zsInvMatrixComplexEntry, dite_eq_right hnlt, dite_eq_left hm_lt, hm_eq,
    ite_eq_left hmod]
  refine ⟨by simp, by simp, by simp, by simp⟩

private lemma zsInvMatrixComplexEntry_disc_ge {K M : ℕ} (data : ScatteringData) (rGrid : Fin K → ℝ)
    (eigPairs : Fin M → DiscreteEigenpair) (x : ℝ) (m : Fin M) {off : ℕ}
    (hoff1 : 2 ≤ off) (hoff2 : off < 4) (n : ℕ) :
    let p := eigPairs m
    let z := Complex.cayleyUpperToDisk p.eigenvalue
    let eNeg := Complex.exp (-Complex.I * p.eigenvalue * (x : ℂ)) * (z + 1) * ((-1 : ℂ) ^ n * z ^ n)
    let ePos := Complex.exp (Complex.I * p.eigenvalue * (x : ℂ)) * (z + 1) * ((-1 : ℂ) ^ n * z ^ n)
    zsInvMatrixComplexEntry data rGrid eigPairs x (4 * K + 4 * m.1 + off) 0 n = 0 ∧
    zsInvMatrixComplexEntry data rGrid eigPairs x (4 * K + 4 * m.1 + off) 1 n = eNeg ∧
    zsInvMatrixComplexEntry data rGrid eigPairs x (4 * K + 4 * m.1 + off) 2 n =
      -(p.norming * ePos) ∧
    zsInvMatrixComplexEntry data rGrid eigPairs x (4 * K + 4 * m.1 + off) 3 n = 0 := by
  have hnlt : ¬(4 * K + 4 * m.1 + off < 4 * K) := by omega
  have hd : (4 * K + 4 * m.1 + off - 4 * K) / 4 = m.1 := by omega
  have hm_lt : (4 * K + 4 * m.1 + off - 4 * K) / 4 < M := by rw [hd]; exact m.2
  have hm_eq : (⟨(4 * K + 4 * m.1 + off - 4 * K) / 4, hm_lt⟩ : Fin M) = m := Fin.ext hd
  have hmod : ¬((4 * K + 4 * m.1 + off - 4 * K) % 4 < 2) := by omega
  simp only [zsInvMatrixComplexEntry, dite_eq_right hnlt, dite_eq_left hm_lt, hm_eq,
    ite_eq_right hmod]
  refine ⟨by simp, by simp, by simp, by simp⟩

private lemma zsInvRHSComplexEntry_disc {K M : ℕ} (data : ScatteringData) (rGrid : Fin K → ℝ)
    (eigPairs : Fin M → DiscreteEigenpair) (x : ℝ) (m : Fin M) {off : ℕ} (hoff : off < 4) :
    (off < 2 → zsInvRHSComplexEntry data rGrid eigPairs x (4 * K + 4 * m.1 + off) =
      -Complex.exp (-Complex.I * (eigPairs m).eigenvalue * (x : ℂ))) ∧
    (2 ≤ off → zsInvRHSComplexEntry data rGrid eigPairs x (4 * K + 4 * m.1 + off) =
      (eigPairs m).norming * Complex.exp (Complex.I * (eigPairs m).eigenvalue * (x : ℂ))) := by
  have hnlt : ¬(4 * K + 4 * m.1 + off < 4 * K) := by omega
  have hd : (4 * K + 4 * m.1 + off - 4 * K) / 4 = m.1 := by omega
  have hm_lt : (4 * K + 4 * m.1 + off - 4 * K) / 4 < M := by rw [hd]; exact m.2
  have hm_eq : (⟨(4 * K + 4 * m.1 + off - 4 * K) / 4, hm_lt⟩ : Fin M) = m := Fin.ext hd
  constructor
  · intro h2; have hm : (4 * K + 4 * m.1 + off - 4 * K) % 4 < 2 := by omega
    simp only [zsInvRHSComplexEntry, dite_eq_right hnlt, dite_eq_left hm_lt, hm_eq, ite_eq_left hm]
  · intro h2; have hm : ¬((4 * K + 4 * m.1 + off - 4 * K) % 4 < 2) := by omega
    simp only [zsInvRHSComplexEntry, dite_eq_right hnlt, dite_eq_left hm_lt, hm_eq,
      ite_eq_right hm]

/-- Row-by-row identity for continuous-spectrum rows `0..4K-1` of `A X - B`: for `k : Fin K`,
rows `4k, 4k+1, 4k+2, 4k+3` equal the real and imaginary parts of the truncated `(s1)` and `(s2)`
residuals at `rGrid k`. -/
theorem zsInverseMatrix_mulVec_sub_rhs_cont {q : ℝ → ℝ} (data : ScatteringData)
    (hA : ∀ r : ℝ, data.coeffA r = scatteringA q r)
    (hB : ∀ r : ℝ, data.coeffB r = scatteringB q r)
    {K M : ℕ} (rGrid : Fin K → ℝ) (eigPairs : Fin M → DiscreteEigenpair)
    (N : ℕ) (x : ℝ) (k : Fin K) :
    let v := zsInverseMatrix data rGrid eigPairs N x *ᵥ zsInverseCoeffVec q x N -
      zsInverseRHS data rGrid eigPairs x
    let r := rGrid k
    let res1 := zsInvEq1LHS q x N r -
      (scatteringA q r - 1) * Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ))
    let res2 := zsInvEq2LHS q x N r -
      scatteringB q r * Complex.exp (Complex.I * (r : ℂ) * (x : ℂ))
    v ⟨4 * k.1, by omega⟩ = res1.re ∧
    v ⟨4 * k.1 + 1, by omega⟩ = res1.im ∧
    v ⟨4 * k.1 + 2, by omega⟩ = res2.re ∧
    v ⟨4 * k.1 + 3, by omega⟩ = res2.im := by
  have hsum_eq1 : ∀ {off : ℕ}, off < 2 → (∑ n ∈ Finset.range (N + 1),
      (zsInvMatrixComplexEntry data rGrid eigPairs x (4 * k.1 + off) 0 n *
          ((zsLeftSPPSCoeff q x n).re : ℂ) +
        zsInvMatrixComplexEntry data rGrid eigPairs x (4 * k.1 + off) 1 n *
          ((zsLeftSPPSCoeff q x n).im : ℂ) +
        zsInvMatrixComplexEntry data rGrid eigPairs x (4 * k.1 + off) 2 n *
          ((zsRightSPPSCoeff q x n).re : ℂ) +
        zsInvMatrixComplexEntry data rGrid eigPairs x (4 * k.1 + off) 3 n *
          ((zsRightSPPSCoeff q x n).im : ℂ))) = zsInvEq1LHS q x N (rGrid k) :=
    fun {off} hoff ↦ by
    have hc : ∀ n ∈ Finset.range (N + 1),
        zsInvMatrixComplexEntry data rGrid eigPairs x (4 * k.1 + off) 0 n *
            ((zsLeftSPPSCoeff q x n).re : ℂ) +
          zsInvMatrixComplexEntry data rGrid eigPairs x (4 * k.1 + off) 1 n *
            ((zsLeftSPPSCoeff q x n).im : ℂ) +
          zsInvMatrixComplexEntry data rGrid eigPairs x (4 * k.1 + off) 2 n *
            ((zsRightSPPSCoeff q x n).re : ℂ) +
          zsInvMatrixComplexEntry data rGrid eigPairs x (4 * k.1 + off) 3 n *
            ((zsRightSPPSCoeff q x n).im : ℂ) =
        Complex.exp (-Complex.I * (rGrid k : ℂ) * (x : ℂ)) *
            (Complex.cayleyUpperToDisk (rGrid k : ℂ) + 1) *
            ((-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk (rGrid k : ℂ)) ^ n *
              ((zsLeftSPPSCoeff q x n).re : ℂ)) -
          scatteringA q (rGrid k) * Complex.exp (-Complex.I * (rGrid k : ℂ) * (x : ℂ)) *
            (star (Complex.cayleyUpperToDisk (rGrid k : ℂ)) + 1) *
            ((-1 : ℂ) ^ n * (star (Complex.cayleyUpperToDisk (rGrid k : ℂ))) ^ n *
              ((zsRightSPPSCoeff q x n).re : ℂ)) +
          scatteringB q (rGrid k) * Complex.exp (Complex.I * (rGrid k : ℂ) * (x : ℂ)) *
            (Complex.cayleyUpperToDisk (rGrid k : ℂ) + 1) *
            ((-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk (rGrid k : ℂ)) ^ n *
              ((zsRightSPPSCoeff q x n).im : ℂ)) := fun n _ ↦ by
      obtain ⟨h0, h1, h2, h3⟩ := zsInvMatrixComplexEntry_cont_lt data rGrid eigPairs x k hoff n
      rw [h0, h1, h2, h3, hA, hB]; ring
    rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      zsInvEq1LHS_apply]
    simp only [Finset.mul_sum]
  have hsum_eq2 : ∀ {off : ℕ}, 2 ≤ off → off < 4 → (∑ n ∈ Finset.range (N + 1),
      (zsInvMatrixComplexEntry data rGrid eigPairs x (4 * k.1 + off) 0 n *
          ((zsLeftSPPSCoeff q x n).re : ℂ) +
        zsInvMatrixComplexEntry data rGrid eigPairs x (4 * k.1 + off) 1 n *
          ((zsLeftSPPSCoeff q x n).im : ℂ) +
        zsInvMatrixComplexEntry data rGrid eigPairs x (4 * k.1 + off) 2 n *
          ((zsRightSPPSCoeff q x n).re : ℂ) +
        zsInvMatrixComplexEntry data rGrid eigPairs x (4 * k.1 + off) 3 n *
          ((zsRightSPPSCoeff q x n).im : ℂ))) = zsInvEq2LHS q x N (rGrid k) :=
    fun {off} hoff1 hoff2 ↦ by
    have hc : ∀ n ∈ Finset.range (N + 1),
        zsInvMatrixComplexEntry data rGrid eigPairs x (4 * k.1 + off) 0 n *
            ((zsLeftSPPSCoeff q x n).re : ℂ) +
          zsInvMatrixComplexEntry data rGrid eigPairs x (4 * k.1 + off) 1 n *
            ((zsLeftSPPSCoeff q x n).im : ℂ) +
          zsInvMatrixComplexEntry data rGrid eigPairs x (4 * k.1 + off) 2 n *
            ((zsRightSPPSCoeff q x n).re : ℂ) +
          zsInvMatrixComplexEntry data rGrid eigPairs x (4 * k.1 + off) 3 n *
            ((zsRightSPPSCoeff q x n).im : ℂ) =
        Complex.exp (-Complex.I * (rGrid k : ℂ) * (x : ℂ)) *
            (Complex.cayleyUpperToDisk (rGrid k : ℂ) + 1) *
            ((-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk (rGrid k : ℂ)) ^ n *
              ((zsLeftSPPSCoeff q x n).im : ℂ)) -
          scatteringB q (rGrid k) * Complex.exp (Complex.I * (rGrid k : ℂ) * (x : ℂ)) *
            (Complex.cayleyUpperToDisk (rGrid k : ℂ) + 1) *
            ((-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk (rGrid k : ℂ)) ^ n *
              ((zsRightSPPSCoeff q x n).re : ℂ)) -
          scatteringA q (rGrid k) * Complex.exp (-Complex.I * (rGrid k : ℂ) * (x : ℂ)) *
            (star (Complex.cayleyUpperToDisk (rGrid k : ℂ)) + 1) *
            ((-1 : ℂ) ^ n * (star (Complex.cayleyUpperToDisk (rGrid k : ℂ))) ^ n *
              ((zsRightSPPSCoeff q x n).im : ℂ)) := fun n _ ↦ by
      obtain ⟨h0, h1, h2, h3⟩ :=
        zsInvMatrixComplexEntry_cont_ge data rGrid eigPairs x k hoff1 hoff2 n
      rw [h0, h1, h2, h3, hA, hB]; ring
    rw [Finset.sum_congr rfl hc, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      zsInvEq2LHS_apply]
    simp only [Finset.mul_sum]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Pi.sub_apply, mulVec_row_eq_sum_blocks, zsInverseRHS_apply]; dsimp only
    have hs := hsum_eq1 (off := 0) (by norm_num)
    have hr := (zsInvRHSComplexEntry_cont data rGrid eigPairs x k (off := 0) (by norm_num)).1
      (by norm_num)
    simp only [Nat.add_zero] at hs hr
    rw [ite_eq_left (by omega), ite_eq_left (by omega), hs, hr, hA, Complex.sub_re]
  · rw [Pi.sub_apply, mulVec_row_eq_sum_blocks, zsInverseRHS_apply]; dsimp only
    have hs := hsum_eq1 (off := 1) (by norm_num)
    have hr := (zsInvRHSComplexEntry_cont data rGrid eigPairs x k (off := 1) (by norm_num)).1
      (by norm_num)
    rw [ite_eq_right (by omega), ite_eq_right (by omega), hs, hr, hA, Complex.sub_im]
  · rw [Pi.sub_apply, mulVec_row_eq_sum_blocks, zsInverseRHS_apply]; dsimp only
    have hs := hsum_eq2 (off := 2) (by norm_num) (by norm_num)
    have hr := (zsInvRHSComplexEntry_cont data rGrid eigPairs x k (off := 2) (by norm_num)).2
      (by norm_num)
    rw [ite_eq_left (by omega), ite_eq_left (by omega), hs, hr, hB, Complex.sub_re]
  · rw [Pi.sub_apply, mulVec_row_eq_sum_blocks, zsInverseRHS_apply]; dsimp only
    have hs := hsum_eq2 (off := 3) (by norm_num) (by norm_num)
    have hr := (zsInvRHSComplexEntry_cont data rGrid eigPairs x k (off := 3) (by norm_num)).2
      (by norm_num)
    rw [ite_eq_right (by omega), ite_eq_right (by omega), hs, hr, hB, Complex.sub_im]

/-- Row-by-row identity for discrete-spectrum rows `4K..4(K+M)-1` of `A X - B`: for `m : Fin M`,
rows `4K+4m, 4K+4m+1, 4K+4m+2, 4K+4m+3` equal the real and imaginary parts of the truncated `(s3)`
and `(s4)` residuals at `eigPairs m`. -/
theorem zsInverseMatrix_mulVec_sub_rhs_disc {q : ℝ → ℝ} (data : ScatteringData)
    {K M : ℕ} (rGrid : Fin K → ℝ) (eigPairs : Fin M → DiscreteEigenpair)
    (N : ℕ) (x : ℝ) (m : Fin M) :
    let v := zsInverseMatrix data rGrid eigPairs N x *ᵥ zsInverseCoeffVec q x N -
      zsInverseRHS data rGrid eigPairs x
    let p := eigPairs m
    let res3 := zsInvEq3LHS q p x N - (-Complex.exp (-Complex.I * p.eigenvalue * (x : ℂ)))
    let res4 := zsInvEq4LHS q p x N - p.norming * Complex.exp (Complex.I * p.eigenvalue * (x : ℂ))
    v ⟨4 * K + 4 * m.1, by omega⟩ = res3.re ∧
    v ⟨4 * K + 4 * m.1 + 1, by omega⟩ = res3.im ∧
    v ⟨4 * K + 4 * m.1 + 2, by omega⟩ = res4.re ∧
    v ⟨4 * K + 4 * m.1 + 3, by omega⟩ = res4.im := by
  have hsum_eq3 : ∀ {off : ℕ}, off < 2 → (∑ n ∈ Finset.range (N + 1),
      (zsInvMatrixComplexEntry data rGrid eigPairs x (4 * K + 4 * m.1 + off) 0 n *
          ((zsLeftSPPSCoeff q x n).re : ℂ) +
        zsInvMatrixComplexEntry data rGrid eigPairs x (4 * K + 4 * m.1 + off) 1 n *
          ((zsLeftSPPSCoeff q x n).im : ℂ) +
        zsInvMatrixComplexEntry data rGrid eigPairs x (4 * K + 4 * m.1 + off) 2 n *
          ((zsRightSPPSCoeff q x n).re : ℂ) +
        zsInvMatrixComplexEntry data rGrid eigPairs x (4 * K + 4 * m.1 + off) 3 n *
          ((zsRightSPPSCoeff q x n).im : ℂ))) = zsInvEq3LHS q (eigPairs m) x N :=
    fun {off} hoff ↦ by
    have hc : ∀ n ∈ Finset.range (N + 1),
        zsInvMatrixComplexEntry data rGrid eigPairs x (4 * K + 4 * m.1 + off) 0 n *
            ((zsLeftSPPSCoeff q x n).re : ℂ) +
          zsInvMatrixComplexEntry data rGrid eigPairs x (4 * K + 4 * m.1 + off) 1 n *
            ((zsLeftSPPSCoeff q x n).im : ℂ) +
          zsInvMatrixComplexEntry data rGrid eigPairs x (4 * K + 4 * m.1 + off) 2 n *
            ((zsRightSPPSCoeff q x n).re : ℂ) +
          zsInvMatrixComplexEntry data rGrid eigPairs x (4 * K + 4 * m.1 + off) 3 n *
            ((zsRightSPPSCoeff q x n).im : ℂ) =
        Complex.exp (-Complex.I * (eigPairs m).eigenvalue * (x : ℂ)) *
            (Complex.cayleyUpperToDisk (eigPairs m).eigenvalue + 1) *
            ((-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk (eigPairs m).eigenvalue) ^ n *
              ((zsLeftSPPSCoeff q x n).re : ℂ)) +
          (eigPairs m).norming * Complex.exp (Complex.I * (eigPairs m).eigenvalue * (x : ℂ)) *
            (Complex.cayleyUpperToDisk (eigPairs m).eigenvalue + 1) *
            ((-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk (eigPairs m).eigenvalue) ^ n *
              ((zsRightSPPSCoeff q x n).im : ℂ)) := fun n _ ↦ by
      obtain ⟨h0, h1, h2, h3⟩ := zsInvMatrixComplexEntry_disc_lt data rGrid eigPairs x m hoff n
      rw [h0, h1, h2, h3]; ring
    rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib, zsInvEq3LHS_apply]
    simp only [Finset.mul_sum]
  have hsum_eq4 : ∀ {off : ℕ}, 2 ≤ off → off < 4 → (∑ n ∈ Finset.range (N + 1),
      (zsInvMatrixComplexEntry data rGrid eigPairs x (4 * K + 4 * m.1 + off) 0 n *
          ((zsLeftSPPSCoeff q x n).re : ℂ) +
        zsInvMatrixComplexEntry data rGrid eigPairs x (4 * K + 4 * m.1 + off) 1 n *
          ((zsLeftSPPSCoeff q x n).im : ℂ) +
        zsInvMatrixComplexEntry data rGrid eigPairs x (4 * K + 4 * m.1 + off) 2 n *
          ((zsRightSPPSCoeff q x n).re : ℂ) +
        zsInvMatrixComplexEntry data rGrid eigPairs x (4 * K + 4 * m.1 + off) 3 n *
          ((zsRightSPPSCoeff q x n).im : ℂ))) = zsInvEq4LHS q (eigPairs m) x N :=
    fun {off} hoff1 hoff2 ↦ by
    have hc : ∀ n ∈ Finset.range (N + 1),
        zsInvMatrixComplexEntry data rGrid eigPairs x (4 * K + 4 * m.1 + off) 0 n *
            ((zsLeftSPPSCoeff q x n).re : ℂ) +
          zsInvMatrixComplexEntry data rGrid eigPairs x (4 * K + 4 * m.1 + off) 1 n *
            ((zsLeftSPPSCoeff q x n).im : ℂ) +
          zsInvMatrixComplexEntry data rGrid eigPairs x (4 * K + 4 * m.1 + off) 2 n *
            ((zsRightSPPSCoeff q x n).re : ℂ) +
          zsInvMatrixComplexEntry data rGrid eigPairs x (4 * K + 4 * m.1 + off) 3 n *
            ((zsRightSPPSCoeff q x n).im : ℂ) =
        Complex.exp (-Complex.I * (eigPairs m).eigenvalue * (x : ℂ)) *
            (Complex.cayleyUpperToDisk (eigPairs m).eigenvalue + 1) *
            ((-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk (eigPairs m).eigenvalue) ^ n *
              ((zsLeftSPPSCoeff q x n).im : ℂ)) -
          (eigPairs m).norming * Complex.exp (Complex.I * (eigPairs m).eigenvalue * (x : ℂ)) *
            (Complex.cayleyUpperToDisk (eigPairs m).eigenvalue + 1) *
            ((-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk (eigPairs m).eigenvalue) ^ n *
              ((zsRightSPPSCoeff q x n).re : ℂ)) := fun n _ ↦ by
      obtain ⟨h0, h1, h2, h3⟩ :=
        zsInvMatrixComplexEntry_disc_ge data rGrid eigPairs x m hoff1 hoff2 n
      rw [h0, h1, h2, h3]; ring
    rw [Finset.sum_congr rfl hc, Finset.sum_sub_distrib, zsInvEq4LHS_apply]
    simp only [Finset.mul_sum]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Pi.sub_apply, mulVec_row_eq_sum_blocks, zsInverseRHS_apply]; dsimp only
    have hs := hsum_eq3 (off := 0) (by norm_num)
    have hr := (zsInvRHSComplexEntry_disc data rGrid eigPairs x m (off := 0) (by norm_num)).1
      (by norm_num)
    simp only [Nat.add_zero] at hs hr
    rw [ite_eq_left (by omega), ite_eq_left (by omega), hs, hr, Complex.sub_re]
  · rw [Pi.sub_apply, mulVec_row_eq_sum_blocks, zsInverseRHS_apply]; dsimp only
    have hs := hsum_eq3 (off := 1) (by norm_num)
    have hr := (zsInvRHSComplexEntry_disc data rGrid eigPairs x m (off := 1) (by norm_num)).1
      (by norm_num)
    rw [ite_eq_right (by omega), ite_eq_right (by omega), hs, hr, Complex.sub_im]
  · rw [Pi.sub_apply, mulVec_row_eq_sum_blocks, zsInverseRHS_apply]; dsimp only
    have hs := hsum_eq4 (off := 2) (by norm_num) (by norm_num)
    have hr := (zsInvRHSComplexEntry_disc data rGrid eigPairs x m (off := 2) (by norm_num)).2
      (by norm_num)
    rw [ite_eq_left (by omega), ite_eq_left (by omega), hs, hr, Complex.sub_re]
  · rw [Pi.sub_apply, mulVec_row_eq_sum_blocks, zsInverseRHS_apply]; dsimp only
    have hs := hsum_eq4 (off := 3) (by norm_num) (by norm_num)
    have hr := (zsInvRHSComplexEntry_disc data rGrid eigPairs x m (off := 3) (by norm_num)).2
      (by norm_num)
    rw [ite_eq_right (by omega), ite_eq_right (by omega), hs, hr, Complex.sub_im]

/-- Pointwise convergence to `0` as `N → ∞` for every discrete-spectrum row `4K + 4m + 0..3` of
`A X - B` at any eigenpair `eigPairs m` matching `(IsZSEigenvalue q, normingConstant q)`. -/
theorem tendsto_zsInverseMatrix_mulVec_sub_rhs_disc {q : ℝ → ℝ}
    (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume)
    (data : ScatteringData) {K M : ℕ} (rGrid : Fin K → ℝ)
    (eigPairs : Fin M → DiscreteEigenpair) {m : Fin M}
    (hm_eig : IsZSEigenvalue q (eigPairs m).eigenvalue)
    (hm_norm : (eigPairs m).norming = normingConstant q (eigPairs m).eigenvalue)
    (x : ℝ) :
    let r : ℕ → Fin (4 * (K + M)) → ℝ := fun N ↦
      zsInverseMatrix data rGrid eigPairs N x *ᵥ zsInverseCoeffVec q x N -
        zsInverseRHS data rGrid eigPairs x
    Tendsto (fun N : ℕ ↦ r N ⟨4 * K + 4 * m.1, by omega⟩) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ ↦ r N ⟨4 * K + 4 * m.1 + 1, by omega⟩) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ ↦ r N ⟨4 * K + 4 * m.1 + 2, by omega⟩) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ ↦ r N ⟨4 * K + 4 * m.1 + 3, by omega⟩) atTop (𝓝 0) := by
  have h3 := tendsto_sub_nhds_zero_iff.mpr (tendsto_zsInvEq3LHS hq_pc1 hsq hqp hm_eig hm_norm x)
  have h4 := tendsto_sub_nhds_zero_iff.mpr (tendsto_zsInvEq4LHS hq_pc1 hsq hqp hm_eig hm_norm x)
  have h3re : Tendsto (fun N : ℕ ↦ (zsInvEq3LHS q (eigPairs m) x N -
      (-Complex.exp (-Complex.I * (eigPairs m).eigenvalue * (x : ℂ)))).re) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.zero_re] using
      Complex.continuous_re.continuousAt.tendsto.comp h3
  have h3im : Tendsto (fun N : ℕ ↦ (zsInvEq3LHS q (eigPairs m) x N -
      (-Complex.exp (-Complex.I * (eigPairs m).eigenvalue * (x : ℂ)))).im) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.zero_im] using
      Complex.continuous_im.continuousAt.tendsto.comp h3
  have h4re : Tendsto (fun N : ℕ ↦ (zsInvEq4LHS q (eigPairs m) x N -
      (eigPairs m).norming * Complex.exp (Complex.I * (eigPairs m).eigenvalue * (x : ℂ))).re)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.zero_re] using
      Complex.continuous_re.continuousAt.tendsto.comp h4
  have h4im : Tendsto (fun N : ℕ ↦ (zsInvEq4LHS q (eigPairs m) x N -
      (eigPairs m).norming * Complex.exp (Complex.I * (eigPairs m).eigenvalue * (x : ℂ))).im)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.zero_im] using
      Complex.continuous_im.continuousAt.tendsto.comp h4
  refine ⟨h3re.congr fun N ↦ ?_, h3im.congr fun N ↦ ?_, h4re.congr fun N ↦ ?_,
      h4im.congr fun N ↦ ?_⟩
  · exact (zsInverseMatrix_mulVec_sub_rhs_disc data rGrid eigPairs N x m).1.symm
  · exact (zsInverseMatrix_mulVec_sub_rhs_disc data rGrid eigPairs N x m).2.1.symm
  · exact (zsInverseMatrix_mulVec_sub_rhs_disc data rGrid eigPairs N x m).2.2.1.symm
  · exact (zsInverseMatrix_mulVec_sub_rhs_disc data rGrid eigPairs N x m).2.2.2.symm

/-! ### 3. Exact `A X = B` satisfaction on `qEx1 1` -/

private lemma cayley_qEx1_one_phi_alg (r x : ℝ) :
    (2 * Complex.I * (r : ℂ) + (Real.tanh x : ℂ)) / (2 * Complex.I * (r : ℂ) - 1) =
      1 + ((1 / 2 : ℂ) - Complex.I * (r : ℂ))⁻¹ * (((-Real.tanh x - 1) / 2 : ℝ) : ℂ) ∧
    1 / (Real.cosh x : ℂ) / (2 * Complex.I * (r : ℂ) - 1) =
      ((1 / 2 : ℂ) - Complex.I * (r : ℂ))⁻¹ * -(((Real.cosh x)⁻¹ / 2 : ℝ) : ℂ) := by
  have h12 : (1 / 2 : ℂ) - Complex.I * (r : ℂ) = (1 - 2 * Complex.I * (r : ℂ)) / 2 := by ring
  have hne : 1 - 2 * Complex.I * (r : ℂ) ≠ 0 := by
    intro h; apply Complex.one_div_two_sub_I_mul_ne_zero (ρ := (r : ℂ)) (by simp)
    rw [h12, h, zero_div]
  have hD_eq : 2 * Complex.I * (r : ℂ) - 1 = -(1 - 2 * Complex.I * (r : ℂ)) := by ring
  have hcosh_ne : (Real.cosh x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos x).ne'
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_inv, Complex.ofReal_ofNat]
  rw [h12, inv_div, hD_eq]
  exact ⟨by field_simp [hne]; ring, by field_simp [hne, hcosh_ne]⟩

private lemma zsPhi_eq_partialSum_qEx1_one (N : ℕ) (r : ℝ) (x : ℝ) :
    (zsJostPhi (qEx1 1) (r : ℂ) x).1 = zsPhi1PartialSum (qEx1 1) x N (r : ℂ) ∧
    (zsJostPhi (qEx1 1) (r : ℂ) x).2 = zsPhi2PartialSum (qEx1 1) x N (r : ℂ) := by
  have hcay := Complex.cayleyUpperToDisk_add_one (by simp : 0 ≤ (r : ℂ).im)
  obtain ⟨halg1, halg2⟩ := cayley_qEx1_one_phi_alg r x
  have hs := zsSPPSCoeff_qEx1_one_partialSums x (Complex.cayleyUpperToDisk (r : ℂ)) N
  rw [zsJostPhi_qEx1 zero_lt_one (by simp) x, zsPhi1PartialSum_apply, zsPhi2PartialSum_apply,
    hs.1, hs.2.1, hcay]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ofReal_one, one_mul]
  exact ⟨congrArg (Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)) * ·) halg1,
    congrArg (Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)) * ·) halg2⟩

private lemma zsPsi_eq_partialSum_qEx1_one (N : ℕ) (r : ℝ) (x : ℝ) :
    (zsJostPsi (qEx1 1) (r : ℂ) x).1 = zsPsi1PartialSum (qEx1 1) x N (r : ℂ) ∧
    (zsJostPsi (qEx1 1) (r : ℂ) x).2 = zsPsi2PartialSum (qEx1 1) x N (r : ℂ) := by
  have hcay := Complex.cayleyUpperToDisk_add_one (by simp : 0 ≤ (r : ℂ).im)
  obtain ⟨halg1, halg2⟩ := cayley_qEx1_one_phi_alg r (-x)
  simp only [Real.tanh_neg, Real.cosh_neg] at halg1 halg2
  have hs := zsSPPSCoeff_qEx1_one_partialSums x (Complex.cayleyUpperToDisk (r : ℂ)) N
  rw [zsJostPsi_qEx1 zero_lt_one (by simp) x, zsJostPhi_qEx1 zero_lt_one (by simp) (-x),
    zsPsi1PartialSum_apply, zsPsi2PartialSum_apply, hs.2.2.1, hs.2.2.2, hcay]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ofReal_one, one_mul, ofReal_neg, mul_neg]
  have hexp : Complex.exp (-(-Complex.I * (r : ℂ) * (x : ℂ))) =
      Complex.exp (Complex.I * (r : ℂ) * (x : ℂ)) := by congr 1; ring
  rw [hexp, Real.cosh_neg, Real.tanh_neg]
  constructor
  · rw [halg2]; ring
  · have ht : (((- -Real.tanh x - 1) / 2 : ℝ) : ℂ) = (((Real.tanh x - 1) / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [ht, Complex.ofReal_neg] at halg1
    rw [show ((-Real.tanh x : ℝ) : ℂ) = -((Real.tanh x : ℝ) : ℂ) by push_cast; rfl, halg1]

private lemma hyperbolic_half_identities (x : ℝ) :
    Complex.exp ((x : ℂ) / 2) * (((-Real.tanh x - 1) / 2 : ℝ) : ℂ) -
        Complex.exp (-(x : ℂ) / 2) * (((Real.cosh x)⁻¹ / 2 : ℝ) : ℂ) =
      -Complex.exp ((x : ℂ) / 2) ∧
    Complex.exp ((x : ℂ) / 2) * (((Real.cosh x)⁻¹ / 2 : ℝ) : ℂ) -
        Complex.exp (-(x : ℂ) / 2) * (((Real.tanh x - 1) / 2 : ℝ) : ℂ) =
      Complex.exp (-(x : ℂ) / 2) := by
  set a : ℂ := Complex.exp ((x : ℂ) / 2)
  have ha : a ≠ 0 := Complex.exp_ne_zero _
  have hneg : Complex.exp (-(x : ℂ) / 2) = a⁻¹ := by rw [neg_div, Complex.exp_neg]
  have hexp : Complex.exp (x : ℂ) = a ^ 2 := by rw [sq, ← Complex.exp_add]; congr 1; ring
  have hnexp : Complex.exp (-(x : ℂ)) = (a ^ 2)⁻¹ := by rw [Complex.exp_neg, hexp]
  have hch : (Real.cosh x : ℂ) = (a ^ 2 + (a ^ 2)⁻¹) / 2 := by
    rw [Real.cosh_eq, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_exp,
      Complex.ofReal_exp, Complex.ofReal_neg, hexp, hnexp]; norm_num
  have hsh : (Real.sinh x : ℂ) = (a ^ 2 - (a ^ 2)⁻¹) / 2 := by
    rw [Real.sinh_eq, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_exp,
      Complex.ofReal_exp, Complex.ofReal_neg, hexp, hnexp]; norm_num
  have hcosh_ne : (Real.cosh x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos x).ne'
  have hsum_ne : a ^ 2 + (a ^ 2)⁻¹ ≠ 0 := fun h ↦ hcosh_ne (by rw [hch, h, zero_div])
  have h1a4 : 1 + a ^ 4 ≠ 0 := fun h ↦ hsum_ne <| by
    calc a ^ 2 + (a ^ 2)⁻¹ = (a ^ 2)⁻¹ * (1 + a ^ 4) := by field_simp [ha]; ring
      _ = 0 := by rw [h, mul_zero]
  have ha41 : a ^ 4 + 1 ≠ 0 := by rw [add_comm]; exact h1a4
  have htanh : (Real.tanh x : ℂ) = (a ^ 2 - (a ^ 2)⁻¹) / (a ^ 2 + (a ^ 2)⁻¹) := by
    rw [Real.tanh_eq_sinh_div_cosh, Complex.ofReal_div, hsh, hch]; field_simp
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_inv, Complex.ofReal_ofNat]
  rw [hneg, htanh, hch]
  exact ⟨by field_simp [hsum_ne, ha]; ring, by field_simp [hsum_ne, ha]; ring⟩

/-- Exact satisfaction `A X = B` on the one-soliton potential `qEx1 1` (`sech x`) for every
truncation order `N : ℕ`, any continuous frequency grid `rGrid : Fin K → ℝ`, any `x : ℝ`, and any
discrete eigenpair family matching `(I / 2, -1)`. -/
theorem zsInverseMatrix_mulVec_qEx1_one (data : ScatteringData)
    (hA : ∀ r : ℝ, data.coeffA r = scatteringA (qEx1 1) r)
    (hB : ∀ r : ℝ, data.coeffB r = scatteringB (qEx1 1) r)
    {K M : ℕ} (rGrid : Fin K → ℝ) (eigPairs : Fin M → DiscreteEigenpair)
    (heig : ∀ m : Fin M, eigPairs m = ⟨Complex.I / 2, -1⟩)
    (N : ℕ) (x : ℝ) :
    zsInverseMatrix data rGrid eigPairs N x *ᵥ zsInverseCoeffVec (qEx1 1) x N =
      zsInverseRHS data rGrid eigPairs x := by
  have hpc1 := isPiecewiseC1Real_qEx1 1
  have hq_int := integrable_qEx1 zero_lt_one
  have heq1 : ∀ r : ℝ, zsInvEq1LHS (qEx1 1) x N r =
      (scatteringA (qEx1 1) r - 1) * Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)) := fun r ↦ by
    have hsub := zsInvEq1LHS_sub_eq hpc1.continuous hq_int x N r
    have hc1 := (zsPhi_eq_partialSum_qEx1_one N r x).1
    have hc2 := (zsPsi_eq_partialSum_qEx1_one N (-r) x).2
    have hc3 := (zsPsi_eq_partialSum_qEx1_one N r x).1
    rw [Complex.ofReal_neg] at hc2
    rw [hc1, hc2, hc3, sub_self, sub_self, mul_zero, mul_zero, add_zero, add_zero] at hsub
    simp only [neg_add_cancel] at hsub
    exact sub_eq_zero.mp hsub
  have heq2 : ∀ r : ℝ, zsInvEq2LHS (qEx1 1) x N r =
      scatteringB (qEx1 1) r * Complex.exp (Complex.I * (r : ℂ) * (x : ℂ)) := fun r ↦ by
    have hsub := zsInvEq2LHS_sub_eq hpc1.continuous hq_int x N r
    have hc1 := (zsPhi_eq_partialSum_qEx1_one N r x).2
    have hc2 := (zsPsi_eq_partialSum_qEx1_one N r x).2
    have hc3 := (zsPsi_eq_partialSum_qEx1_one N (-r) x).1
    rw [Complex.ofReal_neg] at hc3
    rw [hc1, hc2, hc3, sub_self, sub_self, sub_self, mul_zero, mul_zero, neg_zero, sub_self,
      add_zero] at hsub
    exact sub_eq_zero.mp hsub
  have hexp_pos : Complex.exp (Complex.I * (Complex.I / 2) * (x : ℂ)) =
      Complex.exp (-(x : ℂ) / 2) := by congr 1; ring_nf; rw [Complex.I_sq]; ring
  have hexp_neg : Complex.exp (-Complex.I * (Complex.I / 2) * (x : ℂ)) =
      Complex.exp ((x : ℂ) / 2) := by congr 1; ring_nf; rw [Complex.I_sq]; ring
  have hs := zsSPPSCoeff_qEx1_one_partialSums x
    (Complex.cayleyUpperToDisk (Complex.I / 2)) N
  have heq3 : zsInvEq3LHS (qEx1 1) ⟨Complex.I / 2, -1⟩ x N =
      -Complex.exp (-Complex.I * (Complex.I / 2) * (x : ℂ)) := by
    rw [zsInvEq3LHS_apply]; dsimp only
    rw [hs.1, hs.2.2.2, Complex.cayleyUpperToDisk_I_div_two, zero_add, mul_one,
      hexp_pos, hexp_neg]
    linear_combination (hyperbolic_half_identities x).1
  have heq4 : zsInvEq4LHS (qEx1 1) ⟨Complex.I / 2, -1⟩ x N =
      (-1 : ℂ) * Complex.exp (Complex.I * (Complex.I / 2) * (x : ℂ)) := by
    rw [zsInvEq4LHS_apply]; dsimp only
    rw [hs.2.1, hs.2.2.1, Complex.cayleyUpperToDisk_I_div_two, zero_add, mul_one,
      hexp_pos, hexp_neg]
    linear_combination -(hyperbolic_half_identities x).2
  refine sub_eq_zero.mp (funext fun i ↦ ?_)
  by_cases hi : i.1 < 4 * K
  · let k : Fin K := ⟨i.1 / 4, Nat.div_lt_of_lt_mul hi⟩
    have hrows := zsInverseMatrix_mulVec_sub_rhs_cont data hA hB rGrid eigPairs N x k
    have hk_lt0 : 4 * k.1 < 4 * (K + M) := by dsimp [k]; omega
    have hk_lt1 : 4 * k.1 + 1 < 4 * (K + M) := by dsimp [k]; omega
    have hk_lt2 : 4 * k.1 + 2 < 4 * (K + M) := by dsimp [k]; omega
    have hk_lt3 : 4 * k.1 + 3 < 4 * (K + M) := by dsimp [k]; omega
    have h4 : i.1 = 4 * k.1 + i.1 % 4 := by dsimp [k]; omega
    have hmod4 : i.1 % 4 = 0 ∨ i.1 % 4 = 1 ∨ i.1 % 4 = 2 ∨ i.1 % 4 = 3 := by omega
    rcases hmod4 with hm | hm | hm | hm
    · have hi_eq : i = ⟨4 * k.1, hk_lt0⟩ := Fin.ext (by rw [h4, hm, add_zero])
      rw [hi_eq]; simpa only [Pi.sub_apply, Pi.zero_apply, heq1, sub_self, Complex.zero_re] using
        hrows.1
    · have hi_eq : i = ⟨4 * k.1 + 1, hk_lt1⟩ := Fin.ext (by rw [h4, hm])
      rw [hi_eq]; simpa only [Pi.sub_apply, Pi.zero_apply, heq1, sub_self, Complex.zero_im] using
        hrows.2.1
    · have hi_eq : i = ⟨4 * k.1 + 2, hk_lt2⟩ := Fin.ext (by rw [h4, hm])
      rw [hi_eq]; simpa only [Pi.sub_apply, Pi.zero_apply, heq2, sub_self, Complex.zero_re] using
        hrows.2.2.1
    · have hi_eq : i = ⟨4 * k.1 + 3, hk_lt3⟩ := Fin.ext (by rw [h4, hm])
      rw [hi_eq]; simpa only [Pi.sub_apply, Pi.zero_apply, heq2, sub_self, Complex.zero_im] using
        hrows.2.2.2
  · let m : Fin M := ⟨(i.1 - 4 * K) / 4, by omega⟩
    have hrows := zsInverseMatrix_mulVec_sub_rhs_disc (q := qEx1 1) data rGrid eigPairs N x m
    have hm_eq := heig m
    have hm_lt0 : 4 * K + 4 * m.1 < 4 * (K + M) := by dsimp [m]; omega
    have hm_lt1 : 4 * K + 4 * m.1 + 1 < 4 * (K + M) := by dsimp [m]; omega
    have hm_lt2 : 4 * K + 4 * m.1 + 2 < 4 * (K + M) := by dsimp [m]; omega
    have hm_lt3 : 4 * K + 4 * m.1 + 3 < 4 * (K + M) := by dsimp [m]; omega
    have h4 : i.1 = 4 * K + 4 * m.1 + (i.1 - 4 * K) % 4 := by dsimp [m]; omega
    have hmod4 : (i.1 - 4 * K) % 4 = 0 ∨ (i.1 - 4 * K) % 4 = 1 ∨
        (i.1 - 4 * K) % 4 = 2 ∨ (i.1 - 4 * K) % 4 = 3 := by omega
    rcases hmod4 with hm | hm | hm | hm
    · have hi_eq : i = ⟨4 * K + 4 * m.1, hm_lt0⟩ := Fin.ext (by rw [h4, hm, add_zero])
      rw [hi_eq]; simpa only [Pi.sub_apply, Pi.zero_apply, hm_eq, heq3, sub_self,
        Complex.zero_re] using hrows.1
    · have hi_eq : i = ⟨4 * K + 4 * m.1 + 1, hm_lt1⟩ := Fin.ext (by rw [h4, hm])
      rw [hi_eq]; simpa only [Pi.sub_apply, Pi.zero_apply, hm_eq, heq3, sub_self,
        Complex.zero_im] using hrows.2.1
    · have hi_eq : i = ⟨4 * K + 4 * m.1 + 2, hm_lt2⟩ := Fin.ext (by rw [h4, hm])
      rw [hi_eq]; simpa only [Pi.sub_apply, Pi.zero_apply, hm_eq, heq4, sub_self,
        Complex.zero_re] using hrows.2.2.1
    · have hi_eq : i = ⟨4 * K + 4 * m.1 + 3, hm_lt3⟩ := Fin.ext (by rw [h4, hm])
      rw [hi_eq]; simpa only [Pi.sub_apply, Pi.zero_apply, hm_eq, heq4, sub_self,
        Complex.zero_im] using hrows.2.2.2

/-! ### 4. Wronskian diagnostic `(967)–(970)` at `ρ = i / 2` -/

/-- Wronskian diagnostic `(967)–(970)`: for every `x ∈ ℝ`,
`(1 + Re b₀(x)) (1 + Re a₀(x)) + Im b₀(x) Im a₀(x) = a(i / 2)`. -/
theorem wronskian_half_I_eq_scatteringA {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (x : ℝ) :
    (((1 + (zsLeftSPPSCoeff q x 0).re) * (1 + (zsRightSPPSCoeff q x 0).re) +
        (zsLeftSPPSCoeff q x 0).im * (zsRightSPPSCoeff q x 0).im : ℝ) : ℂ) =
      scatteringA q (Complex.I / 2) := by
  have hq_int := hq_pc1.integrable_of_sq_and_deriv_moment hsq hqp
  have hphi := zsJostPhi_half_I_eq_b0 hq_pc1 hsq hqp x
  have hpsi := zsJostPsi_half_I_eq_a0 hq_pc1 hsq hqp x
  have hw := zsWronskian_zsJostPhi_zsJostPsi hq_pc1.continuous hq_int (ρ := Complex.I / 2)
    (by simp) x
  rw [zsWronskian_apply, hphi.1, hphi.2, hpsi.1, hpsi.2] at hw
  have hexp : Complex.exp ((x : ℂ) / 2) * Complex.exp (-(x : ℂ) / 2) = 1 := by
    rw [← Complex.exp_add, show (x : ℂ) / 2 + -(x : ℂ) / 2 = 0 by ring, Complex.exp_zero]
  rw [← hw]
  push_cast
  linear_combination -(((1 + ((zsLeftSPPSCoeff q x 0).re : ℂ)) *
    (1 + ((zsRightSPPSCoeff q x 0).re : ℂ)) +
    ((zsLeftSPPSCoeff q x 0).im : ℂ) * ((zsRightSPPSCoeff q x 0).im : ℂ))) * hexp

/-- Constancy of the Wronskian diagnostic `(967)–(970)`: its derivative vanishes identically. -/
theorem deriv_wronskian_half_I_eq_zero {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (x : ℝ) :
    deriv (fun t : ℝ ↦
      (1 + (zsLeftSPPSCoeff q t 0).re) * (1 + (zsRightSPPSCoeff q t 0).re) +
        (zsLeftSPPSCoeff q t 0).im * (zsRightSPPSCoeff q t 0).im) x = 0 := by
  have hconst : (fun t : ℝ ↦
      (1 + (zsLeftSPPSCoeff q t 0).re) * (1 + (zsRightSPPSCoeff q t 0).re) +
        (zsLeftSPPSCoeff q t 0).im * (zsRightSPPSCoeff q t 0).im) =
      fun _ : ℝ ↦ (scatteringA q (Complex.I / 2)).re := funext fun t ↦ by
    have h := congrArg Complex.re (wronskian_half_I_eq_scatteringA hq_pc1 hsq hqp t)
    simpa using h
  rw [hconst, deriv_const]

end Papers.arxiv_2505_02169
