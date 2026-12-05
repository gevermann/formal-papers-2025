module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Punit Kumar Yadav, K. Palpandi, "On Column
   sufficiency and Extended Horizontal Linear Complementarity Problem", arXiv:2504.20377,
   https://arxiv.org/abs/2504.20377. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import PaperLib.Optimization.Complementarity.ColumnRepresentative
public import PaperLib.Optimization.Complementarity.ExtendedHLCPFiniteness
public import PaperLib.Optimization.Complementarity.ExtendedHLCPSolvability
public import Papers.arxiv_2504_20377.ConeSufficiency

/-!
# Relations Between Column `W`, Column Sufficient-`W`, and Column `W₀` Properties

This module formalizes the structural relationships, equivalences, and separation examples
connecting the column `W`, column sufficient-`W` (`cS-W`), column `W₀`, and column `ND`-`W`
properties for finite tuples of real square matrices from Punit Kumar Yadav and K. Palpandi,
*On Column sufficiency and Extended Horizontal Linear Complementarity Problem*
(`arXiv:2504.20377v1`, https://arxiv.org/abs/2504.20377):

1. **Diagonal `{0, 1}` matrix characterization of column representatives and diagonal-nonzeroness
   counterexample**: matrix-level partition-of-unity characterization
   `isColumnRepresentative_iff_exists_isDiag_zero_one_sum_eq_one` alongside the `Fin 2`
   counterexample `exists_diagonal_zero_one_diag_ne_zero_not_isColumnRepresentative` showing that
   replacing the partition-of-unity identity `∑ i, I i = 1` by vector nonzeroness
   `Matrix.diag (∑ i, I i) ≠ 0` neither characterizes `Complementarity.IsColumnRepresentative` nor
   forces kernel triviality from `(-I₀ *ᵥ y, I₁ *ᵥ y) = 0`.
2. **Column `ND`-`W` from column `W` via EHLCP solvability and finiteness**:
   `hasColumnNDW_of_hasColumnW_ehlcp` derives `HasColumnNDW C` directly from
   `Complementarity.hasColumnW_tfae` and
   `Complementarity.hasColumnNDW_iff_forall_finite_ehlcpSolSet`, complemented by
   the arbitrary-length `Fin (k + 1)` statement `hasColumnNDW_of_hasColumnW`.
3. **Decomposition of column `W` and the `W ⇒ cS-W ⇒ W₀` hierarchy**:
   `hasColumnSufficientW_of_hasColumnW`, `HasColumnSufficientW.hasColumnW0`,
   `hasColumnW_iff_hasColumnSufficientW_and_hasColumnNDW`, `hasColumnW_csw_ndw_tfae`, and
   `hasColumnSufficientW_and_hasColumnW0_of_hasColumnW`, together with the `k = 0` sharpness
   witness `exists_hasColumnSufficientW_not_hasColumnW0_zero` confirming that
   `HasColumnSufficientW C → HasColumnW0 C` requires at least two matrices (`Fin (m + 2)`).
4. **Planar singular column representative separating `cS-W` from `W`**:
   `example44SingRep`, `example44SingRep_eq_columnRepresentative`,
   `isColumnRepresentative_example44SingRep`, `det_example44SingRep`,
   `not_hasColumnNDW_example44Tuple`, `not_hasColumnW_example44Tuple`,
   `hasColumnW0_example44Tuple`, `hasColumnSufficientW_and_not_hasColumnW_example44Tuple`, and
   `det_columnRepresentative_zero_two_example44Tuple`.
5. **Separation of `W₀` from `cS-W`**: the general family `remark2Tuple`
   (`Fin.cons 1 0 : Fin (m + 3) → Matrix ι ι ℝ`) satisfying `HasColumnW0` while refuting
   `HasColumnSufficientW` on every nonempty finite index type
   (`hasColumnW0_and_not_hasColumnSufficientW_remark2Tuple`), complemented by the `k = 1` (`Fin 2`
   pair) witness `exists_hasColumnW0_and_not_hasColumnSufficientW_pair_fin_two`.

## Main declarations

* `isColumnRepresentative_iff_exists_isDiag_zero_one_sum_eq_one`,
  `exists_diagonal_zero_one_diag_ne_zero_not_isColumnRepresentative`.
* `hasColumnNDW_of_hasColumnW_ehlcp`, `hasColumnNDW_of_hasColumnW`.
* `hasColumnSufficientW_of_hasColumnW`, `HasColumnSufficientW.hasColumnW0`,
  `hasColumnW_iff_hasColumnSufficientW_and_hasColumnNDW`, `hasColumnW_csw_ndw_tfae`,
  `hasColumnSufficientW_and_hasColumnW0_of_hasColumnW`,
  `hasColumnSufficientW_and_not_hasColumnW0_singleton_zero`,
  `exists_hasColumnSufficientW_not_hasColumnW0_zero`.
* `example44SingRep`, `example44SingRep_def`, `example44SingRep_apply`,
  `example44SingRep_eq_columnRepresentative`, `isColumnRepresentative_example44SingRep`,
  `det_example44SingRep`, `not_hasColumnNDW_example44Tuple`, `not_hasColumnW_example44Tuple`,
  `hasColumnW0_example44Tuple`, `hasColumnSufficientW_and_not_hasColumnW_example44Tuple`,
  `columnRepresentative_zero_two_example44Tuple`,
  `det_columnRepresentative_zero_two_example44Tuple`.
* `remark2Tuple`, `remark2Tuple_def`, `remark2Tuple_zero`, `remark2Tuple_succ`,
  `hasColumnW0_remark2Tuple`, `not_hasColumnSufficientW_remark2Tuple`,
  `hasColumnW0_and_not_hasColumnSufficientW_remark2Tuple`, `remark2PairMatrix`,
  `remark2PairMatrix_def`, `remark2PairMatrix_apply`, `remark2PairTuple`, `remark2PairTuple_def`,
  `remark2PairTuple_zero`, `remark2PairTuple_one`, `hasColumnW0_remark2PairTuple`,
  `not_hasColumnSufficientW_remark2PairTuple`,
  `exists_hasColumnW0_and_not_hasColumnSufficientW_pair_fin_two`.

## Source correspondence

Source file: `main.tex` (`arXiv:2504.20377v1`).

* Section 2, Remark `\label{Represent}` (line 193) and Section 4, Theorem `\label{t1}`
  (lines 363--387): `Complementarity.hasColumnNDW_iff_forall_det_ne_zero` (from
  `PaperLib.Optimization.Complementarity.ColumnRepresentative`),
  `isColumnRepresentative_iff_exists_isDiag_zero_one_sum_eq_one`,
  `exists_diagonal_zero_one_diag_ne_zero_not_isColumnRepresentative`.
* Section 2, Theorems `\label{P1}` (lines 205--214), `\label{cnd}` (lines 226--232), and
  Corollary `\label{cor1}` (lines 234--236):
  `Complementarity.hasColumnW_tfae` (`ExtendedHLCPSolvability`),
  `Complementarity.hasColumnNDW_iff_forall_finite_ehlcpSolSet` (`ExtendedHLCPFiniteness`),
  `hasColumnNDW_of_hasColumnW_ehlcp`, `hasColumnNDW_of_hasColumnW`.
* Section 4, Theorem `\label{4.20}` (lines 389--429): `hasColumnSufficientW_of_hasColumnW`,
  `HasColumnSufficientW.hasColumnW0`, `hasColumnW_iff_hasColumnSufficientW_and_hasColumnNDW`,
  `hasColumnW_csw_ndw_tfae`.
* Section 4, Theorem `\label{4.2}` (lines 433--441):
  `hasColumnSufficientW_and_hasColumnW0_of_hasColumnW`, `HasColumnSufficientW.hasColumnW0`,
  `hasColumnSufficientW_and_not_hasColumnW0_singleton_zero`,
  `exists_hasColumnSufficientW_not_hasColumnW0_zero`.
* Section 4, Example (`\label{3.2.6}`, lines 443--474): `example44SingRep`,
  `example44SingRep_eq_columnRepresentative`, `isColumnRepresentative_example44SingRep`,
  `det_example44SingRep`, `not_hasColumnNDW_example44Tuple`, `not_hasColumnW_example44Tuple`,
  `hasColumnW0_example44Tuple`, `hasColumnSufficientW_and_not_hasColumnW_example44Tuple`,
  `det_columnRepresentative_zero_two_example44Tuple`.
* Section 4, Remark (lines 475--477): `remark2Tuple`, `hasColumnW0_remark2Tuple`,
  `not_hasColumnSufficientW_remark2Tuple`, `hasColumnW0_and_not_hasColumnSufficientW_remark2Tuple`,
  `exists_hasColumnW0_and_not_hasColumnSufficientW_pair_fin_two`.

## Formalization Notes

* Section 2, Remark `\label{Represent}` (line 193) and Section 4, proof of `\label{t1}`
  (lines 370--375): Remark `\label{Represent}` omits the diagonality requirement on `I_0, ..., I_k`
  (supplied on line 370) and writes `\mathrm{diag}(I_0 + \cdots + I_k) \neq 0` (vector
  nonzeroness) in place of the entrywise partition-of-unity condition `I_0 + \cdots + I_k = I_n`
  (`\mathrm{diag}(I_0 + \cdots + I_k) = (1, ..., 1)`). Under vector nonzeroness alone, neither the
  column-representative characterization nor the deduction `y = 0` from
  `(-I_0 y, I_1 y, ..., I_k y) = 0` on line 375 holds, as witnessed in
  `exists_diagonal_zero_one_diag_ne_zero_not_isColumnRepresentative`.
* Section 4, Theorem `\label{4.2}` (lines 433--441) and proof of `\label{4.20}` `(ii) => (iii)`
  (line 427): Theorem `\label{4.20}` itself holds for all `k : ℕ` (`hasColumnW_csw_ndw_tfae`),
  whereas the direct implication `HasColumnSufficientW C → HasColumnW0 C` (`\label{4.2}`
  `(ii) => (iii)`, also invoked on line 427) inspects an adjacent pair `(x_0, x_1)` and therefore
  requires `k ≥ 1` (modeled by `Fin (m + 2)` in `HasColumnSufficientW.hasColumnW0`); for `k = 0`
  (`Fin 1`), the zero singleton tuple `![0]` vacuously satisfies `HasColumnSufficientW` while
  failing `HasColumnW0` (`exists_hasColumnSufficientW_not_hasColumnW0_zero`).
* Section 4, Example (line 471): continuing the header typo `C_0 = C_2 = I, C_2 = [[0, 1], [-1, 0]]`
  on lines 444--448, line 471 writes `R = [(C_0)_{.1}, (C_2)_{.2}] = [[1, 1], [0, 0]]`. For the
  intended tuple `example44Tuple` (`(I, [[0, 1], [-1, 0]], I)`) used in lines 453--468, selecting
  column `1` of `C_0` and column `2` of `C_1` (`σ = ![0, 1]`) yields `[[1, 1], [0, 0]]` with
  determinant `0` (`example44SingRep_eq_columnRepresentative`, `det_example44SingRep`), whereas
  `σ = ![0, 2]` yields the identity matrix with determinant `1`
  (`det_columnRepresentative_zero_two_example44Tuple`).
* Section 4, Remark (lines 475--477): line 476 writes `k = 3` alongside the three-matrix assignment
  `C_0 = I, C_1 = C_2 = 0` and states that the converse of `(ii) => (iii)` in `\label{4.20}` fails
  (referring to the hierarchy `W => cS-W => W_0` in `\label{4.2}`). `remark2Tuple`
  (`Fin.cons 1 0 : Fin (m + 3) → Matrix ι ι ℝ`) uniformly covers both `(I, 0, 0)` (`m = 0, k = 2`)
  and `(I, 0, 0, 0)` (`m = 1, k = 3`), and
  `exists_hasColumnW0_and_not_hasColumnSufficientW_pair_fin_two` demonstrates that `HasColumnW0`
  also fails to imply `HasColumnSufficientW` at `k = 1`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2504_20377

open Complementarity

/-! ### Diagonal `{0, 1}` Matrix Characterization and Vector-Nonzeroness Counterexample -/

/-- **Diagonal `{0, 1}` matrix partition characterization of column representatives**: a matrix `R`
is a column representative of `C : Fin (k + 1) → Matrix ι ι ℝ` if and only if
`R = ∑ i, C i * I i` for diagonal `{0, 1}`-matrices `I : Fin (k + 1) → Matrix ι ι ℝ` satisfying
`I i₁ * I i₂ = 0` for `i₁ < i₂` and `∑ i, I i = 1`. -/
theorem isColumnRepresentative_iff_exists_isDiag_zero_one_sum_eq_one {k : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {C : Fin (k + 1) → Matrix ι ι ℝ} {R : Matrix ι ι ℝ} :
    IsColumnRepresentative C R ↔
      ∃ I : Fin (k + 1) → Matrix ι ι ℝ,
        (∀ i, (I i).IsDiag) ∧
        (∀ i r j, I i r j = 0 ∨ I i r j = 1) ∧
        (∀ i₁ i₂ : Fin (k + 1), i₁ < i₂ → I i₁ * I i₂ = 0) ∧
        ∑ i : Fin (k + 1), I i = 1 ∧
        R = ∑ i : Fin (k + 1), C i * I i := by
  rw [isColumnRepresentative_iff_exists_diagonal_partition]
  constructor
  · rintro ⟨d, hd01, hdorth, hdsum, rfl⟩
    refine ⟨fun i ↦ Matrix.diagonal (d i), fun i ↦ Matrix.isDiag_diagonal (d i),
      fun i r j ↦ ?_, fun i₁ i₂ hlt ↦ ?_, ?_, rfl⟩
    · by_cases hrj : r = j
      · subst hrj
        simpa using hd01 i r
      · exact Or.inl (Matrix.diagonal_apply_ne (d i) hrj)
    · rw [Matrix.diagonal_mul_diagonal]
      ext r j
      by_cases hrj : r = j
      · subst hrj
        simp [hdorth i₁ i₂ hlt r]
      · simp [Matrix.diagonal_apply_ne _ hrj]
    · ext r j
      by_cases hrj : r = j
      · subst hrj
        simp [Matrix.sum_apply, hdsum r]
      · simp [Matrix.sum_apply, Matrix.diagonal_apply_ne _ hrj, Matrix.one_apply_ne hrj]
  · rintro ⟨I, hdiag, h01, horth, hsum, rfl⟩
    have hI_eq : ∀ i, I i = Matrix.diagonal (Matrix.diag (I i)) :=
      fun i ↦ ((hdiag i).diagonal_diag).symm
    refine ⟨fun i ↦ Matrix.diag (I i), fun i j ↦ h01 i j j, fun i₁ i₂ hlt j ↦ ?_,
      fun j ↦ ?_, Finset.sum_congr rfl fun i _ ↦ congrArg (C i * ·) (hI_eq i)⟩
    · have hmul := congrArg (fun M ↦ M j j) (horth i₁ i₂ hlt)
      rw [hI_eq i₁, hI_eq i₂, Matrix.diagonal_mul_diagonal] at hmul
      simpa using hmul
    · have h1 := congrArg (fun M ↦ M j j) hsum
      simpa [Matrix.sum_apply] using h1

/-- **Counterexample to replacing `∑ i, I i = 1` by `Matrix.diag (∑ i, I i) ≠ 0`**: on `Fin 2`
there exist `C : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ` (`![1, 1]`) and diagonal `{0, 1}`-matrices
`I₀, I₁ : Matrix (Fin 2) (Fin 2) ℝ` (`Matrix.diagonal ![1, 0]` and `0`) such that `I₀ * I₁ = 0`
and `Matrix.diag (I₀ + I₁) ≠ 0`, yet `C 0 * I₀ + C 1 * I₁` is not a column representative of `C`
and there exists a nonzero vector `y : Fin 2 → ℝ` (`![0, 1]`) satisfying `-I₀ *ᵥ y = 0` and
`I₁ *ᵥ y = 0`. -/
theorem exists_diagonal_zero_one_diag_ne_zero_not_isColumnRepresentative :
    ∃ (C : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (I₀ I₁ : Matrix (Fin 2) (Fin 2) ℝ),
      I₀.IsDiag ∧ I₁.IsDiag ∧
      (∀ r j, I₀ r j = 0 ∨ I₀ r j = 1) ∧
      (∀ r j, I₁ r j = 0 ∨ I₁ r j = 1) ∧
      I₀ * I₁ = 0 ∧
      Matrix.diag (I₀ + I₁) ≠ 0 ∧
      ¬ IsColumnRepresentative C (C 0 * I₀ + C 1 * I₁) ∧
      ∃ y : Fin 2 → ℝ, y ≠ 0 ∧ -I₀ *ᵥ y = 0 ∧ I₁ *ᵥ y = 0 := by
  let C : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![1, 1]
  let I₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), 0]
  let I₁ : Matrix (Fin 2) (Fin 2) ℝ := 0
  refine ⟨C, I₀, I₁, Matrix.isDiag_diagonal _, Matrix.isDiag_zero, ?_, ?_, mul_zero I₀, ?_, ?_,
    ?_⟩
  · intro r j
    fin_cases r <;> fin_cases j <;> simp [I₀]
  · intro r j
    exact Or.inl rfl
  · intro hdiag
    have h0 : Matrix.diag (I₀ + I₁) 0 = 0 := congr_fun hdiag 0
    simp [I₀, I₁] at h0
  · rw [isColumnRepresentative_iff]
    intro hrep
    obtain ⟨i, hi⟩ := hrep 1
    have h11 := hi 1
    fin_cases i <;> simp [C, I₀, I₁] at h11
  · refine ⟨![(0 : ℝ), 1], ?_, ?_, ?_⟩
    · intro hy
      have hy1 : (![(0 : ℝ), 1] : Fin 2 → ℝ) 1 = 0 := congr_fun hy 1
      norm_num at hy1
    · ext r
      fin_cases r <;> simp [I₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [I₁]

/-! ### Column `ND`-`W` from Column `W` (Corollary `\label{cor1}`) -/

/-- **Corollary `\label{cor1}` (EHLCP derivation from `\label{P1}` and `\label{cnd}`)**: if
`C : Fin (m + 2) → Matrix ι ι ℝ` has the column `W`-property, then by
`Complementarity.hasColumnW_tfae` every `EHLCP(C, d, q)` with `d > 0` has a unique
(hence finite) solution set, and therefore `C` has the column `ND`-`W` property by
`Complementarity.hasColumnNDW_iff_forall_finite_ehlcpSolSet`. -/
theorem hasColumnNDW_of_hasColumnW_ehlcp {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Fin (m + 2) → Matrix ι ι ℝ} (hW : HasColumnW C) : HasColumnNDW C := by
  have huniq : ∀ (q : ι → ℝ) (d : Fin m → ι → ℝ), (∀ j r, 0 < d j r) →
      ∃! x : Fin (m + 2) → ι → ℝ, IsEHLCPSolution C d q x :=
    (hasColumnW_tfae C).out 1 4 |>.mp hW
  exact hasColumnNDW_iff_forall_finite_ehlcpSolSet.mpr fun d q hd ↦ by
    obtain ⟨x, _, hx_uniq⟩ := huniq q d hd
    exact (Set.finite_singleton x).subset fun y hy ↦ Set.mem_singleton_iff.mpr (hx_uniq y hy)

/-- **Corollary `\label{cor1}` (arbitrary tuple length)**: if `C : Fin (k + 1) → Matrix ι ι ℝ`
has the column `W`-property, then `C` has the column `ND`-`W` property. -/
theorem hasColumnNDW_of_hasColumnW {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Fin (k + 1) → Matrix ι ι ℝ} (hW : HasColumnW C) : HasColumnNDW C :=
  hW.hasColumnNDW

/-! ### Column `W`, Column Sufficient-`W`, and Column `W₀` Equivalences and Hierarchy -/

private lemma mulVec_finset_sum_col {k : ℕ} {ι : Type*} [Fintype ι]
    (A : Fin k → Matrix ι ι ℝ) (y : ι → ℝ) :
    (∑ i : Fin k, A i) *ᵥ y = ∑ i : Fin k, A i *ᵥ y := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

private lemma mul_diagonal_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (d y : ι → ℝ) :
    (A * Matrix.diagonal d) *ᵥ y = A *ᵥ (d * y) := by
  rw [← Matrix.mulVec_mulVec]
  congr 1
  ext r
  simp [Matrix.mulVec_diagonal]

/-- Every matrix tuple with the column `W`-property satisfies the column sufficient-`W` (`cS-W`)
property. -/
theorem hasColumnSufficientW_of_hasColumnW {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Fin (k + 1) → Matrix ι ι ℝ} (hC : HasColumnW C) : HasColumnSufficientW C := by
  rw [hasColumnSufficientW_iff]
  intro x hpair hlin h0 s
  by_contra hne
  classical
  have hpair_all : ∀ (i j : Fin k) (r : ι), 0 ≤ x i.succ r * x j.succ r := fun i j r ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hpair i j hij r
    · exact mul_self_nonneg (x i.succ r)
    · simpa [mul_comm] using hpair j i hji r
  let y : ι → ℝ := fun r ↦
    if 0 < x 0 r then -1
    else if x 0 r < 0 then 1
    else if ∃ i : Fin k, 0 < x i.succ r then 1
    else if ∃ i : Fin k, x i.succ r < 0 then -1
    else 0
  let D₀ : ι → ℝ := fun r ↦
    if x 0 r = 0 ∧ ∀ i : Fin k, x i.succ r = 0 then 1 else |x 0 r|
  let D : Fin (k + 1) → ι → ℝ := Fin.cons D₀ (fun i r ↦ |x i.succ r|)
  have hD_nonneg : ∀ m r, 0 ≤ D m r := by
    intro m r
    cases m using Fin.cases with
    | zero =>
      simp only [D, D₀, Fin.cons_zero]
      split_ifs <;> positivity
    | succ i =>
      exact abs_nonneg (x i.succ r)
  have hD_pos : ∀ r, 0 < ∑ m : Fin (k + 1), D m r := fun r ↦ by
    by_cases hx0 : x 0 r = 0
    · by_cases hall : ∀ i : Fin k, x i.succ r = 0
      · refine Finset.sum_pos' (fun m _ ↦ hD_nonneg m r) ⟨0, Finset.mem_univ 0, ?_⟩
        simp [D, D₀, hx0, hall]
      · push Not at hall
        obtain ⟨i₀, hi₀⟩ := hall
        refine Finset.sum_pos' (fun m _ ↦ hD_nonneg m r)
          ⟨i₀.succ, Finset.mem_univ i₀.succ, ?_⟩
        simpa [D] using abs_pos.mpr hi₀
    · refine Finset.sum_pos' (fun m _ ↦ hD_nonneg m r) ⟨0, Finset.mem_univ 0, ?_⟩
      simp [D, D₀, hx0]
  have hx0_eq : x 0 = -(D 0 * y) := by
    ext r
    simp only [Pi.neg_apply, Pi.mul_apply, D, D₀, y, Fin.cons_zero]
    rcases lt_trichotomy (x 0 r) 0 with hx0_neg | hx0_zero | hx0_pos
    · have hnot_pos : ¬ (0 < x 0 r) := not_lt.mpr hx0_neg.le
      simp [hx0_neg, hx0_neg.ne, hnot_pos, abs_of_neg hx0_neg]
    · by_cases hall : ∀ i : Fin k, x i.succ r = 0
      · simp [hx0_zero, hall]
      · simp [hx0_zero, hall]
    · simp [hx0_pos, hx0_pos.ne', abs_of_pos hx0_pos]
  have hxi_eq : ∀ i : Fin k, x i.succ = D i.succ * y := fun i ↦ by
    ext r
    simp only [Pi.mul_apply, D, y, Fin.cons_succ]
    rcases lt_trichotomy (x 0 r) 0 with hx0_neg | hx0_zero | hx0_pos
    · have hnot_pos : ¬ (0 < x 0 r) := not_lt.mpr hx0_neg.le
      have hxi_nn : 0 ≤ x i.succ r := nonneg_of_mul_nonpos_right (h0 i r) hx0_neg
      simp [hx0_neg, hnot_pos, abs_of_nonneg hxi_nn]
    · simp only [hx0_zero, lt_irrefl, ↓reduceIte]
      by_cases hex_pos : ∃ j : Fin k, 0 < x j.succ r
      · rw [ite_eq_left hex_pos, mul_one]
        obtain ⟨j₀, hj₀⟩ := hex_pos
        exact (abs_of_nonneg (nonneg_of_mul_nonneg_right (hpair_all j₀ i r) hj₀)).symm
      · rw [ite_eq_right hex_pos]
        by_cases hex_neg : ∃ j : Fin k, x j.succ r < 0
        · rw [ite_eq_left hex_neg]
          push Not at hex_pos
          simp [abs_of_nonpos (hex_pos i)]
        · rw [ite_eq_right hex_neg, mul_zero]
          push Not at hex_pos hex_neg
          exact le_antisymm (hex_pos i) (hex_neg i)
    · have hxi_np : x i.succ r ≤ 0 := nonpos_of_mul_nonpos_right (h0 i r) hx0_pos
      simp [hx0_pos, abs_of_nonpos hxi_np]
  have hy_ne : y ≠ 0 := by
    obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hne
    have hxs_ne : x s.succ r₀ ≠ 0 := right_ne_zero_of_mul hr₀
    intro hy0
    have hmul0 : x s.succ r₀ = 0 := by
      have h := congr_fun (hxi_eq s) r₀
      simpa [hy0] using h
    exact hxs_ne hmul0
  have hMy : (∑ m : Fin (k + 1), C m * Matrix.diagonal (D m)) *ᵥ y = 0 := by
    rw [mulVec_finset_sum_col, Fin.sum_univ_succ, mul_diagonal_mulVec]
    have h0_term : C 0 *ᵥ (D 0 * y) = -(C 0 *ᵥ x 0) := by
      rw [hx0_eq, Matrix.mulVec_neg, neg_neg]
    have hsucc_sum : (∑ i : Fin k, (C i.succ * Matrix.diagonal (D i.succ)) *ᵥ y) =
        ∑ i : Fin k, C i.succ *ᵥ x i.succ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_diagonal_mulVec, ← hxi_eq i]
    rw [h0_term, hsucc_sum, hlin, neg_add_cancel]
  have hdet0 : (∑ m : Fin (k + 1), C m * Matrix.diagonal (D m)).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨y, hy_ne, hMy⟩
  exact (hasColumnW_iff_forall_det_sum_mul_diagonal_ne_zero.mp hC) D hD_nonneg hD_pos hdet0

/-- Every `(m + 2)`-tuple (`k ≥ 1`) with the column sufficient-`W` (`cS-W`) property satisfies the
column `W₀`-property. -/
theorem HasColumnSufficientW.hasColumnW0 {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Fin (m + 2) → Matrix ι ι ℝ} (hC : HasColumnSufficientW C) : HasColumnW0 C := by
  rw [hasColumnW0_iff_forall_pos_det_sum_mul_diagonal_ne_zero]
  intro D hD hdet
  obtain ⟨v, hv_ne, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let x : Fin (m + 2) → ι → ℝ := Fin.cons (-(D 0 * v)) (fun i : Fin (m + 1) ↦ D i.succ * v)
  have hpair : ∀ i j : Fin (m + 1), i < j → 0 ≤ x i.succ * x j.succ := fun i j _ r ↦ by
    simp only [x, Fin.cons_succ, Pi.zero_apply, Pi.mul_apply]
    have hprod : (D i.succ r * v r) * (D j.succ r * v r) =
        (D i.succ r * D j.succ r) * (v r * v r) := by ring
    rw [hprod]
    exact mul_nonneg (mul_pos (hD i.succ r) (hD j.succ r)).le (mul_self_nonneg (v r))
  have hlin : C 0 *ᵥ x 0 = ∑ i : Fin (m + 1), C i.succ *ᵥ x i.succ := by
    rw [mulVec_finset_sum_col, Fin.sum_univ_succ, mul_diagonal_mulVec] at hMv
    have hsucc : (∑ i : Fin (m + 1), (C i.succ * Matrix.diagonal (D i.succ)) *ᵥ v) =
        ∑ i : Fin (m + 1), C i.succ *ᵥ x i.succ :=
      Finset.sum_congr rfl fun i _ ↦ mul_diagonal_mulVec (C i.succ) (D i.succ) v
    rw [hsucc] at hMv
    have hx0 : C 0 *ᵥ x 0 = -(C 0 *ᵥ (D 0 * v)) := Matrix.mulVec_neg (D 0 * v) (C 0)
    rw [hx0]
    exact neg_eq_iff_add_eq_zero.mpr (add_comm (C 0 *ᵥ (D 0 * v)) _ ▸ hMv)
  have h0 : ∀ i : Fin (m + 1), x 0 * x i.succ ≤ 0 := fun i r ↦ by
    simp only [x, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, Pi.mul_apply, Pi.neg_apply]
    have hprod : -(D 0 r * v r) * (D i.succ r * v r) =
        -((D 0 r * D i.succ r) * (v r * v r)) := by ring
    rw [hprod]
    exact neg_nonpos.mpr
      (mul_nonneg (mul_pos (hD 0 r) (hD i.succ r)).le (mul_self_nonneg (v r)))
  have h01 := (hasColumnSufficientW_iff.mp hC) x hpair hlin h0 0
  refine hv_ne (funext fun r ↦ ?_)
  have hr : -(D 0 r * v r) * (D 1 r * v r) = 0 := by
    simpa [x, Fin.castSucc_zero, Fin.succ_zero_eq_one, Pi.mul_apply] using congr_fun h01 r
  have hsq : (D 0 r * D 1 r) * (v r * v r) = 0 := by linarith
  have hvsq : v r * v r = 0 :=
    (mul_eq_zero.mp hsq).resolve_left (mul_pos (hD 0 r) (hD 1 r)).ne'
  exact mul_self_eq_zero.mp hvsq

/-- **Splitting of column `W` into column sufficient-`W` and column `ND`-`W`**: a matrix tuple
`C : Fin (k + 1) → Matrix ι ι ℝ` has the column `W`-property if and only if it has both the column
sufficient-`W` property and the column `ND`-`W` property. -/
theorem hasColumnW_iff_hasColumnSufficientW_and_hasColumnNDW {k : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {C : Fin (k + 1) → Matrix ι ι ℝ} :
    HasColumnW C ↔ HasColumnSufficientW C ∧ HasColumnNDW C := by
  refine ⟨fun hW ↦ ⟨hasColumnSufficientW_of_hasColumnW hW, hW.hasColumnNDW⟩,
    fun ⟨hCSW, hNDW⟩ ↦ ?_⟩
  rcases k with _ | m
  · have hrep_eq : ∀ R, IsColumnRepresentative C R → R = C 0 := by
      intro R hR
      ext r j
      obtain ⟨i, hi⟩ := isColumnRepresentative_iff.mp hR j
      rw [Fin.eq_zero i] at hi
      exact hi r
    have hdet_ne : (C 0).det ≠ 0 :=
      (hasColumnNDW_iff_forall_det_ne_zero.mp hNDW) (C 0)
        (isColumnRepresentative_iff.mpr fun _ ↦ ⟨0, fun _ ↦ rfl⟩)
    rw [hasColumnW_iff]
    rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
    · exact Or.inr fun R hR ↦ hrep_eq R hR ▸ hneg
    · exact Or.inl fun R hR ↦ hrep_eq R hR ▸ hpos
  · exact hasColumnW_iff_hasColumnW0_and_hasColumnNDW.mpr ⟨hCSW.hasColumnW0, hNDW⟩

/-- **Three-way equivalence (`List.TFAE`) for the column `W`-property**: for any `(k + 1)`-tuple
`C : Fin (k + 1) → Matrix ι ι ℝ`, the following are equivalent:
1. `HasColumnW C`;
2. `HasColumnSufficientW C ∧ HasColumnNDW C`;
3. `HasColumnW0 C ∧ HasColumnNDW C`. -/
theorem hasColumnW_csw_ndw_tfae {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Fin (k + 1) → Matrix ι ι ℝ) :
    List.TFAE
      [ HasColumnW C,
        HasColumnSufficientW C ∧ HasColumnNDW C,
        HasColumnW0 C ∧ HasColumnNDW C ] := by
  tfae_have 1 ↔ 2 := hasColumnW_iff_hasColumnSufficientW_and_hasColumnNDW
  tfae_have 1 ↔ 3 := hasColumnW_iff_hasColumnW0_and_hasColumnNDW
  tfae_finish

/-- **Column `W` implies both `cS-W` and `W₀`**: every matrix tuple with `HasColumnW` satisfies
both `HasColumnSufficientW` and `HasColumnW0` (extending the classical `P ⊆ CS ⊆ P₀` inclusion
chain for single matrices, together with `HasColumnSufficientW.hasColumnW0` when `1 ≤ k`). -/
theorem hasColumnSufficientW_and_hasColumnW0_of_hasColumnW {k : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {C : Fin (k + 1) → Matrix ι ι ℝ} (hC : HasColumnW C) :
    HasColumnSufficientW C ∧ HasColumnW0 C :=
  ⟨hasColumnSufficientW_of_hasColumnW hC, hC.hasColumnW0⟩

/-- At `k = 0`, the singleton zero tuple `![0] : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ` vacuously
satisfies `HasColumnSufficientW` yet fails `HasColumnW0`. -/
theorem hasColumnSufficientW_and_not_hasColumnW0_singleton_zero :
    HasColumnSufficientW (![0] : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ) ∧
      ¬ HasColumnW0 (![0] : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ) := by
  refine ⟨hasColumnSufficientW_zero ![0], fun hW0 ↦ ?_⟩
  have hne := (hasColumnW0_iff_forall_pos_det_sum_mul_diagonal_ne_zero.mp hW0)
    (fun _ _ ↦ 1) (fun _ _ ↦ zero_lt_one)
  simp at hne

/-- **Sharpness of `1 ≤ k` in `HasColumnSufficientW.hasColumnW0`**: there exists a singleton matrix
tuple `C : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ` satisfying `HasColumnSufficientW C` while failing
`HasColumnW0 C`. -/
theorem exists_hasColumnSufficientW_not_hasColumnW0_zero :
    ∃ C : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ, HasColumnSufficientW C ∧ ¬ HasColumnW0 C :=
  ⟨![0], hasColumnSufficientW_and_not_hasColumnW0_singleton_zero⟩

/-! ### Planar Rotation Separation Witness (`cS-W` Without `W`) -/

/-- The singular `2 × 2` matrix `[[1, 1], [0, 0]]` arising as column representative `![0, 1]` of
`example44Tuple`. -/
def example44SingRep : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 1], ![0, 0]]

/-- Definitional expansion of `example44SingRep`. -/
theorem example44SingRep_def :
    example44SingRep = Matrix.of ![![(1 : ℝ), 1], ![0, 0]] :=
  rfl

/-- Entrywise evaluation of `example44SingRep`. -/
@[simp, grind =]
theorem example44SingRep_apply (r j : Fin 2) :
    example44SingRep r j = if r = 0 then 1 else 0 := by
  fin_cases r <;> fin_cases j <;> rfl

/-- Selecting column `0` from `example44Tuple 0 = 1` and column `1` from
`example44Tuple 1 = example44Rot` yields `example44SingRep`. -/
theorem example44SingRep_eq_columnRepresentative :
    example44SingRep = columnRepresentative example44Tuple ![0, 1] := by
  ext r j
  rw [example44SingRep_def, columnRepresentative_apply, example44Tuple_def, example44Rot_def]
  fin_cases r <;> fin_cases j <;> rfl

/-- `example44SingRep` is a column representative of `example44Tuple`. -/
theorem isColumnRepresentative_example44SingRep :
    IsColumnRepresentative example44Tuple example44SingRep := by
  rw [example44SingRep_eq_columnRepresentative]
  exact isColumnRepresentative_columnRepresentative example44Tuple ![0, 1]

/-- The determinant of `example44SingRep` vanishes. -/
theorem det_example44SingRep : example44SingRep.det = 0 := by
  rw [example44SingRep_def, Matrix.det_fin_two_of]
  norm_num

/-- `example44Tuple` does not satisfy the column `ND`-`W` property because its column representative
`example44SingRep` is singular. -/
theorem not_hasColumnNDW_example44Tuple : ¬ HasColumnNDW example44Tuple := by
  rw [hasColumnNDW_iff_forall_det_ne_zero]
  push Not
  exact ⟨example44SingRep, isColumnRepresentative_example44SingRep, det_example44SingRep⟩

/-- `example44Tuple` does not satisfy the column `W`-property. -/
theorem not_hasColumnW_example44Tuple : ¬ HasColumnW example44Tuple :=
  fun hW ↦ not_hasColumnNDW_example44Tuple hW.hasColumnNDW

/-- `example44Tuple` satisfies the column `W₀`-property. -/
theorem hasColumnW0_example44Tuple : HasColumnW0 example44Tuple :=
  hasColumnSufficientW_example44Tuple.hasColumnW0

/-- **Separation of `HasColumnSufficientW` from `HasColumnW`**: `example44Tuple` satisfies
`HasColumnSufficientW` yet fails `HasColumnW`. -/
theorem hasColumnSufficientW_and_not_hasColumnW_example44Tuple :
    HasColumnSufficientW example44Tuple ∧ ¬ HasColumnW example44Tuple :=
  ⟨hasColumnSufficientW_example44Tuple, not_hasColumnW_example44Tuple⟩

/-- Selecting column `0` from `example44Tuple 0` and column `1` from `example44Tuple 2` produces the
identity matrix `1`. -/
theorem columnRepresentative_zero_two_example44Tuple :
    columnRepresentative example44Tuple ![0, 2] = 1 := by
  ext r j
  rw [columnRepresentative_apply, example44Tuple_def]
  fin_cases r <;> fin_cases j <;> rfl

/-- The column representative `columnRepresentative example44Tuple ![0, 2]` has determinant `1`. -/
theorem det_columnRepresentative_zero_two_example44Tuple :
    (columnRepresentative example44Tuple ![0, 2]).det = 1 := by
  rw [columnRepresentative_zero_two_example44Tuple, Matrix.det_one]

/-! ### Separation of `W₀` from `cS-W` (`(I, 0, …, 0)` and `Fin 2` Pair Witness) -/

/-- The `(m + 3)`-tuple `(1, 0, …, 0)` placing the identity matrix in slot `0` and zero matrices in
all `m + 2` remaining slots (`(I, 0, 0)` at `m = 0` and `(I, 0, 0, 0)` at `m = 1`). -/
def remark2Tuple {m : ℕ} (ι : Type*) [DecidableEq ι] : Fin (m + 3) → Matrix ι ι ℝ :=
  Fin.cons 1 0

/-- Definitional expansion of `remark2Tuple`. -/
theorem remark2Tuple_def {m : ℕ} (ι : Type*) [DecidableEq ι] :
    remark2Tuple (m := m) ι = Fin.cons 1 0 :=
  rfl

/-- Leading entry of `remark2Tuple`. -/
@[simp, grind =]
theorem remark2Tuple_zero {m : ℕ} (ι : Type*) [DecidableEq ι] :
    remark2Tuple (m := m) ι 0 = 1 :=
  rfl

/-- Successor entries of `remark2Tuple`. -/
@[simp, grind =]
theorem remark2Tuple_succ {m : ℕ} (ι : Type*) [DecidableEq ι] (i : Fin (m + 2)) :
    remark2Tuple (m := m) ι i.succ = 0 :=
  rfl

/-- Every tuple `remark2Tuple ι` (`(1, 0, …, 0)`) satisfies `HasColumnW0`, since positive diagonal
scalings sum to `Matrix.diagonal (D 0)` with strictly positive determinant `∏ r, D 0 r`. -/
theorem hasColumnW0_remark2Tuple {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] :
    HasColumnW0 (remark2Tuple (m := m) ι) := by
  rw [hasColumnW0_iff_forall_pos_det_sum_mul_diagonal_ne_zero]
  intro D hD
  rw [Fin.sum_univ_succ]
  simp only [remark2Tuple_zero, remark2Tuple_succ, Matrix.one_mul, Matrix.zero_mul,
    Finset.sum_const_zero, add_zero, Matrix.det_diagonal]
  exact (Finset.prod_pos fun r _ ↦ hD 0 r).ne'

/-- Over any nonempty finite index type `ι`, `remark2Tuple ι` (`(1, 0, …, 0)` with at least two
zero trailing blocks) fails `HasColumnSufficientW`, witnessed by `x 0 = 0` and `x i.succ = 1`. -/
theorem not_hasColumnSufficientW_remark2Tuple {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] : ¬ HasColumnSufficientW (remark2Tuple (m := m) ι) := by
  rw [hasColumnSufficientW_iff]
  intro hC
  let x : Fin (m + 3) → ι → ℝ := Fin.cons 0 (fun _ _ ↦ 1)
  have hpair : ∀ i j : Fin (m + 2), i < j → 0 ≤ x i.succ * x j.succ := fun _ _ _ _ ↦ by
    simp [x]
  have hlin : remark2Tuple (m := m) ι 0 *ᵥ x 0 =
      ∑ i : Fin (m + 2), remark2Tuple (m := m) ι i.succ *ᵥ x i.succ := by
    simp [x]
  have h0 : ∀ i : Fin (m + 2), x 0 * x i.succ ≤ 0 := fun _ _ ↦ by
    simp [x]
  obtain ⟨r₀⟩ := ‹Nonempty ι›
  have h12 := congr_fun (hC x hpair hlin h0 (0 : Fin (m + 1)).succ) r₀
  have h12' : (1 : ℝ) * 1 = 0 := by
    simpa only [x, Pi.mul_apply, Pi.zero_apply, Fin.castSucc_succ, Fin.cons_succ] using h12
  norm_num at h12'

/-- **Separation of `HasColumnW0` from `HasColumnSufficientW` for `2 ≤ k`**: on every nonempty
finite index type `ι`, `remark2Tuple (m := m) ι` satisfies `HasColumnW0` yet fails
`HasColumnSufficientW`. -/
theorem hasColumnW0_and_not_hasColumnSufficientW_remark2Tuple {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] :
    HasColumnW0 (remark2Tuple (m := m) ι) ∧ ¬ HasColumnSufficientW (remark2Tuple (m := m) ι) :=
  ⟨hasColumnW0_remark2Tuple, not_hasColumnSufficientW_remark2Tuple⟩

/-- Strictly upper-triangular nilpotent `2 × 2` matrix `[[0, 1], [0, 0]]` (`P₀` but not
column-sufficient). -/
def remark2PairMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![0, 0]]

/-- Definitional expansion of `remark2PairMatrix`. -/
theorem remark2PairMatrix_def :
    remark2PairMatrix = Matrix.of ![![(0 : ℝ), 1], ![0, 0]] :=
  rfl

/-- Entrywise evaluation of `remark2PairMatrix`. -/
@[simp, grind =]
theorem remark2PairMatrix_apply (r j : Fin 2) :
    remark2PairMatrix r j = if r = 0 ∧ j = 1 then 1 else 0 := by
  fin_cases r <;> fin_cases j <;> rfl

/-- Matrix pair `![1, remark2PairMatrix]` (`k = 1`) on `Fin 2`. -/
def remark2PairTuple : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![1, remark2PairMatrix]

/-- Definitional expansion of `remark2PairTuple`. -/
theorem remark2PairTuple_def :
    remark2PairTuple = ![1, remark2PairMatrix] :=
  rfl

/-- Slot `0` of `remark2PairTuple`. -/
@[simp, grind =]
theorem remark2PairTuple_zero : remark2PairTuple 0 = 1 :=
  rfl

/-- Slot `1` of `remark2PairTuple`. -/
@[simp, grind =]
theorem remark2PairTuple_one : remark2PairTuple 1 = remark2PairMatrix :=
  rfl

/-- The matrix pair `remark2PairTuple` (`![1, [[0, 1], [0, 0]]]`) satisfies `HasColumnW0`. -/
theorem hasColumnW0_remark2PairTuple : HasColumnW0 remark2PairTuple := by
  rw [hasColumnW0_iff_forall_pos_det_sum_mul_diagonal_ne_zero]
  intro D hD
  have hsum : (∑ i : Fin 2, remark2PairTuple i * Matrix.diagonal (D i)) =
      Matrix.of ![![D 0 0, D 1 1], ![0, D 0 1]] := by
    ext r j
    simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.mul_diagonal, remark2PairTuple,
      remark2PairMatrix]
    fin_cases r <;> fin_cases j <;> simp
  rw [hsum, Matrix.det_fin_two_of]
  have hpos : 0 < D 0 0 * D 0 1 := mul_pos (hD 0 0) (hD 0 1)
  linarith

/-- The matrix pair `remark2PairTuple` (`![1, [[0, 1], [0, 0]]]`) fails `HasColumnSufficientW`,
refuted by `x = ![![1, 0], ![-1, 1]]`. -/
theorem not_hasColumnSufficientW_remark2PairTuple :
    ¬ HasColumnSufficientW remark2PairTuple := by
  rw [hasColumnSufficientW_iff]
  intro hC
  let x : Fin 2 → Fin 2 → ℝ := ![![(1 : ℝ), 0], ![-1, 1]]
  have hpair : ∀ i j : Fin 1, i < j → 0 ≤ x i.succ * x j.succ := by
    intro i j hij
    fin_cases i
    fin_cases j
    exact absurd hij (lt_irrefl _)
  have hlin : remark2PairTuple 0 *ᵥ x 0 =
      ∑ i : Fin 1, remark2PairTuple i.succ *ᵥ x i.succ := by
    ext r
    fin_cases r <;>
      simp [x, remark2PairTuple, remark2PairMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h0 : ∀ i : Fin 1, x 0 * x i.succ ≤ 0 := by
    intro i r
    fin_cases i
    fin_cases r <;> norm_num [x]
  have h01 := congr_fun (hC x hpair hlin h0 0) 0
  norm_num [x] at h01

/-- **Separation of `HasColumnW0` from `HasColumnSufficientW` at `k = 1`**: on `Fin 2` there exists
a matrix pair `C : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ` (`![1, [[0, 1], [0, 0]]]`) satisfying
`HasColumnW0 C` while failing `HasColumnSufficientW C`. -/
theorem exists_hasColumnW0_and_not_hasColumnSufficientW_pair_fin_two :
    ∃ C : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ, HasColumnW0 C ∧ ¬ HasColumnSufficientW C :=
  ⟨remark2PairTuple, hasColumnW0_remark2PairTuple, not_hasColumnSufficientW_remark2PairTuple⟩

end Papers.arxiv_2504_20377
