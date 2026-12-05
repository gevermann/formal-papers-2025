module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily McMillon, Kathryn Haymaker,
   "Hierarchical Quasi-cyclic Codes from Reed-Solomon and Polynomial Evaluation Codes",
   arXiv:2512.23872 (v1), https://arxiv.org/abs/2512.23872v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ConstacyclicCode
public import PaperLib.InformationTheory.Coding.ReedMuller.Basic
public import PaperLib.InformationTheory.Coding.ReedSolomon
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2512_23872.FieldPartition
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import TauCeti.InformationTheory.Coding.Reindex

import Mathlib.Tactic.FinCases

/-!
# Hierarchical Quasi-Cyclic Structure of Reed–Solomon and Field-Partition Evaluation Codes

This module formalizes the Kronecker product and weight-one hierarchical quasi-cyclic (HQC)
structure of Construction I binary parity-check matrices for Reed–Solomon codes, general linear
and nonlinear polynomial evaluation codes satisfying the field partition property, and generalized
Reed–Muller codes, together with the concrete matrix and parameter examples over `𝔽_4`, `𝔽_{25}`,
and `𝔽_{27}` from `arXiv:2512.23872v1`.

## Main declarations

* `Papers.arxiv_2512_23872.rsShiftSubmatrix`,
  `Papers.arxiv_2512_23872.rsShiftSubmatrix_eq_kronMatrixProd`,
  `Papers.arxiv_2512_23872.rsShiftSubmatrix_eq_hqcSubmatrix`,
  `Papers.arxiv_2512_23872.rsHQCPolyMatrix`,
  `Papers.arxiv_2512_23872.mhParityCheckMatrix_reedSolomon_block_eq_hqcSubmatrix`,
  `Papers.arxiv_2512_23872.mhParityCheckMatrix_reedSolomon_level_hqc`,
  `Papers.arxiv_2512_23872.exists_isQuasiCyclicCode_checkedBy_mhParityCheckMatrix_reedSolomon`:
  Reed–Solomon Kronecker sub-blocks, full weight-one level-$r$ HQC parity-check representation,
  intermediate level dimensions `J_i = n * p ^ (r - i)` and `L_i = p ^ (r * k - i)`, and index-$p$
  quasi-cyclicity.
* `Papers.arxiv_2512_23872.exConstruction_rsHQCPolyMatrix`,
  `Papers.arxiv_2512_23872.exGF25_shiftEvalBlock`,
  `Papers.arxiv_2512_23872.exGF25_nine_reedSolomon_hqc`,
  `Papers.arxiv_2512_23872.exGF25_fullReedSolomon_hqc`,
  `Papers.arxiv_2512_23872.exGF27_shiftEvalBlock`: concrete polynomial matrices, Reed–Solomon
  HQC representations, and sub-blocks over `𝔽_4`, `𝔽_{25}`, and `𝔽_{27}`.
* `Papers.arxiv_2512_23872.mhSetParityCheckMatrix`,
  `Papers.arxiv_2512_23872.exists_hqcPolyMatrix_of_hasFieldPartitionProperty`,
  `Papers.arxiv_2512_23872.exists_hqcPolyMatrix_mhParityCheckMatrix_of_hasFieldPartitionProperty`,
  `Papers.arxiv_2512_23872.mhParityCheckMatrix_reedMuller_block_eq_hqcSubmatrix`,
  `Papers.arxiv_2512_23872.reedMullerCode_four_two_two_hqc`: general linear and nonlinear
  field-partition HQC theorems, Reed–Muller HQC corollary, and the `[16, 6, 8]_4` `RM(4, 2, 2)`
  example.

## Source correspondence

* `arxiv-journal-version.tex`:
  `\label{ex:construction}` (lines 440–479), `\label{thm:qc}` (lines 510–526),
  `\label{prop:hqc-matrices}` (lines 530–568), `\label{thm:hqc-codes}` and Equations
  `\label{eq:polynomial}`–`\label{eq:kronecker}` (lines 572–590), `\label{ex:gf25}` and
  `\label{fig:gf25}` (lines 595–623, 968–1000), `\label{ex:gf27}` and `\label{fig:gf27}`
  (lines 625–637, 1002–1036), Example 3.6 and `\label{fig:gf25-matrix}` (lines 639–641,
  1038–1076), Corollary 3.7 (lines 645–651), Remark 3.8 (lines 653–656), and `\label{ex:RM422}`
  (lines 658–660).

## Formalization Notes

* In Example 3.4 (`\label{ex:gf25}`, lines 616–620), rows 6–9 of the displayed `9 × 25` matrix
  use `α^2 = 4 α + 4`, which has multiplicative order `3` over `𝔽_5` and cannot generate `𝔽_{25}ˣ`
  (`exGF25_nine_reedSolomon_hqc`).
* In Appendix Figure 5 (`\label{fig:gf25-matrix}`, lines 1046–1070, accompanying Example 3.6), row
  `0` (`β = 0`) and column `0` (`q(x) = 0`) print `0` instead of `1` (`x_1^0 x_0^0 = 1`, expanding
  to `I_{25}`; `exGF25_fullReedSolomon_hqc`).
-/

public section

open Finset Matrix Polynomial
open scoped BigOperators Kronecker

namespace Papers.arxiv_2512_23872

/-! ### 1. Reed–Solomon Kronecker submatrices, level-$r$ HQC structure, and index-$p$ QC theorem -/

section ReedSolomonHQC

/-- Coset cardinality identity `p ^ (r * (k - 1)) * p ^ r = (p ^ r) ^ k` when `1 ≤ k`. -/
theorem pow_rk_split (p r : ℕ) {k : ℕ} (hk1 : 1 ≤ k) :
    p ^ (r * (k - 1)) * p ^ r = (p ^ r) ^ k := by
  rw [← pow_add, ← pow_mul]
  congr 1
  have h : r * (k - 1) + r = r * (k - 1 + 1) := by ring
  rw [h, Nat.sub_add_cancel hk1]

/-- Adding a constant `Polynomial.C c` (`1 ≤ k`) to a zero-constant-term polynomial
`q_poly : Polynomial.degreeLT F k` (`q_poly.1.coeff 0 = 0`) adds `pAryIndexEquiv hcard hα c` to its
`polyDegreeLTPAryEquiv` index. -/
theorem polyDegreeLTPAryEquiv_add_C_val {F : Type*} [Field F] [Fintype F]
    {p r k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (hk1 : 1 ≤ k)
    (q_poly : Polynomial.degreeLT F k) (hq0 : q_poly.1.coeff 0 = 0) (c : F) :
    let hc_mem : Polynomial.C c ∈ Polynomial.degreeLT F k :=
      Polynomial.mem_degreeLT.mpr (Polynomial.degree_C_le.trans_lt (Nat.cast_lt.mpr hk1))
    (polyDegreeLTPAryEquiv hcard hα k (q_poly + ⟨Polynomial.C c, hc_mem⟩) : ℕ) =
      (polyDegreeLTPAryEquiv hcard hα k q_poly : ℕ) + (pAryIndexEquiv hcard hα c : ℕ) := by
  dsimp only
  rw [polyDegreeLTPAryEquiv_apply_val, polyDegreeLTPAryEquiv_apply_val]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Submodule.coe_add, Polynomial.coeff_add, Fin.val_zero, pow_zero, mul_one, hq0,
    zero_add, Polynomial.coeff_C_zero, pAryIndexEquiv_zero, Fin.val_succ,
    Polynomial.coeff_C_succ, add_zero]
  omega

/-- The `p ^ r × p ^ r` submatrix `P` of `mhParityCheckMatrix` (indexed on
`Fin (∏ _ : Fin r, p)`) for a Reed–Solomon code restricted to evaluation point `β j` and the
`p ^ r` constant shifts `{q_poly + C c | c : F}` of a zero-constant-term polynomial `q_poly`
ordered by `pAryIndexEquiv hcard hα c`. -/
noncomputable def rsShiftSubmatrix {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) {β : Fin n → F} (hβ : Function.Injective β)
    (hk1 : 1 ≤ k) (hk : k ≤ n) (q_poly : Polynomial.degreeLT F k) (j : Fin n) :
    Matrix (Fin (∏ _i : Fin r, p)) (Fin (∏ _i : Fin r, p)) (ZMod 2) :=
  let ePow : Fin (∏ _i : Fin r, p) ≃ Fin (p ^ r) := finCongr (by simp)
  let hc_mem : ∀ c : F, Polynomial.C c ∈ Polynomial.degreeLT F k := fun c ↦
    Polynomial.mem_degreeLT.mpr (Polynomial.degree_C_le.trans_lt (Nat.cast_lt.mpr hk1))
  Matrix.of fun row col ↦
    let c := (pAryIndexEquiv hcard hα).symm (ePow col)
    mhParityCheckMatrix hcard hα (TauCeti.reedSolomonCode β k) (rsPolyPAryEquiv hcard hα hβ hk)
      (j, ePow row) (polyDegreeLTPAryEquiv hcard hα k (q_poly + ⟨Polynomial.C c, hc_mem c⟩))

/-- Entry formula for `rsShiftSubmatrix`. -/
@[simp]
theorem rsShiftSubmatrix_apply {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) {β : Fin n → F} (hβ : Function.Injective β)
    (hk1 : 1 ≤ k) (hk : k ≤ n) (q_poly : Polynomial.degreeLT F k) (j : Fin n)
    (row col : Fin (∏ _i : Fin r, p)) :
    let ePow : Fin (∏ _i : Fin r, p) ≃ Fin (p ^ r) := finCongr (by simp)
    let c := (pAryIndexEquiv hcard hα).symm (ePow col)
    let hc_mem : Polynomial.C c ∈ Polynomial.degreeLT F k :=
      Polynomial.mem_degreeLT.mpr (Polynomial.degree_C_le.trans_lt (Nat.cast_lt.mpr hk1))
    rsShiftSubmatrix hcard hα hβ hk1 hk q_poly j row col =
      mhParityCheckMatrix hcard hα (TauCeti.reedSolomonCode β k) (rsPolyPAryEquiv hcard hα hβ hk)
        (j, ePow row)
        (polyDegreeLTPAryEquiv hcard hα k (q_poly + ⟨Polynomial.C c, hc_mem⟩)) := by
  rfl

/-- For any zero-constant-term polynomial `q_poly` (`q_poly.1.coeff 0 = 0`) in an
`[n, k, n - k + 1]_{p^r}` Reed–Solomon code (`1 ≤ k ≤ n`) and any evaluation coordinate `j`, the
`p ^ r` shifted polynomials `q_poly + C c` occupy the contiguous column block starting at
`polyDegreeLTPAryEquiv hcard hα k q_poly`, and the `p ^ r × p ^ r` submatrix `rsShiftSubmatrix`
equals the $r$-fold Kronecker product `I_{p, a_{r-1}} ⊗ … ⊗ I_{p, a_0}` where
`a = pAryFinDigits hcard hα (q_poly.1.eval (β j))`. -/
theorem rsShiftSubmatrix_eq_kronMatrixProd {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) {β : Fin n → F} (hβ : Function.Injective β)
    (hk1 : 1 ≤ k) (hk : k ≤ n) (q_poly : Polynomial.degreeLT F k) (hq0 : q_poly.1.coeff 0 = 0)
    (j : Fin n) :
    let ePow : Fin (∏ _i : Fin r, p) ≃ Fin (p ^ r) := finCongr (by simp)
    let a := pAryFinDigits hcard hα (q_poly.1.eval (β j))
    (∀ col : Fin (∏ _i : Fin r, p),
      let c := (pAryIndexEquiv hcard hα).symm (ePow col)
      let hc_mem : Polynomial.C c ∈ Polynomial.degreeLT F k :=
        Polynomial.mem_degreeLT.mpr (Polynomial.degree_C_le.trans_lt (Nat.cast_lt.mpr hk1))
      (polyDegreeLTPAryEquiv hcard hα k (q_poly + ⟨Polynomial.C c, hc_mem⟩) : ℕ) =
        (polyDegreeLTPAryEquiv hcard hα k q_poly : ℕ) + (ePow col : ℕ)) ∧
    rsShiftSubmatrix hcard hα hβ hk1 hk q_poly j =
      kronMatrixProd (ZMod 2) r (fun _ ↦ p) (fun i ↦ shiftedId (ZMod 2) p (a i : ℕ)) := by
  dsimp only
  refine ⟨fun col ↦ ?_, ?_⟩
  · rw [polyDegreeLTPAryEquiv_add_C_val hcard hα hk1 q_poly hq0,
      (pAryIndexEquiv hcard hα).apply_symm_apply]
  · have hEq : rsShiftSubmatrix hcard hα hβ hk1 hk q_poly j =
        shiftEvalBlock hcard hα (q_poly.1.eval (β j)) := by
      ext row col; simp [mhParityCheckMatrix_apply]
    exact hEq.trans (shiftEvalBlock_eq_kronMatrixProd hcard hα (q_poly.1.eval (β j))).1

/-- Weight-one level-$r$ HQC polynomial form of `rsShiftSubmatrix`: for `q_poly.1.coeff 0 = 0`, the
contiguous block starting at `polyDegreeLTPAryEquiv hcard hα k q_poly` equals `hqcSubmatrix` of the
monomial `∏ i, X_i^{a_i}` where `a = pAryFinDigits hcard hα (q_poly.1.eval (β j))`. -/
theorem rsShiftSubmatrix_eq_hqcSubmatrix {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) {β : Fin n → F} (hβ : Function.Injective β)
    (hk1 : 1 ≤ k) (hk : k ≤ n) (q_poly : Polynomial.degreeLT F k) (hq0 : q_poly.1.coeff 0 = 0)
    (j : Fin n) :
    let ePow : Fin (∏ _i : Fin r, p) ≃ Fin (p ^ r) := finCongr (by simp)
    let a := pAryFinDigits hcard hα (q_poly.1.eval (β j))
    (∀ col : Fin (∏ _i : Fin r, p),
      let c := (pAryIndexEquiv hcard hα).symm (ePow col)
      let hc_mem : Polynomial.C c ∈ Polynomial.degreeLT F k :=
        Polynomial.mem_degreeLT.mpr (Polynomial.degree_C_le.trans_lt (Nat.cast_lt.mpr hk1))
      (polyDegreeLTPAryEquiv hcard hα k (q_poly + ⟨Polynomial.C c, hc_mem⟩) : ℕ) =
        (polyDegreeLTPAryEquiv hcard hα k q_poly : ℕ) + (ePow col : ℕ)) ∧
    rsShiftSubmatrix hcard hα hβ hk1 hk q_poly j =
      hqcSubmatrix (ZMod 2) r (fun _ ↦ p)
        (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (a i : ℕ)) 1) := by
  dsimp only
  refine ⟨(rsShiftSubmatrix_eq_kronMatrixProd hcard hα hβ hk1 hk q_poly hq0 j).1, ?_⟩
  have hEq : rsShiftSubmatrix hcard hα hβ hk1 hk q_poly j =
      shiftEvalBlock hcard hα (q_poly.1.eval (β j)) := by
    ext row col; simp [mhParityCheckMatrix_apply]
  exact hEq.trans (shiftEvalBlock_eq_kronMatrixProd hcard hα (q_poly.1.eval (β j))).2

/-- The `ℓ`-th zero-constant-term polynomial (`ℓ : Fin (p ^ (r * (k - 1)))`) of
`Polynomial.degreeLT F k` (`1 ≤ k`) in $p$-ary lexicographic order, corresponding to index
`ℓ * p ^ r` under `polyDegreeLTPAryEquiv`. -/
noncomputable def rsZeroConstPoly {F : Type*} [Field F] [Fintype F]
    {p r k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (hk1 : 1 ≤ k) (l : Fin (p ^ (r * (k - 1)))) :
    Polynomial.degreeLT F k :=
  have hpos : 0 < p ^ r := pow_pos (Fact.out : Nat.Prime p).pos r
  have hlt : l.1 * p ^ r < (p ^ r) ^ k := by
    rw [← pow_rk_split p r hk1]; exact Nat.mul_lt_mul_of_pos_right l.2 hpos
  (polyDegreeLTPAryEquiv hcard hα k).symm ⟨l.1 * p ^ r, hlt⟩

/-- Every `rsZeroConstPoly` representative has constant term `0`, and shifting it by
`Polynomial.C ((pAryIndexEquiv hcard hα).symm b)` yields column `l * p ^ r + b` under
`polyDegreeLTPAryEquiv`. -/
theorem rsZeroConstPoly_coeff_zero_and_shift {F : Type*} [Field F] [Fintype F]
    {p r k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (hk1 : 1 ≤ k) (l : Fin (p ^ (r * (k - 1)))) :
    (rsZeroConstPoly hcard hα hk1 l).1.coeff 0 = 0 ∧
      ∀ b : Fin (p ^ r),
        let c := (pAryIndexEquiv hcard hα).symm b
        let hc_mem : Polynomial.C c ∈ Polynomial.degreeLT F k :=
          Polynomial.mem_degreeLT.mpr (Polynomial.degree_C_le.trans_lt (Nat.cast_lt.mpr hk1))
        (polyDegreeLTPAryEquiv hcard hα k
          (rsZeroConstPoly hcard hα hk1 l + ⟨Polynomial.C c, hc_mem⟩) : ℕ) =
          l.1 * p ^ r + b.1 := by
  set q_poly := rsZeroConstPoly hcard hα hk1 l
  have hpos : 0 < p ^ r := pow_pos (Fact.out : Nat.Prime p).pos r
  have hlt : l.1 * p ^ r < (p ^ r) ^ k := by
    rw [← pow_rk_split p r hk1]; exact Nat.mul_lt_mul_of_pos_right l.2 hpos
  have hq0 : q_poly.1.coeff 0 = 0 := by
    have hdig0 := pAryIndexEquiv_coeff_polyDegreeLTPAryEquiv_symm hcard hα k
      ⟨l.1 * p ^ r, hlt⟩ ⟨0, hk1⟩
    change (pAryIndexEquiv hcard hα (q_poly.1.coeff 0) : ℕ) =
      ((l.1 * p ^ r) / (p ^ r) ^ 0) % (p ^ r) at hdig0
    rw [pow_zero, Nat.div_one, Nat.mul_mod_left] at hdig0
    exact (pAryIndexEquiv hcard hα).injective
      (Fin.ext (hdig0.trans (pAryIndexEquiv_zero hcard hα).symm))
  refine ⟨hq0, fun b ↦ ?_⟩
  dsimp only
  have hq_idx : (polyDegreeLTPAryEquiv hcard hα k q_poly : ℕ) = l.1 * p ^ r := by
    dsimp only [q_poly, rsZeroConstPoly]
    rw [(polyDegreeLTPAryEquiv hcard hα k).apply_symm_apply]
  rw [polyDegreeLTPAryEquiv_add_C_val hcard hα hk1 q_poly hq0, hq_idx,
    (pAryIndexEquiv hcard hα).apply_symm_apply]

/-- The explicit `n × p ^ (r * (k - 1))` weight-one monomial polynomial parity-check matrix
`H(x_0, …, x_{r-1})` of an `[n, k, n - k + 1]_{p^r}` Reed–Solomon code, where the `(j, ℓ)` entry
is `∏ i, X_i^{a_i^{(j, ℓ)}}` for the $p$-ary expansion of `q_ℓ(β_j)`. -/
noncomputable def rsHQCPolyMatrix {F : Type*} [Field F] [Fintype F]
    {p r n k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (β : Fin n → F) (hk1 : 1 ≤ k) :
    Matrix (Fin n) (Fin (p ^ (r * (k - 1)))) (MvPolynomial (Fin r) (ZMod 2)) :=
  Matrix.of fun j l ↦
    let a := pAryFinDigits hcard hα ((rsZeroConstPoly hcard hα hk1 l).1.eval (β j))
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (a i : ℕ)) 1

/-- Entry formula for `rsHQCPolyMatrix`. -/
@[simp]
theorem rsHQCPolyMatrix_apply {F : Type*} [Field F] [Fintype F]
    {p r n k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (β : Fin n → F) (hk1 : 1 ≤ k)
    (j : Fin n) (l : Fin (p ^ (r * (k - 1)))) :
    let a := pAryFinDigits hcard hα ((rsZeroConstPoly hcard hα hk1 l).1.eval (β j))
    rsHQCPolyMatrix hcard hα β hk1 j l =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (a i : ℕ)) 1 := by
  rfl

/-- Every entry of `rsHQCPolyMatrix` is a weight-one monomial with variable degrees strictly less
than `p`, and its `hqcSubmatrix` expansion equals both the $r$-fold Kronecker product and the
`(j, ℓ)`-th `p ^ r × p ^ r` block of `mhParityCheckMatrix`. -/
theorem mhParityCheckMatrix_reedSolomon_block_eq_hqcSubmatrix
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) {β : Fin n → F} (hβ : Function.Injective β)
    (hk1 : 1 ≤ k) (hk : k ≤ n) (j : Fin n) (l : Fin (p ^ (r * (k - 1)))) :
    let ePow : Fin (∏ _i : Fin r, p) ≃ Fin (p ^ r) := finCongr (by simp)
    let eCol : Fin (p ^ (r * (k - 1))) × Fin (p ^ r) ≃ Fin ((p ^ r) ^ k) :=
      finProdFinEquiv.trans (finCongr (pow_rk_split p r hk1))
    let a := pAryFinDigits hcard hα ((rsZeroConstPoly hcard hα hk1 l).1.eval (β j))
    (∀ m ∈ (rsHQCPolyMatrix hcard hα β hk1 j l).support, ∀ i : Fin r, m i < p) ∧
    hqcSubmatrix (ZMod 2) r (fun _ ↦ p) (rsHQCPolyMatrix hcard hα β hk1 j l) =
      kronMatrixProd (ZMod 2) r (fun _ ↦ p) (fun i ↦ shiftedId (ZMod 2) p (a i : ℕ)) ∧
    ∀ row col : Fin (∏ _i : Fin r, p),
      mhParityCheckMatrix hcard hα (TauCeti.reedSolomonCode β k) (rsPolyPAryEquiv hcard hα hβ hk)
          (j, ePow row) (eCol (l, ePow col)) =
        hqcSubmatrix (ZMod 2) r (fun _ ↦ p) (rsHQCPolyMatrix hcard hα β hk1 j l) row col := by
  dsimp only
  set q_poly := rsZeroConstPoly hcard hα hk1 l
  set a := pAryFinDigits hcard hα (q_poly.1.eval (β j))
  obtain ⟨hq0, hshift⟩ := rsZeroConstPoly_coeff_zero_and_shift hcard hα hk1 l
  have hdeg : ∀ m ∈ (rsHQCPolyMatrix hcard hα β hk1 j l).support, ∀ i : Fin r, m i < p := by
    intro m hm i
    rw [rsHQCPolyMatrix_apply] at hm
    have hm_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
    subst hm_eq; simp
  have hsub_kron : hqcSubmatrix (ZMod 2) r (fun _ ↦ p) (rsHQCPolyMatrix hcard hα β hk1 j l) =
      kronMatrixProd (ZMod 2) r (fun _ ↦ p) (fun i ↦ shiftedId (ZMod 2) p (a i : ℕ)) :=
    hqcSubmatrix_monomial_one (ZMod 2) r (fun _ ↦ p) (fun i ↦ (a i : ℕ)) fun i ↦ (a i).2
  refine ⟨hdeg, hsub_kron, fun row col ↦ ?_⟩
  let ePow : Fin (∏ _i : Fin r, p) ≃ Fin (p ^ r) := finCongr (by simp)
  let eCol : Fin (p ^ (r * (k - 1))) × Fin (p ^ r) ≃ Fin ((p ^ r) ^ k) :=
    finProdFinEquiv.trans (finCongr (pow_rk_split p r hk1))
  let c := (pAryIndexEquiv hcard hα).symm (ePow col)
  have hc_mem : Polynomial.C c ∈ Polynomial.degreeLT F k :=
    Polynomial.mem_degreeLT.mpr (Polynomial.degree_C_le.trans_lt (Nat.cast_lt.mpr hk1))
  have hcol_eq : eCol (l, ePow col) =
      polyDegreeLTPAryEquiv hcard hα k (q_poly + ⟨Polynomial.C c, hc_mem⟩) := by
    apply Fin.ext
    have h1 : (eCol (l, ePow col) : ℕ) = l.1 * p ^ r + (ePow col).1 := by
      simp [eCol, finProdFinEquiv]; ring
    rw [h1, hshift (ePow col)]
  rw [hcol_eq]
  change rsShiftSubmatrix hcard hα hβ hk1 hk q_poly j row col = _
  rw [(rsShiftSubmatrix_eq_hqcSubmatrix hcard hα hβ hk1 hk q_poly hq0 j).2]
  rfl

/-- Full intermediate level-$i$ (`1 ≤ i ≤ r`) HQC structure of `mhParityCheckMatrix` for an
`[n, k, n - k + 1]_{p^r}` Reed–Solomon code: at level `i`, each block has nontrivial size
`p ≤ p ^ i`, the dimensions `J_i = n * p ^ (r - i)` and `L_i = p ^ (r * k - i)` satisfy
`J_i * p ^ i = n * p ^ r` and `L_i * p ^ i = (p ^ r) ^ k`, and there is an explicit `J_i × L_i`
$i$-variate polynomial matrix `Hpoly_i` with variable degrees `< p` whose entries are either `0` or
weight-one monomials and whose `hqcSubmatrix` blocks equal `mhParityCheckMatrix`. -/
theorem mhParityCheckMatrix_reedSolomon_level_hqc
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n k i : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) {β : Fin n → F} (hβ : Function.Injective β)
    (hk1 : 1 ≤ k) (hk : k ≤ n) (hi1 : 1 ≤ i) (hir : i ≤ r) :
    let ePowI : Fin (∏ _u : Fin i, p) ≃ Fin (p ^ i) := finCongr (by simp)
    let eRow : Fin (n * p ^ (r - i)) × Fin (p ^ i) ≃ Fin n × Fin (p ^ r) :=
      (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl (Fin (p ^ i)))).trans
        ((Equiv.prodAssoc _ _ _).trans
          (Equiv.prodCongr (Equiv.refl (Fin n))
            (finProdFinEquiv.trans (finCongr (by rw [← pow_add, Nat.sub_add_cancel hir])))))
    let eCol : Fin (p ^ (r * k - i)) × Fin (p ^ i) ≃ Fin ((p ^ r) ^ k) :=
      finProdFinEquiv.trans (finCongr (by
        have hir_rk : i ≤ r * k := le_trans hir (Nat.le_mul_of_pos_right r hk1)
        rw [← pow_add, Nat.sub_add_cancel hir_rk, pow_mul]))
    p ≤ p ^ i ∧
    ((n * p ^ (r - i)) * p ^ i = n * p ^ r) ∧
    (p ^ (r * k - i) * p ^ i = (p ^ r) ^ k) ∧
    ∃ Hpoly_i : Matrix (Fin (n * p ^ (r - i))) (Fin (p ^ (r * k - i)))
        (MvPolynomial (Fin i) (ZMod 2)),
      (∀ jI lI, ∀ m ∈ (Hpoly_i jI lI).support, ∀ u : Fin i, m u < p) ∧
      (∀ jI lI, Hpoly_i jI lI = 0 ∨ ∃ b : Fin i → Fin p,
        Hpoly_i jI lI = MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun u ↦ (b u : ℕ)) 1) ∧
      ∀ (jI : Fin (n * p ^ (r - i))) (lI : Fin (p ^ (r * k - i)))
        (rLo cLo : Fin (∏ _u : Fin i, p)),
        mhParityCheckMatrix hcard hα (TauCeti.reedSolomonCode β k) (rsPolyPAryEquiv hcard hα hβ hk)
            (eRow (jI, ePowI rLo)) (eCol (lI, ePowI cLo)) =
          hqcSubmatrix (ZMod 2) i (fun _ ↦ p) (Hpoly_i jI lI) rLo cLo := by
  dsimp only
  have hp_le_pow : p ≤ p ^ i := by
    simpa only [pow_one] using Nat.pow_le_pow_right (Fact.out : Nat.Prime p).pos hi1
  have hir_rk : i ≤ r * k := le_trans hir (Nat.le_mul_of_pos_right r hk1)
  have hdim_row : (n * p ^ (r - i)) * p ^ i = n * p ^ r := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hir]
  have hdim_col : p ^ (r * k - i) * p ^ i = (p ^ r) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hir_rk, pow_mul]
  have hcol_split : p ^ (r * (k - 1)) * p ^ (r - i) = p ^ (r * k - i) := by
    rw [← pow_add]; congr 1
    have h1 : r * k = r * (k - 1) + r := by
      calc
        r * k = r * (k - 1 + 1) := by rw [Nat.sub_add_cancel hk1]
        _ = r * (k - 1) + r := by ring
    omega
  let eL : Fin (p ^ (r * k - i)) ≃ Fin (p ^ (r * (k - 1))) × Fin (p ^ (r - i)) :=
    (finCongr hcol_split.symm).trans finProdFinEquiv.symm
  let Hpoly_i : Matrix (Fin (n * p ^ (r - i))) (Fin (p ^ (r * k - i)))
      (MvPolynomial (Fin i) (ZMod 2)) :=
    Matrix.of fun jI lI ↦
      let jp := finProdFinEquiv.symm jI
      let lp := eL lI
      let a := pAryFinDigits hcard hα ((rsZeroConstPoly hcard hα hk1 lp.1).1.eval (β jp.1))
      if ∀ v : Fin (r - i),
          (((tupleBaseEquiv p (r - i)).symm lp.2 v : ℕ) + (a ⟨i + v.1, by omega⟩ : ℕ)) % p =
            ((tupleBaseEquiv p (r - i)).symm jp.2 v : ℕ) then
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun u : Fin i ↦ (a ⟨u.1, u.2.trans_le hir⟩ : ℕ)) 1
      else 0
  refine ⟨hp_le_pow, hdim_row, hdim_col, Hpoly_i, ?_, ?_, ?_⟩
  · intro jI lI m hm u
    let jp := finProdFinEquiv.symm jI
    let lp := eL lI
    exact (shiftEvalBlock_level_hqcSubmatrix hcard hα hir
      ((rsZeroConstPoly hcard hα hk1 lp.1).1.eval (β jp.1)) jp.2 lp.2).1 m hm u
  · intro jI lI
    let jp := finProdFinEquiv.symm jI
    let lp := eL lI
    obtain h0 | hmon := (shiftEvalBlock_level_hqcSubmatrix hcard hα hir
      ((rsZeroConstPoly hcard hα hk1 lp.1).1.eval (β jp.1)) jp.2 lp.2).2.1
    · exact Or.inl h0
    · exact Or.inr ⟨fun u ↦ pAryFinDigits hcard hα
        ((rsZeroConstPoly hcard hα hk1 lp.1).1.eval (β jp.1)) ⟨u.1, u.2.trans_le hir⟩, hmon⟩
  · intro jI lI rLo cLo
    set jp := finProdFinEquiv.symm jI
    set lp := eL lI
    have hstep := (shiftEvalBlock_level_hqcSubmatrix hcard hα hir
      ((rsZeroConstPoly hcard hα hk1 lp.1).1.eval (β jp.1)) jp.2 lp.2).2.2 rLo cLo
    have hpoly_val : Hpoly_i jI lI =
        if ∀ v : Fin (r - i),
            (((tupleBaseEquiv p (r - i)).symm lp.2 v : ℕ) +
              (pAryFinDigits hcard hα ((rsZeroConstPoly hcard hα hk1 lp.1).1.eval (β jp.1))
                ⟨i + v.1, by omega⟩ : ℕ)) % p =
              ((tupleBaseEquiv p (r - i)).symm jp.2 v : ℕ) then
          MvPolynomial.monomial
            (Finsupp.equivFunOnFinite.symm fun u : Fin i ↦
              (pAryFinDigits hcard hα ((rsZeroConstPoly hcard hα hk1 lp.1).1.eval (β jp.1))
                ⟨u.1, u.2.trans_le hir⟩ : ℕ)) 1
        else 0 := rfl
    rw [hpoly_val, ← hstep]
    let ePowR : Fin (∏ _w : Fin r, p) ≃ Fin (p ^ r) := finCongr (by simp)
    let ePowI : Fin (∏ _u : Fin i, p) ≃ Fin (p ^ i) := finCongr (by simp)
    let eSplit : Fin (p ^ (r - i)) × Fin (p ^ i) ≃ Fin (∏ _w : Fin r, p) :=
      finProdFinEquiv.trans
        (finCongr (by rw [← pow_add, Nat.sub_add_cancel hir, Finset.prod_const, Finset.card_fin]))
    let eColTop : Fin (p ^ (r * (k - 1))) × Fin (p ^ r) ≃ Fin ((p ^ r) ^ k) :=
      finProdFinEquiv.trans (finCongr (pow_rk_split p r hk1))
    let eRow : Fin (n * p ^ (r - i)) × Fin (p ^ i) ≃ Fin n × Fin (p ^ r) :=
      (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl (Fin (p ^ i)))).trans
        ((Equiv.prodAssoc _ _ _).trans
          (Equiv.prodCongr (Equiv.refl (Fin n))
            (finProdFinEquiv.trans (finCongr (by rw [← pow_add, Nat.sub_add_cancel hir])))))
    let eCol : Fin (p ^ (r * k - i)) × Fin (p ^ i) ≃ Fin ((p ^ r) ^ k) :=
      finProdFinEquiv.trans (finCongr hdim_col)
    have hrow_eq : eRow (jI, ePowI rLo) = (jp.1, ePowR (eSplit (jp.2, ePowI rLo))) := by
      ext <;> simp [eRow, ePowR, eSplit, jp, finProdFinEquiv]
    have hcol_eq : eCol (lI, ePowI cLo) = eColTop (lp.1, ePowR (eSplit (lp.2, ePowI cLo))) := by
      apply Fin.ext
      have hlI_val : lI.1 = lp.1.1 * p ^ (r - i) + lp.2.1 := by
        have hsym : finProdFinEquiv lp = (finCongr hcol_split.symm) lI :=
          finProdFinEquiv.apply_symm_apply ((finCongr hcol_split.symm) lI)
        have hv : (finProdFinEquiv lp : ℕ) = lI.1 := congrArg Fin.val hsym
        have hv' : (finProdFinEquiv lp : ℕ) = lp.1.1 * p ^ (r - i) + lp.2.1 := by
          simp [finProdFinEquiv]; ring
        omega
      have hpow_r : p ^ (r - i) * p ^ i = p ^ r := by rw [← pow_add, Nat.sub_add_cancel hir]
      have hlhs : (eCol (lI, ePowI cLo) : ℕ) = lI.1 * p ^ i + (ePowI cLo).1 := by
        simp [eCol, finProdFinEquiv]; ring
      have hrhs : (eColTop (lp.1, ePowR (eSplit (lp.2, ePowI cLo))) : ℕ) =
          lp.1.1 * p ^ r + (lp.2.1 * p ^ i + (ePowI cLo).1) := by
        simp [eColTop, ePowR, eSplit, finProdFinEquiv]; ring
      rw [hlhs, hrhs, hlI_val, ← hpow_r]; ring
    rw [hrow_eq, hcol_eq]
    have hblk := (mhParityCheckMatrix_reedSolomon_block_eq_hqcSubmatrix hcard hα hβ hk1 hk
      jp.1 lp.1).2.2 (eSplit (jp.2, ePowI rLo)) (eSplit (lp.2, ePowI cLo))
    rw [hblk, rsHQCPolyMatrix_apply,
      ← (shiftEvalBlock_eq_kronMatrixProd hcard hα
        ((rsZeroConstPoly hcard hα hk1 lp.1).1.eval (β jp.1))).2]

/-- For an `[n, k, n - k + 1]_{p^r}` Reed–Solomon code (`1 ≤ r`, `1 ≤ k`, `k ≤ n`, `β` injective),
`mhParityCheckMatrix` decomposes into `(n * p ^ (r - 1)) × p ^ (r * k - 1)` circulant `p × p`
blocks, and its binary parity-check code `.checkedBy` is permutation-equivalent to a code
satisfying `TauCeti.IsQuasiCyclicCode (p ^ (r * k - 1))` of index `p`. -/
theorem exists_isQuasiCyclicCode_checkedBy_mhParityCheckMatrix_reedSolomon
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) {β : Fin n → F} (hβ : Function.Injective β)
    (hr : 1 ≤ r) (hk1 : 1 ≤ k) (hk : k ≤ n) :
    let H_rs := mhParityCheckMatrix hcard hα (TauCeti.reedSolomonCode β k)
      (rsPolyPAryEquiv hcard hα hβ hk)
    let eRow : Fin ((n * p ^ (r - 1)) * p) ≃ Fin n × Fin (p ^ r) :=
      finProdFinEquiv.symm.trans
        ((Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl (Fin p))).trans
          ((Equiv.prodAssoc _ _ _).trans
            (Equiv.prodCongr (Equiv.refl (Fin n)) (finProdFinEquiv.trans
              (finCongr (by rw [← pow_succ, Nat.sub_add_cancel hr]))))))
    let eCol : Fin (p ^ (r * k - 1) * p) ≃ Fin ((p ^ r) ^ k) :=
      finCongr (by
        have hrk : 1 ≤ r * k := Nat.mul_pos hr hk1
        rw [← pow_succ, Nat.sub_add_cancel hrk, pow_mul])
    let H_flat := H_rs.submatrix eRow eCol
    (∃ v : Fin (n * p ^ (r - 1)) → Fin (p ^ (r * k - 1)) → (Fin p → ZMod 2),
      ∀ (jB : Fin (n * p ^ (r - 1))) (lB : Fin (p ^ (r * k - 1))) (a₀ b₀ : Fin p),
        H_flat (finProdFinEquiv (jB, a₀)) (finProdFinEquiv (lB, b₀)) =
          Matrix.circulant (v jB lB) a₀ b₀) ∧
    (p ^ (r * k - 1) * p) / p ^ (r * k - 1) = p ∧
    ∃ C_qc : TauCeti.LinearCode (ZMod 2) (Fin (p ^ (r * k - 1) * p)),
      TauCeti.IsPermutationEquivalent H_rs.checkedBy C_qc ∧
        TauCeti.IsQuasiCyclicCode (p ^ (r * k - 1)) C_qc := by
  intro H_rs eRow eCol H_flat
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  obtain ⟨_, _, _, Hpoly₁, _, hdic₁, hblk₁⟩ :=
    mhParityCheckMatrix_reedSolomon_level_hqc hcard hα hβ hk1 hk (le_refl 1) hr
  let ePow1 : Fin (∏ _u : Fin 1, p) ≃ Fin p := finCongr (by simp)
  have hcirc : ∃ v : Fin (n * p ^ (r - 1)) → Fin (p ^ (r * k - 1)) → (Fin p → ZMod 2),
      ∀ (jB : Fin (n * p ^ (r - 1))) (lB : Fin (p ^ (r * k - 1))) (a₀ b₀ : Fin p),
        H_flat (finProdFinEquiv (jB, a₀)) (finProdFinEquiv (lB, b₀)) =
          Matrix.circulant (v jB lB) a₀ b₀ := by
    let v : Fin (n * p ^ (r - 1)) → Fin (p ^ (r * k - 1)) → (Fin p → ZMod 2) := fun jB lB a₀ ↦
      hqcSubmatrix (ZMod 2) 1 (fun _ ↦ p) (Hpoly₁ jB lB) (ePow1.symm a₀) (ePow1.symm ⟨0, hp_pos⟩)
    refine ⟨v, fun jB lB a₀ b₀ ↦ ?_⟩
    have hentry : H_flat (finProdFinEquiv (jB, a₀)) (finProdFinEquiv (lB, b₀)) =
        hqcSubmatrix (ZMod 2) 1 (fun _ ↦ p) (Hpoly₁ jB lB) (ePow1.symm a₀) (ePow1.symm b₀) := by
      have hb := hblk₁ jB lB (ePow1.symm a₀) (ePow1.symm b₀)
      dsimp only [H_flat, Matrix.submatrix_apply, H_rs]
      rw [← hb]
      congr 1
      · ext
        · simp [eRow, ePow1]
        · simp only [eRow, ePow1, Equiv.trans_apply, Equiv.symm_apply_apply,
            Equiv.prodCongr_apply, Equiv.refl_apply, Equiv.prodAssoc_apply, Prod.map_apply,
            finCongr_apply, Fin.val_cast]
          simp [finProdFinEquiv]
      · apply Fin.ext; simp [eCol, ePow1, finProdFinEquiv]
    rw [hentry]
    obtain hzero | ⟨bDig, hbDig⟩ := hdic₁ jB lB
    · simp [v, hzero, hqcSubmatrix_zero_const p 1 hp_pos, Matrix.circulant_apply]
    · have hkron1 : ∀ x₀ y₀ : Fin p,
          hqcSubmatrix (ZMod 2) 1 (fun _ ↦ p) (Hpoly₁ jB lB) (ePow1.symm x₀) (ePow1.symm y₀) =
            shiftedId (ZMod 2) p (bDig 0 : ℕ) x₀ y₀ := by
        intro x₀ y₀
        rw [hbDig, hqcSubmatrix_monomial_one (ZMod 2) 1 (fun _ ↦ p)
          (fun u ↦ (bDig u : ℕ)) (fun u ↦ (bDig u).2)]
        have hx : ePow1.symm x₀ = kronIndexEquiv 1 (fun _ ↦ p) (fun _ ↦ x₀) := by
          apply Fin.ext; change x₀.1 = _; simp [kronIndexEquiv_const_val, tupleBaseEquiv_apply_val]
        have hy : ePow1.symm y₀ = kronIndexEquiv 1 (fun _ ↦ p) (fun _ ↦ y₀) := by
          apply Fin.ext; change y₀.1 = _; simp [kronIndexEquiv_const_val, tupleBaseEquiv_apply_val]
        rw [hx, hy, kronMatrixProd_shiftedId_apply, shiftedId_apply]
        simp [Fin.forall_fin_one]
      suffices hvec : (fun k : Fin p ↦ if k.1 = (bDig 0 : ℕ) % p then (1 : ZMod 2) else 0) =
          v jB lB by
        rw [hkron1 a₀ b₀, shiftedId_eq_circulant, hvec]
      ext u₀
      change _ = hqcSubmatrix (ZMod 2) 1 (fun _ ↦ p) (Hpoly₁ jB lB)
        (ePow1.symm u₀) (ePow1.symm ⟨0, hp_pos⟩)
      rw [hkron1 u₀ ⟨0, hp_pos⟩, shiftedId_apply]
      simp only [zero_add, Nat.mod_eq_of_lt (bDig 0).2]
      by_cases hu : u₀.1 = (bDig 0 : ℕ)
      · simp [hu]
      · simp [hu, Ne.symm hu]
  obtain ⟨v, hv⟩ := hcirc
  have hL_pos : 1 ≤ p ^ (r * k - 1) := Nat.one_le_pow _ p hp_pos
  obtain ⟨hidx, C_qc, hperm_flat, hqc⟩ :=
    exists_isQuasiCyclicCode_of_circulant_blocks hL_pos H_flat v hv
  have hperm_rs_flat : TauCeti.IsPermutationEquivalent H_rs.checkedBy H_flat.checkedBy := by
    rw [TauCeti.isPermutationEquivalent_iff]
    refine ⟨eCol.symm, ?_⟩
    have hre : H_flat = Matrix.reindex eRow.symm eCol.symm H_rs := by ext x z; simp [H_flat]
    rw [hre, checkedBy_reindex, Equiv.symm_symm]
  exact ⟨⟨v, hv⟩, hidx, C_qc, hperm_rs_flat.trans hperm_flat, hqc⟩

end ReedSolomonHQC

/-! ### 2. Concrete Reed–Solomon HQC examples over `𝔽_4`, `𝔽_{25}`, and `𝔽_{27}` -/

section ConcreteRSExamples

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- For the `[3, 2, 2]_4` Reed–Solomon code over any 4-element field `F` (`Fintype.card F = 2 ^ 2`)
with primitive element `α` and evaluation locus `β = ![0, 1, α]`, the `3 × 4` HQC polynomial matrix
`rsHQCPolyMatrix` equals `[[1, 1, 1, 1], [1, X 0, X 1, X 1 * X 0], [1, X 1, X 1 * X 0, X 0]]`. -/
theorem exConstruction_rsHQCPolyMatrix {F : Type*} [Field F] [Fintype F]
    [CharP F 2] (hcard : Fintype.card F = 2 ^ 2) {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) :
    let X₀ : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 0
    let X₁ : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 1
    let expected : Matrix (Fin 3) (Fin 4) (MvPolynomial (Fin 2) (ZMod 2)) :=
      Matrix.of ![![1, 1, 1, 1], ![1, X₀, X₁, X₁ * X₀], ![1, X₁, X₁ * X₀, X₀]]
    let eCol : Fin (2 ^ (2 * (2 - 1))) ≃ Fin 4 := finCongr (by decide)
    Matrix.reindex (Equiv.refl (Fin 3)) eCol
      (rsHQCPolyMatrix hcard hα (![0, 1, (α : F)] : Fin 3 → F) (by decide : 1 ≤ 2)) =
      expected := by
  classical
  dsimp only
  have hchar2 : ∀ x : F, x + x = 0 := fun x ↦ by
    rw [← two_mul, show (2 : F) = ((2 : ℕ) : F) by norm_num, CharP.cast_eq_zero F 2, zero_mul]
  have hcard_units : Fintype.card Fˣ = 3 := by rw [Fintype.card_units, hcard]; decide
  have hα3 : (α : F) ^ 3 = 1 := by
    have hu : α ^ Fintype.card Fˣ = 1 := pow_card_eq_one
    rw [hcard_units] at hu
    simpa using congrArg (Units.val : Fˣ → F) hu
  have hα_ne1 : (α : F) ≠ 1 := by
    intro h1
    have hu1 : α = 1 := Units.ext h1
    have hsub : ∀ u : Fˣ, u = 1 := fun u ↦ by
      obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hα.symm ▸ Subgroup.mem_top u)
      simp [hu1]
    have hle : Fintype.card Fˣ ≤ 1 :=
      Fintype.card_le_one_iff.mpr fun a b ↦ (hsub a).trans (hsub b).symm
    omega
  have hα2 : (α : F) ^ 2 = (α : F) + 1 := by
    have hfac : ((α : F) - 1) * ((α : F) ^ 2 + (α : F) + 1) = 0 := by
      calc
        ((α : F) - 1) * ((α : F) ^ 2 + (α : F) + 1) = (α : F) ^ 3 - 1 := by ring
        _ = 0 := by rw [hα3, sub_self]
    have hsum0 : (α : F) ^ 2 + (α : F) + 1 = 0 :=
      (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hα_ne1)
    have hc := hchar2 ((α : F) + 1)
    linear_combination hsum0 - hc
  let cVec : Fin 4 → F := ![0, 1, (α : F), 1 + (α : F)]
  have hc_idx : ∀ l : Fin 4, (pAryIndexEquiv hcard hα (cVec l) : ℕ) = l.1 := by
    intro l; fin_cases l
    · exact pAryIndexEquiv_zero hcard hα
    · simpa [Fin.sum_univ_two, cVec] using
        pAryIndexEquiv_apply_sum hcard hα (![1, 0] : Fin 2 → Fin 2)
    · simpa [Fin.sum_univ_two, cVec] using
        pAryIndexEquiv_apply_sum hcard hα (![0, 1] : Fin 2 → Fin 2)
    · simpa [Fin.sum_univ_two, cVec] using
        pAryIndexEquiv_apply_sum hcard hα (![1, 1] : Fin 2 → Fin 2)
  have hpoly_l : ∀ l : Fin (2 ^ (2 * (2 - 1))),
      (rsZeroConstPoly hcard hα (by decide : 1 ≤ 2) l).1 =
        Polynomial.C (cVec ⟨l.1, l.2⟩) * Polynomial.X := by
    intro l
    have hdeg_lt : Polynomial.C (cVec ⟨l.1, l.2⟩) * Polynomial.X ∈ Polynomial.degreeLT F 2 :=
      Polynomial.mem_degreeLT.mpr ((Polynomial.degree_C_mul_X_le _).trans_lt (by decide))
    let q : Polynomial.degreeLT F 2 := ⟨Polynomial.C (cVec ⟨l.1, l.2⟩) * Polynomial.X, hdeg_lt⟩
    suffices hq : rsZeroConstPoly hcard hα (by decide : 1 ≤ 2) l = q from congrArg Subtype.val hq
    apply (polyDegreeLTPAryEquiv hcard hα 2).injective; apply Fin.ext
    have hlhs : (polyDegreeLTPAryEquiv hcard hα 2
        (rsZeroConstPoly hcard hα (by decide : 1 ≤ 2) l) : ℕ) = l.1 * 4 := by
      dsimp only [rsZeroConstPoly]
      rw [(polyDegreeLTPAryEquiv hcard hα 2).apply_symm_apply]
      rfl
    rw [hlhs, polyDegreeLTPAryEquiv_apply_val, Fin.sum_univ_two]
    simp only [q, Fin.val_zero, pow_zero, mul_one, Polynomial.coeff_mul_X_zero,
      pAryIndexEquiv_zero, zero_add, Fin.val_one, pow_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_one, hc_idx]; ring
  have hdig00 : pAryFinDigits hcard hα 0 = ![0, 0] := by
    simpa [Fin.sum_univ_two] using pAryFinDigits_sum_eq hcard hα (![0, 0] : Fin 2 → Fin 2)
  have hdig10 : pAryFinDigits hcard hα 1 = ![1, 0] := by
    simpa [Fin.sum_univ_two] using pAryFinDigits_sum_eq hcard hα (![1, 0] : Fin 2 → Fin 2)
  have hdig01 : pAryFinDigits hcard hα (α : F) = ![0, 1] := by
    simpa [Fin.sum_univ_two] using pAryFinDigits_sum_eq hcard hα (![0, 1] : Fin 2 → Fin 2)
  have hdig11 : pAryFinDigits hcard hα (1 + (α : F)) = ![1, 1] := by
    simpa [Fin.sum_univ_two] using pAryFinDigits_sum_eq hcard hα (![1, 1] : Fin 2 → Fin 2)
  have hmon00 : (MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm fun i : Fin 2 ↦ ((![0, 0] : Fin 2 → Fin 2) i : ℕ)) 1 :
      MvPolynomial (Fin 2) (ZMod 2)) = 1 := by
    have h1 : (1 : MvPolynomial (Fin 2) (ZMod 2)) = MvPolynomial.monomial 0 1 := by
      rw [MvPolynomial.monomial_zero', map_one]
    rw [h1]
    exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : ZMod 2))
      (Finsupp.ext fun i ↦ by fin_cases i <;> simp)
  have hmon10 : (MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm fun i : Fin 2 ↦ ((![1, 0] : Fin 2 → Fin 2) i : ℕ)) 1 :
      MvPolynomial (Fin 2) (ZMod 2)) = MvPolynomial.X 0 := by
    rw [show (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) = MvPolynomial.X 0 ^ 1
      from (pow_one _).symm, MvPolynomial.X_pow_eq_monomial]
    exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : ZMod 2))
      (Finsupp.ext fun i ↦ by fin_cases i <;> simp)
  have hmon01 : (MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm fun i : Fin 2 ↦ ((![0, 1] : Fin 2 → Fin 2) i : ℕ)) 1 :
      MvPolynomial (Fin 2) (ZMod 2)) = MvPolynomial.X 1 := by
    rw [show (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) = MvPolynomial.X 1 ^ 1
      from (pow_one _).symm, MvPolynomial.X_pow_eq_monomial]
    exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : ZMod 2))
      (Finsupp.ext fun i ↦ by fin_cases i <;> simp)
  have hmon11 : (MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm fun i : Fin 2 ↦ ((![1, 1] : Fin 2 → Fin 2) i : ℕ)) 1 :
      MvPolynomial (Fin 2) (ZMod 2)) = MvPolynomial.X 1 * MvPolynomial.X 0 := by
    rw [show (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) = MvPolynomial.X 1 ^ 1
      from (pow_one _).symm, show (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) =
      MvPolynomial.X 0 ^ 1 from (pow_one _).symm, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : ZMod 2))
      (Finsupp.ext fun i ↦ by fin_cases i <;> simp)
  have hmul1a : (1 + (α : F)) * (α : F) = 1 := by
    have hc := hchar2 (α : F)
    calc
      (1 + (α : F)) * (α : F) = (α : F) + (α : F) ^ 2 := by ring
      _ = ((α : F) + (α : F)) + 1 := by rw [hα2]; ring
      _ = 1 := by rw [hc, zero_add]
  have hα_mul : (α : F) * (α : F) = 1 + (α : F) := by rw [← sq, hα2, add_comm]
  refine Matrix.ext fun j l ↦ ?_
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
    rsHQCPolyMatrix_apply, hpoly_l, Matrix.of_apply]
  fin_cases j <;> fin_cases l <;>
    simp [-pAryFinDigits_apply, cVec, hα_mul, hmul1a, hdig00, hdig10, hdig01, hdig11,
      hmon00, hmon10, hmon01, hmon11]

/-- Over `𝔽_{25}` (`p = 5, r = 2`), the field element `2 α + 4` has $5$-ary digits `![4, 2]`, so
`shiftEvalBlock` equals `I_{5, 2} ⊗ I_{5, 4}` and `hqcSubmatrix` of `X_1^2 X_0^4` (matching
`(3 α + 4) α = 2 α + 4` when `α^2 = α + 3`; `\label{ex:gf25}` and `\label{fig:gf25}`). -/
theorem exGF25_shiftEvalBlock {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 5] (hcard : Fintype.card F = 5 ^ 2) {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) :
    pAryFinDigits hcard hα (2 * (α : F) + 4) = ![4, 2] ∧
    shiftEvalBlock hcard hα (2 * (α : F) + 4) =
      kronMatrixProd (ZMod 2) 2 (fun _ ↦ 5)
        (fun i ↦ shiftedId (ZMod 2) 5 ((![4, 2] : Fin 2 → Fin 5) i : ℕ)) ∧
    shiftEvalBlock hcard hα (2 * (α : F) + 4) =
      hqcSubmatrix (ZMod 2) 2 (fun _ ↦ 5) (MvPolynomial.X 1 ^ 2 * MvPolynomial.X 0 ^ 4) ∧
    ((α : F) ^ 2 = (α : F) + 3 → (3 * (α : F) + 4) * (α : F) = 2 * (α : F) + 4) := by
  have hsum : (∑ i : Fin 2, (((![4, 2] : Fin 2 → Fin 5) i : ℕ) : F) * (α : F) ^ (i : ℕ)) =
      2 * (α : F) + 4 := by simp [Fin.sum_univ_two]; ring
  have hdig : pAryFinDigits hcard hα (2 * (α : F) + 4) = ![4, 2] := by
    rw [← hsum]; exact pAryFinDigits_sum_eq hcard hα ![4, 2]
  obtain ⟨hkron, hhqc⟩ := shiftEvalBlock_eq_kronMatrixProd hcard hα (2 * (α : F) + 4)
  rw [hdig] at hkron hhqc
  have hmon : (MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm fun i : Fin 2 ↦ ((![4, 2] : Fin 2 → Fin 5) i : ℕ)) 1 :
      MvPolynomial (Fin 2) (ZMod 2)) = MvPolynomial.X 1 ^ 2 * MvPolynomial.X 0 ^ 4 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul]
    exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : ZMod 2))
      (Finsupp.ext fun i ↦ by fin_cases i <;> simp)
  rw [hmon] at hhqc
  refine ⟨hdig, hkron, hhqc, fun hα2 ↦ ?_⟩
  have h5 : (5 : F) = 0 := by simpa using (CharP.cast_eq_zero F 5)
  calc
    (3 * (α : F) + 4) * (α : F) = 3 * (α : F) ^ 2 + 4 * (α : F) := by ring
    _ = 3 * ((α : F) + 3) + 4 * (α : F) := by rw [hα2]
    _ = (2 * (α : F) + 4) + 5 * ((α : F) + 1) := by ring
    _ = 2 * (α : F) + 4 := by rw [h5, zero_mul, add_zero]

/-- Over `𝔽_{27}` (`p = 3, r = 3`), the field element `α^2 + 2` has $3$-ary digits `![2, 0, 1]`,
so `shiftEvalBlock` equals `I_{3, 1} ⊗ I_{3, 0} ⊗ I_{3, 2}` and `hqcSubmatrix` of `X_2 X_0^2`
(matching `α (α^2 + α + 2) = α^2 + 2` when `α^3 = α + 2`), while a `[4, 3, 2]_{27}` Reed–Solomon
code yields `4 × 729` polynomial and `108 × 19683` binary parity-check matrices. -/
theorem exGF27_shiftEvalBlock {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 3] (hcard : Fintype.card F = 3 ^ 3) {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) :
    pAryFinDigits hcard hα ((α : F) ^ 2 + 2) = ![2, 0, 1] ∧
    shiftEvalBlock hcard hα ((α : F) ^ 2 + 2) =
      kronMatrixProd (ZMod 2) 3 (fun _ ↦ 3)
        (fun i ↦ shiftedId (ZMod 2) 3 ((![2, 0, 1] : Fin 3 → Fin 3) i : ℕ)) ∧
    shiftEvalBlock hcard hα ((α : F) ^ 2 + 2) =
      hqcSubmatrix (ZMod 2) 3 (fun _ ↦ 3) (MvPolynomial.X 2 * MvPolynomial.X 0 ^ 2) ∧
    ((α : F) ^ 3 = (α : F) + 2 → (α : F) * ((α : F) ^ 2 + (α : F) + 2) = (α : F) ^ 2 + 2) ∧
    (3 ^ (3 * (3 - 1)) = 729 ∧ 4 * 3 ^ 3 = 108 ∧ (3 ^ 3) ^ 3 = 19683) := by
  have hsum : (∑ i : Fin 3, (((![2, 0, 1] : Fin 3 → Fin 3) i : ℕ) : F) * (α : F) ^ (i : ℕ)) =
      (α : F) ^ 2 + 2 := by simp [Fin.sum_univ_three]; ring
  have hdig : pAryFinDigits hcard hα ((α : F) ^ 2 + 2) = ![2, 0, 1] := by
    rw [← hsum]; exact pAryFinDigits_sum_eq hcard hα ![2, 0, 1]
  obtain ⟨hkron, hhqc⟩ := shiftEvalBlock_eq_kronMatrixProd hcard hα ((α : F) ^ 2 + 2)
  rw [hdig] at hkron hhqc
  have hmon : (MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm fun i : Fin 3 ↦ ((![2, 0, 1] : Fin 3 → Fin 3) i : ℕ)) 1 :
      MvPolynomial (Fin 3) (ZMod 2)) = MvPolynomial.X 2 * MvPolynomial.X 0 ^ 2 := by
    rw [show (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) (ZMod 2)) = MvPolynomial.X 2 ^ 1
      from (pow_one _).symm, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul]
    exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : ZMod 2))
      (Finsupp.ext fun i ↦ by fin_cases i <;> simp)
  rw [hmon] at hhqc
  refine ⟨hdig, hkron, hhqc, fun hα3 ↦ ?_, by decide⟩
  have h3 : (3 : F) = 0 := by simpa using (CharP.cast_eq_zero F 3)
  calc
    (α : F) * ((α : F) ^ 2 + (α : F) + 2) = (α : F) ^ 3 + (α : F) ^ 2 + 2 * (α : F) := by ring
    _ = ((α : F) + 2) + (α : F) ^ 2 + 2 * (α : F) := by rw [hα3]
    _ = ((α : F) ^ 2 + 2) + 3 * (α : F) := by ring
    _ = (α : F) ^ 2 + 2 := by rw [h3, zero_mul, add_zero]

end ConcreteRSExamples

/-! ### 3. General field-partition HQC theorems, Reed–Muller corollary, and `RM(4, 2, 2)` -/

section FieldPartitionHQC

/-- Canonical codeword bijection `TauCeti.reindex C e ≃ C` induced by a coordinate equivalence
`e : κ ≃ ι`. -/
def reindexCodeEquiv {F ι κ : Type*} [Field F] (C : TauCeti.LinearCode F ι) (e : κ ≃ ι) :
    TauCeti.reindex C e ≃ C where
  toFun y := ⟨fun i ↦ y.1 (e.symm i), by
    obtain ⟨x, hxC, hxy⟩ := TauCeti.mem_reindex.mp y.2
    convert hxC using 1
    ext i
    exact (hxy (e.symm i)).symm.trans (congrArg x (e.apply_symm_apply i))⟩
  invFun x := ⟨fun k ↦ x.1 (e k), TauCeti.mem_reindex.mpr ⟨x.1, x.2, fun _ ↦ rfl⟩⟩
  left_inv y := by ext k; simp
  right_inv x := by ext i; simp

/-- Evaluating `(reindexCodeEquiv C e).symm x` at coordinate `k` equals `x.1 (e k)`. -/
@[simp]
theorem reindexCodeEquiv_symm_coe_apply {F ι κ : Type*} [Field F]
    (C : TauCeti.LinearCode F ι) (e : κ ≃ ι) (x : C) (k : κ) :
    ((reindexCodeEquiv C e).symm x).1 k = x.1 (e k) := by
  rfl

/-- General Construction I binary `(n * p ^ r) × M` parity-check matrix for any finite code
`C : Set (Fin n → F)` (linear or nonlinear) equipped with a codeword indexing `eC : C ≃ Fin M`. -/
noncomputable def mhSetParityCheckMatrix {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n M : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (C : Set (Fin n → F)) (eC : C ≃ Fin M) :
    Matrix (Fin n × Fin (p ^ r)) (Fin M) (ZMod 2) :=
  Matrix.of fun ⟨i, b⟩ col ↦
    if (eC.symm col).1 i = (pAryIndexEquiv hcard hα).symm b then 1 else 0

/-- Entry formula for `mhSetParityCheckMatrix`. -/
@[simp]
theorem mhSetParityCheckMatrix_apply {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n M : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (C : Set (Fin n → F)) (eC : C ≃ Fin M)
    (i : Fin n) (b : Fin (p ^ r)) (col : Fin M) :
    mhSetParityCheckMatrix hcard hα C eC (i, b) col =
      if (eC.symm col).1 i = (pAryIndexEquiv hcard hα).symm b then 1 else 0 := by
  rfl

/-- On any linear code `C : TauCeti.LinearCode F (Fin n)`, `mhSetParityCheckMatrix` coincides
entrywise with `mhParityCheckMatrix`. -/
@[simp]
theorem mhSetParityCheckMatrix_coe_linearCode {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (C : TauCeti.LinearCode F (Fin n))
    (eC : C ≃ Fin ((p ^ r) ^ k)) :
    mhSetParityCheckMatrix hcard hα (C : Set (Fin n → F)) eC =
      mhParityCheckMatrix hcard hα C eC := by
  ext ⟨i, b⟩ col
  simp [mhParityCheckMatrix_apply]

/-- General HQC structure theorem for any (possibly nonlinear) polynomial evaluation code
`C : Set (Fin n → F)` satisfying `HasFieldPartitionProperty C`: ordering the `#Q₀ = L` coset
representatives and shifting each by `c ∈ F` in $p$-ary order yields an `n × L` weight-one
level-$r$ HQC polynomial matrix `Hpoly` expanding to `mhSetParityCheckMatrix`. -/
theorem exists_hqcPolyMatrix_of_hasFieldPartitionProperty
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) {C : Set (Fin n → F)}
    (hpart : HasFieldPartitionProperty C) :
    let ePow : Fin (∏ _i : Fin r, p) ≃ Fin (p ^ r) := finCongr (by simp)
    ∃ (L : ℕ) (eC : C ≃ Fin (L * p ^ r))
      (Hpoly : Matrix (Fin n) (Fin L) (MvPolynomial (Fin r) (ZMod 2))),
      (∀ j l, ∀ m ∈ (Hpoly j l).support, ∀ u : Fin r, m u < p) ∧
      (∀ j l, ∃ a : Fin r → Fin p,
        Hpoly j l = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun u ↦ (a u : ℕ)) 1 ∧
          hqcSubmatrix (ZMod 2) r (fun _ ↦ p) (Hpoly j l) =
            kronMatrixProd (ZMod 2) r (fun _ ↦ p) (fun u ↦ shiftedId (ZMod 2) p (a u : ℕ))) ∧
      ∀ (j : Fin n) (l : Fin L) (row col : Fin (∏ _i : Fin r, p)),
        mhSetParityCheckMatrix hcard hα C eC (j, ePow row) (finProdFinEquiv (l, ePow col)) =
          hqcSubmatrix (ZMod 2) r (fun _ ↦ p) (Hpoly j l) row col := by
  classical
  dsimp only
  rw [hasFieldPartitionProperty_iff] at hpart
  obtain ⟨m, β, Q₀, _, hinj, rfl⟩ := hpart
  let L := #Q₀
  let eQ₀ : Fin L ≃ Q₀ := Q₀.equivFin.symm
  let ev : Q₀ × F → (Fin n → F) := fun x j ↦ MvPolynomial.eval (β j) (x.1.1 + MvPolynomial.C x.2)
  let eRange : Q₀ × F ≃ Set.range ev := Equiv.ofInjective ev hinj
  let eC : Set.range ev ≃ Fin (L * p ^ r) :=
    eRange.symm.trans
      ((Equiv.prodCongr eQ₀.symm (pAryIndexEquiv hcard hα)).trans finProdFinEquiv)
  let Hpoly : Matrix (Fin n) (Fin L) (MvPolynomial (Fin r) (ZMod 2)) :=
    Matrix.of fun j l ↦
      let a := pAryFinDigits hcard hα (MvPolynomial.eval (β j) (eQ₀ l).1)
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun u ↦ (a u : ℕ)) 1
  refine ⟨L, eC, Hpoly, ?_, ?_, ?_⟩
  · intro j l d hd u
    dsimp only [Hpoly, Matrix.of_apply] at hd
    have hd_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
    subst hd_eq; simp
  · intro j l
    let a := pAryFinDigits hcard hα (MvPolynomial.eval (β j) (eQ₀ l).1)
    exact ⟨a, rfl, hqcSubmatrix_monomial_one (ZMod 2) r (fun _ ↦ p) (fun u ↦ (a u : ℕ))
      fun u ↦ (a u).2⟩
  · intro j l row col
    let ePow : Fin (∏ _i : Fin r, p) ≃ Fin (p ^ r) := finCongr (by simp)
    have heC_symm : (eC.symm (finProdFinEquiv (l, ePow col))).1 j =
        MvPolynomial.eval (β j) (eQ₀ l).1 + (pAryIndexEquiv hcard hα).symm (ePow col) := by
      simp [eC, eRange, ev]
    rw [mhSetParityCheckMatrix_apply, heC_symm,
      ← shiftEvalBlock_apply hcard hα (MvPolynomial.eval (β j) (eQ₀ l).1) row col,
      (shiftEvalBlock_eq_kronMatrixProd hcard hα (MvPolynomial.eval (β j) (eQ₀ l).1)).2]
    rfl

/-- Linear `[n, k, d]_{p^r}` field-partition HQC corollary: for any linear code
`C : TauCeti.LinearCode F (Fin n)` of dimension `Module.finrank F C = k` (`1 ≤ k`) satisfying
`HasFieldPartitionProperty (C : Set (Fin n → F))`, there exist a codeword indexing
`eC : C ≃ Fin ((p ^ r) ^ k)` and an `n × p ^ (r * (k - 1))` weight-one level-$r$ HQC polynomial
matrix `Hpoly` whose blocks equal `mhParityCheckMatrix hcard hα C eC`, with intermediate level
dimensions `J_i = n * p ^ (r - i)` and `L_i = p ^ (r * k - i)` for all `1 ≤ i ≤ r`. -/
theorem exists_hqcPolyMatrix_mhParityCheckMatrix_of_hasFieldPartitionProperty
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (C : TauCeti.LinearCode F (Fin n))
    (hfinrank : Module.finrank F C = k) (hk1 : 1 ≤ k)
    (hpart : HasFieldPartitionProperty (C : Set (Fin n → F))) :
    let ePow : Fin (∏ _i : Fin r, p) ≃ Fin (p ^ r) := finCongr (by simp)
    let eCol : Fin (p ^ (r * (k - 1))) × Fin (p ^ r) ≃ Fin ((p ^ r) ^ k) :=
      finProdFinEquiv.trans (finCongr (pow_rk_split p r hk1))
    (∀ i : ℕ, 1 ≤ i → i ≤ r →
      (n * p ^ (r - i)) * p ^ i = n * p ^ r ∧ p ^ (r * k - i) * p ^ i = (p ^ r) ^ k) ∧
    ∃ (eC : C ≃ Fin ((p ^ r) ^ k))
      (Hpoly : Matrix (Fin n) (Fin (p ^ (r * (k - 1)))) (MvPolynomial (Fin r) (ZMod 2))),
      (∀ j l, ∀ m ∈ (Hpoly j l).support, ∀ u : Fin r, m u < p) ∧
      (∀ j l, ∃ a : Fin r → Fin p,
        Hpoly j l = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun u ↦ (a u : ℕ)) 1) ∧
      ∀ (j : Fin n) (l : Fin (p ^ (r * (k - 1)))) (row col : Fin (∏ _i : Fin r, p)),
        mhParityCheckMatrix hcard hα C eC (j, ePow row) (eCol (l, ePow col)) =
          hqcSubmatrix (ZMod 2) r (fun _ ↦ p) (Hpoly j l) row col := by
  classical
  dsimp only
  have hdims : ∀ i : ℕ, 1 ≤ i → i ≤ r →
      (n * p ^ (r - i)) * p ^ i = n * p ^ r ∧ p ^ (r * k - i) * p ^ i = (p ^ r) ^ k := by
    intro i _ hir
    have hir_rk : i ≤ r * k := le_trans hir (Nat.le_mul_of_pos_right r hk1)
    exact ⟨by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hir],
      by rw [← pow_add, Nat.sub_add_cancel hir_rk, pow_mul]⟩
  obtain ⟨L, eCL, HpolyL, hdegL, hmonL, hblkL⟩ :=
    exists_hqcPolyMatrix_of_hasFieldPartitionProperty hcard hα hpart
  have hL_mul : L * p ^ r = (p ^ r) ^ k := by
    have hc1 : Nat.card (C : Set (Fin n → F)) = L * p ^ r := by
      simpa using Nat.card_congr eCL
    have hc2 : Nat.card (C : Set (Fin n → F)) = (p ^ r) ^ k := by
      change Nat.card C = (p ^ r) ^ k
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := C), hcard, hfinrank]
    exact hc1.symm.trans hc2
  have hL_eq : L = p ^ (r * (k - 1)) :=
    Nat.mul_right_cancel (pow_pos (Fact.out : Nat.Prime p).pos r)
      (hL_mul.trans (pow_rk_split p r hk1).symm)
  subst hL_eq
  let eC : C ≃ Fin ((p ^ r) ^ k) := eCL.trans (finCongr (pow_rk_split p r hk1))
  refine ⟨hdims, eC, HpolyL, hdegL, fun j l ↦ ?_, fun j l row col ↦ ?_⟩
  · obtain ⟨a, ha, _⟩ := hmonL j l; exact ⟨a, ha⟩
  · rw [← mhSetParityCheckMatrix_coe_linearCode, ← hblkL j l row col]
    simp [mhSetParityCheckMatrix_apply, eC]

/-- Explicit graded-lexicographic Reed–Muller HQC corollary: reindexing the evaluation points
`Fin m → F` of `TauCeti.reedMullerCode F ρ m` (`0 ≤ ρ`) onto `Fin ((p ^ r) ^ m)` via
`tuplePAryIndexEquiv` and ordering codewords via `rmPolyPAryEquiv` yields a weight-one level-$r$
HQC `mhParityCheckMatrix`. -/
theorem mhParityCheckMatrix_reedMuller_block_eq_hqcSubmatrix
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r m k : ℕ} {ρ : ℤ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (hρ : 0 ≤ ρ)
    (hk : #(TauCeti.reducedExponentsLE (Fintype.card F) ρ m) = k) :
    let n := (p ^ r) ^ m
    let C_rm := TauCeti.reindex (TauCeti.reedMullerCode F ρ m) (tuplePAryIndexEquiv hcard hα m).symm
    let hk1 : 1 ≤ k :=
      (reducedExponentsGradedLexEquiv_zero (q := Fintype.card F) Fintype.card_pos hρ m hk).choose
    let ePow : Fin (∏ _i : Fin r, p) ≃ Fin (p ^ r) := finCongr (by simp)
    let eCol : Fin (p ^ (r * (k - 1))) × Fin (p ^ r) ≃ Fin ((p ^ r) ^ k) :=
      finProdFinEquiv.trans (finCongr (pow_rk_split p r hk1))
    let eC : C_rm ≃ Fin ((p ^ r) ^ k) :=
      (reindexCodeEquiv (TauCeti.reedMullerCode F ρ m)
        (tuplePAryIndexEquiv hcard hα m).symm).trans (rmPolyPAryEquiv hcard hα hk)
    ∃ Hpoly : Matrix (Fin n) (Fin (p ^ (r * (k - 1)))) (MvPolynomial (Fin r) (ZMod 2)),
      (∀ j l, ∀ d ∈ (Hpoly j l).support, ∀ u : Fin r, d u < p) ∧
      (∀ j l, ∃ a : Fin r → Fin p,
        Hpoly j l = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun u ↦ (a u : ℕ)) 1) ∧
      ∀ (j : Fin n) (l : Fin (p ^ (r * (k - 1)))) (row col : Fin (∏ _i : Fin r, p)),
        mhParityCheckMatrix hcard hα C_rm eC (j, ePow row) (eCol (l, ePow col)) =
          hqcSubmatrix (ZMod 2) r (fun _ ↦ p) (Hpoly j l) row col := by
  dsimp only
  set n := (p ^ r) ^ m
  set C_rm := TauCeti.reindex (TauCeti.reedMullerCode F ρ m) (tuplePAryIndexEquiv hcard hα m).symm
  let hk0_ex := reducedExponentsGradedLexEquiv_zero (q := Fintype.card F) Fintype.card_pos hρ m hk
  set hk1 : 1 ≤ k := hk0_ex.choose
  have hzero_exp : (reducedExponentsGradedLexEquiv (Fintype.card F) ρ m hk ⟨0, hk1⟩).1 = 0 :=
    hk0_ex.choose_spec
  set b := (TauCeti.reedMullerCodeBasis F ρ m).reindex
    (reducedExponentsGradedLexEquiv (Fintype.card F) ρ m hk).symm with hb_def
  have hb0_apply : ∀ x : Fin m → F, (b ⟨0, hk1⟩).1 x = 1 := by
    intro x
    rw [hb_def, Module.Basis.reindex_apply, Equiv.symm_symm, TauCeti.coe_reedMullerCodeBasis_apply,
      hzero_exp, TauCeti.monomialFun_zero]
    rfl
  have hpos_pr : 0 < p ^ r := pow_pos (Fact.out : Nat.Prime p).pos r
  let qRM : Fin (p ^ (r * (k - 1))) → TauCeti.reedMullerCode F ρ m := fun l ↦
    have hlt : l.1 * p ^ r < (p ^ r) ^ k := by
      rw [← pow_rk_split p r hk1]; exact Nat.mul_lt_mul_of_pos_right l.2 hpos_pr
    (rmPolyPAryEquiv hcard hα hk).symm ⟨l.1 * p ^ r, hlt⟩
  have hqRM_c0 : ∀ l, b.repr (qRM l) ⟨0, hk1⟩ = 0 := by
    intro l
    have hlt : l.1 * p ^ r < (p ^ r) ^ k := by
      rw [← pow_rk_split p r hk1]; exact Nat.mul_lt_mul_of_pos_right l.2 hpos_pr
    have hdig := pAryIndexEquiv_repr_rmPolyPAryEquiv_symm hcard hα hk ⟨l.1 * p ^ r, hlt⟩ ⟨0, hk1⟩
    dsimp only at hdig
    rw [← hb_def, pow_zero, Nat.div_one, Nat.mul_mod_left] at hdig
    exact (pAryIndexEquiv hcard hα).injective
      (Fin.ext (hdig.trans (pAryIndexEquiv_zero hcard hα).symm))
  have hqRM_shift : ∀ (l : Fin (p ^ (r * (k - 1)))) (u : Fin (p ^ r)),
      let c := (pAryIndexEquiv hcard hα).symm u
      (rmPolyPAryEquiv hcard hα hk (qRM l + c • b ⟨0, hk1⟩) : ℕ) = l.1 * p ^ r + u.1 := by
    intro l u
    dsimp only
    set c := (pAryIndexEquiv hcard hα).symm u
    have hq_val : (rmPolyPAryEquiv hcard hα hk (qRM l) : ℕ) = l.1 * p ^ r := by
      dsimp only [qRM]; rw [(rmPolyPAryEquiv hcard hα hk).apply_symm_apply]
    rw [rmPolyPAryEquiv_apply_val, ← hb_def] at hq_val
    rw [rmPolyPAryEquiv_apply_val, ← hb_def]
    have hrepr_add : ∀ j : Fin k,
        b.repr (qRM l + c • b ⟨0, hk1⟩) j =
          b.repr (qRM l) j + c * (Finsupp.single (⟨0, hk1⟩ : Fin k) (1 : F)) j := by
      intro j
      rw [map_add, map_smul, b.repr_self, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
    obtain ⟨k', hkk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    subst hkk'
    rw [Fin.sum_univ_succ] at hq_val ⊢
    have h0_eq : (⟨0, hk1⟩ : Fin (k' + 1)) = 0 := rfl
    have hhead : b.repr (qRM l + c • b ⟨0, hk1⟩) 0 = c := by
      rw [hrepr_add 0, h0_eq, Finsupp.single_eq_same, mul_one, ← h0_eq, hqRM_c0 l, zero_add]
    have hhead_q : b.repr (qRM l) 0 = 0 := by rw [← h0_eq, hqRM_c0 l]
    rw [hhead, Fin.val_zero, pow_zero, mul_one, (pAryIndexEquiv hcard hα).apply_symm_apply]
    rw [hhead_q, Fin.val_zero, pow_zero, mul_one, pAryIndexEquiv_zero, zero_add] at hq_val
    have htail : (∑ j : Fin k',
        (pAryIndexEquiv hcard hα (b.repr (qRM l + c • b ⟨0, hk1⟩) j.succ) : ℕ) *
          (p ^ r) ^ (j.succ : ℕ)) =
        ∑ j : Fin k',
          (pAryIndexEquiv hcard hα (b.repr (qRM l) j.succ) : ℕ) * (p ^ r) ^ (j.succ : ℕ) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [hrepr_add j.succ, h0_eq, Finsupp.single_eq_of_ne (Fin.succ_ne_zero j),
          mul_zero, add_zero]
    rw [htail, hq_val]; omega
  let Hpoly : Matrix (Fin n) (Fin (p ^ (r * (k - 1)))) (MvPolynomial (Fin r) (ZMod 2)) :=
    Matrix.of fun j l ↦
      let x := (tuplePAryIndexEquiv hcard hα m).symm j
      let a := pAryFinDigits hcard hα ((qRM l).1 x)
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun u ↦ (a u : ℕ)) 1
  refine ⟨Hpoly, ?_, ?_, ?_⟩
  · intro j l d hd u
    dsimp only [Hpoly, Matrix.of_apply] at hd
    have hd_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
    subst hd_eq; simp
  · intro j l
    exact ⟨pAryFinDigits hcard hα ((qRM l).1 ((tuplePAryIndexEquiv hcard hα m).symm j)), rfl⟩
  · intro j l row col
    let ePow : Fin (∏ _i : Fin r, p) ≃ Fin (p ^ r) := finCongr (by simp)
    let eCol : Fin (p ^ (r * (k - 1))) × Fin (p ^ r) ≃ Fin ((p ^ r) ^ k) :=
      finProdFinEquiv.trans (finCongr (pow_rk_split p r hk1))
    let eC : C_rm ≃ Fin ((p ^ r) ^ k) :=
      (reindexCodeEquiv (TauCeti.reedMullerCode F ρ m)
        (tuplePAryIndexEquiv hcard hα m).symm).trans (rmPolyPAryEquiv hcard hα hk)
    let c := (pAryIndexEquiv hcard hα).symm (ePow col)
    have hcol_rm : (rmPolyPAryEquiv hcard hα hk).symm (eCol (l, ePow col)) =
        qRM l + c • b ⟨0, hk1⟩ := by
      apply (rmPolyPAryEquiv hcard hα hk).injective
      rw [(rmPolyPAryEquiv hcard hα hk).apply_symm_apply]
      apply Fin.ext
      have hlhs : (eCol (l, ePow col) : ℕ) = l.1 * p ^ r + (ePow col).1 := by
        simp [eCol, finProdFinEquiv]; ring
      rw [hlhs, ← hqRM_shift l (ePow col)]
    have heC_val : (eC.symm (eCol (l, ePow col))).1 j =
        (qRM l).1 ((tuplePAryIndexEquiv hcard hα m).symm j) + c := by
      simp only [eC, Equiv.symm_trans_apply, hcol_rm]
      rw [reindexCodeEquiv_symm_coe_apply]
      simp [hb0_apply]
    rw [mhParityCheckMatrix_apply, heC_val,
      ← shiftEvalBlock_apply hcard hα ((qRM l).1 ((tuplePAryIndexEquiv hcard hα m).symm j)) row col,
      (shiftEvalBlock_eq_kronMatrixProd hcard hα
        ((qRM l).1 ((tuplePAryIndexEquiv hcard hα m).symm j))).2]
    rfl

private lemma card_roots_le_of_ne_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {q : F[X]} (hq : q ≠ 0) :
    #(Finset.univ.filter fun b : F ↦ q.eval b = 0) ≤ q.natDegree := by
  have hsub : (Finset.univ.filter fun b : F ↦ q.eval b = 0).val ⊆ q.roots := by
    intro b hb
    rw [Finset.mem_val, Finset.mem_filter] at hb
    exact (Polynomial.mem_roots hq).mpr hb.2
  exact (Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)).trans
    (Polynomial.card_roots' q)

private lemma reedMuller_four_two_two_quad_decomp {F : Type*} [Field F] [Fintype F]
    {w : (Fin 2 → F) → F} (hw : w ∈ TauCeti.reedMullerCode F 2 2) :
    ∃ (P₀ P₁ : F[X]) (c₂ : F),
      P₀.natDegree ≤ 2 ∧ P₁.natDegree ≤ 1 ∧
        ∀ x : Fin 2 → F, w x = P₀.eval (x 0) + P₁.eval (x 0) * x 1 + c₂ * x 1 ^ 2 := by
  rw [TauCeti.reedMullerCode_def] at hw
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨i, hi, rfl⟩
    rw [Finset.mem_coe, TauCeti.mem_reducedExponentsLE_iff, Fin.sum_univ_two] at hi
    have hi2 : i 0 + i 1 ≤ 2 := by omega
    by_cases h1 : i 1 = 0
    · refine ⟨Polynomial.X ^ i 0, 0, 0, ?_, by simp, fun x ↦ ?_⟩
      · rw [Polynomial.natDegree_X_pow]; omega
      · rw [TauCeti.monomialFun_apply, Fin.prod_univ_two, h1, pow_zero, mul_one]; simp
    · by_cases h11 : i 1 = 1
      · refine ⟨0, Polynomial.X ^ i 0, 0, by simp, ?_, fun x ↦ ?_⟩
        · rw [Polynomial.natDegree_X_pow]; omega
        · rw [TauCeti.monomialFun_apply, Fin.prod_univ_two, h11, pow_one]; simp
      · have h12 : i 1 = 2 := by omega
        have h00 : i 0 = 0 := by omega
        refine ⟨0, 0, 1, by simp, by simp, fun x ↦ ?_⟩
        rw [TauCeti.monomialFun_apply, Fin.prod_univ_two, h00, h12, pow_zero, one_mul]; simp
  · exact ⟨0, 0, 0, by simp, by simp, fun _ ↦ by simp⟩
  · rintro f g _ _ ⟨P₀, P₁, c₂, hP₀, hP₁, hf⟩ ⟨Q₀, Q₁, d₂, hQ₀, hQ₁, hg⟩
    refine ⟨P₀ + Q₀, P₁ + Q₁, c₂ + d₂,
      (Polynomial.natDegree_add_le _ _).trans (max_le hP₀ hQ₀),
      (Polynomial.natDegree_add_le _ _).trans (max_le hP₁ hQ₁), fun x ↦ ?_⟩
    simp only [Pi.add_apply, hf x, hg x, Polynomial.eval_add]; ring
  · rintro a f _ ⟨P₀, P₁, c₂, hP₀, hP₁, hf⟩
    refine ⟨a • P₀, a • P₁, a * c₂,
      (Polynomial.natDegree_smul_le a P₀).trans hP₀,
      (Polynomial.natDegree_smul_le a P₁).trans hP₁, fun x ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, hf x, Polynomial.eval_smul]; ring

/-- Parameters and two-level HQC parity-check dimensions for the `[16, 6, 8]_4` generalized
Reed–Muller code `RM(4, 2, 2)` (`TauCeti.reedMullerCode F 2 2` over any field `F` of cardinality
`2 ^ 2 = 4`): code length `16`, dimension `6`, minimum Hamming distance `8`, binary parity-check
matrix size `64 × 4096`, and two-level HQC polynomial matrix size `16 × 1024`. -/
theorem reedMullerCode_four_two_two_hqc {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] (hcard : Fintype.card F = 2 ^ 2) {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) :
    let eRow : Fin (∏ _i : Fin 2, 2) ≃ Fin (2 ^ 2) := finCongr (by decide)
    let eCol : Fin 1024 × Fin (2 ^ 2) ≃ Fin ((2 ^ 2) ^ 6) :=
      finProdFinEquiv.trans (finCongr (by decide : 1024 * 2 ^ 2 = (2 ^ 2) ^ 6))
    Fintype.card (Fin 2 → F) = 16 ∧
    Module.finrank F (TauCeti.reedMullerCode F 2 2) = 6 ∧
    (TauCeti.reedMullerCode F 2 2 : Set ((Fin 2 → F) → F)).hammingMinDist = 8 ∧
    (16 * 2 ^ 2 = 64 ∧ (2 ^ 2) ^ 6 = 4096 ∧ 2 ^ (2 * (6 - 1)) = 1024) ∧
    ∃ (C_rm : TauCeti.LinearCode F (Fin 16)) (eC : C_rm ≃ Fin ((2 ^ 2) ^ 6))
      (Hpoly : Matrix (Fin 16) (Fin 1024) (MvPolynomial (Fin 2) (ZMod 2))),
      TauCeti.IsPermutationEquivalent C_rm (TauCeti.reedMullerCode F 2 2) ∧
      (∀ j l, ∀ d ∈ (Hpoly j l).support, ∀ u : Fin 2, d u < 2) ∧
      ∀ (j : Fin 16) (l : Fin 1024) (row col : Fin (∏ _i : Fin 2, 2)),
        mhParityCheckMatrix hcard hα C_rm eC (j, eRow row) (eCol (l, eRow col)) =
          hqcSubmatrix (ZMod 2) 2 (fun _ ↦ 2) (Hpoly j l) row col := by
  intro eRow eCol
  have hcard4 : Fintype.card F = 4 := by simpa using hcard
  have hlen : Fintype.card (Fin 2 → F) = 16 := by simp [hcard4]
  have hk_card : #(TauCeti.reducedExponentsLE (Fintype.card F) 2 2) = 6 := by
    rw [hcard4, TauCeti.reducedExponentsLE_def, TauCeti.reducedExponents_def]; decide
  have hdim : Module.finrank F (TauCeti.reedMullerCode F 2 2) = 6 := by
    rw [TauCeti.finrank_reedMullerCode, ← TauCeti.reducedExponentsLE_def]; exact hk_card
  have hdist : (TauCeti.reedMullerCode F 2 2 : Set ((Fin 2 → F) → F)).hammingMinDist = 8 := by
    let w₀ : (Fin 2 → F) → F := fun x ↦ x 0 * (x 0 - 1)
    have hw₀_mem : w₀ ∈ TauCeti.reedMullerCode F 2 2 := by
      have hm2 : TauCeti.monomialFun F (![2, 0] : Fin 2 → ℕ) ∈ TauCeti.reedMullerCode F 2 2 :=
        TauCeti.monomialFun_mem_reedMullerCode_of_sum_le F (by simp [Fin.sum_univ_two])
      have hm1 : TauCeti.monomialFun F (![1, 0] : Fin 2 → ℕ) ∈ TauCeti.reedMullerCode F 2 2 :=
        TauCeti.monomialFun_mem_reedMullerCode_of_sum_le F (by simp [Fin.sum_univ_two])
      convert Submodule.sub_mem _ hm2 hm1 using 1
      ext x; simp [w₀, TauCeti.monomialFun_apply, Fin.prod_univ_two]; ring
    have hw₀_norm : hammingNorm w₀ = 8 := by
      change #(Finset.univ.filter fun x : Fin 2 → F ↦ x 0 * (x 0 - 1) ≠ 0) = 8
      have hbij : #(Finset.univ.filter fun x : Fin 2 → F ↦ x 0 * (x 0 - 1) ≠ 0) =
          #((Finset.univ.filter fun a : F ↦ a * (a - 1) ≠ 0) ×ˢ (Finset.univ : Finset F)) := by
        refine Finset.card_bij (fun x _ ↦ (x 0, x 1))
          (fun x hx ↦ Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩,
              Finset.mem_univ _⟩)
          (fun x₁ _ x₂ _ h ↦ by
            have h0 := congrArg Prod.fst h; have h1 := congrArg Prod.snd h
            ext j; fin_cases j <;> assumption)
          (fun ⟨a, b⟩ hab ↦ ⟨![a, b], Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_product.mp hab).1).2⟩, rfl⟩)
      rw [hbij, Finset.card_product, Finset.card_univ, hcard4]
      have hfil : (Finset.univ.filter fun a : F ↦ a * (a - 1) ≠ 0) =
          (Finset.univ.erase (0 : F)).erase 1 := by
        ext a; simp [sub_ne_zero, and_comm]
      rw [hfil, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ 1⟩),
        Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcard4]
    have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by rw [h0, hammingNorm_zero] at hw₀_norm; omega
    have hle8 : (TauCeti.reedMullerCode F 2 2 : Set ((Fin 2 → F) → F)).hammingMinDist ≤ 8 := by
      rw [← hw₀_norm]
      exact Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) hw₀_mem hw₀_ne
    have hne_bot : (TauCeti.reedMullerCode F 2 2).toAddSubgroup ≠ ⊥ :=
      fun hb ↦ hw₀_ne (hb ▸ hw₀_mem : w₀ ∈ (⊥ : AddSubgroup ((Fin 2 → F) → F)))
    have hge8 : 8 ≤ (TauCeti.reedMullerCode F 2 2 : Set ((Fin 2 → F) → F)).hammingMinDist := by
      change 8 ≤ ((TauCeti.reedMullerCode F 2 2).toAddSubgroup :
        Set ((Fin 2 → F) → F)).hammingMinDist
      rw [Set.le_hammingMinDist_iff_hammingNorm hne_bot]
      intro w hw hw_ne
      obtain ⟨P₀, P₁, c₂, hP₀, hP₁, hw_eq⟩ := reedMuller_four_two_two_quad_decomp hw
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 2 → F)))
        (fun x ↦ w x = 0)
      rw [Finset.card_univ, hlen] at hpart
      change #(Finset.univ.filter fun x : Fin 2 → F ↦ w x = 0) + hammingNorm w = 16 at hpart
      suffices hz : #(Finset.univ.filter fun x : Fin 2 → F ↦ w x = 0) ≤ 8 by omega
      let Q : F → F[X] := fun a ↦
        Polynomial.C (P₀.eval a) + Polynomial.C (P₁.eval a) * Polynomial.X +
          Polynomial.C c₂ * Polynomial.X ^ 2
      have hsum_fib : #(Finset.univ.filter fun x : Fin 2 → F ↦ w x = 0) =
          ∑ a : F, #(Finset.univ.filter fun b : F ↦ (Q a).eval b = 0) := by
        rw [Finset.card_eq_sum_card_fiberwise
          (f := fun x : Fin 2 → F ↦ x 0) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        refine Finset.card_bij (fun x _ ↦ x 1) ?_ ?_ ?_
        · intro x hx
          obtain ⟨hxw, hxa⟩ := Finset.mem_filter.mp hx
          rw [Finset.mem_filter] at hxw ⊢
          exact ⟨Finset.mem_univ _, by simpa [Q, hw_eq x, hxa] using hxw.2⟩
        · intro x₁ hx₁ x₂ hx₂ h1
          have ha₁ := (Finset.mem_filter.mp hx₁).2
          have ha₂ := (Finset.mem_filter.mp hx₂).2
          have h0 : x₁ 0 = x₂ 0 := ha₁.trans ha₂.symm
          ext j; fin_cases j <;> assumption
        · intro b hb
          rw [Finset.mem_filter] at hb
          refine ⟨![a, b], Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ?_⟩, rfl⟩, rfl⟩
          simpa [Q, hw_eq ![a, b]] using hb.2
      rw [hsum_fib]
      by_cases hc₂ : c₂ ≠ 0
      · have hdegQ : ∀ a : F, #(Finset.univ.filter fun b : F ↦ (Q a).eval b = 0) ≤ 2 := by
          intro a
          have hQa_ne : Q a ≠ 0 := fun h0 ↦ hc₂ (by simpa [Q] using congrArg (·.coeff 2) h0)
          have hQa_deg : (Q a).natDegree ≤ 2 :=
            (Polynomial.natDegree_add_le _ _).trans (max_le
              ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
                ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))))
              (Polynomial.natDegree_C_mul_X_pow_le c₂ 2))
          exact (card_roots_le_of_ne_zero hQa_ne).trans hQa_deg
        exact (Finset.sum_le_sum fun a _ ↦ hdegQ a).trans (by simp [hcard4])
      · push Not at hc₂
        by_cases hP₁_ne : P₁ ≠ 0
        · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : F ↦ P₁.eval a = 0)]
          set S := Finset.univ.filter fun a : F ↦ P₁.eval a = 0
          set S' := Finset.univ.filter fun a : F ↦ ¬ P₁.eval a = 0
          have hS_le : #S ≤ 1 := (card_roots_le_of_ne_zero hP₁_ne).trans hP₁
          have hcompl : #S + #S' = 4 := by
            simpa [S, S', hcard4] using Finset.card_filter_add_card_filter_not
              (s := (Finset.univ : Finset F)) (fun a ↦ P₁.eval a = 0)
          have h1 : ∑ a ∈ S, #(Finset.univ.filter fun b : F ↦ (Q a).eval b = 0) ≤ #S * 4 :=
            (Finset.sum_le_sum fun a _ ↦ Finset.card_le_univ _).trans (by simp [hcard4])
          have h2 : ∑ a ∈ S', #(Finset.univ.filter fun b : F ↦ (Q a).eval b = 0) ≤ #S' * 1 := by
            have hle1 : ∀ a ∈ S', #(Finset.univ.filter fun b : F ↦ (Q a).eval b = 0) ≤ 1 := by
              intro a ha
              have ha' := (Finset.mem_filter.mp ha).2
              have hQa_ne : Q a ≠ 0 :=
                fun h0 ↦ ha' (by simpa [Q, hc₂] using congrArg (·.coeff 1) h0)
              have hQa_deg : (Q a).natDegree ≤ 1 := by
                simp only [Q, hc₂, map_zero, zero_mul, add_zero]
                exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
                  ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
              exact (card_roots_le_of_ne_zero hQa_ne).trans hQa_deg
            exact (Finset.sum_le_sum hle1).trans (by simp)
          omega
        · push Not at hP₁_ne
          have hP₀_ne : P₀ ≠ 0 :=
            fun hP₀0 ↦ hw_ne (funext fun x ↦ by simp [hw_eq x, hP₀0, hP₁_ne, hc₂])
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : F ↦ P₀.eval a = 0)]
          set S₀ := Finset.univ.filter fun a : F ↦ P₀.eval a = 0
          have hS₀_le : #S₀ ≤ 2 := (card_roots_le_of_ne_zero hP₀_ne).trans hP₀
          have h1 : ∑ a ∈ S₀, #(Finset.univ.filter fun b : F ↦ (Q a).eval b = 0) ≤ #S₀ * 4 :=
            (Finset.sum_le_sum fun a _ ↦ Finset.card_le_univ _).trans (by simp [hcard4])
          have h2 : ∑ a ∈ Finset.univ.filter (fun a : F ↦ ¬ P₀.eval a = 0),
              #(Finset.univ.filter fun b : F ↦ (Q a).eval b = 0) = 0 :=
            Finset.sum_eq_zero fun a ha ↦ Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
              fun b _ ↦ by simp [Q, hP₁_ne, hc₂, (Finset.mem_filter.mp ha).2])
          omega
    exact le_antisymm hle8 hge8
  refine ⟨hlen, hdim, hdist, by decide, ?_⟩
  obtain ⟨Hpoly0, hdeg0, _, hblk0⟩ :=
    mhParityCheckMatrix_reedMuller_block_eq_hqcSubmatrix hcard hα (by decide : (0 : ℤ) ≤ 2) hk_card
  let C_rm : TauCeti.LinearCode F (Fin 16) :=
    TauCeti.reindex (TauCeti.reedMullerCode F 2 2) (tuplePAryIndexEquiv hcard hα 2).symm
  let eC : C_rm ≃ Fin ((2 ^ 2) ^ 6) :=
    (reindexCodeEquiv (TauCeti.reedMullerCode F 2 2)
      (tuplePAryIndexEquiv hcard hα 2).symm).trans (rmPolyPAryEquiv hcard hα hk_card)
  exact ⟨C_rm, eC, Hpoly0, TauCeti.isPermutationEquivalent_reindex _ _, hdeg0,
    fun j l row col ↦ hblk0 j l row col⟩

/-- Packaging the Reed–Solomon parity-check matrix `mhParityCheckMatrix` (with flattened rows
`Fin (n * p ^ r)`) into `IsHQCRepresented` with `r` levels, uniform lifting degree `p`, and
top-level block dimensions `n × p ^ (r * (k - 1))`. -/
theorem isHQCRepresented_mhParityCheckMatrix_reedSolomon
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) {β : Fin n → F} (hβ : Function.Injective β)
    (hk1 : 1 ≤ k) (hk : k ≤ n) :
    IsHQCRepresented
      (Matrix.reindex finProdFinEquiv (Equiv.refl _)
        (mhParityCheckMatrix hcard hα (TauCeti.reedSolomonCode β k)
          (rsPolyPAryEquiv hcard hα hβ hk)))
      r n (p ^ (r * (k - 1))) (fun _ ↦ p) := by
  rw [isHQCRepresented_iff]
  have hm : n * p ^ r = n * ∏ _i : Fin r, p := by simp
  have hn : (p ^ r) ^ k = p ^ (r * (k - 1)) * ∏ _i : Fin r, p := by
    simpa using (pow_rk_split p r hk1).symm
  refine ⟨hm, hn, rsHQCPolyMatrix hcard hα β hk1, ?_, ?_⟩
  · rw [hqcValidPolyMatrix_iff]
    intro j l m hm_supp i
    exact (mhParityCheckMatrix_reedSolomon_block_eq_hqcSubmatrix hcard hα hβ hk1 hk j l).1 m
      hm_supp i
  · let eR := finProdFinEquiv.trans (finCongr hm.symm)
    let eC := finProdFinEquiv.trans (finCongr hn.symm)
    suffices hall : ∀ (p₁ : Fin n × Fin (∏ _i : Fin r, p))
        (p₂ : Fin (p ^ (r * (k - 1))) × Fin (∏ _i : Fin r, p)),
        Matrix.reindex finProdFinEquiv (Equiv.refl _)
          (mhParityCheckMatrix hcard hα (TauCeti.reedSolomonCode β k)
            (rsPolyPAryEquiv hcard hα hβ hk)) (eR p₁) (eC p₂) =
          Matrix.reindex eR eC
            (hqcMatrix (ZMod 2) r n (p ^ (r * (k - 1))) (fun _ ↦ p)
              (rsHQCPolyMatrix hcard hα β hk1)) (eR p₁) (eC p₂) by
      ext row col
      simpa only [eR.apply_symm_apply, eC.apply_symm_apply] using hall (eR.symm row) (eC.symm col)
    rintro ⟨j, r0⟩ ⟨l, c0⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.refl_symm, Equiv.refl_apply, hqcMatrix_apply]
    have hblk := (mhParityCheckMatrix_reedSolomon_block_eq_hqcSubmatrix hcard hα hβ hk1 hk
      j l).2.2 r0 c0
    have heR_eq : finProdFinEquiv.symm (eR (j, r0)) = (j, finCongr (by simp) r0) := by
      apply finProdFinEquiv.injective
      rw [finProdFinEquiv.apply_symm_apply]
      apply Fin.ext
      simp [eR, finProdFinEquiv]
    have heC_eq : eC (l, c0) =
        (finProdFinEquiv.trans (finCongr (pow_rk_split p r hk1)))
          (l, finCongr (by simp) c0) := by
      apply Fin.ext
      simp [eC, finProdFinEquiv]
    rw [heR_eq, heC_eq, hblk]

/-- Packaging any `[n, k]_q` linear evaluation code with the field partition property into
`IsHQCRepresented` with `r` levels, uniform lifting degree `p`, and block dimensions
`n × p ^ (r * (k - 1))`. -/
theorem isHQCRepresented_mhParityCheckMatrix_of_hasFieldPartitionProperty
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (C : TauCeti.LinearCode F (Fin n))
    (hfinrank : Module.finrank F C = k) (hk1 : 1 ≤ k)
    (hpart : HasFieldPartitionProperty (C : Set (Fin n → F))) :
    ∃ eC : C ≃ Fin ((p ^ r) ^ k),
      IsHQCRepresented
        (Matrix.reindex finProdFinEquiv (Equiv.refl _)
          (mhParityCheckMatrix hcard hα C eC))
        r n (p ^ (r * (k - 1))) (fun _ ↦ p) := by
  obtain ⟨_, eC, Hpoly, hdeg, _, hblk⟩ :=
    exists_hqcPolyMatrix_mhParityCheckMatrix_of_hasFieldPartitionProperty hcard hα C hfinrank
      hk1 hpart
  refine ⟨eC, ?_⟩
  rw [isHQCRepresented_iff]
  have hm : n * p ^ r = n * ∏ _i : Fin r, p := by simp
  have hn : (p ^ r) ^ k = p ^ (r * (k - 1)) * ∏ _i : Fin r, p := by
    simpa using (pow_rk_split p r hk1).symm
  refine ⟨hm, hn, Hpoly, (hqcValidPolyMatrix_iff _ _ _ _ _).mpr hdeg, ?_⟩
  let eR := finProdFinEquiv.trans (finCongr hm.symm)
  let eC' := finProdFinEquiv.trans (finCongr hn.symm)
  suffices hall : ∀ (p₁ : Fin n × Fin (∏ _i : Fin r, p))
      (p₂ : Fin (p ^ (r * (k - 1))) × Fin (∏ _i : Fin r, p)),
      Matrix.reindex finProdFinEquiv (Equiv.refl _)
        (mhParityCheckMatrix hcard hα C eC) (eR p₁) (eC' p₂) =
        Matrix.reindex eR eC'
          (hqcMatrix (ZMod 2) r n (p ^ (r * (k - 1))) (fun _ ↦ p) Hpoly) (eR p₁) (eC' p₂) by
    ext row col
    simpa only [eR.apply_symm_apply, eC'.apply_symm_apply] using hall (eR.symm row) (eC'.symm col)
  rintro ⟨j, r0⟩ ⟨l, c0⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.refl_symm, Equiv.refl_apply, hqcMatrix_apply]
  have heR_eq : finProdFinEquiv.symm (eR (j, r0)) = (j, finCongr (by simp) r0) := by
    apply finProdFinEquiv.injective
    rw [finProdFinEquiv.apply_symm_apply]
    apply Fin.ext
    simp [eR, finProdFinEquiv]
  have heC_eq : eC' (l, c0) =
      (finProdFinEquiv.trans (finCongr (pow_rk_split p r hk1)))
        (l, finCongr (by simp) c0) := by
    apply Fin.ext
    simp [eC', finProdFinEquiv]
  rw [heR_eq, heC_eq, hblk j l r0 c0]

end FieldPartitionHQC

section GF25ReedSolomonExamples

local instance instFactPrimeFiveRS : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma rsZeroConstPoly_dim_two {F : Type*} [Field F] [Fintype F] {p r : ℕ}
    [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r) {α : Fˣ}
    (hα : Subgroup.zpowers α = ⊤) (l : Fin (p ^ (r * (2 - 1)))) :
    (rsZeroConstPoly hcard hα (by decide : 1 ≤ 2) l).1 =
      Polynomial.C ((pAryIndexEquiv hcard hα).symm ⟨l.1, by simpa using l.2⟩) * Polynomial.X := by
  let c := (pAryIndexEquiv hcard hα).symm ⟨l.1, by simpa using l.2⟩
  have hdeg : Polynomial.C c * Polynomial.X ∈ Polynomial.degreeLT F 2 :=
    Polynomial.mem_degreeLT.mpr ((Polynomial.degree_C_mul_X_le _).trans_lt (by decide))
  suffices hq : rsZeroConstPoly hcard hα (by decide : 1 ≤ 2) l = ⟨_, hdeg⟩ from
    congrArg Subtype.val hq
  apply (polyDegreeLTPAryEquiv hcard hα 2).injective; apply Fin.ext
  have hlhs : (polyDegreeLTPAryEquiv hcard hα 2
      (rsZeroConstPoly hcard hα (by decide : 1 ≤ 2) l) : ℕ) = l.1 * p ^ r := by
    dsimp only [rsZeroConstPoly]; rw [(polyDegreeLTPAryEquiv hcard hα 2).apply_symm_apply]
  rw [hlhs, polyDegreeLTPAryEquiv_apply_val, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, mul_one, Polynomial.coeff_mul_X_zero, pAryIndexEquiv_zero,
    zero_add, Fin.val_one, pow_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, c,
    (pAryIndexEquiv hcard hα).apply_symm_apply]

/-- Formalization of Example 3.4 (`\label{ex:gf25}`, lines 595–623): the `[9, 2, 8]_{25}`
Reed–Solomon code on `β₉ = ![0, 1, 2, 3, 4, α, 2α, 3α, 4α]` yields a `225 × 625` Construction I
binary matrix represented at level `2` (`t = 5`) by `rsHQCPolyMatrix` (`9 × 25`), whose `(5, 19)`
entry (`β_6 = α`, `q_{20}(x) = (3α + 4)x`) is `X_1^2 X_0^4` when `α^2 = α + 3`; any unit `u` with
`u^2 = 4u + 4` (lines 616–620) satisfies `u^3 = 1` and cannot generate `Fˣ`. -/
theorem exGF25_nine_reedSolomon_hqc {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 5] (hcard : Fintype.card F = 5 ^ 2) {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) :
    let β₉ : Fin 9 → F := ![0, 1, 2, 3, 4, (α : F), 2 * (α : F), 3 * (α : F), 4 * (α : F)]
    (∃ hβ₉ : Function.Injective β₉,
      Module.finrank F (TauCeti.reedSolomonCode β₉ 2) = 2 ∧
      (TauCeti.reedSolomonCode β₉ 2 : Set (Fin 9 → F)).hammingMinDist = 8 ∧
      IsHQCRepresented (Matrix.reindex finProdFinEquiv (Equiv.refl _)
        (mhParityCheckMatrix hcard hα (TauCeti.reedSolomonCode β₉ 2)
          (rsPolyPAryEquiv hcard hα hβ₉ (by decide)))) 2 9 (5 ^ (2 * (2 - 1))) (fun _ ↦ 5) ∧
      ((α : F) ^ 2 = (α : F) + 3 → rsHQCPolyMatrix hcard hα β₉ (by decide : 1 ≤ 2) 5
        ⟨19, by decide⟩ = MvPolynomial.X 1 ^ 2 * MvPolynomial.X 0 ^ 4)) ∧
    (∀ u : Fˣ, (u : F) ^ 2 = 4 * (u : F) + 4 → u ^ 3 = 1 ∧ Subgroup.zpowers u ≠ ⊤) := by
  dsimp only
  let β₉ : Fin 9 → F := ![0, 1, 2, 3, 4, (α : F), 2 * (α : F), 3 * (α : F), 4 * (α : F)]
  let d₉ : Fin 9 → Fin 2 → Fin 5 :=
    ![![0, 0], ![1, 0], ![2, 0], ![3, 0], ![4, 0], ![0, 1], ![0, 2], ![0, 3], ![0, 4]]
  have hd₉ : ∀ j : Fin 9, pAryFinDigits hcard hα (β₉ j) = d₉ j := fun j ↦ by
    have hs : (∑ i : Fin 2, ((d₉ j i : ℕ) : F) * (α : F) ^ (i : ℕ)) = β₉ j := by
      fin_cases j <;> simp [Fin.sum_univ_two, d₉, β₉]
    rw [← hs]; exact pAryFinDigits_sum_eq hcard hα (d₉ j)
  have hβ₉ : Function.Injective β₉ := fun i j hij ↦
    (by decide : Function.Injective d₉) (by rw [← hd₉ i, ← hd₉ j, hij])
  refine ⟨⟨hβ₉, TauCeti.finrank_reedSolomonCode hβ₉ (by simp),
    by rw [TauCeti.hammingMinDist_reedSolomonCode hβ₉ (by decide) (by simp)]; decide,
    isHQCRepresented_mhParityCheckMatrix_reedSolomon hcard hα hβ₉ (by decide) (by decide),
    fun hα2 ↦ ?_⟩, fun u hu2 ↦ ?_⟩
  · rw [rsHQCPolyMatrix_apply, rsZeroConstPoly_dim_two]
    have hc19 : (pAryIndexEquiv hcard hα).symm ⟨19, by decide⟩ = 3 * (α : F) + 4 := by
      apply (pAryIndexEquiv hcard hα).injective; apply Fin.ext
      rw [(pAryIndexEquiv hcard hα).apply_symm_apply]
      have hs : 3 * (α : F) + 4 =
          ∑ i : Fin 2, (((![4, 3] : Fin 2 → Fin 5) i : ℕ) : F) * (α : F) ^ (i : ℕ) := by
        simp [Fin.sum_univ_two]; ring
      rw [hs, pAryIndexEquiv_apply_sum]; decide
    have hev : (Polynomial.C ((pAryIndexEquiv hcard hα).symm ⟨19, by decide⟩) *
        Polynomial.X).eval (β₉ 5) = 2 * (α : F) + 4 := by
      rw [hc19, show β₉ 5 = (α : F) from rfl, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      exact (exGF25_shiftEvalBlock hcard hα).2.2.2 hα2
    rw [hev, (exGF25_shiftEvalBlock hcard hα).1, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : ZMod 2))
      (Finsupp.ext fun i ↦ by fin_cases i <;> simp)
  · have h5 : (5 : F) = 0 := by simpa using (CharP.cast_eq_zero F 5)
    have hu3 : u ^ 3 = 1 := Units.ext <| sub_eq_zero.mp <| by
      calc (u : F) ^ 3 - 1 = ((u : F) - 1) * (((u : F) ^ 2 - (4 * (u : F) + 4)) +
            5 * ((u : F) + 1)) := by ring
        _ = 0 := by rw [hu2, sub_self, h5, zero_mul, add_zero, mul_zero]
    refine ⟨hu3, fun htop ↦ ?_⟩
    have h2_ne : (2 : F) ≠ 0 := fun h20 ↦ one_ne_zero (α := F) <| by
      calc (1 : F) = 3 * (2 : F) - (5 : F) := by ring
        _ = 0 := by rw [h20, h5]; ring
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp
      (htop.symm ▸ Subgroup.mem_top (Units.mk0 (2 : F) h2_ne))
    have hv3 : (Units.mk0 (2 : F) h2_ne) ^ 3 = 1 := by
      rw [← hz, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hu3, one_zpow]
    have h8 : (2 : F) ^ 3 = 1 := congrArg (Units.val : Fˣ → F) hv3
    exact one_ne_zero (α := F) <| by
      calc (1 : F) = 3 * ((2 : F) ^ 3 - 1) - 4 * (5 : F) := by ring
        _ = 0 := by rw [h8, h5]; ring

/-- Formalization of Example 3.6 and Appendix Figure 5 (`\label{fig:gf25-matrix}`, lines 639–641,
1038–1076): the `[25, 2, 24]_{25}` Reed–Solomon code on `(pAryIndexEquiv hcard hα).symm` yields a
`625 × 625` Construction I matrix represented at level `2` by `rsHQCPolyMatrix` (`25 × 25`), whose
row `0` (`β_0 = 0`) and column `0` (`q_0 = 0`) entries are `1` (expanding to `I_{25} ≠ 0`). -/
theorem exGF25_fullReedSolomon_hqc {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 5] (hcard : Fintype.card F = 5 ^ 2) {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) :
    let β₂₅ : Fin (5 ^ 2) → F := (pAryIndexEquiv hcard hα).symm
    let C₂₅ := TauCeti.reedSolomonCode β₂₅ 2
    Module.finrank F C₂₅ = 2 ∧ (C₂₅ : Set (Fin (5 ^ 2) → F)).hammingMinDist = 24 ∧
    IsHQCRepresented (Matrix.reindex finProdFinEquiv (Equiv.refl _)
      (mhParityCheckMatrix hcard hα C₂₅
        (rsPolyPAryEquiv hcard hα (pAryIndexEquiv hcard hα).symm.injective (by decide))))
      2 (5 ^ 2) (5 ^ (2 * (2 - 1))) (fun _ ↦ 5) ∧
    (∀ l, rsHQCPolyMatrix hcard hα β₂₅ (by decide : 1 ≤ 2) 0 l = 1) ∧
    (∀ j, rsHQCPolyMatrix hcard hα β₂₅ (by decide : 1 ≤ 2) j 0 = 1) ∧
    hqcSubmatrix (ZMod 2) 2 (fun _ ↦ 5) 1 = 1 ∧
    hqcSubmatrix (ZMod 2) 2 (fun _ ↦ 5) 0 = 0 ∧
    (0 : Matrix (Fin (∏ _i : Fin 2, 5)) (Fin (∏ _i : Fin 2, 5)) (ZMod 2)) ≠ 1 := by
  dsimp only
  have hβ₂₅ : Function.Injective ((pAryIndexEquiv hcard hα).symm : Fin (5 ^ 2) → F) :=
    (pAryIndexEquiv hcard hα).symm.injective
  have hβ0 : (pAryIndexEquiv hcard hα).symm 0 = 0 := by
    apply (pAryIndexEquiv hcard hα).injective; apply Fin.ext
    rw [(pAryIndexEquiv hcard hα).apply_symm_apply, pAryIndexEquiv_zero]; rfl
  have hdig0 : pAryFinDigits hcard hα 0 = 0 := by
    simpa [Fin.sum_univ_two] using pAryFinDigits_sum_eq hcard hα (0 : Fin 2 → Fin 5)
  have hmon0 : (MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm fun _ : Fin 2 ↦ (0 : ℕ)) 1 :
      MvPolynomial (Fin 2) (ZMod 2)) = 1 := by
    rw [show (Finsupp.equivFunOnFinite.symm fun _ : Fin 2 ↦ (0 : ℕ)) = 0 from
      Finsupp.ext fun _ ↦ rfl, MvPolynomial.monomial_zero', map_one]
  refine ⟨TauCeti.finrank_reedSolomonCode hβ₂₅ (by simp),
    by rw [TauCeti.hammingMinDist_reedSolomonCode hβ₂₅ (by decide) (by simp)]; decide,
    isHQCRepresented_mhParityCheckMatrix_reedSolomon hcard hα hβ₂₅ (by decide) (by decide),
    fun l ↦ ?_, fun j ↦ ?_, ?_, hqcSubmatrix_zero_const 5 2 (by decide),
    fun h01 ↦ zero_ne_one (congrFun (congrFun h01 ⟨0, by decide⟩) ⟨0, by decide⟩)⟩
  · rw [rsHQCPolyMatrix_apply, rsZeroConstPoly_dim_two, hβ0, Polynomial.eval_mul,
      Polynomial.eval_X, mul_zero, hdig0]
    simpa using hmon0
  · rw [rsHQCPolyMatrix_apply, rsZeroConstPoly_dim_two,
      show (pAryIndexEquiv hcard hα).symm ⟨(0 : Fin (5 ^ (2 * (2 - 1)))).1, by decide⟩ = 0 from hβ0,
      map_zero, zero_mul, Polynomial.eval_zero, hdig0]
    simpa using hmon0
  · rw [← hmon0, hqcSubmatrix_monomial_one (ZMod 2) 2 (fun _ ↦ 5) (fun _ ↦ 0) (fun _ ↦ by decide)]
    ext row col
    obtain ⟨rDig, rfl⟩ := (kronIndexEquiv 2 (fun _ ↦ 5)).surjective row
    obtain ⟨cDig, rfl⟩ := (kronIndexEquiv 2 (fun _ ↦ 5)).surjective col
    rw [kronMatrixProd_shiftedId_apply, Matrix.one_apply]
    have hiff : (∀ i : Fin 2, ((cDig i : ℕ) + 0) % 5 = (rDig i : ℕ)) ↔ rDig = cDig := by
      rw [funext_iff]; refine forall_congr' fun i ↦ ?_
      rw [add_zero, Nat.mod_eq_of_lt (cDig i).2, eq_comm, Fin.ext_iff]
    simp only [(kronIndexEquiv 2 (fun _ ↦ 5)).injective.eq_iff, hiff]

end GF25ReedSolomonExamples

end Papers.arxiv_2512_23872
