module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shih-Yu Chang, "Generalized Double Operator Integrals: Finite Dimensions", arXiv:2503.16239v1,
https://arxiv.org/abs/2503.16239. Original paper copyright (c) 2025 Shih-Yu Chang, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import PaperLib.Analysis.Complex.AnnulusHolder.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Auxiliary Norm, Order, Nilpotency, Hölder, and Divided-Difference Lemmas

Self-contained auxiliary lemmas supporting finite-dimensional Generalized Double Operator Integrals
(`Papers/arxiv-2503.16239`), covering the converse Frobenius triangle inequality, dictionary
order on deviation triples, commuting and strictly triangular nilpotent matrix lemmas, scalar
Hölder/Lipschitz bounds on `Complex.domainHolderSeminorm`, matrix difference power estimates, and
bivariate monomial divided differences.

## Main declarations & Source correspondence

* `SpecialCase_and_DOI_v6.tex` (`arXiv:2503.16239v1`):
  - Lemma 3 (`\label{lma:conv triangle for Frob norm}`, lines 706–825):
    `Papers.arxiv_2503_16239.le_norm_sum_frobenius`,
    `Papers.arxiv_2503_16239.converse_triangle_frobenius_norm`,
    `Papers.arxiv_2503_16239.converse_triangle_frobenius_norm_perm`, `exists_perm_antitone_norm`.
  - Lemma 4 (`\label{lma: tuple is total order}`, lines 1128–1194):
    `Papers.arxiv_2503_16239.DeviationTriple`, `Papers.arxiv_2503_16239.DeviationTriple.toLex`,
    `Papers.arxiv_2503_16239.DeviationTriple.le_iff`,
    `Papers.arxiv_2503_16239.DeviationTriple.lt_iff`,
    `Papers.arxiv_2503_16239.DeviationTriple.instLinearOrder`,
    `Papers.arxiv_2503_16239.DeviationTriple.toLexOrderIso`,
    `Papers.arxiv_2503_16239.DeviationTriple.le_refl`,
    `Papers.arxiv_2503_16239.DeviationTriple.le_antisymm`,
    `Papers.arxiv_2503_16239.DeviationTriple.le_trans`,
    `Papers.arxiv_2503_16239.DeviationTriple.le_total`,
    `Papers.arxiv_2503_16239.DeviationTriple.instOrderBot`.
  - Nilpotency helpers (`\label{prop: strict triangular form make mu nilpotent}`, lines 1232–1280):
    `Papers.arxiv_2503_16239.commute_nilpotent_linear_comb_pow_eq_zero`,
    `Papers.arxiv_2503_16239.commute_nilpotent_linear_comb_pow_pred_eq_zero`,
    `Papers.arxiv_2503_16239.isNilpotent_smul_add_smul_of_commute`,
    `Papers.arxiv_2503_16239.isNilpotent_sum_of_commute`,
    `Papers.arxiv_2503_16239.strictUpperTriangularSubalgebra`,
    `Papers.arxiv_2503_16239.strictLowerTriangularSubalgebra`,
    `Papers.arxiv_2503_16239.pow_eq_zero_of_strictUpperTriangular`,
    `Papers.arxiv_2503_16239.isNilpotent_of_strictUpperTriangular`,
    `Papers.arxiv_2503_16239.pow_eq_zero_of_strictLowerTriangular`,
    `Papers.arxiv_2503_16239.isNilpotent_of_strictLowerTriangular`.
  - Section 7.2 (`\label{eq:Holder func def}`, lines 1720–1856):
    `Papers.arxiv_2503_16239.IsHolderOn`, `Papers.arxiv_2503_16239.isHolderOn_iff_bddAbove`,
    `Papers.arxiv_2503_16239.isHolderOn_iff_exists_holderOnWith`,
    `Papers.arxiv_2503_16239.isHolderOn_iff_exists_holderOnWith_toNNReal`,
    `Papers.arxiv_2503_16239.matrix_diff_le_const_rpow`,
    `Papers.arxiv_2503_16239.matrix_diff_le_const_rpow_of_one_le`,
    `Papers.arxiv_2503_16239.frobenius_norm_le_sqrt_card_mul_of_isHermitian`,
    `Papers.arxiv_2503_16239.matrix_diff_le_const_rpow_of_isHermitian`,
    `Papers.arxiv_2503_16239.counterexample_lemma_matrix_diff_bound_unbounded_nilpotent`,
    `Papers.arxiv_2503_16239.lipschitzQuotient_le_domainHolderSeminorm`,
    `Papers.arxiv_2503_16239.domainHolderSeminorm_one_le_const_mul`,
    `Papers.arxiv_2503_16239.sup_bipartite_lipschitzQuotient_le_const_mul_domainHolderSeminorm`.
  - Bivariate polynomial divided differences (Eqs. `eq2-1`–`eq2-2`, lines 1559–1571):
    `Papers.arxiv_2503_16239.monomialDivDiff`, `Papers.arxiv_2503_16239.monomialDivDiff_succ`,
    `Papers.arxiv_2503_16239.sub_mul_monomialDivDiff`,
    `Papers.arxiv_2503_16239.monomialDivDiff_eq_div`,
    `Papers.arxiv_2503_16239.monomialDivDiff_diag`,
    `Papers.arxiv_2503_16239.monomialDivDiff_symm`,
    `Papers.arxiv_2503_16239.pow_mul_pow_eq_monomialDivDiff`,
    `Papers.arxiv_2503_16239.bivariatePoly_eq_sum_monomialDivDiff`,
    `Papers.arxiv_2503_16239.analyticAt_monomialDivDiff`.

## Formalization Notes

* Lemma `\label{lma:matrix diff bound by omega power}` (lines 1730–1784): for `0 < ω < 1`,
  restricting spectra of non-Hermitian matrices `X₁, X₂` to a bounded domain `Λ` does not bound
  `‖X₁ - X₂‖` (see `counterexample_lemma_matrix_diff_bound_unbounded_nilpotent` with `Λ = {0}`
  and `ω = 1 / 2`), and for `ω > 1` the constant `ν ^ (1 - ω)` depends on `ν` and `ω`. Both
  `matrix_diff_le_const_rpow` and `matrix_diff_le_const_rpow_of_isHermitian` give sharp repaired
  bounds.
* Lemma `\label{lma:Lip est bound by Holder est}` (lines 1787–1856): for `0 < ω < 1`, the bound
  `D₁(f) ≤ (ν') ^ (ω - 1) * D_ω(f)` requires pairwise separation `ν' ≤ ‖x - y‖` across distinct
  points of `Λ` (or restriction to pairs separated by `ν'`), and the constant depends on `ν', ω`.
* Equation `eq2-1:thm:GDOI continuity` (line 1564): `f^{[1]}_{k₁}(x₁, x₂)` has exponent typo
  `x₂^{k₂}` in place of `x₂^{k₁}`; `monomialDivDiff_eq_div` states the correct identity
  `(x₁ ^ k - x₂ ^ k) / (x₁ - x₂)`.
-/

@[expose] public section

namespace Papers.arxiv_2503_16239

open Complex Finset Matrix
open scoped NNReal

/-! ### 1. Converse Triangle Inequality for the Frobenius Norm -/

section FrobeniusTriangle

open scoped Matrix.Norms.Frobenius

/-- Converse triangle inequality for a finite family of complex matrices under the Frobenius norm,
isolating any chosen summand `k`. -/
theorem le_norm_sum_frobenius {ι ι₁ ι₂ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι₁] [Fintype ι₂] (A : ι → Matrix ι₁ ι₂ ℂ) (k : ι) :
    max 0 (‖A k‖ - ∑ i ∈ Finset.univ.erase k, ‖A i‖) ≤ ‖∑ i, A i‖ := by
  refine max_le (norm_nonneg _) ?_
  have hdecomp : A k = (∑ i, A i) - ∑ i ∈ Finset.univ.erase k, A i :=
    eq_sub_of_add_eq (Finset.add_sum_erase Finset.univ A (Finset.mem_univ k))
  have hle : ‖A k‖ ≤ ‖∑ i, A i‖ + ∑ i ∈ Finset.univ.erase k, ‖A i‖ := by
    rw [hdecomp]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
  linarith

/-- Converse triangle inequality for the Frobenius norm on `Fin (n + 1) → Matrix ι₁ ι₂ ℂ`.
This holds unconditionally without assuming decreasing norms `‖A 0‖ ≥ ‖A 1‖ ≥ ⋯ ≥ ‖A n‖`,
strictly generalizing the ordered formulation. -/
theorem converse_triangle_frobenius_norm {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {n : ℕ} (A : Fin (n + 1) → Matrix ι₁ ι₂ ℂ) :
    max 0 (‖A 0‖ - ∑ i : Fin n, ‖A i.succ‖) ≤ ‖∑ i : Fin (n + 1), A i‖ := by
  refine max_le (norm_nonneg _) ?_
  have hdecomp : A 0 = (∑ i : Fin (n + 1), A i) - ∑ i : Fin n, A i.succ := by
    rw [Fin.sum_univ_succ]
    abel
  have hle : ‖A 0‖ ≤ ‖∑ i : Fin (n + 1), A i‖ + ∑ i : Fin n, ‖A i.succ‖ := by
    rw [hdecomp]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
  linarith

/-- Permutation form of the converse triangle inequality for the Frobenius norm. -/
theorem converse_triangle_frobenius_norm_perm {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {n : ℕ} (A : Fin (n + 1) → Matrix ι₁ ι₂ ℂ) (σ : Equiv.Perm (Fin (n + 1))) :
    max 0 (‖A (σ 0)‖ - ∑ i : Fin n, ‖A (σ i.succ)‖) ≤ ‖∑ i : Fin (n + 1), A i‖ := by
  simpa only [Equiv.sum_comp σ A] using converse_triangle_frobenius_norm (fun i ↦ A (σ i))

/-- Existence of a permutation sorting a finite family of matrices in non-increasing order of
Frobenius norm. -/
theorem exists_perm_antitone_norm {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {n : ℕ} (A : Fin n → Matrix ι₁ ι₂ ℂ) :
    ∃ σ : Equiv.Perm (Fin n), Antitone (fun i ↦ ‖A (σ i)‖) :=
  ⟨Tuple.sortDesc (fun i ↦ ‖A i‖), Tuple.antitone_sortDesc (fun i ↦ ‖A i‖)⟩

end FrobeniusTriangle

/-! ### 2. Lexicographical Total Order on Deviation Triples -/

section DeviationOrder

/-- Triple `(ℓ₁, ℓ₂, r) ∈ ℕ × ℕ × ℝ≥0` quantifying the non-Hermitian GDOI discrepancy via number
of nonzero eigenvalues `nonZeroEigs`, nilpotency degree `nilpDegree`, and Frobenius norm
`frobNorm`. -/
@[ext]
structure DeviationTriple where
  /-- Number of nonzero eigenvalues. -/
  nonZeroEigs : ℕ
  /-- Nilpotency degree in the nilpotent case. -/
  nilpDegree : ℕ
  /-- Frobenius norm magnitude in `ℝ≥0`. -/
  frobNorm : ℝ≥0

namespace DeviationTriple

/-- Canonical embedding of `DeviationTriple` into the nested lexicographic product
`ℕ ×ₗ ℕ ×ₗ ℝ≥0`. -/
def toLex (t : DeviationTriple) : ℕ ×ₗ ℕ ×ₗ ℝ≥0 :=
  _root_.toLex (t.nonZeroEigs, _root_.toLex (t.nilpDegree, t.frobNorm))

/-- Definitional unfolding of `DeviationTriple.toLex`. -/
theorem toLex_def (t : DeviationTriple) :
    t.toLex = _root_.toLex (t.nonZeroEigs, _root_.toLex (t.nilpDegree, t.frobNorm)) := rfl

/-- `DeviationTriple.toLex` is injective. -/
theorem toLex_injective : Function.Injective toLex := by
  intro a b h
  rw [toLex_def, toLex_def] at h
  have h1 := congrArg ofLex h
  have h2 := congrArg (fun p : ℕ × (ℕ ×ₗ ℝ≥0) ↦ ofLex p.2) h1
  apply DeviationTriple.ext
  · exact congrArg Prod.fst h1
  · exact congrArg Prod.fst h2
  · exact congrArg Prod.snd h2

instance : Zero DeviationTriple where
  zero := ⟨0, 0, 0⟩

/-- Definitional expansion of `(0 : DeviationTriple)`. -/
theorem zero_def : (0 : DeviationTriple) = ⟨0, 0, 0⟩ := rfl

@[simp, grind =] theorem zero_nonZeroEigs : (0 : DeviationTriple).nonZeroEigs = 0 := rfl
@[simp, grind =] theorem zero_nilpDegree : (0 : DeviationTriple).nilpDegree = 0 := rfl
@[simp, grind =] theorem zero_frobNorm : (0 : DeviationTriple).frobNorm = 0 := rfl

instance : LE DeviationTriple where
  le a b :=
    a.nonZeroEigs < b.nonZeroEigs ∨
      (a.nonZeroEigs = b.nonZeroEigs ∧ a.nilpDegree < b.nilpDegree) ∨
      (a.nonZeroEigs = b.nonZeroEigs ∧ a.nilpDegree = b.nilpDegree ∧ a.frobNorm ≤ b.frobNorm)

instance : LT DeviationTriple where
  lt a b :=
    a.nonZeroEigs < b.nonZeroEigs ∨
      (a.nonZeroEigs = b.nonZeroEigs ∧ a.nilpDegree < b.nilpDegree) ∨
      (a.nonZeroEigs = b.nonZeroEigs ∧ a.nilpDegree = b.nilpDegree ∧ a.frobNorm < b.frobNorm)

/-- Exact three-clause lexicographical characterization of `≤` on `DeviationTriple`. -/
theorem le_iff {a b : DeviationTriple} :
    a ≤ b ↔ a.nonZeroEigs < b.nonZeroEigs ∨
      (a.nonZeroEigs = b.nonZeroEigs ∧ a.nilpDegree < b.nilpDegree) ∨
      (a.nonZeroEigs = b.nonZeroEigs ∧ a.nilpDegree = b.nilpDegree ∧ a.frobNorm ≤ b.frobNorm) :=
  Iff.rfl

/-- Exact three-clause lexicographical characterization of `<` on `DeviationTriple`. -/
theorem lt_iff {a b : DeviationTriple} :
    a < b ↔ a.nonZeroEigs < b.nonZeroEigs ∨
      (a.nonZeroEigs = b.nonZeroEigs ∧ a.nilpDegree < b.nilpDegree) ∨
      (a.nonZeroEigs = b.nonZeroEigs ∧ a.nilpDegree = b.nilpDegree ∧ a.frobNorm < b.frobNorm) :=
  Iff.rfl

@[simp, grind =]
theorem toLex_le_iff {a b : DeviationTriple} : a.toLex ≤ b.toLex ↔ a ≤ b := by
  simp only [toLex_def, Prod.Lex.toLex_le_toLex, le_iff]; tauto

@[simp, grind =]
theorem toLex_lt_iff {a b : DeviationTriple} : a.toLex < b.toLex ↔ a < b := by
  simp only [toLex_def, Prod.Lex.toLex_lt_toLex, lt_iff]; tauto

@[instance_reducible]
noncomputable instance : DecidableEq DeviationTriple := fun a b ↦
  decidable_of_iff
    (a.nonZeroEigs = b.nonZeroEigs ∧ a.nilpDegree = b.nilpDegree ∧ a.frobNorm = b.frobNorm)
    ⟨fun ⟨h1, h2, h3⟩ ↦ DeviationTriple.ext h1 h2 h3, by rintro rfl; exact ⟨rfl, rfl, rfl⟩⟩

@[instance_reducible]
noncomputable instance : DecidableRel (· ≤ · : DeviationTriple → DeviationTriple → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (a.nonZeroEigs < b.nonZeroEigs ∨
    (a.nonZeroEigs = b.nonZeroEigs ∧ a.nilpDegree < b.nilpDegree) ∨
    (a.nonZeroEigs = b.nonZeroEigs ∧ a.nilpDegree = b.nilpDegree ∧ a.frobNorm ≤ b.frobNorm)))

@[instance_reducible]
noncomputable instance : DecidableRel (· < · : DeviationTriple → DeviationTriple → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (a.nonZeroEigs < b.nonZeroEigs ∨
    (a.nonZeroEigs = b.nonZeroEigs ∧ a.nilpDegree < b.nilpDegree) ∨
    (a.nonZeroEigs = b.nonZeroEigs ∧ a.nilpDegree = b.nilpDegree ∧ a.frobNorm < b.frobNorm)))

/-- Total linear order on `DeviationTriple` under lexicographical ordering. -/
noncomputable instance instLinearOrder : LinearOrder DeviationTriple where
  le_refl a := by rw [← toLex_le_iff]
  le_trans _ _ _ hab hbc := by rw [← toLex_le_iff] at hab hbc ⊢; exact hab.trans hbc
  le_antisymm _ _ hab hba := by
    rw [← toLex_le_iff] at hab hba; exact toLex_injective (_root_.le_antisymm hab hba)
  le_total a b := by simp only [← toLex_le_iff]; exact _root_.le_total a.toLex b.toLex
  lt_iff_le_not_ge a b := by
    simp only [← toLex_le_iff, ← toLex_lt_iff]; exact _root_.lt_iff_le_not_ge
  toDecidableLE := inferInstance
  toDecidableLT := inferInstance
  toDecidableEq := inferInstance

/-- `DeviationTriple` is order-isomorphic to `ℕ ×ₗ ℕ ×ₗ ℝ≥0`. -/
noncomputable def toLexOrderIso : DeviationTriple ≃o ℕ ×ₗ ℕ ×ₗ ℝ≥0 where
  toFun := toLex
  invFun p := ⟨(ofLex p).1, (ofLex (ofLex p).2).1, (ofLex (ofLex p).2).2⟩
  left_inv t := by ext <;> rfl
  right_inv _ := rfl
  map_rel_iff' := toLex_le_iff

/-- Reflexivity of the lexicographical order on `DeviationTriple`. -/
protected theorem le_refl (a : DeviationTriple) : a ≤ a := _root_.le_refl a

/-- Antisymmetry of the lexicographical order on `DeviationTriple`. -/
protected theorem le_antisymm {a b : DeviationTriple} (hab : a ≤ b) (hba : b ≤ a) : a = b :=
  _root_.le_antisymm hab hba

/-- Transitivity of the lexicographical order on `DeviationTriple`. -/
protected theorem le_trans {a b c : DeviationTriple} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c :=
  _root_.le_trans hab hbc

/-- Totality of the lexicographical order on `DeviationTriple`. -/
protected theorem le_total (a b : DeviationTriple) : a ≤ b ∨ b ≤ a := _root_.le_total a b

/-- `0 = ⟨0, 0, 0⟩` is the least element of `DeviationTriple`. -/
instance instOrderBot : OrderBot DeviationTriple where
  bot := 0
  bot_le a := by
    rw [← toLex_le_iff, toLex_def, toLex_def]
    exact bot_le

@[simp, grind =] theorem bot_eq_zero : (⊥ : DeviationTriple) = 0 := rfl

end DeviationTriple

end DeviationOrder

/-! ### 3. Commuting Nilpotent Linear Combinations and Strictly Triangular Matrices -/

section NilpotentHelpers

/-- If `A₁, A₂ : Matrix ι ι ℂ` commute and satisfy `A₁ ^ k₁ = 0` and `A₂ ^ k₂ = 0`, then any
linear combination `(a • A₁ + b • A₂) ^ (k₁ + k₂) = 0`. -/
theorem commute_nilpotent_linear_comb_pow_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A₁ A₂ : Matrix ι ι ℂ} (hcomm : Commute A₁ A₂) {k₁ k₂ : ℕ}
    (hk₁ : A₁ ^ k₁ = 0) (hk₂ : A₂ ^ k₂ = 0) (a b : ℂ) :
    (a • A₁ + b • A₂) ^ (k₁ + k₂) = 0 := by
  have hc : Commute (a • A₁) (b • A₂) := (hcomm.smul_left a).smul_right b
  have ha : (a • A₁) ^ k₁ = 0 := by rw [smul_pow, hk₁, smul_zero]
  have hb : (b • A₂) ^ k₂ = 0 := by rw [smul_pow, hk₂, smul_zero]
  exact hc.add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero ha hb (Nat.le_succ _)

/-- Sharp exponent bound: if `A₁, A₂ : Matrix ι ι ℂ` commute and satisfy `A₁ ^ k₁ = 0` and
`A₂ ^ k₂ = 0`, then `(a • A₁ + b • A₂) ^ (k₁ + k₂ - 1) = 0`. -/
theorem commute_nilpotent_linear_comb_pow_pred_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A₁ A₂ : Matrix ι ι ℂ} (hcomm : Commute A₁ A₂) {k₁ k₂ : ℕ}
    (hk₁ : A₁ ^ k₁ = 0) (hk₂ : A₂ ^ k₂ = 0) (a b : ℂ) :
    (a • A₁ + b • A₂) ^ (k₁ + k₂ - 1) = 0 := by
  have hc : Commute (a • A₁) (b • A₂) := (hcomm.smul_left a).smul_right b
  have ha : (a • A₁) ^ k₁ = 0 := by rw [smul_pow, hk₁, smul_zero]
  have hb : (b • A₂) ^ k₂ = 0 := by rw [smul_pow, hk₂, smul_zero]
  exact hc.add_pow_add_eq_zero_of_pow_eq_zero ha hb

/-- A complex linear combination of two commuting nilpotent matrices is nilpotent. -/
theorem isNilpotent_smul_add_smul_of_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A₁ A₂ : Matrix ι ι ℂ} (hcomm : Commute A₁ A₂) (h₁ : IsNilpotent A₁)
    (h₂ : IsNilpotent A₂) (a b : ℂ) :
    IsNilpotent (a • A₁ + b • A₂) :=
  (hcomm.smul_left a |>.smul_right b).isNilpotent_add (h₁.smul a) (h₂.smul b)

/-- A finite complex linear combination of pairwise commuting nilpotent matrices is nilpotent. -/
theorem isNilpotent_sum_of_commute {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {s : Finset κ} {A : κ → Matrix ι ι ℂ} (c : κ → ℂ)
    (hnp : ∀ i ∈ s, IsNilpotent (A i))
    (hcomm : ∀ i ∈ s, ∀ j ∈ s, Commute (A i) (A j)) :
    IsNilpotent (∑ i ∈ s, c i • A i) := by
  refine Commute.isNilpotent_sum (fun i hi ↦ (hnp i hi).smul (c i)) fun i j hi hj ↦ ?_
  exact ((hcomm i hi j hj).smul_left (c i)).smul_right (c j)

/-- Strictly upper-triangular complex `n × n` matrices form a `NonUnitalSubalgebra` (and
hence a `Submodule`) of `Matrix (Fin n) (Fin n) ℂ`. -/
def strictUpperTriangularSubalgebra (n : ℕ) :
    NonUnitalSubalgebra ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {A | ∀ i j, j ≤ i → A i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' ha hb i j hji := by simp [ha i j hji, hb i j hji]
  smul_mem' c _ ha i j hji := by simp [ha i j hji]
  mul_mem' ha hb i j hji := by
    change (∑ k : Fin n, _ * _) = 0
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases le_or_gt k i with hki | hik
    · rw [ha i k hki, zero_mul]
    · rw [hb k j (hji.trans hik.le), mul_zero]

@[simp, grind =]
theorem mem_strictUpperTriangularSubalgebra {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} :
    A ∈ strictUpperTriangularSubalgebra n ↔ ∀ i j, j ≤ i → A i j = 0 :=
  Iff.rfl

/-- Strictly lower-triangular complex `n × n` matrices form a `NonUnitalSubalgebra` (and
hence a `Submodule`) of `Matrix (Fin n) (Fin n) ℂ`. -/
def strictLowerTriangularSubalgebra (n : ℕ) :
    NonUnitalSubalgebra ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {A | ∀ i j, i ≤ j → A i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' ha hb i j hij := by simp [ha i j hij, hb i j hij]
  smul_mem' c _ ha i j hij := by simp [ha i j hij]
  mul_mem' ha hb i j hij := by
    change (∑ k : Fin n, _ * _) = 0
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases le_or_gt i k with hik | hki
    · rw [ha i k hik, zero_mul]
    · rw [hb k j (hki.le.trans hij), mul_zero]

@[simp, grind =]
theorem mem_strictLowerTriangularSubalgebra {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} :
    A ∈ strictLowerTriangularSubalgebra n ↔ ∀ i j, i ≤ j → A i j = 0 :=
  Iff.rfl

/-- Any strictly upper-triangular `n × n` complex matrix satisfies `A ^ n = 0`. -/
theorem pow_eq_zero_of_strictUpperTriangular {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j, j ≤ i → A i j = 0) : A ^ n = 0 := by
  have htri : A.IsUpperTriangular := fun i j hji ↦ hA i j hji.le
  have hdiag : ∀ i, A i i = 0 := fun i ↦ hA i i le_rfl
  simpa only [Fintype.card_fin] using
    Matrix.pow_card_eq_zero_of_isUpperTriangular_of_diag_eq_zero htri hdiag

/-- Any strictly upper-triangular `n × n` complex matrix is nilpotent. -/
theorem isNilpotent_of_strictUpperTriangular {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j, j ≤ i → A i j = 0) : IsNilpotent A :=
  ⟨n, pow_eq_zero_of_strictUpperTriangular hA⟩

/-- Any strictly lower-triangular `n × n` complex matrix satisfies `A ^ n = 0`. -/
theorem pow_eq_zero_of_strictLowerTriangular {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j, i ≤ j → A i j = 0) : A ^ n = 0 := by
  have ht : (Aᵀ) ^ n = 0 :=
    pow_eq_zero_of_strictUpperTriangular fun i j hji ↦ hA j i hji
  rw [← Matrix.transpose_pow] at ht
  simpa only [Matrix.transpose_transpose, Matrix.transpose_zero] using congrArg Matrix.transpose ht

/-- Any strictly lower-triangular `n × n` complex matrix is nilpotent. -/
theorem isNilpotent_of_strictLowerTriangular {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j, i ≤ j → A i j = 0) : IsNilpotent A :=
  ⟨n, pow_eq_zero_of_strictLowerTriangular hA⟩

end NilpotentHelpers

/-! ### 4. Hölder/Lipschitz Seminorms and Matrix Difference Power Bounds -/

section HolderAndPowerBounds

/-- `f : ℂ → ℂ` is `ω`-Hölder continuous on `s : Set ℂ` if there exists `C ≥ 0` such that
`‖f x - f y‖ ≤ C * ‖x - y‖ ^ ω` for all `x, y ∈ s`. -/
def IsHolderOn (ω : ℝ) (s : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ C ≥ 0, ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ C * ‖x - y‖ ^ ω

/-- Definitional unfolding of `Papers.arxiv_2503_16239.IsHolderOn`. -/
theorem isHolderOn_def (ω : ℝ) (s : Set ℂ) (f : ℂ → ℂ) :
    IsHolderOn ω s f ↔ ∃ C ≥ 0, ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ C * ‖x - y‖ ^ ω :=
  Iff.rfl

/-- `IsHolderOn ω s f` holds iff the Hölder difference quotients on distinct points of `s`
are bounded above. -/
theorem isHolderOn_iff_bddAbove {ω : ℝ} {s : Set ℂ} {f : ℂ → ℂ} :
    IsHolderOn ω s f ↔
      BddAbove {r : ℝ | ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ r = ‖f x - f y‖ / ‖x - y‖ ^ ω} := by
  constructor
  · rintro ⟨C, _, hf⟩
    refine ⟨C, ?_⟩
    rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
    have hpos : 0 < ‖x - y‖ ^ ω := Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hxy) ω
    exact (div_le_iff₀ hpos).mpr (hf x hx y hy)
  · rintro ⟨B, hB⟩
    refine ⟨max 0 B, le_max_left _ _, fun x hx y hy ↦ ?_⟩
    by_cases hxy : x = y
    · subst hxy
      simp only [sub_self, norm_zero]
      exact mul_nonneg (le_max_left _ _) (Real.rpow_nonneg (le_refl 0) ω)
    · have hpos : 0 < ‖x - y‖ ^ ω := Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hxy) ω
      have hmem : ‖f x - f y‖ / ‖x - y‖ ^ ω ∈
          {r : ℝ | ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ r = ‖f a - f b‖ / ‖a - b‖ ^ ω} :=
        ⟨x, hx, y, hy, hxy, rfl⟩
      exact (div_le_iff₀ hpos).mp ((hB hmem).trans (le_max_right _ _))

/-- Bridge between `IsHolderOn (ω : ℝ) s f` and Mathlib's `HolderOnWith C ω f s` for nonnegative
exponents `ω : ℝ≥0`. -/
theorem isHolderOn_iff_exists_holderOnWith {ω : ℝ≥0} {s : Set ℂ} {f : ℂ → ℂ} :
    IsHolderOn (ω : ℝ) s f ↔ ∃ C : ℝ≥0, HolderOnWith C ω f s := by
  constructor
  · rintro ⟨C, hC, hf⟩
    refine ⟨C.toNNReal, fun x hx y hy ↦ ?_⟩
    rw [edist_nndist, edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ ω.coe_nonneg,
      ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    simpa only [NNReal.coe_mul, Real.coe_toNNReal C hC, NNReal.coe_rpow, coe_nndist,
      Complex.dist_eq] using hf x hx y hy
  · rintro ⟨C, hC⟩
    exact ⟨(C : ℝ), C.coe_nonneg, fun x hx y hy ↦ by
      simpa only [Complex.dist_eq] using hC.dist_le hx hy⟩

/-- Bridge between `IsHolderOn ω s f` (`0 ≤ ω`) and `HolderOnWith C ω.toNNReal f s`. -/
theorem isHolderOn_iff_exists_holderOnWith_toNNReal {ω : ℝ} (hω : 0 ≤ ω) {s : Set ℂ} {f : ℂ → ℂ} :
    IsHolderOn ω s f ↔ ∃ C : ℝ≥0, HolderOnWith C ω.toNNReal f s := by
  simpa only [Real.coe_toNNReal ω hω] using
    (isHolderOn_iff_exists_holderOnWith (ω := ω.toNNReal) (s := s) (f := f))

private theorem rpow_bound_of_mem_Icc {t ν M ω : ℝ} (hν : 0 < ν) (hlow : ν ≤ t) (hhigh : t ≤ M) :
    t ≤ (if ω < 1 then M ^ (1 - ω) else ν ^ (1 - ω)) * t ^ ω := by
  have ht : 0 < t := hν.trans_le hlow
  have hpow : t ^ (1 - ω) * t ^ ω = t := by
    rw [← Real.rpow_add ht, sub_add_cancel, Real.rpow_one]
  have hcoef : t ^ (1 - ω) ≤ if ω < 1 then M ^ (1 - ω) else ν ^ (1 - ω) := by
    split_ifs with hlt
    · exact Real.rpow_le_rpow ht.le hhigh (sub_nonneg.mpr hlt.le)
    · exact Real.rpow_le_rpow_of_nonpos hν hlow (sub_nonpos.mpr (not_lt.mp hlt))
  calc t = t ^ (1 - ω) * t ^ ω := hpow.symm
    _ ≤ (if ω < 1 then M ^ (1 - ω) else ν ^ (1 - ω)) * t ^ ω :=
      mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg ht.le ω)

section MatrixDiffPower

open scoped Matrix.Norms.Frobenius

/-- Repaired norm comparison `‖X₁ - X₂‖ ≤ C * ‖X₁ - X₂‖ ^ ω` for matrices whose Frobenius norm
difference satisfies `0 < ν ≤ ‖X₁ - X₂‖ ≤ M`. -/
theorem matrix_diff_le_const_rpow {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {X₁ X₂ : Matrix ι₁ ι₂ ℂ} {ν M ω : ℝ} (hν : 0 < ν) (hlow : ν ≤ ‖X₁ - X₂‖)
    (hhigh : ‖X₁ - X₂‖ ≤ M) :
    ‖X₁ - X₂‖ ≤ (if ω < 1 then M ^ (1 - ω) else ν ^ (1 - ω)) * ‖X₁ - X₂‖ ^ ω :=
  rpow_bound_of_mem_Icc hν hlow hhigh

/-- For `1 ≤ ω`, `‖X₁ - X₂‖ ≤ ν ^ (1 - ω) * ‖X₁ - X₂‖ ^ ω` holds from `ν ≤ ‖X₁ - X₂‖` alone
without needing an upper norm bound. -/
theorem matrix_diff_le_const_rpow_of_one_le {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {X₁ X₂ : Matrix ι₁ ι₂ ℂ} {ν ω : ℝ} (hω : 1 ≤ ω) (hν : 0 < ν)
    (hlow : ν ≤ ‖X₁ - X₂‖) :
    ‖X₁ - X₂‖ ≤ ν ^ (1 - ω) * ‖X₁ - X₂‖ ^ ω := by
  have h := rpow_bound_of_mem_Icc (t := ‖X₁ - X₂‖) (M := ‖X₁ - X₂‖) (ω := ω) hν hlow le_rfl
  simpa only [not_lt.mpr hω, ↓reduceIte] using h

/-- Frobenius norm bound for a Hermitian matrix whose complex spectrum lies in
`Metric.closedBall 0 R`. -/
theorem frobenius_norm_le_sqrt_card_mul_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) {R : ℝ} (hR : 0 ≤ R)
    (hspec : spectrum ℂ X ⊆ Metric.closedBall 0 R) :
    ‖X‖ ≤ Real.sqrt (Fintype.card ι) * R := by
  let U : Matrix ι ι ℂ := (star hX.eigenvectorUnitary : Matrix.unitaryGroup ι ℂ)
  let D : Matrix ι ι ℂ := diagonal (RCLike.ofReal ∘ hX.eigenvalues)
  have hU_mem : U ∈ Matrix.unitaryGroup ι ℂ := (star hX.eigenvectorUnitary).2
  have hspec_eq : Uᴴ * D * U = X := by
    simpa only [U, D, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_conjTranspose, Unitary.coe_star] using hX.spectral_theorem.symm
  have hsq : ‖X‖ ^ 2 = ∑ i : ι, ‖(hX.eigenvalues i : ℂ)‖ ^ 2 := by
    conv_lhs => rw [← hspec_eq]
    rw [Matrix.frobenius_norm_sq_conj_unitary U D hU_mem, Matrix.frobenius_norm_sq_eq_sum_normSq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [D, Complex.normSq_eq_norm_sq, Complex.norm_real]
    · intro j _ hij; simp [D, diagonal_apply_ne _ hij.symm]
    · simp
  have hbound : ‖X‖ ^ 2 ≤ (Fintype.card ι : ℝ) * R ^ 2 := by
    rw [hsq]
    calc
      ∑ i : ι, ‖(hX.eigenvalues i : ℂ)‖ ^ 2
          ≤ ∑ _i : ι, R ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hmem : (hX.eigenvalues i : ℂ) ∈ spectrum ℂ X := by
              rw [hX.spectrum_eq_image_range]
              exact ⟨hX.eigenvalues i, ⟨i, rfl⟩, rfl⟩
            have hnorm : ‖(hX.eigenvalues i : ℂ)‖ ≤ R := by
              simpa only [Metric.mem_closedBall, dist_zero_right] using hspec hmem
            exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = (Fintype.card ι : ℝ) * R ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hR)).mp ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact hbound

/-- Repaired Lemma 7 for Hermitian matrices with spectra in `Metric.closedBall 0 R`. -/
theorem matrix_diff_le_const_rpow_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X₁ X₂ : Matrix ι ι ℂ} (hX₁ : X₁.IsHermitian) (hX₂ : X₂.IsHermitian)
    {R ν ω : ℝ} (hR : 0 ≤ R) (hspec₁ : spectrum ℂ X₁ ⊆ Metric.closedBall 0 R)
    (hspec₂ : spectrum ℂ X₂ ⊆ Metric.closedBall 0 R) (hν : 0 < ν)
    (hlow : ν ≤ ‖X₁ - X₂‖) :
    ‖X₁ - X₂‖ ≤
      (if ω < 1 then (2 * Real.sqrt (Fintype.card ι) * R) ^ (1 - ω) else ν ^ (1 - ω)) *
        ‖X₁ - X₂‖ ^ ω := by
  have h1 := frobenius_norm_le_sqrt_card_mul_of_isHermitian hX₁ hR hspec₁
  have h2 := frobenius_norm_le_sqrt_card_mul_of_isHermitian hX₂ hR hspec₂
  have hhigh : ‖X₁ - X₂‖ ≤ 2 * Real.sqrt (Fintype.card ι) * R := by
    have htri := norm_sub_le X₁ X₂
    linarith
  exact matrix_diff_le_const_rpow hν hlow hhigh

/-- Counterexample showing that the unguarded statement of Lemma 7 (`0 < ω < 1`) fails for
non-Hermitian matrices: even with `spectrum ℂ X₁ ⊆ {0}` and `spectrum ℂ X₂ ⊆ {0}` and
`1 ≤ ‖X₁ - X₂‖`, the Frobenius norm `‖X₁ - X₂‖` is unbounded relative to `‖X₁ - X₂‖ ^ (1 / 2)`. -/
theorem counterexample_lemma_matrix_diff_bound_unbounded_nilpotent :
    ∀ C : ℝ, ∃ X₁ X₂ : Matrix (Fin 2) (Fin 2) ℂ,
      spectrum ℂ X₁ ⊆ ({0} : Set ℂ) ∧ spectrum ℂ X₂ ⊆ ({0} : Set ℂ) ∧
        1 ≤ ‖X₁ - X₂‖ ∧ C * ‖X₁ - X₂‖ ^ (1 / 2 : ℝ) < ‖X₁ - X₂‖ := by
  intro C
  let c : ℝ := max 1 ((max C 0 + 1) ^ 2)
  have hc1 : 1 ≤ c := le_max_left _ _
  have hcpos : 0 < c := zero_lt_one.trans_le hc1
  let X₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 (c : ℂ)
  let X₂ : Matrix (Fin 2) (Fin 2) ℂ := 0
  have hnorm : ‖X₁ - X₂‖ = c := by
    rw [sub_zero, Matrix.frobenius_norm_def]
    have hsum : ∑ i : Fin 2, ∑ j : Fin 2, ‖X₁ i j‖ ^ (2 : ℝ) = c ^ (2 : ℝ) := by
      simp [X₁, Fin.sum_univ_two, Matrix.single, Complex.norm_real, Real.norm_of_nonneg hcpos.le]
    rw [hsum, ← Real.rpow_mul hcpos.le]
    norm_num
  refine ⟨X₁, X₂, ?_, ?_, by linarith, ?_⟩
  · intro z hz
    rw [Set.mem_singleton_iff]
    by_contra hz0
    let B : Matrix (Fin 2) (Fin 2) ℂ := z⁻¹ • 1 + (z ^ 2)⁻¹ • X₁
    have hleft : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z - X₁) * B = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [X₁, B, Algebra.algebraMap_eq_smul_one, Matrix.mul_apply, Matrix.sub_apply,
          Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.single, Fin.sum_univ_two,
          Fin.isValue, smul_eq_mul] <;>
        first | (norm_num; done) | (norm_num; field_simp [hz0])
      ring
    have hright : B * (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z - X₁) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [X₁, B, Algebra.algebraMap_eq_smul_one, Matrix.mul_apply, Matrix.sub_apply,
          Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.single, Fin.sum_univ_two,
          Fin.isValue, smul_eq_mul] <;>
        first | (norm_num; done) | (norm_num; field_simp [hz0])
      ring
    exact hz (spectrum.mem_resolventSet_of_left_right_inverse hleft hright)
  · intro z hz
    rw [Set.mem_singleton_iff]
    by_contra hz0
    have h1 : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z - X₂) * (z⁻¹ • 1) = 1 := by
      rw [sub_zero, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul,
        smul_smul, mul_inv_cancel₀ hz0, one_smul]
    have h2 : (z⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z - X₂) = 1 := by
      rw [sub_zero, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul,
        smul_smul, inv_mul_cancel₀ hz0, one_smul]
    exact hz (spectrum.mem_resolventSet_of_left_right_inverse h1 h2)
  · rw [hnorm]
    have hsqrt : max C 0 + 1 ≤ c ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (le_max_right _ _)
    have hC_lt : C < c ^ (1 / 2 : ℝ) := by linarith [le_max_left C 0]
    have hsq_c : c ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ) = c := by
      rw [← Real.rpow_add hcpos]; norm_num
    calc
      C * c ^ (1 / 2 : ℝ) < c ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ) :=
        mul_lt_mul_of_pos_right hC_lt (Real.rpow_pos_of_pos hcpos _)
      _ = c := hsq_c

end MatrixDiffPower

/-- Pairwise Lipschitz quotient bound from a Hölder estimate on a pair `(x, y)` with
`0 < ν' ≤ ‖x - y‖ ≤ D`. -/
private lemma lipschitzQuotient_le_const_mul_holder {f : ℂ → ℂ} {x y : ℂ} {ν' D ω K : ℝ}
    (hν : 0 < ν') (hlow : ν' ≤ ‖x - y‖) (hhigh : ‖x - y‖ ≤ D)
    (hK : 0 ≤ K) (hbound : ‖f x - f y‖ ≤ K * ‖x - y‖ ^ ω) :
    ‖f x - f y‖ / ‖x - y‖ ≤ (if ω < 1 then ν' ^ (ω - 1) else D ^ (ω - 1)) * K := by
  have hd : 0 < ‖x - y‖ := hν.trans_le hlow
  have hdiv : ‖f x - f y‖ / ‖x - y‖ ≤ K * ‖x - y‖ ^ (ω - 1) := by
    calc
      ‖f x - f y‖ / ‖x - y‖ ≤ (K * ‖x - y‖ ^ ω) / ‖x - y‖ :=
        div_le_div_of_nonneg_right hbound hd.le
      _ = K * (‖x - y‖ ^ ω / ‖x - y‖) := (mul_div_assoc' _ _ _).symm
      _ = K * ‖x - y‖ ^ (ω - 1) := by
        congr 1
        rw [Real.rpow_sub hd, Real.rpow_one]
  have hpow : ‖x - y‖ ^ (ω - 1) ≤ if ω < 1 then ν' ^ (ω - 1) else D ^ (ω - 1) := by
    split_ifs with hlt
    · exact Real.rpow_le_rpow_of_nonpos hν hlow (sub_nonpos.mpr hlt.le)
    · exact Real.rpow_le_rpow hd.le hhigh (sub_nonneg.mpr (not_lt.mp hlt))
  calc
    ‖f x - f y‖ / ‖x - y‖ ≤ K * ‖x - y‖ ^ (ω - 1) := hdiv
    _ ≤ K * (if ω < 1 then ν' ^ (ω - 1) else D ^ (ω - 1)) :=
      mul_le_mul_of_nonneg_left hpow hK
    _ = (if ω < 1 then ν' ^ (ω - 1) else D ^ (ω - 1)) * K := mul_comm _ _

/-- Pairwise Lipschitz quotient bound on a bounded domain `Λ` in terms of
`Complex.domainHolderSeminorm ω Λ f`. -/
theorem lipschitzQuotient_le_domainHolderSeminorm {Λ : Set ℂ} {f : ℂ → ℂ} {x y : ℂ}
    {ν' ω : ℝ} (hbdd : Bornology.IsBounded Λ) (hx : x ∈ Λ) (hy : y ∈ Λ)
    (hν : 0 < ν') (hlow : ν' ≤ ‖x - y‖) (hf : IsHolderOn ω Λ f) :
    ‖f x - f y‖ / ‖x - y‖ ≤
      (if ω < 1 then ν' ^ (ω - 1) else (Metric.diam Λ) ^ (ω - 1)) *
        Complex.domainHolderSeminorm ω Λ f := by
  have hhigh : ‖x - y‖ ≤ Metric.diam Λ := by
    simpa only [Complex.dist_eq] using Metric.dist_le_diam_of_mem hbdd hx hy
  exact lipschitzQuotient_le_const_mul_holder hν hlow hhigh
    (Complex.domainHolderSeminorm_nonneg ω Λ f)
    (Complex.norm_sub_le_domainHolderSeminorm (isHolderOn_def ω Λ f |>.mp hf) hx hy)

/-- Repaired Lemma 8 on a uniformly `ν'`-separated bounded domain `Λ`:
`Complex.domainHolderSeminorm 1 Λ f ≤ C' * Complex.domainHolderSeminorm ω Λ f`. -/
theorem domainHolderSeminorm_one_le_const_mul {Λ : Set ℂ} {f : ℂ → ℂ}
    {ν' ω : ℝ} (hbdd : Bornology.IsBounded Λ)
    (hsep : ∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → ν' ≤ ‖x - y‖)
    (hν : 0 < ν') (hf : IsHolderOn ω Λ f) :
    Complex.domainHolderSeminorm 1 Λ f ≤
      (if ω < 1 then ν' ^ (ω - 1) else (Metric.diam Λ) ^ (ω - 1)) *
        Complex.domainHolderSeminorm ω Λ f := by
  rw [Complex.domainHolderSeminorm_def]
  refine Real.sSup_le ?_ ?_
  · rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
    rw [Real.rpow_one]
    exact lipschitzQuotient_le_domainHolderSeminorm hbdd hx hy hν (hsep x hx y hy hxy) hf
  · refine mul_nonneg ?_ (Complex.domainHolderSeminorm_nonneg ω Λ f)
    split_ifs
    · exact Real.rpow_nonneg hν.le _
    · exact Real.rpow_nonneg Metric.diam_nonneg _

/-- Bipartite separated finite-spectra form of Lemma 8, giving the uniform Lipschitz quotient
bound across pairs `(x, y) ∈ S₁ × S₂` inside a bounded domain `Λ`. -/
theorem sup_bipartite_lipschitzQuotient_le_const_mul_domainHolderSeminorm
    {Λ : Set ℂ} {S₁ S₂ : Finset ℂ} {f : ℂ → ℂ} {ν' ω : ℝ}
    (hbdd : Bornology.IsBounded Λ) (hS₁ : (S₁ : Set ℂ) ⊆ Λ) (hS₂ : (S₂ : Set ℂ) ⊆ Λ)
    (hsep : ∀ x ∈ S₁, ∀ y ∈ S₂, ν' ≤ ‖x - y‖) (hν : 0 < ν') (hf : IsHolderOn ω Λ f) :
    sSup {r : ℝ | ∃ x ∈ S₁, ∃ y ∈ S₂, r = ‖f x - f y‖ / ‖x - y‖} ≤
      (if ω < 1 then ν' ^ (ω - 1) else (Metric.diam Λ) ^ (ω - 1)) *
        Complex.domainHolderSeminorm ω Λ f := by
  refine Real.sSup_le ?_ ?_
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    exact lipschitzQuotient_le_domainHolderSeminorm hbdd (hS₁ hx) (hS₂ hy) hν (hsep x hx y hy) hf
  · refine mul_nonneg ?_ (Complex.domainHolderSeminorm_nonneg ω Λ f)
    split_ifs
    · exact Real.rpow_nonneg hν.le _
    · exact Real.rpow_nonneg Metric.diam_nonneg _

end HolderAndPowerBounds

/-! ### 5. Bivariate Polynomial Divided-Difference Decomposition -/

section MonomialDivDiff

/-- The first divided difference `f^{[1]}_k(x₁, x₂) = ∑ j < k, x₁ ^ j * x₂ ^ (k - 1 - j)` of the
monomial `z ↦ z ^ k`, extending `(x₁ ^ k - x₂ ^ k) / (x₁ - x₂)` continuously across `x₁ = x₂`. -/
def monomialDivDiff (k : ℕ) (x₁ x₂ : ℂ) : ℂ :=
  ∑ j ∈ Finset.range k, x₁ ^ j * x₂ ^ (k - 1 - j)

/-- Definitional unfolding of `Papers.arxiv_2503_16239.monomialDivDiff`. -/
theorem monomialDivDiff_def (k : ℕ) (x₁ x₂ : ℂ) :
    monomialDivDiff k x₁ x₂ = ∑ j ∈ Finset.range k, x₁ ^ j * x₂ ^ (k - 1 - j) := rfl

@[simp, grind =]
theorem monomialDivDiff_zero (x₁ x₂ : ℂ) : monomialDivDiff 0 x₁ x₂ = 0 := by
  simp [monomialDivDiff_def]

@[simp, grind =]
theorem monomialDivDiff_one (x₁ x₂ : ℂ) : monomialDivDiff 1 x₁ x₂ = 1 := by
  simp [monomialDivDiff_def]

/-- Recurrence identity `monomialDivDiff (k + 1) x₁ x₂ = x₂ * monomialDivDiff k x₁ x₂ + x₁ ^ k`,
valid for all `x₁, x₂ : ℂ`. -/
theorem monomialDivDiff_succ (k : ℕ) (x₁ x₂ : ℂ) :
    monomialDivDiff (k + 1) x₁ x₂ = x₂ * monomialDivDiff k x₁ x₂ + x₁ ^ k := by
  cases k with
  | zero => simp
  | succ m =>
    rw [monomialDivDiff_def, monomialDivDiff_def, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hexp : m + 1 - j = (m - j) + 1 := by omega
    rw [hexp, pow_succ']
    ring

/-- Polynomial factorization `(x₁ - x₂) * monomialDivDiff k x₁ x₂ = x₁ ^ k - x₂ ^ k`. -/
theorem sub_mul_monomialDivDiff (k : ℕ) (x₁ x₂ : ℂ) :
    (x₁ - x₂) * monomialDivDiff k x₁ x₂ = x₁ ^ k - x₂ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [monomialDivDiff_succ, mul_add, ← mul_assoc, mul_comm (x₁ - x₂) x₂, mul_assoc, ih]
    ring

/-- Off the diagonal `x₁ ≠ x₂`, `monomialDivDiff k x₁ x₂` equals `(x₁ ^ k - x₂ ^ k) / (x₁ - x₂)`. -/
theorem monomialDivDiff_eq_div {k : ℕ} {x₁ x₂ : ℂ} (h : x₁ ≠ x₂) :
    monomialDivDiff k x₁ x₂ = (x₁ ^ k - x₂ ^ k) / (x₁ - x₂) :=
  eq_div_of_mul_eq (sub_ne_zero.mpr h) (by rw [mul_comm, sub_mul_monomialDivDiff])

/-- On the diagonal `x₁ = x₂ = x`, `monomialDivDiff k x x` equals `k * x ^ (k - 1)`. -/
@[simp, grind =]
theorem monomialDivDiff_diag (k : ℕ) (x : ℂ) :
    monomialDivDiff k x x = (k : ℂ) * x ^ (k - 1) := by
  cases k with
  | zero => simp
  | succ m =>
    simp only [monomialDivDiff_def, Nat.add_sub_cancel]
    have hconst : ∑ j ∈ Finset.range (m + 1), x ^ j * x ^ (m - j) =
        ∑ _j ∈ Finset.range (m + 1), x ^ m := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [← pow_add, Nat.add_sub_of_le hjm]
    rw [hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Symmetry `monomialDivDiff k x₁ x₂ = monomialDivDiff k x₂ x₁`. -/
theorem monomialDivDiff_symm (k : ℕ) (x₁ x₂ : ℂ) :
    monomialDivDiff k x₁ x₂ = monomialDivDiff k x₂ x₁ := by
  cases k with
  | zero => simp
  | succ m =>
    simp only [monomialDivDiff_def, Nat.add_sub_cancel]
    rw [← Finset.sum_range_reflect (fun j ↦ x₂ ^ j * x₁ ^ (m - j)) (m + 1)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.add_sub_cancel, Nat.sub_sub_self hjm, mul_comm]

/-- Bivariate monomial decomposition: `x₁ ^ k₁ * x₂ ^ k₂` as
`monomialDivDiff (k₁ + 1) x₁ x₂ * x₂ ^ k₂ - monomialDivDiff k₁ x₁ x₂ * x₂ ^ (k₂ + 1)`. -/
theorem pow_mul_pow_eq_monomialDivDiff (k₁ k₂ : ℕ) (x₁ x₂ : ℂ) :
    x₁ ^ k₁ * x₂ ^ k₂ =
      monomialDivDiff (k₁ + 1) x₁ x₂ * x₂ ^ k₂ - monomialDivDiff k₁ x₁ x₂ * x₂ ^ (k₂ + 1) := by
  rw [monomialDivDiff_succ, pow_succ']
  ring

/-- Any bivariate polynomial of total degree `≤ ℓ` is a complex linear combination of
`monomialDivDiff k₁' x₁ x₂ * x₂ ^ k₂'` with `1 ≤ k₁' ≤ ℓ + 1` and `k₁' + k₂' ≤ ℓ + 1`. -/
theorem bivariatePoly_eq_sum_monomialDivDiff (ℓ : ℕ) (c : ℕ → ℕ → ℂ) :
    ∃ d : ℕ → ℕ → ℂ, ∀ x₁ x₂ : ℂ,
      (∑ k₁ ∈ Finset.range (ℓ + 1), ∑ k₂ ∈ Finset.range (ℓ + 1 - k₁),
        c k₁ k₂ * (x₁ ^ k₁ * x₂ ^ k₂)) =
        ∑ k₁' ∈ Finset.Icc 1 (ℓ + 1), ∑ k₂' ∈ Finset.range (ℓ + 2 - k₁'),
          d k₁' k₂' * (monomialDivDiff k₁' x₁ x₂ * x₂ ^ k₂') := by
  let d : ℕ → ℕ → ℂ := fun k₁' k₂' ↦
    c (k₁' - 1) k₂' - (if 1 ≤ k₂' then c k₁' (k₂' - 1) else 0)
  refine ⟨d, fun x₁ x₂ ↦ ?_⟩
  let P : ℕ → ℕ → ℂ := fun a b ↦ monomialDivDiff a x₁ x₂ * x₂ ^ b
  have hterm : ∀ k₁ k₂, c k₁ k₂ * (x₁ ^ k₁ * x₂ ^ k₂) =
      c k₁ k₂ * P (k₁ + 1) k₂ - c k₁ k₂ * P k₁ (k₂ + 1) := fun k₁ k₂ ↦ by
    simp only [P, pow_mul_pow_eq_monomialDivDiff, mul_sub]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hsum1 :
      (∑ k₁' ∈ Finset.Icc 1 (ℓ + 1), ∑ k₂' ∈ Finset.range (ℓ + 2 - k₁'),
        c (k₁' - 1) k₂' * P k₁' k₂') =
      ∑ k₁ ∈ Finset.range (ℓ + 1), ∑ k₂ ∈ Finset.range (ℓ + 1 - k₁),
        c k₁ k₂ * P (k₁ + 1) k₂ := by
    refine Finset.sum_bij (fun k₁' _ ↦ k₁' - 1)
      (fun k₁' h ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp h; omega))
      (fun a ha b hb h ↦ by have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
      (fun k₁ h ↦ ⟨k₁ + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp h; omega⟩,
        by omega⟩)
      fun k₁' h ↦ ?_
    have hk := Finset.mem_Icc.mp h
    rw [show ℓ + 2 - k₁' = ℓ + 1 - (k₁' - 1) by omega]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [show (k₁' - 1) + 1 = k₁' by omega]
  have hsum2 :
      (∑ k₁' ∈ Finset.Icc 1 (ℓ + 1), ∑ k₂' ∈ Finset.range (ℓ + 2 - k₁'),
        (if 1 ≤ k₂' then c k₁' (k₂' - 1) else 0) * P k₁' k₂') =
      ∑ k₁ ∈ Finset.range (ℓ + 1), ∑ k₂ ∈ Finset.range (ℓ + 1 - k₁),
        c k₁ k₂ * P k₁ (k₂ + 1) := by
    have hsplit :
        (∑ k₁' ∈ Finset.Icc 1 (ℓ + 1), ∑ k₂' ∈ Finset.range (ℓ + 2 - k₁'),
          (if 1 ≤ k₂' then c k₁' (k₂' - 1) else 0) * P k₁' k₂') =
        ∑ k₁' ∈ Finset.Icc 1 ℓ, ∑ k₂ ∈ Finset.range (ℓ + 1 - k₁'),
          c k₁' k₂ * P k₁' (k₂ + 1) := by
      have htop : (∑ k₂' ∈ Finset.range (ℓ + 2 - (ℓ + 1)),
          (if 1 ≤ k₂' then c (ℓ + 1) (k₂' - 1) else 0) * P (ℓ + 1) k₂') = 0 := by
        rw [show ℓ + 2 - (ℓ + 1) = 1 by omega, Finset.sum_range_one]; simp
      rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le ℓ)), htop, add_zero]
      refine Finset.sum_congr rfl fun k₁' hk₁' ↦ ?_
      have hk := Finset.mem_Icc.mp hk₁'
      rw [show ℓ + 2 - k₁' = (ℓ + 1 - k₁') + 1 by omega, Finset.sum_range_succ']; simp
    rw [hsplit, Finset.sum_range_succ']
    have hP0 : ∀ k₂, P 0 (k₂ + 1) = 0 := fun k₂ ↦ by simp [P]
    simp only [hP0, mul_zero, Finset.sum_const_zero, add_zero]
    symm
    refine Finset.sum_bij (fun k₁ _ ↦ k₁ + 1)
      (fun k₁ h ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp h; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k₁ h ↦ ⟨k₁ - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp h; omega),
        by have := Finset.mem_Icc.mp h; omega⟩)
      fun _ _ ↦ rfl
  have hRHS :
      (∑ k₁' ∈ Finset.Icc 1 (ℓ + 1), ∑ k₂' ∈ Finset.range (ℓ + 2 - k₁'), d k₁' k₂' * P k₁' k₂') =
      (∑ k₁' ∈ Finset.Icc 1 (ℓ + 1), ∑ k₂' ∈ Finset.range (ℓ + 2 - k₁'),
        c (k₁' - 1) k₂' * P k₁' k₂') -
      ∑ k₁' ∈ Finset.Icc 1 (ℓ + 1), ∑ k₂' ∈ Finset.range (ℓ + 2 - k₁'),
        (if 1 ≤ k₂' then c k₁' (k₂' - 1) else 0) * P k₁' k₂' := by
    simp only [d, sub_mul, Finset.sum_sub_distrib]
  rw [hRHS, hsum1, hsum2]

/-- `monomialDivDiff k` is jointly complex-analytic on `ℂ × ℂ`. -/
theorem analyticAt_monomialDivDiff (k : ℕ) (p : ℂ × ℂ) :
    AnalyticAt ℂ (fun q : ℂ × ℂ ↦ monomialDivDiff k q.1 q.2) p := by
  simp_rw [monomialDivDiff_def]
  have h1 : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ q.1) p :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt p
  have h2 : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ q.2) p :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt p
  exact Finset.analyticAt_fun_sum (Finset.range k) fun j _ ↦
    (h1.pow j).mul (h2.pow (k - 1 - j))

end MonomialDivDiff

end Papers.arxiv_2503_16239
