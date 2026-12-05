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
public import Mathlib.Order.PiLex
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2512_23872.DisjunctConstruction

import Mathlib.Tactic.FinCases

/-!
# Polynomial $p$-ary Orderings, the Field Partition Property, and Circulant-Block Quasi-Cyclicity

This module formalizes the univariate and multivariate graded-lexicographic $p$-ary polynomial and
codeword orderings, the field partition property for linear and nonlinear polynomial evaluation
codes, the permutation equivalence between parity-check matrices composed of $t \times t$ circulant
blocks and index-$t$ quasi-cyclic codes, and the concrete two-level `12 × 12` HQC submatrix
expansions from `arXiv:2512.23872v1`.

## Main declarations

* `Papers.arxiv_2512_23872.polyDegreeLTPAryEquiv`,
  `Papers.arxiv_2512_23872.rsPolyPAryEquiv`,
  `Papers.arxiv_2512_23872.gradedLexOrder`,
  `Papers.arxiv_2512_23872.reducedExponentsGradedLexEquiv`,
  `Papers.arxiv_2512_23872.rmPolyPAryEquiv`: univariate and multivariate graded-lexicographic
  $p$-ary polynomial and codeword indexings.
* `Papers.arxiv_2512_23872.HasFieldPartitionProperty`,
  `Papers.arxiv_2512_23872.hasFieldPartitionProperty_of_closed_add_C`,
  `Papers.arxiv_2512_23872.hasFieldPartitionProperty_reedSolomonCode`,
  `Papers.arxiv_2512_23872.hasFieldPartitionProperty_reedMullerCode`,
  `Papers.arxiv_2512_23872.hasFieldPartitionProperty_nonlinear_quadShift`: the field partition
  property for polynomial evaluation codes (both linear and nonlinear) and its verification for
  Reed–Solomon, Reed–Muller, and nonlinear constant-shift subcodes.
* `Papers.arxiv_2512_23872.blockInterleaveEquiv`,
  `Papers.arxiv_2512_23872.isQuasiCyclicCode_checkedBy_interleave_of_circulant_blocks`,
  `Papers.arxiv_2512_23872.exists_isQuasiCyclicCode_of_circulant_blocks`,
  `Papers.arxiv_2512_23872.exPolyCirculantsHPoly`,
  `Papers.arxiv_2512_23872.exPolyCirculantsBinaryH`,
  `Papers.arxiv_2512_23872.exPolyCirculants_hqc`,
  `Papers.arxiv_2512_23872.hqcSubmatrix_exHQC1_left`,
  `Papers.arxiv_2512_23872.hqcSubmatrix_exHQC1_right`: equivalence between parity-check matrices
  composed of $t \times t$ circulant blocks and index-$t$ quasi-cyclic codes, together with
  Examples 2.6 and 2.8.
* `Papers.arxiv_2512_23872.pAryFinDigits`,
  `Papers.arxiv_2512_23872.shiftEvalBlock`,
  `Papers.arxiv_2512_23872.shiftEvalBlock_eq_kronMatrixProd`,
  `Papers.arxiv_2512_23872.hqcSubmatrix_zero_const`,
  `Papers.arxiv_2512_23872.shiftEvalBlock_level_hqcSubmatrix`: base-$p$ digit decomposition and
  the fundamental $r$-fold Kronecker / weight-one HQC identity for additive field shifts, together
  with intermediate level-$i$ (`i ≤ r`) `p ^ i × p ^ i` block coarsening.

## Source correspondence

* `arxiv-journal-version.tex`:
  `\label{def:pary}` (lines 142–144), `\label{def:fieldpartition}` (lines 148–150),
  Equations `\label{eq:blockcirculant}`–`\label{eq:circulant}` (lines 156–180),
  `\label{ex:polynomial-circulants}` (lines 194–295), `\label{ex:hqc1}` (lines 315–350),
  `\label{prop:hqc-matrices}` (lines 530–568), and Remark 3.8 (lines 653–656).

## Formalization Notes

None.
-/

public section

open Finset Matrix Polynomial
open scoped BigOperators Kronecker

namespace Papers.arxiv_2512_23872

/-! ### 1. Polynomial $p$-ary lexicographic orderings -/

section PolynomialOrderings

/-- The $p$-ary lexicographic indexing `Polynomial.degreeLT F k ≃ Fin ((p ^ r) ^ k)` of univariate
polynomials of degree strictly less than `k`, ordering coefficients via `pAryIndexEquiv` with the
constant term `x ^ 0` at coordinate `0` (least significant) and `x ^ (k - 1)` at coordinate
`k - 1` (most significant). -/
noncomputable def polyDegreeLTPAryEquiv {F : Type*} [Field F] [Fintype F]
    {p r : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (k : ℕ) :
    Polynomial.degreeLT F k ≃ Fin ((p ^ r) ^ k) :=
  let _ : NeZero (p ^ r) := ⟨pow_ne_zero r (Fact.out : Nat.Prime p).ne_zero⟩
  (Polynomial.degreeLTEquiv F k).toEquiv.trans
    ((Equiv.piCongrRight fun _ ↦ pAryIndexEquiv hcard hα).trans (tupleBaseEquiv (p ^ r) k))

/-- Definitional formula for `polyDegreeLTPAryEquiv`. -/
theorem polyDegreeLTPAryEquiv_def {F : Type*} [Field F] [Fintype F]
    {p r : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (k : ℕ) :
    let _ : NeZero (p ^ r) := ⟨pow_ne_zero r (Fact.out : Nat.Prime p).ne_zero⟩
    polyDegreeLTPAryEquiv hcard hα k =
      (Polynomial.degreeLTEquiv F k).toEquiv.trans
        ((Equiv.piCongrRight fun _ ↦ pAryIndexEquiv hcard hα).trans
          (tupleBaseEquiv (p ^ r) k)) := (rfl)

/-- Explicit base-`(p ^ r)` value formula for `polyDegreeLTPAryEquiv`. -/
theorem polyDegreeLTPAryEquiv_apply_val {F : Type*} [Field F] [Fintype F]
    {p r : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (k : ℕ) (f : Polynomial.degreeLT F k) :
    (polyDegreeLTPAryEquiv hcard hα k f : ℕ) =
      ∑ j : Fin k, (pAryIndexEquiv hcard hα (f.1.coeff (j : ℕ)) : ℕ) * (p ^ r) ^ (j : ℕ) := by
  let _ : NeZero (p ^ r) := ⟨pow_ne_zero r (Fact.out : Nat.Prime p).ne_zero⟩
  exact tupleBaseEquiv_apply_val (p ^ r) k (fun j ↦ pAryIndexEquiv hcard hα (f.1.coeff (j : ℕ)))

/-- Extracting the `j`-th coefficient index of `(polyDegreeLTPAryEquiv hcard hα k).symm idx`. -/
theorem pAryIndexEquiv_coeff_polyDegreeLTPAryEquiv_symm {F : Type*} [Field F] [Fintype F]
    {p r : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (k : ℕ) (idx : Fin ((p ^ r) ^ k)) (j : Fin k) :
    (pAryIndexEquiv hcard hα (((polyDegreeLTPAryEquiv hcard hα k).symm idx).1.coeff (j : ℕ)) : ℕ) =
      ((idx : ℕ) / (p ^ r) ^ (j : ℕ)) % (p ^ r) := by
  let _ : NeZero (p ^ r) := ⟨pow_ne_zero r (Fact.out : Nat.Prime p).ne_zero⟩
  set f := (polyDegreeLTPAryEquiv hcard hα k).symm idx
  let tup : Fin k → Fin (p ^ r) := fun u ↦ pAryIndexEquiv hcard hα (f.1.coeff (u : ℕ))
  have htup : tupleBaseEquiv (p ^ r) k tup = idx := by
    change polyDegreeLTPAryEquiv hcard hα k f = idx
    exact (polyDegreeLTPAryEquiv hcard hα k).apply_symm_apply idx
  have h1 : ((tupleBaseEquiv (p ^ r) k).symm idx j : ℕ) = (tup j : ℕ) := by
    rw [← htup, (tupleBaseEquiv (p ^ r) k).symm_apply_apply]
  exact h1.symm.trans (tupleBaseEquiv_symm_apply_val (p ^ r) k idx j)

/-- The $p$-ary polynomial lexicographic indexing `TauCeti.reedSolomonCode β k ≃ Fin ((p ^ r) ^ k)`
induced by `polyDegreeLTPAryEquiv` via Reed–Solomon polynomial evaluation on injective evaluation
points `β : Fin n → F` (`k ≤ n`). -/
noncomputable def rsPolyPAryEquiv {F : Type*} [Field F] [Fintype F]
    {p r n k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) {β : Fin n → F} (hβ : Function.Injective β)
    (hk : k ≤ n) :
    TauCeti.reedSolomonCode β k ≃ Fin ((p ^ r) ^ k) :=
  (LinearEquiv.ofEq _ _ (TauCeti.reedSolomonCode_def β k)).toEquiv.trans
    ((TauCeti.grsEncodingEquiv hβ 1 (by simpa using hk)).toEquiv.symm.trans
      (polyDegreeLTPAryEquiv hcard hα k))

/-- Definitional formula for `rsPolyPAryEquiv`. -/
theorem rsPolyPAryEquiv_def {F : Type*} [Field F] [Fintype F]
    {p r n k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) {β : Fin n → F} (hβ : Function.Injective β)
    (hk : k ≤ n) :
    rsPolyPAryEquiv hcard hα hβ hk =
      (LinearEquiv.ofEq _ _ (TauCeti.reedSolomonCode_def β k)).toEquiv.trans
        ((TauCeti.grsEncodingEquiv hβ 1 (by simpa using hk)).toEquiv.symm.trans
          (polyDegreeLTPAryEquiv hcard hα k)) := by
  rfl

/-- Evaluating the Reed–Solomon codeword corresponding to `polyDegreeLTPAryEquiv hcard hα k f`
at coordinate `j` recovers `f.1.eval (β j)`. -/
@[simp]
theorem rsPolyPAryEquiv_symm_polyDegreeLTPAryEquiv_apply {F : Type*} [Field F] [Fintype F]
    {p r n k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) {β : Fin n → F} (hβ : Function.Injective β)
    (hk : k ≤ n) (f : Polynomial.degreeLT F k) (j : Fin n) :
    ((rsPolyPAryEquiv hcard hα hβ hk).symm (polyDegreeLTPAryEquiv hcard hα k f)).1 j =
      f.1.eval (β j) := by
  rw [rsPolyPAryEquiv_def]
  simp only [Equiv.symm_trans_apply, Equiv.symm_apply_apply]
  simp

private def gradedLexKey (m : ℕ) (i : Fin m → ℕ) : ℕ ×ₗ Lex (Fin m → ℕ) :=
  toLex (∑ j : Fin m, i j, toLex i)

private lemma gradedLexKey_injective (m : ℕ) : Function.Injective (gradedLexKey m) := by
  intro i₁ i₂ h
  have h' : (ofLex (gradedLexKey m i₁)).2 = (ofLex (gradedLexKey m i₂)).2 :=
    congrArg Prod.snd (congrArg ofLex h)
  exact congrArg ofLex h'

/-- Graded-lexicographic `LinearOrder` on $m$-variate exponent tuples `Fin m → ℕ`, comparing total
degree `∑ j, i j` first and breaking ties by `Pi.Lex` on `Fin m → ℕ`. -/
@[instance_reducible]
noncomputable def gradedLexOrder (m : ℕ) : LinearOrder (Fin m → ℕ) :=
  LinearOrder.lift' (gradedLexKey m) (gradedLexKey_injective m)

/-- Strict inequality characterization in `gradedLexOrder m`: total degree strictly increases, or
total degrees are equal and `Pi.Lex` holds. -/
theorem gradedLexOrder_lt_iff (m : ℕ) (i₁ i₂ : Fin m → ℕ) :
    (gradedLexOrder m).lt i₁ i₂ ↔
      ∑ j : Fin m, i₁ j < ∑ j : Fin m, i₂ j ∨
        (∑ j : Fin m, i₁ j = ∑ j : Fin m, i₂ j ∧
          ∃ j₀ : Fin m, (∀ j < j₀, i₁ j = i₂ j) ∧ i₁ j₀ < i₂ j₀) := by
  change gradedLexKey m i₁ < gradedLexKey m i₂ ↔ _
  simp only [gradedLexKey, Prod.Lex.toLex_lt_toLex]
  rfl

/-- Under `gradedLexOrder m`, the zero exponent tuple `0` is less than or equal to every exponent
tuple `i : Fin m → ℕ`. -/
theorem zero_le_gradedLexOrder (m : ℕ) (i : Fin m → ℕ) :
    (gradedLexOrder m).le 0 i := by
  change gradedLexKey m 0 ≤ gradedLexKey m i
  rw [gradedLexKey, gradedLexKey, Prod.Lex.toLex_le_toLex]
  by_cases hi : i = 0
  · subst hi; exact Or.inr ⟨rfl, le_rfl⟩
  · left
    have hex : ∃ j₀ : Fin m, 0 < i j₀ := by
      by_contra hall
      push Not at hall
      exact hi (funext fun j ↦ Nat.eq_zero_of_le_zero (hall j))
    obtain ⟨j₀, hj₀⟩ := hex
    simpa using Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨j₀, Finset.mem_univ j₀, hj₀⟩

/-- Order-preserving enumeration `Fin k ≃ {i // i ∈ TauCeti.reducedExponentsLE q ρ m}` of
$q$-reduced $m$-variate exponent tuples of total degree at most `ρ` under `gradedLexOrder m`. -/
noncomputable def reducedExponentsGradedLexEquiv (q : ℕ) (ρ : ℤ) (m : ℕ) {k : ℕ}
    (hk : #(TauCeti.reducedExponentsLE q ρ m) = k) :
    Fin k ≃ {i // i ∈ TauCeti.reducedExponentsLE q ρ m} :=
  let lo : LinearOrder (Fin m → ℕ) := gradedLexOrder m
  (@Finset.orderIsoOfFin (Fin m → ℕ) lo (TauCeti.reducedExponentsLE q ρ m) k hk).toEquiv

/-- When `1 ≤ q` and `0 ≤ ρ`, `reducedExponentsGradedLexEquiv` sends `0 : Fin k` to the zero
exponent tuple `0` (representing the constant monomial `1`). -/
theorem reducedExponentsGradedLexEquiv_zero {q : ℕ} (hq : 1 ≤ q) {ρ : ℤ} (hρ : 0 ≤ ρ)
    (m : ℕ) {k : ℕ} (hk : #(TauCeti.reducedExponentsLE q ρ m) = k) :
    ∃ hk0 : 0 < k,
      (reducedExponentsGradedLexEquiv q ρ m hk ⟨0, hk0⟩).1 = 0 := by
  have h0_mem : (0 : Fin m → ℕ) ∈ TauCeti.reducedExponentsLE q ρ m := by
    rw [TauCeti.mem_reducedExponentsLE_iff]
    exact ⟨fun _ ↦ hq, by simpa using hρ⟩
  have hk0 : 0 < k := by
    rw [← hk]
    exact Finset.card_pos.mpr ⟨0, h0_mem⟩
  refine ⟨hk0, ?_⟩
  let lo : LinearOrder (Fin m → ℕ) := gradedLexOrder m
  let iso := @Finset.orderIsoOfFin (Fin m → ℕ) lo (TauCeti.reducedExponentsLE q ρ m) k hk
  let zSub : {i // i ∈ TauCeti.reducedExponentsLE q ρ m} := ⟨0, h0_mem⟩
  let idx : Fin k := iso.toEquiv.symm zSub
  have hle_idx : lo.le (iso ⟨0, hk0⟩).1 (iso idx).1 := iso.map_rel_iff'.mpr (Nat.zero_le idx.1)
  have hidx_eq : iso idx = zSub := iso.toEquiv.apply_symm_apply zSub
  rw [hidx_eq] at hle_idx
  exact lo.le_antisymm _ _ hle_idx (zero_le_gradedLexOrder m (iso ⟨0, hk0⟩).1)

/-- The $p$-ary graded-lexicographic indexing
`TauCeti.reedMullerCode F ρ m ≃ Fin ((p ^ r) ^ k)` on the generalized $q$-ary Reed–Muller code
induced by `TauCeti.reedMullerCodeBasis` ordered via `reducedExponentsGradedLexEquiv` (with the
constant monomial `1` at coordinate `0`, least significant). -/
noncomputable def rmPolyPAryEquiv {F : Type*} [Field F] [Fintype F]
    {p r m k : ℕ} {ρ : ℤ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤)
    (hk : #(TauCeti.reducedExponentsLE (Fintype.card F) ρ m) = k) :
    TauCeti.reedMullerCode F ρ m ≃ Fin ((p ^ r) ^ k) :=
  let _ : NeZero (p ^ r) := ⟨pow_ne_zero r (Fact.out : Nat.Prime p).ne_zero⟩
  (((TauCeti.reedMullerCodeBasis F ρ m).reindex
      (reducedExponentsGradedLexEquiv (Fintype.card F) ρ m hk).symm).equivFun.toEquiv).trans
    ((Equiv.piCongrRight fun _ ↦ pAryIndexEquiv hcard hα).trans (tupleBaseEquiv (p ^ r) k))

/-- Explicit base-`(p ^ r)` value formula for `rmPolyPAryEquiv`. -/
theorem rmPolyPAryEquiv_apply_val {F : Type*} [Field F] [Fintype F]
    {p r m k : ℕ} {ρ : ℤ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤)
    (hk : #(TauCeti.reducedExponentsLE (Fintype.card F) ρ m) = k)
    (w : TauCeti.reedMullerCode F ρ m) :
    (rmPolyPAryEquiv hcard hα hk w : ℕ) =
      ∑ j : Fin k,
        (pAryIndexEquiv hcard hα
          (((TauCeti.reedMullerCodeBasis F ρ m).reindex
            (reducedExponentsGradedLexEquiv (Fintype.card F) ρ m hk).symm).repr w j) : ℕ) *
          (p ^ r) ^ (j : ℕ) := by
  let _ : NeZero (p ^ r) := ⟨pow_ne_zero r (Fact.out : Nat.Prime p).ne_zero⟩
  exact tupleBaseEquiv_apply_val (p ^ r) k _

/-- Extracting the `j`-th ordered basis coefficient index of `(rmPolyPAryEquiv hcard hα hk).symm`.
-/
theorem pAryIndexEquiv_repr_rmPolyPAryEquiv_symm {F : Type*} [Field F] [Fintype F]
    {p r m k : ℕ} {ρ : ℤ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤)
    (hk : #(TauCeti.reducedExponentsLE (Fintype.card F) ρ m) = k)
    (idx : Fin ((p ^ r) ^ k)) (j : Fin k) :
    let b := (TauCeti.reedMullerCodeBasis F ρ m).reindex
      (reducedExponentsGradedLexEquiv (Fintype.card F) ρ m hk).symm
    (pAryIndexEquiv hcard hα (b.repr ((rmPolyPAryEquiv hcard hα hk).symm idx) j) : ℕ) =
      ((idx : ℕ) / (p ^ r) ^ (j : ℕ)) % (p ^ r) := by
  dsimp only
  let _ : NeZero (p ^ r) := ⟨pow_ne_zero r (Fact.out : Nat.Prime p).ne_zero⟩
  let b := (TauCeti.reedMullerCodeBasis F ρ m).reindex
    (reducedExponentsGradedLexEquiv (Fintype.card F) ρ m hk).symm
  set w := (rmPolyPAryEquiv hcard hα hk).symm idx
  let tup : Fin k → Fin (p ^ r) := fun u ↦ pAryIndexEquiv hcard hα (b.repr w u)
  have htup : tupleBaseEquiv (p ^ r) k tup = idx := by
    change rmPolyPAryEquiv hcard hα hk w = idx
    exact (rmPolyPAryEquiv hcard hα hk).apply_symm_apply idx
  have h1 : ((tupleBaseEquiv (p ^ r) k).symm idx j : ℕ) = (tup j : ℕ) := by
    rw [← htup, (tupleBaseEquiv (p ^ r) k).symm_apply_apply]
  exact h1.symm.trans (tupleBaseEquiv_symm_apply_val (p ^ r) k idx j)

end PolynomialOrderings

/-! ### 2. The field partition property -/

section FieldPartition

/-- A code `C : Set (ι → F)` over `F` has the **field partition property** if it is the injective
evaluation image on some locus `β : ι → (Fin m → F)` of a polynomial family partitioned into cosets
`{q + C c | c : F}` of representative polynomials `q ∈ Q₀` with zero constant term
(`q.coeff 0 = 0`). This covers both linear evaluation codes (via coercion `(C : Set (ι → F))`) and
nonlinear polynomial evaluation subcodes. -/
def HasFieldPartitionProperty {F ι : Type*} [CommSemiring F] (C : Set (ι → F)) : Prop :=
  ∃ (m : ℕ) (β : ι → (Fin m → F)) (Q₀ : Finset (MvPolynomial (Fin m) F)),
    (∀ q ∈ Q₀, q.coeff 0 = 0) ∧
      Function.Injective
        (fun (p : Q₀ × F) (j : ι) ↦ MvPolynomial.eval (β j) (p.1.1 + MvPolynomial.C p.2)) ∧
      Set.range
        (fun (p : Q₀ × F) (j : ι) ↦ MvPolynomial.eval (β j) (p.1.1 + MvPolynomial.C p.2)) = C

/-- Unfolding `HasFieldPartitionProperty`. -/
@[simp, grind =]
theorem hasFieldPartitionProperty_iff {F ι : Type*} [CommSemiring F] (C : Set (ι → F)) :
    HasFieldPartitionProperty C ↔
      ∃ (m : ℕ) (β : ι → (Fin m → F)) (Q₀ : Finset (MvPolynomial (Fin m) F)),
        (∀ q ∈ Q₀, q.coeff 0 = 0) ∧
          Function.Injective
            (fun (p : Q₀ × F) (j : ι) ↦ MvPolynomial.eval (β j) (p.1.1 + MvPolynomial.C p.2)) ∧
          Set.range
            (fun (p : Q₀ × F) (j : ι) ↦
              MvPolynomial.eval (β j) (p.1.1 + MvPolynomial.C p.2)) = C :=
  Iff.rfl

private lemma mvPoly_coeff_zero_add_C {F : Type*} [CommRing F] {m : ℕ}
    (f : MvPolynomial (Fin m) F) (c : F) :
    (f + MvPolynomial.C c).coeff 0 = f.coeff 0 + c := by
  rw [← MvPolynomial.constantCoeff_eq, map_add, MvPolynomial.constantCoeff_C,
    MvPolynomial.constantCoeff_eq]

/-- Any finite polynomial set `P : Finset (MvPolynomial (Fin m) F)` closed under all constant
shifts `+ MvPolynomial.C c` (`c : F`) whose evaluation on `β : ι → (Fin m → F)` is injective on `P`
defines a (not necessarily linear) evaluation code satisfying `HasFieldPartitionProperty`, with
zero-constant-term representatives `{f ∈ P | f.coeff 0 = 0}` of cardinality
`#P / Fintype.card F`. -/
theorem hasFieldPartitionProperty_of_closed_add_C {F ι : Type*} [Field F] [Fintype F]
    {m : ℕ} (β : ι → (Fin m → F)) (P : Finset (MvPolynomial (Fin m) F))
    (hclosed : ∀ f ∈ P, ∀ c : F, f + MvPolynomial.C c ∈ P)
    (hinj : Set.InjOn (fun (f : MvPolynomial (Fin m) F) (j : ι) ↦ MvPolynomial.eval (β j) f) P) :
    HasFieldPartitionProperty
        ((fun (f : MvPolynomial (Fin m) F) (j : ι) ↦ MvPolynomial.eval (β j) f) '' (P : Set _)) ∧
      Set.ncard {f : MvPolynomial (Fin m) F | f ∈ P ∧ f.coeff 0 = 0} * Fintype.card F = #P := by
  classical
  let Q₀ : Finset (MvPolynomial (Fin m) F) := P.filter fun f ↦ f.coeff 0 = 0
  have hQ₀_zero : ∀ q ∈ Q₀, q.coeff 0 = 0 :=
    fun _ hq ↦ (Finset.mem_filter.mp hq).2
  have hshift_mem : ∀ p : Q₀ × F, p.1.1 + MvPolynomial.C p.2 ∈ P :=
    fun p ↦ hclosed p.1.1 (Finset.mem_filter.mp p.1.2).1 p.2
  have hshift_inj : Function.Injective (fun p : Q₀ × F ↦ p.1.1 + MvPolynomial.C p.2) := by
    rintro ⟨q₁, c₁⟩ ⟨q₂, c₂⟩ heq
    dsimp only at heq
    have hc : c₁ = c₂ := by
      have h0 := congrArg (fun f : MvPolynomial (Fin m) F ↦ f.coeff 0) heq
      simpa [mvPoly_coeff_zero_add_C, hQ₀_zero q₁.1 q₁.2, hQ₀_zero q₂.1 q₂.2] using h0
    subst hc
    exact Prod.ext (Subtype.ext (add_right_cancel heq)) rfl
  have hsurj_P : ∀ f ∈ P, ∃ p : Q₀ × F, p.1.1 + MvPolynomial.C p.2 = f := by
    intro f hf
    let c : F := f.coeff 0
    let q : MvPolynomial (Fin m) F := f + MvPolynomial.C (-c)
    have hqP : q ∈ P := hclosed f hf (-c)
    have hq0 : q.coeff 0 = 0 := by
      rw [mvPoly_coeff_zero_add_C]
      simp [c]
    refine ⟨(⟨q, Finset.mem_filter.mpr ⟨hqP, hq0⟩⟩, c), ?_⟩
    simp [q, add_assoc]
  refine ⟨⟨m, β, Q₀, hQ₀_zero, ?_, ?_⟩, ?_⟩
  · intro p₁ p₂ heval
    apply hshift_inj
    exact hinj (hshift_mem p₁) (hshift_mem p₂) heval
  · ext w
    simp only [Set.mem_range, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p.1.1 + MvPolynomial.C p.2, hshift_mem p, rfl⟩
    · rintro ⟨f, hfP, rfl⟩
      obtain ⟨p, rfl⟩ := hsurj_P f hfP
      exact ⟨p, rfl⟩
  · let e : Q₀ × F ≃ P := Equiv.ofBijective
      (fun p ↦ ⟨p.1.1 + MvPolynomial.C p.2, hshift_mem p⟩)
      ⟨fun p₁ p₂ h ↦ hshift_inj (congrArg Subtype.val h),
       fun ⟨f, hf⟩ ↦ by obtain ⟨p, hp⟩ := hsurj_P f hf; exact ⟨p, Subtype.ext hp⟩⟩
    have hcard := Fintype.card_congr e
    have hset : {f : MvPolynomial (Fin m) F | f ∈ P ∧ f.coeff 0 = 0} = (Q₀ : Set _) := by
      ext f; simp [Q₀]
    rw [hset, Set.ncard_coe_finset]
    simpa [Fintype.card_prod, Fintype.card_coe] using hcard

/-- Every Reed–Solomon code `TauCeti.reedSolomonCode β k` with injective evaluation locus
`β : Fin n → F`, `1 ≤ k`, and `k ≤ n` satisfies `HasFieldPartitionProperty`. -/
theorem hasFieldPartitionProperty_reedSolomonCode {F : Type*} [Field F] [Finite F]
    {n k : ℕ} {β : Fin n → F} (hβ : Function.Injective β) (hk1 : 1 ≤ k) (hk : k ≤ n) :
    HasFieldPartitionProperty (TauCeti.reedSolomonCode β k : Set (Fin n → F)) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let liftPoly : F[X] →+* MvPolynomial (Fin 1) F :=
    Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
  have hlift_eval : ∀ (f : F[X]) (x : F),
      MvPolynomial.eval (fun _ : Fin 1 ↦ x) (liftPoly f) = f.eval x := by
    intro f x
    induction f using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial d a => simp [liftPoly, Polynomial.eval₂_monomial]
  let P : Finset (MvPolynomial (Fin 1) F) :=
    (Finset.univ : Finset (Fin k → F)).image fun a ↦
      liftPoly ((Polynomial.degreeLTEquiv F k).symm a).1
  have hclosed : ∀ g ∈ P, ∀ c : F, g + MvPolynomial.C c ∈ P := by
    intro g hg c
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hg
    let f := (Polynomial.degreeLTEquiv F k).symm a
    have hc_mem : Polynomial.C c ∈ Polynomial.degreeLT F k := by
      rw [Polynomial.mem_degreeLT]
      exact Polynomial.degree_C_le.trans_lt (Nat.cast_lt.mpr hk1)
    let f' : Polynomial.degreeLT F k := f + ⟨Polynomial.C c, hc_mem⟩
    refine Finset.mem_image.mpr ⟨Polynomial.degreeLTEquiv F k f', Finset.mem_univ _, ?_⟩
    rw [LinearEquiv.symm_apply_apply]
    simp [f', f, liftPoly, map_add]
  have hinj : Set.InjOn
      (fun (g : MvPolynomial (Fin 1) F) (j : Fin n) ↦ MvPolynomial.eval (fun _ ↦ β j) g) P := by
    intro g₁ hg₁ g₂ hg₂ heq
    obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp hg₁
    obtain ⟨a₂, _, rfl⟩ := Finset.mem_image.mp hg₂
    let f₁ := (Polynomial.degreeLTEquiv F k).symm a₁
    let f₂ := (Polynomial.degreeLTEquiv F k).symm a₂
    have hgrs : TauCeti.grsEvalLinearMap β 1 k f₁ = TauCeti.grsEvalLinearMap β 1 k f₂ := by
      ext j
      simpa [f₁, f₂, hlift_eval] using congrFun heq j
    have hf_eq := TauCeti.injective_grsEvalLinearMap hβ 1 (by simpa using hk) hgrs
    exact congrArg (fun x : Polynomial.degreeLT F k ↦ liftPoly x.1) hf_eq
  have himg : ((fun (g : MvPolynomial (Fin 1) F) (j : Fin n) ↦
      MvPolynomial.eval (fun _ ↦ β j) g) '' (P : Set _)) =
      (TauCeti.reedSolomonCode β k : Set (Fin n → F)) := by
    ext w
    simp only [Set.mem_image, P, Finset.mem_image, Finset.mem_univ, true_and,
      SetLike.mem_coe, TauCeti.mem_reedSolomonCode]
    constructor
    · rintro ⟨g, ⟨a, rfl⟩, hw⟩
      let f := (Polynomial.degreeLTEquiv F k).symm a
      exact ⟨f.1, f.2, fun j ↦ (hlift_eval f.1 (β j)).symm.trans (congrFun hw j)⟩
    · rintro ⟨f, hf, hfw⟩
      refine ⟨liftPoly f, ⟨Polynomial.degreeLTEquiv F k ⟨f, hf⟩, ?_⟩, ?_⟩
      · rw [LinearEquiv.symm_apply_apply]
      · ext j
        rw [hlift_eval, hfw j]
  rw [← himg]
  exact (hasFieldPartitionProperty_of_closed_add_C (fun j _ ↦ β j) P hclosed hinj).1

/-- Every generalized Reed–Muller code `TauCeti.reedMullerCode F ρ m` of nonnegative order `0 ≤ ρ`
satisfies `HasFieldPartitionProperty`. -/
theorem hasFieldPartitionProperty_reedMullerCode (F : Type*) [Field F] [Fintype F]
    {ρ : ℤ} (hρ : 0 ≤ ρ) (m : ℕ) :
    HasFieldPartitionProperty (TauCeti.reedMullerCode F ρ m : Set ((Fin m → F) → F)) := by
  classical
  let toPoly : TauCeti.reedMullerCode F ρ m →ₗ[F] MvPolynomial (Fin m) F :=
    (TauCeti.reducedMvPolySubmodule F m).subtype.comp
      ((TauCeti.reducedMvPolyEvalEquiv F m).symm.toLinearMap.comp
        (TauCeti.reedMullerCode F ρ m).subtype)
  have htoPoly_eval : ∀ (w : TauCeti.reedMullerCode F ρ m) (x : Fin m → F),
      MvPolynomial.eval x (toPoly w) = w.1 x := fun w x ↦ by
    simp [toPoly]
  let P : Finset (MvPolynomial (Fin m) F) := Finset.univ.image toPoly
  have hconst_mem : ∀ c : F, (fun _ : Fin m → F ↦ c) ∈ TauCeti.reedMullerCode F ρ m := by
    intro c
    have h1 : TauCeti.monomialFun F (0 : Fin m → ℕ) ∈ TauCeti.reedMullerCode F ρ m :=
      TauCeti.monomialFun_mem_reedMullerCode F
        (TauCeti.mem_reducedExponents_iff.mpr fun _ ↦ Fintype.card_pos) (by simpa using hρ)
    have hsmul : c • TauCeti.monomialFun F (0 : Fin m → ℕ) ∈ TauCeti.reedMullerCode F ρ m :=
      Submodule.smul_mem _ c h1
    have hfun : (fun _ : Fin m → F ↦ c) = c • TauCeti.monomialFun F (0 : Fin m → ℕ) := by
      ext x; simp
    rwa [hfun]
  have htoPoly_const : ∀ c : F,
      toPoly ⟨fun _ ↦ c, hconst_mem c⟩ = MvPolynomial.C c := by
    intro c
    have hC_red : MvPolynomial.C c ∈ TauCeti.reducedMvPolySubmodule F m := by
      rw [TauCeti.mem_reducedMvPolySubmodule_iff]
      intro d hd j
      rw [MvPolynomial.C_eq_smul_one] at hd
      have hd1 := MvPolynomial.support_smul hd
      have hd0 : d = 0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd1)
      subst hd0
      exact Fintype.card_pos
    have heq : TauCeti.reducedMvPolyEvalEquiv F m ⟨MvPolynomial.C c, hC_red⟩ =
        (fun _ : Fin m → F ↦ c) := by
      ext x; simp
    have hsymm := (TauCeti.reducedMvPolyEvalEquiv F m).symm_apply_eq.mpr heq.symm
    exact congrArg Subtype.val hsymm
  have hclosed : ∀ f ∈ P, ∀ c : F, f + MvPolynomial.C c ∈ P := by
    intro f hf c
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hf
    refine Finset.mem_image.mpr ⟨w + ⟨fun _ ↦ c, hconst_mem c⟩, Finset.mem_univ _, ?_⟩
    rw [map_add, htoPoly_const]
  have hinj : Set.InjOn
      (fun (f : MvPolynomial (Fin m) F) (x : Fin m → F) ↦ MvPolynomial.eval x f) P := by
    intro f₁ hf₁ f₂ hf₂ heq
    obtain ⟨w₁, _, rfl⟩ := Finset.mem_image.mp hf₁
    obtain ⟨w₂, _, rfl⟩ := Finset.mem_image.mp hf₂
    congr 1
    ext x
    simpa [htoPoly_eval] using congrFun heq x
  have himg : ((fun (f : MvPolynomial (Fin m) F) (x : Fin m → F) ↦ MvPolynomial.eval x f) ''
      (P : Set _)) = (TauCeti.reedMullerCode F ρ m : Set ((Fin m → F) → F)) := by
    ext w
    simp only [Set.mem_image, P, Finset.mem_image, Finset.mem_univ, true_and, SetLike.mem_coe]
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      convert u.2 using 1
      ext x; exact htoPoly_eval u x
    · intro hw
      refine ⟨toPoly ⟨w, hw⟩, ⟨⟨w, hw⟩, rfl⟩, ?_⟩
      ext x; exact htoPoly_eval ⟨w, hw⟩ x
  rw [← himg]
  exact (hasFieldPartitionProperty_of_closed_add_C id P hclosed hinj).1

/-- Concrete nonlinear polynomial evaluation subcode witness: for `3 ≤ n` and injective evaluation
points `β : Fin n → F`, the coset `{X_0 ^ 2 + C c | c : F}` defines a nonlinear code (`0 ∉ C`)
that satisfies `HasFieldPartitionProperty`. -/
theorem hasFieldPartitionProperty_nonlinear_quadShift {F : Type*} [Field F]
    {n : ℕ} (hn : 3 ≤ n) {β : Fin n → F} (hβ : Function.Injective β) :
    let C : Set (Fin n → F) :=
      Set.range fun c : F ↦ fun j : Fin n ↦ β j ^ 2 + c
    HasFieldPartitionProperty C ∧ (0 : Fin n → F) ∉ C := by
  classical
  let q₀ : MvPolynomial (Fin 1) F := MvPolynomial.X 0 ^ 2
  have hq0 : q₀.coeff 0 = 0 := by
    rw [← MvPolynomial.constantCoeff_eq]
    simp [q₀]
  refine ⟨⟨1, fun j _ ↦ β j, {q₀}, ?_, ?_, ?_⟩, ?_⟩
  · intro q hq
    rw [Finset.mem_singleton.mp hq]
    exact hq0
  · intro p₁ p₂ heq
    have hj0 : (0 : ℕ) < n := by omega
    have h0 := congrFun heq ⟨0, hj0⟩
    dsimp only at h0
    have hp₁ : p₁.1.1 = q₀ := Finset.mem_singleton.mp p₁.1.2
    have hp₂ : p₂.1.1 = q₀ := Finset.mem_singleton.mp p₂.1.2
    rw [hp₁, hp₂] at h0
    simp only [q₀, map_add, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C] at h0
    have hc : p₁.2 = p₂.2 := add_left_cancel h0
    exact Prod.ext (Subsingleton.elim _ _) hc
  · ext w
    simp only [Set.mem_range]
    constructor
    · rintro ⟨⟨⟨q, hq⟩, c⟩, hw⟩
      refine ⟨c, ?_⟩
      ext j
      have hqq : q = q₀ := Finset.mem_singleton.mp hq
      have hj := congrFun hw j
      dsimp only at hj
      rw [hqq] at hj
      simpa [q₀] using hj
    · rintro ⟨c, rfl⟩
      refine ⟨(⟨q₀, Finset.mem_singleton_self q₀⟩, c), ?_⟩
      ext j
      simp [q₀]
  · rintro ⟨c, hc⟩
    let f : F[X] := Polynomial.X ^ 2 + Polynomial.C c
    have hf_ne : f ≠ 0 := by
      intro h0
      have h2 := congrArg (fun p : F[X] ↦ p.coeff 2) h0
      simp [f] at h2
    have hf_deg : f.degree < (n : WithBot ℕ) := by
      have hd : f.degree ≤ ((2 : ℕ) : WithBot ℕ) := by
        refine (Polynomial.degree_add_le _ _).trans (max_le ?_ ?_)
        · simp
        · exact Polynomial.degree_C_le.trans (by decide)
      exact hd.trans_lt (WithBot.coe_lt_coe.mpr (show 2 < n by omega))
    have hf0 : f = 0 :=
      Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hβ.injOn
        (by simpa using hf_deg) fun j _ ↦ by
          have hj := congrFun hc j
          simpa [f] using hj
    exact hf_ne hf0

end FieldPartition

/-! ### 3. Circulant-block vs block-circulant quasi-cyclic bridge -/

section CirculantBlockBridge

/-- Block-interleaving column permutation `Fin (L * t) ≃ Fin (L * t)` sending block `(l, b)` in
`Fin L × Fin t` to `(b, l)` in `Fin t × Fin L`, bridging a `J × L` matrix of `t × t` circulant
blocks to a `t × t` block-circulant matrix of `J × L` blocks. -/
def blockInterleaveEquiv (L t : ℕ) : Fin (L * t) ≃ Fin (L * t) :=
  finProdFinEquiv.symm.trans
    ((Equiv.prodComm (Fin L) (Fin t)).trans
      (finProdFinEquiv.trans (finCongr (Nat.mul_comm t L))))

/-- Definitional formula for `blockInterleaveEquiv`. -/
theorem blockInterleaveEquiv_def (L t : ℕ) :
    blockInterleaveEquiv L t =
      finProdFinEquiv.symm.trans
        ((Equiv.prodComm (Fin L) (Fin t)).trans
          (finProdFinEquiv.trans (finCongr (Nat.mul_comm t L)))) := (rfl)

private lemma cyclicShiftPerm_pow_val_local {n : ℕ} [NeZero n] (k : ℕ) (i : Fin n) :
    (((TauCeti.cyclicShiftPerm n) ^ k) i : ℕ) = ((i : ℕ) + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.2]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, TauCeti.cyclicShiftPerm_apply_val, ih, Nat.mod_add_mod,
      Nat.add_assoc]

private lemma cyclicShiftEquiv_pow_apply_local {R : Type*} [Semiring R] (n k : ℕ) (v : Fin n → R)
    (i : Fin n) :
    (((TauCeti.cyclicShiftEquiv R n) ^ k) v) i = v (((TauCeti.cyclicShiftPerm n) ^ k).symm i) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, TauCeti.cyclicShiftEquiv_apply, ih]
    rfl

private lemma cyclicShiftPerm_sub_eq {t : ℕ} [NeZero t] (a b : Fin t) :
    TauCeti.cyclicShiftPerm t a - TauCeti.cyclicShiftPerm t b = a - b := by
  apply (ZMod.finEquiv t).injective
  have hcast : ∀ z : Fin t, ZMod.finEquiv t (TauCeti.cyclicShiftPerm t z) =
      ZMod.finEquiv t z + 1 := by
    intro z
    have hpos : 0 < t := NeZero.pos t
    obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
    have hv : ∀ u : Fin (m + 1), ZMod.finEquiv (m + 1) u = ((u : ℕ) : ZMod (m + 1)) := by
      intro u
      rw [← ZMod.natCast_zmod_val (ZMod.finEquiv (m + 1) u)]
      rfl
    rw [hv, hv, TauCeti.cyclicShiftPerm_apply_val, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]
  rw [map_sub, map_sub, hcast a, hcast b]
  ring

/-- If a parity-check matrix `H : Matrix (Fin (J * t)) (Fin (L * t)) F` decomposes into `J × L`
circulant `t × t` blocks (`Matrix.circulant`), then interleaving its columns via
`blockInterleaveEquiv L t` yields a parity-check code permutation-equivalent to `H.checkedBy` that
satisfies `TauCeti.IsQuasiCyclicCode L` (with index `(L * t) / L = t` when `1 ≤ L`). -/
theorem isQuasiCyclicCode_checkedBy_interleave_of_circulant_blocks
    {F : Type*} [Field F] {J L t : ℕ} (H : Matrix (Fin (J * t)) (Fin (L * t)) F)
    (v : Fin J → Fin L → (Fin t → F))
    (hH : ∀ (j : Fin J) (l : Fin L) (a b : Fin t),
      H (finProdFinEquiv (j, a)) (finProdFinEquiv (l, b)) = Matrix.circulant (v j l) a b) :
    let H_bc := H.submatrix id (blockInterleaveEquiv L t).symm
    TauCeti.IsPermutationEquivalent H.checkedBy H_bc.checkedBy ∧
      TauCeti.IsQuasiCyclicCode L H_bc.checkedBy := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [TauCeti.isPermutationEquivalent_iff]
    exact ⟨blockInterleaveEquiv L t,
      (Matrix.checkedBy_submatrix_equiv H (blockInterleaveEquiv L t).symm).symm⟩
  · rw [TauCeti.isQuasiCyclicCode_iff]
    intro x hx
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · simpa using hx
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · have hsub : (((TauCeti.cyclicShiftEquiv F (L * 0)) ^ L) x) = x :=
        funext fun i ↦ Fin.elim0 i
      rwa [hsub]
    have _ : NeZero L := ⟨hL.ne'⟩
    have _ : NeZero t := ⟨ht.ne'⟩
    have _ : NeZero (L * t) := ⟨(Nat.mul_pos hL ht).ne'⟩
    let eTL : Fin t × Fin L ≃ Fin (L * t) :=
      finProdFinEquiv.trans (finCongr (Nat.mul_comm t L))
    have heTL_val : ∀ (b : Fin t) (l : Fin L), (eTL (b, l) : ℕ) = b.1 * L + l.1 := by
      intro b l
      simp [eTL, finProdFinEquiv]
      ring
    have hshift_eTL : ∀ (b : Fin t) (l : Fin L),
        ((TauCeti.cyclicShiftPerm (L * t)) ^ L) (eTL (b, l)) =
          eTL (TauCeti.cyclicShiftPerm t b, l) := by
      intro b l
      apply Fin.ext
      rw [cyclicShiftPerm_pow_val_local, heTL_val, heTL_val, TauCeti.cyclicShiftPerm_apply_val]
      have hdiv := Nat.div_add_mod (b.1 + 1) t
      set q := (b.1 + 1) / t
      set r := (b.1 + 1) % t
      have hr_lt : r < t := Nat.mod_lt _ ht
      have hl_lt : l.1 < L := l.2
      have hlt_prod : r * L + l.1 < L * t := by nlinarith
      have hrew : b.1 * L + l.1 + L = (r * L + l.1) + q * (L * t) := by
        have hb1 : b.1 + 1 = t * q + r := hdiv.symm
        calc
          b.1 * L + l.1 + L = (b.1 + 1) * L + l.1 := by ring
          _ = (t * q + r) * L + l.1 := by rw [hb1]
          _ = (r * L + l.1) + q * (L * t) := by ring
      rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_prod]
    have hshift_symm : ∀ (b : Fin t) (l : Fin L),
        ((TauCeti.cyclicShiftPerm (L * t)) ^ L).symm (eTL (b, l)) =
          eTL ((TauCeti.cyclicShiftPerm t).symm b, l) := by
      intro b l
      apply (((TauCeti.cyclicShiftPerm (L * t)) ^ L)).injective
      rw [Equiv.apply_symm_apply, hshift_eTL, Equiv.apply_symm_apply]
    have hinter_symm : ∀ (b : Fin t) (l : Fin L),
        (blockInterleaveEquiv L t).symm (eTL (b, l)) = finProdFinEquiv (l, b) := by
      intro b l
      apply (blockInterleaveEquiv L t).injective
      rw [Equiv.apply_symm_apply]
      simp [blockInterleaveEquiv, eTL]
    rw [Matrix.mem_checkedBy_iff] at hx ⊢
    ext row
    obtain ⟨⟨j, a⟩, rfl⟩ := finProdFinEquiv.surjective row
    let a' : Fin t := (TauCeti.cyclicShiftPerm t).symm a
    have hx_row := congrFun hx (finProdFinEquiv (j, a'))
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Pi.zero_apply] at hx_row ⊢
    rw [← hx_row]
    rw [← Equiv.sum_comp eTL, ← Equiv.sum_comp eTL]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [← Equiv.sum_comp (TauCeti.cyclicShiftPerm t)]
    refine Finset.sum_congr rfl fun b' _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hinter_symm, hinter_symm, hH, hH, cyclicShiftEquiv_pow_apply_local, hshift_symm,
      Equiv.symm_apply_apply]
    congr 1
    rw [Matrix.circulant_apply, Matrix.circulant_apply]
    have ha_eq : a = TauCeti.cyclicShiftPerm t a' := (Equiv.apply_symm_apply _ a).symm
    rw [ha_eq, cyclicShiftPerm_sub_eq]

/-- Existential form of the circulant-block to quasi-cyclic code equivalence, also recording the
quasi-cyclic index `(L * t) / L = t` when `1 ≤ L`. -/
theorem exists_isQuasiCyclicCode_of_circulant_blocks
    {F : Type*} [Field F] {J L t : ℕ} (hL : 1 ≤ L)
    (H : Matrix (Fin (J * t)) (Fin (L * t)) F)
    (v : Fin J → Fin L → (Fin t → F))
    (hH : ∀ (j : Fin J) (l : Fin L) (a b : Fin t),
      H (finProdFinEquiv (j, a)) (finProdFinEquiv (l, b)) = Matrix.circulant (v j l) a b) :
    (L * t) / L = t ∧
      ∃ C_qc : TauCeti.LinearCode F (Fin (L * t)),
        TauCeti.IsPermutationEquivalent H.checkedBy C_qc ∧
          TauCeti.IsQuasiCyclicCode L C_qc :=
  ⟨Nat.mul_div_right t hL, H.submatrix id (blockInterleaveEquiv L t).symm |>.checkedBy,
    isQuasiCyclicCode_checkedBy_interleave_of_circulant_blocks H v hH⟩

/-- For two-level lifting degrees `t = ![3, 4]`, expanding `X 1 ^ 3` via `hqcSubmatrix` yields the
Kronecker product `I_{4, 3} ⊗ I_{3, 0}`, which reindexes on `Fin 12` to `shiftedId (ZMod 2) 12 9`.
-/
theorem hqcSubmatrix_exHQC1_left :
    let t : Fin 2 → ℕ := ![3, 4]
    let e12 : Fin (∏ i : Fin 2, t i) ≃ Fin 12 := finCongr (by decide)
    hqcSubmatrix (ZMod 2) 2 t (MvPolynomial.X 1 ^ 3) =
      kronMatrixProd (ZMod 2) 2 t (fun i ↦ shiftedId (ZMod 2) (t i) (![0, 3] i)) ∧
    Matrix.reindex e12 e12 (hqcSubmatrix (ZMod 2) 2 t (MvPolynomial.X 1 ^ 3)) =
      shiftedId (ZMod 2) 12 9 := by
  dsimp only
  have hmon : (MvPolynomial.X (1 : Fin 2) ^ 3 : MvPolynomial (Fin 2) (ZMod 2)) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (![0, 3] : Fin 2 → ℕ)) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial]
    exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : ZMod 2))
      (Finsupp.ext fun i ↦ by fin_cases i <;> simp)
  have h1 : hqcSubmatrix (ZMod 2) 2 ![3, 4] (MvPolynomial.X 1 ^ 3) =
      kronMatrixProd (ZMod 2) 2 ![3, 4]
        (fun i ↦ shiftedId (ZMod 2) ((![3, 4] : Fin 2 → ℕ) i) ((![0, 3] : Fin 2 → ℕ) i)) := by
    rw [hmon]
    exact hqcSubmatrix_monomial_one (ZMod 2) 2 ![3, 4] ![0, 3] (fun i ↦ by fin_cases i <;> decide)
  refine ⟨h1, ?_⟩
  let e12 : Fin (∏ i : Fin 2, (![3, 4] : Fin 2 → ℕ) i) ≃ Fin 12 := finCongr (by decide)
  ext r c
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, h1]
  set r' := (kronIndexEquiv 2 ![3, 4]).symm (e12.symm r)
  set c' := (kronIndexEquiv 2 ![3, 4]).symm (e12.symm c)
  have hr_eq : e12.symm r = kronIndexEquiv 2 ![3, 4] r' :=
    ((kronIndexEquiv 2 ![3, 4]).apply_symm_apply _).symm
  have hc_eq : e12.symm c = kronIndexEquiv 2 ![3, 4] c' :=
    ((kronIndexEquiv 2 ![3, 4]).apply_symm_apply _).symm
  rw [hr_eq, hc_eq, kronMatrixProd_shiftedId_apply, shiftedId_apply]
  have hr_val : r.1 = (r' 0 : ℕ) + 3 * (r' 1 : ℕ) := by
    have hv : (e12.symm r : ℕ) = r.1 := rfl
    rw [← hv, hr_eq, kronIndexEquiv_apply_val, Fin.sum_univ_two, Fin.prod_univ_two,
      Fin.prod_univ_two]
    simp; ring
  have hc_val : c.1 = (c' 0 : ℕ) + 3 * (c' 1 : ℕ) := by
    have hv : (e12.symm c : ℕ) = c.1 := rfl
    rw [← hv, hc_eq, kronIndexEquiv_apply_val, Fin.sum_univ_two, Fin.prod_univ_two,
      Fin.prod_univ_two]
    simp; ring
  have hr0 : (r' 0 : ℕ) < 3 := (r' 0).2
  have hr1 : (r' 1 : ℕ) < 4 := (r' 1).2
  have hc0 : (c' 0 : ℕ) < 3 := (c' 0).2
  have hc1 : (c' 1 : ℕ) < 4 := (c' 1).2
  have hiff : (∀ i : Fin 2,
      ((c' i : ℕ) + (![0, 3] : Fin 2 → ℕ) i) % (![3, 4] : Fin 2 → ℕ) i = (r' i : ℕ)) ↔
      (c.1 + 9) % 12 = r.1 := by
    rw [Fin.forall_fin_two, hr_val, hc_val]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; omega
  by_cases h : (c.1 + 9) % 12 = r.1
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

/-- For two-level lifting degrees `t = ![3, 4]`, expanding `X 1 * X 0 ^ 2` via `hqcSubmatrix`
yields the Kronecker product `I_{4, 1} ⊗ I_{3, 2}`. -/
theorem hqcSubmatrix_exHQC1_right :
    let t : Fin 2 → ℕ := ![3, 4]
    hqcSubmatrix (ZMod 2) 2 t (MvPolynomial.X 1 * MvPolynomial.X 0 ^ 2) =
      kronMatrixProd (ZMod 2) 2 t (fun i ↦ shiftedId (ZMod 2) (t i) (![2, 1] i)) := by
  dsimp only
  have hmon : (MvPolynomial.X (1 : Fin 2) * MvPolynomial.X 0 ^ 2 :
      MvPolynomial (Fin 2) (ZMod 2)) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (![2, 1] : Fin 2 → ℕ)) 1 := by
    rw [show (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) = MvPolynomial.X 1 ^ 1
      from (pow_one _).symm, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul]
    exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : ZMod 2))
      (Finsupp.ext fun i ↦ by fin_cases i <;> simp)
  rw [hmon]
  exact hqcSubmatrix_monomial_one (ZMod 2) 2 ![3, 4] ![2, 1] (fun i ↦ by fin_cases i <;> decide)

/-- Polynomial parity-check matrix `H(x) = [[1 + x^2, x, 0], [1, x^3, x^2]]` of Example 2.6
(`\label{ex:polynomial-circulants}`, Equation `\label{eq:poly-matrix}`, lines 194–220). -/
noncomputable def exPolyCirculantsHPoly :
    Matrix (Fin 2) (Fin 3) (MvPolynomial (Fin 1) (ZMod 2)) :=
  let x : MvPolynomial (Fin 1) (ZMod 2) := MvPolynomial.X 0
  Matrix.of ![![1 + x ^ 2, x, 0], ![1, x ^ 3, x ^ 2]]

/-- Displayed `8 × 12` binary quasi-cyclic parity-check matrix `H` of Example 2.6
(`\label{ex:polynomial-circulants}`, Equation `\label{eq:qc-matrix}`, lines 197–208). -/
def exPolyCirculantsBinaryH : Matrix (Fin 8) (Fin 12) (ZMod 2) :=
  Matrix.of ![
    ![1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0],
    ![0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1],
    ![0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0],
    ![0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0]]

private lemma coeff_X0_pow_fin1 {R : Type*} [CommSemiring R] (k : ℕ) (m : Fin 1 →₀ ℕ) :
    (MvPolynomial.X 0 ^ k : MvPolynomial (Fin 1) R).coeff m = if m 0 = k then 1 else 0 := by
  rw [MvPolynomial.coeff_X_pow]
  congr 1
  simp [Finsupp.ext_iff, Fin.forall_fin_one, eq_comm]

private lemma coeff_X0_fin1 {R : Type*} [CommSemiring R] (m : Fin 1 →₀ ℕ) :
    (MvPolynomial.X 0 : MvPolynomial (Fin 1) R).coeff m = if m 0 = 1 then 1 else 0 := by
  simpa using coeff_X0_pow_fin1 (R := R) 1 m

private lemma coeff_one_fin1 {R : Type*} [CommSemiring R] (m : Fin 1 →₀ ℕ) :
    (1 : MvPolynomial (Fin 1) R).coeff m = if m 0 = 0 then 1 else 0 := by
  simpa using coeff_X0_pow_fin1 (R := R) 0 m

/-- Verification of Example 2.6 (`\label{ex:polynomial-circulants}`, lines 194–220):
`exPolyCirculantsHPoly` is valid for lifting degree `t = 4`, has support weight matrix
`[[2, 1, 0], [1, 1, 1]]` of maximum entry `2` (Type-2), expands via `hqcMatrix` to the exact
`8 × 12` matrix `exPolyCirculantsBinaryH`, and checks a binary code permutation-equivalent to a
`TauCeti.IsQuasiCyclicCode 3` code of index `12 / 3 = 4`. -/
theorem exPolyCirculants_hqc :
    HQCValidPolyMatrix 1 2 3 ![4] exPolyCirculantsHPoly ∧
    Matrix.of (fun j l ↦ (exPolyCirculantsHPoly j l).support.card) =
      Matrix.of ![![2, 1, 0], ![1, 1, 1]] ∧
    (Finset.univ : Finset (Fin 2 × Fin 3)).sup
      (fun p ↦ (exPolyCirculantsHPoly p.1 p.2).support.card) = 2 ∧
    exPolyCirculantsBinaryH =
      Matrix.reindex (finProdFinEquiv.trans (finCongr (by decide)))
        (finProdFinEquiv.trans (finCongr (by decide)))
        (hqcMatrix (ZMod 2) 1 2 3 ![4] exPolyCirculantsHPoly) ∧
    IsHQCRepresented exPolyCirculantsBinaryH 1 2 3 ![4] ∧
    ((3 * 4) / 3 = 4 ∧
      ∃ C_qc : TauCeti.LinearCode (ZMod 2) (Fin 12),
        TauCeti.IsPermutationEquivalent exPolyCirculantsBinaryH.checkedBy C_qc ∧
          TauCeti.IsQuasiCyclicCode 3 C_qc) := by
  have hvalid : HQCValidPolyMatrix 1 2 3 ![4] exPolyCirculantsHPoly := by
    rw [hqcValidPolyMatrix_iff]
    intro j l m hm i
    rw [MvPolynomial.mem_support_iff] at hm
    fin_cases i
    change m 0 < 4
    by_contra! hge
    apply hm
    have h0 : m 0 ≠ 0 := by omega
    have h1 : m 0 ≠ 1 := by omega
    have h2 : m 0 ≠ 2 := by omega
    have h3 : m 0 ≠ 3 := by omega
    fin_cases j <;> fin_cases l <;>
      simp [exPolyCirculantsHPoly, coeff_X0_pow_fin1, coeff_X0_fin1, coeff_one_fin1,
        h0, h1, h2, h3]
  have hcard_pow : ∀ k : ℕ,
      (MvPolynomial.X 0 ^ k : MvPolynomial (Fin 1) (ZMod 2)).support.card = 1 := by
    intro k
    have hsupp : (MvPolynomial.X 0 ^ k : MvPolynomial (Fin 1) (ZMod 2)).support =
        {Finsupp.single 0 k} := by
      ext m
      simp [MvPolynomial.mem_support_iff, coeff_X0_pow_fin1, Finsupp.ext_iff, Fin.forall_fin_one]
    rw [hsupp, Finset.card_singleton]
  have hcard_00 :
      (1 + MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) (ZMod 2)).support.card = 2 := by
    have hsupp : (1 + MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) (ZMod 2)).support =
        {0, Finsupp.single 0 2} := by
      ext m
      simp only [MvPolynomial.mem_support_iff, Finset.mem_insert, Finset.mem_singleton,
        Finsupp.ext_iff, Fin.forall_fin_one, Finsupp.coe_zero, Pi.zero_apply,
        Finsupp.single_eq_same]
      change (1 : MvPolynomial (Fin 1) (ZMod 2)).coeff m +
        (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) (ZMod 2)).coeff m ≠ 0 ↔
        m 0 = 0 ∨ m 0 = 2
      rw [coeff_one_fin1, coeff_X0_pow_fin1]
      by_cases h0 : m 0 = 0
      · simp [h0]
      · by_cases h2 : m 0 = 2
        · simp [h2]
        · simp [h0, h2]
    have hne : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 2 := fun h ↦ by
      simpa using congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) h
    rw [hsupp, Finset.card_pair hne]
  have hwt : Matrix.of (fun j l ↦ (exPolyCirculantsHPoly j l).support.card) =
      Matrix.of ![![2, 1, 0], ![1, 1, 1]] := by
    ext j l
    fin_cases j <;> fin_cases l
    · exact hcard_00
    · simpa [exPolyCirculantsHPoly] using hcard_pow 1
    · simp [exPolyCirculantsHPoly]
    · simp [exPolyCirculantsHPoly]
    · exact hcard_pow 3
    · exact hcard_pow 2
  have hsup : (Finset.univ : Finset (Fin 2 × Fin 3)).sup
      (fun p ↦ (exPolyCirculantsHPoly p.1 p.2).support.card) = 2 := by
    have hfun : (fun p : Fin 2 × Fin 3 ↦ (exPolyCirculantsHPoly p.1 p.2).support.card) =
        fun p ↦ Matrix.of ![![2, 1, 0], ![1, 1, 1]] p.1 p.2 := by
      funext p; exact congrFun (congrFun hwt p.1) p.2
    rw [hfun]
    decide
  have hmat : exPolyCirculantsBinaryH =
      Matrix.reindex (finProdFinEquiv.trans (finCongr (by decide)))
        (finProdFinEquiv.trans (finCongr (by decide)))
        (hqcMatrix (ZMod 2) 1 2 3 ![4] exPolyCirculantsHPoly) := by
    let eR : Fin 2 × Fin (∏ i : Fin 1, (![4] : Fin 1 → ℕ) i) ≃ Fin 8 :=
      finProdFinEquiv.trans (finCongr (by decide))
    let eC : Fin 3 × Fin (∏ i : Fin 1, (![4] : Fin 1 → ℕ) i) ≃ Fin 12 :=
      finProdFinEquiv.trans (finCongr (by decide))
    let mk1 : Fin 4 → ((i : Fin 1) → Fin ((![4] : Fin 1 → ℕ) i)) :=
      fun x i ↦ Fin.cast (by fin_cases i; rfl) x
    suffices hall : ∀ (j : Fin 2) (a : Fin 4) (l : Fin 3) (b : Fin 4),
        exPolyCirculantsBinaryH (eR (j, kronIndexEquiv 1 ![4] (mk1 a)))
          (eC (l, kronIndexEquiv 1 ![4] (mk1 b))) =
          hqcSubmatrix (ZMod 2) 1 ![4] (exPolyCirculantsHPoly j l)
            (kronIndexEquiv 1 ![4] (mk1 a)) (kronIndexEquiv 1 ![4] (mk1 b)) by
      ext r c
      obtain ⟨⟨j, a0⟩, rfl⟩ := eR.surjective r
      obtain ⟨⟨l, b0⟩, rfl⟩ := eC.surjective c
      obtain ⟨fa, rfl⟩ := (kronIndexEquiv 1 ![4]).surjective a0
      obtain ⟨fb, rfl⟩ := (kronIndexEquiv 1 ![4]).surjective b0
      have hfa : fa = mk1 (fa 0) := by funext i; fin_cases i; rfl
      have hfb : fb = mk1 (fb 0) := by funext i; fin_cases i; rfl
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, eR.symm_apply_apply, eC.symm_apply_apply,
        hqcMatrix_apply, hfa, hfb]
      exact hall j (fa 0) l (fb 0)
    intro j a l b
    rw [hqcSubmatrix_apply_kronIndexEquiv (ZMod 2) 1 ![4] (fun i ↦ by fin_cases i; decide)]
    have heR : ∀ (j : Fin 2) (x : Fin 4),
        eR (j, kronIndexEquiv 1 ![4] (mk1 x)) = ⟨j.1 * 4 + x.1, by omega⟩ := fun j x ↦ by
      apply Fin.ext
      have hk : (kronIndexEquiv 1 ![4] (mk1 x) : ℕ) = x.1 := by
        rw [kronIndexEquiv_apply_val]
        simp [mk1]
      simp only [eR, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finProdFinEquiv,
        Equiv.coe_fn_mk]
      rw [hk, Fin.prod_univ_one]
      dsimp
      ring
    have heC : ∀ (l : Fin 3) (x : Fin 4),
        eC (l, kronIndexEquiv 1 ![4] (mk1 x)) = ⟨l.1 * 4 + x.1, by omega⟩ := fun l x ↦ by
      apply Fin.ext
      have hk : (kronIndexEquiv 1 ![4] (mk1 x) : ℕ) = x.1 := by
        rw [kronIndexEquiv_apply_val]
        simp [mk1]
      simp only [eC, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finProdFinEquiv,
        Equiv.coe_fn_mk]
      rw [hk, Fin.prod_univ_one]
      dsimp
      ring
    rw [heR, heC]
    fin_cases j <;> fin_cases l <;> fin_cases a <;> fin_cases b <;>
      simp [exPolyCirculantsHPoly, exPolyCirculantsBinaryH, coeff_X0_pow_fin1,
        coeff_X0_fin1, coeff_one_fin1, mk1]
  have hhqc : IsHQCRepresented exPolyCirculantsBinaryH 1 2 3 ![4] :=
    (isHQCRepresented_iff _ _ _ _ _).mpr ⟨by decide, by decide, exPolyCirculantsHPoly, hvalid, hmat⟩
  have hqc : (3 * 4) / 3 = 4 ∧
      ∃ C_qc : TauCeti.LinearCode (ZMod 2) (Fin 12),
        TauCeti.IsPermutationEquivalent exPolyCirculantsBinaryH.checkedBy C_qc ∧
          TauCeti.IsQuasiCyclicCode 3 C_qc :=
    exists_isQuasiCyclicCode_of_circulant_blocks (J := 2) (L := 3) (t := 4) (by decide : 1 ≤ 3)
      exPolyCirculantsBinaryH
      (fun j l d ↦ exPolyCirculantsBinaryH (finProdFinEquiv (j, d))
        (finProdFinEquiv (l, (0 : Fin 4))))
      (fun j l a b ↦ by rw [Matrix.circulant_apply]; revert j l a b; decide)
  exact ⟨hvalid, hwt, hsup, hmat, hhqc, hqc⟩

end CirculantBlockBridge

/-! ### 4. Additive field-shift Kronecker engine and intermediate level coarsening -/

section ShiftEvalBlock

/-- The `Fin r → Fin p` base-$p$ digit vector `(a_0, …, a_{r-1})` of a field element `y : F`
with respect to primitive element `α`, satisfying `y = ∑ i, a_i α^i`. -/
noncomputable def pAryFinDigits {F : Type*} [Field F] [Fintype F]
    {p r : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (y : F) : Fin r → Fin p :=
  fun i ↦ (ZMod.finEquiv p).symm (pAryDigitsEquiv hcard hα y i)

/-- Coordinate evaluation of `pAryFinDigits`. -/
@[simp]
theorem pAryFinDigits_apply {F : Type*} [Field F] [Fintype F]
    {p r : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (y : F) (i : Fin r) :
    pAryFinDigits hcard hα y i = (ZMod.finEquiv p).symm (pAryDigitsEquiv hcard hα y i) := by
  rfl

/-- Reconstructing `y : F` from `pAryFinDigits hcard hα y` in the power basis `1, α, …, α^{r-1}`.
-/
theorem sum_pAryFinDigits_eq {F : Type*} [Field F] [Fintype F]
    {p r : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (y : F) :
    (∑ i : Fin r, ((pAryFinDigits hcard hα y i : ℕ) : F) * (α : F) ^ (i : ℕ)) = y := by
  have hp : 0 < p := (Fact.out : Nat.Prime p).pos
  have hcast : ∀ z : ZMod p, ((((ZMod.finEquiv p).symm z : Fin p) : ℕ) : F) =
      (ZMod.cast z : F) := by
    intro z
    have hval : (((ZMod.finEquiv p).symm z : Fin p) : ℕ) = z.val := by
      cases p with | zero => omega | succ _ => rfl
    rw [hval, ZMod.cast_eq_val]
  calc
    (∑ i : Fin r, ((pAryFinDigits hcard hα y i : ℕ) : F) * (α : F) ^ (i : ℕ))
        = ∑ i : Fin r, (ZMod.cast (pAryDigitsEquiv hcard hα y i) : F) * (α : F) ^ (i : ℕ) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [pAryFinDigits_apply, hcast]
    _ = (pAryDigitsEquiv hcard hα).symm (pAryDigitsEquiv hcard hα y) :=
      (pAryDigitsEquiv_symm_apply hcard hα _).symm
    _ = y := (pAryDigitsEquiv hcard hα).symm_apply_apply y

/-- `pAryIndexEquiv hcard hα y` equals `tupleBaseEquiv p r (pAryFinDigits hcard hα y)`. -/
theorem pAryIndexEquiv_eq_tupleBaseEquiv_pAryFinDigits {F : Type*} [Field F] [Fintype F]
    {p r : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (y : F) :
    pAryIndexEquiv hcard hα y = tupleBaseEquiv p r (pAryFinDigits hcard hα y) := by
  apply Fin.ext
  conv_lhs => rw [← sum_pAryFinDigits_eq hcard hα y]
  rw [pAryIndexEquiv_apply_sum, tupleBaseEquiv_apply_val]

/-- Recovering `d : Fin r → Fin p` directly as `pAryFinDigits` of `∑ i, d_i α^i`. -/
theorem pAryFinDigits_sum_eq {F : Type*} [Field F] [Fintype F]
    {p r : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (d : Fin r → Fin p) :
    pAryFinDigits hcard hα (∑ i : Fin r, ((d i : ℕ) : F) * (α : F) ^ (i : ℕ)) = d := by
  apply (tupleBaseEquiv p r).injective
  rw [← pAryIndexEquiv_eq_tupleBaseEquiv_pAryFinDigits]
  apply Fin.ext
  rw [pAryIndexEquiv_apply_sum, tupleBaseEquiv_apply_val]

private lemma pAryDigitsEquiv_symm_tupleBaseEquiv {F : Type*} [Field F] [Fintype F]
    {p r : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (d : Fin r → Fin p) (i : Fin r) :
    pAryDigitsEquiv hcard hα ((pAryIndexEquiv hcard hα).symm (tupleBaseEquiv p r d)) i =
      ((d i : ℕ) : ZMod p) := by
  set x := (pAryIndexEquiv hcard hα).symm (tupleBaseEquiv p r d)
  have hx_idx : pAryIndexEquiv hcard hα x = tupleBaseEquiv p r d :=
    (pAryIndexEquiv hcard hα).apply_symm_apply _
  rw [pAryIndexEquiv_eq_tupleBaseEquiv_pAryFinDigits hcard hα x] at hx_idx
  have hdi : (ZMod.finEquiv p).symm (pAryDigitsEquiv hcard hα x i) = d i :=
    congrFun ((tupleBaseEquiv p r).injective hx_idx) i
  have hz : pAryDigitsEquiv hcard hα x i = ZMod.finEquiv p (d i) :=
    (ZMod.finEquiv p).eq_symm_apply.mp hdi.symm |>.symm
  rw [hz]
  have hval : (ZMod.finEquiv p (d i)).val = (d i : ℕ) := by
    cases p with | zero => exact absurd rfl (NeZero.ne 0) | succ _ => rfl
  rw [← hval, ZMod.natCast_zmod_val]

/-- The `p ^ r × p ^ r` binary matrix recording the additive shift `c ↦ y + c` in $p$-ary
lexicographic order (indexed on `Fin (∏ _ : Fin r, p)` to match `kronMatrixProd` and
`hqcSubmatrix`). -/
noncomputable def shiftEvalBlock {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (y : F) :
    Matrix (Fin (∏ _i : Fin r, p)) (Fin (∏ _i : Fin r, p)) (ZMod 2) :=
  let ePow : Fin (∏ _i : Fin r, p) ≃ Fin (p ^ r) := finCongr (by simp)
  Matrix.of fun row col ↦
    if y + (pAryIndexEquiv hcard hα).symm (ePow col) =
        (pAryIndexEquiv hcard hα).symm (ePow row) then 1 else 0

/-- Entry formula for `shiftEvalBlock`. -/
@[simp]
theorem shiftEvalBlock_apply {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (y : F) (row col : Fin (∏ _i : Fin r, p)) :
    let ePow : Fin (∏ _i : Fin r, p) ≃ Fin (p ^ r) := finCongr (by simp)
    shiftEvalBlock hcard hα y row col =
      if y + (pAryIndexEquiv hcard hα).symm (ePow col) =
          (pAryIndexEquiv hcard hα).symm (ePow row) then 1 else 0 := by
  rfl

/-- Fundamental Kronecker identity: for every `y ∈ F` with $p$-ary digits
`a = pAryFinDigits hcard hα y`, `shiftEvalBlock hcard hα y` equals the $r$-fold Kronecker product
`I_{p, a_{r-1}} ⊗ … ⊗ I_{p, a_0}` and equals the weight-one monomial HQC submatrix
`hqcSubmatrix (ZMod 2) r (fun _ ↦ p) (monomial a 1)`. -/
theorem shiftEvalBlock_eq_kronMatrixProd {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (y : F) :
    let a := pAryFinDigits hcard hα y
    shiftEvalBlock hcard hα y =
      kronMatrixProd (ZMod 2) r (fun _ ↦ p) (fun i ↦ shiftedId (ZMod 2) p (a i : ℕ)) ∧
    shiftEvalBlock hcard hα y =
      hqcSubmatrix (ZMod 2) r (fun _ ↦ p)
        (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (a i : ℕ)) 1) := by
  dsimp only
  set a := pAryFinDigits hcard hα y
  have h1 : shiftEvalBlock hcard hα y =
      kronMatrixProd (ZMod 2) r (fun _ ↦ p) (fun i ↦ shiftedId (ZMod 2) p (a i : ℕ)) := by
    ext row col
    obtain ⟨rDig, rfl⟩ := (kronIndexEquiv r (fun _ ↦ p)).surjective row
    obtain ⟨cDig, rfl⟩ := (kronIndexEquiv r (fun _ ↦ p)).surjective col
    rw [kronMatrixProd_shiftedId_apply, shiftEvalBlock_apply]
    let ePow : Fin (∏ _i : Fin r, p) ≃ Fin (p ^ r) := finCongr (by simp)
    have hePow_kron : ∀ d : Fin r → Fin p,
        ePow (kronIndexEquiv r (fun _ ↦ p) d) = tupleBaseEquiv p r d :=
      fun d ↦ Fin.ext (kronIndexEquiv_const_val p r d)
    rw [hePow_kron rDig, hePow_kron cDig]
    have hy_dig : ∀ i : Fin r, pAryDigitsEquiv hcard hα y i = ((a i : ℕ) : ZMod p) := by
      intro i
      have h1 := pAryIndexEquiv_eq_tupleBaseEquiv_pAryFinDigits hcard hα y
      have h2 := pAryDigitsEquiv_symm_tupleBaseEquiv hcard hα a i
      rwa [← h1, (pAryIndexEquiv hcard hα).symm_apply_apply] at h2
    have hiff :
        (y + (pAryIndexEquiv hcard hα).symm (tupleBaseEquiv p r cDig) =
          (pAryIndexEquiv hcard hα).symm (tupleBaseEquiv p r rDig)) ↔
        ∀ i : Fin r, ((cDig i : ℕ) + (a i : ℕ)) % p = (rDig i : ℕ) := by
      rw [← (pAryDigitsEquiv hcard hα).injective.eq_iff, map_add, funext_iff]
      refine forall_congr' fun i ↦ ?_
      rw [Pi.add_apply, hy_dig i, pAryDigitsEquiv_symm_tupleBaseEquiv hcard hα cDig i,
        pAryDigitsEquiv_symm_tupleBaseEquiv hcard hα rDig i, add_comm ((a i : ℕ) : ZMod p),
        ← Nat.cast_add]
      exact ⟨fun hz ↦ by
          have hval := congrArg ZMod.val hz
          rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (rDig i).2] at hval,
        fun hm ↦ by rw [← ZMod.natCast_mod ((cDig i : ℕ) + (a i : ℕ)) p, hm]⟩
    by_cases h : ∀ i : Fin r, ((cDig i : ℕ) + (a i : ℕ)) % p = (rDig i : ℕ)
    · simp [h, hiff.mpr h]
    · simp [h, mt hiff.mp h]
  exact ⟨h1, h1.trans (hqcSubmatrix_monomial_one (ZMod 2) r (fun _ ↦ p)
    (fun i ↦ (a i : ℕ)) fun i ↦ (a i).2).symm⟩

/-- `hqcSubmatrix` of the zero polynomial on `i` variables of constant size `p > 0` is `0`. -/
theorem hqcSubmatrix_zero_const (p i : ℕ) (hp : 0 < p) :
    hqcSubmatrix (ZMod 2) i (fun _ ↦ p) 0 = 0 := by
  ext row col
  obtain ⟨rDig, rfl⟩ := (kronIndexEquiv i (fun _ ↦ p)).surjective row
  obtain ⟨cDig, rfl⟩ := (kronIndexEquiv i (fun _ ↦ p)).surjective col
  simp [hqcSubmatrix_apply_kronIndexEquiv (ZMod 2) i (fun _ ↦ p) (fun _ ↦ hp) 0 rDig cDig]

private lemma kronIndexEquiv_split_digits {p r i : ℕ} [NeZero p] (hir : i ≤ r)
    (hiIdx : Fin (p ^ (r - i))) (loDig : Fin i → Fin p) :
    let ePowI : Fin (∏ _u : Fin i, p) ≃ Fin (p ^ i) := finCongr (by simp)
    let eSplit : Fin (p ^ (r - i)) × Fin (p ^ i) ≃ Fin (∏ _u : Fin r, p) :=
      finProdFinEquiv.trans
        (finCongr (by rw [← pow_add, Nat.sub_add_cancel hir, Finset.prod_const, Finset.card_fin]))
    let fullIdx := eSplit (hiIdx, ePowI (kronIndexEquiv i (fun _ ↦ p) loDig))
    (∀ u : Fin i,
      (kronIndexEquiv r (fun _ ↦ p)).symm fullIdx ⟨u.1, u.2.trans_le hir⟩ = loDig u) ∧
    (∀ v : Fin (r - i),
      (kronIndexEquiv r (fun _ ↦ p)).symm fullIdx ⟨i + v.1, by omega⟩ =
        (tupleBaseEquiv p (r - i)).symm hiIdx v) := by
  dsimp only
  have hp_pos : 0 < p := NeZero.pos p
  let ePowI : Fin (∏ _u : Fin i, p) ≃ Fin (p ^ i) := finCongr (by simp)
  let ePowR : Fin (∏ _u : Fin r, p) ≃ Fin (p ^ r) := finCongr (by simp)
  let eSplit : Fin (p ^ (r - i)) × Fin (p ^ i) ≃ Fin (∏ _u : Fin r, p) :=
    finProdFinEquiv.trans
      (finCongr (by rw [← pow_add, Nat.sub_add_cancel hir, Finset.prod_const, Finset.card_fin]))
  set loIdx : Fin (p ^ i) := ePowI (kronIndexEquiv i (fun _ ↦ p) loDig)
  set fullIdx := eSplit (hiIdx, loIdx)
  have hlo_eq : loIdx = tupleBaseEquiv p i loDig := Fin.ext (kronIndexEquiv_const_val p i loDig)
  have hkron_eq_base : ∀ w : Fin (∏ _u : Fin r, p),
      (kronIndexEquiv r (fun _ ↦ p)).symm w = (tupleBaseEquiv p r).symm (ePowR w) := by
    intro w
    obtain ⟨d, rfl⟩ := (kronIndexEquiv r (fun _ ↦ p)).surjective w
    have he : ePowR (kronIndexEquiv r (fun _ ↦ p) d) = tupleBaseEquiv p r d :=
      Fin.ext (kronIndexEquiv_const_val p r d)
    rw [he, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hfull_val : (ePowR fullIdx : ℕ) = hiIdx.1 * p ^ i + loIdx.1 := by
    change (fullIdx : ℕ) = _
    simp [fullIdx, eSplit, finProdFinEquiv]; ring
  rw [hkron_eq_base fullIdx]
  refine ⟨fun u ↦ ?_, fun v ↦ ?_⟩
  · apply Fin.ext
    rw [tupleBaseEquiv_symm_apply_val, hfull_val]
    set L : ℕ := loIdx.1
    have hpow_split : p ^ i = (p ^ (i - 1 - u.1) * p) * p ^ u.1 := by
      rw [mul_assoc, ← pow_succ', ← pow_add]; congr 1; omega
    have hrew : hiIdx.1 * p ^ i + L = L + (hiIdx.1 * p ^ (i - 1 - u.1) * p) * p ^ u.1 := by
      rw [hpow_split]; ring
    rw [hrew, Nat.add_mul_div_right _ _ (pow_pos hp_pos u.1), Nat.add_mul_mod_self_right]
    have hlo_sym := tupleBaseEquiv_symm_apply_val p i loIdx u
    have hlo_lhs : ((tupleBaseEquiv p i).symm loIdx u : ℕ) = (loDig u : ℕ) := by
      rw [hlo_eq, (tupleBaseEquiv p i).symm_apply_apply]
    exact hlo_sym.symm.trans hlo_lhs
  · apply Fin.ext
    rw [tupleBaseEquiv_symm_apply_val, tupleBaseEquiv_symm_apply_val, hfull_val]
    change ((hiIdx.1 * p ^ i + loIdx.1) / p ^ (i + v.1)) % p = (hiIdx.1 / p ^ v.1) % p
    rw [pow_add p i v.1, ← Nat.div_div_eq_div_mul, add_comm,
      Nat.add_mul_div_right _ _ (pow_pos hp_pos i), Nat.div_eq_of_lt loIdx.2, zero_add]

/-- Intermediate level-$i$ (`i ≤ r`) block decomposition of `shiftEvalBlock`: partitioning
`Fin (p ^ r)` into `p ^ (r - i)` blocks of size `p ^ i` yields on each `(rHi, cHi)` sub-block
either the weight-one $i$-variate monomial `hqcSubmatrix` `I_{p, a_{i-1}} ⊗ … ⊗ I_{p, a_0}` or
`0`. -/
theorem shiftEvalBlock_level_hqcSubmatrix {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r i : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (hir : i ≤ r) (y : F)
    (rHi cHi : Fin (p ^ (r - i))) :
    let a := pAryFinDigits hcard hα y
    let ePowI : Fin (∏ _u : Fin i, p) ≃ Fin (p ^ i) := finCongr (by simp)
    let eSplit : Fin (p ^ (r - i)) × Fin (p ^ i) ≃ Fin (∏ _u : Fin r, p) :=
      finProdFinEquiv.trans
        (finCongr (by rw [← pow_add, Nat.sub_add_cancel hir, Finset.prod_const, Finset.card_fin]))
    let hPoly : MvPolynomial (Fin i) (ZMod 2) :=
      if ∀ v : Fin (r - i),
          (((tupleBaseEquiv p (r - i)).symm cHi v : ℕ) + (a ⟨i + v.1, by omega⟩ : ℕ)) % p =
            ((tupleBaseEquiv p (r - i)).symm rHi v : ℕ) then
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun u : Fin i ↦ (a ⟨u.1, u.2.trans_le hir⟩ : ℕ)) 1
      else 0
    (∀ m ∈ hPoly.support, ∀ u : Fin i, m u < p) ∧
    (hPoly = 0 ∨
      hPoly = MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm fun u : Fin i ↦ (a ⟨u.1, u.2.trans_le hir⟩ : ℕ)) 1) ∧
    ∀ rLo cLo : Fin (∏ _u : Fin i, p),
      shiftEvalBlock hcard hα y (eSplit (rHi, ePowI rLo)) (eSplit (cHi, ePowI cLo)) =
        hqcSubmatrix (ZMod 2) i (fun _ ↦ p) hPoly rLo cLo := by
  dsimp only
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  set a := pAryFinDigits hcard hα y
  let P_hi : Prop := ∀ v : Fin (r - i),
    (((tupleBaseEquiv p (r - i)).symm cHi v : ℕ) + (a ⟨i + v.1, by omega⟩ : ℕ)) % p =
      ((tupleBaseEquiv p (r - i)).symm rHi v : ℕ)
  let monI : MvPolynomial (Fin i) (ZMod 2) :=
    MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm fun u : Fin i ↦ (a ⟨u.1, u.2.trans_le hir⟩ : ℕ)) 1
  set hPoly : MvPolynomial (Fin i) (ZMod 2) := if P_hi then monI else 0
  have hdeg : ∀ m ∈ hPoly.support, ∀ u : Fin i, m u < p := by
    intro m hm u
    dsimp only [hPoly] at hm
    split_ifs at hm
    · have hm_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
      subst hm_eq; simp
    · simp at hm
  have hdic : hPoly = 0 ∨ hPoly = monI := by
    dsimp only [hPoly]; split_ifs <;> simp
  refine ⟨hdeg, hdic, fun rLo cLo ↦ ?_⟩
  obtain ⟨rLoDig, rfl⟩ := (kronIndexEquiv i (fun _ ↦ p)).surjective rLo
  obtain ⟨cLoDig, rfl⟩ := (kronIndexEquiv i (fun _ ↦ p)).surjective cLo
  rw [(shiftEvalBlock_eq_kronMatrixProd hcard hα y).1]
  obtain ⟨hrLo, hrHi⟩ := kronIndexEquiv_split_digits hir rHi rLoDig
  obtain ⟨hcLo, hcHi⟩ := kronIndexEquiv_split_digits hir cHi cLoDig
  let ePowI : Fin (∏ _u : Fin i, p) ≃ Fin (p ^ i) := finCongr (by simp)
  let eSplit : Fin (p ^ (r - i)) × Fin (p ^ i) ≃ Fin (∏ _u : Fin r, p) :=
    finProdFinEquiv.trans
      (finCongr (by rw [← pow_add, Nat.sub_add_cancel hir, Finset.prod_const, Finset.card_fin]))
  set rFull := eSplit (rHi, ePowI (kronIndexEquiv i (fun _ ↦ p) rLoDig))
  set cFull := eSplit (cHi, ePowI (kronIndexEquiv i (fun _ ↦ p) cLoDig))
  have hrFull_eq :
      rFull = kronIndexEquiv r (fun _ ↦ p) ((kronIndexEquiv r (fun _ ↦ p)).symm rFull) :=
    ((kronIndexEquiv r (fun _ ↦ p)).apply_symm_apply _).symm
  have hcFull_eq :
      cFull = kronIndexEquiv r (fun _ ↦ p) ((kronIndexEquiv r (fun _ ↦ p)).symm cFull) :=
    ((kronIndexEquiv r (fun _ ↦ p)).apply_symm_apply _).symm
  rw [hrFull_eq, hcFull_eq, kronMatrixProd_shiftedId_apply]
  have hsplit_all :
      (∀ w : Fin r,
        (((kronIndexEquiv r (fun _ ↦ p)).symm cFull w : ℕ) + (a w : ℕ)) % p =
          ((kronIndexEquiv r (fun _ ↦ p)).symm rFull w : ℕ)) ↔
      (P_hi ∧ ∀ u : Fin i, ((cLoDig u : ℕ) + (a ⟨u.1, u.2.trans_le hir⟩ : ℕ)) % p =
        (rLoDig u : ℕ)) := by
    refine ⟨fun hall ↦ ⟨fun v ↦ ?_, fun u ↦ ?_⟩, fun ⟨hphi, hplo⟩ w ↦ ?_⟩
    · have hv := hall ⟨i + v.1, by omega⟩; rwa [hcHi v, hrHi v] at hv
    · have hu := hall ⟨u.1, u.2.trans_le hir⟩; rwa [hcLo u, hrLo u] at hu
    · by_cases hw : w.1 < i
      · simpa [hcLo ⟨w.1, hw⟩, hrLo ⟨w.1, hw⟩] using hplo ⟨w.1, hw⟩
      · let v : Fin (r - i) := ⟨w.1 - i, by omega⟩
        have hw_eq : (⟨i + v.1, by omega⟩ : Fin r) = w := Fin.ext (by dsimp [v]; omega)
        rw [← hw_eq, hcHi v, hrHi v]; exact hphi v
  dsimp only [hPoly]
  by_cases hP : P_hi
  · simp only [hP, ↓reduceIte]
    rw [hqcSubmatrix_monomial_one (ZMod 2) i (fun _ ↦ p)
        (fun u ↦ (a ⟨u.1, u.2.trans_le hir⟩ : ℕ)) (fun u ↦ (a _).2),
      kronMatrixProd_shiftedId_apply]
    by_cases hlo : ∀ u : Fin i,
        ((cLoDig u : ℕ) + (a ⟨u.1, u.2.trans_le hir⟩ : ℕ)) % p = (rLoDig u : ℕ)
    · rw [ite_eq_left (hsplit_all.mpr ⟨hP, hlo⟩), ite_eq_left hlo]
    · rw [ite_eq_right (fun hh ↦ hlo (hsplit_all.mp hh).2), ite_eq_right hlo]
  · rw [ite_eq_right hP, hqcSubmatrix_zero_const p i hp_pos, Matrix.zero_apply,
      ite_eq_right (fun hh ↦ hP (hsplit_all.mp hh).1)]

end ShiftEvalBlock

end Papers.arxiv_2512_23872
