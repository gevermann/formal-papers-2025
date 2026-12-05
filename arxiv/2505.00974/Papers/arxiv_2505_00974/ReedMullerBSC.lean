module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xuzhe Xia, Nicholas Kwan, and Lele Wang,
"On the Worst-Case Complexity of Gibbs Decoding for Reed--Muller Codes", arXiv:2505.00974 (v1),
https://arxiv.org/abs/2505.00974. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See Papers/arxiv-2505.00974/README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Coding.ReedMuller.Basic
public import PaperLib.InformationTheory.Coding.ReedMuller.Distance
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import TauCeti.InformationTheory.Hamming

/-!
# Binary Reed–Muller Codes and Binary Symmetric Channel Posteriors

This module formalizes Section II-A (`\label{sec:Reed-Muller}`, lines 181–225) of
`arXiv:2505.00974v1`: binary Reed–Muller codes $\mathrm{RM}(r, m)$ over
`TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m`, their multilinear monomial generator matrices $G$,
dimension $k = \sum_{i = 0}^r \binom{m}{i}$, rate $R = 2^{-m} \sum_{i = 0}^r \binom{m}{i}$,
minimum Hamming distance $2^{m - r}$ (reusing
`PaperLib.InformationTheory.Coding.ReedMuller.Distance`), the explicit $\mathrm{RM}(2, 3)$
generator matrix example, and the Binary Symmetric Channel posterior
$p(\mathbf{m} \mid \mathbf{y}) \propto \theta^{d_H(\mathbf{m} G, \mathbf{y})}$ bridged directly
to `InformationTheory.binarySymmetricChannel` and `InformationTheory.dmcExtend`.

## Main declarations

* `Papers.«arxiv-2505.00974».reedMullerCode_zmod_two_eq_range_eval_totalDegree_le`,
  `Papers.«arxiv-2505.00974».rmMonomialSupportLE`,
  `Papers.«arxiv-2505.00974».rmIndicatorExponent`,
  `Papers.«arxiv-2505.00974».rmMonomialSupportLEEquivReducedExponentsLE`,
  `Papers.«arxiv-2505.00974».rmMonomialEval`,
  `Papers.«arxiv-2505.00974».hammingNorm_rmMonomialEval`,
  `Papers.«arxiv-2505.00974».rmGeneratorMatrix`,
  `Papers.«arxiv-2505.00974».rmMonomialBasis`,
  `Papers.«arxiv-2505.00974».isGeneratorMatrix_rmGeneratorMatrix`,
  `Papers.«arxiv-2505.00974».linearIndependent_row_rmGeneratorMatrix`,
  `Papers.«arxiv-2505.00974».rmEncodingEquiv`,
  `Papers.«arxiv-2505.00974».finrank_reedMullerCode_zmod_two`,
  `Papers.«arxiv-2505.00974».rmRate`,
  `Papers.«arxiv-2505.00974».rmRate_eq_finrank_div_card`,
  `Papers.«arxiv-2505.00974».hammingMinDist_reedMullerCode_zmod_two`,
  `Papers.«arxiv-2505.00974».finrank_reedMullerCode_zmod_two_two_three`,
  `Papers.«arxiv-2505.00974».rm_two_three_rows_and_weights`,
  `Papers.«arxiv-2505.00974».rm_two_three_generator_entries`.
* `Papers.«arxiv-2505.00974».bscTheta`, `Papers.«arxiv-2505.00974».bscLikelihood`,
  `Papers.«arxiv-2505.00974».bscPosterior`,
  `Papers.«arxiv-2505.00974».toReal_dmcExtend_binarySymmetricChannel_eq_bscLikelihood`,
  `Papers.«arxiv-2505.00974».bscLikelihood_eq_bscTheta_pow_mul`,
  `Papers.«arxiv-2505.00974».bscPosterior_eq_bscLikelihood_div`,
  `Papers.«arxiv-2505.00974».isProbDist_bscPosterior`,
  `Papers.«arxiv-2505.00974».bscPosterior_div_bscPosterior`.

## Source correspondence

* `main.tex` (Section II-A `\label{sec:Reed-Muller}`, lines
  181–225).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_00974

open Finset InformationTheory InformationTheory.Coding Matrix MvPolynomial ProbabilityTheory
  Submodule TauCeti
open scoped BigOperators

/-! ### 1. Binary Reed–Muller Codes $\mathrm{RM}(r, m)$ and Monomial Generator Matrix -/

section ReedMullerBinary

/-- Over $\mathbb{F}_2$, the binary Reed–Muller code `reedMullerCode (ZMod 2) (r : ℤ) m` equals
the set of evaluation vectors `evalFuncLinearMap (ZMod 2) m f` of all $m$-variate polynomials
$f \in \mathbb{F}_2[z_1, \ldots, z_m]$ of total degree at most $r$. -/
theorem reedMullerCode_zmod_two_eq_range_eval_totalDegree_le (r m : ℕ) :
    (reedMullerCode (ZMod 2) (r : ℤ) m : Set ((Fin m → ZMod 2) → ZMod 2)) =
      {v | ∃ f : MvPolynomial (Fin m) (ZMod 2),
        f.totalDegree ≤ r ∧ evalFuncLinearMap (ZMod 2) m f = v} := by
  ext v
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
  constructor
  · intro hv
    let b := reedMullerCodeBasis (ZMod 2) (r : ℤ) m
    let c := b.repr ⟨v, hv⟩
    let f : MvPolynomial (Fin m) (ZMod 2) :=
      ∑ i : {i // i ∈ reducedExponentsLE (Fintype.card (ZMod 2)) (r : ℤ) m},
        c i • MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm i.1) (1 : ZMod 2)
    refine ⟨f, ?_, ?_⟩
    · refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
      refine (MvPolynomial.totalDegree_smul_le (c i) _).trans ?_
      refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      have hle := (mem_reducedExponentsLE_iff.mp i.2).2
      rw [← Nat.cast_sum] at hle
      exact Int.ofNat_le.mp hle
    · have hrepr := b.sum_repr ⟨v, hv⟩
      dsimp only [f]
      rw [map_sum]
      ext x
      have hx := congrFun (congrArg Subtype.val hrepr) x
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
        coe_reedMullerCodeBasis_apply, b] at hx
      rw [← hx]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, evalFuncLinearMap_monomial_one]
      rfl
  · rintro ⟨f, hf, rfl⟩
    exact eval_mem_reedMullerCode_of_totalDegree_le (ZMod 2) hf

/-- The finite index set $\{S \subseteq \mathrm{Fin}\,m : |S| \le r\}$ of multilinear monomials of
degree at most $r$ in $m$ binary variables. -/
def rmMonomialSupportLE (r m : ℕ) : Finset (Finset (Fin m)) :=
  Finset.univ.filter fun S : Finset (Fin m) ↦ S.card ≤ r

/-- Definitional filter formula for `rmMonomialSupportLE`. -/
theorem rmMonomialSupportLE_def (r m : ℕ) :
    rmMonomialSupportLE r m = Finset.univ.filter fun S : Finset (Fin m) ↦ S.card ≤ r :=
  by rfl

/-- Membership characterization for `rmMonomialSupportLE`. -/
@[simp, grind =]
theorem mem_rmMonomialSupportLE_iff {r m : ℕ} {S : Finset (Fin m)} :
    S ∈ rmMonomialSupportLE r m ↔ S.card ≤ r := by
  simp [rmMonomialSupportLE]

/-- The $0$-$1$ indicator exponent tuple $i_S : \mathrm{Fin}\,m \to \mathbb{N}$ of a variable subset
$S \subseteq \mathrm{Fin}\,m$, taking value $1$ on $S$ and $0$ on $S^c$. -/
def rmIndicatorExponent {m : ℕ} (S : Finset (Fin m)) : Fin m → ℕ :=
  fun i ↦ if i ∈ S then 1 else 0

/-- Definitional formula for `rmIndicatorExponent`. -/
theorem rmIndicatorExponent_def {m : ℕ} (S : Finset (Fin m)) :
    rmIndicatorExponent S = fun i ↦ if i ∈ S then 1 else 0 :=
  by rfl

/-- Pointwise evaluation of `rmIndicatorExponent`. -/
@[simp, grind =]
theorem rmIndicatorExponent_apply {m : ℕ} (S : Finset (Fin m)) (i : Fin m) :
    rmIndicatorExponent S i = if i ∈ S then 1 else 0 :=
  by rfl

/-- The coordinate sum of `rmIndicatorExponent S` equals `S.card`. -/
theorem sum_rmIndicatorExponent {m : ℕ} (S : Finset (Fin m)) :
    ∑ i : Fin m, rmIndicatorExponent S i = S.card := by
  simp [rmIndicatorExponent]

/-- Every $0$-$1$ indicator exponent tuple belongs to `reducedExponents 2 m`. -/
theorem rmIndicatorExponent_mem_reducedExponents {m : ℕ} (S : Finset (Fin m)) :
    rmIndicatorExponent S ∈ reducedExponents 2 m := by
  rw [mem_reducedExponents_iff]
  intro j
  rw [rmIndicatorExponent_apply]
  split_ifs <;> omega

/-- `rmIndicatorExponent S` lies in `reducedExponentsLE 2 (r : ℤ) m` if and only if
`S ∈ rmMonomialSupportLE r m`. -/
theorem rmIndicatorExponent_mem_reducedExponentsLE_iff {r m : ℕ} {S : Finset (Fin m)} :
    rmIndicatorExponent S ∈ reducedExponentsLE 2 (r : ℤ) m ↔ S ∈ rmMonomialSupportLE r m := by
  rw [mem_reducedExponentsLE_iff, mem_rmMonomialSupportLE_iff, ← Nat.cast_sum,
    sum_rmIndicatorExponent, Int.ofNat_le]
  exact and_iff_right (mem_reducedExponents_iff.mp (rmIndicatorExponent_mem_reducedExponents S))

/-- Canonical bijection between multilinear monomial supports `S ∈ rmMonomialSupportLE r m` and
binary-reduced exponent tuples `i ∈ reducedExponentsLE 2 (r : ℤ) m`. -/
def rmMonomialSupportLEEquivReducedExponentsLE (r m : ℕ) :
    {S : Finset (Fin m) // S ∈ rmMonomialSupportLE r m} ≃
      {i : Fin m → ℕ // i ∈ reducedExponentsLE 2 (r : ℤ) m} where
  toFun S := ⟨rmIndicatorExponent S.1, rmIndicatorExponent_mem_reducedExponentsLE_iff.mpr S.2⟩
  invFun i :=
    ⟨Finset.univ.filter fun j : Fin m ↦ i.1 j = 1, by
      rw [mem_rmMonomialSupportLE_iff]
      rcases mem_reducedExponentsLE_iff.mp i.2 with ⟨hlt, hsum⟩
      rw [← Nat.cast_sum] at hsum
      have hcard : #(Finset.univ.filter fun j : Fin m ↦ i.1 j = 1) = ∑ j : Fin m, i.1 j := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj := hlt j
        by_cases h1 : i.1 j = 1 <;> [simp [h1]; (simp [h1]; omega)]
      rw [hcard]
      exact Int.ofNat_le.mp hsum⟩
  left_inv S := by
    ext j
    simp [rmIndicatorExponent]
  right_inv i := by
    ext j
    rcases mem_reducedExponentsLE_iff.mp i.2 with ⟨hlt, _⟩
    have hj := hlt j
    simp only [rmIndicatorExponent_apply, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : i.1 j = 1 <;> [simp [h1]; (simp [h1]; omega)]

/-- Forward action of `rmMonomialSupportLEEquivReducedExponentsLE`. -/
@[simp, grind =]
theorem coe_rmMonomialSupportLEEquivReducedExponentsLE_apply (r m : ℕ)
    (S : {S : Finset (Fin m) // S ∈ rmMonomialSupportLE r m}) :
    (rmMonomialSupportLEEquivReducedExponentsLE r m S).1 = rmIndicatorExponent S.1 :=
  by rfl

/-- Inverse action of `rmMonomialSupportLEEquivReducedExponentsLE`. -/
@[simp, grind =]
theorem coe_rmMonomialSupportLEEquivReducedExponentsLE_symm_apply (r m : ℕ)
    (i : {i : Fin m → ℕ // i ∈ reducedExponentsLE 2 (r : ℤ) m}) :
    ((rmMonomialSupportLEEquivReducedExponentsLE r m).symm i).1 =
      Finset.univ.filter fun j : Fin m ↦ i.1 j = 1 :=
  by rfl

/-- The evaluation vector $\mathrm{Eval}(\prod_{i \in S} z_i) : \mathbb{F}_2^m \to \mathbb{F}_2$ of
the multilinear monomial indexed by $S \subseteq \mathrm{Fin}\,m$. -/
def rmMonomialEval {m : ℕ} (S : Finset (Fin m)) : (Fin m → ZMod 2) → ZMod 2 :=
  fun z ↦ ∏ i ∈ S, z i

/-- Definitional formula for `rmMonomialEval`. -/
theorem rmMonomialEval_def {m : ℕ} (S : Finset (Fin m)) :
    rmMonomialEval S = fun z ↦ ∏ i ∈ S, z i :=
  by rfl

/-- Pointwise evaluation of `rmMonomialEval`. -/
@[simp, grind =]
theorem rmMonomialEval_apply {m : ℕ} (S : Finset (Fin m)) (z : Fin m → ZMod 2) :
    rmMonomialEval S z = ∏ i ∈ S, z i :=
  by rfl

/-- At the empty variable subset `∅`, `rmMonomialEval ∅` is the all-ones vector `1`. -/
@[simp, grind =]
theorem rmMonomialEval_empty (m : ℕ) :
    rmMonomialEval (∅ : Finset (Fin m)) = 1 := by
  ext z
  simp [rmMonomialEval]

/-- `rmMonomialEval S` coincides with `monomialFun (ZMod 2) (fun i ↦ if i ∈ S then 1 else 0)`. -/
theorem rmMonomialEval_eq_monomialFun {m : ℕ} (S : Finset (Fin m)) :
    rmMonomialEval S = monomialFun (ZMod 2) (fun i ↦ if i ∈ S then 1 else 0) := by
  ext z
  rw [rmMonomialEval_apply, monomialFun_apply]
  have hterm : ∀ i : Fin m, z i ^ (if i ∈ S then 1 else 0) = if i ∈ S then z i else 1 := fun i ↦ by
    split_ifs <;> simp
  simp_rw [hterm, Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.prod_const_one, mul_one]

private lemma zmod_two_ne_zero_iff_eq_one (x : ZMod 2) : x ≠ 0 ↔ x = 1 := by
  revert x; decide

/-- The multilinear monomial $\prod_{i \in S} z_i$ over $\mathbb{F}_2$ evaluates to $1$ at
$z \in \mathbb{F}_2^m$ if and only if $z_i = 1$ for every $i \in S$. -/
theorem rmMonomialEval_eq_one_iff {m : ℕ} (S : Finset (Fin m)) (z : Fin m → ZMod 2) :
    rmMonomialEval S z = 1 ↔ ∀ i ∈ S, z i = 1 := by
  rw [rmMonomialEval_apply, ← zmod_two_ne_zero_iff_eq_one, Finset.prod_ne_zero_iff]
  exact forall₂_congr fun i _ ↦ zmod_two_ne_zero_iff_eq_one (z i)

/-- The multilinear monomial $\prod_{i \in S} z_i$ over $\mathbb{F}_2$ evaluates to $0$ at
$z \in \mathbb{F}_2^m$ if and only if $z_i = 0$ for some $i \in S$. -/
theorem rmMonomialEval_eq_zero_iff {m : ℕ} (S : Finset (Fin m)) (z : Fin m → ZMod 2) :
    rmMonomialEval S z = 0 ↔ ∃ i ∈ S, z i = 0 := by
  rw [rmMonomialEval_apply, Finset.prod_eq_zero_iff]

/-- Every multilinear monomial evaluation vector `rmMonomialEval S` with `S.card ≤ r` belongs to
`reedMullerCode (ZMod 2) (r : ℤ) m`. -/
theorem rmMonomialEval_mem_reedMullerCode {r m : ℕ} {S : Finset (Fin m)} (hS : S.card ≤ r) :
    rmMonomialEval S ∈ reedMullerCode (ZMod 2) (r : ℤ) m := by
  rw [rmMonomialEval_eq_monomialFun, ← rmIndicatorExponent_def]
  refine monomialFun_mem_reedMullerCode (ZMod 2) ?_ ?_
  · rw [ZMod.card]
    exact rmIndicatorExponent_mem_reducedExponents S
  · rw [← Nat.cast_sum, sum_rmIndicatorExponent]
    exact Int.ofNat_le.mpr hS

/-- The Hamming weight of the multilinear monomial evaluation vector `rmMonomialEval S` on
$\mathbb{F}_2^m$ is $2^{m - |S|}$. -/
theorem hammingNorm_rmMonomialEval {m : ℕ} (S : Finset (Fin m)) :
    hammingNorm (rmMonomialEval S) = 2 ^ (m - S.card) := by
  rw [hammingNorm]
  have hfilter :
      (Finset.univ.filter fun z : Fin m → ZMod 2 ↦ rmMonomialEval S z ≠ 0) =
        Finset.univ.filter fun z : Fin m → ZMod 2 ↦ ∀ i ∈ S, z i = 1 := by
    ext z
    simp [zmod_two_ne_zero_iff_eq_one]
  rw [hfilter]
  let e : {z : Fin m → ZMod 2 // ∀ i ∈ S, z i = 1} ≃ ({i : Fin m // i ∉ S} → ZMod 2) :=
    { toFun := fun z i ↦ z.1 i.1
      invFun := fun w ↦
        ⟨fun i ↦ if hi : i ∈ S then 1 else w ⟨i, hi⟩, fun i hi ↦ by simp [hi]⟩
      left_inv := fun z ↦ by
        ext i
        dsimp
        split_ifs with hi
        · exact (z.2 i hi).symm
        · rfl
      right_inv := fun w ↦ by
        ext ⟨i, hi⟩
        dsimp
        exact dite_eq_right hi }
  have hcard_sub := Fintype.card_congr e
  rw [Fintype.card_subtype] at hcard_sub
  rw [hcard_sub, Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl, Fintype.card_fin,
    Fintype.card_coe]

/-- The standard generator matrix $G$ of the binary Reed–Muller code $\mathrm{RM}(r, m)$, whose rows
are indexed by `S : {S : Finset (Fin m) // S ∈ rmMonomialSupportLE r m}` and equal the evaluation
vectors `rmMonomialEval S.1` across all $2^m$ points `z : Fin m → ZMod 2`. -/
def rmGeneratorMatrix (r m : ℕ) :
    Matrix {S : Finset (Fin m) // S ∈ rmMonomialSupportLE r m} (Fin m → ZMod 2) (ZMod 2) :=
  Matrix.of fun S z ↦ rmMonomialEval S.1 z

/-- Definitional formula for `rmGeneratorMatrix`. -/
theorem rmGeneratorMatrix_def (r m : ℕ) :
    rmGeneratorMatrix r m = Matrix.of fun S z ↦ rmMonomialEval S.1 z :=
  by rfl

/-- Entrywise evaluation of `rmGeneratorMatrix`. -/
@[simp, grind =]
theorem rmGeneratorMatrix_apply (r m : ℕ)
    (S : {S : Finset (Fin m) // S ∈ rmMonomialSupportLE r m}) (z : Fin m → ZMod 2) :
    rmGeneratorMatrix r m S z = rmMonomialEval S.1 z :=
  by rfl

/-- Row characterization of `rmGeneratorMatrix`. -/
theorem row_rmGeneratorMatrix (r m : ℕ)
    (S : {S : Finset (Fin m) // S ∈ rmMonomialSupportLE r m}) :
    (rmGeneratorMatrix r m).row S = rmMonomialEval S.1 :=
  by rfl

/-- Basis of `reedMullerCode (ZMod 2) (r : ℤ) m` indexed by multilinear monomial supports
`S : {S : Finset (Fin m) // S ∈ rmMonomialSupportLE r m}`. -/
def rmMonomialBasis (r m : ℕ) :
    Module.Basis {S : Finset (Fin m) // S ∈ rmMonomialSupportLE r m} (ZMod 2)
      (reedMullerCode (ZMod 2) (r : ℤ) m) :=
  (reedMullerCodeBasis (ZMod 2) (r : ℤ) m).reindex
    ((Equiv.subtypeEquivRight (by simp [ZMod.card])).trans
      (rmMonomialSupportLEEquivReducedExponentsLE r m).symm)

/-- Underlying evaluation vector of each basis element of `rmMonomialBasis`. -/
@[simp, grind =]
theorem coe_rmMonomialBasis_apply (r m : ℕ)
    (S : {S : Finset (Fin m) // S ∈ rmMonomialSupportLE r m}) :
    ((rmMonomialBasis r m S : reedMullerCode (ZMod 2) (r : ℤ) m) : (Fin m → ZMod 2) → ZMod 2) =
      rmMonomialEval S.1 := by
  rw [rmMonomialBasis, Module.Basis.reindex_apply, coe_reedMullerCodeBasis_apply]
  exact (rmMonomialEval_eq_monomialFun S.1).symm

/-- `rmGeneratorMatrix r m` is a generator matrix for `reedMullerCode (ZMod 2) (r : ℤ) m`. -/
theorem isGeneratorMatrix_rmGeneratorMatrix (r m : ℕ) :
    (reedMullerCode (ZMod 2) (r : ℤ) m).IsGeneratorMatrix (rmGeneratorMatrix r m) := by
  have h := LinearCode.isGeneratorMatrix_of_basis (rmMonomialBasis r m)
  have hmat :
      (Matrix.of fun S ↦ (rmMonomialBasis r m S : (Fin m → ZMod 2) → ZMod 2)) =
        rmGeneratorMatrix r m := by
    ext S z
    simp [rmGeneratorMatrix_apply]
  rwa [hmat] at h

/-- The rows of `rmGeneratorMatrix r m` are linearly independent over $\mathbb{F}_2$. -/
theorem linearIndependent_row_rmGeneratorMatrix (r m : ℕ) :
    LinearIndependent (ZMod 2) (rmGeneratorMatrix r m).row := by
  have h := LinearCode.linearIndependent_row_of_basis (rmMonomialBasis r m)
  have hmat :
      (Matrix.of fun S ↦ (rmMonomialBasis r m S : (Fin m → ZMod 2) → ZMod 2)) =
        rmGeneratorMatrix r m := by
    ext S z
    simp [rmGeneratorMatrix_apply]
  rwa [hmat] at h

/-- The linear encoding equivalence `msg ↦ msg ᵥ* rmGeneratorMatrix r m` from the message space
`{S : Finset (Fin m) // S ∈ rmMonomialSupportLE r m} → ZMod 2` onto
`reedMullerCode (ZMod 2) (r : ℤ) m`. -/
def rmEncodingEquiv (r m : ℕ) :
    ({S : Finset (Fin m) // S ∈ rmMonomialSupportLE r m} → ZMod 2) ≃ₗ[ZMod 2]
      reedMullerCode (ZMod 2) (r : ℤ) m :=
  (isGeneratorMatrix_rmGeneratorMatrix r m).encodingEquiv
    (linearIndependent_row_rmGeneratorMatrix r m)

/-- Evaluation of `rmEncodingEquiv` as vector-matrix multiplication
`msg ᵥ* rmGeneratorMatrix r m`. -/
@[simp, grind =]
theorem coe_rmEncodingEquiv_apply (r m : ℕ)
    (msg : {S : Finset (Fin m) // S ∈ rmMonomialSupportLE r m} → ZMod 2) :
    (rmEncodingEquiv r m msg : (Fin m → ZMod 2) → ZMod 2) = msg ᵥ* rmGeneratorMatrix r m :=
  (isGeneratorMatrix_rmGeneratorMatrix r m).coe_encodingEquiv_apply
    (linearIndependent_row_rmGeneratorMatrix r m) msg

/-- The number of multilinear monomials in $m$ variables of degree at most $r$ is
$\binom{m}{\le r} = \sum_{i = 0}^r \binom{m}{i}$. -/
theorem card_rmMonomialSupportLE (r m : ℕ) :
    #(rmMonomialSupportLE r m) = ∑ i ∈ Finset.range (r + 1), m.choose i := by
  have hbiUnion :
      rmMonomialSupportLE r m =
        (Finset.range (r + 1)).biUnion fun i ↦ (Finset.univ : Finset (Fin m)).powersetCard i := by
    ext S
    simp only [mem_rmMonomialSupportLE_iff, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard_univ]
    exact ⟨fun h ↦ ⟨S.card, Nat.lt_succ_of_le h, rfl⟩, fun ⟨i, hi, hcard⟩ ↦ by omega⟩
  rw [hbiUnion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S hSi hSj
    rw [Finset.mem_powersetCard_univ] at hSi hSj
    exact hij (hSi.symm.trans hSj)

/-- Exact dimension formula for the binary Reed–Muller code $\mathrm{RM}(r, m)$:
$\dim_{\mathbb{F}_2} \mathrm{RM}(r, m) = \sum_{i = 0}^r \binom{m}{i}$. -/
theorem finrank_reedMullerCode_zmod_two (r m : ℕ) :
    Module.finrank (ZMod 2) (reedMullerCode (ZMod 2) (r : ℤ) m) =
      ∑ i ∈ Finset.range (r + 1), m.choose i :=
  finrank_reedMullerCode_eq_sum_choose (ZMod.card 2) r m

/-- The rate $R = 2^{-m} \sum_{i = 0}^r \binom{m}{i}$ of the binary Reed–Muller code
$\mathrm{RM}(r, m)$. -/
def rmRate (r m : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (r + 1), (m.choose i : ℝ)) / (2 : ℝ) ^ m

/-- Definitional formula for `rmRate`. -/
theorem rmRate_def (r m : ℕ) :
    rmRate r m = (∑ i ∈ Finset.range (r + 1), (m.choose i : ℝ)) / (2 : ℝ) ^ m :=
  by rfl

/-- `rmRate r m` equals the ratio $\frac{k}{n}$ of the code dimension
$\dim_{\mathbb{F}_2} \mathrm{RM}(r, m)$ to the blocklength $|\mathbb{F}_2^m| = 2^m$. -/
theorem rmRate_eq_finrank_div_card (r m : ℕ) :
    rmRate r m =
      (Module.finrank (ZMod 2) (reedMullerCode (ZMod 2) (r : ℤ) m) : ℝ) /
        (Fintype.card (Fin m → ZMod 2) : ℝ) := by
  rw [rmRate_def, finrank_reedMullerCode_zmod_two, Nat.cast_sum, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

/-- **Minimum Hamming distance of $\mathrm{RM}(r, m)$**: for every $r \le m$, the binary
Reed–Muller code `reedMullerCode (ZMod 2) (r : ℤ) m` has minimum Hamming distance $2^{m - r}$,
direct specialization of `InformationTheory.Coding.hammingMinDist_reedMullerCode`. -/
theorem hammingMinDist_reedMullerCode_zmod_two {r m : ℕ} (hr : r ≤ m) :
    Set.hammingMinDist (reedMullerCode (ZMod 2) (r : ℤ) m : Set ((Fin m → ZMod 2) → ZMod 2)) =
      2 ^ (m - r) :=
  hammingMinDist_reedMullerCode (ZMod.card 2) hr

/-! #### Concrete example: $\mathrm{RM}(2, 3)$ (`main.tex` lines 190–209) -/

/-- The binary Reed–Muller code $\mathrm{RM}(2, 3)$ has dimension $k = \binom{3}{\le 2} = 7$. -/
theorem finrank_reedMullerCode_zmod_two_two_three :
    Module.finrank (ZMod 2) (reedMullerCode (ZMod 2) 2 3) = 7 := by
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, finrank_reedMullerCode_zmod_two]
  decide

/-- Explicit verification of the $7$ multilinear monomial rows of $\mathrm{RM}(2, 3)$
($z_1 z_2$, $z_1 z_3$, $z_2 z_3$, $z_1$, $z_2$, $z_3$, $1$) and their Hamming weights
($2, 2, 2, 4, 4, 4, 8$) on $\mathbb{F}_2^3$. -/
theorem rm_two_three_rows_and_weights :
    ({0, 1} : Finset (Fin 3)) ∈ rmMonomialSupportLE 2 3 ∧
      ({0, 2} : Finset (Fin 3)) ∈ rmMonomialSupportLE 2 3 ∧
      ({1, 2} : Finset (Fin 3)) ∈ rmMonomialSupportLE 2 3 ∧
      ({0} : Finset (Fin 3)) ∈ rmMonomialSupportLE 2 3 ∧
      ({1} : Finset (Fin 3)) ∈ rmMonomialSupportLE 2 3 ∧
      ({2} : Finset (Fin 3)) ∈ rmMonomialSupportLE 2 3 ∧
      (∅ : Finset (Fin 3)) ∈ rmMonomialSupportLE 2 3 ∧
      hammingNorm (rmMonomialEval ({0, 1} : Finset (Fin 3))) = 2 ∧
      hammingNorm (rmMonomialEval ({0, 2} : Finset (Fin 3))) = 2 ∧
      hammingNorm (rmMonomialEval ({1, 2} : Finset (Fin 3))) = 2 ∧
      hammingNorm (rmMonomialEval ({0} : Finset (Fin 3))) = 4 ∧
      hammingNorm (rmMonomialEval ({1} : Finset (Fin 3))) = 4 ∧
      hammingNorm (rmMonomialEval ({2} : Finset (Fin 3))) = 4 ∧
      hammingNorm (rmMonomialEval (∅ : Finset (Fin 3))) = 8 := by
  simp only [mem_rmMonomialSupportLE_iff, hammingNorm_rmMonomialEval]
  decide

/-- Explicit $7 \times 8$ entry verification of the $\mathrm{RM}(2, 3)$ generator matrix displayed
in `main.tex` lines 192–208, with columns ordered reverse-lexicographically
$(1,1,1), (1,1,0), (1,0,1), (1,0,0), (0,1,1), (0,1,0), (0,0,1), (0,0,0)$. -/
theorem rm_two_three_generator_entries :
    let cols : List (Fin 3 → ZMod 2) :=
      [![1, 1, 1], ![1, 1, 0], ![1, 0, 1], ![1, 0, 0],
       ![0, 1, 1], ![0, 1, 0], ![0, 0, 1], ![0, 0, 0]]
    cols.map (rmMonomialEval ({0, 1} : Finset (Fin 3))) = [1, 1, 0, 0, 0, 0, 0, 0] ∧
      cols.map (rmMonomialEval ({0, 2} : Finset (Fin 3))) = [1, 0, 1, 0, 0, 0, 0, 0] ∧
      cols.map (rmMonomialEval ({1, 2} : Finset (Fin 3))) = [1, 0, 0, 0, 1, 0, 0, 0] ∧
      cols.map (rmMonomialEval ({0} : Finset (Fin 3))) = [1, 1, 1, 1, 0, 0, 0, 0] ∧
      cols.map (rmMonomialEval ({1} : Finset (Fin 3))) = [1, 1, 0, 0, 1, 1, 0, 0] ∧
      cols.map (rmMonomialEval ({2} : Finset (Fin 3))) = [1, 0, 1, 0, 1, 0, 1, 0] ∧
      cols.map (rmMonomialEval (∅ : Finset (Fin 3))) = [1, 1, 1, 1, 1, 1, 1, 1] := by
  dsimp only [rmMonomialEval]
  decide

end ReedMullerBinary

/-! ### 2. Binary Symmetric Channel (BSC) Likelihood, Posterior, and DMC Bridge -/

section BSCPosterior

/-- The Binary Symmetric Channel crossover ratio $\theta = \frac{p}{1 - p}$. -/
def bscTheta (p : ℝ) : ℝ :=
  p / (1 - p)

/-- Definitional formula for `bscTheta`. -/
theorem bscTheta_def (p : ℝ) :
    bscTheta p = p / (1 - p) :=
  by rfl

/-- For crossover probability $0 < p < 1$, the BSC ratio $\theta = \frac{p}{1 - p}$ is strictly
positive. -/
theorem bscTheta_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < bscTheta p :=
  div_pos hp0 (sub_pos.mpr hp1)

/-- For crossover probability $p < \frac{1}{2}$, the BSC ratio $\theta = \frac{p}{1 - p}$ satisfies
$\theta < 1$. -/
theorem bscTheta_lt_one {p : ℝ} (hp : p < 1 / 2) :
    bscTheta p < 1 := by
  rw [bscTheta_def, div_lt_one (by linarith)]
  linarith

variable {K N : Type*} [Fintype K] [Fintype N]

/-- The Binary Symmetric Channel likelihood $p(\mathbf{y} \mid \mathbf{m}) =
p^{d_H(\mathbf{m} G, \mathbf{y})} (1 - p)^{|N| - d_H(\mathbf{m} G, \mathbf{y})}$ for a message
$\mathbf{m} : K \to \mathbb{F}_2$, generator matrix $G : \mathrm{Matrix}\,K\,N\,\mathbb{F}_2$,
crossover probability $p \in \mathbb{R}$, and received word $\mathbf{y} : N \to \mathbb{F}_2$. -/
def bscLikelihood (G : Matrix K N (ZMod 2)) (p : ℝ) (y : N → ZMod 2) (msg : K → ZMod 2) : ℝ :=
  p ^ hammingDist (msg ᵥ* G) y * (1 - p) ^ (Fintype.card N - hammingDist (msg ᵥ* G) y)

/-- Definitional formula for `bscLikelihood`. -/
theorem bscLikelihood_def (G : Matrix K N (ZMod 2)) (p : ℝ) (y : N → ZMod 2)
    (msg : K → ZMod 2) :
    bscLikelihood G p y msg =
      p ^ hammingDist (msg ᵥ* G) y * (1 - p) ^ (Fintype.card N - hammingDist (msg ᵥ* G) y) :=
  by rfl

/-- Bridge to canonical `InformationTheory.binarySymmetricChannel` and
`InformationTheory.dmcExtend`: under any coordinate numbering `eN : N ≃ Fin (Fintype.card N)` and
alphabet bijection `eB : ZMod 2 ≃ Bool`, the memoryless BSC transition probability equals
`bscLikelihood G p y msg`. -/
theorem toReal_dmcExtend_binarySymmetricChannel_eq_bscLikelihood
    (G : Matrix K N (ZMod 2)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (eN : N ≃ Fin (Fintype.card N)) (eB : ZMod 2 ≃ Bool)
    (y : N → ZMod 2) (msg : K → ZMod 2) :
    (dmcExtend (Fintype.card N) (binarySymmetricChannel p hp0 hp1)
      (fun i ↦ eB ((msg ᵥ* G) (eN.symm i)))
      (fun i ↦ eB (y (eN.symm i)))).toReal = bscLikelihood G p y msg := by
  rw [dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod]
  simp_rw [toReal_binarySymmetricChannel_apply]
  have hprod :
      ∏ i : Fin (Fintype.card N),
          (if eB (y (eN.symm i)) = eB ((msg ᵥ* G) (eN.symm i)) then 1 - p else p) =
        ∏ j : N, (if (msg ᵥ* G) j = y j then 1 - p else p) := by
    refine Fintype.prod_equiv eN.symm _ _ fun i ↦ ?_
    simp [eB.injective.eq_iff, eq_comm]
  rw [hprod, Finset.prod_ite, Finset.prod_const, Finset.prod_const, mul_comm, bscLikelihood_def]
  have hne : #(Finset.univ.filter fun j : N ↦ ¬(msg ᵥ* G) j = y j) =
      hammingDist (msg ᵥ* G) y := rfl
  have heq : #(Finset.univ.filter fun j : N ↦ (msg ᵥ* G) j = y j) =
      Fintype.card N - hammingDist (msg ᵥ* G) y := by
    have hadd := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset N)) (p := fun j : N ↦ (msg ᵥ* G) j = y j)
    rw [Finset.card_univ, hne] at hadd
    omega
  rw [hne, heq]

/-- For $0 < p < 1$, the BSC likelihood `bscLikelihood G p y msg` is strictly positive. -/
theorem bscLikelihood_pos (G : Matrix K N (ZMod 2)) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (y : N → ZMod 2) (msg : K → ZMod 2) :
    0 < bscLikelihood G p y msg :=
  mul_pos (pow_pos hp0 _) (pow_pos (sub_pos.mpr hp1) _)

/-- Factorization of the BSC likelihood into $\theta^{d_H(\mathbf{m} G, \mathbf{y})} (1 - p)^{|N|}$
for $p \ne 1$. -/
theorem bscLikelihood_eq_bscTheta_pow_mul (G : Matrix K N (ZMod 2)) {p : ℝ} (hp : p ≠ 1)
    (y : N → ZMod 2) (msg : K → ZMod 2) :
    bscLikelihood G p y msg =
      bscTheta p ^ hammingDist (msg ᵥ* G) y * (1 - p) ^ Fintype.card N := by
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp.symm
  have hd : hammingDist (msg ᵥ* G) y ≤ Fintype.card N := hammingDist_le_card_fintype
  rw [bscLikelihood_def, bscTheta_def, div_pow,
    ← Nat.add_sub_of_le hd, pow_add (1 - p) (hammingDist (msg ᵥ* G) y),
    ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ h1p), Nat.add_sub_cancel_left]

/-- The normalized BSC posterior distribution
$p(\mathbf{m} \mid \mathbf{y}) = \frac{\theta^{d_H(\mathbf{m} G, \mathbf{y})}}
{\sum_{\mathbf{m}' \in \mathbb{F}_2^K} \theta^{d_H(\mathbf{m}' G, \mathbf{y})}}$ under a uniform
message prior on $\mathbb{F}_2^K$. -/
def bscPosterior (G : Matrix K N (ZMod 2)) (p : ℝ) (y : N → ZMod 2) (msg : K → ZMod 2) : ℝ :=
  let _ : DecidableEq K := Classical.decEq K
  bscTheta p ^ hammingDist (msg ᵥ* G) y /
    ∑ msg' : K → ZMod 2, bscTheta p ^ hammingDist (msg' ᵥ* G) y

/-- Definitional formula for `bscPosterior`. -/
theorem bscPosterior_def (G : Matrix K N (ZMod 2)) (p : ℝ) (y : N → ZMod 2)
    (msg : K → ZMod 2) :
    bscPosterior G p y msg =
      let _ : DecidableEq K := Classical.decEq K
      bscTheta p ^ hammingDist (msg ᵥ* G) y /
        ∑ msg' : K → ZMod 2, bscTheta p ^ hammingDist (msg' ᵥ* G) y :=
  by rfl

/-- For $0 < p < 1$, the denominator $\sum_{\mathbf{m}'} \theta^{d_H(\mathbf{m}' G, \mathbf{y})}$
of `bscPosterior` is strictly positive. -/
theorem sum_bscTheta_pow_hammingDist_pos [DecidableEq K] (G : Matrix K N (ZMod 2)) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (y : N → ZMod 2) :
    0 < ∑ msg' : K → ZMod 2, bscTheta p ^ hammingDist (msg' ᵥ* G) y :=
  Finset.sum_pos (fun _ _ ↦ pow_pos (bscTheta_pos hp0 hp1) _) Finset.univ_nonempty

/-- Bayes' rule representation of `bscPosterior`: for $0 < p < 1$, `bscPosterior G p y msg` equals
the normalized BSC likelihood $\frac{p(\mathbf{y} \mid \mathbf{m})}
{\sum_{\mathbf{m}'} p(\mathbf{y} \mid \mathbf{m}')}$. -/
theorem bscPosterior_eq_bscLikelihood_div [DecidableEq K] (G : Matrix K N (ZMod 2)) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (y : N → ZMod 2) (msg : K → ZMod 2) :
    bscPosterior G p y msg =
      bscLikelihood G p y msg / ∑ msg' : K → ZMod 2, bscLikelihood G p y msg' := by
  have hden₁ : (∑ msg' : K → ZMod 2, bscTheta p ^ hammingDist (msg' ᵥ* G) y) ≠ 0 :=
    (sum_bscTheta_pow_hammingDist_pos G hp0 hp1 y).ne'
  have hden₂ : (∑ msg' : K → ZMod 2, bscLikelihood G p y msg') ≠ 0 :=
    (Finset.sum_pos (fun msg' _ ↦ bscLikelihood_pos G hp0 hp1 y msg') Finset.univ_nonempty).ne'
  rw [bscPosterior_def]
  dsimp only
  have huniv :
      @Finset.univ (K → ZMod 2) (@Pi.instFintype K (fun _ ↦ ZMod 2) (Classical.decEq K) _ _) =
        Finset.univ := by
    ext x
    simp
  rw [huniv, div_eq_div_iff hden₁ hden₂]
  simp_rw [bscLikelihood_eq_bscTheta_pow_mul G hp1.ne y, ← Finset.sum_mul]
  ring

/-- For $0 < p < 1$, every message $\mathbf{m} \in \mathbb{F}_2^K$ has strictly positive BSC
posterior probability $p(\mathbf{m} \mid \mathbf{y}) > 0$. -/
theorem bscPosterior_pos (G : Matrix K N (ZMod 2)) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (y : N → ZMod 2) (msg : K → ZMod 2) :
    0 < bscPosterior G p y msg := by
  let _ : DecidableEq K := Classical.decEq K
  rw [bscPosterior_def]
  exact div_pos (pow_pos (bscTheta_pos hp0 hp1) _) (sum_bscTheta_pow_hammingDist_pos G hp0 hp1 y)

/-- For $0 < p < 1$, `bscPosterior G p y` is a probability distribution on the message space
$K \to \mathbb{F}_2$. -/
theorem isProbDist_bscPosterior [DecidableEq K] (G : Matrix K N (ZMod 2)) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (y : N → ZMod 2) :
    IsProbDist (bscPosterior G p y) := by
  have hden := sum_bscTheta_pow_hammingDist_pos G hp0 hp1 y
  refine ⟨fun msg ↦ (bscPosterior_pos G hp0 hp1 y msg).le, ?_⟩
  simp_rw [bscPosterior_def]
  have huniv :
      @Finset.univ (K → ZMod 2) (@Pi.instFintype K (fun _ ↦ ZMod 2) (Classical.decEq K) _ _) =
        Finset.univ := by
    ext x
    simp
  rw [← Finset.sum_div, huniv]
  exact div_self hden.ne'

/-- **Posterior ratio power law**: for $0 < p < 1$ and any two messages
$\mathbf{m}', \mathbf{m} \in \mathbb{F}_2^K$,
$\frac{p(\mathbf{m}' \mid \mathbf{y})}{p(\mathbf{m} \mid \mathbf{y})} =
\theta^{d_H(\mathbf{m}' G, \mathbf{y}) - d_H(\mathbf{m} G, \mathbf{y})}$. -/
theorem bscPosterior_div_bscPosterior (G : Matrix K N (ZMod 2)) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (y : N → ZMod 2) (msg' msg : K → ZMod 2) :
    bscPosterior G p y msg' / bscPosterior G p y msg =
      bscTheta p ^ ((hammingDist (msg' ᵥ* G) y : ℤ) - (hammingDist (msg ᵥ* G) y : ℤ)) := by
  let _ : DecidableEq K := Classical.decEq K
  have hden : (∑ m : K → ZMod 2, bscTheta p ^ hammingDist (m ᵥ* G) y) ≠ 0 :=
    (sum_bscTheta_pow_hammingDist_pos G hp0 hp1 y).ne'
  have hθ : bscTheta p ≠ 0 := (bscTheta_pos hp0 hp1).ne'
  rw [bscPosterior_def, bscPosterior_def]
  dsimp only
  rw [div_div_div_cancel_right₀ hden, zpow_sub₀ hθ, zpow_natCast, zpow_natCast]

end BSCPosterior

end Papers.arxiv_2505_00974
