module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oren Dubin, Noam Oz, Noga Ron-Zewi,
   "Efficient Decoding of Double-Circulant and Wozencraft Codes From Square-Root Errors",
   arXiv:2507.13548, https://arxiv.org/abs/2507.13548, DOI:
   https://doi.org/10.1109/tit.2026.3689757. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13548.SidonDoubleCirculant
public import Papers.arxiv_2507_13548.WozencraftTransform

import PaperLib.InformationTheory.Coding.SingletonBound

/-!
# Efficiently Decodable Wozencraft Codes and Limitations of Cyclic Instantiations

This module formalizes Section 5.2, Section 5.3, and the open conjecture from Section 1 (`main.tex`,
lines 88–90) of Dubin–Oz–Ron-Zewi, *Efficient Decoding of Double-circulant and Wozencraft Codes
from Square-root Errors* (`arXiv:2507.13548`):

1. **Explicit Sidon–Wozencraft construction and square-root decoding
   (`\label{subsec:sidon_to_wozen}`, `main.tex` lines 659–668)**:
   instantiating `Papers.arxiv_2507_13548.wozencraftCodeOfDoubleCirculant`,
   `Papers.arxiv_2507_13548.weldonDecodeWithList`, and
   `Papers.arxiv_2507_13548.wozencraftDecode` with the Bose–Chowla Sidon double-circulant codes
   defines
   `Papers.arxiv_2507_13548.explicitSidonWozencraftCode`,
   `Papers.arxiv_2507_13548.explicitSidonWozencraftDecodeWithList`, and
   `Papers.arxiv_2507_13548.explicitSidonWozencraftDecode`, with $\Omega(\sqrt{k})$ distance and
   $(d / 2)$-decoding
   (`Papers.arxiv_2507_13548.explicitSidonWozencraftCode_params`,
   `Papers.arxiv_2507_13548.sidon_wozencraft_family`,
   `Papers.arxiv_2507_13548.exists_sidon_wozencraft_family_of_isPrimePow`).
2. **Conditional instantiation under Artin's conjecture (`main.tex` lines 670–677) and binary
   witness ($F = \mathbb{F}_2$, $k = 29$)**:
   assuming `Int.ArtinPrimitiveRootDensityConjecture`, every odd prime-power alphabet size
   $p^{2j + 1}$ (and every prime $q$) yields an infinite prime-density Sidon–Wozencraft family
   (`Papers.arxiv_2507_13548.artin_implies_sidon_wozencraft_family_of_odd_prime_pow`,
   `Papers.arxiv_2507_13548.artin_implies_sidon_wozencraft_family_of_card_prime`,
   `Papers.arxiv_2507_13548.artin_implies_sidon_wozencraft_family_of_prime`). Unconditionally at
   $F = \mathbb{F}_2,
   k = 29$, `Papers.arxiv_2507_13548.explicitSidonWozencraftCode_witness_zmod_two_twentyNine`
   exhibits a
   $[56, 28, \ge 3]_2$ Wozencraft code and recovers a 1-bit-corrupted nonzero codeword via both
   `explicitSidonWozencraftDecodeWithList` and `explicitSidonWozencraftDecode`.
3. **Algebraic limitations of Fourier and cyclic instantiations (`\label{subsec:cyc_to_circ_limit}`,
   `main.tex` lines 680–725)**:
   * *Fourier block-length obstruction (`main.tex` line 685)*: for $2 \le q$ and $s + 2 < q^s$ (in
     particular for all $q \ge 2, s \ge 3$ and all $q \ge 3, s \ge 2$, sharp at $q = 2, s = 2$), $q$
     is never a primitive root modulo $q^s - 1$
     (`Papers.arxiv_2507_13548.not_isPrimitiveRootMod_pow_sub_one`).
   * *Primal-or-dual distance $\le 2$ for cyclic codes at primitive-root prime lengths (`main.tex`
     lines 689–701)*: if $n$ is prime and $\lvert F \rvert$ is a primitive root modulo $n$, every
     cyclic code $C \subseteq F^n$ satisfies $\min\{\Delta(C), \Delta(C^\perp)\} \le 2$
     (`Papers.arxiv_2507_13548.min_hammingMinDist_euclideanDual_le_two_of_isPrimitiveRootMod`).
   * *Irreducible divisor degree bound under $q^s \equiv 1 \pmod{k}$ (`main.tex` lines 713–719)*:
     for $1 \le s$ and $\lvert F \rvert^s \equiv 1 \pmod{k}$, every irreducible divisor
     $r \mid X^k - 1$ in $F[X]$ satisfies $\deg r \le s$
     (`Papers.arxiv_2507_13548.natDegree_le_of_irreducible_dvd_X_pow_sub_one_of_modEq`,
     `Papers.arxiv_2507_13548.natDegree_le_of_irreducible_dvd_X_pow_sub_one_of_card_eq`), paired
     with a compiling
     disproof of the unrepaired $s = 0$ claim
     (`Papers.arxiv_2507_13548.counterexample_prop_five_five_at_s_zero`,
     `not_forall_natDegree_le_of_irreducible_dvd_X_pow_sub_one_unrepaired`).
4. **Asymptotic cyclic code conjectures (`\label{conj:cyclic}`, and
   Section 1 Conjecture, `main.tex` lines 88–90 and 730–746)**:
   importing `Coding.NoAsymptoticallyGoodCyclicCodesConjectureFor` and
   `Coding.NoAsymptoticallyGoodCyclicCodesConjecture` from
   `PaperLib.InformationTheory.Coding.CyclicGenerator`, we formulate the paper's intermediate
   conjecture (`Papers.arxiv_2507_13548.HasConstantRelDistAndDualCyclicCodes`,
   `Papers.arxiv_2507_13548.NoConstantRelDistAndDualCyclicCodesConjectureFor`,
   `Papers.arxiv_2507_13548.NoConstantRelDistAndDualCyclicCodesConjecture`) and prove both the
   conditional
   $\min\{\Delta(C_i), \Delta(C_i^\perp)\} = o(n_i)$ theorem
   (`Papers.arxiv_2507_13548.cyclic_min_dist_dual_isLittleO_of_conjecture`,
   `Papers.arxiv_2507_13548.cyclic_min_dist_dual_isLittleO_id_of_conjecture`) and the conditional
   implication to the
   Section 1 conjecture
   (`noConstantRelDistAndDualCyclicCodes_of_noAsymptoticallyGoodCyclicCodes`
   and
   `Papers.arxiv_2507_13548.noConstantRelDistAndDualCyclic_of_noAsymptoticallyGoodCyclic`).

## Main declarations

* `Papers.arxiv_2507_13548.explicitSidonWozencraftCode`,
  `Papers.arxiv_2507_13548.explicitSidonWozencraftCode_def`,
  `Papers.arxiv_2507_13548.isWozencraftCode_explicitSidonWozencraftCode`,
  `Papers.arxiv_2507_13548.finrank_explicitSidonWozencraftCode`,
  `Papers.arxiv_2507_13548.nontrivial_explicitSidonWozencraftCode`,
  `Papers.arxiv_2507_13548.mem_explicitSidonWozencraftCode_iff_modByMonic`,
  `Papers.arxiv_2507_13548.mem_explicitSidonWozencraftCode_iff_eq_weldonProjectWord`.
* `Papers.arxiv_2507_13548.explicitSidonWozencraftDecodeWithList`,
  `Papers.arxiv_2507_13548.explicitSidonWozencraftDecodeWithList_def`,
  `Papers.arxiv_2507_13548.explicitSidonWozencraftDecode`,
  `Papers.arxiv_2507_13548.explicitSidonWozencraftDecode_def`,
  `Papers.arxiv_2507_13548.le_hammingMinDist_explicitSidonWozencraftCode`,
  `Papers.arxiv_2507_13548.isBoundedDistDecoder_explicitSidonWozencraftDecode`,
  `Papers.arxiv_2507_13548.isBoundedDistDecoder_explicitSidonWozencraftDecodeWithList`,
  `explicitSidonWozencraftDecodeWithList_eq_explicitSidonWozencraftDecode`,
  `Papers.arxiv_2507_13548.explicitSidonWozencraftCode_params`,
  `Papers.arxiv_2507_13548.sidon_wozencraft_family`,
  `Papers.arxiv_2507_13548.exists_sidon_wozencraft_family_of_isPrimePow`.
* `Papers.arxiv_2507_13548.artin_implies_sidon_wozencraft_family_of_odd_prime_pow`,
  `Papers.arxiv_2507_13548.artin_implies_sidon_wozencraft_family_of_card_prime`,
  `Papers.arxiv_2507_13548.artin_implies_sidon_wozencraft_family_of_prime`,
  `Papers.arxiv_2507_13548.explicitSidonWozencraftCode_witness_zmod_two_twentyNine`.
* `Papers.arxiv_2507_13548.not_isPrimitiveRootMod_pow_sub_one`,
  `Papers.arxiv_2507_13548.not_isPrimitiveRootMod_pow_sub_one_of_three_le_exp`,
  `Papers.arxiv_2507_13548.not_isPrimitiveRootMod_pow_sub_one_of_three_le_base`,
  `Papers.arxiv_2507_13548.isPrimitiveRootMod_two_two_pow_two_sub_one`,
  `Papers.arxiv_2507_13548.min_hammingMinDist_euclideanDual_le_two_of_isPrimitiveRootMod`,
  `Papers.arxiv_2507_13548.natDegree_le_of_irreducible_dvd_X_pow_sub_one_of_modEq`,
  `Papers.arxiv_2507_13548.natDegree_le_of_irreducible_dvd_X_pow_sub_one_of_card_eq`,
  `Papers.arxiv_2507_13548.counterexample_prop_five_five_at_s_zero`,
  `not_forall_natDegree_le_of_irreducible_dvd_X_pow_sub_one_unrepaired`.
* `Papers.arxiv_2507_13548.HasConstantRelDistAndDualCyclicCodes`,
  `Papers.arxiv_2507_13548.hasConstantRelDistAndDualCyclicCodes_def`,
  `Papers.arxiv_2507_13548.hasConstantRelDistAndDualCyclicCodes_iff`,
  `Papers.arxiv_2507_13548.hasConstantRelDistAndDualCyclicCodes_iff_exists_infinite_set`,
  `Papers.arxiv_2507_13548.NoConstantRelDistAndDualCyclicCodesConjectureFor`,
  `Papers.arxiv_2507_13548.NoConstantRelDistAndDualCyclicCodesConjecture`,
  `Papers.arxiv_2507_13548.NoAsymptoticallyGoodCyclicCodesConjecture.for_finiteField`,
  `Papers.arxiv_2507_13548.cyclic_min_dist_dual_isLittleO_of_conjecture`,
  `Papers.arxiv_2507_13548.cyclic_min_dist_dual_isLittleO_id_of_conjecture`,
  `Papers.arxiv_2507_13548.cyclic_min_dist_dual_isLittleO_of_global_conjecture`,
  `Papers.arxiv_2507_13548.cyclic_min_dist_dual_isLittleO_id_of_global_conjecture`,
  `noConstantRelDistAndDualCyclicCodes_of_noAsymptoticallyGoodCyclicCodes`,
  `Papers.arxiv_2507_13548.noConstantRelDistAndDualCyclic_of_noAsymptoticallyGoodCyclic`.

## Source correspondence

* `main.tex`:
  * Introduction open conjecture (lines 88–90):
    `Papers.arxiv_2507_13548.HasConstantRelDistAndDualCyclicCodes`,
    `Papers.arxiv_2507_13548.NoConstantRelDistAndDualCyclicCodesConjectureFor`,
    `Papers.arxiv_2507_13548.NoConstantRelDistAndDualCyclicCodesConjecture`,
    `Papers.arxiv_2507_13548.hasConstantRelDistAndDualCyclicCodes_iff_exists_infinite_set`.
  * `\label{subsec:sidon_to_wozen}` (lines 659–677):
    * Unlabelled corollary on Sidon–Wozencraft codes (lines 665–668):
      `Papers.arxiv_2507_13548.explicitSidonWozencraftCode`,
      `Papers.arxiv_2507_13548.explicitSidonWozencraftDecodeWithList`,
      `Papers.arxiv_2507_13548.explicitSidonWozencraftDecode`,
      `Papers.arxiv_2507_13548.explicitSidonWozencraftCode_params`,
      `Papers.arxiv_2507_13548.sidon_wozencraft_family`,
      `Papers.arxiv_2507_13548.exists_sidon_wozencraft_family_of_isPrimePow`.
    * Artin's conjecture on primitive roots and conditional instantiation (lines 670–676):
      `Int.ArtinPrimitiveRootDensityConjecture` (imported from
      `PaperLib.NumberTheory.Cyclotomic.ArtinPrimitiveRoot`),
      `Papers.arxiv_2507_13548.artin_implies_sidon_wozencraft_family_of_odd_prime_pow`,
      `Papers.arxiv_2507_13548.artin_implies_sidon_wozencraft_family_of_card_prime`,
      `Papers.arxiv_2507_13548.artin_implies_sidon_wozencraft_family_of_prime`.
  * `\label{subsec:cyc_to_circ_limit}` (lines 680–747):
    * Fourier block-length $k = q^s - 1$ obstruction (line 685):
      `Papers.arxiv_2507_13548.not_isPrimitiveRootMod_pow_sub_one`,
      `Papers.arxiv_2507_13548.not_isPrimitiveRootMod_pow_sub_one_of_three_le_exp`,
      `Papers.arxiv_2507_13548.not_isPrimitiveRootMod_pow_sub_one_of_three_le_base`,
      `Papers.arxiv_2507_13548.isPrimitiveRootMod_two_two_pow_two_sub_one`.
    * First unlabelled proposition (lines 689–701):
      `Papers.arxiv_2507_13548.min_hammingMinDist_euclideanDual_le_two_of_isPrimitiveRootMod`.
    * Second unlabelled proposition (lines 713–719):
      `Papers.arxiv_2507_13548.natDegree_le_of_irreducible_dvd_X_pow_sub_one_of_modEq`,
      `Papers.arxiv_2507_13548.natDegree_le_of_irreducible_dvd_X_pow_sub_one_of_card_eq`,
      `Papers.arxiv_2507_13548.counterexample_prop_five_five_at_s_zero`,
      `not_forall_natDegree_le_of_irreducible_dvd_X_pow_sub_one_unrepaired`.
    * `\label{conj:cyclic}` (lines 731–733): `Coding.NoAsymptoticallyGoodCyclicCodesConjectureFor`,
      `Coding.NoAsymptoticallyGoodCyclicCodesConjecture`.
    * `\label{prop:cyclic_conj}` (lines 737–746):
      `Papers.arxiv_2507_13548.cyclic_min_dist_dual_isLittleO_of_conjecture`,
      `Papers.arxiv_2507_13548.cyclic_min_dist_dual_isLittleO_id_of_conjecture`,
      `Papers.arxiv_2507_13548.cyclic_min_dist_dual_isLittleO_of_global_conjecture`,
      `Papers.arxiv_2507_13548.cyclic_min_dist_dual_isLittleO_id_of_global_conjecture`,
      `noConstantRelDistAndDualCyclicCodes_of_noAsymptoticallyGoodCyclicCodes`,
      `Papers.arxiv_2507_13548.noConstantRelDistAndDualCyclic_of_noAsymptoticallyGoodCyclic`.

## Formalization Notes

In the second unlabelled proposition of Section 5.3 (`main.tex`,
lines 713–715) — *"Let $q$ be a prime power, and let $k, s$ be integers so that
$q^s \equiv 1 \pmod{k}$. Then if $r(x)$ is an irreducible polynomial over $\mathbb{F}_q$ which
divides $x^k - 1$, then $\deg(r(x)) \le s$"* — the statement omits the positivity hypothesis
$s \ge 1$ (which the paper's proof on lines 717–718 implicitly uses when writing $x^k - 1 \mid
x^{q^s - 1} - 1$ and passing to $\mathbb{F}_{q^s}^\times$). At $s = 0$, $q^0 = 1 \equiv 1 \pmod{k}$
holds for every $k \ge 1$; in particular, at $q = 2$, $k = 3$, $s = 0$, the polynomial
$r(X) = X^2 + X + 1 \in \mathbb{F}_2[X]$ is irreducible over $\mathbb{F}_2$ and divides $X^3 - 1$,
yet $\deg(r) = 2 \nleq 0$. Following the source-errata verification
(`README.md#formalization-notes`), we prove both the compiling disproof of the unrepaired
$s = 0$ claim (`Papers.arxiv_2507_13548.counterexample_prop_five_five_at_s_zero`,
`not_forall_natDegree_le_of_irreducible_dvd_X_pow_sub_one_unrepaired`) and
the sharp
repaired theorem under `1 ≤ s`
(`Papers.arxiv_2507_13548.natDegree_le_of_irreducible_dvd_X_pow_sub_one_of_modEq`,
`Papers.arxiv_2507_13548.natDegree_le_of_irreducible_dvd_X_pow_sub_one_of_card_eq`).
-/

@[expose] public section

open Finset Filter Matrix Polynomial Submodule TauCeti Coding
open scoped Asymptotics BigOperators

namespace Papers.arxiv_2507_13548

/-! ### 1. Explicit Sidon–Wozencraft Construction and Square-Root Decoding -/

section ExplicitSidonWozencraft

/-- The **explicit Sidon–Wozencraft code** in `Fin (2 * (k - 1)) → F` obtained by applying
`wozencraftCodeOfDoubleCirculant` to the computable Bose–Chowla Sidon indicator vector
`sidonIndicatorVec F k (Finset.explicitBoseChowlaSidon k)` when `k` is prime and `Fintype.card F`
is a primitive root modulo `k`. -/
noncomputable def explicitSidonWozencraftCode {k : ℕ} {F : Type*} [Field F] [Fintype F]
    (hk : k.Prime) (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k) :
    LinearCode F (Fin (2 * (k - 1))) :=
  wozencraftCodeOfDoubleCirculant hk hprim
    (sidonIndicatorVec F k (Finset.explicitBoseChowlaSidon k))

/-- Defining equation for `explicitSidonWozencraftCode`. -/
theorem explicitSidonWozencraftCode_def {k : ℕ} {F : Type*} [Field F] [Fintype F]
    (hk : k.Prime) (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k) :
    explicitSidonWozencraftCode hk hprim =
      wozencraftCodeOfDoubleCirculant hk hprim
        (sidonIndicatorVec F k (Finset.explicitBoseChowlaSidon k)) := rfl

/-- `explicitSidonWozencraftCode hk hprim` is a Wozencraft code. -/
theorem isWozencraftCode_explicitSidonWozencraftCode {k : ℕ} {F : Type*} [Field F] [Fintype F]
    (hk : k.Prime) (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k) :
    IsWozencraftCode (explicitSidonWozencraftCode hk hprim) :=
  isWozencraftCode_wozencraftCodeOfDoubleCirculant hk hprim _

/-- `explicitSidonWozencraftCode hk hprim` has $F$-dimension `k - 1`. -/
@[simp] theorem finrank_explicitSidonWozencraftCode {k : ℕ} {F : Type*} [Field F] [Fintype F]
    (hk : k.Prime) (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k) :
    Module.finrank F (explicitSidonWozencraftCode hk hprim) = k - 1 := by
  rw [explicitSidonWozencraftCode_def, finrank_wozencraftCodeOfDoubleCirculant]

/-- `explicitSidonWozencraftCode hk hprim` contains at least two distinct codewords. -/
theorem nontrivial_explicitSidonWozencraftCode {k : ℕ} {F : Type*} [Field F] [Fintype F]
    (hk : k.Prime) (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k) :
    (explicitSidonWozencraftCode hk hprim : Set (Fin (2 * (k - 1)) → F)).Nontrivial :=
  nontrivial_weldonCodeOfTCirculant (by decide) hk hprim _

/-- Polynomial-remainder membership characterization for `explicitSidonWozencraftCode hk hprim`. -/
theorem mem_explicitSidonWozencraftCode_iff_modByMonic {k : ℕ} {F : Type*} [Field F] [Fintype F]
    (hk : k.Prime) (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k)
    {c : Fin (2 * (k - 1)) → F} :
    c ∈ explicitSidonWozencraftCode hk hprim ↔
      sndBlock c =
        polyToCodeword (k - 1)
          ((codewordToPoly (sidonIndicatorVec F k (Finset.explicitBoseChowlaSidon k)) *
              codewordToPoly (fstBlock c)) %ₘ primeCyclotomicPoly F k) := by
  rw [explicitSidonWozencraftCode_def, mem_wozencraftCodeOfDoubleCirculant_iff_modByMonic]

/-- Computable matrix-and-projection membership characterization for
`explicitSidonWozencraftCode hk hprim`. -/
theorem mem_explicitSidonWozencraftCode_iff_eq_weldonProjectWord {k : ℕ} {F : Type*} [Field F]
    [Fintype F] (hk : k.Prime) (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k)
    {c : Fin (2 * (k - 1)) → F} :
    c ∈ explicitSidonWozencraftCode hk hprim ↔
      c = weldonProjectWord hk.one_le
        (tCirculantGenMatrix (t := 2)
          (fun _ ↦ sidonIndicatorVec F k (Finset.explicitBoseChowlaSidon k)) *ᵥ
          snocZero (blockSlice c ⟨0, by decide⟩)) := by
  rw [explicitSidonWozencraftCode_def, wozencraftCodeOfDoubleCirculant_def,
    mem_weldonCodeOfTCirculant_iff_eq_weldonProjectWord (by decide) hk hprim]

/-- Computable list-driven lift-decode-project decoder for `explicitSidonWozencraftCode`, searching
candidate shifts `betas : List (Fin 1 → F)` at rational radius `explicitSidonDistBound k / 2 : ℚ`
using the computable design-matrix majority decoder `explicitSidonDoubleCirculantDecode k`. -/
def explicitSidonWozencraftDecodeWithList {k : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (hk : 1 ≤ k) (betas : List (Fin 1 → F)) :
    (Fin (2 * (k - 1)) → F) → Option (Fin (2 * (k - 1)) → F) :=
  weldonDecodeWithList (t := 2) (by decide) hk
    (fun _ ↦ sidonIndicatorVec F k (Finset.explicitBoseChowlaSidon k))
    (explicitSidonDistBound k / 2 : ℚ) betas (explicitSidonDoubleCirculantDecode k)

/-- Defining equation for `explicitSidonWozencraftDecodeWithList`. -/
theorem explicitSidonWozencraftDecodeWithList_def {k : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (hk : 1 ≤ k) (betas : List (Fin 1 → F)) :
    explicitSidonWozencraftDecodeWithList hk betas =
      weldonDecodeWithList (t := 2) (by decide) hk
        (fun _ ↦ sidonIndicatorVec F k (Finset.explicitBoseChowlaSidon k))
        (explicitSidonDistBound k / 2 : ℚ) betas (explicitSidonDoubleCirculantDecode k) := rfl

@[simp]
theorem explicitSidonWozencraftDecodeWithList_nil {k : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (hk : 1 ≤ k) (w : Fin (2 * (k - 1)) → F) :
    explicitSidonWozencraftDecodeWithList hk ([] : List (Fin 1 → F)) w = none := by
  rw [explicitSidonWozencraftDecodeWithList_def, weldonDecodeWithList_def, List.findSome?_nil]

/-- Finite-field decoder for `explicitSidonWozencraftCode` over an arbitrary finite field `F` up to
strict radius `(explicitSidonDistBound k : ℝ) / 2`, instantiating `wozencraftDecode` with
`explicitSidonDoubleCirculantDecode k`. -/
noncomputable def explicitSidonWozencraftDecode {k : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hk : 1 ≤ k) :
    (Fin (2 * (k - 1)) → F) → Option (Fin (2 * (k - 1)) → F) :=
  wozencraftDecode hk (sidonIndicatorVec F k (Finset.explicitBoseChowlaSidon k))
    ((explicitSidonDistBound k : ℝ) / 2) (explicitSidonDoubleCirculantDecode k)

/-- Defining equation for `explicitSidonWozencraftDecode`. -/
theorem explicitSidonWozencraftDecode_def {k : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hk : 1 ≤ k) :
    explicitSidonWozencraftDecode (F := F) hk =
      wozencraftDecode hk (sidonIndicatorVec F k (Finset.explicitBoseChowlaSidon k))
        ((explicitSidonDistBound k : ℝ) / 2) (explicitSidonDoubleCirculantDecode k) := rfl

private lemma sidonDoubleCirculant_balanced_and_decode {k : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hk : 1 ≤ k) :
    let a := sidonIndicatorVec F k (Finset.explicitBoseChowlaSidon k)
    IsBlockBalancedCode 2 (explicitSidonDistBound k : ℝ)
        (doubleCirculantCode a : Set (Fin (2 * k) → F)) ∧
      IsBoundedDistDecoder (doubleCirculantCode a : Set (Fin (2 * k) → F))
        ((explicitSidonDistBound k : ℝ) / 2) (explicitSidonDoubleCirculantDecode k) := by
  obtain ⟨-, -, -, hdec, hbal⟩ := explicitSidonDoubleCirculantCode_params (F := F) hk
  rw [explicitSidonDoubleCirculantCode_def, sidonDoubleCirculantCode_def] at hdec hbal
  exact ⟨hbal, hdec⟩

/-- Minimum Hamming distance lower bound `explicitSidonDistBound k` for
`explicitSidonWozencraftCode hk hprim`. -/
theorem le_hammingMinDist_explicitSidonWozencraftCode {k : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hk : k.Prime) (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k) :
    (explicitSidonDistBound k : ℝ) ≤
      ((explicitSidonWozencraftCode hk hprim :
        Set (Fin (2 * (k - 1)) → F)).hammingMinDist : ℝ) := by
  rw [explicitSidonWozencraftCode_def]
  exact le_hammingMinDist_wozencraftCodeOfDoubleCirculant hk hprim
    (sidonDoubleCirculant_balanced_and_decode (F := F) hk.one_le).1

/-- `explicitSidonWozencraftDecode` is a bounded-distance decoder of strict radius
`(explicitSidonDistBound k : ℝ) / 2` for `explicitSidonWozencraftCode hk hprim`. -/
theorem isBoundedDistDecoder_explicitSidonWozencraftDecode {k : ℕ} {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] (hk : k.Prime)
    (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k) (hk1 : 1 ≤ k := hk.one_le) :
    IsBoundedDistDecoder
      (explicitSidonWozencraftCode hk hprim : Set (Fin (2 * (k - 1)) → F))
      ((explicitSidonDistBound k : ℝ) / 2)
      (explicitSidonWozencraftDecode hk1) := by
  obtain ⟨hbal, hdec⟩ := sidonDoubleCirculant_balanced_and_decode (F := F) hk.one_le
  rw [explicitSidonWozencraftCode_def, explicitSidonWozencraftDecode_def]
  exact isBoundedDistDecoder_wozencraftDecode hk hprim hbal hdec

/-- Whenever `betas` enumerates every `Fin 1 → F`, computable
`explicitSidonWozencraftDecodeWithList` is a bounded-distance decoder of strict radius
`(explicitSidonDistBound k : ℝ) / 2` for `explicitSidonWozencraftCode hk hprim`. -/
theorem isBoundedDistDecoder_explicitSidonWozencraftDecodeWithList {k : ℕ} {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] (hk : k.Prime)
    (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k)
    {betas : List (Fin 1 → F)} (hbetas : ∀ β : Fin 1 → F, β ∈ betas)
    (hk1 : 1 ≤ k := hk.one_le) :
    IsBoundedDistDecoder
      (explicitSidonWozencraftCode hk hprim : Set (Fin (2 * (k - 1)) → F))
      ((explicitSidonDistBound k : ℝ) / 2)
      (explicitSidonWozencraftDecodeWithList hk1 betas) := by
  obtain ⟨hbal, hdec⟩ := sidonDoubleCirculant_balanced_and_decode (F := F) hk.one_le
  rw [doubleCirculantCode_eq_tCirculantCode] at hbal hdec
  have hr_eq : (((explicitSidonDistBound k / 2 : ℚ) : ℝ)) =
      (explicitSidonDistBound k : ℝ) / 2 := by push_cast; rfl
  rw [explicitSidonWozencraftCode_def, wozencraftCodeOfDoubleCirculant_def,
    explicitSidonWozencraftDecodeWithList_def, ← hr_eq]
  rw [← hr_eq] at hdec
  exact isBoundedDistDecoder_weldonDecodeWithList_rat (by decide) hk hprim hbal
    (by rw [hr_eq]) hbetas hdec

/-- Whenever `betas` enumerates every `Fin 1 → F`, computable
`explicitSidonWozencraftDecodeWithList` agrees identically with `explicitSidonWozencraftDecode`. -/
theorem explicitSidonWozencraftDecodeWithList_eq_explicitSidonWozencraftDecode {k : ℕ}
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hk : k.Prime)
    (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k)
    {betas : List (Fin 1 → F)} (hbetas : ∀ β : Fin 1 → F, β ∈ betas)
    (hk1 : 1 ≤ k := hk.one_le) :
    explicitSidonWozencraftDecodeWithList hk1 betas = explicitSidonWozencraftDecode hk1 :=
  (isBoundedDistDecoder_explicitSidonWozencraftDecodeWithList hk hprim hbetas hk1).unique
    (isBoundedDistDecoder_explicitSidonWozencraftDecode hk hprim hk1)

/-- **Pointwise parameters and square-root decoding of explicit Sidon–Wozencraft codes**: for every
finite field `F` and every prime `k` such that `Fintype.card F` is a primitive root modulo `k`:
1. `explicitSidonWozencraftCode hk hprim` is a Wozencraft code of dimension `k - 1`;
2. `Real.sqrt k / 4 ≤ (explicitSidonDistBound k : ℝ)`;
3. `(explicitSidonDistBound k : ℝ) ≤ (explicitSidonWozencraftCode hk hprim).hammingMinDist`;
4. `explicitSidonWozencraftDecode hk.pos` is a bounded-distance decoder of strict radius
   `(explicitSidonDistBound k : ℝ) / 2`, agreeing identically with computable
   `explicitSidonWozencraftDecodeWithList hk.pos betas` whenever `∀ β, β ∈ betas`, and making at
   most `Fintype.card F` lifted-word queries per input word. -/
theorem explicitSidonWozencraftCode_params {k : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hk : k.Prime) (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k) :
    IsWozencraftCode (explicitSidonWozencraftCode hk hprim) ∧
      Real.sqrt k / 4 ≤ (explicitSidonDistBound k : ℝ) ∧
      (explicitSidonDistBound k : ℝ) ≤
        ((explicitSidonWozencraftCode hk hprim :
          Set (Fin (2 * (k - 1)) → F)).hammingMinDist : ℝ) ∧
      IsBoundedDistDecoder (explicitSidonWozencraftCode hk hprim : Set (Fin (2 * (k - 1)) → F))
        ((explicitSidonDistBound k : ℝ) / 2) (explicitSidonWozencraftDecode hk.pos) ∧
      (∀ {betas : List (Fin 1 → F)}, (∀ β : Fin 1 → F, β ∈ betas) →
        explicitSidonWozencraftDecodeWithList hk.pos betas =
          explicitSidonWozencraftDecode hk.pos ∧
        IsBoundedDistDecoder (explicitSidonWozencraftCode hk hprim : Set (Fin (2 * (k - 1)) → F))
          ((explicitSidonDistBound k : ℝ) / 2)
          (explicitSidonWozencraftDecodeWithList hk.pos betas)) ∧
      (∀ w : Fin (2 * (k - 1)) → F, #(weldonQueryFinset (t := 2) w) ≤ Fintype.card F ∧
        ∀ dec₁ dec₂, (∀ w' ∈ weldonQueryFinset (t := 2) w, dec₁ w' = dec₂ w') →
          wozencraftDecode hk.pos (sidonIndicatorVec F k (Finset.explicitBoseChowlaSidon k))
            ((explicitSidonDistBound k : ℝ) / 2) dec₁ w =
          wozencraftDecode hk.pos (sidonIndicatorVec F k (Finset.explicitBoseChowlaSidon k))
            ((explicitSidonDistBound k : ℝ) / 2) dec₂ w) :=
  ⟨isWozencraftCode_explicitSidonWozencraftCode hk hprim,
    sqrt_div_four_le_explicitSidonDistBound k,
    le_hammingMinDist_explicitSidonWozencraftCode hk hprim,
    isBoundedDistDecoder_explicitSidonWozencraftDecode hk hprim hk.pos,
    fun hbetas ↦ ⟨explicitSidonWozencraftDecodeWithList_eq_explicitSidonWozencraftDecode hk hprim
        hbetas hk.pos,
      isBoundedDistDecoder_explicitSidonWozencraftDecodeWithList hk hprim hbetas hk.pos⟩,
    fun w ↦ ⟨by simpa using card_weldonQueryFinset_le (t := 2) w, fun dec₁ dec₂ h_eq ↦ by
      rw [wozencraftDecode_def, wozencraftDecode_def]
      exact weldonDecode_congr_on_queries (by decide) hk.pos _ _ h_eq⟩⟩

/-- **Infinite-family Sidon–Wozencraft theorem**: over any finite field `F`, given an infinite set
`I ⊆ ℕ` of primes modulo each of which `Fintype.card F` is a primitive root, there exist an
explicit distance lower-bound function `d : ℕ → ℝ` with `√k = O(d k)` (`d k ≥ √k / 4`) and an
explicit family of codes `W k ≤ Fin (2 * (k - 1)) → F` and decoders `dec k` realizing infinitely
many block lengths `2 * (k - 1)` (`k ∈ I`) such that for every `k ∈ I`, `W k` is a Wozencraft code
of dimension `k - 1` and minimum distance at least `d k = Ω(√k)`, bounded-distance decoded up to
`d k / 2` by `dec k`. -/
theorem sidon_wozencraft_family {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {I : Set ℕ} (hI_inf : I.Infinite)
    (hI : ∀ k ∈ I, k.Prime ∧ Nat.IsPrimitiveRootMod (Fintype.card F) k) :
    ((fun k ↦ 2 * (k - 1)) '' I).Infinite ∧
      ∃ (d : ℕ → ℝ) (W : ∀ k : ℕ, LinearCode F (Fin (2 * (k - 1))))
        (dec : ∀ k : ℕ, (Fin (2 * (k - 1)) → F) → Option (Fin (2 * (k - 1)) → F)),
        (fun k : ℕ ↦ Real.sqrt k) =O[Filter.atTop] d ∧
        (∀ k : ℕ, Real.sqrt k / 4 ≤ d k) ∧
        (fun k : ℕ ↦ Real.sqrt k) =O[Filter.atTop ⊓ Filter.principal I]
          (fun k : ℕ ↦ ((W k : Set (Fin (2 * (k - 1)) → F)).hammingMinDist : ℝ)) ∧
        ∀ k ∈ I,
          IsWozencraftCode (W k) ∧
          Module.finrank F (W k) = k - 1 ∧
          d k ≤ ((W k : Set (Fin (2 * (k - 1)) → F)).hammingMinDist : ℝ) ∧
          IsBoundedDistDecoder (W k : Set (Fin (2 * (k - 1)) → F)) (d k / 2) (dec k) := by
  classical
  have hlen_inf : ((fun k ↦ 2 * (k - 1)) '' I).Infinite := by
    refine hI_inf.image fun k₁ hk₁ k₂ hk₂ heq ↦ ?_
    have hk₁_pos := (hI k₁ hk₁).1.one_le
    have hk₂_pos := (hI k₂ hk₂).1.one_le
    omega
  let d : ℕ → ℝ := fun k ↦ (explicitSidonDistBound k : ℝ)
  let W : ∀ k : ℕ, LinearCode F (Fin (2 * (k - 1))) := fun k ↦
    if hk : k ∈ I then explicitSidonWozencraftCode (hI k hk).1 (hI k hk).2 else ⊥
  let dec : ∀ k : ℕ, (Fin (2 * (k - 1)) → F) → Option (Fin (2 * (k - 1)) → F) := fun k ↦
    if hk : k ∈ I then explicitSidonWozencraftDecode (hI k hk).1.pos else fun _ ↦ none
  have hW_params : ∀ k ∈ I,
      IsWozencraftCode (W k) ∧
        Module.finrank F (W k) = k - 1 ∧
        d k ≤ ((W k : Set (Fin (2 * (k - 1)) → F)).hammingMinDist : ℝ) ∧
        IsBoundedDistDecoder (W k : Set (Fin (2 * (k - 1)) → F)) (d k / 2) (dec k) := by
    intro k hk
    have hWk : W k = explicitSidonWozencraftCode (hI k hk).1 (hI k hk).2 := by simp [W, hk]
    have hdeck : dec k = explicitSidonWozencraftDecode (hI k hk).1.pos := by simp [dec, hk]
    rw [hWk, hdeck]
    obtain ⟨hW, -, hdist, hdec, -, -⟩ :=
      explicitSidonWozencraftCode_params (F := F) (hI k hk).1 (hI k hk).2
    exact ⟨hW, finrank_explicitSidonWozencraftCode (hI k hk).1 (hI k hk).2, hdist, hdec⟩
  have hbigO_W : (fun k : ℕ ↦ Real.sqrt k) =O[Filter.atTop ⊓ Filter.principal I]
      (fun k : ℕ ↦ ((W k : Set (Fin (2 * (k - 1)) → F)).hammingMinDist : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 4 ?_
    refine Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun k hk ↦ ?_)
    have hsqrt := sqrt_div_four_le_explicitSidonDistBound k
    have hdist := (hW_params k hk).2.2.1
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg k), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    dsimp only [d] at hdist
    linarith
  exact ⟨hlen_inf, d, W, dec, sqrt_isBigO_explicitSidonDistBound,
    sqrt_div_four_le_explicitSidonDistBound, hbigO_W, hW_params⟩

/-- Prime-power cardinality formulation of `sidon_wozencraft_family`: for any prime power `q` and
any infinite set `I ⊆ ℕ` of primes modulo each of which `q` is a primitive root, there exists a
finite field `F` of cardinality `q` supporting an explicit infinite family of Wozencraft codes
`W k ≤ Fin (2 * (k - 1)) → F` (`k ∈ I`) of distance `≥ d k = Ω(√k)` with bounded-distance decoders
from `d k / 2` errors. -/
theorem exists_sidon_wozencraft_family_of_isPrimePow {q : ℕ} (hq : IsPrimePow q)
    {I : Set ℕ} (hI_inf : I.Infinite)
    (hI : ∀ k ∈ I, k.Prime ∧ Nat.IsPrimitiveRootMod q k) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F),
      Fintype.card F = q ∧
      ((fun k ↦ 2 * (k - 1)) '' I).Infinite ∧
      ∃ (d : ℕ → ℝ) (W : ∀ k : ℕ, LinearCode F (Fin (2 * (k - 1))))
        (dec : ∀ k : ℕ, (Fin (2 * (k - 1)) → F) → Option (Fin (2 * (k - 1)) → F)),
        (fun k : ℕ ↦ Real.sqrt k) =O[Filter.atTop] d ∧
        (∀ k : ℕ, Real.sqrt k / 4 ≤ d k) ∧
        ∀ k ∈ I,
          IsWozencraftCode (W k) ∧
          Module.finrank F (W k) = k - 1 ∧
          d k ≤ ((W k : Set (Fin (2 * (k - 1)) → F)).hammingMinDist : ℝ) ∧
          IsBoundedDistDecoder (W k : Set (Fin (2 * (k - 1)) → F)) (d k / 2) (dec k) := by
  classical
  obtain ⟨p, n, hp, hn, rfl⟩ := hq
  have : Fact p.Prime := ⟨hp.nat_prime⟩
  let F := GaloisField p n
  let : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = p ^ n :=
    Fintype.card_eq_nat_card.trans (GaloisField.card p n hn.ne')
  have hIF : ∀ k ∈ I, k.Prime ∧ Nat.IsPrimitiveRootMod (Fintype.card F) k :=
    fun k hk ↦ by rw [hcard]; exact hI k hk
  obtain ⟨hlen_inf, d, W, dec, hbigO, hlb, -, hW⟩ := sidon_wozencraft_family hI_inf hIF
  exact ⟨F, inferInstance, inferInstance, inferInstance, hcard, hlen_inf, d, W, dec, hbigO, hlb,
    hW⟩

end ExplicitSidonWozencraft

/-! ### 2. Conditional Instantiation under Artin's Conjecture and Intended-Domain Witness -/

section ArtinInstantiationAndWitness

/-- **Conditional Sidon–Wozencraft family over odd-exponent prime-power fields under Artin's
conjecture**: assuming `Int.ArtinPrimitiveRootDensityConjecture`, for any finite field `F` of
cardinality `p ^ (2 * j + 1)` (`p` prime), the set of primes `k` modulo which `Fintype.card F` is a
primitive root is infinite and has positive relative prime density, yielding an infinite explicit
Sidon–Wozencraft code family over `F` with `Ω(√k)` distance and `(d k / 2)`-bounded-distance
decoding. -/
theorem artin_implies_sidon_wozencraft_family_of_odd_prime_pow
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p : ℕ} (hp : p.Prime) (j : ℕ)
    (hcard : Fintype.card F = p ^ (2 * j + 1)) (hArtin : Int.ArtinPrimitiveRootDensityConjecture) :
    let I : Set ℕ := {k : ℕ | k.Prime ∧ Nat.IsPrimitiveRootMod (Fintype.card F) k}
    I.Infinite ∧ Nat.HasPosPrimeDensity {k : ℕ | Nat.IsPrimitiveRootMod (Fintype.card F) k} ∧
      ((fun k ↦ 2 * (k - 1)) '' I).Infinite ∧
      ∃ (d : ℕ → ℝ) (W : ∀ k : ℕ, LinearCode F (Fin (2 * (k - 1))))
        (dec : ∀ k : ℕ, (Fin (2 * (k - 1)) → F) → Option (Fin (2 * (k - 1)) → F)),
        (fun k : ℕ ↦ Real.sqrt k) =O[Filter.atTop] d ∧ (∀ k : ℕ, Real.sqrt k / 4 ≤ d k) ∧
        ∀ k ∈ I, IsWozencraftCode (W k) ∧ Module.finrank F (W k) = k - 1 ∧
          d k ≤ ((W k : Set (Fin (2 * (k - 1)) → F)).hammingMinDist : ℝ) ∧
          IsBoundedDistDecoder (W k : Set (Fin (2 * (k - 1)) → F)) (d k / 2) (dec k) := by
  intro I
  have hFor : Int.ArtinPrimitiveRootDensityConjectureFor ((Fintype.card F : ℕ) : ℤ) := by
    rw [hcard]; exact hArtin.for_prime_pow_odd hp j
  obtain ⟨hlen_inf, d, W, dec, hbigO, hlb, -, hW⟩ :=
    sidon_wozencraft_family (F := F) hFor.infinite (fun _ hk ↦ hk)
  exact ⟨hFor.infinite, hFor.hasPosPrimeDensity, hlen_inf, d, W, dec, hbigO, hlb, hW⟩

/-- **Conditional Sidon–Wozencraft family over prime-cardinality fields under Artin's conjecture**:
specialization of `artin_implies_sidon_wozencraft_family_of_odd_prime_pow` when
`Fintype.card F = q` for a prime `q`. -/
theorem artin_implies_sidon_wozencraft_family_of_card_prime
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {q : ℕ} (hq : q.Prime)
    (hcard : Fintype.card F = q) (hArtin : Int.ArtinPrimitiveRootDensityConjecture) :
    let I : Set ℕ := {k : ℕ | k.Prime ∧ Nat.IsPrimitiveRootMod (Fintype.card F) k}
    I.Infinite ∧ Nat.HasPosPrimeDensity {k : ℕ | Nat.IsPrimitiveRootMod (Fintype.card F) k} ∧
      ((fun k ↦ 2 * (k - 1)) '' I).Infinite ∧
      ∃ (d : ℕ → ℝ) (W : ∀ k : ℕ, LinearCode F (Fin (2 * (k - 1))))
        (dec : ∀ k : ℕ, (Fin (2 * (k - 1)) → F) → Option (Fin (2 * (k - 1)) → F)),
        (fun k : ℕ ↦ Real.sqrt k) =O[Filter.atTop] d ∧ (∀ k : ℕ, Real.sqrt k / 4 ≤ d k) ∧
        ∀ k ∈ I, IsWozencraftCode (W k) ∧ Module.finrank F (W k) = k - 1 ∧
          d k ≤ ((W k : Set (Fin (2 * (k - 1)) → F)).hammingMinDist : ℝ) ∧
          IsBoundedDistDecoder (W k : Set (Fin (2 * (k - 1)) → F)) (d k / 2) (dec k) :=
  artin_implies_sidon_wozencraft_family_of_odd_prime_pow hq 0 (by simpa using hcard) hArtin

/-- **Conditional Sidon–Wozencraft family over `ZMod q` (`q` prime) under Artin's conjecture**:
assuming `Int.ArtinPrimitiveRootDensityConjecture`, for every prime `q`, the set of primes `k`
modulo which `q` is a primitive root is infinite and has positive relative prime density, yielding
an infinite explicit Sidon–Wozencraft code family over `ZMod q` with `Ω(√k)` distance and
`(d k / 2)`-bounded-distance decoding. -/
theorem artin_implies_sidon_wozencraft_family_of_prime {q : ℕ} [Fact q.Prime]
    (hArtin : Int.ArtinPrimitiveRootDensityConjecture) :
    let I : Set ℕ := {k : ℕ | k.Prime ∧ Nat.IsPrimitiveRootMod (Fintype.card (ZMod q)) k}
    I.Infinite ∧ Nat.HasPosPrimeDensity {k : ℕ | Nat.IsPrimitiveRootMod (Fintype.card (ZMod q)) k} ∧
      ((fun k ↦ 2 * (k - 1)) '' I).Infinite ∧
      ∃ (d : ℕ → ℝ) (W : ∀ k : ℕ, LinearCode (ZMod q) (Fin (2 * (k - 1))))
        (dec : ∀ k : ℕ, (Fin (2 * (k - 1)) → ZMod q) → Option (Fin (2 * (k - 1)) → ZMod q)),
        (fun k : ℕ ↦ Real.sqrt k) =O[Filter.atTop] d ∧ (∀ k : ℕ, Real.sqrt k / 4 ≤ d k) ∧
        ∀ k ∈ I, IsWozencraftCode (W k) ∧ Module.finrank (ZMod q) (W k) = k - 1 ∧
          d k ≤ ((W k : Set (Fin (2 * (k - 1)) → ZMod q)).hammingMinDist : ℝ) ∧
          IsBoundedDistDecoder (W k : Set (Fin (2 * (k - 1)) → ZMod q)) (d k / 2) (dec k) :=
  artin_implies_sidon_wozencraft_family_of_card_prime Fact.out (ZMod.card q) hArtin

private lemma card_explicitBoseChowlaSidon_twentyNine :
    #(Finset.explicitBoseChowlaSidon 29) = 5 := by
  have hsqrt : Nat.sqrt 29 = 5 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have hp : max 2 (((Finset.Icc 2 5).filter Nat.Prime).max.unbotD 0) = 5 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [Finset.explicitBoseChowlaSidon_def]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, show ¬ (29 < 4) by decide]
  generalize_proofs hnz; revert hnz; rw [hsqrt, hp]; intro _
  exact Finset.card_primeBoseChowlaSidon 5

private lemma explicitSidonDistBound_twentyNine : explicitSidonDistBound 29 = 5 / 2 := by
  rw [explicitSidonDistBound_def, card_explicitBoseChowlaSidon_twentyNine]; norm_num

private lemma exists_mem_explicitSidonWozencraftCode_fstBlock_eq {k : ℕ} {F : Type*} [Field F]
    [Fintype F] (hk : k.Prime) (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k)
    (m₀ : Fin (k - 1) → F) :
    ∃ c ∈ explicitSidonWozencraftCode hk hprim, fstBlock c = m₀ := by
  let a := sidonIndicatorVec F k (Finset.explicitBoseChowlaSidon k)
  let c : Fin (2 * (k - 1)) → F :=
    weldonProjectWord hk.one_le (tCirculantGenMatrix (t := 2) (fun _ ↦ a) *ᵥ snocZero m₀)
  have hc0 : blockSlice c ⟨0, by decide⟩ = m₀ := by
    dsimp only [c]
    rw [blockSlice_weldonProjectWord_zero (by decide) hk.one_le,
      blockSlice_tCirculantGenMatrix_mulVec_zero (by decide)]
    ext j
    exact snocZero_cast_lt m₀ j (by omega)
  exact ⟨c, (mem_explicitSidonWozencraftCode_iff_eq_weldonProjectWord hk hprim).mpr
    (by rw [hc0]), by rwa [fstBlock_def]⟩

/-- **End-to-end intended-domain binary Sidon–Wozencraft 1-error witness (`F = ZMod 2`, `k = 29`)**:
1. `29` is prime, `2 = Fintype.card (ZMod 2)` is a primitive root modulo `29`, and
   `#(Finset.explicitBoseChowlaSidon 29) = 5` (`explicitSidonDistBound 29 = 5 / 2`);
2. `W := explicitSidonWozencraftCode hk hprim ≤ Fin 56 → ZMod 2` is a `[56, 28, ≥ 3]_2` Wozencraft
   code;
3. there exists a nonzero codeword `c ∈ W` (`fstBlock c = Pi.single 0 1`) whose single-coordinate
   corruption `w := c + Pi.single 0 1` satisfies `w ∉ W` and `hammingDist w c = 1`, and both
   computable `explicitSidonWozencraftDecodeWithList` (using `2 = |ZMod 2|` shift queries) and
   `explicitSidonWozencraftDecode` recover `some c`. -/
theorem explicitSidonWozencraftCode_witness_zmod_two_twentyNine :
    ∃ (hk : (29 : ℕ).Prime) (hprim : Nat.IsPrimitiveRootMod (Fintype.card (ZMod 2)) 29),
      let W : LinearCode (ZMod 2) (Fin (2 * (29 - 1))) := explicitSidonWozencraftCode hk hprim
      #(Finset.explicitBoseChowlaSidon 29) = 5 ∧
      explicitSidonDistBound 29 = 5 / 2 ∧
      IsWozencraftCode W ∧
      Module.finrank (ZMod 2) W = 28 ∧
      3 ≤ (W : Set (Fin (2 * (29 - 1)) → ZMod 2)).hammingMinDist ∧
      ∃ (betas : List (Fin 1 → ZMod 2)) (c : Fin (2 * (29 - 1)) → ZMod 2),
        betas.length = Fintype.card (ZMod 2) ∧
        (∀ β : Fin 1 → ZMod 2, β ∈ betas) ∧
        c ∈ W ∧ c ≠ 0 ∧ fstBlock c = Pi.single 0 1 ∧
        let w : Fin (2 * (29 - 1)) → ZMod 2 := c + Pi.single 0 1
        w ∉ W ∧
        hammingDist w c = 1 ∧
        explicitSidonWozencraftDecodeWithList hk.pos betas w = some c ∧
        explicitSidonWozencraftDecode hk.pos w = some c := by
  have hk : (29 : ℕ).Prime := by decide
  have hprim : Nat.IsPrimitiveRootMod (Fintype.card (ZMod 2)) 29 := by rw [ZMod.card]; decide
  refine ⟨hk, hprim, ?_⟩
  have hcard : #(Finset.explicitBoseChowlaSidon 29) = 5 := card_explicitBoseChowlaSidon_twentyNine
  have hbnd : explicitSidonDistBound 29 = 5 / 2 := explicitSidonDistBound_twentyNine
  obtain ⟨hW, -, hdist_real, hdec, hlist_spec, -⟩ :=
    explicitSidonWozencraftCode_params (F := ZMod 2) hk hprim
  have hdist_three :
      3 ≤ (explicitSidonWozencraftCode hk hprim :
        Set (Fin (2 * (29 - 1)) → ZMod 2)).hammingMinDist := by
    by_contra hlt
    have hle2 : ((explicitSidonWozencraftCode hk hprim :
        Set (Fin (2 * (29 - 1)) → ZMod 2)).hammingMinDist : ℝ) ≤ 2 := by
      exact_mod_cast (by omega :
        (explicitSidonWozencraftCode hk hprim :
          Set (Fin (2 * (29 - 1)) → ZMod 2)).hammingMinDist ≤ 2)
    have h52 : (5 / 2 : ℝ) ≤ ((explicitSidonWozencraftCode hk hprim :
        Set (Fin (2 * (29 - 1)) → ZMod 2)).hammingMinDist : ℝ) := by
      rwa [hbnd, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat] at hdist_real
    linarith
  let betas : List (Fin 1 → ZMod 2) := piList [0, 1] 1
  have hbetas_len : betas.length = Fintype.card (ZMod 2) := by simp [betas, ZMod.card]
  have hbetas_mem : ∀ β : Fin 1 → ZMod 2, β ∈ betas :=
    mem_piList_of_forall_mem (by decide : ∀ x : ZMod 2, x ∈ ([0, 1] : List (ZMod 2)))
  obtain ⟨c, hc_mem, hc_fst⟩ :=
    exists_mem_explicitSidonWozencraftCode_fstBlock_eq hk hprim (Pi.single 0 (1 : ZMod 2))
  have hc_ne : c ≠ 0 := fun h0 ↦ by
    have h10 : (Pi.single 0 (1 : ZMod 2) : Fin (29 - 1) → ZMod 2) 0 = 0 := by
      rw [← hc_fst, h0, fstBlock_zero]; rfl
    simp at h10
  let w : Fin (2 * (29 - 1)) → ZMod 2 := c + Pi.single 0 1
  have hdist_wc : hammingDist w c = 1 := by
    have hfilt : (Finset.univ.filter fun j : Fin (2 * (29 - 1)) ↦ w j ≠ c j) = {0} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, w,
        Pi.add_apply, ne_eq, add_eq_left]
      by_cases hj : j = 0 <;> simp [hj]
    rw [hammingDist, hfilt, Finset.card_singleton]
  have hw_notMem : w ∉ explicitSidonWozencraftCode hk hprim := fun hwW ↦ by
    have hwc_ne : w ≠ c := fun heq ↦ by rw [heq, hammingDist_self] at hdist_wc; omega
    have hle := Set.hammingMinDist_le
      (C := (explicitSidonWozencraftCode hk hprim : Set (Fin (2 * (29 - 1)) → ZMod 2)))
      hwW hc_mem hwc_ne
    omega
  have hwc_lt_rad : (hammingDist w c : ℝ) < (explicitSidonDistBound 29 : ℝ) / 2 := by
    rw [hdist_wc, hbnd]; norm_num
  have hdec_w : explicitSidonWozencraftDecode hk.pos w = some c :=
    hdec.eq_some_of_dist_lt hc_mem hwc_lt_rad
  have hlist_w : explicitSidonWozencraftDecodeWithList hk.pos betas w = some c := by
    rw [(hlist_spec hbetas_mem).1]; exact hdec_w
  exact ⟨hcard, hbnd, hW, finrank_explicitSidonWozencraftCode hk hprim, hdist_three,
    betas, c, hbetas_len, hbetas_mem, hc_mem, hc_ne, hc_fst, hw_notMem, hdist_wc, hlist_w, hdec_w⟩

end ArtinInstantiationAndWitness

/-! ### 3. Algebraic Limitations of Fourier and Cyclic Instantiations -/

section Limitations

/-- **Fourier block-length primitive-root obstruction**: for any `q, s : ℕ` with `s + 2 < q ^ s`
(which forces `2 ≤ q` and `1 ≤ s`), `q` is not a primitive root modulo `q ^ s - 1`, since
`q ^ s ≡ 1 [MOD q ^ s - 1]` bounds the multiplicative order of `q` modulo `q ^ s - 1` by
`s < q ^ s - 2`. -/
theorem not_isPrimitiveRootMod_pow_sub_one {q s : ℕ} (hs : s + 2 < q ^ s) :
    ¬ Nat.IsPrimitiveRootMod q (q ^ s - 1) := by
  have hs1 : 1 ≤ s := by
    by_contra hs0; have h0 : s = 0 := by omega
    subst h0; simp at hs
  generalize hk_eq : q ^ s - 1 = k
  have hk_add : k + 1 = q ^ s := by omega
  have hs_lt : s < k - 1 := by omega
  intro hprim
  obtain ⟨u, hu, hord⟩ := Nat.isPrimitiveRootMod_iff.mp hprim
  have hpow_zmod : (q : ZMod k) ^ s = 1 := by
    rw [← Nat.cast_pow, ← hk_add, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  have hu_pow : u ^ s = 1 :=
    Units.ext (by rw [Units.val_pow_eq_pow_val, hu, hpow_zmod, Units.val_one])
  have hord_le : orderOf u ≤ s := Nat.le_of_dvd hs1 (orderOf_dvd_of_pow_eq_one hu_pow)
  omega

private lemma add_two_lt_two_pow : ∀ {s : ℕ}, 3 ≤ s → s + 2 < 2 ^ s
  | 3, _ => by decide
  | s + 4, _ => by have := add_two_lt_two_pow (s := s + 3) (by omega); rw [pow_succ]; omega

private lemma add_two_lt_three_pow : ∀ {s : ℕ}, 2 ≤ s → s + 2 < 3 ^ s
  | 2, _ => by decide
  | s + 3, _ => by have := add_two_lt_three_pow (s := s + 2) (by omega); rw [pow_succ]; omega

/-- For every `2 ≤ q` and `3 ≤ s`, `q` is not a primitive root modulo `q ^ s - 1`. -/
theorem not_isPrimitiveRootMod_pow_sub_one_of_three_le_exp {q s : ℕ} (hq : 2 ≤ q) (hs : 3 ≤ s) :
    ¬ Nat.IsPrimitiveRootMod q (q ^ s - 1) :=
  not_isPrimitiveRootMod_pow_sub_one ((add_two_lt_two_pow hs).trans_le (Nat.pow_le_pow_left hq s))

/-- For every `3 ≤ q` and `2 ≤ s`, `q` is not a primitive root modulo `q ^ s - 1`. -/
theorem not_isPrimitiveRootMod_pow_sub_one_of_three_le_base {q s : ℕ} (hq : 3 ≤ q) (hs : 2 ≤ s) :
    ¬ Nat.IsPrimitiveRootMod q (q ^ s - 1) :=
  not_isPrimitiveRootMod_pow_sub_one
    ((add_two_lt_three_pow hs).trans_le (Nat.pow_le_pow_left hq s))

/-- Boundary sharpness of `s + 2 < q ^ s` in `not_isPrimitiveRootMod_pow_sub_one`: at `q = 2` and
`s = 2` (`s + 2 = 4 = q ^ s`), `2` IS a primitive root modulo `2 ^ 2 - 1 = 3`. -/
theorem isPrimitiveRootMod_two_two_pow_two_sub_one :
    Nat.IsPrimitiveRootMod 2 (2 ^ 2 - 1) := by decide

/-- **Primal-or-dual distance bound `≤ 2` for cyclic codes at primitive-root prime lengths**: over
any finite field `F`, if `n` is prime and `Fintype.card F` is a primitive root modulo `n`, then
every cyclic code `C : LinearCode F (Fin n)` satisfies
`min (C : Set _).hammingMinDist (C.euclideanDual : Set _).hammingMinDist ≤ 2`. -/
theorem min_hammingMinDist_euclideanDual_le_two_of_isPrimitiveRootMod
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (hn : n.Prime) (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) n)
    {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    min (C : Set (Fin n → F)).hammingMinDist
      (C.euclideanDual : Set (Fin n → F)).hammingMinDist ≤ 2 := by
  have : NeZero n := ⟨hn.ne_zero⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn.pos⟩⟩
  have hn2 : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hn.two_le
  have hdiv := (Polynomial.monic_dvd_X_pow_sub_one_iff_of_isPrimitiveRootMod hn hprim
    (genPoly_monic hC)).mp (genPoly_dvd_X_pow_sub_one hC)
  rcases hdiv with h1 | hX1 | hpk | hXn
  · have htop : C = ⊤ := by
      rw [← cyclicCodeOfGenPoly_genPoly hC, h1, cyclicCodeOfGenPoly_one]
    rw [htop, hammingMinDist_top]
    exact (min_le_left _ _).trans (by decide)
  · have hspc : C = singleParityCheckCode F (Fin n) := by
      rw [← cyclicCodeOfGenPoly_genPoly hC, hX1, cyclicCodeOfGenPoly_X_sub_one]
    rw [hspc, hammingMinDist_singleParityCheckCode hn2]
    exact min_le_left _ _
  · have hchk : (cyclicCheckPoly hC) = X - 1 := by
      have hmul := genPoly_mul_checkPoly hC
      rw [hpk, ← geom_sum_mul (X : F[X]) n] at hmul
      exact mul_left_cancel₀ (hpk ▸ genPoly_ne_zero hC) hmul
    have hrev : (X - 1 : F[X]).reverse = -(X - 1) := by simpa using reverse_X_pow_sub_one (R := F) 1
    have hdual_spc : C.euclideanDual = singleParityCheckCode F (Fin n) := by
      rw [euclideanDual_eq_cyclicCodeOfGenPoly_checkPoly_reverse hC, hchk, hrev,
        cyclicCodeOfGenPoly_neg, cyclicCodeOfGenPoly_X_sub_one]
    rw [hdual_spc, hammingMinDist_singleParityCheckCode hn2]
    exact min_le_right _ _
  · have hbot : C = ⊥ := by
      rw [← cyclicCodeOfGenPoly_genPoly hC, hXn, cyclicCodeOfGenPoly_X_pow_sub_one]
    have hdual_top : C.euclideanDual = ⊤ := by
      rw [hbot, Submodule.euclideanDual_bot_eq_top]
    rw [hdual_top, hammingMinDist_top]
    exact (min_le_right _ _).trans (by decide)

/-- **Sharp repaired degree bound for irreducible divisors of $X^k - 1$**: over any finite field
`F`, if `1 ≤ s`, `Fintype.card F ^ s ≡ 1 [MOD k]`, and `r ∈ F[X]` is an irreducible polynomial
dividing `X ^ k - 1`, then `r.natDegree ≤ s`. -/
theorem natDegree_le_of_irreducible_dvd_X_pow_sub_one_of_modEq
    {F : Type*} [Field F] [Fintype F] {k s : ℕ} (hs : 1 ≤ s)
    (hmod : Fintype.card F ^ s ≡ 1 [MOD k]) {r : F[X]}
    (hr : Irreducible r) (hdvd : r ∣ X ^ k - 1) :
    r.natDegree ≤ s :=
  Polynomial.natDegree_le_of_irreducible_of_dvd_X_pow_sub_one hs hmod hr hdvd

/-- Explicit cardinality-`q` form of `natDegree_le_of_irreducible_dvd_X_pow_sub_one_of_modEq`:
for a finite field `F` with `Fintype.card F = q`, `1 ≤ s`, and `q ^ s ≡ 1 [MOD k]`, `q` is a prime
power and every irreducible divisor `r ∣ X ^ k - 1` in `F[X]` satisfies `r.natDegree ≤ s`. -/
theorem natDegree_le_of_irreducible_dvd_X_pow_sub_one_of_card_eq
    {F : Type*} [Field F] [Fintype F] {q k s : ℕ} (hcard : Fintype.card F = q)
    (hs : 1 ≤ s) (hmod : q ^ s ≡ 1 [MOD k]) {r : F[X]}
    (hr : Irreducible r) (hdvd : r ∣ X ^ k - 1) :
    IsPrimePow q ∧ r.natDegree ≤ s :=
  ⟨hcard ▸ FiniteField.isPrimePow_card F,
    natDegree_le_of_irreducible_dvd_X_pow_sub_one_of_modEq hs (hcard.symm ▸ hmod) hr hdvd⟩

/-- **Concrete `s = 0` erratum counterexample**: at `F = ZMod 2`, `q = 2`, `k = 3`, `s = 0`, and
`r = X ^ 2 + X + 1`, `2` is a prime power, `Fintype.card (ZMod 2) = 2`, `1 ≤ 3`,
`2 ^ 0 ≡ 1 [MOD 3]`, and `r` is irreducible over `ZMod 2` and divides `X ^ 3 - 1`, yet
`¬ r.natDegree ≤ 0` (`r.natDegree = 2`). -/
theorem counterexample_prop_five_five_at_s_zero :
    IsPrimePow 2 ∧ Fintype.card (ZMod 2) = 2 ∧ 1 ≤ 3 ∧ 2 ^ 0 ≡ 1 [MOD 3] ∧
      Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) ∧
      (X ^ 2 + X + 1 : (ZMod 2)[X]) ∣ X ^ 3 - 1 ∧
      ¬ (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree ≤ 0 := by
  obtain ⟨_, hirr, hdvd, hdeg⟩ :=
    Polynomial.irreducible_X_sq_add_X_add_one_zmod_two_dvd_X_cube_sub_one
  exact ⟨Nat.prime_two.isPrimePow, ZMod.card 2, by decide, rfl, hirr, hdvd, hdeg⟩

/-- **Compiling disproof of the unrepaired `s = 0` degree bound**: the universal claim omitting
`1 ≤ s` fails even when `q` is a prime power and `k` is a prime (`F = ZMod 2, q = 2, k = 3,
s = 0`). -/
theorem not_forall_natDegree_le_of_irreducible_dvd_X_pow_sub_one_unrepaired :
    ¬ ∀ (F : Type) [Field F] [Fintype F] (q k s : ℕ),
      IsPrimePow q → Fintype.card F = q → 1 ≤ k → q ^ s ≡ 1 [MOD k] →
      ∀ r : F[X], Irreducible r → r ∣ X ^ k - 1 → r.natDegree ≤ s := by
  intro hall
  obtain ⟨hq, hcard, hk, hmod, hirr, hdvd, hnot_le⟩ := counterexample_prop_five_five_at_s_zero
  exact hnot_le (hall (ZMod 2) 2 3 0 hq hcard hk hmod (X ^ 2 + X + 1) hirr hdvd)

end Limitations

/-! ### 4. Asymptotic Cyclic Conjectures and Dual-Distance Sublinearity -/

section CyclicConjectures

private lemma relHammingMinDist_congr_decEq {ι α : Type*} [Fintype ι]
    (d₁ d₂ : DecidableEq α) (C : Set (ι → α)) :
    @relHammingMinDist ι α _ d₁ C = @relHammingMinDist ι α _ d₂ C := by
  have hdist : ∀ x y : ι → α,
      @hammingDist ι (fun _ ↦ α) _ (fun _ ↦ d₁) x y =
        @hammingDist ι (fun _ ↦ α) _ (fun _ ↦ d₂) x y := fun _ _ ↦ by
    simp only [hammingDist]
  simp only [relHammingMinDist_def, Set.hammingMinDist_def, hdist]

/-- Predicate asserting that the field `F` admits an infinite sequence of cyclic linear codes of
diverging block lengths `n i → ∞` with both constant positive relative minimum distance `≥ δ₀ > 0`
and constant positive relative dual minimum distance `≥ δ₁ > 0`. -/
def HasConstantRelDistAndDualCyclicCodes (F : Type*) [Field F] : Prop :=
  let _ : DecidableEq F := Classical.decEq F
  ∃ (n : ℕ → ℕ) (C : ∀ i, LinearCode F (Fin (n i))),
    Filter.Tendsto n Filter.atTop Filter.atTop ∧
      (∀ i, IsCyclicCode (C i)) ∧
      (∃ δ₀ > (0 : ℝ), ∃ δ₁ > (0 : ℝ),
        ∀ i, δ₀ ≤ relHammingMinDist (C i : Set (Fin (n i) → F)) ∧
          δ₁ ≤ relHammingMinDist ((C i).euclideanDual : Set (Fin (n i) → F)))

/-- Defining equation for `HasConstantRelDistAndDualCyclicCodes`. -/
theorem hasConstantRelDistAndDualCyclicCodes_def (F : Type*) [Field F] :
    HasConstantRelDistAndDualCyclicCodes F =
      (let _ : DecidableEq F := Classical.decEq F
      ∃ (n : ℕ → ℕ) (C : ∀ i, LinearCode F (Fin (n i))),
        Filter.Tendsto n Filter.atTop Filter.atTop ∧
          (∀ i, IsCyclicCode (C i)) ∧
          (∃ δ₀ > (0 : ℝ), ∃ δ₁ > (0 : ℝ),
            ∀ i, δ₀ ≤ relHammingMinDist (C i : Set (Fin (n i) → F)) ∧
              δ₁ ≤ relHammingMinDist ((C i).euclideanDual : Set (Fin (n i) → F)))) := rfl

/-- Unfolding equivalence for `HasConstantRelDistAndDualCyclicCodes` under `[DecidableEq F]`. -/
@[simp, grind =]
theorem hasConstantRelDistAndDualCyclicCodes_iff {F : Type*} [Field F] [DecidableEq F] :
    HasConstantRelDistAndDualCyclicCodes F ↔
      ∃ (n : ℕ → ℕ) (C : ∀ i, LinearCode F (Fin (n i))),
        Filter.Tendsto n Filter.atTop Filter.atTop ∧
          (∀ i, IsCyclicCode (C i)) ∧
          (∃ δ₀ > (0 : ℝ), ∃ δ₁ > (0 : ℝ),
            ∀ i, δ₀ ≤ relHammingMinDist (C i : Set (Fin (n i) → F)) ∧
              δ₁ ≤ relHammingMinDist ((C i).euclideanDual : Set (Fin (n i) → F))) := by
  rw [hasConstantRelDistAndDualCyclicCodes_def]
  simp_rw [relHammingMinDist_congr_decEq (Classical.decEq F) ‹DecidableEq F›]

/-- **Open conjecture (per-field form)**: over the field `F`, there does not exist an infinite
family of cyclic linear codes of diverging block lengths with both constant positive relative
distance and constant positive relative dual distance. -/
def NoConstantRelDistAndDualCyclicCodesConjectureFor (F : Type*) [Field F] : Prop :=
  ¬ HasConstantRelDistAndDualCyclicCodes F

/-- Defining equation for `NoConstantRelDistAndDualCyclicCodesConjectureFor`. -/
theorem noConstantRelDistAndDualCyclicCodesConjectureFor_def (F : Type*) [Field F] :
    NoConstantRelDistAndDualCyclicCodesConjectureFor F =
      ¬ HasConstantRelDistAndDualCyclicCodes F := rfl

@[simp, grind =]
theorem noConstantRelDistAndDualCyclicCodesConjectureFor_iff {F : Type*} [Field F] :
    NoConstantRelDistAndDualCyclicCodesConjectureFor F ↔
      ¬ HasConstantRelDistAndDualCyclicCodes F := Iff.rfl

/-- **Open conjecture (global finite-field form, Dubin–Oz–Ron-Zewi 2025)**: over every finite field
`F`, there does not exist an infinite family of cyclic linear codes of diverging block lengths with
both constant positive relative distance and constant positive relative dual distance. -/
def NoConstantRelDistAndDualCyclicCodesConjecture : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], NoConstantRelDistAndDualCyclicCodesConjectureFor F

/-- Defining equation for `NoConstantRelDistAndDualCyclicCodesConjecture`. -/
theorem noConstantRelDistAndDualCyclicCodesConjecture_def :
    NoConstantRelDistAndDualCyclicCodesConjecture =
      ∀ (F : Type) [Field F] [Fintype F], NoConstantRelDistAndDualCyclicCodesConjectureFor F := rfl

/-- Unfolding equivalence for `NoConstantRelDistAndDualCyclicCodesConjecture`. -/
theorem noConstantRelDistAndDualCyclicCodesConjecture_iff :
    NoConstantRelDistAndDualCyclicCodesConjecture ↔
      ∀ (F : Type) [Field F] [Fintype F], NoConstantRelDistAndDualCyclicCodesConjectureFor F :=
  Iff.rfl

private lemma isCyclicCode_reindex_eq {F : Type*} [Field F] {k m : ℕ} (h : m = k)
    {D : LinearCode F (Fin k)} (hD : IsCyclicCode D) : IsCyclicCode (reindex D (finCongr h)) := by
  subst h; simpa only [finCongr_refl, reindex_refl] using hD

private noncomputable def strictMonoOfInfinite {I : Set ℕ} (hI : I.Infinite) : ℕ → ℕ
  | 0 => hI.nonempty.some
  | k + 1 => (hI.exists_gt (strictMonoOfInfinite hI k)).choose

private lemma strictMonoOfInfinite_spec {I : Set ℕ} (hI : I.Infinite) :
    StrictMono (strictMonoOfInfinite hI) ∧ ∀ k, strictMonoOfInfinite hI k ∈ I :=
  ⟨strictMono_nat_of_lt_succ fun k ↦ (hI.exists_gt (strictMonoOfInfinite hI k)).choose_spec.2,
    fun | 0 => hI.nonempty.some_mem | _ + 1 => (hI.exists_gt _).choose_spec.1⟩

/-- **Infinite-subset characterization**: `HasConstantRelDistAndDualCyclicCodes F` is equivalent to
the existence of an infinite set `I ⊆ ℕ` of block lengths and cyclic codes `C n ≤ Fin n → F`
(`n ∈ I`) with uniformly positive relative minimum distance and dual relative minimum distance. -/
theorem hasConstantRelDistAndDualCyclicCodes_iff_exists_infinite_set {F : Type*} [Field F]
    [DecidableEq F] :
    HasConstantRelDistAndDualCyclicCodes F ↔
      ∃ I : Set ℕ, I.Infinite ∧ ∃ (C : ∀ n, LinearCode F (Fin n)) (δ₀ δ₁ : ℝ), 0 < δ₀ ∧ 0 < δ₁ ∧
        ∀ n ∈ I, IsCyclicCode (C n) ∧ δ₀ ≤ relHammingMinDist (C n : Set (Fin n → F)) ∧
          δ₁ ≤ relHammingMinDist ((C n).euclideanDual : Set (Fin n → F)) := by
  rw [hasConstantRelDistAndDualCyclicCodes_iff]
  constructor
  · rintro ⟨n, C, hn, hcyc, δ₀, hδ₀, δ₁, hδ₁, hbds⟩
    have hInf : (Set.range n).Infinite := fun hfin ↦ by
      obtain ⟨M, hM⟩ := hfin.bddAbove
      obtain ⟨i, hi⟩ := (Filter.tendsto_atTop.mp hn (M + 1)).exists
      have hle : n i ≤ M := hM ⟨i, rfl⟩; omega
    classical
    let C' : ∀ m : ℕ, LinearCode F (Fin m) := fun m ↦
      if hm : m ∈ Set.range n then reindex (C hm.choose) (finCongr hm.choose_spec.symm) else ⊥
    refine ⟨Set.range n, hInf, C', δ₀, δ₁, hδ₀, hδ₁, fun m hm ↦ ?_⟩
    simp only [C', hm, ↓reduceDIte, euclideanDual_reindex, relHammingMinDist_reindex]
    exact ⟨isCyclicCode_reindex_eq hm.choose_spec.symm (hcyc hm.choose),
      (hbds hm.choose).1, (hbds hm.choose).2⟩
  · rintro ⟨I, hI, C, δ₀, δ₁, hδ₀, hδ₁, hbds⟩
    obtain ⟨hs_mono, hs_mem⟩ := strictMonoOfInfinite_spec hI
    let s := strictMonoOfInfinite hI
    exact ⟨s, fun i ↦ C (s i), hs_mono.tendsto_atTop, fun i ↦ (hbds (s i) (hs_mem i)).1,
      δ₀, hδ₀, δ₁, hδ₁, fun i ↦ ⟨(hbds (s i) (hs_mem i)).2.1, (hbds (s i) (hs_mem i)).2.2⟩⟩

/-- Universe-polymorphic specialization of `NoAsymptoticallyGoodCyclicCodesConjecture` to any
finite field `F : Type*`, transported from `GaloisField p m : Type` via `RingEquiv`. -/
theorem NoAsymptoticallyGoodCyclicCodesConjecture.for_finiteField
    (hConj : NoAsymptoticallyGoodCyclicCodesConjecture) (F : Type*) [Field F] [Finite F] :
    NoAsymptoticallyGoodCyclicCodesConjectureFor F := by
  let : Fintype F := Fintype.ofFinite F
  obtain ⟨p, _, m, hp, hcard⟩ := FiniteField.card' F
  have : Fact p.Prime := ⟨hp⟩
  let G : Type := GaloisField p m
  let : Fintype G := Fintype.ofFinite G
  have hcardG : Fintype.card G = p ^ (m : ℕ) :=
    Fintype.card_eq_nat_card.trans (GaloisField.card p m m.ne_zero)
  exact (noAsymptoticallyGoodCyclicCodesConjectureFor_iff_of_ringEquiv
    (FiniteField.ringEquivOfCardEq (hcardG.trans hcard.symm))).mp (hConj G)

/-- **Conditional primal-or-dual distance sublinearity (sequence form)**: assuming
`NoAsymptoticallyGoodCyclicCodesConjectureFor F`, any cyclic codes `C i ≤ Fin (n i) → F` along
`n i → ∞` satisfy `min (C i).hammingMinDist (C i).euclideanDual.hammingMinDist = o(n i)`. -/
theorem cyclic_min_dist_dual_isLittleO_of_conjecture {F : Type*} [Field F] [DecidableEq F]
    (hConj : NoAsymptoticallyGoodCyclicCodesConjectureFor F)
    {n : ℕ → ℕ} (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    {C : ∀ i, LinearCode F (Fin (n i))} (hC : ∀ i, IsCyclicCode (C i)) :
    (fun i ↦ (min (C i : Set (Fin (n i) → F)).hammingMinDist
        ((C i).euclideanDual : Set (Fin (n i) → F)).hammingMinDist : ℝ))
      =o[Filter.atTop] (fun i ↦ (n i : ℝ)) :=
  min_hammingMinDist_euclideanDual_isLittleO_of_noAsymptoticallyGoodCyclicCodes hConj hn hC

/-- **Conditional primal-or-dual distance sublinearity (`n = id` form)**: assuming
`NoAsymptoticallyGoodCyclicCodesConjectureFor F`, any cyclic codes `C n ≤ Fin n → F` satisfy
`min (C n).hammingMinDist (C n).euclideanDual.hammingMinDist = o(n)`. -/
theorem cyclic_min_dist_dual_isLittleO_id_of_conjecture {F : Type*} [Field F] [DecidableEq F]
    (hConj : NoAsymptoticallyGoodCyclicCodesConjectureFor F)
    {C : ∀ n, LinearCode F (Fin n)} (hC : ∀ n, IsCyclicCode (C n)) :
    (fun n ↦ (min (C n : Set (Fin n → F)).hammingMinDist
        ((C n).euclideanDual : Set (Fin n → F)).hammingMinDist : ℝ))
      =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) :=
  min_hammingMinDist_euclideanDual_isLittleO_id_of_noAsymptoticallyGoodCyclicCodes hConj hC

/-- **Global conditional primal-or-dual distance sublinearity (sequence form)**: over any finite
field `F`, assuming `NoAsymptoticallyGoodCyclicCodesConjecture`, any cyclic codes `C i` along
`n i → ∞` satisfy `min (C i).hammingMinDist (C i).euclideanDual.hammingMinDist = o(n i)`. -/
theorem cyclic_min_dist_dual_isLittleO_of_global_conjecture
    {F : Type*} [Field F] [Finite F] [DecidableEq F]
    (hConj : NoAsymptoticallyGoodCyclicCodesConjecture)
    {n : ℕ → ℕ} (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    {C : ∀ i, LinearCode F (Fin (n i))} (hC : ∀ i, IsCyclicCode (C i)) :
    (fun i ↦ (min (C i : Set (Fin (n i) → F)).hammingMinDist
        ((C i).euclideanDual : Set (Fin (n i) → F)).hammingMinDist : ℝ))
      =o[Filter.atTop] (fun i ↦ (n i : ℝ)) :=
  cyclic_min_dist_dual_isLittleO_of_conjecture
    (NoAsymptoticallyGoodCyclicCodesConjecture.for_finiteField hConj F) hn hC

/-- **Global conditional primal-or-dual distance sublinearity (`n = id` form)**: over any finite
field `F`, assuming `NoAsymptoticallyGoodCyclicCodesConjecture`, any cyclic codes `C n ≤ Fin n → F`
satisfy `min (C n).hammingMinDist (C n).euclideanDual.hammingMinDist = o(n)`. -/
theorem cyclic_min_dist_dual_isLittleO_id_of_global_conjecture
    {F : Type*} [Field F] [Finite F] [DecidableEq F]
    (hConj : NoAsymptoticallyGoodCyclicCodesConjecture)
    {C : ∀ n, LinearCode F (Fin n)} (hC : ∀ n, IsCyclicCode (C n)) :
    (fun n ↦ (min (C n : Set (Fin n → F)).hammingMinDist
        ((C n).euclideanDual : Set (Fin n → F)).hammingMinDist : ℝ))
      =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) :=
  cyclic_min_dist_dual_isLittleO_id_of_conjecture
    (NoAsymptoticallyGoodCyclicCodesConjecture.for_finiteField hConj F) hC

/-- **Conditional implication from nonexistence of asymptotically good cyclic codes (per-field)**:
for any field `F`, `NoAsymptoticallyGoodCyclicCodesConjectureFor F` implies
`NoConstantRelDistAndDualCyclicCodesConjectureFor F`. -/
theorem noConstantRelDistAndDualCyclicCodes_of_noAsymptoticallyGoodCyclicCodes
    {F : Type*} [Field F] (hConj : NoAsymptoticallyGoodCyclicCodesConjectureFor F) :
    NoConstantRelDistAndDualCyclicCodesConjectureFor F := by
  classical
  rw [noConstantRelDistAndDualCyclicCodesConjectureFor_iff,
    hasConstantRelDistAndDualCyclicCodes_iff]
  exact not_exists_tendsto_isCyclicCode_pos_relHammingMinDist_and_dual hConj

/-- **Conditional implication from nonexistence of asymptotically good cyclic codes (global)**:
`NoAsymptoticallyGoodCyclicCodesConjecture` implies
`NoConstantRelDistAndDualCyclicCodesConjecture`. -/
theorem noConstantRelDistAndDualCyclic_of_noAsymptoticallyGoodCyclic
    (hConj : NoAsymptoticallyGoodCyclicCodesConjecture) :
    NoConstantRelDistAndDualCyclicCodesConjecture :=
  fun F _ _ ↦ noConstantRelDistAndDualCyclicCodes_of_noAsymptoticallyGoodCyclicCodes (hConj F)

end CyclicConjectures
end Papers.arxiv_2507_13548
