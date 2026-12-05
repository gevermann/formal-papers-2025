module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Skorski, Francisco-Javier Soto, Onur
   Günlü, "Exact Bias of Linear TRNG Correctors -- Spectral Approach", arXiv:2509.26393 (v2),
   https://arxiv.org/abs/2509.26393. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.BCHCode.Basic
public import PaperLib.InformationTheory.Coding.BCHCode.Bounds
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2509_26393.SpectralNormBounds
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck

import Mathlib.Data.Nat.Bitwise
import Mathlib.FieldTheory.Finite.Extension
import Papers.arxiv_2509_26393.NumericalAndExamples

/-!
# Binary BCH Codes and Section 4 Benchmark Instantiations

This module formalizes narrow-sense binary Bose–Chaudhuri–Hocquenghem (BCH) codes over
$\mathbb{F}_2$ via `Coding.bchCode`, `Coding.bchGenPoly`, and `Coding.bchDefiningSet`, their
dimension and minimum-distance bounds, their $\ell_1$ extractor security bounds against
`PMF.uniformFintype`, and the concrete $[127, 50, 27]$ and $[255, 47, 85]$ benchmark codes
evaluated in Section 5 of `arXiv:2509.26393v2` (`ISITmain.tex`):

1. **Narrow-sense binary BCH codes**: `exists_isPrimitiveRoot_galoisField`, `bchGenPoly`,
   `binaryBCHCode`, `mem_binaryBCHCode_iff`, `isCyclicCode_binaryBCHCode`,
   `finrank_binaryBCHCode`, `bchGenPoly_natDegree_eq_card_bchDefiningSet`, and permutation
   equivalence across primitive roots `isPermutationEquivalent_binaryBCHCode`.
2. **Dimension and design-distance bounds**: `bchGenPoly_natDegree_le`,
   `le_finrank_binaryBCHCode` ($k \ge n - m t$), and `bch_design_distance_le_hammingMinDist`
   ($d \ge 2t + 1$).
3. **Generator matrices and $\ell_1$ security bounds**: `bchExtractorGenerator`,
   `bchExtractorGenerator_rank`, `bchExtractorGenerator_generatedBy`, and
   `bchExtractorGenerator_l1_bounds`.
4. **Section 4 benchmark BCH codes**: `bch_127_50_27_parameters`, `bch_255_47_85_parameters`,
   `bch_127_50_27_joint_nonvacuity_witness`, `bch_255_47_85_joint_nonvacuity_witness`,
   `bch_127_50_27_unconditional_witness`, and `bch_255_47_85_unconditional_witness`.

## Main declarations

* `Papers.«arxiv-2509.26393».exists_isPrimitiveRoot_galoisField`,
  `Papers.«arxiv-2509.26393».bchGenPoly`,
  `Papers.«arxiv-2509.26393».binaryBCHCode`, `Papers.«arxiv-2509.26393».mem_binaryBCHCode_iff`,
  `Papers.«arxiv-2509.26393».isCyclicCode_binaryBCHCode`,
  `Papers.«arxiv-2509.26393».finrank_binaryBCHCode`,
  `Papers.«arxiv-2509.26393».bchGenPoly_natDegree_eq_card_bchDefiningSet`,
  `Papers.«arxiv-2509.26393».isPermutationEquivalent_binaryBCHCode`.
* `Papers.«arxiv-2509.26393».bchGenPoly_natDegree_le`,
  `Papers.«arxiv-2509.26393».le_finrank_binaryBCHCode`,
  `Papers.«arxiv-2509.26393».bch_design_distance_le_hammingMinDist`.
* `Papers.«arxiv-2509.26393».bchExtractorGenerator`,
  `Papers.«arxiv-2509.26393».bchExtractorGenerator_rank`,
  `Papers.«arxiv-2509.26393».bchExtractorGenerator_generatedBy`,
  `Papers.«arxiv-2509.26393».bchExtractorGenerator_l1_bounds`.
* `Papers.«arxiv-2509.26393».bch_127_50_27_parameters`,
  `Papers.«arxiv-2509.26393».bch_255_47_85_parameters`,
  `Papers.«arxiv-2509.26393».bch_127_50_27_joint_nonvacuity_witness`,
  `Papers.«arxiv-2509.26393».bch_255_47_85_joint_nonvacuity_witness`,
  `Papers.«arxiv-2509.26393».bch_127_50_27_unconditional_witness`,
  `Papers.«arxiv-2509.26393».bch_255_47_85_unconditional_witness`.

## Source correspondence

Source: `arXiv:2509.26393v2` (`ISITmain.tex`, *Exact Bias of Linear TRNG Correctors: Spectral
Approach*):
- Section 5 (`Numerical Evaluations`, Figure 2): narrow-sense binary BCH codes
  (`Coding.bchCode`, `Coding.bchGenPoly`, `Coding.bchDefiningSet`) of length $n = 2^m - 1$,
  dimension $k \ge n - m t$ with $t = \lfloor (d - 1) / 2 \rfloor$, $\ell_1$ security bands
  against `PMF.uniformFintype`, and the $[127, 50, 27]$ and $[255, 47, 85]$ benchmark codes.
-/

public section

namespace Papers.arxiv_2509_26393

open Polynomial Finset
open scoped BigOperators IntermediateField

/-! ### Primitive Roots and Narrow-Sense Binary BCH Codes -/

section BinaryBCHDefinitions

private lemma two_pow_sub_one_pos {m : ℕ} (hm : 1 ≤ m) : 0 < 2 ^ m - 1 := by
  have h1 : 1 < 2 ^ m := Nat.one_lt_pow (by omega) (by norm_num)
  omega

private lemma neZero_two_pow_sub_one {m : ℕ} (hm : 1 ≤ m) : NeZero (2 ^ m - 1) :=
  ⟨(two_pow_sub_one_pos hm).ne'⟩

/-- For every $m \ge 1$, the finite field $\mathrm{GaloisField}\ 2\ m$ admits a primitive
$(2^m - 1)$-th root of unity. -/
theorem exists_isPrimitiveRoot_galoisField {m : ℕ} (hm : 1 ≤ m) :
    ∃ α : GaloisField 2 m, IsPrimitiveRoot α (2 ^ m - 1) := by
  have : Fintype (GaloisField 2 m) := Fintype.ofFinite (GaloisField 2 m)
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (GaloisField 2 m)ˣ)
  refine ⟨(u : GaloisField 2 m), ?_⟩
  rw [IsPrimitiveRoot.iff_def]
  have hcard : Nat.card (GaloisField 2 m)ˣ = 2 ^ m - 1 := by
    rw [Nat.card_units, GaloisField.card 2 m (by omega)]
  have hord : orderOf u = 2 ^ m - 1 := by
    rw [← hcard]
    exact orderOf_eq_card_of_forall_mem_zpowers hu
  refine ⟨?_, fun l hl ↦ ?_⟩
  · have hpow : u ^ (2 ^ m - 1) = 1 := by
      rw [← hord]
      exact pow_orderOf_eq_one u
    rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one]
  · have hpow : u ^ l = 1 := by
      ext
      simpa using hl
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hpow

private lemma pow_val_natCast_eq {M : Type*} [Monoid M] {n : ℕ} {α : M}
    (hα : α ^ n = 1) (k : ℕ) : α ^ ((k : ZMod n).val) = α ^ k := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod k n]
  rw [pow_add, pow_mul, hα, one_pow, one_mul]

private lemma zmod_cast_one_add_nat (n k : ℕ) :
    ((1 + (k : ℤ) : ℤ) : ZMod n) = ((k + 1 : ℕ) : ZMod n) := by
  push_cast
  ring

/-- Generator polynomial
$g(X) = \mathrm{lcm}_{1 \le i \le 2t} \mathrm{minpoly}_{\mathbb{F}_2}(\alpha^i)$
of the narrow-sense binary BCH code of length $n = 2^m - 1$ and designed distance $2t + 1$,
defined via `Coding.bchGenPoly`. -/
noncomputable def bchGenPoly {m : ℕ} (hm : 1 ≤ m) (t : ℕ) (α : GaloisField 2 m) :
    (ZMod 2)[X] :=
  have : NeZero (2 ^ m - 1) := ⟨Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (by omega) (by norm_num))⟩
  Coding.bchGenPoly (ZMod 2) (2 ^ m - 1) α (2 * t + 1) 1

/-- Definitional unfolding of `bchGenPoly`. -/
lemma bchGenPoly_def {m : ℕ} (hm : 1 ≤ m) (t : ℕ) (α : GaloisField 2 m) :
    have : NeZero (2 ^ m - 1) := ⟨Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (by omega) (by norm_num))⟩
    bchGenPoly hm t α = Coding.bchGenPoly (ZMod 2) (2 ^ m - 1) α (2 * t + 1) 1 := by
  rfl

/-- `bchGenPoly hm t α` is monic for any primitive $(2^m - 1)$-th root of unity $\alpha$. -/
lemma bchGenPoly_monic {m : ℕ} (hm : 1 ≤ m) (t : ℕ) {α : GaloisField 2 m}
    (hα : IsPrimitiveRoot α (2 ^ m - 1)) : (bchGenPoly hm t α).Monic := by
  have : NeZero (2 ^ m - 1) := neZero_two_pow_sub_one hm
  exact Coding.bchGenPoly_monic (ZMod 2) hα (2 * t + 1) 1

/-- For a primitive $(2^m - 1)$-th root of unity $\alpha$, `bchGenPoly hm t α`
divides $X^{2^m - 1} - 1$ in $\mathbb{F}_2[X]$. -/
theorem bchGenPoly_dvd_X_pow_sub_one {m : ℕ} (hm : 1 ≤ m) (t : ℕ) {α : GaloisField 2 m}
    (hα : IsPrimitiveRoot α (2 ^ m - 1)) :
    bchGenPoly hm t α ∣ X ^ (2 ^ m - 1) - 1 := by
  have : NeZero (2 ^ m - 1) := neZero_two_pow_sub_one hm
  exact Coding.bchGenPoly_dvd_X_pow_sub_one (ZMod 2) hα (2 * t + 1) 1

/-- The narrow-sense binary BCH code $\mathrm{BCH}(m, t; \alpha) \le \mathbb{F}_2^{2^m - 1}$ of
length $n = 2^m - 1$ and designed distance $2t + 1$, defined via `Coding.bchCode`. -/
noncomputable def binaryBCHCode {m : ℕ} (hm : 1 ≤ m) (t : ℕ) (α : GaloisField 2 m) :
    TauCeti.LinearCode (ZMod 2) (Fin (2 ^ m - 1)) :=
  have : NeZero (2 ^ m - 1) := ⟨Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (by omega) (by norm_num))⟩
  Coding.bchCode (ZMod 2) (2 ^ m - 1) α (2 * t + 1) 1

/-- Definitional unfolding of `binaryBCHCode`. -/
lemma binaryBCHCode_def {m : ℕ} (hm : 1 ≤ m) (t : ℕ) (α : GaloisField 2 m) :
    have : NeZero (2 ^ m - 1) := ⟨Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (by omega) (by norm_num))⟩
    binaryBCHCode hm t α = Coding.bchCode (ZMod 2) (2 ^ m - 1) α (2 * t + 1) 1 := by
  rfl

/-- Membership in `binaryBCHCode hm t α` is characterized by vanishing of the codeword polynomial
at $\alpha^1, \alpha^2, \dots, \alpha^{2t}$. -/
theorem mem_binaryBCHCode_iff {m : ℕ} (hm : 1 ≤ m) (t : ℕ) {α : GaloisField 2 m}
    (hα : IsPrimitiveRoot α (2 ^ m - 1)) (v : Fin (2 ^ m - 1) → ZMod 2) :
    v ∈ binaryBCHCode hm t α ↔
      ∀ i ∈ Finset.Icc 1 (2 * t), aeval (α ^ i) (TauCeti.codewordToPoly v) = 0 := by
  have : NeZero (2 ^ m - 1) := neZero_two_pow_sub_one hm
  rw [binaryBCHCode_def, Coding.mem_bchCode_iff_forall_range_aeval_eq_zero (ZMod 2) hα]
  simp only [Nat.add_sub_cancel, zmod_cast_one_add_nat, pow_val_natCast_eq hα.pow_eq_one]
  constructor
  · intro h i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    have hlt : i - 1 < 2 * t := by omega
    simpa [Nat.sub_add_cancel hi1] using h (i - 1) hlt
  · intro h k hk
    exact h (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

/-- Every narrow-sense binary BCH code is a cyclic linear code. -/
theorem isCyclicCode_binaryBCHCode {m : ℕ} (hm : 1 ≤ m) (t : ℕ) {α : GaloisField 2 m}
    (hα : IsPrimitiveRoot α (2 ^ m - 1)) :
    TauCeti.IsCyclicCode (binaryBCHCode hm t α) := by
  have : NeZero (2 ^ m - 1) := neZero_two_pow_sub_one hm
  exact Coding.isCyclicCode_bchCode (ZMod 2) hα (2 * t + 1) 1

/-- The degree of `bchGenPoly hm t α` equals the cardinality of the canonical BCH defining set
`Coding.bchDefiningSet 2 (2 ^ m - 1) (2 * t + 1) 1`. -/
theorem bchGenPoly_natDegree_eq_card_bchDefiningSet {m : ℕ} (hm : 1 ≤ m) (t : ℕ)
    {α : GaloisField 2 m} (hα : IsPrimitiveRoot α (2 ^ m - 1)) :
    (bchGenPoly hm t α).natDegree =
      #(Coding.bchDefiningSet 2 (2 ^ m - 1) (2 * t + 1) 1) := by
  have : NeZero (2 ^ m - 1) := neZero_two_pow_sub_one hm
  simpa [bchGenPoly_def] using Coding.natDegree_bchGenPoly (ZMod 2) hα (2 * t + 1) 1

/-- The $\mathbb{F}_2$-dimension of `binaryBCHCode hm t α` equals
$(2^m - 1) - \#\mathrm{bchDefiningSet}(2, 2^m - 1, 2t + 1, 1)$. -/
theorem finrank_binaryBCHCode {m : ℕ} (hm : 1 ≤ m) (t : ℕ) {α : GaloisField 2 m}
    (hα : IsPrimitiveRoot α (2 ^ m - 1)) :
    Module.finrank (ZMod 2) (binaryBCHCode hm t α) =
      (2 ^ m - 1) - #(Coding.bchDefiningSet 2 (2 ^ m - 1) (2 * t + 1) 1) := by
  have : NeZero (2 ^ m - 1) := neZero_two_pow_sub_one hm
  rw [binaryBCHCode_def]
  exact Coding.finrank_bchCode (ZMod 2) hα (2 * t + 1) 1

/-- Any two primitive $(2^m - 1)$-th roots of unity in $\mathrm{GaloisField}\ 2\ m$ define
permutation-equivalent narrow-sense binary BCH codes. -/
theorem isPermutationEquivalent_binaryBCHCode {m : ℕ} (hm : 1 ≤ m) (t : ℕ)
    {α β : GaloisField 2 m} (hα : IsPrimitiveRoot α (2 ^ m - 1))
    (hβ : IsPrimitiveRoot β (2 ^ m - 1)) :
    TauCeti.IsPermutationEquivalent (binaryBCHCode hm t α) (binaryBCHCode hm t β) := by
  have : NeZero (2 ^ m - 1) := neZero_two_pow_sub_one hm
  exact Coding.isPermutationEquivalent_bchCode (ZMod 2) hα hβ (2 * t + 1) 1

end BinaryBCHDefinitions

/-! ### General Dimension and Design-Distance Bounds -/

section GeneralBCHBounds

private lemma minpoly_sq_eq (m : ℕ) (x : GaloisField 2 m) :
    minpoly (ZMod 2) (x ^ 2) = minpoly (ZMod 2) x := by
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) (GaloisField 2 m)
  have hφ : φ x = x ^ 2 := by
    rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card]
  rw [← hφ, minpoly.algEquiv_eq]

private lemma minpoly_mul_two_pow_eq (m : ℕ) (x : GaloisField 2 m) :
    ∀ s : ℕ, minpoly (ZMod 2) (x ^ (2 ^ s)) = minpoly (ZMod 2) x
  | 0 => by simp
  | s + 1 => by
      rw [pow_succ, pow_mul, minpoly_sq_eq, minpoly_mul_two_pow_eq m x s]

private lemma exists_odd_lt_two_mul_and_two_pow (t : ℕ) :
    ∀ i : ℕ, 1 ≤ i → i ≤ 2 * t → ∃ r < t, ∃ s : ℕ, i = (2 * r + 1) * 2 ^ s := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi1 hi2
    by_cases hodd : i % 2 = 1
    · refine ⟨i / 2, by omega, 0, ?_⟩
      omega
    · have hhalf_pos : 1 ≤ i / 2 := by omega
      have hhalf_lt : i / 2 < i := by omega
      have hhalf_le : i / 2 ≤ 2 * t := by omega
      obtain ⟨r, hr, s, hs⟩ := ih (i / 2) hhalf_lt hhalf_pos hhalf_le
      refine ⟨r, hr, s + 1, ?_⟩
      calc
        i = 2 * (i / 2) := by omega
        _ = 2 * ((2 * r + 1) * 2 ^ s) := by rw [hs]
        _ = (2 * r + 1) * 2 ^ (s + 1) := by ring

/-- **BCH generator-polynomial degree bound**: for $m \ge 1$ and any $t \in \mathbb{N}$,
$\deg(g) \le m t$. -/
theorem bchGenPoly_natDegree_le {m : ℕ} (hm : 1 ≤ m) (t : ℕ) {α : GaloisField 2 m}
    (hα : IsPrimitiveRoot α (2 ^ m - 1)) :
    (bchGenPoly hm t α).natDegree ≤ m * t := by
  have : NeZero (2 ^ m - 1) := neZero_two_pow_sub_one hm
  let P : (ZMod 2)[X] := ∏ r ∈ Finset.range t, minpoly (ZMod 2) (α ^ (2 * r + 1))
  have hdvd : bchGenPoly hm t α ∣ P := by
    rw [bchGenPoly_def, Coding.bchGenPoly_eq_lcm (ZMod 2) hα (2 * t + 1) 1]
    refine Finset.lcm_dvd fun k hk ↦ ?_
    rw [Nat.add_sub_cancel, Finset.mem_range] at hk
    rw [zmod_cast_one_add_nat, pow_val_natCast_eq hα.pow_eq_one]
    obtain ⟨r, hr, s, hs⟩ := exists_odd_lt_two_mul_and_two_pow t (k + 1) (by omega) (by omega)
    rw [hs, pow_mul, minpoly_mul_two_pow_eq]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hr)
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun r _ ↦
      minpoly.monic (Algebra.IsIntegral.isIntegral _)
  have hdeg_le : (bchGenPoly hm t α).natDegree ≤ P.natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd hP_monic.ne_zero
  have hP_deg :
      P.natDegree = ∑ r ∈ Finset.range t, (minpoly (ZMod 2) (α ^ (2 * r + 1))).natDegree :=
    Polynomial.natDegree_prod_of_monic _ _ fun r _ ↦
      minpoly.monic (Algebra.IsIntegral.isIntegral _)
  calc
    (bchGenPoly hm t α).natDegree ≤ P.natDegree := hdeg_le
    _ = ∑ r ∈ Finset.range t, (minpoly (ZMod 2) (α ^ (2 * r + 1))).natDegree := hP_deg
    _ ≤ ∑ _r ∈ Finset.range t, m := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        have hmul := Module.finrank_mul_finrank (ZMod 2) ((ZMod 2)⟮α ^ (2 * r + 1)⟯)
          (GaloisField 2 m)
        rw [GaloisField.finrank 2 (by omega),
          IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (α ^ (2 * r + 1)))]
          at hmul
        exact Nat.le_of_dvd (by omega) ⟨_, hmul.symm⟩
    _ = m * t := by simp [mul_comm]

/-- **BCH dimension lower bound (`\label{sec:num-eval}`)**: for $m \ge 1$, $t \in \mathbb{N}$, and
a primitive $(2^m - 1)$-th root of unity $\alpha \in \mathrm{GaloisField}\ 2\ m$, the dimension
$k = \dim_{\mathbb{F}_2} \mathrm{BCH}(m, t; \alpha)$ satisfies $k \ge n - m t$ (both in $\mathbb{N}$
and without truncation in $\mathbb{Z}$). -/
theorem le_finrank_binaryBCHCode {m : ℕ} (hm : 1 ≤ m) (t : ℕ) {α : GaloisField 2 m}
    (hα : IsPrimitiveRoot α (2 ^ m - 1)) :
    (2 ^ m - 1) - m * t ≤ Module.finrank (ZMod 2) (binaryBCHCode hm t α) ∧
      ((2 ^ m - 1 : ℤ) - (m : ℤ) * (t : ℤ)) ≤
        (Module.finrank (ZMod 2) (binaryBCHCode hm t α) : ℤ) := by
  have : NeZero (2 ^ m - 1) := neZero_two_pow_sub_one hm
  have hfin := finrank_binaryBCHCode hm t hα
  have hdeg_eq := bchGenPoly_natDegree_eq_card_bchDefiningSet hm t hα
  have hdeg := bchGenPoly_natDegree_le hm t hα
  have hle_n : (bchGenPoly hm t α).natDegree ≤ 2 ^ m - 1 :=
    TauCeti.natDegree_le_of_dvd_X_pow_sub_one (bchGenPoly_dvd_X_pow_sub_one hm t hα)
  rw [← hdeg_eq] at hfin
  refine ⟨by omega, ?_⟩
  rw [hfin]
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
  have hcast : ((2 ^ m - 1 - (bchGenPoly hm t α).natDegree : ℕ) : ℤ) =
      (2 ^ m - 1 : ℤ) - ((bchGenPoly hm t α).natDegree : ℤ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rw [hcast]
  have hdeg_z : ((bchGenPoly hm t α).natDegree : ℤ) ≤ (m : ℤ) * (t : ℤ) := by exact_mod_cast hdeg
  linarith

/-- **BCH minimum-distance lower bound**: whenever `binaryBCHCode hm t α` has positive dimension
(equivalently $\deg(g) < 2^m - 1$), its minimum Hamming distance is at least $2t + 1$. -/
theorem bch_design_distance_le_hammingMinDist {m : ℕ} (hm : 1 ≤ m) (t : ℕ)
    {α : GaloisField 2 m} (hα : IsPrimitiveRoot α (2 ^ m - 1))
    (hdim : 0 < Module.finrank (ZMod 2) (binaryBCHCode hm t α)) :
    2 * t + 1 ≤
      (binaryBCHCode hm t α : Set (Fin (2 ^ m - 1) → ZMod 2)).hammingMinDist := by
  have : NeZero (2 ^ m - 1) := neZero_two_pow_sub_one hm
  have hne_bot : binaryBCHCode hm t α ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hdim
    omega
  exact Coding.bch_le_hammingMinDist_bchCode (ZMod 2) hα hne_bot

end GeneralBCHBounds

/-! ### Generator Matrices and $\ell_1$ Security Bounds for Binary BCH Codes -/

section BCHExtractorBounds

/-- Existence of a full-row-rank binary generator matrix for `binaryBCHCode hm t α`. -/
theorem exists_bch_generatorMatrix {m : ℕ} (hm : 1 ≤ m) (t : ℕ) (α : GaloisField 2 m) :
    ∃ G : Matrix (Fin (Module.finrank (ZMod 2) (binaryBCHCode hm t α)))
        (Fin (2 ^ m - 1)) (ZMod 2),
      G.rank = Module.finrank (ZMod 2) (binaryBCHCode hm t α) ∧
      G.generatedBy = binaryBCHCode hm t α := by
  obtain ⟨G, hgen, hli⟩ := TauCeti.LinearCode.exists_isGeneratorMatrix (binaryBCHCode hm t α)
  refine ⟨G, ?_, (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp hgen⟩
  exact hli.rank_matrix.trans (Fintype.card_fin _)

/-- Full-row-rank binary generator matrix for `binaryBCHCode hm t α`. -/
noncomputable def bchExtractorGenerator {m : ℕ} (hm : 1 ≤ m) (t : ℕ) (α : GaloisField 2 m) :
    Matrix (Fin (Module.finrank (ZMod 2) (binaryBCHCode hm t α)))
      (Fin (2 ^ m - 1)) (ZMod 2) :=
  Classical.choose (exists_bch_generatorMatrix hm t α)

/-- Definitional unfolding of `bchExtractorGenerator`. -/
lemma bchExtractorGenerator_def {m : ℕ} (hm : 1 ≤ m) (t : ℕ) (α : GaloisField 2 m) :
    bchExtractorGenerator hm t α = Classical.choose (exists_bch_generatorMatrix hm t α) := by
  rfl

/-- `bchExtractorGenerator hm t α` has full row rank equal to `finrank (binaryBCHCode hm t α)`. -/
@[simp]
theorem bchExtractorGenerator_rank {m : ℕ} (hm : 1 ≤ m) (t : ℕ) (α : GaloisField 2 m) :
    (bchExtractorGenerator hm t α).rank = Module.finrank (ZMod 2) (binaryBCHCode hm t α) :=
  (Classical.choose_spec (exists_bch_generatorMatrix hm t α)).1

/-- The row space of `bchExtractorGenerator hm t α` equals `binaryBCHCode hm t α`. -/
@[simp]
theorem bchExtractorGenerator_generatedBy {m : ℕ} (hm : 1 ≤ m) (t : ℕ) (α : GaloisField 2 m) :
    (bchExtractorGenerator hm t α).generatedBy = binaryBCHCode hm t α :=
  (Classical.choose_spec (exists_bch_generatorMatrix hm t α)).2

/-- **Two-sided $\ell_1$ security bounds for binary BCH extractors**: when
$k = \dim_{\mathbb{F}_2} \mathrm{BCH}(m, t; \alpha) > 0$ and $X_i \sim \mathrm{Bern}(q)$ are i.i.d.
with $|\mathrm{bias}(X_i)| = \delta \in (0, 1]$, `bchExtractorGenerator hm t α` satisfies the
two-sided $\ell_1$ security bounds and the minimum-distance polynomial upper bound
$W_G(\delta^2) - 1 \le (2^k - 1)(\delta^2)^d$. -/
theorem bchExtractorGenerator_l1_bounds {m : ℕ} (hm : 1 ≤ m) (t : ℕ) {α : GaloisField 2 m}
    (hα : IsPrimitiveRoot α (2 ^ m - 1))
    (hk : 0 < Module.finrank (ZMod 2) (binaryBCHCode hm t α))
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδ : |1 - 2 * q| = δ) :
    let G := bchExtractorGenerator hm t α
    let k := Module.finrank (ZMod 2) (binaryBCHCode hm t α)
    let d := (binaryBCHCode hm t α : Set (Fin (2 ^ m - 1) → ZMod 2)).hammingMinDist
    let P := outputDist G (iidBernoulliPMF (2 ^ m - 1) q hq0 hq1)
    let U := PMF.uniformFintype (Fin k → ZMod 2)
    (Polynomial.eval (δ ^ 2)
        ((G.generatedBy : Set (Fin (2 ^ m - 1) → ZMod 2)).weightPolynomial.map
          (Int.castRingHom ℝ)) - 1) /
      (Polynomial.eval δ
        ((G.generatedBy : Set (Fin (2 ^ m - 1) → ZMod 2)).weightPolynomial.map
          (Int.castRingHom ℝ)) - 1) ≤
      l1Norm (P.toProbDist - U.toProbDist) ∧
      l1Norm (P.toProbDist - U.toProbDist) ≤
        Real.sqrt
          (Polynomial.eval (δ ^ 2)
            ((G.generatedBy : Set (Fin (2 ^ m - 1) → ZMod 2)).weightPolynomial.map
              (Int.castRingHom ℝ)) - 1) ∧
      Polynomial.eval (δ ^ 2)
          ((G.generatedBy : Set (Fin (2 ^ m - 1) → ZMod 2)).weightPolynomial.map
            (Int.castRingHom ℝ)) - 1 ≤
        ((2 : ℝ) ^ k - 1) * (δ ^ 2) ^ (2 * t + 1) ∧
      2 * t + 1 ≤ d := by
  dsimp only
  let G := bchExtractorGenerator hm t α
  let k := Module.finrank (ZMod 2) (binaryBCHCode hm t α)
  have hrank : G.rank = k := bchExtractorGenerator_rank hm t α
  have hl1 := l1_bounds G hrank hk q hq0 hq1 hδ0 hδ
  have hd_bch := bch_design_distance_le_hammingMinDist hm t hα hk
  have hd_eq : Set.hammingMinDist (G.generatedBy : Set (Fin (2 ^ m - 1) → ZMod 2)) =
      (binaryBCHCode hm t α : Set (Fin (2 ^ m - 1) → ZMod 2)).hammingMinDist := by
    rw [bchExtractorGenerator_generatedBy]
  have hsq0 : 0 ≤ δ ^ 2 := sq_nonneg δ
  have hsq1 : δ ^ 2 ≤ 1 := by nlinarith
  have hupper_term := eval_weightPolynomial_sub_one_le_card_pred_mul_pow_minDist
    G.generatedBy.zero_mem hsq0 hsq1
  have hcard : (Nat.card (G.generatedBy : Set (Fin (2 ^ m - 1) → ZMod 2)) : ℝ) = (2 : ℝ) ^ k := by
    change (Nat.card G.generatedBy : ℝ) = (2 : ℝ) ^ k
    let _ : Fintype G.generatedBy := Fintype.ofFinite G.generatedBy
    have hnat : Nat.card G.generatedBy = 2 ^ k := by
      rw [Nat.card_eq_fintype_card, @Module.card_eq_pow_finrank (K := ZMod 2)
        (V := G.generatedBy), ZMod.card, Matrix.finrank_generatedBy G, hrank]
    exact_mod_cast hnat
  rw [hcard, hd_eq] at hupper_term
  have hpow_le : (δ ^ 2) ^ (binaryBCHCode hm t α : Set (Fin (2 ^ m - 1) → ZMod 2)).hammingMinDist ≤
      (δ ^ 2) ^ (2 * t + 1) := pow_le_pow_of_le_one hsq0 hsq1 hd_bch
  have hk_ge1 : (0 : ℝ) ≤ (2 : ℝ) ^ k - 1 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num); linarith
  exact ⟨hl1.1, hl1.2, hupper_term.trans (mul_le_mul_of_nonneg_left hpow_le hk_ge1), hd_bch⟩

end BCHExtractorBounds

/-! ### Section 4 Benchmark BCH Codes: $[127, 50, 27]$ and $[255, 47, 85]$ -/

section BenchmarkBCHCodes

set_option maxRecDepth 4096

private def cosetFinset (n m u : ℕ) : Finset ℕ :=
  (Finset.range m).image fun r ↦ (u * 2 ^ r) % n

private lemma mem_cosetFinset_of_mem_cosetFinset {n m u v x : ℕ}
    (hpow : 2 ^ m % n = 1) (hv_lt : v < n)
    (hxu : x ∈ cosetFinset n m u) (hxv : x ∈ cosetFinset n m v) :
    v ∈ cosetFinset n m u := by
  obtain ⟨r, hr, hru⟩ := Finset.mem_image.mp hxu
  obtain ⟨s, hs, hsv⟩ := Finset.mem_image.mp hxv
  rw [Finset.mem_range] at hr hs
  have hstep : ((v * 2 ^ s) % n * 2 ^ (m - s)) % n = v := by
    rw [Nat.mod_mul_mod, mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega),
      Nat.mul_mod, hpow, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hv_lt]
  have hrel : v = (u * 2 ^ (r + (m - s))) % n := by
    rw [← hstep, hsv, ← hru, Nat.mod_mul_mod, mul_assoc, ← pow_add]
  dsimp only [cosetFinset]
  rw [Finset.mem_image]
  by_cases hsr : s ≤ r
  · refine ⟨r - s, Finset.mem_range.mpr (by omega), ?_⟩
    rw [hrel]
    have hexp : r + (m - s) = (r - s) + m := by omega
    rw [hexp, pow_add, ← mul_assoc, Nat.mul_mod (u * 2 ^ (r - s)) (2 ^ m) n,
      hpow, mul_one, Nat.mod_mod]
  · refine ⟨r + (m - s), Finset.mem_range.mpr (by omega), hrel.symm⟩

private lemma card_biUnion_cosetFinset {n m : ℕ} (hpow : 2 ^ m % n = 1)
    (L : Finset ℕ) (hL_lt : ∀ u ∈ L, u < n)
    (hL_min : ∀ u ∈ L, ∀ r ∈ Finset.range m, u ≤ (u * 2 ^ r) % n) :
    (L.biUnion (cosetFinset n m)).card = ∑ u ∈ L, (cosetFinset n m u).card := by
  refine Finset.card_biUnion fun u hu v hv huv ↦ ?_
  change Disjoint (cosetFinset n m u) (cosetFinset n m v)
  rw [Finset.disjoint_left]
  intro x hxu hxv
  have hv_mem := mem_cosetFinset_of_mem_cosetFinset hpow (hL_lt v hv) hxu hxv
  have hu_mem := mem_cosetFinset_of_mem_cosetFinset hpow (hL_lt u hu) hxv hxu
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hv_mem
  obtain ⟨s, hs, hsu⟩ := Finset.mem_image.mp hu_mem
  have hle1 : u ≤ (u * 2 ^ r) % n := hL_min u hu r hr
  have hle2 : (u * 2 ^ r) % n ≤ u := by
    have h := hL_min ((u * 2 ^ r) % n) hv s hs
    rwa [hsu] at h
  exact huv (by omega)

private lemma bchDefiningSet_eq_biUnion_leaders {n m t : ℕ} [NeZero n]
    (hpow : 2 ^ m % n = 1) (L : Finset ℕ) (hL_sub : L ⊆ Finset.Icc 1 (2 * t))
    (hL_shift : ∀ i ∈ Finset.Icc 1 (2 * t), ∃ s ∈ Finset.range m, (i * 2 ^ s) % n ∈ L) :
    Coding.bchDefiningSet 2 n (2 * t + 1) 1 =
      (L.biUnion (cosetFinset n m)).image (fun e : ℕ ↦ (e : ZMod n)) := by
  ext x
  rw [Coding.mem_bchDefiningSet, Finset.mem_image]
  constructor
  · rintro ⟨k, hk, hx⟩
    rw [Nat.add_sub_cancel] at hk
    rw [zmod_cast_one_add_nat, ZMod.mem_cyclotomicCoset] at hx
    obtain ⟨r, rfl⟩ := hx
    obtain ⟨s, hs, hmem⟩ := hL_shift (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [Finset.mem_range] at hs
    have hrm : r % m < m := Nat.mod_lt r (by omega)
    have hpow2m : (2 : ZMod n) ^ m = 1 := by
      rw [← Nat.cast_ofNat, ← Nat.cast_pow, ← ZMod.natCast_mod, hpow, Nat.cast_one]
    have hr_mod : (2 : ZMod n) ^ r = (2 : ZMod n) ^ (r % m) := by
      conv_lhs => rw [← Nat.div_add_mod r m]
      rw [pow_add, pow_mul, hpow2m, one_pow, one_mul]
    by_cases hrs : s ≤ r % m
    · refine ⟨(((k + 1) * 2 ^ s) % n * 2 ^ (r % m - s)) % n,
        Finset.mem_biUnion.mpr ⟨_, hmem, Finset.mem_image.mpr
          ⟨r % m - s, Finset.mem_range.mpr (by omega), rfl⟩⟩, ?_⟩
      simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
        Nat.cast_ofNat]
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hrs, ← hr_mod]
    · refine ⟨(((k + 1) * 2 ^ s) % n * 2 ^ (r % m + m - s)) % n,
        Finset.mem_biUnion.mpr ⟨_, hmem, Finset.mem_image.mpr
          ⟨r % m + m - s, Finset.mem_range.mpr (by omega), rfl⟩⟩, ?_⟩
      have hexp : s + (r % m + m - s) = r % m + m := by omega
      simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
        Nat.cast_ofNat]
      rw [mul_assoc, ← pow_add, hexp, pow_add, hpow2m, mul_one, ← hr_mod]
  · rintro ⟨e, he, rfl⟩
    obtain ⟨u, hu, he_u⟩ := Finset.mem_biUnion.mp he
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp he_u
    obtain ⟨hu1, hu2⟩ := Finset.mem_Icc.mp (hL_sub hu)
    refine ⟨u - 1, by omega, ?_⟩
    rw [zmod_cast_one_add_nat, Nat.sub_add_cancel hu1, ZMod.mem_cyclotomicCoset]
    refine ⟨r, ?_⟩
    simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

private lemma card_bchDefiningSet_eq {n m t : ℕ} [NeZero n] (hn_pos : 0 < n)
    (hpow : 2 ^ m % n = 1) (L : Finset ℕ) (hL_sub : L ⊆ Finset.Icc 1 (2 * t))
    (hL_shift : ∀ i ∈ Finset.Icc 1 (2 * t), ∃ s ∈ Finset.range m, (i * 2 ^ s) % n ∈ L)
    (hL_lt : ∀ u ∈ L, u < n)
    (hL_min : ∀ u ∈ L, ∀ r ∈ Finset.range m, u ≤ (u * 2 ^ r) % n) :
    #(Coding.bchDefiningSet 2 n (2 * t + 1) 1) = ∑ u ∈ L, (cosetFinset n m u).card := by
  rw [bchDefiningSet_eq_biUnion_leaders hpow L hL_sub hL_shift, Finset.card_image_of_injOn,
    card_biUnion_cosetFinset hpow L hL_lt hL_min]
  intro a ha b hb hab
  obtain ⟨u, _, ha_u⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ha_u
  obtain ⟨v, _, hb_v⟩ := Finset.mem_biUnion.mp hb
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hb_v
  have hval := congrArg ZMod.val hab
  rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hn_pos),
    ZMod.val_natCast_of_lt (Nat.mod_lt _ hn_pos)] at hval

private def leaders127 : Finset ℕ := {1, 3, 5, 7, 9, 11, 13, 15, 19, 21, 23}

private lemma card_bchDefiningSet_seven_thirteen :
    #(Coding.bchDefiningSet 2 127 27 1) = 77 := by
  have heq := card_bchDefiningSet_eq (n := 127) (m := 7) (t := 13) (by norm_num) (by norm_num)
    leaders127 (by decide) (by decide) (by decide) (by decide)
  rw [heq]
  decide

private def leaders255 : Finset ℕ :=
  {1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31,
   37, 39, 43, 45, 47, 51, 53, 55, 59, 61, 63}

private lemma card_bchDefiningSet_eight_fortytwo :
    #(Coding.bchDefiningSet 2 255 85 1) = 208 := by
  have heq := card_bchDefiningSet_eq (n := 255) (m := 8) (t := 42) (by norm_num) (by norm_num)
    leaders255 (by decide) (by decide) (by decide) (by decide)
  rw [heq]
  decide

private noncomputable def polyOfNat : ℕ → (ZMod 2)[X]
  | 0 => 0
  | k + 1 => Polynomial.C (((k + 1) % 2 : ℕ) : ZMod 2) + Polynomial.X * polyOfNat ((k + 1) / 2)
termination_by k => k

private lemma polyOfNat_zero : polyOfNat 0 = 0 := by rw [polyOfNat]

private lemma polyOfNat_eq (k : ℕ) :
    polyOfNat k = Polynomial.C ((k % 2 : ℕ) : ZMod 2) + Polynomial.X * polyOfNat (k / 2) := by
  cases k with
  | zero => simp [polyOfNat_zero]
  | succ k => rw [polyOfNat]

private lemma polyOfNat_two_mul (a : ℕ) : polyOfNat (2 * a) = Polynomial.X * polyOfNat a := by
  rw [polyOfNat_eq (2 * a)]; simp

private lemma polyOfNat_two_mul_add_one (a : ℕ) :
    polyOfNat (2 * a + 1) = 1 + Polynomial.X * polyOfNat a := by
  rw [polyOfNat_eq (2 * a + 1), show (2 * a + 1) % 2 = 1 by omega,
    show (2 * a + 1) / 2 = a by omega]
  simp

private lemma coeff_polyOfNat (k j : ℕ) :
    (polyOfNat k).coeff j = if k.testBit j then (1 : ZMod 2) else 0 := by
  induction k using Nat.strong_induction_on generalizing j with
  | ind k ih =>
    cases k with
    | zero => rw [polyOfNat_zero]; simp
    | succ k =>
      rw [polyOfNat]
      cases j with
      | zero =>
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero,
          add_zero, Nat.testBit_zero]
        rcases Nat.mod_two_eq_zero_or_one (k + 1) with h0 | h1
        · simp [h0]
        · simp [h1]
      | succ j =>
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add, Polynomial.coeff_X_mul,
          Nat.testBit_succ]
        exact ih ((k + 1) / 2) (Nat.div_lt_self (Nat.succ_pos k) (by norm_num)) j

private lemma xor_div_two (a b : ℕ) : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [← Nat.testBit_succ, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ]

private lemma zmod_two_mod_two_add (a b : ℕ) :
    (((a ^^^ b) % 2 : ℕ) : ZMod 2) = ((a % 2 : ℕ) : ZMod 2) + ((b % 2 : ℕ) : ZMod 2) := by
  rw [Nat.xor_mod_two_eq, Nat.add_mod]
  have ha : a % 2 < 2 := Nat.mod_lt a (by norm_num)
  have hb : b % 2 < 2 := Nat.mod_lt b (by norm_num)
  interval_cases a % 2 <;> interval_cases b % 2 <;> decide

private lemma polyOfNat_xor (a b : ℕ) : polyOfNat (a ^^^ b) = polyOfNat a + polyOfNat b := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    by_cases ha : a = 0
    · subst ha; simp [polyOfNat_zero]
    · rw [polyOfNat_eq (a ^^^ b), polyOfNat_eq a, polyOfNat_eq b, xor_div_two,
        ih (a / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by norm_num)) (b / 2),
        zmod_two_mod_two_add, map_add]; ring

private lemma polyOfNat_two_pow_add (k : ℕ) :
    ∀ y < 2 ^ k, polyOfNat (2 ^ k + y) = Polynomial.X ^ k + polyOfNat y := by
  induction k with
  | zero =>
    intro y hy; obtain rfl : y = 0 := by omega
    rw [pow_zero, add_zero, polyOfNat_eq 1, polyOfNat_zero]; simp
  | succ k ih =>
    intro y hy
    have hhalf : y / 2 < 2 ^ k := by omega
    by_cases heven : y % 2 = 0
    · rw [show 2 ^ (k + 1) + y = 2 * (2 ^ k + y / 2) by omega, polyOfNat_two_mul,
        ih (y / 2) hhalf, mul_add, ← pow_succ', ← polyOfNat_two_mul, show 2 * (y / 2) = y by omega]
    · rw [show 2 ^ (k + 1) + y = 2 * (2 ^ k + y / 2) + 1 by omega, polyOfNat_two_mul_add_one,
        ih (y / 2) hhalf]
      conv_rhs => rw [show y = 2 * (y / 2) + 1 by omega, polyOfNat_two_mul_add_one]
      rw [mul_add, ← pow_succ']; ring

private def gf7Step (x : ℕ) : ℕ :=
  if x < 64 then 2 * x
  else if (2 * x - 128) % 4 = 0 then (2 * x - 128) + 3 else (2 * x - 128) - 1

private lemma gf7Step_lt {x : ℕ} (hx : x < 128) : gf7Step x < 128 := by
  dsimp only [gf7Step]; split_ifs <;> omega

private lemma aeval_gf7Step {α₀ : GaloisField 2 7} (hα₀ : α₀ ^ 7 + α₀ + 1 = 0)
    {x : ℕ} (hx_lt : x < 128) :
    aeval α₀ (polyOfNat (gf7Step x)) = α₀ * aeval α₀ (polyOfNat x) := by
  have h2 : (2 : GaloisField 2 7) = 0 := CharP.cast_eq_zero (GaloisField 2 7) 2
  have hchar : α₀ + α₀ = 0 := by linear_combination α₀ * h2
  have hpow7 : α₀ ^ 7 = α₀ + 1 := by linear_combination hα₀ - hchar - h2
  dsimp only [gf7Step]
  split_ifs with hx hmod
  · rw [polyOfNat_two_mul, map_mul, aeval_X]
  · obtain ⟨z, hz⟩ : ∃ z, x = 64 + 2 * z := ⟨(x - 64) / 2, by omega⟩
    rw [show (2 * x - 128) + 3 = 2 * (2 * z + 1) + 1 by omega, polyOfNat_two_mul_add_one,
      polyOfNat_two_mul_add_one, show x = 2 ^ 6 + 2 * z by omega,
      polyOfNat_two_pow_add 6 (2 * z) (by omega), polyOfNat_two_mul]
    simp only [map_add, map_mul, map_pow, map_one, aeval_X]
    calc 1 + α₀ * (1 + α₀ * aeval α₀ (polyOfNat z))
        = (α₀ + 1) + α₀ ^ 2 * aeval α₀ (polyOfNat z) := by ring
      _ = α₀ ^ 7 + α₀ ^ 2 * aeval α₀ (polyOfNat z) := by rw [hpow7]
      _ = α₀ * (α₀ ^ 6 + α₀ * aeval α₀ (polyOfNat z)) := by ring
  · obtain ⟨z, hz⟩ : ∃ z, x = 64 + (2 * z + 1) := ⟨(x - 64) / 2, by omega⟩
    rw [show (2 * x - 128) - 1 = 2 * (2 * z) + 1 by omega, polyOfNat_two_mul_add_one,
      polyOfNat_two_mul, show x = 2 ^ 6 + (2 * z + 1) by omega,
      polyOfNat_two_pow_add 6 (2 * z + 1) (by omega), polyOfNat_two_mul_add_one]
    simp only [map_add, map_mul, map_pow, map_one, aeval_X]
    calc 1 + α₀ * (α₀ * aeval α₀ (polyOfNat z))
        = (α₀ + 1) + α₀ + α₀ ^ 2 * aeval α₀ (polyOfNat z) := by
          rw [show (α₀ + 1) + α₀ = (α₀ + α₀) + 1 by ring, hchar, zero_add]; ring
      _ = α₀ ^ 7 + α₀ + α₀ ^ 2 * aeval α₀ (polyOfNat z) := by rw [hpow7]
      _ = α₀ * (α₀ ^ 6 + (1 + α₀ * aeval α₀ (polyOfNat z))) := by ring

private lemma mod_two_pow_succ (a k : ℕ) :
    a % 2 ^ (k + 1) = 2 * ((a / 2) % 2 ^ k) + a % 2 := by
  have ha : a = 2 * (a / 2) + a % 2 := (Nat.div_add_mod a 2).symm
  have hq : a / 2 = 2 ^ k * ((a / 2) / 2 ^ k) + (a / 2) % 2 ^ k :=
    (Nat.div_add_mod (a / 2) (2 ^ k)).symm
  have hlt1 : (a / 2) % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
  have hlt2 : a % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hsum : a = (2 * ((a / 2) % 2 ^ k) + a % 2) + 2 ^ (k + 1) * ((a / 2) / 2 ^ k) := by
    conv_lhs => rw [ha, hq]
    rw [pow_succ]; ring
  nth_rw 1 [hsum]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by rw [pow_succ']; omega)]

private def gf7MulRec : ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ → ℕ)
    (fun _ acc _ ↦ acc)
    (fun _ ih a acc b ↦ ih (a / 2) (if a % 2 = 1 then acc ^^^ b else acc) (gf7Step b))

private lemma gf7MulRec_lt :
    ∀ (k a acc b : ℕ), acc < 128 → b < 128 → gf7MulRec k a acc b < 128
  | 0, _, acc, _, hacc, _ => hacc
  | k + 1, a, acc, b, hacc, hb => by
      change gf7MulRec k (a / 2) (if a % 2 = 1 then acc ^^^ b else acc) (gf7Step b) < 128
      refine gf7MulRec_lt k (a / 2) _ (gf7Step b) ?_ (gf7Step_lt hb)
      split_ifs
      · exact Nat.xor_lt_two_pow (n := 7) hacc hb
      · exact hacc

private lemma aeval_gf7MulRec {α₀ : GaloisField 2 7} (hα₀ : α₀ ^ 7 + α₀ + 1 = 0) :
    ∀ (k a acc b : ℕ), b < 128 →
      aeval α₀ (polyOfNat (gf7MulRec k a acc b)) =
        aeval α₀ (polyOfNat acc) +
          aeval α₀ (polyOfNat (a % 2 ^ k)) * aeval α₀ (polyOfNat b)
  | 0, a, acc, b, _ => by simp [gf7MulRec, Nat.mod_one, polyOfNat_zero]
  | k + 1, a, acc, b, hb => by
      change aeval α₀ (polyOfNat (gf7MulRec k (a / 2)
        (if a % 2 = 1 then acc ^^^ b else acc) (gf7Step b))) = _
      rw [aeval_gf7MulRec hα₀ k (a / 2) _ (gf7Step b) (gf7Step_lt hb), aeval_gf7Step hα₀ hb]
      rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
      · rw [h0, ite_eq_right (by decide), mod_two_pow_succ, h0, add_zero, polyOfNat_two_mul]
        simp only [map_mul, aeval_X]; ring
      · rw [mod_two_pow_succ, h1]
        simp only [↓reduceIte, polyOfNat_xor, map_add, polyOfNat_two_mul_add_one, map_one,
          map_mul, aeval_X]; ring

private def gf7Mul (a b : ℕ) : ℕ := gf7MulRec 7 a 0 b

private lemma gf7Mul_lt {a b : ℕ} (hb : b < 128) : gf7Mul a b < 128 :=
  gf7MulRec_lt 7 a 0 b (by norm_num) hb

private lemma aeval_gf7Mul {α₀ : GaloisField 2 7} (hα₀ : α₀ ^ 7 + α₀ + 1 = 0)
    {a b : ℕ} (ha : a < 128) (hb : b < 128) :
    aeval α₀ (polyOfNat (gf7Mul a b)) = aeval α₀ (polyOfNat a) * aeval α₀ (polyOfNat b) := by
  rw [gf7Mul, aeval_gf7MulRec hα₀ 7 a 0 b hb, polyOfNat_zero, map_zero, zero_add,
    show (2 : ℕ) ^ 7 = 128 by norm_num, Nat.mod_eq_of_lt ha]

private def gf7Pow (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => gf7Mul a (gf7Pow a k)

private lemma gf7Pow_lt {a : ℕ} : ∀ k : ℕ, gf7Pow a k < 128
  | 0 => by norm_num [gf7Pow]
  | k + 1 => gf7Mul_lt (gf7Pow_lt k)

private lemma aeval_gf7Pow {α₀ : GaloisField 2 7} (hα₀ : α₀ ^ 7 + α₀ + 1 = 0)
    {a : ℕ} (ha : a < 128) :
    ∀ k : ℕ, aeval α₀ (polyOfNat (gf7Pow a k)) = (aeval α₀ (polyOfNat a)) ^ k
  | 0 => by rw [gf7Pow, polyOfNat_eq 1, polyOfNat_zero]; simp
  | k + 1 => by rw [gf7Pow, aeval_gf7Mul hα₀ ha (gf7Pow_lt k), aeval_gf7Pow hα₀ ha k, pow_succ']

private def gf7Pow32 (x : ℕ) : ℕ :=
  let x2 := gf7Mul x x; let x4 := gf7Mul x2 x2; let x8 := gf7Mul x4 x4
  let x16 := gf7Mul x8 x8; gf7Mul x16 x16

private lemma gf7Pow32_lt {x : ℕ} (hx : x < 128) : gf7Pow32 x < 128 :=
  gf7Mul_lt (gf7Mul_lt (gf7Mul_lt (gf7Mul_lt (gf7Mul_lt hx))))

private lemma aeval_gf7Pow32 {α₀ : GaloisField 2 7} (hα₀ : α₀ ^ 7 + α₀ + 1 = 0)
    {x : ℕ} (hx : x < 128) :
    aeval α₀ (polyOfNat (gf7Pow32 x)) = (aeval α₀ (polyOfNat x)) ^ 32 := by
  set x2 := gf7Mul x x; set x4 := gf7Mul x2 x2
  set x8 := gf7Mul x4 x4; set x16 := gf7Mul x8 x8
  have hx2 : x2 < 128 := gf7Mul_lt hx
  have hx4 : x4 < 128 := gf7Mul_lt hx2
  have hx8 : x8 < 128 := gf7Mul_lt hx4
  have hx16 : x16 < 128 := gf7Mul_lt hx8
  change aeval α₀ (polyOfNat (gf7Mul x16 x16)) = _
  rw [aeval_gf7Mul hα₀ hx16 hx16, aeval_gf7Mul hα₀ hx8 hx8, aeval_gf7Mul hα₀ hx4 hx4,
    aeval_gf7Mul hα₀ hx2 hx2, aeval_gf7Mul hα₀ hx hx]; ring

private def gf7EvalRec (x : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ → ℕ)
    (fun _ acc _ ↦ acc)
    (fun _ ih m acc pw ↦ ih (m / 2) (if m % 2 = 1 then acc ^^^ pw else acc) (gf7Mul x pw))

private lemma gf7EvalRec_lt (x : ℕ) :
    ∀ (k m acc pw : ℕ), acc < 128 → pw < 128 → gf7EvalRec x k m acc pw < 128
  | 0, _, acc, _, hacc, _ => hacc
  | k + 1, m, acc, pw, hacc, hpw => by
      change gf7EvalRec x k (m / 2) (if m % 2 = 1 then acc ^^^ pw else acc) (gf7Mul x pw) < 128
      refine gf7EvalRec_lt x k (m / 2) _ (gf7Mul x pw) ?_ (gf7Mul_lt hpw)
      split_ifs
      · exact Nat.xor_lt_two_pow (n := 7) hacc hpw
      · exact hacc

private lemma aeval_gf7EvalRec {α₀ : GaloisField 2 7} (hα₀ : α₀ ^ 7 + α₀ + 1 = 0)
    {x : ℕ} (hx : x < 128) :
    ∀ (k m acc pw : ℕ), m < 2 ^ k → pw < 128 →
      aeval α₀ (polyOfNat (gf7EvalRec x k m acc pw)) =
        aeval α₀ (polyOfNat acc) +
          aeval (aeval α₀ (polyOfNat x)) (polyOfNat m) * aeval α₀ (polyOfNat pw)
  | 0, m, acc, pw, hm, _ => by
      have hm0 : m = 0 := by omega
      subst hm0; simp [gf7EvalRec, polyOfNat_zero]
  | k + 1, m, acc, pw, hm, hpw => by
      change aeval α₀ (polyOfNat (gf7EvalRec x k (m / 2)
        (if m % 2 = 1 then acc ^^^ pw else acc) (gf7Mul x pw))) = _
      rw [aeval_gf7EvalRec hα₀ hx k (m / 2) _ (gf7Mul x pw) (by omega) (gf7Mul_lt hpw),
        aeval_gf7Mul hα₀ hx hpw]
      rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
      · rw [h0, ite_eq_right (by decide)]
        conv_rhs => rw [polyOfNat_eq m, h0]
        simp only [Nat.cast_zero, map_zero, zero_add, map_mul, aeval_X]; ring
      · rw [h1]
        simp only [↓reduceIte, polyOfNat_xor, map_add]
        conv_rhs => rw [polyOfNat_eq m, h1]
        simp only [Nat.cast_one, map_add, map_one, map_mul, aeval_X]; ring

private def gf7EvalAux (k m x : ℕ) : ℕ := gf7EvalRec x k m 0 1

private lemma gf7EvalAux_lt (k m x : ℕ) : gf7EvalAux k m x < 128 :=
  gf7EvalRec_lt x k m 0 1 (by norm_num) (by norm_num)

private lemma aeval_gf7EvalAux {α₀ : GaloisField 2 7} (hα₀ : α₀ ^ 7 + α₀ + 1 = 0)
    (k m : ℕ) {x : ℕ} (hx : x < 128) (hm : m < 2 ^ k) :
    aeval α₀ (polyOfNat (gf7EvalAux k m x)) =
      aeval (aeval α₀ (polyOfNat x)) (polyOfNat m) := by
  rw [gf7EvalAux, aeval_gf7EvalRec hα₀ hx k m 0 1 hm (by norm_num), polyOfNat_zero,
    polyOfNat_eq 1, polyOfNat_zero]; simp

private lemma polyOfNat_mod_add_div (k m : ℕ) :
    polyOfNat m = polyOfNat (m % 2 ^ k) + Polynomial.X ^ k * polyOfNat (m / 2 ^ k) := by
  induction k generalizing m with
  | zero => simp only [pow_zero, Nat.mod_one, polyOfNat_zero, zero_add, Nat.div_one, one_mul]
  | succ k ih =>
    have hdiv : m / 2 ^ (k + 1) = (m / 2) / 2 ^ k := by rw [Nat.div_div_eq_div_mul, ← pow_succ']
    rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
    · conv_lhs => rw [polyOfNat_eq m, h0]
      rw [mod_two_pow_succ, h0, add_zero, polyOfNat_two_mul, ih (m / 2), hdiv]
      simp only [Nat.cast_zero, map_zero, zero_add, mul_add, pow_succ']; ring
    · conv_lhs => rw [polyOfNat_eq m, h1]
      rw [mod_two_pow_succ, h1, polyOfNat_two_mul_add_one, ih (m / 2), hdiv]
      simp only [Nat.cast_one, map_one, mul_add, pow_succ']; ring

private def gf7Eval128 (m x : ℕ) : ℕ :=
  let x32 := gf7Pow32 x
  gf7EvalAux 32 (m % 2 ^ 32) x ^^^ gf7Mul x32
    (gf7EvalAux 32 ((m / 2 ^ 32) % 2 ^ 32) x ^^^ gf7Mul x32
      (gf7EvalAux 32 ((m / 2 ^ 64) % 2 ^ 32) x ^^^ gf7Mul x32 (gf7EvalAux 32 (m / 2 ^ 96) x)))

private lemma aeval_gf7Eval128 {α₀ : GaloisField 2 7} (hα₀ : α₀ ^ 7 + α₀ + 1 = 0)
    (m : ℕ) {x : ℕ} (hx : x < 128) (hm : m < 2 ^ 128) :
    aeval α₀ (polyOfNat (gf7Eval128 m x)) =
      aeval (aeval α₀ (polyOfNat x)) (polyOfNat m) := by
  dsimp only [gf7Eval128]
  have hd1 : m / 2 ^ 64 = (m / 2 ^ 32) / 2 ^ 32 := by rw [Nat.div_div_eq_div_mul, ← pow_add]
  have hd2 : m / 2 ^ 96 = (m / 2 ^ 64) / 2 ^ 32 := by rw [Nat.div_div_eq_div_mul, ← pow_add]
  have hlt2 : gf7EvalAux 32 ((m / 2 ^ 64) % 2 ^ 32) x ^^^
      gf7Mul (gf7Pow32 x) (gf7EvalAux 32 (m / 2 ^ 96) x) < 128 :=
    Nat.xor_lt_two_pow (n := 7) (gf7EvalAux_lt _ _ _) (gf7Mul_lt (gf7EvalAux_lt _ _ _))
  have hlt1 : gf7EvalAux 32 ((m / 2 ^ 32) % 2 ^ 32) x ^^^
      gf7Mul (gf7Pow32 x) (gf7EvalAux 32 ((m / 2 ^ 64) % 2 ^ 32) x ^^^
        gf7Mul (gf7Pow32 x) (gf7EvalAux 32 (m / 2 ^ 96) x)) < 128 :=
    Nat.xor_lt_two_pow (n := 7) (gf7EvalAux_lt _ _ _) (gf7Mul_lt hlt2)
  rw [polyOfNat_xor, map_add, aeval_gf7Mul hα₀ (gf7Pow32_lt hx) hlt1,
    polyOfNat_xor, map_add, aeval_gf7Mul hα₀ (gf7Pow32_lt hx) hlt2,
    polyOfNat_xor, map_add, aeval_gf7Mul hα₀ (gf7Pow32_lt hx) (gf7EvalAux_lt _ _ _),
    aeval_gf7Pow32 hα₀ hx, aeval_gf7EvalAux hα₀ 32 _ hx (Nat.mod_lt _ (by positivity)),
    aeval_gf7EvalAux hα₀ 32 _ hx (Nat.mod_lt _ (by positivity)),
    aeval_gf7EvalAux hα₀ 32 _ hx (Nat.mod_lt _ (by positivity)),
    aeval_gf7EvalAux hα₀ 32 _ hx (Nat.div_lt_of_lt_mul (by omega))]
  conv_rhs =>
    rw [polyOfNat_mod_add_div 32 m, polyOfNat_mod_add_div 32 (m / 2 ^ 32), ← hd1,
      polyOfNat_mod_add_div 32 (m / 2 ^ 64), ← hd2]
  simp only [map_add, map_mul, map_pow, aeval_X]

private lemma exists_root_primitive_127 :
    ∃ α₀ : GaloisField 2 7, IsPrimitiveRoot α₀ 127 ∧ α₀ ^ 7 + α₀ + 1 = 0 := by
  let p : (ZMod 2)[X] := X ^ 7 + X + 1
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  have hsq : ∀ {A B : (ZMod 2)[X]}, p ∣ A - B → p ∣ A ^ 2 - B ^ 2 := fun {A B} h ↦ by
    rw [show A ^ 2 - B ^ 2 = (A - B) * (A + B) by ring]; exact dvd_mul_of_dvd_left h _
  have h7 : p ∣ X ^ 7 - (X + 1) := by
    rw [show X ^ 7 - (X + 1) = p - (X + 1) * (2 : (ZMod 2)[X]) by dsimp [p]; ring, h2]; simp
  have h8 : p ∣ X ^ 8 - (X ^ 2 + X) := by
    rw [show (X : (ZMod 2)[X]) ^ 8 - (X ^ 2 + X) = X * (X ^ 7 - (X + 1)) by ring]
    exact dvd_mul_of_dvd_right h7 X
  have h16 : p ∣ X ^ 16 - (X ^ 4 + X ^ 2) := by
    rw [show X ^ 16 - (X ^ 4 + X ^ 2) = ((X ^ 8) ^ 2 - (X ^ 2 + X) ^ 2) +
      (X ^ 3) * (2 : (ZMod 2)[X]) by ring, h2, mul_zero, add_zero]; exact hsq h8
  have h32 : p ∣ X ^ 32 - (X ^ 4 + X ^ 2 + X) := by
    rw [show X ^ 32 - (X ^ 4 + X ^ 2 + X) = ((X ^ 16) ^ 2 - (X ^ 4 + X ^ 2) ^ 2) +
      (X ^ 8 - (X ^ 2 + X)) + (X ^ 6) * (2 : (ZMod 2)[X]) by ring, h2, mul_zero, add_zero]
    exact dvd_add (hsq h16) h8
  have h64 : p ∣ X ^ 64 - (X ^ 4 + X) := by
    rw [show X ^ 64 - (X ^ 4 + X) = ((X ^ 32) ^ 2 - (X ^ 4 + X ^ 2 + X) ^ 2) +
      (X ^ 8 - (X ^ 2 + X)) + (X ^ 6 + X ^ 5 + X ^ 3 + X ^ 2) * (2 : (ZMod 2)[X]) by ring,
      h2, mul_zero, add_zero]; exact dvd_add (hsq h32) h8
  have hdvd128 : p ∣ X ^ (2 ^ 7 : ℕ) - X := by
    have h128 : p ∣ X ^ 128 - X := by
      rw [show X ^ 128 - X = ((X ^ 64) ^ 2 - (X ^ 4 + X) ^ 2) + (X ^ 8 - (X ^ 2 + X)) +
        (X ^ 5 + X ^ 2) * (2 : (ZMod 2)[X]) by ring, h2, mul_zero, add_zero]
      exact dvd_add (hsq h64) h8
    simpa using h128
  have hdvd127 : p ∣ X ^ 127 - 1 :=
    IsCoprime.dvd_of_dvd_mul_left ⟨1, -(X ^ 6 + 1), by dsimp [p]; ring⟩ (by
      rw [show (X : (ZMod 2)[X]) * (X ^ 127 - 1) = X ^ (2 ^ 7 : ℕ) - X by ring]; exact hdvd128)
  have hp_deg : p.natDegree = 7 := by
    dsimp [p]; rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by compute_degree!)]
    simp
  have hsplits128 :
      Splits ((X ^ (2 ^ 7 : ℕ) - X : (ZMod 2)[X]).map (algebraMap (ZMod 2) (GaloisField 2 7))) := by
    have h := FiniteField.splits_X_pow_nat_card_sub_X (p := 2) (K := GaloisField 2 7)
    rwa [GaloisField.card 2 7 (by norm_num)] at h
  have hsplits : Splits (p.map (algebraMap (ZMod 2) (GaloisField 2 7))) :=
    Polynomial.Splits.of_dvd hsplits128
      (map_ne_zero (X_pow_sub_X_ne_zero (by norm_num : 1 < 2 ^ 7))) (Polynomial.map_dvd _ hdvd128)
  have hdeg_map : (p.map (algebraMap (ZMod 2) (GaloisField 2 7))).degree ≠ 0 := by
    rw [Polynomial.degree_map, Polynomial.degree_eq_natDegree (by
      intro hp0; rw [hp0, Polynomial.natDegree_zero] at hp_deg; omega), hp_deg]; simp
  obtain ⟨α₀, hα₀_root⟩ := hsplits.exists_eval_eq_zero hdeg_map
  rw [Polynomial.eval_map, ← Polynomial.aeval_def] at hα₀_root
  have hα₀_eq : α₀ ^ 7 + α₀ + 1 = 0 := by simpa [p, add_assoc] using hα₀_root
  have hα₀_127 : α₀ ^ 127 = 1 := by
    simpa [sub_eq_zero] using aeval_eq_zero_of_dvd_aeval_eq_zero hdvd127 hα₀_root
  have hα₀_ne1 : α₀ ≠ 1 := fun h1 ↦ by
    rw [h1] at hα₀_eq; have h2' : (2 : GaloisField 2 7) = 0 := CharP.cast_eq_zero _ 2
    exact one_ne_zero (by linear_combination hα₀_eq - h2')
  have hord : orderOf α₀ = 127 :=
    ((by decide : Nat.Prime 127).eq_one_or_self_of_dvd _
      (orderOf_dvd_of_pow_eq_one hα₀_127)).resolve_left
      fun h1 ↦ hα₀_ne1 (by simpa [h1] using pow_orderOf_eq_one α₀)
  refine ⟨α₀, ?_, hα₀_eq⟩
  rw [IsPrimitiveRoot.iff_def]
  exact ⟨hα₀_127, fun l hl ↦ hord ▸ orderOf_dvd_of_pow_eq_one hl⟩

private lemma aeval_pow_two_pow_eq_zero_iff (m : ℕ) (f : (ZMod 2)[X]) (y : GaloisField 2 m) :
    ∀ s : ℕ, aeval (y ^ (2 ^ s)) f = 0 ↔ aeval y f = 0
  | 0 => by simp
  | s + 1 => by
      let φ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) (GaloisField 2 m)
      have hφ : ∀ z : GaloisField 2 m, φ z = z ^ 2 := fun z ↦ by
        rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card]
      have hstep : aeval (y ^ (2 ^ (s + 1))) f = φ (aeval (y ^ (2 ^ s)) f) := by
        rw [pow_succ, pow_mul, ← hφ, Polynomial.aeval_algHom_apply]
      rw [hstep, map_eq_zero_iff φ φ.injective, aeval_pow_two_pow_eq_zero_iff m f y s]

private abbrev cNat127 : ℕ := 0xc1203403804a24151889145

private lemma cNat127_eval_leaders :
    ∀ u ∈ leaders127, gf7Eval128 cNat127 (gf7Pow 2 u) = 0 := by
  have hvals : ∀ x ∈ ({2, 8, 32, 3, 12, 48, 67, 10, 35, 15, 60} : Finset ℕ),
      gf7Eval128 cNat127 x = 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide⟩
  exact fun u hu ↦ hvals _ ((by decide : ∀ u ∈ leaders127,
    gf7Pow 2 u ∈ ({2, 8, 32, 3, 12, 48, 67, 10, 35, 15, 60} : Finset ℕ)) u hu)

private lemma cNat127_popcount :
    ((Finset.range 127).filter fun j ↦ cNat127.testBit j = true).card = 27 := by
  decide

private lemma minDist_bch_127_50_27_exists :
    ∃ α₀ : GaloisField 2 7, IsPrimitiveRoot α₀ 127 ∧
      (binaryBCHCode (by decide : 1 ≤ 7) 13 α₀ :
        Set (Fin (2 ^ 7 - 1) → ZMod 2)).hammingMinDist = 27 := by
  have hm : 1 ≤ 7 := by decide
  obtain ⟨α₀, hα₀, hα₀_eq⟩ := exists_root_primitive_127
  have hα₀' : IsPrimitiveRoot α₀ (2 ^ 7 - 1) := by simpa using hα₀
  refine ⟨α₀, hα₀, ?_⟩
  have hcard77 : #(Coding.bchDefiningSet 2 (2 ^ 7 - 1) (2 * 13 + 1) 1) = 77 :=
    card_bchDefiningSet_seven_thirteen
  have hdim50 : Module.finrank (ZMod 2) (binaryBCHCode hm 13 α₀) = 50 := by
    rw [finrank_binaryBCHCode hm 13 hα₀', hcard77]
    norm_num
  have hge27 : 27 ≤ (binaryBCHCode hm 13 α₀ : Set (Fin (2 ^ 7 - 1) → ZMod 2)).hammingMinDist := by
    simpa using bch_design_distance_le_hammingMinDist hm 13 hα₀' (by omega)
  let v : Fin (2 ^ 7 - 1) → ZMod 2 := fun j ↦ if cNat127.testBit j.1 then 1 else 0
  have hv_poly : TauCeti.codewordToPoly v = polyOfNat cNat127 := by
    ext j; by_cases hj : j < 127
    · change (TauCeti.codewordToPoly v).coeff (⟨j, hj⟩ : Fin (2 ^ 7 - 1)).1 = _
      rw [TauCeti.coeff_codewordToPoly, coeff_polyOfNat]
    · rw [TauCeti.coeff_codewordToPoly_of_ge v (by omega), coeff_polyOfNat,
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by norm_num : cNat127 < 2 ^ 127)
          (Nat.pow_le_pow_right (by norm_num) (by omega)))]; simp
  have hv_mem : v ∈ binaryBCHCode hm 13 α₀ := by
    refine (mem_binaryBCHCode_iff hm 13 hα₀' v).mpr fun i hi ↦ ?_
    rw [show 2 * 13 = 26 by norm_num] at hi
    have hshift : ∀ j ∈ Finset.Icc 1 26,
        ∃ s ∈ Finset.range 7, (j * 2 ^ s) % 127 ∈ leaders127 := by decide
    obtain ⟨s, _, hmem⟩ := hshift i hi
    have hpow_mod : α₀ ^ ((i * 2 ^ s) % 127) = (α₀ ^ i) ^ (2 ^ s) := by
      rw [← pow_mul]; conv_rhs => rw [← Nat.div_add_mod (i * 2 ^ s) 127]
      rw [pow_add, pow_mul, hα₀.pow_eq_one, one_pow, one_mul]
    rw [hv_poly, ← aeval_pow_two_pow_eq_zero_iff 7 (polyOfNat cNat127) (α₀ ^ i) s, ← hpow_mod]
    have hev := congrArg (fun k : ℕ ↦ aeval α₀ (polyOfNat k))
      (cNat127_eval_leaders ((i * 2 ^ s) % 127) hmem)
    have haev2 : aeval α₀ (polyOfNat 2) = α₀ := by
      rw [polyOfNat_eq 2, polyOfNat_eq 1, polyOfNat_zero]; simp
    rwa [aeval_gf7Eval128 hα₀_eq cNat127 (gf7Pow_lt _) (by norm_num),
      aeval_gf7Pow hα₀_eq (by norm_num : (2 : ℕ) < 128), haev2, polyOfNat_zero, map_zero] at hev
  have hv_wt : hammingNorm v = 27 := by
    rw [hammingNorm]
    refine (Finset.card_bij (fun (j : Fin (2 ^ 7 - 1)) _ ↦ j.1)
      (fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.2,
          by by_contra hfalse; simp [v, hfalse] at hj⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        exact ⟨⟨k, hk.1⟩, by simp [v, hk.2], rfl⟩)).trans cNat127_popcount
  have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, hammingNorm_zero] at hv_wt; omega
  exact le_antisymm ((Set.hammingMinDist_le_hammingNorm
    (binaryBCHCode hm 13 α₀).zero_mem hv_mem hv_ne).trans_eq hv_wt) hge27

private lemma minDist_bch_255_47_85 {α : GaloisField 2 8} (hα : IsPrimitiveRoot α 255) :
    (binaryBCHCode (by decide : 1 ≤ 8) 42 α :
      Set (Fin (2 ^ 8 - 1) → ZMod 2)).hammingMinDist = 85 := by
  have hm : 1 ≤ 8 := by decide
  have hα' : IsPrimitiveRoot α (2 ^ 8 - 1) := by simpa using hα
  have hcard208 : #(Coding.bchDefiningSet 2 (2 ^ 8 - 1) (2 * 42 + 1) 1) = 208 :=
    card_bchDefiningSet_eight_fortytwo
  have hdim47 : Module.finrank (ZMod 2) (binaryBCHCode hm 42 α) = 47 := by
    rw [finrank_binaryBCHCode hm 42 hα', hcard208]
    norm_num
  have hge85 : 85 ≤ (binaryBCHCode hm 42 α : Set (Fin (2 ^ 8 - 1) → ZMod 2)).hammingMinDist := by
    simpa using bch_design_distance_le_hammingMinDist hm 42 hα' (hdim47 ▸ by norm_num)
  let v : Fin (2 ^ 8 - 1) → ZMod 2 := fun j ↦ if j.1 % 3 = 0 then 1 else 0
  let embed : Fin 85 → Fin (2 ^ 8 - 1) := fun r ↦ ⟨3 * r.1, by omega⟩
  have hinj : Function.Injective embed := fun r₁ r₂ h ↦
    Fin.ext (by have hv := congrArg Fin.val h; dsimp [embed] at hv; omega)
  have hfilt : (Finset.univ.filter fun j : Fin (2 ^ 8 - 1) ↦ v j ≠ 0) =
      Finset.univ.image embed := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, embed, v]
    refine ⟨fun hj ↦ ?_, fun ⟨r, hr⟩ ↦ by subst hr; simp [Nat.mul_mod_right]⟩
    have hmod : j.1 % 3 = 0 := by by_contra hne; simp [hne] at hj
    exact ⟨⟨j.1 / 3, by omega⟩, Fin.ext (by dsimp; omega)⟩
  have hv_mem : v ∈ binaryBCHCode hm 42 α := by
    refine (mem_binaryBCHCode_iff hm 42 hα' v).mpr fun i hi ↦ ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    rw [TauCeti.aeval_codewordToPoly]
    change (∑ j : Fin (2 ^ 8 - 1),
      algebraMap (ZMod 2) (GaloisField 2 8) (v j) * (α ^ i) ^ j.1) = 0
    have hsum_geom :
        (∑ j : Fin (2 ^ 8 - 1),
          algebraMap (ZMod 2) (GaloisField 2 8) (v j) * (α ^ i) ^ j.1) =
          ∑ r ∈ Finset.range 85, ((α ^ i) ^ 3) ^ r := by
      have hsub : (∑ j : Fin (2 ^ 8 - 1),
            algebraMap (ZMod 2) (GaloisField 2 8) (v j) * (α ^ i) ^ j.1) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ 8 - 1) ↦ v j ≠ 0),
            algebraMap (ZMod 2) (GaloisField 2 8) (v j) * (α ^ i) ^ j.1 := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj_not ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj_not; simp [hj_not]
      rw [hsub, hfilt, Finset.sum_image hinj.injOn,
        ← Fin.sum_univ_eq_sum_range (fun r ↦ ((α ^ i) ^ 3) ^ r) 85]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hv1 : v (embed r) = 1 := by simp [v, embed, Nat.mul_mod_right]
      rw [hv1, map_one, one_mul, pow_mul]
    rw [hsum_geom]
    set y : GaloisField 2 8 := (α ^ i) ^ 3
    have hgeom : (y - 1) * ∑ r ∈ Finset.range 85, y ^ r = y ^ 85 - 1 := by
      have htele := Finset.sum_range_sub (fun r ↦ y ^ r) 85
      simp only [pow_zero] at htele; rw [Finset.mul_sum, ← htele]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    have hy85 : y ^ 85 - 1 = 0 := by
      dsimp only [y]; rw [← pow_mul, ← pow_mul, show i * (3 * 85) = 255 * i by ring, pow_mul,
        hα.pow_eq_one, one_pow, sub_self]
    rw [hy85] at hgeom
    have hy_ne1 : y - 1 ≠ 0 := fun h0 ↦ by
      rw [sub_eq_zero] at h0; dsimp only [y] at h0; rw [← pow_mul] at h0
      have hle := Nat.le_of_dvd (by omega) ((hα.pow_eq_one_iff_dvd (i * 3)).mp h0); omega
    exact (mul_eq_zero.mp hgeom).resolve_left hy_ne1
  have hv_wt : hammingNorm v = 85 := by
    rw [hammingNorm, hfilt, Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, hammingNorm_zero] at hv_wt; omega
  exact le_antisymm ((Set.hammingMinDist_le_hammingNorm
    (binaryBCHCode hm 42 α).zero_mem hv_mem hv_ne).trans_eq hv_wt) hge85

/-- **Section 4 benchmark BCH code $[127, 50, 27]$ (`\label{sec:num-eval}`)**: for any primitive
$127$-th root of unity $\alpha \in \mathrm{GaloisField}\ 2\ 7$, `binaryBCHCode (by decide : 1 ≤ 7)
13 α` has block length $n = 2^7 - 1 = 127$, dimension $k = 50 \ge 127 - 7 \cdot 13$, and minimum
Hamming distance $d = 27$ (with $t = \lfloor (27 - 1) / 2 \rfloor = 13$). -/
theorem bch_127_50_27_parameters {α : GaloisField 2 7} (hα : IsPrimitiveRoot α 127) :
    let hm : 1 ≤ 7 := by decide
    2 ^ 7 - 1 = 127 ∧
      Module.finrank (ZMod 2) (binaryBCHCode hm 13 α) = 50 ∧
      (binaryBCHCode hm 13 α : Set (Fin (2 ^ 7 - 1) → ZMod 2)).hammingMinDist = 27 ∧
      127 - 7 * 13 ≤ Module.finrank (ZMod 2) (binaryBCHCode hm 13 α) := by
  dsimp only
  have hm : 1 ≤ 7 := by decide
  have hα' : IsPrimitiveRoot α (2 ^ 7 - 1) := by simpa using hα
  have hcard77 : #(Coding.bchDefiningSet 2 (2 ^ 7 - 1) (2 * 13 + 1) 1) = 77 :=
    card_bchDefiningSet_seven_thirteen
  have hdim : Module.finrank (ZMod 2) (binaryBCHCode hm 13 α) = 50 := by
    rw [finrank_binaryBCHCode hm 13 hα', hcard77]
    norm_num
  obtain ⟨α₀, hα₀, hd₀⟩ := minDist_bch_127_50_27_exists
  have hperm := isPermutationEquivalent_binaryBCHCode hm 13
    (by simpa using hα₀ : IsPrimitiveRoot α₀ (2 ^ 7 - 1)) hα'
  have hd : (binaryBCHCode hm 13 α : Set (Fin (2 ^ 7 - 1) → ZMod 2)).hammingMinDist = 27 := by
    simpa [hd₀] using hperm.hammingMinDist_eq.symm
  exact ⟨by norm_num, hdim, hd, by omega⟩

/-- **Section 4 benchmark BCH code $[255, 47, 85]$ (`\label{sec:num-eval}`)**: for any primitive
$255$-th root of unity $\alpha \in \mathrm{GaloisField}\ 2\ 8$, `binaryBCHCode (by decide : 1 ≤ 8)
42 α` has block length $n = 2^8 - 1 = 255$, dimension $k = 47 \ge 255 - 8 \cdot 42$, and minimum
Hamming distance $d = 85$ (with $t = \lfloor (85 - 1) / 2 \rfloor = 42$). -/
theorem bch_255_47_85_parameters {α : GaloisField 2 8} (hα : IsPrimitiveRoot α 255) :
    let hm : 1 ≤ 8 := by decide
    2 ^ 8 - 1 = 255 ∧
      Module.finrank (ZMod 2) (binaryBCHCode hm 42 α) = 47 ∧
      (binaryBCHCode hm 42 α : Set (Fin (2 ^ 8 - 1) → ZMod 2)).hammingMinDist = 85 ∧
      ((255 : ℤ) - 8 * 42) ≤ (Module.finrank (ZMod 2) (binaryBCHCode hm 42 α) : ℤ) := by
  dsimp only
  have hm : 1 ≤ 8 := by decide
  have hα' : IsPrimitiveRoot α (2 ^ 8 - 1) := by simpa using hα
  have hcard208 : #(Coding.bchDefiningSet 2 (2 ^ 8 - 1) (2 * 42 + 1) 1) = 208 :=
    card_bchDefiningSet_eight_fortytwo
  have hdim : Module.finrank (ZMod 2) (binaryBCHCode hm 42 α) = 47 := by
    rw [finrank_binaryBCHCode hm 42 hα', hcard208]
    norm_num
  exact ⟨by norm_num, hdim, minDist_bch_255_47_85 hα, by omega⟩

private lemma l1_and_tv_le_of_sq_le {n : ℕ} (P : PMF (Fin n → ZMod 2))
    (U : PMF (Fin n → ZMod 2)) (w B : ℝ) (hB : 0 ≤ B)
    (hl1 : l1Norm (P.toProbDist - U.toProbDist) ≤ Real.sqrt w) (hw : w ≤ B ^ 2) :
    l1Norm (P.toProbDist - U.toProbDist) ≤ B ∧
      Computability.statisticalDistance P U ≤ B / 2 := by
  have hl1_le : l1Norm (P.toProbDist - U.toProbDist) ≤ B :=
    hl1.trans ((Real.sqrt_le_sqrt hw).trans_eq (Real.sqrt_sq hB))
  exact ⟨hl1_le, by linarith [l1Norm_sub_eq_two_mul_statisticalDistance P U]⟩

/-- **Joint non-vacuity and security witness on $[127, 50, 27]$ BCH**: at $\delta = 1/10$
($q = 9/20$), `bchExtractorGenerator (by decide : 1 ≤ 7) 13 α` simultaneously satisfies the
two-sided `l1_bounds` security band, achieves at least $64$-bit security
($\|\mathbf{P}_Y - \mathbf{P}_{U_k}\|_1 \le 2^{-64}$ and $d_{TV} \le 2^{-65}$), and strictly
improves on the prior sum-of-biases bound. -/
theorem bch_127_50_27_joint_nonvacuity_witness {α : GaloisField 2 7}
    (hα : IsPrimitiveRoot α 127) :
    let hm : 1 ≤ 7 := by decide
    let G := bchExtractorGenerator hm 13 α
    let k := Module.finrank (ZMod 2) (binaryBCHCode hm 13 α)
    let W := (G.generatedBy : Set (Fin (2 ^ 7 - 1) → ZMod 2)).weightPolynomial.map
      (Int.castRingHom ℝ)
    let P := outputDist G (iidBernoulliPMF (2 ^ 7 - 1) (9 / 20) (by norm_num) (by norm_num))
    let U := PMF.uniformFintype (Fin k → ZMod 2)
    G.rank = 50 ∧
      (Polynomial.eval ((1 / 10 : ℝ) ^ 2) W - 1) / (Polynomial.eval (1 / 10 : ℝ) W - 1) ≤
        l1Norm (P.toProbDist - U.toProbDist) ∧
      l1Norm (P.toProbDist - U.toProbDist) ≤
        Real.sqrt (Polynomial.eval ((1 / 10 : ℝ) ^ 2) W - 1) ∧
      l1Norm (P.toProbDist - U.toProbDist) ≤ ((2 : ℝ) ^ 64)⁻¹ ∧
      Computability.statisticalDistance P U ≤ ((2 : ℝ) ^ 64)⁻¹ / 2 ∧
      Real.sqrt (Polynomial.eval ((1 / 10 : ℝ) ^ 2) W - 1) <
        Polynomial.eval (1 / 10 : ℝ) W - 1 := by
  dsimp only
  have hm : 1 ≤ 7 := by decide
  have hα' : IsPrimitiveRoot α (2 ^ 7 - 1) := by simpa using hα
  have hdim50 : Module.finrank (ZMod 2) (binaryBCHCode hm 13 α) = 50 :=
    (bch_127_50_27_parameters hα).2.1
  set G := bchExtractorGenerator hm 13 α
  have hrank : G.rank = 50 := (bchExtractorGenerator_rank hm 13 α).trans hdim50
  have hbch := bchExtractorGenerator_l1_bounds hm 13 hα' (by omega)
    (9 / 20) (by norm_num) (by norm_num) (1 / 10) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hbch
  have hsec := l1_and_tv_le_of_sq_le _ _ _ (((2 : ℝ) ^ 64)⁻¹) (by positivity) hbch.2.1
    (hbch.2.2.1.trans (by rw [hdim50]; norm_num))
  have hstrict := sqrt_eval_sq_sub_one_lt_eval_sub_one_of_two_le_rank G
    (by rw [hrank]; omega) (by norm_num : (0 : ℝ) < 1 / 10)
  exact ⟨hrank, hbch.1, hbch.2.1, hsec.1, hsec.2, hstrict⟩

/-- **Joint non-vacuity and security witness on $[255, 47, 85]$ BCH**: at $\delta = 1/10$
($q = 9/20$), `bchExtractorGenerator (by decide : 1 ≤ 8) 42 α` simultaneously satisfies the
two-sided `l1_bounds` security band and exceeds $256$-bit security
($\|\mathbf{P}_Y - \mathbf{P}_{U_k}\|_1 \le 2^{-256}$ and $d_{TV} \le 2^{-257}$). -/
theorem bch_255_47_85_joint_nonvacuity_witness {α : GaloisField 2 8}
    (hα : IsPrimitiveRoot α 255) :
    let hm : 1 ≤ 8 := by decide
    let G := bchExtractorGenerator hm 42 α
    let k := Module.finrank (ZMod 2) (binaryBCHCode hm 42 α)
    let W := (G.generatedBy : Set (Fin (2 ^ 8 - 1) → ZMod 2)).weightPolynomial.map
      (Int.castRingHom ℝ)
    let P := outputDist G (iidBernoulliPMF (2 ^ 8 - 1) (9 / 20) (by norm_num) (by norm_num))
    let U := PMF.uniformFintype (Fin k → ZMod 2)
    G.rank = 47 ∧
      (Polynomial.eval ((1 / 10 : ℝ) ^ 2) W - 1) / (Polynomial.eval (1 / 10 : ℝ) W - 1) ≤
        l1Norm (P.toProbDist - U.toProbDist) ∧
      l1Norm (P.toProbDist - U.toProbDist) ≤
        Real.sqrt (Polynomial.eval ((1 / 10 : ℝ) ^ 2) W - 1) ∧
      l1Norm (P.toProbDist - U.toProbDist) ≤ ((2 : ℝ) ^ 256)⁻¹ ∧
      Computability.statisticalDistance P U ≤ ((2 : ℝ) ^ 256)⁻¹ / 2 := by
  dsimp only
  have hm : 1 ≤ 8 := by decide
  have hα' : IsPrimitiveRoot α (2 ^ 8 - 1) := by simpa using hα
  have hdim47 : Module.finrank (ZMod 2) (binaryBCHCode hm 42 α) = 47 :=
    (bch_255_47_85_parameters hα).2.1
  set G := bchExtractorGenerator hm 42 α
  have hrank : G.rank = 47 := (bchExtractorGenerator_rank hm 42 α).trans hdim47
  have hbch := bchExtractorGenerator_l1_bounds hm 42 hα' (by omega)
    (9 / 20) (by norm_num) (by norm_num) (1 / 10) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hbch
  have hsec := l1_and_tv_le_of_sq_le _ _ _ (((2 : ℝ) ^ 256)⁻¹) (by positivity) hbch.2.1
    (hbch.2.2.1.trans (by rw [hdim47]; norm_num))
  exact ⟨hrank, hbch.1, hbch.2.1, hsec.1, hsec.2⟩

/-- **Unconditional Section 4 benchmark witness on $[127, 50, 27]$ BCH**: there exists a
primitive $127$-th root of unity $\alpha \in \mathrm{GaloisField}\ 2\ 7$ realizing the $[127, 50,
27]$ narrow-sense binary BCH code and its joint two-sided $\ell_1$ security witness at
$\delta = 1/10$. -/
theorem bch_127_50_27_unconditional_witness :
    ∃ α : GaloisField 2 7, IsPrimitiveRoot α 127 ∧
      let hm : 1 ≤ 7 := by decide
      let G := bchExtractorGenerator hm 13 α
      let k := Module.finrank (ZMod 2) (binaryBCHCode hm 13 α)
      let W := (G.generatedBy : Set (Fin (2 ^ 7 - 1) → ZMod 2)).weightPolynomial.map
        (Int.castRingHom ℝ)
      let P := outputDist G (iidBernoulliPMF (2 ^ 7 - 1) (9 / 20) (by norm_num) (by norm_num))
      let U := PMF.uniformFintype (Fin k → ZMod 2)
      k = 50 ∧
        (binaryBCHCode hm 13 α : Set (Fin (2 ^ 7 - 1) → ZMod 2)).hammingMinDist = 27 ∧
        G.rank = 50 ∧
        (Polynomial.eval ((1 / 10 : ℝ) ^ 2) W - 1) / (Polynomial.eval (1 / 10 : ℝ) W - 1) ≤
          l1Norm (P.toProbDist - U.toProbDist) ∧
        l1Norm (P.toProbDist - U.toProbDist) ≤
          Real.sqrt (Polynomial.eval ((1 / 10 : ℝ) ^ 2) W - 1) ∧
        l1Norm (P.toProbDist - U.toProbDist) ≤ ((2 : ℝ) ^ 64)⁻¹ ∧
        Computability.statisticalDistance P U ≤ ((2 : ℝ) ^ 64)⁻¹ / 2 ∧
        Real.sqrt (Polynomial.eval ((1 / 10 : ℝ) ^ 2) W - 1) <
          Polynomial.eval (1 / 10 : ℝ) W - 1 := by
  obtain ⟨α, hα⟩ := exists_isPrimitiveRoot_galoisField (by decide : 1 ≤ 7)
  have hα' : IsPrimitiveRoot α 127 := by simpa using hα
  have hp := bch_127_50_27_parameters hα'
  have hj := bch_127_50_27_joint_nonvacuity_witness hα'
  exact ⟨α, hα', hp.2.1, hp.2.2.1, hj⟩

/-- **Unconditional Section 4 benchmark witness on $[255, 47, 85]$ BCH**: there exists a
primitive $255$-th root of unity $\alpha \in \mathrm{GaloisField}\ 2\ 8$ realizing the $[255, 47,
85]$ narrow-sense binary BCH code and its joint two-sided $\ell_1$ security witness at
$\delta = 1/10$. -/
theorem bch_255_47_85_unconditional_witness :
    ∃ α : GaloisField 2 8, IsPrimitiveRoot α 255 ∧
      let hm : 1 ≤ 8 := by decide
      let G := bchExtractorGenerator hm 42 α
      let k := Module.finrank (ZMod 2) (binaryBCHCode hm 42 α)
      let W := (G.generatedBy : Set (Fin (2 ^ 8 - 1) → ZMod 2)).weightPolynomial.map
        (Int.castRingHom ℝ)
      let P := outputDist G (iidBernoulliPMF (2 ^ 8 - 1) (9 / 20) (by norm_num) (by norm_num))
      let U := PMF.uniformFintype (Fin k → ZMod 2)
      k = 47 ∧
        (binaryBCHCode hm 42 α : Set (Fin (2 ^ 8 - 1) → ZMod 2)).hammingMinDist = 85 ∧
        G.rank = 47 ∧
        (Polynomial.eval ((1 / 10 : ℝ) ^ 2) W - 1) / (Polynomial.eval (1 / 10 : ℝ) W - 1) ≤
          l1Norm (P.toProbDist - U.toProbDist) ∧
        l1Norm (P.toProbDist - U.toProbDist) ≤
          Real.sqrt (Polynomial.eval ((1 / 10 : ℝ) ^ 2) W - 1) ∧
        l1Norm (P.toProbDist - U.toProbDist) ≤ ((2 : ℝ) ^ 256)⁻¹ ∧
        Computability.statisticalDistance P U ≤ ((2 : ℝ) ^ 256)⁻¹ / 2 := by
  obtain ⟨α, hα⟩ := exists_isPrimitiveRoot_galoisField (by decide : 1 ≤ 8)
  have hα' : IsPrimitiveRoot α 255 := by simpa using hα
  have hp := bch_255_47_85_parameters hα'
  have hj := bch_255_47_85_joint_nonvacuity_witness hα'
  exact ⟨α, hα', hp.2.1, hp.2.2.1, hj⟩

end BenchmarkBCHCodes

end Papers.arxiv_2509_26393

