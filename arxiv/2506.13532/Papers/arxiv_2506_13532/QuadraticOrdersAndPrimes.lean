module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Kettinger, "A Generalized Davenport
   Constant of the Second Kind", arXiv:2506.13532, https://arxiv.org/abs/2506.13532. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QuadraticOrder.ConductorLattice.OverorderPicard
public import TauCeti.NumberTheory.NumberField.Quadratic.Model

import PaperLib.NumberTheory.ClassFieldHecke.RayClassDensity
import PaperLib.NumberTheory.QuadraticOrder.SingularPrime.Kronecker
import PaperLib.NumberTheory.Zsqrtd.ImaginaryOrder
import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.Units
import TauCeti.NumberTheory.NumberField.Quadratic.ClassNumber

/-!
# Quadratic Suborders, Cohn's Picard Formula, and Prime Congruence

Canonical quadratic order infrastructure, Cohn's Picard cardinality formula (Theorem 2.2),
structural properties of imaginary quadratic fields of class number `1` with `d < -3`, existence of
prime elements in coprime residue classes (Lemma 3.1), and conductor pull-down for `ℤ[pω]`
(Lemma 3.4) for Jared Kettinger, *A Generalized Davenport Constant of the Second Kind*
(`arXiv:2506.13532v4`, Sections 2–3).

## Main declarations

* `quadraticIntGen`, `adjoin_quadraticIntGen`, `quadraticSuborder`,
  `quadraticSuborder_toRingOfIntegers_eq_adjoin`.
* `card_pic_quadraticSuborder_eq`, `finite_pic_order`, `cohn_formula_raw_d_counterexample`.
* `fact_not_isSquare_of_lt_zero`, `mod_four_eq_one_of_lt_neg_three_of_classNumber_eq_one`,
  `discr_eq_of_lt_neg_three_of_classNumber_eq_one`, `eq_one_or_eq_neg_one_of_unit`,
  `orderUnitRange_quadraticSuborder_eq_top`,
  `isPrime_span_natCast_iff_kroneckerSym_eq_neg_one`, `prime_natCast_of_kroneckerSym_eq_neg_one`,
  `isPrime_conductor_quadraticSuborder_of_kroneckerSym_eq_neg_one`,
  `card_pic_quadraticSuborder_eq_add_one_of_kroneckerSym_eq_neg_one`.
* `exists_prime_dvd_sub_of_isCoprime`, `exists_prime_dvd_sub_of_isCoprime_quadratic`,
  `mul_mem_intAddMulOrder_iff_mem_span_natCast`,
  `mul_mem_quadraticSuborder_iff_mem_span_natCast`.

## Source correspondence

* `arXiv:2506.13532v4`, Section 2, Theorem 2.2 & Neukirch remark (`main.tex` lines 601–609):
  `card_pic_quadraticSuborder_eq`, `finite_pic_order`, `cohn_formula_raw_d_counterexample`.
* `arXiv:2506.13532v4`, Section 3 structural remarks (`main.tex` lines 669–675, 742, 787):
  `quadraticIntGen`, `adjoin_quadraticIntGen`, `quadraticSuborder`,
  `quadraticSuborder_toRingOfIntegers_eq_adjoin`, `fact_not_isSquare_of_lt_zero`,
  `mod_four_eq_one_of_lt_neg_three_of_classNumber_eq_one`,
  `discr_eq_of_lt_neg_three_of_classNumber_eq_one`, `eq_one_or_eq_neg_one_of_unit`,
  `orderUnitRange_quadraticSuborder_eq_top`,
  `isPrime_span_natCast_iff_kroneckerSym_eq_neg_one`, `prime_natCast_of_kroneckerSym_eq_neg_one`,
  `isPrime_conductor_quadraticSuborder_of_kroneckerSym_eq_neg_one`,
  `card_pic_quadraticSuborder_eq_add_one_of_kroneckerSym_eq_neg_one`.
* `arXiv:2506.13532v4`, Section 3, Lemma 3.1 (`main.tex` lines 730–732):
  `exists_prime_dvd_sub_of_isCoprime`, `exists_prime_dvd_sub_of_isCoprime_quadratic`.
* `arXiv:2506.13532v4`, Section 3, Lemma 3.4 (`main.tex` lines 763–771):
  `mul_mem_intAddMulOrder_iff_mem_span_natCast`,
  `mul_mem_quadraticSuborder_iff_mem_span_natCast`.

## Formalization Notes

* **Theorem 2.2 (`arXiv:2506.13532v4`, `main.tex` lines 601–607)**: the preprint writes
  `\psi_n(n)` (a notation typo for `\psi_d(n)`) and writes the Kronecker symbol `(d / q)` instead
  of `(\mathrm{disc}(\mathbb{Q}(\sqrt{d})) / q)`. For squarefree `d = -1` and `n = 2`,
  `h(-1) = 1`, `(\mathbb{Z}[i]^* : \mathbb{Z}[2i]^*) = 2`, and `|\mathrm{Cl}(\mathbb{Z}[2i])| = 1`,
  whereas using `(-1 / 2) = 1` gives `1 * (2 * (1 - 1 / 2)) / 2 = 1 / 2 \ne 1`
  (`cohn_formula_raw_d_counterexample`). The amended statement `card_pic_quadraticSuborder_eq`
  uses `NumberField.discr (QuadraticAlgebra ℚ d 0)`.
-/

public section

namespace Papers.arxiv_2506_13532

open _root_.NumberField
open TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder
open TauCeti.Multiquadratic (fundamentalDiscriminantChar isFundamentalDiscr_discr)
open scoped _root_.NumberField nonZeroDivisors

/-! ### 1. Canonical quadratic suborders and Cohn's Picard cardinality formula -/

section CanonicalQuadraticSuborder

/-- Canonical integral generator $\omega_d \in \mathcal{O}_{\mathbb{Q}(\sqrt{d})}$ for squarefree
$d \in \mathbb{Z}$, equal to $(1 + \sqrt{d}) / 2$ when $d \equiv 1 \pmod{4}$ and to $\sqrt{d}$
when $d \not\equiv 1 \pmod{4}$. -/
noncomputable def quadraticIntGen (d : ℤ) (hsf : Squarefree d) [Fact (¬ IsSquare d)] :
    𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0) :=
  if hd4 : d % 4 = 1 then (_root_.QuadraticAlgebra.ringOfIntegersEquivHalf hsf hd4).symm
    _root_.QuadraticAlgebra.omega
  else (_root_.QuadraticAlgebra.ringOfIntegersEquiv hsf hd4).symm _root_.QuadraticAlgebra.omega

/-- Definitional unfolding of `quadraticIntGen`. -/
theorem quadraticIntGen_def (d : ℤ) (hsf : Squarefree d) [Fact (¬ IsSquare d)] :
    quadraticIntGen d hsf =
      if hd4 : d % 4 = 1 then (_root_.QuadraticAlgebra.ringOfIntegersEquivHalf hsf hd4).symm
        _root_.QuadraticAlgebra.omega
      else (_root_.QuadraticAlgebra.ringOfIntegersEquiv hsf hd4).symm
        _root_.QuadraticAlgebra.omega := by rfl

@[simp, grind =]
theorem quadraticIntGen_of_mod_four_eq_one {d : ℤ} (hsf : Squarefree d) [Fact (¬ IsSquare d)]
    (hd4 : d % 4 = 1) :
    quadraticIntGen d hsf =
      (_root_.QuadraticAlgebra.ringOfIntegersEquivHalf hsf hd4).symm
        _root_.QuadraticAlgebra.omega := by
  rw [quadraticIntGen_def, dite_eq_left hd4]

@[simp, grind =]
theorem quadraticIntGen_of_mod_four_ne_one {d : ℤ} (hsf : Squarefree d) [Fact (¬ IsSquare d)]
    (hd4 : d % 4 ≠ 1) :
    quadraticIntGen d hsf =
      (_root_.QuadraticAlgebra.ringOfIntegersEquiv hsf hd4).symm
        _root_.QuadraticAlgebra.omega := by
  rw [quadraticIntGen_def, dite_eq_right hd4]

/-- For squarefree $d \in \mathbb{Z}$, $\mathcal{O}_{\mathbb{Q}(\sqrt{d})} = \mathbb{Z}[\omega_d]$.
-/
theorem adjoin_quadraticIntGen (d : ℤ) (hsf : Squarefree d) [Fact (¬ IsSquare d)] :
    Algebra.adjoin ℤ {quadraticIntGen d hsf} = ⊤ := by
  by_cases hd4 : d % 4 = 1
  · rw [quadraticIntGen_of_mod_four_eq_one hsf hd4,
      _root_.QuadraticAlgebra.ringOfIntegersEquivHalf_symm_omega]
    exact _root_.NumberField.adjoin_halfGen_eq_top_of_mod_four_eq_one
      _root_.QuadraticAlgebra.minpoly_integralSqrt_omega
      _root_.QuadraticAlgebra.adjoin_integralSqrt_omega hsf hd4
  · rw [quadraticIntGen_of_mod_four_ne_one hsf hd4,
      _root_.QuadraticAlgebra.ringOfIntegersEquiv_symm_omega]
    exact _root_.NumberField.adjoin_gen_eq_top_of_mod_four_ne_one
      _root_.QuadraticAlgebra.minpoly_integralSqrt_omega
      _root_.QuadraticAlgebra.adjoin_integralSqrt_omega hsf hd4

private theorem exists_int_add_mul_quadraticIntGen {d : ℤ} (hsf : Squarefree d)
    [Fact (¬ IsSquare d)] (y : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) :
    ∃ a b : ℤ, y = (a : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) +
      (b : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) * quadraticIntGen d hsf := by
  by_cases hd4 : d % 4 = 1
  · set z := _root_.QuadraticAlgebra.ringOfIntegersEquivHalf hsf hd4 y
    refine ⟨z.re, z.im, ?_⟩; rw [quadraticIntGen_of_mod_four_eq_one hsf hd4]
    calc y = (_root_.QuadraticAlgebra.ringOfIntegersEquivHalf hsf hd4).symm
          (z.re • 1 + z.im • _root_.QuadraticAlgebra.omega) := by
          rw [_root_.QuadraticAlgebra.re_smul_add_im_smul, AlgEquiv.symm_apply_apply]
      _ = z.re + z.im *
          (_root_.QuadraticAlgebra.ringOfIntegersEquivHalf hsf hd4).symm
            _root_.QuadraticAlgebra.omega := by
          rw [map_add, map_zsmul, map_zsmul, map_one, zsmul_one, zsmul_eq_mul]
  · set z := _root_.QuadraticAlgebra.ringOfIntegersEquiv hsf hd4 y
    refine ⟨z.re, z.im, ?_⟩; rw [quadraticIntGen_of_mod_four_ne_one hsf hd4]
    calc y = (_root_.QuadraticAlgebra.ringOfIntegersEquiv hsf hd4).symm
          (z.re • 1 + z.im • _root_.QuadraticAlgebra.omega) := by
          rw [_root_.QuadraticAlgebra.re_smul_add_im_smul, AlgEquiv.symm_apply_apply]
      _ = z.re + z.im *
          (_root_.QuadraticAlgebra.ringOfIntegersEquiv hsf hd4).symm
            _root_.QuadraticAlgebra.omega := by
          rw [map_add, map_zsmul, map_zsmul, map_one, zsmul_one, zsmul_eq_mul]

/-- The suborder $\mathcal{O}_n = \mathbb{Z} + n\mathcal{O}_{\mathbb{Q}(\sqrt{d})}$ in
$\mathbb{Q}(\sqrt{d})$. -/
noncomputable abbrev quadraticSuborder (d : ℤ) [Fact (¬ IsSquare d)] (n : ℕ) [NeZero n] :
    NumberFieldOrder (QuadraticAlgebra ℚ (d : ℚ) 0) :=
  intAddMulOrder (QuadraticAlgebra ℚ (d : ℚ) 0) n

/-- For squarefree $d \in \mathbb{Z}$ and $n \ge 1$, $\mathbb{Z} +
n\mathcal{O}_{\mathbb{Q}(\sqrt{d})} = \mathbb{Z}[n\omega_d]$ inside
$\mathcal{O}_{\mathbb{Q}(\sqrt{d})}$. -/
theorem quadraticSuborder_toRingOfIntegers_eq_adjoin (d : ℤ) (hsf : Squarefree d)
    [Fact (¬ IsSquare d)] (n : ℕ) [NeZero n] :
    (quadraticSuborder d n).toRingOfIntegers =
      Algebra.adjoin ℤ {(n : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) * quadraticIntGen d hsf} := by
  let R := 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)
  refine le_antisymm ?_ (Algebra.adjoin_le <| Set.singleton_subset_iff.mpr
    (mem_toRingOfIntegers_intAddMulOrder.mpr ⟨0, quadraticIntGen d hsf, by simp⟩))
  intro x hx
  obtain ⟨a, y, rfl⟩ := mem_toRingOfIntegers_intAddMulOrder.mp hx
  obtain ⟨k, l, rfl⟩ := exists_int_add_mul_quadraticIntGen hsf y
  have hrew : (a : R) + (n : R) * ((k : R) + (l : R) * quadraticIntGen d hsf) =
      ((a + (n : ℤ) * k : ℤ) : R) + (l : R) * ((n : R) * quadraticIntGen d hsf) := by
    push_cast; ring
  rw [hrew]
  exact add_mem (Subalgebra.intCast_mem _ _)
    (mul_mem (Subalgebra.intCast_mem _ l) (Algebra.subset_adjoin (Set.mem_singleton _)))

/-- Cohn's Picard group cardinality formula for the quadratic suborder $\mathbb{Z}[n\omega_d]$,
amended to use the field discriminant `NumberField.discr K`. -/
theorem card_pic_quadraticSuborder_eq (d : ℤ) [Fact (¬ IsSquare d)] (n : ℕ) [NeZero n] :
    let K := QuadraticAlgebra ℚ (d : ℚ) 0
    (Nat.card (Pic (quadraticSuborder d n)) : ℚ) =
      (NumberField.classNumber K : ℚ) *
        ((n : ℚ) * ∏ q ∈ n.primeFactors,
          (1 - (TauCeti.kroneckerSym (NumberField.discr K) q : ℚ) / (q : ℚ))) /
        ((quadraticSuborder d n).orderUnitRange.index : ℚ) := by
  let K := QuadraticAlgebra ℚ (d : ℚ) 0
  have hK : Module.finrank ℚ K = 2 := _root_.QuadraticAlgebra.finrank_eq_two _ _
  have hbase := card_pic_intAddMulOrder_eq (F := ℚ) hK n
  rw [← orderUnitRange_def] at hbase
  have hcl : (Nat.card (ClassGroup (𝓞 K)) : ℚ) = (NumberField.classNumber K : ℚ) := by
    rw [NumberField.classNumber, Nat.card_eq_fintype_card]
  have hprod : (∏ q ∈ n.primeFactors,
      (1 - (fundamentalDiscriminantChar (NumberField.discr K) (isFundamentalDiscr_discr hK) q : ℚ) /
        (q : ℚ))) =
      ∏ q ∈ n.primeFactors,
        (1 - (TauCeti.kroneckerSym (NumberField.discr K) q : ℚ) / (q : ℚ)) :=
    Finset.prod_congr rfl fun q _ ↦ by
      have hchar : (fundamentalDiscriminantChar (NumberField.discr K)
          (isFundamentalDiscr_discr hK) q : ℤ) = TauCeti.kroneckerSym (NumberField.discr K) q := by
        simpa using TauCeti.Multiquadratic.fundamentalDiscriminantChar_intCast
          (isFundamentalDiscr_discr hK) q
      rw [show (fundamentalDiscriminantChar (NumberField.discr K) (isFundamentalDiscr_discr hK) q :
        ℚ) = (TauCeti.kroneckerSym (NumberField.discr K) q : ℚ) by exact_mod_cast hchar]
  rw [hbase, hcl, hprod]; ring

/-- Every order of any number field has a finite Picard group. -/
theorem finite_pic_order {K : Type*} [Field K] [NumberField K] (O : NumberFieldOrder K) :
    Finite (Pic O) :=
  inferInstance

/-- Every negative integer $d < 0$ is nonsquare in $\mathbb{Z}$, packaged as `Fact (¬ IsSquare d)`.
-/
theorem fact_not_isSquare_of_lt_zero {d : ℤ} (hd : d < 0) : Fact (¬ IsSquare d) :=
  ⟨@Zsqrtd.not_isSquare_of_isDomain d (Zsqrtd.isDomain_of_neg hd)⟩

/-- Counterexample to Cohn's Picard cardinality formula using the raw Kronecker symbol `(d / q)`
instead of `(\mathrm{disc}(\mathbb{Q}(\sqrt{d})) / q)`: for `d = -1` and `n = 2`,
`|\mathrm{Pic}(\mathbb{Z}[2i])| = 1`, whereas the raw `(d / q)` formula yields `1 / 2`. -/
theorem cohn_formula_raw_d_counterexample :
    let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_of_lt_zero (by decide)
    let K := QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0
    Nat.card (Pic (quadraticSuborder (-1) 2)) = 1 ∧
      (Nat.card (Pic (quadraticSuborder (-1) 2)) : ℚ) ≠
        (NumberField.classNumber K : ℚ) *
          ((2 : ℚ) * ∏ q ∈ (2 : ℕ).primeFactors,
            (1 - (TauCeti.kroneckerSym (-1 : ℤ) q : ℚ) / (q : ℚ))) /
          ((quadraticSuborder (-1) 2).orderUnitRange.index : ℚ) := by
  let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_of_lt_zero (by decide)
  let K := QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0
  have hK : Module.finrank ℚ K = 2 := _root_.QuadraticAlgebra.finrank_eq_two _ _
  have hcl : NumberField.classNumber K = 1 :=
    _root_.QuadraticAlgebra.classNumber_eq_one_of_natAbs_le_two (d := -1) (by decide)
  have hdisc : NumberField.discr K = -4 := by
    have hd4 : (-1 : ℤ) % 4 ≠ 1 := by decide
    have hsf : Squarefree (-1 : ℤ) := squarefree_one.neg
    have h := _root_.QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one hsf hd4
    norm_num at h ⊢; exact h
  have hidx : (quadraticSuborder (-1) 2).orderUnitRange.index = 2 := by
    have : IsTotallyComplex K :=
      _root_.QuadraticAlgebra.isTotallyComplex_iff.mpr (by norm_num)
    rw [orderUnitRange_def, index_range_unitsMap_intAddMulOrder hK, hdisc]
    simp
  have hpf : (2 : ℕ).primeFactors = {2} := Nat.Prime.primeFactors Nat.prime_two
  have hk_neg4 : TauCeti.kroneckerSym (-4) ((2 : ℕ) : ℤ) = 0 := by
    change TauCeti.kroneckerSym (-4) 2 = 0
    rw [TauCeti.kroneckerSym_two_right]; decide
  have hk_neg1 : TauCeti.kroneckerSym (-1) ((2 : ℕ) : ℤ) = 1 := by
    change TauCeti.kroneckerSym (-1) 2 = 1
    rw [TauCeti.kroneckerSym_two_right]; decide
  have hcardQ : (Nat.card (Pic (quadraticSuborder (-1) 2)) : ℚ) = 1 := by
    have h := card_pic_quadraticSuborder_eq (-1) 2
    dsimp only at h
    rw [h, hcl, hdisc, hidx, hpf, Finset.prod_singleton, hk_neg4]
    norm_num
  have hcard : Nat.card (Pic (quadraticSuborder (-1) 2)) = 1 := by
    exact_mod_cast hcardQ
  refine ⟨hcard, ?_⟩
  rw [hcardQ, hcl, hidx, hpf, Finset.prod_singleton, hk_neg1]
  norm_num

end CanonicalQuadraticSuborder

/-! ### 2. Imaginary quadratic fields of class number 1 with $d < -3$ -/

section ImaginaryClassNumberOne

/-- If $d < -3$ is squarefree and $\mathbb{Q}(\sqrt{d})$ has class number $1$, then
$d \equiv 1 \pmod{4}$. -/
theorem mod_four_eq_one_of_lt_neg_three_of_classNumber_eq_one {d : ℤ} (hsf : Squarefree d)
    (hd : d < -3) [Fact (¬ IsSquare d)]
    (hCl : NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1) : d % 4 = 1 := by
  by_contra hd4
  have hufm : UniqueFactorizationMonoid (QuadraticAlgebra ℤ d 0) :=
    (_root_.QuadraticAlgebra.classNumber_eq_one_iff_uniqueFactorizationMonoid_of_mod_four_ne_one
      hsf hd4).mp hCl
  let e : QuadraticAlgebra ℤ d 0 ≃* ℤ√d :=
    ((_root_.QuadraticAlgebra.ImaginaryOrder.equivModelOfModFourNeOne hd4).symm.toRingEquiv.trans
      (_root_.QuadraticAlgebra.ImaginaryOrder.equivMaximalZsqrtd hd4)).toMulEquiv
  exact Zsqrtd.not_uniqueFactorizationMonoid_of_lt_neg_two (by omega : d < -2)
    (e.uniqueFactorizationMonoid hufm)

/-- If $d < -3$ is squarefree and $h(\mathbb{Q}(\sqrt{d})) = 1$, then
$\mathrm{disc}(\mathbb{Q}(\sqrt{d})) = d$. -/
theorem discr_eq_of_lt_neg_three_of_classNumber_eq_one {d : ℤ} (hsf : Squarefree d)
    (hd : d < -3) [Fact (¬ IsSquare d)]
    (hCl : NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1) :
    NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0) = d :=
  _root_.QuadraticAlgebra.discr_eq_of_mod_four_eq_one hsf
    (mod_four_eq_one_of_lt_neg_three_of_classNumber_eq_one hsf hd hCl)

private theorem discr_lt_neg_four_of_lt_neg_three {d : ℤ} (hsf : Squarefree d) (hd : d < -3)
    [Fact (¬ IsSquare d)] : NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0) < -4 := by
  by_cases hd4 : d % 4 = 1
  · rw [_root_.QuadraticAlgebra.discr_eq_of_mod_four_eq_one hsf hd4]; omega
  · rw [_root_.QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one hsf hd4]; omega

/-- For squarefree $d < -3$, every unit of $\mathcal{O}_{\mathbb{Q}(\sqrt{d})}$ is $1$ or $-1$. -/
theorem eq_one_or_eq_neg_one_of_unit {d : ℤ} (hsf : Squarefree d) (hd : d < -3)
    [Fact (¬ IsSquare d)] (u : (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))ˣ) : u = 1 ∨ u = -1 := by
  have : IsTotallyComplex (QuadraticAlgebra ℚ (d : ℚ) 0) :=
    _root_.QuadraticAlgebra.isTotallyComplex_iff.mpr (by exact_mod_cast (by omega : d < 0))
  have hdisc := discr_lt_neg_four_of_lt_neg_three hsf hd
  exact TauCeti.NumberField.Units.eq_one_or_neg_one_of_isTotallyComplex
    (_root_.QuadraticAlgebra.finrank_eq_two _ _) (by omega) (by omega) u

/-- For squarefree $d < -3$ and $n \ge 1$, $U(\mathbb{Z}[n\omega_d]) = U(\mathbb{Z}[\omega_d])$. -/
theorem orderUnitRange_quadraticSuborder_eq_top {d : ℤ} (hsf : Squarefree d) (hd : d < -3)
    [Fact (¬ IsSquare d)] (n : ℕ) [NeZero n] :
    (quadraticSuborder d n).orderUnitRange = ⊤ := by
  have : IsTotallyComplex (QuadraticAlgebra ℚ (d : ℚ) 0) :=
    _root_.QuadraticAlgebra.isTotallyComplex_iff.mpr (by exact_mod_cast (by omega : d < 0))
  have hdisc := discr_lt_neg_four_of_lt_neg_three hsf hd
  rw [← Subgroup.index_eq_one, orderUnitRange_def,
    index_range_unitsMap_intAddMulOrder (_root_.QuadraticAlgebra.finrank_eq_two _ _)]
  split_ifs <;> omega

/-- If $d < -3$ is squarefree with $h(\mathbb{Q}(\sqrt{d})) = 1$ and $p$ is prime, then $(p)$ is a
prime ideal of $\mathcal{O}_{\mathbb{Q}(\sqrt{d})}$ iff $(d / p) = -1$. -/
theorem isPrime_span_natCast_iff_kroneckerSym_eq_neg_one {d : ℤ} (hsf : Squarefree d)
    (hd : d < -3) [Fact (¬ IsSquare d)]
    (hCl : NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1)
    {p : ℕ} (hp : p.Prime) :
    (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))}).IsPrime ↔
      TauCeti.kroneckerSym d p = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  let K := QuadraticAlgebra ℚ (d : ℚ) 0
  have hd4 : d % 4 = 1 := mod_four_eq_one_of_lt_neg_three_of_classNumber_eq_one hsf hd hCl
  have hfund : Int.IsFundamentalDiscr d :=
    (_root_.QuadraticAlgebra.discr_eq_of_mod_four_eq_one hsf hd4) ▸
      isFundamentalDiscr_discr (_root_.QuadraticAlgebra.finrank_eq_two _ _)
  let O := TauCeti.QuadraticOrder.numberFieldOrder d (Or.inr hd4)
  have hOmax : O = maximalNumberFieldOrder K :=
    (TauCeti.QuadraticOrder.numberFieldOrder_eq_maximal_iff d (Or.inr hd4)).mpr hfund
  let e : 𝓞 K ≃+* O.toSubalgebra :=
    (maximalOrderRingEquiv K).symm.trans
      (Subalgebra.equivOfEq _ _ (congrArg NumberFieldOrder.toSubalgebra hOmax.symm)).toRingEquiv
  have hmap : (Ideal.span {(p : 𝓞 K)}).map e = Ideal.span {(p : O.toSubalgebra)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hmax_iff : (Ideal.span {(p : 𝓞 K)}).IsMaximal ↔ TauCeti.kroneckerSym d p = -1 := by
    rw [(TauCeti.QuadraticOrder.isMaximal_span_natCast_of_kroneckerSym_eq_neg_one
      d (Or.inr hd4) p).1, ← hmap, Ideal.isMaximal_map_iff_of_bijective e e.bijective]
  exact ⟨fun hpr ↦ hmax_iff.mp (hpr.isMaximal
    (Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hp.ne_zero))),
    fun hkr ↦ (hmax_iff.mpr hkr).isPrime⟩

/-- For squarefree $d < -3$ with $h(\mathbb{Q}(\sqrt{d})) = 1$ and prime $p$ with $(d / p) = -1$,
$p$ is a prime element in $\mathcal{O}_{\mathbb{Q}(\sqrt{d})}$. -/
theorem prime_natCast_of_kroneckerSym_eq_neg_one {d : ℤ} (hsf : Squarefree d)
    (hd : d < -3) [Fact (¬ IsSquare d)]
    (hCl : NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1)
    {p : ℕ} (hp : p.Prime) (hkr : TauCeti.kroneckerSym d p = -1) :
    Prime (p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) :=
  (Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr hp.ne_zero)).mp
    ((isPrime_span_natCast_iff_kroneckerSym_eq_neg_one hsf hd hCl hp).mpr hkr)

/-- For squarefree $d < -3$ with $h(\mathbb{Q}(\sqrt{d})) = 1$ and prime $p$ with $(d / p) = -1$,
the conductor of $\mathbb{Z}[p\omega_d]$ is a prime ideal of $\mathcal{O}_{\mathbb{Q}(\sqrt{d})}$.
-/
theorem isPrime_conductor_quadraticSuborder_of_kroneckerSym_eq_neg_one {d : ℤ}
    (hsf : Squarefree d) (hd : d < -3) [Fact (¬ IsSquare d)]
    (hCl : NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1)
    {p : ℕ} (hp : p.Prime) [NeZero p] (hkr : TauCeti.kroneckerSym d p = -1) :
    (quadraticSuborder d p).conductor.IsPrime := by
  rw [conductor_intAddMulOrder (_root_.QuadraticAlgebra.finrank_eq_two _ _) p]
  exact (isPrime_span_natCast_iff_kroneckerSym_eq_neg_one hsf hd hCl hp).mpr hkr

/-- For squarefree $d < -3$ with $h(\mathbb{Q}(\sqrt{d})) = 1$ and prime $p$ with $(d / p) = -1$,
$|\mathrm{Pic}(\mathbb{Z}[p\omega_d])| = p + 1$. -/
theorem card_pic_quadraticSuborder_eq_add_one_of_kroneckerSym_eq_neg_one {d : ℤ}
    (hsf : Squarefree d) (hd : d < -3) [Fact (¬ IsSquare d)]
    (hCl : NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1)
    {p : ℕ} (hp : p.Prime) [NeZero p] (hkr : TauCeti.kroneckerSym d p = -1) :
    Nat.card (Pic (quadraticSuborder d p)) = p + 1 := by
  let K := QuadraticAlgebra ℚ (d : ℚ) 0
  have hK : Module.finrank ℚ K = 2 := _root_.QuadraticAlgebra.finrank_eq_two _ _
  have hdisc : NumberField.discr K = d := discr_eq_of_lt_neg_three_of_classNumber_eq_one hsf hd hCl
  have hidx : (quadraticSuborder d p).orderUnitRange.index = 1 := by
    rw [orderUnitRange_quadraticSuborder_eq_top hsf hd p, Subgroup.index_top]
  have hcl_card : Nat.card (ClassGroup (𝓞 K)) = 1 := by
    rw [Nat.card_eq_fintype_card, ← NumberField.classNumber, hCl]
  have hmul := card_pic_intAddMulOrder_mul_index_eq hK p
  rw [← orderUnitRange_def, hidx, hcl_card, hp.primeFactors, Finset.prod_singleton,
    hp.factorization_self, Nat.sub_self, pow_zero] at hmul
  have hchar : (fundamentalDiscriminantChar (NumberField.discr K)
      (isFundamentalDiscr_discr hK) p : ℤ) = -1 := by
    have hc : (fundamentalDiscriminantChar (NumberField.discr K)
        (isFundamentalDiscr_discr hK) p : ℤ) = TauCeti.kroneckerSym (NumberField.discr K) p := by
      simpa using TauCeti.Multiquadratic.fundamentalDiscriminantChar_intCast
        (isFundamentalDiscr_discr hK) p
    rw [hc, hdisc, hkr]
  rw [hchar] at hmul
  exact_mod_cast (show (Nat.card (Pic (quadraticSuborder d p)) : ℤ) = (p : ℤ) + 1 by
    push_cast at hmul; linarith)

end ImaginaryClassNumberOne

/-! ### 3. Prime elements in coprime residue classes and conductor pull-down -/

section PrimesAndConductorPullDown

private theorem exists_prime_dvd_sub_of_isCoprime_univ0 {K₀ : Type} [Field K₀] [NumberField K₀]
    {p r : 𝓞 K₀} (hp : Prime p) (hr : IsCoprime r p) : ∃ q : 𝓞 K₀, Prime q ∧ p ∣ q - r := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hr0 : r ≠ 0 := fun h0 ↦ hp.not_isUnit (isCoprime_zero_left.mp (h0 ▸ hr))
  let 𝔪 : Modulus K₀ :=
    { finitePart := Ideal.span {p}
      finitePart_ne_bot := Ideal.span_singleton_eq_bot.not.mpr hp0
      infinitePart := ∅ }
  have hsup : Ideal.span {r} ⊔ 𝔪.finitePart = ⊤ := by
    obtain ⟨u, v, huv⟩ := hr; rw [Ideal.eq_top_iff_one, Submodule.mem_sup]
    exact ⟨u * r, Ideal.mul_mem_left _ u (Ideal.mem_span_singleton_self r),
      v * p, Ideal.mul_mem_left _ v (Ideal.mem_span_singleton_self p), huv⟩
  have hJmem : Ideal.span {r} ∈ integralIdealsPrimeTo 𝔪 :=
    Modulus.mem_integralIdealsPrimeTo.mpr
      (Modulus.isCoprimeTo_iff_sup_eq_top.mpr ⟨Ideal.span_singleton_eq_bot.not.mpr hr0, hsup⟩)
  let J : integralIdealsPrimeTo 𝔪 := ⟨Ideal.span {r}, hJmem⟩
  obtain ⟨𝔮, h𝔮⟩ :=
    (TauCeti.ClassFieldTheory.infinite_rayClassPrimeSet 𝔪 (idealClass 𝔪 J)).nonempty
  obtain ⟨hcop𝔮, hcl⟩ := TauCeti.ClassFieldTheory.mem_rayClassPrimeSet_iff.mp h𝔮
  let Q : integralIdealsPrimeTo 𝔪 := ⟨𝔮.asIdeal, Modulus.mem_integralIdealsPrimeTo.mpr hcop𝔮⟩
  let uQ := TauCeti.NumberFieldArithmetic.integralIdealsAwayHom K₀ 𝔪.support Q
  let uJ := TauCeti.NumberFieldArithmetic.integralIdealsAwayHom K₀ 𝔪.support J
  have hmk : rayClassMk 𝔪 (uJ⁻¹ * uQ) = 1 := by
    rw [map_mul, map_inv, inv_mul_eq_one]
    exact (idealClass_apply 𝔪 J).symm.trans (hcl.symm.trans (idealClass_apply 𝔪 Q))
  obtain ⟨x, hx, hx_eq⟩ := mem_ray_iff.mp (rayClassMk_eq_one_iff.mp hmk)
  have hfrac : (𝔮.asIdeal : FractionalIdeal (𝓞 K₀)⁰ K₀) =
      FractionalIdeal.spanSingleton (𝓞 K₀)⁰ ((x : K₀) * (r : K₀)) := by
    have huQ : ((uQ : idealsPrimeTo 𝔪) : (FractionalIdeal (𝓞 K₀)⁰ K₀)ˣ) =
        uJ * toPrincipalIdeal (𝓞 K₀) K₀ x := by
      rw [hx_eq, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_cancel_left]
    have hval := congrArg (fun u : (FractionalIdeal (𝓞 K₀)⁰ K₀)ˣ ↦
      (u : FractionalIdeal (𝓞 K₀)⁰ K₀)) huQ
    rw [Units.val_mul, coe_toPrincipalIdeal,
      TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom,
      TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom] at hval
    change (𝔮.asIdeal : FractionalIdeal (𝓞 K₀)⁰ K₀) =
      ((Ideal.span {r} : Ideal (𝓞 K₀)) : FractionalIdeal (𝓞 K₀)⁰ K₀) *
        FractionalIdeal.spanSingleton (𝓞 K₀)⁰ (x : K₀) at hval
    rw [hval, FractionalIdeal.coeIdeal_span_singleton,
      ← map_mul (FractionalIdeal.spanSingleton (𝓞 K₀)⁰), mul_comm]
  obtain ⟨q, -, hqK⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 K₀)⁰).mp
    (hfrac.symm ▸ FractionalIdeal.mem_spanSingleton_self (𝓞 K₀)⁰ ((x : K₀) * (r : K₀)))
  have hspan_q : Ideal.span {q} = 𝔮.asIdeal := (FractionalIdeal.coeIdeal_inj (K := K₀)).mp <| by
    rw [FractionalIdeal.coeIdeal_span_singleton, hqK, hfrac]
  have hq0 : q ≠ 0 := fun h0 ↦ 𝔮.ne_bot (by rw [← hspan_q, h0, Ideal.span_singleton_eq_bot])
  have hq_prime : Prime q := (Ideal.span_singleton_prime hq0).mp (hspan_q.symm ▸ 𝔮.isPrime)
  obtain ⟨a, b, ha1, hb1, -, -, habK⟩ :=
    hx.exists_sub_one_mem_and_ne_zero_and_isTotallyPositive_and_algebraMap_eq_mul
  have har_bq : a * r = b * q := RingOfIntegers.coe_injective <| by
    rw [map_mul, map_mul, habK, mul_assoc]; exact congrArg (algebraMap (𝓞 K₀) K₀ b * ·) hqK.symm
  refine ⟨q, hq_prime, Ideal.mem_span_singleton.mp ?_⟩
  rw [show q - r = -(b - 1) * q + (a - 1) * r by linear_combination -har_bq]
  exact Ideal.add_mem _ (Ideal.mul_mem_right q _ (neg_mem hb1)) (Ideal.mul_mem_right r _ ha1)

/-- For any number field $K$, prime element $p \in \mathcal{O}_K$, and $r \in \mathcal{O}_K$
coprime to $p$, there exists a prime element $q \in \mathcal{O}_K$ such that $p \mid q - r$. -/
theorem exists_prime_dvd_sub_of_isCoprime {K : Type*} [Field K] [NumberField K] {p r : 𝓞 K}
    (hp : Prime p) (hr : IsCoprime r p) : ∃ q : 𝓞 K, Prime q ∧ p ∣ q - r := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  have hα_int : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  let K₀ : Type := AdjoinRoot (minpoly ℚ α)
  have : Fact (Irreducible (minpoly ℚ α)) := ⟨minpoly.irreducible hα_int⟩
  let e : K₀ ≃ₐ[ℚ] K :=
    (IntermediateField.adjoinRootEquivAdjoin ℚ hα_int).trans
      ((IntermediateField.equivOfEq hα).trans IntermediateField.topEquiv)
  have : FiniteDimensional ℚ K₀ := Module.Finite.equiv e.symm.toLinearEquiv
  have : CharZero K₀ := (RingHom.charZero_iff (algebraMap ℚ K₀).injective).mp inferInstance
  have : NumberField K₀ := NumberField.mk
  let φ : 𝓞 K ≃+* 𝓞 K₀ := RingOfIntegers.mapRingEquiv e.symm.toRingEquiv
  obtain ⟨q₀, hq₀, c, hc⟩ :=
    exists_prime_dvd_sub_of_isCoprime_univ0 ((MulEquiv.prime_iff φ).mpr hp) (hr.map φ.toRingHom)
  exact ⟨φ.symm q₀, (MulEquiv.prime_iff φ.symm).mpr hq₀, φ.symm c,
    by simpa [map_sub, map_mul] using congrArg φ.symm hc⟩

/-- In $\mathcal{O}_{\mathbb{Q}(\sqrt{d})}$, for any prime element $p$ and $r$ coprime to $p$,
there exists a prime element $q$ with $p \mid q - r$. -/
theorem exists_prime_dvd_sub_of_isCoprime_quadratic {d : ℤ} [Fact (¬ IsSquare d)]
    {p r : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)} (hp : Prime p) (hr : IsCoprime r p) :
    ∃ q : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0), Prime q ∧ p ∣ q - r :=
  exists_prime_dvd_sub_of_isCoprime hp hr

/-- For any number field $K$, rational prime $p$, $\pi_1 \in \mathbb{Z} + p\mathcal{O}_K$, and
$\pi_2 \in \mathcal{O}_K \setminus (\mathbb{Z} + p\mathcal{O}_K)$, $\pi_1 \pi_2 \in \mathbb{Z} +
p\mathcal{O}_K$ iff $\pi_1 \in p\mathcal{O}_K$. -/
theorem mul_mem_intAddMulOrder_iff_mem_span_natCast {K : Type*} [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) [NeZero p] {π₁ π₂ : 𝓞 K}
    (hπ₁ : π₁ ∈ (intAddMulOrder K p).toRingOfIntegers)
    (hπ₂ : π₂ ∉ (intAddMulOrder K p).toRingOfIntegers) :
    π₁ * π₂ ∈ (intAddMulOrder K p).toRingOfIntegers ↔ π₁ ∈ Ideal.span {(p : 𝓞 K)} := by
  refine ⟨fun hprod ↦ ?_, fun hspan ↦ ?_⟩
  · obtain ⟨a, y, rfl⟩ := mem_toRingOfIntegers_intAddMulOrder.mp hπ₁
    obtain ⟨c, w, hcw⟩ := mem_toRingOfIntegers_intAddMulOrder.mp hprod
    by_contra hnot
    have hpndvd : ¬ (p : ℤ) ∣ a := fun ⟨k, hk⟩ ↦
      hnot (Ideal.mem_span_singleton.mpr ⟨k + y, by rw [hk]; push_cast; ring⟩)
    obtain ⟨u, v, huv⟩ := ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hpndvd).symm
    refine hπ₂ (mem_toRingOfIntegers_intAddMulOrder.mpr ⟨u * c, u * w - u * y * π₂ + v * π₂, ?_⟩)
    have huvK : ((u * a + v * (p : ℤ) : ℤ) : 𝓞 K) = 1 := by exact_mod_cast huv
    push_cast at huvK ⊢; linear_combination -π₂ * huvK + (u : 𝓞 K) * hcw
  · obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp hspan
    exact mem_toRingOfIntegers_intAddMulOrder.mpr ⟨0, z * π₂, by simp [mul_assoc]⟩

/-- For $\mathbb{Z}[p\omega_d] = \mathbb{Z} + p\mathbb{Z}[\omega_d]$ ($p$ prime), if $\pi_1 \in
\mathbb{Z}[p\omega_d]$ and $\pi_2 \in \mathbb{Z}[\omega_d] \setminus \mathbb{Z}[p\omega_d]$, then
$\pi_1 \pi_2 \in \mathbb{Z}[p\omega_d]$ iff $\pi_1 \in p\mathbb{Z}[\omega_d]$. -/
theorem mul_mem_quadraticSuborder_iff_mem_span_natCast {d : ℤ} [Fact (¬ IsSquare d)]
    {p : ℕ} (hp : p.Prime) [NeZero p] {π₁ π₂ : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)}
    (hπ₁ : π₁ ∈ (quadraticSuborder d p).toRingOfIntegers)
    (hπ₂ : π₂ ∉ (quadraticSuborder d p).toRingOfIntegers) :
    π₁ * π₂ ∈ (quadraticSuborder d p).toRingOfIntegers ↔
      π₁ ∈ Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))} :=
  mul_mem_intAddMulOrder_iff_mem_span_natCast hp hπ₁ hπ₂

end PrimesAndConductorPullDown

end Papers.arxiv_2506_13532
