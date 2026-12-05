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

public import Papers.arxiv_2506_13532.DavenportDefs
public import Papers.arxiv_2506_13532.QuadraticOrdersAndPrimes
public import Papers.arxiv_2506_13532.RingOfIntegersOrderDefs

import PaperLib.GroupTheory.FiniteAbelian.Davenport
import PaperLib.NumberTheory.QuadraticOrder.SingularPrime.Kronecker
import PaperLib.NumberTheory.Zsqrtd.ImaginaryOrder
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.NumberTheory.NumberField.Global.Orders.Conductor
import TauCeti.NumberTheory.NumberField.Quadratic.ClassNumber
public import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm
import TauCeti.NumberTheory.QuadraticOrder.Reduction

/-!
# Generalized Davenport Constants and Factorizations in Quadratic Suborders

Formalization of Section 3 (Lemmas 3.1 & 3.4 applications, Theorem 3.2, Example 3.3, and
Theorem 3.5) of Jared Kettinger, *A Generalized Davenport Constant of the Second Kind*
(`arXiv:2506.13532v4`):

1. **Quotient field isomorphism and subgroup Davenport reduction**:
   `quotientSpanNatCastQuadraticEquiv` identifies `𝓞 ℚ(√d) ⧸ (p)` with a quadratic algebra over
   `ZMod p` of cardinality `p ^ 2`; `mem_quadraticSuborder_iff_mk_mem_primeSubring` identifies
   membership in `ℤ[pω]` modulo `(p)` with the prime subring; and when `(p)` is prime in `𝓞 K`,
   `orderClosureDavenportConstant_eq_add_one_of_prime_natCast` proves
   $\bar{D}(\mathbb{Z}[p\omega]) = p + 1$ via `mulSubgroupDavenportConstant` on
   `(𝓞 K ⧸ (p))ˣ / (ZMod p)ˣ` and Lemma 3.1.
2. **Theorem 3.2**: for squarefree `d < -3` with `h(ℚ(√d)) = 1` and `(d / p) = -1`,
   `orderClosureDavenportConstant_quadraticSuborder_eq_add_one` proves
   $\bar{D}(\mathbb{Z}[p\omega]) = p + 1$.
3. **Example 3.3 (`d = -7, p = 5`)**: explicit verification that
   $\omega = (1 + \sqrt{-7})/2$ is irreducible of norm `2` with $\omega^2 = -2 + \omega$,
   $\omega^3 = -2 - \omega$, $\omega^6 = 2 + 5\omega$, and $\omega^5$ has no
   $\mathbb{Z}[5\omega]$-subproduct, yielding $\bar{D}(\mathbb{Z}[5\omega]) = 6$.
4. **Theorem 3.5**: in $\mathbb{Z}[p\omega]$, any prime element $\pi \in \mathbb{Z}[p\omega]$
   coprime to $p$ dividing $\beta \in \mathbb{Z}[p\omega]$ appears up to units in every
   irreducible factorization of $\beta$ in $\mathbb{Z}[p\omega]$.

## Main declarations

* `quotientSpanNatCastQuadraticEquiv`, `card_quotient_span_natCast_ringOfIntegers`,
  `mem_quadraticSuborder_iff_mk_mem_primeSubring`, `primeSubfieldUnitsSubgroup`,
  `mulSubgroupDavenportConstant_primeSubfieldUnitsSubgroup`,
  `orderClosureDavenportConstant_le_add_one_of_prime_natCast`,
  `orderClosureDavenportConstant_eq_add_one_of_prime_natCast`.
* `orderClosureDavenportConstant_quadraticSuborder_eq_add_one`,
  `closureDavenportConstant_quadraticSuborder_eq_add_one`.
* `squarefree_neg_seven`, `fact_not_isSquare_neg_seven`, `classNumber_neg_seven_eq_one`,
  `kroneckerSym_neg_seven_five`, `irreducible_quadraticIntGen_neg_seven`,
  `not_hasSubsetSubprod_quadraticIntGen_neg_seven_five`,
  `orderClosureDavenportConstant_quadraticSuborder_neg_seven_five`.
* `associated_mem_of_isIrreducibleFactorization_quadraticSuborder`,
  `associated_mem_of_isIrreducibleFactorization_quadraticSuborder_of_irreducible`,
  `exists_associated_of_prod_eq_quadraticSuborder`,
  `exists_associated_of_prod_eq_quadraticSuborder_of_irreducible`.

## Source correspondence

* `arXiv:2506.13532v4`, Section 3, Theorem 3.2 proof (`main.tex` lines 744–753):
  `quotientSpanNatCastQuadraticEquiv`, `card_quotient_span_natCast_ringOfIntegers`,
  `mem_quadraticSuborder_iff_mk_mem_primeSubring`, `primeSubfieldUnitsSubgroup`,
  `mulSubgroupDavenportConstant_primeSubfieldUnitsSubgroup`,
  `orderClosureDavenportConstant_le_add_one_of_prime_natCast`,
  `orderClosureDavenportConstant_eq_add_one_of_prime_natCast`,
  `orderClosureDavenportConstant_quadraticSuborder_eq_add_one`,
  `closureDavenportConstant_quadraticSuborder_eq_add_one`.
* `arXiv:2506.13532v4`, Section 3, Example 3.3 (`main.tex` lines 757–759):
  `squarefree_neg_seven`, `fact_not_isSquare_neg_seven`, `classNumber_neg_seven_eq_one`,
  `kroneckerSym_neg_seven_five`, `irreducible_quadraticIntGen_neg_seven`,
  `quadraticIntGen_neg_seven_sq`, `quadraticIntGen_neg_seven_pow_three`,
  `quadraticIntGen_neg_seven_pow_six`,
  `not_hasSubsetSubprod_quadraticIntGen_neg_seven_five`,
  `orderClosureDavenportConstant_quadraticSuborder_neg_seven_five`.
* `arXiv:2506.13532v4`, Section 3, Theorem 3.5 (`main.tex` lines 775–785):
  `associated_mem_of_isIrreducibleFactorization_quadraticSuborder`,
  `associated_mem_of_isIrreducibleFactorization_quadraticSuborder_of_irreducible`,
  `exists_associated_of_prod_eq_quadraticSuborder`,
  `exists_associated_of_prod_eq_quadraticSuborder_of_irreducible`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_13532

open _root_.NumberField
open TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder
open scoped _root_.NumberField

/-! ### 1. Quotient field isomorphism and subgroup Davenport reduction -/

section QuotientFieldAndDavenport

private def quadAlgebraRingEquivOfEq {R : Type*} [CommRing R] {a₁ b₁ a₂ b₂ : R}
    (ha : a₁ = a₂) (hb : b₁ = b₂) :
    QuadraticAlgebra R a₁ b₁ ≃+* QuadraticAlgebra R a₂ b₂ where
  toFun z := ⟨z.re, z.im⟩
  invFun w := ⟨w.re, w.im⟩
  left_inv z := by cases z; rfl
  right_inv w := by cases w; rfl
  map_mul' z w := by subst ha hb; ext <;> simp
  map_add' _ _ := by ext <;> rfl

private lemma ideal_map_span_natCast {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    (p : ℕ) : (Ideal.span {(p : A)}).map (e : A →+* B) = Ideal.span {(p : B)} := by
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

/-- Explicit ring isomorphism identifying $\mathcal{O}_{\mathbb{Q}(\sqrt{d})} / (p)$ with the
reduced quadratic algebra over $\mathbb{Z}/p\mathbb{Z}$. -/
noncomputable def quotientSpanNatCastQuadraticEquiv (d : ℤ) (hsf : Squarefree d)
    [Fact (¬ IsSquare d)] (p : ℕ) :
    𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0) ⧸
        Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))} ≃+*
      QuadraticAlgebra (ZMod p)
        (((if d % 4 = 1 then (d - 1) / 4 else d : ℤ) : ZMod p))
        (((if d % 4 = 1 then 1 else 0 : ℤ) : ZMod p)) :=
  if hd4 : d % 4 = 1 then
    let e := (_root_.QuadraticAlgebra.ringOfIntegersEquivHalf hsf hd4).toRingEquiv
    ((Ideal.quotientEquiv _ _ e (ideal_map_span_natCast e p).symm).trans
      (_root_.QuadraticAlgebra.quotientSpanNatCastEquiv ((d - 1) / 4) 1 p)).trans
      (quadAlgebraRingEquivOfEq (by simp [hd4]) (by simp [hd4]))
  else
    let e := (_root_.QuadraticAlgebra.ringOfIntegersEquiv hsf hd4).toRingEquiv
    ((Ideal.quotientEquiv _ _ e (ideal_map_span_natCast e p).symm).trans
      (_root_.QuadraticAlgebra.quotientSpanNatCastEquiv d 0 p)).trans
      (quadAlgebraRingEquivOfEq (by simp [hd4]) (by simp [hd4]))

/-- Unfolding of `quotientSpanNatCastQuadraticEquiv` on the residue of `a + b * ω_d`. -/
theorem quotientSpanNatCastQuadraticEquiv_mk_add_mul (d : ℤ) (hsf : Squarefree d)
    [Fact (¬ IsSquare d)] (p : ℕ) (a b : ℤ) :
    quotientSpanNatCastQuadraticEquiv d hsf p
        (Ideal.Quotient.mk _ ((a : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) +
          (b : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) * quadraticIntGen d hsf)) =
      ⟨(a : ZMod p), (b : ZMod p)⟩ := by
  let K := QuadraticAlgebra ℚ (d : ℚ) 0
  dsimp only [quotientSpanNatCastQuadraticEquiv]
  split_ifs with hd4
  · rw [RingEquiv.trans_apply, RingEquiv.trans_apply]
    have hgen : quadraticIntGen d hsf =
        (_root_.QuadraticAlgebra.ringOfIntegersEquivHalf hsf hd4).symm
          _root_.QuadraticAlgebra.omega :=
      quadraticIntGen_of_mod_four_eq_one hsf hd4
    rw [hgen]
    have he : (_root_.QuadraticAlgebra.ringOfIntegersEquivHalf hsf hd4).toRingEquiv
        ((a : 𝓞 K) + (b : 𝓞 K) *
          (_root_.QuadraticAlgebra.ringOfIntegersEquivHalf hsf hd4).symm
            _root_.QuadraticAlgebra.omega) =
        ⟨a, b⟩ := by
      simp only [AlgEquiv.coe_toRingEquiv, map_add, map_mul, map_intCast,
        AlgEquiv.apply_symm_apply]
      ext <;> simp
    erw [Ideal.quotientEquiv_mk, he, _root_.QuadraticAlgebra.quotientSpanNatCastEquiv_mk]
    ext <;> simp [quadAlgebraRingEquivOfEq]
  · rw [RingEquiv.trans_apply, RingEquiv.trans_apply]
    have hgen : quadraticIntGen d hsf =
        (_root_.QuadraticAlgebra.ringOfIntegersEquiv hsf hd4).symm
          _root_.QuadraticAlgebra.omega :=
      quadraticIntGen_of_mod_four_ne_one hsf hd4
    rw [hgen]
    have he : (_root_.QuadraticAlgebra.ringOfIntegersEquiv hsf hd4).toRingEquiv
        ((a : 𝓞 K) + (b : 𝓞 K) *
          (_root_.QuadraticAlgebra.ringOfIntegersEquiv hsf hd4).symm
            _root_.QuadraticAlgebra.omega) =
        ⟨a, b⟩ := by
      simp only [AlgEquiv.coe_toRingEquiv, map_add, map_mul, map_intCast,
        AlgEquiv.apply_symm_apply]
      ext <;> simp
    erw [Ideal.quotientEquiv_mk, he, _root_.QuadraticAlgebra.quotientSpanNatCastEquiv_mk]
    ext <;> simp [quadAlgebraRingEquivOfEq]

/-- `quotientSpanNatCastQuadraticEquiv` sends the residue of `ω_d` to `QuadraticAlgebra.omega`. -/
@[simp]
theorem quotientSpanNatCastQuadraticEquiv_mk_quadraticIntGen (d : ℤ) (hsf : Squarefree d)
    [Fact (¬ IsSquare d)] (p : ℕ) :
    quotientSpanNatCastQuadraticEquiv d hsf p
        (Ideal.Quotient.mk _ (quadraticIntGen d hsf)) =
      _root_.QuadraticAlgebra.omega := by
  have h := quotientSpanNatCastQuadraticEquiv_mk_add_mul d hsf p 0 1
  simp only [Int.cast_zero, Int.cast_one, one_mul, zero_add] at h
  rw [h]
  ext <;> simp

/-- For squarefree nonsquare `d : ℤ` and any `p : ℕ`, the quotient ring
$\mathcal{O}_{\mathbb{Q}(\sqrt{d})} / (p)$ has cardinality `p ^ 2` (read as `0` at `p = 0`). -/
theorem card_quotient_span_natCast_ringOfIntegers (d : ℤ) (hsf : Squarefree d)
    [Fact (¬ IsSquare d)] (p : ℕ) :
    Nat.card (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0) ⧸
        Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))}) = p ^ 2 := by
  by_cases hd4 : d % 4 = 1
  · let e := (_root_.QuadraticAlgebra.ringOfIntegersEquivHalf hsf hd4).toRingEquiv
    rw [Nat.card_congr (Ideal.quotientEquiv _ _ e (ideal_map_span_natCast e p).symm).toEquiv]
    exact _root_.QuadraticAlgebra.card_quotient_span_natCast ((d - 1) / 4) 1 p
  · let e := (_root_.QuadraticAlgebra.ringOfIntegersEquiv hsf hd4).toRingEquiv
    rw [Nat.card_congr (Ideal.quotientEquiv _ _ e (ideal_map_span_natCast e p).symm).toEquiv]
    exact _root_.QuadraticAlgebra.card_quotient_span_natCast d 0 p

private theorem card_quotient_span_natCast_quadratic (d : ℤ) [Fact (¬ IsSquare d)] (p : ℕ) :
    Nat.card (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0) ⧸
        Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))}) = p ^ 2 := by
  let K := QuadraticAlgebra ℚ (d : ℚ) 0
  have hK : Module.finrank ℚ K = 2 := _root_.QuadraticAlgebra.finrank_eq_two _ _
  have : Infinite (𝓞 K) := Infinite.of_injective _ Nat.cast_injective
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, Ideal.absNorm_span_natCast,
    RingOfIntegers.rank, hK]

/-- For nonzero `p`, $\mathcal{O}_{\mathbb{Q}(\sqrt{d})} / (p)$ is finite. -/
theorem finite_quotient_span_natCast_ringOfIntegers (d : ℤ) [Fact (¬ IsSquare d)] (p : ℕ)
    [NeZero p] :
    Finite (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0) ⧸
      Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))}) :=
  Nat.finite_of_card_ne_zero (by
    rw [card_quotient_span_natCast_quadratic d p]
    exact pow_ne_zero 2 (NeZero.ne p))

/-- If `p : ℕ` is prime and `(p : 𝓞 K)` is a prime element in `𝓞 K`, then `Ideal.span {(p)}` is
maximal in `𝓞 K`. -/
theorem isMaximal_span_natCast_of_prime {K : Type*} [Field K] [NumberField K] {p : ℕ}
    (hp : p.Prime) (hp_prime : Prime (p : 𝓞 K)) :
    (Ideal.span {(p : 𝓞 K)}).IsMaximal :=
  ((Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr hp.ne_zero)).mpr hp_prime).isMaximal
    (Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hp.ne_zero))

/-- An algebraic integer `x` belongs to `ℤ + n 𝓞 K` iff its residue modulo `(n)` lies in the
image of `ℤ`. -/
theorem mem_quadraticSuborder_iff_mk_mem_primeSubring {d : ℤ} [Fact (¬ IsSquare d)]
    {n : ℕ} [NeZero n] {x : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)} :
    x ∈ (quadraticSuborder d n).toRingOfIntegers ↔
      Ideal.Quotient.mk (Ideal.span {(n : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))}) x ∈
        Set.range (Int.castRingHom
          (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0) ⧸
            Ideal.span {(n : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))})) := by
  let K := QuadraticAlgebra ℚ (d : ℚ) 0
  let I : Ideal (𝓞 K) := Ideal.span {(n : 𝓞 K)}
  rw [mem_toRingOfIntegers_intAddMulOrder]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, y, rfl⟩
    refine ⟨a, ?_⟩
    change (a : 𝓞 K ⧸ I) = Ideal.Quotient.mk I ((a : 𝓞 K) + (n : 𝓞 K) * y)
    rw [← map_intCast (Ideal.Quotient.mk I) a, Ideal.Quotient.eq]
    refine Ideal.mem_span_singleton.mpr ⟨-y, ?_⟩
    ring
  · rintro ⟨a, ha⟩
    change (a : 𝓞 K ⧸ I) = Ideal.Quotient.mk I x at ha
    rw [← map_intCast (Ideal.Quotient.mk I) a, Ideal.Quotient.eq] at ha
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp ha
    exact ⟨a, -y, by linear_combination -hy⟩

/-- The subgroup of `(𝓞 ℚ(√d) ⧸ (p))ˣ` formed by images of units in `(ZMod p)ˣ`. -/
noncomputable def primeSubfieldUnitsSubgroup (d : ℤ) [Fact (¬ IsSquare d)] (p : ℕ) :
    Subgroup (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0) ⧸
      Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))})ˣ :=
  let K := QuadraticAlgebra ℚ (d : ℚ) 0
  let F := 𝓞 K ⧸ Ideal.span {(p : 𝓞 K)}
  let _ : CharP F p := RingOfIntegers.charP_quotient_span_natCast K p
  (Units.map (ZMod.castHom (dvd_refl p) F : ZMod p →* F)).range

/-- Definitional unfolding of `primeSubfieldUnitsSubgroup`. -/
theorem primeSubfieldUnitsSubgroup_def (d : ℤ) [Fact (¬ IsSquare d)] (p : ℕ) :
    primeSubfieldUnitsSubgroup d p =
      let K := QuadraticAlgebra ℚ (d : ℚ) 0
      let F := 𝓞 K ⧸ Ideal.span {(p : 𝓞 K)}
      let _ : CharP F p := RingOfIntegers.charP_quotient_span_natCast K p
      (Units.map (ZMod.castHom (dvd_refl p) F : ZMod p →* F)).range := by rfl

/-- When `p` is prime and `(p)` is a proper ideal of `𝓞 ℚ(√d)`, a residue unit `u` lies in
`primeSubfieldUnitsSubgroup d p` iff its underlying ring element lies in the image of `ℤ`. -/
theorem mem_primeSubfieldUnitsSubgroup_iff {d : ℤ} [Fact (¬ IsSquare d)] {p : ℕ} (hp : p.Prime)
    [Nontrivial (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0) ⧸
      Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))})]
    {u : (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0) ⧸
      Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))})ˣ} :
    u ∈ primeSubfieldUnitsSubgroup d p ↔
      (u : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0) ⧸
          Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))}) ∈
        Set.range (Int.castRingHom
          (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0) ⧸
            Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))})) := by
  let K := QuadraticAlgebra ℚ (d : ℚ) 0
  let F := 𝓞 K ⧸ Ideal.span {(p : 𝓞 K)}
  let _ : CharP F p := RingOfIntegers.charP_quotient_span_natCast K p
  let _ : Fact p.Prime := ⟨hp⟩
  have hcast : ∀ a : ℤ, ZMod.castHom (dvd_refl p) F (a : ZMod p) = (a : F) :=
    fun a ↦ map_intCast _ a
  refine ⟨?_, ?_⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨a, ha⟩ := ZMod.intCast_surjective (v : ZMod p)
    refine ⟨a, ?_⟩
    change (a : F) = _
    rw [Units.coe_map, ← ha]
    exact (hcast a).symm
  · rintro ⟨a, ha⟩
    change (a : F) = (u : F) at ha
    have ha0 : (a : ZMod p) ≠ 0 := by
      intro h0
      have hu0 : (u : F) = 0 := by
        rw [← ha, ← hcast a, h0, map_zero]
      exact u.ne_zero hu0
    obtain ⟨v, hv⟩ := (isUnit_iff_ne_zero.mpr ha0).exists_left_inv
    refine ⟨⟨(a : ZMod p), v, mul_comm v _ ▸ hv, hv⟩, Units.ext ?_⟩
    rw [Units.coe_map]
    change ZMod.castHom (dvd_refl p) F (a : ZMod p) = (u : F)
    rw [hcast a, ha]

/-- For prime `p`, `primeSubfieldUnitsSubgroup d p` has cardinality `p - 1`. -/
theorem card_primeSubfieldUnitsSubgroup {d : ℤ} [Fact (¬ IsSquare d)] {p : ℕ} (hp : p.Prime) :
    Nat.card (primeSubfieldUnitsSubgroup d p) = p - 1 := by
  let K := QuadraticAlgebra ℚ (d : ℚ) 0
  let F := 𝓞 K ⧸ Ideal.span {(p : 𝓞 K)}
  let _ : CharP F p := RingOfIntegers.charP_quotient_span_natCast K p
  let _ : Fact p.Prime := ⟨hp⟩
  let φ : ZMod p →* F := ZMod.castHom (dvd_refl p) F
  have hinj : Function.Injective (Units.map φ) :=
    Units.map_injective (ZMod.castHom_injective F)
  rw [primeSubfieldUnitsSubgroup_def,
    Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv.symm, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient, Nat.totient_prime hp]

/-- When `Ideal.span {(p : 𝓞 K)}` is maximal (with `p` prime), the quotient group
`(𝓞 K ⧸ Ideal.span {(p)})ˣ ⧸ primeSubfieldUnitsSubgroup d p` is finite and cyclic of order
`p + 1`. -/
theorem card_quotient_primeSubfieldUnitsSubgroup {d : ℤ} [Fact (¬ IsSquare d)] {p : ℕ}
    (hp : p.Prime)
    [hmax : (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))}).IsMaximal] :
    Nat.card ((𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0) ⧸
        Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))})ˣ ⧸
      primeSubfieldUnitsSubgroup d p) = p + 1 := by
  classical
  let K := QuadraticAlgebra ℚ (d : ℚ) 0
  let F := 𝓞 K ⧸ Ideal.span {(p : 𝓞 K)}
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ : Finite F := finite_quotient_span_natCast_ringOfIntegers d p
  let _ : Field F := Ideal.Quotient.field (Ideal.span {(p : 𝓞 K)})
  let _ : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = p ^ 2 := by
    rw [← Nat.card_eq_fintype_card]; exact card_quotient_span_natCast_quadratic d p
  have hcardU : Nat.card Fˣ = p ^ 2 - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, hcardF]
  have hcardH : Nat.card (primeSubfieldUnitsSubgroup d p) = p - 1 :=
    card_primeSubfieldUnitsSubgroup hp
  have hmul := (primeSubfieldUnitsSubgroup d p).index_mul_card
  rw [Subgroup.index_eq_card, hcardU, hcardH] at hmul
  have hp2 : 2 ≤ p := hp.two_le
  have hmul2 : (p + 1) * (p - 1) = p ^ 2 - 1 := by
    zify [show 1 ≤ p by omega, show 1 ≤ p ^ 2 by nlinarith]; ring
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p - 1) (hmul.trans hmul2.symm)

/-- When `Ideal.span {(p : 𝓞 K)}` is maximal (with `p` prime), the quotient group
`(𝓞 K ⧸ Ideal.span {(p)})ˣ ⧸ primeSubfieldUnitsSubgroup d p` is cyclic. -/
theorem isCyclic_quotient_primeSubfieldUnitsSubgroup {d : ℤ} [Fact (¬ IsSquare d)] {p : ℕ}
    (hp : p.Prime)
    [hmax : (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))}).IsMaximal] :
    IsCyclic ((𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0) ⧸
        Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))})ˣ ⧸
      primeSubfieldUnitsSubgroup d p) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ := finite_quotient_span_natCast_ringOfIntegers d p
  let _ := hmax.isPrime
  exact isCyclic_of_surjective (QuotientGroup.mk' (primeSubfieldUnitsSubgroup d p))
    (QuotientGroup.mk'_surjective _)

/-- When `Ideal.span {(p : 𝓞 K)}` is maximal (with `p` prime), the subgroup Davenport constant of
`primeSubfieldUnitsSubgroup d p` in `(𝓞 K ⧸ Ideal.span {(p)})ˣ` equals `p + 1`. -/
theorem mulSubgroupDavenportConstant_primeSubfieldUnitsSubgroup {d : ℤ} [Fact (¬ IsSquare d)]
    {p : ℕ} (hp : p.Prime)
    [hmax : (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))}).IsMaximal] :
    mulSubgroupDavenportConstant (primeSubfieldUnitsSubgroup d p) = p + 1 := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ := finite_quotient_span_natCast_ringOfIntegers d p
  let _ : IsCyclic (_ ⧸ primeSubfieldUnitsSubgroup d p) :=
    isCyclic_quotient_primeSubfieldUnitsSubgroup hp
  rw [mulSubgroupDavenportConstant_eq_quotient, IsCyclic.davenportConstant_eq_card,
    card_quotient_primeSubfieldUnitsSubgroup hp]

/-- Whenever `(p : 𝓞 ℚ(√d))` is prime for a rational prime `p`, the closure Davenport constant
$\bar{D}(\mathbb{Z}[p\omega_d])$ is at most `p + 1`. -/
theorem orderClosureDavenportConstant_le_add_one_of_prime_natCast {d : ℤ} [Fact (¬ IsSquare d)]
    {p : ℕ} (hp : p.Prime) [NeZero p]
    (hp_prime : Prime (p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))) :
    orderClosureDavenportConstant (quadraticSuborder d p) ≤ p + 1 := by
  let K := QuadraticAlgebra ℚ (d : ℚ) 0
  let I : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K)}
  let _ : I.IsMaximal := isMaximal_span_natCast_of_prime hp hp_prime
  let _ : Finite (𝓞 K ⧸ I) := finite_quotient_span_natCast_ringOfIntegers d p
  let _ : Field (𝓞 K ⧸ I) := Ideal.Quotient.field I
  let _ : Nontrivial (𝓞 K ⧸ I) := inferInstance
  rw [orderClosureDavenportConstant_def,
    show ((p : ℕ∞) + 1 : ℕ∞) = ((p + 1 : ℕ) : ℕ∞) by norm_cast,
    generalizedDavenportConstant_le_natCast_iff]
  intro π _
  rw [hasSubsetSubprod_iff]
  let mk := Ideal.Quotient.mk I
  by_cases hzero : ∃ i : Fin (p + 1), mk (π i) = 0
  · obtain ⟨i, hi⟩ := hzero
    refine ⟨{i}, Finset.singleton_nonempty i, ?_⟩
    rw [Finset.prod_singleton, SetLike.mem_coe, mem_quadraticSuborder_iff_mk_mem_primeSubring]
    exact ⟨0, by rw [map_zero]; exact hi.symm⟩
  · push Not at hzero
    have hunit : ∀ i : Fin (p + 1), IsUnit (mk (π i)) := fun i ↦ isUnit_iff_ne_zero.mpr (hzero i)
    let u : Fin (p + 1) → (𝓞 K ⧸ I)ˣ := fun i ↦ (hunit i).unit
    have hD : mulSubgroupDavenportConstant (primeSubfieldUnitsSubgroup d p) ≤ p + 1 :=
      (mulSubgroupDavenportConstant_primeSubfieldUnitsSubgroup hp).le
    have hsub := (mulSubgroupDavenportConstant_le_iff (Nat.succ_pos p)).mp hD u
    rw [hasMulSubgroupSubseq_iff] at hsub
    obtain ⟨S, hSne, hSmem⟩ := hsub
    refine ⟨S, hSne, SetLike.mem_coe.mpr (mem_quadraticSuborder_iff_mk_mem_primeSubring.mpr ?_)⟩
    have hmem' := (mem_primeSubfieldUnitsSubgroup_iff hp).mp hSmem
    have hprod : ((∏ i ∈ S, u i : (𝓞 K ⧸ I)ˣ) : 𝓞 K ⧸ I) = mk (∏ i ∈ S, π i) := by
      change (Units.coeHom (𝓞 K ⧸ I)) (∏ i ∈ S, u i) = mk (∏ i ∈ S, π i)
      rw [map_prod, map_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      exact (hunit i).unit_spec
    rwa [← hprod]

/-- Whenever `(p : 𝓞 ℚ(√d))` is prime for a rational prime `p`, the closure Davenport constant
$\bar{D}(\mathbb{Z}[p\omega_d])$ equals `p + 1`. -/
theorem orderClosureDavenportConstant_eq_add_one_of_prime_natCast {d : ℤ} [Fact (¬ IsSquare d)]
    {p : ℕ} (hp : p.Prime) [NeZero p]
    (hp_prime : Prime (p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))) :
    orderClosureDavenportConstant (quadraticSuborder d p) = p + 1 := by
  let K := QuadraticAlgebra ℚ (d : ℚ) 0
  let I : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K)}
  let _ : I.IsMaximal := isMaximal_span_natCast_of_prime hp hp_prime
  let _ : Finite (𝓞 K ⧸ I) := finite_quotient_span_natCast_ringOfIntegers d p
  let _ : Field (𝓞 K ⧸ I) := Ideal.Quotient.field I
  let _ : Nontrivial (𝓞 K ⧸ I) := inferInstance
  let H := primeSubfieldUnitsSubgroup d p
  let _ : IsCyclic ((𝓞 K ⧸ I)ˣ ⧸ H) := isCyclic_quotient_primeSubfieldUnitsSubgroup hp
  refine le_antisymm (orderClosureDavenportConstant_le_add_one_of_prime_natCast hp hp_prime) ?_
  suffices hlt : (p : ℕ∞) < orderClosureDavenportConstant (quadraticSuborder d p) by
    rw [← Order.succ_eq_add_one]
    exact Order.succ_le_of_lt hlt
  rw [orderClosureDavenportConstant_def, natCast_lt_generalizedDavenportConstant_iff]
  obtain ⟨gBar, hgBar⟩ := IsCyclic.exists_generator (α := (𝓞 K ⧸ I)ˣ ⧸ H)
  have hord : orderOf gBar = p + 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hgBar, card_quotient_primeSubfieldUnitsSubgroup hp]
  obtain ⟨u₀, hu₀⟩ := QuotientGroup.mk_surjective gBar
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (u₀ : 𝓞 K ⧸ I)
  have hcop : IsCoprime r (p : 𝓞 K) := by
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective ((u₀⁻¹ : (𝓞 K ⧸ I)ˣ) : 𝓞 K ⧸ I)
    have h1 : Ideal.Quotient.mk I (s * r - 1) = 0 := by
      rw [map_sub, map_one, map_mul, hr, hs, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        sub_self]
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h1)
    exact ⟨s, -t, by linear_combination ht⟩
  obtain ⟨q, hq_prime, hdvd⟩ := exists_prime_dvd_sub_of_isCoprime_quadratic hp_prime hcop
  have hqmk : Ideal.Quotient.mk I q = (u₀ : 𝓞 K ⧸ I) := by
    rw [← hr, Ideal.Quotient.eq]
    exact Ideal.mem_span_singleton.mpr hdvd
  refine ⟨fun _ : Fin p ↦ q, isIrreducibleProd_iff.mpr fun _ ↦ hq_prime.irreducible, ?_⟩
  rw [hasSubsetSubprod_iff]
  rintro ⟨S, hSne, hSmem⟩
  rw [SetLike.mem_coe, mem_quadraticSuborder_iff_mk_mem_primeSubring] at hSmem
  have hmk_pow : Ideal.Quotient.mk I (∏ _ ∈ S, q) = ((u₀ ^ S.card : (𝓞 K ⧸ I)ˣ) : 𝓞 K ⧸ I) := by
    rw [Finset.prod_const, map_pow, hqmk, Units.val_pow_eq_pow_val]
  have hpowH : u₀ ^ S.card ∈ H :=
    (mem_primeSubfieldUnitsSubgroup_iff hp).mpr (hmk_pow ▸ hSmem)
  have hgpow : gBar ^ S.card = 1 := by
    rw [← hu₀, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact hpowH
  have hdvd_ord : p + 1 ∣ S.card := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hgpow
  have hpos : 0 < S.card := Finset.card_pos.mpr hSne
  have hle : S.card ≤ p := (Finset.card_le_univ S).trans_eq (Fintype.card_fin p)
  have := Nat.le_of_dvd hpos hdvd_ord
  omega

end QuotientFieldAndDavenport

/-! ### 2. Theorem 3.2: $\bar{D}(\mathbb{Z}[p\omega]) = p + 1$ -/

section Theorem32

/-- **Theorem 3.2**: for squarefree $d < -3$ with $h(\mathbb{Q}(\sqrt{d})) = 1$ and
a rational prime $p$ with $(d / p) = -1$, the closure Davenport constant
$\bar{D}(\mathbb{Z}[p\omega_d])$ equals $p + 1$. -/
theorem orderClosureDavenportConstant_quadraticSuborder_eq_add_one {d : ℤ} (hsf : Squarefree d)
    (hd : d < -3) [Fact (¬ IsSquare d)]
    (hCl : NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1)
    {p : ℕ} (hp : p.Prime) [NeZero p] (hkr : TauCeti.kroneckerSym d p = -1) :
    orderClosureDavenportConstant (quadraticSuborder d p) = p + 1 :=
  orderClosureDavenportConstant_eq_add_one_of_prime_natCast hp
    (prime_natCast_of_kroneckerSym_eq_neg_one hsf hd hCl hp hkr)

/-- Subalgebra form of Theorem 3.2:
`closureDavenportConstant (quadraticSuborder d p).toSubalgebra = p + 1`. -/
theorem closureDavenportConstant_quadraticSuborder_eq_add_one {d : ℤ} (hsf : Squarefree d)
    (hd : d < -3) [Fact (¬ IsSquare d)]
    (hCl : NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1)
    {p : ℕ} (hp : p.Prime) [NeZero p] (hkr : TauCeti.kroneckerSym d p = -1) :
    closureDavenportConstant (quadraticSuborder d p).toSubalgebra = p + 1 := by
  rw [← orderClosureDavenportConstant_eq_toSubalgebra]
  exact orderClosureDavenportConstant_quadraticSuborder_eq_add_one hsf hd hCl hp hkr

end Theorem32

/-! ### 3. Example 3.3 ($d = -7, p = 5$) -/

section Example33

/-- `-7 : ℤ` is squarefree. -/
theorem squarefree_neg_seven : Squarefree (-7 : ℤ) :=
  Int.squarefree_natAbs.mp (show Squarefree 7 from (by decide : Nat.Prime 7).squarefree)

/-- `-7 : ℤ` is not a square in `ℤ`, packaged as `Fact`. -/
theorem fact_not_isSquare_neg_seven : Fact (¬ IsSquare (-7 : ℤ)) :=
  fact_not_isSquare_of_lt_zero (by decide)

/-- The imaginary quadratic field $\mathbb{Q}(\sqrt{-7})$ has class number `1`. -/
theorem classNumber_neg_seven_eq_one :
    let _ : Fact (¬ IsSquare (-7 : ℤ)) := fact_not_isSquare_neg_seven
    NumberField.classNumber (QuadraticAlgebra ℚ ((-7 : ℤ) : ℚ) 0) = 1 := by
  let _ : Fact (¬ IsSquare (-7 : ℤ)) := fact_not_isSquare_neg_seven
  exact _root_.QuadraticAlgebra.classNumber_eq_one_of_mod_four_eq_one_of_natAbs_le_nine
    (by decide) (by decide)

/-- The Kronecker symbol `(-7 / 5)` equals `-1`. -/
theorem kroneckerSym_neg_seven_five : TauCeti.kroneckerSym (-7) 5 = -1 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  change TauCeti.kroneckerSym (-7) ((5 : ℕ) : ℤ) = -1
  rw [TauCeti.kroneckerSym_eq_legendreSym _ 5 (by decide)]
  exact (legendreSym.eq_neg_one_iff 5).mpr (by decide)

/-- The canonical generator $\omega = (1 + \sqrt{-7})/2$ has norm `2`. -/
theorem norm_quadraticIntGen_neg_seven :
    let _ : Fact (¬ IsSquare (-7 : ℤ)) := fact_not_isSquare_neg_seven
    Algebra.norm ℤ (quadraticIntGen (-7) squarefree_neg_seven) = 2 := by
  dsimp only
  let _ : Fact (¬ IsSquare (-7 : ℤ)) := fact_not_isSquare_neg_seven
  have hd4 : (-7 : ℤ) % 4 = 1 := by decide
  rw [quadraticIntGen_of_mod_four_eq_one squarefree_neg_seven hd4,
    _root_.QuadraticAlgebra.norm_ringOfIntegersEquivHalf_symm]
  norm_num

/-- The canonical generator $\omega = (1 + \sqrt{-7})/2$ is irreducible in
$\mathcal{O}_{\mathbb{Q}(\sqrt{-7})}$. -/
theorem irreducible_quadraticIntGen_neg_seven :
    let _ : Fact (¬ IsSquare (-7 : ℤ)) := fact_not_isSquare_neg_seven
    Irreducible (quadraticIntGen (-7) squarefree_neg_seven) := by
  dsimp only
  let _ : Fact (¬ IsSquare (-7 : ℤ)) := fact_not_isSquare_neg_seven
  have hd4 : (-7 : ℤ) % 4 = 1 := by decide
  rw [quadraticIntGen_of_mod_four_eq_one squarefree_neg_seven hd4]
  refine (MulEquiv.irreducible_iff
    (_root_.QuadraticAlgebra.ringOfIntegersEquivHalf
      squarefree_neg_seven hd4).symm.toMulEquiv).mpr ?_
  have hnorm : (_root_.QuadraticAlgebra.omega :
      QuadraticAlgebra ℤ ((-7 - 1) / 4) 1).norm = 2 := by decide
  exact _root_.QuadraticAlgebra.irreducible_of_prime_norm (hnorm ▸ Int.prime_two)

/-- In $\mathcal{O}_{\mathbb{Q}(\sqrt{-7})}$, $\omega^2 = -2 + \omega$. -/
theorem quadraticIntGen_neg_seven_sq :
    let _ : Fact (¬ IsSquare (-7 : ℤ)) := fact_not_isSquare_neg_seven
    let ω := quadraticIntGen (-7) squarefree_neg_seven
    ω ^ 2 = -2 + ω := by
  dsimp only
  let _ : Fact (¬ IsSquare (-7 : ℤ)) := fact_not_isSquare_neg_seven
  have hd4 : (-7 : ℤ) % 4 = 1 := by decide
  rw [quadraticIntGen_of_mod_four_eq_one squarefree_neg_seven hd4]
  apply (_root_.QuadraticAlgebra.ringOfIntegersEquivHalf squarefree_neg_seven hd4).injective
  simp only [map_pow, map_add, map_neg, map_ofNat, AlgEquiv.apply_symm_apply]
  ext <;> decide

/-- In $\mathcal{O}_{\mathbb{Q}(\sqrt{-7})}$, $\omega^3 = -2 - \omega$. -/
theorem quadraticIntGen_neg_seven_pow_three :
    let _ : Fact (¬ IsSquare (-7 : ℤ)) := fact_not_isSquare_neg_seven
    let ω := quadraticIntGen (-7) squarefree_neg_seven
    ω ^ 3 = -2 - ω := by
  dsimp only
  let _ : Fact (¬ IsSquare (-7 : ℤ)) := fact_not_isSquare_neg_seven
  have hd4 : (-7 : ℤ) % 4 = 1 := by decide
  rw [quadraticIntGen_of_mod_four_eq_one squarefree_neg_seven hd4]
  apply (_root_.QuadraticAlgebra.ringOfIntegersEquivHalf squarefree_neg_seven hd4).injective
  simp only [map_pow, map_sub, map_neg, map_ofNat, AlgEquiv.apply_symm_apply]
  ext <;> decide

/-- In $\mathcal{O}_{\mathbb{Q}(\sqrt{-7})}$, $\omega^6 = 2 + 5\omega$. -/
theorem quadraticIntGen_neg_seven_pow_six :
    let _ : Fact (¬ IsSquare (-7 : ℤ)) := fact_not_isSquare_neg_seven
    let ω := quadraticIntGen (-7) squarefree_neg_seven
    ω ^ 6 = 2 + 5 * ω := by
  dsimp only
  let _ : Fact (¬ IsSquare (-7 : ℤ)) := fact_not_isSquare_neg_seven
  have hd4 : (-7 : ℤ) % 4 = 1 := by decide
  rw [quadraticIntGen_of_mod_four_eq_one squarefree_neg_seven hd4]
  apply (_root_.QuadraticAlgebra.ringOfIntegersEquivHalf squarefree_neg_seven hd4).injective
  simp only [map_pow, map_add, map_mul, map_ofNat, AlgEquiv.apply_symm_apply]
  ext <;> decide

/-- The length-`5` irreducible product $(\omega, \omega, \omega, \omega, \omega)$ has no nonempty
subproduct in $\mathbb{Z}[5\omega] \subseteq \mathcal{O}_{\mathbb{Q}(\sqrt{-7})}$. -/
theorem not_hasSubsetSubprod_quadraticIntGen_neg_seven_five :
    let _ : Fact (¬ IsSquare (-7 : ℤ)) := fact_not_isSquare_neg_seven
    ¬ HasSubsetSubprod (quadraticSuborder (-7) 5).toRingOfIntegers
      (fun _ : Fin 5 ↦ quadraticIntGen (-7) squarefree_neg_seven) := by
  dsimp only
  let _ : Fact (¬ IsSquare (-7 : ℤ)) := fact_not_isSquare_neg_seven
  have hd4 : (-7 : ℤ) % 4 = 1 := by decide
  rw [hasSubsetSubprod_iff]
  rintro ⟨S, hSne, hSmem⟩
  obtain ⟨a, y, hxy⟩ := mem_toRingOfIntegers_intAddMulOrder.mp hSmem
  have him : (5 : ℤ) ∣ (_root_.QuadraticAlgebra.ringOfIntegersEquivHalf squarefree_neg_seven hd4
      (quadraticIntGen (-7) squarefree_neg_seven ^ S.card)).im := by
    have hprod : ∏ _ ∈ S, quadraticIntGen (-7) squarefree_neg_seven =
        quadraticIntGen (-7) squarefree_neg_seven ^ S.card := Finset.prod_const _
    have h5 : ((5 : ℕ) : 𝓞 (QuadraticAlgebra ℚ ((-7 : ℤ) : ℚ) 0)) =
        ((5 : ℤ) : 𝓞 (QuadraticAlgebra ℚ ((-7 : ℤ) : ℚ) 0)) := by norm_cast
    rw [← hprod, hxy, h5, map_add, map_mul, map_intCast, map_intCast]
    simp only [_root_.QuadraticAlgebra.im_add, _root_.QuadraticAlgebra.im_intCast,
      _root_.QuadraticAlgebra.im_mul, _root_.QuadraticAlgebra.re_intCast, Int.cast_id,
      zero_add, zero_mul, mul_zero, add_zero]
    exact dvd_mul_right _ _
  rw [quadraticIntGen_of_mod_four_eq_one squarefree_neg_seven hd4, map_pow,
    AlgEquiv.apply_symm_apply] at him
  have hpos : 0 < S.card := Finset.card_pos.mpr hSne
  have hle : S.card ≤ 5 := (Finset.card_le_univ S).trans_eq (Fintype.card_fin 5)
  interval_cases S.card <;> revert him <;> decide

/-- **Example 3.3**: for $d = -7$ and $p = 5$, all hypotheses of Theorem 3.2 hold and
$\bar{D}(\mathbb{Z}[5\omega]) = 6$. -/
theorem orderClosureDavenportConstant_quadraticSuborder_neg_seven_five :
    let _ : Fact (¬ IsSquare (-7 : ℤ)) := fact_not_isSquare_neg_seven
    orderClosureDavenportConstant (quadraticSuborder (-7) 5) = 6 := by
  dsimp only
  let _ : Fact (¬ IsSquare (-7 : ℤ)) := fact_not_isSquare_neg_seven
  have h := orderClosureDavenportConstant_quadraticSuborder_eq_add_one
    squarefree_neg_seven (by decide) classNumber_neg_seven_eq_one
    (by decide : Nat.Prime 5) kroneckerSym_neg_seven_five
  norm_num at h
  exact h

/-- Subalgebra form of Example 3.3: $\bar{D}(\mathbb{Z}[5\omega]) = 6$. -/
theorem closureDavenportConstant_quadraticSuborder_neg_seven_five :
    let _ : Fact (¬ IsSquare (-7 : ℤ)) := fact_not_isSquare_neg_seven
    closureDavenportConstant (quadraticSuborder (-7) 5).toSubalgebra = 6 := by
  dsimp only
  let _ : Fact (¬ IsSquare (-7 : ℤ)) := fact_not_isSquare_neg_seven
  rw [← orderClosureDavenportConstant_eq_toSubalgebra]
  exact orderClosureDavenportConstant_quadraticSuborder_neg_seven_five

end Example33

/-! ### 4. Theorem 3.5: Prime factors inside $\mathbb{Z}[p\omega]$ -/

section Theorem35

private lemma prime_dvd_multiset_prod {R : Type*} [CommMonoidWithZero R] {p : R}
    (hp : Prime p) : ∀ {L : Multiset R}, p ∣ L.prod → ∃ a ∈ L, p ∣ a := by
  intro L
  induction L using Multiset.induction_on with
  | empty =>
    rw [Multiset.prod_zero]
    intro h1
    exact absurd (isUnit_of_dvd_one h1) hp.not_isUnit
  | cons x s ih =>
    rw [Multiset.prod_cons]
    intro hmul
    rcases hp.dvd_or_dvd hmul with hx | hs
    · exact ⟨x, Multiset.mem_cons_self x s, hx⟩
    · obtain ⟨a, ha, hpa⟩ := ih hs
      exact ⟨a, Multiset.mem_cons_of_mem ha, hpa⟩

private theorem associated_mem_of_isIrreducibleFactorization_intAddMulOrder {K : Type*}
    [Field K] [NumberField K] {p : ℕ} (hp : p.Prime) [NeZero p]
    (β : (intAddMulOrder K p).toRingOfIntegers) {π : 𝓞 K} (hπ_prime : Prime π)
    (hπO : π ∈ (intAddMulOrder K p).toRingOfIntegers) (hcop : IsCoprime π (p : 𝓞 K))
    (hdvd : π ∣ (β : 𝓞 K)) {L : Multiset (intAddMulOrder K p).toRingOfIntegers}
    (hL : IsIrreducibleFactorization β L) :
    ∃ α ∈ L, Associated α ⟨π, hπO⟩ := by
  let O := (intAddMulOrder K p).toRingOfIntegers
  have hprod_dvd : π ∣ (L.map (O.val : O →+* 𝓞 K)).prod := by
    rw [← map_multiset_prod]
    exact hdvd.trans (hL.2.symm.map (O.val : O →+* 𝓞 K)).dvd
  obtain ⟨y, hy, hπy⟩ := prime_dvd_multiset_prod hπ_prime hprod_dvd
  obtain ⟨α, hαL, rfl⟩ := Multiset.mem_map.mp hy
  obtain ⟨w, hw⟩ := hπy
  have hπ_not_mem : π ∉ Ideal.span {(p : 𝓞 K)} := by
    intro hmem
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
    obtain ⟨u, v, huv⟩ := hcop
    have hp_unit : IsUnit (p : 𝓞 K) :=
      isUnit_of_dvd_one ⟨u * c + v, by linear_combination -huv + u * hc⟩
    have hp_dvd_one : p ∣ 1 := RingOfIntegers.natCast_dvd_natCast.mp hp_unit.dvd
    exact hp.not_dvd_one hp_dvd_one
  have hwO : w ∈ O := by
    by_contra hnot
    have hmulO : π * w ∈ O := by
      have : (O.val α : 𝓞 K) = π * w := hw
      rw [← this]
      exact α.2
    exact hπ_not_mem ((mul_mem_intAddMulOrder_iff_mem_span_natCast hp hπO hnot).mp hmulO)
  let πO : O := ⟨π, hπO⟩
  let wO : O := ⟨w, hwO⟩
  have hα_eq : α = πO * wO := Subtype.ext hw
  have hα_irr : Irreducible α := hL.1 α hαL
  have hπO_nu : ¬ IsUnit πO := fun hu ↦
    hπ_prime.not_isUnit ((order_isUnit_coe_iff (intAddMulOrder K p) πO).mpr hu)
  have hwO_unit : IsUnit wO := (hα_irr.isUnit_or_isUnit hα_eq).resolve_left hπO_nu
  exact ⟨α, hαL, hα_eq ▸ associated_mul_unit_left πO wO hwO_unit⟩

/-- **Theorem 3.5**: in $\mathbb{Z}[p\omega_d]$, if a prime $\pi \in \mathcal{O}_K$ coprime to
$p$ lies in $\mathbb{Z}[p\omega_d]$ and divides $\beta \in \mathbb{Z}[p\omega_d]$, then $\pi$
appears (up to units of $\mathbb{Z}[p\omega_d]$) in every irreducible factorization `L` of `β` in
$\mathbb{Z}[p\omega_d]$. -/
theorem associated_mem_of_isIrreducibleFactorization_quadraticSuborder {d : ℤ}
    [Fact (¬ IsSquare d)] {p : ℕ} (hp : p.Prime) [NeZero p]
    (β : (quadraticSuborder d p).toRingOfIntegers)
    {π : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)} (hπ_prime : Prime π)
    (hπO : π ∈ (quadraticSuborder d p).toRingOfIntegers)
    (hcop : IsCoprime π (p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)))
    (hdvd : π ∣ (β : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)))
    {L : Multiset (quadraticSuborder d p).toRingOfIntegers}
    (hL : IsIrreducibleFactorization β L) :
    ∃ α ∈ L, Associated α ⟨π, hπO⟩ :=
  associated_mem_of_isIrreducibleFactorization_intAddMulOrder hp β hπ_prime hπO hcop hdvd hL

/-- Class-number-one irreducible version of Theorem 3.5: in $\mathbb{Z}[p\omega_d]$ when
$h(\mathbb{Q}(\sqrt{d})) = 1$, any irreducible $\pi \in \mathbb{Z}[p\omega_d]$ coprime to $p$
dividing $\beta \in \mathbb{Z}[p\omega_d]$ appears up to units in every irreducible factorization
of $\beta$ in $\mathbb{Z}[p\omega_d]$. -/
theorem associated_mem_of_isIrreducibleFactorization_quadraticSuborder_of_irreducible {d : ℤ}
    [Fact (¬ IsSquare d)]
    (hCl : NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1)
    {p : ℕ} (hp : p.Prime) [NeZero p]
    (β : (quadraticSuborder d p).toRingOfIntegers)
    {π : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)} (hπ_irr : Irreducible π)
    (hπO : π ∈ (quadraticSuborder d p).toRingOfIntegers)
    (hcop : IsCoprime π (p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)))
    (hdvd : π ∣ (β : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)))
    {L : Multiset (quadraticSuborder d p).toRingOfIntegers}
    (hL : IsIrreducibleFactorization β L) :
    ∃ α ∈ L, Associated α ⟨π, hπO⟩ := by
  let _ : UniqueFactorizationMonoid (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) :=
    uniqueFactorizationMonoid_iff_classNumber_eq_one.mpr hCl
  exact associated_mem_of_isIrreducibleFactorization_quadraticSuborder hp β
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr) hπO hcop hdvd hL

/-- Exact `Fin`-product version of Theorem 3.5: if `∏ i : Fin m, α i = β` is an irreducible
factorization of `β` in $\mathbb{Z}[p\omega_d]$, then some `α t` is associated to `⟨π, hπO⟩`. -/
theorem exists_associated_of_prod_eq_quadraticSuborder {d : ℤ} [Fact (¬ IsSquare d)]
    {p : ℕ} (hp : p.Prime) [NeZero p]
    (β : (quadraticSuborder d p).toRingOfIntegers)
    {π : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)} (hπ_prime : Prime π)
    (hπO : π ∈ (quadraticSuborder d p).toRingOfIntegers)
    (hcop : IsCoprime π (p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)))
    (hdvd : π ∣ (β : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)))
    {m : ℕ} {α : Fin m → (quadraticSuborder d p).toRingOfIntegers}
    (hα : IsIrreducibleProd α) (hprod : ∏ i, α i = β) :
    ∃ t : Fin m, Associated (α t) ⟨π, hπO⟩ := by
  let L : Multiset (quadraticSuborder d p).toRingOfIntegers :=
    (Finset.univ : Finset (Fin m)).val.map α
  have hL : IsIrreducibleFactorization β L := by
    refine ⟨fun a ha ↦ ?_, ?_⟩
    · obtain ⟨t, -, rfl⟩ := Multiset.mem_map.mp ha
      exact (isIrreducibleProd_iff.mp hα) t
    · change Associated (∏ i, α i) β
      rw [hprod]
  obtain ⟨a, haL, ha_assoc⟩ :=
    associated_mem_of_isIrreducibleFactorization_quadraticSuborder hp β hπ_prime hπO hcop hdvd hL
  obtain ⟨t, -, rfl⟩ := Multiset.mem_map.mp haL
  exact ⟨t, ha_assoc⟩

/-- Class-number-one irreducible `Fin`-product version of Theorem 3.5. -/
theorem exists_associated_of_prod_eq_quadraticSuborder_of_irreducible {d : ℤ}
    [Fact (¬ IsSquare d)]
    (hCl : NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1)
    {p : ℕ} (hp : p.Prime) [NeZero p]
    (β : (quadraticSuborder d p).toRingOfIntegers)
    {π : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)} (hπ_irr : Irreducible π)
    (hπO : π ∈ (quadraticSuborder d p).toRingOfIntegers)
    (hcop : IsCoprime π (p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)))
    (hdvd : π ∣ (β : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)))
    {m : ℕ} {α : Fin m → (quadraticSuborder d p).toRingOfIntegers}
    (hα : IsIrreducibleProd α) (hprod : ∏ i, α i = β) :
    ∃ t : Fin m, Associated (α t) ⟨π, hπO⟩ := by
  let _ : UniqueFactorizationMonoid (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) :=
    uniqueFactorizationMonoid_iff_classNumber_eq_one.mpr hCl
  exact exists_associated_of_prod_eq_quadraticSuborder hp β
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr) hπO hcop hdvd hα hprod

end Theorem35

end Papers.arxiv_2506_13532
