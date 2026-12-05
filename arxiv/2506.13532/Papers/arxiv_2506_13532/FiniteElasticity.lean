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

public import Mathlib.Basic.Real.ENatENNReal
public import Papers.arxiv_2506_13532.GaloisInvariantOrders
public import Papers.arxiv_2506_13532.QuadraticOrdersAndPrimes
public import Papers.arxiv_2506_13532.RingOfIntegersOrderDefs

import PaperLib.NumberTheory.QuadraticOrder.ConductorLattice.OverorderPicard
import PaperLib.NumberTheory.Zsqrtd.ImaginaryOrder
import Mathlib.NumberTheory.NumberField.Norm
import TauCeti.NumberTheory.NumberField.Global.Orders.AwayConductor.Basic
import TauCeti.NumberTheory.NumberField.Global.Orders.Conductor
import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.Units
import TauCeti.NumberTheory.NumberField.Global.Orders.RayClass

/-!
# Finite Elasticity of Orders with Prime Conductor and Generalized Davenport Bounds

Formalization of Section 2 of Jared Kettinger, *A Generalized Davenport Constant of the Second
Kind* (`arXiv:2506.13532v4`), covering Lemma 2.1, the away-from-conductor elasticity bound,
Theorem 2.3 & Porism 2.4, Example 2.5 (`ℤ[3i]` vs. `ℤ[5i]`), and Theorem 2.11.

## Main declarations and source correspondence

* Lemma 2.1 (`main.tex` lines 587–595): `conductor_mul_mem_toRingOfIntegers`,
  `irreducible_mul_prod_iff_not_hasUnitSubsetSubprod`,
  `hasUnitSubsetSubprod_iff_hasSubsetSubprod_of_orderUnitRange_eq_top`,
  `irreducible_mul_prod_iff_not_hasSubsetSubprod`.
* Away-from-conductor elasticity bound (`main.tex` lines 611–639):
  `card_normalizedFactors_span_le_davenportConst_pic`,
  `two_mul_card_le_max_davenportConst_pic_mul_card`,
  `elementElasticity_le_max_davenportConst_pic_div_two_of_sup_eq_top`,
  `elementElasticity_le_card_pic_div_two_of_sup_eq_top`.
* Theorem 2.3 & Porism 2.4 (`main.tex` lines 611–639):
  `monoidElasticity_le_max_davenportConst_pic_closureDavenportConstant`,
  `monoidElasticity_lt_top_of_orderClosureDavenportConstant_lt_top`,
  `monoidElasticity_toSubalgebra_lt_top_of_orderClosureDavenportConstant_lt_top`.
* Example 2.5 (`main.tex` lines 643–645):
  `isPrime_conductor_quadraticSuborder_neg_one_three`,
  `orderClosureDavenportConstant_quadraticSuborder_neg_one_three_le_four`,
  `monoidElasticity_quadraticSuborder_neg_one_three_lt_top`,
  `monoidElasticity_toSubalgebra_quadraticSuborder_neg_one_three_lt_top`,
  `monoidElasticity_quadraticSuborder_neg_one_five_eq_top`,
  `monoidElasticity_toSubalgebra_quadraticSuborder_neg_one_five_eq_top`,
  `orderClosureDavenportConstant_quadraticSuborder_neg_one_five_eq_top`.
* Theorem 2.11 (`main.tex` lines 700–712):
  `orderClosureDavenportConstant_lt_top_of_monoidElasticity_lt_top`,
  `orderClosureDavenportConstant_le_finrank_mul_monoidElasticity`,
  `orderClosureDavenportConstant_lt_top_of_monoidElasticity_toSubalgebra_lt_top`,
  `orderClosureDavenportConstant_le_finrank_mul_monoidElasticity_toSubalgebra`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_13532

open _root_.NumberField
open TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder
open scoped ENNReal NNReal _root_.NumberField nonZeroDivisors

/-! ### 1. Irreducibility criterion in orders of class-number-1 fields (Lemma 2.1) -/

section LemmaTwoOne

variable {K : Type*} [Field K] [NumberField K]

/-- Every multiple of an element in the conductor of an order `O` by an algebraic integer lies in
`O.toRingOfIntegers`. -/
theorem conductor_mul_mem_toRingOfIntegers {O : NumberFieldOrder K} {r : 𝓞 K}
    (hr : r ∈ O.conductor) (y : 𝓞 K) : r * y ∈ O.toRingOfIntegers :=
  O.mem_toRingOfIntegers.mpr (by
    simpa [RingOfIntegers.coe_eq_algebraMap, map_mul] using (O.mem_conductor_iff r).mp hr y)

private theorem dvd_finset_prod_primes {R : Type*} [CommMonoidWithZero R] [IsCancelMulZero R]
    {ι : Type*} (s : Finset ι) {p : ι → R} (hp : ∀ i ∈ s, Prime (p i)) {d : R}
    (hd : d ∣ ∏ i ∈ s, p i) : ∃ S ⊆ s, ∃ u : Rˣ, d = (u : R) * ∏ i ∈ S, p i := by
  classical
  induction s using Finset.induction_on generalizing d with
  | empty =>
    rw [Finset.prod_empty] at hd
    obtain ⟨u, rfl⟩ := isUnit_of_dvd_one hd
    exact ⟨∅, Finset.empty_subset _, u, by simp⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hd
    rcases hd with ⟨c, hc⟩
    have hpa : Prime (p a) := hp a (Finset.mem_insert_self a s)
    have hdvd : p a ∣ d * c := ⟨∏ i ∈ s, p i, hc.symm⟩
    rcases hpa.dvd_or_dvd hdvd with ⟨d', rfl⟩ | ⟨c', rfl⟩
    · have hmul : ∏ i ∈ s, p i = d' * c :=
        mul_left_cancel₀ hpa.ne_zero (by rw [← mul_assoc, hc])
      obtain ⟨S, hSs, u, rfl⟩ := ih (fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)) ⟨c, hmul⟩
      have haS : a ∉ S := fun h ↦ ha (hSs h)
      refine ⟨insert a S, Finset.insert_subset_insert a hSs, u, ?_⟩
      rw [Finset.prod_insert haS, mul_left_comm]
    · have hmul : ∏ i ∈ s, p i = d * c' :=
        mul_left_cancel₀ hpa.ne_zero (by rw [mul_left_comm, hc])
      obtain ⟨S, hSs, u, rfl⟩ := ih (fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)) ⟨c', hmul⟩
      exact ⟨S, hSs.trans (Finset.subset_insert a s), u, rfl⟩

/-- **Lemma 2.1**: if `𝓞 K` has class number `1`, `α : Fin m → 𝓞 K` consists of irreducibles,
and `r ∈ O.conductor` is irreducible in `𝓞 K`, then `r * ∏ i, α i` is irreducible in
`O.toRingOfIntegers` iff `α` has no nonempty `O`-subproduct up to units of `𝓞 K`. -/
theorem irreducible_mul_prod_iff_not_hasUnitSubsetSubprod
    (hCl : NumberField.classNumber K = 1) (O : NumberFieldOrder K) {m : ℕ}
    {α : Fin m → 𝓞 K} (hα : IsIrreducibleProd α) {r : 𝓞 K} (hr_mem : r ∈ O.conductor)
    (hr_irr : Irreducible r) :
    Irreducible (⟨r * ∏ i, α i, conductor_mul_mem_toRingOfIntegers hr_mem _⟩ :
      O.toRingOfIntegers) ↔
      ¬ HasUnitSubsetSubprod (O.toRingOfIntegers : Set (𝓞 K)) α := by
  have hα' : ∀ i, Irreducible (α i) := isIrreducibleProd_iff.mp hα
  let γ : O.toRingOfIntegers := ⟨r * ∏ i, α i, conductor_mul_mem_toRingOfIntegers hr_mem _⟩
  have hγ_nunit : ¬ IsUnit γ := fun hu ↦ hr_irr.not_isUnit <|
    isUnit_of_dvd_unit (dvd_mul_right r (∏ i, α i)) (hu.map O.toRingOfIntegers.val)
  constructor
  · intro hγ_irr hsub
    rcases hasUnitSubsetSubprod_iff.mp hsub with ⟨u, S, ⟨i₀, hi₀⟩, hSmem⟩
    let x : O.toRingOfIntegers := ⟨(u : 𝓞 K) * ∏ i ∈ S, α i, hSmem⟩
    let y : O.toRingOfIntegers :=
      ⟨r * (((↑u⁻¹ : 𝓞 K) * ∏ i ∈ Finset.univ \ S, α i)),
        conductor_mul_mem_toRingOfIntegers hr_mem _⟩
    have hxy : γ = x * y := Subtype.ext <| by
      change r * ∏ i, α i =
        ((u : 𝓞 K) * ∏ i ∈ S, α i) * (r * ((↑u⁻¹ : 𝓞 K) * ∏ i ∈ Finset.univ \ S, α i))
      have hsplit : (∏ i ∈ S, α i) * ∏ i ∈ Finset.univ \ S, α i = ∏ i, α i := by
        rw [mul_comm]; exact Finset.prod_sdiff (Finset.subset_univ S)
      calc
        r * ∏ i, α i = r * ((∏ i ∈ S, α i) * ∏ i ∈ Finset.univ \ S, α i) := by rw [hsplit]
        _ = ((u : 𝓞 K) * (↑u⁻¹ : 𝓞 K)) * r *
              ((∏ i ∈ S, α i) * ∏ i ∈ Finset.univ \ S, α i) := by simp
        _ = _ := by ring
    have hxu : ¬ IsUnit x := fun hu ↦ (hα' i₀).not_isUnit <| by
      have hdvd : α i₀ ∣ (x : 𝓞 K) :=
        ⟨(u : 𝓞 K) * ∏ i ∈ S.erase i₀, α i, by
          change (u : 𝓞 K) * ∏ i ∈ S, α i = α i₀ * ((u : 𝓞 K) * ∏ i ∈ S.erase i₀, α i)
          rw [← Finset.mul_prod_erase S α hi₀]; ring⟩
      exact isUnit_of_dvd_unit hdvd (hu.map O.toRingOfIntegers.val)
    have hyu : ¬ IsUnit y := fun hu ↦ hr_irr.not_isUnit <|
      isUnit_of_dvd_unit (dvd_mul_right r _) (hu.map O.toRingOfIntegers.val)
    exact (hγ_irr.isUnit_or_isUnit hxy).elim hxu hyu
  · intro hnot
    refine ⟨hγ_nunit, fun x y hxy ↦ ?_⟩
    by_contra! hnonunits
    rcases hnonunits with ⟨hxu, hyu⟩
    have hufm : UniqueFactorizationMonoid (𝓞 K) :=
      uniqueFactorizationMonoid_iff_classNumber_eq_one.mpr hCl
    have hr_prime : Prime r := UniqueFactorizationMonoid.irreducible_iff_prime.mp hr_irr
    have hprod_coe : (x : 𝓞 K) * (y : 𝓞 K) = r * ∏ i, α i :=
      congrArg Subtype.val hxy.symm
    have hstep : ∀ {a b : O.toRingOfIntegers},
        ¬ IsUnit a → (a : 𝓞 K) * (b : 𝓞 K) = r * ∏ i, α i → r ∣ (b : 𝓞 K) →
          HasUnitSubsetSubprod (O.toRingOfIntegers : Set (𝓞 K)) α := by
      intro a b hau hab ⟨c, hc⟩
      have hdvd : (a : 𝓞 K) ∣ ∏ i, α i := ⟨c, mul_left_cancel₀ hr_irr.ne_zero <| by
        rw [mul_left_comm, ← hc, ← hab]⟩
      have hαp : ∀ i ∈ (Finset.univ : Finset (Fin m)), Prime (α i) := fun i _ ↦
        UniqueFactorizationMonoid.irreducible_iff_prime.mp (hα' i)
      obtain ⟨S, -, u, hu⟩ := dvd_finset_prod_primes Finset.univ hαp hdvd
      refine hasUnitSubsetSubprod_iff.mpr ⟨u, S, ?_, hu ▸ a.2⟩
      by_contra hSne
      rw [Finset.not_nonempty_iff_eq_empty] at hSne
      subst hSne
      rw [Finset.prod_empty, mul_one] at hu
      exact hau ((order_isUnit_coe_iff O a).mp (hu ▸ u.isUnit))
    rcases hr_prime.dvd_or_dvd ⟨∏ i, α i, hprod_coe⟩ with hrx | hry
    · exact hnot (hstep hyu (by rw [mul_comm, hprod_coe]) hrx)
    · exact hnot (hstep hxu hprod_coe hry)

/-- When `U(O) = U(𝓞 K)`, having an `O`-subproduct up to units of `𝓞 K` is equivalent to having
an `O`-subproduct. -/
theorem hasUnitSubsetSubprod_iff_hasSubsetSubprod_of_orderUnitRange_eq_top
    {O : NumberFieldOrder K} (hU : O.orderUnitRange = ⊤) {m : ℕ} (α : Fin m → 𝓞 K) :
    HasUnitSubsetSubprod (O.toRingOfIntegers : Set (𝓞 K)) α ↔
      HasSubsetSubprod (O.toRingOfIntegers : Set (𝓞 K)) α := by
  rw [hasUnitSubsetSubprod_iff, hasSubsetSubprod_iff]
  refine ⟨fun ⟨u, S, hSne, hmem⟩ ↦ ⟨S, hSne, ?_⟩, fun ⟨S, hSne, hmem⟩ ↦
    ⟨1, S, hSne, by simpa using hmem⟩⟩
  have hu : u ∈ O.orderUnitRange := hU ▸ Subgroup.mem_top u
  have hinv : (↑u⁻¹ : 𝓞 K) ∈ O.toRingOfIntegers := (mem_orderUnitRange_iff O).mp hu |>.2
  have hprod : (↑u⁻¹ : 𝓞 K) * ((u : 𝓞 K) * ∏ i ∈ S, α i) ∈ O.toRingOfIntegers :=
    O.toRingOfIntegers.mul_mem hinv hmem
  simpa [← mul_assoc] using hprod

/-- **Lemma 2.1 (unit-equality case)**: when `h_K = 1` and `U(O) = U(𝓞 K)`, `r * ∏ i, α i` is
irreducible in `O.toRingOfIntegers` iff `α` has no nonempty `O`-subproduct. -/
theorem irreducible_mul_prod_iff_not_hasSubsetSubprod
    (hCl : NumberField.classNumber K = 1) (O : NumberFieldOrder K) (hU : O.orderUnitRange = ⊤)
    {m : ℕ} {α : Fin m → 𝓞 K} (hα : IsIrreducibleProd α) {r : 𝓞 K} (hr_mem : r ∈ O.conductor)
    (hr_irr : Irreducible r) :
    Irreducible (⟨r * ∏ i, α i, conductor_mul_mem_toRingOfIntegers hr_mem _⟩ :
      O.toRingOfIntegers) ↔
      ¬ HasSubsetSubprod (O.toRingOfIntegers : Set (𝓞 K)) α :=
  (irreducible_mul_prod_iff_not_hasUnitSubsetSubprod hCl O hα hr_mem hr_irr).trans
    (not_congr (hasUnitSubsetSubprod_iff_hasSubsetSubprod_of_orderUnitRange_eq_top hU α))

end LemmaTwoOne

/-! ### 2. Away-from-conductor elasticity bound in arbitrary orders -/

section AwayFromConductor

variable {K : Type*} [Field K] [NumberField K]

private theorem span_singleton_sup_comap_conductor_eq_top (O : NumberFieldOrder K)
    {a : O.toRingOfIntegers} (hcop : Ideal.span {(a : 𝓞 K)} ⊔ O.conductor = ⊤) :
    Ideal.span {a} ⊔ O.conductor.comap (O.toRingOfIntegers.val : O.toRingOfIntegers →+* 𝓞 K) =
      ⊤ := by
  have hfin : Finite (𝓞 K ⧸ O.conductor) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ O.conductor_ne_bot
  let π := Ideal.Quotient.mk O.conductor
  have hq : IsUnit (π (a : 𝓞 K)) := by
    obtain ⟨x, hx, c, hc, hxc⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp hcop)
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hx
    refine isUnit_iff_exists_inv'.mpr ⟨π y, ?_⟩
    rw [← map_mul, ← map_one π, ← hxc, hy, mul_comm y (a : 𝓞 K), map_add,
      (Ideal.Quotient.eq_zero_iff_mem.mpr hc), add_zero]
  set u : (𝓞 K ⧸ O.conductor)ˣ := hq.unit
  let n : ℕ := orderOf u
  have hn : 0 < n := (isOfFinOrder_of_finite u).orderOf_pos
  have hpow : (a : 𝓞 K) ^ n - 1 ∈ O.conductor := by
    apply Ideal.Quotient.eq.mp
    have hu := congrArg Units.val (pow_orderOf_eq_one u)
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one, ← map_pow] at hu
    exact hu.trans (map_one π).symm
  refine (Ideal.eq_top_iff_one _).mpr (Submodule.mem_sup.mpr ?_)
  refine ⟨a * a ^ (n - 1), Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self a),
    -(a ^ n - 1), neg_mem (by simpa [Ideal.mem_comap] using hpow), ?_⟩
  rw [← pow_succ', Nat.sub_add_cancel hn]; ring

private theorem span_eq_of_coe_span_eq (O : NumberFieldOrder K) {x y : O.toRingOfIntegers}
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hcop : Ideal.span {(x : 𝓞 K)} ⊔ O.conductor = ⊤)
    (heq : Ideal.span {(x : 𝓞 K)} = Ideal.span {(y : 𝓞 K)}) :
    Ideal.span {x} = Ideal.span {y} := by
  let Ax : O.integralIdealsAwayConductor :=
    ⟨Ideal.span {x}, O.mem_integralIdealsAwayConductor_iff.mpr
      ⟨Ideal.span_singleton_eq_bot.not.mpr hx0, span_singleton_sup_comap_conductor_eq_top O hcop⟩⟩
  let Ay : O.integralIdealsAwayConductor :=
    ⟨Ideal.span {y}, O.mem_integralIdealsAwayConductor_iff.mpr
      ⟨Ideal.span_singleton_eq_bot.not.mpr hy0,
        span_singleton_sup_comap_conductor_eq_top O (heq ▸ hcop)⟩⟩
  have hExt : O.integralIdealsAwayConductorEquiv Ax = O.integralIdealsAwayConductorEquiv Ay := by
    apply Subtype.ext
    rw [coe_integralIdealsAwayConductorEquiv_apply, coe_integralIdealsAwayConductorEquiv_apply]
    simp only [Ax, Ay, Ideal.map_span, Set.image_singleton, AlgHom.coe_toRingHom,
      Subalgebra.coe_val]
    exact heq
  exact congrArg Subtype.val (O.integralIdealsAwayConductorEquiv.injective hExt)

private theorem span_singleton_ne_bot_of_ne_zero (O : NumberFieldOrder K)
    {x : O.toRingOfIntegers} (hx0 : x ≠ 0) : Ideal.span {(x : 𝓞 K)} ≠ ⊥ :=
  Ideal.span_singleton_eq_bot.not.mpr fun h ↦ hx0 (Subtype.ext h)

private theorem sup_conductor_eq_top_of_dvd {O : NumberFieldOrder K} {I J : Ideal (𝓞 K)}
    (hcop : I ⊔ O.conductor = ⊤) (hdvd : J ∣ I) : J ⊔ O.conductor = ⊤ :=
  top_unique <| hcop.symm.trans_le (sup_le_sup_right (Ideal.le_of_dvd hdvd) O.conductor)

private theorem card_normalizedFactors_span_pos (O : NumberFieldOrder K) {x : O.toRingOfIntegers}
    (hx0 : x ≠ 0) (hxu : ¬ IsUnit x) :
    0 < (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(x : 𝓞 K)})).card := by
  have hI0 : Ideal.span {(x : 𝓞 K)} ≠ 0 := span_singleton_ne_bot_of_ne_zero O hx0
  have hIu : ¬ IsUnit (Ideal.span {(x : 𝓞 K)}) := fun hu ↦
    hxu ((order_isUnit_coe_iff O x).mp (Ideal.span_singleton_eq_top.mp (Ideal.isUnit_iff.mp hu)))
  obtain ⟨P, hP⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors hI0 hIu
  exact Multiset.card_pos_iff_exists_mem.mpr ⟨P, hP⟩

private theorem card_normalizedFactors_span_mul (O : NumberFieldOrder K)
    {a b : O.toRingOfIntegers} (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {((a * b : O.toRingOfIntegers) :
      𝓞 K)})).card =
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(a : 𝓞 K)})).card +
        (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(b : 𝓞 K)})).card := by
  rw [Subalgebra.coe_mul, ← Ideal.span_singleton_mul_span_singleton,
    UniqueFactorizationMonoid.normalizedFactors_mul (span_singleton_ne_bot_of_ne_zero O ha0)
      (span_singleton_ne_bot_of_ne_zero O hb0), Multiset.card_add]

private theorem sum_card_normalizedFactors_span_eq (O : NumberFieldOrder K)
    {x : O.toRingOfIntegers} {L : Multiset O.toRingOfIntegers}
    (hL : IsIrreducibleFactorization x L) :
    (L.map fun a : O.toRingOfIntegers ↦
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(a : 𝓞 K)})).card).sum =
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(x : 𝓞 K)})).card := by
  have haux : ∀ s : Multiset O.toRingOfIntegers, (∀ a ∈ s, Irreducible a) →
      (s.map fun a : O.toRingOfIntegers ↦
        (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(a : 𝓞 K)})).card).sum =
        (UniqueFactorizationMonoid.normalizedFactors
          (Ideal.span {(s.prod : 𝓞 K)})).card := fun s ↦ by
    induction s using Multiset.induction_on with
    | empty =>
      intro _
      rw [Multiset.map_zero, Multiset.sum_zero, Multiset.prod_zero, OneMemClass.coe_one,
        Ideal.span_singleton_one, ← Ideal.one_eq_top,
        UniqueFactorizationMonoid.normalizedFactors_one, Multiset.card_zero]
    | cons a s ih =>
      intro hs
      have ha := hs a (Multiset.mem_cons_self a s)
      have hs' : ∀ b ∈ s, Irreducible b := fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)
      have hs0 : s.prod ≠ 0 := Multiset.prod_ne_zero fun h0 ↦ (hs' 0 h0).ne_zero rfl
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons,
        card_normalizedFactors_span_mul O ha.ne_zero hs0, ih hs']
  rw [haux L hL.1]
  exact congrArg (fun J : Ideal (𝓞 K) ↦ (UniqueFactorizationMonoid.normalizedFactors J).card)
    (Ideal.span_singleton_eq_span_singleton.mpr (hL.2.map O.toRingOfIntegers.val))

/-- For an irreducible element `γ` of `O.toRingOfIntegers` coprime to `O.conductor`, the ideal
`γ 𝓞 K` has at most `D(Pic O)` prime-ideal factors counted with multiplicity. -/
theorem card_normalizedFactors_span_le_davenportConst_pic (O : NumberFieldOrder K)
    {γ : O.toRingOfIntegers} (hγ : Irreducible γ)
    (hcop : Ideal.span {(γ : 𝓞 K)} ⊔ O.conductor = ⊤) :
    (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(γ : 𝓞 K)})).card ≤
      davenportConst (Additive (Pic O)) := by
  let I : Ideal (𝓞 K) := Ideal.span {(γ : 𝓞 K)}
  have hI0 : I ≠ ⊥ := span_singleton_ne_bot_of_ne_zero O hγ.ne_zero
  set S := UniqueFactorizationMonoid.normalizedFactors I
  by_contra! hlt
  obtain ⟨P, hP⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (Nat.zero_lt_of_lt hlt))
  obtain ⟨S', hS'⟩ := Multiset.exists_cons_of_mem hP
  let L := S'.toList
  have hLlen : davenportConst (Additive (Pic O)) ≤ L.length := by
    have h1 := congrArg Multiset.card hS'
    rw [Multiset.card_cons, ← Multiset.length_toList S'] at h1
    dsimp [L]; omega
  have hS_cop : ∀ Q ∈ S, Q ≠ ⊥ ∧ Q ⊔ O.conductor = ⊤ := fun Q hQ ↦
    ⟨UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hQ,
      sup_conductor_eq_top_of_dvd hcop
        (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hQ)⟩
  let p : Fin L.length → integralIdealsPrimeTo O.conductorModulus := fun i ↦
    ⟨L.get i, O.mem_integralIdealsPrimeTo_conductorModulus_iff.mpr
      (hS_cop _ (hS' ▸ Multiset.mem_cons_of_mem (Multiset.mem_toList.mp (List.get_mem L i))))⟩
  let P₀ : integralIdealsPrimeTo O.conductorModulus :=
    ⟨P, O.mem_integralIdealsPrimeTo_conductorModulus_iff.mpr (hS_cop P hP)⟩
  obtain ⟨A, ⟨i₀, hi₀⟩, hsumA⟩ :=
    hasZeroSumSubseq_of_davenportConst_le hLlen fun i ↦ Additive.ofMul (O.picClass (p i))
  let J₁ : integralIdealsPrimeTo O.conductorModulus := ∏ i ∈ A, p i
  let J₂ : integralIdealsPrimeTo O.conductorModulus := (∏ i ∈ Finset.univ \ A, p i) * P₀
  let JI : integralIdealsPrimeTo O.conductorModulus :=
    ⟨I, O.mem_integralIdealsPrimeTo_conductorModulus_iff.mpr ⟨hI0, hcop⟩⟩
  have hJ₁₂_eq : J₁ * J₂ = JI := Subtype.ext <| by
    have hsplit : J₁ * J₂ = (∏ i : Fin L.length, p i) * P₀ := by
      dsimp [J₁, J₂]
      rw [← mul_assoc, mul_comm (∏ i ∈ A, p i), Finset.prod_sdiff (Finset.subset_univ A)]
    have hprod_S' : ((∏ i : Fin L.length, p i : integralIdealsPrimeTo O.conductorModulus) :
        Ideal (𝓞 K)) = S'.prod := by
      have hcoe : ((∏ i : Fin L.length, p i : integralIdealsPrimeTo O.conductorModulus) :
          Ideal (𝓞 K)) = ∏ i : Fin L.length, (p i : Ideal (𝓞 K)) :=
        map_prod (integralIdealsPrimeTo O.conductorModulus).subtype p Finset.univ
      rw [hcoe]
      change (Finset.univ.val.map L.get).prod = S'.prod
      have hfl : (Finset.univ : Finset (Fin L.length)).val.map L.get = S' := by
        change (↑(List.finRange L.length) : Multiset _).map L.get = S'
        rw [Multiset.map_coe, List.map_get_finRange, Multiset.coe_toList]
      rw [hfl]
    have hprod_S : S'.prod * P = I := by
      rw [mul_comm, ← Multiset.prod_cons, ← hS']
      exact Ideal.prod_normalizedFactors_eq_self hI0
    rw [hsplit, Submonoid.coe_mul, hprod_S']
    exact hprod_S
  have hJ₁_pic : O.picClass J₁ = 1 := Additive.ofMul.injective <| by
    simpa [J₁, map_prod, ofMul_prod] using hsumA
  have hJI_pic : O.picClass JI = 1 := (O.picClass_eq_one_iff JI).mpr ⟨(γ : 𝓞 K), γ.2, rfl⟩
  have hJ₂_pic : O.picClass J₂ = 1 := by
    have hmul : O.picClass J₁ * O.picClass J₂ = O.picClass JI := by rw [← map_mul, hJ₁₂_eq]
    simpa [hJ₁_pic, hJI_pic] using hmul
  obtain ⟨β₁, hβ₁_mem, hβ₁_eq⟩ := (O.picClass_eq_one_iff J₁).mp hJ₁_pic
  obtain ⟨β₂, hβ₂_mem, hβ₂_eq⟩ := (O.picClass_eq_one_iff J₂).mp hJ₂_pic
  let b₁ : O.toRingOfIntegers := ⟨β₁, hβ₁_mem⟩
  let b₂ : O.toRingOfIntegers := ⟨β₂, hβ₂_mem⟩
  have hb₁_nunit : ¬ IsUnit b₁ := fun hu ↦ by
    have htop : (J₁ : Ideal (𝓞 K)) = ⊤ := by
      rw [hβ₁_eq]; exact Ideal.span_singleton_eq_top.mpr (hu.map O.toRingOfIntegers.val)
    have hdvd : (p i₀ : Ideal (𝓞 K)) ∣ (J₁ : Ideal (𝓞 K)) := by
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem p hi₀
      exact ⟨(c : Ideal (𝓞 K)), congrArg Subtype.val hc⟩
    have hp_prime : Prime (p i₀ : Ideal (𝓞 K)) :=
      UniqueFactorizationMonoid.prime_of_normalized_factor _
        (hS' ▸ Multiset.mem_cons_of_mem (Multiset.mem_toList.mp (List.get_mem L i₀)))
    exact (Ideal.isPrime_of_prime hp_prime).ne_top (top_unique (htop ▸ Ideal.le_of_dvd hdvd))
  have hb₂_nunit : ¬ IsUnit b₂ := fun hu ↦ by
    have htop : (J₂ : Ideal (𝓞 K)) = ⊤ := by
      rw [hβ₂_eq]; exact Ideal.span_singleton_eq_top.mpr (hu.map O.toRingOfIntegers.val)
    have hdvd : P ∣ (J₂ : Ideal (𝓞 K)) :=
      ⟨(∏ i ∈ Finset.univ \ A, p i : Ideal (𝓞 K)), by simp [J₂, P₀, mul_comm]⟩
    have hP_prime : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
    exact (Ideal.isPrime_of_prime hP_prime).ne_top (top_unique (htop ▸ Ideal.le_of_dvd hdvd))
  have hI_b₁₂ : Ideal.span {((b₁ * b₂ : O.toRingOfIntegers) : 𝓞 K)} = I := by
    change Ideal.span {β₁ * β₂} = I
    rw [← Ideal.span_singleton_mul_span_singleton, ← hβ₁_eq, ← hβ₂_eq, ← Submonoid.coe_mul,
      hJ₁₂_eq]
  have hb₁₂_ne0 : b₁ * b₂ ≠ 0 := fun h0 ↦ hI0 (by rw [← hI_b₁₂, h0]; simp)
  have hspan_eq : Ideal.span {b₁ * b₂} = Ideal.span {γ} :=
    span_eq_of_coe_span_eq O hb₁₂_ne0 hγ.ne_zero (hI_b₁₂.symm ▸ hcop) hI_b₁₂
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan_eq
  exact (hγ.isUnit_or_isUnit (show γ = b₁ * (b₂ * u) by linear_combination -hu)).elim
    hb₁_nunit (fun hbu ↦ hb₂_nunit ((IsUnit.mul_right_iff u.isUnit).mp hbu))

private theorem associated_of_card_normalizedFactors_eq_one_dvd (O : NumberFieldOrder K)
    {γ δ : O.toRingOfIntegers} (hγ : Irreducible γ) (hδ : Irreducible δ)
    (hcopγ : Ideal.span {(γ : 𝓞 K)} ⊔ O.conductor = ⊤)
    (hcopδ : Ideal.span {(δ : 𝓞 K)} ⊔ O.conductor = ⊤)
    (hdvd : Ideal.span {(γ : 𝓞 K)} ∣ Ideal.span {(δ : 𝓞 K)}) : Associated γ δ := by
  obtain ⟨B, hB⟩ := hdvd
  have hδ0 : Ideal.span {(δ : 𝓞 K)} ≠ ⊥ := span_singleton_ne_bot_of_ne_zero O hδ.ne_zero
  have hB0 : B ≠ ⊥ := fun h ↦ hδ0 (by simp [hB, h])
  have hBcop : B ⊔ O.conductor = ⊤ :=
    sup_conductor_eq_top_of_dvd hcopδ ⟨Ideal.span {(γ : 𝓞 K)}, by rw [mul_comm, hB]⟩
  let Jγ : integralIdealsPrimeTo O.conductorModulus :=
    ⟨Ideal.span {(γ : 𝓞 K)}, O.mem_integralIdealsPrimeTo_conductorModulus_iff.mpr
      ⟨span_singleton_ne_bot_of_ne_zero O hγ.ne_zero, hcopγ⟩⟩
  let Jδ : integralIdealsPrimeTo O.conductorModulus :=
    ⟨Ideal.span {(δ : 𝓞 K)}, O.mem_integralIdealsPrimeTo_conductorModulus_iff.mpr ⟨hδ0, hcopδ⟩⟩
  let JB : integralIdealsPrimeTo O.conductorModulus :=
    ⟨B, O.mem_integralIdealsPrimeTo_conductorModulus_iff.mpr ⟨hB0, hBcop⟩⟩
  have hmul : Jγ * JB = Jδ := Subtype.ext hB.symm
  have hpicγ : O.picClass Jγ = 1 := (O.picClass_eq_one_iff Jγ).mpr ⟨(γ : 𝓞 K), γ.2, rfl⟩
  have hpicδ : O.picClass Jδ = 1 := (O.picClass_eq_one_iff Jδ).mpr ⟨(δ : 𝓞 K), δ.2, rfl⟩
  have hpicB : O.picClass JB = 1 := by
    have h := congrArg O.picClass hmul
    rw [map_mul, hpicγ, hpicδ, one_mul] at h; exact h
  obtain ⟨β, hβ_mem, hβ_eq⟩ := (O.picClass_eq_one_iff JB).mp hpicB
  let b : O.toRingOfIntegers := ⟨β, hβ_mem⟩
  have hcoe_eq : Ideal.span {((γ * b : O.toRingOfIntegers) : 𝓞 K)} =
      Ideal.span {(δ : 𝓞 K)} := by
    change Ideal.span {(γ : 𝓞 K) * β} = Ideal.span {(δ : 𝓞 K)}
    rw [← Ideal.span_singleton_mul_span_singleton, ← hβ_eq, ← hB]
  have hγb0 : γ * b ≠ 0 := mul_ne_zero hγ.ne_zero fun h0 ↦ hB0 <| by
    have hβ0 : β = 0 := congrArg Subtype.val h0
    rw [show B = JB.1 from rfl, hβ_eq, hβ0]; simp
  have hspan : Ideal.span {γ * b} = Ideal.span {δ} :=
    span_eq_of_coe_span_eq O hγb0 hδ.ne_zero (hcoe_eq.symm ▸ hcopδ) hcoe_eq
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
  have hδ_fac : δ = γ * (b * u) := by linear_combination -hu
  have hbu : IsUnit (b * u) := (hδ.isUnit_or_isUnit hδ_fac).resolve_left hγ.not_isUnit
  have hb_unit : IsUnit b := (IsUnit.mul_right_iff u.isUnit).mp hbu
  exact ⟨hb_unit.unit * u, by rw [Units.val_mul, IsUnit.unit_spec, ← hδ_fac]⟩

private theorem associated_mul_left_cancel {M : Type*} [CommMonoidWithZero M] [IsCancelMulZero M]
    {a b c : M} (ha : a ≠ 0) (h : Associated (a * b) (a * c)) : Associated b c := by
  obtain ⟨u, hu⟩ := h
  exact ⟨u, mul_left_cancel₀ ha (by rw [← mul_assoc, hu])⟩

private theorem two_mul_card_le_aux (O : NumberFieldOrder K) (n : ℕ) :
    ∀ (x : O.toRingOfIntegers) (L₁ L₂ : Multiset O.toRingOfIntegers),
      L₁.card = n → x ≠ 0 → Ideal.span {(x : 𝓞 K)} ⊔ O.conductor = ⊤ →
      IsIrreducibleFactorization x L₁ → IsIrreducibleFactorization x L₂ →
      2 * L₁.card ≤ max 2 (davenportConst (Additive (Pic O))) * L₂.card := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    classical
    intro x L₁ L₂ hn hx0 hcop h₁ h₂
    have hL_cop : ∀ {L : Multiset O.toRingOfIntegers}, IsIrreducibleFactorization x L →
        ∀ a ∈ L, Ideal.span {(a : 𝓞 K)} ⊔ O.conductor = ⊤ := fun hL a ha ↦ by
      have hdvd_O : a ∣ x := hL.2.dvd_iff_dvd_right.mp (Multiset.dvd_prod ha)
      exact sup_conductor_eq_top_of_dvd hcop
        (Ideal.dvd_iff_le.mpr (Ideal.span_singleton_le_span_singleton.mpr
          (map_dvd O.toRingOfIntegers.val hdvd_O)))
    by_cases hex : ∃ γ ∈ L₁,
        (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(γ : 𝓞 K)})).card = 1
    · obtain ⟨γ, hγ_mem, hγ_card⟩ := hex
      have hγ_irr : Irreducible γ := h₁.1 γ hγ_mem
      have hγI0 : Ideal.span {(γ : 𝓞 K)} ≠ ⊥ := span_singleton_ne_bot_of_ne_zero O hγ_irr.ne_zero
      obtain ⟨P, hP⟩ := Multiset.card_eq_one.mp hγ_card
      have hP_prime : Prime P :=
        UniqueFactorizationMonoid.prime_of_normalized_factor P (by rw [hP]; simp)
      have hP_eq : Ideal.span {(γ : 𝓞 K)} = P := by
        have hp' := Ideal.prod_normalizedFactors_eq_self hγI0
        rw [hP, Multiset.prod_singleton] at hp'; exact hp'.symm
      have hγ_prime : Prime (Ideal.span {(γ : 𝓞 K)}) := hP_eq ▸ hP_prime
      have hγ_dvd_prod : Ideal.span {(γ : 𝓞 K)} ∣
          (L₂.map fun δ : O.toRingOfIntegers ↦ Ideal.span {(δ : 𝓞 K)}).prod := by
        have hspan_prod : ∀ s : Multiset O.toRingOfIntegers,
            (s.map fun δ : O.toRingOfIntegers ↦ Ideal.span {(δ : 𝓞 K)}).prod =
              Ideal.span {(s.prod : 𝓞 K)} := fun s ↦ by
          induction s using Multiset.induction_on with
          | empty => simp
          | cons δ s ihs =>
            rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, Subalgebra.coe_mul,
              ← Ideal.span_singleton_mul_span_singleton, ihs]
        rw [hspan_prod L₂]
        have hdvd_O : γ ∣ L₂.prod :=
          h₂.2.symm.dvd_iff_dvd_right.mp (h₁.2.dvd_iff_dvd_right.mp (Multiset.dvd_prod hγ_mem))
        exact Ideal.dvd_iff_le.mpr (Ideal.span_singleton_le_span_singleton.mpr
          (map_dvd O.toRingOfIntegers.val hdvd_O))
      have hγ_dvd_ex : ∃ Iδ ∈ L₂.map (fun δ : O.toRingOfIntegers ↦ Ideal.span {(δ : 𝓞 K)}),
          Ideal.span {(γ : 𝓞 K)} ∣ Iδ := by
        have haux : ∀ s : Multiset (Ideal (𝓞 K)),
            Ideal.span {(γ : 𝓞 K)} ∣ s.prod → ∃ a ∈ s, Ideal.span {(γ : 𝓞 K)} ∣ a := by
          intro s hs
          induction s using Multiset.induction_on with
          | empty =>
            rw [Multiset.prod_zero] at hs
            exact absurd (isUnit_of_dvd_one hs) hγ_prime.not_isUnit
          | cons a s ihs =>
            rw [Multiset.prod_cons] at hs
            rcases hγ_prime.dvd_or_dvd hs with ha | hs'
            · exact ⟨a, Multiset.mem_cons_self _ _, ha⟩
            · obtain ⟨b, hb, hpb⟩ := ihs hs'
              exact ⟨b, Multiset.mem_cons_of_mem hb, hpb⟩
        exact haux _ hγ_dvd_prod
      obtain ⟨Iδ, hIδ, hγ_dvd_Iδ⟩ := hγ_dvd_ex
      rcases Multiset.mem_map.mp hIδ with ⟨δ, hδ_mem, rfl⟩
      have hδ_irr : Irreducible δ := h₂.1 δ hδ_mem
      have hassoc_γδ : Associated γ δ := associated_of_card_normalizedFactors_eq_one_dvd O
        hγ_irr hδ_irr (hL_cop h₁ γ hγ_mem) (hL_cop h₂ δ hδ_mem) hγ_dvd_Iδ
      let L₁' := L₁.erase γ
      let L₂' := L₂.erase δ
      have hL₁_eq : γ ::ₘ L₁' = L₁ := Multiset.cons_erase hγ_mem
      have hL₂_eq : δ ::ₘ L₂' = L₂ := Multiset.cons_erase hδ_mem
      have hL₁_card : L₁.card = L₁'.card + 1 := by rw [← hL₁_eq, Multiset.card_cons]
      have hL₂_card : L₂.card = L₂'.card + 1 := by rw [← hL₂_eq, Multiset.card_cons]
      let x' : O.toRingOfIntegers := L₁'.prod
      have h₁' : IsIrreducibleFactorization x' L₁' :=
        ⟨fun a ha ↦ h₁.1 a (hL₁_eq ▸ Multiset.mem_cons_of_mem ha), Associated.refl _⟩
      have hx'0 : x' ≠ 0 := Multiset.prod_ne_zero fun h0 ↦ (h₁'.1 0 h0).ne_zero rfl
      have hcop' : Ideal.span {(x' : 𝓞 K)} ⊔ O.conductor = ⊤ := by
        have hdvd_O : x' ∣ x := h₁.2.dvd_iff_dvd_right.mp
          ⟨γ, by rw [← hL₁_eq, Multiset.prod_cons, mul_comm]⟩
        exact sup_conductor_eq_top_of_dvd hcop (Ideal.dvd_iff_le.mpr
          (Ideal.span_singleton_le_span_singleton.mpr (map_dvd O.toRingOfIntegers.val hdvd_O)))
      have hassoc_prods : Associated (γ * L₁'.prod) (δ * L₂'.prod) := by
        rw [← Multiset.prod_cons, ← Multiset.prod_cons, hL₁_eq, hL₂_eq]
        exact h₁.2.trans h₂.2.symm
      have hassoc_L₂' : Associated L₂'.prod x' :=
        (associated_mul_left_cancel hγ_irr.ne_zero
          (hassoc_prods.trans (hassoc_γδ.symm.mul_right L₂'.prod))).symm
      have h₂' : IsIrreducibleFactorization x' L₂' :=
        ⟨fun b hb ↦ h₂.1 b (hL₂_eq ▸ Multiset.mem_cons_of_mem hb), hassoc_L₂'⟩
      have hih := ih L₁'.card (by omega) x' L₁' L₂' rfl hx'0 hcop' h₁' h₂'
      rw [hL₁_card, hL₂_card, mul_add, mul_add, mul_one, mul_one]
      exact Nat.add_le_add hih (le_max_left 2 _)
    · push Not at hex
      have hlow : 2 * L₁.card ≤
          (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(x : 𝓞 K)})).card := by
        rw [← sum_card_normalizedFactors_span_eq O h₁, mul_comm]
        simpa [smul_eq_mul] using Multiset.card_nsmul_le_sum (s := L₁.map fun γ :
            O.toRingOfIntegers ↦
          (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(γ : 𝓞 K)})).card) (a := 2)
          fun m hm ↦ by
            rcases Multiset.mem_map.mp hm with ⟨γ, hγ_mem, rfl⟩
            have hγ_irr := h₁.1 γ hγ_mem
            have hpos := card_normalizedFactors_span_pos O hγ_irr.ne_zero hγ_irr.not_isUnit
            have hne1 := hex γ hγ_mem
            omega
      have hhigh : (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(x : 𝓞 K)})).card ≤
          max 2 (davenportConst (Additive (Pic O))) * L₂.card := by
        rw [← sum_card_normalizedFactors_span_eq O h₂, mul_comm]
        simpa [smul_eq_mul] using Multiset.sum_le_card_nsmul (L₂.map fun δ : O.toRingOfIntegers ↦
          (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(δ : 𝓞 K)})).card)
          (max 2 (davenportConst (Additive (Pic O)))) fun m hm ↦ by
            rcases Multiset.mem_map.mp hm with ⟨δ, hδ_mem, rfl⟩
            exact (card_normalizedFactors_span_le_davenportConst_pic O (h₂.1 δ hδ_mem)
              (hL_cop h₂ δ hδ_mem)).trans (le_max_right 2 _)
      exact hlow.trans hhigh

/-- For any nonzero element `x` of `O.toRingOfIntegers` coprime to `O.conductor` and any two
irreducible factorizations `L₁, L₂` of `x`, `2 |L₁| ≤ max 2 D(Pic O) * |L₂|`. -/
theorem two_mul_card_le_max_davenportConst_pic_mul_card (O : NumberFieldOrder K)
    {x : O.toRingOfIntegers} (hx0 : x ≠ 0) (hcop : Ideal.span {(x : 𝓞 K)} ⊔ O.conductor = ⊤)
    {L₁ L₂ : Multiset O.toRingOfIntegers} (h₁ : IsIrreducibleFactorization x L₁)
    (h₂ : IsIrreducibleFactorization x L₂) :
    2 * L₁.card ≤ max 2 (davenportConst (Additive (Pic O))) * L₂.card :=
  two_mul_card_le_aux O L₁.card x L₁ L₂ rfl hx0 hcop h₁ h₂

/-- For any nonzero element `x` of `O.toRingOfIntegers` coprime to `O.conductor`,
`elementElasticity x ≤ max 1 (D(Pic O) / 2)`. -/
theorem elementElasticity_le_max_davenportConst_pic_div_two_of_sup_eq_top
    (O : NumberFieldOrder K) {x : O.toRingOfIntegers} (hx0 : x ≠ 0)
    (hcop : Ideal.span {(x : 𝓞 K)} ⊔ O.conductor = ⊤) :
    elementElasticity x ≤ max 1 ((davenportConst (Additive (Pic O)) : ℝ≥0∞) / 2) := by
  rw [elementElasticity_le_iff]
  rintro n ⟨L₁, h₁, rfl⟩ m ⟨L₂, h₂, rfl⟩
  have hineq := two_mul_card_le_max_davenportConst_pic_mul_card O hx0 hcop h₁ h₂
  by_cases hm0 : L₂.card = 0
  · rw [hm0, mul_zero] at hineq
    have hn0 : L₁.card = 0 := by omega
    simp [hm0, hn0]
  · set D := davenportConst (Additive (Pic O))
    have hmax : max 1 ((D : ℝ≥0∞) / 2) = ((max 2 D : ℕ) : ℝ≥0∞) / 2 := by
      rcases le_total 2 D with hle | hle
      · rw [max_eq_right hle, max_eq_right]
        rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), one_mul]
        exact_mod_cast hle
      · rw [max_eq_left hle, max_eq_left, Nat.cast_two,
          ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top]
        rw [ENNReal.div_le_iff_le_mul (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), one_mul]
        exact_mod_cast hle
    rw [hmax, ENNReal.div_le_iff_le_mul (Or.inl (Nat.cast_ne_zero.mpr hm0))
      (Or.inl (ENNReal.natCast_ne_top L₂.card)), div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_comm]
    exact_mod_cast hineq

/-- For any nonzero element `x` of `O.toRingOfIntegers` coprime to `O.conductor`,
`elementElasticity x ≤ max 1 (|Pic O| / 2)`. -/
theorem elementElasticity_le_card_pic_div_two_of_sup_eq_top (O : NumberFieldOrder K)
    {x : O.toRingOfIntegers} (hx0 : x ≠ 0) (hcop : Ideal.span {(x : 𝓞 K)} ⊔ O.conductor = ⊤) :
    elementElasticity x ≤ max 1 ((Nat.card (Pic O) : ℝ≥0∞) / 2) := by
  refine (elementElasticity_le_max_davenportConst_pic_div_two_of_sup_eq_top O hx0 hcop).trans ?_
  have hle : davenportConst (Additive (Pic O)) ≤ Nat.card (Pic O) := by
    rw [← Nat.card_congr Additive.toMul]
    exact davenportConst_le_card (Additive (Pic O))
  gcongr

end AwayFromConductor

/-! ### 3. Prime-conductor elasticity finiteness (Theorem 2.3 & Porism 2.4) -/

section TheoremTwoThree

variable {K : Type*} [Field K] [NumberField K]

private theorem exists_prime_generator_conductor (hCl : NumberField.classNumber K = 1)
    {O : NumberFieldOrder K} (hP : O.conductor.IsPrime) :
    ∃ r : 𝓞 K, r ∈ O.conductor ∧ Irreducible r ∧ O.conductor = Ideal.span {r} := by
  have _ : UniqueFactorizationMonoid (𝓞 K) :=
    uniqueFactorizationMonoid_iff_classNumber_eq_one.mpr hCl
  have _ : IsPrincipalIdealRing (𝓞 K) :=
    IsDedekindDomain.uniqueFactorizationMonoid_iff_isPrincipalIdealRing.mp inferInstance
  obtain ⟨r, hrspan⟩ := (IsPrincipalIdealRing.principal O.conductor).principal
  have hr0 : r ≠ 0 := fun h ↦ O.conductor_ne_bot (by simp [hrspan, h])
  have hrspan' : O.conductor = Ideal.span {r} := hrspan
  have hr_prime : Prime r := (Ideal.span_singleton_prime hr0).mp (hrspan' ▸ hP)
  exact ⟨r, hrspan' ▸ Ideal.mem_span_singleton_self r, hr_prime.irreducible, hrspan'⟩

/-- **Porism 2.4**: if `h_K = 1` and `O.conductor` is prime in `𝓞 K`, then
`monoidElasticity O.toRingOfIntegers ≤ max D(Pic O) D̄(O)`. -/
theorem monoidElasticity_le_max_davenportConst_pic_closureDavenportConstant
    (hCl : NumberField.classNumber K = 1) (O : NumberFieldOrder K) (hP : O.conductor.IsPrime) :
    monoidElasticity O.toRingOfIntegers ≤
      max (davenportConst (Additive (Pic O)) : ℝ≥0∞)
        (ENat.toENNReal (orderClosureDavenportConstant O)) := by
  obtain ⟨r, hr_mem, hr_irr, hr_span⟩ := exists_prime_generator_conductor hCl hP
  have hufm : UniqueFactorizationMonoid (𝓞 K) :=
    uniqueFactorizationMonoid_iff_classNumber_eq_one.mpr hCl
  have hpid : IsPrincipalIdealRing (𝓞 K) :=
    IsDedekindDomain.uniqueFactorizationMonoid_iff_isPrincipalIdealRing.mp hufm
  let M : ℝ≥0∞ := max (davenportConst (Additive (Pic O)) : ℝ≥0∞)
    (ENat.toENNReal (orderClosureDavenportConstant O))
  have hδ_bound : ∀ δ : O.toRingOfIntegers, Irreducible δ →
      ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(δ : 𝓞 K)})).card : ℝ≥0∞) ≤
        M := by
    intro δ hδ
    by_cases hdvd : r ∣ (δ : 𝓞 K)
    · obtain ⟨y, hy⟩ := hdvd
      have hδ0 : (δ : 𝓞 K) ≠ 0 := Subtype.coe_ne_coe.mpr hδ.ne_zero
      have hy0 : y ≠ 0 := right_ne_zero_of_mul (hy ▸ hδ0)
      have hyI0 : Ideal.span {y} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hy0
      set F := UniqueFactorizationMonoid.normalizedFactors (Ideal.span {y})
      let L := F.toList
      have hgen : ∀ i : Fin L.length, ∃ βi : 𝓞 K, L.get i = Ideal.span {βi} ∧ Irreducible βi := by
        intro i
        have hi_mem : L.get i ∈ F := Multiset.mem_toList.mp (List.get_mem L i)
        have hi_prime : Prime (L.get i) :=
          UniqueFactorizationMonoid.prime_of_normalized_factor _ hi_mem
        have hi_isPrime : (L.get i).IsPrime := Ideal.isPrime_of_prime hi_prime
        have hi_ne0 : L.get i ≠ ⊥ :=
          UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hi_mem
        obtain ⟨βi, hβi⟩ := (IsPrincipalIdealRing.principal (L.get i)).principal
        change L.get i = Ideal.span {βi} at hβi
        have hβi0 : βi ≠ 0 := fun h ↦ hi_ne0 (by rw [hβi, h, Ideal.span_singleton_zero])
        have hβi_prime : Prime βi := (Ideal.span_singleton_prime hβi0).mp (by rwa [← hβi])
        exact ⟨βi, hβi, hβi_prime.irreducible⟩
      choose β hβ_eq hβ_irr using hgen
      have hprod_span : Ideal.span {∏ i : Fin L.length, β i} = Ideal.span {y} := by
        have hF_list : (Finset.univ : Finset (Fin L.length)).val.map L.get = F := by
          change (↑(List.finRange L.length) : Multiset _).map L.get = F
          rw [Multiset.map_coe, List.map_get_finRange, Multiset.coe_toList]
        have h1 : (Finset.univ : Finset (Fin L.length)).prod (fun i ↦ Ideal.span {β i}) =
            (Finset.univ : Finset (Fin L.length)).prod (fun i ↦ L.get i) :=
          Finset.prod_congr rfl fun i _ ↦ (hβ_eq i).symm
        have h2 : (Finset.univ : Finset (Fin L.length)).prod (fun i ↦ L.get i) = F.prod := by
          change (Finset.univ.val.map L.get).prod = F.prod
          rw [hF_list]
        have h3 : ∀ s : Finset (Fin L.length),
            (∏ i ∈ s, Ideal.span {β i}) = Ideal.span {∏ i ∈ s, β i} := fun s ↦ by
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha, ih,
              Ideal.span_singleton_mul_span_singleton]
        rw [← h3 Finset.univ, h1, h2, Ideal.prod_normalizedFactors_eq_self hyI0]
      obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hprod_span
      let r' : 𝓞 K := (u : 𝓞 K) * r
      have hr'_mem : r' ∈ O.conductor := O.conductor.mul_mem_left (u : 𝓞 K) hr_mem
      have hr'_irr : Irreducible r' := by
        rw [show r' = r * (u : 𝓞 K) from mul_comm _ _]
        exact (associated_mul_unit_left r (u : 𝓞 K) u.isUnit).symm.irreducible hr_irr
      have hγ_eq : (⟨r' * ∏ i, β i, conductor_mul_mem_toRingOfIntegers hr'_mem _⟩ :
          O.toRingOfIntegers) = δ := Subtype.ext <| by
        change r' * ∏ i, β i = (δ : 𝓞 K)
        rw [hy, show r' = (u : 𝓞 K) * r from rfl]
        calc
          (u : 𝓞 K) * r * ∏ i, β i = r * ((∏ i, β i) * (u : 𝓞 K)) := by ring
          _ = r * y := by rw [hu]
      have hnot_u : ¬ HasUnitSubsetSubprod (O.toRingOfIntegers : Set (𝓞 K)) β :=
        (irreducible_mul_prod_iff_not_hasUnitSubsetSubprod hCl O
          (isIrreducibleProd_iff.mpr hβ_irr) hr'_mem hr'_irr).mp (hγ_eq ▸ hδ)
      have hnot_s : ¬ HasSubsetSubprod (O.toRingOfIntegers : Set (𝓞 K)) β :=
        fun hs ↦ hnot_u hs.hasUnitSubsetSubprod
      have hlt_D : (L.length : ℕ∞) < orderClosureDavenportConstant O := by
        rw [orderClosureDavenportConstant_def, natCast_lt_generalizedDavenportConstant_iff]
        exact ⟨β, isIrreducibleProd_iff.mpr hβ_irr, hnot_s⟩
      have hr_span_prime : Prime (Ideal.span {r}) :=
        Ideal.prime_of_isPrime (Ideal.span_singleton_eq_bot.not.mpr hr_irr.ne_zero)
          (hr_span ▸ hP)
      have hcard_eq :
          (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(δ : 𝓞 K)})).card =
            L.length + 1 := by
        rw [hy, ← Ideal.span_singleton_mul_span_singleton,
          UniqueFactorizationMonoid.normalizedFactors_mul
            (Ideal.span_singleton_eq_bot.not.mpr hr_irr.ne_zero) hyI0,
          UniqueFactorizationMonoid.normalizedFactors_irreducible hr_span_prime.irreducible,
          Multiset.card_add, Multiset.card_singleton, add_comm]
        simp [L, F]
      have hle_D : ((L.length + 1 : ℕ) : ℕ∞) ≤ orderClosureDavenportConstant O :=
        Order.add_one_le_of_lt hlt_D
      have hle_enn : ((L.length + 1 : ℕ) : ℝ≥0∞) ≤
          ENat.toENNReal (orderClosureDavenportConstant O) := by
        simpa [ENat.toENNReal_coe] using ENat.toENNReal_mono hle_D
      rw [hcard_eq]
      exact hle_enn.trans (le_max_right _ _)
    · have hmax : O.conductor.IsMaximal := hP.isMaximal O.conductor_ne_bot
      have hcop : Ideal.span {(δ : 𝓞 K)} ⊔ O.conductor = ⊤ := by
        by_contra hne
        have heq := hmax.eq_of_le hne le_sup_right
        have hmem : (δ : 𝓞 K) ∈ O.conductor := by
          rw [heq]; exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
        rw [hr_span, Ideal.mem_span_singleton] at hmem
        exact hdvd hmem
      exact (Nat.cast_le.mpr (card_normalizedFactors_span_le_davenportConst_pic O hδ hcop)).trans
        (le_max_left _ _)
  rw [monoidElasticity_le_iff]
  intro x hx0 hxu
  rw [elementElasticity_le_iff]
  rintro n ⟨L₁, h₁, rfl⟩ m ⟨L₂, h₂, rfl⟩
  have hle_sum : L₁.card ≤
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(x : 𝓞 K)})).card := by
    rw [← sum_card_normalizedFactors_span_eq O h₁]
    simpa [smul_eq_mul, one_mul] using Multiset.card_nsmul_le_sum (s := L₁.map
      fun γ : O.toRingOfIntegers ↦
        (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(γ : 𝓞 K)})).card) (a := 1)
      fun c hc ↦ by
        rcases Multiset.mem_map.mp hc with ⟨γ, hγ, rfl⟩
        exact card_normalizedFactors_span_pos O (h₁.1 γ hγ).ne_zero (h₁.1 γ hγ).not_isUnit
  rw [← sum_card_normalizedFactors_span_eq O h₂] at hle_sum
  have hle_M : (L₁.card : ℝ≥0∞) ≤ (L₂.card : ℝ≥0∞) * M := by
    calc
      (L₁.card : ℝ≥0∞) ≤
          ((L₂.map fun δ : O.toRingOfIntegers ↦
            (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(δ : 𝓞 K)})).card).sum :
            ℝ≥0∞) := by exact_mod_cast hle_sum
      _ = (L₂.map fun δ : O.toRingOfIntegers ↦
            ((UniqueFactorizationMonoid.normalizedFactors
              (Ideal.span {(δ : 𝓞 K)})).card : ℝ≥0∞)).sum := by
            simp [Multiset.map_map]
      _ ≤ (L₂.card : ℝ≥0∞) * M := by
            simpa [nsmul_eq_mul] using Multiset.sum_le_card_nsmul
              (L₂.map fun δ : O.toRingOfIntegers ↦
                ((UniqueFactorizationMonoid.normalizedFactors
                  (Ideal.span {(δ : 𝓞 K)})).card : ℝ≥0∞)) M fun y hy ↦ by
                rcases Multiset.mem_map.mp hy with ⟨δ, hδ, rfl⟩
                exact hδ_bound δ (h₂.1 δ hδ)
  exact ENNReal.div_le_of_le_mul' hle_M

/-- **Theorem 2.3**: if `h_K = 1`, `O.conductor` is prime in `𝓞 K`, and
`orderClosureDavenportConstant O < ⊤`, then `monoidElasticity O.toRingOfIntegers < ⊤`. -/
theorem monoidElasticity_lt_top_of_orderClosureDavenportConstant_lt_top
    (hCl : NumberField.classNumber K = 1) (O : NumberFieldOrder K) (hP : O.conductor.IsPrime)
    (hD : orderClosureDavenportConstant O < ⊤) :
    monoidElasticity O.toRingOfIntegers < ⊤ := by
  refine (monoidElasticity_le_max_davenportConst_pic_closureDavenportConstant hCl O hP).trans_lt
    (max_lt (ENNReal.natCast_lt_top _) (ENat.toENNReal_lt_top.mpr hD))

/-- **Theorem 2.3** (for `O.toSubalgebra`): if `h_K = 1`, `O.conductor` is prime in `𝓞 K`, and
`orderClosureDavenportConstant O < ⊤`, then `monoidElasticity O.toSubalgebra < ⊤`. -/
theorem monoidElasticity_toSubalgebra_lt_top_of_orderClosureDavenportConstant_lt_top
    (hCl : NumberField.classNumber K = 1) (O : NumberFieldOrder K) (hP : O.conductor.IsPrime)
    (hD : orderClosureDavenportConstant O < ⊤) :
    monoidElasticity O.toSubalgebra < ⊤ := by
  rw [← monoidElasticity_toRingOfIntegers_eq O]
  exact monoidElasticity_lt_top_of_orderClosureDavenportConstant_lt_top hCl O hP hD

end TheoremTwoThree

/-! ### 4. Converse for Galois-invariant orders (Theorem 2.11) -/

section TheoremTwoEleven

variable {K : Type*} [Field K] [NumberField K]

private theorem sum_mem_factorizationLengths_prod {M : Type*} [CommMonoid M] {ι : Type*}
    (s : Finset ι) {f : ι → M} {m : ι → ℕ} (hm : ∀ i ∈ s, m i ∈ factorizationLengths (f i)) :
    (∑ i ∈ s, m i) ∈ factorizationLengths (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact add_mem_factorizationLengths_mul (hm a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hm i (Finset.mem_insert_of_mem hi))

private theorem galois_product_elasticity_lower_bound [IsGalois ℚ K]
    (hCl : NumberField.classNumber K = 1) (O : NumberFieldOrder K) (hGal : IsGaloisInvariant O)
    (hP : O.conductor.IsPrime) (hU : O.orderUnitRange = ⊤) {k : ℕ} {α : Fin k → 𝓞 K}
    (hα : IsIrreducibleProd α) (hno : ¬ HasSubsetSubprod (O.toRingOfIntegers : Set (𝓞 K)) α) :
    ((Module.finrank ℚ K + k : ℕ) : ℝ≥0∞) / (Module.finrank ℚ K : ℝ≥0∞) ≤
      monoidElasticity O.toRingOfIntegers := by
  classical
  have _ : IsBoundedFactorizationMonoid O.toRingOfIntegers :=
    isBoundedFactorizationMonoid_toRingOfIntegers O
  obtain ⟨r, hr_mem, hr_irr, _⟩ := exists_prime_generator_conductor hCl hP
  let n : ℕ := Module.finrank ℚ K
  have hn_pos : 0 < n := Module.finrank_pos
  have hcard : Fintype.card (K ≃ₐ[ℚ] K) = n :=
    Fintype.card_eq_nat_card.trans (IsGalois.card_aut_eq_finrank ℚ K)
  let rO : O.toRingOfIntegers := ⟨r, O.conductor_le_toRingOfIntegers hr_mem⟩
  have hrO_irr : Irreducible rO :=
    ⟨mt (order_isUnit_coe_iff O rO).mpr hr_irr.not_isUnit, fun a b hab ↦
      (hr_irr.isUnit_or_isUnit (congrArg Subtype.val hab)).imp
        (order_isUnit_coe_iff O a).mp (order_isUnit_coe_iff O b).mp⟩
  let ασ : (K ≃ₐ[ℚ] K) → Fin k → 𝓞 K := fun σ j ↦ RingOfIntegers.mapAlgEquiv σ (α j)
  have hασ_irr : ∀ σ, IsIrreducibleProd (ασ σ) := fun σ ↦
    isIrreducibleProd_iff.mpr fun j ↦
      (MulEquiv.irreducible_iff (RingOfIntegers.mapAlgEquiv σ).toMulEquiv).mpr
        ((isIrreducibleProd_iff.mp hα) j)
  have hασ_no : ∀ σ, ¬ HasSubsetSubprod (O.toRingOfIntegers : Set (𝓞 K)) (ασ σ) := by
    intro σ hsub
    rcases hasSubsetSubprod_iff.mp hsub with ⟨S, hSne, hSmem⟩
    have hmap : RingOfIntegers.mapAlgEquiv σ (∏ j ∈ S, α j) = ∏ j ∈ S, ασ σ j :=
      map_prod (RingOfIntegers.mapAlgEquiv σ) α S
    exact hno (hasSubsetSubprod_iff.mpr ⟨S, hSne,
      (hGal.mapAlgEquiv_mem_toRingOfIntegers_iff σ).mp (hmap ▸ hSmem)⟩)
  let γ : (K ≃ₐ[ℚ] K) → O.toRingOfIntegers :=
    fun σ ↦ ⟨r * ∏ j, ασ σ j, conductor_mul_mem_toRingOfIntegers hr_mem _⟩
  have hγ_irr : ∀ σ, Irreducible (γ σ) := fun σ ↦
    (irreducible_mul_prod_iff_not_hasSubsetSubprod hCl O hU (hασ_irr σ) hr_mem hr_irr).mpr
      (hασ_no σ)
  let N : Fin k → ℤ := fun j ↦ Algebra.norm ℤ (α j)
  have hnorm_prod : ∀ j : Fin k, (∏ σ : K ≃ₐ[ℚ] K, ασ σ j) = (N j : 𝓞 K) := fun j ↦
    RingOfIntegers.coe_injective <| by
      rw [map_prod, map_intCast, show ((N j : ℤ) : K) = algebraMap ℚ K (N j : ℚ) by simp,
        Algebra.coe_norm_int, Algebra.norm_eq_prod_automorphisms]
      exact Finset.prod_congr rfl fun _ _ ↦ rfl
  let NO : Fin k → O.toRingOfIntegers :=
    fun j ↦ ⟨(N j : 𝓞 K), O.toRingOfIntegers.algebraMap_mem (N j)⟩
  have hNO_ne0 : ∀ j : Fin k, NO j ≠ 0 := fun j h0 ↦ by
    have hcoe : (∏ σ : K ≃ₐ[ℚ] K, ασ σ j) = 0 := (hnorm_prod j).trans (congrArg Subtype.val h0)
    obtain ⟨σ, -, hσ0⟩ := Finset.prod_eq_zero_iff.mp hcoe
    exact ((isIrreducibleProd_iff.mp (hασ_irr σ)) j).ne_zero hσ0
  have hNO_nunit : ∀ j : Fin k, ¬ IsUnit (NO j) := fun j hu ↦ by
    have hu' : IsUnit (N j : 𝓞 K) := (order_isUnit_coe_iff O (NO j)).mpr hu
    have hdvd : α j ∣ (N j : 𝓞 K) := by
      rw [← hnorm_prod j, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : K ≃ₐ[ℚ] K))]
      have h1 : ασ 1 j = α j := RingOfIntegers.ext rfl
      exact ⟨∏ σ ∈ Finset.univ.erase 1, ασ σ j, by rw [h1]⟩
    exact ((isIrreducibleProd_iff.mp hα) j).not_isUnit (isUnit_of_dvd_unit hdvd hu')
  let X : O.toRingOfIntegers := ∏ σ : K ≃ₐ[ℚ] K, γ σ
  have hX_ne0 : X ≠ 0 := Finset.prod_ne_zero_iff.mpr fun σ _ ↦ (hγ_irr σ).ne_zero
  have hX_nunit : ¬ IsUnit X := fun hu ↦
    (hγ_irr 1).not_isUnit (isUnit_of_dvd_unit (Finset.dvd_prod_of_mem γ (Finset.mem_univ 1)) hu)
  have hX_eq : X = rO ^ n * ∏ j : Fin k, NO j := Subtype.ext <| by
    change O.toRingOfIntegers.val (∏ σ, γ σ) = O.toRingOfIntegers.val (rO ^ n * ∏ j, NO j)
    rw [map_mul, map_pow, map_prod, map_prod]
    have hγ_coe : ∀ σ, O.toRingOfIntegers.val (γ σ) = r * ∏ j, ασ σ j := fun _ ↦ rfl
    have hNO_coe : ∀ j, O.toRingOfIntegers.val (NO j) = (N j : 𝓞 K) := fun _ ↦ rfl
    simp_rw [hγ_coe, hNO_coe]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard, Finset.prod_comm]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ hnorm_prod j
  have hn_mem : n ∈ factorizationLengths X := by
    refine (mem_factorizationLengths_iff_exists_prod_irreducible hX_nunit).mpr
      ⟨fun i ↦ γ ((Fintype.equivFin (K ≃ₐ[ℚ] K)).symm (finCongr hcard.symm i)),
        fun i ↦ hγ_irr _, ?_⟩
    exact Fintype.prod_equiv ((finCongr hcard.symm).trans (Fintype.equivFin (K ≃ₐ[ℚ] K)).symm)
      _ γ (fun _ ↦ rfl)
  have hm_ex : ∀ j : Fin k, ∃ m ∈ factorizationLengths (NO j), 1 ≤ m := fun j ↦ by
    obtain ⟨m, hm⟩ := IsAtomicMonoid.factorizationLengths_nonempty (hNO_ne0 j)
    exact ⟨m, hm, pos_of_mem_factorizationLengths (hNO_nunit j) hm⟩
  choose m hm_mem hm_one using hm_ex
  have hr_len : n ∈ factorizationLengths (rO ^ n) := by
    have h1 := sum_mem_factorizationLengths_prod (Finset.univ : Finset (Fin n)) (f := fun _ ↦ rO)
      (m := fun _ ↦ 1) (fun _ _ ↦ by rw [hrO_irr.factorizationLengths_eq]; simp)
    simpa using h1
  have hprod_len : (∑ j : Fin k, m j) ∈ factorizationLengths (∏ j : Fin k, NO j) :=
    sum_mem_factorizationLengths_prod Finset.univ fun j _ ↦ hm_mem j
  have hM_mem : n + ∑ j : Fin k, m j ∈ factorizationLengths X := by
    rw [hX_eq]; exact add_mem_factorizationLengths_mul hr_len hprod_len
  have hle_M : n + k ≤ n + ∑ j : Fin k, m j := by
    have hsum : k ≤ ∑ j : Fin k, m j := by
      simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) fun j _ ↦ hm_one j
    omega
  calc
    ((n + k : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞) ≤
        ((n + ∑ j : Fin k, m j : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞) := by gcongr
    _ ≤ elementElasticity X := div_le_elementElasticity hM_mem hn_mem
    _ ≤ monoidElasticity O.toRingOfIntegers :=
        elementElasticity_le_monoidElasticity hX_ne0 hX_nunit

private theorem natCast_le_finrank_mul_sub_one_of_lt_top [IsGalois ℚ K]
    (hCl : NumberField.classNumber K = 1) (O : NumberFieldOrder K) (hGal : IsGaloisInvariant O)
    (hP : O.conductor.IsPrime) (hU : O.orderUnitRange = ⊤)
    (hfin : monoidElasticity O.toRingOfIntegers < ⊤) {k : ℕ} {α : Fin k → 𝓞 K}
    (hα : IsIrreducibleProd α) (hno : ¬ HasSubsetSubprod (O.toRingOfIntegers : Set (𝓞 K)) α) :
    (k : ℝ≥0∞) ≤ (Module.finrank ℚ K : ℝ≥0∞) * (monoidElasticity O.toRingOfIntegers - 1) := by
  have hbound := galois_product_elasticity_lower_bound hCl O hGal hP hU hα hno
  set n : ℕ := Module.finrank ℚ K
  have hn_pos : 0 < n := Module.finrank_pos
  have h1_le_ρ : 1 ≤ monoidElasticity O.toRingOfIntegers := by
    have hdiv1 : ((n : ℝ≥0∞) / (n : ℝ≥0∞)) = 1 :=
      ENNReal.div_self (Nat.cast_ne_zero.mpr hn_pos.ne') (ENNReal.natCast_ne_top n)
    rw [← hdiv1]
    exact (ENNReal.div_le_div_right (Nat.cast_le.mpr (Nat.le_add_right n k)) _).trans hbound
  set ρ : ℝ≥0 := (monoidElasticity O.toRingOfIntegers).toNNReal
  have hρ : (ρ : ℝ≥0∞) = monoidElasticity O.toRingOfIntegers := ENNReal.coe_toNNReal hfin.ne
  rw [← hρ] at hbound h1_le_ρ ⊢
  have hn0 : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hdiv_le' : ((n + k : ℕ) : ℝ≥0) / (n : ℝ≥0) ≤ ρ := by
    rw [← ENNReal.coe_le_coe, ENNReal.coe_div hn0]
    simpa using hbound
  have hmul_le : (n : ℝ≥0) + (k : ℝ≥0) ≤ (n : ℝ≥0) * ρ := by
    have h := (div_le_iff₀ (zero_lt_iff.mpr hn0)).mp hdiv_le'
    rw [mul_comm] at h; simpa [Nat.cast_add] using h
  have hk_le : (k : ℝ≥0) ≤ (n : ℝ≥0) * (ρ - 1) := by
    rw [mul_tsub, mul_one]; exact le_tsub_of_add_le_left hmul_le
  simpa [ENNReal.coe_sub] using ENNReal.coe_le_coe.mpr hk_le

/-- **Theorem 2.11 (finiteness)**: if `K/ℚ` is Galois, `h_K = 1`, `O` is Galois-invariant with
prime conductor and `U(O) = U(𝓞 K)`, and `monoidElasticity O.toRingOfIntegers < ⊤`, then
`orderClosureDavenportConstant O < ⊤`. -/
theorem orderClosureDavenportConstant_lt_top_of_monoidElasticity_lt_top [IsGalois ℚ K]
    (hCl : NumberField.classNumber K = 1) (O : NumberFieldOrder K) (hGal : IsGaloisInvariant O)
    (hP : O.conductor.IsPrime) (hU : O.orderUnitRange = ⊤)
    (hfin : monoidElasticity O.toRingOfIntegers < ⊤) :
    orderClosureDavenportConstant O < ⊤ := by
  let B : ℝ≥0∞ :=
    (Module.finrank ℚ K : ℝ≥0∞) * (monoidElasticity O.toRingOfIntegers - 1)
  have hB_lt : B < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (lt_of_le_of_lt tsub_le_self hfin)
  obtain ⟨N, hBN⟩ := ENNReal.exists_nat_gt hB_lt.ne
  have hle_N : orderClosureDavenportConstant O ≤ N := by
    rw [orderClosureDavenportConstant_def, generalizedDavenportConstant_le_natCast_iff]
    intro α hα
    by_contra hno
    exact hBN.not_ge (natCast_le_finrank_mul_sub_one_of_lt_top hCl O hGal hP hU hfin hα hno)
  exact hle_N.trans_lt (ENat.natCast_lt_top N)

/-- **Theorem 2.11 (quantitative bound)**: under the hypotheses of Theorem 2.11,
`D̄(O) ≤ [K : ℚ] * (ρ(O) - 1) + 1`. -/
theorem orderClosureDavenportConstant_le_finrank_mul_monoidElasticity [IsGalois ℚ K]
    (hCl : NumberField.classNumber K = 1) (O : NumberFieldOrder K) (hGal : IsGaloisInvariant O)
    (hP : O.conductor.IsPrime) (hU : O.orderUnitRange = ⊤)
    (hfin : monoidElasticity O.toRingOfIntegers < ⊤) :
    ENat.toENNReal (orderClosureDavenportConstant O) ≤
      (Module.finrank ℚ K : ℝ≥0∞) * (monoidElasticity O.toRingOfIntegers - 1) + 1 := by
  have hD_lt : orderClosureDavenportConstant O < ⊤ :=
    orderClosureDavenportConstant_lt_top_of_monoidElasticity_lt_top hCl O hGal hP hU hfin
  have hD_ge1 : 1 ≤ orderClosureDavenportConstant O := by
    rw [orderClosureDavenportConstant_def]; exact one_le_generalizedDavenportConstant _
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hD_lt.ne
  have hd1 : 1 ≤ d := by exact_mod_cast (hd ▸ hD_ge1)
  have hlt : ((d - 1 : ℕ) : ℕ∞) < orderClosureDavenportConstant O := by
    rw [← hd]; exact_mod_cast (by omega : d - 1 < d)
  rw [orderClosureDavenportConstant_def, natCast_lt_generalizedDavenportConstant_iff] at hlt
  obtain ⟨α, hα, hno⟩ := hlt
  have hk := natCast_le_finrank_mul_sub_one_of_lt_top hCl O hGal hP hU hfin hα hno
  rw [← hd, ENat.toENNReal_coe]
  calc
    (d : ℝ≥0∞) = ((d - 1 + 1 : ℕ) : ℝ≥0∞) := by congr 1; omega
    _ = ((d - 1 : ℕ) : ℝ≥0∞) + 1 := by simp
    _ ≤ (Module.finrank ℚ K : ℝ≥0∞) * (monoidElasticity O.toRingOfIntegers - 1) + 1 :=
        add_le_add hk le_rfl

/-- **Theorem 2.11 (finiteness, `O.toSubalgebra`)**. -/
theorem orderClosureDavenportConstant_lt_top_of_monoidElasticity_toSubalgebra_lt_top
    [IsGalois ℚ K] (hCl : NumberField.classNumber K = 1) (O : NumberFieldOrder K)
    (hGal : IsGaloisInvariant O) (hP : O.conductor.IsPrime) (hU : O.orderUnitRange = ⊤)
    (hfin : monoidElasticity O.toSubalgebra < ⊤) :
    orderClosureDavenportConstant O < ⊤ := by
  rw [← monoidElasticity_toRingOfIntegers_eq O] at hfin
  exact orderClosureDavenportConstant_lt_top_of_monoidElasticity_lt_top hCl O hGal hP hU hfin

/-- **Theorem 2.11 (quantitative bound, `O.toSubalgebra`)**. -/
theorem orderClosureDavenportConstant_le_finrank_mul_monoidElasticity_toSubalgebra
    [IsGalois ℚ K] (hCl : NumberField.classNumber K = 1) (O : NumberFieldOrder K)
    (hGal : IsGaloisInvariant O) (hP : O.conductor.IsPrime) (hU : O.orderUnitRange = ⊤)
    (hfin : monoidElasticity O.toSubalgebra < ⊤) :
    ENat.toENNReal (orderClosureDavenportConstant O) ≤
      (Module.finrank ℚ K : ℝ≥0∞) * (monoidElasticity O.toSubalgebra - 1) + 1 := by
  rw [← monoidElasticity_toRingOfIntegers_eq O] at hfin ⊢
  exact orderClosureDavenportConstant_le_finrank_mul_monoidElasticity hCl O hGal hP hU hfin

end TheoremTwoEleven

/-! ### 5. Gaussian order examples: $\mathbb{Z}[3i]$ and $\mathbb{Z}[5i]$ (Example 2.5) -/

section ExampleTwoFive

private theorem mem_quadraticSuborder_neg_one_iff_modEq (hnsq : Fact (¬ IsSquare (-1 : ℤ)))
    (n : ℕ) [NeZero n]
    (e : 𝓞 (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0) ≃ₐ[ℤ] QuadraticAlgebra ℤ (-1) 0)
    (x : 𝓞 (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0)) :
    x ∈ (quadraticSuborder (-1) n).toRingOfIntegers ↔ ((e x).im : ZMod n) = 0 := by
  let _ := hnsq
  rw [mem_toRingOfIntegers_intAddMulOrder]
  constructor
  · rintro ⟨a, y, rfl⟩
    have him : (e ((a : 𝓞 _) + (n : 𝓞 _) * y)).im = (n : ℤ) * (e y).im := by
      rw [map_add, map_mul, map_intCast, map_natCast]; simp
    rw [him, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  · intro h0
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (e x).im n).mp h0
    refine ⟨(e x).re, e.symm ⟨0, k⟩, e.injective ?_⟩
    rw [map_add, map_mul, map_intCast, map_natCast, AlgEquiv.apply_symm_apply]
    ext
    · simp
    · rw [hk]; simp

private theorem zmod3_three_eq_zero :
    (3 : QuadraticAlgebra (ZMod 3) (-1 : ZMod 3) 0) = 0 := by
  ext
  · decide
  · rfl

/-- The order `ℤ[3i] = quadraticSuborder (-1) 3` has prime conductor in `ℤ[i]`. -/
theorem isPrime_conductor_quadraticSuborder_neg_one_three :
    let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_of_lt_zero (by decide)
    (quadraticSuborder (-1) 3).conductor.IsPrime := by
  dsimp only
  let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_of_lt_zero (by decide)
  let K := QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0
  have hK : Module.finrank ℚ K = 2 := _root_.QuadraticAlgebra.finrank_eq_two _ _
  rw [conductor_intAddMulOrder hK 3]
  let e : 𝓞 K ≃ₐ[ℤ] QuadraticAlgebra ℤ (-1) 0 :=
    _root_.QuadraticAlgebra.ringOfIntegersEquiv squarefree_one.neg (by decide)
  have _ : Fact (¬ IsSquare (-1 : ZMod 3)) := ⟨by decide⟩
  let φ : QuadraticAlgebra ℤ (-1) 0 →+* QuadraticAlgebra (ZMod 3) (-1 : ZMod 3) 0 :=
    _root_.QuadraticAlgebra.mapRingHom (Int.castRingHom (ZMod 3)) (-1) 0
  have hker : RingHom.ker φ = Ideal.span {(3 : QuadraticAlgebra ℤ (-1) 0)} := by
    ext z
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    constructor
    · intro hz
      obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z.re 3).mp
        (congrArg _root_.QuadraticAlgebra.re hz)
      obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z.im 3).mp
        (congrArg _root_.QuadraticAlgebra.im hz)
      refine ⟨⟨a, b⟩, ?_⟩
      ext
      · simp [_root_.QuadraticAlgebra.re_ofNat, _root_.QuadraticAlgebra.im_ofNat, ha]
      · simp [_root_.QuadraticAlgebra.re_ofNat, _root_.QuadraticAlgebra.im_ofNat, hb]
    · rintro ⟨w, rfl⟩
      rw [map_mul, map_ofNat, zmod3_three_eq_zero, zero_mul]
  have hmap : (Ideal.span {(3 : QuadraticAlgebra ℤ (-1) 0)}).map e.symm.toRingHom =
      Ideal.span {((3 : ℕ) : 𝓞 K)} := by
    rw [Ideal.map_span, Set.image_singleton, map_ofNat]
    exact congrArg (fun x : 𝓞 K ↦ Ideal.span {x}) (Nat.cast_ofNat (n := 3) (R := 𝓞 K)).symm
  rw [← hmap]
  exact (Ideal.isPrime_map_iff_of_bijective e.symm.toRingEquiv e.symm.bijective).mpr
    (hker ▸ RingHom.ker_isPrime φ)

/-- The closure Davenport constant of `ℤ[3i]` is at most `4`. -/
theorem orderClosureDavenportConstant_quadraticSuborder_neg_one_three_le_four :
    let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_of_lt_zero (by decide)
    orderClosureDavenportConstant (quadraticSuborder (-1) 3) ≤ 4 := by
  dsimp only
  let hnsq : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_of_lt_zero (by decide)
  let _ := hnsq
  let K := QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0
  let O := quadraticSuborder (-1) 3
  let e : 𝓞 K ≃ₐ[ℤ] QuadraticAlgebra ℤ (-1) 0 :=
    _root_.QuadraticAlgebra.ringOfIntegersEquiv squarefree_one.neg (by decide)
  have _ : Fact (¬ IsSquare (-1 : ZMod 3)) := ⟨by decide⟩
  let F := QuadraticAlgebra (ZMod 3) (-1 : ZMod 3) 0
  let φ : QuadraticAlgebra ℤ (-1) 0 →+* F :=
    _root_.QuadraticAlgebra.mapRingHom (Int.castRingHom (ZMod 3)) (-1) 0
  let ψ : 𝓞 K →+* F := φ.comp e.toRingHom
  have hmem_iff : ∀ x : 𝓞 K, x ∈ O.toRingOfIntegers ↔ (ψ x).im = 0 := fun x ↦
    mem_quadraticSuborder_neg_one_iff_modEq hnsq 3 e x
  have hF_equiv : F ≃ ZMod 3 × ZMod 3 :=
    { toFun := fun z ↦ (z.re, z.im), invFun := fun p ↦ ⟨p.1, p.2⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hF_card_nat : Nat.card F = 9 := by
    rw [Nat.card_congr hF_equiv, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card]
  have _ : Finite F := Nat.finite_of_card_ne_zero (by omega)
  have _ : Fintype F := Fintype.ofFinite F
  have hFu_card : Nat.card Fˣ = 8 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hF_card_nat]
  let inc : (ZMod 3)ˣ →* Fˣ := Units.map (algebraMap (ZMod 3) F : ZMod 3 →* F)
  have hinc_inj : Function.Injective inc :=
    Units.map_injective (algebraMap (ZMod 3) F).injective
  let H : Subgroup Fˣ := inc.range
  have hH_card : Nat.card H = 2 := by
    have hbij : Function.Bijective inc.rangeRestrict :=
      ⟨fun a b h ↦ hinc_inj (congrArg Subtype.val h), MonoidHom.rangeRestrict_surjective inc⟩
    rw [← Nat.card_congr (Equiv.ofBijective inc.rangeRestrict hbij),
      Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    decide
  have hQ_card : Nat.card (Fˣ ⧸ H) = 4 := by
    have hmul := H.card_mul_index
    rw [hH_card, hFu_card] at hmul
    have hidx : H.index = 4 := by omega
    rwa [← Subgroup.index_eq_card]
  have hD_le : davenportConst (Additive (Fˣ ⧸ H)) ≤ 4 := by
    refine (davenportConst_le_card (Additive (Fˣ ⧸ H))).trans_eq ?_
    rw [Nat.card_congr Additive.toMul, hQ_card]
  rw [orderClosureDavenportConstant_def, show (4 : ℕ∞) = ((4 : ℕ) : ℕ∞) from rfl,
    generalizedDavenportConstant_le_natCast_iff]
  intro α _
  by_cases hzero : ∃ i : Fin 4, ψ (α i) = 0
  · obtain ⟨i, hi⟩ := hzero
    refine hasSubsetSubprod_iff.mpr ⟨{i}, Finset.singleton_nonempty i, ?_⟩
    rw [Finset.prod_singleton, SetLike.mem_coe, hmem_iff, hi]; rfl
  · push Not at hzero
    let u : Fin 4 → Fˣ := fun i ↦ Units.mk0 (ψ (α i)) (hzero i)
    let g : Fin 4 → Additive (Fˣ ⧸ H) := fun i ↦ Additive.ofMul (QuotientGroup.mk' H (u i))
    obtain ⟨S, hSne, hSsum⟩ := hasZeroSumSubseq_of_davenportConst_le hD_le g
    have hSprod : (∏ i ∈ S, u i) ∈ H := by
      rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_prod]
      exact Additive.ofMul.injective (by simpa [g, ofMul_prod] using hSsum)
    obtain ⟨a, ha⟩ := hSprod
    refine hasSubsetSubprod_iff.mpr ⟨S, hSne, SetLike.mem_coe.mpr ((hmem_iff _).mpr ?_)⟩
    rw [map_prod, show (∏ i ∈ S, ψ (α i)) = ((∏ i ∈ S, u i : Fˣ) : F) from
      (map_prod (Units.coeHom F) u S).symm, ← ha]
    rfl

/-- By Theorem 2.3, `ℤ[3i]` has finite elasticity. -/
theorem monoidElasticity_quadraticSuborder_neg_one_three_lt_top :
    let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_of_lt_zero (by decide)
    monoidElasticity (quadraticSuborder (-1) 3).toRingOfIntegers < ⊤ := by
  dsimp only
  let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_of_lt_zero (by decide)
  have hCl : NumberField.classNumber (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0) = 1 :=
    _root_.QuadraticAlgebra.classNumber_eq_one_of_natAbs_le_two (d := -1) (by decide)
  exact monoidElasticity_lt_top_of_orderClosureDavenportConstant_lt_top hCl _
    isPrime_conductor_quadraticSuborder_neg_one_three
    (orderClosureDavenportConstant_quadraticSuborder_neg_one_three_le_four.trans_lt (by decide))

/-- By Theorem 2.3, `ℤ[3i]` (viewed as `toSubalgebra`) has finite elasticity. -/
theorem monoidElasticity_toSubalgebra_quadraticSuborder_neg_one_three_lt_top :
    let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_of_lt_zero (by decide)
    monoidElasticity (quadraticSuborder (-1) 3).toSubalgebra < ⊤ := by
  dsimp only
  let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_of_lt_zero (by decide)
  rw [← monoidElasticity_toRingOfIntegers_eq]
  exact monoidElasticity_quadraticSuborder_neg_one_three_lt_top

private theorem gaussian_unit_cases (hnsq : Fact (¬ IsSquare (-1 : ℤ)))
    (e : 𝓞 (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0) ≃ₐ[ℤ] QuadraticAlgebra ℤ (-1) 0)
    (u : (𝓞 (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0))ˣ) :
    e (u : 𝓞 _) = ⟨1, 0⟩ ∨ e (u : 𝓞 _) = ⟨-1, 0⟩ ∨ e (u : 𝓞 _) = ⟨0, 1⟩ ∨
      e (u : 𝓞 _) = ⟨0, -1⟩ := by
  let _ := hnsq
  have hnorm : (e (u : 𝓞 _)).norm = 1 :=
    (_root_.QuadraticAlgebra.isUnit_iff_norm_eq_one_of_discr_nonpos (a := (-1 : ℤ)) (b := 0)
      (by norm_num [_root_.QuadraticAlgebra.discr_def]) (e (u : 𝓞 _))).mp
      (u.isUnit.map e.toRingHom)
  rw [_root_.QuadraticAlgebra.norm_def] at hnorm
  have hsq : (e (u : 𝓞 _)).re ^ 2 + (e (u : 𝓞 _)).im ^ 2 = 1 := by linear_combination hnorm
  have hre_bound : -1 ≤ (e (u : 𝓞 _)).re ∧ (e (u : 𝓞 _)).re ≤ 1 :=
    ⟨by nlinarith [sq_nonneg (e (u : 𝓞 _)).im], by nlinarith [sq_nonneg (e (u : 𝓞 _)).im]⟩
  have him_bound : -1 ≤ (e (u : 𝓞 _)).im ∧ (e (u : 𝓞 _)).im ≤ 1 :=
    ⟨by nlinarith [sq_nonneg (e (u : 𝓞 _)).re], by nlinarith [sq_nonneg (e (u : 𝓞 _)).re]⟩
  rcases (by omega : (e (u : 𝓞 _)).re = -1 ∨ (e (u : 𝓞 _)).re = 0 ∨ (e (u : 𝓞 _)).re = 1) with
    hr | hr | hr
  · have him0 : (e (u : 𝓞 _)).im = 0 := by nlinarith
    exact Or.inr (Or.inl (by ext; exacts [hr, him0]))
  · rcases (by omega :
        (e (u : 𝓞 _)).im = -1 ∨ (e (u : 𝓞 _)).im = 0 ∨ (e (u : 𝓞 _)).im = 1) with hi | hi | hi
    · exact Or.inr (Or.inr (Or.inr (by ext; exacts [hr, hi])))
    · rw [hr, hi] at hsq; norm_num at hsq
    · exact Or.inr (Or.inr (Or.inl (by ext; exacts [hr, hi])))
  · have him0 : (e (u : 𝓞 _)).im = 0 := by nlinarith
    exact Or.inl (by ext; exacts [hr, him0])

private theorem mod_five_pow_two_add_sub_i (x : QuadraticAlgebra (ZMod 5) (-1 : ZMod 5) 0)
    (hx : x ^ 2 = -x) : ∀ {n : ℕ}, 1 ≤ n → x ^ n = (-1) ^ (n - 1) * x
  | 0, h => by omega
  | 1, _ => by simp
  | n + 2, _ => by
    have ih := mod_five_pow_two_add_sub_i x hx (n := n + 1) (by omega)
    rw [pow_succ, ih, show n + 2 - 1 = (n + 1 - 1) + 1 by omega, pow_succ]
    calc
      (-1) ^ (n + 1 - 1) * x * x = (-1) ^ (n + 1 - 1) * (x ^ 2) := by ring
      _ = (-1) ^ (n + 1 - 1) * (-x) := by rw [hx]
      _ = (-1) ^ (n + 1 - 1) * (-1) * x := by ring

private theorem zmod5_unit_im_ne_zero :
    ∀ a b s : ZMod 5,
      ((a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1)) →
      (s = 1 ∨ s = -1) → a * s + b * 2 ≠ 0 := by
  decide

private theorem unit_mul_two_add_sub_i_pow_not_mem (hnsq : Fact (¬ IsSquare (-1 : ℤ)))
    (s : ℤ) (hs : s = 1 ∨ s = -1) :
    let K := QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0
    let e : 𝓞 K ≃ₐ[ℤ] QuadraticAlgebra ℤ (-1) 0 :=
      _root_.QuadraticAlgebra.ringOfIntegersEquiv squarefree_one.neg (by decide)
    ∀ {n : ℕ}, 1 ≤ n → ∀ u : (𝓞 K)ˣ,
      (u : 𝓞 K) * (e.symm ⟨2, s⟩) ^ n ∉ (quadraticSuborder (-1) 5).toRingOfIntegers := by
  dsimp only
  let _ := hnsq
  let K := QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0
  let e : 𝓞 K ≃ₐ[ℤ] QuadraticAlgebra ℤ (-1) 0 :=
    _root_.QuadraticAlgebra.ringOfIntegersEquiv squarefree_one.neg (by decide)
  intro n hn u hmem
  rw [mem_quadraticSuborder_neg_one_iff_modEq hnsq 5 e] at hmem
  let φ : QuadraticAlgebra ℤ (-1) 0 →+* QuadraticAlgebra (ZMod 5) (-1 : ZMod 5) 0 :=
    _root_.QuadraticAlgebra.mapRingHom (Int.castRingHom (ZMod 5)) (-1) 0
  let x : QuadraticAlgebra (ZMod 5) (-1 : ZMod 5) 0 := ⟨(2 : ZMod 5), (s : ZMod 5)⟩
  have hx_sq : x ^ 2 = -x := by rcases hs with rfl | rfl <;> ext <;> decide
  have hpow := mod_five_pow_two_add_sub_i x hx_sq hn
  have hφ_im : (φ (e ((u : 𝓞 K) * (e.symm ⟨2, s⟩) ^ n))).im = 0 := hmem
  rw [map_mul, map_pow, AlgEquiv.apply_symm_apply, map_mul, map_pow,
    show φ ⟨2, s⟩ = x from rfl, hpow] at hφ_im
  have hsc : ((-1 : QuadraticAlgebra (ZMod 5) (-1 : ZMod 5) 0) ^ (n - 1)) =
      algebraMap (ZMod 5) _ ((-1 : ZMod 5) ^ (n - 1)) := by rw [map_pow, map_neg, map_one]
  have hprod_im : ∀ w : QuadraticAlgebra (ZMod 5) (-1 : ZMod 5) 0,
      (w * ((-1) ^ (n - 1) * x)).im = (-1 : ZMod 5) ^ (n - 1) * (w * x).im := fun w ↦ by
    rw [show w * ((-1) ^ (n - 1) * x) =
      algebraMap (ZMod 5) _ ((-1 : ZMod 5) ^ (n - 1)) * (w * x) by rw [← hsc]; ring]
    simp only [_root_.QuadraticAlgebra.im_mul, _root_.QuadraticAlgebra.algebraMap_re,
      _root_.QuadraticAlgebra.algebraMap_im, zero_mul, add_zero]
  rw [hprod_im] at hφ_im
  have hwx_im : (φ (e (u : 𝓞 K)) * x).im = 0 := by
    have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact (mul_eq_zero.mp hφ_im).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  have him_eval : ∀ a b : ℤ,
      (φ ⟨a, b⟩ * x).im = (a : ZMod 5) * (s : ZMod 5) + (b : ZMod 5) * 2 := fun a b ↦ by
    change (a : ZMod 5) * (s : ZMod 5) + (b : ZMod 5) * 2 + 0 * (b : ZMod 5) * (s : ZMod 5) = _
    ring
  rcases gaussian_unit_cases hnsq e u with h | h | h | h <;> rw [h, him_eval] at hwx_im <;>
    exact zmod5_unit_im_ne_zero _ _ _ (by simp) (by rcases hs with rfl | rfl <;> simp) hwx_im

private theorem five_mul_two_add_sub_i_pow_irreducible (hnsq : Fact (¬ IsSquare (-1 : ℤ)))
    (s : ℤ) (hs : s = 1 ∨ s = -1) (n : ℕ) :
    let K := QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0
    let e : 𝓞 K ≃ₐ[ℤ] QuadraticAlgebra ℤ (-1) 0 :=
      _root_.QuadraticAlgebra.ringOfIntegersEquiv squarefree_one.neg (by decide)
    let p : 𝓞 K := e.symm ⟨2, s⟩
    Irreducible (⟨5 * p ^ n, conductor_mul_mem_toRingOfIntegers
      (by rw [conductor_intAddMulOrder (_root_.QuadraticAlgebra.finrank_eq_two _ _) 5]
          exact Ideal.mem_span_singleton_self _) _⟩ :
      (quadraticSuborder (-1) 5).toRingOfIntegers) := by
  dsimp only
  let _ := hnsq
  let K := QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0
  let e : 𝓞 K ≃ₐ[ℤ] QuadraticAlgebra ℤ (-1) 0 :=
    _root_.QuadraticAlgebra.ringOfIntegersEquiv squarefree_one.neg (by decide)
  let p : 𝓞 K := e.symm ⟨2, s⟩
  let q : 𝓞 K := e.symm ⟨2, -s⟩
  have h5_eq : (5 : 𝓞 K) = q * p := e.injective <| by
    rw [map_mul, map_ofNat, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    rcases hs with rfl | rfl <;> ext <;> decide
  have hp_irr : Irreducible p := (MulEquiv.irreducible_iff e.symm.toMulEquiv).mpr
    (_root_.QuadraticAlgebra.irreducible_of_prime_norm (by
      rcases hs with rfl | rfl <;> exact Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)))
  have hq_irr : Irreducible q := (MulEquiv.irreducible_iff e.symm.toMulEquiv).mpr
    (_root_.QuadraticAlgebra.irreducible_of_prime_norm (by
      rcases hs with rfl | rfl <;> exact Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)))
  have hCl : NumberField.classNumber K = 1 :=
    _root_.QuadraticAlgebra.classNumber_eq_one_of_natAbs_le_two (d := -1) (by decide)
  have _ : UniqueFactorizationMonoid (𝓞 K) :=
    uniqueFactorizationMonoid_iff_classNumber_eq_one.mpr hCl
  have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
  have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
  have hr5 : (5 : 𝓞 K) ∈ (quadraticSuborder (-1) 5).conductor := by
    rw [conductor_intAddMulOrder (_root_.QuadraticAlgebra.finrank_eq_two _ _) 5]
    exact Ideal.mem_span_singleton_self _
  let γ : (quadraticSuborder (-1) 5).toRingOfIntegers :=
    ⟨5 * p ^ n, conductor_mul_mem_toRingOfIntegers hr5 _⟩
  have hγ_nunit : ¬ IsUnit γ := fun hu ↦ hq_irr.not_isUnit <|
    isUnit_of_dvd_unit ⟨p, h5_eq⟩ (isUnit_of_dvd_unit (dvd_mul_right (5 : 𝓞 K) (p ^ n))
      (hu.map (quadraticSuborder (-1) 5).toRingOfIntegers.val))
  refine ⟨hγ_nunit, fun x y hxy ↦ ?_⟩
  by_contra! hnonunits
  rcases hnonunits with ⟨hxu, hyu⟩
  have hprod : (x : 𝓞 K) * (y : 𝓞 K) = q * p ^ (n + 1) := by
    have hc := congrArg Subtype.val hxy.symm
    change (x : 𝓞 K) * (y : 𝓞 K) = 5 * p ^ n at hc
    rw [hc, h5_eq, mul_assoc, ← pow_succ']
  have hstep : ∀ {a b : (quadraticSuborder (-1) 5).toRingOfIntegers},
      ¬ IsUnit a → (a : 𝓞 K) * (b : 𝓞 K) = q * p ^ (n + 1) → q ∣ (b : 𝓞 K) → False := by
    intro a b hau hab ⟨c, hc⟩
    have hdvd : (a : 𝓞 K) ∣ p ^ (n + 1) := ⟨c, mul_left_cancel₀ hq_irr.ne_zero <| by
      rw [mul_left_comm, ← hc, ← hab]⟩
    obtain ⟨k, _, u, hu⟩ := (dvd_prime_pow hp_prime (n + 1)).mp hdvd
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [pow_zero] at hu
      exact hau ((order_isUnit_coe_iff _ a).mp (IsUnit.of_mul_eq_one (u : 𝓞 K) hu))
    · have ha_eq : (↑u⁻¹ : 𝓞 K) * p ^ k = (a : 𝓞 K) := by
        rw [← hu]; simp [mul_left_comm]
      exact unit_mul_two_add_sub_i_pow_not_mem hnsq s hs hk_pos u⁻¹ (ha_eq ▸ a.2)
  rcases hq_prime.dvd_or_dvd ⟨p ^ (n + 1), hprod⟩ with hqx | hqy
  · exact hstep hyu (by rw [mul_comm, hprod]) hqx
  · exact hstep hxu hprod hqy

/-- In Example 2.5, `monoidElasticity (quadraticSuborder (-1) 5).toRingOfIntegers = ⊤`. -/
theorem monoidElasticity_quadraticSuborder_neg_one_five_eq_top :
    let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_of_lt_zero (by decide)
    monoidElasticity (quadraticSuborder (-1) 5).toRingOfIntegers = ⊤ := by
  dsimp only
  let hnsq : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_of_lt_zero (by decide)
  let _ := hnsq
  let K := QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0
  let O := quadraticSuborder (-1) 5
  let e : 𝓞 K ≃ₐ[ℤ] QuadraticAlgebra ℤ (-1) 0 :=
    _root_.QuadraticAlgebra.ringOfIntegersEquiv squarefree_one.neg (by decide)
  have hr5 : (5 : 𝓞 K) ∈ O.conductor := by
    rw [conductor_intAddMulOrder (_root_.QuadraticAlgebra.finrank_eq_two _ _) 5]
    exact Ideal.mem_span_singleton_self _
  let p : 𝓞 K := e.symm ⟨2, 1⟩
  let q : 𝓞 K := e.symm ⟨2, -1⟩
  have hpq : p * q = 5 := e.injective <| by
    rw [map_mul, map_ofNat, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]; ext <;> decide
  let f : O.toRingOfIntegers := ⟨5, O.conductor_le_toRingOfIntegers hr5⟩
  have h5_irr : Irreducible f := by
    rw [show f = ⟨5 * p ^ 0, conductor_mul_mem_toRingOfIntegers hr5 _⟩ from
      Subtype.ext (by change (5 : 𝓞 K) = 5 * p ^ 0; rw [pow_zero, mul_one])]
    exact five_mul_two_add_sub_i_pow_irreducible hnsq 1 (Or.inl rfl) 0
  have hle_all : ∀ n : ℕ, ((n + 2 : ℕ) : ℝ≥0∞) / 2 ≤ monoidElasticity O.toRingOfIntegers := by
    intro n
    let a : O.toRingOfIntegers := ⟨5 * p ^ n, conductor_mul_mem_toRingOfIntegers hr5 _⟩
    let b : O.toRingOfIntegers := ⟨5 * q ^ n, conductor_mul_mem_toRingOfIntegers hr5 _⟩
    have ha_irr : Irreducible a := five_mul_two_add_sub_i_pow_irreducible hnsq 1 (Or.inl rfl) n
    have hb_irr : Irreducible b := five_mul_two_add_sub_i_pow_irreducible hnsq (-1) (Or.inr rfl) n
    have hprod_eq : a * b = f ^ (n + 2) := Subtype.ext <| by
      change (5 * p ^ n) * (5 * q ^ n) = (5 : 𝓞 K) ^ (n + 2)
      calc
        (5 * p ^ n) * (5 * q ^ n) = 5 ^ 2 * (p * q) ^ n := by ring
        _ = 5 ^ 2 * 5 ^ n := by rw [hpq]
        _ = 5 ^ (n + 2) := by rw [← pow_add, add_comm]
    have hx_ne0 : (f ^ (n + 2)) ≠ 0 := pow_ne_zero _ h5_irr.ne_zero
    have hx_nunit : ¬ IsUnit (f ^ (n + 2)) := by
      rw [isUnit_pow_iff (by omega)]; exact h5_irr.not_isUnit
    have h2_mem : 2 ∈ factorizationLengths (f ^ (n + 2)) :=
      (mem_factorizationLengths_iff_exists_prod_irreducible hx_nunit).mpr
        ⟨![a, b], fun i ↦ by fin_cases i <;> [exact ha_irr; exact hb_irr],
          by rw [Fin.prod_univ_two]; exact hprod_eq⟩
    have hn2_mem : n + 2 ∈ factorizationLengths (f ^ (n + 2)) :=
      (mem_factorizationLengths_iff_exists_prod_irreducible hx_nunit).mpr
        ⟨fun _ ↦ f, fun _ ↦ h5_irr, by simp⟩
    exact (div_le_elementElasticity hn2_mem h2_mem).trans
      (elementElasticity_le_monoidElasticity hx_ne0 hx_nunit)
  by_contra hlt
  have hlt_top : monoidElasticity O.toRingOfIntegers < ⊤ := lt_top_iff_ne_top.mpr hlt
  obtain ⟨k, hk⟩ :=
    ENNReal.exists_nat_gt (ENNReal.mul_lt_top (ENNReal.natCast_lt_top 2) hlt_top).ne
  have hmul_le : ((k + 2 : ℕ) : ℝ≥0∞) ≤ 2 * monoidElasticity O.toRingOfIntegers := by
    have h := (ENNReal.div_le_iff_le_mul (Or.inl two_ne_zero)
      (Or.inl (ENNReal.natCast_ne_top 2))).mp (hle_all k)
    rwa [mul_comm] at h
  have hk_lt : (k : ℝ≥0∞) < ((k + 2 : ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega : k < k + 2)
  exact (hk_lt.trans_le hmul_le).not_gt hk

/-- In Example 2.5, `monoidElasticity (quadraticSuborder (-1) 5).toSubalgebra = ⊤`. -/
theorem monoidElasticity_toSubalgebra_quadraticSuborder_neg_one_five_eq_top :
    let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_of_lt_zero (by decide)
    monoidElasticity (quadraticSuborder (-1) 5).toSubalgebra = ⊤ := by
  dsimp only
  let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_of_lt_zero (by decide)
  rw [← monoidElasticity_toRingOfIntegers_eq]
  exact monoidElasticity_quadraticSuborder_neg_one_five_eq_top

/-- In Example 2.5, `orderClosureDavenportConstant (quadraticSuborder (-1) 5) = ⊤`. -/
theorem orderClosureDavenportConstant_quadraticSuborder_neg_one_five_eq_top :
    let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_of_lt_zero (by decide)
    orderClosureDavenportConstant (quadraticSuborder (-1) 5) = ⊤ := by
  dsimp only
  let hnsq : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_of_lt_zero (by decide)
  let _ := hnsq
  let K := QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0
  let e : 𝓞 K ≃ₐ[ℤ] QuadraticAlgebra ℤ (-1) 0 :=
    _root_.QuadraticAlgebra.ringOfIntegersEquiv squarefree_one.neg (by decide)
  let p : 𝓞 K := e.symm ⟨2, 1⟩
  have hp_irr : Irreducible p := (MulEquiv.irreducible_iff e.symm.toMulEquiv).mpr
    (_root_.QuadraticAlgebra.irreducible_of_prime_norm
      (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)))
  rw [orderClosureDavenportConstant_def, generalizedDavenportConstant_eq_top_iff]
  intro n
  refine ⟨fun _ : Fin n ↦ p, isIrreducibleProd_iff.mpr fun _ ↦ hp_irr, ?_⟩
  intro hsub
  rcases hasSubsetSubprod_iff.mp hsub with ⟨S, hSne, hSmem⟩
  rw [Finset.prod_const] at hSmem
  exact unit_mul_two_add_sub_i_pow_not_mem hnsq 1 (Or.inl rfl) (Finset.card_pos.mpr hSne) 1
    (by rw [Units.val_one, one_mul]; exact SetLike.mem_coe.mp hSmem)

end ExampleTwoFive

end Papers.arxiv_2506_13532
