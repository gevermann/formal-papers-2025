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
public import Papers.arxiv_2506_13532.FiniteElasticity
public import Papers.arxiv_2506_13532.QuadraticDavenport

import Mathlib.NumberTheory.NumberField.Norm
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Exact Elasticity of Imaginary Quadratic Suborders of Prime Conductor

Formalization of the elasticity computation for $\mathbb{Z}[p\omega]$ in Section 3 and
Example 2.12 of Jared Kettinger, *A Generalized Davenport Constant of the Second Kind*
(`arXiv:2506.13532v4`), proved under standard Lean axioms:

1. **Away-from-conductor bound** (`main.tex` lines 787–788, 798–801): nonzero `β ∈ ℤ[pω]` not
   divisible by `p` satisfies `elementElasticity β ≤ (p + 1) / 2 < 1 + p / 2`.
2. **Factor-stripping reduction** (`main.tex` lines 789–791): by Theorem 3.5, stripping an
   irreducible `π ∈ ℤ[pω]` coprime to `p` dividing `β ∈ p 𝓞 K` gives `δ ∈ p 𝓞 K` with
   `elementElasticity β ≤ elementElasticity δ` and strictly fewer prime factors in `𝓞 K`.
3. **General upper bound** (`main.tex` lines 798–822): when all coprime prime factors of `α` lie
   outside `ℤ[pω]`, factorizations `L₁, L₂` satisfy `2 * L₁.card ≤ (2 + p) * L₂.card`, giving
   `elementElasticity α ≤ 1 + p / 2` in general.
4. **Theorem 3.6 & accepted elasticity** (`main.tex` lines 793–833):
   `monoidElasticity (quadraticSuborder d p).toRingOfIntegers = 1 + p / 2` (and `.toSubalgebra`),
   `= (orderClosureDavenportConstant + 1) / 2`, realized via `(p ∏ γ_i)(p ∏ \bar γ_i)`.
5. **Examples 3.7 & 2.12** (`main.tex` lines 714–716, 835–837): for `d = -7, p = 5`,
   `monoidElasticity = 7 / 2`, `2, 7 ∈ factorizationLengths 800`, `elementElasticity 800 = 7 / 2`,
   and Theorem 2.11 yields `orderClosureDavenportConstant = 6 = 2 * (7 / 2 - 1) + 1`.

## Formalization Notes

None (uses Theorem 3.2 `orderClosureDavenportConstant = p + 1` from `QuadraticDavenport`).
-/

public section

namespace Papers.arxiv_2506_13532

open _root_.NumberField TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open scoped ENNReal NNReal _root_.NumberField nonZeroDivisors

/-! ### 1. Away-from-conductor elasticity bound -/

section AwayFromConductorQuadratic

private lemma ideal_span_sup_conductor_eq_top_of_not_dvd {d : ℤ} (hsf : Squarefree d)
    (hd : d < -3) [Fact (¬ IsSquare d)]
    (hCl : NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1)
    {p : ℕ} (hp : p.Prime) [NeZero p] (hkr : TauCeti.kroneckerSym d p = -1)
    (β : (quadraticSuborder d p).toRingOfIntegers)
    (hndvd : ¬ ((p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) ∣
      (β : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)))) :
    Ideal.span {(β : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))} ⊔
      (quadraticSuborder d p).conductor = ⊤ := by
  have hmax : (quadraticSuborder d p).conductor.IsMaximal :=
    (isPrime_conductor_quadraticSuborder_of_kroneckerSym_eq_neg_one
      hsf hd hCl hp hkr).isMaximal (quadraticSuborder d p).conductor_ne_bot
  by_contra hne
  have hmem : (β : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) ∈ (quadraticSuborder d p).conductor := by
    rw [hmax.eq_of_le hne le_sup_right]
    exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  rw [conductor_intAddMulOrder (_root_.QuadraticAlgebra.finrank_eq_two _ _) p,
    Ideal.mem_span_singleton] at hmem
  exact hndvd hmem

/-- **Away-from-conductor elasticity bound**: for squarefree `d < -3` with `h(ℚ(√d)) = 1`, prime
`p` with `(d / p) = -1`, and nonzero `β ∈ ℤ[pω]` not divisible by `p`, we have
`elementElasticity β ≤ (p + 1) / 2`. -/
theorem elementElasticity_le_add_one_div_two_of_not_dvd {d : ℤ} (hsf : Squarefree d)
    (hd : d < -3) [Fact (¬ IsSquare d)]
    (hCl : NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1)
    {p : ℕ} (hp : p.Prime) [NeZero p] (hkr : TauCeti.kroneckerSym d p = -1)
    {β : (quadraticSuborder d p).toRingOfIntegers} (hβ0 : β ≠ 0)
    (hndvd : ¬ ((p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) ∣
      (β : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)))) :
    elementElasticity β ≤ ((p : ℝ≥0∞) + 1) / 2 := by
  refine (elementElasticity_le_card_pic_div_two_of_sup_eq_top (quadraticSuborder d p) hβ0
    (ideal_span_sup_conductor_eq_top_of_not_dvd hsf hd hCl hp hkr β hndvd)).trans_eq ?_
  rw [card_pic_quadraticSuborder_eq_add_one_of_kroneckerSym_eq_neg_one hsf hd hCl hp hkr,
    Nat.cast_add, Nat.cast_one, max_eq_right]
  rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), one_mul]
  exact_mod_cast (by have := hp.two_le; omega : 2 ≤ p + 1)

/-- Away-from-conductor elasticity bound phrased via non-membership in `conductor`. -/
theorem elementElasticity_le_add_one_div_two_of_notMem_conductor {d : ℤ} (hsf : Squarefree d)
    (hd : d < -3) [Fact (¬ IsSquare d)]
    (hCl : NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1)
    {p : ℕ} (hp : p.Prime) [NeZero p] (hkr : TauCeti.kroneckerSym d p = -1)
    {β : (quadraticSuborder d p).toRingOfIntegers}
    (hβ : (β : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) ∉ (quadraticSuborder d p).conductor) :
    elementElasticity β ≤ ((p : ℝ≥0∞) + 1) / 2 := by
  refine elementElasticity_le_add_one_div_two_of_not_dvd hsf hd hCl hp hkr
    (fun h0 ↦ hβ (by simp [h0])) ?_
  rwa [← Ideal.mem_span_singleton,
    ← conductor_intAddMulOrder (_root_.QuadraticAlgebra.finrank_eq_two _ _) p]

/-- Strict inequality `(p + 1) / 2 < 1 + p / 2` in `ℝ≥0∞`. -/
theorem add_one_div_two_lt_one_add_div_two (p : ℕ) :
    ((p : ℝ≥0∞) + 1) / 2 < 1 + (p : ℝ≥0∞) / 2 := by
  rw [ENNReal.add_div, add_comm (1 : ℝ≥0∞) _]
  refine ENNReal.add_lt_add_left
    (ENNReal.div_lt_top (ENNReal.natCast_ne_top p) two_ne_zero).ne ?_
  rw [ENNReal.div_lt_iff (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), one_mul]; norm_num

/-- Any nonzero element of `ℤ[pω]` outside the conductor strictly fails to attain `1 + p / 2`. -/
theorem elementElasticity_lt_one_add_div_two_of_not_dvd {d : ℤ} (hsf : Squarefree d)
    (hd : d < -3) [Fact (¬ IsSquare d)]
    (hCl : NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1)
    {p : ℕ} (hp : p.Prime) [NeZero p] (hkr : TauCeti.kroneckerSym d p = -1)
    {β : (quadraticSuborder d p).toRingOfIntegers} (hβ0 : β ≠ 0)
    (hndvd : ¬ ((p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) ∣
      (β : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)))) :
    elementElasticity β < 1 + (p : ℝ≥0∞) / 2 :=
  (elementElasticity_le_add_one_div_two_of_not_dvd hsf hd hCl hp hkr hβ0 hndvd).trans_lt
    (add_one_div_two_lt_one_add_div_two p)

end AwayFromConductorQuadratic

/-! ### 2. Factor-stripping reduction via Theorem 3.5 -/

section FactorStripping

private lemma span_singleton_ne_bot_el {K : Type*} [Field K] [NumberField K]
    (O : NumberFieldOrder K) {x : O.toRingOfIntegers} (hx0 : x ≠ 0) :
    Ideal.span {(x : 𝓞 K)} ≠ ⊥ :=
  Ideal.span_singleton_eq_bot.not.mpr fun h ↦ hx0 (Subtype.ext h)

private lemma irreducible_coe_mem_order {K : Type*} [Field K] [NumberField K]
    (O : NumberFieldOrder K) {π : 𝓞 K} (hπ : Irreducible π) (hπO : π ∈ O.toRingOfIntegers) :
    Irreducible (⟨π, hπO⟩ : O.toRingOfIntegers) :=
  ⟨mt (order_isUnit_coe_iff O ⟨π, hπO⟩).mpr hπ.not_isUnit, fun a b hab ↦
    (hπ.isUnit_or_isUnit (congrArg Subtype.val hab)).imp
      (order_isUnit_coe_iff O a).mp (order_isUnit_coe_iff O b).mp⟩

/-- **Factor-stripping reduction (`main.tex` lines 789–791)**: if `β ∈ p 𝓞 K` is nonzero and an
irreducible `π ∈ ℤ[pω]` coprime to `p` divides `β` in `𝓞 K`, then `β = ⟨π, hπO⟩ * δ` for some
`δ ∈ p 𝓞 K` with `elementElasticity β ≤ elementElasticity δ` and strictly fewer prime factors in
`𝓞 K`. -/
theorem exists_factor_strip_of_prime_mem_quadraticSuborder {d : ℤ} [Fact (¬ IsSquare d)]
    (hCl : NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1)
    {p : ℕ} (hp : p.Prime) [NeZero p]
    (β : (quadraticSuborder d p).toRingOfIntegers) (hβ0 : β ≠ 0)
    (hpβ : (p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) ∣
      (β : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)))
    {π : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)} (hπ_irr : Irreducible π)
    (hπO : π ∈ (quadraticSuborder d p).toRingOfIntegers)
    (hcop : IsCoprime π (p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)))
    (hdvd : π ∣ (β : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))) :
    ∃ δ : (quadraticSuborder d p).toRingOfIntegers,
      δ ≠ 0 ∧ (p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) ∣
        (δ : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) ∧
      β = ⟨π, hπO⟩ * δ ∧ elementElasticity β ≤ elementElasticity δ ∧
      (UniqueFactorizationMonoid.normalizedFactors
        (Ideal.span {(δ : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))})).card <
        (UniqueFactorizationMonoid.normalizedFactors
          (Ideal.span {(β : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))})).card := by
  classical
  let K := QuadraticAlgebra ℚ (d : ℚ) 0
  let O := quadraticSuborder d p
  have ⟨w, hw⟩ := hdvd
  have hpw : (p : 𝓞 K) ∣ w := hcop.symm.dvd_of_dvd_mul_left (hw ▸ hpβ)
  have hwO : w ∈ O.toRingOfIntegers := by
    obtain ⟨y, rfl⟩ := hpw; exact mem_toRingOfIntegers_intAddMulOrder.mpr ⟨0, y, by simp⟩
  let δ : O.toRingOfIntegers := ⟨w, hwO⟩
  let πO : O.toRingOfIntegers := ⟨π, hπO⟩
  have hβ_eq : β = πO * δ := Subtype.ext hw
  have hδ0 : δ ≠ 0 := fun h0 ↦ hβ0 (by rw [hβ_eq, h0, mul_zero])
  have hp_nu : ¬ IsUnit (p : 𝓞 K) := fun hu ↦
    hp.not_dvd_one (RingOfIntegers.natCast_dvd_natCast.mp hu.dvd)
  have hδ_nu : ¬ IsUnit δ := fun hu ↦
    hp_nu (isUnit_of_dvd_unit hpw ((order_isUnit_coe_iff O δ).mpr hu))
  have hπO_irr : Irreducible πO := irreducible_coe_mem_order O hπ_irr hπO
  have hlen_sub : ∀ {n : ℕ}, n ∈ factorizationLengths β →
      ∃ m ∈ factorizationLengths δ, n = m + 1 := fun {n} hn ↦ by
    rcases mem_factorizationLengths_iff.mp hn with ⟨L, hL, rfl⟩
    obtain ⟨α, hαL, hα_assoc⟩ :=
      associated_mem_of_isIrreducibleFactorization_quadraticSuborder_of_irreducible
        hCl hp β hπ_irr hπO hcop hdvd hL
    have hL_eq : α ::ₘ L.erase α = L := Multiset.cons_erase hαL
    obtain ⟨v, hv⟩ := (hα_assoc.symm.mul_right (L.erase α).prod).trans
      (show Associated (α * (L.erase α).prod) (πO * δ) by
        rw [← Multiset.prod_cons, hL_eq, ← hβ_eq]; exact hL.2)
    have hassoc_δ : Associated (L.erase α).prod δ :=
      ⟨v, mul_left_cancel₀ hπO_irr.ne_zero (by simpa only [mul_assoc] using hv)⟩
    exact ⟨(L.erase α).card, mem_factorizationLengths_iff.mpr
      ⟨L.erase α, ⟨fun a ha ↦ hL.1 a (hL_eq ▸ Multiset.mem_cons_of_mem ha), hassoc_δ⟩, rfl⟩,
      (congrArg Multiset.card hL_eq.symm).trans (Multiset.card_cons α _)⟩
  have _ : IsBoundedFactorizationMonoid O.toRingOfIntegers :=
    isBoundedFactorizationMonoid_toRingOfIntegers O
  have helas : elementElasticity β ≤ elementElasticity δ := by
    rw [elementElasticity_le_iff]; rintro n hn m hm
    obtain ⟨n', hn', rfl⟩ := hlen_sub hn; obtain ⟨m', hm', rfl⟩ := hlen_sub hm
    have hm'_pos : 0 < m' := pos_of_mem_factorizationLengths hδ_nu hm'
    rcases le_or_gt n' m' with hnm | hmn
    · have hle : ((n' + 1 : ℕ) : ℝ≥0∞) ≤ ((m' + 1 : ℕ) : ℝ≥0∞) * 1 := by
        rw [mul_one]; exact_mod_cast Nat.add_le_add_right hnm 1
      exact (ENNReal.div_le_of_le_mul' hle).trans
        (IsBoundedFactorizationMonoid.one_le_elementElasticity hδ0 hδ_nu)
    · refine le_trans ?_ (div_le_elementElasticity hn' hm')
      rw [ENNReal.div_le_iff_le_mul (Or.inl (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m')))
        (Or.inl (ENNReal.natCast_ne_top (m' + 1))), div_eq_mul_inv, mul_right_comm,
        ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr hm'_pos.ne'))
        (Or.inl (ENNReal.natCast_ne_top m'))]
      exact_mod_cast (by nlinarith : (n' + 1) * m' ≤ n' * (m' + 1))
  have _ : UniqueFactorizationMonoid (𝓞 K) :=
    uniqueFactorizationMonoid_iff_classNumber_eq_one.mpr hCl
  have hπI0 : Ideal.span {π} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hπ_irr.ne_zero
  have hπ_span_prime : Prime (Ideal.span {π}) := Ideal.prime_of_isPrime hπI0
    ((Ideal.span_singleton_prime hπ_irr.ne_zero).mpr
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr))
  have hcard_lt : (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(δ : 𝓞 K)})).card <
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(β : 𝓞 K)})).card := by
    rw [show (β : 𝓞 K) = π * (δ : 𝓞 K) from hw, ← Ideal.span_singleton_mul_span_singleton,
      UniqueFactorizationMonoid.normalizedFactors_mul hπI0 (span_singleton_ne_bot_el O hδ0),
      UniqueFactorizationMonoid.normalizedFactors_irreducible hπ_span_prime.irreducible,
      Multiset.card_add, Multiset.card_singleton]; omega
  exact ⟨δ, hδ0, hpw, hβ_eq, helas, hcard_lt⟩

end FactorStripping

/-! ### 3. General elasticity upper bound in $\mathbb{Z}[p\omega]$ -/

section UpperBound

private noncomputable def spanFactors {K : Type*} [Field K] [NumberField K] (x : 𝓞 K) :
    Multiset (Ideal (𝓞 K)) :=
  UniqueFactorizationMonoid.normalizedFactors (Ideal.span {x})

private lemma prod_spanFactors_eq {K : Type*} [Field K] [NumberField K] {x : 𝓞 K} (hx : x ≠ 0) :
    (spanFactors x).prod = Ideal.span {x} :=
  Ideal.prod_normalizedFactors_eq_self (Ideal.span_singleton_eq_bot.not.mpr hx)

private lemma normalizedFactors_span_prime {K : Type*} [Field K] [NumberField K] {r : 𝓞 K}
    (hr : Prime r) (hP : (Ideal.span {r}).IsPrime) : spanFactors r = {Ideal.span {r}} := by
  have hrP : Prime (Ideal.span {r}) :=
    Ideal.prime_of_isPrime (Ideal.span_singleton_eq_bot.not.mpr hr.ne_zero) hP
  have hnorm : normalize (Ideal.span {r}) = Ideal.span {r} := by
    obtain ⟨u, hu⟩ := normalize_associated (Ideal.span {r})
    rwa [Ideal.isUnit_iff.mp u.isUnit, Ideal.mul_top] at hu
  rw [spanFactors, UniqueFactorizationMonoid.normalizedFactors_irreducible hrP.irreducible, hnorm]

private lemma spanFactors_mul {K : Type*} [Field K] [NumberField K] {a b : 𝓞 K}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) : spanFactors (a * b) = spanFactors a + spanFactors b := by
  rw [spanFactors, spanFactors, spanFactors, ← Ideal.span_singleton_mul_span_singleton,
    UniqueFactorizationMonoid.normalizedFactors_mul
      (Ideal.span_singleton_eq_bot.not.mpr ha0) (Ideal.span_singleton_eq_bot.not.mpr hb0)]

private lemma sum_map_spanFactors_eq {K : Type*} [Field K] [NumberField K]
    (O : NumberFieldOrder K) (f : Multiset (Ideal (𝓞 K)) → ℕ)
    (hf_zero : f 0 = 0) (hf_add : ∀ s t, f (s + t) = f s + f t)
    {x : O.toRingOfIntegers} {L : Multiset O.toRingOfIntegers}
    (hL : IsIrreducibleFactorization x L) :
    (L.map fun a : O.toRingOfIntegers ↦ f (spanFactors (a : 𝓞 K))).sum =
      f (spanFactors (x : 𝓞 K)) := by
  have haux : ∀ s : Multiset O.toRingOfIntegers, (∀ a ∈ s, Irreducible a) →
      (s.map fun a : O.toRingOfIntegers ↦ f (spanFactors (a : 𝓞 K))).sum =
        f (spanFactors (s.prod : 𝓞 K)) := fun s ↦ by
    induction s using Multiset.induction_on with
    | empty =>
      intro _; rw [Multiset.map_zero, Multiset.sum_zero, Multiset.prod_zero, OneMemClass.coe_one,
        spanFactors, Ideal.span_singleton_one, ← Ideal.one_eq_top,
        UniqueFactorizationMonoid.normalizedFactors_one, hf_zero]
    | cons a s ih =>
      intro hs
      have ha := hs a (Multiset.mem_cons_self a s)
      have hs0 : s.prod ≠ 0 :=
        Multiset.prod_ne_zero fun h0 ↦ (hs 0 (Multiset.mem_cons_of_mem h0)).ne_zero rfl
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons, Subalgebra.coe_mul,
        spanFactors_mul (Subtype.coe_ne_coe.mpr ha.ne_zero) (Subtype.coe_ne_coe.mpr hs0),
        hf_add, ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)]
  rw [haux L hL.1]
  exact congrArg f <| by
    simp only [spanFactors]
    rw [Ideal.span_singleton_eq_span_singleton.mpr
      (show Associated (L.prod : 𝓞 K) (x : 𝓞 K) from hL.2.map O.toRingOfIntegers.val)]

private lemma not_sq_dvd_of_irreducible_quadraticSuborder {d : ℤ} [Fact (¬ IsSquare d)]
    {p : ℕ} (hp : p.Prime) [NeZero p]
    {γ : (quadraticSuborder d p).toRingOfIntegers} (hγ : Irreducible γ) :
    ¬ ((p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) ^ 2 ∣
      (γ : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))) := by
  let K := QuadraticAlgebra ℚ (d : ℚ) 0; let O := quadraticSuborder d p
  rintro ⟨y, hy⟩
  have hp_nu : ¬ IsUnit (p : 𝓞 K) := fun hu ↦
    hp.not_dvd_one (RingOfIntegers.natCast_dvd_natCast.mp hu.dvd)
  have hfac : γ = ⟨(p : 𝓞 K), O.toRingOfIntegers.natCast_mem p⟩ *
      ⟨(p : 𝓞 K) * y, mem_toRingOfIntegers_intAddMulOrder.mpr ⟨0, y, by simp⟩⟩ :=
    Subtype.ext (by change (γ : 𝓞 K) = (p : 𝓞 K) * ((p : 𝓞 K) * y); rw [hy, sq, mul_assoc])
  exact (hγ.isUnit_or_isUnit hfac).elim (mt (order_isUnit_coe_iff O _).mpr hp_nu)
    (mt (order_isUnit_coe_iff O _).mpr fun hu ↦ hp_nu (isUnit_of_dvd_unit (dvd_mul_right _ _) hu))

private lemma card_spanFactors_eq_count_add_filter {K : Type*} [Field K] [NumberField K]
    (P₀ : Ideal (𝓞 K)) (x : 𝓞 K) :
    (spanFactors x).card =
      (spanFactors x).count P₀ + ((spanFactors x).filter (· ≠ P₀)).card := by
  classical
  have h := congrArg Multiset.card (Multiset.filter_add_not (fun y ↦ P₀ = y) (spanFactors x))
  have hne : (Multiset.filter (fun y ↦ ¬ P₀ = y) (spanFactors x)).card =
      ((spanFactors x).filter (· ≠ P₀)).card :=
    congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm.not)
  rw [Multiset.card_add, ← Multiset.count_eq_card_filter_eq, hne] at h
  exact h.symm

private lemma count_spanFactors_le_one_of_irreducible {d : ℤ} (hsf : Squarefree d) (hd : d < -3)
    [Fact (¬ IsSquare d)] (hCl : NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1)
    {p : ℕ} (hp : p.Prime) [NeZero p] (hkr : TauCeti.kroneckerSym d p = -1)
    {γ : (quadraticSuborder d p).toRingOfIntegers} (hγ : Irreducible γ) :
    let K := QuadraticAlgebra ℚ (d : ℚ) 0
    (spanFactors (γ : 𝓞 K)).count (Ideal.span {(p : 𝓞 K)}) ≤ 1 ∧
      (((p : 𝓞 K) ∣ (γ : 𝓞 K)) → (spanFactors (γ : 𝓞 K)).count (Ideal.span {(p : 𝓞 K)}) = 1) ∧
      ((¬ ((p : 𝓞 K) ∣ (γ : 𝓞 K))) →
        (spanFactors (γ : 𝓞 K)).count (Ideal.span {(p : 𝓞 K)}) = 0) := by
  dsimp only
  let K := QuadraticAlgebra ℚ (d : ℚ) 0; let P₀ : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K)}
  have hp_prime : Prime (p : 𝓞 K) := prime_natCast_of_kroneckerSym_eq_neg_one hsf hd hCl hp hkr
  have hP₀ : P₀.IsPrime :=
    (isPrime_span_natCast_iff_kroneckerSym_eq_neg_one hsf hd hCl hp).mpr hkr
  have hγ0 : (γ : 𝓞 K) ≠ 0 := Subtype.coe_ne_coe.mpr hγ.ne_zero
  have hcount_le : (spanFactors (γ : 𝓞 K)).count P₀ ≤ 1 := by
    by_contra! hgt
    have hsub : ({P₀, P₀} : Multiset (Ideal (𝓞 K))) ≤ spanFactors (γ : 𝓞 K) := by
      rw [Multiset.le_iff_count]; intro Q; by_cases hQ : Q = P₀
      · subst hQ; simpa using Nat.succ_le_of_lt hgt
      · simp [hQ]
    have hdvd_I : P₀ * P₀ ∣ Ideal.span {(γ : 𝓞 K)} := by
      have h := Multiset.prod_dvd_prod_of_le hsub
      rwa [Multiset.prod_pair, prod_spanFactors_eq hγ0] at h
    rw [Ideal.span_singleton_mul_span_singleton, ← sq, Ideal.dvd_iff_le,
      Ideal.span_singleton_le_span_singleton] at hdvd_I
    exact not_sq_dvd_of_irreducible_quadraticSuborder hp hγ hdvd_I
  refine ⟨hcount_le, fun ⟨y, hy⟩ ↦ ?_, fun hndvd ↦ ?_⟩
  · have hy0 : y ≠ 0 := right_ne_zero_of_mul (hy ▸ hγ0)
    have hsf_eq : spanFactors (γ : 𝓞 K) = P₀ ::ₘ spanFactors y := by
      rw [hy, spanFactors_mul hp_prime.ne_zero hy0, normalizedFactors_span_prime hp_prime hP₀,
        Multiset.singleton_add]
    exact le_antisymm hcount_le
      (by rw [hsf_eq, Multiset.count_cons_self]; exact Nat.le_add_left 1 _)
  · rw [Multiset.count_eq_zero]; intro hmem
    have hdvd_I : P₀ ∣ Ideal.span {(γ : 𝓞 K)} :=
      UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors
        (show P₀ ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(γ : 𝓞 K)})
          from hmem)
    exact hndvd (Ideal.span_singleton_le_span_singleton.mp (Ideal.le_of_dvd hdvd_I))

private lemma card_spanFactors_le_add_one_of_dvd {d : ℤ} (hsf : Squarefree d) (hd : d < -3)
    [Fact (¬ IsSquare d)] (hCl : NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1)
    {p : ℕ} (hp : p.Prime) [NeZero p] (hkr : TauCeti.kroneckerSym d p = -1)
    {γ : (quadraticSuborder d p).toRingOfIntegers} (hγ : Irreducible γ)
    (hdvd : (p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) ∣
      (γ : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))) :
    (spanFactors (γ : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))).card ≤ p + 1 := by
  let K := QuadraticAlgebra ℚ (d : ℚ) 0; let O := quadraticSuborder d p
  have _ : UniqueFactorizationMonoid (𝓞 K) :=
    uniqueFactorizationMonoid_iff_classNumber_eq_one.mpr hCl
  have _ : IsPrincipalIdealRing (𝓞 K) :=
    IsDedekindDomain.uniqueFactorizationMonoid_iff_isPrincipalIdealRing.mp inferInstance
  have hp_prime : Prime (p : 𝓞 K) := prime_natCast_of_kroneckerSym_eq_neg_one hsf hd hCl hp hkr
  have hP₀ : (Ideal.span {(p : 𝓞 K)}).IsPrime :=
    (isPrime_span_natCast_iff_kroneckerSym_eq_neg_one hsf hd hCl hp).mpr hkr
  have hp_mem : (p : 𝓞 K) ∈ O.conductor := by
    rw [conductor_intAddMulOrder (_root_.QuadraticAlgebra.finrank_eq_two _ _) p]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨y, hy⟩ := hdvd
  have hy0 : y ≠ 0 := right_ne_zero_of_mul (hy ▸ Subtype.coe_ne_coe.mpr hγ.ne_zero)
  set F := spanFactors y; let L := F.toList
  have hgen : ∀ i : Fin L.length, ∃ βi : 𝓞 K, L.get i = Ideal.span {βi} ∧ Irreducible βi :=
    fun i ↦ by
      have hm : L.get i ∈ F := Multiset.mem_toList.mp (List.get_mem L i)
      obtain ⟨βi, hβi⟩ := (IsPrincipalIdealRing.principal (L.get i)).principal
      change L.get i = Ideal.span {βi} at hβi
      have h0 : βi ≠ 0 := fun h ↦ UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hm
        (by rw [hβi, h, Ideal.span_singleton_zero]; rfl)
      exact ⟨βi, hβi, ((Ideal.span_singleton_prime h0).mp (hβi ▸ Ideal.isPrime_of_prime
        (UniqueFactorizationMonoid.prime_of_normalized_factor _ hm))).irreducible⟩
  choose β hβ_eq hβ_irr using hgen
  have hprod_span : Ideal.span {∏ i : Fin L.length, β i} = Ideal.span {y} := by
    have h3 : ∀ s : Finset (Fin L.length),
        (∏ i ∈ s, Ideal.span {β i}) = Ideal.span {∏ i ∈ s, β i} := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, ih,
          Ideal.span_singleton_mul_span_singleton]
    have hF_list : (Finset.univ : Finset (Fin L.length)).val.map L.get = F := by
      change (↑(List.finRange L.length) : Multiset _).map L.get = F
      rw [Multiset.map_coe, List.map_get_finRange, Multiset.coe_toList]
    rw [← h3 Finset.univ, Finset.prod_congr rfl fun i _ ↦ (hβ_eq i).symm]
    change (Finset.univ.val.map L.get).prod = Ideal.span {y}
    rw [hF_list, prod_spanFactors_eq hy0]
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hprod_span
  let r' : 𝓞 K := (u : 𝓞 K) * (p : 𝓞 K)
  have hr'_mem : r' ∈ O.conductor := O.conductor.mul_mem_left (u : 𝓞 K) hp_mem
  have hr'_irr : Irreducible r' := by
    rw [show r' = (p : 𝓞 K) * (u : 𝓞 K) from mul_comm _ _]
    exact (associated_mul_unit_left (p : 𝓞 K) (u : 𝓞 K) u.isUnit).symm.irreducible
      hp_prime.irreducible
  have hγ_eq : (⟨r' * ∏ i, β i, conductor_mul_mem_toRingOfIntegers hr'_mem _⟩ :
      O.toRingOfIntegers) = γ := Subtype.ext <| by
    change (u : 𝓞 K) * (p : 𝓞 K) * ∏ i, β i = (γ : 𝓞 K)
    calc (u : 𝓞 K) * (p : 𝓞 K) * ∏ i, β i = (p : 𝓞 K) * ((∏ i, β i) * (u : 𝓞 K)) := by ring
      _ = (γ : 𝓞 K) := by rw [hu, ← hy]
  have hnot_s : ¬ HasSubsetSubprod (O.toRingOfIntegers : Set (𝓞 K)) β :=
    (irreducible_mul_prod_iff_not_hasSubsetSubprod hCl O
      (orderUnitRange_quadraticSuborder_eq_top hsf hd p) (isIrreducibleProd_iff.mpr hβ_irr)
      hr'_mem hr'_irr).mp (hγ_eq ▸ hγ)
  have hlt_D : (L.length : ℕ∞) < orderClosureDavenportConstant O := by
    rw [orderClosureDavenportConstant_def, natCast_lt_generalizedDavenportConstant_iff]
    exact ⟨β, isIrreducibleProd_iff.mpr hβ_irr, hnot_s⟩
  rw [orderClosureDavenportConstant_quadraticSuborder_eq_add_one hsf hd hCl hp hkr] at hlt_D
  have hlen_le : L.length ≤ p := by
    have hlt_nat : L.length < p + 1 := by exact_mod_cast (by simpa using hlt_D :
      (L.length : ℕ∞) < ((p + 1 : ℕ) : ℕ∞))
    omega
  rw [hy, spanFactors_mul hp_prime.ne_zero hy0, normalizedFactors_span_prime hp_prime hP₀,
    Multiset.card_add, Multiset.card_singleton,
    show F.card = L.length from (Multiset.length_toList F).symm]; omega

private lemma card_spanFactors_le_add_one_of_not_dvd {d : ℤ} (hsf : Squarefree d) (hd : d < -3)
    [Fact (¬ IsSquare d)] (hCl : NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1)
    {p : ℕ} (hp : p.Prime) [NeZero p] (hkr : TauCeti.kroneckerSym d p = -1)
    {γ : (quadraticSuborder d p).toRingOfIntegers} (hγ : Irreducible γ)
    (hndvd : ¬ ((p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) ∣
      (γ : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)))) :
    (spanFactors (γ : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))).card ≤ p + 1 := by
  have h1 := card_normalizedFactors_span_le_davenportConst_pic (quadraticSuborder d p) hγ
    (ideal_span_sup_conductor_eq_top_of_not_dvd hsf hd hCl hp hkr γ hndvd)
  have h2 : davenportConst (Additive (Pic (quadraticSuborder d p))) ≤
      Nat.card (Pic (quadraticSuborder d p)) := by
    rw [← Nat.card_congr Additive.toMul]
    exact davenportConst_le_card (Additive (Pic (quadraticSuborder d p)))
  have h3 := card_pic_quadraticSuborder_eq_add_one_of_kroneckerSym_eq_neg_one hsf hd hCl hp hkr
  dsimp only [spanFactors]; omega

private lemma two_le_card_spanFactors_of_not_dvd {d : ℤ} (hsf : Squarefree d) (hd : d < -3)
    [Fact (¬ IsSquare d)] (hCl : NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1)
    {p : ℕ} (hp : p.Prime) [NeZero p] (hkr : TauCeti.kroneckerSym d p = -1)
    {α γ : (quadraticSuborder d p).toRingOfIntegers}
    (hno : ∀ π : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0),
      Prime π → IsCoprime π (p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) →
      π ∣ (α : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) →
      π ∉ (quadraticSuborder d p).toRingOfIntegers)
    (hγ : Irreducible γ) (hdvd_α : γ ∣ α)
    (hndvd : ¬ ((p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) ∣
      (γ : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)))) :
    2 ≤ (spanFactors (γ : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))).card := by
  let K := QuadraticAlgebra ℚ (d : ℚ) 0; let O := quadraticSuborder d p
  have hIu : ¬ IsUnit (Ideal.span {(γ : 𝓞 K)}) := fun hu ↦ hγ.not_isUnit
    ((order_isUnit_coe_iff O γ).mp (Ideal.span_singleton_eq_top.mp (Ideal.isUnit_iff.mp hu)))
  obtain ⟨P, hP⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors
    (span_singleton_ne_bot_el O hγ.ne_zero) hIu
  have hpos : 0 < (spanFactors (γ : 𝓞 K)).card := Multiset.card_pos_iff_exists_mem.mpr ⟨P, hP⟩
  by_contra! hlt
  obtain ⟨Q, hQ⟩ := Multiset.card_eq_one.mp (by omega : (spanFactors (γ : 𝓞 K)).card = 1)
  have hQ_prime : Q.IsPrime := Ideal.isPrime_of_prime
    (UniqueFactorizationMonoid.prime_of_normalized_factor Q (hQ ▸ Multiset.mem_singleton_self Q))
  have hspan_Q : Ideal.span {(γ : 𝓞 K)} = Q := by
    have hprod := prod_spanFactors_eq (Subtype.coe_ne_coe.mpr hγ.ne_zero)
    rw [hQ, Multiset.prod_singleton] at hprod; exact hprod.symm
  have hγ_prime : Prime (γ : 𝓞 K) :=
    (Ideal.span_singleton_prime (Subtype.coe_ne_coe.mpr hγ.ne_zero)).mp (hspan_Q ▸ hQ_prime)
  have hcop_top := ideal_span_sup_conductor_eq_top_of_not_dvd hsf hd hCl hp hkr γ hndvd
  rw [conductor_intAddMulOrder (_root_.QuadraticAlgebra.finrank_eq_two _ _) p,
    Ideal.eq_top_iff_one, Submodule.mem_sup] at hcop_top
  obtain ⟨x, hx, y, hy, hxy⟩ := hcop_top
  obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp hx
  obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton.mp hy
  exact hno (γ : 𝓞 K) hγ_prime ⟨u, v, by simpa [mul_comm] using hxy⟩
    (map_dvd O.toRingOfIntegers.val hdvd_α) γ.2

/-- **Upper bound for elements in `p 𝓞 K` without order-memorable coprime primes**: if no prime
`π ∈ 𝓞 K` coprime to `p` dividing `α` lies in `ℤ[pω]`, then `elementElasticity α ≤ 1 + p / 2`. -/
theorem elementElasticity_le_one_add_div_two_of_forall_prime_notMem {d : ℤ} (hsf : Squarefree d)
    (hd : d < -3) [Fact (¬ IsSquare d)]
    (hCl : NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1)
    {p : ℕ} (hp : p.Prime) [NeZero p] (hkr : TauCeti.kroneckerSym d p = -1)
    {α : (quadraticSuborder d p).toRingOfIntegers}
    (hno : ∀ π : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0),
      Prime π → IsCoprime π (p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) →
      π ∣ (α : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) →
      π ∉ (quadraticSuborder d p).toRingOfIntegers) :
    elementElasticity α ≤ 1 + (p : ℝ≥0∞) / 2 := by
  classical
  let K := QuadraticAlgebra ℚ (d : ℚ) 0; let O := quadraticSuborder d p
  let P₀ : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K)}
  let kFn : Multiset (Ideal (𝓞 K)) → ℕ := fun s ↦ s.count P₀
  let mFn : Multiset (Ideal (𝓞 K)) → ℕ := fun s ↦ (s.filter (· ≠ P₀)).card
  let wFn : Multiset (Ideal (𝓞 K)) → ℕ := fun s ↦ 2 * kFn s + mFn s
  let k : ℕ := kFn (spanFactors (α : 𝓞 K)); let m : ℕ := mFn (spanFactors (α : 𝓞 K))
  have hwFn_add : ∀ s t, wFn (s + t) = wFn s + wFn t := fun s t ↦ by
    dsimp [wFn, kFn, mFn]; rw [Multiset.count_add, Multiset.filter_add, Multiset.card_add]; ring
  rw [elementElasticity_le_iff]; rintro n ⟨L₁, h₁, rfl⟩ l ⟨L₂, h₂, rfl⟩
  have h1_sum_w : (L₁.map fun γ : O.toRingOfIntegers ↦ wFn (spanFactors (γ : 𝓞 K))).sum =
      2 * k + m :=
    sum_map_spanFactors_eq O wFn (by simp [wFn, kFn, mFn]) hwFn_add h₁
  have hL₁_bound : 2 * L₁.card ≤ 2 * k + m := by
    rw [← h1_sum_w, mul_comm]
    simpa [smul_eq_mul] using Multiset.card_nsmul_le_sum
      (s := L₁.map fun γ : O.toRingOfIntegers ↦ wFn (spanFactors (γ : 𝓞 K))) (a := 2)
      fun c hc ↦ by
        rcases Multiset.mem_map.mp hc with ⟨γ, hγ, rfl⟩
        have hcnt := count_spanFactors_le_one_of_irreducible hsf hd hCl hp hkr (h₁.1 γ hγ)
        dsimp only [wFn, kFn, mFn, P₀]
        by_cases hdvd : (p : 𝓞 K) ∣ (γ : 𝓞 K)
        · rw [hcnt.2.1 hdvd]; omega
        · have h0 := hcnt.2.2 hdvd
          have hsplit := card_spanFactors_eq_count_add_filter (Ideal.span {(p : 𝓞 K)}) (γ : 𝓞 K)
          have htwo := two_le_card_spanFactors_of_not_dvd hsf hd hCl hp hkr hno (h₁.1 γ hγ)
            (h₁.2.dvd_iff_dvd_right.mp (Multiset.dvd_prod hγ)) hdvd
          omega
  have h2_sum_k : (L₂.map fun δ : O.toRingOfIntegers ↦ kFn (spanFactors (δ : 𝓞 K))).sum = k :=
    sum_map_spanFactors_eq O kFn (by simp [kFn]) (fun s t ↦ Multiset.count_add P₀ s t) h₂
  have hk_le_L₂ : k ≤ L₂.card := by
    rw [← h2_sum_k]
    simpa [smul_eq_mul, one_mul] using Multiset.sum_le_card_nsmul
      (L₂.map fun δ : O.toRingOfIntegers ↦ kFn (spanFactors (δ : 𝓞 K))) 1 fun c hc ↦ by
        rcases Multiset.mem_map.mp hc with ⟨δ, hδ, rfl⟩
        exact (count_spanFactors_le_one_of_irreducible hsf hd hCl hp hkr (h₂.1 δ hδ)).1
  have hmk_le_L₂ : m + k ≤ (p + 1) * L₂.card := by
    have h2_card := sum_map_spanFactors_eq O Multiset.card Multiset.card_zero Multiset.card_add h₂
    rw [card_spanFactors_eq_count_add_filter P₀ (α : 𝓞 K)] at h2_card
    rw [add_comm m k, ← h2_card, mul_comm (p + 1)]
    simpa [smul_eq_mul] using Multiset.sum_le_card_nsmul
      (L₂.map fun δ : O.toRingOfIntegers ↦ (spanFactors (δ : 𝓞 K)).card) (p + 1) fun c hc ↦ by
        rcases Multiset.mem_map.mp hc with ⟨δ, hδ, rfl⟩
        by_cases hdvd : (p : 𝓞 K) ∣ (δ : 𝓞 K)
        · exact card_spanFactors_le_add_one_of_dvd hsf hd hCl hp hkr (h₂.1 δ hδ) hdvd
        · exact card_spanFactors_le_add_one_of_not_dvd hsf hd hCl hp hkr (h₂.1 δ hδ) hdvd
  have hnat_ineq : 2 * L₁.card ≤ (2 + p) * L₂.card := by
    rcases le_total m (k * p) with hmkp | hkpm
    · exact hL₁_bound.trans ((by nlinarith : 2 * k + m ≤ (2 + p) * k).trans
        (Nat.mul_le_mul_left (2 + p) hk_le_L₂))
    · have h1 : (p + 1) * (2 * k + m) ≤ (2 + p) * (m + k) := by nlinarith
      have h2 : (2 + p) * (m + k) ≤ (p + 1) * ((2 + p) * L₂.card) := by
        calc (2 + p) * (m + k) ≤ (2 + p) * ((p + 1) * L₂.card) := Nat.mul_le_mul_left _ hmk_le_L₂
          _ = (p + 1) * ((2 + p) * L₂.card) := by ring
      exact hL₁_bound.trans (Nat.le_of_mul_le_mul_left (h1.trans h2) (Nat.succ_pos p))
  by_cases hL₂0 : L₂.card = 0
  · rw [hL₂0, mul_zero] at hnat_ineq; have : L₁.card = 0 := by omega
    simp [this, hL₂0]
  · have hcast : (L₁.card : ℝ≥0∞) / (L₂.card : ℝ≥0∞) ≤ ((2 + p : ℕ) : ℝ≥0∞) / 2 := by
      rw [ENNReal.div_le_iff_le_mul (Or.inl (Nat.cast_ne_zero.mpr hL₂0))
        (Or.inl (ENNReal.natCast_ne_top L₂.card)), div_eq_mul_inv, mul_right_comm,
        ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero)
        (Or.inl ENNReal.ofNat_ne_top), mul_comm]
      exact_mod_cast hnat_ineq
    refine hcast.trans_eq ?_
    rw [Nat.cast_add, Nat.cast_two, ENNReal.add_div,
      ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top]

/-- **General element elasticity upper bound**: every nonzero element `α` of
`(quadraticSuborder d p).toRingOfIntegers` satisfies `elementElasticity α ≤ 1 + p / 2`. -/
theorem elementElasticity_le_one_add_div_two {d : ℤ} (hsf : Squarefree d) (hd : d < -3)
    [Fact (¬ IsSquare d)] (hCl : NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1)
    {p : ℕ} (hp : p.Prime) [NeZero p] (hkr : TauCeti.kroneckerSym d p = -1)
    (α : (quadraticSuborder d p).toRingOfIntegers) (hα0 : α ≠ 0) :
    elementElasticity α ≤ 1 + (p : ℝ≥0∞) / 2 := by
  suffices h : ∀ n : ℕ, ∀ α : (quadraticSuborder d p).toRingOfIntegers, α ≠ 0 →
      (spanFactors (α : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))).card = n →
      elementElasticity α ≤ 1 + (p : ℝ≥0∞) / 2 from h _ α hα0 rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α hα0 hn
    let K := QuadraticAlgebra ℚ (d : ℚ) 0
    by_cases hpα : (p : 𝓞 K) ∣ (α : 𝓞 K)
    · by_cases hex : ∃ π : 𝓞 K, Prime π ∧ IsCoprime π (p : 𝓞 K) ∧
          π ∣ (α : 𝓞 K) ∧ π ∈ (quadraticSuborder d p).toRingOfIntegers
      · obtain ⟨π, hπ_prime, hcop, hdvd, hπO⟩ := hex
        obtain ⟨δ, hδ0, -, -, helas, hcard_lt⟩ :=
          exists_factor_strip_of_prime_mem_quadraticSuborder hCl hp α hα0 hpα
            hπ_prime.irreducible hπO hcop hdvd
        exact helas.trans (ih _ (hn ▸ hcard_lt) δ hδ0 rfl)
      · push Not at hex
        exact elementElasticity_le_one_add_div_two_of_forall_prime_notMem hsf hd hCl hp hkr hex
    · exact (elementElasticity_le_add_one_div_two_of_not_dvd hsf hd hCl hp hkr hα0 hpα).trans
        (add_one_div_two_lt_one_add_div_two p).le

/-- Upper bound for Theorem 3.6: `monoidElasticity (quadraticSuborder d p).toRingOfIntegers ≤
1 + p / 2`. -/
theorem monoidElasticity_quadraticSuborder_le {d : ℤ} (hsf : Squarefree d) (hd : d < -3)
    [Fact (¬ IsSquare d)] (hCl : NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1)
    {p : ℕ} (hp : p.Prime) [NeZero p] (hkr : TauCeti.kroneckerSym d p = -1) :
    monoidElasticity (quadraticSuborder d p).toRingOfIntegers ≤ 1 + (p : ℝ≥0∞) / 2 :=
  monoidElasticity_le_iff.mpr fun α hα0 _ ↦
    elementElasticity_le_one_add_div_two hsf hd hCl hp hkr α hα0

end UpperBound

/-! ### 4. Conjugate construction, Theorem 3.6, and accepted elasticity -/

section Theorem36

private lemma mul_algEquiv_ringOfIntegers {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) {σ : K ≃ₐ[ℚ] K} (hσ : σ ≠ 1) (x : 𝓞 K) :
    x * RingOfIntegers.mapAlgEquiv σ x = (Algebra.norm ℤ x : 𝓞 K) :=
  RingOfIntegers.coe_injective <| by
    have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
    rw [map_mul, map_intCast,
      show ((Algebra.norm ℤ x : ℤ) : K) = algebraMap ℚ K (Algebra.norm ℤ x : ℚ) by simp,
      Algebra.coe_norm_int]
    exact (Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul ℚ K hσ (x : K)).symm

private lemma irreducible_mul_conj_of_notMem {d : ℤ} (hsf : Squarefree d) (hd : d < -3)
    [Fact (¬ IsSquare d)] (hCl : NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1)
    {p : ℕ} [NeZero p]
    (σ : QuadraticAlgebra ℚ (d : ℚ) 0 ≃ₐ[ℚ] QuadraticAlgebra ℚ (d : ℚ) 0) (hσ : σ ≠ 1)
    {γ : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)} (hγ : Irreducible γ)
    (hγO : γ ∉ (quadraticSuborder d p).toRingOfIntegers) :
    let K := QuadraticAlgebra ℚ (d : ℚ) 0
    let γbar : 𝓞 K := RingOfIntegers.mapAlgEquiv σ γ
    (γ * γbar ∈ (quadraticSuborder d p).toRingOfIntegers) ∧
      Irreducible (⟨γ * γbar, by
        have hK : Module.finrank ℚ K = 2 := _root_.QuadraticAlgebra.finrank_eq_two _ _
        rw [mul_algEquiv_ringOfIntegers hK hσ γ]
        exact (quadraticSuborder d p).toRingOfIntegers.intCast_mem _⟩ :
        (quadraticSuborder d p).toRingOfIntegers) := by
  let K := QuadraticAlgebra ℚ (d : ℚ) 0; let O := quadraticSuborder d p
  have hK : Module.finrank ℚ K = 2 := _root_.QuadraticAlgebra.finrank_eq_two _ _
  let γbar : 𝓞 K := RingOfIntegers.mapAlgEquiv σ γ
  have hmem : γ * γbar ∈ O.toRingOfIntegers := by
    rw [mul_algEquiv_ringOfIntegers hK hσ γ]; exact O.toRingOfIntegers.intCast_mem _
  refine ⟨hmem, ?_⟩
  let z : O.toRingOfIntegers := ⟨γ * γbar, hmem⟩
  have hU : O.orderUnitRange = ⊤ := orderUnitRange_quadraticSuborder_eq_top hsf hd p
  have _ : UniqueFactorizationMonoid (𝓞 K) :=
    uniqueFactorizationMonoid_iff_classNumber_eq_one.mpr hCl
  have hγ_prime : Prime γ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hγ
  have hγbar_irr : Irreducible γbar :=
    (MulEquiv.irreducible_iff (RingOfIntegers.mapAlgEquiv σ).toMulEquiv).mpr hγ
  refine ⟨fun hu ↦ hγ.not_isUnit (isUnit_of_dvd_unit (dvd_mul_right γ γbar)
    ((order_isUnit_coe_iff O z).mpr hu)), fun a b hab ↦ ?_⟩
  by_contra! hnonunits
  have ha_nu : ¬ IsUnit (a : 𝓞 K) := mt (order_isUnit_coe_iff O a).mp hnonunits.1
  have hb_nu : ¬ IsUnit (b : 𝓞 K) := mt (order_isUnit_coe_iff O b).mp hnonunits.2
  have hprod : (a : 𝓞 K) * (b : 𝓞 K) = γ * γbar := congrArg Subtype.val hab.symm
  have hstep : ∀ {x y : O.toRingOfIntegers}, ¬ IsUnit (y : 𝓞 K) →
      (x : 𝓞 K) * (y : 𝓞 K) = γ * γbar → γ ∣ (x : 𝓞 K) → False := by
    intro x y hy_nu hxy ⟨c, hc⟩
    have hcy : c * (y : 𝓞 K) = γbar :=
      mul_left_cancel₀ hγ.ne_zero (by rw [← mul_assoc, ← hc, hxy])
    obtain ⟨u, rfl⟩ := (hγbar_irr.isUnit_or_isUnit hcy.symm).resolve_right hy_nu
    have hu_inv : (↑u⁻¹ : 𝓞 K) ∈ O.toRingOfIntegers :=
      (mem_orderUnitRange_iff O).mp (hU ▸ Subgroup.mem_top u) |>.2
    have hγ_eq : γ = (↑u⁻¹ : 𝓞 K) * (x : 𝓞 K) := by
      rw [hc, mul_comm γ (u : 𝓞 K), ← mul_assoc, Units.inv_mul, one_mul]
    exact hγO (hγ_eq ▸ O.toRingOfIntegers.mul_mem hu_inv x.2)
  rcases hγ_prime.dvd_or_dvd ⟨γbar, hprod⟩ with hga | hgb
  · exact hstep hb_nu hprod hga
  · exact hstep ha_nu (by rw [mul_comm, hprod]) hgb

private lemma sum_mem_factorizationLengths_prod_el {M : Type*} [CommMonoid M] {ι : Type*}
    (s : Finset ι) {f : ι → M} {m : ι → ℕ} (hm : ∀ i ∈ s, m i ∈ factorizationLengths (f i)) :
    (∑ i ∈ s, m i) ∈ factorizationLengths (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact add_mem_factorizationLengths_mul (hm a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hm i (Finset.mem_insert_of_mem hi))

private lemma conjugate_elasticity_witness {d : ℤ} (hsf : Squarefree d) (hd : d < -3)
    [Fact (¬ IsSquare d)] (hCl : NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1)
    {p : ℕ} (hp : p.Prime) [NeZero p] (hkr : TauCeti.kroneckerSym d p = -1)
    (σ : QuadraticAlgebra ℚ (d : ℚ) 0 ≃ₐ[ℚ] QuadraticAlgebra ℚ (d : ℚ) 0) (hσ : σ ≠ 1)
    {γ : Fin p → 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)} (hγ : IsIrreducibleProd γ)
    (hno : ¬ HasSubsetSubprod ((quadraticSuborder d p).toRingOfIntegers :
      Set (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))) γ) :
    let K := QuadraticAlgebra ℚ (d : ℚ) 0
    let O := quadraticSuborder d p
    let γbar : Fin p → 𝓞 K := fun i ↦ RingOfIntegers.mapAlgEquiv σ (γ i)
    have hmem1 : (p : 𝓞 K) * ∏ i, γ i ∈ O.toRingOfIntegers :=
      mem_toRingOfIntegers_intAddMulOrder.mpr ⟨0, ∏ i, γ i, by simp⟩
    have hmem2 : (p : 𝓞 K) * ∏ i, γbar i ∈ O.toRingOfIntegers :=
      mem_toRingOfIntegers_intAddMulOrder.mpr ⟨0, ∏ i, γbar i, by simp⟩
    let δ : O.toRingOfIntegers :=
      ⟨(p : 𝓞 K) * ∏ i, γ i, hmem1⟩ * ⟨(p : 𝓞 K) * ∏ i, γbar i, hmem2⟩
    δ ≠ 0 ∧ ¬ IsUnit δ ∧ 2 ∈ factorizationLengths δ ∧ 2 + p ∈ factorizationLengths δ ∧
      1 + (p : ℝ≥0∞) / 2 ≤ elementElasticity δ := by
  dsimp only
  let K := QuadraticAlgebra ℚ (d : ℚ) 0; let O := quadraticSuborder d p
  have hK : Module.finrank ℚ K = 2 := _root_.QuadraticAlgebra.finrank_eq_two _ _
  let γbar : Fin p → 𝓞 K := fun i ↦ RingOfIntegers.mapAlgEquiv σ (γ i)
  have hp_prime : Prime (p : 𝓞 K) := prime_natCast_of_kroneckerSym_eq_neg_one hsf hd hCl hp hkr
  have hU : O.orderUnitRange = ⊤ := orderUnitRange_quadraticSuborder_eq_top hsf hd p
  have hp_mem : (p : 𝓞 K) ∈ O.conductor := by
    rw [conductor_intAddMulOrder hK p]; exact Ideal.mem_span_singleton_self _
  have hγbar_irr : IsIrreducibleProd γbar := isIrreducibleProd_iff.mpr fun i ↦
    (MulEquiv.irreducible_iff (RingOfIntegers.mapAlgEquiv σ).toMulEquiv).mpr
      ((isIrreducibleProd_iff.mp hγ) i)
  have hγbar_no : ¬ HasSubsetSubprod (O.toRingOfIntegers : Set (𝓞 K)) γbar := fun hsub ↦ by
    rcases hasSubsetSubprod_iff.mp hsub with ⟨S, hSne, hSmem⟩
    have hmap : RingOfIntegers.mapAlgEquiv σ (∏ i ∈ S, γ i) = ∏ i ∈ S, γbar i :=
      map_prod (RingOfIntegers.mapAlgEquiv σ) γ S
    exact hno (hasSubsetSubprod_iff.mpr ⟨S, hSne,
      ((isGaloisInvariant_intAddMulOrder p).mapAlgEquiv_mem_toRingOfIntegers_iff σ).mp
        (hmap ▸ hSmem)⟩)
  let x₁ : O.toRingOfIntegers :=
    ⟨(p : 𝓞 K) * ∏ i, γ i, conductor_mul_mem_toRingOfIntegers hp_mem _⟩
  let x₂ : O.toRingOfIntegers :=
    ⟨(p : 𝓞 K) * ∏ i, γbar i, conductor_mul_mem_toRingOfIntegers hp_mem _⟩
  have hx₁_irr : Irreducible x₁ :=
    (irreducible_mul_prod_iff_not_hasSubsetSubprod hCl O hU hγ hp_mem
      hp_prime.irreducible).mpr hno
  have hx₂_irr : Irreducible x₂ :=
    (irreducible_mul_prod_iff_not_hasSubsetSubprod hCl O hU hγbar_irr hp_mem
      hp_prime.irreducible).mpr hγbar_no
  let δ : O.toRingOfIntegers := x₁ * x₂
  have h1_mem : ∀ {y : O.toRingOfIntegers}, Irreducible y → 1 ∈ factorizationLengths y :=
    fun hy ↦ hy.factorizationLengths_eq ▸ rfl
  have h2_mem : 2 ∈ factorizationLengths δ := by
    simpa using add_mem_factorizationLengths_mul (h1_mem hx₁_irr) (h1_mem hx₂_irr)
  let pO : O.toRingOfIntegers := ⟨(p : 𝓞 K), O.toRingOfIntegers.natCast_mem p⟩
  have hpO_irr : Irreducible pO := irreducible_coe_mem_order O hp_prime.irreducible _
  have hγ_notMem : ∀ i : Fin p, γ i ∉ O.toRingOfIntegers := fun i hi ↦ hno
    (hasSubsetSubprod_iff.mpr ⟨{i}, Finset.singleton_nonempty i,
      by rw [Finset.prod_singleton]; exact hi⟩)
  have hz_ex : ∀ i : Fin p, ∃ z : O.toRingOfIntegers,
      (z : 𝓞 K) = γ i * γbar i ∧ Irreducible z := fun i ↦ by
    obtain ⟨hmem, hirr⟩ := irreducible_mul_conj_of_notMem hsf hd hCl σ hσ
      ((isIrreducibleProd_iff.mp hγ) i) (hγ_notMem i)
    exact ⟨⟨γ i * γbar i, hmem⟩, rfl, hirr⟩
  choose z hz_coe hz_irr using hz_ex
  have hδ_fac : δ = pO * pO * ∏ i : Fin p, z i := Subtype.ext <| by
    change O.toRingOfIntegers.val (x₁ * x₂) = O.toRingOfIntegers.val (pO * pO * ∏ i, z i)
    rw [map_mul, map_mul, map_mul, map_prod]
    simp_rw [show ∀ i, O.toRingOfIntegers.val (z i) = γ i * γbar i from hz_coe]
    change ((p : 𝓞 K) * ∏ i, γ i) * ((p : 𝓞 K) * ∏ i, γbar i) =
      (p : 𝓞 K) * (p : 𝓞 K) * ∏ i, (γ i * γbar i)
    rw [Finset.prod_mul_distrib]; ring
  have h2p_mem : 2 + p ∈ factorizationLengths δ := by
    rw [hδ_fac]
    refine add_mem_factorizationLengths_mul
      (add_mem_factorizationLengths_mul (h1_mem hpO_irr) (h1_mem hpO_irr)) ?_
    simpa using sum_mem_factorizationLengths_prod_el (Finset.univ : Finset (Fin p))
      (f := z) (m := fun _ ↦ 1) (fun i _ ↦ h1_mem (hz_irr i))
  have helas : 1 + (p : ℝ≥0∞) / 2 ≤ elementElasticity δ := by
    have h2 : ((2 + p : ℕ) : ℝ≥0∞) / (2 : ℕ) = 1 + (p : ℝ≥0∞) / 2 := by
      rw [Nat.cast_add, Nat.cast_two, ENNReal.add_div,
        ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top]
    exact h2 ▸ div_le_elementElasticity h2p_mem h2_mem
  exact ⟨mul_ne_zero hx₁_irr.ne_zero hx₂_irr.ne_zero,
    fun hu ↦ hx₁_irr.not_isUnit (isUnit_of_mul_isUnit_left hu), h2_mem, h2p_mem, helas⟩

private lemma exists_witness_ge_one_add_div_two {d : ℤ} (hsf : Squarefree d) (hd : d < -3)
    [Fact (¬ IsSquare d)] (hCl : NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1)
    {p : ℕ} (hp : p.Prime) [NeZero p] (hkr : TauCeti.kroneckerSym d p = -1) :
    ∃ x : (quadraticSuborder d p).toRingOfIntegers,
      x ≠ 0 ∧ ¬ IsUnit x ∧ 1 + (p : ℝ≥0∞) / 2 ≤ elementElasticity x := by
  have hlt : (p : ℕ∞) < orderClosureDavenportConstant (quadraticSuborder d p) := by
    rw [orderClosureDavenportConstant_quadraticSuborder_eq_add_one hsf hd hCl hp hkr]
    exact_mod_cast (by omega : p < p + 1)
  rw [orderClosureDavenportConstant_def, natCast_lt_generalizedDavenportConstant_iff] at hlt
  obtain ⟨γ, hγ, hno⟩ := hlt
  have : Algebra.IsQuadraticExtension ℚ (QuadraticAlgebra ℚ (d : ℚ) 0) :=
    ⟨_root_.QuadraticAlgebra.finrank_eq_two _ _⟩
  obtain ⟨σ, hσ⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one ℚ
    (QuadraticAlgebra ℚ (d : ℚ) 0)
  obtain ⟨hδ0, hδ_nu, -, -, helas⟩ :=
    conjugate_elasticity_witness hsf hd hCl hp hkr σ hσ hγ hno
  exact ⟨_, hδ0, hδ_nu, helas⟩

/-- **Theorem 3.6**: for squarefree `d < -3` with `h(ℚ(√d)) = 1` and rational prime `p` with
`(d / p) = -1`, `monoidElasticity (quadraticSuborder d p).toRingOfIntegers = 1 + p / 2`. -/
theorem monoidElasticity_quadraticSuborder_eq {d : ℤ} (hsf : Squarefree d) (hd : d < -3)
    [Fact (¬ IsSquare d)] (hCl : NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1)
    {p : ℕ} (hp : p.Prime) [NeZero p] (hkr : TauCeti.kroneckerSym d p = -1) :
    monoidElasticity (quadraticSuborder d p).toRingOfIntegers = 1 + (p : ℝ≥0∞) / 2 := by
  obtain ⟨δ, hδ0, hδ_nu, helas⟩ := exists_witness_ge_one_add_div_two hsf hd hCl hp hkr
  exact le_antisymm (monoidElasticity_quadraticSuborder_le hsf hd hCl hp hkr)
    (helas.trans (elementElasticity_le_monoidElasticity hδ0 hδ_nu))

/-- Subalgebra form of Theorem 3.6:
`monoidElasticity (quadraticSuborder d p).toSubalgebra = 1 + p / 2`. -/
theorem monoidElasticity_toSubalgebra_quadraticSuborder_eq {d : ℤ} (hsf : Squarefree d)
    (hd : d < -3) [Fact (¬ IsSquare d)]
    (hCl : NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1)
    {p : ℕ} (hp : p.Prime) [NeZero p] (hkr : TauCeti.kroneckerSym d p = -1) :
    monoidElasticity (quadraticSuborder d p).toSubalgebra = 1 + (p : ℝ≥0∞) / 2 := by
  rw [← monoidElasticity_toRingOfIntegers_eq]
  exact monoidElasticity_quadraticSuborder_eq hsf hd hCl hp hkr

/-- Relation between Theorem 3.6 and Theorem 3.2 (`main.tex` line 833):
`ρ(ℤ[pω]) = (D̄(ℤ[pω]) + 1) / 2`. -/
theorem monoidElasticity_quadraticSuborder_eq_closureDavenport_add_one_div_two {d : ℤ}
    (hsf : Squarefree d) (hd : d < -3) [Fact (¬ IsSquare d)]
    (hCl : NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1)
    {p : ℕ} (hp : p.Prime) [NeZero p] (hkr : TauCeti.kroneckerSym d p = -1) :
    monoidElasticity (quadraticSuborder d p).toRingOfIntegers =
      (ENat.toENNReal (orderClosureDavenportConstant (quadraticSuborder d p)) + 1) / 2 := by
  rw [monoidElasticity_quadraticSuborder_eq hsf hd hCl hp hkr,
    orderClosureDavenportConstant_quadraticSuborder_eq_add_one hsf hd hCl hp hkr,
    show (p : ℕ∞) + 1 = ((p + 1 : ℕ) : ℕ∞) by norm_cast, ENat.toENNReal_coe,
    Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two, ENNReal.add_div,
    ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top, add_comm]

/-- **Accepted elasticity (`main.tex` line 833)**: `(quadraticSuborder d p).toRingOfIntegers`
attains its elasticity at a nonzero nonunit element. -/
theorem exists_elementElasticity_eq_monoidElasticity_quadraticSuborder {d : ℤ}
    (hsf : Squarefree d) (hd : d < -3) [Fact (¬ IsSquare d)]
    (hCl : NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1)
    {p : ℕ} (hp : p.Prime) [NeZero p] (hkr : TauCeti.kroneckerSym d p = -1) :
    ∃ x : (quadraticSuborder d p).toRingOfIntegers,
      x ≠ 0 ∧ ¬ IsUnit x ∧
        elementElasticity x = monoidElasticity (quadraticSuborder d p).toRingOfIntegers := by
  obtain ⟨x, hx0, hxu, helas⟩ := exists_witness_ge_one_add_div_two hsf hd hCl hp hkr
  exact ⟨x, hx0, hxu, le_antisymm (elementElasticity_le_monoidElasticity hx0 hxu)
    ((monoidElasticity_quadraticSuborder_le hsf hd hCl hp hkr).trans helas)⟩

/-- Accepted elasticity for `(quadraticSuborder d p).toSubalgebra`. -/
theorem exists_elementElasticity_eq_monoidElasticity_toSubalgebra_quadraticSuborder {d : ℤ}
    (hsf : Squarefree d) (hd : d < -3) [Fact (¬ IsSquare d)]
    (hCl : NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1)
    {p : ℕ} (hp : p.Prime) [NeZero p] (hkr : TauCeti.kroneckerSym d p = -1) :
    ∃ x : (quadraticSuborder d p).toSubalgebra,
      x ≠ 0 ∧ ¬ IsUnit x ∧
        elementElasticity x = monoidElasticity (quadraticSuborder d p).toSubalgebra := by
  obtain ⟨x, hx0, hxu, hx_eq⟩ :=
    exists_elementElasticity_eq_monoidElasticity_quadraticSuborder hsf hd hCl hp hkr
  let e := (quadraticSuborder d p).toRingOfIntegersEquiv
  refine ⟨e x, (map_ne_zero_iff e e.injective).mpr hx0,
    mt (MulEquiv.isUnit_map e.toMulEquiv).mp hxu, ?_⟩
  rw [← monoidElasticity_toRingOfIntegers_eq, ← hx_eq]
  exact e.toMulEquiv.elementElasticity_apply x

end Theorem36

/-! ### 5. Examples 3.7 and 2.12 ($d = -7, p = 5$) -/

section Examples37And212

/-- **Example 3.7**: `monoidElasticity (quadraticSuborder (-7) 5).toRingOfIntegers = 7 / 2`. -/
theorem monoidElasticity_quadraticSuborder_neg_seven_five :
    let _ : Fact (¬ IsSquare (-7 : ℤ)) := fact_not_isSquare_neg_seven
    monoidElasticity (quadraticSuborder (-7) 5).toRingOfIntegers = 7 / 2 := by
  dsimp only; let _ : Fact (¬ IsSquare (-7 : ℤ)) := fact_not_isSquare_neg_seven
  rw [monoidElasticity_quadraticSuborder_eq squarefree_neg_seven (by decide)
    classNumber_neg_seven_eq_one (by decide : Nat.Prime 5) kroneckerSym_neg_seven_five,
    ← ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top, ← ENNReal.add_div]
  norm_num

/-- **Example 3.7 (`.toSubalgebra` form)**:
`monoidElasticity (quadraticSuborder (-7) 5).toSubalgebra = 7 / 2`. -/
theorem monoidElasticity_toSubalgebra_quadraticSuborder_neg_seven_five :
    let _ : Fact (¬ IsSquare (-7 : ℤ)) := fact_not_isSquare_neg_seven
    monoidElasticity (quadraticSuborder (-7) 5).toSubalgebra = 7 / 2 := by
  dsimp only; let _ : Fact (¬ IsSquare (-7 : ℤ)) := fact_not_isSquare_neg_seven
  rw [← monoidElasticity_toRingOfIntegers_eq]
  exact monoidElasticity_quadraticSuborder_neg_seven_five

/-- **Example 3.7**: both `2` and `7` belong to `factorizationLengths 800` in
`ℤ[5ω] ⊆ 𝓞 ℚ(√(-7))`, via `(5ω⁵)(5\bar ω⁵) = 5² 2⁵ = 800`. -/
theorem factorizationLengths_eight_hundred_quadraticSuborder_neg_seven_five :
    let _ : Fact (¬ IsSquare (-7 : ℤ)) := fact_not_isSquare_neg_seven
    2 ∈ factorizationLengths (800 : (quadraticSuborder (-7) 5).toRingOfIntegers) ∧
      7 ∈ factorizationLengths (800 : (quadraticSuborder (-7) 5).toRingOfIntegers) := by
  dsimp only; let _ : Fact (¬ IsSquare (-7 : ℤ)) := fact_not_isSquare_neg_seven
  let K := QuadraticAlgebra ℚ ((-7 : ℤ) : ℚ) 0; let O := quadraticSuborder (-7) 5
  have hK : Module.finrank ℚ K = 2 := _root_.QuadraticAlgebra.finrank_eq_two _ _
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  obtain ⟨σ, hσ⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one ℚ K
  let ω := quadraticIntGen (-7) squarefree_neg_seven
  obtain ⟨-, -, h2, h7, -⟩ := conjugate_elasticity_witness squarefree_neg_seven (by decide)
    classNumber_neg_seven_eq_one (by decide : Nat.Prime 5) kroneckerSym_neg_seven_five σ hσ
    (isIrreducibleProd_iff.mpr fun _ ↦ irreducible_quadraticIntGen_neg_seven)
    not_hasSubsetSubprod_quadraticIntGen_neg_seven_five
  let ωbar := RingOfIntegers.mapAlgEquiv σ ω
  have hmul : ω * ωbar = (2 : 𝓞 K) := by
    rw [mul_algEquiv_ringOfIntegers hK hσ ω, norm_quadraticIntGen_neg_seven]; norm_num
  have h800_eq :
      (⟨((5 : ℕ) : 𝓞 K) * ∏ _ : Fin 5, ω, mem_toRingOfIntegers_intAddMulOrder.mpr
          ⟨0, ∏ _ : Fin 5, ω, by rw [Int.cast_zero, zero_add]⟩⟩ *
        ⟨((5 : ℕ) : 𝓞 K) * ∏ _ : Fin 5, ωbar, mem_toRingOfIntegers_intAddMulOrder.mpr
          ⟨0, ∏ _ : Fin 5, ωbar, by rw [Int.cast_zero, zero_add]⟩⟩ : O.toRingOfIntegers) =
      (800 : O.toRingOfIntegers) := Subtype.ext <| by
    calc (↑(⟨((5 : ℕ) : 𝓞 K) * ∏ _ : Fin 5, ω, _⟩ *
            ⟨((5 : ℕ) : 𝓞 K) * ∏ _ : Fin 5, ωbar, _⟩ : O.toRingOfIntegers) : 𝓞 K)
        = (((5 : ℕ) : 𝓞 K) * ∏ _ : Fin 5, ω) * (((5 : ℕ) : 𝓞 K) * ∏ _ : Fin 5, ωbar) := rfl
      _ = ((5 : 𝓞 K) * ω ^ 5) * ((5 : 𝓞 K) * ωbar ^ 5) := by
          rw [Finset.prod_const, Finset.prod_const, Finset.card_fin, Nat.cast_ofNat]
      _ = 25 * (ω * ωbar) ^ 5 := by ring
      _ = (800 : 𝓞 K) := by rw [hmul]; norm_num
      _ = ((800 : O.toRingOfIntegers) : 𝓞 K) := (map_ofNat O.toRingOfIntegers.val 800).symm
  rw [h800_eq] at h2 h7; exact ⟨h2, by simpa using h7⟩

/-- **Example 3.7**: in `ℤ[5ω] ⊆ 𝓞 ℚ(√(-7))`, `elementElasticity 800 = 7 / 2`. -/
theorem elementElasticity_eight_hundred_quadraticSuborder_neg_seven_five :
    let _ : Fact (¬ IsSquare (-7 : ℤ)) := fact_not_isSquare_neg_seven
    elementElasticity (800 : (quadraticSuborder (-7) 5).toRingOfIntegers) = 7 / 2 := by
  dsimp only; let _ : Fact (¬ IsSquare (-7 : ℤ)) := fact_not_isSquare_neg_seven
  let O := quadraticSuborder (-7) 5
  have h800_ne0 : (800 : O.toRingOfIntegers) ≠ 0 := fun h0 ↦
    (by norm_num : (800 : 𝓞 (QuadraticAlgebra ℚ ((-7 : ℤ) : ℚ) 0)) ≠ 0)
      (by simpa only [map_ofNat, map_zero] using congrArg O.toRingOfIntegers.val h0)
  have h800_nu : ¬ IsUnit (800 : O.toRingOfIntegers) := fun hu ↦ by
    have hu' : IsUnit ((800 : ℕ) : 𝓞 (QuadraticAlgebra ℚ ((-7 : ℤ) : ℚ) 0)) := by
      simpa only [map_ofNat, Nat.cast_ofNat] using hu.map O.toRingOfIntegers.val
    have : (800 : ℕ) ∣ 1 := RingOfIntegers.natCast_dvd_natCast.mp hu'.dvd; omega
  obtain ⟨h2, h7⟩ := factorizationLengths_eight_hundred_quadraticSuborder_neg_seven_five
  exact le_antisymm ((elementElasticity_le_monoidElasticity h800_ne0 h800_nu).trans_eq
    monoidElasticity_quadraticSuborder_neg_seven_five)
    (by exact_mod_cast div_le_elementElasticity h7 h2)

/-- **Example 3.7 (`.toSubalgebra` form)**: in `(quadraticSuborder (-7) 5).toSubalgebra`,
`elementElasticity 800 = 7 / 2`. -/
theorem elementElasticity_eight_hundred_toSubalgebra_neg_seven_five :
    let _ : Fact (¬ IsSquare (-7 : ℤ)) := fact_not_isSquare_neg_seven
    elementElasticity (800 : (quadraticSuborder (-7) 5).toSubalgebra) = 7 / 2 := by
  dsimp only; let _ : Fact (¬ IsSquare (-7 : ℤ)) := fact_not_isSquare_neg_seven
  let e := (quadraticSuborder (-7) 5).toRingOfIntegersEquiv
  rw [← (map_ofNat e 800 : e (800 : (quadraticSuborder (-7) 5).toRingOfIntegers) = 800)]
  exact (e.toMulEquiv.elementElasticity_apply 800).trans
    elementElasticity_eight_hundred_quadraticSuborder_neg_seven_five

/-- **Example 2.12**: Theorem 2.11 yields
`D̄(ℤ[5ω]) ≤ 2 * (ρ(ℤ[5ω]) - 1) + 1 = 2 * (7 / 2 - 1) + 1 = 6 = D̄(ℤ[5ω])`. -/
theorem example_two_twelve_davenport_bound :
    let _ : Fact (¬ IsSquare (-7 : ℤ)) := fact_not_isSquare_neg_seven
    let K := QuadraticAlgebra ℚ ((-7 : ℤ) : ℚ) 0; let O := quadraticSuborder (-7) 5
    ENat.toENNReal (orderClosureDavenportConstant O) ≤
        (Module.finrank ℚ K : ℝ≥0∞) * (monoidElasticity O.toRingOfIntegers - 1) + 1 ∧
      (Module.finrank ℚ K : ℝ≥0∞) * (monoidElasticity O.toRingOfIntegers - 1) + 1 = 6 ∧
      ENat.toENNReal (orderClosureDavenportConstant O) = 6 := by
  dsimp only; let _ : Fact (¬ IsSquare (-7 : ℤ)) := fact_not_isSquare_neg_seven
  let K := QuadraticAlgebra ℚ ((-7 : ℤ) : ℚ) 0; let O := quadraticSuborder (-7) 5
  have hK : Module.finrank ℚ K = 2 := _root_.QuadraticAlgebra.finrank_eq_two _ _
  have _ : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  have _ : IsGalois ℚ K := Algebra.IsQuadraticExtension.isGalois ℚ K
  refine ⟨orderClosureDavenportConstant_le_finrank_mul_monoidElasticity
    classNumber_neg_seven_eq_one O (isGaloisInvariant_intAddMulOrder 5)
    (isPrime_conductor_quadraticSuborder_of_kroneckerSym_eq_neg_one
      squarefree_neg_seven (by decide) classNumber_neg_seven_eq_one
      (by decide : Nat.Prime 5) kroneckerSym_neg_seven_five)
    (orderUnitRange_quadraticSuborder_eq_top squarefree_neg_seven (by decide) 5)
    (by rw [monoidElasticity_quadraticSuborder_neg_seven_five]
        exact ENNReal.div_lt_top (by norm_num) two_ne_zero), ?_, ?_⟩
  · have hsub : (7 : ℝ≥0∞) / 2 - 1 = 5 / 2 := ENNReal.sub_eq_of_eq_add ENNReal.one_ne_top
      (by rw [← ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top, ← ENNReal.add_div]; norm_num)
    rw [hK, monoidElasticity_quadraticSuborder_neg_seven_five, hsub, Nat.cast_ofNat,
      ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]; norm_num
  · rw [orderClosureDavenportConstant_quadraticSuborder_neg_seven_five]; norm_num

end Examples37And212

end Papers.arxiv_2506_13532
