module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufei Zhou, "Efficient Mod Approximation
   and Its Applications to CKKS Ciphertexts", arXiv:2512.19951,
   https://arxiv.org/abs/2512.19951. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries and Core Definitions for `arXiv:2512.19951`

This module formalizes the foundational notations and algebraic structures from Section 3
(*Notations and Preliminaries*, `main.tex:268-302`) of Yufei Zhou, *Efficient Mod Approximation
and Its Applications to CKKS Ciphertexts* (`arXiv:2512.19951`), together with the exact
comparison function `comp` used in Sections 5.4 and 6.1 (`main.tex:488, 625`).

## Main definitions

* `Papers.arxiv_2512_19951.modP`: the integer modular reduction `ModP(x, p)` mapping `x : ℤ`
  to the unique remainder `y ∈ [0, p)` with `x = p * z + y` (`main.tex:277`).
* `Papers.arxiv_2512_19951.cyclotomicPhi`: the polynomial `X ^ N + 1` (`main.tex:273`).
* `Papers.arxiv_2512_19951.rlweRing` and `Papers.arxiv_2512_19951.rlweModRing`: the
  cyclotomic quotient rings `ℤ[X] / (X ^ N + 1)` and `ZMod t[X] / (X ^ N + 1)` (`main.tex:273`).
* `Papers.arxiv_2512_19951.slotRot`: cyclic left slot rotation on `Fin n → α`
  (`main.tex:294-297`).
* `Papers.arxiv_2512_19951.slotConj`: slot-wise complex conjugation on `Fin n → ℂ`
  (`main.tex:298`).
* `Papers.arxiv_2512_19951.comp`: the three-valued comparison function returning `0`, `1/2`, or
  `1` (`main.tex:488, 625`).

## Main results

* `Papers.arxiv_2512_19951.modP_spec` and `Papers.arxiv_2512_19951.modP_unique`: exact
  Euclidean characterization of `ModP(x, p)`.
* `Papers.arxiv_2512_19951.cyclotomicPhi_two_pow`: `X ^ (2 ^ k) + 1` equals the
  `(2 ^ (k + 1))`-th cyclotomic polynomial (`main.tex:273`).
* `Papers.arxiv_2512_19951.rlweModRing_equiv_pi`: when `t` is prime and `2 * N ∣ t - 1`,
  `rlweModRing N t ≃+* (Fin N → ZMod t)` (`main.tex:274`).
* `Papers.arxiv_2512_19951.not_nonempty_rlweModRing_equiv_pi_nine`: concrete counterexample
  showing `t ≡ 1 [MOD 2 * N]` alone is insufficient without primality (for `N = 2`, `t = 9`).
-/

public section

namespace Papers.arxiv_2512_19951

open Polynomial

/-! ### The `ModP` Function (`main.tex:277`) -/

/-- The modular reduction function `ModP(x, p)` from `main.tex:277`, returning the canonical
Euclidean remainder of `x : ℤ` modulo `p : ℕ` in `[0, p)`. -/
def modP (x : ℤ) (p : ℕ) : ℤ :=
  x % (p : ℤ)

/-- For `0 < p`, `modP x p` is nonnegative. -/
theorem modP_nonneg (x : ℤ) {p : ℕ} (hp : 0 < p) : 0 ≤ modP x p := by
  exact Int.emod_nonneg x (Int.natCast_ne_zero.mpr hp.ne')

/-- For `0 < p`, `modP x p` is strictly less than `p`. -/
theorem modP_lt (x : ℤ) {p : ℕ} (hp : 0 < p) : modP x p < (p : ℤ) := by
  exact Int.emod_lt_of_pos x (Int.natCast_pos.mpr hp)

/-- Euclidean characterization of `ModP(x, p)` (`main.tex:277`): for `0 < p`, there exists `z : ℤ`
with `x = p * z + modP x p` and `0 ≤ modP x p < p`. -/
theorem modP_spec (x : ℤ) {p : ℕ} (hp : 0 < p) :
    ∃ z : ℤ, x = (p : ℤ) * z + modP x p ∧ 0 ≤ modP x p ∧ modP x p < (p : ℤ) := by
  exact ⟨x / (p : ℤ), (Int.mul_ediv_add_emod x (p : ℤ)).symm, modP_nonneg x hp, modP_lt x hp⟩

/-- Explicit quotient-remainder identity `x = p * (x / p) + modP x p`. -/
theorem ediv_add_modP (x : ℤ) (p : ℕ) : (p : ℤ) * (x / (p : ℤ)) + modP x p = x := by
  exact Int.mul_ediv_add_emod x (p : ℤ)

/-- Uniqueness of the remainder in `[0, p)`: if `x = p * z + y` with `0 ≤ y < p`, then
`y = modP x p`. -/
theorem modP_unique {x y z : ℤ} {p : ℕ} (h : x = (p : ℤ) * z + y)
    (hy0 : 0 ≤ y) (hyp : y < (p : ℤ)) : y = modP x p := by
  unfold modP
  rw [h, Int.mul_add_emod_self_left, Int.emod_eq_of_lt hy0 hyp]

/-- If `0 ≤ x < p`, then `modP x p = x`. -/
theorem modP_eq_of_mem_Ico {x : ℤ} {p : ℕ} (hx0 : 0 ≤ x) (hxp : x < (p : ℤ)) :
    modP x p = x :=
  Int.emod_eq_of_lt hx0 hxp

/-- On natural numbers cast to `ℤ`, `modP (a : ℤ) p` agrees with `((a % p : ℕ) : ℤ)`. -/
@[simp]
theorem modP_natCast (a p : ℕ) : modP (a : ℤ) p = ((a % p : ℕ) : ℤ) := by
  unfold modP
  exact (Int.natCast_emod a p).symm

/-- Adding a multiple of `p` does not change `modP x p`. -/
theorem modP_add_mul (x z : ℤ) (p : ℕ) : modP (x + (p : ℤ) * z) p = modP x p := by
  unfold modP
  exact Int.add_mul_emod_self_left x (p : ℤ) z

/-- `modP` is idempotent. -/
@[simp]
theorem modP_modP (x : ℤ) (p : ℕ) : modP (modP x p) p = modP x p :=
  Int.emod_emod x (p : ℤ)

/-- Modular reduction distributes into sums: `modP (modP a p + modP b p) p = modP (a + b) p`. -/
theorem modP_add_modP (a b : ℤ) (p : ℕ) :
    modP (modP a p + modP b p) p = modP (a + b) p := by
  unfold modP
  rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]

/-- Modular reduction on the left summand can be dropped inside `modP`. -/
theorem modP_add_left (a b : ℤ) (p : ℕ) :
    modP (modP a p + b) p = modP (a + b) p := by
  unfold modP
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]

/-- Modular reduction on the right summand can be dropped inside `modP`. -/
theorem modP_add_right (a b : ℤ) (p : ℕ) :
    modP (a + modP b p) p = modP (a + b) p := by
  unfold modP
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]

/-- Casting `modP x p` into `ZMod p` equals casting `x` into `ZMod p`. -/
theorem intCast_modP_zmod (x : ℤ) (p : ℕ) :
    ((modP x p : ℤ) : ZMod p) = (x : ZMod p) := by
  have h := ediv_add_modP x p
  have hcast : (((p : ℤ) * (x / (p : ℤ)) + modP x p : ℤ) : ZMod p) = (x : ZMod p) := by
    rw [h]
  simpa using hcast

/-- For `NeZero p`, `modP (a.val : ℤ) p = (a.val : ℤ)` for any `a : ZMod p`. -/
theorem modP_zmod_val {p : ℕ} [NeZero p] (a : ZMod p) :
    modP (a.val : ℤ) p = (a.val : ℤ) := by
  rw [modP_natCast, Nat.mod_eq_of_lt a.val_lt]

/-- Two integers have the same `modP · p` if and only if they cast to the same element of
`ZMod p`. -/
theorem modP_eq_iff_zmod {x y : ℤ} {p : ℕ} :
    modP x p = modP y p ↔ (x : ZMod p) = (y : ZMod p) := by
  unfold modP
  rw [ZMod.intCast_eq_intCast_iff, Int.ModEq]

/-! ### Cyclotomic Polynomials and RLWE Plaintext Rings (`main.tex:273-274`) -/

/-- The polynomial `Φ(X) = X ^ N + 1` defining the RLWE ring (`main.tex:273`). -/
noncomputable def cyclotomicPhi (R : Type*) [CommRing R] (N : ℕ) : R[X] :=
  X ^ N + 1

/-- When `N = 2 ^ k`, `cyclotomicPhi R N = X ^ (2 ^ k) + 1` equals the `(2 ^ (k + 1))`-th
cyclotomic polynomial (`main.tex:273`). -/
theorem cyclotomicPhi_two_pow (R : Type*) [CommRing R] (k : ℕ) :
    cyclotomicPhi R (2 ^ k) = Polynomial.cyclotomic (2 ^ (k + 1)) R := by
  unfold cyclotomicPhi
  rw [Polynomial.cyclotomic_prime_pow_eq_geom_sum (R := R) (n := k) Nat.prime_two]
  simp [Finset.sum_range_succ, add_comm]

/-- The cyclotomic polynomial ring `ℛ = ℤ[X] / (X ^ N + 1)` (`main.tex:273`). -/
abbrev rlweRing (N : ℕ) : Type :=
  ℤ[X] ⧸ Ideal.span ({cyclotomicPhi ℤ N} : Set ℤ[X])

/-- The modular plaintext ring `ℛ_t = (ZMod t)[X] / (X ^ N + 1)` (`main.tex:273`). -/
abbrev rlweModRing (N t : ℕ) : Type :=
  (ZMod t)[X] ⧸ Ideal.span ({cyclotomicPhi (ZMod t) N} : Set (ZMod t)[X])

/-- For any commutative ring `R`, if `ζ : R` satisfies `ζ ^ N = -1` and its odd powers
`ζ ^ (2 * j + 1)` (`j : Fin N`) have pairwise unit differences and satisfy
`X ^ N + 1 = ∏ j : Fin N, (X - C (ζ ^ (2 * j + 1)))`, then `R[X] / (X ^ N + 1) ≃+* (Fin N → R)`. -/
noncomputable def cyclotomicQuotEquivPiOfFactor {R : Type*} [CommRing R] {N : ℕ}
    (roots : Fin N → R)
    (hcop : Pairwise (fun i j ↦ IsCoprime (X - C (roots i)) (X - C (roots j))))
    (hprod : ∏ i : Fin N, (X - C (roots i)) = cyclotomicPhi R N) :
    (R[X] ⧸ Ideal.span ({cyclotomicPhi R N} : Set R[X])) ≃+* (Fin N → R) :=
  (Ideal.quotEquivOfEq (by
    rw [← hprod, Ideal.iInf_span_singleton fun i j hij ↦ hcop hij])).trans <|
  (Ideal.quotientInfRingEquivPiQuotient
    (fun i : Fin N ↦ Ideal.span ({X - C (roots i)} : Set R[X]))
    (fun i j hij ↦ (Ideal.isCoprime_span_singleton_iff _ _).mpr (hcop hij))).trans <|
  RingEquiv.piCongrRight fun i ↦ Polynomial.quotientSpanXSubCAlgEquiv (roots i) |>.toRingEquiv

/-- SIMD slot isomorphism for the RLWE plaintext ring (`main.tex:274`): when `t` is prime,
`0 < N`, and `2 * N ∣ t - 1` (i.e. `t ≡ 1 [MOD 2 * N]`), the plaintext space
`rlweModRing N t = (ZMod t)[X] / (X ^ N + 1)` is ring-isomorphic to `Fin N → ZMod t`. -/
theorem rlweModRing_equiv_pi {N t : ℕ} [Fact t.Prime] (hN : 0 < N)
    (hdvd : 2 * N ∣ t - 1) :
    Nonempty (rlweModRing N t ≃+* (Fin N → ZMod t)) := by
  classical
  have ht_prime : t.Prime := Fact.out
  have hcard : Fintype.card (ZMod t)ˣ = t - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime ht_prime]
  have h2N_pos : 0 < 2 * N := by positivity
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod t)ˣ)
  have hord_g : orderOf g = t - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard]
  obtain ⟨q, hq⟩ := hdvd
  let ζu : (ZMod t)ˣ := g ^ q
  let ζ : ZMod t := (ζu : ZMod t)
  have hord_ζu : orderOf ζu = 2 * N := by
    rw [orderOf_pow, hord_g, hq, Nat.gcd_eq_right (dvd_mul_left q (2 * N))]
    have hq_pos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hqp
      · have ht2 : 2 ≤ t := ht_prime.two_le
        simp at hq
        omega
      · exact hqp
    exact Nat.mul_div_cancel _ hq_pos
  have hprim : IsPrimitiveRoot ζ (2 * N) := by
    change IsPrimitiveRoot (ζu : ZMod t) (2 * N)
    rw [IsPrimitiveRoot.coe_units_iff]
    exact ⟨by rw [← hord_ζu, pow_orderOf_eq_one], fun l hl ↦ hord_ζu ▸ orderOf_dvd_of_pow_eq_one hl⟩
  have hζ_pow_N : ζ ^ N = -1 := by
    have hsq : (ζ ^ N) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, hprim.pow_eq_one]
    have hne : ζ ^ N ≠ 1 := by
      intro h1
      have hle : 2 * N ≤ N := Nat.le_of_dvd hN (hprim.dvd_of_pow_eq_one N h1)
      omega
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · exact absurd h1 hne
    · exact hm1
  let roots : Fin N → ZMod t := fun j ↦ ζ ^ (2 * j.val + 1)
  have hroots_inj : Function.Injective roots := by
    intro i j hij
    have h2i : 2 * i.val + 1 < 2 * N := by omega
    have h2j : 2 * j.val + 1 < 2 * N := by omega
    have heq : 2 * i.val + 1 = 2 * j.val + 1 :=
      hprim.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr h2i))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr h2j)) hij
    exact Fin.ext (by omega)
  have hroot_isRoot : ∀ j : Fin N, (cyclotomicPhi (ZMod t) N).IsRoot (roots j) := by
    intro j
    simp only [Polynomial.IsRoot, cyclotomicPhi, roots, eval_add, eval_pow, eval_X, eval_one]
    rw [← pow_mul, mul_comm (2 * j.val + 1) N, pow_mul, hζ_pow_N,
      Odd.neg_one_pow ⟨j.val, rfl⟩, neg_add_cancel]
  have hcop : Pairwise (fun i j ↦ IsCoprime (X - C (roots i)) (X - C (roots j))) := by
    intro i j hij
    have hne : roots i ≠ roots j := fun h ↦ hij (hroots_inj h)
    have hsub : roots j - roots i ≠ 0 := sub_ne_zero.mpr hne.symm
    refine ⟨C (roots j - roots i)⁻¹, -C (roots j - roots i)⁻¹, ?_⟩
    have hcalc : C (roots j - roots i)⁻¹ * (X - C (roots i)) +
        -C (roots j - roots i)⁻¹ * (X - C (roots j)) =
        C ((roots j - roots i)⁻¹ * (roots j - roots i)) := by
      simp only [map_mul, map_sub]
      ring
    rw [hcalc, inv_mul_cancel₀ hsub, map_one]
  have hprod_dvd : (∏ i : Fin N, (X - C (roots i))) ∣ cyclotomicPhi (ZMod t) N := by
    refine Finset.prod_dvd_of_coprime ?_ fun i _ ↦ ?_
    · intro i _ j _ hij
      exact hcop hij
    · exact Polynomial.dvd_iff_isRoot.mpr (hroot_isRoot i)
  have hdeg_phi : (cyclotomicPhi (ZMod t) N).natDegree = N := by
    unfold cyclotomicPhi
    change (X ^ N + C (1 : ZMod t)).natDegree = N
    rw [Polynomial.natDegree_X_pow_add_C]
  have hmonic_phi : (cyclotomicPhi (ZMod t) N).Monic := by
    unfold cyclotomicPhi
    exact Polynomial.monic_X_pow_add_C 1 hN.ne'
  have hmonic_prod : (∏ i : Fin N, (X - C (roots i))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (roots i)
  have hdeg_prod : (∏ i : Fin N, (X - C (roots i))).natDegree = N := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (roots i)]
    simp
  obtain ⟨r, hr⟩ := hprod_dvd
  have hr_ne : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hr
    exact hmonic_phi.ne_zero hr
  have hdeg_r : r.natDegree = 0 := by
    have hsum := congrArg Polynomial.natDegree hr
    rw [hdeg_phi, Polynomial.natDegree_mul hmonic_prod.ne_zero hr_ne, hdeg_prod] at hsum
    omega
  have hr_eq : r = C (r.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg_r
  have hr_lc : r.leadingCoeff = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hr
    rw [hmonic_phi.leadingCoeff, Polynomial.leadingCoeff_mul, hmonic_prod.leadingCoeff,
      one_mul] at hlc
    exact hlc.symm
  have hr_one : r = 1 := by
    rw [hr_eq]
    have : r.coeff 0 = 1 := by
      simpa [Polynomial.leadingCoeff, hdeg_r] using hr_lc
    rw [this, map_one]
  have hprod_eq : (∏ i : Fin N, (X - C (roots i))) = cyclotomicPhi (ZMod t) N := by
    rw [hr, hr_one, mul_one]
  exact ⟨cyclotomicQuotEquivPiOfFactor roots hcop hprod_eq⟩

/-- Counterexample showing that for composite `t`, the condition `t ≡ 1 [MOD 2 * N]` in
`main.tex:274` does not suffice for `rlweModRing N t ≃+* (Fin N → ZMod t)`: for `N = 2` and
`t = 9`, `9 ≡ 1 [MOD 4]` holds, yet `X ^ 2 + 1` has no root in `ZMod 9`, so no ring isomorphism
exists. -/
theorem not_nonempty_rlweModRing_equiv_pi_nine :
    (9 % (2 * 2) = 1) ∧ IsEmpty (rlweModRing 2 9 ≃+* (Fin 2 → ZMod 9)) := by
  refine ⟨by decide, ⟨fun e ↦ ?_⟩⟩
  let φ : (ZMod 9)[X] →+* ZMod 9 :=
    (Pi.evalRingHom (fun _ : Fin 2 ↦ ZMod 9) 0).comp
      (e.toRingHom.comp (Ideal.Quotient.mk (Ideal.span ({cyclotomicPhi (ZMod 9) 2} : Set _))))
  have hzero : φ (cyclotomicPhi (ZMod 9) 2) = 0 := by
    have hmem : cyclotomicPhi (ZMod 9) 2 ∈ Ideal.span ({cyclotomicPhi (ZMod 9) 2} : Set _) :=
      Ideal.subset_span rfl
    have hq : Ideal.Quotient.mk (Ideal.span ({cyclotomicPhi (ZMod 9) 2} : Set _))
        (cyclotomicPhi (ZMod 9) 2) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    simp [φ, hq]
  have hroot : (φ X) ^ 2 + 1 = 0 := by
    have hphi : φ (X ^ 2 + 1) = (φ X) ^ 2 + 1 := by simp
    simpa [cyclotomicPhi, hphi] using hzero
  have hno : ∀ a : ZMod 9, a ^ 2 + 1 ≠ 0 := by decide
  exact hno (φ X) hroot

/-! ### CKKS Slot-Vector Operations (`main.tex:284-298`) -/

/-- Cyclic left slot rotation `rot(x, k)` on an `n`-slot vector (`main.tex:294-297`):
positive `k` rotates left, negative `k` rotates right, periodically modulo `n`. -/
def slotRot {α : Type*} {n : ℕ} (x : Fin n → α) (k : ℤ) : Fin n → α :=
  fun j ↦
    match n, j with
    | 0, j => Fin.elim0 j
    | m + 1, j =>
      x ⟨Int.toNat (((j.val : ℤ) + k) % ((m + 1 : ℕ) : ℤ)), by
        have hpos : (0 : ℤ) < ((m + 1 : ℕ) : ℤ) := by positivity
        have hlt := Int.emod_lt_of_pos ((j.val : ℤ) + k) hpos
        omega⟩

/-- Explicit index formula for `slotRot` when `0 < n`. -/
theorem slotRot_apply {α : Type*} {n : ℕ} (x : Fin n → α) (k : ℤ) (j : Fin n) :
    slotRot x k j = x ⟨Int.toNat (((j.val : ℤ) + k) % (n : ℤ)), by
      have hn : 0 < n := Fin.pos j
      have hpos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
      have hlt := Int.emod_lt_of_pos ((j.val : ℤ) + k) hpos
      omega⟩ := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ m => rfl

/-- Index formula for `slotRot` by a nonnegative integer shift `k : ℕ`. -/
theorem slotRot_natCast_apply {α : Type*} {n : ℕ} (x : Fin n → α) (k : ℕ) (j : Fin n) :
    slotRot x (k : ℤ) j = x ⟨(j.val + k) % n, Nat.mod_lt _ (Fin.pos j)⟩ := by
  rw [slotRot_apply]
  congr 1

/-- Index formula for right rotation `slotRot x (-(k : ℤ))` when `k ≤ j.val`. -/
theorem slotRot_neg_natCast_of_le {α : Type*} {n : ℕ} (x : Fin n → α) {k : ℕ} {j : Fin n}
    (hk : k ≤ j.val) :
    slotRot x (-(k : ℤ)) j = x ⟨j.val - k, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ := by
  rw [slotRot_apply]
  congr 1
  ext
  dsimp only
  have hsub : (j.val : ℤ) + -(k : ℤ) = ((j.val - k : ℕ) : ℤ) := by omega
  have hlt : j.val - k < n := lt_of_le_of_lt (Nat.sub_le _ _) j.isLt
  rw [hsub, Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt), Int.toNat_natCast]

/-- Index formula for right rotation `slotRot x (-(k : ℤ))` when `j.val < k` and `k ≤ n`. -/
theorem slotRot_neg_natCast_of_lt {α : Type*} {n : ℕ} (x : Fin n → α) {k : ℕ} {j : Fin n}
    (hjk : j.val < k) (hkn : k ≤ n) :
    slotRot x (-(k : ℤ)) j = x ⟨j.val + n - k, by omega⟩ := by
  rw [slotRot_apply]
  congr 1
  ext
  dsimp only
  have h1 : ((j.val : ℤ) + -(k : ℤ)) % (n : ℤ) =
      (((j.val : ℤ) + -(k : ℤ) + (n : ℤ)) % (n : ℤ)) := (Int.add_emod_right _ _).symm
  have h2 : (j.val : ℤ) + -(k : ℤ) + (n : ℤ) = ((j.val + n - k : ℕ) : ℤ) := by omega
  have hlt : j.val + n - k < n := by omega
  rw [h1, h2, Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt), Int.toNat_natCast]

/-- Rotating by `0` leaves the vector unchanged. -/
@[simp]
theorem slotRot_zero {α : Type*} {n : ℕ} (x : Fin n → α) : slotRot x 0 = x := by
  ext j
  rw [slotRot_apply]
  congr 1
  ext
  dsimp only
  have hlt : (j.val : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr j.isLt
  rw [add_zero, Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt, Int.toNat_natCast]

/-- Composition of slot rotations adds the rotation offsets. -/
theorem slotRot_add {α : Type*} {n : ℕ} (x : Fin n → α) (k₁ k₂ : ℤ) :
    slotRot (slotRot x k₁) k₂ = slotRot x (k₁ + k₂) := by
  ext j
  rw [slotRot_apply, slotRot_apply, slotRot_apply]
  congr 1
  ext
  dsimp only
  have hn : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr (Fin.pos j)
  have hnn : 0 ≤ ((j.val : ℤ) + k₂) % (n : ℤ) := Int.emod_nonneg _ hn.ne'
  have htoNat : ((Int.toNat (((j.val : ℤ) + k₂) % (n : ℤ)) : ℕ) : ℤ) =
      ((j.val : ℤ) + k₂) % (n : ℤ) := Int.toNat_of_nonneg hnn
  have heq : (((Int.toNat (((j.val : ℤ) + k₂) % (n : ℤ)) : ℕ) : ℤ) + k₁) % (n : ℤ) =
      ((j.val : ℤ) + (k₁ + k₂)) % (n : ℤ) := by
    rw [htoNat, Int.add_emod, Int.emod_emod, ← Int.add_emod]
    ring_nf
  rw [heq]

/-- Slot rotation is periodic with period `n` (`main.tex:294`). -/
theorem slotRot_periodic {α : Type*} {n : ℕ} (x : Fin n → α) (k : ℤ) :
    slotRot x (k + (n : ℤ)) = slotRot x k := by
  ext j
  rw [slotRot_apply, slotRot_apply]
  congr 1
  ext
  dsimp only
  have : ((j.val : ℤ) + (k + (n : ℤ))) % (n : ℤ) = ((j.val : ℤ) + k) % (n : ℤ) := by
    rw [← add_assoc, Int.add_emod_right]
  rw [this]

/-- Slot rotation distributes over slot-wise addition. -/
theorem slotRot_add_vec {α : Type*} [Add α] {n : ℕ} (x y : Fin n → α) (k : ℤ) :
    slotRot (x + y) k = slotRot x k + slotRot y k := by
  ext j
  simp only [Pi.add_apply, slotRot_apply]

/-- Slot rotation distributes over slot-wise subtraction. -/
theorem slotRot_sub_vec {α : Type*} [Sub α] {n : ℕ} (x y : Fin n → α) (k : ℤ) :
    slotRot (x - y) k = slotRot x k - slotRot y k := by
  ext j
  simp only [Pi.sub_apply, slotRot_apply]

/-- Slot rotation distributes over slot-wise Hadamard multiplication. -/
theorem slotRot_mul_vec {α : Type*} [Mul α] {n : ℕ} (x y : Fin n → α) (k : ℤ) :
    slotRot (x * y) k = slotRot x k * slotRot y k := by
  ext j
  simp only [Pi.mul_apply, slotRot_apply]

/-- Slot rotation preserves the sup-norm (`ℓ∞`) on `Fin n → E`. -/
theorem norm_slotRot_le {E : Type*} [SeminormedAddCommGroup E] {n : ℕ}
    (x : Fin n → E) (k : ℤ) :
    ‖slotRot x k‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro j
  rw [slotRot_apply]
  exact norm_le_pi_norm x _

/-- Slot-wise complex conjugation on CKKS slot vectors (`main.tex:298`). -/
def slotConj {n : ℕ} (x : Fin n → ℂ) : Fin n → ℂ :=
  fun j ↦ star (x j)

/-- Entrywise evaluation of `slotConj`. -/
theorem slotConj_apply {n : ℕ} (x : Fin n → ℂ) (j : Fin n) :
    slotConj x j = star (x j) := by
  rfl

/-- `slotConj` is additive. -/
theorem slotConj_add {n : ℕ} (x y : Fin n → ℂ) :
    slotConj (x + y) = slotConj x + slotConj y := by
  ext j
  simp [slotConj_apply]

/-- `slotConj` preserves subtraction. -/
theorem slotConj_sub {n : ℕ} (x y : Fin n → ℂ) :
    slotConj (x - y) = slotConj x - slotConj y := by
  ext j
  simp [slotConj_apply]

/-- `slotConj` is involutive. -/
@[simp]
theorem slotConj_involutive {n : ℕ} (x : Fin n → ℂ) :
    slotConj (slotConj x) = x := by
  ext j
  simp [slotConj_apply]

/-- `slotConj` preserves the sup-norm on `Fin n → ℂ`. -/
theorem norm_slotConj {n : ℕ} (x : Fin n → ℂ) :
    ‖slotConj x‖ = ‖x‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
    intro j
    rw [slotConj_apply, RCLike.star_def, Complex.norm_conj]
    exact norm_le_pi_norm x j
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg (slotConj x))]
    intro j
    have h := norm_le_pi_norm (slotConj x) j
    simpa [slotConj_apply, RCLike.star_def, Complex.norm_conj] using h

/-! ### Exact Three-Valued Comparison Function (`main.tex:488, 625`) -/

/-- Exact comparison function `comp(x, y)` returning `0` if `x < y`, `1/2` if `x = y`, and `1` if
`x > y` (`main.tex:488, 625`). -/
noncomputable def comp (x y : ℝ) : ℝ :=
  if x < y then 0 else if x = y then (1 / 2 : ℝ) else 1

/-- `comp x y = 0` when `x < y`. -/
theorem comp_of_lt {x y : ℝ} (h : x < y) : comp x y = 0 := by
  simp [comp, h]

/-- `comp x y = 1 / 2` when `x = y`. -/
theorem comp_of_eq {x y : ℝ} (h : x = y) : comp x y = 1 / 2 := by
  simp [comp, h]

/-- `comp x y = 1` when `y < x`. -/
theorem comp_of_gt {x y : ℝ} (h : y < x) : comp x y = 1 := by
  have h1 : ¬ x < y := not_lt.mpr h.le
  have h2 : x ≠ y := h.ne'
  simp [comp, h1, h2]

/-- Whenever `x ≠ y`, `comp x y` takes a binary value (`0` or `1`, never `1 / 2`). -/
theorem comp_eq_zero_or_one_of_ne {x y : ℝ} (h : x ≠ y) :
    comp x y = 0 ∨ comp x y = 1 := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact Or.inl (comp_of_lt hlt)
  · exact Or.inr (comp_of_gt hgt)

end Papers.arxiv_2512_19951
