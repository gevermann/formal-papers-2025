module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Khalimov, Yevgen Kotukh,
   "Encryption scheme based on Automorphism Group of Hermitian Function Field with Homomorphic
   Encryption", arXiv:2504.10747, https://arxiv.org/abs/2504.10747. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2504_10747.HermitianAut
public import TauCeti.FieldTheory.FunctionField.Place.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.Finite.PowAddSelf
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import TauCeti.FieldTheory.FunctionField.Hermitian.Existence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.RatFunc.Transcendental
import TauCeti.RingTheory.Algebraic.Basic

/-!
# Pole at Infinity, Stabilizer Identification, and Full Order of `Aut(Herm)`

Formalizes the full-group results of Section 1 (`paper.md` L34, L41, L70) of arXiv:2504.10747
(*Encryption scheme based on Automorphism Group of Hermitian Function Field with Homomorphic
Encryption* by Gennady Khalimov and Yevgen Kotukh):

* `Papers.arxiv_2504_10747.existsUnique_pole_x` and `poleAtInfinity`: uniqueness of the pole
  `P_∞` of `x` with `P_∞.ord x = -q`, `P_∞.ord y = -(q + 1)`, and `P_∞.degree = 1`.
* `Papers.arxiv_2504_10747.stabilizer_poleAtInfinity_eq_decomposition`: exact identification
  `MulAction.stabilizer (F ≃ₐ[K] F) P_∞ = hermitianDecompositionGroup K p n hK x y`.
* `Papers.arxiv_2504_10747.natCard_aut_hermitian`: exact full automorphism group order
  `Nat.card (F ≃ₐ[K] F) = q³(q² - 1)(q³ + 1)` (`paper.md` L34).
* `Papers.arxiv_2504_10747.exists_hermitianFunctionField_orders`: concrete non-degenerate
  witness over `GaloisField 3 2` realizing `|H₁(P_∞)| = 27`, `|H(P_∞)| = 216`, and
  `|Aut(Herm)| = 6048`.
-/

public section

open Polynomial TauCeti
open scoped IntermediateField

namespace Papers.arxiv_2504_10747

private theorem pow_succ_pow_eq_self_order {K : Type*} [Field K] [Finite K] {q : ℕ}
    (hK : Nat.card K = q ^ 2) (x : K) : (x ^ (q + 1)) ^ q = x ^ (q + 1) := by
  rw [← pow_mul, add_mul, one_mul, pow_add, ← sq, pow_sq_eq_self_of_natCard hK, ← pow_succ']

section FullAutomorphismGroupOrder

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {p n : ℕ} [ExpChar K p] {x y : F}

/-- There is a unique pole `P_∞` of `x` in the Hermitian function field; it satisfies
`P_∞.ord x = -q`, `P_∞.ord y = -(q + 1)`, and `P_∞.degree = 1`. -/
theorem existsUnique_pole_x {q : ℕ} (h : IsHermitianCoordinates K q x y) (hq : 1 < q) :
    ∃! P : Place K F, P.ord x < 0 := by
  classical
  have hF := h.isFunctionField
  have hx0 : x ≠ 0 := h.transcendental_x.ne_zero
  have hdeg := Divisor.degree_poles hF (Units.mk0 x hx0) h.transcendental_x
  rw [Units.val_mk0, h.finrank_adjoin_x hq] at hdeg
  have hmem_ge : ∀ P ∈ (Divisor.poles hF (Units.mk0 x hx0)).support,
      (q : ℤ) ≤ (Divisor.poles hF (Units.mk0 x hx0)) P * (P.degree : ℤ) := by
    intro P hP
    have hPx : P.ord x < 0 := (Divisor.mem_support_poles_iff hF).mp hP
    have hcop : IsCoprime (q : ℤ) (q + 1) := ⟨-1, 1, by ring⟩
    have hdvd : (q : ℤ) ∣ -P.ord x :=
      dvd_neg.mpr (hcop.dvd_of_dvd_mul_left ⟨P.ord y, (h.mul_ord_y_eq hq hPx).symm⟩)
    have hcoeff : (Divisor.poles hF (Units.mk0 x hx0)) P = -P.ord x := by
      change (Divisor.poles hF (Units.mk0 x hx0)).coeff P = -P.ord x
      rw [Divisor.coeff_poles, Units.val_mk0, max_eq_left (by omega)]
    have hle_q : (q : ℤ) ≤ -P.ord x := Int.le_of_dvd (by omega) hdvd
    have hdeg_pos : (1 : ℤ) ≤ (P.degree : ℤ) := by
      exact_mod_cast P.one_le_degree_of_isFunctionField hF
    rw [hcoeff]
    nlinarith
  have hsupp_ne : (Divisor.poles hF (Units.mk0 x hx0)).support.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [Divisor.degree_eq_sum_support, hemp, Finset.sum_empty] at hdeg
    omega
  obtain ⟨P₀, hP₀⟩ := hsupp_ne
  refine ⟨P₀, (Divisor.mem_support_poles_iff hF).mp hP₀, ?_⟩
  intro Q hQ
  have hQ_supp : Q ∈ (Divisor.poles hF (Units.mk0 x hx0)).support :=
    (Divisor.mem_support_poles_iff hF).mpr hQ
  by_contra hne
  have hpair : ({P₀, Q} : Finset (Place K F)) ⊆ (Divisor.poles hF (Units.mk0 x hx0)).support := by
    intro R hR
    rcases Finset.mem_insert.mp hR with rfl | hR'
    · exact hP₀
    · rw [Finset.mem_singleton.mp hR']; exact hQ_supp
  have hsum_le : ∑ R ∈ ({P₀, Q} : Finset (Place K F)),
      (Divisor.poles hF (Units.mk0 x hx0)) R * (R.degree : ℤ) ≤
      (Divisor.poles hF (Units.mk0 x hx0)).degree := by
    rw [Divisor.degree_eq_sum_support]
    refine Finset.sum_le_sum_of_subset_of_nonneg hpair ?_
    intro R hR _
    have h1 := hmem_ge R hR
    omega
  rw [Finset.sum_pair (Ne.symm hne), hdeg] at hsum_le
  have h1 := hmem_ge P₀ hP₀
  have h2 := hmem_ge Q hQ_supp
  omega

/-- The unique pole at infinity `P_∞` of `x`. -/
noncomputable def poleAtInfinity {q : ℕ} (h : IsHermitianCoordinates K q x y) (hq : 1 < q) :
    Place K F :=
  (existsUnique_pole_x h hq).choose

theorem poleAtInfinity_spec {q : ℕ} (h : IsHermitianCoordinates K q x y) (hq : 1 < q) :
    (poleAtInfinity h hq).ord x = -(q : ℤ) ∧
    (poleAtInfinity h hq).ord y = -((q : ℤ) + 1) ∧
    (poleAtInfinity h hq).degree = 1 ∧
    (∀ P : Place K F, P ≠ poleAtInfinity h hq → 0 ≤ P.ord x ∧ 0 ≤ P.ord y) := by
  classical
  set P₀ := poleAtInfinity h hq
  have huniq := (existsUnique_pole_x h hq).choose_spec
  have hP₀_lt : P₀.ord x < 0 := huniq.1
  have hother : ∀ P : Place K F, P ≠ P₀ → 0 ≤ P.ord x := by
    intro P hne
    by_contra hlt
    exact hne (huniq.2 P (lt_of_not_ge hlt))
  have hF := h.isFunctionField
  have hx0 : x ≠ 0 := h.transcendental_x.ne_zero
  have hdeg := Divisor.degree_poles hF (Units.mk0 x hx0) h.transcendental_x
  rw [Units.val_mk0, h.finrank_adjoin_x hq] at hdeg
  have hsupp : (Divisor.poles hF (Units.mk0 x hx0)).support = {P₀} := by
    ext P
    rw [Divisor.mem_support_poles_iff, Units.val_mk0, Finset.mem_singleton]
    exact ⟨fun hlt ↦ huniq.2 P hlt, fun heq ↦ heq ▸ hP₀_lt⟩
  rw [Divisor.degree_eq_sum_support, hsupp, Finset.sum_singleton] at hdeg
  have hcoeff : (Divisor.poles hF (Units.mk0 x hx0)) P₀ = -P₀.ord x := by
    change (Divisor.poles hF (Units.mk0 x hx0)).coeff P₀ = -P₀.ord x
    rw [Divisor.coeff_poles, Units.val_mk0, max_eq_left (by omega)]
  rw [hcoeff] at hdeg
  have hcop : IsCoprime (q : ℤ) (q + 1) := ⟨-1, 1, by ring⟩
  have hdvd : (q : ℤ) ∣ -P₀.ord x :=
    dvd_neg.mpr (hcop.dvd_of_dvd_mul_left ⟨P₀.ord y, (h.mul_ord_y_eq hq hP₀_lt).symm⟩)
  have hle_q : (q : ℤ) ≤ -P₀.ord x := Int.le_of_dvd (by omega) hdvd
  have hdeg_pos : 1 ≤ P₀.degree := P₀.one_le_degree_of_isFunctionField hF
  have hdeg1 : P₀.degree = 1 := by
    by_contra hne1
    have h2 : (2 : ℤ) ≤ (P₀.degree : ℤ) := by omega
    nlinarith
  have hord_x : P₀.ord x = -(q : ℤ) := by
    rw [hdeg1, Nat.cast_one, mul_one] at hdeg
    omega
  have hord_y : P₀.ord y = -((q : ℤ) + 1) := by
    have hm := h.mul_ord_y_eq hq hP₀_lt
    rw [hord_x] at hm
    nlinarith
  refine ⟨hord_x, hord_y, hdeg1, fun P hne ↦ ?_⟩
  have hPx : 0 ≤ P.ord x := hother P hne
  refine ⟨hPx, ?_⟩
  by_contra hPy
  have hPy_lt : P.ord y < 0 := lt_of_not_ge hPy
  have hy0 : y ≠ 0 := h.transcendental_y.ne_zero
  have hlt : P.ord (y ^ q) < P.ord y := by
    rw [P.ord_pow]
    have hq1 : (1 : ℤ) < q := by exact_mod_cast hq
    nlinarith
  have hsum : P.ord (y ^ q + y) = P.ord (y ^ q) := by
    rw [P.ord_add_eq_min_of_ord_ne (pow_ne_zero q hy0) hy0 hlt.ne, min_eq_left hlt.le]
  rw [h.equation, P.ord_pow, P.ord_pow] at hsum
  nlinarith

/-- Power sums over the `q`-element trace-zero subgroup `B = {b ∈ K | b^q + b = 0}`:
`∑_{b ∈ B} b^k = 0` for `k < q - 1` and `= 1` for `k = q - 1`. -/
private theorem sum_pow_hermitianTraceZero [Finite K] [Fintype (hermitianTraceZero K p n)]
    (hK : Nat.card K = (p ^ n) ^ 2) (k : ℕ) (hk : k ≤ p ^ n - 1) :
    (∑ b : hermitianTraceZero K p n, (b.1 : K) ^ k) = if k = p ^ n - 1 then 1 else 0 := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have hq_gt : 1 < p ^ n := (Nat.one_lt_pow_iff two_ne_zero).mp (hK ▸ Finite.one_lt_card)
  have hq_char : ((p ^ n : ℕ) : K) = 0 := by
    have hn : 0 < n := by
      by_contra hn0
      have : n = 0 := by omega
      subst this
      simp at hq_gt
    rcases expChar_is_prime_or_one K p with hp | rfl
    · have : CharP K p := (expChar_prime_iff (R := K) hp).mp inferInstance
      rw [Nat.cast_pow, CharP.cast_eq_zero K p, zero_pow hn.ne']
    · simp at hq_gt
  have hBcard : Fintype.card (hermitianTraceZero K p n) = p ^ n := by
    rw [← Nat.card_eq_fintype_card, natCard_hermitianTraceZero hK]
  by_cases hk0 : k = 0
  · subst hk0
    have hne : (0 : ℕ) ≠ p ^ n - 1 := by omega
    simp only [pow_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hne, ↓reduceIte,
      hBcard, hq_char]
  · obtain ⟨b₀, hb₀_ne, hb₀_eq⟩ :=
      TauCeti.FiniteField.exists_ne_zero_add_neg_one_pow_mul_pow_eq_zero (K := K) (p := p) (n := n)
        hK 0
    simp only [pow_zero, one_mul] at hb₀_eq
    have hb₀_pow : b₀ ^ (p ^ n - 1) = -1 := by
      have h1 : b₀ ^ (p ^ n) = -b₀ := by linear_combination hb₀_eq
      have hqeq : p ^ n = (p ^ n - 1) + 1 := by omega
      rw [hqeq, pow_succ] at h1
      exact mul_right_cancel₀ hb₀_ne (by linear_combination h1)
    by_cases hkeq : k = p ^ n - 1
    · subst hkeq
      simp only [↓reduceIte]
      have hterm : ∀ b : hermitianTraceZero K p n,
          (b.1 : K) ^ (p ^ n - 1) = if b = 0 then 0 else -1 := by
        intro b
        by_cases hb0 : b = 0
        · subst hb0
          simp [zero_pow hk0]
        · simp only [hb0, ↓reduceIte]
          have hb_ne : b.1 ≠ 0 := fun h0 ↦ hb0 (Subtype.ext h0)
          have hb_tr : b.1 ^ (p ^ n) + b.1 = 0 := mem_hermitianTraceZero.mp b.2
          have hrat : (b.1 / b₀) ^ (p ^ n) = b.1 / b₀ := by
            rw [div_pow, show b.1 ^ (p ^ n) = -b.1 by linear_combination hb_tr,
              show b₀ ^ (p ^ n) = -b₀ by linear_combination hb₀_eq, neg_div_neg_eq]
          have hrat1 : (b.1 / b₀) ^ (p ^ n - 1) = 1 := by
            have hqeq : p ^ n = (p ^ n - 1) + 1 := by omega
            rw [hqeq, pow_succ] at hrat
            exact mul_right_cancel₀ (div_ne_zero hb_ne hb₀_ne) (by linear_combination hrat)
          calc
            b.1 ^ (p ^ n - 1) = (b.1 / b₀) ^ (p ^ n - 1) * b₀ ^ (p ^ n - 1) := by
              rw [← mul_pow, div_mul_cancel₀ _ hb₀_ne]
            _ = -1 := by rw [hrat1, hb₀_pow, one_mul]
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const]
      have hfilt : (Finset.univ.filter fun x : hermitianTraceZero K p n ↦ ¬ x = 0) =
          Finset.univ.erase 0 := by ext x; simp
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hBcard,
        nsmul_eq_mul, Nat.cast_sub (by omega), hq_char]
      ring
    · simp only [hkeq, ↓reduceIte]
      obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := Kˣ)
      have hord_γ : orderOf γ = (p ^ n) ^ 2 - 1 := by
        have hcard_u : Fintype.card Kˣ = (p ^ n) ^ 2 - 1 := by
          rw [Fintype.card_units, ← Nat.card_eq_fintype_card, hK]
        rw [← hcard_u, ← Nat.card_eq_fintype_card]
        exact orderOf_eq_card_of_forall_mem_zpowers hγ
      let u : Kˣ := γ ^ (p ^ n + 1)
      have hu_fix : (u : K) ^ (p ^ n) = (u : K) := by
        have h1 : (u : K) = (γ : K) ^ (p ^ n + 1) := by simp [u]
        rw [h1]
        exact pow_succ_pow_eq_self_order hK (γ : K)
      have huk_ne1 : (u : K) ^ k ≠ 1 := by
        intro h1
        have hu1 : γ ^ ((p ^ n + 1) * k) = 1 := by
          apply Units.ext
          rw [Units.val_pow_eq_pow_val, pow_mul]
          simpa [u] using h1
        have hdvd := orderOf_dvd_of_pow_eq_one hu1
        rw [hord_γ] at hdvd
        have hlt : (p ^ n + 1) * k < (p ^ n) ^ 2 - 1 := by
          have hklt : k < p ^ n - 1 := by omega
          have hmul : (p ^ n + 1) * k < (p ^ n + 1) * (p ^ n - 1) :=
            Nat.mul_lt_mul_of_pos_left hklt (by omega)
          have hsq : (p ^ n + 1) * (p ^ n - 1) = (p ^ n) ^ 2 - 1 := by
            zify [Nat.one_le_of_lt hq_gt, Nat.one_le_pow 2 (p ^ n) (by omega)]; ring
          omega
        have hle := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hdvd
        omega
      let mulU : hermitianTraceZero K p n ≃ hermitianTraceZero K p n :=
        { toFun := fun b ↦ ⟨(u : K) * b.1, by
            rw [mem_hermitianTraceZero, mul_pow, hu_fix, ← mul_add,
              mem_hermitianTraceZero.mp b.2, mul_zero]⟩
          invFun := fun b ↦ ⟨((u⁻¹ : Kˣ) : K) * b.1, by
            have huinv : ((u⁻¹ : Kˣ) : K) ^ (p ^ n) = ((u⁻¹ : Kˣ) : K) := by
              apply mul_left_cancel₀ u.ne_zero
              have h1 : (u : K) * ((u⁻¹ : Kˣ) : K) = 1 := Units.mul_inv u
              calc
                (u : K) * ((u⁻¹ : Kˣ) : K) ^ (p ^ n)
                  = (u : K) ^ (p ^ n) * ((u⁻¹ : Kˣ) : K) ^ (p ^ n) := by rw [hu_fix]
                _ = ((u : K) * ((u⁻¹ : Kˣ) : K)) ^ (p ^ n) := (mul_pow _ _ _).symm
                _ = 1 := by rw [h1, one_pow]
                _ = (u : K) * ((u⁻¹ : Kˣ) : K) := h1.symm
            rw [mem_hermitianTraceZero, mul_pow, huinv, ← mul_add,
              mem_hermitianTraceZero.mp b.2, mul_zero]⟩
          left_inv := fun b ↦ by ext; simp
          right_inv := fun b ↦ by ext; simp }
      have hinv_sum : (u : K) ^ k * (∑ b : hermitianTraceZero K p n, (b.1 : K) ^ k) =
          ∑ b : hermitianTraceZero K p n, (b.1 : K) ^ k := by
        rw [Finset.mul_sum]
        calc
          ∑ b : hermitianTraceZero K p n, (u : K) ^ k * (b.1 : K) ^ k
            = ∑ b : hermitianTraceZero K p n, ((mulU b).1 : K) ^ k := by
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              simp [mulU, mul_pow]
          _ = ∑ b : hermitianTraceZero K p n, (b.1 : K) ^ k :=
              Fintype.sum_equiv mulU _ _ fun _ ↦ rfl
      have hzero : ((u : K) ^ k - 1) * (∑ b : hermitianTraceZero K p n, (b.1 : K) ^ k) = 0 := by
        linear_combination hinv_sum
      exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr huk_ne1)

/-- Galois trace of powers of `y`: `∑_{b ∈ B} (y + b)^m` equals `1` if `m = q - 1` and `0` if
`m < q - 1`. -/
private theorem sum_translate_pow_y [Finite K] [Fintype (hermitianTraceZero K p n)]
    (hK : Nat.card K = (p ^ n) ^ 2) (m : ℕ) (hm : m ≤ p ^ n - 1) :
    (∑ b : hermitianTraceZero K p n, (y + algebraMap K F b.1) ^ m) =
      if m = p ^ n - 1 then 1 else 0 := by
  classical
  simp_rw [add_pow]
  rw [Finset.sum_comm]
  have hinner : ∀ i ∈ Finset.range (m + 1),
      (∑ b : hermitianTraceZero K p n,
        y ^ i * (algebraMap K F b.1) ^ (m - i) * (m.choose i : F)) =
      y ^ i * (m.choose i : F) *
        algebraMap K F (∑ b : hermitianTraceZero K p n, (b.1 : K) ^ (m - i)) := by
    intro i _
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_pow]
    ring
  rw [Finset.sum_congr rfl hinner]
  have hsum_val : ∀ i ∈ Finset.range (m + 1),
      y ^ i * (m.choose i : F) *
        algebraMap K F (∑ b : hermitianTraceZero K p n, (b.1 : K) ^ (m - i)) =
      if m = p ^ n - 1 ∧ i = 0 then 1 else 0 := by
    intro i hi
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [sum_pow_hermitianTraceZero hK (m - i) (by omega)]
    by_cases hcond : m - i = p ^ n - 1
    · have hm_eq : m = p ^ n - 1 := by omega
      have hi0 : i = 0 := by omega
      simp [hm_eq, hi0]
    · have hnot : ¬ (m = p ^ n - 1 ∧ i = 0) := by rintro ⟨rfl, rfl⟩; exact hcond (by omega)
      simp [hcond, hnot]
  rw [Finset.sum_congr rfl hsum_val]
  by_cases hmeq : m = p ^ n - 1
  · subst hmeq
    simp [Finset.mem_range]
  · simp [hmeq]

/-- A rational function `r : RatFunc K` that lies in `Q.integers` for every finite place
`Q ≠ Place.infty K` is a polynomial (`r = algebraMap K[X] (RatFunc K) r.num`). -/
private theorem ratFunc_mem_polynomial_of_forall_finite_integers {r : RatFunc K}
    (hr : ∀ Q : Place K (RatFunc K), Q ≠ Place.infty K → r ∈ Q.integers) :
    ∃ f : K[X], algebraMap K[X] (RatFunc K) f = r := by
  refine ⟨r.num, ?_⟩
  have hden1 : r.denom = 1 := by
    by_contra hne1
    have hnotu : ¬ IsUnit r.denom := by
      intro hu
      exact hne1 (Polynomial.eq_one_of_monic_natDegree_zero r.monic_denom
        (Polynomial.natDegree_eq_zero_of_isUnit hu))
    obtain ⟨g, hg_irr, hg_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnotu r.denom_ne_zero
    let Q := Place.adicOfIrreducible hg_irr
    have hQ_ne : Q ≠ Place.infty K := Place.adicOfIrreducible_ne_infty hg_irr
    have hQ_ord : 0 ≤ Q.ord r := Q.mem_integers_iff_ord_nonneg.mp (hr Q hQ_ne)
    have hnum_not_dvd : ¬ g ∣ r.num := by
      intro hdvd_n
      have hcop := RatFunc.isCoprime_num_denom r
      exact hg_irr.not_isUnit (hcop.isUnit_of_dvd' hdvd_n hg_dvd)
    by_cases hr0 : r = 0
    · rw [hr0, RatFunc.denom_zero] at hne1
      exact hne1 rfl
    · have hnum_ne : r.num ≠ 0 := by
        intro hn0
        apply hr0
        rw [← RatFunc.num_div_denom r, hn0, map_zero, zero_div]
      have hord_div : Q.ord r =
          Q.ord (algebraMap K[X] (RatFunc K) r.num) -
            Q.ord (algebraMap K[X] (RatFunc K) r.denom) := by
        conv_lhs => rw [← RatFunc.num_div_denom r]
        exact Q.ord_div (RatFunc.algebraMap_ne_zero hnum_ne)
          (RatFunc.algebraMap_ne_zero r.denom_ne_zero)
      rw [Place.ord_adicOfIrreducible_algebraMap,
        Place.ord_adicOfIrreducible_algebraMap] at hord_div
      have hm_num : multiplicity g r.num = 0 := multiplicity_eq_zero_of_not_dvd hnum_not_dvd
      have hm_den : 1 ≤ multiplicity g r.denom := by
        have hfin : FiniteMultiplicity g r.denom :=
          FiniteMultiplicity.of_prime_left hg_irr.prime r.denom_ne_zero
        exact Nat.pos_of_ne_zero ((multiplicity_ne_zero hfin).mpr hg_dvd)
      omega
  conv_rhs => rw [← RatFunc.num_div_denom r]
  rw [hden1, map_one, div_one]

/-- Every element of `F` with no poles outside `P_∞` is a `K[x]`-linear combination of
`1, y, …, y^{q-1}`. -/
private theorem exists_poly_coeff_of_regular_outside_infty [Finite K]
    (hK : Nat.card K = (p ^ n) ^ 2) (h : IsHermitianCoordinates K (p ^ n) x y)
    {z : F} (hz : ∀ P : Place K F, P ≠ poleAtInfinity h
      ((Nat.one_lt_pow_iff two_ne_zero).mp (hK ▸ Finite.one_lt_card)) → 0 ≤ P.ord z) :
    ∃ coeff : Fin (p ^ n) → K[X],
      z = ∑ j : Fin (p ^ n), Polynomial.aeval x (coeff j) * y ^ j.1 := by
  classical
  have : Fintype (hermitianTraceZero K p n) := Fintype.ofFinite _
  have hq : 1 < p ^ n := (Nat.one_lt_pow_iff two_ne_zero).mp (hK ▸ Finite.one_lt_card)
  set P₀ := poleAtInfinity h hq
  have hP₀ := poleAtInfinity_spec h hq
  have hF := h.isFunctionField
  have := h.finiteDimensional_adjoin_x
  -- Express `z` in the power basis `1, y, …, y^{q-1}` over `K(x)`.
  let pb : PowerBasis K⟮x⟯ F :=
    PowerBasis.ofAdjoinSimpleEqTop h.isIntegral_adjoin_x h.adjoin_adjoin_eq_top
  have hpb_gen : pb.gen = y :=
    PowerBasis.ofAdjoinSimpleEqTop_gen h.isIntegral_adjoin_x h.adjoin_adjoin_eq_top
  have hpb_dim : pb.dim = p ^ n := by
    rw [← pb.finrank, h.finrank_adjoin_x hq]
  let c : Fin (p ^ n) → K⟮x⟯ := fun j ↦ pb.basis.repr z ⟨j.1, hpb_dim.symm ▸ j.2⟩
  have hz_eq : z = ∑ j : Fin (p ^ n), algebraMap K⟮x⟯ F (c j) * y ^ j.1 := by
    have hsum := pb.basis.sum_repr z
    rw [← hsum]
    refine Fintype.sum_equiv (finCongr hpb_dim)
      (fun j : Fin pb.dim ↦ (pb.basis.repr z) j • pb.basis j)
      (fun j : Fin (p ^ n) ↦ algebraMap K⟮x⟯ F (c j) * y ^ j.1) fun j ↦ ?_
    simp only [c, pb.basis_eq_pow, hpb_gen, Algebra.smul_def, finCongr_apply, Fin.val_cast,
      Fin.eta]
  -- Prove by downward induction on `m` that `c j` comes from `K[X]` for all `j ≥ q - k`.
  let eRat : K⟮x⟯ ≃ₐ[K] RatFunc K := (RatFunc.algEquivOfTranscendental x h.transcendental_x).symm
  have heRat_poly : ∀ f : K[X],
      algebraMap K⟮x⟯ F (eRat.symm (algebraMap K[X] (RatFunc K) f)) = Polynomial.aeval x f := by
    intro f
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | monomial k a =>
      have hX : algebraMap K⟮x⟯ F (eRat.symm (algebraMap K[X] (RatFunc K) Polynomial.X)) = x := by
        change algebraMap K⟮x⟯ F
          (RatFunc.algEquivOfTranscendental x h.transcendental_x RatFunc.X) = x
        simp [RatFunc.algEquivOfTranscendental_X]
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, hX]
      have hC : algebraMap K⟮x⟯ F (eRat.symm (algebraMap K[X] (RatFunc K) (Polynomial.C a))) =
          algebraMap K F a := by
        change algebraMap K⟮x⟯ F
          (RatFunc.algEquivOfTranscendental x h.transcendental_x (algebraMap K (RatFunc K) a)) =
          algebraMap K F a
        rw [AlgEquiv.commutes]
        rfl
      rw [hC]
  have hpoly : ∀ k ≤ p ^ n, ∀ j : Fin (p ^ n), p ^ n - k ≤ j.1 →
      ∃ f : K[X], algebraMap K⟮x⟯ F (c j) = Polynomial.aeval x f := by
    intro k
    induction k with
    | zero => intro _ j hj; omega
    | succ k ih =>
      intro hk j hj
      by_cases hgt : p ^ n - k ≤ j.1
      · exact ih (by omega) j hgt
      · have hj_eq : j.1 = p ^ n - (k + 1) := by omega
        -- Subtract higher-degree terms `j' > j`, which are already in `K[x][y]`.
        let tail : F :=
          ∑ j' ∈ Finset.univ.filter (fun j' : Fin (p ^ n) ↦ j.1 < j'.1),
            algebraMap K⟮x⟯ F (c j') * y ^ j'.1
        let g : F := z - tail
        have htail_reg : ∀ P : Place K F, P ≠ P₀ → tail ∈ P.integers := by
          intro P hne
          refine sum_mem fun j' hj' ↦ ?_
          have hlt : j.1 < j'.1 := (Finset.mem_filter.mp hj').2
          obtain ⟨f', hf'⟩ := ih (by omega) j' (by omega)
          rw [hf']
          have hxP : x ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (hP₀.2.2.2 P hne).1
          have hyP : y ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (hP₀.2.2.2 P hne).2
          have hfP : Polynomial.aeval x f' ∈ P.integers := by
            clear hf'
            induction f' using Polynomial.induction_on' with
            | add a b iha ihb => rw [map_add]; exact add_mem iha ihb
            | monomial d a =>
              rw [Polynomial.aeval_monomial]
              exact mul_mem (P.algebraMap_mem_integers a) (pow_mem hxP d)
          exact mul_mem hfP (pow_mem hyP j'.1)
        have hg_reg : ∀ P : Place K F, P ≠ P₀ → g ∈ P.integers := by
          intro P hne
          exact sub_mem (P.mem_integers_iff_ord_nonneg.mpr (hz P hne)) (htail_reg P hne)
        have hg_eq : g = ∑ j' ∈ Finset.univ.filter (fun j' : Fin (p ^ n) ↦ j'.1 ≤ j.1),
            algebraMap K⟮x⟯ F (c j') * y ^ j'.1 := by
          dsimp only [g, tail]
          rw [hz_eq, sub_eq_iff_eq_add,
            ← Finset.sum_filter_add_sum_filter_not _ (fun j' : Fin (p ^ n) ↦ j'.1 ≤ j.1)]
          congr 1
          refine Finset.sum_congr (by ext j'; simp [not_le]) fun _ _ ↦ rfl
        -- Compute Galois trace of `g * y ^ (q - 1 - j)` over `B`.
        let w : F := g * y ^ (p ^ n - 1 - j.1)
        have htrace : (∑ b : hermitianTraceZero K p n,
            h.translation hq (pow_sq_eq_self_of_natCard hK 0)
              (by simpa [zero_pow (Nat.succ_ne_zero _)] using mem_hermitianTraceZero.mp b.2) w) =
            algebraMap K⟮x⟯ F (c j) := by
          have hfix : ∀ (b : hermitianTraceZero K p n) (u : K⟮x⟯),
              h.translation hq (pow_sq_eq_self_of_natCard hK 0)
                (by simpa [zero_pow (Nat.succ_ne_zero _)] using mem_hermitianTraceZero.mp b.2)
                (algebraMap K⟮x⟯ F u) =
              algebraMap K⟮x⟯ F u := by
            intro b u
            let τ := h.translation hq (pow_sq_eq_self_of_natCard hK 0)
              (by simpa [zero_pow (Nat.succ_ne_zero _)] using mem_hermitianTraceZero.mp b.2)
            have hx_fix : τ x = x := by simp [τ]
            let E : IntermediateField K F :=
              { carrier := {v : F | τ v = v}
                mul_mem' := fun ha hb ↦ by
                  change τ _ = _; rw [map_mul]; exact congrArg₂ (· * ·) ha hb
                one_mem' := map_one τ
                add_mem' := fun ha hb ↦ by
                  change τ _ = _; rw [map_add]; exact congrArg₂ (· + ·) ha hb
                zero_mem' := map_zero τ
                algebraMap_mem' := fun r ↦ AlgEquiv.commutes τ r
                inv_mem' := fun a ha ↦ by
                  change τ a⁻¹ = a⁻¹; rw [map_inv₀]; exact congrArg Inv.inv ha }
            have hle : K⟮x⟯ ≤ E := by
              rw [IntermediateField.adjoin_le_iff]
              rintro v hv
              rw [Set.mem_singleton_iff.mp hv]
              exact hx_fix
            exact hle u.2
          have hw_exp : ∀ b : hermitianTraceZero K p n,
              h.translation hq (pow_sq_eq_self_of_natCard hK 0)
                (by simpa [zero_pow (Nat.succ_ne_zero _)] using mem_hermitianTraceZero.mp b.2) w =
              ∑ j' ∈ Finset.univ.filter (fun j' : Fin (p ^ n) ↦ j'.1 ≤ j.1),
                algebraMap K⟮x⟯ F (c j') * (y + algebraMap K F b.1) ^ (j'.1 +
                  (p ^ n - 1 - j.1)) := by
            intro b
            have hty : h.translation hq (pow_sq_eq_self_of_natCard hK 0)
                (by simpa [zero_pow (Nat.succ_ne_zero _)] using mem_hermitianTraceZero.mp b.2) y =
                y + algebraMap K F b.1 := by
              simp [zero_pow (expChar_pow_pos K p n).ne']
            dsimp only [w]
            rw [hg_eq, Finset.sum_mul, map_sum]
            refine Finset.sum_congr rfl fun j' _ ↦ ?_
            rw [mul_assoc, ← pow_add, map_mul, map_pow, hfix b (c j'), hty]
          simp_rw [hw_exp]
          rw [Finset.sum_comm]
          have hterm : ∀ j' ∈ Finset.univ.filter (fun j' : Fin (p ^ n) ↦ j'.1 ≤ j.1),
              (∑ b : hermitianTraceZero K p n,
                algebraMap K⟮x⟯ F (c j') *
                  (y + algebraMap K F b.1) ^ (j'.1 + (p ^ n - 1 - j.1))) =
              if j' = j then algebraMap K⟮x⟯ F (c j) else 0 := by
            intro j' hj'
            have hle : j'.1 ≤ j.1 := (Finset.mem_filter.mp hj').2
            rw [← Finset.mul_sum, sum_translate_pow_y hK (j'.1 + (p ^ n - 1 - j.1)) (by omega)]
            by_cases hje : j' = j
            · subst hje
              have h1 : j'.1 + (p ^ n - 1 - j'.1) = p ^ n - 1 := by omega
              simp [h1]
            · have hne : j'.1 + (p ^ n - 1 - j.1) ≠ p ^ n - 1 := by
                intro heq; exact hje (Fin.ext (by omega))
              simp [hje, hne]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
          simp
        -- Show `c j` has no finite poles in `RatFunc K`.
        have hcj_reg : ∀ P : Place K F, P ≠ P₀ → algebraMap K⟮x⟯ F (c j) ∈ P.integers := by
          intro P hne
          rw [← htrace]
          refine sum_mem fun b _ ↦ ?_
          let τ := h.translation hq (pow_sq_eq_self_of_natCard hK 0)
            (by simpa [zero_pow (Nat.succ_ne_zero _)] using mem_hermitianTraceZero.mp b.2)
          have hτ_ne : τ⁻¹ • P ≠ P₀ := by
            intro hP0
            apply hne
            have hPx : (τ⁻¹ • P).ord x < 0 := hP0 ▸ (by rw [hP₀.1]; omega)
            rw [Place.ord_smul, AlgEquiv.aut_inv, AlgEquiv.symm_symm] at hPx
            have hτx : τ x = x := by simp [τ]
            rw [hτx] at hPx
            exact (existsUnique_pole_x h hq).choose_spec.2 P hPx
          have hw_mem : w ∈ (τ⁻¹ • P).integers :=
            mul_mem (hg_reg (τ⁻¹ • P) hτ_ne)
              (pow_mem ((τ⁻¹ • P).mem_integers_iff_ord_nonneg.mpr (hP₀.2.2.2 (τ⁻¹ • P) hτ_ne).2) _)
          rw [Place.mem_integers_smul_iff, AlgEquiv.aut_inv, AlgEquiv.symm_symm] at hw_mem
          exact hw_mem
        -- Transport regularity of `c j` to `RatFunc K` via `ratFuncAlgebraOfTranscendental`.
        let : Algebra (RatFunc K) F := ratFuncAlgebraOfTranscendental h.transcendental_x
        have : IsScalarTower K (RatFunc K) F :=
          isScalarTower_ratFuncAlgebraOfTranscendental h.transcendental_x
        have : FiniteDimensional (RatFunc K) F :=
          finiteDimensional_ratFuncAlgebraOfTranscendental h.transcendental_x
        have hr_map : algebraMap (RatFunc K) F (eRat (c j)) = algebraMap K⟮x⟯ F (c j) := by
          have h1 := algebraMap_ratFuncAlgebraOfTranscendental_apply h.transcendental_x (eRat (c j))
          change algebraMap (RatFunc K) F (eRat (c j)) = _ at h1
          rw [h1]
          change (RatFunc.algEquivOfTranscendental x h.transcendental_x (eRat (c j)) : F) =
            (c j : F)
          have h2 : RatFunc.algEquivOfTranscendental x h.transcendental_x (eRat (c j)) = c j :=
            (RatFunc.algEquivOfTranscendental x h.transcendental_x).apply_symm_apply (c j)
          rw [h2]
        have hr_int : ∀ Q : Place K (RatFunc K), Q ≠ Place.infty K → eRat (c j) ∈ Q.integers := by
          intro Q hQ
          obtain ⟨P, hP⟩ := Place.restrict_surjective_of_finiteDimensional
            (k := K) (k' := K) (F := RatFunc K) (F' := F) (IsFunctionField.ratFunc K) hF Q
          have hP_ne : P ≠ P₀ := by
            intro hP0
            apply hQ
            have hxQ : (RatFunc.X : RatFunc K) ∉ Q.integers := by
              rw [← hP, Place.mem_integers_restrict_iff,
                algebraMap_ratFuncAlgebraOfTranscendental_X, hP0, Place.mem_integers_iff_ord_nonneg,
                hP₀.1]
              omega
            exact Place.X_notMem_integers_iff_eq_infty.mp hxQ
          rw [← hP, Place.mem_integers_restrict_iff, hr_map]
          exact hcj_reg P hP_ne
        obtain ⟨f, hf⟩ := ratFunc_mem_polynomial_of_forall_finite_integers hr_int
        refine ⟨f, ?_⟩
        rw [← heRat_poly f, hf, AlgEquiv.symm_apply_apply]
  choose coeff hcoeff using fun j : Fin (p ^ n) ↦ hpoly (p ^ n) le_rfl j (by omega)
  refine ⟨coeff, ?_⟩
  rw [hz_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hcoeff j]

/-- Order of `aeval x f * y ^ j` at `P_∞`: `-(f.natDegree * q + j * (q + 1))` for `f ≠ 0`. -/
private theorem ord_poleAtInfinity_aeval_mul_pow_y {q : ℕ}
    (h : IsHermitianCoordinates K q x y) (hq : 1 < q) {f : K[X]} (hf : f ≠ 0) (j : ℕ) :
    (poleAtInfinity h hq).ord (Polynomial.aeval x f * y ^ j) =
      -((f.natDegree : ℤ) * q + (j : ℤ) * (q + 1)) := by
  set P₀ := poleAtInfinity h hq
  have hP₀ := poleAtInfinity_spec h hq
  have hx0 : x ≠ 0 := h.transcendental_x.ne_zero
  have hy0 : y ≠ 0 := h.transcendental_y.ne_zero
  have hterm_ord : ∀ d : ℕ, f.coeff d ≠ 0 →
      P₀.ord (algebraMap K F (f.coeff d) * x ^ d) = -(d : ℤ) * q := by
    intro d hd
    rw [P₀.ord_mul (by simpa using hd) (pow_ne_zero d hx0),
      P₀.ord_pow, hP₀.1, P₀.ord_algebraMap (f.coeff d)]
    ring
  have haeval_eq : Polynomial.aeval x f =
      ∑ d ∈ f.support, algebraMap K F (f.coeff d) * x ^ d := by
    rw [Polynomial.aeval_eq_sum_range]
    simp_rw [Algebra.smul_def]
    symm
    refine Finset.sum_subset (fun d hd ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp d hd))) ?_
    intro d _ hd
    simp [Polynomial.notMem_support_iff.mp hd]
  have hlead_mem : f.natDegree ∈ f.support := Polynomial.natDegree_mem_support_of_ne_zero hf
  have hlead_ne : algebraMap K F (f.coeff f.natDegree) * x ^ f.natDegree ≠ 0 :=
    mul_ne_zero (by simpa using Polynomial.leadingCoeff_ne_zero.mpr hf) (pow_ne_zero _ hx0)
  have hstrict : ∀ d ∈ f.support, d ≠ f.natDegree →
      P₀.ord (algebraMap K F (f.coeff f.natDegree) * x ^ f.natDegree) <
        P₀.ord (algebraMap K F (f.coeff d) * x ^ d) := by
    intro d hd hne
    have hlt : d < f.natDegree :=
      lt_of_le_of_ne (Polynomial.le_natDegree_of_mem_supp d hd) hne
    rw [hterm_ord f.natDegree (Polynomial.leadingCoeff_ne_zero.mpr hf),
      hterm_ord d (Polynomial.mem_support_iff.mp hd)]
    nlinarith
  have haeval_ne : Polynomial.aeval x f ≠ 0 := by
    rw [haeval_eq]
    exact P₀.sum_ne_zero_of_forall_ord_lt hlead_mem hlead_ne hstrict
  have haeval_ord : P₀.ord (Polynomial.aeval x f) = -(f.natDegree : ℤ) * q := by
    rw [haeval_eq, P₀.ord_sum_eq_of_forall_lt hlead_mem hlead_ne hstrict,
      hterm_ord f.natDegree (Polynomial.leadingCoeff_ne_zero.mpr hf)]
  rw [P₀.ord_mul haeval_ne (pow_ne_zero j hy0), haeval_ord, P₀.ord_pow, hP₀.2.1]
  ring

/-- Every `f ∈ F` regular outside `P_∞` with `P_∞.ord f ≥ -(q + 1)` has the linear form
`c y + d x + γ` (and `c = 0` when `P_∞.ord f ≥ -q`). -/
private theorem regular_outside_infty_linear [Finite K] (hK : Nat.card K = (p ^ n) ^ 2)
    (h : IsHermitianCoordinates K (p ^ n) x y) {z : F}
    (hreg : ∀ P : Place K F, P ≠ poleAtInfinity h
      ((Nat.one_lt_pow_iff two_ne_zero).mp (hK ▸ Finite.one_lt_card)) → 0 ≤ P.ord z)
    (hord : -((p ^ n : ℤ) + 1) ≤ (poleAtInfinity h
      ((Nat.one_lt_pow_iff two_ne_zero).mp (hK ▸ Finite.one_lt_card))).ord z) :
    ∃ c d γ : K, z = algebraMap K F c * y + algebraMap K F d * x + algebraMap K F γ ∧
      (-((p ^ n : ℤ)) ≤ (poleAtInfinity h
        ((Nat.one_lt_pow_iff two_ne_zero).mp (hK ▸ Finite.one_lt_card))).ord z → c = 0) := by
  classical
  have hq : 1 < p ^ n := (Nat.one_lt_pow_iff two_ne_zero).mp (hK ▸ Finite.one_lt_card)
  set P₀ := poleAtInfinity h hq
  obtain ⟨coeff, hz⟩ := exists_poly_coeff_of_regular_outside_infty hK h hreg
  let S : Finset (Fin (p ^ n)) := Finset.univ.filter fun j ↦ coeff j ≠ 0
  have hord_inj : ∀ j₁ ∈ S, ∀ j₂ ∈ S, j₁ ≠ j₂ →
      P₀.ord (Polynomial.aeval x (coeff j₁) * y ^ j₁.1) ≠
        P₀.ord (Polynomial.aeval x (coeff j₂) * y ^ j₂.1) := by
    intro j₁ h1 j₂ h2 hne heq
    rw [ord_poleAtInfinity_aeval_mul_pow_y h hq (Finset.mem_filter.mp h1).2 j₁.1,
      ord_poleAtInfinity_aeval_mul_pow_y h hq (Finset.mem_filter.mp h2).2 j₂.1] at heq
    have hnat : (coeff j₁).natDegree * (p ^ n) + j₁.1 * (p ^ n + 1) =
        (coeff j₂).natDegree * (p ^ n) + j₂.1 * (p ^ n + 1) := by
      zify
      rw [Nat.cast_pow] at heq
      linear_combination -heq
    have hmod := congrArg (· % (p ^ n)) hnat
    have h1m : ((coeff j₁).natDegree * (p ^ n) + j₁.1 * (p ^ n + 1)) % (p ^ n) = j₁.1 := by
      have : (coeff j₁).natDegree * (p ^ n) + j₁.1 * (p ^ n + 1) =
          j₁.1 + ((coeff j₁).natDegree + j₁.1) * (p ^ n) := by ring
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j₁.2]
    have h2m : ((coeff j₂).natDegree * (p ^ n) + j₂.1 * (p ^ n + 1)) % (p ^ n) = j₂.1 := by
      have : (coeff j₂).natDegree * (p ^ n) + j₂.1 * (p ^ n + 1) =
          j₂.1 + ((coeff j₂).natDegree + j₂.1) * (p ^ n) := by ring
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j₂.2]
    rw [h1m, h2m] at hmod
    exact hne (Fin.ext hmod)
  have hord_le_every : ∀ j ∈ S, P₀.ord z ≤ P₀.ord (Polynomial.aeval x (coeff j) * y ^ j.1) := by
    intro j hj
    have hmin_ex : ∃ j₀ ∈ S, ∀ j' ∈ S,
        P₀.ord (Polynomial.aeval x (coeff j₀) * y ^ j₀.1) ≤
          P₀.ord (Polynomial.aeval x (coeff j') * y ^ j'.1) :=
      Finset.exists_min_image S (fun i ↦ P₀.ord (Polynomial.aeval x (coeff i) * y ^ i.1)) ⟨j, hj⟩
    obtain ⟨j₀, hj₀, hle⟩ := hmin_ex
    have hzS : z = ∑ i ∈ S, Polynomial.aeval x (coeff i) * y ^ i.1 := by
      rw [hz]
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
      have h0 : coeff i = 0 := by simpa [S] using hi
      simp [h0]
    have hstrict : ∀ i ∈ S, i ≠ j₀ →
        P₀.ord (Polynomial.aeval x (coeff j₀) * y ^ j₀.1) <
          P₀.ord (Polynomial.aeval x (coeff i) * y ^ i.1) := fun i hi hne ↦
      lt_of_le_of_ne (hle i hi) (hord_inj j₀ hj₀ i hi hne.symm)
    have hne0 : Polynomial.aeval x (coeff j₀) * y ^ j₀.1 ≠ 0 := by
      have hf := (Finset.mem_filter.mp hj₀).2
      have haev : Polynomial.aeval x (coeff j₀) ≠ 0 := fun h0 ↦
        h.transcendental_x ⟨coeff j₀, hf, h0⟩
      exact mul_ne_zero haev (pow_ne_zero _ h.transcendental_y.ne_zero)
    rw [hzS, P₀.ord_sum_eq_of_forall_lt hj₀ hne0 hstrict]
    exact hle j hj
  have hbound : ∀ j : Fin (p ^ n), coeff j ≠ 0 →
      (coeff j).natDegree * (p ^ n) + j.1 * (p ^ n + 1) ≤ p ^ n + 1 := by
    intro j hj
    have h1 := hord_le_every j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
    rw [ord_poleAtInfinity_aeval_mul_pow_y h hq hj j.1] at h1
    zify
    rw [Nat.cast_pow] at h1
    linarith
  have hj_ge2 : ∀ j : Fin (p ^ n), 2 ≤ j.1 → coeff j = 0 := by
    intro j hj2
    by_contra hjne
    have hb := hbound j hjne
    nlinarith
  let j0 : Fin (p ^ n) := ⟨0, by omega⟩
  let j1 : Fin (p ^ n) := ⟨1, hq⟩
  have hdeg0 : (coeff j0).natDegree ≤ 1 := by
    by_cases h0 : coeff j0 = 0
    · simp [h0]
    · have hb := hbound j0 h0
      dsimp only [j0] at hb
      nlinarith
  have hdeg1 : (coeff j1).natDegree = 0 := by
    by_cases h1 : coeff j1 = 0
    · simp [h1]
    · have hb := hbound j1 h1
      dsimp only [j1] at hb
      nlinarith
  have hcoeff0 : Polynomial.aeval x (coeff j0) =
      algebraMap K F ((coeff j0).coeff 1) * x + algebraMap K F ((coeff j0).coeff 0) := by
    have hsplit := Polynomial.eq_X_add_C_of_degree_le_one
      (Polynomial.degree_le_of_natDegree_le hdeg0)
    conv_lhs => rw [hsplit]
    simp [Polynomial.aeval_add, Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X]
  have hcoeff1 : Polynomial.aeval x (coeff j1) = algebraMap K F ((coeff j1).coeff 0) := by
    conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg1]
    rw [Polynomial.aeval_C]
  refine ⟨(coeff j1).coeff 0, (coeff j0).coeff 1, (coeff j0).coeff 0, ?_, ?_⟩
  · have hsum2 : z =
    Polynomial.aeval x (coeff j0) * y ^ 0 + Polynomial.aeval x (coeff j1) * y ^ 1 := by
      rw [hz]
      have hpair : ({j0, j1} : Finset (Fin (p ^ n))) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hpair]
      · rw [Finset.sum_pair (by intro heq; exact Nat.zero_ne_one (congrArg Fin.val heq))]
      · intro j _ hj
        have h2 : 2 ≤ j.1 := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          have hne0 : j.1 ≠ 0 := fun h0 ↦ hj.1 (Fin.ext h0)
          have hne1 : j.1 ≠ 1 := fun h1 ↦ hj.2 (Fin.ext h1)
          omega
        simp [hj_ge2 j h2]
    rw [hsum2, hcoeff0, hcoeff1, pow_zero, mul_one, pow_one]
    ring
  · intro hord_q
    by_contra hc1
    have hne1 : coeff j1 ≠ 0 := by
      intro h0
      rw [h0, Polynomial.coeff_zero] at hc1
      exact hc1 rfl
    have h1 := hord_le_every j1 (Finset.mem_filter.mpr ⟨Finset.mem_univ j1, hne1⟩)
    rw [ord_poleAtInfinity_aeval_mul_pow_y h hq hne1 1, Nat.cast_one] at h1
    have hord_q' : -((p ^ n : ℕ) : ℤ) ≤ P₀.ord z := by simpa [Nat.cast_pow] using hord_q
    have hle : ((coeff j1).natDegree : ℤ) * ((p ^ n : ℕ) : ℤ) + 1 * (((p ^ n : ℕ) : ℤ) + 1) ≤
        ((p ^ n : ℕ) : ℤ) := by
      linarith
    have hnn : (0 : ℤ) ≤ ((coeff j1).natDegree : ℤ) * ((p ^ n : ℕ) : ℤ) := by positivity
    linarith

/-- `H(P_∞)` is literally the stabilizer (decomposition group) of the unique pole `P_∞` of `x`
inside `Aut_K(F)` (`paper.md` L34–41). -/
theorem stabilizer_poleAtInfinity_eq_decomposition [Finite K] (hK : Nat.card K = (p ^ n) ^ 2)
    (h : IsHermitianCoordinates K (p ^ n) x y) :
    MulAction.stabilizer (F ≃ₐ[K] F)
        (poleAtInfinity h ((Nat.one_lt_pow_iff two_ne_zero).mp (hK ▸ Finite.one_lt_card))) =
      hermitianDecompositionGroup K p n hK x y := by
  have hq : 1 < p ^ n := (Nat.one_lt_pow_iff two_ne_zero).mp (hK ▸ Finite.one_lt_card)
  set P₀ := poleAtInfinity h hq
  have hP₀ := poleAtInfinity_spec h hq
  ext σ
  constructor
  · intro hstab
    have hfix : σ • P₀ = P₀ := hstab
    have hfix_inv : σ⁻¹ • P₀ = P₀ := by
      calc σ⁻¹ • P₀ = σ⁻¹ • (σ • P₀) := by rw [hfix]
        _ = P₀ := inv_smul_smul σ P₀
    have hreg_x : ∀ P : Place K F, P ≠ P₀ → 0 ≤ P.ord (σ x) := by
      intro P hne
      have h1 : P.ord (σ x) = (σ⁻¹ • P).ord x := by
        rw [Place.ord_smul, AlgEquiv.aut_inv, AlgEquiv.symm_symm]
      rw [h1]
      have hne' : σ⁻¹ • P ≠ P₀ := by
        intro h0
        apply hne
        calc P = σ • (σ⁻¹ • P) := (smul_inv_smul σ P).symm
          _ = P₀ := by rw [h0, hfix]
      exact (hP₀.2.2.2 (σ⁻¹ • P) hne').1
    have hreg_y : ∀ P : Place K F, P ≠ P₀ → 0 ≤ P.ord (σ y) := by
      intro P hne
      have h1 : P.ord (σ y) = (σ⁻¹ • P).ord y := by
        rw [Place.ord_smul, AlgEquiv.aut_inv, AlgEquiv.symm_symm]
      rw [h1]
      have hne' : σ⁻¹ • P ≠ P₀ := by
        intro h0
        apply hne
        calc P = σ • (σ⁻¹ • P) := (smul_inv_smul σ P).symm
          _ = P₀ := by rw [h0, hfix]
      exact (hP₀.2.2.2 (σ⁻¹ • P) hne').2
    have hord_σx : P₀.ord (σ x) = -((p ^ n : ℕ) : ℤ) := by
      have := Place.ord_smul_apply (σ := σ) (P := P₀) x
      rw [hfix, hP₀.1] at this
      exact this
    have hord_σy : P₀.ord (σ y) = -(((p ^ n : ℕ) : ℤ) + 1) := by
      have := Place.ord_smul_apply (σ := σ) (P := P₀) y
      rw [hfix, hP₀.2.1] at this
      exact this
    obtain ⟨cx, α, β, hσx, hcx0⟩ :=
      regular_outside_infty_linear hK h hreg_x (by rw [hord_σx]; push_cast; omega)
    have hcx : cx = 0 := hcx0 (by rw [hord_σx]; push_cast; omega)
    rw [hcx, map_zero, zero_mul, zero_add] at hσx
    obtain ⟨c, d, γ, hσy, _⟩ :=
      regular_outside_infty_linear hK h hreg_y (by rw [hord_σy]; push_cast; omega)
    have hα_ne : α ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_mul, zero_add] at hσx
      have hord0 : 0 ≤ P₀.ord (algebraMap K F β) :=
        P₀.mem_integers_iff_ord_nonneg.mp (P₀.algebraMap_mem_integers β)
      rw [← hσx, hord_σx] at hord0
      have hq_pos : (0 : ℤ) < ((p ^ n : ℕ) : ℤ) := by exact_mod_cast (expChar_pow_pos K p n)
      omega
    -- Substitute `σ x` and `σ y` into `(σ y)^q + σ y = (σ x)^{q+1}` and compare `K[x]`-coeffs.
    have heq_σ : (σ y) ^ (p ^ n) + σ y = (σ x) ^ (p ^ n + 1) := by
      rw [← map_pow, ← map_add, h.equation, map_pow]
    have : ExpChar F p := expChar_of_injective_algebraMap (algebraMap K F).injective p
    have hyq : y ^ (p ^ n) = x ^ (p ^ n + 1) - y := by linear_combination h.equation
    have hexp :
        algebraMap K F (c - c ^ (p ^ n)) * y +
        Polynomial.aeval x
          (Polynomial.C (c ^ (p ^ n) - α ^ (p ^ n + 1)) * Polynomial.X ^ (p ^ n + 1) +
           Polynomial.C (d ^ (p ^ n) - α ^ (p ^ n) * β) * Polynomial.X ^ (p ^ n) +
           Polynomial.C (d - α * β ^ (p ^ n)) * Polynomial.X ^ 1 +
           Polynomial.C (γ ^ (p ^ n) + γ - β ^ (p ^ n + 1))) = 0 := by
      rw [hσx, hσy] at heq_σ
      simp only [add_pow_expChar_pow, mul_pow, pow_succ, hyq] at heq_σ
      simp only [map_add, map_mul, map_pow, map_sub, Polynomial.aeval_C, Polynomial.aeval_X,
        pow_one]
      linear_combination heq_σ
    -- Since `y ∉ K(x)` (`[F : K(x)] = q > 1`), the `y`-coefficient and the `K[x]`-term both vanish.
    have hc_sub : c - c ^ (p ^ n) = 0 := by
      by_contra hne
      let P_poly : K[X] :=
        Polynomial.C (c ^ (p ^ n) - α ^ (p ^ n + 1)) * Polynomial.X ^ (p ^ n + 1) +
        Polynomial.C (d ^ (p ^ n) - α ^ (p ^ n) * β) * Polynomial.X ^ (p ^ n) +
        Polynomial.C (d - α * β ^ (p ^ n)) * Polynomial.X ^ 1 +
        Polynomial.C (γ ^ (p ^ n) + γ - β ^ (p ^ n + 1))
      have hy_in : y ∈ K⟮x⟯ := by
        have h1 : y = algebraMap K F (-(c - c ^ (p ^ n))⁻¹) * Polynomial.aeval x P_poly := by
          apply mul_left_cancel₀ ((map_ne_zero (algebraMap K F)).mpr hne)
          rw [← mul_assoc, ← map_mul, mul_neg, mul_inv_cancel₀ hne, map_neg, map_one, neg_one_mul]
          linear_combination hexp
        rw [h1]
        refine mul_mem (K⟮x⟯.algebraMap_mem _) ?_
        induction P_poly using Polynomial.induction_on' with
        | add a b iha ihb => rw [map_add]; exact add_mem iha ihb
        | monomial k a =>
          rw [Polynomial.aeval_monomial]
          exact mul_mem (K⟮x⟯.algebraMap_mem a)
            (pow_mem (IntermediateField.mem_adjoin_simple_self K x) k)
      have htop : K⟮x⟯ = ⊤ := by
        rw [eq_top_iff, ← h.adjoin_eq_top, IntermediateField.adjoin_le_iff]
        rintro z (hz | hz)
        · rw [Set.mem_singleton_iff.mp hz]
          exact IntermediateField.mem_adjoin_simple_self K x
        · rw [Set.mem_singleton_iff.mp hz]
          exact hy_in
      have hrank1 : Module.finrank K⟮x⟯ F = 1 := by
        let e : (⊤ : IntermediateField K F) ≃ₗ[(⊤ : IntermediateField K F)] F :=
          { toFun := Subtype.val
            invFun := fun v ↦ ⟨v, trivial⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        have htop_rk : Module.finrank (⊤ : IntermediateField K F) F = 1 := by
          rw [← e.finrank_eq, Module.finrank_self]
        rw [← htop] at htop_rk
        exact htop_rk
      rw [h.finrank_adjoin_x hq] at hrank1
      omega
    rw [hc_sub, map_zero, zero_mul, zero_add] at hexp
    have hpoly0 :
        Polynomial.C (c ^ (p ^ n) - α ^ (p ^ n + 1)) * Polynomial.X ^ (p ^ n + 1) +
        Polynomial.C (d ^ (p ^ n) - α ^ (p ^ n) * β) * Polynomial.X ^ (p ^ n) +
        Polynomial.C (d - α * β ^ (p ^ n)) * Polynomial.X ^ 1 +
        Polynomial.C (γ ^ (p ^ n) + γ - β ^ (p ^ n + 1)) = 0 := by
      by_contra hne
      exact h.transcendental_x ⟨_, hne, hexp⟩
    have hcoeff_0 : γ ^ (p ^ n) + γ - β ^ (p ^ n + 1) = 0 := by
      have h0 := congrArg (fun P : K[X] ↦ P.coeff 0) hpoly0
      have hne_q : (0 : ℕ) ≠ p ^ n := (expChar_pow_pos K p n).ne
      have hne_q1 : (0 : ℕ) ≠ p ^ n + 1 := (Nat.succ_ne_zero _).symm
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C,
        Polynomial.coeff_zero, hne_q, hne_q1, zero_ne_one, ↓reduceIte, zero_add] at h0
      exact h0
    have hcoeff_1 : d - α * β ^ (p ^ n) = 0 := by
      have h1 := congrArg (fun P : K[X] ↦ P.coeff 1) hpoly0
      have hq1 : (1 : ℕ) ≠ p ^ n := hq.ne
      have hq2 : (1 : ℕ) ≠ p ^ n + 1 := by omega
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C,
        Polynomial.coeff_zero, hq1, hq2, one_ne_zero, ↓reduceIte, zero_add, add_zero] at h1
      exact h1
    have hcoeff_q1 : c ^ (p ^ n) - α ^ (p ^ n + 1) = 0 := by
      have hq1 := congrArg (fun P : K[X] ↦ P.coeff (p ^ n + 1)) hpoly0
      have hne0 : p ^ n + 1 ≠ 0 := by omega
      have hne1 : p ^ n + 1 ≠ 1 := by omega
      have hneq : p ^ n + 1 ≠ p ^ n := by omega
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C,
        Polynomial.coeff_zero, hne0, hne1, hneq, ↓reduceIte, add_zero] at hq1
      exact hq1
    have hc_eq : c = α ^ (p ^ n + 1) := by linear_combination hc_sub + hcoeff_q1
    have hd_eq : d = α * β ^ (p ^ n) := sub_eq_zero.mp hcoeff_1
    have hγ_eq : γ ^ (p ^ n) + γ = β ^ (p ^ n + 1) := sub_eq_zero.mp hcoeff_0
    rw [mem_hermitianDecompositionGroup]
    refine ⟨⟨Units.mk0 α hα_ne, β, γ⟩, (mem_hermitianParamSubgroup hK).mpr hγ_eq, ?_, ?_⟩
    · simpa using hσx
    · simpa [hc_eq, hd_eq] using hσy
  · intro hmem
    change σ • P₀ = P₀
    have hinv_mem : σ⁻¹ ∈ hermitianDecompositionGroup K p n hK x y := inv_mem hmem
    rw [mem_hermitianDecompositionGroup] at hinv_mem
    obtain ⟨g', _, hx', _⟩ := hinv_mem
    have hlt : (σ • P₀).ord x < 0 := by
      rw [Place.ord_smul, ← AlgEquiv.aut_inv, hx']
      have ha0 : algebraMap K F (g'.a : K) ≠ 0 := by simp
      have hx0 : x ≠ 0 := h.transcendental_x.ne_zero
      have hord_ax : P₀.ord (algebraMap K F (g'.a : K) * x) = -((p ^ n : ℕ) : ℤ) := by
        rw [P₀.ord_mul ha0 hx0, P₀.ord_algebraMap (g'.a : K), hP₀.1, zero_add]
      have hq_pos : (0 : ℤ) < ((p ^ n : ℕ) : ℤ) := by exact_mod_cast (expChar_pow_pos K p n)
      by_cases hb0 : g'.b = 0
      · rw [hb0, map_zero, add_zero, hord_ax]
        omega
      · have hord_b : P₀.ord (algebraMap K F g'.b) = 0 := P₀.ord_algebraMap g'.b
        rw [P₀.ord_add_eq_min_of_ord_ne (mul_ne_zero ha0 hx0) (by simpa using hb0)
          (by rw [hord_ax, hord_b]; omega), hord_ax, hord_b, min_eq_left (by omega)]
        omega
    exact (existsUnique_pole_x h hq).choose_spec.2 (σ • P₀) hlt

/-- Exact order of the full automorphism group of the Hermitian function field (`paper.md` L34):
`Nat.card (F ≃ₐ[K] F) = q³(q² - 1)(q³ + 1)`. -/
theorem natCard_aut_hermitian [Finite K] (hK : Nat.card K = (p ^ n) ^ 2)
    (h : IsHermitianCoordinates K (p ^ n) x y) :
    Nat.card (F ≃ₐ[K] F) = (p ^ n) ^ 3 * ((p ^ n) ^ 2 - 1) * ((p ^ n) ^ 3 + 1) := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have hq : 1 < p ^ n := (Nat.one_lt_pow_iff two_ne_zero).mp (hK ▸ Finite.one_lt_card)
  have hpow (a : K) : a ^ (p ^ n) ^ 2 = a := pow_sq_eq_self_of_natCard hK a
  set P₀ := poleAtInfinity h hq
  have hP₀ := poleAtInfinity_spec h hq
  have hF := h.isFunctionField
  let ζ := hermitianInvolution h hq
  -- Define the `q³` affine rational places `P_{a, b} = (τ_{a, b}⁻¹ * ζ) • P₀`.
  let Param := {ab : K × K // ab.2 ^ (p ^ n) + ab.2 = ab.1 ^ (p ^ n + 1)}
  let affPlace : Param → Place K F := fun ab ↦
    ((h.translation hq (hpow ab.1.1) ab.2)⁻¹ * ζ) • P₀
  have haff_deg : ∀ ab : Param, (affPlace ab).degree = 1 := by
    intro ab
    change (((h.translation hq (hpow ab.1.1) ab.2)⁻¹ * ζ) • P₀).degree = 1
    rw [Place.degree_smul, hP₀.2.2.1]
  have haff_ord_x : ∀ ab : Param,
      (affPlace ab).ord (x - algebraMap K F ab.1.1) = 1 := by
    intro ab
    change (((h.translation hq (hpow ab.1.1) ab.2)⁻¹ * ζ) • P₀).ord (x - algebraMap K F ab.1.1) = 1
    rw [Place.ord_smul, ← AlgEquiv.aut_inv, mul_inv_rev, inv_inv, AlgEquiv.mul_apply]
    have hζinv : ζ⁻¹ = ζ := inv_eq_of_mul_eq_one_left (hermitianInvolution_mul_self h hq)
    rw [hζinv, map_sub, AlgEquiv.commutes, h.translation_apply_x, add_sub_cancel_right,
      hermitianInvolution_apply_x, P₀.ord_div h.transcendental_x.ne_zero h.transcendental_y.ne_zero,
      hP₀.1, hP₀.2.1]
    ring
  have haff_ord_y : ∀ ab : Param,
      0 < (affPlace ab).ord (y - algebraMap K F ab.1.2) := by
    intro ab
    set P := affPlace ab
    have hord_xa : P.ord (x - algebraMap K F ab.1.1) = 1 := haff_ord_x ab
    have hdecomp : y - algebraMap K F ab.1.2 =
        (y - algebraMap K F (ab.1.1 ^ (p ^ n)) * (x - algebraMap K F ab.1.1) -
          algebraMap K F ab.1.2) +
        algebraMap K F (ab.1.1 ^ (p ^ n)) * (x - algebraMap K F ab.1.1) := by ring
    have hord_main : P.ord (y - algebraMap K F (ab.1.1 ^ (p ^ n)) * (x - algebraMap K F ab.1.1) -
        algebraMap K F ab.1.2) = ((p ^ n : ℕ) : ℤ) + 1 := by
      dsimp only [P, affPlace]
      rw [Place.ord_smul, ← AlgEquiv.aut_inv, mul_inv_rev, inv_inv, AlgEquiv.mul_apply]
      have hζinv : ζ⁻¹ = ζ := inv_eq_of_mul_eq_one_left (hermitianInvolution_mul_self h hq)
      have htr : h.translation hq (hpow ab.1.1) ab.2
          (y - algebraMap K F (ab.1.1 ^ (p ^ n)) * (x - algebraMap K F ab.1.1) -
            algebraMap K F ab.1.2) = y := by
        simp only [map_sub, map_mul, AlgEquiv.commutes, h.translation_apply_x,
          h.translation_apply_y]
        ring
      rw [htr, hζinv, hermitianInvolution_apply_y,
        P₀.ord_div one_ne_zero h.transcendental_y.ne_zero, P₀.ord_one, hP₀.2.1]
      ring
    have hq_int : (1 : ℤ) < ((p ^ n : ℕ) : ℤ) := by exact_mod_cast hq
    by_cases ha0 : ab.1.1 = 0
    · have h0 : ab.1.1 ^ (p ^ n) = 0 := by rw [ha0, zero_pow (expChar_pow_pos K p n).ne']
      rw [h0, map_zero, zero_mul, sub_zero] at hord_main
      rw [hord_main]
      omega
    · have hne1 : y - algebraMap K F (ab.1.1 ^ (p ^ n)) * (x - algebraMap K F ab.1.1) -
          algebraMap K F ab.1.2 ≠ 0 := by
        intro h0
        rw [h0, Place.ord_zero] at hord_main
        omega
      have ha_pow_ne : ab.1.1 ^ (p ^ n) ≠ 0 := pow_ne_zero (p ^ n) ha0
      have ha_pow_F : algebraMap K F (ab.1.1 ^ (p ^ n)) ≠ 0 :=
        (map_ne_zero (algebraMap K F)).mpr ha_pow_ne
      have hxa_ne0 : x - algebraMap K F ab.1.1 ≠ 0 := by
        intro h0
        rw [h0, Place.ord_zero] at hord_xa
        omega
      have hne2 : algebraMap K F (ab.1.1 ^ (p ^ n)) * (x - algebraMap K F ab.1.1) ≠ 0 :=
        mul_ne_zero ha_pow_F hxa_ne0
      have hord2 : P.ord (algebraMap K F (ab.1.1 ^ (p ^ n)) * (x - algebraMap K F ab.1.1)) = 1 := by
        rw [P.ord_mul ha_pow_F hxa_ne0, P.ord_algebraMap (ab.1.1 ^ (p ^ n)), hord_xa, zero_add]
      rw [hdecomp, P.ord_add_eq_min_of_ord_ne hne1 hne2 (by rw [hord_main, hord2]; omega),
        hord_main, hord2, min_eq_right (by omega)]
      omega
  have haff_ne_inf : ∀ ab : Param, affPlace ab ≠ P₀ := by
    intro ab heq
    have hx_xa : x = (x - algebraMap K F ab.1.1) + algebraMap K F ab.1.1 := by ring
    have h1 : x - algebraMap K F ab.1.1 ∈ (affPlace ab).integers :=
      (affPlace ab).mem_integers_iff_ord_nonneg.mpr (by rw [haff_ord_x ab]; omega)
    have hx_mem : x ∈ (affPlace ab).integers := by
      rw [hx_xa]
      exact add_mem h1 ((affPlace ab).algebraMap_mem_integers ab.1.1)
    rw [heq, P₀.mem_integers_iff_ord_nonneg, hP₀.1] at hx_mem
    have hq_pos : (0 : ℤ) < ((p ^ n : ℕ) : ℤ) := by exact_mod_cast (expChar_pow_pos K p n)
    omega
  have haff_inj : Function.Injective affPlace := by
    intro ab₁ ab₂ heq
    have hx1 := haff_ord_x ab₁
    have hx2 := haff_ord_x ab₂
    rw [heq] at hx1
    have ha : ab₁.1.1 = ab₂.1.1 := by
      by_contra hne
      have hdiff : algebraMap K F (ab₂.1.1 - ab₁.1.1) =
          (x - algebraMap K F ab₁.1.1) - (x - algebraMap K F ab₂.1.1) := by
        rw [map_sub]; ring
      have hneF : algebraMap K F (ab₂.1.1 - ab₁.1.1) ≠ 0 :=
        (map_ne_zero (algebraMap K F)).mpr (sub_ne_zero.mpr (Ne.symm hne))
      have hord_pos : 0 < (affPlace ab₂).ord (algebraMap K F (ab₂.1.1 - ab₁.1.1)) := by
        have hmin := (affPlace ab₂).min_ord_le_ord_add (f := x - algebraMap K F ab₁.1.1)
          (g := -(x - algebraMap K F ab₂.1.1)) (by rwa [← sub_eq_add_neg, ← hdiff])
        rw [← sub_eq_add_neg, ← hdiff, Place.ord_neg, hx1, hx2, min_self] at hmin
        omega
      rw [(affPlace ab₂).ord_algebraMap (ab₂.1.1 - ab₁.1.1)] at hord_pos
      omega
    have hy1 := haff_ord_y ab₁
    have hy2 := haff_ord_y ab₂
    rw [heq] at hy1
    have hb : ab₁.1.2 = ab₂.1.2 := by
      by_contra hne
      have hdiff : algebraMap K F (ab₂.1.2 - ab₁.1.2) =
          (y - algebraMap K F ab₁.1.2) - (y - algebraMap K F ab₂.1.2) := by
        rw [map_sub]; ring
      have hneF : algebraMap K F (ab₂.1.2 - ab₁.1.2) ≠ 0 :=
        (map_ne_zero (algebraMap K F)).mpr (sub_ne_zero.mpr (Ne.symm hne))
      have hord_pos : 0 < (affPlace ab₂).ord (algebraMap K F (ab₂.1.2 - ab₁.1.2)) := by
        have hmin := (affPlace ab₂).min_ord_le_ord_add (f := y - algebraMap K F ab₁.1.2)
          (g := -(y - algebraMap K F ab₂.1.2)) (by rwa [← sub_eq_add_neg, ← hdiff])
        rw [← sub_eq_add_neg, ← hdiff, Place.ord_neg] at hmin
        omega
      rw [(affPlace ab₂).ord_algebraMap (ab₂.1.2 - ab₁.1.2)] at hord_pos
      omega
    exact Subtype.ext (Prod.ext ha hb)
  -- Show the orbit of `P₀` under `Aut_K(F)` is precisely `{P₀} ∪ Set.range affPlace`.
  have horbit : MulAction.orbit (F ≃ₐ[K] F) P₀ = insert P₀ (Set.range affPlace) := by
    ext P
    constructor
    · rintro ⟨σ, rfl⟩
      by_cases hinf : σ • P₀ = P₀
      · exact Or.inl hinf
      · right
        have hdeg1 : (σ • P₀).degree = 1 := by rw [Place.degree_smul, hP₀.2.2.1]
        have hx_int : x ∈ (σ • P₀).integers :=
          (σ • P₀).mem_integers_iff_ord_nonneg.mpr (hP₀.2.2.2 (σ • P₀) hinf).1
        obtain ⟨a, ha_val⟩ :=
          (Place.degree_eq_one_iff_forall_exists_valuation_sub_lt_one (P :=
            σ • P₀)).mp hdeg1 x hx_int
        have hxa_ne : x - algebraMap K F a ≠ 0 := by
          intro h0
          have hx_eq : x = algebraMap K F a := sub_eq_zero.mp h0
          exact h.transcendental_x (hx_eq ▸ isAlgebraic_algebraMap a)
        have hxa_ord : 0 < (σ • P₀).ord (x - algebraMap K F a) := by
          rw [(σ • P₀).valuation_eq_exp_neg_ord hxa_ne] at ha_val
          have : -(σ • P₀).ord (x - algebraMap K F a) < 0 :=
            WithZero.exp_lt_exp.mp (by simpa using ha_val)
          omega
        -- The `q` places `affPlace ⟨(a, b), _⟩` saturate `degree (zeros hF (x - a)) = q`.
        have hxa_trans : Transcendental K (x - algebraMap K F a) := by
          simpa [sub_eq_add_neg, map_neg] using h.transcendental_x.add_algebraMap (-a)
        have hdeg_z : (Divisor.zeros hF (Units.mk0 (x - algebraMap K F a) hxa_ne)).degree =
            ((p ^ n : ℕ) : ℤ) := by
          have h1 := Divisor.degree_zeros hF (Units.mk0 (x - algebraMap K F a) hxa_ne) hxa_trans
          have h2 : K⟮x - algebraMap K F a⟯ = K⟮x⟯ := by
            apply le_antisymm
            · rw [IntermediateField.adjoin_le_iff]
              rintro z hz
              rw [Set.mem_singleton_iff.mp hz]
              exact sub_mem (IntermediateField.mem_adjoin_simple_self K x) (K⟮x⟯.algebraMap_mem a)
            · rw [IntermediateField.adjoin_le_iff]
              rintro z hz
              rw [Set.mem_singleton_iff.mp hz]
              have := add_mem (IntermediateField.mem_adjoin_simple_self K (x - algebraMap K F a))
                (K⟮x - algebraMap K F a⟯.algebraMap_mem a)
              rwa [sub_add_cancel] at this
          rw [Units.val_mk0, h2, h.finrank_adjoin_x hq] at h1
          exact h1
        let Fiber : Finset (Place K F) :=
          Finset.univ.image fun b : {b : K // b ^ (p ^ n) + b = a ^ (p ^ n + 1)} ↦
            affPlace ⟨(a, b.1), b.2⟩
        have hFib_sub : Fiber ⊆ (Divisor.zeros hF (Units.mk0 (x -
          algebraMap K F a) hxa_ne)).support := by
          intro Q hQ
          rcases Finset.mem_image.mp hQ with ⟨b, _, rfl⟩
          rw [Divisor.mem_support_zeros_iff, Units.val_mk0, haff_ord_x]
          omega
        have hFib_card : Fiber.card = p ^ n := by
          rw [Finset.card_image_of_injective _ (fun b₁ b₂ heq ↦ by
            have := haff_inj heq
            exact Subtype.ext (congrArg (fun u : Param ↦ u.1.2) this)),
            Finset.card_univ, ← Nat.card_eq_fintype_card]
          exact TauCeti.FiniteField.natCard_pow_add_self_eq hK (pow_succ_pow_eq_self_order hK a)
        have hmem_fib : σ • P₀ ∈ Fiber := by
          by_contra hnot
          have hins_sub : insert (σ • P₀) Fiber ⊆
              (Divisor.zeros hF (Units.mk0 (x - algebraMap K F a) hxa_ne)).support := by
            intro Q hQ
            rcases Finset.mem_insert.mp hQ with rfl | hQF
            · exact (Divisor.mem_support_zeros_iff hF).mpr hxa_ord
            · exact hFib_sub hQF
          have hsum_ge : ((insert (σ • P₀) Fiber).card : ℤ) ≤
              (Divisor.zeros hF (Units.mk0 (x - algebraMap K F a) hxa_ne)).degree := by
            rw [Divisor.degree_eq_sum_support]
            have h1 : ((insert (σ • P₀) Fiber).card : ℤ) =
                ∑ Q ∈ insert (σ • P₀) Fiber, (1 : ℤ) := by simp
            rw [h1]
            refine le_trans (Finset.sum_le_sum fun Q hQ ↦ ?_)
              (Finset.sum_le_sum_of_subset_of_nonneg hins_sub fun Q hQ _ ↦ ?_)
            · have hQz : 0 < Q.ord (x - algebraMap K F a) :=
                (Divisor.mem_support_zeros_iff hF).mp (hins_sub hQ)
              have hcoeff : (Divisor.zeros hF (Units.mk0 (x - algebraMap K F a) hxa_ne)) Q =
                  Q.ord (x - algebraMap K F a) := by
                change (Divisor.zeros hF (Units.mk0 (x - algebraMap K F a) hxa_ne)).coeff Q = _
                rw [Divisor.coeff_zeros, Units.val_mk0, max_eq_left (by omega)]
              have hdpos : (1 : ℤ) ≤ (Q.degree : ℤ) := by
                exact_mod_cast Q.one_le_degree_of_isFunctionField hF
              rw [hcoeff]
              nlinarith
            · have hQz : 0 < Q.ord (x - algebraMap K F a) :=
                (Divisor.mem_support_zeros_iff hF).mp hQ
              have hcoeff : (Divisor.zeros hF (Units.mk0 (x - algebraMap K F a) hxa_ne)) Q =
                  Q.ord (x - algebraMap K F a) := by
                change (Divisor.zeros hF (Units.mk0 (x - algebraMap K F a) hxa_ne)).coeff Q = _
                rw [Divisor.coeff_zeros, Units.val_mk0, max_eq_left (by omega)]
              have hdpos : (1 : ℤ) ≤ (Q.degree : ℤ) := by
                exact_mod_cast Q.one_le_degree_of_isFunctionField hF
              rw [hcoeff]
              nlinarith
          rw [Finset.card_insert_of_notMem hnot, hFib_card, hdeg_z] at hsum_ge
          push_cast at hsum_ge
          omega
        rcases Finset.mem_image.mp hmem_fib with ⟨b, _, hb_eq⟩
        exact ⟨⟨(a, b.1), b.2⟩, hb_eq⟩
    · rintro (rfl | ⟨ab, rfl⟩)
      · exact ⟨1, one_smul _ _⟩
      · exact ⟨(h.translation hq (hpow ab.1.1) ab.2)⁻¹ * ζ, rfl⟩
  -- Compute `Nat.card (MulAction.orbit (F ≃ₐ[K] F) P₀) = q³ + 1` and apply Orbit-Stabilizer.
  let fOrb : Option Param → MulAction.orbit (F ≃ₐ[K] F) P₀
    | none => ⟨P₀, by rw [horbit]; exact Or.inl rfl⟩
    | some ab => ⟨affPlace ab, by rw [horbit]; exact Or.inr ⟨ab, rfl⟩⟩
  have hfOrb_bij : Function.Bijective fOrb := by
    refine ⟨?_, ?_⟩
    · rintro (_ | ab₁) (_ | ab₂) heq
      · rfl
      · exact absurd (congrArg Subtype.val heq).symm (haff_ne_inf ab₂)
      · exact absurd (congrArg Subtype.val heq) (haff_ne_inf ab₁)
      · exact congrArg some (haff_inj (congrArg Subtype.val heq))
    · rintro ⟨P, hP⟩
      rw [horbit] at hP
      rcases hP with rfl | ⟨ab, rfl⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some ab, rfl⟩
  have horb_equiv : Option Param ≃ MulAction.orbit (F ≃ₐ[K] F) P₀ :=
    Equiv.ofBijective fOrb hfOrb_bij
  have hParam_card : Nat.card Param = (p ^ n) ^ 3 := by
    have h1 := TauCeti.FiniteField.natCard_add_pow_eq_pow_mul (q := p ^ n) hK
    let eP : Param ≃ {c : K × K // c.1 + c.1 ^ (p ^ n) = c.2 ^ (p ^ n) * c.2} :=
      { toFun := fun ab ↦ ⟨(ab.1.2, ab.1.1), by rw [add_comm, ab.2, pow_succ]⟩
        invFun := fun c ↦ ⟨(c.1.2, c.1.1), by rw [add_comm, c.2, pow_succ]⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eP, h1]
  have horb_card : Nat.card (MulAction.orbit (F ≃ₐ[K] F) P₀) = (p ^ n) ^ 3 + 1 := by
    rw [← Nat.card_congr horb_equiv, Nat.card_eq_fintype_card, Fintype.card_option,
      ← Nat.card_eq_fintype_card, hParam_card]
  have hstab_card : Nat.card (MulAction.stabilizer (F ≃ₐ[K] F) P₀) =
      (p ^ n) ^ 3 * ((p ^ n) ^ 2 - 1) := by
    rw [stabilizer_poleAtInfinity_eq_decomposition hK h, natCard_hermitianDecompositionGroup hK h]
  let eGroup : (F ≃ₐ[K] F) ≃
      MulAction.orbit (F ≃ₐ[K] F) P₀ × MulAction.stabilizer (F ≃ₐ[K] F) P₀ :=
    (Subgroup.groupEquivQuotientProdSubgroup
      (s := MulAction.stabilizer (F ≃ₐ[K] F) P₀)).trans
      (Equiv.prodCongr (MulAction.orbitEquivQuotientStabilizer (F ≃ₐ[K] F) P₀).symm (Equiv.refl _))
  rw [Nat.card_congr eGroup, Nat.card_prod, horb_card, hstab_card]
  ring

/-- Existence witness for a genuine Hermitian function field over `GaloisField 3 2` realizing
`|H₁(P_∞)| = 27`, `|H(P_∞)| = 216`, and `|Aut(Herm)| = 6048` (`paper.md` L34, L41, L60). -/
theorem exists_hermitianFunctionField_orders :
    ∃ (F : Type) (_ : Field F) (_ : Algebra (GaloisField 3 2) F) (x y : F)
      (hK : Nat.card (GaloisField 3 2) = (3 ^ 1) ^ 2),
      IsHermitianCoordinates (GaloisField 3 2) (3 ^ 1) x y ∧
      Nat.card (hermitianTranslations (GaloisField 3 2) 3 1 x y) = 27 ∧
      Nat.card (hermitianDecompositionGroup (GaloisField 3 2) 3 1 hK x y) = 216 ∧
      Nat.card (F ≃ₐ[GaloisField 3 2] F) = 6048 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hK : Nat.card (GaloisField 3 2) = (3 ^ 1) ^ 2 := by
    rw [GaloisField.card 3 2 (by omega)]
    norm_num
  obtain ⟨F, hField, hAlg, x, y, hHerm⟩ :=
    TauCeti.exists_isHermitianCoordinates (GaloisField 3 2) (q := 3 ^ 1) (by omega)
  refine ⟨F, hField, hAlg, x, y, hK, hHerm, ?_, ?_, ?_⟩
  · rw [hHerm.natCard_hermitianTranslations hK]; norm_num
  · rw [natCard_hermitianDecompositionGroup hK hHerm]; norm_num
  · rw [natCard_aut_hermitian hK hHerm]; norm_num

end FullAutomorphismGroupOrder

end Papers.arxiv_2504_10747
