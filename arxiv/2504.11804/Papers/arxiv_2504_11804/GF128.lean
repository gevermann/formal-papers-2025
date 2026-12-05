module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Khalimov, Yevgen Kotukh, "Advanced
   MST3 Encryption scheme based on generalized Suzuki 2-groups", arXiv:2504.11804,
   https://arxiv.org/abs/2504.11804. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_11804.GeneralizedSuzuki

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete Computable Finite Field $\mathbb{F}_{2^7} \cong \mathbb{F}_2[X] / (X^7 + X^3 + 1)$

This module constructs the concrete computable finite field `GF128` backing Table 1 and Steps 5–17
of Gennady Khalimov and Yevgen Kotukh, *Advanced MST3 Encryption scheme based on generalized Suzuki
2-groups* (`arXiv:2504.11804`).

## Main definitions

* `Papers.arxiv_2504_11804.poly7`: the irreducible polynomial $X^7 + X^3 + 1 \in \mathbb{F}_2[X]$.
* `Papers.arxiv_2504_11804.GF128`: computable 7-bit carrier storing coordinates
  `(b₀, b₁, b₂, b₃, b₄, b₅, b₆)` in Table 1 left-to-right order, with a single unified computable
  `Field GF128` instance (`instField`), `CharP GF128 2` (`instCharP`), and `Fintype GF128`
  (`instFintype`).
* `Papers.arxiv_2504_11804.GF128.ringEquivAdjoinRoot`: explicit ring isomorphism
  `GF128 ≃+* AdjoinRoot poly7`.

## Main results

* `Papers.arxiv_2504_11804.irreducible_poly7`: `Irreducible (X ^ 7 + X ^ 3 + 1 : (ZMod 2)[X])`.
* `Papers.arxiv_2504_11804.GF128.card_eq`: `Fintype.card GF128 = 128`.
* `Papers.arxiv_2504_11804.GF128.nonempty_ringEquiv_galoisField`:
  `Nonempty (GF128 ≃+* GaloisField 2 7)`.
* `Papers.arxiv_2504_11804.GF128.center_genSuzuki_four_gf128`:
  $Z(A_4(\mathbb{F}_{2^7}, \mathrm{Frob})) = \{S(0, 0, 0, c)\}$.
-/

public section

namespace Papers.arxiv_2504_11804

open GenSuzuki Polynomial

/-- The primitive degree-7 defining polynomial `X^7 + X^3 + 1` over `ZMod 2` underlying Table 1
and Steps 5–17 of `arXiv:2504.11804`. -/
public noncomputable def poly7 : (ZMod 2)[X] := X ^ 7 + X ^ 3 + 1

private theorem poly7_natDegree : poly7.natDegree = 7 := by
  unfold poly7
  rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow 7
  · rw [natDegree_X_pow]
    have hle : (X ^ 3 + 1 : (ZMod 2)[X]).natDegree ≤ max (X ^ 3 : (ZMod 2)[X]).natDegree
        (1 : (ZMod 2)[X]).natDegree := natDegree_add_le _ _
    simp only [natDegree_X_pow, natDegree_one] at hle
    omega

private theorem poly7_monic : poly7.Monic := by
  unfold poly7
  rw [add_assoc]
  exact (monic_X_pow 7).add_of_left (by
    rw [degree_X_pow]
    calc
      (X ^ 3 + 1 : (ZMod 2)[X]).degree ≤ max (X ^ 3 : (ZMod 2)[X]).degree (1 : (ZMod 2)[X]).degree
        := degree_add_le _ _
      _ < (7 : WithBot ℕ) := by
        rw [degree_X_pow, degree_one]
        decide)

private theorem poly7_ne_zero : poly7 ≠ 0 := poly7_monic.ne_zero

private theorem poly7_eval_zero : poly7.eval 0 = 1 := by
  simp [poly7]

private theorem poly7_eval_one : poly7.eval 1 = 1 := by
  have h : poly7.eval 1 = (1 : ZMod 2) ^ 7 + (1 : ZMod 2) ^ 3 + 1 := by
    simp [poly7]
  rw [h]
  decide

private theorem poly7_div_deg2 :
    poly7 = (X ^ 2 + X + 1 : (ZMod 2)[X]) * (X ^ 5 + X ^ 4 + X ^ 2 + 1) + X := by
  unfold poly7
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
  ring_nf
  simp only [h2, mul_zero, add_zero]

private theorem poly7_div_deg3a :
    poly7 = (X ^ 3 + X + 1 : (ZMod 2)[X]) * (X ^ 4 + X ^ 2 + X) + (X + 1) := by
  unfold poly7
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
  ring_nf
  simp only [h2, mul_zero, add_zero]

private theorem poly7_div_deg3b :
    poly7 = (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]) * (X ^ 4 + X ^ 3 + X ^ 2) + (X ^ 2 + 1) := by
  unfold poly7
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
  ring_nf
  simp only [h2, mul_zero, add_zero]

private theorem poly_eq_sum_deg_le_three (r : (ZMod 2)[X]) (hr : r.natDegree ≤ 3) :
    r = C (r.coeff 0) + C (r.coeff 1) * X + C (r.coeff 2) * X ^ 2 + C (r.coeff 3) * X ^ 3 := by
  rw [as_sum_range_C_mul_X_pow r]
  have hsub : Finset.range (r.natDegree + 1) ⊆ Finset.range 4 := by
    intro k hk
    simp only [Finset.mem_range] at hk ⊢
    omega
  rw [Finset.sum_subset hsub]
  · simp [Finset.sum_range_succ, add_assoc]
  · intro k _ hk
    simp only [Finset.mem_range] at hk
    have hlt : r.natDegree < k := by omega
    rw [coeff_eq_zero_of_natDegree_lt hlt, map_zero, zero_mul]

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

/-- `X^7 + X^3 + 1` is irreducible over `ZMod 2`. -/
public theorem irreducible_poly7 : Irreducible poly7 := by
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := natDegree_eq_zero_of_isUnit hu
    rw [poly7_natDegree] at h0
    omega
  · intro p q hpq
    have hp0 : p ≠ 0 := by
      intro h; rw [h, zero_mul] at hpq; exact poly7_ne_zero hpq
    have hq0 : q ≠ 0 := by
      intro h; rw [h, mul_zero] at hpq; exact poly7_ne_zero hpq
    have hdeg : p.natDegree + q.natDegree = 7 := by
      rw [← natDegree_mul hp0 hq0, ← hpq, poly7_natDegree]
    by_contra hneither
    push Not at hneither
    rcases hneither with ⟨hp_nu, hq_nu⟩
    have hp_pos : 1 ≤ p.natDegree := by
      by_contra h
      have h0 : p.natDegree = 0 := by omega
      have hconst := eq_C_of_natDegree_eq_zero h0
      have hc0 : p.coeff 0 ≠ 0 := by
        intro hc; rw [hc, map_zero] at hconst; exact hp0 hconst
      have hc1 : p.coeff 0 = 1 := (zmod2_eq_zero_or_one _).resolve_left hc0
      rw [hc1, map_one] at hconst
      exact hp_nu (hconst ▸ isUnit_one)
    have hq_pos : 1 ≤ q.natDegree := by
      by_contra h
      have h0 : q.natDegree = 0 := by omega
      have hconst := eq_C_of_natDegree_eq_zero h0
      have hc0 : q.coeff 0 ≠ 0 := by
        intro hc; rw [hc, map_zero] at hconst; exact hq0 hconst
      have hc1 : q.coeff 0 = 1 := (zmod2_eq_zero_or_one _).resolve_left hc0
      rw [hc1, map_one] at hconst
      exact hq_nu (hconst ▸ isUnit_one)
    have hex_small : ∃ r : (ZMod 2)[X], r ∣ poly7 ∧ 1 ≤ r.natDegree ∧ r.natDegree ≤ 3 := by
      by_cases hle : p.natDegree ≤ 3
      · exact ⟨p, ⟨q, hpq⟩, hp_pos, hle⟩
      · exact ⟨q, ⟨p, by rw [hpq, mul_comm]⟩, hq_pos, by omega⟩
    rcases hex_small with ⟨r, hr_dvd, hr_pos, hr_le⟩
    have hr_eval0 : r.eval 0 ≠ 0 := by
      intro h0
      rcases hr_dvd with ⟨s, hs⟩
      have hev := congrArg (Polynomial.eval 0) hs
      rw [eval_mul, h0, zero_mul, poly7_eval_zero] at hev
      exact one_ne_zero hev
    have hr_eval1 : r.eval 1 ≠ 0 := by
      intro h1
      rcases hr_dvd with ⟨s, hs⟩
      have hev := congrArg (Polynomial.eval 1) hs
      rw [eval_mul, h1, zero_mul, poly7_eval_one] at hev
      exact one_ne_zero hev
    have hr_form := poly_eq_sum_deg_le_three r hr_le
    rcases zmod2_eq_zero_or_one (r.coeff 0) with h0 | h0
    · rw [h0] at hr_form
      rw [hr_form] at hr_eval0
      simp at hr_eval0
    · rcases zmod2_eq_zero_or_one (r.coeff 1) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (r.coeff 2) with h2 | h2 <;>
        rcases zmod2_eq_zero_or_one (r.coeff 3) with h3 | h3
      · rw [h0, h1, h2, h3] at hr_form
        simp only [map_zero, map_one, zero_mul, add_zero] at hr_form
        rw [hr_form, natDegree_one] at hr_pos
        omega
      · rw [h0, h1, h2, h3] at hr_form
        simp only [map_zero, map_one, zero_mul, one_mul, add_zero] at hr_form
        rw [hr_form] at hr_eval1
        simp only [eval_add, eval_pow, eval_X, eval_one, one_pow] at hr_eval1
        exact hr_eval1 (by decide)
      · rw [h0, h1, h2, h3] at hr_form
        simp only [map_zero, map_one, zero_mul, one_mul, add_zero] at hr_form
        rw [hr_form] at hr_eval1
        simp only [eval_add, eval_pow, eval_X, eval_one, one_pow] at hr_eval1
        exact hr_eval1 (by decide)
      · rw [h0, h1, h2, h3] at hr_form
        simp only [map_zero, map_one, zero_mul, one_mul, add_zero] at hr_form
        have hreq : r = X ^ 3 + X ^ 2 + 1 := by rw [hr_form]; ring
        rw [hreq] at hr_dvd
        have hdvd : (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]) ∣ (X ^ 2 + 1) := by
          rcases hr_dvd with ⟨s, hs⟩
          refine ⟨s - (X ^ 4 + X ^ 3 + X ^ 2), ?_⟩
          have hsub : X ^ 2 + 1 = poly7 - (X ^ 3 + X ^ 2 + 1) * (X ^ 4 + X ^ 3 + X ^ 2) :=
            eq_sub_of_add_eq' poly7_div_deg3b.symm
          rw [hsub, hs, ← mul_sub]
        have hne : (X ^ 2 + 1 : (ZMod 2)[X]) ≠ 0 := by
          intro h0'
          have := congrArg (Polynomial.eval 0) h0'
          simp at this
        have hle2 :
            (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]).natDegree ≤ (X ^ 2 + 1 : (ZMod 2)[X]).natDegree :=
          natDegree_le_of_dvd hdvd hne
        have hdeg3 : (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]).natDegree = 3 := by
          rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt]
          · exact natDegree_X_pow 3
          · rw [natDegree_X_pow]
            have h := natDegree_add_le (X ^ 2 : (ZMod 2)[X]) 1
            simp only [natDegree_X_pow, natDegree_one] at h
            omega
        have hdeg2 : (X ^ 2 + 1 : (ZMod 2)[X]).natDegree ≤ 2 := by
          have h := natDegree_add_le (X ^ 2 : (ZMod 2)[X]) 1
          simp only [natDegree_X_pow, natDegree_one] at h
          exact h
        omega
      · rw [h0, h1, h2, h3] at hr_form
        simp only [map_zero, map_one, zero_mul, one_mul, add_zero] at hr_form
        rw [hr_form] at hr_eval1
        simp only [eval_add, eval_X, eval_one] at hr_eval1
        exact hr_eval1 (by decide)
      · rw [h0, h1, h2, h3] at hr_form
        simp only [map_zero, map_one, zero_mul, one_mul, add_zero] at hr_form
        have hreq : r = X ^ 3 + X + 1 := by rw [hr_form]; ring
        rw [hreq] at hr_dvd
        have hdvd : (X ^ 3 + X + 1 : (ZMod 2)[X]) ∣ (X + 1) := by
          rcases hr_dvd with ⟨s, hs⟩
          refine ⟨s - (X ^ 4 + X ^ 2 + X), ?_⟩
          have hsub : X + 1 = poly7 - (X ^ 3 + X + 1) * (X ^ 4 + X ^ 2 + X) :=
            eq_sub_of_add_eq' poly7_div_deg3a.symm
          rw [hsub, hs, ← mul_sub]
        have hne : (X + 1 : (ZMod 2)[X]) ≠ 0 := by
          intro h0'
          have := congrArg (Polynomial.eval 0) h0'
          simp at this
        have hle1 : (X ^ 3 + X + 1 : (ZMod 2)[X]).natDegree ≤ (X + 1 : (ZMod 2)[X]).natDegree :=
          natDegree_le_of_dvd hdvd hne
        have hdeg3 : (X ^ 3 + X + 1 : (ZMod 2)[X]).natDegree = 3 := by
          rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt]
          · exact natDegree_X_pow 3
          · rw [natDegree_X_pow]
            have h := natDegree_add_le (X : (ZMod 2)[X]) 1
            simp only [natDegree_X, natDegree_one] at h
            omega
        have hdeg1 : (X + 1 : (ZMod 2)[X]).natDegree ≤ 1 := by
          have h := natDegree_add_le (X : (ZMod 2)[X]) 1
          simp only [natDegree_X, natDegree_one] at h
          exact h
        omega
      · rw [h0, h1, h2, h3] at hr_form
        simp only [map_zero, map_one, zero_mul, one_mul, add_zero] at hr_form
        have hreq : r = X ^ 2 + X + 1 := by rw [hr_form]; ring
        rw [hreq] at hr_dvd
        have hdvdX : (X ^ 2 + X + 1 : (ZMod 2)[X]) ∣ X := by
          rcases hr_dvd with ⟨s, hs⟩
          refine ⟨s - (X ^ 5 + X ^ 4 + X ^ 2 + 1), ?_⟩
          have hsub : X = poly7 - (X ^ 2 + X + 1) * (X ^ 5 + X ^ 4 + X ^ 2 + 1) :=
            eq_sub_of_add_eq' poly7_div_deg2.symm
          exact hsub.trans (by rw [hs, ← mul_sub])
        have hle1 : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree ≤ (X : (ZMod 2)[X]).natDegree :=
          natDegree_le_of_dvd hdvdX X_ne_zero
        have hdeg2 : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by
          rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt]
          · exact natDegree_X_pow 2
          · rw [natDegree_X_pow]
            have h := natDegree_add_le (X : (ZMod 2)[X]) 1
            simp only [natDegree_X, natDegree_one] at h
            omega
        rw [hdeg2, natDegree_X] at hle1
        omega
      · rw [h0, h1, h2, h3] at hr_form
        simp only [map_one, one_mul] at hr_form
        rw [hr_form] at hr_eval1
        simp only [eval_add, eval_pow, eval_X, eval_one, one_pow] at hr_eval1
        exact hr_eval1 (by decide)

/-- Concrete computable carrier for $\mathbb{F}_{2^7} \cong \mathbb{F}_2[X] / (X^7 + X^3 + 1)$,
storing the 7 basis coordinates `(b₀, b₁, b₂, b₃, b₄, b₅, b₆)` in the exact left-to-right order
printed in Table 1 of `arXiv:2504.11804`. -/
@[ext]
public structure GF128 where
  /-- Coefficient of `α^0 = 1`. -/
  b0 : Bool
  /-- Coefficient of `α^1`. -/
  b1 : Bool
  /-- Coefficient of `α^2`. -/
  b2 : Bool
  /-- Coefficient of `α^3`. -/
  b3 : Bool
  /-- Coefficient of `α^4`. -/
  b4 : Bool
  /-- Coefficient of `α^5`. -/
  b5 : Bool
  /-- Coefficient of `α^6`. -/
  b6 : Bool

namespace GF128

/-- Computable exposed decidable equality on `GF128`. -/
public instance instDecidableEq : DecidableEq GF128 := fun a b =>
  if h : a.b0 = b.b0 ∧ a.b1 = b.b1 ∧ a.b2 = b.b2 ∧ a.b3 = b.b3 ∧
         a.b4 = b.b4 ∧ a.b5 = b.b5 ∧ a.b6 = b.b6 then
    isTrue (by
      cases a; cases b
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl)
  else
    isFalse (by
      intro heq
      subst heq
      exact h ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

/-- Construct a `GF128` element from 7 binary digits `0`/`1` in Table 1 left-to-right order. -/
@[expose]
public def ofBits (c0 c1 c2 c3 c4 c5 c6 : Nat) : GF128 :=
  ⟨c0 != 0, c1 != 0, c2 != 0, c3 != 0, c4 != 0, c5 != 0, c6 != 0⟩

/-- Zero element `0000000`. -/
@[expose]
public def zero : GF128 := ⟨false, false, false, false, false, false, false⟩

/-- Multiplicative identity `1 = α^0 = 1000000`. -/
@[expose]
public def one : GF128 := ⟨true, false, false, false, false, false, false⟩

/-- Primitive generator `α = 0100000` satisfying `α^7 + α^3 + 1 = 0`. -/
@[expose]
public def alpha : GF128 := ⟨false, true, false, false, false, false, false⟩

/-- Addition (coordinatewise XOR) in `GF128`. -/
@[expose]
public def add (a b : GF128) : GF128 :=
  ⟨a.b0 ^^ b.b0, a.b1 ^^ b.b1, a.b2 ^^ b.b2, a.b3 ^^ b.b3,
   a.b4 ^^ b.b4, a.b5 ^^ b.b5, a.b6 ^^ b.b6⟩

/-- Multiplication by `α` modulo `α^7 + α^3 + 1 = 0`. -/
@[expose]
public def mulAlpha (a : GF128) : GF128 :=
  ⟨a.b6, a.b0, a.b1, a.b2 ^^ a.b6, a.b3, a.b4, a.b5⟩

/-- Multiplication in `GF128` via shift-and-XOR modulo `X^7 + X^3 + 1`. -/
@[expose]
public def mul (a b : GF128) : GF128 :=
  let a1 := mulAlpha a
  let a2 := mulAlpha a1
  let a3 := mulAlpha a2
  let a4 := mulAlpha a3
  let a5 := mulAlpha a4
  let a6 := mulAlpha a5
  let s0 := if b.b0 then a else zero
  let s1 := if b.b1 then add s0 a1 else s0
  let s2 := if b.b2 then add s1 a2 else s1
  let s3 := if b.b3 then add s2 a3 else s2
  let s4 := if b.b4 then add s3 a4 else s3
  let s5 := if b.b5 then add s4 a5 else s4
  if b.b6 then add s5 a6 else s5

/-- Structurally recursive binary exponentiation helper in `GF128` (kernel-reducible under
`decide`). -/
@[expose]
public def powStep : ℕ → GF128 → GF128 → ℕ → GF128
  | 0, acc, _, _ => acc
  | fuel + 1, acc, base, n =>
    if n = 0 then acc
    else powStep fuel (if n % 2 = 1 then mul acc base else acc) (mul base base) (n / 2)

/-- Fast structurally recursive binary exponentiation in `GF128`. -/
@[expose]
public def pow (a : GF128) (n : ℕ) : GF128 :=
  powStep n one a n

/-- Straight-line addition-chain multiplicative inverse `a⁻¹ = a^126` in `GF128`. -/
@[expose]
public def inv (a : GF128) : GF128 :=
  let a2 := mul a a
  let a4 := mul a2 a2
  let a6 := mul a4 a2
  let a8 := mul a4 a4
  let a14 := mul a8 a6
  let a16 := mul a8 a8
  let a32 := mul a16 a16
  let a64 := mul a32 a32
  let a112 := mul a64 (mul a32 a16)
  mul a112 a14

/-- Equivalence `GF128 ≃ Bool × Bool × Bool × Bool × Bool × Bool × Bool`. -/
@[expose]
public def equivBools : GF128 ≃ Bool × Bool × Bool × Bool × Bool × Bool × Bool where
  toFun a := (a.b0, a.b1, a.b2, a.b3, a.b4, a.b5, a.b6)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Computable `Fintype GF128` of cardinality 128. -/
public instance instFintype : Fintype GF128 :=
  Fintype.ofEquiv _ equivBools.symm

/-- `Fintype.card GF128 = 128`. -/
public theorem card_eq : Fintype.card GF128 = 128 := by
  rw [Fintype.card_congr equivBools]
  simp only [Fintype.card_prod, Fintype.card_bool]

/-- Canonical map `GF128 → AdjoinRoot poly7` sending `(b₀, ..., b₆)` to `∑ bᵢ α^i`. -/
public noncomputable def toAdjoin (a : GF128) : AdjoinRoot poly7 :=
  let α := AdjoinRoot.root poly7
  (if a.b0 then 1 else 0) + (if a.b1 then α else 0) + (if a.b2 then α ^ 2 else 0) +
  (if a.b3 then α ^ 3 else 0) + (if a.b4 then α ^ 4 else 0) + (if a.b5 then α ^ 5 else 0) +
  (if a.b6 then α ^ 6 else 0)

private theorem charP_adjoinRoot : CharP (AdjoinRoot poly7) 2 := by
  have : Fact (Irreducible poly7) := ⟨irreducible_poly7⟩
  exact charP_of_injective_algebraMap (algebraMap (ZMod 2) (AdjoinRoot poly7)).injective 2

private theorem root_pow_seven :
    (AdjoinRoot.root poly7) ^ 7 = (AdjoinRoot.root poly7) ^ 3 + 1 := by
  have hchar : CharP (AdjoinRoot poly7) 2 := charP_adjoinRoot
  have hroot : (X ^ 7 + X ^ 3 + 1 : (ZMod 2)[X]).eval₂ (AdjoinRoot.of poly7)
      (AdjoinRoot.root poly7) = 0 := AdjoinRoot.eval₂_root poly7
  simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_one] at hroot
  have hadd := congrArg (fun z => z + ((AdjoinRoot.root poly7) ^ 3 + 1)) hroot
  simp only [zero_add, add_assoc, CharTwo.add_self_eq_zero, add_zero] at hadd
  exact hadd

private theorem ite_xor (x y : Bool) (c : AdjoinRoot poly7) :
    (if (x ^^ y) then c else 0) = (if x then c else 0) + (if y then c else 0) := by
  have hchar : CharP (AdjoinRoot poly7) 2 := charP_adjoinRoot
  cases x <;> cases y <;> simp [CharTwo.add_self_eq_zero]

private theorem ite_mul_right (c : Bool) (u v : AdjoinRoot poly7) :
    (if c then u else 0) * v = if c then u * v else 0 := by
  cases c <;> simp

private theorem mul_ite_right (c : Bool) (u v : AdjoinRoot poly7) :
    u * (if c then v else 0) = if c then u * v else 0 := by
  cases c <;> simp

private theorem toAdjoin_zero : toAdjoin zero = 0 := by
  simp [toAdjoin, zero]

private theorem toAdjoin_one : toAdjoin one = 1 := by
  simp [toAdjoin, one]

private theorem toAdjoin_add (a b : GF128) :
    toAdjoin (add a b) = toAdjoin a + toAdjoin b := by
  unfold toAdjoin add
  dsimp only
  rw [ite_xor, ite_xor, ite_xor, ite_xor, ite_xor, ite_xor, ite_xor]
  ring

private theorem toAdjoin_mulAlpha (a : GF128) :
    toAdjoin (mulAlpha a) = toAdjoin a * AdjoinRoot.root poly7 := by
  have hadd_ite : ∀ (c : Bool) (u v : AdjoinRoot poly7),
      (if c then u + v else 0) = (if c then u else 0) + (if c then v else 0) := by
    intro c u v; cases c <;> simp
  unfold toAdjoin mulAlpha
  dsimp only
  rw [ite_xor]
  simp only [add_mul, ite_mul_right, one_mul]
  have h2 : AdjoinRoot.root poly7 * AdjoinRoot.root poly7 = (AdjoinRoot.root poly7) ^ 2 := by ring
  have h3 : (AdjoinRoot.root poly7) ^ 2 * AdjoinRoot.root poly7 = (AdjoinRoot.root poly7) ^ 3 := by
    ring
  have h4 : (AdjoinRoot.root poly7) ^ 3 * AdjoinRoot.root poly7 = (AdjoinRoot.root poly7) ^ 4 := by
    ring
  have h5 : (AdjoinRoot.root poly7) ^ 4 * AdjoinRoot.root poly7 = (AdjoinRoot.root poly7) ^ 5 := by
    ring
  have h6 : (AdjoinRoot.root poly7) ^ 5 * AdjoinRoot.root poly7 = (AdjoinRoot.root poly7) ^ 6 := by
    ring
  have h7 : (AdjoinRoot.root poly7) ^ 6 * AdjoinRoot.root poly7 = (AdjoinRoot.root poly7) ^ 7 := by
    ring
  rw [h2, h3, h4, h5, h6, h7, root_pow_seven, hadd_ite]
  ring

private theorem toAdjoin_mul (a b : GF128) :
    toAdjoin (mul a b) = toAdjoin a * toAdjoin b := by
  let α : AdjoinRoot poly7 := AdjoinRoot.root poly7
  have h1 : toAdjoin (mulAlpha a) = toAdjoin a * α := toAdjoin_mulAlpha a
  have h2 : toAdjoin (mulAlpha (mulAlpha a)) = toAdjoin a * α ^ 2 := by
    rw [toAdjoin_mulAlpha, h1]; ring
  have h3 : toAdjoin (mulAlpha (mulAlpha (mulAlpha a))) = toAdjoin a * α ^ 3 := by
    rw [toAdjoin_mulAlpha, h2]; ring
  have h4 : toAdjoin (mulAlpha (mulAlpha (mulAlpha (mulAlpha a)))) = toAdjoin a * α ^ 4 := by
    rw [toAdjoin_mulAlpha, h3]; ring
  have h5 : toAdjoin (mulAlpha (mulAlpha (mulAlpha (mulAlpha (mulAlpha a))))) =
      toAdjoin a * α ^ 5 := by
    rw [toAdjoin_mulAlpha, h4]; ring
  have h6 : toAdjoin (mulAlpha (mulAlpha (mulAlpha (mulAlpha (mulAlpha (mulAlpha a)))))) =
      toAdjoin a * α ^ 6 := by
    rw [toAdjoin_mulAlpha, h5]; ring
  have hite : ∀ (c : Bool) (x y : GF128),
      toAdjoin (if c then add x y else x) = toAdjoin x + if c then toAdjoin y else 0 := by
    intro c x y
    cases c <;> simp [toAdjoin_add]
  unfold mul
  dsimp only
  rw [hite, hite, hite, hite, hite, hite]
  have h0 : toAdjoin (if b.b0 then a else zero) = if b.b0 then toAdjoin a else 0 := by
    cases b.b0 <;> simp [toAdjoin_zero]
  rw [h0, h1, h2, h3, h4, h5, h6]
  conv_rhs => arg 2; unfold toAdjoin
  simp only [mul_add, mul_ite_right, mul_one]
  rfl

private theorem toAdjoin_powStep : ∀ (fuel : ℕ) (acc base : GF128) (n : ℕ),
    n < 2 ^ fuel → toAdjoin (powStep fuel acc base n) = toAdjoin acc * (toAdjoin base) ^ n
  | 0, acc, base, n, hn => by
    have hn0 : n = 0 := by omega
    subst hn0
    simp [powStep]
  | fuel + 1, acc, base, n, hn => by
    unfold powStep
    split_ifs with h0 hodd
    · subst h0; simp
    · have hhalf : n / 2 < 2 ^ fuel := by
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
        omega
      rw [toAdjoin_powStep fuel _ _ _ hhalf, toAdjoin_mul, toAdjoin_mul]
      have hdecomp : n = 2 * (n / 2) + 1 := by omega
      conv_rhs => rw [hdecomp]
      rw [pow_add, pow_one, mul_comm 2 (n / 2), pow_mul]
      ring
    · have hhalf : n / 2 < 2 ^ fuel := by
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
        omega
      rw [toAdjoin_powStep fuel _ _ _ hhalf, toAdjoin_mul]
      have hdecomp : n = 2 * (n / 2) := by omega
      conv_rhs => rw [hdecomp]
      rw [mul_comm 2 (n / 2), pow_mul]
      ring

private theorem toAdjoin_pow (a : GF128) (n : ℕ) :
    toAdjoin (pow a n) = (toAdjoin a) ^ n := by
  unfold pow
  rw [toAdjoin_powStep n one a n Nat.lt_two_pow_self, toAdjoin_one, one_mul]

private theorem toAdjoin_inv (a : GF128) : toAdjoin (inv a) = (toAdjoin a) ^ 126 := by
  simp only [inv, toAdjoin_mul]
  ring

private theorem toAdjoin_injective : Function.Injective toAdjoin := by
  intro a b hab
  let pb := AdjoinRoot.powerBasis poly7_ne_zero
  have hdim : pb.dim = 7 := by
    rw [AdjoinRoot.powerBasis_dim, poly7_natDegree]
  let bitOf : GF128 → Fin pb.dim → ZMod 2 := fun x i =>
    let cond := match i.1 with
      | 0 => x.b0 | 1 => x.b1 | 2 => x.b2 | 3 => x.b3
      | 4 => x.b4 | 5 => x.b5 | _ => x.b6
    if cond then 1 else 0
  have hsmul_bool : ∀ (c : Bool) (v : AdjoinRoot poly7),
      (if c = true then (1 : ZMod 2) else 0) • v = if c = true then v else 0 := by
    intro c v
    cases c <;> simp
  have hrep : ∀ x : GF128, toAdjoin x = ∑ i : Fin pb.dim, bitOf x i • pb.basis i := by
    intro x
    have hsum7 : ∑ i : Fin pb.dim, bitOf x i • pb.basis i =
        ∑ i : Fin 7, bitOf x ⟨i.1, by omega⟩ • pb.basis ⟨i.1, by omega⟩ := by
      refine Finset.sum_bij (fun i _ => (⟨i.1, by omega⟩ : Fin 7)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h
        exact Fin.ext (congrArg (fun j : Fin 7 => j.1) h)
      · intro j _; exact ⟨⟨j.1, by omega⟩, Finset.mem_univ _, by ext; rfl⟩
      · intro i _; rfl
    rw [hsum7, Fin.sum_univ_seven]
    have hbi : ∀ k (hk : k < pb.dim), pb.basis ⟨k, hk⟩ = (AdjoinRoot.root poly7) ^ k := by
      intro k hk
      rw [pb.basis_eq_pow]
      rfl
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 7).1 = 3 from rfl,
      show (4 : Fin 7).1 = 4 from rfl, show (5 : Fin 7).1 = 5 from rfl,
      show (6 : Fin 7).1 = 6 from rfl, hbi, bitOf, pow_zero, pow_one, hsmul_bool, toAdjoin]
  rw [hrep a, hrep b] at hab
  have hdiff : ∑ i : Fin pb.dim, (bitOf a i - bitOf b i) • pb.basis i = 0 := by
    simp_rw [sub_smul]
    rw [Finset.sum_sub_distrib, hab, sub_self]
  have hcoeff := Fintype.linearIndependent_iff.mp pb.basis.linearIndependent
    (fun i => bitOf a i - bitOf b i) hdiff
  have heq_bit : ∀ k (hk : k < pb.dim), bitOf a ⟨k, hk⟩ = bitOf b ⟨k, hk⟩ := fun k hk =>
    sub_eq_zero.mp (hcoeff ⟨k, hk⟩)
  have hbool : ∀ (x y : Bool), ((if x then (1 : ZMod 2) else 0) = if y then 1 else 0) → x = y := by
    intro x y h
    cases x <;> cases y <;> first | rfl | (simp at h)
  ext
  · exact hbool a.b0 b.b0 (by simpa [bitOf] using heq_bit 0 (by omega))
  · exact hbool a.b1 b.b1 (by simpa [bitOf] using heq_bit 1 (by omega))
  · exact hbool a.b2 b.b2 (by simpa [bitOf] using heq_bit 2 (by omega))
  · exact hbool a.b3 b.b3 (by simpa [bitOf] using heq_bit 3 (by omega))
  · exact hbool a.b4 b.b4 (by simpa [bitOf] using heq_bit 4 (by omega))
  · exact hbool a.b5 b.b5 (by simpa [bitOf] using heq_bit 5 (by omega))
  · exact hbool a.b6 b.b6 (by simpa [bitOf] using heq_bit 6 (by omega))

private theorem toAdjoin_surjective : Function.Surjective toAdjoin := by
  let pb := AdjoinRoot.powerBasis poly7_ne_zero
  have hdim : pb.dim = 7 := by
    rw [AdjoinRoot.powerBasis_dim, poly7_natDegree]
  intro y
  let c := pb.basis.repr y
  refine ⟨⟨decide (c ⟨0, by omega⟩ ≠ 0), decide (c ⟨1, by omega⟩ ≠ 0),
           decide (c ⟨2, by omega⟩ ≠ 0), decide (c ⟨3, by omega⟩ ≠ 0),
           decide (c ⟨4, by omega⟩ ≠ 0), decide (c ⟨5, by omega⟩ ≠ 0),
           decide (c ⟨6, by omega⟩ ≠ 0)⟩, ?_⟩
  have hy : y = ∑ i : Fin pb.dim, c i • pb.basis i := (pb.basis.sum_repr y).symm
  rw [hy]
  have hsum7 : ∑ i : Fin pb.dim, c i • pb.basis i =
      ∑ i : Fin 7, c ⟨i.1, by omega⟩ • pb.basis ⟨i.1, by omega⟩ := by
    refine Finset.sum_bij (fun i _ => (⟨i.1, by omega⟩ : Fin 7)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h
      exact Fin.ext (congrArg (fun j : Fin 7 => j.1) h)
    · intro j _; exact ⟨⟨j.1, by omega⟩, Finset.mem_univ _, by ext; rfl⟩
    · intro i _; rfl
  rw [hsum7, Fin.sum_univ_seven]
  have hbi : ∀ k (hk : k < pb.dim), pb.basis ⟨k, hk⟩ = (AdjoinRoot.root poly7) ^ k := by
    intro k hk
    rw [pb.basis_eq_pow]
    rfl
  have hsmul : ∀ (z : ZMod 2) (v : AdjoinRoot poly7),
      (if decide (z ≠ 0) = true then v else 0) = z • v := by
    intro z v
    rcases zmod2_eq_zero_or_one z with rfl | rfl
    · simp
    · simp
  simp only [toAdjoin, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 7).1 = 3 from rfl, show (4 : Fin 7).1 = 4 from rfl,
    show (5 : Fin 7).1 = 5 from rfl, show (6 : Fin 7).1 = 6 from rfl,
    hbi, pow_zero, pow_one, hsmul]

private theorem mul_inv_cancel_aux (a : GF128) (ha : a ≠ zero) : mul a (inv a) = one := by
  have : Fact (Irreducible poly7) := ⟨irreducible_poly7⟩
  let e : GF128 ≃ AdjoinRoot poly7 := Equiv.ofBijective toAdjoin
    ⟨toAdjoin_injective, toAdjoin_surjective⟩
  have : Fintype (AdjoinRoot poly7) := Fintype.ofEquiv GF128 e
  have hcard : Fintype.card (AdjoinRoot poly7) = 128 := by
    rw [Fintype.card_congr e.symm, card_eq]
  have hne : toAdjoin a ≠ 0 := by
    intro h0
    exact ha (toAdjoin_injective (h0.trans toAdjoin_zero.symm))
  have hpow : (toAdjoin a) ^ 127 = 1 := by
    have h := FiniteField.pow_card_sub_one_eq_one (toAdjoin a) hne
    rw [hcard] at h
    exact h
  apply toAdjoin_injective
  rw [toAdjoin_mul, toAdjoin_inv, toAdjoin_one, ← pow_succ', hpow]

private theorem inv_zero_aux : inv zero = zero := rfl

private theorem add_assoc_aux (a b c : GF128) : add (add a b) c = add a (add b c) :=
  toAdjoin_injective (by simp [toAdjoin_add, add_assoc])

private theorem zero_add_aux (a : GF128) : add zero a = a :=
  toAdjoin_injective (by simp [toAdjoin_add, toAdjoin_zero])

private theorem add_zero_aux (a : GF128) : add a zero = a :=
  toAdjoin_injective (by simp [toAdjoin_add, toAdjoin_zero])

private theorem add_comm_aux (a b : GF128) : add a b = add b a :=
  toAdjoin_injective (by simp [toAdjoin_add, add_comm])

private theorem neg_add_cancel_aux (a : GF128) : add a a = zero := by
  have hchar : CharP (AdjoinRoot poly7) 2 := charP_adjoinRoot
  exact toAdjoin_injective (by simp [toAdjoin_add, toAdjoin_zero, CharTwo.add_self_eq_zero])

private theorem mul_assoc_aux (a b c : GF128) : mul (mul a b) c = mul a (mul b c) :=
  toAdjoin_injective (by simp [toAdjoin_mul, mul_assoc])

private theorem one_mul_aux (a : GF128) : mul one a = a :=
  toAdjoin_injective (by simp [toAdjoin_mul, toAdjoin_one])

private theorem mul_one_aux (a : GF128) : mul a one = a :=
  toAdjoin_injective (by simp [toAdjoin_mul, toAdjoin_one])

private theorem mul_comm_aux (a b : GF128) : mul a b = mul b a :=
  toAdjoin_injective (by simp [toAdjoin_mul, mul_comm])

private theorem left_distrib_aux (a b c : GF128) :
    mul a (add b c) = add (mul a b) (mul a c) :=
  toAdjoin_injective (by simp [toAdjoin_mul, toAdjoin_add, left_distrib])

private theorem right_distrib_aux (a b c : GF128) :
    mul (add a b) c = add (mul a c) (mul b c) :=
  toAdjoin_injective (by simp [toAdjoin_mul, toAdjoin_add, right_distrib])

private theorem zero_mul_aux (a : GF128) : mul zero a = zero :=
  toAdjoin_injective (by simp [toAdjoin_mul, toAdjoin_zero])

private theorem mul_zero_aux (a : GF128) : mul a zero = zero :=
  toAdjoin_injective (by simp [toAdjoin_mul, toAdjoin_zero])

private theorem pow_zero_aux (a : GF128) : pow a 0 = one := rfl

private theorem pow_succ_aux (n : ℕ) (a : GF128) : pow a (n + 1) = mul (pow a n) a :=
  toAdjoin_injective (by rw [toAdjoin_pow, toAdjoin_mul, toAdjoin_pow, pow_succ])

private theorem nsmul_zero_aux (a : GF128) : (if 0 % 2 = 0 then zero else a) = zero := rfl

private theorem nsmul_succ_aux (n : ℕ) (a : GF128) :
    (if (n + 1) % 2 = 0 then zero else a) = add (if n % 2 = 0 then zero else a) a := by
  have h := Nat.mod_two_eq_zero_or_one n
  rcases h with h0 | h1
  · have h' : (n + 1) % 2 = 1 := by omega
    simp [h0, h', zero_add_aux]
  · have h' : (n + 1) % 2 = 0 := by omega
    simp [h1, h', neg_add_cancel_aux]

private theorem zsmul_zero_aux (a : GF128) :
    (if (0 : ℤ).natAbs % 2 = 0 then zero else a) = zero := rfl

private theorem zsmul_succ_aux (n : ℕ) (a : GF128) :
    (if ((n + 1 : ℕ) : ℤ).natAbs % 2 = 0 then zero else a) =
      add (if (n : ℤ).natAbs % 2 = 0 then zero else a) a := by
  rw [Int.natAbs_natCast, Int.natAbs_natCast]
  exact nsmul_succ_aux n a

private theorem zsmul_neg_aux (n : ℕ) (a : GF128) :
    (if (Int.negSucc n).natAbs % 2 = 0 then zero else a) =
      (if ((n + 1 : ℕ) : ℤ).natAbs % 2 = 0 then zero else a) := rfl

private theorem natCast_zero_aux : (if 0 % 2 = 0 then zero else one) = zero := rfl

private theorem natCast_succ_aux (n : ℕ) :
    (if (n + 1) % 2 = 0 then zero else one) = add (if n % 2 = 0 then zero else one) one :=
  nsmul_succ_aux n one

private theorem intCast_ofNat_aux (n : ℕ) :
    (if (n : ℤ).natAbs % 2 = 0 then zero else one) = if n % 2 = 0 then zero else one := rfl

private theorem intCast_negSucc_aux (n : ℕ) :
    (if (Int.negSucc n).natAbs % 2 = 0 then zero else one) =
      (if (n + 1) % 2 = 0 then zero else one) := rfl

/-- Single unified computable `Field` instance on `GF128` (zero CommRing/Field diamond). -/
public instance instField : Field GF128 where
  add := add
  zero := zero
  neg := fun a => a
  sub := add
  mul := mul
  one := one
  inv := inv
  div := fun a b => mul a (inv b)
  nsmul := fun n a => if n % 2 = 0 then zero else a
  zsmul := fun z a => if z.natAbs % 2 = 0 then zero else a
  npow := fun n a => pow a n
  natCast := fun n => if n % 2 = 0 then zero else one
  intCast := fun z => if z.natAbs % 2 = 0 then zero else one
  nnqsmul := _
  qsmul := _
  add_assoc := by intro a b c; exact add_assoc_aux a b c
  zero_add := by intro a; exact zero_add_aux a
  add_zero := by intro a; exact add_zero_aux a
  add_comm := by intro a b; exact add_comm_aux a b
  neg_add_cancel := by intro a; exact neg_add_cancel_aux a
  sub_eq_add_neg := fun _ _ => rfl
  nsmul_zero := by intro a; exact nsmul_zero_aux a
  nsmul_succ := by intro n a; exact nsmul_succ_aux n a
  zsmul_zero' := by intro a; exact zsmul_zero_aux a
  zsmul_succ' := by intro n a; exact zsmul_succ_aux n a
  zsmul_neg' := by intro n a; exact zsmul_neg_aux n a
  mul_assoc := by intro a b c; exact mul_assoc_aux a b c
  one_mul := by intro a; exact one_mul_aux a
  mul_one := by intro a; exact mul_one_aux a
  mul_comm := by intro a b; exact mul_comm_aux a b
  left_distrib := by intro a b c; exact left_distrib_aux a b c
  right_distrib := by intro a b c; exact right_distrib_aux a b c
  zero_mul := by intro a; exact zero_mul_aux a
  mul_zero := by intro a; exact mul_zero_aux a
  npow_zero := by intro a; exact pow_zero_aux a
  npow_succ := by intro n a; exact pow_succ_aux n a
  natCast_zero := by exact natCast_zero_aux
  natCast_succ := by intro n; exact natCast_succ_aux n
  intCast_ofNat := by intro n; exact intCast_ofNat_aux n
  intCast_negSucc := by intro n; exact intCast_negSucc_aux n
  exists_pair_ne := ⟨zero, one, by decide⟩
  mul_inv_cancel := by intro a ha; exact mul_inv_cancel_aux a ha
  inv_zero := by exact inv_zero_aux
  div_eq_mul_inv := fun _ _ => rfl

/-- `GF128` has characteristic 2. -/
public instance instCharP : CharP GF128 2 := by
  rw [charP_iff]
  intro n
  change (if n % 2 = 0 then zero else one) = zero ↔ 2 ∣ n
  rw [Nat.dvd_iff_mod_eq_zero]
  by_cases h : n % 2 = 0
  · simp [h]
  · simp only [h, ↓reduceIte, iff_false]
    decide

/-- Explicit ring isomorphism `GF128 ≃+* AdjoinRoot poly7`. -/
public noncomputable def ringEquivAdjoinRoot : GF128 ≃+* AdjoinRoot poly7 :=
  RingEquiv.ofBijective
    ({ toFun := toAdjoin
       map_one' := toAdjoin_one
       map_mul' := toAdjoin_mul
       map_zero' := toAdjoin_zero
       map_add' := toAdjoin_add } : GF128 →+* AdjoinRoot poly7)
    ⟨toAdjoin_injective, toAdjoin_surjective⟩

/-- `GF128` is isomorphic as a ring to Mathlib's canonical `GaloisField 2 7`. -/
public theorem nonempty_ringEquiv_galoisField : Nonempty (GF128 ≃+* GaloisField 2 7) := by
  classical
  have : Fintype (GaloisField 2 7) := Fintype.ofFinite (GaloisField 2 7)
  have hcard : Fintype.card GF128 = Fintype.card (GaloisField 2 7) := by
    rw [card_eq, ← Nat.card_eq_fintype_card, GaloisField.card 2 7 (by decide)]
    norm_num
  exact ⟨FiniteField.ringEquivOfCardEq hcard⟩

/-- The Frobenius map `frobenius GF128 2` satisfies `(frobenius GF128 2)^[m] ≠ id` for
`1 ≤ m < 4`, so `Z(A_4(GF128, Frob)) = { S(0, 0, 0, c) }`. -/
public theorem center_genSuzuki_four_gf128 :
    Subgroup.center (GenSuzuki GF128 4 (frobenius GF128 2)) =
      lastCoordSubgroup GF128 4 (frobenius GF128 2) := by
  rw [center_eq_lastCoordSubgroup_iff (by omega)]
  intro m hm1 hm4
  refine ⟨alpha, ?_⟩
  interval_cases m
  · decide
  · decide
  · decide

end GF128

end Papers.arxiv_2504_11804
