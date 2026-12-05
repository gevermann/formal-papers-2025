module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linh Dinh, Neil J. Ross, "Contributions to
   the Theory of Clifford-Cyclotomic Circuits", arXiv:2508.14674,
   https://arxiv.org/abs/2508.14674, DOI: https://doi.org/10.4204/EPTCS.426.9. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_14674.Rings
public import Mathlib.RingTheory.Ideal.Prime
public import Mathlib.Algebra.GroupWithZero.Associated

import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Appendix A and Unit-Modulus Elements of `ℛ_{16}`

This module formalizes Appendix A (`app:lengthone`) and Lemma 6.2 (`lem:dyadicunit`) of
Linh Dinh & Neil J. Ross, *Contributions to the Theory of Clifford-Cyclotomic Circuits*
(`arXiv:2508.14674`).

## Main results

* `prop_assocdiv`, `prop_assocdiv_counterexample`: Proposition `prop:assocdiv` (repaired for
  integral domains, together with a counterexample for general commutative rings).
* `lem_primeideal`, `lem_primeideal_counterexample`: Proposition `lem:primeideal` (repaired
  with `u ≠ 0`, together with the counterexample `u = 0` in `ℤ`).
* `lem_deltaassoc`: Lemma `lem:deltaassoc` (`1 - ζ_a^b` and `1 - ζ_a` are associates in
  `ℤ[ζ_a]` whenever `gcd(a, b) = 1`).
* `lem_dyadicunit`: Lemma 6.2 (`lem:dyadicunit`: every `u ∈ ℛ_{16}` with `‖u‖ = 1` is a power
  `ζ_{16}^ℓ` with `0 ≤ ℓ ≤ 15`).
-/

public section

namespace Papers.arxiv_2508_14674

/-! ### Appendix A, Propositions `prop:assocdiv` and `lem:primeideal` -/

/-- Appendix A, Proposition `prop:assocdiv` (repaired for integral domains): in an integral
domain `R`, `u` and `v` are associates if and only if `u ∣ v` and `v ∣ u`. -/
theorem prop_assocdiv {R : Type*} [CommRing R] [IsDomain R] (u v : R) :
    Associated u v ↔ u ∣ v ∧ v ∣ u := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨dvd_mul_right u _, ⟨(w⁻¹ : Rˣ), by simp [mul_assoc]⟩⟩
  · rintro ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
    by_cases hu : u = 0
    · subst hu; simp
    · have hab : u * (1 - a * b) = 0 := by
        calc u * (1 - a * b) = u - u * a * b := by ring
          _ = u - u := by rw [← hb]
          _ = 0 := sub_self u
      have h1 : a * b = 1 := (sub_eq_zero.mp ((mul_eq_zero.mp hab).resolve_left hu)).symm
      exact ⟨⟨a, b, h1, by rw [mul_comm, h1]⟩, rfl⟩

/-- Trivial square-zero extension `ℤ[X] ⋉ ℚ` where `X` acts on `ℚ` by `1/2`, used to refute the
unqualified commutative-ring statement of `prop:assocdiv`. -/
@[ext]
private structure DualPolyQ where
  fst : Polynomial ℤ
  snd : ℚ

private noncomputable def evalHalf : Polynomial ℤ →+* ℚ :=
  Polynomial.eval₂RingHom (Int.castRingHom ℚ) (1 / 2)

private noncomputable instance instZeroDualPolyQ : Zero DualPolyQ := ⟨⟨0, 0⟩⟩
private noncomputable instance instOneDualPolyQ : One DualPolyQ := ⟨⟨1, 0⟩⟩
private noncomputable instance instAddDualPolyQ : Add DualPolyQ :=
  ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
private noncomputable instance instNegDualPolyQ : Neg DualPolyQ := ⟨fun x => ⟨-x.fst, -x.snd⟩⟩
private noncomputable instance instMulDualPolyQ : Mul DualPolyQ :=
  ⟨fun x y => ⟨x.fst * y.fst, evalHalf x.fst * y.snd + evalHalf y.fst * x.snd⟩⟩

private noncomputable instance instCommRingDualPolyQ : CommRing DualPolyQ where
  add_assoc a b c := DualPolyQ.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := DualPolyQ.ext (zero_add _) (zero_add _)
  add_zero a := DualPolyQ.ext (add_zero _) (add_zero _)
  add_comm a b := DualPolyQ.ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel a := DualPolyQ.ext (neg_add_cancel _) (neg_add_cancel _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := by
    apply DualPolyQ.ext
    · exact mul_assoc _ _ _
    · change evalHalf (a.fst * b.fst) * c.snd +
          evalHalf c.fst * (evalHalf a.fst * b.snd + evalHalf b.fst * a.snd) =
        evalHalf a.fst * (evalHalf b.fst * c.snd + evalHalf c.fst * b.snd) +
          evalHalf (b.fst * c.fst) * a.snd
      simp only [map_mul]
      ring
  one_mul a := by
    apply DualPolyQ.ext
    · exact one_mul _
    · change evalHalf 1 * a.snd + evalHalf a.fst * 0 = a.snd
      simp
  mul_one a := by
    apply DualPolyQ.ext
    · exact mul_one _
    · change evalHalf a.fst * 0 + evalHalf 1 * a.snd = a.snd
      simp
  left_distrib a b c := by
    apply DualPolyQ.ext
    · exact left_distrib _ _ _
    · change evalHalf a.fst * (b.snd + c.snd) + evalHalf (b.fst + c.fst) * a.snd =
        (evalHalf a.fst * b.snd + evalHalf b.fst * a.snd) +
        (evalHalf a.fst * c.snd + evalHalf c.fst * a.snd)
      simp only [map_add]
      ring
  right_distrib a b c := by
    apply DualPolyQ.ext
    · exact right_distrib _ _ _
    · change evalHalf (a.fst + b.fst) * c.snd + evalHalf c.fst * (a.snd + b.snd) =
        (evalHalf a.fst * c.snd + evalHalf c.fst * a.snd) +
        (evalHalf b.fst * c.snd + evalHalf c.fst * b.snd)
      simp only [map_add]
      ring
  zero_mul a := by
    apply DualPolyQ.ext
    · exact zero_mul _
    · change evalHalf 0 * a.snd + evalHalf a.fst * 0 = 0
      simp
  mul_zero a := by
    apply DualPolyQ.ext
    · exact mul_zero _
    · change evalHalf a.fst * 0 + evalHalf 0 * a.snd = 0
      simp
  mul_comm a b := by
    apply DualPolyQ.ext
    · exact mul_comm _ _
    · change evalHalf a.fst * b.snd + evalHalf b.fst * a.snd =
        evalHalf b.fst * a.snd + evalHalf a.fst * b.snd
      ring

/-- Counterexample showing Appendix A `prop:assocdiv` fails for general commutative rings with
identity without an integral-domain hypothesis: in `ℤ[X] ⋉ ℚ` (with `X` acting as `1/2`),
`u = (0, 1)` and `v = (0, 2)` mutually divide each other yet are not associates. -/
theorem prop_assocdiv_counterexample :
    ∃ (R : Type) (_ : CommRing R) (u v : R), u ∣ v ∧ v ∣ u ∧ ¬ Associated u v := by
  refine ⟨DualPolyQ, instCommRingDualPolyQ, ⟨0, 1⟩, ⟨0, 2⟩, ?_, ?_, ?_⟩
  · refine ⟨⟨Polynomial.C 2, 0⟩, ?_⟩
    apply DualPolyQ.ext
    · change (0 : Polynomial ℤ) = 0 * Polynomial.C 2; simp
    · change (2 : ℚ) = evalHalf 0 * 0 + evalHalf (Polynomial.C 2) * 1; simp [evalHalf]
  · refine ⟨⟨Polynomial.X, 0⟩, ?_⟩
    apply DualPolyQ.ext
    · change (0 : Polynomial ℤ) = 0 * Polynomial.X; simp
    · change (1 : ℚ) = evalHalf 0 * 0 + evalHalf Polynomial.X * 2; simp [evalHalf]
  · rintro ⟨w, hw⟩
    have hmul1 : (w : DualPolyQ).fst * (w⁻¹ : DualPolyQˣ).1.fst = 1 :=
      congrArg DualPolyQ.fst w.mul_inv
    have hunit : IsUnit (w : DualPolyQ).fst :=
      isUnit_iff_exists_inv.mpr ⟨(w⁻¹ : DualPolyQˣ).1.fst, hmul1⟩
    have hp_pm : (w : DualPolyQ).fst = 1 ∨ (w : DualPolyQ).fst = -1 := by
      rcases Polynomial.isUnit_iff.mp hunit with ⟨c, hc_unit, hc_eq⟩
      rcases Int.isUnit_iff.mp hc_unit with rfl | rfl
      · left; simpa using hc_eq.symm
      · right; simpa using hc_eq.symm
    have hsnd : evalHalf 0 * (w : DualPolyQ).snd + evalHalf (w : DualPolyQ).fst * 1 = 2 :=
      congrArg DualPolyQ.snd hw
    simp only [map_zero, zero_mul, zero_add, mul_one] at hsnd
    rcases hp_pm with h1 | h1
    · rw [h1, map_one] at hsnd; norm_num at hsnd
    · rw [h1, map_neg, map_one] at hsnd; norm_num at hsnd

/-- Appendix A, Proposition `lem:primeideal` (repaired with `u ≠ 0`): in a commutative ring `R`
with identity, a nonzero element `u ∈ R` is prime if and only if the principal ideal `(u)` is
prime. -/
theorem lem_primeideal {R : Type*} [CommRing R] {u : R} (hu : u ≠ 0) :
    Prime u ↔ (Ideal.span ({u} : Set R)).IsPrime :=
  (Ideal.span_singleton_prime hu).symm

/-- Counterexample showing Appendix A `lem:primeideal` requires `u ≠ 0`: in `ℤ`, the ideal
`(0)` is prime while `0` is not a prime element. -/
theorem lem_primeideal_counterexample :
    (Ideal.span ({(0 : ℤ)} : Set ℤ)).IsPrime ∧ ¬ Prime (0 : ℤ) := by
  refine ⟨?_, not_prime_zero⟩
  rw [Ideal.span_singleton_zero]
  refine ⟨by simp, fun {a b} hab => ?_⟩
  rw [Ideal.mem_bot] at hab ⊢
  exact mul_eq_zero.mp hab

/-! ### Appendix A, Lemma `lem:deltaassoc` -/

/-- Appendix A, Lemma `lem:deltaassoc`: for `a, b ∈ ℕ` with `gcd(a, b) = 1`, `1 - ζ_a^b` and
`1 - ζ_a` are associates in `ℤ[ζ_a]`. -/
theorem lem_deltaassoc {a b : ℕ} (hab : Nat.Coprime a b) :
    Associated
      (⟨1 - zeta a ^ b, sub_mem (one_mem _) (pow_mem (zeta_mem_cycloInt a) b)⟩ : cycloInt a)
      (⟨1 - zeta a, sub_mem (one_mem _) (zeta_mem_cycloInt a)⟩ : cycloInt a) := by
  by_cases ha : a = 0
  · subst ha
    have hb : b = 1 := by simpa using hab
    subst hb
    simp
  · have hprim_C : IsPrimitiveRoot (zeta a) a := isPrimitiveRoot_zeta ha
    let z : cycloInt a := ⟨zeta a, zeta_mem_cycloInt a⟩
    have hprim : IsPrimitiveRoot z a :=
      IsPrimitiveRoot.of_map_of_injective (f := (cycloInt a).subtype) hprim_C Subtype.val_injective
    have hassoc : Associated (z - 1) (z ^ b - 1) :=
      hprim.associated_sub_one_pow_sub_one_of_coprime hab.symm
    have hneg1 : Associated (1 - z) (z - 1) := ⟨-1, by simp⟩
    have hneg2 : Associated (z ^ b - 1) (1 - z ^ b) := ⟨-1, by simp⟩
    exact (hneg1.trans (hassoc.trans hneg2)).symm

/-! ### Lemma 6.2 (`lem:dyadicunit`) -/

/-- Basis representation of `ℤ[ζ_{16}]` indexed by `Fin 8`. -/
private theorem cycloInt16_basis_existsUnique {u : ℂ} (hu : u ∈ cycloInt 16) :
    ∃! a : Fin 8 → ℤ, u = ∑ j : Fin 8, (a j : ℂ) * zeta 16 ^ j.val := by
  have h16 : (16 : ℕ) ≠ 0 := by norm_num
  have htot : Nat.totient 16 = 8 := by decide
  let e : Fin 8 ≃ Fin (Nat.totient 16) := (finCongr htot).symm
  rcases cycloInt_basis_existsUnique h16 hu with ⟨a₀, ha₀, huniq⟩
  refine ⟨a₀ ∘ e, ?_, ?_⟩
  · dsimp only
    rw [ha₀]
    symm
    refine Fintype.sum_equiv e _ _ fun j => ?_
    simp [e]
  · intro a ha
    have ha' : u = ∑ k : Fin (Nat.totient 16), ((a (e.symm k) : ℤ) : ℂ) * zeta 16 ^ k.val := by
      rw [ha]
      refine Fintype.sum_equiv e _ _ fun j => ?_
      simp [e]
    have hEq := huniq (a ∘ e.symm) ha'
    funext j
    simpa [e] using congrFun hEq (e j)

/-- `1 - ζ_{16}` is a prime element in `ℤ[ζ_{16}]`. -/
private theorem prime_one_sub_zeta_sixteen :
    Prime (⟨1 - zeta 16, sub_mem (one_mem _) (zeta_mem_cycloInt 16)⟩ : cycloInt 16) := by
  let χ : cycloInt 16 := ⟨1 - zeta 16, sub_mem (one_mem _) (zeta_mem_cycloInt 16)⟩
  let z : cycloInt 16 := ⟨zeta 16, zeta_mem_cycloInt 16⟩
  have h2dvd : χ ∣ (2 : cycloInt 16) := by
    refine ⟨∑ j ∈ Finset.range 8, z ^ j, ?_⟩
    apply Subtype.ext
    change (2 : ℂ) = (1 - zeta 16) * ∑ j ∈ Finset.range 8, zeta 16 ^ j
    have hgeom : (∑ j ∈ Finset.range 8, zeta 16 ^ j) * (zeta 16 - 1) = zeta 16 ^ 8 - 1 :=
      geom_sum_mul (zeta 16) 8
    rw [zeta_sixteen_pow_eight] at hgeom
    calc (2 : ℂ) = -(-1 - 1) := by norm_num
      _ = -((∑ j ∈ Finset.range 8, zeta 16 ^ j) * (zeta 16 - 1)) := by rw [hgeom]
      _ = (1 - zeta 16) * ∑ j ∈ Finset.range 8, zeta 16 ^ j := by ring
  let coeff16 (u : cycloInt 16) : Fin 8 → ℤ := (cycloInt16_basis_existsUnique u.2).choose
  have hspec (u : cycloInt 16) :
      (u : ℂ) = ∑ j : Fin 8, (coeff16 u j : ℂ) * zeta 16 ^ j.val :=
    (cycloInt16_basis_existsUnique u.2).choose_spec.1
  have huniq (u : cycloInt 16) (a : Fin 8 → ℤ)
      (ha : (u : ℂ) = ∑ j : Fin 8, (a j : ℂ) * zeta 16 ^ j.val) :
      a = coeff16 u :=
    (cycloInt16_basis_existsUnique u.2).choose_spec.2 a ha
  let ε (u : cycloInt 16) : ZMod 2 := ∑ j : Fin 8, (coeff16 u j : ZMod 2)
  have hpow_sub : ∀ k : ℕ, χ ∣ (z ^ k - 1) := by
    intro k
    refine ⟨-(∑ i ∈ Finset.range k, z ^ i), ?_⟩
    have hgeom : (∑ i ∈ Finset.range k, z ^ i) * (z - 1) = z ^ k - 1 := geom_sum_mul z k
    have hχ : χ = -(z - 1) := by apply Subtype.ext; simp [χ, z]
    rw [hχ]
    linear_combination -hgeom
  have hε_congr : ∀ u : cycloInt 16, ∃ q : cycloInt 16,
      u = ((∑ j : Fin 8, coeff16 u j : ℤ) : cycloInt 16) + χ * q := by
    intro u
    have hu_eq : u = ∑ j : Fin 8, (coeff16 u j : cycloInt 16) * z ^ j.val := by
      apply Subtype.ext
      simpa [z] using hspec u
    have hdiff : u - ((∑ j : Fin 8, coeff16 u j : ℤ) : cycloInt 16) =
        ∑ j : Fin 8, (coeff16 u j : cycloInt 16) * (z ^ j.val - 1) := by
      have h1 : ∑ j : Fin 8, (coeff16 u j : cycloInt 16) * z ^ j.val -
          ∑ j : Fin 8, (coeff16 u j : cycloInt 16) =
          ∑ j : Fin 8, (coeff16 u j : cycloInt 16) * (z ^ j.val - 1) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [Int.cast_sum, ← h1, ← hu_eq]
    have hdvd : χ ∣ (u - ((∑ j : Fin 8, coeff16 u j : ℤ) : cycloInt 16)) := by
      rw [hdiff]
      exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hpow_sub j.val) _
    rcases hdvd with ⟨q, hq⟩
    exact ⟨q, eq_add_of_sub_eq' hq⟩
  have hχ_mem_iff (u : cycloInt 16) : χ ∣ u ↔ ε u = 0 := by
    constructor
    · rintro ⟨q, rfl⟩
      let a := coeff16 q
      let b : Fin 8 → ℤ := fun j =>
        match j with
        | ⟨0, _⟩ => a 0 + a 7
        | ⟨1, _⟩ => a 1 - a 0
        | ⟨2, _⟩ => a 2 - a 1
        | ⟨3, _⟩ => a 3 - a 2
        | ⟨4, _⟩ => a 4 - a 3
        | ⟨5, _⟩ => a 5 - a 4
        | ⟨6, _⟩ => a 6 - a 5
        | ⟨7, _⟩ => a 7 - a 6
      have hχq : ((χ * q : cycloInt 16) : ℂ) = ∑ j : Fin 8, (b j : ℂ) * zeta 16 ^ j.val := by
        change (1 - zeta 16) * (q : ℂ) = _
        rw [hspec q]
        rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
        change (1 - zeta 16) *
            ((a 0 : ℂ) * zeta 16 ^ 0 + (a 1 : ℂ) * zeta 16 ^ 1 +
             (a 2 : ℂ) * zeta 16 ^ 2 + (a 3 : ℂ) * zeta 16 ^ 3 +
             (a 4 : ℂ) * zeta 16 ^ 4 + (a 5 : ℂ) * zeta 16 ^ 5 +
             (a 6 : ℂ) * zeta 16 ^ 6 + (a 7 : ℂ) * zeta 16 ^ 7) =
            ((a 0 + a 7 : ℤ) : ℂ) * zeta 16 ^ 0 + ((a 1 - a 0 : ℤ) : ℂ) * zeta 16 ^ 1 +
            ((a 2 - a 1 : ℤ) : ℂ) * zeta 16 ^ 2 + ((a 3 - a 2 : ℤ) : ℂ) * zeta 16 ^ 3 +
            ((a 4 - a 3 : ℤ) : ℂ) * zeta 16 ^ 4 + ((a 5 - a 4 : ℤ) : ℂ) * zeta 16 ^ 5 +
            ((a 6 - a 5 : ℤ) : ℂ) * zeta 16 ^ 6 + ((a 7 - a 6 : ℤ) : ℂ) * zeta 16 ^ 7
        push_cast
        have h8 := zeta_sixteen_pow_eight
        calc (1 - zeta 16) *
            ((a 0 : ℂ) * zeta 16 ^ 0 + (a 1 : ℂ) * zeta 16 ^ 1 +
             (a 2 : ℂ) * zeta 16 ^ 2 + (a 3 : ℂ) * zeta 16 ^ 3 +
             (a 4 : ℂ) * zeta 16 ^ 4 + (a 5 : ℂ) * zeta 16 ^ 5 +
             (a 6 : ℂ) * zeta 16 ^ 6 + (a 7 : ℂ) * zeta 16 ^ 7)
            = ((a 0 : ℂ) + a 7) * zeta 16 ^ 0 + ((a 1 : ℂ) - a 0) * zeta 16 ^ 1 +
              ((a 2 : ℂ) - a 1) * zeta 16 ^ 2 + ((a 3 : ℂ) - a 2) * zeta 16 ^ 3 +
              ((a 4 : ℂ) - a 3) * zeta 16 ^ 4 + ((a 5 : ℂ) - a 4) * zeta 16 ^ 5 +
              ((a 6 : ℂ) - a 5) * zeta 16 ^ 6 + ((a 7 : ℂ) - a 6) * zeta 16 ^ 7 -
              (a 7 : ℂ) * (zeta 16 ^ 8 + 1) := by ring
          _ = _ := by rw [h8]; ring
      have hb_eq : b = coeff16 (χ * q) := huniq (χ * q) b hχq
      simp only [ε, ← hb_eq, Fin.sum_univ_eight, b, Int.cast_add, Int.cast_sub]
      have h2zero : (2 : ZMod 2) = 0 := by decide
      calc ((a 0 : ZMod 2) + a 7) + (a 1 - a 0) + (a 2 - a 1) + (a 3 - a 2) +
            (a 4 - a 3) + (a 5 - a 4) + (a 6 - a 5) + (a 7 - a 6)
          = 2 * (a 7 : ZMod 2) := by ring
        _ = 0 := by rw [h2zero, zero_mul]
    · intro hε
      rcases hε_congr u with ⟨q, hq⟩
      have heven : ((2 : ℕ) : ℤ) ∣ ∑ j : Fin 8, coeff16 u j := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa [ε] using hε
      rcases heven with ⟨k, hk⟩
      rw [hq, hk, Int.cast_mul, Int.cast_natCast, Nat.cast_ofNat]
      exact dvd_add (dvd_mul_of_dvd_left h2dvd _) (dvd_mul_right χ q)
  have hχ_ne_zero : χ ≠ 0 := by
    intro h0
    have hval : (1 : ℂ) - zeta 16 = 0 := congrArg Subtype.val h0
    have hz1 : zeta 16 = 1 := (sub_eq_zero.mp hval).symm
    have hord := (isPrimitiveRoot_zeta (n := 16) (by norm_num)).eq_orderOf
    rw [hz1, orderOf_one] at hord
    norm_num at hord
  have hχ_not_unit : ¬ IsUnit χ := by
    intro hu
    have h0 := (hχ_mem_iff 1).mp hu.dvd
    have hc1 : (fun j : Fin 8 => if j = 0 then (1 : ℤ) else 0) = coeff16 1 := by
      apply huniq
      simp
    simp only [ε, ← hc1, Fin.sum_univ_eight] at h0
    norm_num at h0
  refine ⟨hχ_ne_zero, hχ_not_unit, ?_⟩
  intro a b hab
  by_contra hneither
  push Not at hneither
  rcases hneither with ⟨ha, hb⟩
  have hεa : ε a ≠ 0 := mt (hχ_mem_iff a).mpr ha
  have hεb : ε b ≠ 0 := mt (hχ_mem_iff b).mpr hb
  have hzmod2 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  have ha1 : ε a = 1 := hzmod2 (ε a) hεa
  have hb1 : ε b = 1 := hzmod2 (ε b) hεb
  rcases hε_congr a with ⟨qa, hqa⟩
  rcases hε_congr b with ⟨qb, hqb⟩
  have ha_odd : ∃ ka : ℤ, ∑ j : Fin 8, coeff16 a j = 2 * ka + 1 := by
    have hsub : ((∑ j : Fin 8, coeff16 a j - 1 : ℤ) : ZMod 2) = 0 := by
      simp only [Int.cast_sub, Int.cast_sum, Int.cast_one]
      have : (∑ j : Fin 8, (coeff16 a j : ZMod 2)) = 1 := ha1
      rw [this, sub_self]
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hsub with ⟨ka, hka⟩
    exact ⟨ka, by omega⟩
  have hb_odd : ∃ kb : ℤ, ∑ j : Fin 8, coeff16 b j = 2 * kb + 1 := by
    have hsub : ((∑ j : Fin 8, coeff16 b j - 1 : ℤ) : ZMod 2) = 0 := by
      simp only [Int.cast_sub, Int.cast_sum, Int.cast_one]
      have : (∑ j : Fin 8, (coeff16 b j : ZMod 2)) = 1 := hb1
      rw [this, sub_self]
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hsub with ⟨kb, hkb⟩
    exact ⟨kb, by omega⟩
  rcases ha_odd with ⟨ka, hka⟩
  rcases hb_odd with ⟨kb, hkb⟩
  have ha_mod : χ ∣ (a - 1) := by
    rw [hqa, hka, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
    have : (2 : cycloInt 16) * (ka : cycloInt 16) + 1 + χ * qa - 1 =
        2 * (ka : cycloInt 16) + χ * qa := by ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_left h2dvd _) (dvd_mul_right χ qa)
  have hb_mod : χ ∣ (b - 1) := by
    rw [hqb, hkb, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
    have : (2 : cycloInt 16) * (kb : cycloInt 16) + 1 + χ * qb - 1 =
        2 * (kb : cycloInt 16) + χ * qb := by ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_left h2dvd _) (dvd_mul_right χ qb)
  have hdvd1 : χ ∣ (1 : cycloInt 16) := by
    have hident : (1 : cycloInt 16) = a * b - (a - 1) * b - (b - 1) := by ring
    rw [hident]
    exact dvd_sub (dvd_sub hab (dvd_mul_of_dvd_left ha_mod b)) hb_mod
  exact hχ_not_unit (isUnit_of_dvd_one hdvd1)

/-- If the sum of squares of `a : Fin n → ℤ` equals `1`, then exactly one entry is `±1` and the
rest are `0`. -/
private theorem sum_sq_eq_one_iff {n : ℕ} {a : Fin n → ℤ}
    (hsum : ∑ j : Fin n, a j ^ 2 = 1) :
    ∃ j₀ : Fin n, (a j₀ = 1 ∨ a j₀ = -1) ∧ ∀ i : Fin n, i ≠ j₀ → a i = 0 := by
  have hex : ∃ j₀ : Fin n, a j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    simp [hall] at hsum
  rcases hex with ⟨j₀, hj₀⟩
  have hsq_ge : 1 ≤ a j₀ ^ 2 := by
    have hcases : 1 ≤ a j₀ ∨ a j₀ ≤ -1 := by omega
    rcases hcases with h | h <;> nlinarith
  have hsplit : a j₀ ^ 2 + ∑ j ∈ Finset.univ.erase j₀, a j ^ 2 = 1 :=
    (Finset.add_sum_erase Finset.univ (fun j => a j ^ 2) (Finset.mem_univ j₀)).trans hsum
  have hrest_nn : 0 ≤ ∑ j ∈ Finset.univ.erase j₀, a j ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg (a j)
  have hj₀_sq : a j₀ ^ 2 = 1 := by linarith
  have hrest_z : ∑ j ∈ Finset.univ.erase j₀, a j ^ 2 = 0 := by linarith
  have hother : ∀ i : Fin n, i ≠ j₀ → a i = 0 := by
    intro i hi
    have hsq0 : a i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (a j))).mp hrest_z i
        (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    exact sq_eq_zero_iff.mp hsq0
  exact ⟨j₀, sq_eq_one_iff.mp hj₀_sq, hother⟩

/-- Section 6 & Appendix A, Lemma `lem:dyadicunit`: if `u ∈ ℛ_{16}` satisfies `‖u‖ = 1`, then
`u = ζ_{16}^ℓ` for some `0 ≤ ℓ ≤ 15`. -/
theorem lem_dyadicunit {u : ℂ} (hu : u ∈ ringR 16) (hnorm : ‖u‖ = 1) :
    ∃ l : ℕ, l ≤ 15 ∧ u = zeta 16 ^ l := by
  classical
  have h16 : (16 : ℕ) ≠ 0 := by norm_num
  let χ : cycloInt 16 := ⟨1 - zeta 16, sub_mem (one_mem _) (zeta_mem_cycloInt 16)⟩
  let z : cycloInt 16 := ⟨zeta 16, zeta_mem_cycloInt 16⟩
  have hχ_prime : Prime χ := prime_one_sub_zeta_sixteen
  have hχ_ne0 : (χ : ℂ) ≠ 0 := fun h0 => hχ_prime.ne_zero (Subtype.ext h0)
  have h8 := zeta_sixteen_pow_eight
  -- Step 1: `χ ^ 8` and `2` are associates in `ℤ[ζ_{16}]`.
  have hχ8_assoc_2 : Associated (χ ^ 8) (2 : cycloInt 16) := by
    have ha1 : Associated χ
        (⟨1 + zeta 16, add_mem (one_mem _) (zeta_mem_cycloInt 16)⟩ : cycloInt 16) := by
      have h := (lem_deltaassoc (a := 16) (b := 9) (by decide)).symm
      have h1p : (1 - zeta 16 ^ 9 : ℂ) = 1 + zeta 16 := by
        calc (1 - zeta 16 ^ 9 : ℂ) = 1 - zeta 16 * zeta 16 ^ 8 := by ring
          _ = 1 + zeta 16 := by rw [h8]; ring
      have heq : (⟨1 - zeta 16 ^ 9, sub_mem (one_mem _) (pow_mem (zeta_mem_cycloInt 16) 9)⟩ :
          cycloInt 16) = ⟨1 + zeta 16, add_mem (one_mem _) (zeta_mem_cycloInt 16)⟩ :=
        Subtype.ext h1p
      rwa [heq] at h
    have ha_sq : Associated (χ ^ 2)
        (⟨1 - zeta 16 ^ 2, sub_mem (one_mem _) (pow_mem (zeta_mem_cycloInt 16) 2)⟩ :
          cycloInt 16) := by
      have heq : (⟨1 - zeta 16 ^ 2, sub_mem (one_mem _) (pow_mem (zeta_mem_cycloInt 16) 2)⟩ :
          cycloInt 16) = χ * ⟨1 + zeta 16, add_mem (one_mem _) (zeta_mem_cycloInt 16)⟩ := by
        apply Subtype.ext; change (1 - zeta 16 ^ 2 : ℂ) = (1 - zeta 16) * (1 + zeta 16); ring
      rw [heq, pow_two]
      exact Associated.mul_left χ ha1
    have ha2 : Associated
        (⟨1 - zeta 16 ^ 2, sub_mem (one_mem _) (pow_mem (zeta_mem_cycloInt 16) 2)⟩ : cycloInt 16)
        (⟨1 + zeta 16 ^ 2, add_mem (one_mem _) (pow_mem (zeta_mem_cycloInt 16) 2)⟩ :
          cycloInt 16) := by
      rcases (lem_deltaassoc (a := 8) (b := 5) (by decide)).symm with ⟨w, hw⟩
      have hw_mem : (w.1 : ℂ) ∈ cycloInt 16 := cycloInt_le_of_dvd (by norm_num) h16 w.1.2
      have hwinv_mem : ((w⁻¹ : (cycloInt 8)ˣ).1 : ℂ) ∈ cycloInt 16 :=
        cycloInt_le_of_dvd (by norm_num) h16 (w⁻¹ : (cycloInt 8)ˣ).1.2
      have hmul_w : (w.1 : ℂ) * ((w⁻¹ : (cycloInt 8)ˣ).1 : ℂ) = 1 :=
        congrArg Subtype.val (congrArg Units.val (mul_inv_cancel w))
      have hinv_w : ((w⁻¹ : (cycloInt 8)ˣ).1 : ℂ) * (w.1 : ℂ) = 1 :=
        congrArg Subtype.val (congrArg Units.val (inv_mul_cancel w))
      refine ⟨⟨⟨w.1, hw_mem⟩, ⟨(w⁻¹ : (cycloInt 8)ˣ).1, hwinv_mem⟩,
        Subtype.ext hmul_w, Subtype.ext hinv_w⟩, ?_⟩
      apply Subtype.ext
      have hval := congrArg Subtype.val hw
      change (1 - zeta 8 : ℂ) * (w.1 : ℂ) = 1 - zeta 8 ^ 5 at hval
      have hz8 : zeta 8 = zeta 16 ^ 2 := (zeta_two_mul_sq 8).symm
      rw [hz8] at hval
      have h2p : (1 - (zeta 16 ^ 2) ^ 5 : ℂ) = 1 + zeta 16 ^ 2 := by
        calc (1 - (zeta 16 ^ 2) ^ 5 : ℂ) = 1 - zeta 16 ^ 2 * zeta 16 ^ 8 := by ring
          _ = 1 + zeta 16 ^ 2 := by rw [h8]; ring
      change (1 - zeta 16 ^ 2 : ℂ) * (w.1 : ℂ) = 1 + zeta 16 ^ 2
      rw [hval, h2p]
    have ha_4 : Associated (χ ^ 4)
        (⟨1 - zeta 16 ^ 4, sub_mem (one_mem _) (pow_mem (zeta_mem_cycloInt 16) 4)⟩ :
          cycloInt 16) := by
      have heq : (⟨1 - zeta 16 ^ 4, sub_mem (one_mem _) (pow_mem (zeta_mem_cycloInt 16) 4)⟩ :
          cycloInt 16) =
          ⟨1 - zeta 16 ^ 2, sub_mem (one_mem _) (pow_mem (zeta_mem_cycloInt 16) 2)⟩ *
          ⟨1 + zeta 16 ^ 2, add_mem (one_mem _) (pow_mem (zeta_mem_cycloInt 16) 2)⟩ := by
        apply Subtype.ext
        change (1 - zeta 16 ^ 4 : ℂ) = (1 - zeta 16 ^ 2) * (1 + zeta 16 ^ 2); ring
      rw [heq, show (4 : ℕ) = 2 + 2 from rfl, pow_add]
      exact Associated.mul_mul ha_sq (ha_sq.trans ha2)
    have ha4p : Associated
        (⟨1 - zeta 16 ^ 4, sub_mem (one_mem _) (pow_mem (zeta_mem_cycloInt 16) 4)⟩ : cycloInt 16)
        (⟨1 + zeta 16 ^ 4, add_mem (one_mem _) (pow_mem (zeta_mem_cycloInt 16) 4)⟩ :
          cycloInt 16) := by
      have hz4_unit : (z ^ 4) * (-(z ^ 4)) = 1 := by
        apply Subtype.ext
        change zeta 16 ^ 4 * -(zeta 16 ^ 4) = 1
        calc zeta 16 ^ 4 * -(zeta 16 ^ 4) = -(zeta 16 ^ 8) := by ring
          _ = 1 := by rw [h8]; norm_num
      refine ⟨⟨z ^ 4, -(z ^ 4), hz4_unit, by rw [mul_comm, hz4_unit]⟩, ?_⟩
      apply Subtype.ext
      change (1 - zeta 16 ^ 4 : ℂ) * zeta 16 ^ 4 = 1 + zeta 16 ^ 4
      calc (1 - zeta 16 ^ 4 : ℂ) * zeta 16 ^ 4 = zeta 16 ^ 4 - zeta 16 ^ 8 := by ring
        _ = 1 + zeta 16 ^ 4 := by rw [h8]; ring
    have h2eq : (2 : cycloInt 16) =
        ⟨1 - zeta 16 ^ 4, sub_mem (one_mem _) (pow_mem (zeta_mem_cycloInt 16) 4)⟩ *
        ⟨1 + zeta 16 ^ 4, add_mem (one_mem _) (pow_mem (zeta_mem_cycloInt 16) 4)⟩ := by
      apply Subtype.ext
      change (2 : ℂ) = (1 - zeta 16 ^ 4) * (1 + zeta 16 ^ 4)
      calc (2 : ℂ) = 1 - (-1) := by norm_num
        _ = 1 - zeta 16 ^ 8 := by rw [h8]
        _ = (1 - zeta 16 ^ 4) * (1 + zeta 16 ^ 4) := by ring
    rw [h2eq, show (8 : ℕ) = 4 + 4 from rfl, pow_add]
    exact Associated.mul_mul ha_4 (ha_4.trans ha4p)
  -- Step 2: Minimal denominator exponent in `χ` must be `0`, so `u ∈ ℤ[ζ_{16}]`.
  have hu_int : u ∈ cycloInt 16 := by
    rcases (mem_ringR_iff_div_two_pow u).mp hu with ⟨v₀, hv₀, k₀, rfl⟩
    rcases hχ8_assoc_2 with ⟨q₂, hq₂⟩
    have h2eq : (χ : ℂ) ^ 8 * (q₂.1 : ℂ) = 2 := by
      have h := congrArg Subtype.val hq₂
      exact h
    have hq_inv : (q₂.1 : ℂ) * ((q₂⁻¹ : (cycloInt 16)ˣ).1 : ℂ) = 1 :=
      congrArg Subtype.val (congrArg Units.val (mul_inv_cancel q₂))
    have hq2_ne0 : (q₂.1 : ℂ) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hq_inv; norm_num at hq_inv
    have hex : ∃ n : ℕ, ∃ v : cycloInt 16, v₀ / (2 : ℂ) ^ k₀ = (v : ℂ) / (χ : ℂ) ^ n := by
      refine ⟨8 * k₀, ⟨v₀, hv₀⟩ * (q₂⁻¹ : (cycloInt 16)ˣ).1 ^ k₀, ?_⟩
      change v₀ / (2 : ℂ) ^ k₀ =
        (v₀ * ((q₂⁻¹ : (cycloInt 16)ˣ).1 : ℂ) ^ k₀) / (χ : ℂ) ^ (8 * k₀)
      rw [← h2eq, mul_pow, pow_mul]
      have hχ8 : ((χ : ℂ) ^ 8) ^ k₀ ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hχ_ne0)
      have hq2k : (q₂.1 : ℂ) ^ k₀ ≠ 0 := pow_ne_zero _ hq2_ne0
      rw [div_eq_div_iff (mul_ne_zero hχ8 hq2k) hχ8]
      calc v₀ * ((χ : ℂ) ^ 8) ^ k₀
          = v₀ * (((q₂.1 : ℂ) * ((q₂⁻¹ : (cycloInt 16)ˣ).1 : ℂ)) ^ k₀) * ((χ : ℂ) ^ 8) ^ k₀ := by
              rw [hq_inv, one_pow, mul_one]
        _ = v₀ * ((q₂⁻¹ : (cycloInt 16)ˣ).1 : ℂ) ^ k₀ * (((χ : ℂ) ^ 8) ^ k₀ * (q₂.1 : ℂ) ^ k₀) := by
              rw [mul_pow]; ring
    set l := Nat.find hex
    have hspec_l : ∃ v : cycloInt 16, v₀ / (2 : ℂ) ^ k₀ = (v : ℂ) / (χ : ℂ) ^ l :=
      Nat.find_spec hex
    rcases hspec_l with ⟨v, hv⟩
    by_cases hl0 : l = 0
    · rw [hv, hl0, pow_zero, div_one]; exact v.2
    · exfalso
      have hstar_χ : star (χ : ℂ) = -(star (zeta 16)) * (χ : ℂ) := by
        change star (1 - zeta 16) = -(star (zeta 16)) * (1 - zeta 16)
        rw [star_sub, star_one]
        have hmul : star (zeta 16) * zeta 16 = 1 := by
          rw [conj_zeta_eq_inv h16, inv_mul_cancel₀ (zeta_ne_zero 16)]
        calc (1 : ℂ) - star (zeta 16)
            = star (zeta 16) * zeta 16 - star (zeta 16) := by rw [hmul]
          _ = -(star (zeta 16)) * (1 - zeta 16) := by ring
      have hvv_C : star (v : ℂ) * (v : ℂ) =
          (-(star (zeta 16))) ^ l * (χ : ℂ) ^ (2 * l) := by
        have h1 : star (v₀ / (2 : ℂ) ^ k₀) * (v₀ / (2 : ℂ) ^ k₀) = 1 := by
          rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
          norm_num
        rw [hv, star_div₀, star_pow, hstar_χ, mul_pow, div_mul_div_comm] at h1
        have h3 := eq_of_div_eq_one h1
        calc star (v : ℂ) * (v : ℂ)
            = (-(star (zeta 16))) ^ l * (χ : ℂ) ^ l * (χ : ℂ) ^ l := h3
          _ = (-(star (zeta 16))) ^ l * (χ : ℂ) ^ (2 * l) := by rw [two_mul, pow_add]; ring
      let vstar : cycloInt 16 := ⟨star (v : ℂ), star_mem_cycloInt h16 v.2⟩
      let uunit : cycloInt 16 :=
        ⟨-(star (zeta 16)), neg_mem (star_mem_cycloInt h16 (zeta_mem_cycloInt 16))⟩
      have hvv : vstar * v = uunit ^ l * χ ^ (2 * l) := by
        apply Subtype.ext
        simpa [vstar, uunit] using hvv_C
      have hχ_dvd_prod : χ ∣ vstar * v := by
        rw [hvv]
        exact dvd_mul_of_dvd_right (dvd_pow_self χ (by omega)) _
      have hχ_dvd_v : χ ∣ v := by
        rcases hχ_prime.dvd_or_dvd hχ_dvd_prod with hvs | hv_dvd
        · rcases hvs with ⟨w, hw⟩
          have hw_C : star (v : ℂ) = (χ : ℂ) * (w : ℂ) := congrArg Subtype.val hw
          have hv_C : (v : ℂ) = (χ : ℂ) * (-(star (zeta 16)) * star (w : ℂ)) := by
            have hconj := congrArg star hw_C
            rw [star_star, star_mul, hstar_χ] at hconj
            linear_combination hconj
          exact ⟨⟨-(star (zeta 16)) * star (w : ℂ),
            mul_mem (neg_mem (star_mem_cycloInt h16 (zeta_mem_cycloInt 16)))
              (star_mem_cycloInt h16 w.2)⟩,
            Subtype.ext hv_C⟩
        · exact hv_dvd
      rcases hχ_dvd_v with ⟨v', hv'⟩
      have hv_lt : ∃ w : cycloInt 16, v₀ / (2 : ℂ) ^ k₀ = (w : ℂ) / (χ : ℂ) ^ (l - 1) := by
        refine ⟨v', ?_⟩
        rw [hv, show (v : ℂ) = (χ : ℂ) * (v' : ℂ) from congrArg Subtype.val hv']
        have hl1 : l = (l - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hl0)).symm
        conv_lhs => rw [hl1, pow_succ]
        field_simp [hχ_ne0]
      exact Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hl0) one_pos) hv_lt
  -- Step 3: Expand `star u * u = 1` in the `ℤ`-basis `{1, ζ_{16}, …, ζ_{16}^7}`.
  rcases (cycloInt16_basis_existsUnique hu_int).exists with ⟨a, ha⟩
  have hnorm_eq : star u * u = 1 := by
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  let c : Fin 8 → ℤ := fun k =>
    match k with
    | ⟨0, _⟩ => a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 + a 4 ^ 2 + a 5 ^ 2 + a 6 ^ 2 + a 7 ^ 2
    | ⟨1, _⟩ => a 1 * a 0 + a 2 * a 1 + a 3 * a 2 + a 4 * a 3 + a 5 * a 4 + a 6 * a 5 +
        a 7 * a 6 - a 0 * a 7
    | ⟨2, _⟩ => a 2 * a 0 + a 3 * a 1 + a 4 * a 2 + a 5 * a 3 + a 6 * a 4 + a 7 * a 5 -
        a 0 * a 6 - a 1 * a 7
    | ⟨3, _⟩ => a 3 * a 0 + a 4 * a 1 + a 5 * a 2 + a 6 * a 3 + a 7 * a 4 -
        a 0 * a 5 - a 1 * a 6 - a 2 * a 7
    | ⟨4, _⟩ => a 4 * a 0 + a 5 * a 1 + a 6 * a 2 + a 7 * a 3 -
        a 0 * a 4 - a 1 * a 5 - a 2 * a 6 - a 3 * a 7
    | ⟨5, _⟩ => a 5 * a 0 + a 6 * a 1 + a 7 * a 2 -
        a 0 * a 3 - a 1 * a 4 - a 2 * a 5 - a 3 * a 6 - a 4 * a 7
    | ⟨6, _⟩ => a 6 * a 0 + a 7 * a 1 -
        a 0 * a 2 - a 1 * a 3 - a 2 * a 4 - a 3 * a 5 - a 4 * a 6 - a 5 * a 7
    | ⟨7, _⟩ => a 7 * a 0 -
        a 0 * a 1 - a 1 * a 2 - a 2 * a 3 - a 3 * a 4 - a 4 * a 5 - a 5 * a 6 - a 6 * a 7
  have hexpand : star u * u = ∑ k : Fin 8, (c k : ℂ) * zeta 16 ^ k.val := by
    have hconj_pow : ∀ k : ℕ, 1 ≤ k → k ≤ 7 → star (zeta 16 ^ k) = -zeta 16 ^ (8 - k) := by
      intro k hk1 hk7
      rw [star_pow, conj_zeta_eq_inv h16, inv_pow]
      have hz_ne : zeta 16 ^ k ≠ 0 := pow_ne_zero k (zeta_ne_zero 16)
      apply mul_left_cancel₀ hz_ne
      rw [mul_inv_cancel₀ hz_ne, mul_neg, ← pow_add, Nat.add_sub_of_le (by omega), h8]
      norm_num
    have hstar_int : ∀ m : ℤ, star (m : ℂ) = (m : ℂ) := fun m => by simp
    rw [ha, Fin.sum_univ_eight, Fin.sum_univ_eight]
    change star ((a 0 : ℂ) * zeta 16 ^ 0 + (a 1 : ℂ) * zeta 16 ^ 1 +
      (a 2 : ℂ) * zeta 16 ^ 2 + (a 3 : ℂ) * zeta 16 ^ 3 +
      (a 4 : ℂ) * zeta 16 ^ 4 + (a 5 : ℂ) * zeta 16 ^ 5 +
      (a 6 : ℂ) * zeta 16 ^ 6 + (a 7 : ℂ) * zeta 16 ^ 7) *
      ((a 0 : ℂ) * zeta 16 ^ 0 + (a 1 : ℂ) * zeta 16 ^ 1 +
       (a 2 : ℂ) * zeta 16 ^ 2 + (a 3 : ℂ) * zeta 16 ^ 3 +
       (a 4 : ℂ) * zeta 16 ^ 4 + (a 5 : ℂ) * zeta 16 ^ 5 +
       (a 6 : ℂ) * zeta 16 ^ 6 + (a 7 : ℂ) * zeta 16 ^ 7) =
      (c 0 : ℂ) * zeta 16 ^ 0 + (c 1 : ℂ) * zeta 16 ^ 1 +
      (c 2 : ℂ) * zeta 16 ^ 2 + (c 3 : ℂ) * zeta 16 ^ 3 +
      (c 4 : ℂ) * zeta 16 ^ 4 + (c 5 : ℂ) * zeta 16 ^ 5 +
      (c 6 : ℂ) * zeta 16 ^ 6 + (c 7 : ℂ) * zeta 16 ^ 7
    simp only [star_add, star_mul, hstar_int, pow_zero, mul_one, pow_one,
      hconj_pow 2 (by norm_num) (by norm_num),
      hconj_pow 3 (by norm_num) (by norm_num), hconj_pow 4 (by norm_num) (by norm_num),
      hconj_pow 5 (by norm_num) (by norm_num), hconj_pow 6 (by norm_num) (by norm_num),
      hconj_pow 7 (by norm_num) (by norm_num)]
    have hconj1 : star (zeta 16) = -zeta 16 ^ 7 := by
      simpa using hconj_pow 1 (by norm_num) (by norm_num)
    rw [hconj1]
    simp only [c, Nat.reduceSub, pow_one, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow]
    have hpoly : ∀ X : ℂ,
        ((a 0 : ℂ) + -X ^ 7 * a 1 + -X ^ 6 * a 2 + -X ^ 5 * a 3 +
         -X ^ 4 * a 4 + -X ^ 3 * a 5 + -X ^ 2 * a 6 + -X * a 7) *
        ((a 0 : ℂ) + a 1 * X + a 2 * X ^ 2 + a 3 * X ^ 3 +
         a 4 * X ^ 4 + a 5 * X ^ 5 + a 6 * X ^ 6 + a 7 * X ^ 7) -
        (((a 0 : ℂ) ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 +
          a 4 ^ 2 + a 5 ^ 2 + a 6 ^ 2 + a 7 ^ 2) +
         ((a 1 : ℂ) * a 0 + a 2 * a 1 + a 3 * a 2 + a 4 * a 3 + a 5 * a 4 + a 6 * a 5 +
          a 7 * a 6 - a 0 * a 7) * X +
         ((a 2 : ℂ) * a 0 + a 3 * a 1 + a 4 * a 2 + a 5 * a 3 + a 6 * a 4 + a 7 * a 5 -
          a 0 * a 6 - a 1 * a 7) * X ^ 2 +
         ((a 3 : ℂ) * a 0 + a 4 * a 1 + a 5 * a 2 + a 6 * a 3 + a 7 * a 4 -
          a 0 * a 5 - a 1 * a 6 - a 2 * a 7) * X ^ 3 +
         ((a 4 : ℂ) * a 0 + a 5 * a 1 + a 6 * a 2 + a 7 * a 3 -
          a 0 * a 4 - a 1 * a 5 - a 2 * a 6 - a 3 * a 7) * X ^ 4 +
         ((a 5 : ℂ) * a 0 + a 6 * a 1 + a 7 * a 2 -
          a 0 * a 3 - a 1 * a 4 - a 2 * a 5 - a 3 * a 6 - a 4 * a 7) * X ^ 5 +
         ((a 6 : ℂ) * a 0 + a 7 * a 1 -
          a 0 * a 2 - a 1 * a 3 - a 2 * a 4 - a 3 * a 5 - a 4 * a 6 - a 5 * a 7) * X ^ 6 +
         ((a 7 : ℂ) * a 0 -
          a 0 * a 1 - a 1 * a 2 - a 2 * a 3 - a 3 * a 4 - a 4 * a 5 - a 5 * a 6 - a 6 * a 7) *
          X ^ 7) =
        -(X ^ 8 + 1) *
        (((a 1 : ℂ) ^ 2 + a 2 ^ 2 + a 3 ^ 2 + a 4 ^ 2 + a 5 ^ 2 + a 6 ^ 2 + a 7 ^ 2) +
         ((a 1 : ℂ) * a 2 + a 2 * a 3 + a 3 * a 4 + a 4 * a 5 + a 5 * a 6 + a 6 * a 7) * X +
         ((a 1 : ℂ) * a 3 + a 2 * a 4 + a 3 * a 5 + a 4 * a 6 + a 5 * a 7) * X ^ 2 +
         ((a 1 : ℂ) * a 4 + a 2 * a 5 + a 3 * a 6 + a 4 * a 7) * X ^ 3 +
         ((a 1 : ℂ) * a 5 + a 2 * a 6 + a 3 * a 7) * X ^ 4 +
         ((a 1 : ℂ) * a 6 + a 2 * a 7) * X ^ 5 +
         ((a 1 : ℂ) * a 7) * X ^ 6) := fun X => by ring
    have hspec0 := hpoly (zeta 16)
    rw [h8, show -((-1 : ℂ) + 1) = 0 by norm_num, zero_mul] at hspec0
    exact sub_eq_zero.mp hspec0
  have hc_one : c = fun k => if k = 0 then 1 else 0 := by
    refine (cycloInt16_basis_existsUnique (one_mem _)).unique ?_ ?_
    · rw [← hexpand, hnorm_eq]
    · simp
  have hsum_sq : ∑ j : Fin 8, a j ^ 2 = 1 := by
    rw [Fin.sum_univ_eight]
    simpa [c] using congrFun hc_one 0
  rcases sum_sq_eq_one_iff hsum_sq with ⟨j₀, hj₀, hother⟩
  have hu_single : u = (a j₀ : ℂ) * zeta 16 ^ j₀.val := by
    rw [ha, Finset.sum_eq_single j₀]
    · intro j _ hj; simp [hother j hj]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  rcases hj₀ with hpos1 | hneg1
  · refine ⟨j₀.val, by omega, ?_⟩
    rw [hu_single, hpos1]; simp
  · refine ⟨j₀.val + 8, by omega, ?_⟩
    rw [hu_single, hneg1, pow_add, h8]; simp

end Papers.arxiv_2508_14674

end
