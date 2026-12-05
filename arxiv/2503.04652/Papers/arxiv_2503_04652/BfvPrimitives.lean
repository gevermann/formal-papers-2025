module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William J Buchanan, Hisham Ali, "Evaluation
   of Privacy-aware Support Vector Machine (SVM) Learning using Homomorphic Encryption",
   arXiv:2503.04652, https://arxiv.org/abs/2503.04652. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Papers.arxiv_2503_04652.Defs

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BFV/BGV RLWE Correctness and Section 2–3 Mathematical Primitives

Formal proofs for the mathematical constructions in Sections 2.6, 2.7.1, 2.8, and 3.2–3.3 of
William J. Buchanan and Hisham Ali, *Evaluation of Privacy-aware Support Vector Machine (SVM)
Learning using Homomorphic Encryption* (`arXiv:2503.04652`):

- Binary and ternary polynomial encodings in `Cslib.Negacyclic ℤ n` (§2.6 Eqs. 1–2, §2.7.1 Eq. 11).
- Lift-invariance of BFV modular rounding, algebraic decryption cancellation (§2.6 Eq. 6),
  general and exact-divisibility BFV decryption recovery (§2.6 Eqs. 4, 6–8), homomorphic addition
  soundness (§2.6 Eq. 9), and Fan–Vercauteren degree-2 homomorphic multiplication soundness
  (§2.6 Eq. 10).
- Concrete counterexample for the literal Eq. 5 parenthesization (`main.tex:184`) and for literal
  ciphertext equality in Eq. 9 (`main.tex:199`).
- Concrete polynomial evaluation (§2.8), sigmoid properties via `Real.sigmoid` (§3.2.1),
  Euclidean inner-product angle identity `inner_eq_norm_mul_norm_mul_cos_angle` via
  `InnerProductGeometry` (§3.2.2), matrix-product transpose analysis with counterexample (§3.2.3),
  and Pearson chi-square GWAS properties (§3.3.1).
-/

public section

namespace Papers.arxiv_2503_04652

/-! ### Binary and Ternary Polynomial Encodings (§2.6 Eqs. 1–2, §2.7.1 Eq. 11) -/

/-- Every polynomial produced by `binaryPoly` has binary coefficients in `{0, 1}`. -/
theorem binaryPoly_isBinary {n : ℕ} (bits : Fin n → Fin 2) :
    IsBinaryPoly (binaryPoly bits) := by
  rw [isBinaryPoly_iff]
  intro i
  rw [coeffs_binaryPoly]
  have h : (bits i : ℕ) = 0 ∨ (bits i : ℕ) = 1 := by omega
  rcases h with h0 | h1
  · left; exact_mod_cast h0
  · right; exact_mod_cast h1

/-- Every binary polynomial is also a ternary polynomial (`{-1, 0, 1}`). -/
theorem IsBinaryPoly.isTernary {n : ℕ} {a : Cslib.Negacyclic ℤ n} (h : IsBinaryPoly a) :
    IsTernaryPoly a := by
  rw [isBinaryPoly_iff] at h
  rw [isTernaryPoly_iff]
  exact fun i ↦ Or.inr (h i)

/-- Binary polynomial encoding `binaryPoly : (Fin n → Fin 2) → Cslib.Negacyclic ℤ n` is
injective (§2.6 Eqs. 1–2). -/
theorem binaryPoly_injective {n : ℕ} : Function.Injective (@binaryPoly n) := by
  intro b₁ b₂ h
  funext i
  have hi := congrArg (fun p : Cslib.Negacyclic ℤ n ↦ p.coeffs i) h
  simp only [coeffs_binaryPoly, Nat.cast_inj] at hi
  exact Fin.ext hi

/-- Associated univariate polynomial `∑ i, a_i X^i ∈ ℤ[X]` for an element of
`Cslib.Negacyclic ℤ n`. -/
noncomputable def toIntPolynomial {n : ℕ} (a : Cslib.Negacyclic ℤ n) : Polynomial ℤ :=
  ∑ i : Fin n, Polynomial.C (a.coeffs i) * Polynomial.X ^ (i : ℕ)

/-- Evaluating `toIntPolynomial (binaryPoly bits)` at `2` recovers the base-2 integer value
`∑ i, bits i · 2^i`. -/
theorem toIntPolynomial_binaryPoly_eval_two {n : ℕ} (bits : Fin n → Fin 2) :
    (toIntPolynomial (binaryPoly bits)).eval 2 =
      ∑ i : Fin n, ((bits i : ℕ) : ℤ) * 2 ^ (i : ℕ) := by
  change Polynomial.evalRingHom 2 (toIntPolynomial (binaryPoly bits)) = _
  rw [toIntPolynomial, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, coeffs_binaryPoly]

/-- Concrete binary-to-polynomial example from §2.7.1 Eq. 11 (`main.tex:254-258`): the 6-bit
string `101101` maps to `X^5 + X^3 + X^2 + 1` and evaluates at `2` to `45`. -/
theorem binary_101101_poly_example :
    let bits : Fin 6 → Fin 2 := ![1, 0, 1, 1, 0, 1]
    toIntPolynomial (binaryPoly bits) =
        Polynomial.X ^ 5 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1 ∧
      (toIntPolynomial (binaryPoly bits)).eval 2 = 45 := by
  intro bits
  have hpoly : toIntPolynomial (binaryPoly bits) =
      Polynomial.X ^ 5 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1 := by
    simp only [toIntPolynomial, Fin.sum_univ_six, coeffs_binaryPoly]
    simp [bits]
    ring
  refine ⟨hpoly, ?_⟩
  rw [hpoly]
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  norm_num

/-! ### BFV/BGV Modular Rounding, Decryption, and Homomorphic Operations (§2.6 Eqs. 3–10) -/

/-- Lift-invariance of BFV scaling-and-rounding: `bfvRoundCoeff t q (x : ZMod q)` depends only on
`x mod q` and equals `(round ((t / q) · x) : ZMod t)` for every integer lift `x : ℤ`. -/
theorem bfvRoundCoeff_intCast {t q : ℕ} (hq : 0 < q) (x : ℤ) :
    bfvRoundCoeff t q (x : ZMod q) =
      (round (((t : ℚ) / (q : ℚ)) * (x : ℚ)) : ZMod t) := by
  rw [bfvRoundCoeff_eq]
  set v : ℤ := (x : ZMod q).valMinAbs
  have hcast : (v : ZMod q) = (x : ZMod q) := ZMod.coe_valMinAbs (x : ZMod q)
  have hdvd : (q : ℤ) ∣ (x - v) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    exact hcast
  rcases hdvd with ⟨k, hk⟩
  have hx : x = v + (q : ℤ) * k := by linarith
  have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hq)
  have hmul : ((t : ℚ) / (q : ℚ)) * (x : ℚ) =
      ((t : ℚ) / (q : ℚ)) * (v : ℚ) + ((k * (t : ℤ) : ℤ) : ℚ) := by
    rw [hx]
    push_cast
    field_simp [hqQ]
  rw [hmul, round_add_intCast]
  push_cast
  simp

private theorem round_eq_zero_of_abs_lt_half {r : ℚ} (hr : |r| < 1 / 2) : round r = 0 := by
  rw [round_eq_zero_iff, Set.mem_Ico]
  rw [abs_lt] at hr
  exact ⟨le_of_lt hr.1, hr.2⟩

/-- Algebraic cancellation identity for symmetric BFV encryption (§2.6 Eq. 6, `main.tex:190`):
`c₀ + c₁ s = Δ m + e` in `ℤ_q[X] / (X^n + 1)`. -/
theorem bfvEncrypt_phase (p : BfvParams) (s a e : Cslib.Negacyclic (ZMod p.q) p.n)
    (m : Cslib.Negacyclic (ZMod p.t) p.n) :
    (bfvEncrypt p s a e m).c0 + (bfvEncrypt p s a e m).c1 * s =
      Cslib.Negacyclic.ofCoeffs (fun i ↦ ((p.delta * (m.coeffs i).val : ℕ) : ZMod p.q)) + e := by
  simp only [bfvEncrypt_c0, bfvEncrypt_c1]
  ring

/-- General BFV decryption recovery theorem (not assuming `t ∣ q`): writing `q = Δ t + r_q` with
`r_q = q % t`, if every integer noise coefficient `e_i` satisfies
`2 * |t · e_i - r_q · m_i| < q`, then `bfvDecrypt` recovers `m` exactly in `ℤ_t[X] / (X^n + 1)`.
-/
theorem bfvDecrypt_bfvEncrypt_general (p : BfvParams) (s a : Cslib.Negacyclic (ZMod p.q) p.n)
    (eInt : Cslib.Negacyclic ℤ p.n) (m : Cslib.Negacyclic (ZMod p.t) p.n)
    (hnoise : ∀ i : Fin p.n,
      2 * |(p.t : ℤ) * eInt.coeffs i - ((p.q % p.t : ℕ) : ℤ) * ((m.coeffs i).val : ℤ)| < p.q) :
    bfvDecrypt p (bfvEncrypt p s a (negacyclicMap (Int.castRingHom (ZMod p.q)) eInt) m) s =
      m := by
  have : NeZero p.t := ⟨Nat.pos_iff_ne_zero.mp p.t_pos⟩
  have hqQ : (0 : ℚ) < (p.q : ℚ) := Nat.cast_pos.mpr p.q_pos
  have hqNe : (p.q : ℚ) ≠ 0 := ne_of_gt hqQ
  set rq : ℕ := p.q % p.t
  have hdiv : p.delta * p.t + rq = p.q := by
    rw [BfvParams.delta_eq_div, mul_comm]
    exact Nat.div_add_mod p.q p.t
  apply Cslib.Negacyclic.ext
  funext i
  rw [coeffs_bfvDecrypt, bfvEncrypt_phase]
  have hcoeff :
      ((Cslib.Negacyclic.ofCoeffs (fun j ↦ ((p.delta * (m.coeffs j).val : ℕ) : ZMod p.q)) +
        negacyclicMap (Int.castRingHom (ZMod p.q)) eInt).coeffs i) =
      (((p.delta : ℤ) * ((m.coeffs i).val : ℤ) + eInt.coeffs i : ℤ) : ZMod p.q) := by
    simp only [Cslib.Negacyclic.coeffs_add, Pi.add_apply, coeffs_negacyclicMap, eq_intCast]
    push_cast
    rfl
  rw [hcoeff, bfvRoundCoeff_intCast p.q_pos]
  have hsplit : ((p.t : ℚ) / (p.q : ℚ)) *
      (((p.delta : ℤ) * ((m.coeffs i).val : ℤ) + eInt.coeffs i : ℤ) : ℚ) =
      (((m.coeffs i).val : ℤ) : ℚ) +
        (((p.t : ℤ) * eInt.coeffs i - (rq : ℤ) * ((m.coeffs i).val : ℤ) : ℤ) : ℚ) /
          (p.q : ℚ) := by
    have hdivQ : (p.delta : ℚ) * (p.t : ℚ) = (p.q : ℚ) - (rq : ℚ) := by
      have : ((p.delta * p.t + rq : ℕ) : ℚ) = (p.q : ℚ) := by exact_mod_cast hdiv
      push_cast at this
      linarith
    push_cast
    field_simp [hqNe]
    linear_combination ((m.coeffs i).val : ℚ) * hdivQ
  rw [hsplit, round_intCast_add]
  have hsmall :
      |(((p.t : ℤ) * eInt.coeffs i - (rq : ℤ) * ((m.coeffs i).val : ℤ) : ℤ) : ℚ) /
        (p.q : ℚ)| < 1 / 2 := by
    rw [abs_div, abs_of_pos hqQ, div_lt_div_iff₀ hqQ (by norm_num : (0 : ℚ) < 2)]
    have hi : 2 * |(p.t : ℤ) * eInt.coeffs i - (rq : ℤ) * ((m.coeffs i).val : ℤ)| < (p.q : ℤ) :=
      hnoise i
    have hiQ : (2 : ℚ) * |(((p.t : ℤ) * eInt.coeffs i -
        (rq : ℤ) * ((m.coeffs i).val : ℤ) : ℤ) : ℚ)| < (p.q : ℚ) := by
      exact_mod_cast hi
    linarith
  rw [round_eq_zero_of_abs_lt_half hsmall, add_zero]
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Exact-divisibility BFV decryption recovery theorem (§2.6 Eqs. 4, 6–8, `main.tex:177-194`):
when `t ∣ q` and every noise coefficient satisfies `2 * t * |e_i| < q`, `bfvDecrypt` recovers
`m` exactly. -/
theorem bfvDecrypt_bfvEncrypt (p : BfvParams) (hdvd : p.t ∣ p.q)
    (s a : Cslib.Negacyclic (ZMod p.q) p.n) (eInt : Cslib.Negacyclic ℤ p.n)
    (m : Cslib.Negacyclic (ZMod p.t) p.n)
    (hnoise : ∀ i : Fin p.n, 2 * (p.t : ℤ) * |eInt.coeffs i| < p.q) :
    bfvDecrypt p (bfvEncrypt p s a (negacyclicMap (Int.castRingHom (ZMod p.q)) eInt) m) s =
      m := by
  refine bfvDecrypt_bfvEncrypt_general p s a eInt m fun i ↦ ?_
  have hmod : p.q % p.t = 0 := Nat.mod_eq_zero_of_dvd hdvd
  rw [hmod]
  simp only [Nat.cast_zero, zero_mul, sub_zero, abs_mul, Nat.abs_cast]
  have hi := hnoise i
  linarith

/-- Source-note counterexample for §2.6 Eq. 5 (`main.tex:184`): the literal parenthesization
`⌊(t / q)(c₀ + c₁) s⌉` fails to recover the plaintext even at zero noise and prime-power modulus
`t = 2`, whereas the intended formula `⌊(t / q)(c₀ + c₁ s)⌉` (Eq. 6, `main.tex:190`) recovers it
exactly. -/
theorem bfvLiteralDecrypt_ne_plaintext_counterexample :
    ∃ (p : BfvParams) (s a : Cslib.Negacyclic (ZMod p.q) p.n)
      (m : Cslib.Negacyclic (ZMod p.t) p.n),
      IsPrimePowerModulus p.t ∧ p.t ∣ p.q ∧
        bfvDecrypt p (bfvEncrypt p s a 0 m) s = m ∧
        bfvLiteralDecrypt p (bfvEncrypt p s a 0 m) s ≠ m := by
  let p : BfvParams := ⟨2, 2, 16, by omega, by omega, by omega⟩
  let s : Cslib.Negacyclic (ZMod p.q) p.n := Cslib.Negacyclic.ofCoeffs ![0, 1]
  let a : Cslib.Negacyclic (ZMod p.q) p.n := 0
  let m : Cslib.Negacyclic (ZMod p.t) p.n := 1
  refine ⟨p, s, a, m, (isPrimePowerModulus_iff 2).mpr ⟨2, 1, Nat.prime_two, by omega, rfl⟩,
    ⟨8, rfl⟩, ?_, ?_⟩
  · have hzero : (0 : Cslib.Negacyclic (ZMod p.q) p.n) =
        negacyclicMap (Int.castRingHom (ZMod p.q)) 0 := (map_zero _).symm
    rw [hzero]
    exact bfvDecrypt_bfvEncrypt p ⟨8, rfl⟩ s a 0 m fun i ↦ by simp [p]
  · intro heq
    have h0 := congrArg (fun x : Cslib.Negacyclic (ZMod p.t) p.n ↦ x.coeffs 0) heq
    have hlit : (bfvLiteralDecrypt p (bfvEncrypt p s a 0 m) s).coeffs 0 = 0 := by
      rw [coeffs_bfvLiteralDecrypt, bfvEncrypt_c0, bfvEncrypt_c1]
      have hc0 : (((Cslib.Negacyclic.ofCoeffs
          (fun i : Fin 2 ↦ ((p.delta * (m.coeffs i).val : ℕ) : ZMod p.q)) +
          a * s + 0 + -a) * s).coeffs 0) = (0 : ZMod p.q) := by
        simp only [a, zero_mul, add_zero, neg_zero, Cslib.Negacyclic.coeffs_mul,
          Cslib.negacyclicMul, Cslib.rotMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          BfvParams.delta_eq_div]
        simp [p, s, m]
      rw [hc0, bfvRoundCoeff_eq]
      simp
    have hm0 : m.coeffs 0 = 1 := by simp [m]
    rw [hlit, hm0] at h0
    exact zero_ne_one h0

/-- BFV homomorphic addition soundness (§2.6 Eq. 9, `main.tex:199`): when `t ∣ q` and the sum of
integer noise coefficients satisfies `2 * t * |e₁_i + e₂_i| < q`, decrypting `bfvAdd ct₁ ct₂`
recovers `m₁ + m₂` exactly in `ℤ_t[X] / (X^n + 1)`. -/
theorem bfvDecrypt_bfvAdd (p : BfvParams) (hdvd : p.t ∣ p.q)
    (s a₁ a₂ : Cslib.Negacyclic (ZMod p.q) p.n)
    (e₁Int e₂Int : Cslib.Negacyclic ℤ p.n)
    (m₁ m₂ : Cslib.Negacyclic (ZMod p.t) p.n)
    (hnoise : ∀ i : Fin p.n, 2 * (p.t : ℤ) * |e₁Int.coeffs i + e₂Int.coeffs i| < p.q) :
    bfvDecrypt p
      (bfvAdd
        (bfvEncrypt p s a₁ (negacyclicMap (Int.castRingHom (ZMod p.q)) e₁Int) m₁)
        (bfvEncrypt p s a₂ (negacyclicMap (Int.castRingHom (ZMod p.q)) e₂Int) m₂)) s =
      m₁ + m₂ := by
  have : NeZero p.t := ⟨Nat.pos_iff_ne_zero.mp p.t_pos⟩
  have hqQ : (0 : ℚ) < (p.q : ℚ) := Nat.cast_pos.mpr p.q_pos
  have hqNe : (p.q : ℚ) ≠ 0 := ne_of_gt hqQ
  have hmul_eq : p.delta * p.t = p.q := by
    rw [BfvParams.delta_eq_div]
    exact Nat.div_mul_cancel hdvd
  apply Cslib.Negacyclic.ext
  funext i
  rw [coeffs_bfvDecrypt]
  have hphase :
      (bfvAdd
        (bfvEncrypt p s a₁ (negacyclicMap (Int.castRingHom (ZMod p.q)) e₁Int) m₁)
        (bfvEncrypt p s a₂ (negacyclicMap (Int.castRingHom (ZMod p.q)) e₂Int) m₂)).c0 +
      (bfvAdd
        (bfvEncrypt p s a₁ (negacyclicMap (Int.castRingHom (ZMod p.q)) e₁Int) m₁)
        (bfvEncrypt p s a₂ (negacyclicMap (Int.castRingHom (ZMod p.q)) e₂Int) m₂)).c1 * s =
      ((bfvEncrypt p s a₁ (negacyclicMap (Int.castRingHom (ZMod p.q)) e₁Int) m₁).c0 +
        (bfvEncrypt p s a₁ (negacyclicMap (Int.castRingHom (ZMod p.q)) e₁Int) m₁).c1 * s) +
      ((bfvEncrypt p s a₂ (negacyclicMap (Int.castRingHom (ZMod p.q)) e₂Int) m₂).c0 +
        (bfvEncrypt p s a₂ (negacyclicMap (Int.castRingHom (ZMod p.q)) e₂Int) m₂).c1 * s) := by
    simp only [bfvAdd_c0, bfvAdd_c1]
    ring
  rw [hphase, bfvEncrypt_phase, bfvEncrypt_phase]
  have hcoeff :
      ((Cslib.Negacyclic.ofCoeffs (fun j ↦ ((p.delta * (m₁.coeffs j).val : ℕ) : ZMod p.q)) +
          negacyclicMap (Int.castRingHom (ZMod p.q)) e₁Int) +
        (Cslib.Negacyclic.ofCoeffs (fun j ↦ ((p.delta * (m₂.coeffs j).val : ℕ) : ZMod p.q)) +
          negacyclicMap (Int.castRingHom (ZMod p.q)) e₂Int)).coeffs i =
      (((p.delta : ℤ) * (((m₁.coeffs i).val : ℤ) + ((m₂.coeffs i).val : ℤ)) +
        (e₁Int.coeffs i + e₂Int.coeffs i) : ℤ) : ZMod p.q) := by
    simp only [Cslib.Negacyclic.coeffs_add, Pi.add_apply, coeffs_negacyclicMap, eq_intCast]
    push_cast
    ring
  rw [hcoeff, bfvRoundCoeff_intCast p.q_pos]
  have hsplit : ((p.t : ℚ) / (p.q : ℚ)) *
      (((p.delta : ℤ) * (((m₁.coeffs i).val : ℤ) + ((m₂.coeffs i).val : ℤ)) +
        (e₁Int.coeffs i + e₂Int.coeffs i) : ℤ) : ℚ) =
      ((((m₁.coeffs i).val : ℤ) + ((m₂.coeffs i).val : ℤ) : ℤ) : ℚ) +
        (((p.t : ℤ) * (e₁Int.coeffs i + e₂Int.coeffs i) : ℤ) : ℚ) / (p.q : ℚ) := by
    have hdtQ : (p.delta : ℚ) * (p.t : ℚ) = (p.q : ℚ) := by exact_mod_cast hmul_eq
    push_cast
    field_simp [hqNe]
    linear_combination (((m₁.coeffs i).val : ℚ) + ((m₂.coeffs i).val : ℚ)) * hdtQ
  rw [hsplit, round_intCast_add]
  have hsmall :
      |(((p.t : ℤ) * (e₁Int.coeffs i + e₂Int.coeffs i) : ℤ) : ℚ) / (p.q : ℚ)| < 1 / 2 := by
    rw [abs_div, abs_of_pos hqQ, div_lt_div_iff₀ hqQ (by norm_num : (0 : ℚ) < 2)]
    have hi : 2 * (p.t : ℤ) * |e₁Int.coeffs i + e₂Int.coeffs i| < (p.q : ℤ) := hnoise i
    have hiQ : (2 : ℚ) * (p.t : ℚ) * |((e₁Int.coeffs i + e₂Int.coeffs i : ℤ) : ℚ)| < (p.q : ℚ) := by
      exact_mod_cast hi
    have habs : |(((p.t : ℤ) * (e₁Int.coeffs i + e₂Int.coeffs i) : ℤ) : ℚ)| =
        (p.t : ℚ) * |((e₁Int.coeffs i + e₂Int.coeffs i : ℤ) : ℚ)| := by
      push_cast
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg p.t)]
    rw [habs]
    linarith
  rw [round_eq_zero_of_abs_lt_half hsmall, add_zero]
  simp only [Cslib.Negacyclic.coeffs_add, Pi.add_apply, Int.cast_add, Int.cast_natCast,
    ZMod.natCast_zmod_val]

/-- Source-note observation on §2.6 Eq. 9 (`main.tex:199`): for randomized RLWE encryption, raw
ciphertext equality `Enc(m₁ + m₂) = Enc(m₁) + Enc(m₂)` fails when encryption masks differ, even
though homomorphic decryption recovers `m₁ + m₂` identically. -/
theorem bfvEncrypt_add_ne_bfvAdd_counterexample :
    ∃ (p : BfvParams) (s a₁ a₂ a₃ : Cslib.Negacyclic (ZMod p.q) p.n)
      (m₁ m₂ : Cslib.Negacyclic (ZMod p.t) p.n),
      bfvEncrypt p s a₃ 0 (m₁ + m₂) ≠ bfvAdd (bfvEncrypt p s a₁ 0 m₁) (bfvEncrypt p s a₂ 0 m₂) ∧
      bfvDecrypt p (bfvAdd (bfvEncrypt p s a₁ 0 m₁) (bfvEncrypt p s a₂ 0 m₂)) s = m₁ + m₂ := by
  let p : BfvParams := ⟨2, 2, 16, by omega, by omega, by omega⟩
  let s : Cslib.Negacyclic (ZMod p.q) p.n := 1
  let a₁ : Cslib.Negacyclic (ZMod p.q) p.n := 1
  let a₂ : Cslib.Negacyclic (ZMod p.q) p.n := 0
  let a₃ : Cslib.Negacyclic (ZMod p.q) p.n := 0
  let m₁ : Cslib.Negacyclic (ZMod p.t) p.n := 1
  let m₂ : Cslib.Negacyclic (ZMod p.t) p.n := 1
  refine ⟨p, s, a₁, a₂, a₃, m₁, m₂, ?_, ?_⟩
  · intro heq
    have hc1 := congrArg (fun ct : BfvCiphertext p.n p.q ↦ ct.c1.coeffs 0) heq
    simp only [bfvEncrypt_c1, bfvAdd_c1, Cslib.Negacyclic.coeffs_add, Pi.add_apply,
      Cslib.Negacyclic.coeffs_neg, Pi.neg_apply, a₁, a₂, a₃, Cslib.Negacyclic.coeffs_zero,
      Cslib.Negacyclic.coeffs_one] at hc1
    norm_num at hc1
    exact absurd hc1 (by decide)
  · have hzero : (0 : Cslib.Negacyclic (ZMod p.q) p.n) =
        negacyclicMap (Int.castRingHom (ZMod p.q)) 0 := (map_zero _).symm
    rw [hzero]
    exact bfvDecrypt_bfvAdd p ⟨8, rfl⟩ s a₁ a₂ 0 0 m₁ m₂ fun i ↦ by simp [p]

private theorem abs_negacyclicMul_rat_le_sum_abs_mul {n : ℕ} {a : Fin n → ℤ} {b : Fin n → ℚ}
    {β : ℚ} (hb : ∀ j, |b j| ≤ β) (i : Fin n) :
    |Cslib.negacyclicMul (fun k ↦ (a k : ℚ)) b i| ≤
      (∑ j : Fin n, |(a j : ℚ)|) * β := by
  rw [← Cslib.rotMatrix_mulVec, Matrix.mulVec, dotProduct]
  calc |∑ j : Fin n, Cslib.rotMatrix (fun k ↦ (a k : ℚ)) i j * b j|
      ≤ ∑ j : Fin n, |Cslib.rotMatrix (fun k ↦ (a k : ℚ)) i j * b j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, |Cslib.rotMatrix (fun k ↦ (a k : ℚ)) i j| * |b j| := by
        refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ j : Fin n, |Cslib.rotMatrix (fun k ↦ (a k : ℚ)) i j| * β :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hb j) (abs_nonneg _)
    _ = (∑ j : Fin n, |Cslib.rotMatrix (fun k ↦ (a k : ℚ)) i j|) * β :=
        (Finset.sum_mul _ _ _).symm
    _ = (∑ j : Fin n, |(a j : ℚ)|) * β := by
        congr 1
        have hmap : Cslib.rotMatrix (fun k ↦ (a k : ℚ)) =
            (Cslib.rotMatrix (R := ℤ) a).map (Int.castRingHom ℚ) :=
          (Cslib.map_rotMatrix (Int.castRingHom ℚ) a).symm
        rw [hmap]
        have hsum := Cslib.sum_abs_rotMatrix_apply a i
        have hsumQ : (∑ j : Fin n, |(Cslib.rotMatrix (R := ℤ) a i j : ℚ)|) =
            ∑ j : Fin n, |(a j : ℚ)| := by
          exact_mod_cast hsum
        simpa only [Matrix.map_apply, eq_intCast] using hsumQ

private theorem exists_mod_quotient_poly (p : BfvParams) (hdvd : p.t ∣ p.q)
    (s a : Cslib.Negacyclic (ZMod p.q) p.n) (eInt : Cslib.Negacyclic ℤ p.n)
    (m : Cslib.Negacyclic (ZMod p.t) p.n) (B_e : ℕ)
    (he : ∀ i : Fin p.n, |eInt.coeffs i| ≤ B_e) (hBe : 2 * B_e < p.q) :
    let ct := bfvEncrypt p s a (negacyclicMap (Int.castRingHom (ZMod p.q)) eInt) m
    let S := liftCenteredPoly s
    let B_S : ℕ := ∑ j : Fin p.n, (S.coeffs j).natAbs
    ∃ K : Cslib.Negacyclic ℤ p.n,
      liftCenteredPoly ct.c0 + liftCenteredPoly ct.c1 * S =
        (p.delta : ℤ) • liftPlaintext m + eInt + (p.q : ℤ) • K ∧
      ∀ i : Fin p.n, |K.coeffs i| ≤ (B_S : ℤ) + 2 := by
  intro ct S B_S
  have : NeZero p.q := ⟨Nat.pos_iff_ne_zero.mp p.q_pos⟩
  have : NeZero p.t := ⟨Nat.pos_iff_ne_zero.mp p.t_pos⟩
  have hmul_eq : p.delta * p.t = p.q := by
    rw [BfvParams.delta_eq_div]
    exact Nat.div_mul_cancel hdvd
  let diff := liftCenteredPoly ct.c0 + liftCenteredPoly ct.c1 * S -
    ((p.delta : ℤ) • liftPlaintext m + eInt)
  have hdvd_coeff : ∀ i : Fin p.n, (p.q : ℤ) ∣ diff.coeffs i := by
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hmap_cast : negacyclicMap (Int.castRingHom (ZMod p.q)) diff = 0 := by
      have hcastC0 :
          negacyclicMap (Int.castRingHom (ZMod p.q)) (liftCenteredPoly ct.c0) = ct.c0 := by
        apply Cslib.Negacyclic.ext; funext j
        simp only [coeffs_negacyclicMap, coeffs_liftCenteredPoly, eq_intCast, ZMod.coe_valMinAbs]
      have hcastC1 :
          negacyclicMap (Int.castRingHom (ZMod p.q)) (liftCenteredPoly ct.c1) = ct.c1 := by
        apply Cslib.Negacyclic.ext; funext j
        simp only [coeffs_negacyclicMap, coeffs_liftCenteredPoly, eq_intCast, ZMod.coe_valMinAbs]
      have hcastS : negacyclicMap (Int.castRingHom (ZMod p.q)) S = s := by
        apply Cslib.Negacyclic.ext; funext j
        simp only [coeffs_negacyclicMap, S, coeffs_liftCenteredPoly, eq_intCast, ZMod.coe_valMinAbs]
      simp only [diff, map_sub, map_add, map_mul, hcastC0, hcastC1, hcastS]
      rw [show ct.c0 + ct.c1 * s =
          Cslib.Negacyclic.ofCoeffs (fun j ↦ ((p.delta * (m.coeffs j).val : ℕ) : ZMod p.q)) +
            negacyclicMap (Int.castRingHom (ZMod p.q)) eInt from bfvEncrypt_phase p s a _ m]
      have hdm : negacyclicMap (Int.castRingHom (ZMod p.q)) ((p.delta : ℤ) • liftPlaintext m) =
          Cslib.Negacyclic.ofCoeffs (fun j ↦ ((p.delta * (m.coeffs j).val : ℕ) : ZMod p.q)) := by
        apply Cslib.Negacyclic.ext; funext j
        simp only [coeffs_negacyclicMap, Cslib.Negacyclic.coeffs_smul, Pi.smul_apply,
          coeffs_liftPlaintext, smul_eq_mul, eq_intCast]
        push_cast
        rfl
      rw [hdm, sub_self]
    have hi := congrArg (fun x : Cslib.Negacyclic (ZMod p.q) p.n ↦ x.coeffs i) hmap_cast
    simpa only [coeffs_negacyclicMap, eq_intCast, Cslib.Negacyclic.coeffs_zero, Pi.zero_apply]
      using hi
  let K : Cslib.Negacyclic ℤ p.n := Cslib.Negacyclic.ofCoeffs fun i ↦ diff.coeffs i / (p.q : ℤ)
  refine ⟨K, ?_, ?_⟩
  · apply Cslib.Negacyclic.ext; funext i
    have hki : (p.q : ℤ) * K.coeffs i = diff.coeffs i := by
      simpa only [K, Cslib.Negacyclic.coeffs_ofCoeffs] using Int.mul_ediv_cancel' (hdvd_coeff i)
    simp only [Cslib.Negacyclic.coeffs_add, Cslib.Negacyclic.coeffs_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, hki]
    simp only [diff, Cslib.Negacyclic.coeffs_sub, Cslib.Negacyclic.coeffs_add,
      Cslib.Negacyclic.coeffs_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · intro i
    have hqPos : (0 : ℤ) < (p.q : ℤ) := Nat.cast_pos.mpr p.q_pos
    have hki : (p.q : ℤ) * K.coeffs i = diff.coeffs i := by
      simpa only [K, Cslib.Negacyclic.coeffs_ofCoeffs] using Int.mul_ediv_cancel' (hdvd_coeff i)
    have hC0 : |((liftCenteredPoly ct.c0).coeffs i)| ≤ (p.q / 2 : ℕ) := by
      rw [coeffs_liftCenteredPoly, ← Int.natCast_natAbs]
      exact_mod_cast ZMod.natAbs_valMinAbs_le (ct.c0.coeffs i)
    have hC1 : ∀ j, |((liftCenteredPoly ct.c1).coeffs j)| ≤ (p.q / 2 : ℕ) := fun j ↦ by
      rw [coeffs_liftCenteredPoly, ← Int.natCast_natAbs]
      exact_mod_cast ZMod.natAbs_valMinAbs_le (ct.c1.coeffs j)
    have hC1S : |(liftCenteredPoly ct.c1 * S).coeffs i| ≤ (B_S : ℤ) * (p.q / 2 : ℕ) := by
      rw [Cslib.Negacyclic.coeffs_mul, Cslib.negacyclicMul_comm]
      have hle := Cslib.abs_negacyclicMul_le_sum_abs_mul (a := S.coeffs)
        (b := (liftCenteredPoly ct.c1).coeffs) hC1 i
      have hBS : ∑ j : Fin p.n, |S.coeffs j| = (B_S : ℤ) := by
        simp only [B_S, Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact Int.abs_eq_natAbs (S.coeffs j)
      rwa [hBS] at hle
    have hdm : |((p.delta : ℤ) • liftPlaintext m).coeffs i| < (p.q : ℤ) := by
      simp only [Cslib.Negacyclic.coeffs_smul, Pi.smul_apply, coeffs_liftPlaintext, smul_eq_mul]
      rw [abs_of_nonneg (by positivity)]
      have hlt : (m.coeffs i).val < p.t := ZMod.val_lt (m.coeffs i)
      have hmul_lt : p.delta * (m.coeffs i).val < p.delta * p.t :=
        Nat.mul_lt_mul_of_pos_left hlt p.delta_pos
      rw [hmul_eq] at hmul_lt
      exact_mod_cast hmul_lt
    have heI : |eInt.coeffs i| ≤ (B_e : ℤ) := he i
    have hhalf : 2 * ((p.q / 2 : ℕ) : ℤ) ≤ (p.q : ℤ) := by omega
    have hdiff_le : |diff.coeffs i| ≤ (p.q : ℤ) * ((B_S : ℤ) + 2) := by
      have h1 : |diff.coeffs i| ≤
          |(liftCenteredPoly ct.c0).coeffs i| + |(liftCenteredPoly ct.c1 * S).coeffs i| +
            |((p.delta : ℤ) • liftPlaintext m).coeffs i| + |eInt.coeffs i| := by
        simp only [diff, Cslib.Negacyclic.coeffs_sub, Cslib.Negacyclic.coeffs_add,
          Pi.sub_apply, Pi.add_apply]
        calc |((liftCenteredPoly ct.c0).coeffs i + (liftCenteredPoly ct.c1 * S).coeffs i) -
              (((p.delta : ℤ) • liftPlaintext m).coeffs i + eInt.coeffs i)|
            ≤ |(liftCenteredPoly ct.c0).coeffs i + (liftCenteredPoly ct.c1 * S).coeffs i| +
              |((p.delta : ℤ) • liftPlaintext m).coeffs i + eInt.coeffs i| := abs_sub _ _
          _ ≤ (|(liftCenteredPoly ct.c0).coeffs i| + |(liftCenteredPoly ct.c1 * S).coeffs i|) +
              (|((p.delta : ℤ) • liftPlaintext m).coeffs i| + |eInt.coeffs i|) :=
              add_le_add (abs_add_le _ _) (abs_add_le _ _)
          _ = _ := by ring
      have hBeZ : 2 * (B_e : ℤ) < (p.q : ℤ) := by exact_mod_cast hBe
      have hBS_nonneg : (0 : ℤ) ≤ (B_S : ℤ) := Nat.cast_nonneg _
      have hBS_mul : (B_S : ℤ) * ((p.q / 2 : ℕ) : ℤ) ≤ (B_S : ℤ) * (p.q : ℤ) :=
        mul_le_mul_of_nonneg_left (by omega) hBS_nonneg
      linarith
    have hqK : (p.q : ℤ) * |K.coeffs i| ≤ (p.q : ℤ) * ((B_S : ℤ) + 2) := by
      calc (p.q : ℤ) * |K.coeffs i|
          = |(p.q : ℤ) * K.coeffs i| := by rw [abs_mul, abs_of_pos hqPos]
        _ = |diff.coeffs i| := by rw [hki]
        _ ≤ (p.q : ℤ) * ((B_S : ℤ) + 2) := hdiff_le
    exact le_of_mul_le_mul_left hqK hqPos

/-- Fan–Vercauteren BFV homomorphic multiplication soundness (§2.6 Eq. 10, `main.tex:200`):
assuming `t ∣ q` (`q = Δ t`), integer noise bounds `|e₁_i|, |e₂_i| ≤ B_e`, and the explicit
multiplicative noise budget
`2 * (2 * n * t * (B_S + 3) * B_e * Δ + n * B_e²) + (1 + B_S + B_S²) * Δ < Δ²`
(where `B_S = ∑ j, |s_j|`), degree-2 decryption of `bfvMulTensor ct₁ ct₂` recovers `m₁ * m₂`
exactly in `ℤ_t[X] / (X^n + 1)`. -/
theorem bfvDecryptDeg2_bfvMulTensor (p : BfvParams) (hdvd : p.t ∣ p.q)
    (s a₁ a₂ : Cslib.Negacyclic (ZMod p.q) p.n)
    (e₁Int e₂Int : Cslib.Negacyclic ℤ p.n)
    (m₁ m₂ : Cslib.Negacyclic (ZMod p.t) p.n) (B_e : ℕ)
    (he₁ : ∀ i : Fin p.n, |e₁Int.coeffs i| ≤ B_e)
    (he₂ : ∀ i : Fin p.n, |e₂Int.coeffs i| ≤ B_e)
    (hBe : 2 * B_e < p.q)
    (hbudget :
      let B_S : ℕ := ∑ j : Fin p.n, ((liftCenteredPoly s).coeffs j).natAbs
      2 * (2 * p.n * p.t * (B_S + 3) * B_e * p.delta + p.n * B_e * B_e) +
        (1 + B_S + B_S * B_S) * p.delta < p.delta * p.delta) :
    bfvDecryptDeg2 p
      (bfvMulTensor p
        (bfvEncrypt p s a₁ (negacyclicMap (Int.castRingHom (ZMod p.q)) e₁Int) m₁)
        (bfvEncrypt p s a₂ (negacyclicMap (Int.castRingHom (ZMod p.q)) e₂Int) m₂)) s =
      m₁ * m₂ := by
  have : NeZero p.t := ⟨Nat.pos_iff_ne_zero.mp p.t_pos⟩
  have : NeZero p.q := ⟨Nat.pos_iff_ne_zero.mp p.q_pos⟩
  have hmul_eq : p.delta * p.t = p.q := by
    rw [BfvParams.delta_eq_div]
    exact Nat.div_mul_cancel hdvd
  have hΔpos : (0 : ℚ) < (p.delta : ℚ) := Nat.cast_pos.mpr p.delta_pos
  have hΔne : (p.delta : ℚ) ≠ 0 := ne_of_gt hΔpos
  have htq : (p.t : ℚ) / (p.q : ℚ) = 1 / (p.delta : ℚ) := by
    have hqQ : (p.q : ℚ) = (p.delta : ℚ) * (p.t : ℚ) := by exact_mod_cast hmul_eq.symm
    have htNe : (p.t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp p.t_pos)
    rw [hqQ]
    field_simp [hΔne, htNe]
  let ct₁ := bfvEncrypt p s a₁ (negacyclicMap (Int.castRingHom (ZMod p.q)) e₁Int) m₁
  let ct₂ := bfvEncrypt p s a₂ (negacyclicMap (Int.castRingHom (ZMod p.q)) e₂Int) m₂
  let S := liftCenteredPoly s
  let B_S : ℕ := ∑ j : Fin p.n, (S.coeffs j).natAbs
  obtain ⟨K₁, hK₁, hK₁le⟩ := exists_mod_quotient_poly p hdvd s a₁ e₁Int m₁ B_e he₁ hBe
  obtain ⟨K₂, hK₂, hK₂le⟩ := exists_mod_quotient_poly p hdvd s a₂ e₂Int m₂ B_e he₂ hBe
  let C₀ := liftCenteredPoly ct₁.c0
  let C₁ := liftCenteredPoly ct₁.c1
  let C₀' := liftCenteredPoly ct₂.c0
  let C₁' := liftCenteredPoly ct₂.c1
  let D₀ := roundScalePoly p.t p.q (C₀ * C₀')
  let D₁ := roundScalePoly p.t p.q (C₀ * C₁' + C₁ * C₀')
  let D₂ := roundScalePoly p.t p.q (C₁ * C₁')
  let U₁ := liftPlaintext m₁ + (p.t : ℤ) • K₁
  let U₂ := liftPlaintext m₂ + (p.t : ℤ) • K₂
  have hU₁_eq : C₀ + C₁ * S = (p.delta : ℤ) • U₁ + e₁Int := by
    rw [hK₁]
    apply Cslib.Negacyclic.ext; funext i
    simp only [U₁, Cslib.Negacyclic.coeffs_add, Cslib.Negacyclic.coeffs_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    have hqZ : (p.q : ℤ) = (p.delta : ℤ) * (p.t : ℤ) := by exact_mod_cast hmul_eq.symm
    rw [hqZ]
    ring
  have hU₂_eq : C₀' + C₁' * S = (p.delta : ℤ) • U₂ + e₂Int := by
    rw [hK₂]
    apply Cslib.Negacyclic.ext; funext i
    simp only [U₂, Cslib.Negacyclic.coeffs_add, Cslib.Negacyclic.coeffs_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    have hqZ : (p.q : ℤ) = (p.delta : ℤ) * (p.t : ℤ) := by exact_mod_cast hmul_eq.symm
    rw [hqZ]
    ring
  have hU₁_le : ∀ i : Fin p.n, |U₁.coeffs i| ≤ (p.t * (B_S + 3) : ℕ) := by
    intro i
    simp only [U₁, Cslib.Negacyclic.coeffs_add, Cslib.Negacyclic.coeffs_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, coeffs_liftPlaintext]
    have hmlt : (m₁.coeffs i).val < p.t := ZMod.val_lt (m₁.coeffs i)
    have h1 := abs_add_le (((m₁.coeffs i).val : ℤ)) ((p.t : ℤ) * K₁.coeffs i)
    have hma : |((m₁.coeffs i).val : ℤ)| = ((m₁.coeffs i).val : ℤ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    have htk : |(p.t : ℤ) * K₁.coeffs i| = (p.t : ℤ) * |K₁.coeffs i| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have h2 : (p.t : ℤ) * |K₁.coeffs i| ≤ (p.t : ℤ) * ((B_S : ℤ) + 2) :=
      mul_le_mul_of_nonneg_left (hK₁le i) (Nat.cast_nonneg _)
    push_cast
    linarith
  have hU₂_le : ∀ i : Fin p.n, |U₂.coeffs i| ≤ (p.t * (B_S + 3) : ℕ) := by
    intro i
    simp only [U₂, Cslib.Negacyclic.coeffs_add, Cslib.Negacyclic.coeffs_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, coeffs_liftPlaintext]
    have hmlt : (m₂.coeffs i).val < p.t := ZMod.val_lt (m₂.coeffs i)
    have h1 := abs_add_le (((m₂.coeffs i).val : ℤ)) ((p.t : ℤ) * K₂.coeffs i)
    have hma : |((m₂.coeffs i).val : ℤ)| = ((m₂.coeffs i).val : ℤ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    have htk : |(p.t : ℤ) * K₂.coeffs i| = (p.t : ℤ) * |K₂.coeffs i| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have h2 : (p.t : ℤ) * |K₂.coeffs i| ≤ (p.t : ℤ) * ((B_S : ℤ) + 2) :=
      mul_le_mul_of_nonneg_left (hK₂le i) (Nat.cast_nonneg _)
    push_cast
    linarith
  let toQ : Cslib.Negacyclic ℤ p.n →+* Cslib.Negacyclic ℚ p.n :=
    negacyclicMap (Int.castRingHom ℚ)
  let R₀ : Cslib.Negacyclic ℚ p.n := toQ D₀ - (1 / (p.delta : ℚ)) • toQ (C₀ * C₀')
  let R₁ : Cslib.Negacyclic ℚ p.n := toQ D₁ - (1 / (p.delta : ℚ)) • toQ (C₀ * C₁' + C₁ * C₀')
  let R₂ : Cslib.Negacyclic ℚ p.n := toQ D₂ - (1 / (p.delta : ℚ)) • toQ (C₁ * C₁')
  have hR_le : ∀ (P : Cslib.Negacyclic ℤ p.n) (i : Fin p.n),
      |(toQ (roundScalePoly p.t p.q P) - (1 / (p.delta : ℚ)) • toQ P).coeffs i| ≤ 1 / 2 := by
    intro P i
    simp only [toQ, Cslib.Negacyclic.coeffs_sub, Cslib.Negacyclic.coeffs_smul, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, coeffs_negacyclicMap, coeffs_roundScalePoly, eq_intCast]
    rw [htq, abs_sub_comm]
    exact abs_sub_round ((1 / (p.delta : ℚ)) * (P.coeffs i : ℚ))
  have hR₀_le : ∀ i, |R₀.coeffs i| ≤ 1 / 2 := hR_le _
  have hR₁_le : ∀ i, |R₁.coeffs i| ≤ 1 / 2 := hR_le _
  have hR₂_le : ∀ i, |R₂.coeffs i| ≤ 1 / 2 := hR_le _
  have hS_sum : ∑ j : Fin p.n, |(S.coeffs j : ℚ)| = (B_S : ℚ) := by
    simp only [B_S, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have htoQS : (toQ S).coeffs = fun k ↦ (S.coeffs k : ℚ) := by
    funext k
    simp only [toQ, coeffs_negacyclicMap, eq_intCast]
  have hR₁S_le : ∀ i, |(R₁ * toQ S).coeffs i| ≤ (B_S : ℚ) * (1 / 2) := by
    intro i
    rw [Cslib.Negacyclic.coeffs_mul, Cslib.negacyclicMul_comm, htoQS]
    have h := abs_negacyclicMul_rat_le_sum_abs_mul (a := S.coeffs) (b := R₁.coeffs) hR₁_le i
    rw [hS_sum] at h
    exact h
  have hR₂S_le : ∀ i, |(R₂ * toQ S).coeffs i| ≤ (B_S : ℚ) * (1 / 2) := by
    intro i
    rw [Cslib.Negacyclic.coeffs_mul, Cslib.negacyclicMul_comm, htoQS]
    have h := abs_negacyclicMul_rat_le_sum_abs_mul (a := S.coeffs) (b := R₂.coeffs) hR₂_le i
    rw [hS_sum] at h
    exact h
  have hR₂SS_le : ∀ i, |(R₂ * (toQ S * toQ S)).coeffs i| ≤ (B_S : ℚ) * ((B_S : ℚ) * (1 / 2)) := by
    intro i
    rw [← mul_assoc, Cslib.Negacyclic.coeffs_mul, Cslib.negacyclicMul_comm, htoQS]
    have h := abs_negacyclicMul_rat_le_sum_abs_mul (a := S.coeffs)
      (b := (R₂ * toQ S).coeffs) hR₂S_le i
    rw [hS_sum] at h
    exact h
  have hphase_Q :
      (1 / (p.delta : ℚ)) • toQ (D₀ + D₁ * S + D₂ * (S * S)) =
        toQ (U₁ * U₂) +
          (1 / (p.delta : ℚ)) • toQ (U₁ * e₂Int + U₂ * e₁Int) +
          (1 / ((p.delta : ℚ) * (p.delta : ℚ))) • toQ (e₁Int * e₂Int) +
          (1 / (p.delta : ℚ)) • (R₀ + R₁ * toQ S + R₂ * (toQ S * toQ S)) := by
    have hD₀ : toQ D₀ = (1 / (p.delta : ℚ)) • toQ (C₀ * C₀') + R₀ := by simp [R₀]
    have hD₁ : toQ D₁ = (1 / (p.delta : ℚ)) • toQ (C₀ * C₁' + C₁ * C₀') + R₁ := by simp [R₁]
    have hD₂ : toQ D₂ = (1 / (p.delta : ℚ)) • toQ (C₁ * C₁') + R₂ := by simp [R₂]
    have hprod : toQ (C₀ * C₀') + toQ (C₀ * C₁' + C₁ * C₀') * toQ S +
        toQ (C₁ * C₁') * (toQ S * toQ S) =
        toQ ((C₀ + C₁ * S) * (C₀' + C₁' * S)) := by
      simp only [map_add, map_mul]
      ring
    have hUprod : toQ ((C₀ + C₁ * S) * (C₀' + C₁' * S)) =
        ((p.delta : ℚ) * (p.delta : ℚ)) • toQ (U₁ * U₂) +
          (p.delta : ℚ) • toQ (U₁ * e₂Int + U₂ * e₁Int) + toQ (e₁Int * e₂Int) := by
      rw [hU₁_eq, hU₂_eq]
      have hsmulQ : ∀ U : Cslib.Negacyclic ℤ p.n,
          toQ ((p.delta : ℤ) • U) = (p.delta : ℚ) • toQ U := by
        intro U
        apply Cslib.Negacyclic.ext; funext j
        simp only [toQ, coeffs_negacyclicMap, Cslib.Negacyclic.coeffs_smul, Pi.smul_apply,
          smul_eq_mul, eq_intCast]
        push_cast
        rfl
      have h1 : toQ (((p.delta : ℤ) • U₁ + e₁Int) * ((p.delta : ℤ) • U₂ + e₂Int)) =
          ((p.delta : ℚ) • toQ U₁ + toQ e₁Int) * ((p.delta : ℚ) • toQ U₂ + toQ e₂Int) := by
        rw [map_mul, map_add, map_add, hsmulQ U₁, hsmulQ U₂]
      rw [h1]
      have h2 : ((p.delta : ℚ) • toQ U₁ + toQ e₁Int) * ((p.delta : ℚ) • toQ U₂ + toQ e₂Int) =
          ((p.delta : ℚ) * (p.delta : ℚ)) • (toQ U₁ * toQ U₂) +
            (p.delta : ℚ) • (toQ U₁ * toQ e₂Int + toQ U₂ * toQ e₁Int) +
            toQ e₁Int * toQ e₂Int := by
        simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
        rw [mul_comm (toQ e₁Int) (toQ U₂)]
        abel
      rw [h2]
      simp only [map_mul, map_add]
    have hsum : toQ (D₀ + D₁ * S + D₂ * (S * S)) =
        (1 / (p.delta : ℚ)) • toQ ((C₀ + C₁ * S) * (C₀' + C₁' * S)) +
          (R₀ + R₁ * toQ S + R₂ * (toQ S * toQ S)) := by
      rw [map_add, map_add, map_mul, map_mul, map_mul, hD₀, hD₁, hD₂, ← hprod]
      simp only [add_mul, smul_mul_assoc, smul_add]
      abel
    rw [hsum, hUprod]
    simp only [smul_add, smul_smul]
    have h1 : 1 / (p.delta : ℚ) * (1 / (p.delta : ℚ) * ((p.delta : ℚ) * (p.delta : ℚ))) = 1 := by
      field_simp [hΔne]
    have h2 : 1 / (p.delta : ℚ) * (1 / (p.delta : ℚ) * (p.delta : ℚ)) = 1 / (p.delta : ℚ) := by
      field_simp [hΔne]
    have h3 : 1 / (p.delta : ℚ) * (1 / (p.delta : ℚ)) =
        1 / ((p.delta : ℚ) * (p.delta : ℚ)) := by
      field_simp [hΔne]
    rw [h1, one_smul, h2, h3]
  apply Cslib.Negacyclic.ext
  funext i
  rw [coeffs_bfvDecryptDeg2]
  have hlift_mod :
      ((bfvMulTensor p ct₁ ct₂).d0 + (bfvMulTensor p ct₁ ct₂).d1 * s +
        (bfvMulTensor p ct₁ ct₂).d2 * (s * s)).coeffs i =
      (((D₀ + D₁ * S + D₂ * (S * S)).coeffs i : ℤ) : ZMod p.q) := by
    have hcastS : negacyclicMap (Int.castRingHom (ZMod p.q)) S = s := by
      apply Cslib.Negacyclic.ext; funext j
      simp only [coeffs_negacyclicMap, S, coeffs_liftCenteredPoly, eq_intCast, ZMod.coe_valMinAbs]
    have hmap : negacyclicMap (Int.castRingHom (ZMod p.q)) (D₀ + D₁ * S + D₂ * (S * S)) =
        (bfvMulTensor p ct₁ ct₂).d0 + (bfvMulTensor p ct₁ ct₂).d1 * s +
          (bfvMulTensor p ct₁ ct₂).d2 * (s * s) := by
      simp only [map_add, map_mul, hcastS, bfvMulTensor_d0, bfvMulTensor_d1, bfvMulTensor_d2,
        D₀, D₁, D₂, C₀, C₁, C₀', C₁']
    rw [← hmap, coeffs_negacyclicMap, eq_intCast]
  rw [hlift_mod, bfvRoundCoeff_intCast p.q_pos, htq]
  have hi_eq :
      1 / (p.delta : ℚ) * (((D₀ + D₁ * S + D₂ * (S * S)).coeffs i : ℤ) : ℚ) =
        (((U₁ * U₂).coeffs i : ℤ) : ℚ) +
          1 / (p.delta : ℚ) * (((U₁ * e₂Int + U₂ * e₁Int).coeffs i : ℤ) : ℚ) +
          1 / ((p.delta : ℚ) * (p.delta : ℚ)) * (((e₁Int * e₂Int).coeffs i : ℤ) : ℚ) +
          1 / (p.delta : ℚ) *
            (R₀.coeffs i + (R₁ * toQ S).coeffs i + (R₂ * (toQ S * toQ S)).coeffs i) := by
    have h0 := congrArg (fun x : Cslib.Negacyclic ℚ p.n ↦ x.coeffs i) hphase_Q
    simpa only [Cslib.Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul,
      Cslib.Negacyclic.coeffs_add, Pi.add_apply, toQ, coeffs_negacyclicMap, eq_intCast] using h0
  rw [hi_eq]
  set err : ℚ :=
    1 / (p.delta : ℚ) * (((U₁ * e₂Int + U₂ * e₁Int).coeffs i : ℤ) : ℚ) +
      1 / ((p.delta : ℚ) * (p.delta : ℚ)) * (((e₁Int * e₂Int).coeffs i : ℤ) : ℚ) +
      1 / (p.delta : ℚ) * (R₀.coeffs i + (R₁ * toQ S).coeffs i + (R₂ * (toQ S * toQ S)).coeffs i)
  have herr_lt : |err| < 1 / 2 := by
    have hUe1 : |(U₁ * e₂Int).coeffs i| ≤ (p.n : ℤ) * (p.t * (B_S + 3) : ℕ) * (B_e : ℤ) := by
      rw [Cslib.Negacyclic.coeffs_mul]
      exact Cslib.abs_negacyclicMul_le hU₁_le he₂ i
    have hUe2 : |(U₂ * e₁Int).coeffs i| ≤ (p.n : ℤ) * (p.t * (B_S + 3) : ℕ) * (B_e : ℤ) := by
      rw [Cslib.Negacyclic.coeffs_mul]
      exact Cslib.abs_negacyclicMul_le hU₂_le he₁ i
    have hee : |(e₁Int * e₂Int).coeffs i| ≤ (p.n : ℤ) * (B_e : ℤ) * (B_e : ℤ) := by
      rw [Cslib.Negacyclic.coeffs_mul]
      exact Cslib.abs_negacyclicMul_le he₁ he₂ i
    have hUe_sum : |(((U₁ * e₂Int + U₂ * e₁Int).coeffs i : ℤ) : ℚ)| ≤
        2 * (p.n : ℚ) * (p.t : ℚ) * ((B_S : ℚ) + 3) * (B_e : ℚ) := by
      have hz : |(U₁ * e₂Int + U₂ * e₁Int).coeffs i| ≤
          2 * ((p.n : ℤ) * (p.t * (B_S + 3) : ℕ) * (B_e : ℤ)) := by
        rw [Cslib.Negacyclic.coeffs_add, Pi.add_apply]
        linarith [abs_add_le ((U₁ * e₂Int).coeffs i) ((U₂ * e₁Int).coeffs i)]
      have hq : |(((U₁ * e₂Int + U₂ * e₁Int).coeffs i : ℤ) : ℚ)| ≤
          ((2 * ((p.n : ℤ) * (p.t * (B_S + 3) : ℕ) * (B_e : ℤ)) : ℤ) : ℚ) := by
        exact_mod_cast hz
      push_cast at hq
      linarith
    have hee_Q : |(((e₁Int * e₂Int).coeffs i : ℤ) : ℚ)| ≤
        (p.n : ℚ) * (B_e : ℚ) * (B_e : ℚ) := by
      exact_mod_cast hee
    have hR_sum : |R₀.coeffs i + (R₁ * toQ S).coeffs i + (R₂ * (toQ S * toQ S)).coeffs i| ≤
        (1 + (B_S : ℚ) + (B_S : ℚ) * (B_S : ℚ)) / 2 := by
      have h1 := abs_add_le (R₀.coeffs i + (R₁ * toQ S).coeffs i)
        ((R₂ * (toQ S * toQ S)).coeffs i)
      have h2 := abs_add_le (R₀.coeffs i) ((R₁ * toQ S).coeffs i)
      linarith [hR₀_le i, hR₁S_le i, hR₂SS_le i]
    have htri : |err| ≤
        (1 / (p.delta : ℚ)) * |(((U₁ * e₂Int + U₂ * e₁Int).coeffs i : ℤ) : ℚ)| +
          (1 / ((p.delta : ℚ) * (p.delta : ℚ))) * |(((e₁Int * e₂Int).coeffs i : ℤ) : ℚ)| +
          (1 / (p.delta : ℚ)) *
            |R₀.coeffs i + (R₁ * toQ S).coeffs i + (R₂ * (toQ S * toQ S)).coeffs i| := by
      dsimp only [err]
      have ha1 := abs_add_le
        (1 / (p.delta : ℚ) * (((U₁ * e₂Int + U₂ * e₁Int).coeffs i : ℤ) : ℚ) +
          1 / ((p.delta : ℚ) * (p.delta : ℚ)) * (((e₁Int * e₂Int).coeffs i : ℤ) : ℚ))
        (1 / (p.delta : ℚ) *
          (R₀.coeffs i + (R₁ * toQ S).coeffs i + (R₂ * (toQ S * toQ S)).coeffs i))
      have ha2 := abs_add_le
        (1 / (p.delta : ℚ) * (((U₁ * e₂Int + U₂ * e₁Int).coeffs i : ℤ) : ℚ))
        (1 / ((p.delta : ℚ) * (p.delta : ℚ)) * (((e₁Int * e₂Int).coeffs i : ℤ) : ℚ))
      simp only [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 1 / (p.delta : ℚ)),
        abs_of_pos (by positivity : (0 : ℚ) < 1 / ((p.delta : ℚ) * (p.delta : ℚ)))] at ha1 ha2
      linarith
    have hbound :
        (1 / (p.delta : ℚ)) * (2 * (p.n : ℚ) * (p.t : ℚ) * ((B_S : ℚ) + 3) * (B_e : ℚ)) +
          (1 / ((p.delta : ℚ) * (p.delta : ℚ))) * ((p.n : ℚ) * (B_e : ℚ) * (B_e : ℚ)) +
          (1 / (p.delta : ℚ)) * ((1 + (B_S : ℚ) + (B_S : ℚ) * (B_S : ℚ)) / 2) < 1 / 2 := by
      have hbQ :
          (2 : ℚ) * (2 * (p.n : ℚ) * (p.t : ℚ) * ((B_S : ℚ) + 3) * (B_e : ℚ) * (p.delta : ℚ) +
            (p.n : ℚ) * (B_e : ℚ) * (B_e : ℚ)) +
            (1 + (B_S : ℚ) + (B_S : ℚ) * (B_S : ℚ)) * (p.delta : ℚ) <
            (p.delta : ℚ) * (p.delta : ℚ) := by
        exact_mod_cast hbudget
      have hpos2 : (0 : ℚ) < 2 * ((p.delta : ℚ) * (p.delta : ℚ)) := by positivity
      rw [← sub_pos]
      have hident :
          1 / 2 -
            ((1 / (p.delta : ℚ)) * (2 * (p.n : ℚ) * (p.t : ℚ) * ((B_S : ℚ) + 3) * (B_e : ℚ)) +
              (1 / ((p.delta : ℚ) * (p.delta : ℚ))) * ((p.n : ℚ) * (B_e : ℚ) * (B_e : ℚ)) +
              (1 / (p.delta : ℚ)) * ((1 + (B_S : ℚ) + (B_S : ℚ) * (B_S : ℚ)) / 2)) =
            ((p.delta : ℚ) * (p.delta : ℚ) -
              (2 * (2 * (p.n : ℚ) * (p.t : ℚ) * ((B_S : ℚ) + 3) * (B_e : ℚ) * (p.delta : ℚ) +
                (p.n : ℚ) * (B_e : ℚ) * (B_e : ℚ)) +
                (1 + (B_S : ℚ) + (B_S : ℚ) * (B_S : ℚ)) * (p.delta : ℚ))) /
              (2 * ((p.delta : ℚ) * (p.delta : ℚ))) := by
        field_simp [hΔne]
      rw [hident]
      exact div_pos (sub_pos.mpr hbQ) hpos2
    have hm1 := mul_le_mul_of_nonneg_left hUe_sum (by positivity : (0 : ℚ) ≤ 1 / (p.delta : ℚ))
    have hm2 := mul_le_mul_of_nonneg_left hee_Q
      (by positivity : (0 : ℚ) ≤ 1 / ((p.delta : ℚ) * (p.delta : ℚ)))
    have hm3 := mul_le_mul_of_nonneg_left hR_sum (by positivity : (0 : ℚ) ≤ 1 / (p.delta : ℚ))
    linarith
  have hround :
      round (((U₁ * U₂).coeffs i : ℚ) +
        1 / (p.delta : ℚ) * (((U₁ * e₂Int + U₂ * e₁Int).coeffs i : ℤ) : ℚ) +
        1 / ((p.delta : ℚ) * (p.delta : ℚ)) * (((e₁Int * e₂Int).coeffs i : ℤ) : ℚ) +
        1 / (p.delta : ℚ) *
          (R₀.coeffs i + (R₁ * toQ S).coeffs i + (R₂ * (toQ S * toQ S)).coeffs i)) =
      (U₁ * U₂).coeffs i := by
    have hassoc :
        ((U₁ * U₂).coeffs i : ℚ) +
          1 / (p.delta : ℚ) * (((U₁ * e₂Int + U₂ * e₁Int).coeffs i : ℤ) : ℚ) +
          1 / ((p.delta : ℚ) * (p.delta : ℚ)) * (((e₁Int * e₂Int).coeffs i : ℤ) : ℚ) +
          1 / (p.delta : ℚ) *
            (R₀.coeffs i + (R₁ * toQ S).coeffs i + (R₂ * (toQ S * toQ S)).coeffs i) =
        ((U₁ * U₂).coeffs i : ℚ) + err := by
      dsimp only [err]; ring
    rw [hassoc, round_intCast_add, round_eq_zero_of_abs_lt_half herr_lt, add_zero]
  rw [hround]
  have hcastT : negacyclicMap (Int.castRingHom (ZMod p.t)) (U₁ * U₂) = m₁ * m₂ := by
    rw [map_mul]
    have hcastU : ∀ (m : Cslib.Negacyclic (ZMod p.t) p.n) (K : Cslib.Negacyclic ℤ p.n),
        negacyclicMap (Int.castRingHom (ZMod p.t)) (liftPlaintext m + (p.t : ℤ) • K) = m := by
      intro m K
      apply Cslib.Negacyclic.ext; funext j
      simp only [coeffs_negacyclicMap, Cslib.Negacyclic.coeffs_add, Cslib.Negacyclic.coeffs_smul,
        Pi.add_apply, Pi.smul_apply, coeffs_liftPlaintext, smul_eq_mul, eq_intCast]
      push_cast
      simp
    rw [hcastU m₁ K₁, hcastU m₂ K₂]
  have hi_mod := congrArg (fun x : Cslib.Negacyclic (ZMod p.t) p.n ↦ x.coeffs i) hcastT
  simpa only [coeffs_negacyclicMap, eq_intCast] using hi_mod

/-- Unconditional non-degenerate joint-hypothesis witness for BFV decryption, homomorphic
addition, and degree-2 homomorphic multiplication on `n = 2, t = 2, q = 200` with nonzero secret
key, nonzero masks, nonzero noise, and nonzero plaintexts. -/
theorem bfv_operations_joint_witness :
    ∃ (p : BfvParams) (s a₁ a₂ : Cslib.Negacyclic (ZMod p.q) p.n)
      (e₁Int e₂Int : Cslib.Negacyclic ℤ p.n)
      (m₁ m₂ : Cslib.Negacyclic (ZMod p.t) p.n),
      IsPrimePowerModulus p.t ∧ p.t ∣ p.q ∧
      s ≠ 0 ∧ a₁ ≠ 0 ∧ a₂ ≠ 0 ∧ e₁Int ≠ 0 ∧ e₂Int ≠ 0 ∧ m₁ ≠ 0 ∧ m₂ ≠ 0 ∧
      bfvDecrypt p (bfvEncrypt p s a₁ (negacyclicMap (Int.castRingHom (ZMod p.q)) e₁Int) m₁) s =
        m₁ ∧
      bfvDecrypt p
        (bfvAdd
          (bfvEncrypt p s a₁ (negacyclicMap (Int.castRingHom (ZMod p.q)) e₁Int) m₁)
          (bfvEncrypt p s a₂ (negacyclicMap (Int.castRingHom (ZMod p.q)) e₂Int) m₂)) s =
        m₁ + m₂ ∧
      bfvDecryptDeg2 p
        (bfvMulTensor p
          (bfvEncrypt p s a₁ (negacyclicMap (Int.castRingHom (ZMod p.q)) e₁Int) m₁)
          (bfvEncrypt p s a₂ (negacyclicMap (Int.castRingHom (ZMod p.q)) e₂Int) m₂)) s =
        m₁ * m₂ := by
  let p : BfvParams := ⟨2, 2, 200, by omega, by omega, by omega⟩
  let s : Cslib.Negacyclic (ZMod p.q) p.n := Cslib.Negacyclic.ofCoeffs ![0, 1]
  let a₁ : Cslib.Negacyclic (ZMod p.q) p.n := Cslib.Negacyclic.ofCoeffs ![3, 5]
  let a₂ : Cslib.Negacyclic (ZMod p.q) p.n := Cslib.Negacyclic.ofCoeffs ![7, 11]
  let e₁Int : Cslib.Negacyclic ℤ p.n := Cslib.Negacyclic.ofCoeffs ![1, 0]
  let e₂Int : Cslib.Negacyclic ℤ p.n := Cslib.Negacyclic.ofCoeffs ![0, -1]
  let m₁ : Cslib.Negacyclic (ZMod p.t) p.n := Cslib.Negacyclic.ofCoeffs ![1, 1]
  let m₂ : Cslib.Negacyclic (ZMod p.t) p.n := Cslib.Negacyclic.ofCoeffs ![1, 0]
  have hS_norm : ∑ j : Fin p.n, ((liftCenteredPoly s).coeffs j).natAbs = 1 := by
    have h0 : ((liftCenteredPoly s).coeffs 0).natAbs = 0 := by simp [s, p]
    have h1 : ((liftCenteredPoly s).coeffs 1).natAbs = 1 := by
      have hval : ((1 : ZMod 200).valMinAbs) = 1 := by decide
      simp [s, p, hval]
    rw [Fin.sum_univ_two, h0, h1]
  refine ⟨p, s, a₁, a₂, e₁Int, e₂Int, m₁, m₂,
    (isPrimePowerModulus_iff 2).mpr ⟨2, 1, Nat.prime_two, by omega, rfl⟩, ⟨100, rfl⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun x : Cslib.Negacyclic (ZMod 200) 2 ↦ x.coeffs 1) h
    simp only [s, Cslib.Negacyclic.coeffs_zero, Pi.zero_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    exact absurd h1 (by decide)
  · intro h
    have h0 := congrArg (fun x : Cslib.Negacyclic (ZMod 200) 2 ↦ x.coeffs 0) h
    simp only [a₁, Cslib.Negacyclic.coeffs_zero, Pi.zero_apply,
      Matrix.cons_val_zero] at h0
    exact absurd h0 (by decide)
  · intro h
    have h0 := congrArg (fun x : Cslib.Negacyclic (ZMod 200) 2 ↦ x.coeffs 0) h
    simp only [a₂, Cslib.Negacyclic.coeffs_zero, Pi.zero_apply,
      Matrix.cons_val_zero] at h0
    exact absurd h0 (by decide)
  · intro h
    have h0 := congrArg (fun x : Cslib.Negacyclic ℤ 2 ↦ x.coeffs 0) h
    simp [e₁Int] at h0
  · intro h
    have h1 := congrArg (fun x : Cslib.Negacyclic ℤ 2 ↦ x.coeffs 1) h
    simp [e₂Int] at h1
  · intro h
    have h0 := congrArg (fun x : Cslib.Negacyclic (ZMod 2) 2 ↦ x.coeffs 0) h
    simp [m₁] at h0
  · intro h
    have h0 := congrArg (fun x : Cslib.Negacyclic (ZMod 2) 2 ↦ x.coeffs 0) h
    simp [m₂] at h0
  · exact bfvDecrypt_bfvEncrypt p ⟨100, rfl⟩ s a₁ e₁Int m₁ fun i ↦ by
      fin_cases i <;> norm_num [p, e₁Int]
  · exact bfvDecrypt_bfvAdd p ⟨100, rfl⟩ s a₁ a₂ e₁Int e₂Int m₁ m₂ fun i ↦ by
      fin_cases i <;> norm_num [p, e₁Int, e₂Int]
  · exact bfvDecryptDeg2_bfvMulTensor p ⟨100, rfl⟩ s a₁ a₂ e₁Int e₂Int m₁ m₂ 1
      (fun i ↦ by fin_cases i <;> norm_num [e₁Int])
      (fun i ↦ by fin_cases i <;> norm_num [e₂Int])
      (by dsimp only [p]; omega)
      (by dsimp only; rw [hS_norm, BfvParams.delta_eq_div]; norm_num [p])

/-! ### Section 2.8 and Section 3.2–3.3 Mathematical Primitives -/

/-- Concrete polynomial evaluation from §2.8 (`main.tex:273`): for `p(x) = 5x² + 3x + 7`,
`p(2) = 33`. -/
theorem examplePoly_eval_two : examplePoly.eval 2 = 33 := by
  rw [examplePoly_eq]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  norm_num

/-- Formula for the logistic (sigmoid) function from §3.2.1 (`main.tex:330`):
`f(x) = 1 / (1 + exp(-x))`. -/
theorem logisticFunction_eq_one_div (x : ℝ) :
    logisticFunction x = 1 / (1 + Real.exp (-x)) :=
  (Real.sigmoid_def x).trans (one_div _).symm

/-- The logistic function strictly maps `ℝ` into `(0, 1)`. -/
theorem logisticFunction_mem_Ioo (x : ℝ) :
    0 < logisticFunction x ∧ logisticFunction x < 1 :=
  ⟨Real.sigmoid_pos x, Real.sigmoid_lt_one x⟩

/-- Reflection symmetry `f(-x) = 1 - f(x)` of the logistic function. -/
theorem logisticFunction_neg (x : ℝ) : logisticFunction (-x) = 1 - logisticFunction x :=
  Real.sigmoid_neg x

/-- Value of the logistic function at the origin: `f(0) = 1 / 2`. -/
theorem logisticFunction_zero : logisticFunction 0 = 1 / 2 :=
  Real.sigmoid_zero.trans (one_div _).symm

/-- Strict monotonicity of the logistic function. -/
theorem logisticFunction_strictMono : StrictMono logisticFunction :=
  Real.sigmoid_strictMono

/-- Inner-product angle formula from §3.2.2 (`main.tex:347`) on `EuclideanSpace ℝ (Fin n)`:
`⟨a, b⟩ = ‖a‖ · ‖b‖ · cos(θ)`. -/
theorem inner_eq_norm_mul_norm_mul_cos_angle {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    inner ℝ a b = ‖a‖ * ‖b‖ * Real.cos (InnerProductGeometry.angle a b) := by
  rw [mul_comm (‖a‖ * ‖b‖), InnerProductGeometry.cos_angle_mul_norm_mul_norm]

/-- Exact characterization of the §3.2.3 displayed product (`main.tex:369, 374-376`): it equals
`v₁ ᵥ* m₁ᵀ`, pairing `v₁` with the rows of `m₁` rather than its columns. -/
theorem paperDisplayedVecMatrixProduct_eq_mulVec (v : Fin 3 → ℝ) (w : Fin 3 → Fin 3 → ℝ) :
    paperDisplayedVecMatrixProduct v w =
      Matrix.vecMul v (paperWeightMatrix w).transpose := by
  funext i
  rw [paperDisplayedVecMatrixProduct_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  simp only [Matrix.transpose_apply, paperWeightMatrix_apply]

/-- Source-note counterexample for §3.2.3 (`main.tex:352-377`): for an asymmetric weight matrix
`m₁`, the displayed expansion `[x₁ w₁₁ + x₂ w₂₁ + x₃ w₃₁, ...]` disagrees with the standard
row-vector–matrix product `v₁ ᵥ* m₁`. -/
theorem paperDisplayedVecMatrixProduct_ne_vecMul_counterexample :
    ∃ (v : Fin 3 → ℝ) (w : Fin 3 → Fin 3 → ℝ),
      paperDisplayedVecMatrixProduct v w ≠ Matrix.vecMul v (paperWeightMatrix w) := by
  let v : Fin 3 → ℝ := ![1, 0, 0]
  let w : Fin 3 → Fin 3 → ℝ := fun a b ↦ if a = 1 ∧ b = 0 then 1 else 0
  refine ⟨v, w, ?_⟩
  intro heq
  have h1 := congrArg (fun f : Fin 3 → ℝ ↦ f 1) heq
  rw [paperDisplayedVecMatrixProduct_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three] at h1
  simp only [paperWeightMatrix_apply, v, w] at h1
  norm_num at h1

/-- When `m₁` is symmetric, the displayed §3.2.3 formula agrees with the standard row-vector–matrix
product `v₁ ᵥ* m₁`. -/
theorem paperDisplayedVecMatrixProduct_eq_vecMul_of_symm (v : Fin 3 → ℝ) (w : Fin 3 → Fin 3 → ℝ)
    (hsym : (paperWeightMatrix w).IsSymm) :
    paperDisplayedVecMatrixProduct v w = Matrix.vecMul v (paperWeightMatrix w) := by
  rw [paperDisplayedVecMatrixProduct_eq_mulVec, hsym.eq]

/-- Nonnegativity of the Pearson chi-square GWAS statistic (§3.3.1, `main.tex:399`) for positive
degrees of freedom `d > 0` and positive expected counts `E_k > 0`. -/
theorem chiSquareStat_nonneg {n : ℕ} {d : ℝ} (hd : 0 < d)
    (observed expected : Fin n → ℝ) (hexp : ∀ k : Fin n, 0 < expected k) :
    0 ≤ chiSquareStat d observed expected := by
  rw [chiSquareStat_eq]
  refine mul_nonneg (by positivity) ?_
  exact Finset.sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) (le_of_lt (hexp k))

/-- The Pearson chi-square GWAS statistic vanishes if and only if observed frequencies equal
expected frequencies in every category (for `d > 0` and `E_k > 0`). -/
theorem chiSquareStat_eq_zero_iff {n : ℕ} {d : ℝ} (hd : 0 < d)
    (observed expected : Fin n → ℝ) (hexp : ∀ k : Fin n, 0 < expected k) :
    chiSquareStat d observed expected = 0 ↔ observed = expected := by
  rw [chiSquareStat_eq]
  have hdinv : (1 / d : ℝ) ≠ 0 := one_div_ne_zero (ne_of_gt hd)
  constructor
  · intro h
    have hsum : ∑ k : Fin n, (observed k - expected k) ^ 2 / expected k = 0 :=
      (mul_eq_zero.mp h).resolve_left hdinv
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        (observed k - expected k) ^ 2 / expected k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        div_nonneg (sq_nonneg _) (le_of_lt (hexp k))).mp hsum
    funext k
    have hk := hterm k (Finset.mem_univ k)
    have hsq : (observed k - expected k) ^ 2 = 0 :=
      (div_eq_zero_iff.mp hk).resolve_right (ne_of_gt (hexp k))
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h
    subst h
    simp

end Papers.arxiv_2503_04652

end
