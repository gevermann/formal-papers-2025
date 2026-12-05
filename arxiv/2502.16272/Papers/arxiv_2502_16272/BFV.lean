module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William J Buchanan, Jamie Gilchrist, Zakwan
   Jaroucheh, Dmitri Timosenko, Nanik Ramchandani, Hisham Ali, "Privacy-Aware White and Black
   List Searching for Fraud Analysis", arXiv:2502.16272, https://arxiv.org/abs/2502.16272.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# BGV/BFV Ring-LWE Encryption and OpenFHE CRT/NTT Batching

This module formalizes Section 2.4 (`main.tex:155-209`) and Section 4.3 (`main.tex:549-560`)
of `arXiv:2502.16272`:

- The cyclotomic quotient ring `R_q = (ZMod q)[X] / (X^n + 1)` and binary/ternary polynomial
  message encodings (`main.tex:156-168`).
- Secret-key BFV encryption `(c₀, c₁) = (Δ·m + a·s + e, -a)` (`main.tex:176-178`) and
  decryption correctness under explicit noise bounds, together with additive and subtractive
  homomorphism.
- A concrete counterexample (`bfv_literal_decrypt_counterexample`) to the compiled Eq. (5)
  parenthesization `(c₀ + c₁) · s` (`main.tex:183`), paired with the repaired `c₀ + c₁ · s`
  decryption theorem.
- The CRT/NTT SIMD splitting isomorphism `(ZMod t)[X] / (X^N + 1) ≃+* (Fin N → ZMod t)` for
  any prime `t ≡ 1 [MOD 2 * N]` (`main.tex:559`), instantiated on the paper's OpenFHE
  parameters `N = 16384` and `t = 35184372744193` (proved prime via Lucas's primality test
  under standard Lean axioms).
-/

public section

namespace Papers.arxiv_2502_16272

open Polynomial

/-! ### Cyclotomic Polynomial Quotient Ring `R_q = (ZMod q)[X] / (X^n + 1)` -/

/-- The modulus polynomial `X ^ n + 1` defining the RLWE ring `R_q = (ZMod q)[X] / (X^n + 1)`
(`main.tex:156`). -/
noncomputable def cyclotomicModPoly (R : Type*) [CommRing R] (n : ℕ) : Polynomial R :=
  Polynomial.X ^ n + 1

/-- The polynomial `X ^ n + 1` is monic whenever `0 < n`. -/
theorem cyclotomicModPoly_monic (R : Type*) [CommRing R] {n : ℕ} (hn : 0 < n) :
    (cyclotomicModPoly R n).Monic := by
  simpa [cyclotomicModPoly] using Polynomial.monic_X_pow_add_C (1 : R) hn.ne'

/-- The degree of `X ^ n + 1` over any nontrivial commutative ring is `n` whenever `0 < n`. -/
theorem cyclotomicModPoly_natDegree (R : Type*) [CommRing R] [Nontrivial R]
    {n : ℕ} (_hn : 0 < n) :
    (cyclotomicModPoly R n).natDegree = n := by
  simp [cyclotomicModPoly]

/-- The RLWE quotient ring `(ZMod q)[X] / (X^n + 1)` (`main.tex:156`). -/
abbrev CyclotomicRing (q n : ℕ) : Type :=
  AdjoinRoot (cyclotomicModPoly (ZMod q) n)

/-- Encode a length-`n` coefficient vector over `ZMod q` as a polynomial in `CyclotomicRing q n`
(`main.tex:165`). -/
noncomputable def encodePoly (q n : ℕ) (v : Fin n → ZMod q) : CyclotomicRing q n :=
  AdjoinRoot.mk (cyclotomicModPoly (ZMod q) n) (∑ i : Fin n, Polynomial.monomial i.val (v i))

/-- Encode an `n`-bit binary message as a polynomial in `CyclotomicRing q n`
(`main.tex:159, 165`). -/
noncomputable def encodeBinaryPoly (q n : ℕ) (bits : Fin n → Bool) : CyclotomicRing q n :=
  encodePoly q n (fun i ↦ if bits i then 1 else 0)

/-- Extract the `i`-th coefficient of the canonical degree-`< n` representative of an element
of `CyclotomicRing q n`. -/
noncomputable def coeffOf (q n : ℕ) (hn : 0 < n) (x : CyclotomicRing q n) (i : Fin n) : ZMod q :=
  (AdjoinRoot.modByMonicHom (cyclotomicModPoly_monic (ZMod q) hn) x).coeff i.val

/-- Coefficient extraction is additive. -/
theorem coeffOf_add (q n : ℕ) (hn : 0 < n) (x y : CyclotomicRing q n) (i : Fin n) :
    coeffOf q n hn (x + y) i = coeffOf q n hn x i + coeffOf q n hn y i := by
  simp only [coeffOf, map_add, Polynomial.coeff_add]

/-- Coefficient extraction preserves subtraction. -/
theorem coeffOf_sub (q n : ℕ) (hn : 0 < n) (x y : CyclotomicRing q n) (i : Fin n) :
    coeffOf q n hn (x - y) i = coeffOf q n hn x i - coeffOf q n hn y i := by
  simp only [coeffOf, map_sub, Polynomial.coeff_sub]

/-- Coefficient extraction commutes with scalar multiplication. -/
theorem coeffOf_smul (q n : ℕ) (hn : 0 < n) (c : ZMod q) (x : CyclotomicRing q n) (i : Fin n) :
    coeffOf q n hn (c • x) i = c * coeffOf q n hn x i := by
  simp only [coeffOf, map_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]

/-- Extracting coefficients from `encodePoly` recovers the original vector. -/
theorem coeffOf_encodePoly (q n : ℕ) (hq : 1 < q) (hn : 0 < n)
    (v : Fin n → ZMod q) (i : Fin n) :
    coeffOf q n hn (encodePoly q n v) i = v i := by
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
  have hmon : (cyclotomicModPoly (ZMod q) n).Monic := cyclotomicModPoly_monic (ZMod q) hn
  have hdeg : (cyclotomicModPoly (ZMod q) n).degree = (n : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero, cyclotomicModPoly_natDegree (ZMod q) hn]
  have hlt : (∑ j : Fin n, Polynomial.monomial j.val (v j)).degree <
      (cyclotomicModPoly (ZMod q) n).degree := by
    rw [hdeg]
    refine (Polynomial.degree_sum_le Finset.univ _).trans_lt ?_
    exact (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun j _ ↦
      (Polynomial.degree_monomial_le j.val (v j)).trans_lt (Nat.cast_lt.mpr j.isLt)
  rw [coeffOf, encodePoly, AdjoinRoot.modByMonicHom_mk,
    (Polynomial.modByMonic_eq_self_iff hmon).mpr hlt, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · simp [Polynomial.coeff_monomial]
  · intro j _ hji
    simp [Polynomial.coeff_monomial, Fin.val_inj.ne.mpr hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- `encodePoly` is injective for every `q > 1` and `n > 0`. -/
theorem encodePoly_injective (q n : ℕ) (hq : 1 < q) (hn : 0 < n) :
    Function.Injective (encodePoly q n) := by
  intro v w hvw
  funext i
  have h := congrArg (fun x ↦ coeffOf q n hn x i) hvw
  rwa [coeffOf_encodePoly q n hq hn, coeffOf_encodePoly q n hq hn] at h

/-! ### Secret-Key BFV Encryption, Decryption, and Eq. (5) Repair (`main.tex:170-185`) -/

/-- Parameters for the BFV homomorphic encryption scheme (`main.tex:170-175, 207-208`). -/
@[ext]
structure BFVParams where
  /-- Ring dimension `n` of `(ZMod q)[X] / (X^n + 1)`. -/
  n : ℕ
  /-- Plaintext modulus `t`. -/
  t : ℕ
  /-- Ciphertext modulus `q`. -/
  q : ℕ
  /-- Positivity of ring dimension. -/
  hn : 0 < n
  /-- Nontriviality of plaintext modulus. -/
  ht : 1 < t
  /-- Ciphertext modulus strictly exceeds plaintext modulus. -/
  hq : t < q

namespace BFVParams

/-- Positivity of the ciphertext modulus. -/
theorem hq_pos (P : BFVParams) : 0 < P.q :=
  lt_trans (lt_trans Nat.zero_lt_one P.ht) P.hq

/-- `1 < P.q`. -/
theorem one_lt_q (P : BFVParams) : 1 < P.q :=
  lt_trans P.ht P.hq

/-- Positivity of the plaintext modulus. -/
theorem ht_pos (P : BFVParams) : 0 < P.t :=
  lt_trans Nat.zero_lt_one P.ht

/-- Integer scaling factor `Δ = ⌊q / t⌋` (`main.tex:177`). -/
def delta (P : BFVParams) : ℕ :=
  P.q / P.t

/-- Embed a plaintext coefficient vector over `ZMod P.t` into `CyclotomicRing P.q P.n` via
canonical `ZMod.val` representatives in `[0, t)`. -/
noncomputable def encodePlaintext (P : BFVParams) (m : Fin P.n → ZMod P.t) :
    CyclotomicRing P.q P.n :=
  encodePoly P.q P.n (fun i ↦ ((m i).val : ZMod P.q))

/-- Embed an integer noise vector into `CyclotomicRing P.q P.n`. -/
noncomputable def encodeNoise (P : BFVParams) (e : Fin P.n → ℤ) :
    CyclotomicRing P.q P.n :=
  encodePoly P.q P.n (fun i ↦ (e i : ZMod P.q))

end BFVParams

/-- BFV secret-key encryption (`main.tex:177`, Eq. (4)):
`(c₀, c₁) = (Δ·m + a·s + e, -a)` in `R_q × R_q`. -/
noncomputable def bfvEncrypt (P : BFVParams) (s a : CyclotomicRing P.q P.n)
    (e : Fin P.n → ℤ) (m : Fin P.n → ZMod P.t) :
    CyclotomicRing P.q P.n × CyclotomicRing P.q P.n :=
  ((P.delta : ZMod P.q) • P.encodePlaintext m + a * s + P.encodeNoise e, -a)

/-- Scale a `ZMod q` residue by `t / q`, round to the nearest integer, and reduce modulo `t`
(`main.tex:183`). -/
def bfvScaleRound (t q : ℕ) (x : ZMod q) : ZMod t :=
  (round (((t : ℚ) / (q : ℚ)) * (x.val : ℚ)) : ZMod t)

/-- Repaired BFV decryption using `c₀ + c₁ · s` (`main.tex:183` with corrected
parenthesization). -/
noncomputable def bfvDecrypt (P : BFVParams) (s : CyclotomicRing P.q P.n)
    (c : CyclotomicRing P.q P.n × CyclotomicRing P.q P.n) : Fin P.n → ZMod P.t :=
  fun i ↦ bfvScaleRound P.t P.q (coeffOf P.q P.n P.hn (c.1 + c.2 * s) i)

/-- Literal BFV decryption formula from compiled Eq. (5) (`main.tex:183`), using
`(c₀ + c₁) · s`. -/
noncomputable def bfvLiteralDecrypt (P : BFVParams) (s : CyclotomicRing P.q P.n)
    (c : CyclotomicRing P.q P.n × CyclotomicRing P.q P.n) : Fin P.n → ZMod P.t :=
  fun i ↦ bfvScaleRound P.t P.q (coeffOf P.q P.n P.hn ((c.1 + c.2) * s) i)

/-- Homomorphic addition of two BFV ciphertexts. -/
noncomputable def bfvAdd {P : BFVParams} (c₁ c₂ : CyclotomicRing P.q P.n × CyclotomicRing P.q P.n) :
    CyclotomicRing P.q P.n × CyclotomicRing P.q P.n :=
  (c₁.1 + c₂.1, c₁.2 + c₂.2)

/-- Homomorphic subtraction of two BFV ciphertexts (`main.tex:500, 512`). -/
noncomputable def bfvSub {P : BFVParams} (c₁ c₂ : CyclotomicRing P.q P.n × CyclotomicRing P.q P.n) :
    CyclotomicRing P.q P.n × CyclotomicRing P.q P.n :=
  (c₁.1 - c₂.1, c₁.2 - c₂.2)

private lemma round_eq_zero_of_abs_lt_half {x : ℚ} (hx : |x| < 1 / 2) : round x = 0 := by
  have h1 : -1 < 2 * x := by
    have := (abs_lt.mp hx).1
    linarith
  have h2 : 2 * x < 1 := by
    have := (abs_lt.mp hx).2
    linarith
  have hfloor : ⌊2 * x⌋ = 0 ∨ ⌊2 * x⌋ = -1 := by
    have hge : (-1 : ℤ) ≤ ⌊2 * x⌋ := Int.le_floor.mpr (by exact_mod_cast h1.le)
    have hlt : ⌊2 * x⌋ < (1 : ℤ) := Int.floor_lt.mpr (by exact_mod_cast h2)
    omega
  rw [round_eq_div]
  rcases hfloor with h0 | hm1
  · rw [h0]; decide
  · rw [hm1]; decide

private lemma bfvScaleRound_exact {t q : ℕ} (_ht : 0 < t) (hq : 0 < q)
    (m err : ℤ) (herr : 2 * |((t : ℤ) * err - ((q % t : ℕ) : ℤ) * m)| < (q : ℤ)) :
    bfvScaleRound t q ((((q / t : ℕ) : ℤ) * m + err : ℤ) : ZMod q) = (m : ZMod t) := by
  have : NeZero q := ⟨hq.ne'⟩
  set d : ℕ := q / t
  set r : ℕ := q % t
  set z : ℤ := (d : ℤ) * m + err
  have hval : ((z : ZMod q).val : ℤ) = z % (q : ℤ) := ZMod.val_intCast z
  set k : ℤ := z / (q : ℤ)
  have hz_eq : ((z : ZMod q).val : ℤ) = z - k * (q : ℤ) := by
    rw [hval]
    have hdiv := Int.emod_add_mul_ediv z (q : ℤ)
    linarith [mul_comm (q : ℤ) k]
  have hq_div_nat : t * d + r = q := Nat.div_add_mod q t
  have hq_div_rat : (t : ℚ) * (d : ℚ) + (r : ℚ) = (q : ℚ) := by exact_mod_cast hq_div_nat
  have hq_pos_rat : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq
  have hq_ne_rat : (q : ℚ) ≠ 0 := hq_pos_rat.ne'
  have hval_rat : (((z : ZMod q).val : ℕ) : ℚ) = (z : ℚ) - (k : ℚ) * (q : ℚ) := by
    exact_mod_cast hz_eq
  have hz_rat : (z : ℚ) = (d : ℚ) * (m : ℚ) + (err : ℚ) := by
    change (((d : ℤ) * m + err : ℤ) : ℚ) = _
    push_cast
    rfl
  have hdecomp :
      ((t : ℚ) / (q : ℚ)) * (((z : ZMod q).val : ℕ) : ℚ) =
        (((m - k * (t : ℤ)) : ℤ) : ℚ) +
          (((t : ℤ) * err - (r : ℤ) * m : ℤ) : ℚ) / (q : ℚ) := by
    rw [hval_rat, hz_rat]
    push_cast
    field_simp [hq_ne_rat]
    rw [← hq_div_rat]
    ring
  have habs :
      |(((t : ℤ) * err - (r : ℤ) * m : ℤ) : ℚ) / (q : ℚ)| < 1 / 2 := by
    rw [abs_div, abs_of_pos hq_pos_rat, div_lt_div_iff₀ hq_pos_rat (by norm_num : (0 : ℚ) < 2)]
    have herr_rat :
        (2 : ℚ) * |(((t : ℤ) * err - (r : ℤ) * m : ℤ) : ℚ)| < (q : ℚ) := by
      exact_mod_cast herr
    linarith
  rw [bfvScaleRound, hdecomp, round_intCast_add, round_eq_zero_of_abs_lt_half habs, add_zero]
  push_cast
  simp

/-- Concrete counterexample to the literal parenthesization `(c₀ + c₁) · s` in Eq. (5)
(`main.tex:183`): with `n = 1`, `t = 3`, `q = 9` (exact scaling `t ∣ q`), secret key `s = 2`,
random mask `a = 0`, zero noise `e = 0`, and plaintext `m = 1`, the literal formula outputs
`2 ≠ 1` in `ZMod 3`. -/
theorem bfv_literal_decrypt_counterexample :
    ∃ (P : BFVParams) (s a : CyclotomicRing P.q P.n) (m : Fin P.n → ZMod P.t),
      P.t ∣ P.q ∧
      bfvLiteralDecrypt P s (bfvEncrypt P s a (fun _ ↦ 0) m) ≠ m := by
  let P : BFVParams := ⟨1, 3, 9, by decide, by decide, by decide⟩
  let s : CyclotomicRing P.q P.n := encodePoly P.q P.n (fun _ ↦ (2 : ZMod 9))
  let a : CyclotomicRing P.q P.n := 0
  let m : Fin P.n → ZMod P.t := fun _ ↦ (1 : ZMod 3)
  refine ⟨P, s, a, m, by decide, ?_⟩
  intro hEq
  have h0 := congrFun hEq ⟨0, by decide⟩
  have : NeZero P.q := ⟨P.hq_pos.ne'⟩
  have henc_const (c : ZMod 9) :
      encodePoly 9 1 (fun _ : Fin 1 ↦ c) = AdjoinRoot.of (cyclotomicModPoly (ZMod 9) 1) c := by
    simp only [encodePoly, Fin.sum_univ_one, Fin.val_zero, Polynomial.monomial_zero_left,
      AdjoinRoot.mk_C]
  have hs_val : s = AdjoinRoot.of (cyclotomicModPoly (ZMod 9) 1) (2 : ZMod 9) := henc_const 2
  have hm_val :
      P.encodePlaintext m = AdjoinRoot.of (cyclotomicModPoly (ZMod 9) 1) (1 : ZMod 9) := by
    change encodePoly 9 1 (fun _ : Fin 1 ↦ (((1 : ZMod 3).val : ℕ) : ZMod 9)) = _
    have hv : (((1 : ZMod 3).val : ℕ) : ZMod 9) = 1 := by decide
    simp only [hv, henc_const]
  have he_val : P.encodeNoise (fun _ ↦ 0) = 0 := by
    simp only [BFVParams.encodeNoise, encodePoly, Int.cast_zero, Finset.sum_const_zero, map_zero]
  have hcore : ((bfvEncrypt P s a (fun _ ↦ 0) m).1 + (bfvEncrypt P s a (fun _ ↦ 0) m).2) * s =
      encodePoly 9 1 (fun _ : Fin 1 ↦ (6 : ZMod 9)) := by
    simp only [bfvEncrypt, a, zero_mul, add_zero, neg_zero, he_val, hm_val, hs_val,
      BFVParams.delta, P]
    rw [Algebra.smul_def, AdjoinRoot.algebraMap_eq, ← map_mul, ← map_mul, henc_const]
    congr 1
  rw [bfvLiteralDecrypt] at h0
  change bfvScaleRound 3 9
      (coeffOf 9 1 P.hn (((bfvEncrypt P s a (fun _ ↦ 0) m).1 +
        (bfvEncrypt P s a (fun _ ↦ 0) m).2) * s) ⟨0, by decide⟩) = (1 : ZMod 3) at h0
  rw [hcore, coeffOf_encodePoly 9 1 (by decide) P.hn] at h0
  have hround : bfvScaleRound 3 9 (6 : ZMod 9) = (2 : ZMod 3) := by
    simp only [bfvScaleRound]
    have hval : ((6 : ZMod 9).val : ℚ) = 6 := by decide
    rw [hval]
    have hmul : (((3 : ℕ) : ℚ) / ((9 : ℕ) : ℚ)) * 6 = ((2 : ℤ) : ℚ) := by norm_num
    rw [hmul, round_intCast]
    rfl
  have hneq : (2 : ZMod 3) ≠ (1 : ZMod 3) := by decide
  exact hneq (hround.symm.trans h0)

/-- General BFV decryption correctness (`main.tex:177, 183` repaired): whenever the combined
noise and remainder error satisfies `2 * |t * e_i - (q % t) * m_i| < q` on every coefficient,
repaired BFV decryption recovers `m` identically. -/
theorem bfvDecrypt_bfvEncrypt (P : BFVParams) (s a : CyclotomicRing P.q P.n)
    (e : Fin P.n → ℤ) (m : Fin P.n → ZMod P.t)
    (herr : ∀ i, 2 * |((P.t : ℤ) * e i - ((P.q % P.t : ℕ) : ℤ) * ((m i).val : ℤ))| < (P.q : ℤ)) :
    bfvDecrypt P s (bfvEncrypt P s a e m) = m := by
  have : NeZero P.q := ⟨P.hq_pos.ne'⟩
  have : NeZero P.t := ⟨P.ht_pos.ne'⟩
  funext i
  have hcancel :
      (bfvEncrypt P s a e m).1 + (bfvEncrypt P s a e m).2 * s =
        (P.delta : ZMod P.q) • P.encodePlaintext m + P.encodeNoise e := by
    simp only [bfvEncrypt]
    ring
  rw [bfvDecrypt, hcancel, coeffOf_add, coeffOf_smul, BFVParams.encodePlaintext,
    BFVParams.encodeNoise, coeffOf_encodePoly P.q P.n P.one_lt_q P.hn,
    coeffOf_encodePoly P.q P.n P.one_lt_q P.hn]
  have hcast :
      (P.delta : ZMod P.q) * ((m i).val : ZMod P.q) + (e i : ZMod P.q) =
        ((((P.q / P.t : ℕ) : ℤ) * ((m i).val : ℤ) + e i : ℤ) : ZMod P.q) := by
    simp only [BFVParams.delta, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  rw [hcast, bfvScaleRound_exact P.ht_pos P.hq_pos ((m i).val : ℤ) (e i) (herr i)]
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Exact-scaling BFV decryption correctness (`P.t ∣ P.q`): whenever every noise coefficient
satisfies `2 * t * |e_i| < q` (i.e. `|e_i| < q / (2 * t)`), decryption recovers `m`. -/
theorem bfvDecrypt_bfvEncrypt_of_dvd (P : BFVParams) (hdvd : P.t ∣ P.q)
    (s a : CyclotomicRing P.q P.n) (e : Fin P.n → ℤ) (m : Fin P.n → ZMod P.t)
    (herr : ∀ i, 2 * (P.t : ℤ) * |e i| < (P.q : ℤ)) :
    bfvDecrypt P s (bfvEncrypt P s a e m) = m := by
  apply bfvDecrypt_bfvEncrypt P s a e m
  intro i
  rw [Nat.mod_eq_zero_of_dvd hdvd]
  simpa only [Nat.cast_zero, zero_mul, sub_zero, abs_mul, abs_of_pos (by exact_mod_cast P.ht_pos :
    (0 : ℤ) < P.t), ← mul_assoc] using herr i

/-- Additive homomorphic correctness of BFV under exact scaling (`P.t ∣ P.q`): adding two
ciphertexts yields a ciphertext decrypting to `m₁ + m₂` whenever `2 * t * |e₁_i + e₂_i| < q`. -/
theorem bfvDecrypt_add_of_dvd (P : BFVParams) (hdvd : P.t ∣ P.q)
    (s a₁ a₂ : CyclotomicRing P.q P.n) (e₁ e₂ : Fin P.n → ℤ)
    (m₁ m₂ : Fin P.n → ZMod P.t)
    (herr : ∀ i, 2 * (P.t : ℤ) * |e₁ i + e₂ i| < (P.q : ℤ)) :
    bfvDecrypt P s (bfvAdd (bfvEncrypt P s a₁ e₁ m₁) (bfvEncrypt P s a₂ e₂ m₂)) = m₁ + m₂ := by
  have : NeZero P.q := ⟨P.hq_pos.ne'⟩
  have : NeZero P.t := ⟨P.ht_pos.ne'⟩
  funext i
  have hcancel :
      (bfvAdd (bfvEncrypt P s a₁ e₁ m₁) (bfvEncrypt P s a₂ e₂ m₂)).1 +
        (bfvAdd (bfvEncrypt P s a₁ e₁ m₁) (bfvEncrypt P s a₂ e₂ m₂)).2 * s =
      (P.delta : ZMod P.q) • (P.encodePlaintext m₁ + P.encodePlaintext m₂) +
        (P.encodeNoise e₁ + P.encodeNoise e₂) := by
    simp only [bfvAdd, bfvEncrypt, smul_add]
    ring
  rw [bfvDecrypt, hcancel, coeffOf_add, coeffOf_smul, coeffOf_add, coeffOf_add]
  simp only [BFVParams.encodePlaintext, BFVParams.encodeNoise,
    coeffOf_encodePoly P.q P.n P.one_lt_q P.hn]
  have hcast :
      (P.delta : ZMod P.q) * (((m₁ i).val : ZMod P.q) + ((m₂ i).val : ZMod P.q)) +
        ((e₁ i : ZMod P.q) + (e₂ i : ZMod P.q)) =
      ((((P.q / P.t : ℕ) : ℤ) * (((m₁ i).val : ℤ) + ((m₂ i).val : ℤ)) +
        (e₁ i + e₂ i) : ℤ) : ZMod P.q) := by
    simp only [BFVParams.delta, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  have herr' : 2 * |((P.t : ℤ) * (e₁ i + e₂ i) -
      ((P.q % P.t : ℕ) : ℤ) * (((m₁ i).val : ℤ) + ((m₂ i).val : ℤ)))| < (P.q : ℤ) := by
    rw [Nat.mod_eq_zero_of_dvd hdvd]
    simpa only [Nat.cast_zero, zero_mul, sub_zero, abs_mul, abs_of_pos (by exact_mod_cast P.ht_pos :
      (0 : ℤ) < P.t), ← mul_assoc] using herr i
  rw [hcast, bfvScaleRound_exact P.ht_pos P.hq_pos (((m₁ i).val : ℤ) + ((m₂ i).val : ℤ))
    (e₁ i + e₂ i) herr']
  simp only [Pi.add_apply, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Subtractive homomorphic correctness of BFV under exact scaling (`P.t ∣ P.q`,
`main.tex:500, 512`): subtracting two ciphertexts yields a ciphertext decrypting to `m₁ - m₂`
whenever `2 * t * |e₁_i - e₂_i| < q`. -/
theorem bfvDecrypt_sub_of_dvd (P : BFVParams) (hdvd : P.t ∣ P.q)
    (s a₁ a₂ : CyclotomicRing P.q P.n) (e₁ e₂ : Fin P.n → ℤ)
    (m₁ m₂ : Fin P.n → ZMod P.t)
    (herr : ∀ i, 2 * (P.t : ℤ) * |e₁ i - e₂ i| < (P.q : ℤ)) :
    bfvDecrypt P s (bfvSub (bfvEncrypt P s a₁ e₁ m₁) (bfvEncrypt P s a₂ e₂ m₂)) = m₁ - m₂ := by
  have : NeZero P.q := ⟨P.hq_pos.ne'⟩
  have : NeZero P.t := ⟨P.ht_pos.ne'⟩
  funext i
  have hcancel :
      (bfvSub (bfvEncrypt P s a₁ e₁ m₁) (bfvEncrypt P s a₂ e₂ m₂)).1 +
        (bfvSub (bfvEncrypt P s a₁ e₁ m₁) (bfvEncrypt P s a₂ e₂ m₂)).2 * s =
      (P.delta : ZMod P.q) • (P.encodePlaintext m₁ - P.encodePlaintext m₂) +
        (P.encodeNoise e₁ - P.encodeNoise e₂) := by
    simp only [bfvSub, bfvEncrypt, smul_sub]
    ring
  rw [bfvDecrypt, hcancel, coeffOf_add, coeffOf_smul, coeffOf_sub, coeffOf_sub]
  simp only [BFVParams.encodePlaintext, BFVParams.encodeNoise,
    coeffOf_encodePoly P.q P.n P.one_lt_q P.hn]
  have hcast :
      (P.delta : ZMod P.q) * (((m₁ i).val : ZMod P.q) - ((m₂ i).val : ZMod P.q)) +
        ((e₁ i : ZMod P.q) - (e₂ i : ZMod P.q)) =
      ((((P.q / P.t : ℕ) : ℤ) * (((m₁ i).val : ℤ) - ((m₂ i).val : ℤ)) +
        (e₁ i - e₂ i) : ℤ) : ZMod P.q) := by
    simp only [BFVParams.delta, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  have herr' : 2 * |((P.t : ℤ) * (e₁ i - e₂ i) -
      ((P.q % P.t : ℕ) : ℤ) * (((m₁ i).val : ℤ) - ((m₂ i).val : ℤ)))| < (P.q : ℤ) := by
    rw [Nat.mod_eq_zero_of_dvd hdvd]
    simpa only [Nat.cast_zero, zero_mul, sub_zero, abs_mul, abs_of_pos (by exact_mod_cast P.ht_pos :
      (0 : ℤ) < P.t), ← mul_assoc] using herr i
  rw [hcast, bfvScaleRound_exact P.ht_pos P.hq_pos (((m₁ i).val : ℤ) - ((m₂ i).val : ℤ))
    (e₁ i - e₂ i) herr']
  simp only [Pi.sub_apply, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]

/-! ### OpenFHE CRT/NTT SIMD Splitting Theorem (`main.tex:549-560`) -/

/-- If `t` is prime and `2 * N ∣ t - 1` (equivalently `t ≡ 1 [MOD 2 * N]`), then `ZMod t`
contains a primitive `2 * N`-th root of unity (`main.tex:559`). -/
theorem exists_primitiveRoot_two_mul_of_prime {N t : ℕ} (ht : t.Prime)
    (hdvd : 2 * N ∣ t - 1) :
    ∃ ζ : ZMod t, IsPrimitiveRoot ζ (2 * N) := by
  have : Fact t.Prime := ⟨ht⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod t)ˣ)
  have hord_g : orderOf g = t - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  obtain ⟨k, hk⟩ := hdvd
  have hk_pos : 0 < k := by
    by_contra h
    have hk0 : k = 0 := by omega
    rw [hk0, mul_zero] at hk
    have := ht.one_lt
    omega
  refine ⟨((g ^ k : (ZMod t)ˣ) : ZMod t), ?_⟩
  rw [IsPrimitiveRoot.iff_orderOf]
  have hord_coe : orderOf ((g ^ k : (ZMod t)ˣ) : ZMod t) = orderOf (g ^ k) :=
    orderOf_injective (Units.coeHom (ZMod t)) Units.val_injective (g ^ k)
  rw [hord_coe, orderOf_pow, hord_g, hk]
  have hgcd : Nat.gcd (2 * N * k) k = k := Nat.gcd_eq_right (dvd_mul_left k (2 * N))
  rw [hgcd, Nat.mul_div_cancel _ hk_pos]

private lemma eval₂_pi_const_apply {N t : ℕ} (r : Fin N → ZMod t)
    (p : Polynomial (ZMod t)) (j : Fin N) :
    Polynomial.eval₂ (RingHom.pi fun _ : Fin N ↦ RingHom.id (ZMod t)) r p j =
      Polynomial.eval (r j) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval₂_add, Polynomial.eval_add, Pi.add_apply, hp, hq]
  | monomial n a =>
    simp only [Polynomial.eval₂_monomial, Polynomial.eval_monomial, Pi.mul_apply, Pi.pow_apply,
      RingHom.pi_apply, RingHom.id_apply]

/-- The evaluation map sending `f ∈ (ZMod t)[X] / (X^N + 1)` to its values at the `N` odd powers
`ζ, ζ^3, ..., ζ^(2N-1)` of a primitive `2N`-th root of unity `ζ ∈ ZMod t`. -/
noncomputable def nttEvalHom {N t : ℕ} [Fact t.Prime] (hN : 0 < N) {ζ : ZMod t}
    (hζ : IsPrimitiveRoot ζ (2 * N)) :
    CyclotomicRing t N →+* (Fin N → ZMod t) :=
  AdjoinRoot.lift (RingHom.pi fun _ : Fin N ↦ RingHom.id (ZMod t))
    (fun j : Fin N ↦ ζ ^ (2 * j.val + 1)) <| by
      funext j
      rw [eval₂_pi_const_apply]
      simp only [cyclotomicModPoly, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, Pi.zero_apply]
      have hpow_neg : ζ ^ N = -1 := by
        have hsq : (ζ ^ N) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, hζ.pow_eq_one]
        have hne : ζ ^ N ≠ 1 := by
          intro h1
          have hdvd := hζ.dvd_of_pow_eq_one N h1
          have hle := Nat.le_of_dvd hN hdvd
          omega
        rcases sq_eq_one_iff.mp hsq with h1 | hm1
        · exact absurd h1 hne
        · exact hm1
      have hodd : (ζ ^ (2 * j.val + 1)) ^ N = -1 := by
        calc (ζ ^ (2 * j.val + 1)) ^ N
            = ζ ^ (2 * N * j.val + N) := by rw [← pow_mul]; congr 1; ring
          _ = (ζ ^ (2 * N)) ^ j.val * ζ ^ N := by rw [pow_add, pow_mul]
          _ = 1 ^ j.val * (-1) := by rw [hζ.pow_eq_one, hpow_neg]
          _ = -1 := by simp
      rw [hodd, neg_add_cancel]

/-- **CRT / Inverse-NTT Splitting Isomorphism (`main.tex:559`)**: Given a primitive `2N`-th root
of unity `ζ` in the prime field `ZMod t`, evaluation at `ζ ^ (2j + 1)` (`0 ≤ j < N`) is a ring
isomorphism `(ZMod t)[X] / (X^N + 1) ≃+* (Fin N → ZMod t)`, realizing component-wise SIMD
addition, subtraction, and multiplication over `N` plaintext slots. -/
noncomputable def nttRingEquiv {N t : ℕ} [Fact t.Prime] (hN : 0 < N) {ζ : ZMod t}
    (hζ : IsPrimitiveRoot ζ (2 * N)) :
    CyclotomicRing t N ≃+* (Fin N → ZMod t) := by
  have hmon : (cyclotomicModPoly (ZMod t) N).Monic := cyclotomicModPoly_monic (ZMod t) hN
  have hinj : Function.Injective (nttEvalHom hN hζ) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    set p : Polynomial (ZMod t) := AdjoinRoot.modByMonicHom hmon x
    have hpx : AdjoinRoot.mk (cyclotomicModPoly (ZMod t) N) p = x :=
      AdjoinRoot.mk_leftInverse hmon x
    have hp_deg : p.degree < (N : WithBot ℕ) := by
      have hdeg_mod : (cyclotomicModPoly (ZMod t) N).degree = (N : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree hmon.ne_zero, cyclotomicModPoly_natDegree (ZMod t) hN]
      have hp_eq : p %ₘ cyclotomicModPoly (ZMod t) N = p := by
        have := AdjoinRoot.modByMonicHom_mk hmon p
        rw [hpx] at this
        exact this.symm
      rw [← hdeg_mod, ← hp_eq]
      exact Polynomial.degree_modByMonic_lt p hmon
    have hp_zero : p = 0 := by
      by_contra hp0
      have hnat_lt : p.natDegree < N := by
        rw [Polynomial.degree_eq_natDegree hp0] at hp_deg
        exact_mod_cast hp_deg
      let rootsFinset : Finset (ZMod t) :=
        Finset.univ.image (fun j : Fin N ↦ ζ ^ (2 * j.val + 1))
      have hcard_eq : rootsFinset.card = N := by
        rw [Finset.card_image_of_injective]
        · exact Finset.card_fin N
        · intro i j hij
          have hi : 2 * i.val + 1 ∈ (Finset.range (2 * N) : Set ℕ) := by
            simp only [Finset.coe_range, Set.mem_Iio]; omega
          have hj : 2 * j.val + 1 ∈ (Finset.range (2 * N) : Set ℕ) := by
            simp only [Finset.coe_range, Set.mem_Iio]; omega
          have heq := hζ.injOn_pow hi hj hij
          exact Fin.ext (by omega)
      have hsub : rootsFinset ⊆ p.roots.toFinset := by
        intro r hr
        rw [Finset.mem_image] at hr
        obtain ⟨j, _, rfl⟩ := hr
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot.def]
        have hj := congrFun hx j
        rw [← hpx, nttEvalHom, AdjoinRoot.lift_mk, eval₂_pi_const_apply] at hj
        exact hj
      have hle : rootsFinset.card ≤ p.natDegree := by
        calc rootsFinset.card
            ≤ p.roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ p.roots.card := Multiset.toFinset_card_le p.roots
          _ ≤ p.natDegree := Polynomial.card_roots' p
      omega
    rw [← hpx, hp_zero, map_zero]
  have hsurj : Function.Surjective (nttEvalHom hN hζ) := by
    let pb := AdjoinRoot.powerBasis' hmon
    have hdim : pb.dim = N := by
      rw [AdjoinRoot.powerBasis'_dim]
      exact cyclotomicModPoly_natDegree (ZMod t) hN
    let e : (Fin N → ZMod t) ≃ CyclotomicRing t N :=
      (Equiv.arrowCongr (finCongr hdim.symm) (Equiv.refl (ZMod t))).trans
        pb.basis.equivFun.toEquiv.symm
    have hcomp_inj : Function.Injective ((nttEvalHom hN hζ) ∘ e) := hinj.comp e.injective
    have hcomp_bij : Function.Bijective ((nttEvalHom hN hζ) ∘ e) :=
      (Finite.injective_iff_bijective).mp hcomp_inj
    intro y
    obtain ⟨v, hv⟩ := hcomp_bij.2 y
    exact ⟨e v, hv⟩
  exact RingEquiv.ofBijective (nttEvalHom hN hζ) ⟨hinj, hsurj⟩

/-- Existence of a CRT/NTT SIMD isomorphism `(ZMod t)[X] / (X^N + 1) ≃+* (Fin N → ZMod t)`
whenever `t` is prime and `t ≡ 1 [MOD 2 * N]` (`main.tex:559`). -/
theorem exists_nttRingEquiv_of_ntt_prime {N t : ℕ} (hN : 0 < N) (ht : t.Prime)
    (hntt : t ≡ 1 [MOD 2 * N]) :
    Nonempty (CyclotomicRing t N ≃+* (Fin N → ZMod t)) := by
  have : Fact t.Prime := ⟨ht⟩
  have hdvd : 2 * N ∣ t - 1 :=
    (Nat.modEq_iff_dvd' ht.one_lt.le).mp hntt.symm
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_two_mul_of_prime ht hdvd
  exact ⟨nttRingEquiv hN hζ⟩

/-! ### Verification of Concrete OpenFHE Parameters (`main.tex:208, 554, 559`) -/

/-- Ring dimension `RDim = 16384 = 2^14` specified for OpenFHE BFV (`main.tex:554`). -/
def openFHERingDim : ℕ := 16384

/-- Plaintext modulus `PtMod = 35184372744193` specified for 32-bit IPv4 matching in OpenFHE
(`main.tex:559`). -/
def openFHEPtMod : ℕ := 35184372744193

/-- Small modular exponentiation for 4-bit remainders (`d < 16`). -/
private def smallPowMod (m a : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | d + 1 => smallPowMod m a d * a % m

private lemma smallPowMod_spec (m a : ℕ) : ∀ d, smallPowMod m a d = a ^ d % m
  | 0 => by simp [smallPowMod]
  | d + 1 => by
    simp only [smallPowMod, smallPowMod_spec m a d, pow_succ, Nat.mod_mul_mod]

/-- Base-16 fuel-bounded modular exponentiation on `ℕ` (depth `≤ 12` for 48-bit exponents). -/
private def fastPowMod16 : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, m, _, _ => 1 % m
  | fuel + 1, m, a, e =>
    if e = 0 then 1 % m
    else
      let h := fastPowMod16 fuel m a (e / 16)
      let h2 := h * h % m
      let h4 := h2 * h2 % m
      let h8 := h4 * h4 % m
      let h16 := h8 * h8 % m
      h16 * smallPowMod m a (e % 16) % m

private lemma pow_sixteen_mod (m x : ℕ) :
    let x2 := x * x % m
    let x4 := x2 * x2 % m
    let x8 := x4 * x4 % m
    x8 * x8 % m = x ^ 16 % m := by
  dsimp only
  have h2 : x * x % m = x ^ 2 % m := by rw [pow_two]
  have h4 : x ^ 2 % m * (x ^ 2 % m) % m = x ^ 4 % m := by
    rw [Nat.mul_mod_mod, Nat.mod_mul_mod, ← pow_add]
  have h8 : x ^ 4 % m * (x ^ 4 % m) % m = x ^ 8 % m := by
    rw [Nat.mul_mod_mod, Nat.mod_mul_mod, ← pow_add]
  have h16 : x ^ 8 % m * (x ^ 8 % m) % m = x ^ 16 % m := by
    rw [Nat.mul_mod_mod, Nat.mod_mul_mod, ← pow_add]
  rw [h2, h4, h8, h16]

private lemma fastPowMod16_spec :
    ∀ (fuel m a e : ℕ), e < 16 ^ fuel → fastPowMod16 fuel m a e = a ^ e % m
  | 0, m, a, e, he => by
    have he0 : e = 0 := by omega
    subst he0
    simp [fastPowMod16]
  | fuel + 1, m, a, e, he => by
    simp only [fastPowMod16]
    split_ifs with he0
    · subst he0; simp
    · have hlt : e / 16 < 16 ^ fuel := by
        rw [pow_succ'] at he
        omega
      rw [fastPowMod16_spec fuel m a (e / 16) hlt, smallPowMod_spec]
      have h16 := pow_sixteen_mod m (a ^ (e / 16) % m)
      dsimp only at h16
      rw [h16]
      have hmod16 : (a ^ (e / 16) % m) ^ 16 % m = (a ^ (e / 16)) ^ 16 % m :=
        (Nat.pow_mod _ 16 m).symm
      rw [hmod16, Nat.mul_mod_mod, Nat.mod_mul_mod, ← pow_mul, ← pow_add]
      have hdiv : e / 16 * 16 + e % 16 = e := by omega
      rw [hdiv]

private lemma zmod_pow_eq_one_of_fastPowMod {fuel p a e : ℕ} (hp : 1 < p)
    (he : e < 16 ^ fuel) (h : fastPowMod16 fuel p a e = 1) : (a : ZMod p) ^ e = 1 := by
  have hmod : a ^ e % p = 1 := by rw [← fastPowMod16_spec fuel p a e he, h]
  have : NeZero p := ⟨by omega⟩
  rw [← Nat.cast_pow, ← ZMod.natCast_mod, hmod, Nat.cast_one]

private lemma zmod_pow_ne_one_of_fastPowMod {fuel p a e : ℕ} (hp : 1 < p)
    (he : e < 16 ^ fuel) (h : fastPowMod16 fuel p a e ≠ 1) : (a : ZMod p) ^ e ≠ 1 := by
  intro heq
  have : NeZero p := ⟨by omega⟩
  have hval_one : (1 : ZMod p).val = 1 := ZMod.val_one_eq_one_mod p ▸ Nat.mod_eq_of_lt hp
  have hmod : a ^ e % p = 1 := by
    have := congrArg ZMod.val heq
    simpa only [← Nat.cast_pow, ZMod.val_natCast, hval_one] using this
  exact h (by rw [fastPowMod16_spec fuel p a e he, hmod])

private lemma prime_743 : Nat.Prime 743 := by norm_num

private lemma prime_277883 : Nat.Prime 277883 := by
  apply lucas_primality 277883 (2 : ZMod 277883)
  · exact zmod_pow_eq_one_of_fastPowMod (fuel := 6) (by decide) (by norm_num) (by decide)
  · intro q hq hdvd
    have hfac : (277883 - 1 : ℕ) = 2 * 11 * 17 * 743 := by norm_num
    rw [hfac] at hdvd
    have hmem : q = 2 ∨ q = 11 ∨ q = 17 ∨ q = 743 := by
      rcases hq.dvd_mul.mp hdvd with h1 | h743
      · rcases hq.dvd_mul.mp h1 with h2 | h17
        · rcases hq.dvd_mul.mp h2 with h2' | h11
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2')
          · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h11))
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h17)))
      · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq prime_743).mp h743)))
    rcases hmem with rfl | rfl | rfl | rfl
    · exact zmod_pow_ne_one_of_fastPowMod (fuel := 6) (by decide) (by norm_num) (by decide)
    · exact zmod_pow_ne_one_of_fastPowMod (fuel := 6) (by decide) (by norm_num) (by decide)
    · exact zmod_pow_ne_one_of_fastPowMod (fuel := 6) (by decide) (by norm_num) (by decide)
    · exact zmod_pow_ne_one_of_fastPowMod (fuel := 6) (by decide) (by norm_num) (by decide)

private lemma prime_555767 : Nat.Prime 555767 := by
  apply lucas_primality 555767 (5 : ZMod 555767)
  · exact zmod_pow_eq_one_of_fastPowMod (fuel := 6) (by decide) (by norm_num) (by decide)
  · intro q hq hdvd
    have hfac : (555767 - 1 : ℕ) = 2 * 277883 := by norm_num
    rw [hfac] at hdvd
    rcases hq.dvd_mul.mp hdvd with h2 | hbig
    · obtain rfl : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2
      exact zmod_pow_ne_one_of_fastPowMod (fuel := 6) (by decide) (by norm_num) (by decide)
    · obtain rfl : q = 277883 := (Nat.prime_dvd_prime_iff_eq hq prime_277883).mp hbig
      exact zmod_pow_ne_one_of_fastPowMod (fuel := 6) (by decide) (by norm_num) (by decide)

/-- The OpenFHE plaintext modulus `PtMod = 35184372744193` (`main.tex:559`) is prime, certified
via Lucas's primality test (`t - 1 = 2^17 · 3 · 7 · 23 · 555767` with primitive root `5`). -/
theorem openFHE_ptMod_prime : Nat.Prime openFHEPtMod := by
  unfold openFHEPtMod
  apply lucas_primality 35184372744193 (5 : ZMod 35184372744193)
  · exact zmod_pow_eq_one_of_fastPowMod (fuel := 12) (by decide) (by norm_num) (by decide)
  · intro q hq hdvd
    have hfac : (35184372744193 - 1 : ℕ) = 2 ^ 17 * 3 * 7 * 23 * 555767 := by norm_num
    rw [hfac] at hdvd
    have hmem : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 23 ∨ q = 555767 := by
      rcases hq.dvd_mul.mp hdvd with h1 | hbig
      · rcases hq.dvd_mul.mp h1 with h2 | h23
        · rcases hq.dvd_mul.mp h2 with h3 | h7
          · rcases hq.dvd_mul.mp h3 with h2p | h3'
            · exact Or.inl
                ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h2p))
            · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3'))
          · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h7)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl
            ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h23))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          ((Nat.prime_dvd_prime_iff_eq hq prime_555767).mp hbig))))
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact zmod_pow_ne_one_of_fastPowMod (fuel := 12) (by decide) (by norm_num) (by decide)
    · exact zmod_pow_ne_one_of_fastPowMod (fuel := 12) (by decide) (by norm_num) (by decide)
    · exact zmod_pow_ne_one_of_fastPowMod (fuel := 12) (by decide) (by norm_num) (by decide)
    · exact zmod_pow_ne_one_of_fastPowMod (fuel := 12) (by decide) (by norm_num) (by decide)
    · exact zmod_pow_ne_one_of_fastPowMod (fuel := 12) (by decide) (by norm_num) (by decide)

/-- The OpenFHE plaintext modulus strictly exceeds `2 ^ 32`, supporting all 32-bit IPv4 values
without modular wraparound (`main.tex:559, 605`). -/
theorem openFHE_ptMod_gt_two_pow_32 : 2 ^ 32 < openFHEPtMod := by
  unfold openFHEPtMod
  norm_num

/-- The OpenFHE plaintext modulus satisfies the NTT congruence `PtMod ≡ 1 [MOD 2 * RDim]` for
`RDim = 16384` (`main.tex:554, 559`). -/
theorem openFHE_ptMod_ntt_congruence : openFHEPtMod ≡ 1 [MOD 2 * openFHERingDim] := by
  unfold openFHEPtMod openFHERingDim
  decide

/-- Instantiation of the CRT/NTT SIMD splitting theorem on the paper's OpenFHE parameters
(`RDim = 16384`, `PtMod = 35184372744193`, `main.tex:554, 559`). -/
theorem openFHE_exists_ntt_simd_equiv :
    Nonempty (CyclotomicRing openFHEPtMod openFHERingDim ≃+*
      (Fin openFHERingDim → ZMod openFHEPtMod)) :=
  exists_nttRingEquiv_of_ntt_prime (by decide) openFHE_ptMod_prime openFHE_ptMod_ntt_congruence

/-- The smaller BFV example modulus `t = 65537` (`main.tex:208`) is prime and NTT-friendly for
`RDim = 16384`, but strictly smaller than `2 ^ 32` (insufficient for collision-free 32-bit IPv4
matching). -/
theorem bfv_example_ptMod_65537_properties :
    Nat.Prime 65537 ∧ 65537 ≡ 1 [MOD 2 * openFHERingDim] ∧ 65537 < 2 ^ 32 := by
  refine ⟨?_, by unfold openFHERingDim; decide, by norm_num⟩
  apply lucas_primality 65537 (3 : ZMod 65537)
  · exact zmod_pow_eq_one_of_fastPowMod (fuel := 5) (by decide) (by norm_num) (by decide)
  · intro q hq hdvd
    have hfac : (65537 - 1 : ℕ) = 2 ^ 16 := by norm_num
    rw [hfac] at hdvd
    obtain rfl : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hdvd)
    exact zmod_pow_ne_one_of_fastPowMod (fuel := 5) (by decide) (by norm_num) (by decide)

/-- Non-degenerate intended-domain witness for `BFVParams` at OpenFHE scale (`RDim = 16384`,
`PtMod = 35184372744193`, `q = PtMod * 2 ^ 64` supporting exact scaling `t ∣ q`). -/
def openFHEBFVParams : BFVParams where
  n := openFHERingDim
  t := openFHEPtMod
  q := openFHEPtMod * 2 ^ 64
  hn := by unfold openFHERingDim; decide
  ht := by unfold openFHEPtMod; norm_num
  hq := by unfold openFHEPtMod; norm_num

/-- `openFHEBFVParams` supports exact `t ∣ q` scaling and 32-bit IPv4 plaintexts. -/
theorem openFHEBFVParams_valid :
    openFHEBFVParams.t ∣ openFHEBFVParams.q ∧ 2 ^ 32 < openFHEBFVParams.t :=
  ⟨dvd_mul_right _ _, openFHE_ptMod_gt_two_pow_32⟩

/-- Explicit parameter values of `openFHEBFVParams`. -/
theorem openFHEBFVParams_spec :
    openFHEBFVParams.n = 16384 ∧ openFHEBFVParams.t = 35184372744193 ∧
      openFHEBFVParams.q = 35184372744193 * 2 ^ 64 :=
  ⟨rfl, rfl, rfl⟩

end Papers.arxiv_2502_16272
