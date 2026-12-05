module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Brož, Vladimír Sedláček, "XTS mode
   revisited: high hopes for key scopes?", arXiv:2502.18631, https://arxiv.org/abs/2502.18631.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2502_18631.GF128
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Irreducibility of `x^{128} + x^7 + x^2 + x + 1` and Primitivity of `α = [x]`

Proves unconditionally under standard Lean axioms (zero `native_decide`) that:

1. `xtsPoly = x^{128} + x^7 + x^2 + x + 1 ∈ 𝔽_2[x]` is irreducible (`irreducible_xtsPoly`),
   via Rabin's irreducibility test witnessed with base-4096 Kronecker polynomial arithmetic.
2. `XTSField` is isomorphic as a `ZMod 2`-algebra to `GaloisField 2 128`
   (`xtsFieldAlgEquivGaloisField`).
3. `xtsAlpha = [x]` is a primitive element of `XTSFieldˣ` of full multiplicative order
   `2^{128} - 1` (`orderOf_xtsAlpha`), via Lucas primality certificates for the nine prime
   factors of `2^{128} - 1`.

## Main results

- `xtsAlpha_pow_two_pow_128`, `isUnit_xtsAlpha_frob64_sub`: Rabin irreducibility witnesses.
- `irreducible_xtsPoly`: irreducibility of `x^{128} + x^7 + x^2 + x + 1` over `𝔽_2`.
- `xtsFieldAlgEquivGaloisField`: `XTSField ≃ₐ[ZMod 2] GaloisField 2 128`.
- `orderOf_xtsAlpha`, `xtsAlpha_pow_ne_of_lt`, `xtsAlpha_pow_ne_one_of_pos`: primitivity of `α`
  and distinctness of powers `α^j` for `0 ≤ j < 2^{128} - 1`.
-/

public section

namespace Papers.arxiv_2502_18631

open Polynomial Cslib

/-! ### Base-4096 Kronecker arithmetic for kernel-verified `GF(2^{128})` witnesses -/

private abbrev baseB : ℕ := 4096
private def baseB128 : ℕ := baseB ^ 128
private def baseBTail : ℕ := baseB ^ 7 + baseB ^ 2 + baseB + 1

private def forceNat {α : Type*} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)

private lemma forceNat_eq {α : Type*} (n : ℕ) (f : ℕ → α) : forceNat n f = f n := by
  cases n <;> rfl

private lemma add_mul_mod_of_dvd {a b c m : ℕ} (h : m ∣ b) : (a + b * c) % m = a % m := by
  rcases h with ⟨k, rfl⟩
  rw [mul_assoc, Nat.add_mul_mod_self_left]

private def mod2Digits : ℕ → ℕ → ℕ
  | 0, n => n % 2
  | d + 1, n =>
    forceNat (baseB ^ (2 ^ d)) fun half =>
      forceNat n fun n =>
        mod2Digits d (n % half) + half * mod2Digits d (n / half)

private def gf128MulB (a b : ℕ) : ℕ :=
  forceNat (a * b) fun p =>
    forceNat ((p % baseB128) + (p / baseB128) * baseBTail) fun r1 =>
      forceNat ((r1 % baseB128) + (r1 / baseB128) * baseBTail) fun r2 =>
        mod2Digits 7 r2

private def gf128SqB (a : ℕ) : ℕ := forceNat a fun a => gf128MulB a a

private def gf128FrobB : ℕ → ℕ → ℕ
  | 0, a => a
  | k + 1, a => forceNat (gf128SqB a) fun a' => gf128FrobB k a'

private def bitsToBTree : ℕ → ℕ → ℕ
  | 0, x => x % 2
  | d + 1, x =>
    forceNat (2 ^ (2 ^ d)) fun mask =>
      forceNat x fun x =>
        bitsToBTree d (x % mask) + baseB ^ (2 ^ d) * bitsToBTree d (x / mask)

private def gf128PowBStep1 (base e acc : ℕ) : ℕ × ℕ × ℕ :=
  forceNat base fun base =>
    forceNat e fun e =>
      forceNat acc fun acc =>
        (gf128SqB base, e / 2, if e % 2 = 1 then gf128MulB acc base else acc)

private def gf128PowBStep4 (base e acc : ℕ) : ℕ × ℕ × ℕ :=
  match gf128PowBStep1 base e acc with
  | (b1, e1, a1) =>
    match gf128PowBStep1 b1 e1 a1 with
    | (b2, e2, a2) =>
      match gf128PowBStep1 b2 e2 a2 with
      | (b3, e3, a3) => gf128PowBStep1 b3 e3 a3

private def gf128PowBStep8 (base e acc : ℕ) : ℕ × ℕ × ℕ :=
  match gf128PowBStep4 base e acc with
  | (b1, e1, a1) => gf128PowBStep4 b1 e1 a1

private def gf128PowBGo : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | k + 1, base, e, acc =>
    match gf128PowBStep8 base e acc with
    | (b1, e1, a1) => gf128PowBGo k b1 e1 a1

private def gf128PowB (base e : ℕ) : ℕ := gf128PowBGo 16 base e 1

private noncomputable def polyOfB (k n : ℕ) : ℕ[X] :=
  ∑ i ∈ Finset.range k, C ((n / baseB ^ i) % baseB) * X ^ i

private noncomputable def toXTS : ℕ[X] →+* XTSField :=
  (Polynomial.aeval xtsAlpha).toRingHom.comp (Polynomial.mapRingHom (Nat.castRingHom (ZMod 2)))

private def IsBinB (n : ℕ) : Prop :=
  n < baseB ^ 128 ∧ ∀ i < 128, (n / baseB ^ i) % baseB ≤ 1

private lemma toXTS_C (c : ℕ) : toXTS (C c) = (c : XTSField) := by
  simp [toXTS]

private lemma toXTS_X : toXTS X = xtsAlpha := by
  simp [toXTS]

private lemma natCast_mod_two_xtsField (c : ℕ) : ((c % 2 : ℕ) : XTSField) = (c : XTSField) := by
  have h := Nat.div_add_mod c 2
  have hcast := congrArg (fun n : ℕ => (n : XTSField)) h
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, two_eq_zero_xtsField, zero_mul,
    zero_add] at hcast
  exact hcast

private lemma coeff_polyOfB (k n i : ℕ) :
    (polyOfB k n).coeff i = if i < k then (n / baseB ^ i) % baseB else 0 := by
  unfold polyOfB
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Polynomial.coeff_add, ih, Polynomial.coeff_C_mul_X_pow]
    by_cases hi : i < k
    · have hne : i ≠ k := by omega
      simp [hi, show i < k + 1 by omega, hne]
    · by_cases heq : i = k
      · subst heq; simp
      · have hnot : ¬ (i < k + 1) := by omega
        simp [hi, heq, hnot]

private lemma eval_polyOfB (k : ℕ) : ∀ n < baseB ^ k, (polyOfB k n).eval baseB = n := by
  induction k with
  | zero => intro n hn; simp only [pow_zero] at hn; simp [polyOfB]; omega
  | succ k ih =>
    intro n hn
    unfold polyOfB
    have hsum_eval : ∀ (m : ℕ) (f : ℕ → ℕ[X]),
        (∑ i ∈ Finset.range m, f i).eval baseB = ∑ i ∈ Finset.range m, (f i).eval baseB := by
      intro m f
      induction m with
      | zero => simp
      | succ m ihm => rw [Finset.sum_range_succ, Polynomial.eval_add, ihm, Finset.sum_range_succ]
    rw [hsum_eval, Finset.sum_range_succ']
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      pow_zero, Nat.div_one, mul_one]
    have hdiv_lt : n / baseB < baseB ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < baseB)]
      simpa [pow_succ] using hn
    have hsum : ∑ i ∈ Finset.range k, (n / baseB ^ (i + 1) % baseB) * baseB ^ (i + 1) =
        ((polyOfB k (n / baseB)).eval baseB) * baseB := by
      unfold polyOfB
      rw [hsum_eval, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [pow_succ', Nat.div_div_eq_div_mul]
      ring
    rw [hsum, ih (n / baseB) hdiv_lt, mul_comm (n / baseB) baseB, Nat.div_add_mod]

private lemma polyOfB_eval (k : ℕ) :
    ∀ p : ℕ[X], (∀ i ≥ k, p.coeff i = 0) → (∀ i < k, p.coeff i < baseB) →
      polyOfB k (p.eval baseB) = p := by
  induction k with
  | zero =>
    intro p hdeg _
    ext i
    rw [coeff_polyOfB]
    simp [hdeg i (Nat.zero_le i)]
  | succ k ih =>
    intro p hdeg hcoeff
    have hsplit : p = C (p.coeff 0) + X * p.divX := by
      rw [add_comm]; exact (Polynomial.X_mul_divX_add p).symm
    have heval : p.eval baseB = p.coeff 0 + baseB * p.divX.eval baseB := by
      conv_lhs => rw [hsplit]
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
    have hc0 : p.coeff 0 < baseB := hcoeff 0 (Nat.zero_lt_succ k)
    have hmod : p.eval baseB % baseB = p.coeff 0 := by
      rw [heval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc0]
    have hdiv : p.eval baseB / baseB = p.divX.eval baseB := by
      rw [heval, Nat.add_mul_div_left _ _ (by norm_num : 0 < baseB), Nat.div_eq_of_lt hc0,
        zero_add]
    have hdivX_eq : polyOfB k (p.divX.eval baseB) = p.divX := by
      apply ih
      · intro i hi; rw [Polynomial.coeff_divX]; exact hdeg (i + 1) (by omega)
      · intro i hi; rw [Polynomial.coeff_divX]; exact hcoeff (i + 1) (by omega)
    ext i
    rw [coeff_polyOfB]
    cases i with
    | zero => simp [hmod]
    | succ i =>
      by_cases hi : i < k
      · simp only [show i + 1 < k + 1 by omega, ↓reduceIte]
        rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
        have hc := congrArg (fun q : ℕ[X] => q.coeff i) hdivX_eq
        rw [coeff_polyOfB] at hc
        simp only [hi, ↓reduceIte, Polynomial.coeff_divX] at hc
        exact hc
      · simp only [show ¬ (i + 1 < k + 1) by omega, ↓reduceIte]
        exact (hdeg (i + 1) (by omega)).symm

private lemma mod2Digits_spec (d : ℕ) :
    ∀ n : ℕ, mod2Digits d n < baseB ^ (2 ^ d) ∧
      ∀ i < 2 ^ d, (mod2Digits d n / baseB ^ i) % baseB = ((n / baseB ^ i) % baseB) % 2 := by
  induction d with
  | zero =>
    intro n
    simp only [mod2Digits, pow_zero, pow_one]
    have hB : baseB = 4096 := rfl
    constructor
    · have : n % 2 < 2 := Nat.mod_lt n (by omega); omega
    · intro i hi
      have : i = 0 := by omega
      subst this
      simp only [pow_zero, Nat.div_one]
      have h1 : n % 2 < baseB := by have := Nat.mod_lt n (by omega : 0 < 2); omega
      rw [Nat.mod_eq_of_lt h1, Nat.mod_mod_of_dvd n (by norm_num : 2 ∣ baseB)]
  | succ d ih =>
    intro n
    simp only [mod2Digits, forceNat_eq]
    set H := baseB ^ (2 ^ d)
    have hHpos : 0 < H := by positivity
    obtain ⟨hlo_lt, hlo_dig⟩ := ih (n % H)
    obtain ⟨hhi_lt, hhi_dig⟩ := ih (n / H)
    have hH2 : H * H = baseB ^ (2 ^ (d + 1)) := by
      simp only [H, ← pow_add, pow_succ, mul_two]
    constructor
    · have : mod2Digits d (n % H) + H * mod2Digits d (n / H) < H + H * (H - 1) := by
        have : mod2Digits d (n / H) ≤ H - 1 := by omega
        nlinarith
      have hHH : H + H * (H - 1) = H * H := by
        cases hH : H with
        | zero => omega
        | succ m => simp [Nat.mul_succ, add_comm]
      rw [← hH2]; omega
    · intro i hi
      by_cases hilt : i < 2 ^ d
      · have hsplit : H = baseB ^ i * baseB ^ (2 ^ d - i) := by
          simp only [H, ← pow_add, Nat.add_sub_cancel' (le_of_lt hilt)]
        have hBi_pos : 0 < baseB ^ i := by positivity
        have hdiv : (mod2Digits d (n % H) + H * mod2Digits d (n / H)) / baseB ^ i =
            mod2Digits d (n % H) / baseB ^ i + baseB ^ (2 ^ d - i) * mod2Digits d (n / H) := by
          rw [hsplit, mul_assoc, Nat.add_mul_div_left _ _ hBi_pos]
        have hdvdB : baseB ∣ baseB ^ (2 ^ d - i) :=
          dvd_pow_self baseB (by omega : 2 ^ d - i ≠ 0)
        rw [hdiv, add_mul_mod_of_dvd hdvdB, hlo_dig i hilt]
        have hrem : (n % H / baseB ^ i) % baseB = (n / baseB ^ i) % baseB := by
          have h1 : n = H * (n / H) + n % H := (Nat.div_add_mod n H).symm
          conv_rhs => rw [h1, add_comm, hsplit, mul_assoc, Nat.add_mul_div_left _ _ hBi_pos]
          rw [add_mul_mod_of_dvd hdvdB, hsplit]
        rw [hrem]
      · let j := i - 2 ^ d
        have hj : j < 2 ^ d := by rw [pow_succ, mul_two] at hi; omega
        have hij : baseB ^ i = H * baseB ^ j := by
          simp only [H, j, ← pow_add, Nat.add_sub_cancel' (le_of_not_gt hilt)]
        rw [hij, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ hHpos, Nat.div_eq_of_lt hlo_lt, zero_add, hhi_dig j hj,
          Nat.div_div_eq_div_mul]

private lemma toXTS_polyOfB_mod2Digits (n : ℕ) :
    toXTS (polyOfB 128 (mod2Digits 7 n)) = toXTS (polyOfB 128 n) := by
  unfold polyOfB
  simp only [map_sum, map_mul, map_pow]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hilt : i < 2 ^ 7 := by simpa using Finset.mem_range.mp hi
  congr 1
  rw [(mod2Digits_spec 7 n).2 i hilt, toXTS_C, toXTS_C, natCast_mod_two_xtsField]

private lemma isBinB_mod2Digits (n : ℕ) : IsBinB (mod2Digits 7 n) := by
  obtain ⟨hlt, hdig⟩ := mod2Digits_spec 7 n
  refine ⟨by simpa using hlt, fun i hi => ?_⟩
  rw [hdig i (by simpa using hi)]
  have := Nat.mod_lt ((n / baseB ^ i) % baseB) (by omega : 0 < 2)
  omega

private lemma coeff_mul_le_of_le {p q : ℕ[X]} {dp dq Mp Mq : ℕ}
    (hp_deg : ∀ i ≥ dp, p.coeff i = 0) (hp_c : ∀ i < dp, p.coeff i ≤ Mp)
    (hq_deg : ∀ i ≥ dq, q.coeff i = 0) (hq_c : ∀ i < dq, q.coeff i ≤ Mq) :
    (∀ i ≥ dp + dq, (p * q).coeff i = 0) ∧
      (∀ i, (p * q).coeff i ≤ dp * Mp * Mq) := by
  constructor
  · intro i hi
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    by_cases h1 : x.1 < dp
    · rw [hq_deg x.2 (by omega), mul_zero]
    · rw [hp_deg x.1 (by omega), zero_mul]
  · intro i
    rw [Polynomial.coeff_mul]
    have hsub : (Finset.antidiagonal i).filter (fun x => x.1 < dp) ⊆
        (Finset.range dp).image (fun a => (a, i - a)) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hx
      simp only [Finset.mem_image, Finset.mem_range]
      exact ⟨x.1, hx.2, Prod.ext rfl (by omega)⟩
    have hsum_eq : ∑ x ∈ Finset.antidiagonal i, p.coeff x.1 * q.coeff x.2 =
        ∑ x ∈ (Finset.antidiagonal i).filter (fun x => x.1 < dp), p.coeff x.1 * q.coeff x.2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with h
      · rfl
      · rw [hp_deg x.1 (by omega), zero_mul]
    rw [hsum_eq]
    have hle : ∑ x ∈ (Finset.antidiagonal i).filter (fun x => x.1 < dp),
        p.coeff x.1 * q.coeff x.2 ≤
        ∑ _x ∈ (Finset.antidiagonal i).filter (fun x => x.1 < dp), Mp * Mq := by
      refine Finset.sum_le_sum fun x hx => ?_
      simp only [Finset.mem_filter] at hx
      have hq_le : q.coeff x.2 ≤ Mq := by
        by_cases h2 : x.2 < dq
        · exact hq_c x.2 h2
        · rw [hq_deg x.2 (by omega)]; exact Nat.zero_le _
      exact Nat.mul_le_mul (hp_c x.1 hx.2) hq_le
    have hcard : ((Finset.antidiagonal i).filter (fun x => x.1 < dp)).card ≤ dp := by
      calc ((Finset.antidiagonal i).filter (fun x => x.1 < dp)).card
          ≤ ((Finset.range dp).image (fun a => (a, i - a))).card := Finset.card_le_card hsub
        _ ≤ (Finset.range dp).card := Finset.card_image_le
        _ = dp := Finset.card_range dp
    calc ∑ x ∈ (Finset.antidiagonal i).filter (fun x => x.1 < dp), p.coeff x.1 * q.coeff x.2
        ≤ ((Finset.antidiagonal i).filter (fun x => x.1 < dp)).card * (Mp * Mq) := by
          simpa [Finset.sum_const, smul_eq_mul] using hle
      _ ≤ dp * (Mp * Mq) := Nat.mul_le_mul_right _ hcard
      _ = dp * Mp * Mq := (mul_assoc _ _ _).symm

private noncomputable def tailPolyNat : ℕ[X] := X ^ 7 + X ^ 2 + X + 1

private lemma eval_tailPolyNat : tailPolyNat.eval baseB = baseBTail := by
  simp [tailPolyNat, baseBTail]

private lemma toXTS_X_pow_128 : toXTS (X ^ 128) = toXTS tailPolyNat := by
  have h1 : toXTS (X ^ 128) = xtsAlpha ^ 128 := by rw [map_pow, toXTS_X]
  have h2 : toXTS tailPolyNat = xtsAlpha ^ 7 + xtsAlpha ^ 2 + xtsAlpha + 1 := by
    simp [tailPolyNat, toXTS_X]
  rw [h1, h2, xtsAlpha_pow_128]

private lemma coeff_mul_tailPolyNat_le (q : ℕ[X]) {dq M : ℕ}
    (hq_deg : ∀ i ≥ dq, q.coeff i = 0) (hq_c : ∀ i < dq, q.coeff i ≤ M) :
    (∀ i ≥ dq + 7, (q * tailPolyNat).coeff i = 0) ∧
      (∀ i, (q * tailPolyNat).coeff i ≤ 4 * M) := by
  have hq_all : ∀ i, q.coeff i ≤ M := fun i =>
    if h : i < dq then hq_c i h else by rw [hq_deg i (by omega)]; exact Nat.zero_le _
  have hmul : q * tailPolyNat = q * X ^ 7 + q * X ^ 2 + q * X ^ 1 + q := by
    unfold tailPolyNat; ring
  have hcoeff : ∀ i, (q * tailPolyNat).coeff i =
      (if 7 ≤ i then q.coeff (i - 7) else 0) +
      (if 2 ≤ i then q.coeff (i - 2) else 0) +
      (if 1 ≤ i then q.coeff (i - 1) else 0) + q.coeff i := by
    intro i
    rw [hmul, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_X_pow']
  constructor
  · intro i hi
    rw [hcoeff]
    have h7 : q.coeff (i - 7) = 0 := hq_deg _ (by omega)
    have h2 : q.coeff (i - 2) = 0 := hq_deg _ (by omega)
    have h1 : q.coeff (i - 1) = 0 := hq_deg _ (by omega)
    have h0 : q.coeff i = 0 := hq_deg _ (by omega)
    simp [h7, h2, h1, h0]
  · intro i
    rw [hcoeff]
    have h7 : (if 7 ≤ i then q.coeff (i - 7) else 0) ≤ M := by split_ifs <;> [exact hq_all _; omega]
    have h2 : (if 2 ≤ i then q.coeff (i - 2) else 0) ≤ M := by split_ifs <;> [exact hq_all _; omega]
    have h1 : (if 1 ≤ i then q.coeff (i - 1) else 0) ≤ M := by split_ifs <;> [exact hq_all _; omega]
    have h0 := hq_all i
    omega

private lemma polyOfB_split_128 (k n : ℕ) :
    polyOfB (128 + k) n = polyOfB 128 (n % baseB128) + X ^ 128 * polyOfB k (n / baseB128) := by
  ext i
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', coeff_polyOfB, coeff_polyOfB,
    coeff_polyOfB]
  by_cases hi : i < 128
  · have hnot : ¬ (128 ≤ i) := by omega
    simp only [show i < 128 + k by omega, hi, hnot, ↓reduceIte, add_zero]
    have hsplit : baseB128 = baseB ^ i * baseB ^ (128 - i) := by
      simp only [baseB128, ← pow_add, Nat.add_sub_cancel' (le_of_lt hi)]
    have hBi_pos : 0 < baseB ^ i := by positivity
    have hdvdB : baseB ∣ baseB ^ (128 - i) := dvd_pow_self baseB (by omega)
    have h1 : n = baseB128 * (n / baseB128) + n % baseB128 := (Nat.div_add_mod n baseB128).symm
    conv_lhs => rw [h1, add_comm, hsplit, mul_assoc, Nat.add_mul_div_left _ _ hBi_pos]
    rw [add_mul_mod_of_dvd hdvdB, ← hsplit]
  · have hge : 128 ≤ i := by omega
    simp only [hi, hge, ↓reduceIte, zero_add]
    by_cases hik : i < 128 + k
    · simp only [hik, show i - 128 < k by omega, ↓reduceIte]
      rw [baseB128, Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' hge]
    · simp [hik, show ¬ (i - 128 < k) by omega]

private lemma gf128MulB_spec {a b : ℕ} (ha : IsBinB a) (hb : IsBinB b) :
    IsBinB (gf128MulB a b) ∧
      toXTS (polyOfB 128 (gf128MulB a b)) = toXTS (polyOfB 128 a) * toXTS (polyOfB 128 b) := by
  have hB128_pos : 0 < baseB128 := by rw [baseB128]; positivity
  refine ⟨by unfold gf128MulB; simp only [forceNat_eq]; exact isBinB_mod2Digits _, ?_⟩
  unfold gf128MulB
  simp only [forceNat_eq]
  rw [toXTS_polyOfB_mod2Digits]
  have hp_deg_a : ∀ i ≥ 128, (polyOfB 128 a).coeff i = 0 := fun i hi => by
    rw [coeff_polyOfB]; simp [show ¬ (i < 128) by omega]
  have hp_c_a : ∀ i < 128, (polyOfB 128 a).coeff i ≤ 1 := fun i hi => by
    rw [coeff_polyOfB]; simp [hi, ha.2 i hi]
  have hp_deg_b : ∀ i ≥ 128, (polyOfB 128 b).coeff i = 0 := fun i hi => by
    rw [coeff_polyOfB]; simp [show ¬ (i < 128) by omega]
  have hp_c_b : ∀ i < 128, (polyOfB 128 b).coeff i ≤ 1 := fun i hi => by
    rw [coeff_polyOfB]; simp [hi, hb.2 i hi]
  obtain ⟨hp_deg, hp_c⟩ := coeff_mul_le_of_le hp_deg_a hp_c_a hp_deg_b hp_c_b
  have hp_eval : (polyOfB 128 a * polyOfB 128 b).eval baseB = a * b := by
    rw [Polynomial.eval_mul, eval_polyOfB 128 a ha.1, eval_polyOfB 128 b hb.1]
  have hp_poly : polyOfB 256 (a * b) = polyOfB 128 a * polyOfB 128 b := by
    rw [← hp_eval]
    exact polyOfB_eval 256 _ hp_deg (fun i _ => lt_of_le_of_lt (hp_c i) (by norm_num))
  set p := a * b
  set lo1 := polyOfB 128 (p % baseB128)
  set hi1 := polyOfB 128 (p / baseB128)
  have hsplit1 : polyOfB 256 p = lo1 + X ^ 128 * hi1 := polyOfB_split_128 128 p
  have hlo1_c : ∀ i < 128, lo1.coeff i ≤ 128 := fun i hi => by
    have hc := congrArg (fun q : ℕ[X] => q.coeff i) hsplit1
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul'] at hc
    simp only [show ¬ (128 ≤ i) by omega, ↓reduceIte, add_zero] at hc
    rw [← hc, hp_poly]; simpa using hp_c i
  have hhi1_c : ∀ i < 128, hi1.coeff i ≤ 128 := fun i hi => by
    have hc := congrArg (fun q : ℕ[X] => q.coeff (128 + i)) hsplit1
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul'] at hc
    simp only [show 128 ≤ 128 + i by omega, ↓reduceIte, Nat.add_sub_cancel_left] at hc
    have hlo0 : lo1.coeff (128 + i) = 0 := by rw [coeff_polyOfB]; simp
    rw [hlo0, zero_add] at hc
    rw [← hc, hp_poly]; simpa using hp_c (128 + i)
  have hhi1_deg : ∀ i ≥ 128, hi1.coeff i = 0 := fun i hi => by
    rw [coeff_polyOfB]; simp [show ¬ (i < 128) by omega]
  obtain ⟨ht1_deg, ht1_c⟩ := coeff_mul_tailPolyNat_le hi1 hhi1_deg hhi1_c
  set r1Poly := lo1 + hi1 * tailPolyNat
  have hr1_deg : ∀ i ≥ 135, r1Poly.coeff i = 0 := fun i hi => by
    rw [Polynomial.coeff_add, coeff_polyOfB]
    simp only [show ¬ (i < 128) by omega, ↓reduceIte, zero_add]
    exact ht1_deg i (by omega)
  have hr1_c : ∀ i < 135, r1Poly.coeff i ≤ 640 := fun i _ => by
    rw [Polynomial.coeff_add]
    have h1 : lo1.coeff i ≤ 128 := by
      by_cases hi : i < 128
      · exact hlo1_c i hi
      · rw [coeff_polyOfB]; simp [hi]
    have h2 : (hi1 * tailPolyNat).coeff i ≤ 4 * 128 := ht1_c i
    omega
  have hr1_eval : r1Poly.eval baseB = p % baseB128 + p / baseB128 * baseBTail := by
    have hp_lt : p < baseB128 * baseB128 := by
      rw [baseB128]; exact Nat.mul_lt_mul'' ha.1 hb.1
    have hdiv_lt : p / baseB128 < baseB ^ 128 := by
      rw [Nat.div_lt_iff_lt_mul hB128_pos]; exact hp_lt
    have hmod_lt : p % baseB128 < baseB ^ 128 := Nat.mod_lt p hB128_pos
    rw [Polynomial.eval_add, Polynomial.eval_mul, eval_polyOfB 128 _ hmod_lt,
      eval_polyOfB 128 _ hdiv_lt, eval_tailPolyNat]
  set r1 := p % baseB128 + p / baseB128 * baseBTail
  have hr1_poly : polyOfB 135 r1 = r1Poly := by
    rw [← hr1_eval]
    exact polyOfB_eval 135 r1Poly hr1_deg (fun i hi => lt_of_le_of_lt (hr1_c i hi) (by norm_num))
  set lo2 := polyOfB 128 (r1 % baseB128)
  set hi2 := polyOfB 7 (r1 / baseB128)
  have hsplit2 : polyOfB 135 r1 = lo2 + X ^ 128 * hi2 := polyOfB_split_128 7 r1
  have hlo2_c : ∀ i < 128, lo2.coeff i ≤ 640 := fun i hi => by
    have hc := congrArg (fun q : ℕ[X] => q.coeff i) hsplit2
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul'] at hc
    simp only [show ¬ (128 ≤ i) by omega, ↓reduceIte, add_zero] at hc
    rw [← hc, hr1_poly]; exact hr1_c i (by omega)
  have hhi2_c : ∀ i < 7, hi2.coeff i ≤ 640 := fun i hi => by
    have hc := congrArg (fun q : ℕ[X] => q.coeff (128 + i)) hsplit2
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul'] at hc
    simp only [show 128 ≤ 128 + i by omega, ↓reduceIte, Nat.add_sub_cancel_left] at hc
    have hlo0 : lo2.coeff (128 + i) = 0 := by rw [coeff_polyOfB]; simp
    rw [hlo0, zero_add] at hc
    rw [← hc, hr1_poly]; exact hr1_c (128 + i) (by omega)
  have hhi2_deg : ∀ i ≥ 7, hi2.coeff i = 0 := fun i hi => by
    rw [coeff_polyOfB]; simp [show ¬ (i < 7) by omega]
  obtain ⟨ht2_deg, ht2_c⟩ := coeff_mul_tailPolyNat_le hi2 hhi2_deg hhi2_c
  set r2Poly := lo2 + hi2 * tailPolyNat
  have hr2_deg : ∀ i ≥ 128, r2Poly.coeff i = 0 := fun i hi => by
    rw [Polynomial.coeff_add, coeff_polyOfB]
    simp only [show ¬ (i < 128) by omega, ↓reduceIte, zero_add]
    exact ht2_deg i (by omega)
  have hr2_c : ∀ i < 128, r2Poly.coeff i < baseB := fun i hi => by
    rw [Polynomial.coeff_add]
    have h1 := hlo2_c i hi
    have h2 : (hi2 * tailPolyNat).coeff i ≤ 4 * 640 := ht2_c i
    have hB : baseB = 4096 := rfl
    omega
  have hr1_lt : r1 < baseB ^ 135 := by
    rw [← hr1_eval]
    have hlt_eval : ∀ k (q : ℕ[X]), (∀ i ≥ k, q.coeff i = 0) → (∀ i < k, q.coeff i < baseB) →
        q.eval baseB < baseB ^ k := by
      intro k
      induction k with
      | zero =>
        intro q hq _
        have : q = 0 := by ext i; simp [hq i (Nat.zero_le i)]
        simp [this]
      | succ k ihk =>
        intro q hq hc
        have hs : q = C (q.coeff 0) + X * q.divX := by
          rw [add_comm]; exact (Polynomial.X_mul_divX_add q).symm
        conv_lhs => rw [hs]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        have hlt1 : q.divX.eval baseB < baseB ^ k :=
          ihk q.divX (fun i hi => by rw [Polynomial.coeff_divX]; exact hq (i + 1) (by omega))
            (fun i hi => by rw [Polynomial.coeff_divX]; exact hc (i + 1) (by omega))
        have hc0 := hc 0 (Nat.zero_lt_succ k)
        have hle1 : q.divX.eval baseB + 1 ≤ baseB ^ k := hlt1
        calc q.coeff 0 + baseB * q.divX.eval baseB
            < baseB + baseB * q.divX.eval baseB := by omega
          _ = baseB * (q.divX.eval baseB + 1) := by ring
          _ ≤ baseB * baseB ^ k := Nat.mul_le_mul_left baseB hle1
          _ = baseB ^ (k + 1) := (pow_succ' baseB k).symm
    exact hlt_eval 135 r1Poly hr1_deg (fun i hi => lt_of_le_of_lt (hr1_c i hi) (by norm_num))
  have hr2_eval : r2Poly.eval baseB = r1 % baseB128 + r1 / baseB128 * baseBTail := by
    have hdiv_lt : r1 / baseB128 < baseB ^ 7 := by
      rw [Nat.div_lt_iff_lt_mul hB128_pos, baseB128, ← pow_add]
      simpa using hr1_lt
    have hmod_lt : r1 % baseB128 < baseB ^ 128 := Nat.mod_lt r1 hB128_pos
    rw [Polynomial.eval_add, Polynomial.eval_mul, eval_polyOfB 128 _ hmod_lt,
      eval_polyOfB 7 _ hdiv_lt, eval_tailPolyNat]
  have hr2_poly : polyOfB 128 (r1 % baseB128 + r1 / baseB128 * baseBTail) = r2Poly := by
    rw [← hr2_eval]
    exact polyOfB_eval 128 r2Poly hr2_deg hr2_c
  calc toXTS (polyOfB 128 (r1 % baseB128 + r1 / baseB128 * baseBTail))
      = toXTS (lo2 + hi2 * tailPolyNat) := by rw [hr2_poly]
    _ = toXTS lo2 + toXTS hi2 * toXTS tailPolyNat := by simp
    _ = toXTS lo2 + toXTS (X ^ 128) * toXTS hi2 := by rw [toXTS_X_pow_128, mul_comm]
    _ = toXTS (polyOfB 135 r1) := by rw [hsplit2]; simp
    _ = toXTS (lo1 + hi1 * tailPolyNat) := by rw [hr1_poly]
    _ = toXTS lo1 + toXTS hi1 * toXTS tailPolyNat := by simp
    _ = toXTS lo1 + toXTS (X ^ 128) * toXTS hi1 := by rw [toXTS_X_pow_128, mul_comm]
    _ = toXTS (polyOfB 256 p) := by rw [hsplit1]; simp
    _ = toXTS (polyOfB 128 a) * toXTS (polyOfB 128 b) := by rw [hp_poly, map_mul]

private lemma gf128SqB_spec {a : ℕ} (ha : IsBinB a) :
    IsBinB (gf128SqB a) ∧ toXTS (polyOfB 128 (gf128SqB a)) = (toXTS (polyOfB 128 a)) ^ 2 := by
  obtain ⟨h1, h2⟩ := gf128MulB_spec ha ha
  exact ⟨by simpa [gf128SqB, forceNat_eq] using h1, by rw [gf128SqB, forceNat_eq, h2, sq]⟩

private lemma gf128FrobB_spec (k : ℕ) :
    ∀ a : ℕ, IsBinB a →
      IsBinB (gf128FrobB k a) ∧
        toXTS (polyOfB 128 (gf128FrobB k a)) = (toXTS (polyOfB 128 a)) ^ (2 ^ k) := by
  induction k with
  | zero => intro a ha; exact ⟨ha, by simp [gf128FrobB]⟩
  | succ k ih =>
    intro a ha
    obtain ⟨hsq_bin, hsq_eq⟩ := gf128SqB_spec ha
    obtain ⟨hf_bin, hf_eq⟩ := ih (gf128SqB a) hsq_bin
    exact ⟨by simpa [gf128FrobB, forceNat_eq] using hf_bin,
      by rw [gf128FrobB, forceNat_eq, hf_eq, hsq_eq, ← pow_mul, ← pow_succ']⟩

private lemma isBinB_one : IsBinB 1 := by
  refine ⟨by norm_num [baseB], fun i hi => ?_⟩
  cases i with
  | zero => norm_num [baseB]
  | succ i =>
    have hgt : 1 < baseB ^ (i + 1) := by
      calc 1 < baseB := by norm_num [baseB]
        _ = baseB ^ 1 := (pow_one _).symm
        _ ≤ baseB ^ (i + 1) := Nat.pow_le_pow_right (by norm_num [baseB]) (by omega)
    rw [Nat.div_eq_of_lt hgt]; simp

private lemma isBinB_baseB : IsBinB baseB := by
  refine ⟨by
    calc baseB = baseB ^ 1 := (pow_one _).symm
      _ < baseB ^ 128 := Nat.pow_lt_pow_right (by norm_num [baseB]) (by omega),
    fun i hi => ?_⟩
  cases i with
  | zero => simp
  | succ i =>
    cases i with
    | zero => simp
    | succ i =>
      have hgt : baseB < baseB ^ (i + 2) := by
        calc baseB = baseB ^ 1 := (pow_one _).symm
          _ < baseB ^ (i + 2) := Nat.pow_lt_pow_right (by norm_num [baseB]) (by omega)
      rw [Nat.div_eq_of_lt hgt]; simp

private lemma toXTS_polyOfB_one : toXTS (polyOfB 128 1) = 1 := by
  have h : polyOfB 128 1 = 1 := by
    have := polyOfB_eval 128 (1 : ℕ[X])
      (fun i hi => by rw [Polynomial.coeff_one]; simp [show i ≠ 0 by omega])
      (fun i _ => by rw [Polynomial.coeff_one]; split_ifs <;> norm_num [baseB])
    simpa using this
  rw [h, map_one]

private lemma toXTS_polyOfB_baseB : toXTS (polyOfB 128 baseB) = xtsAlpha := by
  have h : polyOfB 128 baseB = X := by
    have := polyOfB_eval 128 (X : ℕ[X])
      (fun i hi => by rw [Polynomial.coeff_X]; simp [show 1 ≠ i by omega])
      (fun i _ => by rw [Polynomial.coeff_X]; split_ifs <;> norm_num [baseB])
    simpa using this
  rw [h, toXTS_X]

private lemma bitsToBTree_spec (d : ℕ) :
    ∀ x : ℕ, bitsToBTree d x < baseB ^ (2 ^ d) ∧
      ∀ i < 2 ^ d, (bitsToBTree d x / baseB ^ i) % baseB = (x / 2 ^ i) % 2 := by
  induction d with
  | zero =>
    intro x
    simp only [bitsToBTree, pow_zero, pow_one]
    have hB : baseB = 4096 := rfl
    constructor
    · have := Nat.mod_lt x (by omega : 0 < 2); omega
    · intro i hi
      have : i = 0 := by omega
      subst this
      simp only [pow_zero, Nat.div_one]
      have : x % 2 < baseB := by have := Nat.mod_lt x (by omega : 0 < 2); omega
      exact Nat.mod_eq_of_lt this
  | succ d ih =>
    intro x
    simp only [bitsToBTree, forceNat_eq]
    set H := baseB ^ (2 ^ d)
    set M := 2 ^ (2 ^ d)
    have hHpos : 0 < H := by positivity
    obtain ⟨hlo_lt, hlo_dig⟩ := ih (x % M)
    obtain ⟨hhi_lt, hhi_dig⟩ := ih (x / M)
    have hH2 : H * H = baseB ^ (2 ^ (d + 1)) := by
      simp only [H, ← pow_add, pow_succ, mul_two]
    constructor
    · have : bitsToBTree d (x % M) + H * bitsToBTree d (x / M) < H + H * (H - 1) := by
        have : bitsToBTree d (x / M) ≤ H - 1 := by omega
        nlinarith
      have hHH : H + H * (H - 1) = H * H := by
        cases hH : H with
        | zero => omega
        | succ m => simp [Nat.mul_succ, add_comm]
      rw [← hH2]; omega
    · intro i hi
      by_cases hilt : i < 2 ^ d
      · have hsplit : H = baseB ^ i * baseB ^ (2 ^ d - i) := by
          simp only [H, ← pow_add, Nat.add_sub_cancel' (le_of_lt hilt)]
        have hBi_pos : 0 < baseB ^ i := by positivity
        have hdvdB : baseB ∣ baseB ^ (2 ^ d - i) := dvd_pow_self baseB (by omega)
        have hdiv : (bitsToBTree d (x % M) + H * bitsToBTree d (x / M)) / baseB ^ i =
            bitsToBTree d (x % M) / baseB ^ i + baseB ^ (2 ^ d - i) * bitsToBTree d (x / M) := by
          rw [hsplit, mul_assoc, Nat.add_mul_div_left _ _ hBi_pos]
        rw [hdiv, add_mul_mod_of_dvd hdvdB, hlo_dig i hilt]
        have hMsplit : M = 2 ^ i * 2 ^ (2 ^ d - i) := by
          simp only [M, ← pow_add, Nat.add_sub_cancel' (le_of_lt hilt)]
        have h2i_pos : 0 < 2 ^ i := by positivity
        have hdvd2 : 2 ∣ 2 ^ (2 ^ d - i) := dvd_pow_self 2 (by omega)
        have hx1 : x = M * (x / M) + x % M := (Nat.div_add_mod x M).symm
        conv_rhs => rw [hx1, add_comm, hMsplit, mul_assoc, Nat.add_mul_div_left _ _ h2i_pos]
        rw [add_mul_mod_of_dvd hdvd2, hMsplit]
      · let j := i - 2 ^ d
        have hj : j < 2 ^ d := by rw [pow_succ, mul_two] at hi; omega
        have hijB : baseB ^ i = H * baseB ^ j := by
          simp only [H, j, ← pow_add, Nat.add_sub_cancel' (le_of_not_gt hilt)]
        have hij2 : 2 ^ i = M * 2 ^ j := by
          simp only [M, j, ← pow_add, Nat.add_sub_cancel' (le_of_not_gt hilt)]
        rw [hijB, hij2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ hHpos, Nat.div_eq_of_lt hlo_lt, zero_add, hhi_dig j hj]

private lemma isBinB_bitsToBTree (x : ℕ) : IsBinB (bitsToBTree 7 x) := by
  obtain ⟨hlt, hdig⟩ := bitsToBTree_spec 7 x
  refine ⟨by simpa using hlt, fun i hi => ?_⟩
  rw [hdig i (by simpa using hi)]
  have := Nat.mod_lt (x / 2 ^ i) (by omega : 0 < 2)
  omega

private lemma gf128PowBStep1_spec {base acc : ℕ} (e : ℕ) (hb : IsBinB base) (ha : IsBinB acc) :
    let p := gf128PowBStep1 base e acc
    IsBinB p.1 ∧ p.2.1 = e / 2 ∧ IsBinB p.2.2 ∧
      toXTS (polyOfB 128 p.2.2) * (toXTS (polyOfB 128 p.1)) ^ p.2.1 =
        toXTS (polyOfB 128 acc) * (toXTS (polyOfB 128 base)) ^ e := by
  simp only [gf128PowBStep1, forceNat_eq]
  obtain ⟨hsq_bin, hsq_eq⟩ := gf128SqB_spec hb
  refine ⟨hsq_bin, trivial, ?_, ?_⟩
  · split_ifs
    · exact (gf128MulB_spec ha hb).1
    · exact ha
  · rw [hsq_eq, ← pow_mul]
    by_cases hmod : e % 2 = 1
    · simp only [hmod, ↓reduceIte]
      rw [(gf128MulB_spec ha hb).2, mul_assoc, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
    · simp only [hmod, ↓reduceIte]
      rw [show 2 * (e / 2) = e by omega]

private lemma gf128PowBStep4_spec {base acc : ℕ} (e : ℕ) (hb : IsBinB base) (ha : IsBinB acc) :
    let p := gf128PowBStep4 base e acc
    IsBinB p.1 ∧ p.2.1 = e / 16 ∧ IsBinB p.2.2 ∧
      toXTS (polyOfB 128 p.2.2) * (toXTS (polyOfB 128 p.1)) ^ p.2.1 =
        toXTS (polyOfB 128 acc) * (toXTS (polyOfB 128 base)) ^ e := by
  dsimp only [gf128PowBStep4]
  have h1 := gf128PowBStep1_spec e hb ha
  rcases eq1 : gf128PowBStep1 base e acc with ⟨b1, e1, a1⟩
  rw [eq1] at h1
  dsimp only at h1 ⊢
  obtain ⟨hb1, hd1, ha1, he1⟩ := h1
  have h2 := gf128PowBStep1_spec e1 hb1 ha1
  rcases eq2 : gf128PowBStep1 b1 e1 a1 with ⟨b2, e2, a2⟩
  rw [eq2] at h2
  dsimp only at h2 ⊢
  obtain ⟨hb2, hd2, ha2, he2⟩ := h2
  have h3 := gf128PowBStep1_spec e2 hb2 ha2
  rcases eq3 : gf128PowBStep1 b2 e2 a2 with ⟨b3, e3, a3⟩
  rw [eq3] at h3
  dsimp only at h3 ⊢
  obtain ⟨hb3, hd3, ha3, he3⟩ := h3
  obtain ⟨hb4, hd4, ha4, he4⟩ := gf128PowBStep1_spec e3 hb3 ha3
  exact ⟨hb4, by omega, ha4, he4.trans (he3.trans (he2.trans he1))⟩

private lemma gf128PowBStep8_spec {base acc : ℕ} (e : ℕ) (hb : IsBinB base) (ha : IsBinB acc) :
    let p := gf128PowBStep8 base e acc
    IsBinB p.1 ∧ p.2.1 = e / 256 ∧ IsBinB p.2.2 ∧
      toXTS (polyOfB 128 p.2.2) * (toXTS (polyOfB 128 p.1)) ^ p.2.1 =
        toXTS (polyOfB 128 acc) * (toXTS (polyOfB 128 base)) ^ e := by
  dsimp only [gf128PowBStep8]
  have h1 := gf128PowBStep4_spec e hb ha
  rcases eq1 : gf128PowBStep4 base e acc with ⟨b1, e1, a1⟩
  rw [eq1] at h1
  dsimp only at h1 ⊢
  obtain ⟨hb1, hd1, ha1, he1⟩ := h1
  obtain ⟨hb2, hd2, ha2, he2⟩ := gf128PowBStep4_spec e1 hb1 ha1
  exact ⟨hb2, by omega, ha2, he2.trans he1⟩

private lemma gf128PowBGo_spec (k : ℕ) :
    ∀ {base e acc : ℕ}, IsBinB base → IsBinB acc → e < 256 ^ k →
      IsBinB (gf128PowBGo k base e acc) ∧
        toXTS (polyOfB 128 (gf128PowBGo k base e acc)) =
          toXTS (polyOfB 128 acc) * (toXTS (polyOfB 128 base)) ^ e := by
  induction k with
  | zero =>
    intro base e acc _ ha he
    have : e = 0 := by simp at he; omega
    subst this
    exact ⟨ha, by simp [gf128PowBGo]⟩
  | succ k ih =>
    intro base e acc hb ha he
    simp only [gf128PowBGo]
    have h1 := gf128PowBStep8_spec e hb ha
    rcases eq1 : gf128PowBStep8 base e acc with ⟨b1, e1, a1⟩
    rw [eq1] at h1
    dsimp only at h1 ⊢
    obtain ⟨hb1, hd1, ha1, he1⟩ := h1
    have hlt : e1 < 256 ^ k := by
      rw [hd1, Nat.div_lt_iff_lt_mul (by omega : 0 < 256), mul_comm]
      simpa [pow_succ'] using he
    obtain ⟨hbin, heq⟩ := ih hb1 ha1 hlt
    exact ⟨hbin, heq.trans he1⟩

private lemma gf128PowB_spec {base e : ℕ} (hb : IsBinB base) (he : e < 2 ^ 128) :
    IsBinB (gf128PowB base e) ∧
      toXTS (polyOfB 128 (gf128PowB base e)) = (toXTS (polyOfB 128 base)) ^ e := by
  have he256 : e < 256 ^ 16 := by simpa [show (256 : ℕ) ^ 16 = 2 ^ 128 by norm_num] using he
  obtain ⟨hbin, heq⟩ := gf128PowBGo_spec 16 hb isBinB_one he256
  exact ⟨hbin, by rw [gf128PowB, heq, toXTS_polyOfB_one, one_mul]⟩

private lemma eq_one_of_toXTS_polyOfB_eq_one {n : ℕ} (hn : IsBinB n)
    (h1 : toXTS (polyOfB 128 n) = 1) : n = 1 := by
  let s : BitString 128 := fun i => decide ((n / baseB ^ i.val) % baseB = 1)
  have hs : bitStringEquivXTSField s = toXTS (polyOfB 128 n) := by
    rw [bitStringEquivXTSField_apply, bitVecToXTSField_eq_sum]
    unfold polyOfB
    rw [map_sum, Fin.sum_univ_eq_sum_range (fun i =>
      if (BitString.equivBitVec s).getLsbD i then xtsAlpha ^ i else 0)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hilt : i < 128 := Finset.mem_range.mp hi
    have hget : (BitString.equivBitVec s).getLsbD i =
        decide ((n / baseB ^ i) % baseB = 1) := by
      simpa [s] using BitString.getLsbD_equivBitVec s ⟨i, hilt⟩
    rw [hget, map_mul, map_pow, toXTS_C, toXTS_X]
    have hle := hn.2 i hilt
    interval_cases ((n / baseB ^ i) % baseB) <;> simp
  have h1bv : bitStringEquivXTSField (BitString.equivBitVec.symm 1#128) = 1 := by
    rw [bitStringEquivXTSField_apply, Equiv.apply_symm_apply, bitVecToXTSField_one]
  have hseq : s = BitString.equivBitVec.symm 1#128 :=
    bitStringEquivXTSField.injective (hs.trans (h1.trans h1bv.symm))
  have hpoly : polyOfB 128 n = 1 := by
    ext i
    rw [coeff_polyOfB, Polynomial.coeff_one]
    by_cases hi : i < 128
    · simp only [hi, ↓reduceIte]
      have hsi := congrFun hseq ⟨i, hi⟩
      simp only [s, BitString.equivBitVec_symm_apply] at hsi
      have hle := hn.2 i hi
      cases i with
      | zero =>
        have hbit0 : (1#128)[0]'(by decide) = true := by decide
        rw [hbit0, decide_eq_true_eq] at hsi
        simpa using hsi
      | succ i =>
        have hfalse : (1#128)[i + 1] = false := by
          change (1#128).getLsbD (i + 1) = false
          rw [BitVec.getLsbD_ofNat]
          simp [Nat.testBit_succ]
        rw [hfalse] at hsi
        simp only [decide_eq_false_iff_not] at hsi
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        omega
    · simp [hi, show i ≠ 0 by omega]
  have hev := eval_polyOfB 128 n hn.1
  rw [hpoly, Polynomial.eval_one] at hev
  exact hev.symm

/-! ### Rabin irreducibility witnesses and irreducibility of `xtsPoly` -/

private theorem gf128FrobB_128_eq : gf128FrobB 64 (gf128FrobB 64 baseB) = baseB := by decide

private theorem gf128Frob64_inv_eq :
    forceNat (gf128FrobB 64 baseB) (fun x64 =>
      gf128MulB (mod2Digits 7 (x64 + baseB))
        (bitsToBTree 7 0x9e4af928ddbc838a41a8cafd2c95b018)) = 1 := by decide

/-- In `XTSField`, `α^{2^{128}} = α`. -/
theorem xtsAlpha_pow_two_pow_128 : xtsAlpha ^ (2 ^ 128) = xtsAlpha := by
  obtain ⟨h64_bin, h64_eq⟩ := gf128FrobB_spec 64 baseB isBinB_baseB
  obtain ⟨_, h128_eq⟩ := gf128FrobB_spec 64 (gf128FrobB 64 baseB) h64_bin
  rw [gf128FrobB_128_eq, toXTS_polyOfB_baseB] at h128_eq
  rw [toXTS_polyOfB_baseB] at h64_eq
  rw [h64_eq, ← pow_mul, ← pow_add] at h128_eq
  exact h128_eq.symm

/-- In `XTSField`, `α^{2^{64}} - α` is a unit. -/
theorem isUnit_xtsAlpha_frob64_sub : IsUnit (xtsAlpha ^ (2 ^ 64) - xtsAlpha) := by
  obtain ⟨h64_bin, h64_eq⟩ := gf128FrobB_spec 64 baseB isBinB_baseB
  rw [toXTS_polyOfB_baseB] at h64_eq
  set a := gf128FrobB 64 baseB
  have hsum_poly : polyOfB 128 (a + baseB) = polyOfB 128 a + polyOfB 128 baseB := by
    have hdeg : ∀ i ≥ 128, (polyOfB 128 a + polyOfB 128 baseB).coeff i = 0 := fun i hi => by
      rw [Polynomial.coeff_add, coeff_polyOfB, coeff_polyOfB]
      simp [show ¬ (i < 128) by omega]
    have hc : ∀ i < 128, (polyOfB 128 a + polyOfB 128 baseB).coeff i < baseB := fun i hi => by
      rw [Polynomial.coeff_add, coeff_polyOfB, coeff_polyOfB]
      simp only [hi, ↓reduceIte]
      have h1 := h64_bin.2 i hi
      have h2 := isBinB_baseB.2 i hi
      have hB : baseB = 4096 := rfl
      omega
    have hev : (polyOfB 128 a + polyOfB 128 baseB).eval baseB = a + baseB := by
      rw [Polynomial.eval_add, eval_polyOfB 128 a h64_bin.1, eval_polyOfB 128 baseB isBinB_baseB.1]
    rw [← hev]
    exact polyOfB_eval 128 _ hdeg hc
  have hsum_xts : toXTS (polyOfB 128 (mod2Digits 7 (a + baseB))) =
      xtsAlpha ^ (2 ^ 64) - xtsAlpha := by
    rw [toXTS_polyOfB_mod2Digits, hsum_poly, map_add, h64_eq, toXTS_polyOfB_baseB]
    have hneg : -xtsAlpha = xtsAlpha :=
      eq_of_sub_eq_zero (by linear_combination -add_self_xtsField xtsAlpha)
    rw [sub_eq_add_neg, hneg]
  set invB := bitsToBTree 7 0x9e4af928ddbc838a41a8cafd2c95b018
  have hinvB : IsBinB invB := isBinB_bitsToBTree 0x9e4af928ddbc838a41a8cafd2c95b018
  have hmul := (gf128MulB_spec (isBinB_mod2Digits (a + baseB)) hinvB).2
  have hinv : gf128MulB (mod2Digits 7 (a + baseB)) invB = 1 := by
    simpa [a, invB, forceNat_eq] using gf128Frob64_inv_eq
  rw [hinv, toXTS_polyOfB_one, hsum_xts] at hmul
  exact IsUnit.of_mul_eq_one _ hmul.symm

private lemma dvd_of_two_pow_sub_one_dvd {a b : ℕ} (ha : 0 < a)
    (h : 2 ^ a - 1 ∣ 2 ^ b - 1) : a ∣ b := by
  have h2a : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have h2b : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hpow_mod : 2 ^ a % (2 ^ a - 1) = 1 % (2 ^ a - 1) := by
    have hstep : (2 ^ a - 1 + 1) % (2 ^ a - 1) = 1 % (2 ^ a - 1) := Nat.add_mod_left _ _
    rwa [Nat.sub_add_cancel h2a] at hstep
  have hbm : 2 ^ b % (2 ^ a - 1) = 2 ^ (b % a) % (2 ^ a - 1) := by
    conv_lhs => rw [← Nat.div_add_mod b a, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod, hpow_mod, ← Nat.pow_mod, one_pow,
      Nat.mod_mul_mod, one_mul, Nat.mod_mod]
  have h1 : (2 ^ b - 1) % (2 ^ a - 1) = 0 := Nat.mod_eq_zero_of_dvd h
  have h2bm : 2 ^ b % (2 ^ a - 1) = 1 % (2 ^ a - 1) := by
    have hstep : (2 ^ b - 1 + 1) % (2 ^ a - 1) = 1 % (2 ^ a - 1) := by
      rw [Nat.add_mod, h1, zero_add, Nat.mod_mod]
    rwa [Nat.sub_add_cancel h2b] at hstep
  have hr1 : 2 ^ (b % a) % (2 ^ a - 1) = 1 % (2 ^ a - 1) := by rw [← hbm, h2bm]
  have hmod_lt : b % a < a := Nat.mod_lt b ha
  have hlt : 2 ^ (b % a) < 2 ^ a := Nat.pow_lt_pow_right (by omega) hmod_lt
  have hrem0 : b % a = 0 := by
    by_contra hne
    have hge2 : 2 ≤ 2 ^ (b % a) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (b % a) := Nat.pow_le_pow_right (by omega) (by omega)
    have ha2 : 2 ≤ 2 ^ a - 1 := by
      have : 2 ≤ a := by omega
      have : 4 ≤ 2 ^ a := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) this
      omega
    rcases lt_or_eq_of_le (show 2 ^ (b % a) ≤ 2 ^ a - 1 by omega) with hstrict | heq
    · rw [Nat.mod_eq_of_lt hstrict, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ a - 1)] at hr1
      omega
    · rw [heq, Nat.mod_self, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ a - 1)] at hr1
      omega
  exact Nat.dvd_of_mod_eq_zero hrem0

private lemma add_pow_two_pow_charTwo {R : Type*} [CommRing R] [CharP R 2] (m : ℕ) :
    ∀ x y : R, (x + y) ^ (2 ^ m) = x ^ (2 ^ m) + y ^ (2 ^ m) := by
  induction m with
  | zero => intro x y; simp
  | succ m ih =>
    intro x y
    rw [pow_succ', pow_mul, pow_mul, pow_mul, add_pow_char, ih]

/-- **Irreducibility of `xtsPoly`** (`x^{128} + x^7 + x^2 + x + 1 ∈ 𝔽_2[x]`), proved
unconditionally under standard Lean axioms via Rabin's irreducibility criterion. -/
theorem irreducible_xtsPoly : Irreducible xtsPoly := by
  have hdeg_pos : 0 < xtsPoly.natDegree := by rw [natDegree_xtsPoly]; omega
  obtain ⟨g, hg_irr, hg_dvd⟩ := Polynomial.exists_irreducible_of_natDegree_pos hdeg_pos
  have : Fact (Irreducible g) := ⟨hg_irr⟩
  let K := AdjoinRoot g
  let β : K := AdjoinRoot.root g
  have hg_ne : g ≠ 0 := hg_irr.ne_zero
  have hg_deg_pos : 0 < g.natDegree := by
    by_contra h0
    have hd0 : g.natDegree = 0 := by omega
    have hu : IsUnit g := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
      exact Polynomial.isUnit_C.mpr
        (IsUnit.mk0 _ (fun hc => hg_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, hc,
          map_zero])))
    exact hg_irr.not_isUnit hu
  have hroot_g : xtsPoly.eval₂ (AdjoinRoot.of g) β = 0 := by
    rcases hg_dvd with ⟨q, hq⟩
    have ha : Polynomial.aeval β xtsPoly = 0 := by
      rw [hq, map_mul, AdjoinRoot.aeval_eq g, AdjoinRoot.mk_self, zero_mul]
    rw [Polynomial.aeval_def] at ha
    exact ha
  let φ : XTSField →+* K := AdjoinRoot.lift (AdjoinRoot.of g) β hroot_g
  have hφ_alpha : φ xtsAlpha = β := AdjoinRoot.lift_root hroot_g
  have hβ_frob128 : β ^ (2 ^ 128) = β := by
    have h := congrArg φ xtsAlpha_pow_two_pow_128
    simpa [map_pow, hφ_alpha] using h
  have hK_char : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
  have hK_all : ∀ y : K, y ^ (2 ^ 128) = y := by
    intro y
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, add_pow_two_pow_charTwo 128, hp, hq]
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
        mul_pow]
      have hc : (AdjoinRoot.of g c) ^ (2 ^ 128) = AdjoinRoot.of g c := by
        have h01 : c = 0 ∨ c = 1 := by revert c; decide
        rcases h01 with rfl | rfl
        · simp
        · simp
      have hβn : (β ^ n) ^ (2 ^ 128) = β ^ n := by
        rw [← pow_mul, mul_comm, pow_mul, hβ_frob128]
      change (AdjoinRoot.of g c) ^ (2 ^ 128) * (β ^ n) ^ (2 ^ 128) = AdjoinRoot.of g c * β ^ n
      rw [hc, hβn]
  let pbK := AdjoinRoot.powerBasis hg_ne
  have : Module.Finite (ZMod 2) K := pbK.finite
  have hcardK : Nat.card K = 2 ^ g.natDegree := by
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := K)
    rw [pbK.finrank, Nat.card_zmod] at h1
    exact h1
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hcardK]; positivity)
  let _ : Fintype K := Fintype.ofFinite K
  have hfcardK : Fintype.card K = 2 ^ g.natDegree := by
    rw [← Nat.card_eq_fintype_card, hcardK]
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf ζ = 2 ^ g.natDegree - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hζ, Nat.card_eq_fintype_card,
      Fintype.card_units, hfcardK]
  have hζ_pow : ζ ^ (2 ^ 128 - 1) = 1 := by
    apply Units.ext
    have hy := hK_all (ζ : K)
    have hne : (ζ : K) ≠ 0 := ζ.ne_zero
    have hmul : (ζ : K) ^ (2 ^ 128 - 1) * (ζ : K) = 1 * (ζ : K) := by
      rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow, one_mul]
      exact hy
    simpa [Units.val_pow_eq_pow_val] using mul_right_cancel₀ hne hmul
  have hdvd_pow : 2 ^ g.natDegree - 1 ∣ 2 ^ 128 - 1 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hζ_pow
  have hdvd_128 : g.natDegree ∣ 128 := dvd_of_two_pow_sub_one_dvd hg_deg_pos hdvd_pow
  have hdeg_eq : g.natDegree = 128 := by
    by_contra hne128
    have hdvd_64 : g.natDegree ∣ 64 := by
      rw [show (128 : ℕ) = 2 ^ 7 by norm_num, Nat.dvd_prime_pow Nat.prime_two] at hdvd_128
      rcases hdvd_128 with ⟨k, hk_le, hk_eq⟩
      have hk_lt : k ≤ 6 := by
        by_contra hk7
        have : k = 7 := by omega
        subst this
        exact hne128 (by norm_num [hk_eq])
      rw [hk_eq, show (64 : ℕ) = 2 ^ 6 by norm_num]
      exact Nat.pow_dvd_pow 2 hk_lt
    have hβ_frob64 : β ^ (2 ^ 64) = β := by
      by_cases hβ0 : β = 0
      · rw [hβ0, zero_pow (by positivity)]
      · have hcard_sub : β ^ (2 ^ g.natDegree - 1) = 1 := by
          rw [← hfcardK]
          exact FiniteField.pow_card_sub_one_eq_one β hβ0
        have hdvd64 : 2 ^ g.natDegree - 1 ∣ 2 ^ 64 - 1 := by
          rcases hdvd_64 with ⟨m, hm⟩
          rw [hm, pow_mul]
          simpa using Nat.sub_dvd_pow_sub_pow (2 ^ g.natDegree) 1 m
        rcases hdvd64 with ⟨t, ht⟩
        have hpow64 : β ^ (2 ^ 64 - 1) = 1 := by
          rw [ht, pow_mul, hcard_sub, one_pow]
        calc β ^ (2 ^ 64) = β ^ (2 ^ 64 - 1) * β := by
              rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow]
          _ = β := by rw [hpow64, one_mul]
    obtain ⟨u, hu⟩ := isUnit_xtsAlpha_frob64_sub.exists_right_inv
    have hunit := congrArg φ hu
    simp only [map_mul, map_sub, map_pow, map_one, hφ_alpha, hβ_frob64, sub_self, zero_mul] at hunit
    exact zero_ne_one hunit
  rcases hg_dvd with ⟨q, hq⟩
  have hq_ne : q ≠ 0 := by
    intro hq0; rw [hq0, mul_zero] at hq; exact xtsPoly_ne_zero hq
  have hq_deg : q.natDegree = 0 := by
    have hsum := Polynomial.natDegree_mul hg_ne hq_ne
    rw [← hq, natDegree_xtsPoly, hdeg_eq] at hsum
    omega
  have hq_unit : IsUnit q := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg]
    exact Polynomial.isUnit_C.mpr
      (IsUnit.mk0 _ (fun hc => hq_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg, hc,
        map_zero])))
  rw [hq]
  exact (associated_mul_unit_right g q hq_unit).irreducible hg_irr

/-- `XTSField` is isomorphic as a `ZMod 2`-algebra to Mathlib's canonical `GaloisField 2 128`. -/
noncomputable def xtsFieldAlgEquivGaloisField : XTSField ≃ₐ[ZMod 2] GaloisField 2 128 := by
  have : Fact (Irreducible xtsPoly) := ⟨irreducible_xtsPoly⟩
  exact GaloisField.algEquivGaloisField (p := 2) (n := 128) card_xtsField

/-! ### Primitivity of `xtsAlpha`: multiplicative order `2^{128} - 1` -/

private def natPowModAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc, m => acc % m
  | fuel + 1, base, e, acc, m =>
    if e = 0 then acc % m
    else
      let acc' := if e % 2 = 1 then (acc * base) % m else acc
      natPowModAux fuel ((base * base) % m) (e / 2) acc' m

private def natPowMod (a e m : ℕ) : ℕ :=
  natPowModAux 48 (a % m) e 1 m

private lemma natPowModAux_cast (m : ℕ) (fuel : ℕ) :
    ∀ (base e acc : ℕ), e < 2 ^ fuel →
      ((natPowModAux fuel base e acc m : ℕ) : ZMod m) = (acc : ZMod m) * (base : ZMod m) ^ e := by
  induction fuel with
  | zero =>
    intro base e acc he
    have : e = 0 := by omega
    subst this
    simp [natPowModAux, ZMod.natCast_mod]
  | succ fuel ih =>
    intro base e acc he
    simp only [natPowModAux]
    by_cases h0 : e = 0
    · subst h0; simp [ZMod.natCast_mod]
    · simp only [h0, ↓reduceIte]
      have hhalf : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      rw [ih _ _ _ hhalf, ZMod.natCast_mod, Nat.cast_mul, ← sq, ← pow_mul]
      by_cases hmod : e % 2 = 1
      · simp only [hmod, ↓reduceIte, ZMod.natCast_mod, Nat.cast_mul]
        rw [mul_assoc, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
      · simp only [hmod, ↓reduceIte]
        rw [show 2 * (e / 2) = e by omega]

private lemma natPowModAux_lt (m : ℕ) (hm : 0 < m) (fuel : ℕ) :
    ∀ base e acc : ℕ, natPowModAux fuel base e acc m < m := by
  induction fuel with
  | zero => intro _ _ acc; exact Nat.mod_lt _ hm
  | succ fuel ih =>
    intro base e acc
    simp only [natPowModAux]
    by_cases h0 : e = 0
    · simp [h0, Nat.mod_lt _ hm]
    · simp only [h0, ↓reduceIte]
      exact ih _ _ _

private lemma exists_mem_dvd_of_prime_dvd_list_prod {q : ℕ} (hq : q.Prime) :
    ∀ (fs : List ℕ), q ∣ fs.prod → ∃ r ∈ fs, q ∣ r := by
  intro fs
  induction fs with
  | nil =>
    intro h
    have hle := Nat.le_of_dvd Nat.zero_lt_one h
    have h2 := hq.two_le
    omega
  | cons a l ih =>
    intro h
    rw [List.prod_cons] at h
    rcases hq.dvd_mul.mp h with ha | hl
    · exact ⟨a, List.mem_cons_self, ha⟩
    · obtain ⟨r, hr, hqr⟩ := ih hl
      exact ⟨r, List.mem_cons_of_mem a hr, hqr⟩

private lemma prime_of_lucas (p a : ℕ) (fs : List ℕ)
    (hp2 : 2 ≤ p)
    (hp_lt : p < 2 ^ 48)
    (hprod : (p - 1) ∣ fs.prod)
    (hfs_prime : ∀ q ∈ fs, q.Prime)
    (hpow1 : natPowMod a (p - 1) p = 1)
    (hpow_ne : ∀ q ∈ fs, natPowMod a ((p - 1) / q) p ≠ 1) :
    p.Prime := by
  have : NeZero p := ⟨by omega⟩
  have : Fact (1 < p) := ⟨by omega⟩
  apply lucas_primality p (a : ZMod p)
  · have hcast := natPowModAux_cast p 48 (a % p) (p - 1) 1 (by omega)
    simp only [Nat.cast_one, one_mul, ZMod.natCast_mod] at hcast
    rw [← hcast]
    change ((natPowMod a (p - 1) p : ℕ) : ZMod p) = 1
    rw [hpow1, Nat.cast_one]
  · intro q hq hqdvd
    have hq_mem : q ∈ fs := by
      obtain ⟨r, hr_mem, hqr⟩ := exists_mem_dvd_of_prime_dvd_list_prod hq fs (hqdvd.trans hprod)
      have : q = r := (Nat.prime_dvd_prime_iff_eq hq (hfs_prime r hr_mem)).mp hqr
      simpa [this] using hr_mem
    have hne := hpow_ne q hq_mem
    intro heq
    have hcast := natPowModAux_cast p 48 (a % p) ((p - 1) / q) 1
      ((Nat.div_le_self _ _).trans_lt (by omega))
    simp only [Nat.cast_one, one_mul, ZMod.natCast_mod] at hcast
    rw [← hcast] at heq
    have hlt : natPowMod a ((p - 1) / q) p < p := natPowModAux_lt p (by omega) 48 _ _ _
    have hval := congrArg ZMod.val heq
    change (natPowMod a ((p - 1) / q) p : ZMod p).val = (1 : ZMod p).val at hval
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_one] at hval
    exact hne hval

private lemma prime_65537 : Nat.Prime 65537 :=
  prime_of_lucas 65537 3 (List.replicate 16 2) (by omega) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_replicate] at hq; rw [hq.2]; norm_num)
    (by decide) (by intro q hq; simp only [List.mem_replicate] at hq; rw [hq.2]; decide)

private lemma prime_274177 : Nat.Prime 274177 :=
  prime_of_lucas 274177 5 (List.replicate 8 2 ++ [3, 3, 7, 17]) (by omega) (by norm_num) (by decide)
    (by
      intro q hq
      simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      rcases hq with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl <;> norm_num)
    (by decide)
    (by
      intro q hq
      simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      rcases hq with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl <;> decide)

private lemma prime_17449 : Nat.Prime 17449 :=
  prime_of_lucas 17449 14 [2, 2, 2, 3, 727] (by omega) (by norm_num) (by decide)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by decide)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide)

private lemma prime_6700417 : Nat.Prime 6700417 :=
  prime_of_lucas 6700417 5 (List.replicate 7 2 ++ [3, 17449]) (by omega) (by norm_num) (by decide)
    (by
      intro q hq
      simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      rcases hq with ⟨_, rfl⟩ | rfl | rfl
      · norm_num
      · norm_num
      · exact prime_17449)
    (by decide)
    (by
      intro q hq
      simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      rcases hq with ⟨_, rfl⟩ | rfl | rfl <;> decide)

private lemma prime_16657 : Nat.Prime 16657 :=
  prime_of_lucas 16657 5 [2, 2, 2, 2, 3, 347] (by omega) (by norm_num) (by decide)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by decide)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

private lemma prime_166571 : Nat.Prime 166571 :=
  prime_of_lucas 166571 2 [2, 5, 16657] (by omega) (by norm_num) (by decide)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · norm_num
      · norm_num
      · exact prime_16657)
    (by decide)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> decide)

private lemma prime_2998279 : Nat.Prime 2998279 :=
  prime_of_lucas 2998279 3 [2, 3, 3, 166571] (by omega) (by norm_num) (by decide)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · exact prime_166571)
    (by decide)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> decide)

private lemma prime_67280421310721 : Nat.Prime 67280421310721 :=
  prime_of_lucas 67280421310721 3 (List.replicate 8 2 ++ [5, 47, 373, 2998279]) (by omega)
    (by norm_num) (by decide)
    (by
      intro q hq
      simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      rcases hq with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact prime_2998279)
    (by decide)
    (by
      intro q hq
      simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      rcases hq with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl <;> decide)

private def mersenne128Primes : List ℕ :=
  [3, 5, 17, 257, 641, 65537, 274177, 6700417, 67280421310721]

private lemma mersenne128Primes_prod : mersenne128Primes.prod = 2 ^ 128 - 1 := by decide

private lemma mersenne128Primes_prime : ∀ p ∈ mersenne128Primes, p.Prime := by
  intro p hp
  simp only [mersenne128Primes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_65537
  · exact prime_274177
  · exact prime_6700417
  · exact prime_67280421310721

private lemma gf128PowB_mersenne_ne_one :
    ∀ p ∈ mersenne128Primes, gf128PowB baseB ((2 ^ 128 - 1) / p) ≠ 1 := by
  intro p hp
  simp only [mersenne128Primes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **Primitivity of `xtsAlpha` in `𝔽_{2^{128}}ˣ`**:
`α = [x]` has full multiplicative order `2^{128} - 1`. -/
theorem orderOf_xtsAlpha : orderOf xtsAlpha = 2 ^ 128 - 1 := by
  have : Fact (Irreducible xtsPoly) := ⟨irreducible_xtsPoly⟩
  have : Finite XTSField := Nat.finite_of_card_ne_zero (by rw [card_xtsField]; positivity)
  let _ : Fintype XTSField := Fintype.ofFinite XTSField
  have hcard : Fintype.card XTSField = 2 ^ 128 := by
    rw [← Nat.card_eq_fintype_card, card_xtsField]
  have hpow : xtsAlpha ^ (2 ^ 128 - 1) = 1 := by
    rw [← hcard]
    exact FiniteField.pow_card_sub_one_eq_one xtsAlpha xtsAlpha_ne_zero
  apply orderOf_eq_of_pow_and_pow_div_prime hpow
  intro p hp hpdvd
  have hp_mem : p ∈ mersenne128Primes := by
    rw [← mersenne128Primes_prod] at hpdvd
    obtain ⟨r, hr_mem, hpr⟩ := exists_mem_dvd_of_prime_dvd_list_prod hp mersenne128Primes hpdvd
    have : p = r := (Nat.prime_dvd_prime_iff_eq hp (mersenne128Primes_prime r hr_mem)).mp hpr
    simpa [this] using hr_mem
  have hlt : (2 ^ 128 - 1) / p < 2 ^ 128 := (Nat.div_le_self _ _).trans_lt (by omega)
  obtain ⟨hbin, heval⟩ := gf128PowB_spec isBinB_baseB hlt
  rw [toXTS_polyOfB_baseB] at heval
  intro heq
  rw [← heval] at heq
  exact gf128PowB_mersenne_ne_one p hp_mem (eq_one_of_toXTS_polyOfB_eq_one hbin heq)

/-- Distinct exponents `< 2^{128} - 1` give distinct powers of `xtsAlpha`. -/
theorem xtsAlpha_pow_ne_of_lt {i j : ℕ} (hi : i < 2 ^ 128 - 1) (hj : j < 2 ^ 128 - 1)
    (hij : i ≠ j) : xtsAlpha ^ i ≠ xtsAlpha ^ j := by
  have : Fact (Irreducible xtsPoly) := ⟨irreducible_xtsPoly⟩
  intro heq
  wlog hlt : i < j generalizing i j
  · exact this hj hi hij.symm heq.symm (by omega)
  have hdiff : xtsAlpha ^ (j - i) = 1 := by
    have hmul : xtsAlpha ^ i * xtsAlpha ^ (j - i) = xtsAlpha ^ i * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), mul_one, heq]
    exact mul_left_cancel₀ (pow_ne_zero i xtsAlpha_ne_zero) hmul
  have hdvd : orderOf xtsAlpha ∣ j - i := orderOf_dvd_of_pow_eq_one hdiff
  rw [orderOf_xtsAlpha] at hdvd
  have hle := Nat.le_of_dvd (by omega) hdvd
  omega

/-- For `1 ≤ j < 2^{128} - 1`, `xtsAlpha ^ j ≠ 1`. -/
theorem xtsAlpha_pow_ne_one_of_pos {j : ℕ} (hpos : 1 ≤ j) (hj : j < 2 ^ 128 - 1) :
    xtsAlpha ^ j ≠ 1 := by
  have h0 : 0 < 2 ^ 128 - 1 := by norm_num
  simpa [pow_zero] using xtsAlpha_pow_ne_of_lt hj h0 (by omega)

end Papers.arxiv_2502_18631
