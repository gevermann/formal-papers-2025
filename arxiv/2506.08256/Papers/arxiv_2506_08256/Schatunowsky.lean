module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hala King, Victor Pambuccian, "Generalized
   Schatunowsky theorem in a weak arithmetic", arXiv:2506.08256,
   https://arxiv.org/abs/2506.08256. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2506_08256.Language

import Mathlib.Data.Nat.Prime.Basic

/-!
# Generalized Schatunowsky Theorems in Weak Arithmetics (`Σ` and `Σ'`)

This module proves the two main theorems of Section 4 of `arXiv:2506.08256`:

* **Theorem 4.1 (`theorem_4_1`)**: `Σ ⊨ᵇ GSʷ`, i.e. every model of `Σ = PA⁻ ∪ {A16, A17, A18, A19}`
  satisfies the weak generalized Schatunowsky sentence (for every prime `p`, there is an upper
  bound `n` above which no element is `p`-good). For `p ≥ 7̄`, the explicit bound is
  `n = S(S(S(p)))² + 1`.
* **Theorem 4.2 (`theorem_4_2`)**: `Σ' ⊨ᵇ GSˢ`, i.e. every model of `Σ' = Σ ∪ {A20, A21}` satisfies
  the strong generalized Schatunowsky sentence (for every prime `p`, there exists a largest
  `p`-good element: `105` for `p ∈ {2, 3}`, `154` for `p = 5`, `286` for `p = 7`, and
  `S(p) · k_p` for `p > 7`).

## Main results

* `Papers.arxiv_2506_08256.theorem_4_1`: `theorySigma ⊨ᵇ gsWeak`.
* `Papers.arxiv_2506_08256.theorem_4_2`: `theorySigmaPrime ⊨ᵇ gsStrong`.
-/

public section

namespace Papers.arxiv_2506_08256

open FirstOrder FirstOrder.Language

section PAMinusLemmas

variable {M : Type*} [arithmeticLang.Structure M] [M ⊨ paMinus]

/-- Discreteness of `PA⁻`: `x < y` implies `x + 1 ≤ y`. -/
theorem pa_add_one_le_of_lt {x y : M} (h : aLT x y) : aLE (aAdd x aOne) y := by
  obtain ⟨z, hz⟩ := pa_exists_add_of_lt h
  have hzpos : aLT aZero z := by
    rcases aLE_iff.1 (pa_zero_le z) with hpos | h0
    · exact hpos
    · rw [← h0, pa_add_zero] at hz
      exact False.elim (pa_ne_of_lt h hz)
  have h1z : aLE aOne z := pa_one_le_of_pos hzpos
  rw [← hz]
  exact pa_add_le_add_left h1z x

/-- `x + 1 ≤ y` implies `x < y` in `PA⁻`. -/
theorem pa_lt_of_add_one_le {x y : M} (h : aLE (aAdd x aOne) y) : aLT x y := by
  have hx : aLT x (aAdd x aOne) := by
    have h1 := pa_add_lt_add_left (M := M) pa_zero_lt_one x
    rwa [pa_add_zero] at h1
  exact pa_lt_of_lt_of_le hx h

/-- Numerals satisfy `(n + 1)̄ = n̄ + 1` in `PA⁻`. -/
theorem pa_aNum_succ (n : ℕ) : aNum (M := M) (n + 1) = aAdd (aNum n) aOne := by
  cases n with
  | zero =>
    rw [aNum_zero, aNum_one, pa_zero_add]
  | succ k =>
    exact aNum_add_two k

/-- Numerals preserve addition in `PA⁻`. -/
theorem pa_aNum_add (m n : ℕ) : aNum (M := M) (m + n) = aAdd (aNum m) (aNum n) := by
  induction n with
  | zero =>
    rw [Nat.add_zero, aNum_zero, pa_add_zero]
  | succ k ih =>
    rw [← Nat.add_assoc, pa_aNum_succ, ih, pa_aNum_succ, pa_add_assoc]

/-- Numerals preserve multiplication in `PA⁻`. -/
theorem pa_aNum_mul (m n : ℕ) : aNum (M := M) (m * n) = aMul (aNum m) (aNum n) := by
  induction n with
  | zero =>
    rw [Nat.mul_zero, aNum_zero, pa_mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, pa_aNum_add, ih, pa_aNum_succ, pa_left_distrib, pa_mul_one]

/-- Numerals are strictly monotone in `PA⁻`. -/
theorem pa_aNum_strictMono {m n : ℕ} (h : m < n) : aLT (aNum (M := M) m) (aNum n) := by
  induction h with
  | refl =>
    rw [pa_aNum_succ]
    have h1 := pa_add_lt_add_left (M := M) pa_zero_lt_one (aNum m)
    rwa [pa_add_zero] at h1
  | @step k _ ih =>
    have hstep : aLT (aNum (M := M) k) (aNum (k + 1)) := by
      rw [pa_aNum_succ]
      have h1 := pa_add_lt_add_left (M := M) pa_zero_lt_one (aNum k)
      rwa [pa_add_zero] at h1
    exact pa_lt_trans ih hstep

/-- Strict order on numerals reflects `<` on `ℕ`. -/
theorem pa_aNum_lt_iff {m n : ℕ} : aLT (aNum (M := M) m) (aNum n) ↔ m < n := by
  refine ⟨fun h ↦ ?_, pa_aNum_strictMono⟩
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact hlt
  · exact False.elim (pa_lt_irrefl _ h)
  · exact False.elim (pa_lt_asymm h (pa_aNum_strictMono hgt))

/-- Non-strict order on numerals reflects `≤` on `ℕ`. -/
theorem pa_aNum_le_iff {m n : ℕ} : aLE (aNum (M := M) m) (aNum n) ↔ m ≤ n := by
  constructor
  · intro h
    by_contra hlt
    exact pa_not_lt_of_le h (pa_aNum_strictMono (Nat.lt_of_not_le hlt))
  · intro h
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact pa_le_refl _
    · exact pa_le_of_lt (pa_aNum_strictMono hlt)

/-- Numerals are injective in `PA⁻`. -/
theorem pa_aNum_inj {m n : ℕ} (h : aNum (M := M) m = aNum n) : m = n := by
  apply Nat.le_antisymm
  · exact pa_aNum_le_iff.1 (by rw [h]; exact pa_le_refl _)
  · exact pa_aNum_le_iff.1 (by rw [h]; exact pa_le_refl _)

/-- Standard numerals form an initial segment of every model of `PA⁻`. -/
theorem pa_lt_aNum_iff {n : ℕ} {x : M} :
    aLT x (aNum n) ↔ ∃ k < n, x = aNum k := by
  induction n with
  | zero =>
    constructor
    · intro h
      rw [aNum_zero] at h
      exact False.elim (pa_not_lt_of_le (pa_zero_le x) h)
    · rintro ⟨k, hk, _⟩
      omega
  | succ n ih =>
    constructor
    · intro h
      rw [pa_aNum_succ] at h
      have hle : aLE (aAdd x aOne) (aAdd (aNum n) aOne) := pa_add_one_le_of_lt h
      have hxle : aLE x (aNum n) := by
        rcases aLE_iff.1 hle with hlt | heq
        · apply pa_le_of_not_lt
          intro hgt
          exact pa_lt_asymm hlt (pa_add_lt_add_right hgt aOne)
        · exact aLE_iff.2 (Or.inr (pa_add_cancel_right heq))
      rcases aLE_iff.1 hxle with hxlt | rfl
      · obtain ⟨k, hk, rfl⟩ := ih.1 hxlt
        exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
      · exact ⟨n, Nat.lt_succ_self n, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact pa_aNum_strictMono hk

/-- Every element `≤ n̄` in a model of `PA⁻` is a standard numeral `k̄` with `k ≤ n`. -/
theorem pa_le_aNum_iff {n : ℕ} {x : M} :
    aLE x (aNum n) ↔ ∃ k ≤ n, x = aNum k := by
  constructor
  · intro h
    rcases aLE_iff.1 h with hlt | rfl
    · obtain ⟨k, hk, rfl⟩ := pa_lt_aNum_iff.1 hlt
      exact ⟨k, Nat.le_of_lt hk, rfl⟩
    · exact ⟨n, le_rfl, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact pa_aNum_le_iff.2 hk

/-- Every divisor of a positive element in `PA⁻` is at most that element. -/
theorem pa_dvd_le {x y : M} (hy : aLT aZero y) (h : aDvd x y) : aLE x y := by
  obtain ⟨z, rfl⟩ := aDvd_iff.1 h
  have hz : aLT aZero z := by
    rcases aLE_iff.1 (pa_zero_le z) with hpos | h0
    · exact hpos
    · rw [← h0, pa_mul_zero] at hy
      exact False.elim (pa_lt_irrefl aZero hy)
  have h1z : aLE aOne z := pa_one_le_of_pos hz
  have hmul := pa_mul_le_mul_left (x := aOne) (y := z) (z := x) h1z
  rwa [pa_mul_one] at hmul

/-- Divisibility among positive standard numerals agrees with divisibility in `ℕ`. -/
theorem pa_aNum_dvd_aNum_iff {m n : ℕ} (hn : 0 < n) :
    aDvd (aNum (M := M) m) (aNum n) ↔ m ∣ n := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := aDvd_iff.1 h
    have hn0 : aLT (aZero : M) (aNum n) := by
      rw [← aNum_zero]
      exact pa_aNum_strictMono hn
    have hz_dvd : aDvd z (aNum n) := aDvd_iff.2 ⟨aNum m, by rw [pa_mul_comm]; exact hz⟩
    have hz_le : aLE z (aNum n) := pa_dvd_le hn0 hz_dvd
    obtain ⟨k, _, rfl⟩ := pa_le_aNum_iff.1 hz_le
    rw [← pa_aNum_mul] at hz
    exact ⟨k, (pa_aNum_inj hz).symm⟩
  · rintro ⟨k, rfl⟩
    exact aDvd_iff.2 ⟨aNum k, (pa_aNum_mul m k).symm⟩

/-- Every prime (`π₂`) satisfies `1 < p`. -/
theorem pa_one_lt_of_pi2 {p : M} (hp : aPi2 p) : aLT aOne p :=
  (aPi1_iff.1 (pa_pi1_of_pi2 hp) aOne p).1

/-- Every prime (`π₂`) satisfies `0 < p`. -/
theorem pa_pos_of_pi2 {p : M} (hp : aPi2 p) : aLT aZero p :=
  pa_lt_trans pa_zero_lt_one (pa_one_lt_of_pi2 hp)

/-- Every prime (`π₂`) satisfies `2̄ ≤ p`. -/
theorem pa_two_le_of_pi2 {p : M} (hp : aPi2 p) : aLE (aNum 2) p := by
  have h := pa_add_one_le_of_lt (pa_one_lt_of_pi2 hp)
  have h2 : aAdd (aOne : M) aOne = aNum 2 := by
    rw [aNum_add_two 0, aNum_one]
  rwa [h2] at h

omit [M ⊨ paMinus] in
/-- Euclid's lemma for `π₂`: if `p ∣ a · b`, then `p ∣ a` or `p ∣ b`. -/
theorem pa_pi2_dvd_mul {p a b : M} (hp : aPi2 p) (h : aDvd p (aMul a b)) :
    aDvd p a ∨ aDvd p b := by
  obtain ⟨c, hc⟩ := aDvd_iff.1 h
  obtain ⟨d, _, hd⟩ := aPi2_iff.1 hp a b c
  rcases hd hc with hda | hdb
  · exact Or.inl (aDvd_iff.2 ⟨d, hda⟩)
  · exact Or.inr (aDvd_iff.2 ⟨d, hdb⟩)

/-- Squares of primes are not prime. -/
theorem pa_not_pi2_sq {p : M} (hp : aPi2 p) : ¬aPi2 (aMul p p) := by
  intro hsq
  have h1 := (aPi1_iff.1 (pa_pi1_of_pi2 hsq) p p).2 rfl
  rcases h1 with hp1 | hp1
  · exact pa_ne_of_lt (pa_one_lt_of_pi2 hp) hp1.symm
  · exact pa_ne_of_lt (pa_one_lt_of_pi2 hp) hp1.symm

/-- If a prime divides another prime, they are equal. -/
theorem pa_eq_of_pi2_dvd_pi2 {p q : M} (hp : aPi2 p) (hq : aPi2 q) (h : aDvd p q) : p = q := by
  obtain ⟨z, hz⟩ := aDvd_iff.1 h
  rcases (aPi1_iff.1 (pa_pi1_of_pi2 hq) p z).2 hz.symm with hp1 | hz1
  · exact False.elim (pa_ne_of_lt (pa_one_lt_of_pi2 hp) hp1.symm)
  · rw [hz1, pa_mul_one] at hz
    exact hz

/-- Distinct primes dividing `m` have their product dividing `m`. -/
theorem pa_mul_dvd_of_pi2_ne {p q m : M} (hp : aPi2 p) (hq : aPi2 q) (hne : p ≠ q)
    (hpm : aDvd p m) (hqm : aDvd q m) : aDvd (aMul p q) m := by
  obtain ⟨c, rfl⟩ := aDvd_iff.1 hpm
  rcases pa_pi2_dvd_mul hq hqm with hqp | hqc
  · exact False.elim (hne (pa_eq_of_pi2_dvd_pi2 hq hp hqp).symm)
  · obtain ⟨e, rfl⟩ := aDvd_iff.1 hqc
    exact aDvd_iff.2 ⟨e, by rw [pa_mul_assoc]⟩

/-- Three pairwise distinct primes dividing `m` have their product dividing `m`. -/
theorem pa_mul3_dvd_of_pi2_distinct {p q r m : M} (hp : aPi2 p) (hq : aPi2 q) (hr : aPi2 r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hpm : aDvd p m) (hqm : aDvd q m) (hrm : aDvd r m) : aDvd (aMul (aMul p q) r) m := by
  obtain ⟨c, rfl⟩ := aDvd_iff.1 (pa_mul_dvd_of_pi2_ne hp hq hpq hpm hqm)
  rcases pa_pi2_dvd_mul hr hrm with hrpq | hrc
  · rcases pa_pi2_dvd_mul hr hrpq with hrp | hrq
    · exact False.elim (hpr (pa_eq_of_pi2_dvd_pi2 hr hp hrp).symm)
    · exact False.elim (hqr (pa_eq_of_pi2_dvd_pi2 hr hq hrq).symm)
  · obtain ⟨e, rfl⟩ := aDvd_iff.1 hrc
    exact aDvd_iff.2 ⟨e, by rw [pa_mul_assoc]⟩

/-- Transitivity of divisibility in `PA⁻`. -/
theorem pa_dvd_trans {a b c : M} (hab : aDvd a b) (hbc : aDvd b c) : aDvd a c := by
  obtain ⟨x, rfl⟩ := aDvd_iff.1 hab
  obtain ⟨y, rfl⟩ := aDvd_iff.1 hbc
  exact aDvd_iff.2 ⟨aMul x y, by rw [pa_mul_assoc]⟩

/-- **Coprimality of `s²` and `v` (Section 4, proof of Theorem 4.1)**: if `s` is prime and `s ∤ v`,
then `s²` and `v` are relatively prime. -/
theorem pa_coprime_sq_of_not_dvd {s v : M} (hs : aPi2 s) (hndvd : ¬aDvd s v) :
    aCoprime (aMul s s) v := by
  rw [aCoprime_iff]
  intro d ⟨hds, hdv⟩
  obtain ⟨y, hdy⟩ := aDvd_iff.1 hds
  rcases pa_pi2_dvd_mul hs (aDvd_iff.2 ⟨s, hdy.symm⟩) with hsd | hsy
  · exact False.elim (hndvd (pa_dvd_trans hsd hdv))
  · obtain ⟨t, rfl⟩ := aDvd_iff.1 hsy
    have hmul : aMul s (aMul d t) = aMul s s := by
      calc
        aMul s (aMul d t) = aMul d (aMul s t) := by
          rw [← pa_mul_assoc, pa_mul_comm s d, pa_mul_assoc]
        _ = aMul s s := hdy
    have hdt : aMul d t = s := pa_mul_cancel_left (pa_pos_of_pi2 hs) hmul
    rcases (aPi1_iff.1 (pa_pi1_of_pi2 hs) d t).2 hdt.symm with hd1 | ht1
    · exact hd1
    · rw [ht1, pa_mul_one] at hdt
      rw [hdt] at hdv
      exact False.elim (hndvd hdv)

/-- Any prime `u < s` is relatively prime to `s²`. -/
theorem pa_coprime_of_pi2_lt_sq {u s : M} (hu : aPi2 u) (hs : aPi2 s) (hlt : aLT u s) :
    aCoprime u (aMul s s) := by
  rw [aCoprime_iff]
  intro d ⟨hdu, hds⟩
  obtain ⟨e, hde⟩ := aDvd_iff.1 hdu
  rcases (aPi1_iff.1 (pa_pi1_of_pi2 hu) d e).2 hde.symm with hd1 | he1
  · exact hd1
  · rw [he1, pa_mul_one] at hde
    rw [hde] at hds
    rcases pa_pi2_dvd_mul hu hds with hus | hus
    · exact False.elim (pa_ne_of_lt hlt (pa_eq_of_pi2_dvd_pi2 hu hs hus))
    · exact False.elim (pa_ne_of_lt hlt (pa_eq_of_pi2_dvd_pi2 hu hs hus))

/-- If `s` is a prime with `p < s`, `s² < m`, and `s ∤ m`, then `s²` witnesses that `m` is not
`p`-good. -/
theorem pa_notPGoodWitness_of_sq {p m s : M} (hs : aPi2 s) (hps : aLT p s)
    (hsq : aLT (aMul s s) m) (hndvd : ¬aDvd s m) : aNotPGoodWitness p m := by
  rw [aNotPGoodWitness_iff]
  refine ⟨aMul s s, pa_coprime_sq_of_not_dvd hs hndvd, hsq, ?_, ?_, pa_not_pi2_sq hs⟩
  · have h1s := pa_one_lt_of_pi2 hs
    have hmul := pa_mul_lt_mul_right (pa_pos_of_pi2 hs) h1s
    rw [pa_one_mul] at hmul
    exact pa_lt_trans h1s hmul
  · intro u ⟨hup, hu⟩
    exact pa_coprime_of_pi2_lt_sq hu hs (pa_lt_of_le_of_lt hup hps)

/-- Antitonicity of `aNotPGoodWitness` in `p`: if `p ≤ p'` and `m` is not `p'`-good, then `m`
is not `p`-good. -/
theorem pa_notPGoodWitness_mono {p p' m : M} (hpp' : aLE p p')
    (h : aNotPGoodWitness p' m) : aNotPGoodWitness p m := by
  rw [aNotPGoodWitness_iff] at h ⊢
  obtain ⟨q, hqm, hqlt, h1q, hcop, hnpi⟩ := h
  exact ⟨q, hqm, hqlt, h1q, fun u ⟨hup, hu⟩ ↦ hcop u ⟨pa_le_trans hup hpp', hu⟩, hnpi⟩

/-- A standard numeral `k̄` with `k` not prime in `ℕ` cannot satisfy `π₂` in any model of `PA⁻`. -/
theorem pa_not_pi2_aNum_of_not_prime {k : ℕ} (hk : ¬Nat.Prime k) : ¬aPi2 (aNum (M := M) k) := by
  intro hpi
  have h1k : 1 < k := by
    have h := pa_one_lt_of_pi2 hpi
    rw [← aNum_one] at h
    exact pa_aNum_lt_iff.1 h
  have hcomp : ∃ a b, k = a * b ∧ 1 < a ∧ 1 < b := by
    by_contra h
    push Not at h
    apply hk
    rw [Nat.prime_def_lt']
    refine ⟨h1k, fun m hm2 hmk hdvd ↦ ?_⟩
    obtain ⟨b, rfl⟩ := hdvd
    have hb1 : 1 < b := by
      rcases Nat.lt_or_ge 1 b with hlt | hle
      · exact hlt
      · rcases Nat.eq_zero_or_pos b with rfl | hbpos
        · simp only [Nat.mul_zero] at hmk; omega
        · have hb_eq : b = 1 := by omega
          rw [hb_eq, Nat.mul_one] at hmk
          omega
    exact Nat.not_le_of_lt hb1 (h m b rfl (by omega))
  obtain ⟨a, b, rfl, ha, hb⟩ := hcomp
  have hab : aNum (M := M) (a * b) = aMul (aNum a) (aNum b) := pa_aNum_mul a b
  rcases (aPi1_iff.1 (pa_pi1_of_pi2 hpi) (aNum a) (aNum b)).2 hab with ha1 | hb1
  · rw [← aNum_one] at ha1
    exact Nat.ne_of_gt ha (pa_aNum_inj ha1)
  · rw [← aNum_one] at hb1
    exact Nat.ne_of_gt hb (pa_aNum_inj hb1)

private theorem nat_prime_le_17_cases {k : ℕ} (hk : Nat.Prime k) (hle : k ≤ 17) :
    k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 11 ∨ k = 13 ∨ k = 17 := by
  have hall : ∀ n ≤ 17, Nat.Prime n →
      n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 11 ∨ n = 13 ∨ n = 17 := by decide
  exact hall k hle hk

/-- Five strictly increasing primes starting at `p₀ ≥ 7̄` must have `p₄ > 17̄`. -/
theorem pa_num17_lt_of_five_primes {p₀ p₁ p₂ p₃ p₄ : M}
    (h0 : aLE (aNum 7) p₀) (hp0 : aPi2 p₀) (hp1 : aPi2 p₁) (hp2 : aPi2 p₂)
    (hp3 : aPi2 p₃) (hp4 : aPi2 p₄)
    (h01 : aLT p₀ p₁) (h12 : aLT p₁ p₂) (h23 : aLT p₂ p₃) (h34 : aLT p₃ p₄) :
    aLT (aNum 17) p₄ := by
  apply pa_lt_of_not_le
  intro hle
  obtain ⟨k₄, hk4le, rfl⟩ := pa_le_aNum_iff.1 hle
  obtain ⟨k₃, hk34, rfl⟩ := pa_lt_aNum_iff.1 h34
  obtain ⟨k₂, hk23, rfl⟩ := pa_lt_aNum_iff.1 h23
  obtain ⟨k₁, hk12, rfl⟩ := pa_lt_aNum_iff.1 h12
  obtain ⟨k₀, hk01, rfl⟩ := pa_lt_aNum_iff.1 h01
  have h7k0 : 7 ≤ k₀ := pa_aNum_le_iff.1 h0
  have hP0 : Nat.Prime k₀ := by by_contra h; exact pa_not_pi2_aNum_of_not_prime h hp0
  have hP1 : Nat.Prime k₁ := by by_contra h; exact pa_not_pi2_aNum_of_not_prime h hp1
  have hP2 : Nat.Prime k₂ := by by_contra h; exact pa_not_pi2_aNum_of_not_prime h hp2
  have hP3 : Nat.Prime k₃ := by by_contra h; exact pa_not_pi2_aNum_of_not_prime h hp3
  have hP4 : Nat.Prime k₄ := by by_contra h; exact pa_not_pi2_aNum_of_not_prime h hp4
  have c0 := nat_prime_le_17_cases hP0 (by omega)
  have c1 := nat_prime_le_17_cases hP1 (by omega)
  have c2 := nat_prime_le_17_cases hP2 (by omega)
  have c3 := nat_prime_le_17_cases hP3 (by omega)
  have c4 := nat_prime_le_17_cases hP4 hk4le
  omega

/-- Eight strictly increasing primes in `PA⁻` must end above `17̄`. -/
theorem pa_num17_lt_of_eight_primes {p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ : M}
    (hp0 : aPi2 p₀) (hp1 : aPi2 p₁) (hp2 : aPi2 p₂) (hp3 : aPi2 p₃)
    (hp4 : aPi2 p₄) (hp5 : aPi2 p₅) (hp6 : aPi2 p₆) (hp7 : aPi2 p₇)
    (h01 : aLT p₀ p₁) (h12 : aLT p₁ p₂) (h23 : aLT p₂ p₃) (h34 : aLT p₃ p₄)
    (h45 : aLT p₄ p₅) (h56 : aLT p₅ p₆) (h67 : aLT p₆ p₇) :
    aLT (aNum 17) p₇ := by
  apply pa_lt_of_not_le
  intro hle
  obtain ⟨k₇, hk7le, rfl⟩ := pa_le_aNum_iff.1 hle
  obtain ⟨k₆, hk67, rfl⟩ := pa_lt_aNum_iff.1 h67
  obtain ⟨k₅, hk56, rfl⟩ := pa_lt_aNum_iff.1 h56
  obtain ⟨k₄, hk45, rfl⟩ := pa_lt_aNum_iff.1 h45
  obtain ⟨k₃, hk34, rfl⟩ := pa_lt_aNum_iff.1 h34
  obtain ⟨k₂, hk23, rfl⟩ := pa_lt_aNum_iff.1 h23
  obtain ⟨k₁, hk12, rfl⟩ := pa_lt_aNum_iff.1 h12
  obtain ⟨k₀, hk01, rfl⟩ := pa_lt_aNum_iff.1 h01
  have hP0 : Nat.Prime k₀ := by by_contra h; exact pa_not_pi2_aNum_of_not_prime h hp0
  have hP1 : Nat.Prime k₁ := by by_contra h; exact pa_not_pi2_aNum_of_not_prime h hp1
  have hP2 : Nat.Prime k₂ := by by_contra h; exact pa_not_pi2_aNum_of_not_prime h hp2
  have hP3 : Nat.Prime k₃ := by by_contra h; exact pa_not_pi2_aNum_of_not_prime h hp3
  have hP4 : Nat.Prime k₄ := by by_contra h; exact pa_not_pi2_aNum_of_not_prime h hp4
  have hP5 : Nat.Prime k₅ := by by_contra h; exact pa_not_pi2_aNum_of_not_prime h hp5
  have hP6 : Nat.Prime k₆ := by by_contra h; exact pa_not_pi2_aNum_of_not_prime h hp6
  have hP7 : Nat.Prime k₇ := by by_contra h; exact pa_not_pi2_aNum_of_not_prime h hp7
  have c0 := nat_prime_le_17_cases hP0 (by omega)
  have c1 := nat_prime_le_17_cases hP1 (by omega)
  have c2 := nat_prime_le_17_cases hP2 (by omega)
  have c3 := nat_prime_le_17_cases hP3 (by omega)
  have c4 := nat_prime_le_17_cases hP4 (by omega)
  have c5 := nat_prime_le_17_cases hP5 (by omega)
  have c6 := nat_prime_le_17_cases hP6 (by omega)
  have c7 := nat_prime_le_17_cases hP7 hk7le
  omega

/-- If `aConsecPrime r p` and `u` is a prime with `u < p`, then `u ≤ r`. -/
theorem pa_le_of_consecPrime_of_lt {r p u : M} (hrp : aConsecPrime r p)
    (hu : aPi2 u) (hup : aLT u p) : aLE u r := by
  apply pa_le_of_not_lt
  intro hru
  exact pa_not_lt_of_le (hrp.le_of_lt_pi2 hru hu) hup

omit [M ⊨ paMinus] in
/-- If `aConsecPrime a b` and `a < u` with `u` prime, then `b ≤ u`. -/
theorem pa_le_of_consecPrime_of_gt {a b u : M} (hab : aConsecPrime a b)
    (hu : aPi2 u) (hau : aLT a u) : aLE b u :=
  hab.le_of_lt_pi2 hau hu

/-- Key inequality used in Theorem 4.2 (works for all `a < b`, even when `b = a + 1`):
if `a < b`, then `(b + 1) · a < b²`. -/
theorem pa_add_one_mul_lt_sq {a b : M} (hab : aLT a b) :
    aLT (aMul (aAdd b aOne) a) (aMul b b) := by
  have h1 : aLT (aAdd (aMul b a) a) (aAdd (aMul b a) b) := pa_add_lt_add_left hab (aMul b a)
  have h2 : aLE (aMul b (aAdd a aOne)) (aMul b b) := pa_mul_le_mul_left (pa_add_one_le_of_lt hab)
  have h3 : aMul (aAdd b aOne) a = aAdd (aMul b a) a := by
    rw [pa_right_distrib, pa_one_mul]
  have h4 : aAdd (aMul b a) b = aMul b (aAdd a aOne) := by
    rw [pa_left_distrib, pa_mul_one]
  rw [h3]
  rw [h4] at h1
  exact pa_lt_of_lt_of_le h1 h2

end PAMinusLemmas

section SigmaTheorems

variable {M : Type*} [arithmeticLang.Structure M] [M ⊨ theorySigma]

private theorem models_paMinus_of_sigma : M ⊨ paMinus :=
  Theory.Model.mono (T' := theorySigma) inferInstance paMinus_subset_theorySigma

private theorem models_ax16_of_sigma : M ⊨ ax16 :=
  Theory.realize_sentence_of_mem theorySigma ax16_mem_theorySigma

private theorem models_ax17_of_sigma : M ⊨ ax17 :=
  Theory.realize_sentence_of_mem theorySigma ax17_mem_theorySigma

private theorem models_ax18_of_sigma : M ⊨ ax18 :=
  Theory.realize_sentence_of_mem theorySigma ax18_mem_theorySigma

private theorem models_ax19_of_sigma : M ⊨ ax19 :=
  Theory.realize_sentence_of_mem theorySigma ax19_mem_theorySigma

/-- Every prime in a model of `Σ` has a consecutive successor prime `S(p)`. -/
theorem sigma_exists_succ_prime {p : M} (hp : aPi2 p) : ∃ q : M, aConsecPrime p q := by
  obtain ⟨q, hq⟩ := realize_ax16.1 models_ax16_of_sigma p
  refine ⟨q, aConsecPrime.mk hp (hq p hp).2.1 (hq p hp).1 ?_⟩
  intro u hpu hu
  exact (hq u hp).2.2 ⟨hu, hpu⟩

/-- Every prime `p > 2̄` in a model of `Σ` has a consecutive predecessor prime `P(p)`. -/
theorem sigma_exists_pred_prime {p : M} (h2p : aLT (aNum 2) p) (hp : aPi2 p) :
    ∃ q : M, aConsecPrime q p := by
  have : M ⊨ paMinus := models_paMinus_of_sigma
  obtain ⟨q, hq⟩ := realize_ax17.1 models_ax17_of_sigma p
  refine ⟨q, aConsecPrime.mk (hq p ⟨h2p, hp⟩).2.1 hp (hq p ⟨h2p, hp⟩).1 ?_⟩
  intro u hqu hu
  apply pa_le_of_not_lt
  intro hup
  exact pa_not_lt_of_le ((hq u ⟨h2p, hp⟩).2.2 ⟨hu, hup⟩) hqu

/-- Core engine for Theorem 4.1 (and Theorem 4.2): given consecutive primes `p < p₁ < p₂ < p₃`
and `m > p₃²` such that any prime successor `S(q)` of a prime `q ≥ p₃` satisfies `17̄ < S(q)`,
`m` has a composite totative coprime to all primes `≤ p`. -/
theorem sigma_notPGoodWitness_of_gt_succ3_sq {p p₁ p₂ p₃ m : M}
    (h1 : aConsecPrime p p₁) (h2 : aConsecPrime p₁ p₂) (h3 : aConsecPrime p₂ p₃)
    (hm : aLT (aMul p₃ p₃) m)
    (h17 : ∀ q sq : M, aLE p₃ q → aConsecPrime q sq → aLT (aNum 17) sq) :
    aNotPGoodWitness p m := by
  classical
  have : M ⊨ paMinus := models_paMinus_of_sigma
  have hp : aPi2 p := h1.left_pi2
  have hp2 : aPi2 p₂ := h2.right_pi2
  have hp3 : aPi2 p₃ := h3.right_pi2
  have h01 : aLT p p₁ := h1.lt
  have h12 : aLT p₁ p₂ := h2.lt
  have h23 : aLT p₂ p₃ := h3.lt
  have h2p : aLE (aNum 2) p := pa_two_le_of_pi2 hp
  have h2_lt_p1 : aLT (aNum 2) p₁ := pa_lt_of_le_of_lt h2p h01
  have h2_lt_p2 : aLT (aNum 2) p₂ := pa_lt_trans h2_lt_p1 h12
  have h2_lt_p3 : aLT (aNum 2) p₃ := pa_lt_trans h2_lt_p2 h23
  -- Step 1: Show 4̄ < m and extract largest prime q with q² < m by A18.
  have h4m : aLT (aNum 4) m := by
    have h4eq : aNum (M := M) 4 = aMul (aNum 2) (aNum 2) := pa_aNum_mul 2 2
    rw [h4eq]
    have h2pos : aLT (aZero : M) (aNum 2) := by
      rw [← aNum_zero]
      exact pa_aNum_strictMono (by omega)
    have hsq1 : aLT (aMul (aNum 2) (aNum 2)) (aMul p₃ (aNum 2)) :=
      pa_mul_lt_mul_right h2pos h2_lt_p3
    have hsq2 : aLT (aMul p₃ (aNum 2)) (aMul p₃ p₃) :=
      pa_mul_lt_mul_left (pa_pos_of_pi2 hp3) h2_lt_p3
    exact pa_lt_trans (pa_lt_trans hsq1 hsq2) hm
  obtain ⟨q, hq_all⟩ := realize_ax18.1 models_ax18_of_sigma m
  have hq : aPi2 q := (hq_all q h4m).1
  have hq2_lt_m : aLT (aMul q q) m := (hq_all q h4m).2.1
  have hp3_le_q : aLE p₃ q := by
    apply pa_le_of_not_lt
    intro hqp3
    exact pa_not_lt_of_le ((hq_all p₃ h4m).2.2 ⟨hqp3, hp3⟩) hm
  -- Step 2: Obtain S(q), P(q), P(P(q)) and verify their bounds.
  obtain ⟨sq, hsq⟩ := sigma_exists_succ_prime hq
  have hm_le_sq2 : aLE m (aMul sq sq) := (hq_all sq h4m).2.2 ⟨hsq.lt, hsq.right_pi2⟩
  have h17_lt_sq : aLT (aNum 17) sq := h17 q sq hp3_le_q hsq
  have h2_lt_q : aLT (aNum 2) q := pa_lt_of_lt_of_le h2_lt_p3 hp3_le_q
  obtain ⟨pq, hpq⟩ := sigma_exists_pred_prime h2_lt_q hq
  have hpq_pi : aPi2 pq := hpq.left_pi2
  have hpq_lt_q : aLT pq q := hpq.lt
  have hp2_le_pq : aLE p₂ pq :=
    pa_le_of_consecPrime_of_lt hpq hp2 (pa_lt_of_lt_of_le h23 hp3_le_q)
  have h2_lt_pq : aLT (aNum 2) pq := pa_lt_of_lt_of_le h2_lt_p2 hp2_le_pq
  obtain ⟨ppq, hppq⟩ := sigma_exists_pred_prime h2_lt_pq hpq_pi
  have hppq_pi : aPi2 ppq := hppq.left_pi2
  have hppq_lt_pq : aLT ppq pq := hppq.lt
  have hp1_le_ppq : aLE p₁ ppq :=
    pa_le_of_consecPrime_of_lt hppq h1.right_pi2 (pa_lt_of_lt_of_le h12 hp2_le_pq)
  have hp_lt_ppq : aLT p ppq := pa_lt_of_lt_of_le h01 hp1_le_ppq
  have hp_lt_pq : aLT p pq := pa_lt_trans hp_lt_ppq hppq_lt_pq
  have hp_lt_q : aLT p q := pa_lt_trans hp_lt_pq hpq_lt_q
  have h2_lt_ppq : aLT (aNum 2) ppq := pa_lt_of_lt_of_le h2_lt_p1 hp1_le_ppq
  -- Step 3: Apply A19 to (P(q), q, S(q)): S(q)² < 2̄ · q · P(q).
  have hA19 : aLT (aMul sq sq) (aMul (aMul (aNum 2) q) pq) :=
    realize_ax19.1 models_ax19_of_sigma pq q sq ⟨h17_lt_sq, hpq, hsq⟩
  -- Step 4: Case split on whether q, P(q), P(P(q)) all divide m.
  by_cases hqm : aDvd q m
  · by_cases hpqm : aDvd pq m
    · by_cases hppqm : aDvd ppq m
      · -- All three divide m, contradicting q · P(q) · P(P(q)) ≤ m ≤ S(q)² < 2̄ · q · P(q).
        have hppq_lt_q : aLT ppq q := pa_lt_trans hppq_lt_pq hpq_lt_q
        have hprod_dvd : aDvd (aMul (aMul q pq) ppq) m :=
          pa_mul3_dvd_of_pi2_distinct hq hpq_pi hppq_pi
            (pa_ne_of_lt hpq_lt_q).symm (pa_ne_of_lt hppq_lt_q).symm
            (pa_ne_of_lt hppq_lt_pq).symm hqm hpqm hppqm
        have hmpos : aLT aZero m := by
          have h04 : aLT (aZero : M) (aNum 4) := by
            rw [← aNum_zero]
            exact pa_aNum_strictMono (by omega)
          exact pa_lt_trans h04 h4m
        have hle1 : aLE (aMul (aMul q pq) ppq) m := pa_dvd_le hmpos hprod_dvd
        have hlt_prod : aLT (aMul (aMul q pq) ppq) (aMul (aMul q pq) (aNum 2)) := by
          have h1' : aLT (aMul (aMul q pq) ppq) (aMul (aMul (aNum 2) q) pq) :=
            pa_lt_of_le_of_lt (pa_le_trans hle1 hm_le_sq2) hA19
          have heq : aMul (aMul (aNum 2) q) pq = aMul (aMul q pq) (aNum 2) := by
            rw [pa_mul_comm (aNum 2) q, pa_mul_assoc, pa_mul_comm (aNum 2) pq, ← pa_mul_assoc]
          rwa [heq] at h1'
        have hppq_lt_2 : aLT ppq (aNum 2) := by
          apply pa_lt_of_not_le
          intro h2le
          exact pa_not_lt_of_le (pa_mul_le_mul_left (z := aMul q pq) h2le) hlt_prod
        exact False.elim (pa_lt_asymm h2_lt_ppq hppq_lt_2)
      · have hppq2_lt_m : aLT (aMul ppq ppq) m := by
          have hlt1 : aLT (aMul ppq ppq) (aMul q ppq) :=
            pa_mul_lt_mul_right (pa_pos_of_pi2 hppq_pi) (pa_lt_trans hppq_lt_pq hpq_lt_q)
          have hlt2 : aLT (aMul q ppq) (aMul q q) :=
            pa_mul_lt_mul_left (pa_pos_of_pi2 hq) (pa_lt_trans hppq_lt_pq hpq_lt_q)
          exact pa_lt_trans (pa_lt_trans hlt1 hlt2) hq2_lt_m
        exact pa_notPGoodWitness_of_sq hppq_pi hp_lt_ppq hppq2_lt_m hppqm
    · have hpq2_lt_m : aLT (aMul pq pq) m := by
        have hlt1 : aLT (aMul pq pq) (aMul q pq) :=
          pa_mul_lt_mul_right (pa_pos_of_pi2 hpq_pi) hpq_lt_q
        have hlt2 : aLT (aMul q pq) (aMul q q) :=
          pa_mul_lt_mul_left (pa_pos_of_pi2 hq) hpq_lt_q
        exact pa_lt_trans (pa_lt_trans hlt1 hlt2) hq2_lt_m
      exact pa_notPGoodWitness_of_sq hpq_pi hp_lt_pq hpq2_lt_m hpqm
  · exact pa_notPGoodWitness_of_sq hq hp_lt_q hq2_lt_m hqm

/-- Explicit bound from the proof of Theorem 4.1: for any prime `p ≥ 7̄` in a model of `Σ`,
no `m ≥ S(S(S(p)))² + 1` is `p`-good. -/
theorem sigma_notPGoodWitness_of_ge_seven {p p₁ p₂ p₃ m : M}
    (h7p : aLE (aNum 7) p)
    (h1 : aConsecPrime p p₁) (h2 : aConsecPrime p₁ p₂) (h3 : aConsecPrime p₂ p₃)
    (hm : aLE (aAdd (aMul p₃ p₃) aOne) m) : aNotPGoodWitness p m := by
  have : M ⊨ paMinus := models_paMinus_of_sigma
  refine sigma_notPGoodWitness_of_gt_succ3_sq h1 h2 h3 (pa_lt_of_add_one_le hm) ?_
  intro q sq hp3q hsq
  exact pa_num17_lt_of_five_primes h7p h1.left_pi2 h1.right_pi2 h2.right_pi2 h3.right_pi2
    hsq.right_pi2 h1.lt h2.lt h3.lt (pa_lt_of_le_of_lt hp3q hsq.lt)

/-- Every model of `Σ` satisfies `GSʷ`. -/
theorem models_gsWeak_of_sigma : M ⊨ gsWeak := by
  have : M ⊨ paMinus := models_paMinus_of_sigma
  rw [realize_gsWeak]
  intro p
  by_cases hp : aPi2 p
  · obtain ⟨p₁, h1⟩ := sigma_exists_succ_prime hp
    obtain ⟨p₂, h2⟩ := sigma_exists_succ_prime h1.right_pi2
    obtain ⟨p₃, h3⟩ := sigma_exists_succ_prime h2.right_pi2
    obtain ⟨p₄, h4⟩ := sigma_exists_succ_prime h3.right_pi2
    obtain ⟨p₅, h5⟩ := sigma_exists_succ_prime h4.right_pi2
    obtain ⟨p₆, h6⟩ := sigma_exists_succ_prime h5.right_pi2
    refine ⟨aAdd (aMul p₆ p₆) aOne, fun m ⟨_, hm⟩ ↦ ?_⟩
    have hnot : aNotPGoodWitness p₃ m := by
      refine sigma_notPGoodWitness_of_gt_succ3_sq h4 h5 h6 (pa_lt_of_add_one_le hm) ?_
      intro q sq hp6q hsq
      exact pa_num17_lt_of_eight_primes hp h1.right_pi2 h2.right_pi2 h3.right_pi2 h4.right_pi2
        h5.right_pi2 h6.right_pi2 hsq.right_pi2 h1.lt h2.lt h3.lt
        h4.lt h5.lt h6.lt (pa_lt_of_le_of_lt hp6q hsq.lt)
    have hpp3 : aLE p p₃ := pa_le_of_lt (pa_lt_trans (pa_lt_trans h1.lt h2.lt) h3.lt)
    exact pa_notPGoodWitness_mono hpp3 hnot
  · exact ⟨aZero, fun _ ⟨hp', _⟩ ↦ False.elim (hp hp')⟩

end SigmaTheorems

/-- **Theorem 4.1 (Section 4)**: `Σ ⊨ᵇ GSʷ`. Every model of `Σ = PA⁻ ∪ {A16, A17, A18, A19}`
satisfies the weak generalized Schatunowsky theorem. -/
theorem theorem_4_1 : theorySigma ⊨ᵇ gsWeak := by
  rw [Theory.models_sentence_iff]
  intro M
  exact models_gsWeak_of_sigma

section SigmaPrimeTheorems

variable {M : Type*} [arithmeticLang.Structure M] [M ⊨ theorySigmaPrime]

private theorem models_sigma_of_sigmaPrime : M ⊨ theorySigma :=
  Theory.Model.mono (T' := theorySigmaPrime) inferInstance theorySigma_subset_theorySigmaPrime

private theorem models_paMinus_of_sigmaPrime : M ⊨ paMinus :=
  Theory.Model.mono models_sigma_of_sigmaPrime paMinus_subset_theorySigma

private theorem models_ax20_of_sigmaPrime : M ⊨ ax20 :=
  Theory.realize_sentence_of_mem theorySigmaPrime ax20_mem_theorySigmaPrime

private theorem models_ax21_of_sigmaPrime : M ⊨ ax21 :=
  Theory.realize_sentence_of_mem theorySigmaPrime ax21_mem_theorySigmaPrime

/-- In any model of `PA⁻ + A20`, every standard prime `p` satisfies `π₂(p̄)`. -/
theorem pa_a20_pi2_aNum_of_prime {N : Type*} [arithmeticLang.Structure N]
    [N ⊨ paMinus] (h20 : N ⊨ ax20) {p : ℕ} (hp : Nat.Prime p) : aPi2 (aNum (M := N) p) := by
  obtain ⟨q, hq⟩ := realize_ax20.1 h20 (aNum p)
  have h1p : aLT (aOne : N) (aNum p) := by
    rw [← aNum_one]
    exact pa_aNum_strictMono hp.one_lt
  obtain ⟨hq_pi, hq_dvd⟩ := hq h1p
  have hp0 : aLT (aZero : N) (aNum p) := by
    rw [← aNum_zero]
    exact pa_aNum_strictMono hp.pos
  obtain ⟨k, _, rfl⟩ := pa_le_aNum_iff.1 (pa_dvd_le hp0 hq_dvd)
  have hkp : k ∣ p := (pa_aNum_dvd_aNum_iff hp.pos).1 hq_dvd
  have hk1 : 1 < k := by
    have h := pa_one_lt_of_pi2 hq_pi
    rw [← aNum_one] at h
    exact pa_aNum_lt_iff.1 h
  have hkeq : k = p := (hp.eq_one_or_self_of_dvd k hkp).resolve_left (Nat.ne_of_gt hk1)
  rwa [← hkeq]

/-- In a model of `Σ'`, a standard numeral `k̄` is prime iff `Nat.Prime k`. -/
theorem sigmaPrime_pi2_aNum_iff {k : ℕ} : aPi2 (aNum (M := M) k) ↔ Nat.Prime k := by
  have : M ⊨ paMinus := models_paMinus_of_sigmaPrime
  refine ⟨fun h ↦ ?_, pa_a20_pi2_aNum_of_prime models_ax20_of_sigmaPrime⟩
  by_contra hnp
  exact pa_not_pi2_aNum_of_not_prime hnp h

/-- Consecutive standard primes in a model of `Σ'`. -/
private theorem sigmaPrime_consecPrime_aNum {a b : ℕ} (ha : Nat.Prime a) (hb : Nat.Prime b)
    (hab : a < b) (hmid : ∀ k, a < k → k < b → ¬Nat.Prime k) :
    aConsecPrime (aNum (M := M) a) (aNum b) := by
  have : M ⊨ paMinus := models_paMinus_of_sigmaPrime
  refine aConsecPrime.mk (sigmaPrime_pi2_aNum_iff.2 ha) (sigmaPrime_pi2_aNum_iff.2 hb)
    (pa_aNum_strictMono hab) fun u hau hu ↦ ?_
  apply pa_le_of_not_lt
  intro hub
  obtain ⟨k, hkb, rfl⟩ := pa_lt_aNum_iff.1 hub
  exact hmid k (pa_aNum_lt_iff.1 hau) hkb (sigmaPrime_pi2_aNum_iff.1 hu)

/-- `p`-goodness of `n = S(p) · k_p` (used in both Theorem 4.2 and Theorem 6.1): only requires
`PA⁻`, `A20`, and `k_p · S(p) < S(S(p))²`. -/
theorem pa_isPGood_of_mul_lt_succ2_sq {N : Type*} [arithmeticLang.Structure N]
    [N ⊨ paMinus] (h20 : N ⊨ ax20) {p p₁ p₂ k : N}
    (h1 : aConsecPrime p p₁) (h2 : aConsecPrime p₁ p₂)
    (hk : aLT (aMul k p₁) (aMul p₂ p₂)) : aIsPGood p (aMul k p₁) := by
  rw [aIsPGood_iff]
  intro t ⟨h1t, htlt, htcop, hsmall⟩
  by_contra hnt
  obtain ⟨q, hq_spec⟩ := realize_ax20.1 h20 t
  obtain ⟨hq_pi, hq_dvd⟩ := hq_spec h1t
  obtain ⟨u, hqu⟩ := aDvd_iff.1 hq_dvd
  have hqp : aLT p q := by
    apply pa_lt_of_not_le
    intro hle
    have hcop_qt := aCoprime_iff.1 (hsmall q ⟨hle, hq_pi⟩)
    have hq1 : q = aOne := hcop_qt q ⟨aDvd_iff.2 ⟨aOne, pa_mul_one q⟩, aDvd_iff.2 ⟨u, hqu⟩⟩
    exact pa_ne_of_lt (pa_one_lt_of_pi2 hq_pi) hq1.symm
  have hp1_le_q : aLE p₁ q := pa_le_of_consecPrime_of_gt h1 hq_pi hqp
  have hq_ne_p1 : q ≠ p₁ := by
    intro hEq
    rw [hEq] at hqu
    have hp1_dvd_n : aDvd p₁ (aMul k p₁) := aDvd_iff.2 ⟨k, pa_mul_comm p₁ k⟩
    have hp1_1 : p₁ = aOne := aCoprime_iff.1 htcop p₁ ⟨aDvd_iff.2 ⟨u, hqu⟩, hp1_dvd_n⟩
    exact pa_ne_of_lt (pa_one_lt_of_pi2 h1.right_pi2) hp1_1.symm
  have hp1_lt_q : aLT p₁ q := (aLE_iff.1 hp1_le_q).resolve_right hq_ne_p1.symm
  have hp2_le_q : aLE p₂ q := pa_le_of_consecPrime_of_gt h2 hq_pi hp1_lt_q
  have hu1 : aLT aOne u := by
    rcases aLE_iff.1 (pa_zero_le u) with hpos | hu0
    · rcases aLE_iff.1 (pa_one_le_of_pos hpos) with hgt | hEq
      · exact hgt
      · rw [← hEq, pa_mul_one] at hqu
        rw [← hqu] at hnt
        exact False.elim (hnt hq_pi)
    · rw [← hu0, pa_mul_zero] at hqu
      rw [← hqu] at h1t
      exact False.elim (pa_lt_asymm pa_zero_lt_one h1t)
  obtain ⟨s, hs_spec⟩ := realize_ax20.1 h20 u
  obtain ⟨hs_pi, hs_dvd_u⟩ := hs_spec hu1
  have hs_dvd_t : aDvd s t :=
    pa_dvd_trans hs_dvd_u (aDvd_iff.2 ⟨q, by rw [pa_mul_comm]; exact hqu⟩)
  have hsp : aLT p s := by
    apply pa_lt_of_not_le
    intro hle
    have hs1 : s = aOne :=
      aCoprime_iff.1 (hsmall s ⟨hle, hs_pi⟩) s ⟨aDvd_iff.2 ⟨aOne, pa_mul_one s⟩, hs_dvd_t⟩
    exact pa_ne_of_lt (pa_one_lt_of_pi2 hs_pi) hs1.symm
  have hp1_le_s : aLE p₁ s := pa_le_of_consecPrime_of_gt h1 hs_pi hsp
  have hs_ne_p1 : s ≠ p₁ := by
    intro hEq
    rw [hEq] at hs_dvd_t
    have hp1_dvd_n : aDvd p₁ (aMul k p₁) := aDvd_iff.2 ⟨k, pa_mul_comm p₁ k⟩
    have hp1_1 : p₁ = aOne := aCoprime_iff.1 htcop p₁ ⟨hs_dvd_t, hp1_dvd_n⟩
    exact pa_ne_of_lt (pa_one_lt_of_pi2 h1.right_pi2) hp1_1.symm
  have hp2_le_s : aLE p₂ s :=
    pa_le_of_consecPrime_of_gt h2 hs_pi ((aLE_iff.1 hp1_le_s).resolve_right hs_ne_p1.symm)
  have hp2_le_u : aLE p₂ u :=
    pa_le_trans hp2_le_s (pa_dvd_le (pa_lt_trans pa_zero_lt_one hu1) hs_dvd_u)
  have hp2sq_le_t : aLE (aMul p₂ p₂) t := by
    rw [← hqu]
    exact pa_le_trans (pa_mul_le_mul_right hp2_le_q) (pa_mul_le_mul_left hp2_le_u)
  exact pa_not_lt_of_le hp2sq_le_t (pa_lt_trans htlt hk)

/-- Shared deduction from `m > k · S(p)` and `m` being `p`-good (used in both Theorem 4.2 and
Theorem 6.1): `m ≥ 2̄ · S(p) · S(S(p))` (only requires `PA⁻` and `A21` on `S(p), S(S(p))`). -/
theorem pa_two_mul_le_of_gt_kp_of_not_witness {N : Type*} [arithmeticLang.Structure N]
    [N ⊨ paMinus] {p p₁ p₂ k m : N}
    (h1 : aConsecPrime p p₁) (h2 : aConsecPrime p₁ p₂)
    (hk2 : aLT (aMul p₂ p₂) (aMul (aAdd k aOne) p₁))
    (hmn : aLT (aMul k p₁) m)
    (hgood : ¬aNotPGoodWitness p m) :
    aLE (aMul (aMul (aNum 2) p₁) p₂) m := by
  have hp1 : aPi2 p₁ := h1.right_pi2
  have hp2 : aPi2 p₂ := h2.right_pi2
  have hp_lt_p1 : aLT p p₁ := h1.lt
  have hp1_lt_p2 : aLT p₁ p₂ := h2.lt
  have hp_lt_p2 : aLT p p₂ := pa_lt_trans hp_lt_p1 hp1_lt_p2
  -- Step 1: Show p₂ < k using (p₂ + 1) · p₁ < p₂² < (k + 1) · p₁.
  have hp2_lt_k : aLT p₂ k := by
    have hlt := pa_lt_trans (pa_add_one_mul_lt_sq hp1_lt_p2) hk2
    have hle_lt : aLT (aAdd p₂ aOne) (aAdd k aOne) := by
      apply pa_lt_of_not_le
      intro hle
      exact pa_not_lt_of_le (pa_mul_le_mul_right (z := p₁) hle) hlt
    apply pa_lt_of_not_le
    intro hle
    exact pa_not_lt_of_le (pa_add_le_add_right hle aOne) hle_lt
  -- Step 2: p₁² < k · p₁ < m, so p₁ ∣ m.
  have hp1_lt_k : aLT p₁ k := pa_lt_trans hp1_lt_p2 hp2_lt_k
  have hp1sq_lt_m : aLT (aMul p₁ p₁) m :=
    pa_lt_trans (pa_mul_lt_mul_right (pa_pos_of_pi2 hp1) hp1_lt_k) hmn
  have hp1_dvd_m : aDvd p₁ m := by
    by_contra hndvd
    exact hgood (pa_notPGoodWitness_of_sq hp1 hp_lt_p1 hp1sq_lt_m hndvd)
  obtain ⟨u, hu⟩ := aDvd_iff.1 hp1_dvd_m
  -- Step 3: u > k, so m = p₁ · u ≥ (k + 1) · p₁ > p₂², hence p₂ ∣ m.
  have hk_lt_u : aLT k u := by
    apply pa_lt_of_not_le
    intro hle
    have hle' : aLE m (aMul k p₁) := by
      rw [← hu, pa_mul_comm]
      exact pa_mul_le_mul_right hle
    exact pa_not_lt_of_le hle' hmn
  have hp2sq_lt_m : aLT (aMul p₂ p₂) m := by
    have hle1 : aLE (aMul (aAdd k aOne) p₁) (aMul u p₁) :=
      pa_mul_le_mul_right (pa_add_one_le_of_lt hk_lt_u)
    rw [pa_mul_comm u p₁, hu] at hle1
    exact pa_lt_of_lt_of_le hk2 hle1
  have hp2_dvd_m : aDvd p₂ m := by
    by_contra hndvd
    exact hgood (pa_notPGoodWitness_of_sq hp2 hp_lt_p2 hp2sq_lt_m hndvd)
  -- Step 4: p₁ · p₂ ∣ m, say m = (p₁ · p₂) · v, and v > 1, so v ≥ 2̄.
  obtain ⟨v, hv⟩ := aDvd_iff.1
    (pa_mul_dvd_of_pi2_ne hp1 hp2 (pa_ne_of_lt hp1_lt_p2) (aDvd_iff.2 ⟨u, hu⟩) hp2_dvd_m)
  have hp1p2_lt_n : aLT (aMul p₁ p₂) (aMul k p₁) := by
    rw [pa_mul_comm p₁ p₂]
    exact pa_mul_lt_mul_right (pa_pos_of_pi2 hp1) hp2_lt_k
  have hp1p2_lt_m : aLT (aMul p₁ p₂) m := pa_lt_trans hp1p2_lt_n hmn
  have h1_lt_v : aLT aOne v := by
    apply pa_lt_of_not_le
    intro hv1
    have hle : aLE m (aMul p₁ p₂) := by
      rw [← hv]
      have := pa_mul_le_mul_left (z := aMul p₁ p₂) hv1
      rwa [pa_mul_one] at this
    exact pa_not_lt_of_le hle hp1p2_lt_m
  have h2_le_v : aLE (aNum 2) v := by
    have h := pa_add_one_le_of_lt h1_lt_v
    have h2 : aAdd (aOne : N) aOne = aNum 2 := by
      rw [aNum_add_two 0, aNum_one]
    rwa [h2] at h
  have hle_res : aLE (aMul (aMul p₁ p₂) (aNum 2)) (aMul (aMul p₁ p₂) v) :=
    pa_mul_le_mul_left h2_le_v
  rw [hv] at hle_res
  have hcomm : aMul (aMul (aNum 2) p₁) p₂ = aMul (aMul p₁ p₂) (aNum 2) := by
    rw [pa_mul_comm (aNum 2) p₁, pa_mul_assoc, pa_mul_comm (aNum 2) p₂, ← pa_mul_assoc]
  rwa [hcomm]

/-- Helper for proving a standard numeral `N` is `p`-good in `Σ'` when every composite `t < N`
has a prime factor `≤ r` dividing either `N` or a prime `≤ p`. -/
private theorem sigmaPrime_isPGood_small {p N r : ℕ} (hrsq : N ≤ r * r)
    (hfac : ∀ q : ℕ, Nat.Prime q → q < r → q ≤ p ∨ q ∣ N) :
    aIsPGood (aNum (M := M) p) (aNum N) := by
  have : M ⊨ paMinus := models_paMinus_of_sigmaPrime
  have h20 : M ⊨ ax20 := models_ax20_of_sigmaPrime
  rw [aIsPGood_iff]
  intro t ⟨h1t, htN, htcop, hsmall⟩
  by_contra hnt
  obtain ⟨q, hq_spec⟩ := realize_ax20.1 h20 t
  obtain ⟨hq_pi, hq_dvd⟩ := hq_spec h1t
  obtain ⟨u, hqu⟩ := aDvd_iff.1 hq_dvd
  have hq_ge_r : aLE (aNum r) q := by
    apply pa_le_of_not_lt
    intro hqr
    obtain ⟨k, hkr, rfl⟩ := pa_lt_aNum_iff.1 hqr
    have hkP : Nat.Prime k := sigmaPrime_pi2_aNum_iff.1 hq_pi
    rcases hfac k hkP hkr with hkp | hkN
    · have hk1 : aNum (M := M) k = aOne :=
        aCoprime_iff.1 (hsmall (aNum k) ⟨pa_aNum_le_iff.2 hkp, hq_pi⟩) (aNum k)
          ⟨aDvd_iff.2 ⟨aOne, pa_mul_one _⟩, aDvd_iff.2 ⟨u, hqu⟩⟩
      rw [← aNum_one] at hk1
      exact Nat.ne_of_gt hkP.one_lt (pa_aNum_inj hk1)
    · have hNpos : 0 < N := by
        obtain ⟨j, hjN, _⟩ := pa_lt_aNum_iff.1 htN
        omega
      have hk1 : aNum (M := M) k = aOne :=
        aCoprime_iff.1 htcop (aNum k)
          ⟨aDvd_iff.2 ⟨u, hqu⟩, (pa_aNum_dvd_aNum_iff hNpos).2 hkN⟩
      rw [← aNum_one] at hk1
      exact Nat.ne_of_gt hkP.one_lt (pa_aNum_inj hk1)
  have hu1 : aLT aOne u := by
    rcases aLE_iff.1 (pa_zero_le u) with hpos | hu0
    · rcases aLE_iff.1 (pa_one_le_of_pos hpos) with hgt | hEq
      · exact hgt
      · rw [← hEq, pa_mul_one] at hqu
        rw [← hqu] at hnt
        exact False.elim (hnt hq_pi)
    · rw [← hu0, pa_mul_zero] at hqu
      rw [← hqu] at h1t
      exact False.elim (pa_lt_asymm pa_zero_lt_one h1t)
  obtain ⟨s, hs_spec⟩ := realize_ax20.1 h20 u
  obtain ⟨hs_pi, hs_dvd_u⟩ := hs_spec hu1
  have hs_dvd_t : aDvd s t :=
    pa_dvd_trans hs_dvd_u (aDvd_iff.2 ⟨q, by rw [pa_mul_comm]; exact hqu⟩)
  have hs_ge_r : aLE (aNum r) s := by
    apply pa_le_of_not_lt
    intro hsr
    obtain ⟨k, hkr, rfl⟩ := pa_lt_aNum_iff.1 hsr
    have hkP : Nat.Prime k := sigmaPrime_pi2_aNum_iff.1 hs_pi
    rcases hfac k hkP hkr with hkp | hkN
    · have hk1 : aNum (M := M) k = aOne :=
        aCoprime_iff.1 (hsmall (aNum k) ⟨pa_aNum_le_iff.2 hkp, hs_pi⟩) (aNum k)
          ⟨aDvd_iff.2 ⟨aOne, pa_mul_one _⟩, hs_dvd_t⟩
      rw [← aNum_one] at hk1
      exact Nat.ne_of_gt hkP.one_lt (pa_aNum_inj hk1)
    · have hNpos : 0 < N := by
        obtain ⟨j, hjN, _⟩ := pa_lt_aNum_iff.1 htN
        omega
      have hk1 : aNum (M := M) k = aOne :=
        aCoprime_iff.1 htcop (aNum k) ⟨hs_dvd_t, (pa_aNum_dvd_aNum_iff hNpos).2 hkN⟩
      rw [← aNum_one] at hk1
      exact Nat.ne_of_gt hkP.one_lt (pa_aNum_inj hk1)
  have hr_le_u : aLE (aNum r) u :=
    pa_le_trans hs_ge_r (pa_dvd_le (pa_lt_trans pa_zero_lt_one hu1) hs_dvd_u)
  have hrsq_le_t : aLE (aMul (aNum r) (aNum r)) t := by
    rw [← hqu]
    exact pa_le_trans (pa_mul_le_mul_right hq_ge_r) (pa_mul_le_mul_left hr_le_u)
  have hN_le_rsq : aLE (aNum (M := M) N) (aMul (aNum r) (aNum r)) := by
    rw [← pa_aNum_mul]
    exact pa_aNum_le_iff.2 hrsq
  exact pa_not_lt_of_le (pa_le_trans hN_le_rsq hrsq_le_t) htN

/-- In a model of `Σ'`, no element `m ≥ 290̄` is `7̄`-good. -/
private theorem sigmaPrime_notPGood_seven_ge_290 {m : M} (hm : aLE (aNum 290) m) :
    aNotPGoodWitness (aNum 7) m := by
  have : M ⊨ theorySigma := models_sigma_of_sigmaPrime
  have : M ⊨ paMinus := models_paMinus_of_sigmaPrime
  have h1 : aConsecPrime (aNum (M := M) 7) (aNum 11) :=
    sigmaPrime_consecPrime_aNum (by decide) (by decide) (by omega)
      (fun k h1 h2 ↦ (by decide : ∀ k < 11, 7 < k → ¬Nat.Prime k) k h2 h1)
  have h2 : aConsecPrime (aNum (M := M) 11) (aNum 13) :=
    sigmaPrime_consecPrime_aNum (by decide) (by decide) (by omega)
      (fun k h1 h2 ↦ (by decide : ∀ k < 13, 11 < k → ¬Nat.Prime k) k h2 h1)
  have h3 : aConsecPrime (aNum (M := M) 13) (aNum 17) :=
    sigmaPrime_consecPrime_aNum (by decide) (by decide) (by omega)
      (fun k h1 h2 ↦ (by decide : ∀ k < 17, 13 < k → ¬Nat.Prime k) k h2 h1)
  have h290 : aAdd (aMul (aNum (M := M) 17) (aNum 17)) aOne = aNum 290 := by
    rw [← pa_aNum_mul, ← pa_aNum_succ]
  rw [← h290] at hm
  exact sigma_notPGoodWitness_of_ge_seven (pa_le_refl _) h1 h2 h3 hm

/-- Helper to certify a standard numeral `m` is not `p`-good via a standard prime `s > p` with
`s² < m` and `s ∤ m`. -/
private theorem sigmaPrime_notPGood_of_nat_sq {p m s : ℕ} (hs : Nat.Prime s) (hps : p < s)
    (hsq : s * s < m) (hndvd : ¬s ∣ m) :
    aNotPGoodWitness (aNum (M := M) p) (aNum m) := by
  have : M ⊨ paMinus := models_paMinus_of_sigmaPrime
  have hsq' : aLT (aMul (aNum (M := M) s) (aNum s)) (aNum m) := by
    rw [← pa_aNum_mul]
    exact pa_aNum_strictMono hsq
  have hndvd' : ¬aDvd (aNum (M := M) s) (aNum m) := by
    rw [pa_aNum_dvd_aNum_iff (by omega)]
    exact hndvd
  exact pa_notPGoodWitness_of_sq (sigmaPrime_pi2_aNum_iff.2 hs) (pa_aNum_strictMono hps)
    hsq' hndvd'

/-- Every model of `Σ'` satisfies `GSˢ`. -/
theorem models_gsStrong_of_sigmaPrime : M ⊨ gsStrong := by
  have : M ⊨ theorySigma := models_sigma_of_sigmaPrime
  have : M ⊨ paMinus := models_paMinus_of_sigmaPrime
  rw [realize_gsStrong]
  intro p
  by_cases hp : aPi2 p
  · by_cases hp7 : aLT (aNum 7) p
    · -- Case 1: p > 7̄. Use n = k_p · S(p) as in the proof of Theorem 4.2.
      obtain ⟨p₁, h1⟩ := sigma_exists_succ_prime hp
      obtain ⟨p₂, h2⟩ := sigma_exists_succ_prime h1.right_pi2
      obtain ⟨p₃, h3⟩ := sigma_exists_succ_prime h2.right_pi2
      obtain ⟨k, hk_spec⟩ := realize_ax21.1 models_ax21_of_sigmaPrime p₁ p₂
      obtain ⟨hk1, hk2⟩ := hk_spec h2
      refine ⟨aMul k p₁, fun _ ↦ ⟨pa_isPGood_of_mul_lt_succ2_sq models_ax20_of_sigmaPrime h1 h2 hk1,
        fun m hmn ↦ ?_⟩⟩
      by_contra hgood
      have h2p1p2_le_m : aLE (aMul (aMul (aNum 2) p₁) p₂) m :=
        pa_two_mul_le_of_gt_kp_of_not_witness h1 h2 hk2 hmn hgood
      -- Show 17̄ < p₃: since 7̄ < p < p₁ < p₂ < p₃ and 7̄ is prime, there are 5 primes ≥ 7̄.
      have h7_pi : aPi2 (aNum (M := M) 7) := sigmaPrime_pi2_aNum_iff.2 (by decide)
      have h17_lt_p3 : aLT (aNum 17) p₃ :=
        pa_num17_lt_of_five_primes (pa_le_refl _) h7_pi hp h1.right_pi2 h2.right_pi2 h3.right_pi2
          hp7 h1.lt h2.lt h3.lt
      -- Apply A19 to (p₁, p₂, p₃): p₃² < 2̄ · p₂ · p₁ = 2̄ · p₁ · p₂ ≤ m.
      have hA19 : aLT (aMul p₃ p₃) (aMul (aMul (aNum 2) p₂) p₁) :=
        realize_ax19.1 models_ax19_of_sigma p₁ p₂ p₃ ⟨h17_lt_p3, h2, h3⟩
      have hcomm : aMul (aMul (aNum 2) p₂) p₁ = aMul (aMul (aNum 2) p₁) p₂ := by
        rw [pa_mul_assoc, pa_mul_comm p₂ p₁, ← pa_mul_assoc]
      rw [hcomm] at hA19
      have hp3sq_lt_m : aLT (aMul p₃ p₃) m := pa_lt_of_lt_of_le hA19 h2p1p2_le_m
      exact hgood (sigma_notPGoodWitness_of_ge_seven (pa_le_of_lt hp7) h1 h2 h3
        (pa_add_one_le_of_lt hp3sq_lt_m))
    · -- Case 2: p ≤ 7̄, so p ∈ {2̄, 3̄, 5̄, 7̄}.
      obtain ⟨k, hk7, rfl⟩ := pa_le_aNum_iff.1 (pa_le_of_not_lt hp7)
      have hkP : Nat.Prime k := sigmaPrime_pi2_aNum_iff.1 hp
      have hk_cases : k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 7 :=
        (by decide : ∀ n ≤ 7, Nat.Prime n → n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 7) k hk7 hkP
      rcases hk_cases with rfl | rfl | rfl | rfl
      · -- p = 2: largest 2-good number is 105 = 3 · 5 · 7.
        refine ⟨aNum 105, fun _ ↦ ⟨sigmaPrime_isPGood_small (r := 11) (by omega)
          (fun q hq hq11 ↦ (by decide : ∀ q < 11, Nat.Prime q → q ≤ 2 ∨ q ∣ 105) q hq11 hq),
          fun m hm ↦ ?_⟩⟩
        by_cases h290 : aLE (aNum 290) m
        · exact pa_notPGoodWitness_mono (pa_aNum_le_iff.2 (by omega))
            (sigmaPrime_notPGood_seven_ge_290 h290)
        · obtain ⟨j, hj290, rfl⟩ := pa_lt_aNum_iff.1 (pa_lt_of_not_le h290)
          have hj105 : 105 < j := pa_aNum_lt_iff.1 hm
          by_cases h5 : 5 ∣ j
          · by_cases h7 : 7 ∣ j
            · have h11 : ¬11 ∣ j := by omega
              exact sigmaPrime_notPGood_of_nat_sq (s := 11) (by decide) (by omega) (by omega) h11
            · exact sigmaPrime_notPGood_of_nat_sq (s := 7) (by decide) (by omega) (by omega) h7
          · exact sigmaPrime_notPGood_of_nat_sq (s := 5) (by decide) (by omega) (by omega) h5
      · -- p = 3: largest 3-good number is 105 = 3 · 5 · 7.
        refine ⟨aNum 105, fun _ ↦ ⟨sigmaPrime_isPGood_small (r := 11) (by omega)
          (fun q hq hq11 ↦ (by decide : ∀ q < 11, Nat.Prime q → q ≤ 3 ∨ q ∣ 105) q hq11 hq),
          fun m hm ↦ ?_⟩⟩
        by_cases h290 : aLE (aNum 290) m
        · exact pa_notPGoodWitness_mono (pa_aNum_le_iff.2 (by omega))
            (sigmaPrime_notPGood_seven_ge_290 h290)
        · obtain ⟨j, hj290, rfl⟩ := pa_lt_aNum_iff.1 (pa_lt_of_not_le h290)
          have hj105 : 105 < j := pa_aNum_lt_iff.1 hm
          by_cases h5 : 5 ∣ j
          · by_cases h7 : 7 ∣ j
            · have h11 : ¬11 ∣ j := by omega
              exact sigmaPrime_notPGood_of_nat_sq (s := 11) (by decide) (by omega) (by omega) h11
            · exact sigmaPrime_notPGood_of_nat_sq (s := 7) (by decide) (by omega) (by omega) h7
          · exact sigmaPrime_notPGood_of_nat_sq (s := 5) (by decide) (by omega) (by omega) h5
      · -- p = 5: largest 5-good number is 154 = 2 · 7 · 11.
        refine ⟨aNum 154, fun _ ↦ ⟨sigmaPrime_isPGood_small (r := 13) (by omega)
          (fun q hq hq13 ↦ (by decide : ∀ q < 13, Nat.Prime q → q ≤ 5 ∨ q ∣ 154) q hq13 hq),
          fun m hm ↦ ?_⟩⟩
        by_cases h290 : aLE (aNum 290) m
        · exact pa_notPGoodWitness_mono (pa_aNum_le_iff.2 (by omega))
            (sigmaPrime_notPGood_seven_ge_290 h290)
        · obtain ⟨j, hj290, rfl⟩ := pa_lt_aNum_iff.1 (pa_lt_of_not_le h290)
          have hj154 : 154 < j := pa_aNum_lt_iff.1 hm
          by_cases h7 : 7 ∣ j
          · by_cases h11 : 11 ∣ j
            · have h13 : ¬13 ∣ j := by omega
              have h169 : 169 < j := by omega
              exact sigmaPrime_notPGood_of_nat_sq (s := 13) (by decide) (by omega) h169 h13
            · exact sigmaPrime_notPGood_of_nat_sq (s := 11) (by decide) (by omega) (by omega) h11
          · exact sigmaPrime_notPGood_of_nat_sq (s := 7) (by decide) (by omega) (by omega) h7
      · -- p = 7: largest 7-good number is 286 = 2 · 11 · 13.
        refine ⟨aNum 286, fun _ ↦ ⟨sigmaPrime_isPGood_small (r := 17) (by omega)
          (fun q hq hq17 ↦ (by decide : ∀ q < 17, Nat.Prime q → q ≤ 7 ∨ q ∣ 286) q hq17 hq),
          fun m hm ↦ ?_⟩⟩
        by_cases h290 : aLE (aNum 290) m
        · exact sigmaPrime_notPGood_seven_ge_290 h290
        · obtain ⟨j, hj290, rfl⟩ := pa_lt_aNum_iff.1 (pa_lt_of_not_le h290)
          have hj286 : 286 < j := pa_aNum_lt_iff.1 hm
          have h11 : ¬11 ∣ j := by omega
          exact sigmaPrime_notPGood_of_nat_sq (s := 11) (by decide) (by omega) (by omega) h11
  · exact ⟨aZero, fun hp' ↦ False.elim (hp hp')⟩

end SigmaPrimeTheorems

/-- **Theorem 4.2 (Section 4)**: `Σ' ⊨ᵇ GSˢ`. Every model of `Σ' = PA⁻ ∪ {A16, …, A21}`
satisfies the strong generalized Schatunowsky theorem. -/
theorem theorem_4_2 : theorySigmaPrime ⊨ᵇ gsStrong := by
  rw [Theory.models_sentence_iff]
  intro M
  exact models_gsStrong_of_sigmaPrime

end Papers.arxiv_2506_08256
