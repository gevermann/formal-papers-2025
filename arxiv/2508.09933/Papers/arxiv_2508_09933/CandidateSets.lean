module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Anand, Dinesh Valluri, Jack Davis,
   Shohini Ghose, "Quantum recurrences and the arithmetic of Floquet dynamics", arXiv:2508.09933
   (v3), https://arxiv.org/abs/2508.09933, DOI: https://doi.org/10.22331/q-2026-04-20-2074.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_09933.Defs
public import Papers.arxiv_2508_09933.Method
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Totient Lower Bound and Candidate Period Sets

Formalization of the Euler totient bound `n ≤ 2 * φ(n) ^ 2` and the exact enumeration of the
candidate period sets `{n > 0 | φ(n) ∣ B}` for `B = 384` and `B = 768` from *Quantum recurrences
and the arithmetic of Floquet dynamics* (`arXiv:2508.09933v3`).

## Main declarations

* `odd_le_totient_sq`, `le_two_mul_totient_sq`: `m ≤ φ(m) ^ 2` for odd `m` and
  `n ≤ 2 * φ(n) ^ 2` for positive `n`.
* `mem_totientDivisorSet_iff`: exact characterization `n ∈ totientDivisorSet B ↔ 0 < n ∧ φ(n) ∣ B`
  for `0 < B`.
* `mem_primes768_of_prime_dvd_of_totient_dvd`, `factorization_le_of_totient_dvd_768`,
  `eq_of_mem_primeFactors_odd3`: complete prime-factor and exponent classification for
  `φ(n) ∣ 768`.
* `candFinset`, `totientDivisorSet_eq_candFinset`: fast prime-power enumeration matching
  `totientDivisorSet B` for every positive divisor `B` of `768`.
* `totientDivisorSet_384_eq`, `card_totientDivisorSet_384`, `card_totientDivisorSet_384_ne_141`,
  `max_totientDivisorSet_384`, `twelve_mem_totientDivisorSet_384`: exact cardinality `140`
  (vs. `141` in `main.tex:300`), maximum `1680`, and membership of `12` for `B = 384`.
* `totientDivisorSet_768_eq`, `card_totientDivisorSet_768`, `card_totientDivisorSet_768_ne_183`,
  `max_totientDivisorSet_768`: exact cardinality `182` (vs. `183` in `main.tex:302`) and
  maximum `3570` for `B = 768`.

## Source correspondence

* `main.tex` lines 149, 300, and 302 (Section 1 and Subsection 3.1; see
  `README.md#formalization-notes` for details of recorded candidate-count discrepancies).
-/

public section

namespace Papers.arxiv_2508_09933

/-! ### Totient Lower Bounds -/

section TotientBounds

private theorem prime_pow_le_totient_sq {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hk : 0 < k) : p ^ k ≤ (p ^ k).totient ^ 2 := by
  rw [Nat.totient_prime_pow hp hk, mul_pow]
  have hpow : p ^ k = p ^ (k - 1) * p := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_add, pow_one]
  have h1 : p ^ (k - 1) ≤ (p ^ (k - 1)) ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
  have h2 : p ≤ (p - 1) ^ 2 := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hp3
    have hmul : 2 * (r + 2) ≤ (r + 2) * (r + 2) := Nat.mul_le_mul_right _ (by omega)
    rw [show r + 3 - 1 = r + 2 by omega, sq]; omega
  calc p ^ k = p ^ (k - 1) * p := hpow
    _ ≤ (p ^ (k - 1)) ^ 2 * (p - 1) ^ 2 := Nat.mul_le_mul h1 h2

/-- Every odd natural number `m` satisfies `m ≤ m.totient ^ 2`. -/
theorem odd_le_totient_sq {m : ℕ} (hm : Odd m) : m ≤ m.totient ^ 2 := by
  induction m using Nat.recOnPrimePow with
  | zero => exact False.elim (Nat.not_odd_zero hm)
  | one => simp
  | prime_pow_mul a p k hp hpa hk ih =>
    rcases Nat.odd_mul.mp hm with ⟨hpk_odd, ha_odd⟩
    have hp2 : p ≠ 2 := by
      rintro rfl; exact hpk_odd.not_two_dvd_nat (dvd_pow_self 2 hk.ne')
    have hp3 : 3 ≤ p := by have h2 := hp.two_le; omega
    have hcop : (p ^ k).Coprime a := (hp.coprime_iff_not_dvd.mpr hpa).pow_left k
    rw [Nat.totient_mul hcop, mul_pow]
    exact Nat.mul_le_mul (prime_pow_le_totient_sq hp hp3 hk) (ih ha_odd)

/-- Every positive natural number `n` satisfies `n ≤ 2 * n.totient ^ 2`. -/
theorem le_two_mul_totient_sq {n : ℕ} (hn : 0 < n) : n ≤ 2 * n.totient ^ 2 := by
  set v := n.factorization 2
  set m := n / 2 ^ v
  have hfact : n = 2 ^ v * m := (Nat.ordProj_mul_ordCompl_eq_self n 2).symm
  have hcop2m : Nat.Coprime 2 m := Nat.coprime_ordCompl Nat.prime_two hn.ne'
  have hm_odd : Odd m := Nat.not_even_iff_odd.mp fun hev ↦
    Nat.not_coprime_of_dvd_of_dvd one_lt_two dvd_rfl (even_iff_two_dvd.mp hev) hcop2m
  have hm_le : m ≤ m.totient ^ 2 := odd_le_totient_sq hm_odd
  cases hv : v with
  | zero =>
    rw [show n = m by simpa [hv] using hfact]
    exact hm_le.trans (Nat.le_mul_of_pos_left _ (by decide))
  | succ k =>
    have htot : n.totient = 2 ^ k * m.totient := by
      rw [hfact, hv, Nat.totient_mul (hcop2m.pow_left _),
        Nat.totient_prime_pow_succ Nat.prime_two k]
      simp
    have hpow_le : 2 ^ (k + 1) ≤ 2 * (2 ^ k) ^ 2 := by
      rw [pow_succ']; exact Nat.mul_le_mul_left 2 (Nat.le_self_pow (by decide : 2 ≠ 0) _)
    calc n = 2 ^ (k + 1) * m := by simpa [hv] using hfact
      _ ≤ 2 * (2 ^ k) ^ 2 * m.totient ^ 2 := Nat.mul_le_mul hpow_le hm_le
      _ = 2 * n.totient ^ 2 := by rw [htot]; ring

/-- For `B > 0`, `totientDivisorSet B` consists precisely of all positive `n` whose Euler
totient divides `B`. -/
theorem mem_totientDivisorSet_iff {B n : ℕ} (hB : 0 < B) :
    n ∈ totientDivisorSet B ↔ 0 < n ∧ n.totient ∣ B := by
  rw [mem_totientDivisorSet_iff_le]
  refine ⟨fun ⟨hn1, _, hdvd⟩ ↦ ⟨hn1, hdvd⟩, fun ⟨hn, hdvd⟩ ↦ ⟨hn, ?_, hdvd⟩⟩
  have hle : n.totient ≤ B := Nat.le_of_dvd hB hdvd
  exact (le_two_mul_totient_sq hn).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hle 2))

/-- Explicit parameter-dependent upper bound `n ≤ 2 * (d! * [K : ℚ]) ^ 2` on any minimal
quasi-period `n` (`main.tex:149, 172, 302`). -/
theorem quasiPeriod_le_two_mul_sq_of_hasEntriesIn {d : ℕ} (K : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ K] {U : Matrix (Fin d) (Fin d) ℂ}
    (hU_unitary : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU : HasEntriesIn K U) {n : ℕ}
    (hn : HasQuasiPeriod U n) :
    n ≤ 2 * (d.factorial * Module.finrank ℚ K) ^ 2 := by
  have hdvd := totient_period_dvd_factorial_mul_finrank K hU_unitary hU hn
  have hpos : 0 < d.factorial * Module.finrank ℚ K :=
    Nat.mul_pos (Nat.factorial_pos d) Module.finrank_pos
  have hle : n.totient ≤ d.factorial * Module.finrank ℚ K := Nat.le_of_dvd hpos hdvd
  exact (le_two_mul_totient_sq hn.pos).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hle 2))

end TotientBounds

/-! ### Prime-Factor Classification for `φ(n) ∣ 768` -/

section Classification768

/-- The ten primes `p` satisfying `(p - 1) ∣ 768`. -/
def primes768 : Finset ℕ := {2, 3, 5, 7, 13, 17, 97, 193, 257, 769}

theorem primes768_def :
    primes768 = ({2, 3, 5, 7, 13, 17, 97, 193, 257, 769} : Finset ℕ) := by rfl

/-- The five primes `p` with `(p - 1) ∣ 768` and `3 ∣ p - 1`. -/
def odd3Primes768 : Finset ℕ := {7, 13, 97, 193, 769}

theorem odd3Primes768_def : odd3Primes768 = ({7, 13, 97, 193, 769} : Finset ℕ) := by rfl

private theorem mem_primes768_of_prime_sub_one_dvd {p : ℕ} (hp : p.Prime)
    (hdvd : p - 1 ∣ 768) : p ∈ primes768 := by
  set d := p - 1
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hp.one_lt
  have hp_eq : p = d + 1 := (Nat.sub_add_cancel hp.pos).symm
  have hd768 : d ∣ 2 ^ 8 * 3 := by simpa using hdvd
  have hsub : d.factorization.support ⊆ {2, 3} := by
    intro q hq; rw [Nat.support_factorization] at hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    rcases hqp.dvd_mul.mp ((Nat.dvd_of_mem_primeFactors hq).trans hd768) with hq2 | hq3
    · have h2 := hqp.dvd_of_dvd_pow hq2
      rw [Nat.dvd_prime Nat.prime_two] at h2; simp [h2.resolve_left hqp.ne_one]
    · rw [Nat.dvd_prime (by decide : Nat.Prime 3)] at hq3; simp [hq3.resolve_left hqp.ne_one]
  have hd_eq : d = 2 ^ d.factorization 2 * 3 ^ d.factorization 3 := by
    have hprod := Nat.prod_factorization_pow_eq_self hd_pos.ne'
    rw [Finsupp.prod_of_support_subset _ hsub _ (fun _ _ ↦ pow_zero _),
      Finset.prod_pair (by decide : (2 : ℕ) ≠ 3)] at hprod
    exact hprod.symm
  have ha : d.factorization 2 < 9 := by
    have h2pow : 2 ^ d.factorization 2 ∣ 2 ^ 8 * 3 := (Nat.ordProj_dvd d 2).trans hd768
    have hle := (Nat.pow_dvd_pow_iff_le_right one_lt_two).mp
      (((by decide : Nat.Coprime 2 3).pow_left _).dvd_of_dvd_mul_right h2pow)
    omega
  have hb : d.factorization 3 < 2 := by
    have h3pow : 3 ^ d.factorization 3 ∣ 3 ^ 1 * 2 ^ 8 := by
      simpa [mul_comm] using (Nat.ordProj_dvd d 3).trans hd768
    have hle := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mp
      (((by decide : Nat.Coprime 3 (2 ^ 8)).pow_left _).dvd_of_dvd_mul_right h3pow)
    omega
  have h18 : ∀ a ∈ Finset.range 9, ∀ b ∈ Finset.range 2,
      2 ^ a * 3 ^ b + 1 ∈ ({2, 3, 5, 7, 13, 17, 97, 193, 257, 769} : Finset ℕ) ∨
        ∃ k ∈ ([2, 3, 5, 7] : List ℕ), k ∣ 2 ^ a * 3 ^ b + 1 ∧ k < 2 ^ a * 3 ^ b + 1 := by
    decide
  rw [primes768_def, hp_eq, hd_eq]
  rcases h18 _ (Finset.mem_range.mpr ha) _ (Finset.mem_range.mpr hb) with
      hmem | ⟨k, hkL, hkdvd, hklt⟩
  · exact hmem
  · exfalso
    have hk2 : 2 ≤ k := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hkL; omega
    have hp' : (2 ^ d.factorization 2 * 3 ^ d.factorization 3 + 1).Prime := hd_eq ▸ hp_eq ▸ hp
    rcases hp'.eq_one_or_self_of_dvd k hkdvd with rfl | rfl <;> omega

private theorem prime_pow_totient_dvd_768 {n p : ℕ} (hn : 0 < n) (htot : n.totient ∣ 768)
    (hp : p ∈ n.primeFactors) : p ^ (n.factorization p - 1) * (p - 1) ∣ 768 := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hk_pos : 0 < n.factorization p :=
    hpp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hp)
  have htot_dvd : (p ^ n.factorization p).totient ∣ 768 :=
    (Nat.totient_dvd_of_dvd (Nat.ordProj_dvd n p)).trans htot
  rwa [Nat.totient_prime_pow hpp hk_pos] at htot_dvd

/-- If `n > 0` and `n.totient ∣ 768`, every prime factor of `n` belongs to `primes768`. -/
theorem mem_primes768_of_prime_dvd_of_totient_dvd {n p : ℕ} (hn : 0 < n)
    (htot : n.totient ∣ 768) (hp : p ∈ n.primeFactors) : p ∈ primes768 :=
  mem_primes768_of_prime_sub_one_dvd (Nat.prime_of_mem_primeFactors hp)
    ((dvd_mul_left _ _).trans (prime_pow_totient_dvd_768 hn htot hp))

private theorem factorization_eq_zero_of_notMem {n p : ℕ} (hp : p ∉ n.primeFactors) :
    n.factorization p = 0 :=
  Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])

/-- Exponent upper bounds on all primes in `primes768` whenever `0 < n` and `n.totient ∣ 768`. -/
theorem factorization_le_of_totient_dvd_768 {n : ℕ} (hn : 0 < n) (htot : n.totient ∣ 768) :
    n.factorization 2 ≤ 9 ∧ n.factorization 3 ≤ 2 ∧ n.factorization 5 ≤ 1 ∧
      n.factorization 17 ≤ 1 ∧ n.factorization 257 ≤ 1 ∧
      ∀ p ∈ odd3Primes768, n.factorization p ≤ 1 := by
  have h2 : n.factorization 2 ≤ 9 := by
    by_cases hp : 2 ∈ n.primeFactors
    · have hdiv : 2 ^ (n.factorization 2 - 1) ∣ 2 ^ 8 * 3 := by
        simpa using (dvd_mul_right _ (2 - 1)).trans (prime_pow_totient_dvd_768 hn htot hp)
      have hdvd2 := ((by decide : Nat.Coprime 2 3).pow_left _).dvd_of_dvd_mul_right hdiv
      have hle := (Nat.pow_dvd_pow_iff_le_right one_lt_two).mp hdvd2; omega
    · rw [factorization_eq_zero_of_notMem hp]; omega
  have h3 : n.factorization 3 ≤ 2 := by
    by_cases hp : 3 ∈ n.primeFactors
    · have hdiv : 3 ^ (n.factorization 3 - 1) ∣ 3 ^ 1 * 2 ^ 8 := by
        simpa [mul_comm] using
          (dvd_mul_right _ (3 - 1)).trans (prime_pow_totient_dvd_768 hn htot hp)
      have hdvd3 := ((by decide : Nat.Coprime 3 (2 ^ 8)).pow_left _).dvd_of_dvd_mul_right hdiv
      have hle := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mp hdvd3; omega
    · rw [factorization_eq_zero_of_notMem hp]; omega
  have hle_one_of_cop : ∀ p : ℕ, 1 < p → p.Coprime 768 → n.factorization p ≤ 1 := by
    intro p hp1 hcop
    by_cases hmem : p ∈ n.primeFactors
    · have hdiv : p ^ (n.factorization p - 1) ∣ 768 * 1 := by
        simpa using (dvd_mul_right _ _).trans (prime_pow_totient_dvd_768 hn htot hmem)
      have heq1 := Nat.eq_one_of_dvd_one ((hcop.pow_left _).dvd_of_dvd_mul_left hdiv)
      have hexp0 : n.factorization p - 1 = 0 := by
        by_contra hne; have hgt := one_lt_pow₀ hp1 hne; omega
      omega
    · rw [factorization_eq_zero_of_notMem hmem]; omega
  refine ⟨h2, h3, hle_one_of_cop 5 (by decide) (by decide),
    hle_one_of_cop 17 (by decide) (by decide), hle_one_of_cop 257 (by decide) (by decide), ?_⟩
  intro p hp
  simp only [odd3Primes768_def, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact hle_one_of_cop _ (by decide) (by decide)

/-- At most one prime from `odd3Primes768 = {7, 13, 97, 193, 769}` can divide `n` when
`n.totient ∣ 768`. -/
theorem eq_of_mem_primeFactors_odd3 {n p q : ℕ} (htot : n.totient ∣ 768)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
    (hp3 : p ∈ odd3Primes768) (hq3 : q ∈ odd3Primes768) : p = q := by
  by_contra hne
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hcop : p.Coprime q := (Nat.coprime_primes hpp hqp).mpr hne
  have hpq_dvd := hcop.mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hq)
  have htot_pq : (p - 1) * (q - 1) ∣ 768 := by
    have h := (Nat.totient_dvd_of_dvd hpq_dvd).trans htot
    rwa [Nat.totient_mul hcop, Nat.totient_prime hpp, Nat.totient_prime hqp] at h
  have h3_dvd : ∀ r ∈ odd3Primes768, 3 ∣ r - 1 := by rw [odd3Primes768_def]; decide
  exact absurd ((mul_dvd_mul (h3_dvd p hp3) (h3_dvd q hq3)).trans htot_pq) (by decide)

end Classification768

/-! ### Explicit Prime-Power Candidate Enumeration -/

section Enumeration

/-- Filter-multiply a list of `(n, φ(n))` pairs by `(p^k, φ(p^k))` options, keeping only
products whose totient formula divides `B`. -/
def stepPairs (B : ℕ) (L P : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  L.foldl (fun acc p ↦ P.foldl (fun a q ↦
    if p.2 * q.2 ∣ B then (p.1 * q.1, p.2 * q.2) :: a else a) acc) []

theorem stepPairs_def (B : ℕ) (L P : List (ℕ × ℕ)) :
    stepPairs B L P = L.foldl (fun acc p ↦ P.foldl (fun a q ↦
      if p.2 * q.2 ∣ B then (p.1 * q.1, p.2 * q.2) :: a else a) acc) [] := by rfl

private def pow2Pairs : List (ℕ × ℕ) :=
  (List.range 10).map fun k ↦ (2 ^ k, if k = 0 then 1 else 2 ^ (k - 1))

private def pow3Pairs : List (ℕ × ℕ) := [(1, 1), (3, 2), (9, 6)]
private def pow5Pairs : List (ℕ × ℕ) := [(1, 1), (5, 4)]
private def pow17Pairs : List (ℕ × ℕ) := [(1, 1), (17, 16)]
private def pow257Pairs : List (ℕ × ℕ) := [(1, 1), (257, 256)]
private def odd3Pairs : List (ℕ × ℕ) :=
  [(1, 1), (7, 6), (13, 12), (97, 96), (193, 192), (769, 768)]

/-- Computable list of `(n, φ(n))` pairs for all `n > 0` with `φ(n) ∣ B` when `B ∣ 768`. -/
def candPairs (B : ℕ) : List (ℕ × ℕ) :=
  let L1 := stepPairs B [(1, 1)] pow2Pairs
  let L2 := stepPairs B L1 pow3Pairs
  let L3 := stepPairs B L2 pow5Pairs
  let L4 := stepPairs B L3 pow17Pairs
  stepPairs B (stepPairs B L4 pow257Pairs) odd3Pairs

/-- Explicit computable `Finset ℕ` of candidates `{n > 0 | φ(n) ∣ B}` for `B ∣ 768`. -/
def candFinset (B : ℕ) : Finset ℕ := ((candPairs B).map Prod.fst).toFinset

theorem candFinset_def (B : ℕ) :
    candFinset B = ((candPairs B).map Prod.fst).toFinset := by rfl

private theorem mem_foldl_inner (B : ℕ) (P : List (ℕ × ℕ)) (p : ℕ × ℕ)
    (acc : List (ℕ × ℕ)) (r : ℕ × ℕ) :
    r ∈ P.foldl (fun a q ↦ if p.2 * q.2 ∣ B then (p.1 * q.1, p.2 * q.2) :: a else a) acc ↔
      r ∈ acc ∨ ∃ q ∈ P, p.2 * q.2 ∣ B ∧ r = (p.1 * q.1, p.2 * q.2) := by
  induction P generalizing acc with
  | nil => simp
  | cons q qs ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases hd : p.2 * q.2 ∣ B <;> simp only [hd, ↓reduceIte, List.mem_cons]
    · constructor
      · rintro ((rfl | h) | ⟨q', hq', h⟩)
        · exact Or.inr ⟨q, Or.inl rfl, hd, rfl⟩
        · exact Or.inl h
        · exact Or.inr ⟨q', Or.inr hq', h⟩
      · rintro (h | ⟨q', rfl | hq', h⟩)
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl h.2)
        · exact Or.inr ⟨q', hq', h⟩
    · constructor
      · rintro (h | ⟨q', hq', h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨q', Or.inr hq', h⟩
      · rintro (h | ⟨q', rfl | hq', h⟩)
        · exact Or.inl h
        · exact absurd h.1 hd
        · exact Or.inr ⟨q', hq', h⟩

private theorem mem_stepPairs_iff (B : ℕ) (L P : List (ℕ × ℕ)) (r : ℕ × ℕ) :
    r ∈ stepPairs B L P ↔ ∃ p ∈ L, ∃ q ∈ P, p.2 * q.2 ∣ B ∧ r = (p.1 * q.1, p.2 * q.2) := by
  have hgen : ∀ acc : List (ℕ × ℕ),
      r ∈ L.foldl (fun acc p ↦ P.foldl (fun a q ↦
        if p.2 * q.2 ∣ B then (p.1 * q.1, p.2 * q.2) :: a else a) acc) acc ↔
        r ∈ acc ∨ ∃ p ∈ L, ∃ q ∈ P, p.2 * q.2 ∣ B ∧ r = (p.1 * q.1, p.2 * q.2) := by
    induction L with
    | nil => intro acc; simp
    | cons p ps ih =>
      intro acc
      simp only [List.foldl_cons, ih, mem_foldl_inner, List.mem_cons]
      constructor
      · rintro ((h | ⟨q, hq, hd, rfl⟩) | ⟨p', hp', q, hq, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨p, Or.inl rfl, q, hq, hd, rfl⟩
        · exact Or.inr ⟨p', Or.inr hp', q, hq, h⟩
      · rintro (h | ⟨p', rfl | hp', q, hq, h⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ⟨q, hq, h⟩)
        · exact Or.inr ⟨p', hp', q, hq, h⟩
  rw [stepPairs_def]; simpa using hgen []

private theorem mem_stepPairs_of_mem {B : ℕ} {L P : List (ℕ × ℕ)} {x fx y fy : ℕ}
    (hx : (x, fx) ∈ L) (hy : (y, fy) ∈ P) (hdvd : fx * fy ∣ B) :
    (x * y, fx * fy) ∈ stepPairs B L P :=
  (mem_stepPairs_iff B L P (x * y, fx * fy)).mpr ⟨(x, fx), hx, (y, fy), hy, hdvd, rfl⟩

private theorem stepPairs_sound {B M_L M_P : ℕ} {L P : List (ℕ × ℕ)}
    (hcop : M_L.Coprime M_P)
    (hL : ∀ p ∈ L, 0 < p.1 ∧ p.1 ∣ M_L ∧ p.1.totient = p.2)
    (hP : ∀ q ∈ P, 0 < q.1 ∧ q.1 ∣ M_P ∧ q.1.totient = q.2) :
    ∀ r ∈ stepPairs B L P, 0 < r.1 ∧ r.1 ∣ M_L * M_P ∧ r.1.totient = r.2 ∧ r.2 ∣ B := by
  intro r hr; rw [mem_stepPairs_iff] at hr
  rcases hr with ⟨⟨x, fx⟩, hxL, ⟨y, fy⟩, hyP, hdvd, rfl⟩
  rcases hL (x, fx) hxL with ⟨hx0, hxM, hxtot⟩
  rcases hP (y, fy) hyP with ⟨hy0, hyM, hytot⟩
  refine ⟨Nat.mul_pos hx0 hy0, mul_dvd_mul hxM hyM, ?_, hdvd⟩
  rw [Nat.totient_mul ((hcop.coprime_dvd_left hxM).coprime_dvd_right hyM), hxtot, hytot]

private theorem pow2Pairs_sound :
    ∀ p ∈ pow2Pairs, 0 < p.1 ∧ p.1 ∣ 512 ∧ p.1.totient = p.2 := by
  intro p hp; rw [pow2Pairs, List.mem_map] at hp; rcases hp with ⟨k, hk, rfl⟩
  rw [List.mem_range] at hk
  refine ⟨pow_pos (by decide) k, (pow_dvd_pow 2 (show k ≤ 9 by omega)).trans (by norm_num), ?_⟩
  cases k with
  | zero => simp
  | succ m => simp [Nat.totient_prime_pow_succ Nat.prime_two m]

private theorem pow3Pairs_sound :
    ∀ p ∈ pow3Pairs, 0 < p.1 ∧ p.1 ∣ 9 ∧ p.1.totient = p.2 := by
  intro p hp; simp only [pow3Pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨by decide, by decide, Nat.totient_one⟩
  · exact ⟨by decide, by decide, Nat.totient_prime (by decide)⟩
  · have h9 : (9 : ℕ).totient = 6 := by
      rw [show (9 : ℕ) = 3 ^ (1 + 1) by norm_num,
        Nat.totient_prime_pow_succ (by decide : Nat.Prime 3) 1]; norm_num
    exact ⟨by decide, by decide, h9⟩

private theorem pow5Pairs_sound :
    ∀ p ∈ pow5Pairs, 0 < p.1 ∧ p.1 ∣ 5 ∧ p.1.totient = p.2 := by
  intro p hp; simp only [pow5Pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨by decide, by decide, Nat.totient_one⟩
  · exact ⟨by decide, by decide, Nat.totient_prime (by decide)⟩

private theorem pow17Pairs_sound :
    ∀ p ∈ pow17Pairs, 0 < p.1 ∧ p.1 ∣ 17 ∧ p.1.totient = p.2 := by
  intro p hp; simp only [pow17Pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨by decide, by decide, Nat.totient_one⟩
  · exact ⟨by decide, by decide, Nat.totient_prime (by decide)⟩

private theorem pow257Pairs_sound :
    ∀ p ∈ pow257Pairs, 0 < p.1 ∧ p.1 ∣ 257 ∧ p.1.totient = p.2 := by
  intro p hp; simp only [pow257Pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨by decide, by decide, Nat.totient_one⟩
  · exact ⟨by decide, by decide, Nat.totient_prime (by norm_num)⟩

private theorem odd3Pairs_sound :
    ∀ p ∈ odd3Pairs, 0 < p.1 ∧ p.1 ∣ 7 * 13 * 97 * 193 * 769 ∧ p.1.totient = p.2 := by
  intro p hp; simp only [odd3Pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, Nat.totient_one⟩
  all_goals exact ⟨by decide, by decide, Nat.totient_prime (by norm_num)⟩

private theorem candPairs_sound {B : ℕ} :
    ∀ p ∈ candPairs B, 0 < p.1 ∧ p.1.totient = p.2 ∧ p.2 ∣ B := by
  have hL0 : ∀ p ∈ ([(1, 1)] : List (ℕ × ℕ)), 0 < p.1 ∧ p.1 ∣ 1 ∧ p.1.totient = p.2 := by
    intro p hp; rw [List.mem_singleton] at hp; subst hp
    exact ⟨by decide, by decide, Nat.totient_one⟩
  have h1 := stepPairs_sound (B := B) (by decide : Nat.Coprime 1 512) hL0 pow2Pairs_sound
  have h2 := stepPairs_sound (B := B) (by decide : Nat.Coprime (1 * 512) 9)
    (fun p hp ↦ ⟨(h1 p hp).1, (h1 p hp).2.1, (h1 p hp).2.2.1⟩) pow3Pairs_sound
  have h3 := stepPairs_sound (B := B) (by decide : Nat.Coprime (1 * 512 * 9) 5)
    (fun p hp ↦ ⟨(h2 p hp).1, (h2 p hp).2.1, (h2 p hp).2.2.1⟩) pow5Pairs_sound
  have h4 := stepPairs_sound (B := B) (by decide : Nat.Coprime (1 * 512 * 9 * 5) 17)
    (fun p hp ↦ ⟨(h3 p hp).1, (h3 p hp).2.1, (h3 p hp).2.2.1⟩) pow17Pairs_sound
  have h5 := stepPairs_sound (B := B) (by decide : Nat.Coprime (1 * 512 * 9 * 5 * 17) 257)
    (fun p hp ↦ ⟨(h4 p hp).1, (h4 p hp).2.1, (h4 p hp).2.2.1⟩) pow257Pairs_sound
  have h6 := stepPairs_sound (B := B)
    (by decide : Nat.Coprime (1 * 512 * 9 * 5 * 17 * 257) (7 * 13 * 97 * 193 * 769))
    (fun p hp ↦ ⟨(h5 p hp).1, (h5 p hp).2.1, (h5 p hp).2.2.1⟩) odd3Pairs_sound
  exact fun p hp ↦ ⟨(h6 p hp).1, (h6 p hp).2.2.1, (h6 p hp).2.2.2⟩

private theorem mem_pow2Pairs {k : ℕ} (hk : k ≤ 9) :
    (2 ^ k, (2 ^ k).totient) ∈ pow2Pairs := by
  rw [pow2Pairs, List.mem_map]; refine ⟨k, List.mem_range.mpr (by omega), ?_⟩
  cases k with
  | zero => simp
  | succ m => simp [Nat.totient_prime_pow_succ Nat.prime_two m]

private theorem mem_candPairs_of_totient_dvd {B n : ℕ} (hn : 0 < n) (htotB : n.totient ∣ B)
    (hB768 : B ∣ 768) : (n, n.totient) ∈ candPairs B := by
  have htot768 : n.totient ∣ 768 := htotB.trans hB768
  have hsub : n.factorization.support ⊆ primes768 := by
    rw [Nat.support_factorization]
    exact fun p hp ↦ mem_primes768_of_prime_dvd_of_totient_dvd hn htot768 hp
  rcases factorization_le_of_totient_dvd_768 hn htot768 with ⟨ha, hb, hc, hd, he, hodd3_le⟩
  set x1 := 2 ^ n.factorization 2; set x2 := 3 ^ n.factorization 3
  set x3 := 5 ^ n.factorization 5; set x4 := 17 ^ n.factorization 17
  set x5 := 257 ^ n.factorization 257
  set x6 := ∏ p ∈ odd3Primes768, p ^ n.factorization p
  have hn_prod : n = x1 * x2 * x3 * x4 * x5 * x6 := by
    have hprod_sub : n.factorization.prod (· ^ ·) = ∏ p ∈ primes768, p ^ n.factorization p :=
      Finsupp.prod_of_support_subset _ hsub _ (fun _ _ ↦ pow_zero _)
    have hsplit : primes768 = {2, 3, 5, 17, 257} ∪ odd3Primes768 := by
      rw [primes768_def, odd3Primes768_def]; decide
    have hdisj : Disjoint ({2, 3, 5, 17, 257} : Finset ℕ) odd3Primes768 := by
      rw [odd3Primes768_def]; decide
    rw [← Nat.prod_factorization_pow_eq_self hn.ne', hprod_sub, hsplit, Finset.prod_union hdisj]
    have hexpand : ∏ p ∈ ({2, 3, 5, 17, 257} : Finset ℕ), p ^ n.factorization p =
        x1 * x2 * x3 * x4 * x5 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rw [hexpand]
  have hx6_mem : (x6, x6.totient) ∈ odd3Pairs := by
    by_cases hex : ∃ q ∈ odd3Primes768, q ∈ n.primeFactors
    · rcases hex with ⟨q, hq_odd3, hq_pf⟩
      have hqp := Nat.prime_of_mem_primeFactors hq_pf
      have hq_pos := hqp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hq_pf)
      have hq_eq1 : n.factorization q = 1 := by have := hodd3_le q hq_odd3; omega
      have hx6_eq : x6 = q := by
        dsimp [x6]; rw [Finset.prod_eq_single q]
        · rw [hq_eq1, pow_one]
        · intro p hp_odd3 hpq
          have hp_not : p ∉ n.primeFactors := fun hp_pf ↦
            hpq (eq_of_mem_primeFactors_odd3 htot768 hp_pf hq_pf hp_odd3 hq_odd3)
          simp [factorization_eq_zero_of_notMem hp_not]
        · intro hnot; exact absurd hq_odd3 hnot
      rw [odd3Primes768_def] at hq_odd3; rw [hx6_eq, Nat.totient_prime hqp]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq_odd3
      rcases hq_odd3 with rfl | rfl | rfl | rfl | rfl <;> simp [odd3Pairs]
    · push Not at hex
      have hx6_eq : x6 = 1 :=
        Finset.prod_eq_one fun p hp ↦ by simp [factorization_eq_zero_of_notMem (hex p hp)]
      simp [hx6_eq, odd3Pairs]
  have hx1_mem : (x1, x1.totient) ∈ pow2Pairs := mem_pow2Pairs ha
  have hx2_mem : (x2, x2.totient) ∈ pow3Pairs := by
    dsimp [x2]
    rcases (by omega : n.factorization 3 = 0 ∨ n.factorization 3 = 1 ∨ n.factorization 3 = 2) with
      h | h | h
    · simp [h, pow3Pairs]
    · simp [h, pow3Pairs, Nat.totient_prime (by decide : Nat.Prime 3)]
    · have h9 : (9 : ℕ).totient = 6 := by
        rw [show (9 : ℕ) = 3 ^ (1 + 1) by norm_num,
          Nat.totient_prime_pow_succ (by decide : Nat.Prime 3) 1]; norm_num
      simp [h, pow3Pairs, h9]
  have hx3_mem : (x3, x3.totient) ∈ pow5Pairs := by
    dsimp [x3]; rcases (by omega : n.factorization 5 = 0 ∨ n.factorization 5 = 1) with h | h <;>
      simp [h, pow5Pairs, Nat.totient_prime (by decide : Nat.Prime 5)]
  have hx4_mem : (x4, x4.totient) ∈ pow17Pairs := by
    dsimp [x4]; rcases (by omega : n.factorization 17 = 0 ∨ n.factorization 17 = 1) with h | h <;>
      simp [h, pow17Pairs, Nat.totient_prime (by decide : Nat.Prime 17)]
  have hx5_mem : (x5, x5.totient) ∈ pow257Pairs := by
    dsimp [x5]; rcases (by omega : n.factorization 257 = 0 ∨ n.factorization 257 = 1) with h | h <;>
      simp [h, pow257Pairs, Nat.totient_prime (by norm_num : Nat.Prime 257)]
  have d1 := (pow2Pairs_sound _ hx1_mem).2.1; have d2 := (pow3Pairs_sound _ hx2_mem).2.1
  have d3 := (pow5Pairs_sound _ hx3_mem).2.1; have d4 := (pow17Pairs_sound _ hx4_mem).2.1
  have d5 := (pow257Pairs_sound _ hx5_mem).2.1; have d6 := (odd3Pairs_sound _ hx6_mem).2.1
  have c12 : x1.Coprime x2 :=
    (by decide : Nat.Coprime 512 9).coprime_dvd_left d1 |>.coprime_dvd_right d2
  have c123 : (x1 * x2).Coprime x3 := (by decide : Nat.Coprime (512 * 9) 5).coprime_dvd_left
    (mul_dvd_mul d1 d2) |>.coprime_dvd_right d3
  have c1234 : (x1 * x2 * x3).Coprime x4 :=
    (by decide : Nat.Coprime (512 * 9 * 5) 17).coprime_dvd_left
      (mul_dvd_mul (mul_dvd_mul d1 d2) d3) |>.coprime_dvd_right d4
  have c12345 : (x1 * x2 * x3 * x4).Coprime x5 :=
    (by decide : Nat.Coprime (512 * 9 * 5 * 17) 257).coprime_dvd_left
      (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul d1 d2) d3) d4) |>.coprime_dvd_right d5
  have c123456 : (x1 * x2 * x3 * x4 * x5).Coprime x6 :=
    (by decide : Nat.Coprime (512 * 9 * 5 * 17 * 257) (7 * 13 * 97 * 193 * 769)).coprime_dvd_left
      (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul d1 d2) d3) d4) d5)
      |>.coprime_dvd_right d6
  have htot_eq : n.totient =
      x1.totient * x2.totient * x3.totient * x4.totient * x5.totient * x6.totient := by
    rw [hn_prod, Nat.totient_mul c123456, Nat.totient_mul c12345,
      Nat.totient_mul c1234, Nat.totient_mul c123, Nat.totient_mul c12]
  have f6 : x1.totient * x2.totient * x3.totient * x4.totient * x5.totient * x6.totient ∣ B :=
    htot_eq ▸ htotB
  have f5 := (dvd_mul_right _ x6.totient).trans f6; have f4 := (dvd_mul_right _ x5.totient).trans f5
  have f3 := (dvd_mul_right _ x4.totient).trans f4; have f2 := (dvd_mul_right _ x3.totient).trans f3
  have f1 : 1 * x1.totient ∣ B := by simpa using (dvd_mul_right _ x2.totient).trans f2
  have hm1 := mem_stepPairs_of_mem (B := B) (L := [(1, 1)]) (x := 1) (fx := 1) (by simp) hx1_mem f1
  simp only [one_mul] at hm1
  have hm6 := mem_stepPairs_of_mem (B := B)
    (mem_stepPairs_of_mem (mem_stepPairs_of_mem (mem_stepPairs_of_mem
      (mem_stepPairs_of_mem hm1 hx2_mem f2) hx3_mem f3) hx4_mem f4) hx5_mem f5) hx6_mem f6
  rwa [← hn_prod, ← htot_eq] at hm6

/-- For every positive divisor `B` of `768`, `totientDivisorSet B` coincides with the explicitly
generated prime-power set `candFinset B`. -/
theorem totientDivisorSet_eq_candFinset {B : ℕ} (hB0 : 0 < B) (hB : B ∣ 768) :
    totientDivisorSet B = candFinset B := by
  ext n
  rw [mem_totientDivisorSet_iff hB0, candFinset_def, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨hn, htot⟩; exact ⟨(n, n.totient), mem_candPairs_of_totient_dvd hn htot hB, rfl⟩
  · rintro ⟨⟨m, fm⟩, hm, rfl⟩
    rcases candPairs_sound (m, fm) hm with ⟨hm0, htot, hdvd⟩; exact ⟨hm0, htot ▸ hdvd⟩

end Enumeration

/-! ### Exact Candidate Sets for `B = 384` and `B = 768` -/

section ConcreteCases

private inductive NatBST
  | leaf | node (left : NatBST) (val : ℕ) (right : NatBST)

private def NatBST.insert (v : ℕ) : NatBST → NatBST
  | .leaf => .node .leaf v .leaf
  | .node l x r =>
    if Nat.blt v x then .node (l.insert v) x r
    else if Nat.blt x v then .node l x (r.insert v)
    else .node l x r

private def NatBST.mem (v : ℕ) : NatBST → Prop
  | .leaf => False
  | .node l x r => v = x ∨ l.mem v ∨ r.mem v

private def NatBST.toListAux : NatBST → List ℕ → List ℕ
  | .leaf, acc => acc
  | .node l x r, acc => l.toListAux (x :: r.toListAux acc)

private theorem NatBST.mem_toListAux (v : ℕ) (t : NatBST) (acc : List ℕ) :
    v ∈ t.toListAux acc ↔ t.mem v ∨ v ∈ acc := by
  induction t generalizing acc with
  | leaf => simp [NatBST.toListAux, NatBST.mem]
  | node l x r ihl ihr => simp only [NatBST.toListAux, NatBST.mem, ihl, List.mem_cons, ihr]; tauto

private theorem NatBST.mem_insert (v w : ℕ) (t : NatBST) :
    (t.insert w).mem v ↔ v = w ∨ t.mem v := by
  induction t with
  | leaf => simp [NatBST.insert, NatBST.mem]
  | node l x r ihl ihr =>
    simp only [NatBST.insert]
    split_ifs with h1 h2
    · simp only [NatBST.mem, ihl]; tauto
    · simp only [NatBST.mem, ihr]; tauto
    · rw [Nat.blt_eq] at h1 h2; obtain rfl : w = x := by omega
      simp only [NatBST.mem]; tauto

private theorem NatBST.mem_foldl (l : List ℕ) (t : NatBST) (v : ℕ) :
    (l.foldl (fun acc x ↦ acc.insert x) t).mem v ↔ v ∈ l ∨ t.mem v := by
  induction l generalizing t with
  | nil => simp
  | cons a as ih => simp only [List.foldl_cons, ih, NatBST.mem_insert, List.mem_cons]; tauto

private theorem toFinset_eq_of_bst {l₁ l₂ : List ℕ}
    (h : (l₁.foldl (fun (acc : NatBST) x ↦ acc.insert x) NatBST.leaf).toListAux [] = l₂) :
    l₁.toFinset = l₂.toFinset := by
  ext v; rw [List.mem_toFinset, List.mem_toFinset, ← h, NatBST.mem_toListAux, NatBST.mem_foldl]
  simp [NatBST.mem]

private def isStrictSortedBool : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => Nat.blt a b && isStrictSortedBool (b :: t)

private theorem isChain_of_isStrictSortedBool {l : List ℕ}
    (h : isStrictSortedBool l = true) : l.IsChain (· < ·) := by
  match l with
  | [] | [_] => simp
  | a :: b :: t =>
    simp only [isStrictSortedBool, Bool.and_eq_true, Nat.blt_eq] at h
    exact List.isChain_cons_cons.mpr ⟨h.1, isChain_of_isStrictSortedBool h.2⟩

private theorem toFinset_card_of_split {l : List ℕ}
    (h1 : isStrictSortedBool (l.take 100) = true)
    (h2 : isStrictSortedBool (l.drop 100) = true)
    (hmid : (match (l.take 100).getLast?, (l.drop 100).head? with
      | some a, some b => Nat.blt a b | _, _ => true) = true) :
    l.toFinset.card = l.length := by
  have hc : l.IsChain (· < ·) := by
    rw [← List.take_append_drop 100 l]
    refine List.IsChain.append (isChain_of_isStrictSortedBool h1)
      (isChain_of_isStrictSortedBool h2) fun a ha b hb ↦ ?_
    rw [Option.mem_def.mp ha, Option.mem_def.mp hb] at hmid; exact Nat.blt_eq.mp hmid
  exact List.toFinset_card_of_nodup (List.nodup_iff_pairwise_ne.mpr (hc.pairwise.imp ne_of_lt))

private theorem all_le_of_split {l : List ℕ} {M : ℕ}
    (h1 : (l.take 100).all (fun x ↦ Nat.ble x M) = true)
    (h2 : (l.drop 100).all (fun x ↦ Nat.ble x M) = true) : ∀ n ∈ l, n ≤ M := by
  have h : l.all (fun x ↦ Nat.ble x M) = true := by
    rw [← List.take_append_drop 100 l, List.all_append, Bool.and_eq_true]; exact ⟨h1, h2⟩
  exact fun n hn ↦ Nat.ble_eq.mp (List.all_eq_true.mp h n hn)

private def isMergeBool : List ℕ → List ℕ → List ℕ → Bool
  | [], [], [] => true
  | [], y :: ys, z :: zs => Nat.beq y z && isMergeBool [] ys zs
  | x :: xs, [], z :: zs => Nat.beq x z && isMergeBool xs [] zs
  | x :: xs, y :: ys, z :: zs =>
    if Nat.blt x y then Nat.beq x z && isMergeBool xs (y :: ys) zs
    else Nat.beq y z && isMergeBool (x :: xs) ys zs
  | _, _, _ => false

private theorem mem_of_isMergeBool {xs ys zs : List ℕ} (h : isMergeBool xs ys zs = true)
    (v : ℕ) : v ∈ zs ↔ v ∈ xs ∨ v ∈ ys := by
  induction zs generalizing xs ys with
  | nil => cases xs <;> cases ys <;> simp_all [isMergeBool]
  | cons z zs ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => simp [isMergeBool] at h
      | cons y ys =>
        simp only [isMergeBool, Bool.and_eq_true] at h
        obtain rfl := Nat.eq_of_beq_eq_true h.1; simp [ih h.2]
    | cons x xs =>
      cases ys with
      | nil =>
        simp only [isMergeBool, Bool.and_eq_true] at h
        obtain rfl := Nat.eq_of_beq_eq_true h.1; simp [ih h.2]
      | cons y ys =>
        simp only [isMergeBool] at h
        split_ifs at h <;> simp only [Bool.and_eq_true] at h <;>
          [obtain rfl := Nat.eq_of_beq_eq_true h.1; obtain rfl := Nat.eq_of_beq_eq_true h.1] <;>
          simp only [List.mem_cons, ih h.2] <;> tauto

private theorem toFinset_union_of_isMergeBool {xs ys zs : List ℕ}
    (h : isMergeBool xs ys zs = true) : xs.toFinset ∪ ys.toFinset = zs.toFinset := by
  ext v; simp only [Finset.mem_union, List.mem_toFinset, mem_of_isMergeBool h]

private theorem list_split4 {α : Type*} (a b c : ℕ) (l : List α) :
    l = l.take a ++ (l.drop a).take b ++ (l.drop (a + b)).take c ++ l.drop (a + b + c) := by
  have h1 : (l.drop a).drop b = l.drop (a + b) := List.drop_drop
  have h2 : (l.drop (a + b)).drop c = l.drop (a + b + c) := List.drop_drop
  simp only [List.append_assoc]
  rw [← h2, List.take_append_drop, ← h1, List.take_append_drop, List.take_append_drop]

private theorem toFinset_union_of_isMergeBool_4 {a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℕ}
    {xs ys zs : List ℕ}
    (h1 : isMergeBool (xs.take a1) (ys.take b1) (zs.take c1) = true)
    (h2 : isMergeBool ((xs.drop a1).take a2) ((ys.drop b1).take b2)
      ((zs.drop c1).take c2) = true)
    (h3 : isMergeBool ((xs.drop (a1 + a2)).take a3) ((ys.drop (b1 + b2)).take b3)
      ((zs.drop (c1 + c2)).take c3) = true)
    (h4 : isMergeBool (xs.drop (a1 + a2 + a3)) (ys.drop (b1 + b2 + b3))
      (zs.drop (c1 + c2 + c3)) = true) : xs.toFinset ∪ ys.toFinset = zs.toFinset := by
  have hx := congrArg List.toFinset (list_split4 a1 a2 a3 xs)
  have hy := congrArg List.toFinset (list_split4 b1 b2 b3 ys)
  have hz := congrArg List.toFinset (list_split4 c1 c2 c3 zs)
  simp only [List.toFinset_append] at hx hy hz
  rw [hx, hy, hz, ← toFinset_union_of_isMergeBool h1, ← toFinset_union_of_isMergeBool h2,
    ← toFinset_union_of_isMergeBool h3, ← toFinset_union_of_isMergeBool h4]
  ext v; simp only [Finset.mem_union]; tauto

private theorem dvd_768_iff {k : ℕ} : k ∣ 768 ↔ k ∣ 384 ∨ (256 ∣ k ∧ k ∣ 768) := by
  constructor
  · rintro ⟨m, hm⟩
    by_cases h2 : 2 ∣ m
    · obtain ⟨m', rfl⟩ := h2
      exact Or.inl ⟨m', Nat.mul_left_cancel (by decide : 0 < 2) (by rw [← mul_left_comm, ← hm])⟩
    · refine Or.inr ⟨?_, ⟨m, hm⟩⟩
      have hcop : Nat.Coprime 256 m := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).pow_left 8
      exact hcop.dvd_of_dvd_mul_right ⟨3, by rw [← hm]⟩
  · rintro (h384 | ⟨_, h768⟩)
    · exact h384.trans (by decide)
    · exact h768

private def candHigh768 : List ℕ :=
  ((candPairs 768).filter (fun p ↦ Nat.beq (p.2 % 256) 0)).map Prod.fst

private theorem candHigh768_eq :
    candHigh768.toFinset = ([257, 512, 514, 544, 640, 680, 768, 769, 816, 960, 965, 1020, 1105,
      1455, 1538, 1544, 1552, 1664, 1768, 1785, 1792, 1904, 1930, 1940, 2080, 2210, 2240, 2304,
      2316, 2328, 2380, 2448, 2496, 2652, 2688, 2856, 2880, 2910, 3060, 3120, 3360, 3570
    ] : List ℕ).toFinset :=
  toFinset_eq_of_bst rfl

private theorem totientDivisorSet_768_eq_union :
    totientDivisorSet 768 = totientDivisorSet 384 ∪ candHigh768.toFinset := by
  ext n
  rw [Finset.mem_union, mem_totientDivisorSet_iff (by decide),
    mem_totientDivisorSet_iff (by decide), candHigh768, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨hn, h768⟩
    rcases dvd_768_iff.mp h768 with h384 | ⟨h256, h768'⟩
    · exact Or.inl ⟨hn, h384⟩
    · refine Or.inr ⟨(n, n.totient), List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
      · exact mem_candPairs_of_totient_dvd hn h768' dvd_rfl
      · simpa using Nat.mod_eq_zero_of_dvd h256
  · rintro (⟨hn, h384⟩ | ⟨⟨m, fm⟩, hm, rfl⟩)
    · exact ⟨hn, h384.trans (by decide)⟩
    · rw [List.mem_filter] at hm
      rcases candPairs_sound (m, fm) hm.1 with ⟨hm0, htot, h768⟩; exact ⟨hm0, htot ▸ h768⟩

/-- Explicit enumeration of all 140 elements of `totientDivisorSet 384`. -/
theorem totientDivisorSet_384_eq :
    totientDivisorSet 384 = ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 20,
      21, 24, 26, 28, 30, 32, 34, 35, 36, 39, 40, 42, 45, 48, 51, 52, 56, 60, 64, 65, 68, 70, 72,
      78, 80, 84, 85, 90, 96, 97, 102, 104, 105, 112, 119, 120, 128, 130, 136, 140, 144, 153, 156,
      160, 168, 170, 180, 192, 193, 194, 195, 204, 208, 210, 221, 224, 238, 240, 255, 256, 260,
      272, 280, 288, 291, 306, 312, 320, 336, 340, 357, 360, 384, 386, 388, 390, 408, 416, 420,
      442, 448, 476, 480, 485, 510, 520, 560, 576, 579, 582, 595, 612, 624, 663, 672, 714, 720,
      765, 772, 776, 780, 832, 840, 884, 896, 952, 970, 1040, 1120, 1152, 1158, 1164, 1190, 1224,
      1248, 1326, 1344, 1428, 1440, 1530, 1560, 1680] : List ℕ).toFinset := by
  rw [totientDivisorSet_eq_candFinset (by decide) (by decide), candFinset_def]
  exact toFinset_eq_of_bst rfl

/-- The candidate set for `B = 384` has exact cardinality `140`. -/
theorem card_totientDivisorSet_384 : (totientDivisorSet 384).card = 140 := by
  rw [totientDivisorSet_384_eq, toFinset_card_of_split rfl rfl rfl]; rfl

/-- Discrepancy witness: the candidate set for `B = 384` does not have cardinality `141`. -/
theorem card_totientDivisorSet_384_ne_141 : (totientDivisorSet 384).card ≠ 141 := by
  rw [card_totientDivisorSet_384]; decide

/-- The maximum element of `totientDivisorSet 384` is `1680`. -/
theorem max_totientDivisorSet_384 :
    1680 ∈ totientDivisorSet 384 ∧ ∀ n ∈ totientDivisorSet 384, n ≤ 1680 := by
  rw [totientDivisorSet_384_eq]; simp only [List.mem_toFinset]
  exact ⟨by decide, all_le_of_split rfl rfl⟩

/-- The period `12` belongs to `totientDivisorSet 384`. -/
theorem twelve_mem_totientDivisorSet_384 : 12 ∈ totientDivisorSet 384 := by
  rw [totientDivisorSet_384_eq, List.mem_toFinset]; decide

/-- Explicit enumeration of all 182 elements of `totientDivisorSet 768`. -/
theorem totientDivisorSet_768_eq :
    totientDivisorSet 768 = ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 20,
      21, 24, 26, 28, 30, 32, 34, 35, 36, 39, 40, 42, 45, 48, 51, 52, 56, 60, 64, 65, 68, 70, 72,
      78, 80, 84, 85, 90, 96, 97, 102, 104, 105, 112, 119, 120, 128, 130, 136, 140, 144, 153, 156,
      160, 168, 170, 180, 192, 193, 194, 195, 204, 208, 210, 221, 224, 238, 240, 255, 256, 257,
      260, 272, 280, 288, 291, 306, 312, 320, 336, 340, 357, 360, 384, 386, 388, 390, 408, 416,
      420, 442, 448, 476, 480, 485, 510, 512, 514, 520, 544, 560, 576, 579, 582, 595, 612, 624,
      640, 663, 672, 680, 714, 720, 765, 768, 769, 772, 776, 780, 816, 832, 840, 884, 896, 952,
      960, 965, 970, 1020, 1040, 1105, 1120, 1152, 1158, 1164, 1190, 1224, 1248, 1326, 1344, 1428,
      1440, 1455, 1530, 1538, 1544, 1552, 1560, 1664, 1680, 1768, 1785, 1792, 1904, 1930, 1940,
      2080, 2210, 2240, 2304, 2316, 2328, 2380, 2448, 2496, 2652, 2688, 2856, 2880, 2910, 3060,
      3120, 3360, 3570] : List ℕ).toFinset := by
  rw [totientDivisorSet_768_eq_union, totientDivisorSet_384_eq, candHigh768_eq]
  exact toFinset_union_of_isMergeBool_4 (a1 := 48) (a2 := 40) (a3 := 37)
    (b1 := 0) (b2 := 1) (b3 := 10) (c1 := 48) (c2 := 41) (c3 := 47) rfl rfl rfl rfl

/-- The candidate set for `B = 768` has exact cardinality `182`. -/
theorem card_totientDivisorSet_768 : (totientDivisorSet 768).card = 182 := by
  rw [totientDivisorSet_768_eq, toFinset_card_of_split rfl rfl rfl]; rfl

/-- Discrepancy witness: the candidate set for `B = 768` does not have cardinality `183`. -/
theorem card_totientDivisorSet_768_ne_183 : (totientDivisorSet 768).card ≠ 183 := by
  rw [card_totientDivisorSet_768]; decide

/-- The maximum element of `totientDivisorSet 768` is `3570`. -/
theorem max_totientDivisorSet_768 :
    3570 ∈ totientDivisorSet 768 ∧ ∀ n ∈ totientDivisorSet 768, n ≤ 3570 := by
  rw [totientDivisorSet_768_eq]; simp only [List.mem_toFinset]
  exact ⟨by decide, all_le_of_split rfl rfl⟩

end ConcreteCases

end Papers.arxiv_2508_09933
