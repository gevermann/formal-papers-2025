module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "Resolution of Erd\H{o}s'
   problems about unimodularity", arXiv:2501.10333, https://arxiv.org/abs/2501.10333. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10333.KthPrimeRecursion

/-!
# Certified Interval Counterexamples and Classification for Problem 690 ($k \le 20$)

This module formalizes the non-unimodality of the $k$-th prime factor density sequence
$(d_k(p_i))_{i \ge 0}$ (and $(d_k(p_{i+1}))_{i \ge 0}$ over odd primes $p \ge 3$) for every
$4 \le k \le 20$, completing the main classification theorem of Section 3 of Stijn Cambie's
*Resolution of Erdős' problems about unimodularity* (`arXiv:2501.10333`), together with the
explicit rational valley confirmations in Appendix A, under standard Lean axioms:

- **Certified table of the first $191$ primes**: `primes191` ($p_0 = 2, \dots, p_{190} = 1153$),
  verified against `Nat.nth Nat.Prime i` for all $i < 191$ (`primes191_getD_eq_nth_prime`).
- **Fixed-point integer interval dynamic programming**: scale $D = 10^{25}$ lower and upper step
  operators `deltaLoRow` and `deltaHiRow` bounding $\delta_r(i)$ (`primeDivisorSupportDensity`)
  for all $r < 20$ and $i < 191$ (`primeDivisorSupportDensity_mem_interval`), with induced
  certified bounds `dkLo` and `dkHi` for $d_k(p_i)$ (`kthPrimeFactorDensity_mem_interval`).
- **Disproof for $4 \le k \le 20$ and full classification**: explicit strict valleys witnessing
  non-unimodality (`not_isSeqUnimodal_kthPrimeFactorDensity_Icc_4_20`,
  `not_isSeqUnimodal_kthPrimeFactorDensity_succ_Icc_4_20`), combined with $k \in \{1, 2, 3\}$
  into `kthPrimeFactorDensity_unimodality_classification` and
  `kthPrimeFactorDensity_succ_unimodality_classification`.
- **Appendix A explicit rational valleys**: `appendixA_kthPrimeFactorDensity_four_valley` and
  `appendixA_kthPrimeFactorDensity_five_valley`.

## Main declarations

- `Papers.arxiv_2501_10333.primes191`, `Papers.arxiv_2501_10333.primes191_getD_eq_nth_prime`
- `Papers.arxiv_2501_10333.primeDivisorSupportDensity_mem_interval`,
  `Papers.arxiv_2501_10333.kthPrimeFactorDensity_mem_interval`
- `Papers.arxiv_2501_10333.kthPrimeFactorDensity_valley_of_mem_Icc`,
  `Papers.arxiv_2501_10333.not_isSeqUnimodal_kthPrimeFactorDensity_Icc_4_20`,
  `Papers.arxiv_2501_10333.not_isSeqUnimodal_kthPrimeFactorDensity_succ_Icc_4_20`
- `Papers.arxiv_2501_10333.kthPrimeFactorDensity_unimodality_classification`,
  `Papers.arxiv_2501_10333.kthPrimeFactorDensity_succ_unimodality_classification`
- `Papers.arxiv_2501_10333.appendixA_kthPrimeFactorDensity_four_valley`,
  `Papers.arxiv_2501_10333.appendixA_kthPrimeFactorDensity_five_valley`

## Source correspondence

Corresponds to `main.tex`:
- Section 3 (`\label{sec:main690}`, lines 231–234, 270): unimodality classification for
  $k \in \{1, 2, 3\}$ versus $4 \le k \le 20$.
- Appendix A (`\label{sec:app1}`, lines 346–355): explicit rational valley inequalities for
  $d_4(p)$ at $(p_5, p_6, p_7) = (13, 17, 19)$ and $d_5(p)$ at
  $(p_8, p_9, p_{10}) = (23, 29, 31)$.

## Formalization Notes

None in this module (see `Papers/arxiv_2501_10333/KthPrimeRecursion.lean` and
`README.md#formalization-notes` for the Section 3 tail-implication erratum at `main.tex:268`).
-/

public section

namespace Papers.arxiv_2501_10333

private lemma prime_nth_at (i : ℕ) : Nat.Prime (Nat.nth Nat.Prime i) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

/-! ### Certified table of the first 191 primes -/

private def primesChunk0 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]
private def primesChunk1 : List ℕ :=
  [97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
   191, 193, 197, 199, 211, 223]
private def primesChunk2 : List ℕ :=
  [227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317,
   331, 337, 347, 349, 353, 359]
private def primesChunk3 : List ℕ :=
  [367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463,
   467, 479, 487, 491, 499, 503]
private def primesChunk4 : List ℕ :=
  [509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619,
   631, 641, 643, 647, 653, 659]
private def primesChunk5 : List ℕ :=
  [661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
   797, 809, 811, 821, 823, 827]
private def primesChunk6 : List ℕ :=
  [829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953,
   967, 971, 977, 983, 991, 997]
private def primesChunk7 : List ℕ :=
  [1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093,
   1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153]

/-- Explicit list of the first $191$ primes $p_0 = 2, p_1 = 3, \dots, p_{190} = 1153$. -/
def primes191 : List ℕ :=
  primesChunk0 ++ primesChunk1 ++ primesChunk2 ++ primesChunk3 ++
    primesChunk4 ++ primesChunk5 ++ primesChunk6 ++ primesChunk7

/-- Length of `primes191`. -/
@[simp] theorem primes191_length : primes191.length = 191 := by
  have h0 : primesChunk0.length = 24 := rfl; have h1 : primesChunk1.length = 24 := rfl
  have h2 : primesChunk2.length = 24 := rfl; have h3 : primesChunk3.length = 24 := rfl
  have h4 : primesChunk4.length = 24 := rfl; have h5 : primesChunk5.length = 24 := rfl
  have h6 : primesChunk6.length = 24 := rfl; have h7 : primesChunk7.length = 23 := rfl
  simp only [primes191, List.length_append, h0, h1, h2, h3, h4, h5, h6, h7]

private def noDivisorFrom (n d : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => (!decide (d < n ∧ d ∣ n)) && noDivisorFrom n (d + 1) k

private lemma noDivisorFrom_eq_true_iff (n d k : ℕ) :
    noDivisorFrom n d k = true ↔ ∀ j < k, d + j < n → ¬ (d + j) ∣ n := by
  induction k generalizing d with
  | zero => simp [noDivisorFrom]
  | succ k ih =>
    simp only [noDivisorFrom, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      not_and, ih]
    refine ⟨fun ⟨h0, hrest⟩ j hj hlt ↦ ?_, fun hall ↦ ⟨?_, fun j hj hlt ↦ ?_⟩⟩
    · rcases j with _ | j'
      · simpa using h0 hlt
      · have h := hrest j' (Nat.lt_of_succ_lt_succ hj) (by omega)
        rwa [show d + 1 + j' = d + (j' + 1) by omega] at h
    · simpa using hall 0 (Nat.succ_pos k)
    · have h := hall (j + 1) (Nat.succ_lt_succ hj) (by omega)
      rwa [show d + (j + 1) = d + 1 + j by omega] at h

private def isPrime34 (n : ℕ) : Bool := decide (2 ≤ n) && noDivisorFrom n 2 32

private lemma isPrime34_eq_true_iff {n : ℕ} (hn : n < 1156) :
    isPrime34 n = true ↔ Nat.Prime n := by
  simp only [isPrime34, Bool.and_eq_true, decide_eq_true_eq, noDivisorFrom_eq_true_iff]
  refine ⟨fun ⟨h2, hall⟩ ↦ by_contra fun hnp ↦ ?_, fun hp ↦ ⟨hp.two_le, fun j _ hlt hd ↦ ?_⟩⟩
  · have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    have hmp := Nat.minFac_prime (by omega : n ≠ 1)
    have h2m := hmp.two_le; have hle33 : n.minFac ≤ 33 := by nlinarith
    have hlt : n.minFac < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun h ↦ hnp (h ▸ hmp))
    exact hall (n.minFac - 2) (by omega) (by omega)
      (by rw [Nat.add_sub_of_le h2m]; exact Nat.minFac_dvd n)
  · rcases hp.eq_one_or_self_of_dvd _ hd with h | h <;> omega

private def sieve34Block (base : ℕ) : ℕ → List ℕ → List ℕ
  | 0, acc => acc
  | m + 1, acc =>
    sieve34Block base m (if isPrime34 (base + m) then (base + m) :: acc else acc)

private lemma mem_sieve34Block_iff (base len : ℕ) (acc : List ℕ) (q : ℕ) :
    q ∈ sieve34Block base len acc ↔
      q ∈ acc ∨ (base ≤ q ∧ q < base + len ∧ isPrime34 q = true) := by
  induction len generalizing acc with
  | zero =>
    simp only [sieve34Block, Nat.add_zero]
    exact ⟨Or.inl, fun h ↦ h.elim id fun h' ↦ by omega⟩
  | succ m ih =>
    rw [sieve34Block, ih]
    by_cases h : isPrime34 (base + m) = true
    · simp only [h, ↓reduceIte, List.mem_cons]
      refine ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩
      · rcases hq with (rfl | hacc) | ⟨hb, hlt, hp⟩
        · exact Or.inr ⟨by omega, by omega, h⟩
        · exact Or.inl hacc
        · exact Or.inr ⟨hb, by omega, hp⟩
      · rcases hq with hacc | ⟨hb, hlt, hp⟩
        · exact Or.inl (Or.inr hacc)
        · rcases eq_or_lt_of_le (by omega : q ≤ base + m) with rfl | hlt'
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨hb, hlt', hp⟩
    · have hf : isPrime34 (base + m) = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      refine or_congr_right ⟨fun ⟨hb, hlt, hp⟩ ↦ ⟨hb, by omega, hp⟩, fun ⟨hb, hlt, hp⟩ ↦ ?_⟩
      rcases eq_or_lt_of_le (by omega : q ≤ base + m) with rfl | hlt'
      · exact absurd hp h
      · exact ⟨hb, hlt', hp⟩

private lemma primesChunks_sieve :
    primesChunk0 ++ primesChunk1 = sieve34Block 0 225 [] ∧
      primesChunk2 ++ primesChunk3 = sieve34Block 225 280 [] ∧
      primesChunk4 ++ primesChunk5 = sieve34Block 505 323 [] ∧
      primesChunk6 ++ primesChunk7 = sieve34Block 828 326 [] :=
  ⟨by decide, by decide, by decide, by decide⟩

private def checkSortedStrict : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && checkSortedStrict (b :: rest)

private lemma pairwise_lt_of_checkSortedStrict :
    ∀ {l : List ℕ}, checkSortedStrict l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [checkSortedStrict, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_lt_of_checkSortedStrict h.2
    refine List.Pairwise.cons (fun c hc ↦ ?_) ih
    rcases List.mem_cons.mp hc with rfl | hcrest
    · exact h.1
    · exact lt_trans h.1 (List.rel_of_pairwise_cons ih hcrest)

/-- For every $i < 191$, entry $i$ of `primes191` equals `Nat.nth Nat.Prime i`. -/
theorem primes191_getD_eq_nth_prime {i : ℕ} (hi : i < 191) :
    primes191.getD i 0 = Nat.nth Nat.Prime i := by
  obtain ⟨hs0, hs1, hs2, hs3⟩ := primesChunks_sieve
  have hpw := pairwise_lt_of_checkSortedStrict (l := primes191) (by decide)
  have hmem : ∀ q, q ∈ primes191 ↔ q < 1154 ∧ Nat.Prime q := fun q ↦ by
    have hsplit : primes191 = (primesChunk0 ++ primesChunk1) ++ (primesChunk2 ++ primesChunk3) ++
        (primesChunk4 ++ primesChunk5) ++ (primesChunk6 ++ primesChunk7) := by
      simp [primes191, List.append_assoc]
    rw [hsplit, hs0, hs1, hs2, hs3]
    simp only [List.mem_append, mem_sieve34Block_iff, List.not_mem_nil, false_or]
    refine ⟨fun h ↦ ?_, fun ⟨hqlt, hqp⟩ ↦ ?_⟩
    · rcases h with ((⟨_, hlt, hp⟩ | ⟨_, hlt, hp⟩) | ⟨_, hlt, hp⟩) | ⟨_, hlt, hp⟩ <;>
        exact ⟨by omega, (isPrime34_eq_true_iff (by omega)).mp hp⟩
    · have hp34 : isPrime34 q = true := (isPrime34_eq_true_iff (by omega)).mpr hqp
      by_cases h1 : q < 225
      · exact Or.inl (Or.inl (Or.inl ⟨by omega, by omega, hp34⟩))
      · by_cases h2 : q < 505
        · exact Or.inl (Or.inl (Or.inr ⟨by omega, by omega, hp34⟩))
        · by_cases h3 : q < 828
          · exact Or.inl (Or.inr ⟨by omega, by omega, hp34⟩)
          · exact Or.inr ⟨by omega, by omega, hp34⟩
  have hi' : i < primes191.length := by rw [primes191_length]; exact hi
  let g : Fin 191 → ℕ := fun j ↦ primes191[j.1]'(by rw [primes191_length]; exact j.2)
  have hg : StrictMono g := fun a b h ↦ List.pairwise_iff_getElem.mp hpw a.1 b.1
    (by rw [primes191_length]; exact a.2) (by rw [primes191_length]; exact b.2) h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
  obtain ⟨hlt1154, hp⟩ := (hmem _).mp (List.getElem_mem hi')
  have hcount : Nat.count Nat.Prime (g ⟨i, hi⟩) = i := by
    rw [Nat.count_eq_card_filter_range]
    have himg : (Finset.Iio (⟨i, hi⟩ : Fin 191)).image g =
        (Finset.range (g ⟨i, hi⟩)).filter Nat.Prime := by
      ext q; simp only [Finset.mem_image, Finset.mem_Iio, Finset.mem_filter, Finset.mem_range]
      refine ⟨fun ⟨j, hj, hq⟩ ↦ hq ▸ ⟨hg hj,
          ((hmem _).mp (List.getElem_mem (by rw [primes191_length]; exact j.2))).2⟩,
        fun ⟨hqlt, hqp⟩ ↦ ?_⟩
      obtain ⟨j, hj', rfl⟩ :=
        List.mem_iff_getElem.mp ((hmem _).mpr ⟨lt_trans hqlt hlt1154, hqp⟩)
      exact ⟨⟨j, by rwa [primes191_length] at hj'⟩, hg.lt_iff_lt.mp hqlt, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ hg.injective, Fin.card_Iio]
  exact (hcount ▸ Nat.nth_count hp).symm

/-! ### Certified fixed-point integer interval dynamic programming -/

/-- Fixed-point integer scale $D = 10^{25}$ for certified interval bounds on $\delta_r(i)$ and
$d_k(p_i)$. -/
def intervalScale : ℕ := 10 ^ 25

/-- Definitional unfolding for `intervalScale`. -/
lemma intervalScale_def : intervalScale = 10 ^ 25 := by rfl

private lemma intervalScale_pos : 0 < intervalScale := by rw [intervalScale_def]; positivity

private lemma intervalScale_pos_real : (0 : ℝ) < (intervalScale : ℝ) :=
  Nat.cast_pos.mpr intervalScale_pos

/-- Certified lower-bound step for $\delta_r(i + 1)$ scaled by `intervalScale`. -/
def deltaLoStep (p cur prev : ℕ) : ℕ := ((p - 1) * cur + prev) / p

/-- Certified upper-bound step for $\delta_r(i + 1)$ scaled by `intervalScale`. -/
def deltaHiStep (p cur prev : ℕ) : ℕ := ((p - 1) * cur + prev + (p - 1)) / p

/-- Base row $i = 0$ of length $20$ of scaled bounds for $(\delta_r(0))_{0 \le r < 20}$. -/
def baseDeltaRow : List ℕ :=
  (intervalScale / 2) :: (intervalScale / 2) :: List.replicate 18 0

/-- Single-prime lower-bound transition along a row, carrying `prev` as the preceding entry. -/
def stepLoAux (p prev : ℕ) : List ℕ → List ℕ
  | [] => []
  | cur :: rest => deltaLoStep p cur prev :: stepLoAux p cur rest

/-- Single-prime upper-bound transition along a row, carrying `prev` as the preceding entry. -/
def stepHiAux (p prev : ℕ) : List ℕ → List ℕ
  | [] => []
  | cur :: rest => deltaHiStep p cur prev :: stepHiAux p cur rest

/-- Row $i$ of length $20$ of certified scaled lower bounds for $(\delta_r(i))_{0 \le r < 20}$. -/
def deltaLoRow : ℕ → List ℕ
  | 0 => baseDeltaRow
  | i + 1 => stepLoAux (primes191.getD (i + 1) 0) 0 (deltaLoRow i)

/-- Row $i$ of length $20$ of certified scaled upper bounds for $(\delta_r(i))_{0 \le r < 20}$. -/
def deltaHiRow : ℕ → List ℕ
  | 0 => baseDeltaRow
  | i + 1 => stepHiAux (primes191.getD (i + 1) 0) 0 (deltaHiRow i)

@[simp] private lemma stepLoAux_length (p prev : ℕ) (l : List ℕ) :
    (stepLoAux p prev l).length = l.length := by
  induction l generalizing prev with
  | nil => rfl
  | cons cur rest ih => simp [stepLoAux, ih]

@[simp] private lemma stepHiAux_length (p prev : ℕ) (l : List ℕ) :
    (stepHiAux p prev l).length = l.length := by
  induction l generalizing prev with
  | nil => rfl
  | cons cur rest ih => simp [stepHiAux, ih]

@[simp] private lemma deltaLoRow_length (i : ℕ) : (deltaLoRow i).length = 20 := by
  induction i with
  | zero => simp [deltaLoRow, baseDeltaRow]
  | succ i ih => simp [deltaLoRow, ih]

@[simp] private lemma deltaHiRow_length (i : ℕ) : (deltaHiRow i).length = 20 := by
  induction i with
  | zero => simp [deltaHiRow, baseDeltaRow]
  | succ i ih => simp [deltaHiRow, ih]

private lemma getD_stepLoAux_zero {p prev : ℕ} {l : List ℕ} (hl : 0 < l.length) :
    (stepLoAux p prev l).getD 0 0 = deltaLoStep p (l.getD 0 0) prev := by
  cases l with | nil => simp at hl | cons _ _ => rfl

private lemma getD_stepLoAux_succ {p prev r : ℕ} {l : List ℕ} (hl : r + 1 < l.length) :
    (stepLoAux p prev l).getD (r + 1) 0 =
      deltaLoStep p (l.getD (r + 1) 0) (l.getD r 0) := by
  induction r generalizing prev l with
  | zero =>
    rcases l with _ | ⟨_, _ | ⟨_, _⟩⟩
    · simp at hl
    · simp at hl
    · rfl
  | succ r ih =>
    rcases l with _ | ⟨c0, rest⟩
    · simp at hl
    · exact ih (prev := c0) (by simpa using hl)

private lemma getD_stepHiAux_zero {p prev : ℕ} {l : List ℕ} (hl : 0 < l.length) :
    (stepHiAux p prev l).getD 0 0 = deltaHiStep p (l.getD 0 0) prev := by
  cases l with | nil => simp at hl | cons _ _ => rfl

private lemma getD_stepHiAux_succ {p prev r : ℕ} {l : List ℕ} (hl : r + 1 < l.length) :
    (stepHiAux p prev l).getD (r + 1) 0 =
      deltaHiStep p (l.getD (r + 1) 0) (l.getD r 0) := by
  induction r generalizing prev l with
  | zero =>
    rcases l with _ | ⟨_, _ | ⟨_, _⟩⟩
    · simp at hl
    · simp at hl
    · rfl
  | succ r ih =>
    rcases l with _ | ⟨c0, rest⟩
    · simp at hl
    · exact ih (prev := c0) (by simpa using hl)

private lemma nat_div_real_le {A p D : ℕ} (hp : 0 < p) (hD : 0 < D) :
    (((A / p : ℕ) : ℝ) / (D : ℝ)) ≤ (A : ℝ) / ((p : ℝ) * (D : ℝ)) := by
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  rw [div_le_div_iff₀ hDR (mul_pos hpR hDR)]
  have hcast : ((A / p : ℕ) : ℝ) * (p : ℝ) ≤ (A : ℝ) := by exact_mod_cast Nat.div_mul_le_self A p
  nlinarith

private lemma real_le_nat_ceil_div {A p D : ℕ} (hp : 0 < p) (hD : 0 < D) :
    (A : ℝ) / ((p : ℝ) * (D : ℝ)) ≤ ((((A + (p - 1)) / p : ℕ) : ℝ) / (D : ℝ)) := by
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  rw [div_le_div_iff₀ (mul_pos hpR hDR) hDR]
  set q := (A + (p - 1)) / p; set rem := (A + (p - 1)) % p
  have hmod : rem < p := Nat.mod_lt _ hp
  have hdiv : p * q + rem = A + (p - 1) := Nat.div_add_mod (A + (p - 1)) p
  have hle : A ≤ q * p := by rw [Nat.mul_comm q p]; omega
  have hcast : (A : ℝ) ≤ (q : ℝ) * (p : ℝ) := by exact_mod_cast hle
  nlinarith

private lemma deltaLoStep_le {p cur prev : ℕ} {x y : ℝ} (hp : 1 ≤ p)
    (hx : (cur : ℝ) / (intervalScale : ℝ) ≤ x) (hy : (prev : ℝ) / (intervalScale : ℝ) ≤ y) :
    ((deltaLoStep p cur prev : ℝ) / (intervalScale : ℝ)) ≤
      (((p : ℝ) - 1) / (p : ℝ)) * x + (1 / (p : ℝ)) * y := by
  have hp0 : 0 < p := by omega
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp0
  have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  refine (nat_div_real_le hp0 intervalScale_pos).trans ?_
  have hsplit : (((p - 1) * cur + prev : ℕ) : ℝ) / ((p : ℝ) * (intervalScale : ℝ)) =
      (((p : ℝ) - 1) / (p : ℝ)) * ((cur : ℝ) / (intervalScale : ℝ)) +
        (1 / (p : ℝ)) * ((prev : ℝ) / (intervalScale : ℝ)) := by
    have hD0 : (intervalScale : ℝ) ≠ 0 := intervalScale_pos_real.ne'
    have hp0' : (p : ℝ) ≠ 0 := hpR.ne'
    have hcast : (((p - 1) * cur + prev : ℕ) : ℝ) = ((p : ℝ) - 1) * (cur : ℝ) + (prev : ℝ) := by
      push_cast [hp]; ring
    rw [hcast]; field_simp
  rw [hsplit]
  linarith [mul_le_mul_of_nonneg_left hx (div_nonneg hp1 hpR.le),
    mul_le_mul_of_nonneg_left hy (div_nonneg zero_le_one hpR.le)]

private lemma le_deltaHiStep {p cur prev : ℕ} {x y : ℝ} (hp : 1 ≤ p)
    (hx : x ≤ (cur : ℝ) / (intervalScale : ℝ)) (hy : y ≤ (prev : ℝ) / (intervalScale : ℝ)) :
    (((p : ℝ) - 1) / (p : ℝ)) * x + (1 / (p : ℝ)) * y ≤
      ((deltaHiStep p cur prev : ℝ) / (intervalScale : ℝ)) := by
  have hp0 : 0 < p := by omega
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp0
  have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hsplit : (((p : ℝ) - 1) / (p : ℝ)) * ((cur : ℝ) / (intervalScale : ℝ)) +
        (1 / (p : ℝ)) * ((prev : ℝ) / (intervalScale : ℝ)) =
      (((p - 1) * cur + prev : ℕ) : ℝ) / ((p : ℝ) * (intervalScale : ℝ)) := by
    have hD0 : (intervalScale : ℝ) ≠ 0 := intervalScale_pos_real.ne'
    have hp0' : (p : ℝ) ≠ 0 := hpR.ne'
    have hcast : (((p - 1) * cur + prev : ℕ) : ℝ) = ((p : ℝ) - 1) * (cur : ℝ) + (prev : ℝ) := by
      push_cast [hp]; ring
    rw [hcast]; field_simp
  refine (add_le_add (mul_le_mul_of_nonneg_left hx (div_nonneg hp1 hpR.le))
    (mul_le_mul_of_nonneg_left hy (div_nonneg zero_le_one hpR.le))).trans ?_
  rw [hsplit]; exact real_le_nat_ceil_div hp0 intervalScale_pos

private lemma half_intervalScale_eq :
    (((intervalScale / 2 : ℕ) : ℝ) / (intervalScale : ℝ)) = 1 / 2 := by
  rw [intervalScale_def]; norm_num

private lemma getD_replicate_zero (n r : ℕ) : (List.replicate n 0).getD r 0 = 0 := by
  induction n generalizing r with
  | zero => simp
  | succ n ih => cases r with | zero => rfl | succ r => exact ih r

/-- Certified interval enclosure for $\delta_r(i)$ (`primeDivisorSupportDensity r i`) across all
$i < 191$ and $r < 20$. -/
theorem primeDivisorSupportDensity_mem_interval {r i : ℕ} (hr : r < 20) (hi : i < 191) :
    (((deltaLoRow i).getD r 0 : ℝ) / (intervalScale : ℝ)) ≤ primeDivisorSupportDensity r i ∧
      primeDivisorSupportDensity r i ≤ (((deltaHiRow i).getD r 0 : ℝ) / (intervalScale : ℝ)) := by
  induction i generalizing r with
  | zero =>
    rcases r with _ | _ | r'
    · rw [show (deltaLoRow 0).getD 0 0 = intervalScale / 2 from rfl,
        show (deltaHiRow 0).getD 0 0 = intervalScale / 2 from rfl,
        primeDivisorSupportDensity_zero_zero, half_intervalScale_eq]
      exact ⟨le_rfl, le_rfl⟩
    · rw [show (deltaLoRow 0).getD 1 0 = intervalScale / 2 from rfl,
        show (deltaHiRow 0).getD 1 0 = intervalScale / 2 from rfl,
        primeDivisorSupportDensity_one_zero, half_intervalScale_eq]
      exact ⟨le_rfl, le_rfl⟩
    · rw [show (deltaLoRow 0).getD (r' + 2) 0 = (List.replicate 18 0).getD r' 0 from rfl,
        show (deltaHiRow 0).getD (r' + 2) 0 = (List.replicate 18 0).getD r' 0 from rfl,
        getD_replicate_zero, primeDivisorSupportDensity_add_two_zero]
      simp
  | succ i ih =>
    have hi_prev : i < 191 := Nat.lt_of_succ_lt hi
    have hp_eq : primes191.getD (i + 1) 0 = Nat.nth Nat.Prime (i + 1) :=
      primes191_getD_eq_nth_prime hi
    have hp1 : 1 ≤ Nat.nth Nat.Prime (i + 1) := (prime_nth_at (i + 1)).one_le
    rcases r with _ | r'
    · obtain ⟨hlo0, hhi0⟩ := ih (r := 0) (by omega) hi_prev
      rw [deltaLoRow, getD_stepLoAux_zero (by simp), deltaHiRow, getD_stepHiAux_zero (by simp),
        hp_eq, primeDivisorSupportDensity_zero_succ]
      have h0lo := deltaLoStep_le hp1 hlo0 (by simp : ((0 : ℕ) : ℝ) / (intervalScale : ℝ) ≤ 0)
      have h0hi :=
        le_deltaHiStep hp1 hhi0 (by simp : (0 : ℝ) ≤ ((0 : ℕ) : ℝ) / (intervalScale : ℝ))
      simp only [mul_zero, add_zero] at h0lo h0hi; exact ⟨h0lo, h0hi⟩
    · obtain ⟨hlo1, hhi1⟩ := ih (r := r' + 1) hr hi_prev
      obtain ⟨hlo0, hhi0⟩ := ih (r := r') (by omega) hi_prev
      rw [deltaLoRow, getD_stepLoAux_succ (by simp [hr]), deltaHiRow,
        getD_stepHiAux_succ (by simp [hr]), hp_eq, primeDivisorSupportDensity_succ_succ]
      exact ⟨deltaLoStep_le hp1 hlo1 hlo0, le_deltaHiStep hp1 hhi1 hhi0⟩

private def forceNatList : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc =>
    match x with
    | 0 => forceNatList xs (0 :: acc)
    | n + 1 => forceNatList xs ((n + 1) :: acc)

private lemma forceNatList_eq (l acc : List ℕ) : forceNatList l acc = acc.reverse ++ l := by
  induction l generalizing acc with
  | nil => simp [forceNatList]
  | cons x xs ih => cases x <;> simp [forceNatList, ih]

private def buildRowTable (step : ℕ → List ℕ → List ℕ) :
    List ℕ → List ℕ → List (List ℕ) → List (List ℕ)
  | [], row, acc => (row :: acc).reverse
  | p :: ps, row, acc =>
    match forceNatList (step p row) [] with
    | [] => buildRowTable step ps [] (row :: acc)
    | x :: xs => buildRowTable step ps (x :: xs) (row :: acc)

private lemma buildRowTable_cons (step : ℕ → List ℕ → List ℕ) (p : ℕ) (ps row : List ℕ)
    (acc : List (List ℕ)) :
    buildRowTable step (p :: ps) row acc = buildRowTable step ps (step p row) (row :: acc) := by
  have hfn : forceNatList (step p row) [] = step p row := by simp [forceNatList_eq]
  rw [buildRowTable]
  cases h : forceNatList (step p row) [] <;> rw [← hfn, h]

private lemma buildRowTable_drop (step : ℕ → List ℕ → List ℕ) (rowFn : ℕ → List ℕ)
    (hstep : ∀ j, step (primes191.getD (j + 1) 0) (rowFn j) = rowFn (j + 1))
    (n j : ℕ) (hjn : j + n = 190) (acc : List (List ℕ)) :
    buildRowTable step (primes191.drop (j + 1)) (rowFn j) acc =
      acc.reverse ++ (List.range (n + 1)).map (fun t ↦ rowFn (j + t)) := by
  induction n generalizing j acc with
  | zero =>
    obtain rfl : j = 190 := by omega
    have hdrop : primes191.drop 191 = [] := List.drop_eq_nil_of_le (by rw [primes191_length])
    simp [hdrop, buildRowTable]
  | succ n ih =>
    have hjlt : j + 1 < primes191.length := by rw [primes191_length]; omega
    have hp : primes191[j + 1] = primes191.getD (j + 1) 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some]
    rw [List.drop_eq_getElem_cons hjlt, buildRowTable_cons, hp, hstep j,
      ih (j + 1) (by omega) (rowFn j :: acc)]
    simp [List.range_succ_eq_map, Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

/-- Precomputed single-pass table of all $191$ scaled lower-bound rows. -/
def deltaLoTable : List (List ℕ) :=
  buildRowTable (fun p r ↦ stepLoAux p 0 r) (primes191.drop 1) (forceNatList baseDeltaRow []) []

/-- Precomputed single-pass table of all $191$ scaled upper-bound rows. -/
def deltaHiTable : List (List ℕ) :=
  buildRowTable (fun p r ↦ stepHiAux p 0 r) (primes191.drop 1) (forceNatList baseDeltaRow []) []

private lemma deltaLoTable_getD_eq {i : ℕ} (hi : i < 191) :
    deltaLoTable.getD i [] = deltaLoRow i := by
  have h := buildRowTable_drop (fun p r ↦ stepLoAux p 0 r) deltaLoRow (fun _ ↦ rfl) 190 0 rfl []
  have heq : deltaLoTable = (List.range 191).map deltaLoRow := by
    simpa [deltaLoTable, forceNatList_eq, deltaLoRow] using h
  simp [heq, List.getD_eq_getElem?_getD, hi]

private lemma deltaHiTable_getD_eq {i : ℕ} (hi : i < 191) :
    deltaHiTable.getD i [] = deltaHiRow i := by
  have h := buildRowTable_drop (fun p r ↦ stepHiAux p 0 r) deltaHiRow (fun _ ↦ rfl) 190 0 rfl []
  have heq : deltaHiTable = (List.range 191).map deltaHiRow := by
    simpa [deltaHiTable, forceNatList_eq, deltaHiRow] using h
  simp [heq, List.getD_eq_getElem?_getD, hi]

/-- Certified scaled lower bound for $d_k(p_i)$ ($1 \le k \le 20$, $1 \le i < 191$), reading from
`deltaLoTable`. -/
def dkLo (tLo : List (List ℕ)) (k i : ℕ) : ℕ :=
  ((tLo.getD (i - 1) []).getD (k - 1) 0) / primes191.getD i 0

/-- Certified scaled upper bound for $d_k(p_i)$ ($1 \le k \le 20$, $1 \le i < 191$), reading from
`deltaHiTable`. -/
def dkHi (tHi : List (List ℕ)) (k i : ℕ) : ℕ :=
  let p := primes191.getD i 0
  (((tHi.getD (i - 1) []).getD (k - 1) 0) + (p - 1)) / p

/-- Certified interval enclosure for $d_k(p_i)$ (`kthPrimeFactorDensity k (Nat.nth Nat.Prime i)`)
for $1 \le k \le 20$ and $1 \le i < 191$. -/
theorem kthPrimeFactorDensity_mem_interval {k i : ℕ} (hk1 : 1 ≤ k) (hk20 : k ≤ 20)
    (hi1 : 1 ≤ i) (hi191 : i < 191) :
    ((dkLo deltaLoTable k i : ℝ) / (intervalScale : ℝ)) ≤
        kthPrimeFactorDensity k (Nat.nth Nat.Prime i) ∧
      kthPrimeFactorDensity k (Nat.nth Nat.Prime i) ≤
        ((dkHi deltaHiTable k i : ℝ) / (intervalScale : ℝ)) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  obtain ⟨hlo, hhi⟩ := primeDivisorSupportDensity_mem_interval (r := k') (i := i')
    (by omega) (by omega)
  have hp_eq := primes191_getD_eq_nth_prime hi191
  have hp_pos : 0 < Nat.nth Nat.Prime (i' + 1) := (prime_nth_at (i' + 1)).pos
  have hpR : (0 : ℝ) < (Nat.nth Nat.Prime (i' + 1) : ℝ) := Nat.cast_pos.mpr hp_pos
  dsimp only [dkLo, dkHi]
  rw [hp_eq, show i' + 1 - 1 = i' from rfl, show k' + 1 - 1 = k' from rfl,
    deltaLoTable_getD_eq (by omega), deltaHiTable_getD_eq (by omega),
    kthPrimeFactorDensity_succ_prime_succ]
  refine ⟨(nat_div_real_le hp_pos intervalScale_pos).trans ?_,
    (div_le_div_of_nonneg_right hhi hpR.le).trans ?_⟩
  · rw [div_mul_eq_div_div_swap]; exact div_le_div_of_nonneg_right hlo hpR.le
  · rw [← div_mul_eq_div_div_swap]; exact real_le_nat_ceil_div hp_pos intervalScale_pos

/-! ### Explicit valley witnesses and non-unimodality for $4 \le k \le 20$ -/

/-- Explicit valley index triple $(a_k, b_k, c_k)$ witnessing $d_k(p_{b_k}) < d_k(p_{a_k})$ and
$d_k(p_{b_k}) < d_k(p_{c_k})$ for each $4 \le k \le 20$. -/
def kthPrimeValleyTriple (k : ℕ) : ℕ × ℕ × ℕ :=
  match k with
  | 4 => (5, 6, 7) | 5 => (7, 9, 10) | 6 => (10, 11, 12) | 7 => (20, 21, 22)
  | 8 => (23, 24, 25) | 9 => (28, 30, 31) | 10 => (29, 30, 31) | 11 => (29, 30, 31)
  | 12 => (60, 62, 63) | 13 => (61, 62, 63) | 14 => (98, 99, 100) | 15 => (98, 99, 100)
  | 16 => (98, 99, 100) | 17 => (153, 154, 155) | 18 => (153, 154, 155) | 19 => (153, 154, 155)
  | 20 => (188, 189, 190) | _ => (1, 2, 3)

private def checkValleyEntry (tLo tHi : List (List ℕ)) (k : ℕ) : Bool :=
  let a := (kthPrimeValleyTriple k).1
  let b := (kthPrimeValleyTriple k).2.1
  let c := (kthPrimeValleyTriple k).2.2
  decide (1 ≤ a ∧ a < b ∧ b < c ∧ c < 191 ∧
    dkHi tHi k b < dkLo tLo k a ∧ dkHi tHi k b < dkLo tLo k c)

private def checkValleysOnTables (tLo tHi : List (List ℕ)) : Bool :=
  (List.range 17).all fun idx ↦ checkValleyEntry tLo tHi (idx + 4)

private def checkAllValleys : Bool :=
  match deltaLoTable with
  | [] => checkValleysOnTables [] deltaHiTable
  | lo0 :: loRest =>
    match deltaHiTable with
    | [] => checkValleysOnTables (lo0 :: loRest) []
    | hi0 :: hiRest => checkValleysOnTables (lo0 :: loRest) (hi0 :: hiRest)

private lemma checkAllValleys_eq_onTables :
    checkAllValleys = checkValleysOnTables deltaLoTable deltaHiTable := by
  rw [checkAllValleys]
  cases deltaLoTable with | nil => rfl | cons _ _ => cases deltaHiTable <;> rfl

private lemma checkAllValleys_eq_true : checkAllValleys = true := by decide

/-- Strict valley at `kthPrimeValleyTriple k` for every $4 \le k \le 20$. -/
theorem kthPrimeFactorDensity_valley_of_mem_Icc {k : ℕ} (hk : k ∈ Finset.Icc 4 20) :
    let a := (kthPrimeValleyTriple k).1
    let b := (kthPrimeValleyTriple k).2.1
    let c := (kthPrimeValleyTriple k).2.2
    1 ≤ a ∧ a < b ∧ b < c ∧ c < 191 ∧
      kthPrimeFactorDensity k (Nat.nth Nat.Prime b) <
        kthPrimeFactorDensity k (Nat.nth Nat.Prime a) ∧
      kthPrimeFactorDensity k (Nat.nth Nat.Prime b) <
        kthPrimeFactorDensity k (Nat.nth Nat.Prime c) := by
  obtain ⟨hk4, hk20⟩ := Finset.mem_Icc.mp hk
  have htab : checkValleysOnTables deltaLoTable deltaHiTable = true :=
    checkAllValleys_eq_onTables ▸ checkAllValleys_eq_true
  have hall := List.all_eq_true.mp htab (k - 4) (List.mem_range.mpr (by omega))
  rw [show k - 4 + 4 = k by omega] at hall
  dsimp only [checkValleyEntry] at hall ⊢
  set a := (kthPrimeValleyTriple k).1
  set b := (kthPrimeValleyTriple k).2.1
  set c := (kthPrimeValleyTriple k).2.2
  rw [decide_eq_true_eq] at hall
  rcases hall with ⟨ha1, hab, hbc, hc191, hba_int, hbc_int⟩
  have hIntA := kthPrimeFactorDensity_mem_interval (k := k) (i := a)
    (by omega) hk20 ha1 (by omega)
  have hIntB := kthPrimeFactorDensity_mem_interval (k := k) (i := b)
    (by omega) hk20 (by omega) (by omega)
  have hIntC := kthPrimeFactorDensity_mem_interval (k := k) (i := c)
    (by omega) hk20 (by omega) hc191
  have hba_real : ((dkHi deltaHiTable k b : ℝ) / (intervalScale : ℝ)) <
      ((dkLo deltaLoTable k a : ℝ) / (intervalScale : ℝ)) :=
    div_lt_div_of_pos_right (by exact_mod_cast hba_int) intervalScale_pos_real
  have hbc_real : ((dkHi deltaHiTable k b : ℝ) / (intervalScale : ℝ)) <
      ((dkLo deltaLoTable k c : ℝ) / (intervalScale : ℝ)) :=
    div_lt_div_of_pos_right (by exact_mod_cast hbc_int) intervalScale_pos_real
  exact ⟨ha1, hab, hbc, hc191,
    lt_of_le_of_lt hIntB.2 (lt_of_lt_of_le hba_real hIntA.1),
    lt_of_le_of_lt hIntB.2 (lt_of_lt_of_le hbc_real hIntC.1)⟩

/-- For every $4 \le k \le 20$, the sequence $i \mapsto d_k(p_i)$ over all primes $p_0 = 2,
p_1 = 3, \dots$ is not unimodal. -/
theorem not_isSeqUnimodal_kthPrimeFactorDensity_Icc_4_20 :
    ∀ k ∈ Finset.Icc 4 20,
      ¬ IsSeqUnimodal (fun i : ℕ ↦ kthPrimeFactorDensity k (Nat.nth Nat.Prime i)) := by
  intro k hk
  obtain ⟨_, hab, hbc, _, hba, hbc_lt⟩ := kthPrimeFactorDensity_valley_of_mem_Icc hk
  exact not_isSeqUnimodal_of_valley hab hbc hba hbc_lt

/-- For every $4 \le k \le 20$, the sequence $i \mapsto d_k(p_{i+1})$ over odd primes $p_1 = 3,
p_2 = 5, \dots$ is not unimodal. -/
theorem not_isSeqUnimodal_kthPrimeFactorDensity_succ_Icc_4_20 :
    ∀ k ∈ Finset.Icc 4 20,
      ¬ IsSeqUnimodal (fun i : ℕ ↦ kthPrimeFactorDensity k (Nat.nth Nat.Prime (i + 1))) := by
  intro k hk
  obtain ⟨ha1, hab, hbc, _, hba, hbc_lt⟩ := kthPrimeFactorDensity_valley_of_mem_Icc hk
  set a := (kthPrimeValleyTriple k).1
  set b := (kthPrimeValleyTriple k).2.1
  set c := (kthPrimeValleyTriple k).2.2
  have hb1 : 1 ≤ b := by omega
  have hc1 : 1 ≤ c := by omega
  refine not_isSeqUnimodal_of_valley (i := a - 1) (j := b - 1) (k := c - 1)
    (by omega) (by omega) ?_ ?_
  · rw [Nat.sub_add_cancel hb1, Nat.sub_add_cancel ha1]; exact hba
  · rw [Nat.sub_add_cancel hb1, Nat.sub_add_cancel hc1]; exact hbc_lt

/-- Complete unimodality classification for $d_k(p)$ across $1 \le k \le 20$ over all primes
$p_0 = 2, p_1 = 3, \dots$: unimodal for $k \in \{1, 2, 3\}$ and not unimodal for
$4 \le k \le 20$. -/
theorem kthPrimeFactorDensity_unimodality_classification :
    (∀ k ∈ ({1, 2, 3} : Finset ℕ),
        IsSeqUnimodal (fun i : ℕ ↦ kthPrimeFactorDensity k (Nat.nth Nat.Prime i))) ∧
      (∀ k ∈ Finset.Icc 4 20,
        ¬ IsSeqUnimodal (fun i : ℕ ↦ kthPrimeFactorDensity k (Nat.nth Nat.Prime i))) :=
  ⟨isSeqUnimodal_kthPrimeFactorDensity_one_two_three,
    not_isSeqUnimodal_kthPrimeFactorDensity_Icc_4_20⟩

/-- Complete unimodality classification for $d_k(p)$ across $1 \le k \le 20$ over odd primes
$p_1 = 3, p_2 = 5, \dots$: unimodal for $k \in \{1, 2, 3\}$ and not unimodal for
$4 \le k \le 20$. -/
theorem kthPrimeFactorDensity_succ_unimodality_classification :
    (∀ k ∈ ({1, 2, 3} : Finset ℕ),
        IsSeqUnimodal (fun i : ℕ ↦ kthPrimeFactorDensity k (Nat.nth Nat.Prime (i + 1)))) ∧
      (∀ k ∈ Finset.Icc 4 20,
        ¬ IsSeqUnimodal (fun i : ℕ ↦ kthPrimeFactorDensity k (Nat.nth Nat.Prime (i + 1)))) :=
  ⟨isSeqUnimodal_kthPrimeFactorDensity_succ_one_two_three,
    not_isSeqUnimodal_kthPrimeFactorDensity_succ_Icc_4_20⟩

/-! ### Appendix A explicit rational valley confirmations -/

private def exactPrimorial : ℕ → ℕ
  | 0 => 2
  | i + 1 => exactPrimorial i * primes191.getD (i + 1) 0

private def exactDeltaNum : ℕ → ℕ → ℕ
  | r, 0 => if r ≤ 1 then 1 else 0
  | 0, i + 1 => (primes191.getD (i + 1) 0 - 1) * exactDeltaNum 0 i
  | r + 1, i + 1 =>
    (primes191.getD (i + 1) 0 - 1) * exactDeltaNum (r + 1) i + exactDeltaNum r i

private lemma exactPrimorial_pos {i : ℕ} (hi : i < 191) : 0 < exactPrimorial i := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [exactPrimorial, primes191_getD_eq_nth_prime hi]
    exact Nat.mul_pos (ih (Nat.lt_of_succ_lt hi)) (prime_nth_at (i + 1)).pos

private lemma exactDeltaNum_div_eq (r : ℕ) {i : ℕ} (hi : i < 191) :
    primeDivisorSupportDensity r i = (exactDeltaNum r i : ℝ) / (exactPrimorial i : ℝ) := by
  induction i generalizing r with
  | zero =>
    rcases r with _ | _ | r'
    · simp [exactDeltaNum, exactPrimorial, primeDivisorSupportDensity_zero_zero]
    · simp [exactDeltaNum, exactPrimorial, primeDivisorSupportDensity_one_zero]
    · simp [exactDeltaNum, exactPrimorial, primeDivisorSupportDensity_add_two_zero]
  | succ i ih =>
    have hi' : i < 191 := Nat.lt_of_succ_lt hi
    have hp_eq := primes191_getD_eq_nth_prime hi
    have hp1 : 1 ≤ Nat.nth Nat.Prime (i + 1) := (prime_nth_at (i + 1)).one_le
    have hp0 : (Nat.nth Nat.Prime (i + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (prime_nth_at (i + 1)).ne_zero
    have hP0 : (exactPrimorial i : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (exactPrimorial_pos hi').ne'
    rcases r with _ | r'
    · rw [primeDivisorSupportDensity_zero_succ, ih 0 hi', exactDeltaNum, exactPrimorial, hp_eq]
      push_cast [hp1]; field_simp
    · rw [primeDivisorSupportDensity_succ_succ, ih (r' + 1) hi', ih r' hi', exactDeltaNum,
        exactPrimorial, hp_eq]
      push_cast [hp1]; field_simp

private lemma kthPrimeFactorDensity_eq_exactDeltaNum (k i : ℕ) (hi : i + 1 < 191) :
    kthPrimeFactorDensity (k + 1) (Nat.nth Nat.Prime (i + 1)) =
      (exactDeltaNum k i : ℝ) / (exactPrimorial (i + 1) : ℝ) := by
  rw [kthPrimeFactorDensity_succ_prime_succ, exactDeltaNum_div_eq k (Nat.lt_of_succ_lt hi),
    exactPrimorial, primes191_getD_eq_nth_prime hi, div_div]
  push_cast; rfl

/-- Appendix A explicit valley for $k = 4$ at $(p_5, p_6, p_7) = (13, 17, 19)$:
$d_4(p_5) = 31 / 5005$, $d_4(p_6) = 206 / 36465$, $d_4(p_7) = 1308 / 230945$, with
$d_4(p_6) < d_4(p_5)$ and $d_4(p_6) < d_4(p_7)$. -/
theorem appendixA_kthPrimeFactorDensity_four_valley :
    kthPrimeFactorDensity 4 (Nat.nth Nat.Prime 5) = 31 / 5005 ∧
      kthPrimeFactorDensity 4 (Nat.nth Nat.Prime 6) = 206 / 36465 ∧
      kthPrimeFactorDensity 4 (Nat.nth Nat.Prime 7) = 1308 / 230945 ∧
      kthPrimeFactorDensity 4 (Nat.nth Nat.Prime 6) <
        kthPrimeFactorDensity 4 (Nat.nth Nat.Prime 5) ∧
      kthPrimeFactorDensity 4 (Nat.nth Nat.Prime 6) <
        kthPrimeFactorDensity 4 (Nat.nth Nat.Prime 7) := by
  have h5 : kthPrimeFactorDensity 4 (Nat.nth Nat.Prime 5) = 31 / 5005 := by
    rw [kthPrimeFactorDensity_eq_exactDeltaNum 3 4 (by decide),
      show exactDeltaNum 3 4 = 186 by decide, show exactPrimorial 5 = 30030 by decide]; norm_num
  have h6 : kthPrimeFactorDensity 4 (Nat.nth Nat.Prime 6) = 206 / 36465 := by
    rw [kthPrimeFactorDensity_eq_exactDeltaNum 3 5 (by decide),
      show exactDeltaNum 3 5 = 2884 by decide, show exactPrimorial 6 = 510510 by decide]; norm_num
  have h7 : kthPrimeFactorDensity 4 (Nat.nth Nat.Prime 7) = 1308 / 230945 := by
    rw [kthPrimeFactorDensity_eq_exactDeltaNum 3 6 (by decide),
      show exactDeltaNum 3 6 = 54936 by decide, show exactPrimorial 7 = 9699690 by decide]
    norm_num
  refine ⟨h5, h6, h7, ?_, ?_⟩ <;> rw [h6]
  · rw [h5]; norm_num
  · rw [h7]; norm_num

/-- Appendix A explicit valley for $k = 5$ at $(p_8, p_9, p_{10}) = (23, 29, 31)$:
$d_5(p_8) = 336 / 312455$, $d_5(p_9) = 35272 / 35547765$,
$d_5(p_{10}) = 103905392 / 100280245065$, with $d_5(p_9) < d_5(p_8)$ and
$d_5(p_9) < d_5(p_{10})$. -/
theorem appendixA_kthPrimeFactorDensity_five_valley :
    kthPrimeFactorDensity 5 (Nat.nth Nat.Prime 8) = 336 / 312455 ∧
      kthPrimeFactorDensity 5 (Nat.nth Nat.Prime 9) = 35272 / 35547765 ∧
      kthPrimeFactorDensity 5 (Nat.nth Nat.Prime 10) = 103905392 / 100280245065 ∧
      kthPrimeFactorDensity 5 (Nat.nth Nat.Prime 9) <
        kthPrimeFactorDensity 5 (Nat.nth Nat.Prime 8) ∧
      kthPrimeFactorDensity 5 (Nat.nth Nat.Prime 9) <
        kthPrimeFactorDensity 5 (Nat.nth Nat.Prime 10) := by
  have h8 : kthPrimeFactorDensity 5 (Nat.nth Nat.Prime 8) = 336 / 312455 := by
    rw [kthPrimeFactorDensity_eq_exactDeltaNum 4 7 (by decide),
      show exactDeltaNum 4 7 = 239904 by decide, show exactPrimorial 8 = 223092870 by decide]
    norm_num
  have h9 : kthPrimeFactorDensity 5 (Nat.nth Nat.Prime 9) = 35272 / 35547765 := by
    rw [kthPrimeFactorDensity_eq_exactDeltaNum 4 8 (by decide),
      show exactDeltaNum 4 8 = 6419504 by decide, show exactPrimorial 9 = 6469693230 by decide]
    norm_num
  have h10 : kthPrimeFactorDensity 5 (Nat.nth Nat.Prime 10) = 103905392 / 100280245065 := by
    rw [kthPrimeFactorDensity_eq_exactDeltaNum 4 9 (by decide),
      show exactDeltaNum 4 9 = 207810784 by decide,
      show exactPrimorial 10 = 200560490130 by decide]
    norm_num
  refine ⟨h8, h9, h10, ?_, ?_⟩ <;> rw [h9]
  · rw [h8]; norm_num
  · rw [h10]; norm_num

end Papers.arxiv_2501_10333
