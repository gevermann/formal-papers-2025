module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Garrison Koch and Darren Narayan,
"Maximal bipartite graphs with a unique minimum dominating set", arXiv:2511.01719 (v1),
https://arxiv.org/abs/2511.01719v1. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Domination.Unique
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Bipartite Unique-Domination Bound, Simplifications, and Main Conjecture

Foundational arithmetic helpers, opposite-parity predecessor counting, the conjectured bipartite
unique-domination edge bound $m(n, \gamma)$, its $\gamma = 2$ closed-form simplification, the
main bipartite unique-domination conjecture, and the $\gamma = 1$ star characterization for
Garrison Koch and Darren Narayan, *Maximal bipartite graphs with a unique minimum dominating set*
(`arXiv:2511.01719v1`, `PaperDraft.tex`).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2511_01719`:

- **Ceiling-half helpers**: `ceilHalf`, `ceilHalf_def`, `nat_ceil_div_two_eq`,
  `int_ceil_div_two_eq`, `int_floor_div_two_eq`, `ceilHalf_eq_nat_ceil`, `ceilHalf_add_div_two`,
  `div_two_le_ceilHalf`, `ceilHalf_eq_of_even`, `ceilHalf_eq_of_odd`.
- **Opposite-parity predecessor count**: `oppositeParityPredCount`, `oppositeParityPredCount_def`,
  `oppositeParityPredCount_eq_div_two`, `oppositeParityPredCount_of_even`,
  `oppositeParityPredCount_of_odd`, `oppositeParityPredCount_add_one`.
- **Bipartite bound and cutoff excess**: `bipartiteCaseTwoCap`, `bipartiteCaseTwoCap_def`,
  `bipartiteCaseTwoCap_eq`, `bipartiteExcess`, `bipartiteExcess_def`,
  `bipartiteExcess_eq_sub_bipartiteCaseTwoCap`, `bipartiteExcess_coe`, `bipartiteExcessPrinted`,
  `bipartiteExcessPrinted_def`, `bipartiteExcessPrinted_eq_of_le_three`, `bipartiteDomBound`,
  `bipartiteDomBound_def`, `bipartiteDomBoundPrinted`, `bipartiteDomBoundPrinted_def`,
  `bipartiteDomBoundPrinted_eq_of_le_three`, `bipartiteDomBound_three_mul`,
  `bipartiteDomBound_of_le_cutoff`, `bipartiteDomBound_of_cutoff_le`,
  `bipartiteDomBound_ten_three`.
- **Closed form for $\gamma = 2$**: `four_dvd_mul_sub_two_of_even`, `four_dvd_sub_one_sq_of_odd`,
  `bipartiteDomBound_two_of_even`, `bipartiteDomBound_two_of_odd`, `bipartiteDomBound_two_eq`,
  `bipartiteDomBound_two_eq_add_mul`.
- **Main bipartite unique-domination conjecture**: `BipartiteUniqueDominationConjecture`,
  `bipartiteUniqueDominationConjecture_def`, `BipartiteUniqueDominationConjecture.edgeSet_ncard_le`,
  `BipartiteUniqueDominationConjecture.edgeSet_ncard_le_of_eq`,
  `BipartiteUniqueDominationConjecturePrinted`, `bipartiteUniqueDominationConjecturePrinted_def`.
- **Characterization of bipartite graphs with $\gamma = 1$**:
  `eq_starGraph_of_isBipartite_of_isDominatingSet_singleton`,
  `exists_eq_starGraph_of_isBipartite_of_dominationNumber_eq_one`,
  `starGraph_iso_completeBipartiteGraph`, `edgeSet_ncard_starGraph`,
  `starGraph_isUniqueMinDominatingSet`, `starGraph_hasUniqueMinDominatingSet`,
  `iso_completeBipartiteGraph_of_isBipartite_of_dominationNumber_eq_one`,
  `edgeSet_ncard_of_isBipartite_of_dominationNumber_eq_one`,
  `hasUniqueMinDominatingSet_of_isBipartite_of_dominationNumber_eq_one`,
  `isBipartite_dominationNumber_eq_one_characterization`,
  `not_hasUniqueMinDominatingSet_completeBipartiteGraph_unit_fin_one`.
- **Recalls of private-neighbor, perfect-domination, and minimum-edge bounds**:
  `extPrivateNeighbor_card_ge_two_of_uniqueMinDom`,
  `card_ge_three_mul_dominationNumber_of_uniqueMinDom`,
  `perfectDominatingSet_iff_minDom_and_sum_degree`,
  `perfectlyDominated_of_dominationNumber_eq_one`,
  `card_sub_dominationNumber_le_edgeSet_ncard`.

## Source correspondence

Corresponds to `PaperDraft.tex`:
- Section 1 (`ll. 145–150`): Conjecture 1 ->
  `BipartiteUniqueDominationConjecture`, `BipartiteUniqueDominationConjecture.edgeSet_ncard_le`;
  introductory $\gamma = 1$ star characterization (`l. 149`) ->
  `isBipartite_dominationNumber_eq_one_characterization` and helper star lemmas.
- Section 2 (`ll. 153–159`): Theorem 2 ->
  `extPrivateNeighbor_card_ge_two_of_uniqueMinDom`,
  `card_ge_three_mul_dominationNumber_of_uniqueMinDom`.
- Section 2.1 (`ll. 166–183`): Lemma 3 ->
  `oppositeParityPredCount`, `oppositeParityPredCount_of_even`, `oppositeParityPredCount_of_odd`;
  bound `m(n, \gamma)` and excess `\Phi(n, \gamma)` (`\label{thm:Constructions}`, `ll. 181–182,
  314–315, 380, 388, 465`, and Figure 1
  `m(10, 3) = 15`, `l. 516`) -> `bipartiteCaseTwoCap`, `bipartiteExcess`, `bipartiteDomBound`,
  regime simplifications, and `bipartiteDomBound_ten_three`;
  Definition 6 (`\label{defn:PerfecrDom}`, `ll. 479–482`) and Section 3 remark (`l. 1032`) ->
  `perfectDominatingSet_iff_minDom_and_sum_degree`,
  `perfectlyDominated_of_dominationNumber_eq_one`;
  minimum-edge bound (`l. 491`) -> `card_sub_dominationNumber_le_edgeSet_ncard`.
- Section 2.2 (`ll. 534–580`): Statement 10 ->
  `bipartiteDomBound_two_of_even`, `bipartiteDomBound_two_of_odd`, `bipartiteDomBound_two_eq`,
  `bipartiteDomBound_two_eq_add_mul`.

## Formalization Notes

In `PaperDraft.tex`, the formula for $\Phi(n, \gamma)$ is printed with a minus
sign before $\lfloor \gamma / 2 \rfloor$,
$\Phi_{\mathrm{printed}}(n, \gamma) = \max(0, n - 3\gamma - 2\lceil \gamma / 2 \rceil -
\lfloor \gamma / 2 \rfloor + 1)$,
whereas the cutoff separating Case 2 and Case 3 in the proof of Theorem 4 (`PaperDraft.tex`,
lines 314, 380, 388, 465) and in the third summand
$\min\{n - 3\gamma, 2\lceil \gamma / 2 \rceil - \lfloor \gamma / 2 \rfloor + 1\}$ is
$3\gamma + (2\lceil \gamma / 2 \rceil - \lfloor \gamma / 2 \rfloor + 1)$, corresponding to
$\Phi(n, \gamma) = n - (3\gamma + 2\lceil \gamma / 2 \rceil - \lfloor \gamma / 2 \rfloor + 1)
= \max(0, n - 3\gamma - 2\lceil \gamma / 2 \rceil + \lfloor \gamma / 2 \rfloor - 1)$
(which coincides with the printed formula for $\gamma \in \{2, 3\}$ when
$\lfloor \gamma / 2 \rfloor = 1$, but differs by $2(\lfloor \gamma / 2 \rfloor - 1)$ for
$\gamma \ge 4$).
-/

@[expose] public section

namespace Papers.arxiv_2511_01719

open SimpleGraph

/-! ### 1. Ceiling-Half Helpers -/

section CeilHalf

/-- Natural-number ceiling half $\lceil k / 2 \rceil = (k + 1) / 2$. -/
def ceilHalf (k : ℕ) : ℕ := (k + 1) / 2

@[simp, grind =]
lemma ceilHalf_def (k : ℕ) : ceilHalf k = (k + 1) / 2 := rfl

/-- The rational ceiling $\lceil k / 2 \rceil_+$ agrees with natural-number `(k + 1) / 2`. -/
theorem nat_ceil_div_two_eq (k : ℕ) : ⌈(k : ℚ) / 2⌉₊ = (k + 1) / 2 := by
  cases k with
  | zero => simp
  | succ m =>
    have hne : (m + 1 + 1) / 2 ≠ 0 := by omega
    rw [Nat.ceil_eq_iff hne]
    constructor
    · have hlt : 2 * (((m + 1 + 1) / 2 : ℕ) - 1) < m + 1 := by omega
      have hq : ((2 * (((m + 1 + 1) / 2 : ℕ) - 1) : ℕ) : ℚ) < ((m + 1 : ℕ) : ℚ) := by
        exact_mod_cast hlt
      push_cast at hq ⊢
      linarith
    · have hle : m + 1 ≤ 2 * ((m + 1 + 1) / 2) := by omega
      have hq : ((m + 1 : ℕ) : ℚ) ≤ ((2 * ((m + 1 + 1) / 2) : ℕ) : ℚ) := by exact_mod_cast hle
      push_cast at hq ⊢
      linarith

/-- The rational integer ceiling $\lceil k / 2 \rceil$ agrees with `((k + 1) / 2 : ℕ)`. -/
theorem int_ceil_div_two_eq (k : ℕ) : ⌈(k : ℚ) / 2⌉ = (((k + 1) / 2 : ℕ) : ℤ) := by
  rw [Int.ceil_eq_iff]
  constructor
  · have hlt : 2 * ((k + 1) / 2) < k + 2 := by omega
    have hq : ((2 * ((k + 1) / 2) : ℕ) : ℚ) < ((k + 2 : ℕ) : ℚ) := by exact_mod_cast hlt
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at hq
    simp only [Int.cast_natCast]
    linarith
  · have hle : k ≤ 2 * ((k + 1) / 2) := by omega
    have hq : (k : ℚ) ≤ ((2 * ((k + 1) / 2) : ℕ) : ℚ) := by exact_mod_cast hle
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hq
    simp only [Int.cast_natCast]
    linarith

/-- The rational integer floor $\lfloor k / 2 \rfloor$ agrees with `(k / 2 : ℕ)`. -/
theorem int_floor_div_two_eq (k : ℕ) : ⌊(k : ℚ) / 2⌋ = ((k / 2 : ℕ) : ℤ) := by
  rw [Int.floor_eq_iff]
  constructor
  · have hle : 2 * (k / 2) ≤ k := by omega
    have hq : ((2 * (k / 2) : ℕ) : ℚ) ≤ (k : ℚ) := by exact_mod_cast hle
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hq
    simp only [Int.cast_natCast]
    linarith
  · have hlt : k < 2 * (k / 2) + 2 := by omega
    have hq : (k : ℚ) < ((2 * (k / 2) + 2 : ℕ) : ℚ) := by exact_mod_cast hlt
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at hq
    simp only [Int.cast_natCast]
    linarith

/-- Equivalence between `ceilHalf k` and the rational natural-number ceiling `⌈(k : ℚ) / 2⌉₊`. -/
theorem ceilHalf_eq_nat_ceil (k : ℕ) : ceilHalf k = ⌈(k : ℚ) / 2⌉₊ :=
  (nat_ceil_div_two_eq k).symm

/-- Sum of ceiling half and floor half equals `k`. -/
theorem ceilHalf_add_div_two (k : ℕ) : ceilHalf k + k / 2 = k := by
  simp only [ceilHalf_def]
  omega

/-- Floor half is at most ceiling half. -/
theorem div_two_le_ceilHalf (k : ℕ) : k / 2 ≤ ceilHalf k := by
  simp only [ceilHalf_def]
  omega

/-- Ceiling half of an even natural number equals `k / 2`. -/
theorem ceilHalf_eq_of_even {k : ℕ} (hk : Even k) : ceilHalf k = k / 2 := by
  rcases hk with ⟨m, rfl⟩
  simp only [ceilHalf_def]
  omega

/-- Ceiling half of an odd natural number equals `k / 2 + 1`. -/
theorem ceilHalf_eq_of_odd {k : ℕ} (hk : Odd k) : ceilHalf k = k / 2 + 1 := by
  rcases hk with ⟨m, rfl⟩
  simp only [ceilHalf_def]
  omega

end CeilHalf

/-! ### 2. Opposite-Parity Smaller Positive Integer Count -/

section OppositeParityCount

/-- The number $\tau(n)$ of positive integers strictly smaller than `n` having parity opposite to
`n`. -/
def oppositeParityPredCount (n : ℕ) : ℕ :=
  ((Finset.Ico 1 n).filter fun k ↦ k % 2 ≠ n % 2).card

lemma oppositeParityPredCount_def (n : ℕ) :
    oppositeParityPredCount n = ((Finset.Ico 1 n).filter fun k ↦ k % 2 ≠ n % 2).card := rfl

private lemma oppositeParityPredCount_add_two (n : ℕ) :
    oppositeParityPredCount (n + 2) = oppositeParityPredCount n + 1 := by
  have hset : ((Finset.Ico 1 (n + 2)).filter fun k ↦ k % 2 ≠ (n + 2) % 2) =
      insert (n + 1) ((Finset.Ico 1 n).filter fun k ↦ k % 2 ≠ n % 2) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert]
    omega
  have hnot : n + 1 ∉ (Finset.Ico 1 n).filter fun k ↦ k % 2 ≠ n % 2 := by
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  rw [oppositeParityPredCount_def, hset, Finset.card_insert_of_notMem hnot,
    ← oppositeParityPredCount_def]

/-- For every natural number `n`, the count of positive integers `< n` of parity opposite to `n`
equals `n / 2`. -/
theorem oppositeParityPredCount_eq_div_two (n : ℕ) : oppositeParityPredCount n = n / 2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [oppositeParityPredCount_def]
  | one => simp [oppositeParityPredCount_def]
  | more k ih _ =>
    rw [oppositeParityPredCount_add_two, ih]
    omega

/-- For a positive even integer `n`, the number of positive integers `< n` of opposite parity
equals `(n + 1) / 2` (i.e. $\lceil n / 2 \rceil$) and `n / 2`. -/
theorem oppositeParityPredCount_of_even {n : ℕ} (hn : 0 < n) (heven : Even n) :
    oppositeParityPredCount n = (n + 1) / 2 ∧ (n + 1) / 2 = n / 2 := by
  rcases heven with ⟨k, rfl⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hind : ∀ t : ℕ, oppositeParityPredCount (2 * (t + 1)) = t + 1 := by
    intro t
    induction t with
    | zero =>
      have h2 : oppositeParityPredCount 2 = 1 := by decide
      simpa using h2
    | succ t ih =>
      rw [show 2 * (t + 1 + 1) = 2 * (t + 1) + 2 by omega, oppositeParityPredCount_add_two, ih]
  have hval := hind m
  rw [show m + 1 + (m + 1) = 2 * (m + 1) by omega, hval]
  omega

/-- For an odd natural number `n`, the number of positive integers `< n` of opposite parity
equals `(n + 1) / 2 - 1` (i.e. $\lceil n / 2 \rceil - 1$) and `n / 2`. -/
theorem oppositeParityPredCount_of_odd {n : ℕ} (hodd : Odd n) :
    oppositeParityPredCount n = (n + 1) / 2 - 1 ∧ (n + 1) / 2 - 1 = n / 2 := by
  rw [oppositeParityPredCount_eq_div_two]
  rcases hodd with ⟨k, rfl⟩
  omega

/-- Adding `0` (when `n` is even) or `1` (when `n` is odd) to `oppositeParityPredCount n` yields
`(n + 1) / 2`. -/
theorem oppositeParityPredCount_add_one (n : ℕ) :
    oppositeParityPredCount n + (if Even n then 0 else 1) = (n + 1) / 2 := by
  rw [oppositeParityPredCount_eq_div_two]
  split_ifs with he
  · rcases he with ⟨k, rfl⟩; omega
  · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp he; omega

end OppositeParityCount

/-! ### 3. Bipartite Unique-Domination Bound and Cutoff Excess -/

section BipartiteBound

/-- Capacity $2\lceil g / 2 \rceil - \lfloor g / 2 \rfloor + 1$ of the auxiliary vertex set in the
intermediate construction regime, written on `ℕ` without truncation as
`2 * ((g + 1) / 2) + 1 - g / 2`. -/
def bipartiteCaseTwoCap (g : ℕ) : ℕ := 2 * ((g + 1) / 2) + 1 - g / 2

lemma bipartiteCaseTwoCap_def (g : ℕ) :
    bipartiteCaseTwoCap g = 2 * ((g + 1) / 2) + 1 - g / 2 := rfl

/-- Exact equality between `2 * ((g + 1) / 2) - g / 2 + 1` and `bipartiteCaseTwoCap g`. -/
theorem bipartiteCaseTwoCap_eq (g : ℕ) :
    2 * ((g + 1) / 2) - g / 2 + 1 = bipartiteCaseTwoCap g := by
  rw [bipartiteCaseTwoCap_def]
  omega

/-- The repaired cutoff excess
$\Phi(n, g) = \max(0, n - (3g + 2\lceil g / 2 \rceil - \lfloor g / 2 \rfloor + 1))$. -/
def bipartiteExcess (n g : ℕ) : ℕ :=
  n - (3 * g + (2 * ((g + 1) / 2) - g / 2 + 1))

lemma bipartiteExcess_def (n g : ℕ) :
    bipartiteExcess n g = n - (3 * g + (2 * ((g + 1) / 2) - g / 2 + 1)) := rfl

/-- Expression of `bipartiteExcess n g` in terms of `bipartiteCaseTwoCap g`. -/
theorem bipartiteExcess_eq_sub_bipartiteCaseTwoCap (n g : ℕ) :
    bipartiteExcess n g = n - (3 * g + bipartiteCaseTwoCap g) := by
  rw [bipartiteExcess_def, bipartiteCaseTwoCap_eq]

/-- Integer equivalence identifying `bipartiteExcess n g` with
$\max(0, n - 3g - 2\lceil g / 2 \rceil + \lfloor g / 2 \rfloor - 1)$. -/
theorem bipartiteExcess_coe (n g : ℕ) :
    (bipartiteExcess n g : ℤ) =
      max 0 ((n : ℤ) - 3 * g - 2 * ⌈(g : ℚ) / 2⌉ + ⌊(g : ℚ) / 2⌋ - 1) := by
  rw [bipartiteExcess_def, int_ceil_div_two_eq, int_floor_div_two_eq]
  have hle : g / 2 ≤ 2 * ((g + 1) / 2) := by omega
  omega

/-- The verbatim printed excess formula
$\Phi_{\mathrm{printed}}(n, g) =
\max(0, n - 3g - 2\lceil g / 2 \rceil - \lfloor g / 2 \rfloor + 1)$. -/
def bipartiteExcessPrinted (n g : ℕ) : ℕ :=
  Int.toNat (max 0 ((n : ℤ) - 3 * g - 2 * ↑((g + 1) / 2) - ↑(g / 2) + 1))

lemma bipartiteExcessPrinted_def (n g : ℕ) :
    bipartiteExcessPrinted n g =
      Int.toNat (max 0 ((n : ℤ) - 3 * g - 2 * ↑((g + 1) / 2) - ↑(g / 2) + 1)) := rfl

/-- For `2 ≤ g ≤ 3`, the printed excess formula agrees with the repaired excess `bipartiteExcess`.
-/
theorem bipartiteExcessPrinted_eq_of_le_three {n g : ℕ} (hg2 : 2 ≤ g) (hg3 : g ≤ 3) :
    bipartiteExcessPrinted n g = bipartiteExcess n g := by
  rw [bipartiteExcessPrinted_def, bipartiteExcess_def]
  have hdiv : g / 2 = 1 := by omega
  omega

/-- The conjectured bipartite unique-domination edge bound $m(n, g)$ (using the repaired cutoff
excess `bipartiteExcess n g`). -/
def bipartiteDomBound (n g : ℕ) : ℕ :=
  2 * g + 2 * ((g + 1) / 2) * (g / 2) +
    min (n - 3 * g) (2 * ((g + 1) / 2) - g / 2 + 1) * (2 * ((g + 1) / 2) + 1) +
    ∑ i ∈ Finset.Icc 1 (bipartiteExcess n g), (2 * ((g + 1) / 2) + 1 + (i + 1) / 2)

lemma bipartiteDomBound_def (n g : ℕ) :
    bipartiteDomBound n g =
      2 * g + 2 * ((g + 1) / 2) * (g / 2) +
        min (n - 3 * g) (2 * ((g + 1) / 2) - g / 2 + 1) * (2 * ((g + 1) / 2) + 1) +
        ∑ i ∈ Finset.Icc 1 (bipartiteExcess n g), (2 * ((g + 1) / 2) + 1 + (i + 1) / 2) := rfl

/-- The verbatim printed bipartite bound formula using `bipartiteExcessPrinted n g`. -/
def bipartiteDomBoundPrinted (n g : ℕ) : ℕ :=
  2 * g + 2 * ((g + 1) / 2) * (g / 2) +
    min (n - 3 * g) (2 * ((g + 1) / 2) - g / 2 + 1) * (2 * ((g + 1) / 2) + 1) +
    ∑ i ∈ Finset.Icc 1 (bipartiteExcessPrinted n g), (2 * ((g + 1) / 2) + 1 + (i + 1) / 2)

lemma bipartiteDomBoundPrinted_def (n g : ℕ) :
    bipartiteDomBoundPrinted n g =
      2 * g + 2 * ((g + 1) / 2) * (g / 2) +
        min (n - 3 * g) (2 * ((g + 1) / 2) - g / 2 + 1) * (2 * ((g + 1) / 2) + 1) +
        ∑ i ∈ Finset.Icc 1 (bipartiteExcessPrinted n g),
          (2 * ((g + 1) / 2) + 1 + (i + 1) / 2) := rfl

/-- For `2 ≤ g ≤ 3`, `bipartiteDomBoundPrinted` agrees with `bipartiteDomBound`. -/
theorem bipartiteDomBoundPrinted_eq_of_le_three {n g : ℕ} (hg2 : 2 ≤ g) (hg3 : g ≤ 3) :
    bipartiteDomBoundPrinted n g = bipartiteDomBound n g := by
  rw [bipartiteDomBoundPrinted_def, bipartiteDomBound_def,
    bipartiteExcessPrinted_eq_of_le_three hg2 hg3]

/-- Simplification of `bipartiteDomBound` in the extremal order regime `n = 3 * g`. -/
theorem bipartiteDomBound_three_mul (g : ℕ) :
    bipartiteDomBound (3 * g) g = 2 * g + 2 * ((g + 1) / 2) * (g / 2) := by
  have hex : bipartiteExcess (3 * g) g = 0 := by
    rw [bipartiteExcess_def]
    omega
  rw [bipartiteDomBound_def, hex]
  simp

/-- Simplification of `bipartiteDomBound` in the intermediate regime
`3 * g ≤ n ≤ 3 * g + (2 * ((g + 1) / 2) - g / 2 + 1)`. -/
theorem bipartiteDomBound_of_le_cutoff {n g : ℕ} (hlo : 3 * g ≤ n)
    (hhi : n ≤ 3 * g + (2 * ((g + 1) / 2) - g / 2 + 1)) :
    bipartiteDomBound n g =
      2 * g + 2 * ((g + 1) / 2) * (g / 2) + (n - 3 * g) * (2 * ((g + 1) / 2) + 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hlo
  have hr : r ≤ 2 * ((g + 1) / 2) - g / 2 + 1 := by omega
  have hex : bipartiteExcess (3 * g + r) g = 0 := by
    rw [bipartiteExcess_def]
    omega
  rw [bipartiteDomBound_def, hex, Nat.add_sub_cancel_left, min_eq_left hr]
  simp

/-- Simplification of `bipartiteDomBound` in the upper regime
`3 * g + (2 * ((g + 1) / 2) - g / 2 + 1) ≤ n`. -/
theorem bipartiteDomBound_of_cutoff_le {n g : ℕ}
    (h : 3 * g + (2 * ((g + 1) / 2) - g / 2 + 1) ≤ n) :
    bipartiteDomBound n g =
      2 * g + 2 * ((g + 1) / 2) * (g / 2) +
        (2 * ((g + 1) / 2) - g / 2 + 1) * (2 * ((g + 1) / 2) + 1) +
        ∑ i ∈ Finset.Icc 1 (n - (3 * g + (2 * ((g + 1) / 2) - g / 2 + 1))),
          (2 * ((g + 1) / 2) + 1 + (i + 1) / 2) := by
  have hcap : 2 * ((g + 1) / 2) - g / 2 + 1 ≤ n - 3 * g := by omega
  rw [bipartiteDomBound_def, bipartiteExcess_def, min_eq_right hcap]

/-- Exact value `m(10, 3) = 15`. -/
theorem bipartiteDomBound_ten_three : bipartiteDomBound 10 3 = 15 := by
  rw [bipartiteDomBound_of_le_cutoff (by decide) (by decide)]

end BipartiteBound

/-! ### 4. Closed Form When `g = 2` -/

section GammaTwoBound

/-- For even `n`, `4` divides `n * (n - 2)`. -/
theorem four_dvd_mul_sub_two_of_even {n : ℕ} (heven : Even n) : 4 ∣ n * (n - 2) := by
  rcases heven with ⟨k, rfl⟩
  cases k with
  | zero => simp
  | succ m =>
    refine ⟨(m + 1) * m, ?_⟩
    have hsub : m + 1 + (m + 1) - 2 = 2 * m := by omega
    rw [hsub]
    ring

/-- For odd `n`, `4` divides `(n - 1) ^ 2`. -/
theorem four_dvd_sub_one_sq_of_odd {n : ℕ} (hodd : Odd n) : 4 ∣ (n - 1) ^ 2 := by
  rcases hodd with ⟨k, rfl⟩
  refine ⟨k ^ 2, ?_⟩
  have hsub : 2 * k + 1 - 1 = 2 * k := by omega
  rw [hsub]
  ring

private lemma sum_Icc_ceilHalf (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, (i + 1) / 2 = ((m + 1) / 2) * (m / 2 + 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnot, ih]
    rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have h1 : (t + t + 1) / 2 = t := by omega
      have h2 : (t + t) / 2 = t := by omega
      have h3 : (t + t + 1 + 1) / 2 = t + 1 := by omega
      rw [h1, h2, h3]
      ring
    · have h1 : (2 * t + 1 + 1) / 2 = t + 1 := by omega
      have h2 : (2 * t + 1) / 2 = t := by omega
      have h3 : (2 * t + 1 + 1 + 1) / 2 = t + 1 := by omega
      rw [h1, h2, h3]
      ring

private lemma bipartiteDomBound_two_of_eight_le {n : ℕ} (hn : 8 ≤ n) :
    bipartiteDomBound n 2 = 12 + 3 * (n - 8) + ((n - 7) / 2) * ((n - 8) / 2 + 1) := by
  have hcut : 3 * 2 + (2 * ((2 + 1) / 2) - 2 / 2 + 1) ≤ n := by omega
  rw [bipartiteDomBound_of_cutoff_le hcut]
  have h1 : 2 * 2 + 2 * ((2 + 1) / 2) * (2 / 2) +
      (2 * ((2 + 1) / 2) - 2 / 2 + 1) * (2 * ((2 + 1) / 2) + 1) = 12 := by decide
  have h2 : n - (3 * 2 + (2 * ((2 + 1) / 2) - 2 / 2 + 1)) = n - 8 := by omega
  have h3 : ∀ i : ℕ, 2 * ((2 + 1) / 2) + 1 + (i + 1) / 2 = 3 + (i + 1) / 2 := fun i ↦ by omega
  rw [h1, h2, Finset.sum_congr rfl (fun i _ ↦ h3 i), Finset.sum_add_distrib, Finset.sum_const,
    Nat.card_Icc, smul_eq_mul, sum_Icc_ceilHalf]
  have h4 : n - 8 + 1 - 1 = n - 8 := by omega
  have h5 : n - 8 + 1 = n - 7 := by omega
  rw [h4, h5]
  ring

/-- Closed form for `bipartiteDomBound n 2` when `6 ≤ n` and `n` is even. -/
theorem bipartiteDomBound_two_of_even {n : ℕ} (hn : 6 ≤ n) (heven : Even n) :
    bipartiteDomBound n 2 = n * (n - 2) / 4 := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · decide
  · have h8 : 8 ≤ n := by
      rcases heven with ⟨k, rfl⟩
      omega
    rw [bipartiteDomBound_two_of_eight_le h8]
    rcases heven with ⟨k, rfl⟩
    have hk : 4 ≤ k := by omega
    have h1 : k + k - 8 = 2 * (k - 4) := by omega
    have h2 : (k + k - 7) / 2 = k - 4 := by omega
    have h3 : (k + k - 8) / 2 = k - 4 := by omega
    have h4 : (k + k) * (k + k - 2) / 4 = k * (k - 1) := by
      have hmul : (k + k) * (k + k - 2) = 4 * (k * (k - 1)) := by
        have hsub : k + k - 2 = 2 * (k - 1) := by omega
        rw [hsub]
        ring
      rw [hmul, Nat.mul_div_right _ (by decide)]
    rw [h2, h3, h1, h4]
    zify [hk, show 1 ≤ k by omega]
    ring

/-- Closed form for `bipartiteDomBound n 2` when `6 ≤ n` and `n` is odd. -/
theorem bipartiteDomBound_two_of_odd {n : ℕ} (hn : 6 ≤ n) (hodd : Odd n) :
    bipartiteDomBound n 2 = (n - 1) ^ 2 / 4 := by
  rcases hodd with ⟨k, rfl⟩
  by_cases h3 : k = 3
  · subst h3
    decide
  · have hk : 4 ≤ k := by omega
    have h8 : 8 ≤ 2 * k + 1 := by omega
    rw [bipartiteDomBound_two_of_eight_le h8]
    have h1 : 2 * k + 1 - 8 = 2 * (k - 4) + 1 := by omega
    have h2 : (2 * k + 1 - 7) / 2 = k - 3 := by omega
    have h3' : (2 * k + 1 - 8) / 2 = k - 4 := by omega
    have h4 : (2 * k + 1 - 1) ^ 2 / 4 = k ^ 2 := by
      have hsub : 2 * k + 1 - 1 = 2 * k := by omega
      have hsq : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
      rw [hsub, hsq, Nat.mul_div_right _ (by decide)]
    rw [h2, h3', h1, h4]
    have h5 : k - 4 + 1 = k - 3 := by omega
    rw [h5]
    zify [hk, show 3 ≤ k by omega]
    ring

/-- Unified closed form for `bipartiteDomBound n 2` for all `6 ≤ n`. -/
theorem bipartiteDomBound_two_eq {n : ℕ} (hn : 6 ≤ n) :
    bipartiteDomBound n 2 = if Even n then n * (n - 2) / 4 else (n - 1) ^ 2 / 4 := by
  split_ifs with he
  · exact bipartiteDomBound_two_of_even hn he
  · exact bipartiteDomBound_two_of_odd hn (Nat.not_even_iff_odd.mp he)

/-- Alternative form $m(n, 2) = (n - 2) + \lceil (n - 3) / 2 \rceil \lfloor (n - 3) / 2 \rfloor$
for all `6 ≤ n`. -/
theorem bipartiteDomBound_two_eq_add_mul {n : ℕ} (hn : 6 ≤ n) :
    bipartiteDomBound n 2 = n - 2 + ((n - 2) / 2) * ((n - 3) / 2) := by
  rw [bipartiteDomBound_two_eq hn]
  split_ifs with he
  · rcases he with ⟨k, rfl⟩
    have hk : 3 ≤ k := by omega
    have h1 : (k + k) * (k + k - 2) = 4 * (k * (k - 1)) := by
      have hsub : k + k - 2 = 2 * (k - 1) := by omega
      rw [hsub]
      ring
    have h2 : (k + k - 2) / 2 = k - 1 := by omega
    have h3 : (k + k - 3) / 2 = k - 2 := by omega
    rw [h1, Nat.mul_div_right _ (by decide), h2, h3]
    zify [hk, show 2 ≤ k by omega, show 1 ≤ k by omega, show 2 ≤ k + k by omega]
    ring
  · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp he
    have hk : 3 ≤ k := by omega
    have h1 : (2 * k + 1 - 1) ^ 2 = 4 * k ^ 2 := by
      have hsub : 2 * k + 1 - 1 = 2 * k := by omega
      rw [hsub]
      ring
    have h2 : (2 * k + 1 - 2) / 2 = k - 1 := by omega
    have h3 : (2 * k + 1 - 3) / 2 = k - 1 := by omega
    rw [h1, Nat.mul_div_right _ (by decide), h2, h3]
    zify [hk, show 1 ≤ k by omega, show 2 ≤ 2 * k + 1 by omega]
    ring

end GammaTwoBound

/-! ### 5. Main Bipartite Unique-Domination Conjecture -/

section MainConjecture

/-- **Bipartite unique-domination conjecture** (repaired excess): every finite bipartite graph
without isolated vertices on `n` vertices, with domination number `g ≥ 2` (`3 * g ≤ n`) and a
unique minimum dominating set, has at most `bipartiteDomBound n g` edges. -/
def BipartiteUniqueDominationConjecture : Prop :=
  ∀ (n g : ℕ), 2 ≤ g → 3 * g ≤ n →
    ∀ (G : SimpleGraph (Fin n)),
      G.IsBipartite → (∀ v, ∃ u, G.Adj v u) →
      G.dominationNumber = g → G.HasUniqueMinDominatingSet →
      G.edgeSet.ncard ≤ bipartiteDomBound n g

lemma bipartiteUniqueDominationConjecture_def :
    BipartiteUniqueDominationConjecture ↔
      ∀ (n g : ℕ), 2 ≤ g → 3 * g ≤ n →
        ∀ (G : SimpleGraph (Fin n)),
          G.IsBipartite → (∀ v, ∃ u, G.Adj v u) →
          G.dominationNumber = g → G.HasUniqueMinDominatingSet →
          G.edgeSet.ncard ≤ bipartiteDomBound n g := Iff.rfl

/-- Polymorphic transfer of `BipartiteUniqueDominationConjecture` to an arbitrary finite vertex
type `V`. -/
theorem BipartiteUniqueDominationConjecture.edgeSet_ncard_le
    (hconj : BipartiteUniqueDominationConjecture)
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hbip : G.IsBipartite) (hnoiso : ∀ v, ∃ u, G.Adj v u)
    (hg : 2 ≤ G.dominationNumber) (hU : G.HasUniqueMinDominatingSet) :
    G.edgeSet.ncard ≤ bipartiteDomBound (Fintype.card V) G.dominationNumber := by
  let e : G ≃g G.overFin rfl := G.overFinIso rfl
  have hbip' : (G.overFin rfl).IsBipartite := hbip.of_hom e.symm.toHom
  have hnoiso' : ∀ w, ∃ z, (G.overFin rfl).Adj w z := fun w ↦ by
    obtain ⟨u, hu⟩ := hnoiso (e.symm w)
    refine ⟨e u, ?_⟩
    rw [← e.apply_symm_apply w, e.map_adj_iff]
    exact hu
  have hU' : (G.overFin rfl).HasUniqueMinDominatingSet := e.hasUniqueMinDominatingSet_iff.mp hU
  have h3g : 3 * G.dominationNumber ≤ Fintype.card V :=
    three_mul_dominationNumber_le_card_of_hasUniqueMinDominatingSet hnoiso hU
  have hcard : G.edgeSet.ncard = (G.overFin rfl).edgeSet.ncard := by
    simp only [Set.ncard_def]
    exact Nat.card_congr e.mapEdgeSet
  rw [hcard]
  exact hconj (Fintype.card V) G.dominationNumber hg h3g (G.overFin rfl) hbip' hnoiso'
    e.dominationNumber_eq.symm hU'

/-- Polymorphic transfer of `BipartiteUniqueDominationConjecture` with explicit order `n` and
domination number `g`. -/
theorem BipartiteUniqueDominationConjecture.edgeSet_ncard_le_of_eq
    (hconj : BipartiteUniqueDominationConjecture)
    {V : Type*} [Fintype V] {n g : ℕ} (hn : Fintype.card V = n)
    {G : SimpleGraph V} (hbip : G.IsBipartite) (hnoiso : ∀ v, ∃ u, G.Adj v u)
    (hg : 2 ≤ g) (hdom : G.dominationNumber = g) (hU : G.HasUniqueMinDominatingSet) :
    G.edgeSet.ncard ≤ bipartiteDomBound n g := by
  subst hn
  rw [← hdom]
  exact hconj.edgeSet_ncard_le hbip hnoiso (hdom ▸ hg) hU

/-- The printed version of the bipartite unique-domination conjecture using
`bipartiteDomBoundPrinted n g` (falsified for `g ≥ 4`). -/
def BipartiteUniqueDominationConjecturePrinted : Prop :=
  ∀ (n g : ℕ), 2 ≤ g → 3 * g ≤ n →
    ∀ (G : SimpleGraph (Fin n)),
      G.IsBipartite → (∀ v, ∃ u, G.Adj v u) →
      G.dominationNumber = g → G.HasUniqueMinDominatingSet →
      G.edgeSet.ncard ≤ bipartiteDomBoundPrinted n g

lemma bipartiteUniqueDominationConjecturePrinted_def :
    BipartiteUniqueDominationConjecturePrinted ↔
      ∀ (n g : ℕ), 2 ≤ g → 3 * g ≤ n →
        ∀ (G : SimpleGraph (Fin n)),
          G.IsBipartite → (∀ v, ∃ u, G.Adj v u) →
          G.dominationNumber = g → G.HasUniqueMinDominatingSet →
          G.edgeSet.ncard ≤ bipartiteDomBoundPrinted n g := Iff.rfl

end MainConjecture

/-! ### 6. Star Characterization for `γ = 1` -/

section GammaOneStar

/-- A bipartite graph dominated by a singleton `{c}` coincides with `starGraph c`. -/
theorem eq_starGraph_of_isBipartite_of_isDominatingSet_singleton {V : Type*}
    {G : SimpleGraph V} {c : V} (hbip : G.IsBipartite)
    (hdom : G.IsDominatingSet ({c} : Set V)) : G = starGraph c := by
  obtain ⟨col⟩ := hbip
  ext u v
  refine ⟨fun huv ↦ ?_, fun huv ↦ ?_⟩
  · have hne : u ≠ v := G.ne_of_adj huv
    rw [starGraph_adj]
    refine ⟨hne, ?_⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨w₁, huc_mem, huc⟩ := hdom u (by simpa using hnot.1)
    obtain ⟨w₂, hvc_mem, hvc⟩ := hdom v (by simpa using hnot.2)
    rw [Set.mem_singleton_iff] at huc_mem hvc_mem
    have hcu : col u ≠ col c := col.valid (huc_mem ▸ huc)
    have hcv : col v ≠ col c := col.valid (hvc_mem ▸ hvc)
    have hcol : col u ≠ col v := col.valid huv
    omega
  · rw [starGraph_adj] at huv
    rcases huv with ⟨hne, rfl | rfl⟩
    · obtain ⟨w, hw, hvw⟩ := hdom v (by simpa using hne.symm)
      rw [Set.mem_singleton_iff] at hw
      exact hw ▸ hvw.symm
    · obtain ⟨w, hw, huw⟩ := hdom u (by simpa using hne)
      rw [Set.mem_singleton_iff] at hw
      exact hw ▸ huw

/-- Every finite bipartite graph with domination number `1` is a star graph `starGraph c` for
some center vertex `c`. -/
theorem exists_eq_starGraph_of_isBipartite_of_dominationNumber_eq_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hbip : G.IsBipartite) (hdom : G.dominationNumber = 1) :
    ∃ c : V, G = starGraph c := by
  obtain ⟨D, hD, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  rw [hdom] at hcard
  obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hcard
  refine ⟨c, eq_starGraph_of_isBipartite_of_isDominatingSet_singleton hbip ?_⟩
  simpa using hD

/-- Any star graph `starGraph c` on a finite vertex type `V` is isomorphic to
`completeBipartiteGraph Unit (Fin (Fintype.card V - 1))`. -/
theorem starGraph_iso_completeBipartiteGraph {V : Type*} [Fintype V] (c : V) :
    Nonempty (starGraph c ≃g completeBipartiteGraph Unit (Fin (Fintype.card V - 1))) := by
  classical
  have hcard : Fintype.card {v : V // v ≠ c} = Fintype.card V - 1 :=
    (Fintype.card_subtype_compl (fun v : V ↦ v = c)).trans (by simp)
  let eRest : {v : V // v ≠ c} ≃ Fin (Fintype.card V - 1) := Fintype.equivFinOfCardEq hcard
  let e : V ≃ Unit ⊕ Fin (Fintype.card V - 1) :=
    { toFun := fun v ↦ if hv : v = c then Sum.inl () else Sum.inr (eRest ⟨v, hv⟩)
      invFun := Sum.elim (fun _ ↦ c) (fun i ↦ (eRest.symm i).1)
      left_inv := fun v ↦ by
        by_cases hv : v = c <;> simp [hv]
      right_inv := fun s ↦ by
        rcases s with ⟨⟩ | i
        · simp
        · have hne : (eRest.symm i).1 ≠ c := (eRest.symm i).2
          simp [hne] }
  refine ⟨⟨e, ?_⟩⟩
  intro u v
  by_cases hu : u = c <;> by_cases hv : v = c <;> simp [e, hu, hv, Ne.symm]

/-- The edge count of `starGraph c` on a finite vertex type `V` is `Fintype.card V - 1`. -/
theorem edgeSet_ncard_starGraph {V : Type*} [Fintype V] (c : V) :
    (starGraph c).edgeSet.ncard = Fintype.card V - 1 := by
  have htree := (isTree_starGraph c).ncard_edgeSet_add_one
  rw [Nat.card_eq_fintype_card] at htree
  omega

/-- On a finite vertex type of cardinality at least `3`, `{c}` is the unique minimum dominating
set of `starGraph c`. -/
theorem starGraph_isUniqueMinDominatingSet {V : Type*} [Fintype V] {c : V}
    (hn : 3 ≤ Fintype.card V) : (starGraph c).IsUniqueMinDominatingSet {c} := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hdom : (starGraph c).IsDominatingSet (({c} : Finset V) : Set V) := fun u hu ↦ by
    have huc : u ≠ c := by simpa using hu
    exact ⟨c, Finset.mem_singleton_self c, (starGraph_adj).mpr ⟨huc, Or.inr rfl⟩⟩
  have hnum : (starGraph c).dominationNumber = 1 :=
    le_antisymm ((starGraph c).dominationNumber_le_of_isDominatingSet hdom |>.trans_eq (by simp))
      (starGraph c).one_le_dominationNumber_of_nonempty
  have hmin : (starGraph c).IsMinDominatingSet {c} :=
    (starGraph c).isMinDominatingSet_iff {c} |>.mpr ⟨hdom, by simp [hnum]⟩
  refine ((starGraph c).isUniqueMinDominatingSet_iff {c}).mpr ⟨hmin, fun K hK ↦ ?_⟩
  have hKcard : K.card = 1 := hK.card_eq.trans hnum
  obtain ⟨d, rfl⟩ := Finset.card_eq_one.mp hKcard
  by_cases hdc : d = c
  · subst hdc; rfl
  · exfalso
    have hsub_lt : ({c, d} : Finset V).card < (Finset.univ : Finset V).card := by
      have hle2 : ({c, d} : Finset V).card ≤ 2 := Finset.card_le_two
      rw [Finset.card_univ]
      omega
    obtain ⟨w, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hsub_lt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    obtain ⟨z, hz, hwz⟩ := hK.isDominatingSet w (by simpa using hw.2.2)
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hz
    subst hz
    rw [starGraph_adj] at hwz
    rcases hwz.2 with rfl | rfl
    · exact hw.2.1 rfl
    · exact hdc rfl

/-- On a finite vertex type of cardinality at least `3`, `starGraph c` is uniquely dominatable. -/
theorem starGraph_hasUniqueMinDominatingSet {V : Type*} [Fintype V] (c : V)
    (hn : 3 ≤ Fintype.card V) : (starGraph c).HasUniqueMinDominatingSet :=
  ((starGraph c).hasUniqueMinDominatingSet_iff_exists_isUniqueMinDominatingSet).mpr
    ⟨{c}, starGraph_isUniqueMinDominatingSet hn⟩

/-- Every finite bipartite graph with domination number `1` is isomorphic to
$K_{1, |V| - 1}$. -/
theorem iso_completeBipartiteGraph_of_isBipartite_of_dominationNumber_eq_one
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hbip : G.IsBipartite) (hdom : G.dominationNumber = 1) :
    Nonempty (G ≃g completeBipartiteGraph Unit (Fin (Fintype.card V - 1))) := by
  obtain ⟨c, rfl⟩ := exists_eq_starGraph_of_isBipartite_of_dominationNumber_eq_one hbip hdom
  exact starGraph_iso_completeBipartiteGraph c

/-- Every finite bipartite graph with domination number `1` has `Fintype.card V - 1` edges. -/
theorem edgeSet_ncard_of_isBipartite_of_dominationNumber_eq_one
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hbip : G.IsBipartite) (hdom : G.dominationNumber = 1) :
    G.edgeSet.ncard = Fintype.card V - 1 := by
  obtain ⟨c, rfl⟩ := exists_eq_starGraph_of_isBipartite_of_dominationNumber_eq_one hbip hdom
  exact edgeSet_ncard_starGraph c

/-- Every finite bipartite graph of order at least `3` with domination number `1` has a unique
minimum dominating set. -/
theorem hasUniqueMinDominatingSet_of_isBipartite_of_dominationNumber_eq_one
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hbip : G.IsBipartite) (hdom : G.dominationNumber = 1) (hn : 3 ≤ Fintype.card V) :
    G.HasUniqueMinDominatingSet := by
  obtain ⟨c, rfl⟩ := exists_eq_starGraph_of_isBipartite_of_dominationNumber_eq_one hbip hdom
  exact starGraph_hasUniqueMinDominatingSet c hn

/-- Complete characterization of finite bipartite graphs without isolated vertices and with
domination number `1`: they have order at least `2`, edge count `Fintype.card V - 1`, are
isomorphic to $K_{1, |V| - 1}$, and have a unique minimum dominating set whenever
`3 ≤ Fintype.card V`. -/
theorem isBipartite_dominationNumber_eq_one_characterization
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hbip : G.IsBipartite) (hnoiso : ∀ v, ∃ u, G.Adj v u)
    (hdom : G.dominationNumber = 1) :
    2 ≤ Fintype.card V ∧
      G.edgeSet.ncard = Fintype.card V - 1 ∧
      Nonempty (G ≃g completeBipartiteGraph Unit (Fin (Fintype.card V - 1))) ∧
      (3 ≤ Fintype.card V → G.HasUniqueMinDominatingSet) := by
  have hne : Nonempty V := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have hzero := G.dominationNumber_of_isEmpty
    omega
  obtain ⟨v⟩ := hne
  obtain ⟨u, huv⟩ := hnoiso v
  have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨v, u, G.ne_of_adj huv⟩
  exact ⟨h2, edgeSet_ncard_of_isBipartite_of_dominationNumber_eq_one hbip hdom,
    iso_completeBipartiteGraph_of_isBipartite_of_dominationNumber_eq_one hbip hdom,
    fun hn3 ↦ hasUniqueMinDominatingSet_of_isBipartite_of_dominationNumber_eq_one hbip hdom hn3⟩

/-- Sharpness witness for `3 ≤ Fintype.card V`: the `2`-vertex star $K_{1,1}$ does not have a
unique minimum dominating set. -/
theorem not_hasUniqueMinDominatingSet_completeBipartiteGraph_unit_fin_one :
    ¬ (completeBipartiteGraph Unit (Fin 1)).HasUniqueMinDominatingSet := by
  let e : completeBipartiteGraph Unit (Fin 1) ≃g (⊤ : SimpleGraph (Fin 2)) :=
    { toFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
      invFun := fun i ↦ if i = 0 then Sum.inl () else Sum.inr 0
      left_inv := fun s ↦ by
        rcases s with ⟨⟩ | j
        · simp
        · fin_cases j; simp
      right_inv := fun i ↦ by
        fin_cases i <;> simp
      map_rel_iff' := fun {a b} ↦ by
        rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j <;> simp }
  rw [e.hasUniqueMinDominatingSet_iff]
  exact not_hasUniqueMinDominatingSet_top_fin_two

end GammaOneStar

/-! ### 7. Recalls of Theorem 2, Definition 6, and Minimum-Edge Bound -/

section Recalls

/-- In a finite graph without isolated vertices, every vertex `v` in a unique minimum dominating
set `D` has at least two exterior private neighbors relative to `D`. -/
theorem extPrivateNeighbor_card_ge_two_of_uniqueMinDom {V : Type*} [Fintype V]
    {G : SimpleGraph V} {D : Finset V}
    (hnoiso : ∀ v : V, ∃ u : V, G.Adj v u)
    (hD : G.IsUniqueMinDominatingSet D) {v : V} (hv : v ∈ D) :
    2 ≤ (G.extPrivateNeighborFinset v D).card :=
  SimpleGraph.two_le_card_extPrivateNeighborFinset_of_isUniqueMinDominatingSet hnoiso hD hv

/-- Any finite graph without isolated vertices that has a unique minimum dominating set satisfies
$3\gamma(G) \le |V(G)|$. -/
theorem card_ge_three_mul_dominationNumber_of_uniqueMinDom {V : Type*} [Fintype V]
    {G : SimpleGraph V}
    (hnoiso : ∀ v : V, ∃ u : V, G.Adj v u)
    (hU : G.HasUniqueMinDominatingSet) :
    3 * G.dominationNumber ≤ Fintype.card V :=
  SimpleGraph.three_mul_dominationNumber_le_card_of_hasUniqueMinDominatingSet hnoiso hU

/-- Degree-sum characterization of perfect domination: `D` is a perfect dominating set of `G` iff
`D` is a minimum dominating set with $\sum_{x \in D} \deg_G(x) = |V(G)| - \gamma(G)$. -/
theorem perfectDominatingSet_iff_minDom_and_sum_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) :
    G.IsPerfectDominatingSet D ↔
      G.IsMinDominatingSet D ∧ ∑ x ∈ D, G.degree x = Fintype.card V - G.dominationNumber :=
  SimpleGraph.isPerfectDominatingSet_iff_isMinDominatingSet_and_sum_degree_eq G D

/-- Every finite graph with domination number `1` is perfectly dominated. -/
theorem perfectlyDominated_of_dominationNumber_eq_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} (h : G.dominationNumber = 1) : G.IsPerfectlyDominated :=
  SimpleGraph.isPerfectlyDominated_of_dominationNumber_eq_one h

/-- Any finite graph `G` has at least $|V(G)| - \gamma(G)$ edges. -/
theorem card_sub_dominationNumber_le_edgeSet_ncard {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Fintype.card V - G.dominationNumber ≤ G.edgeSet.ncard := by
  classical
  obtain ⟨D, hD, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  let S : Finset V := Finset.univ \ D
  have hdomS : ∀ v ∈ S, ∃ d ∈ D, G.Adj v d := fun v hv ↦
    hD v (Finset.mem_sdiff.mp hv).2
  choose f hfD hadj using hdomS
  let g : S → Sym2 V := fun v ↦ s(v.1, f v.1 v.2)
  have hginj : Function.Injective g := by
    intro v₁ v₂ heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Subtype.ext h1
    · exfalso
      exact (Finset.mem_sdiff.mp v₁.2).2 (h1 ▸ hfD v₂.1 v₂.2)
  have hsub : Finset.univ.image g ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he
    exact G.mem_edgeFinset.mpr (hadj v.1 v.2)
  have hScard : S.card = Fintype.card V - G.dominationNumber := by
    simp [S, Finset.card_sdiff, hcard]
  have hle : S.card ≤ G.edgeFinset.card := by
    calc S.card = Fintype.card S := (Fintype.card_coe S).symm
      _ = (Finset.univ.image g).card :=
        (Finset.card_image_of_injective Finset.univ hginj).symm
      _ ≤ G.edgeFinset.card := Finset.card_le_card hsub
  have hedges : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, G.coe_edgeFinset]
  omega

end Recalls

end Papers.arxiv_2511_01719
