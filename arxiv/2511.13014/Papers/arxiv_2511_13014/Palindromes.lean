module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Solon P. Pissis, "Maximal Palindromes in
   MPC: Simple and Optimal", arXiv:2511.13014, https://arxiv.org/abs/2511.13014. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.KMP.Basic
public import CslibFrontier.Algorithms.Lean.Palindrome.Basic
public import CslibFrontier.Foundations.Data.List.CommonPrefix
public import CslibFrontier.Foundations.Data.List.Palindrome
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.List.Palindrome
public import Mathlib.Data.List.PeriodicityLemma
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert
import Mathlib.Order.Interval.Finset.Nat

/-!
# Palindromes, Periodicity, LCP Reduction, and Structural Lemma

Formalizes Section 2 (`sec:prel`, Fact `fct:per-pal`, LCP-to-palindrome reduction) and the
combinatorial results of Section 3 (`sec:algo`, Lemma `lem:structural`, Fact `fct:ext`,
Fact `fct:max`) of Solon P. Pissis, *Maximal Palindromes in MPC: Simple and Optimal*
(`arXiv:2511.13014`).

## Main definitions

* `Papers.arxiv_2511_13014.IsPeriod`: alias for `Cslib.Algorithms.Lean.KMP.IsPeriod`.
* `Papers.arxiv_2511_13014.IsStringPeriod`: positive string period `1 ≤ p ≤ w.length`.
* `Papers.arxiv_2511_13014.doubled`: the doubled string `S ++ S.reverse`.
* `Papers.arxiv_2511_13014.lcpAt`: longest common prefix length of `S.drop i` and `S.drop j`.
* `Papers.arxiv_2511_13014.centerInB2`: centers in the second block `B₂` of a `4ℓ'`-superblock.
* `Papers.arxiv_2511_13014.prefixPalLengths`: the set `𝒫_F` of palindromic prefixes of `F`
  centered in `B₂` (represented by their lengths in `[2ℓ' + 1, 4ℓ']`).
* `Papers.arxiv_2511_13014.maxPalCenters`: the set `ℳ_F` of centers in `B₂` whose maximal
  palindrome in `S` exceeds `F` or is a prefix of `F`.

## Main results

* `Papers.arxiv_2511_13014.fact_per_pal` and `fact_per_pal_minPeriod`: Fact 2.1 (`fct:per-pal`).
* `Papers.arxiv_2511_13014.radius_odd_eq_min_lcpAt` and `radius_even_eq_min_lcpAt`: exact
  LCP-to-maximal-palindrome reduction on `S ++ S.reverse` (Section 2).
* `Papers.arxiv_2511_13014.lemma_structural`: Lemma 3.1 (`lem:structural`).
* `Papers.arxiv_2511_13014.fact_ext`: Fact 3.3 (`fct:ext`).
* `Papers.arxiv_2511_13014.fact_max` and `fact_max_symm`: Fact 3.4 (`fct:max`).
-/

public section

namespace Papers.arxiv_2511_13014

open Cslib.Algorithms.Lean.Palindrome
open Cslib.Algorithms.Lean.KMP

variable {α : Type*}

/-! ### Periods and Bridges to Upstream Libraries -/

/-- A period `p` of a string `w`: `w[i] = w[i + p]` for all `i + p < w.length`. -/
public abbrev IsPeriod (w : List α) (p : ℕ) : Prop :=
  Cslib.Algorithms.Lean.KMP.IsPeriod w p

/-- A positive string period `p` of `w`, satisfying `0 < p ≤ w.length` and `IsPeriod w p`. -/
@[expose] def IsStringPeriod (w : List α) (p : ℕ) : Prop :=
  0 < p ∧ p ≤ w.length ∧ IsPeriod w p

/-- `IsPeriod` coincides with Mathlib's `List.HasPeriod`. -/
theorem isPeriod_iff_hasPeriod {w : List α} {p : ℕ} :
    IsPeriod w p ↔ w.HasPeriod p := by
  rw [List.hasPeriod_iff_getElem?]
  constructor
  · intro h i hi
    have hip : i + p < w.length := by omega
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hip, h i hip]
  · intro h i hi
    have hq := h i (by omega)
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hi] at hq
    exact Option.some_inj.mp hq

/-- `IsPeriod` stated using `getElem?`. -/
theorem isPeriod_iff_getElem? {w : List α} {p : ℕ} :
    IsPeriod w p ↔ ∀ i, i + p < w.length → w[i]? = w[i + p]? := by
  rw [isPeriod_iff_hasPeriod, List.hasPeriod_iff_getElem?]
  exact ⟨fun h i hi => h i (by omega), fun h i hi => h i (by omega)⟩

/-- Any prefix of a `p`-periodic string inherits period `p`. -/
theorem IsPeriod.take {w : List α} {p : ℕ} (hper : IsPeriod w p) (m : ℕ) :
    IsPeriod (w.take m) p := by
  intro i hi
  simp only [List.length_take] at hi
  simp only [List.getElem_take]
  exact hper i (by omega)

/-- Any contiguous factor `w.extract a b` of a `p`-periodic string inherits period `p`. -/
theorem IsPeriod.extract {w : List α} {p : ℕ} (hper : IsPeriod w p) (a b : ℕ) :
    IsPeriod (w.extract a b) p := by
  intro i hi
  simp only [List.extract_eq_take_drop, List.length_take, List.length_drop] at hi
  simp only [List.extract_eq_take_drop, List.getElem_take, List.getElem_drop]
  have h1 := hper (a + i) (by omega)
  simpa only [Nat.add_assoc] using h1

/-- Reversing a `p`-periodic string preserves period `p`. -/
theorem IsPeriod.reverse {w : List α} {p : ℕ} (hper : IsPeriod w p) :
    IsPeriod w.reverse p := by
  intro i hi
  rw [List.length_reverse] at hi
  rw [List.getElem_reverse, List.getElem_reverse]
  have h1 := hper (w.length - 1 - (i + p)) (by omega)
  have hidx : w.length - 1 - (i + p) + p = w.length - 1 - i := by omega
  simpa only [hidx] using h1.symm

/-! ### Fact 2.1 (`fct:per-pal`): Palindromic Prefixes and Periods -/

private theorem reverse_take_eq_drop_of_palindrome {V : List α} (hV : V.Palindrome) {k : ℕ}
    (_hk : k ≤ V.length) :
    (V.take k).reverse = V.drop (V.length - k) := by
  have hrev : V.reverse = V := List.Palindrome.iff_reverse_eq.mp hV
  calc
    (V.take k).reverse = V.reverse.drop (V.length - k) := by
      rw [List.reverse_take]
    _ = V.drop (V.length - k) := by rw [hrev]

/-- **Fact 2.1 (`fct:per-pal`, first part)**: Let `U` be a proper prefix of a palindrome `V`.
Then `|V| - |U|` is a period of `V` if and only if `U` is a palindrome. -/
theorem fact_per_pal {U V : List α} (hV : V.Palindrome) (hpref : U <+: V)
    (hlt : U.length < V.length) :
    IsPeriod V (V.length - U.length) ↔ U.Palindrome := by
  have hU : V.take U.length = U := (List.prefix_iff_eq_take.mp hpref).symm
  have h1 := (isProperBorderLen_iff_isPeriod (w := V) (k := U.length)).symm
  have h2 := isProperBorderLen_iff_take_eq_drop (w := V) (k := U.length)
  rw [show IsPeriod V (V.length - U.length) ↔ U.length < V.length ∧
        IsPeriod V (V.length - U.length) from ⟨fun h => ⟨hlt, h⟩, And.right⟩,
    h1, h2, and_iff_right hlt, ← reverse_take_eq_drop_of_palindrome hV hlt.le,
    hU, List.Palindrome.iff_reverse_eq, eq_comm]

/-- Variant of Fact 2.1 using `IsStringPeriod`. -/
theorem fact_per_pal_stringPeriod {U V : List α} (hV : V.Palindrome) (hpref : U <+: V)
    (hlt : U.length < V.length) :
    IsStringPeriod V (V.length - U.length) ↔ U.Palindrome := by
  rw [IsStringPeriod, fact_per_pal hV hpref hlt]
  exact ⟨fun h => h.2.2, fun h => ⟨by omega, Nat.sub_le _ _, h⟩⟩

/-- **Fact 2.1 (`fct:per-pal`, second part)**: Let `U` be a proper prefix of a palindrome `V`.
Then `|V| - |U|` is the smallest period of `V` (`minPeriod V`) if and only if `U` is the longest
proper palindromic prefix of `V`. -/
theorem fact_per_pal_minPeriod [DecidableEq α] {U V : List α} (hV : V.Palindrome)
    (hpref : U <+: V) (hlt : U.length < V.length) :
    V.length - U.length = minPeriod V ↔
      U.Palindrome ∧
        ∀ W : List α, W <+: V → W.length < V.length → W.Palindrome → W.length ≤ U.length := by
  have hVpos : 0 < V.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
  have hmb_lt : maxBorderLen V < V.length := maxBorderLen_lt_length hVpos
  have hsum : minPeriod V + maxBorderLen V = V.length := minPeriod_add_maxBorderLen V
  constructor
  · intro heq
    have hUmb : U.length = maxBorderLen V := by omega
    have hUper : IsPeriod V (V.length - U.length) := by
      rw [heq]; exact isPeriod_minPeriod hVpos
    refine ⟨(fact_per_pal hV hpref hlt).mp hUper, fun W hWpref hWlt hWpal => ?_⟩
    have hWper := (fact_per_pal hV hWpref hWlt).mpr hWpal
    have hWbor : IsProperBorderLen V W.length :=
      isProperBorderLen_iff_isPeriod.mpr ⟨hWlt, hWper⟩
    have hle := le_maxBorderLen_of_isProperBorderLen hWbor
    omega
  · rintro ⟨hUpal, hmax⟩
    have hUper := (fact_per_pal hV hpref hlt).mpr hUpal
    have hUbor : IsProperBorderLen V U.length :=
      isProperBorderLen_iff_isPeriod.mpr ⟨hlt, hUper⟩
    have hle1 : U.length ≤ maxBorderLen V := le_maxBorderLen_of_isProperBorderLen hUbor
    have hmb_bor : IsProperBorderLen V (maxBorderLen V) := isProperBorderLen_maxBorderLen hVpos
    have hmb_per : IsPeriod V (V.length - maxBorderLen V) :=
      (isProperBorderLen_iff_isPeriod.mp hmb_bor).2
    have hmb_pal : (V.take (maxBorderLen V)).Palindrome := by
      have hlen : (V.take (maxBorderLen V)).length = maxBorderLen V :=
        List.length_take_of_le hmb_lt.le
      have hper' : IsPeriod V (V.length - (V.take (maxBorderLen V)).length) := by
        simpa only [hlen] using hmb_per
      exact (fact_per_pal hV (List.take_prefix _ _) (by omega)).mp hper'
    have hle2 : maxBorderLen V ≤ U.length := by
      have h := hmax (V.take (maxBorderLen V)) (List.take_prefix _ _)
        (by rw [List.length_take_of_le hmb_lt.le]; exact hmb_lt) hmb_pal
      simpa only [List.length_take_of_le hmb_lt.le] using h
    omega

/-! ### Doubled String and Suffix LCP Queries -/

/-- The doubled string `S' := S · S^R` of length `2 |S|`. -/
@[expose] def doubled (S : List α) : List α :=
  S ++ S.reverse

/-- Length of `doubled S` is `2 * S.length`. -/
@[simp] theorem length_doubled (S : List α) : (doubled S).length = 2 * S.length := by
  simp only [doubled, List.length_append, List.length_reverse]
  omega

/-- First half indexing of `doubled S`. -/
theorem getElem?_doubled_left {S : List α} {k : ℕ} (hk : k < S.length) :
    (doubled S)[k]? = S[k]? := by
  simp only [doubled, List.getElem?_append_left hk]

/-- Second half indexing of `doubled S`: position `2n - 1 - k` holds `S[k]`. -/
theorem getElem?_doubled_right {S : List α} {k : ℕ} (hk : k < S.length) :
    (doubled S)[2 * S.length - 1 - k]? = S[k]? := by
  have hge : S.length ≤ 2 * S.length - 1 - k := by omega
  have hsub : 2 * S.length - 1 - k - S.length = S.length - 1 - k := by omega
  rw [doubled, List.getElem?_append_right hge, hsub, List.getElem?_reverse (by omega)]
  exact congrArg (S[·]?) (by omega)

/-- Membership in `doubled S` coincides with membership in `S`. -/
theorem mem_doubled {S : List α} {a : α} : a ∈ doubled S ↔ a ∈ S := by
  simp [doubled]

/-- `lcpAt S i j` is `LCP_S(i, j)`, the length of the longest common prefix of suffixes
`S.drop i` and `S.drop j`. -/
@[expose] def lcpAt [DecidableEq α] (S : List α) (i j : ℕ) : ℕ :=
  List.lcpLen (S.drop i) (S.drop j)

/-- Prefix-equality characterization of `k ≤ lcpAt S i j`. -/
theorem le_lcpAt_iff_take_eq [DecidableEq α] {S : List α} {i j k : ℕ} :
    k ≤ lcpAt S i j ↔
      k ≤ S.length - i ∧ k ≤ S.length - j ∧ (S.drop i).take k = (S.drop j).take k := by
  rw [lcpAt, List.le_lcpLen_iff, List.length_drop, List.length_drop]

/-- Shifting law for `lcpAt`: advancing both suffixes by `k ≤ lcpAt S i j` subtracts `k`. -/
theorem lcpAt_eq_add_lcpAt_add [DecidableEq α] {S : List α} {i j k : ℕ}
    (hk : k ≤ lcpAt S i j) :
    lcpAt S i j = k + lcpAt S (i + k) (j + k) := by
  unfold lcpAt at hk ⊢
  have := List.lcpLen_eq_add_lcpLen_drop hk
  simpa only [List.drop_drop] using this

/-- Characterization of `k ≤ lcpAt S i j`. -/
theorem le_lcpAt_iff [DecidableEq α] {S : List α} {i j k : ℕ} :
    k ≤ lcpAt S i j ↔
      k ≤ S.length - i ∧ k ≤ S.length - j ∧ ∀ t < k, S[i + t]? = S[j + t]? := by
  rw [lcpAt, List.le_lcpLen_iff, List.length_drop, List.length_drop]
  constructor
  · rintro ⟨hi, hj, htake⟩
    refine ⟨hi, hj, fun t ht => ?_⟩
    have hq := congrArg (·[t]?) htake
    simp only [List.getElem?_take, ht, ↓reduceIte, List.getElem?_drop] at hq
    exact hq
  · rintro ⟨hi, hj, hget⟩
    refine ⟨hi, hj, List.ext_getElem? fun t => ?_⟩
    by_cases ht : t < k
    · simp only [List.getElem?_take, ht, ↓reduceIte, List.getElem?_drop, hget t ht]
    · simp only [List.getElem?_take, ht, ↓reduceIte]

/-- Upper bound `lcpAt S i j ≤ S.length - i`. -/
theorem lcpAt_le_sub_left [DecidableEq α] (S : List α) (i j : ℕ) :
    lcpAt S i j ≤ S.length - i := by
  have := List.lcpLen_le_length_left (S.drop i) (S.drop j)
  rwa [List.length_drop] at this

/-- Upper bound `lcpAt S i j ≤ S.length - j`. -/
theorem lcpAt_le_sub_right [DecidableEq α] (S : List α) (i j : ℕ) :
    lcpAt S i j ≤ S.length - j := by
  have := List.lcpLen_le_length_right (S.drop i) (S.drop j)
  rwa [List.length_drop] at this

/-- Symmetry of `lcpAt`. -/
theorem lcpAt_comm [DecidableEq α] (S : List α) (i j : ℕ) :
    lcpAt S i j = lcpAt S j i :=
  List.lcpLen_comm _ _

/-- **Odd-center LCP reduction (Section 2)**: For integer center `c < |S|` (corresponding to
Cslib center `2 * c + 1`), the maximal odd-palindrome half-length `radius S (2 * c + 1) + 1`
equals `min (S.length - c) (lcpAt (doubled S) c (2 * S.length - c - 1))`. -/
theorem radius_odd_eq_min_lcpAt [DecidableEq α] {S : List α} {c : ℕ} (hc : c < S.length) :
    radius S (2 * c + 1) + 1 =
      min (S.length - c) (lcpAt (doubled S) c (2 * S.length - c - 1)) := by
  have key : ∀ r : ℕ, r ≤ radius S (2 * c + 1) ↔
      r + 1 ≤ min (S.length - c) (lcpAt (doubled S) c (2 * S.length - c - 1)) := by
    intro r
    rw [← isPalRadius_iff_le_radius (by omega), le_min_iff, le_lcpAt_iff, length_doubled]
    have hdiv1 : (2 * c + 1) / 2 = c := by omega
    have hdiv2 : (2 * c + 1 + 1) / 2 = c + 1 := by omega
    rw [IsPalRadius, hdiv1, hdiv2]
    constructor
    · rintro ⟨hr1, hr2, hpal⟩
      rw [List.palindrome_extract_iff hr2] at hpal
      refine ⟨by omega, by omega, by omega, fun t ht => ?_⟩
      rw [getElem?_doubled_left (by omega)]
      have hidx : 2 * S.length - c - 1 + t = 2 * S.length - 1 - (c - t) := by omega
      rw [hidx, getElem?_doubled_right (by omega)]
      have hsym := hpal (c - t) (by omega) (by omega)
      have hidx2 : c - r + (c + 1 + r) - 1 - (c - t) = c + t := by omega
      rw [hidx2] at hsym
      exact hsym.symm
    · rintro ⟨h1, _, h3, hget⟩
      refine ⟨by omega, by omega, ?_⟩
      rw [List.palindrome_extract_iff (by omega)]
      intro idx hi1 hi2
      have hsum : c - r + (c + 1 + r) - 1 - idx = 2 * c - idx := by omega
      rw [hsum]
      by_cases hle : idx ≤ c
      · have ht : c - idx < r + 1 := by omega
        have hq := hget (c - idx) ht
        rw [getElem?_doubled_left (by omega)] at hq
        have hidx1 : 2 * S.length - c - 1 + (c - idx) = 2 * S.length - 1 - idx := by omega
        rw [hidx1, getElem?_doubled_right (by omega)] at hq
        have hidx2 : c + (c - idx) = 2 * c - idx := by omega
        rw [hidx2] at hq
        exact hq.symm
      · have ht : idx - c < r + 1 := by omega
        have hq := hget (idx - c) ht
        rw [getElem?_doubled_left (by omega)] at hq
        have hidx1 : 2 * S.length - c - 1 + (idx - c) = 2 * S.length - 1 - (2 * c - idx) := by
          omega
        rw [hidx1, getElem?_doubled_right (by omega)] at hq
        have hidx2 : c + (idx - c) = idx := by omega
        rw [hidx2] at hq
        exact hq
  have hle1 := (key (radius S (2 * c + 1))).mp le_rfl
  have hge1 : 1 ≤ min (S.length - c) (lcpAt (doubled S) c (2 * S.length - c - 1)) := by omega
  have hle2 := (key (min (S.length - c) (lcpAt (doubled S) c (2 * S.length - c - 1)) - 1)).mpr
    (by omega)
  omega

/-- **Even-center LCP reduction (Section 2)**: For half-integer center `k - 1/2` (corresponding
to Cslib center `2 * k` with `k ≤ |S|`), the maximal even-palindrome radius `radius S (2 * k)`
equals `min (S.length - k) (lcpAt (doubled S) k (2 * S.length - k))`. -/
theorem radius_even_eq_min_lcpAt [DecidableEq α] {S : List α} {k : ℕ} (hk : k ≤ S.length) :
    radius S (2 * k) = min (S.length - k) (lcpAt (doubled S) k (2 * S.length - k)) := by
  have key : ∀ r : ℕ, r ≤ radius S (2 * k) ↔
      r ≤ min (S.length - k) (lcpAt (doubled S) k (2 * S.length - k)) := by
    intro r
    rw [← isPalRadius_iff_le_radius (by omega), le_min_iff, le_lcpAt_iff, length_doubled]
    have hdiv1 : (2 * k) / 2 = k := by omega
    have hdiv2 : (2 * k + 1) / 2 = k := by omega
    rw [IsPalRadius, hdiv1, hdiv2]
    constructor
    · rintro ⟨hr1, hr2, hpal⟩
      rw [List.palindrome_extract_iff hr2] at hpal
      refine ⟨by omega, by omega, by omega, fun t ht => ?_⟩
      rw [getElem?_doubled_left (by omega)]
      have hidx : 2 * S.length - k + t = 2 * S.length - 1 - (k - 1 - t) := by omega
      rw [hidx, getElem?_doubled_right (by omega)]
      have hsym := hpal (k - 1 - t) (by omega) (by omega)
      have hidx2 : k - r + (k + r) - 1 - (k - 1 - t) = k + t := by omega
      rw [hidx2] at hsym
      exact hsym.symm
    · rintro ⟨h1, _, h3, hget⟩
      refine ⟨by omega, by omega, ?_⟩
      rw [List.palindrome_extract_iff (by omega)]
      intro idx hi1 hi2
      have hsum : k - r + (k + r) - 1 - idx = 2 * k - 1 - idx := by omega
      rw [hsum]
      by_cases hlt : idx < k
      · have ht : k - 1 - idx < r := by omega
        have hq := hget (k - 1 - idx) ht
        rw [getElem?_doubled_left (by omega)] at hq
        have hidx1 : 2 * S.length - k + (k - 1 - idx) = 2 * S.length - 1 - idx := by omega
        rw [hidx1, getElem?_doubled_right (by omega)] at hq
        have hidx2 : k + (k - 1 - idx) = 2 * k - 1 - idx := by omega
        rw [hidx2] at hq
        exact hq.symm
      · have ht : idx - k < r := by omega
        have hq := hget (idx - k) ht
        rw [getElem?_doubled_left (by omega)] at hq
        have hidx1 : 2 * S.length - k + (idx - k) = 2 * S.length - 1 - (2 * k - 1 - idx) := by
          omega
        rw [hidx1, getElem?_doubled_right (by omega)] at hq
        have hidx2 : k + (idx - k) = idx := by omega
        rw [hidx2] at hq
        exact hq
  exact Nat.le_antisymm ((key _).mp le_rfl) ((key _).mpr le_rfl)

/-- **Left periodic extension characterization** (used in Lemma 3.2):
`a = lcpAt (doubled S) (2 * |S| - i - p) (2 * |S| - i)` is the exact maximal distance `≤ i`
that period `p` extends left of `i`. -/
theorem le_lcpAt_doubled_left_period [DecidableEq α] {S : List α} {i p k : ℕ}
    (hp : 0 < p) (hip : i + p ≤ S.length) :
    k ≤ lcpAt (doubled S) (2 * S.length - i - p) (2 * S.length - i) ↔
      k ≤ i ∧ ∀ j, i - k ≤ j → j < i → S[j]? = S[j + p]? := by
  rw [le_lcpAt_iff, length_doubled]
  constructor
  · rintro ⟨_, h2, hget⟩
    refine ⟨by omega, fun j hj1 hj2 => ?_⟩
    have ht : i - 1 - j < k := by omega
    have hq := hget (i - 1 - j) ht
    have hidx1 : 2 * S.length - i - p + (i - 1 - j) = 2 * S.length - 1 - (j + p) := by omega
    have hidx2 : 2 * S.length - i + (i - 1 - j) = 2 * S.length - 1 - j := by omega
    rw [hidx1, hidx2, getElem?_doubled_right (by omega), getElem?_doubled_right (by omega)] at hq
    exact hq.symm
  · rintro ⟨hki, hper⟩
    refine ⟨by omega, by omega, fun t ht => ?_⟩
    have hidx1 : 2 * S.length - i - p + t = 2 * S.length - 1 - (i - 1 - t + p) := by omega
    have hidx2 : 2 * S.length - i + t = 2 * S.length - 1 - (i - 1 - t) := by omega
    rw [hidx1, hidx2, getElem?_doubled_right (by omega), getElem?_doubled_right (by omega)]
    exact (hper (i - 1 - t) (by omega) (by omega)).symm

/-- **Right periodic extension characterization** (used in Lemma 3.2):
`min (|S| - i - p) (lcpAt (doubled S) i (i + p))` is the exact maximal `k` such that
`S[i + t] = S[i + p + t]` for all `t < k` within `S`. -/
theorem le_min_lcpAt_doubled_right_period [DecidableEq α] {S : List α} {i p k : ℕ}
    (hip : i + p ≤ S.length) :
    k ≤ min (S.length - i - p) (lcpAt (doubled S) i (i + p)) ↔
      i + p + k ≤ S.length ∧ ∀ t < k, S[i + t]? = S[i + p + t]? := by
  rw [le_min_iff, le_lcpAt_iff, length_doubled]
  constructor
  · rintro ⟨h1, _, _, hget⟩
    refine ⟨by omega, fun t ht => ?_⟩
    have hq := hget t ht
    rw [getElem?_doubled_left (by omega), getElem?_doubled_left (by omega)] at hq
    exact hq
  · rintro ⟨h1, hget⟩
    refine ⟨by omega, by omega, by omega, fun t ht => ?_⟩
    rw [getElem?_doubled_left (by omega), getElem?_doubled_left (by omega)]
    exact hget t ht

/-! ### Sets `𝒫_F`, `ℳ_F`, and Lemma 3.1 (`lem:structural`) -/

/-- A Cslib center `c` lies in the second block `B₂ = [i + ℓ', i + 2ℓ')` of the superblock
`F = S[i .. i + 4ℓ' - 1]`. For a nonempty fragment `S.extract a b`, its paper center `(a+b-1)/2`
lies in `[i + ℓ', i + 2ℓ')` iff its Cslib center `c = a + b` satisfies
`2*i + 2*ℓ' + 1 ≤ c ≤ 2*i + 4*ℓ'`. -/
@[expose] def centerInB2 (i ℓ' c : ℕ) : Prop :=
  2 * i + 2 * ℓ' + 1 ≤ c ∧ c ≤ 2 * i + 4 * ℓ'

/-- Interval characterization of `centerInB2`. -/
theorem centerInB2_iff {i ℓ' c : ℕ} :
    centerInB2 i ℓ' c ↔ 2 * i + 2 * ℓ' + 1 ≤ c ∧ c ≤ 2 * i + 4 * ℓ' :=
  Iff.rfl

/-- The set `𝒫_F` of palindromes in `S` that are prefixes of `F = S[i .. i + 4ℓ' - 1]` with
centers in `B₂ = [i + ℓ', i + 2ℓ')`, represented by their lengths `m ∈ [2ℓ' + 1, 4ℓ']`.
Each `m ∈ prefixPalLengths S i ℓ'` corresponds bijectively to the palindromic prefix
`S.extract i (i + m)` of `F`, with Cslib center `2 * i + m`. -/
def prefixPalLengths [DecidableEq α] (S : List α) (i ℓ' : ℕ) : Finset ℕ :=
  (Finset.Icc (2 * ℓ' + 1) (4 * ℓ')).filter fun m => (S.extract i (i + m)).Palindrome

/-- Membership characterization for `prefixPalLengths`. -/
theorem mem_prefixPalLengths [DecidableEq α] {S : List α} {i ℓ' m : ℕ} :
    m ∈ prefixPalLengths S i ℓ' ↔
      2 * ℓ' + 1 ≤ m ∧ m ≤ 4 * ℓ' ∧ (S.extract i (i + m)).Palindrome := by
  simp only [prefixPalLengths, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- The set `ℳ_F` of maximal palindromes in `S` with centers in `B₂ = [i + ℓ', i + 2ℓ')` that
either exceed `F` or are prefixes of `F`, represented by their Cslib centers `c`. -/
def maxPalCenters [DecidableEq α] (S : List α) (i ℓ' : ℕ) : Finset ℕ :=
  (Finset.Icc (2 * i + 2 * ℓ' + 1) (2 * i + 4 * ℓ')).filter fun c =>
    let l := c / 2 - radius S c
    let r := (c + 1) / 2 + radius S c
    l < i ∨ i + 4 * ℓ' < r ∨ (l = i ∧ r ≤ i + 4 * ℓ')

/-- Membership characterization for `maxPalCenters`. -/
theorem mem_maxPalCenters [DecidableEq α] {S : List α} {i ℓ' c : ℕ} :
    c ∈ maxPalCenters S i ℓ' ↔
      centerInB2 i ℓ' c ∧
        (c / 2 - radius S c < i ∨
          i + 4 * ℓ' < (c + 1) / 2 + radius S c ∨
          (c / 2 - radius S c = i ∧ (c + 1) / 2 + radius S c ≤ i + 4 * ℓ')) := by
  simp only [maxPalCenters, centerInB2, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- Key geometric property of `B₂`: any palindrome centered in `B₂` that reaches past the right
end of `F` also starts strictly before the left end of `F`. Therefore `c ∈ maxPalCenters S i ℓ'`
is equivalent to `centerInB2 i ℓ' c ∧ c / 2 - radius S c ≤ i`, which holds iff `c = 2 * i + m`
for a unique `m ∈ prefixPalLengths S i ℓ'`. -/
theorem mem_maxPalCenters_iff_exists_prefixPal [DecidableEq α] {S : List α} {i ℓ' c : ℕ}
    (hbound : i + 4 * ℓ' ≤ S.length) :
    c ∈ maxPalCenters S i ℓ' ↔ ∃ m ∈ prefixPalLengths S i ℓ', c = 2 * i + m := by
  have hle_iff : c ∈ maxPalCenters S i ℓ' ↔ centerInB2 i ℓ' c ∧ c / 2 - radius S c ≤ i := by
    rw [mem_maxPalCenters]
    refine and_congr_right fun hc => ?_
    have hc1 := hc.1
    have hc2 := hc.2
    have hrh := radius_le_half S c
    constructor
    · rintro (h | h | ⟨h, _⟩) <;> omega
    · intro hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr (Or.inr ⟨heq, by omega⟩)
  rw [hle_iff]
  constructor
  · rintro ⟨⟨hc1, hc2⟩, hle⟩
    refine ⟨c - 2 * i, ?_, by omega⟩
    rw [mem_prefixPalLengths]
    refine ⟨by omega, by omega, ?_⟩
    rw [palindrome_extract_iff_le_radius (by omega) (by omega)]
    have hidx : i + (i + (c - 2 * i)) = c := by omega
    rw [hidx]
    have hrh := radius_le_half S c
    omega
  · rintro ⟨m, hm, rfl⟩
    rw [mem_prefixPalLengths] at hm
    obtain ⟨hm1, hm2, hpal⟩ := hm
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [palindrome_extract_iff_le_radius (by omega) (by omega)] at hpal
    have hidx : i + (i + m) = 2 * i + m := by omega
    rw [hidx] at hpal
    omega

/-- `maxPalCenters S i ℓ'` is the image of `prefixPalLengths S i ℓ'` under `m ↦ 2 * i + m`. -/
theorem maxPalCenters_eq_image [DecidableEq α] {S : List α} {i ℓ' : ℕ}
    (hbound : i + 4 * ℓ' ≤ S.length) :
    maxPalCenters S i ℓ' = (prefixPalLengths S i ℓ').image (2 * i + ·) := by
  ext c
  rw [mem_maxPalCenters_iff_exists_prefixPal hbound, Finset.mem_image]
  exact ⟨fun ⟨m, hm, hc⟩ => ⟨m, hm, hc.symm⟩, fun ⟨m, hm, hc⟩ => ⟨m, hm, hc.symm⟩⟩

/-- Exact cardinality equality `|ℳ_F| = |𝒫_F|`. -/
theorem card_maxPalCenters_eq [DecidableEq α] {S : List α} {i ℓ' : ℕ}
    (hbound : i + 4 * ℓ' ≤ S.length) :
    (maxPalCenters S i ℓ').card = (prefixPalLengths S i ℓ').card := by
  rw [maxPalCenters_eq_image hbound, Finset.card_image_of_injective _ (add_right_injective _)]

/-- Extraction prefix identity: if `m₂ ≤ m₁`, then `S.extract i (i + m₂)` is a prefix of
`S.extract i (i + m₁)`. -/
theorem extract_prefix_of_le {S : List α} {i m₁ m₂ : ℕ} (hle : m₂ ≤ m₁) :
    S.extract i (i + m₂) <+: S.extract i (i + m₁) := by
  have heq : S.extract i (i + m₂) = (S.extract i (i + m₁)).take m₂ := by
    simp only [List.extract_eq_take_drop, Nat.add_sub_cancel_left, List.take_take,
      Nat.min_eq_left hle]
  rw [heq]
  exact List.take_prefix _ _

/-- Length of `S.extract i (i + m)` when `i + m ≤ S.length`. -/
theorem length_extract_add {S : List α} {i m : ℕ} (h : i + m ≤ S.length) :
    (S.extract i (i + m)).length = m := by
  simp only [List.extract_eq_take_drop, Nat.add_sub_cancel_left, List.length_take,
    List.length_drop]
  omega

/-- **Lemma 3.1 (`lem:structural`)**: Let `F = S[i .. i + 4ℓ' - 1] = B₁ B₂ B₃ B₄` be a fragment
of `S` of length `4ℓ'` with `ℓ' > 0`. Then:
1. If `|𝒫_F| = 0`, then `|ℳ_F| = 0`.
2. If `|𝒫_F| = 1`, then `|ℳ_F| = 1`.
3. If `|𝒫_F| ≥ 2`, letting `m₁` be the length of the longest palindrome `P₁ ∈ 𝒫_F` and
   `p := minPeriod P₁` be its smallest period, every `P ∈ 𝒫_F` has period `p` (with `0 < p < |P|`),
   and `p = m₁ - m₂` where `m₂` is the length of the second-longest palindrome in `𝒫_F`. -/
theorem lemma_structural [DecidableEq α] {S : List α} {i ℓ' : ℕ}
    (hbound : i + 4 * ℓ' ≤ S.length) :
    ((prefixPalLengths S i ℓ').card = 0 → (maxPalCenters S i ℓ').card = 0) ∧
    ((prefixPalLengths S i ℓ').card = 1 → (maxPalCenters S i ℓ').card = 1) ∧
    (∀ hge : 2 ≤ (prefixPalLengths S i ℓ').card,
      let Pset := prefixPalLengths S i ℓ'
      have hne : Pset.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by omega) hge)
      let m₁ := Pset.max' hne
      let P₁ := S.extract i (i + m₁)
      let p := minPeriod P₁
      (∀ m ∈ Pset, IsPeriod (S.extract i (i + m)) p ∧ 0 < p ∧ p < m) ∧
      (∃ m₂ ∈ Pset.erase m₁,
        (∀ m ∈ Pset.erase m₁, m ≤ m₂) ∧ p = m₁ - m₂)) := by
  refine ⟨fun h0 => by rw [card_maxPalCenters_eq hbound, h0],
    fun h1 => by rw [card_maxPalCenters_eq hbound, h1], fun hge => ?_⟩
  set Pset := prefixPalLengths S i ℓ' with hPset_def
  have hne : Pset.Nonempty := Finset.card_pos.mp (by omega)
  set m₁ := Pset.max' hne with hm₁_def
  set P₁ := S.extract i (i + m₁) with hP₁_def
  set p := minPeriod P₁ with hp_def
  have hm₁_mem : m₁ ∈ Pset := Finset.max'_mem Pset hne
  obtain ⟨hm₁_lo, hm₁_hi, hP₁_pal⟩ := mem_prefixPalLengths.mp hm₁_mem
  have hP₁_len : P₁.length = m₁ := length_extract_add (by omega)
  have hP₁_pos : 0 < P₁.length := by omega
  have hp_pos : 0 < p := minPeriod_pos hP₁_pos
  have hp_per : IsPeriod P₁ p := isPeriod_minPeriod hP₁_pos
  -- Since `|Pset| ≥ 2`, `Pset.erase m₁` is nonempty and has a maximum `m₂ < m₁`.
  have herase_ne : (Pset.erase m₁).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hm₁_mem]
    omega
  set m₂ := (Pset.erase m₁).max' herase_ne with hm₂_def
  have hm₂_erase : m₂ ∈ Pset.erase m₁ := Finset.max'_mem _ herase_ne
  have hm₂_mem : m₂ ∈ Pset := Finset.mem_of_mem_erase hm₂_erase
  have hm₂_ne : m₂ ≠ m₁ := (Finset.mem_erase.mp hm₂_erase).1
  have hm₂_le : m₂ ≤ m₁ := Finset.le_max' Pset m₂ hm₂_mem
  have hm₂_lt : m₂ < m₁ := lt_of_le_of_ne hm₂_le hm₂_ne
  obtain ⟨hm₂_lo, hm₂_hi, hP₂_pal⟩ := mem_prefixPalLengths.mp hm₂_mem
  have hP₂_pref : S.extract i (i + m₂) <+: P₁ := extract_prefix_of_le hm₂_le
  have hP₂_len : (S.extract i (i + m₂)).length = m₂ := length_extract_add (by omega)
  -- Show `m₁ - m₂ = p` using Fact 2.1 (`fact_per_pal_minPeriod`).
  have hp_eq : p = m₁ - m₂ := by
    symm
    have hlen_sub : P₁.length - (S.extract i (i + m₂)).length = m₁ - m₂ := by
      rw [hP₁_len, hP₂_len]
    rw [← hlen_sub]
    have hlen_lt : (S.extract i (i + m₂)).length < P₁.length := by
      rw [hP₁_len, hP₂_len]; exact hm₂_lt
    refine (fact_per_pal_minPeriod hP₁_pal hP₂_pref hlen_lt).mpr ⟨hP₂_pal, ?_⟩
    intro W hWpref hWlt hWpal
    by_cases hWlo : 2 * ℓ' + 1 ≤ W.length
    · have hWlen_lt : W.length < m₁ := by rw [hP₁_len] at hWlt; exact hWlt
      have hWeq : W = S.extract i (i + W.length) := by
        have h1 := List.prefix_iff_eq_take.mp hWpref
        conv_lhs => rw [h1]
        simp only [List.extract_eq_take_drop, Nat.add_sub_cancel_left, List.take_take,
          Nat.min_eq_left hWlen_lt.le]
      have hWmem : W.length ∈ Pset := by
        rw [hPset_def, mem_prefixPalLengths]
        exact ⟨hWlo, by omega, hWeq ▸ hWpal⟩
      have hWerase : W.length ∈ Pset.erase m₁ := Finset.mem_erase.mpr ⟨by omega, hWmem⟩
      have hle := Finset.le_max' (Pset.erase m₁) W.length hWerase
      omega
    · omega
  refine ⟨fun m hm => ?_, ⟨m₂, hm₂_erase, fun m hm => Finset.le_max' _ m hm, hp_eq⟩⟩
  obtain ⟨hm_lo, hm_hi, _⟩ := mem_prefixPalLengths.mp hm
  have hm_le : m ≤ m₁ := Finset.le_max' Pset m hm
  have htake_eq : S.extract i (i + m) = P₁.take m := by
    rw [hP₁_def]
    simp only [List.extract_eq_take_drop, Nat.add_sub_cancel_left, List.take_take,
      Nat.min_eq_left hm_le]
  have hper_m : IsPeriod (S.extract i (i + m)) p := by
    rw [htake_eq]
    exact hp_per.take m
  have hp_lt_m : p < m := by rw [hp_eq]; omega
  exact ⟨hper_m, hp_pos, hp_lt_m⟩

/-! ### Fact 3.3 (`fct:ext`) and Fact 3.4 (`fct:max`) -/

private theorem getElem_cons_of_pos {a : α} {l : List α} {k : ℕ}
    (hpos : 0 < k) (hk : k < (a :: l).length) :
    (a :: l)[k] = l[k - 1]'(by simp only [List.length_cons] at hk; omega) := by
  cases k with
  | zero => omega
  | succ m => rfl

/-- **Fact 3.3 (`fct:ext`)**: If a string `P` with period `p` (`0 < p ≤ |P| + 1`, in particular
any string period `IsStringPeriod P p`) is a palindrome, and `c :: (P ++ [c'])` also has period
`p`, then `c :: (P ++ [c'])` is a palindrome. -/
theorem fact_ext {P : List α} {p : ℕ} {c c' : α} (hp0 : 0 < p) (hple : p ≤ P.length + 1)
    (hPpal : P.Palindrome) (hSper : IsPeriod (c :: (P ++ [c'])) p) :
    (c :: (P ++ [c'])).Palindrome := by
  have hcc' : c = c' := by
    by_cases hlt : p ≤ P.length
    · have h1 := hSper 0 (by simp; omega)
      have h2 := hSper (P.length + 1 - p) (by simp; omega)
      simp only [Nat.zero_add, List.getElem_cons_zero] at h1
      have hidx1 : (c :: (P ++ [c']))[p]'(by simp; omega) = P[p - 1]'(by omega) := by
        cases p with
        | zero => omega
        | succ k =>
          simp only [List.getElem_cons_succ, Nat.add_sub_cancel]
          rw [List.getElem_append_left (by omega)]
      have hidx2 : (c :: (P ++ [c']))[P.length + 1 - p]'(by simp; omega) =
          P[P.length - p]'(by omega) := by
        have hpos : 0 < P.length + 1 - p := by omega
        rw [getElem_cons_of_pos hpos, List.getElem_append_left (by omega)]
        congr 1; omega
      have hidx3 : (c :: (P ++ [c']))[P.length + 1 - p + p]'(by simp; omega) = c' := by
        have hpos : 0 < P.length + 1 - p + p := by omega
        rw [getElem_cons_of_pos hpos]
        have hge : P.length ≤ P.length + 1 - p + p - 1 := by omega
        rw [List.getElem_append_right hge]
        have h0 : P.length + 1 - p + p - 1 - P.length = 0 := by omega
        simp only [h0, List.getElem_singleton]
      rw [hidx1] at h1
      rw [hidx2, hidx3] at h2
      have hpal_eq := (List.Palindrome.iff_getElem?.mp hPpal) (p - 1) (by omega)
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hpal_eq
      have hpal_val : P[p - 1]'(by omega) = P[P.length - p]'(by omega) := by
        have := Option.some_inj.mp hpal_eq
        simpa only [show P.length - 1 - (p - 1) = P.length - p by omega] using this
      exact h1.trans (hpal_val.trans h2)
    · have hpeq : p = P.length + 1 := by omega
      have h1 := hSper 0 (by simp; omega)
      simp only [Nat.zero_add, List.getElem_cons_zero] at h1
      have hidx : (c :: (P ++ [c']))[p]'(by simp; omega) = c' := by
        rw [getElem_cons_of_pos hp0, List.getElem_append_right (by omega)]
        have h0 : p - 1 - P.length = 0 := by omega
        simp only [h0, List.getElem_singleton]
      exact h1.trans hidx
  rw [hcc']
  exact List.Palindrome.cons_concat c' hPpal

/-- Variant of Fact 3.3 stated directly with `IsStringPeriod P p`. -/
theorem fact_ext_of_isStringPeriod {P : List α} {p : ℕ} {c c' : α}
    (hPper : IsStringPeriod P p) (hPpal : P.Palindrome) (hSper : IsPeriod (c :: (P ++ [c'])) p) :
    (c :: (P ++ [c'])).Palindrome :=
  fact_ext hPper.1 (by have := hPper.2.1; omega) hPpal hSper

/-- **Fact 3.4 (`fct:max`)**: If a string `P` with period `p` (`0 < p`) is a palindrome,
`c :: P` has period `p`, and `P ++ [c']` does not have period `p`, then `c :: (P ++ [c'])`
is not a palindrome. -/
theorem fact_max {P : List α} {p : ℕ} {c c' : α} (hp0 : 0 < p) (hPper : IsPeriod P p)
    (hPpal : P.Palindrome) (hcP : IsPeriod (c :: P) p) (hPc' : ¬ IsPeriod (P ++ [c']) p) :
    ¬ (c :: (P ++ [c'])).Palindrome := by
  have hple : p ≤ P.length := by
    by_contra hgt
    apply hPc'
    intro i hi
    simp only [List.length_append, List.length_cons, List.length_nil] at hi
    omega
  have hc_eq : c = P[p - 1]'(by omega) := by
    have h1 := hcP 0 (by simp only [List.length_cons]; omega)
    simp only [Nat.zero_add, List.getElem_cons_zero] at h1
    rw [getElem_cons_of_pos hp0] at h1
    exact h1
  have hc'_ne : P[P.length - p]'(by omega) ≠ c' := by
    intro heq
    apply hPc'
    intro i hi
    simp only [List.length_append, List.length_cons, List.length_nil] at hi
    by_cases hlt : i + p < P.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
      exact hPper i hlt
    · have hi_eq : i = P.length - p := by omega
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have h0 : i + p - P.length = 0 := by omega
      simp only [h0, List.getElem_singleton]
      simpa only [hi_eq] using heq
  have hpal_eq := (List.Palindrome.iff_getElem?.mp hPpal) (p - 1) (by omega)
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hpal_eq
  have hpal_val : P[p - 1]'(by omega) = P[P.length - p]'(by omega) := by
    have := Option.some_inj.mp hpal_eq
    simpa only [show P.length - 1 - (p - 1) = P.length - p by omega] using this
  have hne : c ≠ c' := by
    rw [hc_eq, hpal_val]
    exact hc'_ne
  intro hpal
  have h0 := (List.Palindrome.iff_getElem?.mp hpal) 0 (by simp)
  simp only [List.length_cons, List.length_append, List.length_nil, Nat.zero_add, Nat.sub_zero,
    List.getElem?_cons_zero] at h0
  have hlast : (c :: (P ++ [c']))[P.length + 1 + 1 - 1]? = some c' := by
    have hpos : P.length + 1 + 1 - 1 = P.length + 1 := by omega
    rw [hpos, List.getElem?_cons_succ, List.getElem?_append_right le_rfl, Nat.sub_self,
      List.getElem?_cons_zero]
  rw [hlast] at h0
  exact hne (Option.some_inj.mp h0)

/-- Symmetric counterpart of Fact 3.4: if `P` is a `p`-periodic palindrome, `P ++ [c']` has
period `p`, and `c :: P` does not have period `p`, then `c :: (P ++ [c'])` is not a palindrome. -/
theorem fact_max_symm {P : List α} {p : ℕ} {c c' : α} (hp0 : 0 < p) (hPper : IsPeriod P p)
    (hPpal : P.Palindrome) (hPc' : IsPeriod (P ++ [c']) p) (hcP : ¬ IsPeriod (c :: P) p) :
    ¬ (c :: (P ++ [c'])).Palindrome := by
  have hrevP : P.reverse = P := List.Palindrome.iff_reverse_eq.mp hPpal
  have h1 : IsPeriod (c' :: P) p := by
    have hr := hPc'.reverse
    simpa only [List.reverse_append, List.reverse_singleton, List.singleton_append, hrevP] using hr
  have h2 : ¬ IsPeriod (P ++ [c]) p := by
    intro h
    apply hcP
    have hr := h.reverse
    simpa only [List.reverse_append, List.reverse_singleton, List.singleton_append, hrevP] using hr
  have hnot := fact_max hp0 hPper hPpal h1 h2
  intro hpal
  apply hnot
  have heq : (c :: (P ++ [c'])).reverse = c :: (P ++ [c']) :=
    List.Palindrome.iff_reverse_eq.mp hpal
  have heq' : c' :: (P ++ [c]) = c :: (P ++ [c']) := by
    simpa [hrevP] using heq
  rw [heq']
  exact hpal

end Papers.arxiv_2511_13014
