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

public import CslibFrontier.Algorithms.Lean.Palindrome.Manacher
public import Papers.arxiv_2511_13014.Palindromes
import Mathlib.Data.List.Range

/-!
# Three-LCP Reduction for Superblocks (Lemma 3.2)

Formalizes Lemma 3.2 (`lem:LCPs`) of Solon P. Pissis, *Maximal Palindromes in MPC: Simple and
Optimal* (`arXiv:2511.13014`): given read-only access to a `4ℓ'`-length superblock
`F = S[i .. i + 4ℓ' - 1] = B₁ B₂ B₃ B₄`, all maximal palindromes in `ℳ_F` (and, combined with
local Manacher on `F`, all maximal palindromes of `S` centered in `B₂ = [i + ℓ', i + 2ℓ')`) can
be computed in `O(|F|)` local time and space plus at most `3` LCP queries on `S' := S · S^R`,
structured into two query phases (`≤ 2` queries in Phase 1, `≤ 1` query in Phase 2).

We also include compiling witnesses documenting two proof-formula clarifications noted in
`Papers/arxiv_2511_13014/README.md`: clamping `LCP_{S'}` to `S` (no sentinel between `S` and
`S^R`) and the `+ p` shift in `b = p + min(n - i - p, LCP_{S'}(i, i + p))`.

## Main definitions

* `Papers.arxiv_2511_13014.manacherSteps`: exact comparison-step count of Manacher's algorithm.
* `Papers.arxiv_2511_13014.localPrefixPals`: palindromic prefixes `𝒫_F` read from `manacher F`.
* `Papers.arxiv_2511_13014.phase1LcpQueries`, `phase2LcpQueries`: the `≤ 2` and `≤ 1` LCP
  queries on `S'` determined solely from read-only access to `F` (and Phase 1 answers).
* `Papers.arxiv_2511_13014.blockRadiusFromAnswers`: computes the exact maximal palindrome
  radius in `S` for every center `c` in `B₂`.
* `Papers.arxiv_2511_13014.computeBlockMF`: full 2-phase algorithm computing `ℳ_F` (and all
  `B₂` radii) from `F` and an LCP oracle on `S'`.

## Main results

* `Papers.arxiv_2511_13014.manacherSteps_le`: amortized `O(|w|)` step bound (`≤ 3 * |w| + 1`).
* `Papers.arxiv_2511_13014.lemma_LCPs_query_count`: at most `3` LCP queries on `S'`.
* `Papers.arxiv_2511_13014.lemma_LCPs_correct`: exactness for all centers in `B₂` (and `ℳ_F`).
* `Papers.arxiv_2511_13014.lemma_LCPs_time_space`: explicit `O(|F|)` local time and space.
-/

public section

namespace Papers.arxiv_2511_13014

open Cslib.Algorithms.Lean.Palindrome
open Cslib.Algorithms.Lean.KMP

variable {α : Type*} [DecidableEq α]

/-! ### Amortized Linear Time Bound for Manacher's Algorithm -/

/-- Exact comparison/step counter matching `Cslib.Algorithms.Lean.Palindrome.manacher`'s loop. -/
private def manacherStepsLoop (w : Array α) : ℕ → ℕ → ℕ → ℕ → Array ℕ → ℕ
  | 0, _, _, _, _ => 0
  | fuel + 1, c, C, R, rad =>
    let m := rad.getD (2 * C - c) 0
    let b := R - (c + 1) / 2
    if m < b then
      1 + manacherStepsLoop w fuel (c + 1) C R (rad.push m)
    else
      let e := extend w (c / 2 - b) ((c + 1) / 2 + b)
      (e + 1) + manacherStepsLoop w fuel (c + 1) c ((c + 1) / 2 + b + e) (rad.push (b + e))

/-- Total elementary steps performed by `manacher w`. -/
def manacherSteps (w : Array α) : ℕ :=
  1 + manacherStepsLoop w (2 * w.size) 1 0 0 #[0]

private theorem manacherStepsLoop_le (w : Array α) (fuel c C R : ℕ) (rad : Array ℕ)
    (hR : R ≤ w.size) (hc : c + fuel ≤ 2 * w.size + 1) :
    manacherStepsLoop w fuel c C R rad + R ≤ fuel + w.size := by
  induction fuel generalizing c C R rad with
  | zero =>
    simp only [manacherStepsLoop, Nat.zero_add]
    exact hR
  | succ fuel ih =>
    simp only [manacherStepsLoop]
    split_ifs with hlt
    · have := ih (c + 1) C R (rad.push (rad.getD (2 * C - c) 0)) hR (by omega)
      omega
    · set b := R - (c + 1) / 2
      set e := extend w (c / 2 - b) ((c + 1) / 2 + b)
      have hR' : (c + 1) / 2 + b + e ≤ w.size :=
        add_extend_le w (c / 2 - b) (by omega)
      have := ih (c + 1) c ((c + 1) / 2 + b + e) (rad.push (b + e)) hR' (by omega)
      omega

/-- **Amortized linear time of Manacher's algorithm**: `manacherSteps w ≤ 3 * w.size + 1`. -/
theorem manacherSteps_le (w : Array α) : manacherSteps w ≤ 3 * w.size + 1 := by
  have h := manacherStepsLoop_le w (2 * w.size) 1 0 0 #[0] (Nat.zero_le _) (by omega)
  unfold manacherSteps
  omega

/-! ### Reading `𝒫_F` from Local `manacher F` -/

/-- List of lengths `m ∈ [2ℓ' + 1, 4ℓ']` (in strictly increasing order) for which `F.take m`
is a palindrome, read directly from `manacher F`. -/
@[expose] def localPrefixPals (F : Array α) (ℓ' : ℕ) : List ℕ :=
  let rad := manacher F
  ((List.range (2 * ℓ')).map fun k => 2 * ℓ' + 1 + k).filter fun m => rad.getD m 0 == m / 2

/-- Membership in `localPrefixPals F ℓ'` matches `prefixPalLengths S i ℓ'` when
`F.toList = S.extract i (i + 4 * ℓ')`. -/
theorem mem_localPrefixPals_iff {S : List α} {F : Array α} {i ℓ' m : ℕ}
    (hF : F.toList = S.extract i (i + 4 * ℓ')) (hbound : i + 4 * ℓ' ≤ S.length) :
    m ∈ localPrefixPals F ℓ' ↔ m ∈ prefixPalLengths S i ℓ' := by
  have hFlen : F.toList.length = 4 * ℓ' := by
    rw [hF]; exact length_extract_add hbound
  simp only [localPrefixPals, List.mem_filter, List.mem_map, List.mem_range, beq_iff_eq,
    getD_manacher, mem_prefixPalLengths]
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, hrad⟩
    refine ⟨by omega, by omega, ?_⟩
    have htake : F.toList.take (2 * ℓ' + 1 + k) = S.extract i (i + (2 * ℓ' + 1 + k)) := by
      rw [hF]
      simp only [List.extract_eq_take_drop, Nat.add_sub_cancel_left, List.take_take]
      rw [Nat.min_eq_left (by omega)]
    rw [← htake]
    exact (palindrome_take_iff (by omega)).mpr hrad
  · rintro ⟨hm1, hm2, hpal⟩
    refine ⟨⟨m - (2 * ℓ' + 1), by omega, by omega⟩, ?_⟩
    have htake : F.toList.take m = S.extract i (i + m) := by
      rw [hF]
      simp only [List.extract_eq_take_drop, Nat.add_sub_cancel_left, List.take_take]
      rw [Nat.min_eq_left hm2]
    exact (palindrome_take_iff (by omega)).mp (htake ▸ hpal)

/-- `localPrefixPals F ℓ'` is strictly increasing (`List.Pairwise (· < ·)`). -/
theorem pairwise_lt_localPrefixPals (F : Array α) (ℓ' : ℕ) :
    (localPrefixPals F ℓ').Pairwise (· < ·) := by
  unfold localPrefixPals
  refine List.Pairwise.filter _ ?_
  rw [List.pairwise_map]
  exact List.pairwise_lt_range.imp fun h => by omega

/-- `localPrefixPals F ℓ'` has no duplicate elements. -/
theorem nodup_localPrefixPals (F : Array α) (ℓ' : ℕ) :
    (localPrefixPals F ℓ').Nodup :=
  (pairwise_lt_localPrefixPals F ℓ').imp fun h => Nat.ne_of_lt h

/-- Reversing `localPrefixPals F ℓ'` yields a strictly decreasing list. -/
theorem pairwise_gt_localPrefixPals_reverse (F : Array α) (ℓ' : ℕ) :
    (localPrefixPals F ℓ').reverse.Pairwise (· > ·) := by
  rw [List.pairwise_reverse]
  exact pairwise_lt_localPrefixPals F ℓ'

/-- Cardinality of `localPrefixPals F ℓ'` equals `(prefixPalLengths S i ℓ').card`. -/
theorem length_localPrefixPals_eq {S : List α} {F : Array α} {i ℓ' : ℕ}
    (hF : F.toList = S.extract i (i + 4 * ℓ')) (hbound : i + 4 * ℓ' ≤ S.length) :
    (localPrefixPals F ℓ').length = (prefixPalLengths S i ℓ').card := by
  have hto : (localPrefixPals F ℓ').toFinset = prefixPalLengths S i ℓ' := by
    ext m
    rw [List.mem_toFinset, mem_localPrefixPals_iff hF hbound]
  rw [← hto, List.toFinset_card_of_nodup (nodup_localPrefixPals F ℓ')]

/-! ### Two-Phase Three-LCP Query Schedule and Radius Reconstruction -/

/-- The LCP query pair on `S' = S · S^R` corresponding to Cslib center `c` in a length-`n`
string `S`: `(c/2, 2n - c/2 - 1)` for odd centers and `(c/2, 2n - c/2)` for even centers. -/
@[expose] def centerLcpQuery (n c : ℕ) : ℕ × ℕ :=
  if c % 2 = 1 then (c / 2, 2 * n - c / 2 - 1) else (c / 2, 2 * n - c / 2)

/-- Reconstruct the exact maximal palindromic radius at Cslib center `c` from the clamped
`LCP_{S'}` answer `ans` to `centerLcpQuery n c`. -/
@[expose] def radiusFromLcp (n c ans : ℕ) : ℕ :=
  if c % 2 = 1 then min (n - c / 2) ans - 1 else min (n - c / 2) ans

/-- Exactness of `radiusFromLcp` when given `lcpAt (doubled S)` on `centerLcpQuery S.length c`. -/
theorem radiusFromLcp_eq_radius {S : List α} {c : ℕ} (hc : c ≤ 2 * S.length) :
    let q := centerLcpQuery S.length c
    radiusFromLcp S.length c (lcpAt (doubled S) q.1 q.2) = radius S c := by
  dsimp only
  unfold centerLcpQuery radiusFromLcp
  by_cases hodd : c % 2 = 1
  · simp only [hodd, ↓reduceIte]
    have hc_eq : c = 2 * (c / 2) + 1 := by omega
    have hlt : c / 2 < S.length := by omega
    have h := radius_odd_eq_min_lcpAt (S := S) hlt
    rw [← hc_eq] at h
    omega
  · simp only [hodd, ↓reduceIte]
    have hc_eq : c = 2 * (c / 2) := by omega
    have hle : c / 2 ≤ S.length := by omega
    have h := radius_even_eq_min_lcpAt (S := S) hle
    rw [← hc_eq] at h
    exact h.symm

/-- Phase-1 LCP queries on `S' = S · S^R` determined solely from read-only access to `F`:
`0` queries if `|𝒫_F| = 0`, `1` query if `|𝒫_F| = 1`, and `2` periodic-extension queries
`(2n - i - p, 2n - i)` and `(i, i + p)` if `|𝒫_F| ≥ 2`. -/
@[expose] def phase1LcpQueries (F : Array α) (n i ℓ' : ℕ) : List (ℕ × ℕ) :=
  match (localPrefixPals F ℓ').reverse with
  | [] => []
  | [m] => [centerLcpQuery n (2 * i + m)]
  | m₁ :: m₂ :: _ =>
    let p := m₁ - m₂
    [(2 * n - i - p, 2 * n - i), (i, i + p)]

/-- Phase-2 LCP query on `S' = S · S^R` (at most `1` query, for the unique Case-A palindrome
`m* = b - a ∈ 𝒫_F` when `|𝒫_F| ≥ 2`). -/
@[expose] def phase2LcpQueries (F : Array α) (n i ℓ' : ℕ) (ans1 : List ℕ) : List (ℕ × ℕ) :=
  match (localPrefixPals F ℓ').reverse with
  | m₁ :: m₂ :: _ =>
    let p := m₁ - m₂
    let a := ans1.getD 0 0
    let b := p + min (n - i - p) (ans1.getD 1 0)
    if a ≤ b ∧ (b - a) ∈ localPrefixPals F ℓ' then
      [centerLcpQuery n (2 * i + (b - a))]
    else
      []
  | _ => []

/-- Phase 1 issues at most `2` LCP queries. -/
theorem length_phase1LcpQueries_le (F : Array α) (n i ℓ' : ℕ) :
    (phase1LcpQueries F n i ℓ').length ≤ 2 := by
  unfold phase1LcpQueries
  cases (localPrefixPals F ℓ').reverse with
  | nil => simp
  | cons m₁ tl =>
    cases tl with
    | nil => simp
    | cons m₂ tl' => simp

/-- Phase 2 issues at most `1` LCP query. -/
theorem length_phase2LcpQueries_le (F : Array α) (n i ℓ' : ℕ) (ans1 : List ℕ) :
    (phase2LcpQueries F n i ℓ' ans1).length ≤ 1 := by
  unfold phase2LcpQueries
  cases (localPrefixPals F ℓ').reverse with
  | nil => simp
  | cons m₁ tl =>
    cases tl with
    | nil => simp
    | cons m₂ tl' =>
      dsimp only
      split_ifs <;> simp

/-- **Lemma 3.2 query bound**: the total number of LCP queries on `S'` across both phases
is at most `3`. -/
theorem lemma_LCPs_query_count (F : Array α) (n i ℓ' : ℕ) (ans1 : List ℕ) :
    (phase1LcpQueries F n i ℓ').length + (phase2LcpQueries F n i ℓ' ans1).length ≤ 3 :=
  Nat.add_le_add (length_phase1LcpQueries_le F n i ℓ') (length_phase2LcpQueries_le F n i ℓ' ans1)

/-- All Phase-1 LCP query coordinates lie in `[0, 2 * n]`. -/
theorem phase1LcpQueries_valid {F : Array α} {n i ℓ' : ℕ}
    (hbound : i + 4 * ℓ' ≤ n) {q : ℕ × ℕ} (hq : q ∈ phase1LcpQueries F n i ℓ') :
    q.1 ≤ 2 * n ∧ q.2 ≤ 2 * n := by
  unfold phase1LcpQueries at hq
  cases hr : (localPrefixPals F ℓ').reverse with
  | nil => rw [hr] at hq; simp at hq
  | cons m₁ tl =>
    rw [hr] at hq
    have hm₁_mem : m₁ ∈ localPrefixPals F ℓ' := by
      rw [← List.mem_reverse, hr]; exact List.mem_cons_self
    have hm₁_le : m₁ ≤ 4 * ℓ' := by
      simp only [localPrefixPals, List.mem_filter, List.mem_map, List.mem_range] at hm₁_mem
      obtain ⟨⟨k, hk, hEq⟩, _⟩ := hm₁_mem
      omega
    cases tl with
    | nil =>
      simp only [List.mem_singleton] at hq
      subst hq
      unfold centerLcpQuery
      split_ifs <;> omega
    | cons m₂ tl' =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> omega

/-- All Phase-2 LCP query coordinates lie in `[0, 2 * n]`. -/
theorem phase2LcpQueries_valid {F : Array α} {n i ℓ' : ℕ} {ans1 : List ℕ}
    (hbound : i + 4 * ℓ' ≤ n) {q : ℕ × ℕ} (hq : q ∈ phase2LcpQueries F n i ℓ' ans1) :
    q.1 ≤ 2 * n ∧ q.2 ≤ 2 * n := by
  unfold phase2LcpQueries at hq
  cases hr : (localPrefixPals F ℓ').reverse with
  | nil => rw [hr] at hq; simp at hq
  | cons m₁ tl =>
    rw [hr] at hq
    cases tl with
    | nil => simp at hq
    | cons m₂ tl' =>
      dsimp only at hq
      split_ifs at hq with hcond
      · simp only [List.mem_singleton] at hq
        subst hq
        have hmem := hcond.2
        have hle : m₁ - m₂ + min (n - i - (m₁ - m₂)) (ans1.getD 1 0) - ans1.getD 0 0 ≤ 4 * ℓ' := by
          simp only [localPrefixPals, List.mem_filter, List.mem_map, List.mem_range] at hmem
          obtain ⟨⟨k, hk, hEq⟩, _⟩ := hmem
          omega
        unfold centerLcpQuery
        split_ifs <;> omega
      · simp at hq

/-- Compute the maximal palindromic radius of `S` at any center `c` in `B₂` using ONLY
`manacher F`, `localPrefixPals F ℓ'`, and the answers `ans1`, `ans2` to Phases 1 and 2. -/
@[expose] def blockRadiusFromAnswers (F : Array α) (n i ℓ' : ℕ) (ans1 ans2 : List ℕ) (c : ℕ) : ℕ :=
  let rad := manacher F
  let m := c - 2 * i
  if rad.getD m 0 = m / 2 then
    match (localPrefixPals F ℓ').reverse with
    | [] => 0
    | [_] => radiusFromLcp n c (ans1.getD 0 0)
    | m₁ :: m₂ :: _ =>
      let p := m₁ - m₂
      let a := ans1.getD 0 0
      let b := p + min (n - i - p) (ans1.getD 1 0)
      if m + a = b then
        radiusFromLcp n c (ans2.getD 0 0)
      else
        let mLen := min (m + 2 * a) (2 * b - m)
        (mLen - m % 2) / 2
  else
    rad.getD m 0

/-- Full 2-phase algorithm for Lemma 3.2 given read-only access to `F` and an LCP oracle `lcp`
on `S' = S · S^R`: returns the list of `(center, radius)` pairs for all centers `c` in `B₂`. -/
@[expose] def computeBlockRadii (F : Array α) (n i ℓ' : ℕ) (lcp : ℕ → ℕ → ℕ) : List (ℕ × ℕ) :=
  let q1 := phase1LcpQueries F n i ℓ'
  let ans1 := q1.map fun q => lcp q.1 q.2
  let q2 := phase2LcpQueries F n i ℓ' ans1
  let ans2 := q2.map fun q => lcp q.1 q.2
  ((List.range (2 * ℓ')).map fun k => 2 * i + 2 * ℓ' + 1 + k).map fun c =>
    (c, blockRadiusFromAnswers F n i ℓ' ans1 ans2 c)

/-- Explicit local step count of `computeBlockRadii` (excluding the `≤ 3` oracle calls):
Manacher on `F` + linear scan for `𝒫_F` + `O(ℓ')` work to emit all `2ℓ'` centers in `B₂`. -/
@[expose] def computeBlockWork (F : Array α) (ℓ' : ℕ) : ℕ :=
  manacherSteps F + 6 * ℓ' + 16

/-- Explicit local space (in machine words) of `computeBlockRadii`: storing `F` (`4ℓ'`),
`manacher F` (`8ℓ' + 1`), `localPrefixPals` (`≤ 2ℓ'`), and output (`2ℓ'`). -/
@[expose] def computeBlockSpace (F : Array α) (ℓ' : ℕ) : ℕ :=
  F.size + (manacher F).size + 4 * ℓ' + 16

/-- **Lemma 3.2 time and space bounds**: for `F.size = 4 * ℓ'`, local work is `≤ 18 * ℓ' + 17`
(`O(|F|)`) and local space is `≤ 16 * ℓ' + 17` (`O(|F|)`). -/
theorem lemma_LCPs_time_space (F : Array α) (ℓ' : ℕ) (hsize : F.size = 4 * ℓ') :
    computeBlockWork F ℓ' ≤ 18 * ℓ' + 17 ∧
      computeBlockSpace F ℓ' ≤ 16 * ℓ' + 17 := by
  have h1 := manacherSteps_le F
  have h2 := size_manacher F
  unfold computeBlockWork computeBlockSpace
  omega

/-! ### Correctness Proof of Lemma 3.2 (`lem:LCPs`) -/

/-- Helper: if `c` is centered in `B₂` and `c ∉ maxPalCenters S i ℓ'`, then the local radius
inside `F = S.extract i (i + 4ℓ')` at shifted center `c - 2i` equals `radius S c`. -/
private theorem radius_extract_eq_of_not_mem_maxPal {S : List α} {i ℓ' c : ℕ}
    (hbound : i + 4 * ℓ' ≤ S.length) (hcB2 : centerInB2 i ℓ' c)
    (hnot : c ∉ maxPalCenters S i ℓ') :
    radius (S.extract i (i + 4 * ℓ')) (c - 2 * i) = radius S c := by
  have hc1 := hcB2.1
  have hc2 := hcB2.2
  have hFlen : (S.extract i (i + 4 * ℓ')).length = 4 * ℓ' := length_extract_add hbound
  have hnot_le : i < c / 2 - radius S c := by
    by_contra hle
    apply hnot
    rw [mem_maxPalCenters]
    refine ⟨hcB2, ?_⟩
    have hrh := radius_le_half S c
    rcases lt_or_eq_of_le (Nat.not_lt.mp hle) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr (Or.inr ⟨heq, by omega⟩)
  have hrad_hi : (c + 1) / 2 + radius S c < i + 4 * ℓ' := by omega
  have hle_both : ∀ k : ℕ, IsPalRadius (S.extract i (i + 4 * ℓ')) (c - 2 * i) k →
      IsPalRadius S c k := by
    rintro k ⟨hk1, hk2, hpal⟩
    refine ⟨by omega, by omega, ?_⟩
    have hext : (S.extract i (i + 4 * ℓ')).extract ((c - 2 * i) / 2 - k)
        ((c - 2 * i + 1) / 2 + k) = S.extract (c / 2 - k) ((c + 1) / 2 + k) := by
      simp only [List.extract_eq_take_drop, List.drop_take, List.drop_drop, List.take_take]
      have h1 : i + ((c - 2 * i) / 2 - k) = c / 2 - k := by omega
      have h2 : min ((c - 2 * i + 1) / 2 + k - ((c - 2 * i) / 2 - k))
          (i + 4 * ℓ' - i - ((c - 2 * i) / 2 - k)) =
          (c + 1) / 2 + k - (c / 2 - k) := by omega
      rw [h1, h2]
    rwa [← hext]
  have hge_both : IsPalRadius (S.extract i (i + 4 * ℓ')) (c - 2 * i) (radius S c) := by
    have hSrad := (isPalRadius_iff_le_radius (w := S) (c := c) (by omega)).mpr le_rfl
    obtain ⟨hs1, hs2, hspal⟩ := hSrad
    refine ⟨by omega, by omega, ?_⟩
    have hext : (S.extract i (i + 4 * ℓ')).extract ((c - 2 * i) / 2 - radius S c)
        ((c - 2 * i + 1) / 2 + radius S c) =
        S.extract (c / 2 - radius S c) ((c + 1) / 2 + radius S c) := by
      simp only [List.extract_eq_take_drop, List.drop_take, List.drop_drop, List.take_take]
      have h1 : i + ((c - 2 * i) / 2 - radius S c) = c / 2 - radius S c := by omega
      have h2 : min ((c - 2 * i + 1) / 2 + radius S c - ((c - 2 * i) / 2 - radius S c))
          (i + 4 * ℓ' - i - ((c - 2 * i) / 2 - radius S c)) =
          (c + 1) / 2 + radius S c - (c / 2 - radius S c) := by omega
      rw [h1, h2]
    rwa [hext]
  have hle1 : radius (S.extract i (i + 4 * ℓ')) (c - 2 * i) ≤ radius S c :=
    (isPalRadius_iff_le_radius (w := S) (c := c) (by omega)).mp
      (hle_both _ ((isPalRadius_iff_le_radius (w := S.extract i (i + 4 * ℓ'))
        (c := c - 2 * i) (by omega)).mpr le_rfl))
  have hle2 : radius S c ≤ radius (S.extract i (i + 4 * ℓ')) (c - 2 * i) :=
    (isPalRadius_iff_le_radius (w := S.extract i (i + 4 * ℓ'))
      (c := c - 2 * i) (by omega)).mp hge_both
  omega

omit [DecidableEq α] in
/-- Helper: extracting a 1-char-extended factor equals `c :: (inner ++ [c'])`. -/
private theorem extract_sub_one_add_one_eq_cons_append {S : List α} {l r : ℕ}
    (hl : 0 < l) (hlr : l ≤ r) (hr : r < S.length) :
    S.extract (l - 1) (r + 1) =
      S[l - 1]'(by omega) :: (S.extract l r ++ [S[r]'hr]) := by
  apply List.ext_getElem
  · simp only [List.extract_eq_take_drop, List.length_take, List.length_drop,
      List.length_cons, List.length_append, List.length_nil]
    omega
  · intro idx h1 h2
    simp only [List.extract_eq_take_drop, List.getElem_take, List.getElem_drop]
    cases idx with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero]
    | succ k =>
      simp only [List.getElem_cons_succ]
      have hlen : ((S.drop l).take (r - l)).length = r - l := by
        simp only [List.length_take, List.length_drop]; omega
      by_cases hk : k < r - l
      · rw [List.getElem_append_left (by omega)]
        simp only [List.getElem_take, List.getElem_drop]
        congr 1; omega
      · simp only [List.length_take, List.length_drop] at h1
        have hk_eq : k = r - l := by omega
        rw [List.getElem_append_right (by omega)]
        have h0 : k - ((S.drop l).take (r - l)).length = 0 := by omega
        simp only [h0, List.getElem_singleton]
        congr 1; omega

omit [DecidableEq α] in
/-- Helper: extracting `[l - 1, r)` equals `S[l - 1] :: S.extract l r`. -/
private theorem extract_sub_one_eq_cons {S : List α} {l r : ℕ}
    (hl : 0 < l) (hlr : l ≤ r) (hr : r ≤ S.length) :
    S.extract (l - 1) r = S[l - 1]'(by omega) :: S.extract l r := by
  apply List.ext_getElem
  · simp only [List.extract_eq_take_drop, List.length_take, List.length_drop, List.length_cons]
    omega
  · intro idx h1 h2
    simp only [List.extract_eq_take_drop, List.getElem_take, List.getElem_drop]
    cases idx with
    | zero => simp
    | succ k =>
      simp only [List.getElem_cons_succ, List.getElem_take, List.getElem_drop]
      congr 1; omega

omit [DecidableEq α] in
/-- Helper: extracting `[l, r + 1)` equals `S.extract l r ++ [S[r]]`. -/
private theorem extract_add_one_eq_append {S : List α} {l r : ℕ}
    (hlr : l ≤ r) (hr : r < S.length) :
    S.extract l (r + 1) = S.extract l r ++ [S[r]'hr] := by
  apply List.ext_getElem
  · simp only [List.extract_eq_take_drop, List.length_take, List.length_drop,
      List.length_append, List.length_cons, List.length_nil]
    omega
  · intro idx h1 h2
    simp only [List.extract_eq_take_drop, List.getElem_take, List.getElem_drop]
    have hlen : ((S.drop l).take (r - l)).length = r - l := by
      simp only [List.length_take, List.length_drop]; omega
    by_cases hlt : idx < r - l
    · rw [List.getElem_append_left (by omega)]
      simp only [List.getElem_take, List.getElem_drop]
    · simp only [List.length_take, List.length_drop] at h1
      have heq : idx = r - l := by omega
      rw [List.getElem_append_right (by omega)]
      have h0 : idx - ((S.drop l).take (r - l)).length = 0 := by omega
      simp only [h0, List.getElem_singleton]
      congr 1; omega

/-- Core Case-B periodicity theorem: given a palindrome `P = S.extract i (i + m)` with
`0 < p < m` inside the maximal `p`-periodic fragment `S.extract (i - a) (i + b)` of `S`,
if `m + a ≠ b` then `radius S (2 * i + m) = (min (m + 2 * a) (2 * b - m) - m % 2) / 2`. -/
private theorem radius_caseB_eq {S : List α} {i m p a b : ℕ}
    (hp0 : 0 < p) (hpm : p < m) (hmb : m ≤ b) (hai : a ≤ i) (hib : i + b ≤ S.length)
    (hpalP : (S.extract i (i + m)).Palindrome)
    (hperQ : IsPeriod (S.extract (i - a) (i + b)) p)
    (hmaxL : a < i → S[i - a - 1]? ≠ S[i - a - 1 + p]?)
    (hmaxR : i + b < S.length → S[i + b - p]? ≠ S[i + b]?)
    (hne : m + a ≠ b) :
    radius S (2 * i + m) = (min (m + 2 * a) (2 * b - m) - m % 2) / 2 := by
  set d := min a (b - m) with hd_def
  -- Step 1: Every subfactor `[u, v) ⊆ [i - a, i + b)` inherits period `p`.
  have hsub_per : ∀ u v, i - a ≤ u → u ≤ v → v ≤ i + b → IsPeriod (S.extract u v) p := by
    intro u v hu huv hv
    have hext : S.extract u v =
        (S.extract (i - a) (i + b)).extract (u - (i - a)) (v - (i - a)) := by
      simp only [List.extract_eq_take_drop, List.drop_take, List.drop_drop, List.take_take]
      have h1 : i - a + (u - (i - a)) = u := by omega
      have h2 : min (v - (i - a) - (u - (i - a))) (i + b - (i - a) - (u - (i - a))) = v - u := by
        omega
      rw [h1, h2]
    rw [hext]
    exact hperQ.extract _ _
  -- Step 2: By induction on `t ≤ d`, `S.extract (i - t) (i + m + t)` is a palindrome (Fact 3.3).
  have hpal_ext : ∀ t ≤ d, (S.extract (i - t) (i + m + t)).Palindrome := by
    intro t ht
    induction t with
    | zero => simpa using hpalP
    | succ t ih =>
      have hprev := ih (by omega)
      have hl : 0 < i - t := by omega
      have hr : i + m + t < S.length := by omega
      have heq := extract_sub_one_add_one_eq_cons_append hl (by omega) hr
      have hsub1 : i - t - 1 = i - (t + 1) := by omega
      have hadd1 : i + m + t + 1 = i + m + (t + 1) := by omega
      have heq' : S.extract (i - (t + 1)) (i + m + (t + 1)) =
          S[i - t - 1]'(by omega) :: (S.extract (i - t) (i + m + t) ++ [S[i + m + t]'hr]) := by
        rw [← hsub1, ← hadd1]; exact heq
      rw [heq']
      have hper_big : IsPeriod (S[i - t - 1]'(by omega) ::
          (S.extract (i - t) (i + m + t) ++ [S[i + m + t]'hr])) p := by
        rw [← heq']
        exact hsub_per (i - (t + 1)) (i + m + (t + 1)) (by omega) (by omega) (by omega)
      have hlen_prev : (S.extract (i - t) (i + m + t)).length = m + 2 * t := by
        simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
      exact fact_ext hp0 (by omega) hprev hper_big
  -- Therefore `r₀ := (m + 2 * d - m % 2) / 2` is a valid palindromic radius at `2 * i + m`.
  set r₀ := (min (m + 2 * a) (2 * b - m) - m % 2) / 2 with hr₀_def
  have hm2d : m + 2 * d = min (m + 2 * a) (2 * b - m) := by omega
  have hlo_eq : (2 * i + m) / 2 - r₀ = i - d := by omega
  have hhi_eq : (2 * i + m + 1) / 2 + r₀ = i + m + d := by omega
  have hr₀_valid : IsPalRadius S (2 * i + m) r₀ := by
    refine ⟨by omega, by omega, ?_⟩
    rw [hlo_eq, hhi_eq]
    exact hpal_ext d le_rfl
  have hge : r₀ ≤ radius S (2 * i + m) :=
    (isPalRadius_iff_le_radius (w := S) (c := 2 * i + m) (by omega)).mp hr₀_valid
  -- Step 3: Show `r₀ + 1` is NOT a valid palindromic radius (Fact 3.4 / boundary).
  have hnot_succ : ¬ IsPalRadius S (2 * i + m) (r₀ + 1) := by
    intro hsucc
    obtain ⟨hs1, hs2, hspal⟩ := hsucc
    have hlo_s : (2 * i + m) / 2 - (r₀ + 1) = i - d - 1 := by omega
    have hhi_s : (2 * i + m + 1) / 2 + (r₀ + 1) = i + m + d + 1 := by omega
    have hl_pos : 0 < i - d := by omega
    have hr_lt : i + m + d < S.length := by omega
    rw [hlo_s, hhi_s, extract_sub_one_add_one_eq_cons_append hl_pos (by omega) hr_lt] at hspal
    set P' := S.extract (i - d) (i + m + d)
    have hP'_pal : P'.Palindrome := hpal_ext d le_rfl
    have hP'_per : IsPeriod P' p := hsub_per (i - d) (i + m + d) (by omega) (by omega) (by omega)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- Subcase `m + a < b`, so `d = a`, `i - d = i - a > 0`, and `i + m + a < i + b`.
      have hd_eq : d = a := by omega
      have hPc'_per : IsPeriod (P' ++ [S[i + m + d]'hr_lt]) p := by
        rw [← extract_add_one_eq_append (by omega) hr_lt]
        exact hsub_per (i - d) (i + m + d + 1) (by omega) (by omega) (by omega)
      have hcP_not : ¬ IsPeriod (S[i - d - 1]'(by omega) :: P') p := by
        intro hper
        have h0 := (isPeriod_iff_getElem?.mp hper) 0 (by
          simp only [List.length_cons, P', List.extract_eq_take_drop, List.length_take,
            List.length_drop]
          omega)
        rw [← extract_sub_one_eq_cons hl_pos (by omega) (by omega)] at h0
        simp only [Nat.zero_add, List.extract_eq_take_drop, List.getElem?_take,
          List.getElem?_drop] at h0
        have hlt1 : 0 < i + m + d - (i - d - 1) := by omega
        have hlt2 : p < i + m + d - (i - d - 1) := by omega
        simp only [hlt1, hlt2, ↓reduceIte, Nat.add_zero] at h0
        rw [hd_eq] at h0
        exact hmaxL (by omega) h0
      exact fact_max_symm hp0 hP'_per hP'_pal hPc'_per hcP_not hspal
    · -- Subcase `b < m + a`, so `d = b - m`, `i + m + d = i + b < S.length`, and `i - a < i - d`.
      have hd_eq : d = b - m := by omega
      have hcP_per : IsPeriod (S[i - d - 1]'(by omega) :: P') p := by
        rw [← extract_sub_one_eq_cons hl_pos (by omega) (by omega)]
        exact hsub_per (i - d - 1) (i + m + d) (by omega) (by omega) (by omega)
      have hPc'_not : ¬ IsPeriod (P' ++ [S[i + m + d]'hr_lt]) p := by
        intro hper
        have hidx_len : (P' ++ [S[i + m + d]'hr_lt]).length = m + 2 * d + 1 := by
          simp only [List.length_append, List.length_singleton, P', List.extract_eq_take_drop,
            List.length_take, List.length_drop]
          omega
        have h0 := (isPeriod_iff_getElem?.mp hper) (m + 2 * d - p) (by omega)
        rw [← extract_add_one_eq_append (by omega) hr_lt] at h0
        simp only [List.extract_eq_take_drop, List.getElem?_take, List.getElem?_drop] at h0
        have hlt1 : m + 2 * d - p < i + m + d + 1 - (i - d) := by omega
        have hlt2 : m + 2 * d - p + p < i + m + d + 1 - (i - d) := by omega
        simp only [hlt1, hlt2, ↓reduceIte] at h0
        have hidx1 : i - d + (m + 2 * d - p) = i + b - p := by omega
        have hidx2 : i - d + (m + 2 * d - p + p) = i + b := by omega
        rw [hidx1, hidx2] at h0
        exact hmaxR (by omega) h0
      exact fact_max hp0 hP'_per hP'_pal hcP_per hPc'_not hspal
  by_contra hne_r
  have hgt_r : r₀ + 1 ≤ radius S (2 * i + m) := by omega
  exact hnot_succ ((isPalRadius_iff_le_radius (w := S) (c := 2 * i + m) (by omega)).mpr hgt_r)

/-- **Lemma 3.2 (`lem:LCPs`, main correctness theorem)**: Given read-only access to the
`4ℓ'`-fragment `F = S.extract i (i + 4ℓ')` (`i + 4ℓ' ≤ |S|`) and the answers `ans1`, `ans2`
to Phases 1 and 2 (`≤ 3` LCP queries on `S' = S · S^R`), `blockRadiusFromAnswers` returns the
exact maximal palindrome radius `radius S c` for EVERY center `c` in `B₂` (and in particular
every center in `ℳ_F`). -/
theorem lemma_LCPs_correct {S : List α} {F : Array α} {i ℓ' c : ℕ}
    (hF : F.toList = S.extract i (i + 4 * ℓ')) (hbound : i + 4 * ℓ' ≤ S.length)
    (hcB2 : centerInB2 i ℓ' c) :
    let ans1 := (phase1LcpQueries F S.length i ℓ').map fun q => lcpAt (doubled S) q.1 q.2
    let ans2 := (phase2LcpQueries F S.length i ℓ' ans1).map fun q => lcpAt (doubled S) q.1 q.2
    blockRadiusFromAnswers F S.length i ℓ' ans1 ans2 c = radius S c := by
  dsimp only
  set ans1 := (phase1LcpQueries F S.length i ℓ').map fun q => lcpAt (doubled S) q.1 q.2
  set ans2 := (phase2LcpQueries F S.length i ℓ' ans1).map fun q => lcpAt (doubled S) q.1 q.2
  have hc1 := hcB2.1
  have hc2 := hcB2.2
  have hFlen : F.toList.length = 4 * ℓ' := by rw [hF]; exact length_extract_add hbound
  set m := c - 2 * i with hm_def
  have hc_eq : c = 2 * i + m := by omega
  have hm_lo : 2 * ℓ' + 1 ≤ m := by omega
  have hm_hi : m ≤ 4 * ℓ' := by omega
  have htake : F.toList.take m = S.extract i (i + m) := by
    rw [hF]
    simp only [List.extract_eq_take_drop, Nat.add_sub_cancel_left, List.take_take,
      Nat.min_eq_left hm_hi]
  have hrad_iff : (manacher F).getD m 0 = m / 2 ↔ m ∈ prefixPalLengths S i ℓ' := by
    rw [getD_manacher, ← palindrome_take_iff (by omega), htake, mem_prefixPalLengths]
    exact ⟨fun h => ⟨hm_lo, hm_hi, h⟩, fun h => h.2.2⟩
  unfold blockRadiusFromAnswers
  dsimp only
  split_ifs with hrad_m
  · -- Case `m ∈ 𝒫_F`, i.e., `c ∈ ℳ_F`.
    have hm_mem : m ∈ prefixPalLengths S i ℓ' := hrad_iff.mp hrad_m
    have hm_lmem : m ∈ localPrefixPals F ℓ' := (mem_localPrefixPals_iff hF hbound).mpr hm_mem
    cases hr : (localPrefixPals F ℓ').reverse with
    | nil =>
      have : m ∈ (localPrefixPals F ℓ').reverse := List.mem_reverse.mpr hm_lmem
      rw [hr] at this; simp at this
    | cons m₁ tl =>
      cases tl with
      | nil =>
        -- `|𝒫_F| = 1`, so `m = m₁`, and Phase 1 directly queried `centerLcpQuery S.length c`.
        have hm_eq : m = m₁ := by
          have : m ∈ (localPrefixPals F ℓ').reverse := List.mem_reverse.mpr hm_lmem
          rw [hr] at this
          simpa using this
        have hq1 : phase1LcpQueries F S.length i ℓ' = [centerLcpQuery S.length c] := by
          unfold phase1LcpQueries
          rw [hr]
          dsimp only
          rw [← hm_eq, ← hc_eq]
        have hans1 : ans1.getD 0 0 =
            lcpAt (doubled S) (centerLcpQuery S.length c).1 (centerLcpQuery S.length c).2 := by
          simp [ans1, hq1]
        rw [hans1]
        exact radiusFromLcp_eq_radius (by omega)
      | cons m₂ tl' =>
        -- `|𝒫_F| ≥ 2`: use Lemma 3.1 to identify `m₁ = max 𝒫_F`, `m₂ = second max`, `p = m₁ - m₂`.
        have hcard : 2 ≤ (prefixPalLengths S i ℓ').card := by
          rw [← length_localPrefixPals_eq hF hbound, ← List.length_reverse, hr]
          simp
        have hpw : (localPrefixPals F ℓ').reverse.Pairwise (· > ·) :=
          pairwise_gt_localPrefixPals_reverse F ℓ'
        rw [hr] at hpw
        have hstruct := (lemma_structural hbound).2.2 hcard
        set Pset := prefixPalLengths S i ℓ'
        have hne_P : Pset.Nonempty := Finset.card_pos.mp (by omega)
        have hm₁_mem : m₁ ∈ Pset :=
          (mem_localPrefixPals_iff hF hbound).mp (List.mem_reverse.mp (hr ▸ List.mem_cons_self))
        have hm₁_max : m₁ = Pset.max' hne_P := by
          refine le_antisymm (Finset.le_max' Pset m₁ hm₁_mem) ?_
          have hmax_mem : Pset.max' hne_P ∈ (localPrefixPals F ℓ').reverse :=
            List.mem_reverse.mpr ((mem_localPrefixPals_iff hF hbound).mpr (Finset.max'_mem _ _))
          rw [hr] at hmax_mem
          rcases List.mem_cons.mp hmax_mem with rfl | htl
          · exact le_rfl
          · exact Nat.le_of_lt ((List.pairwise_cons.mp hpw).1 _ htl)
        have hm₂_mem : m₂ ∈ Pset :=
          (mem_localPrefixPals_iff hF hbound).mp
            (List.mem_reverse.mp (hr ▸ List.mem_cons_of_mem _ List.mem_cons_self))
        have hm₂_lt : m₂ < m₁ := (List.pairwise_cons.mp hpw).1 m₂ List.mem_cons_self
        have hm₂_erase : m₂ ∈ Pset.erase (Pset.max' hne_P) :=
          Finset.mem_erase.mpr ⟨by omega, hm₂_mem⟩
        have hm₂_max : ∀ k ∈ Pset.erase (Pset.max' hne_P), k ≤ m₂ := by
          intro k hk
          have hk_ne : k ≠ m₁ := by rw [hm₁_max]; exact (Finset.mem_erase.mp hk).1
          have hk_mem : k ∈ (localPrefixPals F ℓ').reverse :=
            List.mem_reverse.mpr
              ((mem_localPrefixPals_iff hF hbound).mpr (Finset.mem_of_mem_erase hk))
          rw [hr] at hk_mem
          rcases List.mem_cons.mp hk_mem with rfl | htl
          · exact absurd rfl hk_ne
          · rcases List.mem_cons.mp htl with rfl | htl'
            · exact le_rfl
            · exact Nat.le_of_lt ((List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 _ htl')
        obtain ⟨hper_all, ⟨m₂', hm₂'_er, hm₂'_max, hp_eq'⟩⟩ := hstruct
        have hm₂_eq : m₂ = m₂' := le_antisymm (hm₂'_max m₂ hm₂_erase) (hm₂_max m₂' hm₂'_er)
        set p := m₁ - m₂ with hp_def
        have hp_eq_min : p = minPeriod (S.extract i (i + Pset.max' hne_P)) := by
          rw [hp_def, hm₁_max, hm₂_eq, ← hp_eq']
        obtain ⟨hper_m, hp0, hpm⟩ := hper_all m hm_mem
        obtain ⟨hper_m₁, _, hpm₁⟩ := hper_all m₁ hm₁_mem
        rw [← hp_eq_min] at hper_m hp0 hpm hper_m₁ hpm₁
        -- Identify `ans1.getD 0 0` and `ans1.getD 1 0`.
        have hq1 : phase1LcpQueries F S.length i ℓ' =
            [(2 * S.length - i - p, 2 * S.length - i), (i, i + p)] := by
          unfold phase1LcpQueries
          rw [hr]
        set a := lcpAt (doubled S) (2 * S.length - i - p) (2 * S.length - i) with ha_def
        set b := p + min (S.length - i - p) (lcpAt (doubled S) i (i + p)) with hb_def
        have hans1_0 : ans1.getD 0 0 = a := by simp [ans1, hq1, ha_def]
        have hans1_1 : ans1.getD 1 0 = lcpAt (doubled S) i (i + p) := by simp [ans1, hq1]
        dsimp only
        rw [hans1_0, hans1_1]
        change (if m + a = b then radiusFromLcp S.length c (ans2.getD 0 0)
          else (min (m + 2 * a) (2 * b - m) - m % 2) / 2) = radius S c
        split_ifs with hcaseA
        · -- Case A: `m + a = b`, so Phase 2 queried `centerLcpQuery S.length c`.
          have hq2 : phase2LcpQueries F S.length i ℓ' ans1 = [centerLcpQuery S.length c] := by
            unfold phase2LcpQueries
            rw [hr]
            dsimp only
            rw [hans1_0, hans1_1]
            have hba : b - a = m := by omega
            have hab : a ≤ b := by omega
            change (if a ≤ b ∧ b - a ∈ localPrefixPals F ℓ' then
              [centerLcpQuery S.length (2 * i + (b - a))] else []) = [centerLcpQuery S.length c]
            simp only [hab, hba, hm_lmem, and_self, ↓reduceIte, ← hc_eq]
          have hans2_0 : ans2.getD 0 0 =
              lcpAt (doubled S) (centerLcpQuery S.length c).1 (centerLcpQuery S.length c).2 := by
            simp [ans2, hq2]
          rw [hans2_0]
          exact radiusFromLcp_eq_radius (by omega)
        · -- Case B: `m + a ≠ b`, apply `radius_caseB_eq`.
          have hip : i + p ≤ S.length := by
            have := (mem_prefixPalLengths.mp hm₁_mem).2.1; omega
          have hai : a ≤ i := (le_lcpAt_doubled_left_period hp0 hip).mp le_rfl |>.1
          have hib : i + b ≤ S.length := by
            have := (le_min_lcpAt_doubled_right_period (S := S) hip).mp le_rfl |>.1
            omega
          have hm₁_le_b : m₁ ≤ b := by
            have hm₁_hi' : m₁ ≤ 4 * ℓ' := (mem_prefixPalLengths.mp hm₁_mem).2.1
            have hper_r : m₁ - p ≤ min (S.length - i - p) (lcpAt (doubled S) i (i + p)) := by
              rw [le_min_lcpAt_doubled_right_period hip]
              refine ⟨by omega, fun t ht => ?_⟩
              have hq := (isPeriod_iff_getElem?.mp hper_m₁) t (by
                rw [length_extract_add (by omega)]; omega)
              simp only [List.extract_eq_take_drop, List.getElem?_take, List.getElem?_drop] at hq
              have ht1 : t < i + m₁ - i := by omega
              have ht2 : t + p < i + m₁ - i := by omega
              simp only [ht1, ht2, ↓reduceIte] at hq
              simpa only [Nat.add_assoc, Nat.add_comm t p] using hq
            omega
          have hm_le_m₁ : m ≤ m₁ := hm₁_max ▸ Finset.le_max' Pset m hm_mem
          have hmb : m ≤ b := le_trans hm_le_m₁ hm₁_le_b
          have hperQ : IsPeriod (S.extract (i - a) (i + b)) p := by
            rw [isPeriod_iff_getElem?]
            intro t ht
            have hQlen : (S.extract (i - a) (i + b)).length = a + b := by
              simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
            rw [hQlen] at ht
            simp only [List.extract_eq_take_drop, List.getElem?_take, List.getElem?_drop]
            have h1 : t < i + b - (i - a) := by omega
            have h2 : t + p < i + b - (i - a) := by omega
            simp only [h1, h2, ↓reduceIte]
            by_cases hleft : i - a + t < i
            · have hl := (le_lcpAt_doubled_left_period hp0 hip).mp le_rfl |>.2
              simpa only [Nat.add_assoc] using hl (i - a + t) (by omega) hleft
            · have hr' := (le_min_lcpAt_doubled_right_period (S := S) hip).mp le_rfl |>.2
              have hu : i - a + t - i < min (S.length - i - p) (lcpAt (doubled S) i (i + p)) := by
                omega
              have hq := hr' (i - a + t - i) hu
              have hidx1 : i + (i - a + t - i) = i - a + t := by omega
              have hidx2 : i + p + (i - a + t - i) = i - a + (t + p) := by omega
              rw [hidx1, hidx2] at hq
              exact hq
          have hmaxL : a < i → S[i - a - 1]? ≠ S[i - a - 1 + p]? := by
            intro hlt heq
            have hsucc : a + 1 ≤ a := by
              rw [ha_def, le_lcpAt_doubled_left_period hp0 hip]
              refine ⟨by omega, fun j hj1 hj2 => ?_⟩
              by_cases hjeq : j = i - a - 1
              · subst hjeq; exact heq
              · exact ((le_lcpAt_doubled_left_period hp0 hip).mp le_rfl).2 j (by omega) hj2
            omega
          have hmaxR : i + b < S.length → S[i + b - p]? ≠ S[i + b]? := by
            intro hlt heq
            have hsucc : b - p + 1 ≤ min (S.length - i - p) (lcpAt (doubled S) i (i + p)) := by
              rw [le_min_lcpAt_doubled_right_period hip]
              refine ⟨by omega, fun t ht => ?_⟩
              by_cases hteq : t = b - p
              · subst hteq
                have hidx1 : i + (b - p) = i + b - p := by omega
                have hidx2 : i + p + (b - p) = i + b := by omega
                rw [hidx1, hidx2]
                exact heq
              · exact ((le_min_lcpAt_doubled_right_period (S := S) hip).mp le_rfl).2 t (by omega)
            omega
          rw [hc_eq]
          exact (radius_caseB_eq hp0 hpm hmb hai hib (mem_prefixPalLengths.mp hm_mem).2.2
            hperQ hmaxL hmaxR hcaseA).symm
  · -- Case `m ∉ 𝒫_F`, i.e., `c ∉ ℳ_F`: local `manacher F` already gives `radius S c`.
    have hnot_m : m ∉ prefixPalLengths S i ℓ' := fun hm => hrad_m (hrad_iff.mpr hm)
    have hnot_M : c ∉ maxPalCenters S i ℓ' := by
      rw [mem_maxPalCenters_iff_exists_prefixPal hbound]
      rintro ⟨m', hm', hEq⟩
      have : m' = m := by omega
      exact hnot_m (this ▸ hm')
    rw [getD_manacher, hF]
    exact radius_extract_eq_of_not_mem_maxPal hbound hcB2 hnot_M

/-- Corollary: `computeBlockRadii` fed with `lcpAt (doubled S)` produces the exact list of
`(c, radius S c)` pairs for every center `c` in `B₂ = [i + ℓ', i + 2ℓ')`. -/
theorem computeBlockRadii_correct {S : List α} {F : Array α} {i ℓ' : ℕ}
    (hF : F.toList = S.extract i (i + 4 * ℓ')) (hbound : i + 4 * ℓ' ≤ S.length) :
    computeBlockRadii F S.length i ℓ' (lcpAt (doubled S)) =
      ((List.range (2 * ℓ')).map fun k => 2 * i + 2 * ℓ' + 1 + k).map fun c =>
        (c, radius S c) := by
  unfold computeBlockRadii
  dsimp only
  refine List.map_congr_left fun c hc => ?_
  rw [List.mem_map] at hc
  obtain ⟨k, hk, rfl⟩ := hc
  rw [List.mem_range] at hk
  have hcB2 : centerInB2 i ℓ' (2 * i + 2 * ℓ' + 1 + k) := ⟨by omega, by omega⟩
  rw [lemma_LCPs_correct hF hbound hcB2]

/-- Feeding the 3 fixed-slot answers `[a0, a1]` and `[a2]` to `blockRadiusFromAnswers` produces
the exact same value as feeding the exact mapped lists `q1.map lcp` and `q2.map lcp`. -/
theorem blockRadiusFromAnswers_slots_eq {F : Array α} {n i ℓ' c : ℕ}
    (lcp : ℕ → ℕ → ℕ) (hcB2 : centerInB2 i ℓ' c) :
    let q1 := phase1LcpQueries F n i ℓ'
    let a0 := lcp (q1.getD 0 (0, 0)).1 (q1.getD 0 (0, 0)).2
    let a1 := lcp (q1.getD 1 (0, 0)).1 (q1.getD 1 (0, 0)).2
    let q2 := phase2LcpQueries F n i ℓ' [a0, a1]
    let a2 := lcp (q2.getD 0 (0, 0)).1 (q2.getD 0 (0, 0)).2
    blockRadiusFromAnswers F n i ℓ' [a0, a1] [a2] c =
      blockRadiusFromAnswers F n i ℓ' (q1.map fun q => lcp q.1 q.2)
        ((phase2LcpQueries F n i ℓ' (q1.map fun q => lcp q.1 q.2)).map fun q => lcp q.1 q.2) c := by
  dsimp only
  set q1 := phase1LcpQueries F n i ℓ'
  set a0 := lcp (q1.getD 0 (0, 0)).1 (q1.getD 0 (0, 0)).2
  set a1 := lcp (q1.getD 1 (0, 0)).1 (q1.getD 1 (0, 0)).2
  set ans1_exact := q1.map fun q => lcp q.1 q.2
  set q2_slot := phase2LcpQueries F n i ℓ' [a0, a1]
  set q2_exact := phase2LcpQueries F n i ℓ' ans1_exact
  set a2 := lcp (q2_slot.getD 0 (0, 0)).1 (q2_slot.getD 0 (0, 0)).2
  set ans2_exact := q2_exact.map fun q => lcp q.1 q.2
  unfold blockRadiusFromAnswers
  dsimp only
  split_ifs with hrad
  · cases hr : (localPrefixPals F ℓ').reverse with
    | nil => rfl
    | cons m₁ tl =>
      cases tl with
      | nil =>
        have hq1 : q1 = [centerLcpQuery n (2 * i + m₁)] := by
          unfold q1 phase1LcpQueries; rw [hr]
        have ha0 : a0 = ans1_exact.getD 0 0 := by simp [a0, ans1_exact, hq1]
        simp [ha0]
      | cons m₂ tl' =>
        have hq1 : q1 = [(2 * n - i - (m₁ - m₂), 2 * n - i), (i, i + (m₁ - m₂))] := by
          unfold q1 phase1LcpQueries; rw [hr]
        have hans1_eq : [a0, a1] = ans1_exact := by
          simp [a0, a1, ans1_exact, hq1]
        have hq2_eq : q2_slot = q2_exact := by
          dsimp only [q2_slot, q2_exact]
          rw [hans1_eq]
        rw [hans1_eq]
        dsimp only
        split_ifs with hcaseA
        · have hB1 := hcB2.1; have hB2 := hcB2.2
          have hm_mem : c - 2 * i ∈ localPrefixPals F ℓ' := by
            unfold localPrefixPals
            rw [List.mem_filter]
            refine ⟨?_, by simp [hrad]⟩
            rw [List.mem_map]
            refine ⟨c - 2 * i - (2 * ℓ' + 1), List.mem_range.mpr (by omega), by omega⟩
          have hab : ans1_exact.getD 0 0 ≤
              m₁ - m₂ + min (n - i - (m₁ - m₂)) (ans1_exact.getD 1 0) := by omega
          have hba : m₁ - m₂ + min (n - i - (m₁ - m₂)) (ans1_exact.getD 1 0) -
              ans1_exact.getD 0 0 = c - 2 * i := by omega
          have hq2_sing : q2_exact = [centerLcpQuery n (2 * i + (c - 2 * i))] := by
            unfold q2_exact phase2LcpQueries
            rw [hr]
            dsimp only
            have hcond : ans1_exact.getD 0 0 ≤
                m₁ - m₂ + min (n - i - (m₁ - m₂)) (ans1_exact.getD 1 0) ∧
                m₁ - m₂ + min (n - i - (m₁ - m₂)) (ans1_exact.getD 1 0) -
                  ans1_exact.getD 0 0 ∈ localPrefixPals F ℓ' := ⟨hab, hba ▸ hm_mem⟩
            simp only [hcond, and_self, ↓reduceIte]
            rw [hba]
          have ha2_eq : a2 = ans2_exact.getD 0 0 := by
            simp [a2, ans2_exact, hq2_eq, hq2_sing]
          simp [ha2_eq]
        · rfl
  · rfl

/-! ### Compiling Witnesses for Proof-Formula Clarifications (`README.md ## Formalization Notes`) -/

/-- Witness showing why `LCP_{S'}(c, 2n - c - 1)` on `S' = S · S^R` (without a separator sentinel)
can exceed `n - c` and must be clamped to `min (n - c) (LCP_{S'}(c, 2n - c - 1))`:
for `S = [0, 0]` (`n = 2`) and odd center `c = 1` (Cslib center `3`), `LCP_{S'}(1, 2) = 2`,
whereas `radius S 3 + 1 = 1`. -/
theorem lcp_doubled_spills_without_clamp_witness :
    let S : List ℕ := [0, 0]
    lcpAt (doubled S) 1 (2 * S.length - 1 - 1) = 2 ∧ radius S 3 + 1 = 1 := by
  dsimp only
  refine ⟨le_antisymm ?_ ?_, by decide⟩
  · have := lcpAt_le_sub_right (doubled [0, 0]) 1 2
    rw [length_doubled] at this
    exact this
  · rw [le_lcpAt_iff, length_doubled]
    refine ⟨by decide, by decide, fun t ht => ?_⟩
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · rw [getElem?_doubled_left (by decide),
        show 2 * ([0, 0] : List ℕ).length - 1 - 1 + 0 =
          2 * ([0, 0] : List ℕ).length - 1 - 1 by decide,
        getElem?_doubled_right (by decide)]
    · rw [show (1 : ℕ) + 1 = 2 * ([0, 0] : List ℕ).length - 1 - 1 by decide,
        show 2 * ([0, 0] : List ℕ).length - 1 - 1 + 1 =
          2 * ([0, 0] : List ℕ).length - 1 - 0 by decide,
        getElem?_doubled_right (by decide), getElem?_doubled_right (by decide)]
      decide

/-- Witness showing why the right periodic extension in the proof of Lemma 3.2 requires adding
the period `p` (`b = p + min (n - i - p) (LCP_{S'}(i, i + p))`) rather than `LCP_{S'}(i, i + p)`:
for `S = [0, 0, 0, 0, 1]`, `i = 0`, `ℓ' = 1`, `p = 1`, we have `a = 0`, `LCP_{S'}(0, 1) = 3`,
and raw `2 * 3 - 4 = 2 < 4 = (maxPalindrome S 4).length`. -/
theorem right_extension_without_add_p_witness :
    let S : List ℕ := [0, 0, 0, 0, 1]
    lcpAt (doubled S) 0 1 = 3 ∧
      lcpAt (doubled S) (2 * S.length - 0 - 1) (2 * S.length - 0) = 0 ∧
      (maxPalindrome S 4).length = 4 ∧
      2 * lcpAt (doubled S) 0 1 - 4 < (maxPalindrome S 4).length := by
  dsimp only
  have hl1 : lcpAt (doubled [0, 0, 0, 0, 1]) 0 1 = 3 := by
    apply le_antisymm
    · by_contra hgt
      have h4 : 4 ≤ lcpAt (doubled [0, 0, 0, 0, 1]) 0 1 := by omega
      have h3 := (le_lcpAt_iff.mp h4).2.2 3 (by omega)
      rw [getElem?_doubled_left (by decide), getElem?_doubled_left (by decide)] at h3
      simp at h3
    · rw [le_lcpAt_iff, length_doubled]
      refine ⟨by decide, by decide, fun t ht => ?_⟩
      rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl <;>
        rw [getElem?_doubled_left (by decide), getElem?_doubled_left (by decide)] <;>
        decide
  have hl2 : lcpAt (doubled [0, 0, 0, 0, 1]) 9 10 = 0 := by
    have := lcpAt_le_sub_right (doubled [0, 0, 0, 0, 1]) 9 10
    rw [length_doubled] at this
    simp only [List.length_cons, List.length_nil] at this
    omega
  have hmax : (maxPalindrome [0, 0, 0, 0, 1] 4).length = 4 := by decide
  refine ⟨hl1, hl2, hmax, by omega⟩

end Papers.arxiv_2511_13014
