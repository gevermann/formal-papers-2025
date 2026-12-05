module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyu Guan, Shaohua Zhang, "Optimizing Text
   Search: A Novel Pattern Matching Algorithm Based on Ukkonen's Approach", arXiv:2512.16927,
   https://arxiv.org/abs/2512.16927. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.KMP.Basic
public import CslibFrontier.Algorithms.Lean.KMP.Search
public import CslibFrontier.Algorithms.Lean.AhoCorasick.Basic
public import CslibFrontier.Algorithms.Lean.AhoCorasick.Search
import CslibFrontier.Algorithms.Lean.AhoCorasick.KMP

/-!
# Baseline Single-Pattern and Multi-Pattern String Matching Algorithms

Formalization of the baseline string-matching algorithms analyzed in Sections I, II, and III.A
(including Fig. 1 and Fig. 2) of Xinyu Guan and Shaohua Zhang, *"Optimizing Text Search: A Novel
Pattern Matching Algorithm Based on Ukkonen's Approach"* (`arXiv:2512.16927`).

## Main definitions

- `IsMatchPos`: exact occurrence predicate `s ≤ t.length ∧ p <+: t.drop s`.
- `naiveMatches` and `naiveTotalComparisons`: Naive string search and its comparison count.
- `kmpLpsArray` and `kmpMatches`: KMP Longest Prefix-Suffix (LPS) table and search, directly
  reusing `CslibFrontier.Algorithms.Lean.KMP`.
- `polyHashRaw`, `polyHash`, and `rabinKarpMatches`: Rabin–Karp polynomial rolling hash and
  verified search.
- `lastOccBefore`, `badCharShift`, and `boyerMooreMatches`: Boyer–Moore right-to-left scan with
  the bad-character shift rule.
- `ahoCorasickSearch`: multi-pattern Aho–Corasick baseline recalling
  `CslibFrontier.Algorithms.Lean.AhoCorasick.Search`.

## Main results

- `mem_naiveMatches_iff`, `naiveTotalComparisons_le`, `naiveTotalComparisons_worstCase`:
  exactness and `Θ(n · m)` worst-case comparison complexity of Naive Search (§III.A).
- `kmpMatches_eq_naiveMatches` and `fig1_kmp_lps_abcabcabc`: exactness of KMP and verification of
  the Fig. 1 LPS example `LPS("ABCABCABC") = [0, 0, 0, 1, 2, 3, 4, 5, 6]`.
- `polyHash_rolling_window`, `rabinKarpMatches_eq_naiveMatches`, and
  `exists_rabinKarp_spurious_hit`: `O(1)` rolling-hash update, verified exactness, and existence of
  spurious hash collisions before verification (§II, §III.A).
- `not_isMatchPos_of_badCharShift` and `boyerMooreMatches_eq_naiveMatches`: soundness of the
  Boyer–Moore bad-character skip rule and full exactness (§III.A, Fig. 2).
-/

public section

namespace Papers.arxiv_2512_16927

open Cslib.Algorithms.Lean.KMP

private theorem eq_of_pairwise_lt_of_mem_iff {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs =>
      have := (hmem b).mpr (List.mem_cons_self ..)
      simp at this
  | cons a as ih =>
    cases l₂ with
    | nil =>
      have := (hmem a).mp (List.mem_cons_self ..)
      simp at this
    | cons b bs =>
      rw [List.pairwise_cons] at h₁ h₂
      have hab : a = b := by
        have ha : a ∈ b :: bs := (hmem a).mp (List.mem_cons_self ..)
        have hb : b ∈ a :: as := (hmem b).mpr (List.mem_cons_self ..)
        rcases List.mem_cons.mp ha with rfl | hba
        · rfl
        · rcases List.mem_cons.mp hb with rfl | hab'
          · rfl
          · have hlt1 : b < a := h₂.1 a hba
            have hlt2 : a < b := h₁.1 b hab'
            omega
      subst hab
      congr 1
      apply ih h₁.2 h₂.2
      intro x
      have hx := hmem x
      simp only [List.mem_cons] at hx
      constructor
      · intro hxa
        rcases hx.mp (Or.inr hxa) with rfl | hxb
        · exact absurd (h₁.1 x hxa) (Nat.lt_irrefl x)
        · exact hxb
      · intro hxb
        rcases hx.mpr (Or.inr hxb) with rfl | hxa
        · exact absurd (h₂.1 x hxb) (Nat.lt_irrefl x)
        · exact hxa

section Spec

variable {α : Type*}

/-- `IsMatchPos p t s` holds when pattern `p` occurs in text `t` starting at index `s`, i.e.
`s ≤ t.length` and `p` is a prefix of `t.drop s`. -/
def IsMatchPos (p t : List α) (s : ℕ) : Prop :=
  s ≤ t.length ∧ p <+: t.drop s

/-- Characterization of `IsMatchPos` via index bounds and elementwise lookup equality. -/
theorem isMatchPos_iff_getElem? {p t : List α} {s : ℕ} :
    IsMatchPos p t s ↔
      s + p.length ≤ t.length ∧ ∀ j < p.length, p[j]? = t[s + j]? := by
  constructor
  · rintro ⟨hs, hpref⟩
    have hlen : p.length ≤ (t.drop s).length := hpref.length_le
    rw [List.length_drop] at hlen
    refine ⟨by omega, fun j hj ↦ ?_⟩
    obtain ⟨r, hr⟩ := hpref
    have h1 : (t.drop s)[j]? = p[j]? := by
      rw [← hr, List.getElem?_append_left hj]
    rw [List.getElem?_drop] at h1
    exact h1.symm
  · rintro ⟨hle, hget⟩
    refine ⟨by omega, ?_⟩
    refine ⟨(t.drop s).drop p.length, ?_⟩
    apply List.ext_getElem
    · simp only [List.length_append, List.length_drop]
      omega
    · intro i hi1 hi2
      by_cases hi : i < p.length
      · rw [List.getElem_append_left hi, List.getElem_drop]
        have hq := hget i hi
        rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega)] at hq
        exact Option.some.inj hq
      · rw [List.getElem_append_right (Nat.le_of_not_lt hi)]
        simp only [List.getElem_drop]
        congr 1
        omega

/-- Equivalence between `IsMatchPos` and `take` equality on `t.drop s`. -/
theorem isMatchPos_iff_take_eq {p t : List α} {s : ℕ} :
    IsMatchPos p t s ↔ s + p.length ≤ t.length ∧ (t.drop s).take p.length = p := by
  constructor
  · rintro ⟨hs, hpref⟩
    have hlen : p.length ≤ (t.drop s).length := hpref.length_le
    rw [List.length_drop] at hlen
    refine ⟨by omega, ?_⟩
    obtain ⟨r, hr⟩ := hpref
    rw [← hr, List.take_left]
  · rintro ⟨hle, htake⟩
    refine ⟨by omega, ?_⟩
    rw [← htake]
    exact List.take_prefix p.length (t.drop s)

/-- Bridge between `IsMatchPos` on lists and `Cslib.Algorithms.Lean.KMP.IsMatchAt` on arrays. -/
theorem isMatchPos_iff_isMatchAt {p t : List α} {s : ℕ} :
    IsMatchPos p t s ↔ IsMatchAt p.toArray t.toArray s := by
  rw [isMatchAt_iff_toList]
  constructor
  · rintro ⟨hs, hpref⟩
    have hlen := hpref.length_le
    rw [List.length_drop] at hlen
    exact ⟨by simpa using (show s + p.length ≤ t.length by omega), by simpa using hpref⟩
  · rintro ⟨hle, hpref⟩
    simp only [List.size_toArray] at hle
    exact ⟨by omega, by simpa using hpref⟩

end Spec

section NaiveSearch

variable {α : Type*} [DecidableEq α]

/-- Naive string search (§I, §III.A): returns all starting indices `s ≤ t.length` at which `p`
matches a prefix of `t.drop s`, in strictly increasing order. -/
def naiveMatches (p t : List α) : List ℕ :=
  (List.range (t.length + 1)).filter fun s ↦ decide (p <+: t.drop s)

/-- Membership in `naiveMatches p t` is equivalent to `IsMatchPos p t s`. -/
theorem mem_naiveMatches_iff (p t : List α) (s : ℕ) :
    s ∈ naiveMatches p t ↔ IsMatchPos p t s := by
  simp only [naiveMatches, IsMatchPos, List.mem_filter, List.mem_range, decide_eq_true_eq,
    Nat.lt_succ_iff]

/-- Output indices of `naiveMatches` are strictly increasing. -/
theorem pairwise_lt_naiveMatches (p t : List α) : (naiveMatches p t).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

/-- Output indices of `naiveMatches` contain no duplicates. -/
theorem nodup_naiveMatches (p t : List α) : (naiveMatches p t).Nodup :=
  (pairwise_lt_naiveMatches p t).imp (fun h ↦ Nat.ne_of_lt h)

/-- Exact number of character comparisons made when testing left-to-right whether `p` is a prefix of
`u`. -/
def prefixCompareSteps : List α → List α → ℕ
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: ps, b :: us => if a = b then 1 + prefixCompareSteps ps us else 1

@[simp]
theorem prefixCompareSteps_nil_left (u : List α) : prefixCompareSteps [] u = 0 := by
  unfold prefixCompareSteps; rfl

@[simp]
theorem prefixCompareSteps_nil_right (p : List α) : prefixCompareSteps p [] = 0 := by
  cases p <;> unfold prefixCompareSteps <;> rfl

/-- Each prefix comparison performs at most `p.length` character comparisons. -/
theorem prefixCompareSteps_le_left (p u : List α) : prefixCompareSteps p u ≤ p.length := by
  induction p generalizing u with
  | nil => simp
  | cons a ps ih =>
    cases u with
    | nil => simp
    | cons b us =>
      simp only [prefixCompareSteps, List.length_cons]
      split_ifs
      · have := ih us; omega
      · omega

private theorem list_sum_le_length_mul {l : List ℕ} {c : ℕ} (h : ∀ x ∈ l, x ≤ c) :
    l.sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.sum_cons, List.length_cons]
    have h1 : a ≤ c := h a (List.mem_cons_self ..)
    have h2 : as.sum ≤ as.length * c := ih (fun x hx ↦ h x (List.mem_cons_of_mem a hx))
    have hmul : (as.length + 1) * c = as.length * c + c := Nat.succ_mul as.length c
    omega

/-- Total number of character comparisons performed by Naive String Search across all `t.length + 1`
starting offsets. -/
def naiveTotalComparisons (p t : List α) : ℕ :=
  ((List.range (t.length + 1)).map fun s ↦ prefixCompareSteps p (t.drop s)).sum

/-- Upper bound `O(|t| · |p|)` on total character comparisons of Naive String Search (§III.A). -/
theorem naiveTotalComparisons_le (p t : List α) :
    naiveTotalComparisons p t ≤ (t.length + 1) * p.length := by
  unfold naiveTotalComparisons
  have hbound : ∀ x ∈ (List.range (t.length + 1)).map
      (fun s ↦ prefixCompareSteps p (t.drop s)), x ≤ p.length := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨s, _, rfl⟩
    exact prefixCompareSteps_le_left p (t.drop s)
  have hsum := list_sum_le_length_mul hbound
  simpa only [List.length_map, List.length_range] using hsum

private theorem prefixCompareSteps_replicate_mismatch {a b : α} (hab : a ≠ b) (m k : ℕ)
    (hmk : m < k) :
    prefixCompareSteps (List.replicate m a ++ [b]) (List.replicate k a) = m + 1 := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' =>
      rw [List.replicate_zero, List.nil_append, List.replicate_succ]
      unfold prefixCompareSteps
      simp [hab.symm]
  | succ m' ih =>
    cases k with
    | zero => omega
    | succ k' =>
      rw [List.replicate_succ, List.cons_append, List.replicate_succ]
      unfold prefixCompareSteps
      simp only [↓reduceIte]
      have h := ih k' (by omega)
      omega

private theorem sum_map_range_ge_of_forall {n k c : ℕ} (f : ℕ → ℕ) (hkn : k ≤ n)
    (hf : ∀ s < k, c ≤ f s) : k * c ≤ ((List.range n).map f).sum := by
  have hsplit : List.range n = List.range k ++ (List.range (n - k)).map (k + ·) := by
    conv_lhs => rw [show n = k + (n - k) by omega]
    exact List.range_add
  rw [hsplit, List.map_append, List.sum_append]
  have hge : k * c ≤ ((List.range k).map f).sum := by
    clear hsplit hkn
    induction k with
    | zero => simp
    | succ k' ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      have h1 := ih (fun s hs ↦ hf s (Nat.lt_succ_of_lt hs))
      have h2 := hf k' (Nat.lt_succ_self k')
      have hmul : (k' + 1) * c = k' * c + c := Nat.succ_mul k' c
      omega
  omega

/-- Quadratic `Ω(n · m)` worst-case lower bound for Naive String Search on `a^n` vs `a^m b`
(`a ≠ b`, `m ≤ n`), demonstrating why Naive Search degrades on large texts (§III.A). -/
theorem naiveTotalComparisons_worstCase {a b : α} (hab : a ≠ b) {n m : ℕ} (hmn : m ≤ n) :
    (n - m) * (m + 1) ≤
      naiveTotalComparisons (List.replicate m a ++ [b]) (List.replicate n a) := by
  unfold naiveTotalComparisons
  apply sum_map_range_ge_of_forall (k := n - m) (c := m + 1)
  · simp only [List.length_replicate]; omega
  · intro s hs
    rw [List.drop_replicate]
    rw [prefixCompareSteps_replicate_mismatch hab m (n - s) (by omega)]

end NaiveSearch

section KMPBaseline

variable {α : Type*} [DecidableEq α]

/-- Longest Prefix-Suffix (LPS) array of pattern `p` (§III.A, Fig. 1), defined directly via
`Cslib.Algorithms.Lean.KMP.computePrefix`. -/
public abbrev kmpLpsArray (p : Array α) : Array ℕ :=
  Cslib.Algorithms.Lean.KMP.computePrefix p

/-- KMP exact string matching algorithm (§I, §II, §III.A), defined directly via
`Cslib.Algorithms.Lean.KMP.kmpMatchesList`. -/
public abbrev kmpMatches (p t : List α) : List ℕ :=
  Cslib.Algorithms.Lean.KMP.kmpMatchesList p t

/-- Each entry `q` of `kmpLpsArray p` equals the longest proper border length of `p[0..q]`. -/
theorem kmpLpsArray_getElem (p : Array α) (q : ℕ) (hq : q < (kmpLpsArray p).size) :
    (kmpLpsArray p)[q]'hq = borderLen p.toList (q + 1) :=
  getElem_computePrefix p q hq

/-- KMP returns the exact same match list as `naiveMatches`. -/
theorem kmpMatches_eq_naiveMatches (p t : List α) : kmpMatches p t = naiveMatches p t :=
  kmpMatchesList_eq_filter_range p t

/-- Exact specification of KMP matching (`IsMatchPos`). -/
theorem mem_kmpMatches_iff (p t : List α) (s : ℕ) :
    s ∈ kmpMatches p t ↔ IsMatchPos p t s :=
  mem_kmpMatchesList_iff p t s

/-- Pattern `"ABCABCABC"` from Figure 1 of `arXiv:2512.16927` (§III.A, L61–66). -/
@[expose] def fig1Pattern : List Char := "ABCABCABC".toList

/-- Verification of Figure 1 (`arXiv:2512.16927` §III.A, L61–66): the KMP LPS array of
`"ABCABCABC"` is `[0, 0, 0, 1, 2, 3, 4, 5, 6]`, and its longest proper prefix-suffix is
`"ABCABC"`. -/
theorem fig1_kmp_lps_abcabcabc :
    (kmpLpsArray fig1Pattern.toArray).toList = [0, 0, 0, 1, 2, 3, 4, 5, 6] ∧
      fig1Pattern.take (maxBorderLen fig1Pattern) = "ABCABC".toList := by
  have h1 : (kmpLpsArray fig1Pattern.toArray).toList =
      (Array.ofFn (n := fig1Pattern.toArray.size) fun q ↦
        borderLen fig1Pattern.toArray.toList (q.val + 1)).toList := by
    rw [kmpLpsArray, computePrefix_eq_ofFn]
  rw [h1]
  constructor <;> decide

end KMPBaseline

section RabinKarpBaseline

variable {α : Type*}

/-- Exact polynomial evaluation `∑ i, code w[i] * B^(w.length - 1 - i)` used by Rabin–Karp. -/
def polyHashRaw (code : α → ℕ) (base : ℕ) : List α → ℕ
  | [] => 0
  | a :: ws => code a * base ^ ws.length + polyHashRaw code base ws

/-- Modular Rabin–Karp rolling hash value `polyHashRaw code base w % mod` (§II, §III.A). -/
def polyHash (code : α → ℕ) (base mod : ℕ) (w : List α) : ℕ :=
  polyHashRaw code base w % mod

@[simp]
theorem polyHashRaw_nil (code : α → ℕ) (base : ℕ) : polyHashRaw code base [] = 0 := by
  unfold polyHashRaw; rfl

@[simp]
theorem polyHashRaw_cons (code : α → ℕ) (base : ℕ) (a : α) (w : List α) :
    polyHashRaw code base (a :: w) = code a * base ^ w.length + polyHashRaw code base w := by
  conv_lhs => unfold polyHashRaw

/-- Appending one character shifts the raw polynomial hash by `* base + code c`. -/
theorem polyHashRaw_append_singleton (code : α → ℕ) (base : ℕ) (w : List α) (c : α) :
    polyHashRaw code base (w ++ [c]) = polyHashRaw code base w * base + code c := by
  induction w with
  | nil => simp
  | cons a ws ih =>
    simp only [List.cons_append, polyHashRaw_cons, List.length_append, List.length_singleton, ih]
    rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_succ, Nat.add_assoc]

/-- Exact `O(1)` Rabin–Karp rolling-window recurrence relating consecutive length-`m` windows
`w_s = (t.drop s).take m` and `w_{s+1} = (t.drop (s + 1)).take m`. -/
theorem polyHashRaw_rolling_window (code : α → ℕ) (base : ℕ) (t : List α) {s m : ℕ}
    (hsm : s + m < t.length) :
    polyHashRaw code base ((t.drop (s + 1)).take m) + code (t[s]'(by omega)) * base ^ m =
      polyHashRaw code base ((t.drop s).take m) * base + code (t[s + m]'hsm) := by
  have hhead : (t.drop s).take (m + 1) =
      t[s]'(by omega) :: (t.drop (s + 1)).take m := by
    rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons]
  have htail : (t.drop s).take (m + 1) =
      (t.drop s).take m ++ [t[s + m]'hsm] := by
    rw [List.take_add_one]
    have hidx : (t.drop s)[m]? = some (t[s + m]'hsm) := by
      rw [List.getElem?_drop, List.getElem?_eq_getElem hsm]
    simp only [hidx, Option.toList_some]
  have hlen : ((t.drop (s + 1)).take m).length = m := by
    simp only [List.length_take, List.length_drop]
    omega
  have h1 := congrArg (polyHashRaw code base) (hhead.symm.trans htail)
  rw [polyHashRaw_cons, hlen, polyHashRaw_append_singleton] at h1
  omega

/-- Modular `O(1)` Rabin–Karp rolling-window congruence modulo `mod`. -/
theorem polyHash_rolling_window (code : α → ℕ) (base mod : ℕ) (t : List α) {s m : ℕ}
    (hsm : s + m < t.length) :
    (polyHash code base mod ((t.drop (s + 1)).take m) +
        code (t[s]'(by omega)) * base ^ m) % mod =
      (polyHash code base mod ((t.drop s).take m) * base +
        code (t[s + m]'hsm)) % mod := by
  unfold polyHash
  have hraw := polyHashRaw_rolling_window code base t hsm
  have hl :
      (polyHashRaw code base ((t.drop (s + 1)).take m) % mod +
          code (t[s]'(by omega)) * base ^ m) % mod =
        (polyHashRaw code base ((t.drop (s + 1)).take m) +
          code (t[s]'(by omega)) * base ^ m) % mod := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hr :
      (polyHashRaw code base ((t.drop s).take m) % mod * base +
          code (t[s + m]'hsm)) % mod =
        (polyHashRaw code base ((t.drop s).take m) * base +
          code (t[s + m]'hsm)) % mod := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  rw [hl, hr, hraw]

/-- Zero false negatives: every true match position has matching Rabin–Karp hash value. -/
theorem polyHash_eq_of_isMatchPos (code : α → ℕ) (base mod : ℕ) {p t : List α} {s : ℕ}
    (h : IsMatchPos p t s) :
    polyHash code base mod ((t.drop s).take p.length) = polyHash code base mod p := by
  rw [isMatchPos_iff_take_eq] at h
  rw [h.2]

/-- Rabin–Karp pattern matching with hash filter followed by exact window verification (§II,
§III.A). -/
def rabinKarpMatches [DecidableEq α] (code : α → ℕ) (base mod : ℕ) (p t : List α) : List ℕ :=
  let hp := polyHash code base mod p
  (List.range (t.length + 1)).filter fun s ↦
    decide (s + p.length ≤ t.length) &&
      decide (polyHash code base mod ((t.drop s).take p.length) = hp) &&
      decide ((t.drop s).take p.length = p)

/-- Verified Rabin–Karp returns the exact same match list as `naiveMatches`. -/
theorem rabinKarpMatches_eq_naiveMatches [DecidableEq α] (code : α → ℕ) (base mod : ℕ)
    (p t : List α) : rabinKarpMatches code base mod p t = naiveMatches p t := by
  unfold rabinKarpMatches naiveMatches
  apply List.filter_congr
  intro s hs
  rw [List.mem_range] at hs
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hle, _⟩, htake⟩
    exact (isMatchPos_iff_take_eq.mpr ⟨hle, htake⟩).2
  · intro hpref
    have hm : IsMatchPos p t s := ⟨Nat.lt_succ_iff.mp hs, hpref⟩
    have ht := isMatchPos_iff_take_eq.mp hm
    exact ⟨⟨ht.1, by rw [ht.2]⟩, ht.2⟩

/-- Exact specification of verified Rabin–Karp matching. -/
theorem mem_rabinKarpMatches_iff [DecidableEq α] (code : α → ℕ) (base mod : ℕ)
    (p t : List α) (s : ℕ) :
    s ∈ rabinKarpMatches code base mod p t ↔ IsMatchPos p t s := by
  rw [rabinKarpMatches_eq_naiveMatches, mem_naiveMatches_iff]

/-- Susceptibility of unverified Rabin–Karp hashes to spurious collisions ("false positives",
§II L38 and §III.A L53): for every positive modulus `mod`, there exist distinct pattern and text
windows with identical rolling hash value that do not match. -/
theorem exists_rabinKarp_spurious_hit (base : ℕ) {mod : ℕ} (hmod : 0 < mod) :
    ∃ (p t : List ℕ),
      p.length = t.length ∧
      polyHash id base mod ((t.drop 0).take p.length) = polyHash id base mod p ∧
      ¬ IsMatchPos p t 0 := by
  refine ⟨[0], [mod], rfl, ?_, ?_⟩
  · unfold polyHash
    simp only [List.drop_zero, List.length_singleton, List.take_succ_cons, List.take_zero,
      polyHashRaw_cons, polyHashRaw_nil, id_eq, List.length_nil, Nat.pow_zero, Nat.mul_one,
      Nat.add_zero, Nat.zero_mod, Nat.mod_self]
  · intro h
    have ht := (isMatchPos_iff_take_eq.mp h).2
    simp only [List.drop_zero, List.length_singleton, List.take_succ_cons, List.take_zero,
      List.cons.injEq, and_true] at ht
    omega

end RabinKarpBaseline

section BoyerMooreBaseline

variable {α : Type*} [DecidableEq α]

/-- Right-to-left scan of pattern `p` against text `t` at alignment `s`, returning `some j` for the
rightmost mismatch index `j < p.length` or `none` if all positions match. -/
def mismatchIndexAux (p t : List α) (s : ℕ) : ℕ → Option ℕ
  | 0 => none
  | k + 1 =>
    if p[k]? = t[s + k]? then mismatchIndexAux p t s k else some k

/-- Rightmost mismatch index between `p` and `t` at alignment `s` (Boyer–Moore right-to-left scan,
§III.A Fig. 2). -/
def mismatchIndex (p t : List α) (s : ℕ) : Option ℕ :=
  mismatchIndexAux p t s p.length

private theorem mismatchIndexAux_eq_none_iff (p t : List α) (s k : ℕ) :
    mismatchIndexAux p t s k = none ↔ ∀ j < k, p[j]? = t[s + j]? := by
  induction k with
  | zero => simp [mismatchIndexAux]
  | succ k' ih =>
    simp only [mismatchIndexAux]
    split_ifs with h
    · rw [ih]
      constructor
      · intro hall j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact hall j hlt
        · exact h
      · intro hall j hj
        exact hall j (Nat.lt_succ_of_lt hj)
    · constructor
      · intro hcontra; cases hcontra
      · intro hall; exact absurd (hall k' (Nat.lt_succ_self k')) h

private theorem mismatchIndexAux_eq_some_iff (p t : List α) (s k j : ℕ) :
    mismatchIndexAux p t s k = some j → j < k ∧ p[j]? ≠ t[s + j]? := by
  induction k with
  | zero => intro h; cases h
  | succ k' ih =>
    simp only [mismatchIndexAux]
    split_ifs with h
    · intro hsome
      have ⟨h1, h2⟩ := ih hsome
      exact ⟨Nat.lt_succ_of_lt h1, h2⟩
    · intro hsome
      rcases Option.some.inj hsome with rfl
      exact ⟨Nat.lt_succ_self k', h⟩

/-- When `s + p.length ≤ t.length`, `mismatchIndex p t s = none` iff `IsMatchPos p t s`. -/
theorem mismatchIndex_eq_none_iff {p t : List α} {s : ℕ} (hle : s + p.length ≤ t.length) :
    mismatchIndex p t s = none ↔ IsMatchPos p t s := by
  rw [mismatchIndex, mismatchIndexAux_eq_none_iff, isMatchPos_iff_getElem?]
  exact ⟨fun h ↦ ⟨hle, h⟩, fun h ↦ h.2⟩

/-- Rightmost occurrence of character `c` in `p` strictly before index `j`, or `none` if absent. -/
def lastOccBefore (p : List α) (c : α) : ℕ → Option ℕ
  | 0 => none
  | k + 1 => if p[k]? = some c then some k else lastOccBefore p c k

private theorem lastOccBefore_eq_some (p : List α) (c : α) {j k : ℕ}
    (h : lastOccBefore p c j = some k) :
    k < j ∧ p[k]? = some c ∧ ∀ r, k < r → r < j → p[r]? ≠ some c := by
  induction j with
  | zero => cases h
  | succ j' ih =>
    simp only [lastOccBefore] at h
    split_ifs at h with heq
    · rcases Option.some.inj h with rfl
      exact ⟨Nat.lt_succ_self j', heq, fun r hr1 hr2 ↦ by omega⟩
    · obtain ⟨h1, h2, h3⟩ := ih h
      refine ⟨Nat.lt_succ_of_lt h1, h2, fun r hr1 hr2 ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr2 with hlt | rfl
      · exact h3 r hr1 hlt
      · exact heq

private theorem lastOccBefore_eq_none (p : List α) (c : α) {j : ℕ}
    (h : lastOccBefore p c j = none) :
    ∀ r < j, p[r]? ≠ some c := by
  induction j with
  | zero => intro r hr; omega
  | succ j' ih =>
    simp only [lastOccBefore] at h
    split_ifs at h with heq
    intro r hr
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
    · exact ih h r hlt
    · exact heq

/-- Boyer–Moore bad-character shift distance upon mismatching text character `c` at pattern index
`j` (§III.A, Fig. 2). -/
def badCharShift (p : List α) (c : α) (j : ℕ) : ℕ :=
  match lastOccBefore p c j with
  | some k => j - k
  | none => j + 1

/-- Every Boyer–Moore bad-character shift advances by at least `1`. -/
theorem badCharShift_pos (p : List α) (c : α) (j : ℕ) : 0 < badCharShift p c j := by
  unfold badCharShift
  cases h : lastOccBefore p c j with
  | none => simp
  | some k =>
    have hk := (lastOccBefore_eq_some p c h).1
    simp only
    omega

/-- Soundness of the Boyer–Moore bad-character rule (§III.A, Fig. 2): for any pattern index
`j < p.length` aligned with text character `c = t[s + j]`, no occurrence of `p` can start strictly
between `s` and `s + badCharShift p c j`. -/
theorem not_isMatchPos_of_badCharShift {p t : List α} {s j : ℕ}
    (hle : s + p.length ≤ t.length) (hj : j < p.length)
    {s' : ℕ} (hs1 : s < s')
    (hs2 : s' < s + badCharShift p (t[s + j]'(by omega)) j) :
    ¬ IsMatchPos p t s' := by
  intro hmatch
  have hge := isMatchPos_iff_getElem?.mp hmatch
  set c := t[s + j]'(by omega)
  have hsub : s' ≤ s + j := by
    by_contra hgt
    push Not at hgt
    unfold badCharShift at hs2
    cases h : lastOccBefore p c j with
    | none => simp only [h] at hs2; omega
    | some k => simp only [h] at hs2; omega
  set r := s + j - s'
  have hrlt : r < j := by omega
  have hrp : r < p.length := Nat.lt_trans hrlt hj
  have hpr : p[r]? = some c := by
    have hEq := hge.2 r hrp
    have hidx : s' + r = s + j := by omega
    rw [hEq, hidx, List.getElem?_eq_getElem (by omega)]
  unfold badCharShift at hs2
  cases h : lastOccBefore p c j with
  | none =>
    exact lastOccBefore_eq_none p c h r hrlt hpr
  | some k =>
    simp only [h] at hs2
    have hlt_kr : k < r := by omega
    exact (lastOccBefore_eq_some p c h).2.2 r hlt_kr hrlt hpr

private def boyerMooreLoop (p t : List α) (s : ℕ) : List ℕ :=
  if s + p.length ≤ t.length then
    match mismatchIndex p t s with
    | none => s :: boyerMooreLoop p t (s + 1)
    | some j =>
      match t[s + j]? with
      | some c => boyerMooreLoop p t (s + badCharShift p c j)
      | none => boyerMooreLoop p t (s + 1)
  else []
termination_by t.length + 1 - s
decreasing_by
  · omega
  · have hpos := badCharShift_pos p c j; omega
  · omega

private theorem boyerMooreLoop_spec (p t : List α) (s : ℕ) :
    (∀ i, i ∈ boyerMooreLoop p t s ↔ s ≤ i ∧ IsMatchPos p t i) ∧
      (boyerMooreLoop p t s).Pairwise (· < ·) := by
  induction hn : t.length + 1 - s using Nat.strong_induction_on generalizing s with
  | ind d ih =>
    unfold boyerMooreLoop
    split_ifs with hle
    · cases hm : mismatchIndex p t s with
      | none =>
        have hmatch : IsMatchPos p t s := (mismatchIndex_eq_none_iff hle).mp hm
        have hrec := ih (t.length + 1 - (s + 1)) (by omega) (s + 1) rfl
        refine ⟨fun i ↦ ?_, ?_⟩
        · simp only [List.mem_cons, hrec.1]
          constructor
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨le_rfl, hmatch⟩
            · exact ⟨by omega, h2⟩
          · rintro ⟨h1, h2⟩
            rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr ⟨by omega, h2⟩
        · refine List.pairwise_cons.mpr ⟨fun i hi ↦ ?_, hrec.2⟩
          have := (hrec.1 i).mp hi
          omega
      | some j =>
        have hmis := mismatchIndexAux_eq_some_iff p t s p.length j hm
        have hj : j < p.length := hmis.1
        have hget : t[s + j]? = some (t[s + j]'(by omega)) :=
          List.getElem?_eq_getElem (by omega)
        simp only [hget]
        set shift := badCharShift p (t[s + j]'(by omega)) j
        have hpos : 0 < shift := badCharShift_pos p _ j
        have hrec := ih (t.length + 1 - (s + shift)) (by omega) (s + shift) rfl
        refine ⟨fun i ↦ ?_, hrec.2⟩
        rw [hrec.1]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩
          by_cases hlt : i < s + shift
          · rcases Nat.eq_or_lt_of_le h1 with rfl | hgt
            · exact absurd ((mismatchIndex_eq_none_iff hle).mpr h2) (by rw [hm]; simp)
            · exact absurd h2 (not_isMatchPos_of_badCharShift hle hj hgt hlt)
          · exact ⟨by omega, h2⟩
    · refine ⟨fun i ↦ ?_, List.Pairwise.nil⟩
      simp only [List.not_mem_nil, false_iff, not_and]
      intro hsi hmatch
      have h1 := (isMatchPos_iff_getElem?.mp hmatch).1
      omega

/-- Boyer–Moore pattern matching algorithm with the bad-character shift heuristic (§I, §II, §III.A,
Fig. 2). -/
def boyerMooreMatches (p t : List α) : List ℕ :=
  if p.isEmpty then List.range (t.length + 1) else boyerMooreLoop p t 0

/-- Exact specification of Boyer–Moore matching (`IsMatchPos`). -/
theorem mem_boyerMooreMatches_iff (p t : List α) (s : ℕ) :
    s ∈ boyerMooreMatches p t ↔ IsMatchPos p t s := by
  unfold boyerMooreMatches
  split_ifs with hp
  · have hnil : p = [] := List.isEmpty_iff.mp hp
    subst hnil
    simp [IsMatchPos, Nat.lt_succ_iff]
  · simpa using (boyerMooreLoop_spec p t 0).1 s

/-- Output indices of `boyerMooreMatches` are strictly increasing. -/
theorem pairwise_lt_boyerMooreMatches (p t : List α) :
    (boyerMooreMatches p t).Pairwise (· < ·) := by
  unfold boyerMooreMatches
  split_ifs
  · exact List.pairwise_lt_range
  · exact (boyerMooreLoop_spec p t 0).2

/-- Boyer–Moore returns the exact same match list as `naiveMatches`. -/
theorem boyerMooreMatches_eq_naiveMatches (p t : List α) :
    boyerMooreMatches p t = naiveMatches p t :=
  eq_of_pairwise_lt_of_mem_iff
    (pairwise_lt_boyerMooreMatches p t)
    (pairwise_lt_naiveMatches p t)
    (fun s ↦ (mem_boyerMooreMatches_iff p t s).trans (mem_naiveMatches_iff p t s).symm)

end BoyerMooreBaseline

section MultiPatternBaseline

variable {α : Type*} [DecidableEq α]

/-- Multi-pattern Aho–Corasick baseline search (§II, ref. [11]), directly recalling
`Cslib.Algorithms.Lean.AhoCorasick.search`. -/
public abbrev ahoCorasickSearch (P : List (List α)) (t : List α) : List (ℕ × List α) :=
  Cslib.Algorithms.Lean.AhoCorasick.search P t

/-- Exact occurrence characterization for `ahoCorasickSearch`. -/
theorem mem_ahoCorasickSearch_iff (P : List (List α)) (t : List α) (i : ℕ) (y : List α) :
    (i, y) ∈ ahoCorasickSearch P t ↔ Cslib.Algorithms.Lean.AhoCorasick.IsOccurrence P t i y :=
  Cslib.Algorithms.Lean.AhoCorasick.mem_search_iff

/-- Single-pattern Aho–Corasick reduces directly to KMP matching (`kmpMatches`). -/
theorem ahoCorasickSearch_singleton {p : List α} (hp : p ≠ []) (t : List α) :
    ahoCorasickSearch [p] t = (kmpMatches p t).map fun s ↦ (s + p.length, p) :=
  Cslib.Algorithms.Lean.AhoCorasick.search_singleton hp t

end MultiPatternBaseline

end Papers.arxiv_2512_16927
