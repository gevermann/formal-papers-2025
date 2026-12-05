module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Krapivensky, "glass: ordered set
   data structure for client-side order books", arXiv:2506.13991,
   https://arxiv.org/abs/2506.13991. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_13991.BitOps
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trie Key Prefixes, Exact Capacity Upper Bound, and Binary-Search Inverse

Formalization of Section 4.4 (`main.tex:364-399`) and the 16-bit/32-bit capacity tables
(`main.tex:403-438, 1085`) of Viktor Krapivensky, *"glass: ordered set data structure for
client-side order books"* (`arXiv:2506.13991`).

## Main definitions

* `Papers.arxiv_2506_13991.rootBits`, `Papers.arxiv_2506_13991.keyPrefix`: root bit width
  `r` and depth-`d` key prefix in `C`-bit chunks.
* `Papers.arxiv_2506_13991.levelBound`, `Papers.arxiv_2506_13991.capacityBound`: the
  level-by-level node upper bound `M_i` and total capacity upper bound `∑_{i=0}^{L-1} M_i`.
* `Papers.arxiv_2506_13991.levelNodes`, `Papers.arxiv_2506_13991.totalInternalNodes`: exact
  number of internal nodes in a trie storing a finite set of `K`-bit keys.
* `Papers.arxiv_2506_13991.bitReverse`: `K`-bit reversal used to prove exact sharpness of the
  capacity bound.
* `Papers.arxiv_2506_13991.maxSizeForCapacity`: binary-search inverse computing the maximum
  guaranteed tree size for a given node capacity (`main.tex:396-398`).

## Main results

* `Papers.arxiv_2506_13991.levelNodes_card_le_levelBound`,
  `Papers.arxiv_2506_13991.totalInternalNodes_le_capacityBound`: the capacity upper bound holds
  for every finite set of `K`-bit keys.
* `Papers.arxiv_2506_13991.capacityBound_tight`: exact sharpness for every `K ≥ 1`, `C ≥ 1`,
  and `S ≤ 2 ^ K`.
* `Papers.arxiv_2506_13991.maxSizeForCapacity_spec`: exact binary-search inverse property.
* `Papers.arxiv_2506_13991.paper_capacity_table_verified`: exact verification of all entries in
  the `C = 5, K = 50` 16-bit/32-bit table (`main.tex:403-438`) and 16-bit maximum size
  (`9211` for `2^16 - 2 = 65534`, `9210` for `2^16 - 3 = 65533`; `main.tex:1085`).
-/

public section

namespace Papers.arxiv_2506_13991

section KeyPrefixes

/-- Number of bits `r` used to discriminate children of the root node (`main.tex:370-375`):
`r = K mod C` if `K mod C ≠ 0`, and `r = C` otherwise. -/
@[expose]
def rootBits (K C : ℕ) : ℕ :=
  if K % C ≠ 0 then K % C else C

/-- `1 ≤ rootBits K C ≤ C` whenever `C > 0`. -/
theorem rootBits_bounds {K C : ℕ} (hC : 0 < C) : 1 ≤ rootBits K C ∧ rootBits K C ≤ C := by
  unfold rootBits
  split_ifs with h
  · have hlt := Nat.mod_lt K hC
    omega
  · omega

/-- Exact bit-budget identity `rootBits K C + (trieHeight K C - 1) * C = K` for `K ≥ 1, C ≥ 1`. -/
theorem rootBits_add_mul_eq {K C : ℕ} (hK : 0 < K) (hC : 0 < C) :
    rootBits K C + (trieHeight K C - 1) * C = K := by
  have hLpos := trieHeight_pos hK hC
  have hle := le_mul_trieHeight (K := K) hC
  have hlt := mul_trieHeight_lt hK hC
  have hmul : C * trieHeight K C = (trieHeight K C - 1) * C + C := by
    have : trieHeight K C = (trieHeight K C - 1) + 1 := by omega
    conv_lhs => rw [this]
    ring
  set r := K - (trieHeight K C - 1) * C
  have hr_bounds : 1 ≤ r ∧ r ≤ C := by omega
  have hKeq : K = r + C * (trieHeight K C - 1) := by
    rw [Nat.mul_comm]
    omega
  have hmod : K % C = r % C := by
    rw [hKeq, Nat.add_mul_mod_self_left]
  unfold rootBits
  split_ifs with h
  · have hr_lt : r < C := by
      by_contra hge
      have hreq : r = C := by omega
      rw [hreq, Nat.mod_self] at hmod
      exact h hmod
    rw [hmod, Nat.mod_eq_of_lt hr_lt]
    omega
  · push Not at h
    have hr_eq : r = C := by
      by_contra hne
      have hr_lt : r < C := by omega
      rw [Nat.mod_eq_of_lt hr_lt] at hmod
      omega
    omega

/-- The depth-`d` prefix of a `K`-bit key `k` in `C`-bit chunks (`0 ≤ d ≤ trieHeight K C`):
`k / 2 ^ (C * (L - d))`. At `d = 0` this is `0` (root); at `d = L` this is `k` (post-leaf). -/
@[expose]
def keyPrefix (K C k d : ℕ) : ℕ :=
  k / 2 ^ (C * (trieHeight K C - d))

/-- At depth `0`, every `K`-bit key (`k < 2 ^ K`) maps to the unique root prefix `0`. -/
theorem keyPrefix_zero {K C k : ℕ} (hC : 0 < C) (hk : k < 2 ^ K) :
    keyPrefix K C k 0 = 0 := by
  unfold keyPrefix
  rw [Nat.sub_zero]
  apply Nat.div_eq_of_lt
  exact lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) (le_mul_trieHeight hC))

/-- At depth `L = trieHeight K C`, `keyPrefix` equals the full key `k`. -/
theorem keyPrefix_height (K C k : ℕ) : keyPrefix K C k (trieHeight K C) = k := by
  simp [keyPrefix]

/-- One-step prefix recurrence: `keyPrefix K C k (d + 1) = keyPrefix K C k d * 2 ^ C + chunk d`. -/
theorem keyPrefix_succ {K C k d : ℕ} (hd : d < trieHeight K C) :
    keyPrefix K C k (d + 1) = keyPrefix K C k d * 2 ^ C + keyChunk K C k d := by
  exact (div_add_keyChunk hd).symm

/-- Parent prefix from child prefix: `keyPrefix K C k (d + 1) / 2 ^ C = keyPrefix K C k d`. -/
theorem keyPrefix_succ_div {K C k d : ℕ} (hd : d < trieHeight K C) :
    keyPrefix K C k (d + 1) / 2 ^ C = keyPrefix K C k d := by
  rw [keyPrefix_succ hd, Nat.mul_comm, Nat.mul_add_div (by positivity),
    Nat.div_eq_of_lt keyChunk_lt, Nat.add_zero]

/-- For `1 ≤ d ≤ trieHeight K C` and `k < 2 ^ K`, `keyPrefix K C k d < 2 ^ (r + (d - 1) * C)`. -/
theorem keyPrefix_lt {K C k d : ℕ} (hK : 0 < K) (hC : 0 < C) (hd1 : 1 ≤ d)
    (hdL : d ≤ trieHeight K C) (hk : k < 2 ^ K) :
    keyPrefix K C k d < 2 ^ (rootBits K C + (d - 1) * C) := by
  unfold keyPrefix
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add]
  have hexp : rootBits K C + (d - 1) * C + C * (trieHeight K C - d) = K := by
    have htot := rootBits_add_mul_eq hK hC
    have hmul : (d - 1) * C + C * (trieHeight K C - d) = (trieHeight K C - 1) * C := by
      have h1 : (d - 1) + (trieHeight K C - d) = trieHeight K C - 1 := by omega
      calc
        (d - 1) * C + C * (trieHeight K C - d)
            = ((d - 1) + (trieHeight K C - d)) * C := by ring
        _ = (trieHeight K C - 1) * C := by rw [h1]
    omega
  rwa [hexp]

end KeyPrefixes

section CapacityBound

/-- Upper bound `M_i` on the number of trie nodes at level `i` for size `S` (`main.tex:384-389`). -/
@[expose]
def levelBound (K C S : ℕ) : ℕ → ℕ
  | 0 => min S 1
  | 1 => min S (2 ^ rootBits K C)
  | i + 2 => min S (2 ^ C * levelBound K C S (i + 1))

/-- Total upper bound `∑_{i=0}^{L-1} M_i` on internal trie nodes for size `S` (`main.tex:393`). -/
@[expose]
def capacityBound (K C S : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (trieHeight K C), levelBound K C S i

/-- Closed form for `levelBound`: for all `i ≥ 1`, `M_i = min S (2 ^ (r + (i - 1) * C))`. -/
theorem levelBound_eq_min_pow {K C S i : ℕ} (hi : 1 ≤ i) :
    levelBound K C S i = min S (2 ^ (rootBits K C + (i - 1) * C)) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  clear hi
  induction j with
  | zero =>
    simp [levelBound]
  | succ j ih =>
    simp only [Nat.add_sub_cancel] at ih ⊢
    change min S (2 ^ C * levelBound K C S (j + 1)) = min S (2 ^ (rootBits K C + (j + 1) * C))
    rw [ih]
    have hexp : 2 ^ C * 2 ^ (rootBits K C + j * C) = 2 ^ (rootBits K C + (j + 1) * C) := by
      rw [← Nat.pow_add]
      congr 1
      ring
    by_cases hle : S ≤ 2 ^ (rootBits K C + j * C)
    · rw [min_eq_left hle]
      have h1 : S ≤ 2 ^ C * S := Nat.le_mul_of_pos_left S (by positivity)
      have h2 : S ≤ 2 ^ (rootBits K C + (j + 1) * C) := by
        rw [← hexp]
        exact le_trans hle (Nat.le_mul_of_pos_left _ (by positivity))
      rw [min_eq_left h1, min_eq_left h2]
    · have hlt : 2 ^ (rootBits K C + j * C) ≤ S := by omega
      rw [min_eq_right hlt, hexp]

/-- `levelBound K C S i` is monotone in `S`. -/
theorem levelBound_mono (K C i : ℕ) {S₁ S₂ : ℕ} (h : S₁ ≤ S₂) :
    levelBound K C S₁ i ≤ levelBound K C S₂ i := by
  cases i with
  | zero => exact min_le_min h (le_refl 1)
  | succ j =>
    rw [levelBound_eq_min_pow (Nat.succ_pos j), levelBound_eq_min_pow (Nat.succ_pos j)]
    exact min_le_min h (le_refl _)

/-- `capacityBound K C S` is monotone in `S`. -/
theorem capacityBound_mono (K C : ℕ) {S₁ S₂ : ℕ} (h : S₁ ≤ S₂) :
    capacityBound K C S₁ ≤ capacityBound K C S₂ := by
  unfold capacityBound
  exact Finset.sum_le_sum (fun i _ ↦ levelBound_mono K C i h)

/-- Number of active trie nodes at level `i` for a finite key set `keys`. -/
@[expose]
def levelNodes (K C : ℕ) (keys : Finset ℕ) (i : ℕ) : Finset ℕ :=
  keys.image (fun k ↦ keyPrefix K C k i)

/-- Total number of internal trie nodes (levels `0, ..., L - 1`) for a finite key set `keys`. -/
@[expose]
def totalInternalNodes (K C : ℕ) (keys : Finset ℕ) : ℕ :=
  ∑ i ∈ Finset.range (trieHeight K C), (levelNodes K C keys i).card

/-- Level-by-level capacity upper bound (`main.tex:377-389`): any set `keys` of `K`-bit keys has at
most `levelBound K C keys.card i` distinct nodes at level `i < trieHeight K C`. -/
theorem levelNodes_card_le_levelBound {K C : ℕ} (hK : 0 < K) (hC : 0 < C)
    (keys : Finset ℕ) (hkeys : ∀ k ∈ keys, k < 2 ^ K) {i : ℕ} (hi : i < trieHeight K C) :
    (levelNodes K C keys i).card ≤ levelBound K C keys.card i := by
  have hle_S : (levelNodes K C keys i).card ≤ keys.card := Finset.card_image_le
  cases i with
  | zero =>
    simp only [levelBound, le_min_iff]
    refine ⟨hle_S, ?_⟩
    have hsub : levelNodes K C keys 0 ⊆ {0} := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      simp [keyPrefix_zero hC (hkeys k hk)]
    exact le_trans (Finset.card_le_card hsub) (by simp)
  | succ j =>
    rw [levelBound_eq_min_pow (Nat.succ_pos j), le_min_iff]
    refine ⟨hle_S, ?_⟩
    have hsub : levelNodes K C keys (j + 1) ⊆ Finset.range (2 ^ (rootBits K C + j * C)) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      rw [Finset.mem_range]
      exact keyPrefix_lt hK hC (Nat.succ_pos j) (le_of_lt hi) (hkeys k hk)
    exact le_trans (Finset.card_le_card hsub) (by simp)

/-- Main upper-bound theorem (`main.tex:391-394`): the total number of internal nodes in a trie
storing `keys` is bounded above by `capacityBound K C keys.card`. -/
theorem totalInternalNodes_le_capacityBound {K C : ℕ} (hK : 0 < K) (hC : 0 < C)
    (keys : Finset ℕ) (hkeys : ∀ k ∈ keys, k < 2 ^ K) :
    totalInternalNodes K C keys ≤ capacityBound K C keys.card := by
  unfold totalInternalNodes capacityBound
  exact Finset.sum_le_sum (fun i hi ↦
    levelNodes_card_le_levelBound hK hC keys hkeys (Finset.mem_range.mp hi))

/-- `K`-bit reversal of `n : ℕ`: reverses the `K` least significant bits of `n`. -/
def bitReverse (K n : ℕ) : ℕ :=
  match K with
  | 0 => 0
  | K' + 1 => (n % 2) * 2 ^ K' + bitReverse K' (n / 2)

/-- `bitReverse K n < 2 ^ K` for all `K, n`. -/
theorem bitReverse_lt (K n : ℕ) : bitReverse K n < 2 ^ K := by
  induction K generalizing n with
  | zero => simp [bitReverse]
  | succ K' ih =>
    simp only [bitReverse]
    have hrec := ih (n / 2)
    have hmod : n % 2 ≤ 1 := by omega
    have hpow : 2 ^ (K' + 1) = 2 ^ K' + 2 ^ K' := by
      rw [Nat.pow_succ]
      ring
    have hmul : n % 2 * 2 ^ K' ≤ 2 ^ K' := by
      cases hn : n % 2 with
      | zero => simp
      | succ m =>
        have hm : m = 0 := by omega
        subst hm
        simp
    omega

/-- Top `m` bits of `bitReverse K n` equal `bitReverse m n` for `m ≤ K`. -/
theorem bitReverse_div_pow {K m : ℕ} (hm : m ≤ K) (n : ℕ) :
    bitReverse K n / 2 ^ (K - m) = bitReverse m n := by
  induction m generalizing K n with
  | zero =>
    simp only [Nat.sub_zero, bitReverse]
    exact Nat.div_eq_of_lt (bitReverse_lt K n)
  | succ m' ih =>
    cases K with
    | zero => omega
    | succ K' =>
      have hm' : m' ≤ K' := by omega
      have hsub : K' + 1 - (m' + 1) = K' - m' := by omega
      rw [hsub]
      simp only [bitReverse]
      have hpow : 2 ^ K' = 2 ^ (K' - m') * 2 ^ m' := by
        rw [← Nat.pow_add, Nat.sub_add_cancel hm']
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm (n % 2), Nat.mul_assoc]
      rw [Nat.mul_add_div (by positivity), ih hm' (n / 2)]

/-- `bitReverse K` only depends on `n mod 2 ^ K`. -/
theorem bitReverse_mod (K n : ℕ) : bitReverse K (n % 2 ^ K) = bitReverse K n := by
  induction K generalizing n with
  | zero => rfl
  | succ K' ih =>
    simp only [bitReverse]
    have h1 : n % 2 ^ (K' + 1) % 2 = n % 2 := by
      have hdvd : 2 ∣ 2 ^ (K' + 1) := dvd_pow_self 2 (Nat.succ_ne_zero K')
      exact Nat.mod_mod_of_dvd n hdvd
    have h2 : n % 2 ^ (K' + 1) / 2 = (n / 2) % 2 ^ K' := by
      rw [Nat.pow_succ', Nat.mod_mul_right_div_self]
    rw [h1, h2, ih (n / 2)]

/-- `bitReverse K` is injective on `[0, 2 ^ K)`. -/
theorem bitReverse_injOn (K : ℕ) {a b : ℕ} (ha : a < 2 ^ K) (hb : b < 2 ^ K)
    (heq : bitReverse K a = bitReverse K b) : a = b := by
  induction K generalizing a b with
  | zero => omega
  | succ K' ih =>
    simp only [bitReverse] at heq
    have hra := bitReverse_lt K' (a / 2)
    have hrb := bitReverse_lt K' (b / 2)
    have hmod : a % 2 = b % 2 := by
      have hqa : (a % 2 * 2 ^ K' + bitReverse K' (a / 2)) / 2 ^ K' = a % 2 := by
        rw [Nat.mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hra, Nat.add_zero]
      have hqb : (b % 2 * 2 ^ K' + bitReverse K' (b / 2)) / 2 ^ K' = b % 2 := by
        rw [Nat.mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hrb, Nat.add_zero]
      rw [← hqa, ← hqb, heq]
    have hrec : bitReverse K' (a / 2) = bitReverse K' (b / 2) := by
      rw [hmod] at heq
      omega
    have hpow : 2 ^ (K' + 1) = 2 * 2 ^ K' := by rw [Nat.pow_succ, Nat.mul_comm]
    have hdiv : a / 2 = b / 2 := ih (by omega) (by omega) hrec
    omega

/-- Sharpness / tightness theorem: for every `K ≥ 1`, `C ≥ 1`, and `S ≤ 2 ^ K`, there exists a set
of `S` distinct `K`-bit keys whose trie attains exact equality at every level and in total
(`totalInternalNodes = capacityBound K C S`). -/
theorem capacityBound_tight {K C S : ℕ} (hK : 0 < K) (hC : 0 < C) (hS : S ≤ 2 ^ K) :
    ∃ keys : Finset ℕ, keys.card = S ∧ (∀ k ∈ keys, k < 2 ^ K) ∧
      (∀ i < trieHeight K C, (levelNodes K C keys i).card = levelBound K C S i) ∧
      totalInternalNodes K C keys = capacityBound K C S := by
  let keys := (Finset.range S).image (bitReverse K)
  have hcard : keys.card = S := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range S
    · intro a ha b hb heq
      rw [Finset.mem_coe, Finset.mem_range] at ha hb
      exact bitReverse_injOn K (lt_of_lt_of_le ha hS) (lt_of_lt_of_le hb hS) heq
  have hbound : ∀ k ∈ keys, k < 2 ^ K := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨j, _, rfl⟩
    exact bitReverse_lt K j
  have hlevel : ∀ i < trieHeight K C, (levelNodes K C keys i).card = levelBound K C S i := by
    intro i hi
    cases i with
    | zero =>
      simp only [levelBound]
      cases S with
      | zero => simp [keys, levelNodes]
      | succ S' =>
        have hEq : levelNodes K C keys 0 = {0} := by
          ext x
          simp only [levelNodes, Finset.mem_image, Finset.mem_singleton]
          constructor
          · rintro ⟨k, hk, rfl⟩
            exact keyPrefix_zero hC (hbound k hk)
          · rintro rfl
            refine ⟨bitReverse K 0, Finset.mem_image.mpr ⟨0, by simp, rfl⟩, ?_⟩
            exact keyPrefix_zero hC (bitReverse_lt K 0)
        rw [hEq, Finset.card_singleton]
        exact (min_eq_right (Nat.succ_pos S')).symm
    | succ j =>
      rw [levelBound_eq_min_pow (Nat.succ_pos j)]
      set m := rootBits K C + j * C
      have hm_le : m ≤ K := by
        have htot := rootBits_add_mul_eq hK hC
        have hj : j ≤ trieHeight K C - 1 := by omega
        have hmul : j * C ≤ (trieHeight K C - 1) * C := Nat.mul_le_mul_right C hj
        omega
      have hsub_eq : K - m = C * (trieHeight K C - (j + 1)) := by
        have htot := rootBits_add_mul_eq hK hC
        have h1 : j * C + C * (trieHeight K C - (j + 1)) = (trieHeight K C - 1) * C := by
          have : j + (trieHeight K C - (j + 1)) = trieHeight K C - 1 := by omega
          calc
            j * C + C * (trieHeight K C - (j + 1))
                = (j + (trieHeight K C - (j + 1))) * C := by ring
            _ = (trieHeight K C - 1) * C := by rw [this]
        omega
      have himg : levelNodes K C keys (j + 1) =
          (Finset.range (min S (2 ^ m))).image (bitReverse m) := by
        ext x
        simp only [levelNodes, keys, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨k, ⟨a, ha, rfl⟩, rfl⟩
          refine ⟨a % 2 ^ m, ?_, ?_⟩
          · rw [lt_min_iff]
            exact ⟨lt_of_le_of_lt (Nat.mod_le a (2 ^ m)) ha, Nat.mod_lt a (by positivity)⟩
          · rw [bitReverse_mod, keyPrefix, ← hsub_eq, bitReverse_div_pow hm_le a]
        · rintro ⟨a, ha, rfl⟩
          rw [lt_min_iff] at ha
          refine ⟨bitReverse K a, ⟨a, ha.1, rfl⟩, ?_⟩
          rw [keyPrefix, ← hsub_eq, bitReverse_div_pow hm_le a]
      rw [himg]
      have hinj : Set.InjOn (bitReverse m) (Finset.range (min S (2 ^ m))) := by
        intro a ha b hb heq
        rw [Finset.mem_coe, Finset.mem_range, lt_min_iff] at ha hb
        exact bitReverse_injOn m ha.2 hb.2 heq
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      simp [m]
  refine ⟨keys, hcard, hbound, hlevel, ?_⟩
  unfold totalInternalNodes capacityBound
  exact Finset.sum_congr rfl (fun i hi ↦ hlevel i (Finset.mem_range.mp hi))

/-- Binary search loop for the inverse computation (`main.tex:396-398`): finds the largest
`s ∈ [lo, hi]` with `capacityBound K C s ≤ cap`, given
`capacityBound K C lo ≤ cap < capacityBound K C (hi + 1)`. -/
def maxSizeSearch (K C cap : ℕ) (lo hi : ℕ) : ℕ :=
  if _ : lo < hi then
    let mid := (lo + hi + 1) / 2
    if capacityBound K C mid ≤ cap then
      maxSizeSearch K C cap mid hi
    else
      maxSizeSearch K C cap lo (mid - 1)
  else
    lo
termination_by hi - lo
decreasing_by all_goals omega

/-- Invariant of `maxSizeSearch`: returns the exact unique `s` with `lo ≤ s ≤ hi` such that
`capacityBound K C s ≤ cap < capacityBound K C (s + 1)`. -/
theorem maxSizeSearch_spec (K C cap lo hi : ℕ) (hle : lo ≤ hi)
    (hlo : capacityBound K C lo ≤ cap) (hhi : cap < capacityBound K C (hi + 1)) :
    lo ≤ maxSizeSearch K C cap lo hi ∧
    maxSizeSearch K C cap lo hi ≤ hi ∧
    capacityBound K C (maxSizeSearch K C cap lo hi) ≤ cap ∧
    cap < capacityBound K C (maxSizeSearch K C cap lo hi + 1) := by
  induction hdiff : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind d ih =>
    unfold maxSizeSearch
    by_cases hlt : lo < hi
    · rw [dite_eq_left hlt]
      set mid := (lo + hi + 1) / 2
      by_cases hmid : capacityBound K C mid ≤ cap
      · rw [ite_eq_left hmid]
        have hres := ih (hi - mid) (by omega) mid hi (by omega) hmid hhi rfl
        exact ⟨by omega, hres.2.1, hres.2.2.1, hres.2.2.2⟩
      · rw [ite_eq_right hmid]
        have hhi' : cap < capacityBound K C (mid - 1 + 1) := by
          have : mid - 1 + 1 = mid := by omega
          rw [this]
          omega
        have hres := ih (mid - 1 - lo) (by omega) lo (mid - 1) (by omega) hlo hhi' rfl
        exact ⟨hres.1, by omega, hres.2.2.1, hres.2.2.2⟩
    · rw [dite_eq_right hlt]
      have heq : lo = hi := by omega
      subst heq
      exact ⟨le_refl _, le_refl _, hlo, hhi⟩

/-- Inverse computation (`main.tex:396-398`): the maximum number of elements guaranteed to fit into
a trie of capacity `cap`, bounded above by `hi`. -/
def maxSizeForCapacity (K C cap hi : ℕ) : ℕ :=
  maxSizeSearch K C cap 0 hi

/-- Exact characterization of `maxSizeForCapacity`: for all `s`,
`capacityBound K C s ≤ cap ↔ s ≤ maxSizeForCapacity K C cap hi`. -/
theorem maxSizeForCapacity_spec {K C cap hi : ℕ}
    (hhi : cap < capacityBound K C (hi + 1)) (s : ℕ) :
    capacityBound K C s ≤ cap ↔ s ≤ maxSizeForCapacity K C cap hi := by
  have h0 : capacityBound K C 0 ≤ cap := by
    have hz : capacityBound K C 0 = 0 := by
      unfold capacityBound
      apply Finset.sum_eq_zero
      intro i _
      cases i with
      | zero => simp [levelBound]
      | succ j => simp [levelBound_eq_min_pow (Nat.succ_pos j)]
    omega
  have hspec := maxSizeSearch_spec K C cap 0 hi (Nat.zero_le hi) h0 hhi
  change _ ∧ _ ∧ capacityBound K C (maxSizeForCapacity K C cap hi) ≤ cap ∧
    cap < capacityBound K C (maxSizeForCapacity K C cap hi + 1) at hspec
  constructor
  · intro hle
    by_contra hgt
    have hsucc : maxSizeForCapacity K C cap hi + 1 ≤ s := by omega
    have hmono := capacityBound_mono K C hsucc
    have hcap : cap < capacityBound K C (maxSizeForCapacity K C cap hi + 1) := hspec.2.2.2
    omega
  · intro hle
    exact le_trans (capacityBound_mono K C hle) hspec.2.2.1

/-- Closed-form evaluation of `capacityBound 50 5 S` (10 levels with `C = 5`, `r = 5`). -/
theorem capacityBound_50_5 (S : ℕ) :
    capacityBound 50 5 S =
      min S 1 + min S 32 + min S 1024 + min S 32768 + min S 1048576 +
      min S 33554432 + min S 1073741824 + min S 34359738368 +
      min S 1099511627776 + min S 35184372088832 := by
  unfold capacityBound
  rw [show trieHeight 50 5 = 10 by decide]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h0 : levelBound 50 5 S 0 = min S 1 := rfl
  have h1 : levelBound 50 5 S 1 = min S 32 := by
    rw [levelBound_eq_min_pow (by decide)]; simp [rootBits]
  have h2 : levelBound 50 5 S 2 = min S 1024 := by
    rw [levelBound_eq_min_pow (by decide)]; simp [rootBits]
  have h3 : levelBound 50 5 S 3 = min S 32768 := by
    rw [levelBound_eq_min_pow (by decide)]; simp [rootBits]
  have h4 : levelBound 50 5 S 4 = min S 1048576 := by
    rw [levelBound_eq_min_pow (by decide)]; simp [rootBits]
  have h5 : levelBound 50 5 S 5 = min S 33554432 := by
    rw [levelBound_eq_min_pow (by decide)]; simp [rootBits]
  have h6 : levelBound 50 5 S 6 = min S 1073741824 := by
    rw [levelBound_eq_min_pow (by decide)]; simp [rootBits]
  have h7 : levelBound 50 5 S 7 = min S 34359738368 := by
    rw [levelBound_eq_min_pow (by decide)]; simp [rootBits]
  have h8 : levelBound 50 5 S 8 = min S 1099511627776 := by
    rw [levelBound_eq_min_pow (by decide)]; simp [rootBits]
  have h9 : levelBound 50 5 S 9 = min S 35184372088832 := by
    rw [levelBound_eq_min_pow (by decide)]; simp [rootBits]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-- Verification of the paper's `C = 5, K = 50` capacity table (`main.tex:403-438`) and 16-bit
maximum size (`main.tex:1085`):
* `S = 900` requires `7233` nodes (`347184` B at 48 B/node, `578640` B at 80 B/node);
* `S = 9000` requires `64057` nodes (`≤ 2^16 - 2`);
* `S = 90000` requires `573825` nodes (`> 2^16 - 2`, N/A for 16-bit);
* `S = 900000` requires `5433825` nodes (`> 2^16 - 2`, N/A for 16-bit);
* For 16-bit max capacity `2^16 - 2 = 65534`, the exact max size is `9211` (`65534` nodes),
  while `9210` uses `65527 ≤ 2^16 - 3` nodes and `9212` requires `65541 > 65534`. -/
theorem paper_capacity_table_verified :
    capacityBound 50 5 900 = 7233 ∧
    capacityBound 50 5 9000 = 64057 ∧
    capacityBound 50 5 90000 = 573825 ∧
    capacityBound 50 5 900000 = 5433825 ∧
    capacityBound 50 5 9210 = 65527 ∧
    capacityBound 50 5 9211 = 2 ^ 16 - 2 ∧
    capacityBound 50 5 9212 = 65541 ∧
    maxSizeForCapacity 50 5 (2 ^ 16 - 2) 10000 = 9211 ∧
    maxSizeForCapacity 50 5 (2 ^ 16 - 3) 10000 = 9210 := by
  have h900 : capacityBound 50 5 900 = 7233 := by rw [capacityBound_50_5]; decide
  have h9000 : capacityBound 50 5 9000 = 64057 := by rw [capacityBound_50_5]; decide
  have h90000 : capacityBound 50 5 90000 = 573825 := by rw [capacityBound_50_5]; decide
  have h900000 : capacityBound 50 5 900000 = 5433825 := by rw [capacityBound_50_5]; decide
  have h9210 : capacityBound 50 5 9210 = 65527 := by rw [capacityBound_50_5]; decide
  have h9211 : capacityBound 50 5 9211 = 2 ^ 16 - 2 := by rw [capacityBound_50_5]; decide
  have h9212 : capacityBound 50 5 9212 = 65541 := by rw [capacityBound_50_5]; decide
  have h10001 : 2 ^ 16 - 2 < capacityBound 50 5 (10000 + 1) := by rw [capacityBound_50_5]; decide
  have h10001' : 2 ^ 16 - 3 < capacityBound 50 5 (10000 + 1) := by omega
  have hmax2 : maxSizeForCapacity 50 5 (2 ^ 16 - 2) 10000 = 9211 := by
    have hle : 9211 ≤ maxSizeForCapacity 50 5 (2 ^ 16 - 2) 10000 :=
      (maxSizeForCapacity_spec h10001 9211).mp (by omega)
    have hlt : ¬ (9212 ≤ maxSizeForCapacity 50 5 (2 ^ 16 - 2) 10000) := by
      rw [← maxSizeForCapacity_spec h10001 9212]
      omega
    omega
  have hmax3 : maxSizeForCapacity 50 5 (2 ^ 16 - 3) 10000 = 9210 := by
    have hle : 9210 ≤ maxSizeForCapacity 50 5 (2 ^ 16 - 3) 10000 :=
      (maxSizeForCapacity_spec h10001' 9210).mp (by omega)
    have hlt : ¬ (9211 ≤ maxSizeForCapacity 50 5 (2 ^ 16 - 3) 10000) := by
      rw [← maxSizeForCapacity_spec h10001' 9211]
      omega
    omega
  exact ⟨h900, h9000, h90000, h900000, h9210, h9211, h9212, hmax2, hmax3⟩

end CapacityBound

end Papers.arxiv_2506_13991
