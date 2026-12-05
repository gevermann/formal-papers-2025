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

public import Papers.arxiv_2511_13014.BlockDecomp
public import Papers.arxiv_2511_13014.KarpRabin
public import Papers.arxiv_2511_13014.LcpReduction
public import Papers.arxiv_2511_13014.ParallelModels
public import Papers.arxiv_2511_13014.PrefixSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log

/-!
# Optimal Constant-Round AMPC Algorithm for All Maximal Palindromes (Corollary 3.7)

Formalizes Corollary 3.7 (`coro:main`) of Solon P. Pissis, *Maximal Palindromes in MPC: Simple
and Optimal* (`arXiv:2511.13014`): for any constant `ε ∈ (0, 1)`, there is a randomized AMPC
algorithm computing all maximal palindromes in `S ∈ Σ^n` in `O(1)` rounds (specifically
`2 ⌈1 / (1 - ε)⌉ + 1` rounds) with `O(n)` total time and memory and `O(n^{1-ε})` memory per
machine, succeeding with high probability (`≥ 1 - n^{-c}`).

The protocol builds the prefix Karp–Rabin fingerprints of `S' = S · S^R` in `2h` AMPC rounds via
`ampcPrefixProduct` over the Karp–Rabin concatenation monoid `KRFingerprint p`, and then in a
single adaptive round runs Manacher + Lemma 3.2 locally on each superblock, answering the `≤ 3`
LCP queries per machine via adaptive power-of-two binary search (`adaptiveLcp`) in `O(log n)`
shared-memory reads.

## Main definitions

* `Papers.arxiv_2511_13014.instMonoidKRFingerprint`: monoid instance on `KRFingerprint p`
  under `KRFingerprint.concat` and `KRFingerprint.empty`.
* `Papers.arxiv_2511_13014.adaptiveLcp`: adaptive `O(log n)`-read binary search computing
  `LCP_{S'}(i, j)` from shared prefix KR fingerprints.
* `Papers.arxiv_2511_13014.ampcMaximalPalindromes`: full concrete `RandomizedAMPCProtocol`.

## Main results

* `Papers.arxiv_2511_13014.ampc_tree_height_bound` and `ampc_log_le_rpow`: explicit
  non-asymptotic bounds `2n ≤ s^h` and `log₂(2n) + 1 ≤ (2/(1-ε) + 2) n^{1-ε}`.
* `Papers.arxiv_2511_13014.eval_adaptiveLcp_eq`: exactness of adaptive binary search under
  dyadic Karp–Rabin collision-freeness.
* `Papers.arxiv_2511_13014.corollary_main_ampc`: **Corollary 3.7 (`coro:main`)**.
-/

public section

namespace Papers.arxiv_2511_13014

open Cslib.Algorithms.Lean.Palindrome

/-! ### Part 1: Monoid Structure on `KRFingerprint` and Analytic Bounds -/

/-- Local monoid instance on `KRFingerprint p` under `KRFingerprint.concat` and
`KRFingerprint.empty p`. -/
local instance instMonoidKRFingerprint (p : ℕ) : Monoid (KRFingerprint p) where
  mul := KRFingerprint.concat
  one := KRFingerprint.empty p
  mul_assoc := KRFingerprint.concat_assoc
  one_mul := KRFingerprint.empty_concat
  mul_one := KRFingerprint.concat_empty

/-- Mapping `KRFingerprint.singleton x` over `w` and taking the monoid product yields
`KRFingerprint.ofList x w`. -/
theorem prod_map_krSingleton {p : ℕ} (x : (ZMod p)ˣ) (w : List ℕ) :
    (w.map (KRFingerprint.singleton x)).prod = KRFingerprint.ofList x w := by
  induction w using List.reverseRecOn with
  | nil =>
    simp
    rfl
  | append_singleton w a ih =>
    rw [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton, ih,
      ← KRFingerprint.ofList_singleton x a]
    exact fact_fastKR_concat x w [a]

/-- Constant `s`-ary tree height `h(ε) := ⌈1 / (1 - ε)⌉` for `ε ∈ (0, 1)`. -/
noncomputable def ampcTreeHeight (ε : ℝ) : ℕ :=
  Nat.ceil (1 / (1 - ε))

/-- For any `ε ∈ (0, 1)` and `n ≥ 1`, letting `ℓ' = mpcBlockLen n ε`, `s = max 2 (2 * ℓ')`, and
`h = ampcTreeHeight ε`, we have `1 ≤ h` and `2 * n ≤ s ^ h`. -/
theorem ampc_tree_height_bound {n : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let ℓ' := mpcBlockLen n ε
    let s := max 2 (2 * ℓ')
    let h := ampcTreeHeight ε
    1 ≤ h ∧ 2 * n ≤ s ^ h := by
  dsimp only
  have hg := ampc_geometry hn hε0 hε1
  set M := mpcMachines n ε
  set ℓ' := mpcBlockLen n ε
  set s := max 2 (2 * ℓ')
  set h := ampcTreeHeight ε
  have h1m_pos : 0 < 1 - ε := by linarith
  have hinv_gt1 : (1 : ℝ) < 1 / (1 - ε) := (one_lt_div h1m_pos).mpr (by linarith)
  have hh_ge : 1 / (1 - ε) ≤ (h : ℝ) := Nat.le_ceil _
  have hh1 : 1 ≤ h := by
    have : (1 : ℝ) < (h : ℝ) := lt_of_lt_of_le hinv_gt1 hh_ge
    have : (1 : ℕ) < h := by exact_mod_cast this
    omega
  refine ⟨hh1, ?_⟩
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  -- Show `(n : ℝ) ^ (1 - ε) ≤ (ℓ' : ℝ)`.
  have hℓ_ge : (n : ℝ) ^ (1 - ε) ≤ (ℓ' : ℝ) := by
    have hMℓ : (n : ℝ) ≤ (M : ℝ) * (ℓ' : ℝ) := by exact_mod_cast hg.2.2.2.2.2.1
    have hM_le : (M : ℝ) ≤ (n : ℝ) ^ ε := hg.2.2.2.1
    have hprod : (n : ℝ) ^ ε * (n : ℝ) ^ (1 - ε) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos, show ε + (1 - ε) = 1 by ring, Real.rpow_one]
    have h1 : (M : ℝ) * (n : ℝ) ^ (1 - ε) ≤ (n : ℝ) ^ ε * (n : ℝ) ^ (1 - ε) :=
      mul_le_mul_of_nonneg_right hM_le (Real.rpow_nonneg hn_pos.le _)
    rw [hprod] at h1
    nlinarith
  have hs_ge : 2 * (n : ℝ) ^ (1 - ε) ≤ (s : ℝ) := by
    have h2ℓ : (2 * ℓ' : ℕ) ≤ s := le_max_right 2 (2 * ℓ')
    have h2ℓ_r : 2 * (ℓ' : ℝ) ≤ (s : ℝ) := by exact_mod_cast h2ℓ
    linarith
  have hpow_ge : (2 : ℝ) * (n : ℝ) ≤ (s : ℝ) ^ h := by
    have h2h : (2 : ℝ) ≤ (2 : ℝ) ^ h := by
      have : (2 : ℕ) ≤ 2 ^ h := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) hh1
      exact_mod_cast this
    have hnh : (n : ℝ) ≤ ((n : ℝ) ^ (1 - ε)) ^ h := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (1 - ε)) h, ← Real.rpow_mul hn_pos.le]
      have hexp : 1 ≤ (1 - ε) * (h : ℝ) := by
        have := (div_le_iff₀ h1m_pos).mp hh_ge
        linarith
      calc
        (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (n : ℝ) ^ ((1 - ε) * (h : ℝ)) := Real.rpow_le_rpow_of_exponent_le hn_r hexp
    calc
      (2 : ℝ) * (n : ℝ) ≤ (2 : ℝ) ^ h * ((n : ℝ) ^ (1 - ε)) ^ h :=
        mul_le_mul h2h hnh (by linarith) (by positivity)
      _ = (2 * (n : ℝ) ^ (1 - ε)) ^ h := (mul_pow _ _ _).symm
      _ ≤ (s : ℝ) ^ h := pow_le_pow_left₀ (by positivity) hs_ge h
  exact_mod_cast hpow_ge

/-- Explicit non-asymptotic logarithmic bound: for any `ε ∈ (0, 1)` and `n ≥ 1`,
`Nat.log 2 (2 * n) + 1 ≤ (2 / (1 - ε) + 2) * n ^ (1 - ε)`. -/
theorem ampc_log_le_rpow {n : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ((Nat.log 2 (2 * n) + 1 : ℕ) : ℝ) ≤ (2 / (1 - ε) + 2) * (n : ℝ) ^ (1 - ε) := by
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h1m_pos : 0 < 1 - ε := by linarith
  have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - ε) := Real.one_le_rpow hn_r h1m_pos.le
  -- Bound `Real.log n ≤ n^{1 - ε} / (1 - ε)` via `Real.log u ≤ u - 1`.
  have hlog_n : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 - ε) / (1 - ε) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 - ε))
    rw [Real.log_rpow hn_pos] at h1
    rw [le_div_iff₀ h1m_pos]
    linarith
  -- Bound `Nat.log 2 (2 * n)` via `2 ^ k ≤ 2 * n`.
  set k := Nat.log 2 (2 * n)
  have h2k_le : (2 : ℝ) ^ k ≤ (2 * n : ℝ) := by
    have : 2 ^ k ≤ 2 * n := Nat.pow_log_le_self 2 (by omega)
    exact_mod_cast this
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hinv : Real.log (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    rw [one_div, Real.log_inv] at hinv
    linarith
  have hk_log : (k : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log (n : ℝ) := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) h2k_le
    rw [Real.log_pow, Real.log_mul (by norm_num) hn_pos.ne'] at h1
    exact h1
  have hk_le : (k : ℝ) ≤ 1 + 2 * Real.log (n : ℝ) := by
    have h1 : (k : ℝ) ≤ 1 + Real.log (n : ℝ) / Real.log 2 := by
      rw [← mul_le_mul_iff_left₀ hlog2_pos]
      calc
        (k : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log (n : ℝ) := hk_log
        _ = (1 + Real.log (n : ℝ) / Real.log 2) * Real.log 2 := by
          rw [add_mul, one_mul, div_mul_cancel₀ _ hlog2_pos.ne']
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_r
    have hdiv : Real.log (n : ℝ) / Real.log 2 ≤ 2 * Real.log (n : ℝ) := by
      rw [div_le_iff₀ hlog2_pos]
      nlinarith
    linarith
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  have h2div : 2 * ((n : ℝ) ^ (1 - ε) / (1 - ε)) = (2 / (1 - ε)) * (n : ℝ) ^ (1 - ε) := by ring
  nlinarith

/-! ### Part 2: Adaptive Power-of-Two Binary Search for LCP Queries -/

/-- Adaptive power-of-two binary search using shared prefix KR fingerprints at
`TreeAddr.globalPref 0 ·`. Tests bit positions `k - 1, ..., 0`, making at most `4` reads per bit. -/
def adaptiveLcpLoop (p N i j : ℕ) :
    ℕ → ℕ → AdaptiveProc TreeAddr (KRFingerprint p) ℕ
  | 0, m => .done m 1
  | k + 1, m =>
    let step := 2 ^ k
    if i + m + step ≤ N ∧ j + m + step ≤ N then
      .read (TreeAddr.globalPref 0 (i + m)) fun pi1 =>
      .read (TreeAddr.globalPref 0 (i + m + step)) fun pi2 =>
      .read (TreeAddr.globalPref 0 (j + m)) fun pj1 =>
      .read (TreeAddr.globalPref 0 (j + m + step)) fun pj2 =>
        let fpI := (pi2.getD (KRFingerprint.empty p)).suffixOf (pi1.getD (KRFingerprint.empty p))
        let fpJ := (pj2.getD (KRFingerprint.empty p)).suffixOf (pj1.getD (KRFingerprint.empty p))
        let m' := if fpI.hash = fpJ.hash then m + step else m
        AdaptiveProc.addSteps (2 * fastKROpCount + 2) (adaptiveLcpLoop p N i j k m')
    else
      AdaptiveProc.addSteps 2 (adaptiveLcpLoop p N i j k m)

/-- Full adaptive LCP query procedure over `N`-length string `S'`. -/
def adaptiveLcp (p N i j : ℕ) : AdaptiveProc TreeAddr (KRFingerprint p) ℕ :=
  adaptiveLcpLoop p N i j (Nat.log 2 N + 1) 0

/-- Read bound for `adaptiveLcpLoop`: at most `4 * k` shared-memory reads. -/
theorem reads_adaptiveLcpLoop_le (p N i j k m : ℕ) (mem : TreeAddr → Option (KRFingerprint p)) :
    (adaptiveLcpLoop p N i j k m).reads mem ≤ 4 * k := by
  induction k generalizing m with
  | zero => simp [adaptiveLcpLoop]
  | succ k ih =>
    unfold adaptiveLcpLoop
    dsimp only
    split_ifs
    · simp only [AdaptiveProc.reads_read, AdaptiveProc.reads_addSteps]
      split_ifs
      · have := ih (m + 2 ^ k); omega
      · have := ih m; omega
    · rw [AdaptiveProc.reads_addSteps]
      have := ih m
      omega

/-- Work bound for `adaptiveLcpLoop`: at most `16 * k + 1` steps (including reads). -/
theorem work_adaptiveLcpLoop_le (p N i j k m : ℕ) (mem : TreeAddr → Option (KRFingerprint p)) :
    (adaptiveLcpLoop p N i j k m).work mem ≤ 16 * k + 1 := by
  induction k generalizing m with
  | zero => simp [adaptiveLcpLoop]
  | succ k ih =>
    unfold adaptiveLcpLoop
    dsimp only
    split_ifs
    · simp only [AdaptiveProc.work_read, AdaptiveProc.work_addSteps]
      have hkr := fastKROpCount_le
      split_ifs
      · have := ih (m + 2 ^ k); omega
      · have := ih m; omega
    · rw [AdaptiveProc.work_addSteps]
      have := ih m
      omega

/-- **Exactness of `adaptiveLcp`**: when shared memory stores `KRFingerprint.ofList x (S'.take t)`
at `TreeAddr.globalPref 0 t` for all `t ≤ S'.length` and `x` is dyadic-collision-free on `S'`,
`adaptiveLcp` returns `lcpAt S' i j` identically. -/
theorem eval_adaptiveLcp_eq {p : ℕ} {x : (ZMod p)ˣ} {S' : List ℕ} {i j : ℕ}
    {mem : TreeAddr → Option (KRFingerprint p)}
    (hmem : ∀ t ≤ S'.length,
      mem (TreeAddr.globalPref 0 t) = some (KRFingerprint.ofList x (S'.take t)))
    (hcf : IsDyadicCollisionFree p (x : ZMod p) S')
    (hi : i ≤ S'.length) (hj : j ≤ S'.length) :
    (adaptiveLcp p S'.length i j).eval mem = lcpAt S' i j := by
  have hloop : ∀ (k m : ℕ),
      m ≤ lcpAt S' i j → lcpAt S' i j < m + 2 ^ k →
      (adaptiveLcpLoop p S'.length i j k m).eval mem = lcpAt S' i j := by
    intro k
    induction k with
    | zero =>
      intro m hlo hhi
      simp only [adaptiveLcpLoop, AdaptiveProc.eval_done]
      omega
    | succ k ih =>
      intro m hlo hhi
      unfold adaptiveLcpLoop
      dsimp only
      set step := 2 ^ k
      split_ifs with hcond
      · obtain ⟨h1, h2⟩ := hcond
        simp only [AdaptiveProc.eval_read, AdaptiveProc.eval_addSteps]
        rw [hmem (i + m) (by omega), hmem (i + m + step) h1,
          hmem (j + m) (by omega), hmem (j + m + step) h2]
        simp only [Option.getD_some, KRFingerprint.suffixOf_take x (Nat.le_add_right _ _)]
        have hhash_iff :
            (KRFingerprint.ofList x (S'.extract (i + m) (i + m + step))).hash =
              (KRFingerprint.ofList x (S'.extract (j + m) (j + m + step))).hash ↔
            m + step ≤ lcpAt S' i j := by
          simp only [KRFingerprint.hash_ofList]
          constructor
          · intro hhash
            have heq := hcf k (i + m) (j + m) h1 h2 hhash
            rw [le_lcpAt_iff] at hlo ⊢
            refine ⟨by omega, by omega, fun t ht => ?_⟩
            by_cases htm : t < m
            · exact hlo.2.2 t htm
            · have hu : t - m < 2 ^ k := by omega
              have hq := congrArg (·[t - m]?) heq
              simp only [List.extract_eq_take_drop, List.getElem?_take, List.getElem?_drop,
                Nat.add_sub_cancel_left, hu, ↓reduceIte] at hq
              have hidx1 : i + m + (t - m) = i + t := by omega
              have hidx2 : j + m + (t - m) = j + t := by omega
              rwa [hidx1, hidx2] at hq
          · intro hge
            congr 1
            rw [le_lcpAt_iff] at hge
            apply List.ext_getElem?
            intro u
            simp only [List.extract_eq_take_drop, List.getElem?_take, List.getElem?_drop,
              Nat.add_sub_cancel_left]
            by_cases hu : u < step
            · simp only [hu, ↓reduceIte]
              have hidx1 : i + m + u = i + (m + u) := by omega
              have hidx2 : j + m + u = j + (m + u) := by omega
              rw [hidx1, hidx2]
              exact hge.2.2 (m + u) (by omega)
            · simp [hu]
        split_ifs with hhash
        · exact ih (m + step) (hhash_iff.mp hhash) (by rw [pow_succ] at hhi; omega)
        · exact ih m hlo (by
            by_contra hge
            exact hhash (hhash_iff.mpr (by omega)))
      · rw [AdaptiveProc.eval_addSteps]
        have hlt : lcpAt S' i j < m + step := by
          have hl1 := lcpAt_le_sub_left S' i j
          have hl2 := lcpAt_le_sub_right S' i j
          omega
        exact ih m hlo hlt
  unfold adaptiveLcp
  refine hloop (Nat.log 2 S'.length + 1) 0 (Nat.zero_le _) ?_
  have hlt : S'.length < 2 ^ (Nat.log 2 S'.length + 1) :=
    Nat.lt_pow_succ_log_self (by decide) S'.length
  have hle := lcpAt_le_sub_left S' i j
  omega

/-- Sequentially run `adaptiveLcp` on a list of queries `qs : List (ℕ × ℕ)`. -/
def adaptiveLcpList (p N : ℕ) :
    List (ℕ × ℕ) → AdaptiveProc TreeAddr (KRFingerprint p) (List ℕ)
  | [] => .done [] 1
  | q :: qs =>
    (adaptiveLcp p N q.1 q.2).seq fun a =>
      (adaptiveLcpList p N qs).seq fun as => .done (a :: as) 1

/-- Evaluation of `adaptiveLcpList` maps `(adaptiveLcp ...).eval mem` over `qs`. -/
theorem eval_adaptiveLcpList (p N : ℕ) (qs : List (ℕ × ℕ))
    (mem : TreeAddr → Option (KRFingerprint p)) :
    (adaptiveLcpList p N qs).eval mem = qs.map fun q => (adaptiveLcp p N q.1 q.2).eval mem := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [adaptiveLcpList, AdaptiveProc.eval_seq, AdaptiveProc.eval_done, ih, List.map_cons]

/-- Read bound for `adaptiveLcpList`. -/
theorem reads_adaptiveLcpList_le (p N : ℕ) (qs : List (ℕ × ℕ))
    (mem : TreeAddr → Option (KRFingerprint p)) :
    (adaptiveLcpList p N qs).reads mem ≤ qs.length * (4 * (Nat.log 2 N + 1)) := by
  induction qs with
  | nil => simp [adaptiveLcpList]
  | cons q qs ih =>
    simp only [adaptiveLcpList, adaptiveLcp, AdaptiveProc.reads_seq, AdaptiveProc.reads_done,
      List.length_cons]
    have h1 := reads_adaptiveLcpLoop_le p N q.1 q.2 (Nat.log 2 N + 1) 0 mem
    have : (qs.length + 1) * (4 * (Nat.log 2 N + 1)) =
        4 * (Nat.log 2 N + 1) + qs.length * (4 * (Nat.log 2 N + 1)) := by ring
    omega

/-- Work bound for `adaptiveLcpList`. -/
theorem work_adaptiveLcpList_le (p N : ℕ) (qs : List (ℕ × ℕ))
    (mem : TreeAddr → Option (KRFingerprint p)) :
    (adaptiveLcpList p N qs).work mem ≤ qs.length * (16 * (Nat.log 2 N + 1) + 2) + 1 := by
  induction qs with
  | nil => simp [adaptiveLcpList]
  | cons q qs ih =>
    simp only [adaptiveLcpList, adaptiveLcp, AdaptiveProc.work_seq, AdaptiveProc.work_done,
      List.length_cons]
    have h1 := work_adaptiveLcpLoop_le p N q.1 q.2 (Nat.log 2 N + 1) 0 mem
    have : (qs.length + 1) * (16 * (Nat.log 2 N + 1) + 2) + 1 =
        (16 * (Nat.log 2 N + 1) + 2) + (qs.length * (16 * (Nat.log 2 N + 1) + 2) + 1) := by ring
    omega

/-! ### Part 3: Full Concrete AMPC Protocol and Corollary 3.7 (`coro:main`) -/

/-- Local machine state for the AMPC maximal-palindromes algorithm. -/
structure PalAMPCState where
  /-- Input length `n = |S|`. -/
  n : ℕ
  /-- Assigned superblock fragment `F_k` (length `≤ 4ℓ'`). -/
  superblock : List ℕ
  /-- Output `(center, radius)` pairs computed by this machine (length `≤ 4ℓ' + 1`). -/
  outRadii : List (ℕ × ℕ)

/-- Word size of `PalAMPCState`. -/
def palAMPCStateWords (s : PalAMPCState) : ℕ :=
  s.superblock.length + 2 * s.outRadii.length + 2

/-- Lift a `Unit`-state prefix-product AMPC round into `PalAMPCState` (preserving local states). -/
def liftPrefixRound {M p : ℕ} (r : AMPCRound M Unit TreeAddr (KRFingerprint p)) :
    AMPCRound M PalAMPCState TreeAddr (KRFingerprint p) where
  run b st :=
    (r.run b ()).seq fun res => .done (st, res.2) 0

/-- Lifting a prefix-product round preserves shared-memory transitions identically. -/
theorem runAMPCRounds_liftPrefix {M p : ℕ}
    (rs : List (AMPCRound M Unit TreeAddr (KRFingerprint p)))
    (st : Fin M → PalAMPCState) (mem : TreeAddr → Option (KRFingerprint p)) :
    runAMPCRounds (rs.map liftPrefixRound) st mem =
      (st, (runAMPCRounds rs (fun _ => ()) mem).2) := by
  induction rs generalizing mem with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, runAMPCRounds_cons]
    have hstep : (liftPrefixRound r).step st mem =
        (st, (r.step (fun _ => ()) mem).2) := by
      rw [AMPCRound.step_eq, AMPCRound.step_snd, AMPCRound.allWrites_eq_flatMap,
        AMPCRound.allWrites_eq_flatMap]
      unfold liftPrefixRound
      congr 1
      · funext x; rw [AdaptiveProc.eval_seq]; rfl
      · congr 1
        refine List.flatMap_congr fun x _ => ?_
        rw [AdaptiveProc.eval_seq]; rfl
    rw [hstep]
    have hst_u : (r.step (fun _ => ()) mem).1 = fun _ => () := by
      funext x; cases (r.step (fun _ => ()) mem).1 x; rfl
    rw [hst_u]
    exact ih _

/-- The final adaptive AMPC round (`Round 2h + 1`): each machine `k` runs local Manacher on its
superblock `F_k`, runs `adaptiveLcp` on its `≤ 2` Phase-1 queries and `≤ 1` Phase-2 query, and
produces the exact `(center, radius)` pairs for all centers owned by machine `k`. -/
def ampcFinalRound (M p n ℓ' : ℕ) :
    AMPCRound M PalAMPCState TreeAddr (KRFingerprint p) where
  run k st :=
    if n ≤ 4 * ℓ' then
      if k.val = 0 then
        let rad := manacher st.superblock.toArray
        let out := (List.range (2 * n + 1)).map fun c => (c, rad.getD c 0)
        .done ({ st with outRadii := out }, []) (manacherSteps st.superblock.toArray + 2 * n + 2)
      else
        .done (st, []) 1
    else
      let q := n / ℓ'
      let F := st.superblock.toArray
      if k.val = 0 then
        let rad := manacher F
        let out := (List.range (4 * ℓ' + 1)).map fun c => (c, rad.getD c 0)
        .done ({ st with outRadii := out }, []) (manacherSteps F + 4 * ℓ' + 2)
      else if k.val = q - 2 then
        let rad := manacher F
        let i0 := n - 4 * ℓ'
        let out := (List.range (4 * ℓ' + 1)).map fun t =>
          let c := 2 * n - 4 * ℓ' + t
          (c, rad.getD (c - 2 * i0) 0)
        .done ({ st with outRadii := out }, []) (manacherSteps F + 4 * ℓ' + 2)
      else if k.val ≤ q - 3 then
        let i_k := superblockStart n ℓ' k.val
        let q1 := phase1LcpQueries F n i_k ℓ'
        (adaptiveLcpList p (2 * n) q1).seq fun ans1 =>
          let q2 := phase2LcpQueries F n i_k ℓ' ans1
          (adaptiveLcpList p (2 * n) q2).seq fun ans2 =>
            let out := ((List.range (2 * ℓ')).map fun t => 2 * i_k + 2 * ℓ' + 1 + t).map fun c =>
              (c, blockRadiusFromAnswers F n i_k ℓ' ans1 ans2 c)
            .done ({ st with outRadii := out }, []) (computeBlockWork F ℓ')
      else
        .done (st, []) 1

/-- Collect the global radius function `ℕ → ℕ` from the terminal AMPC machine states. -/
def collectRadiiAMPC (M n ℓ' : ℕ) (hM : 0 < M) (st : Fin M → PalAMPCState) (c : ℕ) : ℕ :=
  if n ≤ 4 * ℓ' then
    match (st ⟨0, hM⟩).outRadii.find? fun p => p.1 == c with
    | some (_, r) => r
    | none => 0
  else
    let owner := min (M - 1) (centerOwner n ℓ' c)
    match (st ⟨owner, by omega⟩).outRadii.find? fun p => p.1 == c with
    | some (_, r) => r
    | none => 0

/-- Deterministic AMPC protocol for a fixed prime `p` and invertible KR key `x : (ZMod p)ˣ`. -/
def ampcPalindromesForKey (M n ℓ' s h p : ℕ) (hM : 0 < M) (x : (ZMod p)ˣ) :
    AMPCProtocol M (List ℕ) (ℕ → ℕ) PalAMPCState TreeAddr (KRFingerprint p) where
  stateWords := palAMPCStateWords
  valWords _ := 4
  initState S k :=
    if n ≤ 4 * ℓ' then
      if k.val = 0 then ⟨n, S, []⟩ else ⟨n, [], []⟩
    else
      let i_k := superblockStart n ℓ' k.val
      ⟨n, S.extract i_k (i_k + 4 * ℓ'), []⟩
  initMem S :=
    if n ≤ 4 * ℓ' then fun _ => none
    else initTreeMem ((doubled S).map (KRFingerprint.singleton x))
  initSharedWords S := if n ≤ 4 * ℓ' then 0 else 4 * (doubled S).length
  rounds :=
    if n ≤ 4 * ℓ' then
      [ampcFinalRound M p n ℓ']
    else
      ((ampcPrefixProduct (G := KRFingerprint p) M (2 * n) s h).rounds.map liftPrefixRound) ++
        [ampcFinalRound M p n ℓ']
  collect st _ := collectRadiiAMPC M n ℓ' hM st

/-- The full concrete randomized AMPC protocol for Corollary 3.7 (`coro:main`). -/
noncomputable def ampcMaximalPalindromes (M n ℓ' s h p : ℕ) [Fact p.Prime] (hM : 0 < M) :
    RandomizedAMPCProtocol M (ZMod p)ˣ (List ℕ) (ℕ → ℕ)
      PalAMPCState TreeAddr (KRFingerprint p) where
  seedDist := Cslib.Probability.PMF.uniformOfFintype (ZMod p)ˣ
  protocol x := ampcPalindromesForKey M n ℓ' s h p hM x

/-- Helper: looking up `c` in `l.map fun u => (u, f u)` returns `some (c, f c)` when `c ∈ l`. -/
private theorem find?_map_pair {f : ℕ → ℕ} {l : List ℕ} {c : ℕ} (hc : c ∈ l) :
    ((l.map fun u => (u, f u)).find? fun p => p.1 == c) = some (c, f c) := by
  induction l with
  | nil => simp at hc
  | cons a tl ih =>
    simp only [List.map_cons, List.find?_cons]
    by_cases ha : a = c
    · subst ha; simp
    · simp only [beq_eq_false_iff_ne.mpr ha]
      rcases List.mem_cons.mp hc with rfl | htl
      · exact absurd rfl ha
      · exact ih htl

/-- **Deterministic exactness of `ampcPalindromesForKey`** whenever `x` is dyadic-collision-free
on `doubled S`. -/
theorem ampcPalindromesForKey_correct {M n ℓ' s h p : ℕ} (hM : 0 < M)
    {x : (ZMod p)ˣ} {S : List ℕ}
    (hSn : S.length = n) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ') (hMℓ : n ≤ M * ℓ')
    (hs : 2 ≤ s) (hsM : 2 * n ≤ M * s) (hh : 1 ≤ h) (hpow : 2 * n ≤ s ^ h)
    (hcf : IsDyadicCollisionFree p (x : ZMod p) (doubled S)) :
    (ampcPalindromesForKey M n ℓ' s h p hM x).eval S = radius S := by
  funext c
  rw [AMPCProtocol.eval_eq]
  unfold ampcPalindromesForKey collectRadiiAMPC
  dsimp only
  by_cases hsmall : n ≤ 4 * ℓ'
  · simp only [hsmall, ↓reduceIte, runAMPCRounds_cons, runAMPCRounds_nil, AMPCRound.step_fst,
      ampcFinalRound, AdaptiveProc.eval_done]
    by_cases hc : c ≤ 2 * n
    · rw [find?_map_pair (List.mem_range.mpr (by omega)), getD_manacher]
    · have hnone : (((List.range (2 * n + 1)).map fun u =>
          (u, (manacher S.toArray).getD u 0)).find? fun p => p.1 == c) = none := by
        rw [List.find?_eq_none]
        intro q hq
        rw [List.mem_map] at hq
        obtain ⟨u, hu, rfl⟩ := hq
        rw [List.mem_range] at hu
        dsimp only
        simp only [beq_iff_eq]
        omega
      rw [hnone, radius_eq_zero_of_length_lt (by omega)]
  · simp only [hsmall, ↓reduceIte]
    have h4 : 4 * ℓ' < n := by omega
    rw [runAMPCRounds_append, runAMPCRounds_liftPrefix]
    set initSt : Fin M → PalAMPCState := fun k =>
      let i_k := superblockStart n ℓ' k.val
      ⟨n, S.extract i_k (i_k + 4 * ℓ'), []⟩
    set A : List (KRFingerprint p) := (doubled S).map (KRFingerprint.singleton x)
    have hAlen : A.length = 2 * n := by simp [A, hSn]
    set memMid := (runAMPCRounds
      (ampcPrefixProduct (G := KRFingerprint p) M (2 * n) s h).rounds
      (fun _ => ()) (initTreeMem A)).2
    have hmem_pref : ∀ t ≤ (doubled S).length,
        memMid (TreeAddr.globalPref 0 t) = some (KRFingerprint.ofList x ((doubled S).take t)) := by
      intro t ht
      rw [length_doubled, hSn] at ht
      have hp := ampcPrefixProduct_correct (G := KRFingerprint p) hAlen (by omega) hs hh hsM hpow
        t ht
      dsimp only [memMid]
      rw [hp, ← prod_map_krSingleton, List.map_take]
    -- Now evaluate `ampcFinalRound` at `owner`.
    by_cases hc : c ≤ 2 * n
    · have hcov := superblock_covers_all_centers h4 hℓ hMℓ hc
      obtain ⟨hown_lt, hcases⟩ := hcov
      have hmin_eq : min (M - 1) (centerOwner n ℓ' c) = centerOwner n ℓ' c := by omega
      let own : Fin M := ⟨min (M - 1) (centerOwner n ℓ' c), by omega⟩
      have hown_val : own.val = centerOwner n ℓ' c := hmin_eq
      change (match ((runAMPCRounds [ampcFinalRound M p n ℓ'] initSt memMid).1 own).outRadii.find?
          (fun p => p.1 == c) with | some (_, r) => r | none => 0) = radius S c
      simp only [runAMPCRounds_cons, runAMPCRounds_nil, AMPCRound.step_fst, ampcFinalRound,
        hsmall, ↓reduceIte]
      rcases hcases with ⟨hk0, hc0⟩ | ⟨hk_end, hc_end⟩ | ⟨hk1, hk_hi, hcB2⟩
      · have hval0 : own.val = 0 := hown_val.trans hk0
        simp only [hval0, ↓reduceIte, AdaptiveProc.eval_done]
        rw [find?_map_pair (List.mem_range.mpr (by omega)), getD_manacher]
        have hsb0 : superblockStart n ℓ' own.val = 0 := by
          rw [hval0, superblockStart_zero]
        change radius (S.extract (superblockStart n ℓ' own.val)
          (superblockStart n ℓ' own.val + 4 * ℓ')) c = radius S c
        rw [hsb0, Nat.zero_add]
        exact radius_prefix_boundary (by omega) hc0
      · have hq4 : 4 ≤ n / ℓ' := by rw [Nat.le_div_iff_mul_le (by omega)]; omega
        have hval_e : own.val = n / ℓ' - 2 := hown_val.trans hk_end
        have hq_ne0 : n / ℓ' - 2 ≠ 0 := by omega
        simp only [hval_e, hq_ne0, ↓reduceIte, AdaptiveProc.eval_done]
        have hmem_c : c ∈ (List.range (4 * ℓ' + 1)).map fun t => 2 * n - 4 * ℓ' + t := by
          rw [List.mem_map]
          exact ⟨c - (2 * n - 4 * ℓ'), List.mem_range.mpr (by omega), by omega⟩
        have hmap_eq : ((List.range (4 * ℓ' + 1)).map fun t =>
            (2 * n - 4 * ℓ' + t,
              (manacher (initSt own).superblock.toArray).getD
                (2 * n - 4 * ℓ' + t - 2 * (n - 4 * ℓ')) 0)) =
            (((List.range (4 * ℓ' + 1)).map fun t => 2 * n - 4 * ℓ' + t).map fun u =>
              (u, (manacher (initSt own).superblock.toArray).getD (u - 2 * (n - 4 * ℓ')) 0)) := by
          rw [List.map_map]; rfl
        rw [hmap_eq, find?_map_pair hmem_c, getD_manacher]
        have hsb_e : superblockStart n ℓ' own.val = n - 4 * ℓ' := by
          rw [hval_e, superblockStart_of_not_add_four_le hq_ne0 (by omega)]
        change radius (S.extract (superblockStart n ℓ' own.val)
          (superblockStart n ℓ' own.val + 4 * ℓ')) (c - 2 * (n - 4 * ℓ')) = radius S c
        rw [hsb_e, show n - 4 * ℓ' + 4 * ℓ' = S.length by omega,
          show n - 4 * ℓ' = S.length - 4 * ℓ' by omega]
        exact radius_suffix_boundary (by omega) (by omega) (by omega)
      · have hval_lo : own.val ≠ 0 := by omega
        have hval_ne : own.val ≠ n / ℓ' - 2 := by omega
        have hval_hi : own.val ≤ n / ℓ' - 3 := by omega
        simp only [hval_lo, hval_ne, hval_hi, ↓reduceIte]
        rw [AdaptiveProc.eval_seq, AdaptiveProc.eval_seq]
        simp only [AdaptiveProc.eval_done]
        set i_k := superblockStart n ℓ' own.val
        have hbound : i_k + 4 * ℓ' ≤ S.length := by
          rw [hSn]; exact superblockStart_add_le h4
        set F := (initSt own).superblock.toArray
        have hF : F.toList = S.extract i_k (i_k + 4 * ℓ') := rfl
        have hans1 : (adaptiveLcpList p (2 * n) (phase1LcpQueries F n i_k ℓ')).eval memMid =
            (phase1LcpQueries F n i_k ℓ').map fun q => lcpAt (doubled S) q.1 q.2 := by
          rw [eval_adaptiveLcpList]
          refine List.map_congr_left fun q hq => ?_
          have hval := phase1LcpQueries_valid (by omega) hq
          have hlen_d : (doubled S).length = 2 * n := by rw [length_doubled, hSn]
          rw [← hlen_d]
          exact eval_adaptiveLcp_eq hmem_pref hcf (by omega) (by omega)
        rw [hans1]
        set ans1 := (phase1LcpQueries F n i_k ℓ').map fun q => lcpAt (doubled S) q.1 q.2
        have hans2 : (adaptiveLcpList p (2 * n) (phase2LcpQueries F n i_k ℓ' ans1)).eval memMid =
            (phase2LcpQueries F n i_k ℓ' ans1).map fun q => lcpAt (doubled S) q.1 q.2 := by
          rw [eval_adaptiveLcpList]
          refine List.map_congr_left fun q hq => ?_
          have hval := phase2LcpQueries_valid (by omega) hq
          have hlen_d : (doubled S).length = 2 * n := by rw [length_doubled, hSn]
          rw [← hlen_d]
          exact eval_adaptiveLcp_eq hmem_pref hcf (by omega) (by omega)
        rw [hans2]
        have hcB2' : centerInB2 i_k ℓ' c := by simpa only [i_k, hown_val] using hcB2
        have hmem_c : c ∈ (List.range (2 * ℓ')).map fun t => 2 * i_k + 2 * ℓ' + 1 + t := by
          rw [List.mem_map]
          exact ⟨c - (2 * i_k + 2 * ℓ' + 1), List.mem_range.mpr (by
            have := hcB2'.1; have := hcB2'.2; omega), by have := hcB2'.1; omega⟩
        rw [find?_map_pair hmem_c]
        subst hSn
        exact lemma_LCPs_correct hF hbound hcB2'
    · -- `c > 2 * n`: every emitted center is `≤ 2 * n`, so lookup returns `none`.
      have hrad0 : radius S c = 0 := radius_eq_zero_of_length_lt (by omega)
      rw [hrad0]
      let own : Fin M := ⟨min (M - 1) (centerOwner n ℓ' c), by omega⟩
      have hnone : ∀ (out : List (ℕ × ℕ)), (∀ p ∈ out, p.1 ≤ 2 * n) →
          (match out.find? fun p => p.1 == c with | some (_, r) => r | none => 0) = 0 := by
        intro out hall
        have hf : out.find? (fun p => p.1 == c) = none := by
          rw [List.find?_eq_none]
          intro q hq
          have := hall q hq
          simp only [beq_iff_eq]
          omega
        rw [hf]
      apply hnone
      intro q hq
      simp only [runAMPCRounds_cons, runAMPCRounds_nil, AMPCRound.step_fst, ampcFinalRound,
        hsmall, ↓reduceIte] at hq
      split_ifs at hq with h0 he hhi
      · simp only [AdaptiveProc.eval_done, List.mem_map, List.mem_range] at hq
        obtain ⟨t, ht, rfl⟩ := hq; omega
      · simp only [AdaptiveProc.eval_done, List.mem_map, List.mem_range] at hq
        obtain ⟨t, ht, rfl⟩ := hq; omega
      · rw [AdaptiveProc.eval_seq, AdaptiveProc.eval_seq] at hq
        simp only [AdaptiveProc.eval_done, List.mem_map, List.mem_range] at hq
        obtain ⟨u, ⟨t, ht, rfl⟩, rfl⟩ := hq
        have hsb := superblockStart_add_le (k := own.val) h4
        dsimp only [own] at hsb ⊢
        omega
      · simp [initSt] at hq

/-- Per-machine local memory bound for `ampcPalindromesForKey`. -/
private theorem ampcPalindromesForKey_maxLocalMem_le {M n ℓ' s h p : ℕ}
    (hM1 : 0 < M) (hℓ1 : 1 ≤ ℓ') (hs_le : s ≤ 2 * ℓ') (x : (ZMod p)ˣ)
    {S : List ℕ} (hn_def : n = S.length) :
    (ampcPalindromesForKey M n ℓ' s h p hM1 x).maxLocalMem S ≤
      20 * ℓ' + 12 * (Nat.log 2 (2 * n) + 1) + 14 := by
  rw [AMPCProtocol.maxLocalMem_eq]
  unfold ampcPalindromesForKey
  dsimp only
  by_cases hsmall : n ≤ 4 * ℓ'
  · simp only [hsmall, ↓reduceIte]
    refine ampcMaxLocalMemRounds_cons_le _ _ _ _ _ _ (fun k => ?_)
      (ampcMaxLocalMemRounds_nil_le _ _ _ _ fun k => ?_)
    · rw [AMPCRound.localMem_eq, AMPCRound.writeWords_eq_sum]
      unfold ampcFinalRound palAMPCStateWords
      simp only [hsmall, ↓reduceIte]
      split_ifs
      · simp only [AdaptiveProc.eval_done, AdaptiveProc.reads_done, List.length_nil, List.map_nil,
          List.sum_nil, List.length_map, List.length_range, ← hn_def]
        omega
      · simp only [AdaptiveProc.eval_done, AdaptiveProc.reads_done, List.length_nil, List.map_nil,
          List.sum_nil]
        omega
    · rw [AMPCRound.step_fst]
      unfold ampcFinalRound palAMPCStateWords
      simp only [hsmall, ↓reduceIte]
      split_ifs
      · simp only [AdaptiveProc.eval_done, List.length_map, List.length_range, ← hn_def]
        omega
      · simp only [AdaptiveProc.eval_done, List.length_nil]
        omega
  · simp only [hsmall, ↓reduceIte]
    have h4 : 4 * ℓ' < n := by omega
    set initSt : Fin M → PalAMPCState := fun k =>
      let i_k := superblockStart n ℓ' k.val
      ⟨n, S.extract i_k (i_k + 4 * ℓ'), []⟩
    have hinit_w : ∀ k : Fin M, palAMPCStateWords (initSt k) ≤ 4 * ℓ' + 2 := fun k => by
      unfold palAMPCStateWords initSt
      have hlen : (S.extract (superblockStart n ℓ' k.val)
          (superblockStart n ℓ' k.val + 4 * ℓ')).length = 4 * ℓ' :=
        length_extract_add (by rw [← hn_def]; exact superblockStart_add_le h4)
      simp only [hlen, List.length_nil]
      omega
    apply ampcMaxLocalMemRounds_append_le
    · have hlift_loc : ∀ (rs : List (AMPCRound M Unit TreeAddr (KRFingerprint p)))
          (mem : TreeAddr → Option (KRFingerprint p)),
          (∀ rd ∈ rs, ∀ m (b : Fin M),
            (rd.run b ()).reads m ≤ s + 2 ∧
            rd.writeWords (fun _ => 4) (fun _ => ()) m b ≤ 5 * (s + 3)) →
          ampcMaxLocalMemRounds palAMPCStateWords (fun _ => 4) (rs.map liftPrefixRound)
            initSt mem ≤ 20 * ℓ' + 12 * (Nat.log 2 (2 * n) + 1) + 14 := by
        intro rs
        induction rs with
        | nil =>
          intro mem _
          exact ampcMaxLocalMemRounds_nil_le _ _ _ _ fun k => (hinit_w k).trans (by omega)
        | cons rd tl ih =>
          intro mem hall
          simp only [List.map_cons]
          have hstep_st : ((liftPrefixRound rd).step initSt mem).1 = initSt := by
            funext k
            rw [AMPCRound.step_fst]
            unfold liftPrefixRound
            dsimp only
            rw [AdaptiveProc.eval_seq]
            rfl
          refine ampcMaxLocalMemRounds_cons_le _ _ _ _ _ _ (fun k => ?_) ?_
          · rw [AMPCRound.localMem_eq, AMPCRound.writeWords_eq_sum]
            unfold liftPrefixRound
            dsimp only
            rw [AdaptiveProc.eval_seq, AdaptiveProc.reads_seq]
            simp only [AdaptiveProc.eval_done, AdaptiveProc.reads_done, Nat.add_zero]
            have hk1 := hinit_w k
            have hk2 := hall rd List.mem_cons_self mem k
            rw [AMPCRound.writeWords_eq_sum] at hk2
            omega
          · rw [hstep_st]
            exact ih _ fun r' hr' => hall r' (List.mem_cons_of_mem _ hr')
      apply hlift_loc
      intro rd hrd m b
      have hb := ampcPrefixProduct_round_reads_writes_le (G := KRFingerprint p) M (2 * n) s h hrd
        m b
      refine ⟨hb.1, ?_⟩
      rw [AMPCRound.writeWords_eq_sum]
      have hconst5 : ∀ (l : List (TreeAddr × KRFingerprint p)),
          (l.map fun _ => (1 + 4 : ℕ)).sum = 5 * l.length := by
        intro l
        induction l with
        | nil => simp
        | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
      rw [hconst5]
      omega
    · rw [runAMPCRounds_liftPrefix]
      set memMid := (runAMPCRounds
        (ampcPrefixProduct (G := KRFingerprint p) M (2 * n) s h).rounds
        (fun _ => ()) (initTreeMem ((doubled S).map (KRFingerprint.singleton x)))).2
      refine ampcMaxLocalMemRounds_cons_le _ _ _ _ _ _ (fun k => ?_)
        (ampcMaxLocalMemRounds_nil_le _ _ _ _ fun k => ?_)
      · rw [AMPCRound.localMem_eq, AMPCRound.writeWords_eq_sum]
        unfold ampcFinalRound
        dsimp only
        simp only [hsmall, ↓reduceIte]
        have hk_init := hinit_w k
        have hFlen : (initSt k).superblock.length = 4 * ℓ' :=
          length_extract_add (by rw [← hn_def]; exact superblockStart_add_le h4)
        have hclr : (initSt k).outRadii = [] := rfl
        split_ifs with h0 he hhi
        · simp only [AdaptiveProc.eval_done, AdaptiveProc.reads_done, List.map_nil, List.sum_nil,
            palAMPCStateWords, List.length_map, List.length_range, hFlen, hclr, List.length_nil]
          omega
        · simp only [AdaptiveProc.eval_done, AdaptiveProc.reads_done, List.map_nil, List.sum_nil,
            palAMPCStateWords, List.length_map, List.length_range, hFlen, hclr, List.length_nil]
          omega
        · rw [AdaptiveProc.eval_seq, AdaptiveProc.eval_seq, AdaptiveProc.reads_seq,
            AdaptiveProc.reads_seq]
          simp only [AdaptiveProc.eval_done, AdaptiveProc.reads_done, List.map_nil, List.sum_nil,
            palAMPCStateWords, List.length_map, List.length_range, hFlen, hclr, List.length_nil,
            Nat.add_zero]
          set ans1 := (adaptiveLcpList p (2 * n)
            (phase1LcpQueries (initSt k).superblock.toArray n
              (superblockStart n ℓ' k.val) ℓ')).eval memMid
          have hr1 := reads_adaptiveLcpList_le p (2 * n)
            (phase1LcpQueries (initSt k).superblock.toArray n (superblockStart n ℓ' k.val) ℓ')
            memMid
          have hq1 := length_phase1LcpQueries_le (initSt k).superblock.toArray n
            (superblockStart n ℓ' k.val) ℓ'
          have hr2 := reads_adaptiveLcpList_le p (2 * n)
            (phase2LcpQueries (initSt k).superblock.toArray n (superblockStart n ℓ' k.val) ℓ' ans1)
            memMid
          have hq2 := length_phase2LcpQueries_le (initSt k).superblock.toArray n
            (superblockStart n ℓ' k.val) ℓ' ans1
          have hmul1 : (phase1LcpQueries (initSt k).superblock.toArray n
              (superblockStart n ℓ' k.val) ℓ').length * (4 * (Nat.log 2 (2 * n) + 1)) ≤
              8 * (Nat.log 2 (2 * n) + 1) := by nlinarith
          have hmul2 : (phase2LcpQueries (initSt k).superblock.toArray n
              (superblockStart n ℓ' k.val) ℓ' ans1).length * (4 * (Nat.log 2 (2 * n) + 1)) ≤
              4 * (Nat.log 2 (2 * n) + 1) := by nlinarith
          omega
        · simp only [AdaptiveProc.eval_done, AdaptiveProc.reads_done, List.map_nil, List.sum_nil,
            palAMPCStateWords, hFlen, hclr, List.length_nil]
          omega
      · rw [AMPCRound.step_fst]
        unfold ampcFinalRound
        dsimp only
        simp only [hsmall, ↓reduceIte]
        have hFlen : (initSt k).superblock.length = 4 * ℓ' :=
          length_extract_add (by rw [← hn_def]; exact superblockStart_add_le h4)
        have hclr : (initSt k).outRadii = [] := rfl
        split_ifs
        · simp only [AdaptiveProc.eval_done, palAMPCStateWords, List.length_map, List.length_range,
            hFlen]
          omega
        · simp only [AdaptiveProc.eval_done, palAMPCStateWords, List.length_map, List.length_range,
            hFlen]
          omega
        · rw [AdaptiveProc.eval_seq, AdaptiveProc.eval_seq]
          simp only [AdaptiveProc.eval_done, palAMPCStateWords, List.length_map, List.length_range,
            hFlen]
          omega
        · simp only [AdaptiveProc.eval_done, palAMPCStateWords, hFlen, hclr, List.length_nil]
          omega

/-- Shared memory word bound across all rounds of `ampcPalindromesForKey`. -/
private theorem ampcPalindromesForKey_sharedWords_le {M n ℓ' s h p : ℕ}
    (hM1 : 0 < M) (hs2 : 2 ≤ s) (x : (ZMod p)ˣ) {S : List ℕ} :
    ampcSharedWordsRounds (ampcPalindromesForKey M n ℓ' s h p hM1 x).valWords
      (ampcPalindromesForKey M n ℓ' s h p hM1 x).rounds
      ((ampcPalindromesForKey M n ℓ' s h p hM1 x).initState S)
      ((ampcPalindromesForKey M n ℓ' s h p hM1 x).initMem S) ≤ 80 * n + 40 * h := by
  unfold ampcPalindromesForKey
  dsimp only
  by_cases hsmall : n ≤ 4 * ℓ'
  · simp only [hsmall, ↓reduceIte, ampcSharedWordsRounds_cons, ampcSharedWordsRounds_nil, add_zero]
    refine le_trans (le_of_eq (Finset.sum_eq_zero fun k _ => ?_)) (Nat.zero_le _)
    rw [AMPCRound.writeWords_eq_sum]
    unfold ampcFinalRound
    simp only [hsmall, ↓reduceIte]
    split_ifs <;> simp
  · simp only [hsmall, ↓reduceIte]
    rw [ampcSharedWordsRounds_append, runAMPCRounds_liftPrefix]
    have hfin_zero : ∀ st mem,
        ampcSharedWordsRounds (fun _ => 4) [ampcFinalRound M p n ℓ'] st mem = 0 := by
      intro st mem
      simp only [ampcSharedWordsRounds_cons, ampcSharedWordsRounds_nil, add_zero]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [AMPCRound.writeWords_eq_sum]
      unfold ampcFinalRound
      simp only [hsmall, ↓reduceIte]
      split_ifs
      · simp
      · simp
      · rw [AdaptiveProc.eval_seq, AdaptiveProc.eval_seq]; simp
      · simp
    rw [hfin_zero, add_zero]
    have hscale25 : ∀ (rs : List (AMPCRound M Unit TreeAddr (KRFingerprint p)))
        (st : Fin M → PalAMPCState) (mem : TreeAddr → Option (KRFingerprint p)),
        2 * ampcSharedWordsRounds (fun _ => 4) (rs.map liftPrefixRound) st mem ≤
          5 * ampcSharedWordsRounds (fun _ => 1) rs (fun _ => ()) mem := by
      intro rs
      induction rs with
      | nil => intro _ _; simp
      | cons rd tl ih =>
        intro st mem
        simp only [List.map_cons, ampcSharedWordsRounds_cons]
        have hst_eq : ((liftPrefixRound rd).step st mem).1 = st := by
          funext k
          rw [AMPCRound.step_fst]
          unfold liftPrefixRound
          dsimp only
          rw [AdaptiveProc.eval_seq]
          rfl
        have hmem_eq :
            ((liftPrefixRound rd).step st mem).2 = (rd.step (fun _ => ()) mem).2 := by
          rw [AMPCRound.step_snd, AMPCRound.step_snd, AMPCRound.allWrites_eq_flatMap,
            AMPCRound.allWrites_eq_flatMap]
          unfold liftPrefixRound
          dsimp only
          congr 1
          refine List.flatMap_congr fun k _ => ?_
          rw [AdaptiveProc.eval_seq]
          rfl
        have hu_eq : (rd.step (fun _ => ()) mem).1 = fun _ => () := Subsingleton.elim _ _
        rw [hst_eq, hmem_eq, hu_eq]
        have h1 : 2 * ∑ k : Fin M, (liftPrefixRound rd).writeWords (fun _ => 4) st mem k ≤
            5 * ∑ k : Fin M, rd.writeWords (fun _ => 1) (fun _ => ()) mem k := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          rw [AMPCRound.writeWords_eq_sum, AMPCRound.writeWords_eq_sum]
          unfold liftPrefixRound
          dsimp only
          rw [AdaptiveProc.eval_seq]
          simp only [AdaptiveProc.eval_done]
          generalize ((rd.run k ()).eval mem).2 = l
          induction l with
          | nil => simp
          | cons _ _ ihl => simp only [List.map_cons, List.sum_cons]; omega
        have h2 := ih st (rd.step (fun _ => ()) mem).2
        omega
    have hpr := (ampcPrefixProduct_resources (G := KRFingerprint p) (M := M) (N := 2 * n)
      (h := h) hs2 ((doubled S).map (KRFingerprint.singleton x))).2.2.1
    simp only [ampcPrefixProduct_valWords, ampcPrefixProduct_initState,
      ampcPrefixProduct_initMem] at hpr
    have hsc' := hscale25 (ampcPrefixProduct (G := KRFingerprint p) M (2 * n) s h).rounds
      (fun k : Fin M =>
        ⟨n, S.extract (superblockStart n ℓ' k.val) (superblockStart n ℓ' k.val + 4 * ℓ'), []⟩)
      (initTreeMem ((doubled S).map (KRFingerprint.singleton x)))
    omega

/-- Total running time bound across all machines and rounds of `ampcPalindromesForKey`. -/
private theorem ampcPalindromesForKey_totalTime_le {M n ℓ' s h p : ℕ}
    (hM1 : 0 < M) (hn : 1 ≤ n) (hs2 : 2 ≤ s) (hMℓ_2n : M * ℓ' ≤ 2 * n) (x : (ZMod p)ˣ)
    {S : List ℕ} (hn_def : n = S.length) :
    (ampcPalindromesForKey M n ℓ' s h p hM1 x).totalTime S ≤
      360 * n + 120 * h + 6 * h * M + M * (48 * (Nat.log 2 (2 * n) + 1) + 40) := by
  rw [AMPCProtocol.totalTime_eq]
  unfold ampcPalindromesForKey
  dsimp only
  by_cases hsmall : n ≤ 4 * ℓ'
  · simp only [hsmall, ↓reduceIte]
    have hinit : ∑ k : Fin M,
        palAMPCStateWords (if k.val = 0 then ⟨n, S, []⟩ else ⟨n, [], []⟩) ≤
        n + 2 * M := by
      have hterm : ∀ k : Fin M,
          palAMPCStateWords (if k.val = 0 then ⟨n, S, []⟩ else ⟨n, [], []⟩) =
            (if k = ⟨0, hM1⟩ then n else 0) + 2 := by
        intro k
        by_cases hk : k.val = 0
        · have hk0 : k = ⟨0, hM1⟩ := Fin.ext hk
          simp [hk0, palAMPCStateWords, ← hn_def]
        · have hk0 : k ≠ ⟨0, hM1⟩ := fun h => hk (congrArg Fin.val h)
          simp [hk, hk0, palAMPCStateWords]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
      simp [mul_comm]
    have hwrk : ampcTotalWorkRounds (fun _ => 4) [ampcFinalRound M p n ℓ']
        (fun k => if k.val = 0 then ⟨n, S, []⟩ else ⟨n, [], []⟩) (fun _ => none) ≤
        5 * n + M + 4 := by
      simp only [ampcTotalWorkRounds_cons, ampcTotalWorkRounds_nil, add_zero]
      calc
        _ ≤ ∑ k : Fin M, ((if k = ⟨0, hM1⟩ then 5 * n + 4 else 0) + 1) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [AMPCRound.localWork_eq, AMPCRound.writeWords_eq_sum]
          unfold ampcFinalRound
          simp only [hsmall, ↓reduceIte]
          by_cases hk : k.val = 0
          · have hk0 : k = ⟨0, hM1⟩ := Fin.ext hk
            simp only [hk0, ↓reduceIte, AdaptiveProc.work_done, AdaptiveProc.eval_done,
              List.map_nil, List.sum_nil, Nat.add_zero]
            have hms := manacherSteps_le S.toArray
            simp only [List.size_toArray, ← hn_def] at hms
            omega
          · have hk0 : k ≠ ⟨0, hM1⟩ := fun h => hk (congrArg Fin.val h)
            simp only [hk, hk0, ↓reduceIte, AdaptiveProc.work_done, AdaptiveProc.eval_done,
              List.map_nil, List.sum_nil, Nat.add_zero, zero_add]
            exact le_rfl
        _ = 5 * n + 4 + M := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul, mul_one]
          simp
        _ = 5 * n + M + 4 := by omega
    have hM_pad : 3 * M ≤ M * (48 * (Nat.log 2 (2 * n) + 1) + 40) := by nlinarith
    omega
  · simp only [hsmall, ↓reduceIte]
    have h4 : 4 * ℓ' < n := by omega
    set initSt : Fin M → PalAMPCState := fun k =>
      let i_k := superblockStart n ℓ' k.val
      ⟨n, S.extract i_k (i_k + 4 * ℓ'), []⟩
    have hinit_s : ∑ k : Fin M, palAMPCStateWords (initSt k) ≤ 8 * n + 2 * M := by
      calc
        ∑ k : Fin M, palAMPCStateWords (initSt k) ≤ ∑ _k : Fin M, (4 * ℓ' + 2) :=
          Finset.sum_le_sum fun k _ => by
            unfold palAMPCStateWords initSt
            have hlen : (S.extract (superblockStart n ℓ' k.val)
                (superblockStart n ℓ' k.val + 4 * ℓ')).length = 4 * ℓ' :=
              length_extract_add (by rw [← hn_def]; exact superblockStart_add_le h4)
            simp only [hlen, List.length_nil]
            omega
        _ = M * (4 * ℓ' + 2) := by simp
        _ ≤ 8 * n + 2 * M := by nlinarith
    have hish : 4 * (doubled S).length = 8 * n := by rw [length_doubled, ← hn_def]; omega
    rw [ampcTotalWorkRounds_append, runAMPCRounds_liftPrefix]
    have hscale_w : ∀ (rs : List (AMPCRound M Unit TreeAddr (KRFingerprint p)))
        (st : Fin M → PalAMPCState) (mem : TreeAddr → Option (KRFingerprint p)),
        ampcTotalWorkRounds (fun _ => 4) (rs.map liftPrefixRound) st mem ≤
          3 * ampcTotalWorkRounds (fun _ => 1) rs (fun _ => ()) mem := by
      intro rs
      induction rs with
      | nil => intro _ _; simp
      | cons rd tl ih =>
        intro st mem
        simp only [List.map_cons, ampcTotalWorkRounds_cons]
        have hst_eq : ((liftPrefixRound rd).step st mem).1 = st := by
          funext k
          rw [AMPCRound.step_fst]
          unfold liftPrefixRound
          dsimp only
          rw [AdaptiveProc.eval_seq]
          rfl
        have hmem_eq :
            ((liftPrefixRound rd).step st mem).2 = (rd.step (fun _ => ()) mem).2 := by
          rw [AMPCRound.step_snd, AMPCRound.step_snd, AMPCRound.allWrites_eq_flatMap,
            AMPCRound.allWrites_eq_flatMap]
          unfold liftPrefixRound
          dsimp only
          congr 1
          refine List.flatMap_congr fun k _ => ?_
          rw [AdaptiveProc.eval_seq]
          rfl
        have hu_eq : (rd.step (fun _ => ()) mem).1 = fun _ => () := Subsingleton.elim _ _
        rw [hst_eq, hmem_eq, hu_eq]
        have h1 : ∑ k : Fin M, (liftPrefixRound rd).localWork (fun _ => 4) st mem k ≤
            3 * ∑ k : Fin M, rd.localWork (fun _ => 1) (fun _ => ()) mem k := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          rw [AMPCRound.localWork_eq, AMPCRound.localWork_eq, AMPCRound.writeWords_eq_sum,
            AMPCRound.writeWords_eq_sum]
          unfold liftPrefixRound
          dsimp only
          rw [AdaptiveProc.work_seq, AdaptiveProc.eval_seq]
          simp only [AdaptiveProc.work_done, AdaptiveProc.eval_done, Nat.add_zero]
          have hwl : (((rd.run k ()).eval mem).2.map fun _ => (1 + 4 : ℕ)).sum ≤
              3 * (((rd.run k ()).eval mem).2.map fun _ => (1 + 1 : ℕ)).sum := by
            generalize ((rd.run k ()).eval mem).2 = l
            induction l with
            | nil => simp
            | cons _ _ ihl => simp only [List.map_cons, List.sum_cons]; omega
          omega
        have h2 := ih st (rd.step (fun _ => ()) mem).2
        omega
    have hpr_w := (ampcPrefixProduct_resources (G := KRFingerprint p) (M := M) (N := 2 * n)
      (h := h) hs2 ((doubled S).map (KRFingerprint.singleton x))).2.2.2
    simp only [ampcPrefixProduct_valWords, ampcPrefixProduct_initState,
      ampcPrefixProduct_initMem] at hpr_w
    have hpref_w : ampcTotalWorkRounds (fun _ => 4)
        ((ampcPrefixProduct (G := KRFingerprint p) M (2 * n) s h).rounds.map liftPrefixRound)
        initSt (initTreeMem ((doubled S).map (KRFingerprint.singleton x))) ≤
        264 * n + 108 * h + 6 * h * M := by
      have hsc := hscale_w (ampcPrefixProduct (G := KRFingerprint p) M (2 * n) s h).rounds
        initSt (initTreeMem ((doubled S).map (KRFingerprint.singleton x)))
      have hmul3 : 3 * (2 * h * M) = 6 * h * M := by ring
      omega
    set memMid := (runAMPCRounds
      (ampcPrefixProduct (G := KRFingerprint p) M (2 * n) s h).rounds
      (fun _ => ()) (initTreeMem ((doubled S).map (KRFingerprint.singleton x)))).2
    have hfin_w : ampcTotalWorkRounds (fun _ => 4) [ampcFinalRound M p n ℓ'] initSt memMid ≤
        M * (18 * ℓ' + 48 * (Nat.log 2 (2 * n) + 1) + 25) := by
      simp only [ampcTotalWorkRounds_cons, ampcTotalWorkRounds_nil, add_zero]
      calc
        ∑ k : Fin M, (ampcFinalRound M p n ℓ').localWork (fun _ => 4) initSt memMid k
            ≤ ∑ _k : Fin M, (18 * ℓ' + 48 * (Nat.log 2 (2 * n) + 1) + 25) :=
          Finset.sum_le_sum fun k _ => by
            rw [AMPCRound.localWork_eq, AMPCRound.writeWords_eq_sum]
            unfold ampcFinalRound
            dsimp only
            simp only [hsmall, ↓reduceIte]
            have hFlen : (initSt k).superblock.toArray.size = 4 * ℓ' := by
              simp only [List.size_toArray, initSt]
              exact length_extract_add (by rw [← hn_def]; exact superblockStart_add_le h4)
            split_ifs with h0 he hhi
            · simp only [AdaptiveProc.work_done, AdaptiveProc.eval_done, List.map_nil,
                List.sum_nil, Nat.add_zero]
              have hms := manacherSteps_le (initSt k).superblock.toArray
              omega
            · simp only [AdaptiveProc.work_done, AdaptiveProc.eval_done, List.map_nil,
                List.sum_nil, Nat.add_zero]
              have hms := manacherSteps_le (initSt k).superblock.toArray
              omega
            · rw [AdaptiveProc.work_seq, AdaptiveProc.work_seq, AdaptiveProc.eval_seq,
                AdaptiveProc.eval_seq]
              simp only [AdaptiveProc.work_done, AdaptiveProc.eval_done, List.map_nil,
                List.sum_nil, Nat.add_zero]
              set ans1 := (adaptiveLcpList p (2 * n)
                (phase1LcpQueries (initSt k).superblock.toArray n
                  (superblockStart n ℓ' k.val) ℓ')).eval memMid
              have hw1 := work_adaptiveLcpList_le p (2 * n)
                (phase1LcpQueries (initSt k).superblock.toArray n
                  (superblockStart n ℓ' k.val) ℓ') memMid
              have hq1 := length_phase1LcpQueries_le (initSt k).superblock.toArray n
                (superblockStart n ℓ' k.val) ℓ'
              have hw2 := work_adaptiveLcpList_le p (2 * n)
                (phase2LcpQueries (initSt k).superblock.toArray n
                  (superblockStart n ℓ' k.val) ℓ' ans1) memMid
              have hq2 := length_phase2LcpQueries_le (initSt k).superblock.toArray n
                (superblockStart n ℓ' k.val) ℓ' ans1
              have hbw := (lemma_LCPs_time_space (initSt k).superblock.toArray ℓ' hFlen).1
              have hmul1 : (phase1LcpQueries (initSt k).superblock.toArray n
                  (superblockStart n ℓ' k.val) ℓ').length *
                    (16 * (Nat.log 2 (2 * n) + 1) + 2) ≤
                  32 * (Nat.log 2 (2 * n) + 1) + 4 := by nlinarith
              have hmul2 : (phase2LcpQueries (initSt k).superblock.toArray n
                  (superblockStart n ℓ' k.val) ℓ' ans1).length *
                    (16 * (Nat.log 2 (2 * n) + 1) + 2) ≤
                  16 * (Nat.log 2 (2 * n) + 1) + 2 := by nlinarith
              omega
            · simp
        _ = M * (18 * ℓ' + 48 * (Nat.log 2 (2 * n) + 1) + 25) := by simp
    have hM18 : M * (18 * ℓ') ≤ 36 * n := by nlinarith
    have hM_dist : M * (18 * ℓ' + 48 * (Nat.log 2 (2 * n) + 1) + 25) =
        M * (18 * ℓ') + M * (48 * (Nat.log 2 (2 * n) + 1) + 25) := by ring
    have hM_pad : M * (48 * (Nat.log 2 (2 * n) + 1) + 25) + 2 * M ≤
        M * (48 * (Nat.log 2 (2 * n) + 1) + 40) := by nlinarith
    have hfin_w' : ampcTotalWorkRounds (fun _ => 4) [ampcFinalRound M p n ℓ']
        (initSt, memMid).1 memMid ≤ M * (18 * ℓ' + 48 * (Nat.log 2 (2 * n) + 1) + 25) := hfin_w
    dsimp only [initSt] at hinit_s
    omega

/-- **Corollary 3.7 (`coro:main`)**: For any constant `ε ∈ (0, 1)` and any w.h.p. exponent `c ≥ 0`,
there exist explicit constants `R, C_loc, C_mem, C_time` (depending only on `ε`) such that for
every alphabet size `σ ≥ 1` and every string `S` of length `n ≥ 1` over `[0, σ)`, there is a
concrete `RandomizedAMPCProtocol` computing all `2n + 1` maximal palindrome radii `radius S` in:
- at most `R = 2 ⌈1 / (1 - ε)⌉ + 1` AMPC rounds (`O(1)`),
- at most `C_loc · n^{1 - ε}` local memory per machine,
- at most `C_mem · n` total memory (local plus shared), and
- at most `C_time · n` total running time across all machines,
succeeding with probability at least `1 - n^{-c}` (and deterministically exact on every
dyadic-collision-free Karp–Rabin key). -/
theorem corollary_main_ampc {ε c : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hc0 : 0 ≤ c) :
    ∃ (R : ℕ) (C_loc C_mem C_time : ℝ),
      0 < C_loc ∧ 0 < C_mem ∧ 0 < C_time ∧
      ∀ {σ : ℕ} (S : List ℕ),
        1 ≤ S.length → (∀ a ∈ S, a < σ) →
        ∃ (M p : ℕ) (_ : Fact p.Prime)
          (P : RandomizedAMPCProtocol M (ZMod p)ˣ (List ℕ) (ℕ → ℕ)
            PalAMPCState TreeAddr (KRFingerprint p)),
          (∀ x, (P.protocol x).numRounds ≤ R) ∧
          (∀ x, ((P.protocol x).maxLocalMem S : ℝ) ≤ C_loc * (S.length : ℝ) ^ (1 - ε)) ∧
          (∀ x, ((P.protocol x).totalMem S : ℝ) ≤ C_mem * (S.length : ℝ)) ∧
          (∀ x, ((P.protocol x).totalTime S : ℝ) ≤ C_time * (S.length : ℝ)) ∧
          1 - (S.length : ℝ) ^ (-c) ≤ P.successProb S (radius S) := by
  set h := ampcTreeHeight ε
  set Clog : ℝ := 2 / (1 - ε) + 2
  have h1m_pos : 0 < 1 - ε := by linarith
  have hClog_pos : 0 < Clog := by positivity
  refine ⟨2 * h + 1, 78 + 12 * Clog, 450 + 48 * Clog + 48 * (h : ℝ),
    500 + 200 * Clog + 130 * (h : ℝ), by positivity, by positivity, by positivity, ?_⟩
  intro σ S hn hS
  set n := S.length with hn_def
  set M := mpcMachines n ε
  set ℓ' := mpcBlockLen n ε
  set s := max 2 (2 * ℓ')
  have hg := ampc_geometry hn hε0 hε1
  have hth := ampc_tree_height_bound hn hε0 hε1
  have hlog := ampc_log_le_rpow hn hε0 hε1
  have hM1 : 1 ≤ M := hg.1
  have hℓ1 : 1 ≤ ℓ' := hg.2.1
  have hMn : M ≤ n := hg.2.2.1
  have hM_rpow : (M : ℝ) ≤ (n : ℝ) ^ ε := hg.2.2.2.1
  have hn_Mℓ : n ≤ M * ℓ' := hg.2.2.2.2.2.1
  have hMℓ_2n : M * ℓ' ≤ 2 * n := hg.2.2.2.2.2.2.1
  have hℓ_rpow : (ℓ' : ℝ) ≤ 3 * (n : ℝ) ^ (1 - ε) := hg.2.2.2.2.2.2.2
  have hh1 : 1 ≤ h := hth.1
  have hpow : 2 * n ≤ s ^ h := hth.2
  have hs2 : 2 ≤ s := le_max_left _ _
  have hs_le : s ≤ 2 * ℓ' := max_le (by omega) le_rfl
  have hsM : 2 * n ≤ M * s := by
    have : 2 * n ≤ M * (2 * ℓ') := by nlinarith
    exact this.trans (Nat.mul_le_mul_left M (le_max_right 2 (2 * ℓ')))
  set thr : ℕ := max σ (Nat.ceil (2 * ((2 * n : ℕ) : ℝ) ^ (3 + c)))
  obtain ⟨p, hp_prime, hp_ge, _⟩ := exists_prime_ge_le_two_mul thr
  have : Fact p.Prime := ⟨hp_prime⟩
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - ε) := Real.one_le_rpow hn_r h1m_pos.le
  have hprod_pow : (n : ℝ) ^ ε * (n : ℝ) ^ (1 - ε) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos, show ε + (1 - ε) = 1 by ring, Real.rpow_one]
  have hM_rpow1m : (M : ℝ) * (n : ℝ) ^ (1 - ε) ≤ (n : ℝ) := by
    calc
      (M : ℝ) * (n : ℝ) ^ (1 - ε) ≤ (n : ℝ) ^ ε * (n : ℝ) ^ (1 - ε) :=
        mul_le_mul_of_nonneg_right hM_rpow (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) := hprod_pow
  have hloc_all : ∀ x : (ZMod p)ˣ,
      ((ampcPalindromesForKey M n ℓ' s h p hM1 x).maxLocalMem S : ℝ) ≤
        (78 + 12 * Clog) * (n : ℝ) ^ (1 - ε) := by
    intro x
    have hloc_r : ((ampcPalindromesForKey M n ℓ' s h p hM1 x).maxLocalMem S : ℝ) ≤
        20 * (ℓ' : ℝ) + 12 * ((Nat.log 2 (2 * n) + 1 : ℕ) : ℝ) + 14 := by
      exact_mod_cast ampcPalindromesForKey_maxLocalMem_le hM1 hℓ1 hs_le x hn_def
    linarith
  refine ⟨M, p, ⟨hp_prime⟩, ampcMaximalPalindromes M n ℓ' s h p hM1, ?_, hloc_all, ?_, ?_, ?_⟩
  · intro x
    rw [AMPCProtocol.numRounds_eq]
    unfold ampcMaximalPalindromes ampcPalindromesForKey
    dsimp only
    split_ifs
    · simp only [List.length_singleton]; omega
    · rw [List.length_append, List.length_map, List.length_singleton]
      have hpr := (ampcPrefixProduct_resources (G := KRFingerprint p) (M := M) (N := 2 * n)
        (h := h) hs2 ((doubled S).map (KRFingerprint.singleton x))).1
      rw [AMPCProtocol.numRounds_eq] at hpr
      omega
  · intro x
    have hinit_sh : (ampcPalindromesForKey M n ℓ' s h p hM1 x).initSharedWords S ≤ 8 * n := by
      unfold ampcPalindromesForKey
      dsimp only
      split_ifs
      · exact Nat.zero_le _
      · rw [length_doubled, ← hn_def]; omega
    rw [AMPCProtocol.totalMem_eq]
    unfold ampcMaximalPalindromes
    dsimp only
    have hsh_r : (ampcSharedWordsRounds (ampcPalindromesForKey M n ℓ' s h p hM1 x).valWords
        (ampcPalindromesForKey M n ℓ' s h p hM1 x).rounds
        ((ampcPalindromesForKey M n ℓ' s h p hM1 x).initState S)
        ((ampcPalindromesForKey M n ℓ' s h p hM1 x).initMem S) : ℝ) ≤
        80 * (n : ℝ) + 40 * (h : ℝ) := by
      exact_mod_cast ampcPalindromesForKey_sharedWords_le (S := S) hM1 hs2 x
    have hish_r : ((ampcPalindromesForKey M n ℓ' s h p hM1 x).initSharedWords S : ℝ) ≤
        8 * (n : ℝ) := by
      exact_mod_cast hinit_sh
    have hM_loc : (M : ℝ) * ((ampcPalindromesForKey M n ℓ' s h p hM1 x).maxLocalMem S : ℝ) ≤
        (78 + 12 * Clog) * (n : ℝ) := by
      calc
        (M : ℝ) * ((ampcPalindromesForKey M n ℓ' s h p hM1 x).maxLocalMem S : ℝ)
            ≤ (M : ℝ) * ((78 + 12 * Clog) * (n : ℝ) ^ (1 - ε)) :=
          mul_le_mul_of_nonneg_left (hloc_all x) (Nat.cast_nonneg _)
        _ = (78 + 12 * Clog) * ((M : ℝ) * (n : ℝ) ^ (1 - ε)) := by ring
        _ ≤ (78 + 12 * Clog) * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hM_rpow1m (by positivity)
    push_cast
    have hh_n : (h : ℝ) ≤ (h : ℝ) * (n : ℝ) :=
      le_mul_of_one_le_right (Nat.cast_nonneg h) hn_r
    have hClog_n : 0 ≤ Clog * (n : ℝ) := by positivity
    linarith
  · intro x
    have htime_r : ((ampcPalindromesForKey M n ℓ' s h p hM1 x).totalTime S : ℝ) ≤
        360 * (n : ℝ) + 120 * (h : ℝ) + 6 * (h : ℝ) * (M : ℝ) +
          (M : ℝ) * (48 * ((Nat.log 2 (2 * n) + 1 : ℕ) : ℝ) + 40) := by
      exact_mod_cast ampcPalindromesForKey_totalTime_le hM1 hn hs2 hMℓ_2n x hn_def
    have hMlog : (M : ℝ) * ((Nat.log 2 (2 * n) + 1 : ℕ) : ℝ) ≤ Clog * (n : ℝ) := by
      calc
        (M : ℝ) * ((Nat.log 2 (2 * n) + 1 : ℕ) : ℝ)
            ≤ (M : ℝ) * (Clog * (n : ℝ) ^ (1 - ε)) :=
          mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
        _ = Clog * ((M : ℝ) * (n : ℝ) ^ (1 - ε)) := by ring
        _ ≤ Clog * (n : ℝ) := mul_le_mul_of_nonneg_left hM_rpow1m hClog_pos.le
    have hMn_r : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hMn
    have hh_n : (h : ℝ) ≤ (h : ℝ) * (n : ℝ) :=
      le_mul_of_one_le_right (Nat.cast_nonneg h) hn_r
    have hhM : (h : ℝ) * (M : ℝ) ≤ (h : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hMn_r (Nat.cast_nonneg h)
    have hClog_n : 0 ≤ Clog * (n : ℝ) := by positivity
    have hhn_nn : 0 ≤ (h : ℝ) * (n : ℝ) := by positivity
    change ((ampcPalindromesForKey M n ℓ' s h p hM1 x).totalTime S : ℝ) ≤
      (500 + 200 * Clog + 130 * (h : ℝ)) * (n : ℝ)
    linarith
  · rw [RandomizedAMPCProtocol.successProb_eq]
    unfold ampcMaximalPalindromes
    dsimp only
    have hsub : {x : (ZMod p)ˣ | IsDyadicCollisionFree p (x : ZMod p) (doubled S)} ⊆
        {x : (ZMod p)ˣ | (ampcPalindromesForKey M n ℓ' s h p hM1 x).eval S = radius S} := by
      intro x hx
      exact ampcPalindromesForKey_correct hM1 rfl hn hℓ1 hn_Mℓ hs2 hsM hh1 hpow hx
    have hmono :
        ((Cslib.Probability.PMF.uniformOfFintype (ZMod p)ˣ).toOuterMeasure
          {x : (ZMod p)ˣ | IsDyadicCollisionFree p (x : ZMod p) (doubled S)}).toReal ≤
        ((Cslib.Probability.PMF.uniformOfFintype (ZMod p)ˣ).toOuterMeasure
          {x : (ZMod p)ˣ |
            (ampcPalindromesForKey M n ℓ' s h p hM1 x).eval S = radius S}).toReal := by
      have hne_top :
          (Cslib.Probability.PMF.uniformOfFintype (ZMod p)ˣ).toOuterMeasure
            {x : (ZMod p)ˣ |
              (ampcPalindromesForKey M n ℓ' s h p hM1 x).eval S = radius S} ≠ ⊤ := by
        refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
        calc
          _ ≤ (Cslib.Probability.PMF.uniformOfFintype (ZMod p)ˣ).toOuterMeasure Set.univ :=
            MeasureTheory.measure_mono (Set.subset_univ _)
          _ = 1 := by rw [PMF.toOuterMeasure_apply_eq_one_iff]; exact Set.subset_univ _
      exact ENNReal.toReal_mono hne_top (MeasureTheory.measure_mono hsub)
    have hS_d : ∀ a ∈ doubled S, a < σ := fun a ha => hS a (mem_doubled.mp ha)
    have hσp : σ ≤ p := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hp_ge)
    have hpr : 2 * ((doubled S).length : ℝ) ^ (3 + c) ≤ (p : ℝ) := by
      rw [length_doubled]
      have h1 : 2 * ((2 * n : ℕ) : ℝ) ^ (3 + c) ≤
          (Nat.ceil (2 * ((2 * n : ℕ) : ℝ) ^ (3 + c)) : ℝ) :=
        Nat.le_ceil _
      have h2 : Nat.ceil (2 * ((2 * n : ℕ) : ℝ) ^ (3 + c)) ≤ p :=
        le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hp_ge)
      have h2r : (Nat.ceil (2 * ((2 * n : ℕ) : ℝ) ^ (3 + c)) : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast h2
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using h1.trans h2r
    have hkr := fact_KR_dyadic_units (p := p) (σ := σ) (S := doubled S) (c := c)
      (by rw [length_doubled]; omega) hS_d hσp hpr
    have h2n_pow : ((doubled S).length : ℝ) ^ (-c) ≤ (n : ℝ) ^ (-c) := by
      rw [length_doubled]
      have hle : (n : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * n)
      exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (by omega : 0 < n)) hle (by linarith)
    linarith

end Papers.arxiv_2511_13014
