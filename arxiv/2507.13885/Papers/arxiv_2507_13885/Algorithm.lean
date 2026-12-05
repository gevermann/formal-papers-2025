module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Seddighin, Saeed Seddighin, "Quantum
   Pattern Matching with Wildcards", arXiv:2507.13885, https://arxiv.org/abs/2507.13885.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13885.QueryBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Quantum Pattern Matching Algorithm and Theorem 3.4

This module assembles the full quantum wildcard pattern-matching algorithm of
*Quantum Pattern Matching with Wildcards* (Masoud Seddighin, Saeed Seddighin, `arXiv:2507.13885`,
Section 3) unconditionally under standard Lean axioms in the canonical quantum value-query model
`Cslib.Quantum.runValue` / `Cslib.Quantum.measureProb`:

- **Large-pattern algorithm** (`largePatternAlg`, `main.tex:217-275`): decides
  `HasWildcardMatch A B` when `n < 2 * m` and `√m ≤ k` in `O(√(m · k) · (log((n+1)/δ) + 2)³)`
  queries.
- **Full known-bound algorithm** (`patternMatchingKnownBoundAlg`, `main.tex:277-283`): lifts
  `largePatternAlg` to arbitrary `1 ≤ m ≤ n` via the repaired `n / m` block reduction and
  `searchSubroutine` in `O(√(n · k) · (log((n+1)/δ) + 2)⁴)` queries.
- **Theorem 3.4 — known wildcard bound** (`quantum_pattern_matching_known_bound`): unpacked
  directly onto `Cslib.Quantum.runValue` and `Cslib.Quantum.measureProb` with error `≤ n^(-c)`.
- **Theorem 3.4 — unknown wildcard count** (`quantum_pattern_matching`, `main.tex:285-287`):
  two-stage adaptive quantum algorithm (`estimateWildcards` followed by
  `patternMatchingKnownBoundAlg`) deciding `HasWildcardMatch A B` with joint correctness and
  `O(√(n · totalWildcards A B) · (c + 2)⁴ · (log n + 2)⁴)` query-bound probability `≥ 1 - n^(-c)`
  whenever `√n ≤ totalWildcards A B`.
- **Arbitrary wildcard count corollary** (`quantum_pattern_matching_general_wildcards`,
  `main.tex:190`): same two-stage algorithm for all `A, B` in
  `O(√(n · max(totalWildcards A B, √n)) · (c + 2)⁴ · (log n + 2)⁴)` queries.
- **Non-vacuity witnesses**: concrete non-degenerate witnesses on `Bool` inputs (`n = 16, m = 8`).
-/

public section

namespace Papers.arxiv_2507_13885

open Finset Real Cslib.Quantum Cslib Cslib.BitString

section MainAlgorithm

variable {Alph : Type} [Fintype Alph] [DecidableEq Alph]

/-! ### Large-Pattern Algorithm (`n < 2 * m`, Sections 3.1–3.2) -/

/-- Combined algorithm for the large-pattern regime `1 ≤ m ≤ n < 2 * m` (`main.tex:217-275`):
uses `directSearchAlg` when `k < 2 ∨ m ≤ k`, otherwise runs `detectCaseAlg` (Step 1) and dispatches
to `caseOneAlg` (Case 1) or `caseTwoAlg` (Case 2). -/
noncomputable def largePatternAlg {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hnm : n < 2 * m)
    (k : ℕ) (δ : ℝ) :
    ValueAlg (Fin n ⊕ Fin m) (Option Alph) (alphBits Alph) (alphEnc Alph) Bool :=
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inr ⟨0, by omega⟩⟩
  if hk : 2 ≤ k ∧ k < m then
    (detectCaseAlg (Alph := Alph) (n := n) hk.1 hk.2 (δ / 2)).bind fun o =>
      match o with
      | none => caseOneAlg (Alph := Alph) hk.1 hk.2 hmn (δ / 2)
      | some d' =>
        caseTwoAlg (Alph := Alph) hmn hnm hk.1 hk.2 (by omega) (by omega : d'.1 + 1 < k) (δ / 2)
  else directSearchAlg (Alph := Alph) (show 0 < m by omega) hmn δ

theorem queries_largePatternAlg {n m k : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hnm : n < 2 * m)
    (hsqrt_m : Real.sqrt m ≤ k) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ((largePatternAlg (Alph := Alph) hm hmn hnm k δ).queries : ℝ) ≤
      4 * 10 ^ 16 * Real.sqrt ((m : ℝ) * k) * (Real.log ((n + 1 : ℝ) / δ) + 2) ^ 3 := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inr ⟨0, by omega⟩⟩
  set L := Real.log ((n + 1 : ℝ) / δ) + 2
  have hL2 : (2 : ℝ) ≤ L := by
    have : 0 ≤ Real.log ((n + 1 : ℝ) / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
    linarith
  have hL_d2 : Real.log ((n + 1 : ℝ) / (δ / 2)) + 2 ≤ 2 * L := by
    have hsplit : Real.log ((n + 1 : ℝ) / (δ / 2)) = Real.log 2 + Real.log ((n + 1 : ℝ) / δ) := by
      rw [show (n + 1 : ℝ) / (δ / 2) = 2 * ((n + 1 : ℝ) / δ) by ring,
        Real.log_mul (by norm_num) (by positivity)]
    linarith [log_two_le_one]
  have hnn : 0 ≤ Real.sqrt ((m : ℝ) * k) * L ^ 3 := by positivity
  unfold largePatternAlg
  split_ifs with hk
  · rw [ValueAlg.queries_bind, Nat.cast_add]
    have hq_det := queries_detectCaseAlg (Alph := Alph) (n := n) hk.1 hk.2 hmn
      (show 0 < δ / 2 by positivity) (by linarith)
    have hdet_le : ((detectCaseAlg (Alph := Alph) (n := n) hk.1 hk.2 (δ / 2)).queries : ℝ) ≤
        4 * 10 ^ 11 * Real.sqrt ((m : ℝ) * k) * L ^ 3 := by
      have hm_le : Real.sqrt m ≤ Real.sqrt ((m : ℝ) * k) :=
        Real.sqrt_le_sqrt (by nlinarith [show (1 : ℝ) ≤ k by exact_mod_cast (show 1 ≤ k by omega)])
      have hL2_le : (Real.log ((n + 1 : ℝ) / (δ / 2)) + 2) ^ 2 ≤ 4 * L ^ 2 := by
        have hpos : 0 ≤ Real.log ((n + 1 : ℝ) / (δ / 2)) + 2 := by
          have : 0 ≤ Real.log ((n + 1 : ℝ) / (δ / 2)) :=
            Real.log_nonneg (by rw [one_le_div (by positivity)]; linarith)
          linarith
        nlinarith
      have h1 : 10 ^ 11 * Real.sqrt m * (Real.log ((n + 1 : ℝ) / (δ / 2)) + 2) ^ 2 ≤
          10 ^ 11 * Real.sqrt ((m : ℝ) * k) * (4 * L ^ 2) := by gcongr
      nlinarith [Real.sqrt_nonneg ((m : ℝ) * k)]
    have hsup : ((univ.sup fun o : Option (Fin (k - 1)) =>
        (match o with
        | none => caseOneAlg (Alph := Alph) hk.1 hk.2 hmn (δ / 2)
        | some d' =>
          caseTwoAlg (Alph := Alph) hmn hnm hk.1 hk.2 (by omega) (by omega : d'.1 + 1 < k)
            (δ / 2)).queries : ℕ) : ℝ) ≤
        32 * 10 ^ 15 * Real.sqrt ((m : ℝ) * k) * L ^ 3 := by
      have hne : (univ : Finset (Option (Fin (k - 1)))).Nonempty := ⟨none, mem_univ _⟩
      obtain ⟨o₀, _, ho₀⟩ := Finset.exists_mem_eq_sup univ hne
        (fun o : Option (Fin (k - 1)) =>
          (match o with
          | none => caseOneAlg (Alph := Alph) hk.1 hk.2 hmn (δ / 2)
          | some d' =>
            caseTwoAlg (Alph := Alph) hmn hnm hk.1 hk.2 (by omega) (by omega : d'.1 + 1 < k)
              (δ / 2)).queries)
      rw [ho₀]
      have hpos : 0 ≤ Real.log ((n + 1 : ℝ) / (δ / 2)) + 2 := by
        have : 0 ≤ Real.log ((n + 1 : ℝ) / (δ / 2)) :=
          Real.log_nonneg (by rw [one_le_div (by positivity)]; linarith)
        linarith
      cases o₀ with
      | none =>
        have hq1 := queries_caseOneAlg (Alph := Alph) hk.1 hk.2 hmn hnm hsqrt_m
          (show 0 < δ / 2 by positivity) (by linarith)
        have h3 : (Real.log ((n + 1 : ℝ) / (δ / 2)) + 2) ^ 3 ≤ (2 * L) ^ 3 :=
          pow_le_pow_left₀ hpos hL_d2 3
        have : (2 * L) ^ 3 = 8 * L ^ 3 := by ring
        calc _ ≤ 4 * 10 ^ 15 * Real.sqrt ((m : ℝ) * k) *
              (Real.log ((n + 1 : ℝ) / (δ / 2)) + 2) ^ 3 := hq1
          _ ≤ 4 * 10 ^ 15 * Real.sqrt ((m : ℝ) * k) * (8 * L ^ 3) := by gcongr; linarith
          _ = 32 * 10 ^ 15 * Real.sqrt ((m : ℝ) * k) * L ^ 3 := by ring
      | some d' =>
        have hq2 := queries_caseTwoAlg (Alph := Alph) hmn hnm hk.1 hk.2 (by omega)
          (by omega : d'.1 + 1 < k) (show 0 < δ / 2 by positivity) (by linarith)
        have h2 : (Real.log ((n + 1 : ℝ) / (δ / 2)) + 2) ^ 2 ≤ 4 * L ^ 2 := by nlinarith
        have : 10 ^ 13 * Real.sqrt ((m : ℝ) * k) * (Real.log ((n + 1 : ℝ) / (δ / 2)) + 2) ^ 2 ≤
            10 ^ 13 * Real.sqrt ((m : ℝ) * k) * (4 * L ^ 2) := by gcongr
        nlinarith [Real.sqrt_nonneg ((m : ℝ) * k)]
    linarith
  · have hq := queries_directSearchAlg (Alph := Alph) hm hmn hnm hδ0 hδ1
    -- Since `√m ≤ k` and `¬ (2 ≤ k ∧ k < m)`, we have `m ≤ k` (if `k < 2`, then `m = 1 ≤ k`).
    have hmk : m ≤ k := by
      by_cases h2k : 2 ≤ k
      · push Not at hk; exact hk h2k
      · have hk1 : 1 ≤ k := by
          have : (1 : ℝ) ≤ Real.sqrt m := by
            rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg m)]; exact_mod_cast hm
          have : (1 : ℝ) ≤ k := this.trans hsqrt_m
          exact_mod_cast this
        have hkeq : k = 1 := by omega
        have hm_le : m ≤ 1 := by
          have := pow_le_pow_left₀ (Real.sqrt_nonneg m) hsqrt_m 2
          rw [Real.sq_sqrt (Nat.cast_nonneg m), hkeq] at this
          norm_num at this; exact this
        omega
    have hm_le_sq : (m : ℝ) ≤ Real.sqrt ((m : ℝ) * k) := by
      rw [Real.le_sqrt (Nat.cast_nonneg m) (by positivity), sq]
      have : (m : ℝ) ≤ k := by exact_mod_cast hmk
      nlinarith
    have h1 : 400000 * (m : ℝ) * L ^ 2 ≤ 400000 * Real.sqrt ((m : ℝ) * k) * L ^ 2 := by gcongr
    nlinarith [Real.sqrt_nonneg ((m : ℝ) * k)]

theorem largePatternAlg_spec {n m k : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hnm : n < 2 * m)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (A : Fin n → Option Alph) (B : Fin m → Option Alph)
    (hwc : totalWildcards A B ≤ k) :
    (HasWildcardMatch A B →
      1 - δ ≤ (largePatternAlg (Alph := Alph) hm hmn hnm k δ).prob (inputTable A B) (· = true)) ∧
    (¬ HasWildcardMatch A B →
      (largePatternAlg (Alph := Alph) hm hmn hnm k δ).prob (inputTable A B) (· = true) ≤ δ) := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inr ⟨0, by omega⟩⟩
  unfold largePatternAlg
  split_ifs with hk
  · set GoodDetect : Option (Fin (k - 1)) → Prop := fun o =>
      (o = none → ∀ d : Fin k, 1 ≤ d.1 → 3 * k ≤ shiftSum B d.1) ∧
      (∀ d' : Fin (k - 1), o = some d' → shiftSum B (d'.1 + 1) ≤ 6 * k)
    have hdet : 1 - δ / 2 ≤
        (detectCaseAlg (Alph := Alph) (n :=
          n) hk.1 hk.2 (δ / 2)).prob (inputTable A B) GoodDetect :=
      detectCaseAlg_spec hk.1 hk.2 (by positivity) (by linarith) A B
    let cont : Option (Fin (k - 1)) →
        ValueAlg (Fin n ⊕ Fin m) (Option Alph) (alphBits Alph) (alphEnc Alph) Bool := fun o =>
      match o with
      | none => caseOneAlg (Alph := Alph) hk.1 hk.2 hmn (δ / 2)
      | some d' =>
        caseTwoAlg (Alph := Alph) hmn hnm hk.1 hk.2 (by omega) (by omega : d'.1 + 1 < k) (δ / 2)
    refine ⟨?_, ?_⟩
    · intro hmatch
      have hb := ValueAlg.prob_bind_ge (detectCaseAlg (Alph := Alph) (n := n) hk.1 hk.2 (δ / 2))
        cont (inputTable A B) GoodDetect (· = true)
        (ε₁ := δ / 2) (ε₂ := δ / 2) (by positivity) hdet fun o ho => by
          cases o with
          | none =>
            exact (caseOneAlg_spec hk.1 hk.2 hmn (by positivity) (by linarith) A B hwc
              (fun d hd1 hdk => ho.1 rfl ⟨d, hdk⟩ hd1)).1 hmatch
          | some d' =>
            exact (caseTwoAlg_spec hmn hnm hk.1 hk.2 (by omega) (by omega : d'.1 + 1 < k)
              (by positivity) (by linarith) A B hwc (ho.2 d' rfl)).1 hmatch
      linarith
    · intro hnomatch
      have hb := ValueAlg.prob_bind_le (detectCaseAlg (Alph := Alph) (n := n) hk.1 hk.2 (δ / 2))
        cont (inputTable A B) GoodDetect (· = true)
        (ε₁ := δ / 2) (ε₂ := δ / 2) (by positivity) hdet fun o ho => by
          cases o with
          | none =>
            exact (caseOneAlg_spec hk.1 hk.2 hmn (by positivity) (by linarith) A B hwc
              (fun d hd1 hdk => ho.1 rfl ⟨d, hdk⟩ hd1)).2 hnomatch
          | some d' =>
            exact (caseTwoAlg_spec hmn hnm hk.1 hk.2 (by omega) (by omega : d'.1 + 1 < k)
              (by positivity) (by linarith) A B hwc (ho.2 d' rfl)).2 hnomatch
      linarith
  · exact directSearchAlg_spec (show 0 < m by omega) hmn hδ0 hδ1 A B

/-! ### General Pattern Length (`1 ≤ m ≤ n`, Section 3.3 Block Reduction) -/

/-- Injective oracle embedding of the `r`-th length-`(2m - 1)` block sub-instance into the full
input table `Fin n ⊕ Fin m`. -/
@[expose] def blockEmbed {n m : ℕ} (hm : 1 ≤ m) (h2m : 2 * m ≤ n) (r : Fin (blockCount n m)) :
    Fin (2 * m - 1) ⊕ Fin m → Fin n ⊕ Fin m
  | Sum.inl j => Sum.inl ⟨blockStart n m r.1 + j.1,
      lt_of_lt_of_le (Nat.add_lt_add_left j.2 _) (blockStart_add_le hm h2m)⟩
  | Sum.inr j => Sum.inr j

private theorem blockEmbed_injective {n m : ℕ} (hm : 1 ≤ m) (h2m : 2 * m ≤ n)
    (r : Fin (blockCount n m)) : Function.Injective (blockEmbed hm h2m r) := by
  intro a b hab
  cases a with
  | inl j₁ =>
    cases b with
    | inl j₂ =>
      simp only [blockEmbed, Sum.inl.injEq] at hab
      have hv : blockStart n m r.1 + j₁.1 = blockStart n m r.1 + j₂.1 := Fin.mk.inj hab
      exact congrArg Sum.inl (Fin.ext (by omega))
    | inr _ => simp [blockEmbed] at hab
  | inr j₁ =>
    cases b with
    | inl _ => simp [blockEmbed] at hab
    | inr j₂ =>
      simp only [blockEmbed, Sum.inr.injEq] at hab
      exact congrArg Sum.inr hab

omit [Fintype Alph] [DecidableEq Alph] in
private theorem inputTable_comp_blockEmbed {n m : ℕ} (hm : 1 ≤ m) (h2m : 2 * m ≤ n)
    (A : Fin n → Option Alph) (B : Fin m → Option Alph) (r : Fin (blockCount n m)) :
    inputTable A B ∘ blockEmbed hm h2m r = inputTable (blockSubword A hm h2m r) B := by
  funext x
  cases x <;> rfl

/-- Full quantum wildcard pattern-matching algorithm for arbitrary `1 ≤ m ≤ n` and known wildcard
bound `k` (`main.tex:277-283`, using the repaired `n / m` block reduction). -/
noncomputable def patternMatchingKnownBoundAlg {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (k : ℕ) (δ : ℝ) :
    ValueAlg (Fin n ⊕ Fin m) (Option Alph) (alphBits Alph) (alphEnc Alph) Bool :=
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inr ⟨0, by omega⟩⟩
  if hnm : n < 2 * m then
    largePatternAlg (Alph := Alph) hm hmn hnm k δ
  else
    have h2m : 2 * m ≤ n := by omega
    have hbc : 0 < blockCount n m := by
      rw [blockCount_eq_div]; exact Nat.div_pos (by omega) (by omega)
    let ε := innerErrBudget (blockCount n m) δ
    (searchSubroutine (blockCount n m) hbc (fun r : Fin (blockCount n m) =>
      (largePatternAlg (Alph := Alph) (n := 2 * m - 1) hm (by omega) (by omega) k ε).reindexOracle
        (blockEmbed hm h2m r) (blockEmbed_injective hm h2m r) false) δ).map Option.isSome

theorem queries_patternMatchingKnownBoundAlg {n m k : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hsqrt_n : Real.sqrt n ≤ k) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ((patternMatchingKnownBoundAlg (Alph := Alph) hm hmn k δ).queries : ℝ) ≤
      10 ^ 22 * Real.sqrt ((n : ℝ) * k) * (Real.log ((n + 1 : ℝ) / δ) + 2) ^ 4 := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inr ⟨0, by omega⟩⟩
  set L := Real.log ((n + 1 : ℝ) / δ) + 2
  have hL2 : (2 : ℝ) ≤ L := by
    have : 0 ≤ Real.log ((n + 1 : ℝ) / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
    linarith
  have hsqrt_m : Real.sqrt m ≤ k :=
    (Real.sqrt_le_sqrt (by exact_mod_cast hmn)).trans hsqrt_n
  unfold patternMatchingKnownBoundAlg
  split_ifs with hnm
  · have hq := queries_largePatternAlg (Alph := Alph) hm hmn hnm hsqrt_m hδ0 hδ1
    have hsq : Real.sqrt ((m : ℝ) * k) ≤ Real.sqrt ((n : ℝ) * k) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) (Nat.cast_nonneg k))
    have h1 : 4 * 10 ^ 16 * Real.sqrt ((m : ℝ) * k) * L ^ 3 ≤
        4 * 10 ^ 16 * Real.sqrt ((n : ℝ) * k) * L ^ 3 := by gcongr
    nlinarith [Real.sqrt_nonneg ((n : ℝ) * k)]
  · have h2m : 2 * m ≤ n := by omega
    have hbc : 1 ≤ blockCount n m := by
      rw [blockCount_eq_div]; exact Nat.div_pos (by omega) (by omega)
    set ε := innerErrBudget (blockCount n m) δ
    have hε0 : 0 < ε := innerErrBudget_pos (blockCount n m) hδ0
    have hε1 : ε < 1 / 4 := innerErrBudget_lt_quarter (blockCount n m) hδ1
    have hL_in : Real.log ((2 * m - 1 + 1 : ℝ) / ε) + 2 ≤ 9 * L := by
      have hle_n : ((2 * m - 1 : ℕ) : ℝ) + 1 ≤ n + 1 := by
        exact_mod_cast (show 2 * m - 1 + 1 ≤ n + 1 by omega)
      have hlog : Real.log ((((2 * m - 1 : ℕ) : ℝ) + 1) / ε) ≤ Real.log ((n + 1 : ℝ) / ε) :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hle_n hε0.le)
      have hbc_le : blockCount n m ≤ n + 1 := (Nat.div_le_self n m).trans (Nat.le_succ n)
      have hfull := innerErrBudget_full_log_le hbc hbc_le hδ0 hδ1
      have hcast : ((2 * m - 1 : ℕ) : ℝ) + 1 = (2 * m - 1 + 1 : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← hcast]; linarith
    have hnat :
        ((searchSubroutine (blockCount n m) (by omega) (fun r : Fin (blockCount n m) =>
          (largePatternAlg (Alph := Alph) (n :=
            2 * m - 1) hm (by omega) (by omega) k ε).reindexOracle
            (blockEmbed hm h2m r)
              (blockEmbed_injective hm h2m r) false) δ).map Option.isSome).queries ≤
        searchReps δ * (2 * searchAmpBound (blockCount n m)) *
          (largePatternAlg (Alph := Alph) (n :=
            2 * m - 1) hm (by omega) (by omega) k ε).queries := by
      rw [ValueAlg.queries_map]
      refine (queries_searchSubroutine (blockCount n m) (by omega) _ δ).trans ?_
      refine Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) ?_
      refine Finset.sup_le fun r _ => by simp
    have h1 : (searchReps δ : ℝ) ≤ 5 * L := by
      have hlog : Real.log (1 / δ) ≤ Real.log ((n + 1 : ℝ) / δ) :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hδ0.le)
      linarith [searchReps_le_real hδ0 hδ1]
    have h2 : 2 * (searchAmpBound (blockCount n m) : ℝ) ≤ 20 * Real.sqrt ((n : ℝ) / m) := by
      have hs : Real.sqrt (blockCount n m) ≤ Real.sqrt ((n : ℝ) / m) := by
        refine Real.sqrt_le_sqrt ?_
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self n m
      linarith [searchAmpBound_le_real hbc]
    have h3 : ((largePatternAlg (Alph := Alph) (n :=
      2 * m - 1) hm (by omega) (by omega) k ε).queries : ℝ) ≤
        4 * 10 ^ 16 * Real.sqrt ((m : ℝ) * k) * (9 * L) ^ 3 := by
      have hq := queries_largePatternAlg (Alph := Alph) (n := 2 * m - 1) hm (by omega) (by omega)
        hsqrt_m hε0 (by linarith)
      have hL_in' : Real.log ((((2 * m - 1 : ℕ) : ℝ) + 1) / ε) + 2 ≤ 9 * L := by
        have hcast : (((2 * m - 1 : ℕ) : ℝ) + 1) = (2 * m - 1 + 1 : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rwa [hcast]
      have hnn_in : 0 ≤ Real.log ((((2 * m - 1 : ℕ) : ℝ) + 1) / ε) + 2 := by
        have : 0 ≤ Real.log ((((2 * m - 1 : ℕ) : ℝ) + 1) / ε) :=
          Real.log_nonneg (by rw [one_le_div hε0]; linarith)
        linarith
      exact hq.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn_in hL_in' 3) (by positivity))
    have hmul : Real.sqrt ((n : ℝ) / m) * Real.sqrt ((m : ℝ) * k) = Real.sqrt ((n : ℝ) * k) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      field_simp
    have hcast :
        (((searchSubroutine (blockCount n m) (by omega) (fun r : Fin (blockCount n m) =>
          (largePatternAlg (Alph := Alph) (n :=
            2 * m - 1) hm (by omega) (by omega) k ε).reindexOracle
            (blockEmbed hm h2m r)
              (blockEmbed_injective hm h2m r) false) δ).map Option.isSome).queries : ℝ) ≤
        (searchReps δ : ℝ) * (2 * (searchAmpBound (blockCount n m) : ℝ)) *
          ((largePatternAlg (Alph := Alph) (n :=
            2 * m - 1) hm (by omega) (by omega) k ε).queries : ℝ) := by
      exact_mod_cast hnat
    have hprod : _ ≤ (5 * L) * (20 * Real.sqrt ((n : ℝ) / m)) *
        (4 * 10 ^ 16 * Real.sqrt ((m : ℝ) * k) * (9 * L) ^ 3) := hcast.trans (by gcongr)
    have hsimp :
        (5 * L) * (20 * Real.sqrt ((n : ℝ) / m)) *
          (4 * 10 ^ 16 * Real.sqrt ((m : ℝ) * k) * (9 * L) ^ 3) =
        2916 * 10 ^ 18 * Real.sqrt ((n : ℝ) * k) * L ^ 4 := by
      linear_combination 2916 * 10 ^ 18 * L ^ 4 * hmul
    have hnn : 0 ≤ Real.sqrt ((n : ℝ) * k) * L ^ 4 := by positivity
    linarith

theorem patternMatchingKnownBoundAlg_spec {n m k : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (A : Fin n → Option Alph) (B : Fin m → Option Alph)
    (hwc : totalWildcards A B ≤ k) :
    (HasWildcardMatch A B →
      1 - δ ≤ (patternMatchingKnownBoundAlg (Alph := Alph) hm hmn k δ).prob
        (inputTable A B) (· = true)) ∧
    (¬ HasWildcardMatch A B →
      (patternMatchingKnownBoundAlg (Alph := Alph) hm hmn k δ).prob
        (inputTable A B) (· = true) ≤ δ) := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inr ⟨0, by omega⟩⟩
  unfold patternMatchingKnownBoundAlg
  split_ifs with hnm
  · exact largePatternAlg_spec hm hmn hnm hδ0 hδ1 A B hwc
  · have h2m : 2 * m ≤ n := by omega
    have hbc : 0 < blockCount n m := by
      rw [blockCount_eq_div]; exact Nat.div_pos (by omega) (by omega)
    set ε := innerErrBudget (blockCount n m) δ
    have hε0 : 0 < ε := innerErrBudget_pos (blockCount n m) hδ0
    have hε1 : ε < 1 / 4 := innerErrBudget_lt_quarter (blockCount n m) hδ1
    let B_blk : Fin (blockCount n m) →
        ValueAlg (Fin n ⊕ Fin m) (Option Alph) (alphBits Alph) (alphEnc Alph) Bool :=
      fun r =>
        (largePatternAlg (Alph := Alph) (n := 2 * m - 1) hm (by omega) (by omega) k ε).reindexOracle
          (blockEmbed hm h2m r) (blockEmbed_injective hm h2m r) false
    obtain ⟨hbad, hcomp⟩ := searchSubroutine_spec hbc B_blk hδ0 hδ1 (inputTable A B)
    refine ⟨?_, ?_⟩
    · intro hmatch
      obtain ⟨r₀, hr₀⟩ := (hasWildcardMatch_iff_exists_block A B hm h2m).mp hmatch
      have hwc_r : totalWildcards (blockSubword A hm h2m r₀) B ≤ k :=
        (totalWildcards_blockSubword_le A B hm h2m r₀).trans hwc
      have hgood : (1 / 2 : ℝ) ≤ (B_blk r₀).prob (inputTable A B) (· = true) := by
        dsimp only [B_blk]
        rw [ValueAlg.prob_reindexOracle, inputTable_comp_blockEmbed]
        have hsp := (largePatternAlg_spec (n := 2 * m - 1) hm (by omega) (by omega)
          hε0 (by linarith) (blockSubword A hm h2m r₀) B hwc_r).1 hr₀
        linarith
      have hnone := hcomp ⟨r₀, hgood⟩
      rw [ValueAlg.prob_map]
      have hc := ValueAlg.prob_compl (searchSubroutine (blockCount n m) hbc B_blk δ)
        (inputTable A B) (· = none)
      have heq := ValueAlg.prob_congr (searchSubroutine (blockCount n m) hbc B_blk δ)
        (inputTable A B) (P := fun o => ¬ o = none) (Q := fun o => o.isSome = true)
        (fun o => by cases o <;> simp)
      linarith
    · intro hnomatch
      rw [ValueAlg.prob_map]
      have heq := ValueAlg.prob_congr (searchSubroutine (blockCount n m) hbc B_blk δ)
        (inputTable A B) (P := fun o => o.isSome = true)
        (Q := fun o => ∃ r, o = some r ∧ True) (fun o => by cases o <;> simp)
      rw [heq]
      have hle := hbad (fun _ => True) ε hε0.le fun r _ => by
        dsimp only [B_blk]
        rw [ValueAlg.prob_reindexOracle, inputTable_comp_blockEmbed]
        have hwc_r : totalWildcards (blockSubword A hm h2m r) B ≤ k :=
          (totalWildcards_blockSubword_le A B hm h2m r).trans hwc
        have hno_r : ¬ HasWildcardMatch (blockSubword A hm h2m r) B := fun hr =>
          hnomatch ((hasWildcardMatch_iff_exists_block A B hm h2m).mpr ⟨r, hr⟩)
        exact (largePatternAlg_spec (n := 2 * m - 1) hm (by omega) (by omega)
          hε0 (by linarith) (blockSubword A hm h2m r) B hwc_r).2 hno_r
      linarith [innerErrBudget_mul_le (blockCount n m) hδ0]

/-! ### Wildcard Estimation on `(A, B)` (Section 3.3, `main.tex:275`) -/

/-- Flattened index embedding `Fin (n + m) → Fin n ⊕ Fin m` for `estimateWildcards`. -/
@[expose] def concatIdx (n m : ℕ) (j : Fin (n + m)) : Fin n ⊕ Fin m :=
  if h : j.1 < n then Sum.inl ⟨j.1, h⟩ else Sum.inr ⟨j.1 - n, by omega⟩

omit [Fintype Alph] [DecidableEq Alph] in
private theorem weight_concatIdx_isNone {n m : ℕ}
    (A : Fin n → Option Alph) (B : Fin m → Option Alph) :
    weight (fun j : Fin (n + m) => (inputTable A B (concatIdx n m j)).isNone) =
      totalWildcards A B := by
  rw [totalWildcards_eq_add, wildcardCount_eq_card, wildcardCount_eq_card]
  unfold weight
  have hdisj :
      Disjoint
        (univ.filter fun j : Fin (n + m) =>
          (inputTable A B (concatIdx n m j)).isNone = true ∧ j.1 < n)
        (univ.filter fun j : Fin (n + m) =>
          (inputTable A B (concatIdx n m j)).isNone = true ∧ ¬ j.1 < n) := by
    rw [Finset.disjoint_filter]; intro j _ h1 h2; exact h2.2 h1.2
  have hunion :
      (univ.filter fun j : Fin (n + m) => (inputTable A B (concatIdx n m j)).isNone = true) =
      (univ.filter fun j : Fin (n + m) =>
          (inputTable A B (concatIdx n m j)).isNone = true ∧ j.1 < n) ∪
      (univ.filter fun j : Fin (n + m) =>
          (inputTable A B (concatIdx n m j)).isNone = true ∧ ¬ j.1 < n) := by
    ext j; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
  rw [hunion, card_union_of_disjoint hdisj]
  congr 1
  · refine Finset.card_bij (fun j hj => (⟨j.1, (mem_filter.mp hj).2.2⟩ : Fin n)) ?_ ?_ ?_
    · intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      have h1 := hj.1
      dsimp only [concatIdx] at h1
      rw [dite_eq_left hj.2] at h1
      simpa [inputTable_inl] using h1
    · intro a _ b _ hab; exact Fin.ext (Fin.mk.inj hab)
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      refine ⟨⟨i.1, by omega⟩, ?_, Fin.ext rfl⟩
      rw [mem_filter]
      refine ⟨mem_univ _, ?_, i.2⟩
      dsimp only [concatIdx]
      rw [dite_eq_left i.2]
      simp [inputTable_inl, hi]
  · refine Finset.card_bij (fun j hj =>
      (⟨j.1 - n, by have := (mem_filter.mp hj).2.2; omega⟩ : Fin m)) ?_ ?_ ?_
    · intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      have h1 := hj.1
      dsimp only [concatIdx] at h1
      rw [dite_eq_right hj.2] at h1
      simpa [inputTable_inr] using h1
    · intro a ha b hb hab
      simp only [mem_filter, mem_univ, true_and] at ha hb
      have hv : a.1 - n = b.1 - n := Fin.mk.inj hab
      exact Fin.ext (by omega)
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      refine ⟨⟨n + i.1, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
      rw [mem_filter]
      have hge : ¬ (n + i.1 < n) := by omega
      refine ⟨mem_univ _, ?_, hge⟩
      dsimp only [concatIdx]
      rw [dite_eq_right hge]
      simp [inputTable_inr, hi]

omit [DecidableEq Alph] in
/-- Stage 1 wildcard-count estimator on `(A, B)` (`main.tex:285-287`), capped at `n + m`
so the output lives in `Fin (n + m + 1)`. -/
noncomputable def wildcardEstimateAlg {n m : ℕ} (hm : 1 ≤ m) (δ : ℝ) :
    ValueAlg (Fin n ⊕ Fin m) (Option Alph) (alphBits Alph) (alphEnc Alph) (Fin (n + m + 1)) :=
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inr ⟨0, by omega⟩⟩
  (estimateWildcards (enc := alphEnc Alph) (show 0 < n + m by omega)
    (concatIdx n m) (fun _ d => d.isNone) δ).map fun k' => ⟨min k'.1 (n + m), by omega⟩

omit [DecidableEq Alph] in
private theorem wildcardEstimateAlg_spec {n m : ℕ} (hm : 1 ≤ m)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (A : Fin n → Option Alph) (B : Fin m → Option Alph) :
    1 - δ ≤ (wildcardEstimateAlg (Alph := Alph) (n := n) hm δ).prob (inputTable A B)
      (fun k' => totalWildcards A B ≤ k'.1 ∧ k'.1 ≤ 2 * totalWildcards A B) := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inr ⟨0, by omega⟩⟩
  unfold wildcardEstimateAlg
  rw [ValueAlg.prob_map]
  have hsp := estimateWildcards_spec (enc := alphEnc Alph) (show 0 < n + m by omega)
    (concatIdx n m) (fun _ d => d.isNone) hδ0 hδ1 (inputTable A B)
  rw [weight_concatIdx_isNone] at hsp
  have hwc_le : totalWildcards A B ≤ n + m := totalWildcards_le A B
  exact hsp.trans (ValueAlg.prob_mono _ _ fun k' hk' => ⟨le_min hk'.1 hwc_le,
    (min_le_left _ _).trans hk'.2⟩)

omit [DecidableEq Alph] in
private theorem queries_wildcardEstimateAlg {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ((wildcardEstimateAlg (Alph := Alph) (n := n) hm δ).queries : ℝ) ≤
      10 ^ 10 * Real.sqrt n * (Real.log ((n + 1 : ℝ) / δ) + 2) := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inr ⟨0, by omega⟩⟩
  unfold wildcardEstimateAlg
  rw [ValueAlg.queries_map]
  set L := Real.log ((n + 1 : ℝ) / δ) + 2
  have hL2 : (2 : ℝ) ≤ L := by
    have : 0 ≤ Real.log ((n + 1 : ℝ) / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
    linarith
  have hq := queries_estimateWildcards (enc := alphEnc Alph) (show 0 < n + m by omega)
    (concatIdx n m) (fun _ d => d.isNone) hδ0 hδ1
  have hsq : Real.sqrt (n + m : ℕ) ≤ 2 * Real.sqrt n := by
    calc Real.sqrt (n + m : ℕ) ≤ Real.sqrt (4 * (n : ℝ)) :=
          Real.sqrt_le_sqrt (by exact_mod_cast (show n + m ≤ 4 * n by omega))
      _ = 2 * Real.sqrt n := by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hreps : (searchReps (δ / 2) : ℝ) ≤ 10 * L := by
    have hlog : Real.log (1 / (δ / 2)) ≤ Real.log ((n + 1 : ℝ) / δ) + 1 := by
      rw [show (1 : ℝ) / (δ / 2) = 2 * (1 / δ) by ring, Real.log_mul (by norm_num) (by positivity)]
      have h1 : Real.log (1 / δ) ≤ Real.log ((n + 1 : ℝ) / δ) :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hδ0.le)
      linarith [log_two_le_one]
    linarith [searchReps_le_real (show 0 < δ / 2 by positivity) (by linarith)]
  have hgrid_log :
      Real.log (2 * ((estGridMax (n + m) + 2 : ℕ) : ℝ) / δ) + 1 ≤ 4 * L := by
    have hclog : (Nat.clog 2 (n + m + 1) : ℝ) ≤ 2 * (Real.log (n + m : ℕ) + 2) :=
      clog_le_real (by omega)
    have hlognm : Real.log (n + m : ℕ) ≤ Real.log ((n + 1 : ℝ) / δ) + 1 := by
      have hle : ((n + m : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℝ) / δ) := by
        have h1 : ((n + m : ℕ) : ℝ) ≤ 2 * (n + 1 : ℝ) := by
          exact_mod_cast (show n + m ≤ 2 * (n + 1) by omega)
        have h2 : (n + 1 : ℝ) ≤ (n + 1 : ℝ) / δ := by rw [le_div_iff₀ hδ0]; nlinarith
        linarith
      calc Real.log (n + m : ℕ) ≤ Real.log (2 * ((n + 1 : ℝ) / δ)) :=
            Real.log_le_log (by positivity) hle
        _ = Real.log 2 + Real.log ((n + 1 : ℝ) / δ) := Real.log_mul (by norm_num) (by positivity)
        _ ≤ Real.log ((n + 1 : ℝ) / δ) + 1 := by linarith [log_two_le_one]
    have hG_le : ((estGridMax (n + m) + 2 : ℕ) : ℝ) ≤ 12 * L := by
      rw [estGridMax_eq]; push_cast; linarith
    have harg : 2 * ((estGridMax (n + m) + 2 : ℕ) : ℝ) / δ ≤ 64 * (((n + 1 : ℝ) / δ) ^ 2) := by
      have hL_le : L ≤ (n + 1 : ℝ) / δ + 2 := by
        linarith [Real.log_le_sub_one_of_pos (show 0 < (n + 1 : ℝ) / δ by positivity)]
      have hgt : (1 : ℝ) ≤ (n + 1 : ℝ) / δ := by rw [one_le_div hδ0]; linarith
      calc 2 * ((estGridMax (n + m) + 2 : ℕ) : ℝ) / δ
          ≤ 24 * (3 * ((n + 1 : ℝ) / δ)) / δ := by
            exact div_le_div_of_nonneg_right (by linarith) hδ0.le
        _ = 72 * ((n + 1 : ℝ) / δ ^ 2) := by ring
        _ ≤ 64 * (((n + 1 : ℝ) / δ) ^ 2) := by
            rw [div_pow, ← mul_div_assoc, ← mul_div_assoc]
            have h2n : (2 : ℝ) ≤ n + 1 := by exact_mod_cast (show 2 ≤ n + 1 by omega)
            have hnum : 72 * (n + 1 : ℝ) ≤ 64 * (n + 1 : ℝ) ^ 2 := by nlinarith
            exact div_le_div_of_nonneg_right hnum (sq_nonneg δ)
    have hlog64 : Real.log 64 ≤ 6 := log_le_of_le_two_pow (by norm_num) (by norm_num)
    calc Real.log (2 * ((estGridMax (n + m) + 2 : ℕ) : ℝ) / δ) + 1
        ≤ Real.log (64 * (((n + 1 : ℝ) / δ) ^ 2)) + 1 := by
          linarith [Real.log_le_log (by positivity) harg]
      _ = Real.log 64 + 2 * Real.log ((n + 1 : ℝ) / δ) + 1 := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
      _ ≤ 4 * L := by linarith
  have hn1 : (1 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)]; exact_mod_cast (show 1 ≤ n by omega)
  have h1 : (searchReps (δ / 2) : ℝ) * (2 * (10 + 4 * Real.sqrt (n + m : ℕ) + 8)) ≤
      (10 * L) * (52 * Real.sqrt n) :=
    mul_le_mul hreps (by linarith) (by positivity) (by positivity)
  have h2 : 368640016 * Real.sqrt (n + m : ℕ) *
      (Real.log (2 * ((estGridMax (n + m) + 2 : ℕ) : ℝ) / δ) + 1) ≤
      368640016 * (2 * Real.sqrt n) * (4 * L) := by
    have hlog_nn : 0 ≤ Real.log (2 * ((estGridMax (n + m) + 2 : ℕ) : ℝ) / δ) + 1 := by
      have : 0 ≤ Real.log (2 * ((estGridMax (n + m) + 2 : ℕ) : ℝ) / δ) := by
        refine Real.log_nonneg ?_; rw [one_le_div hδ0]
        have : (2 : ℝ) ≤ ((estGridMax (n + m) + 2 : ℕ) : ℝ) := by
          exact_mod_cast (show 2 ≤ _ by omega)
        linarith
      linarith
    gcongr
  have hnn : 0 ≤ Real.sqrt n * L := by positivity
  exact hq.trans (by linarith)

/-! ### Helper for Error Budget `δ = n ^ (-c)` -/

private theorem rpow_neg_budget_bounds {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) :
    (0 : ℝ) < (n : ℝ) ^ (-c) ∧ (n : ℝ) ^ (-c) < 1 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨Real.rpow_pos_of_pos hn_pos (-c), ?_⟩
  rw [Real.rpow_neg hn_pos.le, inv_lt_one_iff₀]
  exact Or.inr (Real.one_lt_rpow (by linarith) hc)

private theorem log_budget_rpow_le {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) :
    Real.log ((n + 1 : ℝ) / ((n : ℝ) ^ (-c) / 2)) + 2 ≤ (c + 2) * (Real.log n + 2) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have harg : (n + 1 : ℝ) / ((n : ℝ) ^ (-c) / 2) ≤ 4 * (n : ℝ) ^ (c + 1) := by
    rw [div_div_eq_mul_div, Real.rpow_neg hn_pos.le, div_inv_eq_mul,
      Real.rpow_add hn_pos, Real.rpow_one]
    have hpow_pos : 0 < (n : ℝ) ^ c := Real.rpow_pos_of_pos hn_pos c
    nlinarith
  have hlog4 : Real.log 4 ≤ 2 := log_le_of_le_two_pow (by norm_num) (by norm_num)
  calc Real.log ((n + 1 : ℝ) / ((n : ℝ) ^ (-c) / 2)) + 2
      ≤ Real.log (4 * (n : ℝ) ^ (c + 1)) + 2 := by
        linarith [Real.log_le_log (by positivity) harg]
    _ = Real.log 4 + (c + 1) * Real.log n + 2 := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hn_pos]
    _ ≤ (c + 2) * (Real.log n + 2) := by nlinarith

/-! ### Headline Theorems (Theorem 3.4, `main.tex:285-287`, and General Wildcards,
  `main.tex:190`) -/

/-- **Theorem 3.4 (Known Wildcard Bound, `arXiv:2507.13885`, `main.tex:285-287`)**:
For any finite alphabet `Alph`, text length `n ≥ 2`, pattern length `1 ≤ m ≤ n`, wildcard upper
bound `k` with `√n ≤ k`, and error exponent `c > 0`, there is a coherent quantum value-query
algorithm `(W, T, U, ψ₀, accept)` in `Cslib.Quantum.runValue` making
`T ≤ C * √(n * k) * (c + 2)^4 * (log n + 2)^4` oracle queries (with a universal constant `C`)
that decides `HasWildcardMatch A B` with two-sided error at most `n ^ (-c)` for every pair
`(A, B)` with `totalWildcards A B ≤ k`. -/
theorem quantum_pattern_matching_known_bound :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Alph : Type) [Fintype Alph] [DecidableEq Alph]
      (n m k : ℕ) (_hn : 2 ≤ n) (_hm : 1 ≤ m) (_hmn : m ≤ n)
      (_hk : Real.sqrt n ≤ k) (c : ℝ) (_hc : 0 < c),
      ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
        (T : ℕ)
        (U : ℕ → ValueState (Fin n ⊕ Fin m) (BitString (alphBits Alph)) W →ₗᵢ[ℂ]
            ValueState (Fin n ⊕ Fin m) (BitString (alphBits Alph)) W)
        (ψ₀ : ValueState (Fin n ⊕ Fin m) (BitString (alphBits Alph)) W)
        (accept : Finset ((Fin n ⊕ Fin m) × BitString (alphBits Alph) × W)),
        ‖ψ₀‖ = 1 ∧
        (T : ℝ) ≤ C * Real.sqrt ((n : ℝ) * k) * (c + 2) ^ 4 * (Real.log n + 2) ^ 4 ∧
        ∀ (A : Fin n → Option Alph) (B : Fin m → Option Alph),
          totalWildcards A B ≤ k →
          (HasWildcardMatch A B →
            1 - (n : ℝ) ^ (-c) ≤
              measureProb (runValue (xorStep (alphEnc Alph)) U ψ₀ (inputTable A B) T) accept) ∧
          (¬ HasWildcardMatch A B →
            measureProb (runValue (xorStep (alphEnc Alph)) U ψ₀ (inputTable A B) T) accept ≤
              (n : ℝ) ^ (-c)) := by
  refine ⟨10 ^ 22, by norm_num, ?_⟩
  intro Alph _ _ n m k hn hm hmn hk c hc
  set δ := (n : ℝ) ^ (-c)
  obtain ⟨hδ0, hδ1⟩ := rpow_neg_budget_bounds hn hc
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let alg := patternMatchingKnownBoundAlg (Alph := Alph) hm hmn k δ
  refine ⟨alg.Work, alg.instFintype, alg.instDecEq, alg.queries, alg.unitaries, alg.init,
    univ.filter fun p => alg.readout p = true, alg.norm_init, ?_, ?_⟩
  · have hq := queries_patternMatchingKnownBoundAlg (Alph := Alph) hm hmn hk hδ0 hδ1
    have hL_le : Real.log ((n + 1 : ℝ) / δ) + 2 ≤ (c + 2) * (Real.log n + 2) := by
      have h1 : Real.log ((n + 1 : ℝ) / δ) ≤ Real.log ((n + 1 : ℝ) / (δ / 2)) :=
        Real.log_le_log (by positivity) (by rw [div_le_div_iff₀ hδ0 (by positivity)]; nlinarith)
      linarith [log_budget_rpow_le hn hc]
    have hL_nn : 0 ≤ Real.log ((n + 1 : ℝ) / δ) + 2 := by
      have : 0 ≤ Real.log ((n + 1 : ℝ) / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
      linarith
    calc (alg.queries : ℝ)
        ≤ 10 ^ 22 * Real.sqrt ((n : ℝ) * k) * (Real.log ((n + 1 : ℝ) / δ) + 2) ^ 4 := hq
      _ ≤ 10 ^ 22 * Real.sqrt ((n : ℝ) * k) * ((c + 2) * (Real.log n + 2)) ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL_nn hL_le 4) (by positivity)
      _ = 10 ^ 22 * Real.sqrt ((n : ℝ) * k) * (c + 2) ^ 4 * (Real.log n + 2) ^ 4 := by ring
  · intro A B hwc
    exact patternMatchingKnownBoundAlg_spec hm hmn hδ0 hδ1 A B hwc

/-- **Theorem 3.4 (Full Adaptive Quantum Pattern Matching with Unknown Wildcards,
`arXiv:2507.13885`, `main.tex:285-287`)**:
For any finite alphabet `Alph`, text length `n ≥ 2`, pattern length `1 ≤ m ≤ n`, and error
exponent `c > 0`, there is a two-stage adaptive quantum value-query algorithm directly in
`Cslib.Quantum.runValue` / `Cslib.Quantum.measureProb` (Stage 1 estimates the wildcard count `k'`
in `T₁` queries; Stage 2 runs the decision algorithm parameterized by `k'` in `T₂ k'` queries)
such that for EVERY pair `(A, B)` with `√n ≤ totalWildcards A B`, the joint probability of BOTH
(i) total queries `T₁ + T₂ k' ≤ C * √(n * totalWildcards A B) * (c + 2)^4 * (log n + 2)^4` and
(ii) returning the exact truth value of `HasWildcardMatch A B` is at least `1 - n ^ (-c)`. -/
theorem quantum_pattern_matching :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Alph : Type) [Fintype Alph] [DecidableEq Alph]
      (n m : ℕ) (_hn : 2 ≤ n) (_hm : 1 ≤ m) (_hmn : m ≤ n)
      (c : ℝ) (_hc : 0 < c),
      ∃ (W₁ : Type) (_ : Fintype W₁) (_ : DecidableEq W₁)
        (T₁ : ℕ)
        (U₁ : ℕ → ValueState (Fin n ⊕ Fin m) (BitString (alphBits Alph)) W₁ →ₗᵢ[ℂ]
            ValueState (Fin n ⊕ Fin m) (BitString (alphBits Alph)) W₁)
        (ψ₁ : ValueState (Fin n ⊕ Fin m) (BitString (alphBits Alph)) W₁)
        (out₁ : (Fin n ⊕ Fin m) × BitString (alphBits Alph) × W₁ → Fin (n + m + 1))
        (W₂ : Fin (n + m + 1) → Type) (_ : ∀ k', Fintype (W₂ k')) (_ : ∀ k', DecidableEq (W₂ k'))
        (T₂ : Fin (n + m + 1) → ℕ)
        (U₂ : ∀ k', ℕ → ValueState (Fin n ⊕ Fin m) (BitString (alphBits Alph)) (W₂ k') →ₗᵢ[ℂ]
            ValueState (Fin n ⊕ Fin m) (BitString (alphBits Alph)) (W₂ k'))
        (ψ₂ : ∀ k', ValueState (Fin n ⊕ Fin m) (BitString (alphBits Alph)) (W₂ k'))
        (accept₂ : ∀ k', Finset ((Fin n ⊕ Fin m) × BitString (alphBits Alph) × W₂ k')),
        ‖ψ₁‖ = 1 ∧ (∀ k', ‖ψ₂ k'‖ = 1) ∧
        ∀ (A : Fin n → Option Alph) (B : Fin m → Option Alph),
          Real.sqrt n ≤ (totalWildcards A B : ℝ) →
          1 - (n : ℝ) ^ (-c) ≤
            ∑ k' : Fin (n + m + 1),
              if ((T₁ + T₂ k' : ℕ) : ℝ) ≤
                  C * Real.sqrt ((n : ℝ) * totalWildcards A B) *
                    (c + 2) ^ 4 * (Real.log n + 2) ^ 4 then
                measureProb (runValue (xorStep (alphEnc Alph)) U₁ ψ₁ (inputTable A B) T₁)
                    (univ.filter fun p => out₁ p = k') *
                  measureProb (runValue (xorStep (alphEnc Alph)) (U₂ k') (ψ₂ k') (inputTable A B)
                      (T₂ k'))
                    (if HasWildcardMatch A B then accept₂ k' else (accept₂ k')ᶜ)
              else 0 := by
  classical
  refine ⟨3 * 10 ^ 22, by norm_num, ?_⟩
  intro Alph _ _ n m hn hm hmn c hc
  set δ := (n : ℝ) ^ (-c)
  obtain ⟨hδ0, hδ1⟩ := rpow_neg_budget_bounds hn hc
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hδ2_0 : 0 < δ / 2 := by positivity
  have hδ2_1 : δ / 2 < 1 := by linarith
  let estAlg := wildcardEstimateAlg (Alph := Alph) (n := n) hm (δ / 2)
  let kEff : Fin (n + m + 1) → ℕ := fun k' => max k'.1 (Nat.ceil (Real.sqrt n))
  let decAlg : ∀ k' : Fin (n + m + 1),
      ValueAlg (Fin n ⊕ Fin m) (Option Alph) (alphBits Alph) (alphEnc Alph) Bool :=
    fun k' => patternMatchingKnownBoundAlg (Alph := Alph) hm hmn (kEff k') (δ / 2)
  refine ⟨estAlg.Work, estAlg.instFintype, estAlg.instDecEq, estAlg.queries, estAlg.unitaries,
    estAlg.init, estAlg.readout,
    fun k' => (decAlg k').Work, fun k' => (decAlg k').instFintype, fun k' => (decAlg k').instDecEq,
    fun k' => (decAlg k').queries, fun k' => (decAlg k').unitaries, fun k' => (decAlg k').init,
    fun k' => univ.filter fun p => (decAlg k').readout p = true,
    estAlg.norm_init, fun k' => (decAlg k').norm_init, ?_⟩
  intro A B hwc_ge
  set w := totalWildcards A B
  have hL_le := log_budget_rpow_le hn hc
  have hL_nn : 0 ≤ Real.log ((n + 1 : ℝ) / (δ / 2)) + 2 := by
    have : 0 ≤ Real.log ((n + 1 : ℝ) / (δ / 2)) :=
      Real.log_nonneg (by rw [one_le_div hδ2_0]; linarith)
    linarith
  have hL2 : (2 : ℝ) ≤ (c + 2) * (Real.log n + 2) := by
    have : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
    nlinarith
  -- Good Stage 1 outcomes: `w ≤ k' ≤ 2 * w`.
  let Good : Fin (n + m + 1) → Prop := fun k' => w ≤ k'.1 ∧ k'.1 ≤ 2 * w
  have hGood_prob : 1 - δ / 2 ≤ estAlg.prob (inputTable A B) Good :=
    wildcardEstimateAlg_spec hm hδ2_0 hδ2_1 A B
  -- For every good `k'`, both total queries and Stage 2 correctness hold!
  have hGood_ok (k' : Fin (n + m + 1)) (hk' : Good k') :
      (((estAlg.queries + (decAlg k').queries : ℕ) : ℝ) ≤
        3 * 10 ^ 22 * Real.sqrt ((n : ℝ) * w) * (c + 2) ^ 4 * (Real.log n + 2) ^ 4) ∧
      1 - δ / 2 ≤
        measureProb (runValue (xorStep (alphEnc Alph)) (decAlg k').unitaries (decAlg k').init
            (inputTable A B) (decAlg k').queries)
          (if HasWildcardMatch A B then univ.filter fun p => (decAlg k').readout p = true
            else (univ.filter fun p => (decAlg k').readout p = true)ᶜ) := by
    have hkEff_ge_sqrt : Real.sqrt n ≤ (kEff k' : ℝ) := by
      have : (Nat.ceil (Real.sqrt n) : ℝ) ≤ kEff k' := by exact_mod_cast le_max_right k'.1 _
      exact (Nat.le_ceil _).trans this
    have hkEff_ge_w : w ≤ kEff k' := hk'.1.trans (le_max_left _ _)
    have hkEff_le_2w : kEff k' ≤ 2 * w := by
      refine max_le hk'.2 ?_
      have hceil_le : Nat.ceil (Real.sqrt n) ≤ w := Nat.ceil_le.mpr hwc_ge
      omega
    refine ⟨?_, ?_⟩
    · have hq1 := queries_wildcardEstimateAlg (Alph := Alph) (n := n) hm hmn hδ2_0 hδ2_1
      have hq2 := queries_patternMatchingKnownBoundAlg (Alph :=
        Alph) hm hmn hkEff_ge_sqrt hδ2_0 hδ2_1
      have hw1 : (1 : ℝ) ≤ w := by
        have : (1 : ℝ) ≤ Real.sqrt n := by
          rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)]; exact_mod_cast (show 1 ≤ n by omega)
        exact this.trans hwc_ge
      have hsq1 : Real.sqrt n ≤ Real.sqrt ((n : ℝ) * w) :=
        Real.sqrt_le_sqrt (by nlinarith)
      have hsq2 : Real.sqrt ((n : ℝ) * kEff k') ≤ 2 * Real.sqrt ((n : ℝ) * w) := by
        calc Real.sqrt ((n : ℝ) * kEff k')
            ≤ Real.sqrt (4 * ((n : ℝ) * w)) := by
              refine Real.sqrt_le_sqrt ?_
              have : (kEff k' : ℝ) ≤ 2 * w := by exact_mod_cast hkEff_le_2w
              nlinarith
          _ = 2 * Real.sqrt ((n : ℝ) * w) := by
              rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have hL1_le : Real.log ((n + 1 : ℝ) / (δ / 2)) + 2 ≤ ((c + 2) * (Real.log n + 2)) ^ 4 := by
        have h1 : (c + 2) * (Real.log n + 2) ≤ ((c + 2) * (Real.log n + 2)) ^ 4 := by
          have : (1 : ℝ) ≤ ((c + 2) * (Real.log n + 2)) ^ 3 := one_le_pow₀ (by linarith)
          nlinarith
        linarith
      have hL4_le : (Real.log ((n + 1 : ℝ) / (δ / 2)) + 2) ^ 4 ≤
          ((c + 2) * (Real.log n + 2)) ^ 4 := pow_le_pow_left₀ hL_nn hL_le 4
      have hq1' : (estAlg.queries : ℝ) ≤
          10 ^ 10 * Real.sqrt ((n : ℝ) * w) * ((c + 2) * (Real.log n + 2)) ^ 4 := by
        calc (estAlg.queries : ℝ)
            ≤ 10 ^ 10 * Real.sqrt n * (Real.log ((n + 1 : ℝ) / (δ / 2)) + 2) := hq1
          _ ≤ 10 ^ 10 * Real.sqrt ((n : ℝ) * w) * ((c + 2) * (Real.log n + 2)) ^ 4 := by gcongr
      have hq2' : ((decAlg k').queries : ℝ) ≤
          2 * 10 ^ 22 * Real.sqrt ((n : ℝ) * w) * ((c + 2) * (Real.log n + 2)) ^ 4 := by
        calc ((decAlg k').queries : ℝ)
            ≤ 10 ^ 22 * Real.sqrt ((n : ℝ) * kEff k') *
                (Real.log ((n + 1 : ℝ) / (δ / 2)) + 2) ^ 4 := hq2
          _ ≤ 10 ^ 22 * (2 * Real.sqrt ((n : ℝ) * w)) * ((c + 2) * (Real.log n + 2)) ^ 4 := by
              gcongr
          _ = 2 * 10 ^ 22 * Real.sqrt ((n : ℝ) * w) * ((c + 2) * (Real.log n + 2)) ^ 4 := by ring
      have heq_rhs :
          3 * 10 ^ 22 * Real.sqrt ((n : ℝ) * w) * (c + 2) ^ 4 * (Real.log n + 2) ^ 4 =
          3 * 10 ^ 22 * Real.sqrt ((n : ℝ) * w) * ((c + 2) * (Real.log n + 2)) ^ 4 := by ring
      rw [Nat.cast_add, heq_rhs]
      have hnn : 0 ≤ Real.sqrt ((n : ℝ) * w) * ((c + 2) * (Real.log n + 2)) ^ 4 := by positivity
      linarith
    · have hsp := patternMatchingKnownBoundAlg_spec (Alph := Alph) hm hmn (k := kEff k')
        hδ2_0 hδ2_1 A B hkEff_ge_w
      by_cases hmatch : HasWildcardMatch A B
      · rw [ite_eq_left hmatch]
        exact hsp.1 hmatch
      · rw [ite_eq_right hmatch]
        have hcomp :
            measureProb ((decAlg k').finalState (inputTable A B))
                (univ.filter fun p => (decAlg k').readout p = true)ᶜ =
              1 - (decAlg k').prob (inputTable A B) (· = true) := by
          have hc := (decAlg k').prob_compl (inputTable A B) (· = true)
          have hfeq : (univ.filter fun p => (decAlg k').readout p = true)ᶜ =
              univ.filter fun p => ¬ (decAlg k').readout p = true := by
            ext p; simp
          rw [hfeq]; exact hc
        have hle := hsp.2 hmatch
        change 1 - δ / 2 ≤ measureProb ((decAlg k').finalState (inputTable A B)) _
        rw [hcomp]
        linarith
  -- Sum over `Good k'` and apply the union bound `(1 - δ / 2)^2 ≥ 1 - δ`!
  have hsum_ge :
      (∑ k' ∈ univ.filter Good,
        measureProb (estAlg.finalState (inputTable A B))
          (univ.filter fun p => estAlg.readout p = k')) * (1 - δ / 2) ≤
      ∑ k' : Fin (n + m + 1),
        if ((estAlg.queries + (decAlg k').queries : ℕ) : ℝ) ≤
            3 * 10 ^ 22 * Real.sqrt ((n : ℝ) * w) * (c + 2) ^ 4 * (Real.log n + 2) ^ 4 then
          measureProb (estAlg.finalState (inputTable A B))
            (univ.filter fun p => estAlg.readout p = k') *
            measureProb ((decAlg k').finalState (inputTable A B))
              (if HasWildcardMatch A B then univ.filter fun p => (decAlg k').readout p = true
                else (univ.filter fun p => (decAlg k').readout p = true)ᶜ)
        else 0 := by
    rw [Finset.sum_mul]
    calc ∑ k' ∈ univ.filter Good,
          measureProb (estAlg.finalState (inputTable A B)) (univ.filter fun p => estAlg.readout p =
            k') *
            (1 - δ / 2)
        ≤ ∑ k' ∈ univ.filter Good,
            if ((estAlg.queries + (decAlg k').queries : ℕ) : ℝ) ≤
                3 * 10 ^ 22 * Real.sqrt ((n : ℝ) * w) * (c + 2) ^ 4 * (Real.log n + 2) ^ 4 then
              measureProb (estAlg.finalState (inputTable A B))
                  (univ.filter fun p => estAlg.readout p = k') *
                measureProb ((decAlg k').finalState (inputTable A B))
                  (if HasWildcardMatch A B then univ.filter fun p => (decAlg k').readout p = true
                    else (univ.filter fun p => (decAlg k').readout p = true)ᶜ)
            else 0 := by
          refine sum_le_sum fun k' hk' => ?_
          have hG : Good k' := (mem_filter.mp hk').2
          obtain ⟨hq_ok, hp_ok⟩ := hGood_ok k' hG
          rw [ite_eq_left hq_ok]
          exact mul_le_mul_of_nonneg_left hp_ok (measureProb_nonneg _ _)
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k' _ _ => ?_
          by_cases hq : ((estAlg.queries + (decAlg k').queries : ℕ) : ℝ) ≤
              3 * 10 ^ 22 * Real.sqrt ((n : ℝ) * w) * (c + 2) ^ 4 * (Real.log n + 2) ^ 4
          · rw [ite_eq_left hq]
            exact mul_nonneg (measureProb_nonneg _ _) (measureProb_nonneg _ _)
          · rw [ite_eq_right hq]
  have hsum_eq_prob :
      (∑ k' ∈ univ.filter Good,
        measureProb (estAlg.finalState (inputTable A B))
          (univ.filter fun p => estAlg.readout p = k')) = estAlg.prob (inputTable A B) Good :=
    (estAlg.prob_eq_sum_pointwise (inputTable A B) Good).symm
  rw [hsum_eq_prob] at hsum_ge
  have hmul_ge : (1 - δ / 2) * (1 - δ / 2) ≤ estAlg.prob (inputTable A B) Good * (1 - δ / 2) :=
    mul_le_mul_of_nonneg_right hGood_prob (by linarith)
  have hsq_ge : 1 - δ ≤ (1 - δ / 2) * (1 - δ / 2) := by nlinarith
  exact hsq_ge.trans (hmul_ge.trans hsum_ge)

/-- **Arbitrary-Wildcard Corollary (`arXiv:2507.13885`, `main.tex:190`)**:
The same two-stage adaptive quantum algorithm works for EVERY pair `(A, B)` with arbitrary
wildcard count `totalWildcards A B` (without assuming `√n ≤ totalWildcards A B`), achieving query
bound `C * √(n * max(totalWildcards A B, √n)) * (c + 2)^4 * (log n + 2)^4` and correctness
probability `≥ 1 - n ^ (-c)`. -/
theorem quantum_pattern_matching_general_wildcards :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Alph : Type) [Fintype Alph] [DecidableEq Alph]
      (n m : ℕ) (_hn : 2 ≤ n) (_hm : 1 ≤ m) (_hmn : m ≤ n)
      (c : ℝ) (_hc : 0 < c),
      ∃ (W₁ : Type) (_ : Fintype W₁) (_ : DecidableEq W₁)
        (T₁ : ℕ)
        (U₁ : ℕ → ValueState (Fin n ⊕ Fin m) (BitString (alphBits Alph)) W₁ →ₗᵢ[ℂ]
            ValueState (Fin n ⊕ Fin m) (BitString (alphBits Alph)) W₁)
        (ψ₁ : ValueState (Fin n ⊕ Fin m) (BitString (alphBits Alph)) W₁)
        (out₁ : (Fin n ⊕ Fin m) × BitString (alphBits Alph) × W₁ → Fin (n + m + 1))
        (W₂ : Fin (n + m + 1) → Type) (_ : ∀ k', Fintype (W₂ k')) (_ : ∀ k', DecidableEq (W₂ k'))
        (T₂ : Fin (n + m + 1) → ℕ)
        (U₂ : ∀ k', ℕ → ValueState (Fin n ⊕ Fin m) (BitString (alphBits Alph)) (W₂ k') →ₗᵢ[ℂ]
            ValueState (Fin n ⊕ Fin m) (BitString (alphBits Alph)) (W₂ k'))
        (ψ₂ : ∀ k', ValueState (Fin n ⊕ Fin m) (BitString (alphBits Alph)) (W₂ k'))
        (accept₂ : ∀ k', Finset ((Fin n ⊕ Fin m) × BitString (alphBits Alph) × W₂ k')),
        ‖ψ₁‖ = 1 ∧ (∀ k', ‖ψ₂ k'‖ = 1) ∧
        ∀ (A : Fin n → Option Alph) (B : Fin m → Option Alph),
          1 - (n : ℝ) ^ (-c) ≤
            ∑ k' : Fin (n + m + 1),
              if ((T₁ + T₂ k' : ℕ) : ℝ) ≤
                  C * Real.sqrt ((n : ℝ) * max (totalWildcards A B : ℝ) (Real.sqrt n)) *
                    (c + 2) ^ 4 * (Real.log n + 2) ^ 4 then
                measureProb (runValue (xorStep (alphEnc Alph)) U₁ ψ₁ (inputTable A B) T₁)
                    (univ.filter fun p => out₁ p = k') *
                  measureProb (runValue (xorStep (alphEnc Alph)) (U₂ k') (ψ₂ k') (inputTable A B)
                      (T₂ k'))
                    (if HasWildcardMatch A B then accept₂ k' else (accept₂ k')ᶜ)
              else 0 := by
  classical
  refine ⟨3 * 10 ^ 22, by norm_num, ?_⟩
  intro Alph _ _ n m hn hm hmn c hc
  set δ := (n : ℝ) ^ (-c)
  obtain ⟨hδ0, hδ1⟩ := rpow_neg_budget_bounds hn hc
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hδ2_0 : 0 < δ / 2 := by positivity
  have hδ2_1 : δ / 2 < 1 := by linarith
  let estAlg := wildcardEstimateAlg (Alph := Alph) (n := n) hm (δ / 2)
  let kEff : Fin (n + m + 1) → ℕ := fun k' => max k'.1 (Nat.ceil (Real.sqrt n))
  let decAlg : ∀ k' : Fin (n + m + 1),
      ValueAlg (Fin n ⊕ Fin m) (Option Alph) (alphBits Alph) (alphEnc Alph) Bool :=
    fun k' => patternMatchingKnownBoundAlg (Alph := Alph) hm hmn (kEff k') (δ / 2)
  refine ⟨estAlg.Work, estAlg.instFintype, estAlg.instDecEq, estAlg.queries, estAlg.unitaries,
    estAlg.init, estAlg.readout,
    fun k' => (decAlg k').Work, fun k' => (decAlg k').instFintype, fun k' => (decAlg k').instDecEq,
    fun k' => (decAlg k').queries, fun k' => (decAlg k').unitaries, fun k' => (decAlg k').init,
    fun k' => univ.filter fun p => (decAlg k').readout p = true,
    estAlg.norm_init, fun k' => (decAlg k').norm_init, ?_⟩
  intro A B
  set w := totalWildcards A B
  set wEff : ℝ := max (w : ℝ) (Real.sqrt n)
  have hL_le := log_budget_rpow_le hn hc
  have hL_nn : 0 ≤ Real.log ((n + 1 : ℝ) / (δ / 2)) + 2 := by
    have : 0 ≤ Real.log ((n + 1 : ℝ) / (δ / 2)) :=
      Real.log_nonneg (by rw [one_le_div hδ2_0]; linarith)
    linarith
  have hL2 : (2 : ℝ) ≤ (c + 2) * (Real.log n + 2) := by
    have : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
    nlinarith
  let Good : Fin (n + m + 1) → Prop := fun k' => w ≤ k'.1 ∧ k'.1 ≤ 2 * w
  have hGood_prob : 1 - δ / 2 ≤ estAlg.prob (inputTable A B) Good :=
    wildcardEstimateAlg_spec hm hδ2_0 hδ2_1 A B
  have hGood_ok (k' : Fin (n + m + 1)) (hk' : Good k') :
      (((estAlg.queries + (decAlg k').queries : ℕ) : ℝ) ≤
        3 * 10 ^ 22 * Real.sqrt ((n : ℝ) * wEff) * (c + 2) ^ 4 * (Real.log n + 2) ^ 4) ∧
      1 - δ / 2 ≤
        measureProb (runValue (xorStep (alphEnc Alph)) (decAlg k').unitaries (decAlg k').init
            (inputTable A B) (decAlg k').queries)
          (if HasWildcardMatch A B then univ.filter fun p => (decAlg k').readout p = true
            else (univ.filter fun p => (decAlg k').readout p = true)ᶜ) := by
    have hkEff_ge_sqrt : Real.sqrt n ≤ (kEff k' : ℝ) := by
      have : (Nat.ceil (Real.sqrt n) : ℝ) ≤ kEff k' := by exact_mod_cast le_max_right k'.1 _
      exact (Nat.le_ceil _).trans this
    have hkEff_ge_w : w ≤ kEff k' := hk'.1.trans (le_max_left _ _)
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)]; exact_mod_cast (show 1 ≤ n by omega)
    have hkEff_le : (kEff k' : ℝ) ≤ 2 * wEff := by
      have hceil_lt : (Nat.ceil (Real.sqrt n) : ℝ) < Real.sqrt n + 1 :=
        Nat.ceil_lt_add_one (Real.sqrt_nonneg n)
      have h1 : (k'.1 : ℝ) ≤ 2 * wEff := by
        have : (k'.1 : ℝ) ≤ 2 * (w : ℝ) := by exact_mod_cast hk'.2
        linarith [le_max_left (w : ℝ) (Real.sqrt n)]
      have h2 : (Nat.ceil (Real.sqrt n) : ℝ) ≤ 2 * wEff := by
        linarith [le_max_right (w : ℝ) (Real.sqrt n)]
      have hcast : (kEff k' : ℝ) = max (k'.1 : ℝ) (Nat.ceil (Real.sqrt n) : ℝ) := by
        dsimp only [kEff]; push_cast; rfl
      rw [hcast]; exact max_le h1 h2
    refine ⟨?_, ?_⟩
    · have hq1 := queries_wildcardEstimateAlg (Alph := Alph) (n := n) hm hmn hδ2_0 hδ2_1
      have hq2 := queries_patternMatchingKnownBoundAlg (Alph :=
        Alph) hm hmn hkEff_ge_sqrt hδ2_0 hδ2_1
      have hwEff1 : (1 : ℝ) ≤ wEff := hsqrt_ge1.trans (le_max_right _ _)
      have hsq1 : Real.sqrt n ≤ Real.sqrt ((n : ℝ) * wEff) :=
        Real.sqrt_le_sqrt (by nlinarith)
      have hsq2 : Real.sqrt ((n : ℝ) * kEff k') ≤ 2 * Real.sqrt ((n : ℝ) * wEff) := by
        calc Real.sqrt ((n : ℝ) * kEff k')
            ≤ Real.sqrt (4 * ((n : ℝ) * wEff)) := by
              refine Real.sqrt_le_sqrt ?_; nlinarith
          _ = 2 * Real.sqrt ((n : ℝ) * wEff) := by
              rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have hL1_le : Real.log ((n + 1 : ℝ) / (δ / 2)) + 2 ≤ ((c + 2) * (Real.log n + 2)) ^ 4 := by
        have h1 : (c + 2) * (Real.log n + 2) ≤ ((c + 2) * (Real.log n + 2)) ^ 4 := by
          have : (1 : ℝ) ≤ ((c + 2) * (Real.log n + 2)) ^ 3 := one_le_pow₀ (by linarith)
          nlinarith
        linarith
      have hL4_le : (Real.log ((n + 1 : ℝ) / (δ / 2)) + 2) ^ 4 ≤
          ((c + 2) * (Real.log n + 2)) ^ 4 := pow_le_pow_left₀ hL_nn hL_le 4
      have hq1' : (estAlg.queries : ℝ) ≤
          10 ^ 10 * Real.sqrt ((n : ℝ) * wEff) * ((c + 2) * (Real.log n + 2)) ^ 4 :=
        hq1.trans (by gcongr)
      have hq2' : ((decAlg k').queries : ℝ) ≤
          2 * 10 ^ 22 * Real.sqrt ((n : ℝ) * wEff) * ((c + 2) * (Real.log n + 2)) ^ 4 := by
        calc ((decAlg k').queries : ℝ)
            ≤ 10 ^ 22 * Real.sqrt ((n : ℝ) * kEff k') *
                (Real.log ((n + 1 : ℝ) / (δ / 2)) + 2) ^ 4 := hq2
          _ ≤ 10 ^ 22 * (2 * Real.sqrt ((n : ℝ) * wEff)) * ((c + 2) * (Real.log n + 2)) ^ 4 := by
              gcongr
          _ = 2 * 10 ^ 22 * Real.sqrt ((n : ℝ) * wEff) * ((c + 2) * (Real.log n + 2)) ^ 4 := by ring
      have heq_rhs :
          3 * 10 ^ 22 * Real.sqrt ((n : ℝ) * wEff) * (c + 2) ^ 4 * (Real.log n + 2) ^ 4 =
          3 * 10 ^ 22 * Real.sqrt ((n : ℝ) * wEff) * ((c + 2) * (Real.log n + 2)) ^ 4 := by ring
      rw [Nat.cast_add, heq_rhs]
      have hnn : 0 ≤ Real.sqrt ((n : ℝ) * wEff) * ((c + 2) * (Real.log n + 2)) ^ 4 := by positivity
      linarith
    · have hsp := patternMatchingKnownBoundAlg_spec (Alph := Alph) hm hmn (k := kEff k')
        hδ2_0 hδ2_1 A B hkEff_ge_w
      by_cases hmatch : HasWildcardMatch A B
      · rw [ite_eq_left hmatch]; exact hsp.1 hmatch
      · rw [ite_eq_right hmatch]
        have hcomp :
            measureProb ((decAlg k').finalState (inputTable A B))
                (univ.filter fun p => (decAlg k').readout p = true)ᶜ =
              1 - (decAlg k').prob (inputTable A B) (· = true) := by
          have hc := (decAlg k').prob_compl (inputTable A B) (· = true)
          have hfeq : (univ.filter fun p => (decAlg k').readout p = true)ᶜ =
              univ.filter fun p => ¬ (decAlg k').readout p = true := by ext p; simp
          rw [hfeq]; exact hc
        have hle := hsp.2 hmatch
        change 1 - δ / 2 ≤ measureProb ((decAlg k').finalState (inputTable A B)) _
        rw [hcomp]; linarith
  have hsum_ge :
      (∑ k' ∈ univ.filter Good,
        measureProb (estAlg.finalState (inputTable A B))
          (univ.filter fun p => estAlg.readout p = k')) * (1 - δ / 2) ≤
      ∑ k' : Fin (n + m + 1),
        if ((estAlg.queries + (decAlg k').queries : ℕ) : ℝ) ≤
            3 * 10 ^ 22 * Real.sqrt ((n : ℝ) * wEff) * (c + 2) ^ 4 * (Real.log n + 2) ^ 4 then
          measureProb (estAlg.finalState (inputTable A B))
              (univ.filter fun p => estAlg.readout p = k') *
            measureProb ((decAlg k').finalState (inputTable A B))
              (if HasWildcardMatch A B then univ.filter fun p => (decAlg k').readout p = true
                else (univ.filter fun p => (decAlg k').readout p = true)ᶜ)
        else 0 := by
    rw [Finset.sum_mul]
    calc ∑ k' ∈ univ.filter Good,
          measureProb (estAlg.finalState (inputTable A B)) (univ.filter fun p => estAlg.readout p =
            k') *
            (1 - δ / 2)
        ≤ ∑ k' ∈ univ.filter Good,
            if ((estAlg.queries + (decAlg k').queries : ℕ) : ℝ) ≤
                3 * 10 ^ 22 * Real.sqrt ((n : ℝ) * wEff) * (c + 2) ^ 4 * (Real.log n + 2) ^ 4 then
              measureProb (estAlg.finalState (inputTable A B))
                  (univ.filter fun p => estAlg.readout p = k') *
                measureProb ((decAlg k').finalState (inputTable A B))
                  (if HasWildcardMatch A B then univ.filter fun p => (decAlg k').readout p = true
                    else (univ.filter fun p => (decAlg k').readout p = true)ᶜ)
            else 0 := by
          refine sum_le_sum fun k' hk' => ?_
          obtain ⟨hq_ok, hp_ok⟩ := hGood_ok k' (mem_filter.mp hk').2
          rw [ite_eq_left hq_ok]
          exact mul_le_mul_of_nonneg_left hp_ok (measureProb_nonneg _ _)
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k' _ _ => ?_
          by_cases hq : ((estAlg.queries + (decAlg k').queries : ℕ) : ℝ) ≤
              3 * 10 ^ 22 * Real.sqrt ((n : ℝ) * wEff) * (c + 2) ^ 4 * (Real.log n + 2) ^ 4
          · rw [ite_eq_left hq]
            exact mul_nonneg (measureProb_nonneg _ _) (measureProb_nonneg _ _)
          · rw [ite_eq_right hq]
  have hsum_eq_prob :
      (∑ k' ∈ univ.filter Good,
        measureProb (estAlg.finalState (inputTable A B))
          (univ.filter fun p => estAlg.readout p = k')) = estAlg.prob (inputTable A B) Good :=
    (estAlg.prob_eq_sum_pointwise (inputTable A B) Good).symm
  rw [hsum_eq_prob] at hsum_ge
  have hmul_ge : (1 - δ / 2) * (1 - δ / 2) ≤ estAlg.prob (inputTable A B) Good * (1 - δ / 2) :=
    mul_le_mul_of_nonneg_right hGood_prob (by linarith)
  have hsq_ge : 1 - δ ≤ (1 - δ / 2) * (1 - δ / 2) := by nlinarith
  exact hsq_ge.trans (hmul_ge.trans hsum_ge)

/-! ### Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Non-degenerate joint-hypothesis witness for Theorem 3.4 (`quantum_pattern_matching` and
`quantum_pattern_matching_known_bound`) on a non-trivial binary alphabet (`Alph = Bool`),
`n = 16`, `m = 8`, `k = 4 = √16`, `c = 1`, exhibiting BOTH a matching pair `(A₁, B₁)` and a
non-matching pair `(A₂, B₂)` each having `totalWildcards = 4 ≥ √16`. -/
theorem nonvacuity_quantum_pattern_matching :
    ∃ (A₁ A₂ : Fin 16 → Option Bool) (B₁ B₂ : Fin 8 → Option Bool),
      2 ≤ (16 : ℕ) ∧ 1 ≤ (8 : ℕ) ∧ (8 : ℕ) ≤ 16 ∧
      Real.sqrt 16 ≤ (totalWildcards A₁ B₁ : ℝ) ∧
      Real.sqrt 16 ≤ (totalWildcards A₂ B₂ : ℝ) ∧
      totalWildcards A₁ B₁ = 4 ∧
      totalWildcards A₂ B₂ = 4 ∧
      HasWildcardMatch A₁ B₁ ∧
      ¬ HasWildcardMatch A₂ B₂ := by
  let A₁ : Fin 16 → Option Bool := fun i =>
    if i.1 = 0 ∨ i.1 = 1 then none else some (i.1 % 2 == 0)
  let B₁ : Fin 8 → Option Bool := fun j =>
    if j.1 = 0 ∨ j.1 = 1 then none else some ((j.1 + 4) % 2 == 0)
  let A₂ : Fin 16 → Option Bool := fun i =>
    if i.1 = 0 ∨ i.1 = 1 then none else some true
  let B₂ : Fin 8 → Option Bool := fun j =>
    if j.1 = 0 ∨ j.1 = 1 then none else some false
  have hsqrt : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hw1 : totalWildcards A₁ B₁ = 4 := by decide
  have hw2 : totalWildcards A₂ B₂ = 4 := by decide
  refine ⟨A₁, A₂, B₁, B₂, by omega, by omega, by omega,
    by rw [hw1, hsqrt]; norm_num, by rw [hw2, hsqrt]; norm_num, hw1, hw2, ?_, ?_⟩
  · refine ⟨4, by omega, ?_⟩
    decide
  · rintro ⟨i, hi, hmatch⟩
    have hm := hmatch ⟨2, by omega⟩
    have hA : A₂ ⟨i + 2, by omega⟩ = some true := by
      dsimp only [A₂]; rw [ite_eq_right (by omega)]
    have hB : B₂ ⟨2, by omega⟩ = some false := rfl
    rw [subword_apply, hA, hB] at hm
    simp [charMatch_some_some] at hm

/-- Non-degenerate joint-hypothesis witness for Observation 3.1 (`observation_sampling`) on
`α = 1000`, `β = 1`, `δ = 1 / 10`, with both a low-weight (`weight = 1 ≤ β`) and high-weight
(`weight = 2 ≥ 2 * β`) non-constant Boolean array. -/
theorem nonvacuity_observation_sampling :
    ∃ (xLo xHi : Fin 1000 → Bool),
      (0 : ℕ) < 1000 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1000 ∧ (0 : ℝ) < (1 / 10 : ℝ) ∧
      (1 / 10 : ℝ) < 1 ∧
      (weight xLo : ℝ) ≤ 1 ∧
      2 * (1 : ℝ) ≤ (weight xHi : ℝ) := by
  refine ⟨fun i => decide (i.1 = 0), fun i => decide (i.1 < 2),
    by omega, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · have hfilt : (univ.filter fun i : Fin 1000 => decide (i.1 = 0) = true) = {⟨0, by omega⟩} := by
      ext i; simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq, mem_singleton,
        Fin.ext_iff]
    have : weight (fun i : Fin 1000 => decide (i.1 = 0)) = 1 := by
      unfold weight; rw [hfilt, Finset.card_singleton]
    rw [this]; norm_num
  · have hfilt : (univ.filter fun i : Fin 1000 => decide (i.1 < 2) = true) =
        {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      ext i; simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq, mem_insert,
        mem_singleton, Fin.ext_iff]; omega
    have : weight (fun i : Fin 1000 => decide (i.1 < 2)) = 2 := by
      unfold weight; rw [hfilt, Finset.card_pair (by decide)]
    rw [this]; norm_num

end MainAlgorithm

end Papers.arxiv_2507_13885
