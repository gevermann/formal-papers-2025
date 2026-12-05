module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmytro Fedoriaka, "Quantum Circuits for
   Elementary Cellular Automata", arXiv:2501.06648, https://arxiv.org/abs/2501.06648. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_06648.AllRules
public import Papers.arxiv_2501_06648.ReversibilityLemma
import Mathlib.Tactic.FinCases

/-!
# Proofs of Irreversibility and Complete Classification of All 256 ECA Rules (Sections 3 & 5.1)

Formalizes Section 3 (`main.tex:96-112`) and Section 5.1 (`main.tex:234-257`) of Dmytro
Fedoriaka, *Quantum Circuits for Elementary Cellular Automata* (`arXiv:2501.06648`).

First, we prove the four parametric irreversibility theorems explicitly constructed in Section 5.1
(`main.tex:243-255`) for Rules 90, 150 (periodic and fixed), and 166. Second, we prove
unconditionally for **all** `N ≥ 4` (not merely the finite sweep `N ∈ [4, 20]` of Section 3) that
all 234 rules outside `reversibleRuleSet` are irreversible under both boundary conditions, yielding
the complete characterization of reversible and quantum-circuit-implementable Elementary Cellular
Automata (`isReversible_iff_isTableReversible`, `circuitImplementable_iff_isTableReversible`).

## Main results

* `Papers.arxiv_2501_06648.rule90_fixed_irreversible_of_odd` (`main.tex:243-245`).
* `Papers.arxiv_2501_06648.rule150_periodic_irreversible_of_mod_three` (`main.tex:246-248`).
* `Papers.arxiv_2501_06648.rule150_fixed_irreversible_of_mod_three_eq_two` (`main.tex:249-251`).
* `Papers.arxiv_2501_06648.rule166_periodic_irreversible_of_even` (`main.tex:252-254`).
* `Papers.arxiv_2501_06648.irreversible_of_not_mem_reversibleRuleSet`: all 234 other rules are
  irreversible for both boundary conditions and every `N ≥ 4` (`main.tex:100`, `main.tex:236`).
* `Papers.arxiv_2501_06648.isReversible_iff_isTableReversible`: exact classification of all
  256 rules for all `N ≥ 4`.
* `Papers.arxiv_2501_06648.circuitImplementable_iff_isTableReversible`: quantum-circuit
  implementability iff `IsTableReversible` for all `N ≥ 4`.
* `Papers.arxiv_2501_06648.card_irreversibleRules_eq_234`: exact count of irreversible rules
  (`256 - 22 = 234`).
* Figure 1 concrete witnesses (`figure1a_rule170_n7_witness` through `figure1e_rule166_n9_witness`).
-/

public section

namespace Papers.arxiv_2501_06648

open Cslib.Quantum

/-! ### Section 5.1: Explicit parametric irreversibility proofs (`main.tex:243-255`) -/

/-- **Section 5.1 (`main.tex:243-245`)**: Rule 90 at fixed BC is irreversible for every odd
`N = 2k + 1`, witnessed by `[0]^{2k+1}` and `[1, 0]^k, 1` both mapping to `[0]^{2k+1}`. -/
theorem rule90_fixed_irreversible_of_odd {N : ℕ} (hOdd : Odd N) :
    ¬ IsReversible 90 .fixed N := by
  obtain ⟨k, rfl⟩ := hOdd
  intro hinj
  let a : Fin (2 * k + 1) → Bool := fun _ ↦ false
  let b : Fin (2 * k + 1) → Bool := fun i ↦ decide (i.val % 2 = 0)
  have hne : a ≠ b := by
    intro h
    have h0 := congrFun h ⟨0, by omega⟩
    simp [a, b] at h0
  have ha : ecaStep 90 .fixed (2 * k + 1) a = a := by
    funext i
    simp [ecaStep_apply, rule90_ruleBit, leftNeighbor_fixed, rightNeighbor_fixed, a]
  have hb : ecaStep 90 .fixed (2 * k + 1) b = a := by
    funext i
    simp only [ecaStep_apply, rule90_ruleBit, leftNeighbor_fixed, rightNeighbor_fixed, a, b]
    by_cases h0 : i.val = 0
    · by_cases hlast : i.val + 1 < 2 * k + 1
      · simp [h0]
      · simp [h0]
    · by_cases hlast : i.val + 1 < 2 * k + 1
      · simp only [h0, ↓reduceDIte, hlast]
        have hpar : ((i.val - 1) % 2 = 0) ↔ ((i.val + 1) % 2 = 0) := by omega
        by_cases hp : (i.val - 1) % 2 = 0
        · simp [hp, hpar.mp hp]
        · simp [hp, mt hpar.mpr hp]
      · have hi : i.val = 2 * k := by omega
        have hodd : ¬((i.val - 1) % 2 = 0) := by omega
        simp [h0, hlast, hodd]
  exact hne (hinj (ha.trans hb.symm))

/-- **Section 5.1 (`main.tex:246-248`)**: Rule 150 at periodic BC is irreversible whenever
`N ≡ 0 (mod 3)` and `N ≥ 3` (`N = 3k` with `k ≥ 1`), witnessed by `[0]^{3k}` and `[1, 1, 0]^k`
both mapping to `[0]^{3k}`. -/
theorem rule150_periodic_irreversible_of_mod_three {N : ℕ} (hN : 1 ≤ N) (hMod : N % 3 = 0) :
    ¬ IsReversible 150 .periodic N := by
  intro hinj
  let a : Fin N → Bool := fun _ ↦ false
  let b : Fin N → Bool := fun i ↦ decide (i.val % 3 ≠ 2)
  have hne : a ≠ b := by
    intro h
    have h0 := congrFun h ⟨0, by omega⟩
    simp [a, b] at h0
  have ha : ecaStep 150 .periodic N a = a := by
    funext i
    simp [ecaStep_apply, rule150_ruleBit, leftNeighbor_periodic, rightNeighbor_periodic, a]
  have hb : ecaStep 150 .periodic N b = a := by
    funext i
    simp only [ecaStep_apply, rule150_ruleBit, leftNeighbor_periodic, rightNeighbor_periodic, a, b]
    have hmod_l : ((i.val + N - 1) % N) % 3 = (i.val + 2) % 3 := by
      have hsub : (i.val + N - 1) % N = if i.val = 0 then N - 1 else i.val - 1 := by
        by_cases h0 : i.val = 0
        · simp only [h0, ↓reduceIte, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        · simp only [h0, ↓reduceIte]
          have : i.val + N - 1 = (i.val - 1) + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hsub]
      split_ifs <;> omega
    have hmod_r : ((i.val + 1) % N) % 3 = (i.val + 1) % 3 := by
      have hsub : (i.val + 1) % N = if i.val + 1 < N then i.val + 1 else 0 := by
        by_cases hlt : i.val + 1 < N
        · simp only [hlt, ↓reduceIte]; exact Nat.mod_eq_of_lt hlt
        · simp only [hlt, ↓reduceIte]
          have : i.val + 1 = N := by omega
          rw [this, Nat.mod_self]
      rw [hsub]
      split_ifs <;> omega
    rw [hmod_l, hmod_r]
    have h3 : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
    rcases h3 with hm | hm | hm
    · have h1 : (i.val + 2) % 3 = 2 := by omega
      have h2 : (i.val + 1) % 3 = 1 := by omega
      simp [hm, h1, h2]
    · have h1 : (i.val + 2) % 3 = 0 := by omega
      have h2 : (i.val + 1) % 3 = 2 := by omega
      simp [hm, h1, h2]
    · have h1 : (i.val + 2) % 3 = 1 := by omega
      have h2 : (i.val + 1) % 3 = 0 := by omega
      simp [hm, h1, h2]
  exact hne (hinj (ha.trans hb.symm))

/-- **Section 5.1 (`main.tex:249-251`)**: Rule 150 at fixed BC is irreversible whenever
`N ≡ 2 (mod 3)`, witnessed by `[0]^{3k+2}` and `[1, 1, 0]^k, 1, 1` both mapping to `[0]^{3k+2}`. -/
theorem rule150_fixed_irreversible_of_mod_three_eq_two {N : ℕ} (hMod : N % 3 = 2) :
    ¬ IsReversible 150 .fixed N := by
  have hN : 2 ≤ N := by omega
  intro hinj
  let a : Fin N → Bool := fun _ ↦ false
  let b : Fin N → Bool := fun i ↦ decide (i.val % 3 ≠ 2)
  have hne : a ≠ b := by
    intro h
    have h0 := congrFun h ⟨0, by omega⟩
    simp [a, b] at h0
  have ha : ecaStep 150 .fixed N a = a := by
    funext i
    simp [ecaStep_apply, rule150_ruleBit, leftNeighbor_fixed, rightNeighbor_fixed, a]
  have hb : ecaStep 150 .fixed N b = a := by
    funext i
    simp only [ecaStep_apply, rule150_ruleBit, leftNeighbor_fixed, rightNeighbor_fixed, a, b]
    by_cases h0 : i.val = 0
    · have h1lt : 1 < N := by omega
      simp [h0, h1lt]
    · by_cases hlast : i.val + 1 < N
      · simp only [h0, ↓reduceDIte, hlast]
        have h3 : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
        rcases h3 with hm | hm | hm
        · have h1 : (i.val - 1) % 3 = 2 := by omega
          have h2 : (i.val + 1) % 3 = 1 := by omega
          simp [hm, h1, h2]
        · have h1 : (i.val - 1) % 3 = 0 := by omega
          have h2 : (i.val + 1) % 3 = 2 := by omega
          simp [hm, h1, h2]
        · have h1 : (i.val - 1) % 3 = 1 := by omega
          have h2 : (i.val + 1) % 3 = 0 := by omega
          simp [hm, h1, h2]
      · have hi : i.val = N - 1 := by omega
        have hm : i.val % 3 = 1 := by omega
        have h1 : (i.val - 1) % 3 = 0 := by omega
        simp [h0, hlast, hm, h1]
  exact hne (hinj (ha.trans hb.symm))

/-- **Section 5.1 (`main.tex:252-254`)**: Rule 166 at periodic BC is irreversible for every even
`N = 2k` (`k ≥ 1`), witnessed by `[1, 0]^k` and `[0, 1]^k` both mapping to `[1, 1]^k`. -/
theorem rule166_periodic_irreversible_of_even {N : ℕ} (hN : 2 ≤ N) (hEven : Even N) :
    ¬ IsReversible 166 .periodic N := by
  obtain ⟨k, rfl⟩ := hEven
  intro hinj
  let a : Fin (k + k) → Bool := fun i ↦ decide (i.val % 2 = 0)
  let b : Fin (k + k) → Bool := fun i ↦ decide (i.val % 2 = 1)
  have hne : a ≠ b := by
    intro h
    have h0 := congrFun h ⟨0, by omega⟩
    simp [a, b] at h0
  have hpar_l : ∀ i : Fin (k + k), ((i.val + (k + k) - 1) % (k + k)) % 2 = (i.val + 1) % 2 := by
    intro i
    have hsub : (i.val + (k + k) - 1) % (k + k) = if i.val = 0 then k + k - 1 else i.val - 1 := by
      by_cases h0 : i.val = 0
      · simp only [h0, ↓reduceIte, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      · simp only [h0, ↓reduceIte]
        have : i.val + (k + k) - 1 = (i.val - 1) + (k + k) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hsub]; split_ifs <;> omega
  have hpar_r : ∀ i : Fin (k + k), ((i.val + 1) % (k + k)) % 2 = (i.val + 1) % 2 := by
    intro i
    have hsub : (i.val + 1) % (k + k) = if i.val + 1 < k + k then i.val + 1 else 0 := by
      by_cases hlt : i.val + 1 < k + k
      · simp only [hlt, ↓reduceIte]; exact Nat.mod_eq_of_lt hlt
      · simp only [hlt, ↓reduceIte]
        have : i.val + 1 = k + k := by omega
        rw [this, Nat.mod_self]
    rw [hsub]; split_ifs <;> omega
  have ha : ecaStep 166 .periodic (k + k) a = fun _ ↦ true := by
    funext i
    simp only [ecaStep_apply, rule166_ruleBit, leftNeighbor_periodic, rightNeighbor_periodic, a,
      hpar_l, hpar_r]
    by_cases hp : i.val % 2 = 0
    · have hp1 : (i.val + 1) % 2 ≠ 0 := by omega
      simp [hp, hp1]
    · have hp1 : (i.val + 1) % 2 = 0 := by omega
      simp [hp, hp1]
  have hb : ecaStep 166 .periodic (k + k) b = fun _ ↦ true := by
    funext i
    simp only [ecaStep_apply, rule166_ruleBit, leftNeighbor_periodic, rightNeighbor_periodic, b,
      hpar_l, hpar_r]
    by_cases hp : i.val % 2 = 1
    · have hp1 : (i.val + 1) % 2 ≠ 1 := by omega
      simp [hp, hp1]
    · have hp1 : (i.val + 1) % 2 = 1 := by omega
      simp [hp, hp1]
  exact hne (hinj (ha.trans hb.symm))

/-! ### Universal local colliding-pair lifting lemmas for all 256 rules -/

private def bitsOfMask (w m : ℕ) : Fin w → Bool :=
  fun i ↦ Nat.testBit m i.val

private lemma bitsOfMask_ne {w m₁ m₂ : ℕ} (hne : m₁ ≠ m₂) (h1 : m₁ < 2 ^ w) (h2 : m₂ < 2 ^ w) :
    bitsOfMask w m₁ ≠ bitsOfMask w m₂ := by
  intro heq
  apply hne
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < w
  · exact congrFun heq ⟨j, hj⟩
  · have hlt1 : m₁ < 2 ^ j :=
      lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    have hlt2 : m₂ < 2 ^ j :=
      lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

private def checkPerConst (r : Fin 256) : Bool :=
  ruleBit r false false false == ruleBit r true true true

private lemma not_isReversible_periodic_of_checkPerConst {r : Fin 256}
    (h : checkPerConst r = true) {N : ℕ} (hN : 1 ≤ N) :
    ¬ IsReversible r .periodic N := by
  have heq : ruleBit r false false false = ruleBit r true true true := by
    simpa [checkPerConst] using h
  intro hinj
  have hne : (fun _ : Fin N ↦ false) ≠ (fun _ : Fin N ↦ true) := by
    intro hf
    have := congrFun hf ⟨0, by omega⟩
    simp at this
  have hstep : ecaStep r .periodic N (fun _ ↦ false) = ecaStep r .periodic N (fun _ ↦ true) := by
    funext i
    simp [ecaStep_apply, leftNeighbor_periodic, rightNeighbor_periodic, heq]
  exact hne (hinj hstep)

private def checkExactPair (r : Fin 256) (bc : BoundaryCondition) (N m₁ m₂ : ℕ) : Bool :=
  decide (m₁ ≠ m₂) && decide (m₁ < 2 ^ N) && decide (m₂ < 2 ^ N) &&
    (List.finRange N).all fun i ↦
      ecaStep r bc N (bitsOfMask N m₁) i == ecaStep r bc N (bitsOfMask N m₂) i

private lemma not_isReversible_of_checkExactPair {r : Fin 256} {bc : BoundaryCondition}
    {N m₁ m₂ : ℕ} (h : checkExactPair r bc N m₁ m₂ = true) :
    ¬ IsReversible r bc N := by
  simp only [checkExactPair, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_implies, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hne, hm1⟩, hm2⟩, hstep⟩
  intro hinj
  exact bitsOfMask_ne hne hm1 hm2 (hinj (funext hstep))

private def checkPerBuf (r : Fin 256) (w : ℕ) (c : Bool) (m₁ m₂ : ℕ) : Bool :=
  decide (3 ≤ w) && decide (m₁ ≠ m₂) && decide (m₁ < 2 ^ w) && decide (m₂ < 2 ^ w) &&
    (Nat.testBit m₁ 0 == c) && (Nat.testBit m₂ 0 == c) &&
    (Nat.testBit m₁ (w - 1) == c) && (Nat.testBit m₂ (w - 1) == c) &&
    (List.finRange w).all fun i ↦
      ecaStep r .periodic w (bitsOfMask w m₁) i == ecaStep r .periodic w (bitsOfMask w m₂) i

private lemma not_isReversible_periodic_of_checkPerBuf {r : Fin 256} {w : ℕ} {c : Bool}
    {m₁ m₂ : ℕ} (h : checkPerBuf r w c m₁ m₂ = true) {N : ℕ} (hN : w ≤ N) :
    ¬ IsReversible r .periodic N := by
  simp only [checkPerBuf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_implies, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hw3, hne⟩, hm1⟩, hm2⟩, h10⟩, h20⟩, h1w⟩, h2w⟩, hstep⟩
  intro hinj
  let a : Fin N → Bool := fun i ↦ if i.val < w then Nat.testBit m₁ i.val else c
  let b : Fin N → Bool := fun i ↦ if i.val < w then Nat.testBit m₂ i.val else c
  have hab_ne : a ≠ b := by
    intro heq
    apply bitsOfMask_ne hne hm1 hm2
    funext i
    have hi := congrFun heq ⟨i.val, by omega⟩
    simpa [a, b, bitsOfMask, i.isLt] using hi
  have hab_step : ecaStep r .periodic N a = ecaStep r .periodic N b := by
    funext i
    simp only [ecaStep_apply, leftNeighbor_periodic, rightNeighbor_periodic]
    by_cases hlt : i.val < w
    · have hiw : ecaStep r .periodic w (bitsOfMask w m₁) ⟨i.val, hlt⟩ =
          ecaStep r .periodic w (bitsOfMask w m₂) ⟨i.val, hlt⟩ := hstep ⟨i.val, hlt⟩
      simp only [ecaStep_apply, leftNeighbor_periodic, rightNeighbor_periodic, bitsOfMask] at hiw
      have hl1 : a ⟨(i.val + N - 1) % N, Nat.mod_lt _ (by omega)⟩ =
          Nat.testBit m₁ ((i.val + w - 1) % w) := by
        by_cases h0 : i.val = 0
        · have hmodN : (0 + N - 1) % N = N - 1 := by
            rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
          have hmodw : (0 + w - 1) % w = w - 1 := by
            rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
          simp only [a, h0, hmodN, hmodw, h1w]
          split_ifs with hlt'
          · have : N - 1 = w - 1 := by omega
            rw [this, h1w]
          · rfl
        · have hmodN : (i.val + N - 1) % N = i.val - 1 := by
            have : i.val + N - 1 = (i.val - 1) + N := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hmodw : (i.val + w - 1) % w = i.val - 1 := by
            have : i.val + w - 1 = (i.val - 1) + w := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          simp [a, hmodN, hmodw, show i.val - 1 < w by omega]
      have hl2 : b ⟨(i.val + N - 1) % N, Nat.mod_lt _ (by omega)⟩ =
          Nat.testBit m₂ ((i.val + w - 1) % w) := by
        by_cases h0 : i.val = 0
        · have hmodN : (0 + N - 1) % N = N - 1 := by
            rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
          have hmodw : (0 + w - 1) % w = w - 1 := by
            rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
          simp only [b, h0, hmodN, hmodw, h2w]
          split_ifs with hlt'
          · have : N - 1 = w - 1 := by omega
            rw [this, h2w]
          · rfl
        · have hmodN : (i.val + N - 1) % N = i.val - 1 := by
            have : i.val + N - 1 = (i.val - 1) + N := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hmodw : (i.val + w - 1) % w = i.val - 1 := by
            have : i.val + w - 1 = (i.val - 1) + w := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          simp [b, hmodN, hmodw, show i.val - 1 < w by omega]
      have hr1 : a ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩ =
          Nat.testBit m₁ ((i.val + 1) % w) := by
        by_cases hlast : i.val = w - 1
        · have hmodw : (w - 1 + 1) % w = 0 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
          simp only [a, hlast, hmodw, h10]
          by_cases heqN : w = N
          · have hmodN : (w - 1 + 1) % N = 0 := by
              rw [Nat.sub_add_cancel (by omega), heqN, Nat.mod_self]
            simp [hmodN, show 0 < w by omega, h10]
          · have hmodN : (w - 1 + 1) % N = w := by
              rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega)]
            simp [hmodN]
        · have hmodN : (i.val + 1) % N = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hmodw : (i.val + 1) % w = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          simp [a, hmodN, hmodw, show i.val + 1 < w by omega]
      have hr2 : b ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩ =
          Nat.testBit m₂ ((i.val + 1) % w) := by
        by_cases hlast : i.val = w - 1
        · have hmodw : (w - 1 + 1) % w = 0 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
          simp only [b, hlast, hmodw, h20]
          by_cases heqN : w = N
          · have hmodN : (w - 1 + 1) % N = 0 := by
              rw [Nat.sub_add_cancel (by omega), heqN, Nat.mod_self]
            simp [hmodN, show 0 < w by omega, h20]
          · have hmodN : (w - 1 + 1) % N = w := by
              rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega)]
            simp [hmodN]
        · have hmodN : (i.val + 1) % N = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hmodw : (i.val + 1) % w = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          simp [b, hmodN, hmodw, show i.val + 1 < w by omega]
      have hc1 : a i = Nat.testBit m₁ i.val := by simp [a, hlt]
      have hc2 : b i = Nat.testBit m₂ i.val := by simp [b, hlt]
      rw [hl1, hl2, hc1, hc2, hr1, hr2]
      exact hiw
    · have hl : a ⟨(i.val + N - 1) % N, Nat.mod_lt _ (by omega)⟩ = c ∧
          b ⟨(i.val + N - 1) % N, Nat.mod_lt _ (by omega)⟩ = c := by
        have hmodN : (i.val + N - 1) % N = i.val - 1 := by
          have : i.val + N - 1 = (i.val - 1) + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simp only [a, b, hmodN]
        by_cases heq : i.val = w
        · simp [heq, show w - 1 < w by omega, h1w, h2w]
        · have hge : ¬(i.val - 1 < w) := by omega
          simp [hge]
      have hr : a ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩ = c ∧
          b ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩ = c := by
        by_cases hlast : i.val + 1 = N
        · have hmodN : (i.val + 1) % N = 0 := by rw [hlast, Nat.mod_self]
          simp [a, b, hmodN, show 0 < w by omega, h10, h20]
        · have hmodN : (i.val + 1) % N = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hge : ¬(i.val + 1 < w) := by omega
          simp [a, b, hmodN, hge]
      have hc : a i = c ∧ b i = c := by simp [a, b, hlt]
      rw [hl.1, hl.2, hc.1, hc.2, hr.1, hr.2]
  exact hab_ne (hinj hab_step)

private def checkFixPre0 (r : Fin 256) (w m₁ m₂ : ℕ) : Bool :=
  decide (2 ≤ w) && decide (m₁ ≠ m₂) && decide (m₁ < 2 ^ w) && decide (m₂ < 2 ^ w) &&
    (Nat.testBit m₁ (w - 1) == Nat.testBit m₂ (w - 1)) &&
    (List.finRange w).all fun i ↦
      ecaStep r .fixed w (bitsOfMask w m₁) i == ecaStep r .fixed w (bitsOfMask w m₂) i

private lemma not_isReversible_fixed_of_checkFixPre0 {r : Fin 256} {w m₁ m₂ : ℕ}
    (h : checkFixPre0 r w m₁ m₂ = true) {N : ℕ} (hN : w ≤ N) :
    ¬ IsReversible r .fixed N := by
  simp only [checkFixPre0, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_implies, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hw2, hne⟩, hm1⟩, hm2⟩, hlast⟩, hstep⟩
  intro hinj
  let a : Fin N → Bool := fun i ↦ if i.val < w then Nat.testBit m₁ i.val else false
  let b : Fin N → Bool := fun i ↦ if i.val < w then Nat.testBit m₂ i.val else false
  have hab_ne : a ≠ b := by
    intro heq
    apply bitsOfMask_ne hne hm1 hm2
    funext i
    have hi := congrFun heq ⟨i.val, by omega⟩
    simpa [a, b, bitsOfMask, i.isLt] using hi
  have hab_step : ecaStep r .fixed N a = ecaStep r .fixed N b := by
    funext i
    simp only [ecaStep_apply, leftNeighbor_fixed, rightNeighbor_fixed]
    by_cases hlt : i.val < w
    · have hiw : ecaStep r .fixed w (bitsOfMask w m₁) ⟨i.val, hlt⟩ =
          ecaStep r .fixed w (bitsOfMask w m₂) ⟨i.val, hlt⟩ := hstep ⟨i.val, hlt⟩
      simp only [ecaStep_apply, leftNeighbor_fixed, rightNeighbor_fixed, bitsOfMask] at hiw
      have hl1 : (if h0 : i.val = 0 then false else a ⟨i.val - 1, by omega⟩) =
          (if h0 : i.val = 0 then false else Nat.testBit m₁ (i.val - 1)) := by
        split_ifs with h0
        · rfl
        · simp [a, show i.val - 1 < w by omega]
      have hl2 : (if h0 : i.val = 0 then false else b ⟨i.val - 1, by omega⟩) =
          (if h0 : i.val = 0 then false else Nat.testBit m₂ (i.val - 1)) := by
        split_ifs with h0
        · rfl
        · simp [b, show i.val - 1 < w by omega]
      have hr1 : (if h1 : i.val + 1 < N then a ⟨i.val + 1, h1⟩ else false) =
          (if h1 : i.val + 1 < w then Nat.testBit m₁ (i.val + 1) else false) := by
        by_cases h1w : i.val + 1 < w
        · simp [a, h1w, show i.val + 1 < N by omega]
        · split_ifs with h1N
          · simp [a, h1w]
          · rfl
      have hr2 : (if h1 : i.val + 1 < N then b ⟨i.val + 1, h1⟩ else false) =
          (if h1 : i.val + 1 < w then Nat.testBit m₂ (i.val + 1) else false) := by
        by_cases h1w : i.val + 1 < w
        · simp [b, h1w, show i.val + 1 < N by omega]
        · split_ifs with h1N
          · simp [b, h1w]
          · rfl
      have hc1 : a i = Nat.testBit m₁ i.val := by simp [a, hlt]
      have hc2 : b i = Nat.testBit m₂ i.val := by simp [b, hlt]
      rw [hl1, hl2, hc1, hc2, hr1, hr2]
      exact hiw
    · have hl : (if h0 : i.val = 0 then false else a ⟨i.val - 1, by omega⟩) =
          (if h0 : i.val = 0 then false else b ⟨i.val - 1, by omega⟩) := by
        have h0 : i.val ≠ 0 := by omega
        simp only [h0, ↓reduceDIte, a, b]
        by_cases heq : i.val = w
        · simp [heq, show w - 1 < w by omega, hlast]
        · have hge : ¬(i.val - 1 < w) := by omega
          simp [hge]
      have hc : a i = b i := by simp [a, b, hlt]
      have hr : (if h1 : i.val + 1 < N then a ⟨i.val + 1, h1⟩ else false) =
          (if h1 : i.val + 1 < N then b ⟨i.val + 1, h1⟩ else false) := by
        split_ifs with h1
        · have hge : ¬(i.val + 1 < w) := by omega
          simp [a, b, hge]
        · rfl
      rw [hl, hc, hr]
  exact hab_ne (hinj hab_step)

/-- Rule 99 at periodic BC is irreversible for every `N ≥ 4`. -/
private lemma rule99_periodic_irreversible {N : ℕ} (hN : 4 ≤ N) :
    ¬ IsReversible 99 .periodic N := by
  by_cases h4 : N = 4
  · subst h4
    exact not_isReversible_of_checkExactPair (m₁ := 3) (m₂ := 5) (by decide)
  · by_cases h5 : N = 5
    · subst h5
      exact not_isReversible_of_checkExactPair (m₁ := 7) (m₂ := 9) (by decide)
    · have hN6 : 6 ≤ N := by omega
      intro hinj
      let a : Fin N → Bool := fun i ↦ decide (i.val = 0 ∨ i.val = 1 ∨ i.val = 4)
      let b : Fin N → Bool := fun i ↦ decide (i.val = 0 ∨ i.val = 2 ∨ i.val = 4)
      have hne : a ≠ b := by
        intro h
        have h1 := congrFun h ⟨1, by omega⟩
        simp [a, b] at h1
      have hstep : ecaStep 99 .periodic N a = ecaStep 99 .periodic N b := by
        funext i
        have hr99 : ∀ l c ri, ruleBit 99 l c ri =
            match l, c, ri with
            | false, false, false => true
            | false, false, true => true
            | false, true, false => false
            | false, true, true => false
            | true, false, false => false
            | true, false, true => true
            | true, true, false => true
            | true, true, true => false := by
          intro l c ri; cases l <;> cases c <;> cases ri <;> decide
        simp only [ecaStep_apply, leftNeighbor_periodic, rightNeighbor_periodic]
        have hidx : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ 5 ≤ i.val := by
          omega
        rcases hidx with h0 | h1 | h2 | h3 | h4' | h5'
        · have hl : (i.val + N - 1) % N = N - 1 := by
            rw [h0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
          have hr : (i.val + 1) % N = 1 := by rw [h0]; exact Nat.mod_eq_of_lt (by omega)
          simp only [a, b, hl, hr]
          simp only [h0, decide_eq_false (show ¬(N - 1 = 0 ∨ N - 1 = 1 ∨ N - 1 = 4) by omega),
            decide_eq_false (show ¬(N - 1 = 0 ∨ N - 1 = 2 ∨ N - 1 = 4) by omega)]
          rw [hr99, hr99]; rfl
        · have hl : (i.val + N - 1) % N = 0 := by
            have : i.val + N - 1 = N := by omega
            rw [this, Nat.mod_self]
          have hr : (i.val + 1) % N = 2 := by rw [h1]; exact Nat.mod_eq_of_lt (by omega)
          simp only [a, b, hl, hr]; simp only [h1]; rw [hr99, hr99]; rfl
        · have hl : (i.val + N - 1) % N = 1 := by
            have : i.val + N - 1 = 1 + N := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hr : (i.val + 1) % N = 3 := by rw [h2]; exact Nat.mod_eq_of_lt (by omega)
          simp only [a, b, hl, hr]; simp only [h2]; rw [hr99, hr99]; rfl
        · have hl : (i.val + N - 1) % N = 2 := by
            have : i.val + N - 1 = 2 + N := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hr : (i.val + 1) % N = 4 := by rw [h3]; exact Nat.mod_eq_of_lt (by omega)
          simp only [a, b, hl, hr]; simp only [h3]; rw [hr99, hr99]; rfl
        · have hl : (i.val + N - 1) % N = 3 := by
            have : i.val + N - 1 = 3 + N := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hr : (i.val + 1) % N = 5 := by rw [h4']; exact Nat.mod_eq_of_lt (by omega)
          simp only [a, b, hl, hr]; simp only [h4']; rw [hr99, hr99]; rfl
        · have hl : (i.val + N - 1) % N = i.val - 1 := by
            have : i.val + N - 1 = (i.val - 1) + N := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hr_eq : a ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩ =
              b ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩ := by
            by_cases hlast : i.val + 1 = N
            · have hmod : (i.val + 1) % N = 0 := by rw [hlast, Nat.mod_self]
              simp [a, b, hmod]
            · have hmod : (i.val + 1) % N = i.val + 1 := Nat.mod_eq_of_lt (by omega)
              simp only [a, b, hmod,
                decide_eq_false (show ¬(i.val + 1 = 0 ∨ i.val + 1 = 1 ∨ i.val + 1 = 4) by omega),
                decide_eq_false (show ¬(i.val + 1 = 0 ∨ i.val + 1 = 2 ∨ i.val + 1 = 4) by omega)]
          have hl_eq : a ⟨(i.val + N - 1) % N, Nat.mod_lt _ (by omega)⟩ =
              b ⟨(i.val + N - 1) % N, Nat.mod_lt _ (by omega)⟩ := by
            simp only [a, b, hl]
            by_cases heq5 : i.val = 5
            · simp [heq5]
            · simp only [
                decide_eq_false (show ¬(i.val - 1 = 0 ∨ i.val - 1 = 1 ∨ i.val - 1 = 4) by omega),
                decide_eq_false (show ¬(i.val - 1 = 0 ∨ i.val - 1 = 2 ∨ i.val - 1 = 4) by omega)]
          have hc_eq : a i = b i := by
            simp only [a, b,
              decide_eq_false (show ¬(i.val = 0 ∨ i.val = 1 ∨ i.val = 4) by omega),
              decide_eq_false (show ¬(i.val = 0 ∨ i.val = 2 ∨ i.val = 4) by omega)]
          rw [hl_eq, hc_eq, hr_eq]
      exact hne (hinj hstep)

/-! ### Canonical symmetry representative & compact witness table for the 234 irreversible rules -/

private def canonicalRule (r : Fin 256) : Fin 256 :=
  min (min r (complementRule r)) (min (mirrorRule r) (complementRule (mirrorRule r)))

private lemma isReversible_canonicalRule_iff (r : Fin 256) (bc : BoundaryCondition) (N : ℕ) :
    IsReversible (canonicalRule r) bc N ↔ IsReversible r bc N := by
  have h1 := isReversible_complementRule_iff r bc N
  have h2 := isReversible_mirrorRule_iff r bc N
  have h3 := (isReversible_complementRule_iff (mirrorRule r) bc N).trans h2
  unfold canonicalRule
  rcases min_choice (min r (complementRule r)) (min (mirrorRule r) (complementRule (mirrorRule r)))
    with h | h
  · rw [h]
    rcases min_choice r (complementRule r) with h' | h'
    · rw [h']
    · rw [h']; exact h1
  · rw [h]
    rcases min_choice (mirrorRule r) (complementRule (mirrorRule r)) with h' | h'
    · rw [h']; exact h2
    · rw [h']; exact h3

private inductive PerWitness : Type
  | const
  | buf (w : ℕ) (c : Bool) (m₁ m₂ : ℕ)
  | buf5 (c : Bool) (m₁ m₂ p4₁ p4₂ : ℕ)
  | buf6 (c : Bool) (m₁ m₂ p4₁ p4₂ p5₁ p5₂ : ℕ)
  | rule57

private def checkPerWitness (r : Fin 256) : PerWitness → Bool
  | .const => checkPerConst r
  | .buf w c m₁ m₂ => decide (w ≤ 4) && checkPerBuf r w c m₁ m₂
  | .buf5 c m₁ m₂ p4₁ p4₂ =>
      checkPerBuf r 5 c m₁ m₂ && checkExactPair r .periodic 4 p4₁ p4₂
  | .buf6 c m₁ m₂ p4₁ p4₂ p5₁ p5₂ =>
      checkPerBuf r 6 c m₁ m₂ && checkExactPair r .periodic 4 p4₁ p4₂ &&
        checkExactPair r .periodic 5 p5₁ p5₂
  | .rule57 => decide (r = 57)

private lemma not_isReversible_periodic_of_witness {r : Fin 256} {W : PerWitness}
    (h : checkPerWitness r W = true) {N : ℕ} (hN : 4 ≤ N) :
    ¬ IsReversible r .periodic N := by
  cases W with
  | const =>
    exact not_isReversible_periodic_of_checkPerConst h (by omega)
  | buf w c m₁ m₂ =>
    simp only [checkPerWitness, Bool.and_eq_true, decide_eq_true_eq] at h
    exact not_isReversible_periodic_of_checkPerBuf h.2 (by omega)
  | buf5 c m₁ m₂ p4₁ p4₂ =>
    simp only [checkPerWitness, Bool.and_eq_true] at h
    by_cases h4 : N = 4
    · subst h4; exact not_isReversible_of_checkExactPair h.2
    · exact not_isReversible_periodic_of_checkPerBuf h.1 (by omega)
  | buf6 c m₁ m₂ p4₁ p4₂ p5₁ p5₂ =>
    simp only [checkPerWitness, Bool.and_eq_true] at h
    by_cases h4 : N = 4
    · subst h4; exact not_isReversible_of_checkExactPair h.1.2
    · by_cases h5 : N = 5
      · subst h5; exact not_isReversible_of_checkExactPair h.2
      · exact not_isReversible_periodic_of_checkPerBuf h.1.1 (by omega)
  | rule57 =>
    simp only [checkPerWitness, decide_eq_true_eq] at h
    subst h
    have hm : mirrorRule 57 = 99 := by decide
    rw [← isReversible_mirrorRule_iff, hm]
    exact rule99_periodic_irreversible hN

private def perWitnessOfRep (r : Fin 256) : PerWitness :=
  match r.val with
  | 1 => .buf 3 true 5 7
  | 3 => .buf 3 true 5 7
  | 5 => .buf 3 true 5 7
  | 7 => .buf 3 true 5 7
  | 9 => .buf 4 true 9 11
  | 11 => .buf 4 false 4 6
  | 13 => .buf 4 true 9 11
  | 19 => .buf 3 true 5 7
  | 23 => .buf 3 false 0 2
  | 25 => .buf5 true 21 23 6 9
  | 27 => .buf 4 false 4 6
  | 29 => .buf5 false 6 10 3 5
  | 31 => .buf 3 false 0 2
  | 33 => .buf 4 true 9 15
  | 35 => .buf 4 true 9 11
  | 37 => .buf 4 true 9 15
  | 39 => .buf 4 true 9 11
  | 41 => .buf6 true 41 47 3 4 5 14
  | 43 => .buf 4 false 4 6
  | 47 => .buf 4 true 9 11
  | 55 => .buf 3 false 0 2
  | 57 => .rule57
  | 59 => .buf 4 false 4 6
  | 61 => .buf5 false 2 10 0 5
  | 63 => .buf 3 false 0 2
  | 73 => .buf6 true 37 41 5 10 5 9
  | 77 => .buf5 false 10 14 1 4
  | 79 => .buf 4 false 4 6
  | 91 => .buf 4 false 0 6
  | 95 => .buf 3 false 0 2
  | 107 => .buf6 false 16 22 7 9 6 11
  | 109 => .buf6 false 22 26 1 4 3 8
  | 111 => .buf 4 false 4 6
  | 123 => .buf 4 false 0 6
  | 127 => .buf 3 false 0 2
  | _ => .const

private inductive FixWitness : Type
  | pre0 (useMirror : Bool) (w m₁ m₂ : ℕ)

private def checkFixWitness (r : Fin 256) : FixWitness → Bool
  | .pre0 useMirror w m₁ m₂ =>
      let r0 := if useMirror then mirrorRule r else r
      decide (w ≤ 4) && checkFixPre0 r0 w m₁ m₂

private lemma not_isReversible_fixed_of_witness {r : Fin 256} {W : FixWitness}
    (h : checkFixWitness r W = true) {N : ℕ} (hN : 4 ≤ N) :
    ¬ IsReversible r .fixed N := by
  cases W with
  | pre0 useMirror w m₁ m₂ =>
    simp only [checkFixWitness, Bool.and_eq_true, decide_eq_true_eq] at h
    cases useMirror
    · exact not_isReversible_fixed_of_checkFixPre0 h.2 (by omega)
    · rw [← isReversible_mirrorRule_iff]
      exact not_isReversible_fixed_of_checkFixPre0 h.2 (by omega)

private def fixWitnessOfRep (r : Fin 256) : FixWitness :=
  match r.val with
  | 0 => .pre0 false 2 0 1
  | 1 => .pre0 false 2 2 3
  | 2 => .pre0 false 2 0 1
  | 3 => .pre0 false 3 5 7
  | 4 => .pre0 false 3 0 3
  | 5 => .pre0 false 3 4 5
  | 6 => .pre0 false 3 0 3
  | 7 => .pre0 false 4 13 14
  | 8 => .pre0 false 2 0 1
  | 9 => .pre0 false 3 4 7
  | 10 => .pre0 false 2 0 1
  | 11 => .pre0 false 2 2 3
  | 12 => .pre0 false 3 1 3
  | 13 => .pre0 false 3 4 5
  | 14 => .pre0 false 3 1 3
  | 18 => .pre0 false 3 5 7
  | 19 => .pre0 false 3 5 7
  | 22 => .pre0 false 4 13 14
  | 23 => .pre0 false 2 0 1
  | 24 => .pre0 false 3 4 5
  | 25 => .pre0 false 3 4 7
  | 26 => .pre0 false 2 2 3
  | 27 => .pre0 false 2 2 3
  | 28 => .pre0 true 3 5 6
  | 29 => .pre0 false 2 0 1
  | 30 => .pre0 true 3 5 6
  | 31 => .pre0 false 2 0 1
  | 32 => .pre0 false 2 0 1
  | 33 => .pre0 false 2 2 3
  | 34 => .pre0 false 2 0 1
  | 35 => .pre0 false 4 9 11
  | 36 => .pre0 false 3 0 3
  | 37 => .pre0 false 3 6 7
  | 38 => .pre0 false 3 0 3
  | 39 => .pre0 false 3 4 5
  | 40 => .pre0 false 2 0 1
  | 41 => .pre0 false 3 5 6
  | 42 => .pre0 false 2 0 1
  | 43 => .pre0 false 2 2 3
  | 44 => .pre0 false 3 1 3
  | 46 => .pre0 false 3 1 3
  | 47 => .pre0 false 3 4 5
  | 50 => .pre0 false 3 4 5
  | 54 => .pre0 false 4 9 10
  | 55 => .pre0 false 2 0 1
  | 56 => .pre0 false 3 5 6
  | 57 => .pre0 false 3 5 6
  | 58 => .pre0 false 2 2 3
  | 59 => .pre0 false 2 2 3
  | 61 => .pre0 false 2 0 1
  | 62 => .pre0 false 4 9 10
  | 63 => .pre0 false 2 0 1
  | 72 => .pre0 false 2 0 1
  | 73 => .pre0 false 4 9 10
  | 74 => .pre0 false 2 0 1
  | 76 => .pre0 false 3 5 7
  | 77 => .pre0 false 3 4 5
  | 78 => .pre0 false 2 2 3
  | 79 => .pre0 false 2 2 3
  | 91 => .pre0 false 3 0 3
  | 94 => .pre0 false 2 2 3
  | 95 => .pre0 false 2 0 1
  | 104 => .pre0 false 2 0 1
  | 106 => .pre0 false 2 0 1
  | 107 => .pre0 false 4 8 11
  | 108 => .pre0 false 4 11 13
  | 109 => .pre0 false 3 4 7
  | 110 => .pre0 false 2 2 3
  | 111 => .pre0 false 2 2 3
  | 122 => .pre0 false 3 4 5
  | 123 => .pre0 false 3 0 3
  | 126 => .pre0 false 2 2 3
  | 127 => .pre0 false 2 0 1
  | _ => .pre0 false 2 0 1

private def isReversibleRuleBool (n : ℕ) : Bool :=
  n == 15 || n == 45 || n == 51 || n == 60 || n == 75 || n == 85 || n == 89 || n == 90 ||
  n == 101 || n == 102 || n == 105 || n == 150 || n == 153 || n == 154 || n == 165 || n == 166 ||
  n == 170 || n == 180 || n == 195 || n == 204 || n == 210 || n == 240

private lemma mem_reversibleRuleSet_of_bool {r : Fin 256} (h : isReversibleRuleBool r.val = true) :
    r ∈ reversibleRuleSet := by
  rcases r with ⟨rv, hrv⟩
  simp only [isReversibleRuleBool, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) |
    h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
    (subst h; decide +revert)

private lemma checkChunk (base : ℕ) (hb : base + 32 ≤ 128)
    (h : ∀ k : Fin 32,
      let r : Fin 256 := ⟨base + k.val, by omega⟩
      let c := canonicalRule r
      isReversibleRuleBool r.val = true ∨
        (checkPerWitness c (perWitnessOfRep c) = true ∧
          checkFixWitness c (fixWitnessOfRep c) = true)) :
    ∀ k : Fin 128, base ≤ k.val → k.val < base + 32 →
      let r : Fin 256 := ⟨k.val, by omega⟩
      let c := canonicalRule r
      r ∈ reversibleRuleSet ∨
        (checkPerWitness c (perWitnessOfRep c) = true ∧
          checkFixWitness c (fixWitnessOfRep c) = true) := by
  intro k hlo hhi
  have hk := h ⟨k.val - base, by omega⟩
  have heq : (⟨base + (k.val - base), by omega⟩ : Fin 256) = ⟨k.val, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [heq] at hk
  rcases hk with hrev | hwit
  · exact Or.inl (mem_reversibleRuleSet_of_bool hrev)
  · exact Or.inr hwit

private lemma checkAllLow :
    ∀ k : Fin 128,
      let r : Fin 256 := ⟨k.val, by omega⟩
      let c := canonicalRule r
      r ∈ reversibleRuleSet ∨
        (checkPerWitness c (perWitnessOfRep c) = true ∧
          checkFixWitness c (fixWitnessOfRep c) = true) := by
  have h0 : ∀ k : Fin 32,
      let r : Fin 256 := ⟨0 + k.val, by omega⟩
      let c := canonicalRule r
      isReversibleRuleBool r.val = true ∨
        (checkPerWitness c (perWitnessOfRep c) = true ∧
          checkFixWitness c (fixWitnessOfRep c) = true) := by decide
  have h1 : ∀ k : Fin 32,
      let r : Fin 256 := ⟨32 + k.val, by omega⟩
      let c := canonicalRule r
      isReversibleRuleBool r.val = true ∨
        (checkPerWitness c (perWitnessOfRep c) = true ∧
          checkFixWitness c (fixWitnessOfRep c) = true) := by decide
  have h2 : ∀ k : Fin 32,
      let r : Fin 256 := ⟨64 + k.val, by omega⟩
      let c := canonicalRule r
      isReversibleRuleBool r.val = true ∨
        (checkPerWitness c (perWitnessOfRep c) = true ∧
          checkFixWitness c (fixWitnessOfRep c) = true) := by decide
  have h3 : ∀ k : Fin 32,
      let r : Fin 256 := ⟨96 + k.val, by omega⟩
      let c := canonicalRule r
      isReversibleRuleBool r.val = true ∨
        (checkPerWitness c (perWitnessOfRep c) = true ∧
          checkFixWitness c (fixWitnessOfRep c) = true) := by decide
  intro k
  by_cases c0 : k.val < 32
  · exact checkChunk 0 (by omega) h0 k (by omega) c0
  · by_cases c1 : k.val < 64
    · exact checkChunk 32 (by omega) h1 k (by omega) c1
    · by_cases c2 : k.val < 96
      · exact checkChunk 64 (by omega) h2 k (by omega) c2
      · exact checkChunk 96 (by omega) h3 k (by omega) (by omega)

/-- **Section 3 & Section 5.1 (`main.tex:100`, `main.tex:236`)**: every ECA rule outside the 22
rules of `reversibleRuleSet` is irreversible under both periodic and fixed boundary conditions
for all `N ≥ 4`. -/
theorem irreversible_of_not_mem_reversibleRuleSet {r : Fin 256} (hr : r ∉ reversibleRuleSet)
    (bc : BoundaryCondition) {N : ℕ} (hN : 4 ≤ N) :
    ¬ IsReversible r bc N := by
  suffices hlow : ∀ k : Fin 128,
      (⟨k.val, by omega⟩ : Fin 256) ∉ reversibleRuleSet →
      ¬ IsReversible ⟨k.val, by omega⟩ bc N by
    by_cases hlt : r.val < 128
    · exact hlow ⟨r.val, hlt⟩ hr
    · have hc_lt : (complementRule r).val < 128 := by rw [complementRule_val]; omega
      rw [← isReversible_complementRule_iff]
      exact hlow ⟨(complementRule r).val, hc_lt⟩
        (mt (mem_reversibleRuleSet_complement r).mp hr)
  intro k hk
  rcases checkAllLow k with hmem | ⟨hper, hfix⟩
  · exact absurd hmem hk
  · rw [← isReversible_canonicalRule_iff]
    cases bc with
    | periodic => exact not_isReversible_periodic_of_witness hper hN
    | fixed => exact not_isReversible_fixed_of_witness hfix hN

/-! ### Irreversibility of the non-reversible `(bc, N)` cases of the 22 rules -/

private lemma not_isReversible_of_not_isTableReversible_mem {r : Fin 256}
    (hr : r ∈ reversibleRuleSet) (bc : BoundaryCondition) {N : ℕ} (hN : 3 ≤ N)
    (hnot : ¬ IsTableReversible r bc N) :
    ¬ IsReversible r bc N := by
  have h170_fix : ¬ IsReversible 170 .fixed N :=
    not_isReversible_fixed_of_checkFixPre0 (w := 2) (m₁ := 0) (m₂ := 1) (by decide) (by omega)
  have h166_fix : ¬ IsReversible 166 .fixed N :=
    not_isReversible_fixed_of_checkFixPre0 (w := 3) (m₁ := 0) (m₂ := 3) (by decide) (by omega)
  have h154_fix : ¬ IsReversible 154 .fixed N :=
    not_isReversible_fixed_of_checkFixPre0 (w := 3) (m₁ := 2) (m₂ := 3) (by decide) (by omega)
  have h60_per : ¬ IsReversible 60 .periodic N :=
    not_isReversible_periodic_of_checkPerConst (by decide) (by omega)
  have h90_per : ¬ IsReversible 90 .periodic N :=
    not_isReversible_periodic_of_checkPerConst (by decide) (by omega)
  rcases mem_reversibleRuleSet_cases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 15 = complement (mirror 170)
    cases bc with
    | periodic => exact absurd ((isTableReversible_shift_iff (by decide) .periodic N).mpr rfl) hnot
    | fixed =>
      have h : (15 : Fin 256) = complementRule (mirrorRule 170) := by decide
      rw [h, isReversible_complementRule_iff, isReversible_mirrorRule_iff]; exact h170_fix
  · -- 45 = complement (mirror 154)
    cases bc with
    | periodic =>
      have hEven : Even N := by
        rw [isTableReversible_rule166Family_iff (by decide)] at hnot
        exact Nat.not_odd_iff_even.mp (fun hodd ↦ hnot ⟨rfl, hodd⟩)
      have h : (45 : Fin 256) = complementRule (mirrorRule (conjRule 166)) := by decide
      rw [h, isReversible_complementRule_iff, isReversible_mirrorRule_iff,
        isReversible_conjRule_periodic_iff]
      exact rule166_periodic_irreversible_of_even (by omega) hEven
    | fixed =>
      have h : (45 : Fin 256) = complementRule (mirrorRule 154) := by decide
      rw [h, isReversible_complementRule_iff, isReversible_mirrorRule_iff]; exact h154_fix
  · -- 51
    exact absurd (isTableReversible_51 bc N) hnot
  · -- 60
    cases bc with
    | periodic => exact h60_per
    | fixed =>
      exact absurd ((isTableReversible_rule60Family_iff (by decide) .fixed N).mpr rfl) hnot
  · -- 75 = complement (mirror 166)
    cases bc with
    | periodic =>
      have hEven : Even N := by
        rw [isTableReversible_rule166Family_iff (by decide)] at hnot
        exact Nat.not_odd_iff_even.mp (fun hodd ↦ hnot ⟨rfl, hodd⟩)
      have h : (75 : Fin 256) = complementRule (mirrorRule 166) := by decide
      rw [h, isReversible_complementRule_iff, isReversible_mirrorRule_iff]
      exact rule166_periodic_irreversible_of_even (by omega) hEven
    | fixed =>
      have h : (75 : Fin 256) = complementRule (mirrorRule 166) := by decide
      rw [h, isReversible_complementRule_iff, isReversible_mirrorRule_iff]; exact h166_fix
  · -- 85 = complement 170
    cases bc with
    | periodic => exact absurd ((isTableReversible_shift_iff (by decide) .periodic N).mpr rfl) hnot
    | fixed =>
      have h : (85 : Fin 256) = complementRule 170 := by decide
      rw [h, isReversible_complementRule_iff]; exact h170_fix
  · -- 89 = complement 166
    cases bc with
    | periodic =>
      have hEven : Even N := by
        rw [isTableReversible_rule166Family_iff (by decide)] at hnot
        exact Nat.not_odd_iff_even.mp (fun hodd ↦ hnot ⟨rfl, hodd⟩)
      have h : (89 : Fin 256) = complementRule 166 := by decide
      rw [h, isReversible_complementRule_iff]
      exact rule166_periodic_irreversible_of_even (by omega) hEven
    | fixed =>
      have h : (89 : Fin 256) = complementRule 166 := by decide
      rw [h, isReversible_complementRule_iff]; exact h166_fix
  · -- 90
    cases bc with
    | periodic => exact h90_per
    | fixed =>
      have hOdd : Odd N := by
        rw [isTableReversible_rule90Family_iff (by decide)] at hnot
        exact Nat.not_even_iff_odd.mp (fun hev ↦ hnot ⟨rfl, hev⟩)
      exact rule90_fixed_irreversible_of_odd hOdd
  · -- 101 = complement 154
    cases bc with
    | periodic =>
      have hEven : Even N := by
        rw [isTableReversible_rule166Family_iff (by decide)] at hnot
        exact Nat.not_odd_iff_even.mp (fun hodd ↦ hnot ⟨rfl, hodd⟩)
      have h : (101 : Fin 256) = complementRule (conjRule 166) := by decide
      rw [h, isReversible_complementRule_iff, isReversible_conjRule_periodic_iff]
      exact rule166_periodic_irreversible_of_even (by omega) hEven
    | fixed =>
      have h : (101 : Fin 256) = complementRule 154 := by decide
      rw [h, isReversible_complementRule_iff]; exact h154_fix
  · -- 102 = mirror 60
    cases bc with
    | periodic =>
      have h : (102 : Fin 256) = mirrorRule 60 := by decide
      rw [h, isReversible_mirrorRule_iff]; exact h60_per
    | fixed =>
      exact absurd ((isTableReversible_rule60Family_iff (by decide) .fixed N).mpr rfl) hnot
  · -- 105 = complement 150
    have h : (105 : Fin 256) = complementRule 150 := by decide
    rw [h, isReversible_complementRule_iff]
    cases bc with
    | periodic =>
      rw [isTableReversible_rule150_periodic_iff (by decide), not_not] at hnot
      exact rule150_periodic_irreversible_of_mod_three (by omega) hnot
    | fixed =>
      rw [isTableReversible_rule150_fixed_iff (by decide), not_not] at hnot
      exact rule150_fixed_irreversible_of_mod_three_eq_two hnot
  · -- 150
    cases bc with
    | periodic =>
      rw [isTableReversible_rule150_periodic_iff (by decide), not_not] at hnot
      exact rule150_periodic_irreversible_of_mod_three (by omega) hnot
    | fixed =>
      rw [isTableReversible_rule150_fixed_iff (by decide), not_not] at hnot
      exact rule150_fixed_irreversible_of_mod_three_eq_two hnot
  · -- 153 = complement (mirror 60)
    cases bc with
    | periodic =>
      have h : (153 : Fin 256) = complementRule (mirrorRule 60) := by decide
      rw [h, isReversible_complementRule_iff, isReversible_mirrorRule_iff]; exact h60_per
    | fixed =>
      exact absurd ((isTableReversible_rule60Family_iff (by decide) .fixed N).mpr rfl) hnot
  · -- 154 = conj 166
    cases bc with
    | periodic =>
      have hEven : Even N := by
        rw [isTableReversible_rule166Family_iff (by decide)] at hnot
        exact Nat.not_odd_iff_even.mp (fun hodd ↦ hnot ⟨rfl, hodd⟩)
      have h : (154 : Fin 256) = conjRule 166 := by decide
      rw [h, isReversible_conjRule_periodic_iff]
      exact rule166_periodic_irreversible_of_even (by omega) hEven
    | fixed => exact h154_fix
  · -- 165 = complement 90
    have h : (165 : Fin 256) = complementRule 90 := by decide
    rw [h, isReversible_complementRule_iff]
    cases bc with
    | periodic => exact h90_per
    | fixed =>
      have hOdd : Odd N := by
        rw [isTableReversible_rule90Family_iff (by decide)] at hnot
        exact Nat.not_even_iff_odd.mp (fun hev ↦ hnot ⟨rfl, hev⟩)
      exact rule90_fixed_irreversible_of_odd hOdd
  · -- 166
    cases bc with
    | periodic =>
      have hEven : Even N := by
        rw [isTableReversible_rule166Family_iff (by decide)] at hnot
        exact Nat.not_odd_iff_even.mp (fun hodd ↦ hnot ⟨rfl, hodd⟩)
      exact rule166_periodic_irreversible_of_even (by omega) hEven
    | fixed => exact h166_fix
  · -- 170
    cases bc with
    | periodic => exact absurd ((isTableReversible_shift_iff (by decide) .periodic N).mpr rfl) hnot
    | fixed => exact h170_fix
  · -- 180 = mirror 166
    cases bc with
    | periodic =>
      have hEven : Even N := by
        rw [isTableReversible_rule166Family_iff (by decide)] at hnot
        exact Nat.not_odd_iff_even.mp (fun hodd ↦ hnot ⟨rfl, hodd⟩)
      have h : (180 : Fin 256) = mirrorRule 166 := by decide
      rw [h, isReversible_mirrorRule_iff]
      exact rule166_periodic_irreversible_of_even (by omega) hEven
    | fixed =>
      have h : (180 : Fin 256) = mirrorRule 166 := by decide
      rw [h, isReversible_mirrorRule_iff]; exact h166_fix
  · -- 195 = complement 60
    cases bc with
    | periodic =>
      have h : (195 : Fin 256) = complementRule 60 := by decide
      rw [h, isReversible_complementRule_iff]; exact h60_per
    | fixed =>
      exact absurd ((isTableReversible_rule60Family_iff (by decide) .fixed N).mpr rfl) hnot
  · -- 204
    exact absurd (isTableReversible_204 bc N) hnot
  · -- 210 = mirror 154
    cases bc with
    | periodic =>
      have hEven : Even N := by
        rw [isTableReversible_rule166Family_iff (by decide)] at hnot
        exact Nat.not_odd_iff_even.mp (fun hodd ↦ hnot ⟨rfl, hodd⟩)
      have h : (210 : Fin 256) = mirrorRule (conjRule 166) := by decide
      rw [h, isReversible_mirrorRule_iff, isReversible_conjRule_periodic_iff]
      exact rule166_periodic_irreversible_of_even (by omega) hEven
    | fixed =>
      have h : (210 : Fin 256) = mirrorRule 154 := by decide
      rw [h, isReversible_mirrorRule_iff]; exact h154_fix
  · -- 240 = mirror 170
    cases bc with
    | periodic => exact absurd ((isTableReversible_shift_iff (by decide) .periodic N).mpr rfl) hnot
    | fixed =>
      have h : (240 : Fin 256) = mirrorRule 170 := by decide
      rw [h, isReversible_mirrorRule_iff]; exact h170_fix

/-! ### Complete Classification Theorems -/

/-- **Main Classification Theorem (Sections 3, 4, 5.1, Table 1)**:
for every Wolfram rule `r : Fin 256`, boundary condition `bc`, and lattice size `N ≥ 4`,
the ECA `(r, bc, N)` is reversible if and only if it satisfies the Table 1 condition
`IsTableReversible r bc N`. -/
theorem isReversible_iff_isTableReversible (r : Fin 256) (bc : BoundaryCondition) {N : ℕ}
    (hN : 4 ≤ N) :
    IsReversible r bc N ↔ IsTableReversible r bc N := by
  constructor
  · intro hrev
    by_contra hnot
    by_cases hr : r ∈ reversibleRuleSet
    · exact not_isReversible_of_not_isTableReversible_mem hr bc (by omega) hnot hrev
    · exact irreversible_of_not_mem_reversibleRuleSet hr bc hN hrev
  · intro htab
    exact injective_of_circuitImplements (ecaCircuit_implements r bc N htab)

/-- **Main Quantum-Circuit Characterization (Abstract, Sections 3–5, Table 1)**:
for every `r : Fin 256`, `bc`, and `N ≥ 4`, the ECA `(r, bc, N)` can be implemented by a quantum
circuit if and only if `IsTableReversible r bc N` holds, in which case `ecaCircuit r bc N`
implements it using at most `6 * N` gates. -/
theorem circuitImplementable_iff_isTableReversible (r : Fin 256) (bc : BoundaryCondition)
    {N : ℕ} (hN : 4 ≤ N) :
    (∃ C : Circuit N, CircuitImplements C (ecaStep r bc N)) ↔ IsTableReversible r bc N :=
  (eca_circuitImplements_iff_isReversible r bc N).trans
    (isReversible_iff_isTableReversible r bc hN)

/-- **Exact 22-Rule Characterization (`main.tex:47`, `main.tex:100`)**:
a rule `r : Fin 256` belongs to `reversibleRuleSet` (of cardinality 22) if and only if it is
reversible for some boundary condition and some `N ≥ 4`. -/
theorem mem_reversibleRuleSet_iff (r : Fin 256) :
    r ∈ reversibleRuleSet ↔ ∃ bc : BoundaryCondition, ∃ N : ℕ, 4 ≤ N ∧ IsReversible r bc N := by
  constructor
  · intro hr
    rcases exists_isTableReversible_of_mem hr with ⟨bc, N, hN, htab⟩
    exact ⟨bc, N, hN, (isReversible_iff_isTableReversible r bc hN).mpr htab⟩
  · rintro ⟨bc, N, hN, hrev⟩
    by_contra hnot
    exact irreversible_of_not_mem_reversibleRuleSet hnot bc hN hrev

/-- Exact count of permanently irreversible rules (for `N ≥ 4`): `256 - 22 = 234` (noting
Section 5.1 `main.tex:236` prints `"233 of 255"`). -/
theorem card_irreversibleRules_eq_234 :
    (Finset.univ \ reversibleRuleSet).card = 234 := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    card_reversibleRuleSet]

/-! ### Non-vacuity and Figure 1 concrete witnesses (`main.tex:327-419`) -/

/-- Figure 1a witness (`main.tex:345`): Rule 170, `N = 7`, periodic BC (`6` gates, arity `≤ 2`). -/
theorem figure1a_rule170_n7_witness :
    CircuitImplements (ecaCircuit 170 .periodic 7) (ecaStep 170 .periodic 7) ∧
      (ecaCircuit 170 .periodic 7).length = 6 ∧
      AllGatesArityLe 2 (ecaCircuit 170 .periodic 7) := by
  rw [ecaCircuit_170]
  exact ⟨circuit170_implements 7, length_circuit170 7, allGatesArityLe_circuit170 7⟩

/-- Figure 1b witness (`main.tex:362`): Rule 60, `N = 7`, fixed BC (`6` gates, arity `≤ 2`). -/
theorem figure1b_rule60_n7_witness :
    CircuitImplements (ecaCircuit 60 .fixed 7) (ecaStep 60 .fixed 7) ∧
      (ecaCircuit 60 .fixed 7).length = 6 ∧
      AllGatesArityLe 2 (ecaCircuit 60 .fixed 7) := by
  rw [ecaCircuit_60]
  exact ⟨circuit60_implements 7, length_circuit60 7, allGatesArityLe_circuit60 7⟩

/-- Figure 1c witness (`main.tex:380`): Rule 90, `N = 8`, fixed BC (arity `≤ 2`). -/
theorem figure1c_rule90_n8_witness :
    CircuitImplements (ecaCircuit 90 .fixed 8) (ecaStep 90 .fixed 8) ∧
      (ecaCircuit 90 .fixed 8).length ≤ 24 ∧
      AllGatesArityLe 2 (ecaCircuit 90 .fixed 8) := by
  rw [ecaCircuit_90]
  exact ⟨circuit90_implements 8 (by omega) ⟨4, rfl⟩, length_circuit90_le 8,
    allGatesArityLe_circuit90 8⟩

/-- Figure 1d witness (`main.tex:397`): Rule 150, `N = 7`, periodic BC (arity `≤ 2`). -/
theorem figure1d_rule150_n7_witness :
    CircuitImplements (ecaCircuit 150 .periodic 7) (ecaStep 150 .periodic 7) ∧
      (ecaCircuit 150 .periodic 7).length ≤ 35 ∧
      AllGatesArityLe 2 (ecaCircuit 150 .periodic 7) := by
  rw [ecaCircuit_150]
  exact ⟨circuit150_periodic_implements 7 (by omega), length_circuit150_le .periodic 7,
    allGatesArityLe_circuit150 .periodic 7⟩

/-- Figure 1e witness (`main.tex:416`): Rule 166, `N = 9`, periodic BC
(`23` gates, max arity `6`). -/
theorem figure1e_rule166_n9_witness :
    CircuitImplements (ecaCircuit 166 .periodic 9) (ecaStep 166 .periodic 9) ∧
      (ecaCircuit 166 .periodic 9).length = 23 ∧
      AllGatesArityLe 6 (ecaCircuit 166 .periodic 9) ∧
      ∃ g ∈ ecaCircuit 166 .periodic 9, g.arity = 6 := by
  rw [ecaCircuit_166]
  exact ⟨circuit166_implements 9 ⟨4, rfl⟩,
    length_circuit166_of_odd ⟨4, rfl⟩ (by omega),
    allGatesArityLe_circuit166 9,
    exists_gate_arity_eq_circuit166 ⟨4, rfl⟩ (by omega)⟩

end Papers.arxiv_2501_06648
