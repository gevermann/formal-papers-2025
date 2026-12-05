module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Buhrman, Niklas Galke, Konstantinos
   Meichanetzidis, "Formal Framework for Quantum Advantage", arXiv:2510.01953,
   https://arxiv.org/abs/2510.01953. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01953.LogBFSRun
public import Papers.arxiv_2510_01953.ExpQSETH

/-!
# Theorem 4: Quantum Hard Instances for `SAT`

This module formalizes **Theorem 4** of Buhrman–Galke–Meichanetzidis (`arXiv:2510.01953`):
1. **Part 1 (`theorem4_part1`, `theorem4_part1_seq`)**: Assuming `NP ⊈ BQP`, for every polynomial
   time bound `t` (polytime-computable in unary), fixed confidence bias `ε₀ > 0`, and constant `C`,
   there exist infinitely many (via a strictly length-increasing sequence `φs : ℕ → CNF ℕ`)
   satisfiable CNF formulas with `C * Nat.log 2 |encCNF φ| < Qic^t_{ε₀}(encCNF φ : SAT)`.
2. **Part 2 (`theorem4_part2`, `theorem4_part2_seq`)**: Assuming `ExpQSETH`, there is a universal
   compilation degree `D_univ ≥ 1` (depending only on `ε₀`) such that for all `δ, γ > 0` with
   `D_univ * (2 * δ + γ) < 1 / 2`, there exist infinitely many satisfiable CNF formulas (strictly
   increasing in both variable count and encoding length) with
   `⌊δ * φ.numVars⌋ < Qic^{2^{⌈γ⌉ + ⌈γ v⌉}}_{ε₀}(encCNF φ : SAT)`.
3. **Combined Statement (`theorem4`)** and ground non-vacuity witnesses (`theorem4_ground_witness`).
-/

public section

namespace Papers.arxiv_2510_01953

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-- **Theorem 4, Part 1**: If `NP ⊈ BQP`, then for every constant `C`, length threshold `N₀`,
polytime-computable unary time bound `t`, and confidence gap `ε₀ > 0`, there is a satisfiable
CNF formula `φ` with `N₀ ≤ (encCNF φ).length` exceeding `C * Nat.log 2 (encCNF φ).length`. -/
theorem theorem4_part1
    (hNP : ¬ NP encBits ⊆ BQP encBits) (C N₀ : ℕ) {t : ℕ → ℕ}
    (ht_comp : ComputableInPolyTime t encUnary encUnary) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ φ : CNF ℕ, N₀ ≤ (encCNF φ).length ∧ φ ∈ SAT ∧
      (C * Nat.log 2 (encCNF φ).length : ℕ∞) <
        QicTimeBoundedWithGap (encCNF '' SAT) t ε₀ (encCNF φ) :=
  qicWithGap_sat_omega_log_of_not_NP_subset_BQP hNP C N₀ ht_comp hε₀

/-- **Theorem 4, Part 1 (infinite `StrictMono` sequence)**: If `NP ⊈ BQP`, then for every `C`,
polytime `t`, and gap `ε₀ > 0`, there exists a sequence `φs : ℕ → CNF ℕ` of satisfiable CNF formulas
with strictly increasing encoding lengths `(encCNF (φs k)).length` such that every `φs k` satisfies
`C * Nat.log 2 (encCNF (φs k)).length < QicTimeBoundedWithGap (encCNF '' SAT) t ε₀ (encCNF (φs k))`.
-/
theorem theorem4_part1_seq
    (hNP : ¬ NP encBits ⊆ BQP encBits) (C : ℕ) {t : ℕ → ℕ}
    (ht_comp : ComputableInPolyTime t encUnary encUnary) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ φs : ℕ → CNF ℕ,
      StrictMono (fun k => (encCNF (φs k)).length) ∧
      ∀ k : ℕ, φs k ∈ SAT ∧
        (C * Nat.log 2 (encCNF (φs k)).length : ℕ∞) <
          QicTimeBoundedWithGap (encCNF '' SAT) t ε₀ (encCNF (φs k)) := by
  have hstep : ∀ N₀ : ℕ, ∃ φ : CNF ℕ, N₀ ≤ (encCNF φ).length ∧ φ ∈ SAT ∧
      (C * Nat.log 2 (encCNF φ).length : ℕ∞) <
        QicTimeBoundedWithGap (encCNF '' SAT) t ε₀ (encCNF φ) :=
    fun N₀ => theorem4_part1 hNP C N₀ ht_comp hε₀
  choose F hF_len hF_sat hF_qic using hstep
  let seq : ℕ → CNF ℕ := Nat.rec (F 1) fun _ cur => F ((encCNF cur).length + 1)
  refine ⟨seq, strictMono_nat_of_lt_succ fun k => ?_, fun k => ?_⟩
  · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hF_len ((encCNF (seq k)).length + 1))
  · cases k with
    | zero => exact ⟨hF_sat 1, hF_qic 1⟩
    | succ k => exact ⟨hF_sat ((encCNF (seq k)).length + 1), hF_qic ((encCNF (seq k)).length + 1)⟩

/-- **Theorem 4, Part 2**: Assuming `ExpQSETH`, for every fixed confidence gap `ε₀ > 0` there is a
universal degree `D_univ ≥ 1` such that whenever `0 < δ`, `0 < γ`, and
`D_univ * (2 * δ + γ) < 1 / 2`,
there exist satisfiable CNF formulas `φ` of arbitrarily large variable count `V₀` with
`⌊δ * φ.numVars⌋ < QicFnTimeBoundedWithGap (encCNF '' SAT) (varExpTime γ) ε₀ (encCNF φ)`. -/
theorem theorem4_part2 (hQSETH : ExpQSETH) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ D_univ : ℕ, 0 < D_univ ∧ ∀ {δ γ : ℝ}, 0 < δ → 0 < γ →
      (D_univ : ℝ) * (2 * δ + γ) < 1 / 2 → ∀ V₀ : ℕ,
        ∃ φ : CNF ℕ, V₀ ≤ φ.numVars ∧ φ ∈ SAT ∧
          (Nat.floor (δ * (φ.numVars : ℝ)) : ℕ∞) <
            QicFnTimeBoundedWithGap (encCNF '' SAT) (varExpTime γ) ε₀ (encCNF φ) :=
  qicWithGap_sat_linear_of_ExpQSETH hQSETH hε₀

/-- **Theorem 4, Part 2 (infinite `StrictMono` sequence)**: Assuming `ExpQSETH`, under the linear
regime `D_univ * (2 * δ + γ) < 1 / 2` there is a sequence `φs : ℕ → CNF ℕ` of satisfiable CNF
formulas with strictly increasing variable count `(φs k).numVars` and encoding length
`(encCNF (φs k)).length`, each violating the `δ * φ.numVars` upper bound. -/
theorem theorem4_part2_seq (hQSETH : ExpQSETH) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ D_univ : ℕ, 0 < D_univ ∧ ∀ {δ γ : ℝ}, 0 < δ → 0 < γ →
      (D_univ : ℝ) * (2 * δ + γ) < 1 / 2 →
      ∃ φs : ℕ → CNF ℕ,
        StrictMono (fun k => (φs k).numVars) ∧
        StrictMono (fun k => (encCNF (φs k)).length) ∧
        ∀ k : ℕ, φs k ∈ SAT ∧
          (Nat.floor (δ * ((φs k).numVars : ℝ)) : ℕ∞) <
            QicFnTimeBoundedWithGap (encCNF '' SAT) (varExpTime γ) ε₀ (encCNF (φs k)) :=
  qicWithGap_sat_linear_seq_of_ExpQSETH hQSETH hε₀

/-- **Theorem 4 (combined)**: Pairs Part 1 (`NP ⊈ BQP → Ω(log |x|)` quantum instance complexity for
`SAT`) and Part 2 (`ExpQSETH → Ω(v)` quantum instance complexity for `SAT` under `varExpTime`). -/
theorem theorem4 {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ((¬ NP encBits ⊆ BQP encBits) → ∀ (C : ℕ) {t : ℕ → ℕ},
        ComputableInPolyTime t encUnary encUnary →
        ∃ φs : ℕ → CNF ℕ,
          StrictMono (fun k => (encCNF (φs k)).length) ∧
          ∀ k : ℕ, φs k ∈ SAT ∧
            (C * Nat.log 2 (encCNF (φs k)).length : ℕ∞) <
              QicTimeBoundedWithGap (encCNF '' SAT) t ε₀ (encCNF (φs k))) ∧
    (ExpQSETH →
      ∃ D_univ : ℕ, 0 < D_univ ∧ ∀ {δ γ : ℝ}, 0 < δ → 0 < γ →
        (D_univ : ℝ) * (2 * δ + γ) < 1 / 2 →
        ∃ φs : ℕ → CNF ℕ,
          StrictMono (fun k => (φs k).numVars) ∧
          StrictMono (fun k => (encCNF (φs k)).length) ∧
          ∀ k : ℕ, φs k ∈ SAT ∧
            (Nat.floor (δ * ((φs k).numVars : ℝ)) : ℕ∞) <
              QicFnTimeBoundedWithGap (encCNF '' SAT) (varExpTime γ) ε₀ (encCNF (φs k))) :=
  ⟨fun hNP C {_t} ht => theorem4_part1_seq hNP C ht hε₀, fun hQ => theorem4_part2_seq hQ hε₀⟩

/-- Ground non-vacuity witness for **Theorem 4**: exhibits a concrete satisfiable formula in `SAT`,
its positive encoding length, and the exponential variable-time step value
`varExpTime (1/4) = 2`. -/
theorem theorem4_ground_witness :
    ([[(0, true)]] : CNF ℕ) ∈ SAT ∧
      0 < (encCNF ([[(0, true)]] : CNF ℕ)).length ∧
      CNF.numVars ([[(0, true)]] : CNF ℕ) = 1 ∧
      varExpTime (1 / 4 : ℝ) (encCNF ([[(0, true)]] : CNF ℕ)) = 2 := by
  obtain ⟨hsat, hvars, hval⟩ := expQSETH_varExpTime_ground_witness
  exact ⟨hsat, List.length_pos_of_ne_nil (by simp [encCNF]), hvars, hval⟩

end Papers.arxiv_2510_01953
