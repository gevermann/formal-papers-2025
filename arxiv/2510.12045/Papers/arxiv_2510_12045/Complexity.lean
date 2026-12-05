module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onur Eren Arpaci, Raouf Boutaba, Florian
   Kerschbaum, "Over-Threshold Multiparty Private Set Intersection for Collaborative Network
   Intrusion Detection", arXiv:2510.12045, https://arxiv.org/abs/2510.12045. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset

/-!
# Computational and Communication Complexity (`arXiv:2510.12045`, Section 6.2)

This module formalizes the theoretical complexity analysis in Section 6.2 (`main.tex:401-442`)
and the binomial scalability remarks in Section 6.4 (`main.tex:558, 585`) of Arpaci, Boutaba,
and Kerschbaum (`arXiv:2510.12045`):

- **Theorem 3** (`thm:comp`, `main.tex:406-413`): Aggregator computational complexity is
  `O(t^2 * M * Nat.choose N t)`.
- **Corollary** (`main.tex:415`): Two-party PSI (`N = t = 2`) has Aggregator complexity `O(M)`,
  and full-threshold MP-PSI (`N = t`) has Aggregator complexity `O(N^2 * M)`.
- **Theorem 4** (`main.tex:417-423`): Participant computational complexity in the non-interactive
  protocol is `O(t * M)`.
- **Theorem 5** (`main.tex:426-432`): Communication complexity of the non-interactive protocol is
  `O(t * M * N)`.
- **Theorem 6** (`main.tex:434-441`): Communication complexity of the collusion-safe protocol is
  `O(t * k * M * N)` and it runs in `5` communication rounds (`3` batched OPR-SS + `1` batched
  OPRF + `1` participant–Aggregator exchange).
- **Scalability remarks** (`main.tex:558, 585`): `(N.choose t : ℝ) < (Real.exp 1 * N / t) ^ t`
  for `1 ≤ t ≤ N`, and unimodality of `N.choose t` around `N / 2`.
-/

public section

namespace Papers.arxiv_2510_12045

open Asymptotics Filter

/-! ### 1. Protocol Dimension Constants & Exact Operation/Message/Round Counts -/

/-- Number of hash sub-tables constructed by each participant (`main.tex:307, 422, 440`). -/
def numSubtables : ℕ := 20

/-- Number of insertions per sub-table under the second-insertion optimization
(`main.tex:422, 440`, Appendix `sec:doubleinsert`). -/
def insertionsPerSubtable : ℕ := 2

/-- Number of bins in each sub-table (`M * t`, `main.tex:307`). -/
def binsPerSubtable (M t : ℕ) : ℕ := M * t

/-- Total number of bins in a participant's `Shares` table (`20 * M * t`, `main.tex:307`). -/
def totalTableBins (M t : ℕ) : ℕ := numSubtables * binsPerSubtable M t

/-- Number of `t`-sized participant coalitions tested by the Aggregator (`main.tex:315, 412`),
proved equal to `N.choose t`. -/
def coalitionCount (N t : ℕ) : ℕ :=
  (Finset.powersetCard t (Finset.univ : Finset (Fin N))).card

/-- The number of `t`-sized participant coalitions equals `N.choose t`. -/
@[simp] theorem coalitionCount_eq_choose (N t : ℕ) : coalitionCount N t = N.choose t := by
  simp [coalitionCount]

/-- Cost of precomputing the `t` Lagrange weights at `0` for one `t`-sized coalition (`t * t`
field operations) plus evaluating `totalTableBins M t` length-`t` inner products (`2 * t` field
operations per bin: `t` multiplications and `t` additions) across all `coalitionCount N t`
participant combinations (`thm:comp`, `main.tex:406-413`). -/
def aggregatorCompCost (N M t : ℕ) : ℕ :=
  coalitionCount N t * (t * t + totalTableBins M t * (2 * t))

/-- Participant computational cost in the non-interactive protocol (`main.tex:417-423`):
creating `numSubtables * insertionsPerSubtable * M = 40 * M` secret shares (each degree-`t - 1`
polynomial share taking `2 * t` hash/field operations), filling up to `totalTableBins M t` empty
bins, and matching up to `totalTableBins M t` returned indexes. -/
def participantCompCost (M t : ℕ) : ℕ :=
  numSubtables * insertionsPerSubtable * M * (2 * t) + totalTableBins M t + totalTableBins M t

/-- Communication cost (total field elements / bin indexes transmitted) of the non-interactive
protocol (`main.tex:426-432`): each of `N` participants sends `totalTableBins M t` shares and
receives at most `totalTableBins M t` reconstruction indexes. -/
def nonInteractiveCommCost (N M t : ℕ) : ℕ :=
  N * (totalTableBins M t + totalTableBins M t)

/-- Communication cost of the collusion-safe protocol (`main.tex:434-441`) parameterized by the
per-invocation OPR-SS constant `cOprss` (for `O(t * k)` per OPR-SS call) and per-key-holder OPRF
constant `cOprf` (for `O(k)` per multi-key OPRF call), over `numSubtables * insertionsPerSubtable *
M * N = 40 * M * N` invocations plus the participant–Aggregator exchange. -/
def collusionSafeCommCost (cOprss cOprf N M t k : ℕ) : ℕ :=
  numSubtables * insertionsPerSubtable * M * N * (cOprss * t * k + cOprf * k) +
    nonInteractiveCommCost N M t

/-- Number of batched communication rounds for OPR-SS (`main.tex:440`, Mahdavi et al.). -/
def oprssBatchedRounds : ℕ := 3

/-- Number of batched communication rounds for multi-key 2HashDH OPRF (`main.tex:440`). -/
def oprfBatchedRounds : ℕ := 1

/-- Number of communication rounds between participants and the Aggregator (`main.tex:440`). -/
def aggregatorExchangeRounds : ℕ := 1

/-- Total communication rounds of the collusion-safe protocol (`main.tex:435, 440`). -/
def collusionSafeRounds : ℕ :=
  oprssBatchedRounds + oprfBatchedRounds + aggregatorExchangeRounds

/-! ### 2. Theorem 3 (`thm:comp`, `main.tex:406-413`) & Corollary (`main.tex:415`) -/

/-- Exact closed form for `aggregatorCompCost`. -/
theorem aggregatorCompCost_eq (N M t : ℕ) :
    aggregatorCompCost N M t = N.choose t * (t ^ 2 + 40 * t ^ 2 * M) := by
  simp only [aggregatorCompCost, coalitionCount_eq_choose, totalTableBins, numSubtables,
    binsPerSubtable]
  ring

/-- Concrete upper bound for Theorem 3 (`thm:comp`, `main.tex:406-413`): for all `M ≥ 1`,
`aggregatorCompCost N M t ≤ 41 * (t^2 * M * N.choose t)`. -/
theorem aggregatorCompCost_le (N M t : ℕ) (hM : 1 ≤ M) :
    aggregatorCompCost N M t ≤ 41 * (t ^ 2 * M * N.choose t) := by
  rw [aggregatorCompCost_eq]
  have h1 : t ^ 2 ≤ t ^ 2 * M := Nat.le_mul_of_pos_right _ (by omega)
  calc
    N.choose t * (t ^ 2 + 40 * t ^ 2 * M)
        ≤ N.choose t * (t ^ 2 * M + 40 * t ^ 2 * M) := by gcongr
    _ = 41 * (t ^ 2 * M * N.choose t) := by ring

/-- Concrete matching lower bound for `aggregatorCompCost`:
`40 * (t^2 * M * N.choose t) ≤ aggregatorCompCost N M t`. -/
theorem le_aggregatorCompCost (N M t : ℕ) :
    40 * (t ^ 2 * M * N.choose t) ≤ aggregatorCompCost N M t := by
  rw [aggregatorCompCost_eq]
  calc
    40 * (t ^ 2 * M * N.choose t) = N.choose t * (40 * t ^ 2 * M) := by ring
    _ ≤ N.choose t * (t ^ 2 + 40 * t ^ 2 * M) := by gcongr; exact Nat.le_add_left _ _

/-- **Theorem 3** (`thm:comp`, `main.tex:406-413`): The Aggregator computational complexity is
`O(t^2 * M * Nat.choose N t)` uniformly over all valid protocol parameters (`M ≥ 1`). -/
theorem theorem_aggregator_comp_complexity :
    (fun p : ℕ × ℕ × ℕ => (aggregatorCompCost p.1 p.2.1 p.2.2 : ℝ))
      =O[Filter.principal {p : ℕ × ℕ × ℕ | 1 ≤ p.2.1}]
    (fun p : ℕ × ℕ × ℕ => ((p.2.2 ^ 2 * p.2.1 * p.1.choose p.2.2 : ℕ) : ℝ)) := by
  refine IsBigO.of_bound 41 ?_
  rw [eventually_principal]
  intro p hp
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast aggregatorCompCost_le p.1 p.2.1 p.2.2 hp

/-- **Corollary of Theorem 3, Part 1** (`main.tex:415`): For two-party set intersection
(`N = t = 2`), the Aggregator computational complexity is `O(M)`. -/
theorem corollary_aggregator_comp_two_party :
    (fun M : ℕ => (aggregatorCompCost 2 M 2 : ℝ)) =O[atTop] (fun M : ℕ => (M : ℝ)) := by
  refine IsBigO.of_bound 164 ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have h := aggregatorCompCost_le 2 M 2 hM
  have hchoose : Nat.choose 2 2 = 1 := by decide
  rw [hchoose] at h
  have h' : aggregatorCompCost 2 M 2 ≤ 164 * M := by omega
  exact_mod_cast h'

/-- **Corollary of Theorem 3, Part 2** (`main.tex:415`): When the threshold equals the number of
participants (`N = t`), the Aggregator computational complexity is `O(N^2 * M)`. -/
theorem corollary_aggregator_comp_full_threshold :
    (fun p : ℕ × ℕ => (aggregatorCompCost p.1 p.2 p.1 : ℝ))
      =O[Filter.principal {p : ℕ × ℕ | 1 ≤ p.2}]
    (fun p : ℕ × ℕ => ((p.1 ^ 2 * p.2 : ℕ) : ℝ)) := by
  refine IsBigO.of_bound 41 ?_
  rw [eventually_principal]
  intro p hp
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have h := aggregatorCompCost_le p.1 p.2 p.1 hp
  rw [Nat.choose_self, mul_one] at h
  exact_mod_cast h

/-! ### 3. Theorem 4 (`main.tex:417-423`): Participant Computational Complexity -/

/-- Exact closed form for `participantCompCost`. -/
theorem participantCompCost_eq (M t : ℕ) : participantCompCost M t = 120 * (t * M) := by
  simp only [participantCompCost, totalTableBins, numSubtables, insertionsPerSubtable,
    binsPerSubtable]
  ring

/-- **Theorem 4** (`main.tex:417-423`): The computational complexity of each participant in the
non-interactive protocol is `O(t * M)`. -/
theorem theorem_participant_comp_complexity :
    (fun p : ℕ × ℕ => (participantCompCost p.1 p.2 : ℝ))
      =O[⊤]
    (fun p : ℕ × ℕ => ((p.2 * p.1 : ℕ) : ℝ)) := by
  refine IsBigO.of_bound 120 ?_
  rw [eventually_top]
  intro p
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _),
    participantCompCost_eq]
  push_cast
  exact le_rfl

/-! ### 4. Theorem 5 (`main.tex:426-432`): Non-Interactive Communication Complexity -/

/-- Exact closed form for `nonInteractiveCommCost`. -/
theorem nonInteractiveCommCost_eq (N M t : ℕ) :
    nonInteractiveCommCost N M t = 40 * (t * M * N) := by
  simp only [nonInteractiveCommCost, totalTableBins, numSubtables, binsPerSubtable]
  ring

/-- **Theorem 5** (`main.tex:426-432`): The communication complexity of the non-interactive
protocol is `O(t * M * N)`. -/
theorem theorem_nonInteractive_comm_complexity :
    (fun p : ℕ × ℕ × ℕ => (nonInteractiveCommCost p.1 p.2.1 p.2.2 : ℝ))
      =O[⊤]
    (fun p : ℕ × ℕ × ℕ => ((p.2.2 * p.2.1 * p.1 : ℕ) : ℝ)) := by
  refine IsBigO.of_bound 40 ?_
  rw [eventually_top]
  intro p
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _),
    nonInteractiveCommCost_eq]
  push_cast
  exact le_rfl

/-! ### 5. Theorem 6 (`main.tex:434-441`): Collusion-Safe Communication Complexity & Rounds -/

/-- Concrete upper bound for Theorem 6 (`main.tex:434-441`): for all `t ≥ 1` and `k ≥ 1`,
`collusionSafeCommCost cOprss cOprf N M t k ≤ 40 * (cOprss + cOprf + 1) * (t * k * M * N)`. -/
theorem collusionSafeCommCost_le (cOprss cOprf N M t k : ℕ) (ht : 1 ≤ t) (hk : 1 ≤ k) :
    collusionSafeCommCost cOprss cOprf N M t k ≤
      40 * (cOprss + cOprf + 1) * (t * k * M * N) := by
  simp only [collusionSafeCommCost, numSubtables, insertionsPerSubtable, nonInteractiveCommCost_eq]
  have h1 : cOprf * k ≤ cOprf * (t * k) := by
    calc
      cOprf * k = cOprf * (1 * k) := by ring
      _ ≤ cOprf * (t * k) := by gcongr
  have h2 : t * M * N ≤ t * k * M * N := by
    calc
      t * M * N = t * 1 * M * N := by ring
      _ ≤ t * k * M * N := by gcongr
  calc
    20 * 2 * M * N * (cOprss * t * k + cOprf * k) + 40 * (t * M * N)
        ≤ 20 * 2 * M * N * (cOprss * t * k + cOprf * (t * k)) + 40 * (t * k * M * N) := by
          gcongr
    _ = 40 * (cOprss + cOprf + 1) * (t * k * M * N) := by ring

/-- Exact round count for Theorem 6 (`main.tex:435, 440`): the collusion-safe protocol runs in
`5` communication rounds (`3` batched OPR-SS + `1` batched OPRF + `1` Aggregator round). -/
theorem collusionSafeRounds_eq_five : collusionSafeRounds = 5 := by
  rfl

/-- **Theorem 6** (`main.tex:434-441`): The communication complexity of the collusion-safe
protocol is `O(t * k * M * N)` (for any fixed per-call OPR-SS/OPRF constants `cOprss, cOprf` over
all valid parameters `t ≥ 1, k ≥ 1`) and it executes in `5` communication rounds. -/
theorem theorem_collusionSafe_comm_complexity (cOprss cOprf : ℕ) :
    ((fun p : ℕ × ℕ × ℕ × ℕ => (collusionSafeCommCost cOprss cOprf p.1 p.2.1 p.2.2.1 p.2.2.2 : ℝ))
      =O[Filter.principal {p : ℕ × ℕ × ℕ × ℕ | 1 ≤ p.2.2.1 ∧ 1 ≤ p.2.2.2}]
      (fun p : ℕ × ℕ × ℕ × ℕ => ((p.2.2.1 * p.2.2.2 * p.2.1 * p.1 : ℕ) : ℝ))) ∧
    collusionSafeRounds = 5 := by
  refine ⟨IsBigO.of_bound (40 * (cOprss + cOprf + 1) : ℕ) ?_, collusionSafeRounds_eq_five⟩
  rw [eventually_principal]
  intro p ⟨ht, hk⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast collusionSafeCommCost_le cOprss cOprf p.1 p.2.1 p.2.2.1 p.2.2.2 ht hk

/-! ### 6. Binomial Growth & Unimodality Remarks (`main.tex:558, 585`) -/

/-- Strict binomial upper bound (`main.tex:558`): `(N.choose t : ℝ) < (e * N / t)^t` for all
`1 ≤ t ≤ N`. -/
theorem choose_lt_exp_mul_div_pow {N t : ℕ} (ht : 1 ≤ t) (htN : t ≤ N) :
    (N.choose t : ℝ) < (Real.exp 1 * N / t) ^ t := by
  have hsum := Real.sum_choose_le_exp_pow htN
  have hsplit : (N.choose 0 : ℝ) + (N.choose t : ℝ) ≤
      ∑ i ∈ Finset.range (t + 1), (N.choose i : ℝ) := by
    have h0mem : (0 : ℕ) ∈ Finset.range (t + 1) := Finset.mem_range.mpr (by omega)
    have htmem : t ∈ (Finset.range (t + 1)).erase 0 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (Nat.lt_succ_self t)⟩
    calc
      (N.choose 0 : ℝ) + (N.choose t : ℝ)
          ≤ (N.choose 0 : ℝ) + ∑ i ∈ (Finset.range (t + 1)).erase 0, (N.choose i : ℝ) := by
            gcongr
            exact Finset.single_le_sum (fun i _ => Nat.cast_nonneg _) htmem
      _ = ∑ i ∈ Finset.range (t + 1), (N.choose i : ℝ) :=
            Finset.add_sum_erase (Finset.range (t + 1)) (fun i => (N.choose i : ℝ)) h0mem
  have h0 : (N.choose 0 : ℝ) = 1 := by simp
  have heq : (Real.exp 1 / (t : ℝ) * (N : ℝ)) ^ t = (Real.exp 1 * (N : ℝ) / (t : ℝ)) ^ t := by
    ring
  linarith [hsum, hsplit, h0, heq]

/-- Unimodality of `N.choose t` on the left half (`main.tex:585`): `N.choose t` is monotone
increasing for `t ≤ N / 2`. -/
theorem choose_mono_le_half {N t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ N / 2) :
    N.choose t₁ ≤ N.choose t₂ := by
  induction h12 with
  | refl => exact le_rfl
  | @step m _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- Unimodality of `N.choose t` on the right half (`main.tex:585`): `N.choose t` is antitone
decreasing for `N / 2 ≤ t ≤ N`. -/
theorem choose_anti_ge_half {N t₁ t₂ : ℕ} (h1 : N / 2 ≤ t₁) (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ N) :
    N.choose t₂ ≤ N.choose t₁ := by
  by_cases heq : t₁ = t₂
  · subst heq; exact le_rfl
  · by_cases hmid : N - t₁ ≤ N / 2
    · rw [← Nat.choose_symm h2, ← Nat.choose_symm (by omega : t₁ ≤ N)]
      exact choose_mono_le_half (by omega) hmid
    · -- Only possible for odd `N` with `t₁ = N / 2`, where `choose N t₁ = choose N (t₁ + 1)`.
      have ht1 : t₁ = N / 2 := by omega
      have hsym : N.choose (t₁ + 1) = N.choose t₁ := by
        rw [← Nat.choose_symm (by omega : t₁ + 1 ≤ N)]
        congr 1
        omega
      rw [← hsym, ← Nat.choose_symm h2, ← Nat.choose_symm (by omega : t₁ + 1 ≤ N)]
      exact choose_mono_le_half (by omega) (by omega)

end Papers.arxiv_2510_12045
