module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lennart Binkowski, Marvin Schwiering,
   "Quantum Fisher-Yates shuffle: Unifying methods for generating uniform superpositions of
   permutations", arXiv:2504.17965, https://arxiv.org/abs/2504.17965. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17965.OneHotEntangling
public import Papers.arxiv_2504_17965.OneHotDisentangling
public import Papers.arxiv_2504_17965.Entangling
public import Papers.arxiv_2504_17965.Disentangling
public import Papers.arxiv_2504_17965.StatePrep
public import Papers.arxiv_2504_17965.OneHotPrep
public import Papers.arxiv_2504_17965.Registers
public import Papers.arxiv_2504_17965.Schedule
public import Papers.arxiv_2504_17965.Binary
import Mathlib.Tactic.Ring

/-!
# Exact Resource Counts, Borrowed-Ancilla Decomposition, and Source Notes

This module collects the exact quantitative resource formulas of Section IV (`main.tex:428-625`)
of Binkowski and Schwiering (`arXiv:2504.17965`), directly verified on our executable circuit
schedules:
- **Qubit counts**: Eqs. (7)–(11) (`main.tex:442-470`) and one-hot qubit counts (Table II).
- **Gate counts**: Eqs. (12)–(16) (`main.tex:484-522`).
- **Cycle counts**: Eqs. (17)–(19) (`main.tex:535-563`) and repaired Eqs. (20)–(21)
  (`main.tex:566-580`).
- **Borrowed-ancilla `C^k X` cost** (`main.tex:614-624`): `toffoliGateCost`, `borrowedMcxGateCost`,
  its linear bound `O(k)`, and idle-qubit availability for `n ≥ 3`.
- **Compiling counterexamples for `## Formalization Notes`**:
  1. `counterexample_entanglingShuffleCycleCount_printed` and
     `counterexample_entanglingLightShuffleCycleCount_printed` disproving the printed
     `C(C^{|i|_bin} X)` exponent in Eqs. (20)–(21) (`main.tex:568-578`).
  2. `counterexample_shuklaVedula_printed_cryCount` disproving the printed `s_0, …, s_{Δ(i+1)}`
     indexing and `(Δ(i+1) - 1) G(CRY)` term in Eqs. (22)–(23) (`main.tex:589-603`).

## Main definitions

- `toffoliGateCost`, `borrowedMcxGateCost`, `borrowedGateCosts`: borrowed-ancilla `C^k X` cost
  model (`main.tex:615-624`).
- `printedEq20CycleCount`, `printedEq21CycleCount`: literal printed formulas from Eqs. (20)–(21)
  used in the formal counterexamples.

## Main results

- `eq7_disentanglingStatePrep_qubitCount` through `eq11_entanglingLightShuffle_qubitCount`.
- `eq12_disentanglingStatePrep_gateCount` through `eq16_entanglingLightShuffle_gateCount`.
- `eq17_disentanglingStatePrep_cycleCount` through
  `eq21_entanglingLightShuffle_cycleCount_repaired`.
- `borrowedMcxGateCost_eq_of_ge_three`, `borrowedMcxGateCost_le_linear`,
  `borrowedAncilla_available`.
- `counterexample_entanglingShuffleCycleCount_printed`,
  `counterexample_entanglingLightShuffleCycleCount_printed`,
  `counterexample_shuklaVedula_printed_cryCount`.
-/

namespace Papers.arxiv_2504_17965

public section

/-! ### Exact Qubit Counts (Eqs. (7)–(11), `main.tex:442-470`) -/

/-- **Eq. (7) (`main.tex:442-444`)**: `Q(A) = n ⌈log₂ n⌉ + ⌈log₂ n⌉ = (n + 1) ⌈log₂ n⌉`. -/
theorem eq7_disentanglingStatePrep_qubitCount (n : ℕ) :
    qubitCountA n = (n + 1) * Nat.clog 2 n := by
  rw [qubitCountA_eq, permWidth_eq]
  ring

/-- **Eq. (8) (`main.tex:451-453`)**: `Q(Ã) = n ⌈log₂ n⌉ + ∑_{i=1}^{n-1} |i|_bin`. -/
theorem eq8_entanglingStatePrep_qubitCount (n : ℕ) :
    qubitCountATilde n = n * Nat.clog 2 n + ∑ i ∈ Finset.Ico 1 n, numBits i := by
  rw [qubitCountATilde_eq, permWidth_eq, entanglingAncillaQubits_eq]

/-- **Eq. (9) (`main.tex:457-459`)**:
`Q(B) = Q(A) + m n = (n + 1) ⌈log₂ n⌉ + m n`. -/
theorem eq9_disentanglingShuffle_qubitCount (m n : ℕ) :
    qubitCountB m n = qubitCountA n + m * n ∧
      qubitCountB m n = (n + 1) * Nat.clog 2 n + m * n := by
  constructor
  · rw [qubitCountB_eq]; ring
  · rw [qubitCountB_eq, qubitCountA_eq, permWidth_eq]; ring

/-- **Eq. (10) (`main.tex:463-465`)**:
`Q(B̃) = Q(Ã) + m n = n ⌈log₂ n⌉ + ∑_{i=1}^{n-1} |i|_bin + m n`. -/
theorem eq10_entanglingShuffle_qubitCount (m n : ℕ) :
    qubitCountBTilde m n = qubitCountATilde n + m * n ∧
      qubitCountBTilde m n =
        n * Nat.clog 2 n + (∑ i ∈ Finset.Ico 1 n, numBits i) + m * n := by
  constructor
  · rw [qubitCountBTilde_eq]; ring
  · rw [qubitCountBTilde_eq, qubitCountATilde_eq, permWidth_eq, entanglingAncillaQubits_eq]
    ring

/-- **Eq. (11) (`main.tex:468-470`)**:
`Q(C) = Q(B̃) - n ⌈log₂ n⌉ = ∑_{i=1}^{n-1} |i|_bin + m n`. -/
theorem eq11_entanglingLightShuffle_qubitCount (m n : ℕ) :
    qubitCountC m n = qubitCountBTilde m n - n * Nat.clog 2 n ∧
      qubitCountC m n = (∑ i ∈ Finset.Ico 1 n, numBits i) + m * n := by
  constructor
  · rw [qubitCountC_eq, qubitCountBTilde_eq, qubitCountATilde_eq, permWidth_eq]; omega
  · rw [qubitCountC_eq, entanglingAncillaQubits_eq]; ring

/-- Closed-form qubit counts for the five one-hot variants (`main.tex:676-680, 691-700`). -/
theorem oneHot_qubitCounts (m n : ℕ) :
    qubitCountAOH n = n * Nat.clog 2 n + (n - 1) ∧
    qubitCountATildeOH n = n * Nat.clog 2 n + n * (n - 1) / 2 ∧
    qubitCountBOH m n = n * Nat.clog 2 n + (n - 1) + m * n ∧
    qubitCountBTildeOH m n = n * Nat.clog 2 n + n * (n - 1) / 2 + m * n ∧
    qubitCountCOH m n = n * (n - 1) / 2 + m * n := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [qubitCountAOH_eq, permWidth_eq]
  · rw [qubitCountATildeOH_eq, permWidth_eq, oneHotAncillaQubits_eq]
  · rw [qubitCountBOH_eq, qubitCountAOH_eq, permWidth_eq]; ring
  · rw [qubitCountBTildeOH_eq, qubitCountATildeOH_eq, permWidth_eq, oneHotAncillaQubits_eq]
    ring
  · rw [qubitCountCOH_eq, oneHotAncillaQubits_eq]; ring

/-! ### Exact Gate Counts (Eqs. (12)–(16), `main.tex:484-522`) -/

/-- **Eq. (12) (`main.tex:484-489`)**: Exact gate count of Algorithm 3 (`A`). -/
theorem eq12_disentanglingStatePrep_gateCount (n : ℕ) (gc : GateCosts) :
    (disentanglingStatePrepSchedule n).gateCount gc =
      ∑ i ∈ Finset.Ico 1 n,
        (hammingWeight i * gc.x + (shuklaVedulaSchedule i).gateCount gc +
          i * Nat.clog 2 n * (2 * gc.cx + gc.mcx (numBits i + 1)) +
          ∑ j ∈ Finset.Icc 1 i, hammingWeight j * gc.mcx (numBits i)) := by
  simpa only [permWidth_eq] using disentanglingStatePrep_gateCount n gc

/-- **Eq. (13) (`main.tex:492-497`)**: Exact gate count of Algorithm 4 (`Ã`). -/
theorem eq13_entanglingStatePrep_gateCount (n : ℕ) (gc : GateCosts) :
    (entanglingStatePrepSchedule n).gateCount gc =
      ∑ i ∈ Finset.Ico 1 n,
        (hammingWeight i * gc.x + (shuklaVedulaSchedule i).gateCount gc +
          i * Nat.clog 2 n * (2 * gc.cx + gc.mcx (numBits i + 1))) := by
  simpa only [permWidth_eq] using entanglingStatePrep_gateCount n gc

/-- **Eq. (14) (`main.tex:501-508`)**: Exact gate count of Algorithm 5 (`B`), both in relation to
`G(A)` and expanded. -/
theorem eq14_disentanglingShuffle_gateCount (m n : ℕ) (gc : GateCosts) :
    (disentanglingShuffleSchedule m n).gateCount gc =
      (disentanglingStatePrepSchedule n).gateCount gc +
        ∑ i ∈ Finset.Ico 1 n, i * m * (2 * gc.cx + gc.mcx (numBits i + 1)) ∧
    (disentanglingShuffleSchedule m n).gateCount gc =
      ∑ i ∈ Finset.Ico 1 n,
        (hammingWeight i * gc.x + (shuklaVedulaSchedule i).gateCount gc +
          i * (Nat.clog 2 n + m) * (2 * gc.cx + gc.mcx (numBits i + 1)) +
          ∑ j ∈ Finset.Icc 1 i, hammingWeight j * gc.mcx (numBits i)) := by
  refine ⟨?_, by simpa only [permWidth_eq] using disentanglingShuffle_gateCount m n gc⟩
  rw [disentanglingShuffle_gateCount, disentanglingStatePrep_gateCount, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Eq. (15) (`main.tex:511-517`)**: Exact gate count of Algorithm 6 (`B̃`), both in relation to
`G(Ã)` and expanded. -/
theorem eq15_entanglingShuffle_gateCount (m n : ℕ) (gc : GateCosts) :
    (entanglingShuffleSchedule m n).gateCount gc =
      (entanglingStatePrepSchedule n).gateCount gc +
        ∑ i ∈ Finset.Ico 1 n, i * m * (2 * gc.cx + gc.mcx (numBits i + 1)) ∧
    (entanglingShuffleSchedule m n).gateCount gc =
      ∑ i ∈ Finset.Ico 1 n,
        (hammingWeight i * gc.x + (shuklaVedulaSchedule i).gateCount gc +
          i * (Nat.clog 2 n + m) * (2 * gc.cx + gc.mcx (numBits i + 1))) := by
  refine ⟨?_, by simpa only [permWidth_eq] using entanglingShuffle_gateCount m n gc⟩
  rw [entanglingShuffle_gateCount, entanglingStatePrep_gateCount, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Eq. (16) (`main.tex:520-522`)**: Exact gate count of Algorithm 7 (`C`). -/
theorem eq16_entanglingLightShuffle_gateCount (m n : ℕ) (gc : GateCosts) :
    (entanglingLightShuffleSchedule m n).gateCount gc =
      ∑ i ∈ Finset.Ico 1 n,
        ((shuklaVedulaSchedule i).gateCount gc +
          i * m * (2 * gc.cx + gc.mcx (numBits i + 1))) :=
  entanglingLightShuffle_gateCount m n gc

/-! ### Exact Cycle Counts (Eqs. (17)–(19) & Repaired Eqs. (20)–(21), `main.tex:535-580`) -/

/-- **Eq. (17) (`main.tex:535-540`)**: Exact cycle count of Algorithm 3 (`A`) for `n ≥ 2`. -/
theorem eq17_disentanglingStatePrep_cycleCount {n : ℕ} (hn : 2 ≤ n) (gc : GateCosts) :
    (disentanglingStatePrepSchedule n).cycleCount gc =
      gc.x + ∑ i ∈ Finset.Ico 1 n,
        ((shuklaVedulaSchedule i).cycleCount gc +
          i * Nat.clog 2 n * (2 * gc.cx + gc.mcx (numBits i + 1)) +
          ∑ j ∈ Finset.Icc 1 i, hammingWeight j * gc.mcx (numBits i)) := by
  rw [disentanglingStatePrep_cycleCount, ite_eq_left hn, permWidth_eq]

/-- **Eq. (18) (`main.tex:547-552`)**: Exact cycle count of Algorithm 4 (`Ã`) for `n ≥ 2`. -/
theorem eq18_entanglingStatePrep_cycleCount {n : ℕ} (hn : 2 ≤ n) (gc : GateCosts) :
    (entanglingStatePrepSchedule n).cycleCount gc =
      gc.x + ((Finset.Ico 1 n).sup fun i ↦ (shuklaVedulaSchedule i).cycleCount gc) +
      ∑ i ∈ Finset.Ico 1 n, i * Nat.clog 2 n * (2 * gc.cx + gc.mcx (numBits i + 1)) := by
  rw [entanglingStatePrep_cycleCount, ite_eq_left hn, permWidth_eq]

/-- **Eq. (19) (`main.tex:557-563`)**: Exact cycle count of Algorithm 5 (`B`) for `n ≥ 2`. -/
theorem eq19_disentanglingShuffle_cycleCount {m n : ℕ} (hn : 2 ≤ n) (gc : GateCosts) :
    (disentanglingShuffleSchedule m n).cycleCount gc =
      (disentanglingStatePrepSchedule n).cycleCount gc +
        ∑ i ∈ Finset.Ico 1 n, i * m * (2 * gc.cx + gc.mcx (numBits i + 1)) ∧
    (disentanglingShuffleSchedule m n).cycleCount gc =
      gc.x + ∑ i ∈ Finset.Ico 1 n,
        ((shuklaVedulaSchedule i).cycleCount gc +
          i * (Nat.clog 2 n + m) * (2 * gc.cx + gc.mcx (numBits i + 1)) +
          ∑ j ∈ Finset.Icc 1 i, hammingWeight j * gc.mcx (numBits i)) := by
  have hB := disentanglingShuffle_cycleCount m n gc
  have hA := disentanglingStatePrep_cycleCount n gc
  rw [ite_eq_left hn, permWidth_eq] at hB hA
  refine ⟨?_, hB⟩
  rw [hB, hA, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Repaired Eq. (20) (`main.tex:566-572`)**: Exact cycle count of Algorithm 6 (`B̃`) for `n ≥ 2`,
with the repaired `gc.mcx (numBits i + 1)` term matching Eq. (18) and the `C^c SWAP` decomposition
(see `counterexample_entanglingShuffleCycleCount_printed`). -/
theorem eq20_entanglingShuffle_cycleCount_repaired {m n : ℕ} (hn : 2 ≤ n) (gc : GateCosts) :
    (entanglingShuffleSchedule m n).cycleCount gc =
      (entanglingStatePrepSchedule n).cycleCount gc +
        ∑ i ∈ Finset.Ico 1 n, i * m * (2 * gc.cx + gc.mcx (numBits i + 1)) ∧
    (entanglingShuffleSchedule m n).cycleCount gc =
      gc.x + ((Finset.Ico 1 n).sup fun i ↦ (shuklaVedulaSchedule i).cycleCount gc) +
      ∑ i ∈ Finset.Ico 1 n, i * (Nat.clog 2 n + m) * (2 * gc.cx + gc.mcx (numBits i + 1)) := by
  have hB := entanglingShuffle_cycleCount m n gc
  have hA := entanglingStatePrep_cycleCount n gc
  rw [ite_eq_left hn, permWidth_eq] at hB hA
  refine ⟨?_, hB⟩
  rw [hB, hA, add_assoc (gc.x + _), ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Repaired Eq. (21) (`main.tex:575-580`)**: Exact cycle count of Algorithm 7 (`C`), with the
repaired `gc.mcx (numBits i + 1)` term (see
`counterexample_entanglingLightShuffleCycleCount_printed`). -/
theorem eq21_entanglingLightShuffle_cycleCount_repaired (m n : ℕ) (gc : GateCosts) :
    (entanglingLightShuffleSchedule m n).cycleCount gc =
      ((Finset.Ico 1 n).sup fun i ↦ (shuklaVedulaSchedule i).cycleCount gc) +
      ∑ i ∈ Finset.Ico 1 n, i * m * (2 * gc.cx + gc.mcx (numBits i + 1)) :=
  entanglingLightShuffle_cycleCount m n gc

/-! ### Borrowed-Ancilla `C^k X` Decomposition Cost (`main.tex:614-624`) -/

/-- Optimal ancilla-free Toffoli (`C²X`) decomposition cost: `6 CX + 7 RZ + 2 H`
(`main.tex:615, 624`; Shende & Markov 2008; Nielsen & Chuang Fig. 4.9). -/
def toffoliGateCost (gc : GateCosts) : ℕ :=
  6 * gc.cx + 7 * gc.rz + 2 * gc.h

/-- Borrowed-ancilla `C^k X` gate cost (`main.tex:615-624`): `C^1 X` costs `gc.cx`, Toffoli `C²X`
costs `toffoliGateCost gc`, and for `k ≥ 3` the toggle-based dirty-ancilla decomposition uses
`4 (k - 2)` Toffoli gates (`4 (k - 2) (6 G(CX) + 7 G(RZ) + 2 G(H))`). -/
def borrowedMcxGateCost (gc : GateCosts) (k : ℕ) : ℕ :=
  if k ≤ 1 then gc.cx
  else if k = 2 then toffoliGateCost gc
  else 4 * (k - 2) * toffoliGateCost gc

/-- Exact formula `G(C^k X) = 4 (k - 2) (6 G(CX) + 7 G(RZ) + 2 G(H))` for `k ≥ 3`
(`main.tex:624`). -/
theorem borrowedMcxGateCost_eq_of_ge_three (gc : GateCosts) {k : ℕ} (hk : 3 ≤ k) :
    borrowedMcxGateCost gc k = 4 * (k - 2) * (6 * gc.cx + 7 * gc.rz + 2 * gc.h) := by
  have h1 : ¬ k ≤ 1 := by omega
  have h2 : k ≠ 2 := by omega
  simp [borrowedMcxGateCost, h1, h2, toffoliGateCost]

/-- Linear upper bound `borrowedMcxGateCost gc k ≤ (4 * toffoliGateCost gc + gc.cx) * k` for all
`k ≥ 1` (`main.tex:647`, `G(C^k X) ∈ O(k)`). -/
theorem borrowedMcxGateCost_le_linear (gc : GateCosts) {k : ℕ} (hk : 1 ≤ k) :
    borrowedMcxGateCost gc k ≤ (4 * toffoliGateCost gc + gc.cx) * k := by
  unfold borrowedMcxGateCost
  split_ifs with h1 h2
  · have hk1 : k = 1 := by omega
    subst hk1; omega
  · subst h2; omega
  · have hle : 4 * (k - 2) * toffoliGateCost gc ≤ 4 * k * toffoliGateCost gc := by
      have : k - 2 ≤ k := Nat.sub_le k 2
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 this)
    calc 4 * (k - 2) * toffoliGateCost gc
      _ ≤ 4 * k * toffoliGateCost gc := hle
      _ ≤ 4 * k * toffoliGateCost gc + gc.cx * k := Nat.le_add_right _ _
      _ = (4 * toffoliGateCost gc + gc.cx) * k := by ring

/-- Concrete `GateCosts` instance instantiating `mcx` with the borrowed-ancilla formula
`borrowedMcxGateCost base` (`main.tex:624`). -/
def borrowedGateCosts (base : GateCosts) : GateCosts where
  x := base.x
  h := base.h
  ry := base.ry
  rz := base.rz
  cx := base.cx
  ch := base.ch
  cry := base.cry
  mcx := borrowedMcxGateCost base

/-- The `mcx` field of `borrowedGateCosts base` is `borrowedMcxGateCost base`. -/
theorem borrowedGateCosts_mcx (base : GateCosts) (k : ℕ) :
    (borrowedGateCosts base).mcx k = borrowedMcxGateCost base k := by rfl

/-- Idle-qubit availability for borrowed-ancilla `C^{|i|_bin + 1} X` (`main.tex:621`): for `n ≥ 3`
and every iteration `1 ≤ i < n`, the `n - 2` idle permutation subregisters not participating in a
swap `(j, i)` supply at least `(numBits i + 1) - 2` dirty qubits (needed for toggle-based
`C^{|i|_bin + 1} X`). -/
theorem borrowedAncilla_available {n i : ℕ} (hn : 3 ≤ n) (hin : i < n) :
    (numBits i + 1) - 2 ≤ (n - 2) * permWidth n := by
  have hle : numBits i ≤ permWidth n := numBits_le_permWidth hin
  have h1 : 1 * permWidth n ≤ (n - 2) * permWidth n := Nat.mul_le_mul_right _ (by omega)
  omega

/-! ### Compiling Formalization Notes Counterexamples (`main.tex:566-580, 589-603`) -/

/-- Unit base gate-cost profile assigning cost `1` to every elementary gate. -/
def unitGateCosts : GateCosts :=
  ⟨1, 1, 1, 1, 1, 1, 1, fun _ ↦ 1⟩

/-- Literal printed RHS of Eq. (20) (`main.tex:569-570`), which prints `C(C^{|i|_bin} X)` instead
of `C(C^{|i|_bin + 1} X)`. -/
noncomputable def printedEq20CycleCount (m n : ℕ) (gc : GateCosts) : ℕ :=
  gc.x + ((Finset.Ico 1 n).sup fun i ↦ (shuklaVedulaSchedule i).cycleCount gc) +
  ∑ i ∈ Finset.Ico 1 n, i * (Nat.clog 2 n + m) * (2 * gc.cx + gc.mcx (numBits i))

/-- Literal printed RHS of Eq. (21) (`main.tex:577-578`), which prints `C(C^{|i|_bin} X)` instead
of `C(C^{|i|_bin + 1} X)`. -/
noncomputable def printedEq21CycleCount (m n : ℕ) (gc : GateCosts) : ℕ :=
  ((Finset.Ico 1 n).sup fun i ↦ (shuklaVedulaSchedule i).cycleCount gc) +
  ∑ i ∈ Finset.Ico 1 n, i * m * (2 * gc.cx + gc.mcx (numBits i))

/-- **Formalization Note 1 (Counterexample to printed Eq. (20), `main.tex:568-571`)**:
For `n = 2`, `m = 1`, and the physically grounded borrowed-ancilla cost model
`gc := borrowedGateCosts unitGateCosts` (where every elementary gate has cost `1`, `G(CX) = 1`,
and Toffoli `G(C²X) = 15`), the printed Eq. (20) formula strictly disagrees with the actual cycle
count of `entanglingShuffleSchedule 1 2` (it gives `7 + C(U_1)` instead of `35 + C(U_1)`, omitting
`+ 1` in the `C^{|i|_bin + 1} X` control count). -/
theorem counterexample_entanglingShuffleCycleCount_printed :
    let gc := borrowedGateCosts unitGateCosts
    printedEq20CycleCount 1 2 gc ≠ (entanglingShuffleSchedule 1 2).cycleCount gc ∧
    printedEq20CycleCount 1 2 gc < (entanglingShuffleSchedule 1 2).cycleCount gc := by
  intro gc
  have hIco : Finset.Ico 1 2 = {1} := by decide
  have hnb1 : numBits 1 = 1 := by rw [numBits_eq_log_two_add_one (by decide)]; decide
  have hclog2 : Nat.clog 2 2 = 1 := by decide
  have hmcx1 : gc.mcx 1 = 1 := by simp [gc, borrowedGateCosts, borrowedMcxGateCost, unitGateCosts]
  have hmcx2 : gc.mcx 2 = 15 := by
    simp [gc, borrowedGateCosts, borrowedMcxGateCost, toffoliGateCost, unitGateCosts]
  have hmcx_nb1 : gc.mcx (numBits 1) = 1 := by rw [hnb1, hmcx1]
  have hmcx_nb1s : gc.mcx (numBits 1 + 1) = 15 := by rw [hnb1, hmcx2]
  have hcx : gc.cx = 1 := rfl
  have hx : gc.x = 1 := rfl
  have hpr : printedEq20CycleCount 1 2 gc = 7 + (shuklaVedulaSchedule 1).cycleCount gc := by
    rw [printedEq20CycleCount, hIco, Finset.sup_singleton, Finset.sum_singleton,
      hclog2, hmcx_nb1, hcx, hx]
    omega
  have hact : (entanglingShuffleSchedule 1 2).cycleCount gc =
      35 + (shuklaVedulaSchedule 1).cycleCount gc := by
    rw [(eq20_entanglingShuffle_cycleCount_repaired (m := 1) (n := 2) (by decide) gc).2,
      hIco, Finset.sup_singleton, Finset.sum_singleton, hclog2, hmcx_nb1s, hcx, hx]
    omega
  omega

/-- **Formalization Note 1b (Counterexample to printed Eq. (21), `main.tex:577-578`)**:
Under the same parameters `n = 2`, `m = 1`, and `gc := borrowedGateCosts unitGateCosts`, the
printed Eq. (21) formula strictly undercounts `(entanglingLightShuffleSchedule 1 2).cycleCount gc`
(`3 + C(U_1)` vs. `17 + C(U_1)`). -/
theorem counterexample_entanglingLightShuffleCycleCount_printed :
    let gc := borrowedGateCosts unitGateCosts
    printedEq21CycleCount 1 2 gc ≠ (entanglingLightShuffleSchedule 1 2).cycleCount gc ∧
    printedEq21CycleCount 1 2 gc < (entanglingLightShuffleSchedule 1 2).cycleCount gc := by
  intro gc
  have hIco : Finset.Ico 1 2 = {1} := by decide
  have hnb1 : numBits 1 = 1 := by rw [numBits_eq_log_two_add_one (by decide)]; decide
  have hmcx1 : gc.mcx 1 = 1 := by simp [gc, borrowedGateCosts, borrowedMcxGateCost, unitGateCosts]
  have hmcx2 : gc.mcx 2 = 15 := by
    simp [gc, borrowedGateCosts, borrowedMcxGateCost, toffoliGateCost, unitGateCosts]
  have hmcx_nb1 : gc.mcx (numBits 1) = 1 := by rw [hnb1, hmcx1]
  have hmcx_nb1s : gc.mcx (numBits 1 + 1) = 15 := by rw [hnb1, hmcx2]
  have hcx : gc.cx = 1 := rfl
  have hpr : printedEq21CycleCount 1 2 gc = 3 + (shuklaVedulaSchedule 1).cycleCount gc := by
    rw [printedEq21CycleCount, hIco, Finset.sup_singleton, Finset.sum_singleton, hmcx_nb1, hcx]
    omega
  have hact : (entanglingLightShuffleSchedule 1 2).cycleCount gc =
      17 + (shuklaVedulaSchedule 1).cycleCount gc := by
    rw [eq21_entanglingLightShuffle_cycleCount_repaired,
      hIco, Finset.sup_singleton, Finset.sum_singleton, hmcx_nb1s, hcx]
    omega
  omega

/-- **Formalization Note 2 (Counterexample to printed Eqs. (22)–(23) indexing and `CRY` count,
`main.tex:589-603`)**:
At `i = 2` (`i + 1 = 3 = 2⁰ + 2¹`, not a power of 2, `Δ(3) = 2`), the set-bit list
`setBitPositions 3 = [0, 1]` has length `2` (so indexing `s_0, …, s_{Δ(3)}` with `Δ(3) + 1 = 3`
elements on `main.tex:589` is 1 element out of bounds), and the Shukla–Vedula circuit `U_2` uses
**`0`** `CRY` gates (`Δ(3) - 2 = 0`), strictly disagreeing with the printed `(Δ(3) - 1) = 1`
coefficient in Eqs. (22)–(23) (`main.tex:593, 600`). -/
theorem counterexample_shuklaVedula_printed_cryCount :
    let gcCry : GateCosts := ⟨0, 0, 0, 0, 0, 0, 1, fun _ ↦ 0⟩
    ¬ (∃ r : ℕ, 2 + 1 = 2 ^ r) ∧
    (setBitPositions 3).length = 2 ∧
    hammingWeight 3 = 2 ∧
    (shuklaVedulaSchedule 2).gateCount gcCry = 0 ∧
    (shuklaVedulaSchedule 2).cycleCount gcCry = 0 ∧
    (shuklaVedulaSchedule 2).gateCount gcCry ≠ (hammingWeight 3 - 1) * gcCry.cry := by
  intro gcCry
  have hnpow : ¬ ∃ r : ℕ, 2 + 1 = 2 ^ r := by
    rintro ⟨r, hr⟩
    have hr2 : r < 2 := by
      by_contra hge
      have h4 : 4 ≤ 2 ^ r := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    interval_cases r <;> simp at hr
  have hnb3 : numBits 3 = 2 := by rw [numBits_eq_log_two_add_one (by decide)]; decide
  have hmem3 : ∀ b : ℕ, b ∈ setBitPositions 3 ↔ b = 0 ∨ b = 1 := by
    intro b
    constructor
    · intro hb
      have hlt : b < 2 := by rw [← hnb3]; exact lt_numBits_of_mem_setBitPositions hb
      omega
    · rintro (rfl | rfl) <;> exact mem_setBitPositions.mpr (by decide)
  have hpos3 : setBitPositions 3 = [0, 1] := by
    have hpw := setBitPositions_pairwise_lt 3
    have h0 : 0 ∈ setBitPositions 3 := (hmem3 0).mpr (Or.inl rfl)
    have h1 : 1 ∈ setBitPositions 3 := (hmem3 1).mpr (Or.inr rfl)
    cases hl : setBitPositions 3 with
    | nil => simp [hl] at h0
    | cons a l1 =>
      rw [hl] at hpw h0 h1
      have ha : a = 0 ∨ a = 1 := (hmem3 a).mp (by rw [hl]; exact List.mem_cons_self)
      cases l1 with
      | nil =>
        rcases ha with rfl | rfl
        · simp at h1
        · simp at h0
      | cons b l2 =>
        have hlt_ab : a < b := (List.pairwise_cons.mp hpw).1 b List.mem_cons_self
        have hb : b = 0 ∨ b = 1 :=
          (hmem3 b).mp (by rw [hl]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        have hab : a = 0 ∧ b = 1 := by omega
        rcases hab with ⟨rfl, rfl⟩
        cases l2 with
        | nil => rfl
        | cons c l3 =>
          have hlt_bc : 1 < c :=
            (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 c List.mem_cons_self
          have hc : c = 0 ∨ c = 1 := (hmem3 c).mp
            (by rw [hl]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          omega
  have hlen : (setBitPositions 3).length = 2 := by rw [hpos3]; rfl
  have hhw : hammingWeight 3 = 2 := by
    have := length_setBitPositions 3
    omega
  have hne1 : hammingWeight (2 + 1) ≠ 1 := by
    rw [show (2 + 1 : ℕ) = 3 from rfl, hhw]; decide
  have hg : (shuklaVedulaSchedule 2).gateCount gcCry = 0 := by
    rw [shuklaVedula_gateCount_non_pow_two gcCry (i := 2) (by decide) hne1, hhw]
    simp [gcCry]
  have hc : (shuklaVedulaSchedule 2).cycleCount gcCry = 0 := by
    rw [shuklaVedula_cycleCount_non_pow_two gcCry (i := 2) (by decide) hne1, hhw]
    simp [gcCry]
  refine ⟨hnpow, hlen, hhw, hg, hc, ?_⟩
  rw [hg, hhw]
  simp [gcCry]

end

end Papers.arxiv_2504_17965
