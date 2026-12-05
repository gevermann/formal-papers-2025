module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joon Soo Yoo, Taeho Kim, Ji Won Yoon,
   "Versatile and Fast Location-Based Private Information Retrieval with Fully Homomorphic
   Encryption over the Torus", arXiv:2506.12761, https://arxiv.org/abs/2506.12761. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2506_12761.CoreAlgs
public import Papers.arxiv_2506_12761.Security

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Theoretical Parallel Resource Complexity and Speed-up Bounds for VeLoPIR

This module formalizes Section 6.1 parallel unit allocations (`main.tex:402-458`) and Section 7
("Theoretical Resource Complexity", `main.tex:461-474`) of Joon Soo Yoo, Taeho Kim, and
Ji Won Yoon, *Versatile and Fast Location-Based Private Information Retrieval with Fully
Homomorphic Encryption over the Torus* (`arXiv:2506.12761`).

## Main definitions

- `Papers.arxiv_2506_12761.OperationalMode`: the three VeLoPIR operational modes (`intV`, `coV`,
  `idM`, `main.tex:268-277`).
- `Papers.arxiv_2506_12761.homCompParallelUnits`, `homEQParallelUnits`,
  `homBitwiseANDParallelUnits`, `intVMidParallelUnits`, `coVMidParallelUnits`,
  `validationParallelUnits`, `outerEvalParallelUnits`, `homSumParallelUnits`,
  `veLoPIRPeakParallelUnits`, `veLoPIRTotalParallelUnits`: exact parallel processing unit counts
  across innermost, mid-level, and outermost optimization tiers (`main.tex:402-458`).

- `Papers.arxiv_2506_12761.veLoPIRSequentialWork`, `veLoPIRParallelSpan`, `veLoPIRSpeedup`:
  concrete circuit gate-count work, parallel critical-path depth, and ideal speed-up ratio
  (`main.tex:472-474`).

## Main results

- `Papers.arxiv_2506_12761.homSumParallelUnits_le`: `(M / 2) * l_S ≤ (M * l_S) / 2`
  (`main.tex:457`).
- `Papers.arxiv_2506_12761.veLoPIRTotalParallelUnits_intV_le`,
  `veLoPIRTotalParallelUnits_coV_le`, `veLoPIRTotalParallelUnits_idM_le`: explicit constant-`2`
  bounds in terms of `M * (l_S + d * l_I)`.
- `Papers.arxiv_2506_12761.thm_parallel_resource_complexity_isBigO` and
  `thm_parallel_resource_complexity_isTheta` (`main.tex:465-467`): formal `Asymptotics.IsBigO`
  and `Asymptotics.IsTheta` confirmation of `O(M · (l_S + d · l_I))` parallel resource complexity.
- `Papers.arxiv_2506_12761.veLoPIRSpeedup_le` and `thm_theoretical_speedup_isBigO`
  (`main.tex:472-474`): concrete work-over-span speed-up bound `O(M · (l_S + d · l_I))`.
-/

public section

namespace Papers.arxiv_2506_12761

/-- The three operational modes of VeLoPIR (`main.tex:268-277`). -/
inductive OperationalMode where
  /-- Interval Validation (`IntV`): bounding-box membership `x_left ≤ x < x_right ∧ ...`. -/
  | intV
  /-- Coordinate Validation (`CoV`): exact coordinate matching. -/
  | coV
  /-- Identifier Matching (`IdM`): direct symbolic identifier matching. -/
  | idM
  deriving DecidableEq

/-- Innermost parallel processing units for `HomCompLE` and `HomCompL`: `l_I` (`main.tex:402`). -/
def homCompParallelUnits (lI : ℕ) : ℕ := lI

/-- Innermost parallel processing units for `HomEQ` / `HomEqOPT`: `l_I` (`main.tex:405`). -/
def homEQParallelUnits (lI : ℕ) : ℕ := lI

/-- Mid-level parallel processing units for `HomBitwiseAND`: `l_S` (`main.tex:415`). -/
def homBitwiseANDParallelUnits (lS : ℕ) : ℕ := lS

/-- Mid-level parallel processing units for `IntV`: `2 * d` (`main.tex:428`). -/
def intVMidParallelUnits (d : ℕ) : ℕ := 2 * d

/-- Mid-level parallel processing units for `CoV`: `d` (`main.tex:431`). -/
def coVMidParallelUnits (d : ℕ) : ℕ := d

/-- Full mid+inner parallel processing units for validating a single record under mode `mode`. -/
def validationParallelUnits (mode : OperationalMode) (d lI : ℕ) : ℕ :=
  match mode with
  | .intV => intVMidParallelUnits d * homCompParallelUnits lI
  | .coV => coVMidParallelUnits d * homEQParallelUnits lI
  | .idM => homEQParallelUnits lI

/-- Outermost parallel processing units for parallel validation and zero-out across all `M`
database entries (`main.tex:434-445`). -/
def outerEvalParallelUnits (mode : OperationalMode) (M lS d lI : ℕ) : ℕ :=
  M * (validationParallelUnits mode d lI + homBitwiseANDParallelUnits lS)

/-- Outermost parallel processing units for pairwise `HomSum` reduction across `M` records of
bit-length `l_S` (`main.tex:457`): `⌊M / 2⌋ · l_S`. -/
def homSumParallelUnits (M lS : ℕ) : ℕ := (M / 2) * lS

/-- Maximum parallel units for `HomSum` satisfy `⌊M / 2⌋ · l_S ≤ ⌊(M · l_S) / 2⌋`
(`main.tex:457`). -/
theorem homSumParallelUnits_le (M lS : ℕ) : homSumParallelUnits M lS ≤ (M * lS) / 2 := by
  unfold homSumParallelUnits
  have h : 2 * ((M / 2) * lS) ≤ M * lS := by
    calc
      2 * ((M / 2) * lS) = (2 * (M / 2)) * lS := by ring
      _ ≤ M * lS := Nat.mul_le_mul_right lS (Nat.mul_div_le M 2)
  omega

/-- Peak concurrent parallel processing units across the validation/zero-out and `HomSum` stages.
-/
def veLoPIRPeakParallelUnits (mode : OperationalMode) (p : AuxiliaryParams) : ℕ :=
  max (outerEvalParallelUnits mode p.numEntries p.serviceBits p.coordDim p.intervalBits)
    (homSumParallelUnits p.numEntries p.serviceBits)

/-- Sum of parallel processing units allocated across the validation/zero-out and `HomSum` stages.
-/
def veLoPIRTotalParallelUnits (mode : OperationalMode) (p : AuxiliaryParams) : ℕ :=
  outerEvalParallelUnits mode p.numEntries p.serviceBits p.coordDim p.intervalBits +
    homSumParallelUnits p.numEntries p.serviceBits

/-- The paper's reference resource expression `M · (l_S + d · l_I)` (`main.tex:466`). -/
def resourceProfile (p : AuxiliaryParams) : ℕ :=
  p.numEntries * (p.serviceBits + p.coordDim * p.intervalBits)

/-- Peak concurrent units never exceed total allocated units. -/
theorem veLoPIRPeakParallelUnits_le_total (mode : OperationalMode) (p : AuxiliaryParams) :
    veLoPIRPeakParallelUnits mode p ≤ veLoPIRTotalParallelUnits mode p :=
  max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)

/-- Explicit upper bound for `IntV`: total parallel units `≤ 2 · M · (l_S + d · l_I)`. -/
theorem veLoPIRTotalParallelUnits_intV_le (p : AuxiliaryParams) :
    veLoPIRTotalParallelUnits .intV p ≤ 2 * resourceProfile p := by
  unfold veLoPIRTotalParallelUnits outerEvalParallelUnits validationParallelUnits
    intVMidParallelUnits homCompParallelUnits homBitwiseANDParallelUnits homSumParallelUnits
    resourceProfile
  have hdiv : p.numEntries / 2 ≤ p.numEntries := Nat.div_le_self _ _
  have hmul : (p.numEntries / 2) * p.serviceBits ≤ p.numEntries * p.serviceBits :=
    Nat.mul_le_mul_right p.serviceBits hdiv
  calc
    p.numEntries * (2 * p.coordDim * p.intervalBits + p.serviceBits) +
        (p.numEntries / 2) * p.serviceBits
      ≤ p.numEntries * (2 * p.coordDim * p.intervalBits + p.serviceBits) +
          p.numEntries * p.serviceBits := Nat.add_le_add_left hmul _
    _ = 2 * (p.numEntries * (p.serviceBits + p.coordDim * p.intervalBits)) := by ring

/-- Explicit lower bound for `IntV`: peak parallel units `≥ M · (l_S + d · l_I)`. -/
theorem resourceProfile_le_veLoPIRPeakParallelUnits_intV (p : AuxiliaryParams) :
    resourceProfile p ≤ veLoPIRPeakParallelUnits .intV p := by
  unfold veLoPIRPeakParallelUnits outerEvalParallelUnits validationParallelUnits
    intVMidParallelUnits homCompParallelUnits homBitwiseANDParallelUnits resourceProfile
  refine le_trans ?_ (le_max_left _ _)
  have h : p.serviceBits + p.coordDim * p.intervalBits ≤
      2 * p.coordDim * p.intervalBits + p.serviceBits := by
    have h1 : p.coordDim * p.intervalBits ≤ 2 * p.coordDim * p.intervalBits := by
      have : 1 * (p.coordDim * p.intervalBits) ≤ 2 * (p.coordDim * p.intervalBits) :=
        Nat.mul_le_mul_right _ (by decide)
      simpa [Nat.mul_assoc] using this
    omega
  exact Nat.mul_le_mul_left p.numEntries h

/-- Explicit upper bound for `CoV`: total parallel units `≤ 2 · M · (l_S + d · l_I)`. -/
theorem veLoPIRTotalParallelUnits_coV_le (p : AuxiliaryParams) :
    veLoPIRTotalParallelUnits .coV p ≤ 2 * resourceProfile p := by
  unfold veLoPIRTotalParallelUnits outerEvalParallelUnits validationParallelUnits
    coVMidParallelUnits homEQParallelUnits homBitwiseANDParallelUnits homSumParallelUnits
    resourceProfile
  have hdiv : p.numEntries / 2 ≤ p.numEntries := Nat.div_le_self _ _
  have hmul : (p.numEntries / 2) * p.serviceBits ≤ p.numEntries * p.serviceBits :=
    Nat.mul_le_mul_right p.serviceBits hdiv
  calc
    p.numEntries * (p.coordDim * p.intervalBits + p.serviceBits) +
        (p.numEntries / 2) * p.serviceBits
      ≤ p.numEntries * (p.coordDim * p.intervalBits + p.serviceBits) +
          p.numEntries * p.serviceBits := Nat.add_le_add_left hmul _
    _ ≤ 2 * (p.numEntries * (p.serviceBits + p.coordDim * p.intervalBits)) := by
      have hnonneg : p.numEntries * (p.coordDim * p.intervalBits) ≤
          2 * (p.numEntries * (p.coordDim * p.intervalBits)) := by omega
      linarith

/-- Explicit lower bound for `CoV`: peak parallel units `≥ M · (l_S + d · l_I)`. -/
theorem resourceProfile_le_veLoPIRPeakParallelUnits_coV (p : AuxiliaryParams) :
    resourceProfile p ≤ veLoPIRPeakParallelUnits .coV p := by
  unfold veLoPIRPeakParallelUnits outerEvalParallelUnits validationParallelUnits
    coVMidParallelUnits homEQParallelUnits homBitwiseANDParallelUnits resourceProfile
  refine le_trans ?_ (le_max_left _ _)
  rw [Nat.add_comm]

/-- Explicit upper bound for `IdM` (when `1 ≤ d`): total parallel units
`≤ 2 · M · (l_S + d · l_I)`. -/
theorem veLoPIRTotalParallelUnits_idM_le (p : AuxiliaryParams) (hd : 1 ≤ p.coordDim) :
    veLoPIRTotalParallelUnits .idM p ≤ 2 * resourceProfile p := by
  unfold veLoPIRTotalParallelUnits outerEvalParallelUnits validationParallelUnits
    homEQParallelUnits homBitwiseANDParallelUnits homSumParallelUnits resourceProfile
  have hdiv : p.numEntries / 2 ≤ p.numEntries := Nat.div_le_self _ _
  have hmul : (p.numEntries / 2) * p.serviceBits ≤ p.numEntries * p.serviceBits :=
    Nat.mul_le_mul_right p.serviceBits hdiv
  have hlI : p.intervalBits ≤ p.coordDim * p.intervalBits := by
    simpa using Nat.mul_le_mul_right p.intervalBits hd
  have houter : p.numEntries * (p.intervalBits + p.serviceBits) ≤
      p.numEntries * (p.coordDim * p.intervalBits + p.serviceBits) :=
    Nat.mul_le_mul_left p.numEntries (Nat.add_le_add_right hlI p.serviceBits)
  calc
    p.numEntries * (p.intervalBits + p.serviceBits) + (p.numEntries / 2) * p.serviceBits
      ≤ p.numEntries * (p.coordDim * p.intervalBits + p.serviceBits) +
          p.numEntries * p.serviceBits := Nat.add_le_add houter hmul
    _ ≤ 2 * (p.numEntries * (p.serviceBits + p.coordDim * p.intervalBits)) := by
      have hnonneg : p.numEntries * (p.coordDim * p.intervalBits) ≤
          2 * (p.numEntries * (p.coordDim * p.intervalBits)) := by omega
      linarith

/-- **Section 7 — Parallel Processing Resource Complexity (`main.tex:465-467`)**:
For both `IntV` and `CoV`, the total parallel processing resource complexity is
`O(M · (l_S + d · l_I))` uniformly over all parameter tuples (`Filter.⊤`). -/
theorem thm_parallel_resource_complexity_isBigO (mode : OperationalMode)
    (hmode : mode = .intV ∨ mode = .coV) :
    Asymptotics.IsBigO (⊤ : Filter AuxiliaryParams)
      (fun p ↦ (veLoPIRTotalParallelUnits mode p : ℝ))
      (fun p ↦ (resourceProfile p : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (2 : ℝ) ?_
  rw [Filter.eventually_top]
  intro p
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  rcases hmode with rfl | rfl
  · exact_mod_cast veLoPIRTotalParallelUnits_intV_le p
  · exact_mod_cast veLoPIRTotalParallelUnits_coV_le p

/-- **Section 7 — Tight `Θ(M · (l_S + d · l_I))` Resource Complexity**:
For both `IntV` and `CoV`, peak and total parallel processing units are asymptotically tight
(`Asymptotics.IsTheta`) with `M · (l_S + d · l_I)` uniformly over all parameter tuples. -/
theorem thm_parallel_resource_complexity_isTheta (mode : OperationalMode)
    (hmode : mode = .intV ∨ mode = .coV) :
    Asymptotics.IsTheta (⊤ : Filter AuxiliaryParams)
      (fun p ↦ (veLoPIRTotalParallelUnits mode p : ℝ))
      (fun p ↦ (resourceProfile p : ℝ)) := by
  refine ⟨thm_parallel_resource_complexity_isBigO mode hmode, ?_⟩
  refine Asymptotics.IsBigO.of_bound (1 : ℝ) ?_
  rw [Filter.eventually_top]
  intro p
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hle : resourceProfile p ≤ veLoPIRTotalParallelUnits mode p := by
    refine le_trans ?_ (veLoPIRPeakParallelUnits_le_total mode p)
    rcases hmode with rfl | rfl
    · exact resourceProfile_le_veLoPIRPeakParallelUnits_intV p
    · exact resourceProfile_le_veLoPIRPeakParallelUnits_coV p
  exact_mod_cast hle

/-- Parallel resource complexity for `IdM` on `1 ≤ d` is also `O(M · (l_S + d · l_I))`. -/
theorem thm_parallel_resource_complexity_idM_isBigO :
    Asymptotics.IsBigO (⊤ : Filter { p : AuxiliaryParams // 1 ≤ p.coordDim })
      (fun p ↦ (veLoPIRTotalParallelUnits .idM p.1 : ℝ))
      (fun p ↦ (resourceProfile p.1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (2 : ℝ) ?_
  rw [Filter.eventually_top]
  intro ⟨p, hd⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast veLoPIRTotalParallelUnits_idM_le p hd

/-- Parallel reduction depth summary tying Section 6.1's `HomEqOPT` and `HomSumOPT` tree depths
directly to `treeReduceDepth_eq_clog` (`main.tex:405, 449-457`). -/
theorem parallel_reduction_depths (lI M : ℕ) :
    treeReduceDepth lI = Nat.clog 2 lI ∧ treeReduceDepth M = Nat.clog 2 M :=
  ⟨treeReduceDepth_eq_clog lI, treeReduceDepth_eq_clog M⟩

/-- Sequential bootstrapped gate count of validating a single record under mode `mode`:
each `HomCompLE`/`HomCompL` bit step uses 4 bootstrapped gates (1 `HomXNOR` + 2 `HomAND` + 1
`HomOR` for `HomMUX`), and each `HomEQ` bit uses 2 bootstrapped gates (`HomXNOR` + `HomAND`). -/
def validationSequentialWork (mode : OperationalMode) (d lI : ℕ) : ℕ :=
  match mode with
  | .intV => 2 * d * (4 * lI)
  | .coV => d * (2 * lI)
  | .idM => 2 * lI

/-- Total sequential bootstrapped gate count of `VeLoPIR` across validation, `HomBitwiseAND`, and
`HomSum` (`main.tex:472-474`). -/
def veLoPIRSequentialWork (mode : OperationalMode) (p : AuxiliaryParams) : ℕ :=
  p.numEntries * (validationSequentialWork mode p.coordDim p.intervalBits + p.serviceBits) +
    p.numEntries * p.serviceBits

/-- Parallel critical-path gate depth (span `T_∞ ≥ 1`) of optimized `VeLoPIR` (`main.tex:405,
449-457, 472-474`): validation depth (`2 * l_I + clog₂(d)` for `IntV`, `1 + clog₂(l_I) + clog₂(d)`
for `CoV`, `1 + clog₂(l_I)` for `IdM`) plus `1` (`HomBitwiseAND`) plus `clog₂(M)` (`HomSumOPT`). -/
def veLoPIRParallelSpan (mode : OperationalMode) (p : AuxiliaryParams) : ℕ :=
  let valDepth :=
    match mode with
    | .intV => 1 + 2 * p.intervalBits + treeReduceDepth p.coordDim
    | .coV => 1 + treeReduceDepth p.intervalBits + treeReduceDepth p.coordDim
    | .idM => 1 + treeReduceDepth p.intervalBits
  valDepth + 1 + treeReduceDepth p.numEntries

/-- Parallel critical-path span is strictly positive (`≥ 1`). -/
theorem veLoPIRParallelSpan_pos (mode : OperationalMode) (p : AuxiliaryParams) :
    0 < veLoPIRParallelSpan mode p := by
  cases mode <;> simp [veLoPIRParallelSpan]

/-- Theoretical zero-overhead speed-up `W / T_∞` of parallelized `VeLoPIR` (`main.tex:472-474`). -/
noncomputable def veLoPIRSpeedup (mode : OperationalMode) (p : AuxiliaryParams) : ℝ :=
  (veLoPIRSequentialWork mode p : ℝ) / (veLoPIRParallelSpan mode p : ℝ)

/-- Sequential work bound `veLoPIRSequentialWork mode p ≤ 8 · M · (l_S + d · l_I)` for `IntV` and
`CoV`. -/
theorem veLoPIRSequentialWork_le (mode : OperationalMode) (hmode : mode = .intV ∨ mode = .coV)
    (p : AuxiliaryParams) :
    veLoPIRSequentialWork mode p ≤ 8 * resourceProfile p := by
  unfold veLoPIRSequentialWork validationSequentialWork resourceProfile
  rcases hmode with rfl | rfl
  · calc
      p.numEntries * (2 * p.coordDim * (4 * p.intervalBits) + p.serviceBits) +
          p.numEntries * p.serviceBits
        = 8 * (p.numEntries * (p.coordDim * p.intervalBits)) +
            2 * (p.numEntries * p.serviceBits) := by ring
      _ ≤ 8 * (p.numEntries * (p.coordDim * p.intervalBits)) +
            8 * (p.numEntries * p.serviceBits) := by omega
      _ = 8 * (p.numEntries * (p.serviceBits + p.coordDim * p.intervalBits)) := by ring
  · calc
      p.numEntries * (p.coordDim * (2 * p.intervalBits) + p.serviceBits) +
          p.numEntries * p.serviceBits
        = 2 * (p.numEntries * (p.coordDim * p.intervalBits)) +
            2 * (p.numEntries * p.serviceBits) := by ring
      _ ≤ 8 * (p.numEntries * (p.coordDim * p.intervalBits)) +
            8 * (p.numEntries * p.serviceBits) := by omega
      _ = 8 * (p.numEntries * (p.serviceBits + p.coordDim * p.intervalBits)) := by ring

/-- Concrete theoretical speed-up bound (`main.tex:472-474`):
`veLoPIRSpeedup mode p ≤ 8 · M · (l_S + d · l_I)`. -/
theorem veLoPIRSpeedup_le (mode : OperationalMode) (hmode : mode = .intV ∨ mode = .coV)
    (p : AuxiliaryParams) :
    veLoPIRSpeedup mode p ≤ 8 * (resourceProfile p : ℝ) := by
  unfold veLoPIRSpeedup
  have hspan : (1 : ℝ) ≤ (veLoPIRParallelSpan mode p : ℝ) := by
    exact_mod_cast veLoPIRParallelSpan_pos mode p
  have hdiv : (veLoPIRSequentialWork mode p : ℝ) / (veLoPIRParallelSpan mode p : ℝ) ≤
      (veLoPIRSequentialWork mode p : ℝ) :=
    div_le_self (Nat.cast_nonneg _) hspan
  have hwork : (veLoPIRSequentialWork mode p : ℝ) ≤ 8 * (resourceProfile p : ℝ) := by
    exact_mod_cast veLoPIRSequentialWork_le mode hmode p
  exact le_trans hdiv hwork

/-- **Section 7 — Theoretical Speed-up Bound (`main.tex:472-474`)**:
The ideal zero-overhead speed-up `veLoPIRSpeedup mode` is `O(M · (l_S + d · l_I))` uniformly over
all parameter tuples (`Filter.⊤`). -/
theorem thm_theoretical_speedup_isBigO (mode : OperationalMode)
    (hmode : mode = .intV ∨ mode = .coV) :
    Asymptotics.IsBigO (⊤ : Filter AuxiliaryParams)
      (veLoPIRSpeedup mode) (fun p ↦ (resourceProfile p : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (8 : ℝ) ?_
  rw [Filter.eventually_top]
  intro p
  have hnn : 0 ≤ veLoPIRSpeedup mode p := by
    unfold veLoPIRSpeedup
    positivity
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact veLoPIRSpeedup_le mode hmode p

end Papers.arxiv_2506_12761
