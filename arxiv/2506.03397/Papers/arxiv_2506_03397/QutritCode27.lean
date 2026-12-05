module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid Nourozi, "Reinforcement Learning
   Enhanced Greedy Decoding for Quantum Stabilizer Codes over $\mathbb{F}_q$", arXiv:2506.03397
   (v1), https://arxiv.org/abs/2506.03397. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03397.QuantumStabilizer
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Quantum Coset Logical Failure Rate and Concrete $[[27, 13, 4]]_3$ Qutrit Stabilizer Code

This module formalizes the quantum stabilizer coset logical recovery and logical failure rate model
directly on `SymplecticStabilizerCode` together with an explicit, genuine ternary
($\mathbb{F}_3 = \mathrm{ZMod}\,3$) $[[27, 13, 4]]_3$ symplectic stabilizer code and its two-stage
RL-on-Greedy error-recovery witnesses from Section 5.4 and Figure 1 of Vahid Nourozi,
*"Reinforcement Learning Enhanced Greedy Decoding for Quantum Stabilizer Codes over
$\mathbb{F}_q$"* (`arXiv:2506.03397v1`).

## Main declarations

* `Papers.«arxiv-2506.03397».SymplecticStabilizerCode.greedyLogicallyRecovers`,
  `Papers.«arxiv-2506.03397».SymplecticStabilizerCode.rlOnGreedyLogicallyRecovers`,
  `Papers.«arxiv-2506.03397».SymplecticStabilizerCode.not_rlOnGreedyLogicallyRecovers_iff`:
  stabilizer-coset logical error recovery predicates ($(\mathbf{e} + \mathbf{c}, \mathbf{0}) \in S$)
  and exact characterization of logical decoding failure as either an unresolved syndrome
  ($\mathbf{s}_{\mathrm{final}} \neq \mathbf{0}$) or an undetected nontrivial logical operator
  ($(\mathbf{e} + \mathbf{c}, \mathbf{0}) \in N(S) \setminus S$).
* `Papers.«arxiv-2506.03397».SymplecticStabilizerCode.greedyLogicalFailureRate`,
  `Papers.«arxiv-2506.03397».SymplecticStabilizerCode.rlOnGreedyLogicalFailureRate`,
  `Papers.«arxiv-2506.03397».SymplecticStabilizerCode.rlOnGreedyLogicalFailureRate_le`,
  `Papers.«arxiv-2506.03397».SymplecticStabilizerCode.rlOnGreedyLogicalFailureRate_lt`:
  quantum logical (block) failure rate and universal dominance of RL-on-Greedy over Greedy alone.
* `Papers.«arxiv-2506.03397».qutrit27_13_4_single_error_unique_syndrome`,
  `Papers.«arxiv-2506.03397».qutrit27_13_4_single_error_exact_recovery`,
  `Papers.«arxiv-2506.03397».qutrit27_13_4_two_error_exact_recovery`,
  `Papers.«arxiv-2506.03397».isLocallyTrappedSyndrome_of_weight_two_one`:
  single-qudit and correctable two-qudit error recovery and trapped-syndrome criteria at $d \ge 4$.
* `Papers.«arxiv-2506.03397».qutrit27GenMatrix`,
  `Papers.«arxiv-2506.03397».qutrit27SelfOrthogonalCode`,
  `Papers.«arxiv-2506.03397».qutrit27SymplecticCode`,
  `Papers.«arxiv-2506.03397».qutrit27CheckMatrix`:
  explicit $[27, 7]_3$ Euclidean self-orthogonal code with exact dual minimum distance $4$, its
  associated $[[27, 13, 4]]_3$ `SymplecticStabilizerCode (ZMod 3) (Fin 27)` with exact
  `quantumMinDist = 4`, and its $14 \times 27$ $X$-sector stabilizer parity-check matrix.
* `Papers.«arxiv-2506.03397».qutrit27LogicalMimicry`,
  `Papers.«arxiv-2506.03397».qutrit27TrapError`,
  `Papers.«arxiv-2506.03397».qutrit27Policy`,
  `Papers.«arxiv-2506.03397».qutrit27_rlOnGreedyLogicalFailureRate_lt`:
  explicit weight-2 error pair mimicking a weight-4 nontrivial logical operator, explicit weight-2
  error locally trapping `greedyDecode` at syndrome weight `1` and recovered in `2` RL steps, and
  strict quantum logical failure rate reduction across all $p \in (0, 1)$.

## Source correspondence

* Section 5.4 & Figure 1 `\label{fig:rl_vs_greedy}` (lines 365–373, `rlg.png`) and Section 6
  (lines 376–378): $[[27, 13, 4]]_3$ qutrit stabilizer code parameters, single-error and
  two-error behavior ($d = 4$, logical mimicry by pairs of errors, 2-step RL resolution of
  greedy-trapped weight-2 syndromes), and logical failure rate comparison vs. physical error rate
  $p$.

-/

@[expose] public section

namespace Papers.arxiv_2506_03397

open Finset Matrix

/-! ### Part 1: Symplectic Stabilizer Coset Logical Recovery and Logical Failure Rate -/

section QuantumLogicalFailureRate

variable {K ι σ : Type*} [Field K] [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
  [DecidableEq K]

/-- **Quantum logical error recovery for `greedyDecode`**: on a `SymplecticStabilizerCode K ι`,
physical $X$-error `e` is logically corrected by `greedyDecode` when the residual error
`e + actionsToCorrection (greedyDecode H greedyChoice (syndrome H e)).actions` belongs to
`Q.xStabilizer` (i.e., `(e + c, 0) ∈ Q.stabilizer`, acting trivially on the encoded logical
subspace). -/
def SymplecticStabilizerCode.greedyLogicallyRecovers
    (Q : SymplecticStabilizerCode K ι) (H : Matrix σ ι K)
    (greedyChoice : (σ → K) → Option (SingleQuditAction ι K)) (e : ι → K) : Prop :=
  e + actionsToCorrection (greedyDecode H greedyChoice (syndrome H e)).actions ∈ Q.xStabilizer

/-- **Quantum logical error recovery for `rlOnGreedyDecode`**: physical $X$-error `e` is logically
corrected by `rlOnGreedyDecode` when the residual error
`e + actionsToCorrection (rlOnGreedyDecode H greedyChoice policy maxSteps (syndrome H e)).actions`
belongs to `Q.xStabilizer` (i.e., `(e + c, 0) ∈ Q.stabilizer`). -/
def SymplecticStabilizerCode.rlOnGreedyLogicallyRecovers
    (Q : SymplecticStabilizerCode K ι) (H : Matrix σ ι K)
    (greedyChoice : (σ → K) → Option (SingleQuditAction ι K))
    (policy : (σ → K) → SingleQuditAction ι K) (maxSteps : ℕ) (e : ι → K) : Prop :=
  e + actionsToCorrection
    (rlOnGreedyDecode H greedyChoice policy maxSteps (syndrome H e)).actions ∈ Q.xStabilizer

/-- Exact block cancellation (`e + c = 0`) implies quantum logical recovery (`(e + c, 0) ∈ S`). -/
theorem SymplecticStabilizerCode.greedyRecoversError_imp_greedyLogicallyRecovers
    (Q : SymplecticStabilizerCode K ι) (H : Matrix σ ι K)
    (greedyChoice : (σ → K) → Option (SingleQuditAction ι K)) {e : ι → K}
    (h : greedyRecoversError H greedyChoice e) :
    Q.greedyLogicallyRecovers H greedyChoice e := by
  rw [SymplecticStabilizerCode.greedyLogicallyRecovers, h]
  exact Q.xStabilizer.zero_mem

/-- Exact block cancellation (`e + c = 0`) by `rlOnGreedyDecode` implies quantum logical
recovery (`(e + c, 0) ∈ S`). -/
theorem SymplecticStabilizerCode.rlOnGreedyRecoversError_imp_rlOnGreedyLogicallyRecovers
    (Q : SymplecticStabilizerCode K ι) (H : Matrix σ ι K)
    (greedyChoice : (σ → K) → Option (SingleQuditAction ι K))
    (policy : (σ → K) → SingleQuditAction ι K) (maxSteps : ℕ) {e : ι → K}
    (h : rlOnGreedyRecoversError H greedyChoice policy maxSteps e) :
    Q.rlOnGreedyLogicallyRecovers H greedyChoice policy maxSteps e := by
  rw [SymplecticStabilizerCode.rlOnGreedyLogicallyRecovers, h]
  exact Q.xStabilizer.zero_mem

/-- Classical decidability of `SymplecticStabilizerCode.greedyLogicallyRecovers`. -/
noncomputable local instance instDecidableGreedyLogicallyRecovers
    (Q : SymplecticStabilizerCode K ι) (H : Matrix σ ι K)
    (greedyChoice : (σ → K) → Option (SingleQuditAction ι K)) (e : ι → K) :
    Decidable (Q.greedyLogicallyRecovers H greedyChoice e) :=
  Classical.propDecidable _

/-- Classical decidability of `SymplecticStabilizerCode.rlOnGreedyLogicallyRecovers`. -/
noncomputable local instance instDecidableRlOnGreedyLogicallyRecovers
    (Q : SymplecticStabilizerCode K ι) (H : Matrix σ ι K)
    (greedyChoice : (σ → K) → Option (SingleQuditAction ι K))
    (policy : (σ → K) → SingleQuditAction ι K) (maxSteps : ℕ) (e : ι → K) :
    Decidable (Q.rlOnGreedyLogicallyRecovers H greedyChoice policy maxSteps e) :=
  Classical.propDecidable _

/-- Under an $X$-sector stabilizer parity-check matrix $H$ for `Q`, logical recovery by
`greedyDecode` implies that the greedy residual syndrome vanishes (`residualSyndrome = 0`). -/
theorem SymplecticStabilizerCode.greedyLogicallyRecovers_imp_greedyClearsSyndrome
    (Q : SymplecticStabilizerCode K ι) {H : Matrix σ ι K}
    (hH : Q.IsXStabilizerParityCheckMatrix H)
    (greedyChoice : (σ → K) → Option (SingleQuditAction ι K)) {e : ι → K}
    (h : Q.greedyLogicallyRecovers H greedyChoice e) :
    greedyClearsSyndrome H greedyChoice (syndrome H e) := by
  rw [greedyClearsSyndrome_iff, greedyDecode_syndrome]
  exact Q.syndrome_eq_zero_of_mem_xStabilizer hH h

/-- **Logical monotonicity of RL-on-Greedy over Greedy**: under an $X$-sector stabilizer
parity-check matrix $H$ for `Q`, every error `e` logically corrected by `greedyDecode` is also
logically corrected by `rlOnGreedyDecode` (with `0` RL steps) for any RL policy and step budget. -/
theorem SymplecticStabilizerCode.greedyLogicallyRecovers_imp_rlOnGreedyLogicallyRecovers
    (Q : SymplecticStabilizerCode K ι) {H : Matrix σ ι K}
    (hH : Q.IsXStabilizerParityCheckMatrix H)
    (greedyChoice : (σ → K) → Option (SingleQuditAction ι K))
    (policy : (σ → K) → SingleQuditAction ι K) (maxSteps : ℕ) {e : ι → K}
    (h : Q.greedyLogicallyRecovers H greedyChoice e) :
    Q.rlOnGreedyLogicallyRecovers H greedyChoice policy maxSteps e := by
  have hclear := Q.greedyLogicallyRecovers_imp_greedyClearsSyndrome hH greedyChoice h
  have hact :=
    (rlOnGreedyDecode_of_greedy_residualSyndrome_eq_zero H greedyChoice policy maxSteps hclear).1
  rw [SymplecticStabilizerCode.rlOnGreedyLogicallyRecovers, hact]
  exact h

/-- **Decomposition of quantum logical decoding failure**: under an $X$-sector stabilizer
parity-check matrix $H$ for `Q`, `rlOnGreedyDecode` fails logically on `e` if and only if either
the final syndrome is nonzero (`finalSyndrome ≠ 0`) or the residual phase-space error `(e + c, 0)`
is an undetected nontrivial logical operator in `Q.normalizer \ Q.stabilizer`. -/
theorem SymplecticStabilizerCode.not_rlOnGreedyLogicallyRecovers_iff
    (Q : SymplecticStabilizerCode K ι) {H : Matrix σ ι K}
    (hH : Q.IsXStabilizerParityCheckMatrix H)
    (greedyChoice : (σ → K) → Option (SingleQuditAction ι K))
    (policy : (σ → K) → SingleQuditAction ι K) (maxSteps : ℕ) (e : ι → K) :
    ¬Q.rlOnGreedyLogicallyRecovers H greedyChoice policy maxSteps e ↔
      (rlOnGreedyDecode H greedyChoice policy maxSteps (syndrome H e)).finalSyndrome ≠ 0 ∨
        (e + actionsToCorrection
            (rlOnGreedyDecode H greedyChoice policy maxSteps (syndrome H e)).actions,
          (0 : ι → K)) ∈
          (Q.normalizer : Set ((ι → K) × (ι → K))) \
            (Q.stabilizer : Set ((ι → K) × (ι → K))) := by
  set out := rlOnGreedyDecode H greedyChoice policy maxSteps (syndrome H e)
  set r := e + actionsToCorrection out.actions
  have hsynd : out.finalSyndrome = syndrome H r :=
    rlOnGreedyDecode_syndrome H greedyChoice policy maxSteps e
  refine ⟨fun hnot ↦ ?_, fun hor hrec ↦ ?_⟩
  · by_cases hf : out.finalSyndrome = 0
    · right
      rw [hsynd, syndrome_eq_zero_iff_mem_ker, (Q.isXStabilizerParityCheckMatrix_iff H).mp hH] at hf
      exact ⟨(Q.mem_xNormalizer_iff r).mp hf, fun hmem ↦ hnot ((Q.mem_xStabilizer_iff r).mpr hmem)⟩
    · exact Or.inl hf
  · rcases hor with hf | ⟨_, hnotS⟩
    · exact hf (hsynd.trans (Q.syndrome_eq_zero_of_mem_xStabilizer hH hrec))
    · exact hnotS ((Q.mem_xStabilizer_iff r).mp hrec)

section FiniteFieldQuantumRates
variable [Fintype K]

/-- **Quantum logical failure rate (block error probability) of `greedyDecode`** on symplectic
stabilizer code `Q` under error distribution `w : (ι → K) → ℝ`, counting both unresolved syndromes
and undetected nontrivial logical coset errors (`(e + c_G, 0) ∉ Q.stabilizer`). -/
@[irreducible] noncomputable def SymplecticStabilizerCode.greedyLogicalFailureRate
    (Q : SymplecticStabilizerCode K ι) (H : Matrix σ ι K)
    (greedyChoice : (σ → K) → Option (SingleQuditAction ι K)) (w : (ι → K) → ℝ) : ℝ :=
  ∑ e : ι → K, if Q.greedyLogicallyRecovers H greedyChoice e then 0 else w e

/-- Defining equation for `SymplecticStabilizerCode.greedyLogicalFailureRate`. -/
theorem SymplecticStabilizerCode.greedyLogicalFailureRate_def
    (Q : SymplecticStabilizerCode K ι) (H : Matrix σ ι K)
    (greedyChoice : (σ → K) → Option (SingleQuditAction ι K)) (w : (ι → K) → ℝ) :
    Q.greedyLogicalFailureRate H greedyChoice w =
      ∑ e : ι → K, if Q.greedyLogicallyRecovers H greedyChoice e then 0 else w e := by
  unfold SymplecticStabilizerCode.greedyLogicalFailureRate; rfl

/-- **Quantum logical failure rate (block error probability) of `rlOnGreedyDecode`** on symplectic
stabilizer code `Q` under error distribution `w : (ι → K) → ℝ`, counting both unresolved syndromes
and undetected nontrivial logical coset errors (`(e + c_RL, 0) ∉ Q.stabilizer`). -/
@[irreducible] noncomputable def SymplecticStabilizerCode.rlOnGreedyLogicalFailureRate
    (Q : SymplecticStabilizerCode K ι) (H : Matrix σ ι K)
    (greedyChoice : (σ → K) → Option (SingleQuditAction ι K))
    (policy : (σ → K) → SingleQuditAction ι K) (maxSteps : ℕ) (w : (ι → K) → ℝ) : ℝ :=
  ∑ e : ι → K, if Q.rlOnGreedyLogicallyRecovers H greedyChoice policy maxSteps e then 0 else w e

/-- Defining equation for `SymplecticStabilizerCode.rlOnGreedyLogicalFailureRate`. -/
theorem SymplecticStabilizerCode.rlOnGreedyLogicalFailureRate_def
    (Q : SymplecticStabilizerCode K ι) (H : Matrix σ ι K)
    (greedyChoice : (σ → K) → Option (SingleQuditAction ι K))
    (policy : (σ → K) → SingleQuditAction ι K) (maxSteps : ℕ) (w : (ι → K) → ℝ) :
    Q.rlOnGreedyLogicalFailureRate H greedyChoice policy maxSteps w =
      ∑ e : ι → K,
        if Q.rlOnGreedyLogicallyRecovers H greedyChoice policy maxSteps e then 0 else w e := by
  unfold SymplecticStabilizerCode.rlOnGreedyLogicalFailureRate; rfl

/-- **Universal logical-failure-rate dominance**: for any $X$-sector stabilizer parity-check matrix
$H$ of `Q` and any nonnegative error distribution `w`, the quantum logical failure rate of
`rlOnGreedyDecode` never exceeds that of `greedyDecode`. -/
theorem SymplecticStabilizerCode.rlOnGreedyLogicalFailureRate_le
    (Q : SymplecticStabilizerCode K ι) {H : Matrix σ ι K}
    (hH : Q.IsXStabilizerParityCheckMatrix H)
    (greedyChoice : (σ → K) → Option (SingleQuditAction ι K))
    (policy : (σ → K) → SingleQuditAction ι K) (maxSteps : ℕ)
    {w : (ι → K) → ℝ} (hw : ∀ e, 0 ≤ w e) :
    Q.rlOnGreedyLogicalFailureRate H greedyChoice policy maxSteps w ≤
      Q.greedyLogicalFailureRate H greedyChoice w := by
  rw [Q.rlOnGreedyLogicalFailureRate_def, Q.greedyLogicalFailureRate_def]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  by_cases hg : Q.greedyLogicallyRecovers H greedyChoice e
  · have hrl := Q.greedyLogicallyRecovers_imp_rlOnGreedyLogicallyRecovers
      hH greedyChoice policy maxSteps hg
    simp [hg, hrl]
  · split_ifs
    · exact hw e
    · exact le_rfl

/-- **Strict quantum logical-failure-rate improvement**: under an $X$-sector stabilizer parity-check
matrix $H$ for `Q` and nonnegative error distribution `w`, if at least one error `e₀` with
`0 < w e₀` fails logical recovery under `greedyDecode` and is logically corrected by
`rlOnGreedyDecode`, then `Q.rlOnGreedyLogicalFailureRate < Q.greedyLogicalFailureRate`. -/
theorem SymplecticStabilizerCode.rlOnGreedyLogicalFailureRate_lt
    (Q : SymplecticStabilizerCode K ι) {H : Matrix σ ι K}
    (hH : Q.IsXStabilizerParityCheckMatrix H)
    (greedyChoice : (σ → K) → Option (SingleQuditAction ι K))
    (policy : (σ → K) → SingleQuditAction ι K) (maxSteps : ℕ)
    {w : (ι → K) → ℝ} (hw : ∀ e, 0 ≤ w e) {e₀ : ι → K} (he₀_pos : 0 < w e₀)
    (he₀_greedy : ¬Q.greedyLogicallyRecovers H greedyChoice e₀)
    (he₀_rl : Q.rlOnGreedyLogicallyRecovers H greedyChoice policy maxSteps e₀) :
    Q.rlOnGreedyLogicalFailureRate H greedyChoice policy maxSteps w <
      Q.greedyLogicalFailureRate H greedyChoice w := by
  rw [Q.rlOnGreedyLogicalFailureRate_def, Q.greedyLogicalFailureRate_def]
  refine Finset.sum_lt_sum (fun e _ ↦ ?_) ⟨e₀, Finset.mem_univ e₀, ?_⟩
  · by_cases hg : Q.greedyLogicallyRecovers H greedyChoice e
    · have hrl := Q.greedyLogicallyRecovers_imp_rlOnGreedyLogicallyRecovers
        hH greedyChoice policy maxSteps hg
      simp [hg, hrl]
    · split_ifs
      · exact hw e
      · exact le_rfl
  · simp [he₀_greedy, he₀_rl, he₀_pos]

/-- Under the $q$-ary symmetric depolarizing channel with $p \in [0, 1]$,
`Q.rlOnGreedyLogicalFailureRate` is at most `Q.greedyLogicalFailureRate`. -/
theorem SymplecticStabilizerCode.rlOnGreedyLogicalFailureRate_depolarizing_le
    (Q : SymplecticStabilizerCode K ι) {H : Matrix σ ι K}
    (hH : Q.IsXStabilizerParityCheckMatrix H)
    (greedyChoice : (σ → K) → Option (SingleQuditAction ι K))
    (policy : (σ → K) → SingleQuditAction ι K) (maxSteps M : ℕ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Q.rlOnGreedyLogicalFailureRate H greedyChoice policy maxSteps (depolarizingErrorProb M p) ≤
      Q.greedyLogicalFailureRate H greedyChoice (depolarizingErrorProb M p) :=
  Q.rlOnGreedyLogicalFailureRate_le hH greedyChoice policy maxSteps
    (depolarizingErrorProb_nonneg M hp0 hp1)

/-- Under the $q$-ary symmetric depolarizing channel with $M > 0$ and $p \in (0, 1)$,
`Q.rlOnGreedyLogicalFailureRate` is strictly smaller than `Q.greedyLogicalFailureRate` whenever
`rlOnGreedyDecode` logically corrects at least one error `e₀` missed by `greedyDecode`. -/
theorem SymplecticStabilizerCode.rlOnGreedyLogicalFailureRate_depolarizing_lt
    (Q : SymplecticStabilizerCode K ι) {H : Matrix σ ι K}
    (hH : Q.IsXStabilizerParityCheckMatrix H)
    (greedyChoice : (σ → K) → Option (SingleQuditAction ι K))
    (policy : (σ → K) → SingleQuditAction ι K) (maxSteps : ℕ)
    {M : ℕ} (hM : 0 < M) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {e₀ : ι → K}
    (he₀_greedy : ¬Q.greedyLogicallyRecovers H greedyChoice e₀)
    (he₀_rl : Q.rlOnGreedyLogicallyRecovers H greedyChoice policy maxSteps e₀) :
    Q.rlOnGreedyLogicalFailureRate H greedyChoice policy maxSteps (depolarizingErrorProb M p) <
      Q.greedyLogicalFailureRate H greedyChoice (depolarizingErrorProb M p) :=
  Q.rlOnGreedyLogicalFailureRate_lt hH greedyChoice policy maxSteps
    (depolarizingErrorProb_nonneg M (le_of_lt hp0) (le_of_lt hp1))
    (depolarizingErrorProb_pos hM hp0 hp1 e₀) he₀_greedy he₀_rl

end FiniteFieldQuantumRates
end QuantumLogicalFailureRate

/-! ### Part 2: General $[[27, 13, 4]]_3$ Qutrit Error-Correction Properties ($d \ge 4$) -/

section DistanceFourQutritProperties

local instance instFactPrimeThreeQutrit27 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- **Unique single-qutrit error syndromes at distance $\ge 4$**: for any parity-check matrix
$H \in (\mathrm{ZMod}\,3)^{\sigma \times 27}$ with $4 \le d(\ker H)$, any two physical errors of
Hamming weight at most `1` with equal syndromes coincide (`e₁ = e₂`). -/
theorem qutrit27_13_4_single_error_unique_syndrome {σ : Type*}
    (H : Matrix σ (Fin 27) (ZMod 3))
    (hd : 4 ≤ Set.hammingMinDist (LinearMap.ker H.mulVecLin : Set (Fin 27 → ZMod 3)))
    {e₁ e₂ : Fin 27 → ZMod 3} (hw₁ : hammingNorm e₁ ≤ 1) (hw₂ : hammingNorm e₂ ≤ 1)
    (hsynd : syndrome H e₁ = syndrome H e₂) :
    e₁ = e₂ := by
  by_contra hne
  have hsub_ne : e₁ - e₂ ≠ 0 := sub_ne_zero.mpr hne
  have hmem : e₁ - e₂ ∈ (LinearMap.ker H.mulVecLin : Set (Fin 27 → ZMod 3)) := by
    change e₁ - e₂ ∈ LinearMap.ker H.mulVecLin
    rw [← syndrome_eq_zero_iff_mem_ker, syndrome_sub, hsynd, sub_self]
  have hdist := Set.hammingMinDist_le_hammingNorm (LinearMap.ker H.mulVecLin).zero_mem hmem hsub_ne
  have hwt : hammingNorm (e₁ - e₂) ≤ 2 := by
    rw [sub_eq_add_neg]
    have hadd := TauCeti.hammingNorm_add_le e₁ (-e₂)
    rw [TauCeti.hammingNorm_neg] at hadd
    omega
  omega

/-- **Exact single-qutrit error recovery at distance $\ge 4$**: when $4 \le d(\ker H)$, any
weight-$\le 1$ error `e` whose syndrome is cleared by `rlOnGreedyDecode` in at most `2` flips is
cancelled identically (`actionsToCorrection out.actions = -e`). -/
theorem qutrit27_13_4_single_error_exact_recovery {σ : Type*} [Fintype σ] [DecidableEq σ]
    (H : Matrix σ (Fin 27) (ZMod 3))
    (hd : 4 ≤ Set.hammingMinDist (LinearMap.ker H.mulVecLin : Set (Fin 27 → ZMod 3)))
    (greedyChoice : (σ → ZMod 3) → Option (SingleQuditAction (Fin 27) (ZMod 3)))
    (policy : (σ → ZMod 3) → SingleQuditAction (Fin 27) (ZMod 3)) (maxSteps : ℕ)
    {e : Fin 27 → ZMod 3} (hw : hammingNorm e ≤ 1)
    (hfinal : (rlOnGreedyDecode H greedyChoice policy maxSteps (syndrome H e)).finalSyndrome = 0)
    (hlen : (rlOnGreedyDecode H greedyChoice policy maxSteps (syndrome H e)).actions.length ≤ 2) :
    actionsToCorrection
      (rlOnGreedyDecode H greedyChoice policy maxSteps (syndrome H e)).actions = -e :=
  rlOnGreedyDecode_eq_neg_of_hammingNorm_add_length_lt H greedyChoice policy maxSteps e hfinal
    (by omega)

/-- **Exact two-qutrit error recovery at distance $\ge 4$**: when $4 \le d(\ker H)$, any two-qutrit
error `e` (`hammingNorm e = 2`) cleared by `rlOnGreedyDecode` with residual weight at most `3` is
cancelled identically (`e + actionsToCorrection out.actions = 0`). -/
theorem qutrit27_13_4_two_error_exact_recovery {σ : Type*} [Fintype σ] [DecidableEq σ]
    (H : Matrix σ (Fin 27) (ZMod 3))
    (hd : 4 ≤ Set.hammingMinDist (LinearMap.ker H.mulVecLin : Set (Fin 27 → ZMod 3)))
    (greedyChoice : (σ → ZMod 3) → Option (SingleQuditAction (Fin 27) (ZMod 3)))
    (policy : (σ → ZMod 3) → SingleQuditAction (Fin 27) (ZMod 3)) (maxSteps : ℕ)
    {e : Fin 27 → ZMod 3}
    (hfinal : (rlOnGreedyDecode H greedyChoice policy maxSteps (syndrome H e)).finalSyndrome = 0)
    (hwt : hammingNorm (e + actionsToCorrection
        (rlOnGreedyDecode H greedyChoice policy maxSteps (syndrome H e)).actions) ≤ 3) :
    e + actionsToCorrection
        (rlOnGreedyDecode H greedyChoice policy maxSteps (syndrome H e)).actions = 0 ∧
      actionsToCorrection
        (rlOnGreedyDecode H greedyChoice policy maxSteps (syndrome H e)).actions = -e :=
  rlOnGreedyDecode_eq_neg_of_lt_hammingMinDist H greedyChoice policy maxSteps e hfinal (by omega)

/-- **Structural local-trapping theorem at distance $\ge 4$**: if $4 \le d(\ker H)$ and a weight-`2`
error `e` produces a syndrome of Hamming weight `1`, then `syndrome H e` is locally trapped for
`greedyDecode` (no single-qudit flip can reduce its syndrome weight to `0`). -/
theorem isLocallyTrappedSyndrome_of_weight_two_one {ι σ F : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [CommRing F] [DecidableEq F]
    (H : Matrix σ ι F)
    (hd : 4 ≤ Set.hammingMinDist (LinearMap.ker H.mulVecLin : Set (ι → F)))
    {e : ι → F} (he : hammingNorm e = 2) (hs : hammingNorm (syndrome H e) = 1) :
    IsLocallyTrappedSyndrome H (syndrome H e) := by
  refine ⟨fun h0 ↦ by rw [h0, hammingNorm_zero] at hs; omega, fun a ↦ ?_⟩
  rw [hs]
  by_contra hlt
  have hzero_norm : hammingNorm (syndromeUpdate H (syndrome H e) a) = 0 := by omega
  have hupd0 : syndrome H (e + a.toErrorVec) = 0 := by
    rw [← syndromeUpdate_syndrome]
    exact hammingNorm_eq_zero.mp hzero_norm
  have hmem : e + a.toErrorVec ∈ (LinearMap.ker H.mulVecLin : Set (ι → F)) :=
    (syndrome_eq_zero_iff_mem_ker H _).mp hupd0
  have hwt_sum : hammingNorm (e + a.toErrorVec) ≤ 3 := by
    have h1 := TauCeti.hammingNorm_add_le e a.toErrorVec
    have h2 := a.hammingNorm_toErrorVec_le_one
    omega
  have hsum0 : e + a.toErrorVec = 0 := by
    by_contra hne
    have hle := Set.hammingMinDist_le_hammingNorm (LinearMap.ker H.mulVecLin).zero_mem hmem hne
    omega
  have he_eq : e = -a.toErrorVec := eq_neg_of_add_eq_zero_left hsum0
  have he_le : hammingNorm e ≤ 1 := by
    rw [he_eq, TauCeti.hammingNorm_neg]
    exact a.hammingNorm_toErrorVec_le_one
  omega

end DistanceFourQutritProperties

/-! ### Part 3: Explicit $[27, 7]_3$ Self-Orthogonal Code and $[[27, 13, 4]]_3$ Stabilizer Code -/

section ExplicitQutrit27Code

local instance instFactPrimeThreeExplicit : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Coordinate representation $\mathbb{F}_3^3$ of $\mathbb{F}_{27} \cong
\mathbb{F}_3[z] / (z^3 - z - 2)$. -/
abbrev GF27 : Type := ZMod 3 × ZMod 3 × ZMod 3

/-- Multiplicative identity `(1, 0, 0)` of `GF27`. -/
def gf27One : GF27 := (1, 0, 0)

/-- Multiplication in $\mathbb{F}_3[z]/(z^3 - z - 2)$ ($z^3 = z + 2$, $z^4 = z^2 + 2z$). -/
def gf27Mul (a b : GF27) : GF27 :=
  (a.1 * b.1 + 2 * a.2.1 * b.2.2 + 2 * a.2.2 * b.2.1,
   a.1 * b.2.1 + a.2.1 * b.1 + a.2.1 * b.2.2 + a.2.2 * b.2.1 + 2 * a.2.2 * b.2.2,
   a.1 * b.2.2 + a.2.1 * b.2.1 + a.2.2 * b.1 + a.2.2 * b.2.2)

/-- Squaring map $a \mapsto a^2$ in `GF27`. -/
def gf27Sq (a : GF27) : GF27 := gf27Mul a a

/-- Eighth-power map $a \mapsto a^8 = ((a^2)^2)^2$ in `GF27` via three squarings. -/
def gf27Pow8 (a : GF27) : GF27 := gf27Sq (gf27Sq (gf27Sq a))

/-- Multiplicative inverse map $a \mapsto a^{25} = a \cdot a^8 \cdot a^{16}$ in `GF27`. -/
def gf27Inv (a : GF27) : GF27 := gf27Mul a (gf27Mul (gf27Pow8 a) (gf27Sq (gf27Pow8 a)))

private lemma gf27Mul_comm (a b : GF27) : gf27Mul a b = gf27Mul b a := by
  rcases a with ⟨a₀, a₁, a₂⟩; rcases b with ⟨b₀, b₁, b₂⟩
  ext <;> dsimp [gf27Mul] <;> ring

private lemma gf27Mul_assoc (a b c : GF27) :
    gf27Mul (gf27Mul a b) c = gf27Mul a (gf27Mul b c) := by
  rcases a with ⟨a₀, a₁, a₂⟩; rcases b with ⟨b₀, b₁, b₂⟩; rcases c with ⟨c₀, c₁, c₂⟩
  ext <;> dsimp [gf27Mul] <;> ring

private lemma gf27Mul_one_left (a : GF27) : gf27Mul gf27One a = a := by
  rcases a with ⟨a₀, a₁, a₂⟩
  ext <;> dsimp [gf27Mul, gf27One] <;> ring

private lemma gf27Mul_zero_left (a : GF27) : gf27Mul 0 a = 0 := by
  rcases a with ⟨a₀, a₁, a₂⟩
  ext <;> dsimp [gf27Mul] <;> ring

private lemma gf27Mul_add_left (a b c : GF27) :
    gf27Mul (a + b) c = gf27Mul a c + gf27Mul b c := by
  rcases a with ⟨a₀, a₁, a₂⟩; rcases b with ⟨b₀, b₁, b₂⟩; rcases c with ⟨c₀, c₁, c₂⟩
  ext <;> dsimp [gf27Mul] <;> ring

private lemma gf27Mul_neg_left (a b : GF27) : gf27Mul (-a) b = -gf27Mul a b := by
  rcases a with ⟨a₀, a₁, a₂⟩; rcases b with ⟨b₀, b₁, b₂⟩
  ext <;> dsimp [gf27Mul] <;> ring

private lemma gf27Sq_mul (a b : GF27) : gf27Sq (gf27Mul a b) = gf27Mul (gf27Sq a) (gf27Sq b) := by
  dsimp [gf27Sq]
  rw [gf27Mul_assoc, gf27Mul_assoc]
  congr 1
  rw [← gf27Mul_assoc, gf27Mul_comm b a, gf27Mul_assoc]

private lemma gf27Pow8_mul (a b : GF27) :
    gf27Pow8 (gf27Mul a b) = gf27Mul (gf27Pow8 a) (gf27Pow8 b) := by
  dsimp [gf27Pow8]
  rw [gf27Sq_mul, gf27Sq_mul, gf27Sq_mul]

private lemma gf27Pow8_one : gf27Pow8 gf27One = gf27One := by decide

private lemma gf27Mul_inv_eq_one : ∀ y : GF27, y ≠ 0 → gf27Mul y (gf27Inv y) = gf27One := by
  decide

private lemma gf27Pow8_eq_zero_imp : ∀ a : GF27, gf27Pow8 a = 0 → a = 0 := by
  decide

private lemma gf27Pow8_neg_eq : ∀ a : GF27, gf27Pow8 (-a) = gf27Pow8 a := by
  decide

private lemma gf27_pow8_trinomial_unique_root :
    ∀ t : GF27, gf27Pow8 t + gf27One + gf27Pow8 (-t - gf27One) = 0 → t = gf27One := by
  decide

private lemma gf27_no_three_distinct_sum_pow8_zero {x₁ x₂ x₃ : GF27}
    (h12 : x₁ ≠ x₂) (hsum : x₁ + x₂ + x₃ = 0)
    (hpow : gf27Pow8 x₁ + gf27Pow8 x₂ + gf27Pow8 x₃ = 0) : False := by
  have hx3 : x₃ = -x₁ - x₂ := by
    calc x₃ = (x₁ + x₂ + x₃) - x₁ - x₂ := by abel
      _ = 0 - x₁ - x₂ := by rw [hsum]
      _ = -x₁ - x₂ := by abel
  by_cases hx2 : x₂ = 0
  · subst hx2
    have hx3' : x₃ = -x₁ := by rw [hx3, sub_zero]
    have h0pow : gf27Pow8 0 = 0 := by decide
    rw [hx3', h0pow, add_zero, gf27Pow8_neg_eq] at hpow
    have hx1_pow0 : gf27Pow8 x₁ = 0 := by
      rcases h : gf27Pow8 x₁ with ⟨c₀, c₁, c₂⟩
      rw [h] at hpow
      have h0 : c₀ + c₀ = 0 := congrArg Prod.fst hpow
      have h1 : c₁ + c₁ = 0 := congrArg (Prod.fst ∘ Prod.snd) hpow
      have h2 : c₂ + c₂ = 0 := congrArg (Prod.snd ∘ Prod.snd) hpow
      have z2 : ∀ c : ZMod 3, c + c = 0 → c = 0 := by decide
      exact Prod.ext (z2 c₀ h0) (Prod.ext (z2 c₁ h1) (z2 c₂ h2))
    exact h12 (gf27Pow8_eq_zero_imp x₁ hx1_pow0)
  · set inv₂ := gf27Inv x₂
    have hinv : gf27Mul x₂ inv₂ = gf27One := gf27Mul_inv_eq_one x₂ hx2
    set t := gf27Mul x₁ inv₂
    have htx2 : gf27Mul t x₂ = x₁ := by
      dsimp [t]
      rw [gf27Mul_assoc, gf27Mul_comm inv₂ x₂, hinv, gf27Mul_comm, gf27Mul_one_left]
    have ht_ne : t ≠ gf27One := fun ht1 ↦ h12 (by rw [← htx2, ht1, gf27Mul_one_left])
    have hx3_mul : gf27Mul (-t - gf27One) x₂ = x₃ := by
      rw [sub_eq_add_neg, gf27Mul_add_left, gf27Mul_neg_left, gf27Mul_neg_left, htx2,
        gf27Mul_one_left, ← sub_eq_add_neg, hx3]
    have hfactor : gf27Mul (gf27Pow8 t + gf27One + gf27Pow8 (-t - gf27One))
        (gf27Pow8 x₂) = 0 := by
      rw [gf27Mul_add_left, gf27Mul_add_left, ← gf27Pow8_mul, htx2, gf27Mul_one_left,
        ← gf27Pow8_mul, hx3_mul, hpow]
    have hroot : gf27Pow8 t + gf27One + gf27Pow8 (-t - gf27One) = 0 := by
      have hmul := congrArg (fun u ↦ gf27Mul u (gf27Pow8 inv₂)) hfactor
      rw [gf27Mul_zero_left, gf27Mul_assoc, ← gf27Pow8_mul, hinv, gf27Pow8_one,
        gf27Mul_comm _ gf27One, gf27Mul_one_left] at hmul
      exact hmul
    exact ht_ne (gf27_pow8_trinomial_unique_root t hroot)

/-- Bijection between `Fin 27` and $\mathbb{F}_3^3$ via base-$3$ digits. -/
def fin27ToGF27 (j : Fin 27) : GF27 :=
  ((j.1 % 3 : ℕ), ((j.1 / 3) % 3 : ℕ), (j.1 / 9 : ℕ))

private def gf27ToFin27 (x : GF27) : Fin 27 :=
  ⟨x.1.val + 3 * x.2.1.val + 9 * x.2.2.val, by
    have h0 := x.1.val_lt; have h1 := x.2.1.val_lt; have h2 := x.2.2.val_lt; omega⟩

private lemma gf27ToFin27_fin27ToGF27 : ∀ j : Fin 27, gf27ToFin27 (fin27ToGF27 j) = j := by
  decide

private lemma fin27ToGF27_injective : Function.Injective fin27ToGF27 :=
  Function.LeftInverse.injective gf27ToFin27_fin27ToGF27

/-- Explicit $7 \times 27$ generator matrix over $\mathrm{ZMod}\,3$ evaluating $1$, the three
$\mathbb{F}_3$-coordinates of $x \in \mathbb{F}_{27}$, and the three $\mathbb{F}_3$-coordinates of
$x^8 \in \mathbb{F}_{27}$ across all $27$ elements of $\mathbb{F}_{27}$. -/
def qutrit27GenMatrix : Matrix (Fin 7) (Fin 27) (ZMod 3) :=
  Matrix.of fun i j ↦
    let x := fin27ToGF27 j
    let x8 := gf27Pow8 x
    match i with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => x.1
    | ⟨2, _⟩ => x.2.1
    | ⟨3, _⟩ => x.2.2
    | ⟨4, _⟩ => x8.1
    | ⟨5, _⟩ => x8.2.1
    | ⟨6, _⟩ => x8.2.2

/-- Explicit $27 \times 7$ right inverse of `qutrit27GenMatrix` supported on pivot columns
`{0, 1, 2, 3, 4, 6, 9}`. -/
def qutrit27RightInv : Matrix (Fin 27) (Fin 7) (ZMod 3) :=
  Matrix.of fun j ↦
    if j.1 = 0 then ![1, 0, 0, 2, 2, 2, 2]
    else if j.1 = 1 then ![0, 2, 0, 1, 2, 0, 1]
    else if j.1 = 2 then ![0, 1, 0, 2, 2, 1, 1]
    else if j.1 = 3 then ![0, 0, 2, 2, 0, 2, 1]
    else if j.1 = 4 then ![0, 0, 0, 1, 0, 1, 0]
    else if j.1 = 6 then ![0, 0, 1, 0, 0, 0, 1]
    else if j.1 = 9 then ![0, 0, 0, 1, 0, 0, 0]
    else 0

/-- Euclidean self-orthogonality of the rows of `qutrit27GenMatrix`: $G G^T = 0$ in
$M_7(\mathrm{ZMod}\,3)$. -/
theorem qutrit27GenMatrix_mul_transpose :
    qutrit27GenMatrix * qutrit27GenMatrix.transpose = 0 := by
  decide

/-- Right-inverse identity $G R = I_7$ in $M_7(\mathrm{ZMod}\,3)$, certifying full row rank `7`. -/
theorem qutrit27GenMatrix_mul_rightInv :
    qutrit27GenMatrix * qutrit27RightInv = 1 := by
  decide

/-- The $[27, 7]_3$ linear code $C \subseteq (\mathrm{ZMod}\,3)^{27}$ spanned by the rows of
`qutrit27GenMatrix`. -/
def qutrit27SelfOrthogonalCode : Submodule (ZMod 3) (Fin 27 → ZMod 3) :=
  LinearMap.range qutrit27GenMatrix.vecMulLinear

/-- The Euclidean dual $C^\perp$ of `qutrit27SelfOrthogonalCode` coincides with
$\ker(\mathrm{qutrit27GenMatrix})$. -/
theorem ker_qutrit27GenMatrix_eq_euclideanDual :
    LinearMap.ker qutrit27GenMatrix.mulVecLin =
      Submodule.euclideanDual qutrit27SelfOrthogonalCode := by
  have hmap : qutrit27GenMatrix.map (RingEquiv.refl (ZMod 3)).symm = qutrit27GenMatrix := by
    ext i j; rfl
  have h := (RingEquiv.range_vecMulLinear_eq_iff_ker_map_eq_galoisDual
    (RingEquiv.refl (ZMod 3)) qutrit27GenMatrix qutrit27SelfOrthogonalCode).mp rfl
  rwa [hmap, galoisDual_refl] at h

/-- `qutrit27SelfOrthogonalCode` is Euclidean self-orthogonal ($C \le C^\perp$). -/
theorem qutrit27SelfOrthogonalCode_le_euclideanDual :
    qutrit27SelfOrthogonalCode ≤ Submodule.euclideanDual qutrit27SelfOrthogonalCode := by
  rw [← ker_qutrit27GenMatrix_eq_euclideanDual]
  rintro _ ⟨u, rfl⟩
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.vecMulLinear_apply,
    ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, qutrit27GenMatrix_mul_transpose,
    Matrix.zero_mulVec]

/-- `qutrit27SelfOrthogonalCode` has exact dimension `7` over $\mathrm{ZMod}\,3$. -/
theorem finrank_qutrit27SelfOrthogonalCode :
    Module.finrank (ZMod 3) qutrit27SelfOrthogonalCode = 7 := by
  have hinj : Function.Injective qutrit27GenMatrix.vecMulLinear := by
    intro u₁ u₂ hu
    have hR := congrArg (fun w ↦ w ᵥ* qutrit27RightInv) hu
    simpa only [Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul,
      qutrit27GenMatrix_mul_rightInv, Matrix.vecMul_one] using hR
  rw [qutrit27SelfOrthogonalCode, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

private lemma ker_qutrit27GenMatrix_equations {v : Fin 27 → ZMod 3}
    (hv : v ∈ LinearMap.ker qutrit27GenMatrix.mulVecLin) :
    let S := Finset.univ.filter (fun j : Fin 27 ↦ v j ≠ 0)
    (∑ j ∈ S, v j) = 0 ∧
      (∑ j ∈ S, v j • fin27ToGF27 j) = 0 ∧
      (∑ j ∈ S, v j • gf27Pow8 (fin27ToGF27 j)) = 0 := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
  intro S
  have hrow : ∀ i : Fin 7, ∑ j : Fin 27, qutrit27GenMatrix i j * v j = 0 := fun i ↦ congrFun hv i
  have hrestrict : ∀ {M : Type} [AddCommMonoid M] [Module (ZMod 3) M] (f : Fin 27 → M),
      (∑ j ∈ S, v j • f j) = ∑ j : Fin 27, v j • f j := fun f ↦
    Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
      rw [hj, zero_smul]
  refine ⟨?_, ?_, ?_⟩
  · have h0 := hrow ⟨0, by decide⟩
    have hsub : (∑ j ∈ S, v j) = ∑ j : Fin 27, v j :=
      Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj; exact hj
    rw [hsub, ← h0]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [qutrit27GenMatrix]
  · rw [hrestrict]
    have h1 := hrow ⟨1, by decide⟩; have h2 := hrow ⟨2, by decide⟩; have h3 := hrow ⟨3, by decide⟩
    ext
    · simpa [Prod.fst_sum, qutrit27GenMatrix, mul_comm] using h1
    · simpa [Prod.fst_sum, Prod.snd_sum, qutrit27GenMatrix, mul_comm] using h2
    · simpa [Prod.snd_sum, qutrit27GenMatrix, mul_comm] using h3
  · rw [hrestrict]
    have h4 := hrow ⟨4, by decide⟩; have h5 := hrow ⟨5, by decide⟩; have h6 := hrow ⟨6, by decide⟩
    ext
    · simpa [Prod.fst_sum, qutrit27GenMatrix, mul_comm] using h4
    · simpa [Prod.fst_sum, Prod.snd_sum, qutrit27GenMatrix, mul_comm] using h5
    · simpa [Prod.snd_sum, qutrit27GenMatrix, mul_comm] using h6

private lemma zmod3_eq_of_sum_zero :
    ∀ a b c : ZMod 3, a ≠ 0 → b ≠ 0 → c ≠ 0 → a + b + c = 0 → b = a ∧ c = a := by
  decide

/-- Every nonzero codeword in $\ker(\mathrm{qutrit27GenMatrix})$ has Hamming weight at least `4`. -/
theorem four_le_hammingNorm_of_mem_ker_qutrit27GenMatrix {v : Fin 27 → ZMod 3}
    (hv : v ∈ LinearMap.ker qutrit27GenMatrix.mulVecLin) (hv0 : v ≠ 0) :
    4 ≤ hammingNorm v := by
  by_contra hlt
  set S : Finset (Fin 27) := Finset.univ.filter (fun j : Fin 27 ↦ v j ≠ 0)
  have hScard_eq : S.card = hammingNorm v := rfl
  have hSle : S.card ≤ 3 := by omega
  have hSpos : 1 ≤ S.card := by
    have hne : hammingNorm v ≠ 0 := mt hammingNorm_eq_zero.mp hv0
    omega
  obtain ⟨hsum0, hsum1, hsum8⟩ := ker_qutrit27GenMatrix_equations hv
  change (∑ j ∈ S, v j) = 0 at hsum0
  change (∑ j ∈ S, v j • fin27ToGF27 j) = 0 at hsum1
  change (∑ j ∈ S, v j • gf27Pow8 (fin27ToGF27 j)) = 0 at hsum8
  have hcases : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases hcases with hc1 | hc2 | hc3
  · obtain ⟨j₁, hj₁⟩ := Finset.card_eq_one.mp hc1
    have hj₁_mem : j₁ ∈ S := by rw [hj₁]; exact Finset.mem_singleton_self j₁
    rw [hj₁, Finset.sum_singleton] at hsum0
    exact (Finset.mem_filter.mp hj₁_mem).2 hsum0
  · obtain ⟨j₁, j₂, hj12, hjS⟩ := Finset.card_eq_two.mp hc2
    have hj₁_mem : j₁ ∈ S := by rw [hjS]; exact Finset.mem_insert_self _ _
    have hj₁_ne0 : v j₁ ≠ 0 := (Finset.mem_filter.mp hj₁_mem).2
    rw [hjS, Finset.sum_pair hj12] at hsum0 hsum1
    have hv2 : v j₂ = -v j₁ := eq_neg_of_add_eq_zero_right hsum0
    rw [hv2, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hsum1
    have hsub0 : fin27ToGF27 j₁ - fin27ToGF27 j₂ = 0 :=
      (smul_eq_zero.mp hsum1).resolve_left hj₁_ne0
    exact hj12 (fin27ToGF27_injective (sub_eq_zero.mp hsub0))
  · obtain ⟨j₁, j₂, j₃, hj12, hj13, hj23, hjS⟩ := Finset.card_eq_three.mp hc3
    have hj₁_mem : j₁ ∈ S := by rw [hjS]; simp
    have hj₂_mem : j₂ ∈ S := by rw [hjS]; simp
    have hj₃_mem : j₃ ∈ S := by rw [hjS]; simp
    have hv1 : v j₁ ≠ 0 := (Finset.mem_filter.mp hj₁_mem).2
    have hv2 : v j₂ ≠ 0 := (Finset.mem_filter.mp hj₂_mem).2
    have hv3 : v j₃ ≠ 0 := (Finset.mem_filter.mp hj₃_mem).2
    have hsum_three : ∀ {M : Type} [AddCommMonoid M] (f : Fin 27 → M),
        (∑ j ∈ S, f j) = f j₁ + f j₂ + f j₃ := fun f ↦ by
      rw [hjS, Finset.sum_insert (by simp [hj12, hj13]), Finset.sum_pair hj23, add_assoc]
    rw [hsum_three] at hsum0 hsum1 hsum8
    obtain ⟨hb, hc⟩ := zmod3_eq_of_sum_zero (v j₁) (v j₂) (v j₃) hv1 hv2 hv3 hsum0
    rw [hb, hc, ← smul_add, ← smul_add] at hsum1 hsum8
    have hx_sum : fin27ToGF27 j₁ + fin27ToGF27 j₂ + fin27ToGF27 j₃ = 0 :=
      (smul_eq_zero.mp hsum1).resolve_left hv1
    have hx8_sum : gf27Pow8 (fin27ToGF27 j₁) + gf27Pow8 (fin27ToGF27 j₂) +
        gf27Pow8 (fin27ToGF27 j₃) = 0 :=
      (smul_eq_zero.mp hsum8).resolve_left hv1
    exact gf27_no_three_distinct_sum_pow8_zero
      (fun h ↦ hj12 (fin27ToGF27_injective h)) hx_sum hx8_sum

/-- First weight-`2` error pair `(j = 1, δ = 1)` and `(j = 3, δ = 2)` in the two-error logical
mimicry decomposition. -/
def qutrit27MimicPairA : Fin 27 → ZMod 3 := Pi.single 1 1 + Pi.single 3 2

/-- Second weight-`2` error pair `(j = 11, δ = 2)` and `(j = 13, δ = 1)` in the two-error logical
mimicry decomposition. -/
def qutrit27MimicPairB : Fin 27 → ZMod 3 := Pi.single 11 2 + Pi.single 13 1

/-- Explicit weight-`4` nontrivial logical operator `w = e_A + e_B ∈ C^⊥ \ C` supported on columns
`{1, 3, 11, 13}`, witnessing both the exact upper bound $d(C^\perp) \le 4$ and Section 5.4's
statement that two weight-`2` errors can combine to mimic a logical operator. -/
def qutrit27LogicalMimicry : Fin 27 → ZMod 3 := qutrit27MimicPairA + qutrit27MimicPairB

private lemma qutrit27LogicalMimicry_dotProduct_self :
    qutrit27LogicalMimicry ⬝ᵥ qutrit27LogicalMimicry = 1 := by
  decide

/-- `qutrit27MimicPairA`, `qutrit27MimicPairB`, and `qutrit27LogicalMimicry` have Hamming weights
`2`, `2`, and `4`, respectively, and `qutrit27LogicalMimicry ∈ C^⊥ \ C`. -/
theorem qutrit27LogicalMimicry_mem_normalizer_diff :
    hammingNorm qutrit27MimicPairA = 2 ∧
      hammingNorm qutrit27MimicPairB = 2 ∧
      hammingNorm qutrit27LogicalMimicry = 4 ∧
      qutrit27LogicalMimicry ∈ LinearMap.ker qutrit27GenMatrix.mulVecLin ∧
      qutrit27LogicalMimicry ∉ qutrit27SelfOrthogonalCode := by
  have hwA : hammingNorm qutrit27MimicPairA = 2 := by decide
  have hwB : hammingNorm qutrit27MimicPairB = 2 := by decide
  have hw4 : hammingNorm qutrit27LogicalMimicry = 4 := by decide
  have hker : qutrit27LogicalMimicry ∈ LinearMap.ker qutrit27GenMatrix.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    decide
  refine ⟨hwA, hwB, hw4, hker, fun hmemC ↦ ?_⟩
  have hdual : qutrit27LogicalMimicry ∈ Submodule.euclideanDual qutrit27SelfOrthogonalCode :=
    qutrit27SelfOrthogonalCode_le_euclideanDual hmemC
  have hdot0 : qutrit27LogicalMimicry ⬝ᵥ qutrit27LogicalMimicry = 0 :=
    Submodule.mem_euclideanDual.mp hdual qutrit27LogicalMimicry hmemC
  rw [qutrit27LogicalMimicry_dotProduct_self] at hdot0
  exact one_ne_zero hdot0

/-- **Exact minimum distance `4` of $\ker(\mathrm{qutrit27GenMatrix}) = C^\perp$**. -/
theorem hammingMinDist_ker_qutrit27GenMatrix :
    Set.hammingMinDist
      (LinearMap.ker qutrit27GenMatrix.mulVecLin : Set (Fin 27 → ZMod 3)) = 4 := by
  obtain ⟨-, -, hw4, hker, _⟩ := qutrit27LogicalMimicry_mem_normalizer_diff
  have hw_ne0 : qutrit27LogicalMimicry ≠ 0 := by
    intro h0; rw [h0, hammingNorm_zero] at hw4; omega
  have hbot : (LinearMap.ker qutrit27GenMatrix.mulVecLin).toAddSubgroup ≠ ⊥ := by
    intro hb
    exact hw_ne0 (AddSubgroup.mem_bot.mp (hb ▸ hker))
  refine le_antisymm ?_ ?_
  · calc Set.hammingMinDist (LinearMap.ker qutrit27GenMatrix.mulVecLin : Set (Fin 27 → ZMod 3))
        ≤ hammingNorm qutrit27LogicalMimicry :=
          Set.hammingMinDist_le_hammingNorm (LinearMap.ker _).zero_mem hker hw_ne0
      _ = 4 := hw4
  · exact (Set.le_hammingMinDist_iff_hammingNorm hbot).mpr fun v hv hv0 ↦
      four_le_hammingNorm_of_mem_ker_qutrit27GenMatrix hv hv0

/-- **Genuine ternary $[[27, 13, 4]]_3$ `SymplecticStabilizerCode`** over `ZMod 3` constructed via
CSS from `qutrit27SelfOrthogonalCode`. -/
def qutrit27SymplecticCode : SymplecticStabilizerCode (ZMod 3) (Fin 27) :=
  symplecticStabilizerCodeOfEuclidean qutrit27SelfOrthogonalCode
    qutrit27SelfOrthogonalCode_le_euclideanDual

/-- **Exact $[[27, 13, 4]]_3$ parameters of `qutrit27SymplecticCode`**: lives over `ZMod 3` on
`Fin 27`, has physical length `27`, stabilizer rank `14`, logical dimension `13`, pure symplectic
distance `4`, and exact quantum minimum distance `4`. -/
theorem qutrit27Code_exact_parameters :
    qutrit27SymplecticCode.length = 27 ∧
      qutrit27SymplecticCode.stabilizerRank = 14 ∧
      qutrit27SymplecticCode.logicalDim = 13 ∧
      qutrit27SymplecticCode.pureDistance = 4 ∧
      qutrit27SymplecticCode.quantumMinDist = 4 := by
  have hd_dual : Set.hammingMinDist
      (Submodule.euclideanDual qutrit27SelfOrthogonalCode : Set (Fin 27 → ZMod 3)) = 4 := by
    rw [← ker_qutrit27GenMatrix_eq_euclideanDual, hammingMinDist_ker_qutrit27GenMatrix]
  have hs_len : qutrit27SymplecticCode.length = 27 := by simp
  have hs_rank : qutrit27SymplecticCode.stabilizerRank = 14 := by
    rw [qutrit27SymplecticCode, stabilizerRank_symplecticStabilizerCodeOfEuclidean,
      finrank_qutrit27SelfOrthogonalCode]
  have hs_log : qutrit27SymplecticCode.logicalDim = 13 := by
    rw [qutrit27SymplecticCode, logicalDim_symplecticStabilizerCodeOfEuclidean,
      finrank_qutrit27SelfOrthogonalCode, Fintype.card_fin]
  have hs_pure : qutrit27SymplecticCode.pureDistance = 4 := by
    rw [qutrit27SymplecticCode, pureDistance_symplecticStabilizerCodeOfEuclidean, hd_dual]
  obtain ⟨-, -, hw4, _, _⟩ := qutrit27LogicalMimicry_mem_normalizer_diff
  have hw_dual : qutrit27LogicalMimicry ∈ Submodule.euclideanDual qutrit27SelfOrthogonalCode := by
    rwa [← ker_qutrit27GenMatrix_eq_euclideanDual]
  have hs_qmin : qutrit27SymplecticCode.quantumMinDist = 4 := by
    refine le_antisymm ?_ ?_
    · have hmem : (qutrit27LogicalMimicry, (0 : Fin 27 → ZMod 3)) ∈
          (qutrit27SymplecticCode.normalizer : Set _) \
            (qutrit27SymplecticCode.stabilizer : Set _) := by
        have hnorm_w0 : (qutrit27LogicalMimicry, (0 : Fin 27 → ZMod 3)) ∈
            qutrit27SymplecticCode.normalizer := by
          rw [qutrit27SymplecticCode, normalizer_symplecticStabilizerCodeOfEuclidean]
          exact ⟨hw_dual, Submodule.zero_mem _⟩
        have hnorm_0w : ((0 : Fin 27 → ZMod 3), qutrit27LogicalMimicry) ∈
            qutrit27SymplecticCode.normalizer := by
          rw [qutrit27SymplecticCode, normalizer_symplecticStabilizerCodeOfEuclidean]
          exact ⟨Submodule.zero_mem _, hw_dual⟩
        refine ⟨hnorm_w0, fun hstab ↦ ?_⟩
        have hsym0 := (qutrit27SymplecticCode.mem_normalizer_iff.mp hnorm_0w) _ hstab
        rw [symplecticInner_def, zero_dotProduct, zero_sub,
          qutrit27LogicalMimicry_dotProduct_self, neg_eq_zero] at hsym0
        exact one_ne_zero hsym0
      rw [qutrit27SymplecticCode.quantumMinDist_def]
      calc sInf (symplecticWeight ''
            ((qutrit27SymplecticCode.normalizer : Set _) \
              (qutrit27SymplecticCode.stabilizer : Set _)))
          ≤ symplecticWeight (qutrit27LogicalMimicry, (0 : Fin 27 → ZMod 3)) :=
            Nat.sInf_le (Set.mem_image_of_mem symplecticWeight hmem)
        _ = 4 := by rw [symplecticWeight_inl_eq_hammingNorm, hw4]
    · rw [← hs_pure]
      exact qutrit27SymplecticCode.pureDistance_le_quantumMinDist (by omega)
  exact ⟨hs_len, hs_rank, hs_log, hs_pure, hs_qmin⟩

/-! ### Part 4: $14 \times 27$ Stabilizer Check Matrix, 2-Step RL Recovery & Logical Failure Rate -/

/-- Explicit $14 \times 27$ stabilizer parity-check matrix over `ZMod 3` for the $[[27, 13, 4]]_3$
CSS stabilizer code (`7` $Z$-stabilizer check rows from `qutrit27GenMatrix` detecting $X$-type
qudit errors, paired with `7` $X$-stabilizer rows acting as `0` on the $X$-error sector). -/
def qutrit27CheckMatrix : Matrix (Fin 14) (Fin 27) (ZMod 3) :=
  Matrix.of fun i j ↦
    if h : i.1 < 7 then qutrit27GenMatrix ⟨i.1, h⟩ j else 0

/-- The right kernel of `qutrit27CheckMatrix` equals $\ker(\mathrm{qutrit27GenMatrix})$. -/
theorem ker_qutrit27CheckMatrix_eq :
    LinearMap.ker qutrit27CheckMatrix.mulVecLin = LinearMap.ker qutrit27GenMatrix.mulVecLin := by
  ext v
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff, Pi.zero_apply]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · simpa [qutrit27CheckMatrix, Matrix.mulVec, dotProduct, i.2] using h ⟨i.1, by omega⟩
  · by_cases hi : i.1 < 7
    · simpa [qutrit27CheckMatrix, Matrix.mulVec, dotProduct, hi] using h ⟨i.1, hi⟩
    · simp [qutrit27CheckMatrix, Matrix.mulVec, dotProduct, hi]

/-- `qutrit27CheckMatrix` is a genuine $X$-sector stabilizer parity-check matrix for
`qutrit27SymplecticCode` (`ker H = Q.xNormalizer`) with exact kernel minimum distance `4`. -/
theorem isXStabilizerParityCheckMatrix_qutrit27CheckMatrix :
    qutrit27SymplecticCode.IsXStabilizerParityCheckMatrix qutrit27CheckMatrix ∧
      Set.hammingMinDist
        (LinearMap.ker qutrit27CheckMatrix.mulVecLin : Set (Fin 27 → ZMod 3)) = 4 := by
  refine ⟨?_, ?_⟩
  · rw [qutrit27SymplecticCode.isXStabilizerParityCheckMatrix_iff, ker_qutrit27CheckMatrix_eq,
      ker_qutrit27GenMatrix_eq_euclideanDual, qutrit27SymplecticCode,
      SymplecticStabilizerCode.xNormalizer_symplecticStabilizerCodeOfEuclidean]
  · rw [ker_qutrit27CheckMatrix_eq, hammingMinDist_ker_qutrit27GenMatrix]

/-- Explicit weight-`2` qutrit error `e₀ = e₁ + 2 e₂` on coordinates `1` and `2` of `Fin 27`. -/
def qutrit27TrapError : Fin 27 → ZMod 3 := Pi.single 1 1 + Pi.single 2 2

/-- `qutrit27TrapError` has Hamming weight `2` and weight-`1` syndrome `Pi.single 1 2` under
`qutrit27CheckMatrix`. -/
theorem syndrome_qutrit27TrapError :
    hammingNorm qutrit27TrapError = 2 ∧
      syndrome qutrit27CheckMatrix qutrit27TrapError = Pi.single 1 2 ∧
      hammingNorm (syndrome qutrit27CheckMatrix qutrit27TrapError) = 1 := by
  have hs : syndrome qutrit27CheckMatrix qutrit27TrapError = Pi.single 1 2 := by
    ext i; fin_cases i <;> decide
  refine ⟨by decide, hs, ?_⟩
  rw [hs]; decide

/-- Because `qutrit27CheckMatrix` has minimum distance `4`, `qutrit27TrapError` has weight `2`,
and its syndrome has weight `1`, `greedyDecode` is locally trapped at `syndrome qutrit27CheckMatrix
qutrit27TrapError` and fails quantum logical recovery under every greedy choice rule. -/
theorem isLocallyTrapped_and_not_greedyLogicallyRecovers_qutrit27TrapError
    (greedyChoice : (Fin 14 → ZMod 3) → Option (SingleQuditAction (Fin 27) (ZMod 3))) :
    IsLocallyTrappedSyndrome qutrit27CheckMatrix
        (syndrome qutrit27CheckMatrix qutrit27TrapError) ∧
      ¬qutrit27SymplecticCode.greedyLogicallyRecovers qutrit27CheckMatrix greedyChoice
        qutrit27TrapError := by
  have hd := isXStabilizerParityCheckMatrix_qutrit27CheckMatrix.2
  obtain ⟨hwt2, _, hswt1⟩ := syndrome_qutrit27TrapError
  have htrap := isLocallyTrappedSyndrome_of_weight_two_one qutrit27CheckMatrix
    (by omega) hwt2 hswt1
  refine ⟨htrap, fun hlog ↦ ?_⟩
  have hclear := qutrit27SymplecticCode.greedyLogicallyRecovers_imp_greedyClearsSyndrome
    isXStabilizerParityCheckMatrix_qutrit27CheckMatrix.1 greedyChoice hlog
  rw [greedyClearsSyndrome_iff,
    greedyDecode_of_isLocallyTrappedSyndrome _ greedyChoice htrap] at hclear
  exact htrap.1 hclear

/-- Explicit qutrit RL policy $\pi^*$ on `(Fin 14 → ZMod 3)` that resolves `Pi.single 1 2` in `2`
steps: first `qutritXSqFlip 1` (adding $-1 \equiv 2 \pmod 3$ on qudit `1`), then `qutritXFlip 2`
(adding $+1 \pmod 3$ on qudit `2`). -/
def qutrit27Policy (s : Fin 14 → ZMod 3) : SingleQuditAction (Fin 27) (ZMod 3) :=
  if s = Pi.single 1 2 then qutritXSqFlip 1 else qutritXFlip 2

/-- On the locally-trapped weight-`2` error `qutrit27TrapError`, `rlOnGreedyDecode` with budget
`maxSteps = 2` executes `2` RL steps, clears the syndrome to `0`, cancels the error identically
(`e₀ + c = 0`), and achieves quantum logical recovery on `qutrit27SymplecticCode`. -/
theorem rlOnGreedyDecode_qutrit27TrapError_recovers
    (greedyChoice : (Fin 14 → ZMod 3) → Option (SingleQuditAction (Fin 27) (ZMod 3))) :
    let out := rlOnGreedyDecode qutrit27CheckMatrix greedyChoice qutrit27Policy 2
      (syndrome qutrit27CheckMatrix qutrit27TrapError)
    out.rlStepsUsed = 2 ∧
      out.finalSyndrome = 0 ∧
      rlOnGreedyRecoversError qutrit27CheckMatrix greedyChoice qutrit27Policy 2
        qutrit27TrapError ∧
      qutrit27SymplecticCode.rlOnGreedyLogicallyRecovers qutrit27CheckMatrix greedyChoice
        qutrit27Policy 2 qutrit27TrapError := by
  have htrap := (isLocallyTrapped_and_not_greedyLogicallyRecovers_qutrit27TrapError greedyChoice).1
  have hrl := rlOnGreedyDecode_of_isLocallyTrappedSyndrome qutrit27CheckMatrix greedyChoice
    qutrit27Policy 2 htrap
  obtain ⟨_, hs0, _⟩ := syndrome_qutrit27TrapError
  let s₁ := syndromeUpdate qutrit27CheckMatrix (Pi.single 1 2) (qutritXSqFlip 1)
  have hs0_ne0 : (Pi.single 1 2 : Fin 14 → ZMod 3) ≠ 0 := by
    intro h; have h1 := congrFun h 1; revert h1; decide
  have hs1_ne0 : s₁ ≠ 0 := by
    intro h; have h0 := congrFun h 0; revert h0; decide
  have hs1_ne_s0 : s₁ ≠ Pi.single 1 2 := by
    intro h; have h0 := congrFun h 0; revert h0; decide
  have hs2_eq0 : syndromeUpdate qutrit27CheckMatrix s₁ (qutritXFlip 2) = 0 := by
    ext i; fin_cases i <;> decide
  have hpol1 : qutrit27Policy s₁ = qutritXFlip 2 := by simp [qutrit27Policy, hs1_ne_s0]
  have hpol0 : qutrit27Policy (Pi.single 1 2) = qutritXSqFlip 1 := by simp [qutrit27Policy]
  have hstep1 : rlLoop qutrit27CheckMatrix qutrit27Policy 1 s₁ =
      (⟨[qutritXFlip 2], 0, 1⟩ : RLLoopOutput (Fin 27) (Fin 14) (ZMod 3)) := by
    change (if s₁ = 0 then (⟨[], s₁, 0⟩ : RLLoopOutput (Fin 27) (Fin 14) (ZMod 3)) else
      let a := qutrit27Policy s₁
      let nextState := syndromeUpdate qutrit27CheckMatrix s₁ a
      let rest := rlLoop qutrit27CheckMatrix qutrit27Policy 0 nextState
      ⟨a :: rest.actions, rest.finalSyndrome, rest.stepsUsed + 1⟩) = ⟨[qutritXFlip 2], 0, 1⟩
    simp only [hs1_ne0, ↓reduceIte, hpol1, hs2_eq0, rlLoop_zero_steps]
  have hloop : rlLoop qutrit27CheckMatrix qutrit27Policy 2 (Pi.single 1 2) =
      (⟨[qutritXSqFlip 1, qutritXFlip 2], 0, 2⟩ :
        RLLoopOutput (Fin 27) (Fin 14) (ZMod 3)) := by
    change (if (Pi.single 1 2 : Fin 14 → ZMod 3) = 0 then
        (⟨[], Pi.single 1 2, 0⟩ : RLLoopOutput (Fin 27) (Fin 14) (ZMod 3))
      else
        let a := qutrit27Policy (Pi.single 1 2)
        let nextState := syndromeUpdate qutrit27CheckMatrix (Pi.single 1 2) a
        let rest := rlLoop qutrit27CheckMatrix qutrit27Policy 1 nextState
        ⟨a :: rest.actions, rest.finalSyndrome, rest.stepsUsed + 1⟩) =
          ⟨[qutritXSqFlip 1, qutritXFlip 2], 0, 2⟩
    simp only [hs0_ne0, ↓reduceIte, hpol0]
    change (let rest := rlLoop qutrit27CheckMatrix qutrit27Policy 1 s₁
      (⟨qutritXSqFlip 1 :: rest.actions, rest.finalSyndrome, rest.stepsUsed + 1⟩ :
        RLLoopOutput (Fin 27) (Fin 14) (ZMod 3))) =
      ⟨[qutritXSqFlip 1, qutritXFlip 2], 0, 2⟩
    rw [hstep1]
  have hrec : rlOnGreedyRecoversError qutrit27CheckMatrix greedyChoice qutrit27Policy 2
      qutrit27TrapError := by
    rw [rlOnGreedyRecoversError_iff, hrl.1, hs0, hloop]
    ext j; fin_cases j <;> decide
  refine ⟨?_, ?_, hrec,
    qutrit27SymplecticCode.rlOnGreedyRecoversError_imp_rlOnGreedyLogicallyRecovers _ _ _ 2 hrec⟩
  · show (rlOnGreedyDecode qutrit27CheckMatrix greedyChoice qutrit27Policy 2
        (syndrome qutrit27CheckMatrix qutrit27TrapError)).rlStepsUsed = 2
    rw [hrl.2.2, hs0, hloop]
  · show (rlOnGreedyDecode qutrit27CheckMatrix greedyChoice qutrit27Policy 2
        (syndrome qutrit27CheckMatrix qutrit27TrapError)).finalSyndrome = 0
    rw [hrl.2.1, hs0, hloop]

/-- **Strict quantum logical failure rate reduction on the genuine $[[27, 13, 4]]_3$ qutrit
stabilizer code**: for every greedy choice rule (including `canonicalGreedyChoice`), every positive
error-branching parameter `M > 0` (covering both `M = 2` for normalized `ZMod 3` errors and `M = 3`
for the symmetric $X / Z / XZ$ qutrit noise model), and every physical error probability
$p \in (0, 1)$, `rlOnGreedyDecode` achieves a strictly lower quantum logical failure rate than
`greedyDecode` on `qutrit27SymplecticCode`. -/
theorem qutrit27_rlOnGreedyLogicalFailureRate_lt
    (greedyChoice : (Fin 14 → ZMod 3) → Option (SingleQuditAction (Fin 27) (ZMod 3)))
    {M : ℕ} (hM : 0 < M) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    qutrit27SymplecticCode.rlOnGreedyLogicalFailureRate qutrit27CheckMatrix greedyChoice
        qutrit27Policy 2 (depolarizingErrorProb M p) <
      qutrit27SymplecticCode.greedyLogicalFailureRate qutrit27CheckMatrix greedyChoice
        (depolarizingErrorProb M p) :=
  qutrit27SymplecticCode.rlOnGreedyLogicalFailureRate_depolarizing_lt
    isXStabilizerParityCheckMatrix_qutrit27CheckMatrix.1 greedyChoice qutrit27Policy 2 hM hp0 hp1
    (isLocallyTrapped_and_not_greedyLogicallyRecovers_qutrit27TrapError greedyChoice).2
    (rlOnGreedyDecode_qutrit27TrapError_recovers greedyChoice).2.2.2

/-- Concrete specialization of `qutrit27_rlOnGreedyLogicalFailureRate_lt` to
`canonicalGreedyChoice qutrit27CheckMatrix` at the benchmark physical error probability $p = 0.05$
under the normalized ternary error channel (`M = 2 = |ZMod 3| - 1`, whose probabilities sum to
`1`). -/
theorem qutrit27_canonical_logicalFailureRate_lt_at_five_percent :
    (∑ e : Fin 27 → ZMod 3, depolarizingErrorProb 2 (5 / 100 : ℝ) e) = 1 ∧
      qutrit27SymplecticCode.rlOnGreedyLogicalFailureRate qutrit27CheckMatrix
          (canonicalGreedyChoice qutrit27CheckMatrix) qutrit27Policy 2
          (depolarizingErrorProb 2 (5 / 100 : ℝ)) <
        qutrit27SymplecticCode.greedyLogicalFailureRate qutrit27CheckMatrix
          (canonicalGreedyChoice qutrit27CheckMatrix)
          (depolarizingErrorProb 2 (5 / 100 : ℝ)) :=
  ⟨by
      simpa using sum_depolarizingErrorProb_eq_one (ι := Fin 27) (F := ZMod 3) (by decide)
        (5 / 100 : ℝ),
   qutrit27_rlOnGreedyLogicalFailureRate_lt (canonicalGreedyChoice qutrit27CheckMatrix)
     (by decide) (by norm_num) (by norm_num)⟩

end ExplicitQutrit27Code

end Papers.arxiv_2506_03397
