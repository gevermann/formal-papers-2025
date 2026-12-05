module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Kalai, Tomer Shoham, Carsten Voelkmann,
   "Further Statistical Study of NISQ Experiments", arXiv:2512.10722,
   https://arxiv.org/abs/2512.10722. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_10722.Defs

import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymmetric Readout Bias, Leakage vs. Amplitude Damping, and XEB vs. MLE (`arXiv:2512.10722`)

Formalizes the statistical and quantum-circuit measurement analyses of:

1. **Asymmetric single-qubit readout error channels** (`main.tex:412, 502, 536, 721, 1081`,
   Tables 1--2, Table 4, and Figure 7): exact derivation of the balanced bit-flip error rate
   $(q_{0\to 1} + q_{1\to 0}) / 2$, the depth-$0$ proportion of measured $1$'s
   $1/2 + (q_{0\to 1} - q_{1\to 0}) / 2$, the zero-minus-one percentage difference
   $q_{1\to 0} - q_{0\to 1}$, and concrete realization via a single-qubit Hadamard circuit
   (`Cslib.Quantum.Gate.hadamard`).
2. **Cycle-depth dependence of the proportion of measured $1$'s** (`main.tex:1084–1130`,
   Figures 7--9): strict monotonic decrease under per-cycle amplitude damping versus strict
   monotonic increase (and $> 1/2$ bias) under per-cycle leakage into non-computational states
   classified as $|1\rangle$.
3. **Quantum-circuit linear XEB versus unit-interval maximum-likelihood estimation (MLE)**
   (`main.tex:912–946`, Figures 3--5, Eq. (4.14) of Rinott, Shoham, and Kalai 2022): depolarizing
   expectation identity, necessary and sufficient existence/uniqueness criterion for an MLE score
   root in $[0, 1]$, non-existence of an $[0, 1]$ MLE root when XEB is negative or when high-
   probability samples violate the harmonic bound, winsorized versus raw XEB bounds, and a joint
   non-vacuity witness on a genuine $3$-qubit entangled quantum circuit (`Cslib.Quantum.Circuit 3`).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_10722

open Finset Matrix PaperLib
open Cslib.Quantum

/-! ### 1. Asymmetric Binary Readout Channel Identities (`main.tex:502, 536, 721, 1081`) -/

/-- Exact probability of measuring `1` (`true`) when a pre-measurement Boolean marginal `m` passes
through the asymmetric readout channel `r.channel`. -/
theorem toReal_bind_channel_true (r : AsymmetricReadoutRate) (m : PMF Bool) :
    ((m.bind r.channel) true).toReal =
      (1 - (m true).toReal) * r.q01 + (m true).toReal * (1 - r.q10) := by
  rw [Cslib.Probability.PMF.bind_apply_toReal, Fintype.sum_bool,
    Cslib.Probability.PMF.toReal_false_eq_one_sub, toReal_channel_true_true,
    toReal_channel_false_true]
  ring

/-- **Depth-0 Proportion of Measured 1's (`main.tex:1081`, Figure 7 caption)**: under a balanced
pre-measurement marginal `(m true).toReal = 1 / 2`, the post-readout probability of measuring `1`
equals `1 / 2 + (q_{0→1} - q_{1→0}) / 2`. -/
theorem toReal_bind_channel_true_of_balanced (r : AsymmetricReadoutRate) (m : PMF Bool)
    (hbal : (m true).toReal = 1 / 2) :
    ((m.bind r.channel) true).toReal = r.depthZeroOnesProp := by
  rw [toReal_bind_channel_true, hbal, r.depthZeroOnesProp_eq]
  ring

/-- **Zero-Minus-One Readout Asymmetry (`main.tex:502 "Diff", 536`, Table 2)**: under a balanced
pre-measurement marginal `(m true).toReal = 1 / 2`, the difference between the probability of
measuring `0` (`false`) and the probability of measuring `1` (`true`) equals `q_{1→0} - q_{0→1}`. -/
theorem toReal_bind_channel_zero_sub_one_of_balanced (r : AsymmetricReadoutRate) (m : PMF Bool)
    (hbal : (m true).toReal = 1 / 2) :
    ((m.bind r.channel) false).toReal - ((m.bind r.channel) true).toReal = r.diffError := by
  rw [Cslib.Probability.PMF.toReal_false_eq_one_sub,
    toReal_bind_channel_true_of_balanced r m hbal, r.depthZeroOnesProp_eq, r.diffError_eq]
  ring

/-- **Balanced Readout Bit-Flip Error Rate (`main.tex:502 "Avg", 721`, Tables 2 & 4)**: under a
balanced pre-measurement marginal `(m true).toReal = 1 / 2`, the probability that the measured bit
`b'` differs from the pre-measurement bit `b` equals the average `(q_{0→1} + q_{1→0}) / 2` of the
two asymmetric readout error rates. -/
theorem toReal_readout_bitflip_prob_of_balanced (r : AsymmetricReadoutRate) (m : PMF Bool)
    (hbal : (m true).toReal = 1 / 2) :
    ((m.bind fun b ↦ (r.channel b).map fun b' ↦ b != b') true).toReal = r.avgError := by
  rw [Cslib.Probability.PMF.bind_apply_toReal, Fintype.sum_bool,
    Cslib.Probability.PMF.toReal_false_eq_one_sub, hbal]
  have htrue : (((r.channel true).map fun b' ↦ (true != b')) true).toReal = r.q10 := by
    have hfn : (fun b' : Bool ↦ (true != b')) = fun b' : Bool ↦ !b' := by
      funext b'
      cases b' <;> rfl
    have hid : ((r.channel true).map fun b' : Bool ↦ b') = r.channel true :=
      PMF.map_id (r.channel true)
    rw [hfn, Cslib.Probability.PMF.map_not_true, hid]
    have h1 : (1 - r.channel true true).toReal = 1 - (r.channel true true).toReal :=
      ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top
    rw [h1, toReal_channel_true_true]
    ring
  have hfalse : (((r.channel false).map fun b' ↦ (false != b')) true).toReal = r.q01 := by
    have hfn : (fun b' : Bool ↦ (false != b')) = id := by
      funext b'
      cases b' <;> rfl
    rw [hfn, PMF.map_id, toReal_channel_false_true]
  rw [htrue, hfalse, r.avgError_eq]
  ring

/-- Single-qubit Hadamard circuit on `Cslib.Quantum.Circuit 1` realizing a balanced `1 / 2`
pre-measurement marginal on `|0⟩`. -/
def singleQubitHadamardCircuit : Circuit 1 :=
  [⟨1, Gate.hadamard, Function.Embedding.refl (Fin 1)⟩]

/-- Measuring `singleQubitHadamardCircuit` initialized in `|0⟩` produces a balanced `1 / 2`
marginal on qubit `0`, so passing it through `r.channel` yields `r.depthZeroOnesProp`. -/
theorem singleQubitHadamardCircuit_readout_ones_eq (r : AsymmetricReadoutRate) :
    ((((singleQubitHadamardCircuit.measure fun _ ↦ false).map fun y ↦ y 0).bind
      r.channel) true).toReal = r.depthZeroOnesProp := by
  refine toReal_bind_channel_true_of_balanced r _ ?_
  have hbij : ((singleQubitHadamardCircuit.measure fun _ ↦ false).map fun y ↦ y 0) true =
      singleQubitHadamardCircuit.measure (fun _ ↦ false) (fun _ ↦ true) := by
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (fun _ : Fin 1 ↦ true)]
    · simp
    · intro y _ hy
      have hfalse : ¬(true = y 0) := by
        intro hty
        apply hy
        funext i
        fin_cases i
        exact hty.symm
      simp [hfalse]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hbij, Circuit.measure_apply]
  have hrun : (singleQubitHadamardCircuit.run (fun _ ↦ false)).ofLp (fun _ ↦ true) =
      ((Real.sqrt 2)⁻¹ : ℝ) := by
    simp only [singleQubitHadamardCircuit, Circuit.run, Circuit.eval_cons, Circuit.eval_nil,
      PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
    have hall : ∀ j : Fin 1, (¬∃ i : Fin 1, (Function.Embedding.refl (Fin 1)) i = j) →
        (fun _ : Fin 1 ↦ true) j = (fun _ : Fin 1 ↦ false) j := by
      intro j hj
      exact absurd ⟨j, rfl⟩ hj
    rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
    change (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (fun _ ↦ true) (fun _ ↦ false) = _
    rw [Gate.hadamard_apply]
    simp
  rw [hrun, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
    Real.sq_sqrt (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-! ### 2. Depth Dependence: Amplitude Damping vs. Gate Leakage (`main.tex:1084–1130`) -/

/-- Post-readout probability `(1 - p₁) * q_{0→1} + p₁ * (1 - q_{1→0})` of observing `1` given
pre-readout `1`-classified probability `p₁`. -/
def postReadoutOnesProb (r : AsymmetricReadoutRate) (p₁ : ℝ) : ℝ :=
  (1 - p₁) * r.q01 + p₁ * (1 - r.q10)

/-- **Amplitude-Damping Depth Decrease (`main.tex:1084, 1117`, Figures 7--8)**: for damping rate
`γ ∈ (0, 1)` and any non-inverting readout channel (`q_{0→1} + q_{1→0} < 1`), the proportion of
measured `1`'s strictly decreases as a function of the number of gate cycles `m`. -/
theorem amplitudeDamping_measuredOnes_strictAnti (r : AsymmetricReadoutRate)
    (hchan : r.q01 + r.q10 < 1) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    StrictAnti fun m : ℕ ↦ postReadoutOnesProb r (amplitudeDampingPreReadoutOnes γ m) := by
  intro m₁ m₂ hm
  have hbase0 : 0 < 1 - γ := sub_pos.mpr hγ1
  have hbase1 : 1 - γ < 1 := sub_lt_self 1 hγ0
  have hpow : (1 - γ) ^ m₂ < (1 - γ) ^ m₁ := pow_lt_pow_right_of_lt_one₀ hbase0 hbase1 hm
  have hp : amplitudeDampingPreReadoutOnes γ m₂ < amplitudeDampingPreReadoutOnes γ m₁ := by
    rw [amplitudeDampingPreReadoutOnes_eq, amplitudeDampingPreReadoutOnes_eq]
    linarith
  have hdiff : postReadoutOnesProb r (amplitudeDampingPreReadoutOnes γ m₁) -
      postReadoutOnesProb r (amplitudeDampingPreReadoutOnes γ m₂) =
      (1 - r.q01 - r.q10) *
        (amplitudeDampingPreReadoutOnes γ m₁ - amplitudeDampingPreReadoutOnes γ m₂) := by
    unfold postReadoutOnesProb
    ring
  have hpos : 0 < (1 - r.q01 - r.q10) *
      (amplitudeDampingPreReadoutOnes γ m₁ - amplitudeDampingPreReadoutOnes γ m₂) :=
    mul_pos (by linarith) (sub_pos.mpr hp)
  linarith

/-- **Gate-Leakage Depth Increase (`main.tex:1092–1104, 1128`, Figures 8--9)**: under per-cycle
leakage of rate `lam ∈ (0, 1)` into non-computational states classified as `1` by two-state
readout, for any non-inverting readout channel (`q_{0→1} + q_{1→0} < 1`), the proportion of
measured `1`'s strictly increases with the number of gate cycles `m`. -/
theorem leakageToOne_measuredOnes_strictMono (r : AsymmetricReadoutRate)
    (hchan : r.q01 + r.q10 < 1) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    StrictMono fun m : ℕ ↦ postReadoutOnesProb r (leakageClassifiedAsOneProb lam m) := by
  intro m₁ m₂ hm
  have hbase0 : 0 < 1 - lam := sub_pos.mpr hlam1
  have hbase1 : 1 - lam < 1 := sub_lt_self 1 hlam0
  have hpow : (1 - lam) ^ m₂ < (1 - lam) ^ m₁ := pow_lt_pow_right_of_lt_one₀ hbase0 hbase1 hm
  have hp : leakageClassifiedAsOneProb lam m₁ < leakageClassifiedAsOneProb lam m₂ := by
    rw [leakageClassifiedAsOneProb_eq, leakageClassifiedAsOneProb_eq]
    linarith
  have hdiff : postReadoutOnesProb r (leakageClassifiedAsOneProb lam m₂) -
      postReadoutOnesProb r (leakageClassifiedAsOneProb lam m₁) =
      (1 - r.q01 - r.q10) *
        (leakageClassifiedAsOneProb lam m₂ - leakageClassifiedAsOneProb lam m₁) := by
    unfold postReadoutOnesProb
    ring
  have hpos : 0 < (1 - r.q01 - r.q10) *
      (leakageClassifiedAsOneProb lam m₂ - leakageClassifiedAsOneProb lam m₁) :=
    mul_pos (by linarith) (sub_pos.mpr hp)
  linarith

/-- **Above-1/2 Proportion under Leakage (`main.tex:307, 1099–1104, 1126`)**: when
`q_{1→0} ≤ q_{0→1}` and `q_{0→1} + q_{1→0} < 1`, any positive leakage rate `lam ∈ (0, 1)` produces
a proportion of measured `1`'s strictly exceeding `1 / 2` at every cycle depth `m ≥ 1`. -/
theorem one_half_lt_leakageToOne_measuredOnes (r : AsymmetricReadoutRate)
    (hchan : r.q01 + r.q10 < 1) (hasym : r.q10 ≤ r.q01) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {m : ℕ} (hm : 0 < m) :
    (1 / 2 : ℝ) < postReadoutOnesProb r (leakageClassifiedAsOneProb lam m) := by
  have h0 : postReadoutOnesProb r (leakageClassifiedAsOneProb lam 0) = r.depthZeroOnesProp := by
    unfold postReadoutOnesProb
    rw [leakageClassifiedAsOneProb_eq, r.depthZeroOnesProp_eq]
    simp only [pow_zero, sub_self, zero_div, add_zero]
    ring
  have h0_ge : (1 / 2 : ℝ) ≤ r.depthZeroOnesProp := by
    rw [r.depthZeroOnesProp_eq]
    linarith
  have hlt := leakageToOne_measuredOnes_strictMono r hchan hlam0 hlam1 hm
  linarith

/-! ### 3. Quantum-Circuit XEB vs. Restricted `[0, 1]` MLE (`main.tex:912–946`) -/

/-- Under the depolarizing noise mixture `φ p_C + (1 - φ) u` of an `n`-qubit circuit `C`, the
expected single-shot linear XEB score equals `φ * collisionExcess (C.measure x₀)`. -/
theorem circuitXEB_expect_depolarizing {n : ℕ} (C : Circuit n) (x₀ : Fin n → Bool)
    (φ : ℝ) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) :
    ∑ y : Fin n → Bool,
      (Statistics.uniformMixture (C.measure x₀) φ hφ0 hφ1 y).toReal *
        circuitXEBScore C x₀ y =
      φ * Statistics.collisionExcess (C.measure x₀) :=
  Statistics.expect_linearCrossEntropyScore_uniformMixture (C.measure x₀) φ hφ0 hφ1

/-- **Characterization of `[0, 1]` MLE Existence and Uniqueness for Quantum Circuits
(`main.tex:913, 921–922, 944`, Eq. (4.14) of Rinott, Shoham, and Kalai 2022)**: for an `n`-qubit
circuit `C`, positive sample size `S`, positive ideal probabilities on the sampled bitstrings `ys`,
and at least one non-uniform sampled probability, the MLE score equation
`circuitMLEScore C x₀ ys φ = 0` admits a unique solution `φ ∈ [0, 1]` if and only if
`0 ≤ circuitXEBSample C x₀ ys` and `S ≤ ∑ i, 1 / (2^n * p_C(ys i))`. -/
theorem circuitMLE_existsUnique_iff {n S : ℕ} (C : Circuit n) (x₀ : Fin n → Bool)
    (hS : 0 < S) (ys : Fin S → (Fin n → Bool))
    (hpos : ∀ i : Fin S, 0 < (C.measure x₀ (ys i)).toReal)
    (hne : ∃ i : Fin S, circuitXEBScore C x₀ (ys i) ≠ 0) :
    (∃! φ : ℝ, φ ∈ Set.Icc (0 : ℝ) 1 ∧ circuitMLEScore C x₀ ys φ = 0) ↔
      0 ≤ circuitXEBSample C x₀ ys ∧
        (S : ℝ) ≤ ∑ i : Fin S, 1 / ((2 ^ n : ℝ) * (C.measure x₀ (ys i)).toReal) := by
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 ^ n : ℝ) := by
    simp [Fintype.card_pi, Fintype.card_bool]
  simpa only [hcard] using
    Statistics.existsUnique_root_uniformMixtureScore_Icc (C.measure x₀) hS ys hpos hne

/-- **Non-Existence of `[0, 1]` MLE Root When XEB Is Negative (`main.tex:915, 922, 944`)**:
whenever a circuit sample yields `circuitXEBSample C x₀ ys < 0` with positive ideal probabilities,
no root of the MLE score equation exists in `[0, 1]`. -/
theorem circuitMLE_no_root_of_xeb_neg {n S : ℕ} (C : Circuit n) (x₀ : Fin n → Bool)
    (hS : 0 < S) (ys : Fin S → (Fin n → Bool))
    (hpos : ∀ i : Fin S, 0 < (C.measure x₀ (ys i)).toReal)
    (hneg : circuitXEBSample C x₀ ys < 0) :
    ¬∃ φ ∈ Set.Icc (0 : ℝ) 1, circuitMLEScore C x₀ ys φ = 0 := by
  rintro ⟨φ, hφ, hroot⟩
  have hlt :=
    Statistics.no_root_uniformMixtureScore_of_sample_neg (C.measure x₀) hS ys hpos hneg φ hφ
  exact hlt.ne hroot

/-- **Non-Existence of `[0, 1]` MLE Root on Concentrated High-Probability Samples
(`main.tex:922, 935, 944`)**: whenever `∑ i, 1 / (2^n * p_C(ys i)) < S`, no root of the MLE score
equation exists in `[0, 1]`. -/
theorem circuitMLE_no_root_of_inv_sum_lt {n S : ℕ} (C : Circuit n) (x₀ : Fin n → Bool)
    (ys : Fin S → (Fin n → Bool))
    (hpos : ∀ i : Fin S, 0 < (C.measure x₀ (ys i)).toReal)
    (hlt : (∑ i : Fin S, 1 / ((2 ^ n : ℝ) * (C.measure x₀ (ys i)).toReal)) < (S : ℝ)) :
    ¬∃ φ ∈ Set.Icc (0 : ℝ) 1, circuitMLEScore C x₀ ys φ = 0 := by
  rintro ⟨φ, hφ, hroot⟩
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 ^ n : ℝ) := by
    simp [Fintype.card_pi, Fintype.card_bool]
  have hlt' : (∑ i : Fin S,
      1 / ((Fintype.card (Fin n → Bool) : ℝ) * (C.measure x₀ (ys i)).toReal)) < (S : ℝ) := by
    simpa only [hcard] using hlt
  have hpos_score :=
    Statistics.no_root_uniformMixtureScore_of_inv_sum_lt (C.measure x₀) ys hpos hlt' φ hφ
  exact hpos_score.ne' hroot

/-- **Winsorized XEB Sample Mean Bounds (`main.tex:923`, Figure 3 caption)**: averaging the
unit-interval winsorized XEB values `(1 / K) ∑ k, winsorizeUnit (xebVals k)` across `K > 0`
circuits always produces a mean in `[0, 1]`, and coincides with the raw sample mean whenever all
circuit XEB values already lie in `[0, 1]`. -/
theorem winsorized_xeb_mean_mem_Icc_and_eq_raw {K : ℕ} (hK : 0 < K) (xebVals : Fin K → ℝ) :
    ((∑ k : Fin K, Statistics.winsorizeUnit (xebVals k)) / (K : ℝ) ∈ Set.Icc (0 : ℝ) 1) ∧
      ((∀ k : Fin K, xebVals k ∈ Set.Icc (0 : ℝ) 1) →
        (∑ k : Fin K, Statistics.winsorizeUnit (xebVals k)) / (K : ℝ) =
          (∑ k : Fin K, xebVals k) / (K : ℝ)) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hnn : 0 ≤ ∑ k : Fin K, Statistics.winsorizeUnit (xebVals k) :=
      Finset.sum_nonneg fun k _ ↦ (Statistics.winsorizeUnit_mem_Icc (xebVals k)).1
    exact div_nonneg hnn hKpos.le
  · have hle : (∑ k : Fin K, Statistics.winsorizeUnit (xebVals k)) ≤ (K : ℝ) := by
      calc
        (∑ k : Fin K, Statistics.winsorizeUnit (xebVals k)) ≤ ∑ _ : Fin K, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ (Statistics.winsorizeUnit_mem_Icc (xebVals k)).2
        _ = (K : ℝ) := by simp
    exact (div_le_one hKpos).mpr hle
  · intro hin
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact (Statistics.winsorizeUnit_eq_self_iff (xebVals k)).mpr (hin k)

/-! ### 4. Non-Degenerate Entangled 3-Qubit Circuit Witness (`main.tex:915, 922`) -/

private def pythagoreanGateMatrix : Matrix Bool Bool ℂ :=
  fun r c ↦ match r, c with
    | false, false => (4 / 5 : ℂ)
    | false, true => (-3 / 5 : ℂ)
    | true, false => (3 / 5 : ℂ)
    | true, true => (4 / 5 : ℂ)

private lemma pythagoreanGateMatrix_mem_unitary :
    pythagoreanGateMatrix ∈ unitaryGroup Bool ℂ := by
  rw [mem_unitaryGroup_iff]
  ext r c
  cases r <;> cases c <;>
    simp [pythagoreanGateMatrix, Matrix.mul_apply, star_eq_conjTranspose, map_ofNat] <;>
    norm_num

/-- Exact rational Pythagorean `(4/5, 3/5)` single-qubit unitary gate in `Cslib.Quantum.Gate 1`. -/
def pythagoreanRotationGate : Gate 1 :=
  ⟨pythagoreanGateMatrix.submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    submatrix_equiv_mem_unitary.mpr pythagoreanGateMatrix_mem_unitary⟩

/-- Concrete 3-qubit circuit in `Cslib.Quantum.Circuit 3` applying `pythagoreanRotationGate` to
each of the 3 qubits followed by a two-qubit `Gate.cnot` entangling gate on `(0, 1)`, yielding
strictly positive Born probabilities across all `2^3 = 8` computational-basis bitstrings. -/
def entangledThreeQubitWitnessCircuit : Circuit 3 :=
  [ ⟨1, pythagoreanRotationGate,
      ⟨fun _ ↦ 0, fun i j _ ↦ Subsingleton.elim i j⟩⟩,
    ⟨1, pythagoreanRotationGate,
      ⟨fun _ ↦ 1, fun i j _ ↦ Subsingleton.elim i j⟩⟩,
    ⟨1, pythagoreanRotationGate,
      ⟨fun _ ↦ 2, fun i j _ ↦ Subsingleton.elim i j⟩⟩,
    ⟨2, Gate.cnot,
      ⟨![0, 1], by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩⟩ ]

private lemma cnot01_eval_apply (ψ : Qubits 3) (y : Fin 3 → Bool) :
    ((PlacedGate.mk 2 Gate.cnot
      ⟨![0, 1], by intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩).eval ψ).ofLp y =
      ψ.ofLp (Function.update y 1 (y 1 ^^ y 0)) := by
  let A : Fin 2 ↪ Fin 3 :=
    ⟨![0, 1], by intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩
  let g : PlacedGate 3 := ⟨2, Gate.cnot, A⟩
  let f : (Fin 3 → Bool) → (Fin 3 → Bool) := fun z ↦ Function.update z 1 (z 1 ^^ z 0)
  have hf : Function.Involutive f := by
    intro z
    funext idx
    fin_cases idx <;> simp [f, Function.update]
  refine PlacedGate.eval_apply_of_involutive g hf (fun x ↦ ?_) ψ y
  let σ : Equiv.Perm (Fin 2 → Bool) :=
    (show Function.Involutive (fun u : Fin 2 → Bool ↦ Function.update u 1 (u 1 ^^ u 0)) by
      intro u; funext i; fin_cases i <;> simp [Function.update]).toPerm _
  have hg : g = PlacedGate.mk 2 (Gate.ofPerm σ) A := rfl
  rw [hg, PlacedGate.eval_ofPerm_ket]
  congr 1
  funext idx
  fin_cases idx
  · change (splitEquiv A).symm (σ (x ∘ A), (splitEquiv A x).2) (0 : Fin 3) = f x (0 : Fin 3)
    have hw0 := splitEquiv_symm_apply_wire A (σ (x ∘ A)) (splitEquiv A x).2 (0 : Fin 2)
    have hA0 : A 0 = 0 := rfl
    rw [hA0] at hw0
    rw [hw0]
    simp [σ, f]
    rfl
  · change (splitEquiv A).symm (σ (x ∘ A), (splitEquiv A x).2) (1 : Fin 3) = f x (1 : Fin 3)
    have hw1 := splitEquiv_symm_apply_wire A (σ (x ∘ A)) (splitEquiv A x).2 (1 : Fin 2)
    have hA1 : A 1 = 1 := rfl
    rw [hA1] at hw1
    rw [hw1]
    simp [σ, f, Function.update]
    rfl
  · change (splitEquiv A).symm (σ (x ∘ A), (splitEquiv A x).2) (2 : Fin 3) = f x (2 : Fin 3)
    have hnot : ¬∃ i : Fin 2, A i = (2 : Fin 3) := by
      rintro ⟨i, hi⟩
      fin_cases i <;> exact absurd hi (by decide)
    have hw2 := splitEquiv_symm_apply_of_not A (σ (x ∘ A)) (splitEquiv A x).2 (2 : Fin 3) hnot
    rw [hw2]
    simp [f]

private lemma entangledThreeQubitWitnessCircuit_run_apply (y : Fin 3 → Bool) :
    (entangledThreeQubitWitnessCircuit.run (fun _ ↦ false)).ofLp y =
      (if y 0 then (3 / 5 : ℂ) else (4 / 5 : ℂ)) *
      (if (y 1 ^^ y 0) then (3 / 5 : ℂ) else (4 / 5 : ℂ)) *
      (if y 2 then (3 / 5 : ℂ) else (4 / 5 : ℂ)) := by
  let g₀ : PlacedGate 3 :=
    ⟨1, pythagoreanRotationGate, ⟨fun _ ↦ 0, fun i j _ ↦ Subsingleton.elim i j⟩⟩
  let g₁ : PlacedGate 3 :=
    ⟨1, pythagoreanRotationGate, ⟨fun _ ↦ 1, fun i j _ ↦ Subsingleton.elim i j⟩⟩
  let g₂ : PlacedGate 3 :=
    ⟨1, pythagoreanRotationGate, ⟨fun _ ↦ 2, fun i j _ ↦ Subsingleton.elim i j⟩⟩
  have hrot_entry (b c : Bool) :
      (pythagoreanRotationGate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (fun _ ↦ b) (fun _ ↦ c) = pythagoreanGateMatrix b c := rfl
  have hg₀ : ∀ z : Fin 3 → Bool,
      (g₀.eval (ket (fun _ ↦ false))).ofLp z =
        (if z 0 then (3 / 5 : ℂ) else (4 / 5 : ℂ)) *
        (if z 1 then 0 else 1) * (if z 2 then 0 else 1) := by
    intro z
    rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
    by_cases hz : z 1 = false ∧ z 2 = false
    · have hall : ∀ j : Fin 3, (¬∃ i : Fin 1, g₀.wires i = j) →
          z j = (fun _ : Fin 3 ↦ false) j := by
        intro j hj
        fin_cases j
        · exact absurd ⟨0, rfl⟩ hj
        · exact hz.1
        · exact hz.2
      rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
      have hcomp_z : z ∘ g₀.wires = fun _ : Fin 1 ↦ z 0 := by funext i; fin_cases i; rfl
      have hcomp_0 : (fun _ : Fin 3 ↦ false) ∘ g₀.wires = fun _ : Fin 1 ↦ false := rfl
      rw [hcomp_z, hcomp_0, hrot_entry, hz.1, hz.2]
      cases z 0 <;> simp [pythagoreanGateMatrix]
    · have hnot : ¬∀ j : Fin 3, (¬∃ i : Fin 1, g₀.wires i = j) →
          z j = (fun _ : Fin 3 ↦ false) j := by
        intro hall
        apply hz
        refine ⟨hall 1 (by rintro ⟨i, hi⟩; fin_cases i; exact absurd hi (by decide)),
          hall 2 (by rintro ⟨i, hi⟩; fin_cases i; exact absurd hi (by decide))⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
      cases h1 : z 1
      · cases h2 : z 2
        · exact absurd ⟨h1, h2⟩ hz
        · simp
      · simp
  have hg₁ : ∀ z : Fin 3 → Bool,
      (g₁.eval (g₀.eval (ket (fun _ ↦ false)))).ofLp z =
        (if z 0 then (3 / 5 : ℂ) else (4 / 5 : ℂ)) *
        (if z 1 then (3 / 5 : ℂ) else (4 / 5 : ℂ)) *
        (if z 2 then 0 else 1) := by
    intro z
    rw [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct]
    have hsum : ∑ x : Fin 3 → Bool, (g₁.matrix : Matrix _ _ ℂ) z x *
        (g₀.eval (ket (fun _ ↦ false))).ofLp x =
        (g₁.matrix : Matrix _ _ ℂ) z (Function.update z 1 false) *
          (g₀.eval (ket (fun _ ↦ false))).ofLp (Function.update z 1 false) := by
      refine Finset.sum_eq_single (Function.update z 1 false) (fun x _ hx ↦ ?_)
        (fun hmem ↦ absurd (Finset.mem_univ _) hmem)
      rw [PlacedGate.matrix_apply]
      by_cases hall : ∀ j : Fin 3, (¬∃ i : Fin 1, g₁.wires i = j) → z j = x j
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
        have hx0 : x 0 = z 0 :=
          (hall 0 (by rintro ⟨i, hi⟩; fin_cases i; exact absurd hi (by decide))).symm
        have hx2 : x 2 = z 2 :=
          (hall 2 (by rintro ⟨i, hi⟩; fin_cases i; exact absurd hi (by decide))).symm
        cases hx1 : x 1
        · exfalso
          apply hx
          funext j
          fin_cases j <;> simp [Function.update, hx0, hx1, hx2]
        · rw [hg₀ x, hx1]
          simp
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hall), zero_mul]
    rw [hsum, PlacedGate.matrix_apply, hg₀]
    have hall : ∀ j : Fin 3, (¬∃ i : Fin 1, g₁.wires i = j) →
        z j = Function.update z 1 false j := by
      intro j hj
      fin_cases j
      · simp [Function.update]
      · exact absurd ⟨0, rfl⟩ hj
      · simp [Function.update]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
    have hcz : z ∘ g₁.wires = fun _ : Fin 1 ↦ z 1 := by funext i; fin_cases i; rfl
    have hcu : Function.update z 1 false ∘ g₁.wires = fun _ : Fin 1 ↦ false := by
      funext i; fin_cases i; rfl
    rw [hcz, hcu, hrot_entry]
    simp only [Function.update, Fin.isValue]
    cases z 0 <;> cases z 1 <;> cases z 2 <;> simp [pythagoreanGateMatrix] <;> norm_num
  have hg₂ : ∀ z : Fin 3 → Bool,
      (g₂.eval (g₁.eval (g₀.eval (ket (fun _ ↦ false))))).ofLp z =
        (if z 0 then (3 / 5 : ℂ) else (4 / 5 : ℂ)) *
        (if z 1 then (3 / 5 : ℂ) else (4 / 5 : ℂ)) *
        (if z 2 then (3 / 5 : ℂ) else (4 / 5 : ℂ)) := by
    intro z
    rw [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct]
    have hsum : ∑ x : Fin 3 → Bool, (g₂.matrix : Matrix _ _ ℂ) z x *
        (g₁.eval (g₀.eval (ket (fun _ ↦ false)))).ofLp x =
        (g₂.matrix : Matrix _ _ ℂ) z (Function.update z 2 false) *
          (g₁.eval (g₀.eval (ket (fun _ ↦ false)))).ofLp (Function.update z 2 false) := by
      refine Finset.sum_eq_single (Function.update z 2 false) (fun x _ hx ↦ ?_)
        (fun hmem ↦ absurd (Finset.mem_univ _) hmem)
      rw [PlacedGate.matrix_apply]
      by_cases hall : ∀ j : Fin 3, (¬∃ i : Fin 1, g₂.wires i = j) → z j = x j
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
        have hx0 : x 0 = z 0 :=
          (hall 0 (by rintro ⟨i, hi⟩; fin_cases i; exact absurd hi (by decide))).symm
        have hx1 : x 1 = z 1 :=
          (hall 1 (by rintro ⟨i, hi⟩; fin_cases i; exact absurd hi (by decide))).symm
        cases hx2 : x 2
        · exfalso
          apply hx
          funext j
          fin_cases j <;> simp [Function.update, hx0, hx1, hx2]
        · rw [hg₁ x, hx2]
          simp
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hall), zero_mul]
    rw [hsum, PlacedGate.matrix_apply, hg₁]
    have hall : ∀ j : Fin 3, (¬∃ i : Fin 1, g₂.wires i = j) →
        z j = Function.update z 2 false j := by
      intro j hj
      fin_cases j
      · simp [Function.update]
      · simp [Function.update]
      · exact absurd ⟨0, rfl⟩ hj
    rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
    have hcz : z ∘ g₂.wires = fun _ : Fin 1 ↦ z 2 := by funext i; fin_cases i; rfl
    have hcu : Function.update z 2 false ∘ g₂.wires = fun _ : Fin 1 ↦ false := by
      funext i; fin_cases i; rfl
    rw [hcz, hcu, hrot_entry]
    simp only [Function.update, Fin.isValue]
    cases z 0 <;> cases z 1 <;> cases z 2 <;> simp [pythagoreanGateMatrix] <;> norm_num
  simp only [entangledThreeQubitWitnessCircuit, Circuit.run, Circuit.eval_cons, Circuit.eval_nil]
  rw [cnot01_eval_apply _ y, hg₂]
  simp [Function.update]

private lemma entangledThreeQubitWitnessCircuit_measure_toReal (y : Fin 3 → Bool) :
    (entangledThreeQubitWitnessCircuit.measure (fun _ ↦ false) y).toReal =
      (if y 0 then (3 / 5 : ℝ) else (4 / 5 : ℝ)) ^ 2 *
      (if (y 1 ^^ y 0) then (3 / 5 : ℝ) else (4 / 5 : ℝ)) ^ 2 *
      (if y 2 then (3 / 5 : ℝ) else (4 / 5 : ℝ)) ^ 2 := by
  rw [Circuit.measure_apply, entangledThreeQubitWitnessCircuit_run_apply]
  have hcast :
      (if y 0 then (3 / 5 : ℂ) else (4 / 5 : ℂ)) *
        (if (y 1 ^^ y 0) then (3 / 5 : ℂ) else (4 / 5 : ℂ)) *
        (if y 2 then (3 / 5 : ℂ) else (4 / 5 : ℂ)) =
      (((if y 0 then (3 / 5 : ℝ) else (4 / 5 : ℝ)) *
        (if (y 1 ^^ y 0) then (3 / 5 : ℝ) else (4 / 5 : ℝ)) *
        (if y 2 then (3 / 5 : ℝ) else (4 / 5 : ℝ)) : ℝ) : ℂ) := by
    cases y 0 <;> cases y 1 <;> cases y 2 <;> simp
  rw [hcast, Complex.norm_real]
  have hnn : 0 ≤ (if y 0 then (3 / 5 : ℝ) else (4 / 5 : ℝ)) *
      (if (y 1 ^^ y 0) then (3 / 5 : ℝ) else (4 / 5 : ℝ)) *
      (if y 2 then (3 / 5 : ℝ) else (4 / 5 : ℝ)) := by
    cases y 0 <;> cases y 1 <;> cases y 2 <;> norm_num
  rw [Real.norm_of_nonneg hnn, ENNReal.toReal_ofReal (sq_nonneg _)]
  ring

/-- **Joint Non-Vacuity Theorem for Quantum-Circuit XEB and MLE (`main.tex:915, 922, 944`)**:
there exists an explicit entangled $3$-qubit circuit `C : Circuit 3` (`8` basis bitstrings, all
with strictly positive Born probabilities) and three $2$-shot bitstring samples `ysNeg`, `ysHigh`,
and `ysMid` such that simultaneously:
1. every bitstring `y : Fin 3 → Bool` has `(C.measure (fun _ ↦ false) y).toReal > 0`,
2. `circuitXEBSample C (fun _ ↦ false) ysNeg < 0` and no `[0, 1]` MLE score root exists for
   `ysNeg`,
3. `1 < circuitXEBSample C (fun _ ↦ false) ysHigh` and no `[0, 1]` MLE score root exists for
   `ysHigh`, and
4. `circuitXEBSample C (fun _ ↦ false) ysMid ∈ [0, 1]` and a unique `[0, 1]` MLE score root
   exists for `ysMid`. -/
theorem nonvacuity_entangled_circuit_xeb_and_mle :
    ∃ (C : Circuit 3) (ysNeg ysHigh ysMid : Fin 2 → (Fin 3 → Bool)),
      (∀ y : Fin 3 → Bool, 0 < (C.measure (fun _ ↦ false) y).toReal) ∧
      (circuitXEBSample C (fun _ ↦ false) ysNeg < 0 ∧
        ¬∃ φ ∈ Set.Icc (0 : ℝ) 1, circuitMLEScore C (fun _ ↦ false) ysNeg φ = 0) ∧
      (1 < circuitXEBSample C (fun _ ↦ false) ysHigh ∧
        ¬∃ φ ∈ Set.Icc (0 : ℝ) 1, circuitMLEScore C (fun _ ↦ false) ysHigh φ = 0) ∧
      (circuitXEBSample C (fun _ ↦ false) ysMid ∈ Set.Icc (0 : ℝ) 1 ∧
        ∃! φ : ℝ, φ ∈ Set.Icc (0 : ℝ) 1 ∧ circuitMLEScore C (fun _ ↦ false) ysMid φ = 0) := by
  let x₀ : Fin 3 → Bool := fun _ ↦ false
  let yHigh : Fin 3 → Bool := ![false, false, false]
  let yLow : Fin 3 → Bool := ![true, false, true]
  let ysNeg : Fin 2 → (Fin 3 → Bool) := ![yLow, yLow]
  let ysHigh : Fin 2 → (Fin 3 → Bool) := ![yHigh, yHigh]
  let ysMid : Fin 2 → (Fin 3 → Bool) := ![yHigh, yLow]
  have hall_pos : ∀ y : Fin 3 → Bool,
      0 < (entangledThreeQubitWitnessCircuit.measure x₀ y).toReal := by
    intro y
    rw [entangledThreeQubitWitnessCircuit_measure_toReal]
    cases y 0 <;> cases y 1 <;> cases y 2 <;> norm_num
  have hpHigh :
      (entangledThreeQubitWitnessCircuit.measure x₀ yHigh).toReal = 4096 / 15625 := by
    rw [entangledThreeQubitWitnessCircuit_measure_toReal]
    simp only [yHigh, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hpLow :
      (entangledThreeQubitWitnessCircuit.measure x₀ yLow).toReal = 729 / 15625 := by
    rw [entangledThreeQubitWitnessCircuit_measure_toReal]
    simp only [yLow, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    norm_num
  have hcard : (Fintype.card (Fin 3 → Bool) : ℝ) = 8 := by
    simp [Fintype.card_pi, Fintype.card_bool]
  have hxebNeg : circuitXEBSample entangledThreeQubitWitnessCircuit x₀ ysNeg < 0 := by
    change Statistics.linearCrossEntropySample _ ysNeg < 0
    rw [Statistics.linearCrossEntropySample_eq_card_mul_mean_sub_one _ (by decide) ysNeg,
      Fin.sum_univ_two, hcard]
    simp only [ysNeg, Matrix.cons_val_zero, Matrix.cons_val_one, hpLow, Nat.cast_ofNat]
    norm_num
  have hxebHigh : 1 < circuitXEBSample entangledThreeQubitWitnessCircuit x₀ ysHigh := by
    change 1 < Statistics.linearCrossEntropySample _ ysHigh
    rw [Statistics.linearCrossEntropySample_eq_card_mul_mean_sub_one _ (by decide) ysHigh,
      Fin.sum_univ_two, hcard]
    simp only [ysHigh, Matrix.cons_val_zero, Matrix.cons_val_one, hpHigh, Nat.cast_ofNat]
    norm_num
  have hinvHigh :
      (∑ i : Fin 2, 1 / ((2 ^ 3 : ℝ) *
        (entangledThreeQubitWitnessCircuit.measure x₀ (ysHigh i)).toReal)) < (2 : ℝ) := by
    rw [Fin.sum_univ_two]
    simp only [ysHigh, Matrix.cons_val_zero, Matrix.cons_val_one, hpHigh]
    norm_num
  have hxebMid :
      circuitXEBSample entangledThreeQubitWitnessCircuit x₀ ysMid ∈ Set.Icc (0 : ℝ) 1 := by
    change Statistics.linearCrossEntropySample _ ysMid ∈ Set.Icc (0 : ℝ) 1
    rw [Statistics.linearCrossEntropySample_eq_card_mul_mean_sub_one _ (by decide) ysMid,
      Fin.sum_univ_two, hcard]
    simp only [ysMid, Matrix.cons_val_zero, Matrix.cons_val_one, hpHigh, hpLow, Nat.cast_ofNat,
      Set.mem_Icc]
    norm_num
  have hneMid : ∃ i : Fin 2,
      circuitXEBScore entangledThreeQubitWitnessCircuit x₀ (ysMid i) ≠ 0 := by
    refine ⟨0, ?_⟩
    rw [Ne, Statistics.linearCrossEntropyScore_eq_zero_iff, hcard]
    simp only [ysMid, Matrix.cons_val_zero, hpHigh]
    norm_num
  have hinvMid :
      (2 : ℝ) ≤ ∑ i : Fin 2, 1 / ((2 ^ 3 : ℝ) *
        (entangledThreeQubitWitnessCircuit.measure x₀ (ysMid i)).toReal) := by
    rw [Fin.sum_univ_two]
    simp only [ysMid, Matrix.cons_val_zero, Matrix.cons_val_one, hpHigh, hpLow]
    norm_num
  refine ⟨entangledThreeQubitWitnessCircuit, ysNeg, ysHigh, ysMid, hall_pos, ?_, ?_, ?_⟩
  · exact ⟨hxebNeg, circuitMLE_no_root_of_xeb_neg _ x₀ (by decide) ysNeg
      (fun i ↦ hall_pos (ysNeg i)) hxebNeg⟩
  · exact ⟨hxebHigh, circuitMLE_no_root_of_inv_sum_lt _ x₀ ysHigh
      (fun i ↦ hall_pos (ysHigh i)) hinvHigh⟩
  · refine ⟨hxebMid, (circuitMLE_existsUnique_iff _ x₀ (by decide) ysMid
      (fun i ↦ hall_pos (ysMid i)) hneMid).mpr ⟨hxebMid.1, hinvMid⟩⟩

end Papers.arxiv_2512_10722
