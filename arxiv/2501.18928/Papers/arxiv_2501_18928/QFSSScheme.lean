module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex B. Grilo, Ramis Movassagh, "Quantum
   function secret sharing", arXiv:2501.18928, https://arxiv.org/abs/2501.18928. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Negligible.Basic
public import Papers.arxiv_2501_18928.Defs
public import Papers.arxiv_2501_18928.DenomTail
public import Papers.arxiv_2501_18928.LagrangeExtrapolation
public import Papers.arxiv_2501_18928.ProductTVD

import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import CslibFrontier.Foundations.Quantum.Measurement
import CslibFrontier.Probability.Concentration
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Cayley-Path QFSS Scheme: Lemma 1, Lemma 2, Theorem 1, Remark 1 (`arXiv:2501.18928`)

This module formalizes Section 3 and Remark 1 of Alex B. Grilo and Ramis Movassagh,
*"Quantum function secret sharing"* (`arXiv:2501.18928`):

* `algo3_raw_interpolation_counterexample`: Case-1 counterexample showing that raw unrescaled
  Lagrange interpolation (`cayleyRecRaw`, Algorithm 3) fails even with zero measurement noise on
  a 1-qubit, 1-gate circuit with `C = I`, `h = σ_x`, `|ψ⟩ = |0⟩`, `P = |0⟩⟨0|` — both at
  `p = m = 1` (error `≥ 3 / 4` for all `0 < Δ ≤ 1 / 4`) and at `p = polyDegree A + 1 = 5` with
  `Δ = 1 / 10` (error `> 1 / 5`).
* `bernoulliAvgPMF_hoeffding`: Hoeffding concentration for Algorithm 2 (`bernoulliAvgPMF`),
  derived directly from `Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul`.
* `indQFSSAdvantage_le_half_statDist`: general statistical-distance bound on the `IndQFSS`
  distinguishing advantage for arbitrary unbounded adversaries.
* `lemma1_correctness` (**Lemma 1**, `lem:correctness`, `main.tex:465-487`): correctness of the
  denominator-rescaled Cayley QFSS scheme (`cayleyRec`, `p ≥ d + 1`), controlling denominator
  amplification via the Haar tail bound `haarMeasure_cayleyDenom_ge_le`.
* `lemma2_security` (**Lemma 2**, `lem:security`, `main.tex:490-502`): 1-party statistical
  security against all unbounded adversaries via Proposition 2 (`prop2_statistical_distance`).
* `theorem1_one_secret_sharing` (**Theorem 1**, `thm:one-secret-sharing`, `main.tex:456-460`):
  assembling Lemma 1 and Lemma 2 into `QFSSScheme.IsStatQFSS S 1 η`.
* `remark1_density_matrix_extrapolation` (**Remark 1**, `main.tex:235-237`): density-matrix
  Cayley extrapolation error bound for `densityOutputProb`.
-/

public section

open scoped NNReal ENNReal BigOperators Matrix
open MeasureTheory

namespace Papers.arxiv_2501_18928

/-! ### Case-1 Counterexample to Raw Unrescaled Algorithm 3 (`main.tex:441-460`) -/

section Algo3Counterexample

/-- Single-qubit Pauli-X matrix indexed by `Fin 1 → Bool`. -/
private def pauliX1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  Matrix.of fun a b ↦ if a 0 = b 0 then 0 else 1

private theorem isHermitian_pauliX1 : pauliX1.IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, pauliX1, Matrix.of_apply]
  by_cases h : a 0 = b 0 <;> simp [h, eq_comm]

private theorem pauliX1_sq : pauliX1 * pauliX1 = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hcard : (Finset.univ : Finset (Fin 1 → Bool)) =
      {fun _ ↦ false, fun _ ↦ true} := by
    ext f
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases hf : f 0
    · left; ext i; fin_cases i; exact hf
    · right; ext i; fin_cases i; exact hf
  have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := by
    intro h; exact Bool.false_ne_true (congrFun h 0)
  rw [hcard, Finset.sum_pair hne]
  have ha : a = (fun _ ↦ false) ∨ a = (fun _ ↦ true) := by
    cases h : a 0 <;> [left; right] <;> (ext i; fin_cases i; exact h)
  have hb : b = (fun _ ↦ false) ∨ b = (fun _ ↦ true) := by
    cases h : b 0 <;> [left; right] <;> (ext i; fin_cases i; exact h)
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [pauliX1, hne, hne.symm]

private theorem cayley_smul_pauliX1 (θ : ℝ) :
    Matrix.cayley ((θ : ℂ) • pauliX1) =
      (((1 - θ ^ 2) / (1 + θ ^ 2) : ℝ) : ℂ) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) +
        (((2 * θ / (1 + θ ^ 2) : ℝ) : ℂ) * Complex.I) • pauliX1 := by
  have hpos : (0 : ℝ) < 1 + θ ^ 2 := by positivity
  have hne : ((1 + θ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hinv : (1 - Complex.I • ((θ : ℂ) • pauliX1))⁻¹ =
      ((1 + θ ^ 2 : ℝ) : ℂ)⁻¹ • (1 + Complex.I • ((θ : ℂ) • pauliX1)) := by
    apply Matrix.inv_eq_right_inv
    have hsmul1 : (1 - Complex.I • (θ : ℂ) • pauliX1) * (1 + Complex.I • (θ : ℂ) • pauliX1) =
        ((1 + θ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
      simp only [sub_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        pauliX1_sq]
      ext a b
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow]
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      split_ifs
      · linear_combination -(θ : ℂ) ^ 2 * hI
      · ring
    rw [Matrix.mul_smul, hsmul1, smul_smul, inv_mul_cancel₀ hne, one_smul]
  rw [Matrix.cayley_def, hinv]
  simp only [Matrix.mul_smul, add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, smul_smul,
    pauliX1_sq]
  ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hne' : (1 : ℂ) + (θ : ℂ) ^ 2 ≠ 0 := by simpa using hne
  split_ifs
  · field_simp [hne']; linear_combination (θ : ℂ) ^ 2 * hI
  · field_simp [hne']; ring

/-- **Case-1 counterexample to raw unrescaled Algorithm 3 / Theorem 1 (`main.tex:441-460`)**:
on a 1-qubit, 1-gate circuit `C = I` with seed `H = f(σ_x)` (`det(1 + H) ≠ 0`), input `|0⟩`, and
projector `|0⟩⟨0|`, the exact Cayley-path output probability is `p(θ) = ((1 - θ²) / (1 + θ²))²`
with `p(0) = 1`. Even with zero measurement noise (`y_i = p(θ_i)`):
1. At `p = m = 1` (allowed by Theorem 1's `p ≥ m`), raw interpolation has error `≥ 3/4` for every
   `0 < Δ ≤ 1/4`.
2. Even at `p = polyDegree A + 1 = 5` with `Δ = 1 / 10`, raw unrescaled interpolation has error
   `> 1 / 5`. -/
theorem algo3_raw_interpolation_counterexample :
    ∃ (A : CircuitArchitecture 1 1) (C H : ArchCircuit A)
      (ψ : Cslib.Quantum.Qubits 1) (P : Submodule ℂ (Cslib.Quantum.Qubits 1)),
      ‖ψ‖ = 1 ∧
      (∀ k, IsUnit (1 + (H k).val).det) ∧
      ArchCircuit.polyDegree A = 4 ∧
      outputProb C.toCircuit ψ P = 1 ∧
      (∀ θ : ℝ, outputProb (C.cayleyPath H θ).toCircuit ψ P =
        ((1 - θ ^ 2) / (1 + θ ^ 2)) ^ 2) ∧
      (∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 / 4 →
        3 / 4 ≤ |cayleyRecRaw 1 Δ (fun i ↦
          outputProb (C.cayleyPath H (cayleyNode Δ i.1)).toCircuit ψ P) -
          outputProb C.toCircuit ψ P|) ∧
      (1 / 5 < |cayleyRecRaw 5 (1 / 10) (fun i ↦
        outputProb (C.cayleyPath H (cayleyNode (1 / 10) i.1)).toCircuit ψ P) -
        outputProb C.toCircuit ψ P|) := by
  let A : CircuitArchitecture 1 1 := fun _ ↦
    { arity := 1
      wires := ⟨fun _ ↦ 0, fun i j _ ↦ Subsingleton.elim i j⟩ }
  let C : ArchCircuit A := fun _ ↦ 1
  let H : ArchCircuit A := fun _ ↦ cayleyUnitary isHermitian_pauliX1
  let x0 : Fin 1 → Bool := fun _ ↦ false
  let ψ : Cslib.Quantum.Qubits 1 := Cslib.Quantum.ket x0
  let P : Submodule ℂ (Cslib.Quantum.Qubits 1) := Submodule.span ℂ {ψ}
  have hψ_norm : ‖ψ‖ = 1 := by
    simp [ψ, Cslib.Quantum.ket, PiLp.norm_single]
  have hdet : ∀ k : Fin 1, IsUnit (1 + (H k).val).det := fun k ↦ by
    simpa [H, coe_cayleyUnitary] using isUnit_det_one_add_cayley isHermitian_pauliX1
  have hdeg : ArchCircuit.polyDegree A = 4 := by
    simp [ArchCircuit.polyDegree_eq_two_mul_sum, A]
  have hprob : ∀ θ : ℝ, outputProb (C.cayleyPath H θ).toCircuit ψ P =
      ((1 - θ ^ 2) / (1 + θ ^ 2)) ^ 2 := by
    intro θ
    have hU : ((C.cayleyPath H θ).unitary : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
        Matrix.cayley ((θ : ℂ) • pauliX1) := by
      rw [ArchCircuit.unitary_eq_matrix, ArchCircuit.toCircuit_eq_ofFn]
      have hlist : List.ofFn (fun k : Fin 1 ↦
          ({ arity := (A k).arity
             gate := (C.cayleyPath H θ) k
             wires := (A k).wires } : Cslib.Quantum.PlacedGate 1)) =
          [{ arity := 1
             gate := (C.cayleyPath H θ) 0
             wires := (A 0).wires }] := by
        simp [List.ofFn_succ, A]
      rw [hlist, Cslib.Quantum.Circuit.matrix_cons, Cslib.Quantum.Circuit.matrix_nil, one_mul]
      have hgate0 : ((C.cayleyPath H θ) 0 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
          Matrix.cayley ((θ : ℂ) • pauliX1) := by
        rw [ArchCircuit.cayleyPath_apply, cayleyGatePath_eq]
        change ((1 * cayleyPullback θ (H 0) :
          Matrix.unitaryGroup (Fin 1 → Bool) ℂ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = _
        rw [one_mul, cayleyPullback_of_isUnit θ (H 0) (hdet 0)]
        simp [H, coe_cayleyUnitary, invCayley_cayley isHermitian_pauliX1]
      ext a b
      change (Cslib.Quantum.place (A 0).wires (C.cayleyPath H θ 0) :
        Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) a b = _
      rw [Cslib.Quantum.place_apply]
      have hcond : ∀ (j : Fin 1), (¬∃ i : Fin 1, (A 0).wires i = j) → a j = b j := fun j hj ↦
        absurd ⟨0, Subsingleton.elim _ _⟩ hj
      split_ifs with h
      · have ha : a ∘ (A 0).wires = a := by ext i; fin_cases i; rfl
        have hb : b ∘ (A 0).wires = b := by ext i; fin_cases i; rfl
        rw [ha, hb, hgate0]
      · exact absurd hcond h
    have hproj_norm : ∀ v : Cslib.Quantum.Qubits 1,
        ‖P.starProjection v‖ ^ 2 = ‖v.ofLp x0‖ ^ 2 := by
      intro v
      have hinner : inner ℂ ψ v = v.ofLp x0 := by
        simp [ψ, Cslib.Quantum.ket, EuclideanSpace.inner_single_left]
      have hstar : P.starProjection v = (inner ℂ ψ v) • ψ := by
        have horth : v - (inner ℂ ψ v) • ψ ∈ Pᗮ := by
          rw [Submodule.mem_orthogonal]
          intro u hu
          rw [Submodule.mem_span_singleton] at hu
          obtain ⟨c, rfl⟩ := hu
          rw [inner_sub_right, inner_smul_left, inner_smul_right, inner_smul_left,
            inner_self_eq_norm_sq_to_K, hψ_norm]
          simp [mul_comm]
        have hmem : (inner ℂ ψ v) • ψ ∈ P :=
          Submodule.smul_mem P _ (Submodule.subset_span (Set.mem_singleton ψ))
        exact Submodule.eq_starProjection_of_mem_orthogonal hmem horth
      rw [hstar, norm_smul, hψ_norm, mul_one, hinner]
    rw [outputProb_eq_norm_sq, hproj_norm]
    have heval : ((C.cayleyPath H θ).toCircuit.eval ψ).ofLp x0 =
        ((C.cayleyPath H θ).unitary : Matrix _ _ ℂ) x0 x0 := by
      rw [ArchCircuit.unitary_eq_matrix]
      simp [Cslib.Quantum.Circuit.eval, ψ, Cslib.Quantum.ket, Matrix.mulVec, dotProduct]
    rw [heval, hU, cayley_smul_pauliX1]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, pauliX1, Matrix.of_apply,
      ↓reduceIte, smul_eq_mul, mul_one, mul_zero, add_zero, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  have hprob0 : outputProb C.toCircuit ψ P = 1 := by
    have h0 := hprob 0
    rw [ArchCircuit.cayleyPath_zero C H hdet] at h0
    simpa using h0
  refine ⟨A, C, H, ψ, P, hψ_norm, hdet, hdeg, hprob0, hprob, ?_, ?_⟩
  · intro Δ hΔ0 hΔ4
    simp_rw [hprob, hprob0]
    rw [cayleyRecRaw_eq_eval]
    have hdeg0 : (Lagrange.interpolate Finset.univ
        (fun i : Fin 1 ↦ cayleyNode Δ i.1)
        (fun i : Fin 1 ↦ ((1 - cayleyNode Δ i.1 ^ 2) / (1 + cayleyNode Δ i.1 ^ 2)) ^ 2)).eval 0 =
        ((1 - (1 - Δ) ^ 2) / (1 + (1 - Δ) ^ 2)) ^ 2 := by
      simp [Lagrange.interpolate, Finset.univ_unique, Lagrange.basis, cayleyNode_eq]
    rw [hdeg0]
    have hnum_nonneg : 0 ≤ 1 - (1 - Δ) ^ 2 := by nlinarith
    have hden_ge : 1 ≤ 1 + (1 - Δ) ^ 2 := by nlinarith
    have hratio : (1 - (1 - Δ) ^ 2) / (1 + (1 - Δ) ^ 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hsq_le : ((1 - (1 - Δ) ^ 2) / (1 + (1 - Δ) ^ 2)) ^ 2 ≤ 1 / 4 := by
      have h0 : 0 ≤ (1 - (1 - Δ) ^ 2) / (1 + (1 - Δ) ^ 2) := div_nonneg hnum_nonneg (by linarith)
      nlinarith
    rw [abs_of_nonpos (by linarith)]
    linarith
  · simp_rw [hprob, hprob0]
    rw [cayleyRecRaw_eq_eval, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Lagrange.eval_basis, cayleyNode_eq,
      Fin.sum_univ_five]
    -- Compute the exact rational value of the degree-4 Lagrange interpolant at `0`.
    have hL : ∀ i : Fin 5,
        (∏ j ∈ Finset.univ.erase i,
          (0 - (1 - ((j.1 + 1 : ℕ) : ℝ) * (1 / 10))) /
            ((1 - ((i.1 + 1 : ℕ) : ℝ) * (1 / 10)) -
              (1 - ((j.1 + 1 : ℕ) : ℝ) * (1 / 10)))) =
        match i with
        | ⟨0, _⟩ => 70
        | ⟨1, _⟩ => -315
        | ⟨2, _⟩ => 540
        | ⟨3, _⟩ => -420
        | ⟨4, _⟩ => 126 := by
      intro i
      fin_cases i
      · dsimp only
        rw [show (Finset.univ.erase (⟨0, by decide⟩ : Fin 5)) = {1, 2, 3, 4} by decide]; norm_num
      · dsimp only
        rw [show (Finset.univ.erase (⟨1, by decide⟩ : Fin 5)) = {0, 2, 3, 4} by decide]; norm_num
      · dsimp only
        rw [show (Finset.univ.erase (⟨2, by decide⟩ : Fin 5)) = {0, 1, 3, 4} by decide]; norm_num
      · dsimp only
        rw [show (Finset.univ.erase (⟨3, by decide⟩ : Fin 5)) = {0, 1, 2, 4} by decide]; norm_num
      · dsimp only
        rw [show (Finset.univ.erase (⟨4, by decide⟩ : Fin 5)) = {0, 1, 2, 3} by decide]; norm_num
    have hL0 := hL 0; have hL1 := hL 1; have hL2 := hL 2; have hL3 := hL 3; have hL4 := hL 4
    dsimp only at hL0 hL1 hL2 hL3 hL4
    rw [hL0, hL1, hL2, hL3, hL4]
    norm_num

end Algo3Counterexample

/-! ### Hoeffding Concentration for Algorithm 2 and Adversary Advantage Bound -/

section Helpers

/-- **Hoeffding's inequality for Algorithm 2 (`eq:bound-approximation`, `main.tex:474`)**:
for any `ℓ ≥ 1`, `q ∈ [0, 1]`, and `ε ≥ 0`, the empirical average `bernoulliAvgPMF ℓ q` deviates
from `q` by at least `ε` with probability at most `2 * exp (-2 * ℓ * ε²)`. -/
theorem bernoulliAvgPMF_hoeffding {ℓ : ℕ} (hℓ : 0 < ℓ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (bernoulliAvgPMF ℓ q hq0 hq1).toMeasure.real {y : ℝ | ε ≤ |y - q|} ≤
      2 * Real.exp (-2 * (ℓ : ℝ) * ε ^ 2) := by
  let p : Fin ℓ → PMF Bool := fun _ ↦ bernoulliPMF q hq0 hq1
  let score : Fin ℓ → Bool → ℝ := fun _ b ↦ if b then 1 else 0
  have hscore : ∀ (i : Fin ℓ) (a : Bool), a ∈ (p i).support → score i a ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ a _; cases a <;> simp [score]
  have hhoeff := Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul p score hscore hε
  simp only [Fintype.card_fin] at hhoeff
  have hmean : ∑ i : Fin ℓ, ∑ a : Bool, (p i a).toReal * score i a = (ℓ : ℝ) * q := by
    have heach : ∀ i : Fin ℓ, ∑ a : Bool, (p i a).toReal * score i a = q := fun i ↦ by
      rw [Fintype.sum_bool]
      simp [p, score, bernoulliPMF_true, bernoulliPMF_false, ENNReal.toReal_ofReal hq0]
    simp_rw [heach]
    simp
  rw [hmean] at hhoeff
  have hmeas_set : MeasurableSet {y : ℝ | ε ≤ |y - q|} :=
    (isClosed_le continuous_const ((continuous_id.sub continuous_const).abs)).measurableSet
  have havg_eq : (bernoulliAvgPMF ℓ q hq0 hq1).toMeasure {y : ℝ | ε ≤ |y - q|} =
      (Cslib.Probability.PMF.pi p).toOuterMeasure
        {ω | (ℓ : ℝ) * ε ≤ |(∑ j : Fin ℓ, score j (ω j)) - (ℓ : ℝ) * q|} := by
    rw [bernoulliAvgPMF_eq_map,
      PMF.toMeasure_map_apply _ _ _ (measurable_of_finite _) hmeas_set,
      PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (measurable_of_finite _ hmeas_set)]
    congr 1
    ext ω
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, score]
    have hdiv : (∑ j : Fin ℓ, if ω j then (1 : ℝ) else 0) / (ℓ : ℝ) - q =
        ((∑ j : Fin ℓ, if ω j then (1 : ℝ) else 0) - (ℓ : ℝ) * q) / (ℓ : ℝ) := by
      field_simp
    rw [hdiv, abs_div, abs_of_pos hℓ_pos, le_div_iff₀ hℓ_pos, mul_comm]
  rw [Measure.real, havg_eq]
  exact hhoeff

/-- **Adversary advantage vs. statistical distance**: for any QFSS scheme `S`, corrupted set `T`,
and arbitrary unbounded adversary `adv`,
`indQFSSAdvantage S lam T adv ≤ (1 / 2) * statDist (shareView c0) (shareView c1)`. -/
theorem indQFSSAdvantage_le_half_statDist (S : QFSSScheme) (lam : ℕ)
    (T : Finset (Fin (S.parties lam))) (adv : S.Adversary lam T) :
    (S.indQFSSAdvantage lam T adv : ℝ) ≤
      (1 / 2) * statDist (S.shareView lam T adv.c0) (S.shareView lam T adv.c1) := by
  have hmeas_proj : Measurable (fun p : S.State lam × (∀ i : Fin (S.parties lam), S.Share lam i) ↦
      fun i : T ↦ p.2 i.1) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.1).comp measurable_snd
  have _ : IsProbabilityMeasure (S.shareView lam T adv.c0) := by
    rw [QFSSScheme.shareView_eq_map]
    exact ⟨by rw [Measure.map_apply hmeas_proj MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure (S.shareView lam T adv.c1) := by
    rw [QFSSScheme.shareView_eq_map]
    exact ⟨by rw [Measure.map_apply hmeas_proj MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rw [QFSSScheme.coe_indQFSSAdvantage, QFSSScheme.indQFSSWinProb_eq]
  have hdiff : (1 / 2 : ℝ) * (∫ v, adv.acceptProb v ∂(S.shareView lam T adv.c0)) +
      (1 / 2 : ℝ) * (1 - ∫ v, adv.acceptProb v ∂(S.shareView lam T adv.c1)) - 1 / 2 =
      (1 / 2 : ℝ) * ((∫ v, adv.acceptProb v ∂(S.shareView lam T adv.c0)) -
        (∫ v, adv.acceptProb v ∂(S.shareView lam T adv.c1))) := by ring
  rw [hdiff, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  gcongr
  exact abs_integral_sub_integral_le_statDist
    (S.shareView lam T adv.c0) (S.shareView lam T adv.c1)
    adv.measurable_acceptProb (fun v ↦ (adv.acceptProb_mem_Icc v).1)
    (fun v ↦ (adv.acceptProb_mem_Icc v).2)

/-- Scaling a negligible function by a nonnegative constant preserves negligibility. -/
theorem negligible_const_mul {c : ℝ≥0} {ε : ℕ → ℝ≥0} (hε : Cslib.Crypto.Negligible ε) :
    Cslib.Crypto.Negligible (fun lam ↦ c * ε lam) := by
  have hle : ∀ lam, c * ε lam ≤ ((Nat.ceil (c : ℝ) : ℕ) : ℝ≥0) * ε lam := fun lam ↦ by
    gcongr
    exact_mod_cast Nat.le_ceil (c : ℝ)
  refine Cslib.Crypto.negligible_of_le (hε.polynomiallyBounded_mul (p := fun _ ↦ Nat.ceil (c : ℝ))
    ⟨1, Filter.eventually_atTop.mpr ⟨Nat.ceil (c : ℝ), fun n hn ↦ by simpa using hn⟩⟩) hle

private theorem lagrange_interpolate_step_grid_sub {d : ℕ} {Δ ε : ℝ}
    (hΔ : 0 < Δ) (hΔ_ub : ((d + 1 : ℕ) : ℝ) * Δ ≤ 1)
    (Q : Polynomial ℝ) (hQdeg : Q.natDegree ≤ d) (vals : Fin (d + 1) → ℝ)
    (herr : ∀ i : Fin (d + 1), |vals i - Q.eval (cayleyNode Δ i.1)| ≤ ε) :
    |(Lagrange.interpolate Finset.univ (fun i : Fin (d + 1) ↦ cayleyNode Δ i.1) vals).eval 0 -
      Q.eval 0| ≤
      ε * (2 : ℝ) ^ d / ((d.factorial : ℝ) * Δ ^ d) := by
  let nodes : Fin (d + 1) → ℝ := fun i ↦ cayleyNode Δ i.1
  have hinj : Set.InjOn nodes ((Finset.univ : Finset (Fin (d + 1))) : Set (Fin (d + 1))) := by
    intro i _ j _ hij
    simp only [nodes, cayleyNode_eq] at hij
    have : ((i.1 + 1 : ℕ) : ℝ) = ((j.1 + 1 : ℕ) : ℝ) :=
      mul_right_cancel₀ hΔ.ne' (by linarith)
    have hnat : i.1 + 1 = j.1 + 1 := Nat.cast_injective this
    exact Fin.ext (by omega)
  let L := Lagrange.interpolate Finset.univ nodes vals
  let e : Polynomial ℝ := L - Q
  have hLdeg : L.natDegree ≤ d := by
    have hlt := Lagrange.degree_interpolate_lt (r := vals) (s := Finset.univ) (v := nodes) hinj
    rcases eq_or_ne L 0 with h0 | hne
    · simp [h0]
    · have hcard : (Finset.univ : Finset (Fin (d + 1))).card = d + 1 := Finset.card_fin _
      rw [hcard, Polynomial.degree_eq_natDegree hne] at hlt
      exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hlt)
  have hedeg : e.natDegree ≤ d := (Polynomial.natDegree_sub_le L Q).trans (max_le hLdeg hQdeg)
  have heval : ∀ i : Fin (d + 1), |e.eval (cayleyNode Δ i.1)| ≤ ε := by
    intro i
    rw [Polynomial.eval_sub, Lagrange.eval_interpolate_at_node vals hinj (Finset.mem_univ i)]
    exact herr i
  have hbound := lagrange_extrapolation_step_grid e hedeg hΔ hΔ_ub heval
  rw [Polynomial.eval_sub] at hbound
  change |L.eval 0 - Q.eval 0| ≤ _
  simpa [mul_div_assoc] using hbound

end Helpers

/-! ### Lemma 1 (Correctness), Lemma 2 (Security), Theorem 1, and Remark 1 -/

section MainSchemeTheorems

/-- **Lemma 1 (`lem:correctness`, `main.tex:465-487`, denominator-rescaled repair)**:
for an architecture family `A lam` of bounded gate arity `≤ r` with
`p lam ≥ polyDegree (A lam) + 1`, step size `Δ lam > 0` satisfying `(d lam + 1) * Δ lam ≤ 1`,
accuracy `η > 0`, denominator cutoff `B lam ≥ 1`, and measurement count `ℓ lam ≥ 1` whose
denominator-tail probability and Hoeffding union bound are both negligible, the Cayley-path QFSS
scheme `cayleyQFSSScheme` is `η`-correct. -/
theorem lemma1_correctness
    (n m p : ℕ → ℕ) (r : ℕ)
    (A : ∀ lam, CircuitArchitecture (n lam) (m lam))
    (harity : ∀ lam k, (A lam k).arity ≤ r)
    (hp : ∀ lam, ArchCircuit.polyDegree (A lam) + 1 ≤ p lam)
    (Δ : ℕ → ℝ) (hΔ_pos : ∀ lam, 0 < Δ lam)
    (hΔ_grid : ∀ lam, ((ArchCircuit.polyDegree (A lam) + 1 : ℕ) : ℝ) * Δ lam ≤ 1)
    (B : ℕ → ℝ) (hB_ge : ∀ lam, 1 ≤ B lam)
    (ℓ : ℕ → ℕ) (hℓ_pos : ∀ lam, 0 < ℓ lam)
    {η : ℝ} (hη : 0 < η)
    (hB_tail : Cslib.Crypto.Negligible fun lam ↦
      Real.toNNReal ((m lam : ℝ) * (2 ^ r : ℝ) / (B lam) ^ (1 / (2 * (2 ^ r : ℝ)))))
    (hHoeff_tail : Cslib.Crypto.Negligible fun lam ↦
      Real.toNNReal (2 * (p lam : ℝ) * Real.exp
        (-2 * (ℓ lam : ℝ) *
          (η * ((ArchCircuit.polyDegree (A lam)).factorial : ℝ) *
            (Δ lam) ^ ArchCircuit.polyDegree (A lam) /
            ((2 : ℝ) ^ ArchCircuit.polyDegree (A lam) * (B lam) ^ m lam)) ^ 2))) :
    (cayleyQFSSScheme n m p (fun lam ↦ ArchCircuit.polyDegree (A lam) + 1) hp A Δ ℓ).Correct η := by
  rw [QFSSScheme.correct_iff]
  intro C ψ hψ P
  let S := cayleyQFSSScheme n m p (fun lam ↦ ArchCircuit.polyDegree (A lam) + 1) hp A Δ ℓ
  -- Bound `failProb` pointwise at each `lam` by `B_tail lam + Hoeff_tail lam`.
  have hpoint : ∀ lam, (S.failProb lam (C lam) (ψ lam) (P lam) η).toNNReal ≤
      Real.toNNReal ((m lam : ℝ) * (2 ^ r : ℝ) / (B lam) ^ (1 / (2 * (2 ^ r : ℝ)))) +
      Real.toNNReal (2 * (p lam : ℝ) * Real.exp
        (-2 * (ℓ lam : ℝ) *
          (η * ((ArchCircuit.polyDegree (A lam)).factorial : ℝ) *
            (Δ lam) ^ ArchCircuit.polyDegree (A lam) /
            ((2 : ℝ) ^ ArchCircuit.polyDegree (A lam) * (B lam) ^ m lam)) ^ 2)) := by
    intro lam
    let d : ℕ := ArchCircuit.polyDegree (A lam)
    let k : ℕ := d + 1
    let ε : ℝ := η * (d.factorial : ℝ) * (Δ lam) ^ d / ((2 : ℝ) ^ d * (B lam) ^ m lam)
    have hB_pos : 0 < B lam := lt_of_lt_of_le zero_lt_one (hB_ge lam)
    have hε_pos : 0 < ε := by
      dsimp [ε]
      have hfac : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
      have hΔp : 0 < (Δ lam) ^ d := pow_pos (hΔ_pos lam) d
      positivity
    -- Good-seed event: all `det(1 + H_j) ≠ 0` and `H.cayleyDenom 1 ≤ (B lam)^(m lam)`.
    let Good : Set (ArchCircuit (A lam)) :=
      {H | (∀ j : Fin (m lam), IsUnit (1 + (H j).val).det) ∧
        H.cayleyDenom 1 ≤ (B lam) ^ m lam}
    -- Conditional failure bound for every `H ∈ Good`.
    have hgood_bound : ∀ H ∈ Good,
        1 - S.condSuccessProb lam (C lam) (ψ lam) (P lam) η
            (H, fun i : Fin (p lam) ↦ (C lam).cayleyPath H (cayleyNode (Δ lam) i.1)) ≤
          ENNReal.ofReal (2 * (p lam : ℝ) * Real.exp (-2 * (ℓ lam : ℝ) * ε ^ 2)) := by
      intro H ⟨hdet, hB⟩
      let μ_eval : Measure (Fin (p lam) → ℝ) :=
        Measure.pi fun i : Fin (p lam) ↦
          (cayleyEvalPMF (ℓ lam) ((C lam).cayleyPath H (cayleyNode (Δ lam) i.1))
            (ψ lam) (P lam)).toMeasure
      have _ : IsProbabilityMeasure μ_eval := by
        dsimp only [μ_eval]
        infer_instance
      let Succ : Set (Fin (p lam) → ℝ) :=
        {y | |cayleyRec (p lam) k (hp lam) (Δ lam) H y -
          outputProb (C lam).toCircuit (ψ lam) (P lam)| ≤ η}
      have hSucc_meas : MeasurableSet Succ := by
        have hmeas_rec : Measurable (fun y : Fin (p lam) → ℝ ↦
            cayleyRec (p lam) k (hp lam) (Δ lam) H y) := by
          have heq : (fun y : Fin (p lam) → ℝ ↦ cayleyRec (p lam) k (hp lam) (Δ lam) H y) =
              fun y ↦ ∑ i : Fin k,
                (H.cayleyDenom (cayleyNode (Δ lam) i.1) *
                  y ⟨i.1, Nat.lt_of_lt_of_le i.2 (hp lam)⟩) *
                (Lagrange.basis Finset.univ (fun j : Fin k ↦ cayleyNode (Δ lam) j.1) i).eval 0 := by
            ext y
            rw [cayleyRec_eq_eval, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
            refine Finset.sum_congr rfl fun i _ ↦ by simp
          rw [heq]
          refine Finset.measurable_sum _ fun i _ ↦ ?_
          exact (measurable_const.mul (measurable_pi_apply _)).mul measurable_const
        exact measurableSet_le
          (continuous_abs.measurable.comp (hmeas_rec.sub measurable_const)) measurable_const
      have h1sub : 1 - S.condSuccessProb lam (C lam) (ψ lam) (P lam) η
            (H, fun i : Fin (p lam) ↦ (C lam).cayleyPath H (cayleyNode (Δ lam) i.1)) =
          μ_eval Succᶜ := by
        rw [QFSSScheme.condSuccessProb_eq]
        change 1 - μ_eval Succ = μ_eval Succᶜ
        rw [prob_compl_eq_one_sub hSucc_meas]
      rw [h1sub]
      -- If every party `i : Fin k` satisfies `|y_i - q_i| ≤ ε`, then reconstruction succeeds!
      let BadParty : Fin k → Set (Fin (p lam) → ℝ) := fun i ↦
        {y | ε ≤ |y ⟨i.1, Nat.lt_of_lt_of_le i.2 (hp lam)⟩ -
          outputProb ((C lam).cayleyPath H (cayleyNode (Δ lam) i.1)).toCircuit (ψ lam) (P lam)|}
      have hsub_compl : Succᶜ ⊆ ⋃ i : Fin k, BadParty i := by
        intro y hy
        by_contra hnot
        simp only [Set.mem_iUnion, BadParty, Set.mem_ofPred_eq, not_exists, not_le] at hnot
        apply hy
        change |cayleyRec (p lam) k (hp lam) (Δ lam) H y -
          outputProb (C lam).toCircuit (ψ lam) (P lam)| ≤ η
        obtain ⟨Q, hQdeg, hQeval⟩ :=
          cayley_outputProb_is_rational (C lam) H hdet (ψ lam) (P lam)
        have hQ0 : Q.eval 0 = outputProb (C lam).toCircuit (ψ lam) (P lam) := by
          have h0 := hQeval 0
          rw [ArchCircuit.cayleyDenom_zero, one_mul,
            ArchCircuit.cayleyPath_zero (C lam) H hdet] at h0
          exact h0.symm
        have herr : ∀ i : Fin k,
            |H.cayleyDenom (cayleyNode (Δ lam) i.1) *
              y ⟨i.1, Nat.lt_of_lt_of_le i.2 (hp lam)⟩ - Q.eval (cayleyNode (Δ lam) i.1)| ≤
              (B lam) ^ m lam * ε := by
          intro i
          rw [← hQeval (cayleyNode (Δ lam) i.1), ← mul_sub, abs_mul]
          have hθ_abs : |cayleyNode (Δ lam) i.1| ≤ 1 := by
            rw [cayleyNode_eq, abs_le]
            have hi1 : ((i.1 + 1 : ℕ) : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast i.2
            have h1 : ((i.1 + 1 : ℕ) : ℝ) * Δ lam ≤ 1 :=
              le_trans (mul_le_mul_of_nonneg_right hi1 (hΔ_pos lam).le) (hΔ_grid lam)
            constructor <;> nlinarith [hΔ_pos lam]
          have hden_pos : 0 ≤ H.cayleyDenom (cayleyNode (Δ lam) i.1) :=
            le_trans zero_le_one (one_le_cayleyDenom H hdet _)
          have hden_le : H.cayleyDenom (cayleyNode (Δ lam) i.1) ≤ (B lam) ^ m lam :=
            (cayleyDenom_le_one_eval H hdet hθ_abs).trans hB
          rw [abs_of_nonneg hden_pos]
          exact mul_le_mul hden_le (hnot i).le (abs_nonneg _) (pow_nonneg hB_pos.le _)
        have hextrap := lagrange_interpolate_step_grid_sub (d := d) (Δ := Δ lam)
          (hΔ_pos lam) (hΔ_grid lam) Q hQdeg
          (fun i : Fin k ↦ H.cayleyDenom (cayleyNode (Δ lam) i.1) *
            y ⟨i.1, Nat.lt_of_lt_of_le i.2 (hp lam)⟩) herr
        rw [hQ0] at hextrap
        rw [cayleyRec_eq_eval]
        refine hextrap.trans ?_
        dsimp only [ε]
        have hfac_ne : (d.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos d).ne'
        have hΔ_ne : (Δ lam) ^ d ≠ 0 := (pow_pos (hΔ_pos lam) d).ne'
        have h2_ne : (2 : ℝ) ^ d ≠ 0 := by positivity
        have hBm_ne : (B lam) ^ m lam ≠ 0 := (pow_pos hB_pos _).ne'
        have heq_η : (B lam) ^ m lam *
            (η * (d.factorial : ℝ) * (Δ lam) ^ d / ((2 : ℝ) ^ d * (B lam) ^ m lam)) *
            (2 : ℝ) ^ d / ((d.factorial : ℝ) * (Δ lam) ^ d) = η := by
          field_simp
        exact heq_η.le
      calc μ_eval Succᶜ ≤ μ_eval (⋃ i : Fin k, BadParty i) := measure_mono hsub_compl
        _ ≤ ∑ i : Fin k, μ_eval (BadParty i) := measure_iUnion_fintype_le _ _
        _ ≤ ∑ _i : Fin k, ENNReal.ofReal (2 * Real.exp (-2 * (ℓ lam : ℝ) * ε ^ 2)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            let idx : Fin (p lam) := ⟨i.1, Nat.lt_of_lt_of_le i.2 (hp lam)⟩
            have hmp := measurePreserving_eval
              (fun j : Fin (p lam) ↦
                (cayleyEvalPMF (ℓ lam) ((C lam).cayleyPath H (cayleyNode (Δ lam) j.1))
                  (ψ lam) (P lam)).toMeasure) idx
            let E_i : Set ℝ := {z | ε ≤ |z -
              outputProb ((C lam).cayleyPath H (cayleyNode (Δ lam) i.1)).toCircuit (ψ lam) (P lam)|}
            have hE_meas : MeasurableSet E_i :=
              (isClosed_le continuous_const
                ((continuous_id.sub continuous_const).abs)).measurableSet
            have hpre : BadParty i = (fun y : Fin (p lam) → ℝ ↦ y idx) ⁻¹' E_i := rfl
            rw [hpre, hmp.measure_preimage hE_meas.nullMeasurableSet]
            have hidx_val : idx.1 = i.1 := rfl
            rw [hidx_val]
            let Cl : ArchCircuit (A lam) := C lam
            let ψl : Cslib.Quantum.Qubits (n lam) := ψ lam
            let Pl : Submodule ℂ (Cslib.Quantum.Qubits (n lam)) := P lam
            have hψl : ‖ψl‖ = 1 := hψ lam
            change (cayleyEvalPMF (ℓ lam)
                  (Cl.cayleyPath H (cayleyNode (Δ lam) i.1)) ψl Pl).toMeasure
                {z | ε ≤ |z - outputProb
                  (Cl.cayleyPath H (cayleyNode (Δ lam) i.1)).toCircuit ψl Pl|} ≤
              ENNReal.ofReal (2 * Real.exp (-2 * (ℓ lam : ℝ) * ε ^ 2))
            rw [cayleyEvalPMF_eq_of_norm_eq_one (ℓ lam) _ ψl hψl Pl]
            have hhoeff := bernoulliAvgPMF_hoeffding (hℓ_pos lam)
              (outputProb_nonneg (Cl.cayleyPath H (cayleyNode (Δ lam) i.1)).toCircuit ψl Pl)
              (outputProb_le_one (Cl.cayleyPath H (cayleyNode (Δ lam) i.1)).toCircuit ψl hψl Pl)
              hε_pos.le
            rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
            exact ENNReal.ofReal_le_ofReal hhoeff
        _ = (k : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-2 * (ℓ lam : ℝ) * ε ^ 2)) := by simp
        _ ≤ (p lam : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-2 * (ℓ lam : ℝ) * ε ^ 2)) := by
            gcongr; exact hp lam
        _ = ENNReal.ofReal (2 * (p lam : ℝ) * Real.exp (-2 * (ℓ lam : ℝ) * ε ^ 2)) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            congr 1; ring
    -- Bound the bad-seed probability `(ArchCircuit.haarMeasure (A lam)) Goodᶜ`.
    have hbad_meas : (ArchCircuit.haarMeasure (A lam)) Goodᶜ ≤
        ENNReal.ofReal ((m lam : ℝ) * (2 ^ r : ℝ) / (B lam) ^ (1 / (2 * (2 ^ r : ℝ)))) := by
      let Sdet : Set (ArchCircuit (A lam)) :=
        ⋃ j : Fin (m lam), {H | ¬ IsUnit (1 + (H j).val).det}
      let Sden : Set (ArchCircuit (A lam)) :=
        {H | (B lam) ^ m lam < H.cayleyDenom 1}
      have hsub_bad : Goodᶜ ⊆ Sdet ∪ Sden := by
        intro H hH
        simp only [Set.mem_compl_iff, Good, Set.mem_ofPred_eq, not_and_or, not_forall, not_le] at hH
        rcases hH with ⟨j, hj⟩ | hgt
        · exact Or.inl (Set.mem_iUnion.mpr ⟨j, hj⟩)
        · exact Or.inr hgt
      have hSdet_zero : (ArchCircuit.haarMeasure (A lam)) Sdet = 0 := by
        refine measure_mono_null (Set.Subset.refl _) ?_
        rw [measure_iUnion_null_iff]
        intro j
        have hmp : MeasurePreserving (fun H : ArchCircuit (A lam) ↦ H j)
            (ArchCircuit.haarMeasure (A lam)) (haarUnitary (Fin (A lam j).arity → Bool)) := by
          rw [ArchCircuit.haarMeasure_eq_pi]
          exact measurePreserving_eval (fun i ↦ haarUnitary (Fin (A lam i).arity → Bool)) j
        let Sj : Set (Matrix.unitaryGroup (Fin (A lam j).arity → Bool) ℂ) :=
          {U | ¬ IsUnit (1 + U.val).det}
        have hSj_meas : MeasurableSet Sj := by
          have hcont : Continuous (fun U : Matrix.unitaryGroup (Fin (A lam j).arity → Bool) ℂ ↦
              (1 + U.val).det) :=
            (continuous_const.add continuous_subtype_val).matrix_det
          simpa [Sj, isUnit_iff_ne_zero] using (isClosed_eq hcont continuous_const).measurableSet
        have hpre : {H : ArchCircuit (A lam) | ¬ IsUnit (1 + (H j).val).det} =
            (fun H : ArchCircuit (A lam) ↦ H j) ⁻¹' Sj := rfl
        rw [hpre, hmp.measure_preimage hSj_meas.nullMeasurableSet]
        exact haarUnitary_det_one_add_eq_zero
      calc (ArchCircuit.haarMeasure (A lam)) Goodᶜ
          ≤ (ArchCircuit.haarMeasure (A lam)) (Sdet ∪ Sden) := measure_mono hsub_bad
        _ ≤ (ArchCircuit.haarMeasure (A lam)) Sdet + (ArchCircuit.haarMeasure (A lam)) Sden :=
            measure_union_le _ _
        _ = (ArchCircuit.haarMeasure (A lam)) Sden := by rw [hSdet_zero, zero_add]
        _ ≤ ENNReal.ofReal ((m lam : ℝ) * (2 ^ r : ℝ) / (B lam) ^ (1 / (2 * (2 ^ r : ℝ)))) := by
            rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
            exact ENNReal.ofReal_le_ofReal (haarMeasure_cayleyDenom_ge_le (harity lam) (hB_ge lam))
    -- Combine Good and Goodᶜ in `S.failProb`.
    have hfail_enn : S.failProb lam (C lam) (ψ lam) (P lam) η ≤
        ENNReal.ofReal ((m lam : ℝ) * (2 ^ r : ℝ) / (B lam) ^ (1 / (2 * (2 ^ r : ℝ)))) +
        ENNReal.ofReal (2 * (p lam : ℝ) * Real.exp (-2 * (ℓ lam : ℝ) * ε ^ 2)) := by
      rw [QFSSScheme.failProb_eq_lintegral]
      let Cl : ArchCircuit (A lam) := C lam
      have hgen_eq : S.gen lam (C lam) = cayleyGen (A lam) (p lam) (Δ lam) Cl := rfl
      change ∫⁻ p, 1 - S.condSuccessProb lam (C lam) (ψ lam) (P lam) η p
          ∂(S.gen lam (C lam)) ≤ _
      rw [hgen_eq, cayleyGen_eq_map]
      have hmap_meas : Measurable (fun H : ArchCircuit (A lam) ↦
          (H, fun i : Fin (p lam) ↦ Cl.cayleyPath H (cayleyNode (Δ lam) i.1))) :=
        measurable_id.prodMk (measurable_pi_iff.mpr fun i ↦
          ArchCircuit.measurable_cayleyPath Cl (cayleyNode (Δ lam) i.1))
      let g : ArchCircuit (A lam) × (Fin (p lam) → ArchCircuit (A lam)) → ℝ≥0∞ :=
        fun q ↦ 1 - S.condSuccessProb lam (C lam) (ψ lam) (P lam) η q
      have hGood_meas : MeasurableSet Good := by
        have h1m : MeasurableSet {H : ArchCircuit (A lam) |
            ∀ j : Fin (m lam), IsUnit (1 + (H j).val).det} := by
          rw [show {H : ArchCircuit (A lam) | ∀ j : Fin (m lam), IsUnit (1 + (H j).val).det} =
              ⋂ j : Fin (m lam), {H | IsUnit (1 + (H j).val).det} by ext; simp]
          refine MeasurableSet.iInter fun j ↦ ?_
          have hmeas_det : Measurable (fun H : ArchCircuit (A lam) ↦ (1 + (H j).val).det) :=
            ((continuous_const.add continuous_subtype_val).matrix_det).measurable.comp
              (measurable_pi_apply j)
          have hset_eq : {H : ArchCircuit (A lam) | IsUnit (1 + (H j).val).det} =
              (fun H : ArchCircuit (A lam) ↦ (1 + (H j).val).det) ⁻¹' {z : ℂ | z ≠ 0} := by
            ext H; simp [isUnit_iff_ne_zero]
          rw [hset_eq]
          exact hmeas_det isOpen_ne.measurableSet
        have h2m : MeasurableSet {H : ArchCircuit (A lam) | H.cayleyDenom 1 ≤ (B lam) ^ m lam} := by
          have hmeas_d : Measurable (fun H : ArchCircuit (A lam) ↦ H.cayleyDenom 1) := by
            have heq : (fun H : ArchCircuit (A lam) ↦ H.cayleyDenom 1) =
                fun H ↦ ∏ j : Fin (m lam), gateCayleyDenom (H j) 1 := by
              ext H; exact ArchCircuit.cayleyDenom_eq_prod H 1
            rw [heq]
            exact Finset.measurable_prod _ fun j _ ↦
              (measurable_gateCayleyDenom 1).comp (measurable_pi_apply j)
          exact measurableSet_le hmeas_d measurable_const
        exact h1m.inter h2m
      have hpt_le : ∀ H : ArchCircuit (A lam),
          g (H, fun i : Fin (p lam) ↦ Cl.cayleyPath H (cayleyNode (Δ lam) i.1)) ≤
            Goodᶜ.indicator (1 : ArchCircuit (A lam) → ℝ≥0∞) H +
              ENNReal.ofReal (2 * (p lam : ℝ) * Real.exp (-2 * (ℓ lam : ℝ) * ε ^ 2)) := by
        intro H
        by_cases hH : H ∈ Good
        · simp only [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hH), zero_add]
          exact hgood_bound H hH
        · simp only [Set.indicator_of_mem (Set.mem_compl hH), Pi.one_apply]
          exact le_trans tsub_le_self le_self_add
      calc ∫⁻ q, g q ∂((ArchCircuit.haarMeasure (A lam)).map _)
          ≤ ∫⁻ H, g (H, fun i : Fin (p lam) ↦ Cl.cayleyPath H (cayleyNode (Δ lam) i.1))
              ∂(ArchCircuit.haarMeasure (A lam)) :=
            MeasureTheory.lintegral_map_le g hmap_meas.aemeasurable
        _ ≤ ∫⁻ H, (Goodᶜ.indicator (1 : ArchCircuit (A lam) → ℝ≥0∞) H +
              ENNReal.ofReal (2 * (p lam : ℝ) * Real.exp (-2 * (ℓ lam : ℝ) * ε ^ 2)))
              ∂(ArchCircuit.haarMeasure (A lam)) := lintegral_mono hpt_le
        _ = (ArchCircuit.haarMeasure (A lam)) Goodᶜ +
              ENNReal.ofReal (2 * (p lam : ℝ) * Real.exp (-2 * (ℓ lam : ℝ) * ε ^ 2)) := by
            rw [lintegral_add_right _ measurable_const,
              lintegral_indicator_one hGood_meas.compl, lintegral_const, measure_univ, mul_one]
        _ ≤ _ := by gcongr
    have hne_top : ENNReal.ofReal ((m lam : ℝ) * (2 ^ r : ℝ) / (B lam) ^ (1 / (2 * (2 ^ r : ℝ)))) +
        ENNReal.ofReal (2 * (p lam : ℝ) * Real.exp (-2 * (ℓ lam : ℝ) * ε ^ 2)) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
    have htoNN := ENNReal.toNNReal_mono hne_top hfail_enn
    have htoNN_ofReal : ∀ x : ℝ, (ENNReal.ofReal x).toNNReal = x.toNNReal := fun x ↦ by
      apply NNReal.coe_injective
      rcases le_total 0 x with hx | hx
      · change (ENNReal.ofReal x).toReal = (x.toNNReal : ℝ)
        rw [ENNReal.toReal_ofReal hx, Real.coe_toNNReal x hx]
      · simp [ENNReal.ofReal_of_nonpos hx, Real.toNNReal_of_nonpos hx]
    rw [ENNReal.toNNReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      htoNN_ofReal, htoNN_ofReal] at htoNN
    exact htoNN
  exact Cslib.Crypto.negligible_of_le (hB_tail.add hHoeff_tail) hpoint

/-- **Lemma 2 (`lem:security`, `main.tex:490-502`)**:
for an architecture family `A lam` of bounded gate arity `≤ r` with polynomially bounded gate count
`m` and party count `p`, and negligible step size `Δ` satisfying `p lam * Δ lam ≤ 1 / 2`, the
Cayley-path QFSS scheme `cayleyQFSSScheme` is 1-party statistically secure against all unbounded
adversaries. -/
theorem lemma2_security
    (n m p k : ℕ → ℕ) (hk : ∀ lam, k lam ≤ p lam) (r : ℕ)
    (A : ∀ lam, CircuitArchitecture (n lam) (m lam))
    (harity : ∀ lam j, (A lam j).arity ≤ r)
    (hm : Cslib.PolynomiallyBounded m)
    (hp : Cslib.PolynomiallyBounded p)
    (Δ : ℕ → ℝ≥0) (hΔ_negl : Cslib.Crypto.Negligible Δ)
    (hΔ_half : ∀ lam, (p lam : ℝ) * (Δ lam : ℝ) ≤ 1 / 2)
    (ℓ : ℕ → ℕ) :
    (cayleyQFSSScheme n m p k hk A (fun lam ↦ (Δ lam : ℝ)) ℓ).StatisticallySecure 1 := by
  rw [QFSSScheme.statisticallySecure_iff]
  intro T hT adv
  let S := cayleyQFSSScheme n m p k hk A (fun lam ↦ (Δ lam : ℝ)) ℓ
  let Kr : ℝ≥0 := ⟨2 * (12 : ℝ) ^ (4 ^ r) * (4 ^ r : ℝ), by positivity⟩
  have hbound : ∀ lam, S.indQFSSAdvantage lam (T lam) (adv lam) ≤
      Kr * ((m lam : ℝ≥0) * ((p lam : ℝ≥0) * Δ lam)) := by
    intro lam
    rw [← NNReal.coe_le_coe]
    refine (indQFSSAdvantage_le_half_statDist S lam (T lam) (adv lam)).trans ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hT lam) with h0 | h1
    · have hempty : T lam = ∅ := Finset.card_eq_zero.mp h0
      have huniq : ∀ C₀ C₁ : S.Circ lam,
          S.shareView lam (T lam) C₀ = S.shareView lam (T lam) C₁ := by
        intro C₀ C₁
        have _ : Subsingleton (∀ i : T lam, S.Share lam i.1) := by
          refine ⟨fun f g ↦ funext fun i ↦ ?_⟩
          exfalso; exact Finset.notMem_empty i.1 (hempty ▸ i.2)
        have hmeas_proj : Measurable
            (fun p : S.State lam × (∀ i : Fin (S.parties lam), S.Share lam i) ↦
              fun i : T lam ↦ p.2 i.1) :=
          measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.1).comp measurable_snd
        have _ : IsProbabilityMeasure (S.shareView lam (T lam) C₀) := by
          rw [QFSSScheme.shareView_eq_map]
          exact ⟨by rw [Measure.map_apply hmeas_proj MeasurableSet.univ, Set.preimage_univ,
            measure_univ]⟩
        have _ : IsProbabilityMeasure (S.shareView lam (T lam) C₁) := by
          rw [QFSSScheme.shareView_eq_map]
          exact ⟨by rw [Measure.map_apply hmeas_proj MeasurableSet.univ, Set.preimage_univ,
            measure_univ]⟩
        ext E _
        by_cases hE : E.Nonempty
        · have huniv : E = Set.univ := Set.eq_univ_of_forall fun x ↦ by
            obtain ⟨y, hy⟩ := hE; rwa [Subsingleton.elim x y]
          rw [huniv, measure_univ, measure_univ]
        · rw [Set.not_nonempty_iff_eq_empty.mp hE, measure_empty, measure_empty]
      rw [huniq (adv lam).c0 (adv lam).c1, statDist_self, mul_zero]
      exact NNReal.coe_nonneg _
    · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
      let θ : ℝ := cayleyNode (Δ lam : ℝ) i₀.1
      let δ : ℝ := ((i₀.1 + 1 : ℕ) : ℝ) * (Δ lam : ℝ)
      have hθ_eq : θ = 1 - δ := by simp [θ, δ, cayleyNode_eq]
      have hδ_le : |δ| ≤ 1 / 2 := by
        rw [abs_of_nonneg (by positivity)]
        have hi_le : ((i₀.1 + 1 : ℕ) : ℝ) ≤ (p lam : ℝ) := by exact_mod_cast i₀.2
        exact (mul_le_mul_of_nonneg_right hi_le (NNReal.coe_nonneg _)).trans (hΔ_half lam)
      -- Express `shareView` as a measurable pushforward of `C.cayleyLaw θ`.
      let lift : ArchCircuit (A lam) → (∀ i : T lam, S.Share lam i.1) := fun X _ ↦ X
      have hlift_meas : Measurable lift := measurable_pi_iff.mpr fun _ ↦ measurable_id
      have hview_eq : ∀ C : S.Circ lam,
          S.shareView lam (T lam) C = (ArchCircuit.cayleyLaw (A := A lam) C θ).map lift := by
        intro C
        let Cl : ArchCircuit (A lam) := C
        rw [QFSSScheme.shareView_eq_map]
        have hgen_eq : S.gen lam C = cayleyGen (A lam) (p lam) (Δ lam : ℝ) Cl := rfl
        rw [hgen_eq, cayleyGen_eq_map]
        change Measure.map (fun p : ArchCircuit (A lam) × (Fin (p lam) → ArchCircuit (A lam)) ↦
            fun i : T lam ↦ p.2 i.1) _ = (Cl.cayleyLaw θ).map lift
        rw [ArchCircuit.cayleyLaw_eq_map]
        have hmeas1 : Measurable (fun H : ArchCircuit (A lam) ↦
            (H, fun i : Fin (p lam) ↦ Cl.cayleyPath H (cayleyNode (Δ lam : ℝ) i.1))) :=
          measurable_id.prodMk (measurable_pi_iff.mpr fun i ↦
            ArchCircuit.measurable_cayleyPath Cl (cayleyNode (Δ lam : ℝ) i.1))
        have hmeas2 : Measurable (fun p : ArchCircuit (A lam) × (Fin (p lam) →
          ArchCircuit (A lam)) ↦
            fun i : T lam ↦ p.2 i.1) :=
          measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.1).comp measurable_snd
        rw [Measure.map_map hmeas2 hmeas1,
          Measure.map_map hlift_meas (ArchCircuit.measurable_cayleyPath Cl θ)]
        congr 1
        funext H i
        have hi_eq : i.1 = i₀ := Finset.mem_singleton.mp (hi₀ ▸ i.2)
        simp only [Function.comp_apply, lift, hi_eq, θ]
        rfl
      let c0 : ArchCircuit (A lam) := (adv lam).c0
      let c1 : ArchCircuit (A lam) := (adv lam).c1
      rw [hview_eq (adv lam).c0, hview_eq (adv lam).c1]
      change (1 / 2) * statDist ((c0.cayleyLaw θ).map lift) ((c1.cayleyLaw θ).map lift) ≤ _
      have hdp := statDist_map_le (c0.cayleyLaw θ) (c1.cayleyLaw θ) hlift_meas
      have htri := statDist_triangle (c0.cayleyLaw θ) (ArchCircuit.haarMeasure (A lam))
        (c1.cayleyLaw θ)
      rw [statDist_comm (ArchCircuit.haarMeasure (A lam))] at htri
      have hprop := fun C : ArchCircuit (A lam) ↦
        prop2_statistical_distance C hδ_le
      have hsum_le : (∑ j : Fin (m lam),
          2 * (12 : ℝ) ^ (4 ^ (A lam j).arity) * (4 ^ (A lam j).arity : ℝ)) ≤
          (m lam : ℝ) * (Kr : ℝ) := by
        calc ∑ j : Fin (m lam), 2 * (12 : ℝ) ^ (4 ^ (A lam j).arity) * (4 ^ (A lam j).arity : ℝ)
            ≤ ∑ _j : Fin (m lam), (Kr : ℝ) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hle : 4 ^ (A lam j).arity ≤ 4 ^ r :=
                Nat.pow_le_pow_right (by norm_num) (harity lam j)
              have h12 : (12 : ℝ) ^ (4 ^ (A lam j).arity) ≤ (12 : ℝ) ^ (4 ^ r) :=
                pow_le_pow_right₀ (by norm_num) hle
              have h4 : (4 ^ (A lam j).arity : ℝ) ≤ (4 ^ r : ℝ) := by exact_mod_cast hle
              change 2 * (12 : ℝ) ^ (4 ^ (A lam j).arity) * (4 ^ (A lam j).arity : ℝ) ≤
                2 * (12 : ℝ) ^ (4 ^ r) * (4 ^ r : ℝ)
              gcongr
          _ = (m lam : ℝ) * (Kr : ℝ) := by simp
      have hδ_bound : |δ| ≤ (p lam : ℝ) * (Δ lam : ℝ) := by
        rw [abs_of_nonneg (by positivity)]
        have hi_le : ((i₀.1 + 1 : ℕ) : ℝ) ≤ (p lam : ℝ) := by exact_mod_cast i₀.2
        exact mul_le_mul_of_nonneg_right hi_le (NNReal.coe_nonneg _)
      have h0 := hprop c0
      have h1' := hprop c1
      rw [← hθ_eq] at h0 h1'
      have hboth : statDist (c0.cayleyLaw θ) (c1.cayleyLaw θ) ≤
          2 * ((m lam : ℝ) * (Kr : ℝ)) * ((p lam : ℝ) * (Δ lam : ℝ)) := by
        have hstep : (∑ j : Fin (m lam),
            2 * (12 : ℝ) ^ (4 ^ (A lam j).arity) * (4 ^ (A lam j).arity : ℝ)) * |δ| ≤
            ((m lam : ℝ) * (Kr : ℝ)) * ((p lam : ℝ) * (Δ lam : ℝ)) :=
          mul_le_mul hsum_le hδ_bound (abs_nonneg _) (by positivity)
        linarith
      calc (1 / 2) * statDist (((adv lam).c0.cayleyLaw θ).map lift)
              (((adv lam).c1.cayleyLaw θ).map lift)
          ≤ (1 / 2) * statDist ((adv lam).c0.cayleyLaw θ) ((adv lam).c1.cayleyLaw θ) := by
            gcongr
        _ ≤ (1 / 2) * (2 * ((m lam : ℝ) * (Kr : ℝ)) * ((p lam : ℝ) * (Δ lam : ℝ))) := by
            gcongr
        _ = (Kr * ((m lam : ℝ≥0) * ((p lam : ℝ≥0) * Δ lam)) : ℝ) := by
            push_cast; ring
  have hnegl_rhs : Cslib.Crypto.Negligible
      (fun lam ↦ Kr * ((m lam : ℝ≥0) * ((p lam : ℝ≥0) * Δ lam))) :=
    negligible_const_mul ((hΔ_negl.polynomiallyBounded_mul hp).polynomiallyBounded_mul hm)
  exact Cslib.Crypto.negligible_of_le hnegl_rhs hbound

/-- **Theorem 1 (`thm:one-secret-sharing`, `main.tex:456-460`)**:
the denominator-rescaled Cayley-path QFSS scheme (Algorithms 1–3) is a 1-party statistically
secure `η`-correct decisional QFSS scheme (`IsStatQFSS S 1 η`). -/
theorem theorem1_one_secret_sharing
    (n m p : ℕ → ℕ) (r : ℕ)
    (A : ∀ lam, CircuitArchitecture (n lam) (m lam))
    (harity : ∀ lam k, (A lam k).arity ≤ r)
    (hm : Cslib.PolynomiallyBounded m)
    (hp_poly : Cslib.PolynomiallyBounded p)
    (hp : ∀ lam, ArchCircuit.polyDegree (A lam) + 1 ≤ p lam)
    (Δ : ℕ → ℝ≥0) (hΔ_pos : ∀ lam, 0 < (Δ lam : ℝ))
    (hΔ_negl : Cslib.Crypto.Negligible Δ)
    (hΔ_half : ∀ lam, (p lam : ℝ) * (Δ lam : ℝ) ≤ 1 / 2)
    (B : ℕ → ℝ) (hB_ge : ∀ lam, 1 ≤ B lam)
    (ℓ : ℕ → ℕ) (hℓ_pos : ∀ lam, 0 < ℓ lam)
    {η : ℝ} (hη : 0 < η)
    (hB_tail : Cslib.Crypto.Negligible fun lam ↦
      Real.toNNReal ((m lam : ℝ) * (2 ^ r : ℝ) / (B lam) ^ (1 / (2 * (2 ^ r : ℝ)))))
    (hHoeff_tail : Cslib.Crypto.Negligible fun lam ↦
      Real.toNNReal (2 * (p lam : ℝ) * Real.exp
        (-2 * (ℓ lam : ℝ) *
          (η * ((ArchCircuit.polyDegree (A lam)).factorial : ℝ) *
            (Δ lam : ℝ) ^ ArchCircuit.polyDegree (A lam) /
            ((2 : ℝ) ^ ArchCircuit.polyDegree (A lam) * (B lam) ^ m lam)) ^ 2))) :
    (cayleyQFSSScheme n m p (fun lam ↦ ArchCircuit.polyDegree (A lam) + 1) hp A
      (fun lam ↦ (Δ lam : ℝ)) ℓ).IsStatQFSS 1 η := by
  have hΔ_grid : ∀ lam, ((ArchCircuit.polyDegree (A lam) + 1 : ℕ) : ℝ) * (Δ lam : ℝ) ≤ 1 := by
    intro lam
    have hle : ((ArchCircuit.polyDegree (A lam) + 1 : ℕ) : ℝ) ≤ (p lam : ℝ) := by
      exact_mod_cast hp lam
    calc ((ArchCircuit.polyDegree (A lam) + 1 : ℕ) : ℝ) * (Δ lam : ℝ)
        ≤ (p lam : ℝ) * (Δ lam : ℝ) := mul_le_mul_of_nonneg_right hle (NNReal.coe_nonneg _)
      _ ≤ 1 / 2 := hΔ_half lam
      _ ≤ 1 := by norm_num
  rw [QFSSScheme.isStatQFSS_iff]
  exact ⟨lemma1_correctness n m p r A harity hp (fun lam ↦ (Δ lam : ℝ)) hΔ_pos hΔ_grid B hB_ge
      ℓ hℓ_pos hη hB_tail hHoeff_tail,
    lemma2_security n m p (fun lam ↦ ArchCircuit.polyDegree (A lam) + 1) hp r A harity hm hp_poly
      Δ hΔ_negl hΔ_half ℓ⟩

/-- **Remark 1 (`main.tex:235-237`)**: the Cayley extrapolation bound extends identically to
mixed-state density matrices `Ψ` and Hermitian observables `projMat`, where
`densityOutputProb (C.cayleyPath H θ).toCircuit Ψ projMat` is real-valued. -/
theorem remark1_density_matrix_extrapolation {n m p : ℕ} {A : CircuitArchitecture n m}
    (C H : ArchCircuit A) (hdet : ∀ k, IsUnit (1 + (H k).val).det)
    (Ψ projMat : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hp : ArchCircuit.polyDegree A + 1 ≤ p)
    {Δ ε : ℝ} (hΔ_pos : 0 < Δ)
    (hΔ_grid : ((ArchCircuit.polyDegree A + 1 : ℕ) : ℝ) * Δ ≤ 1)
    (y : Fin p → ℝ)
    (hy : ∀ i : Fin (ArchCircuit.polyDegree A + 1),
      |y ⟨i.1, Nat.lt_of_lt_of_le i.2 hp⟩ -
        (densityOutputProb (C.cayleyPath H (cayleyNode Δ i.1)).toCircuit Ψ projMat).re| ≤ ε) :
    |cayleyRec p (ArchCircuit.polyDegree A + 1) hp Δ H y -
        (densityOutputProb C.toCircuit Ψ projMat).re| ≤
      (H.cayleyDenom 1 * ε) * (2 : ℝ) ^ ArchCircuit.polyDegree A /
        (((ArchCircuit.polyDegree A).factorial : ℝ) * Δ ^ ArchCircuit.polyDegree A) := by
  obtain ⟨P, hPdeg, hPeval⟩ := cayley_densityOutputProb_is_rational C H hdet Ψ projMat
  let Pre : Polynomial ℝ := ∑ k ∈ P.support, Polynomial.monomial k (P.coeff k).re
  have hPre_deg : Pre.natDegree ≤ ArchCircuit.polyDegree A := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun k hk ↦ ?_⟩
    exact (Polynomial.natDegree_monomial_le _).trans
      ((Polynomial.le_natDegree_of_mem_supp k hk).trans hPdeg)
  have hPre_eval : ∀ θ : ℝ, Pre.eval θ =
      H.cayleyDenom θ * (densityOutputProb (C.cayleyPath H θ).toCircuit Ψ projMat).re := by
    intro θ
    have h1 : Pre.eval θ = (P.eval (θ : ℂ)).re := by
      have hsum : Pre.eval θ = ∑ k ∈ P.support, (P.coeff k).re * θ ^ k := by
        change Polynomial.evalRingHom θ Pre = _
        simp only [Pre, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
      rw [hsum, Polynomial.eval_eq_sum]
      simp only [Polynomial.sum_def, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
    rw [h1, ← hPeval θ, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hPre0 : Pre.eval 0 = (densityOutputProb C.toCircuit Ψ projMat).re := by
    rw [hPre_eval 0, ArchCircuit.cayleyDenom_zero, one_mul, ArchCircuit.cayleyPath_zero C H hdet]
  have herr : ∀ i : Fin (ArchCircuit.polyDegree A + 1),
      |H.cayleyDenom (cayleyNode Δ i.1) * y ⟨i.1, Nat.lt_of_lt_of_le i.2 hp⟩ -
        Pre.eval (cayleyNode Δ i.1)| ≤ H.cayleyDenom 1 * ε := by
    intro i
    rw [hPre_eval, ← mul_sub, abs_mul]
    have hθ_abs : |cayleyNode Δ i.1| ≤ 1 := by
      rw [cayleyNode_eq, abs_le]
      have hi1 : ((i.1 + 1 : ℕ) : ℝ) ≤ ((ArchCircuit.polyDegree A + 1 : ℕ) : ℝ) := by
        exact_mod_cast i.2
      have h1 : ((i.1 + 1 : ℕ) : ℝ) * Δ ≤ 1 :=
        le_trans (mul_le_mul_of_nonneg_right hi1 hΔ_pos.le) hΔ_grid
      constructor <;> nlinarith
    have hden_pos : 0 ≤ H.cayleyDenom (cayleyNode Δ i.1) :=
      le_trans zero_le_one (one_le_cayleyDenom H hdet _)
    rw [abs_of_nonneg hden_pos]
    exact mul_le_mul (cayleyDenom_le_one_eval H hdet hθ_abs) (hy i) (abs_nonneg _)
      (le_trans zero_le_one (one_le_cayleyDenom H hdet 1))
  rw [cayleyRec_eq_eval, ← hPre0]
  exact lagrange_interpolate_step_grid_sub hΔ_pos hΔ_grid Pre hPre_deg _ herr

end MainSchemeTheorems

end Papers.arxiv_2501_18928
