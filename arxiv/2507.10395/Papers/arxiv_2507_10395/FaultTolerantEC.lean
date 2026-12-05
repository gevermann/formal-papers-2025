module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-Yi Lai, Pei-Hao Liou, Yingkai Ouyang,
   "Fault-Tolerant Quantum Error Correction for Constant-Excitation Stabilizer Codes under
   Coherent Noise", arXiv:2507.10395 (v2), https://arxiv.org/abs/2507.10395v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Papers.arxiv_2507_10395.CircuitGates
public import Papers.arxiv_2507_10395.CoherentNoiseTwirling
public import Papers.arxiv_2507_10395.CoherentPropagation
public import Papers.arxiv_2507_10395.PauliGroup
public import Papers.arxiv_2507_10395.SmallCEConstructions
public import Papers.arxiv_2507_10395.StabilizerCSSCodes

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.QAOA
import Mathlib.Tactic.FinCases
import Papers.arxiv_2507_10395.DualRailConcatenation

/-!
# Weak Fault-Tolerant Error Correction and Distance-3 CE CSS Control Flow

Formalization of Weak FTEC, the distance-3 CE CSS control flow, and Theorem
`\label{thm:weak_FTEC}` from `arXiv:2507.10395v2`:

1. Stabilizer and generator-indexed Pauli syndromes (`pauliSyndrome`, `genSyndrome`), triangle
   inequality for Pauli weight (`PauliOp.weight_mul_le`), minimum-weight perfect decoding
   (`perfectPauliDecode`, `lookupDecode`), and distance-$2t+1$ recovery
   (`perfectPauliDecode_recovers`).
2. Weak FTEC: `IsCorrectableByPerfectDecoding`,
   `DiffersFromCodewordByPauli`, and `IsWeakFTEC` (conditions **(a)** and **(b)**).
3. Projective stabilizer extraction (`eigProj`, `syndromeProjector`) with Pauli-twirl
   completeness (`syndromeProjector_realizes`) and sequential single-location fault model
   (`SingleFaultRound`).
4. CSS-separated decoders (`pauliXPart`, `pauliZPart`, `lookupDecodeX`, `lookupDecodeZ`), the
   printed control flow (`algControlFlowOutcome`), an explicit `ceCSS1413` counterexample to
   the early-exit `Z`-correction step (`algControlFlow_fails_weakFTEC_ceCSS1413`), the repaired
   control flow matching the paper's proof (`repairedControlFlowOutcome`,
   `repairedControlFlow_satisfies_weakFTEC`), the interleaved collective-coherent rotation
   variant (`CERound`, `repairedCEControlFlowOutcome`, `repairedCEControlFlow_satisfies_weakFTEC`),
   and instantiations on `ceCSS1213`, `ceCSS1413`, and `ceCSS1433`.

## Main declarations

- `pauliSyndrome`, `genSyndrome`, `perfectPauliDecode`, `perfectPauliDecode_recovers`,
  `IsCorrectableByPerfectDecoding`, `DiffersFromCodewordByPauli`, `IsWeakFTEC`:
  Weak FTEC and perfect-decoding equivalence.
- `eigProj`, `syndromeProjector`, `syndromeProjector_realizes`, `SingleFaultRound`:
  projective stabilizer measurement and sequential single-location fault model.
- `pauliXPart`, `pauliZPart`, `lookupDecodeX`, `lookupDecodeZ`, `algControlFlowOutcome`,
  `ceCSS1413ZGen`, `ceCSS1413XGen`, `closure_range_ceCSS1413_Z_X`,
  `algControlFlow_fails_weakFTEC_ceCSS1413`: CSS decoders, Algorithm `\label{alg:control_flow}`,
  and `[[14, 1, 3]]` counterexample.
- `repairedControlFlowOutcome`, `repairedControlFlow_satisfies_weakFTEC`, `CERound`,
  `repairedCEControlFlowOutcome`, `repairedCEControlFlow_satisfies_weakFTEC`,
  `ceCSS1213_ceCSS1413_ceCSS1433_weakFTEC_protocols`: repaired control flow, coherent-rotation
  collapse proof, and instantiations.

## Source correspondence

- `arXiv:2507.10395v2`, Section V and Appendix (`Proof of Weak FTEC in
  Theorem~\ref{thm:weak_FTEC}`).
-/

public section

open scoped BigOperators InnerProductSpace Papers.arxiv_2507_10395

namespace Papers.arxiv_2507_10395

local notation "QS" => QuantumInformation.QubitSpace

section Definition1FTEC

/-- Pauli stabilizer syndrome `s ↦ (E * s ≠ s * E)` (`false` for `+1`, `true` for `-1`). -/
def pauliSyndrome {n : ℕ} (S : StabilizerCode n) (E : PauliOp n) (s : S.subgroup) : Bool :=
  decide (E * s.1 ≠ s.1 * E)

lemma pauliSyndrome_def {n : ℕ} (S : StabilizerCode n) (E : PauliOp n) (s : S.subgroup) :
    pauliSyndrome S E s = decide (E * s.1 ≠ s.1 * E) := by rfl

@[simp] lemma pauliSyndrome_one {n : ℕ} (S : StabilizerCode n) :
    pauliSyndrome S 1 = fun _ ↦ false := by
  ext s; simp [pauliSyndrome_def]

lemma StabilizerCode.mem_normalizer_iff_commute {n : ℕ} {S : StabilizerCode n}
    {g : PauliOp n} :
    g ∈ S.normalizer ↔ ∀ s ∈ S.subgroup, Commute g s := by
  rw [S.mem_normalizer_iff]
  refine ⟨fun h s hs ↦ ?_, fun h s hs ↦ ?_⟩
  · rcases PauliOp.commute_or_anticommute g s with hcomm | hanti
    · exact hcomm
    · exfalso; apply S.negOne_notMem
      have hconj : g * s * g⁻¹ = negOne * s := by
        rw [hanti, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
      have hneg : (negOne * s) * s⁻¹ = negOne := mul_inv_cancel_right negOne s
      rw [← hneg]; exact S.subgroup.mul_mem (hconj ▸ h s hs) (S.subgroup.inv_mem hs)
  · rw [h s hs, mul_inv_cancel_right]; exact hs

lemma pauliSyndrome_eq_false_iff {n : ℕ} {S : StabilizerCode n} {E : PauliOp n} :
    (∀ s : S.subgroup, pauliSyndrome S E s = false) ↔ E ∈ S.normalizer := by
  simp only [pauliSyndrome_def, decide_eq_false_iff_not, ne_eq, not_not,
    StabilizerCode.mem_normalizer_iff_commute, Subtype.forall]
  rfl

private lemma negOne_mul_comm {n : ℕ} (g : PauliOp n) : negOne * g = g * negOne := by
  ext j
  · simp [mul_phase, negOne_phase, add_comm]
  · simp [Bool.xor_comm]
  · simp [Bool.xor_comm]

private lemma negOne_mul_negOne {n : ℕ} : (negOne : PauliOp n) * negOne = 1 := by
  refine PauliOp.ext
    (by
      simp only [mul_phase, negOne_phase, negOne_zVec, negOne_xVec, one_phase, Bool.false_and]
      have h0 : (Finset.univ.filter fun _ : Fin n ↦ false = true).card = 0 := by simp
      rw [h0]
      decide)
    (funext fun _ ↦ by simp only [mul_xVec, negOne_xVec, Bool.xor_self, one_xVec])
    (funext fun _ ↦ by simp only [mul_zVec, negOne_zVec, Bool.xor_self, one_zVec])

private lemma mul_toLinearMap_apply {n : ℕ} (A B : PauliOp n) (ψ : QS n) :
    A.toLinearMap (B.toLinearMap ψ) = (A * B).toLinearMap ψ := by
  rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul]

private lemma commute_phasePow_left {n : ℕ} (F : PauliOp n) (α : ZMod 4) :
    F * phasePow α = phasePow α * F := by
  ext <;> simp [add_comm]

private lemma eq_phasePow_of_weight_eq_zero {n : ℕ} {E : PauliOp n} (h : E.weight = 0) :
    E = phasePow E.phase := by
  rw [PauliOp.weight_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
  ext j
  · rfl
  · have hj := h (Finset.mem_univ j)
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hj
    exact hj.1
  · have hj := h (Finset.mem_univ j)
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hj
    exact hj.2

private lemma commute_inv_left_iff {n : ℕ} (g s : PauliOp n) :
    Commute g⁻¹ s ↔ Commute g s :=
  ⟨fun h ↦ (Commute.inv_left_iff).mp h, fun h ↦ h.inv_left⟩

private lemma commute_mul_inv_iff_iff {n : ℕ} (E₁ E₂ s : PauliOp n) :
    Commute (E₁⁻¹ * E₂) s ↔ (Commute E₁ s ↔ Commute E₂ s) := by
  constructor
  · intro h12
    have h2 : E₂ = E₁ * (E₁⁻¹ * E₂) := by group
    have h1 : E₁ = E₂ * (E₁⁻¹ * E₂)⁻¹ := by group
    exact ⟨fun hc ↦ h2 ▸ hc.mul_left h12, fun hc ↦ h1 ▸ hc.mul_left h12.inv_left⟩
  · intro heq
    rcases PauliOp.commute_or_anticommute E₁⁻¹ s with hc1 | ha1
    · have hc1' : Commute E₁⁻¹ s := hc1
      have hc2 : Commute E₂ s := heq.mp ((commute_inv_left_iff E₁ s).mp hc1')
      exact hc1'.mul_left hc2
    · have hna2 : ¬ Commute E₂ s := by
        intro hc2
        have hc1 : Commute E₁ s := heq.mpr hc2
        have hc1' : E₁⁻¹ * s = s * E₁⁻¹ := ((commute_inv_left_iff E₁ s).mpr hc1).eq
        have hbad : 1 * (s * E₁⁻¹) = negOne * (s * E₁⁻¹) :=
          (one_mul (s * E₁⁻¹)).trans (hc1'.symm.trans ha1)
        exact negOne_ne_one (mul_right_cancel hbad).symm
      rcases PauliOp.commute_or_anticommute E₂ s with hc2 | ha2
      · exact absurd (show Commute E₂ s from hc2) hna2
      · rw [Commute, SemiconjBy]
        calc (E₁⁻¹ * E₂) * s = E₁⁻¹ * (E₂ * s) := mul_assoc _ _ _
          _ = E₁⁻¹ * (negOne * (s * E₂)) := by rw [ha2]
          _ = negOne * (E₁⁻¹ * (s * E₂)) := by
              rw [← mul_assoc E₁⁻¹, ← negOne_mul_comm E₁⁻¹, mul_assoc]
          _ = negOne * ((E₁⁻¹ * s) * E₂) := by rw [mul_assoc E₁⁻¹ s E₂]
          _ = negOne * ((negOne * (s * E₁⁻¹)) * E₂) := by rw [ha1]
          _ = (negOne * negOne) * (s * (E₁⁻¹ * E₂)) := by simp only [mul_assoc]
          _ = s * (E₁⁻¹ * E₂) := by rw [negOne_mul_negOne, one_mul]

/-- Two Pauli operators share the same stabilizer syndrome iff $E_1^{-1} E_2 \in \mathcal{N}(S)$.
-/
theorem pauliSyndrome_eq_iff_mul_inv_mem_normalizer {n : ℕ} (S : StabilizerCode n)
    (E₁ E₂ : PauliOp n) :
    pauliSyndrome S E₁ = pauliSyndrome S E₂ ↔ E₁⁻¹ * E₂ ∈ S.normalizer := by
  rw [funext_iff]
  simp only [pauliSyndrome_def, decide_eq_decide]
  rw [StabilizerCode.mem_normalizer_iff_commute]
  constructor
  · intro h s hs
    have hiff : Commute E₁ s ↔ Commute E₂ s := by
      simpa [Commute, SemiconjBy] using not_congr (h ⟨s, hs⟩)
    exact (commute_mul_inv_iff_iff E₁ E₂ s).mpr hiff
  · intro h s
    have hcomm : Commute (E₁⁻¹ * E₂) s.1 := h s.1 s.2
    have hiff := (commute_mul_inv_iff_iff E₁ E₂ s.1).mp hcomm
    exact not_congr hiff

/-- Pauli weight satisfies the triangle inequality `w(g * h) ≤ w(g) + w(h)`. -/
theorem PauliOp.weight_mul_le {n : ℕ} (g h : PauliOp n) :
    (g * h).weight ≤ g.weight + h.weight := by
  rw [PauliOp.weight_def, PauliOp.weight_def, PauliOp.weight_def]
  have hsub : (Finset.univ.filter fun i : Fin n ↦ (g * h).xVec i || (g * h).zVec i) ⊆
      (Finset.univ.filter fun i : Fin n ↦ g.xVec i || g.zVec i) ∪
        (Finset.univ.filter fun i : Fin n ↦ h.xVec i || h.zVec i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mul_xVec, mul_zVec,
      Finset.mem_union] at hi ⊢
    cases hg : g.xVec i <;> cases hgz : g.zVec i <;>
      cases hh : h.xVec i <;> cases hhz : h.zVec i <;> simp_all
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Conjugating a Pauli operator by any Pauli operator preserves its weight. -/
@[simp] lemma PauliOp.weight_conj {n : ℕ} (R F : PauliOp n) :
    (R * F * R⁻¹).weight = F.weight := by
  rw [PauliOp.weight_def, PauliOp.weight_def]
  congr 1; ext i; simp [Bool.xor_comm]

/-- Multiplying a Pauli operator by a scalar phase preserves its weight. -/
@[simp] lemma PauliOp.weight_phasePow_mul {n : ℕ} (α : ZMod 4) (F : PauliOp n) :
    (phasePow α * F).weight = F.weight := by
  rw [PauliOp.weight_def, PauliOp.weight_def]
  congr 1; ext i; simp

/-- Any normalizer element of weight strictly less than `S.stabilizerDistance` is a stabilizer up
to a global scalar phase $i^\alpha$. -/
theorem PauliOp.eq_phasePow_mul_of_mem_normalizer_lt_dist {n : ℕ} {S : StabilizerCode n}
    {g : PauliOp n} (hg : g ∈ S.normalizer) (hw : g.weight < S.stabilizerDistance) :
    ∃ α : ZMod 4, ∃ s ∈ S.subgroup, g = phasePow α * s := by
  have hex : ∃ β : ZMod 4, phasePow β * g ∈ S.subgroup := by
    by_contra hno
    push Not at hno
    have hle : S.stabilizerDistance ≤ g.weight :=
      Nat.sInf_le ⟨g, hg, hno, rfl⟩
    omega
  obtain ⟨β, hmem⟩ := hex
  refine ⟨-β, phasePow β * g, hmem, ?_⟩
  ext j <;> simp

/-- Minimum-weight Pauli operator satisfying predicate `P` (`1` if empty). -/
noncomputable def minWeightPauli {n : ℕ} (P : PauliOp n → Prop) : PauliOp n :=
  let := Classical.propDecidable
  if h : (Finset.univ.filter P).Nonempty then
    Classical.choose (Finset.exists_min_image (Finset.univ.filter P) PauliOp.weight h)
  else 1

lemma minWeightPauli_spec {n : ℕ} (P : PauliOp n → Prop) {E : PauliOp n} (hE : P E) :
    P (minWeightPauli P) ∧ (minWeightPauli P).weight ≤ E.weight := by
  let := Classical.propDecidable
  have hne : (Finset.univ.filter P).Nonempty := ⟨E, Finset.mem_filter.mpr ⟨Finset.mem_univ E, hE⟩⟩
  have hspec := Classical.choose_spec
    (Finset.exists_min_image (Finset.univ.filter P) PauliOp.weight hne)
  have hmem := Finset.mem_filter.mp hspec.1
  have hmin := hspec.2 E (Finset.mem_filter.mpr ⟨Finset.mem_univ E, hE⟩)
  unfold minWeightPauli
  dsimp only
  split_ifs with h
  · exact ⟨hmem.2, hmin⟩
  · exact absurd hne h

/-- Perfect minimum-weight syndrome decoder `syn ↦ R` on `S : StabilizerCode n`. -/
noncomputable def perfectPauliDecode {n : ℕ} (S : StabilizerCode n) (syn : S.subgroup → Bool) :
    PauliOp n :=
  if syn = fun _ ↦ false then 1 else minWeightPauli (fun E ↦ pauliSyndrome S E = syn)

theorem perfectPauliDecode_syndrome_eq {n : ℕ} (S : StabilizerCode n) {E : PauliOp n} :
    pauliSyndrome S (perfectPauliDecode S (pauliSyndrome S E)) = pauliSyndrome S E ∧
      (perfectPauliDecode S (pauliSyndrome S E)).weight ≤ E.weight := by
  rw [perfectPauliDecode]
  split_ifs with h0
  · refine ⟨(pauliSyndrome_one S).trans h0.symm, ?_⟩
    simp
  · exact minWeightPauli_spec (fun G ↦ pauliSyndrome S G = pauliSyndrome S E) rfl

/-- Perfect decoding recovery theorem: for `2 * t + 1 ≤ S.stabilizerDistance`, any Pauli error
`E` of weight `≤ t` on any codeword `ψ ∈ S.codespace` is recovered back to `ψ` (up to global
phase) by `perfectPauliDecode`. -/
theorem perfectPauliDecode_recovers {n t : ℕ} {S : StabilizerCode n}
    (hd : 2 * t + 1 ≤ S.stabilizerDistance) {E : PauliOp n} (hE : E.weight ≤ t)
    {ψ : QS n} (hψ : ψ ∈ S.codespace) :
    ∃ α : ZMod 4,
      (perfectPauliDecode S (pauliSyndrome S E))⁻¹.toLinearMap (E.toLinearMap ψ) =
        phaseFactor α • ψ := by
  set R := perfectPauliDecode S (pauliSyndrome S E)
  have hR := perfectPauliDecode_syndrome_eq S (E := E)
  have hRwt : R.weight ≤ E.weight := hR.2
  have hnorm : R⁻¹ * E ∈ S.normalizer :=
    (pauliSyndrome_eq_iff_mul_inv_mem_normalizer S R E).mp hR.1
  have hwt : (R⁻¹ * E).weight < S.stabilizerDistance := by
    have h1 := PauliOp.weight_mul_le R⁻¹ E
    rw [PauliOp.weight_inv] at h1
    omega
  obtain ⟨α, s, hs, heq⟩ := PauliOp.eq_phasePow_mul_of_mem_normalizer_lt_dist hnorm hwt
  refine ⟨α, ?_⟩
  rw [mul_toLinearMap_apply, heq, ← mul_toLinearMap_apply, hψ s hs, phasePow_toLinearMap,
    LinearMap.smul_apply, LinearMap.id_apply]

/-- Generator-indexed binary syndrome map `i ↦ (E * gen i ≠ gen i * E)`. -/
def genSyndrome {n m : ℕ} (gen : Fin m → PauliOp n) (E : PauliOp n) (i : Fin m) : Bool :=
  decide (E * gen i ≠ gen i * E)

lemma genSyndrome_def {n m : ℕ} (gen : Fin m → PauliOp n) (E : PauliOp n) (i : Fin m) :
    genSyndrome gen E i = decide (E * gen i ≠ gen i * E) := by rfl

@[simp] lemma genSyndrome_one {n m : ℕ} (gen : Fin m → PauliOp n) :
    genSyndrome gen 1 = fun _ ↦ false := by
  ext i; simp [genSyndrome_def]

@[simp] lemma genSyndrome_phasePow_mul {n m : ℕ} (gen : Fin m → PauliOp n) (α : ZMod 4)
    (E : PauliOp n) :
    genSyndrome gen (phasePow α * E) = genSyndrome gen E := by
  ext i; simp only [genSyndrome_def, decide_eq_decide]
  have hcomm : Commute (phasePow α * E) (gen i) ↔ Commute E (gen i) :=
    ⟨fun h ↦ ((PauliOp.commute_phasePow_mul_left (gen i) α E).mp h.symm).symm,
     fun h ↦ ((PauliOp.commute_phasePow_mul_left (gen i) α E).mpr h.symm).symm⟩
  exact not_congr hcomm

/-- Generator-indexed syndrome equality coincides with full stabilizer-subgroup syndrome equality
whenever `gen` generates `S.subgroup`. -/
theorem genSyndrome_eq_iff_pauliSyndrome_eq {n m : ℕ} {S : StabilizerCode n}
    {gen : Fin m → PauliOp n} (hgen : Subgroup.closure (Set.range gen) = S.subgroup)
    (E₁ E₂ : PauliOp n) :
    genSyndrome gen E₁ = genSyndrome gen E₂ ↔ pauliSyndrome S E₁ = pauliSyndrome S E₂ := by
  rw [pauliSyndrome_eq_iff_mul_inv_mem_normalizer, funext_iff]
  simp only [genSyndrome_def, decide_eq_decide, StabilizerCode.mem_normalizer_iff_commute]
  constructor
  · intro h s hs
    rw [← hgen] at hs
    induction hs using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      have hiff : Commute E₁ (gen i) ↔ Commute E₂ (gen i) := by
        simpa [Commute, SemiconjBy] using not_congr (h i)
      exact (commute_mul_inv_iff_iff E₁ E₂ (gen i)).mpr hiff
    | one => exact Commute.one_right _
    | mul x y _ _ ihx ihy => exact ihx.mul_right ihy
    | inv x _ ihx => exact ihx.inv_right
  · intro h i
    have hs : gen i ∈ S.subgroup := hgen ▸ Subgroup.subset_closure ⟨i, rfl⟩
    have hiff := (commute_mul_inv_iff_iff E₁ E₂ (gen i)).mp (h (gen i) hs)
    exact not_congr hiff

/-- State `φ` is correctable back to codeword `ψ ∈ S.codespace` within weight `t`. -/
@[expose] def IsCorrectableByPerfectDecoding {n : ℕ} (S : StabilizerCode n) (t : ℕ)
    (ψ φ : QS n) : Prop :=
  ψ ∈ S.codespace ∧ ∃ E : PauliOp n, E.weight ≤ t ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ φ = c • E.toLinearMap ψ

/-- If `2 * t + 1 ≤ S.stabilizerDistance`, every `IsCorrectableByPerfectDecoding S t ψ φ` state
is decoded back to `ψ` (up to unit global phase) by `perfectPauliDecode`. -/
theorem isCorrectableByPerfectDecoding_recovers {n t : ℕ} {S : StabilizerCode n}
    (hd : 2 * t + 1 ≤ S.stabilizerDistance) {ψ φ : QS n}
    (hcorr : IsCorrectableByPerfectDecoding S t ψ φ) :
    ∃ E : PauliOp n, E.weight ≤ t ∧ ∃ c : ℂ, ‖c‖ = 1 ∧
      (perfectPauliDecode S (pauliSyndrome S E))⁻¹.toLinearMap φ = c • ψ := by
  rcases hcorr with ⟨hψ, E, hE, c, hc, rfl⟩
  obtain ⟨α, hrec⟩ := perfectPauliDecode_recovers hd hE hψ
  refine ⟨E, hE, c * phaseFactor α, ?_, ?_⟩
  · rw [norm_mul, hc, norm_phaseFactor, mul_one]
  · rw [map_smul, hrec, smul_smul]

/-- State `φ` differs from a valid codeword in `S.codespace` by a Pauli error of weight `≤ w`. -/
@[expose] def DiffersFromCodewordByPauli {n : ℕ} (S : StabilizerCode n) (w : ℕ) (φ : QS n) :
    Prop :=
  ∃ ψ' ∈ S.codespace, ∃ E : PauliOp n, E.weight ≤ w ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ φ = c • E.toLinearMap ψ'

/-- Weak FTEC (`\label{def:weak_FTEC}` of `arXiv:2507.10395v2`): an error correction protocol
outcome relation `ProtocolOutcome faults ψ_in φ_out` is weakly $t$-fault-tolerant iff:
**(a)** whenever `e₁ + e₂ ≤ t`, an input codeword with weight-`e₁` Pauli error under `e₂` faults
is correctable by an ideal decoder (`IsCorrectableByPerfectDecoding S t ψ φ`); and
**(b)** whenever `e₁ + e₂ ≤ t`, an input codeword with weight-`e₁` Pauli error under `e₂` faults
differs from some valid codeword by a Pauli error of weight at most `e₂`. -/
@[expose] def IsWeakFTEC {n : ℕ} (S : StabilizerCode n) (t : ℕ)
    (ProtocolOutcome : ℕ → QS n → QS n → Prop) : Prop :=
  (∀ e₁ e₂, e₁ + e₂ ≤ t → ∀ ψ ∈ S.codespace, ∀ E₁ : PauliOp n, E₁.weight ≤ e₁ →
    ∀ φ, ProtocolOutcome e₂ (E₁.toLinearMap ψ) φ → IsCorrectableByPerfectDecoding S t ψ φ) ∧
  (∀ e₁ e₂, e₁ + e₂ ≤ t → ∀ ψ ∈ S.codespace, ∀ E₁ : PauliOp n, E₁.weight ≤ e₁ →
    ∀ φ, ProtocolOutcome e₂ (E₁.toLinearMap ψ) φ → DiffersFromCodewordByPauli S e₂ φ)

end Definition1FTEC

section Algorithm3FTEC

/-- Orthogonal eigenspace projector $\frac{1}{2}(I + (-1)^b g)$ onto $(-1)^b$ eigenstates of
`g : PauliOp n`. -/
@[expose] noncomputable def eigProj {n : ℕ} (g : PauliOp n) (b : Bool) : QS n →ₗ[ℂ] QS n :=
  ((2 : ℂ)⁻¹) • (LinearMap.id + (if b then (-1 : ℂ) else 1) • g.toLinearMap)

@[simp, grind =] lemma eigProj_apply {n : ℕ} (g : PauliOp n) (b : Bool) (ψ : QS n) :
    eigProj g b ψ = ((2 : ℂ)⁻¹) • (ψ + (if b then (-1 : ℂ) else 1) • g.toLinearMap ψ) := rfl

lemma eigProj_apply_of_eigen {n : ℕ} {g : PauliOp n} {b b₀ : Bool} {ψ : QS n}
    (hψ : g.toLinearMap ψ = (if b₀ then (-1 : ℂ) else 1) • ψ) :
    eigProj g b ψ = if b = b₀ then ψ else 0 := by
  rw [eigProj_apply, hψ, smul_smul]
  cases b <;> cases b₀ <;> simp <;> module

/-- Projective stabilizer syndrome measurement projector $\prod_{i=0}^{m-1} \Pi(g_i, \sigma_i)$.
-/
noncomputable def syndromeProjector {n m : ℕ} (gen : Fin m → PauliOp n) (syn : Fin m → Bool) :
    QS n →ₗ[ℂ] QS n :=
  (List.finRange m).foldr (fun i acc ↦ eigProj (gen i) (syn i) ∘ₗ acc) LinearMap.id

lemma syndromeProjector_def {n m : ℕ} (gen : Fin m → PauliOp n) (syn : Fin m → Bool) :
    syndromeProjector gen syn =
      (List.finRange m).foldr (fun i acc ↦ eigProj (gen i) (syn i) ∘ₗ acc) LinearMap.id := by rfl

private lemma pauli_comm_eigProj {n : ℕ} {g s : PauliOp n} (b : Bool) (h : Commute g s) :
    s.toLinearMap ∘ₗ eigProj g b = eigProj g b ∘ₗ s.toLinearMap := by
  apply LinearMap.ext; intro ψ
  have hgs : s.toLinearMap ∘ₗ g.toLinearMap = g.toLinearMap ∘ₗ s.toLinearMap := by
    rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul, h.eq]
  have hgsψ : s.toLinearMap (g.toLinearMap ψ) = g.toLinearMap (s.toLinearMap ψ) := by
    simpa [LinearMap.comp_apply] using DFunLike.congr_fun hgs ψ
  simp only [LinearMap.comp_apply, eigProj_apply, map_smul, map_add, hgsψ]

private lemma eigProj_mem_gen_eigen {n : ℕ} {g : PauliOp n} (hg : g * g = 1) (b : Bool)
    (ψ : QS n) :
    g.toLinearMap (eigProj g b ψ) = (if b then (-1 : ℂ) else 1) • eigProj g b ψ := by
  have hgg : g.toLinearMap (g.toLinearMap ψ) = ψ := by
    rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, hg, map_one]; rfl
  ext y
  simp only [eigProj_apply, map_smul, map_add, hgg, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  cases b <;> simp <;> ring

private lemma gen_mul_self {n m : ℕ} {S : StabilizerCode n} {gen : Fin m → PauliOp n}
    (hgen : Subgroup.closure (Set.range gen) = S.subgroup) (i : Fin m) :
    gen i * gen i = 1 :=
  S.sq_eq_one_of_mem (hgen ▸ Subgroup.subset_closure ⟨i, rfl⟩)

private lemma gen_pairwise_comm {n m : ℕ} {S : StabilizerCode n} {gen : Fin m → PauliOp n}
    (hgen : Subgroup.closure (Set.range gen) = S.subgroup) (i j : Fin m) :
    Commute (gen i) (gen j) :=
  S.comm _ (hgen ▸ Subgroup.subset_closure ⟨i, rfl⟩) _
    (hgen ▸ Subgroup.subset_closure ⟨j, rfl⟩)

private lemma syndromeProjector_eigen {n m : ℕ} {S : StabilizerCode n}
    {gen : Fin m → PauliOp n} (hgen : Subgroup.closure (Set.range gen) = S.subgroup)
    (syn : Fin m → Bool) (ψ : QS n) (i : Fin m) :
    (gen i).toLinearMap (syndromeProjector gen syn ψ) =
      (if syn i then (-1 : ℂ) else 1) • syndromeProjector gen syn ψ := by
  have hmem : i ∈ List.finRange m := List.mem_finRange i
  have hgen_comm : ∀ j, Commute (gen j) (gen i) := fun j ↦ gen_pairwise_comm hgen j i
  have hproj : ∀ l : List (Fin m), i ∈ l →
      (gen i).toLinearMap (l.foldr (fun j acc ↦ eigProj (gen j) (syn j) ∘ₗ acc)
        LinearMap.id ψ) =
      (if syn i then (-1 : ℂ) else 1) •
        l.foldr (fun j acc ↦ eigProj (gen j) (syn j) ∘ₗ acc) LinearMap.id ψ := by
    intro l hl
    induction l with
    | nil => simp at hl
    | cons a rest ih =>
      simp only [List.foldr_cons, LinearMap.comp_apply]
      rcases List.mem_cons.mp hl with rfl | hr
      · rw [eigProj_mem_gen_eigen (gen_mul_self hgen i)]
      · have hcomm_e := pauli_comm_eigProj (g := gen a) (syn a) (hgen_comm a)
        rw [← LinearMap.comp_apply (gen i).toLinearMap, hcomm_e, LinearMap.comp_apply, ih hr,
          map_smul]
  exact hproj (List.finRange m) hmem

lemma foldr_eigProj_of_eigen {n m : ℕ} {gen : Fin m → PauliOp n}
    {σ : Fin m → Bool} {ψ : QS n}
    (hψ : ∀ i, (gen i).toLinearMap ψ = (if σ i then (-1 : ℂ) else 1) • ψ)
    (l : List (Fin m)) (syn : Fin m → Bool) :
    l.foldr (fun i acc ↦ eigProj (gen i) (syn i) ∘ₗ acc) LinearMap.id ψ =
      if ∀ i ∈ l, syn i = σ i then ψ else 0 := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldr_cons, LinearMap.comp_apply, ih]
    by_cases hrest : ∀ i ∈ rest, syn i = σ i
    · rw [ite_eq_left hrest, eigProj_apply_of_eigen (hψ a)]
      by_cases ha : syn a = σ a
      · have hall : ∀ i ∈ a :: rest, syn i = σ i := fun i hi ↦ by
          rcases List.mem_cons.mp hi with rfl | hir
          · exact ha
          · exact hrest i hir
        rw [ite_eq_left ha, ite_eq_left hall]
      · have nhall : ¬ ∀ i ∈ a :: rest, syn i = σ i := fun h ↦ ha (h a List.mem_cons_self)
        rw [ite_eq_right ha, ite_eq_right nhall]
    · have nhall : ¬ ∀ i ∈ a :: rest, syn i = σ i :=
        fun h ↦ hrest fun i hi ↦ h i (List.mem_cons_of_mem a hi)
      rw [ite_eq_right hrest, map_zero, ite_eq_right nhall]

private lemma pauliProd_twirl_sum_eq {n : ℕ} (S : StabilizerCode n) {s : PauliOp n}
    (hs : s ∈ S.subgroup) :
    (∑ x : Fin n → Bool, ∑ z : Fin n → Bool,
      ((⟨0, x, z⟩ : PauliOp n) * s * (⟨0, x, z⟩ : PauliOp n)⁻¹).toLinearMap) =
      if s = 1 then (4 ^ n : ℂ) • LinearMap.id else 0 := by
  by_cases hs1 : s = 1
  · subst hs1
    simp only [mul_one, mul_inv_cancel, map_one, Module.End.one_eq_id, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, ↓reduceIte]
    rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← Nat.cast_mul,
      ← mul_pow]
    norm_num
  · rw [ite_eq_right hs1]
    have hneq : ¬ (s.xVec = (fun _ ↦ false) ∧ s.zVec = (fun _ ↦ false)) := fun ⟨hx, hz⟩ ↦
      hs1 (S.eq_one_of_mem_of_xVec_zVec hs hx hz)
    have hex : ∃ j₀ : Fin n, s.xVec j₀ = true ∨ s.zVec j₀ = true := by
      by_contra hno; apply hneq; push Not at hno
      exact ⟨funext fun j ↦ Bool.eq_false_iff.mpr (hno j).1,
        funext fun j ↦ Bool.eq_false_iff.mpr (hno j).2⟩
    obtain ⟨j₀, hj₀⟩ := hex
    let Q₀ : PauliOp n := if s.zVec j₀ then pauliX j₀ else pauliZ j₀
    have hna : ¬ Commute Q₀ s := by
      rw [PauliOp.commute_iff]
      have hsum : (∑ j : Fin n,
          ((if Q₀.xVec j then (1 : ZMod 2) else 0) * (if s.zVec j then 1 else 0) +
            (if Q₀.zVec j then 1 else 0) * (if s.xVec j then 1 else 0))) = 1 := by
        rw [Finset.sum_eq_single j₀]
        · by_cases hzb : s.zVec j₀
          · simp [Q₀, hzb]
          · have hx : s.xVec j₀ = true := hj₀.resolve_right hzb
            simp [Q₀, hzb, hx]
        · intro j _ hj
          by_cases hzb : s.zVec j₀ <;> simp [Q₀, hzb, hj]
        · intro hbad; exact absurd (Finset.mem_univ j₀) hbad
      rw [hsum]; exact one_ne_zero
    have hQ₀ : Q₀ * s = negOne * (s * Q₀) :=
      (PauliOp.commute_or_anticommute Q₀ s).resolve_left hna
    let e : (Fin n → Bool) × (Fin n → Bool) ≃ (Fin n → Bool) × (Fin n → Bool) :=
      { toFun := fun xz ↦ (fun j ↦ xor (xz.1 j) (Q₀.xVec j), fun j ↦ xor (xz.2 j) (Q₀.zVec j))
        invFun := fun xz ↦ (fun j ↦ xor (xz.1 j) (Q₀.xVec j), fun j ↦ xor (xz.2 j) (Q₀.zVec j))
        left_inv := fun ⟨x, z⟩ ↦ by ext j <;> simp
        right_inv := fun ⟨x, z⟩ ↦ by ext j <;> simp }
    let sumT := ∑ p : (Fin n → Bool) × (Fin n → Bool),
      ((⟨0, p.1, p.2⟩ : PauliOp n) * s * (⟨0, p.1, p.2⟩ : PauliOp n)⁻¹).toLinearMap
    have heq_sum : sumT =
        ∑ x : Fin n → Bool, ∑ z : Fin n → Bool,
          ((⟨0, x, z⟩ : PauliOp n) * s * (⟨0, x, z⟩ : PauliOp n)⁻¹).toLinearMap :=
      Fintype.sum_prod_type _
    have hcomm_phase : ∀ (α : ZMod 4) (A : PauliOp n), phasePow α * A = A * phasePow α :=
      fun α A ↦ by ext <;> simp [add_comm]
    have hshift : ∀ p : (Fin n → Bool) × (Fin n → Bool),
        ((⟨0, (e p).1, (e p).2⟩ : PauliOp n) * s * (⟨0, (e p).1, (e p).2⟩ : PauliOp n)⁻¹) =
          negOne * ((⟨0, p.1, p.2⟩ : PauliOp n) * s * (⟨0, p.1, p.2⟩ : PauliOp n)⁻¹) := fun p ↦ by
      let P : PauliOp n := ⟨0, p.1, p.2⟩
      let Pe : PauliOp n := ⟨0, (e p).1, (e p).2⟩
      have hPe : ∃ α : ZMod 4, Pe = phasePow α * (P * Q₀) := by
        refine ⟨Pe.phase - (P * Q₀).phase, ?_⟩
        refine PauliOp.ext (by simp [Pe]; ring) (funext fun j ↦ by simp [Pe, P, e])
          (funext fun j ↦ by simp [Pe, P, e])
      obtain ⟨α, hPe_eq⟩ := hPe
      calc Pe * s * Pe⁻¹
          = (phasePow α * (P * Q₀)) * s * (phasePow α * (P * Q₀))⁻¹ := by rw [hPe_eq]
        _ = phasePow α * ((P * Q₀) * s * (P * Q₀)⁻¹) * (phasePow α)⁻¹ := by
            rw [mul_inv_rev]; group
        _ = ((P * Q₀) * s * (P * Q₀)⁻¹) * (phasePow α * (phasePow α)⁻¹) := by
            rw [hcomm_phase]; group
        _ = P * (Q₀ * s * Q₀⁻¹) * P⁻¹ := by
            rw [mul_inv_cancel, mul_one, mul_inv_rev]; group
        _ = P * (negOne * s) * P⁻¹ := by
            rw [hQ₀, mul_assoc negOne (s * Q₀) Q₀⁻¹, mul_assoc s Q₀ Q₀⁻¹, mul_inv_cancel, mul_one]
        _ = negOne * (P * s * P⁻¹) := by
            calc P * (negOne * s) * P⁻¹ = (P * negOne) * s * P⁻¹ := by group
              _ = (negOne * P) * s * P⁻¹ := by rw [negOne_mul_comm]
              _ = negOne * (P * s * P⁻¹) := by group
    have hneg : sumT = -sumT := by
      calc sumT = ∑ p : (Fin n → Bool) × (Fin n → Bool),
            ((⟨0, (e p).1, (e p).2⟩ : PauliOp n) * s *
              (⟨0, (e p).1, (e p).2⟩ : PauliOp n)⁻¹).toLinearMap :=
            (Equiv.sum_comp e _).symm
        _ = ∑ p : (Fin n → Bool) × (Fin n → Bool),
            (-1 : ℂ) • ((⟨0, p.1, p.2⟩ : PauliOp n) * s *
              (⟨0, p.1, p.2⟩ : PauliOp n)⁻¹).toLinearMap := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [hshift p, map_mul, negOne_def, phasePow_toLinearMap, phaseFactor_two,
              Module.End.mul_eq_comp, LinearMap.smul_comp, LinearMap.id_comp]
        _ = -sumT := by rw [← Finset.smul_sum]; simp [sumT]
    have hzero : (2 : ℂ) • sumT = 0 := by
      rw [two_smul]; conv_rhs => rw [← add_neg_cancel sumT]
      conv_lhs => rhs; rw [hneg]
    rw [← heq_sum]
    exact (smul_eq_zero.mp hzero).resolve_left two_ne_zero

/-- Completeness of projective stabilizer syndrome extraction: whenever `syndromeProjector gen syn
ψ ≠ 0`, there exists a Pauli operator `E : PauliOp n` realizing `genSyndrome gen E = syn` such
that `E⁻¹.toLinearMap (syndromeProjector gen syn ψ)` lies in `S.codespace`. -/
theorem syndromeProjector_realizes {n m : ℕ} {S : StabilizerCode n}
    {gen : Fin m → PauliOp n} (hgen : Subgroup.closure (Set.range gen) = S.subgroup)
    (syn : Fin m → Bool) (ψ : QS n) (hne : syndromeProjector gen syn ψ ≠ 0) :
    ∃ E : PauliOp n, genSyndrome gen E = syn ∧
      E⁻¹.toLinearMap (syndromeProjector gen syn ψ) ∈ S.codespace := by
  set v := syndromeProjector gen syn ψ
  have htwirl : (∑ x : Fin n → Bool, ∑ z : Fin n → Bool,
      ((⟨0, x, z⟩ : PauliOp n).toLinearMap ∘ₗ S.codespaceProjector ∘ₗ
        (⟨0, x, z⟩ : PauliOp n)⁻¹.toLinearMap)) =
      ((4 ^ n : ℂ) / Nat.card S.subgroup) • LinearMap.id := by
    rw [StabilizerCode.codespaceProjector_def]
    have hpull : ∀ x z : Fin n → Bool,
        ((⟨0, x, z⟩ : PauliOp n).toLinearMap ∘ₗ
          (((Nat.card S.subgroup : ℂ)⁻¹) • ∑ g : S.subgroup, g.1.toLinearMap) ∘ₗ
          (⟨0, x, z⟩ : PauliOp n)⁻¹.toLinearMap) =
        ((Nat.card S.subgroup : ℂ)⁻¹) • ∑ g : S.subgroup,
          ((⟨0, x, z⟩ : PauliOp n) * g.1 * (⟨0, x, z⟩ : PauliOp n)⁻¹).toLinearMap := by
      intro x z
      apply LinearMap.ext; intro φ
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul,
        map_sum]
      refine congrArg _ (Finset.sum_congr rfl fun g _ ↦ ?_)
      rw [mul_toLinearMap_apply, mul_toLinearMap_apply]
    simp_rw [hpull, ← Finset.smul_sum]
    have hswap : (∑ x : Fin n → Bool, ∑ z : Fin n → Bool, ∑ g : S.subgroup,
        ((⟨0, x, z⟩ : PauliOp n) * g.1 * (⟨0, x, z⟩ : PauliOp n)⁻¹).toLinearMap) =
        ∑ g : S.subgroup, ∑ x : Fin n → Bool, ∑ z : Fin n → Bool,
          ((⟨0, x, z⟩ : PauliOp n) * g.1 * (⟨0, x, z⟩ : PauliOp n)⁻¹).toLinearMap := by
      calc (∑ x : Fin n → Bool, ∑ z : Fin n → Bool, ∑ g : S.subgroup,
              ((⟨0, x, z⟩ : PauliOp n) * g.1 * (⟨0, x, z⟩ : PauliOp n)⁻¹).toLinearMap)
          = ∑ x : Fin n → Bool, ∑ g : S.subgroup, ∑ z : Fin n → Bool,
              ((⟨0, x, z⟩ : PauliOp n) * g.1 * (⟨0, x, z⟩ : PauliOp n)⁻¹).toLinearMap :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ g : S.subgroup, ∑ x : Fin n → Bool, ∑ z : Fin n → Bool,
              ((⟨0, x, z⟩ : PauliOp n) * g.1 * (⟨0, x, z⟩ : PauliOp n)⁻¹).toLinearMap :=
              Finset.sum_comm
    rw [hswap]
    simp_rw [fun g : S.subgroup ↦ pauliProd_twirl_sum_eq S g.2]
    rw [Finset.sum_eq_single (1 : S.subgroup)]
    · rw [OneMemClass.coe_one, ite_eq_left rfl, smul_smul, div_eq_inv_mul, mul_comm]
    · intro g _ hg1
      split_ifs with h <;> [exact absurd (Subtype.ext h) hg1; rfl]
    · intro hbad; exact absurd (Finset.mem_univ (1 : S.subgroup)) hbad
  have hcard_pos : (Nat.card S.subgroup : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_pos_iff.mpr ⟨⟨1, S.subgroup.one_mem⟩, Finite.of_fintype _⟩).ne'
  have hc_ne : ((4 ^ n : ℂ) / Nat.card S.subgroup) ≠ 0 :=
    div_ne_zero (pow_ne_zero n (by norm_num)) hcard_pos
  have hv_ne : (((4 ^ n : ℂ) / Nat.card S.subgroup) • v) ≠ 0 := smul_ne_zero hc_ne hne
  have htwirl_v := DFunLike.congr_fun htwirl v
  rw [LinearMap.smul_apply, LinearMap.id_apply] at htwirl_v
  have hex : ∃ x z : Fin n → Bool,
      S.codespaceProjector ((⟨0, x, z⟩ : PauliOp n)⁻¹.toLinearMap v) ≠ 0 := by
    by_contra hno
    push Not at hno
    have hzero : (∑ x : Fin n → Bool, ∑ z : Fin n → Bool,
        ((⟨0, x, z⟩ : PauliOp n).toLinearMap (S.codespaceProjector
          ((⟨0, x, z⟩ : PauliOp n)⁻¹.toLinearMap v)))) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun z _ ↦ by
        rw [hno x z, map_zero]
    have hsum_v : (∑ x : Fin n → Bool, ∑ z : Fin n → Bool,
        ((⟨0, x, z⟩ : PauliOp n).toLinearMap ∘ₗ S.codespaceProjector ∘ₗ
          (⟨0, x, z⟩ : PauliOp n)⁻¹.toLinearMap)) v = 0 := by
      simp only [LinearMap.sum_apply, LinearMap.comp_apply]; exact hzero
    rw [htwirl_v] at hsum_v
    exact hv_ne hsum_v
  obtain ⟨x₀, z₀, hw_ne⟩ := hex
  let E : PauliOp n := ⟨0, x₀, z₀⟩
  let w := S.codespaceProjector (E⁻¹.toLinearMap v)
  have hsyn : genSyndrome gen E = syn := by
    ext i
    have hi_sub : gen i ∈ S.subgroup := hgen ▸ Subgroup.subset_closure ⟨i, rfl⟩
    have hfix_w : (gen i).toLinearMap w = w := S.codespaceProjector_mem_codespace _ (gen i) hi_sub
    have hcomm_proj : (gen i).toLinearMap ∘ₗ S.codespaceProjector =
        S.codespaceProjector ∘ₗ (gen i).toLinearMap := by
      rw [StabilizerCode.codespaceProjector_def, LinearMap.comp_smul, LinearMap.smul_comp]
      congr 1
      apply LinearMap.ext; intro φ
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [mul_toLinearMap_apply, mul_toLinearMap_apply, (S.comm _ hi_sub _ s.2).eq]
    have heig_v : (gen i).toLinearMap v = (if syn i then (-1 : ℂ) else 1) • v :=
      syndromeProjector_eigen hgen syn ψ i
    have hconj_E : gen i * E⁻¹ = (if genSyndrome gen E i then negOne else 1) * (E⁻¹ * gen i) := by
      rw [genSyndrome_def]
      rcases PauliOp.commute_or_anticommute (gen i) E⁻¹ with hc | ha
      · have hcE : Commute E (gen i) :=
          (commute_inv_left_iff E (gen i)).mp (show Commute E⁻¹ (gen i) from hc.symm)
        simp [hcE.eq, hc]
      · have hnaE : E * gen i ≠ gen i * E := fun heq ↦ by
          have hc' : Commute (gen i) E⁻¹ :=
            ((commute_inv_left_iff E (gen i)).mpr (show Commute E (gen i) from heq)).symm
          have := mul_right_cancel ((one_mul (E⁻¹ * gen i)).trans (hc'.eq.symm.trans ha))
          exact negOne_ne_one this.symm
        simp [hnaE, ha]
    have heig_Ev : (gen i).toLinearMap (E⁻¹.toLinearMap v) =
        ((if genSyndrome gen E i then (-1 : ℂ) else 1) *
          (if syn i then (-1 : ℂ) else 1)) • E⁻¹.toLinearMap v := by
      rw [mul_toLinearMap_apply, hconj_E, ← mul_toLinearMap_apply, ← mul_toLinearMap_apply,
        heig_v, map_smul, map_smul]
      cases genSyndrome gen E i <;> cases syn i <;>
        simp [negOne_def, phasePow_toLinearMap]
    have hw_eq : (gen i).toLinearMap w =
        ((if genSyndrome gen E i then (-1 : ℂ) else 1) *
          (if syn i then (-1 : ℂ) else 1)) • w := by
      change (gen i).toLinearMap (S.codespaceProjector (E⁻¹.toLinearMap v)) = _
      rw [← LinearMap.comp_apply, hcomm_proj, LinearMap.comp_apply, heig_Ev, map_smul]
    have hdiff : (((if genSyndrome gen E i then (-1 : ℂ) else 1) *
        (if syn i then (-1 : ℂ) else 1)) - 1) • w = 0 := by
      rw [sub_smul, one_smul, ← hw_eq, hfix_w, sub_self]
    have hsc := (smul_eq_zero.mp hdiff).resolve_right hw_ne
    cases hge : genSyndrome gen E i <;> cases hsy : syn i <;> simp [hge, hsy] at hsc ⊢
    all_goals norm_num at hsc
  refine ⟨E, hsyn, ?_⟩
  intro s hs
  rw [← hgen] at hs
  induction hs using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩
    have heig_v := syndromeProjector_eigen hgen syn ψ i
    change (gen i).toLinearMap v = (if syn i then (-1 : ℂ) else 1) • v at heig_v
    have hc : gen i * E⁻¹ = (if syn i then negOne else 1) * (E⁻¹ * gen i) := by
      have hsi := congrFun hsyn i
      rw [genSyndrome_def] at hsi
      rcases PauliOp.commute_or_anticommute (gen i) E⁻¹ with hc | ha
      · have hcE : Commute E (gen i) :=
          (commute_inv_left_iff E (gen i)).mp (show Commute E⁻¹ (gen i) from hc.symm)
        have hsf : syn i = false := by rw [← hsi, decide_eq_false_iff_not, not_not]; exact hcE.eq
        rw [hsf]; simp [hc]
      · have hnaE : E * gen i ≠ gen i * E := fun heq ↦ by
          have hc' : Commute (gen i) E⁻¹ :=
            ((commute_inv_left_iff E (gen i)).mpr (show Commute E (gen i) from heq)).symm
          have := mul_right_cancel ((one_mul (E⁻¹ * gen i)).trans (hc'.eq.symm.trans ha))
          exact negOne_ne_one this.symm
        have hst : syn i = true := by rw [← hsi]; simp [hnaE]
        rw [hst]; simp [ha]
    rw [mul_toLinearMap_apply, hc, ← mul_toLinearMap_apply, ← mul_toLinearMap_apply, heig_v,
      map_smul, map_smul]
    cases syn i <;> simp [negOne_def, phasePow_toLinearMap]
  | one => simp
  | mul x y _ _ ihx ihy => rw [← mul_toLinearMap_apply x y, ihy, ihx]
  | inv x _ ihx =>
    have h2 : x⁻¹.toLinearMap (E⁻¹.toLinearMap v) =
        x⁻¹.toLinearMap (x.toLinearMap (E⁻¹.toLinearMap v)) := by rw [ihx]
    rw [mul_toLinearMap_apply x⁻¹ x, inv_mul_cancel, map_one, Module.End.one_eq_id,
      LinearMap.id_apply] at h2
    exact h2

/-- Lookup-table Pauli correction returning `1` on the zero syndrome and a minimum-weight Pauli
operator matching `syn` otherwise. -/
noncomputable def lookupDecode {n m : ℕ} (gen : Fin m → PauliOp n) (syn : Fin m → Bool) :
    PauliOp n :=
  if syn = fun _ ↦ false then 1 else minWeightPauli (fun E ↦ genSyndrome gen E = syn)

theorem lookupDecode_spec {n m : ℕ} (gen : Fin m → PauliOp n) {E : PauliOp n} :
    genSyndrome gen (lookupDecode gen (genSyndrome gen E)) = genSyndrome gen E ∧
      (lookupDecode gen (genSyndrome gen E)).weight ≤ E.weight := by
  rw [lookupDecode]
  split_ifs with h0
  · exact ⟨(genSyndrome_one gen).trans h0.symm, by simp⟩
  · exact minWeightPauli_spec (fun G ↦ genSyndrome gen G = genSyndrome gen E) rfl

@[simp] lemma lookupDecode_zero {n m : ℕ} (gen : Fin m → PauliOp n) :
    lookupDecode gen (fun _ ↦ false) = 1 := by
  simp [lookupDecode]

/-- Single round of sequential stabilizer extraction on `gen : Fin m → PauliOp n` with fault count
`faults ∈ {0, 1}`:
- `faults = 0`: exact stabilizer projection `syndromeProjector gen syn φ ≠ 0`;
- `faults = 1`: split at fault location `i₀` into prefix stabilizers `l_pre`, gate/measurement of
  `gen i₀` with Pauli data fault `F` (`F.weight ≤ 1`) either before or after projection and
  optional single-location outcome flip on `i₀`, and suffix stabilizers `l_post`. -/
@[expose] def SingleFaultRound {n m : ℕ} (gen : Fin m → PauliOp n)
    (faults : ℕ) (φ : QS n) (syn : Fin m → Bool) (φ' : QS n) : Prop :=
  (faults = 0 ∧ φ' = syndromeProjector gen syn φ ∧ φ' ≠ 0) ∨
  (faults = 1 ∧ ∃ (l_pre l_post : List (Fin m)) (i₀ : Fin m) (b_gate : Bool)
    (F : PauliOp n), F.weight ≤ 1 ∧
      (φ' = (l_post.foldr (fun i acc ↦ eigProj (gen i) (syn i) ∘ₗ acc) LinearMap.id)
        (eigProj (gen i₀) b_gate (F.toLinearMap
          ((l_pre.foldr (fun i acc ↦ eigProj (gen i) (syn i) ∘ₗ acc) LinearMap.id) φ))) ∨
       φ' = (l_post.foldr (fun i acc ↦ eigProj (gen i) (syn i) ∘ₗ acc) LinearMap.id)
        (F.toLinearMap (eigProj (gen i₀) b_gate
          ((l_pre.foldr (fun i acc ↦ eigProj (gen i) (syn i) ∘ₗ acc) LinearMap.id) φ)))) ∧
      φ' ≠ 0)

lemma singleFaultRound_of_zero {n m : ℕ} {gen : Fin m → PauliOp n}
    {φ φ' : QS n} {syn : Fin m → Bool}
    (hr : SingleFaultRound gen 0 φ syn φ') :
    φ' = syndromeProjector gen syn φ ∧ φ' ≠ 0 := by
  rcases hr with ⟨_, h1, h2⟩ | ⟨hbad, _⟩
  · exact ⟨h1, h2⟩
  · omega

lemma singleFaultRound_eigenstate {n m : ℕ} {gen : Fin m → PauliOp n}
    {σ syn : Fin m → Bool} {φ φ' : QS n}
    (heig : ∀ i, (gen i).toLinearMap φ = (if σ i then (-1 : ℂ) else 1) • φ)
    {faults : ℕ} (hr : SingleFaultRound gen faults φ syn φ') :
    (faults = 0 ∧ syn = σ ∧ φ' = φ) ∨
      (faults = 1 ∧ ∃ F : PauliOp n, F.weight ≤ 1 ∧ φ' = F.toLinearMap φ) := by
  rcases hr with ⟨rfl, rfl, hne⟩ | ⟨rfl, l_pre, l_post, i₀, b_gate, F, hF, hbranch, hne⟩
  · left
    have hfold := foldr_eigProj_of_eigen heig (List.finRange m) syn
    rw [syndromeProjector_def] at hne ⊢
    rw [hfold] at hne ⊢
    split_ifs at hne with hsyn
    · exact ⟨rfl, funext fun i ↦ hsyn i (List.mem_finRange i), ite_eq_left hsyn⟩
    · exact absurd rfl hne
  · right
    have heig_F : ∀ i, (gen i).toLinearMap (F.toLinearMap φ) =
        (if xor (σ i) (genSyndrome gen F i) then (-1 : ℂ) else 1) • F.toLinearMap φ := by
      intro i
      have hcomm : gen i * F = (if genSyndrome gen F i then negOne else 1) * (F * gen i) := by
        rw [genSyndrome_def]
        rcases PauliOp.commute_or_anticommute F (gen i) with hc | ha
        · simp [hc]
        · have hne' : F * gen i ≠ gen i * F := fun heq ↦ by
            have := mul_right_cancel ((one_mul (gen i * F)).trans (heq.symm.trans ha))
            exact negOne_ne_one this.symm
          have hanti : gen i * F = negOne * (F * gen i) := by
            calc gen i * F = (negOne * negOne) * (gen i * F) := by rw [negOne_mul_negOne, one_mul]
              _ = negOne * (negOne * (gen i * F)) := by group
              _ = negOne * (F * gen i) := by rw [← ha]
          rw [decide_eq_true hne', ite_eq_left rfl, hanti]
      rw [mul_toLinearMap_apply, hcomm, ← mul_toLinearMap_apply, ← mul_toLinearMap_apply,
        heig i, map_smul, map_smul]
      cases σ i <;> cases genSyndrome gen F i <;>
        simp [negOne_def, phasePow_toLinearMap]
    have hpre := foldr_eigProj_of_eigen heig l_pre syn
    rcases hbranch with rfl | rfl
    · rw [hpre] at hne ⊢
      split_ifs at hne ⊢ with h1
      · rw [eigProj_apply_of_eigen (heig_F i₀)] at hne ⊢
        split_ifs at hne ⊢ with h2
        · rw [foldr_eigProj_of_eigen heig_F l_post syn] at hne ⊢
          split_ifs at hne ⊢ with h3
          · exact ⟨rfl, F, hF, rfl⟩
          · exact absurd rfl hne
        · simp only [map_zero, ne_eq, not_true_eq_false] at hne
      · simp only [map_zero, ne_eq, not_true_eq_false] at hne
    · rw [hpre] at hne ⊢
      split_ifs at hne ⊢ with h1
      · rw [eigProj_apply_of_eigen (heig i₀)] at hne ⊢
        split_ifs at hne ⊢ with h2
        · rw [foldr_eigProj_of_eigen heig_F l_post syn] at hne ⊢
          split_ifs at hne ⊢ with h3
          · exact ⟨rfl, F, hF, rfl⟩
          · exact absurd rfl hne
        · simp only [map_zero, ne_eq, not_true_eq_false] at hne
      · simp only [map_zero, ne_eq, not_true_eq_false] at hne

lemma pauli_eigen_of_codespace_error {n m : ℕ} {S : StabilizerCode n}
    {gen : Fin m → PauliOp n} (hgen : Subgroup.closure (Set.range gen) = S.subgroup)
    {ψ : QS n} (hψ : ψ ∈ S.codespace) (E : PauliOp n) (i : Fin m) :
    (gen i).toLinearMap (E.toLinearMap ψ) =
      (if genSyndrome gen E i then (-1 : ℂ) else 1) • E.toLinearMap ψ := by
  have hcomm : gen i * E = (if genSyndrome gen E i then negOne else 1) * (E * gen i) := by
    rw [genSyndrome_def]
    rcases PauliOp.commute_or_anticommute E (gen i) with hc | ha
    · simp [hc]
    · have hne : E * gen i ≠ gen i * E := fun heq ↦ by
        have := mul_right_cancel ((one_mul (gen i * E)).trans (heq.symm.trans ha))
        exact negOne_ne_one this.symm
      have hanti : gen i * E = negOne * (E * gen i) := by
        calc gen i * E = negOne * (negOne * (gen i * E)) := by
              rw [← mul_assoc, negOne_mul_negOne, one_mul]
          _ = negOne * (E * gen i) := by rw [← ha]
      rw [decide_eq_true hne, ite_eq_left rfl, hanti]
  rw [mul_toLinearMap_apply, hcomm, ← mul_toLinearMap_apply, ← mul_toLinearMap_apply,
    hψ (gen i) (hgen ▸ Subgroup.subset_closure ⟨i, rfl⟩)]
  cases genSyndrome gen E i <;> simp [negOne_def, phasePow_toLinearMap]

end Algorithm3FTEC

end Papers.arxiv_2507_10395
