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
public import Papers.arxiv_2507_10395.ModifiedShorCircuit
public import Papers.arxiv_2507_10395.PauliGroup
public import Papers.arxiv_2507_10395.SmallCEBounds
public import Papers.arxiv_2507_10395.StabilizerCSSCodes

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup

/-!
# Modified Shor Syndrome Extraction Soundness and Fault-Tolerance

Formalization of the measurement soundness, hook-error fault tolerance, collective coherent
noise immunity, odd-weight stabilizer ancilla extension, and `[[4, 1, 2]]` circuit instantiation
for modified Shor syndrome extraction:

1. Exact post-Hadamard ancilla-outcome slice decomposition
   `modifiedShorFinalState_ancillaOutcomeSlice` (Appendix Eq. `\label{eq:modified_shor}` with
   prefactor $1 / (\sqrt{2} \cdot 2^{w-1}) = \sqrt{2} / 2^w$, proved equivalent in
   `sqrt_two_div_two_pow_eq`).
2. Born-rule projective measurement probabilities and undisturbed $+1$/$-1$ eigenstate soundness
   for both weight-$2w$ (`syndromeProb_false`, `syndromeProb_true`, `syndromeProb_false_of_fix`,
   `syndromeProb_true_of_neg`) and weight-$(2w - 1)$ CSS stabilizers
   (`oddWeightSyndromeProb_false`, `oddWeightSyndromeProb_true`,
   `oddWeightSyndromeProb_false_of_fix`, `oddWeightSyndromeProb_true_of_neg`) using a $w$-CE cat
   state (Theorem 9 `\label{thm-9}`).
3. Hook-error freedom (`hookError_dataPauli_weight_le_one`,
   `ancillaSingleFault_dataPauli_weight_le_one`,
   `oddWeightShor_ancillaSingleFault_dataPauli_weight_le_one`) and joint constant-excitation
   preservation both initially and after the extraction layer
   (`ccErrorOp_tensorDataAnc_ceCatState`, `ccErrorOp_fig3ExtractionLayer_tensorDataAnc_ceCatState`,
   `fig2_ceCSS412_circuit_sound`).

## Main declarations

- `ancillaOutcomeSlice`, `ancillaIZSign`, `modifiedShorOutcome`, `syndromeProb`, `dataPauli`,
  `IsSupportedOnSitePair`, `IsSupportedOnOddSitePair`: post-measurement slices, classical
  syndrome decoding, and coupled-pair fault support.
- `sqrt_two_div_two_pow_eq`, `modifiedShorFinalState_ancillaOutcomeSlice`, `syndromeProb_false`,
  `syndromeProb_true`, `syndromeProb_false_of_fix`, `syndromeProb_true_of_neg`: Appendix Eq.
  `\label{eq:modified_shor}` decomposition and even-weight projective measurement soundness
  (Theorem 9 `\label{thm-9}`).
- `conjControlledPauli`, `controlledSinglePauli_conj_pauli`, `hookError_dataPauli_weight_le_one`,
  `ancillaSingleFault_dataPauli_weight_le_one`, `tensorDataAnc_ceCatState_mem_fixedWeightSubspace`,
  `ccErrorOp_tensorDataAnc_ceCatState`: hook-error freedom and CC noise immunity.
- `oddWeightShorFinalState_ancillaOutcomeSlice`, `oddWeightSyndromeProb_false`,
  `oddWeightSyndromeProb_true`, `oddWeightSyndromeProb_false_of_fix`,
  `oddWeightSyndromeProb_true_of_neg`, `oddWeightShor_sound_and_cc_immune`,
  `oddWeightShor_ancillaSingleFault_dataPauli_weight_le_one`: odd-weight $(2w - 1)$ syndrome
  extraction soundness, CC noise immunity, and single-ancilla fault tolerance.
- `fig2_ceCSS412_circuit_sound`: `[[4, 1, 2]]` circuit instantiation.

## Source correspondence

- `arXiv:2507.10395v2`, Section III, Section V.B (Algorithm 1
  `\label{alg:modified_shor}`, Theorem 9 `\label{thm-9}` covering weight-$2w$ and $(2w-1)$ CSS
  stabilizers with a $w$-CE cat state), and Appendix Eq. `\label{eq:modified_shor}` (with
  prefactor $1 / (\sqrt{2} \cdot 2^{w-1}) = \sqrt{2} / 2^w$).
-/

public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2507_10395

open QuantumInformation
  (qubitBitWeight fixedWeightSubspace mem_fixedWeightSubspace_iff qubitBitWeight_def)

private lemma pauliXVec_phase {n : ℕ} (a : Fin n → ZMod 2) : (pauliXVec a).phase = 0 := by rfl
private lemma pauliXVec_xVec {n : ℕ} (a : Fin n → ZMod 2) (j : Fin n) :
    (pauliXVec a).xVec j = zmod2ToBool n a j := by rfl
private lemma pauliXVec_zVec {n : ℕ} (a : Fin n → ZMod 2) (j : Fin n) :
    (pauliXVec a).zVec j = false := by rfl

section TheoremNine

/-- Unnormalized post-measurement data state slice conditioned on ancilla outcome `a`. -/
noncomputable def ancillaOutcomeSlice {n w : ℕ}
    (Φ : QuantumInformation.QubitSpace (n + 2 * w)) (a : Fin (2 * w) → Bool) :
    QuantumInformation.QubitSpace n :=
  WithLp.toLp 2 fun x : Fin n → Bool ↦ Φ.ofLp (Fin.addCases x a)

@[simp, grind =] lemma ancillaOutcomeSlice_apply {n w : ℕ}
    (Φ : QuantumInformation.QubitSpace (n + 2 * w)) (a : Fin (2 * w) → Bool)
    (x : Fin n → Bool) :
    (ancillaOutcomeSlice Φ a).ofLp x = Φ.ofLp (Fin.addCases x a) := by rfl

/-- Phase sign $(-1)^{\sum_{j=0}^{w-1} a_{2j+1}}$ from $(I \otimes Z)^{\otimes w}$ on ancilla
bitstring `a`. -/
def ancillaIZSign {w : ℕ} (a : Fin (2 * w) → Bool) : ℂ :=
  ∏ j : Fin w, (QuantumInformation.bitSpin (a ⟨2 * j.1 + 1, by omega⟩) : ℂ)

/-- Classical syndrome bit decoded from ancilla $X$-basis outcome `a` and stabilizer sign `c`
($0 + c \bmod 2$ if $\mathrm{wt}(a)$ is even, $1 + c \bmod 2$ if $\mathrm{wt}(a)$ is odd). -/
def modifiedShorOutcome {w : ℕ} (c : Bool) (a : Fin (2 * w) → Bool) : Bool :=
  xor (!Even (qubitBitWeight a)) c

/-- Total Born probability of obtaining classical syndrome bit `outcome` on input state `ψ`. -/
noncomputable def syndromeProb {n w : ℕ} (q : Fin (2 * w) ↪ Fin n) (pX pZ : Fin (2 * w) → Bool)
    (c : Bool) (ψ : QuantumInformation.QubitSpace n) (outcome : Bool) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a : Fin (2 * w) → Bool ↦ modifiedShorOutcome c a = outcome),
    ‖ancillaOutcomeSlice (modifiedShorFinalState q pX pZ ψ) a‖ ^ 2

/-- Data-register restriction of a joint Pauli error `E : PauliOp (n + 2 * w)`. -/
def dataPauli {n w : ℕ} (E : PauliOp (n + 2 * w)) : PauliOp n where
  phase := 0; xVec i := E.xVec (dataIdx i); zVec i := E.zVec (dataIdx i)

/-- Predicate asserting a joint Pauli fault `E` is supported only on the single coupled pair
`{ancIdx k₀, dataIdx (q k₀)}`. -/
def IsSupportedOnSitePair {n w : ℕ} (q : Fin (2 * w) ↪ Fin n) (k₀ : Fin (2 * w))
    (E : PauliOp (n + 2 * w)) : Prop :=
  ∀ idx : Fin (n + 2 * w), idx ≠ ancIdx k₀ → idx ≠ dataIdx (q k₀) →
    E.xVec idx = false ∧ E.zVec idx = false

private lemma linearMapProd_controlled_tensorDataAnc_ket {n w r : ℕ}
    (f : Fin r → Fin (2 * w)) (d : Fin r → Fin n) (px pz : Fin r → Bool)
    (hd : ∀ a b, a ≠ b → d a ≠ d b) (ψ : QuantumInformation.QubitSpace n)
    (u : Fin (2 * w) → Bool) :
    (linearMapProd fun j : Fin r ↦
        controlledSinglePauli (ancIdx (f j)) (dataIdx (d j)) (px j) (pz j))
      (tensorDataAnc ψ (QuantumInformation.ket u)) =
      tensorDataAnc ((pauliProd fun j : Fin r ↦
          if u (f j) then singleSitePauli (d j) (px j) (pz j) else 1).toLinearMap ψ)
        (QuantumInformation.ket u) := by
  have hsingle : ∀ (k : Fin (2 * w)) (i : Fin n) (bx bz : Bool)
      (χ : QuantumInformation.QubitSpace n),
      controlledSinglePauli (ancIdx k) (dataIdx i) bx bz
        (tensorDataAnc χ (QuantumInformation.ket u)) =
        tensorDataAnc (if u k then (singleSitePauli i bx bz).toLinearMap χ else χ)
          (QuantumInformation.ket u) := fun k i bx bz χ ↦ by
    ext y
    rw [controlledSinglePauli_apply (ancIdx_ne_dataIdx k i),
      ← liftDataPauli_singleSitePauli (w := w), liftDataPauli_toLinearMap_tensorDataAnc,
      tensorDataAnc_apply, tensorDataAnc_apply, tensorDataAnc_apply, QuantumInformation.ket_apply]
    have hya : y (ancIdx k) = (y ∘ ancIdx) k := rfl
    by_cases hyu : y ∘ ancIdx = u
    · rw [hya, hyu]; simp only [↓reduceIte, mul_one]; cases u k <;> rfl
    · rw [ite_eq_right hyu]; split_ifs <;> simp
  induction r generalizing ψ with
  | zero => simp [linearMapProd, pauliProd]
  | succ r ih =>
    rw [linearMapProd, LinearMap.comp_apply, hsingle,
      ih (fun j ↦ f j.succ) (fun j ↦ d j.succ) (fun j ↦ px j.succ) (fun j ↦ pz j.succ)
        (fun a b hab ↦ hd a.succ b.succ (fun h ↦ hab (Fin.succ_injective _ h))), pauliProd_succ]
    have hcomm : Commute (if u (f 0) then singleSitePauli (d 0) (px 0) (pz 0) else 1)
        (pauliProd fun j : Fin r ↦
          if u (f j.succ) then singleSitePauli (d j.succ) (px j.succ) (pz j.succ) else 1) := by
      refine commute_pauliProd_of_forall _ _ fun j ↦ ?_
      split_ifs <;> [exact singleSitePauli_comm (hd 0 j.succ (Fin.succ_ne_zero j).symm) _ _ _ _;
        exact Commute.one_right _; exact Commute.one_left _; exact Commute.one_left _]
    rw [hcomm.eq, map_mul, mul_apply_eq_comp]; cases u (f 0) <;> simp

private lemma pauliProd_parity_filter {n : ℕ} (b : Bool) (w : ℕ) (g : Fin (2 * w) → PauliOp n) :
    pauliProd (fun k : Fin (2 * w) ↦ if decide (Even k.1) = b then g k else 1) =
      pauliProd (fun j : Fin w ↦
        g ⟨2 * j.1 + (if b then 0 else 1), by split_ifs <;> omega⟩) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    have h0e : Even (0 : Fin (2 * (w + 1))).1 := by simp only [Fin.val_zero]; decide
    have h1e : ¬ Even (1 : Fin (2 * (w + 1))).1 := by
      simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * (w + 1))]
    have hstep : (pauliProd fun j : Fin (2 * w) ↦
        if decide (Even j.succ.succ.1) = b then g j.succ.succ else 1) =
        pauliProd fun j : Fin (2 * w) ↦
          if decide (Even j.1) = b then g ⟨j.1 + 2, by omega⟩ else 1 := by
      congr 1; funext j
      rw [show (⟨j.1 + 2, by omega⟩ : Fin (2 * (w + 1))) = j.succ.succ from
          Fin.ext (by simp [Fin.val_succ]),
        show decide (Even j.succ.succ.1) = decide (Even j.1) by
          simp [Fin.val_succ, add_assoc, Nat.even_add]]
    have hl : (pauliProd fun k : Fin (2 * (w + 1)) ↦ if decide (Even k.1) = b then g k else 1) =
        (if decide (Even (0 : Fin (2 * (w + 1))).1) = b then g ⟨0, by omega⟩ else 1) *
          ((if decide (Even (1 : Fin (2 * (w + 1))).1) = b then g ⟨1, by omega⟩ else 1) *
            pauliProd (fun j : Fin (2 * w) ↦
              if decide (Even j.succ.succ.1) = b then g j.succ.succ else 1)) := by
      rw [pauliProd_succ, pauliProd_succ, Fin.succ_zero_eq_one]; rfl
    rw [hl, hstep, ih (fun j ↦ g ⟨j.1 + 2, by omega⟩), pauliProd_succ]
    cases b
    · simp only [h0e, h1e, decide_true, decide_false, Bool.true_eq_false, ↓reduceIte, one_mul]
      refine congrArg₂ (· * ·) (congrArg g (Fin.ext (by simp)))
        (congrArg pauliProd (funext fun j ↦ congrArg g (Fin.ext (by dsimp; omega))))
    · simp only [h0e, h1e, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, one_mul]
      refine congrArg₂ (· * ·) (congrArg g (Fin.ext (by simp)))
        (congrArg pauliProd (funext fun j ↦ congrArg g (Fin.ext (by dsimp; omega))))

private lemma pauliProd_odd_filter {n w : ℕ} (g : Fin (2 * w) → PauliOp n) :
    pauliProd (fun k : Fin (2 * w) ↦ if Odd k.1 then g k else 1) =
      pauliProd (fun j : Fin w ↦ g ⟨2 * j.1 + 1, by omega⟩) := by
  have heq : (fun k : Fin (2 * w) ↦ if Odd k.1 then g k else 1) =
      fun k : Fin (2 * w) ↦ if decide (Even k.1) = false then g k else 1 := by
    funext k; by_cases hk : Even k.1
    · simp [hk, Nat.not_odd_iff_even.mpr hk]
    · simp [hk, Nat.not_even_iff_odd.mp hk]
  rw [heq]; exact pauliProd_parity_filter false w g

private lemma pauliProd_even_filter {n w : ℕ} (g : Fin (2 * w) → PauliOp n) :
    pauliProd (fun k : Fin (2 * w) ↦ if Even k.1 then g k else 1) =
      pauliProd (fun j : Fin w ↦ g ⟨2 * j.1, by omega⟩) := by
  have heq : (fun k : Fin (2 * w) ↦ if Even k.1 then g k else 1) =
      fun k : Fin (2 * w) ↦ if decide (Even k.1) = true then g k else 1 := by
    funext k; by_cases hk : Even k.1 <;> simp [hk]
  rw [heq]; exact pauliProd_parity_filter true w g

/-- Action of `modifiedShorUnitary` on `tensorDataAnc ψ (ceCatState w)` producing the entangled
two-branch cat superposition prior to Hadamards. -/
theorem modifiedShorUnitary_tensorDataAnc_ceCatState {n w : ℕ} (q : Fin (2 * w) ↪ Fin n)
    (pX pZ : Fin (2 * w) → Bool) (c : Bool) (ψ : QuantumInformation.QubitSpace n) :
    modifiedShorUnitary q pX pZ (tensorDataAnc ψ (ceCatState w)) =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) •
        (tensorDataAnc ψ (QuantumInformation.ket (altBitPattern false)) +
          tensorDataAnc ((if c then (-1 : ℂ) else 1) •
            (signedSupportPauli q pX pZ c).toLinearMap ψ)
            (QuantumInformation.ket (altBitPattern true))) := by
  rw [ceCatState_def, tensorDataAnc_smul_right, tensorDataAnc_add_right, map_smul, map_add]
  congr 1
  have hF : modifiedShorUnitary q pX pZ
      (tensorDataAnc ψ (QuantumInformation.ket (altBitPattern false))) =
      tensorDataAnc ψ (QuantumInformation.ket (altBitPattern false)) := by
    rw [modifiedShorUnitary_def, LinearMap.comp_apply, controlledExtractionLayer_def,
      linearMapProd_controlled_tensorDataAnc_ket _ _ _ _ (fun a b hab h ↦ hab (q.injective h))]
    have hf : (fun j : Fin (2 * w) ↦ if altBitPattern false j then
        singleSitePauli (q j) (pX j) (pZ j) else 1) =
        fun j : Fin (2 * w) ↦ if Odd j.1 then singleSitePauli (q j) (pX j) (pZ j) else 1 := by
      funext j; by_cases hj : Even j.1
      · simp [altBitPattern_def, hj, Nat.not_odd_iff_even.mpr hj]
      · simp [altBitPattern_def, hj, Nat.not_even_iff_odd.mp hj]
    rw [hf, pauliProd_odd_filter, ← oddStepPauli_def]
    rw [dataCorrectionOp_def, liftDataPauli_toLinearMap_tensorDataAnc, ← mul_apply_eq_comp,
      ← map_mul, oddStepPauli_mul_self, map_one, one_apply_eq_self]
  have hT : modifiedShorUnitary q pX pZ
      (tensorDataAnc ψ (QuantumInformation.ket (altBitPattern true))) =
      tensorDataAnc ((if c then (-1 : ℂ) else 1) • (signedSupportPauli q pX pZ c).toLinearMap ψ)
        (QuantumInformation.ket (altBitPattern true)) := by
    rw [modifiedShorUnitary_def, LinearMap.comp_apply, controlledExtractionLayer_def,
      linearMapProd_controlled_tensorDataAnc_ket _ _ _ _ (fun a b hab h ↦ hab (q.injective h))]
    have hf : (fun j : Fin (2 * w) ↦ if altBitPattern true j then
        singleSitePauli (q j) (pX j) (pZ j) else 1) =
        fun j : Fin (2 * w) ↦ if Even j.1 then singleSitePauli (q j) (pX j) (pZ j) else 1 := by
      funext j; by_cases hj : Even j.1 <;> simp [altBitPattern_def, hj]
    rw [hf, pauliProd_even_filter, ← evenStepPauli_def]
    rw [dataCorrectionOp_def, liftDataPauli_toLinearMap_tensorDataAnc, ← mul_apply_eq_comp,
      ← map_mul, oddStepPauli_mul_evenStepPauli]
    have hsign : (if c then (-1 : ℂ) else 1) • (signedSupportPauli q pX pZ c).toLinearMap ψ =
        (supportPauliProd q pX pZ).toLinearMap ψ := by
      rw [signedSupportPauli_def]; cases c
      · simp
      · simp only [↓reduceIte, negOne_def, map_mul, phasePow_toLinearMap, phaseFactor_two,
          mul_apply_eq_comp, LinearMap.smul_apply, LinearMap.id_apply, smul_smul]; norm_num
    rw [hsign]
  rw [hF, hT]

private noncomputable def ancProdState {n m : ℕ} (χ : QuantumInformation.QubitSpace n)
    (f : Fin m → Bool → ℂ) : QuantumInformation.QubitSpace (n + m) :=
  WithLp.toLp 2 fun y ↦ χ.ofLp (y ∘ Fin.castAdd m) * ∏ k : Fin m, f k (y (Fin.natAdd n k))

private lemma hadamardOp_ancProdState {n m : ℕ} (χ : QuantumInformation.QubitSpace n)
    (f : Fin m → Bool → ℂ) (k : Fin m) :
    hadamardOp (Fin.natAdd n k) (ancProdState χ f) =
      ancProdState χ (Function.update f k fun b ↦ (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) *
        (f k (!b) + (QuantumInformation.bitSpin b : ℂ) * f k b)) := by
  apply PiLp.ext; intro y; rw [hadamardOp_apply]
  have hd : QuantumInformation.bitFlip (Fin.natAdd n k) y ∘ Fin.castAdd m =
      y ∘ Fin.castAdd m := by
    ext i; exact QuantumInformation.bitFlip_ne y (by simp [Fin.ext_iff]; omega)
  have hp1 : (∏ j ∈ Finset.univ.erase k,
      f j (QuantumInformation.bitFlip (Fin.natAdd n k) y (Fin.natAdd n j))) =
      ∏ j ∈ Finset.univ.erase k, f j (y (Fin.natAdd n j)) :=
    Finset.prod_congr rfl fun j hj ↦ by
      rw [QuantumInformation.bitFlip_ne y (fun h ↦ Finset.ne_of_mem_erase hj (Fin.ext (by
        have hv := congrArg Fin.val h; simp at hv; omega)))]
  have hp2 : (∏ j ∈ Finset.univ.erase k,
      Function.update f k (fun b ↦ (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) *
        (f k (!b) + (QuantumInformation.bitSpin b : ℂ) * f k b)) j (y (Fin.natAdd n j))) =
      ∏ j ∈ Finset.univ.erase k, f j (y (Fin.natAdd n j)) :=
    Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  change (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) *
      (χ.ofLp (QuantumInformation.bitFlip (Fin.natAdd n k) y ∘ Fin.castAdd m) *
        (∏ j : Fin m, f j (QuantumInformation.bitFlip (Fin.natAdd n k) y (Fin.natAdd n j))) +
      (QuantumInformation.bitSpin (y (Fin.natAdd n k)) : ℂ) *
        (χ.ofLp (y ∘ Fin.castAdd m) * ∏ j : Fin m, f j (y (Fin.natAdd n j)))) =
    χ.ofLp (y ∘ Fin.castAdd m) *
      ∏ j : Fin m, Function.update f k (fun b ↦ (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) *
        (f k (!b) + (QuantumInformation.bitSpin b : ℂ) * f k b)) j (y (Fin.natAdd n j))
  rw [hd, ← Finset.mul_prod_erase Finset.univ (fun j ↦
      f j (QuantumInformation.bitFlip (Fin.natAdd n k) y (Fin.natAdd n j))) (Finset.mem_univ k),
    QuantumInformation.bitFlip_same, hp1,
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ f j (y (Fin.natAdd n j))) (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self, hp2]; ring

private lemma linearMapProd_hadamardOp_ancProdState {n m r : ℕ} (emb : Fin r ↪ Fin m)
    (χ : QuantumInformation.QubitSpace n) (f : Fin m → Bool → ℂ) :
    (linearMapProd fun j : Fin r ↦ hadamardOp (Fin.natAdd n (emb j))) (ancProdState χ f) =
      ancProdState χ (fun k b ↦ if ∃ j : Fin r, emb j = k then
        (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) *
          (f k (!b) + (QuantumInformation.bitSpin b : ℂ) * f k b) else f k b) := by
  induction r generalizing f with
  | zero => simp [linearMapProd]
  | succ r ih =>
    let emb' : Fin r ↪ Fin m :=
      ⟨fun j ↦ emb j.succ, fun _ _ h ↦ Fin.succ_injective _ (emb.injective h)⟩
    have hcomp : (linearMapProd fun j : Fin (r + 1) ↦ hadamardOp (Fin.natAdd n (emb j)))
        (ancProdState χ f) = (linearMapProd fun j : Fin r ↦ hadamardOp (Fin.natAdd n (emb' j)))
          (hadamardOp (Fin.natAdd n (emb 0)) (ancProdState χ f)) := rfl
    rw [hcomp, hadamardOp_ancProdState, ih emb']; congr 1; funext k b
    simp only [Fin.exists_fin_succ]
    by_cases hk0 : emb 0 = k
    · subst hk0
      have hno : ¬ ∃ j : Fin r, emb' j = emb 0 :=
        fun ⟨j, hj⟩ ↦ Fin.succ_ne_zero j (emb.injective hj)
      simp [hno]
    · have hexb : (∃ j : Fin r, emb' j = k) ↔ ∃ j : Fin r, emb j.succ = k := Iff.rfl
      simp [hk0, Function.update_of_ne (Ne.symm hk0), hexb]

private lemma ancillaHadamardAll_tensorDataAnc_ket {n w : ℕ}
    (χ : QuantumInformation.QubitSpace n) (u a : Fin (2 * w) → Bool) (x : Fin n → Bool) :
    (ancillaHadamardAll n w (tensorDataAnc χ (QuantumInformation.ket u))).ofLp
      (Fin.addCases x a) =
      (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ (2 * w) *
        ∏ k : Fin (2 * w), (QuantumInformation.bitSpin (u k && a k) : ℂ)) * χ.ofLp x := by
  have hket : tensorDataAnc χ (QuantumInformation.ket u) =
      ancProdState χ (fun k b ↦ if b = u k then 1 else 0) := by
    apply PiLp.ext; intro y
    simp only [tensorDataAnc_apply, ancProdState, QuantumInformation.ket_apply]
    congr 1; by_cases hyu : y ∘ ancIdx = u
    · rw [ite_eq_left hyu]; symm; exact Finset.prod_eq_one fun k _ ↦ ite_eq_left (congrFun hyu k)
    · obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hyu; rw [ite_eq_right hyu]; symm
      exact Finset.prod_eq_zero (Finset.mem_univ k₀) (ite_eq_right hk₀)
  rw [ancillaHadamardAll_def, hket]
  have hemb := linearMapProd_hadamardOp_ancProdState (Function.Embedding.refl (Fin (2 * w))) χ
    (fun k b ↦ if b = u k then 1 else 0)
  simp only [ancIdx_def]
  change ((linearMapProd fun j : Fin (2 * w) ↦
    hadamardOp (Fin.natAdd n ((Function.Embedding.refl _) j)))
      (ancProdState χ fun k b ↦ if b = u k then 1 else 0)).ofLp (Fin.addCases x a) = _
  rw [hemb]; simp only [ancProdState, Function.Embedding.refl_apply, exists_eq]
  have hx : Fin.addCases x a ∘ Fin.castAdd (2 * w) = x := by ext i; simp
  have hfac : ∀ k : Fin (2 * w),
      ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * ((if (!a k) = u k then (1 : ℂ) else 0) +
        (QuantumInformation.bitSpin (a k) : ℂ) * (if a k = u k then 1 else 0))) =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (QuantumInformation.bitSpin (u k && a k) : ℂ) := fun k ↦ by
    cases u k <;> cases a k <;>
      simp [QuantumInformation.bitSpin_false, QuantumInformation.bitSpin_true]
  change χ.ofLp (Fin.addCases x a ∘ Fin.castAdd (2 * w)) * _ = _
  rw [hx]; simp only [↓reduceIte, Fin.addCases_right]
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

private lemma prod_bitSpin_altBitPattern (b : Bool) {w : ℕ} (a : Fin (2 * w) → Bool) :
    (∏ k : Fin (2 * w), (QuantumInformation.bitSpin (altBitPattern b k && a k) : ℂ)) =
      if b then ancillaIZSign a * (if Even (qubitBitWeight a) then 1 else -1)
      else ancillaIZSign a := by
  rw [← (evenOddEquiv w).prod_comp, Fintype.prod_sum_type]
  simp only [evenOddEquiv_apply_inl, evenOddEquiv_apply_inr, altBitPattern_odd, altBitPattern_even]
  cases b
  · simp [ancillaIZSign]
  · simp only [Bool.not_true, Bool.false_and, QuantumInformation.bitSpin_false,
      Complex.ofReal_one, Finset.prod_const_one, one_mul, Bool.true_and, ↓reduceIte]
    have hall : (∏ k : Fin (2 * w), (QuantumInformation.bitSpin (a k) : ℂ)) = ancillaIZSign a *
        ∏ j : Fin w, (QuantumInformation.bitSpin (a ⟨2 * j.1, by omega⟩) : ℂ) := by
      rw [← (evenOddEquiv w).prod_comp, Fintype.prod_sum_type]; rfl
    have hpar : (∏ k : Fin (2 * w), (QuantumInformation.bitSpin (a k) : ℂ)) =
        if Even (qubitBitWeight a) then 1 else -1 := by
      have hp : (∏ k : Fin (2 * w), (QuantumInformation.bitSpin (a k) : ℂ)) =
          (-1 : ℂ) ^ qubitBitWeight a := by
        rw [qubitBitWeight_def, negOne_pow_card_filter_eq_prod]
        exact Finset.prod_congr rfl fun k _ ↦ by
          cases a k <;> simp [QuantumInformation.bitSpin_false, QuantumInformation.bitSpin_true]
      rw [hp]; by_cases he : Even (qubitBitWeight a)
      · simp [he, he.neg_one_pow]
      · simp [he, (Nat.not_even_iff_odd.mp he).neg_one_pow]
    have hsq : ancillaIZSign a * ancillaIZSign a = 1 := by
      rw [ancillaIZSign, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun j _ ↦ by
        cases a ⟨2 * j.1 + 1, by omega⟩ <;>
          simp [QuantumInformation.bitSpin_false, QuantumInformation.bitSpin_true]
    calc (∏ j : Fin w, (QuantumInformation.bitSpin (a ⟨2 * j.1, by omega⟩) : ℂ))
        = ancillaIZSign a * (ancillaIZSign a *
            ∏ j : Fin w, (QuantumInformation.bitSpin (a ⟨2 * j.1, by omega⟩) : ℂ)) := by
          rw [← mul_assoc, hsq, one_mul]
      _ = ancillaIZSign a * if Even (qubitBitWeight a) then 1 else -1 := by rw [← hall, hpar]

/-- Algebraic equivalence $\sqrt{2} / 2^w = (\sqrt{2} \cdot 2^{w-1})^{-1}$ for $w \ge 1$, matching
the post-Hadamard ancilla-slice normalization factor. -/
theorem sqrt_two_div_two_pow_eq (w : ℕ) (hw : 1 ≤ w) :
    Real.sqrt 2 / (2 : ℝ) ^ w = (Real.sqrt 2 * (2 : ℝ) ^ (w - 1))⁻¹ := by
  obtain ⟨w', rfl⟩ := Nat.exists_eq_add_of_le' hw
  have hs2 : (Real.sqrt 2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have h2w : (2 : ℝ) ^ w' ≠ 0 := pow_ne_zero w' (by norm_num)
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [add_tsub_cancel_right]
  calc Real.sqrt 2 / (2 : ℝ) ^ (w' + 1)
      = Real.sqrt 2 / ((Real.sqrt 2 * Real.sqrt 2) * (2 : ℝ) ^ w') := by rw [pow_succ', hsq]
    _ = (Real.sqrt 2 * (2 : ℝ) ^ w')⁻¹ := by field_simp [hs2, h2w]

private lemma shor_hscalar (w : ℕ) :
    ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ (2 * w)) =
      (((Real.sqrt 2 / (2 : ℝ) ^ w : ℝ) : ℂ)) * (1 / 2 : ℂ) := by
  have hpow : (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) ^ (2 * w)) = ((2 : ℝ) ^ w)⁻¹ := by
    rw [pow_mul, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), inv_pow]
  have hre : ((Real.sqrt 2 : ℝ)⁻¹) * (((Real.sqrt 2 : ℝ)⁻¹) ^ (2 * w)) =
      (Real.sqrt 2 / (2 : ℝ) ^ w) * (1 / 2 : ℝ) := by
    rw [hpow, div_eq_mul_inv]
    have hs2 : (Real.sqrt 2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hs2]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simpa [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_div] using
    congrArg (Complex.ofReal) hre

/-- Post-Hadamard ancilla-outcome slice decomposition of modified Shor syndrome extraction: on
every outcome `a : Fin (2 * w) → Bool`, the data state is projected onto `(I + (-1)^c g) / 2`
when `qubitBitWeight a` is even and `(I - (-1)^c g) / 2` when `qubitBitWeight a` is odd,
scaled by `(√2 / 2^w) * ancillaIZSign a`. -/
theorem modifiedShorFinalState_ancillaOutcomeSlice {n w : ℕ} (q : Fin (2 * w) ↪ Fin n)
    (pX pZ : Fin (2 * w) → Bool) (c : Bool) (ψ : QuantumInformation.QubitSpace n)
    (a : Fin (2 * w) → Bool) :
    ancillaOutcomeSlice (modifiedShorFinalState q pX pZ ψ) a =
      (((Real.sqrt 2 / (2 : ℝ) ^ w : ℝ) : ℂ) * ancillaIZSign a) •
        (if Even (qubitBitWeight a) then
          (1 / 2 : ℂ) • (ψ + (if c then (-1 : ℂ) else 1) •
            (signedSupportPauli q pX pZ c).toLinearMap ψ)
        else
          (1 / 2 : ℂ) • (ψ - (if c then (-1 : ℂ) else 1) •
            (signedSupportPauli q pX pZ c).toLinearMap ψ)) := by
  apply PiLp.ext; intro x
  rw [ancillaOutcomeSlice_apply, modifiedShorFinalState_def,
    modifiedShorUnitary_tensorDataAnc_ceCatState q pX pZ c ψ, map_smul, map_add, PiLp.smul_apply,
    PiLp.add_apply, smul_eq_mul, ancillaHadamardAll_tensorDataAnc_ket,
    ancillaHadamardAll_tensorDataAnc_ket, prod_bitSpin_altBitPattern false,
    prod_bitSpin_altBitPattern true]
  by_cases he : Even (qubitBitWeight a) <;> simp only [he, Bool.false_eq_true, ↓reduceIte,
    mul_one, mul_neg, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
  · linear_combination (ancillaIZSign a * (ψ.ofLp x + (if c = true then -1 else 1) *
      ((signedSupportPauli q pX pZ c).toLinearMap ψ).ofLp x)) * shor_hscalar w
  · linear_combination (ancillaIZSign a * (ψ.ofLp x - (if c = true then -1 else 1) *
      ((signedSupportPauli q pX pZ c).toLinearMap ψ).ofLp x)) * shor_hscalar w

private lemma modifiedShorFinalState_slice_of_outcome {n w : ℕ} (q : Fin (2 * w) ↪ Fin n)
    (pX pZ : Fin (2 * w) → Bool) (c : Bool) (ψ : QuantumInformation.QubitSpace n)
    (a : Fin (2 * w) → Bool) :
    ancillaOutcomeSlice (modifiedShorFinalState q pX pZ ψ) a =
      (((Real.sqrt 2 / (2 : ℝ) ^ w : ℝ) : ℂ) * ancillaIZSign a) •
        (if modifiedShorOutcome c a then
          (1 / 2 : ℂ) • (ψ - (signedSupportPauli q pX pZ c).toLinearMap ψ)
        else (1 / 2 : ℂ) • (ψ + (signedSupportPauli q pX pZ c).toLinearMap ψ)) := by
  rw [modifiedShorFinalState_ancillaOutcomeSlice q pX pZ c, modifiedShorOutcome]
  by_cases he : Even (qubitBitWeight a) <;> cases c <;> simp [he, sub_eq_add_neg]

private lemma norm_ancillaIZSign {w : ℕ} (a : Fin (2 * w) → Bool) : ‖ancillaIZSign a‖ = 1 := by
  rw [ancillaIZSign, norm_prod]
  exact Finset.prod_eq_one fun j _ ↦ by
    cases a ⟨2 * j.1 + 1, by omega⟩ <;>
      simp [QuantumInformation.bitSpin_false, QuantumInformation.bitSpin_true]

private lemma card_filter_modifiedShorOutcome {w : ℕ} (hw : 1 ≤ w) (c outcome : Bool) :
    (Finset.univ.filter fun a : Fin (2 * w) → Bool ↦ modifiedShorOutcome c a = outcome).card =
      2 ^ (2 * w - 1) := by
  let i₀ : Fin (2 * w) := ⟨0, by omega⟩
  let S₀ := Finset.univ.filter fun a : Fin (2 * w) → Bool ↦ modifiedShorOutcome c a = outcome
  let S₁ := Finset.univ.filter fun a : Fin (2 * w) → Bool ↦ modifiedShorOutcome c a = !outcome
  have hpar : ∀ a : Fin (2 * w) → Bool,
      Even (qubitBitWeight (QuantumInformation.bitFlip i₀ a)) ↔
        ¬ Even (qubitBitWeight a) := fun a ↦ by
    simp only [qubitBitWeight_def, Finset.card_filter,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), QuantumInformation.bitFlip_same]
    have hs : (∑ j ∈ Finset.univ.erase i₀, if QuantumInformation.bitFlip i₀ a j then 1 else 0) =
        ∑ j ∈ Finset.univ.erase i₀, if a j then 1 else 0 :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [QuantumInformation.bitFlip_ne a (Finset.ne_of_mem_erase hj)]
    rw [hs]; cases a i₀ <;> simp [Nat.even_iff] <;> omega
  have hflip : ∀ a : Fin (2 * w) → Bool,
      modifiedShorOutcome c (QuantumInformation.bitFlip i₀ a) = !modifiedShorOutcome c a := by
    intro a; simp only [modifiedShorOutcome, hpar]
    by_cases he : Even (qubitBitWeight a) <;> cases c <;> simp [he]
  have hbij : S₀.card = S₁.card :=
    Finset.card_bij (fun a _ ↦ QuantumInformation.bitFlip i₀ a)
      (fun a ha ↦ by
        simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; rw [hflip, ha])
      (fun _ _ _ _ h ↦ by simpa using congrArg (QuantumInformation.bitFlip i₀) h)
      (fun b hb ↦ ⟨QuantumInformation.bitFlip i₀ b, by
        simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        rw [hflip, hb, Bool.not_not], QuantumInformation.bitFlip_bitFlip _ _⟩)
  have hdisj : Disjoint S₀ S₁ := Finset.disjoint_filter.mpr fun a _ h0 h1 ↦ by
    rw [h0] at h1; cases outcome <;> simp at h1
  have hunion : S₀ ∪ S₁ = Finset.univ := by
    ext a; simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases modifiedShorOutcome c a <;> cases outcome <;> simp
  have hsum : S₀.card + S₁.card = 2 ^ (2 * w) := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool]
  obtain ⟨w', rfl⟩ := Nat.exists_eq_add_of_le' hw
  have hpow : 2 ^ (2 * (w' + 1)) = 2 * 2 ^ (2 * (w' + 1) - 1) := by
    rw [show 2 * (w' + 1) - 1 = 2 * w' + 1 by omega,
      show 2 * (w' + 1) = (2 * w' + 1) + 1 by omega, pow_succ, mul_comm]
  change S₀.card = 2 ^ (2 * (w' + 1) - 1); omega

private lemma shor_hnorm1 {w : ℕ} (hw : 1 ≤ w) :
    ((2 ^ (2 * w - 1) : ℕ) : ℝ) * (Real.sqrt 2 / (2 : ℝ) ^ w) ^ 2 = 1 := by
  obtain ⟨w', rfl⟩ := Nat.exists_eq_add_of_le' hw
  rw [show 2 * (w' + 1) - 1 = 2 * w' + 1 by omega, Nat.cast_pow, Nat.cast_ofNat, div_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← pow_mul]
  field_simp [pow_ne_zero ((w' + 1) * 2) (by norm_num : (2 : ℝ) ≠ 0)]
  rw [← pow_succ, show 2 * w' + 1 + 1 = (w' + 1) * 2 by omega]

private lemma syndromeProb_eq {n w : ℕ} (hw : 1 ≤ w) (q : Fin (2 * w) ↪ Fin n)
    (pX pZ : Fin (2 * w) → Bool) (c : Bool) (ψ : QuantumInformation.QubitSpace n)
    (outcome : Bool) :
    syndromeProb q pX pZ c ψ outcome =
      ‖if outcome then (1 / 2 : ℂ) • (ψ - (signedSupportPauli q pX pZ c).toLinearMap ψ)
        else (1 / 2 : ℂ) • (ψ + (signedSupportPauli q pX pZ c).toLinearMap ψ)‖ ^ 2 := by
  rw [syndromeProb]
  have hterm : ∀ a ∈ Finset.univ.filter (fun a : Fin (2 * w) → Bool ↦
      modifiedShorOutcome c a = outcome),
      ‖ancillaOutcomeSlice (modifiedShorFinalState q pX pZ ψ) a‖ ^ 2 =
        (Real.sqrt 2 / (2 : ℝ) ^ w) ^ 2 *
          ‖if outcome then (1 / 2 : ℂ) • (ψ - (signedSupportPauli q pX pZ c).toLinearMap ψ)
            else (1 / 2 : ℂ) • (ψ + (signedSupportPauli q pX pZ c).toLinearMap ψ)‖ ^ 2 := by
    intro a ha
    rw [modifiedShorFinalState_slice_of_outcome, (Finset.mem_filter.mp ha).2, norm_smul,
      Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_ancillaIZSign, mul_one,
      abs_of_nonneg (div_nonneg (Real.sqrt_nonneg 2) (by positivity)), mul_pow]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_filter_modifiedShorOutcome hw,
    nsmul_eq_mul, ← mul_assoc, shor_hnorm1 hw, one_mul]

/-- Total Born probability of classical syndrome `false` (`0`, eigenvalue $+1$ of `g`) equals
`‖(1 / 2) • (ψ + g ψ)‖ ^ 2`. -/
theorem syndromeProb_false {n w : ℕ} (hw : 1 ≤ w) (q : Fin (2 * w) ↪ Fin n)
    (pX pZ : Fin (2 * w) → Bool) (c : Bool) (ψ : QuantumInformation.QubitSpace n) :
    syndromeProb q pX pZ c ψ false =
      ‖(1 / 2 : ℂ) • (ψ + (signedSupportPauli q pX pZ c).toLinearMap ψ)‖ ^ 2 := by
  simpa using syndromeProb_eq hw q pX pZ c ψ false

/-- Total Born probability of classical syndrome `true` (`1`, eigenvalue $-1$ of `g`) equals
`‖(1 / 2) • (ψ - g ψ)‖ ^ 2`. -/
theorem syndromeProb_true {n w : ℕ} (hw : 1 ≤ w) (q : Fin (2 * w) ↪ Fin n)
    (pX pZ : Fin (2 * w) → Bool) (c : Bool) (ψ : QuantumInformation.QubitSpace n) :
    syndromeProb q pX pZ c ψ true =
      ‖(1 / 2 : ℂ) • (ψ - (signedSupportPauli q pX pZ c).toLinearMap ψ)‖ ^ 2 := by
  simpa using syndromeProb_eq hw q pX pZ c ψ true

/-- Projective soundness on $+1$ eigenstates: if `g ψ = ψ` and `ψ` is normalized, modified Shor
syndrome extraction returns `false` (`0`) with probability `1` and leaves `ψ` undisturbed on every
nonzero-amplitude ancilla outcome. -/
theorem syndromeProb_false_of_fix {n w : ℕ} (hw : 1 ≤ w) (q : Fin (2 * w) ↪ Fin n)
    (pX pZ : Fin (2 * w) → Bool) (c : Bool) {ψ : QuantumInformation.QubitSpace n}
    (hfix : (signedSupportPauli q pX pZ c).toLinearMap ψ = ψ)
    (hψ : QuantumInformation.IsNormalizedState ψ) :
    syndromeProb q pX pZ c ψ false = 1 ∧ syndromeProb q pX pZ c ψ true = 0 ∧
      ∀ a : Fin (2 * w) → Bool,
        ancillaOutcomeSlice (modifiedShorFinalState q pX pZ ψ) a ≠ 0 →
        modifiedShorOutcome c a = false ∧
          ancillaOutcomeSlice (modifiedShorFinalState q pX pZ ψ) a =
            (((Real.sqrt 2 / (2 : ℝ) ^ w : ℝ) : ℂ) * ancillaIZSign a) • ψ := by
  have hhalf : (1 / 2 : ℂ) • (ψ + ψ) = ψ := by rw [← two_smul ℂ ψ, smul_smul]; norm_num
  refine ⟨by rw [syndromeProb_false hw, hfix, hhalf, hψ.norm_sq_eq_one],
    by rw [syndromeProb_true hw, hfix, sub_self, smul_zero, norm_zero]; norm_num, fun a hne ↦ ?_⟩
  rw [modifiedShorFinalState_slice_of_outcome, hfix, sub_self, smul_zero, hhalf] at hne ⊢
  cases hout : modifiedShorOutcome c a <;> [simp; (rw [hout] at hne; simp at hne)]

/-- Projective soundness on $-1$ eigenstates: if `g ψ = -ψ` and `ψ` is normalized, modified Shor
syndrome extraction returns `true` (`1`) with probability `1`. -/
theorem syndromeProb_true_of_neg {n w : ℕ} (hw : 1 ≤ w) (q : Fin (2 * w) ↪ Fin n)
    (pX pZ : Fin (2 * w) → Bool) (c : Bool) {ψ : QuantumInformation.QubitSpace n}
    (hneg : (signedSupportPauli q pX pZ c).toLinearMap ψ = -ψ)
    (hψ : QuantumInformation.IsNormalizedState ψ) :
    syndromeProb q pX pZ c ψ true = 1 ∧ syndromeProb q pX pZ c ψ false = 0 ∧
      ∀ a : Fin (2 * w) → Bool,
        ancillaOutcomeSlice (modifiedShorFinalState q pX pZ ψ) a ≠ 0 →
        modifiedShorOutcome c a = true ∧
          ancillaOutcomeSlice (modifiedShorFinalState q pX pZ ψ) a =
            (((Real.sqrt 2 / (2 : ℝ) ^ w : ℝ) : ℂ) * ancillaIZSign a) • ψ := by
  have hhalf : (1 / 2 : ℂ) • (ψ - -ψ) = ψ := by
    rw [sub_neg_eq_add, ← two_smul ℂ ψ, smul_smul]; norm_num
  refine ⟨by rw [syndromeProb_true hw, hneg, hhalf, hψ.norm_sq_eq_one],
    by rw [syndromeProb_false hw, hneg, add_neg_cancel, smul_zero, norm_zero]; norm_num,
    fun a hne ↦ ?_⟩
  rw [modifiedShorFinalState_slice_of_outcome, hneg, add_neg_cancel, smul_zero, hhalf] at hne ⊢
  cases hout : modifiedShorOutcome c a <;> [(rw [hout] at hne; simp at hne); simp]

/-- Exact Pauli operator resulting from conjugating `E` by `controlledSinglePauli c t px pz`. -/
def conjControlledPauli {m : ℕ} (c t : Fin m) (px pz : Bool) (E : PauliOp m) : PauliOp m :=
  (if decide (singleSitePauli t px pz * E = E * singleSitePauli t px pz) then 1 else pauliZ c) *
    E * (if E.xVec c then singleSitePauli t px pz else 1)

/-- Conjugating any $m$-qubit Pauli operator `E` by a controlled single-qubit Pauli gate on
distinct control `c` and target `t` yields `conjControlledPauli c t px pz E`. -/
theorem controlledSinglePauli_conj_pauli {m : ℕ} {c t : Fin m} (hct : c ≠ t) (px pz : Bool)
    (E : PauliOp m) :
    controlledSinglePauli c t px pz ∘ₗ E.toLinearMap ∘ₗ controlledSinglePauli c t px pz =
      (conjControlledPauli c t px pz E).toLinearMap := by
  let P := singleSitePauli t px pz
  let s : PauliOp m := if decide (P * E = E * P) then 1 else negOne
  have dinner : ∀ (ψ : QuantumInformation.QubitSpace m) (z : Fin m → Bool),
      (E.toLinearMap (controlledSinglePauli c t px pz ψ)).ofLp z =
        if xor (z c) (E.xVec c) then ((E * P).toLinearMap ψ).ofLp z
        else (E.toLinearMap ψ).ofLp z := fun ψ z ↦ by
    rw [E.toLinearMap_apply, controlledSinglePauli_apply hct]
    by_cases hzc : xor (z c) (E.xVec c)
    · rw [ite_eq_left hzc, ite_eq_left hzc, map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply,
        PauliOp.toLinearMap_apply]; rfl
    · rw [ite_eq_right hzc, ite_eq_right hzc, PauliOp.toLinearMap_apply]
  have hPE : P * E = s * (E * P) := by
    by_cases hc : P * E = E * P
    · simp [s, hc]
    · rcases PauliOp.commute_or_anticommute P E with h | h
      · exact absurd h hc
      · have hs : s = negOne := by dsimp [s]; rw [ite_eq_right (by simp [hc])]
        rw [hs, h]
  have hPEP : P * (E * P) = s * E := by
    rw [← mul_assoc, hPE, mul_assoc, mul_assoc,
      show P * P = 1 from singleSitePauli_mul_self t px pz, mul_one]
  apply LinearMap.ext; intro ψ; apply PiLp.ext; intro y
  have hz_act : ∀ (Q : PauliOp m),
      (((if decide (P * E = E * P) then (1 : PauliOp m) else pauliZ c) *
          Q).toLinearMap ψ).ofLp y =
        ((if y c then s * Q else Q).toLinearMap ψ).ofLp y := fun Q ↦ by
    by_cases hc : P * E = E * P
    · simp [s, hc]
    · have hc' : decide (P * E = E * P) = false := decide_eq_false hc
      simp only [hc', Bool.false_eq_true, ↓reduceIte, s, map_mul, mul_apply_eq_comp,
        pauliZ_toLinearMap, QuantumInformation.pauliZOp_apply, negOne_def]
      cases hy : y c <;> simp [QuantumInformation.bitSpin_false, QuantumInformation.bitSpin_true]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, controlledSinglePauli_apply hct]
  have hzc_flip : (if px then QuantumInformation.bitFlip t y else y) c = y c := by
    cases px <;> [rfl; exact QuantumInformation.bitFlip_ne y hct]
  by_cases hyc : y c
  · have lhs : (P.toLinearMap (E.toLinearMap (controlledSinglePauli c t px pz ψ))).ofLp y =
        (if E.xVec c then (P * E).toLinearMap ψ else (P * (E * P)).toLinearMap ψ).ofLp y := by
      rw [singleSitePauli_toLinearMap_apply, dinner, hzc_flip, hyc]
      cases hxc : E.xVec c
      · simp only [Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
        rw [← singleSitePauli_toLinearMap_apply, ← LinearMap.comp_apply, ← Module.End.mul_eq_comp,
          ← map_mul]
      · simp only [Bool.xor_self, Bool.false_eq_true, ↓reduceIte]
        rw [← singleSitePauli_toLinearMap_apply, ← LinearMap.comp_apply, ← Module.End.mul_eq_comp,
          ← map_mul]
    rw [ite_eq_left hyc]
    change (P.toLinearMap (E.toLinearMap (controlledSinglePauli c t px pz ψ))).ofLp y = _
    rw [lhs, conjControlledPauli, mul_assoc]
    have hact := hz_act (E * if E.xVec c then P else 1)
    change _ = (((if decide (P * E = E * P) then (1 : PauliOp m) else pauliZ c) *
      (E * (if E.xVec c then P else 1))).toLinearMap ψ).ofLp y
    rw [hact, ite_eq_left hyc]
    cases hxc : E.xVec c <;> simp [hPEP, hPE]
  · have hycf : y c = false := Bool.eq_false_iff.mpr hyc
    rw [ite_eq_right hyc, dinner, hycf, conjControlledPauli, mul_assoc]
    have hact := hz_act (E * if E.xVec c then P else 1)
    change (if (false ^^ E.xVec c) = true then ((E * P).toLinearMap ψ).ofLp y
      else (E.toLinearMap ψ).ofLp y) =
      (((if decide (P * E = E * P) then (1 : PauliOp m) else pauliZ c) *
        (E * (if E.xVec c then P else 1))).toLinearMap ψ).ofLp y
    rw [hact, ite_eq_right hyc]; cases hxc : E.xVec c <;> simp

private lemma isSupportedOnSitePair_conjControlledPauli {n w : ℕ} (q : Fin (2 * w) ↪ Fin n)
    (k₀ j : Fin (2 * w)) (px pz : Bool) {E : PauliOp (n + 2 * w)}
    (hE : IsSupportedOnSitePair q k₀ E) :
    IsSupportedOnSitePair q k₀ (conjControlledPauli (ancIdx j) (dataIdx (q j)) px pz E) := by
  by_cases hjk : j = k₀
  · subst hjk; intro idx h1 h2; have hE0 := hE idx h1 h2
    have hpx1 : (singleSitePauli (dataIdx (q j)) px pz).xVec idx = false := by simp [h2]
    have hpz1 : (singleSitePauli (dataIdx (q j)) px pz).zVec idx = false := by simp [h2]
    have hzp : (pauliZ (ancIdx j)).zVec idx = false := by simp [h1]
    have hxp : (pauliZ (ancIdx j)).xVec idx = false := by simp
    refine ⟨?_, ?_⟩
    · simp only [conjControlledPauli, mul_xVec]
      split_ifs <;> simp only [one_xVec, Bool.xor_false, hE0.1, hpx1, hxp]
    · simp only [conjControlledPauli, mul_zVec]
      split_ifs <;> simp only [one_zVec, Bool.xor_false, hE0.2, hpz1, hzp]
  · have hEj_anc := hE (ancIdx j) (fun h ↦ hjk (ancIdx_injective h)) (ancIdx_ne_dataIdx j (q k₀))
    have hEj_dat := hE (dataIdx (q j)) (dataIdx_ne_ancIdx (q j) k₀)
      (fun h ↦ hjk (q.injective (dataIdx_injective h)))
    have hcomm : singleSitePauli (dataIdx (q j)) px pz * E =
        E * singleSitePauli (dataIdx (q j)) px pz := by
      refine (PauliOp.commute_iff _ _).mpr (Finset.sum_eq_zero fun idx _ ↦ ?_)
      by_cases hi : idx = dataIdx (q j)
      · subst hi; simp [hEj_dat.1, hEj_dat.2]
      · simp [hi]
    have heq : conjControlledPauli (ancIdx j) (dataIdx (q j)) px pz E = E := by
      simp [conjControlledPauli, hcomm, hEj_anc.1]
    rwa [heq]

/-- Hook-error freedom across arbitrary suffix subcircuits of the modified Shor extraction layer:
propagating any Pauli fault `E` supported on the single coupled pair `{ancIdx k₀, dataIdx (q k₀)}`
through any suffix of controlled-$P_{(j)}$ gates and the data Pauli correction yields a residual
Pauli error `E'` supported on `{ancIdx k₀, dataIdx (q k₀)}` whose data restriction has weight at
most `1`. -/
theorem hookError_dataPauli_weight_le_one {n w r : ℕ} (q : Fin (2 * w) ↪ Fin n)
    (pX pZ : Fin (2 * w) → Bool) (steps : Fin r → Fin (2 * w)) (k₀ : Fin (2 * w))
    {E : PauliOp (n + 2 * w)} (hE : IsSupportedOnSitePair q k₀ E) :
    ∃ E' : PauliOp (n + 2 * w),
      (dataCorrectionOp q pX pZ ∘ₗ
          linearMapProd fun s : Fin r ↦
            controlledSinglePauli (ancIdx (steps s)) (dataIdx (q (steps s)))
              (pX (steps s)) (pZ (steps s))) ∘ₗ E.toLinearMap =
        E'.toLinearMap ∘ₗ
          (dataCorrectionOp q pX pZ ∘ₗ
            linearMapProd fun s : Fin r ↦
              controlledSinglePauli (ancIdx (steps s)) (dataIdx (q (steps s)))
                (pX (steps s)) (pZ (steps s))) ∧
      IsSupportedOnSitePair q k₀ E' ∧ (dataPauli E').weight ≤ 1 := by
  have hsteps : ∀ (m : ℕ) (st : Fin m → Fin (2 * w)) (F : PauliOp (n + 2 * w)),
      IsSupportedOnSitePair q k₀ F →
      ∃ F' : PauliOp (n + 2 * w),
        (linearMapProd fun s : Fin m ↦
            controlledSinglePauli (ancIdx (st s)) (dataIdx (q (st s)))
              (pX (st s)) (pZ (st s))) ∘ₗ F.toLinearMap =
          F'.toLinearMap ∘ₗ
            (linearMapProd fun s : Fin m ↦
              controlledSinglePauli (ancIdx (st s)) (dataIdx (q (st s)))
                (pX (st s)) (pZ (st s))) ∧
        IsSupportedOnSitePair q k₀ F' := by
    intro m; induction m with
    | zero => intro _ F hF; exact ⟨F, by simp [linearMapProd_zero], hF⟩
    | succ m ih =>
      intro st F hF
      have hct := ancIdx_ne_dataIdx (st 0) (q (st 0))
      let G := controlledSinglePauli (ancIdx (st 0)) (dataIdx (q (st 0)))
        (pX (st 0)) (pZ (st 0))
      have h0 : G ∘ₗ F.toLinearMap =
          (conjControlledPauli (ancIdx (st 0)) (dataIdx (q (st 0)))
            (pX (st 0)) (pZ (st 0)) F).toLinearMap ∘ₗ G := by
        calc G ∘ₗ F.toLinearMap
            = G ∘ₗ (F.toLinearMap ∘ₗ (G ∘ₗ G)) := by
                rw [controlledSinglePauli_comp_self hct, LinearMap.comp_id]
          _ = (G ∘ₗ F.toLinearMap ∘ₗ G) ∘ₗ G := by simp only [LinearMap.comp_assoc]
          _ = _ := by rw [controlledSinglePauli_conj_pauli hct]
      obtain ⟨F', hF', hp'⟩ := ih (fun s ↦ st s.succ) _
        (isSupportedOnSitePair_conjControlledPauli q k₀ (st 0) (pX (st 0)) (pZ (st 0)) hF)
      exact ⟨F', by rw [linearMapProd_succ, LinearMap.comp_assoc, h0, ← LinearMap.comp_assoc, hF',
        LinearMap.comp_assoc], hp'⟩
  obtain ⟨E₁, hE₁, hp₁⟩ := hsteps r steps E hE
  let D := liftDataPauli (w := w) (oddStepPauli q pX pZ)
  have hD2 : D * D = 1 := by
    dsimp only [D]; rw [← liftDataPauli_mul, oddStepPauli_mul_self, liftDataPauli_one]
  have hcorr : dataCorrectionOp q pX pZ ∘ₗ E₁.toLinearMap =
      (D * E₁ * D).toLinearMap ∘ₗ dataCorrectionOp q pX pZ := by
    simp only [dataCorrectionOp_def, D]
    rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul, mul_assoc, hD2,
      mul_one]
  have hp' : IsSupportedOnSitePair q k₀ (D * E₁ * D) := fun idx h1 h2 ↦
    ⟨by simp [(hp₁ idx h1 h2).1], by simp [(hp₁ idx h1 h2).2]⟩
  have hwt : (dataPauli (D * E₁ * D)).weight ≤ 1 := by
    rw [PauliOp.weight_def]
    refine (Finset.card_le_card (s := _) (t := {q k₀}) fun i hi ↦ ?_).trans (by simp)
    rw [Finset.mem_filter] at hi; rw [Finset.mem_singleton]; by_contra hne
    have hpair := hp' (dataIdx i) (dataIdx_ne_ancIdx i k₀) (fun h ↦ hne (dataIdx_injective h))
    simp only [Finset.mem_univ, true_and, dataPauli, hpair.1, hpair.2, Bool.or_self,
      Bool.false_eq_true] at hi
  exact ⟨D * E₁ * D, by rw [LinearMap.comp_assoc, hE₁, ← LinearMap.comp_assoc, hcorr,
    LinearMap.comp_assoc], hp', hwt⟩

/-- Single-ancilla fault-tolerance across the full modified Shor extraction unitary: any single
Pauli fault on ancilla qubit `ancIdx k₀` propagates through `modifiedShorUnitary` to a joint Pauli
error whose data restriction has weight at most `1`. -/
theorem ancillaSingleFault_dataPauli_weight_le_one {n w : ℕ} (q : Fin (2 * w) ↪ Fin n)
    (pX pZ : Fin (2 * w) → Bool) (k₀ : Fin (2 * w)) (px pz : Bool) :
    ∃ E' : PauliOp (n + 2 * w),
      modifiedShorUnitary q pX pZ ∘ₗ (singleSitePauli (ancIdx k₀) px pz).toLinearMap =
        E'.toLinearMap ∘ₗ modifiedShorUnitary q pX pZ ∧
      IsSupportedOnSitePair q k₀ E' ∧ (dataPauli E').weight ≤ 1 := by
  have hpair : IsSupportedOnSitePair q k₀ (singleSitePauli (ancIdx k₀) px pz) := fun idx h1 _ ↦ by
    simp [h1]
  simpa [modifiedShorUnitary_def, controlledExtractionLayer_def] using
    hookError_dataPauli_weight_le_one q pX pZ id k₀ hpair

/-- If `ψ` lies in `fixedWeightSubspace n w_data`, the initial joint data-ancilla state
`tensorDataAnc ψ (ceCatState w)` lies in `fixedWeightSubspace (n + 2 * w) (w_data + w)`. -/
theorem tensorDataAnc_ceCatState_mem_fixedWeightSubspace {n w w_data : ℕ}
    {ψ : QuantumInformation.QubitSpace n} (hψ : ψ ∈ fixedWeightSubspace n w_data) :
    tensorDataAnc ψ (ceCatState w) ∈ fixedWeightSubspace (n + 2 * w) (w_data + w) :=
  tensorDataAnc_mem_fixedWeightSubspace hψ (ceCatState_mem_fixedWeightSubspace w)

/-- Collective coherent noise `ccErrorOp (n + 2 * w) θ` acts on `tensorDataAnc ψ (ceCatState w)`
by a pure global phase whenever `ψ ∈ fixedWeightSubspace n w_data`. -/
theorem ccErrorOp_tensorDataAnc_ceCatState {n w w_data : ℕ} (θ : ℝ)
    {ψ : QuantumInformation.QubitSpace n} (hψ : ψ ∈ fixedWeightSubspace n w_data) :
    ccErrorOp (n + 2 * w) θ (tensorDataAnc ψ (ceCatState w)) =
      Complex.exp (-Complex.I * θ * (((n + 2 * w : ℕ) : ℤ) - 2 * ((w_data + w : ℕ) : ℤ))) •
        tensorDataAnc ψ (ceCatState w) :=
  ccErrorOp_eq_smul_of_mem_fixedWeightSubspace θ
    (tensorDataAnc_ceCatState_mem_fixedWeightSubspace hψ)

private lemma ket_altBitPattern_mem_fixedWeightSubspace (b : Bool) (w : ℕ) :
    QuantumInformation.ket (altBitPattern b (w := w)) ∈ fixedWeightSubspace (2 * w) w := by
  rw [mem_fixedWeightSubspace_iff]; intro x hx
  have hne : x ≠ altBitPattern b := fun h ↦ hx (h ▸ qubitBitWeight_altBitPattern b w)
  simp [hne]

/-- Whenever `ψ` and `g ψ` lie in `fixedWeightSubspace n w_data`, the entangled joint state
immediately after `modifiedShorUnitary` (prior to ancilla Hadamards) lies in
`fixedWeightSubspace (n + 2 * w) (w_data + w)`. -/
theorem modifiedShorUnitary_tensorDataAnc_ceCatState_mem_fixedWeightSubspace {n w w_data : ℕ}
    (q : Fin (2 * w) ↪ Fin n) (pX pZ : Fin (2 * w) → Bool) (c : Bool)
    {ψ : QuantumInformation.QubitSpace n} (hψ : ψ ∈ fixedWeightSubspace n w_data)
    (hg : (signedSupportPauli q pX pZ c).toLinearMap ψ ∈ fixedWeightSubspace n w_data) :
    modifiedShorUnitary q pX pZ (tensorDataAnc ψ (ceCatState w)) ∈
      fixedWeightSubspace (n + 2 * w) (w_data + w) := by
  rw [modifiedShorUnitary_tensorDataAnc_ceCatState q pX pZ c ψ]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _
    (tensorDataAnc_mem_fixedWeightSubspace hψ (ket_altBitPattern_mem_fixedWeightSubspace false w))
    (tensorDataAnc_mem_fixedWeightSubspace (Submodule.smul_mem _ _ hg)
      (ket_altBitPattern_mem_fixedWeightSubspace true w)))

/-- Post-extraction constant-excitation invariance for the alternating controlled /
zero-controlled circuit `fig3ExtractionLayer` (Fig. 2 / Fig. 3 pre-measurement layer before
$M_X$). -/
theorem fig3ExtractionLayer_tensorDataAnc_ceCatState_mem_fixedWeightSubspace {n w w_data : ℕ}
    (q : Fin (2 * w) ↪ Fin n) (pX pZ : Fin (2 * w) → Bool) (c : Bool)
    {ψ : QuantumInformation.QubitSpace n} (hψ : ψ ∈ fixedWeightSubspace n w_data)
    (hg : (signedSupportPauli q pX pZ c).toLinearMap ψ ∈ fixedWeightSubspace n w_data) :
    fig3ExtractionLayer q pX pZ (tensorDataAnc ψ (ceCatState w)) ∈
      fixedWeightSubspace (n + 2 * w) (w_data + w) := by
  rw [← modifiedShorUnitary_eq_fig3ExtractionLayer]
  exact modifiedShorUnitary_tensorDataAnc_ceCatState_mem_fixedWeightSubspace q pX pZ c hψ hg

/-- Collective coherent noise `ccErrorOp (n + 2 * w) θ` acts as a pure global phase on the
post-extraction joint state `fig3ExtractionLayer q pX pZ (tensorDataAnc ψ (ceCatState w))` prior
to ancilla measurement whenever `ψ` and `g ψ` lie in `fixedWeightSubspace n w_data`. -/
theorem ccErrorOp_fig3ExtractionLayer_tensorDataAnc_ceCatState {n w w_data : ℕ} (θ : ℝ)
    (q : Fin (2 * w) ↪ Fin n) (pX pZ : Fin (2 * w) → Bool) (c : Bool)
    {ψ : QuantumInformation.QubitSpace n} (hψ : ψ ∈ fixedWeightSubspace n w_data)
    (hg : (signedSupportPauli q pX pZ c).toLinearMap ψ ∈ fixedWeightSubspace n w_data) :
    ccErrorOp (n + 2 * w) θ (fig3ExtractionLayer q pX pZ (tensorDataAnc ψ (ceCatState w))) =
      Complex.exp (-Complex.I * θ * (((n + 2 * w : ℕ) : ℤ) - 2 * ((w_data + w : ℕ) : ℤ))) •
        fig3ExtractionLayer q pX pZ (tensorDataAnc ψ (ceCatState w)) :=
  ccErrorOp_eq_smul_of_mem_fixedWeightSubspace θ
    (fig3ExtractionLayer_tensorDataAnc_ceCatState_mem_fixedWeightSubspace q pX pZ c hψ hg)

end TheoremNine

section OddWeightStabilizerAncilla

/-- Unsigned odd-weight Pauli product $P_{(1)} \cdots P_{(2m+1)}$ supported on sites `q`. -/
def oddWeightSupportPauliProd {n m : ℕ} (q : Fin (2 * m + 1) ↪ Fin n)
    (pX pZ : Fin (2 * m + 1) → Bool) : PauliOp n :=
  pauliProd fun k : Fin (2 * m + 1) ↦ singleSitePauli (q k) (pX k) (pZ k)

/-- Odd-weight stabilizer operator $g = (-1)^c P_{(1)} \cdots P_{(2m+1)}$ supported on `q`. -/
def oddWeightSignedSupportPauli {n m : ℕ} (q : Fin (2 * m + 1) ↪ Fin n)
    (pX pZ : Fin (2 * m + 1) → Bool) (c : Bool) : PauliOp n :=
  (if c then negOne else 1) * oddWeightSupportPauliProd q pX pZ

lemma oddWeightSignedSupportPauli_def {n m : ℕ} (q : Fin (2 * m + 1) ↪ Fin n)
    (pX pZ : Fin (2 * m + 1) → Bool) (c : Bool) :
    oddWeightSignedSupportPauli q pX pZ c =
      (if c then negOne else 1) * oddWeightSupportPauliProd q pX pZ := by rfl

/-- Controlled extraction layer for an odd-weight `(2 * m + 1)` stabilizer using `2 * (m + 1)`
ancilla qubits (`1` additional idle ancilla qubit), coupling ancillas `0, ..., 2 * m` to
data sites `q`. -/
noncomputable def oddWeightShorExtractionLayer {n m : ℕ} (q : Fin (2 * m + 1) ↪ Fin n)
    (pX pZ : Fin (2 * m + 1) → Bool) :
    QuantumInformation.QubitSpace (n + 2 * (m + 1)) →ₗ[ℂ]
      QuantumInformation.QubitSpace (n + 2 * (m + 1)) :=
  linearMapProd fun k : Fin (2 * m + 1) ↦
    controlledSinglePauli (ancIdx (w := m + 1) ⟨k.1, by omega⟩) (dataIdx (w := m + 1) (q k))
      (pX k) (pZ k)

/-- Odd-step data Pauli correction $P_{(2)} P_{(4)} \cdots P_{(2m)}$ on `n` data qubits. -/
def oddWeightShorCorrectionPauli {n m : ℕ} (q : Fin (2 * m + 1) ↪ Fin n)
    (pX pZ : Fin (2 * m + 1) → Bool) : PauliOp n :=
  pauliProd fun j : Fin m ↦
    singleSitePauli (q ⟨2 * j.1 + 1, by omega⟩) (pX ⟨2 * j.1 + 1, by omega⟩)
      (pZ ⟨2 * j.1 + 1, by omega⟩)

/-- Pre-measurement unitary for measuring an odd-weight `(2 * m + 1)` stabilizer using one
additional ancilla qubit (`2 * (m + 1)` ancilla qubits in `ceCatState (m + 1)`). -/
noncomputable def oddWeightShorUnitary {n m : ℕ} (q : Fin (2 * m + 1) ↪ Fin n)
    (pX pZ : Fin (2 * m + 1) → Bool) :
    QuantumInformation.QubitSpace (n + 2 * (m + 1)) →ₗ[ℂ]
      QuantumInformation.QubitSpace (n + 2 * (m + 1)) :=
  (liftDataPauli (w := m + 1) (oddWeightShorCorrectionPauli q pX pZ)).toLinearMap ∘ₗ
    oddWeightShorExtractionLayer q pX pZ

/-- Full post-Hadamard joint state for measuring a weight-`(2 * m + 1)` stabilizer using the
`(2 * m + 2)`-qubit constant-excitation ancilla state `ceCatState (m + 1)`. -/
noncomputable def oddWeightShorFinalState {n m : ℕ} (q : Fin (2 * m + 1) ↪ Fin n)
    (pX pZ : Fin (2 * m + 1) → Bool) (ψ : QuantumInformation.QubitSpace n) :
    QuantumInformation.QubitSpace (n + 2 * (m + 1)) :=
  ancillaHadamardAll n (m + 1)
    (oddWeightShorUnitary q pX pZ (tensorDataAnc ψ (ceCatState (m + 1))))

/-- Born probability of classical outcome `outcome` in odd-weight modified Shor extraction. -/
noncomputable def oddWeightSyndromeProb {n m : ℕ} (q : Fin (2 * m + 1) ↪ Fin n)
    (pX pZ : Fin (2 * m + 1) → Bool) (c : Bool) (ψ : QuantumInformation.QubitSpace n)
    (outcome : Bool) : ℝ :=
  ∑ a ∈ Finset.univ.filter
      (fun a : Fin (2 * (m + 1)) → Bool ↦ modifiedShorOutcome c a = outcome),
    ‖ancillaOutcomeSlice (oddWeightShorFinalState q pX pZ ψ) a‖ ^ 2

private lemma pauliProd_self_eq_one_of_comm {n r : ℕ} (P : Fin r → PauliOp n)
    (hsq : ∀ i, P i * P i = 1) (hcomm : ∀ i j, i ≠ j → Commute (P i) (P j)) :
    pauliProd P * pauliProd P = 1 := by
  induction r with
  | zero => simp [pauliProd_zero]
  | succ r ih =>
    rw [pauliProd_succ]
    have hc : Commute (P 0) (pauliProd fun j : Fin r ↦ P j.succ) :=
      commute_pauliProd_of_forall _ _ fun j ↦ hcomm 0 j.succ (Fin.succ_ne_zero j).symm
    have hrest := ih (fun j ↦ P j.succ) (fun j ↦ hsq j.succ)
      (fun i j hij ↦ hcomm i.succ j.succ (fun h ↦ hij (Fin.succ_injective _ h)))
    calc pauliProd P * pauliProd P
        = (P 0 * pauliProd fun j ↦ P j.succ) * (P 0 * pauliProd fun j ↦ P j.succ) := by
            rw [pauliProd_succ]
      _ = P 0 * ((pauliProd fun j ↦ P j.succ) * P 0) * pauliProd fun j ↦ P j.succ := by
            simp only [mul_assoc]
      _ = (P 0 * P 0) * ((pauliProd fun j ↦ P j.succ) * pauliProd fun j ↦ P j.succ) := by
            rw [hc.symm.eq]; simp only [mul_assoc]
      _ = 1 := by rw [hsq 0, one_mul, hrest]

private lemma pauliProd_altBit_false_odd {n : ℕ} :
    ∀ (m : ℕ) (P : Fin (2 * m + 1) → PauliOp n),
      (pauliProd fun j : Fin (2 * m + 1) ↦
          if altBitPattern false (w := m + 1) ⟨j.1, by omega⟩ then P j else 1) =
        pauliProd fun j : Fin m ↦ P ⟨2 * j.1 + 1, by omega⟩
  | 0, _ => by rw [pauliProd_succ, pauliProd_zero, pauliProd_zero]; simp [altBitPattern_def]
  | m + 1, P => by
    let P' : Fin (2 * m + 1) → PauliOp n := fun k ↦ P ⟨k.1 + 2, by omega⟩
    have ih := pauliProd_altBit_false_odd m P'
    have h0 : altBitPattern false (w := m + 2) ⟨(0 : Fin (2 * (m + 1) + 1)).1, by omega⟩ =
        false := by simp [altBitPattern_def]
    have h1 : altBitPattern false (w := m + 2)
        ⟨(Fin.succ (0 : Fin (2 * m + 2))).1, by omega⟩ = true := by
      rw [altBitPattern_def, Fin.val_succ, Fin.val_zero]; decide
    have hshift : ∀ k : Fin (2 * m + 1),
        altBitPattern false (w := m + 2) ⟨k.1 + 2, by omega⟩ =
          altBitPattern false (w := m + 1) ⟨k.1, by omega⟩ := fun k ↦ by
      simp [altBitPattern_def, Nat.even_add]
    rw [pauliProd_succ, pauliProd_succ, h0, h1, ite_eq_right Bool.false_ne_true, one_mul,
      ite_eq_left rfl]
    have htail : (pauliProd fun j : Fin (2 * m + 1) ↦
        if altBitPattern false (w := m + 2) ⟨j.succ.succ.1, by omega⟩ then P j.succ.succ else 1) =
        pauliProd fun j : Fin (2 * m + 1) ↦
          if altBitPattern false (w := m + 1) ⟨j.1, by omega⟩ then P' j else 1 := by
      congr 1; funext j
      have h1p : P j.succ.succ = P' j := congrArg P (Fin.ext (by simp [Fin.val_succ]))
      have h2p : altBitPattern false (w := m + 2) ⟨j.succ.succ.1, by omega⟩ =
          altBitPattern false (w := m + 1) ⟨j.1, by omega⟩ := by rw [← hshift j]; congr 2
      rw [h1p, h2p]
    change P (Fin.succ 0) * (pauliProd fun j : Fin (2 * m + 1) ↦ _) = _
    rw [htail, ih, pauliProd_succ]
    refine congrArg₂ (· * ·) (congrArg P (Fin.ext (by simp)))
      (congrArg pauliProd (funext fun j ↦ congrArg P (Fin.ext (by dsimp; omega))))

private lemma pauliProd_altBit_true_odd {n : ℕ} :
    ∀ (m : ℕ) (P : Fin (2 * m + 1) → PauliOp n),
      (pauliProd fun j : Fin (2 * m + 1) ↦
          if altBitPattern true (w := m + 1) ⟨j.1, by omega⟩ then P j else 1) =
        pauliProd fun j : Fin (m + 1) ↦ P ⟨2 * j.1, by omega⟩
  | 0, P => by
    rw [pauliProd_succ, pauliProd_zero, pauliProd_succ, pauliProd_zero]
    simp [altBitPattern_def]
  | m + 1, P => by
    let P' : Fin (2 * m + 1) → PauliOp n := fun k ↦ P ⟨k.1 + 2, by omega⟩
    have ih := pauliProd_altBit_true_odd m P'
    have h0 : altBitPattern true (w := m + 2) ⟨(0 : Fin (2 * (m + 1) + 1)).1, by omega⟩ =
        true := by simp [altBitPattern_def]
    have h1 : altBitPattern true (w := m + 2)
        ⟨(Fin.succ (0 : Fin (2 * m + 2))).1, by omega⟩ = false := by
      rw [altBitPattern_def, Fin.val_succ, Fin.val_zero]; decide
    have hshift : ∀ k : Fin (2 * m + 1),
        altBitPattern true (w := m + 2) ⟨k.1 + 2, by omega⟩ =
          altBitPattern true (w := m + 1) ⟨k.1, by omega⟩ := fun k ↦ by
      simp [altBitPattern_def, Nat.even_add]
    rw [pauliProd_succ, pauliProd_succ, h0, h1, ite_eq_left rfl, ite_eq_right Bool.false_ne_true,
      one_mul]
    have htail : (pauliProd fun j : Fin (2 * m + 1) ↦
        if altBitPattern true (w := m + 2) ⟨j.succ.succ.1, by omega⟩ then P j.succ.succ else 1) =
        pauliProd fun j : Fin (2 * m + 1) ↦
          if altBitPattern true (w := m + 1) ⟨j.1, by omega⟩ then P' j else 1 := by
      congr 1; funext j
      have h1p : P j.succ.succ = P' j := congrArg P (Fin.ext (by simp [Fin.val_succ]))
      have h2p : altBitPattern true (w := m + 2) ⟨j.succ.succ.1, by omega⟩ =
          altBitPattern true (w := m + 1) ⟨j.1, by omega⟩ := by rw [← hshift j]; congr 2
      rw [h1p, h2p]
    have hrhs : (pauliProd fun j : Fin (m + 2) ↦ P ⟨2 * j.1, by omega⟩) =
        P 0 * pauliProd fun j : Fin (m + 1) ↦ P ⟨2 * j.1 + 2, by omega⟩ := by
      rw [pauliProd_succ]
      refine congrArg₂ (· * ·) (congrArg P (Fin.ext (by simp)))
        (congrArg pauliProd (funext fun j ↦ congrArg P (Fin.ext (by simp [Fin.val_succ]; omega))))
    change P 0 * (pauliProd fun j : Fin (2 * m + 1) ↦ _) = _
    rw [htail, ih, hrhs]

private lemma pauliProd_odd_mul_even_odd {n : ℕ} :
    ∀ (m : ℕ) (P : Fin (2 * m + 1) → PauliOp n),
      (∀ i j, i ≠ j → Commute (P i) (P j)) →
      (pauliProd fun j : Fin m ↦ P ⟨2 * j.1 + 1, by omega⟩) *
        (pauliProd fun j : Fin (m + 1) ↦ P ⟨2 * j.1, by omega⟩) = pauliProd P
  | 0, P, _ => by rw [pauliProd_zero, one_mul, pauliProd_succ, pauliProd_zero, pauliProd_succ,
      pauliProd_zero]; rfl
  | m + 1, P, hcomm => by
    let P' : Fin (2 * m + 1) → PauliOp n := fun k ↦ P ⟨k.1 + 2, by omega⟩
    have ih := pauliProd_odd_mul_even_odd m P' fun i j hij ↦
      hcomm _ _ (Fin.ne_of_val_ne (by dsimp; intro h; apply hij; ext; omega))
    have hodd_eq : (pauliProd fun j : Fin (m + 1) ↦ P ⟨2 * j.1 + 1, by omega⟩) =
        P ⟨1, by omega⟩ * pauliProd (fun j : Fin m ↦ P' ⟨2 * j.1 + 1, by omega⟩) := by
      rw [pauliProd_succ]; refine congrArg₂ (· * ·) rfl (congrArg pauliProd (funext fun j ↦
        congrArg P (Fin.ext (by dsimp; omega))))
    have heven_eq : (pauliProd fun j : Fin (m + 2) ↦ P ⟨2 * j.1, by omega⟩) =
        P ⟨0, by omega⟩ * pauliProd (fun j : Fin (m + 1) ↦ P' ⟨2 * j.1, by omega⟩) := by
      rw [pauliProd_succ]; refine congrArg₂ (· * ·) rfl (congrArg pauliProd (funext fun j ↦
        congrArg P (Fin.ext (by dsimp; omega))))
    have hP_eq : pauliProd P = P ⟨0, by omega⟩ * (P ⟨1, by omega⟩ * pauliProd P') := by
      rw [pauliProd_succ, pauliProd_succ, Fin.succ_zero_eq_one]
      refine congrArg₂ (· * ·) (congrArg P (Fin.ext rfl))
        (congrArg₂ (· * ·) (congrArg P (Fin.ext rfl))
          (congrArg pauliProd (funext fun j ↦ congrArg P (Fin.ext (by simp [Fin.val_succ])))))
    have h01 : Commute (P ⟨1, by omega⟩) (P ⟨0, by omega⟩) :=
      hcomm _ _ (Fin.ne_of_val_ne (by simp))
    have h0odd : Commute (pauliProd fun j : Fin m ↦ P' ⟨2 * j.1 + 1, by omega⟩)
        (P ⟨0, by omega⟩) :=
      (commute_pauliProd_of_forall _ _ fun j ↦
        hcomm _ _ (Fin.ne_of_val_ne (by dsimp; omega))).symm
    rw [hodd_eq, heven_eq, hP_eq]
    calc (P ⟨1, by omega⟩ * pauliProd fun j : Fin m ↦ P' ⟨2 * j.1 + 1, by omega⟩) *
          (P ⟨0, by omega⟩ * pauliProd fun j : Fin (m + 1) ↦ P' ⟨2 * j.1, by omega⟩)
        = P ⟨1, by omega⟩ * ((pauliProd fun j : Fin m ↦ P' ⟨2 * j.1 + 1, by omega⟩) *
            P ⟨0, by omega⟩) * pauliProd fun j : Fin (m + 1) ↦ P' ⟨2 * j.1, by omega⟩ := by
          simp only [mul_assoc]
      _ = (P ⟨1, by omega⟩ * P ⟨0, by omega⟩) *
            ((pauliProd fun j : Fin m ↦ P' ⟨2 * j.1 + 1, by omega⟩) *
              pauliProd fun j : Fin (m + 1) ↦ P' ⟨2 * j.1, by omega⟩) := by
          rw [h0odd.eq]; simp only [mul_assoc]
      _ = P ⟨0, by omega⟩ * (P ⟨1, by omega⟩ * pauliProd P') := by rw [h01.eq, ih, mul_assoc]

/-- Ancilla-outcome slice decomposition for odd-weight `(2 * m + 1)` modified Shor extraction
using one additional ancilla qubit in `ceCatState (m + 1)`. -/
theorem oddWeightShorFinalState_ancillaOutcomeSlice {n m : ℕ} (q : Fin (2 * m + 1) ↪ Fin n)
    (pX pZ : Fin (2 * m + 1) → Bool) (c : Bool) (ψ : QuantumInformation.QubitSpace n)
    (a : Fin (2 * (m + 1)) → Bool) :
    ancillaOutcomeSlice (oddWeightShorFinalState q pX pZ ψ) a =
      (((Real.sqrt 2 / (2 : ℝ) ^ (m + 1) : ℝ) : ℂ) * ancillaIZSign a) •
        (if Even (qubitBitWeight a) then
          (1 / 2 : ℂ) • (ψ + (if c then (-1 : ℂ) else 1) •
            (oddWeightSignedSupportPauli q pX pZ c).toLinearMap ψ)
        else
          (1 / 2 : ℂ) • (ψ - (if c then (-1 : ℂ) else 1) •
            (oddWeightSignedSupportPauli q pX pZ c).toLinearMap ψ)) := by
  let P : Fin (2 * m + 1) → PauliOp n := fun k ↦ singleSitePauli (q k) (pX k) (pZ k)
  have hcomm : ∀ i j, i ≠ j → Commute (P i) (P j) := fun i j hij ↦
    singleSitePauli_comm (fun h ↦ hij (q.injective h)) _ _ _ _
  have hunit : oddWeightShorUnitary q pX pZ (tensorDataAnc ψ (ceCatState (m + 1))) =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) •
        (tensorDataAnc ψ (QuantumInformation.ket (altBitPattern false)) +
          tensorDataAnc ((if c then (-1 : ℂ) else 1) •
            (oddWeightSignedSupportPauli q pX pZ c).toLinearMap ψ)
            (QuantumInformation.ket (altBitPattern true))) := by
    rw [ceCatState_def, tensorDataAnc_smul_right, tensorDataAnc_add_right, map_smul, map_add]
    congr 1
    have hF : oddWeightShorUnitary q pX pZ
        (tensorDataAnc ψ (QuantumInformation.ket (altBitPattern false))) =
        tensorDataAnc ψ (QuantumInformation.ket (altBitPattern false)) := by
      rw [oddWeightShorUnitary, LinearMap.comp_apply, oddWeightShorExtractionLayer,
        linearMapProd_controlled_tensorDataAnc_ket _ _ _ _ (fun a b hab h ↦ hab (q.injective h)),
        pauliProd_altBit_false_odd m P, liftDataPauli_toLinearMap_tensorDataAnc,
        ← mul_apply_eq_comp, ← map_mul]
      have hsq : oddWeightShorCorrectionPauli q pX pZ *
          (pauliProd fun j : Fin m ↦ P ⟨2 * j.1 + 1, by omega⟩) = 1 :=
        pauliProd_self_eq_one_of_comm (fun j ↦ P ⟨2 * j.1 + 1, by omega⟩)
          (fun _ ↦ singleSitePauli_mul_self _ _ _)
          (fun i j hij ↦ hcomm _ _ (Fin.ne_of_val_ne (by dsimp; omega)))
      rw [hsq, map_one, one_apply_eq_self]
    have hT : oddWeightShorUnitary q pX pZ
        (tensorDataAnc ψ (QuantumInformation.ket (altBitPattern true))) =
        tensorDataAnc ((if c then (-1 : ℂ) else 1) •
            (oddWeightSignedSupportPauli q pX pZ c).toLinearMap ψ)
          (QuantumInformation.ket (altBitPattern true)) := by
      rw [oddWeightShorUnitary, LinearMap.comp_apply, oddWeightShorExtractionLayer,
        linearMapProd_controlled_tensorDataAnc_ket _ _ _ _ (fun a b hab h ↦ hab (q.injective h)),
        pauliProd_altBit_true_odd m P, liftDataPauli_toLinearMap_tensorDataAnc,
        ← mul_apply_eq_comp, ← map_mul]
      have hprod : oddWeightShorCorrectionPauli q pX pZ *
          (pauliProd fun j : Fin (m + 1) ↦ P ⟨2 * j.1, by omega⟩) =
          oddWeightSupportPauliProd q pX pZ := pauliProd_odd_mul_even_odd m P hcomm
      rw [hprod]
      have hsign : (if c then (-1 : ℂ) else 1) •
          (oddWeightSignedSupportPauli q pX pZ c).toLinearMap ψ =
          (oddWeightSupportPauliProd q pX pZ).toLinearMap ψ := by
        rw [oddWeightSignedSupportPauli_def]; cases c
        · simp
        · simp only [↓reduceIte, negOne_def, map_mul, phasePow_toLinearMap, phaseFactor_two,
            mul_apply_eq_comp, LinearMap.smul_apply, LinearMap.id_apply, smul_smul]; norm_num
      rw [hsign]
    rw [hF, hT]
  apply PiLp.ext; intro x
  rw [ancillaOutcomeSlice_apply, oddWeightShorFinalState, hunit, map_smul, map_add,
    PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ancillaHadamardAll_tensorDataAnc_ket,
    ancillaHadamardAll_tensorDataAnc_ket, prod_bitSpin_altBitPattern false,
    prod_bitSpin_altBitPattern true]
  by_cases he : Even (qubitBitWeight a) <;> simp only [he, Bool.false_eq_true, ↓reduceIte,
    mul_one, mul_neg, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
  · linear_combination (ancillaIZSign a * (ψ.ofLp x + (if c = true then -1 else 1) *
      ((oddWeightSignedSupportPauli q pX pZ c).toLinearMap ψ).ofLp x)) * shor_hscalar (m + 1)
  · linear_combination (ancillaIZSign a * (ψ.ofLp x - (if c = true then -1 else 1) *
      ((oddWeightSignedSupportPauli q pX pZ c).toLinearMap ψ).ofLp x)) * shor_hscalar (m + 1)

private lemma oddWeightShorFinalState_slice_of_outcome {n m : ℕ}
    (q : Fin (2 * m + 1) ↪ Fin n) (pX pZ : Fin (2 * m + 1) → Bool) (c : Bool)
    (ψ : QuantumInformation.QubitSpace n) (a : Fin (2 * (m + 1)) → Bool) :
    ancillaOutcomeSlice (oddWeightShorFinalState q pX pZ ψ) a =
      (((Real.sqrt 2 / (2 : ℝ) ^ (m + 1) : ℝ) : ℂ) * ancillaIZSign a) •
        (if modifiedShorOutcome c a then
          (1 / 2 : ℂ) • (ψ - (oddWeightSignedSupportPauli q pX pZ c).toLinearMap ψ)
        else (1 / 2 : ℂ) • (ψ + (oddWeightSignedSupportPauli q pX pZ c).toLinearMap ψ)) := by
  rw [oddWeightShorFinalState_ancillaOutcomeSlice q pX pZ c, modifiedShorOutcome]
  by_cases he : Even (qubitBitWeight a) <;> cases c <;> simp [he, sub_eq_add_neg]

private lemma oddWeightSyndromeProb_eq {n m : ℕ} (q : Fin (2 * m + 1) ↪ Fin n)
    (pX pZ : Fin (2 * m + 1) → Bool) (c : Bool) (ψ : QuantumInformation.QubitSpace n)
    (outcome : Bool) :
    oddWeightSyndromeProb q pX pZ c ψ outcome =
      ‖if outcome then (1 / 2 : ℂ) • (ψ - (oddWeightSignedSupportPauli q pX pZ c).toLinearMap ψ)
        else (1 / 2 : ℂ) • (ψ + (oddWeightSignedSupportPauli q pX pZ c).toLinearMap ψ)‖ ^ 2 := by
  rw [oddWeightSyndromeProb]
  have hterm : ∀ a ∈ Finset.univ.filter (fun a : Fin (2 * (m + 1)) → Bool ↦
      modifiedShorOutcome c a = outcome),
      ‖ancillaOutcomeSlice (oddWeightShorFinalState q pX pZ ψ) a‖ ^ 2 =
        (Real.sqrt 2 / (2 : ℝ) ^ (m + 1)) ^ 2 *
          ‖if outcome then
              (1 / 2 : ℂ) • (ψ - (oddWeightSignedSupportPauli q pX pZ c).toLinearMap ψ)
            else
              (1 / 2 : ℂ) • (ψ + (oddWeightSignedSupportPauli q pX pZ c).toLinearMap ψ)‖ ^ 2 := by
    intro a ha
    rw [oddWeightShorFinalState_slice_of_outcome, (Finset.mem_filter.mp ha).2, norm_smul,
      Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_ancillaIZSign, mul_one,
      abs_of_nonneg (div_nonneg (Real.sqrt_nonneg 2) (by positivity)), mul_pow]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const,
    card_filter_modifiedShorOutcome (Nat.succ_pos m), nsmul_eq_mul, ← mul_assoc,
    shor_hnorm1 (Nat.succ_pos m), one_mul]

/-- Total Born probability of classical syndrome `false` (`0`, eigenvalue $+1$ of odd-weight `g`)
equals `‖(1 / 2) • (ψ + g ψ)‖ ^ 2`. -/
theorem oddWeightSyndromeProb_false {n m : ℕ} (q : Fin (2 * m + 1) ↪ Fin n)
    (pX pZ : Fin (2 * m + 1) → Bool) (c : Bool) (ψ : QuantumInformation.QubitSpace n) :
    oddWeightSyndromeProb q pX pZ c ψ false =
      ‖(1 / 2 : ℂ) • (ψ + (oddWeightSignedSupportPauli q pX pZ c).toLinearMap ψ)‖ ^ 2 := by
  simpa using oddWeightSyndromeProb_eq q pX pZ c ψ false

/-- Total Born probability of classical syndrome `true` (`1`, eigenvalue $-1$ of odd-weight `g`)
equals `‖(1 / 2) • (ψ - g ψ)‖ ^ 2`. -/
theorem oddWeightSyndromeProb_true {n m : ℕ} (q : Fin (2 * m + 1) ↪ Fin n)
    (pX pZ : Fin (2 * m + 1) → Bool) (c : Bool) (ψ : QuantumInformation.QubitSpace n) :
    oddWeightSyndromeProb q pX pZ c ψ true =
      ‖(1 / 2 : ℂ) • (ψ - (oddWeightSignedSupportPauli q pX pZ c).toLinearMap ψ)‖ ^ 2 := by
  simpa using oddWeightSyndromeProb_eq q pX pZ c ψ true

/-- Projective soundness on $+1$ eigenstates for odd-weight modified Shor extraction: if `g ψ = ψ`
and `ψ` is normalized, extraction returns `false` (`0`) with probability `1` and leaves `ψ`
undisturbed on every nonzero-amplitude ancilla outcome. -/
theorem oddWeightSyndromeProb_false_of_fix {n m : ℕ} (q : Fin (2 * m + 1) ↪ Fin n)
    (pX pZ : Fin (2 * m + 1) → Bool) (c : Bool) {ψ : QuantumInformation.QubitSpace n}
    (hfix : (oddWeightSignedSupportPauli q pX pZ c).toLinearMap ψ = ψ)
    (hψ : QuantumInformation.IsNormalizedState ψ) :
    oddWeightSyndromeProb q pX pZ c ψ false = 1 ∧
      oddWeightSyndromeProb q pX pZ c ψ true = 0 ∧
      ∀ a : Fin (2 * (m + 1)) → Bool,
        ancillaOutcomeSlice (oddWeightShorFinalState q pX pZ ψ) a ≠ 0 →
        modifiedShorOutcome c a = false ∧
          ancillaOutcomeSlice (oddWeightShorFinalState q pX pZ ψ) a =
            (((Real.sqrt 2 / (2 : ℝ) ^ (m + 1) : ℝ) : ℂ) * ancillaIZSign a) • ψ := by
  have hhalf : (1 / 2 : ℂ) • (ψ + ψ) = ψ := by rw [← two_smul ℂ ψ, smul_smul]; norm_num
  refine ⟨by rw [oddWeightSyndromeProb_false, hfix, hhalf, hψ.norm_sq_eq_one],
    by rw [oddWeightSyndromeProb_true, hfix, sub_self, smul_zero, norm_zero]; norm_num,
    fun a hne ↦ ?_⟩
  rw [oddWeightShorFinalState_slice_of_outcome, hfix, sub_self, smul_zero, hhalf] at hne ⊢
  cases hout : modifiedShorOutcome c a <;> [simp; (rw [hout] at hne; simp at hne)]

/-- Projective soundness on $-1$ eigenstates for odd-weight modified Shor extraction: if `g ψ = -ψ`
and `ψ` is normalized, extraction returns `true` (`1`) with probability `1` and leaves `ψ`
undisturbed on every nonzero-amplitude ancilla outcome. -/
theorem oddWeightSyndromeProb_true_of_neg {n m : ℕ} (q : Fin (2 * m + 1) ↪ Fin n)
    (pX pZ : Fin (2 * m + 1) → Bool) (c : Bool) {ψ : QuantumInformation.QubitSpace n}
    (hneg : (oddWeightSignedSupportPauli q pX pZ c).toLinearMap ψ = -ψ)
    (hψ : QuantumInformation.IsNormalizedState ψ) :
    oddWeightSyndromeProb q pX pZ c ψ true = 1 ∧
      oddWeightSyndromeProb q pX pZ c ψ false = 0 ∧
      ∀ a : Fin (2 * (m + 1)) → Bool,
        ancillaOutcomeSlice (oddWeightShorFinalState q pX pZ ψ) a ≠ 0 →
        modifiedShorOutcome c a = true ∧
          ancillaOutcomeSlice (oddWeightShorFinalState q pX pZ ψ) a =
            (((Real.sqrt 2 / (2 : ℝ) ^ (m + 1) : ℝ) : ℂ) * ancillaIZSign a) • ψ := by
  have hhalf : (1 / 2 : ℂ) • (ψ - -ψ) = ψ := by
    rw [sub_neg_eq_add, ← two_smul ℂ ψ, smul_smul]; norm_num
  refine ⟨by rw [oddWeightSyndromeProb_true, hneg, hhalf, hψ.norm_sq_eq_one],
    by rw [oddWeightSyndromeProb_false, hneg, add_neg_cancel, smul_zero, norm_zero]; norm_num,
    fun a hne ↦ ?_⟩
  rw [oddWeightShorFinalState_slice_of_outcome, hneg, add_neg_cancel, smul_zero, hhalf] at hne ⊢
  cases hout : modifiedShorOutcome c a <;> [(rw [hout] at hne; simp at hne); simp]

/-- Odd-weight CE ancilla extraction is projective on $+1$ eigenstates and keeps the joint state
in `fixedWeightSubspace (n + 2 * (m + 1)) (w_data + (m + 1))` (hence immune to `ccErrorOp`). -/
theorem oddWeightShor_sound_and_cc_immune {n m w_data : ℕ} (q : Fin (2 * m + 1) ↪ Fin n)
    (pX pZ : Fin (2 * m + 1) → Bool) (c : Bool) (θ : ℝ)
    {ψ : QuantumInformation.QubitSpace n}
    (hfix : (oddWeightSignedSupportPauli q pX pZ c).toLinearMap ψ = ψ)
    (hψnorm : QuantumInformation.IsNormalizedState ψ) (hψce : ψ ∈ fixedWeightSubspace n w_data) :
    oddWeightSyndromeProb q pX pZ c ψ false = 1 ∧
      oddWeightSyndromeProb q pX pZ c ψ true = 0 ∧
      ccErrorOp (n + 2 * (m + 1)) θ (tensorDataAnc ψ (ceCatState (m + 1))) =
        Complex.exp (-Complex.I * θ *
          (((n + 2 * (m + 1) : ℕ) : ℤ) - 2 * ((w_data + (m + 1) : ℕ) : ℤ))) •
          tensorDataAnc ψ (ceCatState (m + 1)) :=
  let h := oddWeightSyndromeProb_false_of_fix q pX pZ c hfix hψnorm
  ⟨h.1, h.2.1, ccErrorOp_tensorDataAnc_ceCatState θ hψce⟩

/-- Predicate asserting a joint Pauli fault `E` on `n + 2 * (m + 1)` qubits is supported only on
the coupled pair `{ancIdx k₀, dataIdx (q ⟨k₀.1, h⟩)}` when `k₀.1 < 2 * m + 1`, and only on
`{ancIdx k₀}` when `k₀` is the idle ancilla qubit (`k₀.1 = 2 * m + 1`). -/
def IsSupportedOnOddSitePair {n m : ℕ} (q : Fin (2 * m + 1) ↪ Fin n)
    (k₀ : Fin (2 * (m + 1))) (E : PauliOp (n + 2 * (m + 1))) : Prop :=
  ∀ idx : Fin (n + 2 * (m + 1)),
    idx ≠ ancIdx (w := m + 1) k₀ →
    (∀ h : k₀.1 < 2 * m + 1, idx ≠ dataIdx (w := m + 1) (q ⟨k₀.1, h⟩)) →
    E.xVec idx = false ∧ E.zVec idx = false

private lemma isSupportedOnOddSitePair_conjControlledPauli {n m : ℕ}
    (q : Fin (2 * m + 1) ↪ Fin n) (k₀ : Fin (2 * (m + 1))) (j : Fin (2 * m + 1)) (px pz : Bool)
    {E : PauliOp (n + 2 * (m + 1))} (hE : IsSupportedOnOddSitePair q k₀ E) :
    IsSupportedOnOddSitePair q k₀
      (conjControlledPauli (ancIdx (w := m + 1) ⟨j.1, by omega⟩)
        (dataIdx (w := m + 1) (q j)) px pz E) := by
  by_cases hjk : j.1 = k₀.1
  · intro idx h1 h2
    have hE0 := hE idx h1 h2
    have hj_eq : (⟨j.1, by omega⟩ : Fin (2 * (m + 1))) = k₀ := Fin.ext hjk
    have h1' : idx ≠ ancIdx (w := m + 1) ⟨j.1, by omega⟩ := hj_eq.symm ▸ h1
    have hj_eq2 : j = ⟨k₀.1, hjk ▸ j.2⟩ := Fin.ext hjk
    have h2' : idx ≠ dataIdx (w := m + 1) (q j) := (congrArg q hj_eq2).symm ▸ h2 (hjk ▸ j.2)
    refine ⟨?_, ?_⟩
    · simp only [conjControlledPauli, mul_xVec]
      split_ifs <;> simp [h2', hE0.1]
    · simp only [conjControlledPauli, mul_zVec]
      split_ifs <;> simp [h1', h2', hE0.2]
  · have hEj_anc := hE (ancIdx (w := m + 1) ⟨j.1, by omega⟩)
      (fun h ↦ hjk (congrArg Fin.val (ancIdx_injective h)))
      (fun _ ↦ ancIdx_ne_dataIdx _ _)
    have hEj_dat := hE (dataIdx (w := m + 1) (q j)) (dataIdx_ne_ancIdx _ _)
      (fun _ heq ↦ hjk (congrArg Fin.val (q.injective (dataIdx_injective heq))))
    have hcomm : singleSitePauli (dataIdx (w := m + 1) (q j)) px pz * E =
        E * singleSitePauli (dataIdx (w := m + 1) (q j)) px pz := by
      refine (PauliOp.commute_iff _ _).mpr (Finset.sum_eq_zero fun idx _ ↦ ?_)
      by_cases hi : idx = dataIdx (w := m + 1) (q j)
      · subst hi; simp [hEj_dat.1, hEj_dat.2]
      · simp [hi]
    have heq : conjControlledPauli (ancIdx (w := m + 1) ⟨j.1, by omega⟩)
        (dataIdx (w := m + 1) (q j)) px pz E = E := by
      simp [conjControlledPauli, hcomm, hEj_anc.1]
    rwa [heq]

/-- Single-ancilla fault-tolerance across the odd-weight modified Shor extraction unitary: any
single Pauli fault on ancilla qubit `ancIdx k₀` propagates through `oddWeightShorUnitary` to a
joint Pauli error `E'` satisfying `IsSupportedOnOddSitePair q k₀ E'` whose data restriction has
weight at most `1` (and weight `0` when `k₀` is the idle ancilla qubit `k₀.1 = 2 * m + 1`). -/
theorem oddWeightShor_ancillaSingleFault_dataPauli_weight_le_one {n m : ℕ}
    (q : Fin (2 * m + 1) ↪ Fin n) (pX pZ : Fin (2 * m + 1) → Bool)
    (k₀ : Fin (2 * (m + 1))) (px pz : Bool) :
    ∃ E' : PauliOp (n + 2 * (m + 1)),
      oddWeightShorUnitary q pX pZ ∘ₗ
          (singleSitePauli (ancIdx (w := m + 1) k₀) px pz).toLinearMap =
        E'.toLinearMap ∘ₗ oddWeightShorUnitary q pX pZ ∧
      IsSupportedOnOddSitePair q k₀ E' ∧ (dataPauli E').weight ≤ 1 := by
  have hsteps : ∀ (r : ℕ) (st : Fin r → Fin (2 * m + 1)) (F : PauliOp (n + 2 * (m + 1))),
      IsSupportedOnOddSitePair q k₀ F →
      ∃ F' : PauliOp (n + 2 * (m + 1)),
        (linearMapProd fun s : Fin r ↦
            controlledSinglePauli (ancIdx (w := m + 1) ⟨(st s).1, by omega⟩)
              (dataIdx (w := m + 1) (q (st s))) (pX (st s)) (pZ (st s))) ∘ₗ F.toLinearMap =
          F'.toLinearMap ∘ₗ
            (linearMapProd fun s : Fin r ↦
              controlledSinglePauli (ancIdx (w := m + 1) ⟨(st s).1, by omega⟩)
                (dataIdx (w := m + 1) (q (st s))) (pX (st s)) (pZ (st s))) ∧
        IsSupportedOnOddSitePair q k₀ F' := by
    intro r; induction r with
    | zero => intro _ F hF; exact ⟨F, by simp [linearMapProd_zero], hF⟩
    | succ r ih =>
      intro st F hF
      have hct := ancIdx_ne_dataIdx (w := m + 1) ⟨(st 0).1, by omega⟩ (q (st 0))
      let G := controlledSinglePauli (ancIdx (w := m + 1) ⟨(st 0).1, by omega⟩)
        (dataIdx (w := m + 1) (q (st 0))) (pX (st 0)) (pZ (st 0))
      have h0 : G ∘ₗ F.toLinearMap =
          (conjControlledPauli (ancIdx (w := m + 1) ⟨(st 0).1, by omega⟩)
            (dataIdx (w := m + 1) (q (st 0))) (pX (st 0)) (pZ (st 0)) F).toLinearMap ∘ₗ G := by
        calc G ∘ₗ F.toLinearMap
            = G ∘ₗ (F.toLinearMap ∘ₗ (G ∘ₗ G)) := by
                rw [controlledSinglePauli_comp_self hct, LinearMap.comp_id]
          _ = (G ∘ₗ F.toLinearMap ∘ₗ G) ∘ₗ G := by simp only [LinearMap.comp_assoc]
          _ = _ := by rw [controlledSinglePauli_conj_pauli hct]
      obtain ⟨F', hF', hp'⟩ := ih (fun s ↦ st s.succ) _
        (isSupportedOnOddSitePair_conjControlledPauli q k₀ (st 0) (pX (st 0)) (pZ (st 0)) hF)
      exact ⟨F', by rw [linearMapProd_succ, LinearMap.comp_assoc, h0, ← LinearMap.comp_assoc, hF',
        LinearMap.comp_assoc], hp'⟩
  have hinit : IsSupportedOnOddSitePair q k₀
      (singleSitePauli (ancIdx (w := m + 1) k₀) px pz) := fun idx h1 _ ↦ by simp [h1]
  obtain ⟨E₁, hE₁, hp₁⟩ := hsteps (2 * m + 1) id _ hinit
  let D := liftDataPauli (w := m + 1) (oddWeightShorCorrectionPauli q pX pZ)
  have hD2 : D * D = 1 := by
    dsimp only [D]
    rw [← liftDataPauli_mul, ← liftDataPauli_one (n := n) (w := m + 1)]
    congr 1
    exact pauliProd_self_eq_one_of_comm _ (fun _ ↦ singleSitePauli_mul_self _ _ _)
      (fun i j hij ↦ singleSitePauli_comm
        (fun h ↦ hij (Fin.ext (by have hv := congrArg Fin.val (q.injective h); dsimp at hv; omega)))
        _ _ _ _)
  have hcorr : D.toLinearMap ∘ₗ E₁.toLinearMap = (D * E₁ * D).toLinearMap ∘ₗ D.toLinearMap := by
    rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul, mul_assoc, hD2,
      mul_one]
  have hp' : IsSupportedOnOddSitePair q k₀ (D * E₁ * D) := fun idx h1 h2 ↦
    ⟨by simp [(hp₁ idx h1 h2).1], by simp [(hp₁ idx h1 h2).2]⟩
  have hwt : (dataPauli (D * E₁ * D)).weight ≤ 1 := by
    rw [PauliOp.weight_def]
    by_cases hk : k₀.1 < 2 * m + 1
    · refine (Finset.card_le_card (s := _) (t := {q ⟨k₀.1, hk⟩}) fun i hi ↦ ?_).trans (by simp)
      rw [Finset.mem_filter] at hi; rw [Finset.mem_singleton]; by_contra hne
      have hpair := hp' (dataIdx (w := m + 1) i) (dataIdx_ne_ancIdx i k₀)
        (fun _ heq ↦ hne (dataIdx_injective heq))
      simp only [Finset.mem_univ, true_and, dataPauli, hpair.1, hpair.2, Bool.or_self,
        Bool.false_eq_true] at hi
    · have hempty : (Finset.univ.filter fun i : Fin n ↦
          (dataPauli (D * E₁ * D)).xVec i || (dataPauli (D * E₁ * D)).zVec i) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        have hpair := hp' (dataIdx (w := m + 1) i) (dataIdx_ne_ancIdx i k₀)
          (fun h' ↦ absurd h' hk)
        simp only [dataPauli, hpair.1, hpair.2, Bool.or_self, Bool.false_eq_true, not_false_eq_true]
      rw [hempty]; simp
  refine ⟨D * E₁ * D, ?_, hp', hwt⟩
  change (D.toLinearMap ∘ₗ oddWeightShorExtractionLayer q pX pZ) ∘ₗ _ =
    _ ∘ₗ (D.toLinearMap ∘ₗ oddWeightShorExtractionLayer q pX pZ)
  have hE₁' : oddWeightShorExtractionLayer q pX pZ ∘ₗ
        (singleSitePauli (ancIdx (w := m + 1) k₀) px pz).toLinearMap =
      E₁.toLinearMap ∘ₗ oddWeightShorExtractionLayer q pX pZ := by
    simpa only [oddWeightShorExtractionLayer, id_eq] using hE₁
  rw [LinearMap.comp_assoc, hE₁', ← LinearMap.comp_assoc, hcorr, LinearMap.comp_assoc]

end OddWeightStabilizerAncilla

section FigTwoFourOneTwoCircuit

/-- Support embedding `(0, 1)` in `Fin 4` for the first `-Z_0 Z_1` stabilizer of `ceCSS412`. -/
def ce412Z01Emb : Fin (2 * 1) ↪ Fin 4 := ⟨fun j ↦ ⟨j.1, by omega⟩, fun _ _ h ↦ Fin.ext (by
  simpa using congrArg Fin.val h)⟩

/-- Support embedding `(2, 3)` in `Fin 4` for the second `-Z_2 Z_3` stabilizer of `ceCSS412`. -/
def ce412Z23Emb : Fin (2 * 1) ↪ Fin 4 := ⟨fun j ↦ ⟨j.1 + 2, by omega⟩, fun _ _ h ↦ Fin.ext (by
  have hv := congrArg Fin.val h; dsimp at hv; omega)⟩

/-- Support embedding `(0, 1, 2, 3)` in `Fin 4` for the `X_0 X_1 X_2 X_3` stabilizer of
`ceCSS412`. -/
def ce412XEmb : Fin (2 * 2) ↪ Fin 4 := Function.Embedding.refl (Fin 4)

private lemma ce412Z01Emb_apply (j : Fin (2 * 1)) : ce412Z01Emb j = ⟨j.1, by omega⟩ := by rfl
private lemma ce412Z23Emb_apply (j : Fin (2 * 1)) : ce412Z23Emb j = ⟨j.1 + 2, by omega⟩ := by rfl

lemma signedSupportPauli_ce412Z01 :
    signedSupportPauli ce412Z01Emb (fun _ ↦ false) (fun _ ↦ true) true =
      dualRailPairZ (0 : Fin 2) := by
  rw [signedSupportPauli_def, supportPauliProd_def, dualRailPairZ_def]
  simp only [↓reduceIte]
  change negOne * (singleSitePauli (ce412Z01Emb 0) false true *
    (singleSitePauli (ce412Z01Emb 1) false true * 1)) = _
  have h0 : ce412Z01Emb 0 = 0 := by decide
  have h1 : ce412Z01Emb 1 = 1 := by decide
  simp [h0, h1, evenIdx_def, oddIdx_def]

lemma signedSupportPauli_ce412Z23 :
    signedSupportPauli ce412Z23Emb (fun _ ↦ false) (fun _ ↦ true) true =
      dualRailPairZ (1 : Fin 2) := by
  rw [signedSupportPauli_def, supportPauliProd_def, dualRailPairZ_def]
  simp only [↓reduceIte]
  change negOne * (singleSitePauli (ce412Z23Emb 0) false true *
    (singleSitePauli (ce412Z23Emb 1) false true * 1)) = _
  have h0 : ce412Z23Emb 0 = 2 := by decide
  have h1 : ce412Z23Emb 1 = 3 := by decide
  simp [h0, h1, evenIdx_def, oddIdx_def]

lemma signedSupportPauli_ce412X :
    signedSupportPauli ce412XEmb (fun _ ↦ true) (fun _ ↦ false) false =
      pauliXVec (fun _ : Fin 4 ↦ 1) := by
  rw [signedSupportPauli_def, supportPauliProd_def]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul, ce412XEmb, Function.Embedding.refl_apply]
  rw [pauliProd_succ, pauliProd_succ, pauliProd_succ, pauliProd_succ, pauliProd_zero, mul_one]
  simp only [singleSitePauli_true_false]
  ext m
  · simp [pauliXVec_phase, mul_phase, pauliX_phase, pauliX_zVec]
  · simp only [mul_xVec, pauliX_xVec, pauliXVec_xVec, zmod2ToBool_apply]
    fin_cases m <;> decide
  · simp [pauliXVec_zVec, pauliX_zVec]

/-- Gate-level Fig. 2 decomposition for `-Z_0 Z_1`: `c0zOp (ancIdx 1) (dataIdx 1) ∘ₗ czOp ...`.
-/
theorem fig3ExtractionLayer_ce412Z01_eq :
    fig3ExtractionLayer ce412Z01Emb (fun _ ↦ false) (fun _ ↦ true) =
      c0zOp (ancIdx 1) (dataIdx 1) ∘ₗ czOp (ancIdx 0) (dataIdx 0) := by
  rw [fig3ExtractionLayer_def, linearMapProd_succ, linearMapProd_succ, linearMapProd_zero,
    LinearMap.id_comp]
  have h0 : Even (0 : ℕ) := by decide
  have h1 : ¬ Even (1 : ℕ) := by decide
  simp only [Fin.val_zero, h0, ↓reduceIte, Fin.val_succ, zero_add, h1,
    ce412Z01Emb_apply, Fin.isValue, controlledSinglePauli_false_true (ancIdx_ne_dataIdx _ _),
    zeroControlledSinglePauli_false_true (ancIdx_ne_dataIdx _ _)]
  rfl

/-- Gate-level Fig. 2 decomposition for `-Z_2 Z_3`: `c0zOp (ancIdx 1) (dataIdx 3) ∘ₗ czOp ...`.
-/
theorem fig3ExtractionLayer_ce412Z23_eq :
    fig3ExtractionLayer ce412Z23Emb (fun _ ↦ false) (fun _ ↦ true) =
      c0zOp (ancIdx 1) (dataIdx 3) ∘ₗ czOp (ancIdx 0) (dataIdx 2) := by
  rw [fig3ExtractionLayer_def, linearMapProd_succ, linearMapProd_succ, linearMapProd_zero,
    LinearMap.id_comp]
  have h0 : Even (0 : ℕ) := by decide
  have h1 : ¬ Even (1 : ℕ) := by decide
  simp only [Fin.val_zero, h0, ↓reduceIte, Fin.val_succ, zero_add, h1,
    ce412Z23Emb_apply, Fin.isValue, controlledSinglePauli_false_true (ancIdx_ne_dataIdx _ _),
    zeroControlledSinglePauli_false_true (ancIdx_ne_dataIdx _ _)]
  rfl

/-- Gate-level Fig. 2 decomposition for `X_0 X_1 X_2 X_3` (green block). -/
theorem fig3ExtractionLayer_ce412X_eq :
    fig3ExtractionLayer ce412XEmb (fun _ ↦ true) (fun _ ↦ false) =
      c0notOp (ancIdx 3) (dataIdx 3) ∘ₗ cnotOp (ancIdx 2) (dataIdx 2) ∘ₗ
        c0notOp (ancIdx 1) (dataIdx 1) ∘ₗ cnotOp (ancIdx 0) (dataIdx 0) := by
  rw [fig3ExtractionLayer_def, linearMapProd_succ, linearMapProd_succ, linearMapProd_succ,
    linearMapProd_succ, linearMapProd_zero, LinearMap.id_comp]
  have h3 : ¬ Even (3 : ℕ) := by decide
  simp [ce412XEmb, controlledSinglePauli_true_false, zeroControlledSinglePauli_true_false,
    LinearMap.comp_assoc, h3]

/-- Complete Fig. 2 fault-tolerance and exact collective coherent noise
immunity for the `[[4, 1, 2]]` 2-CE CSS code `ceCSS412`: every codeword `ψ` lies in
`fixedWeightSubspace 4 2`, all three syndrome extractions (`-Z_0 Z_1`, `-Z_2 Z_3`,
`X_0 X_1 X_2 X_3`) succeed with probability `1`, and `ccErrorOp` acts strictly as the identity
(`exp 0 = 1`) before and after each alternating `fig3ExtractionLayer`. -/
theorem fig2_ceCSS412_circuit_sound (θ : ℝ) {ψ : QuantumInformation.QubitSpace 4}
    (hψ : ψ ∈ ceCSS412.toStabilizerCode.codespace)
    (hnorm : QuantumInformation.IsNormalizedState ψ) :
    ψ ∈ fixedWeightSubspace 4 2 ∧
      (syndromeProb ce412Z01Emb (fun _ ↦ false) (fun _ ↦ true) true ψ false = 1 ∧
        syndromeProb ce412Z23Emb (fun _ ↦ false) (fun _ ↦ true) true ψ false = 1 ∧
        syndromeProb ce412XEmb (fun _ ↦ true) (fun _ ↦ false) false ψ false = 1) ∧
      ccErrorOp 6 θ (fig3ExtractionLayer ce412Z01Emb (fun _ ↦ false) (fun _ ↦ true)
          (tensorDataAnc ψ (ceCatState 1))) =
        fig3ExtractionLayer ce412Z01Emb (fun _ ↦ false) (fun _ ↦ true)
          (tensorDataAnc ψ (ceCatState 1)) ∧
      ccErrorOp 6 θ (fig3ExtractionLayer ce412Z23Emb (fun _ ↦ false) (fun _ ↦ true)
          (tensorDataAnc ψ (ceCatState 1))) =
        fig3ExtractionLayer ce412Z23Emb (fun _ ↦ false) (fun _ ↦ true)
          (tensorDataAnc ψ (ceCatState 1)) ∧
      ccErrorOp 8 θ (fig3ExtractionLayer ce412XEmb (fun _ ↦ true) (fun _ ↦ false)
          (tensorDataAnc ψ (ceCatState 2))) =
        fig3ExtractionLayer ce412XEmb (fun _ ↦ true) (fun _ ↦ false)
          (tensorDataAnc ψ (ceCatState 2)) := by
  have hce : ψ ∈ fixedWeightSubspace 4 2 := isCECSSCode_ceCSS412 hψ
  have hz01 : (signedSupportPauli ce412Z01Emb (fun _ ↦ false) (fun _ ↦ true) true).toLinearMap ψ =
      ψ := by rw [signedSupportPauli_ce412Z01]; exact hψ _ dualRailPairZ_zero_mem_ceCSS412
  have hz23 : (signedSupportPauli ce412Z23Emb (fun _ ↦ false) (fun _ ↦ true) true).toLinearMap ψ =
      ψ := by rw [signedSupportPauli_ce412Z23]; exact hψ _ dualRailPairZ_one_mem_ceCSS412
  have hx4 : (signedSupportPauli ce412XEmb (fun _ ↦ true) (fun _ ↦ false) false).toLinearMap ψ =
      ψ := by rw [signedSupportPauli_ce412X]; exact hψ _ pauliXVec_allOnes_mem_ceCSS412
  have hcc6a := ccErrorOp_fig3ExtractionLayer_tensorDataAnc_ceCatState θ ce412Z01Emb
    (fun _ ↦ false) (fun _ ↦ true) true hce (hz01.symm ▸ hce)
  have hcc6b := ccErrorOp_fig3ExtractionLayer_tensorDataAnc_ceCatState θ ce412Z23Emb
    (fun _ ↦ false) (fun _ ↦ true) true hce (hz23.symm ▸ hce)
  have hcc8 := ccErrorOp_fig3ExtractionLayer_tensorDataAnc_ceCatState θ ce412XEmb
    (fun _ ↦ true) (fun _ ↦ false) false hce (hx4.symm ▸ hce)
  simp only [show (((4 + 2 * 1 : ℕ) : ℤ) - 2 * ((2 + 1 : ℕ) : ℤ) : ℂ) = 0 by norm_num,
    show (((4 + 2 * 2 : ℕ) : ℤ) - 2 * ((2 + 2 : ℕ) : ℤ) : ℂ) = 0 by norm_num,
    mul_zero, Complex.exp_zero, one_smul] at hcc6a hcc6b hcc8
  exact ⟨hce, ⟨(syndromeProb_false_of_fix (by decide) _ _ _ _ hz01 hnorm).1,
    (syndromeProb_false_of_fix (by decide) _ _ _ _ hz23 hnorm).1,
    (syndromeProb_false_of_fix (by decide) _ _ _ _ hx4 hnorm).1⟩, hcc6a, hcc6b, hcc8⟩

end FigTwoFourOneTwoCircuit

end Papers.arxiv_2507_10395
