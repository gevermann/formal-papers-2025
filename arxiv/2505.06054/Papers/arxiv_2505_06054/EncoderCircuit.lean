module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vittorio Pagni, Gary Schmiedinghoff, Kevin
   Lively, Michael Epping, Michael Felderer, "Sublinear Classical-to-Quantum Data Encoding using
   $n$-Toffoli Gates", arXiv:2505.06054, https://arxiv.org/abs/2505.06054, DOI:
   https://doi.org/10.1109/QCE65121.2025.00034. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Foundations.Quantum.Bipartite
public import Papers.arxiv_2505_06054.ControlStrings
public import Papers.arxiv_2505_06054.Preprocessing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parallel MCX Amplitude Encoder Circuit and TSP Permutation Invariance

This module formalizes Section 3.2 and Algorithm 2 (`al:Mcx_ampl_enc`, `main.tex:372-607`) of
`arXiv:2505.06054`, constructing the full $(n + 2)$-qubit quantum circuit (`SYSTEM` of $n$ qubits,
`TARGET` of $1$ qubit, `FLAG` of $1$ qubit) on canonical `Cslib.Quantum.Circuit (n + 2)` carriers.

## Main definitions

* `Papers.arxiv_2505_06054.psiState`: the uniform entangled state
  $|\Psi_{\mathbf{b}}\rangle_{S,T} = \frac{1}{\sqrt{2^n}} \sum_i |i\rangle_S |b_i\rangle_T$.
* `Papers.arxiv_2505_06054.encodedSuperposition`: general intermediate $(n + 2)$-qubit state
  $\frac{1}{\sqrt{2^n}} \sum_i |i\rangle_S |b_i\rangle_T (R_y(\alpha_i)|0\rangle_F)$.
* `Papers.arxiv_2505_06054.hadamardLayerCircuit`,
  `Papers.arxiv_2505_06054.shiftPlacedGate`,
  `Papers.arxiv_2505_06054.mcxPlacedGate`,
  `Papers.arxiv_2505_06054.shiftCircuitFromStrings`,
  `Papers.arxiv_2505_06054.controlledRotYPlacedGate`: circuit building blocks on `Qubits (n + 2)`.
* `Papers.arxiv_2505_06054.pathMatrix`, `Papers.arxiv_2505_06054.paddedAngle`,
  `Papers.arxiv_2505_06054.pathDelta`, `Papers.arxiv_2505_06054.IsPathPerm`,
  `Papers.arxiv_2505_06054.tspCost`: path matrix $\mathbf{P}$, XOR differences $\Delta_{u,v}$,
  column permutations $\sigma$, and TSP cost $D(\sigma)$.
* `Papers.arxiv_2505_06054.mcxAmplitudeEncoderCircuit`: Algorithm 2 as an executable
  `Cslib.Quantum.Circuit (n + 2)`.
* `Papers.arxiv_2505_06054.targetState`, `Papers.arxiv_2505_06054.encodedDensity`,
  `Papers.arxiv_2505_06054.goodState`, `Papers.arxiv_2505_06054.badState`: the final encoded
  state $|\zeta\rangle$, success probability $\tilde\rho$, and normalized good/bad branches.

## Main results

* `Papers.arxiv_2505_06054.unitaryEquiv_shiftGate_psiState`:
  $\mathcal{W}_{\mathbf{b}'}|\Psi_{\mathbf{b}}\rangle =
  |\Psi_{\mathbf{b} \oplus \mathbf{b}'}\rangle$.
* `Papers.arxiv_2505_06054.run_hadamardLayerCircuit`: $H^{\otimes n} \otimes I \otimes I$
  prepares $|\zeta_{0,0}\rangle = |\Psi_{\mathbf{0}}\rangle_{S,T}|0\rangle_F$.
* `Papers.arxiv_2505_06054.eval_controlledRotY_encodedSuperposition`: exact action of
  $CR_y(\phi, T \to F)$ (`controlled_RY_on_arbitrary_superposition`), paired with
  `Papers.arxiv_2505_06054.source_note_eq_412_counterexample` for the omitted `1/2` factor in
  `main.tex:412`.
* `Papers.arxiv_2505_06054.run_mcxAmplitudeEncoderCircuit`: main correctness and TSP permutation
  invariance theorem for Algorithm 2 (`main.tex:526-607`), paired with
  `Papers.arxiv_2505_06054.source_note_alg2_line584_counterexample` clarifying
  $\Phi_{\sigma(l+1)}$ vs $\phi_l$ in `main.tex:584`.
* `Papers.arxiv_2505_06054.exists_optimal_tsp_perm`,
  `Papers.arxiv_2505_06054.length_mcxAmplitudeEncoderCircuit`: existence of a TSP-optimal column
  permutation and exact gate count $n + L + D(\sigma)$.
* `Papers.arxiv_2505_06054.measureProb_flag_true_targetState`,
  `Papers.arxiv_2505_06054.measureProb_target_true_targetState`,
  `Papers.arxiv_2505_06054.postMeasure_flag_true_targetState`,
  `Papers.arxiv_2505_06054.targetState_decomp`: FLAG measurement probability $\tilde\rho$,
  complete disentanglement of TARGET in $|0\rangle_T$, post-measurement collapse to
  $|\Psi_{\mathrm{good}}\rangle \otimes |0\rangle_T$, and exact identification with `dataDensity`
  and normalized input amplitudes.
-/

public section

namespace Papers.arxiv_2505_06054

open Cslib.Quantum Matrix Real Finset

private theorem zmod2_add_self' (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private theorem zmod2_xor_iff (t : Bool) (a b : ZMod 2) :
    (xor t (decide (b ≠ 0)) = decide (a ≠ 0)) ↔ (t = decide (a + b ≠ 0)) := by
  cases t <;> fin_cases a <;> fin_cases b <;> decide

/-! ### Three-register layout: SYSTEM ($n$), TARGET ($1$), FLAG ($1$) -/

/-- Embedding of the `(n + 1)` SYSTEM+TARGET wires into the `(n + 2)`-qubit register
(wires `0, …, n`, leaving FLAG at wire `n + 1`). -/
def sysTargetEmb (n : ℕ) : Fin (n + 1) ↪ Fin (n + 2) :=
  ⟨Fin.castSucc, Fin.castSucc_injective (n + 1)⟩

/-- Embedding of the 2-qubit `(TARGET, FLAG)` pair into wires `(n, n + 1)` of `Fin (n + 2)`. -/
def targetFlagEmb (n : ℕ) : Fin 2 ↪ Fin (n + 2) where
  toFun i := if i = 0 then ⟨n, by omega⟩ else ⟨n + 1, by omega⟩
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all

private theorem targetFlagEmb_zero (n : ℕ) : targetFlagEmb n 0 = ⟨n, by omega⟩ := rfl

private theorem targetFlagEmb_one (n : ℕ) : targetFlagEmb n 1 = ⟨n + 1, by omega⟩ := rfl

/-- Extract the $n$-qubit SYSTEM bit string from an `(n + 2)`-qubit basis string. -/
def regSys {n : ℕ} (z : Fin (n + 2) → Bool) : Fin n → Bool :=
  fun i ↦ z (Fin.castAdd 2 i)

/-- Extract the TARGET bit (wire `n`) from an `(n + 2)`-qubit basis string. -/
def regTarget {n : ℕ} (z : Fin (n + 2) → Bool) : Bool :=
  z ⟨n, by omega⟩

/-- Extract the FLAG bit (wire `n + 1`) from an `(n + 2)`-qubit basis string. -/
def regFlag {n : ℕ} (z : Fin (n + 2) → Bool) : Bool :=
  z (Fin.last (n + 1))

/-- Assemble an `(n + 2)`-qubit basis string from `(SYSTEM, TARGET, FLAG)`. -/
def regBasis {n : ℕ} (x : Fin n → Bool) (t f : Bool) : Fin (n + 2) → Bool :=
  Fin.snoc (α := fun _ ↦ Bool) (Fin.snoc (α := fun _ ↦ Bool) x t) f

/-- `regSys (regBasis x t f) = x`. -/
@[simp] theorem regSys_regBasis {n : ℕ} (x : Fin n → Bool) (t f : Bool) :
    regSys (regBasis x t f) = x := by
  funext i
  unfold regSys regBasis
  have h1 : Fin.castAdd 2 i = (Fin.castSucc i).castSucc := by ext; simp
  rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc]

/-- `regTarget (regBasis x t f) = t`. -/
@[simp] theorem regTarget_regBasis {n : ℕ} (x : Fin n → Bool) (t f : Bool) :
    regTarget (regBasis x t f) = t := by
  unfold regTarget regBasis
  have h1 : (⟨n, by omega⟩ : Fin (n + 2)) = (Fin.last n).castSucc := by ext; simp
  rw [h1, Fin.snoc_castSucc, Fin.snoc_last]

/-- `regFlag (regBasis x t f) = f`. -/
@[simp] theorem regFlag_regBasis {n : ℕ} (x : Fin n → Bool) (t f : Bool) :
    regFlag (regBasis x t f) = f := by
  unfold regFlag regBasis
  rw [Fin.snoc_last]

/-- Reconstruction identity: every basis string equals `regBasis` of its three registers. -/
@[simp] theorem regBasis_eta {n : ℕ} (z : Fin (n + 2) → Bool) :
    regBasis (regSys z) (regTarget z) (regFlag z) = z := by
  funext j
  unfold regBasis regSys regTarget regFlag
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · simp [Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · rw [Fin.snoc_last]
      congr 1
    · rw [Fin.snoc_castSucc]
      congr 1

/-- Equivalence separating the FLAG bit from the `(SYSTEM, TARGET)` qubits for
`Cslib.Quantum.condState` and `Cslib.Quantum.postMeasure`. -/
def regFlagEquiv (n : ℕ) : (Fin (n + 2) → Bool) ≃ Bool × ((Fin n → Bool) × Bool) where
  toFun z := (regFlag z, (regSys z, regTarget z))
  invFun p := regBasis p.2.1 p.2.2 p.1
  left_inv z := regBasis_eta z
  right_inv p := by
    rcases p with ⟨f, ⟨x, t⟩⟩
    simp

/-! ### Superposition states $|\Psi_{\mathbf{b}}\rangle_{S,T}$ and intermediate states -/

/-- Normalization factor $1 / \sqrt{2^n}$ as a complex scalar. -/
noncomputable def invSqrtPow (n : ℕ) : ℂ :=
  (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ)

private theorem invSqrtPow_eq_pow (n : ℕ) :
    invSqrtPow n = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n := by
  unfold invSqrtPow
  rw [← Complex.ofReal_pow, inv_pow]
  have hsqrt : Real.sqrt ((2 : ℝ) ^ n) = (Real.sqrt 2) ^ n := by
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]
  rw [hsqrt]

/-- The $(n + 1)$-qubit uniform entangled state
$|\Psi_{\mathbf{b}}\rangle_{S,T} = \frac{1}{\sqrt{2^n}} \sum_{i} |i\rangle_S |b_i\rangle_T$
(`main.tex:385,397`, Eqs. `initial_superposition` and `arbitrary_superposition`). -/
noncomputable def psiState {n : ℕ} (b : (Fin n → Bool) → ZMod 2) : Qubits (n + 1) :=
  WithLp.toLp 2 fun z : Fin (n + 1) → Bool ↦
    if z (Fin.last n) = decide (b (fun i ↦ z i.castSucc) ≠ 0) then invSqrtPow n else 0

/-- Sum-of-kets expansion of `psiState b` (`main.tex:397`). -/
theorem psiState_eq_sum {n : ℕ} (b : (Fin n → Bool) → ZMod 2) :
    psiState b = invSqrtPow n •
      ∑ x : Fin n → Bool, ket (Fin.snoc (α := fun _ ↦ Bool) x (decide (b x ≠ 0))) := by
  ext z
  simp only [psiState, PiLp.smul_apply, smul_eq_mul, PiLp.toLp_apply]
  have hsum_apply : (∑ x : Fin n → Bool,
      ket (Fin.snoc (α := fun _ ↦ Bool) x (decide (b x ≠ 0)))).ofLp z =
      ∑ x : Fin n → Bool, (ket (Fin.snoc (α := fun _ ↦ Bool) x (decide (b x ≠ 0)))).ofLp z := by
    induction (Finset.univ : Finset (Fin n → Bool)) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]
  rw [hsum_apply]
  simp only [ket_apply]
  let x₀ : Fin n → Bool := fun i ↦ z i.castSucc
  rw [Finset.sum_eq_single x₀]
  · have heq : (z = Fin.snoc (α := fun _ ↦ Bool) x₀ (decide (b x₀ ≠ 0))) ↔
        z (Fin.last n) = decide (b x₀ ≠ 0) := by
      constructor
      · intro hz; rw [hz, Fin.snoc_last]
      · intro hlast
        funext j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · rw [Fin.snoc_last]; exact hlast
        · rw [Fin.snoc_castSucc]
    by_cases h : z (Fin.last n) = decide (b x₀ ≠ 0)
    · rw [ite_eq_left h, ite_eq_left (heq.mpr h), mul_one]
    · rw [ite_eq_right h, ite_eq_right (mt heq.mp h), mul_zero]
  · intro x _ hx
    have hne : z ≠ Fin.snoc (α := fun _ ↦ Bool) x (decide (b x ≠ 0)) := by
      intro h
      apply hx
      funext i
      have hi := congrFun h i.castSucc
      simpa [x₀, Fin.snoc_castSucc] using hi.symm
    rw [ite_eq_right hne]
  · intro h
    exact absurd (Finset.mem_univ x₀) h

/-- Action of $\mathcal{W}_{\mathbf{b}'}$ on $|\Psi_{\mathbf{b}}\rangle_{S,T}$
(`main.tex:403`, Eq. `W_definition`):
$\mathcal{W}_{\mathbf{b}'}|\Psi_{\mathbf{b}}\rangle =
|\Psi_{\mathbf{b} \oplus \mathbf{b}'}\rangle$. -/
theorem unitaryEquiv_shiftGate_psiState {n : ℕ} (b b' : (Fin n → Bool) → ZMod 2) :
    unitaryEquiv (shiftGate b') (psiState b) = psiState (b + b') := by
  ext z
  simp only [unitaryEquiv_apply, mulVec, dotProduct, shiftGate_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (shiftPerm b' z)]
  · have hsys : (fun i : Fin n ↦ shiftPerm b' z i.castSucc) =
        fun i : Fin n ↦ z i.castSucc := by
      funext i
      exact shiftPerm_castSucc b' z i
    have hlast : shiftPerm b' z (Fin.last n) =
        xor (z (Fin.last n)) (decide (b' (fun i : Fin n ↦ z i.castSucc) ≠ 0)) :=
      shiftPerm_last b' z
    rw [ite_eq_left (shiftPerm_involutive b' z).symm]
    simp only [psiState, hsys, hlast, Pi.add_apply]
    set x : Fin n → Bool := fun i ↦ z i.castSucc
    have hiff := zmod2_xor_iff (z (Fin.last n)) (b x) (b' x)
    by_cases h : z (Fin.last n) = decide (b x + b' x ≠ 0)
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
  · intro w _ hw
    have hne : z ≠ shiftPerm b' w := by
      intro h
      apply hw
      rw [h, shiftPerm_involutive b']
    rw [ite_eq_right hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Action of $\mathcal{W}_{\mathbf{b}}$ on the uniform superposition $|\Psi_{\mathbf{0}}\rangle$
(`main.tex:392`, Eq. `W_definition_0`). -/
theorem unitaryEquiv_shiftGate_psiZero {n : ℕ} (b : (Fin n → Bool) → ZMod 2) :
    unitaryEquiv (shiftGate b) (psiState 0) = psiState b := by
  simpa using unitaryEquiv_shiftGate_psiState 0 b

/-- General $(n + 2)$-qubit intermediate state during Algorithm 2:
$\frac{1}{\sqrt{2^n}} \sum_x |x\rangle_S |b_x\rangle_T (\cos(\alpha_x/2)|0\rangle_F +
\sin(\alpha_x/2)|1\rangle_F)$. -/
noncomputable def encodedSuperposition {n : ℕ}
    (b : (Fin n → Bool) → ZMod 2) (α : (Fin n → Bool) → ℝ) : Qubits (n + 2) :=
  WithLp.toLp 2 fun z : Fin (n + 2) → Bool ↦
    if regTarget z = decide (b (regSys z) ≠ 0) then
      invSqrtPow n *
        if regFlag z then (Real.sin (α (regSys z) / 2) : ℂ)
        else (Real.cos (α (regSys z) / 2) : ℂ)
    else 0

/-- Amplitude evaluation of `encodedSuperposition b α` at `regBasis x t f`. -/
theorem encodedSuperposition_apply_regBasis {n : ℕ}
    (b : (Fin n → Bool) → ZMod 2) (α : (Fin n → Bool) → ℝ) (x : Fin n → Bool) (t f : Bool) :
    (encodedSuperposition b α).ofLp (regBasis x t f) =
      if t = decide (b x ≠ 0) then
        invSqrtPow n * if f then (Real.sin (α x / 2) : ℂ) else (Real.cos (α x / 2) : ℂ)
      else 0 := by
  simp [encodedSuperposition]

/-! ### Circuit blocks on `Qubits (n + 2)` -/

/-- Layer of $n$ Hadamard gates acting on the SYSTEM register (wires `0, …, n - 1`),
reusing `Cslib.Quantum.hadamardCodes` (`main.tex:385,566`). -/
noncomputable def hadamardLayerCircuit (n : ℕ) : Cslib.Quantum.Circuit (n + 2) :=
  Cslib.Quantum.Circuit.ofCodes (n + 2) (Cslib.Quantum.hadamardCodes 0 n)

/-- Running the Hadamard layer on `|0…0⟩` prepares the initial superposition
$|\zeta_{0,0}\rangle = |\Psi_{\mathbf{0}}\rangle_{S,T} |0\rangle_F$ (`main.tex:385,503,566`). -/
theorem run_hadamardLayerCircuit (n : ℕ) :
    Circuit.run (hadamardLayerCircuit n) (fun _ ↦ false) =
      encodedSuperposition (0 : (Fin n → Bool) → ZMod 2) (0 : (Fin n → Bool) → ℝ) := by
  unfold Circuit.run hadamardLayerCircuit
  have hle : 0 + n ≤ n + 2 := by omega
  rw [Cslib.Quantum.eval_hadamardCodes_ket hle (fun _ ↦ false) (fun _ ↦ rfl)]
  ext z
  have hsum_apply : (∑ r : Fin n → Bool,
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n • ket (glue (blockEmb 0 hle) r fun _ ↦ false)).ofLp z =
      ∑ r : Fin n → Bool,
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n) *
          (ket (glue (blockEmb 0 hle) r fun _ ↦ false)).ofLp z := by
    induction (Finset.univ : Finset (Fin n → Bool)) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ih]
  rw [hsum_apply]
  simp only [ket_apply, ← invSqrtPow_eq_pow]
  rw [Finset.sum_eq_single (regSys z)]
  · have hglue : (z = glue (blockEmb 0 hle) (regSys z) fun _ ↦ false) ↔
        (regTarget z = false ∧ regFlag z = false) := by
      constructor
      · intro hz
        constructor
        · unfold regTarget
          have hnot : ¬(0 ≤ (⟨n, by omega⟩ : Fin (n + 2)).val ∧
              (⟨n, by omega⟩ : Fin (n + 2)).val < 0 + n) := by simp
          rw [hz, glue_blockEmb_apply, dite_eq_right hnot]
        · unfold regFlag
          have hnot : ¬(0 ≤ (Fin.last (n + 1)).val ∧ (Fin.last (n + 1)).val < 0 + n) := by
            simp only [Fin.val_last]; omega
          rw [hz, glue_blockEmb_apply, dite_eq_right hnot]
      · rintro ⟨ht, hf⟩
        funext j
        rw [glue_blockEmb_apply]
        by_cases hj : 0 ≤ (j : ℕ) ∧ (j : ℕ) < 0 + n
        · rw [dite_eq_left hj]
          unfold regSys
          congr 1
        · rw [dite_eq_right hj]
          have hge : n ≤ j.val := by omega
          have hlt : j.val < n + 2 := j.isLt
          have hcases : j.val = n ∨ j.val = n + 1 := by omega
          rcases hcases with hjn | hjn1
          · exact (show j = ⟨n, by omega⟩ from Fin.ext hjn) ▸ ht
          · exact (show j = Fin.last (n + 1) from Fin.ext hjn1) ▸ hf
    simp only [encodedSuperposition, Pi.zero_apply, ne_eq, not_true_eq_false, decide_false,
      zero_div, Real.sin_zero, Real.cos_zero, Complex.ofReal_zero, Complex.ofReal_one]
    by_cases htf : regTarget z = false ∧ regFlag z = false
    · rw [ite_eq_left (hglue.mpr htf), ite_eq_left htf.1, htf.2]
      simp
    · rw [ite_eq_right (mt hglue.mp htf), mul_zero]
      cases htar : regTarget z
      · have hfl : regFlag z = true := by
          cases hf : regFlag z
          · exact absurd ⟨htar, hf⟩ htf
          · rfl
        simp [hfl]
      · simp
  · intro r _ hr
    have hne : z ≠ glue (blockEmb 0 hle) r fun _ ↦ false := by
      intro h
      apply hr
      funext i
      have hi := congrFun h (Fin.castAdd 2 i)
      have hlt : 0 ≤ (Fin.castAdd 2 i).val ∧ (Fin.castAdd 2 i).val < 0 + n := by
        simp only [Fin.val_castAdd]; omega
      rw [glue_blockEmb_apply, dite_eq_left hlt] at hi
      have hidx : (⟨(Fin.castAdd 2 i).val - 0, by omega⟩ : Fin n) = i := by
        ext; simp
      rw [hidx] at hi
      exact hi.symm
    rw [ite_eq_right hne, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `shiftGate b` placed on the SYSTEM+TARGET wires of `Qubits (n + 2)`. -/
noncomputable def shiftPlacedGate {n : ℕ} (b : (Fin n → Bool) → ZMod 2) :
    Cslib.Quantum.PlacedGate (n + 2) :=
  { arity := n + 1
    gate := shiftGate b
    wires := sysTargetEmb n }

/-- `mcxGate c` placed on the SYSTEM+TARGET wires of `Qubits (n + 2)`. -/
noncomputable def mcxPlacedGate {n : ℕ} (c : ControlString n) :
    Cslib.Quantum.PlacedGate (n + 2) :=
  { arity := n + 1
    gate := mcxGate c
    wires := sysTargetEmb n }

/-- A block of MCX gates realizing a shift circuit on `Qubits (n + 2)`. -/
noncomputable def shiftCircuitFromStrings {n : ℕ} (cs : List (ControlString n)) :
    Cslib.Quantum.Circuit (n + 2) :=
  cs.map mcxPlacedGate

/-- Controlled $R_y(\phi)$ gate from TARGET (wire `n`) to FLAG (wire `n + 1`),
reusing `Cslib.Quantum.Gate.controlled` (`main.tex:411`). -/
noncomputable def controlledRotYPlacedGate (n : ℕ) (φ : ℝ) :
    Cslib.Quantum.PlacedGate (n + 2) :=
  { arity := 2
    gate := Cslib.Quantum.Gate.controlled (rotYGate φ)
    wires := targetFlagEmb n }

/-- Action of `shiftPlacedGate b'` on `encodedSuperposition b α`: shifts TARGET from `b` to
`b + b'` while leaving the FLAG rotation angles unchanged (`main.tex:515,580`). -/
theorem eval_shiftPlacedGate_encodedSuperposition {n : ℕ}
    (b b' : (Fin n → Bool) → ZMod 2) (α : (Fin n → Bool) → ℝ) :
    (shiftPlacedGate b').eval (encodedSuperposition b α) = encodedSuperposition (b + b') α := by
  let f : (Fin (n + 2) → Bool) → Fin (n + 2) → Bool :=
    fun z ↦ Fin.snoc (α := fun _ ↦ Bool) (shiftPerm b' (fun j : Fin (n + 1) ↦ z j.castSucc))
      (regFlag z)
  have hf_inv : Function.Involutive f := by
    intro z
    funext j
    unfold f
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simp [regFlag, Fin.snoc_last]
    · rw [Fin.snoc_castSucc]
      have hpre : (fun l : Fin (n + 1) ↦
          Fin.snoc (α := fun _ ↦ Bool)
            (shiftPerm b' fun j : Fin (n + 1) ↦ z j.castSucc) (regFlag z) l.castSucc) =
          shiftPerm b' (fun j : Fin (n + 1) ↦ z j.castSucc) := by
        funext l; simp [Fin.snoc_castSucc]
      rw [hpre, shiftPerm_involutive b']
  have hket : ∀ z : Fin (n + 2) → Bool, (shiftPlacedGate b').eval (ket z) = ket (f z) := by
    intro z
    ext y
    rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, ket_apply]
    simp only [shiftPlacedGate, shiftGate_apply]
    change (if ∀ j : Fin (n + 2), (¬∃ i : Fin (n + 1), i.castSucc = j) → y j = z j then
      if y ∘ Fin.castSucc = shiftPerm b' (z ∘ Fin.castSucc) then 1 else 0 else 0) =
      if y = f z then 1 else 0
    have hiff : (y = f z) ↔
        ((∀ j : Fin (n + 2), (¬∃ i : Fin (n + 1), i.castSucc = j) → y j = z j) ∧
          (y ∘ Fin.castSucc = shiftPerm b' (z ∘ Fin.castSucc))) := by
      constructor
      · intro hy
        subst hy
        refine ⟨fun j hj ↦ ?_, ?_⟩
        · have hjlast : j = Fin.last (n + 1) := by
            induction j using Fin.lastCases with
            | last => rfl
            | cast k => exact absurd ⟨k, rfl⟩ hj
          subst hjlast
          simp [f, regFlag, Fin.snoc_last]
        · funext k
          simp only [Function.comp_apply, f, Fin.snoc_castSucc]
          rfl
      · rintro ⟨hflag, hst⟩
        funext j
        refine Fin.lastCases ?_ (fun k ↦ ?_) j
        · have hno : ¬∃ i : Fin (n + 1), i.castSucc = Fin.last (n + 1) := by
            rintro ⟨i, hi⟩; exact Fin.castSucc_ne_last i hi
          simp [f, regFlag, Fin.snoc_last, hflag _ hno]
        · simp only [f, Fin.snoc_castSucc]
          exact congrFun hst k
    by_cases h : y = f z
    · obtain ⟨h1, h2⟩ := hiff.mp h
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h]
    · rw [ite_eq_right h]
      by_cases h1 : ∀ j : Fin (n + 2), (¬∃ i : Fin (n + 1), i.castSucc = j) → y j = z j
      · have h2 : y ∘ Fin.castSucc ≠ shiftPerm b' (z ∘ Fin.castSucc) := fun h2 ↦
          h (hiff.mpr ⟨h1, h2⟩)
        rw [ite_eq_left h1, ite_eq_right h2]
      · rw [ite_eq_right h1]
  ext z
  rw [PlacedGate.eval_apply_of_involutive (shiftPlacedGate b') hf_inv hket]
  have hsys : regSys (f z) = regSys z := by
    funext i
    unfold regSys f
    have h1 : Fin.castAdd 2 i = (Fin.castSucc i).castSucc := by ext; simp
    rw [h1, Fin.snoc_castSucc, shiftPerm_castSucc]
  have hflag : regFlag (f z) = regFlag z := by
    unfold regFlag f
    rw [Fin.snoc_last]
    rfl
  have htar : regTarget (f z) = xor (regTarget z) (decide (b' (regSys z) ≠ 0)) := by
    unfold regTarget f
    have h1 : (⟨n, by omega⟩ : Fin (n + 2)) = (Fin.last n).castSucc := by ext; simp
    rw [h1, Fin.snoc_castSucc, shiftPerm_last]
    congr 1
  simp only [encodedSuperposition, hsys, hflag, htar, Pi.add_apply]
  have hiff := zmod2_xor_iff (regTarget z) (b (regSys z)) (b' (regSys z))
  by_cases h : regTarget z = decide (b (regSys z) + b' (regSys z) ≠ 0)
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

/-- Evaluating a list of MCX gates `shiftCircuitFromStrings cs` equals applying
`shiftPlacedGate b'` whenever `(cs.map ControlString.kroneckerVec).sum = b'`. -/
theorem eval_shiftCircuitFromStrings {n : ℕ} (cs : List (ControlString n))
    {b' : (Fin n → Bool) → ZMod 2} (hdec : (cs.map ControlString.kroneckerVec).sum = b')
    (ψ : Qubits (n + 2)) :
    Circuit.eval (shiftCircuitFromStrings cs) ψ = (shiftPlacedGate b').eval ψ := by
  have hmat : Circuit.matrix (shiftCircuitFromStrings cs) = (shiftPlacedGate b').matrix := by
    have hlist : ∀ l : List (ControlString n),
        Circuit.matrix (shiftCircuitFromStrings l) =
          place (sysTargetEmb n) (l.map mcxGate).prod := by
      intro l
      induction l with
      | nil => simp [shiftCircuitFromStrings]
      | cons c t ih =>
        rw [shiftCircuitFromStrings, List.map_cons, Circuit.matrix_cons]
        change Circuit.matrix (shiftCircuitFromStrings t) * (mcxPlacedGate c).matrix = _
        rw [ih, List.map_cons, List.prod_cons]
        change place (sysTargetEmb n) (t.map mcxGate).prod * place (sysTargetEmb n) (mcxGate c) = _
        rw [← map_mul]
        congr 1
        rw [listProd_mcxGate_eq_shiftGate, ← shiftGate_kroneckerVec, shiftGate_comm]
    rw [hlist cs, listProd_mcxGate_eq_shiftGate, hdec]
    rfl
  simp [Circuit.eval, PlacedGate.eval, hmat]

/-- Action of `controlledRotYPlacedGate n φ` on `encodedSuperposition b α`: adds `φ` to the
FLAG rotation angle on all branches where `b x ≠ 0` (`main.tex:413,523`). -/
theorem eval_controlledRotY_encodedSuperposition {n : ℕ}
    (b : (Fin n → Bool) → ZMod 2) (α : (Fin n → Bool) → ℝ) (φ : ℝ) :
    (controlledRotYPlacedGate n φ).eval (encodedSuperposition b α) =
      encodedSuperposition b (fun x ↦ α x + if b x ≠ 0 then φ else 0) := by
  ext z
  simp only [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct, PlacedGate.matrix_apply,
    controlledRotYPlacedGate, Gate.controlled_apply, rotYGate_apply]
  -- Only the two basis strings agreeing with `z` on SYSTEM and TARGET contribute to the sum.
  let z0 : Fin (n + 2) → Bool := regBasis (regSys z) (regTarget z) false
  let z1 : Fin (n + 2) → Bool := regBasis (regSys z) (regTarget z) true
  have hoff (w : Fin (n + 2) → Bool) :
      (∀ j : Fin (n + 2), (¬∃ i : Fin 2, targetFlagEmb n i = j) → z j = w j) ↔
        regSys z = regSys w := by
    constructor
    · intro h
      funext i
      apply h (Fin.castAdd 2 i)
      rintro ⟨k, hk⟩
      fin_cases k
      · change targetFlagEmb n 0 = Fin.castAdd 2 i at hk
        rw [targetFlagEmb_zero] at hk
        have hv := congrArg Fin.val hk
        simp only [Fin.val_castAdd] at hv
        omega
      · change targetFlagEmb n 1 = Fin.castAdd 2 i at hk
        rw [targetFlagEmb_one] at hk
        have hv := congrArg Fin.val hk
        simp only [Fin.val_castAdd] at hv
        omega
    · intro h j hj
      have hjn : j.val < n := by
        by_contra hge
        have hlt : j.val < n + 2 := j.isLt
        have hc : j.val = n ∨ j.val = n + 1 := by omega
        rcases hc with h1 | h2
        · exact hj ⟨0, Fin.ext (by rw [targetFlagEmb_zero]; exact h1.symm)⟩
        · exact hj ⟨1, Fin.ext (by rw [targetFlagEmb_one]; exact h2.symm)⟩
      have hjcast : j = Fin.castAdd 2 ⟨j.val, hjn⟩ := Fin.ext (by simp)
      rw [hjcast]
      exact congrFun h ⟨j.val, hjn⟩
  have htf0 (w : Fin (n + 2) → Bool) : (w ∘ targetFlagEmb n) 0 = regTarget w := by
    rw [Function.comp_apply, targetFlagEmb_zero]
    rfl
  have htf1 (w : Fin (n + 2) → Bool) : (w ∘ targetFlagEmb n) 1 = regFlag w := by
    rw [Function.comp_apply, targetFlagEmb_one]
    rfl
  have hsupp : ∀ w : Fin (n + 2) → Bool, w ∉ ({z0, z1} : Finset (Fin (n + 2) → Bool)) →
      (if ∀ j, (¬∃ i, targetFlagEmb n i = j) → z j = w j then
        if (z ∘ targetFlagEmb n) 0 = (w ∘ targetFlagEmb n) 0 then
          if (w ∘ targetFlagEmb n) 0 = true then
            rotYMatrix φ ((z ∘ targetFlagEmb n) 1) ((w ∘ targetFlagEmb n) 1)
          else if (z ∘ targetFlagEmb n) 1 = (w ∘ targetFlagEmb n) 1 then 1 else 0
        else 0
      else 0) * (encodedSuperposition b α).ofLp w = 0 := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    by_cases h1 : regSys z = regSys w
    · by_cases h2 : regTarget z = regTarget w
      · exfalso
        cases hf : regFlag w
        · apply hw.1
          rw [← regBasis_eta w, ← h1, ← h2, hf]
        · apply hw.2
          rw [← regBasis_eta w, ← h1, ← h2, hf]
      · rw [ite_eq_left ((hoff w).mpr h1), htf0, htf0, ite_eq_right h2, zero_mul]
    · rw [ite_eq_right (mt (hoff w).mp h1), zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ ({z0, z1} : Finset (Fin (n + 2) → Bool)))
    (fun w _ hw ↦ hsupp w hw)]
  have hne01 : z0 ≠ z1 := by
    intro h
    have hf := congrArg regFlag h
    simp [z0, z1] at hf
  rw [Finset.sum_pair hne01]
  have hsys0 : regSys z = regSys z0 := by simp [z0]
  have hsys1 : regSys z = regSys z1 := by simp [z1]
  have htar0 : regTarget z = regTarget z0 := by simp [z0]
  have htar1 : regTarget z = regTarget z1 := by simp [z1]
  rw [ite_eq_left ((hoff z0).mpr hsys0), ite_eq_left ((hoff z1).mpr hsys1)]
  simp only [htf0, htf1, ite_eq_left htar0, ite_eq_left htar1]
  simp only [z0, z1, regSys_regBasis, regTarget_regBasis, regFlag_regBasis, encodedSuperposition,
    Bool.false_eq_true, ↓reduceIte]
  by_cases hmatch : regTarget z = decide (b (regSys z) ≠ 0)
  · rw [ite_eq_left hmatch, ite_eq_left hmatch, ite_eq_left hmatch]
    by_cases hbx : b (regSys z) ≠ 0
    · have ht_true : regTarget z = true := by rw [hmatch, decide_eq_true hbx]
      rw [ite_eq_left ht_true, ite_eq_left ht_true, ite_eq_left hbx]
      have hcos : Real.cos ((α (regSys z) + φ) / 2) =
          Real.cos (φ / 2) * Real.cos (α (regSys z) / 2) -
            Real.sin (φ / 2) * Real.sin (α (regSys z) / 2) := by
        rw [add_div, add_comm, Real.cos_add]
      have hsin : Real.sin ((α (regSys z) + φ) / 2) =
          Real.sin (φ / 2) * Real.cos (α (regSys z) / 2) +
            Real.cos (φ / 2) * Real.sin (α (regSys z) / 2) := by
        rw [add_div, add_comm, Real.sin_add]
      cases regFlag z <;>
        simp only [rotYMatrix_false_false, rotYMatrix_false_true, rotYMatrix_true_false,
          rotYMatrix_true_true, Bool.false_eq_true, ↓reduceIte, hcos, hsin] <;>
        push_cast <;> ring
    · have ht_false : regTarget z ≠ true := by
        rw [hmatch, decide_eq_false hbx]; exact Bool.false_ne_true
      rw [ite_eq_right ht_false, ite_eq_right ht_false, ite_eq_right hbx, add_zero]
      cases regFlag z <;> simp
  · rw [ite_eq_right hmatch, ite_eq_right hmatch, ite_eq_right hmatch]
    simp

/-- Eq. `controlled_RY_on_arbitrary_superposition` (`main.tex:413`): controlled $R_y(\phi_j)$
applied to $|\Psi_{\mathbf{b}}\rangle_{S,T}|0\rangle_F$ rotates the FLAG qubit by $b_i \phi_j$
(half-angle $\frac{1}{2} b_i \phi_j$ in $\cos$ and $\sin$). -/
theorem eval_controlledRotY_on_psiZeroFlag {n : ℕ}
    (b : (Fin n → Bool) → ZMod 2) (φ : ℝ) :
    (controlledRotYPlacedGate n φ).eval (encodedSuperposition b 0) =
      encodedSuperposition b (fun x ↦ if b x ≠ 0 then φ else 0) := by
  simpa using eval_controlledRotY_encodedSuperposition b 0 φ

/-- Counterexample to the omitted factor of `1/2` in the intermediate expansion of
`main.tex:412`: for `n = 1`, `b = 1`, and `φ = phiAngle 0 = 2 * π`, the actual $|0\rangle_F$
amplitude after $CR_y(2\pi, T \to F)$ carries $\cos(2\pi / 2) = -1$, whereas omitting the factor
`1/2` gives $\cos(2\pi) = +1 \neq -1$. -/
theorem source_note_eq_412_counterexample :
    let b : (Fin 1 → Bool) → ZMod 2 := fun _ ↦ 1
    let φ : ℝ := phiAngle 0
    ((controlledRotYPlacedGate 1 φ).eval (encodedSuperposition b 0)).ofLp
        (regBasis (fun _ ↦ false) true false) =
      invSqrtPow 1 * (Real.cos (φ / 2) : ℂ) ∧
    invSqrtPow 1 * (Real.cos (φ / 2) : ℂ) ≠ invSqrtPow 1 * (Real.cos φ : ℂ) := by
  intro b φ
  rw [eval_controlledRotY_on_psiZeroFlag, encodedSuperposition_apply_regBasis]
  have h1 : b (fun _ ↦ false) ≠ 0 := one_ne_zero
  have hmatch : (true : Bool) = decide (b (fun _ ↦ false) ≠ 0) := by
    rw [decide_eq_true h1]
  rw [ite_eq_left hmatch, ite_eq_left h1]
  simp only [Bool.false_eq_true, ↓reduceIte, true_and]
  intro heq
  have hinv_ne : invSqrtPow 1 ≠ 0 := by
    unfold invSqrtPow
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))))
  have hcos : (Real.cos (φ / 2) : ℂ) = (Real.cos φ : ℂ) := mul_left_cancel₀ hinv_ne heq
  have hreal : Real.cos (φ / 2) = Real.cos φ := Complex.ofReal_injective hcos
  have hphi : φ = 2 * Real.pi := phiAngle_zero
  rw [hphi] at hreal
  have hlhs : Real.cos (2 * Real.pi / 2) = -1 := by
    rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.cos_pi]
  have hrhs : Real.cos (2 * Real.pi) = 1 := Real.cos_two_pi
  linarith

/-! ### Path matrix $\mathbf{P}$, TSP permutations, and Algorithm 2 (`al:Mcx_ampl_enc`) -/

/-- The path matrix $\mathbf{P} = (\mathbf{0}, \mathbf{B}_{:,0}, \dots, \mathbf{B}_{:,L-1},
\mathbf{0}) \in \mathbb{F}_2^{2^n \times (L + 2)}$ (`main.tex:463`, Eq. `path_matrix`). -/
def pathMatrix {n L : ℕ} (B : (Fin n → Bool) → Fin L → Bool)
    (x : Fin n → Bool) (u : Fin (L + 2)) : ZMod 2 :=
  if h1 : 1 ≤ u.val ∧ u.val ≤ L then
    if B x ⟨u.val - 1, by omega⟩ then 1 else 0
  else 0

/-- Column `u` of the path matrix $\mathbf{P}$. -/
def pathCol {n L : ℕ} (B : (Fin n → Bool) → Fin L → Bool) (u : Fin (L + 2)) :
    (Fin n → Bool) → ZMod 2 :=
  fun x ↦ pathMatrix B x u

/-- Column `0` of $\mathbf{P}$ is the all-zero vector (`main.tex:463`). -/
@[simp] theorem pathCol_zero {n L : ℕ} (B : (Fin n → Bool) → Fin L → Bool) :
    pathCol B 0 = 0 := by
  funext x
  simp [pathCol, pathMatrix]

/-- Column `L + 1` of $\mathbf{P}$ is the all-zero vector (`main.tex:463`). -/
@[simp] theorem pathCol_last {n L : ℕ} (B : (Fin n → Bool) → Fin L → Bool) :
    pathCol B (Fin.last (L + 1)) = 0 := by
  funext x
  simp [pathCol, pathMatrix]

/-- XOR difference $\mathbf{\Delta}_{u, v} = \mathbf{P}_{:, u} \oplus \mathbf{P}_{:, v}$
(`main.tex:471`). -/
def pathDelta {n L : ℕ} (B : (Fin n → Bool) → Fin L → Bool) (u v : Fin (L + 2)) :
    (Fin n → Bool) → ZMod 2 :=
  pathCol B u + pathCol B v

/-- Padded angle vector $\mathbf{\Phi} = (0, \phi_0, \dots, \phi_{L-1})$ (`main.tex:467`). -/
noncomputable def paddedAngle (L : ℕ) (u : Fin (L + 1)) : ℝ :=
  if u.val = 0 then 0 else phiAngle (u.val - 1)

/-- Boundary shift identities (`main.tex:477-478`, repairing the 0-indexed `L` vs `L - 1` typo):
$\mathcal{W}_{\Delta_{0,1}} = \mathcal{W}_{B_{:,0}}$ and
$\mathcal{W}_{\Delta_{L,L+1}} = \mathcal{W}_{B_{:,L-1}}$. -/
theorem shiftGate_pathDelta_boundary {n L : ℕ} (hL : 1 ≤ L)
    (B : (Fin n → Bool) → Fin L → Bool) :
    shiftGate (pathDelta B 0 ⟨1, by omega⟩) =
        shiftGate (fun x ↦ if B x ⟨0, by omega⟩ then 1 else 0) ∧
      shiftGate (pathDelta B ⟨L, by omega⟩ (Fin.last (L + 1))) =
        shiftGate (fun x ↦ if B x ⟨L - 1, by omega⟩ then 1 else 0) := by
  constructor
  · congr 1
    funext x
    simp [pathDelta, pathCol, pathMatrix, hL]
  · congr 1
    funext x
    simp [pathDelta, pathCol, pathMatrix, hL]

/-- Valid TSP column permutation $\sigma$ of `Fin (L + 2)` fixing the initial and final all-zero
columns `0` and `L + 1` (`main.tex:526,571`). -/
def IsPathPerm (L : ℕ) (σ : Equiv.Perm (Fin (L + 2))) : Prop :=
  σ 0 = 0 ∧ σ (Fin.last (L + 1)) = Fin.last (L + 1)

/-- The identity permutation satisfies `IsPathPerm L`. -/
theorem isPathPerm_one (L : ℕ) : IsPathPerm L 1 := ⟨rfl, rfl⟩

/-- Under a valid path permutation `σ`, any interior index `1 ≤ u ≤ L` maps to an interior index
`1 ≤ (σ u).val ≤ L`. -/
theorem IsPathPerm.interior_bounds {L : ℕ} {σ : Equiv.Perm (Fin (L + 2))} (hσ : IsPathPerm L σ)
    (l : Fin L) :
    1 ≤ (σ ⟨l.val + 1, by omega⟩).val ∧ (σ ⟨l.val + 1, by omega⟩).val ≤ L := by
  have hne0 : σ ⟨l.val + 1, by omega⟩ ≠ 0 := by
    rw [← hσ.1]
    intro h
    have h0 := σ.injective h
    have hv := congrArg Fin.val h0
    simp at hv
  have hnelast : σ ⟨l.val + 1, by omega⟩ ≠ Fin.last (L + 1) := by
    rw [← hσ.2]
    intro h
    have hl := σ.injective h
    have hv := congrArg Fin.val hl
    simp only [Fin.val_last] at hv
    omega
  have hlt := (σ ⟨l.val + 1, by omega⟩).isLt
  have hv0 : (σ ⟨l.val + 1, by omega⟩).val ≠ 0 := fun h ↦ hne0 (Fin.ext h)
  have hvl : (σ ⟨l.val + 1, by omega⟩).val ≠ L + 1 := fun h ↦ hnelast (Fin.ext h)
  omega

/-- Induced permutation of the `L` column indices `Fin L` from a path permutation `σ`. -/
def IsPathPerm.colEquiv {L : ℕ} {σ : Equiv.Perm (Fin (L + 2))} (hσ : IsPathPerm L σ) :
    Equiv.Perm (Fin L) where
  toFun l := ⟨(σ ⟨l.val + 1, by omega⟩).val - 1, by
    have hb := hσ.interior_bounds l; omega⟩
  invFun k := ⟨(σ.symm ⟨k.val + 1, by omega⟩).val - 1, by
    have hsymm : IsPathPerm L σ.symm :=
      ⟨(σ.symm_apply_eq).mpr hσ.1.symm, (σ.symm_apply_eq).mpr hσ.2.symm⟩
    have hb := hsymm.interior_bounds k; omega⟩
  left_inv l := by
    have hb := hσ.interior_bounds l
    ext
    have hmk : (⟨(σ ⟨l.val + 1, by omega⟩).val - 1 + 1, by omega⟩ : Fin (L + 2)) =
        σ ⟨l.val + 1, by omega⟩ := Fin.ext (by simp; omega)
    simp only [hmk, Equiv.symm_apply_apply]
    omega
  right_inv k := by
    have hsymm : IsPathPerm L σ.symm :=
      ⟨(σ.symm_apply_eq).mpr hσ.1.symm, (σ.symm_apply_eq).mpr hσ.2.symm⟩
    have hb := hsymm.interior_bounds k
    ext
    have hmk : (⟨(σ.symm ⟨k.val + 1, by omega⟩).val - 1 + 1, by omega⟩ : Fin (L + 2)) =
        σ.symm ⟨k.val + 1, by omega⟩ := Fin.ext (by simp; omega)
    simp only [hmk, Equiv.apply_symm_apply]
    omega

/-- Intermediate state $|\zeta^{\sigma}_{j, m}\rangle$ after `j` shift layers and `m` controlled
$R_y$ rotations along permutation `σ` (`main.tex:492`, Eq. `TARGET_superposition_jm`). -/
noncomputable def zetaState {n L : ℕ} (B : (Fin n → Bool) → Fin L → Bool)
    (σ : Equiv.Perm (Fin (L + 2))) (j : Fin (L + 2)) (m : ℕ) : Qubits (n + 2) :=
  encodedSuperposition (pathCol B (σ j)) fun x ↦
    ∑ l : Fin L with l.val < m,
      if pathMatrix B x (σ ⟨l.val + 1, by omega⟩) ≠ 0 then
        phiAngle ((σ ⟨l.val + 1, by omega⟩).val - 1)
      else 0

/-- Initial state identity: $|\zeta^{\sigma}_{0, 0}\rangle = |\Psi_{\mathbf{0}}\rangle_{S,T}
|0\rangle_F$ (`main.tex:503`). -/
theorem zetaState_zero_zero {n L : ℕ} (B : (Fin n → Bool) → Fin L → Bool)
    {σ : Equiv.Perm (Fin (L + 2))} (hσ : IsPathPerm L σ) :
    zetaState B σ 0 0 =
      encodedSuperposition (0 : (Fin n → Bool) → ZMod 2) (0 : (Fin n → Bool) → ℝ) := by
  unfold zetaState
  rw [hσ.1, pathCol_zero]
  congr 1
  funext x
  simp

/-- Target encoded state $|\zeta\rangle$ (`main.tex:422`, Eq. `eq:final_superposition`). -/
noncomputable def targetState {n L : ℕ} (B : (Fin n → Bool) → Fin L → Bool) : Qubits (n + 2) :=
  encodedSuperposition (0 : (Fin n → Bool) → ZMod 2) (fun x ↦ rowAngleSum (B x))

/-- Final-step permutation invariance: for ANY valid path permutation `σ`,
$|\zeta^{\sigma}_{L+1, L}\rangle = |\zeta\rangle$ (`main.tex:509,526`). -/
theorem zetaState_last_eq_targetState {n L : ℕ} (B : (Fin n → Bool) → Fin L → Bool)
    {σ : Equiv.Perm (Fin (L + 2))} (hσ : IsPathPerm L σ) :
    zetaState B σ (Fin.last (L + 1)) L = targetState B := by
  unfold zetaState targetState
  rw [hσ.2, pathCol_last]
  congr 1
  funext x
  have hfilt : (Finset.univ.filter fun l : Fin L ↦ l.val < L) = Finset.univ := by
    ext l; simp
  rw [hfilt, rowAngleSum_eq]
  refine Fintype.sum_equiv hσ.colEquiv _ _ fun l ↦ ?_
  have hb := hσ.interior_bounds l
  simp only [IsPathPerm.colEquiv, Equiv.coe_fn_mk, pathMatrix, hb, and_self, ↓reduceDIte]
  have hbool : ∀ b : Bool,
      (if (if b = true then (1 : ZMod 2) else 0) ≠ 0 then
        phiAngle ((σ ⟨l.val + 1, by omega⟩).val - 1)
      else 0) =
      if b = true then phiAngle ((σ ⟨l.val + 1, by omega⟩).val - 1) else 0 := by
    intro b; cases b <;> simp
  exact hbool _

/-- Step 1 of iteration `l` (`main.tex:515,580`): applying $\mathcal{W}_{\Delta_{\sigma(l),
\sigma(l+1)}}$ advances the first index of `zetaState` from `l` to `l + 1`. -/
theorem eval_shift_zetaState {n L : ℕ} (B : (Fin n → Bool) → Fin L → Bool)
    (σ : Equiv.Perm (Fin (L + 2))) (l : ℕ) (hl : l < L + 1) (m : ℕ) :
    (shiftPlacedGate (pathDelta B (σ ⟨l, by omega⟩) (σ ⟨l + 1, by omega⟩))).eval
        (zetaState B σ ⟨l, by omega⟩ m) =
      zetaState B σ ⟨l + 1, by omega⟩ m := by
  unfold zetaState
  rw [eval_shiftPlacedGate_encodedSuperposition]
  congr 1
  unfold pathDelta
  funext x
  simp only [Pi.add_apply, ← add_assoc, zmod2_add_self', zero_add]

/-- Step 2 of iteration `l` (`main.tex:523,584`): applying
$CR_y(\Phi_{\sigma(l+1)}, T \to F)$ advances the second index of `zetaState` from `l` to `l + 1`. -/
theorem eval_controlledRotY_zetaState {n L : ℕ} (B : (Fin n → Bool) → Fin L → Bool)
    (σ : Equiv.Perm (Fin (L + 2))) (l : Fin L) :
    (controlledRotYPlacedGate n (phiAngle ((σ ⟨l.val + 1, by omega⟩).val - 1))).eval
        (zetaState B σ ⟨l.val + 1, by omega⟩ l.val) =
      zetaState B σ ⟨l.val + 1, by omega⟩ (l.val + 1) := by
  unfold zetaState
  rw [eval_controlledRotY_encodedSuperposition]
  congr 1
  funext x
  have hsplit : (Finset.univ.filter fun k : Fin L ↦ k.val < l.val + 1) =
      insert l (Finset.univ.filter fun k : Fin L ↦ k.val < l.val) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : l ∉ Finset.univ.filter fun k : Fin L ↦ k.val < l.val := by simp
  rw [hsplit, Finset.sum_insert hnotmem, add_comm]
  rfl

/-- Algorithm 2 (`al:Mcx_ampl_enc`, `main.tex:543-607`): the full $(n + 2)$-qubit MCX Amplitude
Encoder circuit parameterized by binary matrix `B`, column permutation `σ`, and MCX decomposition
routine `decomp`. -/
noncomputable def mcxAmplitudeEncoderCircuit {n L : ℕ}
    (B : (Fin n → Bool) → Fin L → Bool)
    (σ : Equiv.Perm (Fin (L + 2)))
    (decomp : ((Fin n → Bool) → ZMod 2) → List (ControlString n)) :
    Cslib.Quantum.Circuit (n + 2) :=
  hadamardLayerCircuit n ++
    ((List.finRange L).flatMap fun l ↦
      shiftCircuitFromStrings
          (decomp (pathDelta B (σ ⟨l.val, by omega⟩) (σ ⟨l.val + 1, by omega⟩))) ++
        [controlledRotYPlacedGate n (phiAngle ((σ ⟨l.val + 1, by omega⟩).val - 1))]) ++
    shiftCircuitFromStrings
      (decomp (pathDelta B (σ ⟨L, by omega⟩) (σ (Fin.last (L + 1)))))

/-- Helper: running the first `k` encoding iterations advances `zetaState B σ 0 0` to
`zetaState B σ ⟨k, _⟩ k`. -/
private theorem eval_encoderLoop_take {n L : ℕ}
    (B : (Fin n → Bool) → Fin L → Bool)
    (σ : Equiv.Perm (Fin (L + 2)))
    (decomp : ((Fin n → Bool) → ZMod 2) → List (ControlString n))
    (hdecomp : ∀ b, ((decomp b).map ControlString.kroneckerVec).sum = b)
    (k : ℕ) (hk : k ≤ L) :
    Circuit.eval (((List.finRange L).take k).flatMap fun l ↦
      shiftCircuitFromStrings
          (decomp (pathDelta B (σ ⟨l.val, by omega⟩) (σ ⟨l.val + 1, by omega⟩))) ++
        [controlledRotYPlacedGate n (phiAngle ((σ ⟨l.val + 1, by omega⟩).val - 1))])
      (zetaState B σ 0 0) =
      zetaState B σ ⟨k, by omega⟩ k := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have htake : (List.finRange L).take (k + 1) =
        (List.finRange L).take k ++ [⟨k, by omega⟩] := by
      have hlen : k < (List.finRange L).length := by simp; omega
      rw [List.take_succ_eq_append_getElem hlen]
      simp [List.getElem_finRange]
    rw [htake, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Circuit.eval_append, ih (by omega), Circuit.eval_append,
      eval_shiftCircuitFromStrings _ (hdecomp _),
      eval_shift_zetaState B σ k (by omega) k,
      Circuit.eval_cons, Circuit.eval_nil]
    exact eval_controlledRotY_zetaState B σ ⟨k, by omega⟩

/-- Main correctness and TSP permutation-invariance theorem for Algorithm 2 (`al:Mcx_ampl_enc`,
`main.tex:526-607`): for any binary matrix `B`, any valid path permutation `σ` fixing columns `0`
and `L + 1`, and any sound MCX decomposition routine `decomp`, running
`mcxAmplitudeEncoderCircuit B σ decomp` on `|0…0⟩` produces the exact target state
`targetState B` (`|ζ⟩`), independent of both `σ` and `decomp`. -/
theorem run_mcxAmplitudeEncoderCircuit {n L : ℕ}
    (B : (Fin n → Bool) → Fin L → Bool)
    {σ : Equiv.Perm (Fin (L + 2))} (hσ : IsPathPerm L σ)
    (decomp : ((Fin n → Bool) → ZMod 2) → List (ControlString n))
    (hdecomp : ∀ b, ((decomp b).map ControlString.kroneckerVec).sum = b) :
    Circuit.run (mcxAmplitudeEncoderCircuit B σ decomp) (fun _ ↦ false) = targetState B := by
  unfold Circuit.run mcxAmplitudeEncoderCircuit
  rw [Circuit.eval_append, Circuit.eval_append]
  have hH : Circuit.eval (hadamardLayerCircuit n) (ket fun _ ↦ false) = zetaState B σ 0 0 := by
    rw [← Circuit.run, run_hadamardLayerCircuit, zetaState_zero_zero B hσ]
  rw [hH]
  have htakeL : (List.finRange L).take L = List.finRange L := by
    rw [List.take_of_length_le (by simp)]
  rw [← htakeL, eval_encoderLoop_take B σ decomp hdecomp L le_rfl,
    eval_shiftCircuitFromStrings _ (hdecomp _)]
  have hlast : (⟨L + 1, by omega⟩ : Fin (L + 2)) = Fin.last (L + 1) := rfl
  have hstep := eval_shift_zetaState B σ L (by omega) L
  rw [hlast] at hstep
  rw [hstep, zetaState_last_eq_targetState B hσ]

/-! ### TSP cost function and existence of optimal column ordering (`main.tex:527-535`) -/

/-- Total MCX cost $D(\sigma) = \sum_{j=0}^{L} \mathrm{cost}(\mathbf{\Delta}_{\sigma(j),
\sigma(j+1)})$ along a column ordering $\sigma$ (`main.tex:530`, Eq. `hypercube_distance`). -/
def tspCost {n L : ℕ} (B : (Fin n → Bool) → Fin L → Bool)
    (cost : ((Fin n → Bool) → ZMod 2) → ℕ)
    (σ : Equiv.Perm (Fin (L + 2))) : ℕ :=
  ∑ j : Fin (L + 1), cost (pathDelta B (σ ⟨j.val, by omega⟩) (σ ⟨j.val + 1, by omega⟩))

/-- Exact total gate count of `mcxAmplitudeEncoderCircuit B σ decomp`:
`n` Hadamard gates, `L` controlled-$R_y$ gates, and `tspCost B (fun b ↦ (decomp b).length) σ`
MCX gates. -/
theorem length_mcxAmplitudeEncoderCircuit {n L : ℕ}
    (B : (Fin n → Bool) → Fin L → Bool)
    (σ : Equiv.Perm (Fin (L + 2)))
    (decomp : ((Fin n → Bool) → ZMod 2) → List (ControlString n)) :
    (mcxAmplitudeEncoderCircuit B σ decomp).length =
      n + L + tspCost B (fun b ↦ (decomp b).length) σ := by
  unfold mcxAmplitudeEncoderCircuit tspCost
  have hH : (hadamardLayerCircuit n).length = n := by
    unfold hadamardLayerCircuit
    have hwf := Cslib.Quantum.wellFormed_hadamardCodes (W := n + 2) (o := 0) (p := n) (by omega)
    have hlen : ∀ gs : List GateCode, (∀ g ∈ gs, g.WellFormed (n + 2)) →
        (Circuit.ofCodes (n + 2) gs).length = gs.length := by
      intro gs hgs
      induction gs with
      | nil => simp [Circuit.ofCodes]
      | cons g t ih =>
        have hg := hgs g List.mem_cons_self
        have hsome : (GateCode.toPlacedGate? (n + 2) g).isSome := by
          rcases g with ⟨b, tgt, cs⟩
          rw [GateCode.isSome_toPlacedGate?_iff]
          cases b
          · exact hg
          · exact ⟨hg.1, hg.2⟩
        obtain ⟨pg, hpg⟩ := Option.isSome_iff_exists.mp hsome
        simp only [Circuit.ofCodes, List.filterMap_cons, hpg, List.length_cons]
        exact congrArg (· + 1) (ih fun x hx ↦ hgs x (List.mem_cons_of_mem g hx))
    rw [hlen _ hwf]
    simp [Cslib.Quantum.hadamardCodes]
  have hloop : (((List.finRange L).flatMap fun l ↦
      shiftCircuitFromStrings
          (decomp (pathDelta B (σ ⟨l.val, by omega⟩) (σ ⟨l.val + 1, by omega⟩))) ++
        [controlledRotYPlacedGate n (phiAngle ((σ ⟨l.val + 1, by omega⟩).val - 1))])).length =
      L + ∑ l : Fin L,
        (decomp (pathDelta B (σ ⟨l.val, by omega⟩) (σ ⟨l.val + 1, by omega⟩))).length := by
    rw [List.length_flatMap]
    have hmap : ((List.finRange L).map fun l ↦
        (shiftCircuitFromStrings
            (decomp (pathDelta B (σ ⟨l.val, by omega⟩) (σ ⟨l.val + 1, by omega⟩))) ++
          [controlledRotYPlacedGate n (phiAngle ((σ ⟨l.val + 1, by omega⟩).val - 1))]).length).sum =
        ∑ l : Fin L,
          ((decomp (pathDelta B (σ ⟨l.val, by omega⟩) (σ ⟨l.val + 1, by omega⟩))).length + 1) := by
      rw [← Fin.sum_univ_def]
      congr 1
      funext l
      simp [shiftCircuitFromStrings]
    rw [hmap, Finset.sum_add_distrib]
    simp [add_comm]
  rw [List.length_append, List.length_append, hH, hloop]
  simp only [shiftCircuitFromStrings, List.length_map]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  have hfin : (⟨L + 1, by omega⟩ : Fin (L + 2)) = Fin.last (L + 1) := rfl
  rw [hfin]
  omega

/-- Existence of a TSP-optimal column permutation minimizing `tspCost B cost` over all valid
path permutations (`main.tex:527-532,570`). -/
theorem exists_optimal_tsp_perm {n L : ℕ} (B : (Fin n → Bool) → Fin L → Bool)
    (cost : ((Fin n → Bool) → ZMod 2) → ℕ) :
    ∃ σ : Equiv.Perm (Fin (L + 2)), IsPathPerm L σ ∧
      ∀ τ : Equiv.Perm (Fin (L + 2)), IsPathPerm L τ →
        tspCost B cost σ ≤ tspCost B cost τ := by
  classical
  let valid : Finset (Equiv.Perm (Fin (L + 2))) := Finset.univ.filter (IsPathPerm L)
  have hne : valid.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, isPathPerm_one L⟩⟩
  obtain ⟨σ, hσmem, hσmin⟩ := Finset.exists_min_image valid (tspCost B cost) hne
  refine ⟨σ, (Finset.mem_filter.mp hσmem).2, fun τ hτ ↦ ?_⟩
  exact hσmin τ (Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hτ⟩)

/-! ### Final state decomposition, FLAG measurement probability, and post-measurement state -/

/-- The encoded success probability
$\tilde\rho = \frac{1}{2^n} \sum_x \sin^2(\frac{1}{2} \sum_j B_{x,j} \phi_j)$
(`main.tex:423,433`). -/
noncomputable def encodedDensity {n L : ℕ} (B : (Fin n → Bool) → Fin L → Bool) : ℝ :=
  (∑ x : Fin n → Bool, reconstructedAmplitude (B x) ^ 2) / (2 ^ n : ℝ)

/-- Explicit formula for `encodedDensity`. -/
theorem encodedDensity_eq {n L : ℕ} (B : (Fin n → Bool) → Fin L → Bool) :
    encodedDensity B = (∑ x : Fin n → Bool, reconstructedAmplitude (B x) ^ 2) / (2 ^ n : ℝ) := by
  rfl

/-- `encodedDensity B` always lies in `[0, 1]`. -/
theorem encodedDensity_mem_Icc {n L : ℕ} (B : (Fin n → Bool) → Fin L → Bool) :
    encodedDensity B ∈ Set.Icc (0 : ℝ) 1 := by
  unfold encodedDensity
  have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (le_of_lt hpos), ?_⟩
  rw [div_le_one hpos]
  calc ∑ x : Fin n → Bool, reconstructedAmplitude (B x) ^ 2
      ≤ ∑ _x : Fin n → Bool, (1 : ℝ) :=
        Finset.sum_le_sum fun x _ ↦ reconstructedAmplitude_sq_le_one (B x)
    _ = (2 ^ n : ℝ) := by simp

/-- Normalized desired SYSTEM state $|\Psi_{\mathrm{good}}\rangle = \sum_x w_x |x\rangle_S$
(`main.tex:428`), normalized by $\sqrt{2^n \tilde\rho}$. -/
noncomputable def goodState {n L : ℕ} (B : (Fin n → Bool) → Fin L → Bool) : Qubits n :=
  WithLp.toLp 2 fun x : Fin n → Bool ↦
    ((reconstructedAmplitude (B x) / Real.sqrt ((2 ^ n : ℝ) * encodedDensity B) : ℝ) : ℂ)

/-- Normalized undesired SYSTEM state $|\Psi_{\mathrm{bad}}\rangle$ (`main.tex:423`),
normalized by $\sqrt{2^n (1 - \tilde\rho)}$. -/
noncomputable def badState {n L : ℕ} (B : (Fin n → Bool) → Fin L → Bool) : Qubits n :=
  WithLp.toLp 2 fun x : Fin n → Bool ↦
    ((Real.cos (rowAngleSum (B x) / 2) /
      Real.sqrt ((2 ^ n : ℝ) * (1 - encodedDensity B)) : ℝ) : ℂ)

/-- The `goodState B` has unit norm whenever `0 < encodedDensity B`. -/
theorem norm_goodState {n L : ℕ} (B : (Fin n → Bool) → Fin L → Bool)
    (hρ : 0 < encodedDensity B) : ‖goodState B‖ = 1 := by
  have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hprod : 0 < (2 ^ n : ℝ) * encodedDensity B := mul_pos h2pos hρ
  have hsum : ∑ x : Fin n → Bool, reconstructedAmplitude (B x) ^ 2 =
      (2 ^ n : ℝ) * encodedDensity B := by
    unfold encodedDensity
    rw [mul_div_cancel₀ _ (ne_of_gt h2pos)]
  have hsq : ‖goodState B‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [goodState, PiLp.toLp_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
      Real.sq_sqrt (le_of_lt hprod), ← Finset.sum_div, hsum, div_self (ne_of_gt hprod)]
  nlinarith [norm_nonneg (goodState B)]

/-- Exact FLAG = `|1⟩` measurement probability (`main.tex:430-433`, Eqs. `eq:final_superposition`
and `density`): measuring the FLAG qubit of `targetState B` yields `1` with probability
`encodedDensity B`. -/
theorem measureProb_flag_true_targetState {n L : ℕ} (B : (Fin n → Bool) → Fin L → Bool) :
    Cslib.Quantum.measureProb (targetState B)
        (Finset.univ.filter fun z : Fin (n + 2) → Bool ↦ regFlag z = true) =
      encodedDensity B := by
  unfold Cslib.Quantum.measureProb encodedDensity
  have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  let embed : (Fin n → Bool) → (Fin (n + 2) → Bool) := fun x ↦ regBasis x false true
  have hinj : Function.Injective embed := by
    intro x y h
    have := congrArg regSys h
    simpa [embed] using this
  have hsub : Finset.univ.image embed ⊆
      Finset.univ.filter fun z : Fin (n + 2) → Bool ↦ regFlag z = true := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
    simp [embed]
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun x _ y _ h ↦ hinj h), Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [embed, targetState, encodedSuperposition_apply_regBasis, Pi.zero_apply, ne_eq,
      not_true_eq_false, decide_false, ↓reduceIte, sin_rowAngleSum_div_two]
    rw [norm_mul, mul_pow]
    have hinv : ‖invSqrtPow n‖ ^ 2 = (2 ^ n : ℝ)⁻¹ := by
      unfold invSqrtPow
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (le_of_lt h2pos)]
    rw [hinv, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_eq_inv_mul]
  · intro z hz hnot
    have hfl : regFlag z = true := (Finset.mem_filter.mp hz).2
    have htar : regTarget z ≠ false := by
      intro ht
      apply hnot
      refine Finset.mem_image.mpr ⟨regSys z, Finset.mem_univ _, ?_⟩
      simp only [embed]
      rw [← ht, ← hfl, regBasis_eta]
    simp [targetState, encodedSuperposition, htar]

/-- Complete disentanglement of TARGET (`main.tex:422,590`): measuring TARGET on `targetState B`
yields `|1⟩` with probability `0` (so TARGET is deterministically in `|0⟩_T`). -/
theorem measureProb_target_true_targetState {n L : ℕ} (B : (Fin n → Bool) → Fin L → Bool) :
    Cslib.Quantum.measureProb (targetState B)
        (Finset.univ.filter fun z : Fin (n + 2) → Bool ↦ regTarget z = true) = 0 := by
  unfold Cslib.Quantum.measureProb
  refine Finset.sum_eq_zero fun z hz ↦ ?_
  have htar : regTarget z = true := (Finset.mem_filter.mp hz).2
  simp [targetState, encodedSuperposition, htar]

/-- Exact weighted superposition decomposition (`main.tex:423`, Eq. `eq:final_superposition`):
for `0 < encodedDensity B < 1`,
$|\zeta\rangle = \sqrt{\tilde\rho}\,|\Psi_{\mathrm{good}}\rangle|0\rangle_T|1\rangle_F +
\sqrt{1 - \tilde\rho}\,|\Psi_{\mathrm{bad}}\rangle|0\rangle_T|0\rangle_F$. -/
theorem targetState_decomp {n L : ℕ} (B : (Fin n → Bool) → Fin L → Bool)
    (hρ0 : 0 < encodedDensity B) (hρ1 : encodedDensity B < 1) (x : Fin n → Bool) (t f : Bool) :
    (targetState B).ofLp (regBasis x t f) =
      ((Real.sqrt (encodedDensity B) : ℝ) : ℂ) *
          (if t = false ∧ f = true then (goodState B).ofLp x else 0) +
        ((Real.sqrt (1 - encodedDensity B) : ℝ) : ℂ) *
          (if t = false ∧ f = false then (badState B).ofLp x else 0) := by
  have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  rw [targetState, encodedSuperposition_apply_regBasis]
  simp only [Pi.zero_apply, ne_eq, not_true_eq_false, decide_false, sin_rowAngleSum_div_two]
  cases t
  · cases f
    · simp only [Bool.false_eq_true, ↓reduceIte, and_false, mul_zero, zero_add, and_self,
        badState, PiLp.toLp_apply]
      unfold invSqrtPow
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      have h1ρ : 0 < 1 - encodedDensity B := by linarith
      rw [Real.sqrt_mul (le_of_lt h2pos), ← mul_div_assoc,
        mul_comm (Real.sqrt (1 - encodedDensity B)),
        mul_div_mul_right _ _ (ne_of_gt (Real.sqrt_pos.mpr h1ρ)), div_eq_inv_mul]
      ring
    · simp only [↓reduceIte, and_self, Bool.true_eq_false, and_false, mul_zero, add_zero,
        goodState, PiLp.toLp_apply]
      unfold invSqrtPow
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      rw [Real.sqrt_mul (le_of_lt h2pos), ← mul_div_assoc,
        mul_comm (Real.sqrt (encodedDensity B)),
        mul_div_mul_right _ _ (ne_of_gt (Real.sqrt_pos.mpr hρ0)), div_eq_inv_mul]
  · simp

/-- Post-measurement collapse (`main.tex:423,430`): reindexing `targetState B` by `regFlagEquiv n`
and conditioning on FLAG = `true` via `Cslib.Quantum.postMeasure` yields a unit-norm state equal
to the exact product state `prodState (goodState B) (ket false)` (SYSTEM in `|Ψ_good⟩`, TARGET
disentangled in `|0⟩_T`). -/
theorem postMeasure_flag_true_targetState {n L : ℕ} (B : (Fin n → Bool) → Fin L → Bool)
    (hρ0 : 0 < encodedDensity B) :
    let Ψ : EuclideanSpace ℂ (Bool × ((Fin n → Bool) × Bool)) :=
      WithLp.toLp 2 fun p ↦ (targetState B).ofLp ((regFlagEquiv n).symm p)
    Cslib.Quantum.postMeasure true Ψ =
        Cslib.Quantum.prodState (goodState B) (ket false) ∧
      ‖Cslib.Quantum.postMeasure true Ψ‖ = 1 := by
  intro Ψ
  have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hcond_norm : ‖Cslib.Quantum.condState true Ψ‖ = Real.sqrt (encodedDensity B) := by
    have hsq : ‖Cslib.Quantum.condState true Ψ‖ ^ 2 = encodedDensity B := by
      rw [Cslib.Quantum.norm_condState_sq, ← measureProb_flag_true_targetState B]
      unfold Cslib.Quantum.measureProb
      refine Finset.sum_bij (fun p _ ↦ (regFlagEquiv n).symm p) ?_ ?_ ?_ ?_
      · intro p hp
        have hp1 : p.1 = true := (Finset.mem_filter.mp hp).2
        simp [regFlagEquiv, hp1]
      · intro p₁ _ p₂ _ h
        exact (regFlagEquiv n).symm.injective h
      · intro z hz
        refine ⟨regFlagEquiv n z, ?_, (regFlagEquiv n).symm_apply_apply z⟩
        simp [(Finset.mem_filter.mp hz).2, regFlagEquiv]
      · intro p _
        simp [Ψ]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have heq : Cslib.Quantum.postMeasure true Ψ =
      Cslib.Quantum.prodState (goodState B) (ket false) := by
    ext ⟨x, t⟩
    rw [Cslib.Quantum.postMeasure_def, PiLp.smul_apply, smul_eq_mul,
      Cslib.Quantum.condState_apply, Cslib.Quantum.prodState_apply, hcond_norm]
    simp only [Ψ, regFlagEquiv, Equiv.coe_fn_symm_mk, targetState,
      encodedSuperposition_apply_regBasis, Pi.zero_apply, ne_eq, not_true_eq_false, decide_false,
      sin_rowAngleSum_div_two, ↓reduceIte, ket_apply]
    cases t
    · simp only [↓reduceIte, mul_one, goodState, PiLp.toLp_apply]
      unfold invSqrtPow
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      rw [Real.sqrt_mul (le_of_lt h2pos), div_eq_inv_mul, mul_inv]
      ring
    · simp
  refine ⟨heq, ?_⟩
  rw [heq, Cslib.Quantum.norm_prodState, norm_goodState B hρ0, Cslib.Quantum.norm_ket, mul_one]

/-- Exact-representation identification (`main.tex:428-433`): if `B` encodes `rescaledAngle v`
exactly for a nonzero real vector `v : (Fin n → Bool) → ℝ`, then `encodedDensity B = dataDensity v`
and every amplitude of `goodState B` equals `v x / √(∑ y, v y ^ 2)`. -/
theorem exact_representation_density_and_goodState {n L : ℕ}
    {v : (Fin n → Bool) → ℝ} (hv : v ≠ 0) (B : (Fin n → Bool) → Fin L → Bool)
    (hrep : ∀ x, rescaledAngle v x = signedBinaryValue (B x)) :
    encodedDensity B = dataDensity v ∧
      ∀ x : Fin n → Bool, (goodState B).ofLp x =
        ((v x / Real.sqrt (∑ y : Fin n → Bool, v y ^ 2) : ℝ) : ℂ) := by
  have hamp : ∀ x : Fin n → Bool, reconstructedAmplitude (B x) = v x / ‖v‖ := by
    intro x
    rw [reconstructedAmplitude_eq, ← hrep x, sin_half_pi_mul_rescaledAngle hv x]
  have hdens : encodedDensity B = dataDensity v := by
    unfold encodedDensity
    rw [dataDensity_eq]
    simp only [hamp, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat]
  refine ⟨hdens, fun x ↦ ?_⟩
  simp only [goodState, PiLp.toLp_apply, hamp, hdens]
  congr 1
  have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hinner : (2 ^ n : ℝ) * dataDensity v = (∑ y : Fin n → Bool, v y ^ 2) / ‖v‖ ^ 2 := by
    rw [dataDensity_eq]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat, div_pow, ← Finset.sum_div]
    rw [mul_div_cancel₀ _ (ne_of_gt h2pos)]
  rw [hinner, Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sqrt_sq (le_of_lt hnorm_pos), div_div_div_cancel_right₀ (ne_of_gt hnorm_pos)]

/-! ### Counterexample to Algorithm 2 line 584 (`Φ_{σ(l+1)} = φ_l`) -/

/-- Counterexample to the literal rotation-angle identification `Φ_{σ(l+1)} = φ_l` in
Algorithm 2 line 584 (`main.tex:584`): for `n = 1`, `L = 2`, the single-entry matrix
`B(0) = (1, 0), B(1) = (0, 0)` and the swap permutation `σ = swap 1 2` (which satisfies
`IsPathPerm 2 σ`), applying `CR_y(φ_l)` instead of `CR_y(Φ_{σ(l+1)})` yields a strictly different
quantum state (with `|1⟩_F`-amplitude `sin(π/4) ≠ 0` at `x = 0` instead of `sin(π) = 0`). -/
theorem source_note_alg2_line584_counterexample :
    let B : (Fin 1 → Bool) → Fin 2 → Bool := fun x j ↦ x 0 == false && j == 0
    let σ : Equiv.Perm (Fin 4) := Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩
    let wrongCircuit : Cslib.Quantum.Circuit 3 :=
      hadamardLayerCircuit 1 ++
        ((List.finRange 2).flatMap fun l ↦
          [shiftPlacedGate (pathDelta B (σ ⟨l.val, by omega⟩) (σ ⟨l.val + 1, by omega⟩)),
           controlledRotYPlacedGate 1 (phiAngle l.val)]) ++
        [shiftPlacedGate (pathDelta B (σ ⟨2, by omega⟩) (σ (Fin.last 3)))]
    IsPathPerm 2 σ ∧
      Circuit.run wrongCircuit (fun _ ↦ false) ≠ targetState B := by
  intro B σ wrongCircuit
  have hσ : IsPathPerm 2 σ := by
    constructor <;> decide
  refine ⟨hσ, fun heq ↦ ?_⟩
  have hrun : Circuit.run wrongCircuit (fun _ ↦ false) =
      encodedSuperposition (0 : (Fin 1 → Bool) → ZMod 2)
        (fun x ↦ if x 0 = false then phiAngle 1 else 0) := by
    unfold Circuit.run wrongCircuit
    rw [Circuit.eval_append, Circuit.eval_append]
    rw [← Circuit.run, run_hadamardLayerCircuit]
    have hfin2 : List.finRange 2 = [0, 1] := by decide
    rw [hfin2]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
      List.nil_append, Circuit.eval_cons, Circuit.eval_nil,
      eval_shiftPlacedGate_encodedSuperposition, eval_controlledRotY_encodedSuperposition,
      Fin.val_zero, Fin.val_one]
    have h0 : (0 : (Fin 1 → Bool) → ZMod 2) + pathDelta B (σ ⟨0, by omega⟩) (σ ⟨0 + 1, by omega⟩) =
        pathCol B (σ ⟨1, by omega⟩) := by
      funext x
      have hs0 : σ ⟨0, by omega⟩ = 0 := hσ.1
      change 0 + (pathCol B (σ ⟨0, by omega⟩) x + pathCol B (σ ⟨1, by omega⟩) x) = _
      rw [hs0, pathCol_zero]
      simp
    have h1 : pathCol B (σ ⟨1, by omega⟩) + pathDelta B (σ ⟨1, by omega⟩) (σ ⟨1 + 1, by omega⟩) =
        pathCol B (σ ⟨2, by omega⟩) := by
      funext x; unfold pathDelta; simp only [Pi.add_apply, ← add_assoc, zmod2_add_self', zero_add]
    have h2 : pathCol B (σ ⟨2, by omega⟩) +
        pathDelta B (σ ⟨2, by omega⟩) (σ (Fin.last 3)) = 0 := by
      funext x
      change pathCol B (σ ⟨2, by omega⟩) x +
        (pathCol B (σ ⟨2, by omega⟩) x + pathCol B (σ (Fin.last 3)) x) = 0
      rw [hσ.2, pathCol_last, Pi.zero_apply, add_zero, zmod2_add_self']
    rw [h0, h1, h2]
    congr 1
    funext x
    have hcol1 : pathCol B (σ ⟨1, by omega⟩) x = 0 := by
      have hs1 : σ ⟨1, by omega⟩ = ⟨2, by omega⟩ := by decide
      rw [hs1]; simp [pathCol, pathMatrix, B]
    have hcol2 : pathCol B (σ ⟨2, by omega⟩) x = if x 0 = false then 1 else 0 := by
      have hs2 : σ ⟨2, by omega⟩ = ⟨1, by omega⟩ := by decide
      rw [hs2]
      cases hx : x 0 <;> simp [pathCol, pathMatrix, B, hx]
    rw [hcol1, hcol2]
    cases hx : x 0 <;> simp
  rw [hrun] at heq
  have hentry := congrArg (fun ψ : Qubits 3 ↦ ψ.ofLp (regBasis (fun _ ↦ false) false true)) heq
  simp only [targetState, encodedSuperposition_apply_regBasis, Pi.zero_apply, ne_eq,
    not_true_eq_false, decide_false, ↓reduceIte] at hentry
  have hinv_ne : invSqrtPow 1 ≠ 0 := by
    unfold invSqrtPow
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))))
  have hsin := Complex.ofReal_injective (mul_left_cancel₀ hinv_ne hentry)
  have hlhs : Real.sin (phiAngle 1 / 2) = Real.sqrt 2 / 2 := by
    have hp1 : phiAngle 1 / 2 = Real.pi / 4 := by
      rw [phiAngle_of_ne_zero (by norm_num)]; ring
    rw [hp1, Real.sin_pi_div_four]
  have hrhs : Real.sin (rowAngleSum (B fun _ ↦ false) / 2) = 0 := by
    have hsum : rowAngleSum (B fun _ ↦ false) / 2 = Real.pi := by
      rw [rowAngleSum_eq, Fin.sum_univ_two]
      simp [B]
    rw [hsum, Real.sin_pi]
  rw [hlhs, hrhs] at hsin
  have hpos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  linarith

end Papers.arxiv_2505_06054
