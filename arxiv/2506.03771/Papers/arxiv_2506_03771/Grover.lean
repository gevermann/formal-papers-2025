module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatpong Katanyukul, "Toward Entailment
   Checking: Explore Eigenmarking Search", arXiv:2506.03771, https://arxiv.org/abs/2506.03771.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
public import Papers.arxiv_2506_03771.Defs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Grover Algorithm and Closed-Form Iteration Analysis (Section 3 & Appendix)

Formalization of Section 3 (*Grover algorithm*, `main.tex:243-474`) and the Appendix
(*Closed form formulation of Grover iteration*, `main.tex:962-1050`) of Tatpong Katanyukul,
*"Toward Entailment Checking: Explore Eigenmarking Search"* (`arXiv:2506.03771`).

## Main definitions

- `groverState`: the two-amplitude state `k |x'⟩ + ℓ ∑_{x ≠ x'} |x⟩` (`main.tex:355-360`).
- `groverStep` / `groverIter`: single and iterated Grover operations on `n` qubits
  (`main.tex:281-296, 426-435`).
- `groverWinAmp` / `groverNonWinAmp`: the coupled amplitude recurrences `k_j` and `ℓ_j`
  (`main.tex:441-449`, Eqs. `\eqref{eq: kj}`–`\eqref{eq: lj}`).

## Main results

- `hadamard_ground_eq_groverState`, `oracle_apply_groverState`, `avgMatrix_mulVec_groverState`,
  `inversionAboutMean_groverState`: step-by-step derivation of Eqs. (1)–(7) (`main.tex:335-435`).
- `groverWinAmp_eq_sin` and `groverNonWinAmp_eq_cos`: closed-form solution
  `k_j = sin((2j + 1) θ)` and `ℓ_j = cos((2j + 1) θ) / √(N - 1)` (`main.tex:457-464, 962-1049`),
  bridged directly to `Cslib.Quantum.run_grover` and `Cslib.Quantum.grover_success`
  (`grover_run_matches_recurrence`, `grover_success_recall`).
- `grover_two_qubit_example_prob_one` and `grover_two_qubit_optimal_round`: the worked
  `n = 2`, `x' = 01` example achieving certainty in `J = 1` iteration (`main.tex:313-329`).
- `appendix_k1_intermediate_counterexample` and `appendix_k1_intermediate_repaired`: exact
  counterexample and corrected identity for the intermediate line at `main.tex:979`.
-/

public section

namespace Papers.arxiv_2506_03771

open Complex Finset Matrix Real Cslib.Quantum

/-! ### Single-Winner Grover State and One-Step Evolution (`main.tex:271-435`) -/

/-- Two-amplitude state `k |x'⟩ + ℓ ∑_{x ∈ X̃} |x⟩` on `n` qubits (`main.tex:355-360`). -/
noncomputable def groverState {n : ℕ} (x' : Fin n → Bool) (k ℓ : ℂ) : Qubits n :=
  WithLp.toLp 2 fun x => if x = x' then k else ℓ

theorem groverState_apply {n : ℕ} (x' : Fin n → Bool) (k ℓ : ℂ) (x : Fin n → Bool) :
    (groverState x' k ℓ).ofLp x = if x = x' then k else ℓ := by rfl

/-- Decomposition `groverState x' k ℓ = k • |x'⟩ + ℓ • ∑_{x ≠ x'} |x⟩` (`main.tex:358`). -/
theorem groverState_eq_sum {n : ℕ} (x' : Fin n → Bool) (k ℓ : ℂ) :
    groverState x' k ℓ =
      k • ket x' + ℓ • ∑ x ∈ Finset.univ.erase x', ket x := by
  ext x
  simp only [groverState_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, ket_apply, WithLp.ofLp_sum, Finset.sum_apply]
  by_cases hx : x = x'
  · subst hx
    have hzero : ∑ y ∈ Finset.univ.erase x, (if x = y then (1 : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun y hy => ?_
      have hne : x ≠ y := (Finset.mem_erase.mp hy).1.symm
      simp [hne]
    simp [hzero]
  · have hone : ∑ y ∈ Finset.univ.erase x', (if x = y then (1 : ℂ) else 0) = 1 := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hyx
        simp [Ne.symm hyx]
      · intro hxmem
        exact absurd (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩) hxmem
    simp [hx, hone]

/-- Step (2) (`main.tex:336-339`): `H^{⊗ n} |0…0⟩` has amplitude `1/√(2^n)` on `x'` and every
non-winning state `x ∈ X̃`. -/
theorem hadamard_ground_eq_groverState {n : ℕ} (x' : Fin n → Bool) :
    hadamardTransform (Equiv.prodPUnit (Fin n → Bool)).symm (ket (fun _ : Fin n => false)) =
      groverState x' (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) := by
  rw [hadamardTransform_ket_zero_eq_uniformState]
  ext x
  simp [uniformState_apply, groverState_apply, Fintype.card_fin, Fintype.card_bool]

/-- Tensor product `|ψ⟩ ⊗ |1⟩` of an `n`-qubit state with the ancilla state `|1⟩`. -/
noncomputable def withAncillaOne {n : ℕ} (ψ : Qubits n) :
    EuclideanSpace ℂ ((Fin n → Bool) × Bool) :=
  WithLp.toLp 2 fun p => if p.2 then ψ.ofLp p.1 else 0

theorem withAncillaOne_apply {n : ℕ} (ψ : Qubits n) (p : (Fin n → Bool) × Bool) :
    (withAncillaOne ψ).ofLp p = if p.2 then ψ.ofLp p.1 else 0 := by rfl

/-- Step (3) (`main.tex:341-360`): applying `U_f` with `R_z(π)` to `|x_1, 1⟩` flips only the
winning amplitude, yielding `|x_2⟩ ⊗ |1⟩` with `|x_2⟩ = -k|x'⟩ + ℓ ∑_{x ∈ X̃}|x⟩`. -/
theorem oracle_apply_groverState {n : ℕ} (x' : Fin n → Bool) (k ℓ : ℂ) :
    phaseOracleOp (fun x => decide (x = x')) Real.pi (withAncillaOne (groverState x' k ℓ)) =
      withAncillaOne (groverState x' (-k) ℓ) := by
  ext ⟨x, y⟩
  simp only [phaseOracleOp_apply, withAncillaOne_apply, groverState_apply]
  cases y
  · simp
  · by_cases hx : x = x' <;> simp [hx, Complex.exp_pi_mul_I]

/-- Step (4a) (`main.tex:406`, Eq. (4)): applying the averaging matrix `A` to
`-k|x'⟩ + ℓ ∑_{x ∈ X̃}|x⟩` gives constant amplitude `(-k + (N - 1) ℓ) / N` where `N = 2^n`. -/
theorem avgMatrix_mulVec_groverState {n : ℕ} (x' : Fin n → Bool) (k ℓ : ℂ) (x : Fin n → Bool) :
    (avgMatrix (Fin n → Bool) *ᵥ (groverState x' (-k) ℓ).ofLp) x =
      (-k + (((2 ^ n : ℕ) - 1 : ℕ) : ℂ) * ℓ) / ((2 ^ n : ℕ) : ℂ) := by
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by
    simp [Fintype.card_fin, Fintype.card_bool]
  have hsum : ∑ y : Fin n → Bool, (if y = x' then -k else ℓ) =
      -k + (((2 ^ n : ℕ) - 1 : ℕ) : ℂ) * ℓ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x')]
    have herase : ∑ y ∈ Finset.univ.erase x', (if y = x' then -k else ℓ) =
        (((2 ^ n : ℕ) - 1 : ℕ) : ℂ) * ℓ := by
      have hcongr : ∑ y ∈ Finset.univ.erase x', (if y = x' then -k else ℓ) =
          ∑ _ ∈ Finset.univ.erase x', ℓ := by
        refine Finset.sum_congr rfl fun y hy => ?_
        simp [(Finset.mem_erase.mp hy).1]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x'),
        Finset.card_univ, hcard, nsmul_eq_mul]
    simp [herase]
  simp only [Matrix.mulVec, dotProduct, avgMatrix_apply, groverState_apply, hcard,
    ← Finset.mul_sum, hsum, div_eq_inv_mul]

/-- Step (4b) (`main.tex:415-435`, Eqs. (6)–(7)): applying `2A - I` to `-k|x'⟩ + ℓ ∑_{x ∈ X̃}|x⟩`
produces `(((N - 2)/N) k + (2(N - 1)/N) ℓ)|x'⟩ + ((-2/N) k + ((N - 2)/N) ℓ) ∑_{x ∈ X̃}|x⟩`
with `N = 2^n`. -/
theorem inversionAboutMean_groverState {n : ℕ} (x' : Fin n → Bool) (k ℓ : ℂ) :
    inversionAboutMean (Fin n → Bool) (groverState x' (-k) ℓ) =
      groverState x'
        (((((2 ^ n : ℕ) : ℂ) - 2) / ((2 ^ n : ℕ) : ℂ)) * k +
          (2 * (((2 ^ n : ℕ) : ℂ) - 1) / ((2 ^ n : ℕ) : ℂ)) * ℓ)
        ((-(2 : ℂ) / ((2 ^ n : ℕ) : ℂ)) * k +
          ((((2 ^ n : ℕ) : ℂ) - 2) / ((2 ^ n : ℕ) : ℂ)) * ℓ) := by
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by
    simp [Fintype.card_fin, Fintype.card_bool]
  have hN0 : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have h1le : 1 ≤ (2 ^ n : ℕ) := Nat.one_le_pow n 2 (by norm_num)
  have hsum : ∑ y : Fin n → Bool, (groverState x' (-k) ℓ).ofLp y =
      -k + (((2 ^ n : ℕ) : ℂ) - 1) * ℓ := by
    have havg := avgMatrix_mulVec_groverState x' k ℓ x'
    simp only [Matrix.mulVec, dotProduct, avgMatrix_apply, hcard, ← Finset.mul_sum,
      div_eq_inv_mul] at havg
    have hsub := mul_left_cancel₀ (inv_ne_zero hN0) havg
    rw [Nat.cast_sub h1le, Nat.cast_one] at hsub
    exact hsub
  ext x
  rw [inversionAboutMean_apply, hcard, hsum]
  by_cases hx : x = x'
  · simp only [groverState_apply, hx, ite_true]
    field_simp [hN0]
    ring
  · simp only [groverState_apply, hx, ite_false]
    field_simp [hN0]
    ring

/-- Single-winner phase flip on `Qubits n`. -/
noncomputable def singlePhaseFlip {n : ℕ} (x' : Fin n → Bool) : Qubits n →ₗ[ℂ] Qubits n where
  toFun ψ := WithLp.toLp 2 fun x => (if x = x' then (-1 : ℂ) else 1) * ψ.ofLp x
  map_add' ψ φ := by
    ext x
    simp [mul_add]
  map_smul' c ψ := by
    ext x
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Single Grover iteration (phase inversion on `x'` followed by `2A - I`) on `Qubits n`
(`main.tex:296, 428`). -/
noncomputable def groverStep {n : ℕ} (x' : Fin n → Bool) : Qubits n →ₗ[ℂ] Qubits n :=
  (inversionAboutMean (Fin n → Bool)).comp (singlePhaseFlip x')

/-- One Grover step maps `groverState x' k ℓ` according to Eq. (7) (`main.tex:430-435`). -/
theorem groverStep_groverState {n : ℕ} (x' : Fin n → Bool) (k ℓ : ℂ) :
    groverStep x' (groverState x' k ℓ) =
      groverState x'
        (((((2 ^ n : ℕ) : ℂ) - 2) / ((2 ^ n : ℕ) : ℂ)) * k +
          (2 * (((2 ^ n : ℕ) : ℂ) - 1) / ((2 ^ n : ℕ) : ℂ)) * ℓ)
        ((-(2 : ℂ) / ((2 ^ n : ℕ) : ℂ)) * k +
          ((((2 ^ n : ℕ) : ℂ) - 2) / ((2 ^ n : ℕ) : ℂ)) * ℓ) := by
  have hflip : singlePhaseFlip x' (groverState x' k ℓ) = groverState x' (-k) ℓ := by
    ext x
    change (if x = x' then (-1 : ℂ) else 1) * (groverState x' k ℓ).ofLp x = _
    by_cases hx : x = x' <;> simp [groverState_apply, hx]
  rw [groverStep, LinearMap.comp_apply, hflip]
  exact inversionAboutMean_groverState x' k ℓ

/-! ### Coupled Recurrence and Closed-Form Solution (Section 3 & Appendix) -/

/-- Simultaneous Grover amplitude pair `(k_j, ℓ_j)` defined by
Eqs. `\eqref{eq: kj}`–`\eqref{eq: lj}` (`main.tex:441-449`). -/
noncomputable def groverAmpPair (N : ℕ) : ℕ → ℝ × ℝ
  | 0 => ((Real.sqrt N)⁻¹, (Real.sqrt N)⁻¹)
  | j + 1 =>
      let p := groverAmpPair N j
      (((N : ℝ) - 2) / N * p.1 + (2 * ((N : ℝ) - 1)) / N * p.2,
       -(2 : ℝ) / N * p.1 + ((N : ℝ) - 2) / N * p.2)

/-- Winning-state amplitude `k_j` after `j` Grover iterations (`main.tex:441-444`). -/
noncomputable def groverWinAmp (N j : ℕ) : ℝ :=
  (groverAmpPair N j).1

/-- Non-winning-state amplitude `ℓ_j` after `j` Grover iterations (`main.tex:441-447`). -/
noncomputable def groverNonWinAmp (N j : ℕ) : ℝ :=
  (groverAmpPair N j).2

@[simp] theorem groverWinAmp_zero (N : ℕ) : groverWinAmp N 0 = (Real.sqrt N)⁻¹ := by rfl

@[simp] theorem groverNonWinAmp_zero (N : ℕ) : groverNonWinAmp N 0 = (Real.sqrt N)⁻¹ := by rfl

theorem groverWinAmp_succ (N j : ℕ) :
    groverWinAmp N (j + 1) =
      ((N : ℝ) - 2) / N * groverWinAmp N j + (2 * ((N : ℝ) - 1)) / N * groverNonWinAmp N j := by
  rfl

theorem groverNonWinAmp_succ (N j : ℕ) :
    groverNonWinAmp N (j + 1) =
      -(2 : ℝ) / N * groverWinAmp N j + ((N : ℝ) - 2) / N * groverNonWinAmp N j := by
  rfl

/-- Applying `j` Grover iterations to `H^{⊗ n}|0…0⟩` produces the two-amplitude state
`groverState x' (k_j) (ℓ_j)` (`main.tex:437-449`). -/
theorem groverStep_iterate_uniform {n : ℕ} (x' : Fin n → Bool) (j : ℕ) :
    (groverStep x')^[j] (uniformState (Fin n → Bool)) =
      groverState x' (groverWinAmp (2 ^ n) j : ℂ) (groverNonWinAmp (2 ^ n) j : ℂ) := by
  induction j with
  | zero =>
    ext x
    simp [uniformState_apply, groverState_apply, Fintype.card_fin, Fintype.card_bool]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, groverStep_groverState, groverWinAmp_succ,
      groverNonWinAmp_succ]
    ext x
    simp only [groverState_apply]
    split_ifs <;> push_cast <;> ring

/-- Pythagorean trigonometric identity `sin θ = 1 / √N` (`main.tex:464, 975`) for
`θ = groverAngle N`. -/
theorem sin_groverAngle_eq {N : ℕ} (hN : 1 ≤ N) :
    Real.sin (groverAngle N) = (Real.sqrt N)⁻¹ := by
  rw [groverAngle]
  apply Real.sin_arcsin
  · linarith [inv_nonneg.mpr (Real.sqrt_nonneg N)]
  · exact (inv_le_one₀ (Real.sqrt_pos.mpr (by exact_mod_cast hN))).mpr
      (Real.one_le_sqrt.mpr (by exact_mod_cast hN))

/-- Pythagorean trigonometric identity `cos θ = √(N - 1) / √N` (`main.tex:975-976`). -/
theorem cos_groverAngle_eq {N : ℕ} (hN : 1 ≤ N) :
    Real.cos (groverAngle N) = Real.sqrt ((N : ℝ) - 1) / Real.sqrt N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  rw [groverAngle, Real.cos_arcsin, inv_pow, Real.sq_sqrt hNpos.le]
  have hsub : (1 : ℝ) - (N : ℝ)⁻¹ = ((N : ℝ) - 1) / N := by field_simp [hNpos.ne']
  rw [hsub, Real.sqrt_div (by linarith)]

/-- Double-angle cosine identity `cos(2θ) = (N - 2) / N` (`main.tex:985-986`). -/
theorem cos_two_mul_groverAngle {N : ℕ} (hN : 1 ≤ N) :
    Real.cos (2 * groverAngle N) = ((N : ℝ) - 2) / N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsin2 : Real.sin (groverAngle N) ^ 2 = (N : ℝ)⁻¹ := by
    rw [sin_groverAngle_eq hN, inv_pow, Real.sq_sqrt hNpos.le]
  have hcos2 : Real.cos (groverAngle N) ^ 2 = 1 - (N : ℝ)⁻¹ := by
    linarith [Real.sin_sq_add_cos_sq (groverAngle N)]
  rw [Real.cos_two_mul, hcos2]
  field_simp [hNpos.ne']
  ring

/-- Double-angle sine identity `sin(2θ) = 2 √(N - 1) / N` (`main.tex:987`). -/
theorem sin_two_mul_groverAngle {N : ℕ} (hN : 1 ≤ N) :
    Real.sin (2 * groverAngle N) = 2 * Real.sqrt ((N : ℝ) - 1) / N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Real.sin_two_mul, sin_groverAngle_eq hN, cos_groverAngle_eq hN]
  field_simp [Real.sqrt_pos.mpr hNpos |>.ne']
  rw [Real.sq_sqrt hNpos.le]

/-- **Closed form of Grover iterations** (`main.tex:457-464, 962-1049`,
Eqs. `\eqref{eq: kj closed}`–`\eqref{eq: ellj closed}`): for `N ≥ 2` and `θ = arcsin(1/√N)`,
every `j : ℕ` satisfies `k_j = sin((2j + 1) θ)` and `ℓ_j = cos((2j + 1) θ) / √(N - 1)`. -/
theorem groverAmpPair_closed_form {N : ℕ} (hN : 2 ≤ N) (j : ℕ) :
    groverWinAmp N j = Real.sin ((2 * (j : ℝ) + 1) * groverAngle N) ∧
    groverNonWinAmp N j = Real.cos ((2 * (j : ℝ) + 1) * groverAngle N) /
      Real.sqrt ((N : ℝ) - 1) := by
  have hN1 : 1 ≤ N := by omega
  have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hsNm1 : 0 < Real.sqrt ((N : ℝ) - 1) := Real.sqrt_pos.mpr hNm1
  have hsNm1_sq : Real.sqrt ((N : ℝ) - 1) ^ 2 = (N : ℝ) - 1 := Real.sq_sqrt hNm1.le
  have hNpos : (0 : ℝ) < N := by positivity
  induction j with
  | zero =>
    constructor
    · simp [sin_groverAngle_eq hN1]
    · simp only [groverNonWinAmp_zero, Nat.cast_zero, mul_zero, zero_add, one_mul,
        cos_groverAngle_eq hN1]
      field_simp [hsNm1.ne', (Real.sqrt_pos.mpr hNpos).ne']
  | succ j ih =>
    obtain ⟨ihk, ihℓ⟩ := ih
    set θ := groverAngle N
    set φ := (2 * (j : ℝ) + 1) * θ
    have harg : (2 * ((j + 1 : ℕ) : ℝ) + 1) * θ = 2 * θ + φ := by
      push_cast
      ring
    have hc2 : ((N : ℝ) - 2) / N = Real.cos (2 * θ) := (cos_two_mul_groverAngle hN1).symm
    have hs2 : 2 * Real.sqrt ((N : ℝ) - 1) / N = Real.sin (2 * θ) :=
      (sin_two_mul_groverAngle hN1).symm
    constructor
    · rw [groverWinAmp_succ, ihk, ihℓ, harg, Real.sin_add]
      have hterm : (2 * ((N : ℝ) - 1)) / N * (Real.cos φ / Real.sqrt ((N : ℝ) - 1)) =
          (2 * Real.sqrt ((N : ℝ) - 1) / N) * Real.cos φ := by
        field_simp [hsNm1.ne', hNpos.ne']
        rw [hsNm1_sq]
        ring
      rw [hterm, hc2, hs2]
      ring
    · rw [groverNonWinAmp_succ, ihk, ihℓ, harg, Real.cos_add]
      have hterm1 : -(2 : ℝ) / N * Real.sin φ =
          -(Real.sin (2 * θ) * Real.sin φ) / Real.sqrt ((N : ℝ) - 1) := by
        rw [← hs2]
        field_simp [hsNm1.ne', hNpos.ne']
      have hterm2 : ((N : ℝ) - 2) / N * (Real.cos φ / Real.sqrt ((N : ℝ) - 1)) =
          (Real.cos (2 * θ) * Real.cos φ) / Real.sqrt ((N : ℝ) - 1) := by
        rw [hc2]
        ring
      rw [hterm1, hterm2]
      ring

/-- Winning-state amplitude closed form `k_j = sin((2j + 1) θ)` (`main.tex:458`). -/
theorem groverWinAmp_eq_sin {N : ℕ} (hN : 2 ≤ N) (j : ℕ) :
    groverWinAmp N j = Real.sin ((2 * (j : ℝ) + 1) * groverAngle N) :=
  (groverAmpPair_closed_form hN j).1

/-- Non-winning-state amplitude closed form `ℓ_j = cos((2j + 1) θ) / √(N - 1)`
(`main.tex:461`). -/
theorem groverNonWinAmp_eq_cos {N : ℕ} (hN : 2 ≤ N) (j : ℕ) :
    groverNonWinAmp N j =
      Real.cos ((2 * (j : ℝ) + 1) * groverAngle N) / Real.sqrt ((N : ℝ) - 1) :=
  (groverAmpPair_closed_form hN j).2

/-- Appendix base-case check `j = 1`: `k_1 = sin(3θ)` and `ℓ_1 = cos(3θ) / √(N - 1)`
(`main.tex:1005-1008`). -/
theorem groverAmpPair_one_closed_form {N : ℕ} (hN : 2 ≤ N) :
    groverWinAmp N 1 = Real.sin (3 * groverAngle N) ∧
    groverNonWinAmp N 1 = Real.cos (3 * groverAngle N) / Real.sqrt ((N : ℝ) - 1) := by
  have h := groverAmpPair_closed_form hN 1
  have h3 : (2 * ((1 : ℕ) : ℝ) + 1) = 3 := by norm_num
  rwa [h3] at h

/-- Bridge to upstream `Cslib.Quantum.run_grover`: the control-`1` amplitudes of `Cslib.Quantum`'s
Grover algorithm match `groverWinAmp N j` and `groverNonWinAmp N j` identically. -/
theorem grover_run_matches_recurrence {N : ℕ} (hN : 2 ≤ N) (z : Fin N) (j : ℕ)
    (p : Fin N × Bool × Unit) :
    (Cslib.Quantum.run (Cslib.Quantum.grover N) (Cslib.Quantum.uniform N)
      (Cslib.Quantum.marked z) j).ofLp p =
      if Cslib.Quantum.groverControl p then
        ((if p.1 = z then groverWinAmp N j else groverNonWinAmp N j : ℝ) : ℂ)
      else 0 := by
  rw [Cslib.Quantum.run_grover hN z j p, groverWinAmp_eq_sin hN j, groverNonWinAmp_eq_cos hN j]

/-- Each non-winning state's measurement probability is `(1 / (N - 1)) cos²((2j + 1) θ)`
(`main.tex:301, 461-466`). -/
theorem grover_nonWinProb_eq {N : ℕ} (hN : 2 ≤ N) (j : ℕ) :
    groverNonWinAmp N j ^ 2 =
      ((N : ℝ) - 1)⁻¹ * Real.cos ((2 * (j : ℝ) + 1) * groverAngle N) ^ 2 := by
  have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  rw [groverNonWinAmp_eq_cos hN j, div_pow, Real.sq_sqrt hNm1.le, div_eq_inv_mul]

/-- Upstream Grover success guarantee (`main.tex:296-307, 465-468`), directly recalling
`Cslib.Quantum.grover_success`. -/
theorem grover_success_recall {N : ℕ} (hN : 2 ≤ N) (z : Fin N) :
    1 - (N : ℝ)⁻¹ ≤
      Cslib.Quantum.regProb
        (Cslib.Quantum.run (Cslib.Quantum.grover N) (Cslib.Quantum.uniform N)
          (Cslib.Quantum.marked z) ⌊Real.pi / (4 * groverAngle N)⌋₊) z ∧
    (⌊Real.pi / (4 * groverAngle N)⌋₊ : ℝ) ≤ Real.pi * Real.sqrt N / 4 :=
  Cslib.Quantum.grover_success hN z

/-! ### Worked Two-Qubit Example (`n = 2`, `x' = 01`, `main.tex:313-329`) -/

/-- Target bit string `01` on `n = 2` qubits (`main.tex:313`). -/
def target01 : Fin 2 → Bool := fun i => i == 1

/-- Worked example (`main.tex:313-326`): for `n = 2` and `x' = 01`, one Grover iteration maps
`H^{⊗ 2}|00⟩` directly to `|01⟩`. -/
theorem grover_two_qubit_example_state :
    groverStep target01
      (hadamardTransform (Equiv.prodPUnit (Fin 2 → Bool)).symm
        (ket (fun _ : Fin 2 => false))) = ket target01 := by
  rw [hadamardTransform_ket_zero_eq_uniformState]
  have h := groverStep_iterate_uniform target01 1
  simp only [Function.iterate_one] at h
  rw [h]
  have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hk1 : groverWinAmp 4 1 = 1 := by
    rw [groverWinAmp_succ, groverWinAmp_zero, groverNonWinAmp_zero]
    norm_num [hsqrt4]
  have hℓ1 : groverNonWinAmp 4 1 = 0 := by
    rw [groverNonWinAmp_succ, groverWinAmp_zero, groverNonWinAmp_zero]
    norm_num
  ext x
  simp only [groverState_apply, ket_apply, show (2 ^ 2 : ℕ) = 4 by norm_num, hk1, hℓ1]
  split_ifs <;> simp

/-- Worked example measurement (`main.tex:328`): measuring `|x_3⟩` observes `|01⟩` with
probability `1`. -/
theorem grover_two_qubit_example_prob_one :
    measureProb
      (groverStep target01
        (hadamardTransform (Equiv.prodPUnit (Fin 2 → Bool)).symm
          (ket (fun _ : Fin 2 => false))))
      {target01} = 1 := by
  rw [grover_two_qubit_example_state, measureProb_ket]
  simp

/-- Worked example iteration count (`main.tex:327`): `(π / 4) √4 - 1 / 2` lies in `[1/2, 3/2)`,
so `round((π / 4) √4 - 1 / 2) = 1`. -/
theorem grover_two_qubit_optimal_round :
    (1 / 2 : ℝ) ≤ Real.pi / 4 * Real.sqrt 4 - 1 / 2 ∧
    Real.pi / 4 * Real.sqrt 4 - 1 / 2 < 3 / 2 := by
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt4]
  constructor <;> linarith [Real.pi_gt_three, Real.pi_lt_four]

/-! ### Formalization Note on Appendix Intermediate Step (`main.tex:979`) -/

/-- Counterexample to the literal intermediate equation `k_1 = ((N-2)/N) sin θ + (2(N-1)/N) cos θ`
at `main.tex:979`: for `N = 4` (`n = 2`), `k_1 = 1` whereas the literal RHS is
`(1 + 3√3) / 4 ≠ 1`. -/
theorem appendix_k1_intermediate_counterexample :
    groverWinAmp 4 1 ≠
      ((4 : ℝ) - 2) / 4 * Real.sin (groverAngle 4) +
        (2 * ((4 : ℝ) - 1)) / 4 * Real.cos (groverAngle 4) := by
  have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hk1 : groverWinAmp 4 1 = 1 := by
    rw [groverWinAmp_succ, groverWinAmp_zero, groverNonWinAmp_zero]
    norm_num [hsqrt4]
  have hsin : Real.sin (groverAngle 4) = 1 / 2 := by
    rw [sin_groverAngle_eq (by norm_num)]
    norm_num [hsqrt4]
  have hcos : Real.cos (groverAngle 4) = Real.sqrt 3 / 2 := by
    rw [cos_groverAngle_eq (by norm_num)]
    norm_num [hsqrt4]
  rw [hk1, hsin, hcos]
  intro heq
  have hsqrt3 : Real.sqrt 3 = 1 := by linarith
  have hsq : Real.sqrt 3 ^ 2 = 1 ^ 2 := congrArg (· ^ 2) hsqrt3
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hsq
  norm_num at hsq

/-- Repaired intermediate identity for `main.tex:979`: for every `N ≥ 2`,
`k_1 = ((N - 2)/N) sin θ + (2 √(N - 1) / N) cos θ = cos(2θ) sin θ + sin(2θ) cos θ`,
which matches `main.tex:990` and yields `k_1 = sin(3θ)` (`main.tex:1005`). -/
theorem appendix_k1_intermediate_repaired {N : ℕ} (hN : 2 ≤ N) :
    groverWinAmp N 1 =
      ((N : ℝ) - 2) / N * Real.sin (groverAngle N) +
        (2 * Real.sqrt ((N : ℝ) - 1)) / N * Real.cos (groverAngle N) := by
  have hN1 : 1 ≤ N := by omega
  have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hNpos : (0 : ℝ) < N := by positivity
  rw [groverWinAmp_succ, groverWinAmp_zero, groverNonWinAmp_zero,
    sin_groverAngle_eq hN1, cos_groverAngle_eq hN1]
  field_simp [hNpos.ne', (Real.sqrt_pos.mpr hNpos).ne']
  rw [Real.sq_sqrt hNm1.le]

end Papers.arxiv_2506_03771
