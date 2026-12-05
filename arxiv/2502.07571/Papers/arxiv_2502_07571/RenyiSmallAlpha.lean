module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, Tzu-Chieh Wei, "Estimation
   of Nonlinear Physical Quantities By Measuring Ancillas", arXiv:2502.07571v1,
   https://arxiv.org/abs/2502.07571v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Bell
public import Papers.arxiv_2502_07571.RenyiEntropy

import CslibFrontier.Computability.Circuit.Quantum.GateMatrix

/-!
# Rényi Entropy Estimation for `0 < α < 1` and Purification Circuit (Section 3.3)

This module formalizes Section 3.3 (`main.tex:422-462`) of arXiv:2502.07571 unconditionally under
standard Lean axioms:

1. **Ancilla-measurement protocol on the maximally mixed state (`main.tex:424-433`)**:
   `renyi_lt_one_exact_ancillaProb` (Eq. `eqn: 81`, `main.tex:430`) and `renyi_lt_one_protocol`.
2. **Explicit `2m`-qubit Hadamard+CNOT purification circuit (`main.tex:435-443`)**:
   `splitTwoEquiv`, `maxEntangledCircuit` (using `Cslib.Quantum.Gate.hadamard` and
   `Cslib.Quantum.Gate.cnot`), `maxEntangledCircuit_length`, `maxEntangledCircuit_run_zero`
   (preparing `Cslib.Quantum.maxEntangled`), and `partialTraceLeft_pureState_maxEntangled`.
3. **Purification-based expectation estimation (`main.tex:443-460`)**:
   `rall_expectation_identity` and `renyi_lt_one_purification_protocol`.

## Main results

- `Papers.«arxiv-2502.07571».renyi_lt_one_exact_ancillaProb`
- `Papers.«arxiv-2502.07571».renyi_lt_one_protocol`
- `Papers.«arxiv-2502.07571».maxEntangledCircuit`
- `Papers.«arxiv-2502.07571».maxEntangledCircuit_length`
- `Papers.«arxiv-2502.07571».maxEntangledCircuit_run_zero`
- `Papers.«arxiv-2502.07571».partialTraceLeft_pureState_maxEntangled`
- `Papers.«arxiv-2502.07571».rall_expectation_identity`
- `Papers.«arxiv-2502.07571».renyi_lt_one_purification_protocol`
-/

public section

noncomputable section

namespace Papers.arxiv_2502_07571

open Matrix Finset Cslib.Quantum
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator InnerProductSpace

/-! ### Part 1: Ancilla Measurement on the Maximally Mixed State (`main.tex:424-433`) -/

private theorem posSemidef_ofReal_smul_small {n : Type*}
    {A : Matrix n n ℂ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • A).PosSemidef := by
  have heq : (c : ℂ) • A = c • A := by ext i j; simp [Complex.real_smul]
  rw [heq]
  exact hA.smul hc

/-- Ancilla index type for the Section 3.3 `0 < α < 1` QSVT block encodings. -/
abbrev RenyiSmallAlphaAncilla : Type := Bool × (Bool × (Bool × (Bool × Bool)))

/-- Distinguished zero ancilla index in `RenyiSmallAlphaAncilla`. -/
abbrev renyiSmallAlphaZero : RenyiSmallAlphaAncilla :=
  (false, (false, (false, (false, false))))

private theorem renyi_lt_one_trace_eq {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) {α : ℝ} (hα0 : 0 < α) :
    let B : Matrix n n ℂ := ((2 : ℝ)⁻¹ : ℂ) • (((Real.pi / 4 : ℝ) : ℂ) • ρ) ^ (α / 2)
    (B * maxMixedState n * Bᴴ).trace.re =
      (Real.pi ^ α / ((4 : ℝ) ^ (α + 1) * (Fintype.card n : ℝ))) *
        RCLike.re (ρ ^ α).trace := by
  intro B
  have hpi4 : 0 < Real.pi / 4 := by positivity
  have hA_psd : (((Real.pi / 4 : ℝ) : ℂ) • ρ).PosSemidef :=
    posSemidef_ofReal_smul_small hρ.posSemidef hpi4.le
  have hB_herm : B.IsHermitian := by
    dsimp only [B]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (rpow_isHermitian hA_psd _).eq]; simp
  rw [hB_herm.eq]
  have hB_eq : B = ((((2 : ℝ)⁻¹ * (Real.pi / 4) ^ (α / 2) : ℝ) : ℂ) • ρ ^ (α / 2)) := by
    dsimp only [B]
    rw [smul_rpow_eq hρ.posSemidef hpi4 (α / 2), smul_smul]
    congr 1; push_cast; rfl
  have hsq : ρ ^ (α / 2) * ρ ^ (α / 2) = ρ ^ α := by
    rw [CFC.rpow_eq_cfc_real hρ.posSemidef.nonneg, CFC.rpow_eq_cfc_real hρ.posSemidef.nonneg]
    refine eq_of_mulVec_eigenvectorBasis_eq hρ.posSemidef.isHermitian fun i ↦ ?_
    rw [← Matrix.mulVec_mulVec, cfc_mulVec_eigenvector, Matrix.mulVec_smul,
      cfc_mulVec_eigenvector, cfc_mulVec_eigenvector, smul_smul]
    congr 1
    have hi := isDensityMatrix_eigenvalues_nonneg hρ i
    rcases hi.eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (by linarith), Real.zero_rpow hα0.ne']; simp
    · rw [← Complex.ofReal_mul, ← Real.rpow_add hpos, add_halves]
  have hmm : maxMixedState n = (((Fintype.card n : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
    rw [maxMixedState_eq_smul_one]; congr 1; push_cast; rfl
  rw [hB_eq, hmm, Matrix.smul_mul, Matrix.mul_smul (ρ ^ (α / 2)), Matrix.mul_one,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, hsq, smul_smul, smul_smul,
    Matrix.trace_smul, smul_eq_mul]
  have hscal : (((2 : ℝ)⁻¹ * (Real.pi / 4) ^ (α / 2) : ℝ) : ℂ) *
      ((((Fintype.card n : ℝ)⁻¹ : ℝ) : ℂ)) *
      (((2 : ℝ)⁻¹ * (Real.pi / 4) ^ (α / 2) : ℝ) : ℂ) =
      ((Real.pi ^ α / ((4 : ℝ) ^ (α + 1) * (Fintype.card n : ℝ)) : ℝ) : ℂ) := by
    have hr : ((2 : ℝ)⁻¹ * (Real.pi / 4) ^ (α / 2)) *
        (Fintype.card n : ℝ)⁻¹ * ((2 : ℝ)⁻¹ * (Real.pi / 4) ^ (α / 2)) =
        Real.pi ^ α / ((4 : ℝ) ^ (α + 1) * (Fintype.card n : ℝ)) := by
      have h1 : (Real.pi / 4) ^ (α / 2) * (Real.pi / 4) ^ (α / 2) =
          Real.pi ^ α / (4 : ℝ) ^ α := by
        rw [← Real.rpow_add hpi4, add_halves, Real.div_rpow Real.pi_pos.le (by norm_num)]
      have h4 : (4 : ℝ) ^ (α + 1) = (4 : ℝ) ^ α * 4 := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 4), Real.rpow_one]
      have hcard : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      calc
        ((2 : ℝ)⁻¹ * (Real.pi / 4) ^ (α / 2)) *
            (Fintype.card n : ℝ)⁻¹ * ((2 : ℝ)⁻¹ * (Real.pi / 4) ^ (α / 2))
            = (4 : ℝ)⁻¹ * (Fintype.card n : ℝ)⁻¹ *
                ((Real.pi / 4) ^ (α / 2) * (Real.pi / 4) ^ (α / 2)) := by ring
        _ = (4 : ℝ)⁻¹ * (Fintype.card n : ℝ)⁻¹ * (Real.pi ^ α / (4 : ℝ) ^ α) := by rw [h1]
        _ = Real.pi ^ α / ((4 : ℝ) ^ (α + 1) * (Fintype.card n : ℝ)) := by
          rw [h4]; field_simp [hcard, (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) α).ne']
    exact_mod_cast hr
  rw [hscal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; rfl

/-- **Section 3.3 exact ancilla measurement probability (Eq. `eqn: 81`, `main.tex:430`)**:
applying an exact block encoding `U` of `(1 / 2) • ((π / 4) • ρ) ^ (α / 2)` to
`|a₀⟩⟨a₀| ⊗ (I / d)` gives `p_0 = (π ^ α / (4 ^ (α + 1) * d)) * Tr(ρ ^ α)`. -/
theorem renyi_lt_one_exact_ancillaProb {a n : Type*} [Fintype a] [DecidableEq a]
    [Fintype n] [DecidableEq n] [Nonempty n] {a₀ : a} {U : Matrix (a × n) (a × n) ℂ}
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ)
    {α : ℝ} (hα0 : 0 < α)
    (hU : IsExactBlockEncoding a₀ U
      (((2 : ℝ)⁻¹ : ℂ) • (((Real.pi / 4 : ℝ) : ℂ) • ρ) ^ (α / 2))) :
    ancillaZeroProb a₀ U (maxMixedState n) =
      (Real.pi ^ α / ((4 : ℝ) ^ (α + 1) * (Fintype.card n : ℝ))) *
        RCLike.re (ρ ^ α).trace := by
  rw [ancillaZeroProb_eq_re_trace_mul_conjTranspose hU (maxMixedState n)]
  exact renyi_lt_one_trace_eq hρ hα0

/-- **Section 3.3 End-to-End Ancilla-Measurement Protocol for `0 < α < 1` (`main.tex:424-433`)**:
chaining `lemma_logU` and `lemma_positive` (`α / 2`) yields a `δ`-approximated block encoding `U`
of `(1 / 2) • ((π / 4) • ρ) ^ (α / 2)` whose ancilla measurement probability on
`|a₀⟩⟨a₀| ⊗ maxMixedState n` lies within `2 δ` of
`target = (π ^ α / (4 ^ (α + 1) * card n)) * Tr(ρ ^ α)` (total error `≤ 3 δ` after `m`-shot
Hoeffding estimation), yielding a Rényi entropy estimate with error `≤ 6 δ / (|1 - α| · target)`
whenever `3 δ ≤ target / 2`. -/
theorem renyi_lt_one_protocol {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ)
    {ρ_min : ℝ} (hmin0 : 0 < ρ_min)
    (hmin : ∀ i : n, ρ_min ≤ hρ.posSemidef.isHermitian.eigenvalues i)
    {α δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    let scale : ℝ := Real.pi ^ α / ((4 : ℝ) ^ (α + 1) * (Fintype.card n : ℝ))
    let target : ℝ := scale * RCLike.re (ρ ^ α).trace
    ∃ (U : Matrix (RenyiSmallAlphaAncilla × n) (RenyiSmallAlphaAncilla × n) ℂ)
      (hU : IsApproxBlockEncoding renyiSmallAlphaZero δ U
        (((2 : ℝ)⁻¹ : ℂ) • (((Real.pi / 4 : ℝ) : ℂ) • ρ) ^ (α / 2))),
      |ancillaZeroProb renyiSmallAlphaZero U (maxMixedState n) - target| ≤ 2 * δ ∧
      (∀ (m : ℕ), 0 < m →
        ((Cslib.Probability.PMF.pi fun _ : Fin m ↦
            ancillaOutcomePMF renyiSmallAlphaZero hU.mem_unitaryGroup
              (isDensityMatrix_maxMixedState n)).toOuterMeasure
          {ω | δ ≤ |(∑ j : Fin m, if ω j = renyiSmallAlphaZero then (1 : ℝ) else 0) / (m : ℝ) -
            ancillaZeroProb renyiSmallAlphaZero U (maxMixedState n)|}).toReal ≤
          2 * Real.exp (-2 * (m : ℝ) * δ ^ 2)) ∧
      (∀ pHat : ℝ, |pHat - ancillaZeroProb renyiSmallAlphaZero U (maxMixedState n)| ≤ δ →
        3 * δ ≤ target / 2 →
        |(1 - α)⁻¹ * (Real.log pHat - Real.log scale) - renyiEntropy α ρ| ≤
          6 * δ / (|1 - α| * target)) := by
  intro scale target
  obtain ⟨hA_herm, hA_psd, _, hκ_ge1, hA_spec⟩ := pi_div_four_smul_spec hρ hmin0 hmin
  let A : Matrix n n ℂ := ((Real.pi / 4 : ℝ) : ℂ) • ρ
  let κ : ℝ := 4 / (Real.pi * ρ_min)
  have hκ_pos : 0 < κ := by linarith
  let Δ : ℝ := δ / (2 * κ)
  have hΔ0 : 0 < Δ := by positivity
  have hΔ1 : Δ ≤ 1 / 2 := (div_le_self hδ0.le (by linarith : (1 : ℝ) ≤ 2 * κ)).trans hδ1
  obtain ⟨φ₁, hU₁⟩ := lemma_logU hρ hΔ0 hΔ1
  obtain ⟨φ₂, hU₂⟩ :=
    lemma_positive (by linarith : 0 < α / 2) (by linarith : α / 2 < 1)
      hκ_ge1 hδ0 hδ1 le_rfl hU₁ hA_herm hA_spec
  let B := ((2 : ℝ)⁻¹ : ℂ) • A ^ (α / 2)
  have hB_norm : ‖B‖ ≤ 1 := by
    dsimp only [B]
    have hnorm2 : ‖((2 : ℝ)⁻¹ : ℂ)‖ = (2 : ℝ)⁻¹ := by simp
    rw [norm_smul, hnorm2, CFC.rpow_eq_cfc_real hA_psd.nonneg]
    have hc_le : ‖cfc (fun x : ℝ ↦ x ^ (α / 2)) A‖ ≤ 1 := by
      refine norm_cfc_le hA_herm _ zero_le_one fun i ↦ ?_
      have hlo := (loewner_Icc_iff_eigenvalues hA_herm (a := κ⁻¹) (b := 1)).mp
        ⟨hA_spec.1, by simpa only [Complex.ofReal_one, one_smul] using hA_spec.2⟩ i
      rw [abs_of_nonneg (Real.rpow_nonneg ((inv_pos.mpr hκ_pos).le.trans hlo.1) _)]
      exact Real.rpow_le_one ((inv_pos.mpr hκ_pos).le.trans hlo.1) hlo.2 (by linarith)
    linarith
  let U_log1 := qsvtRealUnitary false
    (sinBlockEncoding (NormedSpace.exp (((-Complex.I) * ((1 / 2 : ℝ) : ℂ)) • ρ) ^ 3)) φ₁
  let U := qsvtRealUnitary (false, (false, false)) U_log1 φ₂
  have hpert : |ancillaZeroProb renyiSmallAlphaZero U (maxMixedState n) - target| ≤ 2 * δ := by
    have h := abs_ancillaZeroProb_sub_le hU₂ hB_norm (isDensityMatrix_maxMixedState n)
    rwa [renyi_lt_one_trace_eq hρ hα0] at h
  refine ⟨U, hU₂, hpert, ?_, ?_⟩
  · intro m hm
    exact hoeffding_ancillaOutcomePMF renyiSmallAlphaZero hU₂.mem_unitaryGroup
      (isDensityMatrix_maxMixedState n) hm hδ0.le
  · intro pHat hpHat hguard
    have htot : |pHat - target| ≤ 3 * δ := by
      have htri : pHat - target =
          (pHat - ancillaZeroProb renyiSmallAlphaZero U (maxMixedState n)) +
          (ancillaZeroProb renyiSmallAlphaZero U (maxMixedState n) - target) := by ring
      rw [htri]
      exact (abs_add_le _ _).trans (by linarith)
    have hscale_pos : 0 < scale := by
      dsimp only [scale]
      have hcard : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
      exact div_pos (Real.rpow_pos_of_pos Real.pi_pos _)
        (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hcard)
    have htarget_pos : 0 < target := mul_pos hscale_pos (re_trace_rpow_pos hρ α)
    have hlog := (abs_log_sub_log_le_two_mul_div htarget_pos htot hguard).2
    have h1α : 0 < |1 - α| := abs_pos.mpr (by linarith)
    have hshift := renyiEntropy_log_scale_shift hρ (α := α) hscale_pos
    have hdiff : (1 - α)⁻¹ * (Real.log pHat - Real.log scale) - renyiEntropy α ρ =
        (1 - α)⁻¹ * (Real.log pHat - Real.log target) := by
      have : renyiEntropy α ρ = (1 - α)⁻¹ * Real.log target - (1 - α)⁻¹ * Real.log scale := by
        dsimp only [target]; linarith [hshift]
      rw [this]; ring
    rw [hdiff, abs_mul, abs_inv]
    calc
      |1 - α|⁻¹ * |Real.log pHat - Real.log target|
          ≤ |1 - α|⁻¹ * (2 * (3 * δ) / target) :=
        mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr h1α.le)
      _ = 6 * δ / (|1 - α| * target) := by ring

/-! ### Part 2: Explicit `2m`-Qubit Purification Circuit (`main.tex:435-445`) -/

/-- Canonical splitting of `2 * m` qubit indices into the first `m` qubits and the last `m`
qubits. -/
def splitTwoEquiv (m : ℕ) : (Fin (2 * m) → Bool) ≃ (Fin m → Bool) × (Fin m → Bool) where
  toFun x := (fun i ↦ x ⟨i.1, by omega⟩, fun i ↦ x ⟨m + i.1, by omega⟩)
  invFun p j :=
    if h : j.1 < m then p.1 ⟨j.1, h⟩ else p.2 ⟨j.1 - m, by omega⟩
  left_inv x := by
    funext j
    by_cases h : j.1 < m
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp only; omega
  right_inv p := by
    ext i <;> simp

private def hadamardWires (m : ℕ) (i : Fin m) : Fin 1 ↪ Fin (2 * m) :=
  ⟨fun _ ↦ ⟨i.1, by omega⟩, fun a b _ ↦ Subsingleton.elim a b⟩

private def hadamardPlaced (m : ℕ) (i : Fin m) : PlacedGate (2 * m) :=
  PlacedGate.mk 1 Gate.hadamard (hadamardWires m i)

private def cnotWires (m : ℕ) (i : Fin m) : Fin 2 ↪ Fin (2 * m) :=
  ⟨fun a ↦ if a.1 = 0 then ⟨i.1, by omega⟩ else ⟨m + i.1, by omega⟩, by
    intro a b h
    fin_cases a <;> fin_cases b
    · rfl
    · simp only [↓reduceIte, one_ne_zero] at h
      have hv := congrArg Fin.val h
      dsimp only at hv
      have hi := i.2
      omega
    · simp only [↓reduceIte, one_ne_zero] at h
      have hv := congrArg Fin.val h
      dsimp only at hv
      have hi := i.2
      omega
    · rfl⟩

private def cnotPlaced (m : ℕ) (i : Fin m) : PlacedGate (2 * m) :=
  PlacedGate.mk 2 Gate.cnot (cnotWires m i)

/-- Explicit `2m`-qubit Hadamard + CNOT purification circuit (`main.tex:435-443`): `m` Hadamard
gates on the first `m` qubits followed by `m` CNOT gates pairing wire `i` with wire `m + i`. -/
def maxEntangledCircuit (m : ℕ) : Cslib.Quantum.Circuit (2 * m) :=
  (List.finRange m).map (hadamardPlaced m) ++ (List.finRange m).map (cnotPlaced m)

/-- The purification circuit `maxEntangledCircuit m` has exactly `2 * m` gates (`m` Hadamard gates
and `m` CNOT gates, where `m = log₂ d` for `d = 2 ^ m`). -/
theorem maxEntangledCircuit_length (m : ℕ) : (maxEntangledCircuit m).length = 2 * m := by
  simp [maxEntangledCircuit]; omega

private theorem hadamardPlaced_eval_apply (m : ℕ) (i : Fin m) (ψ : Qubits (2 * m))
    (y : Fin (2 * m) → Bool) :
    let w : Fin (2 * m) := ⟨i.1, by omega⟩
    ((hadamardPlaced m i).eval ψ).ofLp y =
      (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) *
        (ψ.ofLp (Function.update y w false) +
          (if y w then (-1 : ℂ) else 1) * ψ.ofLp (Function.update y w true)) := by
  intro w
  rw [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  have hmem : ∀ z : Fin (2 * m) → Bool,
      ((hadamardPlaced m i).matrix : Matrix _ _ ℂ) y z * ψ.ofLp z =
        if z = Function.update y w false ∨ z = Function.update y w true then
          ((hadamardPlaced m i).matrix : Matrix _ _ ℂ) y z * ψ.ofLp z
        else 0 := by
    intro z
    split_ifs with hz
    · rfl
    · rw [hadamardPlaced, PlacedGate.matrix_apply]
      have hdiff : ¬(∀ j : Fin (2 * m), (¬∃ k : Fin 1, hadamardWires m i k = j) →
          y j = z j) := by
        intro hall
        apply hz
        cases hzw : z w
        · left; funext j
          by_cases hj : j = w
          · subst hj; simp [hzw]
          · rw [Function.update_of_ne hj]
            exact (hall j (by rintro ⟨k, hk⟩; exact hj hk.symm)).symm
        · right; funext j
          by_cases hj : j = w
          · subst hj; simp [hzw]
          · rw [Function.update_of_ne hj]
            exact (hall j (by rintro ⟨k, hk⟩; exact hj hk.symm)).symm
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdiff, zero_mul]
  have hsum : ∑ z : Fin (2 * m) → Bool,
        ((hadamardPlaced m i).matrix : Matrix _ _ ℂ) y z * ψ.ofLp z =
      ((hadamardPlaced m i).matrix : Matrix _ _ ℂ) y (Function.update y w false) *
          ψ.ofLp (Function.update y w false) +
        ((hadamardPlaced m i).matrix : Matrix _ _ ℂ) y (Function.update y w true) *
          ψ.ofLp (Function.update y w true) := by
    have hne : Function.update y w false ≠ Function.update y w true := by
      intro heq
      have := congrFun heq w
      simp at this
    rw [← Finset.sum_subset (Finset.subset_univ
      {Function.update y w false, Function.update y w true})]
    · rw [Finset.sum_pair hne]
    · intro z _ hz
      rw [hmem z]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      simp [hz.1, hz.2]
  rw [hsum]
  have hent : ∀ b : Bool,
      ((hadamardPlaced m i).matrix : Matrix _ _ ℂ) y (Function.update y w b) =
        (if y w && b then (-1 : ℂ) else 1) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) := by
    intro b
    rw [hadamardPlaced, PlacedGate.matrix_apply]
    have hag : ∀ j : Fin (2 * m), (¬∃ k : Fin 1, hadamardWires m i k = j) →
        y j = Function.update y w b j := by
      intro j hj
      have hne : j ≠ w := fun heq ↦ hj ⟨0, heq.symm⟩
      rw [Function.update_of_ne hne]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hag h]
    change (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
      (fun _ ↦ y w) (fun _ ↦ Function.update y w b w) = _
    rw [Gate.hadamard_apply, Function.update_self]
  rw [hent false, hent true]
  cases y w <;> simp <;> ring

private theorem cnotPlaced_eval_apply (m : ℕ) (i : Fin m) (ψ : Qubits (2 * m))
    (y : Fin (2 * m) → Bool) :
    let w₁ : Fin (2 * m) := ⟨i.1, by omega⟩
    let w₂ : Fin (2 * m) := ⟨m + i.1, by omega⟩
    ((cnotPlaced m i).eval ψ).ofLp y =
      ψ.ofLp (Function.update y w₂ (y w₂ ^^ y w₁)) := by
  intro w₁ w₂
  have hne12 : w₁ ≠ w₂ := by
    intro h; have := congrArg Fin.val h; dsimp only [w₁, w₂] at this; omega
  let f : (Fin (2 * m) → Bool) → Fin (2 * m) → Bool :=
    fun x ↦ Function.update x w₂ (x w₂ ^^ x w₁)
  have hf_inv : Function.Involutive f := by
    intro x; funext j
    dsimp only [f]
    by_cases hj : j = w₂
    · subst hj
      rw [Function.update_self, Function.update_self, Function.update_of_ne hne12]
      cases x w₂ <;> cases x w₁ <;> rfl
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
  refine PlacedGate.eval_apply_of_involutive (cnotPlaced m i) hf_inv ?_ ψ y
  intro x
  have hket := PlacedGate.eval_ofPerm_ket
    (Function.Involutive.toPerm (fun z : Fin 2 → Bool ↦ Function.update z 1 (z 1 ^^ z 0))
      (fun z ↦ by funext a; fin_cases a <;> simp [Function.update]))
    (cnotWires m i) x
  change (PlacedGate.mk 2 (Gate.ofPerm _) (cnotWires m i)).eval (ket x) = ket (f x)
  rw [hket]
  congr 1
  funext j
  by_cases hj : ∃ a : Fin 2, cnotWires m i a = j
  · obtain ⟨a, rfl⟩ := hj
    rw [splitEquiv_symm_apply_wire]
    have h0 : cnotWires m i 0 = w₁ := rfl
    have h1 : cnotWires m i 1 = w₂ := rfl
    fin_cases a
    · change Function.update (fun b : Fin 2 ↦ x (cnotWires m i b)) 1
          (x (cnotWires m i 1) ^^ x (cnotWires m i 0)) 0 = f x (cnotWires m i 0)
      rw [Function.update_of_ne (by decide), h0]
      dsimp only [f]
      rw [Function.update_of_ne hne12]
    · change Function.update (fun b : Fin 2 ↦ x (cnotWires m i b)) 1
          (x (cnotWires m i 1) ^^ x (cnotWires m i 0)) 1 = f x (cnotWires m i 1)
      rw [Function.update_self, h0, h1]
      dsimp only [f]
      rw [Function.update_self]
  · rw [splitEquiv_symm_apply_of_not _ _ _ j hj, splitEquiv_apply_snd]
    have hne2 : j ≠ w₂ := fun heq ↦ hj ⟨1, by simp [cnotWires, w₂, heq]⟩
    dsimp only [f]
    rw [Function.update_of_ne hne2]

/-- **Section 3.3 purification theorem (`main.tex:435-443`)**: running the `2m`-qubit circuit
`maxEntangledCircuit m` on `|0⟩^{⊗ 2m}` prepares the maximally entangled state
`Cslib.Quantum.maxEntangled (Fin m → Bool)` (amplitude `1 / √(2^m)`, correcting the paper's
`1 / dim(ρ)` typo). -/
theorem maxEntangledCircuit_run_zero (m : ℕ) (y : Fin (2 * m) → Bool) :
    ((maxEntangledCircuit m).run (fun _ ↦ false)).ofLp y =
      (Cslib.Quantum.maxEntangled (Fin m → Bool)).ofLp (splitTwoEquiv m y) := by
  rw [Circuit.run, maxEntangledCircuit, Circuit.eval_append]
  -- Part A: `k` Hadamards on wires `0 .. k-1`
  have hH_ind : ∀ (k : ℕ) (hk : k ≤ m) (z : Fin (2 * m) → Bool),
      (Circuit.eval ((List.finRange k).map fun j ↦ hadamardPlaced m ⟨j.1, by omega⟩)
        (ket fun _ ↦ false)).ofLp z =
        if ∀ j : Fin (2 * m), k ≤ j.1 → z j = false then
          ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) ^ k)
        else 0 := by
    intro k
    induction k with
    | zero =>
      intro hk z
      simp only [List.finRange_zero, List.map_nil, Circuit.eval_nil, ket_apply, Nat.zero_le,
        forall_const, pow_zero]
      by_cases hz : z = fun _ ↦ false
      · subst hz; simp
      · have hex : ∃ j, z j ≠ false := by
          by_contra hall; push Not at hall; exact hz (funext hall)
        obtain ⟨j₀, hj₀⟩ := hex
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hz),
          ite_eq_right_iff.mpr (fun h ↦ absurd (h j₀) hj₀)]
    | succ k ih =>
      intro hk z
      have hlist : (List.finRange (k + 1)).map (fun j ↦ hadamardPlaced m ⟨j.1, by omega⟩) =
          (List.finRange k).map (fun j ↦ hadamardPlaced m ⟨j.1, by omega⟩) ++
            [hadamardPlaced m ⟨k, by omega⟩] := by
        rw [List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton]
        rfl
      rw [hlist, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil,
        hadamardPlaced_eval_apply]
      let w : Fin (2 * m) := ⟨k, by omega⟩
      rw [ih (by omega) (Function.update z w false), ih (by omega) (Function.update z w true)]
      have htrue_false : ¬(∀ j : Fin (2 * m), k ≤ j.1 → Function.update z w true j = false) := by
        intro h
        have := h w le_rfl
        simp [w] at this
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h htrue_false), mul_zero, add_zero]
      have hcond : (∀ j : Fin (2 * m), k ≤ j.1 → Function.update z w false j = false) ↔
          (∀ j : Fin (2 * m), k + 1 ≤ j.1 → z j = false) := by
        constructor
        · intro h j hj
          have hne : j ≠ w := by intro heq; subst heq; dsimp only [w] at hj; omega
          simpa [Function.update_of_ne hne] using h j (by omega)
        · intro h j hj
          by_cases heq : j = w
          · subst heq; simp
          · rw [Function.update_of_ne heq]
            have hlt : k + 1 ≤ j.1 := by
              have : j.1 ≠ k := fun hval ↦ heq (Fin.ext hval)
              omega
            exact h j hlt
      by_cases hc : ∀ j : Fin (2 * m), k + 1 ≤ j.1 → z j = false
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hcond.mpr hc) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hc h), pow_succ']
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hcond.mp h) hc),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hc), mul_zero]
  have hH_full : ∀ z : Fin (2 * m) → Bool,
      (Circuit.eval ((List.finRange m).map (hadamardPlaced m)) (ket fun _ ↦ false)).ofLp z =
        if ∀ j : Fin m, z ⟨m + j.1, by omega⟩ = false then
          ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) ^ m)
        else 0 := by
    intro z
    have h := hH_ind m le_rfl z
    have hmap : (List.finRange m).map (fun j : Fin m ↦ hadamardPlaced m ⟨j.1, by omega⟩) =
        (List.finRange m).map (hadamardPlaced m) := by rfl
    rw [hmap] at h
    rw [h]
    have hiff : (∀ j : Fin (2 * m), m ≤ j.1 → z j = false) ↔
        (∀ j : Fin m, z ⟨m + j.1, by omega⟩ = false) := by
      constructor
      · intro h1 j
        exact h1 ⟨m + j.1, by omega⟩ (by dsimp only; omega)
      · intro h2 j hj
        have h3 := h2 ⟨j.1 - m, by omega⟩
        have hfin : (⟨m + (j.1 - m), by omega⟩ : Fin (2 * m)) = j := by
          apply Fin.ext; dsimp only; omega
        rwa [hfin] at h3
    simp only [hiff]
  -- Part B: `k` CNOTs on pairs `(j, m + j)` for `j < k`
  let ψH := Circuit.eval ((List.finRange m).map (hadamardPlaced m)) (ket fun _ ↦ false)
  have hxor_false : ∀ a b : Bool, ((a ^^ b) = false) ↔ a = b := by decide
  have hC_ind : ∀ (k : ℕ) (hk : k ≤ m) (z : Fin (2 * m) → Bool),
      (Circuit.eval ((List.finRange k).map fun j ↦ cnotPlaced m ⟨j.1, by omega⟩) ψH).ofLp z =
        if (∀ j : Fin m, j.1 < k → z ⟨m + j.1, by omega⟩ = z ⟨j.1, by omega⟩) ∧
           (∀ j : Fin m, k ≤ j.1 → z ⟨m + j.1, by omega⟩ = false) then
          ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) ^ m)
        else 0 := by
    intro k
    induction k with
    | zero =>
      intro hk z
      have htriv : ((∀ j : Fin m, j.1 < 0 → z ⟨m + j.1, by omega⟩ = z ⟨j.1, by omega⟩) ∧
          (∀ j : Fin m, 0 ≤ j.1 → z ⟨m + j.1, by omega⟩ = false)) ↔
          (∀ j : Fin m, z ⟨m + j.1, by omega⟩ = false) := by simp
      simp only [List.finRange_zero, List.map_nil, Circuit.eval_nil, htriv]
      exact hH_full z
    | succ k ih =>
      intro hk z
      have hlist : (List.finRange (k + 1)).map (fun j ↦ cnotPlaced m ⟨j.1, by omega⟩) =
          (List.finRange k).map (fun j ↦ cnotPlaced m ⟨j.1, by omega⟩) ++
            [cnotPlaced m ⟨k, by omega⟩] := by
        rw [List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton]
        rfl
      rw [hlist, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil, cnotPlaced_eval_apply,
        ih (by omega)]
      let w₁ : Fin (2 * m) := ⟨k, by omega⟩
      let w₂ : Fin (2 * m) := ⟨m + k, by omega⟩
      have hiff :
          ((∀ j : Fin m, j.1 < k →
              Function.update z w₂ (z w₂ ^^ z w₁) ⟨m + j.1, by omega⟩ =
              Function.update z w₂ (z w₂ ^^ z w₁) ⟨j.1, by omega⟩) ∧
           (∀ j : Fin m, k ≤ j.1 →
              Function.update z w₂ (z w₂ ^^ z w₁) ⟨m + j.1, by omega⟩ = false)) ↔
          ((∀ j : Fin m, j.1 < k + 1 → z ⟨m + j.1, by omega⟩ = z ⟨j.1, by omega⟩) ∧
           (∀ j : Fin m, k + 1 ≤ j.1 → z ⟨m + j.1, by omega⟩ = false)) := by
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | hjeq
            · have hne_r : (⟨m + j.1, by omega⟩ : Fin (2 * m)) ≠ w₂ := by
                intro h; have := congrArg Fin.val h; dsimp only [w₂] at this; omega
              have hne_l : (⟨j.1, by omega⟩ : Fin (2 * m)) ≠ w₂ := by
                intro h; have := congrArg Fin.val h; dsimp only [w₂] at this; omega
              have hj1 := h1 j hlt
              rwa [Function.update_of_ne hne_r, Function.update_of_ne hne_l] at hj1
            · have hk2 := h2 j (by omega)
              have hfin : (⟨m + j.1, by omega⟩ : Fin (2 * m)) = w₂ :=
                Fin.ext (by dsimp only [w₂]; omega)
              have hfin1 : (⟨j.1, by omega⟩ : Fin (2 * m)) = w₁ :=
                Fin.ext (by dsimp only [w₁]; omega)
              rw [hfin, Function.update_self] at hk2
              rw [hfin, hfin1]
              exact (hxor_false _ _).mp hk2
          · have hne_r : (⟨m + j.1, by omega⟩ : Fin (2 * m)) ≠ w₂ := by
              intro h; have := congrArg Fin.val h; dsimp only [w₂] at this; omega
            have hj2 := h2 j (by omega)
            rwa [Function.update_of_ne hne_r] at hj2
        · rintro ⟨h1, h2⟩
          refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
          · have hne_r : (⟨m + j.1, by omega⟩ : Fin (2 * m)) ≠ w₂ := by
              intro h; have := congrArg Fin.val h; dsimp only [w₂] at this; omega
            have hne_l : (⟨j.1, by omega⟩ : Fin (2 * m)) ≠ w₂ := by
              intro h; have := congrArg Fin.val h; dsimp only [w₂] at this; omega
            rw [Function.update_of_ne hne_r, Function.update_of_ne hne_l]
            exact h1 j (by omega)
          · rcases eq_or_lt_of_le hj with hjeq | hgt
            · have hfin : (⟨m + j.1, by omega⟩ : Fin (2 * m)) = w₂ :=
                Fin.ext (by dsimp only [w₂]; omega)
              have hfin1 : (⟨j.1, by omega⟩ : Fin (2 * m)) = w₁ :=
                Fin.ext (by dsimp only [w₁]; omega)
              rw [hfin, Function.update_self]
              have heq := h1 j (by omega)
              rw [hfin, hfin1] at heq
              exact (hxor_false _ _).mpr heq
            · have hne_r : (⟨m + j.1, by omega⟩ : Fin (2 * m)) ≠ w₂ := by
                intro h; have := congrArg Fin.val h; dsimp only [w₂] at this; omega
              rw [Function.update_of_ne hne_r]
              exact h2 j hgt
      dsimp only [w₁, w₂] at hiff
      simp only [hiff]
  have hC_full := hC_ind m le_rfl y
  have hmapC : (List.finRange m).map (fun j : Fin m ↦ cnotPlaced m ⟨j.1, by omega⟩) =
      (List.finRange m).map (cnotPlaced m) := by rfl
  rw [hmapC] at hC_full
  rw [hC_full, Cslib.Quantum.maxEntangled_apply]
  have hcond_eq : ((∀ j : Fin m, j.1 < m → y ⟨m + j.1, by omega⟩ = y ⟨j.1, by omega⟩) ∧
      (∀ j : Fin m, m ≤ j.1 → y ⟨m + j.1, by omega⟩ = false)) ↔
      (splitTwoEquiv m y).1 = (splitTwoEquiv m y).2 := by
    constructor
    · rintro ⟨h1, _⟩
      funext j
      exact (h1 j j.2).symm
    · intro heq
      refine ⟨fun j _ ↦ (congrFun heq j).symm, fun j hj ↦ absurd j.2 (not_lt.mpr hj)⟩
  have hamp : ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) ^ m) =
      (((Real.sqrt (Fintype.card (Fin m → Bool)) : ℝ)⁻¹ : ℝ) : ℂ) := by
    have hr : ((Real.sqrt 2 : ℝ)⁻¹) ^ m = (Real.sqrt (Fintype.card (Fin m → Bool)))⁻¹ := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      rw [inv_pow, inv_pow, inv_pow, ← pow_mul, mul_comm m 2, pow_mul,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 ^ m)]
    exact_mod_cast hr
  simp only [hcond_eq, hamp]

/-- Tracing out the first register of the maximally entangled pure state `|Φ_ι⟩⟨Φ_ι|` yields the
maximally mixed state `I / |ι|` (`main.tex:443`). -/
theorem partialTraceLeft_pureState_maxEntangled {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Cslib.Quantum.partialTraceLeft (Cslib.Quantum.pureState (Cslib.Quantum.maxEntangled ι)) =
      maxMixedState ι := by
  ext i j
  rw [Cslib.Quantum.partialTraceLeft_apply, maxMixedState_eq_smul_one, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  have hterm : ∀ k : ι,
      Cslib.Quantum.pureState (Cslib.Quantum.maxEntangled ι) (k, i) (k, j) =
        if k = i ∧ k = j then ((Fintype.card ι : ℂ)⁻¹) else 0 := by
    intro k
    rw [Cslib.Quantum.pureState_apply, Cslib.Quantum.maxEntangled_apply,
      Cslib.Quantum.maxEntangled_apply]
    by_cases hki : k = i
    · subst hki
      by_cases hkj : k = j
      · subst hkj
        simp only [↓reduceIte, and_self, Complex.star_def, Complex.conj_ofReal]
        have hr : (Real.sqrt (Fintype.card ι))⁻¹ * (Real.sqrt (Fintype.card ι))⁻¹ =
            (Fintype.card ι : ℝ)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
        rw [← Complex.ofReal_mul, hr, Complex.ofReal_inv, Complex.ofReal_natCast]
      · simp [hkj]
    · simp [hki]
  simp_rw [hterm]
  by_cases hij : i = j
  · subst hij
    simp only [and_self, ↓reduceIte, mul_one, Finset.sum_ite_eq', Finset.mem_univ]
  · simp only [hij, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    exact ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd (h1.symm.trans h2) hij

/-! ### Part 3: Purification-Based Expectation Protocol (`main.tex:443-460`) -/

/-- **Section 3.3 Rall2020 expectation identity (`main.tex:444`)**: for any matrix `B` on `n`, the
expectation value of `I ⊗ B` on the maximally entangled purification `|Φ_n⟩` equals
`Tr(B · (I / d))`. When `B = (1 / 2) • ((π / 4) • ρ) ^ α`, its real part equals
`(π ^ α / (2 · 4 ^ α · d)) * Tr(ρ ^ α)`. -/
theorem rall_expectation_identity {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) (α : ℝ) :
    let B : Matrix n n ℂ := ((2 : ℝ)⁻¹ : ℂ) • (((Real.pi / 4 : ℝ) : ℂ) • ρ) ^ α
    (star (Cslib.Quantum.maxEntangled n).ofLp ⬝ᵥ
        (((1 : Matrix n n ℂ) ⊗ₖ B) *ᵥ (Cslib.Quantum.maxEntangled n).ofLp)) =
      (B * maxMixedState n).trace ∧
    RCLike.re (B * maxMixedState n).trace =
      (Real.pi ^ α / (2 * (4 : ℝ) ^ α * (Fintype.card n : ℝ))) * RCLike.re (ρ ^ α).trace := by
  intro B
  constructor
  · rw [Cslib.Quantum.star_maxEntangled_dotProduct_kronecker_mulVec_eq_trace,
      Matrix.transpose_one, Matrix.one_mul, div_eq_inv_mul]
    conv_rhs =>
      rw [maxMixedState_eq_smul_one, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
        smul_eq_mul]
  · have hpi4 : 0 < Real.pi / 4 := by positivity
    dsimp only [B]
    rw [smul_rpow_eq hρ.posSemidef hpi4 α, smul_smul, maxMixedState_eq_smul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, Matrix.trace_smul, smul_eq_mul]
    have hscal : (((2 : ℝ)⁻¹ : ℂ) * ((Real.pi / 4) ^ α : ℝ)) * ((Fintype.card n : ℂ)⁻¹) =
        ((Real.pi ^ α / (2 * (4 : ℝ) ^ α * (Fintype.card n : ℝ)) : ℝ) : ℂ) := by
      have hr : (2 : ℝ)⁻¹ * (Real.pi / 4) ^ α * (Fintype.card n : ℝ)⁻¹ =
          Real.pi ^ α / (2 * (4 : ℝ) ^ α * (Fintype.card n : ℝ)) := by
        rw [Real.div_rpow Real.pi_pos.le (by norm_num)]
        have hcardR : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        field_simp [hcardR, (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) α).ne']
      have hC := congrArg (Complex.ofReal) hr
      simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat,
        Complex.ofReal_natCast] using hC
    rw [hscal]
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]

/-- **Section 3.3 Purification-based estimation theorem for `0 < α < 1` (`main.tex:435-460`)**:
chaining `lemma_logU` and `lemma_positive` (with exponent `α ∈ (0, 1)`) yields a `δ`-approximated
block encoding `U` of `B = (1 / 2) • ((π / 4) • ρ) ^ α`; the expectation of `I ⊗ blockExtract a₀ U`
on `|Φ_n⟩` lies within `δ` of `target = (π ^ α / (2 · 4 ^ α · d)) * Tr(ρ ^ α)` (so an
expectation readout of error `δ` gives total error `≤ 2 δ`, matching `main.tex:445`, and Rényi
entropy error `≤ 4 δ / (|1 - α| · target)` whenever `2 δ ≤ target / 2`). -/
theorem renyi_lt_one_purification_protocol {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ)
    {ρ_min : ℝ} (hmin0 : 0 < ρ_min)
    (hmin : ∀ i : n, ρ_min ≤ hρ.posSemidef.isHermitian.eigenvalues i)
    {α δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    let scale : ℝ := Real.pi ^ α / (2 * (4 : ℝ) ^ α * (Fintype.card n : ℝ))
    let target : ℝ := scale * RCLike.re (ρ ^ α).trace
    ∃ U : Matrix (RenyiSmallAlphaAncilla × n) (RenyiSmallAlphaAncilla × n) ℂ,
      IsApproxBlockEncoding renyiSmallAlphaZero δ U
        (((2 : ℝ)⁻¹ : ℂ) • (((Real.pi / 4 : ℝ) : ℂ) • ρ) ^ α) ∧
      |RCLike.re (star (Cslib.Quantum.maxEntangled n).ofLp ⬝ᵥ
          (((1 : Matrix n n ℂ) ⊗ₖ blockExtract renyiSmallAlphaZero U) *ᵥ
            (Cslib.Quantum.maxEntangled n).ofLp)) - target| ≤ δ ∧
      (∀ eHat : ℝ,
        |eHat - RCLike.re (star (Cslib.Quantum.maxEntangled n).ofLp ⬝ᵥ
          (((1 : Matrix n n ℂ) ⊗ₖ blockExtract renyiSmallAlphaZero U) *ᵥ
            (Cslib.Quantum.maxEntangled n).ofLp))| ≤ δ →
        2 * δ ≤ target / 2 →
        |(1 - α)⁻¹ * (Real.log eHat - Real.log scale) - renyiEntropy α ρ| ≤
          4 * δ / (|1 - α| * target)) := by
  intro scale target
  obtain ⟨hA_herm, _, _, hκ_ge1, hA_spec⟩ := pi_div_four_smul_spec hρ hmin0 hmin
  let A : Matrix n n ℂ := ((Real.pi / 4 : ℝ) : ℂ) • ρ
  let κ : ℝ := 4 / (Real.pi * ρ_min)
  have hκ_pos : 0 < κ := by linarith
  let Δ : ℝ := δ / (2 * κ)
  have hΔ0 : 0 < Δ := by positivity
  have hΔ1 : Δ ≤ 1 / 2 := (div_le_self hδ0.le (by linarith : (1 : ℝ) ≤ 2 * κ)).trans hδ1
  obtain ⟨φ₁, hU₁⟩ := lemma_logU hρ hΔ0 hΔ1
  obtain ⟨φ₂, hU₂⟩ := lemma_positive hα0 hα1 hκ_ge1 hδ0 hδ1 le_rfl hU₁ hA_herm hA_spec
  let U_log1 := qsvtRealUnitary false
    (sinBlockEncoding (NormedSpace.exp (((-Complex.I) * ((1 / 2 : ℝ) : ℂ)) • ρ) ^ 3)) φ₁
  let U := qsvtRealUnitary (false, (false, false)) U_log1 φ₂
  let B : Matrix n n ℂ := ((2 : ℝ)⁻¹ : ℂ) • A ^ α
  have hpert : |RCLike.re (star (Cslib.Quantum.maxEntangled n).ofLp ⬝ᵥ
      (((1 : Matrix n n ℂ) ⊗ₖ blockExtract renyiSmallAlphaZero U) *ᵥ
        (Cslib.Quantum.maxEntangled n).ofLp)) - target| ≤ δ := by
    have hre1 : (star (Cslib.Quantum.maxEntangled n).ofLp ⬝ᵥ
        (((1 : Matrix n n ℂ) ⊗ₖ blockExtract renyiSmallAlphaZero U) *ᵥ
          (Cslib.Quantum.maxEntangled n).ofLp)) =
        (blockExtract renyiSmallAlphaZero U * maxMixedState n).trace := by
      rw [Cslib.Quantum.star_maxEntangled_dotProduct_kronecker_mulVec_eq_trace,
        Matrix.transpose_one, Matrix.one_mul, maxMixedState_eq_smul_one, Matrix.mul_smul,
        Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, div_eq_inv_mul]
    dsimp only [target, scale]
    rw [hre1, ← (rall_expectation_identity hρ α).2]
    have hsub : RCLike.re (blockExtract renyiSmallAlphaZero U * maxMixedState n).trace -
        RCLike.re (B * maxMixedState n).trace =
        RCLike.re (((blockExtract renyiSmallAlphaZero U - B) * maxMixedState n *
          (1 : Matrix n n ℂ)).trace) := by
      rw [Matrix.mul_one, Matrix.sub_mul, Matrix.trace_sub, map_sub]
    rw [hsub]
    calc
      |RCLike.re (((blockExtract renyiSmallAlphaZero U - B) * maxMixedState n *
          (1 : Matrix n n ℂ)).trace)|
          ≤ ‖((blockExtract renyiSmallAlphaZero U - B) * maxMixedState n *
              (1 : Matrix n n ℂ)).trace‖ :=
        Complex.abs_re_le_norm _
      _ ≤ ‖blockExtract renyiSmallAlphaZero U - B‖ * ‖(1 : Matrix n n ℂ)‖ :=
        norm_trace_mul_density_mul_le (isDensityMatrix_maxMixedState n) _ _
      _ ≤ δ * 1 := by
        have h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := norm_unitary_le_one (OneMemClass.one_mem _)
        exact mul_le_mul hU₂.norm_sub_le h1 (norm_nonneg _) hδ0.le
      _ = δ := mul_one δ
  refine ⟨U, hU₂, hpert, ?_⟩
  intro eHat heHat hguard
  have htot : |eHat - target| ≤ 2 * δ := by
    have htri : eHat - target =
        (eHat - RCLike.re (star (Cslib.Quantum.maxEntangled n).ofLp ⬝ᵥ
          (((1 : Matrix n n ℂ) ⊗ₖ blockExtract renyiSmallAlphaZero U) *ᵥ
            (Cslib.Quantum.maxEntangled n).ofLp))) +
        (RCLike.re (star (Cslib.Quantum.maxEntangled n).ofLp ⬝ᵥ
          (((1 : Matrix n n ℂ) ⊗ₖ blockExtract renyiSmallAlphaZero U) *ᵥ
            (Cslib.Quantum.maxEntangled n).ofLp)) - target) := by ring
    rw [htri]
    exact (abs_add_le _ _).trans (by linarith)
  have hscale_pos : 0 < scale := by
    dsimp only [scale]
    have hcard : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
    exact div_pos (Real.rpow_pos_of_pos Real.pi_pos _)
      (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)) hcard)
  have htarget_pos : 0 < target := mul_pos hscale_pos (re_trace_rpow_pos hρ α)
  have hlog := (abs_log_sub_log_le_two_mul_div htarget_pos htot hguard).2
  have h1α : 0 < |1 - α| := abs_pos.mpr (by linarith)
  have hshift := renyiEntropy_log_scale_shift hρ (α := α) hscale_pos
  have hdiff : (1 - α)⁻¹ * (Real.log eHat - Real.log scale) - renyiEntropy α ρ =
      (1 - α)⁻¹ * (Real.log eHat - Real.log target) := by
    have : renyiEntropy α ρ = (1 - α)⁻¹ * Real.log target - (1 - α)⁻¹ * Real.log scale := by
      dsimp only [target]; linarith [hshift]
    rw [this]; ring
  rw [hdiff, abs_mul, abs_inv]
  calc
    |1 - α|⁻¹ * |Real.log eHat - Real.log target|
        ≤ |1 - α|⁻¹ * (2 * (2 * δ) / target) :=
      mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr h1α.le)
    _ = 4 * δ / (|1 - α| * target) := by ring

end Papers.arxiv_2502_07571
