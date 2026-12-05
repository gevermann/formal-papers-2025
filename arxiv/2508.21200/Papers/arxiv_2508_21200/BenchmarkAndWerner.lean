module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davoud Mirzaei, Behnam Hashemi, and Vahid
   Azimi-Mousolou, "LREI: A fast numerical solver for quantum Landau–Lifshitz equations",
   arXiv:2508.21200 (v1), https://arxiv.org/abs/2508.21200v1 (DOI: 10.1137/25m1792852). Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2508_21200.ContinuousDynamics
public import Papers.arxiv_2508_21200.SpinSystem
public import PaperLib.LinearAlgebra.QuantumInformation.StabilizerState

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup

/-!
# Benchmark Spin States, Mixed-State Non-Coincidence, and Werner State Reduction

Multi-qubit benchmark states (`AF₁`, `AF₂`, `GHZ`, `W`) and their mixed rank-2 combination,
explicit and multi-spin mixed-state non-coincidence between the q-LL and q-LLG dynamics under
time rescaling $t \mapsto t / (1 + \kappa^2)$, pure-state reduced density matrix equivalence, and
exact Werner-state trajectory and expectation reductions from Mirzaei, Hashemi, and Azimi-Mousolou,
*LREI: A fast numerical solver for quantum Landau–Lifshitz equations* (`arXiv:2508.21200`).

## Main declarations (in `namespace Papers.arxiv_2508_21200`)

- `af1Bitstring`, `af2Bitstring`, `af1Ket`, `af2Ket`, `ghzKet`, `wKet`,
  `mixedAF2GHZDensity`, `benchmarkKetFamily`, `orthonormal_benchmarkKetFamily`:
  $n$-qubit benchmark states, low-rank eigendecomposition of `mixedAF2GHZDensity n`, and
  pairwise orthonormality for $n \ge 4$.
- `exists_mixed_isDensityMatrix_qLLGVelocity_ne_rescaled_qLLRHS`,
  `not_isQLLGSolution_rescaled_of_not_isQLLGVelocity`,
  `not_isQLLGVelocity_rescaled_qLLRHS_mixedAF2GHZDensity`,
  `not_isQLLGSolution_rescaled_mixedAF2GHZDensity`, `twoSitePartialTrace_rescaled_pure`:
  mixed-state non-coincidence theorems for time-rescaled q-LL vs. q-LLG and pure-state
  two-spin reduced density matrix equivalence.
- `wernerState`, `wernerState_qubit`, `trace_wernerState`, `isHermitian_wernerState`,
  `posDef_wernerState`, `rank_wernerState`, `isDensityMatrix_wernerState`,
  `isDensityMatrix_and_posDef_and_rank_wernerState`, `qLLRHS_wernerState`,
  `IsQLLSolution.wernerState`, `isQLLSolution_wernerState_iff`,
  `eq_wernerState_of_isQLLSolution`, `IsQLLGVelocity.wernerState`,
  `isQLLGVelocity_wernerState_iff`, `IsQLLGSolution.wernerState`,
  `isQLLGSolution_wernerState_iff`, `eq_wernerState_of_isQLLGSolution`,
  `trace_mul_wernerState`, `IsLowRankEigenDecomp.trace_mul_wernerState_eq_lowRankExpectation`:
  Werner state $\rho_W(p, \hat\rho)$, reduction to damping $(1 - p)\kappa$, and expectation laws.

## Source correspondence

- `main_doc.tex`: Section 5.2 (lines 644–648),
  Section 5.3 (lines 666–695), and Section 5.4 (`\label{eq:werner-sol}`, lines 697–714).

## Formalization notes

None.
-/

public section

open scoped Matrix ComplexOrder InnerProductSpace

open Matrix QuantumInformation

namespace Papers.arxiv_2508_21200

/-! ### 1. Benchmark Spin States (`AF₁`, `AF₂`, `GHZ`, `W`) and Mixed Rank-2 State -/

section BenchmarkStates

/-- Antiferromagnetic bitstring `0101...` of length $n$, equal to `true` at odd site indices. -/
def af1Bitstring (n : ℕ) : Fin n → Bool := fun i ↦ decide (i.1 % 2 = 1)
/-- Definitional formula for `af1Bitstring`. -/
lemma af1Bitstring_def (n : ℕ) : af1Bitstring n = fun i ↦ decide (i.1 % 2 = 1) := by rfl
@[simp, grind =]
lemma af1Bitstring_apply (n : ℕ) (i : Fin n) : af1Bitstring n i = decide (i.1 % 2 = 1) := by rfl
/-- Antiferromagnetic bitstring `1010...` of length $n$, equal to `true` at even site indices. -/
def af2Bitstring (n : ℕ) : Fin n → Bool := fun i ↦ decide (i.1 % 2 = 0)
/-- Definitional formula for `af2Bitstring`. -/
lemma af2Bitstring_def (n : ℕ) : af2Bitstring n = fun i ↦ decide (i.1 % 2 = 0) := by rfl
@[simp, grind =]
lemma af2Bitstring_apply (n : ℕ) (i : Fin n) : af2Bitstring n i = decide (i.1 % 2 = 0) := by rfl
/-- Antiferromagnetic pure ket $|\mathrm{AF}_1\rangle = |0101\dots\rangle$. -/
noncomputable def af1Ket (n : ℕ) : QubitSpace n := ket (af1Bitstring n)
/-- Definitional formula for `af1Ket`. -/
lemma af1Ket_def (n : ℕ) : af1Ket n = ket (af1Bitstring n) := by rfl
@[simp, grind =]
lemma af1Ket_apply (n : ℕ) (x : Fin n → Bool) :
    (af1Ket n).ofLp x = if x = af1Bitstring n then 1 else 0 := by simp [af1Ket_def]
/-- Antiferromagnetic pure ket $|\mathrm{AF}_2\rangle = |1010\dots\rangle$. -/
noncomputable def af2Ket (n : ℕ) : QubitSpace n := ket (af2Bitstring n)
/-- Definitional formula for `af2Ket`. -/
lemma af2Ket_def (n : ℕ) : af2Ket n = ket (af2Bitstring n) := by rfl
@[simp, grind =]
lemma af2Ket_apply (n : ℕ) (x : Fin n → Bool) :
    (af2Ket n).ofLp x = if x = af2Bitstring n then 1 else 0 := by simp [af2Ket_def]
@[simp] theorem norm_af1Ket (n : ℕ) : ‖af1Ket n‖ = 1 := norm_ket (af1Bitstring n)
@[simp] theorem norm_af2Ket (n : ℕ) : ‖af2Ket n‖ = 1 := norm_ket (af2Bitstring n)
/-- For every $n$, $|\mathrm{AF}_1\rangle\langle\mathrm{AF}_1|$ is a pure density matrix. -/
theorem isPureDensityMatrix_af1Ket (n : ℕ) :
    IsPureDensityMatrix (pureStateDensity (af1Ket n)) :=
  isPureDensityMatrix_pureStateDensity (norm_af1Ket n)
/-- For every $n$, $|\mathrm{AF}_2\rangle\langle\mathrm{AF}_2|$ is a pure density matrix. -/
theorem isPureDensityMatrix_af2Ket (n : ℕ) :
    IsPureDensityMatrix (pureStateDensity (af2Ket n)) :=
  isPureDensityMatrix_pureStateDensity (norm_af2Ket n)

/-- Greenberger–Horne–Zeilinger state $\frac{1}{\sqrt{2}}(|0\dots 0\rangle + |1\dots 1\rangle)$. -/
noncomputable def ghzKet (n : ℕ) : QubitSpace n :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (fun _ ↦ false) + ket (fun _ ↦ true))
/-- Definitional formula for `ghzKet`. -/
lemma ghzKet_def (n : ℕ) :
    ghzKet n = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (fun _ ↦ false) + ket (fun _ ↦ true)) := by rfl
@[simp, grind =]
lemma ghzKet_apply (n : ℕ) (x : Fin n → Bool) :
    (ghzKet n).ofLp x =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ((if x = fun _ ↦ false then 1 else 0) + (if x = fun _ ↦ true then 1 else 0)) := by
  simp [ghzKet_def, mul_add]
/-- For $n \ge 1$, `ghzKet n` has unit norm. -/
theorem norm_ghzKet {n : ℕ} (hn : 1 ≤ n) : ‖ghzKet n‖ = 1 := by
  have hne : (fun _ : Fin n ↦ false) ≠ (fun _ : Fin n ↦ true) :=
    fun h ↦ Bool.false_ne_true (congr_fun h ⟨0, hn⟩)
  have hinner :
      ⟪ket (fun _ : Fin n ↦ false) + ket (fun _ : Fin n ↦ true),
        ket (fun _ : Fin n ↦ false) + ket (fun _ : Fin n ↦ true)⟫_ℂ = 2 := by
    rw [inner_add_left, inner_add_right, inner_add_right, inner_ket_self, inner_ket_self,
      inner_ket_of_ne hne, inner_ket_of_ne hne.symm]; norm_num
  have hsum_norm : ‖ket (fun _ : Fin n ↦ false) + ket (fun _ : Fin n ↦ true)‖ = Real.sqrt 2 := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hinner]; simp
  rw [ghzKet_def, norm_smul, hsum_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr two_pos)),
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos)]
/-- For $n \ge 1$, $|\mathrm{GHZ}_n\rangle\langle\mathrm{GHZ}_n|$ is a pure density matrix. -/
theorem isPureDensityMatrix_ghzKet {n : ℕ} (hn : 1 ≤ n) :
    IsPureDensityMatrix (pureStateDensity (ghzKet n)) :=
  isPureDensityMatrix_pureStateDensity (norm_ghzKet hn)

/-- Multi-qubit W state $|\mathrm{W}_n\rangle = \frac{1}{\sqrt{n}}\sum_{i=0}^{n-1}
|\tau_i(0\dots 0)\rangle$, reusing canonical `QuantumInformation.wState`. -/
noncomputable abbrev wKet (n : ℕ) : QubitSpace n := QuantumInformation.wState n

private lemma oneHotBitstring_eq_bitFlip_false {n : ℕ} (i : Fin n) :
    oneHotBitstring i = bitFlip i (fun _ ↦ false) := by
  ext j; rw [oneHotBitstring_apply]; by_cases hj : j = i
  · subst hj; simp
  · simp [hj, bitFlip_ne _ hj]

/-- Definitional formula for `wKet`. -/
lemma wKet_def (n : ℕ) :
    wKet n = (((Real.sqrt n)⁻¹ : ℝ) : ℂ) • ∑ i : Fin n, ket (bitFlip i (fun _ ↦ false)) := by
  change wState n = _; rw [wState_def, Complex.ofReal_inv]
  simp_rw [oneHotKet_def, oneHotBitstring_eq_bitFlip_false]
/-- Coordinate formula for `wKet`. -/
lemma wKet_apply (n : ℕ) (x : Fin n → Bool) :
    (wKet n).ofLp x =
      (((Real.sqrt n)⁻¹ : ℝ) : ℂ) *
        ∑ i : Fin n, if x = bitFlip i (fun _ ↦ false) then (1 : ℂ) else 0 := by
  rw [wState_apply, Complex.ofReal_inv]; simp_rw [oneHotBitstring_eq_bitFlip_false]
/-- For $n \ge 1$, `wKet n` has unit norm, derived directly from
`QuantumInformation.isNormalizedState_wState`. -/
theorem norm_wKet {n : ℕ} (hn : 1 ≤ n) : ‖wKet n‖ = 1 :=
  (isNormalizedState_iff _).mp (isNormalizedState_wState hn)
/-- For $n \ge 1$, $|\mathrm{W}_n\rangle\langle\mathrm{W}_n|$ is a pure density matrix. -/
theorem isPureDensityMatrix_wKet {n : ℕ} (hn : 1 ≤ n) :
    IsPureDensityMatrix (pureStateDensity (wKet n)) :=
  isPureDensityMatrix_pureStateDensity (norm_wKet hn)

/-- Mixed rank-$2$ state $\frac{3}{4}|\mathrm{AF}_2\rangle\langle\mathrm{AF}_2| +
\frac{1}{4}|\mathrm{GHZ}\rangle\langle\mathrm{GHZ}|$. -/
noncomputable def mixedAF2GHZDensity (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (3 / 4 : ℝ) • pureStateDensity (af2Ket n) +
    (1 / 4 : ℝ) • pureStateDensity (ghzKet n)
/-- Definitional formula for `mixedAF2GHZDensity`. -/
lemma mixedAF2GHZDensity_def (n : ℕ) :
    mixedAF2GHZDensity n =
      (3 / 4 : ℝ) • pureStateDensity (af2Ket n) +
        (1 / 4 : ℝ) • pureStateDensity (ghzKet n) := by rfl
@[simp, grind =]
lemma mixedAF2GHZDensity_apply (n : ℕ) (x y : Fin n → Bool) :
    mixedAF2GHZDensity n x y =
      ((3 / 4 : ℝ) : ℂ) * pureStateDensity (af2Ket n) x y +
        ((1 / 4 : ℝ) : ℂ) * pureStateDensity (ghzKet n) x y := by
  simp [mixedAF2GHZDensity_def, RCLike.real_smul_eq_coe_mul]

private lemma inner_af2Ket_ghzKet_eq_zero {n : ℕ} (hn : 2 ≤ n) : ⟪af2Ket n, ghzKet n⟫_ℂ = 0 := by
  have h0 : af2Bitstring n ≠ (fun _ ↦ false) := fun h ↦ by simpa using congr_fun h ⟨0, by omega⟩
  have h1 : af2Bitstring n ≠ (fun _ ↦ true) := fun h ↦ by simpa using congr_fun h ⟨1, by omega⟩
  rw [af2Ket_def, ghzKet_def, inner_smul_right, inner_add_right, inner_ket_of_ne h0,
    inner_ket_of_ne h1, add_zero, mul_zero]

/-- Explicit rank-$2$ partial eigendecomposition of `mixedAF2GHZDensity n` for $n \ge 2$. -/
theorem isLowRankEigenDecomp_mixedAF2GHZDensity {n : ℕ} (hn : 2 ≤ n) :
    IsLowRankEigenDecomp (mixedAF2GHZDensity n)
      (Matrix.of fun x (k : Fin 2) ↦
        ((![af2Ket n, ghzKet n] : Fin 2 → QubitSpace n) k).ofLp x)
      ![3 / 4, 1 / 4] := by
  have horth : Orthonormal ℂ (![af2Ket n, ghzKet n] : Fin 2 → QubitSpace n) := by
    rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j
    · exact ((isNormalizedState_iff _).mpr (norm_af2Ket n)).inner_self_eq_one
    · exact inner_af2Ket_ghzKet_eq_zero hn
    · change ⟪ghzKet n, af2Ket n⟫_ℂ = 0
      rw [← inner_conj_symm, inner_af2Ket_ghzKet_eq_zero hn, map_zero]
    · exact ((isNormalizedState_iff _).mpr (norm_ghzKet (by omega))).inner_self_eq_one
  have hw : ∀ k : Fin 2, (0 : ℝ) < (![3 / 4, 1 / 4] : Fin 2 → ℝ) k := fun k ↦ by
    fin_cases k <;> norm_num
  have hsum : (∑ k : Fin 2, (![3 / 4, 1 / 4] k : ℝ) •
      pureStateDensity ((![af2Ket n, ghzKet n] : Fin 2 → QubitSpace n) k)) =
      mixedAF2GHZDensity n := by rw [Fin.sum_univ_two, mixedAF2GHZDensity_def]; rfl
  exact hsum ▸ isLowRankEigenDecomp_sum_pureStateDensity horth hw
/-- For $n \ge 2$, `mixedAF2GHZDensity n` is a density matrix. -/
theorem isDensityMatrix_mixedAF2GHZDensity {n : ℕ} (hn : 2 ≤ n) :
    IsDensityMatrix (mixedAF2GHZDensity n) := by
  rw [(isLowRankEigenDecomp_mixedAF2GHZDensity hn).isDensityMatrix_iff, Fin.sum_univ_two]; norm_num
/-- For $n \ge 2$, `mixedAF2GHZDensity n` has exact matrix rank $2$. -/
theorem rank_mixedAF2GHZDensity {n : ℕ} (hn : 2 ≤ n) : (mixedAF2GHZDensity n).rank = 2 := by
  rw [(isLowRankEigenDecomp_mixedAF2GHZDensity hn).rank_eq_card, Fintype.card_fin]
/-- For $n \ge 2$, `mixedAF2GHZDensity n` is mixed (not a pure density matrix). -/
theorem not_isPureDensityMatrix_mixedAF2GHZDensity {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsPureDensityMatrix (mixedAF2GHZDensity n) := by
  intro hpure
  have htr2 := (isLowRankEigenDecomp_mixedAF2GHZDensity hn).trace_pow_eq 2 (by omega)
  rw [sq, hpure.mul_self, hpure.trace_eq_one, Fin.sum_univ_two] at htr2; norm_num at htr2

/-- Four-element benchmark state family `(AF₁, AF₂, GHZ, W)`. -/
noncomputable def benchmarkKetFamily (n : ℕ) : Fin 4 → QubitSpace n :=
  ![af1Ket n, af2Ket n, ghzKet n, wKet n]
/-- Definitional formula for `benchmarkKetFamily`. -/
lemma benchmarkKetFamily_def (n : ℕ) :
    benchmarkKetFamily n = ![af1Ket n, af2Ket n, ghzKet n, wKet n] := by rfl

private lemma ne_bitFlip_false_of_true_pair {n : ℕ} {x : Fin n → Bool} {a b : Fin n}
    (hab : a ≠ b) (ha : x a = true) (hb : x b = true) (i : Fin n) :
    x ≠ bitFlip i (fun _ ↦ false) := fun h ↦ by
  by_cases hia : i = a
  · have hval := congr_fun h b; subst hia; rw [hb, bitFlip_ne _ hab.symm] at hval; simp at hval
  · have hval := congr_fun h a; rw [ha, bitFlip_ne _ (Ne.symm hia)] at hval; simp at hval

/-- For $n \ge 4$, `AF₁`, `AF₂`, `GHZ`, and `W` form an orthonormal family in `QubitSpace n`. -/
theorem orthonormal_benchmarkKetFamily {n : ℕ} (hn : 4 ≤ n) :
    Orthonormal ℂ (benchmarkKetFamily n) := by
  have haf1_af2 : ⟪af1Ket n, af2Ket n⟫_ℂ = 0 :=
    inner_ket_of_ne fun h ↦ by simpa using congr_fun h ⟨0, by omega⟩
  have haf1_ghz : ⟪af1Ket n, ghzKet n⟫_ℂ = 0 := by
    have h0 : af1Bitstring n ≠ (fun _ ↦ false) := fun h ↦ by simpa using congr_fun h ⟨1, by omega⟩
    have h1 : af1Bitstring n ≠ (fun _ ↦ true) := fun h ↦ by simpa using congr_fun h ⟨0, by omega⟩
    rw [af1Ket_def, ghzKet_def, inner_smul_right, inner_add_right, inner_ket_of_ne h0,
      inner_ket_of_ne h1, add_zero, mul_zero]
  have haf1_w : ⟪af1Ket n, wKet n⟫_ℂ = 0 := by
    rw [af1Ket_def, wKet_def, inner_smul_right, inner_sum, Finset.sum_eq_zero fun i _ ↦
      inner_ket_of_ne (ne_bitFlip_false_of_true_pair (x := af1Bitstring n)
        (a := ⟨1, by omega⟩) (b := ⟨3, by omega⟩) (by simp) (by simp) (by simp) i), mul_zero]
  have haf2_w : ⟪af2Ket n, wKet n⟫_ℂ = 0 := by
    rw [af2Ket_def, wKet_def, inner_smul_right, inner_sum, Finset.sum_eq_zero fun i _ ↦
      inner_ket_of_ne (ne_bitFlip_false_of_true_pair (x := af2Bitstring n)
        (a := ⟨0, by omega⟩) (b := ⟨2, by omega⟩) (by simp) (by simp) (by simp) i), mul_zero]
  have hghz_w : ⟪ghzKet n, wKet n⟫_ℂ = 0 := by
    rw [ghzKet_def, wKet_def, inner_smul_left, inner_smul_right, inner_add_left, inner_sum,
      inner_sum]
    have hf : ∀ i : Fin n, ⟪ket (fun _ : Fin n ↦ false), ket (bitFlip i (fun _ ↦ false))⟫_ℂ = 0 :=
      fun i ↦ inner_ket_of_ne (bitFlip_ne_self i _).symm
    have ht : ∀ i : Fin n, ⟪ket (fun _ : Fin n ↦ true), ket (bitFlip i (fun _ ↦ false))⟫_ℂ = 0 :=
      fun i ↦ inner_ket_of_ne (ne_bitFlip_false_of_true_pair
        (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩) (by simp) rfl rfl i)
    simp [hf, ht]
  rw [orthonormal_iff_ite, benchmarkKetFamily_def]; intro i j; fin_cases i <;> fin_cases j
  · exact ((isNormalizedState_iff _).mpr (norm_af1Ket n)).inner_self_eq_one
  · exact haf1_af2
  · exact haf1_ghz
  · exact haf1_w
  · change ⟪af2Ket n, af1Ket n⟫_ℂ = 0; rw [← inner_conj_symm, haf1_af2, map_zero]
  · exact ((isNormalizedState_iff _).mpr (norm_af2Ket n)).inner_self_eq_one
  · exact inner_af2Ket_ghzKet_eq_zero (by omega)
  · exact haf2_w
  · change ⟪ghzKet n, af1Ket n⟫_ℂ = 0; rw [← inner_conj_symm, haf1_ghz, map_zero]
  · change ⟪ghzKet n, af2Ket n⟫_ℂ = 0
    rw [← inner_conj_symm, inner_af2Ket_ghzKet_eq_zero (by omega), map_zero]
  · exact ((isNormalizedState_iff _).mpr (norm_ghzKet (by omega))).inner_self_eq_one
  · exact hghz_w
  · change ⟪wKet n, af1Ket n⟫_ℂ = 0; rw [← inner_conj_symm, haf1_w, map_zero]
  · change ⟪wKet n, af2Ket n⟫_ℂ = 0; rw [← inner_conj_symm, haf2_w, map_zero]
  · change ⟪wKet n, ghzKet n⟫_ℂ = 0; rw [← inner_conj_symm, hghz_w, map_zero]
  · exact ((isNormalizedState_iff _).mpr (norm_wKet (by omega))).inner_self_eq_one

end BenchmarkStates

/-! ### 2. Mixed-State Non-Coincidence (Section 5.3) and Werner State Reduction (Section 5.4) -/

private lemma hasDerivAt_affine_complex {g : ℝ → ℂ} {g' : ℂ} {t : ℝ} (c₀ c₁ : ℂ)
    (hg : HasDerivAt g g' t) : HasDerivAt (fun s ↦ c₀ + c₁ * g s) (c₁ * g') t := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at hg ⊢
  have heq : (fun h : ℝ ↦ (c₀ + c₁ * g (t + h)) - (c₀ + c₁ * g t) - h • (c₁ * g')) =
      fun h : ℝ ↦ c₁ * (g (t + h) - g t - h • g') := by
    funext h; simp only [Complex.real_smul]; ring
  rw [heq]; exact hg.const_mul_left c₁

private lemma hasDerivAt_mul_const_zero_complex {g : ℝ → ℂ} {g' : ℂ} (a : ℝ)
    (hg : HasDerivAt g g' 0) : HasDerivAt (fun s : ℝ ↦ g (s * a)) ((a : ℂ) * g') 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at hg ⊢
  have htend : Filter.Tendsto (fun h : ℝ ↦ h * a) (nhds 0) (nhds 0) := by
    have hc : Continuous (fun h : ℝ ↦ h * a) := continuous_id.mul continuous_const
    simpa only [zero_mul] using (hc.continuousAt (x := (0 : ℝ))).tendsto
  have hbigO : (fun h : ℝ ↦ h * a) =O[nhds 0] (fun h : ℝ ↦ h) := by
    simpa only [mul_comm _ a] using
      (Asymptotics.isBigO_refl (fun h : ℝ ↦ h) (nhds 0)).const_mul_left a
  refine ((hg.comp_tendsto htend).trans_isBigO hbigO).congr'
    (Filter.Eventually.of_forall fun h ↦ ?_) (Filter.Eventually.of_forall fun _ ↦ rfl)
  simp only [zero_add, zero_mul, Function.comp_apply, Complex.real_smul]; push_cast; ring

section MixedNonCoincidence

/-- For mixed density matrices at $\hslash = 1$ and $\kappa = \frac{1}{2}$, the time-rescaled q-LL
velocity $(1 + \kappa^2)^{-1} \mathrm{qLLRHS}(1, \frac{1}{2}, H, \rho_0)$ need not satisfy
`IsQLLGVelocity`. -/
theorem exists_mixed_isDensityMatrix_qLLGVelocity_ne_rescaled_qLLRHS :
    ∃ (H ρ₀ : Matrix (Fin 2) (Fin 2) ℂ),
      H.IsHermitian ∧ IsDensityMatrix ρ₀ ∧ ¬ IsPureDensityMatrix ρ₀ ∧
        ¬ IsQLLGVelocity 1 (1 / 2) H ρ₀
            (((1 + (1 / 2 : ℝ) ^ 2)⁻¹ : ℝ) • qLLRHS 1 (1 / 2) H ρ₀) := by
  let H : Matrix (Fin 2) (Fin 2) ℂ := QuantumInformation.pauliXMat.map Complex.ofReal
  let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let ρ₀ : Matrix (Fin 2) (Fin 2) ℂ :=
    (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (1 / 2 : ℝ) • pureStateDensity e₀
  refine ⟨H, ρ₀, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  · rw [isDensityMatrix_iff]
    refine ⟨(PosSemidef.one.smul (by positivity)).add
      ((posSemidef_pureStateDensity e₀).smul (by positivity)), ?_⟩
    simp only [ρ₀, e₀, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, pureStateDensity_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, star_one, star_zero, RCLike.real_smul_eq_coe_mul]
    norm_num
  · rw [isPureDensityMatrix_iff]; rintro ⟨-, hsq⟩
    have h00 := congr_fun (congr_fun hsq 0) 0
    simp only [ρ₀, e₀, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, pureStateDensity_apply, Fin.isValue, one_ne_zero, zero_ne_one, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, star_one, star_zero,
      RCLike.real_smul_eq_coe_mul] at h00
    norm_num at h00
  · rw [isQLLGVelocity_iff]; intro hv
    have h01 := congr_fun (congr_fun hv 0) 1
    simp only [Matrix.smul_apply, Matrix.add_apply, qLLRHS_apply, Ring.lie_def, Matrix.sub_apply,
      Matrix.mul_apply, Fin.sum_univ_two, H, ρ₀, e₀, Matrix.one_apply, pureStateDensity_apply,
      Fin.isValue, one_ne_zero, zero_ne_one, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_one, star_zero, Matrix.map_apply, QuantumInformation.pauliXMat_apply_zero_zero,
      QuantumInformation.pauliXMat_apply_zero_one, QuantumInformation.pauliXMat_apply_one_zero,
      QuantumInformation.pauliXMat_apply_one_one, RCLike.real_smul_eq_coe_mul, smul_eq_mul] at h01
    have him := congr_arg Complex.im h01; norm_num at him

/-- Whenever $\rho_0$ violates the rescaled velocity identity at $t = 0$, no q-LL trajectory $\rho$
from $\rho_0$ solves q-LLG under $t \mapsto \rho(t / (1 + \kappa^2))$. -/
theorem not_isQLLGSolution_rescaled_of_not_isQLLGVelocity {n : Type*} [Fintype n]
    {hbar kappa : ℝ} {H ρ₀ : Matrix n n ℂ} {ρ ρ' : ℝ → Matrix n n ℂ}
    (hsol : IsQLLSolution hbar kappa H ρ₀ ρ)
    (hvel : ¬ IsQLLGVelocity hbar kappa H ρ₀ (((1 + kappa ^ 2)⁻¹ : ℝ) • qLLRHS hbar kappa H ρ₀)) :
    ¬ IsQLLGSolution hbar kappa H ρ₀ (fun t ↦ ρ (t / (1 + kappa ^ 2))) ρ' := by
  intro hg
  have hsol_e := isQLLSolution_iff_entrywise.mp hsol
  have hg_e := isQLLGSolution_iff_entrywise.mp hg
  have hρ'0 : ρ' 0 = ((1 + kappa ^ 2)⁻¹ : ℝ) • qLLRHS hbar kappa H ρ₀ := by
    ext i j
    have hd1 : HasDerivAt (fun s : ℝ ↦ ρ (s / (1 + kappa ^ 2)) i j) (ρ' 0 i j) 0 :=
      (hg_e.2 0).1 i j
    have hd2 : HasDerivAt (fun s : ℝ ↦ ρ (s / (1 + kappa ^ 2)) i j)
        ((((1 + kappa ^ 2)⁻¹ : ℝ) : ℂ) * qLLRHS hbar kappa H ρ₀ i j) 0 := by
      have h0 : HasDerivAt (fun s : ℝ ↦ ρ s i j) (qLLRHS hbar kappa H ρ₀ i j) 0 := by
        simpa only [hsol_e.1] using hsol_e.2 0 i j
      simpa only [div_eq_mul_inv] using hasDerivAt_mul_const_zero_complex ((1 + kappa ^ 2)⁻¹) h0
    rw [Matrix.smul_apply, Complex.real_smul]; exact hd1.unique hd2
  have hv0 := (hg_e.2 0).2
  rw [zero_div, hsol_e.1, hρ'0] at hv0
  exact hvel hv0

private lemma mulVec_pureStateDensity {N : Type*} [Fintype N]
    (x w : EuclideanSpace ℂ N) : pureStateDensity x *ᵥ w.ofLp = ⟪x, w⟫_ℂ • x.ofLp := by
  ext i; rw [Pi.smul_apply, smul_eq_mul]
  simp only [Matrix.mulVec, dotProduct, pureStateDensity_apply, PiLp.inner_apply,
    RCLike.inner_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Complex.star_def]; ring

private lemma inner_toLp_mulVec_of_isHermitian {N : Type*} [Fintype N]
    {M : Matrix N N ℂ} (hM : M.IsHermitian) (ψ : EuclideanSpace ℂ N) (y : N → ℂ) :
    ⟪ψ, WithLp.toLp 2 (M *ᵥ y)⟫_ℂ = ⟪WithLp.toLp 2 (M *ᵥ ψ.ofLp), WithLp.toLp 2 y⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul, Finset.mul_sum, map_sum, map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  have hxz : (starRingEnd ℂ) (M x z) = M z x := by simpa using congr_fun (congr_fun hM.eq z) x
  rw [hxz]; ring

private lemma spinSiteMatrix_xy_eq_zero_of_ne {n : ℕ} (hbar : ℝ) {u : SpinAxis}
    (hu : u = .x ∨ u = .y) (i : Fin n) {x y : Fin n → Bool} (h : x ≠ bitFlip i y) :
    spinSiteMatrix hbar u i x y = 0 := by
  rcases hu with rfl | rfl <;>
    simp [spinSiteMatrix_apply, pauliXOp_ket, pauliYOp_ket, inner_smul_right, inner_ket_of_ne h]

private lemma spinSiteMatrix_z_eq_zero_of_ne {n : ℕ} (hbar : ℝ) (i : Fin n)
    {x y : Fin n → Bool} (h : x ≠ y) : spinSiteMatrix hbar .z i x y = 0 := by
  rw [spinSiteMatrix_apply, spinSiteOp_apply, pauliAxisOp_z, pauliZOp_ket,
    inner_smul_right, inner_smul_right, inner_ket_of_ne h, mul_zero, mul_zero]

private lemma spinSiteMatrix_xy_mul_eq_zero_of_ne {n : ℕ} (hbar : ℝ)
    {u w : SpinAxis} (hu : u = .x ∨ u = .y) (hw : w = .x ∨ w = .y)
    (i j : Fin n) {x y : Fin n → Bool} (h : x ≠ bitFlip i (bitFlip j y)) :
    (spinSiteMatrix hbar u i * spinSiteMatrix hbar w j) x y = 0 := by
  rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun z _ ↦ ?_
  by_cases hz : z = bitFlip j y
  · subst hz; rw [spinSiteMatrix_xy_eq_zero_of_ne hbar hu i h, zero_mul]
  · rw [spinSiteMatrix_xy_eq_zero_of_ne hbar hw j hz, mul_zero]

private lemma spinSiteMatrix_z_mul_eq_zero_of_ne {n : ℕ} (hbar : ℝ)
    (i j : Fin n) {x y : Fin n → Bool} (h : x ≠ y) :
    (spinSiteMatrix hbar .z i * spinSiteMatrix hbar .z j) x y = 0 := by
  rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun z _ ↦ ?_
  by_cases hz : z = y
  · subst hz; rw [spinSiteMatrix_z_eq_zero_of_ne hbar i h, zero_mul]
  · rw [spinSiteMatrix_z_eq_zero_of_ne hbar j hz, mul_zero]

private lemma bitWeight_bitFlip_le {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    (Finset.univ.filter fun m ↦ bitFlip i x m = true).card ≤
      (Finset.univ.filter fun m ↦ x m = true).card + 1 := by
  refine (Finset.card_le_card fun m hm ↦ ?_).trans (Finset.card_insert_le i _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hm ⊢
  exact if hmi : m = i then Or.inl hmi else Or.inr (by rwa [bitFlip_ne _ hmi] at hm)

private lemma false_ne_two_bitFlip_zero {n : ℕ} (hn : 4 ≤ n) (i j : Fin n) :
    (fun _ : Fin n ↦ false) ≠ bitFlip i (bitFlip j (bitFlip ⟨0, by omega⟩ (fun _ ↦ false))) := by
  set z₀ : Fin n → Bool := fun _ ↦ false; set k₀ : Fin n := ⟨0, by omega⟩; intro h
  by_cases hjk : j = k₀
  · subst hjk; rw [bitFlip_bitFlip] at h; exact bitFlip_ne_self i z₀ h.symm
  · by_cases hik : i = k₀
    · have hval := congr_fun h j; dsimp only [z₀] at hval
      rw [bitFlip_ne _ (hik ▸ hjk), bitFlip_same, bitFlip_ne _ hjk] at hval; simp at hval
    · have hval := congr_fun h k₀; dsimp only [z₀] at hval
      rw [bitFlip_ne _ (Ne.symm hik), bitFlip_ne _ (Ne.symm hjk), bitFlip_same] at hval
      simp at hval

private lemma true_ne_two_bitFlip_zero {n : ℕ} (hn : 4 ≤ n) (i j : Fin n) :
    (fun _ : Fin n ↦ true) ≠ bitFlip i (bitFlip j (bitFlip ⟨0, by omega⟩ (fun _ ↦ false))) := by
  set k₀ : Fin n := ⟨0, by omega⟩; intro h
  have hwt := congr_arg (fun y : Fin n → Bool ↦ (Finset.univ.filter fun m ↦ y m = true).card) h
  have h0 := bitWeight_bitFlip_le k₀ (fun _ ↦ false)
  have h1 := bitWeight_bitFlip_le j (bitFlip k₀ (fun _ ↦ false))
  have h2 := bitWeight_bitFlip_le i (bitFlip j (bitFlip k₀ (fun _ ↦ false)))
  simp only [Finset.filter_true, Bool.false_eq_true, Finset.filter_false, Finset.card_univ,
    Finset.card_empty, Fintype.card_fin] at hwt h0; omega

private lemma true_ne_one_bitFlip_zero {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    (fun _ : Fin n ↦ true) ≠ bitFlip i (bitFlip ⟨0, by omega⟩ (fun _ ↦ false)) := by
  set k₀ : Fin n := ⟨0, by omega⟩; intro h
  have hm : ∃ m : Fin n, m ≠ k₀ ∧ m ≠ i := if hi : i = ⟨1, by omega⟩ then
    ⟨⟨2, by omega⟩, by simp [k₀, Fin.ext_iff], fun heq ↦ by simp [hi, Fin.ext_iff] at heq⟩
    else ⟨⟨1, by omega⟩, by simp [k₀, Fin.ext_iff], Ne.symm hi⟩
  obtain ⟨m, hmk, hmi⟩ := hm
  have hval := congr_fun h m; rw [bitFlip_ne _ hmi, bitFlip_ne _ hmk] at hval; simp at hval

private lemma uniformSpinHamiltonian_heis_dmi_bitFlip_zero {n : ℕ} (hn : 4 ≤ n) (hbar : ℝ)
    {d : Fin n → Fin n → SpinAxis → ℝ} (hd_xy : ∀ i j, d i j .x = 0 ∧ d i j .y = 0)
    {x : Fin n → Bool} (hx : x = (fun _ ↦ false) ∨ x = (fun _ ↦ true)) :
    let φ₀ := bitFlip ⟨0, by omega⟩ (fun _ : Fin n ↦ false)
    (∑ i : Fin n, ∑ j : Fin n, spinDotMatrix hbar i j x φ₀ = 0) ∧
      (∑ i : Fin n, ∑ j : Fin n, ∑ v : SpinAxis,
        (d i j v : ℂ) * spinCrossMatrix hbar i j v x φ₀ = 0) := by
  intro φ₀
  have hx_ne : x ≠ φ₀ := by
    rcases hx with rfl | rfl
    · exact (bitFlip_ne_self ⟨0, by omega⟩ (fun _ ↦ false)).symm
    · exact fun h ↦ by
        have h1 := congr_fun h ⟨1, by omega⟩; dsimp only [φ₀] at h1
        rw [bitFlip_ne _ (by simp [Fin.ext_iff])] at h1; simp at h1
  have hx_ne2 : ∀ i j : Fin n, x ≠ bitFlip i (bitFlip j φ₀) := fun i j ↦ by
    rcases hx with rfl | rfl
    · exact false_ne_two_bitFlip_zero hn i j
    · exact true_ne_two_bitFlip_zero hn i j
  refine ⟨Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_,
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_⟩
  · rw [spinDotMatrix_apply, SpinAxis.sum_univ,
      spinSiteMatrix_xy_mul_eq_zero_of_ne hbar (Or.inl rfl) (Or.inl rfl) i j (hx_ne2 i j),
      spinSiteMatrix_xy_mul_eq_zero_of_ne hbar (Or.inr rfl) (Or.inr rfl) i j (hx_ne2 i j),
      spinSiteMatrix_z_mul_eq_zero_of_ne hbar i j hx_ne, add_zero, add_zero]
  · cases v
    · simp [(hd_xy i j).1]
    · simp [(hd_xy i j).2]
    · rw [spinCrossMatrix_z, Matrix.sub_apply,
        spinSiteMatrix_xy_mul_eq_zero_of_ne hbar (Or.inl rfl) (Or.inr rfl) i j (hx_ne2 i j),
        spinSiteMatrix_xy_mul_eq_zero_of_ne hbar (Or.inr rfl) (Or.inl rfl) i j (hx_ne2 i j),
        sub_zero, mul_zero]

private lemma uniformSpinHamiltonian_true_bitFlip_zero {n : ℕ} (hn : 4 ≤ n) (hbar J mu : ℝ)
    {d : Fin n → Fin n → SpinAxis → ℝ} (hd_xy : ∀ i j, d i j .x = 0 ∧ d i j .y = 0)
    (b : SpinAxis → ℝ) :
    uniformSpinHamiltonian hbar J d mu b (fun _ ↦ true)
      (bitFlip ⟨0, by omega⟩ (fun _ ↦ false)) = 0 := by
  obtain ⟨h1, h2⟩ := uniformSpinHamiltonian_heis_dmi_bitFlip_zero hn hbar hd_xy (Or.inr rfl)
  have hne : (fun _ : Fin n ↦ true) ≠ bitFlip ⟨0, by omega⟩ (fun _ ↦ false) := fun h ↦ by
    have h1' := congr_fun h ⟨1, by omega⟩
    rw [bitFlip_ne _ (by simp [Fin.ext_iff])] at h1'; simp at h1'
  have h3 : (∑ i : Fin n, ∑ v : SpinAxis, (b v : ℂ) *
      spinSiteMatrix hbar v i (fun _ ↦ true) (bitFlip ⟨0, by omega⟩ (fun _ ↦ false))) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun v _ ↦ by
      cases v
      · rw [spinSiteMatrix_xy_eq_zero_of_ne hbar (Or.inl rfl) i
          (true_ne_one_bitFlip_zero hn i), mul_zero]
      · rw [spinSiteMatrix_xy_eq_zero_of_ne hbar (Or.inr rfl) i
          (true_ne_one_bitFlip_zero hn i), mul_zero]
      · rw [spinSiteMatrix_z_eq_zero_of_ne hbar i hne, mul_zero]
  rw [uniformSpinHamiltonian_apply, h1, h2, h3]; ring

private lemma uniformSpinHamiltonian_false_bitFlip_zero {n : ℕ} (hn : 4 ≤ n) (hbar J mu : ℝ)
    {d : Fin n → Fin n → SpinAxis → ℝ} (hd_xy : ∀ i j, d i j .x = 0 ∧ d i j .y = 0)
    (b : SpinAxis → ℝ) :
    uniformSpinHamiltonian hbar J d mu b (fun _ ↦ false)
        (bitFlip ⟨0, by omega⟩ (fun _ ↦ false)) =
      -(mu : ℂ) * ((b .x : ℂ) * ((hbar / 2 : ℝ) : ℂ) +
        (b .y : ℂ) * (((hbar / 2 : ℝ) : ℂ) * (-Complex.I))) := by
  let k₀ : Fin n := ⟨0, by omega⟩; let z₀ : Fin n → Bool := fun _ ↦ false
  let φ₀ := bitFlip k₀ z₀
  obtain ⟨h1, h2⟩ := uniformSpinHamiltonian_heis_dmi_bitFlip_zero hn hbar hd_xy (Or.inl rfl)
  have hne0 : z₀ ≠ φ₀ := (bitFlip_ne_self k₀ z₀).symm
  have h3 : (∑ i : Fin n, ∑ v : SpinAxis, (b v : ℂ) * spinSiteMatrix hbar v i z₀ φ₀) =
      (b .x : ℂ) * ((hbar / 2 : ℝ) : ℂ) +
        (b .y : ℂ) * (((hbar / 2 : ℝ) : ℂ) * (-Complex.I)) := by
    rw [Finset.sum_eq_single k₀]
    · rw [SpinAxis.sum_univ, spinSiteMatrix_z_eq_zero_of_ne hbar k₀ hne0, mul_zero, add_zero]
      simp [spinSiteMatrix_apply, pauliXOp_ket, pauliYOp_ket, bitFlip_bitFlip, φ₀, z₀,
        inner_smul_right]
    · intro i _ hik; refine Finset.sum_eq_zero fun v _ ↦ ?_
      have hne : z₀ ≠ bitFlip i φ₀ := fun h ↦ by
        have hval := congr_fun h k₀; dsimp only [z₀, φ₀] at hval
        rw [bitFlip_ne _ (Ne.symm hik), bitFlip_same] at hval; simp at hval
      cases v
      · rw [spinSiteMatrix_xy_eq_zero_of_ne hbar (Or.inl rfl) i hne, mul_zero]
      · rw [spinSiteMatrix_xy_eq_zero_of_ne hbar (Or.inr rfl) i hne, mul_zero]
      · rw [spinSiteMatrix_z_eq_zero_of_ne hbar i hne0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  rw [uniformSpinHamiltonian_apply, h1, h2, h3]; ring

private lemma inner_ghzKet_uniformSpinHamiltonian_ne_zero {n : ℕ} (hn : 4 ≤ n)
    {hbar mu : ℝ} (hhbar : hbar ≠ 0) (J : ℝ) {d : Fin n → Fin n → SpinAxis → ℝ}
    (hd_xy : ∀ i j, d i j .x = 0 ∧ d i j .y = 0) (hmu : mu ≠ 0)
    {b : SpinAxis → ℝ} (hbx : b .x ≠ 0) :
    ⟪ghzKet n, WithLp.toLp 2 (uniformSpinHamiltonian hbar J d mu b *ᵥ
      (ket (bitFlip ⟨0, by omega⟩ (fun _ ↦ false))).ofLp)⟫_ℂ ≠ 0 := by
  let φ₀ := bitFlip ⟨0, by omega⟩ (fun _ : Fin n ↦ false)
  let y := WithLp.toLp 2 (uniformSpinHamiltonian hbar J d mu b *ᵥ (ket φ₀).ofLp)
  have hmul : ∀ x, y.ofLp x = uniformSpinHamiltonian hbar J d mu b x φ₀ := fun x ↦ by
    simp [y, Matrix.mulVec, dotProduct]
  have hL : ⟪ghzKet n, y⟫_ℂ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      uniformSpinHamiltonian hbar J d mu b (fun _ ↦ false) φ₀ := by
    rw [ghzKet_def, inner_smul_left, inner_add_left, inner_ket_left, inner_ket_left, hmul, hmul,
      uniformSpinHamiltonian_true_bitFlip_zero hn hbar J mu hd_xy b, Complex.conj_ofReal, add_zero]
  have hre : (⟪ghzKet n, y⟫_ℂ).re = (Real.sqrt 2)⁻¹ * (-mu * (b .x * (hbar / 2))) := by
    rw [hL, uniformSpinHamiltonian_false_bitFlip_zero hn hbar J mu hd_xy b]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
      Complex.neg_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
      zero_mul, sub_zero, mul_zero, neg_zero, add_zero]
  intro h0; exact mul_ne_zero (inv_ne_zero (Real.sqrt_ne_zero'.mpr two_pos))
    (mul_ne_zero (neg_ne_zero.mpr hmu) (mul_ne_zero hbx (div_ne_zero hhbar two_ne_zero)))
    (by rw [← hre, h0, Complex.zero_re])

/-- For $n \ge 4$ spins, nonzero $\hslash, \kappa, \mu$, longitudinal DMI
($d_{ij}^x = d_{ij}^y = 0$), and transverse field ($b_x \ne 0$), `mixedAF2GHZDensity n` violates
the time-rescaled q-LLG velocity identity at $t = 0$. -/
theorem not_isQLLGVelocity_rescaled_qLLRHS_mixedAF2GHZDensity {n : ℕ} (hn : 4 ≤ n)
    {hbar kappa : ℝ} (hhbar : hbar ≠ 0) (hkappa : kappa ≠ 0) (J : ℝ)
    {d : Fin n → Fin n → SpinAxis → ℝ} (hd_xy : ∀ i j, d i j .x = 0 ∧ d i j .y = 0)
    {mu : ℝ} (hmu : mu ≠ 0) {b : SpinAxis → ℝ} (hbx : b .x ≠ 0) :
    ¬ IsQLLGVelocity hbar kappa (uniformSpinHamiltonian hbar J d mu b) (mixedAF2GHZDensity n)
      (((1 + kappa ^ 2)⁻¹ : ℝ) •
        qLLRHS hbar kappa (uniformSpinHamiltonian hbar J d mu b) (mixedAF2GHZDensity n)) := by
  let H := uniformSpinHamiltonian hbar J d mu b; let ρ₀ := mixedAF2GHZDensity n
  let k₀ : Fin n := ⟨0, by omega⟩; let φ₀ : Fin n → Bool := bitFlip k₀ (fun _ ↦ false)
  let ψ : QubitSpace n := ghzKet n; let φ : QubitSpace n := ket φ₀
  let L : Matrix (Fin n → Bool) (Fin n → Bool) ℂ → ℂ :=
    fun M ↦ ⟪ψ, WithLp.toLp 2 (M *ᵥ φ.ofLp)⟫_ℂ
  have hρ₀_herm : ρ₀.IsHermitian := (isLowRankEigenDecomp_mixedAF2GHZDensity (by omega)).isHermitian
  have hρ₀_φ : ρ₀ *ᵥ φ.ofLp = 0 := by
    have hφ₀_z₀ : φ₀ ≠ (fun _ ↦ false) := bitFlip_ne_self k₀ (fun _ ↦ false)
    have hφ₀_zₙ : φ₀ ≠ (fun _ ↦ true) := fun h ↦ by
      have h1 := congr_fun h ⟨1, by omega⟩; dsimp only [φ₀] at h1
      rw [bitFlip_ne _ (by simp [k₀, Fin.ext_iff])] at h1; simp at h1
    have haf2_φ : ⟪af2Ket n, φ⟫_ℂ = 0 := inner_ket_of_ne (ne_bitFlip_false_of_true_pair
      (x := af2Bitstring n) (a := ⟨0, by omega⟩) (b := ⟨2, by omega⟩)
      (by simp) (by simp) (by simp) k₀)
    have hghz_φ : ⟪ghzKet n, φ⟫_ℂ = 0 := by
      rw [ghzKet_def, inner_smul_left, inner_add_left, inner_ket_of_ne hφ₀_z₀.symm,
        inner_ket_of_ne hφ₀_zₙ.symm, add_zero, mul_zero]
    simp only [ρ₀, mixedAF2GHZDensity_def, Matrix.add_mulVec, Matrix.smul_mulVec,
      mulVec_pureStateDensity, haf2_φ, hghz_φ, zero_smul, smul_zero, add_zero]
  have hρ₀_ψ : ρ₀ *ᵥ ψ.ofLp = ((1 / 4 : ℝ) : ℂ) • ψ.ofLp := by
    simp only [ρ₀, mixedAF2GHZDensity_def, Matrix.add_mulVec, Matrix.smul_mulVec,
      mulVec_pureStateDensity, inner_af2Ket_ghzKet_eq_zero (n := n) (by omega),
      ((isNormalizedState_iff _).mpr (norm_ghzKet (n := n) (by omega))).inner_self_eq_one,
      zero_smul, smul_zero, zero_add, one_smul, ψ]; rfl
  have hL_lie : ∀ X, L ⁅ρ₀, X⁆ = ((1 / 4 : ℝ) : ℂ) * L X := fun X ↦ by
    dsimp only [L]; rw [Ring.lie_def, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hρ₀_φ, Matrix.mulVec_zero, sub_zero,
      inner_toLp_mulVec_of_isHermitian hρ₀_herm, hρ₀_ψ]
    change ⟪((1 / 4 : ℝ) : ℂ) • ψ, WithLp.toLp 2 (X *ᵥ φ.ofLp)⟫_ℂ = _
    rw [inner_smul_left, Complex.conj_ofReal]
  have hL_add (A B) : L (A + B) = L A + L B := by
    dsimp only [L]; rw [Matrix.add_mulVec]
    exact inner_add_right (𝕜 := ℂ) ψ (WithLp.toLp 2 (A *ᵥ φ.ofLp)) (WithLp.toLp 2 (B *ᵥ φ.ofLp))
  have hL_sub (A B) : L (A - B) = L A - L B := by
    dsimp only [L]; rw [Matrix.sub_mulVec]
    exact inner_sub_right (𝕜 := ℂ) ψ (WithLp.toLp 2 (A *ᵥ φ.ofLp)) (WithLp.toLp 2 (B *ᵥ φ.ofLp))
  have hL_smul (c : ℂ) (A) : L (c • A) = c * L A := by
    dsimp only [L]; rw [Matrix.smul_mulVec]
    exact inner_smul_right (𝕜 := ℂ) ψ (WithLp.toLp 2 (A *ᵥ φ.ofLp)) c
  intro hv; have hv_eq := isQLLGVelocity_iff.mp hv
  let v := ((1 + kappa ^ 2)⁻¹ : ℝ) • qLLRHS hbar kappa H ρ₀
  change v = (Complex.I / (hbar : ℂ)) • ⁅ρ₀, H⁆ + (Complex.I * (kappa : ℂ)) • ⁅ρ₀, v⁆ at hv_eq
  have hLv1 : L v = (((1 + kappa ^ 2)⁻¹ : ℝ) : ℂ) *
      ((Complex.I / (hbar : ℂ)) * (((1 / 4 : ℝ) : ℂ) * L H) -
        ((kappa : ℂ) / (hbar : ℂ)) * (((1 / 4 : ℝ) : ℂ) * (((1 / 4 : ℝ) : ℂ) * L H))) := by
    dsimp only [v]; rw [show ((1 + kappa ^ 2)⁻¹ : ℝ) • qLLRHS hbar kappa H ρ₀ =
      (((1 + kappa ^ 2)⁻¹ : ℝ) : ℂ) • qLLRHS hbar kappa H ρ₀ from by ext a b; simp]
    rw [hL_smul, qLLRHS_def, hL_sub, hL_smul, hL_smul, hL_lie H, hL_lie ⁅ρ₀, H⁆, hL_lie H]
  have hLv2 : L v = (Complex.I / (hbar : ℂ)) * (((1 / 4 : ℝ) : ℂ) * L H) +
      (Complex.I * (kappa : ℂ)) * (((1 / 4 : ℝ) : ℂ) * L v) := by
    conv_lhs => rw [hv_eq]; rw [hL_add, hL_smul, hL_smul, hL_lie H, hL_lie v]
  have h16 : (15 : ℂ) * Complex.I * (kappa : ℂ) ^ 2 * L H = 0 := by
    have hc : (1 + (kappa : ℂ) ^ 2) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 1 + kappa ^ 2).ne'
    have hcomb := hLv1.symm.trans hLv2
    rw [hLv1] at hcomb; push_cast at hcomb
    field_simp [hc, Complex.ofReal_ne_zero.mpr hhbar] at hcomb
    linear_combination -hcomb - 4 * (kappa : ℂ) * L H * Complex.I_sq
  exact inner_ghzKet_uniformSpinHamiltonian_ne_zero hn hhbar J hd_xy hmu hbx
    ((mul_eq_zero.mp h16).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hkappa))))

/-- For $n \ge 4$ spins, nonzero $\hslash, \kappa, \mu$, longitudinal DMI
($d_{ij}^x = d_{ij}^y = 0$), and transverse field ($b_x \ne 0$), no q-LL trajectory $\rho$
initialized at `mixedAF2GHZDensity n` solves q-LLG under $t \mapsto \rho(t / (1 + \kappa^2))$. -/
theorem not_isQLLGSolution_rescaled_mixedAF2GHZDensity {n : ℕ} (hn : 4 ≤ n)
    {hbar kappa J mu : ℝ} (hhbar : hbar ≠ 0) (hkappa : kappa ≠ 0)
    {d : Fin n → Fin n → SpinAxis → ℝ} (hd_xy : ∀ i j, d i j .x = 0 ∧ d i j .y = 0)
    (hmu : mu ≠ 0) {b : SpinAxis → ℝ} (hbx : b .x ≠ 0)
    {ρ ρ' : ℝ → Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hsol : IsQLLSolution hbar kappa (uniformSpinHamiltonian hbar J d mu b)
      (mixedAF2GHZDensity n) ρ) :
    ¬ IsQLLGSolution hbar kappa (uniformSpinHamiltonian hbar J d mu b) (mixedAF2GHZDensity n)
      (fun t ↦ ρ (t / (1 + kappa ^ 2))) ρ' :=
  not_isQLLGSolution_rescaled_of_not_isQLLGVelocity hsol
    (not_isQLLGVelocity_rescaled_qLLRHS_mixedAF2GHZDensity hn hhbar hkappa J hd_xy hmu hbx)

/-- Existence of a global q-LL trajectory from `mixedAF2GHZDensity n` that fails to solve q-LLG
under $t \mapsto t / (1 + \kappa^2)$ whenever $n \ge 4$, $\hslash \ne 0$, $\kappa \ne 0$,
$\mu \ne 0$, $d_{ij}^x = d_{ij}^y = 0$, and $b_x \ne 0$. -/
theorem exists_isQLLSolution_and_not_isQLLGSolution_rescaled_mixedAF2GHZDensity
    {n : ℕ} (hn : 4 ≤ n) {hbar kappa J mu : ℝ} (hhbar : hbar ≠ 0) (hkappa : kappa ≠ 0)
    {d : Fin n → Fin n → SpinAxis → ℝ} (hd : ∀ i j v, d i j v = -d j i v)
    (hd_xy : ∀ i j, d i j .x = 0 ∧ d i j .y = 0)
    (hmu : mu ≠ 0) {b : SpinAxis → ℝ} (hbx : b .x ≠ 0) :
    ∃ ρ : ℝ → Matrix (Fin n → Bool) (Fin n → Bool) ℂ,
      IsQLLSolution hbar kappa (uniformSpinHamiltonian hbar J d mu b)
        (mixedAF2GHZDensity n) ρ ∧
      ∀ ρ' : ℝ → Matrix (Fin n → Bool) (Fin n → Bool) ℂ,
        ¬ IsQLLGSolution hbar kappa (uniformSpinHamiltonian hbar J d mu b)
            (mixedAF2GHZDensity n) (fun t ↦ ρ (t / (1 + kappa ^ 2))) ρ' := by
  obtain ⟨ρ, hsol⟩ := exists_isQLLSolution_of_isHermitian hbar kappa
    (isHermitian_uniformSpinHamiltonian hbar J hd mu b)
    (isDensityMatrix_mixedAF2GHZDensity (by omega)).isHermitian
  exact ⟨ρ, hsol, fun ρ' ↦
    not_isQLLGSolution_rescaled_mixedAF2GHZDensity hn hhbar hkappa hd_xy hmu hbx hsol⟩

/-- For a pure initial state $\rho_0$, the two-spin reduced density matrix of a q-LL trajectory
at rescaled time $t / (1 + \kappa^2)$ matches that of the q-LLG trajectory at time $t$. -/
theorem twoSitePartialTrace_rescaled_pure {n : ℕ} {hbar kappa : ℝ}
    {H ρ₀ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    {ρ ρG ρG' : ℝ → Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hhbar : hbar ≠ 0) (hH : H.IsHermitian) (hρ₀ : IsPureDensityMatrix ρ₀)
    (hLL : IsQLLSolution hbar kappa H ρ₀ ρ) (hLLG : IsQLLGSolution hbar kappa H ρ₀ ρG ρG')
    (k l : Fin n) (t : ℝ) :
    twoSitePartialTrace k l (ρ (t / (1 + kappa ^ 2))) = twoSitePartialTrace k l (ρG t) := by
  have hres := hLL.to_isQLLGSolution_of_isPureDensityMatrix hhbar hH hρ₀
  rw [congr_fun (hres.unique hH hρ₀.isHermitian hLLG).1 t]

end MixedNonCoincidence

section WernerState

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Generalized Werner state $\rho_W(p, \hat\rho) = \frac{p}{|N|} I + (1 - p)\hat\rho$. -/
noncomputable def wernerState (p : ℝ) (ρHat : Matrix N N ℂ) : Matrix N N ℂ :=
  ((p / Fintype.card N : ℝ) : ℂ) • (1 : Matrix N N ℂ) + ((1 - p : ℝ) : ℂ) • ρHat
/-- Definitional formula for `Papers.arxiv_2508_21200.wernerState`. -/
lemma wernerState_def (p : ℝ) (ρHat : Matrix N N ℂ) : wernerState p ρHat =
    ((p / Fintype.card N : ℝ) : ℂ) • (1 : Matrix N N ℂ) + ((1 - p : ℝ) : ℂ) • ρHat := by rfl
@[simp, grind =]
lemma wernerState_apply (p : ℝ) (ρHat : Matrix N N ℂ) (i j : N) : wernerState p ρHat i j =
    ((p / Fintype.card N : ℝ) : ℂ) * (1 : Matrix N N ℂ) i j + ((1 - p : ℝ) : ℂ) * ρHat i j := by rfl
/-- On an $n$-qubit system, $\rho_W(p, \hat\rho) = \frac{p}{2^n}I + (1 - p)\hat\rho$. -/
theorem wernerState_qubit {n : ℕ} (p : ℝ) (ρHat : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    wernerState (N := Fin n → Bool) p ρHat =
      ((p / 2 ^ n : ℝ) : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) +
        ((1 - p : ℝ) : ℂ) • ρHat := by rw [wernerState_def]; simp

private lemma wernerState_eq_real_smul (p : ℝ) (ρHat : Matrix N N ℂ) : wernerState p ρHat =
    (p / Fintype.card N : ℝ) • (1 : Matrix N N ℂ) + (1 - p : ℝ) • ρHat := by
  ext i j; simp [RCLike.real_smul_eq_coe_mul]

/-- Over a nonempty index type $N$, $\mathrm{Tr}(\rho_W(p, \hat\rho)) = p + (1 - p)
\mathrm{Tr}(\hat\rho)$. -/
theorem trace_wernerState [Nonempty N] (p : ℝ) (ρHat : Matrix N N ℂ) :
    (wernerState p ρHat).trace = (p : ℂ) + ((1 - p : ℝ) : ℂ) * ρHat.trace := by
  have hcard : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [wernerState_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
    smul_eq_mul, smul_eq_mul]; congr 1
  have hp : (p / Fintype.card N) * (Fintype.card N : ℝ) = p := div_mul_cancel₀ p hcard
  exact_mod_cast hp
/-- Whenever $\hat\rho$ is Hermitian, `wernerState p ρHat` is Hermitian. -/
theorem isHermitian_wernerState (p : ℝ) {ρHat : Matrix N N ℂ} (hρ : ρHat.IsHermitian) :
    (wernerState p ρHat).IsHermitian := by
  rw [wernerState_def, Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hρ.eq]; simp
/-- For $0 < p \le 1$ and positive-semidefinite $\hat\rho$ on nonempty $N$, `wernerState p ρHat` is
strictly positive definite (`PosDef`). -/
theorem posDef_wernerState [Nonempty N] {p : ℝ} {ρHat : Matrix N N ℂ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hρ : ρHat.PosSemidef) : (wernerState p ρHat).PosDef := by
  rw [wernerState_eq_real_smul]
  exact (PosDef.one.smul (div_pos hp0 (Nat.cast_pos.mpr Fintype.card_pos))).add_posSemidef
    (hρ.smul (sub_nonneg.mpr hp1))
/-- For $0 < p \le 1$ and positive-semidefinite $\hat\rho$ on nonempty $N$, `wernerState p ρHat`
has full matrix rank $|N|$. -/
theorem rank_wernerState [Nonempty N] {p : ℝ} {ρHat : Matrix N N ℂ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hρ : ρHat.PosSemidef) :
    (wernerState p ρHat).rank = Fintype.card N := by
  rw [Matrix.rank, LinearMap.finrank_range_of_inj (posDef_wernerState hp0 hp1 hρ).mulVec_injective,
    Module.finrank_fintype_fun_eq_card]
/-- For $0 \le p \le 1$ and any density matrix $\hat\rho$, `wernerState p ρHat` is a density
matrix. -/
theorem isDensityMatrix_wernerState {p : ℝ} {ρHat : Matrix N N ℂ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hρ : IsDensityMatrix ρHat) :
    IsDensityMatrix (wernerState p ρHat) := by
  have : Nonempty N := hρ.nonempty
  rw [isDensityMatrix_iff]; refine ⟨?_, ?_⟩
  · rw [wernerState_eq_real_smul]
    exact (PosSemidef.one.smul (div_nonneg hp0 (Nat.cast_nonneg _))).add
      (hρ.posSemidef.smul (sub_nonneg.mpr hp1))
  · rw [trace_wernerState, hρ.trace_eq_one, mul_one]; push_cast; ring
/-- Full-rank density-matrix theorem for Werner states with $0 < p < 1$. -/
theorem isDensityMatrix_and_posDef_and_rank_wernerState {p : ℝ} {ρHat : Matrix N N ℂ}
    (hp0 : 0 < p) (hp1 : p < 1) (hρ : IsDensityMatrix ρHat) :
    IsDensityMatrix (wernerState p ρHat) ∧ (wernerState p ρHat).PosDef ∧
      (wernerState p ρHat).rank = Fintype.card N := by
  have : Nonempty N := hρ.nonempty
  exact ⟨isDensityMatrix_wernerState hp0.le hp1.le hρ,
    posDef_wernerState hp0 hp1.le hρ.posSemidef, rank_wernerState hp0 hp1.le hρ.posSemidef⟩
/-- Commutator scaling $[\rho_W(p, \hat\rho), X] = (1 - p)[\hat\rho, X]$. -/
theorem lie_wernerState_left (p : ℝ) (ρHat X : Matrix N N ℂ) :
    ⁅wernerState p ρHat, X⁆ = ((1 - p : ℝ) : ℂ) • ⁅ρHat, X⁆ := by
  rw [wernerState_def]
  simp only [Ring.lie_def, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_sub]; abel

private lemma lie_wernerState_smul (p : ℝ) (ρHat Y : Matrix N N ℂ) :
    ⁅wernerState p ρHat, ((1 - p : ℝ) : ℂ) • Y⁆ = (((1 - p) ^ 2 : ℝ) : ℂ) • ⁅ρHat, Y⁆ := by
  rw [lie_wernerState_left]
  simp only [Ring.lie_def, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_smul]
  congr 1; push_cast; ring

private lemma hasDerivAt_of_wernerState {p : ℝ} (hp : p ≠ 1) {ρHat : ℝ → Matrix N N ℂ}
    {d : ℂ} {t : ℝ} {i j : N}
    (hd : HasDerivAt (fun s ↦ wernerState p (ρHat s) i j) (((1 - p : ℝ) : ℂ) * d) t) :
    HasDerivAt (fun s ↦ ρHat s i j) d t := by
  have h1p : ((1 - p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hp.symm)
  let c₀ : ℂ := ((p / Fintype.card N : ℝ) : ℂ) * (1 : Matrix N N ℂ) i j
  have hinv := hasDerivAt_affine_complex (-(((1 - p : ℝ) : ℂ)⁻¹ * c₀)) ((1 - p : ℝ) : ℂ)⁻¹ hd
  refine (hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · dsimp only [c₀]; rw [wernerState_apply]
    calc
      ρHat s i j = ((1 - p : ℝ) : ℂ)⁻¹ * (((1 - p : ℝ) : ℂ) * ρHat s i j) :=
        (inv_mul_cancel_left₀ h1p _).symm
      _ = -(((1 - p : ℝ) : ℂ)⁻¹ * (((p / Fintype.card N : ℝ) : ℂ) * (1 : Matrix N N ℂ) i j)) +
            ((1 - p : ℝ) : ℂ)⁻¹ *
              (((p / Fintype.card N : ℝ) : ℂ) * (1 : Matrix N N ℂ) i j +
                ((1 - p : ℝ) : ℂ) * ρHat s i j) := by ring
  · exact inv_mul_cancel_left₀ h1p d

/-- Exact q-LL right-hand-side scaling for Werner states. -/
theorem qLLRHS_wernerState (hbar kappa p : ℝ) (H ρHat : Matrix N N ℂ) :
    qLLRHS hbar kappa H (wernerState p ρHat) =
      ((1 - p : ℝ) : ℂ) • qLLRHS hbar ((1 - p) * kappa) H ρHat := by
  have h2 : ⁅wernerState p ρHat, ⁅wernerState p ρHat, H⁆⁆ =
      (((1 - p) ^ 2 : ℝ) : ℂ) • ⁅ρHat, ⁅ρHat, H⁆⁆ := by
    rw [lie_wernerState_left (ρHat := ρHat) (X := H), lie_wernerState_smul]
  rw [qLLRHS_def, qLLRHS_def, h2, lie_wernerState_left, smul_sub, smul_smul, smul_smul, smul_smul,
    smul_smul]; congr 1
  · congr 1; ring
  · congr 1; push_cast; ring
/-- Forward q-LL trajectory reduction for Werner states with rescaled damping $(1 - p)\kappa$. -/
theorem IsQLLSolution.wernerState {hbar kappa p : ℝ} {H ρHat₀ : Matrix N N ℂ}
    {ρHat : ℝ → Matrix N N ℂ} (h : IsQLLSolution hbar ((1 - p) * kappa) H ρHat₀ ρHat) :
    IsQLLSolution hbar kappa H (Papers.arxiv_2508_21200.wernerState p ρHat₀)
      (fun t ↦ Papers.arxiv_2508_21200.wernerState p (ρHat t)) := by
  rw [isQLLSolution_iff_entrywise] at h ⊢
  refine ⟨congr_arg (Papers.arxiv_2508_21200.wernerState p) h.1, fun t i j ↦ ?_⟩
  rw [qLLRHS_wernerState, Matrix.smul_apply, smul_eq_mul]
  simpa only [wernerState_apply] using hasDerivAt_affine_complex
    (((p / Fintype.card N : ℝ) : ℂ) * (1 : Matrix N N ℂ) i j) ((1 - p : ℝ) : ℂ) (h.2 t i j)
/-- Exact q-LL trajectory equivalence for Werner states when $p \ne 1$. -/
theorem isQLLSolution_wernerState_iff {hbar kappa p : ℝ} (hp : p ≠ 1)
    (H ρHat₀ : Matrix N N ℂ) (ρHat : ℝ → Matrix N N ℂ) :
    IsQLLSolution hbar kappa H (wernerState p ρHat₀) (fun t ↦ wernerState p (ρHat t)) ↔
      IsQLLSolution hbar ((1 - p) * kappa) H ρHat₀ ρHat := by
  refine ⟨fun h ↦ ?_, IsQLLSolution.wernerState⟩
  have h1p : ((1 - p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hp.symm)
  rw [isQLLSolution_iff_entrywise] at h ⊢
  refine ⟨?_, fun t i j ↦ ?_⟩
  · ext i j; have hij := congr_fun (congr_fun h.1 i) j
    simp only [wernerState_apply, add_right_inj] at hij; exact mul_left_cancel₀ h1p hij
  · have hd := h.2 t i j; rw [qLLRHS_wernerState, Matrix.smul_apply, smul_eq_mul] at hd
    exact hasDerivAt_of_wernerState hp hd
/-- Uniqueness form of the Werner-state q-LL trajectory reduction \eqref{eq:werner-sol}. -/
theorem eq_wernerState_of_isQLLSolution {hbar kappa p : ℝ}
    {H ρHat₀ : Matrix N N ℂ} {ρ ρHat : ℝ → Matrix N N ℂ}
    (hρ : IsQLLSolution hbar kappa H (wernerState p ρHat₀) ρ)
    (hρHat : IsQLLSolution hbar ((1 - p) * kappa) H ρHat₀ ρHat) (t : ℝ) :
    ρ t = wernerState p (ρHat t) :=
  congr_fun (hρ.unique hρHat.wernerState) t
/-- Forward q-LLG velocity scaling for Werner states. -/
theorem IsQLLGVelocity.wernerState {hbar kappa p : ℝ} {H ρHat vHat : Matrix N N ℂ}
    (hv : IsQLLGVelocity hbar ((1 - p) * kappa) H ρHat vHat) :
    IsQLLGVelocity hbar kappa H (Papers.arxiv_2508_21200.wernerState p ρHat)
      (((1 - p : ℝ) : ℂ) • vHat) := by
  rw [isQLLGVelocity_iff] at hv ⊢
  rw [lie_wernerState_left, lie_wernerState_smul]; conv_lhs => rw [hv]
  rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]; congr 1
  · congr 1; ring
  · congr 1; push_cast; ring
/-- Exact q-LLG velocity equivalence for Werner states when $p \ne 1$. -/
theorem isQLLGVelocity_wernerState_iff {hbar kappa p : ℝ} (hp : p ≠ 1)
    (H ρHat vHat : Matrix N N ℂ) :
    IsQLLGVelocity hbar kappa H (wernerState p ρHat) (((1 - p : ℝ) : ℂ) • vHat) ↔
      IsQLLGVelocity hbar ((1 - p) * kappa) H ρHat vHat := by
  refine ⟨fun hv ↦ ?_, IsQLLGVelocity.wernerState⟩
  have h1p : ((1 - p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hp.symm)
  rw [isQLLGVelocity_iff] at hv ⊢
  rw [lie_wernerState_left, lie_wernerState_smul] at hv
  ext i j; have hij := congr_fun (congr_fun hv i) j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] at hij ⊢
  apply mul_left_cancel₀ h1p
  calc
    ((1 - p : ℝ) : ℂ) * vHat i j
      = (Complex.I / (hbar : ℂ)) * (((1 - p : ℝ) : ℂ) * ⁅ρHat, H⁆ i j) +
          (Complex.I * (kappa : ℂ)) * ((((1 - p) ^ 2 : ℝ) : ℂ) * ⁅ρHat, vHat⁆ i j) := hij
    _ = ((1 - p : ℝ) : ℂ) *
          ((Complex.I / (hbar : ℂ)) * ⁅ρHat, H⁆ i j +
            (Complex.I * (((1 - p) * kappa : ℝ) : ℂ)) * ⁅ρHat, vHat⁆ i j) := by push_cast; ring
/-- Forward q-LLG trajectory reduction for Werner states with rescaled damping $(1 - p)\kappa$. -/
theorem IsQLLGSolution.wernerState {hbar kappa p : ℝ} {H ρHat₀ : Matrix N N ℂ}
    {ρHat ρHat' : ℝ → Matrix N N ℂ}
    (h : IsQLLGSolution hbar ((1 - p) * kappa) H ρHat₀ ρHat ρHat') :
    IsQLLGSolution hbar kappa H (Papers.arxiv_2508_21200.wernerState p ρHat₀)
      (fun t ↦ Papers.arxiv_2508_21200.wernerState p (ρHat t))
      (fun t ↦ ((1 - p : ℝ) : ℂ) • ρHat' t) := by
  rw [isQLLGSolution_iff_entrywise] at h ⊢
  refine ⟨congr_arg (Papers.arxiv_2508_21200.wernerState p) h.1,
    fun t ↦ ⟨fun i j ↦ ?_, (h.2 t).2.wernerState⟩⟩
  rw [Matrix.smul_apply, smul_eq_mul]
  simpa only [wernerState_apply] using hasDerivAt_affine_complex
    (((p / Fintype.card N : ℝ) : ℂ) * (1 : Matrix N N ℂ) i j) ((1 - p : ℝ) : ℂ) ((h.2 t).1 i j)
/-- Exact q-LLG trajectory equivalence for Werner states when $p \ne 1$. -/
theorem isQLLGSolution_wernerState_iff {hbar kappa p : ℝ} (hp : p ≠ 1)
    (H ρHat₀ : Matrix N N ℂ) (ρHat ρHat' : ℝ → Matrix N N ℂ) :
    IsQLLGSolution hbar kappa H (wernerState p ρHat₀)
        (fun t ↦ wernerState p (ρHat t)) (fun t ↦ ((1 - p : ℝ) : ℂ) • ρHat' t) ↔
      IsQLLGSolution hbar ((1 - p) * kappa) H ρHat₀ ρHat ρHat' := by
  refine ⟨fun h ↦ ?_, IsQLLGSolution.wernerState⟩
  have h1p : ((1 - p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hp.symm)
  rw [isQLLGSolution_iff_entrywise] at h ⊢
  refine ⟨?_, fun t ↦ ⟨fun i j ↦ ?_,
    (isQLLGVelocity_wernerState_iff hp H (ρHat t) (ρHat' t)).mp (h.2 t).2⟩⟩
  · ext i j; have hij := congr_fun (congr_fun h.1 i) j
    simp only [wernerState_apply, add_right_inj] at hij; exact mul_left_cancel₀ h1p hij
  · have hd := (h.2 t).1 i j; rw [Matrix.smul_apply, smul_eq_mul] at hd
    exact hasDerivAt_of_wernerState hp hd
/-- Uniqueness form of the Werner-state q-LLG trajectory reduction \eqref{eq:werner-sol}. -/
theorem eq_wernerState_of_isQLLGSolution {hbar kappa p : ℝ}
    {H ρHat₀ : Matrix N N ℂ} {ρ ρ' ρHat ρHat' : ℝ → Matrix N N ℂ}
    (hH : H.IsHermitian) (hρHat₀ : ρHat₀.IsHermitian)
    (hρ : IsQLLGSolution hbar kappa H (wernerState p ρHat₀) ρ ρ')
    (hρHat : IsQLLGSolution hbar ((1 - p) * kappa) H ρHat₀ ρHat ρHat') (t : ℝ) :
    ρ t = wernerState p (ρHat t) :=
  congr_fun (hρ.unique hH (isHermitian_wernerState p hρHat₀) hρHat.wernerState).1 t
/-- Observable expectation decomposition $\mathrm{Tr}(A\,\rho_W(p, \hat\rho)) =
\frac{p}{|N|}\mathrm{Tr}(A) + (1 - p)\mathrm{Tr}(A\hat\rho)$. -/
theorem trace_mul_wernerState (p : ℝ) (A ρHat : Matrix N N ℂ) :
    (A * wernerState p ρHat).trace =
      ((p / Fintype.card N : ℝ) : ℂ) * A.trace + ((1 - p : ℝ) : ℂ) * (A * ρHat).trace := by
  rw [wernerState_def, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
/-- Low-rank observable expectation formula for a Werner state with $\hat\rho = V_1
\mathrm{diag}(\lambda_0) V_1^{\mathrm{H}}$. -/
theorem IsLowRankEigenDecomp.trace_mul_wernerState_eq_lowRankExpectation
    {r : Type*} [Fintype r] [DecidableEq r] {ρHat : Matrix N N ℂ}
    {V₁ : Matrix N r ℂ} {lam₀ : r → ℝ} (h : IsLowRankEigenDecomp ρHat V₁ lam₀)
    (p : ℝ) (A : Matrix N N ℂ) :
    (A * wernerState p ρHat).trace =
      ((p / Fintype.card N : ℝ) : ℂ) * A.trace +
        ((1 - p : ℝ) : ℂ) * lowRankExpectation A V₁ lam₀ := by
  rw [trace_mul_wernerState, h.trace_mul_eq_lowRankExpectation]

/-- Global Werner-state trajectory existence and exact decomposition: for any $0 < p < 1$,
Hermitian $H$, and density matrix $\hat\rho_0$, there exist full-rank density trajectories
$\rho$ (q-LL) and $\rho_G$ (q-LLG) initialized at $\rho_W(p, \hat\rho_0)$ together with
modified-damping $(1 - p)\kappa$ trajectories $\hat\rho, \hat\rho_G$ from $\hat\rho_0$ such that
$\rho(t) = \rho_W(p, \hat\rho(t))$ and $\rho_G(t) = \rho_W(p, \hat\rho_G(t))$ for all $t$. -/
theorem exists_wernerState_trajectories {hbar kappa p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {H ρHat₀ : Matrix N N ℂ} (hH : H.IsHermitian) (hρHat₀ : IsDensityMatrix ρHat₀) :
    ∃ (ρ ρHat ρG ρG' ρHatG ρHatG' : ℝ → Matrix N N ℂ),
      IsQLLSolution hbar kappa H (wernerState p ρHat₀) ρ ∧
      IsQLLSolution hbar ((1 - p) * kappa) H ρHat₀ ρHat ∧
      (∀ t : ℝ, ρ t = wernerState p (ρHat t) ∧
        IsDensityMatrix (ρ t) ∧ (ρ t).rank = Fintype.card N) ∧
      IsQLLGSolution hbar kappa H (wernerState p ρHat₀) ρG ρG' ∧
      IsQLLGSolution hbar ((1 - p) * kappa) H ρHat₀ ρHatG ρHatG' ∧
      (∀ t : ℝ, ρG t = wernerState p (ρHatG t) ∧
        IsDensityMatrix (ρG t) ∧ (ρG t).rank = Fintype.card N) := by
  have : Nonempty N := hρHat₀.nonempty
  obtain ⟨ρ, hρ⟩ := exists_isQLLSolution_of_isHermitian hbar kappa hH
    (isHermitian_wernerState p hρHat₀.isHermitian)
  obtain ⟨ρHat, hρHat⟩ := exists_isQLLSolution_of_isHermitian hbar ((1 - p) * kappa) hH
    hρHat₀.isHermitian
  obtain ⟨ρG, ρG', hρG⟩ := exists_isQLLGSolution_of_isHermitian hbar kappa hH
    (isHermitian_wernerState p hρHat₀.isHermitian)
  obtain ⟨ρHatG, ρHatG', hρHatG⟩ := exists_isQLLGSolution_of_isHermitian hbar ((1 - p) * kappa) hH
    hρHat₀.isHermitian
  have hW_dens : IsDensityMatrix (wernerState p ρHat₀) :=
    isDensityMatrix_wernerState hp0.le hp1.le hρHat₀
  have hW_rank : (wernerState p ρHat₀).rank = Fintype.card N :=
    rank_wernerState hp0 hp1.le hρHat₀.posSemidef
  refine ⟨ρ, ρHat, ρG, ρG', ρHatG, ρHatG', hρ, hρHat, fun t ↦ ?_, hρG, hρHatG, fun t ↦ ?_⟩
  · exact ⟨eq_wernerState_of_isQLLSolution hρ hρHat t, hρ.isDensityMatrix hH hW_dens t,
      (hρ.rank_eq hH hW_dens.isHermitian t).trans hW_rank⟩
  · exact ⟨eq_wernerState_of_isQLLGSolution hH hρHat₀.isHermitian hρG hρHatG t,
      hρG.isDensityMatrix hH hW_dens t, (hρG.rank_eq hH hW_dens.isHermitian t).trans hW_rank⟩

end WernerState

end Papers.arxiv_2508_21200
