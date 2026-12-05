module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Gioia, Anton A. Burkov, Taylor L.
   Hughes, "No-go theorem for single time-reversal invariant symmetry-protected Dirac fermions
   in 3+1d", arXiv:2508.19329 (v1), https://arxiv.org/abs/2508.19329. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19329.MatrixPauliTools

/-!
# Time-Reversal-Broken Converse Models (`sec:TbrokenWeyl`, `sec:nonsymDirac`, `app:nonsymDirac`)

Formalization of Sections 4.3.1–4.3.2 and Appendix B (`sec:TbrokenWeyl`, `sec:nonsymDirac`,
`app:nonsymDirac`) of `arXiv:2508.19329v1` under standard Lean axioms:

1. TR-broken 2-band Weyl semimetal `hWSM Q` (`eq:TbrokenWeyl`): TR breaking for every `2 × 2`
   unitary, exact 2-node locus in `[0, 2π)³` and `[-π, π]³`, opposite Weyl chiralities `±1` at
   `(0, 0, Q)` and `(0, 0, π - Q)`, and anomalous Hall conductivity `(π - 2Q) / (4π²)`.
2. Non-symmorphic TR-broken 4-band Dirac semimetal `hDSMOf`, `hDSMPaper` (`eq:nonsymdirac`),
   `hDSMRepairedPerturbed`, and `hDSMRepaired`: screw unitary `c2zScrew`, counterexample and
   repair for the `±1/2 sin(k_z) σˣ sᶻ` sign discrepancy, determinant and quartic identities,
   unique Dirac node at `0` in `[-π, π]³`, Weyl splitting along `(0, 0, k_z)` and gap opening
   for `δ > 1`, and absence of any `4 × 4` spin-`1/2` TR symmetry.
-/

public section

namespace Papers.arxiv_2508_19329

open Complex Matrix
open scoped Kronecker Matrix

/-! ## 1. Planar Mass `m_W` and TR-Broken Weyl Semimetal `H_WSM` (`sec:TbrokenWeyl`) -/

/-- Planar lattice mass `m_W(k) = 2 - cos k_x - cos k_y`. -/
noncomputable def mW (k : Fin 3 → ℝ) : ℝ := 2 - Real.cos (k 0) - Real.cos (k 1)
theorem mW_def (k : Fin 3 → ℝ) : mW k = 2 - Real.cos (k 0) - Real.cos (k 1) := (rfl)

theorem mW_nonneg (k : Fin 3 → ℝ) : 0 ≤ mW k := by
  dsimp only [mW]; linarith [Real.cos_le_one (k 0), Real.cos_le_one (k 1)]

theorem mW_eq_zero_iff (k : Fin 3 → ℝ) :
    mW k = 0 ↔ (∃ m : ℤ, k 0 = m * (2 * Real.pi)) ∧ (∃ m : ℤ, k 1 = m * (2 * Real.pi)) := by
  have h0 := Real.cos_le_one (k 0); have h1 := Real.cos_le_one (k 1)
  refine ⟨fun hm => ⟨(cos_eq_one_iff_int _).mp (by dsimp only [mW] at hm; linarith),
    (cos_eq_one_iff_int _).mp (by dsimp only [mW] at hm; linarith)⟩, fun ⟨hk0, hk1⟩ => ?_⟩
  simp [mW, (cos_eq_one_iff_int _).mpr hk0, (cos_eq_one_iff_int _).mpr hk1]; norm_num

/-- Minimal TR-broken `2`-band Weyl semimetal Bloch Hamiltonian `H_WSM(Q)` (`eq:TbrokenWeyl`). -/
noncomputable def hWSM (Q : ℝ) : BlochHamiltonian 3 2 where
  toFun k :=
    TauCeti.pauli ![Real.sin (k 0), Real.sin (k 1), Real.sin Q - Real.sin (k 2) + mW k]
  continuous_toFun := continuous_pi fun i => continuous_pi fun j => by
    fin_cases i <;> fin_cases j <;> simp only [TauCeti.pauli_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mW] <;> fun_prop
  isHermitian k := TauCeti.isHermitian_pauli _
  periodic k i := by simp only [mW, sin_add_two_pi_coord, cos_add_two_pi_coord]

@[simp] theorem hWSM_apply (Q : ℝ) (k : Fin 3 → ℝ) : hWSM Q k =
    TauCeti.pauli ![Real.sin (k 0), Real.sin (k 1), Real.sin Q - Real.sin (k 2) + mW k] :=
  (rfl)

theorem hWSM_sq (Q : ℝ) (k : Fin 3 → ℝ) :
    hWSM Q k ^ 2 = ((Real.sin (k 0) ^ 2 + Real.sin (k 1) ^ 2 +
      (Real.sin Q - Real.sin (k 2) + mW k) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [sq, hWSM_apply, TauCeti.pauli_mul_self]; congr 2; simp [dotProduct, Fin.sum_univ_three, sq]

theorem hWSM_breaks_tr (Q : ℝ) (UT : Matrix.unitaryGroup (Fin 2) ℂ) :
    ¬ HasTimeReversalSymm (hWSM Q) UT := by
  intro hTR
  obtain ⟨c, hc⟩ := (hWSM Q).twoBand_trim_eq_scalar hTR (isTRIM_pi_single (0 : Fin 3))
  have htr : ((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace = 0 := by
    rw [← hc, hWSM_apply]; exact TauCeti.trace_pauli _
  simp only [trace_smul, trace_one, smul_eq_mul, mul_eq_zero, Complex.ofReal_eq_zero] at htr
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0)
    (show hWSM Q (Pi.single 0 Real.pi) = 0 by
      rw [hc, htr.resolve_right (by norm_num), Complex.ofReal_zero, zero_smul])
  simp only [hWSM_apply, TauCeti.pauli_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, mW, Pi.single_apply, Fin.reduceEq, ↓reduceIte,
    Real.cos_pi, Real.cos_zero, Real.sin_zero, sub_zero, Matrix.zero_apply,
    Complex.ofReal_eq_zero] at h00
  linarith [Real.neg_one_le_sin Q]

private theorem hWSM_node_coords {Q : ℝ} {k : Fin 3 → ℝ}
    (h : Real.sin (k 0) ^ 2 + Real.sin (k 1) ^ 2 +
      (Real.sin Q - Real.sin (k 2) + mW k) ^ 2 = 0) :
    Real.sin (k 0) = 0 ∧ Real.sin (k 1) = 0 ∧ Real.sin Q - Real.sin (k 2) + mW k = 0 := by
  have s0 := sq_nonneg (Real.sin (k 0)); have s1 := sq_nonneg (Real.sin (k 1))
  have s2 := sq_nonneg (Real.sin Q - Real.sin (k 2) + mW k)
  exact ⟨sq_eq_zero_iff.mp (by nlinarith), sq_eq_zero_iff.mp (by nlinarith),
    sq_eq_zero_iff.mp (by nlinarith)⟩

theorem hWSM_node_iff_Ico {Q : ℝ} (hQ0 : 0 ≤ Q) (hQpi : Q < Real.pi / 2) {k : Fin 3 → ℝ}
    (hk : ∀ i, k i ∈ Set.Ico 0 (2 * Real.pi)) :
    ¬ (hWSM Q).HasGapAt k 0 ↔ k = ![0, 0, Q] ∨ k = ![0, 0, Real.pi - Q] := by
  rw [(hWSM Q).not_hasGapAt_zero_iff_sq (hWSM_sq Q k)]
  refine ⟨fun hsum => ?_, by rintro (rfl | rfl) <;> (simp [mW, Real.sin_pi_sub]; norm_num)⟩
  obtain ⟨hs0, hs1, hs2⟩ := hWSM_node_coords hsum
  have hsinQ := Real.sin_nonneg_of_nonneg_of_le_pi hQ0 (by linarith [Real.pi_pos])
  have hk0 : k 0 = 0 := (sin_eq_zero_Ico (hk 0) hs0).resolve_right fun h => by
    simp [mW, h, Real.cos_pi] at hs2; linarith [Real.cos_le_one (k 1), Real.sin_le_one (k 2)]
  have hk1 : k 1 = 0 := (sin_eq_zero_Ico (hk 1) hs1).resolve_right fun h => by
    simp [mW, hk0, h, Real.cos_pi] at hs2; linarith [Real.sin_le_one (k 2)]
  have hm0 : mW k = 0 := by simp [mW, hk0, hk1]; norm_num
  rcases sin_eq_sin_Ico hQ0 hQpi (hk 2) (by linarith) with h2 | h2 <;>
    [left; right] <;> (ext i; fin_cases i <;> assumption)

theorem hWSM_node_iff_Icc {Q : ℝ} (hQ0 : 0 < Q) (hQpi : Q < Real.pi / 2) {k : Fin 3 → ℝ}
    (hk : ∀ i, k i ∈ Set.Icc (-Real.pi) Real.pi) :
    ¬ (hWSM Q).HasGapAt k 0 ↔ k = ![0, 0, Q] ∨ k = ![0, 0, Real.pi - Q] := by
  rw [(hWSM Q).not_hasGapAt_zero_iff_sq (hWSM_sq Q k)]
  refine ⟨fun hsum => ?_, by rintro (rfl | rfl) <;> (simp [mW, Real.sin_pi_sub]; norm_num)⟩
  obtain ⟨hs0, hs1, hs2⟩ := hWSM_node_coords hsum
  have hsinQ : 0 < Real.sin Q := Real.sin_pos_of_pos_of_lt_pi hQ0 (by linarith [Real.pi_pos])
  obtain ⟨h0, h1⟩ := xy_zero_of_sin_cos_lt_two (hk 0) (hk 1) hs0 hs1
    (by dsimp only [mW] at hs2; linarith [Real.sin_le_one (k 2)])
  have hsz : Real.sin (k 2) = Real.sin Q := by
    simp only [mW, h0, h1, Real.cos_zero] at hs2; linarith
  rcases lt_or_ge (k 2) 0 with hz | hz
  · have hp : 0 ≤ Real.sin (-k 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (x := -k 2) (by linarith) (by linarith [(hk 2).1])
    rw [Real.sin_neg] at hp; linarith
  · rcases le_or_gt (k 2) (Real.pi / 2) with hz2 | hz2
    · have h2 := Real.strictMonoOn_sin.injOn ⟨by linarith [Real.pi_pos], hz2⟩
        ⟨by linarith [Real.pi_pos], hQpi.le⟩ hsz
      left; ext i; fin_cases i <;> assumption
    · have h2 : k 2 = Real.pi - Q := by
        have := Real.strictMonoOn_sin.injOn (x₁ := Real.pi - k 2) (x₂ := Q)
          ⟨by linarith [(hk 2).2, Real.pi_pos], by linarith⟩
          ⟨by linarith [Real.pi_pos], hQpi.le⟩ (by rw [Real.sin_pi_sub, hsz])
        linarith
      right; ext i; fin_cases i <;> assumption

private theorem hWSM_hasFDerivAt (Q s : ℝ) :
    HasFDerivAt (hWSM Q).toFun (diagWeylCLM (-Real.cos s)) ![0, 0, s] := by
  let k₀ : Fin 3 → ℝ := ![0, 0, s]
  have hc {i : Fin 3} (hi : k₀ i = 0) :
      HasFDerivAt (fun k => Real.cos (k i)) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) k₀ := by
    simpa [k₀, hi] using hasDerivAt_cos_coord i k₀
  have hs2 : HasFDerivAt (fun k => Real.sin (k 2)) (Real.cos s • coordCLM 2) k₀ := by
    simpa [k₀] using hasDerivAt_sin_coord 2 k₀
  have h2 : HasFDerivAt (fun k => Real.sin Q - Real.sin (k 2) + mW k)
      ((-Real.cos s) • coordCLM 2) k₀ := by
    refine HasFDerivAt.of_isLittleOTVS (((hs2.isLittleOTVS.neg_left.add
      (hc (i := 0) rfl).isLittleOTVS.neg_left).add
        (hc (i := 1) rfl).isLittleOTVS.neg_left).congr_left fun k => ?_)
    simp only [mW, k₀, Pi.add_apply, Pi.neg_apply, smul_apply, zero_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  exact (hasFDerivAt_pauli_vec (by simpa [k₀] using hasDerivAt_sin_coord 0 k₀)
    (by simpa [k₀] using hasDerivAt_sin_coord 1 k₀) h2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun k => (hWSM_apply Q k).symm)

theorem hWSM_weyl_left {Q : ℝ} (hQ0 : 0 ≤ Q) (hQpi : Q < Real.pi / 2) :
    ∃ L : (Fin 3 → ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ,
      HasFDerivAt (hWSM Q).toFun L ![0, 0, Q] ∧
      IsTwoBandWeylLinearization (Matrix.diagonal ![1, 1, -Real.cos Q]) L ∧
      weylChirality (weylVelocity (L : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)) = -1 := by
  have hc : 0 < Real.cos Q := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hQ0], hQpi⟩
  exact ⟨diagWeylCLM (-Real.cos Q), hWSM_hasFDerivAt Q Q, diagWeylCLM_lin (-Real.cos Q),
    weylChirality_diagWeylCLM_neg (by linarith)⟩

theorem hWSM_weyl_right {Q : ℝ} (hQ0 : 0 ≤ Q) (hQpi : Q < Real.pi / 2) :
    ∃ L : (Fin 3 → ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ,
      HasFDerivAt (hWSM Q).toFun L ![0, 0, Real.pi - Q] ∧
      IsTwoBandWeylLinearization (Matrix.diagonal ![1, 1, Real.cos Q]) L ∧
      weylChirality (weylVelocity (L : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  have hc : 0 < Real.cos Q := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hQ0], hQpi⟩
  exact ⟨diagWeylCLM (Real.cos Q),
    (show diagWeylCLM (-Real.cos (Real.pi - Q)) = diagWeylCLM (Real.cos Q) by
      simp [Real.cos_pi_sub]) ▸ hWSM_hasFDerivAt Q (Real.pi - Q),
    diagWeylCLM_lin (Real.cos Q), weylChirality_diagWeylCLM_pos hc⟩

/-- Anomalous Hall conductivity per `z`-layer `σ_H = (π - 2Q) / (4π²)` of `H_WSM`. -/
noncomputable def hallConductivityWSM (Q : ℝ) : ℝ := (Real.pi - 2 * Q) / (4 * Real.pi ^ 2)
theorem hallConductivityWSM_def (Q : ℝ) :
    hallConductivityWSM Q = (Real.pi - 2 * Q) / (4 * Real.pi ^ 2) := (rfl)

theorem hWSM_hall_conductivity (Q : ℝ) :
    let qR := Real.pi - Q; let qL := Q
    (qR - qL) / (4 * Real.pi ^ 2) = hallConductivityWSM Q := by dsimp [hallConductivityWSM]; ring

/-! ## 2. Non-Symmorphic TR-Broken Dirac Semimetal `H_DSM` (`sec:nonsymDirac`) -/

private theorem isHermitian_dsm_terms (c₀ c₁ c₂ c₃ c₄ c₅ : ℝ) :
    ((c₀ : ℂ) • kron4 pauliI pauliX + (c₁ : ℂ) • kron4 pauliI pauliY +
      (c₂ : ℂ) • kron4 pauliI pauliZ + (c₃ : ℂ) • kron4 pauliY pauliZ +
      (c₄ : ℂ) • kron4 pauliX pauliZ + (c₅ : ℂ) • kron4 pauliZ pauliZ).IsHermitian :=
  (((((isHermitian_real_smul (kron4_isHermitian isHermitian_pauliI isHermitian_pauliX) _).add
    (isHermitian_real_smul (kron4_isHermitian isHermitian_pauliI isHermitian_pauliY) _)).add
    (isHermitian_real_smul (kron4_isHermitian isHermitian_pauliI isHermitian_pauliZ) _)).add
    (isHermitian_real_smul (kron4_isHermitian isHermitian_pauliY isHermitian_pauliZ) _)).add
    (isHermitian_real_smul (kron4_isHermitian isHermitian_pauliX isHermitian_pauliZ) _)).add
    (isHermitian_real_smul (kron4_isHermitian isHermitian_pauliZ isHermitian_pauliZ) _)

/-- Non-symmorphic TR-broken Dirac semimetal `H_DSM(σ_s)` parameterized by the sign `σ_s`
of `(1/2) sin(k_z) σˣ sᶻ` (`σ_s = 1` in `eq:nonsymdirac`, `σ_s = -1` from Fourier transform). -/
noncomputable def hDSMOf (σs : ℝ) : BlochHamiltonian 3 4 where
  toFun k := (Real.sin (k 0) : ℂ) • kron4 pauliI pauliX +
    (Real.sin (k 1) : ℂ) • kron4 pauliI pauliY + (mW k : ℂ) • kron4 pauliI pauliZ +
    (((Real.cos (k 2) - 1) / 2 : ℝ) : ℂ) • kron4 pauliY pauliZ +
    ((σs * Real.sin (k 2) / 2 : ℝ) : ℂ) • kron4 pauliX pauliZ +
    (Real.sin (k 0) : ℂ) • kron4 pauliZ pauliZ
  continuous_toFun := continuous_pi fun _ => continuous_pi fun _ => by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mW]; fun_prop
  isHermitian k := isHermitian_dsm_terms _ _ _ _ _ _
  periodic k i := by simp only [mW, sin_add_two_pi_coord, cos_add_two_pi_coord]

@[simp] theorem hDSMOf_apply (σs : ℝ) (k : Fin 3 → ℝ) :
    hDSMOf σs k = (Real.sin (k 0) : ℂ) • kron4 pauliI pauliX +
      (Real.sin (k 1) : ℂ) • kron4 pauliI pauliY + (mW k : ℂ) • kron4 pauliI pauliZ +
      (((Real.cos (k 2) - 1) / 2 : ℝ) : ℂ) • kron4 pauliY pauliZ +
      ((σs * Real.sin (k 2) / 2 : ℝ) : ℂ) • kron4 pauliX pauliZ +
      (Real.sin (k 0) : ℂ) • kron4 pauliZ pauliZ := (rfl)

/-- Momentum-space `4`-band DSM Hamiltonian from `eq:nonsymdirac` (`+ 1/2 sin k_z σˣ sᶻ`). -/
noncomputable def hDSMPaper : BlochHamiltonian 3 4 := hDSMOf 1
theorem hDSMPaper_def : hDSMPaper = hDSMOf 1 := (rfl)

/-- Repaired `4`-band non-symmorphic DSM Hamiltonian (`- 1/2 sin k_z σˣ sᶻ`) with optional
symmetry-preserving mass `δ s^z`. -/
noncomputable def hDSMRepairedPerturbed (δ : ℝ) : BlochHamiltonian 3 4 where
  toFun k := (Real.sin (k 0) : ℂ) • kron4 pauliI pauliX +
    (Real.sin (k 1) : ℂ) • kron4 pauliI pauliY + ((mW k + δ : ℝ) : ℂ) • kron4 pauliI pauliZ +
    (((Real.cos (k 2) - 1) / 2 : ℝ) : ℂ) • kron4 pauliY pauliZ -
    ((Real.sin (k 2) / 2 : ℝ) : ℂ) • kron4 pauliX pauliZ +
    (Real.sin (k 0) : ℂ) • kron4 pauliZ pauliZ
  continuous_toFun := continuous_pi fun _ => continuous_pi fun _ => by
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mW]; fun_prop
  isHermitian k := by
    convert isHermitian_dsm_terms (Real.sin (k 0)) (Real.sin (k 1)) (mW k + δ)
      ((Real.cos (k 2) - 1) / 2) (-(Real.sin (k 2) / 2)) (Real.sin (k 0)) using 2
    simp only [Complex.ofReal_neg, neg_smul, sub_eq_add_neg]
  periodic k i := by simp only [mW, sin_add_two_pi_coord, cos_add_two_pi_coord]

@[simp] theorem hDSMRepairedPerturbed_apply (δ : ℝ) (k : Fin 3 → ℝ) :
    hDSMRepairedPerturbed δ k = (Real.sin (k 0) : ℂ) • kron4 pauliI pauliX +
      (Real.sin (k 1) : ℂ) • kron4 pauliI pauliY + ((mW k + δ : ℝ) : ℂ) • kron4 pauliI pauliZ +
      (((Real.cos (k 2) - 1) / 2 : ℝ) : ℂ) • kron4 pauliY pauliZ -
      ((Real.sin (k 2) / 2 : ℝ) : ℂ) • kron4 pauliX pauliZ +
      (Real.sin (k 0) : ℂ) • kron4 pauliZ pauliZ := (rfl)

/-- Repaired `4`-band non-symmorphic DSM Hamiltonian `H_DSM` (`δ = 0`). -/
noncomputable def hDSMRepaired : BlochHamiltonian 3 4 := hDSMRepairedPerturbed 0
theorem hDSMRepaired_def : hDSMRepaired = hDSMRepairedPerturbed 0 := (rfl)
theorem hDSMRepaired_eq_hDSMOf : hDSMRepaired = hDSMOf (-1) := by
  ext k i j; simp [hDSMRepaired_def]; ring

/-- Sublattice half-translation screw matrix `T(kz) = !![0, 1; exp(i kz), 0]`. -/
noncomputable def screwT (kz : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(0 : ℂ), 1; Complex.exp (I * kz), 0]
theorem screwT_def (kz : ℝ) : screwT kz = !![(0 : ℂ), 1; Complex.exp (I * kz), 0] := (rfl)

theorem screwT_unitary (kz : ℝ) : screwT kz * star (screwT kz) = 1 := by
  have hexp : Complex.exp (I * kz) * (starRingEnd ℂ) (Complex.exp (I * kz)) = 1 := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]; simp
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [screwT, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose, hexp]

theorem screwT_conj_pauli (kz : ℝ) :
    (screwT kz * pauliI * star (screwT kz) = pauliI) ∧
    (screwT kz * pauliZ * star (screwT kz) = -pauliZ) ∧
    (screwT kz * pauliX * star (screwT kz) =
      (Real.cos kz : ℂ) • pauliX + (Real.sin kz : ℂ) • pauliY) ∧
    (screwT kz * pauliY * star (screwT kz) =
      (Real.sin kz : ℂ) • pauliX - (Real.cos kz : ℂ) • pauliY) := by
  have hexp : Complex.exp (I * kz) = (Real.cos kz : ℂ) + (Real.sin kz : ℂ) * I := by
    rw [mul_comm I, Complex.exp_mul_I]; simp
  have hU := screwT_unitary kz
  refine ⟨by rw [pauliI_eq_one, mul_one, hU], ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [screwT, pauliZ_eq_of, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.star_eq_conjTranspose]
    simpa [screwT, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose] using
      congrFun (congrFun hU 1) 1
  · ext i j; fin_cases i <;> fin_cases j <;> simp [screwT, pauliX_eq_of, pauliY_eq_of,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose, hexp,
      -Complex.ofReal_cos, -Complex.ofReal_sin]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [screwT, pauliX_eq_of, pauliY_eq_of,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose, hexp,
      -Complex.ofReal_cos, -Complex.ofReal_sin] <;> linear_combination -(Real.sin kz : ℂ) * I_sq

theorem screwT_conj_xy (kz : ℝ) (a b : ℂ) :
    screwT kz * (a • pauliX + b • pauliY) * star (screwT kz) =
      (a * (Real.cos kz : ℂ) + b * (Real.sin kz : ℂ)) • pauliX +
      (a * (Real.sin kz : ℂ) - b * (Real.cos kz : ℂ)) • pauliY := by
  obtain ⟨_, _, hTX, hTY⟩ := screwT_conj_pauli kz
  rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, hTX, hTY]
  module

/-- Non-symmorphic screw rotation unitary `C₂^z(kz) = i (T(kz) ⊗ s^z)`. -/
noncomputable def c2zScrew (kz : ℝ) : Matrix.unitaryGroup (Fin 4) ℂ :=
  ⟨I • kron4 (screwT kz) pauliZ, by
    rw [mem_unitaryGroup_iff, star_smul, Complex.star_def, Complex.conj_I, kron4_star,
      smul_mul_smul_comm, kron4_mul, screwT_unitary kz, show star pauliZ = pauliZ from
        isHermitian_pauliZ.eq, pauliZ_sq, ← pauliI_eq_one, kron4_one, mul_neg, I_mul_I, neg_neg,
      one_smul]⟩
theorem c2zScrew_coe (kz : ℝ) :
    (c2zScrew kz : Matrix (Fin 4) (Fin 4) ℂ) = I • kron4 (screwT kz) pauliZ := (rfl)

theorem c2zScrew_conj_kron4 (kz : ℝ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (c2zScrew kz : Matrix (Fin 4) (Fin 4) ℂ) * kron4 A B *
      star (c2zScrew kz : Matrix (Fin 4) (Fin 4) ℂ) =
      kron4 (screwT kz * A * star (screwT kz)) (pauliZ * B * pauliZ) := by
  rw [c2zScrew_coe, star_smul, Complex.star_def, Complex.conj_I, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, kron4_star, kron4_mul,
    kron4_mul, show star pauliZ = pauliZ from isHermitian_pauliZ.eq]

/-- **Erratum 4 Counterexample**: `hDSMPaper` fails `C₂^z` symmetry at `k = (0, 0, π/2)`. -/
theorem hDSMPaper_fails_c2zScrew :
    let k : Fin 3 → ℝ := ![0, 0, Real.pi / 2]
    (c2zScrew (k 2) : Matrix (Fin 4) (Fin 4) ℂ) * hDSMPaper k *
      star (c2zScrew (k 2) : Matrix (Fin 4) (Fin 4) ℂ) ≠ hDSMPaper ![-k 0, -k 1, k 2] := by
  intro k h; obtain ⟨_, _, hTX, hTY⟩ := screwT_conj_pauli (Real.pi / 2)
  have hHk : hDSMPaper k = (-(1 / 2 : ℂ)) • kron4 pauliY pauliZ +
      (1 / 2 : ℂ) • kron4 pauliX pauliZ := by
    rw [hDSMPaper_def, hDSMOf_apply]; ext a b; simp [k, mW]; ring
  rw [show hDSMPaper ![-k 0, -k 1, k 2] = hDSMPaper k by simp [hDSMPaper_def, k], hHk,
    show k 2 = Real.pi / 2 from rfl] at h
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, c2zScrew_conj_kron4, hTX, hTY,
    show pauliZ * pauliZ * pauliZ = pauliZ by rw [pauliZ_sq, pauliI_eq_one, one_mul],
    Real.cos_pi_div_two, Real.sin_pi_div_two, Complex.ofReal_zero, Complex.ofReal_one,
    zero_smul, one_smul, zero_add, sub_zero] at h
  have h02 := congrArg Complex.re
    (congrFun (congrFun h (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2))))
      (finProdFinEquiv ((1 : Fin 2), (0 : Fin 2))))
  simp [kron4_def, pauliX_eq_of, pauliY_eq_of, pauliZ_eq_of] at h02; norm_num at h02

/-- **Erratum 4 Repair**: `hDSMRepairedPerturbed δ` satisfies `C₂^z` everywhere. -/
theorem hDSMRepairedPerturbed_c2zScrew (δ : ℝ) (k : Fin 3 → ℝ) :
    (c2zScrew (k 2) : Matrix (Fin 4) (Fin 4) ℂ) * hDSMRepairedPerturbed δ k *
      star (c2zScrew (k 2) : Matrix (Fin 4) (Fin 4) ℂ) =
      hDSMRepairedPerturbed δ ![-k 0, -k 1, k 2] := by
  obtain ⟨hTI, hTZ, _, _⟩ := screwT_conj_pauli (k 2)
  have hZ : pauliZ * pauliZ * pauliZ = pauliZ := by rw [pauliZ_sq, pauliI_eq_one, one_mul]
  have hX : pauliZ * pauliX * pauliZ = -pauliX := by simpa [p4CommSign_def] using pauli4_conj 3 1
  have hY : pauliZ * pauliY * pauliZ = -pauliY := by simpa [p4CommSign_def] using pauli4_conj 3 2
  let a := -(Real.sin (k 2) / 2); let b := (Real.cos (k 2) - 1) / 2
  have hinner : (a : ℂ) • (screwT (k 2) * pauliX * star (screwT (k 2))) +
      (b : ℂ) • (screwT (k 2) * pauliY * star (screwT (k 2))) =
      (a : ℂ) • pauliX + (b : ℂ) • pauliY := by
    rw [← smul_mul_assoc, ← mul_smul_comm, ← smul_mul_assoc, ← mul_smul_comm,
      ← add_mul, ← mul_add, screwT_conj_xy]; congr 1
    · congr 1; exact_mod_cast (by dsimp [a, b]; ring :
        a * Real.cos (k 2) + b * Real.sin (k 2) = a)
    · congr 1; exact_mod_cast (by dsimp [a, b]; nlinarith [Real.sin_sq_add_cos_sq (k 2)] :
        a * Real.sin (k 2) - b * Real.cos (k 2) = b)
  have hform (x y : ℝ) (hc : Real.cos x = Real.cos (k 0) ∧ Real.cos y = Real.cos (k 1)) :
      hDSMRepairedPerturbed δ ![x, y, k 2] = (Real.sin x : ℂ) • kron4 pauliI pauliX +
        (Real.sin y : ℂ) • kron4 pauliI pauliY +
        ((mW k + δ : ℝ) : ℂ) • kron4 pauliI pauliZ +
        kron4 ((a : ℂ) • pauliX + (b : ℂ) • pauliY) pauliZ +
        (Real.sin x : ℂ) • kron4 pauliZ pauliZ := by
    rw [hDSMRepairedPerturbed_apply, kron4_add_left, kron4_smul_left, kron4_smul_left]
    simp only [a, b, mW, hc.1, hc.2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Complex.ofReal_neg, neg_smul]; module
  have hk : hDSMRepairedPerturbed δ k = hDSMRepairedPerturbed δ ![k 0, k 1, k 2] :=
    congrArg _ (funext fun i => by fin_cases i <;> rfl)
  rw [hk, hform (k 0) (k 1) ⟨rfl, rfl⟩, hform (-k 0) (-k 1) ⟨Real.cos_neg _, Real.cos_neg _⟩]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, c2zScrew_conj_kron4, hTI, hTZ, hX,
    hY, hZ, kron4_neg_left, kron4_neg_right, smul_neg, neg_smul, Real.sin_neg, Complex.ofReal_neg]
  rw [hinner]

theorem hDSMRepaired_c2zScrew (k : Fin 3 → ℝ) :
    (c2zScrew (k 2) : Matrix (Fin 4) (Fin 4) ℂ) * hDSMRepaired k *
      star (c2zScrew (k 2) : Matrix (Fin 4) (Fin 4) ℂ) = hDSMRepaired ![-k 0, -k 1, k 2] :=
  hDSMRepairedPerturbed_c2zScrew 0 k

theorem hDSMRepairedPerturbed_det_sq (δ : ℝ) (k : Fin 3 → ℝ) :
    (hDSMRepairedPerturbed δ k).det ^ 2 =
      (((((Real.sin (k 0) ^ 2 + Real.sin (k 1) ^ 2 + (mW k + δ) ^ 2 +
        (Real.sin (k 0) ^ 2 + (1 - Real.cos (k 2)) / 2)) ^ 2 -
        4 * (mW k + δ) ^ 2 * (Real.sin (k 0) ^ 2 + (1 - Real.cos (k 2)) / 2)) : ℝ) : ℂ) ^ 2) := by
  let a : ℝ := mW k + δ
  let v : Fin 3 → ℝ := ![-Real.sin (k 2) / 2, (Real.cos (k 2) - 1) / 2, Real.sin (k 0)]
  let M₂ : Matrix (Fin 2) (Fin 2) ℂ := (a : ℂ) • pauliI + TauCeti.pauli v
  let A : Matrix (Fin 4) (Fin 4) ℂ :=
    (Real.sin (k 0) : ℂ) • k4 0 1 + (Real.sin (k 1) : ℂ) • k4 0 2
  have hM₂ : M₂ = (a : ℂ) • pauliI + (((-Real.sin (k 2) / 2 : ℝ) : ℂ)) • pauliX +
      (((Real.cos (k 2) - 1) / 2 : ℝ) : ℂ) • pauliY + (Real.sin (k 0) : ℂ) • pauliZ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M₂, v, TauCeti.pauli_apply, pauliI_eq_one,
      pauliX_eq_of, pauliY_eq_of, pauliZ_eq_of]; ring
  have hsplit : hDSMRepairedPerturbed δ k = A + kron4 M₂ pauliZ := by
    rw [hDSMRepairedPerturbed_apply, hM₂, kron4_add_left, kron4_add_left, kron4_add_left,
      kron4_smul_left, kron4_smul_left, kron4_smul_left, kron4_smul_left]
    simp only [A, k4_def, pauli4_zero, pauli4_one, pauli4_two, Complex.ofReal_div,
      Complex.ofReal_neg, Complex.ofReal_ofNat, a]; module
  have hanti : A * kron4 M₂ pauliZ + kron4 M₂ pauliZ * A = 0 := by
    have hz (B : Matrix (Fin 2) (Fin 2) ℂ) : kron4 B 0 = 0 := by ext i j; simp [kron4_def]
    simp only [A, k4_def, pauli4_zero, pauli4_one, pauli4_two, add_mul, mul_add, smul_mul_assoc,
      mul_smul_comm, kron4_mul, pauliI_eq_one, one_mul, mul_one]
    rw [show ∀ x y z w : Matrix (Fin 4) (Fin 4) ℂ, (x + y) + (z + w) = (x + z) + (y + w) by
        intros; abel, ← smul_add, ← smul_add, ← kron4_add_right, ← kron4_add_right,
      add_comm (pauliX * pauliZ), pauliZ_mul_pauliX_add, pauliY_mul_pauliZ_add]
    simp only [hz, smul_zero, add_zero]
  have hAsq : A ^ 2 =
      ((Real.sin (k 0) ^ 2 + Real.sin (k 1) ^ 2 : ℝ) : ℂ) • kron4 pauliI pauliI := by
    rw [sum2_sq_of_clifford _ _ (k4_sq 0 1) (k4_sq 0 2) (k4_anticomm (by decide)), ← kron4_one]
  have hvv : v ⬝ᵥ v = Real.sin (k 0) ^ 2 + (1 - Real.cos (k 2)) / 2 := by
    simp only [v, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; linarith [Real.sin_sq_add_cos_sq (k 2)]
  have hM2sq : M₂ ^ 2 = ((a ^ 2 + (Real.sin (k 0) ^ 2 + (1 - Real.cos (k 2)) / 2) : ℝ) : ℂ) •
      pauliI + TauCeti.pauli ((2 * a) • v) := by
    dsimp only [M₂]; rw [pauliI_eq_one, sq, add_mul, mul_add, mul_add, smul_mul_smul_comm,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one, TauCeti.pauli_mul_self, hvv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply, Complex.ofReal_add,
      Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_mul] <;> ring
  let X : ℝ := Real.sin (k 0) ^ 2 + Real.sin (k 1) ^ 2 + a ^ 2 +
    (Real.sin (k 0) ^ 2 + (1 - Real.cos (k 2)) / 2)
  have hHsq : hDSMRepairedPerturbed δ k ^ 2 =
      kron4 ((X : ℂ) • pauliI + TauCeti.pauli ((2 * a) • v)) pauliI := by
    rw [hsplit, sq_add_noncomm, hanti, add_zero, hAsq,
      show kron4 M₂ pauliZ ^ 2 = kron4 (M₂ ^ 2) pauliI by rw [sq, sq, kron4_mul, pauliZ_sq],
      hM2sq, ← kron4_smul_left, ← kron4_add_left, ← add_assoc, ← add_smul]
    congr 3; dsimp [X]; push_cast; ring
  rw [← det_pow, hHsq, det_kron4_pauliI_right]; congr 1
  rw [pauliI_eq_one, Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    TauCeti.pauli_apply, Matrix.of_apply, Pi.smul_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.zero_ne_one, Fin.zero_ne_one.symm, ↓reduceIte, mul_one, mul_zero,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hvvC : (v 0 : ℂ) ^ 2 + (v 1 : ℂ) ^ 2 + (v 2 : ℂ) ^ 2 =
      ((Real.sin (k 0) ^ 2 + (1 - Real.cos (k 2)) / 2 : ℝ) : ℂ) :=
    by exact_mod_cast (by simpa [dotProduct, Fin.sum_univ_three, sq] using hvv)
  calc _ = (X : ℂ) ^ 2 - 4 * (a : ℂ) ^ 2 * ((v 0 : ℂ) ^ 2 + (v 1 : ℂ) ^ 2 + (v 2 : ℂ) ^ 2) :=
        by linear_combination 4 * (a : ℂ) ^ 2 * (v 1 : ℂ) ^ 2 * I_sq
    _ = _ := by rw [hvvC]; dsimp only [X, a]; push_cast; ring

theorem hDSMRepairedPerturbed_node_iff (δ : ℝ) (k : Fin 3 → ℝ) :
    ¬ (hDSMRepairedPerturbed δ).HasGapAt k 0 ↔
      Real.sin (k 0) = 0 ∧ Real.sin (k 1) = 0 ∧
        (mW k + δ) ^ 2 = Real.sin (k 0) ^ 2 + (1 - Real.cos (k 2)) / 2 := by
  rw [(hDSMRepairedPerturbed δ).not_hasGapAt_zero_iff_det k,
    ← sq_eq_zero_iff (a := (hDSMRepairedPerturbed δ k).det), hDSMRepairedPerturbed_det_sq,
    sq_eq_zero_iff, Complex.ofReal_eq_zero]
  set S := Real.sin (k 0) ^ 2 + Real.sin (k 1) ^ 2
  set a := mW k + δ; set d2 := Real.sin (k 0) ^ 2 + (1 - Real.cos (k 2)) / 2
  rw [show (S + a ^ 2 + d2) ^ 2 - 4 * a ^ 2 * d2 =
    S * (S + 2 * a ^ 2 + 2 * d2) + (a ^ 2 - d2) ^ 2 by ring]
  refine ⟨fun h0 => ?_, fun ⟨h0, h1, ha⟩ => by simp [S, h0, h1, ha]⟩
  have hS : 0 ≤ S := by positivity
  have hd2 : 0 ≤ d2 := add_nonneg (sq_nonneg _) (by linarith [Real.cos_le_one (k 2)])
  have hS0 : S = 0 := by nlinarith [sq_nonneg S, sq_nonneg (a ^ 2 - d2)]
  rw [hS0, zero_mul, zero_add] at h0
  exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (Real.sin (k 1))]),
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (Real.sin (k 0))]),
    by linarith [sq_eq_zero_iff.mp h0]⟩

theorem hDSMRepaired_unique_node (k : Fin 3 → ℝ) :
    ¬ hDSMRepaired.HasGapAt k 0 ↔ ∀ i : Fin 3, ∃ m : ℤ, k i = m * (2 * Real.pi) := by
  rw [hDSMRepaired_def, hDSMRepairedPerturbed_node_iff, add_zero]; constructor
  · rintro ⟨hs0, hs1, hm⟩
    have hm_le : mW k ^ 2 ≤ 1 := by
      rw [hm, hs0]; norm_num; linarith [Real.neg_one_le_cos (k 2)]
    have h01 : mW k = 0 := by
      rcases cos_eq_one_or_neg_one_of_sin_eq_zero hs0 with h0 | h0 <;>
        rcases cos_eq_one_or_neg_one_of_sin_eq_zero hs1 with h1 | h1 <;>
        norm_num [mW, h0, h1] at hm_le
      simp [mW, h0, h1]; norm_num
    obtain ⟨hk0, hk1⟩ := (mW_eq_zero_iff k).mp h01
    intro i; fin_cases i <;> [exact hk0; exact hk1;
      exact (cos_eq_one_iff_int (k 2)).mp (by rw [h01, hs0] at hm; linarith)]
  · intro hk
    have hsin (i : Fin 3) : Real.sin (k i) = 0 := by
      obtain ⟨m, hm⟩ := hk i; rw [hm, sin_int_two_pi]
    refine ⟨hsin 0, hsin 1, ?_⟩
    rw [(mW_eq_zero_iff k).mpr ⟨hk 0, hk 1⟩, (cos_eq_one_iff_int _).mpr (hk 2), hsin 0]; norm_num

theorem hDSMRepaired_unique_node_Icc {k : Fin 3 → ℝ}
    (hk : ∀ i, k i ∈ Set.Icc (-Real.pi) Real.pi) : ¬ hDSMRepaired.HasGapAt k 0 ↔ k = 0 := by
  rw [hDSMRepaired_unique_node k]
  refine ⟨fun h => funext fun i => ?_, fun h i => ⟨0, by simp [h]⟩⟩
  exact eq_zero_of_cos_eq_one_of_mem_Icc (hk i) ((cos_eq_one_iff_int (k i)).mpr (h i))

theorem hDSMRepairedPerturbed_axis_node_iff (δ kz : ℝ) :
    ¬ (hDSMRepairedPerturbed δ).HasGapAt ![0, 0, kz] 0 ↔ Real.sin (kz / 2) ^ 2 = δ ^ 2 := by
  rw [hDSMRepairedPerturbed_node_iff]
  have hhalf : Real.sin (kz / 2) ^ 2 = (1 - Real.cos kz) / 2 := by
    have := Real.cos_two_mul (kz / 2); rw [show 2 * (kz / 2) = kz by ring] at this
    linarith [Real.sin_sq_add_cos_sq (kz / 2)]
  simp [mW, hhalf, eq_comm]; norm_num

theorem hDSMRepairedPerturbed_gapped {δ : ℝ} (hδ : 1 < δ) :
    (hDSMRepairedPerturbed δ).IsGapped 0 := by
  intro k; by_contra hgap
  obtain ⟨hs0, _, hm⟩ := (hDSMRepairedPerturbed_node_iff δ k).mp hgap
  have : 1 < (mW k + δ) ^ 2 := by nlinarith [mW_nonneg k]
  have : Real.sin (k 0) ^ 2 + (1 - Real.cos (k 2)) / 2 ≤ 1 := by
    rw [hs0]; linarith [Real.neg_one_le_cos (k 2)]
  linarith

theorem hDSMRepaired_breaks_tr (UT : Matrix.unitaryGroup (Fin 4) ℂ) :
    ¬ HasTimeReversalSymm hDSMRepaired UT := by
  intro hTR; let U : Matrix (Fin 4) (Fin 4) ℂ := UT
  let T (M : Matrix (Fin 4) (Fin 4) ℂ) := U * M.map star * star U
  have hTmul (A B) : T (A * B) = T A * T B := by
    have hm : (A * B).map star = A.map star * B.map star := by ext i j; simp [Matrix.mul_apply]
    simp only [T, hm, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U, mem_unitaryGroup_iff'.mp UT.2, one_mul]
  have hTtr (A) : (T A).trace = star A.trace := by
    rw [show (T A).trace = (star U * (U * A.map star)).trace from Matrix.trace_mul_comm _ _,
      ← Matrix.mul_assoc, mem_unitaryGroup_iff'.mp UT.2, one_mul]; simp [Matrix.trace, star_sum]
  have hTsmul (c : ℂ) (A) : T (c • A) = star c • T A := by
    simp only [T, show (c • A).map star = star c • A.map star by ext; simp,
      mul_smul_comm, smul_mul_assoc]
  let IZ := kron4 pauliI pauliZ; let IY := kron4 pauliI pauliY; let IX := kron4 pauliI pauliX
  have hkz0 (x y : ℝ) : hDSMRepaired ![x, y, 0] = (Real.sin x : ℂ) • IX +
      (Real.sin y : ℂ) • IY + ((2 - Real.cos x - Real.cos y : ℝ) : ℂ) • IZ +
      (Real.sin x : ℂ) • kron4 pauliZ pauliZ := by
    simp only [hDSMRepaired_def, hDSMRepairedPerturbed_apply, mW, IX, IY, IZ, Real.cos_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.sin_zero]; norm_num
  have htr_at (x y : ℝ) : T (hDSMRepaired ![x, y, 0]) = hDSMRepaired ![-x, -y, 0] := by
    have hneg3 : -(![x, y, 0] : Fin 3 → ℝ) = ![-x, -y, 0] := by ext i; fin_cases i <;> simp
    simpa only [hneg3] using hTR.2 ![x, y, 0]
  have hIZ : T IZ = IZ := by
    have hk := htr_at Real.pi 0
    simp only [hkz0, Real.sin_pi, Real.sin_zero, Real.sin_neg, Real.cos_pi, Real.cos_zero,
      Real.cos_neg, Complex.ofReal_zero, zero_smul, zero_add, add_zero] at hk
    norm_num at hk; rw [hTsmul, Complex.star_def, Complex.conj_ofNat] at hk
    exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) hk
  have hIY : T IY = -IY := by
    have hk := htr_at Real.pi (Real.pi / 2)
    simp only [hkz0, Real.sin_pi, Real.sin_pi_div_two, Real.sin_neg, Real.cos_pi,
      Real.cos_pi_div_two, Real.cos_neg, Complex.ofReal_zero, zero_smul, zero_add, add_zero,
      T, map_star_add, mul_add, add_mul] at hk
    norm_num at hk; change T _ + T _ = _ at hk
    rw [hTsmul, Complex.star_def, Complex.conj_ofNat, hIZ] at hk
    simpa [← Complex.ofReal_neg] using add_right_cancel hk
  have hIX : T IX = IX := by
    have hp : IX = (-I) • (IY * IZ) := by
      dsimp only [IX, IY, IZ]; rw [kron4_mul, pauliI_sq, pauliY_mul_pauliZ, kron4_smul_right,
        smul_smul, neg_mul, I_mul_I, neg_neg, one_smul]
    rw [hp, hTsmul, hTmul, hIY, hIZ, Complex.star_def, map_neg, Complex.conj_I, neg_neg,
      neg_mul, smul_neg, ← neg_smul]
  have htr_p := congrArg Matrix.trace ((hTmul IX (hDSMRepaired ![Real.pi / 2, 0, 0])).trans
    (by rw [hIX, htr_at (Real.pi / 2) 0]))
  simp only [hTtr, hkz0, Real.sin_pi_div_two, Real.sin_zero, Real.sin_neg, Real.cos_pi_div_two,
    Real.cos_zero, Real.cos_neg, Complex.ofReal_zero, zero_smul, add_zero] at htr_p
  norm_num at htr_p
  simp only [IX, IZ, mul_add, mul_neg, Matrix.trace_add, Matrix.trace_neg, kron4_mul,
    pauliI_eq_one, one_mul, kron4_trace,
    show (pauliX * pauliX).trace = 2 from by simp [Matrix.trace, pauliX_eq_of]; norm_num,
    show (pauliX * pauliZ).trace = 0 from by simp [Matrix.trace, pauliX_eq_of, pauliZ_eq_of],
    show (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 from by simp] at htr_p
  norm_num [Complex.star_def, Complex.conj_ofNat] at htr_p

theorem hDSMOf_quartic_id (σs : ℝ) (k : Fin 3 → ℝ) :
    let s : ℝ := Real.sin (k 0) ^ 2 + Real.sin (k 1) ^ 2
    let r : ℝ := ((Real.cos (k 2) - 1) / 2) ^ 2 + (σs * Real.sin (k 2) / 2) ^ 2 +
      Real.sin (k 0) ^ 2
    let a : ℝ := s + mW k ^ 2 + r
    hDSMOf σs k ^ 2 * ((2 * a : ℂ) • 1 - hDSMOf σs k ^ 2) =
      ((s ^ 2 + 2 * s * (mW k ^ 2 + r) + (mW k ^ 2 - r) ^ 2 : ℝ) : ℂ) • 1 := by
  intro s r a
  let b1 := (Real.cos (k 2) - 1) / 2; let b2 := σs * Real.sin (k 2) / 2; let b3 := Real.sin (k 0)
  let Z := k4 0 3
  let K := (Real.sin (k 0) : ℂ) • k4 0 1 + (Real.sin (k 1) : ℂ) • k4 0 2 +
    (b1 : ℂ) • k4 2 3 + (b2 : ℂ) • k4 1 3 + (b3 : ℂ) • k4 3 3
  let Bp := (b1 : ℂ) • k4 2 0 + (b2 : ℂ) • k4 1 0 + (b3 : ℂ) • k4 3 0
  have hKsq : K ^ 2 = ((s + r : ℝ) : ℂ) • 1 := by
    simpa only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ← add_assoc, K, s, r, b1, b2, b3, add_assoc] using k4_fin_sum_sq ![0, 0, 2, 1, 3]
      ![1, 2, 3, 3, 3] ![Real.sin (k 0), Real.sin (k 1), b1, b2, b3] (fun i j hij => by
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide)
  have hBpsq : Bp ^ 2 = (r : ℂ) • 1 := by
    simpa only [Bp, r, b1, b2, b3, add_assoc] using k4_sum3_sq 2 0 1 0 3 0 (by decide) b1 b2 b3
  have hH : hDSMOf σs k = K + (mW k : ℂ) • Z := by
    rw [hDSMOf_apply]; simp only [K, Z, k4_def, pauli4_zero, pauli4_one, pauli4_two,
      pauli4_three, b1, b2, b3]; module
  have hz (u : Fin 4) : Z * k4 u 3 = k4 u 0 ∧ k4 u 3 * Z = k4 u 0 := by
    simp only [Z, k4_def, kron4_mul, pauli4_zero, pauli4_three, pauliI_eq_one, one_mul, mul_one,
      pauliZ_sq, and_self]
  have ha1 : Z * k4 0 1 = -(k4 0 1 * Z) := eq_neg_of_add_eq_zero_left (k4_anticomm (by decide))
  have ha2 : Z * k4 0 2 = -(k4 0 2 * Z) := eq_neg_of_add_eq_zero_left (k4_anticomm (by decide))
  have hanti : Z * K + K * Z = (2 : ℂ) • Bp := by
    simp only [K, Z, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, ha1, ha2, (hz 2).1,
      (hz 2).2, (hz 1).1, (hz 1).2, (hz 3).1, (hz 3).2, Bp]; module
  have hsq : hDSMOf σs k ^ 2 - (a : ℂ) • 1 = (2 * mW k : ℂ) • Bp := by
    rw [hH, sq_add_noncomm K ((mW k : ℂ) • Z), hKsq, mul_smul_comm, smul_mul_assoc, ← smul_add,
      add_comm (K * Z), hanti, sq, smul_mul_smul_comm, k4_sq 0 3,
      show a = s + mW k ^ 2 + r from rfl]; push_cast; simp only [add_smul]; module
  rw [show hDSMOf σs k ^ 2 * ((2 * a : ℂ) • 1 - hDSMOf σs k ^ 2) =
      ((a : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) ^ 2 - (hDSMOf σs k ^ 2 - (a : ℂ) • 1) ^ 2 by
      simp only [sq, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, one_mul, mul_one, smul_smul]
      module, sq, smul_mul_smul_comm, one_mul,
    show (hDSMOf σs k ^ 2 - (a : ℂ) • 1) ^ 2 = ((4 * mW k ^ 2 * r : ℝ) : ℂ) • 1 by
      rw [hsq, sq, smul_mul_smul_comm, ← sq Bp, hBpsq, smul_smul]; congr 1; push_cast; ring,
    ← sub_smul]
  congr 1; dsimp only [a]; push_cast; ring

end Papers.arxiv_2508_19329
