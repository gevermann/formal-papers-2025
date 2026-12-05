module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward M. Terrell, Boyce E. Griffith, "An
   efficient and accurate semi-implicit time integration scheme for dynamics in nearly- and
   fully-incompressible hyperelastic solids", arXiv:2502.14284 (v1),
   https://arxiv.org/abs/2502.14284v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_14284.ContinuumMechanics
public import Papers.arxiv_2502_14284.ModalAnalysis
public import Papers.arxiv_2502_14284.Stability
public import Papers.arxiv_2502_14284.TimeStepping
public import Papers.arxiv_2502_14284.TruncationError

/-!
# Formal Counterexamples for Source Discrepancies (`README.md#formalization-notes`)

Provides machine-checked counterexamples under standard Lean axioms verifying the six statement
discrepancies in `arXiv:2502.14284v1` (`terrell_MSBDF2_FEBDF2.tex`) documented in
`README.md#formalization-notes`:
1. Self-referential denominator `2(1 + μ)` in Eq. (`Moduli`) (line 154).
2. Extra factor `κ` in `κ̃ ≡ κ J W^{vol}_{JJ}` (line 181 vs. line 150 and Table 1).
3. Assembled `Δt³` local truncation error coefficients in Eqs. (312), (316), (774), and (793)
   (`ρ₀ / 12` instead of `ρ₀ / 6` in all four equations, plus
   `+ P̈^{dev,n} + (1/2) p̈^n H^n - ṗ^n Ḣ^n - (1/2) p^n Ḧ^n` instead of
   `+ (1/2) P̈^{dev,n} - (1/2) p̈^n H^n - ṗ^n Ḣ^n + (1/2) p^n Ḧ^n` in Eqs. 312 and 774).
4. Extra `ρ₀` on the left-hand side `ρ₀ M_v V^{n+1}` only in Eqs. (341) and (427), and
   `K^{dev}(U^n + Δt V^{n-1})` instead of `K^{dev}(U^n + Δt V^n)` in Eq. (427).
5. Entry `(1, 2) = -2/3` instead of `-1/3` in the scalar `MSBDF2` modal matrix (line 400; see also
   missing `Δt` in entry `(1, 3)` of `A₀` on line 369).
6. Heuristic stability threshold `c ≥ ~0.75 λ` for `MSBDF2` in Section 4.2.1 (line 413), refuted
   at `c = (3/4) λ` in both the small-`Δt` regime (`9 λ Δt² < 4`) and the large-`Δt` regime
   (`64 < 9 λ Δt²`).
-/

public section

namespace Papers.arxiv_2502_14284

open Matrix

/-- **Counterexample 1 (Eq. `Moduli`, line 154)**:
For `E = 100` and `ν = 0.4`, the shear modulus `μ = E / (2(1 + ν)) = 250/7` does not satisfy the
self-referential printed equation `μ = E / (2(1 + μ))`. -/
theorem erratum_shear_modulus_printed_formula :
    let E : ℝ := 100
    let ν : ℝ := 0.4
    let μ := shearModulus E ν
    μ = 250 / 7 ∧ μ ≠ E / (2 * (1 + μ)) := by
  dsimp only
  simp only [shearModulus_apply]
  norm_num

/-- **Counterexample 2 (Line 181 vs. line 150 & Table 1)**:
For Liu's volumetric energy `W^{vol,L}(J; κ) = κ (J ln J - J + 1)` with `κ = 2` and `J = 1`,
`W^{vol,L}_{JJ}(1; 2) = 2`, so the printed expression `κ * J * W^{vol,L}_{JJ}` equals `4 ≠ 2 = κ`,
whereas the true instantaneous bulk modulus `J * W^{vol,L}_{JJ}` equals `κ = 2`. -/
theorem erratum_instantaneous_bulk_modulus_extra_kappa :
    let κ : ℝ := 2
    let J : ℝ := 1
    κ * J * liuVolEnergySecondDeriv κ J ≠ κ ∧
      instantaneousBulkModulus (liuVolEnergySecondDeriv κ J) J = κ := by
  dsimp only
  simp only [instantaneousBulkModulus_apply, liuVolEnergySecondDeriv_apply]
  norm_num

/-- **Counterexample 3 (Eqs. 312, 316, 774, 793 — printed `Δt³` LTE coefficients)**:
1. Along the exact smooth homogeneous (`B = 0`) solution `U₁(t) = (1/4) t⁴`, `V₁(t) = t³`,
   `P^{dev}₁ = 0`, `H₁ = 1`, `p₁(t) = 3 t²` (`ρ₀ = 1`, `div₀ = id`), at `t = 0` (`V₁'''(0) = 6`,
   `p₁''(0) = 6`, `H₁(0) = 1`), the exact one-step truncation error `Δt · τ(0, Δt)` equals
   `-2 Δt³` for both `MSBDF2` and `FEBDF2` (matching `(ρ₀ / 6) V₁'''(0) - (1/2) p₁''(0) H₁ = -2`),
   whereas printed Eqs. 312 & 774 (`(ρ₀ / 12) V₁''' + (1/2) p₁'' H₁`) give `(7/2) Δt³ ≠ -2 Δt³`
   and printed Eqs. 316 & 793 (`(ρ₀ / 12) V₁''' - (1/2) p₁'' H₁`) give `-(5/2) Δt³ ≠ -2 Δt³`.
2. Along the exact smooth homogeneous solution `U₂(t) = t`, `V₂(t) = 1` (`V₂''' = 0`),
   `P^{dev}₂(u) = -u²`, `H₂(u) = u²`, `p₂(t) = 1` (`p₂' = p₂'' = 0`), at `t = 0`
   (`P̈^{dev}₂(0) = -2`, `Ḧ₂(0) = 2`), the exact one-step `MSBDF2` truncation error vanishes
   identically (`0`, matching `(1/2) P̈^{dev}₂(0) + (1/2) p₂(0) Ḧ₂(0) = 0`), whereas the printed
   bracket `P̈^{dev}₂(0) - (1/2) p₂(0) Ḧ₂(0)` in Eqs. 312 & 774 gives `-3 Δt³ ≠ 0`. -/
theorem erratum_bdf2_truncation_coefficients {Δt : ℝ} (hΔt : Δt ≠ 0) :
    let divId := ContinuousLinearMap.id ℝ ℝ
    let U₁ : ℝ → ℝ := fun s => (1 / 4 : ℝ) * s ^ 4
    let V₁ : ℝ → ℝ := fun s => s ^ 3
    let Pdev₁ : ℝ → ℝ := fun _ => 0
    let H₁ : ℝ → ℝ := fun _ => 1
    let p₁ : ℝ → ℝ := fun s => 3 * s ^ 2
    let U₂ : ℝ → ℝ := fun s => s
    let V₂ : ℝ → ℝ := fun _ => 1
    let Pdev₂ : ℝ → ℝ := fun u => -(u ^ 2)
    let H₂ : ℝ → ℝ := fun u => u ^ 2
    let p₂ : ℝ → ℝ := fun _ => 1
    (∀ s : ℝ, deriv U₁ s = V₁ s ∧
      (1 : ℝ) • deriv V₁ s = divId (Pdev₁ (U₁ s)) + divId (p₁ s • H₁ (U₁ s))) ∧
    Δt * msbdf2TruncationResidual 1 divId Pdev₁ H₁ U₁ V₁ 0 p₁ 0 Δt = -2 * Δt ^ 3 ∧
    Δt * febdf2TruncationResidual 1 divId Pdev₁ H₁ U₁ V₁ 0 p₁ 0 Δt = -2 * Δt ^ 3 ∧
    Δt ^ 3 * ((1 / 12 : ℝ) * 6 + (0 + (1 / 2 : ℝ) * 6 * 1 - 0 - 0)) ≠ -2 * Δt ^ 3 ∧
    Δt ^ 3 * ((1 / 12 : ℝ) * 6 - (0 + (1 / 2 : ℝ) * 6 * 1 + 0 + 0)) ≠ -2 * Δt ^ 3 ∧
    (∀ s : ℝ, deriv U₂ s = V₂ s ∧
      (1 : ℝ) • deriv V₂ s = divId (Pdev₂ (U₂ s)) + divId (p₂ s • H₂ (U₂ s))) ∧
    Δt * msbdf2TruncationResidual 1 divId Pdev₂ H₂ U₂ V₂ 0 p₂ 0 Δt = 0 ∧
    Δt ^ 3 * (-2 + (1 / 2 : ℝ) * 0 * 0 - 0 - (1 / 2 : ℝ) * 1 * 2) ≠ 0 := by
  dsimp only
  have h2 : 2 * Δt ≠ 0 := mul_ne_zero two_ne_zero hΔt
  have hdt3 : Δt ^ 3 ≠ 0 := pow_ne_zero 3 hΔt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    refine ⟨?_, ?_⟩
    · have hd : HasDerivAt (fun r : ℝ => (1 / 4 : ℝ) * r ^ 4) ((1 / 4 : ℝ) * (4 * s ^ 3 * 1)) s :=
        ((hasDerivAt_id s).pow 4).const_mul (1 / 4 : ℝ)
      rw [hd.deriv]
      ring
    · have hd : HasDerivAt (fun r : ℝ => r ^ 3) (3 * s ^ 2 * 1) s := (hasDerivAt_id s).pow 3
      rw [hd.deriv]
      simp only [ContinuousLinearMap.id_apply, smul_eq_mul]
      ring
  · simp only [msbdf2TruncationResidual_apply, bdf2Rate_apply, ab2Extrapolate_apply,
      ContinuousLinearMap.id_apply, Pi.zero_apply, smul_eq_mul]
    field_simp [h2]
    ring
  · simp only [febdf2TruncationResidual_apply, bdf2Rate_apply,
      ContinuousLinearMap.id_apply, Pi.zero_apply, smul_eq_mul]
    field_simp [h2]
    ring
  · intro h
    apply hdt3
    linarith
  · intro h
    apply hdt3
    linarith
  · intro s
    refine ⟨deriv_id s, ?_⟩
    rw [deriv_const]
    simp only [ContinuousLinearMap.id_apply, smul_eq_mul]
    ring
  · simp only [msbdf2TruncationResidual_apply, bdf2Rate_apply, ab2Extrapolate_apply,
      ContinuousLinearMap.id_apply, Pi.zero_apply, smul_eq_mul]
    field_simp [h2]
    ring
  · intro h
    apply hdt3
    linarith

/-- **Counterexample 4 (Eqs. 341 & 427 — extra LHS `ρ₀` factor & `V^{n-1}` predictor typo)**:
1. For `ρ₀ = 2`, `M_v = 1`, `K^{dev} = K^{vol} = 0`, and `Δt = 1`, the free-streaming constant
   velocity trajectory `V^{n+1} = V^n = V^{n-1} = ![1]` (`U^{n+1} = ![2], U^n = ![1], U^{n-1} = 0`)
   satisfies both `IsLinearMSBDF2Recurrence` and `IsLinearFEBDF2Recurrence`, whereas multiplying
   only the left-hand side by `ρ₀` (`ρ₀ M_v V^{n+1} = (4/3) M_v V^n - (1/3) M_v V^{n-1}`) fails.
2. In Eq. 427, replacing the Forward Euler predictor `U^n + Δt V^n` by `U^n + Δt V^{n-1}` at
   `Δt = 1, λ = 1` shifts the `- (2/3) Δt² λ` term from entry `(0, 0)` to entry `(0, 1)`,
   disagreeing with `febdf2ModalM0 1 1` (Eq. 440). -/
theorem erratum_linearized_recurrence_typos :
    let Mv : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Kzero : Matrix (Fin 1) (Fin 1) ℝ := 0
    let v : Fin 1 → ℝ := ![1]
    IsLinearMSBDF2Recurrence Mv Kzero Kzero 1 v v v ![2] ![1] ![0] ∧
    IsLinearFEBDF2Recurrence Mv Kzero Kzero 1 v v v ![2] ![1] ![0] ∧
    ((2 : ℝ) • (Mv *ᵥ v)) 0 ≠ ((4 / 3 : ℝ) • (Mv *ᵥ v) - (1 / 3 : ℝ) • (Mv *ᵥ v)) 0 ∧
    febdf2ModalM0 1 1 0 0 ≠ (4 / 3 : ℝ) ∧
    febdf2ModalM0 1 1 0 1 ≠ -(1 / 3 : ℝ) - (2 / 3 : ℝ) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [isLinearMSBDF2Recurrence_iff]
    refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;>
      simp only [Matrix.one_mulVec, Matrix.zero_mulVec, Pi.smul_apply, Pi.sub_apply,
        Pi.add_apply, smul_eq_mul] <;>
      norm_num
  · rw [isLinearFEBDF2Recurrence_iff]
    refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;>
      simp only [Matrix.one_mulVec, Matrix.zero_mulVec, Pi.smul_apply, Pi.sub_apply,
        Pi.add_apply, smul_eq_mul] <;>
      norm_num
  · simp only [Matrix.one_mulVec, Pi.smul_apply, Pi.sub_apply, Matrix.cons_val_zero, smul_eq_mul]
    norm_num
  · rw [febdf2ModalM0_apply]
    change (2 / 3 : ℝ) * (2 - 1 ^ 2 * 1) ≠ 4 / 3
    norm_num
  · rw [febdf2ModalM0_apply]
    change -(1 / 3 : ℝ) ≠ -(1 / 3 : ℝ) - (2 / 3 : ℝ)
    norm_num

/-- **Counterexample 5 (Line 400, scalar MSBDF2 matrix entry `(1,2)`)**:
With `λ = 0`, `c = 0`, and `Δt = 1`, the scalar MSBDF2 matrix printed on line 400 with `-2/3` in
entry `(1,2)` fails to preserve the constant-velocity equilibrium `[1, 1, 0, 0]ᵀ`, whereas
`msbdf2ModalM0` with the true BDF2 coefficient `-1/3` preserves `[1, 1, 0, 0]ᵀ`. -/
theorem erratum_msbdf2_scalar_matrix_entry_neg_two_thirds :
    let y : Fin 4 → ℝ := ![1, 1, 0, 0]
    let M0Printed : Matrix (Fin 4) (Fin 4) ℝ :=
      !![(4 / 3 : ℝ), -(2 / 3 : ℝ), 0, 0;
         1, 0, 0, 0;
         0, 0, (4 / 3 : ℝ), -(1 / 3 : ℝ);
         0, 0, 1, 0]
    (M0Printed *ᵥ y) 0 ≠ y 0 ∧ (msbdf2ModalM0 1 0 *ᵥ y) = y := by
  dsimp only
  refine ⟨?_, ?_⟩
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    norm_num
  · ext i
    fin_cases i <;>
      simp [msbdf2ModalM0_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    norm_num

/-- **Counterexample 6 (Section 4.2.1, line 413 — false `c ≥ ~0.75 λ` MSBDF2 stability claim)**:
Line 413 states that for `MSBDF2`, if `c ≥ ~0.75 λ`, `|ω| < 1` and stability is ensured for all
time step sizes. At `c = (3/4) λ` (`λ > 0`), this fails in BOTH small-`Δt` and large-`Δt` regimes:
1. For every `0 < Δt` with `9 λ Δt² < 4`, `G_{MS}(Δt, λ, (3/4) λ)` has a complex eigenvalue
   `ω ∈ ℂ` with `‖ω‖ > 1`.
2. For every `Δt` with `64 < 9 λ Δt²`, `G_{MS}(Δt, λ, (3/4) λ)` has a real eigenvalue `ω < -1`.
3. Consequently, all-`Δt` spectral stability (even in the weak sense `‖ω‖ ≤ 1`) is false at
   `c = (3/4) λ`. -/
theorem erratum_msbdf2_stability_threshold_three_quarters_lam {lam : ℝ} (hlam : 0 < lam) :
    let c := (3 / 4 : ℝ) * lam
    (∀ Δt : ℝ, 0 < Δt → 9 * lam * Δt ^ 2 < 4 →
      ∃ ω : ℂ, 1 < ‖ω‖ ∧
        (ω • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
          (msbdf2ModalAmp Δt lam c).map (algebraMap ℝ ℂ)).det = 0) ∧
    (∀ Δt : ℝ, 64 < 9 * lam * Δt ^ 2 →
      ∃ ω : ℝ, ω < -1 ∧
        (ω • (1 : Matrix (Fin 4) (Fin 4) ℝ) - msbdf2ModalAmp Δt lam c).det = 0) ∧
    ¬ (∀ Δt : ℝ, 0 < Δt → ∀ ω : ℂ,
        (ω • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
          (msbdf2ModalAmp Δt lam c).map (algebraMap ℝ ℂ)).det = 0 →
        ‖ω‖ ≤ 1) := by
  dsimp only
  set c := (3 / 4 : ℝ) * lam
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hclt : c < lam := by dsimp only [c]; linarith
  refine ⟨?_, ?_, ?_⟩
  · intro Δt hΔt hsmall9
    apply msbdf2_small_dt_unstable_of_lt_lam hΔt hc hclt
    dsimp only [c]
    nlinarith
  · intro Δt hlarge9
    apply msbdf2_exists_real_unstable_eigenvalue hc
    dsimp only [c]
    linarith
  · intro hall
    set Δt := 1 / (2 * Real.sqrt lam)
    have hsqrt : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
    have hΔt : 0 < Δt := div_pos one_pos (mul_pos two_pos hsqrt)
    have hsmall : c ^ 2 * Δt ^ 2 < lam - c := by
      have hdt2 : lam * Δt ^ 2 = 1 / 4 := by
        dsimp only [Δt]
        rw [div_pow, mul_pow, Real.sq_sqrt hlam.le]
        field_simp [hlam.ne']
        ring
      dsimp only [c]
      nlinarith
    obtain ⟨ω, hω_gt, heig⟩ := msbdf2_small_dt_unstable_of_lt_lam hΔt hc hclt hsmall
    linarith [hall Δt hΔt ω heig]

/-- Parameter-free concrete witness at `λ = 1`, `c = 3/4` refuting `c = 0.75 λ` stability at both
small step `Δt = 1/2` (`∃ ω ∈ ℂ, ‖ω‖ > 1`) and large step `Δt = 3` (`∃ ω ∈ ℝ, ω < -1`). -/
theorem erratum_msbdf2_three_quarters_concrete :
    (∃ ω : ℂ, 1 < ‖ω‖ ∧
      (ω • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        (msbdf2ModalAmp (1 / 2) 1 (3 / 4)).map (algebraMap ℝ ℂ)).det = 0) ∧
    (∃ ω : ℝ, ω < -1 ∧
      (ω • (1 : Matrix (Fin 4) (Fin 4) ℝ) - msbdf2ModalAmp 3 1 (3 / 4)).det = 0) := by
  have h := erratum_msbdf2_stability_threshold_three_quarters_lam one_pos
  dsimp only at h
  have hc_eq : (3 / 4 : ℝ) * 1 = 3 / 4 := by ring
  rw [hc_eq] at h
  exact ⟨h.1 (1 / 2) (by norm_num) (by norm_num), h.2.1 3 (by norm_num)⟩

end Papers.arxiv_2502_14284
