module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marlies Pirner, "A consistent non-linear
   Fokker-Planck model for a gas mixture of polyatomic molecules", arXiv:2501.04029 (v1),
   https://arxiv.org/abs/2501.04029v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04029.HTheorem

/-!
# Fokker–Planck Model for a Monoatomic and Polyatomic Gas Mixture

Formalization of Section 6 of Marlies Pirner, *"A consistent non-linear
Fokker-Planck model for a gas mixture of polyatomic molecules"*, `arXiv:2501.04029v1` (2024), for
a monoatomic species (`l₁ = 0`) and a polyatomic species (`l₂` internal degrees of freedom),
proved under standard Lean axioms.

## Main declarations

* Monoatomic (`l₁ = 0`) reductions: `mono_maxwellian_eq`, `mono_maxwellian_indep_theta`,
  `mono_fpCollisionTerm_eq_velOnly`, `mono_fpCollisionRHS_eq_velOnly`,
  `mono_internalEnergyBalance`, `pairDissipation_mono_left_indep_theta`, and
  `interSpeciesDissipation_mono_left_indep_theta`.
* BGK relaxation (`\eqref{kin_TempESapp}`) and moments (`l₂ : ℕ`): `monoPolyTempBGKRHS`,
  `integral_monoPolyTempBGKRHS_eq_zero`, `integral_vel_smul_monoPolyTempBGKRHS`,
  `integral_total_energy_monoPolyTempBGKRHS`,
  `integral_eta_norm_sq_mul_monoPolyTempBGKRHS_totalTemp`, and
  `integral_eta_norm_sq_mul_monoPolyTempBGKRHS`.
* Mixture closure (`\eqref{contemp3}`–`\eqref{temp}`), conservation, positivity, and H-theorems:
  `monoPolyLambda12`, `d_mul_monoPolyLambda12`, `monoPolyLambda12_eq_interTemp12`,
  `monoPoly_conservation`, `monoPolyLambda12_pos`, `monoPoly_positivity`,
  `monoPoly_hTheorem_tempClosure_le_zero`, `monoPoly_hTheorem_tempClosure_eq_zero_iff`,
  `monoMono_hTheorem_le_zero`, and `monoMono_hTheorem_eq_zero_iff`.

## Source correspondence and errata

* Maxwellians `M₂, \widetilde{M}_2`: `maxwellian d l₂` supplies the `d`-dimensional translational
  normalization omitted on `\sqrt{2\pi \Lambda_2 / m_2}` and `\sqrt{2\pi T_2 / m_2}`.
* BGK relaxation `\eqref{kin_TempESapp}` and `|\eta|^2` moment: formalized for general `l₂ : ℕ`
  (`\eqref{Tenapp}` sets `l₂ = 2`), with `|\eta|^2` moment `(l₂ / m₂) ((c₂₂ n₂ / Z₂^r) n₂ (Λ₂ -
  Θ₂) + c₂₁ n₁ n₂ (T₂₁ - Θ₂))` (`integral_eta_norm_sq_mul_monoPolyTempBGKRHS`), matching `n₂ Θ₂`
  and `T₂ - Θ₂`.
* Mixture temperature `\eqref{contemp3}` vs. `\eqref{temp}`: `monoPolyLambda12` retains `d * T₁^t`
  so total energy is conserved (`monoPoly_conservation`); for `l₁ = 0`, `interSpeciesDissipation`
  is independent of `Θ₁, Θ₁₂` (`monoPoly_hTheorem_tempClosure_*`, `monoMono_hTheorem_*`).
-/

public section

noncomputable section

namespace Papers.arxiv_2501_04029

open MeasureTheory Real KineticTheory
open scoped ContDiff RealInnerProductSpace

/-! ### 1. Monoatomic species (`l₁ = 0`) reductions -/

/-- For `l₁ = 0`, `maxwellian d 0` reduces to `n₁ * shiftedGaussian d u₁ (T₁_t / m₁) z.1`. -/
theorem mono_maxwellian_eq {d : ℕ} (n₁ m₁ : ℝ) (u₁ : EuclideanSpace ℝ (Fin d)) (T₁_t Θ : ℝ)
    (z : PhaseSpace d 0) :
    maxwellian d 0 n₁ m₁ u₁ T₁_t Θ z = n₁ * shiftedGaussian d u₁ (T₁_t / m₁) z.1 :=
  maxwellian_zero_internal d n₁ m₁ u₁ T₁_t Θ z

/-- Complete independence of `maxwellian d 0` from its internal temperature argument `Θ`. -/
theorem mono_maxwellian_indep_theta {d : ℕ} (n₁ m₁ : ℝ) (u₁ : EuclideanSpace ℝ (Fin d))
    (Λ Θ Θ' : ℝ) : maxwellian d 0 n₁ m₁ u₁ Λ Θ = maxwellian d 0 n₁ m₁ u₁ Λ Θ' :=
  funext fun z ↦ by rw [mono_maxwellian_eq, mono_maxwellian_eq]

/-- On `PhaseSpace d 0`, `fpEtaDivOp` vanishes so `fpCollisionTerm` uses only `fpVelDivOp`. -/
theorem mono_fpCollisionTerm_eq_velOnly {d : ℕ} (c nOther m₁ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (Λ Θ nM : ℝ) (f₁ : PhaseSpace d 0 → ℝ) (z : PhaseSpace d 0) :
    fpCollisionTerm c nOther m₁ u Λ Θ nM f₁ z =
      c * nOther * fpVelDivOp (Λ / m₁) (maxwellian d 0 nM m₁ u Λ Θ) f₁ z := by
  rw [fpCollisionTerm_apply, fpEtaDivOp_zero_dim, add_zero]

/-- On `PhaseSpace d 0`, `fpCollisionRHS` reduces to translational `fpVelDivOp` terms only. -/
theorem mono_fpCollisionRHS_eq_velOnly {d : ℕ} (c₁₁ c₁₂ n₁ n₂ m₁ : ℝ)
    (u₁ u₁₂ : EuclideanSpace ℝ (Fin d)) (Λ₁ Θ₁ Λ₁₂ Θ₁₂ n₁₂ : ℝ) (f₁ : PhaseSpace d 0 → ℝ)
    (z : PhaseSpace d 0) :
    fpCollisionRHS c₁₁ c₁₂ n₁ n₂ m₁ u₁ u₁₂ Λ₁ Θ₁ Λ₁₂ Θ₁₂ n₁₂ f₁ z =
      c₁₁ * n₁ * fpVelDivOp (Λ₁ / m₁) (maxwellian d 0 n₁ m₁ u₁ Λ₁ Θ₁) f₁ z +
        c₁₂ * n₂ * fpVelDivOp (Λ₁₂ / m₁) (maxwellian d 0 n₁₂ m₁ u₁₂ Λ₁₂ Θ₁₂) f₁ z := by
  rw [fpCollisionRHS_apply, mono_fpCollisionTerm_eq_velOnly, mono_fpCollisionTerm_eq_velOnly]

/-- Monoatomic internal-energy balance (`l₁ = 0`) when `0 < d` and `n₁ ≠ 0`. -/
theorem mono_internalEnergyBalance {d : ℕ} (hd : 0 < d) {n₁ : ℝ} (hn₁ : n₁ ≠ 0) (Λ₁ T₁_t Θ₁ : ℝ) :
    (((d : ℝ) / 2) * n₁ * Λ₁ = ((d : ℝ) / 2) * n₁ * T₁_t ↔ Λ₁ = T₁_t) ∧
      totalTemp d 0 T₁_t Θ₁ = T₁_t :=
  ⟨mul_right_inj' (mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr hd.ne') two_ne_zero) hn₁),
    totalTemp_zero_internal hd T₁_t Θ₁⟩

/-- When species 1 is monoatomic (`l₁ = 0`), `pairDissipation` is independent of `Θ₁₂`. -/
theorem pairDissipation_mono_left_indep_theta {d l₂ : ℕ} (c₁₂ c₂₁ n₁ n₂ m₁ m₂ : ℝ)
    (u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d)) (Λ₁₂ Θ₁₂ Θ₁₂' Λ₂₁ Θ₂₁ : ℝ)
    (f₁ : PhaseSpace d 0 → ℝ) (f₂ : PhaseSpace d l₂ → ℝ) :
    pairDissipation c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁₂ u₂₁ Λ₁₂ Θ₁₂ Λ₂₁ Θ₂₁ f₁ f₂ =
      pairDissipation c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁₂ u₂₁ Λ₁₂ Θ₁₂' Λ₂₁ Θ₂₁ f₁ f₂ := by
  simp only [pairDissipation_apply, fpEtaDivOp_zero_dim, zero_mul, integral_zero, add_zero]
  rw [mono_maxwellian_indep_theta n₁ m₁ u₁₂ Λ₁₂ Θ₁₂ Θ₁₂']

/-- For `l₁ = 0`, `interSpeciesDissipation` is independent of `Θ₁` and `Θ₁₂`. -/
theorem interSpeciesDissipation_mono_left_indep_theta {d l₂ : ℕ} (z c₁₂ c₂₁ n₁ n₂ m₁ m₂ : ℝ)
    (u₁ u₂ u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d)) (Λ₁ Θ₁ Θ₁' Λ₂ Θ₂ Λ₁₂ Θ₁₂ Θ₁₂' Λ₂₁ Θ₂₁ : ℝ)
    (f₁ : PhaseSpace d 0 → ℝ) (f₂ : PhaseSpace d l₂ → ℝ) :
    interSpeciesDissipation z c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁ u₂ u₁₂ u₂₁
        Λ₁ Θ₁ Λ₂ Θ₂ Λ₁₂ Θ₁₂ Λ₂₁ Θ₂₁ f₁ f₂ =
      interSpeciesDissipation z c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁ u₂ u₁₂ u₂₁
        Λ₁ Θ₁' Λ₂ Θ₂ Λ₁₂ Θ₁₂' Λ₂₁ Θ₂₁ f₁ f₂ := by
  rw [interSpeciesDissipation_apply, interSpeciesDissipation_apply,
    pairDissipation_mono_left_indep_theta c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁₂ u₂₁ Λ₁₂ Θ₁₂ Θ₁₂' Λ₂₁ Θ₂₁ f₁ f₂,
    show totalTemp d 0 Λ₁₂ Θ₁₂ = totalTemp d 0 Λ₁₂ Θ₁₂' by simp [totalTemp_apply],
    mono_maxwellian_indep_theta n₁ m₁ u₁ Λ₁ Θ₁ Θ₁']

private lemma interSpeciesDissipation_mono_right_indep_theta {d l₁ : ℕ}
    (z c₁₂ c₂₁ n₁ n₂ m₁ m₂ : ℝ) (u₁ u₂ u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d))
    (Λ₁ Θ₁ Λ₂ Θ₂ Θ₂' Λ₁₂ Θ₁₂ Λ₂₁ Θ₂₁ Θ₂₁' : ℝ) (f₁ : PhaseSpace d l₁ → ℝ)
    (f₂ : PhaseSpace d 0 → ℝ) :
    interSpeciesDissipation z c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁ u₂ u₁₂ u₂₁
        Λ₁ Θ₁ Λ₂ Θ₂ Λ₁₂ Θ₁₂ Λ₂₁ Θ₂₁ f₁ f₂ =
      interSpeciesDissipation z c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁ u₂ u₁₂ u₂₁
        Λ₁ Θ₁ Λ₂ Θ₂' Λ₁₂ Θ₁₂ Λ₂₁ Θ₂₁' f₁ f₂ := by
  simp only [interSpeciesDissipation_apply, pairDissipation_apply, fpEtaDivOp_zero_dim,
    zero_mul, integral_zero, add_zero]
  rw [show totalTemp d 0 Λ₂₁ Θ₂₁ = totalTemp d 0 Λ₂₁ Θ₂₁' by simp [totalTemp_apply],
    mono_maxwellian_indep_theta n₂ m₂ u₂₁ Λ₂₁ Θ₂₁ Θ₂₁',
    mono_maxwellian_indep_theta n₂ m₂ u₂ Λ₂ Θ₂ Θ₂']

private lemma isEtaFPRegular_mono {d : ℕ} {f : PhaseSpace d 0 → ℝ}
    (hf : IsVelFPRegular f) : IsEtaFPRegular f where
  contDiffEta z := (contDiff_const (c := f z)).contDiffAt.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun η ↦ congrArg (fun x ↦ f (z.1, x)) (Subsingleton.elim η z.2))
  integrable_mul p q hp _ := by
    rcases eq_or_ne q 0 with rfl | hq0
    · exact hf.integrable_mul p 0 (by omega) (by decide)
    · exact (integrable_zero _ _ _).congr (Filter.Eventually.of_forall fun z ↦ by
        dsimp only [Pi.zero_apply]; rw [Subsingleton.elim z.2 0, norm_zero, zero_pow hq0]; ring)
  integrable_deriv j := Fin.elim0 j
  integrable_deriv2 j := Fin.elim0 j

private lemma isEtaEntropyRegular_mono {d : ℕ} {f : PhaseSpace d 0 → ℝ}
    (hf : IsVelEntropyRegular f) : IsEtaEntropyRegular f :=
  ⟨hf.pos, isEtaFPRegular_mono hf.fpRegular, fun j ↦ Fin.elim0 j, hf.integrable_log_mul,
    fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩

/-! ### 2. BGK temperature-relaxation operator `\eqref{kin_TempESapp}` and moments -/

/-- Right-hand side of the polyatomic BGK temperature-relaxation operator for species `2` with
`l₂` internal degrees of freedom. -/
def monoPolyTempBGKRHS {d l₂ : ℕ} (c₂₂ c₂₁ Z₂_r n₁ n₂ m₂ : ℝ)
    (u₂ u₂₁ : EuclideanSpace ℝ (Fin d)) (Λ₂ Θ₂ Λ₂₁ Θ₂₁ : ℝ) (z : PhaseSpace d l₂) : ℝ :=
  ((c₂₂ * n₂ / Z₂_r) * (((d : ℝ) + (l₂ : ℝ)) / (d : ℝ))) *
      (maxwellian d l₂ n₂ m₂ u₂ (totalTemp d l₂ Λ₂ Θ₂) (totalTemp d l₂ Λ₂ Θ₂) z -
        maxwellian d l₂ n₂ m₂ u₂ Λ₂ Θ₂ z) + c₂₁ * n₁ *
      (maxwellian d l₂ n₂ m₂ u₂₁ (totalTemp d l₂ Λ₂₁ Θ₂₁) (totalTemp d l₂ Λ₂₁ Θ₂₁) z -
        maxwellian d l₂ n₂ m₂ u₂ Λ₂ Θ₂ z)

/-- Defining formula for `monoPolyTempBGKRHS`. -/
theorem monoPolyTempBGKRHS_def {d l₂ : ℕ} (c₂₂ c₂₁ Z₂_r n₁ n₂ m₂ : ℝ)
    (u₂ u₂₁ : EuclideanSpace ℝ (Fin d)) (Λ₂ Θ₂ Λ₂₁ Θ₂₁ : ℝ) :
    monoPolyTempBGKRHS (d := d) (l₂ := l₂) c₂₂ c₂₁ Z₂_r n₁ n₂ m₂ u₂ u₂₁ Λ₂ Θ₂ Λ₂₁ Θ₂₁ =
      fun z : PhaseSpace d l₂ ↦ ((c₂₂ * n₂ / Z₂_r) * (((d : ℝ) + (l₂ : ℝ)) / (d : ℝ))) *
          (maxwellian d l₂ n₂ m₂ u₂ (totalTemp d l₂ Λ₂ Θ₂) (totalTemp d l₂ Λ₂ Θ₂) z -
            maxwellian d l₂ n₂ m₂ u₂ Λ₂ Θ₂ z) + c₂₁ * n₁ *
          (maxwellian d l₂ n₂ m₂ u₂₁ (totalTemp d l₂ Λ₂₁ Θ₂₁) (totalTemp d l₂ Λ₂₁ Θ₂₁) z -
            maxwellian d l₂ n₂ m₂ u₂ Λ₂ Θ₂ z) := by rfl

/-- Pointwise evaluation of `monoPolyTempBGKRHS`. -/
@[simp]
theorem monoPolyTempBGKRHS_apply {d l₂ : ℕ} (c₂₂ c₂₁ Z₂_r n₁ n₂ m₂ : ℝ)
    (u₂ u₂₁ : EuclideanSpace ℝ (Fin d)) (Λ₂ Θ₂ Λ₂₁ Θ₂₁ : ℝ) (z : PhaseSpace d l₂) :
    monoPolyTempBGKRHS c₂₂ c₂₁ Z₂_r n₁ n₂ m₂ u₂ u₂₁ Λ₂ Θ₂ Λ₂₁ Θ₂₁ z =
      ((c₂₂ * n₂ / Z₂_r) * (((d : ℝ) + (l₂ : ℝ)) / (d : ℝ))) *
          (maxwellian d l₂ n₂ m₂ u₂ (totalTemp d l₂ Λ₂ Θ₂) (totalTemp d l₂ Λ₂ Θ₂) z -
            maxwellian d l₂ n₂ m₂ u₂ Λ₂ Θ₂ z) + c₂₁ * n₁ *
          (maxwellian d l₂ n₂ m₂ u₂₁ (totalTemp d l₂ Λ₂₁ Θ₂₁) (totalTemp d l₂ Λ₂₁ Θ₂₁) z -
            maxwellian d l₂ n₂ m₂ u₂ Λ₂ Θ₂ z) := by rfl

private lemma integral_smul_monoPolyTempBGKRHS {d l₂ : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c₂₂ c₂₁ Z₂_r n₁ n₂ m₂ : ℝ) (u₂ u₂₁ : EuclideanSpace ℝ (Fin d))
    (Λ₂ Θ₂ Λ₂₁ Θ₂₁ : ℝ) {w : PhaseSpace d l₂ → E}
    (hi₂ : Integrable (fun z ↦ maxwellian d l₂ n₂ m₂ u₂ Λ₂ Θ₂ z • w z))
    (hi₂t : Integrable (fun z ↦ maxwellian d l₂ n₂ m₂ u₂ (totalTemp d l₂ Λ₂ Θ₂)
      (totalTemp d l₂ Λ₂ Θ₂) z • w z))
    (hi₂₁t : Integrable (fun z ↦ maxwellian d l₂ n₂ m₂ u₂₁ (totalTemp d l₂ Λ₂₁ Θ₂₁)
      (totalTemp d l₂ Λ₂₁ Θ₂₁) z • w z)) :
    ∫ z, monoPolyTempBGKRHS c₂₂ c₂₁ Z₂_r n₁ n₂ m₂ u₂ u₂₁ Λ₂ Θ₂ Λ₂₁ Θ₂₁ z • w z =
      ((c₂₂ * n₂ / Z₂_r) * (((d : ℝ) + (l₂ : ℝ)) / (d : ℝ))) •
          ((∫ z, maxwellian d l₂ n₂ m₂ u₂ (totalTemp d l₂ Λ₂ Θ₂) (totalTemp d l₂ Λ₂ Θ₂) z • w z) -
            ∫ z, maxwellian d l₂ n₂ m₂ u₂ Λ₂ Θ₂ z • w z) + (c₂₁ * n₁) •
          ((∫ z, maxwellian d l₂ n₂ m₂ u₂₁ (totalTemp d l₂ Λ₂₁ Θ₂₁) (totalTemp d l₂ Λ₂₁ Θ₂₁) z •
              w z) - ∫ z, maxwellian d l₂ n₂ m₂ u₂ Λ₂ Θ₂ z • w z) := by
  let a := (c₂₂ * n₂ / Z₂_r) * (((d : ℝ) + (l₂ : ℝ)) / (d : ℝ))
  let T₂ := totalTemp d l₂ Λ₂ Θ₂; let T₂₁ := totalTemp d l₂ Λ₂₁ Θ₂₁
  have hs (r x y : ℝ) (v : E) : (r * (x - y)) • v = r • (x • v - y • v) := by
    rw [mul_smul, sub_smul]
  have hrew : (fun z : PhaseSpace d l₂ ↦
        monoPolyTempBGKRHS c₂₂ c₂₁ Z₂_r n₁ n₂ m₂ u₂ u₂₁ Λ₂ Θ₂ Λ₂₁ Θ₂₁ z • w z) =
      fun z ↦ a • (maxwellian d l₂ n₂ m₂ u₂ T₂ T₂ z • w z -
            maxwellian d l₂ n₂ m₂ u₂ Λ₂ Θ₂ z • w z) + (c₂₁ * n₁) •
          (maxwellian d l₂ n₂ m₂ u₂₁ T₂₁ T₂₁ z • w z - maxwellian d l₂ n₂ m₂ u₂ Λ₂ Θ₂ z • w z) :=
    funext fun _ ↦ by rw [monoPolyTempBGKRHS_apply, add_smul, hs, hs]
  have hadd := integral_add ((hi₂t.sub hi₂).smul a) ((hi₂₁t.sub hi₂).smul (c₂₁ * n₁))
  have hsub₁ := integral_sub hi₂t hi₂; have hsub₂ := integral_sub hi₂₁t hi₂
  dsimp only [Pi.smul_apply, Pi.sub_apply] at hadd hsub₁ hsub₂
  rw [hrew, hadd, integral_smul, integral_smul, hsub₁, hsub₂]

private lemma integrable_smul_swap {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (h : Integrable (fun z ↦ f z * g z) μ) : Integrable (fun z ↦ g z • f z) μ :=
  h.congr (Filter.Eventually.of_forall fun z ↦ mul_comm (f z) (g z))

/-- Exact mass conservation (`∫ monoPolyTempBGKRHS = 0`) for the polyatomic BGK closure. -/
theorem integral_monoPolyTempBGKRHS_eq_zero {d l₂ : ℕ} (hd : 0 < d) (c₂₂ c₂₁ Z₂_r n₁ n₂ : ℝ)
    {m₂ : ℝ} (hm₂ : 0 < m₂) (u₂ u₂₁ : EuclideanSpace ℝ (Fin d)) {Λ₂ Θ₂ Λ₂₁ Θ₂₁ : ℝ}
    (hΛ₂ : 0 < Λ₂) (hΘ₂ : l₂ = 0 ∨ 0 < Θ₂) (hT₂₁ : 0 < totalTemp d l₂ Λ₂₁ Θ₂₁) :
    ∫ z : PhaseSpace d l₂,
      monoPolyTempBGKRHS c₂₂ c₂₁ Z₂_r n₁ n₂ m₂ u₂ u₂₁ Λ₂ Θ₂ Λ₂₁ Θ₂₁ z = 0 := by
  have hT₂ := totalTemp_pos_of_vel hd hΛ₂ hΘ₂
  have h1 {u : EuclideanSpace ℝ (Fin d)} {Λ Θ : ℝ} :
      Integrable (fun z : PhaseSpace d l₂ ↦ maxwellian d l₂ n₂ m₂ u Λ Θ z • (1 : ℝ)) :=
    (integrable_maxwellian (l := l₂) n₂ m₂ u Λ Θ).congr
      (Filter.Eventually.of_forall fun _ ↦ (mul_one _).symm)
  simpa only [smul_eq_mul, mul_one, integral_maxwellian n₂ hm₂ u₂ hT₂ (Or.inr hT₂),
    integral_maxwellian n₂ hm₂ u₂ hΛ₂ hΘ₂, integral_maxwellian n₂ hm₂ u₂₁ hT₂₁ (Or.inr hT₂₁),
    sub_self, mul_zero, add_zero] using integral_smul_monoPolyTempBGKRHS c₂₂ c₂₁ Z₂_r n₁ n₂ m₂
      u₂ u₂₁ Λ₂ Θ₂ Λ₂₁ Θ₂₁ (w := fun _ ↦ (1 : ℝ)) h1 h1 h1

/-- Exact momentum moment of `monoPolyTempBGKRHS`: equals `(c₂₁ * n₁ * n₂) • (u₂₁ - u₂)`. -/
theorem integral_vel_smul_monoPolyTempBGKRHS {d l₂ : ℕ} (hd : 0 < d) (c₂₂ c₂₁ Z₂_r n₁ n₂ : ℝ)
    {m₂ : ℝ} (hm₂ : 0 < m₂) (u₂ u₂₁ : EuclideanSpace ℝ (Fin d)) {Λ₂ Θ₂ Λ₂₁ Θ₂₁ : ℝ}
    (hΛ₂ : 0 < Λ₂) (hΘ₂ : l₂ = 0 ∨ 0 < Θ₂) (hT₂₁ : 0 < totalTemp d l₂ Λ₂₁ Θ₂₁) :
    ∫ z : PhaseSpace d l₂,
        monoPolyTempBGKRHS c₂₂ c₂₁ Z₂_r n₁ n₂ m₂ u₂ u₂₁ Λ₂ Θ₂ Λ₂₁ Θ₂₁ z • z.1 =
      (c₂₁ * n₁ * n₂) • (u₂₁ - u₂) := by
  have hT₂ := totalTemp_pos_of_vel hd hΛ₂ hΘ₂
  rw [integral_smul_monoPolyTempBGKRHS c₂₂ c₂₁ Z₂_r n₁ n₂ m₂ u₂ u₂₁ Λ₂ Θ₂ Λ₂₁ Θ₂₁
      (integrable_vel_smul_maxwellian (l := l₂) n₂ hm₂ u₂ hΛ₂ Θ₂)
      (integrable_vel_smul_maxwellian (l := l₂) n₂ hm₂ u₂ hT₂ (totalTemp d l₂ Λ₂ Θ₂))
      (integrable_vel_smul_maxwellian (l := l₂) n₂ hm₂ u₂₁ hT₂₁ (totalTemp d l₂ Λ₂₁ Θ₂₁)),
    integral_vel_smul_maxwellian n₂ hm₂ u₂ hT₂ (Or.inr hT₂),
    integral_vel_smul_maxwellian n₂ hm₂ u₂ hΛ₂ hΘ₂,
    integral_vel_smul_maxwellian n₂ hm₂ u₂₁ hT₂₁ (Or.inr hT₂₁),
    sub_self, smul_zero, zero_add, ← smul_sub, smul_smul]

private lemma integral_eta_sq_maxwellian {d l : ℕ} (n : ℝ) {m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ : ℝ} (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ) :
    ∫ z : PhaseSpace d l, ‖z.2‖ ^ 2 * maxwellian d l n m u Λ Θ z = ((l : ℝ) / m) * (n * Θ) := by
  have hm_int := integral_eta_norm_sq_mul_maxwellian n hm u hΛ hΘ
  rw [integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_assoc _ _ _),
    integral_const_mul] at hm_int
  exact mul_left_cancel₀ hm.ne' (hm_int.trans (by field_simp [hm.ne']))

private lemma integrable_total_energy_maxwellian {d l : ℕ} (n : ℝ) {m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ : ℝ} (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ) :
    Integrable (fun z : PhaseSpace d l ↦
      ((m / 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) * maxwellian d l n m u Λ Θ z) :=
  (((integrable_vel_norm_pow_mul_maxwellian n hm u hΛ Θ 2).add
    (integrable_eta_norm_pow_mul_maxwellian n hm u Λ hΘ 2)).const_mul (m / 2)).congr
    (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)

private lemma integral_total_energy_maxwellian {d l : ℕ} (n : ℝ) {m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ : ℝ} (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ) :
    ∫ z : PhaseSpace d l, ((m / 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) * maxwellian d l n m u Λ Θ z =
      (m / 2) * n * ‖u‖ ^ 2 + (n / 2) * ((d : ℝ) * Λ + (l : ℝ) * Θ) := by
  have hv := ((integrable_vel_norm_pow_mul_maxwellian (l := l) n hm u hΛ Θ 2).const_mul
    (m / 2)).congr (Filter.Eventually.of_forall fun _ ↦ (mul_assoc _ _ _).symm)
  have hη := (integrable_eta_norm_pow_mul_maxwellian (d := d) n hm u Λ hΘ 2).const_mul (m / 2)
  rw [integral_congr_ae (Filter.Eventually.of_forall fun z ↦ show
      ((m / 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) * maxwellian d l n m u Λ Θ z =
        (m / 2) * ‖z.1‖ ^ 2 * maxwellian d l n m u Λ Θ z +
          (m / 2) * (‖z.2‖ ^ 2 * maxwellian d l n m u Λ Θ z) from by ring),
    integral_add hv hη, integral_vel_norm_sq_mul_maxwellian n hm u hΛ hΘ,
    integral_const_mul, integral_eta_sq_maxwellian n hm u hΛ hΘ]
  field_simp [hm.ne']; ring

/-- Exact total-energy moment of `monoPolyTempBGKRHS`, matching inter-species energy exchange. -/
theorem integral_total_energy_monoPolyTempBGKRHS {d l₂ : ℕ} (hd : 0 < d) (c₂₂ c₂₁ Z₂_r n₁ n₂ : ℝ)
    {m₂ : ℝ} (hm₂ : 0 < m₂) (u₂ u₂₁ : EuclideanSpace ℝ (Fin d)) {Λ₂ Θ₂ Λ₂₁ Θ₂₁ : ℝ}
    (hΛ₂ : 0 < Λ₂) (hΘ₂ : l₂ = 0 ∨ 0 < Θ₂) (hT₂₁ : 0 < totalTemp d l₂ Λ₂₁ Θ₂₁) :
    ∫ z : PhaseSpace d l₂, ((m₂ / 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) *
        monoPolyTempBGKRHS c₂₂ c₂₁ Z₂_r n₁ n₂ m₂ u₂ u₂₁ Λ₂ Θ₂ Λ₂₁ Θ₂₁ z =
      (c₂₁ * n₁ * n₂ / 2) * (m₂ * (‖u₂₁‖ ^ 2 - ‖u₂‖ ^ 2) +
        ((d : ℝ) * Λ₂₁ + (l₂ : ℝ) * Θ₂₁) - ((d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂)) := by
  have hT₂ := totalTemp_pos_of_vel hd hΛ₂ hΘ₂
  have h := integral_smul_monoPolyTempBGKRHS c₂₂ c₂₁ Z₂_r n₁ n₂ m₂ u₂ u₂₁ Λ₂ Θ₂ Λ₂₁ Θ₂₁
    (integrable_smul_swap (integrable_total_energy_maxwellian n₂ hm₂ u₂ hΛ₂ hΘ₂))
    (integrable_smul_swap (integrable_total_energy_maxwellian n₂ hm₂ u₂ hT₂ (Or.inr hT₂)))
    (integrable_smul_swap (integrable_total_energy_maxwellian n₂ hm₂ u₂₁ hT₂₁ (Or.inr hT₂₁)))
  simp only [smul_eq_mul, mul_comm (maxwellian d l₂ _ _ _ _ _ _) _,
    mul_comm (monoPolyTempBGKRHS _ _ _ _ _ _ _ _ _ _ _ _ _) _,
    integral_total_energy_maxwellian n₂ hm₂ u₂ hT₂ (Or.inr hT₂),
    integral_total_energy_maxwellian n₂ hm₂ u₂ hΛ₂ hΘ₂,
    integral_total_energy_maxwellian n₂ hm₂ u₂₁ hT₂₁ (Or.inr hT₂₁)] at h
  rw [h, show (d : ℝ) * totalTemp d l₂ Λ₂ Θ₂ + (l₂ : ℝ) * totalTemp d l₂ Λ₂ Θ₂ =
      ((d : ℝ) + (l₂ : ℝ)) * totalTemp d l₂ Λ₂ Θ₂ by ring, d_add_l_mul_totalTemp (by omega) Λ₂ Θ₂,
    show (d : ℝ) * totalTemp d l₂ Λ₂₁ Θ₂₁ + (l₂ : ℝ) * totalTemp d l₂ Λ₂₁ Θ₂₁ =
      ((d : ℝ) + (l₂ : ℝ)) * totalTemp d l₂ Λ₂₁ Θ₂₁ by ring,
    d_add_l_mul_totalTemp (by omega) Λ₂₁ Θ₂₁]
  ring

/-- Exact `‖z.2‖ ^ 2` moment of `monoPolyTempBGKRHS` in terms of `totalTemp d l₂ Λ₂ Θ₂ - Θ₂` and
`totalTemp d l₂ Λ₂₁ Θ₂₁ - Θ₂`. -/
theorem integral_eta_norm_sq_mul_monoPolyTempBGKRHS_totalTemp {d l₂ : ℕ} (hd : 0 < d)
    (c₂₂ c₂₁ Z₂_r n₁ n₂ : ℝ) {m₂ : ℝ} (hm₂ : 0 < m₂) (u₂ u₂₁ : EuclideanSpace ℝ (Fin d))
    {Λ₂ Θ₂ Λ₂₁ Θ₂₁ : ℝ} (hΛ₂ : 0 < Λ₂) (hΘ₂ : l₂ = 0 ∨ 0 < Θ₂)
    (hT₂₁ : 0 < totalTemp d l₂ Λ₂₁ Θ₂₁) :
    ∫ z : PhaseSpace d l₂, ‖z.2‖ ^ 2 *
        monoPolyTempBGKRHS c₂₂ c₂₁ Z₂_r n₁ n₂ m₂ u₂ u₂₁ Λ₂ Θ₂ Λ₂₁ Θ₂₁ z =
      ((l₂ : ℝ) / m₂) * (((c₂₂ * n₂ / Z₂_r) * (((d : ℝ) + (l₂ : ℝ)) / (d : ℝ))) * n₂ *
          (totalTemp d l₂ Λ₂ Θ₂ - Θ₂) + c₂₁ * n₁ * n₂ * (totalTemp d l₂ Λ₂₁ Θ₂₁ - Θ₂)) := by
  have hT₂ := totalTemp_pos_of_vel hd hΛ₂ hΘ₂
  have h := integral_smul_monoPolyTempBGKRHS c₂₂ c₂₁ Z₂_r n₁ n₂ m₂ u₂ u₂₁ Λ₂ Θ₂ Λ₂₁ Θ₂₁
    (integrable_smul_swap (integrable_eta_norm_pow_mul_maxwellian n₂ hm₂ u₂ Λ₂ hΘ₂ 2))
    (integrable_smul_swap
      (integrable_eta_norm_pow_mul_maxwellian n₂ hm₂ u₂ (totalTemp d l₂ Λ₂ Θ₂) (Or.inr hT₂) 2))
    (integrable_smul_swap (integrable_eta_norm_pow_mul_maxwellian n₂ hm₂ u₂₁
      (totalTemp d l₂ Λ₂₁ Θ₂₁) (Or.inr hT₂₁) 2))
  simp only [smul_eq_mul, mul_comm (maxwellian d l₂ _ _ _ _ _ _) _,
    mul_comm (monoPolyTempBGKRHS _ _ _ _ _ _ _ _ _ _ _ _ _) _,
    integral_eta_sq_maxwellian n₂ hm₂ u₂ hT₂ (Or.inr hT₂),
    integral_eta_sq_maxwellian n₂ hm₂ u₂ hΛ₂ hΘ₂,
    integral_eta_sq_maxwellian n₂ hm₂ u₂₁ hT₂₁ (Or.inr hT₂₁)] at h
  rw [h]; ring

/-- Simplified `‖z.2‖ ^ 2` moment of `monoPolyTempBGKRHS` eliminating `totalTemp d l₂ Λ₂ Θ₂` via
`((d + l₂) / d) * (totalTemp d l₂ Λ₂ Θ₂ - Θ₂) = Λ₂ - Θ₂` when `0 < d`. -/
theorem integral_eta_norm_sq_mul_monoPolyTempBGKRHS {d l₂ : ℕ} (hd : 0 < d)
    (c₂₂ c₂₁ Z₂_r n₁ n₂ : ℝ) {m₂ : ℝ} (hm₂ : 0 < m₂) (u₂ u₂₁ : EuclideanSpace ℝ (Fin d))
    {Λ₂ Θ₂ Λ₂₁ Θ₂₁ : ℝ} (hΛ₂ : 0 < Λ₂) (hΘ₂ : l₂ = 0 ∨ 0 < Θ₂)
    (hT₂₁ : 0 < totalTemp d l₂ Λ₂₁ Θ₂₁) :
    ∫ z : PhaseSpace d l₂, ‖z.2‖ ^ 2 *
        monoPolyTempBGKRHS c₂₂ c₂₁ Z₂_r n₁ n₂ m₂ u₂ u₂₁ Λ₂ Θ₂ Λ₂₁ Θ₂₁ z =
      ((l₂ : ℝ) / m₂) * ((c₂₂ * n₂ / Z₂_r) * n₂ * (Λ₂ - Θ₂) +
        c₂₁ * n₁ * n₂ * (totalTemp d l₂ Λ₂₁ Θ₂₁ - Θ₂)) := by
  rw [integral_eta_norm_sq_mul_monoPolyTempBGKRHS_totalTemp hd c₂₂ c₂₁ Z₂_r n₁ n₂ hm₂
      u₂ u₂₁ hΛ₂ hΘ₂ hT₂₁,
    show ((c₂₂ * n₂ / Z₂_r) * (((d : ℝ) + (l₂ : ℝ)) / (d : ℝ))) * n₂ *
        (totalTemp d l₂ Λ₂ Θ₂ - Θ₂) =
      (c₂₂ * n₂ / Z₂_r) * n₂ * ((((d : ℝ) + (l₂ : ℝ)) / (d : ℝ)) * (totalTemp d l₂ Λ₂ Θ₂ - Θ₂))
      by ring, d_add_l_div_d_mul_totalTemp_sub hd Λ₂ Θ₂]

/-! ### 3. Repaired `\eqref{contemp3}`, conservation, positivity, and H-theorems -/

/-- Repaired inter-species target translational temperature `Λ₁₂` for a monoatomic species
retaining the translational degree-of-freedom factor `d * T₁_t`. -/
def monoPolyLambda12 {d : ℕ} (l₂ : ℕ) (α γ T₁_t Λ₂ Θ₂ : ℝ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  interEnergy12 α γ ((d : ℝ) * T₁_t) ((d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂) u₁ u₂ / (d : ℝ)

/-- Defining formula for `monoPolyLambda12`. -/
theorem monoPolyLambda12_def {d : ℕ} (l₂ : ℕ) (α γ T₁_t Λ₂ Θ₂ : ℝ) :
    monoPolyLambda12 (d := d) l₂ α γ T₁_t Λ₂ Θ₂ = fun u₁ u₂ : EuclideanSpace ℝ (Fin d) ↦
      interEnergy12 α γ ((d : ℝ) * T₁_t) ((d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂) u₁ u₂ / (d : ℝ) := by rfl

/-- Pointwise evaluation of `monoPolyLambda12`. -/
@[simp]
theorem monoPolyLambda12_apply {d : ℕ} (l₂ : ℕ) (α γ T₁_t Λ₂ Θ₂ : ℝ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    monoPolyLambda12 l₂ α γ T₁_t Λ₂ Θ₂ u₁ u₂ =
      interEnergy12 α γ ((d : ℝ) * T₁_t) ((d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂) u₁ u₂ / (d : ℝ) := by rfl

/-- Clearing the translational degree-of-freedom factor `d` in `monoPolyLambda12` when `0 < d`. -/
theorem d_mul_monoPolyLambda12 {d : ℕ} (hd : 0 < d) (l₂ : ℕ) (α γ T₁_t Λ₂ Θ₂ : ℝ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    (d : ℝ) * monoPolyLambda12 l₂ α γ T₁_t Λ₂ Θ₂ u₁ u₂ =
      α * ((d : ℝ) * T₁_t) + (1 - α) * ((d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂) + γ * ‖u₁ - u₂‖ ^ 2 := by
  rw [monoPolyLambda12_apply, interEnergy12_apply,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne')]

/-- Identification of `monoPolyLambda12` with the general `l₁ = 0` parameter `interTemp12 d 0`. -/
theorem monoPolyLambda12_eq_interTemp12 {d : ℕ} (l₂ : ℕ) (α γ T₁_t Λ₂ Θ₂ : ℝ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    monoPolyLambda12 l₂ α γ T₁_t Λ₂ Θ₂ u₁ u₂ =
      interTemp12 d 0 α γ ((d : ℝ) * T₁_t) ((d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂) u₁ u₂ := by
  simp [monoPolyLambda12_apply, interTemp12_apply]

/-- Conservation of particle number, total momentum, and total energy for a monoatomic–polyatomic
mixture under `Λ₁₂ = monoPolyLambda12 ...` and `d Λ₂₁ + l₂ Θ₂₁ = interEnergy21 ...`. -/
theorem monoPoly_conservation {d l₂ : ℕ} (hd : 0 < d) (c₁₁ c₂₂ : ℝ)
    {c₁₂ c₂₁ ε δ α γ m₁ m₂ : ℝ} (hc : c₁₂ = ε * c₂₁) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    {u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d)} (Θ₁ Θ₁₂ : ℝ) {Λ₂ Θ₂ Λ₁₂ n₁₂ Λ₂₁ Θ₂₁ n₂₁ : ℝ}
    {f₁ : PhaseSpace d 0 → ℝ} {f₂ : PhaseSpace d l₂ → ℝ} (hT₁ : 0 < transTemp m₁ f₁)
    (hΛ₂ : 0 < Λ₂) (hΘ₂ : l₂ = 0 ∨ 0 < Θ₂) (hΛ₁₂_pos : 0 < Λ₁₂) (hΛ₂₁ : 0 < Λ₂₁)
    (hΘ₂₁ : l₂ = 0 ∨ 0 < Θ₂₁) (hf₁v : IsVelFPRegular f₁) (hf₂v : IsVelFPRegular f₂)
    (hf₂η : IsEtaFPRegular f₂) (hn₁ : numberDensity f₁ ≠ 0) (hn₂ : numberDensity f₂ ≠ 0)
    (hη₂ : meanInternal f₂ = 0) (hn₁₂ : n₁₂ = numberDensity f₁) (hn₂₁ : n₂₁ = numberDensity f₂)
    (hu₁₂ : u₁₂ = interVel12 δ (meanVelocity f₁) (meanVelocity f₂))
    (hu₂₁ : u₂₁ = interVel21 m₁ m₂ ε δ (meanVelocity f₁) (meanVelocity f₂))
    (hbal₂ : ((d : ℝ) / 2) * numberDensity f₂ * Λ₂ =
      ((d : ℝ) / 2) * numberDensity f₂ * transTemp m₂ f₂ +
        ((l₂ : ℝ) / 2) * numberDensity f₂ * rotTemp m₂ f₂ -
        ((l₂ : ℝ) / 2) * numberDensity f₂ * Θ₂)
    (hΛ₁₂ : Λ₁₂ = monoPolyLambda12 l₂ α γ (transTemp m₁ f₁) Λ₂ Θ₂ (meanVelocity f₁)
      (meanVelocity f₂))
    (hE₂₁ : (d : ℝ) * Λ₂₁ + (l₂ : ℝ) * Θ₂₁ = interEnergy21 m₁ ε δ α γ
      ((d : ℝ) * transTemp m₁ f₁) ((d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂) (meanVelocity f₁)
      (meanVelocity f₂)) :
    (∫ z, fpCollisionRHS c₁₁ c₁₂ (numberDensity f₁) (numberDensity f₂) m₁ (meanVelocity f₁) u₁₂
        (transTemp m₁ f₁) Θ₁ Λ₁₂ Θ₁₂ n₁₂ f₁ z = 0) ∧
      (∫ z, fpCollisionRHS c₂₂ c₂₁ (numberDensity f₂) (numberDensity f₁) m₂ (meanVelocity f₂) u₂₁
        Λ₂ Θ₂ Λ₂₁ Θ₂₁ n₂₁ f₂ z = 0) ∧
      (m₁ • (∫ z, fpCollisionRHS c₁₁ c₁₂ (numberDensity f₁) (numberDensity f₂) m₁
          (meanVelocity f₁) u₁₂ (transTemp m₁ f₁) Θ₁ Λ₁₂ Θ₁₂ n₁₂ f₁ z • z.1) +
        m₂ • (∫ z, fpCollisionRHS c₂₂ c₂₁ (numberDensity f₂) (numberDensity f₁) m₂
          (meanVelocity f₂) u₂₁ Λ₂ Θ₂ Λ₂₁ Θ₂₁ n₂₁ f₂ z • z.1) = 0) ∧
      ((∫ z, (m₁ / 2) * ‖z.1‖ ^ 2 * fpCollisionRHS c₁₁ c₁₂ (numberDensity f₁) (numberDensity f₂)
          m₁ (meanVelocity f₁) u₁₂ (transTemp m₁ f₁) Θ₁ Λ₁₂ Θ₁₂ n₁₂ f₁ z) +
        (∫ z, ((m₂ / 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) * fpCollisionRHS c₂₂ c₂₁ (numberDensity f₂)
          (numberDensity f₁) m₂ (meanVelocity f₂) u₂₁ Λ₂ Θ₂ Λ₂₁ Θ₂₁ n₂₁ f₂ z) = 0) := by
  have hf₁η := isEtaFPRegular_mono hf₁v
  obtain ⟨hmass₁, hmass₂⟩ := conservation_mass_total (Θ₁ := Θ₁) (Θ₁₂ := Θ₁₂) c₁₁ c₁₂ c₂₂ c₂₁
    hm₁ hm₂ u₁₂ u₂₁ hT₁ (Or.inl rfl) hΛ₂ hΘ₂ hΛ₁₂_pos (Or.inl rfl) hΛ₂₁ hΘ₂₁
    hf₁v hf₁η hf₂v hf₂η hn₁ hn₂ hn₁₂ hn₂₁
  have hmom := conservation_momentum_total (Θ₁ := Θ₁) (Θ₁₂ := Θ₁₂) c₁₁ c₂₂ hc hm₁ hm₂
    hT₁ (Or.inl rfl) hΛ₂ hΘ₂ hΛ₁₂_pos (Or.inl rfl) hΛ₂₁ hΘ₂₁
    hf₁v hf₁η hf₂v hf₂η hn₁ hn₂ hn₁₂ hn₂₁ hu₁₂ hu₂₁
  have hen := conservation_total_energy_rhs (Θ₁ := Θ₁) (Θ₁₂ := Θ₁₂) (α := α) (γ := γ)
    c₁₁ c₂₂ hc hm₁ hm₂ hT₁ (Or.inl rfl) hΛ₂ hΘ₂ hΛ₁₂_pos (Or.inl rfl) hΛ₂₁ hΘ₂₁
    hf₁v hf₁η hf₂v hf₂η hn₁ hn₂ (Subsingleton.elim _ _) hη₂ hn₁₂ hn₂₁ hu₁₂ hu₂₁ (by simp) hbal₂
    (by simp only [Nat.cast_zero, zero_mul, add_zero, hΛ₁₂, d_mul_monoPolyLambda12 hd,
      interEnergy12_apply]) (by simpa using hE₂₁)
  refine ⟨hmass₁, hmass₂, hmom, ?_⟩
  convert hen using 2
  exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
    dsimp only; rw [Subsingleton.elim z.2 0, norm_zero]; ring)

/-- Strict positivity of `monoPolyLambda12` when `0 < d`, `0 < T₁_t`, `0 < d Λ₂ + l₂ Θ₂`,
`0 ≤ α ≤ 1`, and `0 ≤ γ`. -/
theorem monoPolyLambda12_pos {d : ℕ} (hd : 0 < d) (l₂ : ℕ) {α γ T₁_t Λ₂ Θ₂ : ℝ} (hT₁ : 0 < T₁_t)
    (hE₂ : 0 < (d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin d)) : 0 < monoPolyLambda12 l₂ α γ T₁_t Λ₂ Θ₂ u₁ u₂ := by
  rw [monoPolyLambda12_apply]
  exact div_pos (interEnergy12_pos (mul_pos (Nat.cast_pos.mpr hd) hT₁) hE₂ hα₀ hα₁ hγ₀ u₁ u₂)
    (Nat.cast_pos.mpr hd)

/-- Simultaneous strict positivity of `transTemp m₁ f₁`, `d Λ₂ + l₂ Θ₂`, `monoPolyLambda12`,
`d Λ₂₁ + l₂ Θ₂₁`, `totalTemp d l₂ Λ₂₁ Θ₂₁`, and `interTemp21` for `f₁, f₂ > 0`. -/
theorem monoPoly_positivity {d l₂ : ℕ} (hd : 0 < d) {m₁ m₂ ε δ α γ Λ₂ Θ₂ Λ₂₁ Θ₂₁ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ m₁ * (1 - δ)) {f₁ : PhaseSpace d 0 → ℝ} {f₂ : PhaseSpace d l₂ → ℝ}
    (hf₁_pos : ∀ z, 0 < f₁ z) (hf₂_pos : ∀ z, 0 < f₂ z) (hf₁v : IsVelFPRegular f₁)
    (hf₂v : IsVelFPRegular f₂) (hf₂η : IsEtaFPRegular f₂)
    (hbal₂ : ((d : ℝ) / 2) * numberDensity f₂ * Λ₂ =
      ((d : ℝ) / 2) * numberDensity f₂ * transTemp m₂ f₂ +
        ((l₂ : ℝ) / 2) * numberDensity f₂ * rotTemp m₂ f₂ -
        ((l₂ : ℝ) / 2) * numberDensity f₂ * Θ₂)
    (hE₂₁ : (d : ℝ) * Λ₂₁ + (l₂ : ℝ) * Θ₂₁ = interEnergy21 m₁ ε δ α γ
      ((d : ℝ) * transTemp m₁ f₁) ((d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂) (meanVelocity f₁)
      (meanVelocity f₂)) :
    0 < transTemp m₁ f₁ ∧ 0 < (d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂ ∧
      0 < monoPolyLambda12 l₂ α γ (transTemp m₁ f₁) Λ₂ Θ₂ (meanVelocity f₁) (meanVelocity f₂) ∧
      0 < (d : ℝ) * Λ₂₁ + (l₂ : ℝ) * Θ₂₁ ∧ 0 < totalTemp d l₂ Λ₂₁ Θ₂₁ ∧
      0 < interTemp21 d l₂ m₁ ε δ α γ ((d : ℝ) * transTemp m₁ f₁)
        ((d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂) (meanVelocity f₁) (meanVelocity f₂) := by
  have hT₁ := transTemp_pos hd hm₁ hf₁_pos hf₁v
  have hE₁ := mul_pos (Nat.cast_pos.mpr hd) hT₁
  have hE₂ := (speciesInternalEnergy_pos hd hm₂ hf₂_pos hf₂v hf₂η hbal₂).1
  have hE₂₁_pos : 0 < (d : ℝ) * Λ₂₁ + (l₂ : ℝ) * Θ₂₁ :=
    hE₂₁ ▸ interEnergy21_pos hE₁ hE₂ hε₀ hε₁ hα₀ hα₁ hγ₁ (meanVelocity f₁) (meanVelocity f₂)
  exact ⟨hT₁, hE₂,
    monoPolyLambda12_pos hd l₂ hT₁ hE₂ hα₀ hα₁ hγ₀ (meanVelocity f₁) (meanVelocity f₂), hE₂₁_pos,
    by rw [totalTemp_apply]; exact div_pos hE₂₁_pos (by exact_mod_cast (by omega : 0 < d + l₂)),
    interTemp21_pos (by omega) hE₁ hE₂ hε₀ hε₁ hα₀ hα₁ hγ₁ (meanVelocity f₁) (meanVelocity f₂)⟩

private lemma zero_and_forall_nonneg {P : Prop} {Q : ℝ → ℝ → Prop} (h0 : Q 0 0 → P)
    (h : ∀ {a b}, 0 ≤ a → 0 ≤ b → Q a b) : P ∧ ∀ {a b}, 0 ≤ a → 0 ≤ b → Q a b :=
  ⟨h0 (h le_rfl le_rfl), h⟩

/-- Entropy dissipation inequalities for `l₁ = 0` and arbitrary `l₂ : ℕ` under `tempClosureT12 0`
and `tempClosureT21 0 l₂`, requiring no constraint on `Θ₁` or `Θ₁₂`. -/
theorem monoPoly_hTheorem_tempClosure_le_zero {d l₂ : ℕ} (hd : 0 < d)
    {z c₁₂ c₂₁ ε n₁ n₂ m₁ m₂ T₁_t Λ₂ Θ₂ δ α γ Λ₁₂ T₂₁ : ℝ} (Θ₁ Θ₁₂ : ℝ) (hc : c₁₂ = ε * c₂₁)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hc₂₁ : 0 ≤ c₂₁) (hz : 0 ≤ z) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hΛ₂ : 0 < Λ₂) (hΘ₂ : l₂ = 0 ∨ 0 < Θ₂) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ m₁ * (1 - δ))
    (u₁ u₂ u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d))
    (hΛ₁₂ : Λ₁₂ = tempClosureT12 0 α γ T₁_t (totalTemp d l₂ Λ₂ Θ₂) u₁ u₂)
    (hT₂₁ : T₂₁ = tempClosureT21 0 l₂ m₁ ε δ α γ T₁_t (totalTemp d l₂ Λ₂ Θ₂) u₁ u₂)
    {f₁ : PhaseSpace d 0 → ℝ} {f₂ : PhaseSpace d l₂ → ℝ} (hf₁v : IsVelEntropyRegular f₁)
    (hf₂v : IsVelEntropyRegular f₂) (hf₂η : IsEtaEntropyRegular f₂)
    (hn₁ : numberDensity f₁ = n₁) (hn₂ : numberDensity f₂ = n₂) (hu₁ : meanVelocity f₁ = u₁)
    (hu₂ : meanVelocity f₂ = u₂) (hη₂ : meanInternal f₂ = 0) (hT₁ : transTemp m₁ f₁ = T₁_t)
    (hbal₂ : (d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂ =
      (d : ℝ) * transTemp m₂ f₂ + (l₂ : ℝ) * rotTemp m₂ f₂) :
    interSpeciesDissipation z c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁ u₂ u₁₂ u₂₁
        T₁_t Θ₁ Λ₂ Θ₂ Λ₁₂ Θ₁₂ T₂₁ T₂₁ f₁ f₂ ≤ 0 ∧
      ∀ {c₁₁ c₂₂ : ℝ}, 0 ≤ c₁₁ → 0 ≤ c₂₂ →
        totalEntropyProduction z c₁₁ c₂₂ c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁ u₂ u₁₂ u₂₁
          T₁_t Θ₁ Λ₂ Θ₂ Λ₁₂ Θ₁₂ T₂₁ T₂₁ f₁ f₂ ≤ 0 := by
  have hT₁_pos : 0 < T₁_t := hT₁ ▸ transTemp_pos hd hm₁ hf₁v.pos hf₁v.fpRegular
  have hT₀ := totalTemp_zero_internal hd T₁_t Θ₁
  have hw₁ : ε * (1 - α) * ((d : ℝ) + ((0 : ℕ) : ℝ)) ≤ (d : ℝ) + (l₂ : ℝ) := by
    have hε1α : ε * (1 - α) ≤ 1 :=
      (mul_le_mul hε₁ (by linarith) (sub_nonneg.mpr hα₁) zero_le_one).trans_eq (one_mul 1)
    have hle : (d : ℝ) + ((0 : ℕ) : ℝ) ≤ (d : ℝ) + (l₂ : ℝ) := by simp
    exact (mul_le_of_le_one_left (by exact_mod_cast hd.le) hε1α).trans hle
  refine zero_and_forall_nonneg (by simp [totalEntropyProduction_apply]) fun hc₁₁ hc₂₂ ↦ ?_
  rw [totalEntropyProduction_apply, interSpeciesDissipation_mono_left_indep_theta z c₁₂ c₂₁
    n₁ n₂ m₁ m₂ u₁ u₂ u₁₂ u₂₁ T₁_t Θ₁ Θ₁ Λ₂ Θ₂ Λ₁₂ Θ₁₂ Λ₁₂ T₂₁ T₂₁ f₁ f₂,
    ← totalEntropyProduction_apply]
  exact totalEntropyProduction_tempClosure_le_zero (l₁ := 0) (l₂ := l₂) hd hc₁₁ hc₂₂ hc hε₀
    hc₂₁ hz hm₁ hm₂ hT₁_pos (Or.inl rfl) hΛ₂ hΘ₂ hα₀ hα₁ hw₁ hγ₀ hγ₁ u₁ u₂ u₁₂ u₂₁
    (by rw [hT₀, hΛ₁₂]) (by rw [hT₀, hT₂₁]) hf₁v (isEtaEntropyRegular_mono hf₁v) hf₂v hf₂η hn₁ hn₂
    hu₁ hu₂ (Subsingleton.elim _ _) hη₂ (by rw [hT₁]; simp) hbal₂

/-- Equilibrium characterization for `l₁ = 0` and arbitrary `l₂ : ℕ` with no constraint on `Θ₁`
or `Θ₁₂`. -/
theorem monoPoly_hTheorem_tempClosure_eq_zero_iff {d l₂ : ℕ} (hd : 0 < d)
    {z c₁₂ c₂₁ ε n₁ n₂ m₁ m₂ T₁_t Λ₂ Θ₂ δ α γ Λ₁₂ T₂₁ : ℝ} (Θ₁ Θ₁₂ : ℝ) (hc : c₁₂ = ε * c₂₁)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hc₂₁ : 0 < c₂₁) (hz : 0 < z) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hΛ₂ : 0 < Λ₂) (hΘ₂ : l₂ = 0 ∨ 0 < Θ₂) (hδ : δ < 1) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ m₁ * (1 - δ))
    (u₁ u₂ u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d))
    (hΛ₁₂ : Λ₁₂ = tempClosureT12 0 α γ T₁_t (totalTemp d l₂ Λ₂ Θ₂) u₁ u₂)
    (hT₂₁ : T₂₁ = tempClosureT21 0 l₂ m₁ ε δ α γ T₁_t (totalTemp d l₂ Λ₂ Θ₂) u₁ u₂)
    {f₁ : PhaseSpace d 0 → ℝ} {f₂ : PhaseSpace d l₂ → ℝ} (hf₁v : IsVelEntropyRegular f₁)
    (hf₂v : IsVelEntropyRegular f₂) (hf₂η : IsEtaEntropyRegular f₂)
    (hn₁ : numberDensity f₁ = n₁) (hn₂ : numberDensity f₂ = n₂) (hu₁ : meanVelocity f₁ = u₁)
    (hu₂ : meanVelocity f₂ = u₂) (hη₂ : meanInternal f₂ = 0) (hT₁ : transTemp m₁ f₁ = T₁_t)
    (hbal₂ : (d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂ =
      (d : ℝ) * transTemp m₂ f₂ + (l₂ : ℝ) * rotTemp m₂ f₂) :
    (interSpeciesDissipation z c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁ u₂ u₁₂ u₂₁
          T₁_t Θ₁ Λ₂ Θ₂ Λ₁₂ Θ₁₂ T₂₁ T₂₁ f₁ f₂ = 0 ↔
        f₁ = maxwellian d 0 n₁ m₁ u₁ T₁_t Θ₁ ∧ f₂ = maxwellian d l₂ n₂ m₂ u₂ Λ₂ Θ₂ ∧
          u₁ = u₂ ∧ T₁_t = Λ₂ ∧ transTemp m₂ f₂ = Λ₂ ∧
          (l₂ = 0 ∨ Θ₂ = Λ₂ ∧ rotTemp m₂ f₂ = Θ₂)) ∧
      ∀ {c₁₁ c₂₂ : ℝ}, 0 ≤ c₁₁ → 0 ≤ c₂₂ →
        (totalEntropyProduction z c₁₁ c₂₂ c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁ u₂ u₁₂ u₂₁
            T₁_t Θ₁ Λ₂ Θ₂ Λ₁₂ Θ₁₂ T₂₁ T₂₁ f₁ f₂ = 0 ↔
          f₁ = maxwellian d 0 n₁ m₁ u₁ T₁_t Θ₁ ∧ f₂ = maxwellian d l₂ n₂ m₂ u₂ Λ₂ Θ₂ ∧
            u₁ = u₂ ∧ T₁_t = Λ₂ ∧ transTemp m₂ f₂ = Λ₂ ∧
            (l₂ = 0 ∨ Θ₂ = Λ₂ ∧ rotTemp m₂ f₂ = Θ₂)) := by
  have hT₁_pos : 0 < T₁_t := hT₁ ▸ transTemp_pos hd hm₁ hf₁v.pos hf₁v.fpRegular
  have hT₀ := totalTemp_zero_internal hd T₁_t Θ₁
  have hw₁ : ε * (1 - α) * ((d : ℝ) + ((0 : ℕ) : ℝ)) ≤ (d : ℝ) + (l₂ : ℝ) := by
    have hε1α : ε * (1 - α) ≤ 1 :=
      (mul_le_mul hε₁ (by linarith) (sub_nonneg.mpr hα₁.le) zero_le_one).trans_eq (one_mul 1)
    have hle : (d : ℝ) + ((0 : ℕ) : ℝ) ≤ (d : ℝ) + (l₂ : ℝ) := by simp
    exact (mul_le_of_le_one_left (by exact_mod_cast hd.le) hε1α).trans hle
  refine zero_and_forall_nonneg (by simp [totalEntropyProduction_apply]) fun hc₁₁ hc₂₂ ↦ ?_
  rw [totalEntropyProduction_apply,
    interSpeciesDissipation_mono_left_indep_theta z c₁₂ c₂₁ n₁ n₂ m₁ m₂
      u₁ u₂ u₁₂ u₂₁ T₁_t Θ₁ Θ₁ Λ₂ Θ₂ Λ₁₂ Θ₁₂ Λ₁₂ T₂₁ T₂₁ f₁ f₂, ← totalEntropyProduction_apply,
    totalEntropyProduction_tempClosure_eq_zero_iff (l₁ := 0) (l₂ := l₂) hd hc₁₁ hc₂₂ hc hε₀
      hc₂₁ hz hm₁ hm₂ hT₁_pos (Or.inl rfl) hΛ₂ hΘ₂ hδ hα₀ hα₁ hw₁ hγ₀ hγ₁ u₁ u₂ u₁₂ u₂₁
      (by rw [hT₀, hΛ₁₂]) (by rw [hT₀, hT₂₁]) hf₁v (isEtaEntropyRegular_mono hf₁v) hf₂v hf₂η
      hn₁ hn₂ hu₁ hu₂ (Subsingleton.elim _ _) hη₂ (by rw [hT₁]; simp) hbal₂]
  refine ⟨fun ⟨hf₁, hf₂, hu, hT, _, hΛ₂T, _, hTt₂, _, hrot₂⟩ ↦
    ⟨hf₁, hf₂, hu, by rw [← hT₀, hT, ← hΛ₂T], hTt₂, hrot₂⟩,
    fun ⟨hf₁, hf₂, hu, hT₁Λ₂, hTt₂, hrot₂⟩ ↦ ?_⟩
  have hT₂_eq : totalTemp d l₂ Λ₂ Θ₂ = Λ₂ := by
    rcases hrot₂ with rfl | ⟨hΘ₂Λ, -⟩
    · exact totalTemp_zero_internal hd Λ₂ Θ₂
    · rw [hΘ₂Λ]; exact totalTemp_interTemp12 (by omega) Λ₂
  exact ⟨hf₁, hf₂, hu, by rw [hT₀, hT₂_eq, hT₁Λ₂], hT₀.symm, hT₂_eq.symm, hT₁, hTt₂,
    Or.inl rfl, hrot₂⟩

/-- Monoatomic–monoatomic (`l₁ = l₂ = 0`) H-theorem inequalities where `monoPolyLambda12 0`
coincides with `interTemp12 d 0`. -/
theorem monoMono_hTheorem_le_zero {d : ℕ} (hd : 0 < d)
    {z c₁₂ c₂₁ ε n₁ n₂ m₁ m₂ T₁_t T₂_t δ α γ Λ₁₂ Λ₂₁ : ℝ} (Θ₁ Θ₂ Θ₁₂ Θ₂₁ : ℝ)
    (hc : c₁₂ = ε * c₂₁) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hc₂₁ : 0 ≤ c₂₁) (hz : 0 ≤ z)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ m₁ * (1 - δ))
    (u₁ u₂ u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d))
    (hΛ₁₂ : Λ₁₂ = monoPolyLambda12 0 α γ T₁_t T₂_t Θ₂ u₁ u₂)
    (hΛ₂₁ : Λ₂₁ = interTemp21 d 0 m₁ ε δ α γ ((d : ℝ) * T₁_t) ((d : ℝ) * T₂_t) u₁ u₂)
    {f₁ f₂ : PhaseSpace d 0 → ℝ} (hf₁v : IsVelEntropyRegular f₁) (hf₂v : IsVelEntropyRegular f₂)
    (hn₁ : numberDensity f₁ = n₁) (hn₂ : numberDensity f₂ = n₂) (hu₁ : meanVelocity f₁ = u₁)
    (hu₂ : meanVelocity f₂ = u₂) (hT₁ : transTemp m₁ f₁ = T₁_t) (hT₂ : transTemp m₂ f₂ = T₂_t) :
    interSpeciesDissipation z c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁ u₂ u₁₂ u₂₁
        T₁_t Θ₁ T₂_t Θ₂ Λ₁₂ Θ₁₂ Λ₂₁ Θ₂₁ f₁ f₂ ≤ 0 ∧
      ∀ {c₁₁ c₂₂ : ℝ}, 0 ≤ c₁₁ → 0 ≤ c₂₂ →
        totalEntropyProduction z c₁₁ c₂₂ c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁ u₂ u₁₂ u₂₁
          T₁_t Θ₁ T₂_t Θ₂ Λ₁₂ Θ₁₂ Λ₂₁ Θ₂₁ f₁ f₂ ≤ 0 := by
  have hT₁_pos : 0 < T₁_t := hT₁ ▸ transTemp_pos hd hm₁ hf₁v.pos hf₁v.fpRegular
  have hT₂_pos : 0 < T₂_t := hT₂ ▸ transTemp_pos hd hm₂ hf₂v.pos hf₂v.fpRegular
  refine zero_and_forall_nonneg (by simp [totalEntropyProduction_apply]) fun hc₁₁ hc₂₂ ↦ ?_
  rw [totalEntropyProduction_apply,
    interSpeciesDissipation_mono_left_indep_theta z c₁₂ c₂₁ n₁ n₂ m₁ m₂
      u₁ u₂ u₁₂ u₂₁ T₁_t Θ₁ Θ₁ T₂_t Θ₂ Λ₁₂ Θ₁₂ Λ₁₂ Λ₂₁ Θ₂₁ f₁ f₂,
    interSpeciesDissipation_mono_right_indep_theta z c₁₂ c₂₁ n₁ n₂ m₁ m₂
      u₁ u₂ u₁₂ u₂₁ T₁_t Θ₁ T₂_t Θ₂ Θ₂ Λ₁₂ Λ₁₂ Λ₂₁ Θ₂₁ Λ₂₁ f₁ f₂, ← totalEntropyProduction_apply]
  exact totalEntropyProduction_equalDOF_le_zero (l := 0) hd hc₁₁ hc₂₂ hc hε₀ hε₁ hc₂₁ hz hm₁ hm₂
    hT₁_pos (Or.inl rfl) hT₂_pos (Or.inl rfl) hα₀ hα₁ hγ₀ hγ₁ u₁ u₂ u₁₂ u₂₁
    (by rw [hΛ₁₂, monoPolyLambda12_eq_interTemp12]; simp) (by rw [hΛ₂₁]; simp)
    hf₁v (isEtaEntropyRegular_mono hf₁v) hf₂v (isEtaEntropyRegular_mono hf₂v)
    hn₁ hn₂ hu₁ hu₂ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    (by rw [hT₁]; simp) (by rw [hT₂]; simp)

/-- Equilibrium characterization for `l₁ = l₂ = 0` under `monoPolyLambda12 0` and
`interTemp21 d 0`. -/
theorem monoMono_hTheorem_eq_zero_iff {d : ℕ} (hd : 0 < d)
    {z c₁₂ c₂₁ ε n₁ n₂ m₁ m₂ T₁_t T₂_t δ α γ Λ₁₂ Λ₂₁ : ℝ} (Θ₁ Θ₂ Θ₁₂ Θ₂₁ : ℝ)
    (hc : c₁₂ = ε * c₂₁) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hc₂₁ : 0 < c₂₁) (hz : 0 < z)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hδ : δ < 1) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ m₁ * (1 - δ))
    (u₁ u₂ u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d))
    (hΛ₁₂ : Λ₁₂ = monoPolyLambda12 0 α γ T₁_t T₂_t Θ₂ u₁ u₂)
    (hΛ₂₁ : Λ₂₁ = interTemp21 d 0 m₁ ε δ α γ ((d : ℝ) * T₁_t) ((d : ℝ) * T₂_t) u₁ u₂)
    {f₁ f₂ : PhaseSpace d 0 → ℝ} (hf₁v : IsVelEntropyRegular f₁) (hf₂v : IsVelEntropyRegular f₂)
    (hn₁ : numberDensity f₁ = n₁) (hn₂ : numberDensity f₂ = n₂) (hu₁ : meanVelocity f₁ = u₁)
    (hu₂ : meanVelocity f₂ = u₂) (hT₁ : transTemp m₁ f₁ = T₁_t) (hT₂ : transTemp m₂ f₂ = T₂_t) :
    (interSpeciesDissipation z c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁ u₂ u₁₂ u₂₁
          T₁_t Θ₁ T₂_t Θ₂ Λ₁₂ Θ₁₂ Λ₂₁ Θ₂₁ f₁ f₂ = 0 ↔
        f₁ = maxwellian d 0 n₁ m₁ u₁ T₁_t Θ₁ ∧ f₂ = maxwellian d 0 n₂ m₂ u₂ T₂_t Θ₂ ∧
          u₁ = u₂ ∧ T₁_t = T₂_t) ∧
      ∀ {c₁₁ c₂₂ : ℝ}, 0 ≤ c₁₁ → 0 ≤ c₂₂ →
        (totalEntropyProduction z c₁₁ c₂₂ c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁ u₂ u₁₂ u₂₁
            T₁_t Θ₁ T₂_t Θ₂ Λ₁₂ Θ₁₂ Λ₂₁ Θ₂₁ f₁ f₂ = 0 ↔
          f₁ = maxwellian d 0 n₁ m₁ u₁ T₁_t Θ₁ ∧ f₂ = maxwellian d 0 n₂ m₂ u₂ T₂_t Θ₂ ∧
            u₁ = u₂ ∧ T₁_t = T₂_t) := by
  have hT₁_pos : 0 < T₁_t := hT₁ ▸ transTemp_pos hd hm₁ hf₁v.pos hf₁v.fpRegular
  have hT₂_pos : 0 < T₂_t := hT₂ ▸ transTemp_pos hd hm₂ hf₂v.pos hf₂v.fpRegular
  refine zero_and_forall_nonneg (by simp [totalEntropyProduction_apply]) fun hc₁₁ hc₂₂ ↦ ?_
  rw [totalEntropyProduction_apply,
    interSpeciesDissipation_mono_left_indep_theta z c₁₂ c₂₁ n₁ n₂ m₁ m₂
      u₁ u₂ u₁₂ u₂₁ T₁_t Θ₁ Θ₁ T₂_t Θ₂ Λ₁₂ Θ₁₂ Λ₁₂ Λ₂₁ Θ₂₁ f₁ f₂,
    interSpeciesDissipation_mono_right_indep_theta z c₁₂ c₂₁ n₁ n₂ m₁ m₂
      u₁ u₂ u₁₂ u₂₁ T₁_t Θ₁ T₂_t Θ₂ Θ₂ Λ₁₂ Λ₁₂ Λ₂₁ Θ₂₁ Λ₂₁ f₁ f₂,
    ← totalEntropyProduction_apply,
    totalEntropyProduction_equalDOF_eq_zero_iff (l := 0) hd hc₁₁ hc₂₂ hc hε₀ hε₁ hc₂₁ hz hm₁
      hm₂ hT₁_pos (Or.inl rfl) hT₂_pos (Or.inl rfl) hδ hα₀ hα₁ hγ₀ hγ₁ u₁ u₂ u₁₂ u₂₁
      (by rw [hΛ₁₂, monoPolyLambda12_eq_interTemp12]; simp) (by rw [hΛ₂₁]; simp)
      hf₁v (isEtaEntropyRegular_mono hf₁v) hf₂v (isEtaEntropyRegular_mono hf₂v)
      hn₁ hn₂ hu₁ hu₂ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      (by rw [hT₁]; simp) (by rw [hT₂]; simp), hT₁, hT₂]
  simp

end Papers.arxiv_2501_04029

end
