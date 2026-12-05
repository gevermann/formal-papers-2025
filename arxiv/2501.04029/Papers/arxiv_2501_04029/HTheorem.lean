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

public import Papers.arxiv_2501_04029.SingleSpeciesH
public import Papers.arxiv_2501_04029.Positivity

/-!
# Mixture H-Theorem and Total Entropy Production Inequality

Formalization of Section 5 part 2 of Marlies Pirner,
*"A consistent non-linear Fokker-Planck model for a gas mixture of polyatomic molecules"*,
`arXiv:2501.04029v1` (2024), covering Assumption `\label{assump}` items 4–5, the mixture entropy
functional `\eqref{H-funct}`, Theorem `\label{H-theorem}` with its monoatomic remark, and the
total mixture entropy-inequality corollary, proved under standard Lean axioms.

## Main declarations

* Common relaxation weight and mixture entropy (`\eqref{H-funct}`):
  `commonRelaxationWeight_iff`, `z_mul_intra_coeff`, `mixtureEntropy`, and
  `mixtureEntropy_eq_combined_integral`.
* Weighted inter-species dissipation functional (`I`): `pairDissipation`,
  `interSpeciesDissipation`, advection–diffusion equivalences (`pairDissipation_eq_advDiff`,
  `interSpeciesDissipation_eq_advDiff`), Fisher-information decomposition
  `pairDissipation_eq_fisher`, exact Maxwellian evaluation `pairDissipation_maxwellian_eq`, and
  the `u_k`-centered Cramér–Rao + harmonic-mean thermal upper bound (`pairDissipation_le_thermal`,
  `pairDissipation_eq_thermal_iff`).
* Theorem `\label{H-theorem}` for equal internal degrees of freedom (`l₁ = l₂ = l`, including
  `l = 0`) under the Section 3 closure `\eqref{contemp}`–`\eqref{temp}`:
  `hTheorem_equalDOF_le_zero` and `hTheorem_equalDOF_eq_zero_iff`.
* Theorem `\label{H-theorem}` and monoatomic remark for arbitrary `l₁, l₂ : ℕ` via the
  energy-conserving temperature-mixture closure: `tempClosureT12`, `tempClosureT21`,
  `tempClosureT12_pos`, `tempClosureT21_pos`, `conservation_total_energy_tempClosure`,
  `hTheorem_tempClosure_le_zero`, and `hTheorem_tempClosure_eq_zero_iff`.
* Total mixture entropy production and kinetic right-hand side identity:
  `totalEntropyProduction`, `totalEntropyProduction_eq_rhs_integral`,
  `totalEntropyProduction_equalDOF_le_zero`, `totalEntropyProduction_equalDOF_eq_zero_iff`,
  `totalEntropyProduction_tempClosure_le_zero`, and
  `totalEntropyProduction_tempClosure_eq_zero_iff`.

## Source correspondence and errata

* Assumption `\label{assump}` item 5 and `\eqref{H-funct}`: independence of
  `1 / z = (1 / Z_k^r) ((d + l_k) / d)` from `k ∈ {1, 2}` is equivalent to
  `Z₂^r / Z₁^r = (d + l₂) / (d + l₁)` (`commonRelaxationWeight_iff`), the reciprocal of the
  printed ratio `(d + l₁) / (d + l₂)` when `l₁ ≠ l₂`.
* Assumption `\label{assump}` item 4: centering the velocity Fisher-information defects at `u₁`
  and `u₂` rather than `u₁₂` and `u₂₁` (`pairDissipation_le_thermal`) and combining Cramér–Rao with
  harmonic-mean Cauchy–Schwarz on `T_k = (d T_k^t + l_k T_k^r) / (d + l_k)` yields the bound
  `n_k (d + l_k) (1 - T'_k / T_k)` directly (`pairDissipation_le_thermal`). Consequently, the
  mixture H-theorems hold across the full range `0 ≤ α ≤ 1` (`α < 1` for rigidity),
  `ε (1 - α) (d + l₁) ≤ d + l₂` (automatic from `ε ≤ 1` when `l₁ ≤ l₂`), and
  `0 ≤ γ ≤ m₁ (1 - δ)` (with `δ < 1` for rigidity and no lower bound on `δ` or equality on `γ`),
  covering every valid parameter choice in Assumption `\label{assump}` item 4.
* Theorem `\label{H-theorem}`: `interSpeciesDissipation`
  restores the collision prefactors `c₁₂ n₂`, `c₂₁ n₁`, and `z` used in the proof steps and needed
  for `∂_t H = c₁₁ n₁ I₁ + c₂₂ n₂ I₂ + I` (`totalEntropyProduction_eq_rhs_integral`). When
  `l₁ = l₂ = l`, the Section 3 closure `interTemp12` / `interTemp21` satisfies `I ≤ 0` with exact
  Maxwellian equilibrium characterization (`hTheorem_equalDOF_le_zero`,
  `hTheorem_equalDOF_eq_zero_iff`). For unequal internal degrees of freedom `l₁ ≠ l₂` (including
  `l₁ = 0` or `l₂ = 0`), mixing equilibrium temperatures `T₁, T₂` directly via `tempClosureT12`
  and `tempClosureT21` preserves total energy conservation (`conservation_total_energy_tempClosure`)
  and establishes `I ≤ 0` and full equilibrium rigidity for all `l₁, l₂ : ℕ`
  (`hTheorem_tempClosure_le_zero`, `hTheorem_tempClosure_eq_zero_iff`).
-/

public section

noncomputable section

namespace Papers.arxiv_2501_04029

open MeasureTheory Real KineticTheory
open scoped ContDiff RealInnerProductSpace Topology

/-! ### 1. Common relaxation weight `z` and mixture entropy functional -/

section CommonWeightAndEntropy

/-- Equivalence between equality of the intra-species relaxation weights
`(1 / Z₁) ((d + l₁) / d) = (1 / Z₂) ((d + l₂) / d)` and the ratio condition
`Z₂ / Z₁ = (d + l₂) / (d + l₁)` when `0 < d`, `0 < Z₁`, and `0 < Z₂`. -/
theorem commonRelaxationWeight_iff {d : ℕ} (hd : 0 < d) (l₁ l₂ : ℕ) {Z₁ Z₂ : ℝ}
    (hZ₁ : 0 < Z₁) (hZ₂ : 0 < Z₂) :
    (1 / Z₁) * (((d : ℝ) + (l₁ : ℝ)) / (d : ℝ)) =
        (1 / Z₂) * (((d : ℝ) + (l₂ : ℝ)) / (d : ℝ)) ↔
      Z₂ / Z₁ = ((d : ℝ) + (l₂ : ℝ)) / ((d : ℝ) + (l₁ : ℝ)) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hdl₁ : (d : ℝ) + (l₁ : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < d + l₁).ne'
  constructor <;> intro h
  · field_simp [hd0, hZ₁.ne', hZ₂.ne'] at h; field_simp [hZ₁.ne', hdl₁]; linarith
  · field_simp [hZ₁.ne', hdl₁] at h; field_simp [hd0, hZ₁.ne', hZ₂.ne']; linarith

/-- Scaling identity `z * ((c_kk * n_k / Z_r) * ((d + l) / d)) = c_kk * n_k` when `0 < z` and
`1 / z = (1 / Z_r) * ((d + l) / d)`. -/
theorem z_mul_intra_coeff {d l : ℕ} (c_kk n_k Z_r : ℝ) {z : ℝ} (hz : 0 < z)
    (hz_eq : 1 / z = (1 / Z_r) * (((d : ℝ) + (l : ℝ)) / (d : ℝ))) :
    z * ((c_kk * n_k / Z_r) * (((d : ℝ) + (l : ℝ)) / (d : ℝ))) = c_kk * n_k := by
  calc z * ((c_kk * n_k / Z_r) * (((d : ℝ) + (l : ℝ)) / (d : ℝ)))
      = c_kk * n_k * (z * ((1 / Z_r) * (((d : ℝ) + (l : ℝ)) / (d : ℝ)))) := by ring
    _ = c_kk * n_k * (z * (1 / z)) := by rw [← hz_eq]
    _ = c_kk * n_k := by rw [mul_one_div_cancel hz.ne', mul_one]

/-- Total mixture entropy functional
`H(f₁, f₂) = (∫ f₁ log f₁ + z ∫ M₁ log M₁) + (∫ f₂ log f₂ + z ∫ M₂ log M₂)`. -/
def mixtureEntropy {d l₁ l₂ : ℕ} (z n₁ m₁ Λ₁ Θ₁ n₂ m₂ Λ₂ Θ₂ : ℝ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin d))
    (f₁ : PhaseSpace d l₁ → ℝ) (f₂ : PhaseSpace d l₂ → ℝ) : ℝ :=
  let M₁ := maxwellian d l₁ n₁ m₁ u₁ Λ₁ Θ₁
  let M₂ := maxwellian d l₂ n₂ m₂ u₂ Λ₂ Θ₂
  ((∫ w, f₁ w * Real.log (f₁ w)) + z * ∫ w, M₁ w * Real.log (M₁ w)) +
    ((∫ w, f₂ w * Real.log (f₂ w)) + z * ∫ w, M₂ w * Real.log (M₂ w))

theorem mixtureEntropy_def {d l₁ l₂ : ℕ} (z n₁ m₁ Λ₁ Θ₁ n₂ m₂ Λ₂ Θ₂ : ℝ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    mixtureEntropy (d := d) (l₁ := l₁) (l₂ := l₂) z n₁ m₁ Λ₁ Θ₁ n₂ m₂ Λ₂ Θ₂ u₁ u₂ =
      fun f₁ f₂ ↦
        ((∫ w, f₁ w * Real.log (f₁ w)) + z * ∫ w, maxwellian d l₁ n₁ m₁ u₁ Λ₁ Θ₁ w *
          Real.log (maxwellian d l₁ n₁ m₁ u₁ Λ₁ Θ₁ w)) +
        ((∫ w, f₂ w * Real.log (f₂ w)) + z * ∫ w, maxwellian d l₂ n₂ m₂ u₂ Λ₂ Θ₂ w *
          Real.log (maxwellian d l₂ n₂ m₂ u₂ Λ₂ Θ₂ w)) := by rfl

@[simp]
theorem mixtureEntropy_apply {d l₁ l₂ : ℕ} (z n₁ m₁ Λ₁ Θ₁ n₂ m₂ Λ₂ Θ₂ : ℝ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin d))
    (f₁ : PhaseSpace d l₁ → ℝ) (f₂ : PhaseSpace d l₂ → ℝ) :
    mixtureEntropy z n₁ m₁ Λ₁ Θ₁ n₂ m₂ Λ₂ Θ₂ u₁ u₂ f₁ f₂ =
      ((∫ w, f₁ w * Real.log (f₁ w)) + z * ∫ w, maxwellian d l₁ n₁ m₁ u₁ Λ₁ Θ₁ w *
        Real.log (maxwellian d l₁ n₁ m₁ u₁ Λ₁ Θ₁ w)) +
      ((∫ w, f₂ w * Real.log (f₂ w)) + z * ∫ w, maxwellian d l₂ n₂ m₂ u₂ Λ₂ Θ₂ w *
        Real.log (maxwellian d l₂ n₂ m₂ u₂ Λ₂ Θ₂ w)) := by rfl

/-- Combined-integrand representation of `mixtureEntropy` for entropy-regular distributions. -/
theorem mixtureEntropy_eq_combined_integral {d l₁ l₂ : ℕ} (z : ℝ)
    {n₁ m₁ Λ₁ Θ₁ n₂ m₂ Λ₂ Θ₂ : ℝ} (hn₁ : 0 < n₁) (hm₁ : 0 < m₁) (hΛ₁ : 0 < Λ₁)
    (hΘ₁ : l₁ = 0 ∨ 0 < Θ₁) (hn₂ : 0 < n₂) (hm₂ : 0 < m₂) (hΛ₂ : 0 < Λ₂)
    (hΘ₂ : l₂ = 0 ∨ 0 < Θ₂) (u₁ u₂ : EuclideanSpace ℝ (Fin d))
    {f₁ : PhaseSpace d l₁ → ℝ} {f₂ : PhaseSpace d l₂ → ℝ}
    (hf₁v : IsVelEntropyRegular f₁) (hf₂v : IsVelEntropyRegular f₂) :
    mixtureEntropy z n₁ m₁ Λ₁ Θ₁ n₂ m₂ Λ₂ Θ₂ u₁ u₂ f₁ f₂ =
      (∫ w, (f₁ w * Real.log (f₁ w) + z * (maxwellian d l₁ n₁ m₁ u₁ Λ₁ Θ₁ w *
          Real.log (maxwellian d l₁ n₁ m₁ u₁ Λ₁ Θ₁ w)))) +
        (∫ w, (f₂ w * Real.log (f₂ w) + z * (maxwellian d l₂ n₂ m₂ u₂ Λ₂ Θ₂ w *
          Real.log (maxwellian d l₂ n₂ m₂ u₂ Λ₂ Θ₂ w)))) := by
  have hf₁_i : Integrable (fun w ↦ f₁ w * Real.log (f₁ w)) :=
    hf₁v.integrable_log_mul.congr (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hf₂_i : Integrable (fun w ↦ f₂ w * Real.log (f₂ w)) :=
    hf₂v.integrable_log_mul.congr (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  rw [mixtureEntropy_apply,
    integral_add hf₁_i ((integrable_maxwellian_mul_log hn₁ hm₁ u₁ hΛ₁ hΘ₁).const_mul z),
    integral_const_mul,
    integral_add hf₂_i ((integrable_maxwellian_mul_log hn₂ hm₂ u₂ hΛ₂ hΘ₂).const_mul z),
    integral_const_mul]

end CommonWeightAndEntropy

/-! ### 2. Weighted inter-species dissipation functional and thermal Fisher upper bound -/

section InterSpeciesFunctional

/-- Four-integral collision-weighted pair dissipation functional of `(f₁, f₂)` toward the target
Maxwellians `maxwellian d l₁ n₁ m₁ u₁₂ Λ₁₂ Θ₁₂` and `maxwellian d l₂ n₂ m₂ u₂₁ Λ₂₁ Θ₂₁`. -/
def pairDissipation {d l₁ l₂ : ℕ} (c₁₂ c₂₁ n₁ n₂ m₁ m₂ : ℝ)
    (u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d)) (Λ₁₂ Θ₁₂ Λ₂₁ Θ₂₁ : ℝ)
    (f₁ : PhaseSpace d l₁ → ℝ) (f₂ : PhaseSpace d l₂ → ℝ) : ℝ :=
  let M₁₂ := maxwellian d l₁ n₁ m₁ u₁₂ Λ₁₂ Θ₁₂
  let M₂₁ := maxwellian d l₂ n₂ m₂ u₂₁ Λ₂₁ Θ₂₁
  c₁₂ * n₂ * ((∫ w, fpVelDivOp (Λ₁₂ / m₁) M₁₂ f₁ w * Real.log (f₁ w)) +
      (∫ w, fpEtaDivOp (Θ₁₂ / m₁) M₁₂ f₁ w * Real.log (f₁ w))) +
    c₂₁ * n₁ * ((∫ w, fpVelDivOp (Λ₂₁ / m₂) M₂₁ f₂ w * Real.log (f₂ w)) +
      (∫ w, fpEtaDivOp (Θ₂₁ / m₂) M₂₁ f₂ w * Real.log (f₂ w)))

theorem pairDissipation_def {d l₁ l₂ : ℕ} (c₁₂ c₂₁ n₁ n₂ m₁ m₂ : ℝ)
    (u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d)) (Λ₁₂ Θ₁₂ Λ₂₁ Θ₂₁ : ℝ) :
    pairDissipation (l₁ := l₁) (l₂ := l₂) c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁₂ u₂₁ Λ₁₂ Θ₁₂ Λ₂₁ Θ₂₁ =
      fun f₁ f₂ ↦ c₁₂ * n₂ *
          ((∫ w, fpVelDivOp (Λ₁₂ / m₁) (maxwellian d l₁ n₁ m₁ u₁₂ Λ₁₂ Θ₁₂) f₁ w *
              Real.log (f₁ w)) +
            (∫ w, fpEtaDivOp (Θ₁₂ / m₁) (maxwellian d l₁ n₁ m₁ u₁₂ Λ₁₂ Θ₁₂) f₁ w *
              Real.log (f₁ w))) +
        c₂₁ * n₁ *
          ((∫ w, fpVelDivOp (Λ₂₁ / m₂) (maxwellian d l₂ n₂ m₂ u₂₁ Λ₂₁ Θ₂₁) f₂ w *
              Real.log (f₂ w)) +
            (∫ w, fpEtaDivOp (Θ₂₁ / m₂) (maxwellian d l₂ n₂ m₂ u₂₁ Λ₂₁ Θ₂₁) f₂ w *
              Real.log (f₂ w))) := by rfl

@[simp]
theorem pairDissipation_apply {d l₁ l₂ : ℕ} (c₁₂ c₂₁ n₁ n₂ m₁ m₂ : ℝ)
    (u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d)) (Λ₁₂ Θ₁₂ Λ₂₁ Θ₂₁ : ℝ)
    (f₁ : PhaseSpace d l₁ → ℝ) (f₂ : PhaseSpace d l₂ → ℝ) :
    pairDissipation c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁₂ u₂₁ Λ₁₂ Θ₁₂ Λ₂₁ Θ₂₁ f₁ f₂ =
      c₁₂ * n₂ *
        ((∫ w, fpVelDivOp (Λ₁₂ / m₁) (maxwellian d l₁ n₁ m₁ u₁₂ Λ₁₂ Θ₁₂) f₁ w * Real.log (f₁ w)) +
          (∫ w, fpEtaDivOp (Θ₁₂ / m₁) (maxwellian d l₁ n₁ m₁ u₁₂ Λ₁₂ Θ₁₂) f₁ w *
            Real.log (f₁ w))) +
      c₂₁ * n₁ *
        ((∫ w, fpVelDivOp (Λ₂₁ / m₂) (maxwellian d l₂ n₂ m₂ u₂₁ Λ₂₁ Θ₂₁) f₂ w * Real.log (f₂ w)) +
          (∫ w, fpEtaDivOp (Θ₂₁ / m₂) (maxwellian d l₂ n₂ m₂ u₂₁ Λ₂₁ Θ₂₁) f₂ w *
            Real.log (f₂ w))) := by rfl

/-- Full eight-integral inter-species entropy dissipation functional `I` coupling `(f₁, f₂)` with
`z`-weighted temperature-closure dissipation on `(M₁, M₂)`. -/
def interSpeciesDissipation {d l₁ l₂ : ℕ} (z c₁₂ c₂₁ n₁ n₂ m₁ m₂ : ℝ)
    (u₁ u₂ u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d)) (Λ₁ Θ₁ Λ₂ Θ₂ Λ₁₂ Θ₁₂ Λ₂₁ Θ₂₁ : ℝ)
    (f₁ : PhaseSpace d l₁ → ℝ) (f₂ : PhaseSpace d l₂ → ℝ) : ℝ :=
  let M₁ := maxwellian d l₁ n₁ m₁ u₁ Λ₁ Θ₁
  let M₂ := maxwellian d l₂ n₂ m₂ u₂ Λ₂ Θ₂
  let T₁₂ := totalTemp d l₁ Λ₁₂ Θ₁₂
  let T₂₁ := totalTemp d l₂ Λ₂₁ Θ₂₁
  pairDissipation c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁₂ u₂₁ Λ₁₂ Θ₁₂ Λ₂₁ Θ₂₁ f₁ f₂ +
    z * pairDissipation c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁₂ u₂₁ T₁₂ T₁₂ T₂₁ T₂₁ M₁ M₂

theorem interSpeciesDissipation_def {d l₁ l₂ : ℕ} (z c₁₂ c₂₁ n₁ n₂ m₁ m₂ : ℝ)
    (u₁ u₂ u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d)) (Λ₁ Θ₁ Λ₂ Θ₂ Λ₁₂ Θ₁₂ Λ₂₁ Θ₂₁ : ℝ) :
    interSpeciesDissipation (l₁ := l₁) (l₂ := l₂) z c₁₂ c₂₁ n₁ n₂ m₁ m₂
        u₁ u₂ u₁₂ u₂₁ Λ₁ Θ₁ Λ₂ Θ₂ Λ₁₂ Θ₁₂ Λ₂₁ Θ₂₁ = fun f₁ f₂ ↦
      pairDissipation c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁₂ u₂₁ Λ₁₂ Θ₁₂ Λ₂₁ Θ₂₁ f₁ f₂ +
        z * pairDissipation c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁₂ u₂₁
          (totalTemp d l₁ Λ₁₂ Θ₁₂) (totalTemp d l₁ Λ₁₂ Θ₁₂)
          (totalTemp d l₂ Λ₂₁ Θ₂₁) (totalTemp d l₂ Λ₂₁ Θ₂₁)
          (maxwellian d l₁ n₁ m₁ u₁ Λ₁ Θ₁) (maxwellian d l₂ n₂ m₂ u₂ Λ₂ Θ₂) := by rfl

@[simp]
theorem interSpeciesDissipation_apply {d l₁ l₂ : ℕ} (z c₁₂ c₂₁ n₁ n₂ m₁ m₂ : ℝ)
    (u₁ u₂ u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d)) (Λ₁ Θ₁ Λ₂ Θ₂ Λ₁₂ Θ₁₂ Λ₂₁ Θ₂₁ : ℝ)
    (f₁ : PhaseSpace d l₁ → ℝ) (f₂ : PhaseSpace d l₂ → ℝ) :
    interSpeciesDissipation z c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁ u₂ u₁₂ u₂₁ Λ₁ Θ₁ Λ₂ Θ₂ Λ₁₂ Θ₁₂ Λ₂₁ Θ₂₁
        f₁ f₂ =
      pairDissipation c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁₂ u₂₁ Λ₁₂ Θ₁₂ Λ₂₁ Θ₂₁ f₁ f₂ +
        z * pairDissipation c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁₂ u₂₁
          (totalTemp d l₁ Λ₁₂ Θ₁₂) (totalTemp d l₁ Λ₁₂ Θ₁₂)
          (totalTemp d l₂ Λ₂₁ Θ₂₁) (totalTemp d l₂ Λ₂₁ Θ₂₁)
          (maxwellian d l₁ n₁ m₁ u₁ Λ₁ Θ₁) (maxwellian d l₂ n₂ m₂ u₂ Λ₂ Θ₂) := by rfl

private lemma contDiffAt_maxwellian_vel_ht {d l : ℕ} (n m : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (Λ Θ : ℝ) (w : PhaseSpace d l) :
    ContDiffAt ℝ 2 (fun v ↦ maxwellian d l n m u Λ Θ (v, w.2)) w.1 :=
  ((contDiff_maxwellian d l n m u Λ Θ).comp (contDiff_id.prodMk contDiff_const)).contDiffAt

private lemma contDiffAt_maxwellian_eta_ht {d l : ℕ} (n m : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (Λ Θ : ℝ) (w : PhaseSpace d l) :
    ContDiffAt ℝ 2 (fun η ↦ maxwellian d l n m u Λ Θ (w.1, η)) w.2 :=
  ((contDiff_maxwellian d l n m u Λ Θ).comp (contDiff_const.prodMk contDiff_id)).contDiffAt

private lemma numberDensity_pos_of_vel_ht {d l : ℕ} {f : PhaseSpace d l → ℝ}
    (hfv : IsVelEntropyRegular f) : 0 < numberDensity f :=
  numberDensity_pos hfv.pos
    (by simpa using hfv.fpRegular.integrable_mul 0 0 (by decide) (by decide))

/-- Advection–diffusion equivalence for `pairDissipation`. -/
theorem pairDissipation_eq_advDiff {d l₁ l₂ : ℕ} (c₁₂ c₂₁ : ℝ) {n₁ n₂ m₁ m₂ : ℝ}
    (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d)) {Λ₁₂ Θ₁₂ Λ₂₁ Θ₂₁ : ℝ}
    (hΛ₁₂ : 0 < Λ₁₂) (hΘ₁₂ : l₁ = 0 ∨ 0 < Θ₁₂) (hΛ₂₁ : 0 < Λ₂₁) (hΘ₂₁ : l₂ = 0 ∨ 0 < Θ₂₁)
    {f₁ : PhaseSpace d l₁ → ℝ} {f₂ : PhaseSpace d l₂ → ℝ}
    (hf₁v : ∀ w : PhaseSpace d l₁, ContDiffAt ℝ 2 (fun v ↦ f₁ (v, w.2)) w.1)
    (hf₁η : ∀ w : PhaseSpace d l₁, ContDiffAt ℝ 2 (fun η ↦ f₁ (w.1, η)) w.2)
    (hf₂v : ∀ w : PhaseSpace d l₂, ContDiffAt ℝ 2 (fun v ↦ f₂ (v, w.2)) w.1)
    (hf₂η : ∀ w : PhaseSpace d l₂, ContDiffAt ℝ 2 (fun η ↦ f₂ (w.1, η)) w.2) :
    pairDissipation c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁₂ u₂₁ Λ₁₂ Θ₁₂ Λ₂₁ Θ₂₁ f₁ f₂ =
      c₁₂ * n₂ * ((∫ w, fpVelOp u₁₂ (Λ₁₂ / m₁) f₁ w * Real.log (f₁ w)) +
          (∫ w, fpEtaOp (Θ₁₂ / m₁) f₁ w * Real.log (f₁ w))) +
        c₂₁ * n₁ * ((∫ w, fpVelOp u₂₁ (Λ₂₁ / m₂) f₂ w * Real.log (f₂ w)) +
          (∫ w, fpEtaOp (Θ₂₁ / m₂) f₂ w * Real.log (f₂ w))) := by
  rw [pairDissipation_apply]
  simp_rw [fun w ↦ fpVelDivOp_maxwellian hn₁ hm₁ u₁₂ hΛ₁₂ hΘ₁₂ (hf₁v w),
    fun w ↦ fpEtaDivOp_maxwellian hn₁ hm₁ u₁₂ hΛ₁₂ hΘ₁₂ (hf₁η w),
    fun w ↦ fpVelDivOp_maxwellian hn₂ hm₂ u₂₁ hΛ₂₁ hΘ₂₁ (hf₂v w),
    fun w ↦ fpEtaDivOp_maxwellian hn₂ hm₂ u₂₁ hΛ₂₁ hΘ₂₁ (hf₂η w)]

/-- Advection–diffusion equivalence for `interSpeciesDissipation`. -/
theorem interSpeciesDissipation_eq_advDiff {d l₁ l₂ : ℕ} (hd : 0 < d) (z c₁₂ c₂₁ : ℝ)
    {n₁ n₂ m₁ m₂ : ℝ} (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (u₁ u₂ u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d)) (Λ₁ Θ₁ Λ₂ Θ₂ : ℝ)
    {Λ₁₂ Θ₁₂ Λ₂₁ Θ₂₁ : ℝ} (hΛ₁₂ : 0 < Λ₁₂) (hΘ₁₂ : l₁ = 0 ∨ 0 < Θ₁₂)
    (hΛ₂₁ : 0 < Λ₂₁) (hΘ₂₁ : l₂ = 0 ∨ 0 < Θ₂₁)
    {f₁ : PhaseSpace d l₁ → ℝ} {f₂ : PhaseSpace d l₂ → ℝ}
    (hf₁v : ∀ w : PhaseSpace d l₁, ContDiffAt ℝ 2 (fun v ↦ f₁ (v, w.2)) w.1)
    (hf₁η : ∀ w : PhaseSpace d l₁, ContDiffAt ℝ 2 (fun η ↦ f₁ (w.1, η)) w.2)
    (hf₂v : ∀ w : PhaseSpace d l₂, ContDiffAt ℝ 2 (fun v ↦ f₂ (v, w.2)) w.1)
    (hf₂η : ∀ w : PhaseSpace d l₂, ContDiffAt ℝ 2 (fun η ↦ f₂ (w.1, η)) w.2) :
    interSpeciesDissipation z c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁ u₂ u₁₂ u₂₁ Λ₁ Θ₁ Λ₂ Θ₂ Λ₁₂ Θ₁₂ Λ₂₁ Θ₂₁
        f₁ f₂ =
      (c₁₂ * n₂ * ((∫ w, fpVelOp u₁₂ (Λ₁₂ / m₁) f₁ w * Real.log (f₁ w)) +
            (∫ w, fpEtaOp (Θ₁₂ / m₁) f₁ w * Real.log (f₁ w))) +
          c₂₁ * n₁ * ((∫ w, fpVelOp u₂₁ (Λ₂₁ / m₂) f₂ w * Real.log (f₂ w)) +
            (∫ w, fpEtaOp (Θ₂₁ / m₂) f₂ w * Real.log (f₂ w)))) +
        z * (c₁₂ * n₂ * ((∫ w, fpVelOp u₁₂ (totalTemp d l₁ Λ₁₂ Θ₁₂ / m₁)
                (maxwellian d l₁ n₁ m₁ u₁ Λ₁ Θ₁) w *
                Real.log (maxwellian d l₁ n₁ m₁ u₁ Λ₁ Θ₁ w)) +
              (∫ w, fpEtaOp (totalTemp d l₁ Λ₁₂ Θ₁₂ / m₁) (maxwellian d l₁ n₁ m₁ u₁ Λ₁ Θ₁) w *
                Real.log (maxwellian d l₁ n₁ m₁ u₁ Λ₁ Θ₁ w))) +
            c₂₁ * n₁ * ((∫ w, fpVelOp u₂₁ (totalTemp d l₂ Λ₂₁ Θ₂₁ / m₂)
                (maxwellian d l₂ n₂ m₂ u₂ Λ₂ Θ₂) w *
                Real.log (maxwellian d l₂ n₂ m₂ u₂ Λ₂ Θ₂ w)) +
              (∫ w, fpEtaOp (totalTemp d l₂ Λ₂₁ Θ₂₁ / m₂) (maxwellian d l₂ n₂ m₂ u₂ Λ₂ Θ₂) w *
                Real.log (maxwellian d l₂ n₂ m₂ u₂ Λ₂ Θ₂ w)))) := by
  have hT₁₂ := totalTemp_pos_of_vel hd hΛ₁₂ hΘ₁₂
  have hT₂₁ := totalTemp_pos_of_vel hd hΛ₂₁ hΘ₂₁
  rw [interSpeciesDissipation_apply,
    pairDissipation_eq_advDiff c₁₂ c₂₁ hn₁ hn₂ hm₁ hm₂ u₁₂ u₂₁ hΛ₁₂ hΘ₁₂ hΛ₂₁ hΘ₂₁
      hf₁v hf₁η hf₂v hf₂η,
    pairDissipation_eq_advDiff c₁₂ c₂₁ hn₁ hn₂ hm₁ hm₂ u₁₂ u₂₁ hT₁₂ (Or.inr hT₁₂)
      hT₂₁ (Or.inr hT₂₁) (contDiffAt_maxwellian_vel_ht n₁ m₁ u₁ Λ₁ Θ₁)
      (contDiffAt_maxwellian_eta_ht n₁ m₁ u₁ Λ₁ Θ₁) (contDiffAt_maxwellian_vel_ht n₂ m₂ u₂ Λ₂ Θ₂)
      (contDiffAt_maxwellian_eta_ht n₂ m₂ u₂ Λ₂ Θ₂)]

/-- Fisher-information decomposition of `pairDissipation` via logarithmic integration by parts. -/
theorem pairDissipation_eq_fisher {d l₁ l₂ : ℕ} (c₁₂ c₂₁ : ℝ) {n₁ n₂ m₁ m₂ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d))
    {Λ₁₂ Θ₁₂ Λ₂₁ Θ₂₁ : ℝ} (hΛ₁₂ : 0 < Λ₁₂) (hΘ₁₂ : l₁ = 0 ∨ 0 < Θ₁₂)
    (hΛ₂₁ : 0 < Λ₂₁) (hΘ₂₁ : l₂ = 0 ∨ 0 < Θ₂₁)
    {f₁ : PhaseSpace d l₁ → ℝ} {f₂ : PhaseSpace d l₂ → ℝ}
    (hf₁v : IsVelEntropyRegular f₁) (hf₁η : IsEtaEntropyRegular f₁)
    (hf₂v : IsVelEntropyRegular f₂) (hf₂η : IsEtaEntropyRegular f₂)
    (hn₁ : numberDensity f₁ = n₁) (hn₂ : numberDensity f₂ = n₂) :
    pairDissipation c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁₂ u₂₁ Λ₁₂ Θ₁₂ Λ₂₁ Θ₂₁ f₁ f₂ =
      c₁₂ * n₂ * (((d : ℝ) * n₁ - (Λ₁₂ / m₁) * velFisherInfo f₁) +
          ((l₁ : ℝ) * n₁ - (Θ₁₂ / m₁) * etaFisherInfo f₁)) +
        c₂₁ * n₁ * (((d : ℝ) * n₂ - (Λ₂₁ / m₂) * velFisherInfo f₂) +
          ((l₂ : ℝ) * n₂ - (Θ₂₁ / m₂) * etaFisherInfo f₂)) := by
  have hn₁_pos : 0 < n₁ := hn₁ ▸ numberDensity_pos_of_vel_ht hf₁v
  have hn₂_pos : 0 < n₂ := hn₂ ▸ numberDensity_pos_of_vel_ht hf₂v
  rw [pairDissipation_apply,
    integral_fpVelDivOp_maxwellian_mul_log hn₁_pos.ne' hm₁ u₁₂ hΛ₁₂ hΘ₁₂ hf₁v,
    integral_fpEtaDivOp_maxwellian_mul_log hn₁_pos.ne' hm₁ u₁₂ hΛ₁₂ hΘ₁₂ hf₁η,
    integral_fpVelDivOp_maxwellian_mul_log hn₂_pos.ne' hm₂ u₂₁ hΛ₂₁ hΘ₂₁ hf₂v,
    integral_fpEtaDivOp_maxwellian_mul_log hn₂_pos.ne' hm₂ u₂₁ hΛ₂₁ hΘ₂₁ hf₂η,
    show ∫ w, f₁ w = n₁ by simpa [numberDensity_apply] using hn₁,
    show ∫ w, f₂ w = n₂ by simpa [numberDensity_apply] using hn₂]

/-- Exact closed-form evaluation of `pairDissipation` on nondegenerate polyatomic Maxwellians. -/
theorem pairDissipation_maxwellian_eq {d l₁ l₂ : ℕ} (c₁₂ c₂₁ : ℝ) {n₁ n₂ m₁ m₂ : ℝ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (u₁ u₂ u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d)) {Λ₁ Θ₁ Λ₂ Θ₂ Λ₁₂ Θ₁₂ Λ₂₁ Θ₂₁ : ℝ}
    (hΛ₁ : 0 < Λ₁) (hΘ₁ : l₁ = 0 ∨ 0 < Θ₁) (hΛ₂ : 0 < Λ₂) (hΘ₂ : l₂ = 0 ∨ 0 < Θ₂)
    (hΛ₁₂ : 0 < Λ₁₂) (hΘ₁₂ : l₁ = 0 ∨ 0 < Θ₁₂) (hΛ₂₁ : 0 < Λ₂₁) (hΘ₂₁ : l₂ = 0 ∨ 0 < Θ₂₁) :
    pairDissipation c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁₂ u₂₁ Λ₁₂ Θ₁₂ Λ₂₁ Θ₂₁
        (maxwellian d l₁ n₁ m₁ u₁ Λ₁ Θ₁) (maxwellian d l₂ n₂ m₂ u₂ Λ₂ Θ₂) =
      c₁₂ * n₂ * ((d : ℝ) * n₁ * (1 - Λ₁₂ / Λ₁) + (l₁ : ℝ) * n₁ * (1 - Θ₁₂ / Θ₁)) +
        c₂₁ * n₁ * ((d : ℝ) * n₂ * (1 - Λ₂₁ / Λ₂) + (l₂ : ℝ) * n₂ * (1 - Θ₂₁ / Θ₂)) := by
  rw [pairDissipation_eq_fisher c₁₂ c₂₁ hm₁ hm₂ u₁₂ u₂₁ hΛ₁₂ hΘ₁₂ hΛ₂₁ hΘ₂₁
      (isVelEntropyRegular_maxwellian hn₁ hm₁ u₁ hΛ₁ hΘ₁)
      (isEtaEntropyRegular_maxwellian hn₁ hm₁ u₁ hΛ₁ hΘ₁)
      (isVelEntropyRegular_maxwellian hn₂ hm₂ u₂ hΛ₂ hΘ₂)
      (isEtaEntropyRegular_maxwellian hn₂ hm₂ u₂ hΛ₂ hΘ₂)
      (numberDensity_maxwellian n₁ hm₁ u₁ hΛ₁ hΘ₁) (numberDensity_maxwellian n₂ hm₂ u₂ hΛ₂ hΘ₂),
    velFisherInfo_maxwellian hn₁ hm₁ u₁ hΛ₁ hΘ₁, etaFisherInfo_maxwellian hn₁ hm₁ u₁ hΛ₁ hΘ₁,
    velFisherInfo_maxwellian hn₂ hm₂ u₂ hΛ₂ hΘ₂, etaFisherInfo_maxwellian hn₂ hm₂ u₂ hΛ₂ hΘ₂]
  have hη₁ : (l₁ : ℝ) * n₁ - (Θ₁₂ / m₁) * ((l₁ : ℝ) * n₁ * m₁ / Θ₁) =
      (l₁ : ℝ) * n₁ * (1 - Θ₁₂ / Θ₁) := by
    rcases eq_or_ne l₁ 0 with rfl | hl₁
    · simp
    · have hΘ₁p := hΘ₁.resolve_left hl₁; field_simp [hm₁.ne', hΘ₁p.ne']
  have hη₂ : (l₂ : ℝ) * n₂ - (Θ₂₁ / m₂) * ((l₂ : ℝ) * n₂ * m₂ / Θ₂) =
      (l₂ : ℝ) * n₂ * (1 - Θ₂₁ / Θ₂) := by
    rcases eq_or_ne l₂ 0 with rfl | hl₂
    · simp
    · have hΘ₂p := hΘ₂.resolve_left hl₂; field_simp [hm₂.ne', hΘ₂p.ne']
  rw [hη₁, hη₂]; field_simp [hm₁.ne', hm₂.ne', hΛ₁.ne', hΛ₂.ne']

private lemma integral_norm_sq_div_mass_ht {E : Type*} [NormedAddCommGroup E] {d l : ℕ}
    {m : ℝ} (hm : 0 < m) {φ : PhaseSpace d l → E} {f : PhaseSpace d l → ℝ} {rhs : ℝ}
    (heq : ∫ w, m * ‖φ w‖ ^ 2 * f w = rhs) : ∫ w, ‖φ w‖ ^ 2 * f w = rhs / m := by
  rw [show (fun w : PhaseSpace d l ↦ m * ‖φ w‖ ^ 2 * f w) =
    fun w ↦ m * (‖φ w‖ ^ 2 * f w) from funext fun _ ↦ mul_assoc _ _ _, integral_const_mul] at heq
  simpa [hm.ne'] using congrArg (· / m) heq

private lemma d_trans_add_l_rot_maxwellian_ht {d l : ℕ} {n m : ℝ} (hn : n ≠ 0) (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ : ℝ} (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ) :
    (d : ℝ) * transTemp m (maxwellian d l n m u Λ Θ) +
        (l : ℝ) * rotTemp m (maxwellian d l n m u Λ Θ) =
      (d : ℝ) * Λ + (l : ℝ) * Θ := by
  have hd_eq : (d : ℝ) * transTemp m (maxwellian d l n m u Λ Θ) = (d : ℝ) * Λ := by
    rcases eq_or_ne d 0 with rfl | hd
    · simp
    · rw [transTemp_maxwellian (Nat.pos_of_ne_zero hd) hn hm u hΛ hΘ]
  have hl_eq : (l : ℝ) * rotTemp m (maxwellian d l n m u Λ Θ) = (l : ℝ) * Θ := by
    rcases eq_or_ne l 0 with rfl | hl
    · simp
    · rw [rotTemp_maxwellian (Nat.pos_of_ne_zero hl) hn hm u hΛ (hΘ.resolve_left hl)]
  rw [hd_eq, hl_eq]

private lemma convex_comb_pos_ht {w T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) : 0 < w * T₁ + (1 - w) * T₂ := by
  rcases eq_or_lt_of_le hw₀ with rfl | hw_pos
  · simpa using hT₂
  · exact add_pos_of_pos_of_nonneg (mul_pos hw_pos hT₁)
      (mul_nonneg (sub_nonneg.mpr hw₁) hT₂.le)

private lemma fisher_lb_of_cramerRao_ht {k n m T I : ℝ} (hk : 0 < k) (hn : 0 < n) (hm : 0 < m)
    (hT : 0 < T) (hcr : k ^ 2 * n ^ 2 ≤ (k * n * T / m) * I) : k * n * m / T ≤ I := by
  rw [div_le_iff₀ hT]
  have h1 : k ^ 2 * n ^ 2 * m ≤ k * n * (I * T) :=
    (mul_le_mul_of_nonneg_right hcr hm.le).trans_eq (by field_simp [hm.ne'])
  exact le_of_mul_le_mul_left (by linarith) (mul_pos hk hn)

private lemma harmonic_mean_temp_le {d l : ℕ} (hd : 0 < d) (hl : 0 < l) {T_t T_r T : ℝ}
    (hTt : 0 < T_t) (hTr : 0 < T_r) (hT : T = ((d : ℝ) * T_t + (l : ℝ) * T_r) / ((d : ℝ) + l)) :
    ((d : ℝ) + l) / T ≤ (d : ℝ) / T_t + (l : ℝ) / T_r ∧
      (((d : ℝ) + l) / T = (d : ℝ) / T_t + (l : ℝ) / T_r ↔ T_t = T_r) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hS : (0 : ℝ) < (d : ℝ) + l := add_pos hd_pos hl_pos
  have hid : (d : ℝ) / T_t + (l : ℝ) / T_r - ((d : ℝ) + l) / T =
      (d : ℝ) * l * (T_t - T_r) ^ 2 / (T_t * T_r * ((d : ℝ) * T_t + l * T_r)) := by
    rw [hT]; field_simp [hTt.ne', hTr.ne', hS.ne', (by positivity : (d : ℝ) * T_t + l * T_r ≠ 0)]
    ring
  have hnn : 0 ≤ (d : ℝ) * l * (T_t - T_r) ^ 2 / (T_t * T_r * ((d : ℝ) * T_t + l * T_r)) := by
    positivity
  refine ⟨sub_nonneg.mp (hid.symm ▸ hnn), ⟨fun heq ↦ ?_, fun htr ↦ ?_⟩⟩
  · have hnum : (d : ℝ) * l * (T_t - T_r) ^ 2 = 0 :=
      (div_eq_zero_iff.mp (hid.symm.trans (sub_eq_zero.mpr heq.symm))).resolve_right (by positivity)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hnum).resolve_left (by positivity)))
  · rw [hT, htr, ← add_mul, mul_div_cancel_left₀ _ hS.ne']; ring

private lemma species_shifted_thermal_aux {d l : ℕ} (hd : 0 < d) {n m T' : ℝ} (hm : 0 < m)
    (hT' : 0 < T') (u u_t : EuclideanSpace ℝ (Fin d)) {f : PhaseSpace d l → ℝ}
    (hfv : IsVelEntropyRegular f) (hfη : IsEtaEntropyRegular f)
    (hn : numberDensity f = n) (hu : meanVelocity f = u) (hη : meanInternal f = 0) :
    let T := totalTemp d l (transTemp m f) (rotTemp m f)
    let M_t := maxwellian d l n m u_t T' T'
    let D := (∫ w, fpVelDivOp (T' / m) M_t f w * Real.log (f w)) +
      (∫ w, fpEtaDivOp (T' / m) M_t f w * Real.log (f w))
    let B := n * ((d : ℝ) + (l : ℝ)) * (1 - T' / T)
    D ≤ B ∧ (D = B ↔ f = maxwellian d l n m u T T) := by
  intro T M_t D B
  have hn_pos : 0 < n := hn ▸ numberDensity_pos_of_vel_ht hfv
  have hfn : ∫ w, f w = n := by simpa [numberDensity_apply] using hn
  have hTt : 0 < transTemp m f := transTemp_pos hd hm hfv.pos hfv.fpRegular
  have hnv := integral_norm_sq_div_mass_ht hm (φ := fun w : PhaseSpace d l ↦ w.1 - u)
    (show ∫ w, m * ‖w.1 - u‖ ^ 2 * f w = (d : ℝ) * n * transTemp m f by
      rw [← hu, ← hn, transTemp_mul_eq (hn ▸ hn_pos.ne')])
  have hnη := integral_norm_sq_div_mass_ht hm (φ := fun w : PhaseSpace d l ↦ w.2)
    (show ∫ w, m * ‖w.2‖ ^ 2 * f w = (l : ℝ) * n * rotTemp m f by
      rw [← hn, rotTemp_mul_eq_of_meanInternal_eq_zero (hn ▸ hn_pos.ne') hη])
  have hD_fisher : D = ((d : ℝ) + l) * n - (T' / m) * (velFisherInfo f + etaFisherInfo f) := by
    dsimp only [D]
    rw [integral_fpVelDivOp_maxwellian_mul_log hn_pos.ne' hm u_t hT' (Or.inr hT') hfv,
      integral_fpEtaDivOp_maxwellian_mul_log hn_pos.ne' hm u_t hT' (Or.inr hT') hfη, hfn]; ring
  have hv_cr : (d : ℝ) * n * m / transTemp m f ≤ velFisherInfo f := by
    have hcr := cramerRao_vel u hfv; rw [hfn, hnv] at hcr
    exact fisher_lb_of_cramerRao_ht (Nat.cast_pos.mpr hd) hn_pos hm hTt hcr
  rcases eq_or_ne l 0 with rfl | hl
  · have hT_eq : T = transTemp m f := totalTemp_zero_internal hd _ _
    have hD_simp : D = (d : ℝ) * n - (T' / m) * velFisherInfo f := by
      rw [hD_fisher, etaFisherInfo_zero_dim]; ring
    have hB_simp : B = (d : ℝ) * n - (T' / m) * ((d : ℝ) * n * m / transTemp m f) := by
      dsimp only [B]; rw [hT_eq]; field_simp [hm.ne', hTt.ne']; ring
    have hmul_T' : (T' / m) * ((d : ℝ) * n * m / transTemp m f) ≤ (T' / m) * velFisherInfo f :=
      mul_le_mul_of_nonneg_left hv_cr (div_pos hT' hm).le
    refine ⟨by rw [hD_simp, hB_simp]; linarith, ⟨fun heq ↦ ?_, fun hfeq ↦ ?_⟩⟩
    · rw [hD_simp, hB_simp] at heq
      have hIv : velFisherInfo f = (d : ℝ) * n * m / transTemp m f :=
        mul_left_cancel₀ (div_pos hT' hm).ne' (by linarith)
      have hv_eq : ∫ w, fpVelOp u (T / m) f w * Real.log (f w) =
          (T / m)⁻¹ * (∫ w, ‖w.1 - u‖ ^ 2 * f w) - (d : ℝ) * (∫ w, f w) := by
        rw [integral_fpVelOp_mul_log u (T / m) hfv, hfn, hnv, hT_eq, hIv]
        field_simp [hm.ne', hTt.ne']
      have hη_eq : ∫ w, fpEtaOp (T / m) f w * Real.log (f w) =
          (T / m)⁻¹ * (∫ w, ‖w.2‖ ^ 2 * f w) - ((0 : ℕ) : ℝ) * (∫ w, f w) := by
        simp [fpEtaOp_zero_dim, hnη]
      rw [hT_eq]; exact eq_maxwellian_of_fpOp_mul_log_eq hm u u hTt (Or.inl rfl) hfv hfη hfn
        (by rwa [hT_eq] at hv_eq) (by rwa [hT_eq] at hη_eq)
    · rw [hD_simp, hB_simp, ← hT_eq, hfeq,
        velFisherInfo_maxwellian hn_pos hm u (hT_eq ▸ hTt) (Or.inl rfl)]
  · have hl_pos := Nat.pos_of_ne_zero hl
    have hTr : 0 < rotTemp m f := rotTemp_pos hl_pos hm hfη.pos hfη.fpRegular
    have hT_def : T = ((d : ℝ) * transTemp m f + (l : ℝ) * rotTemp m f) / ((d : ℝ) + l) :=
      totalTemp_apply d l _ _
    have hT_pos : 0 < T := by rw [hT_def]; positivity
    have hη_cr : (l : ℝ) * n * m / rotTemp m f ≤ etaFisherInfo f := by
      have hcr := cramerRao_eta hfη; rw [hfn, hnη] at hcr
      exact fisher_lb_of_cramerRao_ht (Nat.cast_pos.mpr hl_pos) hn_pos hm hTr hcr
    obtain ⟨hhm_le, hhm_iff⟩ := harmonic_mean_temp_le hd hl_pos hTt hTr hT_def
    have hsum_le : n * m * (((d : ℝ) + l) / T) ≤ velFisherInfo f + etaFisherInfo f :=
      (mul_le_mul_of_nonneg_left hhm_le (mul_nonneg hn_pos.le hm.le)).trans_eq (by ring) |>.trans
        (add_le_add hv_cr hη_cr)
    have hB_eq : B = ((d : ℝ) + l) * n - (T' / m) * (n * m * (((d : ℝ) + l) / T)) := by
      dsimp only [B]; field_simp [hm.ne', hT_pos.ne']
    have hT'_pos : 0 < T' / m := div_pos hT' hm
    refine ⟨by rw [hD_fisher, hB_eq]; nlinarith, ⟨fun heq ↦ ?_, fun hfeq ↦ ?_⟩⟩
    · rw [hD_fisher, hB_eq] at heq
      have hI_eq : velFisherInfo f + etaFisherInfo f = n * m * (((d : ℝ) + l) / T) := by nlinarith
      have h1 : n * m * (((d : ℝ) + l) / T) =
          n * m * ((d : ℝ) / transTemp m f + (l : ℝ) / rotTemp m f) := by
        refine le_antisymm (mul_le_mul_of_nonneg_left hhm_le (mul_nonneg hn_pos.le hm.le)) ?_
        have hsum_cr := add_le_add hv_cr hη_cr; rw [hI_eq] at hsum_cr
        have hcr_rw : (d : ℝ) * n * m / transTemp m f + (l : ℝ) * n * m / rotTemp m f =
            n * m * ((d : ℝ) / transTemp m f + (l : ℝ) / rotTemp m f) := by ring
        linarith
      have hTr_eq := hhm_iff.mp (mul_left_cancel₀ (mul_pos hn_pos hm).ne' h1)
      have hT_t_eq : transTemp m f = T := by
        rw [hT_def, ← hTr_eq, ← add_mul, mul_div_cancel_left₀ _ (by positivity)]
      have hT_r_eq : rotTemp m f = T := hTr_eq.symm.trans hT_t_eq
      have hv' : (d : ℝ) * n * m / T ≤ velFisherInfo f := hT_t_eq ▸ hv_cr
      have hη' : (l : ℝ) * n * m / T ≤ etaFisherInfo f := hT_r_eq ▸ hη_cr
      have hsum : (d : ℝ) * n * m / T + (l : ℝ) * n * m / T = n * m * (((d : ℝ) + l) / T) := by ring
      have hv_eq_I : velFisherInfo f = (d : ℝ) * n * m / T := by linarith
      have hη_eq_I : etaFisherInfo f = (l : ℝ) * n * m / T := by linarith
      have hv_eq : ∫ w, fpVelOp u (T / m) f w * Real.log (f w) =
          (T / m)⁻¹ * (∫ w, ‖w.1 - u‖ ^ 2 * f w) - (d : ℝ) * (∫ w, f w) := by
        rw [integral_fpVelOp_mul_log u (T / m) hfv, hfn, hnv, hT_t_eq, hv_eq_I]
        field_simp [hm.ne', hT_pos.ne']
      have hη_eq : ∫ w, fpEtaOp (T / m) f w * Real.log (f w) =
          (T / m)⁻¹ * (∫ w, ‖w.2‖ ^ 2 * f w) - (l : ℝ) * (∫ w, f w) := by
        rw [integral_fpEtaOp_mul_log (T / m) hfη, hfn, hnη, hT_r_eq, hη_eq_I]
        field_simp [hm.ne', hT_pos.ne']
      exact eq_maxwellian_of_fpOp_mul_log_eq hm u u hT_pos (Or.inr hT_pos) hfv hfη hfn hv_eq hη_eq
    · have hM_v := velFisherInfo_maxwellian hn_pos hm u hT_pos (Or.inr hT_pos) (l := l)
      have hM_η := etaFisherInfo_maxwellian hn_pos hm u hT_pos (Or.inr hT_pos) (l := l)
      rw [hD_fisher, hB_eq, hfeq, hM_v, hM_η]; field_simp [hm.ne', hT_pos.ne']

/-- Mean-velocity-centered Cramér–Rao + harmonic-mean thermal upper bound on `pairDissipation` for
equal target partial temperatures `(T₁₂, T₁₂)` and `(T₂₁, T₂₁)`. -/
theorem pairDissipation_le_thermal {d l₁ l₂ : ℕ} (hd : 0 < d) {c₁₂ c₂₁ n₁ n₂ m₁ m₂ T₁₂ T₂₁ : ℝ}
    (hc₁₂ : 0 ≤ c₁₂) (hc₂₁ : 0 ≤ c₂₁) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hT₁₂ : 0 < T₁₂) (hT₂₁ : 0 < T₂₁) (u₁ u₂ u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d))
    {f₁ : PhaseSpace d l₁ → ℝ} {f₂ : PhaseSpace d l₂ → ℝ}
    (hf₁v : IsVelEntropyRegular f₁) (hf₁η : IsEtaEntropyRegular f₁)
    (hf₂v : IsVelEntropyRegular f₂) (hf₂η : IsEtaEntropyRegular f₂)
    (hn₁ : numberDensity f₁ = n₁) (hn₂ : numberDensity f₂ = n₂)
    (hu₁ : meanVelocity f₁ = u₁) (hu₂ : meanVelocity f₂ = u₂)
    (hη₁ : meanInternal f₁ = 0) (hη₂ : meanInternal f₂ = 0) :
    pairDissipation c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁₂ u₂₁ T₁₂ T₁₂ T₂₁ T₂₁ f₁ f₂ ≤
      c₁₂ * n₂ * n₁ * ((d : ℝ) + (l₁ : ℝ)) *
          (1 - T₁₂ / totalTemp d l₁ (transTemp m₁ f₁) (rotTemp m₁ f₁)) +
        c₂₁ * n₁ * n₂ * ((d : ℝ) + (l₂ : ℝ)) *
          (1 - T₂₁ / totalTemp d l₂ (transTemp m₂ f₂) (rotTemp m₂ f₂)) := by
  have hn₁_pos : 0 < n₁ := hn₁ ▸ numberDensity_pos_of_vel_ht hf₁v
  have hn₂_pos : 0 < n₂ := hn₂ ▸ numberDensity_pos_of_vel_ht hf₂v
  have h1 := mul_le_mul_of_nonneg_left
    (species_shifted_thermal_aux hd hm₁ hT₁₂ u₁ u₁₂ hf₁v hf₁η hn₁ hu₁ hη₁).1
    (mul_nonneg hc₁₂ hn₂_pos.le)
  have h2 := mul_le_mul_of_nonneg_left
    (species_shifted_thermal_aux hd hm₂ hT₂₁ u₂ u₂₁ hf₂v hf₂η hn₂ hu₂ hη₂).1
    (mul_nonneg hc₂₁ hn₁_pos.le)
  rw [pairDissipation_apply]; linarith

/-- Equality characterization in `pairDissipation_le_thermal` when `0 < c₁₂` and `0 < c₂₁`. -/
theorem pairDissipation_eq_thermal_iff {d l₁ l₂ : ℕ} (hd : 0 < d)
    {c₁₂ c₂₁ n₁ n₂ m₁ m₂ T₁₂ T₂₁ : ℝ} (hc₁₂ : 0 < c₁₂) (hc₂₁ : 0 < c₂₁)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hT₁₂ : 0 < T₁₂) (hT₂₁ : 0 < T₂₁)
    (u₁ u₂ u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d)) {f₁ : PhaseSpace d l₁ → ℝ} {f₂ : PhaseSpace d l₂ → ℝ}
    (hf₁v : IsVelEntropyRegular f₁) (hf₁η : IsEtaEntropyRegular f₁)
    (hf₂v : IsVelEntropyRegular f₂) (hf₂η : IsEtaEntropyRegular f₂)
    (hn₁ : numberDensity f₁ = n₁) (hn₂ : numberDensity f₂ = n₂)
    (hu₁ : meanVelocity f₁ = u₁) (hu₂ : meanVelocity f₂ = u₂)
    (hη₁ : meanInternal f₁ = 0) (hη₂ : meanInternal f₂ = 0) :
    pairDissipation c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁₂ u₂₁ T₁₂ T₁₂ T₂₁ T₂₁ f₁ f₂ =
        c₁₂ * n₂ * n₁ * ((d : ℝ) + (l₁ : ℝ)) *
            (1 - T₁₂ / totalTemp d l₁ (transTemp m₁ f₁) (rotTemp m₁ f₁)) +
          c₂₁ * n₁ * n₂ * ((d : ℝ) + (l₂ : ℝ)) *
            (1 - T₂₁ / totalTemp d l₂ (transTemp m₂ f₂) (rotTemp m₂ f₂)) ↔
      f₁ = maxwellian d l₁ n₁ m₁ u₁ (totalTemp d l₁ (transTemp m₁ f₁) (rotTemp m₁ f₁))
          (totalTemp d l₁ (transTemp m₁ f₁) (rotTemp m₁ f₁)) ∧
        f₂ = maxwellian d l₂ n₂ m₂ u₂ (totalTemp d l₂ (transTemp m₂ f₂) (rotTemp m₂ f₂))
          (totalTemp d l₂ (transTemp m₂ f₂) (rotTemp m₂ f₂)) := by
  have hn₁_pos : 0 < n₁ := hn₁ ▸ numberDensity_pos_of_vel_ht hf₁v
  have hn₂_pos : 0 < n₂ := hn₂ ▸ numberDensity_pos_of_vel_ht hf₂v
  obtain ⟨h1_le, h1_iff⟩ := species_shifted_thermal_aux hd hm₁ hT₁₂ u₁ u₁₂ hf₁v hf₁η hn₁ hu₁ hη₁
  obtain ⟨h2_le, h2_iff⟩ := species_shifted_thermal_aux hd hm₂ hT₂₁ u₂ u₂₁ hf₂v hf₂η hn₂ hu₂ hη₂
  have hc1_pos : 0 < c₁₂ * n₂ := mul_pos hc₁₂ hn₂_pos
  have hc2_pos : 0 < c₂₁ * n₁ := mul_pos hc₂₁ hn₁_pos
  rw [pairDissipation_apply]
  refine ⟨fun heq ↦ ?_, fun ⟨hf₁_eq, hf₂_eq⟩ ↦ ?_⟩
  · have h1m := mul_le_mul_of_nonneg_left h1_le hc1_pos.le
    have h2m := mul_le_mul_of_nonneg_left h2_le hc2_pos.le
    have h1_0 : (∫ w, fpVelDivOp (T₁₂ / m₁) (maxwellian d l₁ n₁ m₁ u₁₂ T₁₂ T₁₂) f₁ w *
          Real.log (f₁ w)) +
        (∫ w, fpEtaDivOp (T₁₂ / m₁) (maxwellian d l₁ n₁ m₁ u₁₂ T₁₂ T₁₂) f₁ w * Real.log (f₁ w)) =
        n₁ * ((d : ℝ) + (l₁ : ℝ)) *
          (1 - T₁₂ / totalTemp d l₁ (transTemp m₁ f₁) (rotTemp m₁ f₁)) :=
      mul_left_cancel₀ hc1_pos.ne' (by linarith)
    have h2_0 : (∫ w, fpVelDivOp (T₂₁ / m₂) (maxwellian d l₂ n₂ m₂ u₂₁ T₂₁ T₂₁) f₂ w *
          Real.log (f₂ w)) +
        (∫ w, fpEtaDivOp (T₂₁ / m₂) (maxwellian d l₂ n₂ m₂ u₂₁ T₂₁ T₂₁) f₂ w * Real.log (f₂ w)) =
        n₂ * ((d : ℝ) + (l₂ : ℝ)) *
          (1 - T₂₁ / totalTemp d l₂ (transTemp m₂ f₂) (rotTemp m₂ f₂)) :=
      mul_left_cancel₀ hc2_pos.ne' (by linarith)
    exact ⟨h1_iff.mp h1_0, h2_iff.mp h2_0⟩
  · rw [h1_iff.mpr hf₁_eq, h2_iff.mpr hf₂_eq]; ring

end InterSpeciesFunctional

/-! ### 3. Mixture H-theorem for equal internal degrees of freedom (`l₁ = l₂ = l`) -/

section CoreMixtureHTheorem

private lemma maxwellian_eq_totalTemp_of_or {d l : ℕ} (hd : 0 < d) (n m : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ : ℝ} (h : l = 0 ∨ Θ = Λ) :
    totalTemp d l Λ Θ = Λ ∧
      maxwellian d l n m u Λ Θ =
        maxwellian d l n m u (totalTemp d l Λ Θ) (totalTemp d l Λ Θ) := by
  rcases h with rfl | hΘΛ
  · have hT := totalTemp_zero_internal hd Λ Θ
    exact ⟨hT, funext fun w ↦ by rw [hT, maxwellian_apply, maxwellian_apply]; simp⟩
  · have hT : totalTemp d l Λ Θ = Λ := by
      rw [hΘΛ]; exact totalTemp_interTemp12 (d := d) (l₁ := l) (by omega) Λ
    exact ⟨hT, by rw [hT, hΘΛ]⟩

private lemma interSpecies_core_aux {d l₁ l₂ : ℕ} (hd : 0 < d)
    {z c₁₂ c₂₁ ε n₁ n₂ m₁ m₂ Λ₁ Θ₁ Λ₂ Θ₂ δ α γ T₁₂ T₂₁ : ℝ}
    (hc : c₁₂ = ε * c₂₁) (hε₀ : 0 < ε) (hc₂₁ : 0 ≤ c₂₁) (hz : 0 ≤ z)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hΛ₁ : 0 < Λ₁) (hΘ₁ : l₁ = 0 ∨ 0 < Θ₁)
    (hΛ₂ : 0 < Λ₂) (hΘ₂ : l₂ = 0 ∨ 0 < Θ₂) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hw₁ : ε * (1 - α) * ((d : ℝ) + (l₁ : ℝ)) ≤ (d : ℝ) + (l₂ : ℝ))
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ m₁ * (1 - δ))
    (u₁ u₂ u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d))
    (hT₁₂ : T₁₂ = α * totalTemp d l₁ Λ₁ Θ₁ + (1 - α) * totalTemp d l₂ Λ₂ Θ₂ +
      (γ / ((d : ℝ) + (l₁ : ℝ))) * ‖u₁ - u₂‖ ^ 2)
    (hT₂₁ : T₂₁ = ε * (1 - α) * (((d : ℝ) + (l₁ : ℝ)) / ((d : ℝ) + (l₂ : ℝ))) *
        totalTemp d l₁ Λ₁ Θ₁ +
      (1 - ε * (1 - α) * (((d : ℝ) + (l₁ : ℝ)) / ((d : ℝ) + (l₂ : ℝ)))) *
        totalTemp d l₂ Λ₂ Θ₂ +
      (ε * (m₁ * (1 - δ) - γ) / ((d : ℝ) + (l₂ : ℝ))) * ‖u₁ - u₂‖ ^ 2)
    {f₁ : PhaseSpace d l₁ → ℝ} {f₂ : PhaseSpace d l₂ → ℝ}
    (hf₁v : IsVelEntropyRegular f₁) (hf₁η : IsEtaEntropyRegular f₁)
    (hf₂v : IsVelEntropyRegular f₂) (hf₂η : IsEtaEntropyRegular f₂)
    (hn₁ : numberDensity f₁ = n₁) (hn₂ : numberDensity f₂ = n₂)
    (hu₁ : meanVelocity f₁ = u₁) (hu₂ : meanVelocity f₂ = u₂)
    (hη₁ : meanInternal f₁ = 0) (hη₂ : meanInternal f₂ = 0)
    (hbal₁ : (d : ℝ) * Λ₁ + (l₁ : ℝ) * Θ₁ =
      (d : ℝ) * transTemp m₁ f₁ + (l₁ : ℝ) * rotTemp m₁ f₁)
    (hbal₂ : (d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂ =
      (d : ℝ) * transTemp m₂ f₂ + (l₂ : ℝ) * rotTemp m₂ f₂) :
    let I := interSpeciesDissipation z c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁ u₂ u₁₂ u₂₁
      Λ₁ Θ₁ Λ₂ Θ₂ T₁₂ T₁₂ T₂₁ T₂₁ f₁ f₂
    I ≤ 0 ∧
      (0 < c₂₁ → 0 < z → α < 1 → δ < 1 → (I = 0 ↔
        f₁ = maxwellian d l₁ n₁ m₁ u₁ Λ₁ Θ₁ ∧ f₂ = maxwellian d l₂ n₂ m₂ u₂ Λ₂ Θ₂ ∧
          u₁ = u₂ ∧ totalTemp d l₁ Λ₁ Θ₁ = totalTemp d l₂ Λ₂ Θ₂ ∧
          Λ₁ = totalTemp d l₁ Λ₁ Θ₁ ∧ Λ₂ = totalTemp d l₂ Λ₂ Θ₂ ∧
          transTemp m₁ f₁ = Λ₁ ∧ transTemp m₂ f₂ = Λ₂ ∧
          (l₁ = 0 ∨ Θ₁ = Λ₁ ∧ rotTemp m₁ f₁ = Θ₁) ∧
          (l₂ = 0 ∨ Θ₂ = Λ₂ ∧ rotTemp m₂ f₂ = Θ₂))) := by
  intro I
  let S₁ : ℝ := (d : ℝ) + (l₁ : ℝ); let S₂ : ℝ := (d : ℝ) + (l₂ : ℝ)
  let T₁ : ℝ := totalTemp d l₁ Λ₁ Θ₁; let T₂ : ℝ := totalTemp d l₂ Λ₂ Θ₂
  let M₁ := maxwellian d l₁ n₁ m₁ u₁ Λ₁ Θ₁; let M₂ := maxwellian d l₂ n₂ m₂ u₂ Λ₂ Θ₂
  let w : ℝ := ε * (1 - α) * (S₁ / S₂)
  have hS₁ : 0 < S₁ := by dsimp only [S₁]; exact_mod_cast (by omega : 0 < d + l₁)
  have hS₂ : 0 < S₂ := by dsimp only [S₂]; exact_mod_cast (by omega : 0 < d + l₂)
  have hT₁_pos : 0 < T₁ := totalTemp_pos_of_vel hd hΛ₁ hΘ₁
  have hT₂_pos : 0 < T₂ := totalTemp_pos_of_vel hd hΛ₂ hΘ₂
  have hn₁_pos : 0 < n₁ := hn₁ ▸ numberDensity_pos_of_vel_ht hf₁v
  have hn₂_pos : 0 < n₂ := hn₂ ▸ numberDensity_pos_of_vel_ht hf₂v
  have hw_nn : 0 ≤ w :=
    mul_nonneg (mul_nonneg hε₀.le (sub_nonneg.mpr hα₁)) (div_pos hS₁ hS₂).le
  have hw_le_one : w ≤ 1 := by dsimp only [w]; rw [← mul_div_assoc, div_le_one hS₂]; exact hw₁
  have hγ_rem : 0 ≤ m₁ * (1 - δ) - γ := sub_nonneg.mpr hγ₁
  have hT₁₂_pos : 0 < T₁₂ := by
    rw [hT₁₂]
    exact add_pos_of_pos_of_nonneg (convex_comb_pos_ht hT₁_pos hT₂_pos hα₀ hα₁) (by positivity)
  have hT₂₁_pos : 0 < T₂₁ := by
    rw [hT₂₁]
    exact add_pos_of_pos_of_nonneg (convex_comb_pos_ht hT₁_pos hT₂_pos hw_nn hw_le_one)
      (by positivity)
  have hc₁₂_nn : 0 ≤ c₁₂ := by rw [hc]; exact mul_nonneg hε₀.le hc₂₁
  have hTf₁_eq : totalTemp d l₁ (transTemp m₁ f₁) (rotTemp m₁ f₁) = T₁ := by
    rw [totalTemp_apply, ← hbal₁]; dsimp only [T₁]; rw [totalTemp_apply]
  have hTf₂_eq : totalTemp d l₂ (transTemp m₂ f₂) (rotTemp m₂ f₂) = T₂ := by
    rw [totalTemp_apply, ← hbal₂]; dsimp only [T₂]; rw [totalTemp_apply]
  have hTM₁_eq : totalTemp d l₁ (transTemp m₁ M₁) (rotTemp m₁ M₁) = T₁ := by
    rw [totalTemp_apply, d_trans_add_l_rot_maxwellian_ht hn₁_pos.ne' hm₁ u₁ hΛ₁ hΘ₁]
    dsimp only [T₁]; rw [totalTemp_apply]
  have hTM₂_eq : totalTemp d l₂ (transTemp m₂ M₂) (rotTemp m₂ M₂) = T₂ := by
    rw [totalTemp_apply, d_trans_add_l_rot_maxwellian_ht hn₂_pos.ne' hm₂ u₂ hΛ₂ hΘ₂]
    dsimp only [T₂]; rw [totalTemp_apply]
  let B : ℝ := c₁₂ * n₂ * n₁ * S₁ * (1 - T₁₂ / T₁) + c₂₁ * n₁ * n₂ * S₂ * (1 - T₂₁ / T₂)
  have hDf_le : pairDissipation c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁₂ u₂₁ T₁₂ T₁₂ T₂₁ T₂₁ f₁ f₂ ≤ B := by
    have h := pairDissipation_le_thermal hd hc₁₂_nn hc₂₁ hm₁ hm₂ hT₁₂_pos hT₂₁_pos u₁ u₂ u₁₂ u₂₁
      hf₁v hf₁η hf₂v hf₂η hn₁ hn₂ hu₁ hu₂ hη₁ hη₂
    rwa [hTf₁_eq, hTf₂_eq] at h
  have hDM_le : pairDissipation c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁₂ u₂₁ T₁₂ T₁₂ T₂₁ T₂₁ M₁ M₂ ≤ B := by
    have h := pairDissipation_le_thermal hd hc₁₂_nn hc₂₁ hm₁ hm₂ hT₁₂_pos hT₂₁_pos u₁ u₂ u₁₂ u₂₁
      (isVelEntropyRegular_maxwellian hn₁_pos hm₁ u₁ hΛ₁ hΘ₁)
      (isEtaEntropyRegular_maxwellian hn₁_pos hm₁ u₁ hΛ₁ hΘ₁)
      (isVelEntropyRegular_maxwellian hn₂_pos hm₂ u₂ hΛ₂ hΘ₂)
      (isEtaEntropyRegular_maxwellian hn₂_pos hm₂ u₂ hΛ₂ hΘ₂)
      (numberDensity_maxwellian n₁ hm₁ u₁ hΛ₁ hΘ₁) (numberDensity_maxwellian n₂ hm₂ u₂ hΛ₂ hΘ₂)
      (meanVelocity_maxwellian hn₁_pos.ne' hm₁ u₁ hΛ₁ hΘ₁)
      (meanVelocity_maxwellian hn₂_pos.ne' hm₂ u₂ hΛ₂ hΘ₂)
      (meanInternal_maxwellian n₁ hm₁ u₁ Λ₁ hΘ₁) (meanInternal_maxwellian n₂ hm₂ u₂ Λ₂ hΘ₂)
    change pairDissipation c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁₂ u₂₁ T₁₂ T₁₂ T₂₁ T₂₁ M₁ M₂ ≤ _ at h
    rwa [hTM₁_eq, hTM₂_eq] at h
  have hB_eq : B = -(ε * c₂₁ * n₁ * n₂) *
      (S₁ * (1 - α) * (T₁ - T₂) ^ 2 / (T₁ * T₂) +
        (γ / T₁ + (m₁ * (1 - δ) - γ) / T₂) * ‖u₁ - u₂‖ ^ 2) := by
    dsimp only [B]; rw [hc, hT₁₂, hT₂₁]; field_simp [hS₁.ne', hS₂.ne', hT₁_pos.ne', hT₂_pos.ne']
    ring
  have hB_le : B ≤ 0 := by rw [hB_eq, neg_mul]; exact neg_nonpos.mpr (by positivity)
  have hI_eq : I = pairDissipation c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁₂ u₂₁ T₁₂ T₁₂ T₂₁ T₂₁ f₁ f₂ +
      z * pairDissipation c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁₂ u₂₁ T₁₂ T₁₂ T₂₁ T₂₁ M₁ M₂ := by
    dsimp only [I]
    rw [interSpeciesDissipation_apply, totalTemp_interTemp12 (by omega) T₁₂,
      totalTemp_interTemp12 (by omega) T₂₁]
  refine ⟨by
      rw [hI_eq]
      exact add_nonpos (hDf_le.trans hB_le)
        (mul_nonpos_of_nonneg_of_nonpos hz (hDM_le.trans hB_le)),
    fun hc₂₁_pos hz_pos hα_lt hδ_lt ↦ ?_⟩
  have hc₁₂_pos : 0 < c₁₂ := by rw [hc]; positivity
  have h1mα : 0 < 1 - α := sub_pos.mpr hα_lt
  have hvel_pref_pos : 0 < γ / T₁ + (m₁ * (1 - δ) - γ) / T₂ := by
    have h1mδ : 0 < m₁ * (1 - δ) := mul_pos hm₁ (sub_pos.mpr hδ_lt)
    rcases eq_or_lt_of_le hγ₀ with rfl | hγ_pos
    · have : 0 < (m₁ * (1 - δ) - 0) / T₂ := div_pos (by linarith) hT₂_pos
      linarith [show (0 : ℝ) / T₁ = 0 by simp]
    · exact add_pos_of_pos_of_nonneg (div_pos hγ_pos hT₁_pos) (div_nonneg hγ_rem hT₂_pos.le)
  refine ⟨fun hI0 ↦ ?_, fun h_eq ↦ ?_⟩
  · rw [hI_eq] at hI0
    have hDf_np := hDf_le.trans hB_le
    have hzDM_np := mul_nonpos_of_nonneg_of_nonpos hz_pos.le (hDM_le.trans hB_le)
    have hDf0 : pairDissipation c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁₂ u₂₁ T₁₂ T₁₂ T₂₁ T₂₁ f₁ f₂ = 0 := by linarith
    have hDM0 : pairDissipation c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁₂ u₂₁ T₁₂ T₁₂ T₂₁ T₂₁ M₁ M₂ = 0 :=
      (mul_eq_zero.mp (by linarith : z * _ = 0)).resolve_left hz_pos.ne'
    have hB0 : B = 0 := by linarith
    have hsum0 : S₁ * (1 - α) * (T₁ - T₂) ^ 2 / (T₁ * T₂) +
        (γ / T₁ + (m₁ * (1 - δ) - γ) / T₂) * ‖u₁ - u₂‖ ^ 2 = 0 := by
      rw [hB_eq, neg_mul, neg_eq_zero, mul_eq_zero] at hB0
      exact hB0.resolve_left (by positivity : ε * c₂₁ * n₁ * n₂ ≠ 0)
    have ht0 : S₁ * (1 - α) * (T₁ - T₂) ^ 2 / (T₁ * T₂) = 0 :=
      le_antisymm (by have : 0 ≤ (γ / T₁ + (m₁ * (1 - δ) - γ) / T₂) * ‖u₁ - u₂‖ ^ 2 := by positivity
                      linarith) (by positivity)
    have hv0 : (γ / T₁ + (m₁ * (1 - δ) - γ) / T₂) * ‖u₁ - u₂‖ ^ 2 = 0 := by linarith
    have hT_eq : T₁ = T₂ := by
      rw [div_eq_zero_iff, mul_eq_zero, sq_eq_zero_iff] at ht0
      exact sub_eq_zero.mp ((ht0.resolve_right (mul_pos hT₁_pos hT₂_pos).ne').resolve_left
        (mul_pos hS₁ h1mα).ne')
    have hu_eq : u₁ = u₂ := sub_eq_zero.mp (norm_eq_zero.mp
      (sq_eq_zero_iff.mp ((mul_eq_zero.mp hv0).resolve_left hvel_pref_pos.ne')))
    obtain ⟨hf₁_eq, hf₂_eq⟩ := (pairDissipation_eq_thermal_iff hd hc₁₂_pos hc₂₁_pos hm₁ hm₂
      hT₁₂_pos hT₂₁_pos u₁ u₂ u₁₂ u₂₁ hf₁v hf₁η hf₂v hf₂η hn₁ hn₂ hu₁ hu₂ hη₁ hη₂).mp
      (by dsimp only [B] at hB0; rw [hTf₁_eq, hTf₂_eq, hDf0, hB0])
    obtain ⟨hM₁_eq, hM₂_eq⟩ := (pairDissipation_eq_thermal_iff hd hc₁₂_pos hc₂₁_pos hm₁ hm₂
      hT₁₂_pos hT₂₁_pos u₁ u₂ u₁₂ u₂₁
      (isVelEntropyRegular_maxwellian hn₁_pos hm₁ u₁ hΛ₁ hΘ₁)
      (isEtaEntropyRegular_maxwellian hn₁_pos hm₁ u₁ hΛ₁ hΘ₁)
      (isVelEntropyRegular_maxwellian hn₂_pos hm₂ u₂ hΛ₂ hΘ₂)
      (isEtaEntropyRegular_maxwellian hn₂_pos hm₂ u₂ hΛ₂ hΘ₂)
      (numberDensity_maxwellian n₁ hm₁ u₁ hΛ₁ hΘ₁) (numberDensity_maxwellian n₂ hm₂ u₂ hΛ₂ hΘ₂)
      (meanVelocity_maxwellian hn₁_pos.ne' hm₁ u₁ hΛ₁ hΘ₁)
      (meanVelocity_maxwellian hn₂_pos.ne' hm₂ u₂ hΛ₂ hΘ₂)
      (meanInternal_maxwellian n₁ hm₁ u₁ Λ₁ hΘ₁) (meanInternal_maxwellian n₂ hm₂ u₂ Λ₂ hΘ₂)).mp
      (by dsimp only [B] at hB0; rw [hTM₁_eq, hTM₂_eq, hDM0, hB0])
    have hM₁_eq' : M₁ = maxwellian d l₁ n₁ m₁ u₁ T₁ T₁ := by
      change M₁ = maxwellian d l₁ n₁ m₁ u₁ (totalTemp d l₁ (transTemp m₁ M₁) (rotTemp m₁ M₁))
        (totalTemp d l₁ (transTemp m₁ M₁) (rotTemp m₁ M₁)) at hM₁_eq
      rwa [hTM₁_eq] at hM₁_eq
    have hM₂_eq' : M₂ = maxwellian d l₂ n₂ m₂ u₂ T₂ T₂ := by
      change M₂ = maxwellian d l₂ n₂ m₂ u₂ (totalTemp d l₂ (transTemp m₂ M₂) (rotTemp m₂ M₂))
        (totalTemp d l₂ (transTemp m₂ M₂) (rotTemp m₂ M₂)) at hM₂_eq
      rwa [hTM₂_eq] at hM₂_eq
    have hf₁M₁ : f₁ = M₁ := by rwa [hTf₁_eq, ← hM₁_eq'] at hf₁_eq
    have hf₂M₂ : f₂ = M₂ := by rwa [hTf₂_eq, ← hM₂_eq'] at hf₂_eq
    have hΛ₁_eq : Λ₁ = T₁ := by
      have h := congrArg (transTemp m₁) hM₁_eq'; change transTemp m₁ M₁ = _ at h
      rwa [transTemp_maxwellian hd hn₁_pos.ne' hm₁ u₁ hΛ₁ hΘ₁,
        transTemp_maxwellian hd hn₁_pos.ne' hm₁ u₁ hT₁_pos (Or.inr hT₁_pos)] at h
    have hΛ₂_eq : Λ₂ = T₂ := by
      have h := congrArg (transTemp m₂) hM₂_eq'; change transTemp m₂ M₂ = _ at h
      rwa [transTemp_maxwellian hd hn₂_pos.ne' hm₂ u₂ hΛ₂ hΘ₂,
        transTemp_maxwellian hd hn₂_pos.ne' hm₂ u₂ hT₂_pos (Or.inr hT₂_pos)] at h
    have hrot₁ : l₁ = 0 ∨ Θ₁ = Λ₁ ∧ rotTemp m₁ f₁ = Θ₁ := by
      rcases eq_or_ne l₁ 0 with rfl | hl₁
      · exact Or.inl rfl
      · have hl₁p := Nat.pos_of_ne_zero hl₁; have hΘ₁p := hΘ₁.resolve_left hl₁
        have hm := congrArg (rotTemp m₁) hM₁_eq'; change rotTemp m₁ M₁ = _ at hm
        rw [rotTemp_maxwellian hl₁p hn₁_pos.ne' hm₁ u₁ hΛ₁ hΘ₁p,
          rotTemp_maxwellian hl₁p hn₁_pos.ne' hm₁ u₁ hT₁_pos hT₁_pos] at hm
        exact Or.inr ⟨hm.trans hΛ₁_eq.symm,
          by rw [hf₁M₁]; exact rotTemp_maxwellian hl₁p hn₁_pos.ne' hm₁ u₁ hΛ₁ hΘ₁p⟩
    have hrot₂ : l₂ = 0 ∨ Θ₂ = Λ₂ ∧ rotTemp m₂ f₂ = Θ₂ := by
      rcases eq_or_ne l₂ 0 with rfl | hl₂
      · exact Or.inl rfl
      · have hl₂p := Nat.pos_of_ne_zero hl₂; have hΘ₂p := hΘ₂.resolve_left hl₂
        have hm := congrArg (rotTemp m₂) hM₂_eq'; change rotTemp m₂ M₂ = _ at hm
        rw [rotTemp_maxwellian hl₂p hn₂_pos.ne' hm₂ u₂ hΛ₂ hΘ₂p,
          rotTemp_maxwellian hl₂p hn₂_pos.ne' hm₂ u₂ hT₂_pos hT₂_pos] at hm
        exact Or.inr ⟨hm.trans hΛ₂_eq.symm,
          by rw [hf₂M₂]; exact rotTemp_maxwellian hl₂p hn₂_pos.ne' hm₂ u₂ hΛ₂ hΘ₂p⟩
    exact ⟨hf₁M₁, hf₂M₂, hu_eq, hT_eq, hΛ₁_eq, hΛ₂_eq,
      by rw [hf₁M₁]; exact transTemp_maxwellian hd hn₁_pos.ne' hm₁ u₁ hΛ₁ hΘ₁,
      by rw [hf₂M₂]; exact transTemp_maxwellian hd hn₂_pos.ne' hm₂ u₂ hΛ₂ hΘ₂, hrot₁, hrot₂⟩
  · rcases h_eq with ⟨hf₁M₁, hf₂M₂, hu_eq, hT_eq, -, -, -, -, hrot₁, hrot₂⟩
    obtain ⟨_, hM₁_T⟩ := maxwellian_eq_totalTemp_of_or hd n₁ m₁ u₁ (hrot₁.imp_right And.left)
    obtain ⟨_, hM₂_T⟩ := maxwellian_eq_totalTemp_of_or hd n₂ m₂ u₂ (hrot₂.imp_right And.left)
    have hT₁₂_T₁ : T₁₂ = T₁ := by
      rw [hT₁₂, hu_eq, sub_self, norm_zero]; dsimp only [T₁, T₂]; rw [← hT_eq]; ring
    have hT₂₁_T₂ : T₂₁ = T₂ := by
      rw [hT₂₁, hu_eq, sub_self, norm_zero]; dsimp only [T₁, T₂]; rw [hT_eq]; ring
    have hB0 : B = 0 := by
      dsimp only [B]; rw [hT₁₂_T₁, hT₂₁_T₂]; field_simp [hT₁_pos.ne', hT₂_pos.ne']; ring
    have hM₁_T' : M₁ = maxwellian d l₁ n₁ m₁ u₁ (totalTemp d l₁ (transTemp m₁ M₁) (rotTemp m₁ M₁))
        (totalTemp d l₁ (transTemp m₁ M₁) (rotTemp m₁ M₁)) := by
      change M₁ = maxwellian d l₁ n₁ m₁ u₁ T₁ T₁ at hM₁_T; rwa [← hTM₁_eq] at hM₁_T
    have hM₂_T' : M₂ = maxwellian d l₂ n₂ m₂ u₂ (totalTemp d l₂ (transTemp m₂ M₂) (rotTemp m₂ M₂))
        (totalTemp d l₂ (transTemp m₂ M₂) (rotTemp m₂ M₂)) := by
      change M₂ = maxwellian d l₂ n₂ m₂ u₂ T₂ T₂ at hM₂_T; rwa [← hTM₂_eq] at hM₂_T
    have hDM_B : pairDissipation c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁₂ u₂₁ T₁₂ T₁₂ T₂₁ T₂₁ M₁ M₂ = B := by
      dsimp only [B]; rw [← hTM₁_eq, ← hTM₂_eq]
      exact (pairDissipation_eq_thermal_iff hd hc₁₂_pos hc₂₁_pos hm₁ hm₂ hT₁₂_pos hT₂₁_pos
        u₁ u₂ u₁₂ u₂₁
        (isVelEntropyRegular_maxwellian hn₁_pos hm₁ u₁ hΛ₁ hΘ₁)
        (isEtaEntropyRegular_maxwellian hn₁_pos hm₁ u₁ hΛ₁ hΘ₁)
        (isVelEntropyRegular_maxwellian hn₂_pos hm₂ u₂ hΛ₂ hΘ₂)
        (isEtaEntropyRegular_maxwellian hn₂_pos hm₂ u₂ hΛ₂ hΘ₂)
        (numberDensity_maxwellian n₁ hm₁ u₁ hΛ₁ hΘ₁) (numberDensity_maxwellian n₂ hm₂ u₂ hΛ₂ hΘ₂)
        (meanVelocity_maxwellian hn₁_pos.ne' hm₁ u₁ hΛ₁ hΘ₁)
        (meanVelocity_maxwellian hn₂_pos.ne' hm₂ u₂ hΛ₂ hΘ₂)
        (meanInternal_maxwellian n₁ hm₁ u₁ Λ₁ hΘ₁) (meanInternal_maxwellian n₂ hm₂ u₂ Λ₂ hΘ₂)).mpr
        ⟨hM₁_T', hM₂_T'⟩
    rw [hI_eq, hf₁M₁, hf₂M₂, hDM_B, hB0]; ring

private lemma equalDOF_temps_eq {d l : ℕ} (hd : 0 < d) (m₁ ε δ α γ Λ₁ Θ₁ Λ₂ Θ₂ : ℝ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    interTemp12 d l α γ ((d : ℝ) * Λ₁ + (l : ℝ) * Θ₁) ((d : ℝ) * Λ₂ + (l : ℝ) * Θ₂) u₁ u₂ =
        α * totalTemp d l Λ₁ Θ₁ + (1 - α) * totalTemp d l Λ₂ Θ₂ +
          (γ / ((d : ℝ) + (l : ℝ))) * ‖u₁ - u₂‖ ^ 2 ∧
      interTemp21 d l m₁ ε δ α γ ((d : ℝ) * Λ₁ + (l : ℝ) * Θ₁)
          ((d : ℝ) * Λ₂ + (l : ℝ) * Θ₂) u₁ u₂ =
        ε * (1 - α) * (((d : ℝ) + (l : ℝ)) / ((d : ℝ) + (l : ℝ))) * totalTemp d l Λ₁ Θ₁ +
          (1 - ε * (1 - α) * (((d : ℝ) + (l : ℝ)) / ((d : ℝ) + (l : ℝ)))) *
            totalTemp d l Λ₂ Θ₂ +
          (ε * (m₁ * (1 - δ) - γ) / ((d : ℝ) + (l : ℝ))) * ‖u₁ - u₂‖ ^ 2 := by
  have hdl : (d : ℝ) + (l : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < d + l).ne'
  constructor
  · rw [interTemp12_apply, interEnergy12_apply, totalTemp_apply, totalTemp_apply]
    field_simp [hdl]
  · rw [interTemp21_apply, interEnergy21_apply, totalTemp_apply, totalTemp_apply]
    field_simp [hdl]; ring

/-- Mixture H-theorem inequality (`I ≤ 0`) for species with equal internal degrees of freedom
`l₁ = l₂ = l` (including `l = 0`) under the equal-temperature closure `interTemp12` /
`interTemp21`. -/
theorem hTheorem_equalDOF_le_zero {d l : ℕ} (hd : 0 < d)
    {z c₁₂ c₂₁ ε n₁ n₂ m₁ m₂ Λ₁ Θ₁ Λ₂ Θ₂ δ α γ T₁₂ T₂₁ : ℝ}
    (hc : c₁₂ = ε * c₂₁) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hc₂₁ : 0 ≤ c₂₁) (hz : 0 ≤ z)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hΛ₁ : 0 < Λ₁) (hΘ₁ : l = 0 ∨ 0 < Θ₁)
    (hΛ₂ : 0 < Λ₂) (hΘ₂ : l = 0 ∨ 0 < Θ₂) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ m₁ * (1 - δ))
    (u₁ u₂ u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d))
    (hT₁₂ : T₁₂ = interTemp12 d l α γ ((d : ℝ) * Λ₁ + (l : ℝ) * Θ₁)
      ((d : ℝ) * Λ₂ + (l : ℝ) * Θ₂) u₁ u₂)
    (hT₂₁ : T₂₁ = interTemp21 d l m₁ ε δ α γ ((d : ℝ) * Λ₁ + (l : ℝ) * Θ₁)
      ((d : ℝ) * Λ₂ + (l : ℝ) * Θ₂) u₁ u₂)
    {f₁ f₂ : PhaseSpace d l → ℝ} (hf₁v : IsVelEntropyRegular f₁) (hf₁η : IsEtaEntropyRegular f₁)
    (hf₂v : IsVelEntropyRegular f₂) (hf₂η : IsEtaEntropyRegular f₂)
    (hn₁ : numberDensity f₁ = n₁) (hn₂ : numberDensity f₂ = n₂)
    (hu₁ : meanVelocity f₁ = u₁) (hu₂ : meanVelocity f₂ = u₂)
    (hη₁ : meanInternal f₁ = 0) (hη₂ : meanInternal f₂ = 0)
    (hbal₁ : (d : ℝ) * Λ₁ + (l : ℝ) * Θ₁ = (d : ℝ) * transTemp m₁ f₁ + (l : ℝ) * rotTemp m₁ f₁)
    (hbal₂ : (d : ℝ) * Λ₂ + (l : ℝ) * Θ₂ = (d : ℝ) * transTemp m₂ f₂ + (l : ℝ) * rotTemp m₂ f₂) :
    interSpeciesDissipation z c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁ u₂ u₁₂ u₂₁
      Λ₁ Θ₁ Λ₂ Θ₂ T₁₂ T₁₂ T₂₁ T₂₁ f₁ f₂ ≤ 0 := by
  obtain ⟨h12, h21⟩ := equalDOF_temps_eq (l := l) hd m₁ ε δ α γ Λ₁ Θ₁ Λ₂ Θ₂ u₁ u₂
  have hdl : (0 : ℝ) < (d : ℝ) + (l : ℝ) := by exact_mod_cast (by omega : 0 < d + l)
  have hw₁ : ε * (1 - α) * ((d : ℝ) + (l : ℝ)) ≤ (d : ℝ) + (l : ℝ) :=
    (mul_le_iff_le_one_left hdl).mpr (by nlinarith)
  exact (interSpecies_core_aux hd hc hε₀ hc₂₁ hz hm₁ hm₂ hΛ₁ hΘ₁ hΛ₂ hΘ₂ hα₀ hα₁ hw₁ hγ₀ hγ₁
    u₁ u₂ u₁₂ u₂₁ (hT₁₂.trans h12) (hT₂₁.trans h21)
    hf₁v hf₁η hf₂v hf₂η hn₁ hn₂ hu₁ hu₂ hη₁ hη₂ hbal₁ hbal₂).1

/-- Exact equilibrium characterization for `hTheorem_equalDOF_le_zero` when `0 < c₂₁`, `0 < z`,
`α < 1`, and `δ < 1`. -/
theorem hTheorem_equalDOF_eq_zero_iff {d l : ℕ} (hd : 0 < d)
    {z c₁₂ c₂₁ ε n₁ n₂ m₁ m₂ Λ₁ Θ₁ Λ₂ Θ₂ δ α γ T₁₂ T₂₁ : ℝ}
    (hc : c₁₂ = ε * c₂₁) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hc₂₁ : 0 < c₂₁) (hz : 0 < z)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hΛ₁ : 0 < Λ₁) (hΘ₁ : l = 0 ∨ 0 < Θ₁)
    (hΛ₂ : 0 < Λ₂) (hΘ₂ : l = 0 ∨ 0 < Θ₂) (hδ : δ < 1) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ m₁ * (1 - δ))
    (u₁ u₂ u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d))
    (hT₁₂ : T₁₂ = interTemp12 d l α γ ((d : ℝ) * Λ₁ + (l : ℝ) * Θ₁)
      ((d : ℝ) * Λ₂ + (l : ℝ) * Θ₂) u₁ u₂)
    (hT₂₁ : T₂₁ = interTemp21 d l m₁ ε δ α γ ((d : ℝ) * Λ₁ + (l : ℝ) * Θ₁)
      ((d : ℝ) * Λ₂ + (l : ℝ) * Θ₂) u₁ u₂)
    {f₁ f₂ : PhaseSpace d l → ℝ} (hf₁v : IsVelEntropyRegular f₁) (hf₁η : IsEtaEntropyRegular f₁)
    (hf₂v : IsVelEntropyRegular f₂) (hf₂η : IsEtaEntropyRegular f₂)
    (hn₁ : numberDensity f₁ = n₁) (hn₂ : numberDensity f₂ = n₂)
    (hu₁ : meanVelocity f₁ = u₁) (hu₂ : meanVelocity f₂ = u₂)
    (hη₁ : meanInternal f₁ = 0) (hη₂ : meanInternal f₂ = 0)
    (hbal₁ : (d : ℝ) * Λ₁ + (l : ℝ) * Θ₁ = (d : ℝ) * transTemp m₁ f₁ + (l : ℝ) * rotTemp m₁ f₁)
    (hbal₂ : (d : ℝ) * Λ₂ + (l : ℝ) * Θ₂ = (d : ℝ) * transTemp m₂ f₂ + (l : ℝ) * rotTemp m₂ f₂) :
    interSpeciesDissipation z c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁ u₂ u₁₂ u₂₁
        Λ₁ Θ₁ Λ₂ Θ₂ T₁₂ T₁₂ T₂₁ T₂₁ f₁ f₂ = 0 ↔
      f₁ = maxwellian d l n₁ m₁ u₁ Λ₁ Θ₁ ∧ f₂ = maxwellian d l n₂ m₂ u₂ Λ₂ Θ₂ ∧
        u₁ = u₂ ∧ Λ₁ = Λ₂ ∧ transTemp m₁ f₁ = Λ₁ ∧ transTemp m₂ f₂ = Λ₂ ∧
        (l = 0 ∨ Λ₁ = Θ₁ ∧ Λ₂ = Θ₂ ∧ rotTemp m₁ f₁ = Θ₁ ∧ rotTemp m₂ f₂ = Θ₂) := by
  obtain ⟨h12, h21⟩ := equalDOF_temps_eq (l := l) hd m₁ ε δ α γ Λ₁ Θ₁ Λ₂ Θ₂ u₁ u₂
  have hdl : (0 : ℝ) < (d : ℝ) + (l : ℝ) := by exact_mod_cast (by omega : 0 < d + l)
  have hw₁ : ε * (1 - α) * ((d : ℝ) + (l : ℝ)) ≤ (d : ℝ) + (l : ℝ) :=
    (mul_le_iff_le_one_left hdl).mpr (by nlinarith)
  rw [(interSpecies_core_aux hd hc hε₀ hc₂₁.le hz.le hm₁ hm₂ hΛ₁ hΘ₁ hΛ₂ hΘ₂ hα₀ hα₁.le hw₁
    hγ₀ hγ₁ u₁ u₂ u₁₂ u₂₁ (hT₁₂.trans h12) (hT₂₁.trans h21)
    hf₁v hf₁η hf₂v hf₂η hn₁ hn₂ hu₁ hu₂ hη₁ hη₂ hbal₁ hbal₂).2 hc₂₁ hz hα₁ hδ]
  constructor
  · rintro ⟨hf₁, hf₂, hu, hT, hΛ₁T, hΛ₂T, hTt₁, hTt₂, hrot₁, hrot₂⟩
    refine ⟨hf₁, hf₂, hu, by rw [hΛ₁T, hT, ← hΛ₂T], hTt₁, hTt₂, ?_⟩
    rcases eq_or_ne l 0 with rfl | hl
    · exact Or.inl rfl
    · obtain ⟨hΘ₁Λ, hTr₁⟩ := hrot₁.resolve_left hl
      obtain ⟨hΘ₂Λ, hTr₂⟩ := hrot₂.resolve_left hl
      exact Or.inr ⟨hΘ₁Λ.symm, hΘ₂Λ.symm, hTr₁, hTr₂⟩
  · rintro ⟨hf₁, hf₂, hu, hΛ, hTt₁, hTt₂, hrot⟩
    have hT₁ := (maxwellian_eq_totalTemp_of_or hd n₁ m₁ u₁ (hrot.imp_right fun h ↦ h.1.symm)).1
    have hT₂ := (maxwellian_eq_totalTemp_of_or hd n₂ m₂ u₂ (hrot.imp_right fun h ↦ h.2.1.symm)).1
    exact ⟨hf₁, hf₂, hu, by rw [hT₁, hT₂, hΛ], hT₁.symm, hT₂.symm, hTt₁, hTt₂,
      hrot.imp_right fun h ↦ ⟨h.1.symm, h.2.2.1⟩, hrot.imp_right fun h ↦ ⟨h.2.1.symm, h.2.2.2⟩⟩

end CoreMixtureHTheorem

/-! ### 4. Temperature-mixture closure and general-DOF H-theorem (all `l₁, l₂ : ℕ`) -/

section TempClosureHTheorem

/-- Energy-conserving temperature-mixture inter-species target temperature for species 1:
`α T₁ + (1 - α) T₂ + (γ / (d + l₁)) ‖u₁ - u₂‖²`. -/
def tempClosureT12 {d : ℕ} (l₁ : ℕ) (α γ T₁ T₂ : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  α * T₁ + (1 - α) * T₂ + (γ / ((d : ℝ) + (l₁ : ℝ))) * ‖u₁ - u₂‖ ^ 2

theorem tempClosureT12_def {d : ℕ} (l₁ : ℕ) (α γ T₁ T₂ : ℝ) :
    tempClosureT12 (d := d) l₁ α γ T₁ T₂ =
      fun u₁ u₂ ↦ α * T₁ + (1 - α) * T₂ + (γ / ((d : ℝ) + (l₁ : ℝ))) * ‖u₁ - u₂‖ ^ 2 := by rfl

@[simp]
theorem tempClosureT12_apply {d : ℕ} (l₁ : ℕ) (α γ T₁ T₂ : ℝ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    tempClosureT12 l₁ α γ T₁ T₂ u₁ u₂ =
      α * T₁ + (1 - α) * T₂ + (γ / ((d : ℝ) + (l₁ : ℝ))) * ‖u₁ - u₂‖ ^ 2 := by rfl

/-- Energy-conserving temperature-mixture inter-species target temperature for species 2. -/
def tempClosureT21 {d : ℕ} (l₁ l₂ : ℕ) (m₁ ε δ α γ T₁ T₂ : ℝ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ε * (1 - α) * (((d : ℝ) + (l₁ : ℝ)) / ((d : ℝ) + (l₂ : ℝ))) * T₁ +
    (1 - ε * (1 - α) * (((d : ℝ) + (l₁ : ℝ)) / ((d : ℝ) + (l₂ : ℝ)))) * T₂ +
    (ε * (m₁ * (1 - δ) - γ) / ((d : ℝ) + (l₂ : ℝ))) * ‖u₁ - u₂‖ ^ 2

theorem tempClosureT21_def {d : ℕ} (l₁ l₂ : ℕ) (m₁ ε δ α γ T₁ T₂ : ℝ) :
    tempClosureT21 (d := d) l₁ l₂ m₁ ε δ α γ T₁ T₂ = fun u₁ u₂ ↦
      ε * (1 - α) * (((d : ℝ) + (l₁ : ℝ)) / ((d : ℝ) + (l₂ : ℝ))) * T₁ +
        (1 - ε * (1 - α) * (((d : ℝ) + (l₁ : ℝ)) / ((d : ℝ) + (l₂ : ℝ)))) * T₂ +
        (ε * (m₁ * (1 - δ) - γ) / ((d : ℝ) + (l₂ : ℝ))) * ‖u₁ - u₂‖ ^ 2 := by rfl

@[simp]
theorem tempClosureT21_apply {d : ℕ} (l₁ l₂ : ℕ) (m₁ ε δ α γ T₁ T₂ : ℝ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    tempClosureT21 l₁ l₂ m₁ ε δ α γ T₁ T₂ u₁ u₂ =
      ε * (1 - α) * (((d : ℝ) + (l₁ : ℝ)) / ((d : ℝ) + (l₂ : ℝ))) * T₁ +
        (1 - ε * (1 - α) * (((d : ℝ) + (l₁ : ℝ)) / ((d : ℝ) + (l₂ : ℝ)))) * T₂ +
        (ε * (m₁ * (1 - δ) - γ) / ((d : ℝ) + (l₂ : ℝ))) * ‖u₁ - u₂‖ ^ 2 := by rfl

/-- Strict positivity of `tempClosureT12` when `0 < d`, `0 < T₁, T₂`, `0 ≤ α ≤ 1`, and `0 ≤ γ`. -/
theorem tempClosureT12_pos {d : ℕ} (hd : 0 < d) (l₁ : ℕ) {α γ T₁ T₂ : ℝ}
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin d)) : 0 < tempClosureT12 l₁ α γ T₁ T₂ u₁ u₂ := by
  have hS₁ : (0 : ℝ) < (d : ℝ) + (l₁ : ℝ) := by exact_mod_cast (by omega : 0 < d + l₁)
  rw [tempClosureT12_apply]
  exact add_pos_of_pos_of_nonneg (convex_comb_pos_ht hT₁ hT₂ hα₀ hα₁)
    (mul_nonneg (div_nonneg hγ₀ hS₁.le) (sq_nonneg _))

/-- Strict positivity of `tempClosureT21` when `0 < d`, `0 < T₁, T₂`, `0 < ε`, `α ≤ 1`,
`ε * (1 - α) * (d + l₁) ≤ d + l₂`, and `γ ≤ m₁ * (1 - δ)`. -/
theorem tempClosureT21_pos {d : ℕ} (hd : 0 < d) (l₁ l₂ : ℕ) {m₁ ε δ α γ T₁ T₂ : ℝ}
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hε₀ : 0 < ε) (hα₁ : α ≤ 1)
    (hw₁ : ε * (1 - α) * ((d : ℝ) + (l₁ : ℝ)) ≤ (d : ℝ) + (l₂ : ℝ))
    (hγ₁ : γ ≤ m₁ * (1 - δ)) (u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    0 < tempClosureT21 l₁ l₂ m₁ ε δ α γ T₁ T₂ u₁ u₂ := by
  have hS₁ : (0 : ℝ) < (d : ℝ) + (l₁ : ℝ) := by exact_mod_cast (by omega : 0 < d + l₁)
  have hS₂ : (0 : ℝ) < (d : ℝ) + (l₂ : ℝ) := by exact_mod_cast (by omega : 0 < d + l₂)
  have hw_nn : 0 ≤ ε * (1 - α) * (((d : ℝ) + (l₁ : ℝ)) / ((d : ℝ) + (l₂ : ℝ))) :=
    mul_nonneg (mul_nonneg hε₀.le (sub_nonneg.mpr hα₁)) (div_pos hS₁ hS₂).le
  have hw_le : ε * (1 - α) * (((d : ℝ) + (l₁ : ℝ)) / ((d : ℝ) + (l₂ : ℝ))) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hS₂]; exact hw₁
  have hvel : 0 ≤ (ε * (m₁ * (1 - δ) - γ) / ((d : ℝ) + (l₂ : ℝ))) * ‖u₁ - u₂‖ ^ 2 :=
    mul_nonneg (div_nonneg (mul_nonneg hε₀.le (sub_nonneg.mpr hγ₁)) hS₂.le) (sq_nonneg _)
  rw [tempClosureT21_apply]
  exact add_pos_of_pos_of_nonneg (convex_comb_pos_ht hT₁ hT₂ hw_nn hw_le) hvel

/-- Exact conservation of total energy (`energyFlux12 + energyFlux21 = 0`) for the
temperature-mixture closure `tempClosureT12` and `tempClosureT21` for arbitrary `l₁, l₂ : ℕ`. -/
theorem conservation_total_energy_tempClosure {d l₁ l₂ : ℕ} (hd : 0 < d)
    {c₁₂ c₂₁ ε δ α γ m₁ m₂ : ℝ} (hc : c₁₂ = ε * c₂₁) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    {u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d)} {Λ₁ Θ₁ Λ₂ Θ₂ T₁₂ T₂₁ n₁₂ n₂₁ : ℝ}
    (hT₁₂_pos : 0 < T₁₂) (hT₂₁_pos : 0 < T₂₁)
    {f₁ : PhaseSpace d l₁ → ℝ} {f₂ : PhaseSpace d l₂ → ℝ}
    (hf₁v : IsVelFPRegular f₁) (hf₁η : IsEtaFPRegular f₁)
    (hf₂v : IsVelFPRegular f₂) (hf₂η : IsEtaFPRegular f₂)
    (hn₁ : numberDensity f₁ ≠ 0) (hn₂ : numberDensity f₂ ≠ 0)
    (hη₁ : meanInternal f₁ = 0) (hη₂ : meanInternal f₂ = 0)
    (hn₁₂ : n₁₂ = numberDensity f₁) (hn₂₁ : n₂₁ = numberDensity f₂)
    (hu₁₂ : u₁₂ = interVel12 δ (meanVelocity f₁) (meanVelocity f₂))
    (hu₂₁ : u₂₁ = interVel21 m₁ m₂ ε δ (meanVelocity f₁) (meanVelocity f₂))
    (hbal₁ : ((d : ℝ) / 2) * numberDensity f₁ * Λ₁ =
      ((d : ℝ) / 2) * numberDensity f₁ * transTemp m₁ f₁ +
        ((l₁ : ℝ) / 2) * numberDensity f₁ * rotTemp m₁ f₁ -
        ((l₁ : ℝ) / 2) * numberDensity f₁ * Θ₁)
    (hbal₂ : ((d : ℝ) / 2) * numberDensity f₂ * Λ₂ =
      ((d : ℝ) / 2) * numberDensity f₂ * transTemp m₂ f₂ +
        ((l₂ : ℝ) / 2) * numberDensity f₂ * rotTemp m₂ f₂ -
        ((l₂ : ℝ) / 2) * numberDensity f₂ * Θ₂)
    (hT₁₂ : T₁₂ = tempClosureT12 l₁ α γ (totalTemp d l₁ Λ₁ Θ₁) (totalTemp d l₂ Λ₂ Θ₂)
      (meanVelocity f₁) (meanVelocity f₂))
    (hT₂₁ : T₂₁ = tempClosureT21 l₁ l₂ m₁ ε δ α γ (totalTemp d l₁ Λ₁ Θ₁) (totalTemp d l₂ Λ₂ Θ₂)
      (meanVelocity f₁) (meanVelocity f₂)) :
    energyFlux12 c₁₂ m₁ u₁₂ T₁₂ T₁₂ n₁₂ f₁ f₂ +
      energyFlux21 c₂₁ m₂ u₂₁ T₂₁ T₂₁ n₂₁ f₁ f₂ = 0 := by
  have hS₁ : (d : ℝ) + (l₁ : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < d + l₁).ne'
  have hS₂ : (d : ℝ) + (l₂ : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < d + l₂).ne'
  have hF₁ : energyFlux12 c₁₂ m₁ u₁₂ T₁₂ T₁₂ n₁₂ f₁ f₂ =
      c₁₂ * numberDensity f₂ * numberDensity f₁ * m₁ * (1 - δ) *
          ⟪meanVelocity f₁, meanVelocity f₂ - meanVelocity f₁⟫ +
        c₁₂ * numberDensity f₂ * numberDensity f₁ *
          (((d : ℝ) + (l₁ : ℝ)) * (1 - α) * (totalTemp d l₂ Λ₂ Θ₂ - totalTemp d l₁ Λ₁ Θ₁) +
            γ * ‖meanVelocity f₁ - meanVelocity f₂‖ ^ 2) := by
    rw [energyFlux12_apply,
      integral_fpCollisionTerm_energy_centered c₁₂ (numberDensity f₂) hm₁ u₁₂ (hn₁₂ ▸ hn₁)
        hT₁₂_pos (Or.inr hT₁₂_pos) hf₁v hf₁η hn₁ hη₁,
      ← (internalEnergyBalance_iff hn₁).mp hbal₁, hu₁₂, interVel12_sub_left, inner_smul_right,
      hT₁₂, tempClosureT12_apply, ← d_add_l_mul_totalTemp (by omega) Λ₁ Θ₁]
    field_simp [hS₁]; ring
  have hF₂ : energyFlux21 c₂₁ m₂ u₂₁ T₂₁ T₂₁ n₂₁ f₁ f₂ =
      c₂₁ * numberDensity f₁ * numberDensity f₂ * m₁ * ε * (1 - δ) *
          ⟪meanVelocity f₂, meanVelocity f₁ - meanVelocity f₂⟫ +
        c₂₁ * numberDensity f₁ * numberDensity f₂ *
          (ε * ((d : ℝ) + (l₁ : ℝ)) * (1 - α) * (totalTemp d l₁ Λ₁ Θ₁ - totalTemp d l₂ Λ₂ Θ₂) +
            ε * (m₁ * (1 - δ) - γ) * ‖meanVelocity f₁ - meanVelocity f₂‖ ^ 2) := by
    rw [energyFlux21_eq c₂₁ m₁ ε δ hm₂ hT₂₁_pos (Or.inr hT₂₁_pos) hf₂v hf₂η hn₂ hη₂ hn₂₁
        hu₂₁ hbal₂,
      hT₂₁, tempClosureT21_apply, ← d_add_l_mul_totalTemp (by omega) Λ₂ Θ₂]
    field_simp [hS₂]; ring
  have hinner : ⟪meanVelocity f₁, meanVelocity f₂ - meanVelocity f₁⟫ +
      ⟪meanVelocity f₂, meanVelocity f₁ - meanVelocity f₂⟫ =
      -‖meanVelocity f₁ - meanVelocity f₂‖ ^ 2 := by
    rw [show meanVelocity f₂ - meanVelocity f₁ = -(meanVelocity f₁ - meanVelocity f₂) by abel,
      inner_neg_right, neg_add_eq_sub, ← inner_sub_left,
      show meanVelocity f₂ - meanVelocity f₁ = -(meanVelocity f₁ - meanVelocity f₂) by abel,
      inner_neg_left, real_inner_self_eq_norm_sq]
  rw [hF₁, hF₂, hc]
  linear_combination c₂₁ * numberDensity f₁ * numberDensity f₂ * m₁ * ε * (1 - δ) * hinner

/-- Mixture H-theorem inequality (`I ≤ 0`) for arbitrary internal degrees of freedom `l₁, l₂ : ℕ`
under the temperature-mixture closure `tempClosureT12` / `tempClosureT21`. -/
theorem hTheorem_tempClosure_le_zero {d l₁ l₂ : ℕ} (hd : 0 < d)
    {z c₁₂ c₂₁ ε n₁ n₂ m₁ m₂ Λ₁ Θ₁ Λ₂ Θ₂ δ α γ T₁₂ T₂₁ : ℝ}
    (hc : c₁₂ = ε * c₂₁) (hε₀ : 0 < ε) (hc₂₁ : 0 ≤ c₂₁) (hz : 0 ≤ z)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hΛ₁ : 0 < Λ₁) (hΘ₁ : l₁ = 0 ∨ 0 < Θ₁)
    (hΛ₂ : 0 < Λ₂) (hΘ₂ : l₂ = 0 ∨ 0 < Θ₂) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hw₁ : ε * (1 - α) * ((d : ℝ) + (l₁ : ℝ)) ≤ (d : ℝ) + (l₂ : ℝ))
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ m₁ * (1 - δ))
    (u₁ u₂ u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d))
    (hT₁₂ : T₁₂ = tempClosureT12 l₁ α γ (totalTemp d l₁ Λ₁ Θ₁) (totalTemp d l₂ Λ₂ Θ₂) u₁ u₂)
    (hT₂₁ : T₂₁ = tempClosureT21 l₁ l₂ m₁ ε δ α γ (totalTemp d l₁ Λ₁ Θ₁)
      (totalTemp d l₂ Λ₂ Θ₂) u₁ u₂)
    {f₁ : PhaseSpace d l₁ → ℝ} {f₂ : PhaseSpace d l₂ → ℝ}
    (hf₁v : IsVelEntropyRegular f₁) (hf₁η : IsEtaEntropyRegular f₁)
    (hf₂v : IsVelEntropyRegular f₂) (hf₂η : IsEtaEntropyRegular f₂)
    (hn₁ : numberDensity f₁ = n₁) (hn₂ : numberDensity f₂ = n₂)
    (hu₁ : meanVelocity f₁ = u₁) (hu₂ : meanVelocity f₂ = u₂)
    (hη₁ : meanInternal f₁ = 0) (hη₂ : meanInternal f₂ = 0)
    (hbal₁ : (d : ℝ) * Λ₁ + (l₁ : ℝ) * Θ₁ =
      (d : ℝ) * transTemp m₁ f₁ + (l₁ : ℝ) * rotTemp m₁ f₁)
    (hbal₂ : (d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂ =
      (d : ℝ) * transTemp m₂ f₂ + (l₂ : ℝ) * rotTemp m₂ f₂) :
    interSpeciesDissipation z c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁ u₂ u₁₂ u₂₁
      Λ₁ Θ₁ Λ₂ Θ₂ T₁₂ T₁₂ T₂₁ T₂₁ f₁ f₂ ≤ 0 :=
  (interSpecies_core_aux hd hc hε₀ hc₂₁ hz hm₁ hm₂ hΛ₁ hΘ₁ hΛ₂ hΘ₂ hα₀ hα₁ hw₁ hγ₀ hγ₁
    u₁ u₂ u₁₂ u₂₁ (hT₁₂.trans (tempClosureT12_apply ..)) (hT₂₁.trans (tempClosureT21_apply ..))
    hf₁v hf₁η hf₂v hf₂η hn₁ hn₂ hu₁ hu₂ hη₁ hη₂ hbal₁ hbal₂).1

/-- Exact equilibrium characterization for `hTheorem_tempClosure_le_zero` for arbitrary
`l₁, l₂ : ℕ`, explicitly reflecting the monoatomic remark when `l₁ = 0` or `l₂ = 0`. -/
theorem hTheorem_tempClosure_eq_zero_iff {d l₁ l₂ : ℕ} (hd : 0 < d)
    {z c₁₂ c₂₁ ε n₁ n₂ m₁ m₂ Λ₁ Θ₁ Λ₂ Θ₂ δ α γ T₁₂ T₂₁ : ℝ}
    (hc : c₁₂ = ε * c₂₁) (hε₀ : 0 < ε) (hc₂₁ : 0 < c₂₁) (hz : 0 < z)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hΛ₁ : 0 < Λ₁) (hΘ₁ : l₁ = 0 ∨ 0 < Θ₁)
    (hΛ₂ : 0 < Λ₂) (hΘ₂ : l₂ = 0 ∨ 0 < Θ₂) (hδ : δ < 1) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hw₁ : ε * (1 - α) * ((d : ℝ) + (l₁ : ℝ)) ≤ (d : ℝ) + (l₂ : ℝ))
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ m₁ * (1 - δ))
    (u₁ u₂ u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d))
    (hT₁₂ : T₁₂ = tempClosureT12 l₁ α γ (totalTemp d l₁ Λ₁ Θ₁) (totalTemp d l₂ Λ₂ Θ₂) u₁ u₂)
    (hT₂₁ : T₂₁ = tempClosureT21 l₁ l₂ m₁ ε δ α γ (totalTemp d l₁ Λ₁ Θ₁)
      (totalTemp d l₂ Λ₂ Θ₂) u₁ u₂)
    {f₁ : PhaseSpace d l₁ → ℝ} {f₂ : PhaseSpace d l₂ → ℝ}
    (hf₁v : IsVelEntropyRegular f₁) (hf₁η : IsEtaEntropyRegular f₁)
    (hf₂v : IsVelEntropyRegular f₂) (hf₂η : IsEtaEntropyRegular f₂)
    (hn₁ : numberDensity f₁ = n₁) (hn₂ : numberDensity f₂ = n₂)
    (hu₁ : meanVelocity f₁ = u₁) (hu₂ : meanVelocity f₂ = u₂)
    (hη₁ : meanInternal f₁ = 0) (hη₂ : meanInternal f₂ = 0)
    (hbal₁ : (d : ℝ) * Λ₁ + (l₁ : ℝ) * Θ₁ =
      (d : ℝ) * transTemp m₁ f₁ + (l₁ : ℝ) * rotTemp m₁ f₁)
    (hbal₂ : (d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂ =
      (d : ℝ) * transTemp m₂ f₂ + (l₂ : ℝ) * rotTemp m₂ f₂) :
    interSpeciesDissipation z c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁ u₂ u₁₂ u₂₁
        Λ₁ Θ₁ Λ₂ Θ₂ T₁₂ T₁₂ T₂₁ T₂₁ f₁ f₂ = 0 ↔
      f₁ = maxwellian d l₁ n₁ m₁ u₁ Λ₁ Θ₁ ∧ f₂ = maxwellian d l₂ n₂ m₂ u₂ Λ₂ Θ₂ ∧
        u₁ = u₂ ∧ totalTemp d l₁ Λ₁ Θ₁ = totalTemp d l₂ Λ₂ Θ₂ ∧
        Λ₁ = totalTemp d l₁ Λ₁ Θ₁ ∧ Λ₂ = totalTemp d l₂ Λ₂ Θ₂ ∧
        transTemp m₁ f₁ = Λ₁ ∧ transTemp m₂ f₂ = Λ₂ ∧
        (l₁ = 0 ∨ Θ₁ = Λ₁ ∧ rotTemp m₁ f₁ = Θ₁) ∧ (l₂ = 0 ∨ Θ₂ = Λ₂ ∧ rotTemp m₂ f₂ = Θ₂) :=
  (interSpecies_core_aux hd hc hε₀ hc₂₁.le hz.le hm₁ hm₂ hΛ₁ hΘ₁ hΛ₂ hΘ₂ hα₀ hα₁.le hw₁
    hγ₀ hγ₁ u₁ u₂ u₁₂ u₂₁ (hT₁₂.trans (tempClosureT12_apply ..))
    (hT₂₁.trans (tempClosureT21_apply ..))
    hf₁v hf₁η hf₂v hf₂η hn₁ hn₂ hu₁ hu₂ hη₁ hη₂ hbal₁ hbal₂).2 hc₂₁ hz hα₁ hδ

end TempClosureHTheorem

/-! ### 5. Total mixture entropy production and kinetic RHS identity (Corollary) -/

section TotalEntropyCorollary

/-- Total mixture entropy production combining intra-species dissipation `c₁₁ n₁ I₁ + c₂₂ n₂ I₂`
with the inter-species dissipation `I`. -/
def totalEntropyProduction {d l₁ l₂ : ℕ} (z c₁₁ c₂₂ c₁₂ c₂₁ n₁ n₂ m₁ m₂ : ℝ)
    (u₁ u₂ u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d)) (Λ₁ Θ₁ Λ₂ Θ₂ Λ₁₂ Θ₁₂ Λ₂₁ Θ₂₁ : ℝ)
    (f₁ : PhaseSpace d l₁ → ℝ) (f₂ : PhaseSpace d l₂ → ℝ) : ℝ :=
  c₁₁ * n₁ * oneSpeciesDissipation m₁ n₁ Λ₁ Θ₁ u₁ f₁ +
    c₂₂ * n₂ * oneSpeciesDissipation m₂ n₂ Λ₂ Θ₂ u₂ f₂ +
    interSpeciesDissipation z c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁ u₂ u₁₂ u₂₁
      Λ₁ Θ₁ Λ₂ Θ₂ Λ₁₂ Θ₁₂ Λ₂₁ Θ₂₁ f₁ f₂

theorem totalEntropyProduction_def {d l₁ l₂ : ℕ} (z c₁₁ c₂₂ c₁₂ c₂₁ n₁ n₂ m₁ m₂ : ℝ)
    (u₁ u₂ u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d)) (Λ₁ Θ₁ Λ₂ Θ₂ Λ₁₂ Θ₁₂ Λ₂₁ Θ₂₁ : ℝ) :
    totalEntropyProduction (l₁ := l₁) (l₂ := l₂) z c₁₁ c₂₂ c₁₂ c₂₁ n₁ n₂ m₁ m₂
        u₁ u₂ u₁₂ u₂₁ Λ₁ Θ₁ Λ₂ Θ₂ Λ₁₂ Θ₁₂ Λ₂₁ Θ₂₁ = fun f₁ f₂ ↦
      c₁₁ * n₁ * oneSpeciesDissipation m₁ n₁ Λ₁ Θ₁ u₁ f₁ +
        c₂₂ * n₂ * oneSpeciesDissipation m₂ n₂ Λ₂ Θ₂ u₂ f₂ +
        interSpeciesDissipation z c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁ u₂ u₁₂ u₂₁
          Λ₁ Θ₁ Λ₂ Θ₂ Λ₁₂ Θ₁₂ Λ₂₁ Θ₂₁ f₁ f₂ := by rfl

@[simp]
theorem totalEntropyProduction_apply {d l₁ l₂ : ℕ} (z c₁₁ c₂₂ c₁₂ c₂₁ n₁ n₂ m₁ m₂ : ℝ)
    (u₁ u₂ u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d)) (Λ₁ Θ₁ Λ₂ Θ₂ Λ₁₂ Θ₁₂ Λ₂₁ Θ₂₁ : ℝ)
    (f₁ : PhaseSpace d l₁ → ℝ) (f₂ : PhaseSpace d l₂ → ℝ) :
    totalEntropyProduction z c₁₁ c₂₂ c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁ u₂ u₁₂ u₂₁
        Λ₁ Θ₁ Λ₂ Θ₂ Λ₁₂ Θ₁₂ Λ₂₁ Θ₂₁ f₁ f₂ =
      c₁₁ * n₁ * oneSpeciesDissipation m₁ n₁ Λ₁ Θ₁ u₁ f₁ +
        c₂₂ * n₂ * oneSpeciesDissipation m₂ n₂ Λ₂ Θ₂ u₂ f₂ +
        interSpeciesDissipation z c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁ u₂ u₁₂ u₂₁
          Λ₁ Θ₁ Λ₂ Θ₂ Λ₁₂ Θ₁₂ Λ₂₁ Θ₂₁ f₁ f₂ := by rfl

private lemma integrable_fpVelOp_mul_log_ht {d l : ℕ} (u : EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    {f : PhaseSpace d l → ℝ} (hf : IsVelEntropyRegular f) :
    Integrable (fun w ↦ fpVelOp u σ f w * Real.log (f w)) := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin d)), Integrable (fun w : PhaseSpace d l ↦
      coordDerivVel (fun y ↦ (y.1 i - u i) * f y + σ * coordDerivVel f i y) i w *
        Real.log (f w)) := fun i _ ↦ by
    refine ((hf.integrable_log_mul.add ((hf.integrable_log_mul_vel_coord_deriv i).sub
      ((hf.integrable_log_mul_deriv i).const_mul (u i)))).add
      ((hf.integrable_log_mul_deriv2 i).const_mul σ)).congr
      (Filter.Eventually.of_forall fun w ↦ ?_)
    have hlin := ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt (x := w.1)).sub_const (u i)
    have hdv := (hf.fpRegular.contDiffVel w).differentiableAt (by decide)
    have hd2v : DifferentiableAt ℝ (fun v ↦ coordDerivVel f i (v, w.2)) w.1 :=
      ((((hf.fpRegular.contDiffVel w).fderiv_right (m := 1) (by decide)).differentiableAt
        (by decide)).clm_apply (differentiableAt_const _)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun v ↦ (coordDerivVel_def f i (v, w.2)).symm)
    dsimp only [Pi.add_apply, Pi.sub_apply]
    rw [coordDerivVel_add i w (hlin.mul hdv) (hd2v.const_mul σ), coordDerivVel_mul i w hlin hdv,
      coordDerivVel_coord_sub u i i w, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul,
      coordDerivVel_const_mul σ (coordDerivVel f i) i w]; ring
  exact (integrable_finsetSum Finset.univ hterm).congr
    (Filter.Eventually.of_forall fun w ↦ by simp [fpVelOp_def, Finset.sum_mul])

private lemma integrable_fpEtaOp_mul_log_ht {d l : ℕ} (σ : ℝ) {f : PhaseSpace d l → ℝ}
    (hf : IsEtaEntropyRegular f) : Integrable (fun w ↦ fpEtaOp σ f w * Real.log (f w)) := by
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin l)), Integrable (fun w : PhaseSpace d l ↦
      coordDerivEta (fun y ↦ y.2 j * f y + σ * coordDerivEta f j y) j w *
        Real.log (f w)) := fun j _ ↦ by
    refine ((hf.integrable_log_mul.add (hf.integrable_log_mul_eta_coord_deriv j)).add
      ((hf.integrable_log_mul_deriv2 j).const_mul σ)).congr
      (Filter.Eventually.of_forall fun w ↦ ?_)
    have hlin := (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt (x := w.2)
    have hdη := (hf.fpRegular.contDiffEta w).differentiableAt (by decide)
    have hd2η : DifferentiableAt ℝ (fun η ↦ coordDerivEta f j (w.1, η)) w.2 :=
      ((((hf.fpRegular.contDiffEta w).fderiv_right (m := 1) (by decide)).differentiableAt
        (by decide)).clm_apply (differentiableAt_const _)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun η ↦ (coordDerivEta_def f j (w.1, η)).symm)
    dsimp only [Pi.add_apply]
    rw [coordDerivEta_add j w (hlin.mul hdη) (hd2η.const_mul σ), coordDerivEta_mul j w hlin hdη,
      coordDerivEta_coord j j w, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul,
      coordDerivEta_const_mul σ (coordDerivEta f j) j w]; ring
  exact (integrable_finsetSum Finset.univ hterm).congr
    (Filter.Eventually.of_forall fun w ↦ by simp [fpEtaOp_def, Finset.sum_mul])

private lemma integral_fpCollisionTerm_mul_log_ht {d l : ℕ} (c nOther : ℝ) {m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ nM : ℝ} (hnM : nM ≠ 0) (hΛ : 0 < Λ)
    (hΘ : l = 0 ∨ 0 < Θ) {f : PhaseSpace d l → ℝ}
    (hfv : IsVelEntropyRegular f) (hfη : IsEtaEntropyRegular f) :
    Integrable (fun w ↦ fpCollisionTerm c nOther m u Λ Θ nM f w * Real.log (f w)) ∧
      ∫ w, fpCollisionTerm c nOther m u Λ Θ nM f w * Real.log (f w) =
        c * nOther * ((∫ w, fpVelDivOp (Λ / m) (maxwellian d l nM m u Λ Θ) f w * Real.log (f w)) +
          (∫ w, fpEtaDivOp (Θ / m) (maxwellian d l nM m u Λ Θ) f w * Real.log (f w))) := by
  have hv : Integrable (fun w ↦
      fpVelDivOp (Λ / m) (maxwellian d l nM m u Λ Θ) f w * Real.log (f w)) :=
    (integrable_fpVelOp_mul_log_ht u (Λ / m) hfv).congr (Filter.Eventually.of_forall fun w ↦ by
      dsimp only; rw [fpVelDivOp_maxwellian hnM hm u hΛ hΘ (hfv.fpRegular.contDiffVel w)])
  have hη : Integrable (fun w ↦
      fpEtaDivOp (Θ / m) (maxwellian d l nM m u Λ Θ) f w * Real.log (f w)) :=
    (integrable_fpEtaOp_mul_log_ht (Θ / m) hfη).congr (Filter.Eventually.of_forall fun w ↦ by
      dsimp only; rw [fpEtaDivOp_maxwellian hnM hm u hΛ hΘ (hfη.fpRegular.contDiffEta w)])
  have hpt : (fun w ↦ fpCollisionTerm c nOther m u Λ Θ nM f w * Real.log (f w)) = fun w ↦
      (c * nOther) * (fpVelDivOp (Λ / m) (maxwellian d l nM m u Λ Θ) f w * Real.log (f w) +
        fpEtaDivOp (Θ / m) (maxwellian d l nM m u Λ Θ) f w * Real.log (f w)) :=
    funext fun _ ↦ by rw [fpCollisionTerm_apply]; ring
  refine ⟨hpt ▸ (hv.add hη).const_mul (c * nOther), ?_⟩
  rw [hpt, integral_const_mul, integral_add hv hη]

private lemma integral_fpCollisionRHS_mul_log_ht {d l : ℕ} (c_kk c_kj : ℝ) {n_k : ℝ}
    (hn_k : 0 < n_k) (n_j : ℝ) {m_k : ℝ} (hm_k : 0 < m_k) (u_k u_kj : EuclideanSpace ℝ (Fin d))
    {Λ_k Θ_k Λ_kj Θ_kj : ℝ} (hΛ_k : 0 < Λ_k) (hΘ_k : l = 0 ∨ 0 < Θ_k)
    (hΛ_kj : 0 < Λ_kj) (hΘ_kj : l = 0 ∨ 0 < Θ_kj) {f_k : PhaseSpace d l → ℝ}
    (hfv : IsVelEntropyRegular f_k) (hfη : IsEtaEntropyRegular f_k) :
    ∫ w, fpCollisionRHS c_kk c_kj n_k n_j m_k u_k u_kj Λ_k Θ_k Λ_kj Θ_kj n_k f_k w *
        Real.log (f_k w) =
      c_kk * n_k * ((∫ w, fpVelDivOp (Λ_k / m_k) (maxwellian d l n_k m_k u_k Λ_k Θ_k) f_k w *
            Real.log (f_k w)) +
          (∫ w, fpEtaDivOp (Θ_k / m_k) (maxwellian d l n_k m_k u_k Λ_k Θ_k) f_k w *
            Real.log (f_k w))) +
        c_kj * n_j *
          ((∫ w, fpVelDivOp (Λ_kj / m_k) (maxwellian d l n_k m_k u_kj Λ_kj Θ_kj) f_k w *
              Real.log (f_k w)) +
            (∫ w, fpEtaDivOp (Θ_kj / m_k) (maxwellian d l n_k m_k u_kj Λ_kj Θ_kj) f_k w *
              Real.log (f_k w))) := by
  obtain ⟨h1i, h1v⟩ :=
    integral_fpCollisionTerm_mul_log_ht c_kk n_k hm_k u_k hn_k.ne' hΛ_k hΘ_k hfv hfη
  obtain ⟨h2i, h2v⟩ :=
    integral_fpCollisionTerm_mul_log_ht c_kj n_j hm_k u_kj hn_k.ne' hΛ_kj hΘ_kj hfv hfη
  rw [show (fun w ↦ fpCollisionRHS c_kk c_kj n_k n_j m_k u_k u_kj Λ_k Θ_k Λ_kj Θ_kj n_k f_k w *
        Real.log (f_k w)) = fun w ↦ fpCollisionTerm c_kk n_k m_k u_k Λ_k Θ_k n_k f_k w *
          Real.log (f_k w) + fpCollisionTerm c_kj n_j m_k u_kj Λ_kj Θ_kj n_k f_k w *
          Real.log (f_k w) from funext fun _ ↦ by rw [fpCollisionRHS_apply, add_mul],
    integral_add h1i h2i, h1v, h2v]

private lemma integral_tempClosureRHS_mul_log_ht {d l : ℕ} (hd : 0 < d) (c_kk c_kj Z_k : ℝ)
    {n_k : ℝ} (hn_k : 0 < n_k) (n_j : ℝ) {m_k : ℝ} (hm_k : 0 < m_k)
    (u_k u_kj : EuclideanSpace ℝ (Fin d)) {Λ_k Θ_k Λ_kj Θ_kj : ℝ}
    (hΛ_k : 0 < Λ_k) (hΘ_k : l = 0 ∨ 0 < Θ_k) (hΛ_kj : 0 < Λ_kj) (hΘ_kj : l = 0 ∨ 0 < Θ_kj) :
    let M_k := maxwellian d l n_k m_k u_k Λ_k Θ_k
    let T_k := totalTemp d l Λ_k Θ_k; let T_kj := totalTemp d l Λ_kj Θ_kj
    ∫ w, tempClosureRHS c_kk c_kj Z_k n_k n_j m_k u_k u_kj Λ_k Θ_k Λ_kj Θ_kj w *
        Real.log (M_k w) =
      ((c_kk * n_k / Z_k) * (((d : ℝ) + (l : ℝ)) / (d : ℝ))) *
          ((∫ w, fpVelDivOp (T_k / m_k) (maxwellian d l n_k m_k u_k T_k T_k) M_k w *
              Real.log (M_k w)) +
            (∫ w, fpEtaDivOp (T_k / m_k) (maxwellian d l n_k m_k u_k T_k T_k) M_k w *
              Real.log (M_k w))) +
        c_kj * n_j *
          ((∫ w, fpVelDivOp (T_kj / m_k) (maxwellian d l n_k m_k u_kj T_kj T_kj) M_k w *
              Real.log (M_k w)) +
            (∫ w, fpEtaDivOp (T_kj / m_k) (maxwellian d l n_k m_k u_kj T_kj T_kj) M_k w *
              Real.log (M_k w))) := by
  intro M_k T_k T_kj
  have hT_k := totalTemp_pos_of_vel hd hΛ_k hΘ_k
  have hT_kj := totalTemp_pos_of_vel hd hΛ_kj hΘ_kj
  obtain ⟨h1i, h1v⟩ := integral_fpCollisionTerm_mul_log_ht (c_kk * n_k / Z_k)
    (((d : ℝ) + (l : ℝ)) / (d : ℝ)) hm_k u_k hn_k.ne' hT_k (Or.inr hT_k)
    (isVelEntropyRegular_maxwellian hn_k hm_k u_k hΛ_k hΘ_k)
    (isEtaEntropyRegular_maxwellian hn_k hm_k u_k hΛ_k hΘ_k)
  obtain ⟨h2i, h2v⟩ := integral_fpCollisionTerm_mul_log_ht c_kj n_j hm_k u_kj hn_k.ne'
    hT_kj (Or.inr hT_kj) (isVelEntropyRegular_maxwellian hn_k hm_k u_k hΛ_k hΘ_k)
    (isEtaEntropyRegular_maxwellian hn_k hm_k u_k hΛ_k hΘ_k)
  rw [show (fun w ↦ tempClosureRHS c_kk c_kj Z_k n_k n_j m_k u_k u_kj Λ_k Θ_k Λ_kj Θ_kj w *
        Real.log (M_k w)) = fun w ↦ fpCollisionTerm (c_kk * n_k / Z_k)
          (((d : ℝ) + (l : ℝ)) / (d : ℝ)) m_k u_k T_k T_k n_k M_k w * Real.log (M_k w) +
          fpCollisionTerm c_kj n_j m_k u_kj T_kj T_kj n_k M_k w * Real.log (M_k w) from
      funext fun w ↦ by rw [tempClosureRHS_apply, add_mul,
        tempClosureIntra_eq_fpCollisionTerm, tempClosureInter_eq_fpCollisionTerm],
    integral_add h1i h2i, h1v, h2v]

/-- Exact kinetic right-hand side entropy identity: integrating `fpCollisionRHS * log f_k` plus
`z * tempClosureRHS * log M_k` over both species `k = 1, 2` under the common relaxation weight
`1 / z = (1 / Z_k^r) ((d + l_k) / d)` yields `totalEntropyProduction`. -/
theorem totalEntropyProduction_eq_rhs_integral {d l₁ l₂ : ℕ} (hd : 0 < d)
    {z c₁₁ c₂₂ c₁₂ c₂₁ Z₁ Z₂ n₁ n₂ m₁ m₂ Λ₁ Θ₁ Λ₂ Θ₂ Λ₁₂ Θ₁₂ Λ₂₁ Θ₂₁ : ℝ}
    (hz : 0 < z) (hz₁ : 1 / z = (1 / Z₁) * (((d : ℝ) + (l₁ : ℝ)) / (d : ℝ)))
    (hz₂ : 1 / z = (1 / Z₂) * (((d : ℝ) + (l₂ : ℝ)) / (d : ℝ)))
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hΛ₁ : 0 < Λ₁) (hΘ₁ : l₁ = 0 ∨ 0 < Θ₁) (hΛ₂ : 0 < Λ₂) (hΘ₂ : l₂ = 0 ∨ 0 < Θ₂)
    (hΛ₁₂ : 0 < Λ₁₂) (hΘ₁₂ : l₁ = 0 ∨ 0 < Θ₁₂) (hΛ₂₁ : 0 < Λ₂₁) (hΘ₂₁ : l₂ = 0 ∨ 0 < Θ₂₁)
    (u₁ u₂ u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d))
    {f₁ : PhaseSpace d l₁ → ℝ} {f₂ : PhaseSpace d l₂ → ℝ}
    (hf₁v : IsVelEntropyRegular f₁) (hf₁η : IsEtaEntropyRegular f₁)
    (hf₂v : IsVelEntropyRegular f₂) (hf₂η : IsEtaEntropyRegular f₂) :
    ((∫ w, fpCollisionRHS c₁₁ c₁₂ n₁ n₂ m₁ u₁ u₁₂ Λ₁ Θ₁ Λ₁₂ Θ₁₂ n₁ f₁ w * Real.log (f₁ w)) +
        z * ∫ w, tempClosureRHS c₁₁ c₁₂ Z₁ n₁ n₂ m₁ u₁ u₁₂ Λ₁ Θ₁ Λ₁₂ Θ₁₂ w *
          Real.log (maxwellian d l₁ n₁ m₁ u₁ Λ₁ Θ₁ w)) +
      ((∫ w, fpCollisionRHS c₂₂ c₂₁ n₂ n₁ m₂ u₂ u₂₁ Λ₂ Θ₂ Λ₂₁ Θ₂₁ n₂ f₂ w * Real.log (f₂ w)) +
        z * ∫ w, tempClosureRHS c₂₂ c₂₁ Z₂ n₂ n₁ m₂ u₂ u₂₁ Λ₂ Θ₂ Λ₂₁ Θ₂₁ w *
          Real.log (maxwellian d l₂ n₂ m₂ u₂ Λ₂ Θ₂ w)) =
      totalEntropyProduction z c₁₁ c₂₂ c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁ u₂ u₁₂ u₂₁
        Λ₁ Θ₁ Λ₂ Θ₂ Λ₁₂ Θ₁₂ Λ₂₁ Θ₂₁ f₁ f₂ := by
  let T₁ := totalTemp d l₁ Λ₁ Θ₁; let T₂ := totalTemp d l₂ Λ₂ Θ₂
  let M₁ := maxwellian d l₁ n₁ m₁ u₁ Λ₁ Θ₁; let M₂ := maxwellian d l₂ n₂ m₂ u₂ Λ₂ Θ₂
  rw [integral_fpCollisionRHS_mul_log_ht c₁₁ c₁₂ hn₁ n₂ hm₁ u₁ u₁₂ hΛ₁ hΘ₁ hΛ₁₂ hΘ₁₂ hf₁v hf₁η,
    integral_fpCollisionRHS_mul_log_ht c₂₂ c₂₁ hn₂ n₁ hm₂ u₂ u₂₁ hΛ₂ hΘ₂ hΛ₂₁ hΘ₂₁ hf₂v hf₂η,
    integral_tempClosureRHS_mul_log_ht hd c₁₁ c₁₂ Z₁ hn₁ n₂ hm₁ u₁ u₁₂ hΛ₁ hΘ₁ hΛ₁₂ hΘ₁₂,
    integral_tempClosureRHS_mul_log_ht hd c₂₂ c₂₁ Z₂ hn₂ n₁ hm₂ u₂ u₂₁ hΛ₂ hΘ₂ hΛ₂₁ hΘ₂₁,
    totalEntropyProduction_apply, oneSpeciesDissipation_apply, oneSpeciesDissipation_apply,
    interSpeciesDissipation_apply, pairDissipation_apply, pairDissipation_apply]
  have hz1c := z_mul_intra_coeff (d := d) (l := l₁) c₁₁ n₁ Z₁ hz hz₁
  have hz2c := z_mul_intra_coeff (d := d) (l := l₂) c₂₂ n₂ Z₂ hz hz₂
  linear_combination
    hz1c * ((∫ w, fpVelDivOp (T₁ / m₁) (maxwellian d l₁ n₁ m₁ u₁ T₁ T₁) M₁ w * Real.log (M₁ w)) +
      (∫ w, fpEtaDivOp (T₁ / m₁) (maxwellian d l₁ n₁ m₁ u₁ T₁ T₁) M₁ w * Real.log (M₁ w))) +
    hz2c * ((∫ w, fpVelDivOp (T₂ / m₂) (maxwellian d l₂ n₂ m₂ u₂ T₂ T₂) M₂ w * Real.log (M₂ w)) +
      (∫ w, fpEtaDivOp (T₂ / m₂) (maxwellian d l₂ n₂ m₂ u₂ T₂ T₂) M₂ w * Real.log (M₂ w)))

/-- Total mixture entropy inequality (`totalEntropyProduction ≤ 0`) for equal internal degrees of
freedom `l₁ = l₂ = l`. -/
theorem totalEntropyProduction_equalDOF_le_zero {d l : ℕ} (hd : 0 < d)
    {z c₁₁ c₂₂ c₁₂ c₂₁ ε n₁ n₂ m₁ m₂ Λ₁ Θ₁ Λ₂ Θ₂ δ α γ T₁₂ T₂₁ : ℝ}
    (hc₁₁ : 0 ≤ c₁₁) (hc₂₂ : 0 ≤ c₂₂) (hc : c₁₂ = ε * c₂₁) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (hc₂₁ : 0 ≤ c₂₁) (hz : 0 ≤ z) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hΛ₁ : 0 < Λ₁)
    (hΘ₁ : l = 0 ∨ 0 < Θ₁) (hΛ₂ : 0 < Λ₂) (hΘ₂ : l = 0 ∨ 0 < Θ₂) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ m₁ * (1 - δ))
    (u₁ u₂ u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d))
    (hT₁₂ : T₁₂ = interTemp12 d l α γ ((d : ℝ) * Λ₁ + (l : ℝ) * Θ₁)
      ((d : ℝ) * Λ₂ + (l : ℝ) * Θ₂) u₁ u₂)
    (hT₂₁ : T₂₁ = interTemp21 d l m₁ ε δ α γ ((d : ℝ) * Λ₁ + (l : ℝ) * Θ₁)
      ((d : ℝ) * Λ₂ + (l : ℝ) * Θ₂) u₁ u₂)
    {f₁ f₂ : PhaseSpace d l → ℝ} (hf₁v : IsVelEntropyRegular f₁) (hf₁η : IsEtaEntropyRegular f₁)
    (hf₂v : IsVelEntropyRegular f₂) (hf₂η : IsEtaEntropyRegular f₂)
    (hn₁ : numberDensity f₁ = n₁) (hn₂ : numberDensity f₂ = n₂)
    (hu₁ : meanVelocity f₁ = u₁) (hu₂ : meanVelocity f₂ = u₂)
    (hη₁ : meanInternal f₁ = 0) (hη₂ : meanInternal f₂ = 0)
    (hbal₁ : (d : ℝ) * Λ₁ + (l : ℝ) * Θ₁ = (d : ℝ) * transTemp m₁ f₁ + (l : ℝ) * rotTemp m₁ f₁)
    (hbal₂ : (d : ℝ) * Λ₂ + (l : ℝ) * Θ₂ = (d : ℝ) * transTemp m₂ f₂ + (l : ℝ) * rotTemp m₂ f₂) :
    totalEntropyProduction z c₁₁ c₂₂ c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁ u₂ u₁₂ u₂₁
      Λ₁ Θ₁ Λ₂ Θ₂ T₁₂ T₁₂ T₂₁ T₂₁ f₁ f₂ ≤ 0 := by
  have hn₁_pos : 0 < n₁ := hn₁ ▸ numberDensity_pos_of_vel_ht hf₁v
  have hn₂_pos : 0 < n₂ := hn₂ ▸ numberDensity_pos_of_vel_ht hf₂v
  rw [totalEntropyProduction_apply]
  exact add_nonpos (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc₁₁ hn₁_pos.le)
        (oneSpeciesDissipation_le_zero hd hm₁ hΛ₁ hΘ₁ u₁ hf₁v hf₁η hn₁ hu₁ hη₁ hbal₁))
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc₂₂ hn₂_pos.le)
        (oneSpeciesDissipation_le_zero hd hm₂ hΛ₂ hΘ₂ u₂ hf₂v hf₂η hn₂ hu₂ hη₂ hbal₂)))
    (hTheorem_equalDOF_le_zero hd hc hε₀ hε₁ hc₂₁ hz hm₁ hm₂ hΛ₁ hΘ₁ hΛ₂ hΘ₂ hα₀ hα₁ hγ₀ hγ₁
      u₁ u₂ u₁₂ u₂₁ hT₁₂ hT₂₁ hf₁v hf₁η hf₂v hf₂η hn₁ hn₂ hu₁ hu₂ hη₁ hη₂ hbal₁ hbal₂)

/-- Exact equilibrium characterization for `totalEntropyProduction_equalDOF_le_zero` when
`0 ≤ c₁₁, c₂₂`, `0 < c₂₁, z`, `α < 1`, and `δ < 1`. -/
theorem totalEntropyProduction_equalDOF_eq_zero_iff {d l : ℕ} (hd : 0 < d)
    {z c₁₁ c₂₂ c₁₂ c₂₁ ε n₁ n₂ m₁ m₂ Λ₁ Θ₁ Λ₂ Θ₂ δ α γ T₁₂ T₂₁ : ℝ}
    (hc₁₁ : 0 ≤ c₁₁) (hc₂₂ : 0 ≤ c₂₂) (hc : c₁₂ = ε * c₂₁) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (hc₂₁ : 0 < c₂₁) (hz : 0 < z) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hΛ₁ : 0 < Λ₁)
    (hΘ₁ : l = 0 ∨ 0 < Θ₁) (hΛ₂ : 0 < Λ₂) (hΘ₂ : l = 0 ∨ 0 < Θ₂) (hδ : δ < 1) (hα₀ : 0 ≤ α)
    (hα₁ : α < 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ m₁ * (1 - δ))
    (u₁ u₂ u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d))
    (hT₁₂ : T₁₂ = interTemp12 d l α γ ((d : ℝ) * Λ₁ + (l : ℝ) * Θ₁)
      ((d : ℝ) * Λ₂ + (l : ℝ) * Θ₂) u₁ u₂)
    (hT₂₁ : T₂₁ = interTemp21 d l m₁ ε δ α γ ((d : ℝ) * Λ₁ + (l : ℝ) * Θ₁)
      ((d : ℝ) * Λ₂ + (l : ℝ) * Θ₂) u₁ u₂)
    {f₁ f₂ : PhaseSpace d l → ℝ} (hf₁v : IsVelEntropyRegular f₁) (hf₁η : IsEtaEntropyRegular f₁)
    (hf₂v : IsVelEntropyRegular f₂) (hf₂η : IsEtaEntropyRegular f₂)
    (hn₁ : numberDensity f₁ = n₁) (hn₂ : numberDensity f₂ = n₂)
    (hu₁ : meanVelocity f₁ = u₁) (hu₂ : meanVelocity f₂ = u₂)
    (hη₁ : meanInternal f₁ = 0) (hη₂ : meanInternal f₂ = 0)
    (hbal₁ : (d : ℝ) * Λ₁ + (l : ℝ) * Θ₁ = (d : ℝ) * transTemp m₁ f₁ + (l : ℝ) * rotTemp m₁ f₁)
    (hbal₂ : (d : ℝ) * Λ₂ + (l : ℝ) * Θ₂ = (d : ℝ) * transTemp m₂ f₂ + (l : ℝ) * rotTemp m₂ f₂) :
    totalEntropyProduction z c₁₁ c₂₂ c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁ u₂ u₁₂ u₂₁
        Λ₁ Θ₁ Λ₂ Θ₂ T₁₂ T₁₂ T₂₁ T₂₁ f₁ f₂ = 0 ↔
      f₁ = maxwellian d l n₁ m₁ u₁ Λ₁ Θ₁ ∧ f₂ = maxwellian d l n₂ m₂ u₂ Λ₂ Θ₂ ∧
        u₁ = u₂ ∧ Λ₁ = Λ₂ ∧ transTemp m₁ f₁ = Λ₁ ∧ transTemp m₂ f₂ = Λ₂ ∧
        (l = 0 ∨ Λ₁ = Θ₁ ∧ Λ₂ = Θ₂ ∧ rotTemp m₁ f₁ = Θ₁ ∧ rotTemp m₂ f₂ = Θ₂) := by
  have hn₁_pos : 0 < n₁ := hn₁ ▸ numberDensity_pos_of_vel_ht hf₁v
  have hn₂_pos : 0 < n₂ := hn₂ ▸ numberDensity_pos_of_vel_ht hf₂v
  have h1_le := oneSpeciesDissipation_le_zero hd hm₁ hΛ₁ hΘ₁ u₁ hf₁v hf₁η hn₁ hu₁ hη₁ hbal₁
  have h2_le := oneSpeciesDissipation_le_zero hd hm₂ hΛ₂ hΘ₂ u₂ hf₂v hf₂η hn₂ hu₂ hη₂ hbal₂
  have hI_le := hTheorem_equalDOF_le_zero hd hc hε₀ hε₁ hc₂₁.le hz.le hm₁ hm₂ hΛ₁ hΘ₁ hΛ₂ hΘ₂
    hα₀ hα₁.le hγ₀ hγ₁ u₁ u₂ u₁₂ u₂₁ hT₁₂ hT₂₁ hf₁v hf₁η hf₂v hf₂η hn₁ hn₂ hu₁ hu₂ hη₁ hη₂
    hbal₁ hbal₂
  have hI_iff := hTheorem_equalDOF_eq_zero_iff hd hc hε₀ hε₁ hc₂₁ hz hm₁ hm₂ hΛ₁ hΘ₁ hΛ₂ hΘ₂ hδ
    hα₀ hα₁ hγ₀ hγ₁ u₁ u₂ u₁₂ u₂₁ hT₁₂ hT₂₁ hf₁v hf₁η hf₂v hf₂η hn₁ hn₂ hu₁ hu₂ hη₁ hη₂
    hbal₁ hbal₂
  rw [totalEntropyProduction_apply]
  refine ⟨fun h0 ↦ hI_iff.mp (by
      have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc₁₁ hn₁_pos.le) h1_le
      have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc₂₂ hn₂_pos.le) h2_le
      linarith),
    fun ⟨hf₁, hf₂, hu, hΛ, hTt₁, hTt₂, hrot⟩ ↦ ?_⟩
  rw [(oneSpeciesDissipation_eq_zero_iff hd hm₁ hΛ₁ hΘ₁ u₁ hf₁v hf₁η hn₁ hu₁ hη₁ hbal₁).mpr
      ⟨hf₁, hrot.imp_right fun h ↦ ⟨h.1, hTt₁.symm, h.2.2.1.symm⟩⟩,
    (oneSpeciesDissipation_eq_zero_iff hd hm₂ hΛ₂ hΘ₂ u₂ hf₂v hf₂η hn₂ hu₂ hη₂ hbal₂).mpr
      ⟨hf₂, hrot.imp_right fun h ↦ ⟨h.2.1, hTt₂.symm, h.2.2.2.symm⟩⟩,
    hI_iff.mpr ⟨hf₁, hf₂, hu, hΛ, hTt₁, hTt₂, hrot⟩]; ring

/-- Total mixture entropy inequality (`totalEntropyProduction ≤ 0`) for arbitrary `l₁, l₂ : ℕ`
under the temperature-mixture closure `tempClosureT12` / `tempClosureT21`. -/
theorem totalEntropyProduction_tempClosure_le_zero {d l₁ l₂ : ℕ} (hd : 0 < d)
    {z c₁₁ c₂₂ c₁₂ c₂₁ ε n₁ n₂ m₁ m₂ Λ₁ Θ₁ Λ₂ Θ₂ δ α γ T₁₂ T₂₁ : ℝ}
    (hc₁₁ : 0 ≤ c₁₁) (hc₂₂ : 0 ≤ c₂₂) (hc : c₁₂ = ε * c₂₁) (hε₀ : 0 < ε) (hc₂₁ : 0 ≤ c₂₁)
    (hz : 0 ≤ z) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hΛ₁ : 0 < Λ₁) (hΘ₁ : l₁ = 0 ∨ 0 < Θ₁)
    (hΛ₂ : 0 < Λ₂) (hΘ₂ : l₂ = 0 ∨ 0 < Θ₂) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hw₁ : ε * (1 - α) * ((d : ℝ) + (l₁ : ℝ)) ≤ (d : ℝ) + (l₂ : ℝ))
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ m₁ * (1 - δ))
    (u₁ u₂ u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d))
    (hT₁₂ : T₁₂ = tempClosureT12 l₁ α γ (totalTemp d l₁ Λ₁ Θ₁) (totalTemp d l₂ Λ₂ Θ₂) u₁ u₂)
    (hT₂₁ : T₂₁ = tempClosureT21 l₁ l₂ m₁ ε δ α γ (totalTemp d l₁ Λ₁ Θ₁)
      (totalTemp d l₂ Λ₂ Θ₂) u₁ u₂)
    {f₁ : PhaseSpace d l₁ → ℝ} {f₂ : PhaseSpace d l₂ → ℝ}
    (hf₁v : IsVelEntropyRegular f₁) (hf₁η : IsEtaEntropyRegular f₁)
    (hf₂v : IsVelEntropyRegular f₂) (hf₂η : IsEtaEntropyRegular f₂)
    (hn₁ : numberDensity f₁ = n₁) (hn₂ : numberDensity f₂ = n₂)
    (hu₁ : meanVelocity f₁ = u₁) (hu₂ : meanVelocity f₂ = u₂)
    (hη₁ : meanInternal f₁ = 0) (hη₂ : meanInternal f₂ = 0)
    (hbal₁ : (d : ℝ) * Λ₁ + (l₁ : ℝ) * Θ₁ =
      (d : ℝ) * transTemp m₁ f₁ + (l₁ : ℝ) * rotTemp m₁ f₁)
    (hbal₂ : (d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂ =
      (d : ℝ) * transTemp m₂ f₂ + (l₂ : ℝ) * rotTemp m₂ f₂) :
    totalEntropyProduction z c₁₁ c₂₂ c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁ u₂ u₁₂ u₂₁
      Λ₁ Θ₁ Λ₂ Θ₂ T₁₂ T₁₂ T₂₁ T₂₁ f₁ f₂ ≤ 0 := by
  have hn₁_pos : 0 < n₁ := hn₁ ▸ numberDensity_pos_of_vel_ht hf₁v
  have hn₂_pos : 0 < n₂ := hn₂ ▸ numberDensity_pos_of_vel_ht hf₂v
  rw [totalEntropyProduction_apply]
  exact add_nonpos (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc₁₁ hn₁_pos.le)
        (oneSpeciesDissipation_le_zero hd hm₁ hΛ₁ hΘ₁ u₁ hf₁v hf₁η hn₁ hu₁ hη₁ hbal₁))
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc₂₂ hn₂_pos.le)
        (oneSpeciesDissipation_le_zero hd hm₂ hΛ₂ hΘ₂ u₂ hf₂v hf₂η hn₂ hu₂ hη₂ hbal₂)))
    (hTheorem_tempClosure_le_zero hd hc hε₀ hc₂₁ hz hm₁ hm₂ hΛ₁ hΘ₁ hΛ₂ hΘ₂ hα₀ hα₁ hw₁
      hγ₀ hγ₁ u₁ u₂ u₁₂ u₂₁ hT₁₂ hT₂₁ hf₁v hf₁η hf₂v hf₂η hn₁ hn₂ hu₁ hu₂ hη₁ hη₂ hbal₁ hbal₂)

/-- Exact equilibrium characterization for `totalEntropyProduction_tempClosure_le_zero` when
`0 ≤ c₁₁, c₂₂`, `0 < c₂₁, z`, `α < 1`, and `δ < 1` for arbitrary `l₁, l₂ : ℕ`. -/
theorem totalEntropyProduction_tempClosure_eq_zero_iff {d l₁ l₂ : ℕ} (hd : 0 < d)
    {z c₁₁ c₂₂ c₁₂ c₂₁ ε n₁ n₂ m₁ m₂ Λ₁ Θ₁ Λ₂ Θ₂ δ α γ T₁₂ T₂₁ : ℝ}
    (hc₁₁ : 0 ≤ c₁₁) (hc₂₂ : 0 ≤ c₂₂) (hc : c₁₂ = ε * c₂₁) (hε₀ : 0 < ε) (hc₂₁ : 0 < c₂₁)
    (hz : 0 < z) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hΛ₁ : 0 < Λ₁) (hΘ₁ : l₁ = 0 ∨ 0 < Θ₁)
    (hΛ₂ : 0 < Λ₂) (hΘ₂ : l₂ = 0 ∨ 0 < Θ₂) (hδ : δ < 1) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hw₁ : ε * (1 - α) * ((d : ℝ) + (l₁ : ℝ)) ≤ (d : ℝ) + (l₂ : ℝ))
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ m₁ * (1 - δ))
    (u₁ u₂ u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d))
    (hT₁₂ : T₁₂ = tempClosureT12 l₁ α γ (totalTemp d l₁ Λ₁ Θ₁) (totalTemp d l₂ Λ₂ Θ₂) u₁ u₂)
    (hT₂₁ : T₂₁ = tempClosureT21 l₁ l₂ m₁ ε δ α γ (totalTemp d l₁ Λ₁ Θ₁)
      (totalTemp d l₂ Λ₂ Θ₂) u₁ u₂)
    {f₁ : PhaseSpace d l₁ → ℝ} {f₂ : PhaseSpace d l₂ → ℝ}
    (hf₁v : IsVelEntropyRegular f₁) (hf₁η : IsEtaEntropyRegular f₁)
    (hf₂v : IsVelEntropyRegular f₂) (hf₂η : IsEtaEntropyRegular f₂)
    (hn₁ : numberDensity f₁ = n₁) (hn₂ : numberDensity f₂ = n₂)
    (hu₁ : meanVelocity f₁ = u₁) (hu₂ : meanVelocity f₂ = u₂)
    (hη₁ : meanInternal f₁ = 0) (hη₂ : meanInternal f₂ = 0)
    (hbal₁ : (d : ℝ) * Λ₁ + (l₁ : ℝ) * Θ₁ =
      (d : ℝ) * transTemp m₁ f₁ + (l₁ : ℝ) * rotTemp m₁ f₁)
    (hbal₂ : (d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂ =
      (d : ℝ) * transTemp m₂ f₂ + (l₂ : ℝ) * rotTemp m₂ f₂) :
    totalEntropyProduction z c₁₁ c₂₂ c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁ u₂ u₁₂ u₂₁
        Λ₁ Θ₁ Λ₂ Θ₂ T₁₂ T₁₂ T₂₁ T₂₁ f₁ f₂ = 0 ↔
      f₁ = maxwellian d l₁ n₁ m₁ u₁ Λ₁ Θ₁ ∧ f₂ = maxwellian d l₂ n₂ m₂ u₂ Λ₂ Θ₂ ∧
        u₁ = u₂ ∧ totalTemp d l₁ Λ₁ Θ₁ = totalTemp d l₂ Λ₂ Θ₂ ∧
        Λ₁ = totalTemp d l₁ Λ₁ Θ₁ ∧ Λ₂ = totalTemp d l₂ Λ₂ Θ₂ ∧
        transTemp m₁ f₁ = Λ₁ ∧ transTemp m₂ f₂ = Λ₂ ∧
        (l₁ = 0 ∨ Θ₁ = Λ₁ ∧ rotTemp m₁ f₁ = Θ₁) ∧ (l₂ = 0 ∨ Θ₂ = Λ₂ ∧ rotTemp m₂ f₂ = Θ₂) := by
  have hn₁_pos : 0 < n₁ := hn₁ ▸ numberDensity_pos_of_vel_ht hf₁v
  have hn₂_pos : 0 < n₂ := hn₂ ▸ numberDensity_pos_of_vel_ht hf₂v
  have h1_le := oneSpeciesDissipation_le_zero hd hm₁ hΛ₁ hΘ₁ u₁ hf₁v hf₁η hn₁ hu₁ hη₁ hbal₁
  have h2_le := oneSpeciesDissipation_le_zero hd hm₂ hΛ₂ hΘ₂ u₂ hf₂v hf₂η hn₂ hu₂ hη₂ hbal₂
  have hI_le := hTheorem_tempClosure_le_zero hd hc hε₀ hc₂₁.le hz.le hm₁ hm₂ hΛ₁ hΘ₁ hΛ₂ hΘ₂
    hα₀ hα₁.le hw₁ hγ₀ hγ₁ u₁ u₂ u₁₂ u₂₁ hT₁₂ hT₂₁ hf₁v hf₁η hf₂v hf₂η hn₁ hn₂ hu₁ hu₂ hη₁
    hη₂ hbal₁ hbal₂
  have hI_iff := hTheorem_tempClosure_eq_zero_iff hd hc hε₀ hc₂₁ hz hm₁ hm₂ hΛ₁ hΘ₁ hΛ₂ hΘ₂ hδ
    hα₀ hα₁ hw₁ hγ₀ hγ₁ u₁ u₂ u₁₂ u₂₁ hT₁₂ hT₂₁ hf₁v hf₁η hf₂v hf₂η hn₁ hn₂ hu₁ hu₂ hη₁ hη₂
    hbal₁ hbal₂
  rw [totalEntropyProduction_apply]
  refine ⟨fun h0 ↦ hI_iff.mp (by
      have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc₁₁ hn₁_pos.le) h1_le
      have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc₂₂ hn₂_pos.le) h2_le
      linarith),
    fun ⟨hf₁, hf₂, hu, hT, hΛ₁T, hΛ₂T, hTt₁, hTt₂, hrot₁, hrot₂⟩ ↦ ?_⟩
  rw [(oneSpeciesDissipation_eq_zero_iff hd hm₁ hΛ₁ hΘ₁ u₁ hf₁v hf₁η hn₁ hu₁ hη₁ hbal₁).mpr
      ⟨hf₁, hrot₁.imp_right fun h ↦ ⟨h.1.symm, hTt₁.symm, h.2.symm⟩⟩,
    (oneSpeciesDissipation_eq_zero_iff hd hm₂ hΛ₂ hΘ₂ u₂ hf₂v hf₂η hn₂ hu₂ hη₂ hbal₂).mpr
      ⟨hf₂, hrot₂.imp_right fun h ↦ ⟨h.1.symm, hTt₂.symm, h.2.symm⟩⟩,
    hI_iff.mpr ⟨hf₁, hf₂, hu, hT, hΛ₁T, hΛ₂T, hTt₁, hTt₂, hrot₁, hrot₂⟩]; ring

end TotalEntropyCorollary

end Papers.arxiv_2501_04029

end
