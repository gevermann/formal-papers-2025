module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Páez Chávez, Aytül Gökçe, Thomas
   Götz, Burcu Gürbüz, "An SIRS-model considering waning efficiency and periodic
   re-vaccination", arXiv:2501.17305 (v1), https://arxiv.org/abs/2501.17305. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17305.Defs
public import PaperLib.Analysis.ODE.Compartmental

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# NPI Lockdown Control, Nonautonomous Simplex ODE, and Cost Functionals

This module formalizes the non-pharmaceutical intervention (NPI) contact-restriction modulation,
the exponential relaxation dynamics of the lockdown feedback rule, global existence and uniqueness
on the mass simplex for the nonautonomous NPI-controlled discrete vaccination-age SIRSV ODE
system, the analytical bounds and monotonicity properties of the periodic monitor and cost
functionals, and joint validity of the Table 1 baseline parameter regime. All results are proved
under standard Lean axioms.

## Main declarations

* `npiTransmission_nonneg`, `npiTransmission_le`, `npiTransmission_antitone`: range and
  antitonicity of the NPI-modulated transmission rate `β₀ * (1 - ρ)`.
* `lockdownControl_exp_decay_of_no_trigger`, `lockdownControl_bounds_of_no_trigger`,
  `lockdownControl_post_trigger_exp_decay`, `lockdownControl_post_trigger_bounds`: closed-form
  exponential relaxation and `[0, 1]` invariance of the lockdown feedback control `ρ`.
* `existsUnique_sirsv_npi_simplex_sol`: global existence, uniqueness, and forward mass-simplex
  invariance of the nonautonomous NPI-controlled SIRSV ODE system on compact intervals `[a, b]`.
* `avgInfections_nonneg`, `avgInfections_le_of_le`, `avgInfections_le_total`,
  `vaccinationCost_nonneg`, `vaccinationCost_le`, `vaccinationCost_le_total`,
  `vaccinationCost_mono_S`, `vaccinationCost_mono_nu`, `politicalCost_nonneg`,
  `politicalCost_mono_rho`, `politicalCost_antitone_I`, `politicalCost_le_of_lower_bound`:
  nonnegativity, upper bounds, and monotonicity/antitonicity of `I_AVG`, `V_COST`, and `P_COST`.
* `tableOneOmega`, `tableOneInit`, `tableOne_regime_valid`,
  `tableOne_existsUnique_npi_simplex_sol`: intended-domain verification of the Table 1 parameter
  regime and joint non-vacuity of the nonautonomous simplex well-posedness theorem.

## Source correspondence

Formalizes Section 2 Eq. `\label{E:NPI}`, Table 1, and Sections 4.2–4.3
(Eqs. `\label{eq-rho}`) of
`sirbg.tex` (`arXiv:2501.17305v1`):
* Eq. `\label{E:NPI}`: `npiTransmission_nonneg`, `npiTransmission_le`, `npiTransmission_antitone`.
* Eq. `\label{eq-rho}`: `lockdownControl_exp_decay_of_no_trigger`,
  `lockdownControl_bounds_of_no_trigger`, `lockdownControl_post_trigger_exp_decay`,
  `lockdownControl_post_trigger_bounds`, `existsUnique_sirsv_npi_simplex_sol`.
* Eq. `\label{eq-mess}`: `avgInfections_nonneg`, `avgInfections_le_of_le`,
  `avgInfections_le_total`.
* Eq. `\label{eq-costfun}`: `vaccinationCost_nonneg`, `vaccinationCost_le`,
  `vaccinationCost_le_total`, `vaccinationCost_mono_S`, `vaccinationCost_mono_nu`,
  `politicalCost_nonneg`, `politicalCost_mono_rho`, `politicalCost_antitone_I`,
  `politicalCost_le_of_lower_bound`.
* Table 1 and Figure `\label{fig-sol-control}` parameters:
  `tableOneOmega`, `tableOneInit`, `tableOne_regime_valid`,
  `tableOne_existsUnique_npi_simplex_sol`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped NNReal

namespace Papers.arxiv_2501_17305

/-! ## 1. NPI Transmission Modulation -/

section NPITransmission

/-- For `0 ≤ β₀` and `ρ ≤ 1`, the NPI-modulated transmission rate is nonnegative. -/
theorem npiTransmission_nonneg {β₀ ρ : ℝ} (hβ₀ : 0 ≤ β₀) (hρ : ρ ≤ 1) :
    0 ≤ npiTransmission β₀ ρ := by
  rw [npiTransmission_def]
  exact mul_nonneg hβ₀ (sub_nonneg.mpr hρ)

/-- For `0 ≤ β₀` and `0 ≤ ρ`, the NPI-modulated transmission rate does not exceed `β₀`. -/
theorem npiTransmission_le {β₀ ρ : ℝ} (hβ₀ : 0 ≤ β₀) (hρ : 0 ≤ ρ) :
    npiTransmission β₀ ρ ≤ β₀ := by
  rw [npiTransmission_def]
  nlinarith

/-- For `0 ≤ β₀`, stricter contact restrictions (`ρ₁ ≤ ρ₂`) reduce the effective transmission
rate. -/
theorem npiTransmission_antitone {β₀ ρ₁ ρ₂ : ℝ} (hβ₀ : 0 ≤ β₀) (hρ : ρ₁ ≤ ρ₂) :
    npiTransmission β₀ ρ₂ ≤ npiTransmission β₀ ρ₁ := by
  rw [npiTransmission_def, npiTransmission_def]
  nlinarith

end NPITransmission

/-! ## 2. NPI Lockdown Feedback Rule -/

section LockdownFeedback

/-- If `ρ` is continuous on `[a, b]` and satisfies `ρ' = -η ρ` on `(a, b)`, then
`ρ t = ρ a * exp (-η * (t - a))` on `[a, b]`. -/
private theorem eq_mul_exp_of_hasDerivAt_neg_mul {η a b : ℝ} {ρ : ℝ → ℝ}
    (hcont : ContinuousOn ρ (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt ρ (-η * ρ t) t) :
    ∀ t ∈ Icc a b, ρ t = ρ a * Real.exp (-η * (t - a)) := by
  let g : ℝ → ℝ := fun t ↦ ρ t * Real.exp (η * (t - a))
  have hg_cont : ContinuousOn g (Icc a b) :=
    hcont.mul (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (η * (t - a))).continuousOn
  have hg_deriv : ∀ t ∈ interior (Icc a b), HasDerivWithinAt g 0 (interior (Icc a b)) t := by
    intro t ht
    rw [interior_Icc] at ht
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (η * (s - a)))
        (Real.exp (η * (t - a)) * η) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ η * (s - a)) η t := by
        simpa using ((hasDerivAt_id t).sub_const a).const_mul η
      exact hlin.exp
    have hmul := (hderiv t ht).mul hexp
    have hzero : (-η * ρ t) * Real.exp (η * (t - a)) +
        ρ t * (Real.exp (η * (t - a)) * η) = 0 := by ring
    exact (hzero ▸ hmul).hasDerivWithinAt
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hg_cont hg_deriv
    (fun _ _ ↦ le_rfl)
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hg_cont hg_deriv
    (fun _ _ ↦ le_rfl)
  intro t ht
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hgt : g t = g a := le_antisymm (hanti ha ht ht.1) (hmono ha ht ht.1)
  have hga : g a = ρ a := by simp [g]
  calc ρ t = g t * Real.exp (-η * (t - a)) := by
        dsimp only [g]
        rw [mul_assoc, ← Real.exp_add]
        have harg : η * (t - a) + -η * (t - a) = 0 := by ring
        rw [harg, Real.exp_zero, mul_one]
    _ = ρ a * Real.exp (-η * (t - a)) := by rw [hgt, hga]

/-- Under the lockdown control rule on `[0, ∞)`, if `ρ` is continuous on `[0, T]` and no lockdown
trigger occurs on `[0, T]`, then `ρ t = ρ 0 * exp (-η * t)` for all `t ∈ [0, T]`. -/
theorem lockdownControl_exp_decay_of_no_trigger {η Imax T : ℝ} {I ρ : ℝ → ℝ}
    (hctrl : IsLockdownControl η Imax I ρ (Ici 0))
    (hcont : ContinuousOn ρ (Icc 0 T))
    (hno : ∀ t ∈ Icc 0 T, ¬ (I t = Imax ∧ 0 < deriv I t)) :
    ∀ t ∈ Icc 0 T, ρ t = ρ 0 * Real.exp (-η * t) := by
  rw [isLockdownControl_def] at hctrl
  intro t ht
  have h := eq_mul_exp_of_hasDerivAt_neg_mul hcont (fun s hs ↦
    (hctrl.2.2 s hs.1.le).2 (hno s (Ioo_subset_Icc_self hs))) t ht
  simpa only [sub_zero] using h

/-- Under the hypotheses of `lockdownControl_exp_decay_of_no_trigger` with `0 ≤ η`, the contact
restriction severity remains in `[0, 1]` throughout `[0, T]`. -/
theorem lockdownControl_bounds_of_no_trigger {η Imax T : ℝ} {I ρ : ℝ → ℝ}
    (hη : 0 ≤ η) (hctrl : IsLockdownControl η Imax I ρ (Ici 0))
    (hcont : ContinuousOn ρ (Icc 0 T))
    (hno : ∀ t ∈ Icc 0 T, ¬ (I t = Imax ∧ 0 < deriv I t)) :
    ∀ t ∈ Icc 0 T, 0 ≤ ρ t ∧ ρ t ≤ 1 := by
  have hdec := lockdownControl_exp_decay_of_no_trigger hctrl hcont hno
  rw [isLockdownControl_def] at hctrl
  intro t ht
  rw [hdec t ht]
  refine ⟨mul_nonneg hctrl.1 (Real.exp_nonneg _), ?_⟩
  have hexp : Real.exp (-η * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
  nlinarith [hctrl.1, hctrl.2.1, Real.exp_nonneg (-η * t)]

/-- If the lockdown control triggers at `t₁ ≥ 0` (`I t₁ = Imax` and `0 < deriv I t₁`), `ρ` is
continuous on `[t₁, t₂]`, and no further trigger occurs on `(t₁, t₂)`, then `ρ` relaxes
exponentially from full lockdown: `ρ t = exp (-η * (t - t₁))` for all `t ∈ [t₁, t₂]`. -/
theorem lockdownControl_post_trigger_exp_decay {η Imax t₁ t₂ : ℝ} {I ρ : ℝ → ℝ}
    (ht₁ : 0 ≤ t₁) (hctrl : IsLockdownControl η Imax I ρ (Ici 0))
    (htrig : I t₁ = Imax ∧ 0 < deriv I t₁)
    (hcont : ContinuousOn ρ (Icc t₁ t₂))
    (hno : ∀ t ∈ Ioo t₁ t₂, ¬ (I t = Imax ∧ 0 < deriv I t)) :
    ∀ t ∈ Icc t₁ t₂, ρ t = Real.exp (-η * (t - t₁)) := by
  rw [isLockdownControl_def] at hctrl
  have hρ₁ : ρ t₁ = 1 := (hctrl.2.2 t₁ ht₁).1 htrig
  intro t ht
  have h := eq_mul_exp_of_hasDerivAt_neg_mul hcont (fun s hs ↦
    (hctrl.2.2 s (ht₁.trans hs.1.le)).2 (hno s hs)) t ht
  rw [hρ₁, one_mul] at h
  exact h

/-- Under the post-trigger hypotheses of `lockdownControl_post_trigger_exp_decay` with `0 ≤ η`,
the contact restriction severity stays in `[0, 1]` on `[t₁, t₂]`. -/
theorem lockdownControl_post_trigger_bounds {η Imax t₁ t₂ : ℝ} {I ρ : ℝ → ℝ}
    (hη : 0 ≤ η) (ht₁ : 0 ≤ t₁) (hctrl : IsLockdownControl η Imax I ρ (Ici 0))
    (htrig : I t₁ = Imax ∧ 0 < deriv I t₁)
    (hcont : ContinuousOn ρ (Icc t₁ t₂))
    (hno : ∀ t ∈ Ioo t₁ t₂, ¬ (I t = Imax ∧ 0 < deriv I t)) :
    ∀ t ∈ Icc t₁ t₂, 0 ≤ ρ t ∧ ρ t ≤ 1 := by
  have hdec := lockdownControl_post_trigger_exp_decay ht₁ hctrl htrig hcont hno
  intro t ht
  rw [hdec t ht]
  exact ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr (by nlinarith [ht.1])⟩

end LockdownFeedback

/-! ## 3. Global Simplex Well-Posedness of the Nonautonomous NPI-Controlled SIRSV ODE -/

section NonautonomousSimplexODE

/-- The coordinate sum of `sirsvVectorField` vanishes identically, reflecting conservation of
total population mass. -/
private theorem sum_sirsvVectorField_eq_zero (P : ℕ) [NeZero P] (α β γ ν N : ℝ) (ω : Fin P → ℝ)
    (Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)) :
    ∑ j : Fin 3 ⊕ Fin P, sirsvVectorField P α β γ ν N ω Z j = 0 := by
  rw [sum_univ_sirsv, ← compS_def, ← compI_def, ← compR_def]
  simp_rw [← compV_def, compS_sirsvVectorField, compI_sirsvVectorField, compR_sirsvVectorField,
    compV_sirsvVectorField]
  have hite : ∑ k : Fin P, (if k = 0 then ν * compS Z else 0) = ν * compS Z := by
    simp
  have hshift :
      ∑ k : Fin P, (1 - β * (1 - ω (k - 1)) * (compI Z / N)) * compV Z (k - 1) =
        ∑ k : Fin P, (1 - β * (1 - ω k) * (compI Z / N)) * compV Z k :=
    Fintype.sum_equiv (Equiv.subRight (1 : Fin P)) _ _ (fun _ ↦ rfl)
  have hexpand :
      ∑ k : Fin P, (1 - β * (1 - ω k) * (compI Z / N)) * compV Z k =
        (∑ k : Fin P, compV Z k) -
          β * (compI Z / N) * ∑ k : Fin P, (1 - ω k) * compV Z k := by
    have hterm : ∀ k : Fin P,
        (1 - β * (1 - ω k) * (compI Z / N)) * compV Z k =
          compV Z k - β * (compI Z / N) * ((1 - ω k) * compV Z k) := fun k ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hite, hshift, hexpand]
  ring

/-- On the hypercube `ODE.boxCube (Fin 3 ⊕ Fin P) 0 N`, `sirsvVectorField` points inward on every
zero coordinate face whenever the parameters are nonnegative and `β * (1 - ω k) ≤ 1`. -/
private theorem sirsvVectorField_inward {P : ℕ} [NeZero P] {α β γ ν N : ℝ} {ω : Fin P → ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hN : 0 < N)
    (hω : ∀ k, ω k ≤ 1) (hβω : ∀ k, β * (1 - ω k) ≤ 1)
    {Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)} (hZ : Z ∈ ODE.boxCube (Fin 3 ⊕ Fin P) 0 N)
    (j : Fin 3 ⊕ Fin P) (hj : Z j = 0) :
    0 ≤ sirsvVectorField P α β γ ν N ω Z j := by
  rw [ODE.mem_boxCube_iff] at hZ
  have hS0 : 0 ≤ compS Z := by rw [compS_def]; exact (hZ (Sum.inl 0)).1
  have hI0 : 0 ≤ compI Z := by rw [compI_def]; exact (hZ (Sum.inl 1)).1
  have hIN : compI Z / N ≤ 1 := (div_le_one hN).mpr (by rw [compI_def]; exact (hZ (Sum.inl 1)).2)
  have hR0 : 0 ≤ compR Z := by rw [compR_def]; exact (hZ (Sum.inl 2)).1
  have hV0 : ∀ k, 0 ≤ compV Z k := fun k ↦ by rw [compV_def]; exact (hZ (Sum.inr k)).1
  match j with
  | Sum.inl 0 =>
    rw [← compS_def, compS_sirsvVectorField, show compS Z = 0 by rw [compS_def]; exact hj]
    have : -β * 0 * (compI Z / N) - ν * 0 + α * compR Z = α * compR Z := by ring
    rw [this]
    exact mul_nonneg hα hR0
  | Sum.inl 1 =>
    rw [← compI_def, compI_sirsvVectorField, show compI Z = 0 by rw [compI_def]; exact hj]
    simp
  | Sum.inl 2 =>
    rw [← compR_def, compR_sirsvVectorField, show compR Z = 0 by rw [compR_def]; exact hj]
    have : γ * compI Z - α * 0 = γ * compI Z := by ring
    rw [this]
    exact mul_nonneg hγ hI0
  | Sum.inr k =>
    rw [← compV_def, compV_sirsvVectorField, show compV Z k = 0 by rw [compV_def]; exact hj,
      sub_zero]
    have hcoeff : 0 ≤ 1 - β * (1 - ω (k - 1)) * (compI Z / N) := by
      have h1 : β * (1 - ω (k - 1)) * (compI Z / N) ≤ β * (1 - ω (k - 1)) * 1 :=
        mul_le_mul_of_nonneg_left hIN (mul_nonneg hβ (sub_nonneg.mpr (hω (k - 1))))
      linarith [hβω (k - 1)]
    have hite : 0 ≤ if k = 0 then ν * compS Z else 0 := by
      split_ifs
      · exact mul_nonneg hν hS0
      · exact le_rfl
    exact add_nonneg (mul_nonneg hcoeff (hV0 (k - 1))) hite

/-- Bilinear Lipschitz estimate for products `a * (b / N)` on `[0, N]`. -/
private theorem abs_mul_div_sub_mul_div_le {a₁ a₂ b₁ b₂ N d : ℝ} (hN : 0 < N)
    (ha₂ : 0 ≤ a₂ ∧ a₂ ≤ N) (hb₁ : 0 ≤ b₁ ∧ b₁ ≤ N)
    (hda : |a₁ - a₂| ≤ d) (hdb : |b₁ - b₂| ≤ d) :
    |a₁ * (b₁ / N) - a₂ * (b₂ / N)| ≤ 2 * d := by
  have hrewrite : a₁ * (b₁ / N) - a₂ * (b₂ / N) =
      (a₁ - a₂) * (b₁ / N) + (a₂ / N) * (b₁ - b₂) := by ring
  rw [hrewrite]
  have hb₁N : |b₁ / N| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hb₁.1 hN.le)]
    exact (div_le_one hN).mpr hb₁.2
  have ha₂N : |a₂ / N| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg ha₂.1 hN.le)]
    exact (div_le_one hN).mpr ha₂.2
  have h1 : |(a₁ - a₂) * (b₁ / N)| ≤ d := by
    rw [abs_mul]
    calc |a₁ - a₂| * |b₁ / N| ≤ d * 1 :=
          mul_le_mul hda hb₁N (abs_nonneg _) ((abs_nonneg _).trans hda)
      _ = d := mul_one d
  have h2 : |(a₂ / N) * (b₁ - b₂)| ≤ d := by
    rw [abs_mul]
    calc |a₂ / N| * |b₁ - b₂| ≤ 1 * d :=
          mul_le_mul ha₂N hdb (abs_nonneg _) zero_le_one
      _ = d := one_mul d
  exact (abs_add_le _ _).trans (by linarith)

/-- Uniform Lipschitz bound for `sirsvVectorField` on `ODE.boxCube (Fin 3 ⊕ Fin P) 0 N` across all
transmission rates `0 ≤ β ≤ β₀`. -/
private theorem lipschitzOnWith_sirsvVectorField {P : ℕ} [NeZero P]
    {α β β₀ γ ν N : ℝ} {ω : Fin P → ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hβle : β ≤ β₀) (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hN : 0 < N)
    (hω : ∀ k, 0 ≤ ω k ∧ ω k ≤ 1) :
    LipschitzOnWith
      (((Fintype.card (Fin 3 ⊕ Fin P) : ℝ) *
        (2 + 2 * ((P : ℝ) + 1) * β₀ + α + γ + ν)).toNNReal)
      (sirsvVectorField P α β γ ν N ω) (ODE.boxCube (Fin 3 ⊕ Fin P) 0 N) := by
  set C : ℝ := 2 + 2 * ((P : ℝ) + 1) * β₀ + α + γ + ν
  set M : ℝ := (Fintype.card (Fin 3 ⊕ Fin P) : ℝ) * C
  have hβ₀ : 0 ≤ β₀ := hβ.trans hβle
  have hC : 0 ≤ C := by positivity
  have hM : 0 ≤ M := by positivity
  have hP : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
  have hPβ₀ : 0 ≤ (P : ℝ) * β₀ := mul_nonneg hP hβ₀
  refine LipschitzOnWith.of_dist_le_mul fun X hX Y hY ↦ ?_
  rw [Real.coe_toNNReal M hM, dist_eq_norm, dist_eq_norm]
  rw [ODE.mem_boxCube_iff] at hX hY
  set d : ℝ := ‖X - Y‖
  have hd : 0 ≤ d := norm_nonneg _
  have hcoord : ∀ j : Fin 3 ⊕ Fin P, |X j - Y j| ≤ d := fun j ↦ by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (X - Y) j
  have hbil : ∀ j₁ j₂ : Fin 3 ⊕ Fin P,
      |X j₁ * (X j₂ / N) - Y j₁ * (Y j₂ / N)| ≤ 2 * d := fun j₁ j₂ ↦
    abs_mul_div_sub_mul_div_le hN (hY j₁) (hX j₂) (hcoord j₁) (hcoord j₂)
  have hcomp : ∀ j : Fin 3 ⊕ Fin P,
      |sirsvVectorField P α β γ ν N ω X j - sirsvVectorField P α β γ ν N ω Y j| ≤ C * d := by
    intro j
    match j with
    | Sum.inl 0 =>
      rw [← compS_def, ← compS_def, compS_sirsvVectorField, compS_sirsvVectorField,
        compS_def, compS_def, compI_def, compI_def, compR_def, compR_def]
      have hrew : (-β * X (Sum.inl 0) * (X (Sum.inl 1) / N) - ν * X (Sum.inl 0) +
            α * X (Sum.inl 2)) -
          (-β * Y (Sum.inl 0) * (Y (Sum.inl 1) / N) - ν * Y (Sum.inl 0) +
            α * Y (Sum.inl 2)) =
          (-β * (X (Sum.inl 0) * (X (Sum.inl 1) / N) - Y (Sum.inl 0) * (Y (Sum.inl 1) / N)) +
            (-ν) * (X (Sum.inl 0) - Y (Sum.inl 0))) +
            α * (X (Sum.inl 2) - Y (Sum.inl 2)) := by ring
      rw [hrew]
      refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
      simp only [abs_mul, abs_neg, abs_of_nonneg hβ, abs_of_nonneg hν, abs_of_nonneg hα]
      dsimp only [C]
      nlinarith [hPβ₀, hbil (Sum.inl 0) (Sum.inl 1), hcoord (Sum.inl 0), hcoord (Sum.inl 2)]
    | Sum.inl 1 =>
      rw [← compI_def, ← compI_def, compI_sirsvVectorField, compI_sirsvVectorField,
        compS_def, compS_def, compI_def, compI_def]
      simp_rw [compV_def]
      have hsum_eq :
          β * (X (Sum.inl 1) / N) * (∑ k : Fin P, (1 - ω k) * X (Sum.inr k)) -
            β * (Y (Sum.inl 1) / N) * (∑ k : Fin P, (1 - ω k) * Y (Sum.inr k)) =
            β * ∑ k : Fin P, (1 - ω k) *
              (X (Sum.inr k) * (X (Sum.inl 1) / N) - Y (Sum.inr k) * (Y (Sum.inl 1) / N)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      have hrew : (β * (X (Sum.inl 1) / N) *
            (X (Sum.inl 0) + ∑ k : Fin P, (1 - ω k) * X (Sum.inr k)) - γ * X (Sum.inl 1)) -
          (β * (Y (Sum.inl 1) / N) *
            (Y (Sum.inl 0) + ∑ k : Fin P, (1 - ω k) * Y (Sum.inr k)) - γ * Y (Sum.inl 1)) =
          (β * (X (Sum.inl 0) * (X (Sum.inl 1) / N) - Y (Sum.inl 0) * (Y (Sum.inl 1) / N)) +
            β * ∑ k : Fin P, (1 - ω k) *
              (X (Sum.inr k) * (X (Sum.inl 1) / N) - Y (Sum.inr k) * (Y (Sum.inl 1) / N))) +
            (-γ) * (X (Sum.inl 1) - Y (Sum.inl 1)) := by
        linarith [hsum_eq]
      rw [hrew]
      have hsum_le : |∑ k : Fin P, (1 - ω k) *
          (X (Sum.inr k) * (X (Sum.inl 1) / N) - Y (Sum.inr k) * (Y (Sum.inl 1) / N))| ≤
          (P : ℝ) * (2 * d) := by
        calc |∑ k : Fin P, (1 - ω k) *
              (X (Sum.inr k) * (X (Sum.inl 1) / N) - Y (Sum.inr k) * (Y (Sum.inl 1) / N))|
          _ ≤ ∑ k : Fin P, |(1 - ω k) *
              (X (Sum.inr k) * (X (Sum.inl 1) / N) - Y (Sum.inr k) * (Y (Sum.inl 1) / N))| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k : Fin P, (2 * d) := Finset.sum_le_sum fun k _ ↦ by
                rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hω k).2)]
                have h1ω : 1 - ω k ≤ 1 := by linarith [(hω k).1]
                calc (1 - ω k) * |X (Sum.inr k) * (X (Sum.inl 1) / N) -
                      Y (Sum.inr k) * (Y (Sum.inl 1) / N)|
                  _ ≤ 1 * (2 * d) :=
                        mul_le_mul h1ω (hbil (Sum.inr k) (Sum.inl 1)) (abs_nonneg _) zero_le_one
                  _ = 2 * d := one_mul _
          _ = (P : ℝ) * (2 * d) := by simp
      have hPβ : (P : ℝ) * β ≤ (P : ℝ) * β₀ := mul_le_mul_of_nonneg_left hβle hP
      refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
      simp only [abs_mul, abs_neg, abs_of_nonneg hβ, abs_of_nonneg hγ]
      dsimp only [C]
      nlinarith [hPβ, hPβ₀, hbil (Sum.inl 0) (Sum.inl 1), hcoord (Sum.inl 1)]
    | Sum.inl 2 =>
      rw [← compR_def, ← compR_def, compR_sirsvVectorField, compR_sirsvVectorField,
        compI_def, compI_def, compR_def, compR_def]
      have hrew : (γ * X (Sum.inl 1) - α * X (Sum.inl 2)) -
          (γ * Y (Sum.inl 1) - α * Y (Sum.inl 2)) =
          γ * (X (Sum.inl 1) - Y (Sum.inl 1)) + (-α) * (X (Sum.inl 2) - Y (Sum.inl 2)) := by ring
      rw [hrew]
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul, abs_neg, abs_of_nonneg hγ, abs_of_nonneg hα]
      dsimp only [C]
      nlinarith [hPβ₀, hcoord (Sum.inl 1), hcoord (Sum.inl 2)]
    | Sum.inr k =>
      rw [← compV_def, ← compV_def, compV_sirsvVectorField, compV_sirsvVectorField,
        compS_def, compS_def, compI_def, compI_def, compV_def, compV_def, compV_def, compV_def]
      have hrew : ((1 - β * (1 - ω (k - 1)) * (X (Sum.inl 1) / N)) * X (Sum.inr (k - 1)) -
            X (Sum.inr k) + if k = 0 then ν * X (Sum.inl 0) else 0) -
          ((1 - β * (1 - ω (k - 1)) * (Y (Sum.inl 1) / N)) * Y (Sum.inr (k - 1)) -
            Y (Sum.inr k) + if k = 0 then ν * Y (Sum.inl 0) else 0) =
          (((X (Sum.inr (k - 1)) - Y (Sum.inr (k - 1))) +
            (-β * (1 - ω (k - 1))) *
              (X (Sum.inr (k - 1)) * (X (Sum.inl 1) / N) -
                Y (Sum.inr (k - 1)) * (Y (Sum.inl 1) / N))) +
            (-(X (Sum.inr k) - Y (Sum.inr k)))) +
            (if k = 0 then ν * (X (Sum.inl 0) - Y (Sum.inl 0)) else 0) := by
        split_ifs <;> ring
      rw [hrew]
      have hite_le : |if k = 0 then ν * (X (Sum.inl 0) - Y (Sum.inl 0)) else 0| ≤ ν * d := by
        split_ifs
        · rw [abs_mul, abs_of_nonneg hν]
          exact mul_le_mul_of_nonneg_left (hcoord (Sum.inl 0)) hν
        · rw [abs_zero]
          exact mul_nonneg hν hd
      have hmid_le : |(-β * (1 - ω (k - 1))) *
          (X (Sum.inr (k - 1)) * (X (Sum.inl 1) / N) -
            Y (Sum.inr (k - 1)) * (Y (Sum.inl 1) / N))| ≤ β * (2 * d) := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hβ,
          abs_of_nonneg (sub_nonneg.mpr (hω (k - 1)).2)]
        have h1ω : 1 - ω (k - 1) ≤ 1 := by linarith [(hω (k - 1)).1]
        calc β * (1 - ω (k - 1)) * |X (Sum.inr (k - 1)) * (X (Sum.inl 1) / N) -
              Y (Sum.inr (k - 1)) * (Y (Sum.inl 1) / N)|
          _ ≤ β * 1 * (2 * d) :=
                mul_le_mul (mul_le_mul_of_nonneg_left h1ω hβ)
                  (hbil (Sum.inr (k - 1)) (Sum.inl 1)) (abs_nonneg _) (mul_nonneg hβ zero_le_one)
          _ = β * (2 * d) := by ring
      refine ((abs_add_le _ _).trans <|
        add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_
      rw [abs_neg]
      dsimp only [C]
      nlinarith [hPβ₀, hcoord (Sum.inr (k - 1)), hcoord (Sum.inr k)]
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM hd), EuclideanSpace.real_norm_sq_eq]
  have hsum_sq : ∑ j : Fin 3 ⊕ Fin P, ((sirsvVectorField P α β γ ν N ω X -
      sirsvVectorField P α β γ ν N ω Y) j) ^ 2 ≤
      (Fintype.card (Fin 3 ⊕ Fin P) : ℝ) * (C * d) ^ 2 := by
    calc ∑ j : Fin 3 ⊕ Fin P, ((sirsvVectorField P α β γ ν N ω X -
          sirsvVectorField P α β γ ν N ω Y) j) ^ 2
      _ ≤ ∑ _j : Fin 3 ⊕ Fin P, (C * d) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            rw [PiLp.sub_apply, ← sq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (sirsvVectorField P α β γ ν N ω X j -
              sirsvVectorField P α β γ ν N ω Y j), hcomp j]) (hcomp j)
      _ = (Fintype.card (Fin 3 ⊕ Fin P) : ℝ) * (C * d) ^ 2 := by simp
  have hcard1 : (1 : ℝ) ≤ (Fintype.card (Fin 3 ⊕ Fin P) : ℝ) := by
    norm_cast
    simp
    omega
  have hcard_sq : (Fintype.card (Fin 3 ⊕ Fin P) : ℝ) ≤
      (Fintype.card (Fin 3 ⊕ Fin P) : ℝ) ^ 2 := by nlinarith
  calc ∑ j : Fin 3 ⊕ Fin P, ((sirsvVectorField P α β γ ν N ω X -
        sirsvVectorField P α β γ ν N ω Y) j) ^ 2
    _ ≤ (Fintype.card (Fin 3 ⊕ Fin P) : ℝ) * (C * d) ^ 2 := hsum_sq
    _ ≤ (Fintype.card (Fin 3 ⊕ Fin P) : ℝ) ^ 2 * (C * d) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard_sq (sq_nonneg _)
    _ = (M * d) ^ 2 := by dsimp only [M]; ring

/-- Continuity in time of the nonautonomous NPI-controlled SIRSV vector field at a fixed state. -/
private theorem continuousOn_sirsvVectorField_npi {P : ℕ} [NeZero P]
    {α β₀ γ ν N a b : ℝ} {ω : Fin P → ℝ} {ρ : ℝ → ℝ}
    (hρ_cont : ContinuousOn ρ (Icc a b)) (Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)) :
    ContinuousOn (fun t ↦ sirsvVectorField P α (npiTransmission β₀ (ρ t)) γ ν N ω Z)
      (Icc a b) := by
  have hβ_cont : ContinuousOn (fun t ↦ npiTransmission β₀ (ρ t)) (Icc a b) := by
    simp_rw [npiTransmission_def]
    exact continuousOn_const.mul (continuousOn_const.sub hρ_cont)
  have hcoord : ∀ j : Fin 3 ⊕ Fin P,
      ContinuousOn (fun t ↦ sirsvVectorField P α (npiTransmission β₀ (ρ t)) γ ν N ω Z j)
        (Icc a b) := by
    intro j
    match j with
    | Sum.inl 0 =>
      simp_rw [← compS_def, compS_sirsvVectorField]
      exact ((hβ_cont.neg.mul continuousOn_const).mul continuousOn_const).sub continuousOn_const
        |>.add continuousOn_const
    | Sum.inl 1 =>
      simp_rw [← compI_def, compI_sirsvVectorField]
      exact ((hβ_cont.mul continuousOn_const).mul continuousOn_const).sub continuousOn_const
    | Sum.inl 2 =>
      simp_rw [← compR_def, compR_sirsvVectorField]
      exact continuousOn_const
    | Sum.inr k =>
      simp_rw [← compV_def, compV_sirsvVectorField]
      exact (((continuousOn_const.sub
        ((hβ_cont.mul continuousOn_const).mul continuousOn_const)).mul continuousOn_const).sub
          continuousOn_const).add continuousOn_const
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ⊕ Fin P ↦ ℝ)).comp_continuousOn
    (continuousOn_pi.mpr hcoord)

/-- **Global simplex well-posedness of the nonautonomous NPI-controlled SIRSV ODE**: for
nonnegative parameters `α, β₀, γ, ν`, positive total population `N`, vaccine efficiencies
`ω k ∈ [0, 1]` satisfying the simplex inwardness bound `β₀ * (1 - ω k) ≤ 1`, and a continuous
contact-restriction profile `ρ : ℝ → ℝ` with `ρ t ∈ [0, 1]` on `[a, b]`, every initial state
`Z₀ ∈ ODE.massSimplex (Fin 3 ⊕ Fin P) N` admits a unique continuous solution `Z` on `[a, b]`
staying in `ODE.massSimplex (Fin 3 ⊕ Fin P) N` and solving
`Z'(t) = sirsvVectorField P α (npiTransmission β₀ (ρ t)) γ ν N ω (Z t)`. -/
theorem existsUnique_sirsv_npi_simplex_sol {P : ℕ} [NeZero P]
    {α β₀ γ ν N a b : ℝ} {ω : Fin P → ℝ} {ρ : ℝ → ℝ}
    {Z₀ : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)}
    (hab : a ≤ b) (hα : 0 ≤ α) (hβ₀ : 0 ≤ β₀) (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hN : 0 < N)
    (hω : ∀ k, 0 ≤ ω k ∧ ω k ≤ 1) (hβω : ∀ k, β₀ * (1 - ω k) ≤ 1)
    (hρ_cont : ContinuousOn ρ (Icc a b))
    (hρ_bounds : ∀ t ∈ Icc a b, 0 ≤ ρ t ∧ ρ t ≤ 1)
    (hZ₀ : Z₀ ∈ ODE.massSimplex (Fin 3 ⊕ Fin P) N) :
    ∃ Z : ℝ → EuclideanSpace ℝ (Fin 3 ⊕ Fin P),
      ContinuousOn Z (Icc a b) ∧ Z a = Z₀ ∧
      (∀ t ∈ Icc a b, Z t ∈ ODE.massSimplex (Fin 3 ⊕ Fin P) N) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt Z
        (sirsvVectorField P α (npiTransmission β₀ (ρ t)) γ ν N ω (Z t)) (Icc a b) t) ∧
      (∀ t ∈ Ioo a b, HasDerivAt Z
        (sirsvVectorField P α (npiTransmission β₀ (ρ t)) γ ν N ω (Z t)) t) ∧
      ∀ Y : ℝ → EuclideanSpace ℝ (Fin 3 ⊕ Fin P), ContinuousOn Y (Icc a b) → Y a = Z₀ →
        (∀ t ∈ Ioo a b, Y t ∈ ODE.boxCube (Fin 3 ⊕ Fin P) 0 N) →
        (∀ t ∈ Ioo a b, HasDerivAt Y
          (sirsvVectorField P α (npiTransmission β₀ (ρ t)) γ ν N ω (Y t)) t) →
        EqOn Y Z (Icc a b) := by
  refine ODE.existsUnique_simplex_sol_on_Icc hab hN.le hZ₀
    (fun Z _ ↦ continuousOn_sirsvVectorField_npi hρ_cont Z)
    (fun t ht ↦ lipschitzOnWith_sirsvVectorField hα
      (npiTransmission_nonneg hβ₀ (hρ_bounds t ht).2)
      (npiTransmission_le hβ₀ (hρ_bounds t ht).1) hγ hν hN hω)
    (fun t _ Z _ ↦ sum_sirsvVectorField_eq_zero P α (npiTransmission β₀ (ρ t)) γ ν N ω Z)
    (fun t ht Z hZ j hj ↦ sirsvVectorField_inward hα
      (npiTransmission_nonneg hβ₀ (hρ_bounds t ht).2) hγ hν hN (fun k ↦ (hω k).2)
      (fun k ↦ (mul_le_mul_of_nonneg_right (npiTransmission_le hβ₀ (hρ_bounds t ht).1)
        (sub_nonneg.mpr (hω k).2)).trans (hβω k)) hZ j hj)

end NonautonomousSimplexODE

/-! ## 4. Monitor and Cost Functionals -/

section MonitorAndCostFunctionals

/-- Average infections `I_AVG` is nonnegative when `I ≥ 0` on `[0, T₀]`. -/
theorem avgInfections_nonneg {T₀ : ℝ} {I : ℝ → ℝ} (hT₀ : 0 ≤ T₀)
    (hI : ∀ t ∈ Icc 0 T₀, 0 ≤ I t) : 0 ≤ avgInfections T₀ I := by
  rw [avgInfections_def]
  exact mul_nonneg (div_nonneg zero_le_one hT₀) (intervalIntegral.integral_nonneg hT₀ hI)

/-- If `I t ≤ Imax` on `[0, T₀]` (`T₀ > 0`), then average infections satisfy `I_AVG ≤ Imax`. -/
theorem avgInfections_le_of_le {T₀ Imax : ℝ} {I : ℝ → ℝ} (hT₀ : 0 < T₀)
    (hInt : IntervalIntegrable I volume 0 T₀) (hI : ∀ t ∈ Icc 0 T₀, I t ≤ Imax) :
    avgInfections T₀ I ≤ Imax := by
  rw [avgInfections_def]
  have hint := intervalIntegral.integral_mono_on hT₀.le hInt intervalIntegrable_const hI
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
  calc (1 / T₀) * ∫ t in (0 : ℝ)..T₀, I t
    _ ≤ (1 / T₀) * (T₀ * Imax) := mul_le_mul_of_nonneg_left hint (div_nonneg zero_le_one hT₀.le)
    _ = Imax := by field_simp

/-- Along any trajectory in `ODE.massSimplex (Fin 3 ⊕ Fin P) N`, average infections cannot exceed
total population `N`. -/
theorem avgInfections_le_total {P : ℕ} {T₀ N : ℝ} {Z : ℝ → EuclideanSpace ℝ (Fin 3 ⊕ Fin P)}
    (hT₀ : 0 < T₀) (hInt : IntervalIntegrable (fun t ↦ compI (Z t)) volume 0 T₀)
    (hZ : ∀ t ∈ Icc 0 T₀, Z t ∈ ODE.massSimplex (Fin 3 ⊕ Fin P) N) :
    avgInfections T₀ (fun t ↦ compI (Z t)) ≤ N :=
  avgInfections_le_of_le hT₀ hInt fun t ht ↦ by
    rw [compI_def]
    exact ODE.coord_le_of_mem_massSimplex (hZ t ht) (Sum.inl 1)

/-- Vaccination cost `V_COST` is nonnegative when `ν ≥ 0` and `S ≥ 0` on `[0, T₀]`. -/
theorem vaccinationCost_nonneg {T₀ ν : ℝ} {S : ℝ → ℝ} (hT₀ : 0 ≤ T₀) (hν : 0 ≤ ν)
    (hS : ∀ t ∈ Icc 0 T₀, 0 ≤ S t) : 0 ≤ vaccinationCost T₀ ν S := by
  rw [vaccinationCost_def]
  exact mul_nonneg (div_nonneg hν hT₀) (intervalIntegral.integral_nonneg hT₀ hS)

/-- If `S t ≤ N` on `[0, T₀]` (`T₀ > 0`, `ν ≥ 0`), then `V_COST ≤ ν * N`. -/
theorem vaccinationCost_le {T₀ ν N : ℝ} {S : ℝ → ℝ} (hT₀ : 0 < T₀) (hν : 0 ≤ ν)
    (hInt : IntervalIntegrable S volume 0 T₀) (hS : ∀ t ∈ Icc 0 T₀, S t ≤ N) :
    vaccinationCost T₀ ν S ≤ ν * N := by
  rw [vaccinationCost_def]
  have hint := intervalIntegral.integral_mono_on hT₀.le hInt intervalIntegrable_const hS
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
  calc (ν / T₀) * ∫ t in (0 : ℝ)..T₀, S t
    _ ≤ (ν / T₀) * (T₀ * N) := mul_le_mul_of_nonneg_left hint (div_nonneg hν hT₀.le)
    _ = ν * N := by field_simp

/-- Along any trajectory in `ODE.massSimplex (Fin 3 ⊕ Fin P) N`, the vaccination cost satisfies
`V_COST ≤ ν * N`. -/
theorem vaccinationCost_le_total {P : ℕ} {T₀ ν N : ℝ} {Z : ℝ → EuclideanSpace ℝ (Fin 3 ⊕ Fin P)}
    (hT₀ : 0 < T₀) (hν : 0 ≤ ν) (hInt : IntervalIntegrable (fun t ↦ compS (Z t)) volume 0 T₀)
    (hZ : ∀ t ∈ Icc 0 T₀, Z t ∈ ODE.massSimplex (Fin 3 ⊕ Fin P) N) :
    vaccinationCost T₀ ν (fun t ↦ compS (Z t)) ≤ ν * N :=
  vaccinationCost_le hT₀ hν hInt fun t ht ↦ by
    rw [compS_def]
    exact ODE.coord_le_of_mem_massSimplex (hZ t ht) (Sum.inl 0)

/-- Vaccination cost is monotone in the susceptible profile `S`. -/
theorem vaccinationCost_mono_S {T₀ ν : ℝ} {S₁ S₂ : ℝ → ℝ} (hT₀ : 0 ≤ T₀) (hν : 0 ≤ ν)
    (hInt₁ : IntervalIntegrable S₁ volume 0 T₀) (hInt₂ : IntervalIntegrable S₂ volume 0 T₀)
    (hS : ∀ t ∈ Icc 0 T₀, S₁ t ≤ S₂ t) :
    vaccinationCost T₀ ν S₁ ≤ vaccinationCost T₀ ν S₂ := by
  rw [vaccinationCost_def, vaccinationCost_def]
  exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hT₀ hInt₁ hInt₂ hS)
    (div_nonneg hν hT₀)

/-- Vaccination cost is monotone in the vaccination rate `ν` whenever `S ≥ 0` on `[0, T₀]`. -/
theorem vaccinationCost_mono_nu {T₀ ν₁ ν₂ : ℝ} {S : ℝ → ℝ} (hT₀ : 0 ≤ T₀) (hν : ν₁ ≤ ν₂)
    (hS : ∀ t ∈ Icc 0 T₀, 0 ≤ S t) :
    vaccinationCost T₀ ν₁ S ≤ vaccinationCost T₀ ν₂ S := by
  rw [vaccinationCost_def, vaccinationCost_def]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hν hT₀)
    (intervalIntegral.integral_nonneg hT₀ hS)

/-- Political cost `P_COST` is nonnegative when `N > 0`, `ρ ≥ 0`, and `I > 0` on `[0, T₀]`. -/
theorem politicalCost_nonneg {T₀ N : ℝ} {ρ I : ℝ → ℝ} (hT₀ : 0 ≤ T₀) (hN : 0 < N)
    (hρ : ∀ t ∈ Icc 0 T₀, 0 ≤ ρ t) (hI : ∀ t ∈ Icc 0 T₀, 0 < I t) :
    0 ≤ politicalCost T₀ N ρ I := by
  rw [politicalCost_def]
  exact mul_nonneg (div_nonneg zero_le_one hT₀)
    (intervalIntegral.integral_nonneg hT₀ fun t ht ↦
      div_nonneg (hρ t ht) (div_pos (hI t ht) hN).le)

/-- Stricter lockdown profiles (`ρ₁ ≤ ρ₂`) increase political cost when `I > 0` and `N > 0`. -/
theorem politicalCost_mono_rho {T₀ N : ℝ} {ρ₁ ρ₂ I : ℝ → ℝ} (hT₀ : 0 ≤ T₀) (hN : 0 < N)
    (hInt₁ : IntervalIntegrable (fun t ↦ ρ₁ t / (I t / N)) volume 0 T₀)
    (hInt₂ : IntervalIntegrable (fun t ↦ ρ₂ t / (I t / N)) volume 0 T₀)
    (hI : ∀ t ∈ Icc 0 T₀, 0 < I t) (hρ : ∀ t ∈ Icc 0 T₀, ρ₁ t ≤ ρ₂ t) :
    politicalCost T₀ N ρ₁ I ≤ politicalCost T₀ N ρ₂ I := by
  rw [politicalCost_def, politicalCost_def]
  refine mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on hT₀ hInt₁ hInt₂ fun t ht ↦ ?_)
    (div_nonneg zero_le_one hT₀)
  exact div_le_div_of_nonneg_right (hρ t ht) (div_pos (hI t ht) hN).le

/-- Larger infection levels (`0 < I₁ t ≤ I₂ t`) reduce political cost for nonnegative restriction
profiles `ρ`, reflecting greater public justification of lockdowns during outbreaks. -/
theorem politicalCost_antitone_I {T₀ N : ℝ} {ρ I₁ I₂ : ℝ → ℝ} (hT₀ : 0 ≤ T₀) (hN : 0 < N)
    (hInt₁ : IntervalIntegrable (fun t ↦ ρ t / (I₁ t / N)) volume 0 T₀)
    (hInt₂ : IntervalIntegrable (fun t ↦ ρ t / (I₂ t / N)) volume 0 T₀)
    (hρ : ∀ t ∈ Icc 0 T₀, 0 ≤ ρ t) (hI₁ : ∀ t ∈ Icc 0 T₀, 0 < I₁ t)
    (hI : ∀ t ∈ Icc 0 T₀, I₁ t ≤ I₂ t) :
    politicalCost T₀ N ρ I₂ ≤ politicalCost T₀ N ρ I₁ := by
  rw [politicalCost_def, politicalCost_def]
  refine mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on hT₀ hInt₂ hInt₁ fun t ht ↦ ?_)
    (div_nonneg zero_le_one hT₀)
  exact div_le_div_of_nonneg_left (hρ t ht) (div_pos (hI₁ t ht) hN)
    (div_le_div_of_nonneg_right (hI t ht) hN.le)

/-- When infections stay bounded below by `0 < Imin ≤ I t` and `0 ≤ ρ t ≤ 1` on `[0, T₀]`
(`T₀ > 0`, `N > 0`), the political cost satisfies `P_COST ≤ N / Imin`. -/
theorem politicalCost_le_of_lower_bound {T₀ N Imin : ℝ} {ρ I : ℝ → ℝ}
    (hT₀ : 0 < T₀) (hN : 0 < N) (hImin : 0 < Imin)
    (hInt : IntervalIntegrable (fun t ↦ ρ t / (I t / N)) volume 0 T₀)
    (hρ : ∀ t ∈ Icc 0 T₀, 0 ≤ ρ t ∧ ρ t ≤ 1) (hI : ∀ t ∈ Icc 0 T₀, Imin ≤ I t) :
    politicalCost T₀ N ρ I ≤ N / Imin := by
  rw [politicalCost_def]
  have hpt : ∀ t ∈ Icc 0 T₀, ρ t / (I t / N) ≤ N / Imin := fun t ht ↦ by
    have hIt_pos : 0 < I t / N := div_pos (hImin.trans_le (hI t ht)) hN
    have hImin_pos : 0 < Imin / N := div_pos hImin hN
    calc ρ t / (I t / N) ≤ 1 / (I t / N) := div_le_div_of_nonneg_right (hρ t ht).2 hIt_pos.le
      _ ≤ 1 / (Imin / N) :=
            div_le_div_of_nonneg_left zero_le_one hImin_pos
              (div_le_div_of_nonneg_right (hI t ht) hN.le)
      _ = N / Imin := by field_simp
  have hint := intervalIntegral.integral_mono_on hT₀.le hInt intervalIntegrable_const hpt
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
  calc (1 / T₀) * ∫ t in (0 : ℝ)..T₀, ρ t / (I t / N)
    _ ≤ (1 / T₀) * (T₀ * (N / Imin)) :=
          mul_le_mul_of_nonneg_left hint (div_nonneg zero_le_one hT₀.le)
    _ = N / Imin := by field_simp

end MonitorAndCostFunctionals

/-! ## 5. Intended-Domain Parameter Regime Verification (Table 1) -/

section TableOneRegime

/-- Waning vaccine efficiency `ω_k = exp (-k / 60)` from Table 1 (`P = 90`, `W = 60`). -/
noncomputable def tableOneOmega (k : Fin 90) : ℝ := Real.exp (-(k : ℝ) / 60)

/-- Defining equality for `tableOneOmega`. -/
theorem tableOneOmega_def (k : Fin 90) : tableOneOmega k = Real.exp (-(k : ℝ) / 60) := by rfl

/-- Initial state `(995, 5, 0, 0, …, 0)` from Table 1 (`N = 1000`, `P = 90`). -/
def tableOneInit : EuclideanSpace ℝ (Fin 3 ⊕ Fin 90) := mkSIRSVState 995 5 0 0

/-- Defining equality for `tableOneInit`. -/
theorem tableOneInit_def : tableOneInit = mkSIRSVState 995 5 0 (0 : Fin 90 → ℝ) := by rfl

/-- The Table 1 parameter set (`N = 1000`, `γ = 0.1`, `β₀ = 0.23`, `α = 0.005`, `ν = 0.01`,
`P = 90`, `ω_k = exp (-k / 60)`) together with the Section 4.2 control parameters (`η = 1 / 45`,
`Imax = 6`) and initial state `(995, 5, 0, 0, …, 0)` jointly satisfies every positivity condition,
`[0, 1]` vaccine-efficiency bound, simplex inwardness bound `β₀ * (1 - ω_k) ≤ 1`, and mass-simplex
membership condition. -/
theorem tableOne_regime_valid :
    (0 : ℝ) < 0.005 ∧ (0 : ℝ) < 0.23 ∧ (0 : ℝ) < 0.1 ∧ (0 : ℝ) < 0.01 ∧ (0 : ℝ) < 1000 ∧
      (0 : ℝ) < 1 / 45 ∧ (0 : ℝ) < 6 ∧
      (∀ k : Fin 90, 0 ≤ tableOneOmega k ∧ tableOneOmega k ≤ 1) ∧
      (∀ k : Fin 90, (0.23 : ℝ) * (1 - tableOneOmega k) ≤ 1) ∧
      tableOneInit ∈ ODE.massSimplex (Fin 3 ⊕ Fin 90) 1000 := by
  have hω : ∀ k : Fin 90, 0 ≤ tableOneOmega k ∧ tableOneOmega k ≤ 1 := fun k ↦ by
    rw [tableOneOmega_def]
    refine ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr ?_⟩
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k.val
    linarith
  have hβω : ∀ k : Fin 90, (0.23 : ℝ) * (1 - tableOneOmega k) ≤ 1 := fun k ↦ by
    nlinarith [(hω k).1]
  have hinit : tableOneInit ∈ ODE.massSimplex (Fin 3 ⊕ Fin 90) 1000 := by
    rw [ODE.mem_massSimplex_iff, tableOneInit_def]
    refine ⟨fun j ↦ ?_, ?_⟩
    · match j with
      | Sum.inl 0 => simp
      | Sum.inl 1 => simp
      | Sum.inl 2 => simp
      | Sum.inr _ => simp
    · rw [sum_mkSIRSVState]
      norm_num
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, hω, hβω, hinit⟩

/-- Joint non-vacuity witness: for any `0 ≤ T`, the Table 1 parameter regime with exponential NPI
relaxation `ρ t = exp (-(1 / 45) * t)` satisfies all hypotheses of
`existsUnique_sirsv_npi_simplex_sol` and admits a unique simplex-invariant trajectory on
`[0, T]`. -/
theorem tableOne_existsUnique_npi_simplex_sol {T : ℝ} (hT : 0 ≤ T) :
    ∃ Z : ℝ → EuclideanSpace ℝ (Fin 3 ⊕ Fin 90),
      ContinuousOn Z (Icc 0 T) ∧ Z 0 = tableOneInit ∧
      (∀ t ∈ Icc 0 T, Z t ∈ ODE.massSimplex (Fin 3 ⊕ Fin 90) 1000) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt Z
        (sirsvVectorField 90 0.005 (npiTransmission 0.23 (Real.exp (-(1 / 45) * t))) 0.1 0.01
          1000 tableOneOmega (Z t)) (Icc 0 T) t) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt Z
        (sirsvVectorField 90 0.005 (npiTransmission 0.23 (Real.exp (-(1 / 45) * t))) 0.1 0.01
          1000 tableOneOmega (Z t)) t) ∧
      ∀ Y : ℝ → EuclideanSpace ℝ (Fin 3 ⊕ Fin 90), ContinuousOn Y (Icc 0 T) →
        Y 0 = tableOneInit →
        (∀ t ∈ Ioo 0 T, Y t ∈ ODE.boxCube (Fin 3 ⊕ Fin 90) 0 1000) →
        (∀ t ∈ Ioo 0 T, HasDerivAt Y
          (sirsvVectorField 90 0.005 (npiTransmission 0.23 (Real.exp (-(1 / 45) * t))) 0.1 0.01
            1000 tableOneOmega (Y t)) t) →
        EqOn Y Z (Icc 0 T) := by
  obtain ⟨hα, hβ₀, hγ, hν, hN, -, -, hω, hβω, hinit⟩ := tableOne_regime_valid
  exact existsUnique_sirsv_npi_simplex_sol hT hα.le hβ₀.le hγ.le hν.le hN hω hβω
    (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(1 / 45) * t)).continuousOn
    (fun t ht ↦ ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr (by nlinarith [ht.1])⟩)
    hinit

end TableOneRegime

end Papers.arxiv_2501_17305
