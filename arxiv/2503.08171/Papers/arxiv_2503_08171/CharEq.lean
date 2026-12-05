module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahar Hod, "Sisyphus random walks in the
   presence of moving traps", arXiv:2503.08171 (v1), https://arxiv.org/abs/2503.08171. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Order.IntermediateValue

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Asymptotic Ansatz and Characteristic Equation for Sisyphus Random Walks

This module formalizes the characteristic equation analysis, Taylor expansions, critical trap
trajectory, and exact characteristic-equation root asymptotics for Sisyphus random walks with
moving traps in `arXiv:2503.08171v1`, under standard Lean axioms.

## Main declarations

* `hodBeta`, `hodCritCoeff`, `hodTrapProfile`, `hodTrapVelocity`, `hodEps`: asymptotic
  parameters, logarithmic trap profile, asymptotically vanishing trap velocity, and logarithmic
  correction coefficient.
* `hodTrapProfile_rpow_eq`, `hasDerivAt_hodTrapProfile`, `tendsto_hodTrapVelocity_zero`: exact
  algebraic reduction, derivative, and vanishing-velocity limit for the logarithmic trap profile.
* `charEq_of_powerLaw`, `one_sub_div_rpow_isBigO`, `charEq_asymp_of_isLittleO`: characteristic
  equation derivation from the power-law ansatz and asymptotic expansion.
* `exactCharEqTrap`, `exactCharEqTrap_spec`, `exactCharEqTrap_asymp`,
  `exactCharEqTrap_sub_profile_isBigO`, `exactCharEqTrap_sub_not_isBigO`: existence and sharp
  asymptotic expansions of the exact solution to the characteristic equation.

## Source correspondence

* Section 4, Eqs. (13)–(15) `\label{Eq13}`–`\label{Eq15}`: `charEq_of_powerLaw`,
  `one_sub_div_rpow_isBigO`.
* Section 4, Eq. (16) `\label{Eq16}` and Endnote `\bibitem{Noteund}` (repaired):
  `charEq_asymp_of_isLittleO`, `exactCharEqTrap_asymp`, `exactCharEqTrap_sub_not_isBigO`.
* Section 4, Eqs. (17)–(19) `\label{Eq17}`–`\label{Eq19}` and Endnote `\bibitem{Notean0}`:
  `hodCritCoeff`, `hodCritCoeff_pos`, `hodTrapProfile`, `hodTrapVelocity`,
  `hodTrapProfile_rpow_eq`, `hasDerivAt_hodTrapProfile`, `tendsto_hodTrapVelocity_zero`,
  `exactCharEqTrap_sub_profile_isBigO`.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2503_08171

/-! ### Parameters and profile definitions -/

/-- Power-law decay exponent `β = (1 - q) * q ^ b` determined by step probability `q` and trap
offset `b`. -/
noncomputable def hodBeta (q b : ℝ) : ℝ := (1 - q) * q ^ b

/-- Definitional expansion of `hodBeta`. -/
theorem hodBeta_def (q b : ℝ) : hodBeta q b = (1 - q) * q ^ b := rfl

/-- Positivity of `hodBeta q b` for `0 < q < 1`. -/
theorem hodBeta_pos {q b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 0 < hodBeta q b := by
  rw [hodBeta_def]
  exact mul_pos (sub_pos.mpr hq1) (Real.rpow_pos_of_pos hq0 b)

/-- Critical logarithmic trap coefficient `a = 1 / log (1 / q)`. -/
noncomputable def hodCritCoeff (q : ℝ) : ℝ := 1 / Real.log (1 / q)

/-- Definitional expansion of `hodCritCoeff`. -/
theorem hodCritCoeff_def (q : ℝ) : hodCritCoeff q = 1 / Real.log (1 / q) := rfl

/-- Strict positivity (hence non-vanishing) of `hodCritCoeff q` for `0 < q < 1`. -/
theorem hodCritCoeff_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 0 < hodCritCoeff q := by
  rw [hodCritCoeff_def]
  exact one_div_pos.mpr (Real.log_pos ((one_lt_div hq0).mpr hq1))

/-- Logarithmic moving-trap trajectory `x_T(t) = a * log t + b`. -/
noncomputable def hodTrapProfile (a b t : ℝ) : ℝ := a * Real.log t + b

/-- Definitional expansion of `hodTrapProfile`. -/
theorem hodTrapProfile_def (a b t : ℝ) : hodTrapProfile a b t = a * Real.log t + b := rfl

/-- Asymptotic trap velocity `v_trap(t) = a / t`. -/
noncomputable def hodTrapVelocity (a t : ℝ) : ℝ := a / t

/-- Definitional expansion of `hodTrapVelocity`. -/
theorem hodTrapVelocity_def (a t : ℝ) : hodTrapVelocity a t = a / t := rfl

/-- Subleading logarithmic correction coefficient `ε = β ^ 2 / log (1 / q)`. -/
noncomputable def hodEps (q b : ℝ) : ℝ := (hodBeta q b) ^ 2 / Real.log (1 / q)

/-- Definitional expansion of `hodEps`. -/
theorem hodEps_def (q b : ℝ) : hodEps q b = (hodBeta q b) ^ 2 / Real.log (1 / q) := rfl

/-- Strict positivity of `hodEps q b` for `0 < q < 1`. -/
theorem hodEps_pos {q b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 0 < hodEps q b := by
  rw [hodEps_def]
  exact div_pos (sq_pos_of_pos (hodBeta_pos hq0 hq1)) (Real.log_pos ((one_lt_div hq0).mpr hq1))

/-- Exact evaluation of `q ^ hodTrapProfile (hodCritCoeff q) b t * (1 - q)` as `hodBeta q b / t`
for `0 < q < 1` and `0 < t`. -/
theorem hodTrapProfile_rpow_mul_one_sub {q b t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 < t) :
    q ^ hodTrapProfile (hodCritCoeff q) b t * (1 - q) = hodBeta q b / t := by
  rw [hodTrapProfile_def, hodCritCoeff_def, hodBeta_def]
  have hlog_neg : Real.log q < 0 := Real.log_neg hq0 hq1
  have hlog_ne : Real.log q ≠ 0 := hlog_neg.ne
  have hlog_inv : Real.log (1 / q) = -Real.log q := by rw [one_div, Real.log_inv]
  rw [Real.rpow_add hq0, Real.rpow_def_of_pos hq0, hlog_inv]
  have hexp : Real.exp (Real.log q * (1 / -Real.log q * Real.log t)) = t⁻¹ := by
    have hmul : Real.log q * (1 / -Real.log q * Real.log t) = Real.log (t⁻¹) := by
      rw [Real.log_inv]
      field_simp [hlog_ne]
    rw [hmul, Real.exp_log (inv_pos.mpr ht)]
  rw [hexp]
  ring

/-- For `0 < q < 1`, `0 < β`, `0 < t`, and `b = log (β / (1 - q)) / log q`, the critical
logarithmic trap profile satisfies `q ^ x_T(t) * (1 - q) = β / t`. -/
theorem hodTrapProfile_rpow_eq {q β t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β)
    (ht : 0 < t) :
    q ^ hodTrapProfile (hodCritCoeff q) (Real.log (β / (1 - q)) / Real.log q) t * (1 - q) =
      β / t := by
  rw [hodTrapProfile_rpow_mul_one_sub hq0 hq1 ht, hodBeta_def]
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hlog_ne : Real.log q ≠ 0 := (Real.log_neg hq0 hq1).ne
  rw [Real.rpow_def_of_pos hq0]
  have hmul : Real.log q * (Real.log (β / (1 - q)) / Real.log q) = Real.log (β / (1 - q)) := by
    field_simp [hlog_ne]
  rw [hmul, Real.exp_log (div_pos hβ h1q)]
  field_simp [h1q.ne']

/-- Derivative of the logarithmic trap profile `hodTrapProfile a b` at any `t ≠ 0`. -/
theorem hasDerivAt_hodTrapProfile (a b : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (hodTrapProfile a b) (hodTrapVelocity a t) t := by
  have hd := ((Real.hasDerivAt_log ht).const_mul a).add_const b
  change HasDerivAt (fun s : ℝ ↦ a * Real.log s + b) (a / t) t
  rw [div_eq_mul_inv]
  exact hd

/-- Asymptotic vanishing of the logarithmic trap velocity `a / t` as `t → ∞`. -/
theorem tendsto_hodTrapVelocity_zero (a : ℝ) :
    Tendsto (hodTrapVelocity a) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_id

/-! ### Characteristic equation and Taylor expansions -/

/-- Derivation of the characteristic equation from the inverse power-law ansatz
`S(t) = α * t ^ (-β)` substituted into the survival probability recurrence. -/
theorem charEq_of_powerLaw {α β q t x : ℝ} (hα : α ≠ 0) (ht : 1 < t) (hx : x + 1 < t)
    (hrec : α * t ^ (-β) = α * (t - 1) ^ (-β) - q ^ x * (1 - q) * α * (t - x - 1) ^ (-β)) :
    1 = (1 - 1 / t) ^ (-β) - q ^ x * (1 - q) * (1 - (x + 1) / t) ^ (-β) := by
  have ht0 : 0 < t := by linarith
  have h1 : 0 ≤ 1 - 1 / t := by
    rw [sub_nonneg, div_le_one ht0]
    exact ht.le
  have h2 : 0 ≤ 1 - (x + 1) / t := by
    rw [sub_nonneg, div_le_one ht0]
    exact hx.le
  have hpow1 : (t - 1) ^ (-β) = t ^ (-β) * (1 - 1 / t) ^ (-β) := by
    rw [← Real.mul_rpow ht0.le h1]
    congr 1
    field_simp [ht0.ne']
  have hpow2 : (t - x - 1) ^ (-β) = t ^ (-β) * (1 - (x + 1) / t) ^ (-β) := by
    rw [← Real.mul_rpow ht0.le h2]
    congr 1
    field_simp [ht0.ne']
    ring
  have hscale : α * t ^ (-β) ≠ 0 := mul_ne_zero hα (Real.rpow_pos_of_pos ht0 (-β)).ne'
  rw [hpow1, hpow2] at hrec
  have hfac : α * t ^ (-β) * 1 =
      α * t ^ (-β) * ((1 - 1 / t) ^ (-β) - q ^ x * (1 - q) * (1 - (x + 1) / t) ^ (-β)) := by
    nlinarith [hrec]
  exact mul_left_cancel₀ hscale hfac

private lemma abs_sub_zero_le_of_hasDerivAt_on_uIcc {f f' : ℝ → ℝ} {u C : ℝ}
    (hcont : ContinuousOn f (Set.uIcc 0 u))
    (hderiv : ∀ y ∈ Set.uIoo 0 u, HasDerivAt f (f' y) y)
    (hbound : ∀ y ∈ Set.uIoo 0 u, |f' y| ≤ C) :
    |f u - f 0| ≤ C * |u| := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · obtain ⟨c, hcIoo, hslope⟩ := exists_hasDerivAt_eq_slope f f' hu
      (by simpa only [Set.uIcc_of_ge hu.le] using hcont)
      (fun y hy ↦ hderiv y (by simpa only [Set.uIoo_of_ge hu.le] using hy))
    have hcmem : c ∈ Set.uIoo 0 u := by simpa only [Set.uIoo_of_ge hu.le] using hcIoo
    have habs : |f u - f 0| = |f' c| * |u| := by
      rw [abs_sub_comm, show f 0 - f u = f' c * (0 - u) from
        by rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hu.ne')], abs_mul, zero_sub, abs_neg]
    exact habs ▸ mul_le_mul_of_nonneg_right (hbound c hcmem) (abs_nonneg u)
  · simp
  · obtain ⟨c, hcIoo, hslope⟩ := exists_hasDerivAt_eq_slope f f' hu
      (by simpa only [Set.uIcc_of_le hu.le] using hcont)
      (fun y hy ↦ hderiv y (by simpa only [Set.uIoo_of_le hu.le] using hy))
    have hcmem : c ∈ Set.uIoo 0 u := by simpa only [Set.uIoo_of_le hu.le] using hcIoo
    have habs : |f u - f 0| = |f' c| * |u| := by
      rw [show f u - f 0 = f' c * (u - 0) from
        by rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hu.ne')], sub_zero, abs_mul]
    exact habs ▸ mul_le_mul_of_nonneg_right (hbound c hcmem) (abs_nonneg u)

private lemma hasDerivAt_one_sub_rpow (d y : ℝ) (hy : 0 < 1 - y) :
    HasDerivAt (fun x : ℝ ↦ (1 - x) ^ d) (-d * (1 - y) ^ (d - 1)) y := by
  have hd1 := (Real.hasStrictDerivAt_rpow_const_of_ne hy.ne' d).hasDerivAt
  have hd2 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) y := by
    simpa only [zero_sub] using (hasDerivAt_id' y).const_sub (1 : ℝ)
  have hcomp := hd1.comp y hd2
  change HasDerivAt (fun x : ℝ ↦ (1 - x) ^ d) (d * (1 - y) ^ (d - 1) * -1) y at hcomp
  convert hcomp using 1
  ring

/-- Uniform quadratic Taylor remainder bound for `(1 - u) ^ d - (1 - d * u)` on
`[-1 / 2, 1 / 2]`. -/
theorem exists_bound_one_sub_rpow_sub_linear (d : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), |(1 - u) ^ d - (1 - d * u)| ≤ C * u ^ 2 := by
  let M₀ : ℝ := max ((1 / 2 : ℝ) ^ (d - 2)) ((3 / 2 : ℝ) ^ (d - 2))
  have hM₀ : 0 ≤ M₀ := le_max_of_le_left (Real.rpow_nonneg (by norm_num) _)
  let C₁ : ℝ := |d - 1| * M₀
  have hC₁ : 0 ≤ C₁ := mul_nonneg (abs_nonneg _) hM₀
  refine ⟨|d| * C₁, mul_nonneg (abs_nonneg d) hC₁, fun u hu ↦ ?_⟩
  have hlin : ∀ y ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), |(1 - y) ^ (d - 1) - 1| ≤ C₁ * |y| := by
    intro y hy
    have hsub : Set.uIcc 0 y ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
      Set.uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ hy
    have hres := abs_sub_zero_le_of_hasDerivAt_on_uIcc
      (ContinuousOn.rpow_const (by fun_prop) fun x hx ↦ Or.inl (by linarith [(hsub hx).2]))
      (fun z hz ↦ hasDerivAt_one_sub_rpow (d - 1) z
        (by linarith [(hsub (Set.uIoo_subset_uIcc_self hz)).2]))
      fun z hz ↦ by
        have hzI := hsub (Set.uIoo_subset_uIcc_self hz)
        have hzpos : 0 < 1 - z := by linarith [hzI.2]
        have hrpow_le : (1 - z) ^ (d - 2) ≤ M₀ := by
          rcases le_total 0 (d - 2) with h2 | h2
          · exact (Real.rpow_le_rpow hzpos.le (by linarith [hzI.1]) h2).trans (le_max_right _ _)
          · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hzI.2]) h2).trans
              (le_max_left _ _)
        rw [abs_mul, abs_neg, show (1 - z) ^ ((d - 1) - 1) = (1 - z) ^ (d - 2) by congr 1; ring,
          abs_of_nonneg (Real.rpow_nonneg hzpos.le _)]
        exact mul_le_mul_of_nonneg_left hrpow_le (abs_nonneg _)
    simpa only [sub_zero, Real.one_rpow] using hres
  have hsubU : Set.uIcc 0 u ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
    Set.uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ hu
  let g : ℝ → ℝ := fun x ↦ (1 - x) ^ d - (1 - d * x)
  let g' : ℝ → ℝ := fun x ↦ -d * (1 - x) ^ (d - 1) + d
  have hgcont : ContinuousOn g (Set.uIcc 0 u) :=
    ContinuousOn.sub (ContinuousOn.rpow_const (by fun_prop) fun x hx ↦
      Or.inl (by linarith [(hsubU hx).2])) (by fun_prop)
  have hres := abs_sub_zero_le_of_hasDerivAt_on_uIcc (f := g) (f' := g') hgcont
    (fun y hy ↦ by
      have hd1 := hasDerivAt_one_sub_rpow d y
        (by linarith [(hsubU (Set.uIoo_subset_uIcc_self hy)).2])
      have hd2 : HasDerivAt (fun x : ℝ ↦ 1 - d * x) (-d) y := by
        simpa only [zero_sub, mul_one] using ((hasDerivAt_id' y).const_mul d).const_sub (1 : ℝ)
      convert hd1.sub hd2 using 1; dsimp only [g']; ring)
    fun y hy ↦ by
      have hyI := hsubU (Set.uIoo_subset_uIcc_self hy)
      have hyabs : |y| ≤ |u| := by
        rcases le_total 0 u with hu0 | hu0
        · rw [Set.uIoo_of_le hu0] at hy
          rw [abs_of_nonneg hy.1.le, abs_of_nonneg hu0]; exact hy.2.le
        · rw [Set.uIoo_of_ge hu0] at hy
          rw [abs_of_nonpos hy.2.le, abs_of_nonpos hu0]; linarith [hy.1]
      rw [show g' y = -d * ((1 - y) ^ (d - 1) - 1) by dsimp only [g']; ring, abs_mul, abs_neg]
      calc |d| * |(1 - y) ^ (d - 1) - 1| ≤ |d| * (C₁ * |y|) :=
            mul_le_mul_of_nonneg_left (hlin y hyI) (abs_nonneg d)
        _ ≤ |d| * C₁ * |u| := by
            nlinarith [mul_le_mul_of_nonneg_left hyabs hC₁, abs_nonneg d]
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, mul_assoc, ← sq, sq_abs] at hres
  exact hres

private lemma abs_log_one_add_le {u : ℝ} (hu : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    |Real.log (1 + u)| ≤ 2 * |u| := by
  have hsub : Set.uIcc 0 u ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
    Set.uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ hu
  have hcont : ContinuousOn (fun x : ℝ ↦ Real.log (1 + x)) (Set.uIcc 0 u) :=
    ContinuousOn.log (by fun_prop) fun x hx ↦ by linarith [(hsub hx).1]
  have hres := abs_sub_zero_le_of_hasDerivAt_on_uIcc (f := fun x : ℝ ↦ Real.log (1 + x))
    (f' := fun x : ℝ ↦ 1 / (1 + x)) (C := (2 : ℝ)) hcont
    (fun y hy ↦ by
      have hd : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 y := by
        simpa only [zero_add] using (hasDerivAt_id' y).const_add (1 : ℝ)
      exact hd.log (by linarith [(hsub (Set.uIoo_subset_uIcc_self hy)).1]))
    fun y hy ↦ by
      have hypos : (1 / 2 : ℝ) ≤ 1 + y := by linarith [(hsub (Set.uIoo_subset_uIcc_self hy)).1]
      rw [abs_div, abs_one, abs_of_pos (by linarith), div_le_iff₀ (by linarith)]; linarith
  simpa only [add_zero, Real.log_one, sub_zero] using hres

/-- Second-order Taylor expansion of `(1 - c / t) ^ d` around `t = ∞`. -/
theorem one_sub_div_rpow_isBigO (c d : ℝ) :
    (fun t : ℝ ↦ (1 - c / t) ^ d - (1 - c * d / t)) =O[atTop] fun t : ℝ ↦ t ^ (-2 : ℝ) := by
  obtain ⟨C, _hC0, hC⟩ := exists_bound_one_sub_rpow_sub_linear d
  rw [Asymptotics.isBigO_iff]
  refine ⟨C * c ^ 2, ?_⟩
  have hev : ∀ᶠ t : ℝ in atTop, 1 ≤ t ∧ |c / t| ≤ 1 / 2 := by
    refine (eventually_ge_atTop (1 : ℝ)).and ?_
    filter_upwards [eventually_ge_atTop (2 * |c| + 1)] with t ht
    have ht0 : 0 < t := by linarith [abs_nonneg c]
    rw [abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
    linarith
  filter_upwards [hev] with t ⟨ht1, hct⟩
  have ht0 : 0 < t := by linarith
  have hct_le : -1 / 2 ≤ c / t ∧ c / t ≤ 1 / 2 := by
    have h := abs_le.mp hct
    exact ⟨by linarith [h.1], h.2⟩
  have hu : c / t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := hct_le
  have hbound := hC (c / t) hu
  have hmul : d * (c / t) = c * d / t := by ring
  have hpow : |(t : ℝ) ^ (-2 : ℝ)| = (t ^ 2)⁻¹ := by
    rw [abs_of_pos (Real.rpow_pos_of_pos ht0 (-2 : ℝ)), Real.rpow_neg ht0.le]
    norm_cast
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hpow]
  calc |(1 - c / t) ^ d - (1 - c * d / t)|
      = |(1 - c / t) ^ d - (1 - d * (c / t))| := by rw [hmul]
    _ ≤ C * (c / t) ^ 2 := hbound
    _ = C * c ^ 2 * (t ^ 2)⁻¹ := by ring

/-- Limit `Real.log t / t → 0` as `t → ∞`. -/
theorem tendsto_log_div_id : Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
  rw [Real.rpow_one]

/-- Limit `(Real.log t) ^ 2 / t → 0` as `t → ∞`. -/
theorem tendsto_log_sq_div_id : Tendsto (fun t : ℝ ↦ (Real.log t) ^ 2 / t) atTop (𝓝 0) := by
  refine (isLittleO_log_rpow_rpow_atTop (2 : ℝ) one_pos).tendsto_div_nhds_zero.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with _ _
  rw [Real.rpow_one, Real.rpow_two]

private lemma one_sub_rpow_abs_le {β v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 1 / 2) :
    |(1 - v) ^ β| ≤ max (1 : ℝ) ((1 / 2 : ℝ) ^ β) := by
  have hpos : 0 < 1 - v := by linarith
  rw [abs_of_pos (Real.rpow_pos_of_pos hpos β)]
  rcases le_total 0 β with hβ0 | hβ0
  · exact (Real.rpow_le_one hpos.le (by linarith) hβ0).trans (le_max_left _ _)
  · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) hβ0).trans (le_max_right _ _)

private lemma charEq_solve_eq {q β t x : ℝ} (hv : (x + 1) / t < 1)
    (hchar : 1 = (1 - 1 / t) ^ (-β) - q ^ x * (1 - q) * (1 - (x + 1) / t) ^ (-β)) :
    q ^ x * (1 - q) = ((1 - 1 / t) ^ (-β) - 1) * (1 - (x + 1) / t) ^ β := by
  have h1v_pos : 0 < 1 - (x + 1) / t := by linarith
  have heq : q ^ x * (1 - q) * (1 - (x + 1) / t) ^ (-β) = (1 - 1 / t) ^ (-β) - 1 := by linarith
  have hmul := congrArg (· * (1 - (x + 1) / t) ^ β) heq
  have hinv : (1 - (x + 1) / t) ^ (-β) * (1 - (x + 1) / t) ^ β = 1 := by
    rw [← Real.rpow_add h1v_pos, neg_add_cancel, Real.rpow_zero]
  rwa [mul_assoc, hinv, mul_one] at hmul

/-- Asymptotic expansion of any nonnegative solution `xT t = o(t)` of the characteristic equation,
establishing the `O((xT t + 1) / t ^ 2)` remainder bound. -/
theorem charEq_asymp_of_isLittleO {q β : ℝ} (hβ : 0 < β)
    {xT : ℝ → ℝ}
    (hx_small : (fun t ↦ xT t / t) =o[atTop] fun _ ↦ (1 : ℝ))
    (hx_nonneg : ∀ᶠ t in atTop, 0 ≤ xT t)
    (hchar : ∀ᶠ t in atTop,
      1 = (1 - 1 / t) ^ (-β) - q ^ (xT t) * (1 - q) * (1 - (xT t + 1) / t) ^ (-β)) :
    (fun t ↦ q ^ (xT t) * (1 - q) - β / t) =O[atTop] fun t ↦ (xT t + 1) / t ^ 2 := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_bound_one_sub_rpow_sub_linear (-β)
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_bound_one_sub_rpow_sub_linear β
  have h_tend : Tendsto (fun t : ℝ ↦ (xT t + 1) / t) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ xT t / t) atTop (𝓝 0) := by
      simpa only [div_one] using hx_small.tendsto_div_nhds_zero
    have h2 : Tendsto (fun t : ℝ ↦ (1 : ℝ) / t) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_inv_atTop_zero
    simpa only [add_div, zero_add] using h1.add h2
  have h_v : ∀ᶠ t : ℝ in atTop, (xT t + 1) / t ≤ 1 / 2 :=
    h_tend.eventually (ge_mem_nhds (by norm_num))
  let K₁ : ℝ := max (1 : ℝ) ((1 / 2 : ℝ) ^ β)
  have hK₁ : 0 ≤ K₁ := le_max_of_le_left zero_le_one
  rw [Asymptotics.isBigO_iff]
  refine ⟨C₁ * K₁ + β * (C₂ / 2 + β), ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), hx_nonneg, hchar, h_v] with t ht2 hx0 hc hv
  have ht0 : 0 < t := by linarith
  have hv0 : 0 ≤ (xT t + 1) / t := div_nonneg (by linarith) ht0.le
  have hsolve := charEq_solve_eq (by linarith) hc
  have hdiff : q ^ xT t * (1 - q) - β / t =
      ((1 - 1 / t) ^ (-β) - (1 - (-β) * (1 / t))) * (1 - (xT t + 1) / t) ^ β +
        (β / t) * ((1 - (xT t + 1) / t) ^ β - 1) := by rw [hsolve]; ring
  have hb1 := hC₁ (1 / t) ⟨by linarith [div_nonneg zero_le_one ht0.le],
    by rw [div_le_iff₀ ht0]; linarith⟩
  have hbpow : |(1 - (xT t + 1) / t) ^ β| ≤ K₁ := one_sub_rpow_abs_le hv0 hv
  have hb2 : |(1 - (xT t + 1) / t) ^ β - 1| ≤ (C₂ / 2 + β) * ((xT t + 1) / t) := by
    have h1 := hC₂ ((xT t + 1) / t) ⟨by linarith, hv⟩
    have htri := abs_sub_le ((1 - (xT t + 1) / t) ^ β) (1 - β * ((xT t + 1) / t)) 1
    have hsub1 : |(1 - β * ((xT t + 1) / t)) - 1| = β * ((xT t + 1) / t) := by
      rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (mul_nonneg hβ.le hv0)]
    have hsq : C₂ * ((xT t + 1) / t) ^ 2 ≤ (C₂ / 2) * ((xT t + 1) / t) := by
      nlinarith [mul_nonneg hC₂0 hv0]
    linarith
  have h1t_sq : (1 / t) ^ 2 ≤ (xT t + 1) / t ^ 2 := by
    rw [div_pow, one_pow, div_le_div_iff_of_pos_right (sq_pos_of_pos ht0)]
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (by linarith) (sq_nonneg t)), hdiff]
  calc |((1 - 1 / t) ^ (-β) - (1 - (-β) * (1 / t))) * (1 - (xT t + 1) / t) ^ β +
        (β / t) * ((1 - (xT t + 1) / t) ^ β - 1)|
      ≤ |(1 - 1 / t) ^ (-β) - (1 - (-β) * (1 / t))| * |(1 - (xT t + 1) / t) ^ β| +
          |β / t| * |(1 - (xT t + 1) / t) ^ β - 1| := (abs_add_le _ _).trans (by
            rw [abs_mul, abs_mul])
    _ ≤ (C₁ * (1 / t) ^ 2) * K₁ + (β / t) * ((C₂ / 2 + β) * ((xT t + 1) / t)) := by
          gcongr
          rw [abs_of_nonneg (div_nonneg hβ.le ht0.le)]
    _ ≤ C₁ * K₁ * ((xT t + 1) / t ^ 2) + β * (C₂ / 2 + β) * ((xT t + 1) / t ^ 2) := by
          have h1 : (C₁ * (1 / t) ^ 2) * K₁ ≤ C₁ * K₁ * ((xT t + 1) / t ^ 2) := by
            rw [mul_assoc, mul_comm ((1 / t) ^ 2) K₁, ← mul_assoc]
            exact mul_le_mul_of_nonneg_left h1t_sq (mul_nonneg hC₁0 hK₁)
          have h2 : (β / t) * ((C₂ / 2 + β) * ((xT t + 1) / t)) =
              β * (C₂ / 2 + β) * ((xT t + 1) / t ^ 2) := by ring
          linarith
    _ = (C₁ * K₁ + β * (C₂ / 2 + β)) * ((xT t + 1) / t ^ 2) := by ring

/-! ### Exact characteristic-equation root and sharp asymptotics -/

/-- Exact root of the characteristic equation selected inside `[0, t / 2]` whenever a root exists
there, and `0` otherwise. -/
noncomputable def exactCharEqTrap (q β t : ℝ) : ℝ := by
  classical
  exact if h : ∃ x ∈ Set.Icc (0 : ℝ) (t / 2),
      1 = (1 - 1 / t) ^ (-β) - q ^ x * (1 - q) * (1 - (x + 1) / t) ^ (-β)
    then Classical.choose h
    else 0

private lemma one_add_div_le_one_sub_inv_rpow {β t : ℝ} (hβ : 0 ≤ β) (ht : 1 < t) :
    1 + β / t ≤ (1 - 1 / t) ^ (-β) := by
  have ht0 : 0 < t := by linarith
  have h1t : 0 < 1 - 1 / t := by rw [sub_pos, div_lt_one ht0]; exact ht
  have hlog : Real.log (1 - 1 / t) ≤ -1 / t := by
    have h := Real.log_le_sub_one_of_pos h1t
    linarith [show -1 / t = 1 - 1 / t - 1 by ring]
  have hexp_arg : β / t ≤ -β * Real.log (1 - 1 / t) := by
    rw [show β / t = -β * (-1 / t) by ring]
    exact mul_le_mul_of_nonpos_left hlog (by linarith)
  rw [Real.rpow_def_of_pos h1t, mul_comm _ (-β), add_comm (1 : ℝ) (β / t)]
  exact (Real.add_one_le_exp (β / t)).trans (Real.exp_le_exp.mpr hexp_arg)

private lemma exactCharEqTrap_exists {q β : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β) :
    ∀ᶠ t : ℝ in atTop, ∃ x ∈ Set.Icc (0 : ℝ) (t / 2),
      1 = (1 - 1 / t) ^ (-β) - q ^ x * (1 - q) * (1 - (x + 1) / t) ^ (-β) := by
  have hlim0 : Tendsto (fun t : ℝ ↦ q * (1 - 1 / t) ^ (-β)) atTop (𝓝 q) := by
    have ht1 : Tendsto (fun t : ℝ ↦ 1 - 1 / t) atTop (𝓝 (1 : ℝ)) := by
      simpa only [sub_zero, one_div] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero
    have hpow : Tendsto (fun t : ℝ ↦ (1 - 1 / t) ^ (-β)) atTop (𝓝 (1 : ℝ)) := by
      simpa only [Real.one_rpow] using ht1.rpow_const (Or.inl one_ne_zero)
    simpa only [mul_one] using (tendsto_const_nhds (x := q)).mul hpow
  have hb_pos : 0 < -(1 / 2 : ℝ) * Real.log q := by nlinarith [Real.log_neg hq0 hq1]
  have hlim_exp : Tendsto (fun t : ℝ ↦ t * q ^ (t / 2)) atTop (𝓝 0) := by
    refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 _ hb_pos).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
    rw [Real.rpow_one, Real.rpow_def_of_pos hq0]
    congr 2; ring
  have hev_exp : ∀ᶠ t : ℝ in atTop, t * q ^ (t / 2) * (1 - q) * (1 / 4 : ℝ) ^ (-β) ≤ β := by
    have hprod : Tendsto (fun t : ℝ ↦ t * q ^ (t / 2) * ((1 - q) * (1 / 4 : ℝ) ^ (-β)))
        atTop (𝓝 0) := by
      simpa only [zero_mul] using hlim_exp.mul_const ((1 - q) * (1 / 4 : ℝ) ^ (-β))
    refine (hprod.eventually (ge_mem_nhds hβ)).mono fun _ ht ↦ by linarith
  filter_upwards [eventually_ge_atTop (4 : ℝ), hlim0.eventually (ge_mem_nhds hq1), hev_exp] with
      t ht4 h0 h2
  let f : ℝ → ℝ := fun x ↦ (1 - 1 / t) ^ (-β) - q ^ x * (1 - q) * (1 - (x + 1) / t) ^ (-β)
  have ht0 : 0 < t := by linarith
  have hcont : ContinuousOn f (Set.Icc (0 : ℝ) (t / 2)) := by
    refine ContinuousOn.sub continuousOn_const
      (((continuous_const.rpow continuous_id fun _ ↦ Or.inl hq0.ne').continuousOn.mul
        continuousOn_const).mul (ContinuousOn.rpow_const (by fun_prop) fun x hx ↦ Or.inl ?_))
    have hle : (x + 1) / t ≤ (t / 2 + 1) / t :=
      div_le_div_of_nonneg_right (by linarith [hx.2]) ht0.le
    have hlt1 : (t / 2 + 1) / t < 1 := (div_lt_one ht0).mpr (by linarith)
    linarith
  have hf0 : f 0 ≤ 1 := by
    dsimp only [f]
    rw [Real.rpow_zero, one_mul, zero_add]
    linarith [show (1 - 1 / t) ^ (-β) - (1 - q) * (1 - 1 / t) ^ (-β) =
      q * (1 - 1 / t) ^ (-β) by ring]
  have hf2 : 1 ≤ f (t / 2) := by
    dsimp only [f]
    have hfrac_le : (t / 2 + 1) / t ≤ 3 / 4 := (div_le_iff₀ ht0).mpr (by linarith)
    have hpow_le : (1 - (t / 2 + 1) / t) ^ (-β) ≤ (1 / 4 : ℝ) ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by linarith)
    have hprod_le : q ^ (t / 2) * (1 - q) * (1 - (t / 2 + 1) / t) ^ (-β) ≤ β / t :=
      (mul_le_mul_of_nonneg_left hpow_le
        (mul_nonneg (Real.rpow_nonneg hq0.le _) (sub_pos.mpr hq1).le)).trans
        ((le_div_iff₀ ht0).mpr (by linarith))
    linarith [one_add_div_le_one_sub_inv_rpow hβ.le (by linarith : 1 < t)]
  obtain ⟨x, hxmem, hfx⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ t / 2) hcont ⟨hf0, hf2⟩
  exact ⟨x, hxmem, hfx.symm⟩

/-- Eventually as `t → ∞`, `exactCharEqTrap q β t` lies in `[0, t / 2]`. -/
theorem exactCharEqTrap_mem {q β : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β) :
    ∀ᶠ t : ℝ in atTop, exactCharEqTrap q β t ∈ Set.Icc (0 : ℝ) (t / 2) := by
  classical
  filter_upwards [exactCharEqTrap_exists hq0 hq1 hβ] with t ht
  dsimp only [exactCharEqTrap]
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact (h ht).elim

/-- Eventually as `t → ∞`, `exactCharEqTrap q β t` satisfies the characteristic equation. -/
theorem exactCharEqTrap_spec {q β : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β) :
    ∀ᶠ t : ℝ in atTop,
      1 = (1 - 1 / t) ^ (-β) - q ^ (exactCharEqTrap q β t) * (1 - q) *
        (1 - (exactCharEqTrap q β t + 1) / t) ^ (-β) := by
  classical
  filter_upwards [exactCharEqTrap_exists hq0 hq1 hβ] with t ht
  dsimp only [exactCharEqTrap]
  split_ifs with h
  · exact (Classical.choose_spec h).2
  · exact (h ht).elim

/-- Eventually as `t → ∞`, `exactCharEqTrap q β t` stays within a bounded additive constant of
`(1 / log (1 / q)) * log t`, and hence is `O(log t)`. -/
theorem exactCharEqTrap_isBigO_log {q β : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β) :
    exactCharEqTrap q β =O[atTop] Real.log := by
  have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1
  have hneg_pos : 0 < -Real.log q := by linarith
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hden_pos : 0 < (1 - q) * (1 / 4 : ℝ) ^ (-β) :=
    mul_pos h1q (Real.rpow_pos_of_pos (by norm_num) _)
  let K : ℝ := (|Real.log (β / ((1 - q) * (1 / 4 : ℝ) ^ (-β)))| + 1) / (-Real.log q)
  have hK0 : 0 ≤ K := div_nonneg (by positivity) hneg_pos.le
  rw [Asymptotics.isBigO_iff]
  refine ⟨1 / (-Real.log q) + K, ?_⟩
  filter_upwards [eventually_ge_atTop (max 4 (Real.exp 1)), exactCharEqTrap_mem hq0 hq1 hβ,
    exactCharEqTrap_spec hq0 hq1 hβ] with t ht hxmem hchar
  have ht4 : 4 ≤ t := le_trans (le_max_left _ _) ht
  have ht0 : 0 < t := by linarith
  have hlogt : 1 ≤ Real.log t := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (le_trans (le_max_right _ _) ht)
  have hfrac_le : (exactCharEqTrap q β t + 1) / t ≤ 3 / 4 :=
    (div_le_iff₀ ht0).mpr (by linarith [hxmem.2])
  have hpow_hi : (1 - (exactCharEqTrap q β t + 1) / t) ^ (-β) ≤ (1 / 4 : ℝ) ^ (-β) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by linarith)
  have hprod_eq : q ^ exactCharEqTrap q β t * (1 - q) *
      (1 - (exactCharEqTrap q β t + 1) / t) ^ (-β) = (1 - 1 / t) ^ (-β) - 1 := by linarith
  have hlo : β / ((1 - q) * (1 / 4 : ℝ) ^ (-β) * t) ≤ q ^ exactCharEqTrap q β t := by
    have h1 : (1 - 1 / t) ^ (-β) - 1 ≤
        q ^ exactCharEqTrap q β t * (1 - q) * (1 / 4 : ℝ) ^ (-β) := by
      rw [← hprod_eq]
      exact mul_le_mul_of_nonneg_left hpow_hi (mul_nonneg (Real.rpow_nonneg hq0.le _) h1q.le)
    have hlow := one_add_div_le_one_sub_inv_rpow hβ.le (by linarith : 1 < t)
    rw [div_le_iff₀ (mul_pos hden_pos ht0)]
    nlinarith [show β ≤ ((1 - 1 / t) ^ (-β) - 1) * t by rw [← div_le_iff₀ ht0]; linarith]
  have hlog_lo := Real.log_le_log (div_pos hβ (mul_pos hden_pos ht0)) hlo
  rw [Real.log_rpow hq0, div_mul_eq_div_div,
    Real.log_div (div_pos hβ hden_pos).ne' ht0.ne'] at hlog_lo
  have hx_ub : exactCharEqTrap q β t ≤
      (Real.log t - Real.log (β / ((1 - q) * (1 / 4 : ℝ) ^ (-β)))) / (-Real.log q) :=
    (le_div_iff₀ hneg_pos).mpr (by linarith)
  have h1 : -Real.log (β / ((1 - q) * (1 / 4 : ℝ) ^ (-β))) / (-Real.log q) ≤ K :=
    div_le_div_of_nonneg_right
      (by linarith [neg_le_abs (Real.log (β / ((1 - q) * (1 / 4 : ℝ) ^ (-β))))]) hneg_pos.le
  rw [sub_div] at hx_ub
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hxmem.1, abs_of_nonneg (by linarith)]
  calc exactCharEqTrap q β t
      ≤ Real.log t / (-Real.log q) -
          Real.log (β / ((1 - q) * (1 / 4 : ℝ) ^ (-β))) / (-Real.log q) := hx_ub
    _ = (1 / (-Real.log q)) * Real.log t +
          (-Real.log (β / ((1 - q) * (1 / 4 : ℝ) ^ (-β)))) / (-Real.log q) := by ring
    _ ≤ (1 / (-Real.log q)) * Real.log t + K * 1 := by linarith
    _ ≤ (1 / (-Real.log q)) * Real.log t + K * Real.log t := by gcongr
    _ = (1 / (-Real.log q) + K) * Real.log t := by ring

/-- Difference between the exact characteristic-equation root and the logarithmic profile
`hodTrapProfile (hodCritCoeff q) b₀ t` is `O(log t / t)`. -/
theorem exactCharEqTrap_sub_profile_isBigO {q β : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β) :
    (fun t ↦ exactCharEqTrap q β t -
      hodTrapProfile (hodCritCoeff q) (Real.log (β / (1 - q)) / Real.log q) t) =O[atTop]
      fun t ↦ Real.log t / t := by
  have hlog_big := exactCharEqTrap_isBigO_log hq0 hq1 hβ
  have hx_small : (fun t ↦ exactCharEqTrap q β t / t) =o[atTop] fun _ ↦ (1 : ℝ) := by
    have hdiv : (fun t ↦ exactCharEqTrap q β t / t) =O[atTop] fun t ↦ Real.log t / t := by
      simpa only [div_eq_mul_inv] using hlog_big.mul (Asymptotics.isBigO_refl (fun t : ℝ ↦ t⁻¹) _)
    exact Asymptotics.isLittleO_of_tendsto (fun _ h ↦ (one_ne_zero h).elim) (by
      simpa only [div_one] using hdiv.trans_tendsto tendsto_log_div_id)
  have hchar_asymp := charEq_asymp_of_isLittleO hβ hx_small
    ((exactCharEqTrap_mem hq0 hq1 hβ).mono fun _ h ↦ h.1) (exactCharEqTrap_spec hq0 hq1 hβ)
  have hnum_O : (fun t ↦ exactCharEqTrap q β t + 1) =O[atTop] Real.log := by
    refine hlog_big.add (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩)
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with t ht
    have hlogt : 1 ≤ Real.log t := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) ht
    rw [Real.norm_eq_abs, abs_one, one_mul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact hlogt
  have hrem_O : (fun t ↦ q ^ exactCharEqTrap q β t * (1 - q) - β / t) =O[atTop]
      fun t ↦ Real.log t / t ^ 2 := by
    simpa only [div_eq_mul_inv] using
      hchar_asymp.trans (hnum_O.mul (Asymptotics.isBigO_refl (fun t : ℝ ↦ (t ^ 2)⁻¹) _))
  have hrat_O : (fun t ↦ (q ^ exactCharEqTrap q β t * (1 - q) - β / t) / (β / t)) =O[atTop]
      fun t ↦ Real.log t / t := by
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hrem_O
    rw [Asymptotics.isBigO_iff]
    refine ⟨C * β⁻¹, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ), hC] with t ht hCt
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hCt ⊢
    have heq1 : |(q ^ exactCharEqTrap q β t * (1 - q) - β / t) / (β / t)| =
        |q ^ exactCharEqTrap q β t * (1 - q) - β / t| * (t * β⁻¹) := by
      rw [abs_div, abs_of_pos (div_pos hβ ht), div_div_eq_mul_div, div_eq_mul_inv]
      ring
    have heq2 : C * |Real.log t / t ^ 2| * (t * β⁻¹) = C * β⁻¹ * |Real.log t / t| := by
      rw [abs_div, abs_div, abs_of_pos (sq_pos_of_pos ht), abs_of_pos ht]
      field_simp [ht.ne']
    rw [heq1, ← heq2]
    exact mul_le_mul_of_nonneg_right hCt (by positivity)
  have hrat_small : ∀ᶠ t : ℝ in atTop,
      |(q ^ exactCharEqTrap q β t * (1 - q) - β / t) / (β / t)| ≤ 1 / 2 := by
    filter_upwards [(hrat_O.trans_tendsto tendsto_log_div_id).eventually
      (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))] with t ht
    rw [Real.dist_eq, sub_zero] at ht
    exact ht.le
  let b₀ := Real.log (β / (1 - q)) / Real.log q
  have hlogq_ne : Real.log q ≠ 0 := (Real.log_neg hq0 hq1).ne
  have hdiff_O : (fun t ↦ (exactCharEqTrap q β t - hodTrapProfile (hodCritCoeff q) b₀ t) *
      Real.log q) =O[atTop] fun t ↦ Real.log t / t := by
    refine Asymptotics.IsBigO.trans (Asymptotics.isBigO_iff.mpr ⟨2, ?_⟩) hrat_O
    filter_upwards [eventually_gt_atTop (0 : ℝ), hrat_small] with t ht hsm
    let u := (q ^ exactCharEqTrap q β t * (1 - q) - β / t) / (β / t)
    have hu_mem : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
      have h := abs_le.mp hsm
      exact ⟨by dsimp only [u]; linarith [h.1], by dsimp only [u]; exact h.2⟩
    have h1u : 1 + u = q ^ (exactCharEqTrap q β t - hodTrapProfile (hodCritCoeff q) b₀ t) := by
      have h1q : 0 < 1 - q := sub_pos.mpr hq1
      dsimp only [u, b₀]
      rw [Real.rpow_sub hq0, one_add_div (div_pos hβ ht).ne', add_sub_cancel,
        ← hodTrapProfile_rpow_eq hq0 hq1 hβ ht]
      field_simp [h1q.ne']
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ← Real.log_rpow hq0, ← h1u]
    exact abs_log_one_add_le hu_mem
  have hscale : (fun t ↦ exactCharEqTrap q β t - hodTrapProfile (hodCritCoeff q) b₀ t) =
      fun t ↦ (Real.log q)⁻¹ * ((exactCharEqTrap q β t - hodTrapProfile (hodCritCoeff q) b₀ t) *
        Real.log q) := by ext t; field_simp [hlogq_ne]
  rw [hscale]
  exact hdiff_O.const_mul_left _

/-- Sharp two-term asymptotic expansion of `q ^ exactCharEqTrap q β t * (1 - q)`, showing the
exact leading correction `-(β ^ 2 / log (1 / q)) * (log t / t ^ 2)`. -/
theorem exactCharEqTrap_asymp {q β : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β) :
    (fun t ↦ q ^ exactCharEqTrap q β t * (1 - q) -
      (β / t - (β ^ 2 / Real.log (1 / q)) * (Real.log t / t ^ 2))) =O[atTop]
      fun t : ℝ ↦ t ^ (-2 : ℝ) := by
  obtain ⟨C₁, _hC₁0, hC₁⟩ := exists_bound_one_sub_rpow_sub_linear (-β)
  obtain ⟨C₂, _hC₂0, hC₂⟩ := exists_bound_one_sub_rpow_sub_linear β
  let b₀ := Real.log (β / (1 - q)) / Real.log q
  have hsub_bd : ∀ᶠ t : ℝ in atTop,
      |exactCharEqTrap q β t + 1 - hodCritCoeff q * Real.log t| ≤ |b₀| + 2 := by
    have htend := (exactCharEqTrap_sub_profile_isBigO hq0 hq1 hβ).trans_tendsto tendsto_log_div_id
    filter_upwards [htend.eventually (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with t ht
    rw [Real.dist_eq, sub_zero] at ht
    have heq : exactCharEqTrap q β t + 1 - hodCritCoeff q * Real.log t =
        (exactCharEqTrap q β t - hodTrapProfile (hodCritCoeff q) b₀ t) + (b₀ + 1) := by
      rw [hodTrapProfile_def]; ring
    rw [heq]
    linarith [abs_add_le (exactCharEqTrap q β t - hodTrapProfile (hodCritCoeff q) b₀ t) (b₀ + 1),
      abs_add_le b₀ (1 : ℝ), (abs_one : |(1 : ℝ)| = 1)]
  let C₃ := hodCritCoeff q + |b₀| + 2
  have hC₃ : 0 ≤ C₃ := by dsimp only [C₃]; linarith [(hodCritCoeff_pos hq0 hq1).le, abs_nonneg b₀]
  have hx_bd_log : ∀ᶠ t : ℝ in atTop, |exactCharEqTrap q β t + 1| ≤ C₃ * Real.log t := by
    filter_upwards [eventually_ge_atTop (Real.exp 1), hsub_bd] with t ht hbd
    have hlogt : 1 ≤ Real.log t := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) ht
    have htri := abs_add_le (exactCharEqTrap q β t + 1 - hodCritCoeff q * Real.log t)
      (hodCritCoeff q * Real.log t)
    rw [sub_add_cancel, abs_of_nonneg (mul_nonneg (hodCritCoeff_pos hq0 hq1).le
      (by linarith))] at htri
    nlinarith [abs_nonneg b₀]
  have hlog2_bd : ∀ᶠ t : ℝ in atTop, (Real.log t) ^ 2 / t ≤ 1 :=
    tendsto_log_sq_div_id.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hv_small : ∀ᶠ t : ℝ in atTop, (exactCharEqTrap q β t + 1) / t ≤ 1 / 2 := by
    have hdiv : (fun t : ℝ ↦ (exactCharEqTrap q β t + 1) / t) =O[atTop] fun t ↦ Real.log t / t := by
      refine Asymptotics.isBigO_iff.mpr ⟨C₃, ?_⟩
      filter_upwards [eventually_ge_atTop (Real.exp 1), hx_bd_log] with t ht hbd
      have ht0 : 0 < t := lt_of_lt_of_le (Real.exp_pos 1) ht
      have hlogt : 1 ≤ Real.log t := by
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) ht
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos ht0,
        abs_of_nonneg (div_nonneg (by linarith) ht0.le), ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hbd ht0.le
    exact (hdiv.trans_tendsto tendsto_log_div_id).eventually (ge_mem_nhds (by norm_num))
  let K₁ : ℝ := max (1 : ℝ) ((1 / 2 : ℝ) ^ β)
  rw [Asymptotics.isBigO_iff]
  refine ⟨C₁ * K₁ + β * C₂ * C₃ ^ 2 + β ^ 2 * (|b₀| + 2), ?_⟩
  filter_upwards [eventually_ge_atTop (max 2 (Real.exp 1)), exactCharEqTrap_mem hq0 hq1 hβ,
    exactCharEqTrap_spec hq0 hq1 hβ, hv_small, hsub_bd, hx_bd_log, hlog2_bd] with
      t ht hxmem hchar hv hbd1 hbdlog hlog2
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht
  have ht0 : 0 < t := by linarith
  have hfrac0 : 0 ≤ (exactCharEqTrap q β t + 1) / t := div_nonneg (by linarith [hxmem.1]) ht0.le
  have hsolve := charEq_solve_eq (by linarith) hchar
  have hdiff : q ^ exactCharEqTrap q β t * (1 - q) -
      (β / t - (β ^ 2 / Real.log (1 / q)) * (Real.log t / t ^ 2)) =
      ((1 - 1 / t) ^ (-β) - (1 - (-β) * (1 / t))) * (1 - (exactCharEqTrap q β t + 1) / t) ^ β +
        (β / t) * ((1 - (exactCharEqTrap q β t + 1) / t) ^ β -
          (1 - β * ((exactCharEqTrap q β t + 1) / t))) -
        (β ^ 2 / t ^ 2) * (exactCharEqTrap q β t + 1 - hodCritCoeff q * Real.log t) := by
    rw [hsolve,
      show β ^ 2 / Real.log (1 / q) = β ^ 2 * hodCritCoeff q by rw [hodCritCoeff_def]; ring]
    ring
  have hb1 := hC₁ (1 / t) ⟨by linarith [div_nonneg zero_le_one ht0.le],
    by rw [div_le_iff₀ ht0]; linarith⟩
  have hbpow : |(1 - (exactCharEqTrap q β t + 1) / t) ^ β| ≤ K₁ :=
    one_sub_rpow_abs_le hfrac0 hv
  have hb2 := hC₂ ((exactCharEqTrap q β t + 1) / t) ⟨by linarith, hv⟩
  have hsq_bd : ((exactCharEqTrap q β t + 1) / t) ^ 2 ≤ C₃ ^ 2 * ((Real.log t) ^ 2 / t ^ 2) := by
    have h1 : |(exactCharEqTrap q β t + 1) / t| ≤ C₃ * Real.log t / t := by
      rw [abs_div, abs_of_pos ht0]; exact div_le_div_of_nonneg_right hbdlog ht0.le
    have hlogt : 1 ≤ Real.log t := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (le_trans (le_max_right _ _) ht)
    have hlog0 : 0 ≤ C₃ * Real.log t / t := div_nonneg (mul_nonneg hC₃ (by linarith)) ht0.le
    rw [← sq_abs ((exactCharEqTrap q β t + 1) / t)]
    exact (sq_le_sq' (by linarith [abs_nonneg ((exactCharEqTrap q β t + 1) / t)]) h1).trans_eq
      (by ring)
  have hterm2_bd : (β / t) * (C₂ * ((exactCharEqTrap q β t + 1) / t) ^ 2) ≤
      (β * C₂ * C₃ ^ 2) * (t ^ 2)⁻¹ := by
    have hlog3 : (Real.log t) ^ 2 / t ^ 3 ≤ (t ^ 2)⁻¹ :=
      (show (Real.log t) ^ 2 / t ^ 3 = ((Real.log t) ^ 2 / t) * (t ^ 2)⁻¹ by ring) ▸
        mul_le_of_le_one_left (inv_nonneg.mpr (sq_nonneg t)) hlog2
    calc (β / t) * (C₂ * ((exactCharEqTrap q β t + 1) / t) ^ 2)
        ≤ (β / t) * (C₂ * (C₃ ^ 2 * ((Real.log t) ^ 2 / t ^ 2))) := by gcongr
      _ = (β * C₂ * C₃ ^ 2) * ((Real.log t) ^ 2 / t ^ 3) := by ring
      _ ≤ (β * C₂ * C₃ ^ 2) * (t ^ 2)⁻¹ := by gcongr
  have hpow_rhs : |(t : ℝ) ^ (-2 : ℝ)| = (t ^ 2)⁻¹ := by
    rw [abs_of_pos (Real.rpow_pos_of_pos ht0 (-2 : ℝ)), Real.rpow_neg ht0.le]; norm_cast
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hpow_rhs, hdiff]
  refine ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (by rw [abs_mul, abs_mul]))
    (le_of_eq (abs_mul _ _)))).trans ?_
  have hbd_sum : |(1 - 1 / t) ^ (-β) - (1 - (-β) * (1 / t))| *
        |(1 - (exactCharEqTrap q β t + 1) / t) ^ β| +
        |β / t| * |(1 - (exactCharEqTrap q β t + 1) / t) ^ β -
          (1 - β * ((exactCharEqTrap q β t + 1) / t))| +
        |β ^ 2 / t ^ 2| * |exactCharEqTrap q β t + 1 - hodCritCoeff q * Real.log t| ≤
      (C₁ * K₁ + β * C₂ * C₃ ^ 2 + β ^ 2 * (|b₀| + 2)) * (t ^ 2)⁻¹ := by
    calc _ ≤ (C₁ * (1 / t) ^ 2) * K₁ + (β / t) * (C₂ * ((exactCharEqTrap q β t + 1) / t) ^ 2) +
            (β ^ 2 / t ^ 2) * (|b₀| + 2) := by
          gcongr
          · rw [abs_of_nonneg (div_nonneg hβ.le ht0.le)]
          · rw [abs_of_nonneg (div_nonneg (sq_nonneg β) (sq_nonneg t))]
      _ ≤ (C₁ * K₁ + β * C₂ * C₃ ^ 2 + β ^ 2 * (|b₀| + 2)) * (t ^ 2)⁻¹ := by
          linarith [show (C₁ * (1 / t) ^ 2) * K₁ = C₁ * K₁ * (t ^ 2)⁻¹ by ring, hterm2_bd,
            show (β ^ 2 / t ^ 2) * (|b₀| + 2) = (β ^ 2 * (|b₀| + 2)) * (t ^ 2)⁻¹ by ring]
  exact hbd_sum

/-- Refutation of the `O(t ^ (-2))` remainder claim for the exact characteristic equation root
`exactCharEqTrap q β`: the subleading `-(β ^ 2 / log (1 / q)) * (log t / t ^ 2)` term prevents
`q ^ exactCharEqTrap q β t - β / ((1 - q) * t)` from being `O(t ^ (-2))`. -/
theorem exactCharEqTrap_sub_not_isBigO {q β : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β) :
    ¬ ((fun t ↦ q ^ exactCharEqTrap q β t - β / ((1 - q) * t)) =O[atTop]
      fun t : ℝ ↦ t ^ (-2 : ℝ)) := by
  intro hO
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hO1 : (fun t ↦ q ^ exactCharEqTrap q β t * (1 - q) - β / t) =O[atTop]
      fun t : ℝ ↦ t ^ (-2 : ℝ) := by
    have heq : (fun t ↦ q ^ exactCharEqTrap q β t * (1 - q) - β / t) =
        fun t ↦ (1 - q) * (q ^ exactCharEqTrap q β t - β / ((1 - q) * t)) := by
      ext t; field_simp [h1q.ne']
    rw [heq]
    exact hO.const_mul_left _
  have hO2 := hO1.sub (exactCharEqTrap_asymp hq0 hq1 hβ)
  have heq2 : (fun t ↦ (q ^ exactCharEqTrap q β t * (1 - q) - β / t) -
      (q ^ exactCharEqTrap q β t * (1 - q) -
        (β / t - (β ^ 2 / Real.log (1 / q)) * (Real.log t / t ^ 2)))) =
      fun t ↦ -(β ^ 2 / Real.log (1 / q)) * (Real.log t / t ^ 2) := by ext t; ring
  rw [heq2, Asymptotics.isBigO_iff] at hO2
  obtain ⟨C, hC⟩ := hO2
  have hc_pos : 0 < β ^ 2 / Real.log (1 / q) :=
    div_pos (sq_pos_of_pos hβ) (Real.log_pos ((one_lt_div hq0).mpr hq1))
  have hlog_bd : ∀ᶠ t : ℝ in atTop, Real.log t ≤ C / (β ^ 2 / Real.log (1 / q)) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), hC] with t ht1 hCt
    have ht0 : 0 < t := by linarith
    have hpow : |(t : ℝ) ^ (-2 : ℝ)| = (t ^ 2)⁻¹ := by
      rw [abs_of_pos (Real.rpow_pos_of_pos ht0 (-2 : ℝ)), Real.rpow_neg ht0.le]; norm_cast
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hpow, abs_mul, abs_neg,
      abs_of_pos hc_pos, abs_div, abs_of_pos (Real.log_pos ht1), abs_of_pos (sq_pos_of_pos ht0)]
      at hCt
    have hmul : (β ^ 2 / Real.log (1 / q)) * Real.log t * (t ^ 2)⁻¹ ≤ C * (t ^ 2)⁻¹ := by
      linarith [show (β ^ 2 / Real.log (1 / q)) * (Real.log t / t ^ 2) =
        (β ^ 2 / Real.log (1 / q)) * Real.log t * (t ^ 2)⁻¹ by ring]
    exact (le_div_iff₀' hc_pos).mpr
      (le_of_mul_le_mul_right hmul (inv_pos.mpr (sq_pos_of_pos ht0)))
  have hgt := Real.tendsto_log_atTop.eventually_gt_atTop (C / (β ^ 2 / Real.log (1 / q)))
  obtain ⟨t, ht1, ht2⟩ := (hlog_bd.and hgt).exists
  linarith

end Papers.arxiv_2503_08171
