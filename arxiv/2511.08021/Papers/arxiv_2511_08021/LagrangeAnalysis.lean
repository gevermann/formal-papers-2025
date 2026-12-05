module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josselin Garnier, Laurent Mertz, "A control
   variate method based on polynomial approximation of Brownian path", arXiv:2511.08021,
   https://arxiv.org/abs/2511.08021v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Lagrange Critical-Point Analysis for Control Variate Optimization

This module formalizes Appendix B.1 (`app:lag1`) of Garnier and Mertz (`arXiv:2511.08021v1`),
computing exact partial derivatives of the reduced constrained objectives $\mathcal{H}(h, h', M')$
and $\mathcal{H}_0(h, h', M')$ on the admissible domain $h, h', M' > 0$, $M' < \mathcal{C} h'$,
and proving unique first-order criticality at $(h_*, h'_*, M'_*)$.

## Main declarations

- `cvReducedObjective`, `cvReducedLeadObjective`
- `hasDerivAt_cvReducedObjective_h`, `hasDerivAt_cvReducedObjective_Mp`,
  `hasDerivAt_cvReducedObjective_hp`
- `cvLagCritH`, `cvLagCritHp`, `cvLagCritMp`, `cvLagCrit_admissible`
- `cvReducedLeadObjective_critical_iff`

## Source correspondence

- Appendix B.1 (`app:lag1`, lines 1846--1860): reduced objective derivatives and critical-point
  uniqueness theorem.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_08021

/-- Unconstrained reduced objective $\mathcal{H}(h, h', M')$ from Appendix `app:lag1`. -/
noncomputable def cvReducedObjective (α β γ C h h' M' : ℝ) : ℝ :=
  h' ^ (2 * α) + h' / (C * h * h' - M' * h) + (h ^ (2 * γ) + h' ^ (2 * β)) / M'

/-- Leading-order unconstrained reduced objective $\mathcal{H}_0(h, h', M')$ from Appendix
`app:lag1`. -/
noncomputable def cvReducedLeadObjective (α γ C h h' M' : ℝ) : ℝ :=
  h' ^ (2 * α) + h' / (C * h * h' - M' * h) + h ^ (2 * γ) / M'

/-- Exact $h$-partial derivative of `cvReducedObjective` for $h > 0$. -/
theorem hasDerivAt_cvReducedObjective_h {α β γ C h h' M' : ℝ} (hh : 0 < h) :
    HasDerivAt (fun x ↦ cvReducedObjective α β γ C x h' M')
      (-(h' / (C * h' - M')) * h⁻¹ ^ 2 + 2 * γ * h ^ (2 * γ - 1) / M') h := by
  have h_eq : (fun x ↦ cvReducedObjective α β γ C x h' M') = fun x ↦
      h' ^ (2 * α) + ((h' / (C * h' - M')) * x⁻¹ + (M'⁻¹ * x ^ (2 * γ) + h' ^ (2 * β) / M')) := by
    ext x; simp only [cvReducedObjective]
    rw [show C * x * h' - M' * x = (C * h' - M') * x by ring, div_mul_eq_div_div,
      div_eq_mul_inv (h' / (C * h' - M')) x, add_div]
    ring
  rw [h_eq]
  have hd_inv : HasDerivAt (fun x ↦ (h' / (C * h' - M')) * x⁻¹)
      (-(h' / (C * h' - M')) * h⁻¹ ^ 2) h := by
    convert (hasDerivAt_inv hh.ne').const_mul (h' / (C * h' - M')) using 1; ring
  have hd_pow : HasDerivAt (fun x ↦ M'⁻¹ * x ^ (2 * γ) + h' ^ (2 * β) / M')
      (2 * γ * h ^ (2 * γ - 1) / M') h := by
    convert ((Real.hasDerivAt_rpow_const (p := 2 * γ) (Or.inl hh.ne')).const_mul M'⁻¹).add_const
      (h' ^ (2 * β) / M') using 1; ring
  convert (hd_inv.add hd_pow).const_add (h' ^ (2 * α)) using 1

/-- Exact $M'$-partial derivative of `cvReducedObjective` on the admissible domain. -/
theorem hasDerivAt_cvReducedObjective_Mp {α β γ C h h' M' : ℝ}
    (hh : h ≠ 0) (hM' : M' ≠ 0) (hM'_lt : M' < C * h') :
    HasDerivAt (fun z ↦ cvReducedObjective α β γ C h h' z)
      (h' / (h * (C * h' - M') ^ 2) - (h ^ (2 * γ) + h' ^ (2 * β)) / M' ^ 2) M' := by
  have hden : C * h' - M' ≠ 0 := sub_ne_zero.mpr hM'_lt.ne'
  have h_eq : (fun z ↦ cvReducedObjective α β γ C h h' z) = fun z ↦
      h' ^ (2 * α) + ((h' / h) * (C * h' - z)⁻¹ + (h ^ (2 * γ) + h' ^ (2 * β)) * z⁻¹) := by
    ext z; simp only [cvReducedObjective]
    rw [show C * h * h' - z * h = h * (C * h' - z) by ring, div_mul_eq_div_div,
      div_eq_mul_inv _ (C * h' - z), div_eq_mul_inv _ z]
    ring
  rw [h_eq]
  have hd1 : HasDerivAt (fun z : ℝ ↦ C * h' - z) (-1) M' := by
    simpa [sub_eq_add_neg] using (hasDerivAt_id M').neg.const_add (C * h')
  have hd_mid : HasDerivAt (fun z ↦ (h' / h) * (C * h' - z)⁻¹)
      (h' / (h * (C * h' - M') ^ 2)) M' := by
    convert (hd1.inv hden).const_mul (h' / h) using 1; field_simp [hh, hden]
  have hd_end : HasDerivAt (fun z ↦ (h ^ (2 * γ) + h' ^ (2 * β)) * z⁻¹)
      (-((h ^ (2 * γ) + h' ^ (2 * β)) / M' ^ 2)) M' := by
    convert (hasDerivAt_inv hM').const_mul (h ^ (2 * γ) + h' ^ (2 * β)) using 1
    field_simp [hM']
  convert (hd_mid.add hd_end).const_add (h' ^ (2 * α)) using 1

/-- Exact $h'$-partial derivative of `cvReducedObjective` on the admissible domain. -/
theorem hasDerivAt_cvReducedObjective_hp {α β γ C h h' M' : ℝ}
    (hh : h ≠ 0) (hh' : 0 < h') (hM'_lt : M' < C * h') :
    HasDerivAt (fun y ↦ cvReducedObjective α β γ C h y M')
      (2 * α * h' ^ (2 * α - 1) - M' / (h * (C * h' - M') ^ 2) +
        2 * β * h' ^ (2 * β - 1) / M') h' := by
  have hden : C * h' - M' ≠ 0 := sub_ne_zero.mpr hM'_lt.ne'
  have h_eq : (fun y ↦ cvReducedObjective α β γ C h y M') = fun y ↦
      y ^ (2 * α) + h⁻¹ * (y / (C * y - M')) + (h ^ (2 * γ) / M' + M'⁻¹ * y ^ (2 * β)) := by
    ext y; simp only [cvReducedObjective]
    rw [show C * h * y - M' * h = h * (C * y - M') by ring, div_mul_eq_div_div,
      div_eq_mul_inv y h, add_div]
    ring
  rw [h_eq]
  have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ (2 * α)) (2 * α * h' ^ (2 * α - 1)) h' := by
    simpa using Real.hasDerivAt_rpow_const (p := 2 * α) (Or.inl hh'.ne')
  have hd_mid : HasDerivAt (fun y ↦ h⁻¹ * (y / (C * y - M')))
      (-(M' / (h * (C * h' - M') ^ 2))) h' := by
    have hlin : HasDerivAt (fun y : ℝ ↦ C * y - M') C h' := by
      simpa using ((hasDerivAt_id h').const_mul C).sub_const M'
    have hquot := (hasDerivAt_id h').div hlin hden
    have hmul : HasDerivAt (fun y : ℝ ↦ h⁻¹ * (y / (C * y - M')))
        (h⁻¹ * ((1 * (C * h' - M') - h' * C) / (C * h' - M') ^ 2)) h' := by
      simpa using hquot.const_mul h⁻¹
    convert hmul using 1
    field_simp [hh, hden]; ring
  have hd_end : HasDerivAt (fun y ↦ h ^ (2 * γ) / M' + M'⁻¹ * y ^ (2 * β))
      (2 * β * h' ^ (2 * β - 1) / M') h' := by
    convert ((Real.hasDerivAt_rpow_const (p := 2 * β) (Or.inl hh'.ne')).const_mul M'⁻¹).const_add
      (h ^ (2 * γ) / M') using 1; ring
  convert (hd1.add hd_mid).add hd_end using 1

/-- Unique critical coarse step $h_*$ of `cvReducedLeadObjective` in Appendix `app:lag1`. -/
noncomputable def cvLagCritH (α γ C : ℝ) : ℝ :=
  ((2 * γ + 1) / (2 * α * (4 * γ ^ 2) ^ (2 * α + 1))) ^ (1 / (4 * α * γ + 2 * α + 1)) *
    C ^ (-1 / (4 * α * γ + 2 * α + 1))

/-- Unique critical fine step $h'_*$ of `cvReducedLeadObjective` in Appendix `app:lag1`. -/
noncomputable def cvLagCritHp (α γ C : ℝ) : ℝ :=
  4 * γ ^ 2 *
    ((2 * γ + 1) / (2 * α * (4 * γ ^ 2) ^ (2 * α + 1))) ^
      ((2 * γ + 1) / (4 * α * γ + 2 * α + 1)) *
    C ^ (-(2 * γ + 1) / (4 * α * γ + 2 * α + 1))

/-- Unique critical coupled sample size $M'_*$ of `cvReducedLeadObjective` in Appendix
`app:lag1`. -/
noncomputable def cvLagCritMp (α γ C : ℝ) : ℝ :=
  (4 * γ ^ 2 / (2 * γ + 1)) *
    ((2 * γ + 1) / (2 * α * (4 * γ ^ 2) ^ (2 * α + 1))) ^
      ((2 * γ + 1) / (4 * α * γ + 2 * α + 1)) *
    C ^ ((4 * α * γ + 2 * α - 2 * γ) / (4 * α * γ + 2 * α + 1))

/-- Admissibility of the Lagrange critical point: for `α, γ, C > 0`, `cvLagCritH > 0`,
`cvLagCritHp > 0`, `cvLagCritMp > 0`, and `cvLagCritMp < C * cvLagCritHp`. -/
theorem cvLagCrit_admissible {α γ C : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hC : 0 < C) :
    0 < cvLagCritH α γ C ∧ 0 < cvLagCritHp α γ C ∧ 0 < cvLagCritMp α γ C ∧
      cvLagCritMp α γ C < C * cvLagCritHp α γ C := by
  have hK : 0 < (2 * γ + 1) / (2 * α * (4 * γ ^ 2) ^ (2 * α + 1)) :=
    div_pos (by linarith) (mul_pos (by linarith) (Real.rpow_pos_of_pos (by positivity) _))
  have hH : 0 < cvLagCritH α γ C :=
    mul_pos (Real.rpow_pos_of_pos hK _) (Real.rpow_pos_of_pos hC _)
  have hHp : 0 < cvLagCritHp α γ C :=
    mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hK _)) (Real.rpow_pos_of_pos hC _)
  have hMp : 0 < cvLagCritMp α γ C :=
    mul_pos (mul_pos (div_pos (by positivity) (by linarith)) (Real.rpow_pos_of_pos hK _))
      (Real.rpow_pos_of_pos hC _)
  have hrel : cvLagCritMp α γ C = (C / (2 * γ + 1)) * cvLagCritHp α γ C := by
    dsimp [cvLagCritMp, cvLagCritHp]
    have hexp : (4 * α * γ + 2 * α - 2 * γ) / (4 * α * γ + 2 * α + 1) =
        1 + -(2 * γ + 1) / (4 * α * γ + 2 * α + 1) := by
      field_simp [(by positivity : 4 * α * γ + 2 * α + 1 ≠ 0)]; ring
    rw [hexp, Real.rpow_add hC, Real.rpow_one]; ring
  exact ⟨hH, hHp, hMp, by
    rw [hrel]; exact mul_lt_mul_of_pos_right (div_lt_self hC (by linarith)) hHp⟩

private lemma cvLead_deriv_equiv {α γ C h h' M' : ℝ}
    (hh : 0 < h) (hh' : 0 < h') (hM' : 0 < M') (hM'_lt : M' < C * h') :
    (deriv (fun x ↦ cvReducedLeadObjective α γ C x h' M') h = 0 ∧
      deriv (fun y ↦ cvReducedLeadObjective α γ C h y M') h' = 0 ∧
      deriv (fun z ↦ cvReducedLeadObjective α γ C h h' z) M' = 0) ↔
    (M' = 2 * γ * (h * (C * h' - M') / h') * h ^ (2 * γ) ∧
      2 * α * h' ^ (2 * α + 1) = M' * h / (h * (C * h' - M') / h') ^ 2 ∧
      M' ^ 2 = h' * (h * (C * h' - M') / h') ^ 2 * h ^ (2 * γ - 1)) := by
  have hden : 0 < C * h' - M' := sub_pos.mpr hM'_lt
  have heq_h : (fun x ↦ cvReducedLeadObjective α γ C x h' M') =
      fun x ↦ cvReducedObjective α 0 γ C x h' M' - 1 / M' := by
    ext x; simp [cvReducedLeadObjective, cvReducedObjective, add_div]; ring
  have heq_hp : (fun y ↦ cvReducedLeadObjective α γ C h y M') =
      fun y ↦ cvReducedObjective α 0 γ C h y M' - 1 / M' := by
    ext y; simp [cvReducedLeadObjective, cvReducedObjective, add_div]; ring
  have heq_Mp : (fun z ↦ cvReducedLeadObjective α γ C h h' z) =
      fun z ↦ cvReducedObjective α 0 γ C h h' z - 1 / z := by
    ext z; simp [cvReducedLeadObjective, cvReducedObjective, add_div]; ring
  have hd_h : deriv (fun x ↦ cvReducedLeadObjective α γ C x h' M') h =
      -(h' / (C * h' - M')) * h⁻¹ ^ 2 + 2 * γ * h ^ (2 * γ - 1) / M' := by
    rw [heq_h]; exact ((hasDerivAt_cvReducedObjective_h hh).sub_const (1 / M')).deriv
  have hd_hp : deriv (fun y ↦ cvReducedLeadObjective α γ C h y M') h' =
      2 * α * h' ^ (2 * α - 1) - M' / (h * (C * h' - M') ^ 2) := by
    rw [heq_hp]
    convert ((hasDerivAt_cvReducedObjective_hp hh.ne' hh' hM'_lt).sub_const (1 / M')).deriv
      using 1
    simp only [mul_zero, zero_mul, zero_div, add_zero]
  have hd_Mp : deriv (fun z ↦ cvReducedLeadObjective α γ C h h' z) M' =
      h' / (h * (C * h' - M') ^ 2) - h ^ (2 * γ) / M' ^ 2 := by
    rw [heq_Mp]
    have hd := (hasDerivAt_cvReducedObjective_Mp (α := α) (β := 0) (γ := γ)
      hh.ne' hM'.ne' hM'_lt).sub
      (show HasDerivAt (fun z : ℝ ↦ 1 / z) (-(M' ^ 2)⁻¹) M' by
        simpa [one_div] using hasDerivAt_inv hM'.ne')
    have hd_deriv := hd.deriv
    change deriv (fun z ↦ cvReducedObjective α 0 γ C h h' z - 1 / z) M' = _ at hd_deriv
    simp only [mul_zero, Real.rpow_zero] at hd_deriv
    rw [hd_deriv]
    ring
  rw [hd_h, hd_hp, hd_Mp]
  have hsplit_h : h ^ (2 * γ) = h * h ^ (2 * γ - 1) := by
    conv_lhs => rw [show (2 * γ : ℝ) = 1 + (2 * γ - 1) by ring, Real.rpow_add hh, Real.rpow_one]
  have hsplit_hp : h' ^ (2 * α + 1) = h' ^ (2 * α - 1) * h' ^ 2 := by
    conv_lhs => rw [show 2 * α + 1 = (2 * α - 1) + 2 by ring, Real.rpow_add hh', Real.rpow_two]
  have e1 : -(h' / (C * h' - M')) * h⁻¹ ^ 2 + 2 * γ * h ^ (2 * γ - 1) / M' = 0 ↔
      M' = 2 * γ * (h * (C * h' - M') / h') * h ^ (2 * γ) := by
    rw [hsplit_h]
    have hden' : h' * C - M' ≠ 0 := by linarith
    have h1 : -(h' / (C * h' - M')) * h⁻¹ ^ 2 + 2 * γ * h ^ (2 * γ - 1) / M' =
        (2 * γ * (h * (C * h' - M') / h') * (h * h ^ (2 * γ - 1)) - M') *
          (h' / ((C * h' - M') * h ^ 2 * M')) := by
      rw [mul_comm C h']
      field_simp [hh.ne', hh'.ne', hM'.ne', hden']
      ring
    rw [h1, mul_eq_zero, or_iff_left (by positivity), sub_eq_zero, eq_comm]
  have e2 : 2 * α * h' ^ (2 * α - 1) - M' / (h * (C * h' - M') ^ 2) = 0 ↔
      2 * α * h' ^ (2 * α + 1) = M' * h / (h * (C * h' - M') / h') ^ 2 := by
    rw [sub_eq_zero, hsplit_hp]
    constructor <;> intro he
    · calc 2 * α * (h' ^ (2 * α - 1) * h' ^ 2)
          = (2 * α * h' ^ (2 * α - 1)) * h' ^ 2 := by ring
        _ = (M' / (h * (C * h' - M') ^ 2)) * h' ^ 2 := by rw [he]
        _ = M' * h / (h * (C * h' - M') / h') ^ 2 := by
            field_simp [hh.ne', hh'.ne', hden.ne']
    · calc 2 * α * h' ^ (2 * α - 1)
          = (2 * α * (h' ^ (2 * α - 1) * h' ^ 2)) / h' ^ 2 := by field_simp [hh'.ne']
        _ = (M' * h / (h * (C * h' - M') / h') ^ 2) / h' ^ 2 := by rw [he]
        _ = M' / (h * (C * h' - M') ^ 2) := by field_simp [hh.ne', hh'.ne', hden.ne']
  have e3 : h' / (h * (C * h' - M') ^ 2) - h ^ (2 * γ) / M' ^ 2 = 0 ↔
      M' ^ 2 = h' * (h * (C * h' - M') / h') ^ 2 * h ^ (2 * γ - 1) := by
    rw [hsplit_h, sub_eq_zero, div_eq_div_iff (by positivity) (by positivity)]
    have hid : (h * h ^ (2 * γ - 1)) * (h * (C * h' - M') ^ 2) =
        h' * (h' * (h * (C * h' - M') / h') ^ 2 * h ^ (2 * γ - 1)) := by
      field_simp [hh'.ne']
    rw [hid]
    exact mul_right_inj' hh'.ne'
  rw [e1, e2, e3]

/-- Appendix `app:lag1` critical-point uniqueness theorem: on the admissible domain
$h, h', M' > 0$, $M' < \mathcal{C} h'$, the leading-order unconstrained Lagrangian $\mathcal{H}_0$
satisfies $\partial_h \mathcal{H}_0 = \partial_{h'} \mathcal{H}_0 = \partial_{M'} \mathcal{H}_0 = 0$
if and only if $(h, h', M') = (h_*, h'_*, M'_*)$. -/
theorem cvReducedLeadObjective_critical_iff {α γ C h h' M' : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hC : 0 < C)
    (hh : 0 < h) (hh' : 0 < h') (hM' : 0 < M') (hM'_lt : M' < C * h') :
    deriv (fun x ↦ cvReducedLeadObjective α γ C x h' M') h = 0 ∧
      deriv (fun y ↦ cvReducedLeadObjective α γ C h y M') h' = 0 ∧
      deriv (fun z ↦ cvReducedLeadObjective α γ C h h' z) M' = 0 ↔
      h = cvLagCritH α γ C ∧ h' = cvLagCritHp α γ C ∧ M' = cvLagCritMp α γ C := by
  rw [cvLead_deriv_equiv hh hh' hM' hM'_lt]
  let D : ℝ := 4 * α * γ + 2 * α + 1
  let K : ℝ := (2 * γ + 1) / (2 * α * (4 * γ ^ 2) ^ (2 * α + 1))
  have hD : 0 < D := by dsimp [D]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  constructor
  · rintro ⟨hc1, hc2, hc3⟩
    let M : ℝ := h * (C * h' - M') / h'
    have hM : 0 < M := div_pos (mul_pos hh (sub_pos.mpr hM'_lt)) hh'
    have h_hp_eq : h' = 4 * γ ^ 2 * h ^ (2 * γ + 1) := by
      have hsq : M' ^ 2 = 4 * γ ^ 2 * M ^ 2 * h ^ (4 * γ) := by
        have h1 : M' = 2 * γ * M * h ^ (2 * γ) := hc1
        calc M' ^ 2 = (2 * γ * M * h ^ (2 * γ)) ^ 2 := by rw [h1]
          _ = 4 * γ ^ 2 * M ^ 2 * (h ^ (2 * γ)) ^ 2 := by ring
          _ = 4 * γ ^ 2 * M ^ 2 * h ^ (4 * γ) := by
              rw [← Real.rpow_natCast (h ^ (2 * γ)) 2, ← Real.rpow_mul hh.le]
              congr 2; simp only [Nat.cast_ofNat]; ring
      have hpow_eq : h ^ (4 * γ) = h ^ (2 * γ - 1) * h ^ (2 * γ + 1) := by
        rw [← Real.rpow_add hh]; congr 1; ring
      have hsq3 : M' ^ 2 = h' * M ^ 2 * h ^ (2 * γ - 1) := hc3
      rw [hsq3, hpow_eq] at hsq
      have hmul : h' * (M ^ 2 * h ^ (2 * γ - 1)) =
          (4 * γ ^ 2 * h ^ (2 * γ + 1)) * (M ^ 2 * h ^ (2 * γ - 1)) := by
        linarith
      exact mul_right_cancel₀ (by positivity) hmul
    have hsum_cost : M / h + M' / h' = C := by dsimp [M]; field_simp [hh.ne', hh'.ne']; ring
    have h_Mp_hp : M' / h' = C / (2 * γ + 1) := by
      have hc1' : M' = 2 * γ * M * h ^ (2 * γ) := hc1
      have h_ratio : M' / h' = (1 / (2 * γ)) * (M / h) := by
        rw [hc1', h_hp_eq, Real.rpow_add hh, Real.rpow_one]
        field_simp [hγ.ne', hh.ne', (Real.rpow_pos_of_pos hh (2 * γ)).ne']; ring
      have hmul2 : (2 * γ + 1) * (M' / h') = C := by
        calc (2 * γ + 1) * (M' / h') = 2 * γ * (M' / h') + M' / h' := by ring
          _ = M / h + M' / h' := by rw [h_ratio]; field_simp [hγ.ne']
          _ = C := hsum_cost
      rw [eq_div_iff (by linarith)]; linarith
    have h_M_h : M / h = 2 * γ * C / (2 * γ + 1) := by
      have h1 : M / h = C - M' / h' := by linarith
      rw [h1, h_Mp_hp]; field_simp [(by linarith : 2 * γ + 1 ≠ 0)]; ring
    have h_h_pow : h ^ D = K / C := by
      have h_rhs : M' * h / M ^ 2 = 2 * γ * h ^ (2 * γ) * (h / M) := by
        rw [hc1]; dsimp [M]; field_simp [hM.ne']
      have h_hM : h / M = (2 * γ + 1) / (2 * γ * C) := by rw [← inv_div M h, h_M_h, inv_div]
      change 2 * α * h' ^ (2 * α + 1) = M' * h / M ^ 2 at hc2
      rw [h_rhs, h_hM, h_hp_eq] at hc2
      have hexp : (2 * γ + 1) * (2 * α + 1) = D + 2 * γ := by dsimp [D]; ring
      have hpow_lhs : (4 * γ ^ 2 * h ^ (2 * γ + 1)) ^ (2 * α + 1) =
          (4 * γ ^ 2) ^ (2 * α + 1) * h ^ D * h ^ (2 * γ) := by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hh.le _), ← Real.rpow_mul hh.le,
          hexp, Real.rpow_add hh]; ring
      rw [hpow_lhs] at hc2
      have hcancel : (2 * α * (4 * γ ^ 2) ^ (2 * α + 1) * h ^ D) * h ^ (2 * γ) =
          ((2 * γ + 1) / C) * h ^ (2 * γ) := by
        have hr : 2 * γ * h ^ (2 * γ) * ((2 * γ + 1) / (2 * γ * C)) =
            ((2 * γ + 1) / C) * h ^ (2 * γ) := by field_simp [hγ.ne', hC.ne']
        linarith
      have h2 := mul_right_cancel₀ (Real.rpow_pos_of_pos hh _).ne' hcancel
      dsimp [K]
      rw [eq_div_iff (by positivity)]
      field_simp [hα.ne', hC.ne', (Real.rpow_pos_of_pos (by positivity) (2 * α + 1)).ne'] at h2 ⊢
      linarith
    have hh_val : h = cvLagCritH α γ C := by
      dsimp [cvLagCritH]
      calc h = (h ^ D) ^ (1 / D) := by
            rw [← Real.rpow_mul hh.le, mul_one_div_cancel hD.ne', Real.rpow_one]
        _ = (K / C) ^ (1 / D) := by rw [h_h_pow]
        _ = K ^ (1 / D) * C ^ (-1 / D) := by
            rw [div_eq_mul_inv, Real.mul_rpow hK.le (inv_nonneg.mpr hC.le),
              Real.inv_rpow hC.le, ← Real.rpow_neg hC.le, neg_div]
    have hhp_val : h' = cvLagCritHp α γ C := by
      rw [h_hp_eq, hh_val]; dsimp [cvLagCritH, cvLagCritHp]
      rw [Real.mul_rpow (Real.rpow_nonneg hK.le _) (Real.rpow_nonneg hC.le _),
        ← Real.rpow_mul hK.le, ← Real.rpow_mul hC.le]
      have e1 : 1 / D * (2 * γ + 1) = (2 * γ + 1) / D := by ring
      have e2 : -1 / D * (2 * γ + 1) = -(2 * γ + 1) / D := by ring
      rw [e1, e2]; ring
    have hMp_val : M' = cvLagCritMp α γ C := by
      have h1 : M' = C / (2 * γ + 1) * h' := by rw [← h_Mp_hp]; field_simp [hh'.ne']
      rw [h1, hhp_val]; dsimp [cvLagCritHp, cvLagCritMp]
      have hexp : 1 + -(2 * γ + 1) / D = (4 * α * γ + 2 * α - 2 * γ) / D := by
        field_simp [hD.ne']; dsimp [D]; ring
      calc C / (2 * γ + 1) * (4 * γ ^ 2 * K ^ ((2 * γ + 1) / D) * C ^ (-(2 * γ + 1) / D))
          = (4 * γ ^ 2 / (2 * γ + 1)) * K ^ ((2 * γ + 1) / D) *
              (C ^ (1 : ℝ) * C ^ (-(2 * γ + 1) / D)) := by rw [Real.rpow_one]; ring
        _ = _ := by rw [← Real.rpow_add hC, hexp]
    exact ⟨hh_val, hhp_val, hMp_val⟩
  · rintro ⟨rfl, rfl, rfl⟩
    let M : ℝ := cvLagCritH α γ C * (C * cvLagCritHp α γ C - cvLagCritMp α γ C) / cvLagCritHp α γ C
    have hH_pow : cvLagCritH α γ C ^ D = K / C := by
      dsimp [cvLagCritH]
      rw [Real.mul_rpow (Real.rpow_nonneg hK.le _) (Real.rpow_nonneg hC.le _),
        ← Real.rpow_mul hK.le, ← Real.rpow_mul hC.le, one_div_mul_cancel hD.ne', Real.rpow_one,
        neg_div, neg_mul, one_div_mul_cancel hD.ne', Real.rpow_neg hC.le, Real.rpow_one,
        div_eq_mul_inv]
    have h_hp_eq : cvLagCritHp α γ C = 4 * γ ^ 2 * cvLagCritH α γ C ^ (2 * γ + 1) := by
      dsimp [cvLagCritHp, cvLagCritH]
      rw [Real.mul_rpow (Real.rpow_nonneg hK.le _) (Real.rpow_nonneg hC.le _),
        ← Real.rpow_mul hK.le, ← Real.rpow_mul hC.le]
      have e1 : 1 / D * (2 * γ + 1) = (2 * γ + 1) / D := by ring
      have e2 : -1 / D * (2 * γ + 1) = -(2 * γ + 1) / D := by ring
      rw [e1, e2]; ring
    have h_Mp_eq : cvLagCritMp α γ C = C * cvLagCritHp α γ C / (2 * γ + 1) := by
      dsimp [cvLagCritMp, cvLagCritHp]
      have hexp : (4 * α * γ + 2 * α - 2 * γ) / D = 1 + -(2 * γ + 1) / D := by
        field_simp [hD.ne']; dsimp [D]; ring
      rw [hexp, Real.rpow_add hC, Real.rpow_one]; ring
    have hM_eq : M = 2 * γ * C * cvLagCritH α γ C / (2 * γ + 1) := by
      dsimp [M]; rw [h_Mp_eq]; field_simp [hh'.ne', (by linarith : 2 * γ + 1 ≠ 0)]; ring
    have hc1 : cvLagCritMp α γ C = 2 * γ * M * cvLagCritH α γ C ^ (2 * γ) := by
      rw [h_Mp_eq, h_hp_eq, Real.rpow_add hh, Real.rpow_one, hM_eq]
      field_simp [(by linarith : 2 * γ + 1 ≠ 0)]; ring
    have hc3 : cvLagCritMp α γ C ^ 2 =
        cvLagCritHp α γ C * M ^ 2 * cvLagCritH α γ C ^ (2 * γ - 1) := by
      have hexp : 4 * γ = (2 * γ + 1) + (2 * γ - 1) := by ring
      have hpow2 : cvLagCritH α γ C ^ (4 * γ) =
          cvLagCritH α γ C ^ (2 * γ + 1) * cvLagCritH α γ C ^ (2 * γ - 1) := by
        rw [hexp, Real.rpow_add hh]
      have hpow4 : (cvLagCritH α γ C ^ (2 * γ)) ^ 2 = cvLagCritH α γ C ^ (4 * γ) := by
        rw [← Real.rpow_natCast (cvLagCritH α γ C ^ (2 * γ)) 2, ← Real.rpow_mul hh.le]
        congr 1; simp only [Nat.cast_ofNat]; ring
      calc cvLagCritMp α γ C ^ 2
          = 4 * γ ^ 2 * M ^ 2 * (cvLagCritH α γ C ^ (2 * γ)) ^ 2 := by rw [hc1]; ring
        _ = 4 * γ ^ 2 * M ^ 2 * cvLagCritH α γ C ^ (4 * γ) := by rw [hpow4]
        _ = (4 * γ ^ 2 * cvLagCritH α γ C ^ (2 * γ + 1)) * M ^ 2 *
              cvLagCritH α γ C ^ (2 * γ - 1) := by rw [hpow2]; ring
        _ = cvLagCritHp α γ C * M ^ 2 * cvLagCritH α γ C ^ (2 * γ - 1) := by rw [← h_hp_eq]
    have hc2 : 2 * α * cvLagCritHp α γ C ^ (2 * α + 1) =
        cvLagCritMp α γ C * cvLagCritH α γ C / M ^ 2 := by
      have hexp : (2 * γ + 1) * (2 * α + 1) = D + 2 * γ := by dsimp [D]; ring
      have hpow_lhs : (4 * γ ^ 2 * cvLagCritH α γ C ^ (2 * γ + 1)) ^ (2 * α + 1) =
          (4 * γ ^ 2) ^ (2 * α + 1) * cvLagCritH α γ C ^ D * cvLagCritH α γ C ^ (2 * γ) := by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hh.le _), ← Real.rpow_mul hh.le,
          hexp, Real.rpow_add hh]; ring
      have h_lhs : 2 * α * cvLagCritHp α γ C ^ (2 * α + 1) =
          ((2 * γ + 1) / C) * cvLagCritH α γ C ^ (2 * γ) := by
        rw [h_hp_eq, hpow_lhs, hH_pow]; dsimp [K]
        field_simp [hα.ne', hC.ne', (Real.rpow_pos_of_pos (by positivity) (2 * α + 1)).ne']
      have h_rhs : cvLagCritMp α γ C * cvLagCritH α γ C / M ^ 2 =
          ((2 * γ + 1) / C) * cvLagCritH α γ C ^ (2 * γ) := by
        rw [hc1, hM_eq]; field_simp [hh.ne', hγ.ne', hC.ne', (by linarith : 2 * γ + 1 ≠ 0)]
      rw [h_lhs, h_rhs]
    exact ⟨hc1, hc2, hc3⟩

end Papers.arxiv_2511_08021
