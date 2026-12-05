/-
Copyright (c) 2025 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Bratus, Tatiana Yakushkina,
   Vladimir Posvyanski, "Flow-Based Modelling of Population Dynamics with Consecutive Continuous
   Mutations", arXiv:2512.08660 (v1), https://arxiv.org/abs/2512.08660. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08660.Model
public import Papers.arxiv_2512_08660.VariableCapacity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 5 Examples, Variable-Capacity Witness, and Theorem 2 Numerator Errata

Non-degeneracy and regularity verification for the Section 5 variable-capacity numerical examples
(`Bratus2025.tex:451-489`), an unconditional non-constant-`q` witness demonstrating joint
satisfiability of all hypotheses of `theorem_2_variable_capacity`, and formal counterexamples
refuting the printed numerator expressions in Eqs. (425) and (445) (`Bratus2025.tex:425,445`).

## Main declarations

- `Papers.arxiv_2512_08660.section5Phi`, `Papers.arxiv_2512_08660.section5Inflow₁`,
  `Papers.arxiv_2512_08660.section5Inflow₂`, `Papers.arxiv_2512_08660.section5Growth`,
  `Papers.arxiv_2512_08660.section5Capacity`: Section 5 functions (`ε = 1/2`, `ε₁ = 3/10`,
  `δ = 3/20`, `δ₁ = 1/10`), with vanishing lemmas `Papers.arxiv_2512_08660.section5Phi_zero`,
  `Papers.arxiv_2512_08660.section5Inflow₁_zero`, and
  `Papers.arxiv_2512_08660.section5Inflow₂_zero`.
- `Papers.arxiv_2512_08660.section5Phi_lt_section5Capacity`,
  `Papers.arxiv_2512_08660.section5Inflow₁_lt_section5Capacity`,
  `Papers.arxiv_2512_08660.section5Inflow₂_lt_section5Capacity`,
  `Papers.arxiv_2512_08660.section5_nondegeneracy_D₁`,
  `Papers.arxiv_2512_08660.section5_nondegeneracy_D₂_inflow₁`,
  `Papers.arxiv_2512_08660.section5_nondegeneracy_D₂_inflow₂`: global non-degeneracy across
  `D₁°` and `D₂°` for arbitrary `Z₁`, `Z₂`.
- `Papers.arxiv_2512_08660.theorem_2_variable_capacity_nonvacuous`: unconditional existence of a
  smooth, strictly positive, non-constant-`q` solution triple satisfying all hypotheses and
  conclusions of `theorem_2_variable_capacity`.
- `Papers.arxiv_2512_08660.errata_eq425_numerator_disproof`,
  `Papers.arxiv_2512_08660.errata_eq445_numerator_disproof`: formal refutations of the printed
  Eq. (425) and Eq. (445) numerator factors `q(x) - g(y₂)` and `q(y₁ + V(t)) - φ(y₁)`.

## Source correspondence

- `Bratus2025.tex:423-428` and `Bratus2025.tex:439-448` (Bernoulli ODE).
- `Bratus2025.tex:451-489` (`\label{eq:qexample}`, Figs. 5a and 5b).
-/

public section

open MeasureTheory Set Filter
open scoped Topology Interval

namespace Papers.arxiv_2512_08660

/-! ### Section 5 Functions and Global Non-Degeneracy (`Bratus2025.tex:451-489`) -/

/-- Section 5 initial distribution `φ(x) = x exp(-(x / ε)²)` with `ε = 1/2`
(`Bratus2025.tex:453`). -/
noncomputable def section5Phi (x : ℝ) : ℝ :=
  x * Real.exp (-(x / (1 / 2 : ℝ)) ^ 2)

lemma section5Phi_def :
    section5Phi = fun x ↦ x * Real.exp (-(x / (1 / 2 : ℝ)) ^ 2) := by
  unfold section5Phi; rfl

@[simp]
lemma section5Phi_apply (x : ℝ) :
    section5Phi x = x * Real.exp (-(x / (1 / 2 : ℝ)) ^ 2) := by
  unfold section5Phi; rfl

/-- Section 5 monotone saturating boundary inflow `g(t) = ε₁ t / (1 + t)` with `ε₁ = 3/10`
(`Bratus2025.tex:453`, Fig. 5a). -/
noncomputable def section5Inflow₁ (t : ℝ) : ℝ :=
  ((3 / 10 : ℝ) * t) / (1 + t)

lemma section5Inflow₁_def :
    section5Inflow₁ = fun t ↦ ((3 / 10 : ℝ) * t) / (1 + t) := by
  unfold section5Inflow₁; rfl

@[simp]
lemma section5Inflow₁_apply (t : ℝ) :
    section5Inflow₁ t = ((3 / 10 : ℝ) * t) / (1 + t) := by
  unfold section5Inflow₁; rfl

/-- Section 5 oscillatory boundary inflow `g(t) = 0.15 (1 - cos t)`
(`Bratus2025.tex:467`, Fig. 5b). -/
noncomputable def section5Inflow₂ (t : ℝ) : ℝ :=
  (3 / 20 : ℝ) * (1 - Real.cos t)

lemma section5Inflow₂_def :
    section5Inflow₂ = fun t ↦ (3 / 20 : ℝ) * (1 - Real.cos t) := by
  unfold section5Inflow₂; rfl

@[simp]
lemma section5Inflow₂_apply (t : ℝ) :
    section5Inflow₂ t = (3 / 20 : ℝ) * (1 - Real.cos t) := by
  unfold section5Inflow₂; rfl

/-- Section 5 non-monotone growth rate `r(x) = δ x / (1 + δ₁ x²)` with `δ = 3/20`, `δ₁ = 1/10`
(`Bratus2025.tex:454`). -/
noncomputable def section5Growth (x : ℝ) : ℝ :=
  (3 / 20 : ℝ) * x / (1 + (1 / 10 : ℝ) * x ^ 2)

lemma section5Growth_def :
    section5Growth = fun x ↦ (3 / 20 : ℝ) * x / (1 + (1 / 10 : ℝ) * x ^ 2) := by
  unfold section5Growth; rfl

@[simp]
lemma section5Growth_apply (x : ℝ) :
    section5Growth x = (3 / 20 : ℝ) * x / (1 + (1 / 10 : ℝ) * x ^ 2) := by
  unfold section5Growth; rfl

/-- Section 5 variable carrying capacity `q(x) = (1 + 0.4 x) / (1 + x)`
(`Bratus2025.tex:462`). -/
noncomputable def section5Capacity (x : ℝ) : ℝ :=
  (1 + (2 / 5 : ℝ) * x) / (1 + x)

lemma section5Capacity_def :
    section5Capacity = fun x ↦ (1 + (2 / 5 : ℝ) * x) / (1 + x) := by
  unfold section5Capacity; rfl

@[simp]
lemma section5Capacity_apply (x : ℝ) :
    section5Capacity x = (1 + (2 / 5 : ℝ) * x) / (1 + x) := by
  unfold section5Capacity; rfl

theorem section5Phi_zero : section5Phi 0 = 0 := by
  simp

theorem section5Inflow₁_zero : section5Inflow₁ 0 = 0 := by
  simp

theorem section5Inflow₂_zero : section5Inflow₂ 0 = 0 := by
  simp

/-- Strict lower bound `2/5 < q(x)` on `[0, ∞)` for the Section 5 carrying capacity. -/
theorem section5Capacity_gt : ∀ x ≥ 0, (2 / 5 : ℝ) < section5Capacity x := by
  intro x hx
  simp only [section5Capacity_apply]
  have h1x : 0 < 1 + x := by linarith
  rw [lt_div_iff₀ h1x]
  linarith

/-- Upper bound `q(x) ≤ 1` on `[0, ∞)` for the Section 5 carrying capacity. -/
theorem section5Capacity_le_one : ∀ x ≥ 0, section5Capacity x ≤ 1 := by
  intro x hx
  simp only [section5Capacity_apply]
  have h1x : 0 < 1 + x := by linarith
  rw [div_le_one h1x]
  linarith

/-- Non-vanishing of the Section 5 carrying capacity on `[0, ∞)`. -/
theorem section5Capacity_ne_zero : ∀ x ≥ 0, section5Capacity x ≠ 0 := by
  intro x hx
  have hgt := section5Capacity_gt x hx
  linarith

/-- Global strict biological domination `0 ≤ φ(y) < q(y)` on `[0, ∞)` for Section 5. -/
theorem section5Phi_lt_section5Capacity :
    ∀ y ≥ 0, 0 ≤ section5Phi y ∧ section5Phi y < section5Capacity y := by
  intro y hy
  simp only [section5Phi_apply]
  refine ⟨mul_nonneg hy (Real.exp_pos _).le, ?_⟩
  have h_arg : (y / (1 / 2 : ℝ)) ^ 2 + 1 ≤ Real.exp ((y / (1 / 2 : ℝ)) ^ 2) :=
    Real.add_one_le_exp _
  have h_pos_den : 0 < 1 + 4 * y ^ 2 := by positivity
  have h_exp_neg : Real.exp (-(y / (1 / 2 : ℝ)) ^ 2) ≤ (1 + 4 * y ^ 2)⁻¹ := by
    rw [Real.exp_neg]
    refine inv_anti₀ h_pos_den ?_
    linarith
  have h_mul : y * Real.exp (-(y / (1 / 2 : ℝ)) ^ 2) ≤ y / (1 + 4 * y ^ 2) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left h_exp_neg hy
  have h_quarter : y / (1 + 4 * y ^ 2) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ h_pos_den (by norm_num)]
    nlinarith [sq_nonneg (1 - 2 * y)]
  have h_cap := section5Capacity_gt y hy
  linarith

/-- Global strict biological domination `0 ≤ g₁(y) < q(y)` on `[0, ∞)` for Section 5a. -/
theorem section5Inflow₁_lt_section5Capacity :
    ∀ y ≥ 0, 0 ≤ section5Inflow₁ y ∧ section5Inflow₁ y < section5Capacity y := by
  intro y hy
  simp only [section5Inflow₁_apply, section5Capacity_apply]
  have h1y : 0 < 1 + y := by linarith
  refine ⟨div_nonneg (by linarith) h1y.le, ?_⟩
  exact div_lt_div_of_pos_right (by linarith) h1y

/-- Global strict biological domination `0 ≤ g₂(y) < q(y)` on `[0, ∞)` for Section 5b. -/
theorem section5Inflow₂_lt_section5Capacity :
    ∀ y ≥ 0, 0 ≤ section5Inflow₂ y ∧ section5Inflow₂ y < section5Capacity y := by
  intro y hy
  simp only [section5Inflow₂_apply]
  have hcos_le : Real.cos y ≤ 1 := Real.cos_le_one y
  have hcos_ge : -1 ≤ Real.cos y := Real.neg_one_le_cos y
  have hcap := section5Capacity_gt y hy
  exact ⟨by linarith, by linarith⟩

private lemma bernoulli_denom_strict_pos {a q Z : ℝ} (ha0 : 0 ≤ a) (haq : a < q) :
    q ≠ a ∧ 0 < a + (q - a) * Real.exp (-Z) :=
  ⟨haq.ne', add_pos_of_nonneg_of_pos ha0 (mul_pos (sub_pos.mpr haq) (Real.exp_pos _))⟩

/-- Global non-degeneracy of the `D₁°` ansatz for Section 5 (`v₀ = 3/10`) for arbitrary `Z₁`. -/
theorem section5_nondegeneracy_D₁ (Z₁ : ℝ → ℝ → ℝ) :
    ∀ p ∈ openCharacteristicRegion₁ (fun _ ↦ (3 / 10 : ℝ)),
      let y₁ := p.1 - cumulativeVelocity (fun _ ↦ (3 / 10 : ℝ)) p.2
      section5Capacity y₁ ≠ section5Phi y₁ ∧
        0 < section5Phi y₁ + (section5Capacity y₁ - section5Phi y₁) * Real.exp (-Z₁ p.1 p.2) := by
  intro p hp
  have hp' := mem_openCharacteristicRegion₁_iff.mp hp
  have hy₁_nonneg : 0 ≤ p.1 - cumulativeVelocity (fun _ ↦ (3 / 10 : ℝ)) p.2 :=
    sub_nonneg.mpr hp'.1.le
  obtain ⟨ha0, haq⟩ := section5Phi_lt_section5Capacity _ hy₁_nonneg
  exact bernoulli_denom_strict_pos ha0 haq

private lemma sec5_y₂_nonneg {p : ℝ × ℝ}
    (hp : p ∈ openCharacteristicRegion₂ (fun _ ↦ (3 / 10 : ℝ))) :
    0 ≤ inverseCumulativeVelocity (fun _ ↦ (3 / 10 : ℝ))
      (cumulativeVelocity (fun _ ↦ (3 / 10 : ℝ)) p.2 - p.1) := by
  have hp' := mem_openCharacteristicRegion₂_iff.mp hp
  exact inverseCumulativeVelocity_nonneg
    (mem_image_cumulativeVelocity_of_le continuous_const hp'.2.2.le
      (sub_nonneg.mpr hp'.2.1.le) (sub_le_self _ hp'.1.le))

/-- Global non-degeneracy of the `D₂°` ansatz for Section 5a (`g(t) = 0.3 t / (1 + t)`). -/
theorem section5_nondegeneracy_D₂_inflow₁ (Z₂ : ℝ → ℝ → ℝ) :
    ∀ p ∈ openCharacteristicRegion₂ (fun _ ↦ (3 / 10 : ℝ)),
      let y₂ := inverseCumulativeVelocity (fun _ ↦ (3 / 10 : ℝ))
        (cumulativeVelocity (fun _ ↦ (3 / 10 : ℝ)) p.2 - p.1)
      section5Capacity y₂ ≠ section5Inflow₁ y₂ ∧
        0 < section5Inflow₁ y₂ +
          (section5Capacity y₂ - section5Inflow₁ y₂) * Real.exp (-Z₂ p.1 p.2) := by
  intro p hp
  obtain ⟨ha0, haq⟩ := section5Inflow₁_lt_section5Capacity _ (sec5_y₂_nonneg hp)
  exact bernoulli_denom_strict_pos ha0 haq

/-- Global non-degeneracy of the `D₂°` ansatz for Section 5b (`g(t) = 0.15 (1 - cos t)`). -/
theorem section5_nondegeneracy_D₂_inflow₂ (Z₂ : ℝ → ℝ → ℝ) :
    ∀ p ∈ openCharacteristicRegion₂ (fun _ ↦ (3 / 10 : ℝ)),
      let y₂ := inverseCumulativeVelocity (fun _ ↦ (3 / 10 : ℝ))
        (cumulativeVelocity (fun _ ↦ (3 / 10 : ℝ)) p.2 - p.1)
      section5Capacity y₂ ≠ section5Inflow₂ y₂ ∧
        0 < section5Inflow₂ y₂ +
          (section5Capacity y₂ - section5Inflow₂ y₂) * Real.exp (-Z₂ p.1 p.2) := by
  intro p hp
  obtain ⟨ha0, haq⟩ := section5Inflow₂_lt_section5Capacity _ (sec5_y₂_nonneg hp)
  exact bernoulli_denom_strict_pos ha0 haq

theorem section5Phi_differentiableAt : ∀ y ≥ 0, DifferentiableAt ℝ section5Phi y := by
  intro y _
  rw [section5Phi_def]
  exact differentiableAt_id.fun_mul
    (((differentiableAt_id.div_const (1 / 2 : ℝ)).pow 2).neg.exp)

theorem section5Inflow₁_differentiableAt : ∀ y ≥ 0, DifferentiableAt ℝ section5Inflow₁ y := by
  intro y hy
  rw [section5Inflow₁_def]
  exact (differentiableAt_id.const_mul (3 / 10 : ℝ)).fun_div
    (differentiableAt_id.const_add (1 : ℝ)) (by linarith)

theorem section5Inflow₂_differentiableAt : ∀ y ≥ 0, DifferentiableAt ℝ section5Inflow₂ y := by
  intro y _
  rw [section5Inflow₂_def]
  exact ((differentiableAt_const (1 : ℝ)).fun_sub Real.differentiableAt_cos).const_mul (3 / 20 : ℝ)

theorem section5Capacity_differentiableAt : ∀ y ≥ 0, DifferentiableAt ℝ section5Capacity y := by
  intro y hy
  rw [section5Capacity_def]
  exact ((differentiableAt_id.const_mul (2 / 5 : ℝ)).const_add (1 : ℝ)).fun_div
    (differentiableAt_id.const_add (1 : ℝ)) (by linarith)

theorem section5Growth_differentiableAt : ∀ y ≥ 0, DifferentiableAt ℝ section5Growth y := by
  intro y _
  rw [section5Growth_def]
  have hden : 1 + (1 / 10 : ℝ) * y ^ 2 ≠ 0 := by positivity
  exact (differentiableAt_id.const_mul (3 / 20 : ℝ)).fun_div
    (((differentiableAt_id.pow 2).const_mul (1 / 10 : ℝ)).const_add (1 : ℝ)) hden

/-! ### Unconditional Non-Constant-`q` Witness for Theorem 2 -/

private def witnessV (_ : ℝ) : ℝ := 1

private noncomputable def witnessE (t : ℝ) : ℝ := 2 - Real.exp (-t)

private noncomputable def witnessQ (x : ℝ) : ℝ := (witnessE x)⁻¹

private noncomputable def witnessR (x t : ℝ) : ℝ :=
  (Real.exp (-t) / witnessE t) * witnessE x

private noncomputable def witnessPhi (x : ℝ) : ℝ :=
  (x / (4 * (1 + x))) * witnessQ x

private noncomputable def witnessB₁ (y : ℝ) : ℝ :=
  (witnessPhi y / (witnessQ y - witnessPhi y)) * (witnessQ y * Real.exp (-y) / 2)

private noncomputable def witnessF₁ (x t : ℝ) : ℝ :=
  1 + witnessB₁ (x - t) * (1 - Real.exp (-t)) ^ 2

private noncomputable def witnessZ₁ (x t : ℝ) : ℝ :=
  -Real.log (witnessF₁ x t / witnessE t)

private noncomputable def witnessB₂ (y : ℝ) : ℝ :=
  (witnessPhi y / (witnessQ y - witnessPhi y)) * witnessQ y

private noncomputable def witnessA₀ (y : ℝ) : ℝ :=
  witnessE y + witnessB₂ y * (Real.exp (-2 * y) - Real.exp (-y) / 2)

private noncomputable def witnessA₁ (y : ℝ) : ℝ :=
  -witnessB₂ y * Real.exp (-y)

private noncomputable def witnessA₂ (y : ℝ) : ℝ :=
  witnessB₂ y * Real.exp y / 2

private noncomputable def witnessF₂ (x t : ℝ) : ℝ :=
  witnessA₀ (t - x) + witnessA₁ (t - x) * Real.exp (-t) +
    witnessA₂ (t - x) * Real.exp (-2 * t)

private noncomputable def witnessZ₂ (x t : ℝ) : ℝ :=
  -Real.log (witnessF₂ x t / witnessE t)

private lemma cumulativeVelocity_witnessV (t : ℝ) :
    cumulativeVelocity witnessV t = t := by
  rw [cumulativeVelocity_def]
  change ∫ _ in (0 : ℝ)..t, (1 : ℝ) = t
  simp

private lemma inverseCumulativeVelocity_witnessV {s : ℝ} (hs : 0 ≤ s) :
    inverseCumulativeVelocity witnessV s = s := by
  have hV_mono := strictMonoOn_cumulativeVelocity (v := witnessV) continuous_const
    (fun _ _ ↦ zero_lt_one)
  have h := inverseCumulativeVelocity_cumulativeVelocity hV_mono hs
  rwa [cumulativeVelocity_witnessV] at h

private lemma witnessE_ge_one {t : ℝ} (ht : 0 ≤ t) : 1 ≤ witnessE t := by
  have hle : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  dsimp [witnessE]
  linarith

private lemma witnessE_pos {t : ℝ} (ht : 0 ≤ t) : 0 < witnessE t :=
  lt_of_lt_of_le zero_lt_one (witnessE_ge_one ht)

private lemma witnessQ_bounds {x : ℝ} (hx : 0 ≤ x) :
    1 / 2 < witnessQ x ∧ witnessQ x ≤ 1 := by
  have hE1 : 1 ≤ witnessE x := witnessE_ge_one hx
  have hE2 : witnessE x < 2 := by
    dsimp [witnessE]
    linarith [Real.exp_pos (-x)]
  refine ⟨?_, ?_⟩
  · change 1 / 2 < (witnessE x)⁻¹
    rw [one_div, inv_lt_inv₀ (by norm_num) (witnessE_pos hx)]
    exact hE2
  · change (witnessE x)⁻¹ ≤ 1
    exact inv_le_one_of_one_le₀ hE1

private lemma witnessQ_pos {x : ℝ} (hx : 0 ≤ x) : 0 < witnessQ x :=
  lt_trans (by norm_num) (witnessQ_bounds hx).1

private lemma witnessPhi_bounds {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ witnessPhi y ∧ witnessPhi y ≤ (1 / 4 : ℝ) * witnessQ y := by
  have h1y : 0 < 1 + y := by linarith
  have hq := witnessQ_pos hy
  have hc0 : 0 ≤ y / (4 * (1 + y)) := div_nonneg hy (by linarith)
  have hc4 : y / (4 * (1 + y)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  dsimp [witnessPhi]
  exact ⟨mul_nonneg hc0 hq.le, mul_le_mul_of_nonneg_right hc4 hq.le⟩

private lemma witnessPhi_lt_witnessQ {y : ℝ} (hy : 0 ≤ y) : witnessPhi y < witnessQ y := by
  have hq := witnessQ_pos hy
  linarith [(witnessPhi_bounds hy).2]

private lemma witnessRatio_bounds {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ witnessPhi y / (witnessQ y - witnessPhi y) ∧
      witnessPhi y / (witnessQ y - witnessPhi y) ≤ 1 / 3 := by
  have hphi := witnessPhi_bounds hy
  have hdiff : 0 < witnessQ y - witnessPhi y := sub_pos.mpr (witnessPhi_lt_witnessQ hy)
  refine ⟨div_nonneg hphi.1 hdiff.le, ?_⟩
  rw [div_le_div_iff₀ hdiff (by norm_num)]
  linarith [hphi.2]

private lemma witnessF₁_pos {x t : ℝ} (hxt : t ≤ x) : 0 < witnessF₁ x t := by
  set y := x - t
  have hy : 0 ≤ y := sub_nonneg.mpr hxt
  have hB : 0 ≤ witnessB₁ y := by
    dsimp [witnessB₁]
    exact mul_nonneg (witnessRatio_bounds hy).1
      (div_nonneg (mul_nonneg (witnessQ_pos hy).le (Real.exp_pos _).le) (by norm_num))
  have hprod : 0 ≤ witnessB₁ y * (1 - Real.exp (-t)) ^ 2 :=
    mul_nonneg hB (sq_nonneg _)
  dsimp [witnessF₁]
  linarith

private lemma witnessF₂_pos {x t : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t) : 0 < witnessF₂ x t := by
  set y := t - x
  have hy : 0 ≤ y := sub_nonneg.mpr hxt
  have ht : 0 ≤ t := le_trans hx hxt
  have hE_y : 1 ≤ witnessE y := witnessE_ge_one hy
  have hq := witnessQ_bounds hy
  have hr := witnessRatio_bounds hy
  have hB_nonneg : 0 ≤ witnessB₂ y := mul_nonneg hr.1 (witnessQ_pos hy).le
  have hB_le : witnessB₂ y ≤ 1 / 3 := by
    dsimp [witnessB₂]
    nlinarith [hr.1, hr.2, hq.1, hq.2]
  have hexp_y_le : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)
  have hexp_t_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have h_mul_le : Real.exp (-y) * Real.exp (-t) ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]
    linarith
  have h_br : -3 / 2 ≤
      Real.exp (-2 * y) - Real.exp (-y) * Real.exp (-t) - Real.exp (-y) / 2 +
        Real.exp y * Real.exp (-2 * t) / 2 := by
    have h1 : 0 < Real.exp (-2 * y) := Real.exp_pos _
    have h2 : 0 < Real.exp y * Real.exp (-2 * t) / 2 := by positivity
    linarith
  have h_prod1 : witnessB₂ y * (-3 / 2) ≤
      witnessB₂ y * (Real.exp (-2 * y) - Real.exp (-y) * Real.exp (-t) - Real.exp (-y) / 2 +
        Real.exp y * Real.exp (-2 * t) / 2) :=
    mul_le_mul_of_nonneg_left h_br hB_nonneg
  have h_prod2 : -(1 / 2 : ℝ) ≤ witnessB₂ y * (-3 / 2) := by linarith
  have h_eq : witnessF₂ x t = witnessE y + witnessB₂ y *
      (Real.exp (-2 * y) - Real.exp (-y) * Real.exp (-t) - Real.exp (-y) / 2 +
        Real.exp y * Real.exp (-2 * t) / 2) := by
    change witnessA₀ y + witnessA₁ y * Real.exp (-t) + witnessA₂ y * Real.exp (-2 * t) = _
    dsimp [witnessA₀, witnessA₁, witnessA₂]
    ring
  rw [h_eq]
  linarith

private lemma witnessQ_diff {y : ℝ} (hy : 0 ≤ y) : DifferentiableAt ℝ witnessQ y := by
  have hE : DifferentiableAt ℝ witnessE y :=
    (differentiableAt_const (2 : ℝ)).fun_sub differentiableAt_id.neg.exp
  exact hE.inv (witnessE_pos hy).ne'

private lemma witnessPhi_diff {y : ℝ} (hy : 0 ≤ y) : DifferentiableAt ℝ witnessPhi y := by
  have h1 : DifferentiableAt ℝ (fun ξ : ℝ ↦ ξ / (4 * (1 + ξ))) y :=
    differentiableAt_id.fun_div ((differentiableAt_id.const_add (1 : ℝ)).const_mul (4 : ℝ))
      (by linarith)
  exact h1.fun_mul (witnessQ_diff hy)

private lemma witnessRatio_diff {y : ℝ} (hy : 0 ≤ y) :
    DifferentiableAt ℝ (fun ξ ↦ witnessPhi ξ / (witnessQ ξ - witnessPhi ξ)) y :=
  (witnessPhi_diff hy).fun_div ((witnessQ_diff hy).fun_sub (witnessPhi_diff hy))
    (sub_pos.mpr (witnessPhi_lt_witnessQ hy)).ne'

private lemma witnessB₁_diff {y : ℝ} (hy : 0 ≤ y) : DifferentiableAt ℝ witnessB₁ y :=
  (witnessRatio_diff hy).fun_mul
    (((witnessQ_diff hy).fun_mul differentiableAt_id.neg.exp).div_const (2 : ℝ))

private lemma witnessB₂_diff {y : ℝ} (hy : 0 ≤ y) : DifferentiableAt ℝ witnessB₂ y :=
  (witnessRatio_diff hy).fun_mul (witnessQ_diff hy)

private lemma witnessA₀_diff {y : ℝ} (hy : 0 ≤ y) : DifferentiableAt ℝ witnessA₀ y := by
  have hE : DifferentiableAt ℝ witnessE y :=
    (differentiableAt_const (2 : ℝ)).fun_sub differentiableAt_id.neg.exp
  have hexp2 : DifferentiableAt ℝ (fun ξ : ℝ ↦ Real.exp (-2 * ξ)) y :=
    (differentiableAt_id.const_mul (-2 : ℝ)).exp
  have hexp1 : DifferentiableAt ℝ (fun ξ : ℝ ↦ Real.exp (-ξ) / 2) y :=
    differentiableAt_id.neg.exp.div_const (2 : ℝ)
  exact hE.fun_add ((witnessB₂_diff hy).fun_mul (hexp2.fun_sub hexp1))

private lemma witnessA₁_diff {y : ℝ} (hy : 0 ≤ y) : DifferentiableAt ℝ witnessA₁ y :=
  (witnessB₂_diff hy).neg.fun_mul differentiableAt_id.neg.exp

private lemma witnessA₂_diff {y : ℝ} (hy : 0 ≤ y) : DifferentiableAt ℝ witnessA₂ y :=
  ((witnessB₂_diff hy).fun_mul differentiableAt_id.exp).div_const (2 : ℝ)

private lemma witnessZ₁_diff :
    ∀ p ∈ openCharacteristicRegion₁ witnessV,
      DifferentiableAt ℝ (Function.uncurry witnessZ₁) p := by
  intro p hp
  have hp' := mem_openCharacteristicRegion₁_iff.mp hp
  rw [cumulativeVelocity_witnessV] at hp'
  have hy : 0 ≤ p.1 - p.2 := sub_nonneg.mpr hp'.1.le
  have h_sub : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 - q.2) p :=
    differentiableAt_fst.fun_sub differentiableAt_snd
  have hB₁p : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ witnessB₁ (q.1 - q.2)) p := by
    change DifferentiableAt ℝ (witnessB₁ ∘ fun q : ℝ × ℝ ↦ q.1 - q.2) p
    exact (witnessB₁_diff hy).comp p h_sub
  have h_exp : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ (1 - Real.exp (-q.2)) ^ 2) p :=
    ((differentiableAt_const (1 : ℝ)).fun_sub differentiableAt_snd.neg.exp).pow 2
  have hF₁p : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ witnessF₁ q.1 q.2) p :=
    (differentiableAt_const (1 : ℝ)).fun_add (hB₁p.fun_mul h_exp)
  have hEp : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ witnessE q.2) p :=
    (differentiableAt_const (2 : ℝ)).fun_sub differentiableAt_snd.neg.exp
  have hS_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ witnessF₁ q.1 q.2 * (witnessE q.2)⁻¹) p :=
    hF₁p.fun_mul (hEp.inv (witnessE_pos hp'.2.le).ne')
  have hS_pos : 0 < witnessF₁ p.1 p.2 * (witnessE p.2)⁻¹ :=
    mul_pos (witnessF₁_pos hp'.1.le) (inv_pos.mpr (witnessE_pos hp'.2.le))
  have h_eq : (fun q : ℝ × ℝ ↦ -Real.log (witnessF₁ q.1 q.2 * (witnessE q.2)⁻¹)) =
      Function.uncurry witnessZ₁ := by
    ext q
    dsimp [Function.uncurry, witnessZ₁]
    rw [div_eq_mul_inv]
  exact h_eq ▸ (hS_diff.log hS_pos.ne').neg

private lemma witnessZ₂_diff :
    ∀ p ∈ openCharacteristicRegion₂ witnessV,
      DifferentiableAt ℝ (Function.uncurry witnessZ₂) p := by
  intro p hp
  have hp' := mem_openCharacteristicRegion₂_iff.mp hp
  rw [cumulativeVelocity_witnessV] at hp'
  have hy : 0 ≤ p.2 - p.1 := sub_nonneg.mpr hp'.2.1.le
  have h_sub : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.2 - q.1) p :=
    differentiableAt_snd.fun_sub differentiableAt_fst
  have hA₀p : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ witnessA₀ (q.2 - q.1)) p := by
    change DifferentiableAt ℝ (witnessA₀ ∘ fun q : ℝ × ℝ ↦ q.2 - q.1) p
    exact (witnessA₀_diff hy).comp p h_sub
  have hA₁p : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ witnessA₁ (q.2 - q.1)) p := by
    change DifferentiableAt ℝ (witnessA₁ ∘ fun q : ℝ × ℝ ↦ q.2 - q.1) p
    exact (witnessA₁_diff hy).comp p h_sub
  have hA₂p : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ witnessA₂ (q.2 - q.1)) p := by
    change DifferentiableAt ℝ (witnessA₂ ∘ fun q : ℝ × ℝ ↦ q.2 - q.1) p
    exact (witnessA₂_diff hy).comp p h_sub
  have hF₂p : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ witnessF₂ q.1 q.2) p :=
    (hA₀p.fun_add (hA₁p.fun_mul differentiableAt_snd.neg.exp)).fun_add
      (hA₂p.fun_mul (differentiableAt_snd.const_mul (-2 : ℝ)).exp)
  have hEp : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ witnessE q.2) p :=
    (differentiableAt_const (2 : ℝ)).fun_sub differentiableAt_snd.neg.exp
  have hS_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ witnessF₂ q.1 q.2 * (witnessE q.2)⁻¹) p :=
    hF₂p.fun_mul (hEp.inv (witnessE_pos hp'.2.2.le).ne')
  have hS_pos : 0 < witnessF₂ p.1 p.2 * (witnessE p.2)⁻¹ :=
    mul_pos (witnessF₂_pos hp'.1.le hp'.2.1.le) (inv_pos.mpr (witnessE_pos hp'.2.2.le))
  have h_eq : (fun q : ℝ × ℝ ↦ -Real.log (witnessF₂ q.1 q.2 * (witnessE q.2)⁻¹)) =
      Function.uncurry witnessZ₂ := by
    ext q
    dsimp [Function.uncurry, witnessZ₂]
    rw [div_eq_mul_inv]
  exact h_eq ▸ (hS_diff.log hS_pos.ne').neg

private lemma advection_neg_log_div {v : ℝ → ℝ} {F E : ℝ → ℝ → ℝ} {x t Fx Ft Ex Et : ℝ}
    (hF : 0 < F x t) (hE : 0 < E x t)
    (hFx : HasDerivAt (fun ξ ↦ F ξ t) Fx x)
    (hFt : HasDerivAt (fun s ↦ F x s) Ft t)
    (hEx : HasDerivAt (fun ξ ↦ E ξ t) Ex x)
    (hEt : HasDerivAt (fun s ↦ E x s) Et t) :
    advectionOperator v (fun ξ s ↦ -Real.log (F ξ s / E ξ s)) x t =
      (Et + v t * Ex) / E x t - (Ft + v t * Fx) / F x t := by
  have hS_pos : 0 < F x t / E x t := div_pos hF hE
  have hSx := hFx.fun_div hEx hE.ne'
  have hSt := hFt.fun_div hEt hE.ne'
  have hZx := (hSx.log hS_pos.ne').fun_neg
  have hZt := (hSt.log hS_pos.ne').fun_neg
  rw [advectionOperator_def, hZt.deriv, hZx.deriv]
  have hF_ne : F x t ≠ 0 := hF.ne'
  have hE_ne : E x t ≠ 0 := hE.ne'
  field_simp
  ring

private lemma witnessZ₁_pde :
    ∀ p ∈ openCharacteristicRegion₁ witnessV,
      advectionOperator witnessV witnessZ₁ p.1 p.2 =
        riccatiRhs₁ witnessR witnessV witnessPhi witnessQ witnessZ₁ p.1 p.2 := by
  intro p hp
  rcases p with ⟨x, t⟩
  have hp' := mem_openCharacteristicRegion₁_iff.mp hp
  rw [cumulativeVelocity_witnessV] at hp'
  set y := x - t
  have hy : 0 ≤ y := sub_nonneg.mpr hp'.1.le
  have ht : 0 ≤ t := hp'.2.le
  have hF_pos : 0 < witnessF₁ x t := witnessF₁_pos hp'.1.le
  have hE_pos : 0 < witnessE t := witnessE_pos ht
  have hB₁ := (witnessB₁_diff hy).hasDerivAt
  set dB := deriv witnessB₁ y
  have hFx : HasDerivAt (fun ξ ↦ witnessF₁ ξ t) (dB * (1 - Real.exp (-t)) ^ 2) x := by
    have h1 : HasDerivAt (fun ξ ↦ witnessB₁ (ξ - t)) dB x := by
      simpa [Function.comp_def, y] using hB₁.comp x ((hasDerivAt_id x).sub_const t)
    simpa [witnessF₁] using (hasDerivAt_const x (1 : ℝ)).fun_add
      (h1.mul_const ((1 - Real.exp (-t)) ^ 2))
  have hFt : HasDerivAt (fun s ↦ witnessF₁ x s)
      ((-dB) * (1 - Real.exp (-t)) ^ 2 +
        witnessB₁ y * (2 * (1 - Real.exp (-t)) ^ 1 * Real.exp (-t))) t := by
    have h1 : HasDerivAt (fun s ↦ witnessB₁ (x - s)) (-dB) t := by
      simpa [Function.comp_def,
        y] using hB₁.comp t ((hasDerivAt_const t x).fun_sub (hasDerivAt_id t))
    have h2 : HasDerivAt (fun s ↦ 1 - Real.exp (-s)) (Real.exp (-t)) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t).neg.exp
    simpa [witnessF₁, y] using (hasDerivAt_const t (1 : ℝ)).fun_add (h1.fun_mul (h2.pow 2))
  have hEx : HasDerivAt (fun _ : ℝ ↦ witnessE t) 0 x := hasDerivAt_const x _
  have hEt : HasDerivAt witnessE (Real.exp (-t)) t := by
    change HasDerivAt (fun s : ℝ ↦ 2 - Real.exp (-s)) (Real.exp (-t)) t
    simpa using (hasDerivAt_const t (2 : ℝ)).fun_sub (hasDerivAt_id t).neg.exp
  have hadv := advection_neg_log_div (v := witnessV)
    (F := witnessF₁) (E := fun _ s ↦ witnessE s) hF_pos hE_pos hFx hFt hEx hEt
  change advectionOperator witnessV witnessZ₁ x t = _ at hadv
  rw [hadv, riccatiRhs₁_apply, cumulativeVelocity_witnessV]
  have h_expZ : Real.exp (witnessZ₁ x t) = witnessE t / witnessF₁ x t := by
    rw [witnessZ₁, Real.exp_neg, Real.exp_log (div_pos hF_pos hE_pos), inv_div]
  rw [h_expZ]
  have hE_x : 0 < witnessE x := witnessE_pos (by linarith)
  have hE_y : 0 < witnessE y := witnessE_pos hy
  have hexpx : Real.exp (-x) = Real.exp (-y) * Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; dsimp [y]; ring
  have h_q_sub : witnessQ y - witnessPhi y ≠ 0 := (sub_pos.mpr (witnessPhi_lt_witnessQ hy)).ne'
  have hF_ne : witnessF₁ x t ≠ 0 := hF_pos.ne'
  have hEt_ne : witnessE t ≠ 0 := hE_pos.ne'
  have hEy_ne : witnessE y ≠ 0 := hE_y.ne'
  have hEx_ne : witnessE x ≠ 0 := hE_x.ne'
  have hxy : x - t = y := rfl
  dsimp [witnessQ] at h_q_sub
  dsimp [witnessV, witnessR, witnessB₁, witnessQ]
  rw [hxy]
  field_simp
  rw [show witnessE x = 2 - Real.exp (-x) from rfl, hexpx]
  have hEy_val : witnessE y = 2 - Real.exp (-y) := rfl
  rw [hEy_val]
  ring

private lemma witnessZ₂_pde :
    ∀ p ∈ openCharacteristicRegion₂ witnessV,
      advectionOperator witnessV witnessZ₂ p.1 p.2 =
        riccatiRhs₂ witnessR witnessV witnessPhi witnessQ witnessZ₂ p.1 p.2 := by
  intro p hp
  rcases p with ⟨x, t⟩
  have hp' := mem_openCharacteristicRegion₂_iff.mp hp
  rw [cumulativeVelocity_witnessV] at hp'
  set y := t - x
  have hy : 0 ≤ y := sub_nonneg.mpr hp'.2.1.le
  have hx : 0 ≤ x := hp'.1.le
  have ht : 0 ≤ t := hp'.2.2.le
  have hF_pos : 0 < witnessF₂ x t := witnessF₂_pos hx hp'.2.1.le
  have hE_pos : 0 < witnessE t := witnessE_pos ht
  have hA₀ := (witnessA₀_diff hy).hasDerivAt
  have hA₁ := (witnessA₁_diff hy).hasDerivAt
  have hA₂ := (witnessA₂_diff hy).hasDerivAt
  set d₀ := deriv witnessA₀ y
  set d₁ := deriv witnessA₁ y
  set d₂ := deriv witnessA₂ y
  have hFx : HasDerivAt (fun ξ ↦ witnessF₂ ξ t)
      (-d₀ + (-d₁) * Real.exp (-t) + (-d₂) * Real.exp (-2 * t)) x := by
    have h0 : HasDerivAt (fun ξ ↦ witnessA₀ (t - ξ)) (-d₀) x := by
      simpa [Function.comp_def,
        y] using hA₀.comp x ((hasDerivAt_const x t).fun_sub (hasDerivAt_id x))
    have h1 : HasDerivAt (fun ξ ↦ witnessA₁ (t - ξ)) (-d₁) x := by
      simpa [Function.comp_def,
        y] using hA₁.comp x ((hasDerivAt_const x t).fun_sub (hasDerivAt_id x))
    have h2 : HasDerivAt (fun ξ ↦ witnessA₂ (t - ξ)) (-d₂) x := by
      simpa [Function.comp_def,
        y] using hA₂.comp x ((hasDerivAt_const x t).fun_sub (hasDerivAt_id x))
    simpa [witnessF₂] using (h0.fun_add (h1.mul_const (Real.exp (-t)))).fun_add
      (h2.mul_const (Real.exp (-2 * t)))
  have hexp2_t : HasDerivAt (fun s ↦ Real.exp (-2 * s)) (Real.exp (-2 * t) * (-2)) t := by
    have h : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
    exact h.exp
  have hFt : HasDerivAt (fun s ↦ witnessF₂ x s)
      (d₀ + (d₁ * Real.exp (-t) + witnessA₁ y * (-Real.exp (-t))) +
        (d₂ * Real.exp (-2 * t) + witnessA₂ y * (Real.exp (-2 * t) * (-2)))) t := by
    have h0 : HasDerivAt (fun s ↦ witnessA₀ (s - x)) d₀ t := by
      simpa [Function.comp_def, y] using hA₀.comp t ((hasDerivAt_id t).sub_const x)
    have h1 : HasDerivAt (fun s ↦ witnessA₁ (s - x)) d₁ t := by
      simpa [Function.comp_def, y] using hA₁.comp t ((hasDerivAt_id t).sub_const x)
    have h2 : HasDerivAt (fun s ↦ witnessA₂ (s - x)) d₂ t := by
      simpa [Function.comp_def, y] using hA₂.comp t ((hasDerivAt_id t).sub_const x)
    simpa [witnessF₂, y] using (h0.fun_add (h1.fun_mul (hasDerivAt_id t).neg.exp)).fun_add
      (h2.fun_mul hexp2_t)
  have hEx : HasDerivAt (fun _ : ℝ ↦ witnessE t) 0 x := hasDerivAt_const x _
  have hEt : HasDerivAt witnessE (Real.exp (-t)) t := by
    change HasDerivAt (fun s : ℝ ↦ 2 - Real.exp (-s)) (Real.exp (-t)) t
    simpa using (hasDerivAt_const t (2 : ℝ)).fun_sub (hasDerivAt_id t).neg.exp
  have hadv := advection_neg_log_div (v := witnessV)
    (F := witnessF₂) (E := fun _ s ↦ witnessE s) hF_pos hE_pos hFx hFt hEx hEt
  change advectionOperator witnessV witnessZ₂ x t = _ at hadv
  rw [hadv, riccatiRhs₂_apply, cumulativeVelocity_witnessV, inverseCumulativeVelocity_witnessV hy]
  have h_expZ : Real.exp (witnessZ₂ x t) = witnessE t / witnessF₂ x t := by
    rw [witnessZ₂, Real.exp_neg, Real.exp_log (div_pos hF_pos hE_pos), inv_div]
  rw [h_expZ]
  have hE_x : 0 < witnessE x := witnessE_pos hx
  have hE_y : 0 < witnessE y := witnessE_pos hy
  have hexp2t : Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexpx : Real.exp (-x) = Real.exp y * Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; dsimp [y]; ring
  have h_q_sub : witnessQ y - witnessPhi y ≠ 0 := (sub_pos.mpr (witnessPhi_lt_witnessQ hy)).ne'
  have hF_ne : witnessF₂ x t ≠ 0 := hF_pos.ne'
  have hEt_ne : witnessE t ≠ 0 := hE_pos.ne'
  have hEy_ne : witnessE y ≠ 0 := hE_y.ne'
  have hEx_ne : witnessE x ≠ 0 := hE_x.ne'
  dsimp [witnessQ] at h_q_sub
  dsimp [witnessV, witnessR, witnessA₁, witnessA₂, witnessB₂, witnessQ]
  rw [hexp2t]
  field_simp
  rw [show witnessE x = 2 - Real.exp (-x) from rfl, hexpx]
  have hEy_val : witnessE y = 2 - Real.exp (-y) := rfl
  rw [hEy_val]
  ring

/-- Unconditional non-vacuity witness for `theorem_2_variable_capacity`: exhibits explicit smooth
functions `(v, φ, g, q, r, Z₁, Z₂)` with strictly positive growth rate `r > 0` on
`[0, ∞) × [0, ∞)` and genuinely non-constant carrying capacity `q` (`q 0 ≠ q 1`) satisfying all
hypotheses and all five conclusions of `theorem_2_variable_capacity`. -/
theorem theorem_2_variable_capacity_nonvacuous :
    ∃ (v φ g q : ℝ → ℝ) (r Z₁ Z₂ : ℝ → ℝ → ℝ),
      Continuous v ∧ (∀ t ≥ 0, 0 < v t) ∧
      (∀ y ≥ 0, DifferentiableAt ℝ φ y) ∧
      (∀ y ≥ 0, DifferentiableAt ℝ g y) ∧
      (∀ y ≥ 0, DifferentiableAt ℝ q y) ∧
      φ 0 = 0 ∧ g 0 = 0 ∧ (∀ y ≥ 0, q y ≠ 0) ∧
      (∀ x ≥ 0, ∀ t ≥ 0, 0 < r x t) ∧
      (∃ x₁ x₂, 0 ≤ x₁ ∧ 0 ≤ x₂ ∧ q x₁ ≠ q x₂) ∧
      (∀ p ∈ openCharacteristicRegion₁ v, DifferentiableAt ℝ (Function.uncurry Z₁) p) ∧
      (∀ x ≥ 0, Z₁ x 0 = 0) ∧
      (∀ p ∈ openCharacteristicRegion₁ v,
        advectionOperator v Z₁ p.1 p.2 = riccatiRhs₁ r v φ q Z₁ p.1 p.2) ∧
      (∀ p ∈ openCharacteristicRegion₁ v,
        q (p.1 - cumulativeVelocity v p.2) ≠ φ (p.1 - cumulativeVelocity v p.2) ∧
        φ (p.1 - cumulativeVelocity v p.2) +
          (q (p.1 - cumulativeVelocity v p.2) - φ (p.1 - cumulativeVelocity v p.2)) *
            Real.exp (-Z₁ p.1 p.2) ≠ 0) ∧
      (∀ p ∈ openCharacteristicRegion₂ v, DifferentiableAt ℝ (Function.uncurry Z₂) p) ∧
      (∀ t > 0, Z₂ 0 t = 0) ∧
      (∀ p ∈ openCharacteristicRegion₂ v,
        advectionOperator v Z₂ p.1 p.2 = riccatiRhs₂ r v g q Z₂ p.1 p.2) ∧
      (∀ p ∈ openCharacteristicRegion₂ v,
        q (inverseCumulativeVelocity v (cumulativeVelocity v p.2 - p.1)) ≠
          g (inverseCumulativeVelocity v (cumulativeVelocity v p.2 - p.1)) ∧
        g (inverseCumulativeVelocity v (cumulativeVelocity v p.2 - p.1)) +
          (q (inverseCumulativeVelocity v (cumulativeVelocity v p.2 - p.1)) -
            g (inverseCumulativeVelocity v (cumulativeVelocity v p.2 - p.1))) *
            Real.exp (-Z₂ p.1 p.2) ≠ 0) ∧
      (∀ x ≥ 0, solD₁Var v φ q Z₁ x 0 = φ x) ∧
      (∀ p ∈ openCharacteristicRegion₁ v,
        advectionOperator v (solD₁Var v φ q Z₁) p.1 p.2 =
          localLogisticSource r q (solD₁Var v φ q Z₁) p.1 p.2) ∧
      (∀ t > 0, solD₂Var v g q Z₂ 0 t = g t) ∧
      (∀ p ∈ openCharacteristicRegion₂ v,
        advectionOperator v (solD₂Var v g q Z₂) p.1 p.2 =
          localLogisticSource r q (solD₂Var v g q Z₂) p.1 p.2) ∧
      (∀ t ≥ 0, solD₁Var v φ q Z₁ (cumulativeVelocity v t) t =
        solD₂Var v g q Z₂ (cumulativeVelocity v t) t) := by
  have hv : Continuous witnessV := continuous_const
  have hv_pos : ∀ t ≥ 0, 0 < witnessV t := fun _ _ ↦ zero_lt_one
  have hφ_diff : ∀ y ≥ 0, DifferentiableAt ℝ witnessPhi y := fun _ hy ↦ witnessPhi_diff hy
  have hq_diff : ∀ y ≥ 0, DifferentiableAt ℝ witnessQ y := fun _ hy ↦ witnessQ_diff hy
  have hφ0 : witnessPhi 0 = 0 := by simp [witnessPhi]
  have hq_ne : ∀ y ≥ 0, witnessQ y ≠ 0 := fun y hy ↦ (witnessQ_pos hy).ne'
  have hr_pos : ∀ x ≥ 0, ∀ t ≥ 0, 0 < witnessR x t := by
    intro x hx t ht
    exact mul_pos (div_pos (Real.exp_pos _) (witnessE_pos ht)) (witnessE_pos hx)
  have hq01 : ∃ x₁ x₂, 0 ≤ x₁ ∧ 0 ≤ x₂ ∧ witnessQ x₁ ≠ witnessQ x₂ := by
    refine ⟨0, 1, le_rfl, zero_le_one, fun heq ↦ ?_⟩
    have h1 : witnessE 0 = witnessE 1 := inv_inj.mp heq
    have h2 : Real.exp (-1 : ℝ) = 1 := by
      simp only [witnessE, neg_zero, Real.exp_zero] at h1
      linarith
    have hlt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hZ₁_ic : ∀ x ≥ 0, witnessZ₁ x 0 = 0 := by
    intro x _
    simp [witnessZ₁, witnessF₁, witnessE]
    norm_num
  have hnondeg₁ : ∀ p ∈ openCharacteristicRegion₁ witnessV,
      witnessQ (p.1 - cumulativeVelocity witnessV p.2) ≠
        witnessPhi (p.1 - cumulativeVelocity witnessV p.2) ∧
      witnessPhi (p.1 - cumulativeVelocity witnessV p.2) +
        (witnessQ (p.1 - cumulativeVelocity witnessV p.2) -
          witnessPhi (p.1 - cumulativeVelocity witnessV p.2)) *
          Real.exp (-witnessZ₁ p.1 p.2) ≠ 0 := by
    intro p hp
    have hp' := mem_openCharacteristicRegion₁_iff.mp hp
    rw [cumulativeVelocity_witnessV] at hp' ⊢
    have hy : 0 ≤ p.1 - p.2 := sub_nonneg.mpr hp'.1.le
    obtain ⟨h1, h2⟩ := bernoulli_denom_strict_pos (Z := witnessZ₁ p.1 p.2)
      (witnessPhi_bounds hy).1 (witnessPhi_lt_witnessQ hy)
    exact ⟨h1, h2.ne'⟩
  have hZ₂_bc : ∀ t > 0, witnessZ₂ 0 t = 0 := by
    intro t ht
    have hF : witnessF₂ 0 t = witnessE t := by
      have h1 : Real.exp (-t) * Real.exp (-t) = Real.exp (-2 * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp t * Real.exp (-2 * t) = Real.exp (-t) := by
        rw [← Real.exp_add]; congr 1; ring
      dsimp [witnessF₂, witnessA₀, witnessA₁, witnessA₂]
      rw [sub_zero]
      calc
        witnessE t + witnessB₂ t * (Real.exp (-2 * t) - Real.exp (-t) / 2) +
            -witnessB₂ t * Real.exp (-t) * Real.exp (-t) +
            witnessB₂ t * Real.exp t / 2 * Real.exp (-2 * t) =
          witnessE t + witnessB₂ t * (Real.exp (-2 * t) - Real.exp (-t) * Real.exp (-t) -
            Real.exp (-t) / 2 + (Real.exp t * Real.exp (-2 * t)) / 2) := by ring
        _ = witnessE t := by rw [h1, h2]; ring
    rw [witnessZ₂, hF, div_self (witnessE_pos ht.le).ne', Real.log_one, neg_zero]
  have hnondeg₂ : ∀ p ∈ openCharacteristicRegion₂ witnessV,
      witnessQ (inverseCumulativeVelocity witnessV (cumulativeVelocity witnessV p.2 - p.1)) ≠
        witnessPhi (inverseCumulativeVelocity witnessV (cumulativeVelocity witnessV p.2 - p.1)) ∧
      witnessPhi (inverseCumulativeVelocity witnessV (cumulativeVelocity witnessV p.2 - p.1)) +
        (witnessQ (inverseCumulativeVelocity witnessV (cumulativeVelocity witnessV p.2 - p.1)) -
          witnessPhi (inverseCumulativeVelocity witnessV
            (cumulativeVelocity witnessV p.2 - p.1))) *
          Real.exp (-witnessZ₂ p.1 p.2) ≠ 0 := by
    intro p hp
    have hp' := mem_openCharacteristicRegion₂_iff.mp hp
    rw [cumulativeVelocity_witnessV] at hp' ⊢
    have hy : 0 ≤ p.2 - p.1 := sub_nonneg.mpr hp'.2.1.le
    rw [inverseCumulativeVelocity_witnessV hy]
    obtain ⟨h1, h2⟩ := bernoulli_denom_strict_pos (Z := witnessZ₂ p.1 p.2)
      (witnessPhi_bounds hy).1 (witnessPhi_lt_witnessQ hy)
    exact ⟨h1, h2.ne'⟩
  obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := theorem_2_variable_capacity
    hv hv_pos hφ_diff hφ_diff hq_diff hφ0 hφ0 hq_ne
    witnessZ₁_diff hZ₁_ic witnessZ₁_pde hnondeg₁
    witnessZ₂_diff hZ₂_bc witnessZ₂_pde hnondeg₂
  exact ⟨witnessV, witnessPhi, witnessPhi, witnessQ, witnessR, witnessZ₁, witnessZ₂,
    hv, hv_pos, hφ_diff, hφ_diff, hq_diff, hφ0, hφ0, hq_ne, hr_pos, hq01,
    witnessZ₁_diff, hZ₁_ic, witnessZ₁_pde, hnondeg₁,
    witnessZ₂_diff, hZ₂_bc, witnessZ₂_pde, hnondeg₂,
    hc1, hc2, hc3, hc4, hc5⟩

/-! ### Numerator Errata Disproofs (`Bratus2025.tex:425` and `Bratus2025.tex:445`) -/

private noncomputable def errataInflow (y : ℝ) : ℝ :=
  y ^ 2 / (4 * (1 + y ^ 2))

private noncomputable def errataCapacity (ξ : ℝ) : ℝ :=
  2 + (1 + ξ ^ 2)⁻¹

private lemma errataInflow_nonneg (y : ℝ) : 0 ≤ errataInflow y :=
  div_nonneg (sq_nonneg y) (by positivity)

private lemma errataInflow_pos {y : ℝ} (hy : y ≠ 0) : 0 < errataInflow y :=
  div_pos (sq_pos_iff.mpr hy) (by positivity)

private lemma errataInflow_lt_quarter (y : ℝ) : errataInflow y < 1 / 4 := by
  have hden : 0 < 4 * (1 + y ^ 2) := by positivity
  rw [errataInflow, div_lt_div_iff₀ hden (by norm_num)]
  linarith

private lemma errataInflow_continuous : Continuous errataInflow :=
  (continuous_pow 2).div
    (continuous_const.mul (continuous_const.add (continuous_pow 2)))
    (fun _ ↦ by positivity)

private lemma errataInflow_diff (y : ℝ) : DifferentiableAt ℝ errataInflow y :=
  (differentiableAt_id.pow 2).fun_div
    ((differentiableAt_const (4 : ℝ)).fun_mul
      ((differentiableAt_const (1 : ℝ)).fun_add (differentiableAt_id.pow 2)))
    (by positivity)

private lemma errataCapacity_gt_two (ξ : ℝ) : 2 < errataCapacity ξ := by
  have hpos : 0 < (1 + ξ ^ 2)⁻¹ := inv_pos.mpr (by positivity)
  dsimp [errataCapacity]
  linarith

private lemma errataCapacity_pos (ξ : ℝ) : 0 < errataCapacity ξ :=
  lt_trans (by norm_num) (errataCapacity_gt_two ξ)

private lemma errataCapacity_continuous : Continuous errataCapacity :=
  continuous_const.add
    ((continuous_const.add (continuous_pow 2)).inv₀ fun ξ ↦ by
      change (1 : ℝ) + ξ ^ 2 ≠ 0
      positivity)

private lemma errataCapacity_diff (ξ : ℝ) : DifferentiableAt ℝ errataCapacity ξ := by
  have hne : (1 : ℝ) + ξ ^ 2 ≠ 0 := by positivity
  exact (differentiableAt_const (2 : ℝ)).fun_add
    (((differentiableAt_const (1 : ℝ)).fun_add (differentiableAt_id.pow 2)).inv hne)

private lemma errataCapacity_sub_errataInflow_pos (ξ y : ℝ) :
    0 < errataCapacity ξ - errataInflow y := by
  have h1 := errataCapacity_gt_two ξ
  have h2 := errataInflow_lt_quarter y
  linarith

private lemma errataCapacity_ne_errataInflow (ξ y : ℝ) :
    errataCapacity ξ ≠ errataInflow y :=
  (sub_pos.mp (errataCapacity_sub_errataInflow_pos ξ y)).ne'

private lemma errata_denom_ne_zero (y Z : ℝ) :
    errataInflow y + (errataCapacity y - errataInflow y) * Real.exp (-Z) ≠ 0 :=
  (add_pos_of_nonneg_of_pos (errataInflow_nonneg y)
    (mul_pos (errataCapacity_sub_errataInflow_pos y y) (Real.exp_pos _))).ne'

private noncomputable def errata425Denom (ξ s : ℝ) : ℝ :=
  errataCapacity ξ +
    errataInflow (s - ξ) * (errataCapacity ξ - errataInflow (s - ξ)) /
      (errataCapacity (s - ξ) - errataInflow (s - ξ)) * Real.exp ξ

private noncomputable def errata425R (ξ s : ℝ) : ℝ :=
  (errata425Denom ξ s)⁻¹

private lemma errata425Denom_gt_two (ξ s : ℝ) : 2 < errata425Denom ξ s := by
  have hq : 2 < errataCapacity ξ := errataCapacity_gt_two ξ
  have hg : 0 ≤ errataInflow (s - ξ) := errataInflow_nonneg _
  have hnum : 0 < errataCapacity ξ - errataInflow (s - ξ) :=
    errataCapacity_sub_errataInflow_pos _ _
  have hden : 0 < errataCapacity (s - ξ) - errataInflow (s - ξ) :=
    errataCapacity_sub_errataInflow_pos _ _
  have hexp : 0 < Real.exp ξ := Real.exp_pos _
  have hterm : 0 ≤ errataInflow (s - ξ) * (errataCapacity ξ - errataInflow (s - ξ)) /
      (errataCapacity (s - ξ) - errataInflow (s - ξ)) * Real.exp ξ :=
    mul_nonneg (div_nonneg (mul_nonneg hg hnum.le) hden.le) hexp.le
  dsimp [errata425Denom]
  linarith

private lemma errata425R_pos (ξ s : ℝ) : 0 < errata425R ξ s :=
  inv_pos.mpr (lt_trans (by norm_num) (errata425Denom_gt_two ξ s))

private lemma errata425R_continuous : Continuous (Function.uncurry errata425R) := by
  have hsub : Continuous (fun p : ℝ × ℝ ↦ p.2 - p.1) := continuous_snd.sub continuous_fst
  have hq1 : Continuous (fun p : ℝ × ℝ ↦ errataCapacity p.1) :=
    errataCapacity_continuous.comp continuous_fst
  have hg : Continuous (fun p : ℝ × ℝ ↦ errataInflow (p.2 - p.1)) :=
    errataInflow_continuous.comp hsub
  have hq2 : Continuous (fun p : ℝ × ℝ ↦ errataCapacity (p.2 - p.1)) :=
    errataCapacity_continuous.comp hsub
  have hden : Continuous (fun p : ℝ × ℝ ↦ errata425Denom p.1 p.2) :=
    hq1.add (((hg.mul (hq1.sub hg)).div (hq2.sub hg)
      (fun p ↦ (errataCapacity_sub_errataInflow_pos _ _).ne')).mul
        (Real.continuous_exp.comp continuous_fst))
  exact hden.inv₀ (fun p ↦ (lt_trans (by norm_num) (errata425Denom_gt_two p.1 p.2)).ne')

private lemma errata425R_eq_one (ξ s : ℝ) :
    errata425R ξ s * errataCapacity ξ +
      (errata425R ξ s * errataInflow (s - ξ) *
        (errataCapacity ξ - errataInflow (s - ξ))) /
        (errataCapacity (s - ξ) - errataInflow (s - ξ)) * Real.exp ξ = 1 := by
  have hden_ne : errata425Denom ξ s ≠ 0 :=
    (lt_trans (by norm_num) (errata425Denom_gt_two ξ s)).ne'
  have h_fac :
      errata425R ξ s * errataCapacity ξ +
        (errata425R ξ s * errataInflow (s - ξ) *
          (errataCapacity ξ - errataInflow (s - ξ))) /
          (errataCapacity (s - ξ) - errataInflow (s - ξ)) * Real.exp ξ =
        errata425R ξ s * errata425Denom ξ s := by
    dsimp [errata425Denom]
    ring
  rw [h_fac, errata425R, inv_mul_cancel₀ hden_ne]

private noncomputable def errata445Denom (ξ s : ℝ) : ℝ :=
  errataCapacity ξ +
    errataInflow (ξ - s) * (errataCapacity ξ - errataInflow (ξ - s)) /
      (errataCapacity (ξ - s) - errataInflow (ξ - s)) * Real.exp s

private noncomputable def errata445R (ξ s : ℝ) : ℝ :=
  (errata445Denom ξ s)⁻¹

private lemma errata445Denom_gt_two (ξ s : ℝ) : 2 < errata445Denom ξ s := by
  have hq : 2 < errataCapacity ξ := errataCapacity_gt_two ξ
  have hg : 0 ≤ errataInflow (ξ - s) := errataInflow_nonneg _
  have hnum : 0 < errataCapacity ξ - errataInflow (ξ - s) :=
    errataCapacity_sub_errataInflow_pos _ _
  have hden : 0 < errataCapacity (ξ - s) - errataInflow (ξ - s) :=
    errataCapacity_sub_errataInflow_pos _ _
  have hexp : 0 < Real.exp s := Real.exp_pos _
  have hterm : 0 ≤ errataInflow (ξ - s) * (errataCapacity ξ - errataInflow (ξ - s)) /
      (errataCapacity (ξ - s) - errataInflow (ξ - s)) * Real.exp s :=
    mul_nonneg (div_nonneg (mul_nonneg hg hnum.le) hden.le) hexp.le
  dsimp [errata445Denom]
  linarith

private lemma errata445R_pos (ξ s : ℝ) : 0 < errata445R ξ s :=
  inv_pos.mpr (lt_trans (by norm_num) (errata445Denom_gt_two ξ s))

private lemma errata445R_continuous : Continuous (Function.uncurry errata445R) := by
  have hsub : Continuous (fun p : ℝ × ℝ ↦ p.1 - p.2) := continuous_fst.sub continuous_snd
  have hq1 : Continuous (fun p : ℝ × ℝ ↦ errataCapacity p.1) :=
    errataCapacity_continuous.comp continuous_fst
  have hg : Continuous (fun p : ℝ × ℝ ↦ errataInflow (p.1 - p.2)) :=
    errataInflow_continuous.comp hsub
  have hq2 : Continuous (fun p : ℝ × ℝ ↦ errataCapacity (p.1 - p.2)) :=
    errataCapacity_continuous.comp hsub
  have hden : Continuous (fun p : ℝ × ℝ ↦ errata445Denom p.1 p.2) :=
    hq1.add (((hg.mul (hq1.sub hg)).div (hq2.sub hg)
      (fun p ↦ (errataCapacity_sub_errataInflow_pos _ _).ne')).mul
        (Real.continuous_exp.comp continuous_snd))
  exact hden.inv₀ (fun p ↦ (lt_trans (by norm_num) (errata445Denom_gt_two p.1 p.2)).ne')

private lemma errata445R_eq_one (ξ s : ℝ) :
    errata445R ξ s * errataCapacity ξ +
      errata445R ξ s * errataInflow (ξ - s) *
        ((errataCapacity ξ - errataInflow (ξ - s)) /
          (errataCapacity (ξ - s) - errataInflow (ξ - s))) * Real.exp s = 1 := by
  have hden_ne : errata445Denom ξ s ≠ 0 :=
    (lt_trans (by norm_num) (errata445Denom_gt_two ξ s)).ne'
  have h_fac :
      errata445R ξ s * errataCapacity ξ +
        errata445R ξ s * errataInflow (ξ - s) *
          ((errataCapacity ξ - errataInflow (ξ - s)) /
            (errataCapacity (ξ - s) - errataInflow (ξ - s))) * Real.exp s =
        errata445R ξ s * errata445Denom ξ s := by
    dsimp [errata445Denom]
    ring
  rw [h_fac, errata445R, inv_mul_cancel₀ hden_ne]

private lemma advection_errataZ₂ (ξ s : ℝ) :
    advectionOperator witnessV (fun η _ ↦ η) ξ s = 1 := by
  have ht : HasDerivAt (fun _ : ℝ ↦ ξ) 0 s := hasDerivAt_const s ξ
  have hx : HasDerivAt (fun η : ℝ ↦ η) 1 ξ := hasDerivAt_id ξ
  rw [advectionOperator_def, ht.deriv, hx.deriv]
  norm_num [witnessV]

private lemma advection_errataZ₁ (ξ s : ℝ) :
    advectionOperator witnessV (fun _ τ ↦ τ) ξ s = 1 := by
  have ht : HasDerivAt (fun τ : ℝ ↦ τ) 1 s := hasDerivAt_id s
  have hx : HasDerivAt (fun _ : ℝ ↦ s) 0 ξ := hasDerivAt_const ξ s
  rw [advectionOperator_def, ht.deriv, hx.deriv]
  norm_num [witnessV]

/-- Formal refutation of the numerator `q(x) - g(y₂)` printed in Eq. (425) (`Bratus2025.tex:425`):
exhibits a globally smooth, strictly positive, non-constant-`q` witness `(v, g, q, r, Z₂, x, t)`
with `g 0 = 0`, `Z₂ 0 s = 0` for all `s ≥ 0`, and non-degeneracy plus exact satisfaction of the
printed Eq. (425) transport PDE everywhere on `D₂°`, yet at `(x, t) = (1/2, 2) ∈ D₂°`, `Z₂` fails
`riccatiRhs₂` and `solD₂Var v g q Z₂` fails the logistic PDE
`∂ₜ u₂ + v(t) ∂ₓ u₂ = r(x, t)(q(x) - u₂)u₂`. -/
theorem errata_eq425_numerator_disproof :
    ∃ (v g q : ℝ → ℝ) (r Z₂ : ℝ → ℝ → ℝ) (x t : ℝ),
      Continuous v ∧ (∀ s ≥ 0, 0 < v s) ∧
      ContinuousOn (Function.uncurry r) (Ici 0 ×ˢ Ici 0) ∧ (∀ ξ ≥ 0, ∀ s ≥ 0, 0 < r ξ s) ∧
      (∀ y ≥ 0, DifferentiableAt ℝ g y ∧ 0 ≤ g y) ∧ g 0 = 0 ∧
      (∀ y ≥ 0, DifferentiableAt ℝ q y ∧ 0 < q y) ∧
      (∃ x₁ x₂, 0 ≤ x₁ ∧ 0 ≤ x₂ ∧ q x₁ ≠ q x₂) ∧
      (∀ p ∈ openCharacteristicRegion₂ v, DifferentiableAt ℝ (Function.uncurry Z₂) p) ∧
      (∀ s ≥ 0, Z₂ 0 s = 0) ∧
      (∀ p ∈ openCharacteristicRegion₂ v,
        let y₂ := inverseCumulativeVelocity v (cumulativeVelocity v p.2 - p.1)
        q y₂ ≠ g y₂ ∧
        g y₂ + (q y₂ - g y₂) * Real.exp (-Z₂ p.1 p.2) ≠ 0 ∧
        advectionOperator v Z₂ p.1 p.2 =
          r p.1 p.2 * q p.1 +
            (r p.1 p.2 * g y₂ * (q p.1 - g y₂)) / (q y₂ - g y₂) * Real.exp (Z₂ p.1 p.2)) ∧
      (x, t) ∈ openCharacteristicRegion₂ v ∧
      advectionOperator v Z₂ x t ≠ riccatiRhs₂ r v g q Z₂ x t ∧
      advectionOperator v (solD₂Var v g q Z₂) x t ≠
        localLogisticSource r q (solD₂Var v g q Z₂) x t := by
  let v : ℝ → ℝ := witnessV
  let g : ℝ → ℝ := errataInflow
  let q : ℝ → ℝ := errataCapacity
  let r : ℝ → ℝ → ℝ := errata425R
  let Z₂ : ℝ → ℝ → ℝ := fun ξ _ ↦ ξ
  let x : ℝ := 1 / 2
  let t : ℝ := 2
  have hD₂_all : ∀ p ∈ openCharacteristicRegion₂ v,
      let y₂ := inverseCumulativeVelocity v (cumulativeVelocity v p.2 - p.1)
      q y₂ ≠ g y₂ ∧
      g y₂ + (q y₂ - g y₂) * Real.exp (-Z₂ p.1 p.2) ≠ 0 ∧
      advectionOperator v Z₂ p.1 p.2 =
        r p.1 p.2 * q p.1 +
          (r p.1 p.2 * g y₂ * (q p.1 - g y₂)) / (q y₂ - g y₂) * Real.exp (Z₂ p.1 p.2) := by
    intro p hp
    have hp' := mem_openCharacteristicRegion₂_iff.mp hp
    rw [cumulativeVelocity_witnessV] at hp'
    have hy₂ : inverseCumulativeVelocity v (cumulativeVelocity v p.2 - p.1) = p.2 - p.1 := by
      rw [cumulativeVelocity_witnessV]
      exact inverseCumulativeVelocity_witnessV (sub_nonneg.mpr hp'.2.1.le)
    change q (inverseCumulativeVelocity v (cumulativeVelocity v p.2 - p.1)) ≠
        g (inverseCumulativeVelocity v (cumulativeVelocity v p.2 - p.1)) ∧
      g (inverseCumulativeVelocity v (cumulativeVelocity v p.2 - p.1)) +
          (q (inverseCumulativeVelocity v (cumulativeVelocity v p.2 - p.1)) -
            g (inverseCumulativeVelocity v (cumulativeVelocity v p.2 - p.1))) *
            Real.exp (-Z₂ p.1 p.2) ≠ 0 ∧
      advectionOperator v Z₂ p.1 p.2 =
        r p.1 p.2 * q p.1 +
          (r p.1 p.2 * g (inverseCumulativeVelocity v (cumulativeVelocity v p.2 - p.1)) *
            (q p.1 - g (inverseCumulativeVelocity v (cumulativeVelocity v p.2 - p.1)))) /
            (q (inverseCumulativeVelocity v (cumulativeVelocity v p.2 - p.1)) -
              g (inverseCumulativeVelocity v (cumulativeVelocity v p.2 - p.1))) *
            Real.exp (Z₂ p.1 p.2)
    rw [hy₂]
    refine ⟨errataCapacity_ne_errataInflow (p.2 - p.1) (p.2 - p.1),
      errata_denom_ne_zero (p.2 - p.1) (Z₂ p.1 p.2), ?_⟩
    rw [advection_errataZ₂ p.1 p.2]
    exact (errata425R_eq_one p.1 p.2).symm
  have hxt_mem : (x, t) ∈ openCharacteristicRegion₂ v := by
    rw [mem_openCharacteristicRegion₂_iff, cumulativeVelocity_witnessV]
    norm_num [x, t]
  have hy₂_xt : inverseCumulativeVelocity v (cumulativeVelocity v t - x) = t - x := by
    rw [cumulativeVelocity_witnessV]
    exact inverseCumulativeVelocity_witnessV (by norm_num [x, t])
  have hz_neq : advectionOperator v Z₂ x t ≠ riccatiRhs₂ r v g q Z₂ x t := by
    have h_eq := (hD₂_all (x, t) hxt_mem).2.2
    rw [h_eq, riccatiRhs₂_apply, hy₂_xt]
    intro heq
    have hsub_ne : q (t - x) - g (t - x) ≠ 0 :=
      (errataCapacity_sub_errataInflow_pos (t - x) (t - x)).ne'
    have hdiff_zero : r x t * g (t - x) * Real.exp (Z₂ x t) = 0 := by
      have hsub :
          (r x t * q x +
              (r x t * g (t - x) * (q x - g (t - x))) / (q (t - x) - g (t - x)) *
                Real.exp (Z₂ x t)) -
            (r x t * q x +
              (r x t * g (t - x) * (q x - q (t - x))) / (q (t - x) - g (t - x)) *
                Real.exp (Z₂ x t)) = 0 := sub_eq_zero.mpr heq
      have hident :
          (r x t * q x +
              (r x t * g (t - x) * (q x - g (t - x))) / (q (t - x) - g (t - x)) *
                Real.exp (Z₂ x t)) -
            (r x t * q x +
              (r x t * g (t - x) * (q x - q (t - x))) / (q (t - x) - g (t - x)) *
                Real.exp (Z₂ x t)) =
            r x t * g (t - x) * Real.exp (Z₂ x t) := by
        field_simp [hsub_ne]
        ring
      rwa [hident] at hsub
    have hpos : 0 < r x t * g (t - x) * Real.exp (Z₂ x t) :=
      mul_pos (mul_pos (errata425R_pos x t) (errataInflow_pos (by norm_num [x, t])))
        (Real.exp_pos _)
    linarith
  have hu_neq : advectionOperator v (solD₂Var v g q Z₂) x t ≠
      localLogisticSource r q (solD₂Var v g q Z₂) x t := by
    let y₂ : ℝ := t - x
    let N₀ : ℝ := q y₂ * g y₂
    let E₀ : ℝ := Real.exp (-x)
    let D₀ : ℝ := g y₂ + (q y₂ - g y₂) * E₀
    have hD₀_pos : 0 < D₀ :=
      add_pos_of_nonneg_of_pos (errataInflow_nonneg y₂)
        (mul_pos (errataCapacity_sub_errataInflow_pos y₂ y₂) (Real.exp_pos _))
    have hD₀_ne : D₀ ≠ 0 := hD₀_pos.ne'
    have hq_diff : DifferentiableAt ℝ q y₂ := errataCapacity_diff y₂
    have hg_diff : DifferentiableAt ℝ g y₂ := errataInflow_diff y₂
    have hN_diff : DifferentiableAt ℝ (fun y ↦ q y * g y) y₂ := hq_diff.fun_mul hg_diff
    have hD_diff : DifferentiableAt ℝ (fun y ↦ q y - g y) y₂ := hq_diff.fun_sub hg_diff
    let dN : ℝ := deriv (fun y ↦ q y * g y) y₂
    let dg : ℝ := deriv g y₂
    let dD : ℝ := deriv (fun y ↦ q y - g y) y₂
    have hu_eq_x : (fun ξ ↦ solD₂Var v g q Z₂ ξ t) =ᶠ[𝓝 x]
        fun ξ ↦ (q (t - ξ) * g (t - ξ)) /
          (g (t - ξ) + (q (t - ξ) - g (t - ξ)) * Real.exp (-ξ)) := by
      filter_upwards [Ioo_mem_nhds (by norm_num [x] : (0 : ℝ) < x)
        (by norm_num [x, t] : x < t)] with ξ hξ
      have hyξ : inverseCumulativeVelocity v (cumulativeVelocity v t - ξ) = t - ξ := by
        rw [cumulativeVelocity_witnessV]
        exact inverseCumulativeVelocity_witnessV (sub_nonneg.mpr hξ.2.le)
      rw [solD₂Var_apply, hyξ]
    have hu_eq_t : (fun s ↦ solD₂Var v g q Z₂ x s) =ᶠ[𝓝 t]
        fun s ↦ (q (s - x) * g (s - x)) / (g (s - x) + (q (s - x) - g (s - x)) * E₀) := by
      filter_upwards [Ioi_mem_nhds (by norm_num [x, t] : x < t)] with s hs
      have hys : inverseCumulativeVelocity v (cumulativeVelocity v s - x) = s - x := by
        rw [cumulativeVelocity_witnessV]
        exact inverseCumulativeVelocity_witnessV (sub_nonneg.mpr (mem_Ioi.mp hs).le)
      rw [solD₂Var_apply, hys]
    have hsub_x : HasDerivAt (fun ξ : ℝ ↦ t - ξ) (-1) x := by
      simpa using (hasDerivAt_const x t).fun_sub (hasDerivAt_id x)
    have hNx : HasDerivAt (fun ξ : ℝ ↦ q (t - ξ) * g (t - ξ)) (dN * (-1)) x := by
      simpa [Function.comp_def] using hN_diff.hasDerivAt.comp x hsub_x
    have hgx : HasDerivAt (fun ξ : ℝ ↦ g (t - ξ)) (dg * (-1)) x := by
      simpa [Function.comp_def] using hg_diff.hasDerivAt.comp x hsub_x
    have hsubD_x : HasDerivAt (fun ξ : ℝ ↦ q (t - ξ) - g (t - ξ)) (dD * (-1)) x := by
      simpa [Function.comp_def] using hD_diff.hasDerivAt.comp x hsub_x
    have hexp_x : HasDerivAt (fun ξ : ℝ ↦ Real.exp (-ξ)) (E₀ * (-1)) x :=
      (hasDerivAt_id x).neg.exp
    have hdenom_x :
        HasDerivAt (fun ξ : ℝ ↦ g (t - ξ) + (q (t - ξ) - g (t - ξ)) * Real.exp (-ξ))
          (dg * (-1) + (dD * (-1) * E₀ + (q y₂ - g y₂) * (E₀ * (-1)))) x :=
      hgx.add (hsubD_x.mul hexp_x)
    have hux : HasDerivAt (fun ξ ↦ solD₂Var v g q Z₂ ξ t)
        (((dN * (-1)) * D₀ -
            N₀ * (dg * (-1) + (dD * (-1) * E₀ + (q y₂ - g y₂) * (E₀ * (-1))))) /
          D₀ ^ 2) x :=
      (hNx.div hdenom_x hD₀_ne).congr_of_eventuallyEq hu_eq_x
    have hsub_t : HasDerivAt (fun s : ℝ ↦ s - x) 1 t := by
      simpa using (hasDerivAt_id t).sub_const x
    have hNt : HasDerivAt (fun s : ℝ ↦ q (s - x) * g (s - x)) (dN * 1) t := by
      simpa [Function.comp_def] using hN_diff.hasDerivAt.comp t hsub_t
    have hgt : HasDerivAt (fun s : ℝ ↦ g (s - x)) (dg * 1) t := by
      simpa [Function.comp_def] using hg_diff.hasDerivAt.comp t hsub_t
    have hsubD_t : HasDerivAt (fun s : ℝ ↦ q (s - x) - g (s - x)) (dD * 1) t := by
      simpa [Function.comp_def] using hD_diff.hasDerivAt.comp t hsub_t
    have hdenom_t :
        HasDerivAt (fun s : ℝ ↦ g (s - x) + (q (s - x) - g (s - x)) * E₀)
          (dg * 1 + dD * 1 * E₀) t :=
      hgt.add (hsubD_t.mul_const E₀)
    have hut : HasDerivAt (fun s ↦ solD₂Var v g q Z₂ x s)
        (((dN * 1) * D₀ - N₀ * (dg * 1 + dD * 1 * E₀)) / D₀ ^ 2) t :=
      (hNt.div hdenom_t hD₀_ne).congr_of_eventuallyEq hu_eq_t
    have hadvu :
        advectionOperator v (solD₂Var v g q Z₂) x t = N₀ * (q y₂ - g y₂) * E₀ / D₀ ^ 2 := by
      rw [advectionOperator_def, hut.deriv, hux.deriv]
      change (((dN * 1) * D₀ - N₀ * (dg * 1 + dD * 1 * E₀)) / D₀ ^ 2) +
          1 * (((dN * (-1)) * D₀ -
            N₀ * (dg * (-1) + (dD * (-1) * E₀ + (q y₂ - g y₂) * (E₀ * (-1))))) / D₀ ^ 2) =
        N₀ * (q y₂ - g y₂) * E₀ / D₀ ^ 2
      ring
    have hu_val : solD₂Var v g q Z₂ x t = N₀ / D₀ := by
      rw [solD₂Var_apply, hy₂_xt]
    rw [hadvu, localLogisticSource_apply, hu_val]
    intro heq
    have h_pdeZ := (hD₂_all (x, t) hxt_mem).2.2
    rw [advection_errataZ₂, hy₂_xt] at h_pdeZ
    have h_exp_cancel : Real.exp (Z₂ x t) * E₀ = 1 := by
      change Real.exp x * Real.exp (-x) = 1
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hsub_ne : q y₂ - g y₂ ≠ 0 := (errataCapacity_sub_errataInflow_pos y₂ y₂).ne'
    have h_mismatch :
        N₀ * (q y₂ - g y₂) * E₀ / D₀ ^ 2 - r x t * (q x - N₀ / D₀) * (N₀ / D₀) =
          (N₀ * r x t * g y₂ * (q y₂ - g y₂)) / D₀ ^ 2 := by
      have h1 : (1 : ℝ) =
          r x t * q x + (r x t * g y₂ * (q x - g y₂)) / (q y₂ - g y₂) * Real.exp (Z₂ x t) :=
        h_pdeZ
      calc
        N₀ * (q y₂ - g y₂) * E₀ / D₀ ^ 2 - r x t * (q x - N₀ / D₀) * (N₀ / D₀)
            = (N₀ * (q y₂ - g y₂) * E₀ *
                  (r x t * q x +
                    (r x t * g y₂ * (q x - g y₂)) / (q y₂ - g y₂) * Real.exp (Z₂ x t)) -
                r x t * (q x * D₀ - N₀) * N₀) / D₀ ^ 2 := by
              rw [← h1]
              field_simp [hD₀_ne]
        _ = (N₀ * r x t * ((q y₂ - g y₂) * q x * E₀ +
                g y₂ * (q x - g y₂) * (Real.exp (Z₂ x t) * E₀)) -
              r x t * (q x * D₀ - N₀) * N₀) / D₀ ^ 2 := by
              field_simp [hD₀_ne, hsub_ne]
        _ = (N₀ * r x t * g y₂ * (q y₂ - g y₂)) / D₀ ^ 2 := by
              rw [h_exp_cancel]
              dsimp [D₀, N₀]
              ring
    have h_zero : (N₀ * r x t * g y₂ * (q y₂ - g y₂)) / D₀ ^ 2 = 0 := by
      rw [← h_mismatch, sub_eq_zero.mpr heq]
    have h_pos : 0 < (N₀ * r x t * g y₂ * (q y₂ - g y₂)) / D₀ ^ 2 := by
      have hN_pos : 0 < N₀ :=
        mul_pos (errataCapacity_pos y₂) (errataInflow_pos (by norm_num [y₂, x, t]))
      exact div_pos (mul_pos (mul_pos (mul_pos hN_pos (errata425R_pos x t))
        (errataInflow_pos (by norm_num [y₂, x, t])))
        (errataCapacity_sub_errataInflow_pos y₂ y₂)) (sq_pos_of_pos hD₀_pos)
    linarith
  exact ⟨v, g, q, r, Z₂, x, t, continuous_const, fun _ _ ↦ zero_lt_one,
    errata425R_continuous.continuousOn, fun ξ _ s _ ↦ errata425R_pos ξ s,
    fun y _ ↦ ⟨errataInflow_diff y, errataInflow_nonneg y⟩, by simp [g, errataInflow],
    fun y _ ↦ ⟨errataCapacity_diff y, errataCapacity_pos y⟩,
    ⟨0, 1, le_rfl, zero_le_one, by norm_num [q, errataCapacity]⟩,
    fun _ _ ↦ differentiableAt_fst, fun _ _ ↦ rfl, hD₂_all, hxt_mem, hz_neq, hu_neq⟩

/-- Formal refutation of the numerator `q(y₁ + V(t)) - φ(y₁)` printed in Eq. (445)
(`Bratus2025.tex:445`): exhibits a globally smooth, strictly positive, non-constant-`q` witness
`(v, φ, q, r, Z₁, y₁, t)` with `φ 0 = 0`, `Z₁ ξ 0 = 0` for all `ξ ≥ 0`, global non-degeneracy on
`D₁°`, and exact satisfaction of the printed Eq. (445) Bernoulli ODE for
`w₁(τ) = exp(Z₁(y₁ + V(τ), τ))` for all `y₁ ≥ 0` and `s ≥ 0`, yet at `(y₁, t) = (1, 1)` with
`(y₁ + V(t), t) ∈ D₁°`, `Z₁` fails `riccatiRhs₁` and `solD₁Var v φ q Z₁` fails the logistic
PDE. -/
theorem errata_eq445_numerator_disproof :
    ∃ (v φ q : ℝ → ℝ) (r Z₁ : ℝ → ℝ → ℝ) (y₁ t : ℝ),
      Continuous v ∧ (∀ s ≥ 0, 0 < v s) ∧
      ContinuousOn (Function.uncurry r) (Ici 0 ×ˢ Ici 0) ∧ (∀ ξ ≥ 0, ∀ s ≥ 0, 0 < r ξ s) ∧
      (∀ y ≥ 0, DifferentiableAt ℝ φ y ∧ 0 ≤ φ y) ∧ φ 0 = 0 ∧
      (∀ y ≥ 0, DifferentiableAt ℝ q y ∧ 0 < q y) ∧
      (∃ x₁ x₂, 0 ≤ x₁ ∧ 0 ≤ x₂ ∧ q x₁ ≠ q x₂) ∧
      (∀ p ∈ openCharacteristicRegion₁ v, DifferentiableAt ℝ (Function.uncurry Z₁) p) ∧
      (∀ ξ ≥ 0, Z₁ ξ 0 = 0) ∧
      (∀ p ∈ openCharacteristicRegion₁ v,
        let y₁ := p.1 - cumulativeVelocity v p.2
        q y₁ ≠ φ y₁ ∧
        φ y₁ + (q y₁ - φ y₁) * Real.exp (-Z₁ p.1 p.2) ≠ 0) ∧
      (∀ y₁ ≥ 0, ∀ s ≥ 0,
        HasDerivAt (fun τ ↦ Real.exp (Z₁ (y₁ + cumulativeVelocity v τ) τ))
          (r (y₁ + cumulativeVelocity v s) s * q (y₁ + cumulativeVelocity v s) *
              Real.exp (Z₁ (y₁ + cumulativeVelocity v s) s) +
            r (y₁ + cumulativeVelocity v s) s * φ y₁ *
              ((q (y₁ + cumulativeVelocity v s) - φ y₁) / (q y₁ - φ y₁)) *
              (Real.exp (Z₁ (y₁ + cumulativeVelocity v s) s)) ^ 2) s) ∧
      0 ≤ y₁ ∧ 0 < t ∧
      (y₁ + cumulativeVelocity v t, t) ∈ openCharacteristicRegion₁ v ∧
      advectionOperator v Z₁ (y₁ + cumulativeVelocity v t) t ≠
        riccatiRhs₁ r v φ q Z₁ (y₁ + cumulativeVelocity v t) t ∧
      advectionOperator v (solD₁Var v φ q Z₁) (y₁ + cumulativeVelocity v t) t ≠
        localLogisticSource r q (solD₁Var v φ q Z₁) (y₁ + cumulativeVelocity v t) t := by
  let v : ℝ → ℝ := witnessV
  let φ : ℝ → ℝ := errataInflow
  let q : ℝ → ℝ := errataCapacity
  let r : ℝ → ℝ → ℝ := errata445R
  let Z₁ : ℝ → ℝ → ℝ := fun _ s ↦ s
  let y₁ : ℝ := 1
  let t : ℝ := 1
  have hD₁_nondeg : ∀ p ∈ openCharacteristicRegion₁ v,
      let y := p.1 - cumulativeVelocity v p.2
      q y ≠ φ y ∧ φ y + (q y - φ y) * Real.exp (-Z₁ p.1 p.2) ≠ 0 := by
    intro p _
    exact ⟨errataCapacity_ne_errataInflow _ _, errata_denom_ne_zero _ _⟩
  have h_bernoulli_all : ∀ y₁ ≥ 0, ∀ s ≥ 0,
      HasDerivAt (fun τ ↦ Real.exp (Z₁ (y₁ + cumulativeVelocity v τ) τ))
        (r (y₁ + cumulativeVelocity v s) s * q (y₁ + cumulativeVelocity v s) *
            Real.exp (Z₁ (y₁ + cumulativeVelocity v s) s) +
          r (y₁ + cumulativeVelocity v s) s * φ y₁ *
            ((q (y₁ + cumulativeVelocity v s) - φ y₁) / (q y₁ - φ y₁)) *
            (Real.exp (Z₁ (y₁ + cumulativeVelocity v s) s)) ^ 2) s := by
    intro y _ s _
    refine (Real.hasDerivAt_exp s).congr_deriv ?_
    rw [cumulativeVelocity_witnessV]
    have h1 :
        r (y + s) s * q (y + s) +
          r (y + s) s * φ y * ((q (y + s) - φ y) / (q y - φ y)) * Real.exp s = 1 := by
      simpa [r, q, φ, add_sub_cancel_right] using errata445R_eq_one (y + s) s
    change Real.exp s =
      r (y + s) s * q (y + s) * Real.exp s +
        r (y + s) s * φ y * ((q (y + s) - φ y) / (q y - φ y)) * (Real.exp s) ^ 2
    rw [show r (y + s) s * q (y + s) * Real.exp s +
          r (y + s) s * φ y * ((q (y + s) - φ y) / (q y - φ y)) * (Real.exp s) ^ 2 =
        Real.exp s *
          (r (y + s) s * q (y + s) +
            r (y + s) s * φ y * ((q (y + s) - φ y) / (q y - φ y)) * Real.exp s) by ring,
      h1, mul_one]
  have hx_val : y₁ + cumulativeVelocity v t = 2 := by
    rw [cumulativeVelocity_witnessV]
    norm_num [y₁, t]
  have hxt_mem : (y₁ + cumulativeVelocity v t, t) ∈ openCharacteristicRegion₁ v := by
    rw [hx_val, mem_openCharacteristicRegion₁_iff, cumulativeVelocity_witnessV]
    norm_num [t]
  have hz_neq : advectionOperator v Z₁ (y₁ + cumulativeVelocity v t) t ≠
      riccatiRhs₁ r v φ q Z₁ (y₁ + cumulativeVelocity v t) t := by
    rw [hx_val, advection_errataZ₁, riccatiRhs₁_apply, cumulativeVelocity_witnessV]
    intro heq
    have hsub_ne : q 1 - φ 1 ≠ 0 := (errataCapacity_sub_errataInflow_pos 1 1).ne'
    have h1 : r 2 1 * q 2 + r 2 1 * φ 1 * ((q 2 - φ 1) / (q 1 - φ 1)) * Real.exp 1 = 1 := by
      simpa [r, q, φ, show (2 : ℝ) - 1 = 1 by norm_num] using errata445R_eq_one 2 1
    have h21 : (2 : ℝ) - t = 1 := by norm_num [t]
    have heq1 :
        (1 : ℝ) = q 2 * r 2 1 + (r 2 1 * φ 1 * (q 2 - q 1)) / (q 1 - φ 1) * Real.exp 1 := by
      simpa [t, Z₁, h21] using heq
    have h_sub :
        (r 2 1 * q 2 + r 2 1 * φ 1 * ((q 2 - φ 1) / (q 1 - φ 1)) * Real.exp 1) -
          (q 2 * r 2 1 + (r 2 1 * φ 1 * (q 2 - q 1)) / (q 1 - φ 1) * Real.exp 1) =
          r 2 1 * φ 1 * Real.exp 1 := by
      field_simp [hsub_ne]
      ring
    rw [h1, ← heq1, sub_self] at h_sub
    have h_pos : 0 < r 2 1 * φ 1 * Real.exp 1 :=
      mul_pos (mul_pos (errata445R_pos 2 1) (errataInflow_pos one_ne_zero)) (Real.exp_pos _)
    linarith
  have hu_neq : advectionOperator v (solD₁Var v φ q Z₁) (y₁ + cumulativeVelocity v t) t ≠
      localLogisticSource r q (solD₁Var v φ q Z₁) (y₁ + cumulativeVelocity v t) t := by
    rw [hx_val]
    let N₀ : ℝ := q 1 * φ 1
    let E₀ : ℝ := Real.exp (-1 : ℝ)
    let D₀ : ℝ := φ 1 + (q 1 - φ 1) * E₀
    have hD₀_pos : 0 < D₀ :=
      add_pos_of_nonneg_of_pos (errataInflow_nonneg 1)
        (mul_pos (errataCapacity_sub_errataInflow_pos 1 1) (Real.exp_pos _))
    have hD₀_ne : D₀ ≠ 0 := hD₀_pos.ne'
    have hq_diff : DifferentiableAt ℝ q 1 := errataCapacity_diff 1
    have hφ_diff : DifferentiableAt ℝ φ 1 := errataInflow_diff 1
    have hN_diff : DifferentiableAt ℝ (fun y ↦ q y * φ y) 1 := hq_diff.fun_mul hφ_diff
    have hD_diff : DifferentiableAt ℝ (fun y ↦ q y - φ y) 1 := hq_diff.fun_sub hφ_diff
    let dN : ℝ := deriv (fun y ↦ q y * φ y) 1
    let dφ : ℝ := deriv φ 1
    let dD : ℝ := deriv (fun y ↦ q y - φ y) 1
    have h21 : (2 : ℝ) - 1 = 1 := by norm_num
    have hN21 : HasDerivAt (fun y ↦ q y * φ y) dN ((2 : ℝ) - 1) := by
      rw [h21]
      exact hN_diff.hasDerivAt
    have hφ21 : HasDerivAt φ dφ ((2 : ℝ) - 1) := by
      rw [h21]
      exact hφ_diff.hasDerivAt
    have hD21 : HasDerivAt (fun y ↦ q y - φ y) dD ((2 : ℝ) - 1) := by
      rw [h21]
      exact hD_diff.hasDerivAt
    have hD₀_ne21 : φ ((2 : ℝ) - 1) + (q ((2 : ℝ) - 1) - φ ((2 : ℝ) - 1)) * E₀ ≠ 0 := by
      rw [h21]
      exact hD₀_ne
    have hD₀_ne21' :
        φ ((2 : ℝ) - 1) + (q ((2 : ℝ) - 1) - φ ((2 : ℝ) - 1)) * Real.exp (-1) ≠ 0 := by
      rw [h21]
      exact hD₀_ne
    have hu_eq_x : (fun ξ ↦ solD₁Var v φ q Z₁ ξ t) =
        fun ξ ↦ (q (ξ - 1) * φ (ξ - 1)) / (φ (ξ - 1) + (q (ξ - 1) - φ (ξ - 1)) * E₀) := by
      ext ξ
      rw [solD₁Var_apply, cumulativeVelocity_witnessV]
    have hu_eq_t : (fun s ↦ solD₁Var v φ q Z₁ 2 s) =
        fun s ↦ (q (2 - s) * φ (2 - s)) /
          (φ (2 - s) + (q (2 - s) - φ (2 - s)) * Real.exp (-s)) := by
      ext s
      rw [solD₁Var_apply, cumulativeVelocity_witnessV]
    have hsub_x : HasDerivAt (fun ξ : ℝ ↦ ξ - 1) 1 2 := by
      simpa using (hasDerivAt_id (2 : ℝ)).sub_const (1 : ℝ)
    have hNx : HasDerivAt (fun ξ : ℝ ↦ q (ξ - 1) * φ (ξ - 1)) (dN * 1) 2 := by
      simpa [Function.comp_def] using hN21.comp (2 : ℝ) hsub_x
    have hφx : HasDerivAt (fun ξ : ℝ ↦ φ (ξ - 1)) (dφ * 1) 2 := by
      simpa [Function.comp_def] using hφ21.comp (2 : ℝ) hsub_x
    have hsubD_x : HasDerivAt (fun ξ : ℝ ↦ q (ξ - 1) - φ (ξ - 1)) (dD * 1) 2 := by
      simpa [Function.comp_def] using hD21.comp (2 : ℝ) hsub_x
    have hdenom_x :
        HasDerivAt (fun ξ : ℝ ↦ φ (ξ - 1) + (q (ξ - 1) - φ (ξ - 1)) * E₀)
          (dφ * 1 + dD * 1 * E₀) 2 :=
      hφx.add (hsubD_x.mul_const E₀)
    have hux_raw := hNx.div hdenom_x hD₀_ne21
    rw [h21] at hux_raw
    have hux : HasDerivAt (fun ξ ↦ solD₁Var v φ q Z₁ ξ t)
        (((dN * 1) * D₀ - N₀ * (dφ * 1 + dD * 1 * E₀)) / D₀ ^ 2) 2 := by
      rw [hu_eq_x]
      exact hux_raw
    have hsub_t : HasDerivAt (fun s : ℝ ↦ 2 - s) (-1) 1 := by
      simpa using (hasDerivAt_const (1 : ℝ) (2 : ℝ)).fun_sub (hasDerivAt_id (1 : ℝ))
    have hNt : HasDerivAt (fun s : ℝ ↦ q (2 - s) * φ (2 - s)) (dN * (-1)) 1 := by
      simpa [Function.comp_def] using hN21.comp (1 : ℝ) hsub_t
    have hφt : HasDerivAt (fun s : ℝ ↦ φ (2 - s)) (dφ * (-1)) 1 := by
      simpa [Function.comp_def] using hφ21.comp (1 : ℝ) hsub_t
    have hsubD_t : HasDerivAt (fun s : ℝ ↦ q (2 - s) - φ (2 - s)) (dD * (-1)) 1 := by
      simpa [Function.comp_def] using hD21.comp (1 : ℝ) hsub_t
    have hexp_t : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (E₀ * (-1)) 1 :=
      (hasDerivAt_id (1 : ℝ)).neg.exp
    have hdenom_t :
        HasDerivAt (fun s : ℝ ↦ φ (2 - s) + (q (2 - s) - φ (2 - s)) * Real.exp (-s))
          (dφ * (-1) + (dD * (-1) * E₀ + (q ((2 : ℝ) - 1) - φ ((2 : ℝ) - 1)) * (E₀ * (-1))))
          1 :=
      hφt.add (hsubD_t.mul hexp_t)
    have hut_raw := hNt.div hdenom_t hD₀_ne21'
    rw [h21] at hut_raw
    have hut : HasDerivAt (fun s ↦ solD₁Var v φ q Z₁ 2 s)
        (((dN * (-1)) * D₀ -
            N₀ * (dφ * (-1) + (dD * (-1) * E₀ + (q 1 - φ 1) * (E₀ * (-1))))) /
          D₀ ^ 2) 1 := by
      rw [hu_eq_t]
      exact hut_raw
    have hadvu :
        advectionOperator v (solD₁Var v φ q Z₁) 2 t = N₀ * (q 1 - φ 1) * E₀ / D₀ ^ 2 := by
      rw [advectionOperator_def]
      change deriv (fun s ↦ solD₁Var v φ q Z₁ 2 s) 1 +
          1 * deriv (fun ξ ↦ solD₁Var v φ q Z₁ ξ t) 2 =
        N₀ * (q 1 - φ 1) * E₀ / D₀ ^ 2
      rw [hut.deriv, hux.deriv]
      ring
    have hu_val : solD₁Var v φ q Z₁ 2 t = N₀ / D₀ := by
      rw [solD₁Var_apply, cumulativeVelocity_witnessV]
      change (q (2 - 1) * φ (2 - 1)) / (φ (2 - 1) + (q (2 - 1) - φ (2 - 1)) * Real.exp (-1)) =
        N₀ / D₀
      norm_num [N₀, D₀, E₀]
    rw [hadvu, localLogisticSource_apply, hu_val]
    intro heq
    have hsub_ne : q 1 - φ 1 ≠ 0 := (errataCapacity_sub_errataInflow_pos 1 1).ne'
    have h_exp_cancel : Real.exp 1 * E₀ = 1 := by
      dsimp [E₀]
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h_pdeZ :
        r 2 1 * q 2 + r 2 1 * φ 1 * ((q 2 - φ 1) / (q 1 - φ 1)) * Real.exp 1 = 1 := by
      simpa [r, q, φ, show (2 : ℝ) - 1 = 1 by norm_num] using errata445R_eq_one 2 1
    have h_mismatch :
        N₀ * (q 1 - φ 1) * E₀ / D₀ ^ 2 - r 2 t * (q 2 - N₀ / D₀) * (N₀ / D₀) =
          (N₀ * r 2 1 * φ 1 * (q 1 - φ 1)) / D₀ ^ 2 := by
      change N₀ * (q 1 - φ 1) * E₀ / D₀ ^ 2 - r 2 1 * (q 2 - N₀ / D₀) * (N₀ / D₀) =
        (N₀ * r 2 1 * φ 1 * (q 1 - φ 1)) / D₀ ^ 2
      have h_mul :
          N₀ * (q 1 - φ 1) * E₀ *
              (r 2 1 * q 2 + r 2 1 * φ 1 * ((q 2 - φ 1) / (q 1 - φ 1)) * Real.exp 1) =
            N₀ * (q 1 - φ 1) * E₀ := by
        rw [h_pdeZ, mul_one]
      calc
        N₀ * (q 1 - φ 1) * E₀ / D₀ ^ 2 - r 2 1 * (q 2 - N₀ / D₀) * (N₀ / D₀)
            = (N₀ * (q 1 - φ 1) * E₀ *
                  (r 2 1 * q 2 + r 2 1 * φ 1 * ((q 2 - φ 1) / (q 1 - φ 1)) * Real.exp 1) -
                r 2 1 * (q 2 * D₀ - N₀) * N₀) / D₀ ^ 2 := by
              rw [h_mul]
              field_simp [hD₀_ne]
        _ = (N₀ * r 2 1 * ((q 1 - φ 1) * q 2 * E₀ +
                φ 1 * (q 2 - φ 1) * (Real.exp 1 * E₀)) -
              r 2 1 * (q 2 * D₀ - N₀) * N₀) / D₀ ^ 2 := by
              field_simp [hD₀_ne, hsub_ne]
        _ = (N₀ * r 2 1 * φ 1 * (q 1 - φ 1)) / D₀ ^ 2 := by
              rw [h_exp_cancel]
              dsimp [D₀, N₀]
              ring
    have h_zero : (N₀ * r 2 1 * φ 1 * (q 1 - φ 1)) / D₀ ^ 2 = 0 := by
      rw [← h_mismatch, sub_eq_zero.mpr heq]
    have h_pos : 0 < (N₀ * r 2 1 * φ 1 * (q 1 - φ 1)) / D₀ ^ 2 := by
      have hN_pos : 0 < N₀ := mul_pos (errataCapacity_pos 1) (errataInflow_pos one_ne_zero)
      exact div_pos (mul_pos (mul_pos (mul_pos hN_pos (errata445R_pos 2 1))
        (errataInflow_pos one_ne_zero)) (errataCapacity_sub_errataInflow_pos 1 1))
        (sq_pos_of_pos hD₀_pos)
    linarith
  exact ⟨v, φ, q, r, Z₁, y₁, t, continuous_const, fun _ _ ↦ zero_lt_one,
    errata445R_continuous.continuousOn, fun ξ _ s _ ↦ errata445R_pos ξ s,
    fun y _ ↦ ⟨errataInflow_diff y, errataInflow_nonneg y⟩, by simp [φ, errataInflow],
    fun y _ ↦ ⟨errataCapacity_diff y, errataCapacity_pos y⟩,
    ⟨0, 1, le_rfl, zero_le_one, by norm_num [q, errataCapacity]⟩,
    fun _ _ ↦ differentiableAt_snd, fun _ _ ↦ rfl, hD₁_nondeg, h_bernoulli_all,
    zero_le_one, zero_lt_one, hxt_mem, hz_neq, hu_neq⟩

end Papers.arxiv_2512_08660
