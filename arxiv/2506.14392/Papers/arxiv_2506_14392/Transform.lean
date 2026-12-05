module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Gadjev, Parvan Parvanov, Rumen
   Uluchev, "Higher Order Approximation of Continuous Functions by a Modified Meyer-König and
   Zeller-Type Operator", arXiv:2506.14392, https://arxiv.org/abs/2506.14392. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14392.Defs

import Papers.arxiv_2506_14392.MKZOperators
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Baskakov-MKZ Transformation and Propositions 2.1–2.5 (`arXiv:2506.14392`)

Formalizes Section 2 of Gadjev, Parvanov, and Uluchev (`arXiv:2506.14392`):
- the change of variables `\sigma(x) = x / (1 - x)` and `\sigma^{-1}(\xi) = \xi / (1 + \xi)`,
  with the intertwining identities `\widetilde{D}(\mathcal{T} F) =
  \mathcal{T}(\widetilde{\mathcal{D}} F)` and `\widetilde{\mathcal{D}}(\mathcal{T}^{-1} f) =
  \mathcal{T}^{-1}(\widetilde{D} f)` (eqs. (2.3)–(2.4));
- Proposition 2.1 (eq. (2.5)): `\mathcal{T}` is a bijection from `W^2(w \psi)[0, \infty)` onto
  `W^2(\varphi)[0, 1)` preserving the `L_\infty` seminorm of the weighted second derivative;
- Propositions 2.2–2.4 (eqs. (2.7), (2.9), (2.11)): intertwining identities relating the MKZ,
  MKZ-GS, and modified MKZ-GS operators with the Baskakov, Finta Baskakov-GS, and modified
  Baskakov-GS operators;
- Proposition 2.5 (eqs. (2.12)–(2.14)): weighted uniform norm identities on `[0, 1)` and
  `[0, \infty)`, together with `supNormIco` and `essSupIco` identifications on `CB01`.
-/

namespace Papers.arxiv_2506_14392

public section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal

/-! ### 1. Change of Variables `sigmaMap` and `sigmaInv` -/

private theorem sigmaMap_eq_fun : sigmaMap = fun x : ℝ => x / (1 - x) :=
  funext sigmaMap_apply

private theorem sigmaInv_eq_fun : sigmaInv = fun x : ℝ => x / (1 + x) :=
  funext sigmaInv_apply

private theorem transformT_eq_fun (F : ℝ → ℝ) :
    transformT F = fun x : ℝ => (1 - x) * F (sigmaMap x) :=
  funext fun x => by simp [transformT_apply, sigmaMap_apply]

private theorem transformTInv_eq_fun (f : ℝ → ℝ) :
    transformTInv f = fun x : ℝ => (1 + x) * f (sigmaInv x) :=
  funext fun x => by simp [transformTInv_apply, sigmaInv_apply]

theorem sigmaMap_mem_Ici {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    sigmaMap x ∈ Set.Ici (0 : ℝ) := by
  rw [Set.mem_Ici, sigmaMap_apply]
  exact div_nonneg hx.1 (sub_nonneg.mpr hx.2.le)

theorem sigmaMap_mem_Ioi {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    sigmaMap x ∈ Set.Ioi (0 : ℝ) := by
  rw [Set.mem_Ioi, sigmaMap_apply]
  exact div_pos hx.1 (sub_pos.mpr hx.2)

theorem sigmaInv_mem_Ico {x : ℝ} (hx : x ∈ Set.Ici (0 : ℝ)) :
    sigmaInv x ∈ Set.Ico (0 : ℝ) 1 := by
  have h1 : (0 : ℝ) < 1 + x := by linarith [Set.mem_Ici.mp hx]
  rw [Set.mem_Ico, sigmaInv_apply]
  exact ⟨div_nonneg hx h1.le, (div_lt_one h1).mpr (by linarith)⟩

theorem sigmaInv_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) :
    sigmaInv x ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 : (0 : ℝ) < 1 + x := by linarith [Set.mem_Ioi.mp hx]
  rw [Set.mem_Ioo, sigmaInv_apply]
  exact ⟨div_pos hx h1, (div_lt_one h1).mpr (by linarith)⟩

theorem one_add_sigmaMap {x : ℝ} (hx : x ≠ 1) :
    1 + sigmaMap x = (1 - x)⁻¹ := by
  have hne : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  rw [sigmaMap_apply]; field_simp [hne]; ring

theorem one_sub_sigmaInv {x : ℝ} (hx : x ≠ -1) :
    1 - sigmaInv x = (1 + x)⁻¹ := by
  have hne : 1 + x ≠ 0 := by intro h; apply hx; linarith
  rw [sigmaInv_apply]; field_simp [hne]; ring

theorem weightW_sigmaMap {x : ℝ} (hx : x ≠ 1) :
    weightW (sigmaMap x) = 1 - x := by
  rw [weightW_apply, one_add_sigmaMap hx, inv_inv]

theorem transformT_eq_weightW_mul {F : ℝ → ℝ} {x : ℝ} (hx : x ≠ 1) :
    transformT F x = weightW (sigmaMap x) * F (sigmaMap x) := by
  rw [transformT_apply, ← sigmaMap_apply x, weightW_sigmaMap hx]

theorem sigmaInv_sigmaMap {x : ℝ} (hx : x ≠ 1) :
    sigmaInv (sigmaMap x) = x := by
  have hne : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  rw [sigmaInv_apply, one_add_sigmaMap hx, sigmaMap_apply]; field_simp [hne]

theorem sigmaMap_sigmaInv {x : ℝ} (hx : x ≠ -1) :
    sigmaMap (sigmaInv x) = x := by
  have hne : 1 + x ≠ 0 := by intro h; apply hx; linarith
  rw [sigmaMap_apply, one_sub_sigmaInv hx, sigmaInv_apply]; field_simp [hne]

theorem hasDerivAt_sigmaMap {x : ℝ} (hx : x ≠ 1) :
    HasDerivAt sigmaMap ((1 - x) ^ 2)⁻¹ x := by
  have hne : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have h1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have h2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := (hasDerivAt_id x).const_sub (1 : ℝ)
  have hd : HasDerivAt (fun t : ℝ => t / (1 - t)) ((1 * (1 - x) - x * -1) / (1 - x) ^ 2) x :=
    h1.div h2 hne
  rw [sigmaMap_eq_fun]
  convert hd using 1
  field_simp [hne]; ring

theorem hasDerivAt_sigmaInv {x : ℝ} (hx : x ≠ -1) :
    HasDerivAt sigmaInv ((1 + x) ^ 2)⁻¹ x := by
  have hne : 1 + x ≠ 0 := by intro h; apply hx; linarith
  have h1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have h2 : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add (1 : ℝ)
  have hd : HasDerivAt (fun t : ℝ => t / (1 + t)) ((1 * (1 + x) - x * 1) / (1 + x) ^ 2) x :=
    h1.div h2 hne
  rw [sigmaInv_eq_fun]
  convert hd using 1
  field_simp [hne]; ring

theorem transformT_transformTInv {f : ℝ → ℝ} {x : ℝ} (hx : x ≠ 1) :
    transformT (transformTInv f) x = f x := by
  have hne : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  rw [transformT_apply, ← sigmaMap_apply x, transformTInv_apply, ← sigmaInv_apply,
      one_add_sigmaMap hx, sigmaInv_sigmaMap hx]
  field_simp [hne]

theorem transformTInv_transformT {F : ℝ → ℝ} {x : ℝ} (hx : x ≠ -1) :
    transformTInv (transformT F) x = F x := by
  have hne : 1 + x ≠ 0 := by intro h; apply hx; linarith
  rw [transformTInv_apply, ← sigmaInv_apply x, transformT_apply, ← sigmaMap_apply,
      one_sub_sigmaInv hx, sigmaMap_sigmaInv hx]
  field_simp [hne]

theorem sigmaMap_image_Ioo : sigmaMap '' Set.Ioo (0 : ℝ) 1 = Set.Ioi (0 : ℝ) := by
  ext y
  exact ⟨fun ⟨_, hx, h⟩ => h ▸ sigmaMap_mem_Ioi hx,
    fun hy => ⟨sigmaInv y, sigmaInv_mem_Ioo hy,
      sigmaMap_sigmaInv (by linarith [Set.mem_Ioi.mp hy])⟩⟩

theorem sigmaMap_image_Ico : sigmaMap '' Set.Ico (0 : ℝ) 1 = Set.Ici (0 : ℝ) := by
  ext y
  exact ⟨fun ⟨_, hx, h⟩ => h ▸ sigmaMap_mem_Ici hx,
    fun hy => ⟨sigmaInv y, sigmaInv_mem_Ico hy,
      sigmaMap_sigmaInv (by linarith [Set.mem_Ici.mp hy])⟩⟩

theorem sigmaInv_image_Ioi : sigmaInv '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
  ext x
  exact ⟨fun ⟨_, hy, h⟩ => h ▸ sigmaInv_mem_Ioo hy,
    fun hx => ⟨sigmaMap x, sigmaMap_mem_Ioi hx, sigmaInv_sigmaMap hx.2.ne⟩⟩

theorem sigmaInv_image_Ici : sigmaInv '' Set.Ici (0 : ℝ) = Set.Ico (0 : ℝ) 1 := by
  ext x
  exact ⟨fun ⟨_, hy, h⟩ => h ▸ sigmaInv_mem_Ico hy,
    fun hx => ⟨sigmaMap x, sigmaMap_mem_Ici hx, sigmaInv_sigmaMap hx.2.ne⟩⟩

private theorem sigmaMap_strictMonoOn : StrictMonoOn sigmaMap (Set.Iio (1 : ℝ)) := by
  intro x hx y hy hxy
  rw [sigmaMap_apply, sigmaMap_apply, div_lt_div_iff₀ (sub_pos.mpr hx) (sub_pos.mpr hy)]
  nlinarith

private theorem sigmaInv_strictMonoOn : StrictMonoOn sigmaInv (Set.Ioi (-1 : ℝ)) := by
  intro x hx y hy hxy
  rw [sigmaInv_apply, sigmaInv_apply,
      div_lt_div_iff₀ (by linarith [Set.mem_Ioi.mp hx]) (by linarith [Set.mem_Ioi.mp hy])]
  nlinarith

private theorem sigmaMap_lipschitzOnWith {a b : ℝ} (hb : b < 1) :
    LipschitzOnWith (Real.toNNReal ((1 - b) ^ 2)⁻¹) sigmaMap (Set.Icc a b) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have hy1 : 0 < 1 - y := by linarith [hy.2]
  have hb1 : 0 < 1 - b := sub_pos.mpr hb
  have hdiff : sigmaMap x - sigmaMap y = (x - y) / ((1 - x) * (1 - y)) := by
    rw [sigmaMap_apply, sigmaMap_apply]; field_simp [hx1.ne', hy1.ne']; ring
  rw [Real.dist_eq, Real.dist_eq, hdiff, abs_div, abs_of_pos (mul_pos hx1 hy1),
      Real.coe_toNNReal _ (by positivity), div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_right (inv_anti₀ (sq_pos_of_pos hb1) ?_) (abs_nonneg _)
  nlinarith [hx.2, hy.2]

private theorem sigmaInv_lipschitzOnWith :
    LipschitzOnWith 1 sigmaInv (Set.Ici (0 : ℝ)) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have hx1 : (1 : ℝ) ≤ 1 + x := by linarith [Set.mem_Ici.mp hx]
  have hy1 : (1 : ℝ) ≤ 1 + y := by linarith [Set.mem_Ici.mp hy]
  have hpos : 0 < (1 + x) * (1 + y) := by positivity
  have hdiff : sigmaInv x - sigmaInv y = (x - y) / ((1 + x) * (1 + y)) := by
    rw [sigmaInv_apply, sigmaInv_apply]
    field_simp [(by linarith : 1 + x ≠ 0), (by linarith : 1 + y ≠ 0)]; ring
  rw [Real.dist_eq, Real.dist_eq, hdiff, abs_div, abs_of_pos hpos, NNReal.coe_one, one_mul]
  exact div_le_self (abs_nonneg _) (by nlinarith)

/-! ### 2. Differential Operator Intertwining (Eqs. (2.3)–(2.4)) -/

theorem hasDerivAt_transformT {F : ℝ → ℝ} {d x : ℝ}
    (hF : HasDerivAt F d (sigmaMap x)) (hx : x ≠ 1) :
    HasDerivAt (transformT F) (-F (sigmaMap x) + (1 - x)⁻¹ * d) x := by
  have hne : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := (hasDerivAt_id x).const_sub (1 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ => F (sigmaMap t)) (d * ((1 - x) ^ 2)⁻¹) x :=
    hF.comp x (hasDerivAt_sigmaMap hx)
  rw [transformT_eq_fun]
  convert h1.mul h2 using 1
  field_simp [hne]

theorem hasDerivAt_transformTInv {f : ℝ → ℝ} {d x : ℝ}
    (hf : HasDerivAt f d (sigmaInv x)) (hx : x ≠ -1) :
    HasDerivAt (transformTInv f) (f (sigmaInv x) + (1 + x)⁻¹ * d) x := by
  have hne : 1 + x ≠ 0 := by intro h; apply hx; linarith
  have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add (1 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ => f (sigmaInv t)) (d * ((1 + x) ^ 2)⁻¹) x :=
    hf.comp x (hasDerivAt_sigmaInv hx)
  rw [transformTInv_eq_fun]
  convert h1.mul h2 using 1
  field_simp [hne]

theorem hasDerivAt_deriv_transformT {F : ℝ → ℝ} {d2 x : ℝ}
    (hF1 : ∀ᶠ y in 𝓝 (sigmaMap x), DifferentiableAt ℝ F y)
    (hF2 : HasDerivAt (deriv F) d2 (sigmaMap x)) (hx : x ≠ 1) :
    HasDerivAt (deriv (transformT F)) ((1 - x)⁻¹ ^ 3 * d2) x := by
  have hne : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have hderiv_ev : deriv (transformT F) =ᶠ[𝓝 x]
      fun t => -F (sigmaMap t) + (1 - t)⁻¹ * deriv F (sigmaMap t) := by
    filter_upwards [(hasDerivAt_sigmaMap hx).continuousAt.eventually hF1,
      isOpen_ne.mem_nhds hx] with t ht ht1
    exact (hasDerivAt_transformT ht.hasDerivAt ht1).deriv
  have hA : HasDerivAt (fun t => -F (sigmaMap t))
      (-(deriv F (sigmaMap x) * ((1 - x) ^ 2)⁻¹)) x :=
    (hF1.self_of_nhds.hasDerivAt.comp x (hasDerivAt_sigmaMap hx)).neg
  have hinv : HasDerivAt (fun t : ℝ => (1 - t)⁻¹) (((1 - x) ^ 2)⁻¹) x := by
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := (hasDerivAt_id x).const_sub (1 : ℝ)
    have hi : HasDerivAt (fun t : ℝ => (1 - t)⁻¹) (-(-1) / (1 - x) ^ 2) x := hsub.inv hne
    convert hi using 1
    field_simp [hne]
  have hB : HasDerivAt (fun t => (1 - t)⁻¹ * deriv F (sigmaMap t))
      (((1 - x) ^ 2)⁻¹ * deriv F (sigmaMap x) +
        (1 - x)⁻¹ * (d2 * ((1 - x) ^ 2)⁻¹)) x :=
    hinv.mul (hF2.comp x (hasDerivAt_sigmaMap hx))
  convert (hA.add hB).congr_of_eventuallyEq hderiv_ev using 1
  field_simp [hne]; ring

theorem hasDerivAt_deriv_transformTInv {f : ℝ → ℝ} {d2 x : ℝ}
    (hf1 : ∀ᶠ y in 𝓝 (sigmaInv x), DifferentiableAt ℝ f y)
    (hf2 : HasDerivAt (deriv f) d2 (sigmaInv x)) (hx : x ≠ -1) :
    HasDerivAt (deriv (transformTInv f)) ((1 + x)⁻¹ ^ 3 * d2) x := by
  have hne : 1 + x ≠ 0 := by intro h; apply hx; linarith
  have hderiv_ev : deriv (transformTInv f) =ᶠ[𝓝 x]
      fun t => f (sigmaInv t) + (1 + t)⁻¹ * deriv f (sigmaInv t) := by
    filter_upwards [(hasDerivAt_sigmaInv hx).continuousAt.eventually hf1,
      isOpen_ne.mem_nhds hx] with t ht ht1
    exact (hasDerivAt_transformTInv ht.hasDerivAt ht1).deriv
  have hA : HasDerivAt (fun t => f (sigmaInv t))
      (deriv f (sigmaInv x) * ((1 + x) ^ 2)⁻¹) x :=
    hf1.self_of_nhds.hasDerivAt.comp x (hasDerivAt_sigmaInv hx)
  have hinv : HasDerivAt (fun t : ℝ => (1 + t)⁻¹) (-((1 + x) ^ 2)⁻¹) x := by
    have hadd : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add (1 : ℝ)
    have hi : HasDerivAt (fun t : ℝ => (1 + t)⁻¹) (-(1 : ℝ) / (1 + x) ^ 2) x := hadd.inv hne
    convert hi using 1
    field_simp [hne]
  have hB : HasDerivAt (fun t => (1 + t)⁻¹ * deriv f (sigmaInv t))
      ((-((1 + x) ^ 2)⁻¹) * deriv f (sigmaInv x) +
        (1 + x)⁻¹ * (d2 * ((1 + x) ^ 2)⁻¹)) x :=
    hinv.mul (hf2.comp x (hasDerivAt_sigmaInv hx))
  convert (hA.add hB).congr_of_eventuallyEq hderiv_ev using 1
  field_simp [hne]; ring

/-- Differential intertwining eq. (2.3):
`\widetilde{D}(\mathcal{T} F) = \mathcal{T}(\widetilde{\mathcal{D}} F)`
at `x \in (0, 1)` where `F` is differentiable nearby and `F'` is differentiable at `\sigma(x)`. -/
theorem wD_transformT_eq {F : ℝ → ℝ} {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hF1 : ∀ᶠ y in 𝓝 (sigmaMap x), DifferentiableAt ℝ F y)
    (hF2 : DifferentiableAt ℝ (deriv F) (sigmaMap x)) :
    wD (transformT F) x = transformT (wcD F) x := by
  have hx1 : x ≠ 1 := hx.2.ne
  have hne : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have hd2 := (hasDerivAt_deriv_transformT hF1 hF2.hasDerivAt hx1).deriv
  rw [wD_apply, transformT_apply, ← sigmaMap_apply x, wcD_apply, phiWeight_apply, psiWeight_apply,
      hd2, one_add_sigmaMap hx1, sigmaMap_apply]
  field_simp [hne]

/-- Differential intertwining eq. (2.4):
`\widetilde{\mathcal{D}}(\mathcal{T}^{-1} f) = \mathcal{T}^{-1}(\widetilde{D} f)`
at `\xi \in (0, \infty)` where `f` is differentiable nearby and `f'` is differentiable at
`\sigma^{-1}(\xi)`. -/
theorem wcD_transformTInv_eq {f : ℝ → ℝ} {x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ))
    (hf1 : ∀ᶠ y in 𝓝 (sigmaInv x), DifferentiableAt ℝ f y)
    (hf2 : DifferentiableAt ℝ (deriv f) (sigmaInv x)) :
    wcD (transformTInv f) x = transformTInv (wD f) x := by
  have hx1 : x ≠ -1 := by linarith [Set.mem_Ioi.mp hx]
  have hne : 1 + x ≠ 0 := by linarith [Set.mem_Ioi.mp hx]
  have hd2 := (hasDerivAt_deriv_transformTInv hf1 hf2.hasDerivAt hx1).deriv
  rw [wcD_apply, transformTInv_apply, ← sigmaInv_apply x, wD_apply, psiWeight_apply,
      phiWeight_apply, hd2, one_sub_sigmaInv hx1, sigmaInv_apply]
  field_simp [hne]

/-! ### 3. Local Absolute Continuity, Measure Preservation, and Proposition 2.1 -/

private theorem differentiableAt_of_locallyAC_deriv {u : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hu : LocallyAbsolutelyContinuousOn u U) (hdu : LocallyAbsolutelyContinuousOn (deriv u) U)
    {x : ℝ} (hx : x ∈ U) : DifferentiableAt ℝ u x := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
  have hsub : Set.Icc (x - r / 2) (x + r / 2) ⊆ U := fun y hy =>
    hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
  have hle : x - r / 2 ≤ x + r / 2 := by linarith
  have hu_ac := locallyAbsolutelyContinuousOn_iff.mp hu hle hsub
  have hcont : ContinuousOn (deriv u) (Set.Icc (x - r / 2) (x + r / 2)) := by
    have h := (locallyAbsolutelyContinuousOn_iff.mp hdu hle hsub).continuousOn
    rwa [Set.uIcc_of_le hle] at h
  have hnhds : Set.Icc (x - r / 2) (x + r / 2) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  have hcont_at : ContinuousAt (deriv u) x :=
    (hcont x ⟨by linarith, by linarith⟩).continuousAt hnhds
  have hint : IntervalIntegrable (deriv u) volume (x - r / 2) x :=
    (hcont.mono (Set.Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc (by linarith)
  have hmeas : StronglyMeasurableAtFilter (deriv u) (𝓝 x) volume :=
    AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
      (hcont.aestronglyMeasurable measurableSet_Icc) hnhds
  have hd_int :=
    (intervalIntegral.integral_hasDerivAt_right hint hmeas hcont_at).const_add (u (x - r / 2))
  have heq : u =ᶠ[𝓝 x] fun y => u (x - r / 2) + ∫ t in (x - r / 2)..y, deriv u t := by
    filter_upwards [hnhds] with y hy
    have hsub' : Set.uIcc (x - r / 2) y ⊆ Set.uIcc (x - r / 2) (x + r / 2) := by
      rw [Set.uIcc_of_le hy.1, Set.uIcc_of_le hle]
      exact Set.Icc_subset_Icc_right hy.2
    linarith [(hu_ac.mono hsub').integral_deriv_eq_sub]
  exact (hd_int.congr_of_eventuallyEq heq).differentiableAt

private theorem ae_differentiableAt_Ioo_of_locallyAC {u : ℝ → ℝ}
    (hu : LocallyAbsolutelyContinuousOn u (Set.Ioo (0 : ℝ) 1)) :
    ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), DifferentiableAt ℝ u x := by
  have hall : ∀ n : ℕ, ∀ᵐ x : ℝ,
      x ∈ Set.Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) → DifferentiableAt ℝ u x := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
    have h13 : 1 / ((n : ℝ) + 3) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hle : 1 / ((n : ℝ) + 3) ≤ 1 - 1 / ((n : ℝ) + 3) := by linarith
    have hsub : Set.Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) ⊆ Set.Ioo (0 : ℝ) 1 :=
      fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h := (locallyAbsolutelyContinuousOn_iff.mp hu hle hsub).ae_differentiableAt
    rwa [Set.uIcc_of_le hle] at h
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [ae_all_iff.mpr hall] with x hx hxIoo
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / x) (1 / (1 - x)))
  have h1 : 1 / x < (n : ℝ) + 3 := by linarith [le_max_left (1 / x) (1 / (1 - x))]
  have h2 : 1 / (1 - x) < (n : ℝ) + 3 := by linarith [le_max_right (1 / x) (1 / (1 - x))]
  have hn3 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  refine hx n ⟨(div_le_iff₀ hn3).mpr (by linarith [(div_lt_iff₀ hxIoo.1).mp h1]), ?_⟩
  have hle' : 1 / ((n : ℝ) + 3) ≤ 1 - x :=
    (div_le_iff₀ hn3).mpr (by linarith [(div_lt_iff₀ (sub_pos.mpr hxIoo.2)).mp h2])
  linarith

private theorem ae_differentiableAt_Ioi_of_locallyAC {u : ℝ → ℝ}
    (hu : LocallyAbsolutelyContinuousOn u (Set.Ioi (0 : ℝ))) :
    ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), DifferentiableAt ℝ u x := by
  have hall : ∀ n : ℕ, ∀ᵐ x : ℝ,
      x ∈ Set.Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) → DifferentiableAt ℝ u x := by
    intro n
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hle : 1 / ((n : ℝ) + 1) ≤ (n : ℝ) + 1 :=
      (div_le_iff₀ hn1).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    have hsub : Set.Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) ⊆ Set.Ioi (0 : ℝ) :=
      fun x hx => lt_of_lt_of_le (by positivity) hx.1
    have h := (locallyAbsolutelyContinuousOn_iff.mp hu hle hsub).ae_differentiableAt
    rwa [Set.uIcc_of_le hle] at h
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [ae_all_iff.mpr hall] with x hx hxIoi
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / x) x)
  have h1 : 1 / x < (n : ℝ) + 1 := by linarith [le_max_left (1 / x) x]
  have h2 : x < (n : ℝ) + 1 := by linarith [le_max_right (1 / x) x]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  exact hx n ⟨(div_le_iff₀ hn1).mpr (by linarith [(div_lt_iff₀ hxIoi).mp h1]), h2.le⟩

private theorem measurable_sigmaMap : Measurable sigmaMap := by
  rw [sigmaMap_eq_fun]; exact measurable_id.div (measurable_const.sub measurable_id)

private theorem measurable_sigmaInv : Measurable sigmaInv := by
  rw [sigmaInv_eq_fun]; exact measurable_id.div (measurable_const.add measurable_id)

private theorem quasiMeasurePreserving_sigmaMap :
    QuasiMeasurePreserving sigmaMap
      (volume.restrict (Set.Ico (0 : ℝ) 1)) (volume.restrict (Set.Ici (0 : ℝ))) := by
  refine ⟨measurable_sigmaMap.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hzero => ?_⟩
  rw [Measure.map_apply measurable_sigmaMap hs,
      Measure.restrict_congr_set Ioo_ae_eq_Ico.symm,
      Measure.restrict_apply (hs.preimage measurable_sigmaMap)]
  have heq : sigmaMap ⁻¹' s ∩ Set.Ioo (0 : ℝ) 1 = sigmaInv '' (s ∩ Set.Ioi (0 : ℝ)) := by
    ext x
    refine ⟨fun ⟨hxs, hx⟩ => ⟨sigmaMap x, ⟨hxs, sigmaMap_mem_Ioi hx⟩, sigmaInv_sigmaMap hx.2.ne⟩,
      fun ⟨y, ⟨hys, hy⟩, h⟩ => h ▸ ⟨?_, sigmaInv_mem_Ioo hy⟩⟩
    change sigmaMap (sigmaInv y) ∈ s
    rwa [sigmaMap_sigmaInv (by linarith [Set.mem_Ioi.mp hy])]
  rw [heq]
  have hvol0 : volume (s ∩ Set.Ioi (0 : ℝ)) = 0 := by
    rw [Measure.restrict_apply hs] at hzero
    exact measure_mono_null (Set.inter_subset_inter_right s Set.Ioi_subset_Ici_self) hzero
  have hlin := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    (s := s ∩ Set.Ioi (0 : ℝ)) (hs.inter measurableSet_Ioi)
    (f := sigmaInv) (f' := fun y => ((1 + y) ^ 2)⁻¹)
    (fun y hy => (hasDerivAt_sigmaInv (by linarith [Set.mem_Ioi.mp hy.2])).hasDerivWithinAt)
    (sigmaInv_strictMonoOn.injOn.mono fun y hy =>
      Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp hy.2]))
    (fun _ => (1 : ℝ≥0∞))
  simpa [hlin, setLIntegral_measure_zero _ _ hvol0] using hlin

private theorem quasiMeasurePreserving_sigmaInv :
    QuasiMeasurePreserving sigmaInv
      (volume.restrict (Set.Ici (0 : ℝ))) (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  refine ⟨measurable_sigmaInv.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hzero => ?_⟩
  rw [Measure.map_apply measurable_sigmaInv hs,
      Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
      Measure.restrict_apply (hs.preimage measurable_sigmaInv)]
  have heq : sigmaInv ⁻¹' s ∩ Set.Ioi (0 : ℝ) = sigmaMap '' (s ∩ Set.Ioo (0 : ℝ) 1) := by
    ext y
    refine ⟨fun ⟨hys, hy⟩ => ⟨sigmaInv y, ⟨hys, sigmaInv_mem_Ioo hy⟩,
        sigmaMap_sigmaInv (by linarith [Set.mem_Ioi.mp hy])⟩,
      fun ⟨x, ⟨hxs, hx⟩, h⟩ => h ▸ ⟨?_, sigmaMap_mem_Ioi hx⟩⟩
    change sigmaInv (sigmaMap x) ∈ s
    rwa [sigmaInv_sigmaMap hx.2.ne]
  rw [heq]
  have hvol0 : volume (s ∩ Set.Ioo (0 : ℝ) 1) = 0 := by
    rw [Measure.restrict_apply hs] at hzero
    exact measure_mono_null (Set.inter_subset_inter_right s Set.Ioo_subset_Ico_self) hzero
  have hlin := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    (s := s ∩ Set.Ioo (0 : ℝ) 1) (hs.inter measurableSet_Ioo)
    (f := sigmaMap) (f' := fun x => ((1 - x) ^ 2)⁻¹)
    (fun x hx => (hasDerivAt_sigmaMap hx.2.2.ne).hasDerivWithinAt)
    (sigmaMap_strictMonoOn.injOn.mono fun x hx => hx.2.2)
    (fun _ => (1 : ℝ≥0∞))
  simpa [hlin, setLIntegral_measure_zero _ _ hvol0] using hlin

/-- Almost-everywhere version of eq. (2.3) for `F \in W^2(w \psi)[0, \infty)`. -/
theorem wD_transformT_ae_eq {F : ℝ → ℝ} (hF : InW2WPsi F) :
    ∀ᵐ x ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      wD (transformT F) x = transformT (wcD F) x := by
  rw [inW2WPsi_iff] at hF
  have hF_diff : ∀ y ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ F y := fun y hy =>
    differentiableAt_of_locallyAC_deriv isOpen_Ioi hF.2.1 hF.2.2.1 hy
  have hF2_ae : ∀ᵐ y ∂(volume.restrict (Set.Ici (0 : ℝ))), DifferentiableAt ℝ (deriv F) y := by
    rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    exact ae_differentiableAt_Ioi_of_locallyAC hF.2.2.1
  have hIoo : ∀ᵐ x ∂(volume.restrict (Set.Ico (0 : ℝ) 1)), x ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]; exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [quasiMeasurePreserving_sigmaMap.ae hF2_ae, hIoo] with x hx2 hxIoo
  refine wD_transformT_eq hxIoo ?_ hx2
  filter_upwards [isOpen_Ioi.mem_nhds (sigmaMap_mem_Ioi hxIoo)] with y hy
  exact hF_diff y hy

/-- Almost-everywhere version of eq. (2.4) for `f \in W^2(\varphi)[0, 1)`. -/
theorem wcD_transformTInv_ae_eq {f : ℝ → ℝ} (hf : InW2Phi f) :
    ∀ᵐ x ∂(volume.restrict (Set.Ici (0 : ℝ))),
      wcD (transformTInv f) x = transformTInv (wD f) x := by
  rw [inW2Phi_iff] at hf
  have hf_diff : ∀ y ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ f y := fun y hy =>
    differentiableAt_of_locallyAC_deriv isOpen_Ioo hf.2.1 hf.2.2.1 hy
  have hf2_ae : ∀ᵐ y ∂(volume.restrict (Set.Ico (0 : ℝ) 1)), DifferentiableAt ℝ (deriv f) y := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]
    exact ae_differentiableAt_Ioo_of_locallyAC hf.2.2.1
  have hIoi : ∀ᵐ x ∂(volume.restrict (Set.Ici (0 : ℝ))), x ∈ Set.Ioi (0 : ℝ) := by
    rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]; exact ae_restrict_mem measurableSet_Ioi
  filter_upwards [quasiMeasurePreserving_sigmaInv.ae hf2_ae, hIoi] with x hx2 hxIoi
  refine wcD_transformTInv_eq hxIoi ?_ hx2
  filter_upwards [isOpen_Ioo.mem_nhds (sigmaInv_mem_Ioo hxIoi)] with y hy
  exact hf_diff y hy

private theorem ac_comp_of_strictMono_lipschitz {g φ : ℝ → ℝ} {a b : ℝ} {K : ℝ≥0}
    (hab : a ≤ b) (hmono : StrictMonoOn φ (Set.Icc a b))
    (hlip : LipschitzOnWith K φ (Set.Icc a b))
    (hg : AbsolutelyContinuousOnInterval g (φ a) (φ b)) :
    AbsolutelyContinuousOnInterval (g ∘ φ) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hg ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδ_prop⟩ := hg ε hε
  refine ⟨δ / ((K : ℝ) + 1), by positivity, fun E hE hlen => ?_⟩
  have hφab : φ a ≤ φ b :=
    hmono.monotoneOn (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  let E' : ℕ × (ℕ → ℝ × ℝ) := (E.1, fun i => (φ (E.2 i).1, φ (E.2 i).2))
  have hmin : ∀ {p q : ℝ}, p ∈ Set.Icc a b → q ∈ Set.Icc a b →
      min (φ p) (φ q) = φ (min p q) := fun {p q} hp hq => by
    rcases le_total p q with h | h
    · rw [min_eq_left h, min_eq_left (hmono.monotoneOn hp hq h)]
    · rw [min_eq_right h, min_eq_right (hmono.monotoneOn hq hp h)]
  have hmax : ∀ {p q : ℝ}, p ∈ Set.Icc a b → q ∈ Set.Icc a b →
      max (φ p) (φ q) = φ (max p q) := fun {p q} hp hq => by
    rcases le_total p q with h | h
    · rw [max_eq_right h, max_eq_right (hmono.monotoneOn hp hq h)]
    · rw [max_eq_left h, max_eq_left (hmono.monotoneOn hq hp h)]
  have hE'_mem : E' ∈ AbsolutelyContinuousOnInterval.disjWithin (φ a) (φ b) := by
    refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_⟩
    · have hmem := hE.1 i hi
      rw [Set.uIcc_of_le hab] at hmem; rw [Set.uIcc_of_le hφab]
      exact ⟨⟨hmono.monotoneOn (Set.left_mem_Icc.mpr hab) hmem.1 hmem.1.1,
              hmono.monotoneOn hmem.1 (Set.right_mem_Icc.mpr hab) hmem.1.2⟩,
             ⟨hmono.monotoneOn (Set.left_mem_Icc.mpr hab) hmem.2 hmem.2.1,
              hmono.monotoneOn hmem.2 (Set.right_mem_Icc.mpr hab) hmem.2.2⟩⟩
    · change Disjoint (Set.uIoc (φ (E.2 i).1) (φ (E.2 i).2))
        (Set.uIoc (φ (E.2 j).1) (φ (E.2 j).2))
      rw [Set.disjoint_left]
      intro y hyi hyj
      have hmi := hE.1 i hi; have hmj := hE.1 j hj
      rw [Set.uIcc_of_le hab] at hmi hmj
      change y ∈ Set.Ioc (min (φ (E.2 i).1) (φ (E.2 i).2))
        (max (φ (E.2 i).1) (φ (E.2 i).2)) at hyi
      change y ∈ Set.Ioc (min (φ (E.2 j).1) (φ (E.2 j).2))
        (max (φ (E.2 j).1) (φ (E.2 j).2)) at hyj
      rw [hmin hmi.1 hmi.2, hmax hmi.1 hmi.2] at hyi
      rw [hmin hmj.1 hmj.2, hmax hmj.1 hmj.2] at hyj
      have hmem_min : ∀ {p q : ℝ}, p ∈ Set.Icc a b → q ∈ Set.Icc a b → min p q ∈ Set.Icc a b :=
        fun {p q} hp hq => by rcases min_choice p q with h | h <;> rw [h] <;> assumption
      have hmem_max : ∀ {p q : ℝ}, p ∈ Set.Icc a b → q ∈ Set.Icc a b → max p q ∈ Set.Icc a b :=
        fun {p q} hp hq => by rcases max_choice p q with h | h <;> rw [h] <;> assumption
      have h1 := (hmono.lt_iff_lt (hmem_min hmi.1 hmi.2) (hmem_max hmi.1 hmi.2)).mp
        (lt_of_lt_of_le hyi.1 hyi.2)
      have h2 := (hmono.lt_iff_lt (hmem_min hmi.1 hmi.2) (hmem_max hmj.1 hmj.2)).mp
        (lt_of_lt_of_le hyi.1 hyj.2)
      have h3 := (hmono.lt_iff_lt (hmem_min hmj.1 hmj.2) (hmem_max hmj.1 hmj.2)).mp
        (lt_of_lt_of_le hyj.1 hyj.2)
      have h4 := (hmono.lt_iff_lt (hmem_min hmj.1 hmj.2) (hmem_max hmi.1 hmi.2)).mp
        (lt_of_lt_of_le hyj.1 hyi.2)
      have hzi : min (max (E.2 i).1 (E.2 i).2) (max (E.2 j).1 (E.2 j).2) ∈
          Set.uIoc (E.2 i).1 (E.2 i).2 := ⟨lt_min h1 h2, min_le_left _ _⟩
      exact Set.disjoint_left.mp (hE.2 hi hj hij) hzi ⟨lt_min h4 h3, min_le_right _ _⟩
  have hlen' : ∑ i ∈ Finset.range E'.1, dist (E'.2 i).1 (E'.2 i).2 < δ := by
    have hsum_le : ∑ i ∈ Finset.range E.1, dist (φ (E.2 i).1) (φ (E.2 i).2) ≤
        (K : ℝ) * ∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hmem := hE.1 i hi; rw [Set.uIcc_of_le hab] at hmem
      exact hlip.dist_le_mul _ hmem.1 _ hmem.2
    have hnonneg : 0 ≤ ∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2 :=
      Finset.sum_nonneg fun _ _ => dist_nonneg
    have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    calc ∑ i ∈ Finset.range E'.1, dist (E'.2 i).1 (E'.2 i).2
        ≤ (K : ℝ) * ∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2 := hsum_le
      _ ≤ ((K : ℝ) + 1) * ∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2 := by nlinarith
      _ < ((K : ℝ) + 1) * (δ / ((K : ℝ) + 1)) := mul_lt_mul_of_pos_left hlen hK1
      _ = δ := mul_div_cancel₀ δ hK1.ne'
  simpa [E'] using hδ_prop E' hE'_mem hlen'

private theorem locallyAC_comp_sigmaMap {F : ℝ → ℝ}
    (hF : LocallyAbsolutelyContinuousOn F (Set.Ioi (0 : ℝ))) :
    LocallyAbsolutelyContinuousOn (F ∘ sigmaMap) (Set.Ioo (0 : ℝ) 1) := by
  rw [locallyAbsolutelyContinuousOn_iff] at hF ⊢
  intro a b hab hsub
  have ha := hsub (Set.left_mem_Icc.mpr hab)
  have hb := hsub (Set.right_mem_Icc.mpr hab)
  have hmono : StrictMonoOn sigmaMap (Set.Icc a b) :=
    sigmaMap_strictMonoOn.mono fun x hx => (hsub hx).2
  have hle' := hmono.monotoneOn (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  exact ac_comp_of_strictMono_lipschitz hab hmono (sigmaMap_lipschitzOnWith hb.2)
    (hF hle' fun y hy => lt_of_lt_of_le (sigmaMap_mem_Ioi ha) hy.1)

private theorem locallyAC_comp_sigmaInv {f : ℝ → ℝ}
    (hf : LocallyAbsolutelyContinuousOn f (Set.Ioo (0 : ℝ) 1)) :
    LocallyAbsolutelyContinuousOn (f ∘ sigmaInv) (Set.Ioi (0 : ℝ)) := by
  rw [locallyAbsolutelyContinuousOn_iff] at hf ⊢
  intro a b hab hsub
  have ha := hsub (Set.left_mem_Icc.mpr hab)
  have hb := hsub (Set.right_mem_Icc.mpr hab)
  have hmono : StrictMonoOn sigmaInv (Set.Icc a b) :=
    sigmaInv_strictMonoOn.mono fun x hx => Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp (hsub hx)])
  have hle' := hmono.monotoneOn (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  exact ac_comp_of_strictMono_lipschitz hab hmono
    (sigmaInv_lipschitzOnWith.mono fun x hx => (Set.mem_Ioi.mp (hsub hx)).le)
    (hf hle' fun y hy => ⟨lt_of_lt_of_le (sigmaInv_mem_Ioo ha).1 hy.1,
      lt_of_le_of_lt hy.2 (sigmaInv_mem_Ioo hb).2⟩)

/-- `L_\infty` seminorm preservation under composition with `\sigma`. -/
theorem eLpNorm_comp_sigmaMap_eq (g : ℝ → ℝ) :
    eLpNorm (g ∘ sigmaMap) ⊤ (volume.restrict (Set.Ico (0 : ℝ) 1)) =
      eLpNorm g ⊤ (volume.restrict (Set.Ici (0 : ℝ))) := by
  have hmeas_iff :
      AEStronglyMeasurable (g ∘ sigmaMap) (volume.restrict (Set.Ico (0 : ℝ) 1)) ↔
        AEStronglyMeasurable g (volume.restrict (Set.Ici (0 : ℝ))) := by
    refine ⟨fun h => (h.comp_quasiMeasurePreserving quasiMeasurePreserving_sigmaInv).congr ?_,
      fun h => h.comp_quasiMeasurePreserving quasiMeasurePreserving_sigmaMap⟩
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    change g (sigmaMap (sigmaInv x)) = g x
    rw [sigmaMap_sigmaInv (by linarith [Set.mem_Ici.mp hx])]
  by_cases hg : AEStronglyMeasurable g (volume.restrict (Set.Ici (0 : ℝ)))
  · rw [eLpNorm_exponent_top (hmeas_iff.mpr hg), eLpNorm_exponent_top hg,
        eLpNormEssSup_eq_essSup_eNorm, eLpNormEssSup_eq_essSup_eNorm]
    refine le_antisymm
      (essSup_le_of_ae_le _ (quasiMeasurePreserving_sigmaMap.ae
        (ENNReal.ae_le_essSup (fun y => ‖g y‖ₑ))))
      (essSup_le_of_ae_le _ ?_)
    filter_upwards [quasiMeasurePreserving_sigmaInv.ae (ENNReal.ae_le_essSup
      (fun x => ‖(g ∘ sigmaMap) x‖ₑ)), ae_restrict_mem measurableSet_Ici] with y hy hyIci
    change ‖g (sigmaMap (sigmaInv y))‖ₑ ≤ _ at hy
    rwa [sigmaMap_sigmaInv (by linarith [Set.mem_Ici.mp hyIci])] at hy
  · rw [eLpNorm_of_not_aestronglyMeasurable (mt hmeas_iff.mp hg),
        eLpNorm_of_not_aestronglyMeasurable hg]

theorem essSupIco_comp_sigmaMap_eq (g : ℝ → ℝ) :
    essSupIco (g ∘ sigmaMap) = essSupIci g := by
  rw [essSupIco_def, essSupIci_def, eLpNorm_comp_sigmaMap_eq]

private theorem eLpNorm_comp_sigmaInv_eq (g : ℝ → ℝ) :
    eLpNorm (g ∘ sigmaInv) ⊤ (volume.restrict (Set.Ici (0 : ℝ))) =
      eLpNorm g ⊤ (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  rw [← eLpNorm_comp_sigmaMap_eq (g ∘ sigmaInv)]
  refine eLpNorm_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  change g (sigmaInv (sigmaMap x)) = g x
  rw [sigmaInv_sigmaMap hx.2.ne]

private theorem essSupIci_comp_sigmaInv_eq (g : ℝ → ℝ) :
    essSupIci (g ∘ sigmaInv) = essSupIco g := by
  rw [essSupIci_def, essSupIco_def, eLpNorm_comp_sigmaInv_eq]

/-- Proposition 2.1 (forward): `\mathcal{T}` maps `W^2(w \psi)[0, \infty)` into
`W^2(\varphi)[0, 1)`. -/
theorem inW2Phi_transformT {F : ℝ → ℝ} (hF : InW2WPsi F) :
    InW2Phi (transformT F) := by
  have hF_raw := (inW2WPsi_iff F).mp hF
  have hF_diff : ∀ y ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ F y := fun y hy =>
    differentiableAt_of_locallyAC_deriv isOpen_Ioi hF_raw.2.1 hF_raw.2.2.1 hy
  have hcont_sigma : ContinuousOn sigmaMap (Set.Ico (0 : ℝ) 1) := by
    rw [sigmaMap_eq_fun]
    exact continuousOn_id.div (continuousOn_const.sub continuousOn_id)
      fun x hx => sub_ne_zero.mpr hx.2.ne.symm
  have hcont : ContinuousOn (transformT F) (Set.Ico (0 : ℝ) 1) := by
    rw [transformT_eq_fun]
    exact (continuousOn_const.sub continuousOn_id).mul
      (hF_raw.1.comp hcont_sigma fun x hx => sigmaMap_mem_Ici hx)
  have hAC1 : LocallyAbsolutelyContinuousOn (transformT F) (Set.Ioo (0 : ℝ) 1) := by
    rw [locallyAbsolutelyContinuousOn_iff, transformT_eq_fun]
    intro a b hab hsub
    have h1 : AbsolutelyContinuousOnInterval (fun x : ℝ => 1 - x) a b :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
        rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
            show (1 - x) - (1 - y) = -(x - y) by ring, abs_neg]).lipschitzOnWith
        |>.absolutelyContinuousOnInterval
    exact h1.mul (locallyAbsolutelyContinuousOn_iff.mp
      (locallyAC_comp_sigmaMap hF_raw.2.1) hab hsub)
  have hAC2 : LocallyAbsolutelyContinuousOn (deriv (transformT F)) (Set.Ioo (0 : ℝ) 1) := by
    rw [locallyAbsolutelyContinuousOn_iff]
    intro a b hab hsub
    have hb := hsub (Set.right_mem_Icc.mpr hab)
    have hinv_ac : AbsolutelyContinuousOnInterval (fun x : ℝ => (1 - x)⁻¹) a b := by
      have hlip := sigmaMap_lipschitzOnWith (a := a) hb.2
      rw [← Set.uIcc_of_le hab] at hlip
      have h1 : AbsolutelyContinuousOnInterval (fun x : ℝ => (1 : ℝ) + sigmaMap x) a b :=
        (LipschitzWith.const (1 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval.add
          hlip.absolutelyContinuousOnInterval
      exact h1.congr fun x hx => by
        rw [Set.uIcc_of_le hab] at hx; exact one_add_sigmaMap (hsub hx).2.ne
    have hF_ac := locallyAbsolutelyContinuousOn_iff.mp (locallyAC_comp_sigmaMap hF_raw.2.1) hab hsub
    have hdF_ac :=
      locallyAbsolutelyContinuousOn_iff.mp (locallyAC_comp_sigmaMap hF_raw.2.2.1) hab hsub
    refine (hF_ac.neg.add (hinv_ac.mul hdF_ac)).congr fun x hx => ?_
    rw [Set.uIcc_of_le hab] at hx
    have hxIoo := hsub hx
    exact (hasDerivAt_transformT (hF_diff _ (sigmaMap_mem_Ioi hxIoo)).hasDerivAt
      hxIoo.2.ne).deriv.symm
  have hmemLp : MemLp (wD (transformT F)) ⊤ (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
    have hcomp : MemLp ((fun y => weightW y * wcD F y) ∘ sigmaMap) ⊤
        (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
      rw [memLp_iff, eLpNorm_comp_sigmaMap_eq]; exact hF_raw.2.2.2.eLpNorm_lt_top
    refine hcomp.ae_eq ?_
    filter_upwards [wD_transformT_ae_eq hF, ae_restrict_mem measurableSet_Ico] with x hx hxIco
    rw [hx, transformT_eq_weightW_mul hxIco.2.ne]; rfl
  exact (inW2Phi_iff _).mpr ⟨hcont, hAC1, hAC2, hmemLp⟩

/-- Proposition 2.1 (inverse): `\mathcal{T}^{-1}` maps `W^2(\varphi)[0, 1)` into
`W^2(w \psi)[0, \infty)`. -/
theorem inW2WPsi_transformTInv {f : ℝ → ℝ} (hf : InW2Phi f) :
    InW2WPsi (transformTInv f) := by
  have hf_raw := (inW2Phi_iff f).mp hf
  have hf_diff : ∀ y ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ f y := fun y hy =>
    differentiableAt_of_locallyAC_deriv isOpen_Ioo hf_raw.2.1 hf_raw.2.2.1 hy
  have hcont_sigmaInv : ContinuousOn sigmaInv (Set.Ici (0 : ℝ)) := by
    rw [sigmaInv_eq_fun]
    exact continuousOn_id.div (continuousOn_const.add continuousOn_id)
      fun x hx => by linarith [Set.mem_Ici.mp hx]
  have hcont : ContinuousOn (transformTInv f) (Set.Ici (0 : ℝ)) := by
    rw [transformTInv_eq_fun]
    exact (continuousOn_const.add continuousOn_id).mul
      (hf_raw.1.comp hcont_sigmaInv fun x hx => sigmaInv_mem_Ico hx)
  have hAC1 : LocallyAbsolutelyContinuousOn (transformTInv f) (Set.Ioi (0 : ℝ)) := by
    rw [locallyAbsolutelyContinuousOn_iff, transformTInv_eq_fun]
    intro a b hab hsub
    have h1 : AbsolutelyContinuousOnInterval (fun x : ℝ => 1 + x) a b :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
        rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
            show (1 + x) - (1 + y) = x - y by ring]).lipschitzOnWith
        |>.absolutelyContinuousOnInterval
    exact h1.mul (locallyAbsolutelyContinuousOn_iff.mp
      (locallyAC_comp_sigmaInv hf_raw.2.1) hab hsub)
  have hAC2 : LocallyAbsolutelyContinuousOn (deriv (transformTInv f)) (Set.Ioi (0 : ℝ)) := by
    rw [locallyAbsolutelyContinuousOn_iff]
    intro a b hab hsub
    have hinv_ac : AbsolutelyContinuousOnInterval (fun x : ℝ => (1 + x)⁻¹) a b := by
      have hlip : LipschitzOnWith 1 sigmaInv (Set.uIcc a b) :=
        sigmaInv_lipschitzOnWith.mono fun x hx => by
          rw [Set.uIcc_of_le hab] at hx; exact (Set.mem_Ioi.mp (hsub hx)).le
      have h1 : AbsolutelyContinuousOnInterval (fun x : ℝ => (1 : ℝ) - sigmaInv x) a b :=
        (LipschitzWith.const (1 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval.sub
          hlip.absolutelyContinuousOnInterval
      exact h1.congr fun x hx => by
        rw [Set.uIcc_of_le hab] at hx
        exact one_sub_sigmaInv (by linarith [Set.mem_Ioi.mp (hsub hx)])
    have hf_ac := locallyAbsolutelyContinuousOn_iff.mp (locallyAC_comp_sigmaInv hf_raw.2.1) hab hsub
    have hdf_ac :=
      locallyAbsolutelyContinuousOn_iff.mp (locallyAC_comp_sigmaInv hf_raw.2.2.1) hab hsub
    refine (hf_ac.add (hinv_ac.mul hdf_ac)).congr fun x hx => ?_
    rw [Set.uIcc_of_le hab] at hx
    have hxIoi := hsub hx
    exact (hasDerivAt_transformTInv (hf_diff _ (sigmaInv_mem_Ioo hxIoi)).hasDerivAt
      (by linarith [Set.mem_Ioi.mp hxIoi])).deriv.symm
  have hmemLp : MemLp (fun x => weightW x * wcD (transformTInv f) x) ⊤
      (volume.restrict (Set.Ici (0 : ℝ))) := by
    have hcomp : MemLp (wD f ∘ sigmaInv) ⊤ (volume.restrict (Set.Ici (0 : ℝ))) := by
      rw [memLp_iff, eLpNorm_comp_sigmaInv_eq]; exact hf_raw.2.2.2.eLpNorm_lt_top
    refine hcomp.ae_eq ?_
    filter_upwards [wcD_transformTInv_ae_eq hf, ae_restrict_mem measurableSet_Ici]
      with x hx hxIci
    have hne : 1 + x ≠ 0 := by linarith [Set.mem_Ici.mp hxIci]
    rw [hx, weightW_apply, transformTInv_apply, ← sigmaInv_apply x]
    change wD f (sigmaInv x) = (1 + x)⁻¹ * ((1 + x) * wD f (sigmaInv x))
    field_simp [hne]
  exact (inW2WPsi_iff _).mpr ⟨hcont, hAC1, hAC2, hmemLp⟩

/-- Proposition 2.1, eq. (2.5) (forward):
`\|\widetilde{D}(\mathcal{T} F)\|_{L_\infty[0, 1)} =
\|w \widetilde{\mathcal{D}} F\|_{L_\infty[0, \infty)}`. -/
theorem essSupIco_wD_transformT {F : ℝ → ℝ} (hF : InW2WPsi F) :
    essSupIco (wD (transformT F)) = essSupIci (fun x => weightW x * wcD F x) := by
  rw [← essSupIco_comp_sigmaMap_eq (fun x => weightW x * wcD F x), essSupIco_def, essSupIco_def]
  congr 1
  refine eLpNorm_congr_ae ?_
  filter_upwards [wD_transformT_ae_eq hF, ae_restrict_mem measurableSet_Ico] with x hx hxIco
  rw [hx, transformT_eq_weightW_mul hxIco.2.ne]; rfl

/-- Proposition 2.1, eq. (2.5) (inverse):
`\|w \widetilde{\mathcal{D}}(\mathcal{T}^{-1} f)\|_{L_\infty[0, \infty)} =
\|\widetilde{D} f\|_{L_\infty[0, 1)}`. -/
theorem essSupIci_weightW_wcD_transformTInv {f : ℝ → ℝ} (hf : InW2Phi f) :
    essSupIci (fun x => weightW x * wcD (transformTInv f) x) = essSupIco (wD f) := by
  rw [← essSupIci_comp_sigmaInv_eq (wD f), essSupIci_def, essSupIci_def]
  congr 1
  refine eLpNorm_congr_ae ?_
  filter_upwards [wcD_transformTInv_ae_eq hf, ae_restrict_mem measurableSet_Ici]
    with x hx hxIci
  have hne : 1 + x ≠ 0 := by linarith [Set.mem_Ici.mp hxIci]
  rw [hx, weightW_apply, transformTInv_apply, ← sigmaInv_apply x]
  change (1 + x)⁻¹ * ((1 + x) * wD f (sigmaInv x)) = wD f (sigmaInv x)
  field_simp [hne]

private theorem inW2Phi_congr {f g : ℝ → ℝ} (hfg : Set.EqOn f g (Set.Ico (0 : ℝ) 1)) :
    InW2Phi f ↔ InW2Phi g := by
  have hstep : ∀ {u v : ℝ → ℝ}, Set.EqOn u v (Set.Ico (0 : ℝ) 1) → InW2Phi u → InW2Phi v := by
    intro u v huv hu
    have hdu : Set.EqOn (deriv u) (deriv v) (Set.Ioo (0 : ℝ) 1) := fun x hx =>
      Filter.EventuallyEq.deriv_eq (by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy; exact huv (Set.Ioo_subset_Ico_self hy))
    have hwu : Set.EqOn (wD u) (wD v) (Set.Ioo (0 : ℝ) 1) := fun x hx => by
      rw [wD_apply, wD_apply, Filter.EventuallyEq.deriv_eq (by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy; exact hdu hy)]
    rw [inW2Phi_iff] at hu ⊢
    refine ⟨hu.1.congr huv.symm,
      locallyAbsolutelyContinuousOn_iff.mpr fun a b hab hsub =>
        (locallyAbsolutelyContinuousOn_iff.mp hu.2.1 hab hsub).congr fun x hx => by
          rw [Set.uIcc_of_le hab] at hx; exact huv (Set.Ioo_subset_Ico_self (hsub hx)),
      locallyAbsolutelyContinuousOn_iff.mpr fun a b hab hsub =>
        (locallyAbsolutelyContinuousOn_iff.mp hu.2.2.1 hab hsub).congr fun x hx => by
          rw [Set.uIcc_of_le hab] at hx; exact hdu (hsub hx),
      hu.2.2.2.ae_eq (by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx; exact hwu hx)⟩
  exact ⟨hstep hfg, hstep hfg.symm⟩

private theorem inW2WPsi_congr {F G : ℝ → ℝ} (hFG : Set.EqOn F G (Set.Ici (0 : ℝ))) :
    InW2WPsi F ↔ InW2WPsi G := by
  have hstep : ∀ {U V : ℝ → ℝ}, Set.EqOn U V (Set.Ici (0 : ℝ)) → InW2WPsi U → InW2WPsi V := by
    intro U V hUV hU
    have hdU : Set.EqOn (deriv U) (deriv V) (Set.Ioi (0 : ℝ)) := fun x hx =>
      Filter.EventuallyEq.deriv_eq (by
        filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy; exact hUV (Set.Ioi_subset_Ici_self hy))
    have hwU : Set.EqOn (wcD U) (wcD V) (Set.Ioi (0 : ℝ)) := fun x hx => by
      rw [wcD_apply, wcD_apply, Filter.EventuallyEq.deriv_eq (by
        filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy; exact hdU hy)]
    rw [inW2WPsi_iff] at hU ⊢
    refine ⟨hU.1.congr hUV.symm,
      locallyAbsolutelyContinuousOn_iff.mpr fun a b hab hsub =>
        (locallyAbsolutelyContinuousOn_iff.mp hU.2.1 hab hsub).congr fun x hx => by
          rw [Set.uIcc_of_le hab] at hx; exact hUV (Set.Ioi_subset_Ici_self (hsub hx)),
      locallyAbsolutelyContinuousOn_iff.mpr fun a b hab hsub =>
        (locallyAbsolutelyContinuousOn_iff.mp hU.2.2.1 hab hsub).congr fun x hx => by
          rw [Set.uIcc_of_le hab] at hx; exact hdU (hsub hx),
      hU.2.2.2.ae_eq (by
        rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; rw [hwU hx])⟩
  exact ⟨hstep hFG, hstep hFG.symm⟩

/-- Proposition 2.1: explicit equivalence `\mathcal{T} : W^2(w \psi)[0, \infty) \simeq
W^2(\varphi)[0, 1)` on the canonical domains `[0, \infty)` and `[0, 1)`. -/
noncomputable def transformTEquivW2 :
    { F : Set.Ici (0 : ℝ) → ℝ //
        InW2WPsi (fun x => if hx : 0 ≤ x then F ⟨x, hx⟩ else 0) } ≃
    { f : Set.Ico (0 : ℝ) 1 → ℝ //
        InW2Phi (fun x => if hx : x ∈ Set.Ico (0 : ℝ) 1 then f ⟨x, hx⟩ else 0) } where
  toFun F :=
    ⟨fun x => (1 - x.1) * F.1 ⟨sigmaMap x.1, sigmaMap_mem_Ici x.2⟩,
      (inW2Phi_congr fun x hx => by
        have hs : 0 ≤ sigmaMap x := Set.mem_Ici.mp (sigmaMap_mem_Ici hx)
        rw [transformT_apply, ← sigmaMap_apply x]
        simp only [hs, hx, ↓reduceDIte]).mp (inW2Phi_transformT F.2)⟩
  invFun f :=
    ⟨fun x => (1 + x.1) * f.1 ⟨sigmaInv x.1, sigmaInv_mem_Ico x.2⟩,
      (inW2WPsi_congr fun x hx => by
        have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
        have hs : sigmaInv x ∈ Set.Ico (0 : ℝ) 1 := sigmaInv_mem_Ico hx
        rw [transformTInv_apply, ← sigmaInv_apply x]
        simp only [hs, hx0, ↓reduceDIte]).mp (inW2WPsi_transformTInv f.2)⟩
  left_inv F := by
    ext x
    have hne : 1 + x.1 ≠ 0 := by linarith [Set.mem_Ici.mp x.2]
    have hinv := sigmaMap_sigmaInv (by linarith [Set.mem_Ici.mp x.2])
    have hsub : (⟨sigmaMap (sigmaInv x.1), sigmaMap_mem_Ici (sigmaInv_mem_Ico x.2)⟩ :
        Set.Ici (0 : ℝ)) = x := Subtype.ext hinv
    dsimp only; rw [hsub, one_sub_sigmaInv (by linarith [Set.mem_Ici.mp x.2])]; field_simp [hne]
  right_inv f := by
    ext x
    have hne : 1 - x.1 ≠ 0 := sub_ne_zero.mpr x.2.2.ne.symm
    have hsub : (⟨sigmaInv (sigmaMap x.1), sigmaInv_mem_Ico (sigmaMap_mem_Ici x.2)⟩ :
        Set.Ico (0 : ℝ) 1) = x := Subtype.ext (sigmaInv_sigmaMap x.2.2.ne)
    dsimp only; rw [hsub, one_add_sigmaMap x.2.2.ne]; field_simp [hne]

theorem transformTEquivW2_bijective : Function.Bijective transformTEquivW2 :=
  transformTEquivW2.bijective

/-! ### 4. Basis, Coefficient, and Operator Transformations (Propositions 2.2–2.5) -/

private theorem choose_baskakov_mkz_nat {n k : ℕ} (hn : 1 ≤ n) :
    (n + k) * (n + k - 1).choose k = n * (n + k).choose k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 1 + k - 1 = m + k by omega, show m + 1 + k = (m + k) + 1 by omega]
  have hs1 : (m + k).choose k = (m + k).choose m := by
    simpa [Nat.add_sub_cancel_left] using Nat.choose_symm (n := m + k) (k := m) (by omega)
  have hs2 : (m + k + 1).choose k = (m + k + 1).choose (m + 1) := by
    have h := Nat.choose_symm (n := m + k + 1) (k := m + 1) (by omega)
    rwa [show m + k + 1 - (m + 1) = k by omega] at h
  rw [hs1, hs2]
  simpa [mul_comm] using Nat.add_one_mul_choose_eq (m + k) m

theorem transformT_baskakovBasis {n k : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    transformT (baskakovBasis n k) x = ((n : ℝ) / ((n : ℝ) + k)) * mkzBasis n k x := by
  have hx1 : x ≠ 1 := hx.2.ne
  have hne : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have hnk : (n : ℝ) + (k : ℝ) ≠ 0 := by positivity
  have hch : (((n + k - 1).choose k : ℕ) : ℝ) =
      ((n : ℝ) / ((n : ℝ) + (k : ℝ))) * (((n + k).choose k : ℕ) : ℝ) := by
    have hnat : ((n + k : ℕ) : ℝ) * ((n + k - 1).choose k : ℝ) =
        (n : ℝ) * ((n + k).choose k : ℝ) := by exact_mod_cast choose_baskakov_mkz_nat hn
    rw [Nat.cast_add] at hnat; field_simp [hnk]; linarith
  rw [transformT_apply, ← sigmaMap_apply x, baskakovBasis_apply, mkzBasis_apply,
      one_add_sigmaMap hx1, sigmaMap_apply,
      show ((1 - x)⁻¹) ^ (-(n + k : ℤ)) = (1 - x) ^ (n + k) by
        rw [zpow_neg, inv_zpow, inv_inv, ← Nat.cast_add, zpow_natCast],
      div_pow, hch, pow_add (1 - x) n k, pow_succ]
  field_simp [hne, hnk]

private theorem mkzOp_term_eq {n k : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    f ((k : ℝ) / ((k : ℝ) + (n : ℝ))) * mkzBasis n k x =
      (1 - x) * (transformTInv f ((k : ℝ) / (n : ℝ)) * baskakovBasis n k (sigmaMap x)) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hnk : (n : ℝ) + (k : ℝ) ≠ 0 := by positivity
  have harg : sigmaInv ((k : ℝ) / (n : ℝ)) = (k : ℝ) / ((k : ℝ) + (n : ℝ)) := by
    rw [sigmaInv_apply]; field_simp [hn0, hnk]; ring
  have hT := transformT_baskakovBasis (k := k) hn hx
  rw [transformT_apply, ← sigmaMap_apply x] at hT
  rw [transformTInv_apply, ← sigmaInv_apply, harg,
      show 1 + (k : ℝ) / (n : ℝ) = ((n : ℝ) + (k : ℝ)) / (n : ℝ) by field_simp [hn0]]
  have hre : (1 - x) * (((n : ℝ) + (k : ℝ)) / (n : ℝ) * f ((k : ℝ) / ((k : ℝ) + (n : ℝ))) *
      baskakovBasis n k (sigmaMap x)) =
      (((n : ℝ) + (k : ℝ)) / (n : ℝ) * f ((k : ℝ) / ((k : ℝ) + (n : ℝ)))) *
        ((1 - x) * baskakovBasis n k (sigmaMap x)) := by ring
  rw [hre, hT]; field_simp [hn0, hnk]

theorem summable_mkzOp_iff_baskakovOp {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun k : ℕ => f ((k : ℝ) / ((k : ℝ) + (n : ℝ))) * mkzBasis n k x) ↔
      Summable (fun k : ℕ =>
        transformTInv f ((k : ℝ) / (n : ℝ)) * baskakovBasis n k (sigmaMap x)) := by
  rw [show (fun k : ℕ => f ((k : ℝ) / ((k : ℝ) + (n : ℝ))) * mkzBasis n k x) =
      fun k : ℕ => (1 - x) *
        (transformTInv f ((k : ℝ) / (n : ℝ)) * baskakovBasis n k (sigmaMap x)) from
      funext fun _ => mkzOp_term_eq hn f hx]
  exact summable_mul_left_iff (sub_ne_zero.mpr hx.2.ne.symm)

/-- Proposition 2.2 (eq. (2.7)):
`M_n^{[MKZ]}(f, x) = \mathcal{T}(\mathcal{B}_n(\mathcal{T}^{-1} f))(x)`. -/
theorem mkzOp_eq_transformT_baskakovOp {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    mkzOp n f x = transformT (baskakovOp n (transformTInv f)) x := by
  rw [mkzOp_def, transformT_apply, ← sigmaMap_apply x, baskakovOp_def, ← tsum_mul_left]
  exact tsum_congr fun _ => mkzOp_term_eq hn f hx

/-- Change-of-variables identity for Durrmeyer coefficients:
`v_{n,k}(\mathcal{T}^{-1} f) = ((n + k) / n) u_{n,k}(f)`. -/
theorem baskakovGSCoeff_transformTInv {n k : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ} :
    baskakovGSCoeff n k (transformTInv f) =
      (((n : ℝ) + (k : ℝ)) / (n : ℝ)) * mkzDurrmeyerCoeff n k f := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  cases k with
  | zero => simp [baskakovGSCoeff_zero, mkzDurrmeyerCoeff_zero, transformTInv_apply, hn0]
  | succ m =>
    rw [baskakovGSCoeff_succ, mkzDurrmeyerCoeff_succ,
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have himg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (s := Set.Ioo (0 : ℝ) 1) measurableSet_Ioo
      (f := sigmaMap) (f' := fun s => ((1 - s) ^ 2)⁻¹)
      (fun s hs => (hasDerivAt_sigmaMap hs.2.ne).hasDerivWithinAt)
      (sigmaMap_strictMonoOn.injOn.mono fun s hs => hs.2)
      (fun t => baskakovBasis (n + 2) m t * transformTInv f t)
    rw [sigmaMap_image_Ioo] at himg
    rw [himg, ← MeasureTheory.integral_const_mul, ← mul_assoc,
        div_mul_cancel₀ _ hn0, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have hs1 : s ≠ 1 := hs.2.ne
    have h1s : 0 < 1 - s := sub_pos.mpr hs.2
    have hch : (((n : ℝ) + (m : ℝ) + 1)) * ((n + m).choose m : ℝ) =
        ((n : ℝ) + 1) * ((n + 2 + m - 1).choose m : ℝ) := by
      have hnat : (n + 1 + m) * (n + m).choose m = (n + 1) * (n + 1 + m).choose m := by
        simpa [Nat.add_sub_cancel] using choose_baskakov_mkz_nat (n := n + 1) (k := m) (by omega)
      rw [show n + 2 + m - 1 = n + 1 + m by omega]
      have hcast : ((n + 1 + m : ℕ) : ℝ) * ((n + m).choose m : ℝ) =
          ((n + 1 : ℕ) : ℝ) * ((n + 1 + m).choose m : ℝ) := by exact_mod_cast hnat
      push_cast at hcast; linarith
    have hzpow : ((1 - s)⁻¹) ^ (-((n + 2 : ℕ) + (m : ℕ) : ℤ)) = (1 - s) ^ (n + 2 + m) := by
      rw [zpow_neg, inv_zpow, inv_inv, ← Nat.cast_add, zpow_natCast]
    have hpow_n : (1 - s) ^ (n + 2 + m) = (1 - s) ^ (n - 1) * (1 - s) ^ 3 * (1 - s) ^ m := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    simp only [smul_eq_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos h1s))]
    rw [baskakovBasis_apply, transformTInv_apply, ← sigmaInv_apply,
        one_add_sigmaMap hs1, sigmaInv_sigmaMap hs1, sigmaMap_apply, hzpow, hpow_n, div_pow]
    push_cast
    have hmul : ((n : ℝ) + 1) * (((1 - s) ^ 2)⁻¹ *
          ((((n + 2 + m - 1).choose m : ℝ) * (s ^ m / (1 - s) ^ m) *
            ((1 - s) ^ (n - 1) * (1 - s) ^ 3 * (1 - s) ^ m)) * ((1 - s)⁻¹ * f s))) =
        (((n : ℝ) + 1) * ((n + 2 + m - 1).choose m : ℝ)) * (s ^ m * (1 - s) ^ (n - 1) * f s) := by
      field_simp [h1s.ne']
    rw [hmul, ← hch]; ring

private theorem mkzGSOp_term_eq {n k : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    mkzDurrmeyerCoeff n k f * mkzBasis n k x =
      (1 - x) * (baskakovGSCoeff n k (transformTInv f) * baskakovBasis n k (sigmaMap x)) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hnk : (n : ℝ) + (k : ℝ) ≠ 0 := by positivity
  have hbasis := transformT_baskakovBasis (k := k) hn hx
  rw [transformT_apply, ← sigmaMap_apply x] at hbasis
  rw [baskakovGSCoeff_transformTInv hn,
      show (1 - x) * ((((n : ℝ) + (k : ℝ)) / (n : ℝ)) * mkzDurrmeyerCoeff n k f *
          baskakovBasis n k (sigmaMap x)) =
        (((n : ℝ) + (k : ℝ)) / (n : ℝ) * mkzDurrmeyerCoeff n k f) *
          ((1 - x) * baskakovBasis n k (sigmaMap x)) by ring, hbasis]
  field_simp [hn0, hnk]

theorem summable_mkzGSOp_iff_baskakovGSOp {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun k : ℕ => mkzDurrmeyerCoeff n k f * mkzBasis n k x) ↔
      Summable (fun k : ℕ =>
        baskakovGSCoeff n k (transformTInv f) * baskakovBasis n k (sigmaMap x)) := by
  rw [show (fun k : ℕ => mkzDurrmeyerCoeff n k f * mkzBasis n k x) =
      fun k : ℕ => (1 - x) *
        (baskakovGSCoeff n k (transformTInv f) * baskakovBasis n k (sigmaMap x)) from
      funext fun _ => mkzGSOp_term_eq hn f hx]
  exact summable_mul_left_iff (sub_ne_zero.mpr hx.2.ne.symm)

/-- Proposition 2.3 (eq. (2.9)): `M_n(f, x) = \mathcal{T}(V_n(\mathcal{T}^{-1} f))(x)`. -/
theorem mkzGSOp_eq_transformT_baskakovGSOp {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    mkzGSOp n f x = transformT (baskakovGSOp n (transformTInv f)) x := by
  rw [mkzGSOp_def, transformT_apply, ← sigmaMap_apply x, baskakovGSOp_def, ← tsum_mul_left]
  exact tsum_congr fun _ => mkzGSOp_term_eq hn f hx

private theorem hasDerivAt_baskakovBasis {n k : ℕ} {y : ℝ} (hy : y ≠ -1) :
    HasDerivAt (baskakovBasis n k)
      (((n + k - 1).choose k : ℝ) *
        ((k : ℝ) * y ^ (k - 1) * ((1 + y) ^ (n + k))⁻¹ +
          y ^ k * (-(((n + k : ℕ) : ℝ) * (1 + y) ^ (n + k - 1)) /
            ((1 + y) ^ (n + k)) ^ 2))) y := by
  have hne : 1 + y ≠ 0 := by intro h; apply hy; linarith
  have hpow_ne : (1 + y) ^ (n + k) ≠ 0 := pow_ne_zero (n + k) hne
  have heq : baskakovBasis n k =ᶠ[𝓝 y]
      fun t => ((n + k - 1).choose k : ℝ) * (t ^ k * ((1 + t) ^ (n + k))⁻¹) := by
    filter_upwards with t
    rw [baskakovBasis_apply, zpow_neg, ← Nat.cast_add, zpow_natCast, mul_assoc]
  have hadd : HasDerivAt (fun t : ℝ => 1 + t) 1 y := (hasDerivAt_id y).const_add (1 : ℝ)
  have hpow : HasDerivAt (fun t : ℝ => (1 + t) ^ (n + k))
      (((n + k : ℕ) : ℝ) * (1 + y) ^ (n + k - 1)) y := by
    have hcomp : HasDerivAt (fun t : ℝ => (1 + t) ^ (n + k))
        (((n + k : ℕ) : ℝ) * (1 + y) ^ (n + k - 1) * 1) y :=
      (hasDerivAt_pow (n + k) (1 + y)).comp y hadd
    rwa [mul_one] at hcomp
  exact (((hasDerivAt_pow k y).mul (hpow.inv hpow_ne)).const_mul
    ((n + k - 1).choose k : ℝ)).congr_of_eventuallyEq heq

private theorem differentiableAt_deriv_baskakovBasis {n k : ℕ} {y : ℝ} (hy : y ≠ -1) :
    DifferentiableAt ℝ (deriv (baskakovBasis n k)) y := by
  have hev : deriv (baskakovBasis n k) =ᶠ[𝓝 y]
      fun t => ((n + k - 1).choose k : ℝ) *
        ((k : ℝ) * t ^ (k - 1) * ((1 + t) ^ (n + k))⁻¹ +
          t ^ k * (-(((n + k : ℕ) : ℝ) * (1 + t) ^ (n + k - 1)) /
            ((1 + t) ^ (n + k)) ^ 2)) := by
    filter_upwards [isOpen_ne.mem_nhds hy] with t ht
    exact (hasDerivAt_baskakovBasis ht).deriv
  rw [hev.differentiableAt_iff]
  have hne : 1 + y ≠ 0 := by intro h; apply hy; linarith
  have hpow_ne : (1 + y) ^ (n + k) ≠ 0 := pow_ne_zero (n + k) hne
  have hsq_ne : ((1 + y) ^ (n + k)) ^ 2 ≠ 0 := pow_ne_zero 2 hpow_ne
  fun_prop (disch := assumption)

theorem transformT_modBaskakovBasis {n k : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    transformT (modBaskakovBasis n k) x = ((n : ℝ) / ((n : ℝ) + k)) * modMKZBasis n k x := by
  have hbase := transformT_baskakovBasis (k := k) hn hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · simp only [modBaskakovBasis_apply, modMKZBasis_apply, transformT_apply, wD_apply, wcD_apply,
      phiWeight_apply, psiWeight_apply, zero_div, zero_mul, mul_zero, sub_zero] at hbase ⊢
    exact hbase
  · have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx_pos, hx.2⟩
    have hy : sigmaMap x ≠ -1 := by linarith [Set.mem_Ioi.mp (sigmaMap_mem_Ioi hxIoo)]
    have hF1 : ∀ᶠ y in 𝓝 (sigmaMap x), DifferentiableAt ℝ (baskakovBasis n k) y := by
      filter_upwards [isOpen_ne.mem_nhds hy] with y hy'
      exact (hasDerivAt_baskakovBasis hy').differentiableAt
    have hwcD : transformT (wcD (baskakovBasis n k)) x =
        ((n : ℝ) / ((n : ℝ) + (k : ℝ))) * wD (mkzBasis n k) x := by
      rw [← wD_transformT_eq hxIoo hF1 (differentiableAt_deriv_baskakovBasis hy)]
      have hev : transformT (baskakovBasis n k) =ᶠ[𝓝 x]
          fun t => ((n : ℝ) / ((n : ℝ) + (k : ℝ))) * mkzBasis n k t := by
        filter_upwards [isOpen_Ioo.mem_nhds hxIoo] with t ht
        exact transformT_baskakovBasis hn (Set.Ioo_subset_Ico_self ht)
      have hev_d : deriv (transformT (baskakovBasis n k)) =ᶠ[𝓝 x]
          fun t => ((n : ℝ) / ((n : ℝ) + (k : ℝ))) * deriv (mkzBasis n k) t := by
        filter_upwards [hev.eventuallyEq_nhds] with t ht
        rw [ht.deriv_eq, deriv_const_mul_field]
      rw [wD_apply, wD_apply, hev_d.deriv_eq, deriv_const_mul_field]; ring
    rw [transformT_apply, ← sigmaMap_apply x, modBaskakovBasis_apply, modMKZBasis_apply]
    rw [transformT_apply, ← sigmaMap_apply x] at hbase hwcD
    calc (1 - x) * (baskakovBasis n k (sigmaMap x) -
            (n : ℝ)⁻¹ * wcD (baskakovBasis n k) (sigmaMap x))
        = (1 - x) * baskakovBasis n k (sigmaMap x) -
            (n : ℝ)⁻¹ * ((1 - x) * wcD (baskakovBasis n k) (sigmaMap x)) := by ring
      _ = ((n : ℝ) / ((n : ℝ) + (k : ℝ))) *
            (mkzBasis n k x - (n : ℝ)⁻¹ * wD (mkzBasis n k) x) := by rw [hbase, hwcD]; ring

private theorem modMKZGSOp_term_eq {n k : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    mkzDurrmeyerCoeff n k f * modMKZBasis n k x =
      (1 - x) * (baskakovGSCoeff n k (transformTInv f) * modBaskakovBasis n k (sigmaMap x)) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hnk : (n : ℝ) + (k : ℝ) ≠ 0 := by positivity
  have hbasis := transformT_modBaskakovBasis (k := k) hn hx
  rw [transformT_apply, ← sigmaMap_apply x] at hbasis
  rw [baskakovGSCoeff_transformTInv hn,
      show (1 - x) * ((((n : ℝ) + (k : ℝ)) / (n : ℝ)) * mkzDurrmeyerCoeff n k f *
          modBaskakovBasis n k (sigmaMap x)) =
        (((n : ℝ) + (k : ℝ)) / (n : ℝ) * mkzDurrmeyerCoeff n k f) *
          ((1 - x) * modBaskakovBasis n k (sigmaMap x)) by ring, hbasis]
  field_simp [hn0, hnk]

theorem summable_modMKZGSOp_iff_modBaskakovGSOp {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun k : ℕ => mkzDurrmeyerCoeff n k f * modMKZBasis n k x) ↔
      Summable (fun k : ℕ =>
        baskakovGSCoeff n k (transformTInv f) * modBaskakovBasis n k (sigmaMap x)) := by
  rw [show (fun k : ℕ => mkzDurrmeyerCoeff n k f * modMKZBasis n k x) =
      fun k : ℕ => (1 - x) *
        (baskakovGSCoeff n k (transformTInv f) * modBaskakovBasis n k (sigmaMap x)) from
      funext fun _ => modMKZGSOp_term_eq hn f hx]
  exact summable_mul_left_iff (sub_ne_zero.mpr hx.2.ne.symm)

/-- Proposition 2.4 (eq. (2.11)):
`\widetilde{M}_n(f, x) = \mathcal{T}(\widetilde{V}_n(\mathcal{T}^{-1} f))(x)`. -/
theorem modMKZGSOp_eq_transformT_modBaskakovGSOp {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    modMKZGSOp n f x = transformT (modBaskakovGSOp n (transformTInv f)) x := by
  rw [modMKZGSOp_def, transformT_apply, ← sigmaMap_apply x, modBaskakovGSOp_def, ← tsum_mul_left]
  exact tsum_congr fun _ => modMKZGSOp_term_eq hn f hx

private noncomputable def sigmaEquivIco : Set.Ico (0 : ℝ) 1 ≃ Set.Ici (0 : ℝ) where
  toFun x := ⟨sigmaMap x.1, sigmaMap_mem_Ici x.2⟩
  invFun y := ⟨sigmaInv y.1, sigmaInv_mem_Ico y.2⟩
  left_inv x := Subtype.ext (sigmaInv_sigmaMap x.2.2.ne)
  right_inv y := Subtype.ext (sigmaMap_sigmaInv (by linarith [Set.mem_Ici.mp y.2]))

/-- Proposition 2.5, eq. (2.12): `\|f\|_{[0, 1)} = \|w \mathcal{T}^{-1} f\|_{[0, \infty)}`. -/
theorem supNormIco_eq_supNormIci_weightW_transformTInv (f : ℝ → ℝ) :
    supNormIco f = supNormIci (fun x => weightW x * transformTInv f x) := by
  rw [supNormIco_def, supNormIci_def,
      ← sigmaEquivIco.iSup_comp (g := fun y : Set.Ici (0 : ℝ) =>
        |weightW y.1 * transformTInv f y.1|)]
  congr 1; ext x
  have hne : 1 - x.1 ≠ 0 := sub_ne_zero.mpr x.2.2.ne.symm
  change |f x.1| = |weightW (sigmaMap x.1) * transformTInv f (sigmaMap x.1)|
  rw [weightW_sigmaMap x.2.2.ne, transformTInv_apply, ← sigmaInv_apply,
      one_add_sigmaMap x.2.2.ne, sigmaInv_sigmaMap x.2.2.ne]
  congr 1; field_simp [hne]

/-- Proposition 2.5, eq. (2.13):
`\|\widetilde{M}_n f\|_{[0, 1)} = \|w \widetilde{V}_n(\mathcal{T}^{-1} f)\|_{[0, \infty)}`. -/
theorem supNormIco_modMKZGSOp_eq {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ) :
    supNormIco (modMKZGSOp n f) =
      supNormIci (fun x => weightW x * modBaskakovGSOp n (transformTInv f) x) := by
  rw [supNormIco_def, supNormIci_def,
      ← sigmaEquivIco.iSup_comp (g := fun y : Set.Ici (0 : ℝ) =>
        |weightW y.1 * modBaskakovGSOp n (transformTInv f) y.1|)]
  congr 1; ext x
  change |modMKZGSOp n f x.1| =
    |weightW (sigmaMap x.1) * modBaskakovGSOp n (transformTInv f) (sigmaMap x.1)|
  rw [modMKZGSOp_eq_transformT_modBaskakovGSOp hn f x.2, transformT_eq_weightW_mul x.2.2.ne]

private theorem supNormIco_wD_modMKZGSOp_eq_of_diff {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ)
    (hdiff1 : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (modBaskakovGSOp n (transformTInv f)) (sigmaMap x))
    (hdiff2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (deriv (modBaskakovGSOp n (transformTInv f))) (sigmaMap x)) :
    supNormIco (wD (modMKZGSOp n f)) =
      supNormIci (fun x => weightW x * wcD (modBaskakovGSOp n (transformTInv f)) x) := by
  rw [supNormIco_def, supNormIci_def,
      ← sigmaEquivIco.iSup_comp (g := fun y : Set.Ici (0 : ℝ) =>
        |weightW y.1 * wcD (modBaskakovGSOp n (transformTInv f)) y.1|)]
  congr 1; ext x
  change |wD (modMKZGSOp n f) x.1| =
    |weightW (sigmaMap x.1) * wcD (modBaskakovGSOp n (transformTInv f)) (sigmaMap x.1)|
  rcases eq_or_lt_of_le x.2.1 with hx0 | hxpos
  · simp [← hx0, wD_apply, wcD_apply, phiWeight_apply, psiWeight_apply, sigmaMap_apply]
  · have hxIoo : x.1 ∈ Set.Ioo (0 : ℝ) 1 := ⟨hxpos, x.2.2⟩
    have hev : modMKZGSOp n f =ᶠ[𝓝 x.1]
        transformT (modBaskakovGSOp n (transformTInv f)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hxIoo] with t ht
      exact modMKZGSOp_eq_transformT_modBaskakovGSOp hn f (Set.Ioo_subset_Ico_self ht)
    have hwD_eq : wD (modMKZGSOp n f) x.1 =
        wD (transformT (modBaskakovGSOp n (transformTInv f))) x.1 := by
      rw [wD_apply, wD_apply, Filter.EventuallyEq.deriv_eq (by
        filter_upwards [hev.eventuallyEq_nhds] with t ht; exact ht.deriv_eq)]
    have hF1 : ∀ᶠ y in 𝓝 (sigmaMap x.1),
        DifferentiableAt ℝ (modBaskakovGSOp n (transformTInv f)) y := by
      filter_upwards [isOpen_Ioi.mem_nhds (sigmaMap_mem_Ioi hxIoo)] with y hy
      rw [← sigmaMap_sigmaInv (x := y) (by linarith [Set.mem_Ioi.mp hy])]
      exact hdiff1 (sigmaInv y) (sigmaInv_mem_Ioo hy)
    rw [hwD_eq, wD_transformT_eq hxIoo hF1 (hdiff2 x.1 hxIoo),
        transformT_eq_weightW_mul x.2.2.ne]

/-- Proposition 2.5, eq. (2.14):
`\|\widetilde{D} \widetilde{M}_n f\|_{[0, 1)} =
\|w \widetilde{\mathcal{D}} \widetilde{V}_n(\mathcal{T}^{-1} f)\|_{[0, \infty)}`. -/
theorem supNormIco_wD_modMKZGSOp_eq {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume) :
    supNormIco (wD (modMKZGSOp n f)) =
      supNormIci (fun x => weightW x * wcD (modBaskakovGSOp n (transformTInv f)) x) := by
  have hf_int : IntervalIntegrable f volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (hf.mono_set Set.Ioo_subset_Ico_self).congr_set_ae Ioo_ae_eq_Ioc.symm
  obtain ⟨Cn, hCn⟩ := exists_poly_bound_mkzDurrmeyerCoeff hn hf_int
  obtain ⟨Cn1, hCn1⟩ := exists_poly_bound_mkzDurrmeyerCoeff (by omega : 1 ≤ n + 1) hf_int
  let g : ℝ → ℝ := fun t =>
    ((n : ℝ) + 1) * mkzGSOp (n + 1) f t - (n : ℝ) * mkzGSOp n f t
  have hfun : ∀ m, mkzGSOp m f = fun z => ∑' k, mkzDurrmeyerCoeff m k f * mkzBasis m k z :=
    fun m => funext (mkzGSOp_def m f)
  have hg_d1 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ g t := fun t ht => by
    have ht' : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    have h1 : DifferentiableAt ℝ (mkzGSOp (n + 1) f) t := by
      rw [hfun]; exact (hasDerivAt_tsum_mul_mkzBasis hCn1 ht').differentiableAt
    have h2 : DifferentiableAt ℝ (mkzGSOp n f) t := by
      rw [hfun]; exact (hasDerivAt_tsum_mul_mkzBasis hCn ht').differentiableAt
    exact (h1.const_mul _).sub (h2.const_mul _)
  have hg_d2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv g) t := fun t ht => by
    have ht' : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    have h1 : DifferentiableAt ℝ (deriv (mkzGSOp (n + 1) f)) t := by
      rw [hfun]; exact (hasDerivAt_deriv_tsum_mul_mkzBasis hCn1 ht').differentiableAt
    have h2 : DifferentiableAt ℝ (deriv (mkzGSOp n f)) t := by
      rw [hfun]; exact (hasDerivAt_deriv_tsum_mul_mkzBasis hCn ht').differentiableAt
    have hev : deriv g =ᶠ[𝓝 t] fun s =>
        ((n : ℝ) + 1) * deriv (mkzGSOp (n + 1) f) s - (n : ℝ) * deriv (mkzGSOp n f) s := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      have hs' : s ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
      have hs1 : DifferentiableAt ℝ (mkzGSOp (n + 1) f) s := by
        rw [hfun]; exact (hasDerivAt_tsum_mul_mkzBasis hCn1 hs').differentiableAt
      have hs2 : DifferentiableAt ℝ (mkzGSOp n f) s := by
        rw [hfun]; exact (hasDerivAt_tsum_mul_mkzBasis hCn hs').differentiableAt
      exact ((hs1.hasDerivAt.const_mul _).sub (hs2.hasDerivAt.const_mul _)).deriv
    exact ((h1.const_mul _).sub (h2.const_mul _)).congr_of_eventuallyEq hev
  have hF_eq : ∀ y ∈ Set.Ioi (0 : ℝ),
      modBaskakovGSOp n (transformTInv f) y = transformTInv g y := fun y hy => by
    have hy1 : y ≠ -1 := by linarith [Set.mem_Ioi.mp hy]
    have hx : sigmaInv y ∈ Set.Ico (0 : ℝ) 1 := Set.Ioo_subset_Ico_self (sigmaInv_mem_Ioo hy)
    have hT := modMKZGSOp_eq_transformT_modBaskakovGSOp hn f hx
    rw [modMKZGSOp_eq_linear_comb hn hf_int hx] at hT
    have hg_eq : g (sigmaInv y) = transformT (modBaskakovGSOp n (transformTInv f)) (sigmaInv y) :=
      hT
    have hinv : transformTInv (transformT (modBaskakovGSOp n (transformTInv f))) y =
        modBaskakovGSOp n (transformTInv f) y :=
      transformTInv_transformT hy1
    rw [← hinv]
    simp only [transformTInv_apply, ← sigmaInv_apply y, hg_eq]
  have hF_ev : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      modBaskakovGSOp n (transformTInv f) =ᶠ[𝓝 (sigmaMap x)] transformTInv g := fun x hx => by
    filter_upwards [isOpen_Ioi.mem_nhds (sigmaMap_mem_Ioi hx)] with y hy
    exact hF_eq y hy
  refine supNormIco_wD_modMKZGSOp_eq_of_diff hn f (fun x hx => ?_) (fun x hx => ?_)
  · have hy := sigmaMap_mem_Ioi hx
    have hy1 : sigmaMap x ≠ -1 := by linarith [Set.mem_Ioi.mp hy]
    have hTi : DifferentiableAt ℝ (transformTInv g) (sigmaMap x) :=
      (hasDerivAt_transformTInv (hg_d1 _ (sigmaInv_mem_Ioo hy)).hasDerivAt hy1).differentiableAt
    exact hTi.congr_of_eventuallyEq (hF_ev x hx)
  · have hy := sigmaMap_mem_Ioi hx
    have hy1 : sigmaMap x ≠ -1 := by linarith [Set.mem_Ioi.mp hy]
    have hf1 : ∀ᶠ z in 𝓝 (sigmaInv (sigmaMap x)), DifferentiableAt ℝ g z := by
      filter_upwards [isOpen_Ioo.mem_nhds (sigmaInv_mem_Ioo hy)] with z hz
      exact hg_d1 z hz
    have hTi2 : DifferentiableAt ℝ (deriv (transformTInv g)) (sigmaMap x) :=
      (hasDerivAt_deriv_transformTInv hf1
        (hg_d2 _ (sigmaInv_mem_Ioo hy)).hasDerivAt hy1).differentiableAt
    have hd_ev : deriv (modBaskakovGSOp n (transformTInv f)) =ᶠ[𝓝 (sigmaMap x)]
        deriv (transformTInv g) := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with y hy'
      have hev_y : modBaskakovGSOp n (transformTInv f) =ᶠ[𝓝 y] transformTInv g := by
        filter_upwards [isOpen_Ioi.mem_nhds hy'] with z hz
        exact hF_eq z hz
      exact hev_y.deriv_eq
    exact hTi2.congr_of_eventuallyEq hd_ev

/-- The uniform norm `supNormIco` of `extendIco f` equals the Banach-space norm `‖f‖` on `CB01`. -/
theorem supNormIco_extendIco (f : CB01) : supNormIco (extendIco f) = ‖f‖ := by
  have hb : BddAbove (Set.range fun x : Set.Ico (0 : ℝ) 1 => |extendIco f x.1|) :=
    ⟨‖f‖, by rintro _ ⟨x, rfl⟩; exact abs_extendIco_le f x.1⟩
  rw [supNormIco_def]
  refine le_antisymm (ciSup_le fun x => abs_extendIco_le f x.1)
    ((BoundedContinuousFunction.norm_le
      (le_trans (abs_nonneg _) (le_ciSup hb ⟨0, by norm_num⟩))).mpr fun x => ?_)
  rw [Real.norm_eq_abs, ← extendIco_of_mem f x.2]
  exact le_ciSup hb x

/-- On bounded continuous functions `f : CB01`, the essential supremum `essSupIco (extendIco f)`
equals the uniform norm `‖f‖`. -/
theorem essSupIco_eq_norm_bcf (f : CB01) : essSupIco (extendIco f) = ‖f‖ := by
  have hmeas : AEStronglyMeasurable (extendIco f) (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    (extendIco_continuousOn f).aestronglyMeasurable measurableSet_Ico
  have hle_eLp : eLpNorm (extendIco f) ⊤ (volume.restrict (Set.Ico (0 : ℝ) 1)) ≤
      ENNReal.ofReal ‖f‖ := by
    rw [eLpNorm_exponent_top hmeas, eLpNormEssSup_eq_essSup_eNorm]
    refine essSup_le_of_ae_le _ ?_
    filter_upwards with x
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (abs_extendIco_le f x)
  have hne_top : eLpNorm (extendIco f) ⊤ (volume.restrict (Set.Ico (0 : ℝ) 1)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_eLp
  refine le_antisymm ?_ ((BoundedContinuousFunction.norm_le (essSupIco_nonneg _)).mpr fun x => ?_)
  · rw [essSupIco_def]
    calc (eLpNorm (extendIco f) ⊤ (volume.restrict (Set.Ico (0 : ℝ) 1))).toReal
        ≤ (ENNReal.ofReal ‖f‖).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_eLp
      _ = ‖f‖ := ENNReal.toReal_ofReal (norm_nonneg f)
  · rw [Real.norm_eq_abs]
    by_contra hlt; push Not at hlt
    let r : ℝ := (essSupIco (extendIco f) + |f x|) / 2
    have hr1 : essSupIco (extendIco f) < r := by dsimp only [r]; linarith
    have hr2 : r < |f x| := by dsimp only [r]; linarith
    obtain ⟨δ, hδ, hcont⟩ :=
      Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := x)) (|f x| - r) (sub_pos.mpr hr2)
    let a : ℝ := max 0 (x.1 - δ)
    let b : ℝ := min 1 (x.1 + δ)
    have hab : a < b := by
      simp only [a, b, max_lt_iff, lt_min_iff]
      exact ⟨⟨by norm_num, by linarith [x.2.1, x.2.2]⟩,
             ⟨by linarith [x.2.1, x.2.2], by linarith⟩⟩
    have hsub : Set.Ioo a b ⊆ Set.Ico (0 : ℝ) 1 := fun y hy =>
      ⟨le_trans (le_max_left _ _) hy.1.le, lt_of_lt_of_le hy.2 (min_le_left _ _)⟩
    have hae : ∀ᵐ y ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
        ‖extendIco f y‖ₑ ≤ eLpNorm (extendIco f) ⊤ (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
      rw [eLpNorm_exponent_top hmeas, eLpNormEssSup_eq_essSup_eNorm]
      exact ENNReal.ae_le_essSup _
    have hpos : (volume.restrict (Set.Ico (0 : ℝ) 1)) (Set.Ioo a b) ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub, Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
    obtain ⟨y, hyIoo, hyle⟩ : ∃ y ∈ Set.Ioo a b,
        ‖extendIco f y‖ₑ ≤ eLpNorm (extendIco f) ⊤ (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
      by_contra hall; push Not at hall
      exact hpos (measure_mono_null (fun y hy => not_le.mpr (hall y hy)) (ae_iff.mp hae))
    have hyIco : y ∈ Set.Ico (0 : ℝ) 1 := hsub hyIoo
    have hdist : dist (⟨y, hyIco⟩ : Set.Ico (0 : ℝ) 1) x < δ := by
      change |y - x.1| < δ
      rw [abs_lt]
      exact ⟨by linarith [lt_of_le_of_lt (le_max_right (0 : ℝ) (x.1 - δ)) hyIoo.1],
             by linarith [lt_of_lt_of_le hyIoo.2 (min_le_right (1 : ℝ) (x.1 + δ))]⟩
    have hfdist : |f ⟨y, hyIco⟩ - f x| < |f x| - r := by simpa [Real.dist_eq] using hcont hdist
    have hfy_gt : r < |extendIco f y| := by
      rw [extendIco_of_mem f hyIco]
      have htri := abs_sub_abs_le_abs_sub (f x) (f ⟨y, hyIco⟩)
      rw [abs_sub_comm] at htri; linarith
    have hfy_le : |extendIco f y| ≤ essSupIco (extendIco f) := by
      rw [essSupIco_def]; rw [Real.eNorm_eq_ofReal_abs] at hyle
      simpa [ENNReal.toReal_ofReal (abs_nonneg _)] using ENNReal.toReal_mono hne_top hyle
    linarith

end

end Papers.arxiv_2506_14392
