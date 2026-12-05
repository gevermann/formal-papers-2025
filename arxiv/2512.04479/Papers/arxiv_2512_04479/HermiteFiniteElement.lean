module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnav Gupta, "Irreversibility condition and
   stability of equilibria in the inverse-deformation approach to fracture", arXiv:2512.04479
   (v2), https://arxiv.org/abs/2512.04479. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2512_04479.RescaledVariational

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.LocallyFinite
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Rescaled Second Variation and Cubic Hermite Finite-Element Discretization

Formalization of the rescaled second variation and cubic Hermite finite-element stability
discretization from Section 5 ("Numerical stability results using Criterion 2", Section 5.2) of
arXiv:2512.04479 (v2) under standard Lean axioms: the rescaled reduced variation space
$\mathcal{S}_u^2$, the rescaled second variation `\eqref{usv}` and its scaling equivalence with the
physical second variation, piecewise cubic Hermite finite-element interpolation on $[0, 1]$ with
element-wise value, strain, and curvature representations, and the symmetric reduced Gram matrix
$G(U)$.

## Main definitions

* `Papers.arxiv_2512_04479.rescaledReducedVariations`,
  `Papers.arxiv_2512_04479.rescaledSecondVariationBilin`,
  `Papers.arxiv_2512_04479.rescaledSecondVariation`.
* `Papers.arxiv_2512_04479.hermiteH00`, `Papers.arxiv_2512_04479.hermiteH10`,
  `Papers.arxiv_2512_04479.hermiteH01`, `Papers.arxiv_2512_04479.hermiteH11`,
  `Papers.arxiv_2512_04479.hermiteInterp`.
* `Papers.arxiv_2512_04479.discreteBrokenNodes`,
  `Papers.arxiv_2512_04479.HermiteReducedDof`,
  `Papers.arxiv_2512_04479.hermiteReducedVariation`,
  `Papers.arxiv_2512_04479.hermiteGramMatrix`.

## Main results

* `Papers.arxiv_2512_04479.mem_rescaledReducedVariations_iff_unrescaleTestFromUnit`,
  `Papers.arxiv_2512_04479.rescaledSecondVariationBilin_symm`,
  `Papers.arxiv_2512_04479.rescaledSecondVariationBilin_add_right`,
  `Papers.arxiv_2512_04479.rescaledSecondVariationBilin_add_left`,
  `Papers.arxiv_2512_04479.rescaledSecondVariationBilin_smul_right`,
  `Papers.arxiv_2512_04479.rescaledSecondVariationBilin_smul_left`,
  `Papers.arxiv_2512_04479.rescaledSecondVariation_rescaleToUnit`.
* `Papers.arxiv_2512_04479.invDefVal_hermiteInterp_node`,
  `Papers.arxiv_2512_04479.invDefStrain_hermiteInterp_node`,
  `Papers.arxiv_2512_04479.invDefVal_hermiteInterp_eq_on_elem`,
  `Papers.arxiv_2512_04479.invDefStrain_hermiteInterp_eq_on_elem`,
  `Papers.arxiv_2512_04479.invDefCurv_hermiteInterp_eq_on_elem_ae`,
  `Papers.arxiv_2512_04479.hermiteInterp_eq_zero_on_elem`,
  `Papers.arxiv_2512_04479.invDefCurv_hermiteInterp_eq_zero_on_elem_ae`.
* `Papers.arxiv_2512_04479.hermiteGramMatrix_isSymm`,
  `Papers.arxiv_2512_04479.rescaledSecondVariation_hermiteReducedVariation_eq_quadForm`.

## Source correspondence

* `1D_Dissipation.tex` (Section 5.2, lines 824–851):
  * Rescaled reduced variations $\mathcal{S}_u^2$ (line 827) and rescaled second variation
    `\eqref{usv}` (lines 830–831): `rescaledReducedVariations`,
    `mem_rescaledReducedVariations_iff_unrescaleTestFromUnit`, `rescaledSecondVariationBilin`,
    `rescaledSecondVariation`, `rescaledSecondVariation_rescaleToUnit`.
  * Piecewise cubic Hermite FE discretization on $[0, 1]$, discrete broken nodes $\mathcal{B}_u^d$,
    reduced DOF subspace, and symmetric reduced Gram matrix $G(U)$ (lines 834–851):
    `hermiteH00`–`hermiteH11`, `hermiteInterp`, `invDefVal_hermiteInterp_node`,
    `invDefStrain_hermiteInterp_node`, `invDefVal_hermiteInterp_eq_on_elem`,
    `invDefStrain_hermiteInterp_eq_on_elem`, `invDefCurv_hermiteInterp_eq_on_elem_ae`,
    `hermiteInterp_eq_zero_on_elem`, `invDefCurv_hermiteInterp_eq_zero_on_elem_ae`,
    `discreteBrokenNodes`, `HermiteReducedDof`, `hermiteReducedVariation`, `hermiteGramMatrix`,
    `hermiteGramMatrix_isSymm`, `rescaledSecondVariation_hermiteReducedVariation_eq_quadForm`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Matrix Topology

namespace Papers.arxiv_2512_04479

/-! ### 3. Rescaled Second Variation & Cubic Hermite FE Discretization -/

section SecondVariationAndHermiteFE

private lemma intervalIntegral_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Ioo a b)] g) : (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 h, Measure.ae_ne volume b] with x hx hb hI
  rw [uIoc_of_le hab] at hI; exact hx ⟨hI.1, lt_of_le_of_ne hI.2 hb⟩

/-- Rescaled reduced stability variation space
`S_u = {v ∈ H²(0, 1) ∩ H¹_0(0, 1) : v'(s) = 0, v(s) = 0 ∀ s ∈ B_u}`. -/
def rescaledReducedVariations (u : BarH2 1) : Set (BarH2 1) :=
  {v | v ∈ testSubmodule zero_lt_one ∧
    (∀ s ∈ rescaledBrokenSet u, invDefStrain zero_lt_one v s = 0) ∧
    ∀ s ∈ rescaledBrokenSet u, invDefVal zero_lt_one v s = 0}
theorem rescaledReducedVariations_def (u : BarH2 1) :
    rescaledReducedVariations u = {v | v ∈ testSubmodule zero_lt_one ∧
      (∀ s ∈ rescaledBrokenSet u, invDefStrain zero_lt_one v s = 0) ∧
      ∀ s ∈ rescaledBrokenSet u, invDefVal zero_lt_one v s = 0} := by rfl
@[grind =]
theorem mem_rescaledReducedVariations_iff (u v : BarH2 1) :
    v ∈ rescaledReducedVariations u ↔ v ∈ testSubmodule zero_lt_one ∧
      (∀ s ∈ rescaledBrokenSet u, invDefStrain zero_lt_one v s = 0) ∧
      ∀ s ∈ rescaledBrokenSet u, invDefVal zero_lt_one v s = 0 := by rfl
theorem mem_rescaledReducedVariations_iff_unrescaleTestFromUnit {lam : ℝ} (hlam : 0 < lam)
    (h : BarH2 lam) (v : BarH2 1) :
    v ∈ rescaledReducedVariations (rescaleToUnit hlam h) ↔
      unrescaleTestFromUnit hlam v ∈ reducedVariations hlam h := by
  rw [mem_rescaledReducedVariations_iff, mem_reducedVariations_iff, mem_admissibleVariations_iff,
    unrescaleTestFromUnit_mem_testSubmodule_iff hlam v]
  have hB : ∀ {y : ℝ}, y ∈ brokenSet hlam h →
      y ∈ Icc 0 lam ∧ y / lam ∈ rescaledBrokenSet (rescaleToUnit hlam h) := fun hyB ↦
    ⟨(mem_brokenSet_iff hlam h _).1 hyB |>.1,
      (mem_rescaledBrokenSet_iff_lam_mul_mem_brokenSet hlam h _).2
        (by rwa [mul_div_cancel₀ _ hlam.ne'])⟩
  refine ⟨fun ⟨ht, hv', hv⟩ ↦ ⟨⟨ht, fun y hy ↦ ?_, fun yc hyc ↦ ?_⟩,
    fun y hy ↦ ?_, fun y hy ↦ ?_⟩, fun ⟨⟨ht, _, _⟩, hψ', hψ⟩ ↦ ⟨ht, fun s hs ↦ ?_, fun s hs ↦ ?_⟩⟩
  · rw [invDefStrain_unrescaleTestFromUnit hlam v (hB hy).1, hv' _ (hB hy).2, mul_zero]
  · have hy := crackFaces_subset_brokenSet hlam h hyc
    rw [invDefVal_unrescaleTestFromUnit hlam v (hB hy).1, hv _ (hB hy).2]
  · rw [invDefStrain_unrescaleTestFromUnit hlam v (hB hy).1, hv' _ (hB hy).2, mul_zero]
  · rw [invDefVal_unrescaleTestFromUnit hlam v (hB hy).1, hv _ (hB hy).2]
  · have hls := (mem_rescaledBrokenSet_iff_lam_mul_mem_brokenSet hlam h s).1 hs
    have h1 := hψ' (lam * s) hls
    rw [invDefStrain_unrescaleTestFromUnit hlam v ((mem_brokenSet_iff hlam h _).1 hls).1,
      mul_div_cancel_left₀ _ hlam.ne', mul_eq_zero] at h1
    exact h1.resolve_left (one_div_pos.2 hlam).ne'
  · have hls := (mem_rescaledBrokenSet_iff_lam_mul_mem_brokenSet hlam h s).1 hs
    have h1 := hψ (lam * s) hls
    rwa [invDefVal_unrescaleTestFromUnit hlam v ((mem_brokenSet_iff hlam h _).1 hls).1,
      mul_div_cancel_left₀ _ hlam.ne'] at h1

/-- Bilinear rescaled second variation `SV[lam, u; v, w]` on `BarH2 1`. -/
def rescaledSecondVariationBilin (ε : ℝ) (W_star : ℝ → ℝ) (lam : ℝ)
    (u v w : BarH2 1) : ℝ :=
  (1 / lam ^ 3) * ∫ s in (0 : ℝ)..1, (ε ^ 2 * invDefCurv v s * invDefCurv w s +
      lam ^ 2 * invModulus W_star ((1 + invDefStrain zero_lt_one u s) / lam) *
        invDefStrain zero_lt_one v s * invDefStrain zero_lt_one w s)
theorem rescaledSecondVariationBilin_def (ε : ℝ) (W_star : ℝ → ℝ) (lam : ℝ) (u v w : BarH2 1) :
    rescaledSecondVariationBilin ε W_star lam u v w = (1 / lam ^ 3) * ∫ s in (0 : ℝ)..1,
        (ε ^ 2 * invDefCurv v s * invDefCurv w s +
          lam ^ 2 * invModulus W_star ((1 + invDefStrain zero_lt_one u s) / lam) *
            invDefStrain zero_lt_one v s * invDefStrain zero_lt_one w s) := by rfl
theorem rescaledSecondVariationBilin_symm (ε : ℝ) (W_star : ℝ → ℝ) (lam : ℝ) (u v w : BarH2 1) :
    rescaledSecondVariationBilin ε W_star lam u v w =
      rescaledSecondVariationBilin ε W_star lam u w v := by
  rw [rescaledSecondVariationBilin_def, rescaledSecondVariationBilin_def]; congr 1
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring
private lemma intervalIntegrable_rescaledSecondVariationBilin (ε : ℝ) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (lam : ℝ) (u v w : BarH2 1) :
    IntervalIntegrable (fun s ↦ ε ^ 2 * invDefCurv v s * invDefCurv w s +
        lam ^ 2 * invModulus W_star ((1 + invDefStrain zero_lt_one u s) / lam) *
          invDefStrain zero_lt_one v s * invDefStrain zero_lt_one w s) volume 0 1 := by
  have h1 : IntervalIntegrable (fun s ↦ ε ^ 2 * invDefCurv v s * invDefCurv w s) volume 0 1 :=
    ((intervalIntegrable_invDefCurv_mul zero_lt_one v w).const_mul (ε ^ 2)).congr fun _ _ ↦ by ring
  have harg : Continuous (fun s : ℝ ↦ ((1 : ℝ) + invDefStrain zero_lt_one u s) / lam) :=
    ((continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)).add
      (continuous_invDefStrain zero_lt_one u)).div_const lam
  have hcont : Continuous (fun s ↦ lam ^ 2 * invModulus W_star
      ((1 + invDefStrain zero_lt_one u s) / lam) *
      invDefStrain zero_lt_one v s * invDefStrain zero_lt_one w s) :=
    (((continuous_const : Continuous fun _ : ℝ ↦ lam ^ 2).mul
      ((continuous_invModulus hWs).comp harg)).mul (continuous_invDefStrain zero_lt_one v)).mul
      (continuous_invDefStrain zero_lt_one w)
  exact h1.add (hcont.intervalIntegrable 0 1)
theorem rescaledSecondVariationBilin_add_right (ε : ℝ) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (lam : ℝ) (u v w₁ w₂ : BarH2 1) :
    rescaledSecondVariationBilin ε W_star lam u v (w₁ + w₂) =
      rescaledSecondVariationBilin ε W_star lam u v w₁ +
        rescaledSecondVariationBilin ε W_star lam u v w₂ := by
  rw [rescaledSecondVariationBilin_def, rescaledSecondVariationBilin_def,
    rescaledSecondVariationBilin_def, ← mul_add, ← intervalIntegral.integral_add
      (intervalIntegrable_rescaledSecondVariationBilin ε hWs lam u v w₁)
      (intervalIntegrable_rescaledSecondVariationBilin ε hWs lam u v w₂)]; congr 1
  refine intervalIntegral_congr_Ioo zero_le_one ?_
  filter_upwards [invDefCurv_add_ae w₁ w₂] with s hs; rw [hs, invDefStrain_add]; ring
theorem rescaledSecondVariationBilin_add_left (ε : ℝ) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (lam : ℝ) (u v₁ v₂ w : BarH2 1) :
    rescaledSecondVariationBilin ε W_star lam u (v₁ + v₂) w =
      rescaledSecondVariationBilin ε W_star lam u v₁ w +
        rescaledSecondVariationBilin ε W_star lam u v₂ w := by
  rw [rescaledSecondVariationBilin_symm, rescaledSecondVariationBilin_add_right ε hWs,
    rescaledSecondVariationBilin_symm ε W_star lam u w v₁,
    rescaledSecondVariationBilin_symm ε W_star lam u w v₂]
theorem rescaledSecondVariationBilin_smul_right (ε : ℝ) (W_star : ℝ → ℝ) (lam c : ℝ)
    (u v w : BarH2 1) :
    rescaledSecondVariationBilin ε W_star lam u v (c • w) =
      c * rescaledSecondVariationBilin ε W_star lam u v w := by
  rw [rescaledSecondVariationBilin_def, rescaledSecondVariationBilin_def, show (∫ s in (0 : ℝ)..1,
      (ε ^ 2 * invDefCurv v s * invDefCurv (c • w) s +
        lam ^ 2 * invModulus W_star ((1 + invDefStrain zero_lt_one u s) / lam) *
          invDefStrain zero_lt_one v s * invDefStrain zero_lt_one (c • w) s)) =
      c * ∫ s in (0 : ℝ)..1, (ε ^ 2 * invDefCurv v s * invDefCurv w s +
          lam ^ 2 * invModulus W_star ((1 + invDefStrain zero_lt_one u s) / lam) *
            invDefStrain zero_lt_one v s * invDefStrain zero_lt_one w s) by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral_congr_Ioo zero_le_one ?_
      filter_upwards [invDefCurv_smul_ae c w] with s hs; rw [hs, invDefStrain_smul]; ring]; ring
theorem rescaledSecondVariationBilin_smul_left (ε : ℝ) (W_star : ℝ → ℝ) (lam c : ℝ)
    (u v w : BarH2 1) :
    rescaledSecondVariationBilin ε W_star lam u (c • v) w =
      c * rescaledSecondVariationBilin ε W_star lam u v w := by
  rw [rescaledSecondVariationBilin_symm, rescaledSecondVariationBilin_smul_right,
    rescaledSecondVariationBilin_symm]

/-- Quadratic rescaled second variation `\eqref{usv}`:
`SV[lam, u; v, v] = (1 / lam^3) ∫_0^1 {ε^2 (v'')^2 + lam^2 M*((1 + u') / lam) (v')^2} ds`. -/
def rescaledSecondVariation (ε : ℝ) (W_star : ℝ → ℝ) (lam : ℝ) (u v : BarH2 1) : ℝ :=
  rescaledSecondVariationBilin ε W_star lam u v v
theorem rescaledSecondVariation_def (ε : ℝ) (W_star : ℝ → ℝ) (lam : ℝ) (u v : BarH2 1) :
    rescaledSecondVariation ε W_star lam u v = (1 / lam ^ 3) * ∫ s in (0 : ℝ)..1,
        (ε ^ 2 * (invDefCurv v s) ^ 2 +
          lam ^ 2 * invModulus W_star ((1 + invDefStrain zero_lt_one u s) / lam) *
            (invDefStrain zero_lt_one v s) ^ 2) := by
  rw [rescaledSecondVariation, rescaledSecondVariationBilin_def]; congr 1
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Equivalence between `rescaledSecondVariation` on `[0, 1]` and `secondVariation` on
`[0, lam]`. -/
theorem rescaledSecondVariation_rescaleToUnit (ε : ℝ) (W_star : ℝ → ℝ) {lam : ℝ}
    (hlam : 0 < lam) (h η : BarH2 lam) :
    rescaledSecondVariation ε W_star lam (rescaleToUnit hlam h) (rescaleTestToUnit hlam η) =
      secondVariation ε W_star hlam h η := by
  have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
    (fun y ↦ ε ^ 2 * (invDefCurv η y) ^ 2 +
      invModulus W_star (invDefStrain hlam h y) * (invDefStrain hlam η y) ^ 2) hlam.ne'
  rw [mul_zero, mul_one, smul_eq_mul] at hcomp
  rw [secondVariation_def, show (∫ y in (0 : ℝ)..lam, (ε ^ 2 * (invDefCurv η y) ^ 2 +
        invModulus W_star (invDefStrain hlam h y) * (invDefStrain hlam η y) ^ 2)) =
      lam * ∫ s in (0 : ℝ)..1, (ε ^ 2 * (invDefCurv η (lam * s)) ^ 2 +
          invModulus W_star (invDefStrain hlam h (lam * s)) *
            (invDefStrain hlam η (lam * s)) ^ 2) by
    rw [hcomp, mul_inv_cancel_left₀ hlam.ne'], rescaledSecondVariation_def,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral_congr_Ioo zero_le_one ?_
  filter_upwards [invDefCurv_rescaleTestToUnit_ae hlam η,
    ae_restrict_mem measurableSet_Ioo] with s hcs hsIoo
  have hsIcc := Ioo_subset_Icc_self hsIoo
  rw [hcs, invDefStrain_rescaleToUnit hlam h hsIcc,
    invDefStrain_rescaleTestToUnit hlam η hsIcc, add_sub_cancel,
    mul_div_cancel_left₀ _ hlam.ne']; field_simp [hlam.ne']

/-- Standard cubic Hermite shape function `H_{00}(t) = 2 t^3 - 3 t^2 + 1` on `[0, 1]`. -/
def hermiteH00 (t : ℝ) : ℝ := 2 * t ^ 3 - 3 * t ^ 2 + 1
theorem hermiteH00_def (t : ℝ) : hermiteH00 t = 2 * t ^ 3 - 3 * t ^ 2 + 1 := by rfl

/-- Standard cubic Hermite shape function `H_{10}(t) = t^3 - 2 t^2 + t` on `[0, 1]`. -/
def hermiteH10 (t : ℝ) : ℝ := t ^ 3 - 2 * t ^ 2 + t
theorem hermiteH10_def (t : ℝ) : hermiteH10 t = t ^ 3 - 2 * t ^ 2 + t := by rfl

/-- Standard cubic Hermite shape function `H_{01}(t) = -2 t^3 + 3 t^2` on `[0, 1]`. -/
def hermiteH01 (t : ℝ) : ℝ := -2 * t ^ 3 + 3 * t ^ 2
theorem hermiteH01_def (t : ℝ) : hermiteH01 t = -2 * t ^ 3 + 3 * t ^ 2 := by rfl

/-- Standard cubic Hermite shape function `H_{11}(t) = t^3 - t^2` on `[0, 1]`. -/
def hermiteH11 (t : ℝ) : ℝ := t ^ 3 - t ^ 2
theorem hermiteH11_def (t : ℝ) : hermiteH11 t = t ^ 3 - t ^ 2 := by rfl
@[simp, grind =] theorem hermiteH00_zero : hermiteH00 0 = 1 := by norm_num [hermiteH00_def]
@[simp, grind =] theorem hermiteH00_one : hermiteH00 1 = 0 := by norm_num [hermiteH00_def]
@[simp, grind =] theorem hermiteH10_zero : hermiteH10 0 = 0 := by norm_num [hermiteH10_def]
@[simp, grind =] theorem hermiteH10_one : hermiteH10 1 = 0 := by norm_num [hermiteH10_def]
@[simp, grind =] theorem hermiteH01_zero : hermiteH01 0 = 0 := by norm_num [hermiteH01_def]
@[simp, grind =] theorem hermiteH01_one : hermiteH01 1 = 1 := by norm_num [hermiteH01_def]
@[simp, grind =] theorem hermiteH11_zero : hermiteH11 0 = 0 := by norm_num [hermiteH11_def]
@[simp, grind =] theorem hermiteH11_one : hermiteH11 1 = 0 := by norm_num [hermiteH11_def]
private def hermiteDH00 (t : ℝ) : ℝ := 6 * t ^ 2 - 6 * t
private def hermiteDH10 (t : ℝ) : ℝ := 3 * t ^ 2 - 4 * t + 1
private def hermiteDH01 (t : ℝ) : ℝ := -6 * t ^ 2 + 6 * t
private def hermiteDH11 (t : ℝ) : ℝ := 3 * t ^ 2 - 2 * t
private def hermiteDDH00 (t : ℝ) : ℝ := 12 * t - 6
private def hermiteDDH10 (t : ℝ) : ℝ := 6 * t - 4
private def hermiteDDH01 (t : ℝ) : ℝ := -12 * t + 6
private def hermiteDDH11 (t : ℝ) : ℝ := 6 * t - 2
private lemma hasDerivAt_hermiteH (t : ℝ) :
    HasDerivAt hermiteH00 (hermiteDH00 t) t ∧ HasDerivAt hermiteH10 (hermiteDH10 t) t ∧
    HasDerivAt hermiteH01 (hermiteDH01 t) t ∧ HasDerivAt hermiteH11 (hermiteDH11 t) t :=
  ⟨((((hasDerivAt_pow 3 t).const_mul 2).sub ((hasDerivAt_pow 2 t).const_mul 3)).add_const
      1).congr_deriv (by dsimp [hermiteDH00]; ring),
    (((hasDerivAt_pow 3 t).sub ((hasDerivAt_pow 2 t).const_mul 2)).add
      (hasDerivAt_id t)).congr_deriv (by dsimp [hermiteDH10, id_eq]; ring),
    (((hasDerivAt_pow 3 t).const_mul (-2)).add
      ((hasDerivAt_pow 2 t).const_mul 3)).congr_deriv (by dsimp [hermiteDH01]; ring),
    ((hasDerivAt_pow 3 t).sub (hasDerivAt_pow 2 t)).congr_deriv (by dsimp [hermiteDH11]; ring)⟩
private lemma hasDerivAt_hermiteDH (t : ℝ) :
    HasDerivAt hermiteDH00 (hermiteDDH00 t) t ∧ HasDerivAt hermiteDH10 (hermiteDDH10 t) t ∧
    HasDerivAt hermiteDH01 (hermiteDDH01 t) t ∧ HasDerivAt hermiteDH11 (hermiteDDH11 t) t :=
  ⟨(((hasDerivAt_pow 2 t).const_mul 6).sub ((hasDerivAt_id t).const_mul 6)).congr_deriv
      (by dsimp [hermiteDDH00, id_eq]; ring),
    ((((hasDerivAt_pow 2 t).const_mul 3).sub ((hasDerivAt_id t).const_mul 4)).add_const
      1).congr_deriv (by dsimp [hermiteDDH10, id_eq]; ring),
    (((hasDerivAt_pow 2 t).const_mul (-6)).add ((hasDerivAt_id t).const_mul 6)).congr_deriv
      (by dsimp [hermiteDDH01, id_eq]; ring),
    (((hasDerivAt_pow 2 t).const_mul 3).sub ((hasDerivAt_id t).const_mul 2)).congr_deriv
      (by dsimp [hermiteDDH11, id_eq]; ring)⟩
private def hermiteElemVal {N_tot : ℕ} (V : Fin (N_tot + 1) → ℝ × ℝ) (e : Fin N_tot) (s : ℝ) : ℝ :=
  let Δ : ℝ := 1 / N_tot; let t : ℝ := (s - (e : ℝ) * Δ) / Δ
  (V e.castSucc).1 * hermiteH00 t + Δ * (V e.castSucc).2 * hermiteH10 t +
    (V e.succ).1 * hermiteH01 t + Δ * (V e.succ).2 * hermiteH11 t
private def hermiteElemDeriv {N_tot : ℕ} (V : Fin (N_tot + 1) → ℝ × ℝ) (e : Fin N_tot)
    (s : ℝ) : ℝ :=
  let Δ : ℝ := 1 / N_tot; let t : ℝ := (s - (e : ℝ) * Δ) / Δ
  (1 / Δ) * ((V e.castSucc).1 * hermiteDH00 t + Δ * (V e.castSucc).2 * hermiteDH10 t +
    (V e.succ).1 * hermiteDH01 t + Δ * (V e.succ).2 * hermiteDH11 t)
private def hermiteElemCurv {N_tot : ℕ} (V : Fin (N_tot + 1) → ℝ × ℝ) (e : Fin N_tot)
    (s : ℝ) : ℝ :=
  let Δ : ℝ := 1 / N_tot; let t : ℝ := (s - (e : ℝ) * Δ) / Δ
  (1 / Δ ^ 2) * ((V e.castSucc).1 * hermiteDDH00 t + Δ * (V e.castSucc).2 * hermiteDDH10 t +
    (V e.succ).1 * hermiteDDH01 t + Δ * (V e.succ).2 * hermiteDDH11 t)
private lemma hasDerivAt_hermiteElemVal {N_tot : ℕ} (V : Fin (N_tot + 1) → ℝ × ℝ)
    (e : Fin N_tot) (s : ℝ) : HasDerivAt (hermiteElemVal V e) (hermiteElemDeriv V e s) s := by
  let Δ : ℝ := 1 / N_tot; let t : ℝ := (s - (e : ℝ) * Δ) / Δ
  have hdt : HasDerivAt (fun x : ℝ ↦ (x - (e : ℝ) * Δ) / Δ) (1 / Δ) s := by
    simpa [one_div] using ((hasDerivAt_id s).sub_const ((e : ℝ) * Δ)).div_const Δ
  obtain ⟨h00, h10, h01, h11⟩ := hasDerivAt_hermiteH t
  exact (((((h00.comp s hdt).const_mul (V e.castSucc).1).add
    ((h10.comp s hdt).const_mul (Δ * (V e.castSucc).2))).add
    ((h01.comp s hdt).const_mul (V e.succ).1)).add
    ((h11.comp s hdt).const_mul (Δ * (V e.succ).2))).congr_deriv
    (by dsimp [hermiteElemDeriv, Δ, t]; ring)
private lemma hasDerivAt_hermiteElemDeriv {N_tot : ℕ} (hN : 1 ≤ N_tot)
    (V : Fin (N_tot + 1) → ℝ × ℝ) (e : Fin N_tot) (s : ℝ) :
    HasDerivAt (hermiteElemDeriv V e) (hermiteElemCurv V e s) s := by
  have hΔ : (0 : ℝ) < 1 / N_tot := one_div_pos.2 (Nat.cast_pos.2 (Nat.succ_le_iff.1 hN))
  let Δ : ℝ := 1 / N_tot; let t : ℝ := (s - (e : ℝ) * Δ) / Δ
  have hdt : HasDerivAt (fun x : ℝ ↦ (x - (e : ℝ) * Δ) / Δ) (1 / Δ) s := by
    simpa [one_div] using ((hasDerivAt_id s).sub_const ((e : ℝ) * Δ)).div_const Δ
  obtain ⟨h00, h10, h01, h11⟩ := hasDerivAt_hermiteDH t
  refine ((((((h00.comp s hdt).const_mul (V e.castSucc).1).add
    ((h10.comp s hdt).const_mul (Δ * (V e.castSucc).2))).add
    ((h01.comp s hdt).const_mul (V e.succ).1)).add
    ((h11.comp s hdt).const_mul (Δ * (V e.succ).2))).const_mul (1 / Δ)).congr_deriv ?_
  dsimp [hermiteElemCurv, Δ, t]; field_simp [hΔ.ne']
private lemma hermiteElem_endpoints {N_tot : ℕ} (hN : 1 ≤ N_tot)
    (V : Fin (N_tot + 1) → ℝ × ℝ) (e : Fin N_tot) :
    hermiteElemVal V e ((e : ℝ) * (1 / N_tot)) = (V e.castSucc).1 ∧
    hermiteElemVal V e (((e.succ : Fin (N_tot + 1)) : ℝ) * (1 / N_tot)) = (V e.succ).1 ∧
    hermiteElemDeriv V e ((e : ℝ) * (1 / N_tot)) = (V e.castSucc).2 ∧
    hermiteElemDeriv V e (((e.succ : Fin (N_tot + 1)) : ℝ) * (1 / N_tot)) = (V e.succ).2 := by
  have hΔ : (1 : ℝ) / N_tot ≠ 0 := (one_div_pos.2 (Nat.cast_pos.2 (Nat.succ_le_iff.1 hN))).ne'
  have ht : (((e.succ : Fin (N_tot + 1)) : ℝ) * (1 / (N_tot : ℝ)) -
      (e : ℝ) * (1 / (N_tot : ℝ))) / (1 / (N_tot : ℝ)) = 1 := by
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]; field_simp [hΔ]; ring
  refine ⟨by simp [hermiteElemVal], ?_, ?_, ?_⟩
  · dsimp only [hermiteElemVal]; rw [ht, hermiteH00_one, hermiteH10_one, hermiteH01_one,
      hermiteH11_one]; ring
  · simp only [hermiteElemDeriv, sub_self, zero_div, hermiteDH00, hermiteDH10, hermiteDH01,
      hermiteDH11]; field_simp [hΔ]; ring
  · dsimp only [hermiteElemDeriv]; rw [ht]
    dsimp only [hermiteDH00, hermiteDH10, hermiteDH01, hermiteDH11]; field_simp [hΔ]; ring
private def hermiteElemIdx {N_tot : ℕ} (hN : 1 ≤ N_tot) (s : ℝ) : Fin N_tot :=
  ⟨min ⌊s * N_tot⌋.toNat (N_tot - 1),
    Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (Nat.succ_le_iff.1 hN) Nat.one_pos)⟩
private lemma hermiteElemIdx_eq_of_mem_Ico {N_tot : ℕ} (hN : 1 ≤ N_tot) (e : Fin N_tot) {s : ℝ}
    (hs0 : (e : ℝ) * (1 / N_tot) ≤ s) (hs1 : s < ((e.succ : Fin (N_tot + 1)) : ℝ) * (1 / N_tot)) :
    hermiteElemIdx hN s = e := by
  have hNpos : (0 : ℝ) < N_tot := Nat.cast_pos.2 (Nat.succ_le_iff.1 hN)
  have hfl : ⌊s * N_tot⌋ = (e : ℤ) := Int.floor_eq_iff.2 ⟨by
    have h1 := mul_le_mul_of_nonneg_right hs0 hNpos.le
    rwa [mul_assoc, one_div_mul_cancel hNpos.ne', mul_one] at h1, by
    have h1 := mul_lt_mul_of_pos_right hs1 hNpos
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one, Int.cast_natCast] at h1 ⊢
    rwa [mul_assoc, one_div_mul_cancel hNpos.ne', mul_one] at h1⟩
  ext; dsimp [hermiteElemIdx]; rw [hfl, Int.toNat_natCast]
  exact Nat.min_eq_left (Nat.le_sub_one_of_lt e.2)
private lemma hermiteElemIdx_one {N_tot : ℕ} (hN : 1 ≤ N_tot) {s : ℝ} (hs : 1 ≤ s) :
    hermiteElemIdx hN s = ⟨N_tot - 1, Nat.sub_lt (Nat.succ_le_iff.1 hN) Nat.one_pos⟩ := by
  have hNpos : (0 : ℝ) < N_tot := Nat.cast_pos.2 (Nat.succ_le_iff.1 hN)
  have hfl : (N_tot : ℤ) ≤ ⌊s * N_tot⌋ := Int.le_floor.2 (by push_cast; nlinarith)
  ext; dsimp [hermiteElemIdx]; exact Nat.min_eq_right (le_trans (Nat.sub_le N_tot 1) (by omega))
private lemma hermiteElemIdx_bounds {N_tot : ℕ} (hN : 1 ≤ N_tot) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ((hermiteElemIdx hN s : ℕ) : ℝ) * (1 / N_tot) ≤ s ∧
      s ≤ (((hermiteElemIdx hN s).succ : Fin (N_tot + 1)) : ℝ) * (1 / N_tot) := by
  have hNpos : (0 : ℝ) < N_tot := Nat.cast_pos.2 (Nat.succ_le_iff.1 hN)
  have hΔ : (0 : ℝ) < 1 / N_tot := one_div_pos.2 hNpos
  let e := hermiteElemIdx hN s
  refine ⟨?_, ?_⟩
  · have hfl : (e : ℤ) ≤ ⌊s * N_tot⌋ := by
      dsimp [e, hermiteElemIdx]; have := Int.floor_nonneg.2 (mul_nonneg hs.1 hNpos.le)
      have := Nat.min_le_left ⌊s * N_tot⌋.toNat (N_tot - 1); omega
    have h2 : (e : ℝ) ≤ s * N_tot := by exact_mod_cast (Int.cast_le.2 hfl).trans (Int.floor_le _)
    have h3 := mul_le_mul_of_nonneg_right h2 hΔ.le
    rwa [mul_assoc, mul_one_div_cancel hNpos.ne', mul_one] at h3
  · rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · simp only [hermiteElemIdx_one hN le_rfl, Fin.val_succ]
      rw [show ((N_tot - 1 + 1 : ℕ) : ℝ) = N_tot from mod_cast Nat.sub_add_cancel hN,
        mul_one_div_cancel hNpos.ne']
    · have hlt' : (⌊s * N_tot⌋ + 1 : ℤ) ≤ (e.succ : ℤ) := by
        have := Int.floor_lt.2 (show s * N_tot < (N_tot : ℤ) by push_cast; nlinarith)
        have := Int.floor_nonneg.2 (mul_nonneg hs.1 hNpos.le)
        have : (e : ℕ) = min ⌊s * N_tot⌋.toNat (N_tot - 1) := rfl
        have : (e.succ : ℕ) = (e : ℕ) + 1 := Fin.val_succ e; omega
      have hcast : ((⌊s * N_tot⌋ + 1 : ℤ) : ℝ) ≤ ((e.succ : ℤ) : ℝ) := Int.cast_le.2 hlt'
      have h2 : s * N_tot ≤ ((e.succ : Fin (N_tot + 1)) : ℝ) := by
        push_cast at hcast; linarith [Int.lt_floor_add_one (s * N_tot)]
      have h3 := mul_le_mul_of_nonneg_right h2 hΔ.le
      rwa [mul_assoc, mul_one_div_cancel hNpos.ne', mul_one] at h3
private def hermiteGlobalVal {N_tot : ℕ} (hN : 1 ≤ N_tot) (V : Fin (N_tot + 1) → ℝ × ℝ) (s : ℝ) :=
  hermiteElemVal V (hermiteElemIdx hN s) s
private def hermiteGlobalDeriv {N_tot : ℕ} (hN : 1 ≤ N_tot) (V : Fin (N_tot + 1) → ℝ × ℝ) (s : ℝ) :=
  hermiteElemDeriv V (hermiteElemIdx hN s) s
private def hermiteGlobalCurv {N_tot : ℕ} (hN : 1 ≤ N_tot) (V : Fin (N_tot + 1) → ℝ × ℝ) (s : ℝ) :=
  hermiteElemCurv V (hermiteElemIdx hN s) s
private lemma hermiteGlobal_eq_on_elem {N_tot : ℕ} (hN : 1 ≤ N_tot)
    (V : Fin (N_tot + 1) → ℝ × ℝ) (e : Fin N_tot) {s : ℝ}
    (hs0 : (e : ℝ) * (1 / N_tot) ≤ s) (hs1 : s ≤ ((e.succ : Fin (N_tot + 1)) : ℝ) * (1 / N_tot)) :
    hermiteGlobalVal hN V s = hermiteElemVal V e s ∧
      hermiteGlobalDeriv hN V s = hermiteElemDeriv V e s := by
  rcases lt_or_eq_of_le hs1 with hlt | rfl
  · simp [hermiteGlobalVal, hermiteGlobalDeriv, hermiteElemIdx_eq_of_mem_Ico hN e hs0 hlt]
  · by_cases he1 : e.1 + 1 < N_tot
    · let e' : Fin N_tot := ⟨e.1 + 1, he1⟩
      have hNpos : (0 : ℝ) < N_tot := Nat.cast_pos.2 (Nat.succ_le_iff.1 hN)
      have hΔ : (0 : ℝ) < 1 / N_tot := one_div_pos.2 hNpos
      have hidx : hermiteElemIdx hN (((e.succ : Fin (N_tot + 1)) : ℝ) * (1 / N_tot)) = e' :=
        hermiteElemIdx_eq_of_mem_Ico hN e' le_rfl (by
          simp only [e', Fin.val_succ, Nat.cast_add, Nat.cast_one]; nlinarith)
      have hc : ((e' : ℝ) * (1 / N_tot)) = ((e.succ : Fin (N_tot + 1)) : ℝ) * (1 / N_tot) := by
        simp [e']
      obtain ⟨hlV, -, hlD, -⟩ := hermiteElem_endpoints hN V e'
      obtain ⟨-, hrV, -, hrD⟩ := hermiteElem_endpoints hN V e
      rw [hc] at hlV hlD
      exact ⟨by dsimp only [hermiteGlobalVal]; rw [hidx, hlV, hrV]; rfl,
        by dsimp only [hermiteGlobalDeriv]; rw [hidx, hlD, hrD]; rfl⟩
    · have hs_one : (((e.succ : Fin (N_tot + 1)) : ℝ) * (1 / N_tot)) = 1 := by
        have hNpos : (0 : ℝ) < N_tot := Nat.cast_pos.2 (Nat.succ_le_iff.1 hN)
        rw [show ((e.succ : Fin (N_tot + 1)) : ℕ) = N_tot by simp; omega,
          mul_one_div_cancel hNpos.ne']
      have hidx : hermiteElemIdx hN (((e.succ : Fin (N_tot + 1)) : ℝ) * (1 / N_tot)) = e := by
        rw [hs_one, hermiteElemIdx_one hN le_rfl]; ext; dsimp only; have he_lt := e.2; omega
      exact ⟨by dsimp only [hermiteGlobalVal]; rw [hidx],
        by dsimp only [hermiteGlobalDeriv]; rw [hidx]⟩
private lemma exists_hermiteInterp {N_tot : ℕ} (hN : 1 ≤ N_tot) (V : Fin (N_tot + 1) → ℝ × ℝ) :
    ∃ v : BarH2 1, (∀ s ∈ Icc (0 : ℝ) 1, invDefVal zero_lt_one v s = hermiteGlobalVal hN V s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, invDefStrain zero_lt_one v s = hermiteGlobalDeriv hN V s) ∧
      invDefCurv v =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] hermiteGlobalCurv hN V := by
  have hNpos : (0 : ℝ) < N_tot := Nat.cast_pos.2 (Nat.succ_le_iff.1 hN)
  have hΔ : (0 : ℝ) < 1 / N_tot := one_div_pos.2 hNpos
  have hcov : Icc (0 : ℝ) 1 ⊆ ⋃ e : Fin N_tot,
      Icc ((e : ℝ) * (1 / N_tot)) (((e.succ : Fin (N_tot + 1)) : ℝ) * (1 / N_tot)) :=
    fun s hs ↦ mem_iUnion.2 ⟨hermiteElemIdx hN s, hermiteElemIdx_bounds hN hs⟩
  have hu₀_contOn : ContinuousOn (hermiteGlobalVal hN V) (Icc 0 1) :=
    ((locallyFinite_of_finite _).continuousOn_iUnion (fun _ ↦ isClosed_Icc) fun e ↦
      ((continuous_iff_continuousAt.2 fun s ↦
        (hasDerivAt_hermiteElemVal V e s).continuousAt).continuousOn).congr fun s hs ↦
        (hermiteGlobal_eq_on_elem hN V e hs.1 hs.2).1).mono hcov
  have hu₁_contOn : ContinuousOn (hermiteGlobalDeriv hN V) (Icc 0 1) :=
    ((locallyFinite_of_finite _).continuousOn_iUnion (fun _ ↦ isClosed_Icc) fun e ↦
      ((continuous_iff_continuousAt.2 fun s ↦
        (hasDerivAt_hermiteElemDeriv hN V e s).continuousAt).continuousOn).congr fun s hs ↦
        (hermiteGlobal_eq_on_elem hN V e hs.1 hs.2).2).mono hcov
  have hu₂_lp : MemLp (hermiteGlobalCurv hN V) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    let C_e : Fin N_tot → ℝ := fun e ↦ (1 / (1 / (N_tot : ℝ)) ^ 2) *
      (|(V e.castSucc).1| * 6 + (1 / N_tot) * |(V e.castSucc).2| * 4 +
        |(V e.succ).1| * 6 + (1 / N_tot) * |(V e.succ).2| * 4)
    have hm_idx : Measurable (hermiteElemIdx hN) := (measurable_of_countable fun m : ℕ ↦
        (⟨min m (N_tot - 1), Nat.lt_of_le_of_lt (Nat.min_le_right _ _)
          (Nat.sub_lt (Nat.succ_le_iff.1 hN) Nat.one_pos)⟩ : Fin N_tot)).comp
        ((measurable_of_countable Int.toNat).comp
          (Int.measurable_floor.comp (measurable_id.mul_const (N_tot : ℝ))))
    have hm_u₂ : Measurable (hermiteGlobalCurv hN V) := by
      have heq : hermiteGlobalCurv hN V = fun s ↦ ∑ e : Fin N_tot,
          if hermiteElemIdx hN s = e then hermiteElemCurv V e s else 0 :=
        funext fun s ↦ by simp [hermiteGlobalCurv]
      rw [heq]
      refine Finset.measurable_sum Finset.univ fun e _ ↦ Measurable.ite
        (hm_idx (measurableSet_singleton e)) ?_ measurable_const
      have hc_curv : Continuous (hermiteElemCurv V e) := by
        unfold hermiteElemCurv hermiteDDH00 hermiteDDH10 hermiteDDH01 hermiteDDH11; fun_prop
      exact hc_curv.measurable
    refine MemLp.of_bound hm_u₂.aestronglyMeasurable (∑ e : Fin N_tot, |C_e e|) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    let e := hermiteElemIdx hN s
    obtain ⟨hb0, hb1⟩ := hermiteElemIdx_bounds hN (Ioo_subset_Icc_self hs)
    have ht0 : 0 ≤ (s - (e : ℝ) * (1 / N_tot)) / (1 / N_tot) := div_nonneg (by linarith) hΔ.le
    have ht1 : (s - (e : ℝ) * (1 / N_tot)) / (1 / N_tot) ≤ 1 := (div_le_one hΔ).2
      (by simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one] at hb1; linarith)
    set t := (s - (e : ℝ) * (1 / N_tot)) / (1 / N_tot)
    have hb00 : |12 * t - 6| ≤ 6 := abs_le.2 ⟨by linarith, by linarith⟩
    have hb10 : |6 * t - 4| ≤ 4 := abs_le.2 ⟨by linarith, by linarith⟩
    have hb01 : |-12 * t + 6| ≤ 6 := abs_le.2 ⟨by linarith, by linarith⟩
    have hb11 : |6 * t - 2| ≤ 4 := abs_le.2 ⟨by linarith, by linarith⟩
    have hpos_pre : 0 ≤ 1 / (1 / (N_tot : ℝ)) ^ 2 := by positivity
    have hsub : |hermiteGlobalCurv hN V s| ≤ |C_e e| := by
      dsimp [hermiteGlobalCurv, hermiteElemCurv, hermiteDDH00, hermiteDDH10,
        hermiteDDH01, hermiteDDH11, C_e]
      rw [abs_mul, abs_of_nonneg hpos_pre]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hpos_pre) (le_abs_self _)
      refine ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hΔ.le]
      dsimp [e, t] at hb00 hb10 hb01 hb11 ⊢
      exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hb00 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hb10 (mul_nonneg hΔ.le (abs_nonneg _))))
        (mul_le_mul_of_nonneg_left hb01 (abs_nonneg _)))
        (mul_le_mul_of_nonneg_left hb11 (mul_nonneg hΔ.le (abs_nonneg _)))
    exact (Real.norm_eq_abs _ ▸ hsub).trans
      (Finset.single_le_sum (f := fun i : Fin N_tot ↦ |C_e i|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ e))
  refine exists_barH2_of_weakDerivs_Ioo zero_lt_one hu₀_contOn hu₁_contOn hu₂_lp
    (fun s hs ↦ ?_) (fun θ ↦ ?_)
  · by_cases hnode : ∃ k : Fin (N_tot + 1), s = (k : ℝ) * (1 / N_tot)
    · obtain ⟨k, rfl⟩ := hnode
      have hk0 : 0 < k.1 := by by_contra h0; simp [Nat.eq_zero_of_le_zero (not_lt.1 h0)] at hs
      have hkN : k.1 < N_tot := by
        by_contra hge
        have : ((k : ℝ) * (1 / N_tot)) = 1 := by
          rw [show (k : ℕ) = N_tot by omega, mul_one_div_cancel hNpos.ne']
        linarith [hs.2]
      let eL : Fin N_tot := ⟨k.1 - 1, by omega⟩; let eR : Fin N_tot := ⟨k.1, hkN⟩
      have heL_succ : eL.succ = k := by ext; simp [eL]; omega
      have heL_lt : (eL : ℝ) * (1 / N_tot) < (k : ℝ) * (1 / N_tot) :=
        mul_lt_mul_of_pos_right (by exact_mod_cast (show eL.1 < k.1 by dsimp [eL]; omega)) hΔ
      have heR_lt : (k : ℝ) * (1 / N_tot) < ((eR.succ : Fin (N_tot + 1)) : ℝ) * (1 / N_tot) := by
        simp only [eR, Fin.val_succ, Nat.cast_add, Nat.cast_one]; nlinarith
      obtain ⟨h_at_L, hu1_L⟩ := hermiteGlobal_eq_on_elem hN V eL heL_lt.le (by rw [heL_succ])
      obtain ⟨h_at_R, hu1_R⟩ := hermiteGlobal_eq_on_elem hN V eR le_rfl heR_lt.le
      rw [hasDerivAt_iff_tendsto_slope_left_right]
      refine ⟨?_, ?_⟩
      · rw [hu1_L]
        refine ((hasDerivAt_hermiteElemVal V eL _).tendsto_slope.mono_left
          (nhdsWithin_mono _ (s := Iio _) fun _ ht ↦ ne_of_lt ht)).congr' ?_
        filter_upwards [Ioo_mem_nhdsLT heL_lt] with t ht
        rw [slope_def_field, slope_def_field,
          (hermiteGlobal_eq_on_elem hN V eL ht.1.le (heL_succ ▸ ht.2.le)).1, h_at_L]
      · rw [hu1_R]
        refine ((hasDerivAt_hermiteElemVal V eR _).tendsto_slope.mono_left
          (nhdsWithin_mono _ (s := Ioi _) fun _ ht ↦ ne_of_gt ht)).congr' ?_
        filter_upwards [Ioo_mem_nhdsGT heR_lt] with t ht
        rw [slope_def_field, slope_def_field,
          (hermiteGlobal_eq_on_elem hN V eR ht.1.le ht.2.le).1, h_at_R]
    · let e := hermiteElemIdx hN s
      obtain ⟨hb0, hb1⟩ := hermiteElemIdx_bounds hN (Ioo_subset_Icc_self hs)
      have hs_gt := lt_of_le_of_ne hb0 fun heq ↦ hnode ⟨e.castSucc, heq.symm⟩
      have hs_lt := lt_of_le_of_ne hb1 fun heq ↦ hnode ⟨e.succ, heq⟩
      rw [(hermiteGlobal_eq_on_elem hN V e hb0 hb1).2]
      exact (hasDerivAt_hermiteElemVal V e s).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs_gt hs_lt) fun t ht ↦
          (hermiteGlobal_eq_on_elem hN V e ht.1.le ht.2.le).1)
  · have hθ_cd : ContDiff ℝ ∞ (θ : ℝ → ℝ) := θ.contDiff
    have hθ0 : (θ : ℝ → ℝ) 0 = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl 0 (θ.tsupport_subset hm).1
    have hθ1 : (θ : ℝ → ℝ) 1 = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl 1 (θ.tsupport_subset hm).2
    have hdθ_cont : Continuous (deriv (θ : ℝ → ℝ)) :=
      (hθ_cd.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).continuous_deriv le_rfl
    have hint1 : IntervalIntegrable
        (fun s ↦ lineDeriv ℝ (θ : ℝ → ℝ) s 1 • hermiteGlobalDeriv hN V s) volume 0 1 :=
      ((hdθ_cont.continuousOn.mul hu₁_contOn).intervalIntegrable_of_Icc zero_le_one).congr
        fun s _ ↦ by simp [smul_eq_mul]
    have hint2 : IntervalIntegrable
        (fun s ↦ (θ : ℝ → ℝ) s • hermiteGlobalCurv hN V s) volume 0 1 := by
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
        hθ_cd.continuous.continuousOn
      refine (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
        (((hu₂_lp.integrable one_le_two).norm.const_mul |M|).mono'
          (hθ_cd.continuous.aestronglyMeasurable.smul hu₂_lp.aestronglyMeasurable) ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [norm_smul, Real.norm_eq_abs ((θ : ℝ → ℝ) s)]; exact mul_le_mul_of_nonneg_right
        ((hM s (Ioo_subset_Icc_self hs)).trans (le_abs_self M)) (norm_nonneg _)
    let pts : ℕ → ℝ := fun m ↦ (m : ℝ) * (1 / N_tot)
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := pts) (n := N_tot)
      (f := fun s ↦ lineDeriv ℝ (θ : ℝ → ℝ) s 1 • hermiteGlobalDeriv hN V s +
        (θ : ℝ → ℝ) s • hermiteGlobalCurv hN V s) fun m hm ↦ by
        refine (hint1.add hint2).mono_set (uIcc_subset_uIcc ?_ ?_)
        · rw [uIcc_of_le zero_le_one]; exact ⟨mul_nonneg (Nat.cast_nonneg m) hΔ.le,
            (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt hm) hΔ.le).trans_eq
              (mul_one_div_cancel hNpos.ne')⟩
        · rw [uIcc_of_le zero_le_one]; exact ⟨mul_nonneg (Nat.cast_nonneg (m + 1)) hΔ.le,
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hΔ.le).trans_eq
              (mul_one_div_cancel hNpos.ne')⟩
    have hpts0 : pts 0 = 0 := by simp [pts]
    have hptsN : pts N_tot = 1 := by dsimp [pts]; exact mul_one_div_cancel hNpos.ne'
    rw [hpts0, hptsN, intervalIntegral.integral_add hint1 hint2] at hsum
    have hterm : ∀ m ∈ Finset.range N_tot, (∫ s in pts m..pts (m + 1),
          (lineDeriv ℝ (θ : ℝ → ℝ) s 1 • hermiteGlobalDeriv hN V s +
            (θ : ℝ → ℝ) s • hermiteGlobalCurv hN V s)) =
        hermiteGlobalDeriv hN V (pts (m + 1)) * (θ : ℝ → ℝ) (pts (m + 1)) -
          hermiteGlobalDeriv hN V (pts m) * (θ : ℝ → ℝ) (pts m) := fun m hm ↦ by
      let e : Fin N_tot := ⟨m, Finset.mem_range.1 hm⟩
      have hae_le : pts m ≤ pts (m + 1) := by dsimp [pts]; push_cast; nlinarith
      have hc_deriv : Continuous (hermiteElemDeriv V e) :=
        continuous_iff_continuousAt.2 fun s ↦ (hasDerivAt_hermiteElemDeriv hN V e s).continuousAt
      have hc_curv : Continuous (hermiteElemCurv V e) := by
        unfold hermiteElemCurv hermiteDDH00 hermiteDDH10 hermiteDDH01 hermiteDDH11; fun_prop
      have hftc_e := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := pts m) (b := pts (m + 1))
        (fun s _ ↦ (hasDerivAt_hermiteElemDeriv hN V e s).mul
          (((hθ_cd.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).differentiable
            one_ne_zero s).hasDerivAt))
        (((hc_curv.mul hθ_cd.continuous).add (hc_deriv.mul hdθ_cont)).intervalIntegrable
          (μ := volume) (pts m) (pts (m + 1)))
      have hcongr_e : ∫ s in pts m..pts (m + 1),
          (lineDeriv ℝ (θ : ℝ → ℝ) s 1 • hermiteGlobalDeriv hN V s +
            (θ : ℝ → ℝ) s • hermiteGlobalCurv hN V s) =
          ∫ s in pts m..pts (m + 1), (hermiteElemCurv V e s * (θ : ℝ → ℝ) s +
            hermiteElemDeriv V e s * deriv (θ : ℝ → ℝ) s) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [Measure.ae_ne volume (pts (m + 1))] with s hne hsIoc
        rw [uIoc_of_le hae_le] at hsIoc
        have hidx : hermiteElemIdx hN s = e := hermiteElemIdx_eq_of_mem_Ico hN e hsIoc.1.le
          (by simpa [e, pts] using lt_of_le_of_ne hsIoc.2 hne)
        have hld : lineDeriv ℝ (θ : ℝ → ℝ) s 1 = deriv (θ : ℝ → ℝ) s := by simp
        simp only [hermiteGlobalDeriv, hermiteGlobalCurv, hidx, smul_eq_mul, hld]; ring
      have hsucc_eq : pts (m + 1) = ((e.succ : Fin (N_tot + 1)) : ℝ) * (1 / N_tot) := by
        simp [e, pts]
      rw [hcongr_e, hftc_e, hsucc_eq,
        (hermiteGlobal_eq_on_elem hN V e (by simpa [e, pts] using hae_le) le_rfl).2,
        (hermiteGlobal_eq_on_elem hN V e le_rfl (by simpa [e, pts] using hae_le)).2]; rfl
    rw [Finset.sum_congr rfl hterm,
      Finset.sum_range_sub (fun m ↦ hermiteGlobalDeriv hN V (pts m) * (θ : ℝ → ℝ) (pts m)),
      hptsN, hpts0, hθ1, hθ0, mul_zero, mul_zero, sub_self] at hsum
    linarith

/-- Piecewise cubic Hermite finite-element interpolant `v ∈ BarH2 1` on the uniform mesh of
`N_tot ≥ 1` elements on `[0, 1]` from nodal `(value, slope)` degrees of freedom
`V : Fin (N_tot + 1) → ℝ × ℝ`. -/
def hermiteInterp {N_tot : ℕ} (hN : 1 ≤ N_tot) : (Fin (N_tot + 1) → ℝ × ℝ) →ₗ[ℝ] BarH2 1 where
  toFun V := (exists_hermiteInterp hN V).choose
  map_add' V₁ V₂ := invDefVal_injective zero_lt_one fun s hs ↦ by
    rw [invDefVal_add, (exists_hermiteInterp hN (V₁ + V₂)).choose_spec.1 s hs,
      (exists_hermiteInterp hN V₁).choose_spec.1 s hs,
      (exists_hermiteInterp hN V₂).choose_spec.1 s hs]
    dsimp [hermiteGlobalVal, hermiteElemVal]; ring
  map_smul' c V := invDefVal_injective zero_lt_one fun s hs ↦ by
    rw [RingHom.id_apply, invDefVal_smul, (exists_hermiteInterp hN (c • V)).choose_spec.1 s hs,
      (exists_hermiteInterp hN V).choose_spec.1 s hs]
    dsimp [hermiteGlobalVal, hermiteElemVal]; ring
private lemma hermiteGlobal_at_node {N_tot : ℕ} (hN : 1 ≤ N_tot)
    (V : Fin (N_tot + 1) → ℝ × ℝ) (k : Fin (N_tot + 1)) :
    hermiteGlobalVal hN V ((k : ℝ) * (1 / N_tot)) = (V k).1 ∧
    hermiteGlobalDeriv hN V ((k : ℝ) * (1 / N_tot)) = (V k).2 := by
  have hNpos : (0 : ℝ) < N_tot := Nat.cast_pos.2 (Nat.succ_le_iff.1 hN)
  have hΔ : (0 : ℝ) < 1 / N_tot := one_div_pos.2 hNpos
  by_cases hlt : k.1 < N_tot
  · let e : Fin N_tot := ⟨k.1, hlt⟩
    have hae : (e : ℝ) * (1 / N_tot) ≤ ((e.succ : Fin (N_tot + 1)) : ℝ) * (1 / N_tot) := by
      simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]; nlinarith
    obtain ⟨hv, hd⟩ := hermiteGlobal_eq_on_elem hN V e le_rfl hae
    obtain ⟨hv0, -, hd0, -⟩ := hermiteElem_endpoints hN V e
    exact ⟨hv.trans hv0, hd.trans hd0⟩
  · let e : Fin N_tot := ⟨N_tot - 1, Nat.sub_lt (Nat.succ_le_iff.1 hN) Nat.one_pos⟩
    have hae : (e : ℝ) * (1 / N_tot) ≤ ((e.succ : Fin (N_tot + 1)) : ℝ) * (1 / N_tot) := by
      simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]; nlinarith
    have hsucc : e.succ = k := by ext; simp [e]; omega
    obtain ⟨hv, hd⟩ := hermiteGlobal_eq_on_elem hN V e hae le_rfl
    obtain ⟨-, hv1, -, hd1⟩ := hermiteElem_endpoints hN V e
    rw [hsucc] at hv hd hv1 hd1; exact ⟨hv.trans hv1, hd.trans hd1⟩
private lemma hermiteNode_mem_Icc {N_tot : ℕ} (hN : 1 ≤ N_tot) (k : Fin (N_tot + 1)) :
    (k : ℝ) * (1 / N_tot) ∈ Icc (0 : ℝ) 1 := by
  have hNpos : (0 : ℝ) < N_tot := Nat.cast_pos.2 (Nat.succ_le_iff.1 hN)
  have hΔ : (0 : ℝ) < 1 / N_tot := one_div_pos.2 hNpos
  exact ⟨mul_nonneg (Nat.cast_nonneg k.1) hΔ.le,
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ k.2) hΔ.le).trans_eq
      (mul_one_div_cancel hNpos.ne')⟩
@[grind =]
theorem invDefVal_hermiteInterp_node {N_tot : ℕ} (hN : 1 ≤ N_tot)
    (V : Fin (N_tot + 1) → ℝ × ℝ) (k : Fin (N_tot + 1)) :
    invDefVal zero_lt_one (hermiteInterp hN V) ((k : ℝ) * (1 / N_tot)) = (V k).1 :=
  ((exists_hermiteInterp hN V).choose_spec.1 _ (hermiteNode_mem_Icc hN k)).trans
    (hermiteGlobal_at_node hN V k).1
@[grind =]
theorem invDefStrain_hermiteInterp_node {N_tot : ℕ} (hN : 1 ≤ N_tot)
    (V : Fin (N_tot + 1) → ℝ × ℝ) (k : Fin (N_tot + 1)) :
    invDefStrain zero_lt_one (hermiteInterp hN V) ((k : ℝ) * (1 / N_tot)) = (V k).2 :=
  ((exists_hermiteInterp hN V).choose_spec.2.1 _ (hermiteNode_mem_Icc hN k)).trans
    (hermiteGlobal_at_node hN V k).2

private lemma sub_div_one_div_eq (a b : ℝ) : a / (1 / b) = a * b := by
  rw [div_eq_mul_inv, one_div, inv_inv]

private lemma hermiteElem_Icc_subset_Icc {N_tot : ℕ} (hN : 1 ≤ N_tot) (e : Fin N_tot) :
    Icc ((e : ℝ) * (1 / N_tot)) (((e.succ : Fin (N_tot + 1)) : ℝ) * (1 / N_tot)) ⊆
      Icc (0 : ℝ) 1 := by
  have hNpos : (0 : ℝ) < N_tot := Nat.cast_pos.2 (Nat.succ_le_iff.1 hN)
  have hΔ : (0 : ℝ) < 1 / N_tot := one_div_pos.2 hNpos
  intro s hs
  refine ⟨le_trans (mul_nonneg (Nat.cast_nonneg e.1) hΔ.le) hs.1, hs.2.trans ?_⟩
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ e.succ.2) hΔ.le).trans_eq
    (mul_one_div_cancel hNpos.ne')

/-- On each mesh element `[e / N_tot, (e + 1) / N_tot]`, the value of `hermiteInterp hN V`
equals the cubic Hermite combination of the endpoint nodal values and slopes. -/
theorem invDefVal_hermiteInterp_eq_on_elem {N_tot : ℕ} (hN : 1 ≤ N_tot)
    (V : Fin (N_tot + 1) → ℝ × ℝ) (e : Fin N_tot) {s : ℝ}
    (hs : s ∈ Icc ((e : ℝ) * (1 / N_tot)) (((e.succ : Fin (N_tot + 1)) : ℝ) * (1 / N_tot))) :
    invDefVal zero_lt_one (hermiteInterp hN V) s =
      let t := (s - (e : ℝ) * (1 / N_tot)) * N_tot
      (V e.castSucc).1 * hermiteH00 t + (1 / N_tot) * (V e.castSucc).2 * hermiteH10 t +
        (V e.succ).1 * hermiteH01 t + (1 / N_tot) * (V e.succ).2 * hermiteH11 t := by
  rw [show hermiteInterp hN V = (exists_hermiteInterp hN V).choose from rfl,
    (exists_hermiteInterp hN V).choose_spec.1 s (hermiteElem_Icc_subset_Icc hN e hs),
    (hermiteGlobal_eq_on_elem hN V e hs.1 hs.2).1]
  dsimp only [hermiteElemVal]
  rw [sub_div_one_div_eq]

/-- On each mesh element `[e / N_tot, (e + 1) / N_tot]`, the derivative `invDefStrain` of
`hermiteInterp hN V` equals the quadratic Hermite derivative formula in the endpoint DOFs. -/
theorem invDefStrain_hermiteInterp_eq_on_elem {N_tot : ℕ} (hN : 1 ≤ N_tot)
    (V : Fin (N_tot + 1) → ℝ × ℝ) (e : Fin N_tot) {s : ℝ}
    (hs : s ∈ Icc ((e : ℝ) * (1 / N_tot)) (((e.succ : Fin (N_tot + 1)) : ℝ) * (1 / N_tot))) :
    invDefStrain zero_lt_one (hermiteInterp hN V) s =
      let t := (s - (e : ℝ) * (1 / N_tot)) * N_tot
      (N_tot : ℝ) * ((V e.castSucc).1 * (6 * t ^ 2 - 6 * t) +
        (1 / N_tot) * (V e.castSucc).2 * (3 * t ^ 2 - 4 * t + 1) +
        (V e.succ).1 * (-6 * t ^ 2 + 6 * t) +
        (1 / N_tot) * (V e.succ).2 * (3 * t ^ 2 - 2 * t)) := by
  rw [show hermiteInterp hN V = (exists_hermiteInterp hN V).choose from rfl,
    (exists_hermiteInterp hN V).choose_spec.2.1 s (hermiteElem_Icc_subset_Icc hN e hs),
    (hermiteGlobal_eq_on_elem hN V e hs.1 hs.2).2]
  dsimp only [hermiteElemDeriv, hermiteDH00, hermiteDH10, hermiteDH01, hermiteDH11]
  rw [one_div_one_div, sub_div_one_div_eq]

/-- On each open mesh element `(e / N_tot, (e + 1) / N_tot)`, the second weak derivative
`invDefCurv (hermiteInterp hN V)` agrees `volume.restrict`-a.e. with the affine Hermite curvature
formula in the endpoint DOFs. -/
theorem invDefCurv_hermiteInterp_eq_on_elem_ae {N_tot : ℕ} (hN : 1 ≤ N_tot)
    (V : Fin (N_tot + 1) → ℝ × ℝ) (e : Fin N_tot) :
    invDefCurv (hermiteInterp hN V) =ᵐ[volume.restrict
        (Ioo ((e : ℝ) * (1 / N_tot)) (((e.succ : Fin (N_tot + 1)) : ℝ) * (1 / N_tot)))]
      fun s ↦
        let t := (s - (e : ℝ) * (1 / N_tot)) * N_tot
        (N_tot : ℝ) ^ 2 * ((V e.castSucc).1 * (12 * t - 6) +
          (1 / N_tot) * (V e.castSucc).2 * (6 * t - 4) +
          (V e.succ).1 * (-12 * t + 6) +
          (1 / N_tot) * (V e.succ).2 * (6 * t - 2)) := by
  have hsub : Ioo ((e : ℝ) * (1 / N_tot)) (((e.succ : Fin (N_tot + 1)) : ℝ) * (1 / N_tot)) ⊆
      Ioo (0 : ℝ) 1 := by
    have hNpos : (0 : ℝ) < N_tot := Nat.cast_pos.2 (Nat.succ_le_iff.1 hN)
    have hΔ : (0 : ℝ) < 1 / N_tot := one_div_pos.2 hNpos
    intro s hs
    refine ⟨lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg e.1) hΔ.le) hs.1, lt_of_lt_of_le hs.2 ?_⟩
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ e.succ.2)
      hΔ.le).trans_eq (mul_one_div_cancel hNpos.ne')
  have hae := ae_restrict_of_ae_restrict_of_subset hsub (exists_hermiteInterp hN V).choose_spec.2.2
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with s hs_eq hsIoo
  rw [show hermiteInterp hN V = (exists_hermiteInterp hN V).choose from rfl, hs_eq]
  dsimp only [hermiteGlobalCurv]
  rw [hermiteElemIdx_eq_of_mem_Ico hN e hsIoo.1.le hsIoo.2]
  dsimp only [hermiteElemCurv, hermiteDDH00, hermiteDDH10, hermiteDDH01, hermiteDDH11]
  rw [one_div_pow, one_div_one_div, sub_div_one_div_eq]

/-- If the nodal degrees of freedom of `V` vanish at both endpoints of element `e`, then
`invDefVal` and `invDefStrain` of `hermiteInterp hN V` vanish on
`[e / N_tot, (e + 1) / N_tot]`. -/
theorem hermiteInterp_eq_zero_on_elem {N_tot : ℕ} (hN : 1 ≤ N_tot)
    (V : Fin (N_tot + 1) → ℝ × ℝ) (e : Fin N_tot)
    (h0 : V e.castSucc = 0) (h1 : V e.succ = 0) {s : ℝ}
    (hs : s ∈ Icc ((e : ℝ) * (1 / N_tot)) (((e.succ : Fin (N_tot + 1)) : ℝ) * (1 / N_tot))) :
    invDefVal zero_lt_one (hermiteInterp hN V) s = 0 ∧
      invDefStrain zero_lt_one (hermiteInterp hN V) s = 0 := by
  refine ⟨?_, ?_⟩
  · rw [invDefVal_hermiteInterp_eq_on_elem hN V e hs, h0, h1]
    simp
  · rw [invDefStrain_hermiteInterp_eq_on_elem hN V e hs, h0, h1]
    simp

/-- If the nodal degrees of freedom of `V` vanish at both endpoints of element `e`, then
`invDefCurv (hermiteInterp hN V)` vanishes `volume.restrict`-a.e. on
`(e / N_tot, (e + 1) / N_tot)`. -/
theorem invDefCurv_hermiteInterp_eq_zero_on_elem_ae {N_tot : ℕ} (hN : 1 ≤ N_tot)
    (V : Fin (N_tot + 1) → ℝ × ℝ) (e : Fin N_tot)
    (h0 : V e.castSucc = 0) (h1 : V e.succ = 0) :
    invDefCurv (hermiteInterp hN V) =ᵐ[volume.restrict
        (Ioo ((e : ℝ) * (1 / N_tot)) (((e.succ : Fin (N_tot + 1)) : ℝ) * (1 / N_tot)))]
      0 := by
  filter_upwards [invDefCurv_hermiteInterp_eq_on_elem_ae hN V e] with s hs
  rw [hs, h0, h1]
  simp

/-- Discrete broken node set `B_u^d = {k : Fin (N_tot + 1) | s_k ∈ B_u}` on the uniform mesh
`s_k = k / N_tot`. -/
def discreteBrokenNodes {N_tot : ℕ} (u : BarH2 1) : Set (Fin (N_tot + 1)) :=
  {k : Fin (N_tot + 1) | ((k : ℝ) * (1 / N_tot)) ∈ rescaledBrokenSet u}
theorem discreteBrokenNodes_def {N_tot : ℕ} (u : BarH2 1) :
    discreteBrokenNodes (N_tot := N_tot) u =
      {k : Fin (N_tot + 1) | ((k : ℝ) * (1 / N_tot)) ∈ rescaledBrokenSet u} := by rfl
@[simp, grind =]
theorem mem_discreteBrokenNodes_iff {N_tot : ℕ} (u : BarH2 1) (k : Fin (N_tot + 1)) :
    k ∈ discreteBrokenNodes u ↔ ((k : ℝ) * (1 / N_tot)) ∈ rescaledBrokenSet u := by rfl

/-- Reduced Hermite DOF subspace `Ṽ` obtained by enforcing boundary Dirichlet conditions
`v_0 = v_{N_tot} = 0` and active-set broken-node conditions `v_k = v'_k = 0` for all
`k ∈ discreteBrokenNodes u`. -/
def HermiteReducedDof {N_tot : ℕ} (u : BarH2 1) :
    Submodule ℝ (Fin (N_tot + 1) → ℝ × ℝ) where
  carrier := {V | (V 0).1 = 0 ∧ (V (Fin.last N_tot)).1 = 0 ∧ ∀ k ∈ discreteBrokenNodes u, V k = 0}
  add_mem' {V₁ V₂} h₁ h₂ := ⟨by simp [h₁.1, h₂.1], by simp [h₁.2.1, h₂.2.1],
    fun k hk ↦ by simp [h₁.2.2 k hk, h₂.2.2 k hk]⟩
  zero_mem' := ⟨rfl, rfl, fun _ _ ↦ rfl⟩
  smul_mem' c {V} h := ⟨by simp [h.1], by simp [h.2.1], fun k hk ↦ by simp [h.2.2 k hk]⟩
@[grind =]
theorem mem_hermiteReducedDof_iff {N_tot : ℕ} (u : BarH2 1) (V : Fin (N_tot + 1) → ℝ × ℝ) :
    V ∈ HermiteReducedDof u ↔
      (V 0).1 = 0 ∧ (V (Fin.last N_tot)).1 = 0 ∧ ∀ k ∈ discreteBrokenNodes u, V k = 0 := by rfl

/-- Linear map sending reduced coordinate vectors `c : ChooseBasisIndex ℝ (HermiteReducedDof u) → ℝ`
to their cubic Hermite variation `v ∈ BarH2 1`. -/
def hermiteReducedVariation {N_tot : ℕ} (hN : 1 ≤ N_tot) (u : BarH2 1) :
    (Module.Free.ChooseBasisIndex ℝ (HermiteReducedDof (N_tot := N_tot) u) → ℝ) →ₗ[ℝ] BarH2 1 :=
  (hermiteInterp hN).comp ((HermiteReducedDof u).subtype.comp
      (Module.Free.chooseBasis ℝ (HermiteReducedDof (N_tot := N_tot) u)).equivFun.symm.toLinearMap)

/-- Symmetric reduced Gram matrix `G(U)` of the rescaled second variation in the cubic Hermite
finite-element basis of `HermiteReducedDof u`. -/
def hermiteGramMatrix (ε : ℝ) (W_star : ℝ → ℝ) (lam : ℝ) {N_tot : ℕ} (hN : 1 ≤ N_tot)
    (u : BarH2 1) :
    Matrix (Module.Free.ChooseBasisIndex ℝ (HermiteReducedDof (N_tot := N_tot) u))
      (Module.Free.ChooseBasisIndex ℝ (HermiteReducedDof (N_tot := N_tot) u)) ℝ :=
  fun i j ↦ rescaledSecondVariationBilin ε W_star lam u
    (hermiteReducedVariation hN u (Pi.single i 1))
    (hermiteReducedVariation hN u (Pi.single j 1))
theorem hermiteGramMatrix_def (ε : ℝ) (W_star : ℝ → ℝ) (lam : ℝ) {N_tot : ℕ} (hN : 1 ≤ N_tot)
    (u : BarH2 1) :
    hermiteGramMatrix ε W_star lam hN u = fun i j ↦ rescaledSecondVariationBilin ε W_star lam u
        (hermiteReducedVariation hN u (Pi.single i 1))
        (hermiteReducedVariation hN u (Pi.single j 1)) := by rfl
@[grind =]
theorem hermiteGramMatrix_apply (ε : ℝ) (W_star : ℝ → ℝ) (lam : ℝ) {N_tot : ℕ} (hN : 1 ≤ N_tot)
    (u : BarH2 1)
    (i j : Module.Free.ChooseBasisIndex ℝ (HermiteReducedDof (N_tot := N_tot) u)) :
    hermiteGramMatrix ε W_star lam hN u i j = rescaledSecondVariationBilin ε W_star lam u
        (hermiteReducedVariation hN u (Pi.single i 1))
        (hermiteReducedVariation hN u (Pi.single j 1)) := by rfl
theorem hermiteGramMatrix_isSymm (ε : ℝ) (W_star : ℝ → ℝ) (lam : ℝ) {N_tot : ℕ} (hN : 1 ≤ N_tot)
    (u : BarH2 1) : (hermiteGramMatrix ε W_star lam hN u).IsSymm := by
  ext i j; exact rescaledSecondVariationBilin_symm ε W_star lam u _ _

/-- Quadratic-form expansion of `rescaledSecondVariation` on reduced Hermite variations
`hermiteReducedVariation hN u c` in terms of `hermiteGramMatrix ε W_star lam hN u`. -/
theorem rescaledSecondVariation_hermiteReducedVariation_eq_quadForm
    (ε : ℝ) {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star) (lam : ℝ)
    {N_tot : ℕ} (hN : 1 ≤ N_tot) (u : BarH2 1)
    (c : Module.Free.ChooseBasisIndex ℝ (HermiteReducedDof (N_tot := N_tot) u) → ℝ) :
    rescaledSecondVariation ε W_star lam u (hermiteReducedVariation hN u c) =
      ∑ i, ∑ j, c i * hermiteGramMatrix ε W_star lam hN u i j * c j := by
  have hc : c = ∑ i, c i • Pi.single i (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hv : hermiteReducedVariation hN u c =
      ∑ i, c i • hermiteReducedVariation hN u (Pi.single i 1) := by
    conv_lhs => rw [hc]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
  have hzero_l : ∀ w, rescaledSecondVariationBilin ε W_star lam u 0 w = 0 := fun w ↦ by
    simpa using rescaledSecondVariationBilin_smul_left ε W_star lam 0 u 0 w
  have hzero_r : ∀ v, rescaledSecondVariationBilin ε W_star lam u v 0 = 0 := fun v ↦ by
    simpa using rescaledSecondVariationBilin_smul_right ε W_star lam 0 u v 0
  have hsum_l : ∀ (s : Finset (Module.Free.ChooseBasisIndex ℝ (HermiteReducedDof (N_tot :=
    N_tot) u)))
      (f : Module.Free.ChooseBasisIndex ℝ (HermiteReducedDof (N_tot := N_tot) u) → BarH2 1)
      (w : BarH2 1),
      rescaledSecondVariationBilin ε W_star lam u (∑ i ∈ s, f i) w =
        ∑ i ∈ s, rescaledSecondVariationBilin ε W_star lam u (f i) w := by
    intro s f w
    induction s using Finset.induction_on with
    | empty => simp [hzero_l]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, rescaledSecondVariationBilin_add_left ε hWs, ih,
        Finset.sum_insert ha]
  have hsum_r : ∀ (s : Finset (Module.Free.ChooseBasisIndex ℝ (HermiteReducedDof (N_tot :=
    N_tot) u)))
      (v : BarH2 1)
      (g : Module.Free.ChooseBasisIndex ℝ (HermiteReducedDof (N_tot := N_tot) u) → BarH2 1),
      rescaledSecondVariationBilin ε W_star lam u v (∑ j ∈ s, g j) =
        ∑ j ∈ s, rescaledSecondVariationBilin ε W_star lam u v (g j) := by
    intro s v g
    induction s using Finset.induction_on with
    | empty => simp [hzero_r]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, rescaledSecondVariationBilin_add_right ε hWs, ih,
        Finset.sum_insert ha]
  rw [rescaledSecondVariation, hv, hsum_l]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rescaledSecondVariationBilin_smul_left, hsum_r, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [rescaledSecondVariationBilin_smul_right, hermiteGramMatrix_apply]
  ring

end SecondVariationAndHermiteFE

end Papers.arxiv_2512_04479
end
