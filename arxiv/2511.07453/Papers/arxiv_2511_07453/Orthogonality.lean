module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Federico Umbricht, Diana Rubio,
   Domingo Alberto Tarzia, "Theoretical analysis of a two-dimensional bilayer
   convection-diffusion-reaction-source problem", arXiv:2511.07453 (v1),
   https://arxiv.org/abs/2511.07453, DOI: https://doi.org/10.1016/j.ijthermalsci.2025.110381.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.Wronskian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2511_07453.LongitudinalSpectrum

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix A Orthogonality and Interface Determinant Positivity

Formalizes the interface transmission determinant identity and positivity condition, the weighted
bilayer `L²` inner product (`\eqref{CI}`, `\eqref{CondOrtogonalidad}`), the Wronskian divergence
identities and Sturm–Liouville orthogonality relation of Appendix A (`\eqref{f1nj}`–
`\eqref{CondOrtogonalidad}`), and strict positivity of eigenmode squared norms in
Umbricht, Rubio, and Tarzia (`arXiv:2511.07453v1`).

## Main declarations

* `Papers.arxiv_2511_07453.shifted_det_eq`, `Papers.arxiv_2511_07453.shifted_det_eq_dim`,
  `Papers.arxiv_2511_07453.shifted_det_pos`,
  `Papers.arxiv_2511_07453.scaledInterface_det_eq`: interface determinant identities and
  positivity criterion `1 + R̄ Pe₁^x / ᾱ > 0`.
* `Papers.arxiv_2511_07453.exists_infinite_pos_longitudinalEigenvalues_physical`: infinite
  positive longitudinal spectrum under the physical determinant condition.
* `Papers.arxiv_2511_07453.bilayerWeight`, `Papers.arxiv_2511_07453.bilayerInner`,
  `Papers.arxiv_2511_07453.bilayerInner_separable`: bilayer orthogonality weight and inner
  product (`\eqref{CI}`, `\eqref{CondOrtogonalidad}`).
* `Papers.arxiv_2511_07453.integral_scalarWronskian_deriv_eq_sub`,
  `Papers.arxiv_2511_07453.scalarWronskian_interface_matrix`: Appendix A Wronskian integration
  by parts and interface transformation identities.
* `Papers.arxiv_2511_07453.bilayer_sturmLiouville_orthogonality`,
  `Papers.arxiv_2511_07453.bilayer_sturmLiouville_inner_eq_zero`,
  `Papers.arxiv_2511_07453.bilayerInner_modes_eq_zero_of_ne`,
  `Papers.arxiv_2511_07453.bilayerInner_modes_normSq_pos`: general and explicit eigenmode
  orthogonality and norm-squared positivity.

## Source correspondence

- `Paper_GUDRDT_5NOV2025.tex`, Section 3 and
  Appendix A (`\label{Ortogonalidad}`, `\label{f1nj}`–`\label{CondOrtogonalidad}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_07453

open Filter MeasureTheory Set intervalIntegral

/-! ### 1. Interface Determinant Identity, Positivity, and Physical Spectrum -/

/-- Exact determinant identity for the shifted interface transmission matrix (`\eqref{Aux1}`):
`φ ϕ - η μ = ξ² κ̄ (1 + R̄ Pe₁^x / ᾱ)`. -/
theorem shifted_det_eq (d : DimlessCoefficients) :
    (mkShiftedCoefficients d).phi * (mkShiftedCoefficients d).varphi -
      (mkShiftedCoefficients d).eta * (mkShiftedCoefficients d).mu =
      (mkShiftedCoefficients d).xi ^ 2 * d.kappaBar *
        (1 + d.rBar * d.pe1 0 / d.alphaBar) := by
  simp only [mkShiftedCoefficients_phi, mkShiftedCoefficients_varphi, mkShiftedCoefficients_eta,
    mkShiftedCoefficients_mu, mkShiftedCoefficients_delta, mkShiftedCoefficients_chi1,
    mkShiftedCoefficients_chi2, DimlessCoefficients.gamma_eq, DimlessCoefficients.sigma_eq,
    PiLp.smul_apply, smul_eq_mul]
  field_simp [d.alphaBar_pos.ne']
  ring

/-- Dimensional form of the shifted interface determinant identity:
`φ ϕ - η μ = ξ² (κ₁ / κ₂) (1 + R β₁^x / α₁)`. -/
theorem shifted_det_eq_dim (g : BilayerGeometry) (L1 L2 : ThermalLayer)
    (bc : BilayerConvection) :
    let d := mkDimlessCoefficients g L1 L2 bc
    let sp := mkShiftedCoefficients d
    sp.phi * sp.varphi - sp.eta * sp.mu =
      sp.xi ^ 2 * (L1.kappa / L2.kappa) * (1 + bc.R * L1.beta 0 / L1.alpha) := by
  intro d sp
  rw [shifted_det_eq d]
  simp only [d, mkDimlessCoefficients_kappaBar, mkDimlessCoefficients_rBar,
    mkDimlessCoefficients_pe1, mkDimlessCoefficients_alphaBar, PiLp.smul_apply, smul_eq_mul]
  field_simp [g.x2_ne_zero, L1.alpha_ne_zero, L2.alpha_ne_zero]
  dsimp only [sp, d]; ring

/-- Positivity of the shifted interface determinant `φ ϕ - η μ > 0` whenever
`1 + R̄ Pe₁^x / ᾱ > 0`. -/
theorem shifted_det_pos (d : DimlessCoefficients)
    (h : 0 < 1 + d.rBar * d.pe1 0 / d.alphaBar) :
    0 < (mkShiftedCoefficients d).phi * (mkShiftedCoefficients d).varphi -
      (mkShiftedCoefficients d).eta * (mkShiftedCoefficients d).mu := by
  rw [shifted_det_eq d]
  have hxi := mkShiftedCoefficients_xi_pos d
  have hkap := d.kappaBar_pos
  positivity

/-- Dimensional positivity criterion for the shifted interface determinant:
`φ ϕ - η μ > 0` whenever `1 + R β₁^x / α₁ > 0`. -/
theorem shifted_det_pos_dim (g : BilayerGeometry) (L1 L2 : ThermalLayer)
    (bc : BilayerConvection) (h : 0 < 1 + bc.R * L1.beta 0 / L1.alpha) :
    let sp := mkShiftedCoefficients (mkDimlessCoefficients g L1 L2 bc)
    0 < sp.phi * sp.varphi - sp.eta * sp.mu := by
  intro sp
  rw [shifted_det_eq_dim g L1 L2 bc]
  have hxi := mkShiftedCoefficients_xi_pos (mkDimlessCoefficients g L1 L2 bc)
  have hk1 := L1.kappa_pos
  have hk2 := L2.kappa_pos
  positivity

/-- Determinant scaling identity for `mkScaledInterface sp q` (`\eqref{par}`) when `q ≠ 0`:
`φ̄ ϕ̄ - η̄ μ̄ = (φ ϕ - η μ) / q²`. -/
theorem scaledInterface_det_eq (sp : ShiftedCoefficients) {q : ℝ} (hq : q ≠ 0) :
    let si := mkScaledInterface sp q
    si.phiBar * si.varphiBar - si.etaBar * si.muBar =
      (sp.phi * sp.varphi - sp.eta * sp.mu) / q ^ 2 := by
  intro si
  simp only [si, mkScaledInterface_phiBar, mkScaledInterface_varphiBar, mkScaledInterface_etaBar,
    mkScaledInterface_muBar]
  field_simp [hq]

/-- Positivity of the scaled interface determinant whenever `φ ϕ - η μ > 0` and `q ≠ 0`. -/
theorem scaledInterface_det_pos (sp : ShiftedCoefficients) {q : ℝ} (hq : q ≠ 0)
    (hdet : 0 < sp.phi * sp.varphi - sp.eta * sp.mu) :
    let si := mkScaledInterface sp q
    0 < si.phiBar * si.varphiBar - si.etaBar * si.muBar := by
  intro si
  rw [scaledInterface_det_eq sp hq]
  positivity

/-- Physical longitudinal spectrum corollary: whenever `1 + R β₁^x / α₁ > 0`, there exist
infinitely many positive temporal eigenvalues `λ > 0` solving `\eqref{Tang}` with `ω₁, ω₂ > 0`. -/
theorem exists_infinite_pos_longitudinalEigenvalues_physical
    (g : BilayerGeometry) (L1 L2 : ThermalLayer) (bc : BilayerConvection)
    (eps1 eps2 : ℝ) (hphys : 0 < 1 + bc.R * L1.beta 0 / L1.alpha) :
    let d := mkDimlessCoefficients g L1 L2 bc
    let sp := mkShiftedCoefficients d
    let si := mkScaledInterface sp 1
    Set.Infinite {lam : ℝ | 0 < lam ∧ 0 < (lam ^ 2 + sp.psi1) / d.alphaBar - eps1 ^ 2 ∧
      0 < lam ^ 2 + sp.psi2 - eps2 ^ 2 ∧
      let w1 := omega1 d sp lam eps1; let w2 := omega2 sp lam eps2
      let j1 := interfaceValJ1 si sp.biABar w1 d.x1Bar
      let j2 := interfaceFluxJ2 si sp.biABar w1 d.x1Bar
      longitudinalEigenEq sp.biBBar w2 (a2Coeff w2 d.x1Bar j1 j2)
        (b2Coeff w2 d.x1Bar j1 j2) = 0} := by
  intro d sp si
  have hdet_sp : 0 < sp.phi * sp.varphi - sp.eta * sp.mu :=
    shifted_det_pos_dim g L1 L2 bc hphys
  have hdet_si : 0 < si.phiBar * si.varphiBar - si.etaBar * si.muBar :=
    scaledInterface_det_pos sp one_ne_zero hdet_sp
  exact exists_infinite_pos_longitudinalEigenvalues d sp si eps1 eps2 hdet_si

/-- Helper corollary for nonnegative `R β₁^x ≥ 0` (covering `R = 0` or co-current flow):
infinitely many positive longitudinal eigenvalues exist. -/
theorem exists_infinite_pos_longitudinalEigenvalues_physical_of_nonneg
    (g : BilayerGeometry) (L1 L2 : ThermalLayer) (bc : BilayerConvection)
    (eps1 eps2 : ℝ) (hnonneg : 0 ≤ bc.R * L1.beta 0) :
    let d := mkDimlessCoefficients g L1 L2 bc
    let sp := mkShiftedCoefficients d
    let si := mkScaledInterface sp 1
    Set.Infinite {lam : ℝ | 0 < lam ∧ 0 < (lam ^ 2 + sp.psi1) / d.alphaBar - eps1 ^ 2 ∧
      0 < lam ^ 2 + sp.psi2 - eps2 ^ 2 ∧
      let w1 := omega1 d sp lam eps1; let w2 := omega2 sp lam eps2
      let j1 := interfaceValJ1 si sp.biABar w1 d.x1Bar
      let j2 := interfaceFluxJ2 si sp.biABar w1 d.x1Bar
      longitudinalEigenEq sp.biBBar w2 (a2Coeff w2 d.x1Bar j1 j2)
        (b2Coeff w2 d.x1Bar j1 j2) = 0} :=
  exists_infinite_pos_longitudinalEigenvalues_physical g L1 L2 bc eps1 eps2
    (by have := div_nonneg hnonneg L1.alpha_pos.le; linarith)

/-! ### 2. Bilayer Weight and Weighted Inner Product (`\eqref{CI}`, `\eqref{CondOrtogonalidad}`) -/

/-- Layer-1 orthogonality weight `(φ ϕ - η μ) / ᾱ` from `\eqref{CI}` and
`\eqref{CondOrtogonalidad}`. -/
def bilayerWeight (d : DimlessCoefficients) (sp : ShiftedCoefficients) : ℝ :=
  (sp.phi * sp.varphi - sp.eta * sp.mu) / d.alphaBar

theorem bilayerWeight_def :
    bilayerWeight = fun d sp ↦ (sp.phi * sp.varphi - sp.eta * sp.mu) / d.alphaBar := by rfl

@[simp]
theorem bilayerWeight_apply (d : DimlessCoefficients) (sp : ShiftedCoefficients) :
    bilayerWeight d sp = (sp.phi * sp.varphi - sp.eta * sp.mu) / d.alphaBar := by rfl

/-- Positivity of `bilayerWeight d sp` whenever `φ ϕ - η μ > 0`. -/
theorem bilayerWeight_pos (d : DimlessCoefficients) (sp : ShiftedCoefficients)
    (hdet : 0 < sp.phi * sp.varphi - sp.eta * sp.mu) : 0 < bilayerWeight d sp := by
  rw [bilayerWeight_apply]
  exact div_pos hdet d.alphaBar_pos

/-- Positivity of `bilayerWeight d (mkShiftedCoefficients d)` under `1 + R̄ Pe₁^x / ᾱ > 0`. -/
theorem bilayerWeight_mkShifted_pos (d : DimlessCoefficients)
    (h : 0 < 1 + d.rBar * d.pe1 0 / d.alphaBar) :
    0 < bilayerWeight d (mkShiftedCoefficients d) :=
  bilayerWeight_pos d (mkShiftedCoefficients d) (shifted_det_pos d h)

/-- Weighted bilayer `L²` inner product on `([0, x̄₁] × [0, w̄]) ⊔ ([x̄₁, 1] × [0, w̄])`
from `\eqref{CI}` and `\eqref{CondOrtogonalidad}`. -/
def bilayerInner (w1 x1Bar wBar : ℝ) (F1 F2 G1 G2 : ℝ → ℝ → ℝ) : ℝ :=
  w1 * (∫ x in (0 : ℝ)..x1Bar, ∫ y in (0 : ℝ)..wBar, F1 x y * G1 x y) +
    (∫ x in x1Bar..1, ∫ y in (0 : ℝ)..wBar, F2 x y * G2 x y)

theorem bilayerInner_def :
    bilayerInner = fun w1 x1Bar wBar F1 F2 G1 G2 ↦
      w1 * (∫ x in (0 : ℝ)..x1Bar, ∫ y in (0 : ℝ)..wBar, F1 x y * G1 x y) +
        (∫ x in x1Bar..1, ∫ y in (0 : ℝ)..wBar, F2 x y * G2 x y) := by rfl

@[simp]
theorem bilayerInner_apply (w1 x1Bar wBar : ℝ) (F1 F2 G1 G2 : ℝ → ℝ → ℝ) :
    bilayerInner w1 x1Bar wBar F1 F2 G1 G2 =
      w1 * (∫ x in (0 : ℝ)..x1Bar, ∫ y in (0 : ℝ)..wBar, F1 x y * G1 x y) +
        (∫ x in x1Bar..1, ∫ y in (0 : ℝ)..wBar, F2 x y * G2 x y) := by rfl

/-- Symmetry of `bilayerInner` in `(F₁, F₂)` and `(G₁, G₂)`. -/
theorem bilayerInner_comm (w1 x1Bar wBar : ℝ) (F1 F2 G1 G2 : ℝ → ℝ → ℝ) :
    bilayerInner w1 x1Bar wBar F1 F2 G1 G2 = bilayerInner w1 x1Bar wBar G1 G2 F1 F2 := by
  simp only [bilayerInner_apply, mul_comm (F1 _ _) (G1 _ _), mul_comm (F2 _ _) (G2 _ _)]

private theorem double_integral_separable (a b c d : ℝ) (f g u v : ℝ → ℝ) :
    (∫ x in a..b, ∫ y in c..d, (f x * u y) * (g x * v y)) =
      (∫ x in a..b, f x * g x) * (∫ y in c..d, u y * v y) := by
  have h1 : ∀ x : ℝ, (∫ y in c..d, (f x * u y) * (g x * v y)) =
      (f x * g x) * (∫ y in c..d, u y * v y) := fun x ↦ by
    have hfun : (fun y ↦ (f x * u y) * (g x * v y)) = fun y ↦ (f x * g x) * (u y * v y) :=
      funext fun y ↦ by ring
    rw [hfun, intervalIntegral.integral_const_mul]
  simp_rw [h1]
  exact intervalIntegral.integral_mul_const _ _

/-- Factorization of `bilayerInner` on separated-variable functions `fₘ(x) uₘ(y)` and
`gₘ(x) vₘ(y)`. -/
theorem bilayerInner_separable (w1 x1Bar wBar : ℝ) (f1 f2 g1 g2 u1 u2 v1 v2 : ℝ → ℝ) :
    bilayerInner w1 x1Bar wBar (fun x y ↦ f1 x * u1 y) (fun x y ↦ f2 x * u2 y)
      (fun x y ↦ g1 x * v1 y) (fun x y ↦ g2 x * v2 y) =
      w1 * ((∫ x in (0 : ℝ)..x1Bar, f1 x * g1 x) * (∫ y in (0 : ℝ)..wBar, u1 y * v1 y)) +
        (∫ x in x1Bar..1, f2 x * g2 x) * (∫ y in (0 : ℝ)..wBar, u2 y * v2 y) := by
  rw [bilayerInner_apply, double_integral_separable, double_integral_separable]

/-! ### 3. Appendix A Wronskian Divergence and Interface Identities -/

private theorem derivWithin_Icc_eq_deriv_on_Ioo {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Set.Icc a b)) :
    ∀ x ∈ Set.Ioo a b, derivWithin f (Set.Icc a b) x = deriv f x := fun x hx ↦ by
  have hnhds : Set.Icc a b ∈ nhds x :=
    mem_nhds_iff.2 ⟨Set.Ioo a b, Set.Ioo_subset_Icc_self, isOpen_Ioo, hx⟩
  exact ((hf x (Set.Ioo_subset_Icc_self hx)).differentiableAt hnhds).hasDerivAt
    |>.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab x (Set.Ioo_subset_Icc_self hx))

private theorem intervalIntegral_congr_Ioo {a b : ℝ} (hab : a ≤ b) {F G : ℝ → ℝ}
    (h : ∀ x ∈ Set.Ioo a b, F x = G x) : ∫ x in a..b, F x = ∫ x in a..b, G x := by
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ x ∂volume, x ≠ b := ae_iff.2 (by simp)
  filter_upwards [hne] with x hxb hx
  rw [Set.uIoc_of_le hab] at hx
  exact h x ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩

/-- Continuity of `TauCeti.scalarWronskian f (derivWithin f (Set.Icc a b)) g (derivWithin g ...)`
on `[a, b]` for `C²` functions `f, g` on `[a, b]`. -/
theorem continuousOn_scalarWronskian_of_contDiffOn {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc a b)) (hg : ContDiffOn ℝ 2 g (Set.Icc a b)) :
    ContinuousOn
      (TauCeti.scalarWronskian f (derivWithin f (Set.Icc a b)) g (derivWithin g (Set.Icc a b)))
      (Set.Icc a b) := by
  have hf1 : ContinuousOn (derivWithin f (Set.Icc a b)) (Set.Icc a b) :=
    (hf.derivWithin (m := 1) (uniqueDiffOn_Icc hab) (by norm_num)).continuousOn
  have hg1 : ContinuousOn (derivWithin g (Set.Icc a b)) (Set.Icc a b) :=
    (hg.derivWithin (m := 1) (uniqueDiffOn_Icc hab) (by norm_num)).continuousOn
  rw [TauCeti.scalarWronskian_def]
  exact (hf.continuousOn.mul hg1).sub (hf1.mul hg.continuousOn)

/-- Pointwise derivative of `TauCeti.scalarWronskian` on `(a, b)` for `C²` functions on
`[a, b]`: `(f g' - f' g)'(x) = f(x) g''(x) - f''(x) g(x)`. -/
theorem hasDerivAt_scalarWronskian_of_contDiffOn {a b x : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc a b)) (hg : ContDiffOn ℝ 2 g (Set.Icc a b))
    (hx : x ∈ Set.Ioo a b) :
    HasDerivAt
      (TauCeti.scalarWronskian f (derivWithin f (Set.Icc a b)) g (derivWithin g (Set.Icc a b)))
      (f x * deriv (deriv g) x - deriv (deriv f) x * g x) x := by
  have hsub : Set.Ioo a b ⊆ Set.Icc a b := Set.Ioo_subset_Icc_self
  have hnhds : ∀ z ∈ Set.Ioo a b, Set.Icc a b ∈ nhds z := fun z hz ↦
    mem_nhds_iff.2 ⟨Set.Ioo a b, hsub, isOpen_Ioo, hz⟩
  have hf_diff := hf.differentiableOn (by simp)
  have hg_diff := hg.differentiableOn (by simp)
  have hf'_cd : ContDiffOn ℝ 1 (derivWithin f (Set.Icc a b)) (Set.Icc a b) :=
    hf.derivWithin (uniqueDiffOn_Icc hab) (by norm_num)
  have hg'_cd : ContDiffOn ℝ 1 (derivWithin g (Set.Icc a b)) (Set.Icc a b) :=
    hg.derivWithin (uniqueDiffOn_Icc hab) (by norm_num)
  have hf'_diff := hf'_cd.differentiableOn (by simp)
  have hg'_diff := hg'_cd.differentiableOn (by simp)
  have hdf : HasDerivAt f (derivWithin f (Set.Icc a b) x) x := by
    rw [derivWithin_Icc_eq_deriv_on_Ioo hab hf_diff x hx]
    exact ((hf_diff x (hsub hx)).differentiableAt (hnhds x hx)).hasDerivAt
  have hdg : HasDerivAt g (derivWithin g (Set.Icc a b) x) x := by
    rw [derivWithin_Icc_eq_deriv_on_Ioo hab hg_diff x hx]
    exact ((hg_diff x (hsub hx)).differentiableAt (hnhds x hx)).hasDerivAt
  have hev_f : derivWithin f (Set.Icc a b) =ᶠ[nhds x] deriv f := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
    exact derivWithin_Icc_eq_deriv_on_Ioo hab hf_diff z hz
  have hev_g : derivWithin g (Set.Icc a b) =ᶠ[nhds x] deriv g := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
    exact derivWithin_Icc_eq_deriv_on_Ioo hab hg_diff z hz
  have hdf' : HasDerivAt (derivWithin f (Set.Icc a b)) (deriv (deriv f) x) x := by
    rw [← hev_f.deriv_eq]
    exact ((hf'_diff x (hsub hx)).differentiableAt (hnhds x hx)).hasDerivAt
  have hdg' : HasDerivAt (derivWithin g (Set.Icc a b)) (deriv (deriv g) x) x := by
    rw [← hev_g.deriv_eq]
    exact ((hg'_diff x (hsub hx)).differentiableAt (hnhds x hx)).hasDerivAt
  rw [TauCeti.scalarWronskian_def]
  exact ((hdf.mul hdg').sub (hdf'.mul hdg)).congr_deriv (by ring)

/-- Interval integrability of `f g'' - f'' g` on `a..b` for `C²` functions `f, g` on `[a, b]`. -/
theorem intervalIntegrable_scalarWronskian_deriv_of_contDiffOn {a b : ℝ} (hab : a < b)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc a b)) (hg : ContDiffOn ℝ 2 g (Set.Icc a b)) :
    IntervalIntegrable (fun x ↦ f x * deriv (deriv g) x - deriv (deriv f) x * g x)
      volume a b := by
  let df := derivWithin f (Set.Icc a b)
  let dg := derivWithin g (Set.Icc a b)
  have hf'_cd : ContDiffOn ℝ 1 df (Set.Icc a b) :=
    hf.derivWithin (uniqueDiffOn_Icc hab) (by norm_num)
  have hg'_cd : ContDiffOn ℝ 1 dg (Set.Icc a b) :=
    hg.derivWithin (uniqueDiffOn_Icc hab) (by norm_num)
  have hf''_cont : ContinuousOn (derivWithin df (Set.Icc a b)) (Set.Icc a b) :=
    (hf'_cd.derivWithin (m := 0) (uniqueDiffOn_Icc hab) (by norm_num)).continuousOn
  have hg''_cont : ContinuousOn (derivWithin dg (Set.Icc a b)) (Set.Icc a b) :=
    (hg'_cd.derivWithin (m := 0) (uniqueDiffOn_Icc hab) (by norm_num)).continuousOn
  have hint_within : IntervalIntegrable
      (fun x ↦ f x * derivWithin dg (Set.Icc a b) x - derivWithin df (Set.Icc a b) x * g x)
      volume a b :=
    ((hf.continuousOn.mul hg''_cont).sub (hf''_cont.mul hg.continuousOn)).intervalIntegrable_of_Icc
      hab.le
  refine hint_within.congr_ae ?_
  have hne : ∀ᵐ x ∂volume.restrict (Set.uIoc a b), x ≠ b :=
    ae_restrict_of_ae (ae_iff.2 (by simp))
  filter_upwards [hne, ae_restrict_mem measurableSet_uIoc] with x hxb hx
  rw [Set.uIoc_of_le hab.le] at hx
  have hx_oo : x ∈ Set.Ioo a b := ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩
  have hev_f : df =ᶠ[nhds x] deriv f := by
    filter_upwards [isOpen_Ioo.mem_nhds hx_oo] with z hz
    exact derivWithin_Icc_eq_deriv_on_Ioo hab (hf.differentiableOn (by simp)) z hz
  have hev_g : dg =ᶠ[nhds x] deriv g := by
    filter_upwards [isOpen_Ioo.mem_nhds hx_oo] with z hz
    exact derivWithin_Icc_eq_deriv_on_Ioo hab (hg.differentiableOn (by simp)) z hz
  have hf''_eq : derivWithin df (Set.Icc a b) x = deriv (deriv f) x := by
    rw [derivWithin_Icc_eq_deriv_on_Ioo hab (hf'_cd.differentiableOn (by simp)) x hx_oo,
      hev_f.deriv_eq]
  have hg''_eq : derivWithin dg (Set.Icc a b) x = deriv (deriv g) x := by
    rw [derivWithin_Icc_eq_deriv_on_Ioo hab (hg'_cd.differentiableOn (by simp)) x hx_oo,
      hev_g.deriv_eq]
  rw [hf''_eq, hg''_eq]

/-- Fundamental theorem of calculus for the Appendix A scalar Wronskian divergence:
`∫ x in a..b, (f x * g'' x - f'' x * g x) = W(f, f', g, g')(b) - W(f, f', g, g')(a)`. -/
theorem integral_scalarWronskian_deriv_eq_sub {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc a b)) (hg : ContDiffOn ℝ 2 g (Set.Icc a b)) :
    (∫ x in a..b, (f x * deriv (deriv g) x - deriv (deriv f) x * g x)) =
      TauCeti.scalarWronskian f (derivWithin f (Set.Icc a b))
        g (derivWithin g (Set.Icc a b)) b -
      TauCeti.scalarWronskian f (derivWithin f (Set.Icc a b))
        g (derivWithin g (Set.Icc a b)) a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
    (continuousOn_scalarWronskian_of_contDiffOn hab hf hg)
    (fun _ hx ↦ hasDerivAt_scalarWronskian_of_contDiffOn hab hf hg hx)
    (intervalIntegrable_scalarWronskian_deriv_of_contDiffOn hab hf hg)

/-- Algebraic 2×2 interface determinant transformation for `TauCeti.scalarWronskian`
(`\eqref{fs}` → `\eqref{fnjbis4}`):
if `f₂ = φ̄ f₁ + μ̄ f₁'`, `f₂' = η̄ f₁ + ϕ̄ f₁'` (and likewise for `g₁, g₂`), then
`W(f₂, f₂', g₂, g₂')(x₁) = (φ̄ ϕ̄ - η̄ μ̄) * W(f₁, f₁', g₁, g₁')(x₁)`. -/
theorem scalarWronskian_interface_matrix {R : Type*} [CommRing R] {α : Type*}
    (phiBar muBar etaBar varphiBar : R) {f1 f1' f2 f2' g1 g1' g2 g2' : α → R} {x1 : α}
    (hf2 : f2 x1 = phiBar * f1 x1 + muBar * f1' x1)
    (hf2' : f2' x1 = etaBar * f1 x1 + varphiBar * f1' x1)
    (hg2 : g2 x1 = phiBar * g1 x1 + muBar * g1' x1)
    (hg2' : g2' x1 = etaBar * g1 x1 + varphiBar * g1' x1) :
    TauCeti.scalarWronskian f2 f2' g2 g2' x1 =
      (phiBar * varphiBar - etaBar * muBar) * TauCeti.scalarWronskian f1 f1' g1 g1' x1 := by
  simp only [TauCeti.scalarWronskian_apply]
  rw [hf2, hf2', hg2, hg2']
  ring

private theorem scalarWronskian_eq_zero_of_robin {α R : Type*} [CommRing R]
    {f f' g g' : α → R} {x : α} {c : R} (hf : f' x = c * f x) (hg : g' x = c * g x) :
    TauCeti.scalarWronskian f f' g g' x = 0 := by
  simp only [TauCeti.scalarWronskian_apply]
  rw [hf, hg]
  ring

/-! ### 4. General Sturm–Liouville & Explicit Eigenmode Orthogonality -/

/-- General two-scale Sturm–Liouville orthogonality identity (`\eqref{f1nj}`–
`\eqref{CondOrtogonalidad}`), allowing distinct lateral scaling factors `qF ≠ 0`, `qG ≠ 0`
for the two modes. -/
theorem bilayer_sturmLiouville_orthogonality_of_scales (d : DimlessCoefficients)
    (sp : ShiftedCoefficients) {qF qG : ℝ} (hqF : qF ≠ 0) (hqG : qG ≠ 0)
    (f1 f2 g1 g2 u1 u2 v1 v2 : ℝ → ℝ) (lamF lamG : ℝ)
    (hf1 : ContDiffOn ℝ 2 f1 (Set.Icc 0 d.x1Bar))
    (hg1 : ContDiffOn ℝ 2 g1 (Set.Icc 0 d.x1Bar))
    (hf2 : ContDiffOn ℝ 2 f2 (Set.Icc d.x1Bar 1))
    (hg2 : ContDiffOn ℝ 2 g2 (Set.Icc d.x1Bar 1))
    (hu1 : ContDiffOn ℝ 2 u1 (Set.Icc 0 d.wBar))
    (hv1 : ContDiffOn ℝ 2 v1 (Set.Icc 0 d.wBar))
    (hu2 : ContDiffOn ℝ 2 u2 (Set.Icc 0 d.wBar))
    (hv2 : ContDiffOn ℝ 2 v2 (Set.Icc 0 d.wBar))
    (hpde1F : ∀ x ∈ Set.Ioo 0 d.x1Bar, ∀ y ∈ Set.Ioo 0 d.wBar,
      d.alphaBar * (deriv (deriv f1) x * u1 y + f1 x * deriv (deriv u1) y) +
        sp.psi1 * f1 x * u1 y = -lamF ^ 2 * f1 x * u1 y)
    (hpde1G : ∀ x ∈ Set.Ioo 0 d.x1Bar, ∀ y ∈ Set.Ioo 0 d.wBar,
      d.alphaBar * (deriv (deriv g1) x * v1 y + g1 x * deriv (deriv v1) y) +
        sp.psi1 * g1 x * v1 y = -lamG ^ 2 * g1 x * v1 y)
    (hpde2F : ∀ x ∈ Set.Ioo d.x1Bar 1, ∀ y ∈ Set.Ioo 0 d.wBar,
      deriv (deriv f2) x * u2 y + f2 x * deriv (deriv u2) y +
        sp.psi2 * f2 x * u2 y = -lamF ^ 2 * f2 x * u2 y)
    (hpde2G : ∀ x ∈ Set.Ioo d.x1Bar 1, ∀ y ∈ Set.Ioo 0 d.wBar,
      deriv (deriv g2) x * v2 y + g2 x * deriv (deriv v2) y +
        sp.psi2 * g2 x * v2 y = -lamG ^ 2 * g2 x * v2 y)
    (hbcAF : derivWithin f1 (Set.Icc 0 d.x1Bar) 0 = sp.biABar * f1 0)
    (hbcAG : derivWithin g1 (Set.Icc 0 d.x1Bar) 0 = sp.biABar * g1 0)
    (hbcBF : derivWithin f2 (Set.Icc d.x1Bar 1) 1 = sp.biBBar * f2 1)
    (hbcBG : derivWithin g2 (Set.Icc d.x1Bar 1) 1 = sp.biBBar * g2 1)
    (hbc10F : derivWithin u1 (Set.Icc 0 d.wBar) 0 = sp.bi10Bar * u1 0)
    (hbc1wF : derivWithin u1 (Set.Icc 0 d.wBar) d.wBar = sp.bi1wBar * u1 d.wBar)
    (hbc10G : derivWithin v1 (Set.Icc 0 d.wBar) 0 = sp.bi10Bar * v1 0)
    (hbc1wG : derivWithin v1 (Set.Icc 0 d.wBar) d.wBar = sp.bi1wBar * v1 d.wBar)
    (hbc20F : derivWithin u2 (Set.Icc 0 d.wBar) 0 = sp.bi20Bar * u2 0)
    (hbc2wF : derivWithin u2 (Set.Icc 0 d.wBar) d.wBar = sp.bi2wBar * u2 d.wBar)
    (hbc20G : derivWithin v2 (Set.Icc 0 d.wBar) 0 = sp.bi20Bar * v2 0)
    (hbc2wG : derivWithin v2 (Set.Icc 0 d.wBar) d.wBar = sp.bi2wBar * v2 d.wBar)
    (hifValF : let siF := mkScaledInterface sp qF
      f2 d.x1Bar =
        siF.phiBar * f1 d.x1Bar + siF.muBar * derivWithin f1 (Set.Icc 0 d.x1Bar) d.x1Bar)
    (hifFluxF : let siF := mkScaledInterface sp qF
      derivWithin f2 (Set.Icc d.x1Bar 1) d.x1Bar =
        siF.etaBar * f1 d.x1Bar + siF.varphiBar * derivWithin f1 (Set.Icc 0 d.x1Bar) d.x1Bar)
    (hifValG : let siG := mkScaledInterface sp qG
      g2 d.x1Bar =
        siG.phiBar * g1 d.x1Bar + siG.muBar * derivWithin g1 (Set.Icc 0 d.x1Bar) d.x1Bar)
    (hifFluxG : let siG := mkScaledInterface sp qG
      derivWithin g2 (Set.Icc d.x1Bar 1) d.x1Bar =
        siG.etaBar * g1 d.x1Bar + siG.varphiBar * derivWithin g1 (Set.Icc 0 d.x1Bar) d.x1Bar)
    (hu2_prop : ∀ y ∈ Set.Ioo 0 d.wBar, u2 y = qF * u1 y)
    (hv2_prop : ∀ y ∈ Set.Ioo 0 d.wBar, v2 y = qG * v1 y) :
    (lamG ^ 2 - lamF ^ 2) * bilayerInner (bilayerWeight d sp) d.x1Bar d.wBar
      (fun x y ↦ f1 x * u1 y) (fun x y ↦ f2 x * u2 y)
      (fun x y ↦ g1 x * v1 y) (fun x y ↦ g2 x * v2 y) = 0 := by
  let detS := sp.phi * sp.varphi - sp.eta * sp.mu
  have hx1 := d.x1Bar_pos
  have hx2 := d.x1Bar_lt_one
  have hw := d.wBar_pos
  have ha := d.alphaBar_pos.ne'
  have hWu1 : (∫ y in (0 : ℝ)..d.wBar,
      (u1 y * deriv (deriv v1) y - deriv (deriv u1) y * v1 y)) = 0 := by
    rw [integral_scalarWronskian_deriv_eq_sub hw hu1 hv1,
      scalarWronskian_eq_zero_of_robin hbc1wF hbc1wG,
      scalarWronskian_eq_zero_of_robin hbc10F hbc10G, sub_zero]
  have hWu2 : (∫ y in (0 : ℝ)..d.wBar,
      (u2 y * deriv (deriv v2) y - deriv (deriv u2) y * v2 y)) = 0 := by
    rw [integral_scalarWronskian_deriv_eq_sub hw hu2 hv2,
      scalarWronskian_eq_zero_of_robin hbc2wF hbc2wG,
      scalarWronskian_eq_zero_of_robin hbc20F hbc20G, sub_zero]
  have hInt_u1v1 : IntervalIntegrable (fun y ↦ u1 y * v1 y) volume 0 d.wBar :=
    (hu1.continuousOn.mul hv1.continuousOn).intervalIntegrable_of_Icc hw.le
  have hInt_u2v2 : IntervalIntegrable (fun y ↦ u2 y * v2 y) volume 0 d.wBar :=
    (hu2.continuousOn.mul hv2.continuousOn).intervalIntegrable_of_Icc hw.le
  have hInt_W1y : IntervalIntegrable
      (fun y ↦ u1 y * deriv (deriv v1) y - deriv (deriv u1) y * v1 y) volume 0 d.wBar :=
    intervalIntegrable_scalarWronskian_deriv_of_contDiffOn hw hu1 hv1
  have hInt_W2y : IntervalIntegrable
      (fun y ↦ u2 y * deriv (deriv v2) y - deriv (deriv u2) y * v2 y) volume 0 d.wBar :=
    intervalIntegrable_scalarWronskian_deriv_of_contDiffOn hw hu2 hv2
  have hL1_y : ∀ x ∈ Set.Ioo 0 d.x1Bar,
      (lamG ^ 2 - lamF ^ 2) * bilayerWeight d sp *
          (∫ y in (0 : ℝ)..d.wBar, (f1 x * u1 y) * (g1 x * v1 y)) =
        -detS * (f1 x * deriv (deriv g1) x - deriv (deriv f1) x * g1 x) *
          (∫ y in (0 : ℝ)..d.wBar, u1 y * v1 y) := fun x hx ↦ by
    rw [← intervalIntegral.integral_const_mul]
    have hpt : ∀ y ∈ Set.Ioo 0 d.wBar,
        (lamG ^ 2 - lamF ^ 2) * bilayerWeight d sp * ((f1 x * u1 y) * (g1 x * v1 y)) =
          (-detS * (f1 x * deriv (deriv g1) x - deriv (deriv f1) x * g1 x)) * (u1 y * v1 y) -
          (detS * (f1 x * g1 x)) *
            (u1 y * deriv (deriv v1) y - deriv (deriv u1) y * v1 y) := fun y hy ↦ by
      have h1 := hpde1F x hx y hy
      have h2 := hpde1G x hx y hy
      rw [bilayerWeight_apply]
      have hsub : (lamG ^ 2 - lamF ^ 2) * (f1 x * u1 y * g1 x * v1 y) =
          -d.alphaBar * ((f1 x * deriv (deriv g1) x - deriv (deriv f1) x * g1 x) * (u1 y * v1 y) +
            (f1 x * g1 x) * (u1 y * deriv (deriv v1) y - deriv (deriv u1) y * v1 y)) := by
        linear_combination f1 x * u1 y * h2 - g1 x * v1 y * h1
      have hmul : (lamG ^ 2 - lamF ^ 2) * (detS / d.alphaBar) *
            ((f1 x * u1 y) * (g1 x * v1 y)) =
          (detS / d.alphaBar) * ((lamG ^ 2 - lamF ^ 2) * (f1 x * u1 y * g1 x * v1 y)) := by ring
      rw [hmul, hsub]; field_simp [ha]; ring
    rw [intervalIntegral_congr_Ioo hw.le hpt,
      intervalIntegral.integral_sub (hInt_u1v1.const_mul _) (hInt_W1y.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hWu1,
      mul_zero, sub_zero, mul_assoc]
  have hL2_y : ∀ x ∈ Set.Ioo d.x1Bar 1,
      (lamG ^ 2 - lamF ^ 2) * (∫ y in (0 : ℝ)..d.wBar, (f2 x * u2 y) * (g2 x * v2 y)) =
        -(f2 x * deriv (deriv g2) x - deriv (deriv f2) x * g2 x) *
          (∫ y in (0 : ℝ)..d.wBar, u2 y * v2 y) := fun x hx ↦ by
    rw [← intervalIntegral.integral_const_mul]
    have hpt : ∀ y ∈ Set.Ioo 0 d.wBar,
        (lamG ^ 2 - lamF ^ 2) * ((f2 x * u2 y) * (g2 x * v2 y)) =
          (-(f2 x * deriv (deriv g2) x - deriv (deriv f2) x * g2 x)) * (u2 y * v2 y) -
          (f2 x * g2 x) * (u2 y * deriv (deriv v2) y - deriv (deriv u2) y * v2 y) := fun y hy ↦ by
      have h1 := hpde2F x hx y hy
      have h2 := hpde2G x hx y hy
      linear_combination f2 x * u2 y * h2 - g2 x * v2 y * h1
    rw [intervalIntegral_congr_Ioo hw.le hpt,
      intervalIntegral.integral_sub (hInt_u2v2.const_mul _) (hInt_W2y.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hWu2,
      mul_zero, sub_zero]
  have hL1_x : (lamG ^ 2 - lamF ^ 2) * bilayerWeight d sp *
      (∫ x in (0 : ℝ)..d.x1Bar, ∫ y in (0 : ℝ)..d.wBar, (f1 x * u1 y) * (g1 x * v1 y)) =
      -detS * TauCeti.scalarWronskian f1 (derivWithin f1 (Set.Icc 0 d.x1Bar))
          g1 (derivWithin g1 (Set.Icc 0 d.x1Bar)) d.x1Bar *
        (∫ y in (0 : ℝ)..d.wBar, u1 y * v1 y) := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral_congr_Ioo hx1.le hL1_y,
      show (fun x ↦ -detS * (f1 x * deriv (deriv g1) x - deriv (deriv f1) x * g1 x) *
        ∫ y in (0 : ℝ)..d.wBar, u1 y * v1 y) =
      fun x ↦ (-detS * (∫ y in (0 : ℝ)..d.wBar, u1 y * v1 y)) *
        (f1 x * deriv (deriv g1) x - deriv (deriv f1) x * g1 x) from funext fun _ ↦ by ring,
      intervalIntegral.integral_const_mul, integral_scalarWronskian_deriv_eq_sub hx1 hf1 hg1,
      scalarWronskian_eq_zero_of_robin hbcAF hbcAG, sub_zero]
    ring
  have hL2_x : (lamG ^ 2 - lamF ^ 2) *
      (∫ x in d.x1Bar..1, ∫ y in (0 : ℝ)..d.wBar, (f2 x * u2 y) * (g2 x * v2 y)) =
      TauCeti.scalarWronskian f2 (derivWithin f2 (Set.Icc d.x1Bar 1))
          g2 (derivWithin g2 (Set.Icc d.x1Bar 1)) d.x1Bar *
        (∫ y in (0 : ℝ)..d.wBar, u2 y * v2 y) := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral_congr_Ioo hx2.le hL2_y,
      show (fun x ↦ -(f2 x * deriv (deriv g2) x - deriv (deriv f2) x * g2 x) *
        ∫ y in (0 : ℝ)..d.wBar, u2 y * v2 y) =
      fun x ↦ (-(∫ y in (0 : ℝ)..d.wBar, u2 y * v2 y)) *
        (f2 x * deriv (deriv g2) x - deriv (deriv f2) x * g2 x) from funext fun _ ↦ by ring,
      intervalIntegral.integral_const_mul, integral_scalarWronskian_deriv_eq_sub hx2 hf2 hg2,
      scalarWronskian_eq_zero_of_robin hbcBF hbcBG, zero_sub]
    ring
  have hW_if :
      TauCeti.scalarWronskian f2 (derivWithin f2 (Set.Icc d.x1Bar 1))
        g2 (derivWithin g2 (Set.Icc d.x1Bar 1)) d.x1Bar =
      (detS / (qF * qG)) *
        TauCeti.scalarWronskian f1 (derivWithin f1 (Set.Icc 0 d.x1Bar))
          g1 (derivWithin g1 (Set.Icc 0 d.x1Bar)) d.x1Bar := by
    simp only [TauCeti.scalarWronskian_apply]
    dsimp only at hifValF hifFluxF hifValG hifFluxG
    rw [hifValF, hifFluxF, hifValG, hifFluxG]
    simp only [mkScaledInterface_phiBar, mkScaledInterface_muBar,
      mkScaledInterface_etaBar, mkScaledInterface_varphiBar, detS]
    field_simp [hqF, hqG]
    ring
  have hIy : (∫ y in (0 : ℝ)..d.wBar, u2 y * v2 y) =
      (qF * qG) * (∫ y in (0 : ℝ)..d.wBar, u1 y * v1 y) := by
    rw [intervalIntegral_congr_Ioo (G := fun y ↦ (qF * qG) * (u1 y * v1 y)) hw.le
      fun y hy ↦ by rw [hu2_prop y hy, hv2_prop y hy]; ring,
      intervalIntegral.integral_const_mul]
  rw [bilayerInner_apply, mul_add, ← mul_assoc, hL1_x, hL2_x, hW_if, hIy]
  field_simp [hqF, hqG]
  ring

/-- **Appendix A Sturm–Liouville Orthogonality Identity** (`\eqref{f1nj}`–
`\eqref{CondOrtogonalidad}`): for any two `C²` mode pairs `(f₁, f₂, u₁, u₂, λ_F)` and
`(g₁, g₂, v₁, v₂, λ_G)` satisfying `\eqref{f1nj}`–`\eqref{f2nj}`, Robin BCs `\eqref{fs}`, and
interface scaling `\eqref{par}` with `q ≠ 0`,
`(λ_G² - λ_F²) * bilayerInner (bilayerWeight d sp) d.x1Bar d.wBar ... = 0`. -/
theorem bilayer_sturmLiouville_orthogonality (d : DimlessCoefficients)
    (sp : ShiftedCoefficients) {q : ℝ} (hq : q ≠ 0)
    (f1 f2 g1 g2 u1 u2 v1 v2 : ℝ → ℝ) (lamF lamG : ℝ)
    (hf1 : ContDiffOn ℝ 2 f1 (Set.Icc 0 d.x1Bar))
    (hg1 : ContDiffOn ℝ 2 g1 (Set.Icc 0 d.x1Bar))
    (hf2 : ContDiffOn ℝ 2 f2 (Set.Icc d.x1Bar 1))
    (hg2 : ContDiffOn ℝ 2 g2 (Set.Icc d.x1Bar 1))
    (hu1 : ContDiffOn ℝ 2 u1 (Set.Icc 0 d.wBar))
    (hv1 : ContDiffOn ℝ 2 v1 (Set.Icc 0 d.wBar))
    (hu2 : ContDiffOn ℝ 2 u2 (Set.Icc 0 d.wBar))
    (hv2 : ContDiffOn ℝ 2 v2 (Set.Icc 0 d.wBar))
    (hpde1F : ∀ x ∈ Set.Ioo 0 d.x1Bar, ∀ y ∈ Set.Ioo 0 d.wBar,
      d.alphaBar * (deriv (deriv f1) x * u1 y + f1 x * deriv (deriv u1) y) +
        sp.psi1 * f1 x * u1 y = -lamF ^ 2 * f1 x * u1 y)
    (hpde1G : ∀ x ∈ Set.Ioo 0 d.x1Bar, ∀ y ∈ Set.Ioo 0 d.wBar,
      d.alphaBar * (deriv (deriv g1) x * v1 y + g1 x * deriv (deriv v1) y) +
        sp.psi1 * g1 x * v1 y = -lamG ^ 2 * g1 x * v1 y)
    (hpde2F : ∀ x ∈ Set.Ioo d.x1Bar 1, ∀ y ∈ Set.Ioo 0 d.wBar,
      deriv (deriv f2) x * u2 y + f2 x * deriv (deriv u2) y +
        sp.psi2 * f2 x * u2 y = -lamF ^ 2 * f2 x * u2 y)
    (hpde2G : ∀ x ∈ Set.Ioo d.x1Bar 1, ∀ y ∈ Set.Ioo 0 d.wBar,
      deriv (deriv g2) x * v2 y + g2 x * deriv (deriv v2) y +
        sp.psi2 * g2 x * v2 y = -lamG ^ 2 * g2 x * v2 y)
    (hbcAF : derivWithin f1 (Set.Icc 0 d.x1Bar) 0 = sp.biABar * f1 0)
    (hbcAG : derivWithin g1 (Set.Icc 0 d.x1Bar) 0 = sp.biABar * g1 0)
    (hbcBF : derivWithin f2 (Set.Icc d.x1Bar 1) 1 = sp.biBBar * f2 1)
    (hbcBG : derivWithin g2 (Set.Icc d.x1Bar 1) 1 = sp.biBBar * g2 1)
    (hbc10F : derivWithin u1 (Set.Icc 0 d.wBar) 0 = sp.bi10Bar * u1 0)
    (hbc1wF : derivWithin u1 (Set.Icc 0 d.wBar) d.wBar = sp.bi1wBar * u1 d.wBar)
    (hbc10G : derivWithin v1 (Set.Icc 0 d.wBar) 0 = sp.bi10Bar * v1 0)
    (hbc1wG : derivWithin v1 (Set.Icc 0 d.wBar) d.wBar = sp.bi1wBar * v1 d.wBar)
    (hbc20F : derivWithin u2 (Set.Icc 0 d.wBar) 0 = sp.bi20Bar * u2 0)
    (hbc2wF : derivWithin u2 (Set.Icc 0 d.wBar) d.wBar = sp.bi2wBar * u2 d.wBar)
    (hbc20G : derivWithin v2 (Set.Icc 0 d.wBar) 0 = sp.bi20Bar * v2 0)
    (hbc2wG : derivWithin v2 (Set.Icc 0 d.wBar) d.wBar = sp.bi2wBar * v2 d.wBar)
    (hifValF : let si := mkScaledInterface sp q
      f2 d.x1Bar =
        si.phiBar * f1 d.x1Bar + si.muBar * derivWithin f1 (Set.Icc 0 d.x1Bar) d.x1Bar)
    (hifFluxF : let si := mkScaledInterface sp q
      derivWithin f2 (Set.Icc d.x1Bar 1) d.x1Bar =
        si.etaBar * f1 d.x1Bar + si.varphiBar * derivWithin f1 (Set.Icc 0 d.x1Bar) d.x1Bar)
    (hifValG : let si := mkScaledInterface sp q
      g2 d.x1Bar =
        si.phiBar * g1 d.x1Bar + si.muBar * derivWithin g1 (Set.Icc 0 d.x1Bar) d.x1Bar)
    (hifFluxG : let si := mkScaledInterface sp q
      derivWithin g2 (Set.Icc d.x1Bar 1) d.x1Bar =
        si.etaBar * g1 d.x1Bar + si.varphiBar * derivWithin g1 (Set.Icc 0 d.x1Bar) d.x1Bar)
    (hu2_prop : ∀ y ∈ Set.Ioo 0 d.wBar, u2 y = q * u1 y)
    (hv2_prop : ∀ y ∈ Set.Ioo 0 d.wBar, v2 y = q * v1 y) :
    (lamG ^ 2 - lamF ^ 2) * bilayerInner (bilayerWeight d sp) d.x1Bar d.wBar
      (fun x y ↦ f1 x * u1 y) (fun x y ↦ f2 x * u2 y)
      (fun x y ↦ g1 x * v1 y) (fun x y ↦ g2 x * v2 y) = 0 :=
  bilayer_sturmLiouville_orthogonality_of_scales d sp hq hq f1 f2 g1 g2 u1 u2 v1 v2 lamF lamG
    hf1 hg1 hf2 hg2 hu1 hv1 hu2 hv2 hpde1F hpde1G hpde2F hpde2G hbcAF hbcAG hbcBF hbcBG
    hbc10F hbc1wF hbc10G hbc1wG hbc20F hbc2wF hbc20G hbc2wG hifValF hifFluxF hifValG hifFluxG
    hu2_prop hv2_prop

/-- Weighted bilayer inner product orthogonality whenever `λ_F² ≠ λ_G²` (covering all distinct
eigenmode pairs with non-coinciding eigenvalues). -/
theorem bilayer_sturmLiouville_inner_eq_zero (d : DimlessCoefficients)
    (sp : ShiftedCoefficients) {q : ℝ} (hq : q ≠ 0)
    (f1 f2 g1 g2 u1 u2 v1 v2 : ℝ → ℝ) {lamF lamG : ℝ} (hlam : lamF ^ 2 ≠ lamG ^ 2)
    (hf1 : ContDiffOn ℝ 2 f1 (Set.Icc 0 d.x1Bar))
    (hg1 : ContDiffOn ℝ 2 g1 (Set.Icc 0 d.x1Bar))
    (hf2 : ContDiffOn ℝ 2 f2 (Set.Icc d.x1Bar 1))
    (hg2 : ContDiffOn ℝ 2 g2 (Set.Icc d.x1Bar 1))
    (hu1 : ContDiffOn ℝ 2 u1 (Set.Icc 0 d.wBar))
    (hv1 : ContDiffOn ℝ 2 v1 (Set.Icc 0 d.wBar))
    (hu2 : ContDiffOn ℝ 2 u2 (Set.Icc 0 d.wBar))
    (hv2 : ContDiffOn ℝ 2 v2 (Set.Icc 0 d.wBar))
    (hpde1F : ∀ x ∈ Set.Ioo 0 d.x1Bar, ∀ y ∈ Set.Ioo 0 d.wBar,
      d.alphaBar * (deriv (deriv f1) x * u1 y + f1 x * deriv (deriv u1) y) +
        sp.psi1 * f1 x * u1 y = -lamF ^ 2 * f1 x * u1 y)
    (hpde1G : ∀ x ∈ Set.Ioo 0 d.x1Bar, ∀ y ∈ Set.Ioo 0 d.wBar,
      d.alphaBar * (deriv (deriv g1) x * v1 y + g1 x * deriv (deriv v1) y) +
        sp.psi1 * g1 x * v1 y = -lamG ^ 2 * g1 x * v1 y)
    (hpde2F : ∀ x ∈ Set.Ioo d.x1Bar 1, ∀ y ∈ Set.Ioo 0 d.wBar,
      deriv (deriv f2) x * u2 y + f2 x * deriv (deriv u2) y +
        sp.psi2 * f2 x * u2 y = -lamF ^ 2 * f2 x * u2 y)
    (hpde2G : ∀ x ∈ Set.Ioo d.x1Bar 1, ∀ y ∈ Set.Ioo 0 d.wBar,
      deriv (deriv g2) x * v2 y + g2 x * deriv (deriv v2) y +
        sp.psi2 * g2 x * v2 y = -lamG ^ 2 * g2 x * v2 y)
    (hbcAF : derivWithin f1 (Set.Icc 0 d.x1Bar) 0 = sp.biABar * f1 0)
    (hbcAG : derivWithin g1 (Set.Icc 0 d.x1Bar) 0 = sp.biABar * g1 0)
    (hbcBF : derivWithin f2 (Set.Icc d.x1Bar 1) 1 = sp.biBBar * f2 1)
    (hbcBG : derivWithin g2 (Set.Icc d.x1Bar 1) 1 = sp.biBBar * g2 1)
    (hbc10F : derivWithin u1 (Set.Icc 0 d.wBar) 0 = sp.bi10Bar * u1 0)
    (hbc1wF : derivWithin u1 (Set.Icc 0 d.wBar) d.wBar = sp.bi1wBar * u1 d.wBar)
    (hbc10G : derivWithin v1 (Set.Icc 0 d.wBar) 0 = sp.bi10Bar * v1 0)
    (hbc1wG : derivWithin v1 (Set.Icc 0 d.wBar) d.wBar = sp.bi1wBar * v1 d.wBar)
    (hbc20F : derivWithin u2 (Set.Icc 0 d.wBar) 0 = sp.bi20Bar * u2 0)
    (hbc2wF : derivWithin u2 (Set.Icc 0 d.wBar) d.wBar = sp.bi2wBar * u2 d.wBar)
    (hbc20G : derivWithin v2 (Set.Icc 0 d.wBar) 0 = sp.bi20Bar * v2 0)
    (hbc2wG : derivWithin v2 (Set.Icc 0 d.wBar) d.wBar = sp.bi2wBar * v2 d.wBar)
    (hifValF : let si := mkScaledInterface sp q
      f2 d.x1Bar =
        si.phiBar * f1 d.x1Bar + si.muBar * derivWithin f1 (Set.Icc 0 d.x1Bar) d.x1Bar)
    (hifFluxF : let si := mkScaledInterface sp q
      derivWithin f2 (Set.Icc d.x1Bar 1) d.x1Bar =
        si.etaBar * f1 d.x1Bar + si.varphiBar * derivWithin f1 (Set.Icc 0 d.x1Bar) d.x1Bar)
    (hifValG : let si := mkScaledInterface sp q
      g2 d.x1Bar =
        si.phiBar * g1 d.x1Bar + si.muBar * derivWithin g1 (Set.Icc 0 d.x1Bar) d.x1Bar)
    (hifFluxG : let si := mkScaledInterface sp q
      derivWithin g2 (Set.Icc d.x1Bar 1) d.x1Bar =
        si.etaBar * g1 d.x1Bar + si.varphiBar * derivWithin g1 (Set.Icc 0 d.x1Bar) d.x1Bar)
    (hu2_prop : ∀ y ∈ Set.Ioo 0 d.wBar, u2 y = q * u1 y)
    (hv2_prop : ∀ y ∈ Set.Ioo 0 d.wBar, v2 y = q * v1 y) :
    bilayerInner (bilayerWeight d sp) d.x1Bar d.wBar
      (fun x y ↦ f1 x * u1 y) (fun x y ↦ f2 x * u2 y)
      (fun x y ↦ g1 x * v1 y) (fun x y ↦ g2 x * v2 y) = 0 :=
  (mul_eq_zero.mp (bilayer_sturmLiouville_orthogonality d sp hq f1 f2 g1 g2 u1 u2 v1 v2
    lamF lamG hf1 hg1 hf2 hg2 hu1 hv1 hu2 hv2 hpde1F hpde1G hpde2F hpde2G hbcAF hbcAG
    hbcBF hbcBG hbc10F hbc1wF hbc10G hbc1wG hbc20F hbc2wF hbc20G hbc2wG hifValF hifFluxF
    hifValG hifFluxG hu2_prop hv2_prop)).resolve_left (sub_ne_zero.mpr hlam.symm)

private theorem derivWithin_Icc_of_hasDerivAt {a b x df : ℝ} (hab : a < b)
    (hx : x ∈ Set.Icc a b) {f : ℝ → ℝ} (hf : HasDerivAt f df x) :
    derivWithin f (Set.Icc a b) x = df :=
  hf.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab x hx)

private theorem deriv_deriv_of_hasDerivAt {f df d2f : ℝ → ℝ}
    (hf1 : ∀ x, HasDerivAt f (df x) x) (hf2 : ∀ x, HasDerivAt df (d2f x) x) (x : ℝ) :
    deriv (deriv f) x = d2f x := by
  have hfun : deriv f = df := funext fun z ↦ (hf1 z).deriv
  rw [hfun]
  exact (hf2 x).deriv

/-- Specialization of `bilayer_sturmLiouville_inner_eq_zero` to explicit `(f1Mode, f2Mode, uMode)`
eigenmodes with compatible lateral Biot numbers, dispersion relations `ω₁² + ε² = (λ² + ψ₁)/ᾱ`
and `ω₂² + ε² = λ² + ψ₂`, and `λ_F² ≠ λ_G²`. -/
theorem bilayerInner_modes_eq_zero_of_ne (d : DimlessCoefficients)
    (hpe : d.pe1 1 = d.alphaBar * d.pe2 1) (hcomp : hasCompatibleLateralBiot d)
    {q : ℝ} (hq : q ≠ 0) {epsF lamF w1F w2F epsG lamG w1G w2G : ℝ}
    (hepsF : epsF ≠ 0) (hepsG : epsG ≠ 0) (hw1F : w1F ≠ 0) (hw1G : w1G ≠ 0)
    (hw2F : w2F ≠ 0) (hw2G : w2G ≠ 0)
    (hdisp1F : w1F ^ 2 + epsF ^ 2 = (lamF ^ 2 + (mkShiftedCoefficients d).psi1) / d.alphaBar)
    (hdisp2F : w2F ^ 2 + epsF ^ 2 = lamF ^ 2 + (mkShiftedCoefficients d).psi2)
    (hdisp1G : w1G ^ 2 + epsG ^ 2 = (lamG ^ 2 + (mkShiftedCoefficients d).psi1) / d.alphaBar)
    (hdisp2G : w2G ^ 2 + epsG ^ 2 = lamG ^ 2 + (mkShiftedCoefficients d).psi2)
    (hlatF : lateralEigenEq (mkShiftedCoefficients d).bi10Bar
      (mkShiftedCoefficients d).bi1wBar d.wBar epsF = 0)
    (hlatG : lateralEigenEq (mkShiftedCoefficients d).bi10Bar
      (mkShiftedCoefficients d).bi1wBar d.wBar epsG = 0)
    (hlonF :
      let sp := mkShiftedCoefficients d; let si := mkScaledInterface sp q
      let j1 := interfaceValJ1 si sp.biABar w1F d.x1Bar
      let j2 := interfaceFluxJ2 si sp.biABar w1F d.x1Bar
      longitudinalEigenEq sp.biBBar w2F (a2Coeff w2F d.x1Bar j1 j2)
        (b2Coeff w2F d.x1Bar j1 j2) = 0)
    (hlonG :
      let sp := mkShiftedCoefficients d; let si := mkScaledInterface sp q
      let j1 := interfaceValJ1 si sp.biABar w1G d.x1Bar
      let j2 := interfaceFluxJ2 si sp.biABar w1G d.x1Bar
      longitudinalEigenEq sp.biBBar w2G (a2Coeff w2G d.x1Bar j1 j2)
        (b2Coeff w2G d.x1Bar j1 j2) = 0)
    (hlam : lamF ^ 2 ≠ lamG ^ 2) :
    let sp := mkShiftedCoefficients d; let si := mkScaledInterface sp q
    let j1F := interfaceValJ1 si sp.biABar w1F d.x1Bar
    let j2F := interfaceFluxJ2 si sp.biABar w1F d.x1Bar
    let j1G := interfaceValJ1 si sp.biABar w1G d.x1Bar
    let j2G := interfaceFluxJ2 si sp.biABar w1G d.x1Bar
    let f1F := f1Mode sp.biABar w1F
    let f2F := f2Mode (a2Coeff w2F d.x1Bar j1F j2F) (b2Coeff w2F d.x1Bar j1F j2F) w2F
    let f1G := f1Mode sp.biABar w1G
    let f2G := f2Mode (a2Coeff w2G d.x1Bar j1G j2G) (b2Coeff w2G d.x1Bar j1G j2G) w2G
    let u1F := uMode sp.bi10Bar epsF; let u2F := q • u1F
    let u1G := uMode sp.bi10Bar epsG; let u2G := q • u1G
    bilayerInner (bilayerWeight d sp) d.x1Bar d.wBar
      (fun x y ↦ f1F x * u1F y) (fun x y ↦ f2F x * u2F y)
      (fun x y ↦ f1G x * u1G y) (fun x y ↦ f2G x * u2G y) = 0 := by
  intro sp si j1F j2F j1G j2G f1F f2F f1G f2G u1F u2F u1G u2G
  have ha := d.alphaBar_pos.ne'
  have hx1 := d.x1Bar_pos; have hx2 := d.x1Bar_lt_one; have hw := d.wBar_pos
  have hlat_eq := (equal_lateral_biot_iff d hpe).mpr hcomp
  have hf1_deriv : ∀ {w1} (_ : w1 ≠ 0) x,
      deriv (deriv (f1Mode sp.biABar w1)) x = -w1 ^ 2 * f1Mode sp.biABar w1 x :=
    fun {w1} hw1 x ↦ deriv_deriv_of_hasDerivAt
      (fun z ↦ (contDiff_f1Mode sp.biABar w1).differentiable (by simp) z |>.hasDerivAt)
      (fun z ↦ hasDerivAt_deriv_f1Mode sp.biABar w1 z hw1) x
  have hf2_deriv : ∀ {A2 B2 w2} x,
      deriv (deriv (f2Mode A2 B2 w2)) x = -w2 ^ 2 * f2Mode A2 B2 w2 x :=
    fun {A2 B2 w2} x ↦ deriv_deriv_of_hasDerivAt
      (fun z ↦ (contDiff_f2Mode A2 B2 w2).differentiable (by simp) z |>.hasDerivAt)
      (fun z ↦ hasDerivAt_deriv_f2Mode A2 B2 w2 z) x
  have hu_deriv : ∀ {eps} (_ : eps ≠ 0) y,
      deriv (deriv (uMode sp.bi10Bar eps)) y = -eps ^ 2 * uMode sp.bi10Bar eps y :=
    fun {eps} heps y ↦ deriv_deriv_of_hasDerivAt
      (fun z ↦ (contDiff_uMode sp.bi10Bar eps).differentiable (by simp) z |>.hasDerivAt)
      (fun z ↦ hasDerivAt_deriv_uMode sp.bi10Bar eps z heps) y
  have hu2_deriv : ∀ {eps} (_ : eps ≠ 0) y,
      deriv (deriv (q • uMode sp.bi10Bar eps)) y = -eps ^ 2 * (q • uMode sp.bi10Bar eps) y :=
    fun {eps} heps y ↦ by
      have hd1 : ∀ z, HasDerivAt (q • uMode sp.bi10Bar eps)
          (q * deriv (uMode sp.bi10Bar eps) z) z := fun z ↦
        ((contDiff_uMode sp.bi10Bar eps).differentiable (by simp) z |>.hasDerivAt).const_mul q
      have hd2 : ∀ z, HasDerivAt (fun t ↦ q * deriv (uMode sp.bi10Bar eps) t)
          (q * (-eps ^ 2 * uMode sp.bi10Bar eps z)) z := fun z ↦
        (hasDerivAt_deriv_uMode sp.bi10Bar eps z heps).const_mul q
      rw [deriv_deriv_of_hasDerivAt hd1 hd2 y]
      simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hd_u2 : ∀ (eps y : ℝ),
      HasDerivAt (q • uMode sp.bi10Bar eps) (q * deriv (uMode sp.bi10Bar eps) y) y := fun eps y ↦
    ((contDiff_uMode sp.bi10Bar eps).differentiable (by simp) y |>.hasDerivAt).const_mul q
  have hu2_cd : ∀ {eps}, ContDiffOn ℝ 2 (q • uMode sp.bi10Bar eps) (Set.Icc 0 d.wBar) :=
    fun {eps} ↦ (contDiffOn_const.mul (contDiff_uMode sp.bi10Bar eps).contDiffOn).of_le le_top
  refine bilayer_sturmLiouville_inner_eq_zero d sp hq f1F f2F f1G f2G u1F u2F u1G u2G hlam
    ((contDiff_f1Mode _ _).of_le le_top).contDiffOn
    ((contDiff_f1Mode _ _).of_le le_top).contDiffOn
    ((contDiff_f2Mode _ _ _).of_le le_top).contDiffOn
    ((contDiff_f2Mode _ _ _).of_le le_top).contDiffOn
    ((contDiff_uMode _ _).of_le le_top).contDiffOn
    ((contDiff_uMode _ _).of_le le_top).contDiffOn
    hu2_cd hu2_cd
    (fun x _ y _ ↦ ?_) (fun x _ y _ ↦ ?_) (fun x _ y _ ↦ ?_) (fun x _ y _ ↦ ?_)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · rw [hf1_deriv hw1F x, hu_deriv hepsF y]
    have hmul := congrArg (d.alphaBar * ·) hdisp1F
    field_simp [ha] at hmul
    linear_combination -f1F x * u1F y * hmul
  · rw [hf1_deriv hw1G x, hu_deriv hepsG y]
    have hmul := congrArg (d.alphaBar * ·) hdisp1G
    field_simp [ha] at hmul
    linear_combination -f1G x * u1G y * hmul
  · rw [hf2_deriv x, hu2_deriv hepsF y]
    linear_combination -f2F x * u2F y * hdisp2F
  · rw [hf2_deriv x, hu2_deriv hepsG y]
    linear_combination -f2G x * u2G y * hdisp2G
  · rw [derivWithin_Icc_of_hasDerivAt hx1 (left_mem_Icc.2 hx1.le)
      ((contDiff_f1Mode _ _).differentiable (by simp) 0).hasDerivAt,
      deriv_f1Mode_zero sp.biABar w1F hw1F]
  · rw [derivWithin_Icc_of_hasDerivAt hx1 (left_mem_Icc.2 hx1.le)
      ((contDiff_f1Mode _ _).differentiable (by simp) 0).hasDerivAt,
      deriv_f1Mode_zero sp.biABar w1G hw1G]
  · rw [derivWithin_Icc_of_hasDerivAt hx2 (right_mem_Icc.2 hx2.le)
      ((contDiff_f2Mode _ _ _).differentiable (by simp) 1).hasDerivAt]
    have hsub := deriv_f2Mode_one_sub_biBBar sp.biBBar w2F
      (a2Coeff w2F d.x1Bar j1F j2F) (b2Coeff w2F d.x1Bar j1F j2F)
    dsimp only at hlonF; rw [hlonF] at hsub
    exact sub_eq_zero.mp hsub
  · rw [derivWithin_Icc_of_hasDerivAt hx2 (right_mem_Icc.2 hx2.le)
      ((contDiff_f2Mode _ _ _).differentiable (by simp) 1).hasDerivAt]
    have hsub := deriv_f2Mode_one_sub_biBBar sp.biBBar w2G
      (a2Coeff w2G d.x1Bar j1G j2G) (b2Coeff w2G d.x1Bar j1G j2G)
    dsimp only at hlonG; rw [hlonG] at hsub
    exact sub_eq_zero.mp hsub
  · rw [derivWithin_Icc_of_hasDerivAt hw (left_mem_Icc.2 hw.le)
      ((contDiff_uMode _ _).differentiable (by simp) 0).hasDerivAt,
      deriv_uMode_zero sp.bi10Bar epsF hepsF]
  · rw [derivWithin_Icc_of_hasDerivAt hw (right_mem_Icc.2 hw.le)
      ((contDiff_uMode _ _).differentiable (by simp) d.wBar).hasDerivAt,
      deriv_uMode_wBar hepsF hlatF]
  · rw [derivWithin_Icc_of_hasDerivAt hw (left_mem_Icc.2 hw.le)
      ((contDiff_uMode _ _).differentiable (by simp) 0).hasDerivAt,
      deriv_uMode_zero sp.bi10Bar epsG hepsG]
  · rw [derivWithin_Icc_of_hasDerivAt hw (right_mem_Icc.2 hw.le)
      ((contDiff_uMode _ _).differentiable (by simp) d.wBar).hasDerivAt,
      deriv_uMode_wBar hepsG hlatG]
  · rw [derivWithin_Icc_of_hasDerivAt hw (left_mem_Icc.2 hw.le) (hd_u2 epsF 0),
      deriv_uMode_zero sp.bi10Bar epsF hepsF, ← hlat_eq.1]
    simp only [u2F, Pi.smul_apply, smul_eq_mul]; ring
  · rw [derivWithin_Icc_of_hasDerivAt hw (right_mem_Icc.2 hw.le) (hd_u2 epsF d.wBar),
      deriv_uMode_wBar hepsF hlatF, ← hlat_eq.2]
    simp only [u2F, Pi.smul_apply, smul_eq_mul]; ring
  · rw [derivWithin_Icc_of_hasDerivAt hw (left_mem_Icc.2 hw.le) (hd_u2 epsG 0),
      deriv_uMode_zero sp.bi10Bar epsG hepsG, ← hlat_eq.1]
    simp only [u2G, Pi.smul_apply, smul_eq_mul]; ring
  · rw [derivWithin_Icc_of_hasDerivAt hw (right_mem_Icc.2 hw.le) (hd_u2 epsG d.wBar),
      deriv_uMode_wBar hepsG hlatG, ← hlat_eq.2]
    simp only [u2G, Pi.smul_apply, smul_eq_mul]; ring
  · rw [derivWithin_Icc_of_hasDerivAt hx1 (right_mem_Icc.2 hx1.le)
      ((contDiff_f1Mode _ _).differentiable (by simp) d.x1Bar).hasDerivAt]
    dsimp only [f2F, f1F]
    rw [f2Mode_interface_val w2F d.x1Bar j1F j2F,
      ← interfaceValJ1_eq_deriv si sp.biABar w1F d.x1Bar hw1F]
  · rw [derivWithin_Icc_of_hasDerivAt hx2 (left_mem_Icc.2 hx2.le)
        ((contDiff_f2Mode _ _ _).differentiable (by simp) d.x1Bar).hasDerivAt,
      derivWithin_Icc_of_hasDerivAt hx1 (right_mem_Icc.2 hx1.le)
        ((contDiff_f1Mode _ _).differentiable (by simp) d.x1Bar).hasDerivAt]
    dsimp only [f2F, f1F]
    rw [deriv_f2Mode_interface_flux hw2F d.x1Bar j1F j2F,
      ← interfaceFluxJ2_eq_deriv si sp.biABar w1F d.x1Bar hw1F]
  · rw [derivWithin_Icc_of_hasDerivAt hx1 (right_mem_Icc.2 hx1.le)
      ((contDiff_f1Mode _ _).differentiable (by simp) d.x1Bar).hasDerivAt]
    dsimp only [f2G, f1G]
    rw [f2Mode_interface_val w2G d.x1Bar j1G j2G,
      ← interfaceValJ1_eq_deriv si sp.biABar w1G d.x1Bar hw1G]
  · rw [derivWithin_Icc_of_hasDerivAt hx2 (left_mem_Icc.2 hx2.le)
        ((contDiff_f2Mode _ _ _).differentiable (by simp) d.x1Bar).hasDerivAt,
      derivWithin_Icc_of_hasDerivAt hx1 (right_mem_Icc.2 hx1.le)
        ((contDiff_f1Mode _ _).differentiable (by simp) d.x1Bar).hasDerivAt]
    dsimp only [f2G, f1G]
    rw [deriv_f2Mode_interface_flux hw2G d.x1Bar j1G j2G,
      ← interfaceFluxJ2_eq_deriv si sp.biABar w1G d.x1Bar hw1G]

/-- Orthogonality of explicit eigenmodes induced by `(ε, λ)` roots via `omega1` and `omega2`
(`\eqref{Omegas}`, `\eqref{CondOrtogonalidad}`). -/
theorem bilayerInner_omegaModes_eq_zero_of_ne (d : DimlessCoefficients)
    (hpe : d.pe1 1 = d.alphaBar * d.pe2 1) (hcomp : hasCompatibleLateralBiot d)
    {q : ℝ} (hq : q ≠ 0) {epsF lamF epsG lamG : ℝ}
    (hepsF : epsF ≠ 0) (hepsG : epsG ≠ 0)
    (hlam1F : 0 < (lamF ^ 2 + (mkShiftedCoefficients d).psi1) / d.alphaBar - epsF ^ 2)
    (hlam2F : 0 < lamF ^ 2 + (mkShiftedCoefficients d).psi2 - epsF ^ 2)
    (hlam1G : 0 < (lamG ^ 2 + (mkShiftedCoefficients d).psi1) / d.alphaBar - epsG ^ 2)
    (hlam2G : 0 < lamG ^ 2 + (mkShiftedCoefficients d).psi2 - epsG ^ 2)
    (hlatF : lateralEigenEq (mkShiftedCoefficients d).bi10Bar
      (mkShiftedCoefficients d).bi1wBar d.wBar epsF = 0)
    (hlatG : lateralEigenEq (mkShiftedCoefficients d).bi10Bar
      (mkShiftedCoefficients d).bi1wBar d.wBar epsG = 0)
    (hlonF :
      let sp := mkShiftedCoefficients d; let si := mkScaledInterface sp q
      let w1 := omega1 d sp lamF epsF; let w2 := omega2 sp lamF epsF
      let j1 := interfaceValJ1 si sp.biABar w1 d.x1Bar
      let j2 := interfaceFluxJ2 si sp.biABar w1 d.x1Bar
      longitudinalEigenEq sp.biBBar w2 (a2Coeff w2 d.x1Bar j1 j2)
        (b2Coeff w2 d.x1Bar j1 j2) = 0)
    (hlonG :
      let sp := mkShiftedCoefficients d; let si := mkScaledInterface sp q
      let w1 := omega1 d sp lamG epsG; let w2 := omega2 sp lamG epsG
      let j1 := interfaceValJ1 si sp.biABar w1 d.x1Bar
      let j2 := interfaceFluxJ2 si sp.biABar w1 d.x1Bar
      longitudinalEigenEq sp.biBBar w2 (a2Coeff w2 d.x1Bar j1 j2)
        (b2Coeff w2 d.x1Bar j1 j2) = 0)
    (hlam : lamF ^ 2 ≠ lamG ^ 2) :
    let sp := mkShiftedCoefficients d; let si := mkScaledInterface sp q
    let w1F := omega1 d sp lamF epsF; let w2F := omega2 sp lamF epsF
    let w1G := omega1 d sp lamG epsG; let w2G := omega2 sp lamG epsG
    let j1F := interfaceValJ1 si sp.biABar w1F d.x1Bar
    let j2F := interfaceFluxJ2 si sp.biABar w1F d.x1Bar
    let j1G := interfaceValJ1 si sp.biABar w1G d.x1Bar
    let j2G := interfaceFluxJ2 si sp.biABar w1G d.x1Bar
    let f1F := f1Mode sp.biABar w1F
    let f2F := f2Mode (a2Coeff w2F d.x1Bar j1F j2F) (b2Coeff w2F d.x1Bar j1F j2F) w2F
    let f1G := f1Mode sp.biABar w1G
    let f2G := f2Mode (a2Coeff w2G d.x1Bar j1G j2G) (b2Coeff w2G d.x1Bar j1G j2G) w2G
    let u1F := uMode sp.bi10Bar epsF; let u2F := q • u1F
    let u1G := uMode sp.bi10Bar epsG; let u2G := q • u1G
    bilayerInner (bilayerWeight d sp) d.x1Bar d.wBar
      (fun x y ↦ f1F x * u1F y) (fun x y ↦ f2F x * u2F y)
      (fun x y ↦ f1G x * u1G y) (fun x y ↦ f2G x * u2G y) = 0 := by
  intro sp si w1F w2F w1G w2G
  dsimp only [w1F, w2F, w1G, w2G]
  have hw1F : omega1 d sp lamF epsF ≠ 0 := by
    rw [omega1_apply]; exact (Real.sqrt_pos.mpr hlam1F).ne'
  have hw1G : omega1 d sp lamG epsG ≠ 0 := by
    rw [omega1_apply]; exact (Real.sqrt_pos.mpr hlam1G).ne'
  have hw2F : omega2 sp lamF epsF ≠ 0 := by
    rw [omega2_apply]; exact (Real.sqrt_pos.mpr hlam2F).ne'
  have hw2G : omega2 sp lamG epsG ≠ 0 := by
    rw [omega2_apply]; exact (Real.sqrt_pos.mpr hlam2G).ne'
  have hd1F : omega1 d sp lamF epsF ^ 2 + epsF ^ 2 = (lamF ^ 2 + sp.psi1) / d.alphaBar := by
    rw [omega1_apply, Real.sq_sqrt hlam1F.le]; ring
  have hd2F : omega2 sp lamF epsF ^ 2 + epsF ^ 2 = lamF ^ 2 + sp.psi2 := by
    rw [omega2_apply, Real.sq_sqrt hlam2F.le]; ring
  have hd1G : omega1 d sp lamG epsG ^ 2 + epsG ^ 2 = (lamG ^ 2 + sp.psi1) / d.alphaBar := by
    rw [omega1_apply, Real.sq_sqrt hlam1G.le]; ring
  have hd2G : omega2 sp lamG epsG ^ 2 + epsG ^ 2 = lamG ^ 2 + sp.psi2 := by
    rw [omega2_apply, Real.sq_sqrt hlam2G.le]; ring
  exact bilayerInner_modes_eq_zero_of_ne d hpe hcomp hq hepsF hepsG hw1F hw1G hw2F hw2G
    hd1F hd2F hd1G hd2G hlatF hlatG hlonF hlonG hlam

private theorem bilayerInner_normSq_pos_of_left {w1 x1Bar wBar : ℝ}
    (hw1 : 0 < w1) (hx1 : 0 < x1Bar) (hx2 : x1Bar < 1) (hw : 0 < wBar)
    {f1 f2 u1 u2 : ℝ → ℝ} (hf1c : ContinuousOn (fun x ↦ f1 x * f1 x) (Set.Icc 0 x1Bar))
    (hu1c : ContinuousOn (fun y ↦ u1 y * u1 y) (Set.Icc 0 wBar))
    (hf1_0 : 0 < f1 0 * f1 0) (hu1_0 : 0 < u1 0 * u1 0) :
    0 < bilayerInner w1 x1Bar wBar (fun x y ↦ f1 x * u1 y) (fun x y ↦ f2 x * u2 y)
      (fun x y ↦ f1 x * u1 y) (fun x y ↦ f2 x * u2 y) := by
  rw [bilayerInner_separable]
  have hIx1 : 0 < ∫ x in (0 : ℝ)..x1Bar, f1 x * f1 x :=
    intervalIntegral.integral_pos hx1 hf1c (fun x _ ↦ mul_self_nonneg _)
      ⟨0, left_mem_Icc.2 hx1.le, hf1_0⟩
  have hIy1 : 0 < ∫ y in (0 : ℝ)..wBar, u1 y * u1 y :=
    intervalIntegral.integral_pos hw hu1c (fun y _ ↦ mul_self_nonneg _)
      ⟨0, left_mem_Icc.2 hw.le, hu1_0⟩
  have hIx2 : 0 ≤ ∫ x in x1Bar..1, f2 x * f2 x :=
    intervalIntegral.integral_nonneg hx2.le fun x _ ↦ mul_self_nonneg _
  have hIy2 : 0 ≤ ∫ y in (0 : ℝ)..wBar, u2 y * u2 y :=
    intervalIntegral.integral_nonneg hw.le fun y _ ↦ mul_self_nonneg _
  positivity

/-- Strict positivity of the weighted bilayer squared norm of any explicit eigenmode
`(f1Mode, f2Mode, uMode)` with `q = 1` whenever `bilayerWeight d sp > 0`. -/
theorem bilayerInner_modes_normSq_pos (d : DimlessCoefficients) (sp : ShiftedCoefficients)
    (hw : 0 < bilayerWeight d sp) (w1 eps A2 B2 w2 : ℝ) :
    let f1 := f1Mode sp.biABar w1
    let f2 := f2Mode A2 B2 w2
    let u := uMode sp.bi10Bar eps
    0 < bilayerInner (bilayerWeight d sp) d.x1Bar d.wBar
      (fun x y ↦ f1 x * u y) (fun x y ↦ f2 x * u y)
      (fun x y ↦ f1 x * u y) (fun x y ↦ f2 x * u y) := by
  intro f1 f2 u
  have hf1c : ContinuousOn (fun x ↦ f1 x * f1 x) (Set.Icc 0 d.x1Bar) :=
    ((contDiff_f1Mode sp.biABar w1).continuous.mul
      (contDiff_f1Mode sp.biABar w1).continuous).continuousOn
  have huc : ContinuousOn (fun y ↦ u y * u y) (Set.Icc 0 d.wBar) :=
    ((contDiff_uMode sp.bi10Bar eps).continuous.mul
      (contDiff_uMode sp.bi10Bar eps).continuous).continuousOn
  have hf1_0 : 0 < f1 0 * f1 0 := by simp [f1, f1Mode_eq_uMode]
  have hu_0 : 0 < u 0 * u 0 := by simp [u]
  exact bilayerInner_normSq_pos_of_left hw d.x1Bar_pos d.x1Bar_lt_one d.wBar_pos
    hf1c huc hf1_0 hu_0

/-- Strict positivity of the weighted bilayer squared norm for scaled layer-2 lateral mode
`u₂ = q • u₁` whenever `bilayerWeight d sp > 0`. -/
theorem bilayerInner_modes_normSq_pos_scaled (d : DimlessCoefficients) (sp : ShiftedCoefficients)
    (hw : 0 < bilayerWeight d sp) (w1 eps A2 B2 w2 q : ℝ) :
    let f1 := f1Mode sp.biABar w1
    let f2 := f2Mode A2 B2 w2
    let u1 := uMode sp.bi10Bar eps
    let u2 := q • u1
    0 < bilayerInner (bilayerWeight d sp) d.x1Bar d.wBar
      (fun x y ↦ f1 x * u1 y) (fun x y ↦ f2 x * u2 y)
      (fun x y ↦ f1 x * u1 y) (fun x y ↦ f2 x * u2 y) := by
  intro f1 f2 u1 u2
  have hf1c : ContinuousOn (fun x ↦ f1 x * f1 x) (Set.Icc 0 d.x1Bar) :=
    ((contDiff_f1Mode sp.biABar w1).continuous.mul
      (contDiff_f1Mode sp.biABar w1).continuous).continuousOn
  have huc : ContinuousOn (fun y ↦ u1 y * u1 y) (Set.Icc 0 d.wBar) :=
    ((contDiff_uMode sp.bi10Bar eps).continuous.mul
      (contDiff_uMode sp.bi10Bar eps).continuous).continuousOn
  have hf1_0 : 0 < f1 0 * f1 0 := by simp [f1, f1Mode_eq_uMode]
  have hu_0 : 0 < u1 0 * u1 0 := by simp [u1]
  exact bilayerInner_normSq_pos_of_left hw d.x1Bar_pos d.x1Bar_lt_one d.wBar_pos
    hf1c huc hf1_0 hu_0

end Papers.arxiv_2511_07453
