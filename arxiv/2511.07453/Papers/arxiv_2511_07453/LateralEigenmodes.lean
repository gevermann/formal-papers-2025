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

public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2511_07453.BilayerProblem

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Lateral Eigenmodes and Compatibility Condition

Formalizes the lateral separation-of-variables problem of Section 3.2 (`\eqref{fs}`–`\eqref{us}`,
`\eqref{AutoVal_y}`–`\eqref{par}`) of Umbricht, Rubio, and Tarzia (`arXiv:2511.07453v1`):
lateral Biot compatibility (`h₁ / κ₁ = h₂ / κ₂`), Erratum 2 refuting universal proportionality
`u₂ = q u₁`, explicit lateral eigenfunctions `uMode`, and existence of infinitely many positive
lateral eigenvalues.

## Main declarations

* `Papers.arxiv_2511_07453.hasCompatibleLateralBiot`,
  `Papers.arxiv_2511_07453.hasCompatibleLateralBiot_iff_dim`,
  `Papers.arxiv_2511_07453.equal_lateral_biot_iff`: compatibility `Bi₁ = κ̄ * Bi₂`.
* `Papers.arxiv_2511_07453.ScaledInterface`,
  `Papers.arxiv_2511_07453.mkScaledInterface`: scaled interface coefficients `\eqref{par}`.
* `Papers.arxiv_2511_07453.lateralEigenEq`, `Papers.arxiv_2511_07453.uMode`,
  `Papers.arxiv_2511_07453.exists_infinite_pos_lateralEigenvalues`: lateral eigenproblem.
* `Papers.arxiv_2511_07453.erratum_proportionality_counterexample`: refutes `\eqref{par}`–
  `\eqref{us}` when `h₁ / κ₁ ≠ h₂ / κ₂`.

## Source correspondence & errata

- `Paper_GUDRDT_5NOV2025.tex`, Section 3 (`\label{fs}`–`\label{AutoVal_y}`).
- Erratum 2 (`Paper_GUDRDT_5NOV2025.tex:501-535`): assuming `u₂ = q u₁` on `(0, w̄)` forces
  `Bī_{1,0} = Bī_{2,0}` (`h₁ / κ₁ = h₂ / κ₂`), refuted by
  `erratum_proportionality_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_07453

open Filter Set TopologicalSpace

/-! ### 1. Lateral Compatibility Condition and Scaled Interface Parameters -/

/-- Dimensionless lateral compatibility condition `Bi₁ = κ̄ Bi₂` (`h₁ / κ₁ = h₂ / κ₂`). -/
def hasCompatibleLateralBiot (d : DimlessCoefficients) : Prop := d.bi1 = d.kappaBar * d.bi2

theorem hasCompatibleLateralBiot_def (d : DimlessCoefficients) :
    hasCompatibleLateralBiot d ↔ d.bi1 = d.kappaBar * d.bi2 := Iff.rfl

/-- Characterization of `hasCompatibleLateralBiot` in dimensional variables: `h₁/κ₁ = h₂/κ₂`. -/
theorem hasCompatibleLateralBiot_iff_dim (g : BilayerGeometry) (L1 L2 : ThermalLayer)
    (bc : BilayerConvection) :
    hasCompatibleLateralBiot (mkDimlessCoefficients g L1 L2 bc) ↔
      bc.h1 / L1.kappa = bc.h2 / L2.kappa := by
  rw [hasCompatibleLateralBiot_def, mkDimlessCoefficients_bi1, mkDimlessCoefficients_kappaBar,
    mkDimlessCoefficients_bi2]
  have hx2 := g.x2_ne_zero; have hk1 := L1.kappa_ne_zero; have hk2 := L2.kappa_ne_zero
  constructor <;> intro h <;> field_simp [hx2, hk1, hk2] at h ⊢ <;> nlinarith

/-- Under `Pe₁^y = ᾱ Pe₂^y`, shifted lateral Biot numbers match iff
`hasCompatibleLateralBiot d`. -/
theorem equal_lateral_biot_iff (d : DimlessCoefficients) (hpe : d.pe1 1 = d.alphaBar * d.pe2 1) :
    let sp := mkShiftedCoefficients d
    (sp.bi10Bar = sp.bi20Bar ∧ sp.bi1wBar = sp.bi2wBar) ↔ hasCompatibleLateralBiot d := by
  intro sp
  have ha := d.alphaBar_pos.ne'; have hk := d.kappaBar_pos.ne'
  have hpe' : d.pe1 1 / d.alphaBar - 1 / (2 * d.alphaBar) * d.pe1 1 =
      d.pe2 1 - 1 / 2 * d.pe2 1 := by rw [hpe]; field_simp [ha]
  simp only [sp, mkShiftedCoefficients_bi10Bar, mkShiftedCoefficients_bi20Bar,
    mkShiftedCoefficients_bi1wBar, mkShiftedCoefficients_bi2wBar, mkShiftedCoefficients_chi1,
    mkShiftedCoefficients_chi2, DimlessCoefficients.bi10Star_eq, DimlessCoefficients.bi20Star_eq,
    DimlessCoefficients.bi1wStar_eq, DimlessCoefficients.bi2wStar_eq, PiLp.smul_apply,
    smul_eq_mul, hasCompatibleLateralBiot_def]
  refine ⟨fun ⟨h0, _⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hdiv : d.bi1 / d.kappaBar = d.bi2 := by linear_combination h0 - hpe'
    field_simp [hk] at hdiv; linarith
  · have hdiv : d.bi1 / d.kappaBar = d.bi2 := by rw [h]; field_simp [hk]
    exact ⟨by linear_combination hpe' + hdiv, by linear_combination hpe' - hdiv⟩

/-- Scaled interface transmission coefficients `(φ̄, μ̄, η̄, ϕ̄)` from `\eqref{par}`. -/
@[ext]
structure ScaledInterface where
  /-- Scaled jump value coefficient `φ̄ = φ / q`. -/
  phiBar : ℝ
  /-- Scaled jump slope coefficient `μ̄ = μ / q`. -/
  muBar : ℝ
  /-- Scaled flux value coefficient `η̄ = η / q`. -/
  etaBar : ℝ
  /-- Scaled flux slope coefficient `ϕ̄ = ϕ / q`. -/
  varphiBar : ℝ

/-- Construct scaled interface parameters `(φ / q, μ / q, η / q, ϕ / q)` (`\eqref{par}`). -/
def mkScaledInterface (sp : ShiftedCoefficients) (q : ℝ) : ScaledInterface where
  phiBar := sp.phi / q; muBar := sp.mu / q; etaBar := sp.eta / q; varphiBar := sp.varphi / q

theorem mkScaledInterface_def (sp : ShiftedCoefficients) (q : ℝ) :
    mkScaledInterface sp q = ⟨sp.phi / q, sp.mu / q, sp.eta / q, sp.varphi / q⟩ := by rfl
@[simp] theorem mkScaledInterface_phiBar (sp : ShiftedCoefficients) (q : ℝ) :
    (mkScaledInterface sp q).phiBar = sp.phi / q := by rfl
@[simp] theorem mkScaledInterface_muBar (sp : ShiftedCoefficients) (q : ℝ) :
    (mkScaledInterface sp q).muBar = sp.mu / q := by rfl
@[simp] theorem mkScaledInterface_etaBar (sp : ShiftedCoefficients) (q : ℝ) :
    (mkScaledInterface sp q).etaBar = sp.eta / q := by rfl
@[simp] theorem mkScaledInterface_varphiBar (sp : ShiftedCoefficients) (q : ℝ) :
    (mkScaledInterface sp q).varphiBar = sp.varphi / q := by rfl

/-! ### 2. Lateral Eigenvalue Equation and Eigenmodes -/

/-- Lateral Sturm-Liouville characteristic function
`(ε² + a b) sin(ε w̄) - ε (a - b) cos(ε w̄)` (`\eqref{AutoVal_y}`). -/
def lateralEigenEq (a b wBar eps : ℝ) : ℝ :=
  (eps ^ 2 + a * b) * Real.sin (eps * wBar) - eps * (a - b) * Real.cos (eps * wBar)

theorem lateralEigenEq_def : lateralEigenEq = fun a b wBar eps ↦
    (eps ^ 2 + a * b) * Real.sin (eps * wBar) - eps * (a - b) * Real.cos (eps * wBar) := by rfl
@[simp] theorem lateralEigenEq_apply (a b wBar eps : ℝ) : lateralEigenEq a b wBar eps =
    (eps ^ 2 + a * b) * Real.sin (eps * wBar) - eps * (a - b) * Real.cos (eps * wBar) := by rfl

/-- Equivalence between `lateralEigenEq = 0` and `\eqref{AutoVal_y}` away from poles. -/
theorem lateralEigenEq_eq_zero_iff_tan {a b wBar eps : ℝ} (hcos : Real.cos (eps * wBar) ≠ 0)
    (hden : eps ^ 2 + a * b ≠ 0) :
    lateralEigenEq a b wBar eps = 0 ↔
      Real.tan (eps * wBar) = eps * (a - b) / (eps ^ 2 + a * b) := by
  rw [lateralEigenEq_apply, Real.tan_eq_sin_div_cos, div_eq_div_iff hcos hden]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Lateral eigenfunction `u(ȳ) = cos(ε ȳ) + (a / ε) sin(ε ȳ)` from `\eqref{us}`. -/
def uMode (a eps yBar : ℝ) : ℝ := Real.cos (eps * yBar) + (a / eps) * Real.sin (eps * yBar)

theorem uMode_def : uMode = fun a eps yBar ↦
    Real.cos (eps * yBar) + (a / eps) * Real.sin (eps * yBar) := by rfl
@[simp] theorem uMode_apply (a eps yBar : ℝ) :
    uMode a eps yBar = Real.cos (eps * yBar) + (a / eps) * Real.sin (eps * yBar) := by rfl
theorem uMode_zero (a eps : ℝ) : uMode a eps 0 = 1 := by simp

/-- Smoothness of `uMode a eps` on `ℝ`. -/
theorem contDiff_uMode (a eps : ℝ) : ContDiff ℝ ⊤ (uMode a eps) := by
  rw [uMode_def]; exact (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).add
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))

/-- First derivative of `uMode a eps` when `ε ≠ 0`. -/
theorem hasDerivAt_uMode (a eps yBar : ℝ) (heps : eps ≠ 0) :
    HasDerivAt (uMode a eps) (-eps * Real.sin (eps * yBar) + a * Real.cos (eps * yBar)) yBar := by
  rw [uMode_def]
  have harg : HasDerivAt (fun y ↦ eps * y) eps yBar := by
    simpa using (hasDerivAt_id yBar).const_mul eps
  convert harg.cos.add (harg.sin.const_mul (a / eps)) using 1; field_simp [heps]

/-- Value of `deriv (uMode a eps)` when `ε ≠ 0`. -/
theorem deriv_uMode (a eps yBar : ℝ) (heps : eps ≠ 0) :
    deriv (uMode a eps) yBar = -eps * Real.sin (eps * yBar) + a * Real.cos (eps * yBar) :=
  (hasDerivAt_uMode a eps yBar heps).deriv

/-- Second-derivative ODE `u'' = -ε² u` for `uMode` when `ε ≠ 0`. -/
theorem hasDerivAt_deriv_uMode (a eps yBar : ℝ) (heps : eps ≠ 0) :
    HasDerivAt (deriv (uMode a eps)) (-eps ^ 2 * uMode a eps yBar) yBar := by
  rw [show deriv (uMode a eps) = fun y ↦ -eps * Real.sin (eps * y) + a * Real.cos (eps * y) from
    funext fun y ↦ deriv_uMode a eps y heps]
  have harg : HasDerivAt (fun y ↦ eps * y) eps yBar := by
    simpa using (hasDerivAt_id yBar).const_mul eps
  convert (harg.sin.const_mul (-eps)).add (harg.cos.const_mul a) using 1
  rw [uMode_apply]; field_simp [heps]; ring

/-- Bottom lateral Robin boundary condition `u'(0) = a * u(0)`. -/
theorem deriv_uMode_zero (a eps : ℝ) (heps : eps ≠ 0) :
    deriv (uMode a eps) 0 = a * uMode a eps 0 := by simp [deriv_uMode a eps 0 heps]

/-- Top lateral Robin boundary condition `u'(w̄) = b * u(w̄)` at a lateral eigenvalue. -/
theorem deriv_uMode_wBar {a b wBar eps : ℝ} (heps : eps ≠ 0)
    (heig : lateralEigenEq a b wBar eps = 0) :
    deriv (uMode a eps) wBar = b * uMode a eps wBar := by
  rw [deriv_uMode a eps wBar heps, uMode_apply]; rw [lateralEigenEq_apply] at heig
  apply sub_eq_zero.mp; field_simp [heps]; linear_combination -heig

private theorem eqOn_Icc_of_eqOn_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (heq : Set.EqOn f g (Set.Ioo a b)) : Set.EqOn f g (Set.Icc a b) := fun x hx ↦ by
  have := mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hab.ne]; exact hx)
  exact tendsto_nhds_unique (((hf x hx).mono_left (nhdsWithin_mono x
    Set.Ioo_subset_Icc_self)).congr' (eventually_nhdsWithin_of_forall heq))
    ((hg x hx).mono_left (nhdsWithin_mono x Set.Ioo_subset_Icc_self))

private theorem eq_const_Icc_of_derivWithin_oo_zero {f : ℝ → ℝ} {wBar : ℝ} (hw : 0 < wBar)
    (hcd : ContDiffOn ℝ 1 f (Set.Icc 0 wBar))
    (hd0 : ∀ y ∈ Set.Ioo 0 wBar, derivWithin f (Set.Icc 0 wBar) y = 0) :
    ∀ y ∈ Set.Icc 0 wBar, f y = f 0 := fun y hy ↦ by
  have hdiff := hcd.differentiableOn (by simp)
  have hd_zero := eqOn_Icc_of_eqOn_Ioo hw
    ((hcd.derivWithin (m := 0) (uniqueDiffOn_Icc hw) (by norm_num)).continuousOn)
    continuousOn_const hd0
  refine (convex_Icc 0 wBar).is_const_of_fderivWithin_eq_zero hdiff (fun z hz ↦ ?_) hy
    (left_mem_Icc.2 hw.le)
  rw [(hdiff z hz).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hw z hz),
    hd_zero hz]; simp

private theorem lateral_energy_eq_zero_of_ode {u : ℝ → ℝ} {wBar eps bi0 : ℝ} (hw : 0 < wBar)
    (hcd : ContDiffOn ℝ 2 u (Set.Icc 0 wBar))
    (hode : ∀ y ∈ Set.Ioo 0 wBar, deriv (deriv u) y + eps ^ 2 * u y = 0)
    (h0 : u 0 = 0) (hd0 : derivWithin u (Set.Icc 0 wBar) 0 = bi0 * u 0) :
    ∀ y ∈ Set.Icc 0 wBar, u y = 0 := by
  have hsub : Set.Ioo 0 wBar ⊆ Set.Icc 0 wBar := Set.Ioo_subset_Icc_self
  have ho : ∀ z ∈ Set.Ioo 0 wBar, Set.Icc 0 wBar ∈ nhds z :=
    fun z hz ↦ mem_nhds_iff.2 ⟨Set.Ioo 0 wBar, hsub, isOpen_Ioo, hz⟩
  have hu_diff := hcd.differentiableOn (by simp)
  let u' := derivWithin u (Set.Icc 0 wBar)
  have hcd' : ContDiffOn ℝ 1 u' (Set.Icc 0 wBar) :=
    hcd.derivWithin (uniqueDiffOn_Icc hw) (by norm_num)
  have hu'_diff := hcd'.differentiableOn (by simp)
  have hu''_oo : ∀ y ∈ Set.Ioo 0 wBar, derivWithin u' (Set.Icc 0 wBar) y = deriv (deriv u) y :=
    fun y hy ↦ by
      have hev : u' =ᶠ[nhds y] deriv u := by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
        have hdz := ((hu_diff z (hsub hz)).differentiableAt (ho z hz)).hasDerivAt
        exact hdz.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hw z (hsub hz))
      have hdy := ((hu'_diff y (hsub hy)).differentiableAt (ho y hy)).hasDerivAt
      rw [hdy.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hw y (hsub hy)), hev.deriv_eq]
  have hu'0 : u' 0 = 0 := by simp [u', hd0, h0]
  let E : ℝ → ℝ := fun y ↦ u' y ^ 2 + eps ^ 2 * u y ^ 2
  have hE_const := eq_const_Icc_of_derivWithin_oo_zero hw
    ((hcd'.pow 2).add (contDiffOn_const.mul ((hcd.of_le (by norm_num)).pow 2))) fun y hy ↦ by
      have h1 := (hu'_diff y (hsub hy)).hasDerivWithinAt
      have h2 := (hu_diff y (hsub hy)).hasDerivWithinAt
      have hE_hd : HasDerivWithinAt E
          (2 * u' y * derivWithin u' (Set.Icc 0 wBar) y + 2 * eps ^ 2 * u y * u' y)
          (Set.Icc 0 wBar) y :=
        (((h1.mul h1).add ((h2.mul h2).const_mul (eps ^ 2))).congr
          (fun z _ ↦ by simp [E, sq]) (by simp [E, sq])).congr_deriv (by dsimp only [u']; ring)
      rw [hE_hd.derivWithin (uniqueDiffOn_Icc hw y (hsub hy)), hu''_oo y hy]
      linear_combination 2 * u' y * hode y hy
  by_cases heps : eps = 0
  · exact fun y hy ↦ ((eq_const_Icc_of_derivWithin_oo_zero hw (hcd.of_le (by norm_num))
      fun z hz ↦ sq_eq_zero_iff.mp <| by
        simpa [E, heps, hu'0, h0] using hE_const z (hsub hz)) y hy).trans h0
  · intro y hy
    have hEy : u' y ^ 2 + eps ^ 2 * u y ^ 2 = 0 := (hE_const y hy).trans (by simp [hu'0, h0])
    have hsq : eps ^ 2 * u y ^ 2 = 0 := by
      linarith [sq_nonneg (u' y), mul_nonneg (sq_nonneg eps) (sq_nonneg (u y))]
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_left (pow_ne_zero 2 heps))

/-- **Erratum 2 Counterexample** (`\eqref{fs}`, `\eqref{par}`, `\eqref{us}`): on incompatible
parameters (`κ₁ = 1, κ₂ = 2, h₁ = h₂ = 1, β = 0`), for every `q ≠ 0`, `uMode` fails `u₂ = q u₁`
and any `C²` ODE solution satisfying `y = 0` BCs and `u₂ = q u₁` on `(0, w̄)` vanishes on
`[0, w̄]`. -/
theorem erratum_proportionality_counterexample :
    ∃ (g : BilayerGeometry) (L1 L2 : ThermalLayer) (bc : BilayerConvection),
      let d := mkDimlessCoefficients g L1 L2 bc
      let sp := mkShiftedCoefficients d
      d.pe1 1 = d.alphaBar * d.pe2 1 ∧ ¬hasCompatibleLateralBiot d ∧
      0 ≤ bc.hA ∧ 0 ≤ bc.hB ∧ 0 ≤ bc.h1 ∧ 0 ≤ bc.h2 ∧ 0 ≤ bc.R ∧
      ∀ q : ℝ, q ≠ 0 →
        (∀ eps1 eps2 : ℝ, eps1 ≠ 0 → eps2 ≠ 0 →
          ¬∀ y ∈ Set.Ioo 0 d.wBar, uMode sp.bi20Bar eps2 y = q * uMode sp.bi10Bar eps1 y) ∧
        (∀ (u1 u2 : ℝ → ℝ) (eps1 eps2 : ℝ),
          ContDiffOn ℝ 2 u1 (Set.Icc 0 d.wBar) → ContDiffOn ℝ 2 u2 (Set.Icc 0 d.wBar) →
          (∀ y ∈ Set.Ioo 0 d.wBar, deriv (deriv u1) y + eps1 ^ 2 * u1 y = 0) →
          (∀ y ∈ Set.Ioo 0 d.wBar, deriv (deriv u2) y + eps2 ^ 2 * u2 y = 0) →
          derivWithin u1 (Set.Icc 0 d.wBar) 0 = sp.bi10Bar * u1 0 →
          derivWithin u2 (Set.Icc 0 d.wBar) 0 = sp.bi20Bar * u2 0 →
          (∀ y ∈ Set.Ioo 0 d.wBar, u2 y = q * u1 y) →
          ∀ y ∈ Set.Icc 0 d.wBar, u1 y = 0 ∧ u2 y = 0) := by
  let g : BilayerGeometry := ⟨1 / 2, 1, 1, by norm_num, by norm_num, by norm_num⟩
  let L1 : ThermalLayer := ⟨1, 1, 1, 1, 0, pt 0 0,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  let L2 : ThermalLayer := ⟨1, 2, 1, 2, 0, pt 0 0,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  let bc : BilayerConvection := ⟨0, 0, 1, 1, 0⟩
  let d := mkDimlessCoefficients g L1 L2 bc; let sp := mkShiftedCoefficients d
  have hpe1 : d.pe1 1 = 0 := by rw [mkDimlessCoefficients_pe1, PiLp.smul_apply]; simp [L1]
  have hpe2 : d.pe2 1 = 0 := by rw [mkDimlessCoefficients_pe2, PiLp.smul_apply]; simp [L2]
  have h10 : sp.bi10Bar = 1 := by
    rw [mkShiftedCoefficients_bi10Bar, mkShiftedCoefficients_chi1,
      DimlessCoefficients.bi10Star_eq, PiLp.smul_apply, smul_eq_mul, hpe1,
      mkDimlessCoefficients_bi1, mkDimlessCoefficients_kappaBar]; norm_num [g, L1, L2, bc]
  have h20 : sp.bi20Bar = 1 / 2 := by
    rw [mkShiftedCoefficients_bi20Bar, mkShiftedCoefficients_chi2,
      DimlessCoefficients.bi20Star_eq, PiLp.smul_apply, smul_eq_mul, hpe2,
      mkDimlessCoefficients_bi2]; norm_num [g, L2, bc]
  have huniq := uniqueDiffOn_Icc d.wBar_pos 0 (left_mem_Icc.2 d.wBar_pos.le)
  refine ⟨g, L1, L2, bc, by rw [hpe1, hpe2, mul_zero],
    by rw [hasCompatibleLateralBiot_iff_dim]; norm_num [bc, L1, L2],
    by norm_num [bc], by norm_num [bc], by norm_num [bc], by norm_num [bc], by norm_num [bc],
    fun q hq ↦ ⟨fun eps1 eps2 he1 he2 hprop ↦ ?_,
      fun u1 u2 eps1 eps2 hcd1 hcd2 hode1 _ hbc1 hbc2 hprop ↦ ?_⟩⟩
  · have heq := eqOn_Icc_of_eqOn_Ioo d.wBar_pos (contDiff_uMode _ _).continuous.continuousOn
      ((contDiff_uMode _ _).continuous.continuousOn.const_mul q) hprop
    have hval0 : 1 = q * 1 := by simpa [uMode_zero] using heq (left_mem_Icc.2 d.wBar_pos.le)
    have hd_eq := derivWithin_congr heq (heq (left_mem_Icc.2 d.wBar_pos.le))
    rw [((hasDerivAt_uMode sp.bi20Bar eps2 0 he2).hasDerivWithinAt).derivWithin huniq,
      (((hasDerivAt_uMode sp.bi10Bar eps1 0 he1).const_mul q).hasDerivWithinAt).derivWithin huniq,
      show q = 1 by linarith, h10, h20] at hd_eq; norm_num at hd_eq
  · have heq := eqOn_Icc_of_eqOn_Ioo d.wBar_pos hcd2.continuousOn
      (hcd1.continuousOn.const_mul q) hprop
    have hval0 : u2 0 = q * u1 0 := heq (left_mem_Icc.2 d.wBar_pos.le)
    have hdm : HasDerivWithinAt (fun y ↦ q * u1 y)
        (q * derivWithin u1 (Set.Icc 0 d.wBar) 0) (Set.Icc 0 d.wBar) 0 :=
      (hcd1.differentiableOn (by simp) 0
        (left_mem_Icc.2 d.wBar_pos.le)).hasDerivWithinAt.const_mul q
    have hd_eq := derivWithin_congr heq hval0
    rw [hdm.derivWithin huniq, hbc1, hbc2, hval0, h10, h20] at hd_eq
    have hu1_0 : u1 0 = 0 := (mul_eq_zero.mp (by linarith : q * u1 0 = 0)).resolve_left hq
    have hu1_all := lateral_energy_eq_zero_of_ode d.wBar_pos hcd1 hode1 hu1_0 hbc1
    exact fun y hy ↦ ⟨hu1_all y hy,
      by have h := heq hy; dsimp only at h; rw [h, hu1_all y hy, mul_zero]⟩

private theorem exists_root_Ioo_of_mul_neg {f : ℝ → ℝ} {a b s : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) (ha : s * f a < 0) (hb : 0 < s * f b) :
    ∃ x ∈ Set.Ioo a b, f x = 0 := by
  have hs : s ≠ 0 := fun h ↦ by simp [h] at ha
  have hfa : f a ≠ 0 := fun h ↦ by simp [h] at ha
  have hfb : f b ≠ 0 := fun h ↦ by simp [h] at hb
  obtain ⟨x, hx, hfx⟩ : ∃ x ∈ Set.Icc a b, f x = 0 := by
    rcases lt_or_gt_of_ne hs with h | h
    · exact intermediate_value_Icc' hab.le hf ⟨by nlinarith, by nlinarith⟩
    · exact intermediate_value_Icc hab.le hf ⟨by nlinarith, by nlinarith⟩
  exact ⟨x, ⟨lt_of_le_of_ne hx.1 fun h ↦ hfa (h ▸ hfx),
    lt_of_le_of_ne hx.2 fun h ↦ hfb (h.symm ▸ hfx)⟩, hfx⟩

/-- Infinitely many positive lateral eigenvalues solving `lateralEigenEq = 0` and
`\eqref{AutoVal_y}` for any real Robin parameters `a, b` and thickness `wBar > 0`. -/
theorem exists_infinite_pos_lateralEigenvalues (a b wBar : ℝ) (hw : 0 < wBar) :
    Set.Infinite {eps : ℝ | 0 < eps ∧ lateralEigenEq a b wBar eps = 0 ∧
      Real.cos (eps * wBar) ≠ 0 ∧ eps ^ 2 + a * b ≠ 0 ∧
      Real.tan (eps * wBar) = eps * (a - b) / (eps ^ 2 + a * b)} := by
  obtain ⟨k0, hk0⟩ := exists_nat_gt (wBar * (1 + |a * b|))
  let eL : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1 / 2) * Real.pi / wBar
  let eR : ℕ → ℝ := fun k ↦ ((k : ℝ) + 3 / 2) * Real.pi / wBar
  have heL_pos : ∀ k : ℕ, 0 < eL k := fun k ↦ by positivity
  have heL_lt : ∀ k : ℕ, eL k < eR k := fun k ↦ by dsimp only [eL, eR]; gcongr; linarith
  have he_large : ∀ k : ℕ, k0 ≤ k → 0 < eL k ^ 2 + a * b := fun k hk ↦ by
    have hk_real : (k0 : ℝ) ≤ k := by exact_mod_cast hk
    have hegt : 1 + |a * b| < eL k := (lt_div_iff₀ hw).2
      (by simpa [mul_comm] using (by nlinarith [Real.two_le_pi, hk0, hk_real] :
        wBar * (1 + |a * b|) < ((k : ℝ) + 1 / 2) * Real.pi))
    have hsq : (1 + |a * b|) ^ 2 < eL k ^ 2 := by nlinarith [abs_nonneg (a * b)]
    nlinarith [neg_abs_le (a * b), sq_nonneg (|a * b|)]
  have hF_cont : Continuous (lateralEigenEq a b wBar) := by rw [lateralEigenEq_def]; fun_prop
  have hex : ∀ k : ℕ, k0 ≤ k →
      ∃ eps ∈ Set.Ioo (eL k) (eR k), lateralEigenEq a b wBar eps = 0 := fun k hk ↦ by
    have hposL := he_large k hk
    have hposR : 0 < eR k ^ 2 + a * b := by have := heL_lt k; have := heL_pos k; nlinarith
    have hm2 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    have hFL : lateralEigenEq a b wBar (eL k) = (-1 : ℝ) ^ k * (eL k ^ 2 + a * b) := by
      rw [lateralEigenEq_apply, show eL k * wBar = Real.pi / 2 + (k : ℝ) * Real.pi by
          dsimp only [eL]; field_simp [hw.ne']; ring, Real.sin_add_nat_mul_pi,
        Real.cos_add_nat_mul_pi, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
    have hFR : lateralEigenEq a b wBar (eR k) = -((-1 : ℝ) ^ k * (eR k ^ 2 + a * b)) := by
      rw [lateralEigenEq_apply, show eR k * wBar = Real.pi / 2 + ((k + 1 : ℕ) : ℝ) * Real.pi by
          dsimp only [eR]; push_cast; field_simp [hw.ne']; ring, Real.sin_add_nat_mul_pi,
        Real.cos_add_nat_mul_pi, Real.sin_pi_div_two, Real.cos_pi_div_two, pow_succ]; ring
    refine exists_root_Ioo_of_mul_neg (heL_lt k) hF_cont.continuousOn (s := -((-1 : ℝ) ^ k))
      (by rw [hFL]; nlinarith [hm2]) (by rw [hFR]; nlinarith [hm2])
  choose eps heps_mem heps_eq using fun n : ℕ ↦ hex (n + k0) (Nat.le_add_left k0 n)
  have heps_mono : StrictMono eps := strictMono_nat_of_lt_succ fun n ↦
    (heps_mem n).2.trans_le (le_of_eq_of_le (by dsimp only [eL, eR]; push_cast; ring)
      (heps_mem (n + 1)).1.le)
  refine Set.infinite_of_injective_forall_mem heps_mono.injective fun n ↦ ?_
  have hmem := heps_mem n
  have hden : eps n ^ 2 + a * b ≠ 0 := by
    have := he_large (n + k0) (Nat.le_add_left k0 n); have := heL_pos (n + k0); nlinarith [hmem.1]
  have hcos : Real.cos (eps n * wBar) ≠ 0 := by
    let δ := eps n * wBar - (((n + k0 : ℕ) : ℝ) * Real.pi + Real.pi / 2)
    have hL : eL (n + k0) * wBar = ((n + k0 : ℕ) : ℝ) * Real.pi + Real.pi / 2 := by
      dsimp only [eL]; field_simp [hw.ne']
    have hR : eR (n + k0) * wBar = ((n + k0 : ℕ) : ℝ) * Real.pi + 3 / 2 * Real.pi := by
      dsimp only [eR]; field_simp [hw.ne']
    rw [show eps n * wBar = (δ + Real.pi / 2) + ((n + k0 : ℕ) : ℝ) * Real.pi by
        dsimp only [δ]; ring, Real.cos_add_nat_mul_pi, Real.cos_add_pi_div_two]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi
      (by dsimp only [δ]; linarith [mul_lt_mul_of_pos_right hmem.1 hw])
      (by dsimp only [δ]; linarith [mul_lt_mul_of_pos_right hmem.2 hw])).ne')
  exact ⟨(heL_pos (n + k0)).trans hmem.1, heps_eq n, hcos, hden,
    (lateralEigenEq_eq_zero_iff_tan hcos hden).mp (heps_eq n)⟩

end Papers.arxiv_2511_07453
