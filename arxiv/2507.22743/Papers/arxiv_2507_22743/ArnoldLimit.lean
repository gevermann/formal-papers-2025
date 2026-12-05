module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Klazar,
   "Arnol'd's limit and the Lagrange inversion", arXiv:2507.22743 (v1),
   https://arxiv.org/abs/2507.22743v1 (2025). Original paper copyright (c) 2025 Martin Klazar,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2507_22743.LagrangeInversion
public import Papers.arxiv_2507_22743.TrigTaylor

import PaperLib.Analysis.Analytic.TaylorHadamard
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.RingTheory.PowerSeries.Order

/-!
# Arnol'd's Limit via Lagrange Inversion and Degree-7 Asymptotics

This module completes the formalization of Martin Klazar, *Arnol'd's limit and the Lagrange
inversion* (`arXiv:2507.22743v1`), combining the formal power series Lagrange inversion theorem on
compositional inverses (`Papers.arxiv_2507_22743.LagrangeInversion`) with the real-analytic
trigonometric Taylor calculus and $\pi/2$ distinctness argument
(`Papers.arxiv_2507_22743.TrigTaylor`).

Following Section 2 of Klazar's note, we establish Arnol'd's limit
$$
\lim_{x \to 0} \frac{\sin(\tan x) - \tan(\sin x)}{\arcsin(\arctan x) - \arctan(\arcsin x)} = 1
$$
purely from compositional regularity, distinctness of the Taylor series of $\sin \circ \tan$ and
$\tan \circ \sin$ at $0$, and Klazar's main theorem in $\mathbb{C}\llbracket X \rrbracket$, without
computing any higher-order Taylor coefficients. Combining this order-and-leading-coefficient
equality with the explicit degree-$7$ expansion of $\sin(\tan x) - \tan(\sin x)$ then yields the
Section 1 asymptotic $-\frac{1}{30} x^7 + o(x^7)$ as $x \to 0$ for both numerator and denominator.

## Main declarations

- `Papers.arxiv_2507_22743.sinTanSeries`, `Papers.arxiv_2507_22743.tanSinSeries`,
  `Papers.arxiv_2507_22743.arctanArcsinSeries`,
  `Papers.arxiv_2507_22743.arcsinArctanSeries`,
  `Papers.arxiv_2507_22743.sinTanComplexSeries`,
  `Papers.arxiv_2507_22743.tanSinComplexSeries`:
  formal Taylor series at $0$ of $\sin \circ \tan$, $\tan \circ \sin$,
  $\arctan \circ \arcsin$, and $\arcsin \circ \arctan$, together with the complex embeddings of
  `sinTanSeries` and `tanSinSeries` in $\mathbb{C}\llbracket X \rrbracket$.
- `Papers.arxiv_2507_22743.isCompRegular_sinTanSeries`,
  `Papers.arxiv_2507_22743.isCompRegular_tanSinSeries`,
  `Papers.arxiv_2507_22743.sinTanSeries_ne_tanSinSeries`,
  `Papers.arxiv_2507_22743.isCompRegular_sinTanComplexSeries`,
  `Papers.arxiv_2507_22743.isCompRegular_tanSinComplexSeries`,
  `Papers.arxiv_2507_22743.sinTanComplexSeries_ne_tanSinComplexSeries`:
  compositional regularity, unit linear coefficients, and distinctness in
  $\mathbb{R}\llbracket X \rrbracket$ and $\mathbb{C}\llbracket X \rrbracket$.
- `Papers.arxiv_2507_22743.sin_tan_arctan_arcsin_eventuallyEq`,
  `Papers.arxiv_2507_22743.tan_sin_arcsin_arctan_eventuallyEq`,
  `Papers.arxiv_2507_22743.arctanArcsinSeries_eq_compInv`,
  `Papers.arxiv_2507_22743.arcsinArctanSeries_eq_compInv`,
  `Papers.arxiv_2507_22743.map_ofRealHom_arctanArcsinSeries_eq_compInv`,
  `Papers.arxiv_2507_22743.map_ofRealHom_arcsinArctanSeries_eq_compInv`:
  germ-level inverse composition identities at $0$ and identification of the inverse-trigonometric
  Taylor series with formal compositional inverses.
- `Papers.arxiv_2507_22743.taylorSeries_sin_tan_sub_tan_sin_order_and_initialCoeff_eq`,
  `Papers.arxiv_2507_22743.eventually_arcsin_arctan_sub_arctan_arcsin_ne_zero`,
  `Papers.arxiv_2507_22743.tendsto_arnold_quotient`:
  equality of order and nonzero leading Taylor coefficient for numerator and denominator, punctured
  nonvanishing of the denominator near $0$, and Arnol'd's limit $= 1$.
- `Papers.arxiv_2507_22743.order_taylorSeries_arcsin_arctan_sub_arctan_arcsin`,
  `Papers.arxiv_2507_22743.coeff_seven_taylorSeries_arcsin_arctan_sub_arctan_arcsin`,
  `Papers.arxiv_2507_22743.isLittleO_sin_tan_sub_tan_sin_sub_neg_one_div_thirty`,
  `Papers.arxiv_2507_22743.isLittleO_arcsin_arctan_sub_arctan_arcsin_sub_neg_one_div_thirty`:
  degree-$7$ Taylor order, leading coefficient $-1/30$, and $-\frac{1}{30} x^7 + o(x^7)$
  asymptotics for both numerator and denominator.

## Source correspondence

`limiLagr.tex` (`arXiv:2507.22743v1`):
- Abstract (`limiLagr.tex`, lines 41–46), `\label{sec_limi}` (`limiLagr.tex`, lines 57–59), and
  Section 2 application of `\label{thm_main}` to Arnol'd's limit (`limiLagr.tex`, lines 161–168):
  `Papers.arxiv_2507_22743.sinTanSeries`, `Papers.arxiv_2507_22743.sinTanSeries_def`,
  `Papers.arxiv_2507_22743.tanSinSeries`, `Papers.arxiv_2507_22743.tanSinSeries_def`,
  `Papers.arxiv_2507_22743.arctanArcsinSeries`,
  `Papers.arxiv_2507_22743.arctanArcsinSeries_def`,
  `Papers.arxiv_2507_22743.arcsinArctanSeries`,
  `Papers.arxiv_2507_22743.arcsinArctanSeries_def`,
  `Papers.arxiv_2507_22743.sinTanComplexSeries`,
  `Papers.arxiv_2507_22743.sinTanComplexSeries_def`,
  `Papers.arxiv_2507_22743.tanSinComplexSeries`,
  `Papers.arxiv_2507_22743.tanSinComplexSeries_def`,
  `Papers.arxiv_2507_22743.sinTanSeries_eq_subst`,
  `Papers.arxiv_2507_22743.tanSinSeries_eq_subst`,
  `Papers.arxiv_2507_22743.constantCoeff_sinTanSeries`,
  `Papers.arxiv_2507_22743.coeff_one_sinTanSeries`,
  `Papers.arxiv_2507_22743.isCompRegular_sinTanSeries`,
  `Papers.arxiv_2507_22743.constantCoeff_tanSinSeries`,
  `Papers.arxiv_2507_22743.coeff_one_tanSinSeries`,
  `Papers.arxiv_2507_22743.isCompRegular_tanSinSeries`,
  `Papers.arxiv_2507_22743.constantCoeff_arctanArcsinSeries`,
  `Papers.arxiv_2507_22743.constantCoeff_arcsinArctanSeries`,
  `Papers.arxiv_2507_22743.sinTanSeries_ne_tanSinSeries`,
  `Papers.arxiv_2507_22743.isCompRegular_sinTanComplexSeries`,
  `Papers.arxiv_2507_22743.isCompRegular_tanSinComplexSeries`,
  `Papers.arxiv_2507_22743.constantCoeff_sinTanComplexSeries`,
  `Papers.arxiv_2507_22743.constantCoeff_tanSinComplexSeries`,
  `Papers.arxiv_2507_22743.coeff_one_sinTanComplexSeries`,
  `Papers.arxiv_2507_22743.coeff_one_tanSinComplexSeries`,
  `Papers.arxiv_2507_22743.sinTanComplexSeries_ne_tanSinComplexSeries`,
  `Papers.arxiv_2507_22743.sin_tan_arctan_arcsin_eventuallyEq`,
  `Papers.arxiv_2507_22743.tan_sin_arcsin_arctan_eventuallyEq`,
  `Papers.arxiv_2507_22743.subst_arctanArcsinSeries_right`,
  `Papers.arxiv_2507_22743.subst_arcsinArctanSeries_right`,
  `Papers.arxiv_2507_22743.arctanArcsinSeries_eq_compInv`,
  `Papers.arxiv_2507_22743.arcsinArctanSeries_eq_compInv`,
  `Papers.arxiv_2507_22743.isCompRegular_arctanArcsinSeries`,
  `Papers.arxiv_2507_22743.isCompRegular_arcsinArctanSeries`,
  `Papers.arxiv_2507_22743.coeff_one_arctanArcsinSeries`,
  `Papers.arxiv_2507_22743.coeff_one_arcsinArctanSeries`,
  `Papers.arxiv_2507_22743.map_ofRealHom_arctanArcsinSeries_eq_compInv`,
  `Papers.arxiv_2507_22743.map_ofRealHom_arcsinArctanSeries_eq_compInv`,
  `Papers.arxiv_2507_22743.taylorSeries_sin_tan_sub_tan_sin_order_and_initialCoeff_eq`,
  `Papers.arxiv_2507_22743.taylorSeries_sin_tan_sub_tan_sin_ne_zero`,
  `Papers.arxiv_2507_22743.taylorSeries_arcsin_arctan_sub_arctan_arcsin_ne_zero`,
  `Papers.arxiv_2507_22743.eventually_sin_tan_sub_tan_sin_ne_zero`,
  `Papers.arxiv_2507_22743.eventually_arcsin_arctan_sub_arctan_arcsin_ne_zero`,
  `Papers.arxiv_2507_22743.tendsto_arnold_quotient`.
- `\label{sec_limi}` degree-$7$ numerator and denominator asymptotics (`limiLagr.tex`, lines
  63–67):
  `Papers.arxiv_2507_22743.order_taylorSeries_arcsin_arctan_sub_arctan_arcsin`,
  `Papers.arxiv_2507_22743.coeff_seven_taylorSeries_arcsin_arctan_sub_arctan_arcsin`,
  `Papers.arxiv_2507_22743.isLittleO_sin_tan_sub_tan_sin_sub_neg_one_div_thirty`,
  `Papers.arxiv_2507_22743.isLittleO_arcsin_arctan_sub_arctan_arcsin_sub_neg_one_div_thirty`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_22743

open Filter Set Asymptotics
open scoped Topology PowerSeries

/-! ### 1. Taylor Series of the Direct and Inverse Trigonometric Compositions -/

/-- Formal Taylor series of `x ↦ sin (tan x)` at `0` in `ℝ⟦X⟧`. -/
noncomputable def sinTanSeries : PowerSeries ℝ :=
  TauCeti.taylorSeries (fun x ↦ Real.sin (Real.tan x)) 0

/-- Explicit unfolding formula for `Papers.arxiv_2507_22743.sinTanSeries`. -/
theorem sinTanSeries_def :
    sinTanSeries = TauCeti.taylorSeries (fun x ↦ Real.sin (Real.tan x)) 0 := by rfl

/-- Formal Taylor series of `x ↦ tan (sin x)` at `0` in `ℝ⟦X⟧`. -/
noncomputable def tanSinSeries : PowerSeries ℝ :=
  TauCeti.taylorSeries (fun x ↦ Real.tan (Real.sin x)) 0

/-- Explicit unfolding formula for `Papers.arxiv_2507_22743.tanSinSeries`. -/
theorem tanSinSeries_def :
    tanSinSeries = TauCeti.taylorSeries (fun x ↦ Real.tan (Real.sin x)) 0 := by rfl

/-- Formal Taylor series of `x ↦ arctan (arcsin x)` at `0` in `ℝ⟦X⟧`. -/
noncomputable def arctanArcsinSeries : PowerSeries ℝ :=
  TauCeti.taylorSeries (fun x ↦ Real.arctan (Real.arcsin x)) 0

/-- Explicit unfolding formula for `Papers.arxiv_2507_22743.arctanArcsinSeries`. -/
theorem arctanArcsinSeries_def :
    arctanArcsinSeries = TauCeti.taylorSeries (fun x ↦ Real.arctan (Real.arcsin x)) 0 := by rfl

/-- Formal Taylor series of `x ↦ arcsin (arctan x)` at `0` in `ℝ⟦X⟧`. -/
noncomputable def arcsinArctanSeries : PowerSeries ℝ :=
  TauCeti.taylorSeries (fun x ↦ Real.arcsin (Real.arctan x)) 0

/-- Explicit unfolding formula for `Papers.arxiv_2507_22743.arcsinArctanSeries`. -/
theorem arcsinArctanSeries_def :
    arcsinArctanSeries = TauCeti.taylorSeries (fun x ↦ Real.arcsin (Real.arctan x)) 0 := by rfl

/-- Complex formal power series obtained from `Papers.arxiv_2507_22743.sinTanSeries` via
`Complex.ofRealHom`. -/
noncomputable def sinTanComplexSeries : PowerSeries ℂ :=
  sinTanSeries.map Complex.ofRealHom

/-- Explicit unfolding formula for `Papers.arxiv_2507_22743.sinTanComplexSeries`. -/
theorem sinTanComplexSeries_def :
    sinTanComplexSeries = sinTanSeries.map Complex.ofRealHom := by rfl

/-- Complex formal power series obtained from `Papers.arxiv_2507_22743.tanSinSeries` via
`Complex.ofRealHom`. -/
noncomputable def tanSinComplexSeries : PowerSeries ℂ :=
  tanSinSeries.map Complex.ofRealHom

/-- Explicit unfolding formula for `Papers.arxiv_2507_22743.tanSinComplexSeries`. -/
theorem tanSinComplexSeries_def :
    tanSinComplexSeries = tanSinSeries.map Complex.ofRealHom := by rfl

/-- `Papers.arxiv_2507_22743.sinTanSeries` equals the formal power-series substitution of the
Taylor series of `tan` at `0` into the Taylor series of `sin` at `0`. -/
theorem sinTanSeries_eq_subst :
    sinTanSeries =
      (TauCeti.taylorSeries Real.sin 0).subst (TauCeti.taylorSeries Real.tan 0) := by
  rw [sinTanSeries_def]
  exact taylorSeries_comp_zero Real.analyticAt_sin analyticAt_tan_zero Real.tan_zero

/-- `Papers.arxiv_2507_22743.tanSinSeries` equals the formal power-series substitution of the
Taylor series of `sin` at `0` into the Taylor series of `tan` at `0`. -/
theorem tanSinSeries_eq_subst :
    tanSinSeries =
      (TauCeti.taylorSeries Real.tan 0).subst (TauCeti.taylorSeries Real.sin 0) := by
  rw [tanSinSeries_def]
  exact taylorSeries_comp_zero analyticAt_tan_zero Real.analyticAt_sin Real.sin_zero

@[simp, grind =]
theorem constantCoeff_sinTanSeries : PowerSeries.constantCoeff sinTanSeries = 0 := by
  rw [sinTanSeries_def, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    TauCeti.coeff_taylorSeries]
  simp

@[simp, grind =]
theorem coeff_one_sinTanSeries : PowerSeries.coeff 1 sinTanSeries = 1 := by
  rw [sinTanSeries_def, coeff_one_taylorSeries_zero]
  have htan : HasDerivAt Real.tan 1 0 := by
    simpa using Real.hasDerivAt_tan (by simp : Real.cos 0 ≠ 0)
  have hsin : HasDerivAt Real.sin 1 (Real.tan 0) := by
    simpa using Real.hasDerivAt_sin 0
  have hd : HasDerivAt (fun x ↦ Real.sin (Real.tan x)) (1 * 1) 0 := hsin.comp 0 htan
  simpa using hd.deriv

/-- The Taylor series `Papers.arxiv_2507_22743.sinTanSeries` of `sin ∘ tan` at `0` is
compositionally regular. -/
theorem isCompRegular_sinTanSeries : IsCompRegular sinTanSeries :=
  .of_coeff_one_eq_one constantCoeff_sinTanSeries coeff_one_sinTanSeries

@[simp, grind =]
theorem constantCoeff_tanSinSeries : PowerSeries.constantCoeff tanSinSeries = 0 := by
  rw [tanSinSeries_def, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    TauCeti.coeff_taylorSeries]
  simp

@[simp, grind =]
theorem coeff_one_tanSinSeries : PowerSeries.coeff 1 tanSinSeries = 1 := by
  rw [tanSinSeries_def, coeff_one_taylorSeries_zero]
  have hsin : HasDerivAt Real.sin 1 0 := by
    simpa using Real.hasDerivAt_sin 0
  have htan : HasDerivAt Real.tan 1 (Real.sin 0) := by
    simpa using Real.hasDerivAt_tan (by simp : Real.cos (Real.sin 0) ≠ 0)
  have hd : HasDerivAt (fun x ↦ Real.tan (Real.sin x)) (1 * 1) 0 := htan.comp 0 hsin
  simpa using hd.deriv

/-- The Taylor series `Papers.arxiv_2507_22743.tanSinSeries` of `tan ∘ sin` at `0` is
compositionally regular. -/
theorem isCompRegular_tanSinSeries : IsCompRegular tanSinSeries :=
  .of_coeff_one_eq_one constantCoeff_tanSinSeries coeff_one_tanSinSeries

@[simp, grind =]
theorem constantCoeff_arctanArcsinSeries : PowerSeries.constantCoeff arctanArcsinSeries = 0 := by
  rw [arctanArcsinSeries_def, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    TauCeti.coeff_taylorSeries]
  simp

@[simp, grind =]
theorem constantCoeff_arcsinArctanSeries : PowerSeries.constantCoeff arcsinArctanSeries = 0 := by
  rw [arcsinArctanSeries_def, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    TauCeti.coeff_taylorSeries]
  simp

/-- The formal Taylor series `Papers.arxiv_2507_22743.sinTanSeries` and
`Papers.arxiv_2507_22743.tanSinSeries` are distinct. -/
theorem sinTanSeries_ne_tanSinSeries : sinTanSeries ≠ tanSinSeries := by
  rw [sinTanSeries_def, tanSinSeries_def]
  exact taylorSeries_sin_comp_tan_ne_taylorSeries_tan_comp_sin

/-- The complex-embedded series `Papers.arxiv_2507_22743.sinTanComplexSeries` is
compositionally regular in `ℂ⟦X⟧`. -/
theorem isCompRegular_sinTanComplexSeries : IsCompRegular sinTanComplexSeries := by
  rw [sinTanComplexSeries_def]
  exact isCompRegular_sinTanSeries.map Complex.ofRealHom

/-- The complex-embedded series `Papers.arxiv_2507_22743.tanSinComplexSeries` is
compositionally regular in `ℂ⟦X⟧`. -/
theorem isCompRegular_tanSinComplexSeries : IsCompRegular tanSinComplexSeries := by
  rw [tanSinComplexSeries_def]
  exact isCompRegular_tanSinSeries.map Complex.ofRealHom

@[simp, grind =]
theorem constantCoeff_sinTanComplexSeries :
    PowerSeries.constantCoeff sinTanComplexSeries = 0 :=
  isCompRegular_sinTanComplexSeries.constantCoeff_eq_zero

@[simp, grind =]
theorem constantCoeff_tanSinComplexSeries :
    PowerSeries.constantCoeff tanSinComplexSeries = 0 :=
  isCompRegular_tanSinComplexSeries.constantCoeff_eq_zero

@[simp, grind =]
theorem coeff_one_sinTanComplexSeries : PowerSeries.coeff 1 sinTanComplexSeries = 1 := by
  rw [sinTanComplexSeries_def, PowerSeries.coeff_map, coeff_one_sinTanSeries, map_one]

@[simp, grind =]
theorem coeff_one_tanSinComplexSeries : PowerSeries.coeff 1 tanSinComplexSeries = 1 := by
  rw [tanSinComplexSeries_def, PowerSeries.coeff_map, coeff_one_tanSinSeries, map_one]

/-- The complex-embedded formal Taylor series `Papers.arxiv_2507_22743.sinTanComplexSeries` and
`Papers.arxiv_2507_22743.tanSinComplexSeries` are distinct in `ℂ⟦X⟧`. -/
theorem sinTanComplexSeries_ne_tanSinComplexSeries :
    sinTanComplexSeries ≠ tanSinComplexSeries := by
  intro h
  apply sinTanSeries_ne_tanSinSeries
  ext n
  apply Complex.ofReal_injective
  have hn := congrArg (PowerSeries.coeff n) h
  simpa only [sinTanComplexSeries_def, tanSinComplexSeries_def, PowerSeries.coeff_map,
    Complex.ofRealHom_eq_coe] using hn

/-! ### 2. Germ Inverse Identities and Identification with Compositional Inverses -/

/-- Near `0`, `sin (tan (arctan (arcsin x))) = x`. -/
theorem sin_tan_arctan_arcsin_eventuallyEq :
    (fun x : ℝ ↦ Real.sin (Real.tan (Real.arctan (Real.arcsin x)))) =ᶠ[𝓝 0] id := by
  filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
    with x hx
  rw [Real.tan_arctan, Real.sin_arcsin hx.1 hx.2, id_eq]

/-- Near `0`, `tan (sin (arcsin (arctan x))) = x`. -/
theorem tan_sin_arcsin_arctan_eventuallyEq :
    (fun x : ℝ ↦ Real.tan (Real.sin (Real.arcsin (Real.arctan x)))) =ᶠ[𝓝 0] id := by
  have hmem : ∀ᶠ x : ℝ in 𝓝 0, Real.arctan x ∈ Set.Ioo (-1 : ℝ) 1 :=
    analyticAt_arctan_zero.continuousAt.eventually
      (isOpen_Ioo.mem_nhds (by simp [Real.arctan_zero]))
  filter_upwards [hmem] with x hx
  rw [Real.sin_arcsin hx.1.le hx.2.le, Real.tan_arctan, id_eq]

/-- Substituting `Papers.arxiv_2507_22743.arctanArcsinSeries` into
`Papers.arxiv_2507_22743.sinTanSeries` yields `X`. -/
theorem subst_arctanArcsinSeries_right :
    sinTanSeries.subst arctanArcsinSeries = PowerSeries.X := by
  rw [sinTanSeries_def, arctanArcsinSeries_def,
    ← taylorSeries_comp_zero analyticAt_sin_comp_tan_zero
      analyticAt_arctan_comp_arcsin_zero (by simp)]
  exact (TauCeti.taylorSeries_congr sin_tan_arctan_arcsin_eventuallyEq).trans
    taylorSeries_id_zero

/-- Substituting `Papers.arxiv_2507_22743.arcsinArctanSeries` into
`Papers.arxiv_2507_22743.tanSinSeries` yields `X`. -/
theorem subst_arcsinArctanSeries_right :
    tanSinSeries.subst arcsinArctanSeries = PowerSeries.X := by
  rw [tanSinSeries_def, arcsinArctanSeries_def,
    ← taylorSeries_comp_zero analyticAt_tan_comp_sin_zero
      analyticAt_arcsin_comp_arctan_zero (by simp)]
  exact (TauCeti.taylorSeries_congr tan_sin_arcsin_arctan_eventuallyEq).trans
    taylorSeries_id_zero

/-- The Taylor series `Papers.arxiv_2507_22743.arctanArcsinSeries` of `arctan ∘ arcsin` at `0` is
the formal compositional inverse of `Papers.arxiv_2507_22743.sinTanSeries`. -/
theorem arctanArcsinSeries_eq_compInv :
    arctanArcsinSeries = compInv sinTanSeries isCompRegular_sinTanSeries :=
  eq_compInv_of_subst_right isCompRegular_sinTanSeries
    constantCoeff_arctanArcsinSeries subst_arctanArcsinSeries_right

/-- The Taylor series `Papers.arxiv_2507_22743.arcsinArctanSeries` of `arcsin ∘ arctan` at `0` is
the formal compositional inverse of `Papers.arxiv_2507_22743.tanSinSeries`. -/
theorem arcsinArctanSeries_eq_compInv :
    arcsinArctanSeries = compInv tanSinSeries isCompRegular_tanSinSeries :=
  eq_compInv_of_subst_right isCompRegular_tanSinSeries
    constantCoeff_arcsinArctanSeries subst_arcsinArctanSeries_right

/-- The Taylor series `Papers.arxiv_2507_22743.arctanArcsinSeries` is compositionally regular. -/
theorem isCompRegular_arctanArcsinSeries : IsCompRegular arctanArcsinSeries := by
  rw [arctanArcsinSeries_eq_compInv]
  exact isCompRegular_sinTanSeries.compInv

/-- The Taylor series `Papers.arxiv_2507_22743.arcsinArctanSeries` is compositionally regular. -/
theorem isCompRegular_arcsinArctanSeries : IsCompRegular arcsinArctanSeries := by
  rw [arcsinArctanSeries_eq_compInv]
  exact isCompRegular_tanSinSeries.compInv

@[simp, grind =]
theorem coeff_one_arctanArcsinSeries : PowerSeries.coeff 1 arctanArcsinSeries = 1 := by
  rw [arctanArcsinSeries_eq_compInv]
  exact coeff_one_compInv_of_eq_one isCompRegular_sinTanSeries coeff_one_sinTanSeries

@[simp, grind =]
theorem coeff_one_arcsinArctanSeries : PowerSeries.coeff 1 arcsinArctanSeries = 1 := by
  rw [arcsinArctanSeries_eq_compInv]
  exact coeff_one_compInv_of_eq_one isCompRegular_tanSinSeries coeff_one_tanSinSeries

/-- Under `Complex.ofRealHom`, `Papers.arxiv_2507_22743.arctanArcsinSeries` maps to the formal
compositional inverse of `Papers.arxiv_2507_22743.sinTanComplexSeries` in `ℂ⟦X⟧`. -/
theorem map_ofRealHom_arctanArcsinSeries_eq_compInv :
    arctanArcsinSeries.map Complex.ofRealHom =
      compInv sinTanComplexSeries isCompRegular_sinTanComplexSeries := by
  rw [arctanArcsinSeries_eq_compInv, map_compInv]
  generalize isCompRegular_sinTanComplexSeries = h
  revert h
  rw [sinTanComplexSeries_def]
  intro h
  rfl

/-- Under `Complex.ofRealHom`, `Papers.arxiv_2507_22743.arcsinArctanSeries` maps to the formal
compositional inverse of `Papers.arxiv_2507_22743.tanSinComplexSeries` in `ℂ⟦X⟧`. -/
theorem map_ofRealHom_arcsinArctanSeries_eq_compInv :
    arcsinArctanSeries.map Complex.ofRealHom =
      compInv tanSinComplexSeries isCompRegular_tanSinComplexSeries := by
  rw [arcsinArctanSeries_eq_compInv, map_compInv]
  generalize isCompRegular_tanSinComplexSeries = h
  revert h
  rw [tanSinComplexSeries_def]
  intro h
  rfl

/-! ### 3. Arnol'd's Limit via Lagrange Inversion -/

private lemma taylorSeries_sin_tan_sub_tan_sin_eq_sub :
    TauCeti.taylorSeries (fun x : ℝ ↦ Real.sin (Real.tan x) - Real.tan (Real.sin x)) 0 =
      sinTanSeries - tanSinSeries := by
  change TauCeti.taylorSeries
    ((fun x : ℝ ↦ Real.sin (Real.tan x)) - (fun x : ℝ ↦ Real.tan (Real.sin x))) 0 = _
  rw [TauCeti.taylorSeries_sub analyticAt_sin_comp_tan_zero analyticAt_tan_comp_sin_zero,
    ← sinTanSeries_def, ← tanSinSeries_def]

private lemma taylorSeries_arcsin_arctan_sub_arctan_arcsin_eq_sub :
    TauCeti.taylorSeries
        (fun x : ℝ ↦ Real.arcsin (Real.arctan x) - Real.arctan (Real.arcsin x)) 0 =
      arcsinArctanSeries - arctanArcsinSeries := by
  change TauCeti.taylorSeries
    ((fun x : ℝ ↦ Real.arcsin (Real.arctan x)) -
      (fun x : ℝ ↦ Real.arctan (Real.arcsin x))) 0 = _
  rw [TauCeti.taylorSeries_sub analyticAt_arcsin_comp_arctan_zero
    analyticAt_arctan_comp_arcsin_zero, ← arcsinArctanSeries_def, ← arctanArcsinSeries_def]

/-- **Order and leading-coefficient equality for Arnol'd's numerator and denominator.** By
Klazar's Lagrange-inversion theorem for compositional inverses in `ℂ⟦X⟧`, the Taylor series at
`0` of `x ↦ sin (tan x) - tan (sin x)` and `x ↦ arcsin (arctan x) - arctan (arcsin x)` have the
same order and the same nonzero leading coefficient. -/
theorem taylorSeries_sin_tan_sub_tan_sin_order_and_initialCoeff_eq :
    (TauCeti.taylorSeries (fun x : ℝ ↦ Real.sin (Real.tan x) - Real.tan (Real.sin x)) 0).order =
      (TauCeti.taylorSeries
        (fun x : ℝ ↦ Real.arcsin (Real.arctan x) - Real.arctan (Real.arcsin x)) 0).order ∧
    initialCoeff (TauCeti.taylorSeries
        (fun x : ℝ ↦ Real.sin (Real.tan x) - Real.tan (Real.sin x)) 0) =
      initialCoeff (TauCeti.taylorSeries
        (fun x : ℝ ↦ Real.arcsin (Real.arctan x) -
          Real.arctan (Real.arcsin x)) 0) ∧
    initialCoeff (TauCeti.taylorSeries
        (fun x : ℝ ↦ Real.sin (Real.tan x) - Real.tan (Real.sin x)) 0) ≠ 0 := by
  obtain ⟨hordC, hinitC, hneC⟩ := order_and_initialCoeff_sub_eq_compInv_sub_complex
    isCompRegular_sinTanComplexSeries isCompRegular_tanSinComplexSeries
    sinTanComplexSeries_ne_tanSinComplexSeries coeff_one_sinTanComplexSeries
    coeff_one_tanSinComplexSeries
  have hinj : Function.Injective Complex.ofRealHom := Complex.ofReal_injective
  have hmap_num : sinTanComplexSeries - tanSinComplexSeries =
      (sinTanSeries - tanSinSeries).map Complex.ofRealHom := by
    rw [sinTanComplexSeries_def, tanSinComplexSeries_def, ← map_sub]
  have hmap_den :
      compInv tanSinComplexSeries isCompRegular_tanSinComplexSeries -
        compInv sinTanComplexSeries isCompRegular_sinTanComplexSeries =
      (arcsinArctanSeries - arctanArcsinSeries).map Complex.ofRealHom := by
    rw [← map_ofRealHom_arcsinArctanSeries_eq_compInv,
      ← map_ofRealHom_arctanArcsinSeries_eq_compInv, ← map_sub]
  rw [hmap_num, hmap_den, PowerSeries.order_map_of_injective hinj,
    PowerSeries.order_map_of_injective hinj] at hordC
  rw [hmap_num, hmap_den, initialCoeff_map_of_injective hinj,
    initialCoeff_map_of_injective hinj] at hinitC
  rw [hmap_num, initialCoeff_map_of_injective hinj] at hneC
  rw [taylorSeries_sin_tan_sub_tan_sin_eq_sub, taylorSeries_arcsin_arctan_sub_arctan_arcsin_eq_sub]
  exact ⟨hordC, hinj hinitC, fun h0 ↦ hneC (by rw [h0, map_zero])⟩

/-- The formal Taylor series of `x ↦ sin (tan x) - tan (sin x)` at `0` is nonzero. -/
theorem taylorSeries_sin_tan_sub_tan_sin_ne_zero :
    TauCeti.taylorSeries (fun x : ℝ ↦ Real.sin (Real.tan x) - Real.tan (Real.sin x)) 0 ≠ 0 := by
  intro h0
  exact taylorSeries_sin_tan_sub_tan_sin_order_and_initialCoeff_eq.2.2
    (by rw [h0, initialCoeff_def, map_zero])

/-- The formal Taylor series of `x ↦ arcsin (arctan x) - arctan (arcsin x)` at `0` is nonzero. -/
theorem taylorSeries_arcsin_arctan_sub_arctan_arcsin_ne_zero :
    TauCeti.taylorSeries
      (fun x : ℝ ↦ Real.arcsin (Real.arctan x) - Real.arctan (Real.arcsin x)) 0 ≠ 0 := by
  intro h0
  obtain ⟨_, hinit, hne⟩ := taylorSeries_sin_tan_sub_tan_sin_order_and_initialCoeff_eq
  exact hne (by rw [hinit, h0, initialCoeff_def, map_zero])

/-- On a punctured neighborhood of `0`, the numerator `sin (tan x) - tan (sin x)` of Arnol'd's
quotient is nonzero. -/
theorem eventually_sin_tan_sub_tan_sin_ne_zero :
    ∀ᶠ x : ℝ in 𝓝[≠] 0, Real.sin (Real.tan x) - Real.tan (Real.sin x) ≠ 0 :=
  eventually_ne_zero_nhdsNE_of_taylorSeries_ne_zero
    (analyticAt_sin_comp_tan_zero.sub analyticAt_tan_comp_sin_zero)
    taylorSeries_sin_tan_sub_tan_sin_ne_zero

/-- On a punctured neighborhood of `0`, the denominator
`arcsin (arctan x) - arctan (arcsin x)` of Arnol'd's quotient is nonzero. -/
theorem eventually_arcsin_arctan_sub_arctan_arcsin_ne_zero :
    ∀ᶠ x : ℝ in 𝓝[≠] 0, Real.arcsin (Real.arctan x) - Real.arctan (Real.arcsin x) ≠ 0 :=
  eventually_ne_zero_nhdsNE_of_taylorSeries_ne_zero
    (analyticAt_arcsin_comp_arctan_zero.sub analyticAt_arctan_comp_arcsin_zero)
    taylorSeries_arcsin_arctan_sub_arctan_arcsin_ne_zero

/-- **Arnol'd's limit.** As `x → 0` through nonzero real numbers,
`(sin (tan x) - tan (sin x)) / (arcsin (arctan x) - arctan (arcsin x))` converges to `1`. -/
theorem tendsto_arnold_quotient :
    Filter.Tendsto
      (fun x : ℝ ↦ (Real.sin (Real.tan x) - Real.tan (Real.sin x)) /
        (Real.arcsin (Real.arctan x) - Real.arctan (Real.arcsin x)))
      (𝓝[≠] 0) (𝓝 1) := by
  obtain ⟨hord, hinit, hne⟩ := taylorSeries_sin_tan_sub_tan_sin_order_and_initialCoeff_eq
  have ht := tendsto_div_of_taylorSeries_order_eq
    (f := fun x : ℝ ↦ Real.sin (Real.tan x) - Real.tan (Real.sin x))
    (g := fun x : ℝ ↦ Real.arcsin (Real.arctan x) - Real.arctan (Real.arcsin x))
    (analyticAt_sin_comp_tan_zero.sub analyticAt_tan_comp_sin_zero)
    (analyticAt_arcsin_comp_arctan_zero.sub analyticAt_arctan_comp_arcsin_zero)
    taylorSeries_sin_tan_sub_tan_sin_ne_zero
    taylorSeries_arcsin_arctan_sub_arctan_arcsin_ne_zero hord
  rwa [← initialCoeff_def, ← initialCoeff_def, ← hinit, div_self hne] at ht

/-! ### 4. Degree-7 Taylor Expansions and Asymptotics -/

/-- **Order of vanishing of `arcsin (arctan x) - arctan (arcsin x)`.** The formal Taylor series of
`x ↦ arcsin (arctan x) - arctan (arcsin x)` at `0` has order `7`. -/
theorem order_taylorSeries_arcsin_arctan_sub_arctan_arcsin :
    (TauCeti.taylorSeries
      (fun x : ℝ ↦ Real.arcsin (Real.arctan x) - Real.arctan (Real.arcsin x)) 0).order = 7 := by
  rw [← taylorSeries_sin_tan_sub_tan_sin_order_and_initialCoeff_eq.1]
  exact order_taylorSeries_sin_tan_sub_tan_sin

/-- **Degree-$7$ Taylor coefficient of `arcsin (arctan x) - arctan (arcsin x)`.** The coefficient
of $X^7$ in the formal Taylor series of `x ↦ arcsin (arctan x) - arctan (arcsin x)` at `0` equals
`-1 / 30`. -/
theorem coeff_seven_taylorSeries_arcsin_arctan_sub_arctan_arcsin :
    PowerSeries.coeff 7
      (TauCeti.taylorSeries
        (fun x : ℝ ↦ Real.arcsin (Real.arctan x) - Real.arctan (Real.arcsin x)) 0) =
      -1 / 30 := by
  have hnum := initialCoeff_eq_of_order_eq
    (show (TauCeti.taylorSeries
      (fun x : ℝ ↦ Real.sin (Real.tan x) - Real.tan (Real.sin x)) 0).order = (7 : ℕ) from
        order_taylorSeries_sin_tan_sub_tan_sin)
  have hden := initialCoeff_eq_of_order_eq
    (show (TauCeti.taylorSeries
      (fun x : ℝ ↦ Real.arcsin (Real.arctan x) - Real.arctan (Real.arcsin x)) 0).order = (7 : ℕ)
        from order_taylorSeries_arcsin_arctan_sub_arctan_arcsin)
  rw [← hden, ← taylorSeries_sin_tan_sub_tan_sin_order_and_initialCoeff_eq.2.1, hnum,
    coeff_seven_taylorSeries_sin_tan_sub_tan_sin]

/-- **Degree-$7$ asymptotic of Arnol'd's numerator.** As `x → 0`,
`sin (tan x) - tan (sin x) = (-1 / 30) * x ^ 7 + o(x ^ 7)`. -/
theorem isLittleO_sin_tan_sub_tan_sin_sub_neg_one_div_thirty :
    (fun x : ℝ ↦ (Real.sin (Real.tan x) - Real.tan (Real.sin x)) - (-1 / 30 : ℝ) * x ^ 7)
      =o[𝓝 0] (fun x : ℝ ↦ x ^ 7) := by
  have h := isLittleO_sub_coeff_order_mul_pow_of_taylorSeries_ne_zero
    (f := fun x : ℝ ↦ Real.sin (Real.tan x) - Real.tan (Real.sin x))
    (analyticAt_sin_comp_tan_zero.sub analyticAt_tan_comp_sin_zero)
    taylorSeries_sin_tan_sub_tan_sin_ne_zero
  have htoNat : (TauCeti.taylorSeries
      (fun x : ℝ ↦ Real.sin (Real.tan x) - Real.tan (Real.sin x)) 0).order.toNat = 7 := by
    rw [order_taylorSeries_sin_tan_sub_tan_sin]; rfl
  rwa [htoNat, coeff_seven_taylorSeries_sin_tan_sub_tan_sin] at h

/-- **Degree-$7$ asymptotic of Arnol'd's denominator.** As `x → 0`,
`arcsin (arctan x) - arctan (arcsin x) = (-1 / 30) * x ^ 7 + o(x ^ 7)`. -/
theorem isLittleO_arcsin_arctan_sub_arctan_arcsin_sub_neg_one_div_thirty :
    (fun x : ℝ ↦
      (Real.arcsin (Real.arctan x) - Real.arctan (Real.arcsin x)) - (-1 / 30 : ℝ) * x ^ 7)
      =o[𝓝 0] (fun x : ℝ ↦ x ^ 7) := by
  have h := isLittleO_sub_coeff_order_mul_pow_of_taylorSeries_ne_zero
    (f := fun x : ℝ ↦ Real.arcsin (Real.arctan x) - Real.arctan (Real.arcsin x))
    (analyticAt_arcsin_comp_arctan_zero.sub analyticAt_arctan_comp_arcsin_zero)
    taylorSeries_arcsin_arctan_sub_arctan_arcsin_ne_zero
  have htoNat : (TauCeti.taylorSeries
      (fun x : ℝ ↦ Real.arcsin (Real.arctan x) - Real.arctan (Real.arcsin x)) 0).order.toNat =
      7 := by
    rw [order_taylorSeries_arcsin_arctan_sub_arctan_arcsin]; rfl
  rwa [htoNat, coeff_seven_taylorSeries_arcsin_arctan_sub_arctan_arcsin] at h

end Papers.arxiv_2507_22743
