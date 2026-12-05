module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Estaremi, M. S. Al Ghafri, "Composition
   operators on some semi-Hilbert spaces", arXiv:2508.05042 (v1),
   https://arxiv.org/abs/2508.05042v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2508_05042.MultiplicationWeight

/-!
# Examples on the Unit Interval: Doubling and Tent Transformations

This module formalizes Section 3 (Examples 3.1 and 3.2) of Y. Estaremi and M. S. Al Ghafri,
*Composition operators on some semi-Hilbert spaces* (`arXiv:2508.05042v1`), analyzing
`M_u`-normality, `M_u`-isometries, and `M_u`-unitarity of the composition operators induced by the
doubling map and the tent map on `(I, volume)` (`I = [0, 1]`), together with finite-space operator
class and erratum witnesses, in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2508_05042.doublingMap_normal_symbol_eq_iff`,
  `Papers.arxiv_2508_05042.doublingMap_normal_eq_implies_zero_eq_half`,
  `Papers.arxiv_2508_05042.not_isSemiNormal_realMulOp_exp_compOp_doublingMap`,
  `Papers.arxiv_2508_05042.not_isSemiNormal_realMulOp_compOp_doublingMap_of_ae_pos`:
  `M_u`-normality symbol equivalence for `doublingMap`, the boundary condition `u(0) = u(1/2)`
  ruling out `u(x) = e^x`, and non-normality for every `0 <ᵐ[volume] u`.
* `Papers.arxiv_2508_05042.isSemiIsometry_realMulOp_compOp_doublingMap_iff`,
  `Papers.arxiv_2508_05042.isSemiIsometry_realMulOp_one_compOp_doublingMap`:
  `M_u`-isometry characterization `(u(x/2) + u((x+1)/2)) / 2 = u(x)` and `u ≡ 1` witness.
* `Papers.arxiv_2508_05042.doublingMap_unitary_symbol_eq_iff`,
  `Papers.arxiv_2508_05042.isSemiUnitary_realMulOp_compOp_doublingMap_iff_ae_zero`,
  `Papers.arxiv_2508_05042.not_isSemiUnitary_realMulOp_compOp_doublingMap_of_ae_pos`:
  `M_u`-unitarity symbol equivalence, characterization `IsSemiUnitary M_u C_{doublingMap} ↔ u =ᵐ 0`,
  and non-unitarity for every `0 <ᵐ[volume] u`.
* `Papers.arxiv_2508_05042.tentMap_normal_symbol_eq_iff`,
  `Papers.arxiv_2508_05042.not_isSemiNormal_realMulOp_compOp_tentMap_of_ae_pos`,
  `Papers.arxiv_2508_05042.not_isSemiNormal_realMulOp_one_compOp_tentMap`,
  `Papers.arxiv_2508_05042.isSemiIsometry_realMulOp_compOp_tentMap_iff`,
  `Papers.arxiv_2508_05042.isSemiIsometry_realMulOp_one_compOp_tentMap`,
  `Papers.arxiv_2508_05042.tentMap_unitary_symbol_eq_iff`,
  `Papers.arxiv_2508_05042.isSemiUnitary_realMulOp_compOp_tentMap_iff_ae_zero`,
  `Papers.arxiv_2508_05042.not_isSemiUnitary_realMulOp_compOp_tentMap_of_ae_pos`,
  `Papers.arxiv_2508_05042.not_isSemiUnitary_realMulOp_one_compOp_tentMap`,
  `Papers.arxiv_2508_05042.tentMap_one_satisfies_scalar_eqs`:
  analogous `M_u`-normality, `M_u`-isometry, and `M_u`-unitarity results and `u ≡ 1`
  counterexamples for `tentMap` on `(I, volume)`.
* `Papers.arxiv_2508_05042.exists_isSemiSelfAdjoint_ne_semiAdjoint`,
  `Papers.arxiv_2508_05042.exists_realMulOp_compOp_all_classes_witness`:
  Section 1 counterexample (`T^{\sharp_A} ≠ T` for `A`-self-adjoint `T`) and unconditional
  non-degenerate joint-hypothesis witness across Theorems 2.1–2.8 and the Moore–Penrose
  representation on `(Fin 3, Measure.count)`.

## Source correspondence

* Section 1 (`e.a.tex`, line 229): `exists_isSemiSelfAdjoint_ne_semiAdjoint` refuting `T = T^\sharp`
  for `A`-self-adjoint operators.
* Section 2, Theorems 2.1–2.8 (`e.a.tex`, lines 251–532): joint non-degenerate witness
  `exists_realMulOp_compOp_all_classes_witness`.
* Section 3, Example 3.1 (`e.a.tex`, lines 630–677): `M_u`-normality, `u(0) = u(1/2)` and
  `u(x) = e^x`, `M_u`-isometry, and `M_u`-unitarity for the doubling map on `[0, 1]`.
* Section 3, Example 3.2 (`e.a.tex`, lines 681–735): `M_u`-normality, `M_u`-isometry, and
  `M_u`-unitarity for the tent map on `[0, 1]`.

## Formalization Notes

* In Section 1 (`e.a.tex`, line 229, `arXiv:2508.05042v1`), the parenthetical remark writes
  `T = T^\sharp` for `A`-self-adjoint operators (`A T = T^* A`); on `(Fin 2, Measure.count)` with
  `u = ![1, 0]` (`0 ≤ M_u`) and `φ = id`, `C_{id}` is `M_u`-self-adjoint with
  `M_u.semiAdjoint C_{id} ≠ C_{id}` (`exists_isSemiSelfAdjoint_ne_semiAdjoint`).
* In Examples 3.1 and 3.2 (`e.a.tex`, lines 658–661, 673–676, 716–722, 730–733,
  `arXiv:2508.05042v1`), the displayed scalar equations for `M_u`-normality and `M_u`-unitarity
  are equivalent to the abstract measure-theoretic symbol identities
  (`doublingMap_normal_symbol_eq_iff`, `doublingMap_unitary_symbol_eq_iff`,
  `tentMap_normal_symbol_eq_iff`, `tentMap_unitary_symbol_eq_iff`), but for any `u ∈ L^∞(volume)`
  with `0 <ᵐ[volume] u` neither `C_{doublingMap}` nor `C_{tentMap}` can be `M_u`-normal or
  `M_u`-unitary because `E^φ ≠ I` (`not_isSemiNormal_realMulOp_compOp_doublingMap_of_ae_pos`,
  `not_isSemiUnitary_realMulOp_compOp_doublingMap_of_ae_pos`,
  `not_isSemiNormal_realMulOp_compOp_tentMap_of_ae_pos`,
  `not_isSemiUnitary_realMulOp_compOp_tentMap_of_ae_pos`); for `0 ≤ᵐ[volume] u`, `M_u`-unitarity
  holds if and only if `u =ᵐ[volume] 0`
  (`isSemiUnitary_realMulOp_compOp_doublingMap_iff_ae_zero`,
  `isSemiUnitary_realMulOp_compOp_tentMap_iff_ae_zero`), and `u ≡ 1` satisfies every scalar
  equation identically while failing both `M_1`-normality and `M_1`-unitarity
  (`tentMap_one_satisfies_scalar_eqs`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2508_05042

open MeasureTheory ContinuousLinearMap Set
open scoped ENNReal unitInterval

/-! ### Private Two-Branch Symbol and Unitarity Helpers -/

section PrivateHelpers

private theorem two_branch_normal_symbol_eq_iff {u : I → ℝ}
    (hu_pos : ∀ᵐ x ∂(volume : Measure I), 0 < u x)
    {φ l r : I → I} (hφ_mp : MeasurePreserving φ (volume : Measure I) volume)
    (hrn : rnDensity (volume : Measure I) φ =ᵐ[volume] 1)
    (hJ : weightedJacobian (volume : Measure I) φ u =ᵐ[volume]
      fun y : I ↦ (u (l y) + u (r y)) / 2) :
    ((fun x ↦ (if u (φ x) ≠ 0 then
        (u (φ x))⁻¹ * rnDensity (volume : Measure I) φ (φ x)
      else 0) * u x) =ᵐ[volume]
      fun x ↦ if u x ≠ 0 then
        (u x)⁻¹ * weightedJacobian (volume : Measure I) φ u x else 0) ↔
      (fun x : I ↦ u x / u (φ x)) =ᵐ[volume]
        fun x : I ↦ (u (l x) + u (r x)) / (2 * u x) := by
  have hh_comp := hφ_mp.quasiMeasurePreserving.ae_eq_comp hrn
  have hu_comp_pos := hφ_mp.quasiMeasurePreserving.ae hu_pos
  have hiff : ∀ᵐ x ∂(volume : Measure I),
      ((if u (φ x) ≠ 0 then
          (u (φ x))⁻¹ * rnDensity (volume : Measure I) φ (φ x)
        else 0) * u x =
        if u x ≠ 0 then
          (u x)⁻¹ * weightedJacobian (volume : Measure I) φ u x else 0) ↔
      (u x / u (φ x) = (u (l x) + u (r x)) / (2 * u x)) := by
    filter_upwards [hJ, hh_comp, hu_pos, hu_comp_pos] with x hJx hhx hux hucx
    dsimp only [Function.comp_apply, Pi.one_apply] at hhx
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hucx.ne' h, hhx, mul_one,
      ite_eq_left_iff.mpr fun h ↦ absurd hux.ne' h, hJx]
    have hlhs : (u (φ x))⁻¹ * u x = u x / u (φ x) := by ring
    have hrhs : (u x)⁻¹ * ((u (l x) + u (r x)) / 2) =
        (u (l x) + u (r x)) / (2 * u x) := by ring
    rw [hlhs, hrhs]
  exact Filter.eventually_congr hiff

private theorem two_branch_unitary_symbol_eq_iff {u : I → ℝ}
    {φ l r : I → I} (hφ_mp : MeasurePreserving φ (volume : Measure I) volume)
    (hrn : rnDensity (volume : Measure I) φ =ᵐ[volume] 1)
    (hJ : weightedJacobian (volume : Measure I) φ u =ᵐ[volume]
      fun y : I ↦ (u (l y) + u (r y)) / 2) :
    (weightedJacobian (volume : Measure I) φ u =ᵐ[volume] u ∧
        (fun x ↦ u (φ x) *
          rnDensity (volume : Measure I) φ (φ x)) =ᵐ[volume] u) ↔
      ((fun x : I ↦ (u (l x) + u (r x)) / 2) =ᵐ[volume] u ∧
        (fun x : I ↦ u (φ x)) =ᵐ[volume] u) := by
  have hh_comp : (fun x ↦ u (φ x) * rnDensity (volume : Measure I) φ (φ x)) =ᵐ[volume]
      fun x ↦ u (φ x) := by
    filter_upwards [hφ_mp.quasiMeasurePreserving.ae_eq_comp hrn] with x hx
    dsimp only [Function.comp_apply, Pi.one_apply] at hx
    rw [hx, mul_one]
  exact and_congr
    ⟨fun h ↦ hJ.symm.trans h, fun h ↦ hJ.trans h⟩
    ⟨fun h ↦ hh_comp.symm.trans h, fun h ↦ hh_comp.trans h⟩

private theorem ae_zero_of_condExpQuotL2_two_branches {u : I → ℝ} {φ l r : I → I}
    (hφ_mp : MeasurePreserving φ (volume : Measure I) volume)
    (hl : HasBoundedCompositionOp (volume : Measure I) l)
    (hr : HasBoundedCompositionOp (volume : Measure I) r)
    (hquot_eq : ∀ f : Lp ℂ 2 (volume : Measure I),
      condExpQuotL2 (volume : Measure I) φ hφ_mp.measurable f =ᵐ[volume]
        fun y : I ↦ (2 : ℂ)⁻¹ * (f (l y) + f (r y)))
    (hl_mem : ∀ y : I, l y ∈ Iic (⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩ : I))
    (hr_notMem : ∀ᵐ y ∂(volume : Measure I),
      r y ∉ Iic (⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩ : I))
    (hcond : ∀ f : Lp ℂ 2 (volume : Measure I),
      (fun x ↦ (u x : ℂ) * condExpL2Op (volume : Measure I) φ hφ_mp.measurable f x) =ᵐ[volume]
        fun x ↦ (u x : ℂ) * f x) :
    u =ᵐ[volume] 0 := by
  let μ : Measure I := volume
  let half : I := ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩
  have hμ : μ (Iic half) ≠ ∞ := measure_ne_top μ (Iic half)
  let f : Lp ℂ 2 μ := indicatorConstLp 2 measurableSet_Iic hμ (1 : ℂ)
  have hf_coe : (f : I → ℂ) =ᵐ[μ] (Iic half).indicator (fun _ ↦ (1 : ℂ)) :=
    indicatorConstLp_coeFn
  have hfl : (fun y ↦ (f : I → ℂ) (l y)) =ᵐ[μ] fun _ ↦ (1 : ℂ) := by
    filter_upwards [hl.quasiMeasurePreserving.ae_eq_comp hf_coe] with y hy
    change ((f : I → ℂ) ∘ l) y = 1
    rw [hy, Function.comp_apply, Set.indicator_of_mem (hl_mem y)]
  have hfr : (fun y ↦ (f : I → ℂ) (r y)) =ᵐ[μ] fun _ ↦ (0 : ℂ) := by
    filter_upwards [hr.quasiMeasurePreserving.ae_eq_comp hf_coe, hr_notMem] with y hy hnot
    change ((f : I → ℂ) ∘ r) y = 0
    rw [hy, Function.comp_apply, Set.indicator_of_notMem hnot]
  have hquot : condExpQuotL2 μ φ hφ_mp.measurable f =ᵐ[μ] fun _ ↦ (2 : ℂ)⁻¹ := by
    filter_upwards [hquot_eq f, hfl, hfr] with y hq hly hry
    rw [hq, hly, hry, add_zero, mul_one]
  have hcond_f : (condExpL2Op μ φ hφ_mp.measurable f : I → ℂ) =ᵐ[μ] fun _ ↦ (2 : ℂ)⁻¹ :=
    (condExpQuotL2_comp_ae_eq μ φ hφ_mp.measurable f).symm.trans
      (hφ_mp.quasiMeasurePreserving.ae_eq_comp hquot)
  filter_upwards [hcond f, hcond_f, hf_coe] with x hfx hcx hix
  rw [hcx, hix] at hfx
  change u x = 0
  by_cases hux : u x = 0
  · exact hux
  · exfalso
    have hval := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hux) hfx
    by_cases hx : x ∈ Iic half
    · rw [Set.indicator_of_mem hx] at hval
      norm_num at hval
    · rw [Set.indicator_of_notMem hx] at hval
      norm_num at hval

private theorem isSemiUnitary_realMulOp_of_ae_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {u : X → ℝ}
    (hu : MemLp u ∞ μ) (hu0 : u =ᵐ[μ] 0)
    (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    IsSemiUnitary (realMulOp μ u hu) T := by
  have hzero : realMulOp μ u hu = 0 := by
    rw [realMulOp_def, mulOp_eq_zero_iff_ae_eq_zero]
    filter_upwards [hu0] with x hx
    simp [hx]
  rw [hzero, isSemiUnitary_iff]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩ <;> simp [deformedNorm_def]

end PrivateHelpers

/-! ### Part A: Example 3.1 — Doubling Map on `(I, volume)` (`e.a.tex`, lines 630–677) -/

section DoublingExample

/-- Equivalence between the abstract `M_u`-normality symbol equation and the explicit scalar
identity `u(x) / u(doublingMap x) = (u(x / 2) + u((1 + x) / 2)) / (2 u(x))` on `(I, volume)`
(`e.a.tex`, line 660) whenever `0 <ᵐ[volume] u`. -/
theorem doublingMap_normal_symbol_eq_iff {u : I → ℝ} (hu : MemLp u ∞ volume)
    (hu_pos : ∀ᵐ x ∂(volume : Measure I), 0 < u x) :
    ((fun x ↦ (if u (doublingMap x) ≠ 0 then
        (u (doublingMap x))⁻¹ * rnDensity (volume : Measure I) doublingMap (doublingMap x)
      else 0) * u x) =ᵐ[volume]
      fun x ↦ if u x ≠ 0 then
        (u x)⁻¹ * weightedJacobian (volume : Measure I) doublingMap u x else 0) ↔
      (fun x : I ↦ u x / u (doublingMap x)) =ᵐ[volume]
        fun x : I ↦ (u (doublingLeft x) + u (doublingRight x)) / (2 * u x) :=
  two_branch_normal_symbol_eq_iff hu_pos measurePreserving_doublingMap
    rnDensity_doublingMap_ae_eq_one
    (weightedJacobian_doublingMap_ae_eq hu.aemeasurable (hu_pos.mono fun _ hx ↦ hx.le))

/-- Pointwise evaluation at `x = 0` (`e.a.tex`, line 662): if `0 < u x` everywhere on `I` and the
scalar equation of Example 3.1 holds at `0`, then `u 0 = u ⟨1 / 2, ...⟩`. -/
theorem doublingMap_normal_eq_implies_zero_eq_half {u : I → ℝ} (hu_pos : ∀ x : I, 0 < u x)
    (heq0 : u 0 / u (doublingMap 0) =
      (u (doublingLeft 0) + u (doublingRight 0)) / (2 * u 0)) :
    u 0 = u ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩ := by
  have hd0 : doublingMap 0 = 0 := by
    ext
    rw [coe_doublingMap_le (by norm_num)]
    norm_num
  have hdl0 : doublingLeft 0 = 0 := by
    ext
    rw [coe_doublingLeft]
    norm_num
  have hdr0 : doublingRight 0 = ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩ := by
    ext
    rw [coe_doublingRight]
    norm_num
  rw [hd0, hdl0, hdr0, div_self (hu_pos 0).ne'] at heq0
  have h2u : 2 * u 0 ≠ 0 := mul_ne_zero two_ne_zero (hu_pos 0).ne'
  rw [eq_div_iff h2u] at heq0
  linarith

/-- For the exponential weight `u(x) = e^x` on `I` (`e.a.tex`, line 662), `u(0) ≠ u(1/2)` and
`C_{doublingMap}` is not `M_u`-normal. -/
theorem not_isSemiNormal_realMulOp_exp_compOp_doublingMap
    (hu : MemLp (fun x : I ↦ Real.exp (x : ℝ)) ∞ (volume : Measure I) :=
      memLp_top_of_bound
        (Real.continuous_exp.comp continuous_subtype_val).aestronglyMeasurable
        (Real.exp 1) (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr x.2.2))
    (hφ : HasBoundedCompositionOp (volume : Measure I) doublingMap :=
      hasBoundedCompositionOp_doublingMap) :
    let u : I → ℝ := fun x ↦ Real.exp (x : ℝ)
    u 0 ≠ u ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩ ∧
      ¬ IsSemiNormal (realMulOp (volume : Measure I) u hu)
          (compOp (volume : Measure I) doublingMap hφ) := by
  intro u
  have hrn_pos : ∀ᵐ x ∂(volume : Measure I), 0 < rnDensity (volume : Measure I) doublingMap x :=
    rnDensity_doublingMap_ae_eq_one.mono fun _ hx ↦ by rw [hx, Pi.one_apply]; exact zero_lt_one
  refine ⟨fun h0 ↦ ?_, fun hnorm ↦ ?_⟩
  · have heq : (0 : ℝ) = 1 / 2 := Real.exp_injective h0
    norm_num at heq
  · have hid := condExpL2Op_eq_id_of_isSemiNormal_realMulOp_compOp hu
      (Filter.Eventually.of_forall fun x ↦ Real.exp_pos (x : ℝ)) hφ hrn_pos hnorm
    exact condExpL2Op_doublingMap_ne_id hid

/-- **Non-normality of `C_{doublingMap}` for every almost-everywhere positive weight** on
`(I, volume)`: for any `u ∈ L^∞(volume)` with `0 <ᵐ[volume] u`, `C_{doublingMap}` is never
`M_u`-normal. -/
theorem not_isSemiNormal_realMulOp_compOp_doublingMap_of_ae_pos {u : I → ℝ}
    (hu : MemLp u ∞ (volume : Measure I))
    (hu_pos : ∀ᵐ x ∂(volume : Measure I), 0 < u x)
    (hφ : HasBoundedCompositionOp (volume : Measure I) doublingMap :=
      hasBoundedCompositionOp_doublingMap) :
    ¬ IsSemiNormal (realMulOp (volume : Measure I) u hu)
        (compOp (volume : Measure I) doublingMap hφ) := fun hnorm ↦
  condExpL2Op_doublingMap_ne_id
    (condExpL2Op_eq_id_of_isSemiNormal_realMulOp_compOp hu hu_pos hφ
      (rnDensity_doublingMap_ae_eq_one.mono fun _ hx ↦ by rw [hx, Pi.one_apply]; exact zero_lt_one)
      hnorm)

/-- **`M_u`-isometry characterization for the doubling map (`e.a.tex`, line 668)**: for
`u ∈ L^∞(volume)` with `0 ≤ᵐ[volume] u`, `C_{doublingMap}` is an `M_u`-isometry if and only if
`(u(x / 2) + u((x + 1) / 2)) / 2 = u(x)` almost everywhere on `I`. -/
theorem isSemiIsometry_realMulOp_compOp_doublingMap_iff {u : I → ℝ}
    (hu : MemLp u ∞ (volume : Measure I))
    (hu_nn : 0 ≤ᵐ[volume] u)
    (hφ : HasBoundedCompositionOp (volume : Measure I) doublingMap :=
      hasBoundedCompositionOp_doublingMap) :
    IsSemiIsometry (realMulOp (volume : Measure I) u hu)
        (compOp (volume : Measure I) doublingMap hφ) ↔
      (fun x : I ↦ (u (doublingLeft x) + u (doublingRight x)) / 2) =ᵐ[volume] u := by
  rw [isSemiIsometry_realMulOp_compOp_iff hu hu_nn hφ]
  have hJ := weightedJacobian_doublingMap_ae_eq hu.aemeasurable hu_nn
  exact ⟨fun h ↦ hJ.symm.trans h, fun h ↦ hJ.trans h⟩

/-- Concrete positive witness for Example 3.1: for `u ≡ 1`, `C_{doublingMap}` is an
`M_1`-isometry on `L²(I)`. -/
theorem isSemiIsometry_realMulOp_one_compOp_doublingMap
    (hu : MemLp (fun _ : I ↦ (1 : ℝ)) ∞ (volume : Measure I) := memLp_top_const 1)
    (hφ : HasBoundedCompositionOp (volume : Measure I) doublingMap :=
      hasBoundedCompositionOp_doublingMap) :
    IsSemiIsometry (realMulOp (volume : Measure I) (fun _ : I ↦ (1 : ℝ)) hu)
      (compOp (volume : Measure I) doublingMap hφ) := by
  rw [isSemiIsometry_realMulOp_compOp_doublingMap_iff hu
    (Filter.Eventually.of_forall fun _ ↦ zero_le_one) hφ]
  refine Filter.Eventually.of_forall fun _ ↦ ?_
  norm_num

/-- Equivalence between the abstract `M_u`-unitarity symbol equations and the explicit scalar
equations `(u(x / 2) + u((x + 1) / 2)) / 2 = u(x)` and `u(doublingMap x) = u(x)` on `(I, volume)`
(`e.a.tex`, line 675) for `0 ≤ᵐ[volume] u`. -/
theorem doublingMap_unitary_symbol_eq_iff {u : I → ℝ} (hu : MemLp u ∞ volume)
    (hu_nn : 0 ≤ᵐ[volume] u) :
    (weightedJacobian (volume : Measure I) doublingMap u =ᵐ[volume] u ∧
        (fun x ↦ u (doublingMap x) *
          rnDensity (volume : Measure I) doublingMap (doublingMap x)) =ᵐ[volume] u) ↔
      ((fun x : I ↦ (u (doublingLeft x) + u (doublingRight x)) / 2) =ᵐ[volume] u ∧
        (fun x : I ↦ u (doublingMap x)) =ᵐ[volume] u) :=
  two_branch_unitary_symbol_eq_iff measurePreserving_doublingMap
    rnDensity_doublingMap_ae_eq_one (weightedJacobian_doublingMap_ae_eq hu.aemeasurable hu_nn)

/-- **Exact `M_u`-unitarity characterization for `C_{doublingMap}`**: for `u ∈ L^∞(volume)` with
`0 ≤ᵐ[volume] u`, `C_{doublingMap}` is `M_u`-unitary if and only if `u =ᵐ[volume] 0`. -/
theorem isSemiUnitary_realMulOp_compOp_doublingMap_iff_ae_zero {u : I → ℝ}
    (hu : MemLp u ∞ (volume : Measure I))
    (hu_nn : 0 ≤ᵐ[volume] u)
    (hφ : HasBoundedCompositionOp (volume : Measure I) doublingMap :=
      hasBoundedCompositionOp_doublingMap) :
    IsSemiUnitary (realMulOp (volume : Measure I) u hu)
        (compOp (volume : Measure I) doublingMap hφ) ↔
      u =ᵐ[volume] 0 := by
  refine ⟨fun hunit ↦ ?_, fun hu0 ↦
    isSemiUnitary_realMulOp_of_ae_zero (μ := (volume : Measure I)) hu hu0
      (compOp (volume : Measure I) doublingMap hφ)⟩
  obtain ⟨-, -, hcond⟩ := (isSemiUnitary_realMulOp_compOp_iff_unpacked hu hu_nn hφ).mp hunit
  refine ae_zero_of_condExpQuotL2_two_branches measurePreserving_doublingMap
    hasBoundedCompositionOp_doublingLeft hasBoundedCompositionOp_doublingRight
    condExpQuotL2_doublingMap_ae_eq (fun y ↦ ?_) ?_ hcond
  · rw [mem_Iic, ← Subtype.coe_le_coe, coe_doublingLeft]
    linarith [y.2.2]
  · rw [ae_iff]
    refine measure_mono_null (fun y hy ↦ ?_) (measure_singleton (0 : I))
    have hy' : doublingRight y ∈ Iic (⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩ : I) :=
      not_not.mp hy
    rw [mem_Iic, ← Subtype.coe_le_coe, coe_doublingRight] at hy'
    rw [mem_singleton_iff]
    ext
    change (y : ℝ) = 0
    linarith [y.2.1]

/-- **Non-unitarity of `C_{doublingMap}` for every almost-everywhere positive weight** on
`(I, volume)`: for any `u ∈ L^∞(volume)` with `0 <ᵐ[volume] u`, `C_{doublingMap}` is never
`M_u`-unitary. -/
theorem not_isSemiUnitary_realMulOp_compOp_doublingMap_of_ae_pos {u : I → ℝ}
    (hu : MemLp u ∞ (volume : Measure I))
    (hu_pos : ∀ᵐ x ∂(volume : Measure I), 0 < u x)
    (hφ : HasBoundedCompositionOp (volume : Measure I) doublingMap :=
      hasBoundedCompositionOp_doublingMap) :
    ¬ IsSemiUnitary (realMulOp (volume : Measure I) u hu)
        (compOp (volume : Measure I) doublingMap hφ) := fun hunit ↦
  condExpL2Op_doublingMap_ne_id
    (condExpL2Op_eq_id_of_isSemiUnitary_realMulOp_compOp hu hu_pos hφ hunit)

end DoublingExample

/-! ### Part B: Example 3.2 — Tent Map on `(I, volume)` (`e.a.tex`, lines 681–735) -/

section TentExample

/-- Equivalence between the abstract `M_u`-normality symbol equation and the explicit scalar
identity `u(x) / u(tentMap x) = (u((1 - x) / 2) + u((1 + x) / 2)) / (2 u(x))` on `(I, volume)`
(`e.a.tex`, lines 717–721) whenever `0 <ᵐ[volume] u`. -/
theorem tentMap_normal_symbol_eq_iff {u : I → ℝ} (hu : MemLp u ∞ volume)
    (hu_pos : ∀ᵐ x ∂(volume : Measure I), 0 < u x) :
    ((fun x ↦ (if u (tentMap x) ≠ 0 then
        (u (tentMap x))⁻¹ * rnDensity (volume : Measure I) tentMap (tentMap x)
      else 0) * u x) =ᵐ[volume]
      fun x ↦ if u x ≠ 0 then
        (u x)⁻¹ * weightedJacobian (volume : Measure I) tentMap u x else 0) ↔
      (fun x : I ↦ u x / u (tentMap x)) =ᵐ[volume]
        fun x : I ↦ (u (tentLeft x) + u (tentRight x)) / (2 * u x) :=
  two_branch_normal_symbol_eq_iff hu_pos measurePreserving_tentMap
    rnDensity_tentMap_ae_eq_one
    (weightedJacobian_tentMap_ae_eq hu.aemeasurable (hu_pos.mono fun _ hx ↦ hx.le))

/-- **Non-normality of `C_{tentMap}` for every almost-everywhere positive weight** on
`(I, volume)`: for any `u ∈ L^∞(volume)` with `0 <ᵐ[volume] u`, `C_{tentMap}` is never
`M_u`-normal. -/
theorem not_isSemiNormal_realMulOp_compOp_tentMap_of_ae_pos {u : I → ℝ}
    (hu : MemLp u ∞ (volume : Measure I))
    (hu_pos : ∀ᵐ x ∂(volume : Measure I), 0 < u x)
    (hφ : HasBoundedCompositionOp (volume : Measure I) tentMap :=
      hasBoundedCompositionOp_tentMap) :
    ¬ IsSemiNormal (realMulOp (volume : Measure I) u hu)
        (compOp (volume : Measure I) tentMap hφ) := fun hnorm ↦
  condExpL2Op_tentMap_ne_id
    (condExpL2Op_eq_id_of_isSemiNormal_realMulOp_compOp hu hu_pos hφ
      (rnDensity_tentMap_ae_eq_one.mono fun _ hx ↦ by rw [hx, Pi.one_apply]; exact zero_lt_one)
      hnorm)

/-- Concrete counterexample for Example 3.2: for `u ≡ 1`, `C_{tentMap}` is not `M_1`-normal on
`L²(I)` even though the scalar equation of `e.a.tex` lines 717–721 holds identically. -/
theorem not_isSemiNormal_realMulOp_one_compOp_tentMap
    (hu : MemLp (fun _ : I ↦ (1 : ℝ)) ∞ (volume : Measure I) := memLp_top_const 1)
    (hφ : HasBoundedCompositionOp (volume : Measure I) tentMap :=
      hasBoundedCompositionOp_tentMap) :
    ¬ IsSemiNormal (realMulOp (volume : Measure I) (fun _ : I ↦ (1 : ℝ)) hu)
        (compOp (volume : Measure I) tentMap hφ) :=
  not_isSemiNormal_realMulOp_compOp_tentMap_of_ae_pos hu
    (Filter.Eventually.of_forall fun _ ↦ zero_lt_one) hφ

/-- **`M_u`-isometry characterization for the tent map (`e.a.tex`, line 727)**: for
`u ∈ L^∞(volume)` with `0 ≤ᵐ[volume] u`, `C_{tentMap}` is an `M_u`-isometry if and only if
`(u((1 - x) / 2) + u((1 + x) / 2)) / 2 = u(x)` almost everywhere on `I`. -/
theorem isSemiIsometry_realMulOp_compOp_tentMap_iff {u : I → ℝ}
    (hu : MemLp u ∞ (volume : Measure I))
    (hu_nn : 0 ≤ᵐ[volume] u)
    (hφ : HasBoundedCompositionOp (volume : Measure I) tentMap :=
      hasBoundedCompositionOp_tentMap) :
    IsSemiIsometry (realMulOp (volume : Measure I) u hu)
        (compOp (volume : Measure I) tentMap hφ) ↔
      (fun x : I ↦ (u (tentLeft x) + u (tentRight x)) / 2) =ᵐ[volume] u := by
  rw [isSemiIsometry_realMulOp_compOp_iff hu hu_nn hφ]
  have hJ := weightedJacobian_tentMap_ae_eq hu.aemeasurable hu_nn
  exact ⟨fun h ↦ hJ.symm.trans h, fun h ↦ hJ.trans h⟩

/-- Concrete positive witness for Example 3.2: for `u ≡ 1`, `C_{tentMap}` is an
`M_1`-isometry on `L²(I)`. -/
theorem isSemiIsometry_realMulOp_one_compOp_tentMap
    (hu : MemLp (fun _ : I ↦ (1 : ℝ)) ∞ (volume : Measure I) := memLp_top_const 1)
    (hφ : HasBoundedCompositionOp (volume : Measure I) tentMap :=
      hasBoundedCompositionOp_tentMap) :
    IsSemiIsometry (realMulOp (volume : Measure I) (fun _ : I ↦ (1 : ℝ)) hu)
      (compOp (volume : Measure I) tentMap hφ) := by
  rw [isSemiIsometry_realMulOp_compOp_tentMap_iff hu
    (Filter.Eventually.of_forall fun _ ↦ zero_le_one) hφ]
  refine Filter.Eventually.of_forall fun _ ↦ ?_
  norm_num

/-- Equivalence between the abstract `M_u`-unitarity symbol equations and the explicit scalar
equations `(u((1 - x) / 2) + u((1 + x) / 2)) / 2 = u(x)` and `u(tentMap x) = u(x)` on
`(I, volume)` (`e.a.tex`, line 732) for `0 ≤ᵐ[volume] u`. -/
theorem tentMap_unitary_symbol_eq_iff {u : I → ℝ} (hu : MemLp u ∞ volume)
    (hu_nn : 0 ≤ᵐ[volume] u) :
    (weightedJacobian (volume : Measure I) tentMap u =ᵐ[volume] u ∧
        (fun x ↦ u (tentMap x) *
          rnDensity (volume : Measure I) tentMap (tentMap x)) =ᵐ[volume] u) ↔
      ((fun x : I ↦ (u (tentLeft x) + u (tentRight x)) / 2) =ᵐ[volume] u ∧
        (fun x : I ↦ u (tentMap x)) =ᵐ[volume] u) :=
  two_branch_unitary_symbol_eq_iff measurePreserving_tentMap
    rnDensity_tentMap_ae_eq_one (weightedJacobian_tentMap_ae_eq hu.aemeasurable hu_nn)

/-- **Exact `M_u`-unitarity characterization for `C_{tentMap}`**: for `u ∈ L^∞(volume)` with
`0 ≤ᵐ[volume] u`, `C_{tentMap}` is `M_u`-unitary if and only if `u =ᵐ[volume] 0`. -/
theorem isSemiUnitary_realMulOp_compOp_tentMap_iff_ae_zero {u : I → ℝ}
    (hu : MemLp u ∞ (volume : Measure I))
    (hu_nn : 0 ≤ᵐ[volume] u)
    (hφ : HasBoundedCompositionOp (volume : Measure I) tentMap :=
      hasBoundedCompositionOp_tentMap) :
    IsSemiUnitary (realMulOp (volume : Measure I) u hu)
        (compOp (volume : Measure I) tentMap hφ) ↔
      u =ᵐ[volume] 0 := by
  refine ⟨fun hunit ↦ ?_, fun hu0 ↦
    isSemiUnitary_realMulOp_of_ae_zero (μ := (volume : Measure I)) hu hu0
      (compOp (volume : Measure I) tentMap hφ)⟩
  obtain ⟨-, -, hcond⟩ := (isSemiUnitary_realMulOp_compOp_iff_unpacked hu hu_nn hφ).mp hunit
  refine ae_zero_of_condExpQuotL2_two_branches measurePreserving_tentMap
    hasBoundedCompositionOp_tentLeft hasBoundedCompositionOp_tentRight
    condExpQuotL2_tentMap_ae_eq (fun y ↦ ?_) ?_ hcond
  · rw [mem_Iic, ← Subtype.coe_le_coe, coe_tentLeft]
    linarith [y.2.1]
  · rw [ae_iff]
    refine measure_mono_null (fun y hy ↦ ?_) (measure_singleton (0 : I))
    have hy' : tentRight y ∈ Iic (⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩ : I) :=
      not_not.mp hy
    rw [mem_Iic, ← Subtype.coe_le_coe, coe_tentRight] at hy'
    rw [mem_singleton_iff]
    ext
    change (y : ℝ) = 0
    linarith [y.2.1]

/-- **Non-unitarity of `C_{tentMap}` for every almost-everywhere positive weight** on `(I, volume)`:
for any `u ∈ L^∞(volume)` with `0 <ᵐ[volume] u`, `C_{tentMap}` is never `M_u`-unitary. -/
theorem not_isSemiUnitary_realMulOp_compOp_tentMap_of_ae_pos {u : I → ℝ}
    (hu : MemLp u ∞ (volume : Measure I))
    (hu_pos : ∀ᵐ x ∂(volume : Measure I), 0 < u x)
    (hφ : HasBoundedCompositionOp (volume : Measure I) tentMap :=
      hasBoundedCompositionOp_tentMap) :
    ¬ IsSemiUnitary (realMulOp (volume : Measure I) u hu)
        (compOp (volume : Measure I) tentMap hφ) := fun hunit ↦
  condExpL2Op_tentMap_ne_id
    (condExpL2Op_eq_id_of_isSemiUnitary_realMulOp_compOp hu hu_pos hφ hunit)

/-- Concrete counterexample for Example 3.2: for `u ≡ 1`, `C_{tentMap}` is not `M_1`-unitary on
`L²(I)` even though both scalar equations of `e.a.tex` line 732 hold identically. -/
theorem not_isSemiUnitary_realMulOp_one_compOp_tentMap
    (hu : MemLp (fun _ : I ↦ (1 : ℝ)) ∞ (volume : Measure I) := memLp_top_const 1)
    (hφ : HasBoundedCompositionOp (volume : Measure I) tentMap :=
      hasBoundedCompositionOp_tentMap) :
    ¬ IsSemiUnitary (realMulOp (volume : Measure I) (fun _ : I ↦ (1 : ℝ)) hu)
        (compOp (volume : Measure I) tentMap hφ) :=
  not_isSemiUnitary_realMulOp_compOp_tentMap_of_ae_pos hu
    (Filter.Eventually.of_forall fun _ ↦ zero_lt_one) hφ

/-- Combined scalar-equation satisfaction and non-normality / non-unitarity counterexample for
`tentMap` with `u ≡ 1` (`e.a.tex`, lines 717–721 and 732): for `u ≡ 1`, both the normality
scalar equation and both unitarity scalar equations hold identically on `I`, yet `C_{tentMap}`
is neither `M_1`-normal nor `M_1`-unitary. -/
theorem tentMap_one_satisfies_scalar_eqs
    (hu : MemLp (fun _ : I ↦ (1 : ℝ)) ∞ (volume : Measure I) := memLp_top_const 1)
    (hφ : HasBoundedCompositionOp (volume : Measure I) tentMap :=
      hasBoundedCompositionOp_tentMap) :
    let u : I → ℝ := fun _ ↦ 1
    (∀ x : I, u x / u (tentMap x) = (u (tentLeft x) + u (tentRight x)) / (2 * u x)) ∧
      ((fun x ↦ (if u (tentMap x) ≠ 0 then
          (u (tentMap x))⁻¹ * rnDensity (volume : Measure I) tentMap (tentMap x)
        else 0) * u x) =ᵐ[volume]
        fun x ↦ if u x ≠ 0 then
          (u x)⁻¹ * weightedJacobian (volume : Measure I) tentMap u x else 0) ∧
      (∀ x : I, (u (tentLeft x) + u (tentRight x)) / 2 = u x ∧ u (tentMap x) = u x) ∧
      (weightedJacobian (volume : Measure I) tentMap u =ᵐ[volume] u ∧
        (fun x ↦ u (tentMap x) *
          rnDensity (volume : Measure I) tentMap (tentMap x)) =ᵐ[volume] u) ∧
      ¬ IsSemiNormal (realMulOp (volume : Measure I) u hu)
          (compOp (volume : Measure I) tentMap hφ) ∧
      ¬ IsSemiUnitary (realMulOp (volume : Measure I) u hu)
          (compOp (volume : Measure I) tentMap hφ) := by
  intro u
  have hpos : ∀ᵐ x ∂(volume : Measure I), 0 < u x :=
    Filter.Eventually.of_forall fun _ ↦ zero_lt_one
  have hnn : 0 ≤ᵐ[volume] u := Filter.Eventually.of_forall fun _ ↦ zero_le_one
  have hnorm_sym : ((fun x ↦ (if u (tentMap x) ≠ 0 then
      (u (tentMap x))⁻¹ * rnDensity (volume : Measure I) tentMap (tentMap x)
    else 0) * u x) =ᵐ[volume]
    fun x ↦ if u x ≠ 0 then
      (u x)⁻¹ * weightedJacobian (volume : Measure I) tentMap u x else 0) :=
    (tentMap_normal_symbol_eq_iff hu hpos).mpr
      (Filter.Eventually.of_forall fun x ↦ by norm_num [u])
  have hunit_sym : weightedJacobian (volume : Measure I) tentMap u =ᵐ[volume] u ∧
      (fun x ↦ u (tentMap x) *
        rnDensity (volume : Measure I) tentMap (tentMap x)) =ᵐ[volume] u :=
    (tentMap_unitary_symbol_eq_iff hu hnn).mpr
      ⟨Filter.Eventually.of_forall fun x ↦ by norm_num [u],
       Filter.Eventually.of_forall fun _ ↦ rfl⟩
  refine ⟨fun x ↦ by norm_num [u], hnorm_sym, fun x ↦ ⟨by norm_num [u], rfl⟩, hunit_sym,
    not_isSemiNormal_realMulOp_one_compOp_tentMap hu hφ,
    not_isSemiUnitary_realMulOp_one_compOp_tentMap hu hφ⟩

end TentExample

/-! ### Part C: Operator Class and Section 1 Erratum Witnesses -/

section OperatorClassWitnesses

/-- **Section 1 erratum counterexample (`e.a.tex`, line 229)**: `A`-self-adjointness of `T`
(`A ∘L T = T† ∘L A`) does not imply `A.semiAdjoint T = T` when `ker A ≠ ⊥`. On
`(Fin 2, Measure.count)` with `u = ![1, 0]` (`0 ≤ M_u`) and `φ = id`, `C_{id} = I` is
`M_u`-adjointable and `M_u`-self-adjoint, yet `M_u.semiAdjoint C_{id} ≠ C_{id}`. -/
theorem exists_isSemiSelfAdjoint_ne_semiAdjoint :
    ∃ (u : Fin 2 → ℝ) (hu : MemLp u ∞ (Measure.count : Measure (Fin 2)))
      (hφ : HasBoundedCompositionOp (Measure.count : Measure (Fin 2)) id),
      0 ≤ realMulOp Measure.count u hu ∧
        (realMulOp Measure.count u hu).HasSemiAdjoint (compOp Measure.count id hφ) ∧
        (realMulOp Measure.count u hu).IsSemiSelfAdjoint (compOp Measure.count id hφ) ∧
        (realMulOp Measure.count u hu).semiAdjoint (compOp Measure.count id hφ) ≠
          compOp Measure.count id hφ := by
  let μc : Measure (Fin 2) := Measure.count
  let u : Fin 2 → ℝ := ![1, 0]
  have hu : MemLp u ∞ μc :=
    memLp_top_of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun i ↦ by fin_cases i <;> simp [u])
  have hu_nn : 0 ≤ᵐ[μc] u :=
    Filter.Eventually.of_forall fun i ↦ by fin_cases i <;> simp [u]
  have hφ : HasBoundedCompositionOp μc id := .id μc
  have hA : 0 ≤ realMulOp μc u hu := nonneg_realMulOp_of_ae_nonneg hu hu_nn
  have hadj : (realMulOp μc u hu).HasSemiAdjoint (compOp μc id hφ) := by
    rw [compOp_id]
    exact ContinuousLinearMap.HasSemiAdjoint.id _
  have hsa : (realMulOp μc u hu).IsSemiSelfAdjoint (compOp μc id hφ) := by
    rw [isSemiSelfAdjoint_def, compOp_id, comp_id]
    exact isSelfAdjoint_realMulOp μc u hu
  refine ⟨u, hu, hφ, hA, hadj, hsa, fun heq ↦ ?_⟩
  have hμ1 : μc ({1} : Set (Fin 2)) ≠ ∞ := by simp [μc]
  let e₁ : Lp ℂ 2 μc := indicatorConstLp 2 (MeasurableSet.singleton 1) hμ1 (1 : ℂ)
  have hf : ((realMulOp μc u hu).semiAdjoint (compOp μc id hφ) e₁ : Fin 2 → ℂ) = e₁ := by
    have h1 : (realMulOp μc u hu).semiAdjoint (compOp μc id hφ) e₁ = e₁ := by
      conv_lhs => rw [heq, compOp_id, id_apply]
    rw [h1]
  have hs := Measure.ae_count_iff.mp (coeFn_semiAdjoint_realMulOp_compOp hu hu_nn hφ hadj e₁) 1
  have he1 := Measure.ae_count_iff.mp
    (indicatorConstLp_coeFn (p := 2) (μ := μc) (hs := MeasurableSet.singleton 1)
      (hμs := hμ1) (c := (1 : ℂ))) 1
  have hs1 : ((realMulOp μc u hu).semiAdjoint (compOp μc id hφ) e₁ : Fin 2 → ℂ) 1 = 0 := by
    rw [hs]
    simp [u]
  rw [hf] at hs1
  dsimp only [e₁] at hs1
  rw [he1] at hs1
  simp at hs1

/-- **Unconditional non-degenerate joint-hypothesis witness for Theorems 2.1–2.8 and
Moore–Penrose representation**: on `(Fin 3, Measure.count)` with non-constant nonnegative
weight `u = ![1, 1, 0]` and nontrivial involution `φ = Equiv.swap 0 1`, `M_u` is a nontrivial
positive orthogonal projection (`0 ≤ M_u`, `M_u ≠ 0`, `M_u ≠ 1`, closed range) and `C_φ`
simultaneously admits an `M_u`-adjoint (matching the Moore–Penrose formula
`M_u.moorePenrose hclosed ∘L C_φ† ∘L M_u`) and is `M_u`-self-adjoint, `M_u`-normal,
`M_u`-quasinormal, `M_u`-isometric, `M_u`-partial isometric, and `M_u`-unitary. -/
theorem exists_realMulOp_compOp_all_classes_witness :
    ∃ (u : Fin 3 → ℝ) (hu : MemLp u ∞ (Measure.count : Measure (Fin 3)))
      (φ : Fin 3 → Fin 3) (hφ : HasBoundedCompositionOp (Measure.count : Measure (Fin 3)) φ)
      (hclosed : IsClosed
        (LinearMap.range (realMulOp Measure.count u hu :
          Lp ℂ 2 (Measure.count : Measure (Fin 3)) →ₗ[ℂ]
            Lp ℂ 2 (Measure.count : Measure (Fin 3))) :
          Set (Lp ℂ 2 (Measure.count : Measure (Fin 3))))),
      (0 ≤ᵐ[Measure.count] u) ∧
        0 ≤ realMulOp Measure.count u hu ∧
        realMulOp Measure.count u hu ≠ 0 ∧
        realMulOp Measure.count u hu ≠ 1 ∧
        φ ≠ id ∧
        (realMulOp Measure.count u hu).HasSemiAdjoint (compOp Measure.count φ hφ) ∧
        (realMulOp Measure.count u hu).semiAdjoint (compOp Measure.count φ hφ) =
          (realMulOp Measure.count u hu).moorePenrose hclosed ∘L
            (compOp Measure.count φ hφ).adjoint ∘L realMulOp Measure.count u hu ∧
        (realMulOp Measure.count u hu).IsSemiSelfAdjoint (compOp Measure.count φ hφ) ∧
        IsSemiNormal (realMulOp Measure.count u hu) (compOp Measure.count φ hφ) ∧
        IsSemiQuasinormal (realMulOp Measure.count u hu) (compOp Measure.count φ hφ) ∧
        IsSemiIsometry (realMulOp Measure.count u hu) (compOp Measure.count φ hφ) ∧
        IsSemiPartialIsometry (realMulOp Measure.count u hu) (compOp Measure.count φ hφ) ∧
        IsSemiUnitary (realMulOp Measure.count u hu) (compOp Measure.count φ hφ) := by
  let μc : Measure (Fin 3) := Measure.count
  let u : Fin 3 → ℝ := ![1, 1, 0]
  let φ : Fin 3 → Fin 3 := Equiv.swap 0 1
  have hu : MemLp u ∞ μc :=
    memLp_top_of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun i ↦ by fin_cases i <;> simp [u])
  have hu_nn : 0 ≤ᵐ[μc] u :=
    Filter.Eventually.of_forall fun i ↦ by fin_cases i <;> simp [u]
  have hmp : MeasurePreserving φ μc μc := by
    refine ⟨Measurable.of_discrete, Measure.ext fun s hs ↦ ?_⟩
    rw [Measure.map_apply Measurable.of_discrete hs]
    simp only [μc, Measure.count_apply (Measurable.of_discrete hs), Measure.count_apply hs]
    have hpre : φ ⁻¹' s = φ '' s := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image, φ]
      exact ⟨fun hx ↦ ⟨Equiv.swap 0 1 x, hx, Equiv.swap_apply_self 0 1 x⟩,
        fun ⟨y, hy, hxy⟩ ↦ hxy ▸ (Equiv.swap_apply_self 0 1 y).symm ▸ hy⟩
    rw [hpre, (Equiv.swap (0 : Fin 3) 1).injective.encard_image]
  have hφ : HasBoundedCompositionOp μc φ :=
    ⟨Measurable.of_discrete, 1, ENNReal.one_ne_top, by simp [hmp.map_eq]⟩
  have hrn1 : rnDensity μc φ =ᵐ[μc] 1 := by
    have hrn : (μc.map φ).rnDeriv μc =ᵐ[μc] 1 := by
      rw [hmp.map_eq]
      exact Measure.rnDeriv_self μc
    filter_upwards [hrn] with x hx
    change ((μc.map φ).rnDeriv μc x).toReal = 1
    rw [hx, Pi.one_apply, ENNReal.toReal_one]
  let A := realMulOp μc u hu
  let T := compOp μc φ hφ
  have hA_nonneg : 0 ≤ A := nonneg_realMulOp_of_ae_nonneg hu hu_nn
  have hA_ne_zero : A ≠ 0 := by
    intro h0
    have hzero : realMulOp μc (0 : Fin 3 → ℝ) MemLp.zero = 0 := by
      rw [realMulOp_def, mulOp_eq_zero_iff_ae_eq_zero]
      exact Filter.Eventually.of_forall fun _ ↦ rfl
    have hae := (realMulOp_eq_iff_ae_eq hu MemLp.zero).mp (h0.trans hzero.symm)
    have h0' := Measure.ae_count_iff.mp hae 0
    simp [u] at h0'
  have hA_ne_one : A ≠ 1 := by
    intro h1
    have hone : (1 : Lp ℂ 2 μc →L[ℂ] Lp ℂ 2 μc) =
        realMulOp μc (fun _ ↦ 1) (memLp_top_const 1) := by
      ext f
      filter_upwards [coeFn_realMulOp μc (fun _ ↦ 1) (memLp_top_const 1) f] with x hx
      simp [hx]
    have hae := (realMulOp_eq_iff_ae_eq hu (memLp_top_const 1)).mp (h1.trans hone)
    have h2' := Measure.ae_count_iff.mp hae 2
    simp [u] at h2'
  have hφ_ne_id : φ ≠ id := fun h ↦ by
    have h0 := congrFun h 0
    simp [φ] at h0
  have hAA : A ∘L A = A := by
    rw [realMulOp_comp_realMulOp]
    refine realMulOp_congr_ae _ _ (Filter.Eventually.of_forall fun i ↦ ?_)
    fin_cases i <;> simp [u]
  have hclosed : IsClosed
      (LinearMap.range (A : Lp ℂ 2 μc →ₗ[ℂ] Lp ℂ 2 μc) : Set (Lp ℂ 2 μc)) := by
    have hrange_ker : (LinearMap.range (A : Lp ℂ 2 μc →ₗ[ℂ] Lp ℂ 2 μc) : Set (Lp ℂ 2 μc)) =
        (LinearMap.ker ((ContinuousLinearMap.id ℂ (Lp ℂ 2 μc) - A :
          Lp ℂ 2 μc →L[ℂ] Lp ℂ 2 μc) : Lp ℂ 2 μc →ₗ[ℂ] Lp ℂ 2 μc) :
          Set (Lp ℂ 2 μc)) := by
      ext y
      simp only [SetLike.mem_coe, LinearMap.mem_range, LinearMap.mem_ker, coe_coe,
        sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero]
      refine ⟨?_, fun hy ↦ ⟨y, hy.symm⟩⟩
      rintro ⟨x, rfl⟩
      exact (DFunLike.congr_fun hAA x).symm
    rw [hrange_ker]
    exact isClosed_singleton.preimage (ContinuousLinearMap.id ℂ (Lp ℂ 2 μc) - A).continuous
  have hTT : T ∘L T = ContinuousLinearMap.id ℂ (Lp ℂ 2 μc) := by
    ext f
    have hcomp := hφ.quasiMeasurePreserving.ae_eq_comp (coeFn_compOp μc φ hφ f)
    filter_upwards [coeFn_compOp μc φ hφ (T f), hcomp] with x h1 h2
    rw [comp_apply, h1]
    change ((compOp μc φ hφ f : Fin 3 → ℂ) ∘ φ) x = f x
    rw [h2]
    change f (Equiv.swap (0 : Fin 3) 1 (Equiv.swap (0 : Fin 3) 1 x)) = f x
    rw [Equiv.swap_apply_self]
  have hTadj_T : T.adjoint ∘L T = ContinuousLinearMap.id ℂ (Lp ℂ 2 μc) := by
    rw [adjoint_compOp_comp_compOp hφ]
    ext f
    filter_upwards [coeFn_realMulOp μc (rnDensity μc φ) hφ.memLp_rnDensity_top f, hrn1]
      with x hm hrn
    rw [hm, hrn, Pi.one_apply, Complex.ofReal_one, one_mul, id_apply]
  have hTadj : T.adjoint = T := by
    calc T.adjoint = T.adjoint ∘L ContinuousLinearMap.id ℂ (Lp ℂ 2 μc) := (comp_id _).symm
      _ = T.adjoint ∘L (T ∘L T) := by rw [hTT]
      _ = (T.adjoint ∘L T) ∘L T := (comp_assoc _ _ _).symm
      _ = ContinuousLinearMap.id ℂ (Lp ℂ 2 μc) ∘L T := by rw [hTadj_T]
      _ = T := id_comp _
  have hTA : T ∘L A = A ∘L T := by
    rw [compOp_comp_realMulOp μc hφ hu]
    congr 1
    refine realMulOp_congr_ae _ _ (Filter.Eventually.of_forall fun i ↦ ?_)
    fin_cases i
    · simp [u, φ]
    · simp [u, φ]
    · have h2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 :=
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
      simp [u, φ, h2]
  have hadj : A.HasSemiAdjoint T := by
    rw [hasSemiAdjoint_def, hTadj, hTA]
    rintro _ ⟨x, rfl⟩
    exact ⟨T x, rfl⟩
  have hmp_eq : A.semiAdjoint T = A.moorePenrose hclosed ∘L T.adjoint ∘L A :=
    semiAdjoint_realMulOp_compOp_eq_moorePenrose_comp hu hclosed hφ hadj
  have hsemi_eq : A.semiAdjoint T = A ∘L T := by
    rw [semiAdjoint_def]
    symm
    rw [eq_rightFactorThru_iff hadj]
    refine ⟨?_, ?_⟩
    · rw [← comp_assoc, hAA, hTadj, hTA]
    · rw [A.orthogonal_ker, adjoint_realMulOp]
      rintro _ ⟨x, rfl⟩
      exact Submodule.le_topologicalClosure _ ⟨T x, rfl⟩
  have hsa : A.IsSemiSelfAdjoint T := by
    rw [isSemiSelfAdjoint_def, isSelfAdjoint_iff', adjoint_comp, adjoint_realMulOp, hTadj, hTA]
  have hnorm : IsSemiNormal A T := by
    rw [isSemiNormal_iff, hsemi_eq, ← comp_assoc, hTA, comp_assoc]
    exact ⟨hadj, rfl⟩
  have hqnorm : IsSemiQuasinormal A T := hnorm.isSemiQuasinormal
  have hiso : IsSemiIsometry A T := by
    rw [isSemiIsometry_iff_adjoint_comp_eq hA_nonneg, hTadj, ← comp_assoc, hTA, comp_assoc,
      hTT, comp_id]
  have hpiso : IsSemiPartialIsometry A T := hiso.isSemiPartialIsometry
  have hunit : IsSemiUnitary A T := by
    rw [isSemiUnitary_iff, hTadj]
    exact ⟨hiso, hiso⟩
  exact ⟨u, hu, φ, hφ, hclosed, hu_nn, hA_nonneg, hA_ne_zero, hA_ne_one, hφ_ne_id,
    hadj, hmp_eq, hsa, hnorm, hqnorm, hiso, hpiso, hunit⟩

end OperatorClassWitnesses

end Papers.arxiv_2508_05042
