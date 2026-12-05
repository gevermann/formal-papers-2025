module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasper Nalbach, Lucas Michel, Erika
   Ábrahám, Christopher W. Brown, James H. Davenport, Matthew England, Pierre Mathonet, Naïm
   Zénaïdi, "Projective Delineability for Single Cell Construction", arXiv:2508.00512,
   https://arxiv.org/abs/2508.00512. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Papers.arxiv_2508_00512.Defs
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Analysis.Analytic.Submanifold.Polynomial
import TauCeti.Analysis.MvPolynomial.CurveOrder
import TauCeti.Analysis.Polynomial.Reverse.Order
import TauCeti.Geometry.RealAlgebraic.Stack.Discriminant.Global
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.Polynomial.Resultant.RootCoordinates
import TauCeti.Topology.Covering.LocalSection

/-!
# Analytic Delineability and Projective Delineability Theorems

This module proves the two foundational delineability lifting theorems recalled in Sections 2–3
of `arXiv:2508.00512`, unconditionally under standard Lean axioms by combining `TauCeti`'s
discriminant-order analytic delineation machinery with shift-and-reverse projective coordinate
charts and covering-space lifting over simply connected manifolds:

* **Theorem 2.1 (`thm:delineable`)** [McCallum 1998, Thm. 2; Brown 2001, Thm. 3.1]:
  over a connected analytic submanifold `R ⊆ ℝⁱ`, if `p` of level `i + 1` is non-nullified on
  `R`, `disc_{x_{i+1}}(p) ≠ 0` is order-invariant on `R`, and `ldcf_{x_{i+1}}(p)` is
  sign-invariant on `R` (including the case `ldcf ≡ 0` on `R`), then `p` is analytically
  delineable on `R` and order-invariant on each of its sections over `R`.
* **Theorem 3.1 (`thm:pdel`)** [Michel et al. 2024, Thm. 2]:
  over a simply connected analytic submanifold `R ⊆ ℝⁱ`, if `p` of level `i + 1` is
  non-nullified on `R` and `disc_{x_{i+1}}(p) ≠ 0` is order-invariant on `R`, then `p` is
  analytically projectively delineable on `R` and order-invariant on each of its projective
  sections over `R`.

## Main results

* `Papers.arxiv_2508_00512.mobiusFromInv`: projective coordinate chart `w ↦ τ + w⁻¹`
  (with `0 ↦ ∞`) identifying `ℝ` with `ℙ \ {τ}`.
* `Papers.arxiv_2508_00512.shiftReversePoly`: the shifted and reversed polynomial
  `(p(·, x + τ)).reverse`.
* `Papers.arxiv_2508_00512.analyticDelineable_and_orderInvariant_sections`:
  Theorem 2.1 (`thm:delineable`).
* `Papers.arxiv_2508_00512.analyticProjectivelyDelineable_and_orderInvariant_sections`:
  Theorem 3.1 (`thm:pdel`).
-/

public section

open Filter Function Metric MvPolynomial Polynomial Set Topology
open scoped OnePoint

namespace Papers.arxiv_2508_00512

/-! ### Coordinate permutation between `Fin.snoc` and `Fin.cons` -/

/-- The equivalence `Fin (i + 1) ≃ Fin (i + 1)` mapping `0 ↦ Fin.last i` and
`j.succ ↦ j.castSucc`, mediating between `finSuccEquiv` (index `0`) and
`finSuccEquiv' (Fin.last i)` (last index). -/
private def consToSnocEquiv (i : ℕ) : Fin (i + 1) ≃ Fin (i + 1) where
  toFun := Fin.cases (Fin.last i) Fin.castSucc
  invFun := Fin.lastCases 0 Fin.succ
  left_inv k := by
    cases k using Fin.cases with
    | zero => simp
    | succ j => simp
  right_inv k := by
    cases k using Fin.lastCases with
    | last => simp
    | cast j => simp

private theorem snoc_comp_consToSnocEquiv {i : ℕ} (r : Fin i → ℝ) (t : ℝ) :
    Fin.snoc r t ∘ consToSnocEquiv i = Fin.cons t r := by
  ext k
  cases k using Fin.cases with
  | zero => simp [consToSnocEquiv]
  | succ j => simp [consToSnocEquiv]

private theorem rename_consToSnocEquiv_symm {i : ℕ} (q : Polynomial (MvPolynomial (Fin i) ℝ)) :
    MvPolynomial.rename (consToSnocEquiv i) ((MvPolynomial.finSuccEquiv ℝ i).symm q) =
      (MvPolynomial.finSuccEquiv' ℝ (Fin.last i)).symm q := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | monomial n a =>
    have hX : MvPolynomial.rename (consToSnocEquiv i)
        ((MvPolynomial.finSuccEquiv ℝ i).symm Polynomial.X) =
        (MvPolynomial.finSuccEquiv' ℝ (Fin.last i)).symm Polynomial.X := by
      have h1 : (MvPolynomial.finSuccEquiv ℝ i).symm Polynomial.X = MvPolynomial.X 0 :=
        (MvPolynomial.finSuccEquiv ℝ i).symm_apply_eq.mpr (by rw [MvPolynomial.finSuccEquiv_X_zero])
      have h2 : (MvPolynomial.finSuccEquiv' ℝ (Fin.last i)).symm Polynomial.X =
          MvPolynomial.X (Fin.last i) :=
        (MvPolynomial.finSuccEquiv' ℝ (Fin.last i)).symm_apply_eq.mpr (by simp)
      rw [h1, h2, MvPolynomial.rename_X]
      simp [consToSnocEquiv]
    have hC : MvPolynomial.rename (consToSnocEquiv i)
        ((MvPolynomial.finSuccEquiv ℝ i).symm (Polynomial.C a)) =
        (MvPolynomial.finSuccEquiv' ℝ (Fin.last i)).symm (Polynomial.C a) := by
      have h1 : (MvPolynomial.finSuccEquiv ℝ i).symm (Polynomial.C a) =
          MvPolynomial.rename Fin.succ a :=
        (MvPolynomial.finSuccEquiv ℝ i).symm_apply_eq.mpr (by
          rw [← MvPolynomial.finSuccEquiv'_zero]
          simpa using
            (MvPolynomial.finSuccEquiv'_rename_succAbove (R := ℝ) (0 : Fin (i + 1)) a).symm)
      have h2 : (MvPolynomial.finSuccEquiv' ℝ (Fin.last i)).symm (Polynomial.C a) =
          MvPolynomial.rename (Fin.last i).succAbove a :=
        (MvPolynomial.finSuccEquiv' ℝ (Fin.last i)).symm_apply_eq.mpr
          (MvPolynomial.finSuccEquiv'_rename_succAbove (R := ℝ) (Fin.last i) a).symm
      rw [h1, h2, MvPolynomial.rename_rename]
      congr 1
      ext j
      simp [consToSnocEquiv]
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
      hC, hX]

private theorem orderAt_finSuccEquiv_symm_eq_snoc {i : ℕ}
    (q : Polynomial (MvPolynomial (Fin i) ℝ)) (r : Fin i → ℝ) (t : ℝ) :
    ((MvPolynomial.finSuccEquiv ℝ i).symm q).orderAt (Fin.cons t r) =
      ((MvPolynomial.finSuccEquiv' ℝ (Fin.last i)).symm q).orderAt (Fin.snoc r t) := by
  rw [← rename_consToSnocEquiv_symm,
    MvPolynomial.orderAt_rename (consToSnocEquiv i).injective, snoc_comp_consToSnocEquiv]

private theorem orderAt_toLastVarPoly_eq {i : ℕ} (p : MvPolynomial (Fin (i + 1)) ℝ)
    (r : Fin i → ℝ) (t : ℝ) :
    ((MvPolynomial.finSuccEquiv ℝ i).symm (toLastVarPoly p)).orderAt (Fin.cons t r) =
      p.orderAt (Fin.snoc r t) := by
  rw [orderAt_finSuccEquiv_symm_eq_snoc, toLastVarPoly_eq, AlgEquiv.symm_apply_apply]

/-! ### Shift-and-reverse projective coordinate chart `w ↦ τ + w⁻¹` -/

/-- Projective coordinate chart `ℝ → ℙ \ {τ}` sending `0 ↦ ∞` and `w ≠ 0 ↦ τ + w⁻¹`. -/
noncomputable def mobiusFromInv (τ w : ℝ) : OnePoint ℝ :=
  Homeomorph.onePointCongr (Homeomorph.addLeft τ) (OnePoint.invChart.symm w)

/-- Inverse coordinate map `ℙ \ {τ} → ℝ` sending `∞ ↦ 0` and `t ↦ (t - τ)⁻¹`. -/
noncomputable def mobiusToInv (τ : ℝ) (z : OnePoint ℝ) : ℝ :=
  z.elim 0 fun t ↦ (t - τ)⁻¹

@[simp]
theorem mobiusFromInv_zero (τ : ℝ) : mobiusFromInv τ 0 = ∞ := by
  rw [mobiusFromInv, OnePoint.invChart_symm_zero]
  rfl

theorem mobiusFromInv_of_ne_zero (τ : ℝ) {w : ℝ} (hw : w ≠ 0) :
    mobiusFromInv τ w = ((τ + w⁻¹ : ℝ) : OnePoint ℝ) := by
  rw [mobiusFromInv, OnePoint.invChart_symm_of_ne_zero hw]
  rfl

@[simp]
theorem mobiusToInv_infty (τ : ℝ) : mobiusToInv τ ∞ = 0 := by
  rw [mobiusToInv, OnePoint.elim_infty]

@[simp]
theorem mobiusToInv_coe (τ t : ℝ) : mobiusToInv τ (t : OnePoint ℝ) = (t - τ)⁻¹ := by
  rw [mobiusToInv, OnePoint.elim_some]

theorem mobiusFromInv_ne_coe (τ w : ℝ) : mobiusFromInv τ w ≠ (τ : OnePoint ℝ) := by
  by_cases hw : w = 0
  · rw [hw, mobiusFromInv_zero]
    exact OnePoint.infty_ne_coe τ
  · rw [mobiusFromInv_of_ne_zero τ hw]
    intro h
    have h' := OnePoint.coe_eq_coe.mp h
    have : w⁻¹ = 0 := by linarith
    exact inv_ne_zero hw this

theorem mobiusToInv_mobiusFromInv (τ w : ℝ) : mobiusToInv τ (mobiusFromInv τ w) = w := by
  by_cases hw : w = 0
  · simp [hw, mobiusToInv]
  · rw [mobiusFromInv_of_ne_zero τ hw]
    simp [mobiusToInv]

theorem mobiusFromInv_mobiusToInv {τ : ℝ} {z : OnePoint ℝ} (hz : z ≠ (τ : OnePoint ℝ)) :
    mobiusFromInv τ (mobiusToInv τ z) = z := by
  induction z using OnePoint.rec with
  | infty => simp [mobiusToInv]
  | coe t =>
    have hne : t - τ ≠ 0 := sub_ne_zero.mpr (fun h ↦ hz (congrArg _ h))
    simp only [mobiusToInv, OnePoint.elim_some]
    rw [mobiusFromInv_of_ne_zero τ (inv_ne_zero hne), inv_inv, add_sub_cancel]

theorem mobiusFromInv_injective (τ : ℝ) : Injective (mobiusFromInv τ) :=
  LeftInverse.injective (mobiusToInv_mobiusFromInv τ)

theorem continuous_mobiusFromInv (τ : ℝ) : Continuous (mobiusFromInv τ) := by
  have hinv : Continuous (OnePoint.invChart (𝕜 := ℝ)).symm := by
    rw [← continuousOn_univ, ← OnePoint.invChart_target (𝕜 := ℝ)]
    exact (OnePoint.invChart (𝕜 := ℝ)).continuousOn_invFun
  exact (Homeomorph.onePointCongr (Homeomorph.addLeft τ)).continuous.comp hinv

/-- Composing an intrinsically analytic real function on a submanifold with `mobiusFromInv τ`
produces an intrinsically analytic `ℙ`-valued function on the submanifold. -/
theorem analyticProjOnSubmanifold_mobiusFromInv {i d : ℕ} {S : Set (Fin i → ℝ)}
    {f : (Fin i → ℝ) → ℝ} (hf : TauCeti.AnalyticOnSubmanifold d f S) (τ : ℝ) :
    AnalyticProjOnSubmanifold d (fun x ↦ mobiusFromInv τ (f x)) S := by
  refine AnalyticProjOnSubmanifold.mk
    ((continuous_mobiusFromInv τ).comp_continuousOn hf.continuousOn) fun x hx ↦ ?_
  obtain ⟨e, hxe, he, hfa⟩ := TauCeti.analyticOnSubmanifold_iff.mp hf x hx
  refine ⟨e, hxe, he, fun hne ↦ ?_, fun hinf ↦ ?_⟩
  · have hfx0 : f x ≠ 0 := fun h0 ↦ hne (by simp [h0])
    have ha0 : f (e.symm (TauCeti.firstCoords ℝ d i (TauCeti.firstCoords ℝ i d (e x)))) ≠ 0 := by
      rwa [he.symm_firstCoords_firstCoords_apply hxe hx]
    have hana : AnalyticAt ℝ
        (fun u ↦ τ + (f (e.symm (TauCeti.firstCoords ℝ d i u)))⁻¹)
        (TauCeti.firstCoords ℝ i d (e x)) :=
      analyticAt_const.add (hfa.inv ha0)
    refine hana.congr ?_
    filter_upwards [hfa.continuousAt.eventually_ne ha0] with u hu
    rw [mobiusFromInv_of_ne_zero τ hu, OnePoint.affineChart_coe]
  · have hfx0 : f x = 0 := by
      by_contra hne0
      rw [mobiusFromInv_of_ne_zero τ hne0] at hinf
      exact OnePoint.coe_ne_infty _ hinf
    have ha0 : f (e.symm (TauCeti.firstCoords ℝ d i (TauCeti.firstCoords ℝ i d (e x)))) = 0 := by
      rwa [he.symm_firstCoords_firstCoords_apply hxe hx]
    have hden0 : 1 + τ * f (e.symm (TauCeti.firstCoords ℝ d i (TauCeti.firstCoords ℝ i d (e x)))) ≠
        0 := by
      rw [ha0]; norm_num
    have hden : AnalyticAt ℝ
        (fun u ↦ 1 + τ * f (e.symm (TauCeti.firstCoords ℝ d i u)))
        (TauCeti.firstCoords ℝ i d (e x)) :=
      analyticAt_const.add (analyticAt_const.mul hfa)
    have hana : AnalyticAt ℝ
        (fun u ↦ f (e.symm (TauCeti.firstCoords ℝ d i u)) /
          (1 + τ * f (e.symm (TauCeti.firstCoords ℝ d i u))))
        (TauCeti.firstCoords ℝ i d (e x)) :=
      hfa.div hden hden0
    refine hana.congr ?_
    filter_upwards [hden.continuousAt.eventually_ne hden0] with u hu
    by_cases hfu : f (e.symm (TauCeti.firstCoords ℝ d i u)) = 0
    · simp [hfu]
    · rw [mobiusFromInv_of_ne_zero τ hfu, OnePoint.invChart_coe]
      field_simp [hfu, hu]
      ring

/-! ### Shift-and-reverse polynomial transformation -/

/-- The shifted and formally reversed polynomial `(p(·, X + τ)).reverse` in
`Polynomial (MvPolynomial (Fin i) ℝ)`. -/
noncomputable def shiftReversePoly {i : ℕ} (p : MvPolynomial (Fin (i + 1)) ℝ) (τ : ℝ) :
    Polynomial (MvPolynomial (Fin i) ℝ) :=
  ((toLastVarPoly p).comp (Polynomial.X + Polynomial.C (MvPolynomial.C τ))).reverse

theorem eval_toLastVarPoly_C {i : ℕ} (p : MvPolynomial (Fin (i + 1)) ℝ)
    (r : Fin i → ℝ) (τ : ℝ) :
    MvPolynomial.eval r ((toLastVarPoly p).eval (MvPolynomial.C τ)) = (fiberPoly p r).eval τ := by
  rw [fiberPoly_eq, Polynomial.eval_map, ← Polynomial.eval₂_hom, MvPolynomial.eval_C]

theorem shiftReversePoly_natDegree {i : ℕ} {p : MvPolynomial (Fin (i + 1)) ℝ} {τ : ℝ}
    (hτ : (toLastVarPoly p).eval (MvPolynomial.C τ) ≠ 0) :
    (shiftReversePoly p τ).natDegree = degLast p := by
  rw [shiftReversePoly, Polynomial.natDegree_reverse_comp_X_add_C _ hτ, ← degLast_eq]

theorem shiftReversePoly_leadingCoeff {i : ℕ} {p : MvPolynomial (Fin (i + 1)) ℝ} {τ : ℝ}
    (hτ : (toLastVarPoly p).eval (MvPolynomial.C τ) ≠ 0) :
    (shiftReversePoly p τ).leadingCoeff = (toLastVarPoly p).eval (MvPolynomial.C τ) := by
  rw [shiftReversePoly, Polynomial.leadingCoeff_reverse_comp_X_add_C _ hτ]

theorem shiftReversePoly_resultant {i : ℕ} {p₁ p₂ : MvPolynomial (Fin (i + 1)) ℝ} {τ : ℝ}
    (h₁ : (toLastVarPoly p₁).eval (MvPolynomial.C τ) ≠ 0)
    (h₂ : (toLastVarPoly p₂).eval (MvPolynomial.C τ) ≠ 0) :
    (shiftReversePoly p₁ τ).resultant (shiftReversePoly p₂ τ) =
      (-1) ^ (degLast p₁ * degLast p₂) * resLast p₁ p₂ := by
  have hd₁ := shiftReversePoly_natDegree h₁
  have hd₂ := shiftReversePoly_natDegree h₂
  have hs₁ : ((toLastVarPoly p₁).comp (Polynomial.X + Polynomial.C (MvPolynomial.C τ))).natDegree =
      degLast p₁ := by
    rw [← Polynomial.taylor_apply, Polynomial.natDegree_taylor, ← degLast_eq]
  have hs₂ : ((toLastVarPoly p₂).comp (Polynomial.X + Polynomial.C (MvPolynomial.C τ))).natDegree =
      degLast p₂ := by
    rw [← Polynomial.taylor_apply, Polynomial.natDegree_taylor, ← degLast_eq]
  change ((shiftReversePoly p₁ τ).resultant (shiftReversePoly p₂ τ)
    (shiftReversePoly p₁ τ).natDegree (shiftReversePoly p₂ τ).natDegree) = _
  rw [hd₁, hd₂, shiftReversePoly, shiftReversePoly, Polynomial.reverse, Polynomial.reverse,
    hs₁, hs₂, Polynomial.resultant_reflect]
  have hres_t : ((toLastVarPoly p₁).comp (Polynomial.X + Polynomial.C (MvPolynomial.C τ))).resultant
      ((toLastVarPoly p₂).comp (Polynomial.X + Polynomial.C (MvPolynomial.C τ)))
      (degLast p₁) (degLast p₂) = resLast p₁ p₂ := by
    rw [← hs₁, ← hs₂, ← Polynomial.taylor_apply, ← Polynomial.taylor_apply]
    change (Polynomial.taylor (MvPolynomial.C τ) (toLastVarPoly p₁)).resultant
      (Polynomial.taylor (MvPolynomial.C τ) (toLastVarPoly p₂)) = resLast p₁ p₂
    rw [Polynomial.resultant_taylor, ← resLast_eq]
  rw [hres_t]

theorem shiftReversePoly_map_eval {i : ℕ} (p : MvPolynomial (Fin (i + 1)) ℝ)
    (r : Fin i → ℝ) (τ : ℝ) :
    (shiftReversePoly p τ).map (MvPolynomial.eval r) =
      ((fiberPoly p r).comp (Polynomial.X + Polynomial.C τ)).reflect (degLast p) := by
  have hdeg : ((toLastVarPoly p).comp
      (Polynomial.X + Polynomial.C (MvPolynomial.C τ))).natDegree = degLast p := by
    rw [← Polynomial.taylor_apply, Polynomial.natDegree_taylor, ← degLast_eq]
  rw [shiftReversePoly, Polynomial.reverse, hdeg, ← Polynomial.reflect_map]
  congr 1
  rw [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
    MvPolynomial.eval_C, ← fiberPoly_eq]

theorem shiftReversePoly_discr {i : ℕ} {p : MvPolynomial (Fin (i + 1)) ℝ} {τ : ℝ}
    (hτ : (toLastVarPoly p).eval (MvPolynomial.C τ) ≠ 0) :
    (shiftReversePoly p τ).discr = discLast p := by
  rw [shiftReversePoly, discLast_eq, Polynomial.discr_reverse, Polynomial.discr_comp_X_add_C]
  rwa [← Polynomial.taylor_apply, Polynomial.taylor_coeff_zero]

theorem natDegree_shiftReversePoly_map {i : ℕ} {p : MvPolynomial (Fin (i + 1)) ℝ}
    {r : Fin i → ℝ} {τ : ℝ} (hτ : (fiberPoly p r).eval τ ≠ 0) :
    ((shiftReversePoly p τ).map (MvPolynomial.eval r)).natDegree = degLast p := by
  rw [shiftReversePoly_map_eval]
  have hle : (((fiberPoly p r).comp (Polynomial.X + Polynomial.C τ)).reflect (degLast p)).natDegree
      ≤ degLast p := by
    refine Polynomial.natDegree_reflect_le.trans (max_le le_rfl ?_)
    rw [← Polynomial.taylor_apply, Polynomial.natDegree_taylor]
    exact natDegree_fiberPoly_le p r
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle ?_
  rw [Polynomial.coeff_reflect, Polynomial.revAt_le le_rfl, Nat.sub_self,
    ← Polynomial.taylor_apply, Polynomial.taylor_coeff_zero]
  exact hτ

private theorem eval_shiftReversePoly_map_of_ne_zero {i : ℕ} {p : MvPolynomial (Fin (i + 1)) ℝ}
    {r : Fin i → ℝ} {τ w : ℝ} (hw : w ≠ 0) :
    ((shiftReversePoly p τ).map (MvPolynomial.eval r)).eval w =
      w ^ degLast p * (fiberPoly p r).eval (τ + w⁻¹) := by
  rw [shiftReversePoly_map_eval]
  have hle : ((fiberPoly p r).comp (Polynomial.X + Polynomial.C τ)).natDegree ≤ degLast p := by
    rw [← Polynomial.taylor_apply, Polynomial.natDegree_taylor]
    exact natDegree_fiberPoly_le p r
  let _ : Invertible w := invertibleOfNonzero hw
  have h := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℝ) w⁻¹ (degLast p)
    ((fiberPoly p r).comp (Polynomial.X + Polynomial.C τ)) hle
  simp only [Polynomial.eval₂_id, invOf_eq_inv, inv_inv, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at h
  have hwpow : w ^ degLast p ≠ 0 := pow_ne_zero _ hw
  have h' : (((fiberPoly p r).comp (Polynomial.X + Polynomial.C τ)).reflect (degLast p)).eval w *
      (w ^ degLast p)⁻¹ = (fiberPoly p r).eval (w⁻¹ + τ) := by
    simpa [inv_pow] using h
  calc (((fiberPoly p r).comp (Polynomial.X + Polynomial.C τ)).reflect (degLast p)).eval w
      = w ^ degLast p *
          ((((fiberPoly p r).comp (Polynomial.X + Polynomial.C τ)).reflect (degLast p)).eval w *
            (w ^ degLast p)⁻¹) := by
        field_simp [hwpow]
    _ = w ^ degLast p * (fiberPoly p r).eval (τ + w⁻¹) := by
        rw [h', add_comm]

theorem isRoot_shiftReversePoly_iff {i : ℕ} {p : MvPolynomial (Fin (i + 1)) ℝ}
    {r : Fin i → ℝ} {τ : ℝ} (w : ℝ) :
    ((shiftReversePoly p τ).map (MvPolynomial.eval r)).IsRoot w ↔
      IsProjRoot (degLast p) (fiberPoly p r) (mobiusFromInv τ w) := by
  by_cases hw : w = 0
  · subst hw
    rw [mobiusFromInv_zero, isProjRoot_infty_iff, Polynomial.IsRoot.def,
      shiftReversePoly_map_eval, ← Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.coeff_reflect, Polynomial.revAt_le (Nat.zero_le _), Nat.sub_zero,
      ← Polynomial.taylor_apply]
    have hcoeff : (Polynomial.taylor τ (fiberPoly p r)).coeff (degLast p) =
        (fiberPoly p r).coeff (degLast p) := by
      rcases lt_or_eq_of_le (natDegree_fiberPoly_le p r) with hlt | heq
      · have h1 : (Polynomial.taylor τ (fiberPoly p r)).coeff (degLast p) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rwa [Polynomial.natDegree_taylor])
        have h2 : (fiberPoly p r).coeff (degLast p) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt hlt
        rw [h1, h2]
      · rw [← heq, Polynomial.coeff_taylor_natDegree, Polynomial.coeff_natDegree]
    rw [hcoeff]
  · rw [mobiusFromInv_of_ne_zero τ hw, isProjRoot_coe_iff (natDegree_fiberPoly_le p r),
      Polynomial.IsRoot.def, Polynomial.IsRoot.def, eval_shiftReversePoly_map_of_ne_zero hw,
      mul_eq_zero]
    simp [pow_ne_zero _ hw]

theorem rootMultiplicity_shiftReversePoly_eq {i : ℕ} {p : MvPolynomial (Fin (i + 1)) ℝ}
    {r : Fin i → ℝ} {τ : ℝ} (hτ : (fiberPoly p r).eval τ ≠ 0) (w : ℝ) :
    ((shiftReversePoly p τ).map (MvPolynomial.eval r)).rootMultiplicity w =
      projRootMultiplicity (degLast p) (fiberPoly p r) (mobiusFromInv τ w) := by
  have hfp_ne : fiberPoly p r ≠ 0 := fun h ↦ hτ (by simp [h])
  have hq_ne : (shiftReversePoly p τ).map (MvPolynomial.eval r) ≠ 0 := by
    intro h0
    have hdeg := natDegree_shiftReversePoly_map hτ
    have hcoeff : ((shiftReversePoly p τ).map (MvPolynomial.eval r)).coeff (degLast p) = 0 := by
      simp [h0]
    rw [shiftReversePoly_map_eval, Polynomial.coeff_reflect, Polynomial.revAt_le le_rfl,
      Nat.sub_self, ← Polynomial.taylor_apply, Polynomial.taylor_coeff_zero] at hcoeff
    exact hτ hcoeff
  by_cases hw : w = 0
  · subst hw
    rw [mobiusFromInv_zero, projRootMultiplicity_infty hfp_ne (natDegree_fiberPoly_le p r),
      Polynomial.rootMultiplicity_eq_natTrailingDegree]
    simp only [map_zero, add_zero, Polynomial.comp_X]
    set g := (fiberPoly p r).comp (Polynomial.X + Polynomial.C τ)
    have hg_deg : g.natDegree = (fiberPoly p r).natDegree := by
      dsimp only [g]
      rw [← Polynomial.taylor_apply, Polynomial.natDegree_taylor]
    have hg_ne : g ≠ 0 := fun h ↦ hτ (by
      have := congrArg (Polynomial.eval 0) h
      simpa [g] using this)
    rw [shiftReversePoly_map_eval]
    apply le_antisymm
    · apply Polynomial.natTrailingDegree_le_of_ne_zero
      rw [Polynomial.coeff_reflect, Polynomial.revAt_le (Nat.sub_le _ _),
        Nat.sub_sub_self (natDegree_fiberPoly_le p r), ← hg_deg, Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr hg_ne
    · apply Polynomial.le_natTrailingDegree (by rwa [← shiftReversePoly_map_eval])
      intro k hk
      have hkle : k ≤ degLast p := le_trans hk.le (Nat.sub_le _ _)
      rw [Polynomial.coeff_reflect, Polynomial.revAt_le hkle]
      change g.coeff (degLast p - k) = 0
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · rw [mobiusFromInv_of_ne_zero τ hw, projRootMultiplicity_coe]
    -- Compare analytic orders at `w ≠ 0` using `eval q u = u^d * eval f (τ + u⁻¹)`.
    have h1 := Polynomial.analyticOrderAt_eval hq_ne w
    have h2 := Polynomial.analyticOrderAt_eval hfp_ne (τ + w⁻¹)
    have hfeq : (fun u : ℝ ↦ ((shiftReversePoly p τ).map (MvPolynomial.eval r)).eval u) =ᶠ[𝓝 w]
        (fun u : ℝ ↦ u ^ degLast p * (fiberPoly p r).eval (τ + u⁻¹)) := by
      filter_upwards [isOpen_ne.mem_nhds hw] with u hu
      exact eval_shiftReversePoly_map_of_ne_zero hu
    have hpow_ana : AnalyticAt ℝ (fun u : ℝ ↦ u ^ degLast p) w := analyticAt_id.pow _
    have hpow0 : analyticOrderAt (fun u : ℝ ↦ u ^ degLast p) w = 0 :=
      hpow_ana.analyticOrderAt_eq_zero.mpr (pow_ne_zero _ hw)
    have hcomp_ana : AnalyticAt ℝ (fun u : ℝ ↦ τ + u⁻¹) w :=
      analyticAt_const.add (analyticAt_id.inv hw)
    have heval_ana : AnalyticAt ℝ (fun t : ℝ ↦ (fiberPoly p r).eval t) (τ + w⁻¹) :=
      AnalyticOnNhd.eval_polynomial (fiberPoly p r) (τ + w⁻¹) (mem_univ _)
    have hord_eq : analyticOrderAt (fun u : ℝ ↦ (fiberPoly p r).eval (τ + u⁻¹)) w =
        analyticOrderAt (fun t : ℝ ↦ (fiberPoly p r).eval t) (τ + w⁻¹) := by
      have hfactor : ∀ (f₁ f₂ : ℝ → ℝ) (φ : ℝ → ℝ) (a : ℝ),
          AnalyticAt ℝ f₁ (φ a) → AnalyticAt ℝ φ a →
          (∀ᶠ u in 𝓝 a, f₂ u = f₁ (φ u)) →
          analyticOrderAt f₁ (φ a) ≤ analyticOrderAt f₂ a := by
        intro f₁ f₂ φ a hf₁ hφ hfe
        by_cases htop : analyticOrderAt f₁ (φ a) = ⊤
        · rw [htop, top_le_iff, analyticOrderAt_eq_top]
          have hz : ∀ᶠ t in 𝓝 (φ a), f₁ t = 0 := analyticOrderAt_eq_top.mp htop
          filter_upwards [hfe, hφ.continuousAt.eventually hz] with u hu hfu
          rw [hu, hfu]
        · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp htop
          rw [← hm, natCast_le_analyticOrderAt (hf₁.comp hφ |>.congr (hfe.mono fun _ h ↦ h.symm))]
          obtain ⟨g₁, hg₁, hfg₁⟩ := (natCast_le_analyticOrderAt hf₁).mp hm.le
          refine ⟨fun u ↦ (dslope φ a u) ^ m * g₁ (φ u),
            ((hφ.dslope a).pow m).mul (hg₁.comp hφ), ?_⟩
          filter_upwards [hfe, hφ.continuousAt.eventually hfg₁] with u hu h1u
          rw [hu, h1u, smul_eq_mul, smul_eq_mul]
          have hds : φ u - φ a = (u - a) * dslope φ a u := by
            simpa [smul_eq_mul] using (sub_smul_dslope φ a u).symm
          rw [hds, mul_pow]
          ring
      apply le_antisymm
      · have hne_sub : (τ + w⁻¹) - τ ≠ 0 := by
          simpa using inv_ne_zero hw
        have hψ : AnalyticAt ℝ (fun t : ℝ ↦ (t - τ)⁻¹) (τ + w⁻¹) :=
          (analyticAt_id.sub analyticAt_const).inv hne_sub
        have hψ0 : ((τ + w⁻¹) - τ)⁻¹ = w := by simp
        have hcomp_eval : AnalyticAt ℝ (fun u : ℝ ↦ (fiberPoly p r).eval (τ + u⁻¹)) w :=
          AnalyticAt.comp (g := fun t ↦ (fiberPoly p r).eval t) (f := fun u ↦ τ + u⁻¹)
            heval_ana hcomp_ana
        have hrec := hfactor (fun u ↦ (fiberPoly p r).eval (τ + u⁻¹))
          (fun t ↦ (fiberPoly p r).eval t) (fun t ↦ (t - τ)⁻¹) (τ + w⁻¹)
          (by rw [hψ0]; exact hcomp_eval) hψ (by
            have hne_ev :=
              ((analyticAt_id (𝕜 := ℝ)).sub analyticAt_const).continuousAt.eventually_ne hne_sub
            filter_upwards [hne_ev] with t ht
            simp [inv_inv])
        rwa [hψ0] at hrec
      · exact hfactor _ _ _ w heval_ana hcomp_ana (.of_forall fun _ ↦ rfl)
    have hcomp_eval : AnalyticAt ℝ (fun u : ℝ ↦ (fiberPoly p r).eval (τ + u⁻¹)) w :=
      AnalyticAt.comp (g := fun t ↦ (fiberPoly p r).eval t) (f := fun u ↦ τ + u⁻¹)
        heval_ana hcomp_ana
    have hmul :
        analyticOrderAt (fun u : ℝ ↦ ((shiftReversePoly p τ).map (MvPolynomial.eval r)).eval u) w =
          analyticOrderAt (fun t : ℝ ↦ (fiberPoly p r).eval t) (τ + w⁻¹) := by
      rw [analyticOrderAt_congr hfeq]
      change analyticOrderAt ((fun u : ℝ ↦ u ^ degLast p) *
        (fun u : ℝ ↦ (fiberPoly p r).eval (τ + u⁻¹))) w = _
      rw [analyticOrderAt_mul hpow_ana hcomp_eval, hpow0, zero_add, hord_eq]
    rw [h1, h2] at hmul
    exact Nat.cast_injective hmul

/-! ### Preservation of projective ambient order under `shiftReversePoly` -/

private theorem orderAt_reverse_le_comp_X_add_C {i : ℕ}
    (P : Polynomial (MvPolynomial (Fin i) ℝ)) (τ : ℝ) (r : Fin i → ℝ) :
    ((MvPolynomial.finSuccEquiv ℝ i).symm P.reverse).orderAt (Fin.cons 0 r) ≤
      ((MvPolynomial.finSuccEquiv ℝ i).symm
        (P.comp (Polynomial.X + Polynomial.C (MvPolynomial.C τ))).reverse).orderAt
        (Fin.cons 0 r) := by
  let Q := P.comp (Polynomial.X + Polynomial.C (MvPolynomial.C τ))
  have hQdeg : Q.natDegree = P.natDegree := by
    dsimp only [Q]
    rw [← Polynomial.taylor_apply, Polynomial.natDegree_taylor]
  let g : (Fin (i + 1) → ℝ) → Fin (i + 1) → ℝ :=
    fun x ↦ Fin.cons (x 0 / (1 + τ * x 0)) (Fin.tail x)
  have hcoord (k : Fin (i + 1)) :
      AnalyticAt ℝ (fun x : Fin (i + 1) → ℝ ↦ x k) (Fin.cons 0 r) := by
    convert (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (i + 1) ↦ ℝ) k).analyticAt (Fin.cons 0 r) using 1
    ext x; exact (ContinuousLinearMap.proj_apply k x).symm
  have hden0 : 1 + τ * (Fin.cons 0 r : Fin (i + 1) → ℝ) 0 ≠ 0 := by simp
  have hden : AnalyticAt ℝ (fun x : Fin (i + 1) → ℝ ↦ 1 + τ * x 0) (Fin.cons 0 r) :=
    analyticAt_const.add (analyticAt_const.mul (hcoord 0))
  have hg (k : Fin (i + 1)) : AnalyticAt ℝ (fun x ↦ g x k) (Fin.cons 0 r) := by
    cases k using Fin.cases with
    | zero =>
      have hdiv : AnalyticAt ℝ (fun x : Fin (i + 1) → ℝ ↦ x 0 / (1 + τ * x 0)) (Fin.cons 0 r) :=
        (hcoord 0).fun_div hden hden0
      simpa only [g, Fin.cons_zero] using hdiv
    | succ j => simpa only [g, Fin.cons_succ, Fin.tail] using hcoord j.succ
  have hu : AnalyticAt ℝ (fun x : Fin (i + 1) → ℝ ↦ (1 + τ * x 0) ^ P.natDegree) (Fin.cons 0 r) :=
    hden.pow P.natDegree
  have hpoint_eq : ∀ x : Fin (i + 1) → ℝ, 1 + τ * x 0 ≠ 0 →
      MvPolynomial.eval (g x) ((MvPolynomial.finSuccEquiv ℝ i).symm P.reverse) *
        (1 + τ * x 0) ^ P.natDegree =
      MvPolynomial.eval x ((MvPolynomial.finSuccEquiv ℝ i).symm Q.reverse) := by
    intro x hdx
    have hev (S : Polynomial (MvPolynomial (Fin i) ℝ)) (y : Fin (i + 1) → ℝ) :
        MvPolynomial.eval y ((MvPolynomial.finSuccEquiv ℝ i).symm S) =
          (S.map (MvPolynomial.eval (Fin.tail y))).eval (y 0) := by
      have hy : y = Fin.cons (y 0) (Fin.tail y) := (Fin.cons_self_tail y).symm
      conv_lhs => rw [hy]
      rw [MvPolynomial.eval_eq_eval_mv_eval', AlgEquiv.apply_symm_apply]
    -- Show equality as a continuous identity in `t = x 0` on `{t | 1 + τ * t ≠ 0}`.
    let y := Fin.tail x
    suffices hfun : ∀ t : ℝ, 1 + τ * t ≠ 0 →
        ((P.reverse.map (MvPolynomial.eval y)).eval (t / (1 + τ * t))) * (1 + τ * t) ^ P.natDegree =
        (Q.reverse.map (MvPolynomial.eval y)).eval t by
      rw [hev, hev]
      simpa only [g, Fin.cons_zero, Fin.tail_cons] using hfun (x 0) hdx
    -- First verify for all `t ≠ 0` with `1 + τ * t ≠ 0`, then extend to `t = 0` by continuity.
    have hne0 : ∀ t : ℝ, t ≠ 0 → 1 + τ * t ≠ 0 →
        ((P.reverse.map (MvPolynomial.eval y)).eval (t / (1 + τ * t))) * (1 + τ * t) ^ P.natDegree =
        (Q.reverse.map (MvPolynomial.eval y)).eval t := by
      intro t ht hdt
      have hPmap : P.reverse.map (MvPolynomial.eval y) =
          (P.map (MvPolynomial.eval y)).reflect P.natDegree := by
        rw [Polynomial.reverse, ← Polynomial.reflect_map]
      have hQmap : Q.reverse.map (MvPolynomial.eval y) =
          ((P.map (MvPolynomial.eval y)).comp (Polynomial.X + Polynomial.C τ)).reflect
            P.natDegree := by
        rw [Polynomial.reverse, hQdeg, ← Polynomial.reflect_map]
        congr 1
        simp [Q, Polynomial.map_comp]
      rw [hPmap, hQmap]
      have hPle : (P.map (MvPolynomial.eval y)).natDegree ≤ P.natDegree :=
        Polynomial.natDegree_map_le
      have hQle : ((P.map (MvPolynomial.eval y)).comp (Polynomial.X + Polynomial.C τ)).natDegree ≤
          P.natDegree := by
        rw [← Polynomial.taylor_apply, Polynomial.natDegree_taylor]
        exact hPle
      let u := t / (1 + τ * t)
      have hu0 : u ≠ 0 := div_ne_zero ht hdt
      have hinv_u : u⁻¹ = t⁻¹ + τ := by
        dsimp only [u]
        field_simp [ht, hdt]
      let _ : Invertible u⁻¹ := invertibleOfNonzero (inv_ne_zero hu0)
      have h1 := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℝ) u⁻¹ P.natDegree
        (P.map (MvPolynomial.eval y)) hPle
      simp only [Polynomial.eval₂_id, invOf_eq_inv, inv_inv] at h1
      let _ : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero ht)
      have h2 := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℝ) t⁻¹ P.natDegree
        ((P.map (MvPolynomial.eval y)).comp (Polynomial.X + Polynomial.C τ)) hQle
      simp only [Polynomial.eval₂_id, invOf_eq_inv, inv_inv, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at h2
      have h1' : ((P.map (MvPolynomial.eval y)).reflect P.natDegree).eval u =
          u ^ P.natDegree * (P.map (MvPolynomial.eval y)).eval (t⁻¹ + τ) := by
        rw [← hinv_u]
        have hupow : (u⁻¹) ^ P.natDegree ≠ 0 := pow_ne_zero _ (inv_ne_zero hu0)
        calc ((P.map (MvPolynomial.eval y)).reflect P.natDegree).eval u
            = u ^ P.natDegree *
                (((P.map (MvPolynomial.eval y)).reflect P.natDegree).eval u *
                  (u⁻¹) ^ P.natDegree) := by
              rw [inv_pow]; field_simp [pow_ne_zero _ hu0]
          _ = u ^ P.natDegree * (P.map (MvPolynomial.eval y)).eval u⁻¹ := by rw [h1]
      have h2' : (((P.map (MvPolynomial.eval y)).comp (Polynomial.X + Polynomial.C τ)).reflect
            P.natDegree).eval t =
          t ^ P.natDegree * (P.map (MvPolynomial.eval y)).eval (t⁻¹ + τ) := by
        have htpow : t ^ P.natDegree ≠ 0 := pow_ne_zero _ ht
        calc (((P.map (MvPolynomial.eval y)).comp (Polynomial.X + Polynomial.C τ)).reflect
              P.natDegree).eval t
            = t ^ P.natDegree *
                ((((P.map (MvPolynomial.eval y)).comp (Polynomial.X + Polynomial.C τ)).reflect
                  P.natDegree).eval t * (t⁻¹) ^ P.natDegree) := by
              rw [inv_pow]; field_simp [htpow]
          _ = t ^ P.natDegree * (P.map (MvPolynomial.eval y)).eval (t⁻¹ + τ) := by rw [h2]
      rw [h1', h2']
      dsimp only [u]
      rw [div_pow]
      field_simp [pow_ne_zero _ hdt]
    intro t hdt
    by_cases ht : t = 0
    · subst ht
      -- Both sides are continuous on `{s | 1 + τ * s ≠ 0}` and agree on `s ≠ 0`.
      let lhs : ℝ → ℝ := fun s ↦
        ((P.reverse.map (MvPolynomial.eval y)).eval (s / (1 + τ * s))) * (1 + τ * s) ^ P.natDegree
      let rhs : ℝ → ℝ := fun s ↦ (Q.reverse.map (MvPolynomial.eval y)).eval s
      have hlhs : ContinuousAt lhs 0 := by
        have hdiv : ContinuousAt (fun s : ℝ ↦ s / (1 + τ * s)) 0 :=
          continuousAt_id.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
            (by norm_num)
        exact ((Polynomial.continuous _).continuousAt.comp hdiv).mul
          ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).pow P.natDegree)
      have hrhs : ContinuousAt rhs 0 := (Polynomial.continuous _).continuousAt
      have hev : lhs =ᶠ[𝓝[≠] (0 : ℝ)] rhs := by
        have hopen : IsOpen {s : ℝ | 1 + τ * s ≠ 0} :=
          isOpen_ne.preimage (continuous_const.add (continuous_const.mul continuous_id))
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (by norm_num : (1 : ℝ) + τ * 0 ≠ 0)),
          self_mem_nhdsWithin] with s hs hne
        exact hne0 s hne hs
      exact tendsto_nhds_unique (hlhs.tendsto.mono_left nhdsWithin_le_nhds)
        ((hrhs.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)
    · exact hne0 t ht hdt
  have heq : ∀ᶠ x : Fin (i + 1) → ℝ in 𝓝 (Fin.cons 0 r),
      MvPolynomial.eval (g x) ((MvPolynomial.finSuccEquiv ℝ i).symm P.reverse) *
        (1 + τ * x 0) ^ P.natDegree =
      MvPolynomial.eval x ((MvPolynomial.finSuccEquiv ℝ i).symm Q.reverse) := by
    filter_upwards [hden.continuousAt.eventually_ne hden0] with x hx
    exact hpoint_eq x hx
  have hg0 : g (Fin.cons 0 r) = Fin.cons 0 r := by
    simp [g]
  simpa only [hg0] using MvPolynomial.orderAt_le_of_analyticAt_mul_eq
    ((MvPolynomial.finSuccEquiv ℝ i).symm P.reverse)
    ((MvPolynomial.finSuccEquiv ℝ i).symm Q.reverse)
    (Fin.cons 0 r) hg hu heq

private theorem orderAt_shiftReversePoly_eq_projOrderAt {i : ℕ}
    (p : MvPolynomial (Fin (i + 1)) ℝ) (τ : ℝ) (r : Fin i → ℝ) (w : ℝ) :
    ((MvPolynomial.finSuccEquiv ℝ i).symm (shiftReversePoly p τ)).orderAt (Fin.cons w r) =
      projOrderAt p r (mobiusFromInv τ w) := by
  by_cases hw : w = 0
  · subst hw
    rw [mobiusFromInv_zero, projOrderAt_infty, ← orderAt_finSuccEquiv_symm_eq_snoc]
    apply le_antisymm
    · have hback : ((toLastVarPoly p).comp (Polynomial.X + Polynomial.C (MvPolynomial.C τ))).comp
          (Polynomial.X + Polynomial.C (MvPolynomial.C (-τ))) = toLastVarPoly p := by
        rw [Polynomial.comp_assoc]
        simp [Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp, map_neg]
      have h := orderAt_reverse_le_comp_X_add_C
        ((toLastVarPoly p).comp (Polynomial.X + Polynomial.C (MvPolynomial.C τ))) (-τ) r
      rwa [hback] at h
    · exact orderAt_reverse_le_comp_X_add_C (toLastVarPoly p) τ r
  · rw [mobiusFromInv_of_ne_zero τ hw, projOrderAt_coe, shiftReversePoly]
    conv_lhs => rw [← inv_inv w]
    rw [Polynomial.orderAt_reverse _ r (inv_ne_zero hw), Polynomial.orderAt_comp_X_add_C,
      add_comm w⁻¹ τ, orderAt_toLastVarPoly_eq]

/-! ### Path-connected analytic neighborhoods and `LocallyPathConnectedSpace` -/

/-- Around any point `x₀ ∈ S` of a `d`-dimensional analytic submanifold `S ⊆ ℝⁱ` and any open
set `U ⊆ ℝⁱ` containing `x₀`, there exists a relatively open path-connected (hence connected)
`d`-dimensional analytic submanifold neighborhood `V ⊆ S ∩ U` of `x₀`. -/
private theorem exists_pathConnected_submanifold_nhd {i d : ℕ} {S : Set (Fin i → ℝ)}
    (hS : TauCeti.IsAnalyticSubmanifold d S) {x₀ : Fin i → ℝ} (hx₀ : x₀ ∈ S)
    {U : Set (Fin i → ℝ)} (hU : IsOpen U) (hx₀U : x₀ ∈ U) :
    ∃ W : Set (Fin i → ℝ), IsOpen W ∧ x₀ ∈ W ∧ S ∩ W ⊆ U ∧
      IsPathConnected (S ∩ W) ∧ TauCeti.IsAnalyticSubmanifold d (S ∩ W) := by
  obtain ⟨e, hx₀e, he⟩ := hS.exists_isAnalyticChart x₀ hx₀
  let a : Fin d → ℝ := TauCeti.firstCoords ℝ i d (e x₀)
  let φ : (Fin d → ℝ) → Fin i → ℝ := fun u ↦ e.symm (TauCeti.firstCoords ℝ d i u)
  have hφ_cont : ContinuousAt φ a := (he.analyticAt_symm_firstCoords hx₀e hx₀).continuousAt
  have hφa : φ a = x₀ := he.symm_firstCoords_firstCoords_apply hx₀e hx₀
  have hmem : ∀ᶠ u in 𝓝 a,
      φ u ∈ e.source ∩ S ∧ φ u ∈ U ∧ TauCeti.firstCoords ℝ d i u ∈ e.target := by
    have htar : TauCeti.firstCoords ℝ d i ⁻¹' e.target ∈ 𝓝 a := by
      refine (TauCeti.firstCoords ℝ d i).continuous.continuousAt.preimage_mem_nhds
        (e.open_target.mem_nhds ?_)
      rw [he.firstCoords_firstCoords_apply hx₀e hx₀]
      exact e.map_source hx₀e
    filter_upwards [he.eventually_symm_firstCoords_mem hx₀e hx₀,
      hφ_cont.preimage_mem_nhds (by rw [hφa]; exact hU.mem_nhds hx₀U), htar] with u h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hmem
  let W : Set (Fin i → ℝ) :=
    e.source ∩ e ⁻¹' (TauCeti.firstCoords ℝ i d ⁻¹' Metric.ball a ε)
  have hWo : IsOpen W := by
    have h := e.continuousOn.isOpen_inter_preimage e.open_source
      ((Metric.isOpen_ball (x := a) (ε := ε)).preimage (TauCeti.firstCoords ℝ i d).continuous)
    simpa only [W] using h
  have hx₀W : x₀ ∈ W := ⟨hx₀e, mem_ball_self hε⟩
  have hSW_eq : S ∩ W = φ '' Metric.ball a ε := by
    ext y
    constructor
    · rintro ⟨hyS, hye, hyball⟩
      refine ⟨TauCeti.firstCoords ℝ i d (e y), hyball, ?_⟩
      exact he.symm_firstCoords_firstCoords_apply hye hyS
    · rintro ⟨u, hu, rfl⟩
      have h1 := hball u hu
      refine ⟨h1.1.2, h1.1.1, ?_⟩
      simp only [mem_preimage, φ, e.right_inv h1.2.2,
        TauCeti.firstCoords_firstCoords_of_le hS.le]
      exact hu
  refine ⟨W, hWo, hx₀W, ?_, ?_, hS.inter hWo ⟨x₀, hx₀, hx₀W⟩⟩
  · rw [hSW_eq]
    rintro _ ⟨u, hu, rfl⟩
    exact (hball u hu).2.1
  · rw [hSW_eq]
    have hφ_contOn : ContinuousOn φ (Metric.ball a ε) :=
      e.continuousOn_symm.comp (TauCeti.firstCoords ℝ d i).continuous.continuousOn
        fun u hu ↦ (hball u hu).2.2
    exact (convex_ball a ε).isPathConnected (nonempty_ball.mpr hε) |>.image' hφ_contOn

/-! ### Local analytic projective delineation around a base point -/

/-- Around every point `x₀ ∈ R` where `p` is non-nullified and `disc_{x_{i+1}}(p) ≠ 0` is
order-invariant on `R`, there is an open neighborhood `W` of `x₀` in `ℝⁱ` such that `V = R ∩ W`
is a path-connected `d`-dimensional analytic submanifold admitting an analytic projective
delineation of `p` whose projective sections are order-invariant. -/
private theorem exists_local_projDelineation {i d : ℕ} {R : Set (Fin i → ℝ)}
    (hS : TauCeti.IsAnalyticSubmanifold d R) {p : MvPolynomial (Fin (i + 1)) ℝ}
    (hnull : ∀ r ∈ R, ¬IsNullified p r)
    (hdisc_ne : discLast p ≠ 0) (hdisc_ord : OrderInvariant (discLast p) R)
    {x₀ : Fin i → ℝ} (hx₀ : x₀ ∈ R) :
    ∃ W : Set (Fin i → ℝ), IsOpen W ∧ x₀ ∈ W ∧
      IsPathConnected (R ∩ W) ∧ TauCeti.IsAnalyticSubmanifold d (R ∩ W) ∧
      ∃ D : ProjDelineation p (R ∩ W),
        (∀ j : Fin D.count, ∃ f : (Fin i → ℝ) → OnePoint ℝ,
          AnalyticProjOnSubmanifold d f (R ∩ W) ∧ ∀ r : ↥(R ∩ W), f r.1 = D.root j r) ∧
        (∀ j : Fin D.count, ∀ r₁ r₂ : ↥(R ∩ W),
          projOrderAt p r₁.1 (D.root j r₁) = projOrderAt p r₂.1 (D.root j r₂)) := by
  classical
  have hfp0 : fiberPoly p x₀ ≠ 0 := fun h ↦ hnull x₀ hx₀ (isNullified_iff.mpr h)
  obtain ⟨τ, hτ_notMem⟩ := Infinite.exists_notMem_finset (fiberPoly p x₀).roots.toFinset
  have hτ0 : (fiberPoly p x₀).eval τ ≠ 0 :=
    fun h ↦ hτ_notMem (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hfp0).mpr h))
  let c : MvPolynomial (Fin i) ℝ := (toLastVarPoly p).eval (MvPolynomial.C τ)
  have hc_eval (r : Fin i → ℝ) : MvPolynomial.eval r c = (fiberPoly p r).eval τ :=
    eval_toLastVarPoly_C p r τ
  have hc0 : c ≠ 0 := fun h ↦ hτ0 (by rw [← hc_eval, h, map_zero])
  let U : Set (Fin i → ℝ) := {r | MvPolynomial.eval r c ≠ 0}
  have hUo : IsOpen U := isOpen_ne.preimage (MvPolynomial.continuous_eval c)
  have hx₀U : x₀ ∈ U := by simpa [U, hc_eval] using hτ0
  obtain ⟨W, hWo, hx₀W, hsubU, hVpc, hVsub⟩ :=
    exists_pathConnected_submanifold_nhd hS hx₀ hUo hx₀U
  let V : Set (Fin i → ℝ) := R ∩ W
  let q := shiftReversePoly p τ
  have hq_fiber : ∀ r ∈ V, q.map (MvPolynomial.eval r) ≠ 0 := by
    intro r hr h0
    have hcr : (fiberPoly p r).eval τ ≠ 0 := by simpa [U, hc_eval] using hsubU hr
    have hcoeff : (q.map (MvPolynomial.eval r)).coeff (degLast p) = 0 := by simp [h0]
    rw [shiftReversePoly_map_eval, Polynomial.coeff_reflect, Polynomial.revAt_le le_rfl,
      Nat.sub_self, ← Polynomial.taylor_apply, Polynomial.taylor_coeff_zero] at hcoeff
    exact hcr hcoeff
  have hq_deg : ∀ r ∈ V, ∀ r' ∈ V,
      (q.map (MvPolynomial.eval r)).natDegree = (q.map (MvPolynomial.eval r')).natDegree := by
    intro r hr r' hr'
    have h1 : (fiberPoly p r).eval τ ≠ 0 := by simpa [U, hc_eval] using hsubU hr
    have h2 : (fiberPoly p r').eval τ ≠ 0 := by simpa [U, hc_eval] using hsubU hr'
    rw [natDegree_shiftReversePoly_map h1, natDegree_shiftReversePoly_map h2]
  have hq_discr : q.discr = discLast p := shiftReversePoly_discr hc0
  have hq_discr_ne : q.discr ≠ 0 := hq_discr ▸ hdisc_ne
  have hq_discr_ord : ∀ r ∈ V, ∀ r' ∈ V, q.discr.orderAt r = q.discr.orderAt r' :=
    fun r hr r' hr' ↦ hq_discr ▸ (orderInvariant_iff.mp hdisc_ord) r hr.1 r' hr'.1
  obtain ⟨D₀, hD₀_ana, hD₀_ord⟩ := TauCeti.exists_analytic_delineation_of_orderAt_discr_eq
    hVsub hVpc.isConnected.isPreconnected hq_fiber hq_deg hq_discr_ne hq_discr_ord
  let D : ProjDelineation p V := {
    count := D₀.count
    root := fun j r ↦ mobiusFromInv τ (D₀.root j r)
    continuous_root := fun j ↦ (continuous_mobiusFromInv τ).comp (D₀.continuous_root j)
    injective_root := fun r ↦ (mobiusFromInv_injective τ).comp (D₀.strictMono_root r).injective
    multiplicity := fun j ↦ D₀.multiplicity () j
    multiplicity_pos := fun j ↦ by
      obtain ⟨u, hu⟩ := D₀.exists_multiplicity_pos j
      cases u
      exact hu
    isProjRoot_iff := fun r z ↦ by
      have hcr : (fiberPoly p r.1).eval τ ≠ 0 := by simpa [U, hc_eval] using hsubU r.2
      constructor
      · intro hz
        have hne_tau : z ≠ (τ : OnePoint ℝ) := by
          intro hEq
          rw [hEq, isProjRoot_coe_iff (natDegree_fiberPoly_le p r.1)] at hz
          exact hcr hz
        have hroot : (q.map (MvPolynomial.eval r.1)).IsRoot (mobiusToInv τ z) := by
          rw [isRoot_shiftReversePoly_iff, mobiusFromInv_mobiusToInv hne_tau]
          exact hz
        obtain ⟨j, hj⟩ := D₀.exists_root_eq () r (hq_fiber r.1 r.2) _ hroot
        exact ⟨j, by rw [hj, mobiusFromInv_mobiusToInv hne_tau]⟩
      · rintro ⟨j, rfl⟩
        rw [← isRoot_shiftReversePoly_iff]
        have hpos : 0 < D₀.multiplicity () j := by
          obtain ⟨u, hu⟩ := D₀.exists_multiplicity_pos j
          cases u; exact hu
        exact ((D₀.multiplicity_pos_iff r).mp hpos).2
    projRootMultiplicity_root := fun r j ↦ by
      have hcr : (fiberPoly p r.1).eval τ ≠ 0 := by simpa [U, hc_eval] using hsubU r.2
      rw [← rootMultiplicity_shiftReversePoly_eq hcr]
      exact D₀.rootMultiplicity_root () j r
  }
  refine ⟨W, hWo, hx₀W, hVpc, hVsub, D, ?_, ?_⟩
  · intro j
    obtain ⟨f₀, hf₀_ana, hf₀_eq⟩ := hD₀_ana j
    refine ⟨fun x ↦ mobiusFromInv τ (f₀ x),
      analyticProjOnSubmanifold_mobiusFromInv hf₀_ana τ, fun r ↦ ?_⟩
    exact congrArg (mobiusFromInv τ) (hf₀_eq r)
  · intro j r₁ r₂
    dsimp only [D]
    rw [← orderAt_shiftReversePoly_eq_projOrderAt p τ r₁.1 (D₀.root j r₁),
      ← orderAt_shiftReversePoly_eq_projOrderAt p τ r₂.1 (D₀.root j r₂)]
    exact hD₀_ord j r₁ r₂

/-! ### Theorem 2.1 (`thm:delineable`): Delineability of a Polynomial -/

/-- **Theorem 2.1 (`thm:delineable`)** [McCallum 1998, Thm. 2; Brown 2001, Thm. 3.1]
(`main.tex:458-462`):
let `R ⊆ ℝⁱ` be a connected `d`-dimensional analytic submanifold and `p ∈ ℝ[x₁, ..., x_{i+1}]`
of level `i + 1`. If `p` is not nullified at any point in `R`, `disc_{x_{i+1}}(p) ≠ 0` is
order-invariant on `R`, and `ldcf_{x_{i+1}}(p)` is sign-invariant on `R`, then `p` is
analytically delineable on `R` and order-invariant on each of its sections over `R`. -/
theorem analyticDelineable_and_orderInvariant_sections {i d : ℕ} {R : Set (Fin i → ℝ)}
    (hS : TauCeti.IsAnalyticSubmanifold d R) (hconn : IsConnected R)
    {p : MvPolynomial (Fin (i + 1)) ℝ} (hp : HasLevel p)
    (hnull : ∀ r ∈ R, ¬IsNullified p r)
    (hdisc_ne : discLast p ≠ 0) (hdisc_ord : OrderInvariant (discLast p) R)
    (hldcf : SignInvariantPoly (ldcfLast p) R) :
    IsAnalyticDelineable d p R ∧
      ∀ θ : R → ℝ, IsRealRootFn p R θ → OrderInvariant p (sectionGraph R θ) := by
  classical
  -- Step 1: Prove that the fiber degree `(fiberPoly p r).natDegree` is constant on `R`.
  have hdeg_const : ∀ r₁ ∈ R, ∀ r₂ ∈ R,
      (fiberPoly p r₁).natDegree = (fiberPoly p r₂).natDegree := by
    obtain ⟨r₀, hr₀⟩ := hconn.nonempty
    by_cases hld0 : MvPolynomial.eval r₀ (ldcfLast p) = 0
    · -- When `ldcf ≡ 0` on `R`, local projective delineability makes `∞` a local root section
      -- with constant multiplicity `degLast p - (fiberPoly p r).natDegree`, so fiber degree
      -- is locally constant on connected `R`.
      have hall0 : ∀ r ∈ R, MvPolynomial.eval r (ldcfLast p) = 0 := by
        intro r hr
        have hs := hldcf.sign_eq hr hr₀
        rw [hld0, sign_zero] at hs
        exact sign_eq_zero_iff.mp hs
      refine fun r₁ hr₁ r₂ hr₂ ↦ hconn.isPreconnected.apply_eq_of_eventually_eq
        (f := fun r ↦ (fiberPoly p r).natDegree) ?_ hr₁ hr₂
      intro x hx
      obtain ⟨W, hWo, hxW, hVpc, _, D, -, -⟩ :=
        exists_local_projDelineation hS hnull hdisc_ne hdisc_ord hx
      -- `∞` is a projective root everywhere on `R ∩ W`, so one sheet `jInf` is constantly `∞`.
      let _ : ConnectedSpace ↥(R ∩ W) := isConnected_iff_connectedSpace.mp hVpc.isConnected
      have hinf_root : ∀ r : ↥(R ∩ W), IsProjRoot (degLast p) (fiberPoly p r.1) ∞ := fun r ↦ by
        rw [isProjRoot_infty_iff, coeff_degLast_fiberPoly]
        exact hall0 r.1 r.2.1
      obtain ⟨jInf, hjInf⟩ := (D.isProjRoot_iff ⟨x, hx, hxW⟩ ∞).mp (hinf_root ⟨x, hx, hxW⟩)
      have hjInf_const : ∀ r : ↥(R ∩ W), D.root jInf r = ∞ := by
        set S : Set ↥(R ∩ W) := {r | D.root jInf r = ∞}
        have hSc : IsClosed S := isClosed_eq (D.continuous_root jInf) continuous_const
        have hcompl : Sᶜ = ⋃ (k : Fin D.count) (_ : k ≠ jInf), {r | D.root k r = ∞} := by
          ext r
          simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, S]
          constructor
          · intro hne
            obtain ⟨k, hk⟩ := (D.isProjRoot_iff r ∞).mp (hinf_root r)
            exact ⟨k, fun heq ↦ hne (heq ▸ hk), hk⟩
          · rintro ⟨k, hkne, hk⟩ heq
            exact hkne (D.injective_root r (hk.trans heq.symm))
        have hSo : IsOpen S := by
          rw [← isClosed_compl_iff, hcompl]
          exact isClosed_iUnion_of_finite fun k ↦ isClosed_iUnion_of_finite fun _ ↦
            isClosed_eq (D.continuous_root k) continuous_const
        have hSu : S = univ := by
          rcases isClopen_iff.mp ⟨hSc, hSo⟩ with hempty | huniv
          · exact absurd (hempty ▸ hjInf : (⟨x, hx, hxW⟩ : ↥(R ∩ W)) ∈ (∅ : Set _))
              (notMem_empty _)
          · exact huniv
        intro r
        exact Set.eq_univ_iff_forall.mp hSu r
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (hWo.mem_nhds hxW)] with y hy hyW
      have hm1 := D.projRootMultiplicity_root ⟨y, hy, hyW⟩ jInf
      have hm2 := D.projRootMultiplicity_root ⟨x, hx, hxW⟩ jInf
      have hny : fiberPoly p y ≠ 0 := fun h ↦ hnull y hy (isNullified_iff.mpr h)
      have hnx : fiberPoly p x ≠ 0 := fun h ↦ hnull x hx (isNullified_iff.mpr h)
      rw [hjInf_const ⟨y, hy, hyW⟩, projRootMultiplicity_infty hny
        (natDegree_fiberPoly_le p y)] at hm1
      rw [hjInf_const ⟨x, hx, hxW⟩, projRootMultiplicity_infty hnx
        (natDegree_fiberPoly_le p x)] at hm2
      have hle1 := natDegree_fiberPoly_le p y
      have hle2 := natDegree_fiberPoly_le p x
      omega
    · -- When `ldcf ≠ 0` on `R`, every fiber has exact degree `degLast p`.
      intro r₁ hr₁ r₂ hr₂
      have hne1 : MvPolynomial.eval r₁ (ldcfLast p) ≠ 0 := fun h1 ↦ by
        have hs := hldcf.sign_eq hr₁ hr₀
        rw [h1, sign_zero] at hs
        exact hld0 (sign_eq_zero_iff.mp hs.symm)
      have hne2 : MvPolynomial.eval r₂ (ldcfLast p) ≠ 0 := fun h2 ↦ by
        have hs := hldcf.sign_eq hr₂ hr₀
        rw [h2, sign_zero] at hs
        exact hld0 (sign_eq_zero_iff.mp hs.symm)
      rw [(natDegree_fiberPoly_eq_degLast_iff hp r₁).mpr hne1,
        (natDegree_fiberPoly_eq_degLast_iff hp r₂).mpr hne2]
  -- Step 2: Apply `TauCeti.exists_analytic_delineation_of_orderAt_discr_eq` globally on `R`.
  have hP_fiber : ∀ r ∈ R, (toLastVarPoly p).map (MvPolynomial.eval r) ≠ 0 := fun r hr h0 ↦
    hnull r hr (isNullified_iff.mpr (by rwa [fiberPoly_eq]))
  have hP_deg : ∀ r₁ ∈ R, ∀ r₂ ∈ R,
      ((toLastVarPoly p).map (MvPolynomial.eval r₁)).natDegree =
        ((toLastVarPoly p).map (MvPolynomial.eval r₂)).natDegree := fun r₁ hr₁ r₂ hr₂ ↦ by
    simpa only [← fiberPoly_eq] using hdeg_const r₁ hr₁ r₂ hr₂
  have hP_disc_ne : (toLastVarPoly p).discr ≠ 0 := by rwa [← discLast_eq]
  have hP_disc_ord : ∀ r₁ ∈ R, ∀ r₂ ∈ R,
      (toLastVarPoly p).discr.orderAt r₁ = (toLastVarPoly p).discr.orderAt r₂ :=
    fun r₁ hr₁ r₂ hr₂ ↦ by
      simpa only [← discLast_eq] using (orderInvariant_iff.mp hdisc_ord) r₁ hr₁ r₂ hr₂
  obtain ⟨D₀, hD₀_ana, hD₀_ord⟩ := TauCeti.exists_analytic_delineation_of_orderAt_discr_eq
    hS hconn.isPreconnected hP_fiber hP_deg hP_disc_ne hP_disc_ord
  let D : RealDelineation p R := {
    count := D₀.count
    root := D₀.root
    continuous_root := D₀.continuous_root
    strictMono_root := D₀.strictMono_root
    multiplicity := fun j ↦ D₀.multiplicity () j
    multiplicity_pos := fun j ↦ by
      obtain ⟨u, hu⟩ := D₀.exists_multiplicity_pos j
      cases u; exact hu
    isRoot_iff := fun r t ↦ by
      rw [fiberPoly_eq]
      constructor
      · intro hroot
        exact D₀.exists_root_eq () r (hP_fiber r.1 r.2) t hroot
      · rintro ⟨j, rfl⟩
        have hpos : 0 < D₀.multiplicity () j := by
          obtain ⟨u, hu⟩ := D₀.exists_multiplicity_pos j
          cases u; exact hu
        exact ((D₀.multiplicity_pos_iff r).mp hpos).2
    rootMultiplicity_root := fun r j ↦ by
      rw [fiberPoly_eq]
      exact D₀.rootMultiplicity_root () j r
  }
  refine ⟨isAnalyticDelineable_iff.mpr ⟨hS, hconn, D, hD₀_ana⟩, fun θ hθ ↦ ?_⟩
  obtain ⟨D', j', rfl⟩ := isRealRootFn_iff.mp hθ
  have hsub : Subsingleton (RealDelineation p R) :=
    RealDelineation.subsingleton_of_nonempty hconn.nonempty
  obtain rfl : D' = D := Subsingleton.elim D' D
  refine orderInvariant_iff.mpr fun x₁ hx₁ x₂ hx₂ ↦ ?_
  rcases mem_sectionGraph.mp hx₁ with ⟨r₁, rfl⟩
  rcases mem_sectionGraph.mp hx₂ with ⟨r₂, rfl⟩
  rw [← orderAt_toLastVarPoly_eq p r₁.1 (D.root j' r₁),
    ← orderAt_toLastVarPoly_eq p r₂.1 (D.root j' r₂)]
  exact hD₀_ord j' r₁ r₂

/-! ### Theorem 3.1 (`thm:pdel`): Projective Delineability -/

/-- Every `d`-dimensional analytic submanifold of `ℝⁱ` is locally path-connected. -/
private theorem locallyPathConnectedSpace_of_isAnalyticSubmanifold {i d : ℕ}
    {R : Set (Fin i → ℝ)} (hS : TauCeti.IsAnalyticSubmanifold d R) :
    LocallyPathConnectedSpace R := by
  refine LocallyPathConnectedSpace.of_bases
    (p := fun (x : R) (W : Set (Fin i → ℝ)) ↦ IsOpen W ∧ x.1 ∈ W ∧ IsPathConnected (R ∩ W))
    (s := fun _ W ↦ Subtype.val ⁻¹' W) (fun x : R ↦ ?_) (fun x W hW ↦ ?_)
  · refine ⟨fun V ↦ ?_⟩
    constructor
    · intro hV
      rw [nhds_induced, Filter.mem_comap] at hV
      obtain ⟨U₀, hU₀, hU₀V⟩ := hV
      obtain ⟨U, hUU₀, hUo, hxU⟩ := _root_.mem_nhds_iff.mp hU₀
      obtain ⟨W, hWo, hxW, hsubU, hWpc, -⟩ :=
        exists_pathConnected_submanifold_nhd hS x.2 hUo hxU
      exact ⟨W, ⟨hWo, hxW, hWpc⟩, fun r hr ↦ hU₀V (hUU₀ (hsubU ⟨r.2, hr⟩))⟩
    · rintro ⟨W, ⟨hWo, hxW, _⟩, hsub⟩
      exact Filter.mem_of_superset
        ((hWo.preimage continuous_subtype_val).mem_nhds hxW) hsub
  · obtain ⟨_, _, hWpc⟩ := hW
    obtain ⟨y, hy⟩ := hWpc.nonempty
    refine ⟨⟨y, hy.1⟩, hy.2, fun z hz ↦ ?_⟩
    obtain ⟨γ, hγ⟩ := hWpc.joinedIn y hy z.1 ⟨z.2, hz⟩
    refine ⟨{
      toFun := fun t ↦ ⟨γ t, (hγ t).1⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target
    }, fun t ↦ (hγ t).2⟩

/-- **Theorem 3.1 (`thm:pdel`)** [Michel et al. 2024, Thm. 2] (`main.tex:663-666`):
let `R ⊆ ℝⁱ` be a simply connected `d`-dimensional analytic submanifold and
`p ∈ ℝ[x₁, ..., x_{i+1}]` of level `i + 1`. If `p` is not nullified at any point in `R` and
`disc_{x_{i+1}}(p) ≠ 0` is order-invariant on `R`, then `p` is analytically projectively
delineable on `R` and order-invariant in each projective `p`-section over `R`. -/
theorem analyticProjectivelyDelineable_and_orderInvariant_sections {i d : ℕ}
    {R : Set (Fin i → ℝ)} (hS : TauCeti.IsAnalyticSubmanifold d R)
    [SimplyConnectedSpace R] {p : MvPolynomial (Fin (i + 1)) ℝ}
    (hnull : ∀ r ∈ R, ¬IsNullified p r)
    (hdisc_ne : discLast p ≠ 0) (hdisc_ord : OrderInvariant (discLast p) R) :
    IsAnalyticProjectivelyDelineable d p R ∧
      ∀ θ : R → OnePoint ℝ, IsProjRootFn p R θ →
        ∀ r₁ r₂ : R, projOrderAt p r₁.1 (θ r₁) = projOrderAt p r₂.1 (θ r₂) := by
  classical
  have hconn : IsConnected R := isConnected_iff_connectedSpace.mpr inferInstance
  let _ : LocallyPathConnectedSpace R := locallyPathConnectedSpace_of_isAnalyticSubmanifold hS
  -- Total space `E` of projective roots over `R` and projection `π : E → R`.
  let E : Type := {z : R × OnePoint ℝ // IsProjRoot (degLast p) (fiberPoly p z.1.1) z.2}
  let π : E → R := fun e ↦ e.1.1
  have hπ_cont : Continuous π := continuous_fst.comp continuous_subtype_val
  have hπ_sep : IsSeparatedMap π :=
    isSeparatedMap_iff_disjoint_nhds.mpr fun _ _ _ hne ↦ disjoint_nhds_nhds.mpr hne
  -- Local analytic projective delineations at every `x : R`.
  have hloc (x : R) := exists_local_projDelineation hS hnull hdisc_ne hdisc_ord x.2
  choose W hWo hxW hVpc hVsub Dloc hDloc_ana hDloc_ord using hloc
  -- Show `π : E → R` is locally injective.
  have hπ_inj : IsLocallyInjective π := by
    intro e
    let x := π e
    let D := Dloc x
    have hxRW : x.1 ∈ R ∩ W x := ⟨x.2, hxW x⟩
    obtain ⟨j₀, hj₀⟩ := (D.isProjRoot_iff ⟨x.1, hxRW⟩ e.1.2).mp e.2
    -- Separate `D.root j₀ x` from `{D.root j x | j ≠ j₀}` in Hausdorff `OnePoint ℝ`.
    have hsep : ∀ j : Fin D.count, j ≠ j₀ →
        ∃ U₁ U₂ : Set (OnePoint ℝ), IsOpen U₁ ∧ IsOpen U₂ ∧
          D.root j₀ ⟨x.1, hxRW⟩ ∈ U₁ ∧ D.root j ⟨x.1, hxRW⟩ ∈ U₂ ∧ Disjoint U₁ U₂ := by
      intro j hj
      exact t2_separation fun heq ↦ hj (D.injective_root ⟨x.1, hxRW⟩ heq.symm)
    choose U₁ U₂ hU₁o hU₂o hmem₁ hmem₂ hdisj using hsep
    let O_z : Set (OnePoint ℝ) := ⋂ (j : Fin D.count) (hj : j ≠ j₀), U₁ j hj
    have hOzo : IsOpen O_z :=
      isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun hj ↦ hU₁o j hj
    have heOz : e.1.2 ∈ O_z := by
      rw [← hj₀]
      simp only [O_z, mem_iInter]
      exact fun j hj ↦ hmem₁ j hj
    -- Shrink the base neighborhood inside `W x` so that every sheet `j ≠ j₀` stays in `U₂ j`.
    let V₀ : Set ↥(R ∩ W x) := ⋂ (j : Fin D.count) (hj : j ≠ j₀), D.root j ⁻¹' U₂ j hj
    have hV₀o : IsOpen V₀ :=
      isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun hj ↦
        (hU₂o j hj).preimage (D.continuous_root j)
    have hxV₀ : (⟨x.1, hxRW⟩ : ↥(R ∩ W x)) ∈ V₀ := by
      simp only [V₀, mem_iInter, mem_preimage]
      exact fun j hj ↦ hmem₂ j hj
    obtain ⟨B, hBo, hB_eq⟩ := isOpen_induced_iff.mp hV₀o
    let B' : Set R := Subtype.val ⁻¹' (W x ∩ B)
    have hB'o : IsOpen B' := ((hWo x).inter hBo).preimage continuous_subtype_val
    have hxB' : x ∈ B' := by
      refine ⟨hxW x, ?_⟩
      have : (⟨x.1, hxRW⟩ : ↥(R ∩ W x)) ∈ Subtype.val ⁻¹' B := hB_eq.symm ▸ hxV₀
      exact this
    let U_e : Set E := Subtype.val ⁻¹' (B' ×ˢ O_z)
    refine ⟨U_e, (hB'o.prod hOzo).preimage continuous_subtype_val, ⟨hxB', heOz⟩, ?_⟩
    intro e₁ he₁ e₂ he₂ hπeq
    apply Subtype.ext
    apply Prod.ext hπeq
    -- Both `e₁.1.2` and `e₂.1.2` lie in `O_z`, while every sheet `j ≠ j₀` lies in `U₂ j`.
    have he₁W : e₁.1.1.1 ∈ R ∩ W x := ⟨e₁.1.1.2, he₁.1.1⟩
    have he₂W : e₂.1.1.1 ∈ R ∩ W x := ⟨e₂.1.1.2, he₂.1.1⟩
    obtain ⟨j₁, hj₁⟩ := (D.isProjRoot_iff ⟨e₁.1.1.1, he₁W⟩ e₁.1.2).mp e₁.2
    obtain ⟨j₂, hj₂⟩ := (D.isProjRoot_iff ⟨e₂.1.1.1, he₂W⟩ e₂.1.2).mp e₂.2
    have hj₁_eq : j₁ = j₀ := by
      by_contra hne
      have h1 : D.root j₁ ⟨e₁.1.1.1, he₁W⟩ ∈ U₁ j₁ hne :=
        (hj₁ ▸ mem_iInter.mp (mem_iInter.mp he₁.2 j₁) hne)
      have hB1 : (⟨e₁.1.1.1, he₁W⟩ : ↥(R ∩ W x)) ∈ V₀ := hB_eq ▸ he₁.1.2
      have h2 : D.root j₁ ⟨e₁.1.1.1, he₁W⟩ ∈ U₂ j₁ hne :=
        mem_iInter.mp (mem_iInter.mp hB1 j₁) hne
      exact disjoint_left.mp (hdisj j₁ hne) h1 h2
    have hj₂_eq : j₂ = j₀ := by
      by_contra hne
      have h1 : D.root j₂ ⟨e₂.1.1.1, he₂W⟩ ∈ U₁ j₂ hne :=
        (hj₂ ▸ mem_iInter.mp (mem_iInter.mp he₂.2 j₂) hne)
      have hB2 : (⟨e₂.1.1.1, he₂W⟩ : ↥(R ∩ W x)) ∈ V₀ := hB_eq ▸ he₂.1.2
      have h2 : D.root j₂ ⟨e₂.1.1.1, he₂W⟩ ∈ U₂ j₂ hne :=
        mem_iInter.mp (mem_iInter.mp hB2 j₂) hne
      exact disjoint_left.mp (hdisj j₂ hne) h1 h2
    rw [← hj₁, ← hj₂, hj₁_eq, hj₂_eq]
    congr 1
    exact Subtype.ext (congrArg (Subtype.val : R → Fin i → ℝ) hπeq)
  -- Show `π : E → R` is a covering map via local sections.
  have hcov : IsCoveringMap π := by
    refine IsCoveringMap.of_isLocallyInjective_of_forall_exists_section
      hπ_cont hπ_inj hπ_sep fun x ↦ ?_
    let U_x : Set R := Subtype.val ⁻¹' W x
    refine ⟨U_x, ((hWo x).preimage continuous_subtype_val).mem_nhds (hxW x), fun e he ↦ ?_⟩
    have heW : e.1.1.1 ∈ W x := he
    have heRW : e.1.1.1 ∈ R ∩ W x := ⟨e.1.1.2, heW⟩
    obtain ⟨j, hj⟩ := ((Dloc x).isProjRoot_iff ⟨e.1.1.1, heRW⟩ e.1.2).mp e.2
    let sec : R → E := fun r ↦
      if hr : r.1 ∈ W x then
        ⟨(r, (Dloc x).root j ⟨r.1, r.2, hr⟩),
          ((Dloc x).isProjRoot_iff ⟨r.1, r.2, hr⟩ _).mpr ⟨j, rfl⟩⟩
      else e
    refine ⟨sec, ?_, ?_, ?_⟩
    · refine continuousOn_iff_continuous_domRestrict.mpr ?_
      have hcont_sub : Continuous (fun r : U_x ↦
          (⟨(r.1, (Dloc x).root j ⟨r.1.1, r.1.2, r.2⟩),
            ((Dloc x).isProjRoot_iff ⟨r.1.1, r.1.2, r.2⟩ _).mpr ⟨j, rfl⟩⟩ : E)) := by
        refine Continuous.subtype_mk ?_ _
        refine continuous_subtype_val.prodMk ?_
        exact ((Dloc x).continuous_root j).comp
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
      refine hcont_sub.congr fun r ↦ ?_
      have hrW : r.1.1 ∈ W x := r.2
      change _ = sec r.1
      simp only [sec, hrW, ↓reduceDIte]
    · intro r hr
      have hrW : r.1 ∈ W x := hr
      simp only [sec, π, hrW, ↓reduceDIte]
    · apply Subtype.ext
      simp only [sec, π, heW, ↓reduceDIte, hj]
  -- Pick a basepoint `x_* ∈ R`, enumerate its finite fiber, and lift `id : C(R, R)` globally!
  obtain ⟨r₀, hr₀⟩ := hconn.nonempty
  let x₀ : R := ⟨r₀, hr₀⟩
  let k : ℕ := (Dloc x₀).count
  let e₀ : Fin k → E := fun j ↦
    ⟨(x₀, (Dloc x₀).root j ⟨x₀.1, x₀.2, hxW x₀⟩),
      ((Dloc x₀).isProjRoot_iff ⟨x₀.1, x₀.2, hxW x₀⟩ _).mpr ⟨j, rfl⟩⟩
  have hlift (j : Fin k) :=
    hcov.existsUnique_continuousMap_lifts (ContinuousMap.id R) x₀ (e₀ j) rfl
  choose F hF hFuniq using hlift
  let θ : Fin k → R → OnePoint ℝ := fun j r ↦ (F j r).1.2
  have hF_proj (j : Fin k) (r : R) : (F j r).1.1 = r := congrFun (hF j).2 r
  -- Locally around every `x : R`, each global sheet `θ j` agrees with some local sheet of `Dloc x`.
  have hagree_loc (x : R) (j : Fin k) :
      ∃ l : Fin (Dloc x).count, ∀ r : ↥(R ∩ W x), θ j ⟨r.1, r.2.1⟩ = (Dloc x).root l r := by
    let _ : ConnectedSpace ↥(R ∩ W x) := isConnected_iff_connectedSpace.mp (hVpc x).isConnected
    have hxRW : x.1 ∈ R ∩ W x := ⟨x.2, hxW x⟩
    have hroot_x : IsProjRoot (degLast p) (fiberPoly p x.1) (θ j x) := by
      have h := (F j x).2
      rwa [hF_proj j x] at h
    obtain ⟨l, hl⟩ := ((Dloc x).isProjRoot_iff ⟨x.1, hxRW⟩ (θ j x)).mp hroot_x
    refine ⟨l, ?_⟩
    let g₁ : ↥(R ∩ W x) → OnePoint ℝ := fun r ↦ θ j ⟨r.1, r.2.1⟩
    have hg₁ : Continuous g₁ :=
      (continuous_snd.comp (continuous_subtype_val.comp (F j).continuous)).comp
        (continuous_subtype_val.subtype_mk _)
    set S : Set ↥(R ∩ W x) := {r | g₁ r = (Dloc x).root l r}
    have hSc : IsClosed S := isClosed_eq hg₁ ((Dloc x).continuous_root l)
    have hcompl : Sᶜ = ⋃ (m : Fin (Dloc x).count) (_ : m ≠ l), {r | g₁ r = (Dloc x).root m r} := by
      ext r
      simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, S]
      constructor
      · intro hne
        have hr_root : IsProjRoot (degLast p) (fiberPoly p r.1) (g₁ r) := by
          have h := (F j ⟨r.1, r.2.1⟩).2
          rwa [hF_proj j ⟨r.1, r.2.1⟩] at h
        obtain ⟨m, hm⟩ := ((Dloc x).isProjRoot_iff r (g₁ r)).mp hr_root
        exact ⟨m, fun heq ↦ hne (heq ▸ hm.symm), hm.symm⟩
      · rintro ⟨m, hmne, hm⟩ heq
        exact hmne ((Dloc x).injective_root r (hm.symm.trans heq))
    have hSo : IsOpen S := by
      rw [← isClosed_compl_iff, hcompl]
      exact isClosed_iUnion_of_finite fun m ↦ isClosed_iUnion_of_finite fun _ ↦
        isClosed_eq hg₁ ((Dloc x).continuous_root m)
    have hSu : S = univ := by
      rcases isClopen_iff.mp ⟨hSc, hSo⟩ with hempty | huniv
      · exact absurd (hempty ▸ hl.symm : (⟨x.1, hxRW⟩ : ↥(R ∩ W x)) ∈ (∅ : Set _))
          (notMem_empty _)
      · exact huniv
    intro r
    exact Set.eq_univ_iff_forall.mp hSu r
  -- Assemble the global `ProjDelineation p R`.
  have hθ_inj : ∀ r : R, Injective fun j ↦ θ j r := by
    intro r j₁ j₂ heq
    have hFeq : F j₁ r = F j₂ r :=
      Subtype.ext (Prod.ext ((hF_proj j₁ r).trans (hF_proj j₂ r).symm) heq)
    have hF_all : F j₁ = F j₂ := DFunLike.coe_injective <|
      hcov.eq_of_comp_eq (F j₁).continuous (F j₂).continuous
        ((hF j₁).2.trans (hF j₂).2.symm) r hFeq
    have he0_eq : e₀ j₁ = e₀ j₂ := by
      rw [← (hF j₁).1, ← (hF j₂).1, hF_all]
    exact (Dloc x₀).injective_root ⟨x₀.1, x₀.2, hxW x₀⟩
      (congrArg (fun e : E ↦ e.1.2) he0_eq)
  have hθ_roots : ∀ (r : R) (z : OnePoint ℝ),
      IsProjRoot (degLast p) (fiberPoly p r.1) z ↔ ∃ j : Fin k, θ j r = z := by
    intro r z
    constructor
    · intro hz
      let er : E := ⟨(r, z), hz⟩
      obtain ⟨G, ⟨hGr, hGcomp⟩, _⟩ :=
        hcov.existsUnique_continuousMap_lifts (ContinuousMap.id R) r er rfl
      have hG0 : (G x₀).1.1 = x₀ := congrFun hGcomp x₀
      have hx0_root : IsProjRoot (degLast p) (fiberPoly p x₀.1) (G x₀).1.2 := by
        have h := (G x₀).2
        rwa [hG0] at h
      obtain ⟨j, hj⟩ := ((Dloc x₀).isProjRoot_iff ⟨x₀.1, x₀.2, hxW x₀⟩ (G x₀).1.2).mp hx0_root
      have hGx0 : G x₀ = e₀ j :=
        Subtype.ext (Prod.ext hG0 hj.symm)
      have hGF : G = F j := hFuniq j G ⟨hGx0, hGcomp⟩
      exact ⟨j, by
        have := congrArg (fun f : C(R, E) ↦ (f r).1.2) hGF.symm
        simpa [θ, hGr, er] using this⟩
    · rintro ⟨j, rfl⟩
      have h := (F j r).2
      rwa [hF_proj j r] at h
  have hθ_mult : ∀ j : Fin k, ∀ r : R,
      projRootMultiplicity (degLast p) (fiberPoly p r.1) (θ j r) = (Dloc x₀).multiplicity j := by
    intro j r
    have hconst : ∀ r₁ ∈ R, ∀ r₂ ∈ R,
        projRootMultiplicity (degLast p) (fiberPoly p r₁)
          (Function.extend Subtype.val (θ j) (fun _ ↦ ∞) r₁) =
        projRootMultiplicity (degLast p) (fiberPoly p r₂)
          (Function.extend Subtype.val (θ j) (fun _ ↦ ∞) r₂) := by
      refine fun r₁ hr₁ r₂ hr₂ ↦ hconn.isPreconnected.apply_eq_of_eventually_eq
        (f := fun y ↦ projRootMultiplicity (degLast p) (fiberPoly p y)
          (Function.extend Subtype.val (θ j) (fun _ ↦ ∞) y)) ?_ hr₁ hr₂
      intro x hx
      obtain ⟨l, hl⟩ := hagree_loc ⟨x, hx⟩ j
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds ((hWo ⟨x, hx⟩).mem_nhds (hxW ⟨x, hx⟩))] with y hy hyW
      have hy_ext : Function.extend Subtype.val (θ j) (fun _ ↦ ∞) y = θ j ⟨y, hy⟩ :=
        Subtype.val_injective.extend_apply _ _ ⟨y, hy⟩
      have hx_ext : Function.extend Subtype.val (θ j) (fun _ ↦ ∞) x = θ j ⟨x, hx⟩ :=
        Subtype.val_injective.extend_apply _ _ ⟨x, hx⟩
      rw [hy_ext, hx_ext, hl ⟨y, hy, hyW⟩, hl ⟨x, hx, hxW ⟨x, hx⟩⟩,
        (Dloc ⟨x, hx⟩).projRootMultiplicity_root ⟨y, hy, hyW⟩ l,
        (Dloc ⟨x, hx⟩).projRootMultiplicity_root ⟨x, hx, hxW ⟨x, hx⟩⟩ l]
    have h := hconst r.1 r.2 x₀.1 x₀.2
    rw [Subtype.val_injective.extend_apply _ _ r,
      Subtype.val_injective.extend_apply _ _ x₀] at h
    rw [h]
    have hθ0 : θ j x₀ = (Dloc x₀).root j ⟨x₀.1, x₀.2, hxW x₀⟩ := by
      dsimp only [θ]
      rw [(hF j).1]
    rw [hθ0]
    exact (Dloc x₀).projRootMultiplicity_root ⟨x₀.1, x₀.2, hxW x₀⟩ j
  let Dglob : ProjDelineation p R := {
    count := k
    root := θ
    continuous_root := fun j ↦ continuous_snd.comp (continuous_subtype_val.comp (F j).continuous)
    injective_root := hθ_inj
    multiplicity := (Dloc x₀).multiplicity
    multiplicity_pos := (Dloc x₀).multiplicity_pos
    isProjRoot_iff := hθ_roots
    projRootMultiplicity_root := fun r j ↦ hθ_mult j r
  }
  -- Global analyticity of each `θ j`.
  have hglob_ana : ∀ j : Fin Dglob.count,
      ∃ f : (Fin i → ℝ) → OnePoint ℝ,
        AnalyticProjOnSubmanifold d f R ∧ ∀ r : R, f r.1 = Dglob.root j r := by
    intro j
    let f : (Fin i → ℝ) → OnePoint ℝ := Function.extend Subtype.val (Dglob.root j) (fun _ ↦ ∞)
    have hf_eq (r : R) : f r.1 = Dglob.root j r := Subtype.val_injective.extend_apply _ _ r
    refine ⟨f, AnalyticProjOnSubmanifold.mk (continuousOn_iff_continuous_domRestrict.mpr
      ((Dglob.continuous_root j).congr fun r ↦ (hf_eq r).symm)) (fun x hx ↦ ?_), hf_eq⟩
    obtain ⟨l, hl⟩ := hagree_loc ⟨x, hx⟩ j
    obtain ⟨floc, hfloc_ana, hfloc_eq⟩ := hDloc_ana ⟨x, hx⟩ l
    obtain ⟨e, hxe, he, hfin, hinf⟩ := hfloc_ana.exists_chart ⟨hx, hxW ⟨x, hx⟩⟩
    let e' := e.restrOpen (W ⟨x, hx⟩) (hWo ⟨x, hx⟩)
    have hxe' : x ∈ e'.source := ⟨hxe, hxW ⟨x, hx⟩⟩
    have he' : TauCeti.IsAnalyticChart d R e' :=
      (he.restrOpen (hWo ⟨x, hx⟩)).of_inter inter_subset_right
    have heq_near : ∀ᶠ u in 𝓝 (TauCeti.firstCoords ℝ i d (e' x)),
        f (e'.symm (TauCeti.firstCoords ℝ d i u)) =
        floc (e.symm (TauCeti.firstCoords ℝ d i u)) := by
      filter_upwards [he'.eventually_symm_firstCoords_mem hxe' hx] with u hu
      have huW : e'.symm (TauCeti.firstCoords ℝ d i u) ∈ R ∩ W ⟨x, hx⟩ := ⟨hu.2, hu.1.2⟩
      rw [hf_eq ⟨_, hu.2⟩]
      dsimp only [Dglob]
      rw [hl ⟨_, huW⟩, ← hfloc_eq ⟨_, huW⟩]
      rfl
    have hfx_eq : f x = floc x := by
      rw [hf_eq ⟨x, hx⟩]
      dsimp only [Dglob]
      rw [hl ⟨x, hx, hxW ⟨x, hx⟩⟩, hfloc_eq ⟨x, hx, hxW ⟨x, hx⟩⟩]
    refine ⟨e', hxe', he', fun hne ↦ ?_, fun hinf2 ↦ ?_⟩
    · refine (hfin (hfx_eq ▸ hne)).congr ?_
      filter_upwards [heq_near] with u hu
      exact congrArg OnePoint.affineChart hu.symm
    · refine (hinf (hfx_eq ▸ hinf2)).congr ?_
      filter_upwards [heq_near] with u hu
      exact congrArg OnePoint.invChart hu.symm
  -- Global order invariance of each projective `p`-section over `R`.
  have hglob_ord : ∀ j : Fin Dglob.count, ∀ r₁ r₂ : R,
      projOrderAt p r₁.1 (Dglob.root j r₁) = projOrderAt p r₂.1 (Dglob.root j r₂) := by
    intro j r₁ r₂
    let f : (Fin i → ℝ) → OnePoint ℝ := Function.extend Subtype.val (Dglob.root j) (fun _ ↦ ∞)
    have hf_eq (r : R) : f r.1 = Dglob.root j r := Subtype.val_injective.extend_apply _ _ r
    have h := hconn.isPreconnected.apply_eq_of_eventually_eq
      (f := fun x ↦ projOrderAt p x (f x)) (fun x hx ↦ ?_) r₁.2 r₂.2
    · rwa [hf_eq r₁, hf_eq r₂] at h
    · obtain ⟨l, hl⟩ := hagree_loc ⟨x, hx⟩ j
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds ((hWo ⟨x, hx⟩).mem_nhds (hxW ⟨x, hx⟩))] with y hy hyW
      rw [hf_eq ⟨y, hy⟩, hf_eq ⟨x, hx⟩]
      dsimp only [Dglob]
      rw [hl ⟨y, hy, hyW⟩, hl ⟨x, hx, hxW ⟨x, hx⟩⟩]
      exact hDloc_ord ⟨x, hx⟩ l ⟨y, hy, hyW⟩ ⟨x, hx, hxW ⟨x, hx⟩⟩
  refine ⟨isAnalyticProjectivelyDelineable_iff.mpr ⟨hS, hconn, Dglob, hglob_ana⟩,
    fun θ' hθ' r₁ r₂ ↦ ?_⟩
  obtain ⟨D', j', rfl⟩ := isProjRootFn_iff.mp hθ'
  obtain ⟨j, hj⟩ := D'.exists_root_eq_of_isConnected hconn Dglob j'
  rw [← hj]
  exact hglob_ord j r₁ r₂

end Papers.arxiv_2508_00512
