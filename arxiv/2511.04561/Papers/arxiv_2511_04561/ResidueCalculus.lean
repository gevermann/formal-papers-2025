module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Morbello, "Moduli space of
   connections on rational irregular curves", arXiv:2511.04561,
   https://arxiv.org/abs/2511.04561. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2511.04561/README.md.
-/

public import Papers.arxiv_2511_04561.RationalCalculus
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Pullback
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Sphere
public import TauCeti.Analysis.Complex.RiemannSurface.RationalFunction
public import TauCeti.FieldTheory.RatFunc.Mobius

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.Contour.Residue.SimplePole

/-!
# Rational 1-Forms and Residue Calculus on `ℙ¹_ℂ`

Bridge between rational connection matrices over `RatFunc ℂ` and meromorphic `1`-forms on the
Riemann sphere `OnePoint ℂ` via `TauCeti.RiemannSurface.OneForm`, computing exact simple-pole
and second-order pole residual matrices of the Diarra–Loray normal form `pvOmegaZero` at
`0`, `1`, `q`, and `∞` in Lean with standard axioms.

## Main declarations

- `ratFuncOneForm`, `ratFuncOneForm_meromorphicAt`, `ratFuncOneForm_residue_coe_eq_eval`,
  `ratFuncOneForm_residue_coe_div_sub_sq`, `ratFuncOneForm_residue_add`,
  `ratFuncOneForm_residue_infty_eq_eval`
- `invInfEquiv`, `invInfEquiv_X`, `ratFunc_eval_eq_div_of_ne_zero`, `ratFunc_eval_mobiusAutOf`
- `connResAt`, `connDoublePoleAt`, `connAtInfty`
- `pvOmegaZero_res_zero`, `pvOmegaZero_doublePole_one`, `pvOmegaZero_res_one`,
  `pvOmegaZero_res_q`, `pvOmegaZero_res_infty`

## Source correspondence

- `main.tex` (`arXiv:2511.04561`):
  - Section 2.2 (`\label{secnormform}`, lines 625–636) and Lemma 3.1 (`\label{tangent}`,
    lines 743–751): residue and second-order pole matrices of `pvOmegaZero` at `0, 1, q, ∞`.

## Formalization notes

None.
-/

public section

open Complex Filter Function Matrix OnePoint Polynomial Set Topology
open scoped ContDiff Manifold MatrixGroups

namespace Papers.arxiv_2511_04561

/-- The meromorphic `1`-form `r(z) dz` on `OnePoint ℂ` associated to `r : RatFunc ℂ`. -/
noncomputable def ratFuncOneForm (r : RatFunc ℂ) :
    TauCeti.RiemannSurface.OneForm (OnePoint ℂ) :=
  (fun x : OnePoint ℂ ↦
    (TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv r).finitePart x) •
    TauCeti.RiemannSurface.sphereCoordinateDifferential

theorem ratFuncOneForm_def (r : RatFunc ℂ) :
    ratFuncOneForm r =
      (fun x : OnePoint ℂ ↦
        (TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv r).finitePart x) •
        TauCeti.RiemannSurface.sphereCoordinateDifferential := by rfl

theorem ratFuncOneForm_meromorphicAt (r : RatFunc ℂ) (x : OnePoint ℂ) :
    (ratFuncOneForm r).MeromorphicAt x :=
  TauCeti.RiemannSurface.OneForm.MeromorphicAt.smul
    ((TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv r).meromorphicAt_finitePart x)
    (TauCeti.RiemannSurface.meromorphicAt_sphereCoordinateDifferential x)

private theorem polynomial_analyticAt (p : ℂ[X]) (z₀ : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ p.eval z) z₀ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hfun : (fun z : ℂ ↦ (p + q).eval z) = (fun z ↦ p.eval z) + (fun z ↦ q.eval z) := by
      ext z; simp [Polynomial.eval_add]
    rw [hfun]
    exact hp.add hq
  | monomial n c =>
    have hfun : (fun z : ℂ ↦ (Polynomial.monomial n c).eval z) = fun z ↦ c * z ^ n := by
      ext z; simp [Polynomial.eval_monomial]
    rw [hfun]
    exact analyticAt_const.mul (analyticAt_id.pow n)

private theorem ratFunc_eval_eq_num_div_denom (r : RatFunc ℂ) (z : ℂ) :
    r.eval (RingHom.id ℂ) z = r.num.eval z / r.denom.eval z := by
  by_cases hd : r.denom.eval z = 0
  · rw [hd, div_zero]
    exact RatFunc.eval_eq_zero_of_eval₂_denom_eq_zero (by simpa using hd)
  · have hmul : r * algebraMap ℂ[X] (RatFunc ℂ) r.denom = algebraMap ℂ[X] (RatFunc ℂ) r.num := by
      have hden : (algebraMap ℂ[X] (RatFunc ℂ) r.denom : RatFunc ℂ) ≠ 0 :=
        RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r)
      conv_lhs => arg 1; rw [← RatFunc.num_div_denom r]
      exact div_mul_cancel₀ _ hden
    have hev := congrArg (RatFunc.eval (RingHom.id ℂ) z) hmul
    rw [RatFunc.eval_mul (RingHom.id ℂ) z (by simpa using hd) (by simp),
      RatFunc.eval_algebraMap, RatFunc.eval_algebraMap,
      Polynomial.eval₂_id, Polynomial.eval₂_id] at hev
    exact eq_div_of_mul_eq hd hev

private theorem eventually_ne_zero_eval_nhdsNE (p : ℂ[X]) (hp : p ≠ 0) (z₀ : ℂ) :
    ∀ᶠ z in 𝓝[≠] z₀, p.eval z ≠ 0 := by
  have hfin : ({z : ℂ | p.eval z = 0} \ {z₀}).Finite :=
    Set.Finite.sdiff
      (p.roots.toFinset.finite_toSet.subset fun z (hz : p.eval z = 0) ↦
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hz))
  refine mem_nhdsWithin.mpr ⟨({z : ℂ | p.eval z = 0} \ {z₀})ᶜ, hfin.isClosed.isOpen_compl,
    fun h ↦ h.2 rfl, fun z hz hpe ↦ hz.1 ⟨hpe, hz.2⟩⟩

/-- Evaluation of a rational function `r = p / q` at a point where `q(z) ≠ 0`. -/
theorem ratFunc_eval_eq_div_of_ne_zero {r : RatFunc ℂ} {p q : ℂ[X]}
    (hr : r = algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q)
    {z : ℂ} (hqz : q.eval z ≠ 0) :
    r.denom.eval z ≠ 0 ∧ r.eval (RingHom.id ℂ) z = p.eval z / q.eval z := by
  have hq0 : q ≠ 0 := fun h ↦ by simp [h] at hqz
  have hdvd : r.denom ∣ q := by
    rw [hr]
    exact RatFunc.denom_div_dvd p q
  have hden : r.denom.eval z ≠ 0 := fun h ↦
    hqz (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd h)
  have hnd : r.num * q = p * r.denom := by
    have h1 : algebraMap ℂ[X] (RatFunc ℂ) (r.num * q) =
        algebraMap ℂ[X] (RatFunc ℂ) (p * r.denom) := by
      have hr' : algebraMap ℂ[X] (RatFunc ℂ) r.num / algebraMap ℂ[X] (RatFunc ℂ) r.denom =
          algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q :=
        (RatFunc.num_div_denom r).trans hr
      have hden' : (algebraMap ℂ[X] (RatFunc ℂ) r.denom : RatFunc ℂ) ≠ 0 :=
        RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r)
      have hq' : (algebraMap ℂ[X] (RatFunc ℂ) q : RatFunc ℂ) ≠ 0 :=
        RatFunc.algebraMap_ne_zero hq0
      simp only [map_mul]
      exact (div_eq_div_iff hden' hq').mp hr'
    exact RatFunc.algebraMap_injective (K := ℂ) h1
  have hev := congrArg (Polynomial.eval z) hnd
  simp only [Polynomial.eval_mul] at hev
  refine ⟨hden, ?_⟩
  rw [ratFunc_eval_eq_num_div_denom]
  field_simp
  linear_combination hev

/-- Residue of `ratFuncOneForm r` at a finite point `z₀ : ℂ` when `(X - z₀) * r` is regular at
`z₀`. -/
theorem ratFuncOneForm_residue_coe_eq_eval {r : RatFunc ℂ} {z₀ : ℂ}
    (hden : ((RatFunc.X - RatFunc.C z₀) * r).denom.eval z₀ ≠ 0) :
    (ratFuncOneForm r).residue (z₀ : OnePoint ℂ) =
      ((RatFunc.X - RatFunc.C z₀) * r).eval (RingHom.id ℂ) z₀ := by
  set s := (RatFunc.X - RatFunc.C z₀) * r
  let g : ℂ → ℂ := fun z ↦ s.num.eval z / s.denom.eval z
  have hg_an : AnalyticAt ℂ g z₀ :=
    (polynomial_analyticAt s.num z₀).div (polynomial_analyticAt s.denom z₀) hden
  have hf_mer : MeromorphicAt (fun z : ℂ ↦ (z - z₀)⁻¹ * g z) z₀ :=
    (TauCeti.Contour.meromorphicAt_sub_inv z₀).mul hg_an.meromorphicAt
  have hf_lim : Tendsto (fun z : ℂ ↦ (z - z₀) * ((z - z₀)⁻¹ * g z)) (𝓝[≠] z₀) (𝓝 (g z₀)) := by
    have hev : (fun z : ℂ ↦ (z - z₀) * ((z - z₀)⁻¹ * g z)) =ᶠ[𝓝[≠] z₀] g := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [mul_inv_cancel_left₀ (sub_ne_zero.mpr hz)]
    exact (hg_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm
  have hres_f : TauCeti.Contour.residue (fun z : ℂ ↦ (z - z₀)⁻¹ * g z) z₀ = g z₀ :=
    TauCeti.Contour.residue_eq_of_tendsto_sub_mul hf_mer hf_lim
  have hcongr : (ratFuncOneForm r).coeff (chartAt ℂ (z₀ : OnePoint ℂ)) =ᶠ[𝓝[≠] z₀]
      fun z : ℂ ↦ (z - z₀)⁻¹ * g z := by
    filter_upwards [eventually_ne_zero_eval_nhdsNE r.denom (RatFunc.denom_ne_zero r) z₀,
      nhdsWithin_le_nhds (s.denom.continuous.continuousAt.eventually_ne hden),
      self_mem_nhdsWithin] with z hrz hsz hz
    rw [OnePoint.chartAt_coe, ratFuncOneForm_def, TauCeti.RiemannSurface.OneForm.coeff_smul,
      TauCeti.RiemannSurface.coeff_sphereCoordinateDifferential_affineChart, Pi.mul_apply,
      mul_one, Function.comp_apply, OnePoint.affineChart_symm_apply]
    have hcoe := TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv_apply_coe r hrz
    rw [TauCeti.RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe hcoe]
    have hx : (RatFunc.X - RatFunc.C z₀ : RatFunc ℂ) =
        algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X - Polynomial.C z₀) := by simp
    have hxden : (RatFunc.X - RatFunc.C z₀).denom.eval z ≠ 0 :=
      (ratFunc_eval_eq_div_of_ne_zero (p := Polynomial.X - Polynomial.C z₀) (q := 1)
        (by rw [hx, map_one, div_one]) (by simp)).1
    have hmul : (z - z₀) * r.eval (RingHom.id ℂ) z = s.eval (RingHom.id ℂ) z := by
      have hm := RatFunc.eval_mul (RingHom.id ℂ) z hxden hrz
      have hxe : (RatFunc.X - RatFunc.C z₀).eval (RingHom.id ℂ) z = z - z₀ := by
        rw [hx, RatFunc.eval_algebraMap]; simp
      rw [hxe] at hm
      exact hm.symm
    have hs_eq : s.eval (RingHom.id ℂ) z = g z := ratFunc_eval_eq_num_div_denom s z
    rw [← hs_eq, ← hmul, inv_mul_cancel_left₀ (sub_ne_zero.mpr hz)]
  rw [OnePoint.chartAt_coe] at hcongr
  rw [TauCeti.RiemannSurface.OneForm.residue_def, OnePoint.chartAt_coe, OnePoint.affineChart_coe,
    TauCeti.Contour.residue_congr_nhdsNE hcongr, hres_f]
  exact (ratFunc_eval_eq_num_div_denom s z₀).symm

/-- Residue of a pure double pole `c / (X - z₀)²` at `z₀ : ℂ` vanishes. -/
theorem ratFuncOneForm_residue_coe_div_sub_sq (c z₀ : ℂ) :
    (ratFuncOneForm (RatFunc.C c / (RatFunc.X - RatFunc.C z₀) ^ 2)).residue (z₀ : OnePoint ℂ) =
      0 := by
  set r := RatFunc.C c / (RatFunc.X - RatFunc.C z₀) ^ 2
  let g : ℂ → ℂ := fun z ↦ -c * (z - z₀)⁻¹
  have hg_mer : MeromorphicAt g z₀ :=
    analyticAt_const.meromorphicAt.mul (TauCeti.Contour.meromorphicAt_sub_inv z₀)
  have hcongr : (ratFuncOneForm r).coeff (chartAt ℂ (z₀ : OnePoint ℂ)) =ᶠ[𝓝[≠] z₀]
      deriv g := by
    filter_upwards [eventually_ne_zero_eval_nhdsNE r.denom (RatFunc.denom_ne_zero r) z₀,
      self_mem_nhdsWithin] with z hrz hz
    rw [OnePoint.chartAt_coe, ratFuncOneForm_def, TauCeti.RiemannSurface.OneForm.coeff_smul,
      TauCeti.RiemannSurface.coeff_sphereCoordinateDifferential_affineChart, Pi.mul_apply,
      mul_one, Function.comp_apply, OnePoint.affineChart_symm_apply]
    have hcoe := TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv_apply_coe r hrz
    rw [TauCeti.RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe hcoe]
    have hr_poly : r = algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C c) /
        algebraMap ℂ[X] (RatFunc ℂ) ((Polynomial.X - Polynomial.C z₀) ^ 2) := by
      simp [r]
    have hq_ne : ((Polynomial.X - Polynomial.C z₀) ^ 2).eval z ≠ 0 := by
      simp [sub_ne_zero.mpr hz]
    rw [(ratFunc_eval_eq_div_of_ne_zero hr_poly hq_ne).2]
    have hd : HasDerivAt g (c / (z - z₀) ^ 2) z := by
      have h1 := ((hasDerivAt_id' z).sub_const z₀).inv (sub_ne_zero.mpr hz)
      convert h1.const_mul (-c) using 1
      ring
    simp [hd.deriv]
  rw [OnePoint.chartAt_coe] at hcongr
  rw [TauCeti.RiemannSurface.OneForm.residue_def, OnePoint.chartAt_coe, OnePoint.affineChart_coe,
    TauCeti.Contour.residue_congr_nhdsNE hcongr, TauCeti.Contour.residue_deriv_eq_zero hg_mer]

theorem ratFuncOneForm_add_eventuallyEq (r s : RatFunc ℂ) (x : OnePoint ℂ) :
    ∀ᶠ y in 𝓝[≠] x, ratFuncOneForm (r + s) y = (ratFuncOneForm r + ratFuncOneForm s) y := by
  have hfp := TauCeti.RiemannSurface.MeromorphicFunction.finitePart_add_eventuallyEq
    (TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv r)
    (TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv s) x
  filter_upwards [hfp] with y hy
  change (TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv (r + s)).finitePart y •
      TauCeti.RiemannSurface.sphereCoordinateDifferential y =
    (TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv r).finitePart y •
      TauCeti.RiemannSurface.sphereCoordinateDifferential y +
    (TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv s).finitePart y •
      TauCeti.RiemannSurface.sphereCoordinateDifferential y
  rw [map_add, hy, Pi.add_apply, add_smul]

theorem ratFuncOneForm_residue_add (r s : RatFunc ℂ) (x : OnePoint ℂ) :
    (ratFuncOneForm (r + s)).residue x =
      (ratFuncOneForm r).residue x + (ratFuncOneForm s).residue x := by
  rw [TauCeti.RiemannSurface.OneForm.residue_congr (ratFuncOneForm_add_eventuallyEq r s x)]
  exact TauCeti.RiemannSurface.OneForm.residue_add
    (ratFuncOneForm_meromorphicAt r x) (ratFuncOneForm_meromorphicAt s x)

/-- Inversion automorphism `X ↦ X⁻¹` of `RatFunc ℂ` for computing residues at `∞`. -/
noncomputable def invInfEquiv : RatFunc ℂ ≃ₐ[ℂ] RatFunc ℂ :=
  RatFunc.mobiusAutOf (a := (0 : ℂ)) (b := 1) (c := 1) (d := 0) (by norm_num)

theorem invInfEquiv_def :
    invInfEquiv = RatFunc.mobiusAutOf (a := (0 : ℂ)) (b := 1) (c := 1) (d := 0) (by norm_num) := by
  rfl

@[simp]
theorem invInfEquiv_X : invInfEquiv (RatFunc.X : RatFunc ℂ) = RatFunc.X⁻¹ := by
  rw [invInfEquiv_def, RatFunc.mobiusAutOf_X, RatFunc.mobiusOf_def]
  simp

@[simp]
theorem invInfEquiv_C (c : ℂ) : invInfEquiv (RatFunc.C c) = RatFunc.C c :=
  AlgEquiv.commutes invInfEquiv c

/-- Pointwise evaluation of a Möbius-substituted rational function `RatFunc.mobiusAutOf hdet r`. -/
theorem ratFunc_eval_mobiusAutOf {a b c d : ℂ} (hdet : a * d - b * c ≠ 0)
    (r : RatFunc ℂ) {z : ℂ} (hcz : c * z + d ≠ 0)
    (hr : r.denom.eval ((a * z + b) / (c * z + d)) ≠ 0) :
    (RatFunc.mobiusAutOf hdet r).denom.eval z ≠ 0 ∧
      (RatFunc.mobiusAutOf hdet r).eval (RingHom.id ℂ) z =
        r.eval (RingHom.id ℂ) ((a * z + b) / (c * z + d)) := by
  set σ := RatFunc.mobiusAutOf hdet
  set w := (a * z + b) / (c * z + d)
  have hpoly : ∀ p : ℂ[X],
      (σ (algebraMap ℂ[X] (RatFunc ℂ) p)).denom.eval z ≠ 0 ∧
      (σ (algebraMap ℂ[X] (RatFunc ℂ) p)).eval (RingHom.id ℂ) z = p.eval w := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, map_add]
      have hden : (σ (algebraMap ℂ[X] (RatFunc ℂ) p) +
          σ (algebraMap ℂ[X] (RatFunc ℂ) q)).denom.eval z ≠ 0 := by
        intro h0
        have hdvd := RatFunc.denom_add_dvd
          (σ (algebraMap ℂ[X] (RatFunc ℂ) p)) (σ (algebraMap ℂ[X] (RatFunc ℂ) q))
        have hmul := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd h0
        rw [Polynomial.eval_mul] at hmul
        rcases mul_eq_zero.mp hmul with h1 | h2
        · exact hp.1 h1
        · exact hq.1 h2
      refine ⟨hden, ?_⟩
      rw [RatFunc.eval_add (RingHom.id ℂ) z hp.1 hq.1, hp.2, hq.2, Polynomial.eval_add]
    | monomial n u =>
      have hmon : algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.monomial n u) =
          RatFunc.C u * RatFunc.X ^ n := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
          RatFunc.algebraMap_X]
      have hcomm : σ (RatFunc.C u) = RatFunc.C u := AlgEquiv.commutes σ u
      have heq : σ (algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.monomial n u)) =
          algebraMap ℂ[X] (RatFunc ℂ)
              (Polynomial.C u * (Polynomial.C a * Polynomial.X + Polynomial.C b) ^ n) /
            algebraMap ℂ[X] (RatFunc ℂ)
              ((Polynomial.C c * Polynomial.X + Polynomial.C d) ^ n) := by
        rw [hmon, map_mul, map_pow, hcomm]
        simp only [σ, RatFunc.mobiusAutOf_X, RatFunc.mobiusOf_def, map_mul, map_pow, map_add,
          RatFunc.algebraMap_C, RatFunc.algebraMap_X]
        rw [div_pow, mul_div_assoc']
      have hqn : ((Polynomial.C c * Polynomial.X + Polynomial.C d) ^ n : ℂ[X]).eval z ≠ 0 := by
        simpa using pow_ne_zero n hcz
      have hres := ratFunc_eval_eq_div_of_ne_zero heq hqn
      refine ⟨hres.1, ?_⟩
      rw [hres.2]
      simp [w, div_pow, mul_div_assoc']
  have hnum := hpoly r.num
  have hden := hpoly r.denom
  have hdiv : σ r = σ (algebraMap ℂ[X] (RatFunc ℂ) r.num) /
      σ (algebraMap ℂ[X] (RatFunc ℂ) r.denom) := by
    rw [← map_div₀ σ, RatFunc.num_div_denom r]
  have hden_val_ne : (σ (algebraMap ℂ[X] (RatFunc ℂ) r.denom)).eval (RingHom.id ℂ) z ≠ 0 := by
    rw [hden.2]
    exact hr
  set P₁ := (σ (algebraMap ℂ[X] (RatFunc ℂ) r.num)).num
  set Q₁ := (σ (algebraMap ℂ[X] (RatFunc ℂ) r.num)).denom
  set P₂ := (σ (algebraMap ℂ[X] (RatFunc ℂ) r.denom)).num
  set Q₂ := (σ (algebraMap ℂ[X] (RatFunc ℂ) r.denom)).denom
  have hQ₁ : Q₁.eval z ≠ 0 := hnum.1
  have hQ₂ : Q₂.eval z ≠ 0 := hden.1
  have hP₂ : P₂.eval z ≠ 0 := by
    intro h0
    apply hden_val_ne
    rw [ratFunc_eval_eq_num_div_denom]
    simp [P₂, h0]
  have hsr_poly : σ r =
      algebraMap ℂ[X] (RatFunc ℂ) (P₁ * Q₂) / algebraMap ℂ[X] (RatFunc ℂ) (Q₁ * P₂) := by
    have h1 : σ (algebraMap ℂ[X] (RatFunc ℂ) r.num) =
        algebraMap ℂ[X] (RatFunc ℂ) P₁ / algebraMap ℂ[X] (RatFunc ℂ) Q₁ :=
      (RatFunc.num_div_denom _).symm
    have h2 : σ (algebraMap ℂ[X] (RatFunc ℂ) r.denom) =
        algebraMap ℂ[X] (RatFunc ℂ) P₂ / algebraMap ℂ[X] (RatFunc ℂ) Q₂ :=
      (RatFunc.num_div_denom _).symm
    have hQ₁' : (algebraMap ℂ[X] (RatFunc ℂ) Q₁ : RatFunc ℂ) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _)
    have hQ₂' : (algebraMap ℂ[X] (RatFunc ℂ) Q₂ : RatFunc ℂ) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _)
    have hP₂' : (algebraMap ℂ[X] (RatFunc ℂ) P₂ : RatFunc ℂ) ≠ 0 :=
      fun h ↦ hP₂ (by simpa using congrArg (RatFunc.eval (RingHom.id ℂ) z) h)
    rw [hdiv, h1, h2]
    simp only [map_mul]
    field_simp
  have hres := ratFunc_eval_eq_div_of_ne_zero hsr_poly (z := z) (by simp [hQ₁, hP₂])
  refine ⟨hres.1, ?_⟩
  rw [hres.2, ratFunc_eval_eq_num_div_denom]
  have hn1 : P₁.eval z / Q₁.eval z = r.num.eval w := by
    simpa [P₁, Q₁, ratFunc_eval_eq_num_div_denom] using hnum.2
  have hd1 : P₂.eval z / Q₂.eval z = r.denom.eval w := by
    simpa [P₂, Q₂, ratFunc_eval_eq_num_div_denom] using hden.2
  rw [← hn1, ← hd1]
  simp only [Polynomial.eval_mul]
  field_simp

private theorem eval_invInfEquiv_of_ne_zero {r : RatFunc ℂ} {w : ℂ} (hw : w ≠ 0)
    (hr : r.denom.eval w⁻¹ ≠ 0) :
    (invInfEquiv r).denom.eval w ≠ 0 ∧
      (invInfEquiv r).eval (RingHom.id ℂ) w = r.eval (RingHom.id ℂ) w⁻¹ := by
  have hcz : (1 : ℂ) * w + 0 ≠ 0 := by simpa using hw
  have hr' : r.denom.eval ((0 * w + 1) / (1 * w + 0)) ≠ 0 := by simpa using hr
  simpa [invInfEquiv_def] using ratFunc_eval_mobiusAutOf (by norm_num) r hcz hr'

private theorem eventually_ne_zero_eval_inv_nhdsNE (p : ℂ[X]) (hp : p ≠ 0) :
    ∀ᶠ w : ℂ in 𝓝[≠] 0, p.eval w⁻¹ ≠ 0 := by
  set q := invInfEquiv (algebraMap ℂ[X] (RatFunc ℂ) p)
  have hq0 : q ≠ 0 := (map_ne_zero_iff invInfEquiv invInfEquiv.injective).mpr
    (RatFunc.algebraMap_ne_zero hp)
  filter_upwards [eventually_ne_zero_eval_nhdsNE q.denom (RatFunc.denom_ne_zero q) 0,
    eventually_ne_zero_eval_nhdsNE q.num (RatFunc.num_ne_zero hq0) 0,
    self_mem_nhdsWithin] with w hqd hqn hw
  have hpoly := eval_invInfEquiv_of_ne_zero (r := algebraMap ℂ[X] (RatFunc ℂ) p) hw (by simp)
  have hev : q.eval (RingHom.id ℂ) w = p.eval w⁻¹ := by simpa [q] using hpoly.2
  rw [← hev, ratFunc_eval_eq_num_div_denom]
  exact div_ne_zero hqn hqd

/-- Residue of `ratFuncOneForm r` at `∞` computed via the inversion `w = X⁻¹`. -/
theorem ratFuncOneForm_residue_infty_eq_eval {r : RatFunc ℂ}
    (hden : (RatFunc.X * (-(invInfEquiv r) * RatFunc.X⁻¹ ^ 2)).denom.eval 0 ≠ 0) :
    (ratFuncOneForm r).residue ∞ =
      (RatFunc.X * (-(invInfEquiv r) * RatFunc.X⁻¹ ^ 2)).eval (RingHom.id ℂ) 0 := by
  set s := RatFunc.X * (-(invInfEquiv r) * RatFunc.X⁻¹ ^ 2)
  let g : ℂ → ℂ := fun w ↦ s.num.eval w / s.denom.eval w
  have hg_an : AnalyticAt ℂ g 0 :=
    (polynomial_analyticAt s.num 0).div (polynomial_analyticAt s.denom 0) hden
  have hf_mer : MeromorphicAt (fun w : ℂ ↦ (w - 0)⁻¹ * g w) 0 :=
    (TauCeti.Contour.meromorphicAt_sub_inv 0).mul hg_an.meromorphicAt
  have hf_lim : Tendsto (fun w : ℂ ↦ (w - 0) * ((w - 0)⁻¹ * g w)) (𝓝[≠] 0) (𝓝 (g 0)) := by
    have hev : (fun w : ℂ ↦ (w - 0) * ((w - 0)⁻¹ * g w)) =ᶠ[𝓝[≠] 0] g := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      rw [mul_inv_cancel_left₀ (sub_ne_zero.mpr hw)]
    exact (hg_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm
  have hres_f : TauCeti.Contour.residue (fun w : ℂ ↦ (w - 0)⁻¹ * g w) 0 = g 0 :=
    TauCeti.Contour.residue_eq_of_tendsto_sub_mul hf_mer hf_lim
  have hcongr : (ratFuncOneForm r).coeff (chartAt ℂ (∞ : OnePoint ℂ)) =ᶠ[𝓝[≠] 0]
      fun w : ℂ ↦ (w - 0)⁻¹ * g w := by
    filter_upwards [eventually_ne_zero_eval_inv_nhdsNE r.denom (RatFunc.denom_ne_zero r),
      nhdsWithin_le_nhds (s.denom.continuous.continuousAt.eventually_ne hden),
      self_mem_nhdsWithin] with w hrw hsw hw
    have hw0 : w ≠ 0 := hw
    have hir_pair := eval_invInfEquiv_of_ne_zero hw0 hrw
    have hirw : (invInfEquiv r).denom.eval w ≠ 0 := hir_pair.1
    rw [OnePoint.chartAt_infty, ratFuncOneForm_def, TauCeti.RiemannSurface.OneForm.coeff_smul,
      Pi.mul_apply, Function.comp_apply, OnePoint.invChart_symm_of_ne_zero hw0]
    have hcoe := TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv_apply_coe r hrw
    rw [TauCeti.RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe hcoe, ← hir_pair.2]
    have hdz : TauCeti.RiemannSurface.sphereCoordinateDifferential.coeff OnePoint.invChart w =
        -(w ^ 2)⁻¹ := by
      have he_aff : (OnePoint.affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ) ∈
          IsManifold.maximalAtlas 𝓘(ℂ) 1 (OnePoint ℂ) := by
        simpa only [OnePoint.chartAt_coe] using
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) ((0 : ℂ) : OnePoint ℂ))
      have he_inv : (OnePoint.invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ) ∈
          IsManifold.maximalAtlas 𝓘(ℂ) 1 (OnePoint ℂ) := by
        simpa only [OnePoint.chartAt_infty] using
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) (∞ : OnePoint ℂ))
      have hy_aff : ((w⁻¹ : ℂ) : OnePoint ℂ) ∈ OnePoint.affineChart.source := by simp
      have hy_inv : ((w⁻¹ : ℂ) : OnePoint ℂ) ∈ OnePoint.invChart.source := by
        simp [inv_ne_zero hw0]
      have hchg := TauCeti.RiemannSurface.OneForm.coeff_eq_coeff_mul_deriv
        TauCeti.RiemannSurface.sphereCoordinateDifferential he_aff he_inv hy_aff hy_inv
      have hinv_val : OnePoint.invChart ((w⁻¹ : ℂ) : OnePoint ℂ) = w := by
        rw [← OnePoint.invChart_symm_of_ne_zero hw0]
        exact OnePoint.invChart.right_inv (by simp)
      rw [hinv_val, TauCeti.RiemannSurface.coeff_sphereCoordinateDifferential_affineChart, one_mul]
        at hchg
      rw [hchg, OnePoint.affineChart_comp_invChart_symm, deriv_inv]
    rw [hdz]
    have hs_eq : s.eval (RingHom.id ℂ) w = g w := ratFunc_eval_eq_num_div_denom s w
    have hmul_s : w * (-((invInfEquiv r).eval (RingHom.id ℂ) w) * (w ^ 2)⁻¹) =
        s.eval (RingHom.id ℂ) w := by
      have hxden : (RatFunc.X : RatFunc ℂ).denom.eval w ≠ 0 := by simp
      have hxinv_pair : (RatFunc.X⁻¹ ^ 2 : RatFunc ℂ).denom.eval w ≠ 0 ∧
          (RatFunc.X⁻¹ ^ 2 : RatFunc ℂ).eval (RingHom.id ℂ) w = (w ^ 2)⁻¹ := by
        have h1 : (RatFunc.X⁻¹ ^ 2 : RatFunc ℂ) =
            algebraMap ℂ[X] (RatFunc ℂ) 1 / algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X ^ 2) := by
          simp [div_eq_mul_inv]
        simpa [one_div] using ratFunc_eval_eq_div_of_ne_zero h1 (z := w) (by simp [hw0])
      have hneg_pair : (-(invInfEquiv r) : RatFunc ℂ).denom.eval w ≠ 0 ∧
          (-(invInfEquiv r) : RatFunc ℂ).eval (RingHom.id ℂ) w =
            -(invInfEquiv r).eval (RingHom.id ℂ) w := by
        have h1 : -(invInfEquiv r) =
            algebraMap ℂ[X] (RatFunc ℂ) (-(invInfEquiv r).num) /
              algebraMap ℂ[X] (RatFunc ℂ) (invInfEquiv r).denom := by
          rw [map_neg, neg_div, RatFunc.num_div_denom]
        have hr2 := ratFunc_eval_eq_div_of_ne_zero h1 hirw
        refine ⟨hr2.1, ?_⟩
        rw [hr2.2, ratFunc_eval_eq_num_div_denom, Polynomial.eval_neg, neg_div]
      have hprod_den : (-(invInfEquiv r) * RatFunc.X⁻¹ ^ 2 : RatFunc ℂ).denom.eval w ≠ 0 := by
        intro h0
        have hdvd := RatFunc.denom_mul_dvd (-(invInfEquiv r)) (RatFunc.X⁻¹ ^ 2)
        have hmul0 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd h0
        rw [Polynomial.eval_mul] at hmul0
        rcases mul_eq_zero.mp hmul0 with h1 | h2
        · exact hneg_pair.1 h1
        · exact hxinv_pair.1 h2
      have hev1 := RatFunc.eval_mul (RingHom.id ℂ) w hxden hprod_den
      have hev2 := RatFunc.eval_mul (RingHom.id ℂ) w hneg_pair.1 hxinv_pair.1
      have hs_def : RatFunc.X * (-(invInfEquiv r) * RatFunc.X⁻¹ ^ 2) = s := rfl
      rw [hs_def] at hev1
      rw [hev1, hev2, hneg_pair.2, hxinv_pair.2]
      simp
    rw [← hs_eq, ← hmul_s]
    simp only [sub_zero]
    field_simp
  rw [OnePoint.chartAt_infty] at hcongr
  rw [TauCeti.RiemannSurface.OneForm.residue_def, OnePoint.chartAt_infty, OnePoint.invChart_infty,
    TauCeti.Contour.residue_congr_nhdsNE hcongr, hres_f]
  exact (ratFunc_eval_eq_num_div_denom s 0).symm

/-- Entrywise residual matrix of a rational connection matrix `Ω` at `x : OnePoint ℂ`. -/
noncomputable def connResAt (Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))
    (x : OnePoint ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ (ratFuncOneForm (Ω i j)).residue x

theorem connResAt_def (Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) (x : OnePoint ℂ) :
    connResAt Ω x = Matrix.of fun i j ↦ (ratFuncOneForm (Ω i j)).residue x := by rfl

@[simp]
theorem connResAt_apply (Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) (x : OnePoint ℂ)
    (i j : Fin 2) :
    connResAt Ω x i j = (ratFuncOneForm (Ω i j)).residue x := by rfl

/-- Leading second-order coefficient matrix `Res_{X = a}((X - a) Ω)` at a finite double pole
`a : ℂ`. -/
noncomputable def connDoublePoleAt (Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))
    (a : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  connResAt ((RatFunc.X - RatFunc.C a) • Ω) (a : OnePoint ℂ)

theorem connDoublePoleAt_def (Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) (a : ℂ) :
    connDoublePoleAt Ω a = connResAt ((RatFunc.X - RatFunc.C a) • Ω) (a : OnePoint ℂ) := by rfl

/-- Transition of a rational connection matrix `Ω` on `O ⊕ O(2)` to the chart `U_∞` around `∞`
via the bundle cocycle `g_{0,∞}(X) = diag(1, X⁻²)`. -/
noncomputable def connAtInfty (Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) :
    Matrix (Fin 2) (Fin 2) (RatFunc ℂ) :=
  !![Ω 0 0, RatFunc.X ^ 2 * Ω 0 1;
     Ω 1 0 / RatFunc.X ^ 2, Ω 1 1 + 2 / RatFunc.X]

theorem connAtInfty_def (Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) :
    connAtInfty Ω =
      !![Ω 0 0, RatFunc.X ^ 2 * Ω 0 1;
         Ω 1 0 / RatFunc.X ^ 2, Ω 1 1 + 2 / RatFunc.X] := by rfl

theorem pvOmegaZero_res_zero (κ : SpectralData) (t : ℂˣ)
    (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    connResAt (pvOmegaZero κ t q pHat) ((0 : ℂ) : OnePoint ℂ) =
      !![0, 1; 0, -κ.κ₀] := by
  have hq0 : q.1 ≠ 0 := q.2.1
  have hx0 : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  have hx1 : (RatFunc.X : RatFunc ℂ) - 1 ≠ 0 := ratFunc_X_sub_one_ne_zero
  have hxq : (RatFunc.X : RatFunc ℂ) - RatFunc.C q.1 ≠ 0 := ratFunc_X_sub_C_ne_zero q.1
  ext i j
  fin_cases i <;> fin_cases j
  · simp [ratFuncOneForm_residue_coe_eq_eval]
  · have hr : (RatFunc.X - RatFunc.C 0) * pvOmegaZero κ t q pHat 0 1 =
        algebraMap ℂ[X] (RatFunc ℂ) 1 /
          algebraMap ℂ[X] (RatFunc ℂ) ((Polynomial.X - 1) ^ 2) := by
      rw [pvOmegaZero_zero_one_eq]
      simp only [map_zero, sub_zero, map_one, map_pow, map_sub, RatFunc.algebraMap_X]
      field_simp
    have hq_ne : ((Polynomial.X - 1) ^ 2 : ℂ[X]).eval 0 ≠ 0 := by norm_num
    have hev := ratFunc_eval_eq_div_of_ne_zero hr hq_ne
    change (ratFuncOneForm (pvOmegaZero κ t q pHat 0 1)).residue ((0 : ℂ) : OnePoint ℂ) = 1
    rw [ratFuncOneForm_residue_coe_eq_eval hev.1, hev.2]
    norm_num
  · have hr : (RatFunc.X - RatFunc.C 0) * pvOmegaZero κ t q pHat 1 0 =
        algebraMap ℂ[X] (RatFunc ℂ)
            ((-Polynomial.C κ.rhoV * Polynomial.X + Polynomial.C (hatK κ t q pHat)) *
              (Polynomial.X - Polynomial.C q.1) * Polynomial.X +
              Polynomial.C pHat * Polynomial.X) /
          algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X - Polynomial.C q.1) := by
      simp only [pvOmegaZero_one_zero, map_zero, sub_zero, map_add, map_sub, map_mul, map_neg,
        RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      field_simp
      ring
    have hq_ne : (Polynomial.X - Polynomial.C q.1 : ℂ[X]).eval 0 ≠ 0 := by
      simpa using neg_ne_zero.mpr hq0
    have hev := ratFunc_eval_eq_div_of_ne_zero hr hq_ne
    change (ratFuncOneForm (pvOmegaZero κ t q pHat 1 0)).residue ((0 : ℂ) : OnePoint ℂ) = 0
    rw [ratFuncOneForm_residue_coe_eq_eval hev.1, hev.2]
    simp
  · have hr : (RatFunc.X - RatFunc.C 0) * pvOmegaZero κ t q pHat 1 1 =
        algebraMap ℂ[X] (RatFunc ℂ)
            ((Polynomial.C (t : ℂ) - Polynomial.C κ.κ₁ * (Polynomial.X - 1)) * Polynomial.X *
              (Polynomial.X - Polynomial.C q.1) -
              Polynomial.C κ.κ₀ * (Polynomial.X - 1) ^ 2 * (Polynomial.X - Polynomial.C q.1) -
              Polynomial.X * (Polynomial.X - 1) ^ 2) /
          algebraMap ℂ[X] (RatFunc ℂ)
            ((Polynomial.X - 1) ^ 2 * (Polynomial.X - Polynomial.C q.1)) := by
      simp only [pvOmegaZero_one_one, map_zero, sub_zero, map_sub, map_mul, map_pow,
        map_one, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      field_simp
    have hq_ne : ((Polynomial.X - 1) ^ 2 * (Polynomial.X - Polynomial.C q.1) : ℂ[X]).eval 0 ≠
        0 := by
      simp [hq0]
    have hev := ratFunc_eval_eq_div_of_ne_zero hr hq_ne
    change (ratFuncOneForm (pvOmegaZero κ t q pHat 1 1)).residue ((0 : ℂ) : OnePoint ℂ) = -κ.κ₀
    rw [ratFuncOneForm_residue_coe_eq_eval hev.1, hev.2]
    simp
    field_simp

theorem pvOmegaZero_doublePole_one (κ : SpectralData) (t : ℂˣ)
    (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    connDoublePoleAt (pvOmegaZero κ t q pHat) 1 = !![0, 1; 0, (t : ℂ)] := by
  have hq1 : 1 - q.1 ≠ 0 := sub_ne_zero.mpr q.2.2.symm
  have hx0 : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  have hx1 : (RatFunc.X : RatFunc ℂ) - 1 ≠ 0 := ratFunc_X_sub_one_ne_zero
  have hxq : (RatFunc.X : RatFunc ℂ) - RatFunc.C q.1 ≠ 0 := ratFunc_X_sub_C_ne_zero q.1
  ext i j
  fin_cases i <;> fin_cases j
  · simp [connDoublePoleAt_def, ratFuncOneForm_residue_coe_eq_eval]
  · have hr : (RatFunc.X - RatFunc.C 1) *
        (((RatFunc.X - RatFunc.C 1 : RatFunc ℂ) • pvOmegaZero κ t q pHat) 0 1) =
        algebraMap ℂ[X] (RatFunc ℂ) 1 / algebraMap ℂ[X] (RatFunc ℂ) Polynomial.X := by
      change (RatFunc.X - RatFunc.C 1) *
        ((RatFunc.X - RatFunc.C 1) * pvOmegaZero κ t q pHat 0 1) = _
      rw [pvOmegaZero_zero_one_eq]
      simp only [map_one, RatFunc.algebraMap_X]
      field_simp
    have hq_ne : (Polynomial.X : ℂ[X]).eval 1 ≠ 0 := by norm_num
    have hev := ratFunc_eval_eq_div_of_ne_zero hr hq_ne
    change (ratFuncOneForm (((RatFunc.X - RatFunc.C 1) • pvOmegaZero κ t q pHat) 0 1)).residue
      ((1 : ℂ) : OnePoint ℂ) = 1
    rw [ratFuncOneForm_residue_coe_eq_eval hev.1, hev.2]
    norm_num
  · have hr : (RatFunc.X - RatFunc.C 1) *
        (((RatFunc.X - RatFunc.C 1 : RatFunc ℂ) • pvOmegaZero κ t q pHat) 1 0) =
        algebraMap ℂ[X] (RatFunc ℂ)
            (((-Polynomial.C κ.rhoV * Polynomial.X + Polynomial.C (hatK κ t q pHat)) *
              (Polynomial.X - Polynomial.C q.1) + Polynomial.C pHat) * (Polynomial.X - 1) ^ 2) /
          algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X - Polynomial.C q.1) := by
      change (RatFunc.X - RatFunc.C 1) *
        ((RatFunc.X - RatFunc.C 1) * pvOmegaZero κ t q pHat 1 0) = _
      simp only [pvOmegaZero_one_zero, map_one, map_add, map_sub,
        map_mul, map_neg, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      field_simp
      ring
    have hq_ne : (Polynomial.X - Polynomial.C q.1 : ℂ[X]).eval 1 ≠ 0 := by
      simpa using hq1
    have hev := ratFunc_eval_eq_div_of_ne_zero hr hq_ne
    change (ratFuncOneForm (((RatFunc.X - RatFunc.C 1) • pvOmegaZero κ t q pHat) 1 0)).residue
      ((1 : ℂ) : OnePoint ℂ) = 0
    rw [ratFuncOneForm_residue_coe_eq_eval hev.1, hev.2]
    simp
  · have hr : (RatFunc.X - RatFunc.C 1) *
        (((RatFunc.X - RatFunc.C 1 : RatFunc ℂ) • pvOmegaZero κ t q pHat) 1 1) =
        algebraMap ℂ[X] (RatFunc ℂ)
            ((Polynomial.C (t : ℂ) - Polynomial.C κ.κ₁ * (Polynomial.X - 1)) *
              Polynomial.X * (Polynomial.X - Polynomial.C q.1) -
              (Polynomial.C κ.κ₀ * (Polynomial.X - Polynomial.C q.1) + Polynomial.X) *
                (Polynomial.X - 1) ^ 2) /
          algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X * (Polynomial.X - Polynomial.C q.1)) := by
      change (RatFunc.X - RatFunc.C 1) *
        ((RatFunc.X - RatFunc.C 1) * pvOmegaZero κ t q pHat 1 1) = _
      simp only [pvOmegaZero_one_one, map_one, map_add, map_sub,
        map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      field_simp
      ring
    have hq_ne : (Polynomial.X * (Polynomial.X - Polynomial.C q.1) : ℂ[X]).eval 1 ≠ 0 := by
      simp [hq1]
    have hev := ratFunc_eval_eq_div_of_ne_zero hr hq_ne
    change (ratFuncOneForm (((RatFunc.X - RatFunc.C 1) • pvOmegaZero κ t q pHat) 1 1)).residue
      ((1 : ℂ) : OnePoint ℂ) = (t : ℂ)
    rw [ratFuncOneForm_residue_coe_eq_eval hev.1, hev.2]
    simp
    field_simp

theorem pvOmegaZero_res_one (κ : SpectralData) (t : ℂˣ)
    (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    connResAt (pvOmegaZero κ t q pHat) ((1 : ℂ) : OnePoint ℂ) =
      !![0, -1; 0, -κ.κ₁] := by
  have hq1 : 1 - q.1 ≠ 0 := sub_ne_zero.mpr q.2.2.symm
  have hx0 : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  have hx1 : (RatFunc.X : RatFunc ℂ) - 1 ≠ 0 := ratFunc_X_sub_one_ne_zero
  have hxq : (RatFunc.X : RatFunc ℂ) - RatFunc.C q.1 ≠ 0 := ratFunc_X_sub_C_ne_zero q.1
  ext i j
  fin_cases i <;> fin_cases j
  · simp [ratFuncOneForm_residue_coe_eq_eval]
  · have hsplit : pvOmegaZero κ t q pHat 0 1 =
        RatFunc.C 1 / (RatFunc.X - RatFunc.C 1) ^ 2 +
          (-1 / (RatFunc.X - 1) + 1 / RatFunc.X) := by
      rw [pvOmegaZero_zero_one]
      simp only [map_one]
      ring
    have hr : (RatFunc.X - RatFunc.C 1) * (-1 / (RatFunc.X - 1) + 1 / RatFunc.X : RatFunc ℂ) =
        algebraMap ℂ[X] (RatFunc ℂ) (-1) / algebraMap ℂ[X] (RatFunc ℂ) Polynomial.X := by
      simp only [map_one, map_neg, RatFunc.algebraMap_X]
      field_simp
      ring
    have hq_ne : (Polynomial.X : ℂ[X]).eval 1 ≠ 0 := by norm_num
    have hev := ratFunc_eval_eq_div_of_ne_zero hr hq_ne
    change (ratFuncOneForm (pvOmegaZero κ t q pHat 0 1)).residue ((1 : ℂ) : OnePoint ℂ) = -1
    rw [hsplit, ratFuncOneForm_residue_add, ratFuncOneForm_residue_coe_div_sub_sq, zero_add,
      ratFuncOneForm_residue_coe_eq_eval hev.1, hev.2]
    norm_num
  · have hr : (RatFunc.X - RatFunc.C 1) * pvOmegaZero κ t q pHat 1 0 =
        algebraMap ℂ[X] (RatFunc ℂ)
            (((-Polynomial.C κ.rhoV * Polynomial.X + Polynomial.C (hatK κ t q pHat)) *
              (Polynomial.X - Polynomial.C q.1) + Polynomial.C pHat) * (Polynomial.X - 1)) /
          algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X - Polynomial.C q.1) := by
      simp only [pvOmegaZero_one_zero, map_one, map_add, map_sub, map_mul, map_neg,
        RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      field_simp
      ring
    have hq_ne : (Polynomial.X - Polynomial.C q.1 : ℂ[X]).eval 1 ≠ 0 := by
      simpa using hq1
    have hev := ratFunc_eval_eq_div_of_ne_zero hr hq_ne
    change (ratFuncOneForm (pvOmegaZero κ t q pHat 1 0)).residue ((1 : ℂ) : OnePoint ℂ) = 0
    rw [ratFuncOneForm_residue_coe_eq_eval hev.1, hev.2]
    simp
  · have hsplit : pvOmegaZero κ t q pHat 1 1 =
        RatFunc.C (t : ℂ) / (RatFunc.X - RatFunc.C 1) ^ 2 +
          (-RatFunc.C κ.κ₁ / (RatFunc.X - 1) - RatFunc.C κ.κ₀ / RatFunc.X -
            1 / (RatFunc.X - RatFunc.C q.1)) := by
      rw [pvOmegaZero_one_one]
      simp only [map_one]
      ring
    have hr : (RatFunc.X - RatFunc.C 1) *
        (-RatFunc.C κ.κ₁ / (RatFunc.X - 1) - RatFunc.C κ.κ₀ / RatFunc.X -
          1 / (RatFunc.X - RatFunc.C q.1) : RatFunc ℂ) =
        algebraMap ℂ[X] (RatFunc ℂ)
            (-Polynomial.C κ.κ₁ * Polynomial.X * (Polynomial.X - Polynomial.C q.1) -
              (Polynomial.C κ.κ₀ * (Polynomial.X - Polynomial.C q.1) + Polynomial.X) *
                (Polynomial.X - 1)) /
          algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X * (Polynomial.X - Polynomial.C q.1)) := by
      simp only [map_one, map_add, map_sub, map_mul, map_neg, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X]
      field_simp
      ring
    have hq_ne : (Polynomial.X * (Polynomial.X - Polynomial.C q.1) : ℂ[X]).eval 1 ≠ 0 := by
      simp [hq1]
    have hev := ratFunc_eval_eq_div_of_ne_zero hr hq_ne
    change (ratFuncOneForm (pvOmegaZero κ t q pHat 1 1)).residue ((1 : ℂ) : OnePoint ℂ) = -κ.κ₁
    rw [hsplit, ratFuncOneForm_residue_add, ratFuncOneForm_residue_coe_div_sub_sq, zero_add,
      ratFuncOneForm_residue_coe_eq_eval hev.1, hev.2]
    simp
    field_simp

theorem pvOmegaZero_res_q (κ : SpectralData) (t : ℂˣ)
    (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    connResAt (pvOmegaZero κ t q pHat) (q.1 : OnePoint ℂ) = !![0, 0; pHat, -1] := by
  have hq0 : q.1 ≠ 0 := q.2.1
  have hq1 : q.1 - 1 ≠ 0 := sub_ne_zero.mpr q.2.2
  have hx0 : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  have hx1 : (RatFunc.X : RatFunc ℂ) - 1 ≠ 0 := ratFunc_X_sub_one_ne_zero
  have hxq : (RatFunc.X : RatFunc ℂ) - RatFunc.C q.1 ≠ 0 := ratFunc_X_sub_C_ne_zero q.1
  ext i j
  fin_cases i <;> fin_cases j
  · simp [ratFuncOneForm_residue_coe_eq_eval]
  · have hr : (RatFunc.X - RatFunc.C q.1) * pvOmegaZero κ t q pHat 0 1 =
        algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X - Polynomial.C q.1) /
          algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X * (Polynomial.X - 1) ^ 2) := by
      rw [pvOmegaZero_zero_one_eq]
      simp only [map_sub, map_mul, map_pow, map_one, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      field_simp
    have hq_ne : (Polynomial.X * (Polynomial.X - 1) ^ 2 : ℂ[X]).eval q.1 ≠ 0 := by
      simp [hq0, hq1]
    have hev := ratFunc_eval_eq_div_of_ne_zero hr hq_ne
    change (ratFuncOneForm (pvOmegaZero κ t q pHat 0 1)).residue (q.1 : OnePoint ℂ) = 0
    rw [ratFuncOneForm_residue_coe_eq_eval hev.1, hev.2]
    simp
  · have hr : (RatFunc.X - RatFunc.C q.1) * pvOmegaZero κ t q pHat 1 0 =
        algebraMap ℂ[X] (RatFunc ℂ)
            ((-Polynomial.C κ.rhoV * Polynomial.X + Polynomial.C (hatK κ t q pHat)) *
              (Polynomial.X - Polynomial.C q.1) + Polynomial.C pHat) /
          algebraMap ℂ[X] (RatFunc ℂ) 1 := by
      simp only [pvOmegaZero_one_zero, map_one, div_one, map_add, map_sub, map_mul, map_neg,
        RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      field_simp
      ring
    have hq_ne : (1 : ℂ[X]).eval q.1 ≠ 0 := by norm_num
    have hev := ratFunc_eval_eq_div_of_ne_zero hr hq_ne
    change (ratFuncOneForm (pvOmegaZero κ t q pHat 1 0)).residue (q.1 : OnePoint ℂ) = pHat
    rw [ratFuncOneForm_residue_coe_eq_eval hev.1, hev.2]
    simp
  · have hr : (RatFunc.X - RatFunc.C q.1) * pvOmegaZero κ t q pHat 1 1 =
        algebraMap ℂ[X] (RatFunc ℂ)
            (((Polynomial.C (t : ℂ) - Polynomial.C κ.κ₁ * (Polynomial.X - 1)) * Polynomial.X -
              Polynomial.C κ.κ₀ * (Polynomial.X - 1) ^ 2) * (Polynomial.X - Polynomial.C q.1) -
              Polynomial.X * (Polynomial.X - 1) ^ 2) /
          algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X * (Polynomial.X - 1) ^ 2) := by
      simp only [pvOmegaZero_one_one, map_sub, map_mul, map_pow, map_one,
        RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      field_simp
    have hq_ne : (Polynomial.X * (Polynomial.X - 1) ^ 2 : ℂ[X]).eval q.1 ≠ 0 := by
      simp [hq0, hq1]
    have hev := ratFunc_eval_eq_div_of_ne_zero hr hq_ne
    change (ratFuncOneForm (pvOmegaZero κ t q pHat 1 1)).residue (q.1 : OnePoint ℂ) = -1
    rw [ratFuncOneForm_residue_coe_eq_eval hev.1, hev.2]
    simp [hq0, hq1]

theorem pvOmegaZero_res_infty (κ : SpectralData) (t : ℂˣ)
    (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    connResAt (connAtInfty (pvOmegaZero κ t q pHat)) ∞ =
      !![0, -1; κ.rhoV, κ.κ₀ + κ.κ₁ - 1] := by
  have hx0 : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  have hx1 : (RatFunc.X : RatFunc ℂ) - 1 ≠ 0 := ratFunc_X_sub_one_ne_zero
  have h1x : (1 : RatFunc ℂ) - RatFunc.X ≠ 0 := by
    intro h
    exact hx1 (by linear_combination -h)
  have h1qx : (1 : RatFunc ℂ) - RatFunc.C q.1 * RatFunc.X ≠ 0 := by
    have hpoly : (1 : RatFunc ℂ) - RatFunc.C q.1 * RatFunc.X =
        algebraMap ℂ[X] (RatFunc ℂ) (1 - Polynomial.C q.1 * Polynomial.X) := by simp
    rw [hpoly]
    exact RatFunc.algebraMap_ne_zero (fun h ↦ by
      have hev := congrArg (Polynomial.eval 0) h
      simp at hev)
  have h1xq : (1 : RatFunc ℂ) - RatFunc.X * RatFunc.C q.1 ≠ 0 := by
    rwa [mul_comm]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [connAtInfty_def, ratFuncOneForm_residue_infty_eq_eval]
  · have hr : RatFunc.X * (-(invInfEquiv (connAtInfty (pvOmegaZero κ t q pHat) 0 1)) *
        RatFunc.X⁻¹ ^ 2) =
        algebraMap ℂ[X] (RatFunc ℂ) (-1) /
          algebraMap ℂ[X] (RatFunc ℂ) ((1 - Polynomial.X) ^ 2) := by
      simp only [connAtInfty_def, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, pvOmegaZero_zero_one_eq, map_div₀, map_one,
        map_mul, map_pow, invInfEquiv_X, map_neg, map_sub, RatFunc.algebraMap_X]
      field_simp
    have hq_ne : ((1 - Polynomial.X) ^ 2 : ℂ[X]).eval 0 ≠ 0 := by norm_num
    have hev := ratFunc_eval_eq_div_of_ne_zero hr hq_ne
    change (ratFuncOneForm (connAtInfty (pvOmegaZero κ t q pHat) 0 1)).residue ∞ = -1
    rw [ratFuncOneForm_residue_infty_eq_eval hev.1, hev.2]
    norm_num
  · have hr : RatFunc.X * (-(invInfEquiv (connAtInfty (pvOmegaZero κ t q pHat) 1 0)) *
        RatFunc.X⁻¹ ^ 2) =
        algebraMap ℂ[X] (RatFunc ℂ)
            (Polynomial.C κ.rhoV * (1 - Polynomial.C q.1 * Polynomial.X) -
              Polynomial.C pHat * Polynomial.X ^ 2 -
              Polynomial.C (hatK κ t q pHat) * Polynomial.X *
                (1 - Polynomial.C q.1 * Polynomial.X)) /
          algebraMap ℂ[X] (RatFunc ℂ) (1 - Polynomial.C q.1 * Polynomial.X) := by
      simp only [connAtInfty_def, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, pvOmegaZero_one_zero, map_div₀, map_add,
        map_sub, map_mul, map_neg, map_pow, map_one, invInfEquiv_X, invInfEquiv_C,
        RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      field_simp
      ring
    have hq_ne : (1 - Polynomial.C q.1 * Polynomial.X : ℂ[X]).eval 0 ≠ 0 := by norm_num
    have hev := ratFunc_eval_eq_div_of_ne_zero hr hq_ne
    change (ratFuncOneForm (connAtInfty (pvOmegaZero κ t q pHat) 1 0)).residue ∞ = κ.rhoV
    rw [ratFuncOneForm_residue_infty_eq_eval hev.1, hev.2]
    simp
  · have hr : RatFunc.X * (-(invInfEquiv (connAtInfty (pvOmegaZero κ t q pHat) 1 1)) *
        RatFunc.X⁻¹ ^ 2) =
        algebraMap ℂ[X] (RatFunc ℂ)
            ((-Polynomial.C (t : ℂ) * Polynomial.X + Polynomial.C κ.κ₁ * (1 - Polynomial.X)) *
              (1 - Polynomial.C q.1 * Polynomial.X) +
              (Polynomial.C κ.κ₀ * (1 - Polynomial.C q.1 * Polynomial.X) + 1 -
                2 * (1 - Polynomial.C q.1 * Polynomial.X)) * (1 - Polynomial.X) ^ 2) /
          algebraMap ℂ[X] (RatFunc ℂ)
            ((1 - Polynomial.X) ^ 2 * (1 - Polynomial.C q.1 * Polynomial.X)) := by
      simp only [connAtInfty_def, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_one, Matrix.cons_val_fin_one, pvOmegaZero_one_one, map_add, map_sub,
        map_mul, map_div₀, map_neg, map_pow, map_one, map_ofNat, invInfEquiv_X, invInfEquiv_C,
        RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      field_simp
      ring
    have hq_ne : ((1 - Polynomial.X) ^ 2 *
        (1 - Polynomial.C q.1 * Polynomial.X) : ℂ[X]).eval 0 ≠ 0 := by norm_num
    have hev := ratFunc_eval_eq_div_of_ne_zero hr hq_ne
    change (ratFuncOneForm (connAtInfty (pvOmegaZero κ t q pHat) 1 1)).residue ∞ =
      κ.κ₀ + κ.κ₁ - 1
    rw [ratFuncOneForm_residue_infty_eq_eval hev.1, hev.2]
    simp
    ring

end Papers.arxiv_2511_04561
