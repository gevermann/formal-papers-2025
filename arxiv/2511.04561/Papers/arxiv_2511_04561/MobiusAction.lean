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

public import Papers.arxiv_2511_04561.ResidueCalculus
public import TauCeti.Geometry.Manifold.Instances.OnePoint.FirstJet

import Mathlib.Tactic.LinearCombination

/-!
# Möbius Action on PV Connections (`Lemma 3.1`)

Formalization of the `PGL₂(ℂ)` pullback action on rational connection matrices over `ℙ¹_ℂ` and
proof of Lemma 3.1 (`\label{tangent}`): under `f ∈ Aut(ℙ¹)`, simple-pole residual matrices at
`0, q, ∞` are preserved while the second-order coefficient matrix at `x = 1` transforms by the
tangent differential `Df(1) ∈ T_1 ℙ¹`, in Lean with standard axioms.

## Main declarations

- `mobiusPullback`, `mobiusPullback_def`, `pglPullback`, `pglPullback_def`
- `pglPullback_pvOmegaZero_res_zero`, `pglPullback_pvOmegaZero_res_q`,
  `pglPullback_pvOmegaZero_res_infty`, `pglPullback_pvOmegaZero_doublePole`
- `pglPullback_pvOmegaZero`, `mobiusPullback_pvOmegaZero`

## Source correspondence

- `main.tex` (`arXiv:2511.04561`):
  - Lemma 3.1 (`\label{tangent}`, lines 743–751): `pglPullback_pvOmegaZero`,
    `pglPullback_pvOmegaZero_doublePole`, `mobiusPullback_pvOmegaZero`.

## Formalization notes

None.
-/

public section

open Complex Filter Function Matrix OnePoint Polynomial Set Topology
open scoped ContDiff Manifold MatrixGroups

namespace Papers.arxiv_2511_04561

/-- Pullback of a rational connection matrix `Ω` along a `ℂ`-algebra automorphism `σ` of
`RatFunc ℂ`: `(σ^* Ω)(X) = Ω(σ X) · (σ X)'`. -/
noncomputable def mobiusPullback (σ : RatFunc ℂ ≃ₐ[ℂ] RatFunc ℂ)
    (Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) :=
  ratFuncDeriv (σ RatFunc.X) • Ω.map σ

theorem mobiusPullback_def (σ : RatFunc ℂ ≃ₐ[ℂ] RatFunc ℂ)
    (Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) :
    mobiusPullback σ Ω = ratFuncDeriv (σ RatFunc.X) • Ω.map σ := by rfl

/-- Action of `g ∈ PGL₂(ℂ)` on rational connection matrices via `RatFunc.pglEquivAlgEquiv g`
(corresponding to the Möbius coordinate change `X = g • x`, i.e., `x = g⁻¹ • X`). -/
noncomputable def pglPullback (g : PGL(2, ℂ))
    (Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) :=
  mobiusPullback (RatFunc.pglEquivAlgEquiv g) Ω

theorem pglPullback_def (g : PGL(2, ℂ)) (Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) :
    pglPullback g Ω = mobiusPullback (RatFunc.pglEquivAlgEquiv g) Ω := by rfl

private theorem val_mkOfDetNeZero (M : Matrix (Fin 2) (Fin 2) ℂ) (h : M.det ≠ 0) :
    ((Matrix.GeneralLinearGroup.mkOfDetNeZero M h : GL (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) = M := rfl

private theorem gl2_inv_eq_adj (A : GL (Fin 2) ℂ) :
    let a := (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0
    let b := (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1
    let c := (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0
    let d := (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1
    have hdet : a * d - b * c ≠ 0 := by
      rw [← Matrix.det_fin_two]; exact A.det_ne_zero
    (A⁻¹ : GL (Fin 2) ℂ) =
      Matrix.GeneralLinearGroup.mkOfDetNeZero
        ((a * d - b * c)⁻¹ • !![d, -b; -c, a])
        (by rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two_of]
            exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hdet))
              (fun h0 ↦ hdet (by linear_combination h0))) := by
  intro a b c d hdet
  refine (eq_inv_of_mul_eq_one_right (a := A) ?_).symm
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Units.val_mul, Units.val_one, Matrix.GeneralLinearGroup.val_mkOfDetNeZero,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
      Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, Fin.zero_eta, Fin.mk_one,
      Fin.reduceEq, not_false_eq_true, a, b, c, d]
  · dsimp only [a, b, c, d] at hdet; field_simp; ring
  · ring
  · ring
  · dsimp only [a, b, c, d] at hdet
    have hmul : (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 *
        (((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 -
          (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0)⁻¹ *
          -(A : Matrix (Fin 2) (Fin 2) ℂ) 0 1) +
        (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 *
        (((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 -
          (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0)⁻¹ *
          (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0) =
        ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 -
          (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0)⁻¹ *
        ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 -
          (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0) := by
      ring
    rw [hmul, inv_mul_cancel₀ hdet]

private theorem ratFuncOneForm_pglPullback_residue (g : PGL(2, ℂ)) (r : RatFunc ℂ)
    (x : OnePoint ℂ) :
    (ratFuncOneForm (ratFuncDeriv ((RatFunc.pglEquivAlgEquiv g) RatFunc.X) *
      (RatFunc.pglEquivAlgEquiv g) r)).residue x =
      (ratFuncOneForm r).residue (g⁻¹ • x) := by
  obtain ⟨A, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
  set σ := RatFunc.pglEquivAlgEquiv (Matrix.ProjGenLinGroup.mk A)
  set r' := ratFuncDeriv (σ RatFunc.X) * σ r
  have hmk_inv : (Matrix.ProjGenLinGroup.mk A)⁻¹ = Matrix.ProjGenLinGroup.mk A⁻¹ := rfl
  let φ : OnePoint ℂ → OnePoint ℂ := fun y ↦ (Matrix.ProjGenLinGroup.mk A)⁻¹ • y
  have hmd : ∀ y : OnePoint ℂ, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ y := fun y ↦
    (contMDiff_const_smul (I := 𝓘(ℂ)) (n := ω)
      (Matrix.ProjGenLinGroup.mk A)⁻¹).mdifferentiableAt (by simp)
  have hmult : TauCeti.RiemannSurface.localMultiplicity φ x = 1 :=
    (TauCeti.RiemannSurface.localMultiplicity_eq_one_iff (Eventually.of_forall hmd)).2
      ⟨Set.univ, Filter.univ_mem, fun _ _ _ _ h ↦ MulAction.injective _ h⟩
  have hpb := TauCeti.RiemannSurface.OneForm.residue_pullback
    (ratFuncOneForm_meromorphicAt r (φ x)) (Eventually.of_forall hmd)
  rw [hmult, Nat.cast_one, one_mul] at hpb
  rw [← hpb]
  refine TauCeti.RiemannSurface.OneForm.residue_congr ?_
  let S : Finset ℂ := r'.denom.roots.toFinset ∪
    {-(A⁻¹ : GL (Fin 2) ℂ) 1 1 / (A⁻¹ : GL (Fin 2) ℂ) 1 0} ∪
    r.denom.roots.toFinset.image (fun u ↦
      ((A : GL (Fin 2) ℂ) 0 0 * u + (A : GL (Fin 2) ℂ) 0 1) /
        ((A : GL (Fin 2) ℂ) 1 0 * u + (A : GL (Fin 2) ℂ) 1 1))
  have hfin : (insert (∞ : OnePoint ℂ) ((fun z : ℂ ↦ (z : OnePoint ℂ)) '' (S : Set ℂ)) \
      {x}).Finite :=
    ((Set.Finite.image _ S.finite_toSet).insert (∞ : OnePoint ℂ)).sdiff
  refine mem_nhdsWithin.mpr ⟨(insert (∞ : OnePoint ℂ)
      ((fun z : ℂ ↦ (z : OnePoint ℂ)) '' (S : Set ℂ)) \ {x})ᶜ,
    hfin.isClosed.isOpen_compl, fun h ↦ h.2 rfl, fun y hy ↦ ?_⟩
  have hy_ne_inf : y ≠ (∞ : OnePoint ℂ) := fun hinf ↦ hy.1 ⟨Or.inl hinf, hy.2⟩
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hy_ne_inf
  have hzS : z ∉ S := fun hz ↦ hy.1 ⟨Or.inr ⟨z, hz, rfl⟩, hy.2⟩
  have hrz : r'.denom.eval z ≠ 0 := fun h0 ↦ hzS (Finset.mem_union_left _
    (Finset.mem_union_left _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (RatFunc.denom_ne_zero r')).mpr h0))))
  have hden_mob : (A⁻¹ : GL (Fin 2) ℂ) 1 0 * z + (A⁻¹ : GL (Fin 2) ℂ) 1 1 ≠ 0 := by
    intro h0
    apply hzS
    refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton.mpr ?_))
    have hc0 : (A⁻¹ : GL (Fin 2) ℂ) 1 0 ≠ 0 := by
      intro hc
      rw [hc, zero_mul, zero_add] at h0
      have hdet := (A⁻¹ : GL (Fin 2) ℂ).det_ne_zero
      rw [Matrix.det_fin_two, hc, h0] at hdet
      simp at hdet
    field_simp
    linear_combination h0
  set w := ((A⁻¹ : GL (Fin 2) ℂ) 0 0 * z + (A⁻¹ : GL (Fin 2) ℂ) 0 1) /
    ((A⁻¹ : GL (Fin 2) ℂ) 1 0 * z + (A⁻¹ : GL (Fin 2) ℂ) 1 1)
  have hφz_eq : φ (z : OnePoint ℂ) = (w : OnePoint ℂ) := by
    simp only [φ, hmk_inv, OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite, hden_mob, ↓reduceIte, w]
  have hrw : r.denom.eval w ≠ 0 := by
    intro h0
    apply hzS
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w,
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (RatFunc.denom_ne_zero r)).mpr h0), ?_⟩)
    have hsmul : (Matrix.ProjGenLinGroup.mk A) • φ (z : OnePoint ℂ) = (z : OnePoint ℂ) :=
      smul_inv_smul _ _
    rw [hφz_eq, OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite] at hsmul
    split_ifs at hsmul with hcw
    · exact absurd hsmul (OnePoint.infty_ne_coe z)
    · exact OnePoint.coe_injective hsmul
  have he : (OnePoint.affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ) ∈
      IsManifold.maximalAtlas 𝓘(ℂ) 1 (OnePoint ℂ) := by
    simpa only [OnePoint.chartAt_coe] using
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) (z : OnePoint ℂ))
  have hcoeff1 : ((ratFuncOneForm r).pullback φ).coeff OnePoint.affineChart z =
      (ratFuncOneForm r').coeff OnePoint.affineChart z := by
    have hφz : φ (z : OnePoint ℂ) ∈ OnePoint.affineChart.source := by
      rw [hφz_eq]; simp
    conv_lhs => rw [← OnePoint.affineChart_coe z]
    rw [TauCeti.RiemannSurface.OneForm.coeff_pullback (ratFuncOneForm r) he he (by simp) hφz
      (hmd (z : OnePoint ℂ)), OnePoint.affineChart_coe]
    have hφ_eq : OnePoint.affineChart (φ (z : OnePoint ℂ)) = w := by
      rw [hφz_eq, OnePoint.affineChart_coe]
    have hderiv_φ : deriv ((OnePoint.affineChart ∘ φ) ∘ OnePoint.affineChart.symm) z =
        ((A⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det /
          ((A⁻¹ : GL (Fin 2) ℂ) 1 0 * z + (A⁻¹ : GL (Fin 2) ℂ) 1 1) ^ 2 := by
      have hcont : ContinuousAt (fun v : ℂ ↦
          (A⁻¹ : GL (Fin 2) ℂ) 1 0 * v + (A⁻¹ : GL (Fin 2) ℂ) 1 1) z := by fun_prop
      have hev_φ : ((OnePoint.affineChart ∘ φ) ∘ OnePoint.affineChart.symm) =ᶠ[𝓝 z]
          fun v : ℂ ↦ ((A⁻¹ : GL (Fin 2) ℂ) 0 0 * v + (A⁻¹ : GL (Fin 2) ℂ) 0 1) /
            ((A⁻¹ : GL (Fin 2) ℂ) 1 0 * v + (A⁻¹ : GL (Fin 2) ℂ) 1 1) := by
        filter_upwards [hcont.eventually_ne hden_mob] with v hv
        simp only [Function.comp_apply, OnePoint.affineChart_symm_apply, φ, hmk_inv,
          OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite, hv, ↓reduceIte, OnePoint.affineChart_coe]
      have hd : HasDerivAt (fun v : ℂ ↦
          ((A⁻¹ : GL (Fin 2) ℂ) 0 0 * v + (A⁻¹ : GL (Fin 2) ℂ) 0 1) /
            ((A⁻¹ : GL (Fin 2) ℂ) 1 0 * v + (A⁻¹ : GL (Fin 2) ℂ) 1 1))
          (((A⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det /
            ((A⁻¹ : GL (Fin 2) ℂ) 1 0 * z + (A⁻¹ : GL (Fin 2) ℂ) 1 1) ^ 2) z := by
        refine ((((hasDerivAt_id' z).const_mul _).add_const _).div
          (((hasDerivAt_id' z).const_mul _).add_const _) hden_mob).congr_deriv ?_
        rw [Matrix.det_fin_two]
        ring
      exact hev_φ.deriv_eq.trans hd.deriv
    have hdet_inv : ((A⁻¹ : GL (Fin 2) ℂ) 0 0 * (A⁻¹ : GL (Fin 2) ℂ) 1 1 -
        (A⁻¹ : GL (Fin 2) ℂ) 0 1 * (A⁻¹ : GL (Fin 2) ℂ) 1 0) ≠ 0 := by
      rw [← Matrix.det_fin_two]
      exact (A⁻¹ : GL (Fin 2) ℂ).det_ne_zero
    have hσ_eq_mob : σ = RatFunc.mobiusAutOf hdet_inv := by
      apply RatFunc.algEquiv_ext
      dsimp only [σ]
      rw [Matrix.GeneralLinearGroup.pglEquivAlgEquiv_mk,
        Matrix.GeneralLinearGroup.mobiusAutHom_apply_X,
        Matrix.GeneralLinearGroup.mobius_def, RatFunc.mobiusAutOf_X]
    have hsr : (σ r).denom.eval z ≠ 0 ∧ (σ r).eval (RingHom.id ℂ) z = r.eval (RingHom.id ℂ) w := by
      rw [hσ_eq_mob]
      exact ratFunc_eval_mobiusAutOf hdet_inv r hden_mob hrw
    have hdmob_eval : (ratFuncDeriv (σ RatFunc.X)).denom.eval z ≠ 0 ∧
        (ratFuncDeriv (σ RatFunc.X)).eval (RingHom.id ℂ) z =
          ((A⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det /
            ((A⁻¹ : GL (Fin 2) ℂ) 1 0 * z + (A⁻¹ : GL (Fin 2) ℂ) 1 1) ^ 2 := by
      have h1 : ratFuncDeriv (σ RatFunc.X) =
          algebraMap ℂ[X] (RatFunc ℂ)
              (Polynomial.C (((A⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det)) /
            algebraMap ℂ[X] (RatFunc ℂ)
              ((Polynomial.C ((A⁻¹ : GL (Fin 2) ℂ) 1 0) * Polynomial.X +
                Polynomial.C ((A⁻¹ : GL (Fin 2) ℂ) 1 1)) ^ 2) := by
        rw [hσ_eq_mob, RatFunc.mobiusAutOf_X, RatFunc.mobiusOf_def, ratFuncDeriv_mobiusOf,
          Matrix.det_fin_two]
        simp
      have hq : ((Polynomial.C ((A⁻¹ : GL (Fin 2) ℂ) 1 0) * Polynomial.X +
          Polynomial.C ((A⁻¹ : GL (Fin 2) ℂ) 1 1)) ^ 2).eval z ≠ 0 := by
        simpa using pow_ne_zero 2 hden_mob
      simpa using ratFunc_eval_eq_div_of_ne_zero h1 hq
    have hcoeff_lhs : ((ratFuncOneForm r).coeff OnePoint.affineChart w) =
        r.eval (RingHom.id ℂ) w := by
      rw [ratFuncOneForm_def, TauCeti.RiemannSurface.OneForm.coeff_smul,
        TauCeti.RiemannSurface.coeff_sphereCoordinateDifferential_affineChart, Pi.mul_apply,
        mul_one, Function.comp_apply, OnePoint.affineChart_symm_apply]
      have hcoe := TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv_apply_coe r hrw
      rw [TauCeti.RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe hcoe]
    have hcoeff_rhs : (ratFuncOneForm r').coeff OnePoint.affineChart z =
        r'.eval (RingHom.id ℂ) z := by
      rw [ratFuncOneForm_def, TauCeti.RiemannSurface.OneForm.coeff_smul,
        TauCeti.RiemannSurface.coeff_sphereCoordinateDifferential_affineChart, Pi.mul_apply,
        mul_one, Function.comp_apply, OnePoint.affineChart_symm_apply]
      have hcoe := TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv_apply_coe r' hrz
      rw [TauCeti.RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe hcoe]
    rw [hφ_eq, hcoeff_lhs, hderiv_φ, hcoeff_rhs]
    change r.eval (RingHom.id ℂ) w * _ =
      (ratFuncDeriv (σ RatFunc.X) * σ r).eval (RingHom.id ℂ) z
    rw [RatFunc.eval_mul (RingHom.id ℂ) z hdmob_eval.1 hsr.1, hdmob_eval.2, hsr.2, mul_comm]
  have hz_mem : (z : OnePoint ℂ) ∈ OnePoint.affineChart.source := by simp
  have hv : mfderiv 𝓘(ℂ) 𝓘(ℂ) OnePoint.affineChart.symm z
      ((NormedSpace.fromTangentSpace z).symm 1) ≠ 0 := by
    intro hv0
    have h1 := TauCeti.RiemannSurface.OneForm.mvfderiv_mfderiv_symm he
      (by simp : z ∈ OnePoint.affineChart.target)
    rw [hv0, map_zero] at h1
    exact one_ne_zero h1.symm
  refine TauCeti.RiemannSurface.covector_ext hv ?_
  have h1 := (TauCeti.RiemannSurface.OneForm.coeff_eq_iff
    ((ratFuncOneForm r).pullback φ) he hz_mem).1 rfl
  have h2 := (TauCeti.RiemannSurface.OneForm.coeff_eq_iff
    (ratFuncOneForm r') he hz_mem).1 rfl
  simp only [OnePoint.affineChart_coe] at h1 h2
  rw [← h1, ← h2, hcoeff1]

/-- **Lemma 3.1 (Residue preservation under Möbius action).** Under `g ∈ PGL₂(ℂ)` (acting via
`X = g • x`), the simple-pole residual matrices at `g • 0`, `g • q`, and `g • ∞` equal the
corresponding residual matrices of `pvOmegaZero` at `0`, `q`, and `∞`. -/
theorem pglPullback_pvOmegaZero_res_zero (g : PGL(2, ℂ)) (κ : SpectralData) (t : ℂˣ)
    (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    connResAt (pglPullback g (pvOmegaZero κ t q pHat)) (g • ((0 : ℂ) : OnePoint ℂ)) =
      !![0, 1; 0, -κ.κ₀] := by
  rw [← pvOmegaZero_res_zero κ t q pHat]
  ext i j
  simp only [connResAt_apply, pglPullback_def, mobiusPullback_def, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul]
  rw [ratFuncOneForm_pglPullback_residue, inv_smul_smul]

theorem pglPullback_pvOmegaZero_res_q (g : PGL(2, ℂ)) (κ : SpectralData) (t : ℂˣ)
    (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    connResAt (pglPullback g (pvOmegaZero κ t q pHat)) (g • (q.1 : OnePoint ℂ)) =
      !![0, 0; pHat, -1] := by
  rw [← pvOmegaZero_res_q κ t q pHat]
  ext i j
  simp only [connResAt_apply, pglPullback_def, mobiusPullback_def, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul]
  rw [ratFuncOneForm_pglPullback_residue, inv_smul_smul]

theorem pglPullback_pvOmegaZero_res_infty (g : PGL(2, ℂ)) (κ : SpectralData) (t : ℂˣ)
    (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    connResAt (pglPullback g (connAtInfty (pvOmegaZero κ t q pHat))) (g • (∞ : OnePoint ℂ)) =
      !![0, -1; κ.rhoV, κ.κ₀ + κ.κ₁ - 1] := by
  rw [← pvOmegaZero_res_infty κ t q pHat]
  ext i j
  simp only [connResAt_apply, pglPullback_def, mobiusPullback_def, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul]
  rw [ratFuncOneForm_pglPullback_residue, inv_smul_smul]

/-- **Lemma 3.1 (Double-pole tangent action under `PGL₂(ℂ)`).** For `g = [A] ∈ PGL₂(ℂ)` with
`g • 1 ≠ ∞` (i.e. `A 1 0 + A 1 1 ≠ 0`), the second-order coefficient matrix of
`pglPullback g (pvOmegaZero κ t q pHat)` at `a₁ = g • 1` is
`Df(1) • !![0, 1; 0, t] = ((a d - b c) / (c + d)²) • !![0, 1; 0, t]`. -/
theorem pglPullback_pvOmegaZero_doublePole (A : GL (Fin 2) ℂ)
    (hcd : (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 + (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0)
    (κ : SpectralData) (t : ℂˣ) (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    let a₁ : ℂ := ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 + (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1) /
      ((A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 + (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1)
    let df1 : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun x : OnePoint ℂ ↦ A • x) (1 : ℂ) (1 : ℂ)
    connDoublePoleAt (pglPullback (Matrix.ProjGenLinGroup.mk A) (pvOmegaZero κ t q pHat)) a₁ =
      df1 • !![0, 1; 0, (t : ℂ)] := by
  intro a₁ df1
  set a := (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  set b := (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1
  set c := (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0
  set d := (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1
  have ha₁_def : a₁ = (a + b) / (c + d) := rfl
  have hdet : a * d - b * c ≠ 0 := by
    rw [← Matrix.det_fin_two]
    exact A.det_ne_zero
  have hmf : df1 = (a * d - b * c) / (c + d) ^ 2 := by
    have h1 : A 1 0 * (1 : ℂ) + A 1 1 ≠ 0 := by simpa [c, d] using hcd
    dsimp only [df1]
    rw [OnePoint.mfderiv_smul_coe_apply A h1 (1 : ℂ), Matrix.det_fin_two]
    simp only [mul_one, a, b, c, d]
  rw [hmf]
  have hinvA := gl2_inv_eq_adj A
  dsimp only at hinvA
  have hmob_inv : Matrix.GeneralLinearGroup.mobius A⁻¹ =
      (RatFunc.C d * RatFunc.X - RatFunc.C b) / (-RatFunc.C c * RatFunc.X + RatFunc.C a) := by
    rw [Matrix.GeneralLinearGroup.mobius_def, hinvA]
    simp only [val_mkOfDetNeZero, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
      RatFunc.mobiusOf_def, map_mul, map_inv₀, map_neg]
    change ((RatFunc.C (a * d - b * c))⁻¹ * RatFunc.C d * RatFunc.X +
        (RatFunc.C (a * d - b * c))⁻¹ * -RatFunc.C b) /
        ((RatFunc.C (a * d - b * c))⁻¹ * -RatFunc.C c * RatFunc.X +
        (RatFunc.C (a * d - b * c))⁻¹ * RatFunc.C a) = _
    have hdet_rf : (RatFunc.C (a * d - b * c) : RatFunc ℂ) ≠ 0 := ratFunc_C_ne_zero hdet
    have hca_ne' : (-RatFunc.C c * RatFunc.X + RatFunc.C a : RatFunc ℂ) ≠ 0 := by
      intro h0
      have h0' :
          algebraMap ℂ[X] (RatFunc ℂ) (-Polynomial.C c * Polynomial.X + Polynomial.C a) = 0 := by
        simpa [RatFunc.algebraMap_C, RatFunc.algebraMap_X] using h0
      have hp0 : (-Polynomial.C c * Polynomial.X + Polynomial.C a : ℂ[X]) = 0 :=
        (IsFractionRing.injective ℂ[X] (RatFunc ℂ)).eq_iff.mp (h0'.trans (map_zero _).symm)
      have hc0 : c = 0 := by
        have := congrArg (fun p : ℂ[X] ↦ p.coeff 1) hp0
        simpa using this
      have ha0 : a = 0 := by
        have := congrArg (fun p : ℂ[X] ↦ p.coeff 0) hp0
        simpa using this
      exact hdet (by simp [ha0, hc0])
    have hnum_eq : (RatFunc.C (a * d - b * c))⁻¹ * RatFunc.C d * RatFunc.X +
        (RatFunc.C (a * d - b * c))⁻¹ * -RatFunc.C b =
        (RatFunc.C (a * d - b * c))⁻¹ * (RatFunc.C d * RatFunc.X - RatFunc.C b) := by ring
    have hden_eq : (RatFunc.C (a * d - b * c))⁻¹ * -RatFunc.C c * RatFunc.X +
        (RatFunc.C (a * d - b * c))⁻¹ * RatFunc.C a =
        (RatFunc.C (a * d - b * c))⁻¹ * (-RatFunc.C c * RatFunc.X + RatFunc.C a) := by ring
    rw [hnum_eq, hden_eq, mul_div_mul_left _ _ (inv_ne_zero hdet_rf)]
  set σ := RatFunc.pglEquivAlgEquiv (Matrix.ProjGenLinGroup.mk A)
  have hσ_def : RatFunc.pglEquivAlgEquiv (Matrix.ProjGenLinGroup.mk A) = σ := rfl
  have hσX : σ RatFunc.X =
      (RatFunc.C d * RatFunc.X - RatFunc.C b) / (-RatFunc.C c * RatFunc.X + RatFunc.C a) := by
    simpa [σ, Matrix.GeneralLinearGroup.pglEquivAlgEquiv_mk,
      Matrix.GeneralLinearGroup.mobiusAutHom_apply_X] using hmob_inv
  have hdσX : ratFuncDeriv (σ RatFunc.X) =
      RatFunc.C (a * d - b * c) / (-RatFunc.C c * RatFunc.X + RatFunc.C a) ^ 2 := by
    have hmob' : σ RatFunc.X =
        (RatFunc.C d * RatFunc.X + RatFunc.C (-b)) /
          (RatFunc.C (-c) * RatFunc.X + RatFunc.C a) := by
      rw [hσX]
      simp only [map_neg]
      ring
    rw [hmob', ratFuncDeriv_mobiusOf]
    simp only [map_neg, map_mul, map_sub]
    ring_nf
  have hpoly_ne : ∀ p : ℂ[X], p.eval a₁ ≠ 0 → algebraMap ℂ[X] (RatFunc ℂ) p ≠ 0 := by
    intro p hp h0
    have hp0 : p = 0 := (IsFractionRing.injective ℂ[X] (RatFunc ℂ)).eq_iff.mp
      (h0.trans (map_zero _).symm)
    rw [hp0, Polynomial.eval_zero] at hp
    exact hp rfl
  have hca_eval : (-Polynomial.C c * Polynomial.X + Polynomial.C a : ℂ[X]).eval a₁ ≠ 0 := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C,
      Polynomial.eval_X]
    intro h0
    have h1 : (-c * a₁ + a) * (c + d) = a * d - b * c := by
      rw [ha₁_def]
      field_simp
      ring
    rw [h0, zero_mul] at h1
    exact hdet h1.symm
  have hdx_eval : (Polynomial.C d * Polynomial.X - Polynomial.C b : ℂ[X]).eval a₁ ≠ 0 := by
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    intro h0
    have h1 : (d * a₁ - b) * (c + d) = a * d - b * c := by
      rw [ha₁_def]
      field_simp
      ring
    rw [h0, zero_mul] at h1
    exact hdet h1.symm
  have hqx_eval : ((Polynomial.C d + Polynomial.C (q.1 * c)) * Polynomial.X -
      Polynomial.C (b + q.1 * a) : ℂ[X]).eval a₁ ≠ 0 := by
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X]
    intro h0
    have h1 : ((d + q.1 * c) * a₁ - (b + q.1 * a)) * (c + d) =
        (1 - q.1) * (a * d - b * c) := by
      rw [ha₁_def]
      field_simp
      ring
    rw [h0, zero_mul] at h1
    exact mul_ne_zero (sub_ne_zero.mpr q.2.2.symm) hdet h1.symm
  have hca_ne : (-RatFunc.C c * RatFunc.X + RatFunc.C a : RatFunc ℂ) ≠ 0 := by
    simpa [RatFunc.algebraMap_C, RatFunc.algebraMap_X] using hpoly_ne _ hca_eval
  have hdx_ne_rf : (RatFunc.C d * RatFunc.X - RatFunc.C b : RatFunc ℂ) ≠ 0 := by
    simpa [RatFunc.algebraMap_C, RatFunc.algebraMap_X] using hpoly_ne _ hdx_eval
  have hqx_ne_rf : ((RatFunc.C d + RatFunc.C (q.1 * c)) * RatFunc.X -
      RatFunc.C (b + q.1 * a) : RatFunc ℂ) ≠ 0 := by
    simpa [RatFunc.algebraMap_C, RatFunc.algebraMap_X] using hpoly_ne _ hqx_eval
  have hcd_rf : (RatFunc.C (c + d) : RatFunc ℂ) ≠ 0 := ratFunc_C_ne_zero hcd
  have hσX_sub_one : σ RatFunc.X - 1 =
      RatFunc.C (c + d) * (RatFunc.X - RatFunc.C a₁) /
        (-RatFunc.C c * RatFunc.X + RatFunc.C a) := by
    rw [hσX]
    have ha₁_rf : RatFunc.C (c + d) * RatFunc.C a₁ = RatFunc.C (a + b) := by
      rw [← map_mul, ha₁_def, mul_div_cancel₀ _ hcd]
    rw [div_sub_one hca_ne]
    congr 1
    rw [mul_sub, ha₁_rf, map_add, map_add]
    ring
  have hσC : ∀ u : ℂ, σ (RatFunc.C u) = RatFunc.C u := fun u ↦ AlgEquiv.commutes σ u
  have hσX_sub_q_eq : σ RatFunc.X - RatFunc.C q.1 =
      ((RatFunc.C d + RatFunc.C (q.1 * c)) * RatFunc.X - RatFunc.C (b + q.1 * a)) /
        (-RatFunc.C c * RatFunc.X + RatFunc.C a) := by
    rw [hσX, div_sub' hca_ne]
    congr 1
    simp only [map_add, map_mul]
    ring
  have hxa₁ : (RatFunc.X - RatFunc.C a₁ : RatFunc ℂ) ≠ 0 := ratFunc_X_sub_C_ne_zero a₁
  have h_entry (i j : Fin 2) :
      connDoublePoleAt (pglPullback (Matrix.ProjGenLinGroup.mk A) (pvOmegaZero κ t q pHat)) a₁ i j =
        (ratFuncOneForm (((RatFunc.X - RatFunc.C a₁) •
          pglPullback (Matrix.ProjGenLinGroup.mk A) (pvOmegaZero κ t q pHat)) i j)).residue
          (a₁ : OnePoint ℂ) := by
    simp [connDoublePoleAt_def, connResAt_apply]
  set U : RatFunc ℂ := -RatFunc.C c * RatFunc.X + RatFunc.C a
  set V : RatFunc ℂ := RatFunc.C d * RatFunc.X - RatFunc.C b
  set W : RatFunc ℂ :=
    (RatFunc.C d + RatFunc.C (q.1 * c)) * RatFunc.X - RatFunc.C (b + q.1 * a)
  set Z : RatFunc ℂ := RatFunc.X - RatFunc.C a₁
  set CD : RatFunc ℂ := RatFunc.C (c + d)
  have hAm : ∀ p₁ p₂ : ℂ[X], algebraMap ℂ[X] (RatFunc ℂ) (p₁ * p₂) =
      algebraMap ℂ[X] (RatFunc ℂ) p₁ * algebraMap ℂ[X] (RatFunc ℂ) p₂ := fun _ _ ↦ map_mul _ _ _
  have hAa : ∀ p₁ p₂ : ℂ[X], algebraMap ℂ[X] (RatFunc ℂ) (p₁ + p₂) =
      algebraMap ℂ[X] (RatFunc ℂ) p₁ + algebraMap ℂ[X] (RatFunc ℂ) p₂ := fun _ _ ↦ map_add _ _ _
  have hAs : ∀ p₁ p₂ : ℂ[X], algebraMap ℂ[X] (RatFunc ℂ) (p₁ - p₂) =
      algebraMap ℂ[X] (RatFunc ℂ) p₁ - algebraMap ℂ[X] (RatFunc ℂ) p₂ := fun _ _ ↦ map_sub _ _ _
  have hAn : ∀ p₁ : ℂ[X], algebraMap ℂ[X] (RatFunc ℂ) (-p₁) =
      -algebraMap ℂ[X] (RatFunc ℂ) p₁ := fun _ ↦ map_neg _ _
  have hAp : ∀ (p₁ : ℂ[X]) (n : ℕ), algebraMap ℂ[X] (RatFunc ℂ) (p₁ ^ n) =
      (algebraMap ℂ[X] (RatFunc ℂ) p₁) ^ n := fun _ _ ↦ map_pow _ _ _
  ext i j
  fin_cases i <;> fin_cases j
  · simp [connDoublePoleAt_def, pglPullback_def, mobiusPullback_def,
      ratFuncOneForm_residue_coe_eq_eval]
  · have hr : (RatFunc.X - RatFunc.C a₁) *
        (((RatFunc.X - RatFunc.C a₁) •
          pglPullback (Matrix.ProjGenLinGroup.mk A) (pvOmegaZero κ t q pHat)) 0 1) =
        algebraMap ℂ[X] (RatFunc ℂ)
            (Polynomial.C (a * d - b * c) *
              (-Polynomial.C c * Polynomial.X + Polynomial.C a)) /
          algebraMap ℂ[X] (RatFunc ℂ)
            (Polynomial.C ((c + d) ^ 2) *
              (Polynomial.C d * Polynomial.X - Polynomial.C b)) := by
      simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, pglPullback_def,
        mobiusPullback_def, pvOmegaZero_zero_one_eq, hσ_def]
      conv_lhs =>
        simp only [map_div₀, map_one, map_mul, map_pow, map_sub]
        rw [hdσX, hσX_sub_one, hσX]
      simp only [hAm, hAa, hAs, hAn, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      rw [show RatFunc.C ((c + d) ^ 2) = CD ^ 2 by rw [map_pow]]
      change Z * (Z * (RatFunc.C (a * d - b * c) / U ^ 2 *
        (1 / (V / U * (CD * Z / U) ^ 2)))) =
        RatFunc.C (a * d - b * c) * U / (CD ^ 2 * V)
      field_simp [hca_ne, hdx_ne_rf, hcd_rf, hxa₁]
    have hq_ne : (Polynomial.C ((c + d) ^ 2) *
        (Polynomial.C d * Polynomial.X - Polynomial.C b) : ℂ[X]).eval a₁ ≠ 0 := by
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
      exact mul_ne_zero (pow_ne_zero 2 hcd) (by simpa using hdx_eval)
    have hev := ratFunc_eval_eq_div_of_ne_zero hr hq_ne
    change connDoublePoleAt (pglPullback (Matrix.ProjGenLinGroup.mk A) (pvOmegaZero κ t q pHat))
        a₁ 0 1 = (((a * d - b * c) / (c + d) ^ 2) • !![0, 1; 0, (t : ℂ)]) 0 1
    rw [h_entry 0 1, ratFuncOneForm_residue_coe_eq_eval hev.1, hev.2]
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, mul_one,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_neg,
      Polynomial.eval_C, Polynomial.eval_X]
    have hdx_ne : d * a₁ - b ≠ 0 := by simpa using hdx_eval
    have hca_eq_dx : -c * a₁ + a = d * a₁ - b := by
      apply mul_right_cancel₀ hcd
      rw [ha₁_def]; field_simp; ring
    rw [hca_eq_dx]
    field_simp
  · have hr : (RatFunc.X - RatFunc.C a₁) *
        (((RatFunc.X - RatFunc.C a₁) •
          pglPullback (Matrix.ProjGenLinGroup.mk A) (pvOmegaZero κ t q pHat)) 1 0) =
        algebraMap ℂ[X] (RatFunc ℂ)
            (Polynomial.C (a * d - b * c) * (Polynomial.X - Polynomial.C a₁) ^ 2 *
              ((-Polynomial.C κ.rhoV * (Polynomial.C d * Polynomial.X - Polynomial.C b) +
                Polynomial.C (hatK κ t q pHat) *
                  (-Polynomial.C c * Polynomial.X + Polynomial.C a)) *
                ((Polynomial.C d + Polynomial.C (q.1 * c)) * Polynomial.X -
                  Polynomial.C (b + q.1 * a)) +
               Polynomial.C pHat * (-Polynomial.C c * Polynomial.X + Polynomial.C a) ^ 2)) /
          algebraMap ℂ[X] (RatFunc ℂ)
            ((-Polynomial.C c * Polynomial.X + Polynomial.C a) ^ 3 *
              ((Polynomial.C d + Polynomial.C (q.1 * c)) * Polynomial.X -
                Polynomial.C (b + q.1 * a))) := by
      simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, pglPullback_def,
        mobiusPullback_def, pvOmegaZero_one_zero, hσ_def]
      conv_lhs =>
        simp only [map_add, map_sub, map_mul, map_div₀, map_neg, hσC]
        rw [hdσX, hσX_sub_q_eq, hσX]
      simp only [hAm, hAa, hAs, hAn, hAp, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      change Z * (Z * (RatFunc.C (a * d - b * c) / U ^ 2 *
        (-RatFunc.C κ.rhoV * (V / U) + RatFunc.C pHat / (W / U) +
          RatFunc.C (hatK κ t q pHat)))) =
        RatFunc.C (a * d - b * c) * Z ^ 2 *
          ((-RatFunc.C κ.rhoV * V + RatFunc.C (hatK κ t q pHat) * U) * W +
            RatFunc.C pHat * U ^ 2) / (U ^ 3 * W)
      field_simp [hca_ne, hqx_ne_rf]
      ring
    have hq_ne : ((-Polynomial.C c * Polynomial.X + Polynomial.C a) ^ 3 *
        ((Polynomial.C d + Polynomial.C (q.1 * c)) * Polynomial.X -
          Polynomial.C (b + q.1 * a)) : ℂ[X]).eval a₁ ≠ 0 := by
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X]
      exact mul_ne_zero (pow_ne_zero 3 (by simpa using hca_eval)) (by simpa using hqx_eval)
    have hev := ratFunc_eval_eq_div_of_ne_zero hr hq_ne
    change connDoublePoleAt (pglPullback (Matrix.ProjGenLinGroup.mk A) (pvOmegaZero κ t q pHat))
        a₁ 1 0 = (((a * d - b * c) / (c + d) ^ 2) • !![0, 1; 0, (t : ℂ)]) 1 0
    rw [h_entry 1 0, ratFuncOneForm_residue_coe_eq_eval hev.1, hev.2]
    simp
  · have hr : (RatFunc.X - RatFunc.C a₁) *
        (((RatFunc.X - RatFunc.C a₁) •
          pglPullback (Matrix.ProjGenLinGroup.mk A) (pvOmegaZero κ t q pHat)) 1 1) =
        algebraMap ℂ[X] (RatFunc ℂ)
            (Polynomial.C (a * d - b * c) *
              (Polynomial.C (t : ℂ) * (Polynomial.C d * Polynomial.X - Polynomial.C b) *
                ((Polynomial.C d + Polynomial.C (q.1 * c)) * Polynomial.X -
                  Polynomial.C (b + q.1 * a)) *
                (-Polynomial.C c * Polynomial.X + Polynomial.C a) -
               Polynomial.C κ.κ₁ * Polynomial.C (c + d) * (Polynomial.X - Polynomial.C a₁) *
                (Polynomial.C d * Polynomial.X - Polynomial.C b) *
                ((Polynomial.C d + Polynomial.C (q.1 * c)) * Polynomial.X -
                  Polynomial.C (b + q.1 * a)) -
               Polynomial.C ((c + d) ^ 2) * (Polynomial.X - Polynomial.C a₁) ^ 2 *
                 (Polynomial.C κ.κ₀ *
                    ((Polynomial.C d + Polynomial.C (q.1 * c)) * Polynomial.X -
                      Polynomial.C (b + q.1 * a)) +
                  (Polynomial.C d * Polynomial.X - Polynomial.C b)))) /
          algebraMap ℂ[X] (RatFunc ℂ)
            (Polynomial.C ((c + d) ^ 2) * (-Polynomial.C c * Polynomial.X + Polynomial.C a) *
              (Polynomial.C d * Polynomial.X - Polynomial.C b) *
              ((Polynomial.C d + Polynomial.C (q.1 * c)) * Polynomial.X -
                Polynomial.C (b + q.1 * a))) := by
      simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, pglPullback_def,
        mobiusPullback_def, pvOmegaZero_one_one, hσ_def]
      conv_lhs =>
        simp only [map_sub, map_div₀, map_one, map_pow, hσC]
        rw [hdσX, hσX_sub_one, hσX_sub_q_eq, hσX]
      simp only [hAm, hAa, hAs, hAn, hAp, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      rw [show RatFunc.C ((c + d) ^ 2) = CD ^ 2 by rw [map_pow]]
      change Z * (Z * (RatFunc.C (a * d - b * c) / U ^ 2 *
        (RatFunc.C (t : ℂ) / (CD * Z / U) ^ 2 - RatFunc.C κ.κ₁ / (CD * Z / U) -
          RatFunc.C κ.κ₀ / (V / U) - 1 / (W / U)))) =
        RatFunc.C (a * d - b * c) *
          (RatFunc.C (t : ℂ) * V * W * U - RatFunc.C κ.κ₁ * CD * Z * V * W -
            CD ^ 2 * Z ^ 2 * (RatFunc.C κ.κ₀ * W + V)) /
          (CD ^ 2 * U * V * W)
      field_simp [hca_ne, hdx_ne_rf, hqx_ne_rf, hcd_rf, hxa₁]
      ring
    have hq_ne : (Polynomial.C ((c + d) ^ 2) *
        (-Polynomial.C c * Polynomial.X + Polynomial.C a) *
        (Polynomial.C d * Polynomial.X - Polynomial.C b) *
        ((Polynomial.C d + Polynomial.C (q.1 * c)) * Polynomial.X -
          Polynomial.C (b + q.1 * a)) : ℂ[X]).eval a₁ ≠ 0 := by
      simp only [Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X]
      exact mul_ne_zero
        (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hcd) (by simpa using hca_eval))
          (by simpa using hdx_eval))
        (by simpa using hqx_eval)
    have hev := ratFunc_eval_eq_div_of_ne_zero hr hq_ne
    change connDoublePoleAt (pglPullback (Matrix.ProjGenLinGroup.mk A) (pvOmegaZero κ t q pHat))
        a₁ 1 1 = (((a * d - b * c) / (c + d) ^ 2) • !![0, 1; 0, (t : ℂ)]) 1 1
    rw [h_entry 1 1, ratFuncOneForm_residue_coe_eq_eval hev.1, hev.2]
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_neg,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, sub_self,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, sub_zero]
    have hdx_ne : d * a₁ - b ≠ 0 := by simpa using hdx_eval
    have hca_ne' : -c * a₁ + a ≠ 0 := by simpa using hca_eval
    have hqx_ne : (d + q.1 * c) * a₁ - (b + q.1 * a) ≠ 0 := by simpa using hqx_eval
    have hden_ne : (c + d) ^ 2 * (-c * a₁ + a) * (d * a₁ - b) *
        ((d + q.1 * c) * a₁ - (b + q.1 * a)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hcd) hca_ne') hdx_ne) hqx_ne
    rw [div_mul_eq_mul_div, div_eq_div_iff hden_ne (pow_ne_zero 2 hcd)]
    ring

/-- **Lemma 3.1 (Combined statement for `PGL₂(ℂ)` action on PV normal form).** -/
theorem pglPullback_pvOmegaZero (A : GL (Fin 2) ℂ)
    (hcd : (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 + (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0)
    (κ : SpectralData) (t : ℂˣ) (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    let g := Matrix.ProjGenLinGroup.mk A
    let a₁ : ℂ := ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 + (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1) /
      ((A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 + (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1)
    let df1 : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun x : OnePoint ℂ ↦ A • x) (1 : ℂ) (1 : ℂ)
    connResAt (pglPullback g (pvOmegaZero κ t q pHat)) (g • ((0 : ℂ) : OnePoint ℂ)) =
        !![0, 1; 0, -κ.κ₀] ∧
      connResAt (pglPullback g (pvOmegaZero κ t q pHat)) (g • (q.1 : OnePoint ℂ)) =
        !![0, 0; pHat, -1] ∧
      connResAt (pglPullback g (connAtInfty (pvOmegaZero κ t q pHat))) (g • (∞ : OnePoint ℂ)) =
        !![0, -1; κ.rhoV, κ.κ₀ + κ.κ₁ - 1] ∧
      connDoublePoleAt (pglPullback g (pvOmegaZero κ t q pHat)) a₁ =
        df1 • !![0, 1; 0, (t : ℂ)] :=
  ⟨pglPullback_pvOmegaZero_res_zero _ κ t q pHat,
   pglPullback_pvOmegaZero_res_q _ κ t q pHat,
   pglPullback_pvOmegaZero_res_infty _ κ t q pHat,
   pglPullback_pvOmegaZero_doublePole A hcd κ t q pHat⟩

/-- **Lemma 3.1 (Direct Möbius substitution `x = (a X + b) / (c X + d)`).** Under
`σ = RatFunc.mobiusAutOf hdet`, poles move to `f⁻¹(0), f⁻¹(1), f⁻¹(∞), f⁻¹(q)`, simple-pole
residual matrices are preserved, and when `f(1) = 1` (`a + b = c + d`, which together with
`a d - b c ≠ 0` forces `c + d ≠ 0`) the second-order matrix at `X = 1` scales by
`(c + d)² / (a d - b c) = (f'(1))⁻¹`. -/
theorem mobiusPullback_pvOmegaZero {a b c d : ℂ} (hdet : a * d - b * c ≠ 0)
    (h1 : a + b = c + d)
    (κ : SpectralData) (t : ℂˣ) (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    let σ := RatFunc.mobiusAutOf hdet
    let A : GL (Fin 2) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, b; c, d]
      (by simpa [Matrix.det_fin_two_of] using hdet)
    let g := Matrix.ProjGenLinGroup.mk A⁻¹
    connResAt (mobiusPullback σ (pvOmegaZero κ t q pHat)) (g • ((0 : ℂ) : OnePoint ℂ)) =
        !![0, 1; 0, -κ.κ₀] ∧
      connResAt (mobiusPullback σ (pvOmegaZero κ t q pHat)) (g • (q.1 : OnePoint ℂ)) =
        !![0, 0; pHat, -1] ∧
      connResAt (mobiusPullback σ (connAtInfty (pvOmegaZero κ t q pHat))) (g • (∞ : OnePoint ℂ)) =
        !![0, -1; κ.rhoV, κ.κ₀ + κ.κ₁ - 1] ∧
      connDoublePoleAt (mobiusPullback σ (pvOmegaZero κ t q pHat)) 1 =
        ((c + d) ^ 2 / (a * d - b * c)) • !![0, 1; 0, (t : ℂ)] := by
  intro σ A g
  have hσ_eq : σ = RatFunc.pglEquivAlgEquiv g := by
    apply RatFunc.algEquiv_ext
    simp only [σ, g, Matrix.GeneralLinearGroup.pglEquivAlgEquiv_mk,
      Matrix.GeneralLinearGroup.mobiusAutHom_apply_X, inv_inv, Matrix.GeneralLinearGroup.mobius_def,
      A, val_mkOfDetNeZero, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, RatFunc.mobiusAutOf_X]
  have hpb_eq : ∀ M, mobiusPullback σ M = pglPullback g M := fun M ↦ by
    rw [pglPullback_def, hσ_eq]
  have hinvA : (A⁻¹ : GL (Fin 2) ℂ) =
      Matrix.GeneralLinearGroup.mkOfDetNeZero
        ((a * d - b * c)⁻¹ • !![d, -b; -c, a])
        (by rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two_of]
            exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hdet))
              (fun h0 ↦ hdet (by linear_combination h0))) := by
    simpa [A, val_mkOfDetNeZero] using gl2_inv_eq_adj A
  have hkey : (a - c) * (c + d) = a * d - b * c := by linear_combination c * h1
  have hac : a - c ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hkey
    exact hdet hkey.symm
  have hcd_inv_eq : ((A⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 +
      ((A⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = (a - c) / (a * d - b * c) := by
    rw [hinvA]
    simp only [val_mkOfDetNeZero, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
    ring
  have hcd_inv : ((A⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 +
      ((A⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0 := by
    rw [hcd_inv_eq]
    exact div_ne_zero hac hdet
  have ha₁_eq : (((A⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 +
      ((A⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 1) /
      (((A⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 +
        ((A⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 1) = 1 := by
    rw [hcd_inv_eq, hinvA]
    simp only [val_mkOfDetNeZero, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
    have hnum : (a * d - b * c)⁻¹ * d + (a * d - b * c)⁻¹ * -b = (d - b) / (a * d - b * c) := by
      ring
    rw [hnum, div_div_div_cancel_right₀ hdet, div_eq_one_iff_eq hac]
    linear_combination -h1
  have hdp := pglPullback_pvOmegaZero_doublePole A⁻¹ hcd_inv κ t q pHat
  dsimp only at hdp
  rw [ha₁_eq] at hdp
  let df1 : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun x : OnePoint ℂ ↦ A⁻¹ • x) (1 : ℂ) (1 : ℂ)
  have hmf_inv : df1 = (c + d) ^ 2 / (a * d - b * c) := by
    have h1' : (A⁻¹ : GL (Fin 2) ℂ) 1 0 * (1 : ℂ) + (A⁻¹ : GL (Fin 2) ℂ) 1 1 ≠ 0 := by
      simpa using hcd_inv
    dsimp only [df1]
    rw [OnePoint.mfderiv_smul_coe_apply A⁻¹ h1' (1 : ℂ)]
    have hden_eq : (A⁻¹ : GL (Fin 2) ℂ) 1 0 * (1 : ℂ) + (A⁻¹ : GL (Fin 2) ℂ) 1 1 =
        (a - c) / (a * d - b * c) := by simpa using hcd_inv_eq
    have hdet_eq : ((A⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det = (a * d - b * c)⁻¹ := by
      rw [Matrix.det_fin_two, hinvA]
      simp only [val_mkOfDetNeZero, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
      field_simp
    rw [hden_eq, hdet_eq]
    field_simp
    rw [← hkey]
    ring
  have hdp' : connDoublePoleAt (pglPullback g (pvOmegaZero κ t q pHat)) 1 =
      ((c + d) ^ 2 / (a * d - b * c)) • !![0, 1; 0, (t : ℂ)] := by
    change connDoublePoleAt (pglPullback g (pvOmegaZero κ t q pHat)) 1 =
      df1 • !![0, 1; 0, (t : ℂ)] at hdp
    rw [hdp, hmf_inv]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hpb_eq]
    exact pglPullback_pvOmegaZero_res_zero g κ t q pHat
  · rw [hpb_eq]
    exact pglPullback_pvOmegaZero_res_q g κ t q pHat
  · rw [hpb_eq]
    exact pglPullback_pvOmegaZero_res_infty g κ t q pHat
  · rw [hpb_eq]
    exact hdp'

end Papers.arxiv_2511_04561
