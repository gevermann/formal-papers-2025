module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ho Yun Jung, Ja Kyung Koo, Dong Hwa Shin,
   "Inverse limits of CM points on certain Shimura varieties", arXiv:2505.09163,
   https://arxiv.org/abs/2505.09163, DOI: https://doi.org/10.1016/j.exmath.2026.125754. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_09163/README.md.
-/

public import PaperLib.NumberTheory.QuadraticOrder.ConductorLattice.Discriminant
public import Papers.arxiv_2505_09163.FormClassGroups
public import Papers.arxiv_2505_09163.FormPointBijection

import Mathlib.Algebra.Group.TransferInstance
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Discriminant
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace

/-!
# Inverse Limits of CM Points as Galois Groups and Global CM Decompositions

This module proves Theorem A / Theorem 4.2 and Corollary 4.3
of Ho Yun Jung, Ja Kyung Koo, and Dong Hwa Shin, *Inverse limits of CM points on certain Shimura
varieties* (`arXiv:2505.09163`), together with non-vacuity and nontriviality witnesses at
`D = -7`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2505_09163.cmTildeH1EquivProjLimCM`,
  `Papers.arxiv_2505_09163.cmTildeH1EquivGalMaxAbelianRat`,
  `Papers.arxiv_2505_09163.cmTildeH1Group`,
  `Papers.arxiv_2505_09163.cmTildeH1MulEquivGalMaxAbelianRat`,
  `Papers.arxiv_2505_09163.cmTildeH1MulEquivProjLimForm`: Theorem A(i) / Theorem 4.2(i)
  realizing `CM(D, H̃₁±)` as a group isomorphic to `Gal(K^{ab} / ℚ)` and to the projective limit
  of levelwise signed form class groups `Q(D, N)± / ~_{Γ₁(N)}`.
* `Papers.arxiv_2505_09163.cmTildeHEquivProjLimCM`,
  `Papers.arxiv_2505_09163.cmTildeHEquivGalRadInftyRat`,
  `Papers.arxiv_2505_09163.cmTildeHGroup`,
  `Papers.arxiv_2505_09163.cmTildeHMulEquivGalRadInftyRat`,
  `Papers.arxiv_2505_09163.cmTildeHMulEquivProjLimForm`: Theorem A(ii) / Theorem 4.2(ii)
  realizing `CM(D, H̃±)` as a group isomorphic to `Gal(K^{ab}(t^{1/∞}) / ℚ(t))` and to the
  projective limit of `Q(D, N)± / ~_{Γ(N)}`.
* `Papers.arxiv_2505_09163.forgetCMTildeHPM`,
  `Papers.arxiv_2505_09163.forgetCMTildeHPMHom`,
  `Papers.arxiv_2505_09163.cmTildeHQuotientEquivCMTildeH1`: Theorem 4.2(ii) forgetful quotient
  identification `CM(D, H̃±) ⧸ Gal(K^{ab}(t^{1/∞}) / K^{ab}(t)) ≃* CM(D, H̃₁±)`.
* `Papers.arxiv_2505_09163.ImagQuadSubfield`,
  `Papers.arxiv_2505_09163.negDiscrEquivImagQuadProd`,
  `Papers.arxiv_2505_09163.cm1PMEquivSigmaGal`, `Papers.arxiv_2505_09163.cm1PM_decomp`,
  `Papers.arxiv_2505_09163.cmPMEquivSigmaGal`, `Papers.arxiv_2505_09163.cmPM_decomp`:
  Corollary 4.3 decompositions of `CM₁±` and `CM±` indexed by imaginary quadratic subfields
  `K ⊂ ℂ` and conductors `ℓ ∈ ℕ+`.
* `Papers.arxiv_2505_09163.cmTildeH1PM_negSeven_nontrivial`,
  `Papers.arxiv_2505_09163.cmTildeHPM_negSeven_nontrivial`,
  `Papers.arxiv_2505_09163.cm1PM_cmPM_nontrivial`: intended-domain non-vacuity and
  nontriviality witnesses for `D = -7`.

## Source correspondence

* `CM-points_0514_.tex`, lines 203–230, 558–660
  (`arXiv:2505.09163`): Theorem A, Theorem 4.2, and
  Corollary 4.3.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2505_09163

open Complex IntermediateField Matrix.SpecialLinearGroup CongruenceSubgroup NumberField TauCeti
open scoped NumberField

/-! ### Theorem A(i) / Theorem 4.2(i): `CM(D, H̃₁±) ≃* Gal(K^{ab} / ℚ)` -/

section Theorem42i

/-- Equivalence identifying `CM(D, H̃₁±) ⊆ H̃₁±` with the projective limit of the levelwise
CM subsets `CM(D, Y₁(N)±)`. -/
def cmTildeH1EquivProjLimCM (D : ℤ) :
    ↥(cmTildeH1PM D) ≃
      ProjLim (fun N : DivPoset ↦ ↥(cmShimuraY1PM D N.val)) (fun _ _ h ↦ coverCMY1PM h) where
  toFun x :=
    ⟨fun N ↦ ⟨x.1.coord N, (mem_cmTildeH1PM_iff).mp x.2 N⟩,
      fun _ _ h ↦ Subtype.ext (by rw [coe_coverCMY1PM, x.1.compat h])⟩
  invFun y :=
    ⟨⟨fun N ↦ (y.coord N).1, fun _ _ h ↦ by
        have hc := congrArg Subtype.val (y.compat h)
        simpa [coe_coverCMY1PM] using hc⟩,
      (mem_cmTildeH1PM_iff).mpr fun N ↦ (y.coord N).2⟩
  left_inv x := Subtype.ext (by ext N; rfl)
  right_inv y := by ext N; rfl

@[simp]
theorem coe_cmTildeH1EquivProjLimCM_coord (D : ℤ) (x : ↥(cmTildeH1PM D)) (N : DivPoset) :
    ((cmTildeH1EquivProjLimCM D x).coord N : ShimuraCurveY1PM N.val) = x.1.coord N := (rfl)

@[simp]
theorem cmTildeH1EquivProjLimCM_symm_coord (D : ℤ)
    (y : ProjLim (fun N : DivPoset ↦ ↥(cmShimuraY1PM D N.val)) (fun _ _ h ↦ coverCMY1PM h))
    (N : DivPoset) :
    ((cmTildeH1EquivProjLimCM D).symm y).1.coord N = (y.coord N).1 := (rfl)

private abbrev orderRaySeq (D : ℤ) (hD : IsNegDiscr D) : DivPoset → IntermediateField ℚ ℂ :=
  fun N ↦ orderRayClassField D hD N.val

private theorem orderRaySeq_mono (D : ℤ) (hD : IsNegDiscr D) : Monotone (orderRaySeq D hD) :=
  fun _ _ h ↦ orderRayClassField_mono_level D hD (DivPoset.le_iff.mp h)

private theorem normal_orderRaySeq (D : ℤ) (hD : IsNegDiscr D) (N : DivPoset) :
    Normal ℚ ↥(orderRaySeq D hD N) :=
  (isGalois_orderRayClassField_over_rat D hD N.val).to_normal

private theorem galOrderRayLevelRestrict_eq_galRestrictHom (D : ℤ) (hD : IsNegDiscr D)
    {N M : DivPoset} (h : N ≤ M) (σ : Gal(↥(orderRaySeq D hD M)/ℚ)) :
    let _ := normal_orderRaySeq D hD
    galOrderRayLevelRestrict D hD (DivPoset.le_iff.mp h) σ =
      galRestrictHom (orderRaySeq D hD) (orderRaySeq_mono D hD) h σ := by
  let _ := normal_orderRaySeq D hD
  ext x
  have h1 := galOrderRayLevelRestrict_commutes D hD (DivPoset.le_iff.mp h) σ x
  have h2 := coe_galRestrictHom_apply (orderRaySeq D hD) (orderRaySeq_mono D hD) h σ x
  exact (congrArg (fun u : ↥(orderRaySeq D hD M) ↦ (u : ℂ)) h1).trans h2.symm

private def projLimFormY1EquivGalMaxAbelianRat (D : ℤ) (hD : IsNegDiscr D) :
    let _ := fun N : DivPoset ↦ signedFormClassY1Group D hD N.val
    ProjLim (fun N : DivPoset ↦ SignedFormClassQuot D N.val (Gamma1 N.val))
        (fun _ _ h ↦ signedFormClassY1LevelHom D hD h) ≃*
      Gal(↥(imagQuadMaxAbelian D)/ℚ) :=
  let _ := fun N : DivPoset ↦ signedFormClassY1Group D hD N.val
  let _ := normal_orderRaySeq D hD
  let e1 : ProjLim (fun N : DivPoset ↦ SignedFormClassQuot D N.val (Gamma1 N.val))
        (fun _ _ h ↦ signedFormClassY1LevelHom D hD h) ≃*
      ProjLim (fun N : DivPoset ↦ Gal(↥(orderRaySeq D hD N)/ℚ))
        (fun _ _ h ↦ galRestrictHom (orderRaySeq D hD) (orderRaySeq_mono D hD) h) :=
    ProjLim.mulEquivOfLevelMulEquiv (fun N ↦ signedFormClassY1MulEquivGalOverRat D hD N.val)
      fun _ _ h x ↦ by
        rw [signedFormClassY1MulEquivGalOverRat_apply, signedFormClassY1LevelHom_apply,
          signedFormClassY1MulEquivGalOverRat_apply,
          ← galOrderRayLevelRestrict_eq_galRestrictHom D hD h,
          galOrderRayLevelRestrict_signedFormClassY1EquivGalOverRat D hD (DivPoset.le_iff.mp h)]
  let e2 : ProjLim (fun N : DivPoset ↦ Gal(↥(orderRaySeq D hD N)/ℚ))
        (fun _ _ h ↦ galRestrictHom (orderRaySeq D hD) (orderRaySeq_mono D hD) h) ≃*
      Gal(↥(⨆ N : DivPoset, orderRaySeq D hD N)/ℚ) :=
    (galISupEquivProjLim (orderRaySeq D hD) (orderRaySeq_mono D hD)).symm
  let e3 : Gal(↥(⨆ N : DivPoset, orderRaySeq D hD N)/ℚ) ≃*
      Gal(↥(imagQuadMaxAbelian D)/ℚ) :=
    AlgEquiv.autCongr (IntermediateField.equivOfEq (iSup_orderRayClassField_eq_maximalAbelian D hD))
  (e1.trans e2).trans e3

private theorem coe_projLimFormY1EquivGalMaxAbelianRat_of_mem (D : ℤ) (hD : IsNegDiscr D)
    (g : let _ := fun N : DivPoset ↦ signedFormClassY1Group D hD N.val
      ProjLim (fun N : DivPoset ↦ SignedFormClassQuot D N.val (Gamma1 N.val))
        (fun _ _ h ↦ signedFormClassY1LevelHom D hD h))
    {N : DivPoset} {z : ↥(imagQuadMaxAbelian D)} (hzN : (z : ℂ) ∈ orderRayClassField D hD N.val) :
    (projLimFormY1EquivGalMaxAbelianRat D hD g z : ℂ) =
      (signedFormClassY1EquivGalOverRat D hD N.val (g.coord N) ⟨z.1, hzN⟩ : ℂ) := by
  let _ := fun N : DivPoset ↦ signedFormClassY1Group D hD N.val
  let _ := normal_orderRaySeq D hD
  let eEq := IntermediateField.equivOfEq (iSup_orderRayClassField_eq_maximalAbelian D hD)
  change (AlgEquiv.autCongr eEq _ z : ℂ) = _
  rw [AlgEquiv.autCongr_apply, AlgEquiv.trans_apply, AlgEquiv.trans_apply]
  change ((galISupEquivProjLim (orderRaySeq D hD) (orderRaySeq_mono D hD)).symm _
    (eEq.symm z) : ℂ) = _
  have hz' : ((eEq.symm z : ↥(⨆ M : DivPoset, orderRaySeq D hD M)) : ℂ) ∈ orderRaySeq D hD N :=
    hzN
  rw [galISupEquivProjLim_symm_apply_of_mem (orderRaySeq D hD) (orderRaySeq_mono D hD) _ hz']
  change ((ProjLim.mulEquivOfLevelMulEquiv
      (fun M ↦ signedFormClassY1MulEquivGalOverRat D hD M.val) _ g).coord N ⟨z.1, hzN⟩ : ℂ) = _
  rw [ProjLim.mulEquivOfLevelMulEquiv_coord, signedFormClassY1MulEquivGalOverRat_apply]

private theorem signedFormClassY1LevelMap_eq_levelHom (D : ℤ) (hD : IsNegDiscr D)
    {N M : DivPoset} (h : N ≤ M) (x : SignedFormClassQuot D M.val (Gamma1 M.val)) :
    signedFormClassY1LevelMap h x =
      (let _ := signedFormClassY1Group D hD M.val; let _ := signedFormClassY1Group D hD N.val;
        signedFormClassY1LevelHom D hD h x) := by
  obtain ⟨Q, rfl⟩ := signedFormClassMk_surjective (Gamma1 M.val) x
  rw [signedFormClassY1LevelHom_apply, signedFormClassY1LevelMap_mk, signedFormClassLevelMap_mk]

/-- Theorem A(i) / Theorem 4.2(i): canonical bijection
`CM(D, H̃₁±) ≃ Gal(K^{ab} / ℚ)`. -/
def cmTildeH1EquivGalMaxAbelianRat (D : ℤ) (hD : IsNegDiscr D) :
    ↥(cmTildeH1PM D) ≃ Gal(↥(imagQuadMaxAbelian D)/ℚ) :=
  let _ := fun N : DivPoset ↦ signedFormClassY1Group D hD N.val
  let eForm : ProjLim (fun N : DivPoset ↦ ↥(cmShimuraY1PM D N.val)) (fun _ _ h ↦ coverCMY1PM h) ≃
      ProjLim (fun N : DivPoset ↦ SignedFormClassQuot D N.val (Gamma1 N.val))
        (fun _ _ h ↦ signedFormClassY1LevelHom D hD h) :=
    ProjLim.equivOfLevelEquiv (fun _ : DivPoset ↦ (signedFormY1EquivCMY1 hD).symm)
      fun _ _ h y ↦
        (signedFormY1EquivCMY1_symm_coverCMY1PM hD h y).symm.trans
          (signedFormClassY1LevelMap_eq_levelHom D hD h _)
  (cmTildeH1EquivProjLimCM D).trans (eForm.trans (projLimFormY1EquivGalMaxAbelianRat D hD).toEquiv)

/-- Group structure on `CM(D, H̃₁±)` transported from `Gal(K^{ab} / ℚ)` (Theorem 4.2(i)). -/
@[instance_reducible]
def cmTildeH1Group (D : ℤ) (hD : IsNegDiscr D) : Group ↥(cmTildeH1PM D) :=
  (cmTildeH1EquivGalMaxAbelianRat D hD).group

/-- Group isomorphism `CM(D, H̃₁±) ≃* Gal(K^{ab} / ℚ)` (Theorem A(i) / Theorem 4.2(i)). -/
def cmTildeH1MulEquivGalMaxAbelianRat (D : ℤ) (hD : IsNegDiscr D) :
    let _ := cmTildeH1Group D hD
    ↥(cmTildeH1PM D) ≃* Gal(↥(imagQuadMaxAbelian D)/ℚ) :=
  let _ := cmTildeH1Group D hD
  { cmTildeH1EquivGalMaxAbelianRat D hD with
    map_mul' := fun x y ↦ by
      change cmTildeH1EquivGalMaxAbelianRat D hD
          ((cmTildeH1EquivGalMaxAbelianRat D hD).symm
            (cmTildeH1EquivGalMaxAbelianRat D hD x *
              cmTildeH1EquivGalMaxAbelianRat D hD y)) =
        cmTildeH1EquivGalMaxAbelianRat D hD x * cmTildeH1EquivGalMaxAbelianRat D hD y
      exact (cmTildeH1EquivGalMaxAbelianRat D hD).apply_symm_apply _ }

@[simp]
theorem cmTildeH1MulEquivGalMaxAbelianRat_apply (D : ℤ) (hD : IsNegDiscr D)
    (x : ↥(cmTildeH1PM D)) :
    (let _ := cmTildeH1Group D hD; cmTildeH1MulEquivGalMaxAbelianRat D hD x) =
      cmTildeH1EquivGalMaxAbelianRat D hD x := (rfl)

@[simp]
theorem cmTildeH1MulEquivGalMaxAbelianRat_symm_apply (D : ℤ) (hD : IsNegDiscr D)
    (σ : Gal(↥(imagQuadMaxAbelian D)/ℚ)) :
    (let _ := cmTildeH1Group D hD; (cmTildeH1MulEquivGalMaxAbelianRat D hD).symm σ) =
      (cmTildeH1EquivGalMaxAbelianRat D hD).symm σ := (rfl)

/-- Group isomorphism identifying `CM(D, H̃₁±)` with the projective limit of the levelwise form
class groups `Q(D, N)± / ~_{Γ₁(N)}`. -/
def cmTildeH1MulEquivProjLimForm (D : ℤ) (hD : IsNegDiscr D) :
    let _ := cmTildeH1Group D hD
    let _ := fun N : DivPoset ↦ signedFormClassY1Group D hD N.val
    ↥(cmTildeH1PM D) ≃*
      ProjLim (fun N : DivPoset ↦ SignedFormClassQuot D N.val (Gamma1 N.val))
        (fun _ _ h ↦ signedFormClassY1LevelHom D hD h) :=
  let _ := cmTildeH1Group D hD
  let _ := fun N : DivPoset ↦ signedFormClassY1Group D hD N.val
  (cmTildeH1MulEquivGalMaxAbelianRat D hD).trans (projLimFormY1EquivGalMaxAbelianRat D hD).symm

theorem cmTildeH1MulEquivProjLimForm_coord (D : ℤ) (hD : IsNegDiscr D) (x : ↥(cmTildeH1PM D))
    (N : DivPoset) :
    (let _ := cmTildeH1Group D hD
     let _ := fun M : DivPoset ↦ signedFormClassY1Group D hD M.val
     (cmTildeH1MulEquivProjLimForm D hD x).coord N) =
      (signedFormY1EquivCMY1 hD).symm ⟨x.1.coord N, (mem_cmTildeH1PM_iff).mp x.2 N⟩ := by
  let _ := cmTildeH1Group D hD
  let _ := fun M : DivPoset ↦ signedFormClassY1Group D hD M.val
  change ((projLimFormY1EquivGalMaxAbelianRat D hD).symm
    (projLimFormY1EquivGalMaxAbelianRat D hD _)).coord N = _
  rw [(projLimFormY1EquivGalMaxAbelianRat D hD).symm_apply_apply, ProjLim.equivOfLevelEquiv_coord]
  rfl

private theorem coe_cmTildeH1EquivGalMaxAbelianRat_of_mem (D : ℤ) (hD : IsNegDiscr D)
    (x : ↥(cmTildeH1PM D)) {N : DivPoset} {z : ↥(imagQuadMaxAbelian D)}
    (hzN : (z : ℂ) ∈ orderRayClassField D hD N.val) :
    (cmTildeH1EquivGalMaxAbelianRat D hD x z : ℂ) =
      (signedFormClassY1EquivGalOverRat D hD N.val
        ((signedFormY1EquivCMY1 hD).symm ⟨x.1.coord N, (mem_cmTildeH1PM_iff).mp x.2 N⟩)
        ⟨z.1, hzN⟩ : ℂ) := by
  dsimp only [cmTildeH1EquivGalMaxAbelianRat]
  rw [Equiv.trans_apply, Equiv.trans_apply]
  refine (coe_projLimFormY1EquivGalMaxAbelianRat_of_mem D hD _ hzN).trans ?_
  rw [ProjLim.equivOfLevelEquiv_coord]
  rfl

end Theorem42i

/-! ### Theorem A(ii) / Theorem 4.2(ii): `CM(D, H̃±) ≃* Gal(K^{ab}(t^{1/∞}) / ℚ(t))` -/

section Theorem42ii

/-- Equivalence identifying `CM(D, H̃±) ⊆ H̃±` with the projective limit of the levelwise
CM subsets `CM(D, Y(N)±)`. -/
def cmTildeHEquivProjLimCM (D : ℤ) :
    ↥(cmTildeHPM D) ≃
      ProjLim (fun N : DivPoset ↦ ↥(cmShimuraYPM D N.val)) (fun _ _ h ↦ coverCMYPM h) where
  toFun x :=
    ⟨fun N ↦ ⟨x.1.coord N, (mem_cmTildeHPM_iff).mp x.2 N⟩,
      fun _ _ h ↦ Subtype.ext (by rw [coe_coverCMYPM, x.1.compat h])⟩
  invFun y :=
    ⟨⟨fun N ↦ (y.coord N).1, fun _ _ h ↦ by
        have hc := congrArg Subtype.val (y.compat h)
        simpa [coe_coverCMYPM] using hc⟩,
      (mem_cmTildeHPM_iff).mpr fun N ↦ (y.coord N).2⟩
  left_inv x := Subtype.ext (by ext N; rfl)
  right_inv y := by ext N; rfl

@[simp]
theorem coe_cmTildeHEquivProjLimCM_coord (D : ℤ) (x : ↥(cmTildeHPM D)) (N : DivPoset) :
    ((cmTildeHEquivProjLimCM D x).coord N : ShimuraCurveYPM N.val) = x.1.coord N := (rfl)

@[simp]
theorem cmTildeHEquivProjLimCM_symm_coord (D : ℤ)
    (y : ProjLim (fun N : DivPoset ↦ ↥(cmShimuraYPM D N.val)) (fun _ _ h ↦ coverCMYPM h))
    (N : DivPoset) :
    ((cmTildeHEquivProjLimCM D).symm y).1.coord N = (y.coord N).1 := (rfl)

/-- Identification `K^{ab}(t^{1/∞}) = ⋃_{N ≥ 1} K_{O, N}(t^{1/N})` over `ℚ(t)`. -/
theorem radInftyFieldOverRat_imagQuadMaxAbelian_eq_iSup (D : ℤ) (hD : IsNegDiscr D) (t : ℂ) :
    radInftyFieldOverRat (imagQuadMaxAbelian D) t =
      ⨆ N : DivPoset, radFieldOverRat (orderRayClassField D hD N.val) t N.val := by
  rw [← iSup_orderRayClassField_eq_maximalAbelian D hD]
  exact radInftyFieldOverRat_eq_iSup (E := fun N : ℕ+ ↦ orderRayClassField D hD N)
    (fun _ _ h ↦ orderRayClassField_mono_level D hD (DivPoset.le_iff.mp h)) t

private abbrev orderRayRadSeq (D : ℤ) (hD : IsNegDiscr D) (t : ℂ) :
    DivPoset → IntermediateField ↥(ratTransField t) ℂ :=
  fun N ↦ radFieldOverRat (orderRayClassField D hD N.val) t N.val

private theorem orderRayRadSeq_mono (D : ℤ) (hD : IsNegDiscr D) (t : ℂ) :
    Monotone (orderRayRadSeq D hD t) :=
  fun _ _ h ↦ radFieldOverRat_mono (orderRayClassField_mono_level D hD (DivPoset.le_iff.mp h)) t
    (PNat.ne_zero _) (PNat.ne_zero _) (DivPoset.le_iff.mp h)

private theorem normal_orderRayRadSeq (D : ℤ) (hD : IsNegDiscr D) {t : ℂ}
    (ht : Transcendental ℚ t) (N : DivPoset) :
    Normal ↥(ratTransField t) ↥(orderRayRadSeq D hD t N) :=
  let _ := normal_orderRaySeq D hD N
  normal_radFieldOverRat (transcendental_ne_zero ht) (PNat.ne_zero _)
    (zetaN_mem_orderRayClassField D hD N.val)

/-- `K^{ab}(t^{1/∞})` is Galois over `ℚ(t)` for transcendental `t`. -/
theorem isGalois_radInftyFieldOverRat_imagQuadMaxAbelian (D : ℤ) (hD : IsNegDiscr D) {t : ℂ}
    (ht : Transcendental ℚ t) :
    IsGalois ↥(ratTransField t) ↥(radInftyFieldOverRat (imagQuadMaxAbelian D) t) := by
  let _ := normal_orderRayRadSeq D hD ht
  have hnorm : Normal ↥(ratTransField t) ↥(radInftyFieldOverRat (imagQuadMaxAbelian D) t) := by
    rw [radInftyFieldOverRat_imagQuadMaxAbelian_eq_iSup D hD t]
    exact IntermediateField.normal_iSup _ (h := normal_orderRayRadSeq D hD ht)
  let _ : CharZero ↥(ratTransField t) := RingHom.charZero (ratTransField t).val.toRingHom
  let _ : Algebra.IsSeparable ↥(ratTransField t)
      ↥(radInftyFieldOverRat (imagQuadMaxAbelian D) t) :=
    ⟨fun x ↦ (minpoly.irreducible (Algebra.IsAlgebraic.isAlgebraic x).isIntegral).separable⟩
  exact ⟨⟩

private theorem galOrderRayRadLevelRestrict_eq_galRestrictHom (D : ℤ) (hD : IsNegDiscr D)
    {t : ℂ} (ht : Transcendental ℚ t) {N M : DivPoset} (h : N ≤ M)
    (σ : Gal(↥(orderRayRadSeq D hD t M)/↥(ratTransField t))) :
    let _ := normal_orderRayRadSeq D hD ht
    galOrderRayRadLevelRestrict D hD ht (DivPoset.le_iff.mp h) σ =
      galRestrictHom (orderRayRadSeq D hD t) (orderRayRadSeq_mono D hD t) h σ := by
  let _ := normal_orderRayRadSeq D hD ht
  ext x
  have h1 := coe_galOrderRayRadLevelRestrict_apply D hD ht (DivPoset.le_iff.mp h) σ x
  have h2 := coe_galRestrictHom_apply (orderRayRadSeq D hD t) (orderRayRadSeq_mono D hD t) h σ x
  exact h1.trans h2.symm

private def projLimFormYEquivGalRadInftyRat (D : ℤ) (hD : IsNegDiscr D) {t : ℂ}
    (ht : Transcendental ℚ t) :
    let _ := fun N : DivPoset ↦ signedFormClassYGroup D hD ht N.val
    ProjLim (fun N : DivPoset ↦ SignedFormClassQuot D N.val (Gamma N.val))
        (fun _ _ h ↦ signedFormClassYLevelHom D hD ht h) ≃*
      Gal(↥(radInftyFieldOverRat (imagQuadMaxAbelian D) t)/↥(ratTransField t)) :=
  let _ := fun N : DivPoset ↦ signedFormClassYGroup D hD ht N.val
  let _ := normal_orderRayRadSeq D hD ht
  let e1 : ProjLim (fun N : DivPoset ↦ SignedFormClassQuot D N.val (Gamma N.val))
        (fun _ _ h ↦ signedFormClassYLevelHom D hD ht h) ≃*
      ProjLim (fun N : DivPoset ↦ Gal(↥(orderRayRadSeq D hD t N)/↥(ratTransField t)))
        (fun _ _ h ↦ galRestrictHom (orderRayRadSeq D hD t) (orderRayRadSeq_mono D hD t) h) :=
    ProjLim.mulEquivOfLevelMulEquiv (fun N ↦ signedFormClassYMulEquivGalRadOverRat D hD ht N.val)
      fun _ _ h x ↦ by
        rw [signedFormClassYMulEquivGalRadOverRat_apply, signedFormClassYLevelHom_apply,
          signedFormClassYMulEquivGalRadOverRat_apply,
          ← galOrderRayRadLevelRestrict_eq_galRestrictHom D hD ht h,
          galOrderRayRadLevelRestrict_signedFormClassYEquivGalRadOverRat D hD ht
            (DivPoset.le_iff.mp h)]
  let e2 : ProjLim (fun N : DivPoset ↦ Gal(↥(orderRayRadSeq D hD t N)/↥(ratTransField t)))
        (fun _ _ h ↦ galRestrictHom (orderRayRadSeq D hD t) (orderRayRadSeq_mono D hD t) h) ≃*
      Gal(↥(⨆ N : DivPoset, orderRayRadSeq D hD t N)/↥(ratTransField t)) :=
    (galISupEquivProjLim (orderRayRadSeq D hD t) (orderRayRadSeq_mono D hD t)).symm
  let e3 : Gal(↥(⨆ N : DivPoset, orderRayRadSeq D hD t N)/↥(ratTransField t)) ≃*
      Gal(↥(radInftyFieldOverRat (imagQuadMaxAbelian D) t)/↥(ratTransField t)) :=
    AlgEquiv.autCongr
      (IntermediateField.equivOfEq (radInftyFieldOverRat_imagQuadMaxAbelian_eq_iSup D hD t).symm)
  (e1.trans e2).trans e3

private theorem coe_projLimFormYEquivGalRadInftyRat_of_mem (D : ℤ) (hD : IsNegDiscr D) {t : ℂ}
    (ht : Transcendental ℚ t)
    (g : let _ := fun N : DivPoset ↦ signedFormClassYGroup D hD ht N.val
      ProjLim (fun N : DivPoset ↦ SignedFormClassQuot D N.val (Gamma N.val))
        (fun _ _ h ↦ signedFormClassYLevelHom D hD ht h))
    {N : DivPoset} {z : ↥(radInftyFieldOverRat (imagQuadMaxAbelian D) t)}
    (hzN : (z : ℂ) ∈ radFieldOverRat (orderRayClassField D hD N.val) t N.val) :
    (projLimFormYEquivGalRadInftyRat D hD ht g z : ℂ) =
      (signedFormClassYEquivGalRadOverRat D hD ht N.val (g.coord N) ⟨z.1, hzN⟩ : ℂ) := by
  let _ := fun N : DivPoset ↦ signedFormClassYGroup D hD ht N.val
  let _ := normal_orderRayRadSeq D hD ht
  let eEq := IntermediateField.equivOfEq
    (radInftyFieldOverRat_imagQuadMaxAbelian_eq_iSup D hD t).symm
  change (AlgEquiv.autCongr eEq _ z : ℂ) = _
  rw [AlgEquiv.autCongr_apply, AlgEquiv.trans_apply, AlgEquiv.trans_apply]
  change ((galISupEquivProjLim (orderRayRadSeq D hD t) (orderRayRadSeq_mono D hD t)).symm _
    (eEq.symm z) : ℂ) = _
  have hz' : ((eEq.symm z : ↥(⨆ M : DivPoset, orderRayRadSeq D hD t M)) : ℂ) ∈
      orderRayRadSeq D hD t N := hzN
  rw [galISupEquivProjLim_symm_apply_of_mem (orderRayRadSeq D hD t)
    (orderRayRadSeq_mono D hD t) _ hz']
  change ((ProjLim.mulEquivOfLevelMulEquiv
      (fun M ↦ signedFormClassYMulEquivGalRadOverRat D hD ht M.val) _ g).coord N ⟨z.1, hzN⟩ : ℂ) =
    _
  rw [ProjLim.mulEquivOfLevelMulEquiv_coord, signedFormClassYMulEquivGalRadOverRat_apply]

private theorem signedFormClassYLevelMap_eq_levelHom (D : ℤ) (hD : IsNegDiscr D) {t : ℂ}
    (ht : Transcendental ℚ t) {N M : DivPoset} (h : N ≤ M)
    (x : SignedFormClassQuot D M.val (Gamma M.val)) :
    signedFormClassYLevelMap h x =
      (let _ := signedFormClassYGroup D hD ht M.val; let _ := signedFormClassYGroup D hD ht N.val;
        signedFormClassYLevelHom D hD ht h x) := by
  obtain ⟨Q, rfl⟩ := signedFormClassMk_surjective (Gamma M.val) x
  rw [signedFormClassYLevelHom_apply, signedFormClassYLevelMap_mk, signedFormClassLevelMap_mk]

/-- Theorem A(ii) / Theorem 4.2(ii): canonical bijection
`CM(D, H̃±) ≃ Gal(K^{ab}(t^{1/∞}) / ℚ(t))`. -/
def cmTildeHEquivGalRadInftyRat (D : ℤ) (hD : IsNegDiscr D) {t : ℂ}
    (ht : Transcendental ℚ t) :
    ↥(cmTildeHPM D) ≃
      Gal(↥(radInftyFieldOverRat (imagQuadMaxAbelian D) t)/↥(ratTransField t)) :=
  let _ := fun N : DivPoset ↦ signedFormClassYGroup D hD ht N.val
  let eForm : ProjLim (fun N : DivPoset ↦ ↥(cmShimuraYPM D N.val)) (fun _ _ h ↦ coverCMYPM h) ≃
      ProjLim (fun N : DivPoset ↦ SignedFormClassQuot D N.val (Gamma N.val))
        (fun _ _ h ↦ signedFormClassYLevelHom D hD ht h) :=
    ProjLim.equivOfLevelEquiv (fun _ : DivPoset ↦ (signedFormYEquivCMY hD).symm)
      fun _ _ h y ↦
        (signedFormYEquivCMY_symm_coverCMYPM hD h y).symm.trans
          (signedFormClassYLevelMap_eq_levelHom D hD ht h _)
  (cmTildeHEquivProjLimCM D).trans
    (eForm.trans (projLimFormYEquivGalRadInftyRat D hD ht).toEquiv)

/-- Group structure on `CM(D, H̃±)` transported from `Gal(K^{ab}(t^{1/∞}) / ℚ(t))`
(Theorem 4.2(ii)). -/
@[instance_reducible]
def cmTildeHGroup (D : ℤ) (hD : IsNegDiscr D) {t : ℂ} (ht : Transcendental ℚ t) :
    Group ↥(cmTildeHPM D) :=
  (cmTildeHEquivGalRadInftyRat D hD ht).group

/-- Group isomorphism `CM(D, H̃±) ≃* Gal(K^{ab}(t^{1/∞}) / ℚ(t))` (Theorem A(ii) / Theorem
4.2(ii)). -/
def cmTildeHMulEquivGalRadInftyRat (D : ℤ) (hD : IsNegDiscr D) {t : ℂ}
    (ht : Transcendental ℚ t) :
    let _ := cmTildeHGroup D hD ht
    ↥(cmTildeHPM D) ≃*
      Gal(↥(radInftyFieldOverRat (imagQuadMaxAbelian D) t)/↥(ratTransField t)) :=
  let _ := cmTildeHGroup D hD ht
  { cmTildeHEquivGalRadInftyRat D hD ht with
    map_mul' := fun x y ↦ by
      change cmTildeHEquivGalRadInftyRat D hD ht
          ((cmTildeHEquivGalRadInftyRat D hD ht).symm
            (cmTildeHEquivGalRadInftyRat D hD ht x *
              cmTildeHEquivGalRadInftyRat D hD ht y)) =
        cmTildeHEquivGalRadInftyRat D hD ht x * cmTildeHEquivGalRadInftyRat D hD ht y
      exact (cmTildeHEquivGalRadInftyRat D hD ht).apply_symm_apply _ }

@[simp]
theorem cmTildeHMulEquivGalRadInftyRat_apply (D : ℤ) (hD : IsNegDiscr D) {t : ℂ}
    (ht : Transcendental ℚ t) (x : ↥(cmTildeHPM D)) :
    (let _ := cmTildeHGroup D hD ht; cmTildeHMulEquivGalRadInftyRat D hD ht x) =
      cmTildeHEquivGalRadInftyRat D hD ht x := (rfl)

@[simp]
theorem cmTildeHMulEquivGalRadInftyRat_symm_apply (D : ℤ) (hD : IsNegDiscr D) {t : ℂ}
    (ht : Transcendental ℚ t)
    (σ : Gal(↥(radInftyFieldOverRat (imagQuadMaxAbelian D) t)/↥(ratTransField t))) :
    (let _ := cmTildeHGroup D hD ht; (cmTildeHMulEquivGalRadInftyRat D hD ht).symm σ) =
      (cmTildeHEquivGalRadInftyRat D hD ht).symm σ := (rfl)

/-- Group isomorphism identifying `CM(D, H̃±)` with the projective limit of the levelwise form
class groups `Q(D, N)± / ~_{Γ(N)}`. -/
def cmTildeHMulEquivProjLimForm (D : ℤ) (hD : IsNegDiscr D) {t : ℂ}
    (ht : Transcendental ℚ t) :
    let _ := cmTildeHGroup D hD ht
    let _ := fun N : DivPoset ↦ signedFormClassYGroup D hD ht N.val
    ↥(cmTildeHPM D) ≃*
      ProjLim (fun N : DivPoset ↦ SignedFormClassQuot D N.val (Gamma N.val))
        (fun _ _ h ↦ signedFormClassYLevelHom D hD ht h) :=
  let _ := cmTildeHGroup D hD ht
  let _ := fun N : DivPoset ↦ signedFormClassYGroup D hD ht N.val
  (cmTildeHMulEquivGalRadInftyRat D hD ht).trans (projLimFormYEquivGalRadInftyRat D hD ht).symm

theorem cmTildeHMulEquivProjLimForm_coord (D : ℤ) (hD : IsNegDiscr D) {t : ℂ}
    (ht : Transcendental ℚ t) (x : ↥(cmTildeHPM D)) (N : DivPoset) :
    (let _ := cmTildeHGroup D hD ht
     let _ := fun M : DivPoset ↦ signedFormClassYGroup D hD ht M.val
     (cmTildeHMulEquivProjLimForm D hD ht x).coord N) =
      (signedFormYEquivCMY hD).symm ⟨x.1.coord N, (mem_cmTildeHPM_iff).mp x.2 N⟩ := by
  let _ := cmTildeHGroup D hD ht
  let _ := fun M : DivPoset ↦ signedFormClassYGroup D hD ht M.val
  change ((projLimFormYEquivGalRadInftyRat D hD ht).symm
    (projLimFormYEquivGalRadInftyRat D hD ht _)).coord N = _
  rw [(projLimFormYEquivGalRadInftyRat D hD ht).symm_apply_apply, ProjLim.equivOfLevelEquiv_coord]
  rfl

private theorem coe_cmTildeHEquivGalRadInftyRat_of_mem (D : ℤ) (hD : IsNegDiscr D) {t : ℂ}
    (ht : Transcendental ℚ t) (x : ↥(cmTildeHPM D)) {N : DivPoset}
    {z : ↥(radInftyFieldOverRat (imagQuadMaxAbelian D) t)}
    (hzN : (z : ℂ) ∈ radFieldOverRat (orderRayClassField D hD N.val) t N.val) :
    (cmTildeHEquivGalRadInftyRat D hD ht x z : ℂ) =
      (signedFormClassYEquivGalRadOverRat D hD ht N.val
        ((signedFormYEquivCMY hD).symm ⟨x.1.coord N, (mem_cmTildeHPM_iff).mp x.2 N⟩)
        ⟨z.1, hzN⟩ : ℂ) := by
  dsimp only [cmTildeHEquivGalRadInftyRat]
  rw [Equiv.trans_apply, Equiv.trans_apply]
  refine (coe_projLimFormYEquivGalRadInftyRat_of_mem D hD ht _ hzN).trans ?_
  rw [ProjLim.equivOfLevelEquiv_coord]
  rfl

end Theorem42ii

/-! ### Theorem 4.2(ii) "Moreover": Forgetful Quotient Identification -/

section ForgetfulQuotient

/-- Natural forgetful map `CM(D, H̃±) → CM(D, H̃₁±)` induced levelwise by `Y(N)± → Y₁(N)±`. -/
def forgetCMTildeHPM (D : ℤ) (x : ↥(cmTildeHPM D)) : ↥(cmTildeH1PM D) :=
  ⟨forgetTildeHPM x.1, (mem_cmTildeH1PM_iff).mpr fun N ↦ by
    rw [forgetTildeHPM_coord, ← coe_forgetCMYPM ⟨x.1.coord N, (mem_cmTildeHPM_iff).mp x.2 N⟩]
    exact (forgetCMYPM ⟨x.1.coord N, (mem_cmTildeHPM_iff).mp x.2 N⟩).2⟩

@[simp]
theorem coe_forgetCMTildeHPM (D : ℤ) (x : ↥(cmTildeHPM D)) :
    (forgetCMTildeHPM D x : TildeH1PM) = forgetTildeHPM x.1 := (rfl)

theorem forgetCMTildeHPM_coord (D : ℤ) (x : ↥(cmTildeHPM D)) (N : DivPoset) :
    (forgetCMTildeHPM D x).1.coord N = forgetShimuraPM N.val (x.1.coord N) := by
  rw [coe_forgetCMTildeHPM, forgetTildeHPM_coord]

private theorem mem_imagQuadMaxAbelian_iff_exists_level (D : ℤ) (hD : IsNegDiscr D) {z : ℂ} :
    z ∈ imagQuadMaxAbelian D ↔ ∃ N : DivPoset, z ∈ orderRayClassField D hD N.val := by
  rw [← iSup_orderRayClassField_eq_maximalAbelian D hD]
  have hdir : Directed (· ≤ ·) (fun N : DivPoset ↦ orderRayClassField D hD N.val) :=
    (orderRaySeq_mono D hD).directed_le
  rw [← SetLike.mem_coe, IntermediateField.coe_iSup_of_directed hdir, Set.mem_iUnion]
  rfl

/-- Compatibility of the projective-limit Galois isomorphisms with the forgetful map and Galois
restriction `Gal(K^{ab}(t^{1/∞}) / ℚ(t)) →* Gal(K^{ab} / ℚ)`. -/
theorem galRadInftyRestrict_cmTildeHMulEquivGalRadInftyRat (D : ℤ) (hD : IsNegDiscr D)
    {t : ℂ} (ht : Transcendental ℚ t) (x : ↥(cmTildeHPM D)) :
    let _ := cmTildeHGroup D hD ht
    let _ := cmTildeH1Group D hD
    let _ := (isGalois_imagQuadMaxAbelian_over_rat D hD).to_normal
    galRadInftyRestrict (imagQuadMaxAbelian D) t (cmTildeHMulEquivGalRadInftyRat D hD ht x) =
      cmTildeH1MulEquivGalMaxAbelianRat D hD (forgetCMTildeHPM D x) := by
  let _ := (isGalois_imagQuadMaxAbelian_over_rat D hD).to_normal
  dsimp only
  ext z
  obtain ⟨N, hzN⟩ := (mem_imagQuadMaxAbelian_iff_exists_level D hD).mp z.2
  have hz_rad : (z : ℂ) ∈ radFieldOverRat (orderRayClassField D hD N.val) t N.val :=
    mem_radFieldOverRat_of_mem hzN
  have hL : (galRadInftyRestrict (imagQuadMaxAbelian D) t
      (cmTildeHEquivGalRadInftyRat D hD ht x) z : ℂ) =
      (signedFormClassYEquivGalRadOverRat D hD ht N.val
        ((signedFormYEquivCMY hD).symm ⟨x.1.coord N, (mem_cmTildeHPM_iff).mp x.2 N⟩)
        ⟨z.1, hz_rad⟩ : ℂ) := by
    rw [coe_galRadInftyRestrict_apply]
    exact coe_cmTildeHEquivGalRadInftyRat_of_mem D hD ht x hz_rad
  have hRes : (signedFormClassYEquivGalRadOverRat D hD ht N.val
        ((signedFormYEquivCMY hD).symm ⟨x.1.coord N, (mem_cmTildeHPM_iff).mp x.2 N⟩)
        ⟨z.1, hz_rad⟩ : ℂ) =
      (galOrderRayRadRestrict D hD t N.val (signedFormClassYEquivGalRadOverRat D hD ht N.val
        ((signedFormYEquivCMY hD).symm ⟨x.1.coord N, (mem_cmTildeHPM_iff).mp x.2 N⟩))
        ⟨z.1, hzN⟩ : ℂ) :=
    (coe_galOrderRayRadRestrict_apply D hD t N.val _ ⟨z.1, hzN⟩).symm
  have hR : (cmTildeH1EquivGalMaxAbelianRat D hD (forgetCMTildeHPM D x) z : ℂ) =
      (signedFormClassY1EquivGalOverRat D hD N.val
        ((signedFormY1EquivCMY1 hD).symm
          ⟨(forgetCMTildeHPM D x).1.coord N,
            (mem_cmTildeH1PM_iff).mp (forgetCMTildeHPM D x).2 N⟩)
        ⟨z.1, hzN⟩ : ℂ) :=
    coe_cmTildeH1EquivGalMaxAbelianRat_of_mem D hD (forgetCMTildeHPM D x) hzN
  rw [cmTildeHMulEquivGalRadInftyRat_apply, cmTildeH1MulEquivGalMaxAbelianRat_apply,
    hL, hRes, hR, galOrderRayRadRestrict_signedFormClassYEquivGalRadOverRat]
  have hfg : (⟨(forgetCMTildeHPM D x).1.coord N,
        (mem_cmTildeH1PM_iff).mp (forgetCMTildeHPM D x).2 N⟩ : ↥(cmShimuraY1PM D N.val)) =
      forgetCMYPM ⟨x.1.coord N, (mem_cmTildeHPM_iff).mp x.2 N⟩ :=
    Subtype.ext ((forgetCMTildeHPM_coord D x N).trans
      (coe_forgetCMYPM ⟨x.1.coord N, (mem_cmTildeHPM_iff).mp x.2 N⟩).symm)
  rw [hfg, signedFormY1EquivCMY1_symm_forgetCMYPM]

/-- Surjectivity of `galRadInftyRestrict (imagQuadMaxAbelian D) t`. -/
theorem galRadInftyRestrict_imagQuadMaxAbelian_surjective (D : ℤ) (hD : IsNegDiscr D)
    {t : ℂ} (ht : Transcendental ℚ t) :
    let _ := (isGalois_imagQuadMaxAbelian_over_rat D hD).to_normal
    Function.Surjective (galRadInftyRestrict (imagQuadMaxAbelian D) t) := by
  let _ := (isGalois_imagQuadMaxAbelian_over_rat D hD).to_normal
  dsimp only
  intro c
  obtain ⟨q, hq⟩ := (galRadInftyQuotientEquivOfNormal (imagQuadMaxAbelian D) ht).surjective c
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective q
  rw [galRadInftyQuotientEquivOfNormal_mk] at hq
  exact ⟨σ, hq⟩

/-- Surjectivity of the natural forgetful projection `CM(D, H̃±) → CM(D, H̃₁±)`. -/
theorem forgetCMTildeHPM_surjective (D : ℤ) (hD : IsNegDiscr D) :
    Function.Surjective (forgetCMTildeHPM D) := by
  obtain ⟨t, ht⟩ := exists_transcendental_complex
  let _ := (isGalois_imagQuadMaxAbelian_over_rat D hD).to_normal
  intro y
  obtain ⟨σ, hσ⟩ := galRadInftyRestrict_imagQuadMaxAbelian_surjective D hD ht
    (cmTildeH1EquivGalMaxAbelianRat D hD y)
  let x : ↥(cmTildeHPM D) := (cmTildeHEquivGalRadInftyRat D hD ht).symm σ
  refine ⟨x, (cmTildeH1EquivGalMaxAbelianRat D hD).injective ?_⟩
  have hcomm := galRadInftyRestrict_cmTildeHMulEquivGalRadInftyRat D hD ht x
  rw [cmTildeHMulEquivGalRadInftyRat_apply, cmTildeH1MulEquivGalMaxAbelianRat_apply] at hcomm
  rw [← hcomm, (cmTildeHEquivGalRadInftyRat D hD ht).apply_symm_apply, hσ]

/-- The natural forgetful map `CM(D, H̃±) →* CM(D, H̃₁±)` as a group homomorphism. -/
def forgetCMTildeHPMHom (D : ℤ) (hD : IsNegDiscr D) {t : ℂ} (ht : Transcendental ℚ t) :
    let _ := cmTildeHGroup D hD ht
    let _ := cmTildeH1Group D hD
    ↥(cmTildeHPM D) →* ↥(cmTildeH1PM D) :=
  let _ := cmTildeHGroup D hD ht
  let _ := cmTildeH1Group D hD
  let _ := (isGalois_imagQuadMaxAbelian_over_rat D hD).to_normal
  { toFun := forgetCMTildeHPM D
    map_one' := by
      apply (cmTildeH1MulEquivGalMaxAbelianRat D hD).injective
      rw [← galRadInftyRestrict_cmTildeHMulEquivGalRadInftyRat D hD ht, map_one, map_one, map_one]
    map_mul' := fun x y ↦ by
      apply (cmTildeH1MulEquivGalMaxAbelianRat D hD).injective
      rw [← galRadInftyRestrict_cmTildeHMulEquivGalRadInftyRat D hD ht, map_mul, map_mul, map_mul,
        galRadInftyRestrict_cmTildeHMulEquivGalRadInftyRat D hD ht,
        galRadInftyRestrict_cmTildeHMulEquivGalRadInftyRat D hD ht] }

@[simp]
theorem forgetCMTildeHPMHom_apply (D : ℤ) (hD : IsNegDiscr D) {t : ℂ}
    (ht : Transcendental ℚ t) (x : ↥(cmTildeHPM D)) :
    (let _ := cmTildeHGroup D hD ht; let _ := cmTildeH1Group D hD;
      forgetCMTildeHPMHom D hD ht x) = forgetCMTildeHPM D x := (rfl)

/-- Under `cmTildeHMulEquivGalRadInftyRat`, the kernel of `forgetCMTildeHPMHom` corresponds to
`Gal(K^{ab}(t^{1/∞}) / K^{ab}(t))`. -/
theorem ker_forgetCMTildeHPMHom_eq_comap (D : ℤ) (hD : IsNegDiscr D) {t : ℂ}
    (ht : Transcendental ℚ t) :
    let _ := cmTildeHGroup D hD ht
    let _ := cmTildeH1Group D hD
    (forgetCMTildeHPMHom D hD ht).ker =
      Subgroup.comap (cmTildeHMulEquivGalRadInftyRat D hD ht).toMonoidHom
        (IntermediateField.restrict
          (adjTransOverRat_le_radInftyFieldOverRat (imagQuadMaxAbelian D) t)).fixingSubgroup := by
  let _ := cmTildeHGroup D hD ht
  let _ := cmTildeH1Group D hD
  let _ := (isGalois_imagQuadMaxAbelian_over_rat D hD).to_normal
  dsimp only
  ext x
  rw [MonoidHom.mem_ker, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom,
    ← ker_galRadInftyRestrict (imagQuadMaxAbelian D) t, MonoidHom.mem_ker,
    galRadInftyRestrict_cmTildeHMulEquivGalRadInftyRat D hD ht, forgetCMTildeHPMHom_apply,
    MulEquiv.map_eq_one_iff]

/-- Image of `ker(forgetCMTildeHPMHom)` in `Gal(K^{ab}(t^{1/∞}) / ℚ(t))` is the fixing subgroup
`Gal(K^{ab}(t^{1/∞}) / K^{ab}(t))`. -/
theorem map_ker_forgetCMTildeHPMHom (D : ℤ) (hD : IsNegDiscr D) {t : ℂ}
    (ht : Transcendental ℚ t) :
    let _ := cmTildeHGroup D hD ht
    let _ := cmTildeH1Group D hD
    (forgetCMTildeHPMHom D hD ht).ker.map
        (cmTildeHMulEquivGalRadInftyRat D hD ht).toMonoidHom =
      (IntermediateField.restrict
        (adjTransOverRat_le_radInftyFieldOverRat (imagQuadMaxAbelian D) t)).fixingSubgroup := by
  let _ := cmTildeHGroup D hD ht
  let _ := cmTildeH1Group D hD
  dsimp only
  rw [ker_forgetCMTildeHPMHom_eq_comap D hD ht,
    Subgroup.map_comap_eq_self_of_surjective (cmTildeHMulEquivGalRadInftyRat D hD ht).surjective]

/-- Theorem 4.2(ii) "Moreover": quotient group isomorphism
`CM(D, H̃±) ⧸ ker(forgetCMTildeHPMHom) ≃* CM(D, H̃₁±)`. -/
def cmTildeHQuotientEquivCMTildeH1 (D : ℤ) (hD : IsNegDiscr D) {t : ℂ}
    (ht : Transcendental ℚ t) :
    let _ := cmTildeHGroup D hD ht
    let _ := cmTildeH1Group D hD
    (↥(cmTildeHPM D) ⧸ (forgetCMTildeHPMHom D hD ht).ker) ≃* ↥(cmTildeH1PM D) :=
  let _ := cmTildeHGroup D hD ht
  let _ := cmTildeH1Group D hD
  QuotientGroup.quotientKerEquivOfSurjective (forgetCMTildeHPMHom D hD ht)
    (forgetCMTildeHPM_surjective D hD)

@[simp]
theorem cmTildeHQuotientEquivCMTildeH1_mk (D : ℤ) (hD : IsNegDiscr D) {t : ℂ}
    (ht : Transcendental ℚ t) (x : ↥(cmTildeHPM D)) :
    (let _ := cmTildeHGroup D hD ht
     let _ := cmTildeH1Group D hD
     cmTildeHQuotientEquivCMTildeH1 D hD ht (QuotientGroup.mk x)) = forgetCMTildeHPM D x :=
  (rfl)

theorem galRadInftyQuotient_cmTildeHQuotientEquiv (D : ℤ) (hD : IsNegDiscr D) {t : ℂ}
    (ht : Transcendental ℚ t) (x : ↥(cmTildeHPM D)) :
    let _ := cmTildeHGroup D hD ht
    let _ := cmTildeH1Group D hD
    let _ := (isGalois_imagQuadMaxAbelian_over_rat D hD).to_normal
    galRadInftyQuotientEquivOfNormal (imagQuadMaxAbelian D) ht
        (QuotientGroup.mk (cmTildeHMulEquivGalRadInftyRat D hD ht x)) =
      cmTildeH1MulEquivGalMaxAbelianRat D hD
        (cmTildeHQuotientEquivCMTildeH1 D hD ht (QuotientGroup.mk x)) := by
  let _ := cmTildeHGroup D hD ht
  let _ := cmTildeH1Group D hD
  let _ := (isGalois_imagQuadMaxAbelian_over_rat D hD).to_normal
  dsimp only
  rw [cmTildeHQuotientEquivCMTildeH1_mk, galRadInftyQuotientEquivOfNormal_mk]
  exact galRadInftyRestrict_cmTildeHMulEquivGalRadInftyRat D hD ht x

end ForgetfulQuotient

/-! ### Corollary 4.3: Global Decompositions of `CM₁±` and `CM±` -/

section Corollary43

/-- The type of imaginary quadratic subfields `K ⊂ ℂ`: intermediate fields `K / ℚ` inside `ℂ`
of degree `2` that are totally complex. -/
abbrev ImagQuadSubfield : Type :=
  {K : IntermediateField ℚ ℂ // Module.finrank ℚ ↥K = 2 ∧ IsTotallyComplex ↥K}

/-- Canonical `NumberField` structure on any imaginary quadratic subfield `K ⊂ ℂ`. -/
theorem imagQuadSubfieldNumberField (K : ImagQuadSubfield) : NumberField ↥K.1 :=
  have : FiniteDimensional ℚ ↥K.1 := Module.finite_of_finrank_pos (by rw [K.2.1]; decide)
  ⟨⟩

private theorem IsNegDiscr.isQuadraticDiscr {D : ℤ} (hD : IsNegDiscr D) : D.IsQuadraticDiscr :=
  Int.isQuadraticDiscr_iff.mpr (isNegDiscr_iff.mp hD).2

/-- The field discriminant of an imaginary quadratic subfield `K ⊂ ℂ` is a negative fundamental
discriminant. -/
theorem isNegDiscr_discr_of_imagQuadSubfield (K : ImagQuadSubfield) :
    let _ := imagQuadSubfieldNumberField K
    IsNegDiscr (NumberField.discr ↥K.1) ∧ (NumberField.discr ↥K.1).IsFundamentalDiscr := by
  let _ := imagQuadSubfieldNumberField K
  let _ : IsTotallyComplex ↥K.1 := K.2.2
  dsimp only
  have hfund : (NumberField.discr ↥K.1).IsFundamentalDiscr :=
    TauCeti.Multiquadratic.isFundamentalDiscr_discr K.2.1
  obtain ⟨θ, d, hmin, hgen, hsf, hdneg⟩ :=
    NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top_of_isTotallyComplex K.2.1
  have hdiscr_eq : NumberField.discr ↥K.1 = TauCeti.Multiquadratic.fundamentalDiscriminant d :=
    TauCeti.Multiquadratic.discr_eq_fundamentalDiscriminant hmin hgen hsf
  obtain ⟨c, hc, hcd⟩ := TauCeti.Multiquadratic.exists_sq_mul_eq_fundamentalDiscriminant d
  have hcpos : 0 < c ^ 2 := by rcases hc with rfl | rfl <;> decide
  have hneg : NumberField.discr ↥K.1 < 0 := by
    rw [hdiscr_eq, ← hcd]
    exact mul_neg_of_pos_of_neg hcpos hdneg
  exact ⟨(isNegDiscr_iff).mpr ⟨hneg, Int.isQuadraticDiscr_iff.mp hfund.isQuadraticDiscr⟩, hfund⟩

/-- Any imaginary quadratic subfield `K ⊂ ℂ` equals `ℚ(√(discr K))`. -/
theorem imagQuadField_discr_eq (K : ImagQuadSubfield) :
    let _ := imagQuadSubfieldNumberField K
    imagQuadField (NumberField.discr ↥K.1) = K.1 := by
  let _ := imagQuadSubfieldNumberField K
  dsimp only
  have hD : IsNegDiscr (NumberField.discr ↥K.1) := (isNegDiscr_discr_of_imagQuadSubfield K).1
  obtain ⟨δ, hδ⟩ := TauCeti.Multiquadratic.exists_sq_eq_discr (K := ↥K.1) K.2.1
  have hsq : (δ : ℂ) ^ 2 = sqrtDiscr (NumberField.discr ↥K.1) ^ 2 := by
    rw [sq_sqrtDiscr hD.lt_zero]
    exact_mod_cast congrArg (fun u : ↥K.1 ↦ (u : ℂ)) hδ
  have hmem : sqrtDiscr (NumberField.discr ↥K.1) ∈ K.1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact h ▸ δ.2
    · have hneg : sqrtDiscr (NumberField.discr ↥K.1) = -(δ : ℂ) := by rw [h, neg_neg]
      exact hneg ▸ K.1.neg_mem δ.2
  have hle : imagQuadField (NumberField.discr ↥K.1) ≤ K.1 :=
    (imagQuadField_def (NumberField.discr ↥K.1)) ▸
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hmem)
  exact IntermediateField.eq_of_le_of_finrank_eq hle
    ((finrank_imagQuadField hD).trans K.2.1.symm)

private theorem isNegDiscr_fundamentalDiscrPart {D : ℤ} (hD : IsNegDiscr D) :
    IsNegDiscr D.fundamentalDiscrPart := by
  have hne : D ≠ 0 := hD.lt_zero.ne
  have hfund : D.fundamentalDiscrPart.IsFundamentalDiscr :=
    Int.isFundamentalDiscr_fundamentalDiscrPart hne
  have hfact : D = (D.conductorPart : ℤ) ^ 2 * D.fundamentalDiscrPart :=
    Int.eq_conductorPart_sq_mul_fundamentalDiscrPart hD.isQuadraticDiscr hne
  have hcpos : 0 < (D.conductorPart : ℤ) ^ 2 := by
    have := Int.conductorPart_pos hD.isQuadraticDiscr hne
    positivity
  have hneg : D.fundamentalDiscrPart < 0 := by
    by_contra hge
    push Not at hge
    have : 0 ≤ (D.conductorPart : ℤ) ^ 2 * D.fundamentalDiscrPart :=
      mul_nonneg hcpos.le hge
    linarith [hD.lt_zero]
  exact (isNegDiscr_iff).mpr ⟨hneg, Int.isQuadraticDiscr_iff.mp hfund.isQuadraticDiscr⟩

private theorem discr_imagQuadField_of_isFundamentalDiscr {D₀ : ℤ} (hD₀ : IsNegDiscr D₀)
    (hfund : D₀.IsFundamentalDiscr) :
    NumberField.discr ↥(imagQuadField D₀) = D₀ := by
  have : Fact (¬ IsSquare D₀) := ⟨hD₀.not_isSquare⟩
  let e : QuadraticAlgebra ℚ (D₀ : ℚ) 0 ≃ₐ[ℚ] ↥(imagQuadField D₀) :=
    TauCeti.QuadraticOrder.algEquivOfSqrt D₀ (sqrtDiscrSub D₀)
      (by exact_mod_cast sq_sqrtDiscrSub hD₀.lt_zero) (finrank_imagQuadField hD₀)
  have h1 := (NumberField.discr_eq_discr_of_algEquiv (f := e)).symm
  have h2 := TauCeti.QuadraticOrder.discr_quadraticAlgebra_eq_fundamentalDiscrPart
    D₀ (isNegDiscr_iff.mp hD₀).2
  rw [h1, h2, hfund.fundamentalDiscrPart_eq]

private theorem imagQuadField_sq_mul {D₀ : ℤ} {ℓ : ℕ} (hℓ : 0 < ℓ) :
    imagQuadField ((ℓ : ℤ) ^ 2 * D₀) = imagQuadField D₀ := by
  have hsqrt : sqrtDiscr ((ℓ : ℤ) ^ 2 * D₀) = (ℓ : ℂ) * sqrtDiscr D₀ := by
    have hR : Real.sqrt (-((ℓ : ℝ) ^ 2 * (D₀ : ℝ))) = (ℓ : ℝ) * Real.sqrt (-(D₀ : ℝ)) := by
      have hcast : -((ℓ : ℝ) ^ 2 * (D₀ : ℝ)) = (ℓ : ℝ) ^ 2 * (-(D₀ : ℝ)) := by ring
      rw [hcast, Real.sqrt_mul (sq_nonneg (ℓ : ℝ)), Real.sqrt_sq (Nat.cast_nonneg ℓ)]
    apply Complex.ext
    · simp
    · simpa [sqrtDiscr_im] using hR
  have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
  refine le_antisymm ?_ ?_
  · rw [imagQuadField_def, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff, hsqrt]
    exact (imagQuadField D₀).mul_mem ((imagQuadField D₀).natCast_mem ℓ)
      (sqrtDiscr_mem_imagQuadField D₀)
  · rw [imagQuadField_def, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    have heq : sqrtDiscr D₀ = (ℓ : ℂ)⁻¹ * sqrtDiscr ((ℓ : ℤ) ^ 2 * D₀) := by
      rw [hsqrt, ← mul_assoc, inv_mul_cancel₀ hℓC, one_mul]
    rw [heq]
    exact (imagQuadField ((ℓ : ℤ) ^ 2 * D₀)).mul_mem
      ((imagQuadField ((ℓ : ℤ) ^ 2 * D₀)).inv_mem
        ((imagQuadField ((ℓ : ℤ) ^ 2 * D₀)).natCast_mem ℓ))
      (sqrtDiscr_mem_imagQuadField ((ℓ : ℤ) ^ 2 * D₀))

/-- Scaling a fundamental discriminant `discr K` by `ℓ²` (`ℓ ∈ ℕ+`) produces the same imaginary
quadratic subfield `ℚ(√(ℓ² discr K)) = K`. -/
theorem imagQuadField_sq_mul_discr_eq (K : ImagQuadSubfield) (ℓ : ℕ+) :
    let _ := imagQuadSubfieldNumberField K
    imagQuadField ((ℓ.val : ℤ) ^ 2 * NumberField.discr ↥K.1) = K.1 := by
  let _ := imagQuadSubfieldNumberField K
  dsimp only
  rw [imagQuadField_sq_mul ℓ.pos, imagQuadField_discr_eq K]

private theorem maximalAbelianExtension_congr {A B : IntermediateField ℚ ℂ} (h : A = B) :
    (TauCeti.maximalAbelianExtension ↥A ℂ).restrictScalars ℚ =
      (TauCeti.maximalAbelianExtension ↥B ℂ).restrictScalars ℚ := by
  subst h
  rfl

/-- `imagQuadMaxAbelian (ℓ² discr K) = K^{ab}` inside `ℂ`. -/
theorem imagQuadMaxAbelian_sq_mul_discr_eq (K : ImagQuadSubfield) (ℓ : ℕ+) :
    let _ := imagQuadSubfieldNumberField K
    imagQuadMaxAbelian ((ℓ.val : ℤ) ^ 2 * NumberField.discr ↥K.1) =
      (TauCeti.maximalAbelianExtension ↥K.1 ℂ).restrictScalars ℚ := by
  let _ := imagQuadSubfieldNumberField K
  dsimp only
  rw [imagQuadMaxAbelian_def]
  exact maximalAbelianExtension_congr (imagQuadField_sq_mul_discr_eq K ℓ)

private theorem isNegDiscr_sq_mul_discr (K : ImagQuadSubfield) (ℓ : ℕ+) :
    let _ := imagQuadSubfieldNumberField K
    IsNegDiscr ((ℓ.val : ℤ) ^ 2 * NumberField.discr ↥K.1) := by
  let _ := imagQuadSubfieldNumberField K
  dsimp only
  have hD := (isNegDiscr_discr_of_imagQuadSubfield K).1
  have hquad : ((ℓ.val : ℤ) ^ 2 * NumberField.discr ↥K.1).IsQuadraticDiscr :=
    hD.isQuadraticDiscr.sq_mul (ℓ.val : ℤ)
  have hpos : (0 : ℤ) < (ℓ.val : ℤ) ^ 2 := by positivity
  exact (isNegDiscr_iff).mpr
    ⟨mul_neg_of_pos_of_neg hpos hD.lt_zero, Int.isQuadraticDiscr_iff.mp hquad⟩

/-- Fundamental-conductor bijection `{D : ℤ // IsNegDiscr D} ≃ ImagQuadSubfield × ℕ+` sending
`D` to `(ℚ(√D), ℓ)` with `D = ℓ² d_K`. -/
def negDiscrEquivImagQuadProd : {D : ℤ // IsNegDiscr D} ≃ ImagQuadSubfield × ℕ+ where
  toFun D :=
    let hD₀ := isNegDiscr_fundamentalDiscrPart D.2
    (⟨imagQuadField D.1.fundamentalDiscrPart, finrank_imagQuadField hD₀,
      isTotallyComplex_imagQuadField hD₀⟩,
     ⟨D.1.conductorPart, Int.conductorPart_pos D.2.isQuadraticDiscr D.2.lt_zero.ne⟩)
  invFun p :=
    let _ := imagQuadSubfieldNumberField p.1
    ⟨(p.2.val : ℤ) ^ 2 * NumberField.discr ↥p.1.1, isNegDiscr_sq_mul_discr p.1 p.2⟩
  left_inv D := by
    apply Subtype.ext
    dsimp only
    have hD₀ := isNegDiscr_fundamentalDiscrPart D.2
    have hfund := Int.isFundamentalDiscr_fundamentalDiscrPart D.2.lt_zero.ne
    let K : ImagQuadSubfield :=
      ⟨imagQuadField D.1.fundamentalDiscrPart, finrank_imagQuadField hD₀,
        isTotallyComplex_imagQuadField hD₀⟩
    let _ := imagQuadSubfieldNumberField K
    have hdiscr : NumberField.discr ↥K.1 = D.1.fundamentalDiscrPart :=
      discr_imagQuadField_of_isFundamentalDiscr hD₀ hfund
    change (D.1.conductorPart : ℤ) ^ 2 * NumberField.discr ↥K.1 = D.1
    rw [hdiscr, ← Int.eq_conductorPart_sq_mul_fundamentalDiscrPart
      D.2.isQuadraticDiscr D.2.lt_zero.ne]
  right_inv p := by
    rcases p with ⟨K, ℓ⟩
    let _ := imagQuadSubfieldNumberField K
    have hfund : (NumberField.discr ↥K.1).IsFundamentalDiscr :=
      (isNegDiscr_discr_of_imagQuadSubfield K).2
    obtain ⟨h1, h2⟩ := Int.eq_fundamentalDiscrPart_and_conductorPart_of_eq hfund ℓ.pos rfl
    apply Prod.ext
    · apply Subtype.ext
      dsimp only
      rw [← h1]
      exact imagQuadField_discr_eq K
    · apply PNat.eq
      exact h2.symm

theorem negDiscrEquivImagQuadProd_symm_val (p : ImagQuadSubfield × ℕ+) :
    (negDiscrEquivImagQuadProd.symm p).1 =
      let _ := imagQuadSubfieldNumberField p.1
      (p.2.val : ℤ) ^ 2 * NumberField.discr ↥p.1.1 :=
  (rfl)

theorem imagQuadField_eq_of_negDiscrEquivImagQuadProd (D : {D : ℤ // IsNegDiscr D}) :
    imagQuadField D.1 = (negDiscrEquivImagQuadProd D).1.1 := by
  dsimp only [negDiscrEquivImagQuadProd]
  have hD_eq := Int.eq_conductorPart_sq_mul_fundamentalDiscrPart D.2.isQuadraticDiscr D.2.lt_zero.ne
  have hpos := Int.conductorPart_pos D.2.isQuadraticDiscr D.2.lt_zero.ne
  conv_lhs => rw [hD_eq]
  exact imagQuadField_sq_mul hpos

theorem imagQuadMaxAbelian_eq_of_negDiscrEquivImagQuadProd (D : {D : ℤ // IsNegDiscr D}) :
    imagQuadMaxAbelian D.1 =
      (TauCeti.maximalAbelianExtension ↥(negDiscrEquivImagQuadProd D).1.1 ℂ).restrictScalars ℚ := by
  rw [imagQuadMaxAbelian_def]
  exact maximalAbelianExtension_congr (imagQuadField_eq_of_negDiscrEquivImagQuadProd D)

/-- There are only countably many imaginary quadratic subfields of `ℂ`. -/
theorem countable_imagQuadSubfield : Countable ImagQuadSubfield :=
  Function.Injective.countable (f := fun K : ImagQuadSubfield ↦
    let _ := imagQuadSubfieldNumberField K
    NumberField.discr ↥K.1) fun K₁ K₂ h ↦ Subtype.ext <| by
      have h1 := imagQuadField_discr_eq K₁
      have h2 := imagQuadField_discr_eq K₂
      rw [← h1, ← h2]
      exact congrArg imagQuadField h

private theorem sigma_subtype_ext {α β : Type*} {P : α → Set β} {a₁ a₂ : α}
    {x₁ : ↥(P a₁)} {x₂ : ↥(P a₂)} (ha : a₁ = a₂) (hx : x₁.1 = x₂.1) :
    (⟨a₁, x₁⟩ : Σ a, ↥(P a)) = ⟨a₂, x₂⟩ := by
  subst ha; cases x₁; cases x₂; simp only at hx; subst hx; rfl

private def cm1PMEquivSigmaDiscr :
    ↥cm1PM ≃ Σ D : {D : ℤ // IsNegDiscr D}, ↥(cmTildeH1PM D.1) where
  toFun x :=
    let h : ∃ D : {D : ℤ // IsNegDiscr D}, x.1 ∈ cmTildeH1PM D.1 :=
      Set.mem_iUnion.mp ((Set.ext_iff.mp cm1PM_eq_iUnion x.1).mp x.2)
    ⟨h.choose, ⟨x.1, h.choose_spec⟩⟩
  invFun p := ⟨p.2.1, (Set.ext_iff.mp cm1PM_eq_iUnion p.2.1).mpr (Set.mem_iUnion.mpr ⟨p.1, p.2.2⟩)⟩
  left_inv x := Subtype.ext rfl
  right_inv p := by
    rcases p with ⟨D, y⟩
    dsimp only
    let h : ∃ E : {E : ℤ // IsNegDiscr E}, y.1 ∈ cmTildeH1PM E.1 :=
      Set.mem_iUnion.mp ((Set.ext_iff.mp cm1PM_eq_iUnion y.1).mp
        ((Set.ext_iff.mp cm1PM_eq_iUnion y.1).mpr (Set.mem_iUnion.mpr ⟨D, y.2⟩)))
    have hDeq : h.choose = D := Subtype.ext <| by
      by_contra hne
      exact Set.disjoint_left.mp (disjoint_cmTildeH1PM hne) h.choose_spec y.2
    exact sigma_subtype_ext (P := fun E : {E : ℤ // IsNegDiscr E} ↦ cmTildeH1PM E.1) hDeq rfl

private def cmPMEquivSigmaDiscr :
    ↥cmPM ≃ Σ D : {D : ℤ // IsNegDiscr D}, ↥(cmTildeHPM D.1) where
  toFun x :=
    let h : ∃ D : {D : ℤ // IsNegDiscr D}, x.1 ∈ cmTildeHPM D.1 :=
      Set.mem_iUnion.mp ((Set.ext_iff.mp cmPM_eq_iUnion x.1).mp x.2)
    ⟨h.choose, ⟨x.1, h.choose_spec⟩⟩
  invFun p := ⟨p.2.1, (Set.ext_iff.mp cmPM_eq_iUnion p.2.1).mpr (Set.mem_iUnion.mpr ⟨p.1, p.2.2⟩)⟩
  left_inv x := Subtype.ext rfl
  right_inv p := by
    rcases p with ⟨D, y⟩
    dsimp only
    let h : ∃ E : {E : ℤ // IsNegDiscr E}, y.1 ∈ cmTildeHPM E.1 :=
      Set.mem_iUnion.mp ((Set.ext_iff.mp cmPM_eq_iUnion y.1).mp
        ((Set.ext_iff.mp cmPM_eq_iUnion y.1).mpr (Set.mem_iUnion.mpr ⟨D, y.2⟩)))
    have hDeq : h.choose = D := Subtype.ext <| by
      by_contra hne
      exact Set.disjoint_left.mp (disjoint_cmTildeHPM hne) h.choose_spec y.2
    exact sigma_subtype_ext (P := fun E : {E : ℤ // IsNegDiscr E} ↦ cmTildeHPM E.1) hDeq rfl

/-- Explicit Corollary 4.3 decomposition `CM₁± ≃ ⨆_{K, ℓ} Gal(K^{ab} / ℚ)`. -/
def cm1PMEquivSigmaGal :
    ↥cm1PM ≃
      Σ p : ImagQuadSubfield × ℕ+,
        Gal(↥((TauCeti.maximalAbelianExtension ↥p.1.1 ℂ).restrictScalars ℚ)/ℚ) :=
  let e1 : (Σ D : {D : ℤ // IsNegDiscr D}, ↥(cmTildeH1PM D.1)) ≃
      Σ D : {D : ℤ // IsNegDiscr D}, Gal(↥(imagQuadMaxAbelian D.1)/ℚ) :=
    Equiv.sigmaCongrRight fun D ↦ cmTildeH1EquivGalMaxAbelianRat D.1 D.2
  let e2 : (Σ D : {D : ℤ // IsNegDiscr D}, Gal(↥(imagQuadMaxAbelian D.1)/ℚ)) ≃
      Σ p : ImagQuadSubfield × ℕ+,
        Gal(↥(imagQuadMaxAbelian (negDiscrEquivImagQuadProd.symm p).1)/ℚ) :=
    (Equiv.sigmaCongrLeft negDiscrEquivImagQuadProd.symm).symm
  let e3 : (Σ p : ImagQuadSubfield × ℕ+,
        Gal(↥(imagQuadMaxAbelian (negDiscrEquivImagQuadProd.symm p).1)/ℚ)) ≃
      Σ p : ImagQuadSubfield × ℕ+,
        Gal(↥((TauCeti.maximalAbelianExtension ↥p.1.1 ℂ).restrictScalars ℚ)/ℚ) :=
    Equiv.sigmaCongrRight fun p ↦
      let _ := imagQuadSubfieldNumberField p.1
      (AlgEquiv.autCongr (IntermediateField.equivOfEq
        (imagQuadMaxAbelian_sq_mul_discr_eq p.1 p.2))).toEquiv
  cm1PMEquivSigmaDiscr.trans (e1.trans (e2.trans e3))

/-- Corollary 4.3 (first part): `CM₁± ≃ ⨆_{K, ℓ} Gal(K^{ab} / ℚ)`. -/
theorem cm1PM_decomp :
    Nonempty (↥cm1PM ≃
      Σ p : ImagQuadSubfield × ℕ+,
        Gal(↥((TauCeti.maximalAbelianExtension ↥p.1.1 ℂ).restrictScalars ℚ)/ℚ)) :=
  ⟨cm1PMEquivSigmaGal⟩

private def galRadInftyCongr {E₁ E₂ : IntermediateField ℚ ℂ} {t₁ t₂ : ℂ}
    (hE : E₁ = E₂) (ht : t₁ = t₂) :
    Gal(↥(radInftyFieldOverRat E₁ t₁)/↥(ratTransField t₁)) ≃*
      Gal(↥(radInftyFieldOverRat E₂ t₂)/↥(ratTransField t₂)) :=
  hE ▸ ht ▸ MulEquiv.refl _

/-- Explicit Corollary 4.3 decomposition `CM± ≃ ⨆_{K, ℓ} Gal(K^{ab}(t_{K,ℓ}^{1/∞}) / ℚ(t_{K,ℓ}))`
for any family of transcendental complex numbers `{t_{K, ℓ}}`. -/
def cmPMEquivSigmaGal {t : ImagQuadSubfield × ℕ+ → ℂ} (ht : ∀ p, Transcendental ℚ (t p)) :
    ↥cmPM ≃
      Σ p : ImagQuadSubfield × ℕ+,
        Gal(↥(radInftyFieldOverRat
            ((TauCeti.maximalAbelianExtension ↥p.1.1 ℂ).restrictScalars ℚ) (t p))/
          ↥(ratTransField (t p))) :=
  let e1 : (Σ D : {D : ℤ // IsNegDiscr D}, ↥(cmTildeHPM D.1)) ≃
      Σ D : {D : ℤ // IsNegDiscr D},
        Gal(↥(radInftyFieldOverRat (imagQuadMaxAbelian D.1)
            (t (negDiscrEquivImagQuadProd D)))/
          ↥(ratTransField (t (negDiscrEquivImagQuadProd D)))) :=
    Equiv.sigmaCongrRight fun D ↦
      cmTildeHEquivGalRadInftyRat D.1 D.2 (ht (negDiscrEquivImagQuadProd D))
  let e2 : (Σ D : {D : ℤ // IsNegDiscr D},
        Gal(↥(radInftyFieldOverRat (imagQuadMaxAbelian D.1)
            (t (negDiscrEquivImagQuadProd D)))/
          ↥(ratTransField (t (negDiscrEquivImagQuadProd D))))) ≃
      Σ p : ImagQuadSubfield × ℕ+,
        Gal(↥(radInftyFieldOverRat (imagQuadMaxAbelian (negDiscrEquivImagQuadProd.symm p).1)
            (t (negDiscrEquivImagQuadProd (negDiscrEquivImagQuadProd.symm p))))/
          ↥(ratTransField (t (negDiscrEquivImagQuadProd (negDiscrEquivImagQuadProd.symm p))))) :=
    (Equiv.sigmaCongrLeft negDiscrEquivImagQuadProd.symm).symm
  let e3 : (Σ p : ImagQuadSubfield × ℕ+,
        Gal(↥(radInftyFieldOverRat (imagQuadMaxAbelian (negDiscrEquivImagQuadProd.symm p).1)
            (t (negDiscrEquivImagQuadProd (negDiscrEquivImagQuadProd.symm p))))/
          ↥(ratTransField (t (negDiscrEquivImagQuadProd (negDiscrEquivImagQuadProd.symm p)))))) ≃
      Σ p : ImagQuadSubfield × ℕ+,
        Gal(↥(radInftyFieldOverRat
            ((TauCeti.maximalAbelianExtension ↥p.1.1 ℂ).restrictScalars ℚ) (t p))/
          ↥(ratTransField (t p))) :=
    Equiv.sigmaCongrRight fun p ↦
      let _ := imagQuadSubfieldNumberField p.1
      have hE : imagQuadMaxAbelian (negDiscrEquivImagQuadProd.symm p).1 =
          (TauCeti.maximalAbelianExtension ↥p.1.1 ℂ).restrictScalars ℚ := by
        rw [negDiscrEquivImagQuadProd_symm_val]
        exact imagQuadMaxAbelian_sq_mul_discr_eq p.1 p.2
      have ht' : t (negDiscrEquivImagQuadProd (negDiscrEquivImagQuadProd.symm p)) = t p :=
        congrArg t (negDiscrEquivImagQuadProd.apply_symm_apply p)
      (galRadInftyCongr hE ht').toEquiv
  cmPMEquivSigmaDiscr.trans (e1.trans (e2.trans e3))

/-- Corollary 4.3 (second part): `CM± ≃ ⨆_{K, ℓ} Gal(K^{ab}(t_{K,ℓ}^{1/∞}) / ℚ(t_{K,ℓ}))`
for any family of transcendental complex numbers `{t_{K, ℓ}}`. -/
theorem cmPM_decomp {t : ImagQuadSubfield × ℕ+ → ℂ} (ht : ∀ p, Transcendental ℚ (t p)) :
    Nonempty (↥cmPM ≃
      Σ p : ImagQuadSubfield × ℕ+,
        Gal(↥(radInftyFieldOverRat
            ((TauCeti.maximalAbelianExtension ↥p.1.1 ℂ).restrictScalars ℚ) (t p))/
          ↥(ratTransField (t p)))) :=
  ⟨cmPMEquivSigmaGal ht⟩

/-- Corollary 4.3 (with algebraically independent transcendental family): existence of an
algebraically independent transcendental family `{t_{K, ℓ}}` in `ℂ` and the resulting
decomposition of `CM±`. -/
theorem cmPM_decomp_algebraicIndependent :
    ∃ t : ImagQuadSubfield × ℕ+ → ℂ, AlgebraicIndependent ℚ t ∧
      (∀ p, Transcendental ℚ (t p)) ∧
      Nonempty (↥cmPM ≃
        Σ p : ImagQuadSubfield × ℕ+,
          Gal(↥(radInftyFieldOverRat
              ((TauCeti.maximalAbelianExtension ↥p.1.1 ℂ).restrictScalars ℚ) (t p))/
            ↥(ratTransField (t p)))) := by
  have : Countable ImagQuadSubfield := countable_imagQuadSubfield
  obtain ⟨t, hind, ht⟩ := exists_algebraicIndependent_complex (ImagQuadSubfield × ℕ+)
  exact ⟨t, hind, ht, cmPM_decomp ht⟩

end Corollary43

/-! ### Intended-Domain Non-Vacuity and Nontriviality Witnesses (`D = -7`) -/

section NonVacuity

private theorem negSeven_isNegDiscr : IsNegDiscr (-7) :=
  (isNegDiscr_iff).mpr ⟨by omega, Or.inr (by decide)⟩

private def negSevenFormOne : BinaryQuadraticForm ℤ := ⟨1, 1, 2⟩

private theorem negSevenFormOne_mem_definiteForms (N : ℕ) :
    negSevenFormOne ∈ definiteForms (-7) N := by
  have hprim : negSevenFormOne.IsPrimitive := by
    rw [BinaryQuadraticForm.isPrimitive_iff, BinaryQuadraticForm.content_def]
    decide
  have hdisc : negSevenFormOne.discrim = -7 := by
    rw [BinaryQuadraticForm.discrim_def, discrim]
    decide
  exact mem_definiteForms_iff.mpr ⟨hprim, hdisc, by decide, by simp [negSevenFormOne]⟩

private def negSevenUpperPoint : UpperLowerHalfPlane :=
  ofUpper
    (formRoot negSeven_isNegDiscr.lt_zero ⟨negSevenFormOne, negSevenFormOne_mem_definiteForms 1⟩)

private theorem negSevenUpperPoint_im_pos : 0 < negSevenUpperPoint.1.im := by
  rw [negSevenUpperPoint, coe_ofUpper]
  exact (formRoot negSeven_isNegDiscr.lt_zero _).2

private theorem negSevenUpperPoint_mem_cmHalfPlane (N : ℕ) :
    negSevenUpperPoint ∈ cmHalfPlane (-7) N := by
  let Q : ↥(signedDefiniteForms (-7) N) :=
    ⟨negSevenFormOne,
      mem_signedDefiniteForms_iff.mpr (Or.inl (negSevenFormOne_mem_definiteForms N))⟩
  have hval : signedFormPoint negSeven_isNegDiscr.lt_zero Q = negSevenUpperPoint := by
    rw [signedFormPoint_of_mem_definiteForms negSeven_isNegDiscr.lt_zero
      (negSevenFormOne_mem_definiteForms N), negSevenUpperPoint]
    congr 1
    apply UpperHalfPlane.ext
    rw [coe_formRoot, coe_formRoot]
  rw [← hval]
  exact signedFormPoint_mem_cmHalfPlane negSeven_isNegDiscr.lt_zero Q

private theorem conj_negSevenUpperPoint_mem_cmHalfPlane (N : ℕ) :
    conjHalfPlane negSevenUpperPoint ∈ cmHalfPlane (-7) N := by
  have hnegQ : -negSevenFormOne ∈ negDefiniteForms (-7) N := by
    rw [mem_negDefiniteForms_iff, neg_neg]
    exact negSevenFormOne_mem_definiteForms N
  let Q : ↥(signedDefiniteForms (-7) N) :=
    ⟨-negSevenFormOne, mem_signedDefiniteForms_iff.mpr (Or.inr (mem_negDefiniteForms_iff.mp hnegQ))⟩
  have hval : signedFormPoint negSeven_isNegDiscr.lt_zero Q = conjHalfPlane negSevenUpperPoint := by
    rw [signedFormPoint_of_mem_negDefiniteForms negSeven_isNegDiscr.lt_zero hnegQ,
      negSevenUpperPoint]
    congr 2
    apply UpperHalfPlane.ext
    rw [coe_formRoot, coe_formRoot]
    simp only [Q, neg_neg]
  rw [← hval]
  exact signedFormPoint_mem_cmHalfPlane negSeven_isNegDiscr.lt_zero Q

private def negSevenTildeHPos : ↥(cmTildeHPM (-7)) :=
  ⟨⟨fun N ↦ halfPlaneMk (Gamma N.val) negSevenUpperPoint, fun _ _ h ↦ coverShimuraYPM_mk h _⟩,
   (mem_cmTildeHPM_iff).mpr fun N ↦
     (mem_cmQuotSet_iff).mpr ⟨_, negSevenUpperPoint_mem_cmHalfPlane N.val, rfl⟩⟩

private def negSevenTildeHNeg : ↥(cmTildeHPM (-7)) :=
  ⟨⟨fun N ↦ halfPlaneMk (Gamma N.val) (conjHalfPlane negSevenUpperPoint),
    fun _ _ h ↦ coverShimuraYPM_mk h _⟩,
   (mem_cmTildeHPM_iff).mpr fun N ↦
     (mem_cmQuotSet_iff).mpr ⟨_, conj_negSevenUpperPoint_mem_cmHalfPlane N.val, rfl⟩⟩

private theorem forgetCMTildeHPM_negSeven_ne :
    forgetCMTildeHPM (-7) negSevenTildeHPos ≠ forgetCMTildeHPM (-7) negSevenTildeHNeg := by
  intro heq
  have hbot : (forgetCMTildeHPM (-7) negSevenTildeHPos).1.coord ⊥ =
      (forgetCMTildeHPM (-7) negSevenTildeHNeg).1.coord ⊥ :=
    congrArg (fun z : ↥(cmTildeH1PM (-7)) ↦ z.1.coord ⊥) heq
  rw [forgetCMTildeHPM_coord, forgetCMTildeHPM_coord] at hbot
  change forgetShimuraPM 1 (halfPlaneMk (Gamma 1) negSevenUpperPoint) =
    forgetShimuraPM 1 (halfPlaneMk (Gamma 1) (conjHalfPlane negSevenUpperPoint)) at hbot
  rw [forgetShimuraPM_mk, forgetShimuraPM_mk] at hbot
  obtain ⟨γ, -, hsmul⟩ := (halfPlaneMk_eq_iff (Gamma1 1)).mp hbot
  have him : 0 < (γ • conjHalfPlane negSevenUpperPoint).1.im := by
    rw [hsmul]
    exact negSevenUpperPoint_im_pos
  rw [im_sl2z_smul_pos_iff, coe_conjHalfPlane, Complex.conj_im] at him
  linarith [negSevenUpperPoint_im_pos]

/-- Non-vacuity and nontriviality witness for `CM(-7, H̃₁±)`. -/
theorem cmTildeH1PM_negSeven_nontrivial : Nontrivial ↥(cmTildeH1PM (-7)) :=
  ⟨⟨_, _, forgetCMTildeHPM_negSeven_ne⟩⟩

/-- Non-vacuity and nontriviality witness for `CM(-7, H̃±)`. -/
theorem cmTildeHPM_negSeven_nontrivial : Nontrivial ↥(cmTildeHPM (-7)) :=
  ⟨⟨negSevenTildeHPos, negSevenTildeHNeg,
    fun h ↦ forgetCMTildeHPM_negSeven_ne (congrArg (forgetCMTildeHPM (-7)) h)⟩⟩

/-- Non-vacuity and nontriviality witnesses for `CM₁±` and `CM±` (via `D = -7`). -/
theorem cm1PM_cmPM_nontrivial : Nontrivial ↥cm1PM ∧ Nontrivial ↥cmPM := by
  let f1 : ↥(cmTildeH1PM (-7)) → ↥cm1PM := fun x ↦
    ⟨x.1, (Set.ext_iff.mp cm1PM_eq_iUnion x.1).mpr
      (Set.mem_iUnion.mpr ⟨⟨-7, negSeven_isNegDiscr⟩, x.2⟩)⟩
  let f : ↥(cmTildeHPM (-7)) → ↥cmPM := fun x ↦
    ⟨x.1, (Set.ext_iff.mp cmPM_eq_iUnion x.1).mpr
      (Set.mem_iUnion.mpr ⟨⟨-7, negSeven_isNegDiscr⟩, x.2⟩)⟩
  have hf1 : Function.Injective f1 := fun _ _ h ↦ Subtype.ext (congrArg (fun z : ↥cm1PM ↦ z.1) h)
  have hf : Function.Injective f := fun _ _ h ↦ Subtype.ext (congrArg (fun z : ↥cmPM ↦ z.1) h)
  obtain ⟨a1, b1, h1⟩ := cmTildeH1PM_negSeven_nontrivial
  obtain ⟨a, b, h⟩ := cmTildeHPM_negSeven_nontrivial
  exact ⟨⟨⟨f1 a1, f1 b1, hf1.ne h1⟩⟩, ⟨⟨f a, f b, hf.ne h⟩⟩⟩

/-- Non-vacuity and nontriviality of `Gal(ℚ(√(-7))^{ab} / ℚ)` and
`Gal(ℚ(√(-7))^{ab}(t^{1/∞}) / ℚ(t))`. -/
theorem galMaxAbelian_and_radInfty_negSeven_nontrivial {t : ℂ} (ht : Transcendental ℚ t) :
    IsNegDiscr (-7) ∧
      Nontrivial (Gal(↥(imagQuadMaxAbelian (-7))/ℚ)) ∧
      Nontrivial (Gal(↥(radInftyFieldOverRat (imagQuadMaxAbelian (-7)) t)/↥(ratTransField t))) :=
  let h7 := negSeven_isNegDiscr
  have _ : Nontrivial ↥(cmTildeH1PM (-7)) := cmTildeH1PM_negSeven_nontrivial
  have _ : Nontrivial ↥(cmTildeHPM (-7)) := cmTildeHPM_negSeven_nontrivial
  ⟨h7,
   (cmTildeH1EquivGalMaxAbelianRat (-7) h7).symm.nontrivial,
   (cmTildeHEquivGalRadInftyRat (-7) h7 ht).symm.nontrivial⟩

end NonVacuity

end Papers.arxiv_2505_09163
