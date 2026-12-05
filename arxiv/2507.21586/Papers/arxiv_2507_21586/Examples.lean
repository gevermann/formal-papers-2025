module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weronika Buczyńska, Jarosław Buczyński,
   Maciej Gałązka, "Grassmann cactus variety and socle dimension", arXiv:2507.21586,
   https://arxiv.org/abs/2507.21586, DOI: https://doi.org/10.4064/ba250729-24-8. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Papers.arxiv_2507_21586.GrassmannCactus

import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.AlgebraicGeometry.Grassmannian.Proper
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine

/-!
# Intended-Domain Witnesses and Counterexample for the Proof Slip in Lemma 3.2

This module provides concrete non-degenerate intended-domain instantiations for the main theorems
of Buczyńska--Buczyński--Gałązka, *Grassmann cactus variety and socle dimension*
(`arXiv:2507.21586`), together with a compiling counterexample documenting a minor index typo in the
proof of Lemma 3.2 (`grassmann_cactus_and_socle.tex`, line 624):

1. **Non-Gorenstein fat point `FatPoint2 𝕜 = 𝕜 ⊕ (Fin 2 → 𝕜)` (`𝕜[x, y]/(x, y)^2`)**:
   - `FatPoint2 𝕜` is a local finite `𝕜`-algebra of degree `3` and socle dimension `2`, so
     `¬ IsLocalRing.IsGorensteinArtin (FatPoint2 𝕜)`.
   - Embedded into `ℙ(𝕜^3)` via `(1, x, y)`, it yields a finite closed subscheme `R ⊂ ℙ(𝕜^3)` of
     degree `3`, full linear span `⟨R⟩ = ⊤` (`dim ⟨R⟩ = 3`), and `¬ HasSocleDimLE 𝕜 _ 1`,
     jointly inhabiting all hypotheses of Lemma 2.1 (`hilbRedIsoProjSocle`), Lemma 3.2
     (`gr_linearSpan_eq_iUnion_deg_pred`), and Theorem 1.1 (`cactusVariety_eq_cactusVarietySocle`).
2. **Counterexample to the line-624 proof slip (`dim F = r - 1` vs `dim F = m - 1`)**:
   - Let `A₁ = FatPoint2 𝕜` (`deg 3`, `socdim = 2`) and `A₂ = TruncCubic 𝕜 = 𝕜[t]/(t^3)`
     (`deg 3`, `socdim = 1`), and consider `R = Spec (A₁ × A₂)` embedded into `ℙ(𝕜^4)` via
     the surjective affine-chart map sending `(e₁^*, e₂^*, e₃^*) ↦ ((x, 0), (y, 0), (0, 1 + t))`.
   - Then `R ⊂ ℙ(𝕜^4)` is a genuine finite closed subscheme (in every characteristic) with
     `r = deg R = 6`, `l = dim 𝔰₁ = 2 > 1 = k`, `m = dim ⟨R⟩ = 4`, and `dim ⟨Q⟩ = 2 = m - l`,
     placing `R` squarely in the final case of the proof of Lemma 3.2 (pairwise distinct
     hyperplanes `⟨R'_L⟩ ⊂ ⟨R⟩` containing `⟨Q⟩`).
   - Because `m = 4 < 5 = r - 1`, there exists **no** linear subspace `F ≤ ⟨R⟩` with
     `dim F = r - 1` (`lemma32_no_subspace_dim_r_sub_one`), whereas every `E ∈ Gr(1, ⟨R⟩)` is
     contained in a hyperplane `F ≤ ⟨R⟩` of dimension `m - 1 = 3` containing `⟨Q⟩`
     (`lemma32_exists_subspace_dim_m_sub_one`), confirming that `dim F = m - 1` is the intended
     dimension on line 624.

## Main declarations

* `Papers.arxiv_2507_21586.FatPoint2`,
  `Papers.arxiv_2507_21586.finrank_fatPoint2`,
  `Papers.arxiv_2507_21586.localSocleDim_fatPoint2`,
  `Papers.arxiv_2507_21586.not_isGorensteinArtin_fatPoint2`,
  `Papers.arxiv_2507_21586.fatPoint2Ideal`,
  `Papers.arxiv_2507_21586.fatPoint2_nonvacuity_witness`
* `Papers.arxiv_2507_21586.TruncCubic`,
  `Papers.arxiv_2507_21586.finrank_truncCubic`,
  `Papers.arxiv_2507_21586.localSocleDim_truncCubic`,
  `Papers.arxiv_2507_21586.counterexampleIdeal`,
  `Papers.arxiv_2507_21586.counterexample_degree`,
  `Papers.arxiv_2507_21586.counterexample_not_hasSocleDimLE_one`,
  `Papers.arxiv_2507_21586.counterexample_linearSpan_eq_top`,
  `Papers.arxiv_2507_21586.counterexample_quotient_linearSpan_finrank`,
  `Papers.arxiv_2507_21586.lemma32_no_subspace_dim_r_sub_one`,
  `Papers.arxiv_2507_21586.lemma32_exists_subspace_dim_m_sub_one`

## Source correspondence

* Non-vacuity witness for Lemma 2.1, Lemma 3.2, and Theorem 1.1: `FatPoint2`,
  `fatPoint2_nonvacuity_witness`.
* Counterexample and repair for the proof slip on line 624 of Lemma 3.2
  (`grassmann_cactus_and_socle.tex`): `TruncCubic`, `counterexampleIdeal`,
  `lemma32_no_subspace_dim_r_sub_one`, `lemma32_exists_subspace_dim_m_sub_one`.

## Formalization Notes

* Documents the minor proof slip on line 624 of `grassmann_cactus_and_socle.tex` (`dim F = r - 1`
  instead of `dim F = m - 1`); see `README.md#formalization-notes`.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry Module.Grassmannian Scheme.IdealSheafData

namespace Papers.arxiv_2507_21586

/-! ### 1. General Affine-Chart Closed Immersion Construction -/

section ChartImmersion

variable (𝕜 : Type u) [Field 𝕜] {n : ℕ}

/-- The `0`-th standard coordinate functional `e₀^* : (Fin (n + 1) → 𝕜) →ₗ[𝕜] 𝕜`. -/
noncomputable def stdCoordZero (n : ℕ) : Module.Dual 𝕜 (Fin (n + 1) → 𝕜) :=
  LinearMap.proj (0 : Fin (n + 1))

private noncomputable def evalLinearFromCoords {A : Type u} [CommRing A] [Algebra 𝕜 A]
    (vals : Fin n → A) : Module.Dual 𝕜 (Fin (n + 1) → 𝕜) →ₗ[𝕜] A :=
  { toFun := fun φ ↦
      algebraMap 𝕜 A (φ (Pi.single 0 1)) +
        ∑ i : Fin n, φ (Pi.single i.succ 1) • vals i
    map_add' := fun φ ψ ↦ by
      simp [map_add, add_smul, Finset.sum_add_distrib]
      ring
    map_smul' := fun c φ ↦ by
      simp only [LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul,
        ← Algebra.smul_def, smul_add, Finset.smul_sum, mul_smul] }

private theorem evalLinearFromCoords_stdCoordZero {A : Type u} [CommRing A] [Algebra 𝕜 A]
    (vals : Fin n → A) :
    evalLinearFromCoords 𝕜 vals (stdCoordZero 𝕜 n) = 1 := by
  simp only [evalLinearFromCoords, LinearMap.coe_mk, AddHom.coe_mk, stdCoordZero,
    LinearMap.proj_apply]
  have h0 : Pi.single (M := fun _ : Fin (n + 1) ↦ 𝕜) (0 : Fin (n + 1)) (1 : 𝕜) 0 = 1 :=
    Pi.single_eq_same _ _
  rw [h0, map_one]
  simp

private theorem evalLinearFromCoords_projSucc {A : Type u} [CommRing A] [Algebra 𝕜 A]
    (vals : Fin n → A) (j : Fin n) :
    evalLinearFromCoords 𝕜 vals (LinearMap.proj j.succ) = vals j := by
  simp only [evalLinearFromCoords, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.proj_apply]
  have h0 : Pi.single (M := fun _ : Fin (n + 1) ↦ 𝕜) (0 : Fin (n + 1)) (1 : 𝕜) j.succ = 0 :=
    Pi.single_eq_of_ne (Fin.succ_ne_zero j) _
  rw [h0, map_zero, zero_add]
  have hsum : ∀ i : Fin n,
      Pi.single (M := fun _ : Fin (n + 1) ↦ 𝕜) i.succ (1 : 𝕜) j.succ • vals i =
      if i = j then vals j else 0 := fun i ↦ by
    by_cases h : i = j
    · subst h; simp [Pi.single_eq_same]
    · simp [h]
  simp [hsum]

/-- The `𝕜`-algebra homomorphism `ChartAlgebra 𝕜 (fun _ : Fin 1 ↦ stdCoordZero 𝕜 n) →ₐ[𝕜] A`
sending the `j`-th affine coordinate `universalLinearMap (proj j.succ) 0` to `vals j`. -/
noncomputable def chartAlgHomOfCoords {A : Type u} [CommRing A] [Algebra 𝕜 A]
    (vals : Fin n → A) :
    ChartAlgebra 𝕜 (fun _ : Fin 1 ↦ stdCoordZero 𝕜 n) →ₐ[𝕜] A :=
  (ChartAlgebra.homEquiv 𝕜 (fun _ : Fin 1 ↦ stdCoordZero 𝕜 n)).symm
    ⟨LinearMap.pi (fun _ : Fin 1 ↦ evalLinearFromCoords 𝕜 vals), fun i ↦ by
      fin_cases i; ext j; fin_cases j
      simp [evalLinearFromCoords_stdCoordZero]⟩

/-- `chartAlgHomOfCoords 𝕜 vals` evaluates `universalLinearMap φ 0` as
`φ(e₀) • 1 + ∑ j, φ(e_{j+1}) • vals j`. -/
@[simp]
theorem chartAlgHomOfCoords_universal {A : Type u} [CommRing A] [Algebra 𝕜 A]
    (vals : Fin n → A) (φ : Module.Dual 𝕜 (Fin (n + 1) → 𝕜)) :
    chartAlgHomOfCoords 𝕜 vals
        (ChartAlgebra.universalLinearMap 𝕜 (fun _ : Fin 1 ↦ stdCoordZero 𝕜 n) φ 0) =
      algebraMap 𝕜 A (φ (Pi.single 0 1)) + ∑ i : Fin n, φ (Pi.single i.succ 1) • vals i := by
  change (ChartAlgebra.homEquiv 𝕜 (fun _ : Fin 1 ↦ stdCoordZero 𝕜 n)).symm _
    (ChartAlgebra.universalLinearMap 𝕜 (fun _ : Fin 1 ↦ stdCoordZero 𝕜 n) φ 0) = _
  rw [ChartAlgebra.homEquiv_symm_apply_universalLinearMap]
  rfl

/-- `chartAlgHomOfCoords 𝕜 vals` sends the `(j + 1)`-th affine coordinate to `vals j`. -/
theorem chartAlgHomOfCoords_projSucc {A : Type u} [CommRing A] [Algebra 𝕜 A]
    (vals : Fin n → A) (j : Fin n) :
    chartAlgHomOfCoords 𝕜 vals
        (ChartAlgebra.universalLinearMap 𝕜 (fun _ : Fin 1 ↦ stdCoordZero 𝕜 n)
          (LinearMap.proj j.succ) 0) = vals j := by
  change (ChartAlgebra.homEquiv 𝕜 (fun _ : Fin 1 ↦ stdCoordZero 𝕜 n)).symm _
    (ChartAlgebra.universalLinearMap 𝕜 (fun _ : Fin 1 ↦ stdCoordZero 𝕜 n)
      (LinearMap.proj j.succ) 0) = _
  rw [ChartAlgebra.homEquiv_symm_apply_universalLinearMap]
  exact evalLinearFromCoords_projSucc 𝕜 vals j

/-- The scheme morphism `Spec A ⟶ ℙ(𝕜^{n+1})` factoring through the standard affine chart
`D_+(e₀^*)` via `chartAlgHomOfCoords 𝕜 vals`. -/
noncomputable def specToProjOfCoords {A : Type u} [CommRing A] [Algebra 𝕜 A]
    (vals : Fin n → A) : Spec (.of A) ⟶ projSpace 𝕜 (Fin (n + 1) → 𝕜) :=
  Spec.map (CommRingCat.ofHom (chartAlgHomOfCoords 𝕜 vals : _ →+* A)) ≫
    Module.Grassmannian.chartι 𝕜 (fun _ : Fin 1 ↦ stdCoordZero 𝕜 n)

private theorem specToProjOfCoords_eq_toSchemeHom {A : Type u} [CommRing A] [Algebra 𝕜 A]
    (vals : Fin n → A) :
    specToProjOfCoords 𝕜 vals =
      toSchemeHom (Module.Grassmannian.chartHomEquiv 𝕜
        (fun _ : Fin 1 ↦ stdCoordZero 𝕜 n) A (chartAlgHomOfCoords 𝕜 vals)).1 := by
  rw [specToProjOfCoords, Module.Grassmannian.toSchemeHom_chartHomEquiv]

private theorem specToProjOfCoords_toSpec {A : Type u} [CommRing A] [Algebra 𝕜 A]
    (vals : Fin n → A) :
    specToProjOfCoords 𝕜 vals ≫ projSpaceToSpec 𝕜 (Fin (n + 1) → 𝕜) =
      Spec.map (CommRingCat.ofHom (algebraMap 𝕜 A)) := by
  rw [specToProjOfCoords_eq_toSchemeHom]
  exact Module.Grassmannian.toSchemeHom_toSpec _

private theorem isClosedImmersion_specToProjOfCoords {A : Type u} [CommRing A] [Algebra 𝕜 A]
    [Module.Finite 𝕜 A] (vals : Fin n → A)
    (hsurj : Function.Surjective (chartAlgHomOfCoords 𝕜 vals)) :
    IsClosedImmersion (specToProjOfCoords 𝕜 vals) := by
  have hcl : IsClosedImmersion
      (Spec.map (CommRingCat.ofHom (chartAlgHomOfCoords 𝕜 vals :
        ChartAlgebra 𝕜 (fun _ : Fin 1 ↦ stdCoordZero 𝕜 n) →+* A))) :=
    IsClosedImmersion.spec_of_surjective _ hsurj
  have himm : IsImmersion (specToProjOfCoords 𝕜 vals) := by
    unfold specToProjOfCoords; infer_instance
  have hfin_comp : IsFinite
      (specToProjOfCoords 𝕜 vals ≫ projSpaceToSpec 𝕜 (Fin (n + 1) → 𝕜)) := by
    rw [specToProjOfCoords_toSpec, AlgebraicGeometry.IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.2 inferInstance
  have : IsSeparated (projSpaceToSpec 𝕜 (Fin (n + 1) → 𝕜)) :=
    inferInstanceAs (IsSeparated (Module.Grassmannian.toSpec 𝕜
      (Module.Dual 𝕜 (Fin (n + 1) → 𝕜)) 1))
  have hfin : IsFinite (specToProjOfCoords 𝕜 vals) :=
    IsFinite.of_comp _ (projSpaceToSpec 𝕜 (Fin (n + 1) → 𝕜))
  exact (IsClosedImmersion.iff_isFinite_and_mono _).2 ⟨hfin, inferInstance⟩

private theorem mem_vanishingLinearForms_ker_specToProjOfCoords {A : Type u} [CommRing A]
    [Algebra 𝕜 A] (vals : Fin n → A) (φ : Module.Dual 𝕜 (Fin (n + 1) → 𝕜)) :
    φ ∈ vanishingLinearForms (specToProjOfCoords 𝕜 vals).ker ↔
      algebraMap 𝕜 A (φ (Pi.single 0 1)) + ∑ i : Fin n, φ (Pi.single i.succ 1) • vals i = 0 := by
  rw [mem_vanishingLinearForms_iff, specToProjOfCoords_eq_toSchemeHom,
    Module.Grassmannian.schemeSubmoduleVanishingLocus_le_ker_toSchemeHom_iff,
    Module.Grassmannian.submoduleVanishingIdeal_eq_bot_iff_forall_tmul_mem]
  constructor
  · intro h
    have hmem := h φ (Submodule.mem_span_singleton_self φ)
    rw [Module.Grassmannian.toSubmodule_chartHomEquiv_apply, LinearMap.mem_ker] at hmem
    have h0 := congrFun hmem 0
    simp only [LinearMap.liftBaseChange_tmul, one_smul, LinearMap.comp_apply,
      LinearMap.compLeft_apply, Pi.zero_apply] at h0
    simpa [chartAlgHomOfCoords_universal] using h0
  · intro h0 m hm
    rcases Submodule.mem_span_singleton.1 hm with ⟨c, rfl⟩
    rw [Module.Grassmannian.toSubmodule_chartHomEquiv_apply, LinearMap.mem_ker]
    ext idx; fin_cases idx
    simp only [LinearMap.liftBaseChange_tmul, one_smul, LinearMap.comp_apply,
      LinearMap.compLeft_apply, map_smul, Pi.smul_apply, Pi.zero_apply]
    change c • chartAlgHomOfCoords 𝕜 vals
      (ChartAlgebra.universalLinearMap 𝕜 (fun _ : Fin 1 ↦ stdCoordZero 𝕜 n) φ 0) = 0
    rw [chartAlgHomOfCoords_universal, h0, smul_zero]

private noncomputable def isoSubschemeOfCoords {A : Type u} [CommRing A] [Algebra 𝕜 A]
    [Module.Finite 𝕜 A] (vals : Fin n → A)
    (hsurj : Function.Surjective (chartAlgHomOfCoords 𝕜 vals)) :
    Spec (.of A) ≅ (specToProjOfCoords 𝕜 vals).ker.subscheme := by
  have : IsClosedImmersion (specToProjOfCoords 𝕜 vals) :=
    isClosedImmersion_specToProjOfCoords 𝕜 vals hsurj
  have hker : (specToProjOfCoords 𝕜 vals).ker.subschemeι.ker = (specToProjOfCoords 𝕜 vals).ker :=
    ker_subschemeι _
  have : IsIso (IsClosedImmersion.lift (specToProjOfCoords 𝕜 vals).ker.subschemeι
      (specToProjOfCoords 𝕜 vals) hker.le) :=
    IsClosedImmersion.isIso_lift _ _ hker
  exact asIso (IsClosedImmersion.lift (specToProjOfCoords 𝕜 vals).ker.subschemeι
    (specToProjOfCoords 𝕜 vals) hker.le)

private theorem isoSubschemeOfCoords_hom_subschemeι {A : Type u} [CommRing A] [Algebra 𝕜 A]
    [Module.Finite 𝕜 A] (vals : Fin n → A)
    (hsurj : Function.Surjective (chartAlgHomOfCoords 𝕜 vals)) :
    (isoSubschemeOfCoords 𝕜 vals hsurj).hom ≫ (specToProjOfCoords 𝕜 vals).ker.subschemeι =
      specToProjOfCoords 𝕜 vals :=
  IsClosedImmersion.lift_fac _ _ _

private theorem isFinite_ker_specToProjOfCoords {A : Type u} [CommRing A] [Algebra 𝕜 A]
    [Module.Finite 𝕜 A] (vals : Fin n → A)
    (hsurj : Function.Surjective (chartAlgHomOfCoords 𝕜 vals)) :
    IsFinite ((specToProjOfCoords 𝕜 vals).ker.subschemeι ≫
      projSpaceToSpec 𝕜 (Fin (n + 1) → 𝕜)) := by
  have hcomp : (specToProjOfCoords 𝕜 vals).ker.subschemeι ≫ projSpaceToSpec 𝕜 (Fin (n + 1) → 𝕜) =
      (isoSubschemeOfCoords 𝕜 vals hsurj).inv ≫ Spec.map (CommRingCat.ofHom (algebraMap 𝕜 A)) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, isoSubschemeOfCoords_hom_subschemeι,
      specToProjOfCoords_toSpec]
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap 𝕜 A))) := by
    rw [AlgebraicGeometry.IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.2 inferInstance
  rw [hcomp]; infer_instance

private theorem schemeDegree_ker_specToProjOfCoords {A : Type u} [CommRing A] [Algebra 𝕜 A]
    [Module.Finite 𝕜 A] (vals : Fin n → A)
    (hsurj : Function.Surjective (chartAlgHomOfCoords 𝕜 vals)) :
    schemeDegree 𝕜 ((specToProjOfCoords 𝕜 vals).ker.subschemeι ≫
        projSpaceToSpec 𝕜 (Fin (n + 1) → 𝕜)) =
      Module.finrank 𝕜 A := by
  rw [← schemeDegree_comp_of_isIso 𝕜 (isoSubschemeOfCoords 𝕜 vals hsurj).hom, ← Category.assoc,
    isoSubschemeOfCoords_hom_subschemeι, specToProjOfCoords_toSpec, schemeDegree_specMap]

private theorem linearSpan_eq_top_of_vanishing_eq_bot {V : Type u} [AddCommGroup V] [Module 𝕜 V]
    {I : (projSpace 𝕜 V).IdealSheafData} (h : vanishingLinearForms I = ⊥) :
    linearSpan I = ⊤ := by
  rw [linearSpan_def, h, eq_top_iff]
  intro v _
  rw [Submodule.mem_dualCoannihilator]
  intro φ hφ
  rw [(Submodule.mem_bot 𝕜).1 hφ, LinearMap.zero_apply]

end ChartImmersion

/-! ### 2. Non-Gorenstein Fat Point `FatPoint2 𝕜 ≅ 𝕜[x, y]/(x, y)^2` -/

section FatPoint

variable (𝕜 : Type u) [Field 𝕜]

/-- The `3`-dimensional local `𝕜`-algebra `𝕜[x, y]/(x, y)^2`, realized canonically as the trivial
square-zero extension `TrivSqZeroExt 𝕜 (Fin 2 → 𝕜)`. -/
def FatPoint2 : Type u :=
  TrivSqZeroExt 𝕜 (Fin 2 → 𝕜)

omit [Field 𝕜] in
/-- Definitional expansion of `FatPoint2 𝕜`. -/
theorem FatPoint2_def : FatPoint2 𝕜 = TrivSqZeroExt 𝕜 (Fin 2 → 𝕜) := (rfl)

/-- `CommRing` structure on `FatPoint2 𝕜`. -/
noncomputable instance instCommRingFatPoint2 : CommRing (FatPoint2 𝕜) :=
  inferInstanceAs (CommRing (TrivSqZeroExt 𝕜 (Fin 2 → 𝕜)))

/-- `𝕜`-algebra structure on `FatPoint2 𝕜`. -/
noncomputable instance instAlgebraFatPoint2 : Algebra 𝕜 (FatPoint2 𝕜) :=
  inferInstanceAs (Algebra 𝕜 (TrivSqZeroExt 𝕜 (Fin 2 → 𝕜)))

/-- `FatPoint2 𝕜` is a local ring. -/
noncomputable instance instIsLocalRingFatPoint2 : IsLocalRing (FatPoint2 𝕜) :=
  inferInstanceAs (IsLocalRing (TrivSqZeroExt 𝕜 (Fin 2 → 𝕜)))

/-- Canonical `𝕜`-algebra isomorphism `FatPoint2 𝕜 ≃ₐ[𝕜] TrivSqZeroExt 𝕜 (Fin 2 → 𝕜)`. -/
noncomputable def fatPoint2Equiv : FatPoint2 𝕜 ≃ₐ[𝕜] TrivSqZeroExt 𝕜 (Fin 2 → 𝕜) :=
  AlgEquiv.refl

/-- `FatPoint2 𝕜` is finite-dimensional over `𝕜`. -/
instance finite_fatPoint2 : Module.Finite 𝕜 (FatPoint2 𝕜) := by
  have he : FatPoint2 𝕜 ≃ₗ[𝕜] 𝕜 × (Fin 2 → 𝕜) :=
    (fatPoint2Equiv 𝕜).toLinearEquiv.trans
      { toFun := fun z ↦ (z.fst, z.snd)
        invFun := fun p ↦ TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
        left_inv := fun z ↦ by ext <;> simp
        right_inv := fun p ↦ by ext <;> simp
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
  exact Module.Finite.equiv he.symm

/-- `dim_𝕜 (FatPoint2 𝕜) = 3`. -/
theorem finrank_fatPoint2 : Module.finrank 𝕜 (FatPoint2 𝕜) = 3 := by
  have he : FatPoint2 𝕜 ≃ₗ[𝕜] 𝕜 × (Fin 2 → 𝕜) :=
    (fatPoint2Equiv 𝕜).toLinearEquiv.trans
      { toFun := fun z ↦ (z.fst, z.snd)
        invFun := fun p ↦ TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
        left_inv := fun z ↦ by ext <;> simp
        right_inv := fun p ↦ by ext <;> simp
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
  rw [he.finrank_eq, Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]

/-- The socle of `FatPoint2 𝕜` is the `2`-dimensional maximal ideal `0 ⊕ 𝕜^2`. -/
theorem localSocle_fatPoint2 :
    localSocle 𝕜 (FatPoint2 𝕜) =
      LinearMap.range
        ((fatPoint2Equiv 𝕜).symm.toLinearMap.comp (TrivSqZeroExt.inrHom 𝕜 (Fin 2 → 𝕜))) := by
  ext z
  rw [mem_localSocle_iff, LinearMap.mem_range]
  constructor
  · intro hz
    have h0 := hz ((fatPoint2Equiv 𝕜).symm (TrivSqZeroExt.inr (Pi.single 0 1)))
      ((TrivSqZeroExt.mem_maximalIdeal_iff_fst_eq_zero).2 rfl)
    have hfst : (fatPoint2Equiv 𝕜 z).fst = 0 := by
      have hs := congrFun (congrArg (fun w ↦ (fatPoint2Equiv 𝕜 w).snd) h0) 0
      simpa using hs
    refine ⟨(fatPoint2Equiv 𝕜 z).snd, ?_⟩
    apply (fatPoint2Equiv 𝕜).injective
    ext <;> simp [hfst]
  · rintro ⟨v, rfl⟩ m hm
    have hmf : (fatPoint2Equiv 𝕜 m).fst = 0 :=
      (TrivSqZeroExt.mem_maximalIdeal_iff_fst_eq_zero).1 hm
    apply (fatPoint2Equiv 𝕜).injective
    ext <;> simp [hmf]

/-- `localSocleDim 𝕜 (FatPoint2 𝕜) = 2`. -/
theorem localSocleDim_fatPoint2 : localSocleDim 𝕜 (FatPoint2 𝕜) = 2 := by
  rw [localSocleDim_def, localSocle_fatPoint2]
  exact (LinearEquiv.ofInjective
    ((fatPoint2Equiv 𝕜).symm.toLinearMap.comp (TrivSqZeroExt.inrHom 𝕜 (Fin 2 → 𝕜)))
    ((fatPoint2Equiv 𝕜).symm.injective.comp TrivSqZeroExt.inr_injective)).finrank_eq.symm.trans
    (Module.finrank_fin_fun 𝕜)

/-- `FatPoint2 𝕜` is **not** Gorenstein Artinian (its socle dimension is `2 > 1`). -/
theorem not_isGorensteinArtin_fatPoint2 [IsAlgClosed 𝕜] :
    ¬ IsLocalRing.IsGorensteinArtin (FatPoint2 𝕜) := by
  rw [← localSocleDim_le_one_iff_isGorensteinArtin 𝕜, localSocleDim_fatPoint2]
  omega

/-- The affine coordinates `(x, y)` on `FatPoint2 𝕜` embedding `Spec (FatPoint2 𝕜) ↪ ℙ(𝕜^3)`. -/
noncomputable def fatPoint2Coords : Fin 2 → FatPoint2 𝕜 :=
  fun i ↦ (fatPoint2Equiv 𝕜).symm (TrivSqZeroExt.inr (Pi.single i 1))

private theorem chartAlgHomOfCoords_fatPoint2_surjective :
    Function.Surjective (chartAlgHomOfCoords 𝕜 (fatPoint2Coords 𝕜)) := by
  intro z
  let X0 : ChartAlgebra 𝕜 (fun _ : Fin 1 ↦ stdCoordZero 𝕜 2) :=
    ChartAlgebra.universalLinearMap 𝕜 (fun _ : Fin 1 ↦ stdCoordZero 𝕜 2)
      (LinearMap.proj (1 : Fin 3)) 0
  let X1 : ChartAlgebra 𝕜 (fun _ : Fin 1 ↦ stdCoordZero 𝕜 2) :=
    ChartAlgebra.universalLinearMap 𝕜 (fun _ : Fin 1 ↦ stdCoordZero 𝕜 2)
      (LinearMap.proj (2 : Fin 3)) 0
  refine ⟨algebraMap 𝕜 _ (fatPoint2Equiv 𝕜 z).fst +
    (fatPoint2Equiv 𝕜 z).snd 0 • X0 + (fatPoint2Equiv 𝕜 z).snd 1 • X1, ?_⟩
  rw [map_add, map_add, AlgHom.commutes, map_smul, map_smul]
  have hX0 : chartAlgHomOfCoords 𝕜 (fatPoint2Coords 𝕜) X0 = fatPoint2Coords 𝕜 0 :=
    chartAlgHomOfCoords_projSucc 𝕜 (fatPoint2Coords 𝕜) 0
  have hX1 : chartAlgHomOfCoords 𝕜 (fatPoint2Coords 𝕜) X1 = fatPoint2Coords 𝕜 1 :=
    chartAlgHomOfCoords_projSucc 𝕜 (fatPoint2Coords 𝕜) 1
  rw [hX0, hX1]
  apply (fatPoint2Equiv 𝕜).injective
  ext i
  · simp [fatPoint2Coords, TrivSqZeroExt.algebraMap_eq_inl]
  · fin_cases i <;> simp [fatPoint2Coords, TrivSqZeroExt.algebraMap_eq_inl]

/-- The ideal sheaf on `ℙ(𝕜^3)` of the embedded fat point `Spec (𝕜[x, y]/(x, y)^2) ↪ ℙ(𝕜^3)`. -/
noncomputable def fatPoint2Ideal : (projSpace 𝕜 (Fin 3 → 𝕜)).IdealSheafData :=
  (specToProjOfCoords 𝕜 (fatPoint2Coords 𝕜)).ker

/-- **Joint intended-domain non-vacuity witness** for Lemma 2.1, Lemma 3.2, and Theorem 1.1:
the fat point `Spec (𝕜[x, y]/(x, y)^2) ↪ ℙ(𝕜^3)` is a genuine finite closed subscheme of degree
`3`, full linear span `⟨R⟩ = ⊤` (`dim ⟨R⟩ = 3`), and socle dimension `> 1` (`¬ HasSocleDimLE _ 1`),
witnessing every hypothesis of Lemma 3.2 (`k = 1`) and showing that every point of `ℙ(𝕜^3)` lies in
`cactusOpen 3 1 (𝟙 _) = cactusOpenSocle 3 1 (𝟙 _)`. -/
theorem fatPoint2_nonvacuity_witness [IsAlgClosed 𝕜] :
    let I := fatPoint2Ideal 𝕜
    IsFinite (I.subschemeι ≫ projSpaceToSpec 𝕜 (Fin 3 → 𝕜)) ∧
    schemeDegree 𝕜 (I.subschemeι ≫ projSpaceToSpec 𝕜 (Fin 3 → 𝕜)) = 3 ∧
    ¬ HasSocleDimLE 𝕜 (I.subschemeι ≫ projSpaceToSpec 𝕜 (Fin 3 → 𝕜)) 1 ∧
    linearSpan I = ⊤ ∧
    ∀ E : Grassmannian 𝕜 1 (Fin 3 → 𝕜),
      E ∈ cactusOpenSocle 3 1 (𝟙 (projSpace 𝕜 (Fin 3 → 𝕜))) := by
  have hsurj := chartAlgHomOfCoords_fatPoint2_surjective 𝕜
  have hfin : IsFinite ((fatPoint2Ideal 𝕜).subschemeι ≫ projSpaceToSpec 𝕜 (Fin 3 → 𝕜)) :=
    isFinite_ker_specToProjOfCoords 𝕜 (fatPoint2Coords 𝕜) hsurj
  have hdeg :
      schemeDegree 𝕜 ((fatPoint2Ideal 𝕜).subschemeι ≫ projSpaceToSpec 𝕜 (Fin 3 → 𝕜)) = 3 := by
    rw [fatPoint2Ideal, schemeDegree_ker_specToProjOfCoords 𝕜 (fatPoint2Coords 𝕜) hsurj,
      finrank_fatPoint2]
  have hsoc :
      ¬ HasSocleDimLE 𝕜 ((fatPoint2Ideal 𝕜).subschemeι ≫ projSpaceToSpec 𝕜 (Fin 3 → 𝕜)) 1 := by
    intro h
    have hspec : HasSocleDimLE 𝕜 (Spec.map (CommRingCat.ofHom (algebraMap 𝕜 (FatPoint2 𝕜)))) 1 := by
      have h1 := (hasSocleDimLE_comp_of_isIso 𝕜
        (isoSubschemeOfCoords 𝕜 (fatPoint2Coords 𝕜) hsurj).hom
        ((specToProjOfCoords 𝕜 (fatPoint2Coords 𝕜)).ker.subschemeι ≫
          projSpaceToSpec 𝕜 (Fin 3 → 𝕜)) 1).2 h
      have hcomp : (isoSubschemeOfCoords 𝕜 (fatPoint2Coords 𝕜) hsurj).hom ≫
          (specToProjOfCoords 𝕜 (fatPoint2Coords 𝕜)).ker.subschemeι ≫
            projSpaceToSpec 𝕜 (Fin 3 → 𝕜) =
          Spec.map (CommRingCat.ofHom (algebraMap 𝕜 (FatPoint2 𝕜))) := by
        rw [← Category.assoc, isoSubschemeOfCoords_hom_subschemeι, specToProjOfCoords_toSpec]
      rwa [hcomp] at h1
    have hle := (hasSocleDimLE_specMap_local 𝕜 (FatPoint2 𝕜) 1).1 hspec
    rw [localSocleDim_fatPoint2] at hle
    omega
  have hspan : linearSpan (fatPoint2Ideal 𝕜) = ⊤ := by
    refine linearSpan_eq_top_of_vanishing_eq_bot 𝕜 ?_
    rw [eq_bot_iff]; intro φ hφ
    rw [Submodule.mem_bot]
    rw [fatPoint2Ideal, mem_vanishingLinearForms_ker_specToProjOfCoords] at hφ
    have h0 : φ (Pi.single 0 1) = 0 := by
      have hf := congrArg (fun w ↦ (fatPoint2Equiv 𝕜 w).fst) hφ
      simpa [fatPoint2Coords, Fin.sum_univ_two, TrivSqZeroExt.algebraMap_eq_inl] using hf
    have h1 : φ (Pi.single 1 1) = 0 := by
      have hs := congrFun (congrArg (fun w ↦ (fatPoint2Equiv 𝕜 w).snd) hφ) 0
      simpa [fatPoint2Coords, Fin.sum_univ_two, TrivSqZeroExt.algebraMap_eq_inl] using hs
    have h2 : φ (Pi.single 2 1) = 0 := by
      have hs := congrFun (congrArg (fun w ↦ (fatPoint2Equiv 𝕜 w).snd) hφ) 1
      simpa [fatPoint2Coords, Fin.sum_univ_two, TrivSqZeroExt.algebraMap_eq_inl] using hs
    apply LinearMap.ext; intro v
    have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [hv]
    simp [map_add, map_smul, h0, h1, h2]
  refine ⟨hfin, hdeg, hsoc, hspan, fun E ↦ ?_⟩
  rw [← cactusOpen_eq_cactusOpenSocle, mem_cactusOpen_iff]
  refine ⟨fatPoint2Ideal 𝕜, ?_, ?_, ?_⟩
  · rw [isFiniteSubscheme_iff, subschemeToSpec_def, Category.id_comp]; exact hfin
  · rw [subschemeToSpec_def, Category.id_comp, hdeg]
  · rw [subschemeLinearSpan_id, hspan]; exact le_top

end FatPoint

/-! ### 3. Counterexample to the Line-624 Proof Slip (`dim F = r - 1` vs `dim F = m - 1`) -/

section Lemma32Counterexample

variable (𝕜 : Type u) [Field 𝕜]

/-- The truncated cubic polynomial algebra `𝕜[t] / (t^3)` (local, `dim = 3`, `socdim = 1`). -/
def TruncCubic : Type u :=
  Polynomial 𝕜 ⧸ Ideal.span {(Polynomial.X : Polynomial 𝕜) ^ 3}

/-- Definitional expansion of `TruncCubic 𝕜`. -/
theorem TruncCubic_def :
    TruncCubic 𝕜 = (Polynomial 𝕜 ⧸ Ideal.span {(Polynomial.X : Polynomial 𝕜) ^ 3}) := (rfl)

/-- `CommRing` structure on `TruncCubic 𝕜 = 𝕜[t]/(t^3)`. -/
noncomputable instance instCommRingTruncCubic : CommRing (TruncCubic 𝕜) :=
  inferInstanceAs (CommRing (Polynomial 𝕜 ⧸ Ideal.span {(Polynomial.X : Polynomial 𝕜) ^ 3}))

/-- `𝕜`-algebra structure on `TruncCubic 𝕜 = 𝕜[t]/(t^3)`. -/
noncomputable instance instAlgebraTruncCubic : Algebra 𝕜 (TruncCubic 𝕜) :=
  inferInstanceAs (Algebra 𝕜 (Polynomial 𝕜 ⧸ Ideal.span {(Polynomial.X : Polynomial 𝕜) ^ 3}))

/-- Canonical `𝕜`-algebra isomorphism `TruncCubic 𝕜 ≃ₐ[𝕜] 𝕜[t]/(t^3)`. -/
noncomputable def truncCubicQuotEquiv :
    TruncCubic 𝕜 ≃ₐ[𝕜] (Polynomial 𝕜 ⧸ Ideal.span {(Polynomial.X : Polynomial 𝕜) ^ 3}) :=
  AlgEquiv.refl

/-- The distinguished nilpotent generator `t̄ ∈ TruncCubic 𝕜 = 𝕜[t]/(t^3)`. -/
noncomputable def truncCubicT : TruncCubic 𝕜 :=
  (truncCubicQuotEquiv 𝕜).symm
    (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial 𝕜) ^ 3}) Polynomial.X)

/-- `(truncCubicT 𝕜) ^ 3 = 0`. -/
@[simp]
theorem truncCubicT_pow_three : (truncCubicT 𝕜) ^ 3 = 0 := by
  apply (truncCubicQuotEquiv 𝕜).injective
  rw [map_pow, map_zero, truncCubicT, AlgEquiv.apply_symm_apply, ← map_pow,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

private theorem mem_span_X_pow_three_iff (p : Polynomial 𝕜) :
    p ∈ Ideal.span {(Polynomial.X : Polynomial 𝕜) ^ 3} ↔
      p.coeff 0 = 0 ∧ p.coeff 1 = 0 ∧ p.coeff 2 = 0 := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp [Polynomial.coeff_X_pow_mul']
  · rintro ⟨h0, h1, h2⟩
    refine ⟨p.divX.divX.divX, ?_⟩
    ext n
    rcases n with _ | _ | _ | m
    · simp [h0]
    · rw [h1, Polynomial.coeff_X_pow_mul']; simp
    · rw [h2, Polynomial.coeff_X_pow_mul']; simp
    · simp [Polynomial.coeff_X_pow_mul', Polynomial.coeff_divX]

private noncomputable def truncCubicLinearEquivAux :
    (Polynomial 𝕜 ⧸ Ideal.span {(Polynomial.X : Polynomial 𝕜) ^ 3}) ≃ₗ[𝕜] (Fin 3 → 𝕜) := by
  let I : Ideal (Polynomial 𝕜) := Ideal.span {(Polynomial.X : Polynomial 𝕜) ^ 3}
  let toFun : (Polynomial 𝕜 ⧸ I) →ₗ[𝕜] (Fin 3 → 𝕜) :=
    Submodule.liftQ (I.restrictScalars 𝕜)
      { toFun := fun p i ↦ p.coeff i.1
        map_add' := fun p q ↦ by ext i; simp
        map_smul' := fun c p ↦ by ext i; simp }
      (fun p hp ↦ by
        have h := (mem_span_X_pow_three_iff 𝕜 p).1 hp
        rw [LinearMap.mem_ker]; ext i; fin_cases i <;> simp [h])
  let invFun : (Fin 3 → 𝕜) →ₗ[𝕜] (Polynomial 𝕜 ⧸ I) :=
    { toFun := fun v ↦
        algebraMap 𝕜 (Polynomial 𝕜 ⧸ I) (v 0) +
          v 1 • Ideal.Quotient.mk I Polynomial.X +
          v 2 • (Ideal.Quotient.mk I Polynomial.X) ^ 2
      map_add' := fun u v ↦ by
        simp only [Pi.add_apply, map_add, add_smul]
        ring
      map_smul' := fun c v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul, ← Algebra.smul_def,
          smul_add, mul_smul] }
  refine LinearEquiv.ofLinearMap toFun invFun ?_ ?_
  · apply LinearMap.ext; intro v
    ext i
    have hmk : invFun v = Ideal.Quotient.mk I
        (Polynomial.C (v 0) + Polynomial.C (v 1) * Polynomial.X +
          Polynomial.C (v 2) * Polynomial.X ^ 2) := by
      change algebraMap 𝕜 (Polynomial 𝕜 ⧸ I) (v 0) + v 1 • Ideal.Quotient.mk I Polynomial.X +
        v 2 • (Ideal.Quotient.mk I Polynomial.X) ^ 2 = _
      simp [Algebra.smul_def]
      rfl
    change toFun (invFun v) i = v i
    rw [hmk]
    change (Polynomial.C (v 0) + Polynomial.C (v 1) * Polynomial.X +
      Polynomial.C (v 2) * Polynomial.X ^ 2).coeff i.1 = v i
    fin_cases i <;> simp [Polynomial.coeff_X]
  · apply LinearMap.ext; intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change invFun (fun i : Fin 3 ↦ p.coeff i.1) = Ideal.Quotient.mk I p
    have hmk : invFun (fun i : Fin 3 ↦ p.coeff i.1) = Ideal.Quotient.mk I
        (Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X +
          Polynomial.C (p.coeff 2) * Polynomial.X ^ 2) := by
      change algebraMap 𝕜 (Polynomial 𝕜 ⧸ I) (p.coeff 0) +
        p.coeff 1 • Ideal.Quotient.mk I Polynomial.X +
        p.coeff 2 • (Ideal.Quotient.mk I Polynomial.X) ^ 2 = _
      simp [Algebra.smul_def]
      rfl
    rw [hmk, Ideal.Quotient.eq, mem_span_X_pow_three_iff]
    simp [Polynomial.coeff_X]

/-- Linear equivalence `TruncCubic 𝕜 ≃ₗ[𝕜] Fin 3 → 𝕜` sending `a + bt + ct^2 ↦ (a, b, c)`. -/
noncomputable def truncCubicLinearEquiv : TruncCubic 𝕜 ≃ₗ[𝕜] (Fin 3 → 𝕜) :=
  (truncCubicQuotEquiv 𝕜).toLinearEquiv.trans (truncCubicLinearEquivAux 𝕜)

private theorem truncCubicLinearEquiv_symm_apply (v : Fin 3 → 𝕜) :
    (truncCubicLinearEquiv 𝕜).symm v =
      algebraMap 𝕜 (TruncCubic 𝕜) (v 0) +
        v 1 • truncCubicT 𝕜 + v 2 • (truncCubicT 𝕜) ^ 2 := by
  apply (truncCubicQuotEquiv 𝕜).injective
  simp only [truncCubicLinearEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    AlgEquiv.apply_symm_apply, map_add, AlgEquiv.commutes, map_smul, map_pow, truncCubicT]
  rfl

private theorem truncCubicLinearEquiv_apply_mk (p : Polynomial 𝕜) (i : Fin 3) :
    truncCubicLinearEquiv 𝕜
        ((truncCubicQuotEquiv 𝕜).symm
          (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial 𝕜) ^ 3}) p)) i =
      p.coeff i.1 := by
  simp only [truncCubicLinearEquiv, LinearEquiv.trans_apply, AlgEquiv.coe_toLinearEquiv,
    AlgEquiv.apply_symm_apply]
  rfl

private theorem truncCubicLinearEquiv_one (i : Fin 3) :
    truncCubicLinearEquiv 𝕜 1 i = (1 : Polynomial 𝕜).coeff i.1 := by
  have h1 : (1 : TruncCubic 𝕜) = (truncCubicQuotEquiv 𝕜).symm
      (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial 𝕜) ^ 3}) 1) := by
    apply (truncCubicQuotEquiv 𝕜).injective; simp
  rw [h1, truncCubicLinearEquiv_apply_mk]

private theorem truncCubicLinearEquiv_t (i : Fin 3) :
    truncCubicLinearEquiv 𝕜 (truncCubicT 𝕜) i = (Polynomial.X : Polynomial 𝕜).coeff i.1 :=
  truncCubicLinearEquiv_apply_mk 𝕜 Polynomial.X i

private theorem truncCubicLinearEquiv_t_sq (i : Fin 3) :
    truncCubicLinearEquiv 𝕜 ((truncCubicT 𝕜) ^ 2) i =
      ((Polynomial.X : Polynomial 𝕜) ^ 2).coeff i.1 := by
  have h2 : (truncCubicT 𝕜) ^ 2 = (truncCubicQuotEquiv 𝕜).symm
      (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial 𝕜) ^ 3}) (Polynomial.X ^ 2)) := by
    apply (truncCubicQuotEquiv 𝕜).injective
    simp [truncCubicT]
  rw [h2, truncCubicLinearEquiv_apply_mk]

/-- `TruncCubic 𝕜` is finite-dimensional over `𝕜`. -/
instance finite_truncCubic : Module.Finite 𝕜 (TruncCubic 𝕜) :=
  Module.Finite.equiv (truncCubicLinearEquiv 𝕜).symm

/-- `dim_𝕜 (TruncCubic 𝕜) = 3`. -/
theorem finrank_truncCubic : Module.finrank 𝕜 (TruncCubic 𝕜) = 3 := by
  rw [(truncCubicLinearEquiv 𝕜).finrank_eq, Module.finrank_fin_fun]

private theorem truncCubic_eq_decomp (x : TruncCubic 𝕜) :
    x = algebraMap 𝕜 (TruncCubic 𝕜) (truncCubicLinearEquiv 𝕜 x 0) +
      truncCubicLinearEquiv 𝕜 x 1 • truncCubicT 𝕜 +
      truncCubicLinearEquiv 𝕜 x 2 • (truncCubicT 𝕜) ^ 2 := by
  rw [← truncCubicLinearEquiv_symm_apply, LinearEquiv.symm_apply_apply]

private theorem truncCubic_isUnit_iff (x : TruncCubic 𝕜) :
    IsUnit x ↔ truncCubicLinearEquiv 𝕜 x 0 ≠ 0 := by
  set a := truncCubicLinearEquiv 𝕜 x 0
  set b := truncCubicLinearEquiv 𝕜 x 1
  set c := truncCubicLinearEquiv 𝕜 x 2
  have hx : x = algebraMap 𝕜 (TruncCubic 𝕜) a + b • truncCubicT 𝕜 + c • (truncCubicT 𝕜) ^ 2 :=
    truncCubic_eq_decomp 𝕜 x
  constructor
  · rintro ⟨u, hu_eq⟩ ha
    have hnil : x ^ 3 = 0 := by
      have hx' : x = b • truncCubicT 𝕜 + c • (truncCubicT 𝕜) ^ 2 := by
        rw [hx, ha, map_zero, zero_add]
      rw [hx']
      have ht3 : (truncCubicT 𝕜) ^ 3 = 0 := truncCubicT_pow_three 𝕜
      calc (b • truncCubicT 𝕜 + c • (truncCubicT 𝕜) ^ 2) ^ 3
          = (truncCubicT 𝕜) ^ 3 * (algebraMap 𝕜 _ b + c • truncCubicT 𝕜) ^ 3 := by
            simp only [Algebra.smul_def]; ring
        _ = 0 := by rw [ht3, zero_mul]
    rw [← hu_eq] at hnil
    have h1 : (1 : TruncCubic 𝕜) = 0 := by
      have := congrArg (fun y ↦ y * ((u⁻¹ : (TruncCubic 𝕜)ˣ) : TruncCubic 𝕜) ^ 3) hnil
      simp only [zero_mul, ← mul_pow, Units.mul_inv, one_pow] at this
      exact this
    have h01 := congrArg (fun y ↦ truncCubicLinearEquiv 𝕜 y 0) h1
    rw [truncCubicLinearEquiv_one, map_zero, Pi.zero_apply] at h01
    simp at h01
  · intro ha
    let n : TruncCubic 𝕜 := b • truncCubicT 𝕜 + c • (truncCubicT 𝕜) ^ 2
    have hn3 : n ^ 3 = 0 := by
      dsimp only [n]
      have ht3 : (truncCubicT 𝕜) ^ 3 = 0 := truncCubicT_pow_three 𝕜
      calc (b • truncCubicT 𝕜 + c • (truncCubicT 𝕜) ^ 2) ^ 3
          = (truncCubicT 𝕜) ^ 3 * (algebraMap 𝕜 _ b + c • truncCubicT 𝕜) ^ 3 := by
            simp only [Algebra.smul_def]; ring
        _ = 0 := by rw [ht3, zero_mul]
    let inv : TruncCubic 𝕜 :=
      algebraMap 𝕜 _ a⁻¹ - algebraMap 𝕜 _ (a⁻¹ ^ 2) * n + algebraMap 𝕜 _ (a⁻¹ ^ 3) * n ^ 2
    refine isUnit_iff_exists_inv.2 ⟨inv, ?_⟩
    have hx' : x = algebraMap 𝕜 _ a + n := by rw [hx, add_assoc]
    rw [hx']
    dsimp only [inv]
    have hmul : (algebraMap 𝕜 (TruncCubic 𝕜) a + n) *
          (algebraMap 𝕜 _ a⁻¹ - algebraMap 𝕜 _ (a⁻¹ ^ 2) * n + algebraMap 𝕜 _ (a⁻¹ ^ 3) * n ^ 2) =
        algebraMap 𝕜 _ (a * a⁻¹) +
          algebraMap 𝕜 _ (a⁻¹ - a * a⁻¹ ^ 2) * n +
          algebraMap 𝕜 _ (a * a⁻¹ ^ 3 - a⁻¹ ^ 2) * n ^ 2 +
          algebraMap 𝕜 _ (a⁻¹ ^ 3) * n ^ 3 := by
      simp only [map_sub, map_mul]; ring
    rw [hmul, hn3, mul_zero, add_zero, mul_inv_cancel₀ ha, map_one]
    have h1 : a⁻¹ - a * a⁻¹ ^ 2 = 0 := by field_simp; ring
    have h2 : a * a⁻¹ ^ 3 - a⁻¹ ^ 2 = 0 := by field_simp; ring
    rw [h1, h2, map_zero, zero_mul, zero_mul, add_zero, add_zero]

/-- `TruncCubic 𝕜 = 𝕜[t]/(t^3)` is a local ring. -/
instance isLocalRing_truncCubic : IsLocalRing (TruncCubic 𝕜) := by
  have : Nontrivial (TruncCubic 𝕜) := ⟨⟨1, 0, fun h ↦ by
    have h01 := congrArg (fun z ↦ truncCubicLinearEquiv 𝕜 z 0) h
    rw [truncCubicLinearEquiv_one, map_zero, Pi.zero_apply] at h01
    simp at h01⟩⟩
  refine IsLocalRing.of_nonunits_add fun {x y} hx hy hxy ↦ ?_
  rw [mem_nonunits_iff, truncCubic_isUnit_iff, not_not] at hx hy
  rw [truncCubic_isUnit_iff, map_add, Pi.add_apply, hx, hy, add_zero] at hxy
  exact hxy rfl

/-- `localSocleDim 𝕜 (TruncCubic 𝕜) = 1` (the socle is spanned by `t^2`). -/
theorem localSocleDim_truncCubic : localSocleDim 𝕜 (TruncCubic 𝕜) = 1 := by
  rw [localSocleDim_def]
  have hsoc : localSocle 𝕜 (TruncCubic 𝕜) = Submodule.span 𝕜 {(truncCubicT 𝕜) ^ 2} := by
    ext x
    rw [mem_localSocle_iff, Submodule.mem_span_singleton]
    have hx := truncCubic_eq_decomp 𝕜 x
    constructor
    · intro h
      have ht_mem : truncCubicT 𝕜 ∈ IsLocalRing.maximalIdeal (TruncCubic 𝕜) := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, truncCubic_isUnit_iff, not_not,
          truncCubicLinearEquiv_t]
        simp
      have hxt : x * truncCubicT 𝕜 = 0 := by
        rw [mul_comm]; exact h (truncCubicT 𝕜) ht_mem
      have hmul : x * truncCubicT 𝕜 =
          truncCubicLinearEquiv 𝕜 x 0 • truncCubicT 𝕜 +
            truncCubicLinearEquiv 𝕜 x 1 • (truncCubicT 𝕜) ^ 2 := by
        conv_lhs => rw [hx]
        have ht3 := truncCubicT_pow_three 𝕜
        simp only [Algebra.smul_def]
        calc (algebraMap 𝕜 _ (truncCubicLinearEquiv 𝕜 x 0) +
              algebraMap 𝕜 _ (truncCubicLinearEquiv 𝕜 x 1) * truncCubicT 𝕜 +
              algebraMap 𝕜 _ (truncCubicLinearEquiv 𝕜 x 2) * (truncCubicT 𝕜) ^ 2) * truncCubicT 𝕜
            = algebraMap 𝕜 _ (truncCubicLinearEquiv 𝕜 x 0) * truncCubicT 𝕜 +
              algebraMap 𝕜 _ (truncCubicLinearEquiv 𝕜 x 1) * (truncCubicT 𝕜) ^ 2 +
              algebraMap 𝕜 _ (truncCubicLinearEquiv 𝕜 x 2) * (truncCubicT 𝕜) ^ 3 := by ring
          _ = _ := by rw [ht3, mul_zero, add_zero]
      rw [hmul] at hxt
      have h0 : truncCubicLinearEquiv 𝕜 x 0 = 0 := by
        have h1 := congrArg (fun z ↦ truncCubicLinearEquiv 𝕜 z 1) hxt
        rw [map_add, map_smul, map_smul, map_zero, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
          Pi.zero_apply, truncCubicLinearEquiv_t, truncCubicLinearEquiv_t_sq] at h1
        simpa [Polynomial.coeff_X_pow] using h1
      have h1 : truncCubicLinearEquiv 𝕜 x 1 = 0 := by
        have h2 := congrArg (fun z ↦ truncCubicLinearEquiv 𝕜 z 2) hxt
        rw [map_add, map_smul, map_smul, map_zero, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
          Pi.zero_apply, truncCubicLinearEquiv_t, truncCubicLinearEquiv_t_sq] at h2
        simpa [Polynomial.coeff_X, Polynomial.coeff_X_pow] using h2
      refine ⟨truncCubicLinearEquiv 𝕜 x 2, ?_⟩
      conv_rhs => rw [hx]
      rw [h0, h1, map_zero, zero_smul, zero_add, zero_add]
    · rintro ⟨c, rfl⟩ m hm
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, truncCubic_isUnit_iff, not_not] at hm
      have hm_eq := truncCubic_eq_decomp 𝕜 m
      rw [hm, map_zero, zero_add] at hm_eq
      rw [hm_eq]
      have ht3 := truncCubicT_pow_three 𝕜
      simp only [Algebra.smul_def]
      calc (algebraMap 𝕜 _ (truncCubicLinearEquiv 𝕜 m 1) * truncCubicT 𝕜 +
            algebraMap 𝕜 _ (truncCubicLinearEquiv 𝕜 m 2) * (truncCubicT 𝕜) ^ 2) *
            (algebraMap 𝕜 _ c * (truncCubicT 𝕜) ^ 2)
          = algebraMap 𝕜 _ c *
              (algebraMap 𝕜 _ (truncCubicLinearEquiv 𝕜 m 1) +
                algebraMap 𝕜 _ (truncCubicLinearEquiv 𝕜 m 2) * truncCubicT 𝕜) *
              (truncCubicT 𝕜) ^ 3 := by ring
        _ = 0 := by rw [ht3, mul_zero]
  have ht2_ne : (truncCubicT 𝕜) ^ 2 ≠ 0 := by
    intro h
    have h2 := congrArg (fun z ↦ truncCubicLinearEquiv 𝕜 z 2) h
    rw [truncCubicLinearEquiv_t_sq, map_zero, Pi.zero_apply] at h2
    simp [Polynomial.coeff_X_pow] at h2
  rw [hsoc]
  exact finrank_span_singleton ht2_ne

/-- The degree-`6` algebra `FatPoint2 𝕜 × TruncCubic 𝕜 = 𝕜[x, y]/(x, y)^2 × 𝕜[t]/(t^3)`. -/
abbrev CounterexampleAlg : Type u :=
  FatPoint2 𝕜 × TruncCubic 𝕜

/-- Affine coordinates `((x, 0), (y, 0), (0, 1 + t))` embedding
`Spec (CounterexampleAlg 𝕜) ↪ ℙ(𝕜^4)`. -/
noncomputable def counterexampleCoords : Fin 3 → CounterexampleAlg 𝕜
  | ⟨0, _⟩ => ((fatPoint2Equiv 𝕜).symm (TrivSqZeroExt.inr (Pi.single 0 1)), 0)
  | ⟨1, _⟩ => ((fatPoint2Equiv 𝕜).symm (TrivSqZeroExt.inr (Pi.single 1 1)), 0)
  | ⟨2, _⟩ => (0, 1 + truncCubicT 𝕜)

private theorem chartAlgHomOfCoords_counterexample_surjective :
    Function.Surjective (chartAlgHomOfCoords 𝕜 (counterexampleCoords 𝕜)) := by
  let g := chartAlgHomOfCoords 𝕜 (counterexampleCoords 𝕜)
  let X1 : ChartAlgebra 𝕜 (fun _ : Fin 1 ↦ stdCoordZero 𝕜 3) :=
    ChartAlgebra.universalLinearMap 𝕜 (fun _ : Fin 1 ↦ stdCoordZero 𝕜 3)
      (LinearMap.proj (1 : Fin 4)) 0
  let X2 : ChartAlgebra 𝕜 (fun _ : Fin 1 ↦ stdCoordZero 𝕜 3) :=
    ChartAlgebra.universalLinearMap 𝕜 (fun _ : Fin 1 ↦ stdCoordZero 𝕜 3)
      (LinearMap.proj (2 : Fin 4)) 0
  let X3 : ChartAlgebra 𝕜 (fun _ : Fin 1 ↦ stdCoordZero 𝕜 3) :=
    ChartAlgebra.universalLinearMap 𝕜 (fun _ : Fin 1 ↦ stdCoordZero 𝕜 3)
      (LinearMap.proj (3 : Fin 4)) 0
  have hX1 : g X1 = ((fatPoint2Equiv 𝕜).symm (TrivSqZeroExt.inr (Pi.single 0 1)), 0) :=
    chartAlgHomOfCoords_projSucc 𝕜 (counterexampleCoords 𝕜) 0
  have hX2 : g X2 = ((fatPoint2Equiv 𝕜).symm (TrivSqZeroExt.inr (Pi.single 1 1)), 0) :=
    chartAlgHomOfCoords_projSucc 𝕜 (counterexampleCoords 𝕜) 1
  have hX3 : g X3 = (0, 1 + truncCubicT 𝕜) :=
    chartAlgHomOfCoords_projSucc 𝕜 (counterexampleCoords 𝕜) 2
  -- Key characteristic-free idempotent: in `𝕜[t]/(t^3)`, `(1 + t)(3 - 3(1 + t) + (1 + t)^2) = 1`.
  let E2 : ChartAlgebra 𝕜 (fun _ : Fin 1 ↦ stdCoordZero 𝕜 3) :=
    X3 * (3 - 3 * X3 + X3 ^ 2)
  have hE2 : g E2 = (0, 1) := by
    dsimp only [E2]
    rw [map_mul, map_add, map_sub, map_mul, map_pow, map_ofNat, hX3]
    apply Prod.ext
    · simp
    · change (1 + truncCubicT 𝕜) *
        (3 - 3 * (1 + truncCubicT 𝕜) + (1 + truncCubicT 𝕜) ^ 2) = 1
      have ht3 := truncCubicT_pow_three 𝕜
      calc (1 + truncCubicT 𝕜) *
            (3 - 3 * (1 + truncCubicT 𝕜) + (1 + truncCubicT 𝕜) ^ 2)
          = 1 + (truncCubicT 𝕜) ^ 3 := by ring
        _ = 1 := by rw [ht3, add_zero]
  let E1 : ChartAlgebra 𝕜 (fun _ : Fin 1 ↦ stdCoordZero 𝕜 3) := 1 - E2
  have hE1 : g E1 = (1, 0) := by
    dsimp only [E1]; rw [map_sub, map_one, hE2]; apply Prod.ext <;> simp
  let T : ChartAlgebra 𝕜 (fun _ : Fin 1 ↦ stdCoordZero 𝕜 3) := X3 - E2
  have hT : g T = (0, truncCubicT 𝕜) := by
    dsimp only [T]; rw [map_sub, hX3, hE2]; apply Prod.ext <;> simp
  have hT2 : g (T ^ 2) = (0, (truncCubicT 𝕜) ^ 2) := by
    rw [map_pow, hT]; apply Prod.ext <;> simp
  intro ⟨z, w⟩
  let w0 := truncCubicLinearEquiv 𝕜 w 0
  let w1 := truncCubicLinearEquiv 𝕜 w 1
  let w2 := truncCubicLinearEquiv 𝕜 w 2
  refine ⟨(fatPoint2Equiv 𝕜 z).fst • E1 + (fatPoint2Equiv 𝕜 z).snd 0 • X1 +
    (fatPoint2Equiv 𝕜 z).snd 1 • X2 + w0 • E2 + w1 • T + w2 • T ^ 2, ?_⟩
  change g ((fatPoint2Equiv 𝕜 z).fst • E1 + (fatPoint2Equiv 𝕜 z).snd 0 • X1 +
    (fatPoint2Equiv 𝕜 z).snd 1 • X2 + w0 • E2 + w1 • T + w2 • T ^ 2) = (z, w)
  rw [map_add, map_add, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    map_smul, map_smul, hE1, hX1, hX2, hE2, hT, hT2]
  apply Prod.ext
  · apply (fatPoint2Equiv 𝕜).injective
    ext i
    · simp
    · fin_cases i <;> simp
  · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, add_zero, zero_add]
    have hw := truncCubic_eq_decomp 𝕜 w
    simpa [w0, w1, w2, Algebra.smul_def] using hw.symm

/-- The closed subscheme `R = Spec (𝕜[x, y]/(x, y)^2 × 𝕜[t]/(t^3)) ⊂ ℙ(𝕜^4)` realizing the
counterexample to the line-624 `dim F = r - 1` slip in the proof of Lemma 3.2. -/
noncomputable def counterexampleIdeal : (projSpace 𝕜 (Fin 4 → 𝕜)).IdealSheafData :=
  (specToProjOfCoords 𝕜 (counterexampleCoords 𝕜)).ker

/-- `counterexampleIdeal 𝕜` is finite over `Spec 𝕜`. -/
instance isFinite_counterexampleIdeal :
    IsFinite ((counterexampleIdeal 𝕜).subschemeι ≫ projSpaceToSpec 𝕜 (Fin 4 → 𝕜)) :=
  isFinite_ker_specToProjOfCoords 𝕜 (counterexampleCoords 𝕜)
    (chartAlgHomOfCoords_counterexample_surjective 𝕜)

/-- The counterexample subscheme `R ⊂ ℙ(𝕜^4)` has degree `r = 6`. -/
theorem counterexample_degree :
    schemeDegree 𝕜 ((counterexampleIdeal 𝕜).subschemeι ≫ projSpaceToSpec 𝕜 (Fin 4 → 𝕜)) = 6 := by
  rw [counterexampleIdeal, schemeDegree_ker_specToProjOfCoords 𝕜 (counterexampleCoords 𝕜)
    (chartAlgHomOfCoords_counterexample_surjective 𝕜), Module.finrank_prod,
    finrank_fatPoint2, finrank_truncCubic]

/-- The counterexample subscheme `R ⊂ ℙ(𝕜^4)` fails `HasSocleDimLE 𝕜 _ 1` (`l = 2 > 1 = k`). -/
theorem counterexample_not_hasSocleDimLE_one :
    ¬ HasSocleDimLE 𝕜 ((counterexampleIdeal 𝕜).subschemeι ≫ projSpaceToSpec 𝕜 (Fin 4 → 𝕜)) 1 := by
  intro h
  have hsurj := chartAlgHomOfCoords_counterexample_surjective 𝕜
  let fProd := Spec.map (CommRingCat.ofHom (algebraMap 𝕜 (CounterexampleAlg 𝕜)))
  let fFat := Spec.map (CommRingCat.ofHom (algebraMap 𝕜 (FatPoint2 𝕜)))
  have hspec : HasSocleDimLE 𝕜 fProd 1 := by
    have h1 := (hasSocleDimLE_comp_of_isIso 𝕜
      (isoSubschemeOfCoords 𝕜 (counterexampleCoords 𝕜) hsurj).hom
      ((specToProjOfCoords 𝕜 (counterexampleCoords 𝕜)).ker.subschemeι ≫
        projSpaceToSpec 𝕜 (Fin 4 → 𝕜)) 1).2 h
    have hcomp : (isoSubschemeOfCoords 𝕜 (counterexampleCoords 𝕜) hsurj).hom ≫
        (specToProjOfCoords 𝕜 (counterexampleCoords 𝕜)).ker.subschemeι ≫
          projSpaceToSpec 𝕜 (Fin 4 → 𝕜) = fProd := by
      rw [← Category.assoc, isoSubschemeOfCoords_hom_subschemeι, specToProjOfCoords_toSpec]
    rwa [hcomp] at h1
  let fstHom : Spec (.of (FatPoint2 𝕜)) ⟶ Spec (.of (CounterexampleAlg 𝕜)) :=
    Spec.map (CommRingCat.ofHom (RingHom.fst (FatPoint2 𝕜) (TruncCubic 𝕜)))
  have hopen : IsOpenImmersion fstHom := by
    have heq : coprod.inl ≫ AlgebraicGeometry.coprodSpec (FatPoint2 𝕜) (TruncCubic 𝕜) = fstHom :=
      AlgebraicGeometry.coprodSpec_inl (FatPoint2 𝕜) (TruncCubic 𝕜)
    rw [← heq]; infer_instance
  have hcomp : fstHom ≫ fProd = fFat := by
    dsimp only [fstHom, fProd, fFat]; rw [← Spec.map_comp]; rfl
  have hfat : HasSocleDimLE 𝕜 fFat 1 := by
    rw [hasSocleDimLE_iff]
    intro x
    let := schemeStalkAlgebra 𝕜 fProd (fstHom x)
    let := schemeStalkAlgebra 𝕜 fFat x
    have hstalk_eq :
        localSocleDim 𝕜 ((Spec (.of (CounterexampleAlg 𝕜))).presheaf.stalk (fstHom x)) =
          localSocleDim 𝕜 ((Spec (.of (FatPoint2 𝕜))).presheaf.stalk x) :=
      localSocleDim_eq_of_algEquiv 𝕜
        { (asIso (fstHom.stalkMap x)).commRingCatIsoToRingEquiv with
          commutes' := fun c ↦ by
            have hgerm : (Spec (.of (CounterexampleAlg 𝕜))).presheaf.germ ⊤ (fstHom x) trivial ≫
                fstHom.stalkMap x =
                fstHom.appTop ≫ (Spec (.of (FatPoint2 𝕜))).presheaf.germ ⊤ x trivial := by
              simpa [Scheme.Hom.appTop] using fstHom.germ_stalkMap ⊤ x trivial
            have h1 := congrArg (fun g : Γ(Spec (.of (CounterexampleAlg 𝕜)), ⊤) ⟶
                (Spec (.of (FatPoint2 𝕜))).presheaf.stalk x ↦
              g.hom (fProd.appTop.hom ((Scheme.ΓSpecIso (.of 𝕜)).inv.hom c))) hgerm
            have h2 : fstHom.appTop.hom (fProd.appTop.hom ((Scheme.ΓSpecIso (.of 𝕜)).inv.hom c)) =
                fFat.appTop.hom ((Scheme.ΓSpecIso (.of 𝕜)).inv.hom c) := by
              rw [← hcomp, Scheme.Hom.comp_appTop]; rfl
            change (fstHom.stalkMap x).hom (((Spec (.of (CounterexampleAlg 𝕜))).presheaf.germ ⊤
                (fstHom x) trivial).hom (fProd.appTop.hom ((Scheme.ΓSpecIso (.of 𝕜)).inv.hom c))) =
              ((Spec (.of (FatPoint2 𝕜))).presheaf.germ ⊤ x trivial).hom
                (fFat.appTop.hom ((Scheme.ΓSpecIso (.of 𝕜)).inv.hom c))
            simpa only [CommRingCat.hom_comp, RingHom.comp_apply, h2] using h1 }
    rw [← hstalk_eq]
    exact (hasSocleDimLE_iff 𝕜 fProd 1).1 hspec (fstHom x)
  have hle := (hasSocleDimLE_specMap_local 𝕜 (FatPoint2 𝕜) 1).1 hfat
  rw [localSocleDim_fatPoint2] at hle
  omega

/-- The counterexample subscheme `R ⊂ ℙ(𝕜^4)` has full linear span `⟨R⟩ = ⊤` (`m = 4 < 6 = r`). -/
theorem counterexample_linearSpan_eq_top :
    linearSpan (counterexampleIdeal 𝕜) = ⊤ := by
  refine linearSpan_eq_top_of_vanishing_eq_bot 𝕜 ?_
  rw [eq_bot_iff]
  intro φ hφ
  rw [Submodule.mem_bot]
  rw [counterexampleIdeal, mem_vanishingLinearForms_ker_specToProjOfCoords] at hφ
  have h0 : φ (Pi.single 0 1) = 0 := by
    have hf := congrArg (fun p : CounterexampleAlg 𝕜 ↦ (fatPoint2Equiv 𝕜 p.1).fst) hφ
    simpa [counterexampleCoords, Fin.sum_univ_three, TrivSqZeroExt.algebraMap_eq_inl] using hf
  have h1 : φ (Pi.single 1 1) = 0 := by
    have hs := congrFun (congrArg (fun p : CounterexampleAlg 𝕜 ↦ (fatPoint2Equiv 𝕜 p.1).snd) hφ) 0
    simpa [counterexampleCoords, Fin.sum_univ_three, TrivSqZeroExt.algebraMap_eq_inl] using hs
  have h2 : φ (Pi.single 2 1) = 0 := by
    have hs := congrFun (congrArg (fun p : CounterexampleAlg 𝕜 ↦ (fatPoint2Equiv 𝕜 p.1).snd) hφ) 1
    simpa [counterexampleCoords, Fin.sum_univ_three, TrivSqZeroExt.algebraMap_eq_inl] using hs
  have h3 : φ (Pi.single 3 1) = 0 := by
    have ht := congrArg (fun p : CounterexampleAlg 𝕜 ↦ truncCubicLinearEquiv 𝕜 p.2 1) hφ
    rw [h0, map_zero, zero_add] at ht
    simp only [counterexampleCoords, Fin.sum_univ_three, Prod.snd_add, Prod.smul_snd,
      smul_zero, zero_add, map_smul, Pi.smul_apply, Prod.snd_zero, map_zero, Pi.zero_apply] at ht
    have h1t : truncCubicLinearEquiv 𝕜 (1 + truncCubicT 𝕜) 1 = 1 := by
      rw [map_add, Pi.add_apply, truncCubicLinearEquiv_one, truncCubicLinearEquiv_t]
      simp [Polynomial.coeff_one, Polynomial.coeff_X]
    rw [h1t, smul_eq_mul, mul_one] at ht
    exact ht
  apply LinearMap.ext; intro v
  have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 +
      v 2 • Pi.single 2 1 + v 3 • Pi.single 3 1 := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hv]
  simp [map_add, map_smul, h0, h1, h2, h3]

/-- The linear span of the counterexample subscheme `R ⊂ ℙ(𝕜^4)` has dimension `m = 4`. -/
theorem counterexample_linearSpan_finrank :
    Module.finrank 𝕜 (linearSpan (counterexampleIdeal 𝕜)) = 4 := by
  rw [counterexample_linearSpan_eq_top, finrank_top, Module.finrank_fin_fun]

/-- The socle-quotient subscheme `Q = Spec (A₁/𝔰₁ × A₂) = Spec (𝕜 × TruncCubic 𝕜) ⊂ R ⊂ ℙ(𝕜^4)`
in the counterexample. -/
noncomputable def counterexampleQuotientIdeal : (projSpace 𝕜 (Fin 4 → 𝕜)).IdealSheafData :=
  (specToProjOfCoords 𝕜 (A := 𝕜 × TruncCubic 𝕜)
    (fun i : Fin 3 ↦ match i with
      | ⟨0, _⟩ => (0, 0)
      | ⟨1, _⟩ => (0, 0)
      | ⟨2, _⟩ => (0, 1 + truncCubicT 𝕜))).ker

/-- In the counterexample, `Q = Spec ((A₁/𝔰₁) × A₂)` is a closed subscheme of `R` (`I ≤ IQ`)
whose linear span `⟨Q⟩` has dimension `2 = m - l`. -/
theorem counterexample_quotient_linearSpan_finrank :
    counterexampleIdeal 𝕜 ≤ counterexampleQuotientIdeal 𝕜 ∧
    Module.finrank 𝕜 (linearSpan (counterexampleQuotientIdeal 𝕜)) = 2 := by
  let qHom : CounterexampleAlg 𝕜 →ₐ[𝕜] (𝕜 × TruncCubic 𝕜) :=
    AlgHom.prod
      (((TrivSqZeroExt.fstHom 𝕜 𝕜 (Fin 2 → 𝕜)).comp (fatPoint2Equiv 𝕜).toAlgHom).comp
        (AlgHom.fst 𝕜 (FatPoint2 𝕜) (TruncCubic 𝕜)))
      (AlgHom.snd 𝕜 (FatPoint2 𝕜) (TruncCubic 𝕜))
  have halg : chartAlgHomOfCoords 𝕜 (A := 𝕜 × TruncCubic 𝕜)
        (fun i : Fin 3 ↦ match i with
          | ⟨0, _⟩ => (0, 0)
          | ⟨1, _⟩ => (0, 0)
          | ⟨2, _⟩ => (0, 1 + truncCubicT 𝕜)) =
      qHom.comp (chartAlgHomOfCoords 𝕜 (counterexampleCoords 𝕜)) := by
    apply (ChartAlgebra.homEquiv 𝕜 (fun _ : Fin 1 ↦ stdCoordZero 𝕜 3)).injective
    apply Subtype.ext; apply LinearMap.ext; intro φ; funext j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    rw [ChartAlgebra.homEquiv_apply_apply, ChartAlgebra.homEquiv_apply_apply,
      AlgHom.comp_apply, chartAlgHomOfCoords_universal, chartAlgHomOfCoords_universal]
    apply Prod.ext
    · simp [qHom, counterexampleCoords, Fin.sum_univ_three, TrivSqZeroExt.algebraMap_eq_inl]
    · simp [qHom, counterexampleCoords, Fin.sum_univ_three]
  have hfac : specToProjOfCoords 𝕜 (A := 𝕜 × TruncCubic 𝕜)
        (fun i : Fin 3 ↦ match i with
          | ⟨0, _⟩ => (0, 0)
          | ⟨1, _⟩ => (0, 0)
          | ⟨2, _⟩ => (0, 1 + truncCubicT 𝕜)) =
      Spec.map (CommRingCat.ofHom (qHom : CounterexampleAlg 𝕜 →+* (𝕜 × TruncCubic 𝕜))) ≫
        specToProjOfCoords 𝕜 (counterexampleCoords 𝕜) := by
    rw [specToProjOfCoords, specToProjOfCoords, ← Category.assoc, ← Spec.map_comp]
    congr 1
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext; intro x
    exact congrArg (fun f : ChartAlgebra 𝕜 (fun _ : Fin 1 ↦ stdCoordZero 𝕜 3) →ₐ[𝕜]
      (𝕜 × TruncCubic 𝕜) ↦ f x) halg
  have hle : counterexampleIdeal 𝕜 ≤ counterexampleQuotientIdeal 𝕜 := by
    rw [counterexampleIdeal, counterexampleQuotientIdeal, hfac]
    exact Scheme.Hom.le_ker_comp _ _
  have hvan : vanishingLinearForms (counterexampleQuotientIdeal 𝕜) =
      Submodule.span 𝕜 ({LinearMap.proj (1 : Fin 4), LinearMap.proj (2 : Fin 4)} :
        Set (Module.Dual 𝕜 (Fin 4 → 𝕜))) := by
    ext φ
    rw [counterexampleQuotientIdeal, mem_vanishingLinearForms_ker_specToProjOfCoords,
      Submodule.mem_span_pair]
    simp only [Fin.sum_univ_three]
    constructor
    · intro hφ
      have h0 : φ (Pi.single 0 1) = 0 := by
        have hf := congrArg Prod.fst hφ
        simpa using hf
      have h3 : φ (Pi.single 3 1) = 0 := by
        have ht := congrArg (fun p : 𝕜 × TruncCubic 𝕜 ↦ truncCubicLinearEquiv 𝕜 p.2 1) hφ
        rw [h0, map_zero, zero_add] at ht
        simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add, map_smul, Pi.smul_apply,
          Prod.snd_zero, map_zero, Pi.zero_apply] at ht
        have h1t : truncCubicLinearEquiv 𝕜 (1 + truncCubicT 𝕜) 1 = 1 := by
          rw [map_add, Pi.add_apply, truncCubicLinearEquiv_one, truncCubicLinearEquiv_t]
          simp [Polynomial.coeff_one, Polynomial.coeff_X]
        rw [h1t, smul_eq_mul, mul_one] at ht
        exact ht
      refine ⟨φ (Pi.single 1 1), φ (Pi.single 2 1), ?_⟩
      apply LinearMap.ext; intro v
      have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 +
          v 2 • Pi.single 2 1 + v 3 • Pi.single 3 1 := by
        ext i; fin_cases i <;> simp
      conv_rhs => rw [hv]
      simp [map_add, map_smul, h0, h3]
      ring
    · rintro ⟨a, b, rfl⟩
      simp
  have hvan_dim :
      Module.finrank 𝕜 (vanishingLinearForms (counterexampleQuotientIdeal 𝕜)) = 2 := by
    rw [hvan]
    have hind : LinearIndependent 𝕜
        (fun i : Fin 2 ↦ match i with
          | 0 => (LinearMap.proj (1 : Fin 4) : Module.Dual 𝕜 (Fin 4 → 𝕜))
          | 1 => LinearMap.proj (2 : Fin 4)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      fin_cases i
      · have h1 := congrArg (fun f : Module.Dual 𝕜 (Fin 4 → 𝕜) ↦ f (Pi.single 1 1)) hc
        simpa [Fin.sum_univ_two, Pi.single_apply] using h1
      · have h2 := congrArg (fun f : Module.Dual 𝕜 (Fin 4 → 𝕜) ↦ f (Pi.single 2 1)) hc
        simpa [Fin.sum_univ_two, Pi.single_apply] using h2
    have hspan_eq : Submodule.span 𝕜
        ({LinearMap.proj (1 : Fin 4), LinearMap.proj (2 : Fin 4)} :
          Set (Module.Dual 𝕜 (Fin 4 → 𝕜))) =
        Submodule.span 𝕜 (Set.range fun i : Fin 2 ↦ match i with
          | 0 => (LinearMap.proj (1 : Fin 4) : Module.Dual 𝕜 (Fin 4 → 𝕜))
          | 1 => LinearMap.proj (2 : Fin 4)) := by
      congr 1; ext φ; simp [Fin.exists_fin_two, eq_comm]
    rw [hspan_eq, finrank_span_eq_card hind, Fintype.card_fin]
  have hdim := Subspace.finrank_add_finrank_dualCoannihilator_eq
    (vanishingLinearForms (counterexampleQuotientIdeal 𝕜))
  rw [← linearSpan_def, hvan_dim, Module.finrank_fin_fun] at hdim
  exact ⟨hle, by omega⟩

/-- **Counterexample to the line-624 proof slip (`dim F = r - 1`)**: for
`R = counterexampleIdeal 𝕜 ⊂ ℙ(𝕜^4)` (`r = deg R = 6`, `l = 2 > 1 = k`, `m = dim ⟨R⟩ = 4`,
`dim ⟨Q⟩ = 2 = m - l`), there is **no** linear subspace `F ≤ ⟨R⟩` of dimension `r - 1 = 5`. -/
theorem lemma32_no_subspace_dim_r_sub_one :
    let I := counterexampleIdeal 𝕜
    let r := schemeDegree 𝕜 (I.subschemeι ≫ projSpaceToSpec 𝕜 (Fin 4 → 𝕜))
    ¬ ∃ F : Submodule 𝕜 (Fin 4 → 𝕜),
        F ≤ linearSpan I ∧ Module.finrank 𝕜 F = r - 1 := by
  intro I r ⟨F, hFle, hFdim⟩
  have hr : r = 6 := counterexample_degree 𝕜
  have hle : Module.finrank 𝕜 F ≤ Module.finrank 𝕜 (linearSpan I) := Submodule.finrank_mono hFle
  have hm : Module.finrank 𝕜 (linearSpan I) = 4 := counterexample_linearSpan_finrank 𝕜
  omega

/-- **Repaired line-624 step (`dim F = m - 1`)**: in the same counterexample `R ⊂ ℙ(𝕜^4)`, for
every `1`-dimensional subspace `E ≤ ⟨R⟩`, there exists a hyperplane `F ≤ ⟨R⟩` of dimension
`m - 1 = 3` containing `E ⊔ ⟨Q⟩`. -/
theorem lemma32_exists_subspace_dim_m_sub_one (E : Grassmannian 𝕜 1 (Fin 4 → 𝕜)) :
    let I := counterexampleIdeal 𝕜
    let IQ := counterexampleQuotientIdeal 𝕜
    let m := Module.finrank 𝕜 (linearSpan I)
    ∃ F : Submodule 𝕜 (Fin 4 → 𝕜),
      E.submodule ⊔ linearSpan IQ ≤ F ∧ F ≤ linearSpan I ∧ Module.finrank 𝕜 F = m - 1 := by
  intro I IQ m
  have hm : m = 4 := counterexample_linearSpan_finrank 𝕜
  have hQ : Module.finrank 𝕜 (linearSpan IQ) = 2 :=
    (counterexample_quotient_linearSpan_finrank 𝕜).2
  have hspanI : linearSpan I = ⊤ := counterexample_linearSpan_eq_top 𝕜
  let F' : Submodule 𝕜 (Fin 4 → 𝕜) := E.submodule ⊔ linearSpan IQ
  have hF'dim : Module.finrank 𝕜 F' ≤ 3 := by
    have h : Module.finrank 𝕜 F' + Module.finrank 𝕜 (E.submodule ⊓ linearSpan IQ : Submodule 𝕜 _) =
        Module.finrank 𝕜 E.submodule + Module.finrank 𝕜 (linearSpan IQ) :=
      Submodule.finrank_sup_add_finrank_inf_eq E.submodule (linearSpan IQ)
    have hE := E.finrank_submodule
    omega
  let d := 3 - Module.finrank 𝕜 F'
  have hq : d ≤ Module.finrank 𝕜 ((Fin 4 → 𝕜) ⧸ F') := by
    have hadd := Submodule.finrank_quotient_add_finrank F'
    rw [Module.finrank_fin_fun] at hadd
    omega
  let b := Module.finBasis 𝕜 ((Fin 4 → 𝕜) ⧸ F')
  let f : (Fin d → 𝕜) →ₗ[𝕜] ((Fin 4 → 𝕜) ⧸ F') :=
    { toFun := fun v ↦ ∑ j : Fin d, v j • b (Fin.castLE hq j)
      map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by simp [Finset.smul_sum, mul_smul] }
  have hf_inj : Function.Injective f := by
    intro u v huv
    have h1 : b.repr (∑ j : Fin d, u j • b (Fin.castLE hq j)) =
        b.repr (∑ j : Fin d, v j • b (Fin.castLE hq j)) := congrArg b.repr huv
    rw [map_sum, map_sum] at h1
    ext j
    have hj := congrArg (fun x : Fin (Module.finrank 𝕜 ((Fin 4 → 𝕜) ⧸ F')) →₀ 𝕜 ↦
      x (Fin.castLE hq j)) h1
    simpa [Finsupp.single_apply, Fin.castLE_inj] using hj
  let S : Submodule 𝕜 ((Fin 4 → 𝕜) ⧸ F') := LinearMap.range f
  have hSdim : Module.finrank 𝕜 S = d := by
    rw [(LinearEquiv.ofInjective f hf_inj).finrank_eq.symm, Module.finrank_fin_fun]
  let F : Submodule 𝕜 (Fin 4 → 𝕜) := S.comap F'.mkQ
  have hF'le : F' ≤ F := by
    intro x hx; rw [Submodule.mem_comap, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero F').2 hx]
    exact Submodule.zero_mem S
  have hFdim : Module.finrank 𝕜 F = 3 := by
    have hmap : F.map F'.mkQ = S :=
      Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective F') S
    have hker : LinearMap.ker (F'.mkQ.domRestrict F) = F'.comap F.subtype := by
      ext ⟨x, hx⟩; simp [Submodule.Quotient.mk_eq_zero]
    have hrn := LinearMap.finrank_range_add_finrank_ker (F'.mkQ.domRestrict F)
    have hrange : LinearMap.range (F'.mkQ.domRestrict F) = S := by
      rw [LinearMap.range_domRestrict, hmap]
    have hker_dim : Module.finrank 𝕜 (LinearMap.ker (F'.mkQ.domRestrict F)) =
        Module.finrank 𝕜 F' := by
      rw [hker]
      let U : Submodule 𝕜 F := F'.comap F.subtype
      have hm' : U.map F.subtype = F' := by
        rw [Submodule.map_comap_eq_of_le]; simpa only [Submodule.range_subtype] using hF'le
      have heq := (Submodule.equivMapOfInjective F.subtype F.injective_subtype U).finrank_eq
      rw [hm'] at heq
      exact heq
    rw [hrange, hSdim, hker_dim] at hrn
    omega
  exact ⟨F, hF'le, hspanI ▸ le_top, by omega⟩

end Lemma32Counterexample

end Papers.arxiv_2507_21586
