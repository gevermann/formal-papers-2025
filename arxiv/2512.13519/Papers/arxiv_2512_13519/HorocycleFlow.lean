module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amadou Sy, Masseye Gaye, "Récurrence ou
   non minimalité des adhérences des d'orbites irréguliéres du flot horocyclique de finesse
   infinie", arXiv:2512.13519, https://arxiv.org/abs/2512.13519. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Papers.arxiv_2512_13519.BusemannAndCrossRatio
public import Papers.arxiv_2512_13519.LimitSet
public import TauCeti.Analysis.Complex.Fuchsian.Jorgensen
public import TauCeti.Analysis.Complex.Fuchsian.ProperAction
public import TauCeti.Analysis.Complex.Fuchsian.Shimizu
public import TauCeti.Analysis.Complex.UpperHalfPlane.Compactification
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Affine
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Height
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
public import TauCeti.Analysis.Complex.UpperHalfPlane.Rotation
public import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Dilation
public import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup
public import TauCeti.Topology.Algebra.Projectivization
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Unit Tangent Bundle, Geodesic and Horocycle Flows, and Topological Orbit Types

This module formalizes the unit tangent bundle `T¹Σ = Γ \ PSL(2, ℝ)` of a hyperbolic surface
`Σ = Γ \ ℍ`, the geodesic flow `g_t` and horocycle flow `h_s`, the horocycle non-wandering set
`Ω_h`, the topological orbit classes (dense, periodic, closed non-periodic, irregular, and
recurrent), `h_ℝ`-minimality, and the topological continuity and lifting lemmas needed for
horocycle convergence from Masseye Gaye and Amadou Sy, *R\'ecurrence ou non minimalit\'e des
adh\'erences des orbites irr\'eguli\`eres du flot horocyclique de finesse infinie*
(`arXiv:2512.13519v2`, `Minimality.tex`, Sections 1, 2.3, and 2.4).

## Main declarations

* `Papers.arxiv_2512_13519.UnitTangentSurface`,
  `Papers.arxiv_2512_13519.unitTangentProj`,
  `Papers.arxiv_2512_13519.t2Space_unitTangentSurface`.
* `Papers.arxiv_2512_13519.geodesicFlow`,
  `Papers.arxiv_2512_13519.surfaceGeodesicFlow`,
  `Papers.arxiv_2512_13519.geodesicLine_geodesicFlow_zero`,
  `Papers.arxiv_2512_13519.geodesicFlow_smul_infty`.
* `Papers.arxiv_2512_13519.horocycleFlow`,
  `Papers.arxiv_2512_13519.surfaceHorocycleFlow`,
  `Papers.arxiv_2512_13519.busemannCocycle_horocycleFlow`,
  `Papers.arxiv_2512_13519.mem_range_horocycleFlow_iff`.
* `Papers.arxiv_2512_13519.horocycleOrbit`,
  `Papers.arxiv_2512_13519.nonWanderingHorocycle`,
  `Papers.arxiv_2512_13519.mem_nonWanderingHorocycle_iff`,
  `Papers.arxiv_2512_13519.isClosed_nonWanderingHorocycle`.
* `Papers.arxiv_2512_13519.IsDenseHorocycleOrbit`,
  `Papers.arxiv_2512_13519.IsPeriodicHorocycleOrbit`,
  `Papers.arxiv_2512_13519.IsClosedNonPeriodicHorocycleOrbit`,
  `Papers.arxiv_2512_13519.IsIrregularHorocycleOrbit`,
  `Papers.arxiv_2512_13519.IsRecurrentHorocycleOrbit`,
  `Papers.arxiv_2512_13519.IsHorocycleMinimal`,
  `Papers.arxiv_2512_13519.isHorocycleMinimal_of_isClosed_horocycleOrbit`,
  `Papers.arxiv_2512_13519.isHorocycleMinimal_iff_closure_horocycleOrbit_eq`.

## Source correspondence

* `Minimality.tex` (`arXiv:2512.13519v2`):
  - Section 1 and Section 2.3: `horocycleOrbit`, `nonWanderingHorocycle`, `IsHorocycleMinimal`,
    `isHorocycleMinimal_of_isClosed_horocycleOrbit`,
    `isHorocycleMinimal_iff_closure_horocycleOrbit_eq`.
  - Section 2.4: `mem_nonWanderingHorocycle_iff`.
-/

public section

noncomputable section

open Bornology Filter Matrix MulAction OnePoint Set Topology UpperHalfPlane
open Matrix.ProjectiveSpecialLinearGroup (upperRightHom upperRightHom_apply
  upperRightHom_injective upperRightHom_smul_coe upperRightHom_smul_infty
  mk_smul_infty_eq_infty_iff mk_smul_infty_eq_coe_iff mk_mul_upperRightHom_mul_inv
  IsParabolic isParabolic_conj_iff isParabolic_conj_iff' isParabolic_upperRightHom_iff
  isParabolic_iff_exists_eq_upperRightHom)
open Matrix.SpecialLinearGroup (dilation dilation_zero dilation_add dilation_inv
  coe_dilation)
open TauCeti.UpperHalfPlane (geodesicLine geodesicLine_zero geodesicLine_one_apply
  smul_geodesicLine geodesicLine_mul_dilation dilation_smul_infty
  exists_eq_upperRightHom_mul_dilation exists_coe_smul_eq_mul_add_of_smul_infty
  upperRightHom_smul)
open scoped LinearAlgebra.Projectivization MatrixGroups OnePoint Pointwise Topology

namespace Papers.arxiv_2512_13519

/-! ### Unit Tangent Bundle of `Σ = Γ \ ℍ` -/

/-- The unit tangent bundle `T¹Σ = Γ \ PSL(2, ℝ)` of the quotient hyperbolic surface `Σ = Γ \ ℍ`,
realized as the left-orbit quotient of `PSL(2, ℝ)` by `Γ`. -/
abbrev UnitTangentSurface (Γ : Subgroup PSL(2, ℝ)) : Type :=
  MulAction.orbitRel.Quotient Γ PSL(2, ℝ)

/-- Unfolding equation for `UnitTangentSurface`. -/
theorem unitTangentSurface_def (Γ : Subgroup PSL(2, ℝ)) :
    UnitTangentSurface Γ = MulAction.orbitRel.Quotient Γ PSL(2, ℝ) :=
  rfl

/-- `PSL(2, ℝ)` is second-countable with respect to the quotient topology from `SL(2, ℝ)`. -/
theorem secondCountableTopology_psl2r : SecondCountableTopology PSL(2, ℝ) := by
  have hmat : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
  have : SecondCountableTopology SL(2, ℝ) :=
    Topology.IsEmbedding.secondCountableTopology Topology.IsEmbedding.subtypeVal
  exact QuotientGroup.isOpenQuotientMap_mk.secondCountableTopology

/-- For a discrete subgroup `Γ ≤ PSL(2, ℝ)`, the unit tangent bundle `UnitTangentSurface Γ` is
Hausdorff (`T2Space`). -/
theorem t2Space_unitTangentSurface (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] :
    T2Space (UnitTangentSurface Γ) := by
  have : IsClosed (Γ : Set PSL(2, ℝ)) := Subgroup.isClosed_of_discreteTopology
  exact inferInstanceAs (T2Space (MulAction.orbitRel.Quotient Γ PSL(2, ℝ)))

/-- Canonical projection `PSL(2, ℝ) → UnitTangentSurface Γ` from the unit tangent bundle of `ℍ`
to `T¹(Γ \ ℍ)`. -/
@[expose] def unitTangentProj (Γ : Subgroup PSL(2, ℝ)) : PSL(2, ℝ) → UnitTangentSurface Γ :=
  Quotient.mk''

/-- Unfolding equation for `unitTangentProj`. -/
theorem unitTangentProj_def (Γ : Subgroup PSL(2, ℝ)) (g : PSL(2, ℝ)) :
    unitTangentProj Γ g = Quotient.mk'' g :=
  rfl

/-- The canonical projection `unitTangentProj Γ` is surjective. -/
theorem unitTangentProj_surjective (Γ : Subgroup PSL(2, ℝ)) :
    Function.Surjective (unitTangentProj Γ) :=
  Quotient.mk''_surjective

/-- The canonical projection `unitTangentProj Γ` is continuous. -/
@[fun_prop]
theorem continuous_unitTangentProj (Γ : Subgroup PSL(2, ℝ)) :
    Continuous (unitTangentProj Γ) :=
  continuous_quotient_mk'

/-- The canonical projection `unitTangentProj Γ` is an open quotient map. -/
theorem isOpenQuotientMap_unitTangentProj (Γ : Subgroup PSL(2, ℝ)) :
    IsOpenQuotientMap (unitTangentProj Γ) :=
  MulAction.isOpenQuotientMap_quotientMk

/-- Two elements of `PSL(2, ℝ)` project to the same point of `UnitTangentSurface Γ` if and only
if they lie in the same left `Γ`-orbit. -/
@[simp]
theorem unitTangentProj_eq_iff {Γ : Subgroup PSL(2, ℝ)} {g₁ g₂ : PSL(2, ℝ)} :
    unitTangentProj Γ g₁ = unitTangentProj Γ g₂ ↔ ∃ γ : Γ, (γ : PSL(2, ℝ)) * g₂ = g₁ := by
  rw [unitTangentProj_def, unitTangentProj_def, (Quotient.eq'' (a := g₁) (b := g₂)),
    MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  rfl

/-- Left multiplication by an element of `Γ` does not change the projection to
`UnitTangentSurface Γ`. -/
@[simp]
theorem unitTangentProj_smul (Γ : Subgroup PSL(2, ℝ)) (γ : Γ) (g : PSL(2, ℝ)) :
    unitTangentProj Γ ((γ : PSL(2, ℝ)) * g) = unitTangentProj Γ g :=
  unitTangentProj_eq_iff.mpr ⟨γ, rfl⟩

/-! ### Geodesic Flow and Horocycle Flow -/

/-- The geodesic flow `g_t` on `PSL(2, ℝ) ≃ T¹ℍ`, acting by right multiplication by the
diagonal dilation `dilation t`. -/
@[expose] def geodesicFlow (t : ℝ) (g : PSL(2, ℝ)) : PSL(2, ℝ) :=
  g * ((dilation t : SL(2, ℝ)) : PSL(2, ℝ))

/-- Unfolding equation for `geodesicFlow`. -/
theorem geodesicFlow_def (t : ℝ) (g : PSL(2, ℝ)) :
    geodesicFlow t g = g * ((dilation t : SL(2, ℝ)) : PSL(2, ℝ)) :=
  rfl

/-- The geodesic flow at time `0` is the identity. -/
@[simp]
theorem geodesicFlow_zero (g : PSL(2, ℝ)) : geodesicFlow 0 g = g := by
  simp [geodesicFlow_def]

/-- Flow composition law for `geodesicFlow`: `g_{s + t} = g_t ∘ g_s`. -/
theorem geodesicFlow_add (s t : ℝ) (g : PSL(2, ℝ)) :
    geodesicFlow (s + t) g = geodesicFlow t (geodesicFlow s g) := by
  simp [geodesicFlow_def, dilation_add, mul_assoc]

/-- Left multiplication commutes with `geodesicFlow`. -/
@[simp]
theorem mul_geodesicFlow (h : PSL(2, ℝ)) (t : ℝ) (g : PSL(2, ℝ)) :
    h * geodesicFlow t g = geodesicFlow t (h * g) := by
  simp [geodesicFlow_def, mul_assoc]

/-- The basepoint of `geodesicFlow t g` is `geodesicLine g t`. -/
@[simp]
theorem geodesicLine_geodesicFlow_zero (t : ℝ) (g : PSL(2, ℝ)) :
    geodesicLine (geodesicFlow t g) 0 = geodesicLine g t := by
  simp [geodesicFlow_def, geodesicLine_mul_dilation]

/-- The geodesic flow preserves the forward ideal endpoint `g • ∞`. -/
@[simp]
theorem geodesicFlow_smul_infty (t : ℝ) (g : PSL(2, ℝ)) :
    geodesicFlow t g • (∞ : OnePoint ℝ) = g • ∞ := by
  rw [geodesicFlow_def, mul_smul, dilation_smul_infty]

/-- The descended geodesic flow `g_t` on `UnitTangentSurface Γ = T¹(Γ \ ℍ)`. -/
@[expose] def surfaceGeodesicFlow (Γ : Subgroup PSL(2, ℝ)) (t : ℝ) :
    UnitTangentSurface Γ → UnitTangentSurface Γ :=
  Quotient.map' (geodesicFlow t) fun g₁ g₂ h ↦ by
    obtain ⟨γ, rfl⟩ := h
    exact ⟨γ, by simp [Subgroup.smul_def]⟩

/-- The projection `unitTangentProj Γ` intertwines `geodesicFlow t` and
`surfaceGeodesicFlow Γ t`. -/
@[simp]
theorem surfaceGeodesicFlow_unitTangentProj (Γ : Subgroup PSL(2, ℝ)) (t : ℝ) (g : PSL(2, ℝ)) :
    surfaceGeodesicFlow Γ t (unitTangentProj Γ g) = unitTangentProj Γ (geodesicFlow t g) :=
  rfl

/-- The geodesic flow on `UnitTangentSurface Γ` at time `0` is the identity. -/
@[simp]
theorem surfaceGeodesicFlow_zero (Γ : Subgroup PSL(2, ℝ)) (u : UnitTangentSurface Γ) :
    surfaceGeodesicFlow Γ 0 u = u := by
  induction u using Quotient.inductionOn' with | h g =>
  change unitTangentProj Γ (geodesicFlow 0 g) = unitTangentProj Γ g
  rw [geodesicFlow_zero]

/-- Flow composition law for `surfaceGeodesicFlow`. -/
theorem surfaceGeodesicFlow_add (Γ : Subgroup PSL(2, ℝ)) (s t : ℝ) (u : UnitTangentSurface Γ) :
    surfaceGeodesicFlow Γ (s + t) u = surfaceGeodesicFlow Γ t (surfaceGeodesicFlow Γ s u) := by
  induction u using Quotient.inductionOn' with | h g =>
  change unitTangentProj Γ (geodesicFlow (s + t) g) =
    unitTangentProj Γ (geodesicFlow t (geodesicFlow s g))
  rw [geodesicFlow_add]

/-- The horocycle flow `h_s` on `PSL(2, ℝ) ≃ T¹ℍ`, acting by right multiplication by the
unipotent translation `upperRightHom s`. -/
@[expose] def horocycleFlow (s : ℝ) (g : PSL(2, ℝ)) : PSL(2, ℝ) :=
  g * upperRightHom s

/-- Unfolding equation for `horocycleFlow`. -/
theorem horocycleFlow_def (s : ℝ) (g : PSL(2, ℝ)) :
    horocycleFlow s g = g * upperRightHom s :=
  rfl

/-- The horocycle flow at time `0` is the identity. -/
@[simp]
theorem horocycleFlow_zero (g : PSL(2, ℝ)) : horocycleFlow 0 g = g := by
  simp [horocycleFlow_def]

/-- Flow composition law for `horocycleFlow`: `h_{s + t} = h_t ∘ h_s`. -/
theorem horocycleFlow_add (s t : ℝ) (g : PSL(2, ℝ)) :
    horocycleFlow (s + t) g = horocycleFlow t (horocycleFlow s g) := by
  simp [horocycleFlow_def, AddChar.map_add_eq_mul, mul_assoc]

/-- Left multiplication commutes with `horocycleFlow`. -/
@[simp]
theorem mul_horocycleFlow (h : PSL(2, ℝ)) (s : ℝ) (g : PSL(2, ℝ)) :
    h * horocycleFlow s g = horocycleFlow s (h * g) := by
  simp [horocycleFlow_def, mul_assoc]

/-- The horocycle flow preserves the forward ideal endpoint `g • ∞`. -/
@[simp]
theorem horocycleFlow_smul_infty (s : ℝ) (g : PSL(2, ℝ)) :
    horocycleFlow s g • (∞ : OnePoint ℝ) = g • ∞ := by
  rw [horocycleFlow_def, mul_smul, upperRightHom_smul_infty]

/-- Along a horocycle orbit in `T¹ℍ`, the Busemann cocycle anchored at `g • ∞` vanishes between
the basepoints of `horocycleFlow s g` and `g`. -/
@[simp]
theorem busemannCocycle_horocycleFlow (s : ℝ) (g : PSL(2, ℝ)) :
    busemannCocycle (g • (∞ : OnePoint ℝ)) (geodesicLine (horocycleFlow s g) 0)
      (geodesicLine g 0) = 0 := by
  have h1 : geodesicLine (horocycleFlow s g) 0 = g • (upperRightHom s • UpperHalfPlane.I) := by
    rw [geodesicLine_zero, horocycleFlow_def, mul_smul]
  have h2 : geodesicLine g 0 = g • UpperHalfPlane.I := geodesicLine_zero g
  rw [h1, h2, busemannCocycle_smul, busemannCocycle_infty, upperRightHom_smul,
    UpperHalfPlane.vadd_im, div_self UpperHalfPlane.I.im_pos.ne', Real.log_one]

/-- Geometric characterization of the horocycle orbit of `g` in `PSL(2, ℝ)`: `g'` lies in the
horocycle orbit of `g` if and only if `g'` has the same forward endpoint `g • ∞` and its
basepoint lies on the horocycle centered at `g • ∞` passing through `geodesicLine g 0`. -/
theorem mem_range_horocycleFlow_iff (g g' : PSL(2, ℝ)) :
    g' ∈ Set.range (fun s ↦ horocycleFlow s g) ↔
      g' • (∞ : OnePoint ℝ) = g • ∞ ∧
        busemannCocycle (g • (∞ : OnePoint ℝ)) (geodesicLine g' 0) (geodesicLine g 0) = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨s, rfl⟩
    exact ⟨horocycleFlow_smul_infty s g, busemannCocycle_horocycleFlow s g⟩
  · rintro ⟨hinf, hb⟩
    have hfix : (g⁻¹ * g') • (∞ : OnePoint ℝ) = ∞ := by
      rw [mul_smul, hinf, inv_smul_smul]
    obtain ⟨s, t, hst⟩ := exists_eq_upperRightHom_mul_dilation hfix
    have ht0 : t = 0 := by
      have h1 : geodesicLine g' 0 = g • ((g⁻¹ * g') • UpperHalfPlane.I) := by
        rw [geodesicLine_zero, ← mul_smul, mul_inv_cancel_left]
      have h2 : geodesicLine g 0 = g • UpperHalfPlane.I := geodesicLine_zero g
      rw [h1, h2, busemannCocycle_smul, hst, mul_smul, UpperHalfPlane.pslMk_smul,
        upperRightHom_smul, busemannCocycle_infty, UpperHalfPlane.vadd_im] at hb
      have him : ((dilation t • UpperHalfPlane.I : ℍ)).im = Real.exp t := by
        rw [← UpperHalfPlane.coe_im, TauCeti.UpperHalfPlane.coe_dilation_smul,
          UpperHalfPlane.coe_I, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        ring
      rw [him, UpperHalfPlane.I_im, one_div, ← Real.exp_neg, Real.log_exp, neg_eq_zero] at hb
      exact hb
    refine ⟨s, ?_⟩
    dsimp only
    rw [horocycleFlow_def, ← mul_inv_cancel_left g g', hst, ht0, dilation_zero,
      QuotientGroup.mk_one, mul_one]

/-- Commutation relation `g_t ∘ h_s = h_{e^{-t} s} ∘ g_t` between the geodesic and horocycle flows
on `PSL(2, ℝ)`. -/
theorem geodesicFlow_horocycleFlow (t s : ℝ) (g : PSL(2, ℝ)) :
    geodesicFlow t (horocycleFlow s g) = horocycleFlow (Real.exp (-t) * s) (geodesicFlow t g) := by
  have hconj : ((dilation (-t) : SL(2, ℝ)) : PSL(2, ℝ)) * upperRightHom s *
      ((dilation (-t) : SL(2, ℝ)) : PSL(2, ℝ))⁻¹ = upperRightHom (Real.exp (-t) * s) := by
    have h := mk_mul_upperRightHom_mul_inv (dilation (-t)) (by simp) s
    have h00 : (dilation (-t)) 0 0 ^ 2 = Real.exp (-t) := by
      rw [coe_dilation]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
        ← Real.exp_nat_mul]
      ring_nf
    rwa [h00] at h
  have hinv : ((dilation (-t) : SL(2, ℝ)) : PSL(2, ℝ))⁻¹ =
      ((dilation t : SL(2, ℝ)) : PSL(2, ℝ)) := by
    rw [← QuotientGroup.mk_inv, dilation_inv, neg_neg]
  rw [hinv] at hconj
  calc geodesicFlow t (horocycleFlow s g)
      = g * (upperRightHom s * ((dilation t : SL(2, ℝ)) : PSL(2, ℝ))) := by
          simp [geodesicFlow_def, horocycleFlow_def, mul_assoc]
    _ = g * (((dilation t : SL(2, ℝ)) : PSL(2, ℝ)) *
          (((dilation (-t) : SL(2, ℝ)) : PSL(2, ℝ)) * upperRightHom s *
            ((dilation t : SL(2, ℝ)) : PSL(2, ℝ)))) := by
          rw [← mul_assoc ((dilation t : SL(2, ℝ)) : PSL(2, ℝ)),
            ← mul_assoc ((dilation t : SL(2, ℝ)) : PSL(2, ℝ)), ← QuotientGroup.mk_mul,
            ← dilation_add, add_neg_cancel, dilation_zero, QuotientGroup.mk_one, one_mul]
    _ = horocycleFlow (Real.exp (-t) * s) (geodesicFlow t g) := by
          rw [hconj, geodesicFlow_def, horocycleFlow_def, mul_assoc]

/-- The descended horocycle flow `h_s` on `UnitTangentSurface Γ = T¹(Γ \ ℍ)`. -/
@[expose] def surfaceHorocycleFlow (Γ : Subgroup PSL(2, ℝ)) (s : ℝ) :
    UnitTangentSurface Γ → UnitTangentSurface Γ :=
  Quotient.map' (horocycleFlow s) fun g₁ g₂ h ↦ by
    obtain ⟨γ, rfl⟩ := h
    exact ⟨γ, by simp [Subgroup.smul_def]⟩

/-- The projection `unitTangentProj Γ` intertwines `horocycleFlow s` and
`surfaceHorocycleFlow Γ s`. -/
@[simp]
theorem surfaceHorocycleFlow_unitTangentProj (Γ : Subgroup PSL(2, ℝ)) (s : ℝ) (g : PSL(2, ℝ)) :
    surfaceHorocycleFlow Γ s (unitTangentProj Γ g) = unitTangentProj Γ (horocycleFlow s g) :=
  rfl

/-- The horocycle flow on `UnitTangentSurface Γ` at time `0` is the identity. -/
@[simp]
theorem surfaceHorocycleFlow_zero (Γ : Subgroup PSL(2, ℝ)) (u : UnitTangentSurface Γ) :
    surfaceHorocycleFlow Γ 0 u = u := by
  induction u using Quotient.inductionOn' with | h g =>
  change unitTangentProj Γ (horocycleFlow 0 g) = unitTangentProj Γ g
  rw [horocycleFlow_zero]

/-- Flow composition law for `surfaceHorocycleFlow`. -/
theorem surfaceHorocycleFlow_add (Γ : Subgroup PSL(2, ℝ)) (s t : ℝ) (u : UnitTangentSurface Γ) :
    surfaceHorocycleFlow Γ (s + t) u =
      surfaceHorocycleFlow Γ t (surfaceHorocycleFlow Γ s u) := by
  induction u using Quotient.inductionOn' with | h g =>
  change unitTangentProj Γ (horocycleFlow (s + t) g) =
    unitTangentProj Γ (horocycleFlow t (horocycleFlow s g))
  rw [horocycleFlow_add]

/-- Commutation relation `g_t ∘ h_s = h_{e^{-t} s} ∘ g_t` on `UnitTangentSurface Γ`. -/
theorem surfaceGeodesicFlow_surfaceHorocycleFlow (Γ : Subgroup PSL(2, ℝ)) (t s : ℝ)
    (u : UnitTangentSurface Γ) :
    surfaceGeodesicFlow Γ t (surfaceHorocycleFlow Γ s u) =
      surfaceHorocycleFlow Γ (Real.exp (-t) * s) (surfaceGeodesicFlow Γ t u) := by
  induction u using Quotient.inductionOn' with | h g =>
  change unitTangentProj Γ (geodesicFlow t (horocycleFlow s g)) =
    unitTangentProj Γ (horocycleFlow (Real.exp (-t) * s) (geodesicFlow t g))
  rw [geodesicFlow_horocycleFlow]

/-- Joint continuity of `horocycleFlow : ℝ × PSL(2, ℝ) → PSL(2, ℝ)`. -/
@[fun_prop]
theorem continuous_horocycleFlow :
    Continuous fun p : ℝ × PSL(2, ℝ) ↦ horocycleFlow p.1 p.2 := by
  unfold horocycleFlow
  fun_prop

/-- Joint continuity of `geodesicFlow : ℝ × PSL(2, ℝ) → PSL(2, ℝ)`. -/
@[fun_prop]
theorem continuous_geodesicFlow :
    Continuous fun p : ℝ × PSL(2, ℝ) ↦ geodesicFlow p.1 p.2 := by
  have hdil : Continuous (dilation : ℝ → SL(2, ℝ)) := by
    refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, coe_dilation, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      fun_prop
  unfold geodesicFlow
  exact continuous_snd.mul (continuous_quot_mk.comp (hdil.comp continuous_fst))

/-- Joint continuity of
`surfaceHorocycleFlow Γ : ℝ × UnitTangentSurface Γ → UnitTangentSurface Γ`. -/
@[fun_prop]
theorem continuous_surfaceHorocycleFlow (Γ : Subgroup PSL(2, ℝ)) :
    Continuous fun p : ℝ × UnitTangentSurface Γ ↦ surfaceHorocycleFlow Γ p.1 p.2 := by
  rw [← (IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_unitTangentProj Γ)).continuous_comp_iff]
  exact (continuous_unitTangentProj Γ).comp continuous_horocycleFlow

/-- Joint continuity of
`surfaceGeodesicFlow Γ : ℝ × UnitTangentSurface Γ → UnitTangentSurface Γ`. -/
@[fun_prop]
theorem continuous_surfaceGeodesicFlow (Γ : Subgroup PSL(2, ℝ)) :
    Continuous fun p : ℝ × UnitTangentSurface Γ ↦ surfaceGeodesicFlow Γ p.1 p.2 := by
  rw [← (IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_unitTangentProj Γ)).continuous_comp_iff]
  exact (continuous_unitTangentProj Γ).comp continuous_geodesicFlow

/-! ### Horocycle Orbits, Non-Wandering Set, Orbit Classifications, and Minimal Sets -/

/-- The horocycle orbit `h_ℝ(u)` of `u ∈ UnitTangentSurface Γ`. -/
@[expose] def horocycleOrbit (Γ : Subgroup PSL(2, ℝ)) (u : UnitTangentSurface Γ) :
    Set (UnitTangentSurface Γ) :=
  Set.range fun s ↦ surfaceHorocycleFlow Γ s u

/-- Unfolding equation for `horocycleOrbit`. -/
theorem horocycleOrbit_def (Γ : Subgroup PSL(2, ℝ)) (u : UnitTangentSurface Γ) :
    horocycleOrbit Γ u = Set.range fun s ↦ surfaceHorocycleFlow Γ s u :=
  rfl

/-- Membership characterization for `horocycleOrbit`. -/
@[simp]
theorem mem_horocycleOrbit_iff {Γ : Subgroup PSL(2, ℝ)} {u v : UnitTangentSurface Γ} :
    v ∈ horocycleOrbit Γ u ↔ ∃ s : ℝ, surfaceHorocycleFlow Γ s u = v :=
  Iff.rfl

/-- Every point belongs to its own horocycle orbit. -/
theorem self_mem_horocycleOrbit (Γ : Subgroup PSL(2, ℝ)) (u : UnitTangentSurface Γ) :
    u ∈ horocycleOrbit Γ u :=
  ⟨0, surfaceHorocycleFlow_zero Γ u⟩

/-- The horocycle orbit `horocycleOrbit Γ u` is invariant under `surfaceHorocycleFlow Γ`. -/
theorem surfaceHorocycleFlow_mem_horocycleOrbit {Γ : Subgroup PSL(2, ℝ)}
    {u v : UnitTangentSurface Γ} (hv : v ∈ horocycleOrbit Γ u) (s : ℝ) :
    surfaceHorocycleFlow Γ s v ∈ horocycleOrbit Γ u := by
  rcases hv with ⟨t, rfl⟩
  exact ⟨t + s, surfaceHorocycleFlow_add Γ t s u⟩

/-- Any two points in the same horocycle orbit generate the same horocycle orbit. -/
theorem horocycleOrbit_eq_of_mem {Γ : Subgroup PSL(2, ℝ)} {u v : UnitTangentSurface Γ}
    (hv : v ∈ horocycleOrbit Γ u) :
    horocycleOrbit Γ v = horocycleOrbit Γ u := by
  ext w
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
  · rw [← hs]
    exact surfaceHorocycleFlow_mem_horocycleOrbit hv s
  · rcases hv with ⟨t, rfl⟩
    refine ⟨s - t, ?_⟩
    dsimp only
    rw [← surfaceHorocycleFlow_add, show t + (s - t) = s by ring]
    exact hs

/-- The closure of a horocycle orbit is invariant under `surfaceHorocycleFlow Γ`. -/
theorem surfaceHorocycleFlow_mem_closure_horocycleOrbit {Γ : Subgroup PSL(2, ℝ)}
    {u v : UnitTangentSurface Γ} (hv : v ∈ closure (horocycleOrbit Γ u)) (s : ℝ) :
    surfaceHorocycleFlow Γ s v ∈ closure (horocycleOrbit Γ u) := by
  have hcont : Continuous (surfaceHorocycleFlow Γ s) :=
    (continuous_surfaceHorocycleFlow Γ).comp (continuous_const.prodMk continuous_id)
  have hsub : surfaceHorocycleFlow Γ s '' closure (horocycleOrbit Γ u) ⊆
      closure (horocycleOrbit Γ u) :=
    (image_closure_subset_closure_image hcont).trans
      (closure_minimal (by
        rintro _ ⟨w, hw, rfl⟩
        exact subset_closure (surfaceHorocycleFlow_mem_horocycleOrbit hw s)) isClosed_closure)
  exact hsub (Set.mem_image_of_mem _ hv)

/-- If `v ∈ closure (horocycleOrbit Γ u)`, then `closure (horocycleOrbit Γ v)` is contained in
`closure (horocycleOrbit Γ u)`. -/
theorem closure_horocycleOrbit_subset_of_mem {Γ : Subgroup PSL(2, ℝ)}
    {u v : UnitTangentSurface Γ} (hv : v ∈ closure (horocycleOrbit Γ u)) :
    closure (horocycleOrbit Γ v) ⊆ closure (horocycleOrbit Γ u) :=
  closure_minimal (fun _ ⟨s, hs⟩ ↦ hs ▸ surfaceHorocycleFlow_mem_closure_horocycleOrbit hv s)
    isClosed_closure

/-- The non-wandering set `Ω_h` of the horocycle flow on `UnitTangentSurface Γ`, consisting of
unit tangent vectors whose forward geodesic endpoint lies in the limit set `Λ(Γ)`. -/
@[expose] def nonWanderingHorocycle (Γ : Subgroup PSL(2, ℝ)) : Set (UnitTangentSurface Γ) :=
  {u | ∃ g : PSL(2, ℝ), unitTangentProj Γ g = u ∧ g • (∞ : OnePoint ℝ) ∈ limitSet Γ}

/-- Unfolding equation for `nonWanderingHorocycle`. -/
theorem nonWanderingHorocycle_def (Γ : Subgroup PSL(2, ℝ)) :
    nonWanderingHorocycle Γ =
      {u | ∃ g : PSL(2, ℝ), unitTangentProj Γ g = u ∧ g • (∞ : OnePoint ℝ) ∈ limitSet Γ} :=
  rfl

/-- A projected tangent vector `unitTangentProj Γ g` belongs to the non-wandering set `Ω_h` if
and only if its forward ideal endpoint `g • ∞` belongs to `limitSet Γ`. -/
theorem mem_nonWanderingHorocycle_iff (Γ : Subgroup PSL(2, ℝ)) (g : PSL(2, ℝ)) :
    unitTangentProj Γ g ∈ nonWanderingHorocycle Γ ↔ g • (∞ : OnePoint ℝ) ∈ limitSet Γ := by
  refine ⟨fun ⟨g', hg', hlim⟩ ↦ ?_, fun hlim ↦ ⟨g, rfl, hlim⟩⟩
  obtain ⟨γ, rfl⟩ := unitTangentProj_eq_iff.mp hg'
  rw [mul_smul] at hlim
  exact (smul_mem_limitSet_iff γ.2 (g • ∞)).mp hlim

/-- A horocycle orbit `h_ℝ(u)` is dense in the non-wandering set `Ω_h`. -/
@[expose] def IsDenseHorocycleOrbit (Γ : Subgroup PSL(2, ℝ)) (u : UnitTangentSurface Γ) : Prop :=
  u ∈ nonWanderingHorocycle Γ ∧ closure (horocycleOrbit Γ u) = nonWanderingHorocycle Γ

/-- A horocycle orbit `h_ℝ(u)` is periodic if there exists `T ≠ 0` with `h_T(u) = u`. -/
@[expose] def IsPeriodicHorocycleOrbit (Γ : Subgroup PSL(2, ℝ)) (u : UnitTangentSurface Γ) : Prop :=
  ∃ T : ℝ, T ≠ 0 ∧ surfaceHorocycleFlow Γ T u = u

/-- A horocycle orbit `h_ℝ(u)` is closed and non-periodic. -/
@[expose] def IsClosedNonPeriodicHorocycleOrbit (Γ : Subgroup PSL(2, ℝ))
    (u : UnitTangentSurface Γ) : Prop :=
  IsClosed (horocycleOrbit Γ u) ∧ ¬ IsPeriodicHorocycleOrbit Γ u

/-- A horocycle orbit `h_ℝ(u)` in `Ω_h` is irregular when it is neither closed nor dense in
`Ω_h`. -/
@[expose] def IsIrregularHorocycleOrbit (Γ : Subgroup PSL(2, ℝ)) (u : UnitTangentSurface Γ) :
    Prop :=
  u ∈ nonWanderingHorocycle Γ ∧ ¬ IsClosed (horocycleOrbit Γ u) ∧ ¬ IsDenseHorocycleOrbit Γ u

/-- Unfolding lemma for `IsDenseHorocycleOrbit`. -/
theorem isDenseHorocycleOrbit_def (Γ : Subgroup PSL(2, ℝ)) (u : UnitTangentSurface Γ) :
    IsDenseHorocycleOrbit Γ u ↔
      u ∈ nonWanderingHorocycle Γ ∧ closure (horocycleOrbit Γ u) = nonWanderingHorocycle Γ :=
  Iff.rfl

/-- Unfolding lemma for `IsIrregularHorocycleOrbit`. -/
theorem isIrregularHorocycleOrbit_def (Γ : Subgroup PSL(2, ℝ)) (u : UnitTangentSurface Γ) :
    IsIrregularHorocycleOrbit Γ u ↔
      u ∈ nonWanderingHorocycle Γ ∧ ¬ IsClosed (horocycleOrbit Γ u) ∧
        ¬ IsDenseHorocycleOrbit Γ u :=
  Iff.rfl

/-- A horocycle orbit `h_ℝ(u)` is recurrent if there is a sequence `(s_n)` with `|s_n| → ∞` and
`h_{s_n}(u) → u`. -/
@[expose] def IsRecurrentHorocycleOrbit (Γ : Subgroup PSL(2, ℝ))
    (u : UnitTangentSurface Γ) : Prop :=
  ∃ s : ℕ → ℝ, Tendsto (fun n ↦ |s n|) atTop atTop ∧
    Tendsto (fun n ↦ surfaceHorocycleFlow Γ (s n) u) atTop (𝓝 u)

/-- A subset `F ⊆ UnitTangentSurface Γ` is `h_ℝ`-minimal when it is nonempty, closed,
`h_ℝ`-invariant, and contains no proper nonempty closed `h_ℝ`-invariant subset. -/
@[expose] def IsHorocycleMinimal (Γ : Subgroup PSL(2, ℝ))
    (F : Set (UnitTangentSurface Γ)) : Prop :=
  IsClosed F ∧ F.Nonempty ∧ (∀ u ∈ F, ∀ s : ℝ, surfaceHorocycleFlow Γ s u ∈ F) ∧
    ∀ K : Set (UnitTangentSurface Γ), IsClosed K → K.Nonempty →
      (∀ u ∈ K, ∀ s : ℝ, surfaceHorocycleFlow Γ s u ∈ K) → K ⊆ F → K = F

/-- Every closed horocycle orbit is an `h_ℝ`-minimal set (Section 2.3). -/
theorem isHorocycleMinimal_of_isClosed_horocycleOrbit {Γ : Subgroup PSL(2, ℝ)}
    {u : UnitTangentSurface Γ} (hclosed : IsClosed (horocycleOrbit Γ u)) :
    IsHorocycleMinimal Γ (horocycleOrbit Γ u) := by
  refine ⟨hclosed, ⟨u, self_mem_horocycleOrbit Γ u⟩,
    fun v hv s ↦ surfaceHorocycleFlow_mem_horocycleOrbit hv s, ?_⟩
  intro K _ hKne hKinv hKsub
  obtain ⟨v, hvK⟩ := hKne
  refine Subset.antisymm hKsub ?_
  rw [← horocycleOrbit_eq_of_mem (hKsub hvK)]
  rintro _ ⟨s, rfl⟩
  exact hKinv v hvK s

/-- A subset `F ⊆ UnitTangentSurface Γ` is `h_ℝ`-minimal if and only if it is closed, nonempty,
`h_ℝ`-invariant, and every point `u ∈ F` has `closure (horocycleOrbit Γ u) = F`. -/
theorem isHorocycleMinimal_iff_closure_horocycleOrbit_eq {Γ : Subgroup PSL(2, ℝ)}
    {F : Set (UnitTangentSurface Γ)} :
    IsHorocycleMinimal Γ F ↔
      IsClosed F ∧ F.Nonempty ∧ (∀ u ∈ F, ∀ s : ℝ, surfaceHorocycleFlow Γ s u ∈ F) ∧
        ∀ u ∈ F, closure (horocycleOrbit Γ u) = F := by
  refine ⟨fun ⟨hFcl, hFne, hFinv, hFmin⟩ ↦ ⟨hFcl, hFne, hFinv, fun u hu ↦ ?_⟩,
    fun ⟨hFcl, hFne, hFinv, hFdense⟩ ↦ ⟨hFcl, hFne, hFinv, fun K hKcl hKne hKinv hKsub ↦ ?_⟩⟩
  · refine hFmin _ isClosed_closure ⟨u, subset_closure (self_mem_horocycleOrbit Γ u)⟩
      (fun v hv s ↦ surfaceHorocycleFlow_mem_closure_horocycleOrbit hv s) ?_
    exact closure_minimal (fun _ ⟨s, hs⟩ ↦ hs ▸ hFinv u hu s) hFcl
  · obtain ⟨u, huK⟩ := hKne
    refine Subset.antisymm hKsub ?_
    rw [← hFdense u (hKsub huK)]
    exact closure_minimal (fun _ ⟨s, hs⟩ ↦ hs ▸ hKinv u huK s) hKcl

/-! ### Topological Continuity and Lifting Helpers -/

/-- The embedding `OnePoint.equivProjectivization ℝ : OnePoint ℝ ≃ ℙ ℝ (Fin 2 → ℝ)` is
continuous for the one-point compactification topology on `OnePoint ℝ`. -/
private theorem tendsto_inv_cocompact : Tendsto (fun t : ℝ ↦ t⁻¹) (cocompact ℝ) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Filter.mem_cocompact.mpr ⟨Metric.closedBall (0 : ℝ) ε⁻¹,
    isCompact_closedBall 0 ε⁻¹, fun _ h ↦ h⟩] with t ht
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
    not_le] at ht
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [abs_zero] at ht
    linarith [inv_nonneg.mpr hε.le]
  rw [dist_zero_right, Real.norm_eq_abs, abs_inv]
  exact (inv_lt_comm₀ hε (abs_pos.mpr ht0)).mp ht

private theorem continuous_equivProjectivization :
    Continuous (OnePoint.equivProjectivization ℝ) := by
  rw [OnePoint.continuous_iff]
  refine ⟨?_, ?_⟩
  · have hev : (fun t : ℝ ↦ OnePoint.equivProjectivization ℝ (t : OnePoint ℝ)) =ᶠ[coclosedCompact ℝ]
        fun t : ℝ ↦ Projectivization.mk' ℝ ⟨![1, t⁻¹], by simp⟩ := by
      rw [coclosedCompact_eq_cocompact]
      filter_upwards [Filter.mem_cocompact.mpr ⟨Metric.closedBall (0 : ℝ) 1,
        isCompact_closedBall 0 1, fun _ h ↦ h⟩] with t ht
      have ht0 : t ≠ 0 := by
        rintro rfl
        simp at ht
      simp only [OnePoint.equivProjectivization_apply_coe, Projectivization.mk']
      change Projectivization.mk ℝ ![t, 1] _ = Projectivization.mk ℝ ![1, t⁻¹] _
      rw [Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 t ht0, funext fun i ↦ ?_⟩
      fin_cases i
      · simp
      · simp [mul_inv_cancel₀ ht0]
    refine Filter.Tendsto.congr' hev.symm ?_
    rw [coclosedCompact_eq_cocompact]
    have hvec : Tendsto (fun t : ℝ ↦ (⟨![1, t⁻¹], by simp⟩ : {v : Fin 2 → ℝ // v ≠ 0}))
        (cocompact ℝ) (𝓝 ⟨![1, 0], by simp⟩) := by
      refine tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr fun i ↦ ?_)
      fin_cases i
      · exact tendsto_const_nhds
      · exact tendsto_inv_cocompact
    have hcomp : Tendsto (fun t : ℝ ↦ Projectivization.mk' ℝ ⟨![1, t⁻¹], by simp⟩)
        (cocompact ℝ) (𝓝 (Projectivization.mk' ℝ ⟨![1, 0], by simp⟩)) :=
      ((Projectivization.continuous_mk' (K := ℝ)).tendsto _).comp hvec
    simpa [OnePoint.equivProjectivization_apply_infinity] using hcomp
  · have hvec : Continuous (fun t : ℝ ↦ (⟨![t, 1], by simp⟩ : {v : Fin 2 → ℝ // v ≠ 0})) := by
      refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
      fin_cases i <;> [exact continuous_id; exact continuous_const]
    exact (Projectivization.continuous_mk' (K := ℝ)).comp hvec

/-- Homeomorphism between `OnePoint ℝ` and `ℙ ℝ (Fin 2 → ℝ)`. -/
private def homeoProjectivization : OnePoint ℝ ≃ₜ ℙ ℝ (Fin 2 → ℝ) :=
  continuous_equivProjectivization.homeoOfEquivCompactToT2

/-- The projective action of `PSL(2, ℝ)` on `ℙ ℝ (Fin 2 → ℝ)` is jointly continuous. -/
private theorem continuousSMul_projectivization :
    ContinuousSMul PSL(2, ℝ) (ℙ ℝ (Fin 2 → ℝ)) where
  continuous_smul := by
    let V := {v : Fin 2 → ℝ // v ≠ 0}
    let πG : SL(2, ℝ) → PSL(2, ℝ) := QuotientGroup.mk
    let πV : V → ℙ ℝ (Fin 2 → ℝ) := Projectivization.mk' ℝ
    have hπG : IsOpenQuotientMap πG := QuotientGroup.isOpenQuotientMap_mk
    have hπV : IsOpenQuotientMap πV := Projectivization.isOpenQuotientMap_mk'
    rw [← (hπG.prodMap hπV).continuous_comp_iff]
    have hact : Continuous (fun p : SL(2, ℝ) × V ↦
        (⟨(p.1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ p.2.1, by
          intro h0
          apply p.2.2
          have h0_0 : (p.1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * p.2.1 0 +
              (p.1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * p.2.1 1 = 0 := by
            simpa [Matrix.mulVec_fin_two] using congrFun h0 0
          have h0_1 : (p.1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * p.2.1 0 +
              (p.1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * p.2.1 1 = 0 := by
            simpa [Matrix.mulVec_fin_two] using congrFun h0 1
          have hdet : (p.1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 *
              (p.1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
              (p.1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 *
              (p.1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 1 := by
            have hd := p.1.2
            rw [Matrix.det_fin_two] at hd
            exact hd
          ext i
          fin_cases i
          · change p.2.1 0 = 0
            linear_combination (p.1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * h0_0 -
              (p.1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * h0_1 - p.2.1 0 * hdet
          · change p.2.1 1 = 0
            linear_combination -(p.1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * h0_0 +
              (p.1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * h0_1 - p.2.1 1 * hdet⟩ : V)) := by
      refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
      have hcoe_sl : Continuous (fun g : SL(2, ℝ) ↦ (g : Matrix (Fin 2) (Fin 2) ℝ)) :=
        continuous_induced_dom
      have hG (a b : Fin 2) : Continuous fun p : SL(2, ℝ) × V ↦
          (p.1 : Matrix (Fin 2) (Fin 2) ℝ) a b :=
        (continuous_apply b).comp ((continuous_apply a).comp (hcoe_sl.comp continuous_fst))
      have hV (a : Fin 2) : Continuous fun p : SL(2, ℝ) × V ↦ p.2.1 a :=
        (continuous_apply a).comp (continuous_subtype_val.comp continuous_snd)
      simp only [Matrix.mulVec_fin_two]
      fin_cases i
      · exact ((hG 0 0).mul (hV 0)).add ((hG 0 1).mul (hV 1))
      · exact ((hG 1 0).mul (hV 0)).add ((hG 1 1).mul (hV 1))
    exact ((Projectivization.continuous_mk' (K := ℝ)).comp hact).congr fun ⟨_, _⟩ ↦ rfl

/-- The Möbius action of `PSL(2, ℝ)` on the ideal boundary `OnePoint ℝ` is jointly continuous. -/
theorem continuousSMul_psl_onePoint : ContinuousSMul PSL(2, ℝ) (OnePoint ℝ) where
  continuous_smul := by
    have := continuousSMul_projectivization
    have heq : (fun p : PSL(2, ℝ) × OnePoint ℝ ↦ p.1 • p.2) =
        homeoProjectivization.symm ∘
          (fun q : PSL(2, ℝ) × ℙ ℝ (Fin 2 → ℝ) ↦ q.1 • q.2) ∘
          Prod.map id homeoProjectivization := by
      funext ⟨g, ξ⟩
      have hcoe (η : OnePoint ℝ) : (homeoProjectivization η : ℙ ℝ (Fin 2 → ℝ)) =
          OnePoint.equivProjectivization ℝ η := rfl
      dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
      rw [hcoe ξ, ← OnePoint.equivProjectivization_psl_smul, ← hcoe (g • ξ),
        Homeomorph.symm_apply_apply]
    rw [heq]
    exact homeoProjectivization.symm.continuous.comp
      (continuous_smul.comp (continuous_id.prodMap homeoProjectivization.continuous))

/-- The non-wandering set `nonWanderingHorocycle Γ` is closed in `UnitTangentSurface Γ`. -/
theorem isClosed_nonWanderingHorocycle (Γ : Subgroup PSL(2, ℝ)) :
    IsClosed (nonWanderingHorocycle Γ) := by
  have := continuousSMul_psl_onePoint
  rw [← (isOpenQuotientMap_unitTangentProj Γ).isQuotientMap.isClosed_preimage]
  have hpre : unitTangentProj Γ ⁻¹' nonWanderingHorocycle Γ =
      (fun g : PSL(2, ℝ) ↦ g • (∞ : OnePoint ℝ)) ⁻¹' limitSet Γ := by
    ext g
    simp [mem_nonWanderingHorocycle_iff]
  rw [hpre]
  have hlim_closed : IsClosed (limitSet Γ) := by
    rw [limitSet_def]
    exact isClosed_closure.preimage continuous_boundaryPointToSphere
  exact hlim_closed.preimage (continuous_id.smul continuous_const)

/-- Explicit formula `B_{g • ∞}(I, geodesicLine g 0) = -Real.log (g⁻¹ • I).im`. -/
private theorem busemannCocycle_smul_infty_I_geodesicLine_zero (g : PSL(2, ℝ)) :
    busemannCocycle (g • (∞ : OnePoint ℝ)) UpperHalfPlane.I (geodesicLine g 0) =
      -Real.log ((g⁻¹ • UpperHalfPlane.I).im) := by
  have h1 : geodesicLine g 0 = g • UpperHalfPlane.I := geodesicLine_zero g
  have h2 : UpperHalfPlane.I = g • (g⁻¹ • UpperHalfPlane.I) := (smul_inv_smul g _).symm
  rw [h1, h2, busemannCocycle_smul, busemannCocycle_infty, smul_inv_smul,
    UpperHalfPlane.I_im, one_div, Real.log_inv]

/-- The map `g ↦ busemannCocycle (g • ∞) I (geodesicLine g 0)` is continuous on `PSL(2, ℝ)`. -/
theorem continuous_busemannCocycle_geodesicLine_zero :
    Continuous fun g : PSL(2, ℝ) ↦
      busemannCocycle (g • (∞ : OnePoint ℝ)) UpperHalfPlane.I (geodesicLine g 0) := by
  have heq : (fun g : PSL(2, ℝ) ↦
      busemannCocycle (g • (∞ : OnePoint ℝ)) UpperHalfPlane.I (geodesicLine g 0)) =
      fun g : PSL(2, ℝ) ↦ -Real.log ((g⁻¹ • UpperHalfPlane.I).im) :=
    funext busemannCocycle_smul_infty_I_geodesicLine_zero
  rw [heq]
  refine Continuous.neg (Real.continuousOn_log.comp_continuous ?_
    fun g ↦ (g⁻¹ • UpperHalfPlane.I).im_pos.ne')
  exact UpperHalfPlane.continuous_im.comp (continuous_inv.smul continuous_const)

/-- For fixed `z, w : ℍ`, the map `ξ ↦ busemannCocycle ξ z w` is continuous on `OnePoint ℝ`. -/
theorem continuous_busemannCocycle_left (z w : ℍ) :
    Continuous fun ξ : OnePoint ℝ ↦ busemannCocycle ξ z w := by
  rw [OnePoint.continuous_iff]
  refine ⟨?_, ?_⟩
  · rw [coclosedCompact_eq_cocompact]
    have hquad (p : ℍ) : Tendsto (fun x : ℝ ↦ Complex.normSq ((p : ℂ) - x) / x ^ 2)
        (cocompact ℝ) (𝓝 1) := by
      have hev : (fun x : ℝ ↦ Complex.normSq ((p : ℂ) - x) / x ^ 2) =ᶠ[cocompact ℝ]
          fun x : ℝ ↦ 1 - 2 * p.re * x⁻¹ + (p.re ^ 2 + p.im ^ 2) * (x⁻¹) ^ 2 := by
        filter_upwards [Filter.mem_cocompact.mpr ⟨Metric.closedBall (0 : ℝ) 1,
          isCompact_closedBall 0 1, fun _ h ↦ h⟩] with x hx
        have hx0 : x ≠ 0 := by
          rintro rfl
          simp at hx
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
          Complex.ofReal_im, sub_zero, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
        field_simp
        ring
      refine Tendsto.congr' hev.symm ?_
      simpa using ((tendsto_const_nhds.sub (tendsto_inv_cocompact.const_mul (2 * p.re))).add
        ((tendsto_inv_cocompact.pow 2).const_mul (p.re ^ 2 + p.im ^ 2)))
    have hdiv : Tendsto
        (fun x : ℝ ↦ Complex.normSq ((z : ℂ) - x) / Complex.normSq ((w : ℂ) - x))
        (cocompact ℝ) (𝓝 1) := by
      have hev2 : (fun x : ℝ ↦ Complex.normSq ((z : ℂ) - x) / Complex.normSq ((w : ℂ) - x)) =ᶠ[
          cocompact ℝ]
          fun x : ℝ ↦ (Complex.normSq ((z : ℂ) - x) / x ^ 2) /
            (Complex.normSq ((w : ℂ) - x) / x ^ 2) := by
        filter_upwards [Filter.mem_cocompact.mpr ⟨Metric.closedBall (0 : ℝ) 1,
          isCompact_closedBall 0 1, fun _ h ↦ h⟩] with x hx
        have hx0 : x ≠ 0 := by
          rintro rfl
          simp at hx
        field_simp
      refine Tendsto.congr' hev2.symm ?_
      have hdiv0 : Tendsto (fun x : ℝ ↦ (Complex.normSq ((z : ℂ) - x) / x ^ 2) /
          (Complex.normSq ((w : ℂ) - x) / x ^ 2)) (cocompact ℝ) (𝓝 (1 / 1)) :=
        (hquad z).div (hquad w) one_ne_zero
      simpa only [div_one] using hdiv0
    have hlog : ContinuousAt Real.log (1 * (w.im / z.im)) := by
      rw [one_mul]
      exact Real.continuousOn_log.continuousAt
        (isOpen_ne.mem_nhds (div_pos w.im_pos z.im_pos).ne')
    have hcomp : Tendsto (fun x : ℝ ↦ Real.log (Complex.normSq ((z : ℂ) - x) /
        Complex.normSq ((w : ℂ) - x) * (w.im / z.im))) (cocompact ℝ)
        (𝓝 (Real.log (1 * (w.im / z.im)))) :=
      hlog.tendsto.comp (hdiv.mul_const _)
    simpa [busemannCocycle_coe, busemannCocycle_infty] using hcomp
  · refine Real.continuousOn_log.comp_continuous ?_ fun x ↦ ?_
    · have hnum : Continuous fun x : ℝ ↦ Complex.normSq ((z : ℂ) - x) :=
        Complex.continuous_normSq.comp (continuous_const.sub Complex.continuous_ofReal)
      have hden : Continuous fun x : ℝ ↦ Complex.normSq ((w : ℂ) - x) :=
        Complex.continuous_normSq.comp (continuous_const.sub Complex.continuous_ofReal)
      exact (hnum.div hden fun x h0 ↦ by
        have him := congrArg Complex.im (Complex.normSq_eq_zero.mp h0)
        simp [w.im_ne_zero] at him).mul continuous_const
    · have hzn : Complex.normSq ((z : ℂ) - x) ≠ 0 := by
        intro h0
        have him := congrArg Complex.im (Complex.normSq_eq_zero.mp h0)
        simp [z.im_ne_zero] at him
      have hwn : Complex.normSq ((w : ℂ) - x) ≠ 0 := by
        intro h0
        have him := congrArg Complex.im (Complex.normSq_eq_zero.mp h0)
        simp [w.im_ne_zero] at him
      exact mul_ne_zero (div_ne_zero hzn hwn) (div_ne_zero w.im_pos.ne' z.im_pos.ne')

/-- Lifting a convergent sequence in `UnitTangentSurface Γ` to a convergent sequence in
`PSL(2, ℝ)` along the open quotient map `unitTangentProj Γ`. -/
theorem exists_lift_tendsto (Γ : Subgroup PSL(2, ℝ)) {w : ℕ → UnitTangentSurface Γ}
    {gv : PSL(2, ℝ)} (hw : Tendsto w atTop (𝓝 (unitTangentProj Γ gv))) :
    ∃ g : ℕ → PSL(2, ℝ), (∀ n, unitTangentProj Γ (g n) = w n) ∧ Tendsto g atTop (𝓝 gv) := by
  classical
  have hfirst : FirstCountableTopology PSL(2, ℝ) := by
    have := secondCountableTopology_psl2r
    infer_instance
  obtain ⟨U, hU_anti, hU_basis⟩ := (nhds_basis_opens gv).exists_antitone_subbasis
  have hopen (k : ℕ) : unitTangentProj Γ '' U k ∈ 𝓝 (unitTangentProj Γ gv) :=
    ((isOpenQuotientMap_unitTangentProj Γ).isOpenMap _ (hU_anti k).2).mem_nhds
      ⟨gv, (hU_anti k).1, rfl⟩
  have hev (k : ℕ) : ∃ N : ℕ, ∀ n ≥ N, w n ∈ unitTangentProj Γ '' U k :=
    eventually_atTop.mp (hw.eventually (hopen k))
  let N : ℕ → ℕ := Nat.rec (Classical.choose (hev 0)) fun k prev ↦
    max (prev + 1) (Classical.choose (hev (k + 1)))
  have hN_mono : StrictMono N :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hN_spec (k : ℕ) : ∀ n ≥ N k, w n ∈ unitTangentProj Γ '' U k := by
    cases k with
    | zero => exact Classical.choose_spec (hev 0)
    | succ k =>
      intro n hn
      exact Classical.choose_spec (hev (k + 1)) n (le_trans (le_max_right _ _) hn)
  have hex_k (n : ℕ) (hn : N 0 ≤ n) : ∃ k : ℕ, N k ≤ n ∧ n < N (k + 1) := by
    have hex_gt : ∃ m : ℕ, n < N m :=
      ⟨n + 1, lt_of_lt_of_le (Nat.lt_succ_self n) (hN_mono.id_le (n + 1))⟩
    let m := @Nat.find (fun m ↦ n < N m) (fun m ↦ Nat.decLt n (N m)) hex_gt
    have hm_gt : n < N m := @Nat.find_spec (fun m ↦ n < N m) (fun m ↦ Nat.decLt n (N m)) hex_gt
    cases hm0 : m with
    | zero =>
      rw [hm0] at hm_gt
      exact absurd hm_gt (not_lt.mpr hn)
    | succ k =>
      rw [hm0] at hm_gt
      refine ⟨k, not_lt.mp (@Nat.find_min (fun m ↦ n < N m) (fun m ↦ Nat.decLt n (N m))
        hex_gt k (by omega)), hm_gt⟩
  have hex_g (n : ℕ) : ∃ x : PSL(2, ℝ),
      unitTangentProj Γ x = w n ∧ ∀ k : ℕ, N k ≤ n → x ∈ U k := by
    rcases le_or_gt (N 0) n with hn | hn
    · obtain ⟨k, hlk, huk⟩ := hex_k n hn
      obtain ⟨x, hxU, hxw⟩ := hN_spec k n hlk
      refine ⟨x, hxw, fun j hj ↦ ?_⟩
      have hjk : j ≤ k := by
        by_contra hgt
        exact not_lt.mpr hj
          (lt_of_lt_of_le huk (hN_mono.monotone (Nat.succ_le_of_lt (not_le.mp hgt))))
      exact hU_basis.antitone hjk hxU
    · obtain ⟨x, hxw⟩ := unitTangentProj_surjective Γ (w n)
      refine ⟨x, hxw, fun j hj ↦ ?_⟩
      exact absurd (le_trans (hN_mono.monotone (Nat.zero_le j)) hj) (not_le.mpr hn)
  refine ⟨fun n ↦ Classical.choose (hex_g n), fun n ↦ (Classical.choose_spec (hex_g n)).1, ?_⟩
  rw [hU_basis.tendsto_right_iff]
  intro k _
  exact eventually_atTop.mpr ⟨N k, fun n hn ↦ (Classical.choose_spec (hex_g n)).2 k hn⟩

/-- Canonical boundary lift sending `∞ ↦ 1` and
`y : ℝ ↦ TauCeti.pslS * upperRightHom (-y⁻¹) * TauCeti.pslS`
so that `liftBoundaryInfty η • ∞ = η` and `liftBoundaryInfty` is continuous at `∞`. -/
private def liftBoundaryInfty (η : OnePoint ℝ) : PSL(2, ℝ) :=
  η.elim 1 fun y ↦
    if y = 0 then TauCeti.pslS else TauCeti.pslS * upperRightHom (-y⁻¹) * TauCeti.pslS

private theorem liftBoundaryInfty_smul_infty (η : OnePoint ℝ) :
    liftBoundaryInfty η • (∞ : OnePoint ℝ) = η := by
  induction η using OnePoint.rec with
  | infty => simp [liftBoundaryInfty]
  | coe y =>
    simp only [liftBoundaryInfty, OnePoint.elim_some]
    split_ifs with hy
    · subst hy
      simp
    · rw [mul_smul, mul_smul, TauCeti.UpperHalfPlane.pslS_smul_infty, upperRightHom_smul_coe,
        zero_add, pslS_smul_coe_of_ne_zero (neg_ne_zero.mpr (inv_ne_zero hy))]
      simp [div_neg]

private theorem continuousAt_liftBoundaryInfty : ContinuousAt liftBoundaryInfty ∞ := by
  let invReal : OnePoint ℝ → ℝ := fun η ↦ η.elim 0 fun y ↦ y⁻¹
  have hinv_tendsto : Tendsto invReal (𝓝 (∞ : OnePoint ℝ)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let K : Set (OnePoint ℝ) := ((↑) : ℝ → OnePoint ℝ) '' Metric.closedBall (0 : ℝ) ε⁻¹
    have hK_closed : IsClosed K :=
      ((isCompact_closedBall (0 : ℝ) ε⁻¹).image OnePoint.continuous_coe).isClosed
    have hK_mem : Kᶜ ∈ 𝓝 (∞ : OnePoint ℝ) := by
      refine hK_closed.isOpen_compl.mem_nhds ?_
      rintro ⟨y, -, hy⟩
      exact OnePoint.coe_ne_infty y hy
    filter_upwards [hK_mem] with η hη
    induction η using OnePoint.rec with
    | infty => simpa [invReal] using hε
    | coe y =>
      have hy_out : y ∉ Metric.closedBall (0 : ℝ) ε⁻¹ := fun hy ↦ hη ⟨y, hy, rfl⟩
      simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hy_out
      have hy0 : y ≠ 0 := by
        rintro rfl
        rw [abs_zero] at hy_out
        linarith [inv_nonneg.mpr hε.le]
      simp only [invReal, OnePoint.elim_some, dist_zero_right, Real.norm_eq_abs, abs_inv]
      exact (inv_lt_comm₀ hε (abs_pos.mpr hy0)).mp hy_out
  have hev : liftBoundaryInfty =ᶠ[𝓝 (∞ : OnePoint ℝ)]
      fun η ↦ TauCeti.pslS * upperRightHom (-invReal η) * TauCeti.pslS := by
    have h0_mem : ({((0 : ℝ) : OnePoint ℝ)} : Set (OnePoint ℝ))ᶜ ∈ 𝓝 (∞ : OnePoint ℝ) :=
      isClosed_singleton.isOpen_compl.mem_nhds (OnePoint.coe_ne_infty 0).symm
    filter_upwards [h0_mem] with η hη
    induction η using OnePoint.rec with
    | infty =>
      have hS2 : TauCeti.pslS * TauCeti.pslS = 1 := by
        conv_lhs => rhs; rw [← TauCeti.pslS_inv]
        rw [mul_inv_cancel]
      simp [liftBoundaryInfty, invReal, hS2]
    | coe y =>
      have hy : y ≠ 0 := fun h ↦ hη (by simp [h])
      simp [liftBoundaryInfty, invReal, hy]
  refine ContinuousAt.congr ?_ hev.symm
  have h1 : TauCeti.pslS * upperRightHom (-invReal (∞ : OnePoint ℝ)) * TauCeti.pslS =
      liftBoundaryInfty (∞ : OnePoint ℝ) := by
    have hS2 : TauCeti.pslS * TauCeti.pslS = 1 := by
      conv_lhs => rhs; rw [← TauCeti.pslS_inv]
      rw [mul_inv_cancel]
    simp [liftBoundaryInfty, invReal, hS2]
  have hmid : Tendsto (fun η : OnePoint ℝ ↦ upperRightHom (-invReal η))
      (𝓝 (∞ : OnePoint ℝ)) (𝓝 (upperRightHom (-invReal (∞ : OnePoint ℝ)))) :=
    (Matrix.ProjectiveSpecialLinearGroup.continuous_upperRightHom.tendsto _).comp
      hinv_tendsto.neg
  have hcont : ContinuousAt
      (fun η : OnePoint ℝ ↦ TauCeti.pslS * upperRightHom (-invReal η) * TauCeti.pslS)
      (∞ : OnePoint ℝ) :=
    (tendsto_const_nhds.mul hmid).mul tendsto_const_nhds
  simpa only [h1] using hcont

/-- Lifting a convergent sequence in `OnePoint ℝ` to a convergent sequence in `PSL(2, ℝ)`
acting on `∞`. -/
theorem exists_tendsto_smul_infty_eq {ξ : ℕ → OnePoint ℝ} {ξ₀ : OnePoint ℝ}
    (hξ : Tendsto ξ atTop (𝓝 ξ₀)) :
    ∃ (k : ℕ → PSL(2, ℝ)) (k₀ : PSL(2, ℝ)),
      (∀ n, k n • (∞ : OnePoint ℝ) = ξ n) ∧ k₀ • (∞ : OnePoint ℝ) = ξ₀ ∧
        Tendsto k atTop (𝓝 k₀) := by
  classical
  induction ξ₀ using OnePoint.rec with
  | infty =>
    have h1 : liftBoundaryInfty ∞ = 1 := rfl
    refine ⟨fun n ↦ liftBoundaryInfty (ξ n), 1, fun n ↦ liftBoundaryInfty_smul_infty (ξ n),
      one_smul _ _, ?_⟩
    rw [← h1]
    exact continuousAt_liftBoundaryInfty.tendsto.comp hξ
  | coe x₀ =>
    have hopen_coe : Set.range ((↑) : ℝ → OnePoint ℝ) ∈ 𝓝 (x₀ : OnePoint ℝ) :=
      OnePoint.isOpenEmbedding_coe.isOpen_range.mem_nhds ⟨x₀, rfl⟩
    let x : ℕ → ℝ := fun n ↦
      if h : ∃ y : ℝ, ξ n = (y : OnePoint ℝ) then Classical.choose h else x₀
    have hx_ev : ∀ᶠ n in atTop, (x n : OnePoint ℝ) = ξ n := by
      filter_upwards [hξ.eventually hopen_coe] with n hn
      rcases hn with ⟨y, hy⟩
      have hex : ∃ z : ℝ, ξ n = (z : OnePoint ℝ) := ⟨y, hy.symm⟩
      simp only [x, hex, ↓reduceDIte]
      exact (Classical.choose_spec hex).symm
    have hx_tendsto : Tendsto x atTop (𝓝 x₀) := by
      rw [OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff]
      exact hξ.congr' (Filter.EventuallyEq.symm hx_ev)
    let k : ℕ → PSL(2, ℝ) := fun n ↦
      if h : ∃ y : ℝ, ξ n = (y : OnePoint ℝ) then upperRightHom (x n) * TauCeti.pslS
      else Classical.choose (MulAction.exists_smul_eq PSL(2, ℝ) (∞ : OnePoint ℝ) (ξ n))
    refine ⟨k, upperRightHom x₀ * TauCeti.pslS, fun n ↦ ?_, ?_, ?_⟩
    · simp only [k]
      split_ifs with h
      · rw [mul_smul, TauCeti.UpperHalfPlane.pslS_smul_infty, upperRightHom_smul_coe, zero_add]
        simp only [x, h, ↓reduceDIte]
        exact (Classical.choose_spec h).symm
      · exact Classical.choose_spec (MulAction.exists_smul_eq PSL(2, ℝ) (∞ : OnePoint ℝ) (ξ n))
    · rw [mul_smul, TauCeti.UpperHalfPlane.pslS_smul_infty, upperRightHom_smul_coe, zero_add]
    · have hk_ev : k =ᶠ[atTop] fun n ↦ upperRightHom (x n) * TauCeti.pslS := by
        filter_upwards [hξ.eventually hopen_coe] with n ⟨y, hy⟩
        simp [k, show ∃ z : ℝ, ξ n = (z : OnePoint ℝ) from ⟨y, hy.symm⟩]
      refine Tendsto.congr' hk_ev.symm ?_
      exact (Matrix.ProjectiveSpecialLinearGroup.continuous_upperRightHom.tendsto _
        |>.comp hx_tendsto).mul tendsto_const_nhds

/-- Core convergence lifting step for Proposition 2.5 and Corollary 2.7: from a sequence `(γ_n)`
in `Γ` satisfying the boundary and Busemann conditions, produces `(s'_n)` in `ℝ` such that
`γ_n * horocycleFlow (s'_n) gu → gv` in `PSL(2, ℝ)`. -/
theorem exists_horocycleFlow_mul_tendsto (Γ : Subgroup PSL(2, ℝ)) (gu gv : PSL(2, ℝ))
    (γ : ℕ → Γ)
    (h_inf : Tendsto (fun n ↦ (γ n : PSL(2, ℝ)) • (gu • (∞ : OnePoint ℝ))) atTop
      (𝓝 (gv • (∞ : OnePoint ℝ))))
    (h_bus : Tendsto (fun n ↦ busemannCocycle (gu • (∞ : OnePoint ℝ))
      ((γ n : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) (geodesicLine gu 0)) atTop
      (𝓝 (busemannCocycle (gv • (∞ : OnePoint ℝ)) UpperHalfPlane.I (geodesicLine gv 0)))) :
    ∃ s : ℕ → ℝ, Tendsto (fun n ↦ (γ n : PSL(2, ℝ)) * horocycleFlow (s n) gu) atTop (𝓝 gv) := by
  obtain ⟨k, k₀, hk_inf, hk₀_inf, hk_lim⟩ := exists_tendsto_smul_infty_eq h_inf
  have hfix (n : ℕ) : ((k n)⁻¹ * (γ n : PSL(2, ℝ)) * gu) • (∞ : OnePoint ℝ) = ∞ := by
    rw [mul_smul, mul_smul, ← hk_inf n, inv_smul_smul]
  have hdecomp (n : ℕ) : ∃ s t : ℝ,
      (γ n : PSL(2, ℝ)) * horocycleFlow s gu = k n * ((dilation t : SL(2, ℝ)) : PSL(2, ℝ)) := by
    obtain ⟨s', t, hst⟩ := exists_eq_upperRightHom_mul_dilation (hfix n)
    have hcomm : upperRightHom s' * ((dilation t : SL(2, ℝ)) : PSL(2, ℝ)) =
        ((dilation t : SL(2, ℝ)) : PSL(2, ℝ)) * upperRightHom (Real.exp (-t) * s') := by
      simpa [geodesicFlow_def, horocycleFlow_def] using geodesicFlow_horocycleFlow t s' 1
    refine ⟨-(Real.exp (-t) * s'), t, ?_⟩
    rw [horocycleFlow_def, ← mul_assoc,
      show (γ n : PSL(2, ℝ)) * gu = k n * ((k n)⁻¹ * (γ n : PSL(2, ℝ)) * gu) by group,
      hst, hcomm, mul_assoc, mul_assoc, ← AddChar.map_add_eq_mul upperRightHom, add_neg_cancel,
      AddChar.map_zero_eq_one, mul_one]
  choose s t hst using hdecomp
  have ht_eq (n : ℕ) :
      busemannCocycle (gu • (∞ : OnePoint ℝ)) ((γ n : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I)
        (geodesicLine gu 0) =
      busemannCocycle (k n • (∞ : OnePoint ℝ)) UpperHalfPlane.I (geodesicLine (k n) 0) + t n := by
    have h1 : busemannCocycle (gu • (∞ : OnePoint ℝ)) ((γ n : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I)
        (geodesicLine gu 0) =
        busemannCocycle (gu • (∞ : OnePoint ℝ)) ((γ n : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I)
          (geodesicLine (horocycleFlow (s n) gu) 0) := by
      rw [← busemannCocycle_add (gu • ∞) _ (geodesicLine (horocycleFlow (s n) gu) 0),
        busemannCocycle_horocycleFlow, add_zero]
    rw [h1]
    have h2 : UpperHalfPlane.I = (γ n : PSL(2, ℝ)) • ((γ n : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) :=
      (smul_inv_smul _ _).symm
    have h3 : (γ n : PSL(2, ℝ)) • (gu • (∞ : OnePoint ℝ)) = k n • (∞ : OnePoint ℝ) := by
      rw [← horocycleFlow_smul_infty (s n), ← mul_smul, hst n, mul_smul, dilation_smul_infty]
    have h4 : (γ n : PSL(2, ℝ)) • geodesicLine (horocycleFlow (s n) gu) 0 =
        geodesicLine (k n) (t n) := by
      rw [smul_geodesicLine, hst n, geodesicLine_mul_dilation, add_zero]
    calc busemannCocycle (gu • (∞ : OnePoint ℝ)) ((γ n : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I)
            (geodesicLine (horocycleFlow (s n) gu) 0)
        = busemannCocycle ((γ n : PSL(2, ℝ)) • (gu • (∞ : OnePoint ℝ)))
            ((γ n : PSL(2, ℝ)) • ((γ n : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I))
            ((γ n : PSL(2, ℝ)) • geodesicLine (horocycleFlow (s n) gu) 0) :=
            (busemannCocycle_smul _ _ _ _).symm
      _ = busemannCocycle (k n • (∞ : OnePoint ℝ)) UpperHalfPlane.I (geodesicLine (k n) (t n)) := by
            rw [h3, ← h2, h4]
      _ = busemannCocycle (k n • (∞ : OnePoint ℝ)) UpperHalfPlane.I (geodesicLine (k n) 0) +
            busemannCocycle (k n • (∞ : OnePoint ℝ)) (geodesicLine (k n) 0)
              (geodesicLine (k n) (t n)) :=
            (busemannCocycle_add _ _ _ _).symm
      _ = busemannCocycle (k n • (∞ : OnePoint ℝ)) UpperHalfPlane.I
            (geodesicLine (k n) 0) + t n := by
            rw [busemannCocycle_geodesicLine]
  let t₀ : ℝ := busemannCocycle (gv • (∞ : OnePoint ℝ)) UpperHalfPlane.I (geodesicLine gv 0) -
    busemannCocycle (k₀ • (∞ : OnePoint ℝ)) UpperHalfPlane.I (geodesicLine k₀ 0)
  have ht_lim : Tendsto t atTop (𝓝 t₀) := by
    have hk_bus : Tendsto (fun n ↦
        busemannCocycle (k n • (∞ : OnePoint ℝ)) UpperHalfPlane.I (geodesicLine (k n) 0))
        atTop (𝓝 (busemannCocycle (k₀ • (∞ : OnePoint ℝ)) UpperHalfPlane.I (geodesicLine k₀ 0))) :=
      (continuous_busemannCocycle_geodesicLine_zero.tendsto k₀).comp hk_lim
    have hdiff := h_bus.sub hk_bus
    refine hdiff.congr fun n ↦ ?_
    rw [ht_eq n]
    ring
  have h_range : k₀ * ((dilation t₀ : SL(2, ℝ)) : PSL(2, ℝ)) ∈
      Set.range (fun r ↦ horocycleFlow r gv) := by
    rw [mem_range_horocycleFlow_iff]
    refine ⟨?_, ?_⟩
    · rw [mul_smul, dilation_smul_infty, hk₀_inf]
    · have h1 : geodesicLine (k₀ * ((dilation t₀ : SL(2, ℝ)) : PSL(2, ℝ))) 0 =
          geodesicLine k₀ t₀ := by
        simp [geodesicLine_mul_dilation]
      rw [← hk₀_inf, h1]
      have h2 : busemannCocycle (gv • (∞ : OnePoint ℝ)) UpperHalfPlane.I (geodesicLine k₀ t₀) =
          busemannCocycle (gv • (∞ : OnePoint ℝ)) UpperHalfPlane.I (geodesicLine gv 0) := by
        rw [← hk₀_inf, ← busemannCocycle_add (k₀ • ∞) _ (geodesicLine k₀ 0),
          busemannCocycle_geodesicLine]
        dsimp [t₀]
        rw [hk₀_inf]
        ring
      have h3 := busemannCocycle_add (gv • (∞ : OnePoint ℝ)) UpperHalfPlane.I
        (geodesicLine k₀ t₀) (geodesicLine gv 0)
      rw [h2] at h3
      rw [hk₀_inf]
      linarith
  obtain ⟨s₀, hs₀⟩ := h_range
  have hdil_cont : Continuous (fun r : ℝ ↦ ((dilation r : SL(2, ℝ)) : PSL(2, ℝ))) := by
    refine continuous_quot_mk.comp (Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _)
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, coe_dilation, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      fun_prop
  refine ⟨fun n ↦ s n - s₀, ?_⟩
  have h1 : Tendsto (fun n ↦ (k n * ((dilation (t n) : SL(2, ℝ)) : PSL(2, ℝ))) *
      upperRightHom (-s₀)) atTop
      (𝓝 ((k₀ * ((dilation t₀ : SL(2, ℝ)) : PSL(2, ℝ))) * upperRightHom (-s₀))) :=
    (hk_lim.mul (hdil_cont.tendsto t₀ |>.comp ht_lim)).mul tendsto_const_nhds
  have hlim_eq : (k₀ * ((dilation t₀ : SL(2, ℝ)) : PSL(2, ℝ))) * upperRightHom (-s₀) = gv := by
    dsimp only at hs₀
    rw [← hs₀, horocycleFlow_def, mul_assoc, ← AddChar.map_add_eq_mul upperRightHom,
      add_neg_cancel, AddChar.map_zero_eq_one, mul_one]
  rw [hlim_eq] at h1
  refine h1.congr fun n ↦ ?_
  dsimp only
  rw [sub_eq_add_neg, horocycleFlow_add, horocycleFlow_def, ← mul_assoc, hst n]


end Papers.arxiv_2512_13519
