module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Tombinski, "Characterisation of
   geodesic-preserving functions", arXiv:2509.17814, https://arxiv.org/abs/2509.17814. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Complex.KobayashiHyperbolicity
public import PaperLib.Geometry.Hyperbolic.SiegelSpace.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Complex.Conformal.Poincare.OrthogonalCircle
public import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Equivalence
public import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Core Definitions for Geodesic-Preserving Holomorphic Mappings

Foundational definitions for geodesic-preserving holomorphic mappings on the open unit disc
$\mathbb{D} \subset \mathbb{C}$, simply connected and Jordan planar domains, the Euclidean unit
ball $\mathbb{B}^n \subset \mathbb{C}^n$, and the Siegel domain $\mathcal{S}_n$, together with
elementary invariance, Möbius conjugation, and Cayley-transform properties.

## Main declarations

* `Papers.arxiv_2509_17814.IsGeodesicPreserving`: holomorphic maps sending every geodesic in a
  source family $\mathfrak{F}_1$ into a geodesic in a target family $\mathfrak{F}_2$.
* `Papers.arxiv_2509_17814.isGeodesicPreserving_const`,
  `Papers.arxiv_2509_17814.IsGeodesicPreserving.comp`,
  `Papers.arxiv_2509_17814.isGeodesicPreserving_conj_iff`: constant-map membership, composition,
  and biholomorphic conjugation invariance.
* `Papers.arxiv_2509_17814.discGeodesicLines`,
  `Papers.arxiv_2509_17814.discGeodesicsThrough`,
  `Papers.arxiv_2509_17814.discDiameter`: Poincaré/Kobayashi geodesic lines in $\mathbb{D}$ and
  the subfamily $\mathfrak{G}^{\mathbb{D}}_a$ accumulating at $a \in \overline{\mathbb{D}}$.
* `Papers.arxiv_2509_17814.discMoebius`, `Papers.arxiv_2509_17814.discCayley`,
  `Papers.arxiv_2509_17814.discCayleyInv`: disc Möbius automorphisms and the Cayley transform
  $\mathbb{D} \leftrightarrow \{\mathrm{Re}(w) > 0\}$.
* `Papers.arxiv_2509_17814.ballDiameter`, `Papers.arxiv_2509_17814.ballGeodesicsThroughZero`,
  `Papers.arxiv_2509_17814.ballMobius`,
  `Papers.arxiv_2509_17814.ballGeodesicsThroughInterior`,
  `Papers.arxiv_2509_17814.siegelDomainBall`, `Papers.arxiv_2509_17814.ballCayley`,
  `Papers.arxiv_2509_17814.ballCayleyInv`, `Papers.arxiv_2509_17814.siegelVerticalGeodesics`,
  `Papers.arxiv_2509_17814.ballGeodesicsThroughE1`: geodesic families, Möbius involutions, and
  Cayley transform for $\mathbb{B}^n$ and the Siegel domain $\mathcal{S}_n$.
* `Papers.arxiv_2509_17814.IsComplexGeodesic`, `Papers.arxiv_2509_17814.IsBallComplexGeodesic`,
  `Papers.arxiv_2509_17814.IsStronglyLinearlyConvex`: complex geodesics and strongly linearly
  convex domains in $\mathbb{C}^n$.

## Source correspondence

* Introduction (`\begin{df*}`, `main__3_.tex:48-52`): `IsGeodesicPreserving`,
  `isGeodesicPreserving_const`.
* Introduction (`main__3_.tex:59-63`): `discGeodesicLines`, `discGeodesicsThrough`,
  `ballGeodesicsThroughZero`, `ballGeodesicsThroughInterior`, `ballGeodesicsThroughE1`.
* Section 2 (`main__3_.tex:164-231`): `discMoebius`, `discCayley`, `discCayleyInv`,
  `imageFamily`, `isGeodesicPreserving_conj_iff`.
* Section 3 (`main__3_.tex:269-304`): `IsComplexGeodesic`, `IsStronglyLinearlyConvex`,
  `ballMobius`, `siegelDomainBall`, `ballCayley`, `ballCayleyInv`, `siegelVerticalGeodesics`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2509_17814

/-! ### 1. Geodesic-preserving holomorphic maps -/

/-- A holomorphic map `f : E₁ → E₂` between open domains `Ω₁ ⊆ E₁` and `Ω₂ ⊆ E₂` is
*geodesic-preserving* between families `F₁ : Set (Set E₁)` and `F₂ : Set (Set E₂)`
($f \in GP(\mathfrak{F}_1, \mathfrak{F}_2)$) if `f` maps `Ω₁` into `Ω₂` and for every
`γ₁ ∈ F₁` there exists `γ₂ ∈ F₂` such that `f '' γ₁ ⊆ γ₂`. -/
def IsGeodesicPreserving {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (Ω₁ : Set E₁) (Ω₂ : Set E₂) (F₁ : Set (Set E₁)) (F₂ : Set (Set E₂))
    (f : E₁ → E₂) : Prop :=
  DifferentiableOn ℂ f Ω₁ ∧ MapsTo f Ω₁ Ω₂ ∧ ∀ γ₁ ∈ F₁, ∃ γ₂ ∈ F₂, f '' γ₁ ⊆ γ₂

theorem isGeodesicPreserving_def {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (Ω₁ : Set E₁) (Ω₂ : Set E₂) (F₁ : Set (Set E₁)) (F₂ : Set (Set E₂))
    (f : E₁ → E₂) :
    IsGeodesicPreserving Ω₁ Ω₂ F₁ F₂ f =
      (DifferentiableOn ℂ f Ω₁ ∧ MapsTo f Ω₁ Ω₂ ∧ ∀ γ₁ ∈ F₁, ∃ γ₂ ∈ F₂, f '' γ₁ ⊆ γ₂) :=
  rfl

@[simp, grind =]
theorem isGeodesicPreserving_iff {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (Ω₁ : Set E₁) (Ω₂ : Set E₂) (F₁ : Set (Set E₁)) (F₂ : Set (Set E₂))
    (f : E₁ → E₂) :
    IsGeodesicPreserving Ω₁ Ω₂ F₁ F₂ f ↔
      DifferentiableOn ℂ f Ω₁ ∧ MapsTo f Ω₁ Ω₂ ∧ ∀ γ₁ ∈ F₁, ∃ γ₂ ∈ F₂, f '' γ₁ ⊆ γ₂ :=
  Iff.rfl

/-- Every constant map sending `Ω₁` to a point `c ∈ Ω₂` lying on some geodesic `γ₂ ∈ F₂`
belongs to `GP(F₁, F₂)`. -/
theorem isGeodesicPreserving_const {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    {Ω₁ : Set E₁} {Ω₂ : Set E₂} {F₁ : Set (Set E₁)} {F₂ : Set (Set E₂)}
    {c : E₂} (hc : c ∈ Ω₂) {γ₂ : Set E₂} (hγ₂ : γ₂ ∈ F₂) (hcγ₂ : c ∈ γ₂) :
    IsGeodesicPreserving Ω₁ Ω₂ F₁ F₂ (fun _ ↦ c) := by
  refine ⟨differentiableOn_const c, fun _ _ ↦ hc, fun _ _ ↦ ⟨γ₂, hγ₂, ?_⟩⟩
  rintro _ ⟨_, _, rfl⟩
  exact hcγ₂

/-- Composition of geodesic-preserving maps is geodesic-preserving. -/
theorem IsGeodesicPreserving.comp {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    {Ω₁ : Set E₁} {Ω₂ : Set E₂} {Ω₃ : Set E₃}
    {F₁ : Set (Set E₁)} {F₂ : Set (Set E₂)} {F₃ : Set (Set E₃)}
    {f : E₁ → E₂} {g : E₂ → E₃}
    (hg : IsGeodesicPreserving Ω₂ Ω₃ F₂ F₃ g) (hf : IsGeodesicPreserving Ω₁ Ω₂ F₁ F₂ f) :
    IsGeodesicPreserving Ω₁ Ω₃ F₁ F₃ (g ∘ f) := by
  refine ⟨hg.1.comp hf.1 hf.2.1, hg.2.1.comp hf.2.1, fun γ₁ hγ₁ ↦ ?_⟩
  obtain ⟨γ₂, hγ₂, hsub₁⟩ := hf.2.2 γ₁ hγ₁
  obtain ⟨γ₃, hγ₃, hsub₂⟩ := hg.2.2 γ₂ hγ₂
  refine ⟨γ₃, hγ₃, ?_⟩
  rw [image_comp]
  exact (image_mono hsub₁).trans hsub₂

/-- Transporting a family of sets along a map `Φ`. -/
def imageFamily {E₁ E₂ : Type*} (Φ : E₁ → E₂) (F : Set (Set E₁)) : Set (Set E₂) :=
  (fun γ ↦ Φ '' γ) '' F

theorem imageFamily_def {E₁ E₂ : Type*} (Φ : E₁ → E₂) (F : Set (Set E₁)) :
    imageFamily Φ F = (fun γ ↦ Φ '' γ) '' F :=
  rfl

@[simp, grind =]
theorem mem_imageFamily_iff {E₁ E₂ : Type*} (Φ : E₁ → E₂) (F : Set (Set E₁)) (γ₂ : Set E₂) :
    γ₂ ∈ imageFamily Φ F ↔ ∃ γ₁ ∈ F, Φ '' γ₁ = γ₂ :=
  Iff.rfl

/-- Conjugation equivalence for `IsGeodesicPreserving` under biholomorphisms `Φ₁ : Ω₁' ≃ Ω₁`
and `Φ₂ : Ω₂' ≃ Ω₂`, for a map `f` mapping `Ω₁` into `Ω₂`. -/
theorem isGeodesicPreserving_conj_iff {E₁ E₂ E₁' E₂' : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup E₁'] [NormedSpace ℂ E₁'] [NormedAddCommGroup E₂'] [NormedSpace ℂ E₂']
    {Ω₁ : Set E₁} {Ω₂ : Set E₂} {Ω₁' : Set E₁'} {Ω₂' : Set E₂'}
    {F₁' : Set (Set E₁')} {F₂' : Set (Set E₂')}
    {Φ₁ : E₁' → E₁} {Φ₁Inv : E₁ → E₁'} {Φ₂ : E₂' → E₂} {Φ₂Inv : E₂ → E₂'}
    (hΦ₁d : DifferentiableOn ℂ Φ₁ Ω₁') (hΦ₁m : MapsTo Φ₁ Ω₁' Ω₁)
    (hΦ₁Invd : DifferentiableOn ℂ Φ₁Inv Ω₁) (hΦ₁Invm : MapsTo Φ₁Inv Ω₁ Ω₁')
    (hΦ₁R : RightInvOn Φ₁Inv Φ₁ Ω₁)
    (hΦ₂d : DifferentiableOn ℂ Φ₂ Ω₂')
    (hΦ₂Invd : DifferentiableOn ℂ Φ₂Inv Ω₂) (hΦ₂Invm : MapsTo Φ₂Inv Ω₂ Ω₂')
    (hΦ₂L : LeftInvOn Φ₂Inv Φ₂ Ω₂') (hΦ₂R : RightInvOn Φ₂Inv Φ₂ Ω₂)
    (hF₁_sub : ∀ γ ∈ F₁', γ ⊆ Ω₁') (hF₂_sub : ∀ γ ∈ F₂', γ ⊆ Ω₂')
    {f : E₁ → E₂} (hfm : MapsTo f Ω₁ Ω₂) :
    IsGeodesicPreserving Ω₁ Ω₂ (imageFamily Φ₁ F₁') (imageFamily Φ₂ F₂') f ↔
      IsGeodesicPreserving Ω₁' Ω₂' F₁' F₂' (Φ₂Inv ∘ f ∘ Φ₁) := by
  constructor
  · rintro ⟨hfd, -, hfGP⟩
    refine ⟨hΦ₂Invd.comp (hfd.comp hΦ₁d hΦ₁m) (hfm.comp hΦ₁m),
      hΦ₂Invm.comp (hfm.comp hΦ₁m), fun γ₁' hγ₁' ↦ ?_⟩
    obtain ⟨_, ⟨γ₂', hγ₂', rfl⟩, hsub⟩ := hfGP (Φ₁ '' γ₁') ⟨γ₁', hγ₁', rfl⟩
    refine ⟨γ₂', hγ₂', ?_⟩
    rintro _ ⟨x', hx', rfl⟩
    obtain ⟨y', hy', hy'_eq⟩ := hsub ⟨Φ₁ x', ⟨x', hx', rfl⟩, rfl⟩
    simp only [Function.comp_apply, ← hy'_eq, hΦ₂L (hF₂_sub γ₂' hγ₂' hy')]
    exact hy'
  · rintro ⟨hgd, hgm, hgGP⟩
    have hfd : DifferentiableOn ℂ f Ω₁ := by
      refine (hΦ₂d.comp (hgd.comp hΦ₁Invd hΦ₁Invm) (hgm.comp hΦ₁Invm)).congr fun x hx ↦ ?_
      simp only [Function.comp_apply, hΦ₁R hx, hΦ₂R (hfm hx)]
    refine ⟨hfd, hfm, ?_⟩
    rintro _ ⟨γ₁', hγ₁', rfl⟩
    obtain ⟨γ₂', hγ₂', hsub⟩ := hgGP γ₁' hγ₁'
    refine ⟨Φ₂ '' γ₂', ⟨γ₂', hγ₂', rfl⟩, ?_⟩
    rintro _ ⟨_, ⟨x', hx', rfl⟩, rfl⟩
    have hmem : Φ₂Inv (f (Φ₁ x')) ∈ γ₂' := hsub ⟨x', hx', rfl⟩
    exact ⟨Φ₂Inv (f (Φ₁ x')), hmem, hΦ₂R (hfm (hΦ₁m (hF₁_sub γ₁' hγ₁' hx')))⟩

/-! ### 2. Unit disc geodesic lines, Möbius transformations, and Cayley transform -/

/-- The Euclidean diameter of the open unit disc in direction `u : Circle`, namely
`{u * r | r ∈ (-1, 1)}`. -/
def discDiameter (u : Circle) : Set ℂ :=
  {z : ℂ | ∃ r ∈ Ioo (-1 : ℝ) 1, z = (u : ℂ) * (r : ℂ)}

theorem discDiameter_def (u : Circle) :
    discDiameter u = {z : ℂ | ∃ r ∈ Ioo (-1 : ℝ) 1, z = (u : ℂ) * (r : ℂ)} :=
  rfl

theorem discDiameter_subset_ball (u : Circle) : discDiameter u ⊆ ball (0 : ℂ) 1 := by
  rintro z ⟨r, hr, rfl⟩
  rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_lt]
  exact hr

theorem zero_mem_discDiameter (u : Circle) : (0 : ℂ) ∈ discDiameter u :=
  ⟨0, ⟨by norm_num, by norm_num⟩, by simp⟩

/-- The Euclidean diameter `discDiameter u` equals `ball 0 1 ∩ {z | (conj u * z).im = 0}`. -/
theorem discDiameter_eq_ball_inter_setOf_im (u : Circle) :
    discDiameter u = ball (0 : ℂ) 1 ∩ {z : ℂ | (starRingEnd ℂ (u : ℂ) * z).im = 0} := by
  have hnorm_mul : starRingEnd ℂ (u : ℂ) * (u : ℂ) = 1 := by
    rw [mul_comm, Complex.mul_conj]
    norm_cast
    rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
  ext z
  simp only [discDiameter, mem_ofPred_eq, mem_inter_iff, mem_ball_zero_iff]
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact hr
    · rw [← mul_assoc, hnorm_mul, one_mul, Complex.ofReal_im]
  · rintro ⟨hz, him⟩
    have hreal : ((starRingEnd ℂ (u : ℂ) * z).re : ℂ) = starRingEnd ℂ (u : ℂ) * z :=
      Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr him)
    refine ⟨(starRingEnd ℂ (u : ℂ) * z).re, ?_, ?_⟩
    · have habs : |(starRingEnd ℂ (u : ℂ) * z).re| < 1 := by
        rw [← Real.norm_eq_abs, ← Complex.norm_real, hreal, norm_mul, norm_conj, Circle.norm_coe,
          one_mul]
        exact hz
      exact abs_lt.mp habs
    · have hnorm_mul' : (u : ℂ) * starRingEnd ℂ (u : ℂ) = 1 := by
        rw [mul_comm] at hnorm_mul; exact hnorm_mul
      rw [hreal, ← mul_assoc, hnorm_mul', one_mul]

/-- The family of Poincaré/Kobayashi geodesic lines in the open unit disc `ball (0 : ℂ) 1`. -/
def discGeodesicLines : Set (Set ℂ) :=
  {S : Set ℂ | ∃ γ : ℝ → TauCeti.PoincareDisc, Isometry γ ∧
    Set.range (fun t : ℝ ↦ ((TauCeti.PoincareDisc.toUnitDisc (γ t) : Complex.UnitDisc) : ℂ)) = S}

theorem discGeodesicLines_subset_ball {γ : Set ℂ} (hγ : γ ∈ discGeodesicLines) :
    γ ⊆ ball (0 : ℂ) 1 := by
  rcases hγ with ⟨g, -, rfl⟩
  rintro _ ⟨t, rfl⟩
  exact TauCeti.PoincareDisc.coe_mem_ball (g t)

/-- Every Euclidean diameter `discDiameter u` is a geodesic line in `discGeodesicLines`. -/
theorem discDiameter_mem_discGeodesicLines (u : Circle) : discDiameter u ∈ discGeodesicLines := by
  rw [discDiameter_eq_ball_inter_setOf_im]
  exact (TauCeti.PoincareDisc.exists_isometry_range_coe_toUnitDisc_eq_iff).mpr
    (Or.inl ⟨starRingEnd ℂ (u : ℂ), by rw [norm_conj, Circle.norm_coe], rfl⟩)

/-- The family $\mathfrak{G}^{\mathbb{D}}_a$ of geodesic lines in `ball (0 : ℂ) 1` whose closure
contains `a`. -/
def discGeodesicsThrough (a : ℂ) : Set (Set ℂ) :=
  {γ ∈ discGeodesicLines | a ∈ closure γ}

theorem discGeodesicsThrough_subset_ball (a : ℂ) {γ : Set ℂ} (hγ : γ ∈ discGeodesicsThrough a) :
    γ ⊆ ball (0 : ℂ) 1 :=
  discGeodesicLines_subset_ball hγ.1

/-- The geodesics in $\mathfrak{G}^{\mathbb{D}}_0$ are precisely the Euclidean diameters
`discDiameter u` (`u : Circle`). -/
theorem mem_discGeodesicsThrough_zero_iff (γ : Set ℂ) :
    γ ∈ discGeodesicsThrough 0 ↔ ∃ u : Circle, γ = discDiameter u := by
  constructor
  · rintro ⟨hγ, h0⟩
    rcases (TauCeti.PoincareDisc.exists_isometry_range_coe_toUnitDisc_eq_iff).mp hγ with
      ⟨v, hv, rfl⟩ | ⟨c, R, hR, horth, rfl⟩
    · obtain ⟨u, hu⟩ : ∃ u : Circle, (u : ℂ) = starRingEnd ℂ v :=
        ⟨⟨_, mem_sphere_zero_iff_norm.mpr (by rw [norm_conj, hv])⟩, rfl⟩
      refine ⟨u, ?_⟩
      rw [discDiameter_eq_ball_inter_setOf_im, hu, Complex.conj_conj]
    · exfalso
      have hsub : closure (ball (0 : ℂ) 1 ∩ sphere c R) ⊆ sphere c R :=
        (closure_mono inter_subset_right).trans isClosed_sphere.closure_subset
      have h0s : (0 : ℂ) ∈ sphere c R := hsub h0
      rw [mem_sphere_iff_norm, zero_sub, norm_neg] at h0s
      have hsq : ‖c‖ ^ 2 = R ^ 2 := by rw [h0s]
      linarith
  · rintro ⟨u, rfl⟩
    exact ⟨discDiameter_mem_discGeodesicLines u, subset_closure (zero_mem_discDiameter u)⟩

/-- Standard disc Möbius automorphism $M_a(z) = \frac{z + a}{1 + \bar{a} z}$ sending
$0 \mapsto a$. -/
noncomputable def discMoebius (a z : ℂ) : ℂ :=
  (z + a) / (1 + starRingEnd ℂ a * z)

/-- Inverse disc Möbius automorphism $M_a^{-1}(z) = \frac{z - a}{1 - \bar{a} z}$ sending
$a \mapsto 0$. -/
noncomputable def discMoebiusInv (a z : ℂ) : ℂ :=
  (z - a) / (1 - starRingEnd ℂ a * z)

theorem discMoebius_zero_arg (a : ℂ) : discMoebius a 0 = a := by
  simp [discMoebius]

theorem discMoebiusInv_self (a : ℂ) : discMoebiusInv a a = 0 := by
  simp [discMoebiusInv]

theorem mapsTo_ball_discMoebius {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    MapsTo (discMoebius a) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  intro z hz
  have hneg : ‖-a‖ < 1 := by simpa using mem_ball_zero_iff.mp ha
  have hm := TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hneg hz
  simpa only [discMoebius, sub_neg_eq_add, map_neg, neg_mul] using hm

theorem mapsTo_ball_discMoebiusInv {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    MapsTo (discMoebiusInv a) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
  TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (mem_ball_zero_iff.mp ha)

theorem differentiableOn_discMoebius {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (discMoebius a) (ball (0 : ℂ) 1) := by
  have hneg : ‖-a‖ < 1 := by simpa using mem_ball_zero_iff.mp ha
  have hd := TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hneg
  have heq : (fun z : ℂ ↦ (z - -a) / (1 - starRingEnd ℂ (-a) * z)) = discMoebius a := by
    ext z; simp [discMoebius, sub_neg_eq_add, neg_mul]
  rwa [heq] at hd

theorem differentiableOn_discMoebiusInv {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (discMoebiusInv a) (ball (0 : ℂ) 1) :=
  TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one (mem_ball_zero_iff.mp ha)

theorem leftInvOn_discMoebius {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    LeftInvOn (discMoebiusInv a) (discMoebius a) (ball (0 : ℂ) 1) := by
  intro z hz
  have hneg : ‖-a‖ < 1 := by simpa using mem_ball_zero_iff.mp ha
  have hl := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hneg hz
  simpa only [discMoebius, discMoebiusInv, sub_neg_eq_add, map_neg, neg_mul, neg_neg] using hl

theorem rightInvOn_discMoebius {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    RightInvOn (discMoebiusInv a) (discMoebius a) (ball (0 : ℂ) 1) := by
  intro z hz
  have hl := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one (mem_ball_zero_iff.mp ha) hz
  simpa only [discMoebius, discMoebiusInv, sub_neg_eq_add, map_neg, neg_mul] using hl

/-- For `a ∈ ball (0 : ℂ) 1`, `discMoebius a` maps `discGeodesicsThrough 0` bijectively onto
`discGeodesicsThrough a`. -/
theorem discGeodesicsThrough_interior {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    discGeodesicsThrough a = imageFamily (discMoebius a) (discGeodesicsThrough 0) := by
  let ad : Complex.UnitDisc := Complex.UnitDisc.mk a (mem_ball_zero_iff.mp ha)
  have hiso : Isometry (fun p : TauCeti.PoincareDisc ↦
      Complex.UnitDisc.toPoincare
        (TauCeti.unitDiscMoebius ad (TauCeti.PoincareDisc.toUnitDisc p))) :=
    TauCeti.PoincareDisc.isometry_unitDiscMoebius ad
  have hisoSymm : Isometry (fun p : TauCeti.PoincareDisc ↦
      Complex.UnitDisc.toPoincare
        (TauCeti.unitDiscMoebius (-ad) (TauCeti.PoincareDisc.toUnitDisc p))) :=
    TauCeti.PoincareDisc.isometry_unitDiscMoebius (-ad)
  have hcoeInv : ∀ u : Complex.UnitDisc,
      ((TauCeti.unitDiscMoebius ad u : Complex.UnitDisc) : ℂ) = discMoebiusInv a (u : ℂ) := by
    intro u; simp [TauCeti.coe_unitDiscMoebius, discMoebiusInv, ad]
  have hcoeFwd : ∀ u : Complex.UnitDisc,
      ((TauCeti.unitDiscMoebius (-ad) u : Complex.UnitDisc) : ℂ) = discMoebius a (u : ℂ) := by
    intro u; simp [TauCeti.coe_unitDiscMoebius, discMoebius, ad, sub_neg_eq_add, neg_mul]
  have hcontFwd : ContinuousOn (discMoebius a) (ball (0 : ℂ) 1) :=
    (differentiableOn_discMoebius ha).continuousOn
  have hcontInv : ContinuousOn (discMoebiusInv a) (ball (0 : ℂ) 1) :=
    (differentiableOn_discMoebiusInv ha).continuousOn
  ext γ
  simp only [discGeodesicsThrough, mem_ofPred_eq, mem_imageFamily_iff]
  constructor
  · rintro ⟨⟨g, hg, rfl⟩, ha_cl⟩
    refine ⟨discMoebiusInv a ''
        Set.range (fun t : ℝ ↦ ((TauCeti.PoincareDisc.toUnitDisc (g t) : Complex.UnitDisc) : ℂ)),
      ⟨⟨fun t ↦ Complex.UnitDisc.toPoincare
          (TauCeti.unitDiscMoebius ad (TauCeti.PoincareDisc.toUnitDisc (g t))),
        hiso.comp hg, ?_⟩, ?_⟩, ?_⟩
    · ext w
      simp only [mem_range, mem_image, TauCeti.PoincareDisc.toUnitDisc_toPoincare]
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨_, ⟨t, rfl⟩, (hcoeInv (TauCeti.PoincareDisc.toUnitDisc (g t))).symm⟩
      · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
        exact ⟨t, hcoeInv (TauCeti.PoincareDisc.toUnitDisc (g t))⟩
    · rw [← discMoebiusInv_self a]
      have hnhds : ball (0 : ℂ) 1 ∈ 𝓝 a := isOpen_ball.mem_nhds ha
      exact ((hcontInv.continuousAt hnhds).continuousWithinAt).mem_closure_image ha_cl
    · ext w
      simp only [mem_image, mem_range]
      constructor
      · rintro ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, rfl⟩
        have hmem := TauCeti.PoincareDisc.coe_mem_ball (g t)
        exact ⟨t, (rightInvOn_discMoebius ha hmem).symm⟩
      · rintro ⟨t, rfl⟩
        have hmem := TauCeti.PoincareDisc.coe_mem_ball (g t)
        exact ⟨discMoebiusInv a _, ⟨_, ⟨t, rfl⟩, rfl⟩, rightInvOn_discMoebius ha hmem⟩
  · rintro ⟨γ₀, ⟨⟨g₀, hg₀, rfl⟩, h0_cl⟩, rfl⟩
    refine ⟨⟨fun t ↦ Complex.UnitDisc.toPoincare
        (TauCeti.unitDiscMoebius (-ad) (TauCeti.PoincareDisc.toUnitDisc (g₀ t))),
      hisoSymm.comp hg₀, ?_⟩, ?_⟩
    · ext w
      simp only [mem_range, mem_image, TauCeti.PoincareDisc.toUnitDisc_toPoincare]
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨_, ⟨t, rfl⟩, (hcoeFwd (TauCeti.PoincareDisc.toUnitDisc (g₀ t))).symm⟩
      · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
        exact ⟨t, hcoeFwd (TauCeti.PoincareDisc.toUnitDisc (g₀ t))⟩
    · have hnhds : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)
      have h0_img := ((hcontFwd.continuousAt hnhds).continuousWithinAt).mem_closure_image h0_cl
      rwa [discMoebius_zero_arg] at h0_img

/-- The Cayley transform $C(z) = \frac{1 + z}{1 - z}$ mapping $\mathbb{D}$ onto the open right
half-plane $\{\mathrm{Re}(w) > 0\}$. -/
noncomputable def discCayley (z : ℂ) : ℂ :=
  (1 + z) / (1 - z)

/-- The inverse Cayley transform $C^{-1}(w) = \frac{w - 1}{w + 1}$ mapping $\{\mathrm{Re}(w) > 0\}$
onto $\mathbb{D}$. -/
noncomputable def discCayleyInv (w : ℂ) : ℂ :=
  (w - 1) / (w + 1)

/-- The open right half-plane $\mathbb{H}_R = \{w \in \mathbb{C} \mid 0 < \mathrm{Re}(w)\}$. -/
def rightHalfPlane : Set ℂ :=
  {w : ℂ | 0 < w.re}

/-- Horizontal geodesic ray $\{t + i y_0 \mid t > 0\}$ in `rightHalfPlane`. -/
def rightHalfPlaneHorizRay (y₀ : ℝ) : Set ℂ :=
  {w : ℂ | ∃ t : ℝ, 0 < t ∧ w = (t : ℂ) + (y₀ : ℂ) * I}

theorem isOpen_rightHalfPlane : IsOpen rightHalfPlane :=
  isOpen_lt continuous_const Complex.continuous_re

theorem mapsTo_discCayley : MapsTo discCayley (ball (0 : ℂ) 1) rightHalfPlane := by
  intro z hz
  have h1z : 1 - z ≠ 0 := by
    intro h0
    have h1 : z = 1 := (sub_eq_zero.mp h0).symm
    rw [mem_ball_zero_iff, h1, norm_one] at hz
    exact lt_irrefl 1 hz
  rw [rightHalfPlane, mem_ofPred_eq, discCayley, Complex.div_re, ← add_div]
  have hnum : (1 + z).re * (1 - z).re + (1 + z).im * (1 - z).im = 1 - ‖z‖ ^ 2 := by
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hnum]
  have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hpos1 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hpos2 : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.mpr h1z
  positivity

theorem mapsTo_discCayleyInv : MapsTo discCayleyInv rightHalfPlane (ball (0 : ℂ) 1) := by
  intro w hw
  rw [rightHalfPlane, mem_ofPred_eq] at hw
  have hw1 : w + 1 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  rw [mem_ball_zero_iff, discCayleyInv, norm_div, div_lt_one (norm_pos_iff.mpr hw1),
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
  linarith

theorem differentiableOn_discCayley : DifferentiableOn ℂ discCayley (ball (0 : ℂ) 1) := by
  intro z hz
  have h1z : 1 - z ≠ 0 := by
    intro h0
    have h1 : z = 1 := (sub_eq_zero.mp h0).symm
    rw [mem_ball_zero_iff, h1, norm_one] at hz
    exact lt_irrefl 1 hz
  exact ((differentiableAt_const (1 : ℂ)).add differentiableAt_id).div
    ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id) h1z |>.differentiableWithinAt

theorem differentiableOn_discCayleyInv : DifferentiableOn ℂ discCayleyInv rightHalfPlane := by
  intro w hw
  rw [rightHalfPlane, mem_ofPred_eq] at hw
  have hw1 : w + 1 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  exact (differentiableAt_id.sub (differentiableAt_const (1 : ℂ))).div
    (differentiableAt_id.add (differentiableAt_const (1 : ℂ))) hw1 |>.differentiableWithinAt

theorem leftInvOn_discCayley : LeftInvOn discCayleyInv discCayley (ball (0 : ℂ) 1) := by
  intro z hz
  have h1z : 1 - z ≠ 0 := by
    intro h0
    have h1 : z = 1 := (sub_eq_zero.mp h0).symm
    rw [mem_ball_zero_iff, h1, norm_one] at hz
    exact lt_irrefl 1 hz
  simp only [discCayley, discCayleyInv]
  have hden : (1 + z) / (1 - z) + 1 ≠ 0 := by
    rw [div_add_one h1z]
    exact div_ne_zero (by ring_nf; norm_num) h1z
  field_simp [h1z, hden]
  ring

theorem rightInvOn_discCayley : RightInvOn discCayleyInv discCayley rightHalfPlane := by
  intro w hw
  rw [rightHalfPlane, mem_ofPred_eq] at hw
  have hw1 : w + 1 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  simp only [discCayley, discCayleyInv]
  have hden : 1 - (w - 1) / (w + 1) ≠ 0 := by
    rw [one_sub_div hw1]
    exact div_ne_zero (by ring_nf; norm_num) hw1
  field_simp [hw1, hden]
  ring

private lemma discCayleyInv_on_ray_circle (t : ℝ) {y₀ : ℝ} (hy₀ : y₀ ≠ 0) :
    2 * (starRingEnd ℂ (1 + (y₀⁻¹ : ℝ) * I) * discCayleyInv ((t : ℂ) + (y₀ : ℂ) * I)).re =
      ‖discCayleyInv ((t : ℂ) + (y₀ : ℂ) * I)‖ ^ 2 + 1 := by
  let w : ℂ := (t : ℂ) + (y₀ : ℂ) * I
  have hw_re : w.re = t := by simp [w]
  have hw_im : w.im = y₀ := by simp [w]
  have h1 : (discCayleyInv w).re = ((t ^ 2 + y₀ ^ 2 - 1) / ((t + 1) ^ 2 + y₀ ^ 2)) := by
    simp only [discCayleyInv, Complex.div_re, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im, Complex.normSq_apply, hw_re, hw_im]
    ring
  have h2 : (discCayleyInv w).im = (2 * y₀ / ((t + 1) ^ 2 + y₀ ^ 2)) := by
    simp only [discCayleyInv, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im, Complex.normSq_apply, hw_re, hw_im]
    ring
  have h3 : ‖discCayleyInv w‖ ^ 2 = (discCayleyInv w).re ^ 2 + (discCayleyInv w).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h4 : (starRingEnd ℂ (1 + (y₀⁻¹ : ℝ) * I) * discCayleyInv w).re =
      (discCayleyInv w).re + y₀⁻¹ * (discCayleyInv w).im := by
    simp [Complex.mul_re]
  rw [h4, h3, h1, h2]
  have hden : (t + 1) ^ 2 + y₀ ^ 2 ≠ 0 := by
    have : 0 < (t + 1) ^ 2 + y₀ ^ 2 := by positivity
    exact this.ne'
  field_simp [hden, hy₀]
  ring

/-- The geodesics in $\mathfrak{G}^{\mathbb{D}}_1$ are precisely the `discCayleyInv` images of
the horizontal rays `rightHalfPlaneHorizRay y₀` (`y₀ : ℝ`). -/
theorem discGeodesicsThrough_one_eq :
    discGeodesicsThrough 1 = imageFamily discCayleyInv (range rightHalfPlaneHorizRay) := by
  have horth_eq : ∀ {c : ℂ} {R : ℝ}, 0 ≤ R → ‖c‖ ^ 2 = R ^ 2 + 1 → ∀ z : ℂ,
      z ∈ sphere c R ↔ 2 * (starRingEnd ℂ c * z).re = ‖z‖ ^ 2 + 1 := by
    intro c R hR horth z
    rw [mem_sphere_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) hR]
    have hnormsq : ‖z - c‖ ^ 2 = ‖z‖ ^ 2 - 2 * (starRingEnd ℂ c * z).re + ‖c‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [hnormsq, horth]
    constructor <;> intro h <;> linarith
  have hzero_ray : discCayleyInv '' rightHalfPlaneHorizRay 0 = discDiameter 1 := by
    ext z
    simp only [mem_image, rightHalfPlaneHorizRay, discDiameter, Circle.coe_one, one_mul]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      simp only [Complex.ofReal_zero, zero_mul, add_zero, discCayleyInv]
      refine ⟨(t - 1) / (t + 1), ⟨?_, ?_⟩, by push_cast; rfl⟩
      · rw [lt_div_iff₀ (by linarith)]; linarith
      · rw [div_lt_one (by linarith)]; linarith
    · rintro ⟨r, hr, rfl⟩
      have hr1 : (1 : ℂ) - (r : ℂ) ≠ 0 := by
        exact_mod_cast (show 1 - r ≠ 0 by linarith [hr.2])
      refine ⟨((1 + r) / (1 - r) : ℝ), ⟨(1 + r) / (1 - r), div_pos (by linarith [hr.1])
        (by linarith [hr.2]), by simp⟩, ?_⟩
      simp only [discCayleyInv]
      push_cast
      have hden : ((1 : ℂ) + (r : ℂ)) / ((1 : ℂ) - (r : ℂ)) + 1 ≠ 0 := by
        rw [div_add_one hr1]
        exact div_ne_zero (by ring_nf; norm_num) hr1
      field_simp [hr1, hden]
      ring
  have hray_img : ∀ {y₀ : ℝ}, y₀ ≠ 0 →
      discCayleyInv '' rightHalfPlaneHorizRay y₀ =
        ball (0 : ℂ) 1 ∩ sphere (1 + (y₀⁻¹ : ℝ) * I) |y₀⁻¹| := by
    intro y₀ hy₀
    let c : ℂ := 1 + (y₀⁻¹ : ℝ) * I
    let R : ℝ := |y₀⁻¹|
    have hR : 0 < R := abs_pos.mpr (inv_ne_zero hy₀)
    have horth : ‖c‖ ^ 2 = R ^ 2 + 1 := by
      simp only [c, R, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, sq_abs]
      ring
    ext z
    simp only [mem_image, rightHalfPlaneHorizRay, mem_inter_iff, mem_ball_zero_iff]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      have hmem : ((t : ℂ) + (y₀ : ℂ) * I) ∈ rightHalfPlane := by
        simp [rightHalfPlane, ht]
      exact ⟨mem_ball_zero_iff.mp (mapsTo_discCayleyInv hmem),
        (horth_eq hR.le horth _).mpr (discCayleyInv_on_ray_circle t hy₀)⟩
    · rintro ⟨hz, hsp⟩
      have h1z : 1 - z ≠ 0 := by
        intro h0; have : z = 1 := (sub_eq_zero.mp h0).symm; subst this; norm_num at hz
      have hw_mem : discCayley z ∈ rightHalfPlane :=
        mapsTo_discCayley (mem_ball_zero_iff.mpr hz)
      have hlin := (horth_eq hR.le horth z).mp hsp
      have hy_eq : (discCayley z).im = y₀ := by
        have hre_c : (starRingEnd ℂ c * z).re = z.re + y₀⁻¹ * z.im := by
          simp [c, Complex.mul_re]
        rw [hre_c, Complex.sq_norm, Complex.normSq_apply] at hlin
        simp only [discCayley, Complex.div_im, Complex.add_re, Complex.add_im,
          Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
          Complex.normSq_apply]
        have hden_pos :
            0 < (1 - z.re) * (1 - z.re) + (0 - z.im) * (0 - z.im) := by
          have : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.mpr h1z
          simpa [Complex.normSq_apply] using this
        rw [← sub_div, div_eq_iff hden_pos.ne']
        have h2im : 2 * z.im = y₀ * ((1 - z.re) * (1 - z.re) + (0 - z.im) * (0 - z.im)) := by
          have hmul : (2 * (z.re + y₀⁻¹ * z.im)) * y₀ =
              (z.re * z.re + z.im * z.im + 1) * y₀ := congrArg (· * y₀) hlin
          field_simp [hy₀] at hmul
          linarith
        linarith
      refine ⟨discCayley z, ⟨(discCayley z).re, hw_mem, Complex.ext (by simp) (by simp [hy_eq])⟩,
        leftInvOn_discCayley (mem_ball_zero_iff.mpr hz)⟩
  have hray_preimage : ∀ y₀ : ℝ,
      discCayleyInv '' rightHalfPlaneHorizRay y₀ ∈ discGeodesicsThrough 1 := by
    intro y₀
    rcases eq_or_ne y₀ 0 with rfl | hy₀
    · rw [hzero_ray]
      refine ⟨discDiameter_mem_discGeodesicLines 1, ?_⟩
      rw [mem_closure_iff_seq_limit]
      refine ⟨fun n : ℕ ↦ ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ), fun n ↦ ?_, ?_⟩
      · refine ⟨1 - 1 / ((n : ℝ) + 2), ⟨?_, ?_⟩, by simp⟩
        · have : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one this]; linarith
          linarith
        · have : 0 < 1 / ((n : ℝ) + 2) := by positivity
          linarith
      · have htend : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
          have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
            have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
            refine h1.congr fun n ↦ ?_
            simp only [Nat.cast_add, Nat.cast_one]
            ring
          simpa using tendsto_const_nhds.sub h0
        simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp htend
    · let c : ℂ := 1 + (y₀⁻¹ : ℝ) * I
      let R : ℝ := |y₀⁻¹|
      have hR : 0 < R := abs_pos.mpr (inv_ne_zero hy₀)
      have horth : ‖c‖ ^ 2 = R ^ 2 + 1 := by
        simp only [c, R, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, sq_abs]
        ring
      have himg : discCayleyInv '' rightHalfPlaneHorizRay y₀ = ball (0 : ℂ) 1 ∩ sphere c R :=
        hray_img hy₀
      rw [himg]
      refine ⟨(TauCeti.PoincareDisc.exists_isometry_range_coe_toUnitDisc_eq_iff).mpr
        (Or.inr ⟨c, R, hR, horth, rfl⟩), ?_⟩
      rw [mem_closure_iff_seq_limit]
      refine ⟨fun n : ℕ ↦ discCayleyInv (((n : ℝ) + 1 : ℝ) + (y₀ : ℂ) * I), fun n ↦ ?_, ?_⟩
      · rw [← himg]
        exact ⟨_, ⟨(n : ℝ) + 1, by positivity, rfl⟩, rfl⟩
      · have heq : ∀ n : ℕ, discCayleyInv (((n : ℝ) + 1 : ℝ) + (y₀ : ℂ) * I) =
            1 - 2 / (((n : ℝ) + 2 : ℝ) + (y₀ : ℂ) * I) := fun n ↦ by
          have hd : (((n : ℝ) + 1 : ℝ) + (y₀ : ℂ) * I + 1) ≠ 0 := by
            intro h0; have := congrArg Complex.re h0; simp at this; linarith
          have hd2 : (((n : ℝ) + 2 : ℝ) + (y₀ : ℂ) * I) ≠ 0 := by
            intro h0; have := congrArg Complex.re h0; simp at this; linarith
          simp only [discCayleyInv]
          rw [eq_sub_iff_add_eq, div_add_div _ _ hd hd2]
          field_simp [hd, hd2]
          push_cast; ring
        simp_rw [heq]
        have hnorm_tend : Tendsto (fun n : ℕ ↦ ‖((n : ℝ) + 2 : ℝ) + (y₀ : ℂ) * I‖) atTop atTop := by
          refine tendsto_atTop_mono (fun n : ℕ ↦ ?_)
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
          have hre : (((n : ℝ) + 2 : ℝ) + (y₀ : ℂ) * I).re = (n : ℝ) + 2 := by simp
          calc (n : ℝ) + 2 = |(((n : ℝ) + 2 : ℝ) + (y₀ : ℂ) * I).re| := by
                rw [hre, abs_of_nonneg (by positivity)]
            _ ≤ ‖((n : ℝ) + 2 : ℝ) + (y₀ : ℂ) * I‖ := Complex.abs_re_le_norm _
        have hzero : Tendsto (fun n : ℕ ↦ (2 : ℂ) / (((n : ℝ) + 2 : ℝ) + (y₀ : ℂ) * I))
            atTop (𝓝 0) :=
          tendsto_zero_iff_norm_tendsto_zero.mpr (by
            simpa [norm_div] using tendsto_const_nhds.div_atTop hnorm_tend)
        simpa using tendsto_const_nhds.sub hzero
  ext γ
  simp only [discGeodesicsThrough, mem_ofPred_eq, mem_imageFamily_iff, mem_range]
  constructor
  · rintro ⟨hγ, h1⟩
    rcases (TauCeti.PoincareDisc.exists_isometry_range_coe_toUnitDisc_eq_iff).mp hγ with
      ⟨v, hv, rfl⟩ | ⟨c, R, hR, horth, rfl⟩
    · have hsub : closure (ball (0 : ℂ) 1 ∩ {z : ℂ | (v * z).im = 0}) ⊆
          {z : ℂ | (v * z).im = 0} :=
        (closure_mono inter_subset_right).trans
          (isClosed_eq (Complex.continuous_im.comp (continuous_const.mul continuous_id))
            continuous_const).closure_subset
      have hv1 : (v * 1).im = 0 := hsub h1
      rw [mul_one] at hv1
      have hv_re : v.re = 1 ∨ v.re = -1 := by
        have hsq : v.re * v.re + v.im * v.im = 1 := by
          have := congrArg (fun x : ℝ ↦ x ^ 2) hv
          simpa [Complex.sq_norm, Complex.normSq_apply] using this
        rw [hv1] at hsq
        have : (v.re - 1) * (v.re + 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
      have hset : ball (0 : ℂ) 1 ∩ {z : ℂ | (v * z).im = 0} = discDiameter 1 := by
        rw [discDiameter_eq_ball_inter_setOf_im]
        ext z
        simp only [mem_inter_iff, mem_ofPred_eq, Circle.coe_one, map_one, one_mul, Complex.mul_im]
        rcases hv_re with hre | hre <;> simp [hre, hv1]
      exact ⟨rightHalfPlaneHorizRay 0, ⟨0, rfl⟩, hset ▸ hzero_ray⟩
    · have hsub : closure (ball (0 : ℂ) 1 ∩ sphere c R) ⊆ sphere c R :=
        (closure_mono inter_subset_right).trans isClosed_sphere.closure_subset
      have h1sp : (1 : ℂ) ∈ sphere c R := hsub h1
      have hcre : c.re = 1 := by
        have h := (horth_eq hR.le horth 1).mp h1sp
        simp at h; linarith
      have hcim_sq : c.im ^ 2 = R ^ 2 := by
        have hsq : c.re * c.re + c.im * c.im = R ^ 2 + 1 := by
          simpa [Complex.sq_norm, Complex.normSq_apply] using horth
        rw [hcre] at hsq; nlinarith
      have hcim_ne : c.im ≠ 0 := by
        intro h0; rw [h0] at hcim_sq; nlinarith
      have hR_eq : R = |(c.im)⁻¹⁻¹| := by
        rw [inv_inv]
        nlinarith [sq_abs c.im, abs_nonneg c.im, hR]
      have hc_eq : c = 1 + ((c.im)⁻¹⁻¹ : ℝ) * I := by
        rw [inv_inv]
        apply Complex.ext <;> simp [hcre]
      refine ⟨rightHalfPlaneHorizRay (c.im)⁻¹, ⟨(c.im)⁻¹, rfl⟩, ?_⟩
      rw [hray_img (inv_ne_zero hcim_ne), ← hc_eq, ← hR_eq]
  · rintro ⟨_, ⟨y₀, rfl⟩, rfl⟩
    exact hray_preimage y₀

/-! ### 3. Unit ball geodesics, Rudin automorphisms, Siegel domain, and complex geodesics -/

/-- Diameter of the unit ball $\mathbb{B}^n$ in direction $\xi \in \partial\mathbb{B}^n$, namely
`{t • ξ | t ∈ (-1, 1)}`. -/
def ballDiameter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (ξ : E) : Set E :=
  {z : E | ∃ t ∈ Ioo (-1 : ℝ) 1, z = (t : ℂ) • ξ}

theorem ballDiameter_subset_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ξ : E} (hξ : ‖ξ‖ = 1) : ballDiameter ξ ⊆ ball (0 : E) 1 := by
  rintro z ⟨t, ht, rfl⟩
  rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_eq_abs, hξ, mul_one, abs_lt]
  exact ht

theorem zero_mem_ballDiameter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (ξ : E) :
    (0 : E) ∈ ballDiameter ξ :=
  ⟨0, ⟨by norm_num, by norm_num⟩, by simp⟩

/-- The family $\mathfrak{G}^{\mathbb{B}^n}_0$ of geodesic lines in $\mathbb{B}^n$ passing
through the origin, i.e. Euclidean diameters `{t • ξ | t ∈ (-1, 1)}` for `‖ξ‖ = 1`. -/
def ballGeodesicsThroughZero (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] : Set (Set E) :=
  {γ : Set E | ∃ ξ : E, ‖ξ‖ = 1 ∧ γ = ballDiameter ξ}

theorem ballGeodesicsThroughZero_subset_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {γ : Set E} (hγ : γ ∈ ballGeodesicsThroughZero E) : γ ⊆ ball (0 : E) 1 := by
  rcases hγ with ⟨ξ, hξ, rfl⟩
  exact ballDiameter_subset_ball hξ

/-- Rudin's involutive biholomorphic automorphism $\varphi_a$ of the unit ball sending $0 \mapsto a$
and $a \mapsto 0$ (for $a = 0$, $\varphi_0(z) = z$). -/
noncomputable def ballMobius {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (a z : E) : E := by
  classical
  exact if a = 0 then z
  else
    let s : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)
    let pa : E := (⟪a, z⟫_ℂ / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a
    let qa : E := z - pa
    ((1 - ⟪a, z⟫_ℂ)⁻¹) • (a - pa - (s : ℂ) • qa)

/-- Unfolding equation for `ballMobius` with an explicit `[DecidableEq E]` instance. -/
theorem ballMobius_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [DecidableEq E] (a z : E) :
    ballMobius a z =
      if a = 0 then z
      else
        let s : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)
        let pa : E := (⟪a, z⟫_ℂ / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a
        let qa : E := z - pa
        ((1 - ⟪a, z⟫_ℂ)⁻¹) • (a - pa - (s : ℂ) • qa) := by
  unfold ballMobius
  exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- The family $\mathfrak{G}^{\mathbb{B}^n}_a$ for an interior point $a \in \mathbb{B}^n$,
defined as the image of $\mathfrak{G}^{\mathbb{B}^n}_0$ under `ballMobius a`. -/
noncomputable def ballGeodesicsThroughInterior {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (a : E) : Set (Set E) :=
  imageFamily (ballMobius a) (ballGeodesicsThroughZero E)

/-- The Siegel domain
$\mathcal{S}_n = \{(z_1, z') \in \mathbb{C} \times E \mid \|z'\|^2 < \mathrm{Im}(z_1)\}$. -/
def siegelDomainBall (E : Type*) [SeminormedAddCommGroup E] : Set (ℂ × E) :=
  {p : ℂ × E | ‖p.2‖ ^ 2 < p.1.im}

theorem mem_siegelDomainBall_iff {E : Type*} [SeminormedAddCommGroup E] {p : ℂ × E} :
    p ∈ siegelDomainBall E ↔ ‖p.2‖ ^ 2 < p.1.im :=
  Iff.rfl

/-- Equivalence between `siegelDomainBall E` ($\|z'\|^2 < \mathrm{Im}(z_1)$) and
`ComplexHyperbolic.siegelDomain E` ($\|z'\|^2 < 2\,\mathrm{Re}(w_1)$) under rotation
$w_1 = -i z_1 / 2$. -/
theorem mem_siegelDomainBall_iff_mem_siegelDomain {E : Type*} [SeminormedAddCommGroup E]
    {p : ℂ × E} :
    p ∈ siegelDomainBall E ↔ (-I * p.1 / 2, p.2) ∈ ComplexHyperbolic.siegelDomain E := by
  rw [mem_siegelDomainBall_iff, ComplexHyperbolic.mem_siegelDomain_iff]
  simp only [Complex.div_ofNat_re, Complex.mul_re, Complex.neg_re, Complex.I_re, neg_zero,
    zero_mul, Complex.neg_im, Complex.I_im, zero_sub]
  ring_nf

/-- Cayley transform
$C_{e_1}(z_1, z') = \left(i \frac{1 + z_1}{1 - z_1}, i \frac{z'}{1 - z_1}\right)$
mapping $\mathbb{B}^n \subset \mathbb{C} \times E$ onto `siegelDomainBall E`. -/
noncomputable def ballCayley {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (p : ℂ × E) : ℂ × E :=
  (I * (1 + p.1) / (1 - p.1), (I / (1 - p.1)) • p.2)

/-- Inverse Cayley transform
$C_{e_1}^{-1}(w_1, w') = \left(\frac{2 w_1}{i + w_1} - 1, \frac{2 w'}{i + w_1}\right)$
mapping `siegelDomainBall E` onto $\mathbb{B}^n \subset \mathbb{C} \times E$. -/
noncomputable def ballCayleyInv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (q : ℂ × E) : ℂ × E :=
  (2 * q.1 / (I + q.1) - 1, (2 / (I + q.1)) • q.2)

/-- Vertical real Siegel geodesic $\{(x + i t, i \alpha) \mid t > \|\alpha\|^2\}$ in
`siegelDomainBall E`. -/
def siegelVerticalGeodesic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x : ℝ) (α : E) : Set (ℂ × E) :=
  {q : ℂ × E | ∃ t : ℝ, ‖α‖ ^ 2 < t ∧ q = ((x : ℂ) + I * (t : ℂ), I • α)}

/-- The family of vertical Siegel geodesics in `siegelDomainBall E`. -/
def siegelVerticalGeodesics (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    Set (Set (ℂ × E)) :=
  {γ : Set (ℂ × E) | ∃ (x : ℝ) (α : E), γ = siegelVerticalGeodesic x α}

/-- The family $\mathfrak{G}^{\mathbb{B}^n}_{e_1}$ of geodesic lines in the unit ball
$\mathbb{B}^n \subset \mathbb{C} \times E$ accumulating at $e_1 = (1, 0)$, realized as the
inverse Cayley images of `siegelVerticalGeodesics E`. -/
noncomputable def ballGeodesicsThroughE1 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    Set (Set (ℂ × E)) :=
  imageFamily ballCayleyInv (siegelVerticalGeodesics E)

/-- A holomorphic disc $\phi : \mathbb{D} \to D$ is a *complex geodesic* in an open domain
$D \subseteq E$ if there exists a holomorphic left inverse $F : D \to \mathbb{D}$ such that
$F \circ \phi = \mathrm{id}_{\mathbb{D}}$ (equivalently
$F \circ \phi \in \mathrm{Aut}(\mathbb{D})$). -/
def IsComplexGeodesic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : Set E) (φ : ℂ → E) : Prop :=
  DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧ MapsTo φ (ball (0 : ℂ) 1) D ∧
    ∃ F : E → ℂ, DifferentiableOn ℂ F D ∧ MapsTo F D (ball (0 : ℂ) 1) ∧
      EqOn (F ∘ φ) id (ball (0 : ℂ) 1)

/-- In the Euclidean unit ball $\mathbb{B}^n$, a complex geodesic is the intersection of
$\mathbb{B}^n$ with a complex affine line (equivalently admitting an affine/orthogonal left
inverse). -/
def IsBallComplexGeodesic {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S : Set E) : Prop :=
  ∃ φ : ℂ → E, IsComplexGeodesic (ball (0 : E) 1) φ ∧ φ '' ball (0 : ℂ) 1 = S

/-- A bounded open domain $D \subset \mathbb{C}^n$ is *strongly linearly convex* if it admits a
$\mathcal{C}^2$ defining function $r : \mathbb{C}^n \to \mathbb{R}$ ($D = \{r < 0\}$,
$\nabla r \neq 0$ on $\partial D$) whose complex Hessian strictly dominates its symmetric Hessian
on every nonzero complex tangent vector $X \in T^{\mathbb{C}}_D(a) \setminus \{0\}$ at
$a \in \partial D$. -/
def IsStronglyLinearlyConvex {n : ℕ} (D : Set (EuclideanSpace ℂ (Fin n))) : Prop :=
  IsOpen D ∧ Bornology.IsBounded D ∧
    ∃ r : EuclideanSpace ℂ (Fin n) → ℝ,
      ContDiff ℝ 2 r ∧
      (∀ z, z ∈ D ↔ r z < 0) ∧
      (∀ a ∈ frontier D, fderiv ℝ r a ≠ 0) ∧
      ∀ a ∈ frontier D, ∀ X : EuclideanSpace ℂ (Fin n), X ≠ 0 →
        (∑ j : Fin n, (fderiv ℝ r a (EuclideanSpace.single j 1) -
          I * fderiv ℝ r a (EuclideanSpace.single j I)) * X j) = 0 →
        let Hr : Fin n → Fin n → ℂ := fun j k ↦
          (1 / 4 : ℂ) * ((fderiv ℝ (fun w ↦ fderiv ℝ r w (EuclideanSpace.single k 1)) a
              (EuclideanSpace.single j 1) +
            fderiv ℝ (fun w ↦ fderiv ℝ r w (EuclideanSpace.single k I)) a
              (EuclideanSpace.single j I)) +
            I * (fderiv ℝ (fun w ↦ fderiv ℝ r w (EuclideanSpace.single k I)) a
              (EuclideanSpace.single j 1) -
            fderiv ℝ (fun w ↦ fderiv ℝ r w (EuclideanSpace.single k 1)) a
              (EuclideanSpace.single j I)))
        let Sr : Fin n → Fin n → ℂ := fun j k ↦
          (1 / 4 : ℂ) * ((fderiv ℝ (fun w ↦ fderiv ℝ r w (EuclideanSpace.single k 1)) a
              (EuclideanSpace.single j 1) -
            fderiv ℝ (fun w ↦ fderiv ℝ r w (EuclideanSpace.single k I)) a
              (EuclideanSpace.single j I)) -
            I * (fderiv ℝ (fun w ↦ fderiv ℝ r w (EuclideanSpace.single k I)) a
              (EuclideanSpace.single j 1) +
            fderiv ℝ (fun w ↦ fderiv ℝ r w (EuclideanSpace.single k 1)) a
              (EuclideanSpace.single j I)))
        ‖∑ j : Fin n, ∑ k : Fin n, Sr j k * X j * X k‖ <
          (∑ j : Fin n, ∑ k : Fin n, Hr j k * X j * starRingEnd ℂ (X k)).re

/-- The family of holomorphic discs $\varphi : \mathbb{D} \to D$ into an open domain
$D \subseteq E$. -/
def holomorphicDiscs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : Set E) : Set (ℂ → E) :=
  {φ : ℂ → E | DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧ MapsTo φ (ball (0 : ℂ) 1) D}

/-- A subset $S \subseteq D$ is a *Kobayashi geodesic line* in $D$ if it is the image of an
isometric embedding $\gamma : \mathbb{R} \to (D, k_D)$ with respect to the Kobayashi pseudodistance
`Complex.kobayashiDist (holomorphicDiscs D)`. -/
def IsKobayashiGeodesicLine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : Set E) (S : Set E) : Prop :=
  ∃ γ : ℝ → E, Set.range γ = S ∧ S ⊆ D ∧
    ∀ s t : ℝ, Complex.kobayashiDist (holomorphicDiscs D) (γ s) (γ t) = ENNReal.ofReal |s - t|

/-- A subset `S ⊆ D` is a *complex geodesic analytic locus* in `D` if `S` is the image of a
complex geodesic `φ : 𝔻 → D` and equals the common zero set in `D` of finitely many holomorphic
functions `h_1, …, h_m ∈ 𝒪(D)`. -/
def IsComplexGeodesicSubvariety {n : ℕ} (D : Set (EuclideanSpace ℂ (Fin n)))
    (S : Set (EuclideanSpace ℂ (Fin n))) : Prop :=
  ∃ φ : ℂ → EuclideanSpace ℂ (Fin n), IsComplexGeodesic D φ ∧ φ '' ball (0 : ℂ) 1 = S ∧
    ∃ (m : ℕ) (h : Fin m → EuclideanSpace ℂ (Fin n) → ℂ),
      (∀ j, DifferentiableOn ℂ (h j) D) ∧ S = {w ∈ D | ∀ j, h j w = 0}

/-- The Lempert–Kosiński–Warszawski analytic-locus property for a family `F` of geodesics in `D`:
every geodesic `γ ∈ F` is contained in a complex geodesic analytic locus `S ⊆ D`
(Kosiński–Warszawski 2013, Theorem 1; Jarnicki–Pflug 2013, Ch. 11 & 17). -/
def HasLempertComplexGeodesics {n : ℕ} (D : Set (EuclideanSpace ℂ (Fin n)))
    (F : Set (Set (EuclideanSpace ℂ (Fin n)))) : Prop :=
  ∀ γ ∈ F, ∃ S : Set (EuclideanSpace ℂ (Fin n)), IsComplexGeodesicSubvariety D S ∧ γ ⊆ S

/-- The open Euclidean unit ball `ball (0 : EuclideanSpace ℂ (Fin n)) 1` is strongly linearly
convex with defining function $r(z) = \|z\|^2 - 1$. -/
theorem isStronglyLinearlyConvex_ball (n : ℕ) :
    IsStronglyLinearlyConvex (ball (0 : EuclideanSpace ℂ (Fin n)) 1) := by
  let E := EuclideanSpace ℂ (Fin n)
  let r : E → ℝ := fun z ↦ ‖z‖ ^ 2 - 1
  have hr_eq : r = fun z : E ↦ inner ℝ z z - 1 := by
    ext z; simp [r]
  have hr_dir : ∀ (w v : E), fderiv ℝ r w v = 2 * inner ℝ w v := fun w v ↦ by
    have hf : HasFDerivAt (fun z : E ↦ inner ℝ z z - 1)
        (fderivInnerCLM ℝ (w, w) ∘SL
          (ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)) w :=
      ((hasFDerivAt_id w).inner ℝ (hasFDerivAt_id w)).sub_const 1
    rw [hr_eq, hf.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply]
    rw [real_inner_comm v w]
    ring
  have hr_re_dir : ∀ k : Fin n,
      (fun w : E ↦ fderiv ℝ r w (EuclideanSpace.single k 1)) =
        fun w : E ↦ 2 * (w k).re := fun k ↦ by
    ext w
    rw [hr_dir, PiLp.inner_apply]
    simp [EuclideanSpace.single, apply_ite Complex.re]
  have hr_im_dir : ∀ k : Fin n,
      (fun w : E ↦ fderiv ℝ r w (EuclideanSpace.single k I)) =
        fun w : E ↦ 2 * (w k).im := fun k ↦ by
    ext w
    rw [hr_dir, PiLp.inner_apply]
    simp [EuclideanSpace.single, apply_ite Complex.re]
  refine ⟨isOpen_ball, isBounded_ball, r, ?_, ?_, ?_, ?_⟩
  · rw [hr_eq]
    exact (contDiff_id.inner ℝ contDiff_id).sub contDiff_const
  · intro z
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg z)]
    dsimp only [r]
    constructor <;> intro h <;> linarith
  · intro a ha
    rw [frontier_ball (0 : E) one_ne_zero, mem_sphere_zero_iff_norm] at ha
    intro h0
    have hval := congrArg (fun L : E →L[ℝ] ℝ ↦ L a) h0
    rw [hr_dir, real_inner_self_eq_norm_sq, ha] at hval
    norm_num at hval
  · intro a _ X hX _
    have hre_fderiv : ∀ (k : Fin n) (u : E),
        fderiv ℝ (fun w : E ↦ fderiv ℝ r w (EuclideanSpace.single k 1)) a u = 2 * (u k).re := by
      intro k u
      rw [hr_re_dir k]
      let L : E →L[ℝ] ℝ :=
        (2 : ℝ) • (Complex.reCLM.comp ((EuclideanSpace.proj k).restrictScalars ℝ))
      have hL : HasFDerivAt (fun w : E ↦ 2 * (w k).re) L a := L.hasFDerivAt
      rw [hL.fderiv]
      rfl
    have him_fderiv : ∀ (k : Fin n) (u : E),
        fderiv ℝ (fun w : E ↦ fderiv ℝ r w (EuclideanSpace.single k I)) a u = 2 * (u k).im := by
      intro k u
      rw [hr_im_dir k]
      let L : E →L[ℝ] ℝ :=
        (2 : ℝ) • (Complex.imCLM.comp ((EuclideanSpace.proj k).restrictScalars ℝ))
      have hL : HasFDerivAt (fun w : E ↦ 2 * (w k).im) L a := L.hasFDerivAt
      rw [hL.fderiv]
      rfl
    dsimp only
    have hSr_zero : ∀ j k : Fin n,
        (1 / 4 : ℂ) * ((fderiv ℝ (fun w ↦ fderiv ℝ r w (EuclideanSpace.single k 1)) a
            (EuclideanSpace.single j 1) -
          fderiv ℝ (fun w ↦ fderiv ℝ r w (EuclideanSpace.single k I)) a
            (EuclideanSpace.single j I)) -
          I * (fderiv ℝ (fun w ↦ fderiv ℝ r w (EuclideanSpace.single k I)) a
            (EuclideanSpace.single j 1) +
          fderiv ℝ (fun w ↦ fderiv ℝ r w (EuclideanSpace.single k 1)) a
            (EuclideanSpace.single j I))) = 0 := by
      intro j k
      rw [hre_fderiv, him_fderiv, him_fderiv, hre_fderiv]
      by_cases hjk : j = k
      · subst hjk; simp [EuclideanSpace.single]
      · simp [EuclideanSpace.single, hjk]
    have hHr_id : ∀ j k : Fin n,
        (1 / 4 : ℂ) * ((fderiv ℝ (fun w ↦ fderiv ℝ r w (EuclideanSpace.single k 1)) a
            (EuclideanSpace.single j 1) +
          fderiv ℝ (fun w ↦ fderiv ℝ r w (EuclideanSpace.single k I)) a
            (EuclideanSpace.single j I)) +
          I * (fderiv ℝ (fun w ↦ fderiv ℝ r w (EuclideanSpace.single k I)) a
            (EuclideanSpace.single j 1) -
          fderiv ℝ (fun w ↦ fderiv ℝ r w (EuclideanSpace.single k 1)) a
            (EuclideanSpace.single j I))) = if j = k then 1 else 0 := by
      intro j k
      rw [hre_fderiv, him_fderiv, him_fderiv, hre_fderiv]
      by_cases hjk : j = k
      · subst hjk; simp [EuclideanSpace.single]; norm_num
      · simp [EuclideanSpace.single, hjk]
    have hsr_sum :
        ‖∑ j : Fin n, ∑ k : Fin n,
          (1 / 4 : ℂ) * ((fderiv ℝ (fun w ↦ fderiv ℝ r w (EuclideanSpace.single k 1)) a
              (EuclideanSpace.single j 1) -
            fderiv ℝ (fun w ↦ fderiv ℝ r w (EuclideanSpace.single k I)) a
              (EuclideanSpace.single j I)) -
            I * (fderiv ℝ (fun w ↦ fderiv ℝ r w (EuclideanSpace.single k I)) a
              (EuclideanSpace.single j 1) +
            fderiv ℝ (fun w ↦ fderiv ℝ r w (EuclideanSpace.single k 1)) a
              (EuclideanSpace.single j I))) * X j * X k‖ = 0 := by
      simp only [hSr_zero, zero_mul, Finset.sum_const_zero, norm_zero]
    have hhr_sum :
        (∑ j : Fin n, ∑ k : Fin n,
          (1 / 4 : ℂ) * ((fderiv ℝ (fun w ↦ fderiv ℝ r w (EuclideanSpace.single k 1)) a
              (EuclideanSpace.single j 1) +
            fderiv ℝ (fun w ↦ fderiv ℝ r w (EuclideanSpace.single k I)) a
              (EuclideanSpace.single j I)) +
            I * (fderiv ℝ (fun w ↦ fderiv ℝ r w (EuclideanSpace.single k I)) a
              (EuclideanSpace.single j 1) -
            fderiv ℝ (fun w ↦ fderiv ℝ r w (EuclideanSpace.single k 1)) a
              (EuclideanSpace.single j I))) * X j * starRingEnd ℂ (X k)).re =
          ‖X‖ ^ 2 := by
      have hinner : ∀ j : Fin n,
          (∑ k : Fin n,
            (1 / 4 : ℂ) * ((fderiv ℝ (fun w ↦ fderiv ℝ r w (EuclideanSpace.single k 1)) a
                (EuclideanSpace.single j 1) +
              fderiv ℝ (fun w ↦ fderiv ℝ r w (EuclideanSpace.single k I)) a
                (EuclideanSpace.single j I)) +
              I * (fderiv ℝ (fun w ↦ fderiv ℝ r w (EuclideanSpace.single k I)) a
                (EuclideanSpace.single j 1) -
              fderiv ℝ (fun w ↦ fderiv ℝ r w (EuclideanSpace.single k 1)) a
                (EuclideanSpace.single j I))) * X j * starRingEnd ℂ (X k)) =
            ((‖X j‖ ^ 2 : ℝ) : ℂ) := by
        intro j
        rw [Finset.sum_eq_single j]
        · rw [hHr_id j j]
          simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        · intro k _ hkj
          rw [hHr_id j k, ite_eq_right (Ne.symm hkj)]
          simp
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      simp only [hinner, ← Complex.ofReal_sum, Complex.ofReal_re, EuclideanSpace.norm_sq_eq]
    rw [hsr_sum, hhr_sum]
    exact sq_pos_of_pos (norm_pos_iff.mpr hX)

/-- Every diameter geodesic in `ballGeodesicsThroughZero (EuclideanSpace ℂ (Fin n))` lies on a
complex geodesic analytic locus in `ball (0 : EuclideanSpace ℂ (Fin n)) 1`. -/
theorem hasLempertComplexGeodesics_ballGeodesicsThroughZero (n : ℕ) :
    HasLempertComplexGeodesics (ball (0 : EuclideanSpace ℂ (Fin n)) 1)
      (ballGeodesicsThroughZero (EuclideanSpace ℂ (Fin n))) := by
  let E := EuclideanSpace ℂ (Fin n)
  rintro _ ⟨ξ, hξ, rfl⟩
  let S : Set E := ball (0 : E) 1 ∩ {w : E | ∃ c : ℂ, w = c • ξ}
  refine ⟨S, ⟨fun c : ℂ ↦ c • ξ, ⟨(differentiable_id.smul_const ξ).differentiableOn, ?_,
    fun w : E ↦ ⟪ξ, w⟫_ℂ, (innerSL ℂ ξ).differentiable.differentiableOn, ?_, ?_⟩, ?_,
    n, fun j (w : E) ↦ w j - ⟪ξ, w⟫_ℂ * ξ j, ?_, ?_⟩, ?_⟩
  · intro c hc
    rw [mem_ball_zero_iff, norm_smul, hξ, mul_one]
    exact mem_ball_zero_iff.mp hc
  · intro w hw
    rw [mem_ball_zero_iff]
    calc ‖⟪ξ, w⟫_ℂ‖ ≤ ‖ξ‖ * ‖w‖ := norm_inner_le_norm ξ w
      _ = ‖w‖ := by rw [hξ, one_mul]
      _ < 1 := mem_ball_zero_iff.mp hw
  · intro c _
    simp only [Function.comp_apply, id_eq, inner_smul_right, inner_self_eq_norm_sq_to_K, hξ]
    norm_num
  · ext w
    simp only [S, mem_image, mem_ball_zero_iff, mem_inter_iff]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨by rw [norm_smul, hξ, mul_one]; exact hc, c, rfl⟩
    · rintro ⟨hw, c, rfl⟩
      refine ⟨c, ?_, rfl⟩
      rwa [norm_smul, hξ, mul_one] at hw
  · intro j
    exact ((EuclideanSpace.proj j).differentiable.sub
      ((innerSL ℂ ξ).differentiable.mul_const (ξ j))).differentiableOn
  · ext w
    simp only [S, mem_inter_iff]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · rintro ⟨c, rfl⟩ j
      simp [inner_smul_right, inner_self_eq_norm_sq_to_K, hξ]
    · intro hj
      refine ⟨⟪ξ, w⟫_ℂ, ?_⟩
      ext j
      exact sub_eq_zero.mp (hj j)
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨ballDiameter_subset_ball hξ ⟨t, ht, rfl⟩, (t : ℂ), rfl⟩

end Papers.arxiv_2509_17814
