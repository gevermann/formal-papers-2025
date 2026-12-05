module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis J. Alias, Josue Melendez, Matias
   Navarro, Didier A. Solis, "Codimension two spacelike submanifolds into null hypersurfaces of
   generalized Robertson-Walker spacetimes", arXiv:2508.13852, https://arxiv.org/abs/2508.13852v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.RobertsonWalker.Spacetime
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# GRW Spacetime Future Nullcones and Example 2.1 (`arXiv:2508.13852`)

Conformal time integral `∫ ds / f(s)`, nullcone potential `F(t, x) = -(∫ ds/f)² + r(x)²`,
future nullcone `Λ⁺`, ambient gradient `(1/2) ∇̄F`, nullity along `Λ⁺`, and the Euclidean
specialization (Section 2.1 and Example 2.1 of `arXiv:2508.13852v1`).

## Main declarations

- `conformalTime`, `conformalTime_pos`, `hasDerivAt_conformalTime`,
  `contMDiff_conformalTime_subtypeVal`, `grwPhi`, `nullconePotential`, `grwFutureNullcone`.
- `halfGradNullcone`, `tangentSpaceProdEquiv_halfGradNullcone`,
  `grwWarpedMetric_halfGradNullcone_eq_half_mvfderiv`, `grwWarpedMetric_halfGradNullcone_self`,
  `grwWarpedMetric_halfGradNullcone_self_eq_zero`,
  `grwWarpedMetric_halfGradNullcone_grwUnitTimeField`,
  `grwWarpedMetric_halfGradNullcone_grwUnitTimeField_neg`.
- `mgradient_norm_model_space`, `smul_mgradient_norm_model_space`,
  `norm_mgradient_norm_model_space`, `halfGradNullcone_euclideanSpace`,
  `halfGradNullcone_euclideanSpace_minkowski`.
-/

public section

noncomputable section

open Bundle Filter Function Manifold MeasureTheory Module Set TauCeti TauCeti.Manifold
  TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2508_13852

/-- Continuity on `U` deduced from `C^∞` smoothness of `f ∘ Subtype.val : U → ℝ`. -/
lemma continuousOn_of_contMDiff_subtypeVal {U : Opens ℝ} {f : ℝ → ℝ}
    (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ)) : ContinuousOn f U :=
  fun t ht ↦ (contMDiffAt_subtype_iff.mp (hf ⟨t, ht⟩)).continuousAt.continuousWithinAt

/-- Conformal time coordinate `∫ s in t₀..t, (f s)⁻¹` in a GRW spacetime. -/
def conformalTime (f : ℝ → ℝ) (t₀ t : ℝ) : ℝ := ∫ s in t₀..t, (f s)⁻¹

/-- Unfolding lemma for `conformalTime`. -/
lemma conformalTime_def (f : ℝ → ℝ) (t₀ t : ℝ) :
    conformalTime f t₀ t = ∫ s in t₀..t, (f s)⁻¹ := by rfl

/-- `conformalTime f t₀ t₀ = 0`. -/
@[simp]
lemma conformalTime_self (f : ℝ → ℝ) (t₀ : ℝ) : conformalTime f t₀ t₀ = 0 := by
  rw [conformalTime_def, intervalIntegral.integral_same]

/-- Positivity of `conformalTime f t₀ t` for `t₀ < t` when `f` is continuous and positive on
`[t₀, t]`. -/
theorem conformalTime_pos {f : ℝ → ℝ} {t₀ t : ℝ} (ht : t₀ < t)
    (hfc : ContinuousOn f (Icc t₀ t)) (hf_pos : ∀ s ∈ Icc t₀ t, 0 < f s) :
    0 < conformalTime f t₀ t := by
  rw [conformalTime_def]
  refine intervalIntegral.integral_pos ht (hfc.inv₀ fun s hs ↦ (hf_pos s hs).ne')
    (fun s hs ↦ (inv_pos.mpr (hf_pos s (Ioc_subset_Icc_self hs))).le)
    ⟨t₀, left_mem_Icc.mpr ht.le, inv_pos.mpr (hf_pos t₀ (left_mem_Icc.mpr ht.le))⟩

/-- Positivity of `conformalTime f t₀ t.1` on an open preconnected interval `U` containing `t₀`. -/
theorem conformalTime_pos_of_mem_opens {U : Opens ℝ} [PreconnectedSpace U]
    {f : ℝ → ℝ} (hfc : ContinuousOn f U) (hf_pos : ∀ s : U, 0 < f s.1)
    {t₀ : ℝ} (ht₀ : t₀ ∈ U) {t : U} (ht : t₀ < t.1) :
    0 < conformalTime f t₀ t.1 := by
  have hpre : IsPreconnected (U : Set ℝ) := isPreconnected_iff_preconnectedSpace.mpr inferInstance
  have hsub : Icc t₀ t.1 ⊆ (U : Set ℝ) := hpre.Icc_subset ht₀ t.2
  exact conformalTime_pos ht (hfc.mono hsub) fun s hs ↦ hf_pos ⟨s, hsub hs⟩

/-- Derivative `(d/dt) conformalTime f t₀ t = (f t)⁻¹` on an open interval `U` with
`uIcc t₀ t ⊆ U`. -/
theorem hasDerivAt_conformalTime {U : Opens ℝ} {f : ℝ → ℝ} (hfc : ContinuousOn f U)
    (hf_pos : ∀ s : U, 0 < f s.1) {t₀ t : ℝ} (hsub : uIcc t₀ t ⊆ (U : Set ℝ)) :
    HasDerivAt (conformalTime f t₀) (f t)⁻¹ t := by
  have ht : t ∈ U := hsub right_mem_uIcc
  have hinv : ContinuousOn (fun s ↦ (f s)⁻¹) U := hfc.inv₀ fun s hs ↦ (hf_pos ⟨s, hs⟩).ne'
  exact intervalIntegral.integral_hasDerivAt_right ((hinv.mono hsub).intervalIntegrable)
    (hinv.stronglyMeasurableAtFilter (μ := volume) U.isOpen t ht)
    (hinv.continuousAt (U.isOpen.mem_nhds ht))

/-- Derivative of `conformalTime f t₀` at `t : U` on a preconnected open set `U` containing `t₀`. -/
theorem hasDerivAt_conformalTime_subtypeVal {U : Opens ℝ} [PreconnectedSpace U]
    {f : ℝ → ℝ} (hfc : ContinuousOn f U) (hf_pos : ∀ s : U, 0 < f s.1)
    {t₀ : ℝ} (ht₀ : t₀ ∈ U) (t : U) :
    HasDerivAt (conformalTime f t₀) (f t.1)⁻¹ t.1 := by
  have hpre : IsPreconnected (U : Set ℝ) := isPreconnected_iff_preconnectedSpace.mpr inferInstance
  exact hasDerivAt_conformalTime hfc hf_pos (hpre.ordConnected.uIcc_subset ht₀ t.2)

/-- Time derivative of `conformalTime f t₀ ∘ Subtype.val` on `U`. -/
@[simp, grind =]
theorem timeDeriv_conformalTime_subtypeVal {U : Opens ℝ} [PreconnectedSpace U]
    {f : ℝ → ℝ} (hfc : ContinuousOn f U) (hf_pos : ∀ s : U, 0 < f s.1)
    {t₀ : ℝ} (ht₀ : t₀ ∈ U) (t : U) :
    timeDeriv U (conformalTime f t₀ ∘ Subtype.val) t = (f t.1)⁻¹ := by
  have hd := hasDerivAt_conformalTime_subtypeVal hfc hf_pos ht₀ t
  rw [timeDeriv_comp_subtypeVal U hd.differentiableAt, hd.deriv]

/-- Smoothness (`ContDiffOn ℝ ∞`) of `conformalTime f t₀` on a preconnected open set `U`. -/
theorem contDiffOn_conformalTime {U : Opens ℝ} [PreconnectedSpace U]
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1) {t₀ : ℝ} (ht₀ : t₀ ∈ U) :
    ContDiffOn ℝ ∞ (conformalTime f t₀) U := by
  have hf_on : ContDiffOn ℝ ∞ f U := fun t ht ↦
    (contMDiffAt_iff_contDiffAt.mp (contMDiffAt_subtype_iff.mp (hf ⟨t, ht⟩))).contDiffWithinAt
  have hinv_on : ContDiffOn ℝ ∞ (fun s ↦ (f s)⁻¹) U :=
    hf_on.inv fun s hs ↦ (hf_pos ⟨s, hs⟩).ne'
  have hd : ∀ t ∈ (U : Set ℝ), HasDerivAt (conformalTime f t₀) (f t)⁻¹ t := fun t ht ↦
    hasDerivAt_conformalTime_subtypeVal hf_on.continuousOn hf_pos ht₀ ⟨t, ht⟩
  refine (contDiffOn_infty_iff_deriv_of_isOpen U.isOpen).mpr ⟨?_, ?_⟩
  · exact fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt
  · exact hinv_on.congr fun t ht ↦ (hd t ht).deriv

/-- Smoothness of `t ↦ conformalTime f t₀ t.1` on `U : Opens ℝ`. -/
theorem contMDiff_conformalTime_subtypeVal {U : Opens ℝ} [PreconnectedSpace U]
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1) {t₀ : ℝ} (ht₀ : t₀ ∈ U) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (fun t : U ↦ conformalTime f t₀ t.1) := fun t ↦
  contMDiffAt_subtype_iff.mpr <| contMDiffAt_iff_contDiffAt.mpr
    ((contDiffOn_conformalTime hf hf_pos ht₀).contDiffAt (U.isOpen.mem_nhds t.2))

/-- Auxiliary GRW time factor `φ(t) = (f t)⁻¹ * conformalTime f t₀ t`. -/
def grwPhi (f : ℝ → ℝ) (t₀ t : ℝ) : ℝ := (f t)⁻¹ * conformalTime f t₀ t

/-- Unfolding lemma for `grwPhi`. -/
lemma grwPhi_def (f : ℝ → ℝ) (t₀ t : ℝ) :
    grwPhi f t₀ t = (f t)⁻¹ * conformalTime f t₀ t := by rfl

/-- Positivity of `grwPhi f t₀ t.1` when `t₀ < t.1` on a preconnected interval `U`. -/
theorem grwPhi_pos {U : Opens ℝ} [PreconnectedSpace U]
    {f : ℝ → ℝ} (hfc : ContinuousOn f U) (hf_pos : ∀ s : U, 0 < f s.1)
    {t₀ : ℝ} (ht₀ : t₀ ∈ U) {t : U} (ht : t₀ < t.1) :
    0 < grwPhi f t₀ t.1 :=
  mul_pos (inv_pos.mpr (hf_pos t)) (conformalTime_pos_of_mem_opens hfc hf_pos ht₀ ht)

/-- Transnormal nullcone defining function `F(t, x) = -(∫_{t₀}^t ds/f(s))² + r(x)²` on
`U × F`. -/
def nullconePotential {U : Opens ℝ} {F : Type*} (f : ℝ → ℝ) (t₀ : ℝ) (r : F → ℝ)
    (p : U × F) : ℝ :=
  -(conformalTime f t₀ p.1.1) ^ 2 + (r p.2) ^ 2

/-- Unfolding lemma for `nullconePotential`. -/
lemma nullconePotential_def {U : Opens ℝ} {F : Type*} (f : ℝ → ℝ) (t₀ : ℝ) (r : F → ℝ)
    (p : U × F) :
    nullconePotential f t₀ r p = -(conformalTime f t₀ p.1.1) ^ 2 + (r p.2) ^ 2 := by rfl

/-- Pointwise evaluation of `nullconePotential`. -/
@[simp, grind =]
lemma nullconePotential_apply {U : Opens ℝ} {F : Type*} (f : ℝ → ℝ) (t₀ : ℝ) (r : F → ℝ)
    (p : U × F) :
    nullconePotential f t₀ r p = -(conformalTime f t₀ p.1.1) ^ 2 + (r p.2) ^ 2 := by rfl

/-- Future nullcone `Λ⁺ = {(t, x) ∈ U × F | F(t, x) = 0 ∧ t₀ < t}` in a GRW spacetime. -/
def grwFutureNullcone (U : Opens ℝ) {F : Type*} (f : ℝ → ℝ) (t₀ : ℝ) (r : F → ℝ) :
    Set (U × F) :=
  {p | nullconePotential f t₀ r p = 0 ∧ t₀ < p.1.1}

/-- Unfolding lemma for `grwFutureNullcone`. -/
lemma grwFutureNullcone_def (U : Opens ℝ) {F : Type*} (f : ℝ → ℝ) (t₀ : ℝ) (r : F → ℝ) :
    grwFutureNullcone U f t₀ r = {p | nullconePotential f t₀ r p = 0 ∧ t₀ < p.1.1} := by rfl

/-- Membership characterization for `grwFutureNullcone`. -/
@[simp, grind =]
lemma mem_grwFutureNullcone {U : Opens ℝ} {F : Type*} {f : ℝ → ℝ} {t₀ : ℝ} {r : F → ℝ}
    {p : U × F} :
    p ∈ grwFutureNullcone U f t₀ r ↔ nullconePotential f t₀ r p = 0 ∧ t₀ < p.1.1 := by
  exact Iff.rfl

section HalfGradNullcone

variable {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {JF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold JF ∞ F]
  [RiemannianBundle (fun y : F ↦ TangentSpace JF y)]

/-- Half the ambient GRW gradient `(1 / 2) ∇̄F = φ(t) ∂_t + (r(x) / f(t)²) Dr(x)`. -/
def halfGradNullcone (U : Opens ℝ) (f : ℝ → ℝ) (t₀ : ℝ) (r : F → ℝ) (p : U × F) :
    TangentSpace (𝓘(ℝ, ℝ).prod JF) p :=
  grwPhi f t₀ p.1.1 • grwUnitTimeField (JF := JF) U F p +
    (r p.2 / f p.1.1 ^ 2) •
      TauCeti.Manifold.prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _)
        (mgradient JF r) p

/-- Unfolding lemma for `halfGradNullcone`. -/
lemma halfGradNullcone_def (U : Opens ℝ) (f : ℝ → ℝ) (t₀ : ℝ) (r : F → ℝ) (p : U × F) :
    halfGradNullcone (JF := JF) U f t₀ r p =
      grwPhi f t₀ p.1.1 • grwUnitTimeField (JF := JF) U F p +
        (r p.2 / f p.1.1 ^ 2) •
          TauCeti.Manifold.prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _)
            (mgradient JF r) p := by rfl

/-- Product components of `halfGradNullcone`. -/
lemma tangentSpaceProdEquiv_halfGradNullcone (U : Opens ℝ) (f : ℝ → ℝ) (t₀ : ℝ) (r : F → ℝ)
    (p : U × F) :
    TauCeti.Manifold.tangentSpaceProdEquiv p (halfGradNullcone (JF := JF) U f t₀ r p) =
      (grwPhi f t₀ p.1.1 • openRealUnitField U p.1,
        (r p.2 / f p.1.1 ^ 2) • mgradient JF r p.2) := by
  rw [halfGradNullcone_def, map_add, map_smul, map_smul, tangentSpaceProdEquiv_grwUnitTimeField,
    tangentSpaceProdEquiv_prodVectorField]
  ext <;> simp

omit [FiniteDimensional ℝ EF] [IsManifold JF ∞ F]
  [RiemannianBundle fun y : F ↦ TangentSpace JF y] in
/-- Differentiability of `nullconePotential f t₀ r` at `p`. -/
lemma mdifferentiableAt_nullconePotential {U : Opens ℝ} [PreconnectedSpace U]
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1) {t₀ : ℝ} (ht₀ : t₀ ∈ U) {r : F → ℝ} {p : U × F}
    (hr : MDifferentiableAt JF 𝓘(ℝ) r p.2) :
    MDifferentiableAt (𝓘(ℝ, ℝ).prod JF) 𝓘(ℝ) (nullconePotential f t₀ r) p := by
  have hd := ((hasDerivAt_conformalTime_subtypeVal (continuousOn_of_contMDiff_subtypeVal hf)
    hf_pos ht₀ p.1).pow 2).neg
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ) (fun t : U ↦ -(conformalTime f t₀ t.1) ^ 2) p.1 :=
    hd.differentiableAt.mdifferentiableAt.comp p.1
      ((contMDiff_subtype_val (n := ∞) p.1).mdifferentiableAt (by simp))
  have hpot : nullconePotential f t₀ r =
      (fun t : U ↦ -(conformalTime f t₀ t.1) ^ 2) ∘ Prod.fst +
        (fun y : F ↦ r y ^ 2) ∘ Prod.snd := by ext q; simp
  rw [hpot]
  exact (h1.comp p mdifferentiableAt_fst).add ((hr.pow 2).comp p mdifferentiableAt_snd)

/-- **Gradient identity for the nullcone potential (`eq:gradF`)**:
`g_grw (halfGradNullcone U f t₀ r p) v = (1 / 2) * d(nullconePotential f t₀ r) p v`. -/
theorem grwWarpedMetric_halfGradNullcone_eq_half_mvfderiv
    (U : Opens ℝ) [PreconnectedSpace U]
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    {t₀ : ℝ} (ht₀ : t₀ ∈ U) {r : F → ℝ} {p : U × F}
    (hgF : ∀ u w : TangentSpace JF p.2, gF.inner p.2 u w = inner ℝ u w)
    (hr : MDifferentiableAt JF 𝓘(ℝ) r p.2)
    (v : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF p
        (halfGradNullcone (JF := JF) U f t₀ r p) v =
      (1 / 2 : ℝ) * mvfderiv (𝓘(ℝ, ℝ).prod JF) (nullconePotential f t₀ r) p v := by
  have hcon_d := hasDerivAt_conformalTime_subtypeVal (continuousOn_of_contMDiff_subtypeVal hf)
    hf_pos ht₀ p.1
  have hsub_d : HasDerivAt (fun t : ℝ ↦ -(conformalTime f t₀ t) ^ 2)
      (-(2 * conformalTime f t₀ p.1.1 * (f p.1.1)⁻¹)) p.1.1 := by
    convert (hcon_d.pow 2).neg using 1; ring
  have hf_ne : f p.1.1 ≠ 0 := (hf_pos p.1).ne'
  have hmv_t : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ)
      (fun t : U ↦ -(conformalTime f t₀ t.1) ^ 2) p.1 :=
    hsub_d.differentiableAt.mdifferentiableAt.comp p.1
      ((contMDiff_subtype_val (n := ∞) p.1).mdifferentiableAt (by simp))
  have hmv_r : MDifferentiableAt JF 𝓘(ℝ) (fun y : F ↦ r y ^ 2) p.2 := hr.pow 2
  have hpot : nullconePotential f t₀ r =
      (fun t : U ↦ -(conformalTime f t₀ t.1) ^ 2) ∘ Prod.fst +
        (fun y : F ↦ r y ^ 2) ∘ Prod.snd := by ext q; simp
  rw [hpot, mvfderiv_add (hmv_t.comp p mdifferentiableAt_fst)
      (hmv_r.comp p mdifferentiableAt_snd), add_apply,
    TauCeti.mvfderiv_comp_fst_apply, TauCeti.mvfderiv_comp_snd_apply]
  have hv1 (w₁ : TangentSpace 𝓘(ℝ, ℝ) p.1) :
      mvfderiv 𝓘(ℝ, ℝ) (fun t : U ↦ -(conformalTime f t₀ t.1) ^ 2) p.1 w₁ =
      -(2 * conformalTime f t₀ p.1.1 * (f p.1.1)⁻¹) *
        NormedSpace.fromTangentSpace p.1.1 (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 w₁) := by
    rw [mvfderiv_openReal_eq_mul_timeDeriv,
      show (fun t : U ↦ -(conformalTime f t₀ t.1) ^ 2) =
        (fun s : ℝ ↦ -(conformalTime f t₀ s) ^ 2) ∘ Subtype.val from rfl,
      timeDeriv_comp_subtypeVal U hsub_d.differentiableAt, hsub_d.deriv]
    ring
  have hv2 (w₂ : TangentSpace JF p.2) :
      mvfderiv JF (fun y : F ↦ r y ^ 2) p.2 w₂ = 2 * r p.2 * mvfderiv JF r p.2 w₂ := by
    rw [show (fun y : F ↦ r y ^ 2) = r * r from funext fun y ↦ sq (r y),
      mvfderiv_mul hr hr, add_apply]
    change r p.2 * mvfderiv JF r p.2 w₂ + r p.2 * mvfderiv JF r p.2 w₂ = _
    ring
  have hv1_v : mvfderiv 𝓘(ℝ, ℝ) (fun t : U ↦ -(conformalTime f t₀ t.1) ^ 2) p.1
        (TauCeti.Manifold.tangentSpaceProdEquiv p v).1 =
      -(2 * conformalTime f t₀ p.1.1 * (f p.1.1)⁻¹) *
        NormedSpace.fromTangentSpace p.1.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1
            (TauCeti.Manifold.tangentSpaceProdEquiv p v).1) := hv1 _
  have hv2_v : mvfderiv JF (fun y : F ↦ r y ^ 2) p.2
        (TauCeti.Manifold.tangentSpaceProdEquiv p v).2 =
      2 * r p.2 * mvfderiv JF r p.2 (TauCeti.Manifold.tangentSpaceProdEquiv p v).2 := hv2 _
  rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply] at hv1_v hv2_v
  rw [hv1_v, hv2_v, grwWarpedMetric_apply, tangentSpaceProdEquiv_halfGradNullcone]
  simp only [map_smul, smul_apply, smul_eq_mul, fromTangentSpace_openRealUnitField, hgF,
    inner_mgradient, Function.comp_apply, TauCeti.Manifold.tangentSpaceProdEquiv_apply]
  rw [grwPhi_def]
  field_simp [hf_ne]

/-- Squared GRW norm of `halfGradNullcone` on the eikonal locus `‖Dr(x)‖ = 1`:
`g_grw (halfGradNullcone) (halfGradNullcone) = (f t)⁻² * nullconePotential`. -/
theorem grwWarpedMetric_halfGradNullcone_self
    (U : Opens ℝ) {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (t₀ : ℝ) {r : F → ℝ} {p : U × F}
    (hgF : ∀ u w : TangentSpace JF p.2, gF.inner p.2 u w = inner ℝ u w)
    (heik : ‖mgradient JF r p.2‖ = 1) :
    grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF p
        (halfGradNullcone (JF := JF) U f t₀ r p)
        (halfGradNullcone (JF := JF) U f t₀ r p) =
      (f p.1.1 ^ 2)⁻¹ * nullconePotential f t₀ r p := by
  have hf_ne : f p.1.1 ≠ 0 := (hf_pos p.1).ne'
  rw [grwWarpedMetric_apply, tangentSpaceProdEquiv_halfGradNullcone]
  simp only [map_smul, smul_apply, smul_eq_mul, fromTangentSpace_openRealUnitField, hgF,
    real_inner_self_eq_norm_sq, heik, one_pow, mul_one, Function.comp_apply]
  rw [grwPhi_def, nullconePotential_def]
  field_simp [hf_ne]

/-- Nullity (`eq:null_lambda`) of `halfGradNullcone` along `grwFutureNullcone`. -/
theorem grwWarpedMetric_halfGradNullcone_self_eq_zero
    (U : Opens ℝ) {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    {t₀ : ℝ} {r : F → ℝ} {p : U × F}
    (hp : p ∈ grwFutureNullcone U f t₀ r)
    (hgF : ∀ u w : TangentSpace JF p.2, gF.inner p.2 u w = inner ℝ u w)
    (heik : ‖mgradient JF r p.2‖ = 1) :
    grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF p
        (halfGradNullcone (JF := JF) U f t₀ r p)
        (halfGradNullcone (JF := JF) U f t₀ r p) = 0 := by
  rw [grwWarpedMetric_halfGradNullcone_self U hf hf_pos gF t₀ hgF heik,
    (mem_grwFutureNullcone.mp hp).1, mul_zero]

/-- Pairing of `halfGradNullcone` with the unit timelike field `∂_t`. -/
theorem grwWarpedMetric_halfGradNullcone_grwUnitTimeField
    (U : Opens ℝ) {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (t₀ : ℝ) (r : F → ℝ) (p : U × F) :
    grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF p
        (halfGradNullcone (JF := JF) U f t₀ r p) (grwUnitTimeField (JF := JF) U F p) =
      -grwPhi f t₀ p.1.1 := by
  rw [grwWarpedMetric_apply, tangentSpaceProdEquiv_halfGradNullcone,
    tangentSpaceProdEquiv_grwUnitTimeField]
  simp only [map_smul, map_zero, smul_eq_mul, mul_zero, add_zero,
    fromTangentSpace_openRealUnitField, mul_one]

/-- Future-pointing property of `halfGradNullcone`: `g_grw (halfGradNullcone) ∂_t < 0` on
`grwFutureNullcone`. -/
theorem grwWarpedMetric_halfGradNullcone_grwUnitTimeField_neg
    (U : Opens ℝ) [PreconnectedSpace U]
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    {t₀ : ℝ} (ht₀ : t₀ ∈ U) {r : F → ℝ} {p : U × F}
    (hp : p ∈ grwFutureNullcone U f t₀ r) :
    grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF p
        (halfGradNullcone (JF := JF) U f t₀ r p) (grwUnitTimeField (JF := JF) U F p) < 0 := by
  rw [grwWarpedMetric_halfGradNullcone_grwUnitTimeField]
  exact neg_lt_zero.mpr (grwPhi_pos (continuousOn_of_contMDiff_subtypeVal hf) hf_pos ht₀
    (mem_grwFutureNullcone.mp hp).2)

end HalfGradNullcone

section Example21

/-- On any finite-dimensional real inner product space, `grad ‖x‖ = ‖x‖⁻¹ • x` at `x ≠ 0`. -/
theorem mgradient_norm_model_space {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {x : E} (hx : x ≠ 0) :
    mgradient 𝓘(ℝ, E) norm x = ‖x‖⁻¹ • (NormedSpace.fromTangentSpace x).symm x := by
  rw [eq_comm, eq_mgradient_iff]
  intro v
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hcomp : HasFDerivAt (fun y : E ↦ ‖y‖) ((2 * ‖x‖)⁻¹ • (2 • innerSL ℝ x)) x := by
    have hsq := ((Real.hasStrictDerivAt_sqrt (pow_pos hnorm_pos 2).ne').hasDerivAt).comp_hasFDerivAt
      x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    simpa [Function.comp_def, Real.sqrt_sq] using hsq
  have hfd : fderiv ℝ (norm : E → ℝ) x = ‖x‖⁻¹ • innerSL ℝ x := by
    rw [hcomp.fderiv]
    ext y
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp [hnorm_pos.ne']
  rw [mvfderiv_eq_fderiv, hfd, ContinuousLinearMap.comp_apply, smul_apply,
    innerSL_apply_apply, smul_eq_mul]
  change ⟪‖x‖⁻¹ • x, NormedSpace.fromTangentSpace x v⟫_ℝ = _
  rw [inner_smul_left, RCLike.conj_to_real]
  rfl

/-- `‖x‖ • grad ‖x‖ = x` for every `x` in a finite-dimensional real inner product space. -/
theorem smul_mgradient_norm_model_space {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (x : E) :
    ‖x‖ • mgradient 𝓘(ℝ, E) norm x = (NormedSpace.fromTangentSpace x).symm x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [mgradient_norm_model_space hx, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),
      one_smul]

/-- Eikonal equation `‖grad ‖x‖‖ = 1` away from the origin. -/
theorem norm_mgradient_norm_model_space {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {x : E} (hx : x ≠ 0) :
    ‖mgradient 𝓘(ℝ, E) norm x‖ = 1 := by
  rw [mgradient_norm_model_space hx, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx))]
  let sx : TangentSpace 𝓘(ℝ, E) x := (NormedSpace.fromTangentSpace x).symm x
  have hnorm_symm : ‖sx‖ = ‖x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg sx) (norm_nonneg x), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, TauCeti.Manifold.inner_tangentSpace_vectorSpace]
    simp [sx]
  rw [show ‖(NormedSpace.fromTangentSpace x).symm x‖ = ‖sx‖ from rfl, hnorm_symm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)

/-- **Example 2.1 (`ex:L`)**: on `-I ×_f ℝ^{n+1}`, `halfGradNullcone` for `r = norm` equals
`φ(t) ∂_t + (f(t)²)⁻¹ x`. -/
theorem halfGradNullcone_euclideanSpace (n : ℕ) (U : Opens ℝ) (f : ℝ → ℝ) (t₀ : ℝ)
    (p : U × EuclideanSpace ℝ (Fin (n + 1))) :
    halfGradNullcone (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) U f t₀ norm p =
      grwPhi f t₀ p.1.1 •
          grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) U _ p +
        (f p.1.1 ^ 2)⁻¹ •
          TauCeti.Manifold.prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _)
            (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ (NormedSpace.fromTangentSpace y).symm y)
            p := by
  rw [halfGradNullcone_def]
  congr 1
  rw [div_eq_mul_inv, mul_comm, mul_smul]
  congr 1
  apply (TauCeti.Manifold.tangentSpaceProdEquiv p).injective
  rw [map_smul, tangentSpaceProdEquiv_prodVectorField, tangentSpaceProdEquiv_prodVectorField]
  ext <;> simp [smul_mgradient_norm_model_space]

/-- **Example 2.1 (Lorentz--Minkowski specialization, L211)**: for `f ≡ 1`, `U = ⊤`, `t₀ = 0`,
`halfGradNullcone` equals `t ∂_t + x`. -/
theorem halfGradNullcone_euclideanSpace_minkowski (n : ℕ)
    (p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin (n + 1))) :
    halfGradNullcone (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) ⊤ (fun _ ↦ 1) 0 norm p =
      p.1.1 • grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) ⊤ _ p +
        TauCeti.Manifold.prodVectorField (0 : Π _ : (⊤ : Opens ℝ), TangentSpace 𝓘(ℝ, ℝ) _)
          (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ (NormedSpace.fromTangentSpace y).symm y)
          p := by
  rw [halfGradNullcone_euclideanSpace]
  have hphi : grwPhi (fun _ ↦ 1) 0 p.1.1 = p.1.1 := by
    rw [grwPhi_def, conformalTime_def]; simp
  simp [hphi]

end Example21

end Papers.arxiv_2508_13852

end
