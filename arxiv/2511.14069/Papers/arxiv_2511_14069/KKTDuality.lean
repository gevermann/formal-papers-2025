module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuoqing Zheng, Tao Liu, Xuyang Wu,
   "Primal-Dual Bundle Methods for Linear Equality-Constrained Problems", arXiv:2511.14069 (v1),
   https://arxiv.org/abs/2511.14069. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.FenchelRockafellar
public import Papers.arxiv_2511_14069.Models

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# KKT Multipliers, Augmented Strong Duality, and Slater Qualification

KKT optimality and augmented strong duality identities, null-space projection reformulations,
range-aligned KKT multiplier existence under relative-interior Slater qualification, and a genuine
boundary counterexample when qualification is omitted for `arXiv:2511.14069v1` (*Primal-Dual Bundle
Methods for Linear Equality-Constrained Problems* by Zhuoqing Zheng, Tao Liu, and Xuyang Wu),
verified under standard Lean axioms.

## Main declarations

* **KKT conditions, augmented strong duality, and null-space projection equivalences**:
  `inner_toEuclideanLin_transpose`, `mem_subdifferential_coe_iff_eq_gradient`,
  `IsKKTMultiplier.gradient_add_eq_zero`, `IsKKTMultiplier.isMMPrimalStep`,
  `IsKKTMultiplier.augDualFunc_eq`, `isPrimalOpt_of_isKKTMultiplier`,
  `exists_isKKTMultiplier_iff_exists_subgrad_mem_range_transpose`,
  `exists_isKKTMultiplier_iff_exists_subgrad_nullProj_eq_zero`.
* **Slater KKT multiplier existence, range-aligned multipliers, and qualification counterexample**:
  `continuous_of_convexOn_univ`, `convex_epigraph_erealCompositeObj`,
  `exists_isKKTMultiplier_of_slater`, `lemma_vstar_in_range`,
  `lemma_vstar_in_range_of_forall_ne_top`, `errataSmoothObj`, `errataNonsmoothObj`,
  `errataMatrix`, `not_exists_isKKTMultiplier_under_problemAssumption_alone`.

## Source correspondence

Read against `main.tex` (`arXiv:2511.14069v1`):

* Section 3.1 & Appendix A.2: KKT strong duality, `exists_isKKTMultiplier_of_slater`,
  `lemma_vstar_in_range`, and `lemma_vstar_in_range_of_forall_ne_top`.
* Section 3.3:
  `isPrimalOpt_of_isKKTMultiplier`,
  `exists_isKKTMultiplier_iff_exists_subgrad_mem_range_transpose`, and
  `exists_isKKTMultiplier_iff_exists_subgrad_nullProj_eq_zero`.

## Formalization Notes

`not_exists_isKKTMultiplier_under_problemAssumption_alone` constructs a `1`-dimensional
counterexample satisfying `ProblemAssumption` (with `1`-strongly convex, `1`-smooth quadratic `f`
and proper lower-semicontinuous convex `h`) for which no KKT multiplier exists because
`0 ∉ ri(dom h)`, motivating `HasSlaterQualification` in `lemma_vstar_in_range`; see
`README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_14069

open Set Filter
open scoped RealInnerProductSpace Matrix Pointwise Topology

/-! ### 1. KKT optimality, augmented strong duality, and null-space projection equivalences -/

section KKTAndStrongDuality

variable {m n : ℕ}

/-- Adjoint identity `⟪z, Aᵀ v⟫ = ⟪A z, v⟫` for `Matrix.toEuclideanLin`. -/
theorem inner_toEuclideanLin_transpose (A : Matrix (Fin m) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    ⟪z, Aᵀ.toEuclideanLin v⟫ = ⟪A.toEuclideanLin z, v⟫ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private lemma hasFDerivAt_innerSL_gradient {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hd : DifferentiableAt ℝ f x) :
    HasFDerivAt f (innerSL ℝ (gradient f x)) x := by
  have hg := hd.hasGradientAt.hasFDerivAt
  have heq : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f x) :
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) = innerSL ℝ (gradient f x) := by ext y; simp
  rwa [heq] at hg

/-- For a convex function differentiable at `x`, its extended-real subdifferential at `x`
consists solely of `gradient f x`. -/
theorem mem_subdifferential_coe_iff_eq_gradient {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x g : EuclideanSpace ℝ (Fin n)} (hf : ConvexOn ℝ Set.univ f)
    (hd : DifferentiableAt ℝ f x) :
    g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ (f z : EReal)) x ↔ g = gradient f x := by
  have hdf := hasFDerivAt_innerSL_gradient hd
  rw [TauCeti.mem_subdifferential_coe_iff]
  refine ⟨fun hg ↦ ?_, fun hEq z ↦ ?_⟩
  · refine ext_inner_right ℝ fun v ↦ ?_
    let ψ : ℝ → ℝ := fun t ↦ f (x + t • v) - t * ⟪g, v⟫
    have hloc : IsLocalMin ψ 0 := Filter.Eventually.of_forall fun t ↦ by
      have hstep := hg (x + t • v)
      simp only [ψ, zero_smul, add_zero, zero_mul, sub_zero, add_sub_cancel_left,
        innerₗ_apply_apply, real_inner_smul_left, real_inner_comm v g] at hstep ⊢
      linarith
    have hpath : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hf0 : HasFDerivAt f (innerSL ℝ (gradient f x)) (x + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hdf
    have hdψ : HasDerivAt ψ (⟪gradient f x, v⟫ - ⟪g, v⟫) 0 := by
      simpa [ψ, Function.comp_def, one_mul] using
        (hf0.comp_hasDerivAt (0 : ℝ) hpath).fun_sub ((hasDerivAt_id (0 : ℝ)).mul_const ⟪g, v⟫)
    linarith [hloc.hasDerivAt_eq_zero hdψ]
  · rw [hEq, innerₗ_apply_apply, real_inner_comm]
    exact hf.add_inner_le_of_hasFDerivAt hdf z

/-- When `h = 0` and `f` is convex and differentiable, `IsKKTMultiplier f 0 A xStar vStar`
reduces to `gradient f xStar + Aᵀ.toEuclideanLin vStar = 0`. -/
theorem IsKKTMultiplier.gradient_add_eq_zero {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    {vStar : EuclideanSpace ℝ (Fin m)} (hf : ConvexOn ℝ Set.univ f) (hd : Differentiable ℝ f)
    (hkkt : IsKKTMultiplier f 0 A xStar vStar) :
    gradient f xStar + Aᵀ.toEuclideanLin vStar = 0 := by
  have hmem := isKKTMultiplier_iff.mp hkkt
  have hF : TauCeti.erealCompositeObj f 0 = fun z ↦ (f z : EReal) := by
    ext z; exact TauCeti.erealCompositeObj_zero_right f z
  rw [hF, mem_subdifferential_coe_iff_eq_gradient hf (hd xStar)] at hmem
  rw [← hmem, neg_add_cancel]

/-- At any feasible KKT pair `(xStar, vStar)` with `0 ≤ ρ`, `xStar` globally minimizes the
augmented Lagrangian `L_ρ(·, vStar)`. -/
theorem IsKKTMultiplier.isMMPrimalStep {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EReal} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {ρ : ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    {vStar : EuclideanSpace ℝ (Fin m)} (hkkt : IsKKTMultiplier f h A xStar vStar)
    (hfeas : A.toEuclideanLin xStar = b) (hρ : 0 ≤ ρ) :
    IsMMPrimalStep f h A b ρ vStar xStar := by
  rw [isMMPrimalStep_iff, isMinOn_univ_iff]
  have hda := isMinOn_univ_iff.mp (isDAPrimalStep_iff.mp (hkkt.isDAPrimalStep (b := b)))
  intro x
  have h0 : augLagrangian f h A b ρ xStar vStar = lagrangian f h A b xStar vStar := by
    simp [augLagrangian_apply, lagrangian_apply, hfeas]
  rw [h0]
  refine (hda x).trans ?_
  rw [lagrangian_apply, augLagrangian_apply]
  gcongr
  exact le_add_of_nonneg_right (by positivity)

/-- Augmented strong duality identity `augDualFunc f h A b ρ vStar = F(xStar)` at any feasible
KKT pair `(xStar, vStar)` for `0 ≤ ρ`. -/
theorem IsKKTMultiplier.augDualFunc_eq {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EReal} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {ρ : ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    {vStar : EuclideanSpace ℝ (Fin m)} (hkkt : IsKKTMultiplier f h A xStar vStar)
    (hfeas : A.toEuclideanLin xStar = b) (hρ : 0 ≤ ρ) :
    augDualFunc f h A b ρ vStar = TauCeti.erealCompositeObj f h xStar := by
  simpa [augLagrangian_apply, hfeas] using (hkkt.isMMPrimalStep hfeas hρ).augDualFunc_eq

/-- Sufficiency of the KKT conditions: any feasible point `xStar` admitting a KKT multiplier
`vStar` is a global primal optimum (`IsPrimalOpt f h A b xStar`). -/
theorem isPrimalOpt_of_isKKTMultiplier {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EReal} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {xStar : EuclideanSpace ℝ (Fin n)}
    {vStar : EuclideanSpace ℝ (Fin m)} (hkkt : IsKKTMultiplier f h A xStar vStar)
    (hfeas : A.toEuclideanLin xStar = b) :
    IsPrimalOpt f h A b xStar := by
  have hmem := isKKTMultiplier_iff.mp hkkt
  obtain ⟨hbot, htop, -⟩ := (TauCeti.mem_subdifferential_iff _).mp hmem
  refine isPrimalOpt_iff.mpr ⟨hfeas, mt TauCeti.erealCompositeObj_eq_bot_iff.mpr hbot,
    mt TauCeti.erealCompositeObj_eq_top_iff.mpr htop, fun x hx ↦ ?_⟩
  rw [← hkkt.dualFunc_eq hfeas]
  exact dualFunc_le_of_isFeasible (isFeasible_iff.mpr hx) vStar

/-- Existence of a KKT multiplier `vStar` is equivalent to the existence of a composite
subgradient `gStar ∈ ∂F(xStar)` lying in `range(Aᵀ)`. -/
theorem exists_isKKTMultiplier_iff_exists_subgrad_mem_range_transpose
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {h : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {xStar : EuclideanSpace ℝ (Fin n)} :
    (∃ vStar, IsKKTMultiplier f h A xStar vStar) ↔
      ∃ gStar ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (TauCeti.erealCompositeObj f h) xStar,
        gStar ∈ LinearMap.range Aᵀ.toEuclideanLin := by
  refine ⟨?_, ?_⟩
  · rintro ⟨vStar, hkkt⟩
    exact ⟨-Aᵀ.toEuclideanLin vStar, isKKTMultiplier_iff.mp hkkt, -vStar, map_neg _ _⟩
  · rintro ⟨gStar, hg, v, rfl⟩
    refine ⟨-v, isKKTMultiplier_iff.mpr ?_⟩
    simpa using hg

/-- Existence of a KKT multiplier `vStar` is equivalent to the existence of a composite
subgradient `gStar ∈ ∂F(xStar)` whose null-space projection `nullProj A gStar` vanishes. -/
theorem exists_isKKTMultiplier_iff_exists_subgrad_nullProj_eq_zero
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {h : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {xStar : EuclideanSpace ℝ (Fin n)} :
    (∃ vStar, IsKKTMultiplier f h A xStar vStar) ↔
      ∃ gStar ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (TauCeti.erealCompositeObj f h) xStar,
        nullProj A gStar = 0 := by
  simp_rw [nullProj_eq_zero_iff_mem_range_transpose]
  exact exists_isKKTMultiplier_iff_exists_subgrad_mem_range_transpose

end KKTAndStrongDuality

/-! ### 2. Slater KKT multiplier existence, range alignment, and qualification counterexample -/

section SlaterAndRangeMultipliers

variable {m n : ℕ}

/-- Every real-valued function convex on all of `EuclideanSpace ℝ (Fin n)` is continuous. -/
theorem continuous_of_convexOn_univ {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) : Continuous φ := by
  rw [← continuousOn_univ, ← interior_univ]
  exact hφ.continuousOn_interior

/-- Epigraph convexity for `TauCeti.erealCompositeObj f₀ h` when `f₀` is convex on `univ` and `h`
never takes `⊥` and has convex epigraph. -/
theorem convex_epigraph_erealCompositeObj {f₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EReal} (hf₀ : ConvexOn ℝ Set.univ f₀)
    (hbot : ∀ x, h x ≠ ⊥)
    (hh : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | h p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ |
      TauCeti.erealCompositeObj f₀ h p.1 ≤ (p.2 : EReal)} := by
  rintro ⟨x, r⟩ hxr ⟨y, s⟩ hys a b ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hxr hys ⊢
  have hx_top : h x ≠ ⊤ := fun ht ↦ by
    rw [TauCeti.erealCompositeObj_eq_top_iff.mpr ht, top_le_iff] at hxr
    exact EReal.coe_ne_top _ hxr
  have hy_top : h y ≠ ⊤ := fun ht ↦ by
    rw [TauCeti.erealCompositeObj_eq_top_iff.mpr ht, top_le_iff] at hys
    exact EReal.coe_ne_top _ hys
  rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hbot x) hx_top, EReal.coe_le_coe_iff,
    TauCeti.compositeObj_def] at hxr
  rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hbot y) hy_top, EReal.coe_le_coe_iff,
    TauCeti.compositeObj_def] at hys
  have hf_comb := hf₀.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hf_comb
  have hh_comb := TauCeti.le_coe_of_convex_epigraph hh hx_top hy_top ha hb hab
  calc
    TauCeti.erealCompositeObj f₀ h (a • x + b • y)
      = (f₀ (a • x + b • y) : EReal) + h (a • x + b • y) :=
        TauCeti.erealCompositeObj_def _ _ _
    _ ≤ ((a * f₀ x + b * f₀ y : ℝ) : EReal) +
          ((a * (h x).toReal + b * (h y).toReal : ℝ) : EReal) := by
        gcongr
    _ ≤ ((a * r + b * s : ℝ) : EReal) := by
        rw [← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith [mul_le_mul_of_nonneg_left hxr ha, mul_le_mul_of_nonneg_left hys hb]

/-- Under `ProblemAssumption` and `HasSlaterQualification`, there exists a KKT multiplier `vStar`
at the primal optimum `xStar`. -/
theorem exists_isKKTMultiplier_of_slater {f : EuclideanSpace ℝ (Fin n) → ℝ} {β : ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EReal} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {xStar : EuclideanSpace ℝ (Fin n)}
    (hp : ProblemAssumption f β h A b xStar) (hslater : HasSlaterQualification h A b) :
    ∃ vStar : EuclideanSpace ℝ (Fin m), IsKKTMultiplier f h A xStar vStar := by
  classical
  obtain ⟨hf_conv, -, hh_prop, -, hh_conv, hopt⟩ := problemAssumption_iff.mp hp
  obtain ⟨hxStar_feas, hxStar_bot, hxStar_top, hxStar_min⟩ := isPrimalOpt_iff.mp hopt
  obtain ⟨x₀, hx₀_ri, hx₀_feas⟩ := hasSlaterQualification_iff.mp hslater
  let D : Set (EuclideanSpace ℝ (Fin n)) := {x | h x ≠ ⊤}
  have hxStar_D : xStar ∈ D := hxStar_top
  have hx₀_D : x₀ ∈ D := intrinsicInterior_subset hx₀_ri
  let S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) := affineSpan ℝ D
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := S.direction
  have hxStar_S : xStar ∈ S := subset_affineSpan ℝ D hxStar_D
  have hx₀_S : x₀ ∈ S := subset_affineSpan ℝ D hx₀_D
  let w₀ : W := ⟨x₀ - xStar, AffineSubspace.vsub_mem_direction hx₀_S hxStar_S⟩
  have hnhds0 : {v : W | x₀ + (v : EuclideanSpace ℝ (Fin n)) ∈ D} ∈ 𝓝 (0 : W) :=
    TauCeti.setOf_add_mem_mem_nhds_of_mem_intrinsicInterior hx₀_ri
  have hcont_sub : ContinuousAt (fun w : W ↦ w - w₀) w₀ :=
    (continuous_id.sub continuous_const).continuousAt
  have hnhds_w₀ : {w : W | xStar + (w : EuclideanSpace ℝ (Fin n)) ∈ D} ∈ 𝓝 w₀ := by
    have hpre : (fun w : W ↦ w - w₀) ⁻¹'
        {v : W | x₀ + (v : EuclideanSpace ℝ (Fin n)) ∈ D} ∈ 𝓝 w₀ := by
      rw [← sub_self w₀] at hnhds0
      exact hcont_sub hnhds0
    refine Filter.mem_of_superset hpre fun w hw ↦ ?_
    have heq : xStar + (w : EuclideanSpace ℝ (Fin n)) =
        x₀ + ((w - w₀ : W) : EuclideanSpace ℝ (Fin n)) := by
      simp only [Submodule.coe_sub, w₀]; abel
    simpa [heq] using hw
  let L : W →ₗ[ℝ] EuclideanSpace ℝ (Fin m) := A.toEuclideanLin.comp W.subtype
  let φ₁ : W → EReal := fun w ↦ if w ∈ LinearMap.ker L then (0 : EReal) else ⊤
  let φ₂ : W → EReal := fun w ↦
    TauCeti.erealCompositeObj f h (xStar + (w : EuclideanSpace ℝ (Fin n)))
  have hφ₁_conv : Convex ℝ {p : W × ℝ | φ₁ p.1 ≤ (p.2 : EReal)} := by
    have hc : ConvexOn ℝ (LinearMap.ker L : Set W) (fun _ ↦ (0 : ℝ)) :=
      convexOn_const 0 (LinearMap.ker L).convex
    simpa [φ₁] using TauCeti.convexOn_iff_convex_epigraph_ite.mp hc
  have hφ₂_conv : Convex ℝ {q : W × ℝ | φ₂ q.1 ≤ (q.2 : EReal)} := by
    let aff : W × ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin n) × ℝ :=
      (AffineMap.const ℝ W xStar + W.subtype.toAffineMap).prodMap (AffineMap.id ℝ ℝ)
    have hF := convex_epigraph_erealCompositeObj hf_conv hh_prop.ne_bot hh_conv
    convert hF.affine_preimage aff using 1
    ext ⟨w, r⟩
    simp [aff, φ₂, AffineMap.prodMap_apply]
  have hφ₁_bot : ∀ z : W, φ₁ z ≠ ⊥ := fun z ↦ by simp only [φ₁]; split_ifs <;> simp
  have hφ₂_bot : ∀ w : W, φ₂ w ≠ ⊥ := fun w ↦
    TauCeti.erealCompositeObj_ne_bot hh_prop.ne_bot _
  let U : Set W := interior {w : W | xStar + (w : EuclideanSpace ℝ (Fin n)) ∈ D}
  have hw₀_U : w₀ ∈ U := mem_interior_iff_mem_nhds.mpr hnhds_w₀
  let ψ : W → ℝ := fun w ↦ TauCeti.compositeObj f h (xStar + (w : EuclideanSpace ℝ (Fin n)))
  have hW_D_conv : Convex ℝ {w : W | xStar + (w : EuclideanSpace ℝ (Fin n)) ∈ D} := by
    rintro w₁ hw₁ w₂ hw₂ a d ha hd had
    have hDconv : Convex ℝ D := TauCeti.convex_setOf_ne_top hh_conv
    have hcomb : xStar + ((a • w₁ + d • w₂ : W) : EuclideanSpace ℝ (Fin n)) =
        a • (xStar + (w₁ : EuclideanSpace ℝ (Fin n))) +
          d • (xStar + (w₂ : EuclideanSpace ℝ (Fin n))) := by
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower]
      calc
        xStar + (a • (w₁ : EuclideanSpace ℝ (Fin n)) + d • (w₂ : EuclideanSpace ℝ (Fin n)))
          = (a + d) • xStar +
              (a • (w₁ : EuclideanSpace ℝ (Fin n)) + d • (w₂ : EuclideanSpace ℝ (Fin n))) := by
            rw [had, one_smul]
        _ = _ := by module
    rw [mem_ofPred_eq] at hw₁ hw₂ ⊢
    rw [hcomb]
    exact hDconv hw₁ hw₂ ha hd had
  have hψ_conv : ConvexOn ℝ U ψ := by
    have hcomp := TauCeti.convexOn_compositeObj hf_conv hh_conv hh_prop.ne_bot
    refine ⟨hW_D_conv.interior, fun w₁ hw₁ w₂ hw₂ a d ha hd had ↦ ?_⟩
    have hcomb : xStar + ((a • w₁ + d • w₂ : W) : EuclideanSpace ℝ (Fin n)) =
        a • (xStar + (w₁ : EuclideanSpace ℝ (Fin n))) +
          d • (xStar + (w₂ : EuclideanSpace ℝ (Fin n))) := by
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower]
      calc
        xStar + (a • (w₁ : EuclideanSpace ℝ (Fin n)) + d • (w₂ : EuclideanSpace ℝ (Fin n)))
          = (a + d) • xStar +
              (a • (w₁ : EuclideanSpace ℝ (Fin n)) + d • (w₂ : EuclideanSpace ℝ (Fin n))) := by
            rw [had, one_smul]
        _ = _ := by module
    have hw₁' : xStar + (w₁ : EuclideanSpace ℝ (Fin n)) ∈ D :=
      interior_subset (s := {w : W | xStar + (w : EuclideanSpace ℝ (Fin n)) ∈ D}) hw₁
    have hw₂' : xStar + (w₂ : EuclideanSpace ℝ (Fin n)) ∈ D :=
      interior_subset (s := {w : W | xStar + (w : EuclideanSpace ℝ (Fin n)) ∈ D}) hw₂
    have hstep := hcomp.2 hw₁' hw₂' ha hd had
    dsimp only [ψ]
    rw [hcomb]
    simpa only [smul_eq_mul] using hstep
  have hψ_cont : ContinuousAt ψ w₀ := by
    have hci := hψ_conv.continuousOn_interior
    rw [isOpen_interior.interior_eq] at hci
    exact hci.continuousAt (isOpen_interior.mem_nhds hw₀_U)
  have hqual : ∃ z₀ : W, φ₁ z₀ ≠ ⊤ ∧ φ₂ z₀ ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ w in 𝓝 z₀, φ₂ w ≤ (M : EReal) := by
    refine ⟨w₀, ?_, ?_, ψ w₀ + 1, ?_⟩
    · have hker : w₀ ∈ LinearMap.ker L := by
        simp [L, w₀, map_sub, hx₀_feas, hxStar_feas]
      have hφ₁_w₀ : φ₁ w₀ = 0 := ite_eq_left hker
      simp [hφ₁_w₀]
    · have heq : xStar + (w₀ : EuclideanSpace ℝ (Fin n)) = x₀ := add_sub_cancel xStar x₀
      simpa [φ₂, heq] using mt (TauCeti.erealCompositeObj_eq_top_iff (f := f)).mp hx₀_D
    · have hev_lt : ∀ᶠ w in 𝓝 w₀, ψ w < ψ w₀ + 1 :=
        hψ_cont.eventually (gt_mem_nhds (lt_add_one (ψ w₀)))
      filter_upwards [hnhds_w₀, hev_lt] with w hwD hwlt
      dsimp only [φ₂]
      rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hh_prop.ne_bot _) hwD,
        EReal.coe_le_coe_iff]
      exact hwlt.le
  have hφ_prop : TauCeti.IsProper (φ₁ + φ₂) := by
    refine TauCeti.isProper_iff.mpr ⟨fun z ↦ EReal.add_ne_bot_iff.mpr ⟨hφ₁_bot z, hφ₂_bot z⟩,
      0, ?_⟩
    have h0_φ₁ : φ₁ 0 = 0 := ite_eq_left (LinearMap.ker L).zero_mem
    have h0_φ₂ : φ₂ 0 ≠ ⊤ := by
      simpa [φ₂] using mt (TauCeti.erealCompositeObj_eq_top_iff (f := f)).mp hxStar_top
    simpa [Pi.add_apply, h0_φ₁] using h0_φ₂
  have hmin0 : IsMinOn (φ₁ + φ₂) Set.univ (0 : W) := by
    rw [isMinOn_univ_iff]
    intro w
    simp only [Pi.add_apply]
    by_cases hw : w ∈ LinearMap.ker L
    · have hφ₁_0 : φ₁ 0 = 0 := ite_eq_left (LinearMap.ker L).zero_mem
      have hφ₁_w : φ₁ w = 0 := ite_eq_left hw
      rw [hφ₁_0, hφ₁_w, zero_add, zero_add]
      have hfeas_w : A.toEuclideanLin (xStar + (w : EuclideanSpace ℝ (Fin n))) = b := by
        have hLw : A.toEuclideanLin (w : EuclideanSpace ℝ (Fin n)) = 0 := hw
        rw [map_add, hxStar_feas, hLw, add_zero]
      simpa [φ₂] using hxStar_min (xStar + (w : EuclideanSpace ℝ (Fin n))) hfeas_w
    · have hφ₁_w : φ₁ w = ⊤ := ite_eq_right hw
      rw [hφ₁_w, EReal.top_add_of_ne_bot (hφ₂_bot w)]
      exact le_top
  have h0_mem : (0 : W) ∈ TauCeti.subdifferential (innerₗ W) (φ₁ + φ₂) 0 :=
    (TauCeti.zero_mem_subdifferential_iff_isMinOn (innerₗ W) hφ_prop 0).mpr hmin0
  rw [TauCeti.subdifferential_innerₗ_add_eq hφ₁_conv hφ₂_conv hφ₁_bot hφ₂_bot hqual 0,
    Set.mem_add] at h0_mem
  obtain ⟨u₁, hu₁, u, hu, hsum⟩ := h0_mem
  have hneg_u : -u ∈ TauCeti.subdifferential (innerₗ W) φ₁ 0 := by
    rwa [← eq_neg_of_add_eq_zero_left hsum]
  let T : W →L[ℝ] EuclideanSpace ℝ (Fin m) := L.toContinuousLinearMap
  have hu_orth : u ∈ (T.ker)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    have hwL : w ∈ LinearMap.ker L := hw
    have hnwL : -w ∈ LinearMap.ker L := (LinearMap.ker L).neg_mem hwL
    have hsub := (TauCeti.mem_subdifferential_iff (innerₗ W)).mp hneg_u
    have h1 := hsub.2.2 w
    have h2 := hsub.2.2 (-w)
    have hφ₁0 : φ₁ 0 = 0 := ite_eq_left (LinearMap.ker L).zero_mem
    have hφ₁w : φ₁ w = 0 := ite_eq_left hwL
    have hφ₁nw : φ₁ (-w) = 0 := ite_eq_left hnwL
    rw [hφ₁0, hφ₁w, zero_add, sub_zero, innerₗ_apply_apply, inner_neg_right,
      ← EReal.coe_zero, EReal.coe_le_coe_iff] at h1
    rw [hφ₁0, hφ₁nw, zero_add, sub_zero, innerₗ_apply_apply, inner_neg_left,
      inner_neg_right, neg_neg, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h2
    linarith
  rw [ContinuousLinearMap.orthogonal_ker, Submodule.topologicalClosure_eq_self] at hu_orth
  obtain ⟨y, hy⟩ := hu_orth
  refine ⟨-y, isKKTMultiplier_iff.mpr ?_⟩
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨mt TauCeti.erealCompositeObj_eq_bot_iff.mp hxStar_bot,
    mt TauCeti.erealCompositeObj_eq_top_iff.mp hxStar_top, fun x' ↦ ?_⟩
  rcases eq_or_ne (h x') ⊤ with hx'_top | hx'_top
  · rw [TauCeti.erealCompositeObj_eq_top_iff.mpr hx'_top]
    exact le_top
  · have hx'_W : x' - xStar ∈ W :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ D hx'_top) hxStar_S
    let w : W := ⟨x' - xStar, hx'_W⟩
    have hu_sub := ((TauCeti.mem_subdifferential_iff (innerₗ W)).mp hu).2.2 w
    have hφ₂0 : φ₂ 0 = TauCeti.erealCompositeObj f h xStar := by simp [φ₂]
    have hφ₂w : φ₂ w = TauCeti.erealCompositeObj f h x' := by
      simp [φ₂, w, add_sub_cancel]
    have hinner : (innerₗ W) (w - 0) u =
        (innerₗ (EuclideanSpace ℝ (Fin n))) (x' - xStar) (-Aᵀ.toEuclideanLin (-y)) := by
      simp only [sub_zero, innerₗ_apply_apply, map_neg, neg_neg]
      rw [← hy]
      change ⟪w, T.adjoint y⟫ = ⟪x' - xStar, Aᵀ.toEuclideanLin y⟫
      rw [ContinuousLinearMap.adjoint_inner_right]
      change ⟪A.toEuclideanLin (x' - xStar), y⟫ = ⟪x' - xStar, Aᵀ.toEuclideanLin y⟫
      exact (inner_toEuclideanLin_transpose A (x' - xStar) y).symm
    rwa [hφ₂0, hφ₂w, hinner] at hu_sub

/-- Under `ProblemAssumption` and `HasSlaterQualification`, for every initial dual vector `v0`
there exists a KKT multiplier `vStar` such that `vStar - v0 ∈ range(A)`. -/
theorem lemma_vstar_in_range {f : EuclideanSpace ℝ (Fin n) → ℝ} {β : ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EReal} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {xStar : EuclideanSpace ℝ (Fin n)}
    (hp : ProblemAssumption f β h A b xStar) (hslater : HasSlaterQualification h A b)
    (v0 : EuclideanSpace ℝ (Fin m)) :
    ∃ vStar : EuclideanSpace ℝ (Fin m),
      IsKKTMultiplier f h A xStar vStar ∧ vStar - v0 ∈ LinearMap.range A.toEuclideanLin := by
  obtain ⟨v₁, hv₁⟩ := exists_isKKTMultiplier_of_slater hp hslater
  let R : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := LinearMap.range A.toEuclideanLin
  let vStar : EuclideanSpace ℝ (Fin m) := v0 + R.starProjection (v₁ - v0)
  refine ⟨vStar, ?_, ?_⟩
  · have horth : v₁ - vStar ∈ Rᗮ := by
      have heq : v₁ - vStar = (v₁ - v0) - R.starProjection (v₁ - v0) := by
        dsimp only [vStar]; abel
      rw [heq]
      exact Submodule.sub_starProjection_mem_orthogonal (v₁ - v0)
    have hAT : Aᵀ.toEuclideanLin vStar = Aᵀ.toEuclideanLin v₁ := by
      have hzero : Aᵀ.toEuclideanLin (v₁ - vStar) = 0 := by
        refine ext_inner_left ℝ fun x ↦ ?_
        rw [inner_zero_right, inner_toEuclideanLin_transpose]
        exact (Submodule.mem_orthogonal R (v₁ - vStar)).mp horth (A.toEuclideanLin x) ⟨x, rfl⟩
      exact (sub_eq_zero.mp (by rw [← map_sub, hzero])).symm
    rw [isKKTMultiplier_iff, hAT]
    exact isKKTMultiplier_iff.mp hv₁
  · have hsub : vStar - v0 = R.starProjection (v₁ - v0) := add_sub_cancel_left v0 _
    rw [hsub]
    exact Submodule.starProjection_apply_mem R (v₁ - v0)

/-- Whenever `h` is finite everywhere (`∀ x, h x ≠ ⊤`), `ProblemAssumption` unconditionally
yields a KKT multiplier `vStar` satisfying `vStar - v0 ∈ range(A)`. -/
theorem lemma_vstar_in_range_of_forall_ne_top {f : EuclideanSpace ℝ (Fin n) → ℝ} {β : ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EReal} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {xStar : EuclideanSpace ℝ (Fin n)}
    (hp : ProblemAssumption f β h A b xStar) (hdom : ∀ x, h x ≠ ⊤)
    (v0 : EuclideanSpace ℝ (Fin m)) :
    ∃ vStar : EuclideanSpace ℝ (Fin m),
      IsKKTMultiplier f h A xStar vStar ∧ vStar - v0 ∈ LinearMap.range A.toEuclideanLin :=
  lemma_vstar_in_range hp
    (hasSlaterQualification_of_forall_ne_top hdom
      (isPrimalOpt_iff.mp (problemAssumption_iff.mp hp).2.2.2.2.2).1) v0

/-- Smooth strongly convex objective `x ↦ (1 / 2) ‖x‖²` on `EuclideanSpace ℝ (Fin 1)` for the
Slater qualification counterexample. -/
def errataSmoothObj (x : EuclideanSpace ℝ (Fin 1)) : ℝ := 1 / 2 * ‖x‖ ^ 2

theorem errataSmoothObj_def :
    errataSmoothObj = fun x : EuclideanSpace ℝ (Fin 1) ↦ 1 / 2 * ‖x‖ ^ 2 := by rfl

@[simp, grind =] theorem errataSmoothObj_apply (x : EuclideanSpace ℝ (Fin 1)) :
    errataSmoothObj x = 1 / 2 * ‖x‖ ^ 2 := by rfl

/-- Proper closed convex nonsmooth regularizer `x ↦ negSqrtRay (x 0)` on `EuclideanSpace ℝ (Fin 1)`
with infinite boundary slope at `0`. -/
def errataNonsmoothObj (x : EuclideanSpace ℝ (Fin 1)) : EReal :=
  TauCeti.negSqrtRay (x.ofLp 0)

theorem errataNonsmoothObj_def :
    errataNonsmoothObj = fun x : EuclideanSpace ℝ (Fin 1) ↦ TauCeti.negSqrtRay (x.ofLp 0) := by
  rfl

@[simp, grind =] theorem errataNonsmoothObj_apply (x : EuclideanSpace ℝ (Fin 1)) :
    errataNonsmoothObj x = TauCeti.negSqrtRay (x.ofLp 0) := by rfl

/-- Identity `1 × 1` constraint matrix forcing `x = 0` on the boundary of
`dom(errataNonsmoothObj)`. -/
def errataMatrix : Matrix (Fin 1) (Fin 1) ℝ := 1

theorem errataMatrix_def : errataMatrix = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl

private lemma hasGradientAt_errataSmoothObj (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt errataSmoothObj x x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
    convert (hasStrictFDerivAt_norm_sq x).hasFDerivAt using 1
    ext v
    simp
  have hmul : HasFDerivAt errataSmoothObj ((1 / 2 : ℝ) • ((2 : ℝ) • innerSL ℝ x)) x := by
    simpa [errataSmoothObj_def] using hsq.const_mul (1 / 2 : ℝ)
  convert hmul using 1
  ext y
  simp

/-- Without relative-interior Slater qualification, `ProblemAssumption` (even with `1`-strongly
convex, `1`-smooth `f`) does not guarantee the existence of a KKT multiplier `vStar`. -/
theorem not_exists_isKKTMultiplier_under_problemAssumption_alone :
    StrongConvexOn Set.univ 1 errataSmoothObj ∧
      ProblemAssumption errataSmoothObj 1 errataNonsmoothObj errataMatrix 0 0 ∧
      ¬ ∃ vStar : EuclideanSpace ℝ (Fin 1),
        IsKKTMultiplier errataSmoothObj errataNonsmoothObj errataMatrix 0 vStar := by
  have hdiff : Differentiable ℝ errataSmoothObj :=
    fun x ↦ (hasGradientAt_errataSmoothObj x).differentiableAt
  have hgrad : ∀ x, gradient errataSmoothObj x = x :=
    fun x ↦ (hasGradientAt_errataSmoothObj x).gradient
  have hsc : StrongConvexOn Set.univ 1 errataSmoothObj := by
    rw [strongConvexOn_univ_iff_gradient_mono hdiff]
    intro x y
    rw [hgrad x, hgrad y, one_mul, real_inner_self_eq_norm_sq]
  have hconv_f : ConvexOn ℝ Set.univ errataSmoothObj := by
    rw [← strongConvexOn_zero, strongConvexOn_univ_iff_gradient_mono hdiff]
    intro x y
    rw [hgrad x, hgrad y, zero_mul, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hsmooth : IsBetaSmooth 1 errataSmoothObj := by
    refine isBetaSmooth_iff.mpr ⟨zero_lt_one, hdiff, fun x y ↦ ?_⟩
    rw [hgrad x, hgrad y, one_mul]
  have hh_prop : TauCeti.IsProper errataNonsmoothObj := by
    refine TauCeti.isProper_iff.mpr ⟨fun x ↦ TauCeti.isProper_negSqrtRay.ne_bot (x.ofLp 0), 0, ?_⟩
    simp [errataNonsmoothObj_apply]
  have hh_lsc : LowerSemicontinuous errataNonsmoothObj := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) :=
      (EuclideanSpace.proj 0).continuous
    exact TauCeti.lowerSemicontinuous_negSqrtRay.comp hcont
  have hh_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin 1) × ℝ |
      errataNonsmoothObj p.1 ≤ (p.2 : EReal)} := by
    let projMap : EuclideanSpace ℝ (Fin 1) × ℝ →ₗ[ℝ] ℝ × ℝ :=
      (EuclideanSpace.proj 0).toLinearMap.prodMap LinearMap.id
    exact TauCeti.convex_epigraph_negSqrtRay.linear_preimage projMap
  have hopt : IsPrimalOpt errataSmoothObj errataNonsmoothObj errataMatrix 0 0 := by
    refine isPrimalOpt_iff.mpr ⟨map_zero _, by simp, by simp, fun x hx ↦ ?_⟩
    have hx0 : x = 0 := by simpa [errataMatrix_def] using hx
    rw [hx0]
  refine ⟨hsc, problemAssumption_iff.mpr ⟨hconv_f, hsmooth, hh_prop, hh_lsc, hh_conv, hopt⟩, ?_⟩
  rintro ⟨vStar, hkkt⟩
  have hmem := (TauCeti.mem_subdifferential_iff _).mp (isKKTMultiplier_iff.mp hkkt)
  set g : EuclideanSpace ℝ (Fin 1) := -errataMatrixᵀ.toEuclideanLin vStar
  set s : ℝ := max 1 (|g.ofLp 0| + 1)
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hs_ge1 : 1 ≤ s := le_max_left _ _
  have hs_gt : |g.ofLp 0| + 1 ≤ s := le_max_right _ _
  set r : ℝ := (2 * s)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (by positivity)
  have hr_le : r ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  set t : ℝ := r ^ 2
  have ht_pos : 0 < t := sq_pos_of_pos hr_pos
  let xt : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ t)
  have hsub := hmem.2.2 xt
  have hF0 : TauCeti.erealCompositeObj errataSmoothObj errataNonsmoothObj 0 = 0 := by
    simp [TauCeti.erealCompositeObj_def]
  have hnorm_xt : ‖xt‖ ^ 2 = t ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [xt, Real.norm_eq_abs, sq_abs]
  have hFxt : TauCeti.erealCompositeObj errataSmoothObj errataNonsmoothObj xt =
      ((1 / 2 * t ^ 2 - r : ℝ) : EReal) := by
    rw [TauCeti.erealCompositeObj_def, errataSmoothObj_apply, hnorm_xt, errataNonsmoothObj_apply]
    have hxt0 : xt.ofLp 0 = t := rfl
    rw [hxt0, TauCeti.negSqrtRay_of_nonneg ht_pos.le, Real.sqrt_sq hr_pos.le, ← EReal.coe_add]
    ring_nf
  have hinner_xt : (innerₗ (EuclideanSpace ℝ (Fin 1))) (xt - 0) g = t * g.ofLp 0 := by
    simp [innerₗ_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, xt, mul_comm]
  rw [hF0, zero_add, hFxt, hinner_xt, EReal.coe_le_coe_iff] at hsub
  have hmul : r * (1 - r * (1 / 2 * t - g.ofLp 0)) ≤ 0 := by
    have hexp : r * (1 - r * (1 / 2 * t - g.ofLp 0)) = r - 1 / 2 * t ^ 2 + t * g.ofLp 0 := by
      simp only [t]; ring
    linarith
  have h1_le : 1 ≤ r * (1 / 2 * t - g.ofLp 0) := by
    have hnonpos := nonpos_of_mul_nonpos_right hmul hr_pos
    linarith
  have ht_le : t ≤ 1 / 4 := by nlinarith
  have hbound : 1 / 2 * t - g.ofLp 0 < 2 * s := by
    have hneg_abs : -|g.ofLp 0| ≤ g.ofLp 0 := neg_abs_le _
    linarith
  have hprod_lt : r * (1 / 2 * t - g.ofLp 0) < 1 := by
    calc
      r * (1 / 2 * t - g.ofLp 0) < r * (2 * s) := mul_lt_mul_of_pos_left hbound hr_pos
      _ = 1 := inv_mul_cancel₀ (by positivity)
  linarith

end SlaterAndRangeMultipliers

end Papers.arxiv_2511_14069
