module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumitra Daptari, Koki Igarashi, Jumpei
   Nakamura, Ryotaro Tanaka, "On relationship among three types of Birkhoff-James
   orthogonality", arXiv:2511.15086, https://arxiv.org/abs/2511.15086. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.Calkin
public import PaperLib.Analysis.CStarAlgebra.Irreducible
public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import Papers.arxiv_2511_15086.Defs
public import TauCeti.Analysis.CStarAlgebra.Module.Self

import Papers.arxiv_2511_15086.UnitizedCompactsThm
import Papers.arxiv_2511_15086.CompactAndDichotomy
import Papers.arxiv_2511_15086.Prime
import Papers.arxiv_2511_15086.PureStateDichotomy
import PaperLib.Analysis.CStarAlgebra.Excision
import PaperLib.Analysis.CStarAlgebra.Prime
import Mathlib.Analysis.CStarAlgebra.Unitization
import Mathlib.RingTheory.TwoSidedIdeal.Kernel
import TauCeti.Topology.Algebra.Ring.TwoSidedIdeal

/-!
# Corollary 4.3 and Section 4 $C^*$-Algebra Structural Implications (`arXiv:2511.15086`)

Formalization of Theorem 4.2 on the canonical carrier
`Unitization ℂ (ContinuousLinearMap.compactTwoSidedIdeal ℂ H)`, Corollary 4.3,
the Section 4 structural implications (`elementary → simple → primitive → prime`),
and Open Problems 4.4–4.5 from Daptari, Igarashi, Nakamura, and Tanaka (`arXiv:2511.15086`).
-/

open Filter Set Topology Unitization
open scoped ComplexOrder CStarAlgebra InnerProductSpace

public section

namespace Papers.arxiv_2511_15086

section Section4Implications

open scoped CompactIdealCarrier

universe u

/-- Right multiplication action of `(Unitization ℂ (compactTwoSidedIdeal ℂ H))ᵐᵒᵖ` on itself. -/
@[nolint defsWithUnderscore]
noncomputable scoped instance instSMulMulOppositeUnitizedCompactIdeal
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    SMul (Unitization ℂ (ContinuousLinearMap.compactTwoSidedIdeal ℂ H))ᵐᵒᵖ
      (Unitization ℂ (ContinuousLinearMap.compactTwoSidedIdeal ℂ H)) :=
  ⟨fun y x ↦ x * y.unop⟩

private noncomputable def unitizationCompactIdealCarrierEquiv
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    Unitization ℂ (CompactIdealCarrier H) ≃⋆ₐ[ℂ]
      Unitization ℂ (ContinuousLinearMap.compactTwoSidedIdeal ℂ H) :=
  let f := (compactIdealCarrierEquiv (H := H)).toNonUnitalStarAlgHom
  let g := (compactIdealCarrierEquiv (H := H)).symm.toNonUnitalStarAlgHom
  { Unitization.starMap f with
    invFun := Unitization.starMap g
    map_smul' := fun c x ↦ map_smul (Unitization.starMap f) c x
    left_inv := fun x ↦ by
      have hcomp : g.comp f = NonUnitalStarAlgHom.id ℂ (CompactIdealCarrier H) := by ext; rfl
      have hmap : (Unitization.starMap g).comp (Unitization.starMap f) =
          StarAlgHom.id ℂ (Unitization ℂ (CompactIdealCarrier H)) := by
        rw [← Unitization.starMap_comp, hcomp, Unitization.starMap_id]
      exact DFunLike.congr_fun hmap x
    right_inv := fun y ↦ by
      have hcomp : f.comp g =
          NonUnitalStarAlgHom.id ℂ (ContinuousLinearMap.compactTwoSidedIdeal ℂ H) := by ext; rfl
      have hmap : (Unitization.starMap f).comp (Unitization.starMap g) =
          StarAlgHom.id ℂ (Unitization ℂ (ContinuousLinearMap.compactTwoSidedIdeal ℂ H)) := by
        rw [← Unitization.starMap_comp, hcomp, Unitization.starMap_id]
      exact DFunLike.congr_fun hmap y }

private theorem bjEquivQuasiStrong_of_cstarStarAlgEquiv
    {C₁ C₂ : Type*} [NonUnitalCStarAlgebra C₁] [PartialOrder C₁] [StarOrderedRing C₁]
    [NonUnitalCStarAlgebra C₂] [PartialOrder C₂] [StarOrderedRing C₂]
    (e : C₁ ≃⋆ₐ[ℂ] C₂) (h : BJEquivQuasiStrong C₁ C₁) :
    BJEquivQuasiStrong C₂ C₂ :=
  bjEquivQuasiStrong_of_starAlgEquiv e
    (fun x ↦ le_antisymm (NonUnitalStarAlgHom.norm_apply_le e.toNonUnitalStarAlgHom x)
      (by simpa [e.symm_apply_apply] using
        NonUnitalStarAlgHom.norm_apply_le e.symm.toNonUnitalStarAlgHom (e x)))
    (fun x ↦ ⟨fun hx ↦ by
      obtain ⟨s, hs⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
      have h1 := congrArg e.symm hs; rw [e.symm_apply_apply, map_mul, map_star] at h1
      rw [h1]; exact star_mul_self_nonneg _, fun hx ↦ by
      obtain ⟨s, hs⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
      rw [hs, map_mul, map_star]; exact star_mul_self_nonneg _⟩)
    h

private lemma not_bjEquivQuasiStrong_unitization_compactIdealCarrier_of_separable
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hH : ¬ FiniteDimensional ℂ H) :
    ¬ BJEquivQuasiStrong (Unitization ℂ (CompactIdealCarrier H))
      (Unitization ℂ (CompactIdealCarrier H)) := by
  intro hBJ
  have hfst_le (x : Unitization ℂ (CompactIdealCarrier H)) :
      ‖x.fst‖ ≤ ‖unitizationCompactHom x‖ := by
    by_contra! hlt
    have hc0 : x.fst ≠ 0 := by
      intro hc; rw [hc, norm_zero] at hlt; exact not_lt_of_ge (norm_nonneg _) hlt
    let S : H →L[ℂ] H := x.fst⁻¹ • unitizationCompactHom x
    have hS_norm : ‖S‖ < 1 := by
      dsimp [S]; rw [norm_smul, norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.mpr hc0), mul_one]
      exact hlt
    have h1S_mem : (1 : H →L[ℂ] H) - S ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ H := by
      have heq : (1 : H →L[ℂ] H) - S = (-x.fst⁻¹) • x.snd.toCLM := by
        dsimp [S]; rw [smul_add, smul_smul, inv_mul_cancel₀ hc0, one_smul, neg_smul]; abel
      rw [heq]
      exact (ContinuousLinearMap.compactTwoSidedIdeal ℂ H).smul_mem_of_isClosed _ x.snd.mem_ideal
    obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one hS_norm
    have hone_mem : (1 : H →L[ℂ] H) ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ H := by
      rw [show (1 : H →L[ℂ] H) = ((1 : H →L[ℂ] H) - S) * (u⁻¹ : (H →L[ℂ] H)ˣ) by
        rw [← hu, Units.mul_inv]]
      exact (ContinuousLinearMap.compactTwoSidedIdeal ℂ H).mul_mem_right _ _ h1S_mem
    exact hH (ContinuousLinearMap.one_mem_compactTwoSidedIdeal_iff.mp hone_mem)
  have hsnd_le (x : Unitization ℂ (CompactIdealCarrier H)) :
      ‖x.snd‖ ≤ 2 * ‖unitizationCompactHom x‖ := by
    have heq : x.snd.toCLM = unitizationCompactHom x - x.fst • (1 : H →L[ℂ] H) := by
      rw [unitizationCompactHom_apply]; abel
    have h1_op : ‖(1 : H →L[ℂ] H)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by
        rw [one_apply_eq_self, one_mul]
    calc ‖x.snd‖ = ‖x.snd.toCLM‖ := rfl
      _ ≤ ‖unitizationCompactHom x‖ + ‖x.fst • (1 : H →L[ℂ] H)‖ := by
            rw [heq]; exact norm_sub_le _ _
      _ ≤ ‖unitizationCompactHom x‖ + ‖x.fst‖ := by
            rw [norm_smul]
            exact add_le_add_right (mul_le_of_le_one_right (norm_nonneg x.fst) h1_op) _
      _ ≤ ‖unitizationCompactHom x‖ + ‖unitizationCompactHom x‖ := add_le_add_right (hfst_le x) _
      _ = 2 * ‖unitizationCompactHom x‖ := by ring
  have hrange_closed : IsClosed (Set.range (unitizationCompactHom (H := H))) := by
    refine IsSeqClosed.isClosed fun u T hu hT ↦ ?_
    choose x hx using hu
    have hcauchy := (show Tendsto (fun n ↦ unitizationCompactHom (x n)) atTop (𝓝 T) by
      simpa [hx] using hT).cauchySeq
    have hcauchy_fst : CauchySeq (fun n ↦ (x n).fst) := by
      rw [Metric.cauchySeq_iff] at hcauchy ⊢
      intro ε hε; obtain ⟨N, hN⟩ := hcauchy ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
      calc ‖(x m).fst - (x n).fst‖ = ‖(x m - x n).fst‖ := rfl
        _ ≤ ‖unitizationCompactHom (x m - x n)‖ := hfst_le (x m - x n)
        _ = ‖unitizationCompactHom (x m) - unitizationCompactHom (x n)‖ := by rw [map_sub]
        _ < ε := by simpa [dist_eq_norm] using hN m hm n hn
    have hcauchy_snd : CauchySeq (fun n ↦ (x n).snd) := by
      rw [Metric.cauchySeq_iff] at hcauchy ⊢
      intro ε hε; obtain ⟨N, hN⟩ := hcauchy (ε / 2) (half_pos hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
      calc ‖(x m).snd - (x n).snd‖ = ‖(x m - x n).snd‖ := rfl
        _ ≤ 2 * ‖unitizationCompactHom (x m - x n)‖ := hsnd_le (x m - x n)
        _ = 2 * ‖unitizationCompactHom (x m) - unitizationCompactHom (x n)‖ := by rw [map_sub]
        _ < 2 * (ε / 2) := mul_lt_mul_of_pos_left
            (by simpa [dist_eq_norm] using hN m hm n hn) two_pos
        _ = ε := mul_div_cancel₀ ε two_ne_zero
    obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcauchy_fst
    obtain ⟨K, hK⟩ := cauchySeq_tendsto_of_complete hcauchy_snd
    let x₀ : Unitization ℂ (CompactIdealCarrier H) :=
      Unitization.inl c + (K : Unitization ℂ (CompactIdealCarrier H))
    have hx₀ : Tendsto (fun n ↦ unitizationCompactHom (x n)) atTop
        (𝓝 (unitizationCompactHom x₀)) := by
      have h1 : Tendsto (fun n ↦ (x n).fst • (1 : H →L[ℂ] H) + (x n).snd.toCLM) atTop
          (𝓝 (c • (1 : H →L[ℂ] H) + K.toCLM)) := by
        have hK' : Tendsto (fun n ↦ (x n).snd.toCLM) atTop (𝓝 K.toCLM) :=
          (show Continuous (CompactIdealCarrier.toCLM (H := H)) from
            Isometry.continuous (fun _ _ ↦ rfl)).tendsto K |>.comp hK
        exact (hc.smul tendsto_const_nhds).add hK'
      simpa [unitizationCompactHom_apply, x₀] using h1
    exact ⟨x₀, tendsto_nhds_unique hx₀ (by simpa [hx] using hT)⟩
  let A : StarSubalgebra ℂ (H →L[ℂ] H) :=
    { carrier := Set.range (unitizationCompactHom (H := H))
      mul_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x * y, map_mul _ x y⟩
      one_mem' := ⟨1, map_one _⟩
      add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, map_add _ x y⟩
      zero_mem' := ⟨0, map_zero _⟩
      algebraMap_mem' := fun c ↦ ⟨algebraMap ℂ _ c, unitizationCompactHom.commutes c⟩
      star_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨star x, map_star _ x⟩ }
  have : IsClosed (A : Set (H →L[ℂ] H)) := hrange_closed
  let e : Unitization ℂ (CompactIdealCarrier H) ≃⋆ₐ[ℂ] A :=
    { Equiv.ofInjective (unitizationCompactHom (H := H)) (injective_unitizationCompactHom hH) with
      map_mul' := fun x y ↦ Subtype.ext (map_mul unitizationCompactHom x y)
      map_add' := fun x y ↦ Subtype.ext (map_add unitizationCompactHom x y)
      map_smul' := fun c x ↦ Subtype.ext (map_smul unitizationCompactHom c x)
      map_star' := fun x ↦ Subtype.ext (map_star unitizationCompactHom x) }
  have hKA : (ContinuousLinearMap.compactTwoSidedIdeal ℂ H : Set (H →L[ℂ] H)) ⊆ A := fun T hT ↦
    ⟨((⟨T, hT⟩ : CompactIdealCarrier H) : Unitization ℂ (CompactIdealCarrier H)),
      by simp [unitizationCompactHom_apply]⟩
  have h_eq := (bjEquivQuasiStrong_iff_eq_compactOperators H hH A.toNonUnitalStarSubalgebra hKA).mp
    (bjEquivQuasiStrong_of_cstarStarAlgEquiv e hBJ)
  have h1_mem : (1 : H →L[ℂ] H) ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ H := by
    rw [← SetLike.mem_coe, ← h_eq]; exact A.one_mem
  exact hH (ContinuousLinearMap.one_mem_compactTwoSidedIdeal_iff.mp h1_mem)

private noncomputable def unitizationCompactTwoSidedIdealRep
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    Unitization ℂ (ContinuousLinearMap.compactTwoSidedIdeal ℂ H) →⋆ₙₐ[ℂ] (H →L[ℂ] H) :=
  (unitizationCompactHom (H := H)).toNonUnitalStarAlgHom.comp
    (unitizationCompactIdealCarrierEquiv (H := H)).symm.toNonUnitalStarAlgHom

private lemma unitizationCompactTwoSidedIdealRep_one
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    unitizationCompactTwoSidedIdealRep (H := H) 1 = 1 := by
  let esym := (unitizationCompactIdealCarrierEquiv (H := H)).symm
  change unitizationCompactHom (esym 1) = 1
  rw [map_one, map_one]

private lemma unitizationCompactTwoSidedIdealRep_inr
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (K : ContinuousLinearMap.compactTwoSidedIdeal ℂ H) :
    unitizationCompactTwoSidedIdealRep (H := H) (Unitization.inr (R := ℂ) K) = K.1 := by
  have hsymm :
      (unitizationCompactIdealCarrierEquiv (H := H)).symm (Unitization.inr (R := ℂ) K) =
        Unitization.inr (R := ℂ) (⟨K.1, K.2⟩ : CompactIdealCarrier H) := by
    rw [StarAlgEquiv.symm_apply_eq]
    exact (Unitization.starMap_inr
      (compactIdealCarrierEquiv (H := H)).toNonUnitalStarAlgHom
      (⟨K.1, K.2⟩ : CompactIdealCarrier H)).symm
  change unitizationCompactHom
    ((unitizationCompactIdealCarrierEquiv (H := H)).symm (Unitization.inr (R := ℂ) K)) = K.1
  rw [hsymm, unitizationCompactHom_apply]
  simp

private noncomputable def unitizationCompactTwoSidedIdealFaithfulIrredRep
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hH : ¬ FiniteDimensional ℂ H) :
    { π : Unitization ℂ (ContinuousLinearMap.compactTwoSidedIdeal ℂ H) →⋆ₙₐ[ℂ] (H →L[ℂ] H) //
      π.IsIrreducible ∧ Function.Injective π } := by
  have : Nontrivial H := by
    by_contra htriv; rw [not_nontrivial_iff_subsingleton] at htriv; exact hH inferInstance
  let esym := (unitizationCompactIdealCarrierEquiv (H := H)).symm
  let π := unitizationCompactTwoSidedIdealRep (H := H)
  refine ⟨π, ⟨?_, fun W _ hW ↦ ?_⟩,
    (injective_unitizationCompactHom hH).comp esym.injective⟩
  · intro h0
    have h1 : (1 : H →L[ℂ] H) = 0 := by
      have h := DFunLike.congr_fun h0 1
      change unitizationCompactHom (esym 1) = 0 at h
      rw [map_one, map_one] at h; exact h
    exact one_ne_zero h1
  · by_cases hbot : W = ⊥
    · exact Or.inl hbot
    · right; rw [eq_top_iff]; intro y _
      have hne : ∃ x ∈ W, x ≠ 0 := by
        by_contra! hall; apply hbot; rw [eq_bot_iff]
        exact fun x hx ↦ (Submodule.mem_bot ℂ).mpr (hall x hx)
      obtain ⟨x, hxW, hx0⟩ := hne
      let K : ContinuousLinearMap.compactTwoSidedIdeal ℂ H :=
        ⟨InnerProductSpace.rankOne ℂ y x, ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mpr (by
          have hfac : (InnerProductSpace.rankOne ℂ y x).toLinearMap =
              (LinearMap.toSpanSingleton ℂ H y) ∘ₗ (innerSL ℂ x).toLinearMap := by
            ext w; simp [InnerProductSpace.rankOne_apply]
          exact LinearMap.HasFiniteRange.isCompactOperator
            (hfac ▸ LinearMap.HasFiniteRange.of_finite_dom.comp_right _))⟩
      have hmem : π (K : Unitization ℂ (ContinuousLinearMap.compactTwoSidedIdeal ℂ H)) x ∈ W :=
        hW _ x hxW
      have happ : π (K : Unitization ℂ (ContinuousLinearMap.compactTwoSidedIdeal ℂ H)) x =
          ⟪x, x⟫_ℂ • y := by
        change unitizationCompactHom
          (Unitization.starMap (compactIdealCarrierEquiv (H := H)).symm.toNonUnitalStarAlgHom
            (Unitization.inr K)) x = _
        rw [Unitization.starMap_inr, unitizationCompactHom_apply]
        change (0 : ℂ) • (1 : H →L[ℂ] H) x + K.1 x = ⟪x, x⟫_ℂ • y
        simp [K, InnerProductSpace.rankOne_apply]
      rw [happ] at hmem
      have hsmul : (⟪x, x⟫_ℂ)⁻¹ • (⟪x, x⟫_ℂ • y) ∈ W := W.smul_mem _ hmem
      rwa [smul_smul, inv_mul_cancel₀ (inner_self_ne_zero.mpr hx0), one_smul] at hsmul

/-- **Theorem 4.2**: Let $\mathcal{H}$ be a nonseparable infinite-dimensional
complex Hilbert space. Then quasi-strong Birkhoff–James orthogonality $\perp_{BJ}^q$ and ordinary
Birkhoff–James orthogonality $\perp_{BJ}$ are equivalent on the minimal unitization
$\mathcal{K}(\mathcal{H})^\sim$. -/
theorem bjEquivQuasiStrong_unitization_compactOperators_of_not_separable
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hsep : ¬ TopologicalSpace.SeparableSpace H) (hH : ¬ FiniteDimensional ℂ H) :
    BJEquivQuasiStrong (Unitization ℂ (ContinuousLinearMap.compactTwoSidedIdeal ℂ H))
      (Unitization ℂ (ContinuousLinearMap.compactTwoSidedIdeal ℂ H)) :=
  bjEquivQuasiStrong_of_cstarStarAlgEquiv (unitizationCompactIdealCarrierEquiv (H := H))
    (bjEquivQuasiStrong_unitization_compactIdealCarrier_of_not_separable hsep hH)

/-- **Corollary 4.3**: Let $\mathcal{H}$ be an infinite-dimensional
complex Hilbert space. Then quasi-strong and ordinary Birkhoff–James orthogonality are
equivalent on $\mathcal{K}(\mathcal{H})^\sim$ if and only if $\mathcal{H}$ is nonseparable. -/
theorem bjEquivQuasiStrong_unitization_compactOperators_iff_not_separable
    (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hH : ¬ FiniteDimensional ℂ H) :
    BJEquivQuasiStrong (Unitization ℂ (ContinuousLinearMap.compactTwoSidedIdeal ℂ H))
        (Unitization ℂ (ContinuousLinearMap.compactTwoSidedIdeal ℂ H)) ↔
      ¬ TopologicalSpace.SeparableSpace H := by
  refine ⟨fun hBJ0 hsep ↦ ?_,
    fun hnotsep ↦ bjEquivQuasiStrong_unitization_compactOperators_of_not_separable hnotsep hH⟩
  have : TopologicalSpace.SeparableSpace H := hsep
  exact not_bjEquivQuasiStrong_unitization_compactIdealCarrier_of_separable hH
    (bjEquivQuasiStrong_of_cstarStarAlgEquiv
      (unitizationCompactIdealCarrierEquiv (H := H)).symm hBJ0)

/-- A complex $C^*$-algebra `A` is **elementary** if it is $*$-isomorphic to
$\mathcal{K}(\mathcal{H})$ for some nonzero complex Hilbert space $\mathcal{H}$. -/
@[expose, nolint defsWithUnderscore]
def IsElementaryCStarAlgebra (A : Type u) [NonUnitalCStarAlgebra A] : Prop :=
  ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (_ : Nontrivial H),
    Nonempty (A ≃⋆ₐ[ℂ] ContinuousLinearMap.compactTwoSidedIdeal ℂ H)

/-- A complex $C^*$-algebra `A` is **simple** if it is nontrivial and has no nontrivial closed
two-sided ideals. -/
@[expose, nolint defsWithUnderscore]
def IsSimpleCStarAlgebra (A : Type*) [NonUnitalCStarAlgebra A] : Prop :=
  Nontrivial A ∧ ∀ I : TwoSidedIdeal A, IsClosed (I : Set A) → I = ⊥ ∨ I = ⊤

/-- A complex $C^*$-algebra `A` is **primitive** if it admits a faithful irreducible
$*$-representation on a complex Hilbert space. -/
@[expose, nolint defsWithUnderscore]
def IsPrimitiveCStarAlgebra (A : Type u) [NonUnitalCStarAlgebra A] : Prop :=
  ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)), π.IsIrreducible ∧ Function.Injective π

/-- Every elementary $C^*$-algebra is simple. -/
theorem isElementaryCStarAlgebra_imp_isSimpleCStarAlgebra {A : Type u} [NonUnitalCStarAlgebra A]
    (helem : IsElementaryCStarAlgebra A) : IsSimpleCStarAlgebra A := by
  rcases helem with ⟨H, _, _, _, hHnt, ⟨e⟩⟩
  have hnt : Nontrivial A := by
    have : Nontrivial H := hHnt
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have hfac : ((InnerProductSpace.rankOne ℂ v v : H →L[ℂ] H) : H →ₗ[ℂ] H) =
        (LinearMap.toSpanSingleton ℂ H v) ∘ₗ (innerSL ℂ v).toLinearMap := by
      ext w; simp [InnerProductSpace.rankOne_apply]
    let T₀ : ContinuousLinearMap.compactTwoSidedIdeal ℂ H :=
      ⟨InnerProductSpace.rankOne ℂ v v, ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mpr
        (LinearMap.HasFiniteRange.isCompactOperator
          (hfac ▸ LinearMap.HasFiniteRange.of_finite_dom.comp_right _))⟩
    refine ⟨⟨e.symm T₀, 0, fun h0 ↦ ?_⟩⟩
    have hT₀ : T₀ = 0 := e.symm.injective (h0.trans (map_zero e.symm).symm)
    have h1 := DFunLike.congr_fun (congrArg Subtype.val hT₀) v
    simp [T₀, InnerProductSpace.rankOne_apply, hv] at h1
  refine ⟨hnt, fun I hI ↦ ?_⟩
  let f : A →⋆ₙₐ[ℂ] ContinuousLinearMap.compactTwoSidedIdeal ℂ H :=
    e.toNonUnitalStarAlgHom
  let g : ContinuousLinearMap.compactTwoSidedIdeal ℂ H →⋆ₙₐ[ℂ] A :=
    e.symm.toNonUnitalStarAlgHom
  have hg_cont : Continuous g :=
    AddMonoidHomClass.continuous_of_bound g 1 fun b ↦
      (NonUnitalStarAlgHom.norm_apply_le g b).trans_eq (one_mul _).symm
  let S : Set (H →L[ℂ] H) := {T | ∃ a ∈ I, (e a).1 = T}
  have hS_closed : IsClosed S := by
    have hS_eq : S = Subtype.val '' (g ⁻¹' (I : Set A)) := by
      ext T; constructor
      · rintro ⟨a, haI, rfl⟩
        refine ⟨e a, ?_, rfl⟩
        have he : g (e a) = a := e.symm_apply_apply a
        change g (e a) ∈ I; rw [he]; exact haI
      · rintro ⟨K, hKI, rfl⟩
        exact ⟨g K, hKI, congrArg Subtype.val (e.apply_symm_apply K)⟩
    rw [hS_eq]
    exact
      ContinuousLinearMap.instIsClosedCompactTwoSidedIdeal.isClosedEmbedding_subtypeVal.isClosedMap
        _ (hI.preimage hg_cont)
  have hS_zero : (0 : H →L[ℂ] H) ∈ S :=
    ⟨0, I.zero_mem, by
      have h0 : f 0 = 0 := map_zero f
      change (f 0).1 = 0; rw [h0]; rfl⟩
  have hS_add : ∀ {a b : H →L[ℂ] H}, a ∈ S → b ∈ S → a + b ∈ S := by
    rintro _ _ ⟨x, hxI, rfl⟩ ⟨y, hyI, rfl⟩
    refine ⟨x + y, I.add_mem hxI hyI, ?_⟩
    have hadd : f (x + y) = f x + f y := map_add f x y
    change (f (x + y)).1 = (f x).1 + (f y).1; rw [hadd]; rfl
  have hS_neg : ∀ {a : H →L[ℂ] H}, a ∈ S → -a ∈ S := by
    rintro _ ⟨x, hxI, rfl⟩
    refine ⟨-x, I.neg_mem hxI, ?_⟩
    have hneg : f (-x) = -f x := map_neg f x
    change (f (-x)).1 = -(f x).1; rw [hneg]; rfl
  have : StarOrderedRing (ContinuousLinearMap.compactTwoSidedIdeal ℂ H) :=
    instStarOrderedRingIdeal (ContinuousLinearMap.compactTwoSidedIdeal ℂ H)
  have hS_mul_left : ∀ (B : H →L[ℂ] H) {T : H →L[ℂ] H}, T ∈ S → B * T ∈ S := by
    rintro B _ ⟨x, hxI, rfl⟩
    have hcont : Continuous (fun y : ContinuousLinearMap.compactTwoSidedIdeal ℂ H ↦ B * y.1) :=
      continuous_const.mul continuous_subtype_val
    have hlim : Tendsto (fun u : ContinuousLinearMap.compactTwoSidedIdeal ℂ H ↦ B * (u * e x).1)
        (CStarAlgebra.approximateUnit (ContinuousLinearMap.compactTwoSidedIdeal ℂ H))
        (𝓝 (B * (e x).1)) :=
      hcont.continuousAt.tendsto.comp
        ((CStarAlgebra.increasingApproximateUnit
          (A := ContinuousLinearMap.compactTwoSidedIdeal ℂ H)).tendsto_mul_right (e x))
    refine hS_closed.mem_of_tendsto hlim (Filter.Eventually.of_forall fun u ↦ ?_)
    have hBu : B * u.1 ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ H :=
      (ContinuousLinearMap.compactTwoSidedIdeal ℂ H).mul_mem_left B u.1 u.2
    let KBu : ContinuousLinearMap.compactTwoSidedIdeal ℂ H := ⟨B * u.1, hBu⟩
    refine ⟨g KBu * x, I.mul_mem_left _ _ hxI, ?_⟩
    have hmul : f (g KBu * x) = f (g KBu) * f x := map_mul f _ _
    have happly : f (g KBu) = KBu := e.right_inv KBu
    change (f (g KBu * x)).1 = B * (u * e x).1
    rw [hmul, happly]; rfl
  have hS_mul_right : ∀ {T : H →L[ℂ] H} (B : H →L[ℂ] H), T ∈ S → T * B ∈ S := by
    rintro _ B ⟨x, hxI, rfl⟩
    let ex : ContinuousLinearMap.compactTwoSidedIdeal ℂ H := e x
    have hcont : Continuous (fun y : ContinuousLinearMap.compactTwoSidedIdeal ℂ H ↦ y.1 * B) :=
      continuous_subtype_val.mul continuous_const
    have hlim : Tendsto (fun u : ContinuousLinearMap.compactTwoSidedIdeal ℂ H ↦ (ex * u).1 * B)
        (CStarAlgebra.approximateUnit (ContinuousLinearMap.compactTwoSidedIdeal ℂ H))
        (𝓝 (ex.1 * B)) :=
      hcont.continuousAt.tendsto.comp
        ((CStarAlgebra.increasingApproximateUnit
          (A := ContinuousLinearMap.compactTwoSidedIdeal ℂ H)).tendsto_mul_left ex)
    refine hS_closed.mem_of_tendsto hlim (Filter.Eventually.of_forall fun u ↦ ?_)
    have huB : u.1 * B ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ H :=
      (ContinuousLinearMap.compactTwoSidedIdeal ℂ H).mul_mem_right u.1 B u.2
    let KuB : ContinuousLinearMap.compactTwoSidedIdeal ℂ H := ⟨u.1 * B, huB⟩
    refine ⟨x * g KuB, I.mul_mem_right _ _ hxI, ?_⟩
    have hmul : f (x * g KuB) = f x * f (g KuB) := map_mul f _ _
    have happly : f (g KuB) = KuB := e.right_inv KuB
    change (f (x * g KuB)).1 = (ex * u).1 * B
    rw [hmul, happly]; rfl
  let J₀ : TwoSidedIdeal (H →L[ℂ] H) :=
    TwoSidedIdeal.mk' S hS_zero hS_add hS_neg (fun h ↦ hS_mul_left _ h) (fun h ↦ hS_mul_right _ h)
  have hmemJ₀ (T : H →L[ℂ] H) : T ∈ J₀ ↔ T ∈ S := by
    change T - 0 ∈ S ↔ T ∈ S; rw [sub_zero]
  have : IsClosed (J₀ : Set (H →L[ℂ] H)) := by
    have hJ₀_eq : (J₀ : Set (H →L[ℂ] H)) = S := Set.ext hmemJ₀
    rw [hJ₀_eq]; exact hS_closed
  by_cases hJ₀ : J₀ = ⊥
  · left; ext x
    have hmem_bot : x ∈ (⊥ : TwoSidedIdeal A) ↔ x = 0 := TwoSidedIdeal.mem_bot A
    rw [hmem_bot]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ I.zero_mem⟩
    have hxJ₀ : (e x).1 ∈ J₀ := (hmemJ₀ _).mpr ⟨x, hx, rfl⟩
    rw [hJ₀, TwoSidedIdeal.mem_bot] at hxJ₀
    have hex0 : e x = 0 := Subtype.ext hxJ₀
    calc x = g (e x) := (e.left_inv x).symm
      _ = g 0 := congrArg g hex0
      _ = 0 := map_zero g
  · right
    have hle : ContinuousLinearMap.compactTwoSidedIdeal ℂ H ≤ J₀ :=
      ContinuousLinearMap.compactTwoSidedIdeal_le_of_ne_bot hJ₀
    ext x
    have hmem_top : x ∈ (⊤ : TwoSidedIdeal A) := TwoSidedIdeal.mem_top A
    refine ⟨fun _ ↦ hmem_top, fun _ ↦ ?_⟩
    obtain ⟨y, hyI, hyx⟩ := (hmemJ₀ _).mp (hle (e x).2)
    have hyx' : y = x := by
      calc y = g (e y) := (e.left_inv y).symm
        _ = g (e x) := congrArg g (Subtype.ext hyx)
        _ = x := e.left_inv x
    rwa [← hyx']

/-- Every simple $C^*$-algebra is primitive. -/
theorem isSimpleCStarAlgebra_imp_isPrimitiveCStarAlgebra {A : Type u}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (hsimp : IsSimpleCStarAlgebra A) : IsPrimitiveCStarAlgebra A := by
  have : Nontrivial A := hsimp.1
  obtain ⟨ρ, hρ⟩ := extremePoints_stateSpace_nonempty (A := A)
  set ω := CStarAlgebra.unitizationGNS hρ.1
  let π : A →⋆ₙₐ[ℂ] (ω.GNS →L[ℂ] ω.GNS) :=
    ω.gnsStarAlgHom.toNonUnitalStarAlgHom.comp (Unitization.inrNonUnitalStarAlgHom ℂ A)
  have hirr : π.IsIrreducible := CStarAlgebra.isIrreducible_gnsStarAlgHom_comp_inr hρ
  let kerI : TwoSidedIdeal A := TwoSidedIdeal.ker π
  have hπ_cont : Continuous π :=
    AddMonoidHomClass.continuous_of_bound π 1 fun a ↦ by
      simpa using NonUnitalStarAlgHom.norm_apply_le π a
  have hker_closed : IsClosed (kerI : Set A) := TwoSidedIdeal.isClosed_ker hπ_cont
  have hker_ne_top : kerI ≠ ⊤ := by
    intro htop; apply hirr.1; ext a v
    have ha : a ∈ kerI := by rw [htop]; exact TwoSidedIdeal.mem_top A
    change (π a) v = (0 : ω.GNS →L[ℂ] ω.GNS) v
    rw [(TwoSidedIdeal.mem_ker (f := π)).mp ha, zero_apply]
  have hker_bot : kerI = ⊥ := (hsimp.2 kerI hker_closed).resolve_right hker_ne_top
  refine ⟨ω.GNS, inferInstance, inferInstance, inferInstance, π, hirr, ?_⟩
  exact (TwoSidedIdeal.ker_eq_bot (f := π)).mp hker_bot

/-- Every primitive $C^*$-algebra is prime (Blackadar, *Operator Algebras*, II.5.4.6). -/
theorem isPrimitiveCStarAlgebra_imp_isPrimeRing {A : Type u} [NonUnitalCStarAlgebra A]
    (hprim : IsPrimitiveCStarAlgebra A) : IsPrimeRing A := by
  rcases hprim with ⟨H, _, _, _, π, hirr, hinj⟩
  rw [isPrimeRing_iff_isPrime_bot, TwoSidedIdeal.isPrime_iff]
  refine ⟨fun htop ↦ ?_, fun {I J} hIJ ↦ ?_⟩
  · apply hirr.1; ext a v
    have ha : a ∈ (⊥ : TwoSidedIdeal A) := by rw [htop]; exact TwoSidedIdeal.mem_top A
    have ha0 : a = 0 := (TwoSidedIdeal.mem_bot A).mp ha
    change (π a) v = (0 : H →L[ℂ] H) v
    rw [ha0, map_zero, zero_apply]
  · by_cases hJ : J ≤ ⊥
    · exact Or.inr hJ
    · left; rw [le_bot_iff]; ext a
      simp only [TwoSidedIdeal.mem_bot]
      refine ⟨fun ha ↦ ?_, fun ha0 ↦ ha0 ▸ I.zero_mem⟩
      have hb_ex : ∃ b ∈ J, b ≠ 0 := by
        by_contra! hall; apply hJ; intro x hx; exact (TwoSidedIdeal.mem_bot A).mpr (hall x hx)
      obtain ⟨b, hbJ, hb⟩ := hb_ex
      have hab : ∀ c : A, a * c * b = 0 := fun c ↦
        (TwoSidedIdeal.mem_bot A).mp (hIJ (TwoSidedIdeal.mul_mem_mul (I.mul_mem_right _ _ ha) hbJ))
      let W₀ : Submodule ℂ H :=
        Submodule.span ℂ (Set.range fun p : A × H ↦ π (p.1 * b) p.2)
      let W : Submodule ℂ H := W₀.topologicalClosure
      have hW_closed : IsClosed (W : Set H) := W₀.isClosed_topologicalClosure
      have hW_inv : π.IsInvariantSubspace W := by
        intro x v hv
        have hpre : W ≤ W.comap (π x).toLinearMap := by
          refine W₀.topologicalClosure_minimal (Submodule.span_le.mpr ?_)
            (hW_closed.preimage (π x).continuous)
          rintro _ ⟨⟨c, ξ⟩, rfl⟩
          rw [SetLike.mem_coe, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
            ← mul_apply_eq_comp, ← map_mul, ← mul_assoc]
          exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨x * c, ξ⟩, rfl⟩)
        exact hpre hv
      have hW_ne_bot : W ≠ ⊥ := by
        intro hbot; apply hb; apply hinj; rw [map_zero]; ext ξ
        have hb3_zero : b * star b * b = 0 := by
          apply hinj; rw [map_zero]; ext η
          have hmem : π ((b * star b) * b) η ∈ W :=
            Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨b * star b, η⟩, rfl⟩)
          rw [hbot, Submodule.mem_bot] at hmem; exact hmem
        have hbb_zero : star b * b = 0 := by
          have hsq : ‖star b * b‖ ^ 2 = 0 := by
            have h1 : star (b * star b * b) * (b * star b * b) =
                (star b * b) * (star b * b) * (star b * b) := by
              rw [star_mul, star_mul, star_star]; noncomm_ring
            have hnorm3 : ‖(star b * b) * (star b * b) * (star b * b)‖ = 0 := by
              rw [← h1, hb3_zero, star_zero, mul_zero, norm_zero]
            have hnorm3' : ‖star b * (b * (star b * (b * (star b * b))))‖ = 0 := by
              simpa only [mul_assoc] using hnorm3
            have hnorm4 : ‖(star b * b * (star b * b)) * (star b * b * (star b * b))‖ = 0 := by
              simp only [mul_assoc]
              rw [norm_eq_zero.mp hnorm3', mul_zero, mul_zero, norm_zero]
            have hsa : IsSelfAdjoint (star b * b) := by
              rw [IsSelfAdjoint, star_mul, star_star]
            have hsa2 : IsSelfAdjoint (star b * b * (star b * b)) := by
              rw [IsSelfAdjoint, star_mul, hsa.star_eq]
            have hnorm4' :
                ‖star (star b * b * (star b * b)) * (star b * b * (star b * b))‖ = 0 := by
              rwa [hsa2.star_eq]
            rw [CStarRing.norm_star_mul_self] at hnorm4'
            have hnorm2 : ‖star b * b * (star b * b)‖ = 0 := mul_self_eq_zero.mp hnorm4'
            have hnorm2' : ‖star (star b * b) * (star b * b)‖ = 0 := by rwa [hsa.star_eq]
            rw [CStarRing.norm_star_mul_self] at hnorm2'; rwa [sq]
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
        have hn : ‖b‖ * ‖b‖ = 0 := by rw [← CStarRing.norm_star_mul_self, hbb_zero, norm_zero]
        exact False.elim (hb (norm_eq_zero.mp (mul_self_eq_zero.mp hn)))
      have hW_top : W = ⊤ :=
        (hirr.2 W hW_closed hW_inv).resolve_left hW_ne_bot
      apply hinj; rw [map_zero]; ext ξ
      have hvan : ∀ v ∈ W, π a v = 0 := by
        have hsub : W ≤ LinearMap.ker (π a).toLinearMap := by
          refine W₀.topologicalClosure_minimal (Submodule.span_le.mpr ?_)
            (isClosed_eq (π a).continuous continuous_const)
          rintro _ ⟨⟨c, η⟩, rfl⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
            ← mul_apply_eq_comp, ← map_mul, ← mul_assoc, hab c, map_zero, zero_apply]
        exact fun v hv ↦ hsub hv
      exact hvan ξ (by rw [hW_top]; trivial)

/-- For every infinite-dimensional complex Hilbert space $\mathcal{H}$, the minimal unitization
$\mathcal{K}(\mathcal{H})^\sim$ is not a simple $C^*$-algebra. -/
theorem not_isSimpleCStarAlgebra_unitization_compactOperators
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hH : ¬ FiniteDimensional ℂ H) :
    ¬ IsSimpleCStarAlgebra
      (Unitization ℂ (ContinuousLinearMap.compactTwoSidedIdeal ℂ H)) := by
  intro hsimp
  let π := unitizationCompactTwoSidedIdealRep (H := H)
  have hπ_cont : Continuous π :=
    AddMonoidHomClass.continuous_of_bound π 1 fun x ↦
      (NonUnitalStarAlgHom.norm_apply_le π x).trans_eq (one_mul _).symm
  let I : TwoSidedIdeal (Unitization ℂ (ContinuousLinearMap.compactTwoSidedIdeal ℂ H)) :=
    TwoSidedIdeal.mk'
      {x | π x ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ H}
      (by
        have h0 : π 0 = 0 := map_zero π
        change π 0 ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ H
        rw [h0]; exact zero_mem _)
      (fun {a b} ha hb ↦ by
        have hadd : π (a + b) = π a + π b := map_add π a b
        change π (a + b) ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ H
        rw [hadd]; exact add_mem ha hb)
      (fun {a} ha ↦ by
        have hneg : π (-a) = -π a := map_neg π a
        change π (-a) ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ H
        rw [hneg]; exact neg_mem ha)
      (fun {a b} hb ↦ by
        have hmul : π (a * b) = π a * π b := map_mul π a b
        change π (a * b) ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ H
        rw [hmul]; exact (ContinuousLinearMap.compactTwoSidedIdeal ℂ H).mul_mem_left _ _ hb)
      (fun {a b} ha ↦ by
        have hmul : π (a * b) = π a * π b := map_mul π a b
        change π (a * b) ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ H
        rw [hmul]; exact (ContinuousLinearMap.compactTwoSidedIdeal ℂ H).mul_mem_right _ _ ha)
  have hmemI (x : Unitization ℂ (ContinuousLinearMap.compactTwoSidedIdeal ℂ H)) :
      x ∈ I ↔ π x ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ H := by
    change x - 0 ∈ {y | π y ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ H} ↔ _
    rw [sub_zero]; rfl
  have hI_closed :
      IsClosed (I : Set (Unitization ℂ (ContinuousLinearMap.compactTwoSidedIdeal ℂ H))) := by
    have hI_eq :
        (I : Set (Unitization ℂ (ContinuousLinearMap.compactTwoSidedIdeal ℂ H))) =
          π ⁻¹' (ContinuousLinearMap.compactTwoSidedIdeal ℂ H : Set (H →L[ℂ] H)) :=
      Set.ext hmemI
    rw [hI_eq]
    exact ContinuousLinearMap.instIsClosedCompactTwoSidedIdeal.preimage hπ_cont
  rcases hsimp.2 I hI_closed with hbot | htop
  · have hK_nt : Nontrivial (ContinuousLinearMap.compactTwoSidedIdeal ℂ H) := by
      have : Nontrivial H := by
        by_contra htriv; rw [not_nontrivial_iff_subsingleton] at htriv; exact hH inferInstance
      obtain ⟨v, hv⟩ := exists_ne (0 : H)
      refine ⟨⟨InnerProductSpace.rankOne ℂ v v,
          ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mpr ?_⟩, 0, fun h0 ↦ ?_⟩
      · have hfac : ((InnerProductSpace.rankOne ℂ v v : H →L[ℂ] H) : H →ₗ[ℂ] H) =
            (LinearMap.toSpanSingleton ℂ H v) ∘ₗ (innerSL ℂ v).toLinearMap := by
          ext w; simp [InnerProductSpace.rankOne_apply]
        exact LinearMap.HasFiniteRange.isCompactOperator
          (hfac ▸ LinearMap.HasFiniteRange.of_finite_dom.comp_right _)
      · have h1 := DFunLike.congr_fun (congrArg Subtype.val h0) v
        simp [InnerProductSpace.rankOne_apply, hv] at h1
    obtain ⟨K, hK0⟩ := exists_ne (0 : ContinuousLinearMap.compactTwoSidedIdeal ℂ H)
    have hmem : Unitization.inr (R := ℂ) K ∈ I := by
      rw [hmemI]
      change unitizationCompactTwoSidedIdealRep (H := H) (Unitization.inr (R := ℂ) K) ∈ _
      rw [unitizationCompactTwoSidedIdealRep_inr]; exact K.2
    rw [hbot, TwoSidedIdeal.mem_bot] at hmem
    exact hK0 (Unitization.inr_injective (R := ℂ) hmem)
  · have h1_mem : (1 : Unitization ℂ (ContinuousLinearMap.compactTwoSidedIdeal ℂ H)) ∈ I := by
      rw [htop]; trivial
    rw [hmemI] at h1_mem
    change unitizationCompactTwoSidedIdealRep (H := H) 1 ∈ _ at h1_mem
    rw [unitizationCompactTwoSidedIdealRep_one] at h1_mem
    exact hH (ContinuousLinearMap.one_mem_compactTwoSidedIdeal_iff.mp h1_mem)

/-- For every infinite-dimensional complex Hilbert space $\mathcal{H}$, the minimal unitization
$\mathcal{K}(\mathcal{H})^\sim$ is a primitive $C^*$-algebra (via its faithful irreducible
embedding into $\mathcal{B}(\mathcal{H})$). -/
theorem isPrimitiveCStarAlgebra_unitization_compactOperators {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hH : ¬ FiniteDimensional ℂ H) :
    IsPrimitiveCStarAlgebra (Unitization ℂ (ContinuousLinearMap.compactTwoSidedIdeal ℂ H)) :=
  let ⟨π, hπ⟩ := unitizationCompactTwoSidedIdealFaithfulIrredRep hH
  ⟨H, inferInstance, inferInstance, inferInstance, π, hπ⟩

/-- **Open Problem 4.4** (`arXiv:2511.15086`, Section 4): Does every simple $C^*$-algebra satisfy
equivalence of quasi-strong and ordinary Birkhoff–James orthogonality? -/
@[expose, nolint defsWithUnderscore] def SimpleImpliesBJEquivQuasiStrongProblem : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A],
    IsSimpleCStarAlgebra A → BJEquivQuasiStrong A A

/-- **Open Problem 4.5** (`arXiv:2511.15086`, Section 4): Is every $C^*$-algebra on
which quasi-strong and ordinary Birkhoff–James orthogonality are equivalent necessarily
primitive? -/
@[expose, nolint defsWithUnderscore] def BJEquivQuasiStrongImpliesPrimitiveProblem : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A],
    BJEquivQuasiStrong A A → IsPrimitiveCStarAlgebra A

end Section4Implications
end Papers.arxiv_2511_15086
end
