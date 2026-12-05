/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Pietrzycki, Marcel Scherer, Jan
   Stochel, "Hyperrigidity III", arXiv:2501.04709, https://arxiv.org/abs/2501.04709. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorAlgebras.OperatorSpace.ArvesonExtension
public import Papers.arxiv_2501_04709.Defs

import PaperLib.Analysis.CStarAlgebra.PureState
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Arveson's Characterization of Hyperrigidity

Formalization of Theorem 1.2 (i)–(iii) (`\label{murzeqiv}\label{arahc}`,
`main.tex`) and positive/negative benchmark witnesses:
- `isHyperrigid_tfae`: equivalence of (i) hyperrigidity (`IsHyperrigid G`), (ii) norm
  convergence for sequences of UCP maps `Φ_n : A →CP (H →L[ℂ] H)` for all representations `π`,
  and (iii) the unique extension property `HasUniqueExtensionProperty G π` for all
  representations `π`.
- `isHyperrigid_iff_uniqueExtensionProperty` and `IsHyperrigid.hasUniqueExtensionProperty`:
  universe-polymorphic unique extension property for hyperrigid subsets.
- `isHyperrigid_univ` and `not_isHyperrigid_singleton_one`: non-vacuity and sharpness witnesses.

## Main declarations

- `Papers.arxiv_2501_04709.isHyperrigid_tfae`
- `Papers.arxiv_2501_04709.isHyperrigid_iff_uniqueExtensionProperty`
- `Papers.arxiv_2501_04709.IsHyperrigid.hasUniqueExtensionProperty`
- `Papers.arxiv_2501_04709.isHyperrigid_univ`
- `Papers.arxiv_2501_04709.not_isHyperrigid_singleton_one`

## Source correspondence

- `main.tex`:
  - Theorem 1.2 (i)–(iii): `isHyperrigid_tfae`,
    `isHyperrigid_iff_uniqueExtensionProperty`, `IsHyperrigid.hasUniqueExtensionProperty`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped BoundedContinuousFunction ComplexOrder CStarAlgebra ENNReal InnerProductSpace

namespace Papers.arxiv_2501_04709

section ProdHilbertHelpers

private noncomputable def inlProdCLM (H K : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    H →L[ℂ] WithLp 2 (H × K) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (x, 0)
      map_add' := fun _ _ ↦
        WithLp.ofLp_injective (p := 2) (Prod.ext rfl (add_zero _).symm)
      map_smul' := fun c _ ↦
        WithLp.ofLp_injective (p := 2) (Prod.ext rfl (smul_zero c).symm) }
    1
    (fun x ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
      simp)

private noncomputable def inrProdCLM (H K : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    K →L[ℂ] WithLp 2 (H × K) :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ WithLp.toLp 2 (0, y)
      map_add' := fun _ _ ↦
        WithLp.ofLp_injective (p := 2) (Prod.ext (add_zero _).symm rfl)
      map_smul' := fun c _ ↦
        WithLp.ofLp_injective (p := 2) (Prod.ext (smul_zero c).symm rfl) }
    1
    (fun y ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
      simp)

private lemma adjoint_inlProdCLM {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (w : WithLp 2 (H × K)) :
    (inlProdCLM H K).adjoint w = w.ofLp.1 := by
  apply ext_inner_left ℂ; intro u
  rw [ContinuousLinearMap.adjoint_inner_right, WithLp.prod_inner_apply]
  have h1 : ((inlProdCLM H K) u).ofLp.1 = u := rfl
  have h2 : ((inlProdCLM H K) u).ofLp.2 = 0 := rfl
  rw [h1, h2, inner_zero_left, add_zero]

private lemma adjoint_inrProdCLM {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (w : WithLp 2 (H × K)) :
    (inrProdCLM H K).adjoint w = w.ofLp.2 := by
  apply ext_inner_left ℂ; intro v
  rw [ContinuousLinearMap.adjoint_inner_right, WithLp.prod_inner_apply]
  have h1 : ((inrProdCLM H K) v).ofLp.1 = 0 := rfl
  have h2 : ((inrProdCLM H K) v).ofLp.2 = v := rfl
  rw [h1, h2, inner_zero_left, zero_add]

end ProdHilbertHelpers

section ArvesonTheorem

universe u v

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Direct-sum UCP map `(Φ a) ⊕ (σ a)` on `WithLp 2 (H × K)`. -/
private noncomputable def prodUCP {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Φ : A →CP (H →L[ℂ] H)) (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    A →CP (WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)) :=
  let iH := inlProdCLM H K
  let iK := inrProdCLM H K
  let lin : A →ₗ[ℂ] (WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)) :=
    { toFun := fun a ↦ iH.comp ((Φ a).comp iH.adjoint) + iK.comp ((σ a).comp iK.adjoint)
      map_add' := fun a b ↦ by
        simp only [map_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
        abel
      map_smul' := fun c a ↦ by
        simp only [map_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
          smul_add, RingHom.id_apply] }
  { toLinearMap := lin
    map_cstarMatrix_nonneg' := fun k M hM ↦ by
      let D := Φ.stinespringDilation
      let c1 := CStarAlgebra.compressionCP D.rep.toNonUnitalStarAlgHom (D.op.comp iH.adjoint)
      let c2 := CStarAlgebra.compressionCP σ.toNonUnitalStarAlgHom iK.adjoint
      have heq : M.map lin = M.map c1 + M.map c2 := by
        ext p q ξ
        have hcomp : (D.op.comp iH.adjoint).adjoint.comp ((D.rep (M p q)).comp
            (D.op.comp iH.adjoint)) = iH.comp ((Φ.toLinearMap (M p q)).comp iH.adjoint) := by
          ext w
          simp [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
            D.op_adjoint_apply_rep_op]
        change (iH.comp ((Φ (M p q)).comp iH.adjoint) + iK.comp ((σ (M p q)).comp iK.adjoint)) ξ =
          (c1 (M p q) + c2 (M p q)) ξ
        rw [add_apply, add_apply]
        congr 1
        · exact DFunLike.congr_fun hcomp.symm ξ
        · simp [c2, ContinuousLinearMap.adjoint_adjoint]
      rw [heq]
      exact add_nonneg (c1.map_cstarMatrix_nonneg' k M hM) (c2.map_cstarMatrix_nonneg' k M hM) }

private lemma prodUCP_apply {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Φ : A →CP (H →L[ℂ] H)) (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (a : A)
    (w : WithLp 2 (H × K)) :
    prodUCP Φ σ a w = WithLp.toLp 2 (Φ a w.ofLp.1, σ a w.ofLp.2) := by
  refine WithLp.ofLp_injective (p := 2) (Prod.ext ?_ ?_)
  · have h1 : ((inlProdCLM H K) (Φ a ((inlProdCLM H K).adjoint w)) +
        (inrProdCLM H K) (σ a ((inrProdCLM H K).adjoint w))).ofLp.1 =
        Φ a ((inlProdCLM H K).adjoint w) + 0 := rfl
    change ((inlProdCLM H K) (Φ a ((inlProdCLM H K).adjoint w)) +
      (inrProdCLM H K) (σ a ((inrProdCLM H K).adjoint w))).ofLp.1 = Φ a w.ofLp.1
    rw [h1, adjoint_inlProdCLM, add_zero]
  · have h2 : ((inlProdCLM H K) (Φ a ((inlProdCLM H K).adjoint w)) +
        (inrProdCLM H K) (σ a ((inrProdCLM H K).adjoint w))).ofLp.2 =
        0 + σ a ((inrProdCLM H K).adjoint w) := rfl
    change ((inlProdCLM H K) (Φ a ((inlProdCLM H K).adjoint w)) +
      (inrProdCLM H K) (σ a ((inrProdCLM H K).adjoint w))).ofLp.2 = σ a w.ofLp.2
    rw [h2, adjoint_inrProdCLM, zero_add]

/-- Direct-sum unital $\star$-representation `(π a) ⊕ (σ a)` on `WithLp 2 (H × K)`. -/
private noncomputable def prodStarAlgHom {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    A →⋆ₐ[ℂ] (WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)) where
  toFun a := prodUCP (CompletelyPositiveMapClass.toCompletelyPositiveLinearMap π) σ a
  map_one' := by
    ext w
    rw [prodUCP_apply]
    change WithLp.toLp 2 (π 1 w.ofLp.1, σ 1 w.ofLp.2) = w
    simp only [map_one, one_apply_eq_self]
  map_mul' a b := by
    ext w
    rw [prodUCP_apply]
    change WithLp.toLp 2 (π (a * b) w.ofLp.1, σ (a * b) w.ofLp.2) =
      ((prodUCP (↑π) σ) a) (((prodUCP (↑π) σ) b) w)
    rw [prodUCP_apply, prodUCP_apply]
    simp only [map_mul]
    rfl
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' c := by
    ext w
    rw [prodUCP_apply]
    refine WithLp.ofLp_injective (p := 2) (Prod.ext ?_ ?_)
    · change (π (algebraMap ℂ A c)) w.ofLp.1 =
        (algebraMap ℂ (WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)) c w).ofLp.1
      rw [AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
      rfl
    · change (σ (algebraMap ℂ A c)) w.ofLp.2 =
        (algebraMap ℂ (WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)) c w).ofLp.2
      rw [AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
      rfl
  map_star' a := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    change (inlProdCLM H K).comp ((π (star a)).comp (inlProdCLM H K).adjoint) +
        (inrProdCLM H K).comp ((σ (star a)).comp (inrProdCLM H K).adjoint) =
      ((inlProdCLM H K).comp ((π a).comp (inlProdCLM H K).adjoint) +
        (inrProdCLM H K).comp ((σ a).comp (inrProdCLM H K).adjoint)).adjoint
    simp only [map_star, ContinuousLinearMap.star_eq_adjoint, map_add,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.comp_assoc]

private lemma prodStarAlgHom_apply {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (a : A)
    (w : WithLp 2 (H × K)) :
    prodStarAlgHom π σ a w = WithLp.toLp 2 (π a w.ofLp.1, σ a w.ofLp.2) := by
  change prodUCP (CompletelyPositiveMapClass.toCompletelyPositiveLinearMap π) σ a w =
    WithLp.toLp 2 (π a w.ofLp.1, σ a w.ofLp.2)
  rw [prodUCP_apply]
  rfl

private lemma norm_prodUCP_sub_prodStarAlgHom {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Φ : A →CP (H →L[ℂ] H)) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (a : A) :
    ‖prodUCP Φ σ a - prodStarAlgHom π σ a‖ = ‖Φ a - π a‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
    have hnorm_w : ‖w.ofLp.1‖ ≤ ‖w‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
      change ‖w.fst‖ ^ 2 ≤ ‖w.fst‖ ^ 2 + ‖w.snd‖ ^ 2
      linarith [sq_nonneg ‖w.snd‖]
    have hval : (prodUCP Φ σ a - prodStarAlgHom π σ a) w =
        WithLp.toLp 2 ((Φ a - π a) w.ofLp.1, (0 : K)) := by
      rw [sub_apply, prodUCP_apply, prodStarAlgHom_apply]
      refine WithLp.ofLp_injective (p := 2) (Prod.ext rfl ?_)
      change σ a w.ofLp.2 - σ a w.ofLp.2 = (0 : K)
      exact sub_self _
    rw [hval]
    have hnorm_pair : ‖WithLp.toLp 2 ((Φ a - π a) w.ofLp.1, (0 : K))‖ =
        ‖(Φ a - π a) w.ofLp.1‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
      simp
    rw [hnorm_pair]
    exact ((Φ a - π a).le_opNorm w.ofLp.1).trans
      (mul_le_mul_of_nonneg_left hnorm_w (norm_nonneg _))
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    let w : WithLp 2 (H × K) := WithLp.toLp 2 (x, 0)
    have hw_norm : ‖w‖ = ‖x‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
      simp [w]
    have hval : (prodUCP Φ σ a - prodStarAlgHom π σ a) w =
        WithLp.toLp 2 ((Φ a - π a) x, (0 : K)) := by
      rw [sub_apply, prodUCP_apply, prodStarAlgHom_apply]
      refine WithLp.ofLp_injective (p := 2) (Prod.ext rfl ?_)
      change σ a w.ofLp.2 - σ a w.ofLp.2 = (0 : K)
      exact sub_self _
    have hnorm_pair : ‖WithLp.toLp 2 ((Φ a - π a) x, (0 : K))‖ = ‖(Φ a - π a) x‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
      simp
    rw [← hnorm_pair, ← hval, ← hw_norm]
    exact (prodUCP Φ σ a - prodStarAlgHom π σ a).le_opNorm w

private lemma cstarMatrix_nonneg_of_map_injective {A₁ B₁ : Type*}
    [NonUnitalCStarAlgebra A₁] [PartialOrder A₁] [StarOrderedRing A₁]
    [NonUnitalCStarAlgebra B₁] [PartialOrder B₁] [StarOrderedRing B₁]
    {k : ℕ} (φ : A₁ →⋆ₙₐ[ℂ] B₁) (hφ : Function.Injective φ)
    {M : CStarMatrix (Fin k) (Fin k) A₁} (hM : 0 ≤ M.map φ) : 0 ≤ M := by
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg] at hM ⊢
  intro x
  have hx_map := hM (fun i ↦ φ (x i))
  have hsum : (∑ i : Fin k, ∑ j : Fin k, star (φ (x i)) * (M.map φ) i j * φ (x j)) =
      φ (∑ i : Fin k, ∑ j : Fin k, star (x i) * M i j * x j) := by
    simp only [CStarMatrix.map_apply, map_sum, map_mul, map_star]
  rw [hsum, ← map_zero φ] at hx_map
  exact (NonUnitalStarAlgHom.map_le_map_iff φ hφ).mp hx_map

private lemma prodUCP_cstarMatrix_nonneg {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Φ : A →CP (H →L[ℂ] H)) (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    {k : ℕ} {M : CStarMatrix (Fin k) (Fin k) A} (hM : 0 ≤ M) :
    0 ≤ M.map (prodUCP Φ σ).toLinearMap :=
  (prodUCP Φ σ).map_cstarMatrix_nonneg' k M hM

private lemma compressionCP_one_cstarMatrix_nonneg {A₁ B₁ : Type*}
    [NonUnitalCStarAlgebra A₁] [PartialOrder A₁] [StarOrderedRing A₁]
    [NonUnitalCStarAlgebra B₁] [PartialOrder B₁] [StarOrderedRing B₁]
    {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    (ρ : B₁ →⋆ₙₐ[ℂ] (H' →L[ℂ] H')) (Φ : A₁ →CP B₁)
    {m : ℕ} {M : CStarMatrix (Fin m) (Fin m) A₁} (hM : 0 ≤ M) :
    0 ≤ M.map ((CStarAlgebra.compressionLinearMap ρ (1 : H' →L[ℂ] H')).comp Φ.toLinearMap) := by
  have heq : M.map ((CStarAlgebra.compressionLinearMap ρ (1 : H' →L[ℂ] H')).comp Φ.toLinearMap) =
      (M.map Φ.toLinearMap).map (CStarAlgebra.compressionLinearMap ρ (1 : H' →L[ℂ] H')) := rfl
  rw [heq]
  exact (CStarAlgebra.compressionCP ρ (1 : H' →L[ℂ] H')).map_cstarMatrix_nonneg' m _
    (Φ.map_cstarMatrix_nonneg' m M hM)

private theorem hyperrigid_imp_ucp_norm_tendsto_of_faithful {G : Set A} (hG : IsHyperrigid G)
    {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (hσ_inj : Function.Injective σ)
    (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Φ : ℕ → (A →CP (H →L[ℂ] H)))
    (hΦ1 : ∀ n, Φ n 1 = 1)
    (hΦG : ∀ g ∈ G, Tendsto (fun n ↦ ‖Φ n g - π g‖) atTop (𝓝 0))
    (a : A) :
    Tendsto (fun n ↦ ‖Φ n a - π a‖) atTop (𝓝 0) := by
  let π_tilde : A →⋆ₐ[ℂ] (WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)) := prodStarAlgHom π σ
  have hπ_tilde_inj : Function.Injective π_tilde := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    apply (injective_iff_map_eq_zero σ).mp hσ_inj
    apply ContinuousLinearMap.ext; intro y
    have hy0 := congrArg
      (fun T : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) ↦ (T (WithLp.toLp 2 (0, y))).ofLp.2) hb
    change (prodStarAlgHom π σ b (WithLp.toLp 2 (0, y))).ofLp.2 = 0 at hy0
    rw [prodStarAlgHom_apply] at hy0
    exact hy0
  let S : Submodule ℂ (WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)) :=
    LinearMap.range π_tilde.toLinearMap
  have hS : PaperLib.Submodule.IsOperatorSystem S := by
    rw [PaperLib.Submodule.isOperatorSystem_def]
    refine ⟨⟨1, map_one π_tilde⟩, ?_⟩
    rintro _ ⟨b, rfl⟩
    exact ⟨star b, map_star π_tilde b⟩
  have hex_ext (n : ℕ) :
      ∃ Ψ : (WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)) →CP
        (WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)),
      ∀ b : A, Ψ (π_tilde b) = prodUCP (Φ n) σ b := by
    let linEquiv : A ≃ₗ[ℂ] S := LinearEquiv.ofInjective π_tilde.toLinearMap hπ_tilde_inj
    let φn : S →ₗ[ℂ] (WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)) :=
      (prodUCP (Φ n) σ).toLinearMap.comp linEquiv.symm.toLinearMap
    have hφn_cp : PaperLib.Submodule.IsCompletelyPositiveOn S φn := by
      rw [PaperLib.Submodule.isCompletelyPositiveOn_def]
      intro k M hM
      let MA : CStarMatrix (Fin k) (Fin k) A := M.map linEquiv.symm
      have hMA_map : MA.map π_tilde.toNonUnitalStarAlgHom = M.map S.subtype := by
        ext i j ξ
        exact congrArg (fun z : S ↦ (z : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)) ξ)
          (linEquiv.apply_symm_apply (M i j))
      have hMA_nonneg : 0 ≤ MA :=
        cstarMatrix_nonneg_of_map_injective π_tilde.toNonUnitalStarAlgHom hπ_tilde_inj
          (hMA_map.symm ▸ hM)
      have heq : M.map φn = MA.map (prodUCP (Φ n) σ).toLinearMap := by
        ext i j ξ; rfl
      rw [heq]
      exact prodUCP_cstarMatrix_nonneg (Φ n) σ hMA_nonneg
    obtain ⟨Ψ, hΨ⟩ := PaperLib.Submodule.exists_cp_extension_hilbert S hS φn hφn_cp
    refine ⟨Ψ, fun b ↦ ?_⟩
    have hmem : π_tilde b ∈ S := ⟨b, rfl⟩
    have hsymm : linEquiv.symm ⟨π_tilde b, hmem⟩ = b := linEquiv.symm_apply_apply b
    have h := hΨ ⟨π_tilde b, hmem⟩
    dsimp only [φn, LinearMap.coe_comp, Function.comp_def] at h
    rw [LinearEquiv.coe_coe, hsymm] at h
    exact h
  choose Ψ hΨ using hex_ext
  have hΨ1 (n : ℕ) : Ψ n 1 = 1 := by
    have h1 : (1 : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)) = π_tilde 1 := (map_one π_tilde).symm
    rw [h1, hΨ n 1]
    ext w
    rw [prodUCP_apply, hΦ1 n, map_one, map_one, one_apply_eq_self, one_apply_eq_self,
      one_apply_eq_self]
  have hΨG : ∀ g ∈ G, Tendsto (fun n ↦ ‖Ψ n (π_tilde g) - π_tilde g‖) atTop (𝓝 0) := by
    intro g hg
    have heq (n : ℕ) : ‖Ψ n (π_tilde g) - π_tilde g‖ = ‖Φ n g - π g‖ := by
      rw [hΨ n g]
      exact norm_prodUCP_sub_prodStarAlgHom (Φ n) π σ g
    simp_rw [heq]
    exact hΦG g hg
  have hΨa := hG.2 (WithLp 2 (H × K)) π_tilde hπ_tilde_inj Ψ hΨ1 hΨG a
  have heqa (n : ℕ) : ‖Ψ n (π_tilde a) - π_tilde a‖ = ‖Φ n a - π a‖ := by
    rw [hΨ n a]
    exact norm_prodUCP_sub_prodStarAlgHom (Φ n) π σ a
  simpa only [heqa] using hΨa

private theorem hyperrigid_imp_ucp_norm_tendsto {G : Set A} (hG : IsHyperrigid G)
    (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Φ : ℕ → (A →CP (H →L[ℂ] H)))
    (hΦ1 : ∀ n, Φ n 1 = 1)
    (hΦG : ∀ g ∈ G, Tendsto (fun n ↦ ‖Φ n g - π g‖) atTop (𝓝 0))
    (a : A) :
    Tendsto (fun n ↦ ‖Φ n a - π a‖) atTop (𝓝 0) :=
  hyperrigid_imp_ucp_norm_tendsto_of_faithful hG
    (CStarAlgebra.unitalGelfandNaimarkRep.{u} A)
    (CStarAlgebra.injective_unitalGelfandNaimarkRep.{u} A)
    H π Φ hΦ1 hΦG a

/-- Ultrafilter vector-state functional `T ↦ lim_{k → U} ⟪ξ k, T k (ξ k)⟫_ℂ` on `ℕ →ᵇ B(H)`,
bundled with its ultrafilter convergence witness. -/
private noncomputable def ultrafilterVectorStateWithSpec {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : Ultrafilter ℕ) (ξ : ℕ → H) (hξ_norm : ∀ k : ℕ, ‖ξ k‖ = 1) :
    { ω : @PositiveLinearMap ℂ (ℕ →ᵇ (H →L[ℂ] H)) ℂ _ _
        (CStarAlgebra.spectralOrder (ℕ →ᵇ (H →L[ℂ] H))) _ _ _ _ //
      ∀ T : ℕ →ᵇ (H →L[ℂ] H), Tendsto (fun k : ℕ ↦ ⟪ξ k, T k (ξ k)⟫_ℂ) U (𝓝 (ω T)) } :=
  let B := ℕ →ᵇ (H →L[ℂ] H)
  let _ : PartialOrder B := CStarAlgebra.spectralOrder B
  have _ : StarOrderedRing B := @CStarAlgebra.spectralOrderedRing B _
  have hbdd (T : B) : ∃ z : ℂ, Tendsto (fun k : ℕ ↦ ⟪ξ k, T k (ξ k)⟫_ℂ) U (𝓝 z) := by
    have hmem : ∀ k : ℕ, ⟪ξ k, T k (ξ k)⟫_ℂ ∈ Metric.closedBall (0 : ℂ) ‖T‖ := fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖⟪ξ k, T k (ξ k)⟫_ℂ‖
          ≤ ‖ξ k‖ * ‖T k (ξ k)‖ := norm_inner_le_norm _ _
        _ = ‖T k (ξ k)‖ := by rw [hξ_norm k, one_mul]
        _ ≤ ‖T k‖ * ‖ξ k‖ := (T k).le_opNorm (ξ k)
        _ = ‖T k‖ := by rw [hξ_norm k, mul_one]
        _ ≤ ‖T‖ := BoundedContinuousFunction.norm_coe_le_norm T k
    obtain ⟨z, -, hz⟩ := (isCompact_closedBall (0 : ℂ) ‖T‖).ultrafilter_le_nhds
      (U.map fun k : ℕ ↦ ⟪ξ k, T k (ξ k)⟫_ℂ)
      (Filter.le_principal_iff.mpr
        (Filter.Eventually.of_forall (f := (U : Filter ℕ)) hmem))
    exact ⟨z, hz⟩
  let ωFun (T : B) : ℂ := (hbdd T).choose
  have hω_tendsto (T : B) : Tendsto (fun k : ℕ ↦ ⟪ξ k, T k (ξ k)⟫_ℂ) U (𝓝 (ωFun T)) :=
    (hbdd T).choose_spec
  let evK (k : ℕ) : B →⋆ₐ[ℂ] (H →L[ℂ] H) :=
    { toFun := fun T ↦ T k
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl
      map_star' := fun _ ↦ rfl }
  ⟨{ toFun := ωFun
     map_add' := fun T₁ T₂ ↦ by
       have h12 := (hω_tendsto T₁).add (hω_tendsto T₂)
       have hsum := hω_tendsto (T₁ + T₂)
       have heq : (fun k : ℕ ↦ ⟪ξ k, (T₁ + T₂) k (ξ k)⟫_ℂ) =
           (fun k : ℕ ↦ ⟪ξ k, T₁ k (ξ k)⟫_ℂ + ⟪ξ k, T₂ k (ξ k)⟫_ℂ) := by
         ext k; simp
       rw [heq] at hsum
       exact tendsto_nhds_unique hsum h12
     map_smul' := fun c T ↦ by
       have hc := tendsto_const_nhds (x := c).mul (hω_tendsto T)
       have hsmul := hω_tendsto (c • T)
       have heq : (fun k : ℕ ↦ ⟪ξ k, (c • T) k (ξ k)⟫_ℂ) =
           (fun k : ℕ ↦ c * ⟪ξ k, T k (ξ k)⟫_ℂ) := by
         ext k; simp
       rw [heq] at hsmul
       exact tendsto_nhds_unique hsmul hc
     monotone' := fun T₁ T₂ hT ↦ by
       have hdiff_eq : ωFun T₂ - ωFun T₁ = ωFun (T₂ - T₁) := by
         have h12 := (hω_tendsto T₂).sub (hω_tendsto T₁)
         have hsub := hω_tendsto (T₂ - T₁)
         have heq : (fun k : ℕ ↦ ⟪ξ k, (T₂ - T₁) k (ξ k)⟫_ℂ) =
             (fun k : ℕ ↦ ⟪ξ k, T₂ k (ξ k)⟫_ℂ - ⟪ξ k, T₁ k (ξ k)⟫_ℂ) := by
           ext k; simp
         rw [heq] at hsub
         exact tendsto_nhds_unique h12 hsub
       change ωFun T₁ ≤ ωFun T₂
       rw [← sub_nonneg, hdiff_eq]
       have hsub := hω_tendsto (T₂ - T₁)
       have hnonneg : ∀ k : ℕ, 0 ≤ ⟪ξ k, (T₂ - T₁) k (ξ k)⟫_ℂ := fun k ↦ by
         have hk : 0 ≤ (T₂ - T₁) k := OrderHomClass.mono (evK k) (sub_nonneg.mpr hT)
         exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hk).inner_nonneg_right (ξ k)
       exact isClosed_Ici.mem_of_tendsto hsub
         (Filter.Eventually.of_forall (f := (U : Filter ℕ)) hnonneg) },
   hω_tendsto⟩

/-- Sequence of UCP maps `a ↦ (k ↦ Φ (φ k) (π a))` into `ℕ →ᵇ B(H)`. -/
private noncomputable def ucpSeqMap {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Φ : ℕ → ((H →L[ℂ] H) →CP (H →L[ℂ] H)))
    (hΦ1 : ∀ n, Φ n 1 = 1) (φ : ℕ → ℕ) :
    @CompletelyPositiveMap A (ℕ →ᵇ (H →L[ℂ] H)) _ _ _
      (CStarAlgebra.spectralOrder (ℕ →ᵇ (H →L[ℂ] H))) _
      (@CStarAlgebra.spectralOrderedRing (ℕ →ᵇ (H →L[ℂ] H)) _) :=
  let B := ℕ →ᵇ (H →L[ℂ] H)
  let _ : PartialOrder B := CStarAlgebra.spectralOrder B
  have _ : StarOrderedRing B := @CStarAlgebra.spectralOrderedRing B _
  have hΦ_bound (a : A) (k : ℕ) : ‖Φ (φ k) (π a)‖ ≤ ‖a‖ := by
    have h1 : ‖(Φ (φ k)) 1‖ ≤ 1 := by
      rw [hΦ1 (φ k)]
      exact ContinuousLinearMap.norm_id_le
    have h2 := ((Φ (φ k)).norm_apply_le (π a)).trans
      (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
    rw [one_mul] at h2
    exact h2.trans (NonUnitalStarAlgHom.norm_apply_le π.toNonUnitalStarAlgHom a)
  have hB_nonneg (T : B) (hT : ∀ k : ℕ, 0 ≤ T k) : 0 ≤ T := by
    have hex (k : ℕ) : ∃ s : H →L[ℂ] H, T k = star s * s :=
      CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hT k)
    choose s hs using hex
    have hs_bound (k : ℕ) : ‖s k‖ ≤ Real.sqrt ‖T‖ := by
      have hsq : ‖s k‖ ^ 2 ≤ ‖T‖ := by
        calc ‖s k‖ ^ 2 = ‖star (s k) * s k‖ := by rw [sq, CStarRing.norm_star_mul_self]
          _ = ‖T k‖ := by rw [← hs k]
          _ ≤ ‖T‖ := BoundedContinuousFunction.norm_coe_le_norm T k
      rw [← Real.sqrt_sq (norm_nonneg (s k))]
      exact Real.sqrt_le_sqrt hsq
    let S : B := BoundedContinuousFunction.ofNormedAddCommGroup s (by fun_prop)
      (Real.sqrt ‖T‖) hs_bound
    refine CStarAlgebra.nonneg_iff_eq_star_mul_self.mpr ⟨S, ?_⟩
    apply BoundedContinuousFunction.ext; intro k
    exact hs k
  let Φ_lin : A →ₗ[ℂ] B :=
    { toFun := fun a ↦ BoundedContinuousFunction.ofNormedAddCommGroup
        (fun k ↦ Φ (φ k) (π a)) (by fun_prop) ‖a‖ (hΦ_bound a)
      map_add' := fun a b ↦ by apply BoundedContinuousFunction.ext; intro k; simp [map_add]
      map_smul' := fun c a ↦ by apply BoundedContinuousFunction.ext; intro k; simp [map_smul] }
  { toLinearMap := Φ_lin
    map_cstarMatrix_nonneg' := fun m M hM ↦ by
      rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
      intro x
      refine hB_nonneg _ fun k ↦ ?_
      have hk_sum : (∑ i : Fin m, ∑ j : Fin m, star (x i) * (M.map Φ_lin) i j * x j) k =
          ∑ i : Fin m, ∑ j : Fin m,
            star (x i k) * ((M.map π.toNonUnitalStarAlgHom).map (Φ (φ k))) i j * x j k := by
        simp only [sum_apply, mul_apply]
        rfl
      rw [hk_sum]
      have hMπ : 0 ≤ M.map π.toNonUnitalStarAlgHom :=
        (CompletelyPositiveMapClass.toCompletelyPositiveLinearMap π).map_cstarMatrix_nonneg'
          m M hM
      exact (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp
        ((Φ (φ k)).map_cstarMatrix_nonneg' m _ hMπ)) fun i ↦ x i k }

/-- Abstract GNS contradiction step for Theorem 1.2 (iii) → (ii) on any $C^*$-algebra `B`:
if `ω : B →ₚ[ℂ] ℂ` is a positive linear functional annihilating `star T₁ * (Φ_seq g - π_seq g) * T₂`
for all `g ∈ G` and `T₁, T₂ : B`, while `HasUniqueExtensionProperty G` holds on `ω.GNS`, then
`ω (star (Φ_seq a₀ - π_seq a₀) * (Φ_seq a₀ - π_seq a₀)) = 0`. -/
private lemma gns_ucp_contradiction
    {B : Type u} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {G : Set A}
    (h3 : ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)), HasUniqueExtensionProperty G π)
    (ω : B →ₚ[ℂ] ℂ)
    (π_seq : A →⋆ₐ[ℂ] B) (Φ_seq : A →CP B) (hΦ_seq1 : Φ_seq 1 = 1)
    (h_omega_zero : ∀ g ∈ G, ∀ T₁ T₂ : B, ω (star T₁ * (Φ_seq g - π_seq g) * T₂) = 0)
    (a₀ : A) :
    ω (star (Φ_seq a₀ - π_seq a₀) * (Φ_seq a₀ - π_seq a₀)) = 0 := by
  let ρ := ω.gnsStarAlgHom
  let ρ_A : A →⋆ₐ[ℂ] (ω.GNS →L[ℂ] ω.GNS) := ρ.comp π_seq
  let Ψ_A : A →CP (ω.GNS →L[ℂ] ω.GNS) :=
    { toLinearMap :=
        (CStarAlgebra.compressionLinearMap ρ.toNonUnitalStarAlgHom 1).comp Φ_seq.toLinearMap
      map_cstarMatrix_nonneg' := fun _ _ hM ↦
        compressionCP_one_cstarMatrix_nonneg ρ.toNonUnitalStarAlgHom Φ_seq hM }
  have hΨ_A_apply (a : A) : Ψ_A a = ρ (Φ_seq a) := by
    change (1 : ω.GNS →L[ℂ] ω.GNS).adjoint.comp ((ρ (Φ_seq a)).comp 1) = ρ (Φ_seq a)
    ext v; apply ext_inner_left ℂ; intro u; simp [ContinuousLinearMap.adjoint_inner_right]
  have hΨ_A1 : Ψ_A 1 = 1 := by
    rw [hΨ_A_apply, hΦ_seq1, map_one]
  have h_inner_gns (T₁ T₂ D : B) :
      ⟪ρ T₁ ω.gnsVector, ρ D (ρ T₂ ω.gnsVector)⟫_ℂ = ω (star T₁ * D * T₂) := by
    have h1 : ρ D (ρ T₂ ω.gnsVector) = ρ (D * T₂) ω.gnsVector := by
      rw [map_mul]; rfl
    rw [h1, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star ρ, ← mul_apply_eq_comp, ← map_mul ρ, ← mul_assoc]
    simpa only [map_one, one_apply_eq_self, star_one, one_mul] using
      ω.inner_gnsStarAlgHom_gnsVector 1 (star T₁ * D * T₂)
  have hΨ_AG : ∀ g ∈ G, Ψ_A g = ρ_A g := by
    intro g hg
    rw [hΨ_A_apply]
    change ρ (Φ_seq g) = ρ (π_seq g)
    ext v
    refine ω.denseRange_gnsStarAlgHom_gnsVector.induction_on v
      (isClosed_eq (ρ (Φ_seq g)).continuous (ρ (π_seq g)).continuous) fun T₂ ↦ ?_
    apply ext_inner_left ℂ
    intro w
    refine ω.denseRange_gnsStarAlgHom_gnsVector.induction_on w
      (isClosed_eq ((continuous_id.inner continuous_const))
        ((continuous_id.inner continuous_const))) fun T₁ ↦ ?_
    have hdiff : ⟪ρ T₁ ω.gnsVector, (ρ (Φ_seq g) - ρ (π_seq g)) (ρ T₂ ω.gnsVector)⟫_ℂ = 0 := by
      rw [← map_sub ρ, h_inner_gns, h_omega_zero g hg T₁ T₂]
    rw [sub_apply, inner_sub_right, sub_eq_zero] at hdiff
    exact hdiff
  have hΨ_Aa₀ : ρ (Φ_seq a₀) = ρ (π_seq a₀) := by
    simpa only [hΨ_A_apply, ρ_A, StarAlgHom.comp_apply] using
      h3 ω.GNS ρ_A Ψ_A hΨ_A1 hΨ_AG a₀
  let D₀ : B := Φ_seq a₀ - π_seq a₀
  have h1 := h_inner_gns D₀ 1 D₀
  rw [map_one, one_apply_eq_self, map_sub ρ, hΨ_Aa₀, sub_self,
    zero_apply, inner_zero_right] at h1
  simpa [D₀] using h1.symm

/-- **Theorem 1.2 (iii) → (ii)**: unique extension property for all representations implies
sequential UCP norm convergence on `A` for every faithful representation `π`. -/
private theorem hyperrigid_of_uniqueExtensionProperty {G : Set A} (hG : G.Nonempty)
    (h3 : ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)), HasUniqueExtensionProperty G π) :
    IsHyperrigid G := by
  refine ⟨hG, fun H _ _ _ π _hπ Φ hΦ1 hΦG a₀ ↦ ?_⟩
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  choose φ hφ_ge hφ_norm using fun k : ℕ ↦ hfreq k
  have hex_vec (k : ℕ) : ∃ ξ : H, ‖ξ‖ = 1 ∧ ε / 2 ≤ ‖(Φ (φ k) (π a₀) - π a₀) ξ‖ := by
    have hne : Φ (φ k) (π a₀) - π a₀ ≠ 0 := by
      intro h0
      have hk := hφ_norm k
      rw [h0, norm_zero, dist_self] at hk
      linarith
    have hlt2 : ε / 2 < ‖Φ (φ k) (π a₀) - π a₀‖ := by
      have h1 : ε ≤ ‖Φ (φ k) (π a₀) - π a₀‖ := by simpa [dist_eq_norm] using hφ_norm k
      linarith
    by_contra hall
    push Not at hall
    have hbound : ‖Φ (φ k) (π a₀) - π a₀‖ ≤ ε / 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let u : H := (‖x‖⁻¹ : ℂ) • x
        have hu1 : ‖u‖ = 1 := by
          rw [norm_smul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg hx_pos.le, inv_mul_cancel₀ hx_pos.ne']
        have hu_lt := (hall u hu1).le
        calc ‖(Φ (φ k) (π a₀) - π a₀) x‖
            = ‖(Φ (φ k) (π a₀) - π a₀) ((‖x‖ : ℂ) • u)‖ := by
              congr 1; simp [u, smul_smul, Complex.ofReal_ne_zero.mpr hx_pos.ne']
          _ = ‖x‖ * ‖(Φ (φ k) (π a₀) - π a₀) u‖ := by
              rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
          _ ≤ ‖x‖ * (ε / 2) := mul_le_mul_of_nonneg_left hu_lt hx_pos.le
          _ = ε / 2 * ‖x‖ := mul_comm _ _
    linarith
  choose ξ hξ_norm hξ_lb using hex_vec
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU_le : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  obtain ⟨ω, hω_tendsto⟩ := ultrafilterVectorStateWithSpec U ξ hξ_norm
  let π_seq : A →⋆ₐ[ℂ] (ℕ →ᵇ (H →L[ℂ] H)) :=
    { toFun := fun a ↦ BoundedContinuousFunction.const ℕ (π a)
      map_one' := by apply BoundedContinuousFunction.ext; intro k; simp
      map_mul' := fun a b ↦ by apply BoundedContinuousFunction.ext; intro k; simp [map_mul]
      map_zero' := by apply BoundedContinuousFunction.ext; intro k; simp
      map_add' := fun a b ↦ by apply BoundedContinuousFunction.ext; intro k; simp [map_add]
      commutes' := fun c ↦ by
        apply BoundedContinuousFunction.ext; intro k
        simp [Algebra.algebraMap_eq_smul_one]
      map_star' := fun a ↦ by
        apply BoundedContinuousFunction.ext; intro k
        change π (star a) = star (π a)
        exact map_star π a }
  let Φ_seq := ucpSeqMap π Φ hΦ1 φ
  have hΦ_seq1 : Φ_seq 1 = 1 := by
    apply BoundedContinuousFunction.ext; intro k
    change Φ (φ k) (π 1) = 1
    rw [map_one, hΦ1 (φ k)]
  have hφ_tendsto : Tendsto φ atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ hk.trans (hφ_ge k)⟩
  have h_omega_zero (g : A) (hg : g ∈ G) (T₁ T₂ : ℕ →ᵇ (H →L[ℂ] H)) :
      ω (star T₁ * (Φ_seq g - π_seq g) * T₂) = 0 := by
    have htend : Tendsto (fun k : ℕ ↦ ‖Φ (φ k) (π g) - π g‖) U (𝓝 0) :=
      ((hΦG g hg).comp hφ_tendsto).mono_left hU_le
    have hlim0 : Tendsto (fun k : ℕ ↦ ‖T₁‖ * ‖T₂‖ * ‖Φ (φ k) (π g) - π g‖) U (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := ‖T₁‖ * ‖T₂‖)).mul htend
    have hbound (k : ℕ) :
        ‖⟪ξ k, (star T₁ * (Φ_seq g - π_seq g) * T₂) k (ξ k)⟫_ℂ‖ ≤
          ‖T₁‖ * ‖T₂‖ * ‖Φ (φ k) (π g) - π g‖ := by
      have hk_op : (star T₁ * (Φ_seq g - π_seq g) * T₂) k =
          star (T₁ k) * (Φ (φ k) (π g) - π g) * T₂ k := rfl
      rw [hk_op]
      calc ‖⟪ξ k, (star (T₁ k) * (Φ (φ k) (π g) - π g) * T₂ k) (ξ k)⟫_ℂ‖
          ≤ ‖ξ k‖ * ‖(star (T₁ k) * (Φ (φ k) (π g) - π g) * T₂ k) (ξ k)‖ :=
            norm_inner_le_norm _ _
        _ = ‖(star (T₁ k) * (Φ (φ k) (π g) - π g) * T₂ k) (ξ k)‖ := by rw [hξ_norm k, one_mul]
        _ ≤ ‖star (T₁ k) * (Φ (φ k) (π g) - π g) * T₂ k‖ * ‖ξ k‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖star (T₁ k) * (Φ (φ k) (π g) - π g) * T₂ k‖ := by rw [hξ_norm k, mul_one]
        _ ≤ ‖star (T₁ k) * (Φ (φ k) (π g) - π g)‖ * ‖T₂ k‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖star (T₁ k)‖ * ‖Φ (φ k) (π g) - π g‖) * ‖T₂ k‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
        _ = ‖T₁ k‖ * ‖T₂ k‖ * ‖Φ (φ k) (π g) - π g‖ := by
            rw [norm_star]; ring
        _ ≤ ‖T₁‖ * ‖T₂‖ * ‖Φ (φ k) (π g) - π g‖ := by
            gcongr
            · exact BoundedContinuousFunction.norm_coe_le_norm T₁ k
            · exact BoundedContinuousFunction.norm_coe_le_norm T₂ k
    have hnorm_tend := tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim0)
    exact tendsto_nhds_unique (hω_tendsto (star T₁ * (Φ_seq g - π_seq g) * T₂)) hnorm_tend
  let _ : PartialOrder (ℕ →ᵇ (H →L[ℂ] H)) := CStarAlgebra.spectralOrder (ℕ →ᵇ (H →L[ℂ] H))
  have _ : StarOrderedRing (ℕ →ᵇ (H →L[ℂ] H)) :=
    @CStarAlgebra.spectralOrderedRing (ℕ →ᵇ (H →L[ℂ] H)) _
  have hD₀_zero : ω (star (Φ_seq a₀ - π_seq a₀) * (Φ_seq a₀ - π_seq a₀)) = 0 :=
    gns_ucp_contradiction h3 ω π_seq Φ_seq hΦ_seq1 h_omega_zero a₀
  let D₀ : ℕ →ᵇ (H →L[ℂ] H) := Φ_seq a₀ - π_seq a₀
  have hD₀_lb : (ε / 2) ^ 2 ≤ (ω (star D₀ * D₀)).re := by
    have ht := Complex.continuous_re.continuousAt.tendsto.comp (hω_tendsto (star D₀ * D₀))
    refine ge_of_tendsto' ht fun k ↦ ?_
    have hk_val : (⟪ξ k, (star D₀ * D₀) k (ξ k)⟫_ℂ).re = ‖D₀ k (ξ k)‖ ^ 2 := by
      have hk_op : (star D₀ * D₀) k = (D₀ k).adjoint.comp (D₀ k) := rfl
      rw [hk_op, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (D₀ k (ξ k))]
      norm_cast
    change (ε / 2) ^ 2 ≤ (⟪ξ k, (star D₀ * D₀) k (ξ k)⟫_ℂ).re
    rw [hk_val]
    have hD₀k : D₀ k = Φ (φ k) (π a₀) - π a₀ := rfl
    rw [hD₀k]
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr (hξ_lb k)
  change (ε / 2) ^ 2 ≤ (ω (star D₀ * D₀)).re at hD₀_lb
  change ω (star D₀ * D₀) = 0 at hD₀_zero
  rw [hD₀_zero, Complex.zero_re] at hD₀_lb
  nlinarith

/-- **Arveson's Hyperrigidity Characterization** (Theorem 1.2 (i)–(iii)):
for any nonempty subset `G` of a unital $C^*$-algebra `A`, the following are equivalent:
1. `G` is hyperrigid (`IsHyperrigid G`);
2. for every Hilbert space `H`, representation `π : A →⋆ₐ[ℂ] (H →L[ℂ] H)`, and sequence of UCP
   maps `Φ_n : A →CP (H →L[ℂ] H)`, `‖Φ_n g - π g‖ → 0` for all `g ∈ G` implies `‖Φ_n a - π a‖ → 0`
   for all `a : A`;
3. for every Hilbert space `H` and representation `π : A →⋆ₐ[ℂ] (H →L[ℂ] H)`, `π|_G` has the
   unique extension property (`HasUniqueExtensionProperty G π`). -/
theorem isHyperrigid_tfae {G : Set A} (hG : G.Nonempty) : List.TFAE
    [ IsHyperrigid G,
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Φ : ℕ → (A →CP (H →L[ℂ] H))),
        (∀ n, Φ n 1 = 1) →
        (∀ g ∈ G, Tendsto (fun n ↦ ‖Φ n g - π g‖) atTop (𝓝 0)) →
        ∀ a : A, Tendsto (fun n ↦ ‖Φ n a - π a‖) atTop (𝓝 0),
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)), HasUniqueExtensionProperty G π ] := by
  tfae_have 1 → 2 := fun h1 H _ _ _ π Φ hΦ1 hΦG a ↦
    hyperrigid_imp_ucp_norm_tendsto h1 H π Φ hΦ1 hΦG a
  tfae_have 2 → 3 := by
    intro h2 H _ _ _ π Φ hΦ1 hΦG a
    have hconst : ∀ g ∈ G, Tendsto (fun _ : ℕ ↦ ‖Φ g - π g‖) atTop (𝓝 0) := by
      intro g hg
      have h0 : (fun _ : ℕ ↦ ‖Φ g - π g‖) = fun _ ↦ (0 : ℝ) := by
        ext _; simp [hΦG g hg]
      rw [h0]
      exact tendsto_const_nhds
    have hlim := h2 H π (fun _ ↦ Φ) (fun _ ↦ hΦ1) hconst a
    have h0 : ‖Φ a - π a‖ = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  tfae_have 3 → 1 := fun h3 ↦ hyperrigid_of_uniqueExtensionProperty hG h3
  tfae_finish

/-- Equivalence between `IsHyperrigid G` and the unique extension property for all
representations. -/
theorem isHyperrigid_iff_uniqueExtensionProperty {G : Set A} (hG : G.Nonempty) :
    IsHyperrigid G ↔
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)), HasUniqueExtensionProperty G π :=
  (isHyperrigid_tfae hG).out 1 3

/-- A hyperrigid subset satisfies the unique extension property for every unital
$\star$-representation on a Hilbert space `H : Type v` in **any** universe `v`. -/
theorem IsHyperrigid.hasUniqueExtensionProperty {G : Set A} (hG : IsHyperrigid G)
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    HasUniqueExtensionProperty G π :=
  hasUniqueExtensionProperty_of_forall_type_u
    ((isHyperrigid_iff_uniqueExtensionProperty hG.nonempty).mp hG) π

end ArvesonTheorem

section Witnesses

universe u

/-- Positive witness: `Set.univ` is hyperrigid in every unital $C^*$-algebra. -/
theorem isHyperrigid_univ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    IsHyperrigid (Set.univ : Set A) := by
  rw [isHyperrigid_iff_uniqueExtensionProperty Set.univ_nonempty]
  intro H _ _ _ π Φ _ hΦG a
  exact hΦG a (Set.mem_univ a)

/-- Negative witness: `{(1 : ℂ × ℂ)}` is not hyperrigid in `ℂ × ℂ`. -/
theorem not_isHyperrigid_singleton_one :
    ¬ IsHyperrigid ({(1 : ℂ × ℂ)} : Set (ℂ × ℂ)) := by
  intro hG
  rw [isHyperrigid_iff_uniqueExtensionProperty (Set.singleton_nonempty _)] at hG
  let π : (ℂ × ℂ) →⋆ₐ[ℂ] (ℂ →L[ℂ] ℂ) :=
    { toFun := fun p ↦ p.1 • (1 : ℂ →L[ℂ] ℂ)
      map_one' := by simp
      map_mul' := fun p q ↦ by ext; simp [mul_smul, mul_comm]
      map_zero' := by simp
      map_add' := fun p q ↦ by simp [add_smul]
      commutes' := fun c ↦ by simp [Algebra.algebraMap_eq_smul_one]
      map_star' := fun p ↦ by
        rw [star_smul, star_one]; rfl }
  let π₂ : (ℂ × ℂ) →⋆ₐ[ℂ] (ℂ →L[ℂ] ℂ) :=
    { toFun := fun p ↦ p.2 • (1 : ℂ →L[ℂ] ℂ)
      map_one' := by simp
      map_mul' := fun p q ↦ by ext; simp [mul_smul, mul_comm]
      map_zero' := by simp
      map_add' := fun p q ↦ by simp [add_smul]
      commutes' := fun c ↦ by simp [Algebra.algebraMap_eq_smul_one]
      map_star' := fun p ↦ by
        rw [star_smul, star_one]; rfl }
  let Φ : (ℂ × ℂ) →CP (ℂ →L[ℂ] ℂ) :=
    CompletelyPositiveMapClass.toCompletelyPositiveLinearMap π₂
  have hΦ1 : Φ 1 = 1 := by
    change π₂ 1 = 1
    exact map_one π₂
  have hΦG : ∀ g ∈ ({(1 : ℂ × ℂ)} : Set (ℂ × ℂ)), Φ g = π g := by
    rintro g rfl
    change π₂ 1 = π 1
    simp [π, π₂]
  have heq := congrArg (fun T : ℂ →L[ℂ] ℂ ↦ T 1) (hG ℂ π Φ hΦ1 hΦG (1, 0))
  change π₂ (1, 0) 1 = π (1, 0) 1 at heq
  simp [π, π₂] at heq

end Witnesses

end Papers.arxiv_2501_04709
