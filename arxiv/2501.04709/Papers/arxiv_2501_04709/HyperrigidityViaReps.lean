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

public import Papers.arxiv_2501_04709.KleskiTheorem
public import Papers.arxiv_2501_04709.DirectSumShift

import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Hyperrigidity via Representations

Formalization of Section 2 and Theorem 2.1 (`\section{Hyperrigidity via representations}`,
`main.tex`) of `arXiv:2501.04709`:
for any nonempty subset `G` of a unital separable $C^*$-algebra `A`, `G` is hyperrigid if and
only if for every complex Hilbert space `H` and all unital $\star$-representations
`π, π_n : A →⋆ₐ[ℂ] (H →L[ℂ] H)` ($n \in \mathbb{N}$), weak-operator convergence
$\mathrm{(wot)}\lim_{n \to \infty} \pi_n(g) = \pi(g)$ for all $g \in G$ implies
strong-operator convergence $\mathrm{(sot)}\lim_{n \to \infty} \pi_n(a) = \pi(a)$ for all
$a \in A$.

## Main declarations

- `Papers.arxiv_2501_04709.IsHyperrigid.forall_rep_tendsto_sot_of_tendsto_wot`
- `Papers.arxiv_2501_04709.isHyperrigid_iff_forall_rep_tendsto_sot_of_tendsto_wot`
- `Papers.arxiv_2501_04709.isHyperrigid_tfae_representations`

## Source correspondence

- `main.tex` (`\section{Hyperrigidity via representations}`):
  - Theorem 2.1: `IsHyperrigid.forall_rep_tendsto_sot_of_tendsto_wot`,
    `isHyperrigid_iff_forall_rep_tendsto_sot_of_tendsto_wot`,
    `isHyperrigid_tfae_representations`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped ComplexOrder CStarAlgebra ENNReal InnerProductSpace lp

namespace Papers.arxiv_2501_04709

section DirectSumHelpers

private noncomputable def repInlCLM (H K : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    H →L[ℂ] WithLp 2 (H × K) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (x, 0)
      map_add' := fun _ _ ↦ WithLp.ofLp_injective (p := 2) (by simp [WithLp.ofLp_add])
      map_smul' := fun _ _ ↦ WithLp.ofLp_injective (p := 2) (by simp [WithLp.ofLp_smul]) }
    1
    (fun x ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
      simp)

private noncomputable def repInrCLM (H K : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    K →L[ℂ] WithLp 2 (H × K) :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ WithLp.toLp 2 (0, y)
      map_add' := fun _ _ ↦ WithLp.ofLp_injective (p := 2) (by simp [WithLp.ofLp_add])
      map_smul' := fun _ _ ↦ WithLp.ofLp_injective (p := 2) (by simp [WithLp.ofLp_smul]) }
    1
    (fun y ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
      simp)

private lemma repInl_apply {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (x : H) :
    repInlCLM H K x = WithLp.toLp 2 (x, 0) := rfl

private lemma repInr_apply {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (y : K) :
    repInrCLM H K y = WithLp.toLp 2 (0, y) := rfl

private lemma adjoint_repInlCLM {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (w : WithLp 2 (H × K)) :
    (repInlCLM H K).adjoint w = w.ofLp.1 := by
  apply ext_inner_left ℂ; intro u
  rw [ContinuousLinearMap.adjoint_inner_right, repInl_apply, WithLp.prod_inner_apply]
  simp

private lemma adjoint_repInrCLM {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (w : WithLp 2 (H × K)) :
    (repInrCLM H K).adjoint w = w.ofLp.2 := by
  apply ext_inner_left ℂ; intro v
  rw [ContinuousLinearMap.adjoint_inner_right, repInr_apply, WithLp.prod_inner_apply]
  simp

private noncomputable def repProdUCP {A H K : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Φ : A →CP (H →L[ℂ] H)) (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    A →CP (WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)) :=
  let iH := repInlCLM H K
  let iK := repInrCLM H K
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
      have heq : M.map lin = M.map c1 + M.map c2 := Matrix.ext fun p q ↦ by
        have h1 : (D.op.comp iH.adjoint).adjoint.comp
            ((D.rep (M p q)).comp (D.op.comp iH.adjoint)) =
            iH.comp ((Φ (M p q)).comp iH.adjoint) := by
          ext v
          simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
            ContinuousLinearMap.comp_apply]
          exact congrArg iH (D.op_adjoint_apply_rep_op (M p q) (iH.adjoint v))
        have h2 : iK.adjoint.adjoint.comp ((σ (M p q)).comp iK.adjoint) =
            iK.comp ((σ (M p q)).comp iK.adjoint) := by
          rw [ContinuousLinearMap.adjoint_adjoint]
        change iH.comp ((Φ (M p q)).comp iH.adjoint) + iK.comp ((σ (M p q)).comp iK.adjoint) =
          (D.op.comp iH.adjoint).adjoint.comp ((D.rep (M p q)).comp (D.op.comp iH.adjoint)) +
            iK.adjoint.adjoint.comp ((σ (M p q)).comp iK.adjoint)
        rw [h1, h2]
      rw [heq]
      exact add_nonneg (c1.map_cstarMatrix_nonneg' k M hM) (c2.map_cstarMatrix_nonneg' k M hM) }

private noncomputable def repProdStarAlgHom {A H K : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    A →⋆ₐ[ℂ] (WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)) where
  toFun a := (repProdUCP (π : A →CP (H →L[ℂ] H)) σ) a
  map_one' := by
    ext w
    change ((repInlCLM H K).comp ((π 1).comp (repInlCLM H K).adjoint) +
      (repInrCLM H K).comp ((σ 1).comp (repInrCLM H K).adjoint)) w = w
    apply WithLp.ofLp_injective (p := 2)
    simp only [add_apply, ContinuousLinearMap.comp_apply, map_one, one_apply_eq_self,
      adjoint_repInlCLM, adjoint_repInrCLM, repInl_apply, repInr_apply,
      WithLp.ofLp_add, Prod.mk_add_mk, add_zero, zero_add]
  map_mul' a b := by
    ext w
    change ((repInlCLM H K).comp ((π (a * b)).comp (repInlCLM H K).adjoint) +
        (repInrCLM H K).comp ((σ (a * b)).comp (repInrCLM H K).adjoint)) w =
      (((repInlCLM H K).comp ((π a).comp (repInlCLM H K).adjoint) +
          (repInrCLM H K).comp ((σ a).comp (repInrCLM H K).adjoint)) *
        ((repInlCLM H K).comp ((π b).comp (repInlCLM H K).adjoint) +
          (repInrCLM H K).comp ((σ b).comp (repInrCLM H K).adjoint))) w
    apply WithLp.ofLp_injective (p := 2)
    simp only [add_apply, mul_apply_eq_comp, ContinuousLinearMap.comp_apply, map_mul,
      adjoint_repInlCLM, adjoint_repInrCLM, repInl_apply, repInr_apply,
      WithLp.ofLp_add, Prod.mk_add_mk, add_zero, zero_add]
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' c := by
    ext w
    change ((repInlCLM H K).comp ((π (algebraMap ℂ A c)).comp (repInlCLM H K).adjoint) +
        (repInrCLM H K).comp ((σ (algebraMap ℂ A c)).comp (repInrCLM H K).adjoint)) w =
      (algebraMap ℂ (WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)) c) w
    apply WithLp.ofLp_injective (p := 2)
    simp only [add_apply, ContinuousLinearMap.comp_apply, Algebra.algebraMap_eq_smul_one,
      map_smul, map_one, smul_apply, one_apply_eq_self,
      adjoint_repInlCLM, adjoint_repInrCLM, repInl_apply, repInr_apply,
      WithLp.ofLp_add, WithLp.ofLp_smul]
    ext <;> simp
  map_star' a := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    change (repInlCLM H K).comp ((π (star a)).comp (repInlCLM H K).adjoint) +
        (repInrCLM H K).comp ((σ (star a)).comp (repInrCLM H K).adjoint) =
      ((repInlCLM H K).comp ((π a).comp (repInlCLM H K).adjoint) +
        (repInrCLM H K).comp ((σ a).comp (repInrCLM H K).adjoint)).adjoint
    simp only [map_star, ContinuousLinearMap.star_eq_adjoint, map_add,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.comp_assoc]

private lemma separableSpace_withLpProd (H K : Type*)
    [NormedAddCommGroup H] [TopologicalSpace.SeparableSpace H]
    [NormedAddCommGroup K] [TopologicalSpace.SeparableSpace K] :
    TopologicalSpace.SeparableSpace (WithLp 2 (H × K)) := by
  have hcont : Continuous (fun p : H × K ↦ WithLp.toLp 2 p) := by
    rw [Metric.continuous_iff]
    intro p ε hε
    refine ⟨ε / 2, half_pos hε, fun q hq ↦ ?_⟩
    rw [dist_eq_norm] at hq ⊢
    have hsub : WithLp.toLp 2 q - WithLp.toLp 2 p = WithLp.toLp 2 (q - p) :=
      WithLp.ofLp_injective (p := 2) rfl
    rw [hsub, ← sq_lt_sq₀ (norm_nonneg _) hε.le, WithLp.prod_norm_sq_eq_of_L2]
    have h1 : ‖(WithLp.toLp 2 (q - p)).fst‖ ≤ ‖q - p‖ := norm_fst_le (q - p)
    have h2 : ‖(WithLp.toLp 2 (q - p)).snd‖ ≤ ‖q - p‖ := norm_snd_le (q - p)
    nlinarith [norm_nonneg (WithLp.toLp 2 (q - p)).fst,
      norm_nonneg (WithLp.toLp 2 (q - p)).snd, norm_nonneg (q - p)]
  have hsurj : Function.Surjective (fun p : H × K ↦ WithLp.toLp 2 p) :=
    fun w ↦ ⟨w.ofLp, rfl⟩
  exact hsurj.denseRange.separableSpace hcont

private theorem separableSpace_closure_span_countable {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S₀ : Set H} (hS₀ : S₀.Countable) :
    TopologicalSpace.SeparableSpace (Submodule.span ℂ S₀).topologicalClosure := by
  classical
  have hcnt : Countable S₀ := hS₀.to_subtype
  let qCoeff (q : ℚ × ℚ) : ℂ := (q.1 : ℂ) + (q.2 : ℂ) * Complex.I
  let linComb (k : ℕ) (f : Fin k → (ℚ × ℚ) × S₀) : H :=
    ∑ i : Fin k, qCoeff (f i).1 • ((f i).2 : H)
  let QSet : Set H := Set.range fun p : Σ k : ℕ, (Fin k → (ℚ × ℚ) × S₀) ↦ linComb p.1 p.2
  have hQ_sub : QSet ⊆ (Submodule.span ℂ S₀ : Set H) := by
    rintro _ ⟨⟨k, f⟩, rfl⟩
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (f i).2.2)
  have hQ_dense_span : ∀ x ∈ Submodule.span ℂ S₀, x ∈ closure QSet := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      refine subset_closure ⟨⟨1, fun _ ↦ ((1, 0), ⟨y, hy⟩)⟩, ?_⟩
      simp [linComb, qCoeff]
    | zero =>
      refine subset_closure ⟨⟨0, Fin.elim0⟩, ?_⟩
      simp [linComb]
    | add u v _ _ hu hv =>
      rw [Metric.mem_closure_iff] at hu hv ⊢
      intro ε hε
      obtain ⟨u', ⟨⟨k₁, f₁⟩, rfl⟩, hu'⟩ := hu (ε / 2) (half_pos hε)
      obtain ⟨v', ⟨⟨k₂, f₂⟩, rfl⟩, hv'⟩ := hv (ε / 2) (half_pos hε)
      let f : Fin (k₁ + k₂) → (ℚ × ℚ) × S₀ := Fin.append f₁ f₂
      refine ⟨linComb (k₁ + k₂) f, ⟨⟨k₁ + k₂, f⟩, rfl⟩, ?_⟩
      have heq : linComb (k₁ + k₂) f = linComb k₁ f₁ + linComb k₂ f₂ := by
        simp only [linComb, f, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
      rw [heq]
      exact (dist_add_add_le _ _ _ _).trans_lt (by linarith)
    | smul c u _ hu =>
      rw [Metric.mem_closure_iff] at hu ⊢
      intro ε hε
      have hq1 : ∃ q1 : ℚ, |(q1 : ℝ) - c.re| < ε / (4 * (‖u‖ + 1)) := by
        obtain ⟨r, ⟨q1, rfl⟩, hr⟩ := Metric.mem_closure_iff.mp
          ((Rat.denseRange_cast (𝕜 := ℝ)).closure_eq ▸ Set.mem_univ c.re)
          (ε / (4 * (‖u‖ + 1))) (by positivity)
        rw [Real.dist_eq, abs_sub_comm] at hr
        exact ⟨q1, hr⟩
      have hq2 : ∃ q2 : ℚ, |(q2 : ℝ) - c.im| < ε / (4 * (‖u‖ + 1)) := by
        obtain ⟨r, ⟨q2, rfl⟩, hr⟩ := Metric.mem_closure_iff.mp
          ((Rat.denseRange_cast (𝕜 := ℝ)).closure_eq ▸ Set.mem_univ c.im)
          (ε / (4 * (‖u‖ + 1))) (by positivity)
        rw [Real.dist_eq, abs_sub_comm] at hr
        exact ⟨q2, hr⟩
      obtain ⟨q1, hq1⟩ := hq1
      obtain ⟨q2, hq2⟩ := hq2
      let q : ℂ := qCoeff (q1, q2)
      have hqc_norm : ‖q - c‖ ≤ ε / (2 * (‖u‖ + 1)) := by
        have hre : (q - c).re = (q1 : ℝ) - c.re := by simp [q, qCoeff]
        have him : (q - c).im = (q2 : ℝ) - c.im := by simp [q, qCoeff]
        have hpos : (0 : ℝ) < ‖u‖ + 1 := by positivity
        calc ‖q - c‖ ≤ |(q - c).re| + |(q - c).im| := Complex.norm_le_abs_re_add_abs_im _
          _ = |(q1 : ℝ) - c.re| + |(q2 : ℝ) - c.im| := by rw [hre, him]
          _ ≤ ε / (4 * (‖u‖ + 1)) + ε / (4 * (‖u‖ + 1)) := add_le_add hq1.le hq2.le
          _ = ε / (2 * (‖u‖ + 1)) := by field_simp; ring
      obtain ⟨u', ⟨⟨k, f⟩, rfl⟩, hu'⟩ := hu (ε / (2 * (‖q‖ + 1))) (by positivity)
      let f' : Fin k → (ℚ × ℚ) × S₀ := fun i ↦
        ((q1 * (f i).1.1 - q2 * (f i).1.2, q1 * (f i).1.2 + q2 * (f i).1.1), (f i).2)
      refine ⟨linComb k f', ⟨⟨k, f'⟩, rfl⟩, ?_⟩
      have heq : linComb k f' = q • linComb k f := by
        simp only [linComb, f', Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul]
        congr 1
        dsimp only [q, qCoeff]
        simp only [Rat.cast_sub, Rat.cast_add, Rat.cast_mul]
        calc (((q1 : ℂ) * ↑(f i).1.1 - (q2 : ℂ) * ↑(f i).1.2) +
              ((q1 : ℂ) * ↑(f i).1.2 + (q2 : ℂ) * ↑(f i).1.1) * Complex.I)
            = ((q1 : ℂ) + (q2 : ℂ) * Complex.I) * ((↑(f i).1.1 : ℂ) + ↑(f i).1.2 * Complex.I) -
                (q2 : ℂ) * ↑(f i).1.2 * (Complex.I ^ 2 + 1) := by ring
          _ = ((q1 : ℂ) + (q2 : ℂ) * Complex.I) * ((↑(f i).1.1 : ℂ) + ↑(f i).1.2 * Complex.I) := by
                rw [Complex.I_sq]; ring
      rw [heq, dist_eq_norm]
      have hsplit : c • u - q • linComb k f = (c - q) • u + q • (u - linComb k f) := by
        rw [sub_smul, smul_sub]; abel
      rw [hsplit]
      calc ‖(c - q) • u + q • (u - linComb k f)‖
          ≤ ‖(c - q) • u‖ + ‖q • (u - linComb k f)‖ := norm_add_le _ _
        _ = ‖q - c‖ * ‖u‖ + ‖q‖ * ‖u - linComb k f‖ := by
            rw [norm_smul, norm_smul, norm_sub_rev]
        _ ≤ (ε / (2 * (‖u‖ + 1))) * ‖u‖ + ‖q‖ * (ε / (2 * (‖q‖ + 1))) := by
            gcongr
            simpa [dist_eq_norm] using hu'.le
        _ < ε / 2 + ε / 2 := by
            have h1 : (ε / (2 * (‖u‖ + 1))) * ‖u‖ < ε / 2 := by
              rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
              nlinarith [norm_nonneg u]
            have h2 : ‖q‖ * (ε / (2 * (‖q‖ + 1))) < ε / 2 := by
              rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
              nlinarith [norm_nonneg q]
            linarith
        _ = ε := add_halves ε
  let SubQ : Set (Submodule.span ℂ S₀).topologicalClosure :=
    Subtype.val ⁻¹' QSet
  have hSubQ_cnt : SubQ.Countable :=
    (Set.countable_range _).preimage Subtype.val_injective
  refine ⟨SubQ, hSubQ_cnt, ?_⟩
  rw [dense_iff_closure_eq]
  refine Set.eq_univ_of_univ_subset fun ⟨x, hx⟩ _ ↦ ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hx_cl : x ∈ closure (Submodule.span ℂ S₀ : Set H) := hx
  obtain ⟨y, hy_span, hy_dist⟩ := Metric.mem_closure_iff.mp hx_cl (ε / 2) (half_pos hε)
  obtain ⟨z, hzQ, hz_dist⟩ :=
    Metric.mem_closure_iff.mp (hQ_dense_span y hy_span) (ε / 2) (half_pos hε)
  refine ⟨⟨z, Submodule.le_topologicalClosure _ (hQ_sub hzQ)⟩, hzQ, ?_⟩
  change dist x z < ε
  exact (dist_triangle x y z).trans_lt (by linarith)

end DirectSumHelpers

section SeparableStinespringReduction

universe u

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Restriction of the Stinespring dilation of a UCP map `Φ : A →CP (L →L[ℂ] L)` on a separable
Hilbert space `L : Type u` (over separable `A`) to the closed cyclic subspace
`K_min = \overline{\mathrm{span}}\{\rho(a) V x : a \in A, x \in L\}` (`Type u`). -/
private theorem exists_separable_stinespringDilation
    [TopologicalSpace.SeparableSpace A]
    {L : Type u} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    [TopologicalSpace.SeparableSpace L]
    (Φ : A →CP (L →L[ℂ] L)) (hΦ1 : Φ 1 = 1) :
    ∃ (K_min : Type u) (_ : NormedAddCommGroup K_min) (_ : InnerProductSpace ℂ K_min)
      (_ : CompleteSpace K_min) (_ : TopologicalSpace.SeparableSpace K_min)
      (ρ_min : A →⋆ₐ[ℂ] (K_min →L[ℂ] K_min)) (V_min : L →L[ℂ] K_min),
      Isometry V_min ∧ V_min.adjoint.comp V_min = 1 ∧
        ∀ a : A, V_min.adjoint.comp ((ρ_min a).comp V_min) = Φ a := by
  classical
  let D := Φ.stinespringDilation
  have hD_iso : Isometry D.op := D.isometry_op_iff.mpr hΦ1
  obtain ⟨DA, hDA_cnt, hDA_dense⟩ := TopologicalSpace.exists_countable_dense A
  have hDA_sub : Countable DA := hDA_cnt.to_subtype
  obtain ⟨DL, hDL_cnt, hDL_dense⟩ := TopologicalSpace.exists_countable_dense L
  have hDL_sub : Countable DL := hDL_cnt.to_subtype
  let S₀ : Set D.Space := Set.range fun p : DA × DL ↦ D.rep (p.1 : A) (D.op (p.2 : L))
  have hS₀_cnt : S₀.Countable := Set.countable_range _
  let K_min : Submodule ℂ D.Space := (Submodule.span ℂ S₀).topologicalClosure
  have hK_closed : IsClosed (K_min : Set D.Space) := Submodule.isClosed_topologicalClosure _
  have hK_complete : CompleteSpace K_min := hK_closed.completeSpace_coe
  have hK_sep : TopologicalSpace.SeparableSpace K_min :=
    separableSpace_closure_span_countable hS₀_cnt
  have hrep_op_mem (a : A) (x : L) : D.rep a (D.op x) ∈ K_min := by
    change D.rep a (D.op x) ∈ (K_min : Set D.Space)
    rw [← hK_closed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨d₀, hd₀_mem, hd₀_dist⟩ := Metric.mem_closure_iff.mp
      (hDA_dense.closure_eq ▸ Set.mem_univ a) (ε / (2 * (‖x‖ + 1))) (by positivity)
    obtain ⟨y₀, hy₀_mem, hy₀_dist⟩ := Metric.mem_closure_iff.mp
      (hDL_dense.closure_eq ▸ Set.mem_univ x) (ε / (2 * (‖d₀‖ + 1))) (by positivity)
    let d : DA := ⟨d₀, hd₀_mem⟩
    let y : DL := ⟨y₀, hy₀_mem⟩
    refine ⟨D.rep (d : A) (D.op (y : L)),
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(d, y), rfl⟩), ?_⟩
    rw [dist_eq_norm]
    have hsplit : D.rep a (D.op x) - D.rep (d : A) (D.op (y : L)) =
        D.rep (a - (d : A)) (D.op x) + D.rep (d : A) (D.op (x - (y : L))) := by
      simp only [map_sub, sub_apply]; abel
    rw [hsplit]
    have h1 : ‖D.rep (a - (d : A)) (D.op x)‖ < ε / 2 := by
      calc ‖D.rep (a - (d : A)) (D.op x)‖
          ≤ ‖D.rep (a - (d : A))‖ * ‖D.op x‖ := (D.rep _).le_opNorm _
        _ ≤ ‖a - (d : A)‖ * ‖x‖ := by
            rw [hD_iso.norm_map_of_map_zero (map_zero D.op)]
            exact mul_le_mul_of_nonneg_right
              (NonUnitalStarAlgHom.norm_apply_le D.rep.toNonUnitalStarAlgHom _) (norm_nonneg x)
        _ ≤ (ε / (2 * (‖x‖ + 1))) * ‖x‖ := by
            gcongr; simpa [d, dist_eq_norm] using hd₀_dist.le
        _ < ε / 2 := by
            rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
            nlinarith [norm_nonneg x]
    have h2 : ‖D.rep (d : A) (D.op (x - (y : L)))‖ < ε / 2 := by
      calc ‖D.rep (d : A) (D.op (x - (y : L)))‖
          ≤ ‖D.rep (d : A)‖ * ‖D.op (x - (y : L))‖ := (D.rep _).le_opNorm _
        _ ≤ ‖(d : A)‖ * ‖x - (y : L)‖ := by
            rw [hD_iso.norm_map_of_map_zero (map_zero D.op)]
            exact mul_le_mul_of_nonneg_right
              (NonUnitalStarAlgHom.norm_apply_le D.rep.toNonUnitalStarAlgHom _) (norm_nonneg _)
        _ ≤ ‖d₀‖ * (ε / (2 * (‖d₀‖ + 1))) := by
            gcongr; simpa [y, dist_eq_norm] using hy₀_dist.le
        _ < ε / 2 := by
            rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
            nlinarith [norm_nonneg d₀]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hop_mem (x : L) : D.op x ∈ K_min := by
    simpa using hrep_op_mem 1 x
  have hK_inv (a : A) {z : D.Space} (hz : z ∈ K_min) : D.rep a z ∈ K_min := by
    have hsub : K_min ≤ K_min.comap (D.rep a).toLinearMap := by
      refine Submodule.topologicalClosure_minimal (Submodule.span ℂ S₀) ?_
        (hK_closed.preimage (D.rep a).continuous)
      rw [Submodule.span_le]
      rintro _ ⟨⟨d, y⟩, rfl⟩
      change D.rep a (D.rep (d : A) (D.op (y : L))) ∈ K_min
      rw [← mul_apply_eq_comp, ← map_mul]
      exact hrep_op_mem (a * (d : A)) (y : L)
    exact hsub hz
  let V_min : L →L[ℂ] K_min :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ ⟨D.op x, hop_mem x⟩
        map_add' := fun x y ↦ Subtype.ext (map_add D.op x y)
        map_smul' := fun c x ↦ Subtype.ext (map_smul D.op c x) }
      1
      (fun x ↦ by
        rw [one_mul]
        change ‖D.op x‖ ≤ ‖x‖
        rw [hD_iso.norm_map_of_map_zero (map_zero D.op)])
  have hV_iso : Isometry V_min :=
    AddMonoidHomClass.isometry_of_norm _ fun x ↦ hD_iso.norm_map_of_map_zero (map_zero D.op) x
  have hV_adj_comp : V_min.adjoint.comp V_min = 1 :=
    (ContinuousLinearMap.isometry_iff_adjoint_comp_self V_min).mp hV_iso
  let ρ_min : A →⋆ₐ[ℂ] (K_min →L[ℂ] K_min) :=
    { toFun := fun a ↦
        LinearMap.mkContinuous
          { toFun := fun z ↦ ⟨D.rep a (z : D.Space), hK_inv a z.2⟩
            map_add' := fun z₁ z₂ ↦ Subtype.ext (map_add (D.rep a) _ _)
            map_smul' := fun c z ↦ Subtype.ext (map_smul (D.rep a) c _) }
          ‖D.rep a‖
          (fun z ↦ (D.rep a).le_opNorm (z : D.Space))
      map_one' := by ext ⟨z, hz⟩; simp
      map_mul' := fun a b ↦ by
        ext ⟨z, hz⟩
        simp only [mul_apply_eq_comp, map_mul]
        rfl
      map_zero' := by ext ⟨z, hz⟩; simp
      map_add' := fun a b ↦ by
        ext ⟨z, hz⟩
        simp only [add_apply, map_add]
        rfl
      commutes' := fun c ↦ by
        ext ⟨z, hz⟩
        change (D.rep (algebraMap ℂ A c)) z = c • z
        rw [AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one]
        rfl
      map_star' := fun a ↦ by
        rw [ContinuousLinearMap.star_eq_adjoint]
        refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ ↦ ?_
        change ⟪D.rep (star a) z₁, z₂⟫_ℂ = ⟪z₁, D.rep a z₂⟫_ℂ
        rw [map_star, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_left] }
  have hcomp_min (a : A) : V_min.adjoint.comp ((ρ_min a).comp V_min) = Φ a := by
    ext x; apply ext_inner_left ℂ; intro u
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
    change ⟪D.op u, D.rep a (D.op x)⟫_ℂ = ⟪u, Φ.toLinearMap a x⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right, D.op_adjoint_apply_rep_op]
  exact ⟨K_min, inferInstance, inferInstance, hK_complete, hK_sep, ρ_min, V_min,
    hV_iso, hV_adj_comp, hcomp_min⟩

/-- Unitary identification of the dilation space with `H_inf := lp (fun _ : ℕ ↦ L) 2` such that
the isometric Stinespring embedding corresponds to coordinate-0 insertion `lp.single 2 0`. -/
private theorem exists_lpNat_stinespringDilation
    [TopologicalSpace.SeparableSpace A]
    {L : Type u} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    [TopologicalSpace.SeparableSpace L] (hL_inf : ¬ FiniteDimensional ℂ L)
    (σ : A →⋆ₐ[ℂ] (L →L[ℂ] L))
    (Φ : A →CP (L →L[ℂ] L)) (hΦ1 : Φ 1 = 1) :
    ∃ ρ : A →⋆ₐ[ℂ] (lp (fun _ : ℕ ↦ L) 2 →L[ℂ] lp (fun _ : ℕ ↦ L) 2),
      ∀ (a : A) (u w : L),
        ⟪lp.single (E := fun _ : ℕ ↦ L) 2 0 u,
          ρ a (lp.single (E := fun _ : ℕ ↦ L) 2 0 w)⟫_ℂ = ⟪u, Φ a w⟫_ℂ := by
  have : Nontrivial L := by
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    exact hL_inf inferInstance
  obtain ⟨K_min, _, _, _, hK_min_sep, ρ_min, V_min, hV_min_iso, hV_min_adj, hcomp_min⟩ :=
    exists_separable_stinespringDilation Φ hΦ1
  let K₁ := WithLp 2 (K_min × L)
  have hK₁_sep : TopologicalSpace.SeparableSpace K₁ := separableSpace_withLpProd K_min L
  let V₁ : L →L[ℂ] K₁ := (repInlCLM K_min L).comp V_min
  have hV₁_apply (x : L) : V₁ x = WithLp.toLp 2 (V_min x, 0) :=
    WithLp.ofLp_injective (p := 2) rfl
  have hV₁_adj_apply (w : K₁) : V₁.adjoint w = V_min.adjoint w.ofLp.1 := by
    apply ext_inner_left ℂ; intro x
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      hV₁_apply, WithLp.prod_inner_apply]
    simp
  have hV₁_adj_comp : V₁.adjoint.comp V₁ = 1 := by
    ext x
    rw [ContinuousLinearMap.comp_apply, hV₁_adj_apply, hV₁_apply, one_apply_eq_self]
    exact DFunLike.congr_fun hV_min_adj x
  have hV₁_iso : Isometry V₁ :=
    (ContinuousLinearMap.isometry_iff_adjoint_comp_self V₁).mpr hV₁_adj_comp
  let ρ₁ : A →⋆ₐ[ℂ] (K₁ →L[ℂ] K₁) := repProdStarAlgHom ρ_min σ
  have hcomp₁ (a : A) : V₁.adjoint.comp ((ρ₁ a).comp V₁) = Φ a := by
    ext x
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hV₁_adj_apply]
    have h1 : (ρ₁ a (V₁ x)).ofLp.1 = ρ_min a (V_min x) := by
      rw [hV₁_apply]
      change ((repInlCLM K_min L).comp ((ρ_min a).comp (repInlCLM K_min L).adjoint) +
          (repInrCLM K_min L).comp ((σ a).comp (repInrCLM K_min L).adjoint))
        (WithLp.toLp 2 (V_min x, 0)) |>.ofLp.1 = ρ_min a (V_min x)
      simp only [add_apply, ContinuousLinearMap.comp_apply, adjoint_repInlCLM, adjoint_repInrCLM,
        repInl_apply, repInr_apply, WithLp.ofLp_add, Prod.fst_add, add_zero]
    rw [h1]
    exact DFunLike.congr_fun (hcomp_min a) x
  let R : Submodule ℂ K₁ := LinearMap.range V₁.toLinearMap
  let M : Submodule ℂ K₁ := Rᗮ
  have hM_closed : IsClosed (M : Set K₁) := Submodule.isClosed_orthogonal R
  have hM_complete : CompleteSpace M := hM_closed.completeSpace_coe
  have hM_sep : TopologicalSpace.SeparableSpace M := inferInstance
  have hM_inf : ¬ FiniteDimensional ℂ M := by
    intro hfin
    let embM : L →ₗ[ℂ] M :=
      { toFun := fun y ↦ ⟨WithLp.toLp 2 (0, y), by
          rw [Submodule.mem_orthogonal]
          rintro _ ⟨x, rfl⟩
          change ⟪V₁ x, WithLp.toLp 2 (0, y)⟫_ℂ = 0
          rw [hV₁_apply, WithLp.prod_inner_apply]
          simp⟩
        map_add' := fun x y ↦ Subtype.ext (map_add (repInrCLM K_min L) x y)
        map_smul' := fun c y ↦ Subtype.ext (map_smul (repInrCLM K_min L) c y) }
    have hembM_inj : Function.Injective embM := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      have h0 := congrArg (fun z : M ↦ (z : K₁).ofLp.2) hy
      simpa [embM] using h0
    exact hL_inf (LinearEquiv.ofInjective embM hembM_inj).symm.finiteDimensional
  let H_inf := lp (fun _ : ℕ ↦ L) 2
  have hH_inf_sep : TopologicalSpace.SeparableSpace H_inf :=
    separableSpace_lp_countable (fun _ : ℕ ↦ L)
  have hH_inf_inf : ¬ FiniteDimensional ℂ H_inf := not_finiteDimensional_lp_nat L
  obtain ⟨eM⟩ := exists_linearIsometryEquiv_of_separable_infiniteDim M H_inf hM_inf hH_inf_inf
  have horth_inner (x : L) (z : M) : ⟪V₁ x, (z : K₁)⟫_ℂ = 0 := by
    have hz := z.2
    rw [Submodule.mem_orthogonal] at hz
    exact hz (V₁ x) ⟨x, rfl⟩
  have hadj_orth (z : M) : V₁.adjoint (z : K₁) = 0 := by
    apply ext_inner_left ℂ; intro x
    rw [ContinuousLinearMap.adjoint_inner_right, horth_inner x z, inner_zero_right]
  let eK_inv_lm : H_inf →ₗ[ℂ] K₁ :=
    { toFun := fun y ↦ V₁ (y 0) + (eM.symm (backShift y) : K₁)
      map_add' := fun y₁ y₂ ↦ by
        have h0 : (y₁ + y₂) 0 = y₁ 0 + y₂ 0 := rfl
        rw [h0, map_add]
        simp only [map_add, Submodule.coe_add]
        abel
      map_smul' := fun c y ↦ by
        have h0 : (c • y) 0 = c • y 0 := rfl
        rw [h0, map_smul]
        simp only [map_smul, RingHom.id_apply, Submodule.coe_smul_of_tower]
        rw [smul_add] }
  have heK_inv_norm (y : H_inf) : ‖eK_inv_lm y‖ = ‖y‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have horth0 : (⟪V₁ (y 0), (eM.symm (backShift y) : K₁)⟫_ℂ).re = 0 := by
      rw [horth_inner (y 0) (eM.symm (backShift y)), Complex.zero_re]
    have hpyth : ‖eK_inv_lm y‖ ^ 2 =
        ‖V₁ (y 0)‖ ^ 2 + ‖(eM.symm (backShift y) : K₁)‖ ^ 2 := by
      change ‖V₁ (y 0) + (eM.symm (backShift y) : K₁)‖ ^ 2 = _
      rw [norm_add_sq (𝕜 := ℂ)]
      simp only [RCLike.re_to_complex, horth0]
      ring
    have hcoe_norm : ‖(eM.symm (backShift y) : K₁)‖ = ‖eM.symm (backShift y)‖ := rfl
    rw [hpyth, hV₁_iso.norm_map_of_map_zero (map_zero V₁), hcoe_norm, eM.symm.norm_map]
    have hback_sq : ‖backShift y‖ ^ 2 = ∑' n : ℕ, ‖y (n + 1)‖ ^ 2 := by
      have h1 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (backShift y)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1
      rw [h1]
      rfl
    have hy_sq : ‖y‖ ^ 2 = ∑' n : ℕ, ‖y n‖ ^ 2 := by
      have h1 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) y
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1
      exact h1
    have hsum : Summable (fun n : ℕ ↦ ‖y n‖ ^ 2) := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
        (lp.memℓp y).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    rw [hback_sq, hy_sq, hsum.tsum_eq_zero_add]
  let eK_inv_li : H_inf →ₗᵢ[ℂ] K₁ :=
    { toLinearMap := eK_inv_lm
      norm_map' := heK_inv_norm }
  have heK_inv_surj : Function.Surjective eK_inv_li := by
    intro w
    have hw_orth : w - V₁ (V₁.adjoint w) ∈ M := by
      rw [Submodule.mem_orthogonal]
      rintro _ ⟨x, rfl⟩
      change ⟪V₁ x, w - V₁ (V₁.adjoint w)⟫_ℂ = 0
      rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.comp_apply V₁.adjoint V₁, hV₁_adj_comp, one_apply_eq_self, sub_self]
    let z : M := ⟨w - V₁ (V₁.adjoint w), hw_orth⟩
    let y : H_inf := lp.single (E := fun _ : ℕ ↦ L) 2 0 (V₁.adjoint w) + unilateralShift (eM z)
    refine ⟨y, ?_⟩
    have hy0 : y 0 = V₁.adjoint w := by
      simp [y, lp.single_apply]
    have hback_y : backShift y = eM z := by
      apply lp.ext; ext n
      have h1 : backShift y n = y (n + 1) := rfl
      rw [h1]
      simp [y, lp.single_apply]
    change V₁ (y 0) + (eM.symm (backShift y) : K₁) = w
    rw [hy0, hback_y, eM.symm_apply_apply]
    simp [z]
  let eK : K₁ ≃ₗᵢ[ℂ] H_inf := (LinearIsometryEquiv.ofSurjective eK_inv_li heK_inv_surj).symm
  have heK_V₁ (x : L) : eK (V₁ x) = lp.single (E := fun _ : ℕ ↦ L) 2 0 x := by
    apply (LinearIsometryEquiv.ofSurjective eK_inv_li heK_inv_surj).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    change V₁ x = V₁ ((lp.single (E := fun _ : ℕ ↦ L) 2 0 x) 0) +
      (eM.symm (backShift (lp.single (E := fun _ : ℕ ↦ L) 2 0 x)) : K₁)
    have h0 : (lp.single (E := fun _ : ℕ ↦ L) 2 0 x) 0 = x := by simp [lp.single_apply]
    have hb : backShift (lp.single (E := fun _ : ℕ ↦ L) 2 0 x) = 0 := by
      apply lp.ext; ext n
      have h1 : backShift (lp.single (E := fun _ : ℕ ↦ L) 2 0 x) n =
          lp.single (E := fun _ : ℕ ↦ L) 2 0 x (n + 1) := rfl
      rw [h1]
      simp [lp.single_apply]
    rw [h0, hb, map_zero, Submodule.coe_zero, add_zero]
  let ρ : A →⋆ₐ[ℂ] (H_inf →L[ℂ] H_inf) :=
    { toFun := fun a ↦ eK.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((ρ₁ a).comp eK.symm.toContinuousLinearEquiv.toContinuousLinearMap)
      map_one' := by ext y; simp
      map_mul' := fun a b ↦ by ext y; simp [map_mul]
      map_zero' := by ext y; simp
      map_add' := fun a b ↦ by ext y; simp [map_add]
      commutes' := fun c ↦ by ext y; simp [Algebra.algebraMap_eq_smul_one]
      map_star' := fun a ↦ by
        rw [ContinuousLinearMap.star_eq_adjoint]
        refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ ?_
        change ⟪eK (ρ₁ (star a) (eK.symm x)), y⟫_ℂ = ⟪x, eK (ρ₁ a (eK.symm y))⟫_ℂ
        conv_lhs => rw [← eK.apply_symm_apply y]
        rw [eK.inner_map_map, map_star, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_left]
        conv_rhs => rw [← eK.apply_symm_apply x]
        rw [eK.inner_map_map] }
  refine ⟨ρ, fun a u w ↦ ?_⟩
  have h1 : ρ a (lp.single (E := fun _ : ℕ ↦ L) 2 0 w) = eK (ρ₁ a (V₁ w)) := by
    simp [ρ, ← heK_V₁ w]
  rw [← heK_V₁ u, h1, eK.inner_map_map, ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.comp_apply V₁.adjoint (ρ₁ a),
    ← ContinuousLinearMap.comp_apply (V₁.adjoint.comp (ρ₁ a)) V₁,
    ContinuousLinearMap.comp_assoc, hcomp₁ a]

end SeparableStinespringReduction

section MainTheorem

universe u v

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Forward Direction of Theorem 2.1**: if `G ⊆ A` is hyperrigid and `A` is separable, then for
every complex Hilbert space `H : Type v` (in any universe) and all unital $\star$-representations
`π, π_n : A →⋆ₐ[ℂ] (H →L[ℂ] H)`, weak-operator convergence
`WOT-lim_{n → ∞} π_n(g) = π(g)` for all `g ∈ G` implies strong-operator convergence
`SOT-lim_{n → ∞} π_n(a) = π(a)` for all `a : A`. -/
theorem IsHyperrigid.forall_rep_tendsto_sot_of_tendsto_wot
    [TopologicalSpace.SeparableSpace A] {G : Set A} (hG : IsHyperrigid G)
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (πs : ℕ → (A →⋆ₐ[ℂ] (H →L[ℂ] H)))
    (hπG : ∀ g ∈ G, Tendsto (fun n ↦ ContinuousLinearMapWOT.ofCLM (πs n g)) atTop
      (𝓝 (ContinuousLinearMapWOT.ofCLM (π g))))
    (a : A) (ξ : H) :
    Tendsto (fun n ↦ πs n a ξ) atTop (𝓝 (π a ξ)) :=
  hG.forall_ucp_tendsto_sot_of_tendsto_wot π
    (fun n ↦ (πs n : A →CP (H →L[ℂ] H))) (fun n ↦ map_one (πs n)) hπG a ξ

/-- **Hyperrigidity via Representations** (Theorem 2.1, `main.tex`):
suppose `G` is a nonempty subset of a unital separable $C^*$-algebra `A`. Then `G` is hyperrigid if
and only if for every complex Hilbert space `H` and all unital $\star$-representations
`π, π_n : A →⋆ₐ[ℂ] (H →L[ℂ] H)` ($n \in \mathbb{N}$), weak-operator convergence
`WOT-lim_{n → ∞} π_n(g) = π(g)` for all `g ∈ G` implies strong-operator convergence
`SOT-lim_{n → ∞} π_n(a) = π(a)` for all `a : A`. -/
theorem isHyperrigid_iff_forall_rep_tendsto_sot_of_tendsto_wot
    [TopologicalSpace.SeparableSpace A] {G : Set A} (hG : G.Nonempty) :
    IsHyperrigid G ↔
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (πs : ℕ → (A →⋆ₐ[ℂ] (H →L[ℂ] H))),
        (∀ g ∈ G, Tendsto (fun n ↦ ContinuousLinearMapWOT.ofCLM (πs n g)) atTop
          (𝓝 (ContinuousLinearMapWOT.ofCLM (π g)))) →
        ∀ (a : A) (ξ : H), Tendsto (fun n ↦ πs n a ξ) atTop (𝓝 (π a ξ)) := by
  refine ⟨fun h1 H _ _ _ π πs hπG a ξ ↦ h1.forall_rep_tendsto_sot_of_tendsto_wot π πs hπG a ξ,
    fun hrep ↦ ?_⟩
  rw [isHyperrigid_iff_uniqueExtensionProperty hG]
  refine fun H _ _ _ π ↦
    hasUniqueExtensionProperty_of_forall_separable_type_u (fun H' _ _ _ _ π' Φ hΦ1 hΦG a ↦ ?_) π
  by_cases hA_nt : Nontrivial A
  · obtain ⟨L, _, _, _, hL_sep, hL_inf, σ, _hσ_inj⟩ :=
      exists_faithful_rep_separable_infiniteDim (A := A)
    have : Nontrivial L := by
      by_contra hnt
      rw [not_nontrivial_iff_subsingleton] at hnt
      exact hL_inf inferInstance
    let H₁ := WithLp 2 (H' × L)
    have hH₁_sep : TopologicalSpace.SeparableSpace H₁ := separableSpace_withLpProd H' L
    have hH₁_inf : ¬ FiniteDimensional ℂ H₁ := by
      intro hfin
      let embR : L →ₗ[ℂ] H₁ := (repInrCLM H' L).toLinearMap
      have hembR_inj : Function.Injective embR := by
        rw [injective_iff_map_eq_zero]
        intro y hy
        have h0 := congrArg (fun w : H₁ ↦ w.ofLp.2) hy
        simpa [embR, repInrCLM] using h0
      exact hL_inf (LinearEquiv.ofInjective embR hembR_inj).symm.finiteDimensional
    obtain ⟨eH⟩ := exists_linearIsometryEquiv_of_separable_infiniteDim H₁ L hH₁_inf hL_inf
    let π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁) := repProdStarAlgHom π' σ
    let Φ₁ : A →CP (H₁ →L[ℂ] H₁) := repProdUCP Φ σ
    let πL : A →⋆ₐ[ℂ] (L →L[ℂ] L) :=
      { toFun := fun b ↦ eH.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((π₁ b).comp eH.symm.toContinuousLinearEquiv.toContinuousLinearMap)
        map_one' := by ext y; simp
        map_mul' := fun b₁ b₂ ↦ by ext y; simp [map_mul]
        map_zero' := by ext y; simp
        map_add' := fun b₁ b₂ ↦ by ext y; simp [map_add]
        commutes' := fun c ↦ by ext y; simp [Algebra.algebraMap_eq_smul_one]
        map_star' := fun b ↦ by
          rw [ContinuousLinearMap.star_eq_adjoint]
          refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ ?_
          change ⟪eH (π₁ (star b) (eH.symm x)), y⟫_ℂ = ⟪x, eH (π₁ b (eH.symm y))⟫_ℂ
          conv_lhs => rw [← eH.apply_symm_apply y]
          rw [eH.inner_map_map, map_star, ContinuousLinearMap.star_eq_adjoint,
            ContinuousLinearMap.adjoint_inner_left]
          conv_rhs => rw [← eH.apply_symm_apply x]
          rw [eH.inner_map_map] }
    let ΦL_lin : A →ₗ[ℂ] (L →L[ℂ] L) :=
      { toFun := fun b ↦ eH.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((Φ₁ b).comp eH.symm.toContinuousLinearEquiv.toContinuousLinearMap)
        map_add' := fun b₁ b₂ ↦ by ext y; simp [map_add]
        map_smul' := fun c b ↦ by ext y; simp [map_smul] }
    let ΦL : A →CP (L →L[ℂ] L) :=
      { toLinearMap := ΦL_lin
        map_cstarMatrix_nonneg' := fun k M hM ↦ by
          let U : L →L[ℂ] H₁ := eH.symm.toContinuousLinearEquiv.toContinuousLinearMap
          have hU_adj : U.adjoint = eH.toContinuousLinearEquiv.toContinuousLinearMap := by
            refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ ?_).symm
            change ⟪eH x, y⟫_ℂ = ⟪x, eH.symm y⟫_ℂ
            conv_lhs => rw [← eH.apply_symm_apply y]
            exact eH.inner_map_map x (eH.symm y)
          have heq : M.map ΦL_lin =
              (M.map Φ₁).map (CStarAlgebra.compressionLinearMap
                (NonUnitalStarAlgHom.id ℂ (H₁ →L[ℂ] H₁)) U) := by
            ext i j y
            change ΦL_lin (M i j) y = (U.adjoint.comp ((Φ₁ (M i j)).comp U)) y
            rw [hU_adj]
            rfl
          rw [heq]
          exact (CStarAlgebra.compressionCP
            (NonUnitalStarAlgHom.id ℂ (H₁ →L[ℂ] H₁)) U).map_cstarMatrix_nonneg'
            k (M.map Φ₁) (Φ₁.map_cstarMatrix_nonneg' k M hM) }
    have hΦL1 : ΦL 1 = 1 := by
      ext y
      have h1 : Φ₁ 1 = 1 := by
        ext w
        change ((repInlCLM H' L).comp ((Φ 1).comp (repInlCLM H' L).adjoint) +
          (repInrCLM H' L).comp ((σ 1).comp (repInrCLM H' L).adjoint)) w = w
        apply WithLp.ofLp_injective (p := 2)
        simp only [hΦ1, map_one, add_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self,
          adjoint_repInlCLM, adjoint_repInrCLM, repInl_apply, repInr_apply,
          WithLp.ofLp_add, Prod.mk_add_mk, add_zero, zero_add]
      change eH (Φ₁ 1 (eH.symm y)) = y
      rw [h1, one_apply_eq_self, eH.apply_symm_apply]
    have hΦLG : ∀ g ∈ G, ΦL g = πL g := by
      intro g hg
      have hg1 : Φ₁ g = π₁ g := by
        ext w
        change ((repInlCLM H' L).comp ((Φ g).comp (repInlCLM H' L).adjoint) +
            (repInrCLM H' L).comp ((σ g).comp (repInrCLM H' L).adjoint)) w =
          ((repInlCLM H' L).comp ((π' g).comp (repInlCLM H' L).adjoint) +
            (repInrCLM H' L).comp ((σ g).comp (repInrCLM H' L).adjoint)) w
        rw [hΦG g hg]
      ext y
      change eH (Φ₁ g (eH.symm y)) = eH (π₁ g (eH.symm y))
      rw [hg1]
    obtain ⟨ρ, hρ_compress⟩ := exists_lpNat_stinespringDilation hL_inf σ ΦL hΦL1
    let H_inf := lp (fun _ : ℕ ↦ L) 2
    let π_seq : ℕ → (A →⋆ₐ[ℂ] (H_inf →L[ℂ] H_inf)) := shiftRepApprox ρ σ
    let π_lim : A →⋆ₐ[ℂ] (H_inf →L[ℂ] H_inf) := shiftRepLimit πL σ
    have h_inner_lim (b : A) (x y : H_inf) :
        ⟪x, π_lim b y⟫_ℂ =
          ⟪headProj x, lp.ampliation ℕ 2 (πL b) (headProj y)⟫_ℂ +
            ⟪x, ((1 - headProj (L := L)) * (lp.ampliation ℕ 2 (σ b))) y⟫_ℂ := by
      simp only [π_lim, mul_apply_eq_comp]
      rw [shiftRepLimit_apply, add_apply, inner_add_right]
      congr 1
      simp only [mul_apply_eq_comp]
      rw [← ContinuousLinearMap.adjoint_inner_right (headProj (L := L)), adjoint_headProj]
    have h_head_id (b : A) (x y : H_inf) :
        ⟪headProj x, ρ b (headProj y)⟫_ℂ = ⟪x 0, ΦL b (y 0)⟫_ℂ := by
      have hx : headProj x = lp.single (E := fun _ : ℕ ↦ L) 2 0 (x 0) := by
        apply lp.ext; ext n; rcases n with _ | k <;>
          simp [headProj_apply_zero, headProj_apply_succ, lp.single_apply]
      have hy : headProj y = lp.single (E := fun _ : ℕ ↦ L) 2 0 (y 0) := by
        apply lp.ext; ext n; rcases n with _ | k <;>
          simp [headProj_apply_zero, headProj_apply_succ, lp.single_apply]
      rw [hx, hy, hρ_compress]
    have h_head_pi (b : A) (x y : H_inf) :
        ⟪headProj x, lp.ampliation ℕ 2 (πL b) (headProj y)⟫_ℂ = ⟪x 0, πL b (y 0)⟫_ℂ := by
      rw [lp.inner_eq_tsum, tsum_eq_single 0]
      · simp [headProj_apply_zero, lp.ampliation_apply_apply]
      · intro n hn; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        simp [headProj_apply_succ]
    have hπ_seq_wot_G : ∀ g ∈ G,
        Tendsto (fun m ↦ ContinuousLinearMapWOT.ofCLM (π_seq m g)) atTop
          (𝓝 (ContinuousLinearMapWOT.ofCLM (π_lim g))) := by
      intro g hg
      rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
      intro y x
      change Tendsto (fun m ↦ ⟪x, π_seq m g y⟫_ℂ) atTop (𝓝 ⟪x, π_lim g y⟫_ℂ)
      have ht := tendsto_wot_shiftRepApprox ρ σ g x y
      rw [h_head_id g x y, hΦLG g hg] at ht
      rw [h_inner_lim g x y, h_head_pi g x y]
      exact ht
    have hπ_seq_sot := hrep H_inf π_lim π_seq hπ_seq_wot_G
    have hΦLa : ΦL a = πL a := by
      ext w; apply ext_inner_left ℂ; intro u
      let x0 : H_inf := lp.single (E := fun _ : ℕ ↦ L) 2 0 u
      let y0 : H_inf := lp.single (E := fun _ : ℕ ↦ L) 2 0 w
      have hlim_wot : Tendsto (fun m ↦ ⟪x0, π_seq m a y0⟫_ℂ) atTop (𝓝 ⟪x0, π_lim a y0⟫_ℂ) :=
        (continuous_const.inner continuous_id).tendsto (π_lim a y0) |>.comp (hπ_seq_sot a y0)
      have hlim_shift := tendsto_wot_shiftRepApprox ρ σ a x0 y0
      have heq_lim : ⟪x0, π_lim a y0⟫_ℂ =
          ⟪headProj x0, ρ a (headProj y0)⟫_ℂ +
            ⟪x0, ((1 - headProj (L := L)) * (lp.ampliation ℕ 2 (σ a))) y0⟫_ℂ :=
        tendsto_nhds_unique hlim_wot hlim_shift
      rw [h_inner_lim a x0 y0, h_head_id a x0 y0, h_head_pi a x0 y0] at heq_lim
      have hx0_0 : x0 0 = u := by simp [x0, lp.single_apply]
      have hy0_0 : y0 0 = w := by simp [y0, lp.single_apply]
      rw [hx0_0, hy0_0] at heq_lim
      exact (add_right_cancel heq_lim).symm
    ext ξ
    let w0 : H₁ := WithLp.toLp 2 (ξ, 0)
    have h1 := congrArg (fun T : L →L[ℂ] L ↦ (eH.symm (T (eH w0))).ofLp.1) hΦLa
    have hΦ_eval : (eH.symm (ΦL a (eH w0))).ofLp.1 = Φ a ξ := by
      have h2 : ΦL a (eH w0) = eH (Φ₁ a w0) := by
        change eH (Φ₁ a (eH.symm (eH w0))) = eH (Φ₁ a w0)
        rw [eH.symm_apply_apply]
      rw [h2, eH.symm_apply_apply]
      change ((repInlCLM H' L).comp ((Φ a).comp (repInlCLM H' L).adjoint) +
          (repInrCLM H' L).comp ((σ a).comp (repInrCLM H' L).adjoint)) w0 |>.ofLp.1 = Φ a ξ
      simp only [w0, add_apply, ContinuousLinearMap.comp_apply, adjoint_repInlCLM,
        adjoint_repInrCLM, repInl_apply, repInr_apply, WithLp.ofLp_add, Prod.fst_add, add_zero]
    have hπ_eval : (eH.symm (πL a (eH w0))).ofLp.1 = π' a ξ := by
      have h2 : πL a (eH w0) = eH (π₁ a w0) := by
        change eH (π₁ a (eH.symm (eH w0))) = eH (π₁ a w0)
        rw [eH.symm_apply_apply]
      rw [h2, eH.symm_apply_apply]
      change ((repInlCLM H' L).comp ((π' a).comp (repInlCLM H' L).adjoint) +
          (repInrCLM H' L).comp ((σ a).comp (repInrCLM H' L).adjoint)) w0 |>.ofLp.1 = π' a ξ
      simp only [w0, add_apply, ContinuousLinearMap.comp_apply, adjoint_repInlCLM,
        adjoint_repInrCLM, repInl_apply, repInr_apply, WithLp.ofLp_add, Prod.fst_add, add_zero]
    rwa [hΦ_eval, hπ_eval] at h1
  · have hsub : Subsingleton A := not_nontrivial_iff_subsingleton.mp hA_nt
    have ha1 : a = 1 := hsub.elim a 1
    rw [ha1, hΦ1, map_one]

/-- **Unified TFAE Characterization of Hyperrigidity for Separable $C^*$-Algebras**
(Theorems 1.2 and 2.1, `main.tex`):
when `A` is a unital separable $C^*$-algebra and `G ⊆ A` is nonempty, the following five
conditions are equivalent:
1. `G` is hyperrigid (`IsHyperrigid G`);
2. norm convergence for sequences of UCP maps `Φ_n : A →CP (H →L[ℂ] H)`;
3. the unique extension property `HasUniqueExtensionProperty G π` for all representations `π`;
4. weak-operator convergence on `G` implies strong-operator convergence on `A` for sequences of
   UCP maps `Φ_n : A →CP (H →L[ℂ] H)`;
5. weak-operator convergence on `G` implies strong-operator convergence on `A` for sequences of
   unital $\star$-representations `π_n : A →⋆ₐ[ℂ] (H →L[ℂ] H)`. -/
theorem isHyperrigid_tfae_representations
    [TopologicalSpace.SeparableSpace A] {G : Set A} (hG : G.Nonempty) : List.TFAE
    [ IsHyperrigid G,
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Φ : ℕ → (A →CP (H →L[ℂ] H))),
        (∀ n, Φ n 1 = 1) →
        (∀ g ∈ G, Tendsto (fun n ↦ ‖Φ n g - π g‖) atTop (𝓝 0)) →
        ∀ a : A, Tendsto (fun n ↦ ‖Φ n a - π a‖) atTop (𝓝 0),
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)), HasUniqueExtensionProperty G π,
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Φ : ℕ → (A →CP (H →L[ℂ] H))),
        (∀ n, Φ n 1 = 1) →
        (∀ g ∈ G, Tendsto (fun n ↦ ContinuousLinearMapWOT.ofCLM (Φ n g)) atTop
          (𝓝 (ContinuousLinearMapWOT.ofCLM (π g)))) →
        ∀ (a : A) (ξ : H), Tendsto (fun n ↦ Φ n a ξ) atTop (𝓝 (π a ξ)),
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (πs : ℕ → (A →⋆ₐ[ℂ] (H →L[ℂ] H))),
        (∀ g ∈ G, Tendsto (fun n ↦ ContinuousLinearMapWOT.ofCLM (πs n g)) atTop
          (𝓝 (ContinuousLinearMapWOT.ofCLM (π g)))) →
        ∀ (a : A) (ξ : H), Tendsto (fun n ↦ πs n a ξ) atTop (𝓝 (π a ξ)) ] := by
  have h1234 := isHyperrigid_tfae_of_separable hG
  have h12 := h1234.out 1 2
  have h23 := h1234.out 2 3
  have h34 := h1234.out 3 4
  have h15 := isHyperrigid_iff_forall_rep_tendsto_sot_of_tendsto_wot hG
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_have 3 ↔ 4 := h34
  tfae_have 1 ↔ 5 := h15
  tfae_finish

end MainTheorem

end Papers.arxiv_2501_04709
