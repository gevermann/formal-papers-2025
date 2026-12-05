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

public import Papers.arxiv_2508_13852.DeSitter
public import Papers.arxiv_2508_13852.LightConeConformal

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Submanifolds in the Standard De Sitter Light Cone `Λ⁺ ⊂ 𝕊_1^{n+2}` (`arXiv:2508.13852`, §6.2)

Conformal classification (`thm_6_1_deSitter_lightCone_conformal_hyperbolic`), canonical hyperbolic
embeddings `deSitterHypMap` (`ex_6_2_deSitterHypMap`, `ex_6_2_isSpacelikeIsometricImmersion`),
and global factorization (`cor_6_3_deSitter_lightCone_factorization`) for codimension-two
spacelike submanifolds factoring through `Λ⁺ ⊂ 𝕊_1^{n+2}` (Section 6.2, L1142–1204).
-/

public section

noncomputable section

open Bundle Filter Function Manifold MeasureTheory Module Set TauCeti TauCeti.Manifold
  TopologicalSpace
open scoped ContDiff EuclideanSpace InnerProductSpace Manifold TauCeti Topology

namespace Papers.arxiv_2508_13852

section DeSitterHyperbolicClassification

/-- **Theorem (`\label{hype:deSitter}`, L1142–1149)**: A complete connected spacelike
`n`-submanifold `ψ : S → Λ⁺ ⊂ 𝕊_1^{n+2}` whose radial coordinate `w = ψ_{n+2}` satisfies
`0 < w(p) ≤ C r(p) log r(p)` for large distance is conformally diffeomorphic to `ℍⁿ`. -/
theorem thm_6_1_deSitter_lightCone_conformal_hyperbolic
    (n : ℕ)
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S} [I_S.Boundaryless]
    {S : Type*} [MetricSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
    [RiemannianBundle (fun p : S ↦ TangentSpace I_S p)]
    [IsContMDiffRiemannianBundle I_S ∞ E_S (fun p : S ↦ TangentSpace I_S p)]
    [IsRiemannianManifold I_S S] [ConnectedSpace S] [CompleteSpace S]
    (hdim : Module.finrank ℝ E_S = n)
    {ψ : S → ℝ × EuclideanSpace ℝ (Fin (n + 2))}
    (hψ : IsSpacelikeIsometricImmersion I_S
      (minkowskiMetric (EuclideanSpace ℝ (Fin (n + 2)))) ψ)
    (hcone : ∀ p : S, ψ p ∈ deSitterLightConeStd n)
    (hw_pos : ∀ p : S, 0 < (ψ p).2 (Fin.last n).castSucc)
    (o : S) {C R₀ : ℝ} (hC : 0 < C) (hR₀ : 1 < R₀)
    (hbound : ∀ p : S, R₀ ≤ dist o p →
      (ψ p).2 (Fin.last n).castSucc ≤ C * dist o p * Real.log (dist o p)) :
    ∃ Φ : S ≃ₘ^∞⟮I_S, 𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯
        (HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n))),
      ∀ (p : S) (ξ₁ ξ₂ : TangentSpace I_S p),
        inner ℝ (mfderiv I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) Φ p ξ₁)
          (mfderiv I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) Φ p ξ₂) =
          ((ψ p).2 (Fin.last n).castSucc)⁻¹ ^ 2 * inner ℝ ξ₁ ξ₂ := by
  obtain ⟨hcone', hψ'⟩ := isSpacelikeIsometricImmersion_dropLastCoord hψ hcone
  have hw_eq : ∀ p : S,
      (dropLastCoord n (ψ p)).2 (Fin.last n) = (ψ p).2 (Fin.last n).castSucc := fun p ↦ by
    simp [dropLastCoord_snd]
  obtain ⟨Φ, hΦ⟩ := thm_4_3_lightCone_conformal_hyperbolic n hdim hψ' hcone' (Fin.last n)
    (fun p ↦ (hw_eq p).symm ▸ hw_pos p) o hC hR₀ (fun p hp ↦ (hw_eq p).symm ▸ hbound p hp)
  exact ⟨Φ, fun p ξ₁ ξ₂ ↦ (hΦ p ξ₁ ξ₂).trans (by rw [Function.comp_apply, hw_eq p])⟩

/-- Canonical light-cone embedding `ψ_f(p) = (f(p) p, f(p), 1)` of `ℍⁿ` into
`Λ⁺ ⊂ 𝕊_1^{n+2}`. -/
def deSitterHypMap (n : ℕ)
    (f : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n)) → ℝ)
    (p : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n))) :
    ℝ × EuclideanSpace ℝ (Fin (n + 2)) :=
  ((lightConeHypMap n f p).1, snocCLE (n + 1) ((lightConeHypMap n f p).2, 1))

/-- Unfolding lemma for `deSitterHypMap`. -/
lemma deSitterHypMap_def (n : ℕ)
    (f : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n)) → ℝ)
    (p : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n))) :
    deSitterHypMap n f p =
      ((lightConeHypMap n f p).1, snocCLE (n + 1) ((lightConeHypMap n f p).2, 1)) := by rfl

/-- Time coordinate of `deSitterHypMap`. -/
@[simp, grind =]
lemma deSitterHypMap_fst (n : ℕ)
    (f : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n)) → ℝ)
    (p : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n))) :
    (deSitterHypMap n f p).1 = f p * p.time := by
  rw [deSitterHypMap_def, lightConeHypMap_fst]

/-- Last spatial coordinate `x_{n+3}` of `deSitterHypMap` equals `1`. -/
@[simp]
lemma deSitterHypMap_snd_last (n : ℕ)
    (f : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n)) → ℝ)
    (p : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n))) :
    (deSitterHypMap n f p).2 (Fin.last (n + 1)) = 1 := by
  simp [deSitterHypMap_def]

/-- Radial coordinate `x_{n+2}` of `deSitterHypMap` equals `f p`. -/
@[simp]
lemma deSitterHypMap_snd_radial (n : ℕ)
    (f : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n)) → ℝ)
    (p : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n))) :
    (deSitterHypMap n f p).2 (Fin.last n).castSucc = f p := by
  simp [deSitterHypMap_def]

/-- Dropping the last coordinate of `deSitterHypMap n f` recovers `lightConeHypMap n f`. -/
@[simp]
lemma dropLastCoord_deSitterHypMap (n : ℕ)
    (f : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n)) → ℝ)
    (p : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n))) :
    dropLastCoord n (deSitterHypMap n f p) = lightConeHypMap n f p := by
  rw [dropLastCoord_def, deSitterHypMap_def, ContinuousLinearEquiv.symm_apply_apply]

private def embedMinkowskiCLM (n : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin (n + 2))) :=
  (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin (n + 1)))).prod
    (((snocCLE (n + 1)).toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (n + 1))) ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin (n + 1)))))

private lemma embedMinkowskiCLM_apply (n : ℕ) (q : ℝ × EuclideanSpace ℝ (Fin (n + 1))) :
    embedMinkowskiCLM n q = (q.1, snocCLE (n + 1) (q.2, 0)) := by rfl

private lemma lorentzForm_embedMinkowskiCLM (n : ℕ)
    (u v : ℝ × EuclideanSpace ℝ (Fin (n + 1))) :
    TauCeti.lorentzForm (embedMinkowskiCLM n u) (embedMinkowskiCLM n v) =
      TauCeti.lorentzForm u v := by
  rw [TauCeti.lorentzForm_apply, TauCeti.lorentzForm_apply, embedMinkowskiCLM_apply,
    embedMinkowskiCLM_apply, inner_snocCLE]
  simp

private def liftUnitSlice (n : ℕ) (q : ℝ × EuclideanSpace ℝ (Fin (n + 1))) :
    ℝ × EuclideanSpace ℝ (Fin (n + 2)) :=
  (0, snocCLE (n + 1) (0, 1)) + embedMinkowskiCLM n q

private lemma liftUnitSlice_eq (n : ℕ) (q : ℝ × EuclideanSpace ℝ (Fin (n + 1))) :
    liftUnitSlice n q = (q.1, snocCLE (n + 1) (q.2, 1)) := by
  apply Prod.ext
  · simp [liftUnitSlice, embedMinkowskiCLM_apply]
  · change snocCLE (n + 1) (0, 1) + snocCLE (n + 1) (q.2, 0) = snocCLE (n + 1) (q.2, 1)
    rw [← map_add]; simp

private lemma deSitterHypMap_eq_liftUnitSlice (n : ℕ)
    (f : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n)) → ℝ) :
    deSitterHypMap n f = liftUnitSlice n ∘ lightConeHypMap n f := funext fun p ↦ by
  rw [Function.comp_apply, liftUnitSlice_eq]; rfl

private lemma liftUnitSlice_isEmbedding (n : ℕ) : Topology.IsEmbedding (liftUnitSlice n) := by
  have hcont : Continuous (liftUnitSlice n) :=
    continuous_const.add (embedMinkowskiCLM n).continuous
  let g : (ℝ × EuclideanSpace ℝ (Fin (n + 2))) → (ℝ × EuclideanSpace ℝ (Fin (n + 1))) :=
    fun y ↦ (y.1, ((snocCLE (n + 1)).symm y.2).1)
  have hg_cont : Continuous g :=
    continuous_fst.prodMk (continuous_fst.comp ((snocCLE (n + 1)).symm.continuous.comp
      continuous_snd))
  have hleft : LeftInverse g (liftUnitSlice n) := fun q ↦ by
    simp [g, liftUnitSlice_eq]
  refine Topology.IsEmbedding.mk ?_ hleft.injective
  rw [Topology.isInducing_iff_nhds]
  intro q
  refine le_antisymm hcont.continuousAt.tendsto.le_comap ?_
  have ht : Filter.Tendsto (g ∘ liftUnitSlice n)
      (Filter.comap (liftUnitSlice n) (𝓝 (liftUnitSlice n q))) (𝓝 q) := by
    have h0 : Filter.Tendsto (g ∘ liftUnitSlice n)
        (Filter.comap (liftUnitSlice n) (𝓝 (liftUnitSlice n q))) (𝓝 (g (liftUnitSlice n q))) :=
      (hg_cont.continuousAt (x := liftUnitSlice n q)).tendsto.comp Filter.tendsto_comap
    rwa [hleft q] at h0
  rw [show g ∘ liftUnitSlice n = id from funext hleft] at ht
  exact Filter.tendsto_id'.mp ht

/-- When `0 < f p`, `deSitterHypMap n f p` lies in `Λ⁺ ⊂ 𝕊_1^{n+2}`. -/
lemma deSitterHypMap_mem_std (n : ℕ)
    {f : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hf_pos : ∀ p, 0 < f p)
    (p : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n))) :
    deSitterHypMap n f p ∈ deSitterLightConeStd n := by
  have hcone := (mem_futureLightCone _).mp (lightConeHypMap_mem_futureLightCone n hf_pos p)
  rw [mem_deSitterLightConeStd, PaperLib.Geometry.Hyperboloid.mem_deSitterSpace_iff,
    TauCeti.lorentzForm_apply, deSitterHypMap_def, inner_snocCLE]
  rw [TauCeti.lorentzForm_apply] at hcone
  refine ⟨?_, ?_, hcone.2⟩
  · dsimp only; linarith [hcone.1]
  · simp

/-- Smoothness of `deSitterHypMap n f`. -/
lemma deSitterHypMap_contMDiff (n : ℕ)
    {f : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ f) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 2))) ∞
      (deSitterHypMap n f) := by
  rw [deSitterHypMap_eq_liftUnitSlice]
  have haff : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 1)))
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 2))) ∞ (liftUnitSlice n) :=
    (contDiff_const.add (embedMinkowskiCLM n).contDiff).contMDiff
  exact haff.comp (lightConeHypMap_contMDiff n hf)

/-- When `f` is continuous and positive, `deSitterHypMap n f` is a topological embedding. -/
lemma deSitterHypMap_isEmbedding (n : ℕ)
    {f : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hf_cont : Continuous f) (hf_pos : ∀ p, 0 < f p) :
    Topology.IsEmbedding (deSitterHypMap n f) := by
  rw [deSitterHypMap_eq_liftUnitSlice]
  exact (liftUnitSlice_isEmbedding n).comp (lightConeHypMap_isEmbedding n hf_cont hf_pos)

/-- Pullback of the ambient Minkowski metric along `deSitterHypMap n f` equals `f² g_{ℍⁿ}`. -/
lemma deSitterHypMap_pullback (n : ℕ)
    {f : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ f)
    (p : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n)))
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p) :
    minkowskiMetric (EuclideanSpace ℝ (Fin (n + 2))) (deSitterHypMap n f p)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 2)))
        (deSitterHypMap n f) p v)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 2)))
        (deSitterHypMap n f) p w) =
      f p ^ 2 * inner ℝ v w := by
  have haff_sm : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 1)))
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 2))) ∞ (liftUnitSlice n) :=
    (contDiff_const.add (embedMinkowskiCLM n).contDiff).contMDiff
  have haff_at : MDifferentiableAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 1)))
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 2))) (liftUnitSlice n) (lightConeHypMap n f p) :=
    (haff_sm (lightConeHypMap n f p)).mdifferentiableAt (by simp)
  have hcone_at : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 1))) (lightConeHypMap n f) p :=
    ((lightConeHypMap_contMDiff n hf) p).mdifferentiableAt (by simp)
  have hmf_lift : mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 1)))
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 2))) (liftUnitSlice n) (lightConeHypMap n f p) =
      embedMinkowskiCLM n := by
    rw [mfderiv_eq_fderiv]
    exact ((hasFDerivAt_const (0, snocCLE (n + 1) (0, 1))
      (lightConeHypMap n f p)).add (embedMinkowskiCLM n).hasFDerivAt).congr_fderiv
      (zero_add (embedMinkowskiCLM n)) |>.fderiv
  have hd : ∀ ξ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p,
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 2)))
        (deSitterHypMap n f) p ξ =
      embedMinkowskiCLM n (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 1))) (lightConeHypMap n f) p ξ) := fun ξ ↦ by
    rw [deSitterHypMap_eq_liftUnitSlice, mfderiv_comp_apply p haff_at hcone_at ξ, hmf_lift]
    rfl
  let u_v : ℝ × EuclideanSpace ℝ (Fin (n + 1)) :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 1)))
      (lightConeHypMap n f) p v
  let u_w : ℝ × EuclideanSpace ℝ (Fin (n + 1)) :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 1)))
      (lightConeHypMap n f) p w
  rw [minkowskiMetric_apply]
  change minkowskiBilinCLM (EuclideanSpace ℝ (Fin (n + 2)))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 2)))
        (deSitterHypMap n f) p v)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 2)))
        (deSitterHypMap n f) p w) = _
  rw [hd v, hd w, minkowskiBilinCLM_def]
  change TauCeti.lorentzForm (embedMinkowskiCLM n u_v) (embedMinkowskiCLM n u_w) = _
  rw [lorentzForm_embedMinkowskiCLM]
  have hlp := lightConeHypMap_pullback n hf p v w
  rw [minkowskiMetric_apply] at hlp
  change minkowskiBilinCLM (EuclideanSpace ℝ (Fin (n + 1))) u_v u_w = _ at hlp
  rw [minkowskiBilinCLM_eq_lorentzForm] at hlp
  exact hlp

/-- **Example (L1151–1175)**: For any smooth positive `f : ℍⁿ → (0, +∞)`, `deSitterHypMap n f`
is a smooth topological embedding into `Λ⁺ ⊂ 𝕊_1^{n+2}` whose Minkowski pullback is `f² g_{ℍⁿ}`. -/
theorem ex_6_2_deSitterHypMap (n : ℕ)
    {f : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ f)
    (hf_pos : ∀ p, 0 < f p) :
    (∀ p, deSitterHypMap n f p ∈ deSitterLightConeStd n) ∧
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 2))) ∞
        (deSitterHypMap n f) ∧
      Topology.IsEmbedding (deSitterHypMap n f) ∧
      ∀ (p : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n)))
        (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p),
        minkowskiMetric (EuclideanSpace ℝ (Fin (n + 2))) (deSitterHypMap n f p)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 2)))
            (deSitterHypMap n f) p v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 2)))
            (deSitterHypMap n f) p w) =
          f p ^ 2 * inner ℝ v w :=
  ⟨deSitterHypMap_mem_std n hf_pos, deSitterHypMap_contMDiff n hf,
    deSitterHypMap_isEmbedding n hf.continuous hf_pos, deSitterHypMap_pullback n hf⟩

/-- **Example (L1174, conformal spacelike isometric immersion)**: `deSitterHypMap n f` defines a
spacelike isometric immersion from `(ℍⁿ, f² g_{ℍⁿ})` into `𝕊_1^{n+2} ⊂ L^{n+3}`. -/
theorem ex_6_2_isSpacelikeIsometricImmersion (n : ℕ)
    {f : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ f)
    (hf_pos : ∀ p, 0 < f p) :
    let g_conf :=
      (HyperbolicGeometry.HyperboloidManifold.hyperboloidMetric
        (EuclideanSpace ℝ (Fin n))).rescale (fun p ↦ f p ^ 2) (hf.pow 2)
        (fun p ↦ sq_pos_of_pos (hf_pos p))
    IsSpacelikeIsometricImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (minkowskiMetric (EuclideanSpace ℝ (Fin (n + 2))))
      (deSitterHypMap n f ∘ TauCeti.WithMetric.ofWithMetric (g := g_conf)) := by
  intro g_conf
  let E := EuclideanSpace ℝ (Fin n)
  let E_n := EuclideanSpace ℝ (Fin (n + 2))
  have hsm := deSitterHypMap_contMDiff n hf
  rw [isSpacelikeIsometricImmersion_iff]
  refine ⟨hsm.comp TauCeti.WithMetric.contMDiff_ofWithMetric, fun p v w ↦ ?_⟩
  rw [TauCeti.WithMetric.mfderiv_comp_ofWithMetric,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  dsimp only [Function.comp_def]
  rw [deSitterHypMap_pullback n hf p.ofWithMetric, TauCeti.WithMetric.inner_rescale,
    HyperbolicGeometry.HyperboloidManifold.hyperboloidMetric_inner,
    ← HyperbolicGeometry.HyperboloidManifold.inner_tangentSpace_eq_lorentzForm]

/-- **Corollary (L1178–1204)**: Under the hypotheses of
`thm_6_1_deSitter_lightCone_conformal_hyperbolic`, there exists a conformal diffeomorphism
`Ψ : S ≃ ℍⁿ` and `f = w ∘ Ψ⁻¹ > 0` such that `ψ = ψ_f ∘ Ψ`
(and in particular `ψ` is a topological embedding). -/
theorem cor_6_3_deSitter_lightCone_factorization
    (n : ℕ)
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S} [I_S.Boundaryless]
    {S : Type*} [MetricSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
    [RiemannianBundle (fun p : S ↦ TangentSpace I_S p)]
    [IsContMDiffRiemannianBundle I_S ∞ E_S (fun p : S ↦ TangentSpace I_S p)]
    [IsRiemannianManifold I_S S] [ConnectedSpace S] [CompleteSpace S]
    (hdim : Module.finrank ℝ E_S = n)
    {ψ : S → ℝ × EuclideanSpace ℝ (Fin (n + 2))}
    (hψ : IsSpacelikeIsometricImmersion I_S
      (minkowskiMetric (EuclideanSpace ℝ (Fin (n + 2)))) ψ)
    (hcone : ∀ p : S, ψ p ∈ deSitterLightConeStd n)
    (hw_pos : ∀ p : S, 0 < (ψ p).2 (Fin.last n).castSucc)
    (o : S) {C R₀ : ℝ} (hC : 0 < C) (hR₀ : 1 < R₀)
    (hbound : ∀ p : S, R₀ ≤ dist o p →
      (ψ p).2 (Fin.last n).castSucc ≤ C * dist o p * Real.log (dist o p)) :
    ∃ (Ψ : S ≃ₘ^∞⟮I_S, 𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯
          (HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n))))
      (f : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n)) → ℝ),
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ f ∧
      (∀ q, 0 < f q) ∧
      (∀ (p : S) (ξ₁ ξ₂ : TangentSpace I_S p),
        inner ℝ (mfderiv I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) Ψ p ξ₁)
          (mfderiv I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) Ψ p ξ₂) =
          ((ψ p).2 (Fin.last n).castSucc)⁻¹ ^ 2 * inner ℝ ξ₁ ξ₂) ∧
      (f = fun q ↦ (ψ (Ψ.symm q)).2 (Fin.last n).castSucc) ∧
      (f ∘ Ψ = fun p ↦ (ψ p).2 (Fin.last n).castSucc) ∧
      ψ = deSitterHypMap n f ∘ Ψ ∧
      Topology.IsEmbedding ψ := by
  obtain ⟨hcone', hψ'⟩ := isSpacelikeIsometricImmersion_dropLastCoord hψ hcone
  have hw_eq : ∀ p : S,
      (dropLastCoord n (ψ p)).2 (Fin.last n) = (ψ p).2 (Fin.last n).castSucc := fun p ↦ by
    simp [dropLastCoord_snd]
  obtain ⟨Ψ, f, hf_sm, hf_pos, hconf, hfac', _⟩ :=
    thm_4_6_of_last n hdim hψ' hcone' (fun p ↦ (hw_eq p).symm ▸ hw_pos p) o hC hR₀
      (fun p hp ↦ (hw_eq p).symm ▸ hbound p hp)
  have hfac : ψ = deSitterHypMap n f ∘ Ψ := by
    funext p
    have hp := congrFun hfac' p
    have hp1 : (ψ p).1 = (deSitterHypMap n f (Ψ p)).1 := by
      rw [← dropLastCoord_fst n (ψ p), deSitterHypMap_fst, ← lightConeHypMap_fst n f (Ψ p)]
      exact congrArg Prod.fst hp
    have hp2 : (ψ p).2 = (deSitterHypMap n f (Ψ p)).2 := by
      apply (snocCLE (n + 1)).symm.injective
      apply Prod.ext
      · rw [← dropLastCoord_snd n (ψ p), deSitterHypMap_def,
          ContinuousLinearEquiv.symm_apply_apply]
        exact congrArg Prod.snd hp
      · rw [snocCLE_symm_apply_snd, snocCLE_symm_apply_snd,
          (mem_deSitterLightConeStd.mp (hcone p)).2.1, deSitterHypMap_snd_last]
    exact Prod.ext hp1 hp2
  have hfw : f ∘ Ψ = fun p ↦ (ψ p).2 (Fin.last n).castSucc := funext fun p ↦ by
    rw [Function.comp_apply, hfac, Function.comp_apply, deSitterHypMap_snd_radial]
  have hf_symm : f = fun q ↦ (ψ (Ψ.symm q)).2 (Fin.last n).castSucc := funext fun q ↦ by
    simpa [Function.comp_apply] using congrFun hfw (Ψ.symm q)
  exact ⟨Ψ, f, hf_sm, hf_pos,
    (fun p ξ₁ ξ₂ ↦ (hconf p ξ₁ ξ₂).trans (by rw [Function.comp_apply, hw_eq p])),
    hf_symm, hfw, hfac,
    hfac ▸ (deSitterHypMap_isEmbedding n hf_sm.continuous hf_pos).comp Ψ.toHomeomorph.isEmbedding⟩

end DeSitterHyperbolicClassification

end Papers.arxiv_2508_13852

end
