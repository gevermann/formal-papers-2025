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

public import Papers.arxiv_2508_13852.DeSitterNullcones
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Canonical Spherical Nullcone Embeddings and Compact Classification (`arXiv:2508.13852`, §6.2)

Canonical maps `ψ_{f,α} : 𝕊ⁿ → Λ_α⁺ ⊂ 𝕊_1^{n+2}` (`ex:luisA3`, `ex:luisA4`, `ex:luisA5`)
and global factorization theorems for compact connected spacelike submanifolds of dimension
`2 ≤ n` in `Λ₀⁺` (`thm:luisA7`, L1510–1553) and `Λ_{α,±}⁺` (`0 < α < 1`, L1558–1609).
-/

public section

noncomputable section

open Bundle Filter Function Manifold MeasureTheory Module Set TauCeti TauCeti.Manifold
  TopologicalSpace
open scoped ContDiff EuclideanSpace InnerProductSpace Manifold TauCeti Topology

namespace Papers.arxiv_2508_13852

section CanonicalEmbeddings

/-- Canonical embedding `ψ_{f,α}(p) = (f(p), R(f(p)) p, α + √(1 - α²) f(p))` from `𝕊ⁿ` into
`Λ_α⁺ ⊂ 𝕊_1^{n+2}`. -/
def deSitterSphereAlphaMap (n : ℕ) (α : ℝ)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ℝ × EuclideanSpace ℝ (Fin (n + 2)) :=
  deSitterRulingMap n α (p : EuclideanSpace ℝ (Fin (n + 1))) (f p)

/-- Unfolding lemma for `deSitterSphereAlphaMap`. -/
lemma deSitterSphereAlphaMap_def (n : ℕ) (α : ℝ)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    deSitterSphereAlphaMap n α f p =
      (f p, snocCLE (n + 1)
        (deSitterR α (f p) • (p : EuclideanSpace ℝ (Fin (n + 1))),
          α + Real.sqrt (1 - α ^ 2) * f p)) := by
  dsimp only [deSitterSphereAlphaMap]
  rw [deSitterRulingMap_def]

/-- First coordinate of `deSitterSphereAlphaMap`. -/
@[simp, grind =]
lemma deSitterSphereAlphaMap_fst (n : ℕ) (α : ℝ)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (deSitterSphereAlphaMap n α f p).1 = f p := by
  rw [deSitterSphereAlphaMap_def]

/-- Spatial part of `deSitterSphereAlphaMap`. -/
@[simp, grind =]
lemma deSitterSphereAlphaMap_snd (n : ℕ) (α : ℝ)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (deSitterSphereAlphaMap n α f p).2 =
      snocCLE (n + 1)
        (deSitterR α (f p) • (p : EuclideanSpace ℝ (Fin (n + 1))),
          α + Real.sqrt (1 - α ^ 2) * f p) := by
  rw [deSitterSphereAlphaMap_def]

/-- Specialization `ψ_{f,0}(p) = (f(p), -p, f(p))`. -/
@[simp]
lemma deSitterSphereAlphaMap_zero (n : ℕ)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    deSitterSphereAlphaMap n 0 f p =
      (f p, snocCLE (n + 1) (-(p : EuclideanSpace ℝ (Fin (n + 1))), f p)) := by
  simp [deSitterSphereAlphaMap_def]

/-- Specialization `ψ_{f,1}(p) = (f(p), f(p) p, 1)`. -/
@[simp]
lemma deSitterSphereAlphaMap_one (n : ℕ)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    deSitterSphereAlphaMap n 1 f p =
      (f p, snocCLE (n + 1) (f p • (p : EuclideanSpace ℝ (Fin (n + 1))), 1)) := by
  simp [deSitterSphereAlphaMap_def]

/-- When `α ∈ [0, 1]` and `0 < f p`, `deSitterSphereAlphaMap n α f p ∈ Λ_α⁺`. -/
lemma deSitterSphereAlphaMap_mem_alpha (n : ℕ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf_pos : ∀ p, 0 < f p)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    deSitterSphereAlphaMap n α f p ∈ deSitterLightConeAlpha n α := by
  have hnorm : ‖(p : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by
    rw [← dist_zero_right, Metric.mem_sphere.mp p.2]
  exact mem_deSitterLightConeAlpha_rulingMap hα hnorm (hf_pos p)

/-- When `0 < α < 1` and `0 < f p < √(1 - α²) / α`,
`deSitterSphereAlphaMap n α f p ∈ Λ_{α,-}⁺`. -/
lemma deSitterSphereAlphaMap_mem_alphaNeg (n : ℕ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf_range : ∀ p, f p ∈ Set.Ioo 0 (Real.sqrt (1 - α ^ 2) / α))
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    deSitterSphereAlphaMap n α f p ∈ deSitterLightConeAlphaNeg n α := by
  rw [mem_deSitterLightConeAlphaNeg]
  exact ⟨deSitterSphereAlphaMap_mem_alpha n (Set.Ioo_subset_Icc_self hα) (fun q ↦ (hf_range q).1) p,
    by simpa [deSitterSphereAlphaMap_fst] using (hf_range p).2⟩

/-- When `0 < α < 1` and `√(1 - α²) / α < f p`,
`deSitterSphereAlphaMap n α f p ∈ Λ_{α,+}⁺`. -/
lemma deSitterSphereAlphaMap_mem_alphaPos (n : ℕ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf_range : ∀ p, Real.sqrt (1 - α ^ 2) / α < f p)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    deSitterSphereAlphaMap n α f p ∈ deSitterLightConeAlphaPos n α := by
  have hf_pos : ∀ q, 0 < f q := fun q ↦
    lt_of_le_of_lt (div_nonneg (Real.sqrt_nonneg _) hα.1.le) (hf_range q)
  rw [mem_deSitterLightConeAlphaPos]
  exact ⟨deSitterSphereAlphaMap_mem_alpha n (Set.Ioo_subset_Icc_self hα) hf_pos p,
    by simpa [deSitterSphereAlphaMap_fst] using hf_range p⟩

/-- Smoothness of `deSitterSphereAlphaMap`. -/
lemma deSitterSphereAlphaMap_contMDiff (n : ℕ) (α : ℝ)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 2))) ∞
      (deSitterSphereAlphaMap n α f) := by
  let E_n := EuclideanSpace ℝ (Fin (n + 1))
  have hR_eq : (fun p : Metric.sphere (0 : E_n) 1 ↦ deSitterR α (f p)) =
      (fun s : ℝ ↦ α * s - Real.sqrt (1 - α ^ 2)) ∘ f :=
    funext fun p ↦ deSitterR_def α (f p)
  have hR : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (fun p : Metric.sphere (0 : E_n) 1 ↦ deSitterR α (f p)) := by
    rw [hR_eq]
    exact ((contDiff_const.mul contDiff_id).sub contDiff_const).contMDiff.comp hf
  have hZ : ContMDiff (𝓡 n) 𝓘(ℝ) ∞
      (fun p : Metric.sphere (0 : E_n) 1 ↦ α + Real.sqrt (1 - α ^ 2) * f p) :=
    (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff.comp hf
  have hvec : ContMDiff (𝓡 n) 𝓘(ℝ, E_n) ∞
      (fun p : Metric.sphere (0 : E_n) 1 ↦ deSitterR α (f p) • (p : E_n)) :=
    hR.smul (contMDiff_coe_sphere (n := n))
  have hmap_eq : deSitterSphereAlphaMap n α f = fun p : Metric.sphere (0 : E_n) 1 ↦
      (f p, snocCLE (n + 1) (deSitterR α (f p) • (p : E_n), α + Real.sqrt (1 - α ^ 2) * f p)) :=
    funext fun p ↦ deSitterSphereAlphaMap_def n α f p
  rw [hmap_eq]
  exact hf.prodMk_space
    ((snocCLE (n + 1)).toContinuousLinearMap.contDiff.contMDiff.comp (hvec.prodMk_space hZ))

/-- Whenever `f` is continuous and `R(f(p)) ≠ 0` everywhere, `deSitterSphereAlphaMap n α f` is a
topological embedding. -/
lemma deSitterSphereAlphaMap_isEmbedding (n : ℕ) (α : ℝ)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf_cont : Continuous f) (hR_ne : ∀ p, deSitterR α (f p) ≠ 0) :
    Topology.IsEmbedding (deSitterSphereAlphaMap n α f) := by
  let E_n := EuclideanSpace ℝ (Fin (n + 1))
  have _ : CompactSpace (Metric.sphere (0 : E_n) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hcont : Continuous (deSitterSphereAlphaMap n α f) := by
    have hR_eq : (fun p : Metric.sphere (0 : E_n) 1 ↦ deSitterR α (f p)) =
        fun p ↦ α * f p - Real.sqrt (1 - α ^ 2) :=
      funext fun p ↦ deSitterR_def α (f p)
    have hR : Continuous (fun p : Metric.sphere (0 : E_n) 1 ↦ deSitterR α (f p)) := by
      rw [hR_eq]
      exact (continuous_const.mul hf_cont).sub continuous_const
    have hZ : Continuous
        (fun p : Metric.sphere (0 : E_n) 1 ↦ α + Real.sqrt (1 - α ^ 2) * f p) :=
      continuous_const.add (continuous_const.mul hf_cont)
    have hmap_eq : deSitterSphereAlphaMap n α f = fun p : Metric.sphere (0 : E_n) 1 ↦
        (f p, snocCLE (n + 1) (deSitterR α (f p) • (p : E_n), α + Real.sqrt (1 - α ^ 2) * f p)) :=
      funext fun p ↦ deSitterSphereAlphaMap_def n α f p
    rw [hmap_eq]
    exact hf_cont.prodMk ((snocCLE (n + 1)).continuous.comp
      ((hR.smul continuous_subtype_val).prodMk hZ))
  have hinj : Function.Injective (deSitterSphereAlphaMap n α f) := fun p q hpq ↦ by
    have hfpq : f p = f q := by simpa [deSitterSphereAlphaMap_fst] using congrArg Prod.fst hpq
    have hsnd := congrArg (fun z ↦ ((snocCLE (n + 1)).symm z.2).1) hpq
    simp only [deSitterSphereAlphaMap_snd, ContinuousLinearEquiv.symm_apply_apply] at hsnd
    rw [hfpq] at hsnd
    exact Subtype.ext (smul_right_injective E_n (hR_ne q) hsnd)
  exact (hcont.isClosedEmbedding hinj).isEmbedding

/-- Metric pullback formula along `deSitterSphereAlphaMap`:
`(ψ_{f,α})^* g_{𝕊_1^{n+2}} = R(f)² g_{𝕊ⁿ}` for every `α ∈ [0, 1]`. -/
lemma deSitterSphereAlphaMap_pullback (n : ℕ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (v w : TangentSpace (𝓡 n) p) :
    minkowskiMetric (EuclideanSpace ℝ (Fin (n + 2))) (deSitterSphereAlphaMap n α f p)
      (mfderiv (𝓡 n) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 2)))
        (deSitterSphereAlphaMap n α f) p v)
      (mfderiv (𝓡 n) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 2)))
        (deSitterSphereAlphaMap n α f) p w) =
      deSitterR α (f p) ^ 2 * inner ℝ v w := by
  let E_n := EuclideanSpace ℝ (Fin (n + 1))
  let E_a := EuclideanSpace ℝ (Fin (n + 2))
  let ψf := deSitterSphereAlphaMap n α f
  let R : Metric.sphere (0 : E_n) 1 → ℝ := fun q ↦ deSitterR α (f q)
  let Z : Metric.sphere (0 : E_n) 1 → ℝ := fun q ↦ α + Real.sqrt (1 - α ^ 2) * f q
  have hR_eq : R = (fun s : ℝ ↦ α * s - Real.sqrt (1 - α ^ 2)) ∘ f :=
    funext fun q ↦ deSitterR_def α (f q)
  have hZ_eq : Z = (fun s : ℝ ↦ α + Real.sqrt (1 - α ^ 2) * s) ∘ f := rfl
  have hR_sm : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ R := by
    rw [hR_eq]; exact ((contDiff_const.mul contDiff_id).sub contDiff_const).contMDiff.comp hf
  have hZ_sm : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ Z := by
    rw [hZ_eq]; exact (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff.comp hf
  have hψf_d : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ × E_a) ψf p :=
    ((deSitterSphereAlphaMap_contMDiff n α hf) p).mdifferentiableAt (by simp)
  have hf_d : MDifferentiableAt (𝓡 n) 𝓘(ℝ) f p := (hf p).mdifferentiableAt (by simp)
  have hR_d : MDifferentiableAt (𝓡 n) 𝓘(ℝ) R p := (hR_sm p).mdifferentiableAt (by simp)
  have hZ_d : MDifferentiableAt (𝓡 n) 𝓘(ℝ) Z p := (hZ_sm p).mdifferentiableAt (by simp)
  have hp_d : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E_n) ((↑) : Metric.sphere (0 : E_n) 1 → E_n) p :=
    (contMDiff_coe_sphere (n := n) (m := 1) p).mdifferentiableAt one_ne_zero
  have hdR : ∀ ξ : TangentSpace (𝓡 n) p,
      mvfderiv (𝓡 n) R p ξ = α * mvfderiv (𝓡 n) f p ξ := fun ξ ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ α * s - Real.sqrt (1 - α ^ 2)) α (f p) := by
      have h := ((hasDerivAt_id (f p)).const_mul α).sub
        (hasDerivAt_const (f p) (Real.sqrt (1 - α ^ 2)))
      rwa [mul_one, sub_zero] at h
    have hc := DFunLike.congr_fun
      (TauCeti.mvfderiv_scalar_comp hf_d hd1.differentiableAt) ξ
    rw [hR_eq]
    refine hc.trans ?_
    rw [smul_apply, smul_eq_mul, hd1.deriv]
  have hdZ : ∀ ξ : TangentSpace (𝓡 n) p,
      mvfderiv (𝓡 n) Z p ξ = Real.sqrt (1 - α ^ 2) * mvfderiv (𝓡 n) f p ξ := fun ξ ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ α + Real.sqrt (1 - α ^ 2) * s)
        (Real.sqrt (1 - α ^ 2)) (f p) := by
      have h := (hasDerivAt_const (f p) α).add
        ((hasDerivAt_id (f p)).const_mul (Real.sqrt (1 - α ^ 2)))
      rwa [zero_add, mul_one] at h
    have hc := DFunLike.congr_fun
      (TauCeti.mvfderiv_scalar_comp hf_d hd1.differentiableAt) ξ
    rw [hZ_eq]
    refine hc.trans ?_
    rw [smul_apply, smul_eq_mul, hd1.deriv]
  have h_dψf : ∀ ξ : TangentSpace (𝓡 n) p,
      (mvfderiv (𝓡 n) ψf p ξ).1 = mvfderiv (𝓡 n) f p ξ ∧
      (snocCLE (n + 1)).symm (mvfderiv (𝓡 n) ψf p ξ).2 =
        ((α * mvfderiv (𝓡 n) f p ξ) • (p : E_n) +
          deSitterR α (f p) • mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E_n) 1 → E_n) p ξ,
          Real.sqrt (1 - α ^ 2) * mvfderiv (𝓡 n) f p ξ) := fun ξ ↦ by
    have h1 : (mvfderiv (𝓡 n) ψf p ξ).1 = mvfderiv (𝓡 n) f p ξ := by
      have hc := (ContinuousLinearMap.fst ℝ ℝ E_a).mvfderiv_comp_apply hψf_d ξ
      simpa [ψf, Function.comp_def] using hc.symm
    have h2 : (mvfderiv (𝓡 n) ψf p ξ).2 = mvfderiv (𝓡 n) (fun q ↦ (ψf q).2) p ξ := by
      have hc := (ContinuousLinearMap.snd ℝ ℝ E_a).mvfderiv_comp_apply hψf_d ξ
      simpa [Function.comp_def] using hc.symm
    refine ⟨h1, ?_⟩
    rw [h2]
    have hpair_d : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E_n × ℝ)
        (fun q : Metric.sphere (0 : E_n) 1 ↦ (R q • (q : E_n), Z q)) p :=
      (hR_d.smul hp_d).prodMk_space hZ_d
    have hcomp := (snocCLE (n + 1)).symm.toContinuousLinearMap.mvfderiv_comp_apply
      ((snocCLE (n + 1)).toContinuousLinearMap.differentiableAt.mdifferentiableAt.comp p
        hpair_d) ξ
    have hsm : mvfderiv (𝓡 n) (fun q ↦ R q • (q : E_n)) p ξ =
        (α * mvfderiv (𝓡 n) f p ξ) • (p : E_n) +
          deSitterR α (f p) • mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E_n) 1 → E_n) p ξ := by
      have h := DFunLike.congr_fun (mvfderiv_smul hR_d hp_d) ξ
      change mvfderiv (𝓡 n) (fun q ↦ R q • (q : E_n)) p ξ = _ at h
      rw [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hdR ξ] at h
      exact h.trans (add_comm _ _)
    have hpair : mvfderiv (𝓡 n) (fun q ↦ (R q • (q : E_n), Z q)) p ξ =
        (mvfderiv (𝓡 n) (fun q ↦ R q • (q : E_n)) p ξ, mvfderiv (𝓡 n) Z p ξ) := by
      have hx1 := (ContinuousLinearMap.fst ℝ E_n ℝ).mvfderiv_comp_apply hpair_d ξ
      have hz1 := (ContinuousLinearMap.snd ℝ E_n ℝ).mvfderiv_comp_apply hpair_d ξ
      exact Prod.ext hx1.symm hz1.symm
    have hψ2_fun : (fun q ↦ (ψf q).2) =
        snocCLE (n + 1) ∘ fun q ↦ (R q • (q : E_n), Z q) := funext fun q ↦ by
      simp [ψf, deSitterSphereAlphaMap_snd, R, Z]
    have hcancel : ((snocCLE (n + 1)).symm.toContinuousLinearMap ∘
        (snocCLE (n + 1)).toContinuousLinearMap ∘
          fun q : Metric.sphere (0 : E_n) 1 ↦ (R q • (q : E_n), Z q)) =
        fun q ↦ (R q • (q : E_n), Z q) :=
      funext fun q ↦ (snocCLE (n + 1)).symm_apply_apply _
    rw [hψ2_fun]
    have hc2 := (hcomp.symm.trans
      (DFunLike.congr_fun (congrArg (mvfderiv (𝓡 n) · p) hcancel) ξ)).trans hpair
    simpa [hsm, hdZ ξ] using hc2
  have hpp : inner ℝ (p : E_n) (p : E_n) = 1 := by
    rw [real_inner_self_eq_norm_sq, ← dist_zero_right, Metric.mem_sphere.mp p.2, one_pow]
  have hpv : inner ℝ (p : E_n) (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E_n) 1 → E_n) p v) = 0 :=
    TauCeti.inner_coe_mvfderiv_subtypeVal_sphere p v
  have hpw : inner ℝ (p : E_n) (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E_n) 1 → E_n) p w) = 0 :=
    TauCeti.inner_coe_mvfderiv_subtypeVal_sphere p w
  have hvp : inner ℝ (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E_n) 1 → E_n) p v) (p : E_n) = 0 :=
    (real_inner_comm _ _).trans hpv
  have hsq : Real.sqrt (1 - α ^ 2) * Real.sqrt (1 - α ^ 2) = 1 - α ^ 2 :=
    Real.mul_self_sqrt (by nlinarith [hα.1, hα.2])
  rw [minkowskiMetric_apply]
  change minkowskiBilinCLM E_a (mvfderiv (𝓡 n) ψf p v) (mvfderiv (𝓡 n) ψf p w) = _
  rw [minkowskiBilinCLM_apply, inner_snocCLE_symm (n + 1)]
  obtain ⟨hv1, hv2⟩ := h_dψf v
  obtain ⟨hw1, hw2⟩ := h_dψf w
  rw [hv1, hv2, hw1, hw2]
  dsimp only
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, hpp, hpw, hvp, mul_zero, add_zero, zero_add]
  rw [← TauCeti.inner_tangentSpace_sphere p v w]
  calc _ = (α ^ 2 + Real.sqrt (1 - α ^ 2) * Real.sqrt (1 - α ^ 2) - 1) *
          (mvfderiv (𝓡 n) f p v * mvfderiv (𝓡 n) f p w) +
          deSitterR α (f p) ^ 2 * inner ℝ v w := by ring
    _ = deSitterR α (f p) ^ 2 * inner ℝ v w := by rw [hsq]; ring

end CanonicalEmbeddings

section Examples68To610

/-- **Example 6.8 (`ex:luisA3`, L1425–1460)**: For `α ∈ {0, 1}` and any positive smooth
`f : 𝕊ⁿ → (0, ∞)`, `ψ_{f,α} = deSitterSphereAlphaMap n α f` is a smooth embedding into
`Λ_α⁺ ⊂ 𝕊_1^{n+2}`. When `α = 0`, `ψ_{f,0}` is a spacelike isometric immersion of `(𝕊ⁿ, g_{𝕊ⁿ})`;
when `α = 1`, `ψ_{f,1}` has pullback `f² g_{𝕊ⁿ}` (so it is a conformal spacelike isometric
immersion). -/
theorem ex_6_8_alpha_zero_one (n : ℕ)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f) (hf_pos : ∀ p, 0 < f p) :
    ((∀ p, deSitterSphereAlphaMap n 0 f p ∈ deSitterLightConeAlpha n 0) ∧
      Topology.IsEmbedding (deSitterSphereAlphaMap n 0 f) ∧
      IsSpacelikeIsometricImmersion (𝓡 n) (minkowskiMetric (EuclideanSpace ℝ (Fin (n + 2))))
        (deSitterSphereAlphaMap n 0 f)) ∧
    ((∀ p, deSitterSphereAlphaMap n 1 f p ∈ deSitterLightConeAlpha n 1) ∧
      Topology.IsEmbedding (deSitterSphereAlphaMap n 1 f) ∧
      let g_conf := (TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)).ofLE
        (n := ω) le_top |>.rescale (fun p ↦ f p ^ 2) (hf.pow 2)
        (fun p ↦ sq_pos_of_pos (hf_pos p))
      IsSpacelikeIsometricImmersion (𝓡 n) (minkowskiMetric (EuclideanSpace ℝ (Fin (n + 2))))
        (deSitterSphereAlphaMap n 1 f ∘ TauCeti.WithMetric.ofWithMetric (g := g_conf))) := by
  refine ⟨⟨deSitterSphereAlphaMap_mem_alpha n (Set.left_mem_Icc.mpr zero_le_one) hf_pos,
      deSitterSphereAlphaMap_isEmbedding n 0 hf.continuous (fun p ↦ by simp [deSitterR_zero]),
      ?_⟩,
    ⟨deSitterSphereAlphaMap_mem_alpha n (Set.right_mem_Icc.mpr zero_le_one) hf_pos,
      deSitterSphereAlphaMap_isEmbedding n 1 hf.continuous
        (fun p ↦ by simp [deSitterR_one, (hf_pos p).ne']), ?_⟩⟩
  · rw [isSpacelikeIsometricImmersion_iff]
    refine ⟨deSitterSphereAlphaMap_contMDiff n 0 hf, fun p v w ↦ ?_⟩
    simpa [deSitterR_zero] using
      deSitterSphereAlphaMap_pullback n (Set.left_mem_Icc.mpr zero_le_one) hf p v w
  · intro g_conf
    rw [isSpacelikeIsometricImmersion_iff]
    refine ⟨(deSitterSphereAlphaMap_contMDiff n 1 hf).comp WithMetric.contMDiff_ofWithMetric,
      fun p v w ↦ ?_⟩
    rw [WithMetric.mfderiv_comp_ofWithMetric, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    dsimp only [Function.comp_def]
    rw [deSitterSphereAlphaMap_pullback n (Set.right_mem_Icc.mpr zero_le_one) hf p.ofWithMetric,
      WithMetric.inner_rescale, Bundle.ContMDiffRiemannianMetric.ofLE_inner,
      TauCeti.sphereRoundMetric_inner, ← TauCeti.inner_tangentSpace_sphere, deSitterR_one]

/-- Smoothness of `fun p ↦ deSitterR α (f p) ^ 2` for smooth `f`. -/
lemma contMDiff_deSitterR_sq (n : ℕ) (α : ℝ)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f) :
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (fun p ↦ deSitterR α (f p) ^ 2) := by
  have hR : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (fun p ↦ deSitterR α (f p)) := by
    rw [show (fun p ↦ deSitterR α (f p)) =
      (fun s : ℝ ↦ α * s - Real.sqrt (1 - α ^ 2)) ∘ f from funext fun _ ↦ deSitterR_def α _]
    exact ((contDiff_const.mul contDiff_id).sub contDiff_const).contMDiff.comp hf
  exact hR.pow 2

private lemma ex_deSitterSphereAlphaMap_withMetric
    (n : ℕ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f)
    (hR_ne : ∀ p, deSitterR α (f p) ≠ 0) :
    let g_conf := (TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)).ofLE
      (n := ω) le_top |>.rescale (fun p ↦ deSitterR α (f p) ^ 2)
      (contMDiff_deSitterR_sq n α hf)
      (fun p ↦ sq_pos_of_ne_zero (hR_ne p))
    IsSpacelikeIsometricImmersion (𝓡 n) (minkowskiMetric (EuclideanSpace ℝ (Fin (n + 2))))
      (deSitterSphereAlphaMap n α f ∘ TauCeti.WithMetric.ofWithMetric (g := g_conf)) := by
  intro g_conf
  rw [isSpacelikeIsometricImmersion_iff]
  refine ⟨(deSitterSphereAlphaMap_contMDiff n α hf).comp WithMetric.contMDiff_ofWithMetric,
    fun p v w ↦ ?_⟩
  rw [WithMetric.mfderiv_comp_ofWithMetric, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  dsimp only [Function.comp_def]
  rw [deSitterSphereAlphaMap_pullback n hα hf p.ofWithMetric,
    WithMetric.inner_rescale, Bundle.ContMDiffRiemannianMetric.ofLE_inner,
    TauCeti.sphereRoundMetric_inner, ← TauCeti.inner_tangentSpace_sphere]

/-- **Example 6.9 (`ex:luisA4`, L1462–1488)**: For `0 < α < 1` and smooth
`f : 𝕊ⁿ → (0, √(1 - α²) / α)`, `ψ_{f,α}` is a smooth embedding into `Λ_{α,-}⁺` whose pullback is
`R(f)² g_{𝕊ⁿ}` (with conformal factor `-R(f) = √(1 - α²) - α f > 0`). -/
theorem ex_6_9_alpha_neg (n : ℕ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f)
    (hf_range : ∀ p, f p ∈ Set.Ioo 0 (Real.sqrt (1 - α ^ 2) / α)) :
    (∀ p, deSitterSphereAlphaMap n α f p ∈ deSitterLightConeAlphaNeg n α) ∧
      ContMDiff (𝓡 n) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 2))) ∞
        (deSitterSphereAlphaMap n α f) ∧
      Topology.IsEmbedding (deSitterSphereAlphaMap n α f) ∧
      (∀ (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
        (v w : TangentSpace (𝓡 n) p),
        minkowskiMetric (EuclideanSpace ℝ (Fin (n + 2))) (deSitterSphereAlphaMap n α f p)
          (mfderiv (𝓡 n) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 2)))
            (deSitterSphereAlphaMap n α f) p v)
          (mfderiv (𝓡 n) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 2)))
            (deSitterSphereAlphaMap n α f) p w) =
          deSitterR α (f p) ^ 2 * inner ℝ v w) :=
  ⟨deSitterSphereAlphaMap_mem_alphaNeg n hα hf_range,
    deSitterSphereAlphaMap_contMDiff n α hf,
    deSitterSphereAlphaMap_isEmbedding n α hf.continuous fun p ↦ by
      rw [deSitterR_def]
      exact (sub_lt_zero.mpr ((lt_div_iff₀' hα.1).mp (hf_range p).2)).ne,
    deSitterSphereAlphaMap_pullback n (Set.Ioo_subset_Icc_self hα) hf⟩

/-- **Example 6.9 (`ex:luisA4`, conformal spacelike isometric immersion)**:
`ψ_{f,α}` defines a spacelike isometric immersion of `(𝕊ⁿ, R(f)² g_{𝕊ⁿ})` into
`Λ_{α,-}⁺ ⊂ 𝕊_1^{n+2}`. -/
theorem ex_6_9_isSpacelikeIsometricImmersion (n : ℕ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f)
    (hf_range : ∀ p, f p ∈ Set.Ioo 0 (Real.sqrt (1 - α ^ 2) / α)) :
    let g_conf := (TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)).ofLE
      (n := ω) le_top |>.rescale (fun p ↦ deSitterR α (f p) ^ 2)
      (contMDiff_deSitterR_sq n α hf)
      (fun p ↦ sq_pos_of_ne_zero (by
        rw [deSitterR_def]
        exact (sub_lt_zero.mpr ((lt_div_iff₀' hα.1).mp (hf_range p).2)).ne))
    IsSpacelikeIsometricImmersion (𝓡 n) (minkowskiMetric (EuclideanSpace ℝ (Fin (n + 2))))
      (deSitterSphereAlphaMap n α f ∘ TauCeti.WithMetric.ofWithMetric (g := g_conf)) :=
  ex_deSitterSphereAlphaMap_withMetric n (Set.Ioo_subset_Icc_self hα) hf fun p ↦ by
    rw [deSitterR_def]
    exact (sub_lt_zero.mpr ((lt_div_iff₀' hα.1).mp (hf_range p).2)).ne

/-- **Example 6.10 (`ex:luisA5`, L1490–1505)**: For `0 < α < 1` and smooth
`f : 𝕊ⁿ → (√(1 - α²) / α, ∞)`, `ψ_{f,α}` is a smooth embedding into `Λ_{α,+}⁺` whose pullback is
`R(f)² g_{𝕊ⁿ}` (with conformal factor `R(f) = α f - √(1 - α²) > 0`). -/
theorem ex_6_10_alpha_pos (n : ℕ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f)
    (hf_range : ∀ p, Real.sqrt (1 - α ^ 2) / α < f p) :
    (∀ p, deSitterSphereAlphaMap n α f p ∈ deSitterLightConeAlphaPos n α) ∧
      ContMDiff (𝓡 n) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 2))) ∞
        (deSitterSphereAlphaMap n α f) ∧
      Topology.IsEmbedding (deSitterSphereAlphaMap n α f) ∧
      (∀ (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
        (v w : TangentSpace (𝓡 n) p),
        minkowskiMetric (EuclideanSpace ℝ (Fin (n + 2))) (deSitterSphereAlphaMap n α f p)
          (mfderiv (𝓡 n) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 2)))
            (deSitterSphereAlphaMap n α f) p v)
          (mfderiv (𝓡 n) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 2)))
            (deSitterSphereAlphaMap n α f) p w) =
          deSitterR α (f p) ^ 2 * inner ℝ v w) :=
  ⟨deSitterSphereAlphaMap_mem_alphaPos n hα hf_range,
    deSitterSphereAlphaMap_contMDiff n α hf,
    deSitterSphereAlphaMap_isEmbedding n α hf.continuous fun p ↦ by
      rw [deSitterR_def]
      exact (sub_pos.mpr ((div_lt_iff₀' hα.1).mp (hf_range p))).ne',
    deSitterSphereAlphaMap_pullback n (Set.Ioo_subset_Icc_self hα) hf⟩

/-- **Example 6.10 (`ex:luisA5`, conformal spacelike isometric immersion)**:
`ψ_{f,α}` defines a spacelike isometric immersion of `(𝕊ⁿ, R(f)² g_{𝕊ⁿ})` into
`Λ_{α,+}⁺ ⊂ 𝕊_1^{n+2}`. -/
theorem ex_6_10_isSpacelikeIsometricImmersion (n : ℕ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f)
    (hf_range : ∀ p, Real.sqrt (1 - α ^ 2) / α < f p) :
    let g_conf := (TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)).ofLE
      (n := ω) le_top |>.rescale (fun p ↦ deSitterR α (f p) ^ 2)
      (contMDiff_deSitterR_sq n α hf)
      (fun p ↦ sq_pos_of_ne_zero (by
        rw [deSitterR_def]
        exact (sub_pos.mpr ((div_lt_iff₀' hα.1).mp (hf_range p))).ne'))
    IsSpacelikeIsometricImmersion (𝓡 n) (minkowskiMetric (EuclideanSpace ℝ (Fin (n + 2))))
      (deSitterSphereAlphaMap n α f ∘ TauCeti.WithMetric.ofWithMetric (g := g_conf)) :=
  ex_deSitterSphereAlphaMap_withMetric n (Set.Ioo_subset_Icc_self hα) hf fun p ↦ by
    rw [deSitterR_def]
    exact (sub_pos.mpr ((div_lt_iff₀' hα.1).mp (hf_range p))).ne'

end Examples68To610

section FactorizationTheorems

private lemma factorization_eq_sphereAlphaMap
    {n : ℕ} {α : ℝ} {S : Type*}
    {ψ : S → ℝ × EuclideanSpace ℝ (Fin (n + 2))}
    (hcone : ∀ p : S, ψ p ∈ deSitterLightConeAlpha n α)
    (hR_ne : ∀ p : S, deSitterR α (ψ p).1 ≠ 0)
    (Ψ : S → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (hΨ : ∀ p : S, (Ψ p : EuclideanSpace ℝ (Fin (n + 1))) = deSitterNullconeSphereVec n α (ψ p))
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ)
    (hf : ∀ p : S, f (Ψ p) = (ψ p).1) :
    ψ = deSitterSphereAlphaMap n α f ∘ Ψ := by
  funext p
  apply Prod.ext
  · rw [Function.comp_apply, deSitterSphereAlphaMap_fst]
    exact (hf p).symm
  · apply (snocCLE (n + 1)).symm.injective
    apply Prod.ext
    · rw [Function.comp_apply, deSitterSphereAlphaMap_snd,
        ContinuousLinearEquiv.symm_apply_apply, hf p, hΨ p,
        deSitterNullconeSphereVec_def, smul_smul, mul_inv_cancel₀ (hR_ne p), one_smul]
    · rw [Function.comp_apply, deSitterSphereAlphaMap_snd,
        ContinuousLinearEquiv.symm_apply_apply, snocCLE_symm_apply_snd, hf p]
      exact (mem_deSitterLightConeAlpha.mp (hcone p)).2.1

/-- **Theorem 6.11 (`\label{thm:luisA7}`, L1510–1553, `2 ≤ n`)**: Every compact connected
codimension-two spacelike `n`-submanifold (`2 ≤ n`) factoring through `Λ₀⁺ ⊂ 𝕊_1^{n+2}` admits a
global Riemannian isometry `Ψ : S → 𝕊ⁿ` such that `ψ = ψ_{f,0} ∘ Ψ` for `f = u ∘ Ψ⁻¹ > 0`
(and in particular `ψ` is a topological embedding). -/
theorem thm_6_11_compact_alpha_zero_factorization
    (n : ℕ) (hn : 2 ≤ n)
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S} [I_S.Boundaryless]
    {S : Type*} [MetricSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
    [RiemannianBundle (fun p : S ↦ TangentSpace I_S p)]
    [IsRiemannianManifold I_S S] [ConnectedSpace S] [CompactSpace S]
    (hdim : Module.finrank ℝ E_S = n)
    {ψ : S → ℝ × EuclideanSpace ℝ (Fin (n + 2))}
    (hψ : IsSpacelikeIsometricImmersion I_S
      (minkowskiMetric (EuclideanSpace ℝ (Fin (n + 2)))) ψ)
    (hcone : ∀ p : S, ψ p ∈ deSitterLightConeAlpha n 0) :
    ∃ (Ψ : TauCeti.RiemannianIsometry I_S (𝓡 n) S
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
      (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ),
      ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f ∧
      (∀ q, 0 < f q) ∧
      (f = fun q ↦ (ψ (Ψ.symm q)).1) ∧
      (f ∘ Ψ = fun p ↦ (ψ p).1) ∧
      ψ = deSitterSphereAlphaMap n 0 f ∘ Ψ ∧
      Topology.IsEmbedding ψ := by
  have _ : CompleteSpace S := inferInstance
  obtain ⟨_, Ψ, hΨ⟩ := prop_6_6_a n hn hdim hψ hcone
  let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ := fun q ↦ (ψ (Ψ.symm q)).1
  have hf_sm : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f :=
    (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin (n + 2)))).contDiff.contMDiff.comp
      (hψ.contMDiff.comp Ψ.symm.toDiffeomorph.contMDiff)
  have hf_pos : ∀ q, 0 < f q := fun q ↦ (mem_deSitterLightConeAlpha.mp (hcone (Ψ.symm q))).2.2
  have hfw : f ∘ Ψ = fun p ↦ (ψ p).1 := funext fun p ↦ by
    simp [f]
  have hfac := factorization_eq_sphereAlphaMap hcone
    (fun p ↦ deSitterR_ne_zero_of_mem_alpha_zero (hcone p))
    Ψ hΨ f (fun p ↦ congrFun hfw p)
  have hemb_f0 : Topology.IsEmbedding (deSitterSphereAlphaMap n 0 f) :=
    deSitterSphereAlphaMap_isEmbedding n 0 hf_sm.continuous fun q ↦ by simp [deSitterR_zero]
  exact ⟨Ψ, f, hf_sm, hf_pos, rfl, hfw, hfac,
    hfac ▸ hemb_f0.comp Ψ.toDiffeomorph.toHomeomorph.isEmbedding⟩

/-- **Theorem 6.12 (L1558–1609, `2 ≤ n`, `0 < α < 1`)**: Every compact connected codimension-two
spacelike `n`-submanifold (`2 ≤ n`) factoring through `Λ_{α,-}⁺` or `Λ_{α,+}⁺` admits a conformal
diffeomorphism `Ψ : S ≃ 𝕊ⁿ` with pullback `(R(u))⁻² g_S` such that `ψ = ψ_{f,α} ∘ Ψ` for
`f = u ∘ Ψ⁻¹` (landing in `(0, √(1-α²)/α)` or `(√(1-α²)/α, ∞)` respectively), and in
particular `ψ` is a topological embedding. -/
theorem thm_6_12_compact_alpha_pos_factorization
    (n : ℕ) (hn : 2 ≤ n) (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S} [I_S.Boundaryless]
    {S : Type*} [MetricSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
    [RiemannianBundle (fun p : S ↦ TangentSpace I_S p)]
    [IsContMDiffRiemannianBundle I_S ∞ E_S (fun p : S ↦ TangentSpace I_S p)]
    [IsRiemannianManifold I_S S] [ConnectedSpace S] [CompactSpace S]
    (hdim : Module.finrank ℝ E_S = n)
    {ψ : S → ℝ × EuclideanSpace ℝ (Fin (n + 2))}
    (hψ : IsSpacelikeIsometricImmersion I_S
      (minkowskiMetric (EuclideanSpace ℝ (Fin (n + 2)))) ψ)
    (hcone : ∀ p : S, ψ p ∈ deSitterLightConeAlpha n α)
    (hloc : (∀ p : S, ψ p ∈ deSitterLightConeAlphaNeg n α) ∨
      (∀ p : S, ψ p ∈ deSitterLightConeAlphaPos n α)) :
    ∃ (Ψ : S ≃ₘ^∞⟮I_S, 𝓡 n⟯ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
      (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ),
      ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f ∧
      (∀ q, 0 < f q) ∧
      ((∀ p : S, ψ p ∈ deSitterLightConeAlphaNeg n α) →
        ∀ q, f q ∈ Set.Ioo 0 (Real.sqrt (1 - α ^ 2) / α)) ∧
      ((∀ p : S, ψ p ∈ deSitterLightConeAlphaPos n α) →
        ∀ q, Real.sqrt (1 - α ^ 2) / α < f q) ∧
      (∀ (p : S) (v w : TangentSpace I_S p),
        inner ℝ (mfderiv I_S (𝓡 n) Ψ p v) (mfderiv I_S (𝓡 n) Ψ p w) =
          (deSitterR α (ψ p).1)⁻¹ ^ 2 * inner ℝ v w) ∧
      (f = fun q ↦ (ψ (Ψ.symm q)).1) ∧
      (f ∘ Ψ = fun p ↦ (ψ p).1) ∧
      ψ = deSitterSphereAlphaMap n α f ∘ Ψ ∧
      Topology.IsEmbedding ψ := by
  have _ : CompleteSpace S := inferInstance
  obtain ⟨Ψ, hΨ, hpb⟩ : ∃ Ψ : S ≃ₘ^∞⟮I_S, 𝓡 n⟯
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      (∀ p : S, (Ψ p : EuclideanSpace ℝ (Fin (n + 1))) = deSitterNullconeSphereVec n α (ψ p)) ∧
      ∀ (p : S) (v w : TangentSpace I_S p),
        inner ℝ (mfderiv I_S (𝓡 n) Ψ p v) (mfderiv I_S (𝓡 n) Ψ p w) =
          (deSitterR α (ψ p).1)⁻¹ ^ 2 * inner ℝ v w := by
    rcases hloc with hneg | hpos
    · obtain ⟨_, Φ, hΦ, hpb⟩ := prop_6_6_b n hn α hα hdim hψ hneg
      exact ⟨Φ, hΦ, hpb⟩
    · have hbdd : BddAbove (Set.range fun p : S ↦ (ψ p).1) :=
        Set.image_univ ▸ (isCompact_univ.image hψ.contMDiff.continuous.fst).bddAbove
      obtain ⟨_, Φ, hΦ, hpb⟩ := prop_6_6_c_of_bddAbove n hn α hα hdim hψ hpos hbdd
      exact ⟨Φ, hΦ, hpb⟩
  let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ := fun q ↦ (ψ (Ψ.symm q)).1
  have hf_sm : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f :=
    (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin (n + 2)))).contDiff.contMDiff.comp
      (hψ.contMDiff.comp Ψ.symm.contMDiff)
  have hf_pos : ∀ q, 0 < f q := fun q ↦ (mem_deSitterLightConeAlpha.mp (hcone (Ψ.symm q))).2.2
  have hfw : f ∘ Ψ = fun p ↦ (ψ p).1 := funext fun p ↦ by simp [f]
  have hR_ne_S : ∀ p : S, deSitterR α (ψ p).1 ≠ 0 := fun p ↦ by
    rcases hloc with hneg | hpos
    · exact deSitterR_ne_zero_of_mem_alphaNeg hα.1 (hneg p)
    · exact deSitterR_ne_zero_of_mem_alphaPos hα.1 (hpos p)
  have hfac := factorization_eq_sphereAlphaMap hcone hR_ne_S Ψ hΨ f (fun p ↦ congrFun hfw p)
  have hemb_f : Topology.IsEmbedding (deSitterSphereAlphaMap n α f) :=
    deSitterSphereAlphaMap_isEmbedding n α hf_sm.continuous fun q ↦ hR_ne_S (Ψ.symm q)
  refine ⟨Ψ, f, hf_sm, hf_pos,
    (fun hneg q ↦ ⟨hf_pos q, (mem_deSitterLightConeAlphaNeg.mp (hneg (Ψ.symm q))).2⟩),
    (fun hpos q ↦ (mem_deSitterLightConeAlphaPos.mp (hpos (Ψ.symm q))).2),
    hpb, rfl, hfw, hfac, hfac ▸ hemb_f.comp Ψ.toHomeomorph.isEmbedding⟩

end FactorizationTheorems

end Papers.arxiv_2508_13852

end
