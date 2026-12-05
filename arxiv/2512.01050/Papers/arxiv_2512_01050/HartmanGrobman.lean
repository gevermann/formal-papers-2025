module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamanth Sreekanth, "Contraction Mapping:
   Case Studies", arXiv:2512.01050 (v1), https://arxiv.org/abs/2512.01050v1. Dedicated to the
   public domain (2025) under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see Section 4(b) of
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_2512_01050.HyperbolicSplitting
public import Papers.arxiv_2512_01050.PerkoIterates
public import Papers.arxiv_2512_01050.RadialBumpCutoff
public import TauCeti.Analysis.ODE.GlobalSolution

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Compactness.Compact
import Papers.arxiv_2512_01050.PicardLindelof

/-!
# The Continuous-Time Hartman–Grobman Linearization Theorem

This module completes the formalization of Section 2 ("The Hartman Grobman Theorem") of Shamanth
Sreekanth, *"Contraction Mapping: Case Studies"* (`arXiv:2512.01050v1`, lines 519–721), bridging
the discrete-time Perko contraction conjugacy (`perkoHomeomorph`) to the continuous-time local
topological linearization theorem near any hyperbolic fixed point of a `C¹` vector field on `ℝⁿ`.

## Main declarations

* **Decoupled linear flow and continuous-time integral averaging**:
  `linearSplitFlow`, `linearSplitFlow_def`, `linearSplitFlow_apply`, `linearSplitFlow_one`,
  `linearSplitFlow_apply_splitBasisCLE`, `perkoFlowAvgMap`, `perkoFlowAvgMap_def`,
  `perkoFlowAvgMap_conj`, `continuous_perkoFlowAvgMap`, `perkoFlowAvgMap_eq_perkoHomeomorph`.
* **Local continuous-time Hartman–Grobman theorems and benchmark**:
  `exists_hartmanGrobman_localHomeomorph_zero`,
  `exists_hartmanGrobman_localHomeomorph_zero_of_isODEFlow`,
  `exists_hartmanGrobman_localHomeomorph`,
  `exists_hartmanGrobman_planarSaddleField_benchmark`.

## Source correspondence

Corresponds to `arXiv:2512.01050v1`, Section 2 (`ContractionMapping-2.tex`, lines 519–721):
- Theorem (Section 2, lines 519–523) and Proof (lines 536–721):
  - Lyapunov-adapted splitting and radial cutoff localization of the nonlinear remainder:
    `linearSplitFlow`, `linearSplitFlow_apply_splitBasisCLE`.
  - Global flow integration, discrete-time Perko conjugacy `perkoHomeomorph`, and continuous-time
    averaging bridge: `perkoFlowAvgMap`, `perkoFlowAvgMap_conj`, `continuous_perkoFlowAvgMap`,
    `perkoFlowAvgMap_eq_perkoHomeomorph`.
  - Local topological conjugacy `H ∘ φ_t = e^{At} ∘ H` near hyperbolic fixed points and planar
    saddle instantiation: `exists_hartmanGrobman_localHomeomorph_zero`,
    `exists_hartmanGrobman_localHomeomorph_zero_of_isODEFlow`,
    `exists_hartmanGrobman_localHomeomorph`,
    `exists_hartmanGrobman_planarSaddleField_benchmark`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_01050

open Dynamics Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction InnerProductSpace Matrix NNReal

/-! ### Section 1: Decoupled linear flow and continuous-time integral averaging -/

section SplitLinearFlow

/-- Block-diagonal continuous-time linear flow `(t, (y, z)) ↦ (e^{tP} y, e^{tQ} z)` on
`EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)`. -/
noncomputable def linearSplitFlow {k m : ℕ} (P : Matrix (Fin k) (Fin k) ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) :
    Flow ℝ (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) where
  toFun t p := (linearMatrixFlow P t p.1, linearMatrixFlow Q t p.2)
  cont' :=
    ((linearMatrixFlow P).continuous continuous_fst (continuous_fst.comp continuous_snd)).prodMk
      ((linearMatrixFlow Q).continuous continuous_fst (continuous_snd.comp continuous_snd))
  map_add' s t p :=
    Prod.ext ((linearMatrixFlow P).map_add s t p.1) ((linearMatrixFlow Q).map_add s t p.2)
  map_zero' p :=
    Prod.ext ((linearMatrixFlow P).map_zero_apply p.1) ((linearMatrixFlow Q).map_zero_apply p.2)

/-- Definitional unfolding of `linearSplitFlow`. -/
lemma linearSplitFlow_def {k m : ℕ} (P : Matrix (Fin k) (Fin k) ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) :
    linearSplitFlow P Q =
      { toFun := fun t p ↦ (linearMatrixFlow P t p.1, linearMatrixFlow Q t p.2)
        cont' := ((linearMatrixFlow P).continuous continuous_fst
          (continuous_fst.comp continuous_snd)).prodMk
          ((linearMatrixFlow Q).continuous continuous_fst (continuous_snd.comp continuous_snd))
        map_add' := fun s t p ↦
          Prod.ext ((linearMatrixFlow P).map_add s t p.1) ((linearMatrixFlow Q).map_add s t p.2)
        map_zero' := fun p ↦
          Prod.ext ((linearMatrixFlow P).map_zero_apply p.1)
            ((linearMatrixFlow Q).map_zero_apply p.2) } := rfl

@[simp, grind =]
lemma linearSplitFlow_apply {k m : ℕ} (P : Matrix (Fin k) (Fin k) ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) :
    linearSplitFlow P Q t p = (linearMatrixFlow P t p.1, linearMatrixFlow Q t p.2) := rfl

/-- At time `t = 1`, `linearSplitFlow P Q 1` coincides with `linearSplitCLE` of `expMatrixCLE`. -/
theorem linearSplitFlow_one {k m : ℕ} (P : Matrix (Fin k) (Fin k) ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) :
    linearSplitFlow P Q 1 p = linearSplitCLE (expMatrixCLE P) (expMatrixCLE Q) p := by
  rw [linearSplitFlow_apply, linearSplitCLE_apply]
  ext <;> simp [linearMatrixFlow_apply, expMatrixCLE_def]

/-- Intertwining between `linearSplitFlow P Q` and `linearMatrixFlow A` across `splitBasisCLE`. -/
theorem linearSplitFlow_apply_splitBasisCLE {n k : ℕ} {e : Fin n ≃ Fin k ⊕ Fin (n - k)}
    {A S : Matrix (Fin n) (Fin n) ℝ} {P : Matrix (Fin k) (Fin k) ℝ}
    {Q : Matrix (Fin (n - k)) (Fin (n - k)) ℝ} (hS : S.det ≠ 0)
    (hsim : S⁻¹ * A * S = (Matrix.fromBlocks P 0 0 Q).reindex e.symm e.symm)
    (t : ℝ) (p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k))) :
    linearMatrixFlow A t (splitBasisCLE e S hS p) =
      splitBasisCLE e S hS (linearSplitFlow P Q t p) := by
  rw [linearSplitFlow_apply]
  exact linearMatrixFlow_apply_splitBasisCLE hS hsim t p.1 p.2

private noncomputable def linearSplitFlowCLM {k m : ℕ} (P : Matrix (Fin k) (Fin k) ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) →L[ℝ]
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) :=
  (NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) P)).prodMap
    (NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) Q))

private lemma linearSplitFlowCLM_apply {k m : ℕ} (P : Matrix (Fin k) (Fin k) ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) :
    linearSplitFlowCLM P Q t p = linearSplitFlow P Q t p := rfl

private noncomputable def splitGeneratorCLM {k m : ℕ} (P : Matrix (Fin k) (Fin k) ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) :
    (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) →L[ℝ]
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) P).prodMap (Matrix.toEuclideanCLM (𝕜 := ℝ) Q)

private lemma hasDerivAt_linearSplitFlow {k m : ℕ} (P : Matrix (Fin k) (Fin k) ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    HasDerivAt (fun s ↦ linearSplitFlow P Q s p)
      (splitGeneratorCLM P Q (linearSplitFlow P Q t p)) t := by
  have hP := isODEFlow_iff.1 (isODEFlow_linearMatrixFlow P) p.1 t
  have hQ := isODEFlow_iff.1 (isODEFlow_linearMatrixFlow Q) p.2 t
  exact hP.prodMk hQ

/-- Continuous-time Perko/Hartman integral average
`w ↦ ∫ s in (0 : ℝ)..1, linearSplitFlow P Q (-s) (H₁ (ψ s w))` upgrading a time-`1` conjugacy
`H₁` to all continuous times `t : ℝ`. -/
noncomputable def perkoFlowAvgMap {k m : ℕ} (P : Matrix (Fin k) (Fin k) ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ)
    (ψ : Flow ℝ (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)))
    (H₁ : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) ≃ₜ
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)))
    (w : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m) :=
  ∫ s in (0 : ℝ)..1, linearSplitFlow P Q (-s) (H₁ (ψ s w))

/-- Definitional unfolding of `perkoFlowAvgMap`. -/
lemma perkoFlowAvgMap_def {k m : ℕ} (P : Matrix (Fin k) (Fin k) ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ)
    (ψ : Flow ℝ (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)))
    (H₁ : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) ≃ₜ
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)))
    (w : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) :
    perkoFlowAvgMap P Q ψ H₁ w =
      ∫ s in (0 : ℝ)..1, linearSplitFlow P Q (-s) (H₁ (ψ s w)) := rfl

private lemma continuous_integrand_perkoFlowAvgMap {k m : ℕ} (P : Matrix (Fin k) (Fin k) ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ)
    (ψ : Flow ℝ (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)))
    (H₁ : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) ≃ₜ
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m))) :
    Continuous (fun p : ℝ × (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) ↦
      linearSplitFlow P Q (-p.1) (H₁ (ψ p.1 p.2))) :=
  (linearSplitFlow P Q).continuous continuous_fst.neg
    (H₁.continuous.comp (ψ.continuous continuous_fst continuous_snd))

/-- Continuity of `perkoFlowAvgMap P Q ψ H₁` on `ℝᵏ × ℝᵐ`. -/
theorem continuous_perkoFlowAvgMap {k m : ℕ} (P : Matrix (Fin k) (Fin k) ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ)
    (ψ : Flow ℝ (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)))
    (H₁ : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) ≃ₜ
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m))) :
    Continuous (perkoFlowAvgMap P Q ψ H₁) := by
  rw [continuous_iff_continuousAt]
  intro w₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let F : ℝ × (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) →
      EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m) :=
    fun p ↦ linearSplitFlow P Q (-p.1) (H₁ (ψ p.1 p.2))
  have hF_cont : Continuous F := continuous_integrand_perkoFlowAvgMap P Q ψ H₁
  let W_tube : Set (ℝ × (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m))) :=
    {p | dist (F p) (F (p.1, w₀)) < ε / 2}
  have hW_open : IsOpen W_tube :=
    isOpen_lt
      (hF_cont.dist (hF_cont.comp (continuous_fst.prodMk continuous_const))) continuous_const
  have hW_sub : Icc (0 : ℝ) 1 ×ˢ ({w₀} : Set _) ⊆ W_tube := by
    rintro ⟨s, w_pt⟩ ⟨_, hw⟩
    have hw_eq : w_pt = w₀ := mem_singleton_iff.mp hw
    rw [hw_eq]
    change dist (F (s, w₀)) (F (s, w₀)) < ε / 2
    rw [dist_self]
    exact half_pos hε
  obtain ⟨U_s, V_w, _, hV_open, hU_sub, hw₀_V, htube⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hW_open hW_sub
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hV_open w₀ (hw₀_V rfl)
  refine ⟨δ, hδ_pos, fun {w} hw ↦ ?_⟩
  have hw_V : w ∈ V_w := hball hw
  have hint_w : IntervalIntegrable (fun s : ℝ ↦ F (s, w)) volume 0 1 :=
    (hF_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1
  have hint_w₀ : IntervalIntegrable (fun s : ℝ ↦ F (s, w₀)) volume 0 1 :=
    (hF_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1
  rw [dist_eq_norm, perkoFlowAvgMap_def, perkoFlowAvgMap_def,
    ← intervalIntegral.integral_sub hint_w hint_w₀]
  have hbound : ‖∫ s in (0 : ℝ)..1, (F (s, w) - F (s, w₀))‖ ≤ (ε / 2) * |(1 : ℝ) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    rw [uIoc_of_le zero_le_one] at hs
    have hs_Icc : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
    have hmem : (s, w) ∈ W_tube := htube ⟨hU_sub hs_Icc, hw_V⟩
    change dist (F (s, w)) (F (s, w₀)) < ε / 2 at hmem
    rw [dist_eq_norm] at hmem
    exact hmem.le
  have habs1 : |(1 : ℝ) - 0| = 1 := by norm_num
  rw [habs1, mul_one] at hbound
  linarith

/-- Continuous-time conjugacy `perkoFlowAvgMap P Q ψ H₁ (ψ t w) = linearSplitFlow P Q t (...)`
for all `t : ℝ` whenever `H₁` conjugates the time-`1` map `ψ 1` to `linearSplitCLE`. -/
theorem perkoFlowAvgMap_conj {k m : ℕ} (P : Matrix (Fin k) (Fin k) ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ)
    (ψ : Flow ℝ (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)))
    (H₁ : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) ≃ₜ
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)))
    (hconj1 : ∀ w,
      H₁ (ψ 1 w) = linearSplitCLE (expMatrixCLE P) (expMatrixCLE Q) (H₁ w))
    (t : ℝ) (w : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) :
    perkoFlowAvgMap P Q ψ H₁ (ψ t w) =
      linearSplitFlow P Q t (perkoFlowAvgMap P Q ψ H₁ w) := by
  let g : ℝ → EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m) :=
    fun s ↦ linearSplitFlow P Q (-s) (H₁ (ψ s w))
  have hg_cont : Continuous g :=
    (continuous_integrand_perkoFlowAvgMap P Q ψ H₁).comp (continuous_id.prodMk continuous_const)
  have hg_per : Function.Periodic g 1 := by
    intro s
    dsimp only [g]
    have hψ : ψ (s + 1) w = ψ 1 (ψ s w) := by
      rw [add_comm, ψ.map_add]
    rw [hψ, hconj1, ← linearSplitFlow_one P Q, ← (linearSplitFlow P Q).map_add,
      show -(s + 1) + 1 = -s by ring]
  have hshift : ∀ s : ℝ,
      linearSplitFlow P Q (-s) (H₁ (ψ s (ψ t w))) = linearSplitFlowCLM P Q t (g (s + t)) := by
    intro s
    rw [linearSplitFlowCLM_apply]
    dsimp only [g]
    rw [← ψ.map_add, ← (linearSplitFlow P Q).map_add, show t + -(s + t) = -s by ring]
  have hint_gt : IntervalIntegrable (fun s ↦ g (s + t)) volume 0 1 :=
    (hg_cont.comp (continuous_id.add continuous_const)).intervalIntegrable 0 1
  rw [perkoFlowAvgMap_def, perkoFlowAvgMap_def]
  simp_rw [hshift]
  rw [(linearSplitFlowCLM P Q t).intervalIntegral_comp_comm hint_gt,
    intervalIntegral.integral_comp_add_right g t, zero_add, add_comm 1 t]
  have hper_eq := hg_per.intervalIntegral_add_eq t 0
  rw [zero_add] at hper_eq
  rw [hper_eq, linearSplitFlowCLM_apply]

/-- Uniqueness identification: when `ψ` stays within uniform distance `C_ψ` of `linearSplitFlow`
on `[0, 1]` and `ψ 1 = nonlinearSplitMap (expMatrixCLE P) (expMatrixCLE Q) Y Z`, the continuous-time
integral average `perkoFlowAvgMap` coincides identically with `perkoHomeomorph`. -/
theorem perkoFlowAvgMap_eq_perkoHomeomorph {k m : ℕ} (P : Matrix (Fin k) (Fin k) ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ)
    (Y : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) →ᵇ EuclideanSpace ℝ (Fin k))
    (Z : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) →ᵇ EuclideanSpace ℝ (Fin m))
    (hB : ‖(expMatrixCLE P : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))‖ < 1)
    (hC : ‖((expMatrixCLE Q).symm :
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))‖ < 1)
    {L_YZ : ℝ≥0} (hYZ : LipschitzWith L_YZ (fun p ↦ (Y p, Z p)))
    (hLT : (L_YZ : ℝ) * ‖((linearSplitCLE (expMatrixCLE P) (expMatrixCLE Q)).symm :
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) →L[ℝ]
        (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)))‖ < 1)
    (hκ : (1 + max (max
      ‖(expMatrixCLE P : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))‖
      ‖((expMatrixCLE Q).symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))‖)
      (1 / 2)) / (1 - max (max
      ‖(expMatrixCLE P : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))‖
      ‖((expMatrixCLE Q).symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))‖)
      (1 / 2)) * (L_YZ : ℝ) < 1)
    (ψ : Flow ℝ (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)))
    (hψ1 : ∀ w, ψ 1 w = nonlinearSplitMap (expMatrixCLE P) (expMatrixCLE Q) ⇑Y ⇑Z w)
    {C_ψ : ℝ}
    (hψ_bdd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w, ‖ψ s w - linearSplitFlow P Q s w‖ ≤ C_ψ)
    (w : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) :
    perkoFlowAvgMap P Q ψ
      (perkoHomeomorph (expMatrixCLE P) (expMatrixCLE Q) Y Z hB hC hYZ hLT hκ) w =
      perkoHomeomorph (expMatrixCLE P) (expMatrixCLE Q) Y Z hB hC hYZ hLT hκ w := by
  set B := expMatrixCLE P
  set C := expMatrixCLE Q
  set H₁ := perkoHomeomorph B C Y Z hB hC hYZ hLT hκ
  let d₁ : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) →ᵇ
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) :=
    bcfProdMk (perkoPhiDisp B C Y Z hB hYZ hLT) (perkoPsiDisp B C Y Z hC)
  have hH₁_eq : ∀ u, H₁ u = u + d₁ u := fun u ↦ by
    rw [perkoHomeomorph_apply, bcfProdMk_apply]
    rfl
  let opMaj : ℝ → ℝ := fun s ↦
    max ‖NormedSpace.exp ((-s) • Matrix.toEuclideanCLM (𝕜 := ℝ) P)‖
      ‖NormedSpace.exp ((-s) • Matrix.toEuclideanCLM (𝕜 := ℝ) Q)‖
  have hopMaj_cont : Continuous opMaj :=
    (((differentiable_exp_smul_const ℝ
        (Matrix.toEuclideanCLM (𝕜 := ℝ) P)).continuous.comp continuous_neg).norm).max
      (((differentiable_exp_smul_const ℝ
        (Matrix.toEuclideanCLM (𝕜 := ℝ) Q)).continuous.comp continuous_neg).norm)
  let M_op : ℝ := sSup (opMaj '' Icc (0 : ℝ) 1)
  have hbdd_op : BddAbove (opMaj '' Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image hopMaj_cont).bddAbove
  have hM_op : ∀ s ∈ Icc (0 : ℝ) 1, ‖linearSplitFlowCLM P Q (-s)‖ ≤ M_op := fun s hs ↦ by
    have hle_maj : ‖linearSplitFlowCLM P Q (-s)‖ ≤ opMaj s := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
      rw [Prod.norm_def, Prod.norm_def]
      exact max_le
        ((NormedSpace.exp ((-s) • Matrix.toEuclideanCLM (𝕜 := ℝ) P)).le_opNorm x.1 |>.trans
          (mul_le_mul (le_max_left _ _) (le_max_left _ _) (norm_nonneg _) (by positivity)))
        ((NormedSpace.exp ((-s) • Matrix.toEuclideanCLM (𝕜 := ℝ) Q)).le_opNorm x.2 |>.trans
          (mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _) (by positivity)))
    exact hle_maj.trans (le_csSup hbdd_op (mem_image_of_mem _ hs))
  have hM_op0 : 0 ≤ M_op := (norm_nonneg _).trans (hM_op 0 (left_mem_Icc.mpr zero_le_one))
  let C_avg : ℝ := M_op * (‖d₁‖ + C_ψ)
  have havg_bdd : ∀ u, ‖perkoFlowAvgMap P Q ψ H₁ u - u‖ ≤ C_avg := by
    intro u
    have hint1 :
        IntervalIntegrable (fun s : ℝ ↦ linearSplitFlow P Q (-s) (H₁ (ψ s u))) volume 0 1 :=
      ((continuous_integrand_perkoFlowAvgMap P Q ψ H₁).comp
        (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun _ : ℝ ↦ u) volume 0 1 := intervalIntegrable_const
    have hu_int : (∫ _ : ℝ in (0 : ℝ)..1, u) = u := by simp
    have hsub_eq : perkoFlowAvgMap P Q ψ H₁ u - u =
        ∫ s in (0 : ℝ)..1, (linearSplitFlow P Q (-s) (H₁ (ψ s u)) - u) := by
      rw [perkoFlowAvgMap_def, intervalIntegral.integral_sub hint1 hint2, hu_int]
    rw [hsub_eq]
    have hle : ‖∫ s in (0 : ℝ)..1, (linearSplitFlow P Q (-s) (H₁ (ψ s u)) - u)‖ ≤
        C_avg * |(1 : ℝ) - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      rw [uIoc_of_le zero_le_one] at hs
      have hs_Icc : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
      have hdecomp : linearSplitFlow P Q (-s) (H₁ (ψ s u)) - u =
          linearSplitFlowCLM P Q (-s) (d₁ (ψ s u) + (ψ s u - linearSplitFlow P Q s u)) := by
        rw [← linearSplitFlowCLM_apply, ← linearSplitFlowCLM_apply, hH₁_eq (ψ s u), map_add,
          map_add, map_sub]
        simp only [linearSplitFlowCLM_apply]
        rw [← (linearSplitFlow P Q).map_add, neg_add_cancel, (linearSplitFlow P Q).map_zero_apply]
        abel
      rw [hdecomp]
      calc
        ‖linearSplitFlowCLM P Q (-s) (d₁ (ψ s u) + (ψ s u - linearSplitFlow P Q s u))‖
          ≤ ‖linearSplitFlowCLM P Q (-s)‖ *
              ‖d₁ (ψ s u) + (ψ s u - linearSplitFlow P Q s u)‖ :=
            (linearSplitFlowCLM P Q (-s)).le_opNorm _
        _ ≤ M_op * (‖d₁‖ + C_ψ) :=
            mul_le_mul (hM_op s hs_Icc)
              ((norm_add_le _ _).trans (add_le_add (d₁.norm_coe_le_norm _) (hψ_bdd s hs_Icc u)))
              (norm_nonneg _) hM_op0
    have habs1 : |(1 : ℝ) - 0| = 1 := by norm_num
    rwa [habs1, mul_one] at hle
  let d_avg : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) →ᵇ
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun u ↦ perkoFlowAvgMap P Q ψ H₁ u - u)
      ((continuous_perkoFlowAvgMap P Q ψ H₁).sub continuous_id) C_avg havg_bdd
  set hdich := hasDiscreteDichotomyWith_linearSplitCLE B C hB hC
  have hκ1 : 1 * (1 + max (max ‖(B : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))‖
      ‖(C.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))‖) (1 / 2)) /
      (1 - max (max ‖(B : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))‖
      ‖(C.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))‖) (1 / 2)) *
      (L_YZ : ℝ) < 1 := by
    simpa only [one_mul] using hκ
  set g := perturbedHyperbolicHomeomorph (linearSplitCLE B C)
    (show LipschitzWith L_YZ ⇑(bcfProdMk Y Z) from hYZ) hLT
  have hg_eq : ∀ u, g u = ψ 1 u := fun u ↦ by
    rw [hψ1, nonlinearSplitMap_eq_perturbedHyperbolicMap]
    rfl
  have hconj1 : ∀ u, H₁ (ψ 1 u) = linearSplitCLE B C (H₁ u) := fun u ↦ by
    rw [hψ1]
    exact perkoHomeomorph_conj B C Y Z hB hC hYZ hLT hκ u
  have h0_lip : LipschitzWith (0 : ℝ≥0) ⇑(0 :
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) →ᵇ
        (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m))) :=
    LipschitzWith.const' 0
  have hd_eq : d_avg = d₁ :=
    (existsUnique_semiconj_perturbedHyperbolicMap hdich (g := g) (χ := bcfProdMk Y Z)
      (fun _ ↦ rfl) h0_lip (by simp)).unique
      (fun u ↦ by
        have hc := perkoFlowAvgMap_conj P Q ψ H₁ hconj1 1 u
        rw [linearSplitFlow_one] at hc
        change g u + (perkoFlowAvgMap P Q ψ H₁ (g u) - g u) =
          perturbedHyperbolicMap (linearSplitCLE B C) 0 (u + (perkoFlowAvgMap P Q ψ H₁ u - u))
        rw [hg_eq, add_sub_cancel, add_sub_cancel, hc, perturbedHyperbolicMap_zero])
      (fun u ↦ by
        change g u + d₁ (g u) = perturbedHyperbolicMap (linearSplitCLE B C) 0 (u + d₁ u)
        rw [hg_eq, ← hH₁_eq (ψ 1 u), ← hH₁_eq u, hconj1 u, perturbedHyperbolicMap_zero])
  have hpt := DFunLike.congr_fun hd_eq w
  change perkoFlowAvgMap P Q ψ H₁ w - w = d₁ w at hpt
  rw [hH₁_eq w, ← hpt, add_sub_cancel]

end SplitLinearFlow

/-! ### Section 2: Grönwall error estimates for globally Lipschitz perturbed split flows -/

section GlobalFlowEstimates

private lemma globalSolution_sub_linearSplitFlow_eq_integral {k m : ℕ}
    (P : Matrix (Fin k) (Fin k) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ)
    {r : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) →
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m))}
    {K : ℝ≥0} (hg : LipschitzWith K (fun w ↦ splitGeneratorCLM P Q w + r w))
    (w : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    ODE.globalSolution (fun u ↦ splitGeneratorCLM P Q u + r u) hg w t -
        linearSplitFlow P Q t w =
      ∫ s in (0 : ℝ)..t,
        (splitGeneratorCLM P Q
            (ODE.globalSolution (fun u ↦ splitGeneratorCLM P Q u + r u) hg w s -
              linearSplitFlow P Q s w) +
          r (ODE.globalSolution (fun u ↦ splitGeneratorCLM P Q u + r u) hg w s)) := by
  let g := fun u ↦ splitGeneratorCLM P Q u + r u
  let δ : ℝ → EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m) :=
    fun s ↦ ODE.globalSolution g hg w s - linearSplitFlow P Q s w
  let rhs : ℝ → EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m) :=
    fun s ↦ splitGeneratorCLM P Q (δ s) + r (ODE.globalSolution g hg w s)
  have hr_cont : Continuous r := by
    have hsub : r = fun u ↦ g u - splitGeneratorCLM P Q u :=
      funext fun u ↦ by simp [g]
    rw [hsub]
    exact hg.continuous.sub (splitGeneratorCLM P Q).continuous
  have hδ_deriv : ∀ s : ℝ, HasDerivAt δ (rhs s) s := fun s ↦ by
    have h1 := ODE.hasDerivAt_globalSolution g hg w s
    have h2 := hasDerivAt_linearSplitFlow P Q w s
    refine (h1.sub h2).congr_deriv ?_
    dsimp only [g, δ, rhs]
    rw [map_sub]
    abel
  have hlin_cont : Continuous (fun s ↦ linearSplitFlow P Q s w) :=
    (linearSplitFlow P Q).continuous continuous_id continuous_const
  have hrhs_cont : Continuous rhs :=
    ((splitGeneratorCLM P Q).continuous.comp
      ((ODE.continuous_globalSolution_apply g hg w).sub hlin_cont)).add
      (hr_cont.comp (ODE.continuous_globalSolution_apply g hg w))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hδ_deriv s) (hrhs_cont.intervalIntegrable 0 t)
  have hδ0 : δ 0 = 0 := by
    dsimp only [δ]
    rw [ODE.globalSolution_zero, (linearSplitFlow P Q).map_zero_apply, sub_self]
  rw [hftc, hδ0, sub_zero]

private lemma norm_globalSolution_sub_linearSplitFlow_le {k m : ℕ}
    (P : Matrix (Fin k) (Fin k) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ)
    {r : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) →
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m))}
    {K : ℝ≥0} (hg : LipschitzWith K (fun w ↦ splitGeneratorCLM P Q w + r w))
    {M_r : ℝ} (hMr0 : 0 ≤ M_r) (hMr : ∀ u, ‖r u‖ ≤ M_r)
    (w : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖ODE.globalSolution (fun u ↦ splitGeneratorCLM P Q u + r u) hg w t -
        linearSplitFlow P Q t w‖ ≤ M_r * Real.exp ‖splitGeneratorCLM P Q‖ := by
  let g := fun u ↦ splitGeneratorCLM P Q u + r u
  let z : ℝ → ℝ := fun s ↦ ‖ODE.globalSolution g hg w s - linearSplitFlow P Q s w‖
  have hlin_cont : Continuous (fun s ↦ linearSplitFlow P Q s w) :=
    (linearSplitFlow P Q).continuous continuous_id continuous_const
  have hz_cont : ContinuousOn z (Icc (0 : ℝ) 1) :=
    (((ODE.continuous_globalSolution_apply g hg w).sub hlin_cont).norm).continuousOn
  have hineq : ∀ s ∈ Icc (0 : ℝ) 1,
      z s ≤ M_r + ∫ τ in (0 : ℝ)..s, ‖splitGeneratorCLM P Q‖ * z τ := by
    intro s hs
    have hmaj : IntervalIntegrable (fun τ ↦ ‖splitGeneratorCLM P Q‖ * z τ) volume 0 s :=
      (continuousOn_const.mul (hz_cont.mono (Icc_subset_Icc_right hs.2))).intervalIntegrable_of_Icc
        hs.1
    have hint_le : ‖∫ τ in (0 : ℝ)..s,
        (splitGeneratorCLM P Q (ODE.globalSolution g hg w τ - linearSplitFlow P Q τ w) +
          r (ODE.globalSolution g hg w τ))‖ ≤
        ∫ τ in (0 : ℝ)..s, (‖splitGeneratorCLM P Q‖ * z τ + M_r) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hs.1 ?_
        (hmaj.add intervalIntegrable_const)
      filter_upwards with τ _
      exact (norm_add_le _ _).trans (add_le_add
        ((splitGeneratorCLM P Q).le_opNorm _) (hMr _))
    rw [intervalIntegral.integral_add hmaj intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
    dsimp only [z]
    rw [globalSolution_sub_linearSplitFlow_eq_integral P Q hg w s]
    have hs1 : M_r * s ≤ M_r := mul_le_of_le_one_right hMr0 hs.2
    linarith
  have hgron := gronwall_le_exp_integral zero_le_one hMr0 hz_cont
    (fun _ _ ↦ norm_nonneg _) continuousOn_const (fun _ _ ↦ norm_nonneg _) hineq t ht
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hgron
  have hexp : t * ‖splitGeneratorCLM P Q‖ ≤ ‖splitGeneratorCLM P Q‖ := by
    nlinarith [ht.1, ht.2, norm_nonneg (splitGeneratorCLM P Q)]
  exact hgron.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hMr0)

private lemma norm_sub_err_one_le_lip {k m : ℕ}
    (P : Matrix (Fin k) (Fin k) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ)
    {r : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) →
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m))}
    {K : ℝ≥0} (hg : LipschitzWith K (fun w ↦ splitGeneratorCLM P Q w + r w))
    (hK_le : (K : ℝ) ≤ ‖splitGeneratorCLM P Q‖ + 1)
    {L_r : ℝ} (hLr0 : 0 ≤ L_r) (hLr : ∀ u₁ u₂, ‖r u₁ - r u₂‖ ≤ L_r * ‖u₁ - u₂‖)
    (w₁ w₂ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) :
    ‖(ODE.globalSolution (fun u ↦ splitGeneratorCLM P Q u + r u) hg w₁ 1 -
        linearSplitFlow P Q 1 w₁) -
      (ODE.globalSolution (fun u ↦ splitGeneratorCLM P Q u + r u) hg w₂ 1 -
        linearSplitFlow P Q 1 w₂)‖ ≤
      (L_r * Real.exp (‖splitGeneratorCLM P Q‖ + 1) * Real.exp ‖splitGeneratorCLM P Q‖) *
        ‖w₁ - w₂‖ := by
  let g := fun u ↦ splitGeneratorCLM P Q u + r u
  let δ : ℝ → EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m) :=
    fun s ↦ (ODE.globalSolution g hg w₁ s - linearSplitFlow P Q s w₁) -
      (ODE.globalSolution g hg w₂ s - linearSplitFlow P Q s w₂)
  let z : ℝ → ℝ := fun s ↦ ‖δ s‖
  let C₀ : ℝ := L_r * Real.exp (‖splitGeneratorCLM P Q‖ + 1) * ‖w₁ - w₂‖
  have hC₀ : 0 ≤ C₀ := by positivity
  have hr_cont : Continuous r :=
    LipschitzWith.of_dist_le_mul (K := Real.toNNReal L_r) (fun u₁ u₂ ↦ by
      rw [Real.coe_toNNReal _ hLr0, dist_eq_norm, dist_eq_norm]
      exact hLr u₁ u₂) |>.continuous
  have hlin1 : Continuous (fun s ↦ linearSplitFlow P Q s w₁) :=
    (linearSplitFlow P Q).continuous continuous_id continuous_const
  have hlin2 : Continuous (fun s ↦ linearSplitFlow P Q s w₂) :=
    (linearSplitFlow P Q).continuous continuous_id continuous_const
  have hz_cont : ContinuousOn z (Icc (0 : ℝ) 1) := by
    have h1 := (ODE.continuous_globalSolution_apply g hg w₁).sub hlin1
    have h2 := (ODE.continuous_globalSolution_apply g hg w₂).sub hlin2
    exact (h1.sub h2).norm.continuousOn
  have hineq : ∀ s ∈ Icc (0 : ℝ) 1,
      z s ≤ C₀ + ∫ τ in (0 : ℝ)..s, ‖splitGeneratorCLM P Q‖ * z τ := by
    intro s hs
    have hint1 : IntervalIntegrable (fun τ ↦
        splitGeneratorCLM P Q (ODE.globalSolution g hg w₁ τ - linearSplitFlow P Q τ w₁) +
          r (ODE.globalSolution g hg w₁ τ)) volume 0 s :=
      (((splitGeneratorCLM P Q).continuous.comp
        ((ODE.continuous_globalSolution_apply g hg w₁).sub hlin1)).add
        (hr_cont.comp (ODE.continuous_globalSolution_apply g hg w₁))).intervalIntegrable 0 s
    have hint2 : IntervalIntegrable (fun τ ↦
        splitGeneratorCLM P Q (ODE.globalSolution g hg w₂ τ - linearSplitFlow P Q τ w₂) +
          r (ODE.globalSolution g hg w₂ τ)) volume 0 s :=
      (((splitGeneratorCLM P Q).continuous.comp
        ((ODE.continuous_globalSolution_apply g hg w₂).sub hlin2)).add
        (hr_cont.comp (ODE.continuous_globalSolution_apply g hg w₂))).intervalIntegrable 0 s
    have hδ_int : δ s = ∫ τ in (0 : ℝ)..s,
        (splitGeneratorCLM P Q (δ τ) +
          (r (ODE.globalSolution g hg w₁ τ) - r (ODE.globalSolution g hg w₂ τ))) := by
      dsimp only [δ]
      rw [globalSolution_sub_linearSplitFlow_eq_integral P Q hg w₁ s,
        globalSolution_sub_linearSplitFlow_eq_integral P Q hg w₂ s,
        ← intervalIntegral.integral_sub hint1 hint2]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      have h1 : (splitGeneratorCLM P Q (ODE.globalSolution g hg w₁ τ - linearSplitFlow P Q τ w₁) +
            r (ODE.globalSolution g hg w₁ τ)) -
          (splitGeneratorCLM P Q (ODE.globalSolution g hg w₂ τ - linearSplitFlow P Q τ w₂) +
            r (ODE.globalSolution g hg w₂ τ)) =
          (splitGeneratorCLM P Q (ODE.globalSolution g hg w₁ τ - linearSplitFlow P Q τ w₁) -
            splitGeneratorCLM P Q (ODE.globalSolution g hg w₂ τ - linearSplitFlow P Q τ w₂)) +
          (r (ODE.globalSolution g hg w₁ τ) - r (ODE.globalSolution g hg w₂ τ)) := by abel
      rw [h1, ← map_sub]
    have hmaj : IntervalIntegrable (fun τ ↦ ‖splitGeneratorCLM P Q‖ * z τ) volume 0 s :=
      (continuousOn_const.mul (hz_cont.mono (Icc_subset_Icc_right hs.2))).intervalIntegrable_of_Icc
        hs.1
    have hint_le : ‖δ s‖ ≤ ∫ τ in (0 : ℝ)..s, (‖splitGeneratorCLM P Q‖ * z τ + C₀) := by
      rw [hδ_int]
      refine intervalIntegral.norm_integral_le_of_norm_le hs.1 ?_
        (hmaj.add intervalIntegrable_const)
      filter_upwards with τ hτ
      have hτ_Icc : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2.trans hs.2⟩
      have hdist_sol : ‖ODE.globalSolution g hg w₁ τ - ODE.globalSolution g hg w₂ τ‖ ≤
          ‖w₁ - w₂‖ * Real.exp (‖splitGeneratorCLM P Q‖ + 1) := by
        have hd := ODE.dist_globalSolution_le g hg w₁ w₂ τ
        rw [dist_eq_norm, dist_eq_norm, abs_of_nonneg hτ_Icc.1] at hd
        have hexp : (K : ℝ) * τ ≤ ‖splitGeneratorCLM P Q‖ + 1 := by
          nlinarith [K.coe_nonneg, hτ_Icc.1, hτ_Icc.2]
        exact hd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (norm_nonneg _))
      have hr_diff :
          ‖r (ODE.globalSolution g hg w₁ τ) - r (ODE.globalSolution g hg w₂ τ)‖ ≤ C₀ := by
        calc
          ‖r (ODE.globalSolution g hg w₁ τ) - r (ODE.globalSolution g hg w₂ τ)‖
            ≤ L_r * ‖ODE.globalSolution g hg w₁ τ - ODE.globalSolution g hg w₂ τ‖ := hLr _ _
          _ ≤ L_r * (‖w₁ - w₂‖ * Real.exp (‖splitGeneratorCLM P Q‖ + 1)) :=
              mul_le_mul_of_nonneg_left hdist_sol hLr0
          _ = C₀ := by dsimp only [C₀]; ring
      exact (norm_add_le _ _).trans (add_le_add ((splitGeneratorCLM P Q).le_opNorm _) hr_diff)
    rw [intervalIntegral.integral_add hmaj intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
    have hs1 : C₀ * s ≤ C₀ := mul_le_of_le_one_right hC₀ hs.2
    dsimp only [z]
    linarith
  have hgron := gronwall_le_exp_integral zero_le_one hC₀ hz_cont
    (fun _ _ ↦ norm_nonneg _) continuousOn_const (fun _ _ ↦ norm_nonneg _) hineq
    1 (right_mem_Icc.mpr zero_le_one)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hgron
  dsimp only [z, δ, C₀] at hgron
  linarith

end GlobalFlowEstimates

/-! ### Section 3: Local continuous-time Hartman–Grobman theorems -/

section HartmanGrobmanMain

private lemma eq_globalSolution_on_Icc_of_mem {n : ℕ}
    {f fMod : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {E W₀ : Set (EuclideanSpace ℝ (Fin n))} (hWE : W₀ ⊆ E)
    (hfW : ∀ x ∈ W₀, f x = fMod x) {K : ℝ≥0} (hfMod : LipschitzWith K fMod)
    {φ : Flow ℝ (EuclideanSpace ℝ (Fin n))}
    (hφ : ∀ x ∈ E, ∀ t : ℝ, (∀ s ∈ uIcc 0 t, φ s x ∈ E) →
      HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t)
    {x₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} (hT : 0 ≤ T)
    (hφ_W : ∀ s ∈ Icc (-T) T, φ s x₀ ∈ W₀)
    {t : ℝ} (ht : t ∈ Icc (-T) T) :
    φ t x₀ = ODE.globalSolution fMod hfMod x₀ t := by
  have hx₀E : x₀ ∈ E := hWE (by simpa [φ.map_zero_apply] using hφ_W 0 ⟨by linarith, hT⟩)
  have hφ_deriv : ∀ s ∈ Icc (-T) T, HasDerivAt (fun τ ↦ φ τ x₀) (fMod (φ s x₀)) s := by
    intro s hs
    have hsub : ∀ τ ∈ uIcc 0 s, φ τ x₀ ∈ E := fun τ hτ ↦ by
      have hτ_Icc : τ ∈ Icc (-T) T := by
        rcases le_total 0 s with hs0 | hs0
        · rw [uIcc_of_le hs0] at hτ
          exact ⟨by linarith [hτ.1], hτ.2.trans hs.2⟩
        · rw [uIcc_of_ge hs0] at hτ
          exact ⟨hs.1.trans hτ.1, by linarith [hτ.2]⟩
      exact hWE (hφ_W τ hτ_Icc)
    have hd := hφ x₀ hx₀E s hsub
    rwa [hfW (φ s x₀) (hφ_W s hs)] at hd
  have hφ_cont : Continuous (fun s ↦ φ s x₀) :=
    φ.continuous continuous_id continuous_const
  rcases le_total 0 t with ht0 | ht0
  · let z : ℝ → ℝ := fun s ↦ ‖φ s x₀ - ODE.globalSolution fMod hfMod x₀ s‖
    have hz_cont : ContinuousOn z (Icc 0 t) :=
      (hφ_cont.sub (ODE.continuous_globalSolution_apply fMod hfMod x₀)).norm.continuousOn
    have hz0 := eq_zero_of_le_integral_mul ht0 hz_cont (fun _ _ ↦ norm_nonneg _)
      continuousOn_const (fun _ _ ↦ K.coe_nonneg)
      (fun s hs ↦ by
        have hs_T : s ∈ Icc (-T) T := ⟨by linarith [hs.1], hs.2.trans ht.2⟩
        have hsub : Icc 0 s ⊆ Icc (-T) T := fun τ hτ ↦ ⟨by linarith [hτ.1], hτ.2.trans hs_T.2⟩
        have hd_diff : ∀ τ ∈ Icc 0 s,
            HasDerivAt (fun r ↦ φ r x₀ - ODE.globalSolution fMod hfMod x₀ r)
              (fMod (φ τ x₀) - fMod (ODE.globalSolution fMod hfMod x₀ τ)) τ :=
          fun τ hτ ↦ (hφ_deriv τ (hsub hτ)).sub (ODE.hasDerivAt_globalSolution fMod hfMod x₀ τ)
        have hcont_int : ContinuousOn
            (fun τ ↦ fMod (φ τ x₀) - fMod (ODE.globalSolution fMod hfMod x₀ τ)) (Icc 0 s) :=
          ((hfMod.continuous.comp hφ_cont).sub
            (hfMod.continuous.comp
              (ODE.continuous_globalSolution_apply fMod hfMod x₀))).continuousOn
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun τ hτ ↦ hd_diff τ (uIcc_of_le hs.1 ▸ hτ)) (hcont_int.intervalIntegrable_of_Icc hs.1)
        have h0 : φ 0 x₀ - ODE.globalSolution fMod hfMod x₀ 0 = 0 := by
          rw [φ.map_zero_apply, ODE.globalSolution_zero, sub_self]
        rw [h0, sub_zero] at hftc
        have hmaj : IntervalIntegrable (fun τ ↦ (K : ℝ) * z τ) volume 0 s :=
          (continuousOn_const.mul
            (hz_cont.mono (Icc_subset_Icc_right hs.2))).intervalIntegrable_of_Icc hs.1
        dsimp only [z]
        rw [← hftc]
        refine intervalIntegral.norm_integral_le_of_norm_le hs.1 ?_ hmaj
        filter_upwards with τ _
        simpa [dist_eq_norm] using hfMod.dist_le_mul (φ τ x₀) (ODE.globalSolution fMod hfMod x₀ τ))
      t (right_mem_Icc.mpr ht0)
    exact sub_eq_zero.mp (norm_eq_zero.mp hz0)
  · let z : ℝ → ℝ := fun s ↦ ‖φ (-s) x₀ - ODE.globalSolution fMod hfMod x₀ (-s)‖
    have hneg_t : 0 ≤ -t := neg_nonneg.mpr ht0
    have hz_cont : ContinuousOn z (Icc 0 (-t)) :=
      ((hφ_cont.comp continuous_neg).sub
        ((ODE.continuous_globalSolution_apply fMod hfMod x₀).comp continuous_neg)).norm.continuousOn
    have hz0 := eq_zero_of_le_integral_mul hneg_t hz_cont (fun _ _ ↦ norm_nonneg _)
      continuousOn_const (fun _ _ ↦ K.coe_nonneg)
      (fun s hs ↦ by
        have hsub : Icc 0 s ⊆ {r | -r ∈ Icc (-T) T} :=
          fun τ hτ ↦ ⟨by linarith [ht.1, hs.2, hτ.2], by linarith [hτ.1]⟩
        have hd_diff : ∀ τ ∈ Icc 0 s,
            HasDerivAt (fun r ↦ φ (-r) x₀ - ODE.globalSolution fMod hfMod x₀ (-r))
              (-(fMod (φ (-τ) x₀) - fMod (ODE.globalSolution fMod hfMod x₀ (-τ)))) τ := by
          intro τ hτ
          have h1 : HasDerivAt (fun r ↦ φ (-r) x₀) (-fMod (φ (-τ) x₀)) τ := by
            simpa [Function.comp_def] using
              (hφ_deriv (-τ) (hsub hτ)).scomp τ (hasDerivAt_neg τ)
          have h2 : HasDerivAt (fun r ↦ ODE.globalSolution fMod hfMod x₀ (-r))
              (-fMod (ODE.globalSolution fMod hfMod x₀ (-τ))) τ := by
            simpa [Function.comp_def] using
              (ODE.hasDerivAt_globalSolution fMod hfMod x₀ (-τ)).scomp τ (hasDerivAt_neg τ)
          refine (h1.sub h2).congr_deriv ?_
          abel
        have hcont_int : ContinuousOn
            (fun τ ↦ -(fMod (φ (-τ) x₀) - fMod (ODE.globalSolution fMod hfMod x₀ (-τ))))
            (Icc 0 s) :=
          (((hfMod.continuous.comp (hφ_cont.comp continuous_neg)).sub
            (hfMod.continuous.comp ((ODE.continuous_globalSolution_apply fMod hfMod x₀).comp
              continuous_neg))).neg).continuousOn
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun τ hτ ↦ hd_diff τ (uIcc_of_le hs.1 ▸ hτ)) (hcont_int.intervalIntegrable_of_Icc hs.1)
        have h0 : φ (-0) x₀ - ODE.globalSolution fMod hfMod x₀ (-0) = 0 := by
          rw [neg_zero, φ.map_zero_apply, ODE.globalSolution_zero, sub_self]
        rw [h0, sub_zero] at hftc
        have hmaj : IntervalIntegrable (fun τ ↦ (K : ℝ) * z τ) volume 0 s :=
          (continuousOn_const.mul
            (hz_cont.mono (Icc_subset_Icc_right hs.2))).intervalIntegrable_of_Icc hs.1
        dsimp only [z]
        rw [← hftc]
        refine intervalIntegral.norm_integral_le_of_norm_le hs.1 ?_ hmaj
        filter_upwards with τ _
        rw [norm_neg]
        simpa [dist_eq_norm] using
          hfMod.dist_le_mul (φ (-τ) x₀) (ODE.globalSolution fMod hfMod x₀ (-τ)))
      (-t) (right_mem_Icc.mpr hneg_t)
    have hneg_eq := sub_eq_zero.mp (norm_eq_zero.mp hz0)
    simpa only [neg_neg] using hneg_eq

private lemma exists_local_conj_of_global_conj {n k : ℕ}
    {e : Fin n ≃ Fin k ⊕ Fin (n - k)}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {A S : Matrix (Fin n) (Fin n) ℝ}
    {P : Matrix (Fin k) (Fin k) ℝ}
    {Q : Matrix (Fin (n - k)) (Fin (n - k)) ℝ}
    (hS : S.det ≠ 0)
    (hsim : S⁻¹ * A * S = (Matrix.reindex e.symm e.symm) (Matrix.fromBlocks P 0 0 Q))
    {φ : Flow ℝ (EuclideanSpace ℝ (Fin n))}
    (hφ : ∀ x ∈ E, ∀ t : ℝ, (∀ s ∈ uIcc 0 t, φ s x ∈ E) →
      HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t)
    {gMod : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k))) →
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)))}
    {K_g : ℝ≥0} (hgMod_lip : LipschitzWith K_g gMod)
    {S₀ : ℝ} (hS₀ : 0 < S₀)
    (hsq_sub : {w : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) |
      ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 ≤ S₀ ^ 2} ⊆ (splitBasisCLE e S hS) ⁻¹' E)
    (hgMod_local : ∀ w : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)),
      ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 ≤ (S₀ / 2) ^ 2 →
      gMod w = (splitBasisCLE e S hS).symm (f ((splitBasisCLE e S hS) w)))
    (H₁ : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k))) ≃ₜ
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k))))
    (hH₁0 : H₁ 0 = 0)
    (hH₁_conj : ∀ (t : ℝ) w,
      H₁ (ODE.globalSolution gMod hgMod_lip w t) = linearSplitFlow P Q t (H₁ w)) :
    ∃ (U U₀ V : Set (EuclideanSpace ℝ (Fin n))) (T₀ : ℝ)
      (h0U : (0 : EuclideanSpace ℝ (Fin n)) ∈ U) (hU₀U : U₀ ⊆ U)
      (h0V : (0 : EuclideanSpace ℝ (Fin n)) ∈ V)
      (H_glob : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
      (H : U ≃ₜ V),
      IsOpen U ∧ U ⊆ E ∧ IsOpen U₀ ∧ (0 : EuclideanSpace ℝ (Fin n)) ∈ U₀ ∧
      IsOpen V ∧ 0 < T₀ ∧
      H ⟨0, h0U⟩ = ⟨0, h0V⟩ ∧
      (∀ (x₀ : EuclideanSpace ℝ (Fin n)) (hx₀ : x₀ ∈ U) (t : ℝ), t ∈ Ioo (-T₀) T₀ →
        H_glob (φ t x₀) = linearMatrixFlow A t (H ⟨x₀, hx₀⟩)) ∧
      (∀ (x₀ : EuclideanSpace ℝ (Fin n)) (hx₀ : x₀ ∈ U₀) (t : ℝ), t ∈ Ioo (-T₀) T₀ →
        ∃ hmem : φ t x₀ ∈ U,
          (H ⟨φ t x₀, hmem⟩ : EuclideanSpace ℝ (Fin n)) =
            linearMatrixFlow A t (H ⟨x₀, hU₀U hx₀⟩)) := by
  let Φ_S := splitBasisCLE e S hS
  let fMod : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ Φ_S (gMod (Φ_S.symm x))
  have hfMod_lip : LipschitzWith
      (‖Φ_S.toContinuousLinearMap‖₊ * (K_g * ‖Φ_S.symm.toContinuousLinearMap‖₊)) fMod :=
    Φ_S.toContinuousLinearMap.lipschitzWith.comp
      (hgMod_lip.comp Φ_S.symm.toContinuousLinearMap.lipschitzWith)
  have hglob_eq : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin n)),
      ODE.globalSolution fMod hfMod_lip x t =
        Φ_S (ODE.globalSolution gMod hgMod_lip (Φ_S.symm x) t) := by
    intro t x
    let γ : ℝ → EuclideanSpace ℝ (Fin n) :=
      fun s ↦ Φ_S (ODE.globalSolution gMod hgMod_lip (Φ_S.symm x) s)
    have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (fMod (γ s)) s := fun s ↦ by
      have hd := ODE.hasDerivAt_globalSolution gMod hgMod_lip (Φ_S.symm x) s
      have hc := Φ_S.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hd
      refine hc.congr_deriv ?_
      simp [γ, fMod]
    have heq := ODE.eq_globalSolution fMod hfMod_lip hγ_deriv
    have hγ0 : γ 0 = x := by simp [γ, ODE.globalSolution_zero]
    rw [hγ0] at heq
    exact (congrFun heq t).symm
  have hpsi0 : ∀ t : ℝ, ODE.globalSolution gMod hgMod_lip 0 t = 0 := by
    intro t
    have h0_eq : H₁ (ODE.globalSolution gMod hgMod_lip 0 t) = H₁ 0 := by
      rw [hH₁_conj t 0, hH₁0]
      simp [linearSplitFlow_apply, linearMatrixFlow_apply]
    exact H₁.injective h0_eq
  let B_split : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k))) :=
    {w | ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 < (S₀ / 2) ^ 2}
  have hB_split_open : IsOpen B_split :=
    isOpen_lt ((continuous_norm.comp continuous_fst).pow 2 |>.add
      ((continuous_norm.comp continuous_snd).pow 2)) continuous_const
  let W₀ : Set (EuclideanSpace ℝ (Fin n)) := Φ_S.symm ⁻¹' B_split
  have hW₀_open : IsOpen W₀ := hB_split_open.preimage Φ_S.symm.continuous
  have h0_W₀ : (0 : EuclideanSpace ℝ (Fin n)) ∈ W₀ := by
    change ‖(Φ_S.symm 0).1‖ ^ 2 + ‖(Φ_S.symm 0).2‖ ^ 2 < (S₀ / 2) ^ 2
    simp [sq_pos_of_pos (half_pos hS₀)]
  have hW₀_E : W₀ ⊆ E := fun x hx ↦ by
    have hle : ‖(Φ_S.symm x).1‖ ^ 2 + ‖(Φ_S.symm x).2‖ ^ 2 ≤ S₀ ^ 2 := by
      have hlt : ‖(Φ_S.symm x).1‖ ^ 2 + ‖(Φ_S.symm x).2‖ ^ 2 < (S₀ / 2) ^ 2 := hx
      nlinarith [sq_nonneg S₀]
    have hm : Φ_S (Φ_S.symm x) ∈ E := hsq_sub hle
    rwa [Φ_S.apply_symm_apply x] at hm
  have hfW₀ : ∀ x ∈ W₀, f x = fMod x := fun x hx ↦ by
    have hle : ‖(Φ_S.symm x).1‖ ^ 2 + ‖(Φ_S.symm x).2‖ ^ 2 ≤ (S₀ / 2) ^ 2 := le_of_lt hx
    dsimp only [fMod]
    rw [hgMod_local (Φ_S.symm x) hle, Φ_S.apply_symm_apply x, Φ_S.apply_symm_apply (f x)]
  let Ψ_glob : Flow ℝ (EuclideanSpace ℝ (Fin n)) :=
    { toFun := fun t x ↦ ODE.globalSolution fMod hfMod_lip x t
      cont' := ODE.continuous_globalSolution fMod hfMod_lip
      map_add' := fun s t x ↦ by
        rw [add_comm s t]
        exact ODE.globalSolution_add fMod hfMod_lip x t s
      map_zero' := fun x ↦ ODE.globalSolution_zero fMod hfMod_lip x }
  let W_joint : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
    {p | φ p.1 p.2 ∈ W₀ ∧ Ψ_glob p.1 p.2 ∈ W₀}
  have hW_joint_open : IsOpen W_joint :=
    (hW₀_open.preimage (φ.continuous continuous_fst continuous_snd)).inter
      (hW₀_open.preimage (Ψ_glob.continuous continuous_fst continuous_snd))
  have h00_joint : ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) ∈ W_joint :=
    ⟨by simpa [φ.map_zero_apply] using h0_W₀, by simpa [Ψ_glob.map_zero_apply] using h0_W₀⟩
  obtain ⟨r_tube, hr_tube, hball_joint⟩ := Metric.isOpen_iff.mp hW_joint_open (0, 0) h00_joint
  obtain ⟨T₀, hT₀, hT₀_lt⟩ : ∃ T₀ : ℝ, 0 < T₀ ∧ T₀ < r_tube :=
    ⟨r_tube / 2, half_pos hr_tube, half_lt_self hr_tube⟩
  let U : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 T₀
  have hU_open : IsOpen U := Metric.isOpen_ball
  have h0U : (0 : EuclideanSpace ℝ (Fin n)) ∈ U := Metric.mem_ball_self hT₀
  have hball_sub_joint : ∀ s : ℝ, |s| ≤ T₀ → ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ < T₀ →
      (s, x) ∈ W_joint := fun s hs x hx ↦ by
    refine hball_joint ?_
    rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right, Real.norm_eq_abs]
    exact max_lt (hs.trans_lt hT₀_lt) (hx.trans hT₀_lt)
  have hU_W₀ : U ⊆ W₀ := fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hmem := hball_sub_joint 0 (by simp [hT₀.le]) x hx
    simpa [φ.map_zero_apply] using hmem.1
  have hφ_eq_Ψ : ∀ x₀ ∈ U, ∀ t ∈ Icc (-T₀) T₀, φ t x₀ = Ψ_glob t x₀ := by
    intro x₀ hx₀ t ht
    rw [Metric.mem_ball, dist_zero_right] at hx₀
    have hφ_W : ∀ s ∈ Icc (-T₀) T₀, φ s x₀ ∈ W₀ :=
      fun s hs ↦ (hball_sub_joint s (abs_le.mpr hs) x₀ hx₀).1
    exact eq_globalSolution_on_Icc_of_mem hW₀_E hfW₀ hfMod_lip hφ hT₀.le hφ_W ht
  let W_inv : Set (ℝ × EuclideanSpace ℝ (Fin n)) := {p | φ p.1 p.2 ∈ U}
  have hW_inv_open : IsOpen W_inv :=
    hU_open.preimage (φ.continuous continuous_fst continuous_snd)
  have htube_inv : Icc (-T₀) T₀ ×ˢ ({0} : Set (EuclideanSpace ℝ (Fin n))) ⊆ W_inv := by
    rintro ⟨s, x⟩ ⟨hs_mem, hx⟩
    obtain rfl := mem_singleton_iff.mp hx
    change φ s 0 ∈ U
    rw [hφ_eq_Ψ 0 h0U s hs_mem]
    change ODE.globalSolution fMod hfMod_lip 0 s ∈ U
    rw [hglob_eq s 0, map_zero, hpsi0 s, map_zero]
    exact h0U
  obtain ⟨_, U₀_raw, _, hU₀_open, hI_sub, h0U₀_raw, htube_U₀⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hW_inv_open htube_inv
  let U₀ : Set (EuclideanSpace ℝ (Fin n)) := U₀_raw ∩ U
  have hU₀ : IsOpen U₀ := hU₀_open.inter hU_open
  have h0U₀ : (0 : EuclideanSpace ℝ (Fin n)) ∈ U₀ := ⟨h0U₀_raw rfl, h0U⟩
  let H_glob : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    Φ_S.symm.toHomeomorph.trans (H₁.trans Φ_S.toHomeomorph)
  let V : Set (EuclideanSpace ℝ (Fin n)) := H_glob '' U
  have hV : IsOpen V := H_glob.isOpenMap U hU_open
  have hH_glob_0 : H_glob 0 = 0 := by
    simp [H_glob, hH₁0]
  have h0V : (0 : EuclideanSpace ℝ (Fin n)) ∈ V := ⟨0, h0U, hH_glob_0⟩
  let H : U ≃ₜ V :=
    { toFun := fun x ↦ ⟨H_glob x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun v ↦ ⟨H_glob.symm v.1, by
        rcases v.2 with ⟨x, hx, hxv⟩
        have : H_glob.symm v.1 = x := by rw [← hxv, H_glob.symm_apply_apply]
        rwa [this]⟩
      left_inv := fun x ↦ Subtype.ext (H_glob.symm_apply_apply x.1)
      right_inv := fun v ↦ Subtype.ext (H_glob.apply_symm_apply v.1)
      continuous_toFun := (H_glob.continuous.comp continuous_subtype_val).subtype_mk
        (fun x ↦ ⟨x.1, x.2, rfl⟩)
      continuous_invFun := (H_glob.symm.continuous.comp continuous_subtype_val).subtype_mk
        (fun v ↦ by
          dsimp only [Function.comp_def]
          rcases v.2 with ⟨x, hx, hxv⟩
          have : H_glob.symm v.1 = x := by rw [← hxv, H_glob.symm_apply_apply]
          rwa [this]) }
  refine ⟨U, U₀, V, T₀, h0U, inter_subset_right, h0V, H_glob, H,
    hU_open, hU_W₀.trans hW₀_E, hU₀, h0U₀, hV, hT₀, ?_, ?_, ?_⟩
  · exact Subtype.ext hH_glob_0
  · intro x₀ hx₀ t ht
    have ht_Icc : t ∈ Icc (-T₀) T₀ := Ioo_subset_Icc_self ht
    rw [hφ_eq_Ψ x₀ hx₀ t ht_Icc]
    have hH_x₀ : (H ⟨x₀, hx₀⟩ : EuclideanSpace ℝ (Fin n)) = H_glob x₀ := rfl
    rw [hH_x₀]
    change H_glob (ODE.globalSolution fMod hfMod_lip x₀ t) = linearMatrixFlow A t (H_glob x₀)
    rw [hglob_eq t x₀]
    change Φ_S (H₁ (Φ_S.symm (Φ_S (ODE.globalSolution gMod hgMod_lip (Φ_S.symm x₀) t)))) =
      linearMatrixFlow A t (Φ_S (H₁ (Φ_S.symm x₀)))
    rw [Φ_S.symm_apply_apply, hH₁_conj t (Φ_S.symm x₀),
      ← linearSplitFlow_apply_splitBasisCLE hS hsim t]
  · intro x₀ hx₀ t ht
    have ht_Icc : t ∈ Icc (-T₀) T₀ := Ioo_subset_Icc_self ht
    have hpair : (t, x₀) ∈ W_inv := htube_U₀ ⟨hI_sub ht_Icc, hx₀.1⟩
    have hmem : φ t x₀ ∈ U := hpair
    refine ⟨hmem, ?_⟩
    have hH_mem : (H ⟨φ t x₀, hmem⟩ : EuclideanSpace ℝ (Fin n)) = H_glob (φ t x₀) := rfl
    have hH_x₀ : (H ⟨x₀, hx₀.2⟩ : EuclideanSpace ℝ (Fin n)) = H_glob x₀ := rfl
    rw [hH_mem, hH_x₀, hφ_eq_Ψ x₀ hx₀.2 t ht_Icc]
    change H_glob (ODE.globalSolution fMod hfMod_lip x₀ t) = linearMatrixFlow A t (H_glob x₀)
    rw [hglob_eq t x₀]
    change Φ_S (H₁ (Φ_S.symm (Φ_S (ODE.globalSolution gMod hgMod_lip (Φ_S.symm x₀) t)))) =
      linearMatrixFlow A t (Φ_S (H₁ (Φ_S.symm x₀)))
    rw [Φ_S.symm_apply_apply, hH₁_conj t (Φ_S.symm x₀),
      ← linearSplitFlow_apply_splitBasisCLE hS hsim t]

/-- **Continuous-time local Hartman–Grobman theorem at the origin.** For any `C¹` vector field `f`
on an open neighborhood `E` of `0 ∈ ℝⁿ` with hyperbolic equilibrium `0` and any local flow `φ`
generated by `f` on `E`, there exist open neighborhoods `U₀ ⊆ U ⊆ E` and `V ⊆ ℝⁿ` of `0`, an
open time interval `I₀ = Set.Ioo (-T₀) T₀` (`0 < T₀`), an ambient homeomorphism `H_glob : ℝⁿ ≃ₜ ℝⁿ`
restricting to `H : U ≃ₜ V` (`H ⟨0, h0U⟩ = ⟨0, h0V⟩`), such that:
- `H_glob (φ t x₀) = linearMatrixFlow (jacobianMatrix f 0) t (H ⟨x₀, hx₀⟩)` for all `x₀ ∈ U` and
  `t ∈ I₀`;
- `φ t x₀ ∈ U` and `(H ⟨φ t x₀, hmem⟩ : ℝⁿ) = linearMatrixFlow (jacobianMatrix f 0) t (H ⟨x₀, hx₀⟩)`
  for all `x₀ ∈ U₀` and `t ∈ I₀`. -/
theorem exists_hartmanGrobman_localHomeomorph_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : IsOpen E)
    (h0E : (0 : EuclideanSpace ℝ (Fin n)) ∈ E) (hf : ContDiffOn ℝ 1 f E)
    (hhyp : IsHyperbolicFixedPt f 0) {φ : Flow ℝ (EuclideanSpace ℝ (Fin n))}
    (hφ : ∀ x ∈ E, ∀ t : ℝ, (∀ s ∈ uIcc 0 t, φ s x ∈ E) →
      HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t) :
    ∃ (U U₀ V : Set (EuclideanSpace ℝ (Fin n))) (T₀ : ℝ)
      (h0U : (0 : EuclideanSpace ℝ (Fin n)) ∈ U) (hU₀U : U₀ ⊆ U)
      (h0V : (0 : EuclideanSpace ℝ (Fin n)) ∈ V)
      (H_glob : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
      (H : U ≃ₜ V),
      IsOpen U ∧ U ⊆ E ∧ IsOpen U₀ ∧ (0 : EuclideanSpace ℝ (Fin n)) ∈ U₀ ∧
      IsOpen V ∧ 0 < T₀ ∧
      H ⟨0, h0U⟩ = ⟨0, h0V⟩ ∧
      (∀ (x₀ : EuclideanSpace ℝ (Fin n)) (hx₀ : x₀ ∈ U) (t : ℝ), t ∈ Ioo (-T₀) T₀ →
        H_glob (φ t x₀) = linearMatrixFlow (jacobianMatrix f 0) t (H ⟨x₀, hx₀⟩)) ∧
      (∀ (x₀ : EuclideanSpace ℝ (Fin n)) (hx₀ : x₀ ∈ U₀) (t : ℝ), t ∈ Ioo (-T₀) T₀ →
        ∃ hmem : φ t x₀ ∈ U,
          (H ⟨φ t x₀, hmem⟩ : EuclideanSpace ℝ (Fin n)) =
            linearMatrixFlow (jacobianMatrix f 0) t (H ⟨x₀, hU₀U hx₀⟩)) := by
  let A := jacobianMatrix f 0
  obtain ⟨k, e, S, P, Q, _, hS, hsim, _, _, hP_norm, hQ_norm⟩ :=
    exists_adapted_blockDiagonal_similarity hhyp.2
  let B := expMatrixCLE P
  let C := expMatrixCLE Q
  have hB : ‖(B : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))‖ < 1 := by
    rw [coe_expMatrixCLE]
    exact hP_norm
  have hC : ‖((C.symm : EuclideanSpace ℝ (Fin (n - k)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n - k))) :
      EuclideanSpace ℝ (Fin (n - k)) →L[ℝ] EuclideanSpace ℝ (Fin (n - k)))‖ < 1 := by
    rw [symm_expMatrixCLE, coe_expMatrixCLE]
    exact hQ_norm
  let Φ_S := splitBasisCLE e S hS
  let L_lin := splitGeneratorCLM P Q
  let U_coord : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k))) := Φ_S ⁻¹' E
  have hU_coord : IsOpen U_coord := hE.preimage Φ_S.continuous
  have h0_coord : (0 : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k))) ∈ U_coord := by
    change Φ_S 0 ∈ E
    rw [map_zero]
    exact h0E
  let r : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k))) →
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k))) :=
    fun w ↦ Φ_S.symm (f (Φ_S w)) - L_lin w
  have hr_contDiff : ContDiffOn ℝ 1 r U_coord :=
    (Φ_S.symm.contDiff.comp_contDiffOn (hf.comp Φ_S.contDiff.contDiffOn (fun _ hw ↦ hw))).sub
      L_lin.contDiff.contDiffOn
  have hr0 : r 0 = 0 := by
    dsimp only [r]
    rw [map_zero, hhyp.1, map_zero, map_zero, sub_self]
  have hfr0 : fderiv ℝ r 0 = 0 := by
    have hf0_raw : HasFDerivAt f (fderiv ℝ f 0) (Φ_S 0) := by
      rw [map_zero]
      exact ((hf.differentiableOn one_ne_zero).differentiableAt (hE.mem_nhds h0E)).hasFDerivAt
    have hf0 : HasFDerivAt f (Matrix.toEuclideanCLM (𝕜 := ℝ) A) (Φ_S 0) := by
      rwa [← toEuclideanCLM_jacobianMatrix f 0] at hf0_raw
    have hcomp : HasFDerivAt (fun w ↦ Φ_S.symm (f (Φ_S w)))
        ((Φ_S.symm : _ →L[ℝ] _).comp
          ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).comp (Φ_S : _ →L[ℝ] _))) 0 :=
      Φ_S.symm.toContinuousLinearMap.hasFDerivAt.comp 0
        (hf0.comp 0 Φ_S.toContinuousLinearMap.hasFDerivAt)
    have hlin_eq : ((Φ_S.symm : _ →L[ℝ] _).comp
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).comp (Φ_S : _ →L[ℝ] _))) = L_lin := by
      refine ContinuousLinearMap.ext fun ⟨y, z⟩ ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      exact Φ_S.symm_apply_eq.mpr (toEuclideanCLM_apply_splitBasisCLE hS hsim y z)
    have hr_deriv : HasFDerivAt r (L_lin - L_lin) 0 :=
      (hlin_eq ▸ hcomp).sub L_lin.hasFDerivAt
    rw [hr_deriv.fderiv, sub_self]
  let lam := max (max ‖(B : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))‖
    ‖(C.symm : EuclideanSpace ℝ (Fin (n - k)) →L[ℝ] EuclideanSpace ℝ (Fin (n - k)))‖) (1 / 2)
  have hlam_lt : lam < 1 := max_lt (max_lt hB hC) (by norm_num)
  let M_const : ℝ := 9 * Real.exp (‖L_lin‖ + 1) * Real.exp ‖L_lin‖
  have hM_const : 0 < M_const := by positivity
  let D_den : ℝ :=
    max (M_const * ‖(linearSplitCLE B C).symm.toContinuousLinearMap‖)
      ((1 + lam) / (1 - lam) * M_const) + 1
  have hD_den : 0 < D_den := by
    have h1 : 0 ≤ M_const * ‖(linearSplitCLE B C).symm.toContinuousLinearMap‖ := by positivity
    linarith [le_max_left (M_const * ‖(linearSplitCLE B C).symm.toContinuousLinearMap‖)
      ((1 + lam) / (1 - lam) * M_const)]
  let η : ℝ := min (1 / 9) (1 / (2 * D_den))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have h9η_le : 9 * η ≤ 1 := by
    have h := min_le_left (1 / 9 : ℝ) (1 / (2 * D_den))
    linarith
  have hfderiv_cont : ContinuousAt (fderiv ℝ r) 0 :=
    (hr_contDiff.continuousOn_fderiv_of_isOpen hU_coord le_rfl).continuousAt
      (hU_coord.mem_nhds h0_coord)
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp hU_coord 0 h0_coord
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousAt_iff.mp hfderiv_cont η hη_pos
  let S₀ : ℝ := min δ₁ δ₂ / 2
  have hS₀ : 0 < S₀ := half_pos (lt_min hδ₁ hδ₂)
  have hsq_sub : {w : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) |
      ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 ≤ S₀ ^ 2} ⊆ U_coord := by
    intro w hw
    have hw_mem : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 ≤ S₀ ^ 2 := hw
    have hw_norm : ‖w‖ ≤ S₀ := by
      rw [Prod.norm_def]
      exact max_le
        (by nlinarith [norm_nonneg w.1, sq_nonneg ‖w.1‖, sq_nonneg ‖w.2‖, hS₀])
        (by nlinarith [norm_nonneg w.2, sq_nonneg ‖w.1‖, sq_nonneg ‖w.2‖, hS₀])
    refine hball₁ ?_
    rw [Metric.mem_ball, dist_zero_right]
    have hS₀_lt : S₀ < δ₁ := by
      dsimp only [S₀]; linarith [min_le_left δ₁ δ₂]
    exact hw_norm.trans_lt hS₀_lt
  have hsq_deriv : ∀ w : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)),
      ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 ≤ S₀ ^ 2 → ‖fderiv ℝ r w‖ ≤ η := by
    intro w hw
    have hw_norm : ‖w‖ ≤ S₀ := by
      rw [Prod.norm_def]
      exact max_le
        (by nlinarith [norm_nonneg w.1, sq_nonneg ‖w.1‖, sq_nonneg ‖w.2‖, hS₀])
        (by nlinarith [norm_nonneg w.2, sq_nonneg ‖w.1‖, sq_nonneg ‖w.2‖, hS₀])
    have hS₀_lt : S₀ < δ₂ := by
      dsimp only [S₀]; linarith [min_le_right δ₁ δ₂]
    have hmem : w ∈ Metric.ball 0 δ₂ := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hw_norm.trans_lt hS₀_lt
    have hd := hball₂ hmem
    rw [dist_eq_norm, hfr0, sub_zero] at hd
    exact hd.le
  let rMod := cutoffSplitRemainder S₀ r
  have hrMod_cd : ContDiff ℝ 1 rMod :=
    contDiff_cutoffSplitRemainder hS₀ hU_coord hsq_sub hr_contDiff
  have hrMod_deriv : ∀ w, ‖fderiv ℝ rMod w‖ ≤ 9 * η :=
    norm_fderiv_cutoffSplitRemainder_le hS₀ hU_coord hsq_sub hr_contDiff hr0 hsq_deriv
  have hrMod_lip : LipschitzWith (Real.toNNReal (9 * η)) rMod :=
    lipschitzWith_of_nnNorm_fderiv_le (hrMod_cd.differentiable one_ne_zero) fun w ↦
      Subtype.mk_le_mk.mpr ((hrMod_deriv w).trans_eq (Real.coe_toNNReal _ (by positivity)).symm)
  let gMod := fun w ↦ L_lin w + rMod w
  have hgMod_lip : LipschitzWith (‖L_lin‖₊ + Real.toNNReal (9 * η)) gMod :=
    L_lin.lipschitzWith.add hrMod_lip
  have hK_le : ((‖L_lin‖₊ + Real.toNNReal (9 * η) : ℝ≥0) : ℝ) ≤ ‖L_lin‖ + 1 := by
    push_cast
    rw [Real.coe_toNNReal _ (by positivity)]
    linarith
  have hrMod0 : rMod 0 = 0 := by
    dsimp only [rMod]
    rw [cutoffSplitRemainder_eq_of_sq_le hS₀ r (by simp [sq_nonneg (S₀ / 2)]), hr0]
  have hrMod_bdd : ∀ w, ‖rMod w‖ ≤ (9 * η) * S₀ := by
    intro w
    rcases le_or_gt (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) (S₀ ^ 2) with hle | hgt
    · have hw_norm : ‖w‖ ≤ S₀ := by
        rw [Prod.norm_def]
        exact max_le (by nlinarith [norm_nonneg w.1, sq_nonneg ‖w.2‖])
          (by nlinarith [norm_nonneg w.2, sq_nonneg ‖w.1‖])
      have hdiff : ‖rMod w - rMod 0‖ ≤ (9 * η) * ‖w - 0‖ := by
        have hd := hrMod_lip.dist_le_mul w 0
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)] at hd
        exact hd
      rw [hrMod0, sub_zero, sub_zero] at hdiff
      exact hdiff.trans (mul_le_mul_of_nonneg_left hw_norm (by positivity))
    · dsimp only [rMod]
      rw [cutoffSplitRemainder_eq_zero_of_sq_ge hS₀ r hgt.le, norm_zero]
      positivity
  let psiMod : Flow ℝ (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k))) :=
    { toFun := fun t w ↦ ODE.globalSolution gMod hgMod_lip w t
      cont' := ODE.continuous_globalSolution gMod hgMod_lip
      map_add' := fun s t w ↦ by
        rw [add_comm s t]
        exact ODE.globalSolution_add gMod hgMod_lip w t s
      map_zero' := fun w ↦ ODE.globalSolution_zero gMod hgMod_lip w }
  have hpsiMod_bdd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w,
      ‖psiMod s w - linearSplitFlow P Q s w‖ ≤ ((9 * η) * S₀) * Real.exp ‖L_lin‖ :=
    fun s hs w ↦
      norm_globalSolution_sub_linearSplitFlow_le P Q hgMod_lip (by positivity) hrMod_bdd w hs
  let L_YZ_real : ℝ := η * M_const
  let L_YZ : ℝ≥0 := Real.toNNReal L_YZ_real
  have hYZ_lip : LipschitzWith L_YZ (fun w ↦
      ((psiMod 1 w - linearSplitFlow P Q 1 w).1, (psiMod 1 w - linearSplitFlow P Q 1 w).2)) := by
    refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
    have h := norm_sub_err_one_le_lip P Q hgMod_lip hK_le (L_r := 9 * η) (by positivity)
      (fun u₁ u₂ ↦ by
        have hd := hrMod_lip.dist_le_mul u₁ u₂
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)] at hd
        exact hd)
      w₁ w₂
    exact h.trans_eq (by dsimp only [L_YZ_real, M_const]; ring)
  let Y : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k))) →ᵇ
      EuclideanSpace ℝ (Fin k) :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun w ↦ (psiMod 1 w - linearSplitFlow P Q 1 w).1)
      (continuous_fst.comp ((psiMod.continuous_toFun 1).sub
        ((linearSplitFlow P Q).continuous_toFun 1)))
      (((9 * η) * S₀) * Real.exp ‖L_lin‖) fun w ↦
        (le_max_left _ _).trans (hpsiMod_bdd 1 (right_mem_Icc.mpr zero_le_one) w)
  let Z : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k))) →ᵇ
      EuclideanSpace ℝ (Fin (n - k)) :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun w ↦ (psiMod 1 w - linearSplitFlow P Q 1 w).2)
      (continuous_snd.comp ((psiMod.continuous_toFun 1).sub
        ((linearSplitFlow P Q).continuous_toFun 1)))
      (((9 * η) * S₀) * Real.exp ‖L_lin‖) fun w ↦
        (le_max_right _ _).trans (hpsiMod_bdd 1 (right_mem_Icc.mpr zero_le_one) w)
  have hη_D : η * D_den ≤ 1 / 2 := by
    have hη_le : η ≤ 1 / (2 * D_den) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_right hη_le hD_den.le
    have hcalc : 1 / (2 * D_den) * D_den = 1 / 2 := by field_simp
    linarith
  have hLT : (L_YZ : ℝ) * ‖(linearSplitCLE B C).symm.toContinuousLinearMap‖ < 1 := by
    rw [Real.coe_toNNReal _ (by positivity)]
    have hle_m : M_const * ‖(linearSplitCLE B C).symm.toContinuousLinearMap‖ ≤ D_den := by
      dsimp only [D_den]
      linarith [le_max_left (M_const * ‖(linearSplitCLE B C).symm.toContinuousLinearMap‖)
        ((1 + lam) / (1 - lam) * M_const)]
    have h1 : L_YZ_real * ‖(linearSplitCLE B C).symm.toContinuousLinearMap‖ =
        η * (M_const * ‖(linearSplitCLE B C).symm.toContinuousLinearMap‖) := by
      dsimp only [L_YZ_real]; ring
    have h2 : η * (M_const * ‖(linearSplitCLE B C).symm.toContinuousLinearMap‖) ≤ η * D_den :=
      mul_le_mul_of_nonneg_left hle_m hη_pos.le
    linarith
  have hκ : (1 + lam) / (1 - lam) * (L_YZ : ℝ) < 1 := by
    rw [Real.coe_toNNReal _ (by positivity)]
    have hle_m : (1 + lam) / (1 - lam) * M_const ≤ D_den := by
      dsimp only [D_den]
      linarith [le_max_right (M_const * ‖(linearSplitCLE B C).symm.toContinuousLinearMap‖)
        ((1 + lam) / (1 - lam) * M_const)]
    have h1 : (1 + lam) / (1 - lam) * L_YZ_real =
        η * ((1 + lam) / (1 - lam) * M_const) := by dsimp only [L_YZ_real]; ring
    have h2 : η * ((1 + lam) / (1 - lam) * M_const) ≤ η * D_den :=
      mul_le_mul_of_nonneg_left hle_m hη_pos.le
    linarith
  let H₁ := perkoHomeomorph B C Y Z hB hC hYZ_lip hLT hκ
  have hpsiMod1_eq : ∀ w, psiMod 1 w = nonlinearSplitMap B C ⇑Y ⇑Z w := fun w ↦ by
    refine Prod.ext ?_ ?_ <;>
      simp [nonlinearSplitMap_apply, Y, Z, linearSplitFlow_apply, linearMatrixFlow_apply,
        expMatrixCLE_apply, B, C, toEuclideanCLM_exp]
  have hpsiMod0 : ∀ t : ℝ, psiMod t 0 = 0 := fun t ↦ by
    have hg0 : gMod 0 = 0 := by simp [gMod, L_lin, hrMod0]
    have hconst : ∀ s : ℝ, HasDerivAt (fun _ : ℝ ↦ (0 : _)) (gMod 0) s := fun s ↦ by
      rw [hg0]; exact hasDerivAt_const s 0
    have heq := ODE.eq_globalSolution gMod hgMod_lip hconst
    exact (congrFun heq t).symm
  have hH₁0 : H₁ 0 = 0 :=
    perkoHomeomorph_zero B C Y Z hB hC hYZ_lip hLT hκ
      (by simp [Y, hpsiMod0]) (by simp [Z, hpsiMod0])
  have hH₁_cont_conj : ∀ (t : ℝ) w,
      H₁ (ODE.globalSolution gMod hgMod_lip w t) = linearSplitFlow P Q t (H₁ w) := by
    intro t w
    have havg1 := perkoFlowAvgMap_eq_perkoHomeomorph P Q Y Z hB hC hYZ_lip hLT hκ psiMod hpsiMod1_eq
      hpsiMod_bdd (psiMod t w)
    have havg2 := perkoFlowAvgMap_eq_perkoHomeomorph P Q Y Z hB hC hYZ_lip hLT hκ psiMod hpsiMod1_eq
      hpsiMod_bdd w
    have hconj_avg := perkoFlowAvgMap_conj P Q psiMod H₁
      (fun u ↦ by rw [hpsiMod1_eq]; exact perkoHomeomorph_conj B C Y Z hB hC hYZ_lip hLT hκ u) t w
    exact (havg1.symm.trans (hconj_avg.trans (congrArg (linearSplitFlow P Q t) havg2)))
  refine exists_local_conj_of_global_conj hS hsim hφ hgMod_lip hS₀ hsq_sub ?_ H₁ hH₁0 hH₁_cont_conj
  intro w hw
  dsimp only [gMod, rMod]
  rw [cutoffSplitRemainder_eq_of_sq_le hS₀ r hw]
  dsimp only [r, L_lin]
  exact add_sub_cancel _ _

/-- Global-flow corollary of `exists_hartmanGrobman_localHomeomorph_zero` when `IsODEFlow f φ`. -/
theorem exists_hartmanGrobman_localHomeomorph_zero_of_isODEFlow {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : IsOpen E)
    (h0E : (0 : EuclideanSpace ℝ (Fin n)) ∈ E) (hf : ContDiffOn ℝ 1 f E)
    (hhyp : IsHyperbolicFixedPt f 0) {φ : Flow ℝ (EuclideanSpace ℝ (Fin n))}
    (hφ : IsODEFlow f φ) :
    ∃ (U U₀ V : Set (EuclideanSpace ℝ (Fin n))) (T₀ : ℝ)
      (h0U : (0 : EuclideanSpace ℝ (Fin n)) ∈ U) (hU₀U : U₀ ⊆ U)
      (h0V : (0 : EuclideanSpace ℝ (Fin n)) ∈ V)
      (H_glob : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
      (H : U ≃ₜ V),
      IsOpen U ∧ U ⊆ E ∧ IsOpen U₀ ∧ (0 : EuclideanSpace ℝ (Fin n)) ∈ U₀ ∧
      IsOpen V ∧ 0 < T₀ ∧
      H ⟨0, h0U⟩ = ⟨0, h0V⟩ ∧
      (∀ (x₀ : EuclideanSpace ℝ (Fin n)) (hx₀ : x₀ ∈ U) (t : ℝ), t ∈ Ioo (-T₀) T₀ →
        H_glob (φ t x₀) = linearMatrixFlow (jacobianMatrix f 0) t (H ⟨x₀, hx₀⟩)) ∧
      (∀ (x₀ : EuclideanSpace ℝ (Fin n)) (hx₀ : x₀ ∈ U₀) (t : ℝ), t ∈ Ioo (-T₀) T₀ →
        ∃ hmem : φ t x₀ ∈ U,
          (H ⟨φ t x₀, hmem⟩ : EuclideanSpace ℝ (Fin n)) =
            linearMatrixFlow (jacobianMatrix f 0) t (H ⟨x₀, hU₀U hx₀⟩)) :=
  exists_hartmanGrobman_localHomeomorph_zero hE h0E hf hhyp fun x _ t _ ↦ isODEFlow_iff.1 hφ x t

/-- **Continuous-time local Hartman–Grobman theorem at a general hyperbolic fixed point
`xStar ∈ E`.** Translating coordinates by `x ↦ x - xStar`, `φ t x₀` near `xStar` is
topologically conjugate to `linearMatrixFlow (jacobianMatrix f xStar) t` near `0`. -/
theorem exists_hartmanGrobman_localHomeomorph {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {E : Set (EuclideanSpace ℝ (Fin n))} {xStar : EuclideanSpace ℝ (Fin n)}
    (hE : IsOpen E) (hxStarE : xStar ∈ E) (hf : ContDiffOn ℝ 1 f E)
    (hhyp : IsHyperbolicFixedPt f xStar) {φ : Flow ℝ (EuclideanSpace ℝ (Fin n))}
    (hφ : ∀ x ∈ E, ∀ t : ℝ, (∀ s ∈ uIcc 0 t, φ s x ∈ E) →
      HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t) :
    ∃ (U U₀ V : Set (EuclideanSpace ℝ (Fin n))) (T₀ : ℝ)
      (hxStarU : xStar ∈ U) (hU₀U : U₀ ⊆ U)
      (h0V : (0 : EuclideanSpace ℝ (Fin n)) ∈ V)
      (H_glob : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
      (H : U ≃ₜ V),
      IsOpen U ∧ U ⊆ E ∧ IsOpen U₀ ∧ xStar ∈ U₀ ∧
      IsOpen V ∧ 0 < T₀ ∧
      H ⟨xStar, hxStarU⟩ = ⟨0, h0V⟩ ∧
      (∀ (x₀ : EuclideanSpace ℝ (Fin n)) (hx₀ : x₀ ∈ U) (t : ℝ), t ∈ Ioo (-T₀) T₀ →
        H_glob (φ t x₀) = linearMatrixFlow (jacobianMatrix f xStar) t (H ⟨x₀, hx₀⟩)) ∧
      (∀ (x₀ : EuclideanSpace ℝ (Fin n)) (hx₀ : x₀ ∈ U₀) (t : ℝ), t ∈ Ioo (-T₀) T₀ →
        ∃ hmem : φ t x₀ ∈ U,
          (H ⟨φ t x₀, hmem⟩ : EuclideanSpace ℝ (Fin n)) =
            linearMatrixFlow (jacobianMatrix f xStar) t (H ⟨x₀, hU₀U hx₀⟩)) := by
  let f_s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ f (xStar + y)
  let E_s : Set (EuclideanSpace ℝ (Fin n)) := (fun y ↦ xStar + y) ⁻¹' E
  have hE_s : IsOpen E_s := hE.preimage (continuous_const.add continuous_id)
  have h0E_s : (0 : EuclideanSpace ℝ (Fin n)) ∈ E_s := by
    change xStar + 0 ∈ E
    simpa only [add_zero] using hxStarE
  have hf_s : ContDiffOn ℝ 1 f_s E_s :=
    hf.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hy ↦ hy)
  have hjac_eq : jacobianMatrix f_s 0 = jacobianMatrix f xStar := by
    ext i j
    rw [jacobianMatrix_apply, jacobianMatrix_apply]
    have hshift_fderiv : fderiv ℝ f_s 0 = fderiv ℝ f xStar := by
      have hf_at : HasFDerivAt f (fderiv ℝ f xStar) (xStar + 0) := by
        rw [add_zero]
        exact ((hf.differentiableOn one_ne_zero).differentiableAt (hE.mem_nhds hxStarE)).hasFDerivAt
      have hadd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ xStar + y)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) 0 :=
        (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin n))).const_add xStar
      have hcomp : HasFDerivAt f_s
          (fderiv ℝ f xStar ∘SL ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) 0 :=
        hf_at.comp 0 hadd
      rw [hcomp.fderiv, ContinuousLinearMap.comp_id]
    rw [hshift_fderiv]
  have hhyp_s : IsHyperbolicFixedPt f_s 0 := by
    rw [isHyperbolicFixedPt_iff, hjac_eq]
    refine ⟨?_, hhyp.2⟩
    change f (xStar + 0) = 0
    rw [add_zero]
    exact hhyp.1
  let φ_s : Flow ℝ (EuclideanSpace ℝ (Fin n)) :=
    { toFun := fun t y ↦ φ t (xStar + y) - xStar
      cont' := (φ.continuous continuous_fst
        (continuous_const.add continuous_snd)).sub continuous_const
      map_add' := fun s t y ↦ by
        change φ (s + t) (xStar + y) - xStar =
          φ s (xStar + (φ t (xStar + y) - xStar)) - xStar
        rw [add_sub_cancel, φ.map_add]
      map_zero' := fun y ↦ by
        change φ 0 (xStar + y) - xStar = y
        rw [φ.map_zero_apply, add_sub_cancel_left] }
  have hφ_s : ∀ y ∈ E_s, ∀ t : ℝ, (∀ s ∈ uIcc 0 t, φ_s s y ∈ E_s) →
      HasDerivAt (fun s ↦ φ_s s y) (f_s (φ_s t y)) t := by
    intro y hy t hsub
    have hsub' : ∀ s ∈ uIcc 0 t, φ s (xStar + y) ∈ E := fun s hs ↦ by
      have hm : φ_s s y ∈ E_s := hsub s hs
      change xStar + (φ s (xStar + y) - xStar) ∈ E at hm
      rwa [add_sub_cancel] at hm
    have hd := hφ (xStar + y) hy t hsub'
    refine (hd.sub_const xStar).congr_deriv ?_
    dsimp only [f_s, φ_s]
    rw [add_sub_cancel]
  obtain ⟨U_s, U₀_s, V, T₀, h0U_s, hU₀_sU, h0V, H_glob_s, H_s,
    hU_s, hU_sE, hU₀_s, h0U₀_s, hV, hT₀, hH_s0, hconj_s, hinv_s⟩ :=
    exists_hartmanGrobman_localHomeomorph_zero hE_s h0E_s hf_s hhyp_s hφ_s
  let U : Set (EuclideanSpace ℝ (Fin n)) := (fun x ↦ x - xStar) ⁻¹' U_s
  let U₀ : Set (EuclideanSpace ℝ (Fin n)) := (fun x ↦ x - xStar) ⁻¹' U₀_s
  have hU : IsOpen U := hU_s.preimage (continuous_id.sub continuous_const)
  have hUE : U ⊆ E := fun x hx ↦ by
    have hm := hU_sE hx
    change xStar + (x - xStar) ∈ E at hm
    rwa [add_sub_cancel] at hm
  have hxStarU : xStar ∈ U := by
    change xStar - xStar ∈ U_s
    rwa [sub_self]
  have hU₀ : IsOpen U₀ := hU₀_s.preimage (continuous_id.sub continuous_const)
  have hU₀U : U₀ ⊆ U := fun _ hx ↦ hU₀_sU hx
  have hxStarU₀ : xStar ∈ U₀ := by
    change xStar - xStar ∈ U₀_s
    rwa [sub_self]
  let H_glob : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    (Homeomorph.addRight (-xStar)).trans H_glob_s
  have hH_glob_apply : ∀ x, H_glob x = H_glob_s (x - xStar) := fun x ↦ by
    simp [H_glob, sub_eq_add_neg]
  let H : U ≃ₜ V :=
    { toFun := fun x ↦ H_s ⟨x.1 - xStar, x.2⟩
      invFun := fun v ↦ ⟨xStar + (H_s.symm v).1, by
        change xStar + (H_s.symm v).1 - xStar ∈ U_s
        rw [add_sub_cancel_left]
        exact (H_s.symm v).2⟩
      left_inv := fun x ↦ Subtype.ext (by
        change xStar + (H_s.symm (H_s ⟨x.1 - xStar, x.2⟩)).1 = x.1
        rw [H_s.symm_apply_apply, add_sub_cancel])
      right_inv := fun v ↦ by
        have h1 : (⟨xStar + (H_s.symm v).1 - xStar, by
            rw [add_sub_cancel_left]
            exact (H_s.symm v).2⟩ : U_s) = H_s.symm v := by
          ext
          simp
        dsimp only
        rw [h1, H_s.apply_symm_apply]
      continuous_toFun := H_s.continuous.comp
        ((continuous_subtype_val.sub continuous_const).subtype_mk fun x ↦ x.2)
      continuous_invFun := (continuous_const.add
        (continuous_subtype_val.comp H_s.symm.continuous)).subtype_mk fun v ↦ by
          change xStar + (H_s.symm v).1 - xStar ∈ U_s
          rw [add_sub_cancel_left]
          exact (H_s.symm v).2 }
  refine ⟨U, U₀, V, T₀, hxStarU, hU₀U, h0V, H_glob, H,
    hU, hUE, hU₀, hxStarU₀, hV, hT₀, ?_, ?_, ?_⟩
  · have h0_eq : (⟨xStar - xStar, hxStarU⟩ : U_s) = ⟨0, h0U_s⟩ := by ext; simp
    change H_s ⟨xStar - xStar, hxStarU⟩ = ⟨0, h0V⟩
    rw [h0_eq, hH_s0]
  · intro x₀ hx₀ t ht
    rw [hH_glob_apply, ← hjac_eq]
    have hφ_eq : φ t x₀ - xStar = φ_s t (x₀ - xStar) := by
      dsimp only [φ_s]
      rw [add_sub_cancel]
    rw [hφ_eq]
    exact hconj_s (x₀ - xStar) hx₀ t ht
  · intro x₀ hx₀ t ht
    obtain ⟨hmem_s, hconj_pt⟩ := hinv_s (x₀ - xStar) hx₀ t ht
    have hmem : φ t x₀ ∈ U := by
      change φ t x₀ - xStar ∈ U_s
      have hφ_eq : φ t x₀ - xStar = φ_s t (x₀ - xStar) := by
        dsimp only [φ_s]; rw [add_sub_cancel]
      rwa [hφ_eq]
    refine ⟨hmem, ?_⟩
    have hpt_eq : (⟨φ t x₀ - xStar, hmem⟩ : U_s) = ⟨φ_s t (x₀ - xStar), hmem_s⟩ := by
      ext; dsimp only [φ_s]; rw [add_sub_cancel]
    have hx₀_eq : (⟨x₀ - xStar, hU₀U hx₀⟩ : U_s) = ⟨x₀ - xStar, hU₀_sU hx₀⟩ := rfl
    change (H_s ⟨φ t x₀ - xStar, hmem⟩ : EuclideanSpace ℝ (Fin n)) =
      linearMatrixFlow (jacobianMatrix f xStar) t (H_s ⟨x₀ - xStar, hU₀U hx₀⟩)
    rw [hpt_eq, hx₀_eq, ← hjac_eq]
    exact hconj_pt

/-- **Concrete planar saddle benchmark for the continuous-time Hartman–Grobman theorem:**
near `0 ∈ ℝ²`, any flow `φ` generated by `planarSaddleField`
(`f(x₁, x₂) = (-x₁ + x₂², 2 x₂ - x₁²)`) is locally topologically conjugate to its linear
hyperbolic saddle flow `linearMatrixFlow (jacobianMatrix planarSaddleField 0)`. -/
theorem exists_hartmanGrobman_planarSaddleField_benchmark
    {φ : Flow ℝ (EuclideanSpace ℝ (Fin 2))} (hφ : IsODEFlow planarSaddleField φ) :
    ∃ (U U₀ V : Set (EuclideanSpace ℝ (Fin 2))) (T₀ : ℝ)
      (h0U : (0 : EuclideanSpace ℝ (Fin 2)) ∈ U) (hU₀U : U₀ ⊆ U)
      (h0V : (0 : EuclideanSpace ℝ (Fin 2)) ∈ V)
      (H_glob : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2))
      (H : U ≃ₜ V),
      IsOpen U ∧ IsOpen U₀ ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ U₀ ∧
      IsOpen V ∧ 0 < T₀ ∧
      H ⟨0, h0U⟩ = ⟨0, h0V⟩ ∧
      (∀ (x₀ : EuclideanSpace ℝ (Fin 2)) (hx₀ : x₀ ∈ U) (t : ℝ), t ∈ Ioo (-T₀) T₀ →
        H_glob (φ t x₀) =
          linearMatrixFlow (jacobianMatrix planarSaddleField 0) t (H ⟨x₀, hx₀⟩)) ∧
      (∀ (x₀ : EuclideanSpace ℝ (Fin 2)) (hx₀ : x₀ ∈ U₀) (t : ℝ), t ∈ Ioo (-T₀) T₀ →
        ∃ hmem : φ t x₀ ∈ U,
          (H ⟨φ t x₀, hmem⟩ : EuclideanSpace ℝ (Fin 2)) =
            linearMatrixFlow (jacobianMatrix planarSaddleField 0) t (H ⟨x₀, hU₀U hx₀⟩)) := by
  have hcd : ContDiff ℝ 1 planarSaddleField := by
    have h0 : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have h1 : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    let e := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 ↦ ℝ).symm
    have hcomp : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ e fun i : Fin 2 ↦
        if i = 0 then -y.ofLp 0 + y.ofLp 1 ^ 2 else 2 * y.ofLp 1 - y.ofLp 0 ^ 2) := by
      refine e.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
      fin_cases i
      · dsimp
        exact h0.neg.add (h1.pow 2)
      · dsimp
        exact (contDiff_const.mul h1).sub (h0.pow 2)
    exact hcomp
  obtain ⟨U, U₀, V, T₀, h0U, hU₀U, h0V, H_glob, H,
    hU, _, hU₀, h0U₀, hV, hT₀, hH0, hconj, hinv⟩ :=
    exists_hartmanGrobman_localHomeomorph_zero_of_isODEFlow isOpen_univ (mem_univ 0)
      hcd.contDiffOn isHyperbolicFixedPt_planar_saddle_benchmark hφ
  exact ⟨U, U₀, V, T₀, h0U, hU₀U, h0V, H_glob, H, hU, hU₀, h0U₀, hV, hT₀, hH0, hconj, hinv⟩

end HartmanGrobmanMain

end Papers.arxiv_2512_01050
