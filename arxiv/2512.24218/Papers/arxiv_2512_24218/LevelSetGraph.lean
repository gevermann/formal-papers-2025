module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhki Hosoya, "An Equivalence Result on the
   Order of Differentiability in Frobenius' Theorem", arXiv:2512.24218 (v3),
   https://arxiv.org/abs/2512.24218, DOI: https://doi.org/10.23952/cot.2027.11. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2512_24218.Defs
public import Papers.arxiv_2512_24218.JacobiIntegrability
public import Papers.arxiv_2512_24218.NikliborcPDE

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2512_24218.NormalSolutionLemmas
import Papers.arxiv_2512_24218.SubmanifoldDefs

/-!
# Implicit Level-Set Graph Extraction and Jacobi Necessary Condition (Lemma 5)

Formalization of Lemma 5 and the consequent necessity of Jacobi's
integrability condition whenever local normal solutions exist everywhere, for Yuhki Hosoya's "An
Equivalence Result on the Order of Differentiability in Frobenius' Theorem" (`arXiv:2512.24218v3`).

## Main declarations

- `TotalDiffEq.exists_levelSetGraph_of_isNormalSolutionAround`: Lemma 5, extracting for each `z
  ∈ (x_n* - δ, x_n* + δ)` the unique `C^1` graph
  `E^z : W → (x_n* - ε, x_n* + ε)` of the level set `u(y, E^z(y)) = u(\tilde{x}^*, z)`, showing
  `E^z` solves the Nikliborc PDE `∇ E^z = f(·, E^z(·))` with boundary condition
  `E^z(\tilde{x}^*) = z`, and proving `SatisfiesJacobiAt g xStar` when `g` is differentiable at
  `xStar`.
- `TotalDiffEq.satisfiesJacobiAt_of_isNormalSolutionAround_of_differentiableAt`: standalone
  pointwise Jacobi integrability extraction without box separation assumptions.
- `TotalDiffEq.satisfiesJacobi_of_forall_exists_isNormalSolutionAround`: almost-everywhere Jacobi
  integrability on `U` from local normal solution existence via Rademacher's theorem.

## Source correspondence

Read against `LI4.tex` (`arXiv:2512.24218v3`):
- Section 3.2, Lemma 5 (`\label{EQ}`, lines 310-336): implicit level-set graph
  `E^{x_n}`, partial differential equation, boundary condition `E^{x_n}(\tilde{x}^*) = x_n`
  (`LI4.tex:315`), and pointwise Jacobi condition at points of differentiability of `g`. Includes
  the explicit domain-membership guard `(\tilde{x}, x_n^* ± ε) ∈ V` for the boundary inequalities
  in `LI4.tex:312` alongside `openBox xStar ε ⊆ V`.
- Section 3.5, proof of Theorem 1 (lines 417-418): necessity of `SatisfiesJacobi U g`.

## Formalization Notes

None.
-/

public section

noncomputable section

open ContinuousLinearMap Filter Function InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace Papers.arxiv_2512_24218

namespace TotalDiffEq

section LevelSetGraph

private lemma strictMonoOn_Icc_of_Ioo {a b : ℝ} {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc a b)) (hmono : StrictMonoOn f (Ioo a b)) :
    StrictMonoOn f (Icc a b) := by
  intro s hs t ht hst
  let m₁ : ℝ := (2 * s + t) / 3
  let m₂ : ℝ := (s + 2 * t) / 3
  have hm₁_mem : m₁ ∈ Ioo a b := by
    dsimp only [m₁]
    exact ⟨by linarith [hs.1, ht.1, hst], by linarith [hs.2, ht.2, hst]⟩
  have hm₂_mem : m₂ ∈ Ioo a b := by
    dsimp only [m₂]
    exact ⟨by linarith [hs.1, ht.1, hst], by linarith [hs.2, ht.2, hst]⟩
  have hm_lt : m₁ < m₂ := by dsimp [m₁, m₂]; linarith
  have hs_le : f s ≤ f m₁ := by
    have hsm₁ : s < m₁ := by dsimp [m₁]; linarith
    have htend : Tendsto f (𝓝[Ioo s m₁] s) (𝓝 (f s)) :=
      (hcont s hs).mono_left (nhdsWithin_mono s fun x hx ↦
        ⟨hs.1.trans hx.1.le, hx.2.le.trans hm₁_mem.2.le⟩)
    have hle : ∀ᶠ x in 𝓝[Ioo s m₁] s, f x ≤ f m₁ :=
      eventually_mem_nhdsWithin.mono fun x hx ↦
        (hmono ⟨hs.1.trans_lt hx.1, hx.2.trans hm₁_mem.2⟩ hm₁_mem hx.2).le
    have : NeBot (𝓝[Ioo s m₁] s) := by
      rw [nhdsWithin_Ioo_eq_nhdsGT hsm₁]
      infer_instance
    exact le_of_tendsto htend hle
  have ht_ge : f m₂ ≤ f t := by
    have hm₂t : m₂ < t := by dsimp [m₂]; linarith
    have htend : Tendsto f (𝓝[Ioo m₂ t] t) (𝓝 (f t)) :=
      (hcont t ht).mono_left (nhdsWithin_mono t fun x hx ↦
        ⟨hm₂_mem.1.le.trans hx.1.le, hx.2.le.trans ht.2⟩)
    have hle : ∀ᶠ x in 𝓝[Ioo m₂ t] t, f m₂ ≤ f x :=
      eventually_mem_nhdsWithin.mono fun x hx ↦
        (hmono hm₂_mem ⟨hm₂_mem.1.trans hx.1, hx.2.trans_le ht.2⟩ hx.1).le
    have : NeBot (𝓝[Ioo m₂ t] t) := by
      rw [nhdsWithin_Ioo_eq_nhdsLT hm₂t]
      infer_instance
    exact ge_of_tendsto htend hle
  exact hs_le.trans_lt ((hmono hm₁_mem hm₂_mem hm_lt).trans_le ht_ge)

private lemma joinLast_add_smul_eVec_lastIdx {n : ℕ} [NeZero n]
    (y : EuclideanSpace ℝ (Fin (n - 1))) (a t : ℝ) :
    joinLast y a + t • eVec (lastIdx n) = joinLast y (a + t) := by
  ext k
  rcases eq_lastIdx_or_exists_castInit k with rfl | ⟨i, rfl⟩
  · simp
  · simp [castInit_ne_lastIdx]

private lemma add_smul_eVec_lastIdx_eq_joinLast {n : ℕ} [NeZero n]
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    x + t • eVec (lastIdx n) = joinLast (projInit x) (coordLast x + t) := by
  conv_lhs => rw [← joinLast_projInit_coordLast x]
  exact joinLast_add_smul_eVec_lastIdx _ _ _

private def joinLastCLM (n : ℕ) [NeZero n] :
    (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).symm.trans
    (splitLastLIE n).symm.toContinuousLinearEquiv).toContinuousLinearMap

private lemma strictMonoOn_lastCoord_of_openBox {n : ℕ} [NeZero n]
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_lip : LocallyLipschitzOn U g) (hu : IsNormalSolutionAround U g xStar V u)
    (hmono_xStar :
      ∃ η > 0, StrictMonoOn (fun t : ℝ ↦ u (xStar + t • eVec (lastIdx n))) (Ioo (-η) η))
    {ε : ℝ} (hε : 0 < ε) (hopen : openBox xStar ε ⊆ V)
    (hlast : ∀ x ∈ openBox xStar ε, coordLast (g x) ≠ 0)
    {y : EuclideanSpace ℝ (Fin (n - 1))} (hy : y ∈ openBox (projInit xStar) ε) :
    StrictMonoOn (fun t : ℝ ↦ u (joinLast y t))
      (Ioo (coordLast xStar - ε) (coordLast xStar + ε)) := by
  let V' : Set (EuclideanSpace ℝ (Fin n)) := openBox xStar ε
  have hV'_open : IsOpen V' := isOpen_openBox xStar ε
  have hV'_conn : IsConnected V' :=
    ⟨⟨xStar, center_mem_openBox hε⟩, (convex_openBox xStar ε).isPreconnected⟩
  have huV' : IsNormalSolution U g V' u := hu.2.restrict_isOpen hV'_open hopen
  have hinner_nz : ∀ x ∈ V', ⟪g x, eVec (lastIdx n)⟫ ≠ 0 := by
    intro x hx
    simpa [coordLast_def] using hlast x hx
  have hall_mono := (exists_strictMonoOn_line_iff_forall_of_isConnected hg_lip huV' hV'_conn
    hinner_nz).1 ⟨xStar, center_mem_openBox hε, hmono_xStar⟩
  let x_y : EuclideanSpace ℝ (Fin n) := joinLast y (coordLast xStar)
  have hx_y_mem : x_y ∈ V' :=
    joinLast_mem_openBox_iff.2 ⟨hy, ⟨by linarith, by linarith⟩⟩
  obtain ⟨ηy, hηy_pos, hηy_mono⟩ := hall_mono x_y hx_y_mem
  have hline_mono : IsMonotoneIntervalOn (fun t : ℝ ↦ u (x_y + t • eVec (lastIdx n)))
      (Ioo (-ε) ε) := by
    refine isMonotoneIntervalOn_line_of_convex huV' (convex_Ioo (-ε) ε) ?_ ?_
    · intro t ht
      rw [joinLast_add_smul_eVec_lastIdx]
      exact joinLast_mem_openBox_iff.2 ⟨hy, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    · intro t ht
      rw [joinLast_add_smul_eVec_lastIdx]
      exact hinner_nz _ (joinLast_mem_openBox_iff.2 ⟨hy, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩)
  have hstrict_Ioo : StrictMonoOn (fun t : ℝ ↦ u (x_y + t • eVec (lastIdx n))) (Ioo (-ε) ε) := by
    rcases isMonotoneIntervalOn_iff.1 hline_mono with hm | ha
    · exact hm
    · exfalso
      let s : ℝ := min ηy ε / 2
      have hs_pos : 0 < s := half_pos (lt_min hηy_pos hε)
      have hsη : s ∈ Ioo (-ηy) ηy :=
        ⟨by linarith, (half_lt_self (lt_min hηy_pos hε)).trans_le (min_le_left _ _)⟩
      have hsε : s ∈ Ioo (-ε) ε :=
        ⟨by linarith, (half_lt_self (lt_min hηy_pos hε)).trans_le (min_le_right _ _)⟩
      have h1 := hηy_mono ⟨neg_lt_zero.2 hηy_pos, hηy_pos⟩ hsη hs_pos
      have h2 := ha ⟨neg_lt_zero.2 hε, hε⟩ hsε hs_pos
      exact lt_asymm h1 h2
  intro t₁ ht₁ t₂ ht₂ hlt
  have ht₁' : t₁ - coordLast xStar ∈ Ioo (-ε) ε := ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
  have ht₂' : t₂ - coordLast xStar ∈ Ioo (-ε) ε := ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩
  have heq₁ : x_y + (t₁ - coordLast xStar) • eVec (lastIdx n) = joinLast y t₁ := by
    rw [joinLast_add_smul_eVec_lastIdx]; ring_nf
  have heq₂ : x_y + (t₂ - coordLast xStar) • eVec (lastIdx n) = joinLast y t₂ := by
    rw [joinLast_add_smul_eVec_lastIdx]; ring_nf
  simpa [heq₁, heq₂] using hstrict_Ioo ht₁' ht₂' (sub_lt_sub_right hlt (coordLast xStar))

private lemma contDiffOn_graph_of_sliceChart {n : ℕ} [NeZero n]
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {ε : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsNormalSolution U g V u)
    (hopen : openBox xStar ε ⊆ V)
    (hlast : ∀ x ∈ openBox xStar ε, coordLast (g x) ≠ 0)
    {W : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hW : IsOpen W)
    (hW_sub : W ⊆ openBox (projInit xStar) ε)
    {c₀ : ℝ} {E : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hE_mem : ∀ y ∈ W, E y ∈ Ioo (coordLast xStar - ε) (coordLast xStar + ε))
    (hE_eq : ∀ y ∈ W, u (joinLast y (E y)) = c₀)
    (hE_uniq : ∀ y ∈ W, ∀ e' ∈ Ioo (coordLast xStar - ε) (coordLast xStar + ε),
      u (joinLast y e') = c₀ → e' = E y) :
    ContDiffOn ℝ 1 E W := by
  intro y₀ hy₀W
  refine ContDiffAt.contDiffWithinAt ?_
  let p₀ : EuclideanSpace ℝ (Fin n) := joinLast y₀ (E y₀)
  have hp₀_box : p₀ ∈ openBox xStar ε :=
    joinLast_mem_openBox_iff.2 ⟨hW_sub hy₀W, hE_mem y₀ hy₀W⟩
  have hp₀_V : p₀ ∈ V := hopen hp₀_box
  let X : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ V | u x = c₀}
  have hp₀_X : p₀ ∈ X := ⟨hp₀_V, hE_eq y₀ hy₀W⟩
  rcases isNormalSolution_iff.1 hu with ⟨-, -, -, hman, hnorm, -, -⟩
  have hX_man : IsEuclideanSubmanifold 1 (n - 1) X := hman c₀
  obtain ⟨Z, W₀, e, hZ, hp₀Z, hW₀, -, h0W₀, hep₀, hes, het, hslice, he_cd, hes_cd⟩ :=
    hX_man.exists_slice_chart hp₀_X
  let Φ : (Fin (n - 1) → ℝ) → EuclideanSpace ℝ (Fin (n - 1)) :=
    fun ξ ↦ projInit (e.symm (ξ, 0))
  have hpair_cd : ContDiffAt ℝ 1
      (fun ξ : Fin (n - 1) → ℝ ↦ (ξ, (0 : Fin (n - (n - 1)) → ℝ))) 0 :=
    contDiffAt_id.prodMk contDiffAt_const
  have hes_at : ContDiffAt ℝ 1 e.symm (0 : (Fin (n - 1) → ℝ) × (Fin (n - (n - 1)) → ℝ)) :=
    hes_cd.contDiffAt (hW₀.mem_nhds h0W₀)
  have hes_at0 : ContDiffAt ℝ 1 e.symm ((0 : Fin (n - 1) → ℝ), (0 : Fin (n - (n - 1)) → ℝ)) :=
    hes_at
  have hΦ_cd : ContDiffAt ℝ 1 Φ 0 :=
    contDiff_projInit.contDiffAt.comp (0 : Fin (n - 1) → ℝ)
      (hes_at0.comp (0 : Fin (n - 1) → ℝ) hpair_cd)
  let f' : (Fin (n - 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) := fderiv ℝ Φ 0
  have hinj : Function.Injective f' := by
    rw [injective_iff_map_eq_zero]
    intro ξ hξ0
    let ι : (Fin (n - 1) → ℝ) →L[ℝ] (Fin (n - 1) → ℝ) × (Fin (n - (n - 1)) → ℝ) :=
      ContinuousLinearMap.inl ℝ (Fin (n - 1) → ℝ) (Fin (n - (n - 1)) → ℝ)
    have hΦ_fderiv : f' = (projInitCLM n) ∘L (fderiv ℝ e.symm 0) ∘L ι := by
      have hd1 : HasFDerivAt (fun ξ : Fin (n - 1) → ℝ ↦ (ξ, (0 : Fin (n - (n - 1)) → ℝ)))
          ι 0 :=
        (hasFDerivAt_id 0).prodMk (hasFDerivAt_const _ 0)
      have hd2 : HasFDerivAt e.symm (fderiv ℝ e.symm 0)
          ((0 : Fin (n - 1) → ℝ), (0 : Fin (n - (n - 1)) → ℝ)) :=
        (hes_at.differentiableAt one_ne_zero).hasFDerivAt
      have hd3 : HasFDerivAt Φ ((projInitCLM n) ∘L (fderiv ℝ e.symm 0) ∘L ι) 0 :=
        (projInitCLM n).hasFDerivAt.comp (0 : Fin (n - 1) → ℝ)
          (hd2.comp (0 : Fin (n - 1) → ℝ) hd1)
      exact hd3.fderiv
    let v : EuclideanSpace ℝ (Fin n) := fderiv ℝ e.symm 0 (ξ, 0)
    have hv_proj : projInit v = 0 := by
      have hev : (projInitCLM n) (fderiv ℝ e.symm 0 (ι ξ)) = 0 := by
        simpa [hΦ_fderiv] using hξ0
      exact hev
    have hv_tan : v ∈ euclideanTangentSpace X p₀ := by
      let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ e.symm (t • ξ, 0)
      have hcont_l : Continuous (fun t : ℝ ↦ (t • ξ, (0 : Fin (n - (n - 1)) → ℝ))) := by fun_prop
      have h00 : ((0 : Fin (n - 1) → ℝ), (0 : Fin (n - (n - 1)) → ℝ)) ∈ W₀ := h0W₀
      have hnhds : (fun t : ℝ ↦ (t • ξ, (0 : Fin (n - (n - 1)) → ℝ))) ⁻¹' W₀ ∈ 𝓝 (0 : ℝ) :=
        hcont_l.continuousAt.tendsto.eventually
          (hW₀.mem_nhds (by simpa only [zero_smul] using h00))
      obtain ⟨r, hr, hrW₀⟩ := Metric.mem_nhds_iff.1 hnhds
      have hγ_maps : MapsTo γ (Ioo (-r) r) X := fun t ht ↦ by
        have htW₀ : (t • ξ, (0 : Fin (n - (n - 1)) → ℝ)) ∈ e.target :=
          het ▸ hrW₀ (by simpa [Real.dist_eq, abs_lt] using ht)
        have heγ : e (γ t) = (t • ξ, 0) := e.right_inv htW₀
        exact (hslice (γ t) (hes ▸ e.map_target htW₀)).2 (by simp [heγ])
      have hγ_line : HasDerivAt (fun t : ℝ ↦ (t • ξ, (0 : Fin (n - (n - 1)) → ℝ)))
          (ξ, (0 : Fin (n - (n - 1)) → ℝ)) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ t • ξ) ξ 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const ξ
        exact h1.prodMk (hasDerivAt_const 0 _)
      have hγ_deriv : HasDerivAt γ v 0 := by
        have hd2 : HasFDerivAt e.symm (fderiv ℝ e.symm 0) ((0 : ℝ) • ξ, 0) := by
          rw [zero_smul]
          exact (hes_at.differentiableAt one_ne_zero).hasFDerivAt
        exact hd2.comp_hasDerivAt 0 hγ_line
      have hγ0 : γ 0 = p₀ := by
        simp only [γ, zero_smul]
        change e.symm (0 : (Fin (n - 1) → ℝ) × (Fin (n - (n - 1)) → ℝ)) = p₀
        rw [← hep₀, e.left_inv (hes ▸ hp₀Z)]
      rw [← hγ0, ← hγ_deriv.deriv]
      exact deriv_mem_euclideanTangentSpace hr hγ_maps hγ_deriv.differentiableAt
    have hv_orth : ⟪g p₀, v⟫ = 0 :=
      isNormalVectorField_iff.1 (hnorm c₀) p₀ hp₀_X v hv_tan
    have hv_form : v = coordLast v • eVec (lastIdx n) := by
      conv_lhs => rw [← joinLast_projInit_coordLast v, hv_proj]
      rw [← joinLast_zero_one, ← joinLast_smul, smul_zero, mul_one]
    have hcoord_zero : coordLast v = 0 := by
      rw [hv_form, inner_smul_right, inner_eVec_right, ← coordLast_def] at hv_orth
      exact (mul_eq_zero.1 hv_orth).resolve_right (hlast p₀ hp₀_box)
    have hv0 : v = 0 := by rw [hv_form, hcoord_zero, zero_smul]
    have he_at : DifferentiableAt ℝ e p₀ :=
      (he_cd.contDiffAt (hZ.mem_nhds hp₀Z)).differentiableAt one_ne_zero
    have hleft_id : e ∘ e.symm =ᶠ[𝓝 (0 : (Fin (n - 1) → ℝ) × (Fin (n - (n - 1)) → ℝ))] id :=
      eventually_of_mem (hW₀.mem_nhds h0W₀) fun w hw ↦ e.right_inv (het ▸ hw)
    have hcomp_id : fderiv ℝ e p₀ ∘L fderiv ℝ e.symm 0 = ContinuousLinearMap.id ℝ _ := by
      have hsymm0 : e.symm 0 = p₀ := by rw [← hep₀, e.left_inv (hes ▸ hp₀Z)]
      have he' : HasFDerivAt e (fderiv ℝ e p₀) (e.symm 0) := by
        rw [hsymm0]
        exact he_at.hasFDerivAt
      have hes' : HasFDerivAt e.symm (fderiv ℝ e.symm 0) 0 :=
        (hes_at.differentiableAt one_ne_zero).hasFDerivAt
      exact ((he'.comp 0 hes').congr_of_eventuallyEq hleft_id.symm).unique (hasFDerivAt_id 0)
    have hpair0 : ((ξ, (0 : Fin (n - (n - 1)) → ℝ)) :
        (Fin (n - 1) → ℝ) × (Fin (n - (n - 1)) → ℝ)) = 0 := by
      have h := DFunLike.congr_fun hcomp_id (ξ, 0)
      change fderiv ℝ e p₀ v = (ξ, 0) at h
      rw [hv0, map_zero] at h
      exact h.symm
    exact congrArg Prod.fst hpair0
  have hfin : Module.finrank ℝ (Fin (n - 1) → ℝ) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (n - 1))) := by
    simp
  have hsurj : Function.Surjective f' :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hinj
  let eΦ : (Fin (n - 1) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
    (LinearEquiv.ofBijective f'.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  have hΦ_deriv : HasFDerivAt Φ (eΦ : (Fin (n - 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n - 1))) 0 :=
    (hΦ_cd.differentiableAt one_ne_zero).hasFDerivAt
  have hΦ0 : Φ 0 = y₀ := by
    have hsymm0 : e.symm (0 : (Fin (n - 1) → ℝ) × (Fin (n - (n - 1)) → ℝ)) = p₀ := by
      rw [← hep₀, e.left_inv (hes ▸ hp₀Z)]
    change projInit (e.symm (0, 0)) = y₀
    rw [show ((0, 0) : (Fin (n - 1) → ℝ) × (Fin (n - (n - 1)) → ℝ)) = 0 from rfl, hsymm0]
    exact projInit_joinLast y₀ (E y₀)
  let ψ : EuclideanSpace ℝ (Fin (n - 1)) → (Fin (n - 1) → ℝ) :=
    hΦ_cd.localInverse hΦ_deriv one_ne_zero
  have hψ_cd : ContDiffAt ℝ 1 ψ y₀ := hΦ0 ▸ hΦ_cd.to_localInverse hΦ_deriv one_ne_zero
  have hΦ_strict := hΦ_cd.hasStrictFDerivAt hΦ_deriv one_ne_zero
  have hψ_tend : Tendsto ψ (𝓝 y₀) (𝓝 0) := by
    simpa only [ψ, hΦ0, ContDiffAt.localInverse] using hΦ_strict.localInverse_tendsto
  have hψ_inv : ∀ᶠ y in 𝓝 y₀, Φ (ψ y) = y := by
    simpa only [ψ, hΦ0, ContDiffAt.localInverse] using hΦ_strict.eventually_right_inverse
  have hψ0 : ψ y₀ = 0 := by
    simpa only [ψ, hΦ0] using hΦ_cd.localInverse_apply_image hΦ_deriv one_ne_zero
  let q : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n) := fun y ↦ e.symm (ψ y, 0)
  have hq_pair_cd : ContDiffAt ℝ 1
      (fun y ↦ (ψ y, (0 : Fin (n - (n - 1)) → ℝ))) y₀ :=
    hψ_cd.prodMk contDiffAt_const
  have h0eq : (ψ y₀, (0 : Fin (n - (n - 1)) → ℝ)) =
      (0 : (Fin (n - 1) → ℝ) × (Fin (n - (n - 1)) → ℝ)) := by
    rw [hψ0]; rfl
  have hes_at' : ContDiffAt ℝ 1 e.symm (ψ y₀, (0 : Fin (n - (n - 1)) → ℝ)) :=
    h0eq.symm ▸ hes_at
  have hq_full_cd : ContDiffAt ℝ 1 q y₀ := hes_at'.comp y₀ hq_pair_cd
  have hq_cd : ContDiffAt ℝ 1 (fun y ↦ coordLast (q y)) y₀ :=
    contDiff_coordLast.contDiffAt.comp y₀ hq_full_cd
  have hev_pair : ∀ᶠ y in 𝓝 y₀, (ψ y, (0 : Fin (n - (n - 1)) → ℝ)) ∈ W₀ :=
    ((continuous_id.prodMk continuous_const).continuousAt.tendsto.comp hψ_tend).eventually
      (hW₀.mem_nhds h0W₀)
  have hq_box : ∀ᶠ y in 𝓝 y₀, q y ∈ openBox xStar ε := by
    have hq0 : q y₀ = p₀ := by
      change e.symm (ψ y₀, 0) = p₀
      rw [hψ0, show ((0, 0) : (Fin (n - 1) → ℝ) × (Fin (n - (n - 1)) → ℝ)) = 0 from rfl,
        ← hep₀, e.left_inv (hes ▸ hp₀Z)]
    exact hq_full_cd.continuousAt.tendsto.eventually
      ((isOpen_openBox xStar ε).mem_nhds (hq0 ▸ hp₀_box))
  have hev_E : E =ᶠ[𝓝 y₀] fun y ↦ coordLast (q y) := by
    filter_upwards [hW.mem_nhds hy₀W, hψ_inv, hev_pair, hq_box] with y hyW hΦy hyW₀ hqbox
    have hq_tgt : (ψ y, (0 : Fin (n - (n - 1)) → ℝ)) ∈ e.target := het ▸ hyW₀
    have hqZ : q y ∈ Z := hes ▸ e.map_target hq_tgt
    have heq2 : (e (q y)).2 = 0 := by simp [q, e.right_inv hq_tgt]
    have hqX : q y ∈ X := (hslice (q y) hqZ).2 heq2
    have hproj_q : projInit (q y) = y := hΦy
    have hq_join : joinLast y (coordLast (q y)) = q y := by
      simpa only [hproj_q] using joinLast_projInit_coordLast (q y)
    have hq_join_box : joinLast y (coordLast (q y)) ∈ openBox xStar ε := hq_join.symm ▸ hqbox
    have hlast_mem : coordLast (q y) ∈ Ioo (coordLast xStar - ε) (coordLast xStar + ε) :=
      (joinLast_mem_openBox_iff.1 hq_join_box).2
    exact (hE_uniq y hyW (coordLast (q y)) hlast_mem (hq_join.symm ▸ hqX.2)).symm
  exact hq_cd.congr_of_eventuallyEq hev_E

/-- **Lemma 5 (`\label{EQ}`, `LI4.tex:310-336`)**:
For each `z ∈ I = (x_n* - δ, x_n* + δ)`, there uniquely exists a `C^1` function
`E : W → (x_n* - ε, x_n* + ε)` on `W = openBox (projInit xStar) δ` satisfying
`u (joinLast y (E y)) = u (joinLast (projInit xStar) z)` for all `y ∈ W` (with explicit
domain-membership guard `(\tilde{x}, x_n^* ± ε) ∈ V` for the boundary inequalities in
`LI4.tex:312`). Moreover, `E` solves the Nikliborc PDE `∇ E(y) = nikliborcRatioField g (y, E(y))`
on `W` with boundary condition `E (projInit xStar) = z` (`LI4.tex:315`), and if `g` is
differentiable at `xStar`, then `g` satisfies Jacobi's integrability condition at `xStar`. -/
theorem exists_levelSetGraph_of_isNormalSolutionAround {n : ℕ} [NeZero n]
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_lip : LocallyLipschitzOn U g) (hu : IsNormalSolutionAround U g xStar V u)
    (hmono_xStar :
      ∃ η > 0, StrictMonoOn (fun t : ℝ ↦ u (xStar + t • eVec (lastIdx n))) (Ioo (-η) η))
    {ε δ : ℝ} (hε : 0 < ε) (hopen : openBox xStar ε ⊆ V)
    (hlast : ∀ x ∈ openBox xStar ε, coordLast (g x) ≠ 0)
    (hδ : 0 < δ) (hδε : δ < ε)
    (hend : ∀ y ∈ openBox (projInit xStar) δ,
      joinLast y (coordLast xStar - ε) ∈ V ∧ joinLast y (coordLast xStar + ε) ∈ V)
    (hsep : ∀ y ∈ openBox (projInit xStar) δ,
      ∀ z ∈ Ioo (coordLast xStar - δ) (coordLast xStar + δ),
        u (joinLast y (coordLast xStar - ε)) < u (joinLast (projInit xStar) z) ∧
        u (joinLast (projInit xStar) z) < u (joinLast y (coordLast xStar + ε))) :
    (∀ z ∈ Ioo (coordLast xStar - δ) (coordLast xStar + δ),
      ∃ E : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
        ContDiffOn ℝ 1 E (openBox (projInit xStar) δ) ∧
        IsNikliborcPDESolution {p | joinLast p.1 p.2 ∈ openBox xStar ε}
          (nikliborcRatioField g) (openBox (projInit xStar) δ) (projInit xStar) z E ∧
        (∀ y ∈ openBox (projInit xStar) δ,
          E y ∈ Ioo (coordLast xStar - ε) (coordLast xStar + ε) ∧
          u (joinLast y (E y)) = u (joinLast (projInit xStar) z) ∧
          (∀ e' ∈ Ioo (coordLast xStar - ε) (coordLast xStar + ε),
            u (joinLast y e') = u (joinLast (projInit xStar) z) → e' = E y) ∧
          gradient E y = nikliborcRatioField g (y, E y)) ∧
        E (projInit xStar) = z) ∧
    (DifferentiableAt ℝ g xStar → SatisfiesJacobiAt g xStar) := by
  classical
  let W : Set (EuclideanSpace ℝ (Fin (n - 1))) := openBox (projInit xStar) δ
  let I : Set ℝ := Ioo (coordLast xStar - δ) (coordLast xStar + δ)
  let J : Set ℝ := Ioo (coordLast xStar - ε) (coordLast xStar + ε)
  let U₀ : Set (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) := {p | joinLast p.1 p.2 ∈ openBox xStar ε}
  have hW_open : IsOpen W := isOpen_openBox (projInit xStar) δ
  have hW_sub : W ⊆ openBox (projInit xStar) ε := openBox_subset_openBox hδε.le
  have hmono_y : ∀ y ∈ openBox (projInit xStar) ε,
      StrictMonoOn (fun t : ℝ ↦ u (joinLast y t)) J := fun y hy ↦
    strictMonoOn_lastCoord_of_openBox hg_lip hu hmono_xStar hε hopen hlast hy
  have hex_E : ∀ z ∈ I, ∃ E : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
      ContDiffOn ℝ 1 E W ∧
      IsNikliborcPDESolution U₀ (nikliborcRatioField g) W (projInit xStar) z E ∧
      (∀ y ∈ W, E y ∈ J ∧
        u (joinLast y (E y)) = u (joinLast (projInit xStar) z) ∧
        (∀ e' ∈ J, u (joinLast y e') = u (joinLast (projInit xStar) z) → e' = E y) ∧
        gradient E y = nikliborcRatioField g (y, E y)) ∧
      E (projInit xStar) = z := by
    intro z hzI
    have hzJ : z ∈ J := ⟨by linarith [hzI.1], by linarith [hzI.2]⟩
    have hex_pt : ∀ y ∈ W, ∃ e ∈ J, u (joinLast y e) = u (joinLast (projInit xStar) z) := by
      intro y hyW
      let φ : ℝ → ℝ := fun t ↦ u (joinLast y t)
      have hseg_V : ∀ t ∈ Icc (coordLast xStar - ε) (coordLast xStar + ε), joinLast y t ∈ V := by
        intro t ht
        rcases eq_or_lt_of_le ht.1 with rfl | hlo
        · exact (hend y hyW).1
        · rcases eq_or_lt_of_le ht.2 with rfl | hhi
          · exact (hend y hyW).2
          · exact hopen (joinLast_mem_openBox_iff.2 ⟨hW_sub hyW, ⟨hlo, hhi⟩⟩)
      have hφ_cont : ContinuousOn φ (Icc (coordLast xStar - ε) (coordLast xStar + ε)) :=
        hu.2.continuousOn.comp (continuous_joinLast.comp
          (continuous_const.prodMk continuous_id) |>.continuousOn) hseg_V
      have hbounds := hsep y hyW z hzI
      obtain ⟨e, he_icc, he_eq⟩ := intermediate_value_Icc (by linarith :
        coordLast xStar - ε ≤ coordLast xStar + ε) hφ_cont ⟨hbounds.1.le, hbounds.2.le⟩
      have hne_lo : e ≠ coordLast xStar - ε := fun h0 ↦ by
        rw [h0] at he_eq; exact hbounds.1.ne he_eq
      have hne_hi : e ≠ coordLast xStar + ε := fun h0 ↦ by
        rw [h0] at he_eq; exact hbounds.2.ne' he_eq
      exact ⟨e, ⟨lt_of_le_of_ne he_icc.1 hne_lo.symm, lt_of_le_of_ne he_icc.2 hne_hi⟩, he_eq⟩
    let E : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun y ↦
      if hy : y ∈ W then Classical.choose (hex_pt y hy) else z
    have hE_spec : ∀ y (hy : y ∈ W),
        E y ∈ J ∧ u (joinLast y (E y)) = u (joinLast (projInit xStar) z) := fun y hy ↦ by
      simpa only [E, hy, ↓reduceDIte] using Classical.choose_spec (hex_pt y hy)
    have hE_uniq : ∀ y ∈ W, ∀ e' ∈ J,
        u (joinLast y e') = u (joinLast (projInit xStar) z) → e' = E y := by
      intro y hy e' he'J heq
      have hEy := hE_spec y hy
      exact (hmono_y y (hW_sub hy)).injOn he'J hEy.1 (heq.trans hEy.2.symm)
    have hE_bdry : E (projInit xStar) = z := by
      have h0W : projInit xStar ∈ W := center_mem_openBox hδ
      exact (hE_uniq (projInit xStar) h0W z hzJ rfl).symm
    have hE_cd : ContDiffOn ℝ 1 E W :=
      contDiffOn_graph_of_sliceChart hu.2 hopen hlast hW_open hW_sub
        (fun y hy ↦ (hE_spec y hy).1) (fun y hy ↦ (hE_spec y hy).2) hE_uniq
    have hE_grad : ∀ y ∈ W, gradient E y = nikliborcRatioField g (y, E y) := by
      intro y hyW
      let q : EuclideanSpace ℝ (Fin n) := joinLast y (E y)
      have hq_box : q ∈ openBox xStar ε :=
        joinLast_mem_openBox_iff.2 ⟨hW_sub hyW, (hE_spec y hyW).1⟩
      have hqV : q ∈ V := hopen hq_box
      let c₀ : ℝ := u (joinLast (projInit xStar) z)
      let X : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ V | u x = c₀}
      have hqX : q ∈ X := ⟨hqV, (hE_spec y hyW).2⟩
      have hE_diff : DifferentiableAt ℝ E y :=
        (hE_cd.contDiffAt (hW_open.mem_nhds hyW)).differentiableAt one_ne_zero
      ext i
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hW_open y hyW
      let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
        joinLast (y + t • eVec i) (E (y + t • eVec i))
      have hγ_maps : MapsTo γ (Ioo (-r) r) X := fun t ht ↦ by
        have hytW : y + t • eVec i ∈ W := hball <| by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eVec, mul_one,
            Real.norm_eq_abs]
          exact abs_lt.2 ht
        exact ⟨hopen (joinLast_mem_openBox_iff.2 ⟨hW_sub hytW, (hE_spec _ hytW).1⟩),
          (hE_spec _ hytW).2⟩
      have hline : HasDerivAt (fun t : ℝ ↦ y + t • eVec i) (eVec i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (eVec (n := n - 1) i)).const_add y
      have hE_line : HasDerivAt (fun t : ℝ ↦ E (y + t • eVec i)) (fderiv ℝ E y (eVec i)) 0 :=
        hE_diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
      have hγ_deriv : HasDerivAt γ (joinLast (eVec i) (fderiv ℝ E y (eVec i))) 0 :=
        (joinLastCLM n).hasFDerivAt.comp_hasDerivAt 0 (HasDerivAt.prodMk hline hE_line)
      have htan : joinLast (eVec i) (fderiv ℝ E y (eVec i)) ∈ euclideanTangentSpace X q := by
        have hγ0 : γ 0 = q := by simp [γ, q]
        rw [← hγ0, ← hγ_deriv.deriv]
        exact deriv_mem_euclideanTangentSpace hr hγ_maps hγ_deriv.differentiableAt
      have horth := isNormalVectorField_iff.1
        ((isNormalSolution_iff.1 hu.2).2.2.2.2.1 c₀) q hqX _ htan
      have hj : joinLast (eVec i) (fderiv ℝ E y (eVec i)) =
          eVec (castInit n i) + gradient E y i • eVec (lastIdx n) := by
        rw [← joinLast_eVec_castInit, ← joinLast_zero_one, ← joinLast_smul, ← joinLast_add]
        simp [gradient_apply_eq_fderiv_eVec]
      rw [hj, inner_add_right, inner_smul_right, inner_eVec_right, inner_eVec_right] at horth
      have hlast_ne : coordLast (g q) ≠ 0 := hlast q hq_box
      have hlast_ne' : g q (lastIdx n) ≠ 0 := by simpa [coordLast_def] using hlast_ne
      rw [nikliborcRatioField_apply, coordLast_def]
      exact eq_div_of_mul_eq hlast_ne'
        (show gradient E y i * g q (lastIdx n) = -g q (castInit n i) by linarith)
    have hE_pde : IsNikliborcPDESolution U₀ (nikliborcRatioField g) W (projInit xStar) z E :=
      isNikliborcPDESolution_iff.2 ⟨hE_cd, hE_bdry,
        fun y hy ↦ joinLast_mem_openBox_iff.2 ⟨hW_sub hy, (hE_spec y hy).1⟩, hE_grad⟩
    exact ⟨E, hE_cd, hE_pde,
      fun y hy ↦ ⟨(hE_spec y hy).1, (hE_spec y hy).2, hE_uniq y hy, hE_grad y hy⟩, hE_bdry⟩
  refine ⟨hex_E, fun hg_diff ↦ ?_⟩
  have hzI : coordLast xStar ∈ I := ⟨by linarith, by linarith⟩
  obtain ⟨Ez, hEz_cd, hEz_pde, -, hEz_bdry⟩ := hex_E (coordLast xStar) hzI
  let yStar : EuclideanSpace ℝ (Fin (n - 1)) := projInit xStar
  let pStar : EuclideanSpace ℝ (Fin (n - 1)) × ℝ := (yStar, coordLast xStar)
  let f : EuclideanSpace ℝ (Fin (n - 1)) × ℝ → EuclideanSpace ℝ (Fin (n - 1)) :=
    nikliborcRatioField g
  have hpStar_join : joinLast pStar.1 pStar.2 = xStar := joinLast_projInit_coordLast xStar
  have hlast_star : coordLast (g (joinLast pStar.1 pStar.2)) ≠ 0 := by
    rw [hpStar_join]
    exact hlast xStar (center_mem_openBox hε)
  have hg_diff' : DifferentiableAt ℝ g (joinLast pStar.1 pStar.2) := by rwa [hpStar_join]
  have hf_diff : DifferentiableAt ℝ f pStar :=
    differentiableAt_nikliborcRatioField hg_diff' hlast_star
  have hEz_diff : DifferentiableAt ℝ Ez yStar :=
    (hEz_cd.contDiffAt (hW_open.mem_nhds (center_mem_openBox hδ))).differentiableAt one_ne_zero
  have hpair_fd : HasFDerivAt (fun y ↦ (y, Ez y))
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n - 1)))).prod (fderiv ℝ Ez yStar))
      yStar :=
    (hasFDerivAt_id yStar).prodMk hEz_diff.hasFDerivAt
  have hf_at : HasFDerivAt f (fderiv ℝ f pStar) (yStar, Ez yStar) := by
    rw [show Ez yStar = coordLast xStar from hEz_bdry]
    exact hf_diff.hasFDerivAt
  let f'' : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] ℝ :=
    (toDual ℝ (EuclideanSpace ℝ (Fin (n - 1)))).toContinuousLinearMap ∘L
      (fderiv ℝ f pStar ∘L
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n - 1)))).prod (fderiv ℝ Ez yStar)))
  have hev_fd : ∀ᶠ y in 𝓝 yStar, HasFDerivAt Ez (fderiv ℝ Ez y) y := by
    filter_upwards [hW_open.mem_nhds (center_mem_openBox hδ)] with y hy
    exact ((hEz_cd.contDiffAt (hW_open.mem_nhds hy)).differentiableAt one_ne_zero).hasFDerivAt
  have hev_eq : fderiv ℝ Ez =ᶠ[𝓝 yStar]
      ((toDual ℝ (EuclideanSpace ℝ (Fin (n - 1)))).toContinuousLinearMap ∘
        (f ∘ fun y ↦ (y, Ez y))) := by
    filter_upwards [hW_open.mem_nhds (center_mem_openBox hδ)] with y hy
    have hgrad_y := (isNikliborcPDESolution_iff.1 hEz_pde).2.2.2 y hy
    change fderiv ℝ Ez y =
      (toDual ℝ (EuclideanSpace ℝ (Fin (n - 1)))) (nikliborcRatioField g (y, Ez y))
    rw [← hgrad_y, toDual_gradient]
  have hf'_at : HasFDerivAt (fderiv ℝ Ez) f'' yStar := by
    have hcomp : HasFDerivAt
        ((toDual ℝ (EuclideanSpace ℝ (Fin (n - 1)))).toContinuousLinearMap ∘
          (f ∘ fun y ↦ (y, Ez y))) f'' yStar :=
      (toDual ℝ (EuclideanSpace ℝ (Fin (n - 1)))).toContinuousLinearMap.hasFDerivAt.comp
        yStar (hf_at.comp (f := fun y ↦ (y, Ez y)) yStar hpair_fd)
    exact hcomp.congr_of_eventuallyEq hev_eq
  have hsymm : ∀ v w, f'' v w = f'' w v := second_derivative_symmetric_of_eventually hev_fd hf'_at
  have hNik : SatisfiesNikliborcAt f pStar := by
    rw [satisfiesNikliborcAt_iff]
    intro i j
    have hev_entry (a b : Fin (n - 1)) : f'' (eVec b) (eVec a) = nikliborcEntry f pStar a b := by
      have hfd_eval : fderiv ℝ Ez yStar (eVec b) = f pStar b := by
        have h := congrArg (fun v : EuclideanSpace ℝ (Fin (n - 1)) ↦ v b)
          ((isNikliborcPDESolution_iff.1 hEz_pde).2.2.2 yStar (center_mem_openBox hδ))
        rw [gradient_apply_eq_fderiv_eVec] at h
        rw [hEz_bdry] at h
        exact h
      have hsplit : ((eVec b, f pStar b) : EuclideanSpace ℝ (Fin (n - 1)) × ℝ) =
          (eVec b, 0) + f pStar b • (0, 1) := by
        ext <;> simp
      change (toDual ℝ (EuclideanSpace ℝ (Fin (n - 1))))
          (fderiv ℝ f pStar (eVec b, fderiv ℝ Ez yStar (eVec b))) (eVec a) =
        nikliborcEntry f pStar a b
      rw [hfd_eval, hsplit, map_add, map_smul, map_add, map_smul]
      simp [nikliborcEntry_def, mul_comm]
    rw [← hev_entry i j, ← hev_entry j i]
    exact hsymm (eVec j) (eVec i)
  exact hpStar_join ▸ (satisfiesJacobiAt_iff_satisfiesNikliborcAt_ratio hg_diff' hlast_star).2 hNik

/-- Separation-box helper: given a continuous `u` on open `V` containing `closedBox xStar ε` that
is strictly increasing along the last coordinate on `Icc (coordLast xStar - ε) (coordLast xStar +
ε)` at `projInit xStar`, there exists `δ ∈ (0, ε)` satisfying the Lemma 5 separation bounds
`u (joinLast y (coordLast xStar - ε)) < u (joinLast (projInit xStar) z) < u (joinLast y ...)`
on `openBox (projInit xStar) δ × Ioo (coordLast xStar - δ) (coordLast xStar + δ)`. -/
theorem exists_delta_sep_of_strictMonoOn_lastCoord {n : ℕ} [NeZero n]
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V)
    {xStar : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u V)
    {ε : ℝ} (hε : 0 < ε) (hclosed : closedBox xStar ε ⊆ V)
    (hmono_center : StrictMonoOn (fun t : ℝ ↦ u (joinLast (projInit xStar) t))
      (Icc (coordLast xStar - ε) (coordLast xStar + ε))) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧
      ∀ y ∈ openBox (projInit xStar) δ,
        ∀ z ∈ Ioo (coordLast xStar - δ) (coordLast xStar + δ),
          u (joinLast y (coordLast xStar - ε)) < u (joinLast (projInit xStar) z) ∧
          u (joinLast (projInit xStar) z) < u (joinLast y (coordLast xStar + ε)) := by
  let yStar : EuclideanSpace ℝ (Fin (n - 1)) := projInit xStar
  let zStar : ℝ := coordLast xStar
  have hlt_lo : u (joinLast yStar (zStar - ε)) < u xStar := by
    have heq : xStar = joinLast yStar zStar := (joinLast_projInit_coordLast xStar).symm
    rw [heq]
    exact hmono_center ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hlt_hi : u xStar < u (joinLast yStar (zStar + ε)) := by
    have heq : xStar = joinLast yStar zStar := (joinLast_projInit_coordLast xStar).symm
    rw [heq]
    exact hmono_center ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  let c₀ : ℝ := (u (joinLast yStar (zStar - ε)) + u xStar) / 2
  let c₁ : ℝ := (u xStar + u (joinLast yStar (zStar + ε))) / 2
  have hc₀_lo : u (joinLast yStar (zStar - ε)) < c₀ := by dsimp [c₀]; linarith
  have hc₀_hi : c₀ < u xStar := by dsimp [c₀]; linarith
  have hc₁_lo : u xStar < c₁ := by dsimp [c₁]; linarith
  have hc₁_hi : c₁ < u (joinLast yStar (zStar + ε)) := by dsimp [c₁]; linarith
  have hxStarV : xStar ∈ V := hclosed (center_mem_closedBox hε.le)
  have hloV : joinLast yStar (zStar - ε) ∈ V := hclosed <|
    joinLast_mem_closedBox_iff.2 ⟨center_mem_closedBox hε.le, ⟨le_rfl, by linarith⟩⟩
  have hhiV : joinLast yStar (zStar + ε) ∈ V := hclosed <|
    joinLast_mem_closedBox_iff.2 ⟨center_mem_closedBox hε.le, ⟨by linarith, le_rfl⟩⟩
  let g_lo : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ joinLast y (zStar - ε)
  let g_hi : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ joinLast y (zStar + ε)
  have hg_lo_cont : Continuous g_lo :=
    continuous_joinLast.comp (continuous_id.prodMk continuous_const)
  have hg_hi_cont : Continuous g_hi :=
    continuous_joinLast.comp (continuous_id.prodMk continuous_const)
  have hcont_y_lo : ContinuousAt (fun y : EuclideanSpace ℝ (Fin (n - 1)) ↦
      u (joinLast y (zStar - ε))) yStar :=
    (hu_cont.continuousAt (hV.mem_nhds hloV)).comp_of_eq (hg_lo_cont.continuousAt (x := yStar)) rfl
  have hcont_y_hi : ContinuousAt (fun y : EuclideanSpace ℝ (Fin (n - 1)) ↦
      u (joinLast y (zStar + ε))) yStar :=
    (hu_cont.continuousAt (hV.mem_nhds hhiV)).comp_of_eq (hg_hi_cont.continuousAt (x := yStar)) rfl
  have hcont_z : ContinuousAt (fun z : ℝ ↦ u (joinLast yStar z)) zStar :=
    (hu_cont.continuousAt (hV.mem_nhds hxStarV)).comp_of_eq
      (continuous_joinLast.comp (continuous_const.prodMk continuous_id) |>.continuousAt)
      (joinLast_projInit_coordLast xStar)
  have hnhds_y : {y | u (joinLast y (zStar - ε)) < c₀ ∧ c₁ < u (joinLast y (zStar + ε))} ∈
      𝓝 yStar :=
    (hcont_y_lo.tendsto.eventually (isOpen_Iio.mem_nhds hc₀_lo)).and
      (hcont_y_hi.tendsto.eventually (isOpen_Ioi.mem_nhds hc₁_hi))
  have hnhds_z : {z | c₀ < u (joinLast yStar z) ∧ u (joinLast yStar z) < c₁} ∈ 𝓝 zStar :=
    (hcont_z.tendsto.eventually (isOpen_Ioi.mem_nhds (show c₀ < u (joinLast yStar zStar) by
      simpa only [yStar, zStar, joinLast_projInit_coordLast] using hc₀_hi))).and
      (hcont_z.tendsto.eventually (isOpen_Iio.mem_nhds (show u (joinLast yStar zStar) < c₁ by
        simpa only [yStar, zStar, joinLast_projInit_coordLast] using hc₁_lo)))
  have hopen_y : ∃ r₁ > 0, openBox yStar r₁ ⊆
      {y | u (joinLast y (zStar - ε)) < c₀ ∧ c₁ < u (joinLast y (zStar + ε))} := by
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hnhds_y
    obtain ⟨r₁, hr₁, hbox⟩ := exists_closedBox_subset_of_isOpen isOpen_ball (mem_ball_self hρ)
    exact ⟨r₁, hr₁, (openBox_subset_closedBox _ _).trans (hbox.trans hball)⟩
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := hopen_y
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.mem_nhds_iff.1 hnhds_z
  let δ : ℝ := min (ε / 2) (min r₁ r₂)
  refine ⟨δ, lt_min (half_pos hε) (lt_min hr₁ hr₂),
    (min_le_left _ _).trans_lt (half_lt_self hε), fun y hy z hz ↦ ?_⟩
  have hy₁ : y ∈ openBox yStar r₁ :=
    openBox_subset_openBox ((min_le_right _ _).trans (min_le_left _ _)) hy
  have hz₂ : z ∈ ball zStar r₂ := by
    rw [mem_ball, Real.dist_eq, abs_lt]
    have hδr₂ : δ ≤ r₂ := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [hz.1, hδr₂], by linarith [hz.2, hδr₂]⟩
  exact ⟨(hr₁_sub hy₁).1.trans (hr₂_sub hz₂).1, (hr₂_sub hz₂).2.trans (hr₁_sub hy₁).2⟩

/-- Pointwise Jacobi integrability at `xStar` whenever a normal solution exists around `xStar`,
`g` is locally Lipschitz on open `U` and nonzero at `xStar`, and `g` is differentiable at
`xStar`. -/
theorem satisfiesJacobiAt_of_isNormalSolutionAround_of_differentiableAt {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_lip : LocallyLipschitzOn U g) (hg0 : g xStar ≠ 0)
    (hu : IsNormalSolutionAround U g xStar V u) (hg_diff : DifferentiableAt ℝ g xStar) :
    SatisfiesJacobiAt g xStar := by
  have : NeZero n := neZero_of_vec_ne_zero hg0
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin n, g xStar k₀ ≠ 0 := by
    by_contra! hzero
    exact hg0 (by ext k; exact hzero k)
  let L := swapCoordLIE k₀ (lastIdx n)
  let U' : Set (EuclideanSpace ℝ (Fin n)) := L ⁻¹' U
  let V' : Set (EuclideanSpace ℝ (Fin n)) := L ⁻¹' V
  let g' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := L ∘ g ∘ L
  let x' : EuclideanSpace ℝ (Fin n) := L xStar
  let u₀' : EuclideanSpace ℝ (Fin n) → ℝ := u ∘ L
  have hg'_lip : LocallyLipschitzOn U' g' := (locallyLipschitzOn_comp_swapCoordLIE_iff k₀
    (lastIdx n)).2 fun x hx ↦ by
      obtain ⟨K, t, ht, hLt⟩ := hg_lip hx
      exact ⟨‖L.toContinuousLinearMap‖₊ * K, t, ht,
        L.toContinuousLinearMap.lipschitzWith.comp_lipschitzOnWith hLt⟩
  have hx'U' : x' ∈ U' := by simp [U', x', L, hu.2.subset hu.1]
  have hx'V' : x' ∈ V' := by simp [V', x', L, hu.1]
  have hu₀' : IsNormalSolutionAround U' g' x' V' u₀' :=
    ⟨hx'V', hu.2.comp_swapCoordLIE k₀ (lastIdx n)⟩
  have hV'_open : IsOpen V' := hu₀'.2.isOpen
  have hlast' : coordLast (g' x') ≠ 0 := by
    simpa [g', x', L, coordLast_def] using hk₀
  have hg'_contV : ContinuousOn g' V' := hg'_lip.continuousOn.mono hu₀'.2.subset
  let S : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ V' | coordLast (g' x) ≠ 0}
  have hS_open : IsOpen S :=
    (continuous_coordLast.comp_continuousOn hg'_contV).isOpen_inter_preimage hV'_open
      isOpen_compl_singleton
  have hx'S : x' ∈ S := ⟨hx'V', hlast'⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := exists_closedBox_subset_of_isOpen hS_open hx'S
  let ε : ℝ := r / 2
  have hε_pos : 0 < ε := half_pos hr_pos
  have hclosed_S : closedBox x' ε ⊆ S :=
    (closedBox_subset_closedBox (half_le_self hr_pos.le)).trans hr_sub
  have hclosed_V' : closedBox x' ε ⊆ V' := hclosed_S.trans fun _ hx ↦ hx.1
  have hopen_V' : openBox x' ε ⊆ V' := (openBox_subset_closedBox x' ε).trans hclosed_V'
  have hlast_box : ∀ x ∈ closedBox x' ε, coordLast (g' x) ≠ 0 := fun x hx ↦ (hclosed_S hx).2
  have hline_mono : IsMonotoneIntervalOn (fun t : ℝ ↦ u₀' (x' + t • eVec (lastIdx n)))
      (Icc (-ε) ε) := by
    refine isMonotoneIntervalOn_line_of_isNormalSolution hu₀'.2 (a := -ε) (b := ε) ?_ ?_
    · intro t ht
      refine hclosed_V' ?_
      rw [add_smul_eVec_lastIdx_eq_joinLast]
      exact joinLast_mem_closedBox_iff.2 ⟨center_mem_closedBox hε_pos.le,
        ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    · intro t ht
      rw [add_smul_eVec_lastIdx_eq_joinLast]
      have hx_mem : joinLast (projInit x') (coordLast x' + t) ∈ closedBox x' ε :=
        joinLast_mem_closedBox_iff.2 ⟨center_mem_closedBox hε_pos.le,
          ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
      simpa [coordLast_def] using hlast_box _ hx_mem
  have hex_signed : ∃ u' : EuclideanSpace ℝ (Fin n) → ℝ,
      IsNormalSolutionAround U' g' x' V' u' ∧
      StrictMonoOn (fun t : ℝ ↦ u' (x' + t • eVec (lastIdx n))) (Icc (-ε) ε) := by
    rcases isMonotoneIntervalOn_iff.1 hline_mono with hm | ha
    · exact ⟨u₀', hu₀', hm⟩
    · exact ⟨-u₀', ⟨hx'V', hu₀'.2.neg⟩, fun s hs t ht hst ↦ neg_lt_neg (ha hs ht hst)⟩
  obtain ⟨u', hu', hu'_mono⟩ := hex_signed
  have hu'_center : StrictMonoOn (fun t : ℝ ↦ u' (joinLast (projInit x') t))
      (Icc (coordLast x' - ε) (coordLast x' + ε)) := by
    intro s hs t ht hst
    have hs' : s - coordLast x' ∈ Icc (-ε) ε := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have ht' : t - coordLast x' ∈ Icc (-ε) ε := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have heqs : x' + (s - coordLast x') • eVec (lastIdx n) = joinLast (projInit x') s := by
      rw [add_smul_eVec_lastIdx_eq_joinLast]; ring_nf
    have heqt : x' + (t - coordLast x') • eVec (lastIdx n) = joinLast (projInit x') t := by
      rw [add_smul_eVec_lastIdx_eq_joinLast]; ring_nf
    simpa [heqs, heqt] using hu'_mono hs' ht' (sub_lt_sub_right hst (coordLast x'))
  obtain ⟨δ, hδ_pos, hδε, hsep⟩ := exists_delta_sep_of_strictMonoOn_lastCoord hV'_open
    hu'.2.continuousOn hε_pos hclosed_V' hu'_center
  have hend : ∀ y ∈ openBox (projInit x') δ,
      joinLast y (coordLast x' - ε) ∈ V' ∧ joinLast y (coordLast x' + ε) ∈ V' := fun y hy ↦ by
    have hyc : y ∈ closedBox (projInit x') ε :=
      (openBox_subset_closedBox _ _).trans (closedBox_subset_closedBox hδε.le) hy
    exact ⟨hclosed_V' (joinLast_mem_closedBox_iff.2 ⟨hyc, ⟨le_rfl, by linarith⟩⟩),
      hclosed_V' (joinLast_mem_closedBox_iff.2 ⟨hyc, ⟨by linarith, le_rfl⟩⟩)⟩
  have hJac' : SatisfiesJacobiAt g' x' := by
    refine (exists_levelSetGraph_of_isNormalSolutionAround hg'_lip hu'
      ⟨ε, hε_pos, hu'_mono.mono Ioo_subset_Icc_self⟩ hε_pos hopen_V'
      (fun x hx ↦ hlast_box x (openBox_subset_closedBox x' ε hx)) hδ_pos hδε hend hsep).2 ?_
    have h1 : DifferentiableAt ℝ (g ∘ L) x' := by
      rw [differentiableAt_comp_swapCoordLIE_iff]
      simpa [x', L] using hg_diff
    exact L.toContinuousLinearEquiv.differentiableAt.comp x' h1
  have hJac : SatisfiesJacobiAt g' (L xStar) := hJac'
  rw [satisfiesJacobiAt_comp_swapCoordLIE_iff] at hJac
  simpa [L] using hJac

/-- **Necessity of Jacobi's condition (`LI4.tex` lines 417-418):** if `U` is open, `g` is locally
Lipschitz and nowhere vanishing on `U`, and a normal solution exists around every point of `U`,
then `g` satisfies Jacobi's integrability condition almost everywhere on `U`. -/
theorem satisfiesJacobi_of_forall_exists_isNormalSolutionAround {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LocallyLipschitzOn U g) (hg0 : ∀ x ∈ U, g x ≠ 0)
    (hex : ∀ xStar ∈ U, ∃ V u, IsNormalSolutionAround U g xStar V u) :
    SatisfiesJacobi U g := by
  rw [satisfiesJacobi_iff]
  filter_upwards [LocallyLipschitzOn.ae_differentiableAt_of_isOpen hU hg_lip] with x hx_diff hxU
  obtain ⟨V, u, hu⟩ := hex x hxU
  exact satisfiesJacobiAt_of_isNormalSolutionAround_of_differentiableAt hg_lip (hg0 x hxU) hu
    (hx_diff hxU)

end LevelSetGraph

end TotalDiffEq

end Papers.arxiv_2512_24218
