module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingfan Xia, Zhenwei Lin, Qi Deng,
   "Revisiting Randomized Smoothing: Nonsmooth Nonconvex Optimization Beyond Global Lipschitz
   Continuity", arXiv:2508.13496, https://arxiv.org/abs/2508.13496. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Generalized Subgradient Growth, Local Lipschitz Continuity, and Calculus Rules

Formalizes Section 1.3 (variational-analysis bridges), Section 2 (`HasSubgradGrowth`, Lemma 1,
Examples 1–5, the non-polynomial growth witness `x ↦ exp |x| - x ^ 3`, and Proposition 1 on
nonsmooth compositions), and Appendix B (`IsAlphaRadiusContinuous` and its subgradient-bound
converse) of Xia, Lin, and Deng (`arXiv:2508.13496`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2508_13496

open Filter Function Metric Set Topology
open scoped NNReal Pointwise RealInnerProductSpace

/-! ### Section 1.3: Canonical Clarke and Goldstein Subdifferential Bridges -/

section SubdiffBridges

private lemma toDual_eq_innerSL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (g : H) : InnerProductSpace.toDual ℝ H g = innerSL ℝ g := by
  ext v; rfl

/-- On any real Hilbert space, `NonsmoothOptimization.clarkeGradSet` and
`VariationalAnalysis.clarkeGradSubdiff` coincide identically. -/
@[scoped simp]
theorem clarkeGradSet_eq_clarkeGradSubdiff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → ℝ) (x : H) :
    NonsmoothOptimization.clarkeGradSet f x = VariationalAnalysis.clarkeGradSubdiff f x := by
  ext g
  rw [NonsmoothOptimization.mem_clarkeGradSet_iff, VariationalAnalysis.mem_clarkeGradSubdiff_iff,
    toDual_eq_innerSL]

/-- In finite dimensions, for any locally Lipschitz scalar function `f : E → ℝ`, the Clarke
subdifferential coincides with the convex hull of limiting Fréchet gradients (`main.tex` eq. in
Section 1.3). -/
theorem clarkeGradSubdiff_eq_convexHull_limiting_gradients {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} (hf : LocallyLipschitz f)
    (x : E) :
    VariationalAnalysis.clarkeGradSubdiff f x =
      convexHull ℝ {g : E | ∃ u : ℕ → E, Tendsto u atTop (𝓝 x) ∧
        (∀ k, DifferentiableAt ℝ f (u k)) ∧ Tendsto (fun k ↦ gradient f (u k)) atTop (𝓝 g)} := by
  have hloc : VariationalAnalysis.IsLocallyLipschitzAt f x :=
    VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hf x
  let L := (InnerProductSpace.toDual ℝ E).symm
  have heq : VariationalAnalysis.clarkeGradSubdiff f x =
      L.toLinearMap '' VariationalAnalysis.clarkeJacobian f x := by
    rw [VariationalAnalysis.clarkeJacobian_eq_clarkeSubdiff hloc,
      ← clarkeGradSet_eq_clarkeGradSubdiff, NonsmoothOptimization.clarkeGradSet_def]
    rfl
  rw [heq, VariationalAnalysis.clarkeJacobian_def, L.toLinearMap.image_convexHull]
  congr 1; ext g; constructor
  · rintro ⟨M, ⟨u, hux, hud, huf⟩, rfl⟩
    refine ⟨u, hux, hud, ?_⟩
    simpa [L, gradient, Function.comp_def] using (L.continuous.tendsto M).comp huf
  · rintro ⟨u, hux, hud, hug⟩
    refine ⟨InnerProductSpace.toDual ℝ E g, ⟨u, hux, hud, ?_⟩, L.apply_symm_apply _⟩
    have h := ((InnerProductSpace.toDual ℝ E).continuous.tendsto g).comp hug
    exact h.congr fun k ↦ by simp [gradient]

/-- In finite dimensions, for any locally Lipschitz `f : E → ℝ`, the Goldstein `δ`-subdifferential
`NonsmoothOptimization.goldsteinSubdiff f δ x` equals the unclosed convex hull
`convexHull ℝ (⋃ y ∈ closedBall x δ, clarkeGradSubdiff f y)` (`main.tex` Section 1.3). -/
theorem goldsteinSubdiff_eq_convexHull_biUnion {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} (hf : LocallyLipschitz f)
    (δ : ℝ) (x : E) :
    NonsmoothOptimization.goldsteinSubdiff f δ x =
      convexHull ℝ (⋃ y ∈ closedBall x δ, VariationalAnalysis.clarkeGradSubdiff f y) := by
  rw [NonsmoothOptimization.goldsteinSubdiff_def, NonsmoothOptimization.clarkeGradBall_def]
  simp_rw [clarkeGradSet_eq_clarkeGradSubdiff]
  let L := (InnerProductSpace.toDual ℝ E).symm
  have hball : (⋃ y ∈ closedBall x δ, VariationalAnalysis.clarkeGradSubdiff f y) =
      L.toLinearMap '' (⋃ y ∈ closedBall x δ, VariationalAnalysis.clarkeJacobian f y) := by
    ext g; simp only [mem_iUnion, exists_prop, mem_image]
    constructor
    · rintro ⟨y, hy, hg⟩
      have hloc := VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hf y
      refine ⟨InnerProductSpace.toDual ℝ E g, ⟨y, hy, ?_⟩,
        (InnerProductSpace.toDual ℝ E).symm_apply_apply g⟩
      rw [VariationalAnalysis.clarkeJacobian_eq_clarkeSubdiff hloc, toDual_eq_innerSL]
      exact hg
    · rintro ⟨M, ⟨y, hy, hM⟩, rfl⟩
      have hloc := VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hf y
      refine ⟨y, hy, ?_⟩
      rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff]
      change innerSL ℝ (L M) ∈ VariationalAnalysis.clarkeSubdiff f y
      rw [← toDual_eq_innerSL, LinearIsometryEquiv.apply_symm_apply,
        ← VariationalAnalysis.clarkeJacobian_eq_clarkeSubdiff hloc]
      exact hM
  have hcpt : IsCompact
      (convexHull ℝ (⋃ y ∈ closedBall x δ, VariationalAnalysis.clarkeGradSubdiff f y)) := by
    rw [hball, ← L.toLinearMap.image_convexHull]
    exact (VariationalAnalysis.isCompact_goldsteinJacobian (G := f) (δ := δ) (x := x)
      fun z _ ↦ hf z).image L.continuous
  exact hcpt.isClosed.closure_eq

end SubdiffBridges

/-! ### Section 2: Definition 1 (`HasSubgradGrowth`) and Lemma 1 (`lem:lipschitz-1`) -/

/-- **Definition 1 (`def:lipschitz`)**: A locally Lipschitz mapping `f : E → F` satisfies the
`(α, β)`-subgradient growth condition if `α : E → ℝ` and `β : E → ℝ → ℝ` are continuous on `E` and
`E × [0, ∞)` respectively, nonnegative, `β x` is non-decreasing on `[0, ∞)`, every Clarke
generalized Jacobian element at `x` has operator norm at most `α x`, and
`|α x - α y| ≤ β x ‖y - x‖` for all `x, y : E`. -/
structure HasSubgradGrowth {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (α : E → ℝ) (β : E → ℝ → ℝ) : Prop where
  locallyLipschitz : LocallyLipschitz f
  continuous_alpha : Continuous α
  alpha_nonneg : ∀ x, 0 ≤ α x
  continuousOn_beta : ContinuousOn (Function.uncurry β) (Set.univ ×ˢ Set.Ici 0)
  beta_nonneg : ∀ x ⦃r⦄, 0 ≤ r → 0 ≤ β x r
  monotoneOn_beta : ∀ x, MonotoneOn (β x) (Set.Ici 0)
  norm_clarkeJacobian_le : ∀ x, ∀ M ∈ VariationalAnalysis.clarkeJacobian f x, ‖M‖ ≤ α x
  abs_alpha_sub_le : ∀ x y, |α x - α y| ≤ β x ‖y - x‖

/-- Logical characterization of `HasSubgradGrowth`. -/
theorem hasSubgradGrowth_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {α : E → ℝ} {β : E → ℝ → ℝ} :
    HasSubgradGrowth f α β ↔
      LocallyLipschitz f ∧ Continuous α ∧ (∀ x, 0 ≤ α x) ∧
        ContinuousOn (Function.uncurry β) (Set.univ ×ˢ Set.Ici 0) ∧
        (∀ x ⦃r⦄, 0 ≤ r → 0 ≤ β x r) ∧ (∀ x, MonotoneOn (β x) (Set.Ici 0)) ∧
        (∀ x, ∀ M ∈ VariationalAnalysis.clarkeJacobian f x, ‖M‖ ≤ α x) ∧
        (∀ x y, |α x - α y| ≤ β x ‖y - x‖) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- Scalar Hilbert-space characterization of `HasSubgradGrowth` in finite dimensions in terms of
`VariationalAnalysis.clarkeGradSubdiff`. -/
@[simp]
theorem hasSubgradGrowth_real_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} :
    HasSubgradGrowth f α β ↔
      LocallyLipschitz f ∧ Continuous α ∧ (∀ x, 0 ≤ α x) ∧
        ContinuousOn (Function.uncurry β) (Set.univ ×ˢ Set.Ici 0) ∧
        (∀ x ⦃r⦄, 0 ≤ r → 0 ≤ β x r) ∧ (∀ x, MonotoneOn (β x) (Set.Ici 0)) ∧
        (∀ x, ∀ g ∈ VariationalAnalysis.clarkeGradSubdiff f x, ‖g‖ ≤ α x) ∧
        (∀ x y, |α x - α y| ≤ β x ‖y - x‖) := by
  rw [hasSubgradGrowth_iff]
  refine and_congr_right fun hf ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_left fun _ ↦ forall_congr' fun x ↦ ?_
  have hloc := VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hf x
  rw [VariationalAnalysis.clarkeJacobian_eq_clarkeSubdiff hloc]
  constructor
  · intro h g hg
    simpa only [innerSL_apply_norm] using h (innerSL ℝ g) hg
  · intro h ξ hξ
    let g := (InnerProductSpace.toDual ℝ E).symm ξ
    have hξ_eq : innerSL ℝ g = ξ := by
      rw [← toDual_eq_innerSL, LinearIsometryEquiv.apply_symm_apply]
    have hg : g ∈ VariationalAnalysis.clarkeGradSubdiff f x := by
      rwa [VariationalAnalysis.mem_clarkeGradSubdiff_iff, hξ_eq]
    simpa only [← hξ_eq, innerSL_apply_norm] using h g hg

/-- Pointwise subgradient norm bound for scalar `HasSubgradGrowth`. -/
theorem HasSubgradGrowth.norm_clarkeGradSubdiff_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) (x : E) {g : E}
    (hg : g ∈ VariationalAnalysis.clarkeGradSubdiff f x) : ‖g‖ ≤ α x :=
  (hasSubgradGrowth_real_iff.1 hf).2.2.2.2.2.2.1 x g hg

/-- Upper bound `α y ≤ α x + β x R` whenever `‖y - x‖ ≤ R` (`0 ≤ R`). -/
theorem HasSubgradGrowth.alpha_le_add_beta {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) (x y : E) {R : ℝ} (hy : ‖y - x‖ ≤ R) :
    α y ≤ α x + β x R := by
  have h1 := hf.abs_alpha_sub_le x y
  have h2 : β x ‖y - x‖ ≤ β x R :=
    hf.monotoneOn_beta x (mem_Ici.2 (norm_nonneg _)) (mem_Ici.2 ((norm_nonneg _).trans hy)) hy
  linarith [(abs_le.1 h1).1]

private lemma norm_sub_le_on_convex_of_hasSubgradGrowth {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f : E → F} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) {x₀ u v : E} {R : ℝ}
    (hu : u ∈ closedBall x₀ R) (hv : v ∈ closedBall x₀ R) :
    ‖f u - f v‖ ≤ (α x₀ + β x₀ R) * ‖u - v‖ := by
  by_cases huv : v = u
  · subst huv; simp
  obtain ⟨l, hl_norm, hlw⟩ := exists_dual_vector'' ℝ (f u - f v)
  let φ : E → ℝ := l ∘ f
  have hφ_lip : ∀ z ∈ segment ℝ v u, VariationalAnalysis.IsLocallyLipschitzAt φ z := by
    intro z _
    obtain ⟨K, U, hU, hlip⟩ := hf.locallyLipschitz z
    exact ⟨‖l‖₊ * K, VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
      ⟨U, hU, l.lipschitzWith.comp_lipschitzOnWith hlip⟩⟩
  obtain ⟨z, hz_seg, ξ, hξ, hmv⟩ :=
    VariationalAnalysis.exists_mem_openSegment_clarkeSubdiff_eq huv hφ_lip
  obtain ⟨K, U, hU, hlip⟩ := hf.locallyLipschitz z
  rw [VariationalAnalysis.clarkeSubdiff_comp_eq_of_hasStrictFDerivAt hU hlip
    (l.hasStrictFDerivAt (x := f z))] at hξ
  obtain ⟨M, hM, rfl⟩ := hξ
  have hz_ball : z ∈ closedBall x₀ R :=
    (convex_closedBall x₀ R).segment_subset hv hu (openSegment_subset_segment ℝ v u hz_seg)
  have hαz : α z ≤ α x₀ + β x₀ R :=
    hf.alpha_le_add_beta x₀ z (by simpa [mem_closedBall, dist_eq_norm] using hz_ball)
  have hM_le : ‖M‖ ≤ α x₀ + β x₀ R := (hf.norm_clarkeJacobian_le z M hM).trans hαz
  calc ‖f u - f v‖ = l (f u - f v) := hlw.symm
    _ = φ u - φ v := by simp [φ, map_sub]
    _ = l (M (u - v)) := hmv
    _ ≤ ‖l‖ * ‖M (u - v)‖ := le_trans (le_abs_self _) (l.le_opNorm _)
    _ ≤ 1 * (‖M‖ * ‖u - v‖) :=
        mul_le_mul hl_norm (M.le_opNorm (u - v)) (norm_nonneg _) zero_le_one
    _ ≤ (α x₀ + β x₀ R) * ‖u - v‖ := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_right hM_le (norm_nonneg _)

/-- **Lemma 1 (`lem:lipschitz-1`)**: Under `(α, β)`-subgradient growth on finite-dimensional
spaces, `‖f x - f y‖ ≤ (α x + β x ‖y - x‖) * ‖y - x‖` for all `x, y : E`. -/
theorem norm_sub_le_of_hasSubgradGrowth {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β) (x y : E) :
    ‖f x - f y‖ ≤ (α x + β x ‖y - x‖) * ‖y - x‖ := by
  have h := norm_sub_le_on_convex_of_hasSubgradGrowth hf (x₀ := x) (u := x) (v := y)
    (mem_closedBall_self (norm_nonneg (y - x))) (by simp [mem_closedBall, dist_eq_norm])
  rwa [norm_sub_rev x y] at h

/-- Uniform `(α x₀ + β x₀ R)`-Lipschitz continuity of `f` on `closedBall x₀ R` for `0 ≤ R`. -/
theorem lipschitzOnWith_closedBall_of_hasSubgradGrowth {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f : E → F} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) (x₀ : E) {R : ℝ} (hR : 0 ≤ R) :
    LipschitzOnWith ⟨α x₀ + β x₀ R, add_nonneg (hf.alpha_nonneg x₀) (hf.beta_nonneg x₀ hR)⟩
      f (closedBall x₀ R) :=
  lipschitzOnWith_iff_dist_le_mul.2 fun u hu v hv ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_sub_le_on_convex_of_hasSubgradGrowth hf hu hv

/-! ### Section 2: Examples 1–5, Non-Polynomial Growth Witness, and Proposition 1 -/

/-- **Example 1**: Every globally `L`-Lipschitz mapping `f : E → F` satisfies `HasSubgradGrowth`
with `α x = L` and `β x r = 0`. -/
theorem hasSubgradGrowth_of_lipschitzWith {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {L : ℝ≥0} (hf : LipschitzWith L f) :
    HasSubgradGrowth f (fun _ ↦ (L : ℝ)) (fun _ _ ↦ 0) where
  locallyLipschitz := hf.locallyLipschitz
  continuous_alpha := continuous_const
  alpha_nonneg _ := L.coe_nonneg
  continuousOn_beta := continuousOn_const
  beta_nonneg _ _ _ := le_rfl
  monotoneOn_beta _ _ _ _ _ _ := le_rfl
  norm_clarkeJacobian_le x _ hM :=
    VariationalAnalysis.norm_le_of_mem_clarkeJacobian univ_mem (lipschitzOnWith_univ.2 hf) hM
  abs_alpha_sub_le _ _ := by simp

private lemma locallyLipschitz_of_hasGradientAt_continuous {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {g : E → E}
    (hf : ∀ x, HasGradientAt f (g x) x) (hg : Continuous g) : LocallyLipschitz f := by
  rw [VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt]
  intro x
  have hstrict : HasStrictFDerivAt f (innerSL ℝ (g x)) x :=
    hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt (f' := fun y ↦ innerSL ℝ (g y))
      (.of_forall fun y ↦ toDual_eq_innerSL (g y) ▸ hasGradientAt_iff_hasFDerivAt.1 (hf y))
      (((innerSL ℝ).continuous.comp hg).continuousAt)
  obtain ⟨K, U, hU, hlip⟩ := hstrict.exists_lipschitzOnWith
  exact ⟨K, VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
    ⟨U, hU, hlip⟩⟩

/-- **Example 2**: If `f : E → ℝ` has an `L`-Lipschitz gradient `g : E → E`, then `f` satisfies
`HasSubgradGrowth` with `α x = ‖g x‖` and `β x r = L * r`. -/
theorem hasSubgradGrowth_of_lipschitzWith_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} {g : E → E} {L : ℝ≥0}
    (hf : ∀ x, HasGradientAt f (g x) x) (hg : LipschitzWith L g) :
    HasSubgradGrowth f (fun x ↦ ‖g x‖) (fun _ r ↦ (L : ℝ) * r) := by
  rw [hasSubgradGrowth_real_iff]
  refine ⟨locallyLipschitz_of_hasGradientAt_continuous hf hg.continuous, hg.continuous.norm,
    fun _ ↦ norm_nonneg _,
    (continuous_const.mul continuous_snd).continuousOn,
    fun _ _ hr ↦ mul_nonneg L.coe_nonneg hr,
    fun _ _ _ _ _ hab ↦ mul_le_mul_of_nonneg_left hab L.coe_nonneg,
    fun x v hv ↦ ?_, fun x y ↦ ?_⟩
  · have hsing : VariationalAnalysis.clarkeGradSubdiff f x = {g x} :=
      HasFDerivAt.clarkeGradSubdiff_eq_singleton_of_continuousAt
        (.of_forall fun z ↦ toDual_eq_innerSL (g z) ▸ hasGradientAt_iff_hasFDerivAt.1 (hf z))
        hg.continuous.continuousAt
    rw [hsing, mem_singleton_iff] at hv; rw [hv]
  · calc |‖g x‖ - ‖g y‖| ≤ ‖g x - g y‖ := abs_norm_sub_norm_le _ _
      _ ≤ (L : ℝ) * ‖x - y‖ := by simpa [dist_eq_norm] using hg.dist_le_mul x y
      _ = (L : ℝ) * ‖y - x‖ := by rw [norm_sub_rev]

/-- **Example 3**: Generalized `φ`-smooth functions satisfying
`‖g x - g y‖ ≤ φ ‖g x‖ ‖x - y‖ * ‖x - y‖` with continuous nonnegative `φ : ℝ → ℝ → ℝ`
non-decreasing in its second argument satisfy `HasSubgradGrowth` with `α x = ‖g x‖` and
`β x r = φ ‖g x‖ r * r`. -/
theorem hasSubgradGrowth_of_generalizedSmooth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} {g : E → E} {φ : ℝ → ℝ → ℝ}
    (hf : ∀ x, HasGradientAt f (g x) x)
    (hφ_cont : ContinuousOn (Function.uncurry φ) (Set.Ici 0 ×ˢ Set.Ici 0))
    (hφ_nonneg : ∀ ⦃u r⦄, 0 ≤ u → 0 ≤ r → 0 ≤ φ u r)
    (hφ_mono : ∀ ⦃u⦄, 0 ≤ u → MonotoneOn (φ u) (Set.Ici 0))
    (hsmooth : ∀ x y, ‖g x - g y‖ ≤ φ ‖g x‖ ‖x - y‖ * ‖x - y‖) :
    HasSubgradGrowth f (fun x ↦ ‖g x‖) (fun x r ↦ φ ‖g x‖ r * r) := by
  have hg : Continuous g := Metric.continuous_iff.2 fun x ε hε ↦ by
    let M := φ ‖g x‖ 1 + 1
    have hM : 0 < M := by linarith [hφ_nonneg (norm_nonneg (g x)) zero_le_one]
    refine ⟨min 1 (ε / M), lt_min one_pos (div_pos hε hM), fun y hy ↦ ?_⟩
    have h1 : ‖x - y‖ ≤ 1 := by
      rw [norm_sub_rev, ← dist_eq_norm]; exact (lt_of_lt_of_le hy (min_le_left _ _)).le
    have h2 : ‖x - y‖ < ε / M := by
      rw [norm_sub_rev, ← dist_eq_norm]; exact lt_of_lt_of_le hy (min_le_right _ _)
    have hφ_le : φ ‖g x‖ ‖x - y‖ ≤ φ ‖g x‖ 1 :=
      hφ_mono (norm_nonneg (g x)) (norm_nonneg _) zero_le_one h1
    rw [dist_eq_norm, norm_sub_rev]
    calc ‖g x - g y‖ ≤ φ ‖g x‖ ‖x - y‖ * ‖x - y‖ := hsmooth x y
      _ ≤ M * ‖x - y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < M * (ε / M) := mul_lt_mul_of_pos_left h2 hM
      _ = ε := mul_div_cancel₀ ε hM.ne'
  rw [hasSubgradGrowth_real_iff]
  refine ⟨locallyLipschitz_of_hasGradientAt_continuous hf hg, hg.norm, fun _ ↦ norm_nonneg _,
    ?_, fun x r hr ↦ mul_nonneg (hφ_nonneg (norm_nonneg _) hr) hr,
    fun x a ha b hb hab ↦ mul_le_mul (hφ_mono (norm_nonneg _) ha hb hab) hab ha
      (hφ_nonneg (norm_nonneg _) hb),
    fun x v hv ↦ ?_, fun x y ↦ ?_⟩
  · have hmap : ContinuousOn (fun p : E × ℝ ↦ (‖g p.1‖, p.2)) (Set.univ ×ˢ Set.Ici 0) :=
      ((hg.norm.comp continuous_fst).prodMk continuous_snd).continuousOn
    exact (hφ_cont.comp hmap fun p hp ↦ ⟨norm_nonneg _, hp.2⟩).mul continuous_snd.continuousOn
  · have hsing : VariationalAnalysis.clarkeGradSubdiff f x = {g x} :=
      HasFDerivAt.clarkeGradSubdiff_eq_singleton_of_continuousAt
        (.of_forall fun z ↦ toDual_eq_innerSL (g z) ▸ hasGradientAt_iff_hasFDerivAt.1 (hf z))
        hg.continuousAt
    rw [hsing, mem_singleton_iff] at hv; rw [hv]
  · calc |‖g x‖ - ‖g y‖| ≤ ‖g x - g y‖ := abs_norm_sub_norm_le _ _
      _ ≤ φ ‖g x‖ ‖x - y‖ * ‖x - y‖ := hsmooth x y
      _ = φ ‖g x‖ ‖y - x‖ * ‖y - x‖ := by rw [norm_sub_rev]

private lemma hasGradientAt_halfSq (x : ℝ) :
    HasGradientAt (fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2) x x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hd : HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2) x x := by
    simpa using ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  exact hd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
    simp [InnerProductSpace.toDual_apply_apply, mul_comm])

/-- **Example 3 Discontinuity Counterexample**: Without continuity of `φ`, `f(x) = (1 / 2) x^2`
and `φ(u, r) = if r ≤ 1 then 1 else 2` satisfy every nonnegativity, monotonicity, and generalized
smoothness condition of Example 3, yet `β(0, r) = φ(0, r) * r` is discontinuous at `r = 1`. -/
theorem counterexample_ex3_discontinuous_phi :
    let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2
    let g : ℝ → ℝ := fun x ↦ x
    let φ : ℝ → ℝ → ℝ := fun _ r ↦ if r ≤ 1 then 1 else 2
    (∀ x, HasGradientAt f (g x) x) ∧
      Continuous g ∧
      (∀ u r, 0 ≤ u → 0 ≤ r → 0 ≤ φ u r) ∧
      (∀ u, 0 ≤ u → MonotoneOn (φ u) (Set.Ici 0)) ∧
      (∀ r, 0 ≤ r → MonotoneOn (fun u ↦ φ u r) (Set.Ici 0)) ∧
      (∀ x y, ‖g x - g y‖ ≤ φ ‖g x‖ ‖x - y‖ * ‖x - y‖) ∧
      (∀ x, 0 ≤ f x) ∧
      ¬ HasSubgradGrowth f (fun x ↦ ‖g x‖) (fun x r ↦ φ ‖g x‖ r * r) := by
  dsimp only
  refine ⟨hasGradientAt_halfSq, continuous_id, fun _ _ _ _ ↦ by split_ifs <;> norm_num,
    fun _ _ a _ b _ hab ↦ by
      by_cases ha : a ≤ 1 <;> by_cases hb : b ≤ 1 <;> simp [ha, hb]; linarith,
    fun _ _ _ _ _ _ _ ↦ le_rfl,
    fun x y ↦ le_mul_of_one_le_left (norm_nonneg _) (by split_ifs <;> norm_num),
    fun x ↦ by positivity, fun hgrowth ↦ ?_⟩
  have hc : ContinuousWithinAt
      (fun r : ℝ ↦ (if r ≤ 1 then (1 : ℝ) else 2) * r) (Set.Ici 0) 1 := by
    have hmap : Continuous fun r : ℝ ↦ ((0 : ℝ), r) := continuous_const.prodMk continuous_id
    have hcomp := hgrowth.continuousOn_beta.comp hmap.continuousOn
      fun r hr ↦ ⟨mem_univ _, hr⟩
    simpa [Function.comp_def] using hcomp.continuousWithinAt (x := (1 : ℝ)) zero_le_one
  have hlim1 :
      Tendsto (fun r : ℝ ↦ (if r ≤ 1 then (1 : ℝ) else 2) * r) (𝓝[>] 1) (𝓝 1) := by
    simpa using hc.tendsto.mono_left (nhdsWithin_mono 1 (Ioi_subset_Ici zero_le_one))
  have hlim2 :
      Tendsto (fun r : ℝ ↦ (if r ≤ 1 then (1 : ℝ) else 2) * r) (𝓝[>] 1) (𝓝 2) := by
    have hev : (fun r : ℝ ↦ (if r ≤ 1 then (1 : ℝ) else 2) * r) =ᶠ[𝓝[>] (1 : ℝ)]
        fun r ↦ 2 * r := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      simp [not_le_of_gt hr]
    have hlim_mul : Tendsto (fun r : ℝ ↦ (2 : ℝ) * r) (𝓝[>] 1) (𝓝 2) := by
      have hc2 : ContinuousAt (fun r : ℝ ↦ (2 : ℝ) * r) 1 := by fun_prop
      simpa using hc2.tendsto.mono_left nhdsWithin_le_nhds
    exact hlim_mul.congr' hev.symm
  have h12 : (1 : ℝ) = 2 := tendsto_nhds_unique hlim1 hlim2
  norm_num at h12

/-- **Example 4 (`ex:non_decreasing`)**: If `f : E → ℝ` is locally Lipschitz and
`∀ ζ ∈ clarkeGradSubdiff f x, ‖ζ‖ ≤ γ ‖x‖` for continuous nonnegative non-decreasing `γ` on
`[0, ∞)`, then `f` satisfies `HasSubgradGrowth` with `α x = γ ‖x‖` and
`β x r = γ ‖x‖ + γ (‖x‖ + r)`. -/
theorem hasSubgradGrowth_of_radial_monotone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} {γ : ℝ → ℝ}
    (hf : LocallyLipschitz f) (hγ_cont : ContinuousOn γ (Set.Ici 0))
    (hγ_nonneg : ∀ ⦃t⦄, 0 ≤ t → 0 ≤ γ t) (hγ_mono : MonotoneOn γ (Set.Ici 0))
    (hbd : ∀ x, ∀ ζ ∈ VariationalAnalysis.clarkeGradSubdiff f x, ‖ζ‖ ≤ γ ‖x‖) :
    HasSubgradGrowth f (fun x ↦ γ ‖x‖) (fun x r ↦ γ ‖x‖ + γ (‖x‖ + r)) := by
  have hα_cont : Continuous (fun x : E ↦ γ ‖x‖) :=
    hγ_cont.comp_continuous continuous_norm fun x ↦ norm_nonneg x
  rw [hasSubgradGrowth_real_iff]
  refine ⟨hf, hα_cont, fun x ↦ hγ_nonneg (norm_nonneg x), ?_,
    fun x r hr ↦ add_nonneg (hγ_nonneg (norm_nonneg x)) (hγ_nonneg (add_nonneg (norm_nonneg x) hr)),
    fun x a ha b hb hab ↦ add_le_add_right
      (hγ_mono (add_nonneg (norm_nonneg x) ha) (add_nonneg (norm_nonneg x) hb) (by linarith)) _,
    hbd, fun x y ↦ ?_⟩
  · have h1 : ContinuousOn (fun p : E × ℝ ↦ γ ‖p.1‖) (Set.univ ×ˢ Set.Ici 0) :=
      (hα_cont.comp continuous_fst).continuousOn
    have h2 : ContinuousOn (fun p : E × ℝ ↦ γ (‖p.1‖ + p.2)) (Set.univ ×ˢ Set.Ici 0) :=
      hγ_cont.comp ((continuous_norm.comp continuous_fst).add continuous_snd).continuousOn
        fun p hp ↦ add_nonneg (norm_nonneg _) hp.2
    exact h1.add h2
  · have hy : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by
      simpa [add_comm] using norm_add_le x (y - x) |>.trans_eq' (by abel_nf)
    have hγy : γ ‖y‖ ≤ γ (‖x‖ + ‖y - x‖) :=
      hγ_mono (norm_nonneg y) (add_nonneg (norm_nonneg x) (norm_nonneg _)) hy
    have h0x := hγ_nonneg (norm_nonneg x)
    have h0y := hγ_nonneg (norm_nonneg y)
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Example 4 Discontinuity Counterexample**: Without continuity of `γ`, `f(x) = (1 / 2) x^2`
and `γ(t) = if t ≤ 1 then 1 else t + 1` satisfy every boundedness, monotonicity, and
subgradient-norm condition of Example 4 (`ex:non_decreasing`), yet `α(x) = γ(‖x‖)` is
discontinuous at `‖x‖ = 1` so neither `β(x, r) = γ(‖x‖) + γ(‖x‖ + r)` nor
`|γ(‖x‖) + γ(‖x‖ + r)|` yields `HasSubgradGrowth`. -/
theorem counterexample_ex4_discontinuous_gamma :
    let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2
    let γ : ℝ → ℝ := fun t ↦ if t ≤ 1 then 1 else t + 1
    LocallyLipschitz f ∧
      (∀ t, 0 ≤ t → 0 ≤ γ t) ∧
      MonotoneOn γ (Set.Ici 0) ∧
      (∀ r, 0 ≤ r → BddAbove (γ '' Set.Icc 0 r)) ∧
      (∀ x, ∀ ζ ∈ VariationalAnalysis.clarkeGradSubdiff f x, ‖ζ‖ ≤ γ ‖x‖) ∧
      (∀ x, 0 ≤ f x) ∧
      ¬ HasSubgradGrowth f (fun x ↦ γ ‖x‖) (fun x r ↦ γ ‖x‖ + γ (‖x‖ + r)) ∧
      ¬ HasSubgradGrowth f (fun x ↦ γ ‖x‖) (fun x r ↦ |γ ‖x‖ + γ (‖x‖ + r)|) := by
  dsimp only
  let γ : ℝ → ℝ := fun t ↦ if t ≤ 1 then 1 else t + 1
  have hγ_mono : MonotoneOn γ (Set.Ici 0) := fun a _ b hb hab ↦ by
    dsimp [γ]
    by_cases ha : a ≤ 1 <;> by_cases hb1 : b ≤ 1 <;> simp [ha, hb1] <;> linarith [mem_Ici.1 hb]
  have hα_not_cont : ¬ Continuous (fun x : ℝ ↦ γ ‖x‖) := by
    intro hcont
    have hlim1 : Tendsto (fun x : ℝ ↦ γ ‖x‖) (𝓝[>] 1) (𝓝 1) := by
      simpa [γ] using
        (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hlim2 : Tendsto (fun x : ℝ ↦ γ ‖x‖) (𝓝[>] 1) (𝓝 2) := by
      have hev : (fun x : ℝ ↦ γ ‖x‖) =ᶠ[𝓝[>] (1 : ℝ)] fun x ↦ x + 1 := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hx1 : (1 : ℝ) < x := hx
        simp [γ, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hx1), hx1.not_ge]
      have hlim_add : Tendsto (fun x : ℝ ↦ x + (1 : ℝ)) (𝓝[>] 1) (𝓝 2) := by
        have hc2 : ContinuousAt (fun x : ℝ ↦ x + (1 : ℝ)) 1 := by fun_prop
        simpa [one_add_one_eq_two] using hc2.tendsto.mono_left nhdsWithin_le_nhds
      exact hlim_add.congr' hev.symm
    have h12 : (1 : ℝ) = 2 := tendsto_nhds_unique hlim1 hlim2
    norm_num at h12
  refine ⟨locallyLipschitz_of_hasGradientAt_continuous hasGradientAt_halfSq continuous_id,
    fun t ht ↦ by split_ifs <;> linarith,
    hγ_mono,
    fun r hr ↦ ⟨γ r, by rintro _ ⟨t, ⟨ht0, htr⟩, rfl⟩; exact hγ_mono ht0 (mem_Ici.2 hr) htr⟩,
    fun x ζ hζ ↦ ?_,
    fun x ↦ by positivity,
    fun h ↦ hα_not_cont h.continuous_alpha,
    fun h ↦ hα_not_cont h.continuous_alpha⟩
  have hsing : VariationalAnalysis.clarkeGradSubdiff (fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2) x = {x} :=
    HasFDerivAt.clarkeGradSubdiff_eq_singleton_of_continuousAt
      (.of_forall fun z ↦ toDual_eq_innerSL z ▸ hasGradientAt_iff_hasFDerivAt.1
        (hasGradientAt_halfSq z)) continuous_id.continuousAt
  rw [hsing, mem_singleton_iff] at hζ
  rw [hζ]
  split_ifs <;> linarith [norm_nonneg x]

/-- **Example 5 (`ex:add`)**: Sum rule for `HasSubgradGrowth` on scalar functions. -/
theorem HasSubgradGrowth.add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {g h : E → ℝ} {αg αh : E → ℝ} {βg βh : E → ℝ → ℝ}
    (hg : HasSubgradGrowth g αg βg) (hh : HasSubgradGrowth h αh βh) :
    HasSubgradGrowth (g + h) (fun x ↦ αg x + αh x) (fun x r ↦ βg x r + βh x r) := by
  rw [hasSubgradGrowth_real_iff]
  have hgloc := VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
    hg.locallyLipschitz
  have hhloc := VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
    hh.locallyLipschitz
  refine ⟨VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.2
      fun x ↦ (hgloc x).add (hhloc x),
    hg.continuous_alpha.add hh.continuous_alpha,
    fun x ↦ add_nonneg (hg.alpha_nonneg x) (hh.alpha_nonneg x),
    hg.continuousOn_beta.add hh.continuousOn_beta,
    fun x r hr ↦ add_nonneg (hg.beta_nonneg x hr) (hh.beta_nonneg x hr),
    fun x a ha b hb hab ↦ add_le_add (hg.monotoneOn_beta x ha hb hab)
      (hh.monotoneOn_beta x ha hb hab),
    fun x ζ hζ ↦ ?_, fun x y ↦ ?_⟩
  · obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_add.1
      (VariationalAnalysis.clarkeGradSubdiff_add_subset (hgloc x) (hhloc x) hζ)
    exact (norm_add_le u v).trans
      (add_le_add (hg.norm_clarkeGradSubdiff_le x hu) (hh.norm_clarkeGradSubdiff_le x hv))
  · calc |(αg x + αh x) - (αg y + αh y)|
        = |(αg x - αg y) + (αh x - αh y)| := by ring_nf
      _ ≤ |αg x - αg y| + |αh x - αh y| := abs_add_le _ _
      _ ≤ βg x ‖y - x‖ + βh x ‖y - x‖ :=
          add_le_add (hg.abs_alpha_sub_le x y) (hh.abs_alpha_sub_le x y)

/-- Non-polynomial subgradient growth witness `x ↦ exp |x| - x ^ 3` (`main.tex` lines 326–331). -/
def nonPolyGrowthFun (x : ℝ) : ℝ := Real.exp |x| - x ^ 3

private lemma convexOn_exp_abs : ConvexOn ℝ Set.univ (fun x : ℝ ↦ Real.exp |x|) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  calc Real.exp |a * x + b * y|
      ≤ Real.exp (a * |x| + b * |y|) := Real.exp_le_exp.2 <|
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    _ ≤ a * Real.exp |x| + b * Real.exp |y| := by
        simpa [smul_eq_mul] using convexOn_exp.2 (mem_univ |x|) (mem_univ |y|) ha hb hab

private lemma real_inner_eq_mul (a b : ℝ) : ⟪a, b⟫ = a * b := by
  change b * a = a * b; exact mul_comm b a

private lemma clarkeGradSubdiff_exp_abs_zero :
    VariationalAnalysis.clarkeGradSubdiff (fun x : ℝ ↦ Real.exp |x|) 0 = Set.Icc (-1) 1 := by
  rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn convexOn_exp_abs
    (Real.continuous_exp.comp continuous_abs).continuousAt]
  ext g; simp only [mem_ofPred_eq, abs_zero, Real.exp_zero, sub_zero, real_inner_eq_mul, mem_Icc]
  constructor
  · intro hg
    have hpos : ∀ t > (0 : ℝ), g ≤ (Real.exp t - 1) / t := fun t ht ↦ by
      have h := hg t; rw [abs_of_pos ht] at h; rw [le_div_iff₀ ht]; linarith
    have hneg : ∀ t > (0 : ℝ), -g ≤ (Real.exp t - 1) / t := fun t ht ↦ by
      have h := hg (-t); rw [abs_neg, abs_of_pos ht] at h; rw [le_div_iff₀ ht]; linarith
    have hlim : Tendsto (fun t : ℝ ↦ (Real.exp t - 1) / t) (𝓝[>] 0) (𝓝 1) := by
      have hd := (Real.hasDerivAt_exp 0).tendsto_slope_zero_right
      simpa [Real.exp_zero, smul_eq_mul, inv_mul_eq_div] using hd
    exact ⟨neg_le.1 (ge_of_tendsto hlim (eventually_nhdsWithin_iff.2 (.of_forall hneg))),
      ge_of_tendsto hlim (eventually_nhdsWithin_iff.2 (.of_forall hpos))⟩
  · rintro ⟨hg1, hg2⟩ y
    have hgy : g * y ≤ |y| := by
      rcases le_total 0 y with hy | hy
      · rw [abs_of_nonneg hy]; nlinarith
      · rw [abs_of_nonpos hy]; nlinarith
    linarith [Real.add_one_le_exp |y|]

private lemma hasStrictFDerivAt_real_of_hasDerivAt_cont (f f' : ℝ → ℝ)
    (hd : ∀ z, HasDerivAt f (f' z) z) (hc : Continuous f') (x : ℝ) :
    HasStrictFDerivAt f (innerSL ℝ (f' x)) x := by
  refine hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt (f' := fun z ↦ innerSL ℝ (f' z))
    (.of_forall fun z ↦ ?_) (((innerSL ℝ).continuous.comp hc).continuousAt)
  exact (hd z).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
    simp [innerSL_apply_apply])

private lemma hasDerivAt_cube (z : ℝ) : HasDerivAt (fun w : ℝ ↦ w ^ 3) (3 * z ^ 2) z := by
  simpa using (hasDerivAt_pow 3 z).congr_deriv (by ring)

private lemma hasStrictFDerivAt_neg_cube (x : ℝ) :
    HasStrictFDerivAt (fun z : ℝ ↦ -z ^ 3) (innerSL ℝ (-3 * x ^ 2)) x :=
  hasStrictFDerivAt_real_of_hasDerivAt_cont (fun z ↦ -z ^ 3) (fun z ↦ -3 * z ^ 2)
    (fun z ↦ (hasDerivAt_cube z).neg.congr_deriv (by ring))
    (by fun_prop) x

/-- Exact Clarke generalized gradient of `nonPolyGrowthFun` (`main.tex` lines 327–330). -/
theorem clarkeGradSubdiff_nonPolyGrowthFun (x : ℝ) :
    VariationalAnalysis.clarkeGradSubdiff nonPolyGrowthFun x =
      if x = 0 then Set.Icc (-1) 1
      else {if 0 < x then Real.exp x - 3 * x ^ 2 else -Real.exp (-x) - 3 * x ^ 2} := by
  split_ifs with hx0 hxpos
  · subst hx0
    have heq : nonPolyGrowthFun = (fun z : ℝ ↦ Real.exp |z|) + (fun z : ℝ ↦ -z ^ 3) := by
      ext z; simp [nonPolyGrowthFun, sub_eq_add_neg]
    rw [heq, VariationalAnalysis.clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt
      (hasStrictFDerivAt_neg_cube 0), clarkeGradSubdiff_exp_abs_zero]
    simp
  · have hloc : nonPolyGrowthFun =ᶠ[𝓝 x] fun z : ℝ ↦ Real.exp z - z ^ 3 := by
      filter_upwards [Ioi_mem_nhds hxpos] with z hz
      simp [nonPolyGrowthFun, abs_of_pos hz]
    have hd : HasStrictFDerivAt (fun z : ℝ ↦ Real.exp z - z ^ 3)
        (innerSL ℝ (Real.exp x - 3 * x ^ 2)) x :=
      hasStrictFDerivAt_real_of_hasDerivAt_cont (fun z ↦ Real.exp z - z ^ 3)
        (fun z ↦ Real.exp z - 3 * z ^ 2)
        (fun z ↦ (Real.hasDerivAt_exp z).sub (hasDerivAt_cube z))
        (by fun_prop) x
    exact (hd.congr_of_eventuallyEq hloc.symm).clarkeGradSubdiff_eq_singleton
  · have hxneg : x < 0 := lt_of_le_of_ne (not_lt.1 hxpos) hx0
    have hloc : nonPolyGrowthFun =ᶠ[𝓝 x] fun z : ℝ ↦ Real.exp (-z) - z ^ 3 := by
      filter_upwards [Iio_mem_nhds hxneg] with z hz
      simp [nonPolyGrowthFun, abs_of_neg hz]
    have hd : HasStrictFDerivAt (fun z : ℝ ↦ Real.exp (-z) - z ^ 3)
        (innerSL ℝ (-Real.exp (-x) - 3 * x ^ 2)) x :=
      hasStrictFDerivAt_real_of_hasDerivAt_cont (fun z ↦ Real.exp (-z) - z ^ 3)
        (fun z ↦ -Real.exp (-z) - 3 * z ^ 2)
        (fun z ↦ by
          have h1 : HasDerivAt (fun w : ℝ ↦ Real.exp (-w)) (-Real.exp (-z)) z :=
            ((Real.hasDerivAt_exp (-z)).scomp z (hasDerivAt_neg z)).congr_deriv (by ring)
          exact h1.sub (hasDerivAt_cube z))
        (by fun_prop) x
    exact (hd.congr_of_eventuallyEq hloc.symm).clarkeGradSubdiff_eq_singleton

/-- `nonPolyGrowthFun` satisfies `HasSubgradGrowth` with `α(x) = exp |x| + 3 x^2` and
`β(x, r) = (exp |x| + 3 x^2) + (exp (|x| + r) + 3 (|x| + r)^2)` via Example 4. -/
theorem hasSubgradGrowth_nonPolyGrowthFun :
    HasSubgradGrowth nonPolyGrowthFun (fun x ↦ Real.exp |x| + 3 * x ^ 2)
      (fun x r ↦ (Real.exp |x| + 3 * x ^ 2) + (Real.exp (|x| + r) + 3 * (|x| + r) ^ 2)) := by
  have hloc : LocallyLipschitz nonPolyGrowthFun := by
    rw [VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt]
    intro x
    have h1 : VariationalAnalysis.IsLocallyLipschitzAt (fun z : ℝ ↦ Real.exp |z|) x :=
      VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt convexOn_exp_abs
        (Real.continuous_exp.comp continuous_abs).continuousAt
    have h2 : VariationalAnalysis.IsLocallyLipschitzAt (fun z : ℝ ↦ -z ^ 3) x := by
      obtain ⟨K, U, hU, hlip⟩ := (hasStrictFDerivAt_neg_cube x).exists_lipschitzOnWith
      exact ⟨K, VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
        ⟨U, hU, hlip⟩⟩
    convert h1.add h2 using 1; ext z; simp [nonPolyGrowthFun, sub_eq_add_neg]
  have hγ_cont : ContinuousOn (fun t : ℝ ↦ Real.exp t + 3 * t ^ 2) (Set.Ici 0) :=
    (Real.continuous_exp.add (continuous_const.mul (continuous_pow 2))).continuousOn
  have hγ_mono : MonotoneOn (fun t : ℝ ↦ Real.exp t + 3 * t ^ 2) (Set.Ici 0) := fun a ha b hb h ↦
    add_le_add (Real.exp_le_exp.2 h) (by nlinarith [mem_Ici.1 ha, mem_Ici.1 hb])
  have hmain := hasSubgradGrowth_of_radial_monotone hloc hγ_cont
    (fun t _ ↦ by positivity) hγ_mono (fun x ζ hζ ↦ by
      rw [clarkeGradSubdiff_nonPolyGrowthFun] at hζ
      simp only [Real.norm_eq_abs, sq_abs] at hζ ⊢
      split_ifs at hζ with hx0 hxpos
      · subst hx0; rw [mem_Icc] at hζ; simp [abs_le]; constructor <;> linarith
      · rw [mem_singleton_iff] at hζ; subst hζ
        rw [abs_of_pos hxpos, abs_le]
        exact ⟨by nlinarith [Real.exp_pos x, sq_nonneg x],
          by nlinarith [Real.exp_pos x, sq_nonneg x]⟩
      · have hxneg : x < 0 := lt_of_le_of_ne (not_lt.1 hxpos) hx0
        rw [mem_singleton_iff] at hζ; subst hζ
        rw [abs_of_neg hxneg, abs_of_neg (by nlinarith [Real.exp_pos (-x), sq_nonneg x])]
        linarith)
  dsimp only [Real.norm_eq_abs] at hmain
  simp_rw [sq_abs] at hmain
  exact hmain

/-- No polynomial in `|x|` can upper-bound the subgradients of `nonPolyGrowthFun` (`main.tex`
line 331). -/
theorem not_bdd_by_poly_nonPolyGrowthFun (P : Polynomial ℝ) :
    ∃ x : ℝ, ∃ ζ ∈ VariationalAnalysis.clarkeGradSubdiff nonPolyGrowthFun x,
      P.eval |x| < ‖ζ‖ := by
  have hsum (n : ℕ) : Tendsto (fun t : ℝ ↦
      ∑ k ∈ Finset.range n, P.coeff k * t ^ k * Real.exp (-t)) atTop (𝓝 0) := by
    induction n with
    | zero => simp
    | succ m ih =>
      simp_rw [Finset.sum_range_succ]
      simpa [mul_assoc] using ih.add
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).const_mul (P.coeff m))
  have hlim : Tendsto (fun t : ℝ ↦ P.eval t * Real.exp (-t)) atTop (𝓝 0) := by
    simp_rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    exact hsum (P.natDegree + 1)
  obtain ⟨t, ht1, htlt⟩ := ((eventually_gt_atTop (1 : ℝ)).and
    (hlim.eventually (Iio_mem_nhds one_pos))).exists
  refine ⟨-t, -Real.exp t - 3 * t ^ 2, ?_, ?_⟩
  · rw [clarkeGradSubdiff_nonPolyGrowthFun]
    have hne : -t ≠ 0 := by linarith
    have hnlt : ¬ (0 < -t) := by linarith
    simp [hne, hnlt]
  · rw [abs_neg, abs_of_pos (zero_lt_one.trans ht1), Real.norm_eq_abs,
      abs_of_neg (by nlinarith [Real.exp_pos t, sq_nonneg t])]
    have hmul : P.eval t < Real.exp t := by
      have h := mul_lt_mul_of_pos_right (show P.eval t * Real.exp (-t) < 1 from htlt)
        (Real.exp_pos t)
      rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at h
    nlinarith [sq_nonneg t]

/-- **Proposition 1 (`ex:composite`)**: Composition rule for `HasSubgradGrowth` when composing a
scalar `(αg, βg)`-growth function `g : F → ℝ` with a vector `(αh, βh)`-growth map `h : E → F`. -/
theorem HasSubgradGrowth.comp {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {g : F → ℝ} {h : E → F} {αg : F → ℝ} {βg : F → ℝ → ℝ} {αh : E → ℝ} {βh : E → ℝ → ℝ}
    (hg : HasSubgradGrowth g αg βg) (hh : HasSubgradGrowth h αh βh) :
    HasSubgradGrowth (g ∘ h) (fun x ↦ αh x * αg (h x))
      (fun x r ↦ (αh x + βh x r) * βg (h x) ((αh x + βh x r) * r) + βh x r * αg (h x)) := by
  have hh_cont : Continuous h := hh.locallyLipschitz.continuous
  have hcomp_lip : LocallyLipschitz (g ∘ h) := hg.locallyLipschitz.comp hh.locallyLipschitz
  have hL_nonneg (x : E) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ αh x + βh x r :=
    add_nonneg (hh.alpha_nonneg x) (hh.beta_nonneg x hr)
  refine ⟨hcomp_lip, hh.continuous_alpha.mul (hg.continuous_alpha.comp hh_cont),
    fun x ↦ mul_nonneg (hh.alpha_nonneg x) (hg.alpha_nonneg (h x)), ?_,
    fun x r hr ↦ add_nonneg
      (mul_nonneg (hL_nonneg x hr) (hg.beta_nonneg (h x) (mul_nonneg (hL_nonneg x hr) hr)))
      (mul_nonneg (hh.beta_nonneg x hr) (hg.alpha_nonneg (h x))),
    fun x a ha b hb hab ↦ ?_, fun x ξ hξ ↦ ?_, fun x y ↦ ?_⟩
  · have hLh : ContinuousOn (fun p : E × ℝ ↦ αh p.1 + βh p.1 p.2) (Set.univ ×ˢ Set.Ici 0) :=
      (hh.continuous_alpha.comp continuous_fst).continuousOn.add hh.continuousOn_beta
    have harg : ContinuousOn (fun p : E × ℝ ↦ (h p.1, (αh p.1 + βh p.1 p.2) * p.2))
        (Set.univ ×ˢ Set.Ici 0) :=
      (hh_cont.comp continuous_fst).continuousOn.prodMk (hLh.mul continuous_snd.continuousOn)
    have hterm1 : ContinuousOn
        (fun p : E × ℝ ↦ (αh p.1 + βh p.1 p.2) * βg (h p.1) ((αh p.1 + βh p.1 p.2) * p.2))
        (Set.univ ×ˢ Set.Ici 0) :=
      hLh.mul (hg.continuousOn_beta.comp harg fun p hp ↦ ⟨trivial,
        mul_nonneg (hL_nonneg p.1 hp.2) hp.2⟩)
    have hterm2 : ContinuousOn (fun p : E × ℝ ↦ βh p.1 p.2 * αg (h p.1))
        (Set.univ ×ˢ Set.Ici 0) :=
      hh.continuousOn_beta.mul ((hg.continuous_alpha.comp hh_cont).comp continuous_fst).continuousOn
    exact hterm1.add hterm2
  · have hLa : αh x + βh x a ≤ αh x + βh x b := by linarith [hh.monotoneOn_beta x ha hb hab]
    have hprod : (αh x + βh x a) * a ≤ (αh x + βh x b) * b :=
      mul_le_mul hLa hab ha (hL_nonneg x hb)
    refine add_le_add ?_ (mul_le_mul_of_nonneg_right (hh.monotoneOn_beta x ha hb hab)
      (hg.alpha_nonneg (h x)))
    exact mul_le_mul hLa (hg.monotoneOn_beta (h x) (mul_nonneg (hL_nonneg x ha) ha)
      (mul_nonneg (hL_nonneg x hb) hb) hprod)
      (hg.beta_nonneg (h x) (mul_nonneg (hL_nonneg x ha) ha)) (hL_nonneg x hb)
  · have hloc_comp := VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
      hcomp_lip x
    have hloc_g := VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
      hg.locallyLipschitz (h x)
    rw [VariationalAnalysis.clarkeJacobian_eq_clarkeSubdiff hloc_comp] at hξ
    obtain ⟨Kh, Uh, hUh, hhlip⟩ := hh.locallyLipschitz x
    have hsub := VariationalAnalysis.clarkeSubdiff_comp_subset hUh hhlip hloc_g hξ
    have hball : convexHull ℝ {η : E →L[ℝ] ℝ | ∃ v ∈ VariationalAnalysis.clarkeSubdiff g (h x),
        ∃ M ∈ VariationalAnalysis.clarkeJacobian h x, η = v.comp M} ⊆
        closedBall (0 : E →L[ℝ] ℝ) (αh x * αg (h x)) := by
      refine convexHull_min ?_ (convex_closedBall _ _)
      rintro _ ⟨v, hv, M, hM, rfl⟩
      rw [mem_closedBall, dist_zero_right]
      have hv_norm : ‖v‖ ≤ αg (h x) :=
        hg.norm_clarkeJacobian_le (h x) v
          (by rwa [VariationalAnalysis.clarkeJacobian_eq_clarkeSubdiff hloc_g])
      calc ‖v.comp M‖ ≤ ‖v‖ * ‖M‖ := ContinuousLinearMap.opNorm_comp_le v M
        _ ≤ αg (h x) * αh x := mul_le_mul hv_norm (hh.norm_clarkeJacobian_le x M hM)
            (norm_nonneg _) (hg.alpha_nonneg (h x))
        _ = αh x * αg (h x) := mul_comm _ _
    simpa [mem_closedBall, dist_zero_right] using hball hsub
  · set r := ‖y - x‖
    have hr : 0 ≤ r := norm_nonneg _
    have hαhy : αh y ≤ αh x + βh x r := hh.alpha_le_add_beta x y le_rfl
    have hhyx : ‖h y - h x‖ ≤ (αh x + βh x r) * r := by
      rw [norm_sub_rev]; exact norm_sub_le_of_hasSubgradGrowth hh x y
    have hβg : |αg (h x) - αg (h y)| ≤ βg (h x) ((αh x + βh x r) * r) :=
      (hg.abs_alpha_sub_le (h x) (h y)).trans
        (hg.monotoneOn_beta (h x) (norm_nonneg _) (mul_nonneg (hL_nonneg x hr) hr) hhyx)
    calc |αh x * αg (h x) - αh y * αg (h y)|
        = |αh y * (αg (h x) - αg (h y)) + (αh x - αh y) * αg (h x)| := by ring_nf
      _ ≤ |αh y * (αg (h x) - αg (h y))| + |(αh x - αh y) * αg (h x)| := abs_add_le _ _
      _ = αh y * |αg (h x) - αg (h y)| + |αh x - αh y| * αg (h x) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hh.alpha_nonneg y),
            abs_of_nonneg (hg.alpha_nonneg (h x))]
      _ ≤ (αh x + βh x r) * βg (h x) ((αh x + βh x r) * r) + βh x r * αg (h x) :=
          add_le_add (mul_le_mul hαhy hβg (abs_nonneg _) (hL_nonneg x hr))
            (mul_le_mul_of_nonneg_right (hh.abs_alpha_sub_le x y) (hg.alpha_nonneg (h x)))

/-! ### Appendix B (`sec:discussion_def`): `(α, r)`-Continuity and Converse Subgradient Bound -/

/-- **Appendix B Definition**: `f : E → ℝ` is `(α, r)`-continuous if `α : E → ℝ` is continuous and
nonnegative and `|f x - f y| ≤ α x * ‖x - y‖` holds for all `x` and all `y ∈ closedBall x r`. -/
structure IsAlphaRadiusContinuous {E : Type*} [NormedAddCommGroup E] (f : E → ℝ) (α : E → ℝ)
    (r : ℝ) : Prop where
  continuous_alpha : Continuous α
  alpha_nonneg : ∀ x, 0 ≤ α x
  abs_sub_le : ∀ x y, y ∈ closedBall x r → |f x - f y| ≤ α x * ‖x - y‖

/-- Neighborhood subgradient deviation functional
`β(x, r) = sup { |‖u‖ - α x| : y ∈ closedBall x r, u ∈ ∂f(y) }` from Appendix B (`main.tex`
line 834). -/
def alphaRadiusBeta {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (α : E → ℝ) (x : E) (r : ℝ) : ℝ :=
  sSup ((fun u : E ↦ |‖u‖ - α x|) ''
    ⋃ y ∈ closedBall x r, VariationalAnalysis.clarkeGradSubdiff f y)

/-- For `0 < r`, every `(α, r)`-continuous function is locally Lipschitz everywhere. -/
theorem IsAlphaRadiusContinuous.locallyLipschitz {E : Type*} [NormedAddCommGroup E]
    {f : E → ℝ} {α : E → ℝ} {r : ℝ} (hf : IsAlphaRadiusContinuous f α r) (hr : 0 < r) :
    LocallyLipschitz f := by
  intro x₀
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.1 (hf.continuous_alpha.continuousAt (x := x₀))
    1 one_pos
  set ρ := min δ (r / 2)
  have hρ_pos : 0 < ρ := lt_min hδ_pos (half_pos hr)
  refine ⟨⟨α x₀ + 1, by linarith [hf.alpha_nonneg x₀]⟩, ball x₀ ρ, ball_mem_nhds x₀ hρ_pos,
    lipschitzOnWith_iff_dist_le_mul.2 fun u hu v hv ↦ ?_⟩
  have huv : v ∈ closedBall u r := by
    rw [mem_closedBall]
    calc dist v u ≤ dist v x₀ + dist u x₀ := dist_triangle_right v u x₀
      _ ≤ ρ + ρ := add_le_add (mem_ball.1 hv).le (mem_ball.1 hu).le
      _ ≤ r / 2 + r / 2 := add_le_add (min_le_right _ _) (min_le_right _ _)
      _ = r := add_halves r
  have hαu : α u ≤ α x₀ + 1 := by
    have hlt := hδ (lt_of_lt_of_le (mem_ball.1 hu) (min_le_left _ _))
    rw [Real.dist_eq] at hlt
    linarith [(abs_lt.1 hlt).2]
  rw [Real.dist_eq, dist_eq_norm]
  exact (hf.abs_sub_le u v huv).trans (mul_le_mul_of_nonneg_right hαu (norm_nonneg _))

/-- **Appendix B Lemma (`main.tex` lines 833–835)**: If `f : E → ℝ` is `(α, r)`-continuous with
`0 < r`, then `‖ζ‖ ≤ α x` for every `ζ ∈ clarkeGradSubdiff f x`. -/
theorem IsAlphaRadiusContinuous.norm_clarkeGradSubdiff_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {α : E → ℝ} {r : ℝ}
    (hf : IsAlphaRadiusContinuous f α r) (hr : 0 < r) (x : E) {ζ : E}
    (hζ : ζ ∈ VariationalAnalysis.clarkeGradSubdiff f x) : ‖ζ‖ ≤ α x := by
  have hdir : ∀ v : E, ⟪ζ, v⟫ ≤ α x * ‖v‖ := by
    intro v
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hε' : 0 < ε / (‖v‖ + 1) := div_pos hε (by positivity)
    obtain ⟨δ₁, hδ₁, hα_cont⟩ :=
      Metric.continuousAt_iff.1 (hf.continuous_alpha.continuousAt (x := x)) _ hε'
    have ht_pos : 0 < r / (‖v‖ + 1) := div_pos hr (by positivity)
    have hbound : VariationalAnalysis.clarkeDirDeriv f x v ≤
        ((α x * ‖v‖ + ε : ℝ) : EReal) := by
      rw [VariationalAnalysis.clarkeDirDeriv_def, Filter.limsup_eq]
      refine sInf_le ?_
      filter_upwards [Filter.prod_mem_prod (ball_mem_nhds x hδ₁) (Ioo_mem_nhdsGT ht_pos)]
        with ⟨u, t⟩ ⟨hu, ht0, ht1⟩
      rw [EReal.coe_le_coe_iff, div_le_iff₀ ht0]
      have huv : u + t • v ∈ closedBall u r := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht0.le]
        have h1 : t * ‖v‖ ≤ t * (‖v‖ + 1) := by nlinarith [ht0]
        have h2 : t * (‖v‖ + 1) < r := (lt_div_iff₀ (by positivity)).1 ht1
        linarith
      have hfu := hf.abs_sub_le u (u + t • v) huv
      rw [show u - (u + t • v) = -(t • v) by abel, norm_neg, norm_smul, Real.norm_of_nonneg ht0.le,
        abs_sub_comm] at hfu
      have hαu : α u ≤ α x + ε / (‖v‖ + 1) := by
        have h := hα_cont hu; rw [Real.dist_eq] at h; linarith [(abs_lt.1 h).2]
      have h1 : (f (u + t • v) - f u) ≤ (α x + ε / (‖v‖ + 1)) * (t * ‖v‖) :=
        (le_abs_self _).trans (hfu.trans (mul_le_mul_of_nonneg_right hαu (by positivity)))
      have h2 : (ε / (‖v‖ + 1)) * ‖v‖ ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [hε]
      nlinarith
    exact EReal.coe_le_coe_iff.1 ((hζ v).trans hbound)
  by_cases h0 : ζ = 0
  · rw [h0, norm_zero]; exact hf.alpha_nonneg x
  · have hpos : 0 < ‖ζ‖ := norm_pos_iff.2 h0
    have h := hdir ζ; rw [real_inner_self_eq_norm_sq, sq] at h
    exact le_of_mul_le_mul_right h hpos

/-- Second part of the Appendix B Lemma: for `y ∈ closedBall x r` (`0 < r`) in finite dimensions,
`α x - α y ≤ alphaRadiusBeta f α x r`. -/
theorem IsAlphaRadiusContinuous.alpha_sub_le_alphaRadiusBeta {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} {α : E → ℝ} {r : ℝ}
    (hf : IsAlphaRadiusContinuous f α r) (hr : 0 < r) {x y : E} (hy : y ∈ closedBall x r) :
    α x - α y ≤ alphaRadiusBeta f α x r := by
  have hloc := hf.locallyLipschitz hr
  have hy_loc := VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hloc y
  obtain ⟨u, hu⟩ := hy_loc.nonempty_clarkeGradSubdiff
  obtain ⟨M, hM⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn
    hf.continuous_alpha.continuousOn
  have hbdd : BddAbove ((fun v : E ↦ |‖v‖ - α x|) ''
      ⋃ z ∈ closedBall x r, VariationalAnalysis.clarkeGradSubdiff f z) := by
    refine ⟨M + α x, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨z, hz, hvz⟩ := mem_iUnion₂.1 hv
    have hv_le : ‖v‖ ≤ M := (hf.norm_clarkeGradSubdiff_le hr z hvz).trans
      ((le_abs_self (α z)).trans (by simpa [Real.norm_eq_abs] using hM z hz))
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (hf.alpha_nonneg x)]; linarith)
  have hu_le : ‖u‖ ≤ α y := hf.norm_clarkeGradSubdiff_le hr y hu
  calc α x - α y ≤ α x - ‖u‖ := by linarith
    _ ≤ |‖u‖ - α x| := by rw [abs_sub_comm]; exact le_abs_self _
    _ ≤ alphaRadiusBeta f α x r :=
        le_csSup hbdd ⟨u, mem_iUnion₂.2 ⟨y, hy, hu⟩, rfl⟩

/-- Monotonicity of `alphaRadiusBeta f α x` on `[0, ∞)` in finite dimensions (`main.tex` line 857).
-/
theorem monotoneOn_alphaRadiusBeta {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} (hf : LocallyLipschitz f) (α : E → ℝ) (x : E) :
    MonotoneOn (alphaRadiusBeta f α x) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ _ hr₁₂
  have hx_loc := VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hf x
  obtain ⟨u₀, hu₀⟩ := hx_loc.nonempty_clarkeGradSubdiff
  have hne : ((fun v : E ↦ |‖v‖ - α x|) ''
      ⋃ z ∈ closedBall x r₁, VariationalAnalysis.clarkeGradSubdiff f z).Nonempty :=
    ⟨|‖u₀‖ - α x|, u₀, mem_iUnion₂.2 ⟨x, mem_closedBall_self hr₁, hu₀⟩, rfl⟩
  let L := (InnerProductSpace.toDual ℝ E).symm
  have hcpt : IsCompact ((fun v : E ↦ |‖v‖ - α x|) ''
      ⋃ z ∈ closedBall x r₂, VariationalAnalysis.clarkeGradSubdiff f z) := by
    have heq : (⋃ z ∈ closedBall x r₂, VariationalAnalysis.clarkeGradSubdiff f z) =
        L '' (⋃ z ∈ closedBall x r₂, VariationalAnalysis.clarkeJacobian f z) := by
      ext v; simp only [mem_iUnion, exists_prop, mem_image]
      constructor
      · rintro ⟨z, hz, hv⟩
        have hloc := VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hf z
        exact ⟨InnerProductSpace.toDual ℝ E v, ⟨z, hz, by
          rwa [VariationalAnalysis.clarkeJacobian_eq_clarkeSubdiff hloc, toDual_eq_innerSL]⟩,
          L.apply_symm_apply _⟩
      · rintro ⟨M, ⟨z, hz, hM⟩, rfl⟩
        have hloc := VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hf z
        refine ⟨z, hz, ?_⟩
        rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff, ← toDual_eq_innerSL,
          LinearIsometryEquiv.apply_symm_apply,
          ← VariationalAnalysis.clarkeJacobian_eq_clarkeSubdiff hloc]
        exact hM
    rw [heq]
    exact ((VariationalAnalysis.isCompact_biUnion_clarkeJacobian (isCompact_closedBall x r₂)
      fun z _ ↦ hf z).image L.continuous).image
      (continuous_abs.comp (continuous_norm.sub continuous_const))
  exact csSup_le_csSup hcpt.bddAbove hne (image_mono <| biUnion_mono
    (closedBall_subset_closedBall hr₁₂) fun _ _ ↦ Subset.rfl)

end Papers.arxiv_2508_13496
