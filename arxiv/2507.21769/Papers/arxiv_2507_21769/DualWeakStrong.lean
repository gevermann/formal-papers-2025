/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Amorino, Arnaud Gloter,
   "Factorization by extremal privacy mechanisms: new insights into efficiency",
   arXiv:2507.21769 (v2), https://arxiv.org/abs/2507.21769v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21769.DualOperators

import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Sion

/-!
# Dual Strong Duality and Proposition 3 Part 1 (Lemma 13, Prop. 3 Part 1)

Formalization of Appendix B.1 (`FactorizationFisher.tex:3305–3435`) and Proposition 3 Part 1
(`prop : dual no gap`, `L1540–1545`) from Amorino and Gloter (`arXiv:2507.21769v2`).
Sections 1–3 (`unitWeakDual`, `dualOpA`, `dualOpAStar`, `dualSaddleG`, `IsDualFeasible`,
`primalFisherSup`, `dualFisherInf`, and Lemma 12 `dual_weak_duality`) are supplied by
`Papers.arxiv_2507_21769.DualOperators`; this module supplies Sections 4–6:

4. **Lemma 13 (`lem : Itilde great I`, `dual_strong_duality`)**:
   `toWeakDualMeasure`, `dual_strong_duality`, and `dualFisherInf_eq_primalFisherSup`.
5. **Proposition 3 Part 1 (`prop : dual no gap`)**:
   `primalFisherSup_eq_contMaxFisherInfo` and `dual_no_gap_part1`.
6. **Non-vacuity witness**: `exists_dual_weak_strong_witness` on `unitDomainIoo`.

All declarations in this module are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Topology TopologicalSpace
open scoped ENNReal NNReal BigOperators Topology Papers.arxiv_2507_21769

namespace Papers.arxiv_2507_21769

/-! ### 4. Weak-Dual Measure Embedding, Sion Minimax, and Lemma 13 (`dual_strong_duality`) -/

section StrongDuality

/-- Embed a finite Borel measure on `hyperrectSet 𝒳 α` into
`WeakDual ℝ C(hyperrectSet 𝒳 α, ℝ)` via `g ↦ ∫ r, g r ∂μ`. -/
noncomputable def toWeakDualMeasure {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (μ : FiniteMeasure (hyperrectSet 𝒳 α)) :
    WeakDual ℝ C(hyperrectSet 𝒳 α, ℝ) where
  toFun g := ∫ r : hyperrectSet 𝒳 α, g r ∂(μ : Measure (hyperrectSet 𝒳 α))
  map_add' g₁ g₂ := by
    have : CompactSpace (hyperrectSet 𝒳 α) := compactSpace_hyperrectSet 𝒳 α
    exact integral_add
      (g₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (g₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  map_smul' c g := by
    simpa only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] using
      integral_const_mul c (fun r : hyperrectSet 𝒳 α ↦ g r) (μ := (μ : Measure (hyperrectSet 𝒳 α)))
  cont := by
    have : CompactSpace (hyperrectSet 𝒳 α) := compactSpace_hyperrectSet 𝒳 α
    refine Metric.continuous_iff.mpr fun g₀ ε hε ↦ ?_
    let C : ℝ := (μ : Measure (hyperrectSet 𝒳 α)).real Set.univ + 1
    have hC_pos : 0 < C := by positivity
    refine ⟨ε / C, div_pos hε hC_pos, fun g hg ↦ ?_⟩
    have hg₀_int : Integrable g₀ (μ : Measure (hyperrectSet 𝒳 α)) :=
      g₀.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hg_int : Integrable g (μ : Measure (hyperrectSet 𝒳 α)) :=
      g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [Real.dist_eq, ← integral_sub hg_int hg₀_int]
    have hle1 : |∫ r, (g r - g₀ r) ∂(μ : Measure (hyperrectSet 𝒳 α))| ≤
        ∫ r, |g r - g₀ r| ∂(μ : Measure (hyperrectSet 𝒳 α)) := abs_integral_le_integral_abs
    have hle2 : ∫ r, |g r - g₀ r| ∂(μ : Measure (hyperrectSet 𝒳 α)) ≤
        (μ : Measure (hyperrectSet 𝒳 α)).real Set.univ * dist g g₀ :=
      (integral_mono (hg_int.sub hg₀_int).abs (integrable_const _) fun r ↦ by
        simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := g) (g := g₀) r).trans_eq
        (by rw [integral_const, smul_eq_mul])
    have hlt : (μ : Measure (hyperrectSet 𝒳 α)).real Set.univ * dist g g₀ < C * (ε / C) :=
      (mul_le_mul_of_nonneg_left hg.le measureReal_nonneg).trans_lt
        (mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε hC_pos))
    rw [mul_div_cancel₀ _ hC_pos.ne'] at hlt
    exact (hle1.trans hle2).trans_lt hlt

lemma toWeakDualMeasure_def {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (μ : FiniteMeasure (hyperrectSet 𝒳 α)) :
    (toWeakDualMeasure 𝒳 α μ : C(hyperrectSet 𝒳 α, ℝ) → ℝ) =
      fun g ↦ ∫ r : hyperrectSet 𝒳 α, g r ∂(μ : Measure (hyperrectSet 𝒳 α)) := by rfl

@[simp]
lemma toWeakDualMeasure_apply {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (μ : FiniteMeasure (hyperrectSet 𝒳 α)) (g : C(hyperrectSet 𝒳 α, ℝ)) :
    toWeakDualMeasure 𝒳 α μ g =
      ∫ r : hyperrectSet 𝒳 α, g r ∂(μ : Measure (hyperrectSet 𝒳 α)) := by rfl

@[simp]
lemma toWeakDualMeasure_zero {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))] :
    toWeakDualMeasure 𝒳 α 0 = 0 := by
  apply WeakDual.ext; intro g
  rw [toWeakDualMeasure_apply, WeakDual.zero_apply']
  simp

lemma toWeakDualMeasure_add {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (μ₁ μ₂ : FiniteMeasure (hyperrectSet 𝒳 α)) :
    toWeakDualMeasure 𝒳 α (μ₁ + μ₂) =
      toWeakDualMeasure 𝒳 α μ₁ + toWeakDualMeasure 𝒳 α μ₂ := by
  have : CompactSpace (hyperrectSet 𝒳 α) := compactSpace_hyperrectSet 𝒳 α
  apply WeakDual.ext; intro g
  simp only [toWeakDualMeasure_apply, WeakDual.add_apply']
  rw [FiniteMeasure.toMeasure_add]
  exact integral_add_measure
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

lemma toWeakDualMeasure_smul {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (c : ℝ≥0) (μ : FiniteMeasure (hyperrectSet 𝒳 α)) :
    toWeakDualMeasure 𝒳 α (c • μ) = (c : ℝ) • toWeakDualMeasure 𝒳 α μ := by
  apply WeakDual.ext; intro g
  simp only [toWeakDualMeasure_apply, WeakDual.smul_apply']
  rw [FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure]
  rfl

lemma continuous_toWeakDualMeasure {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))] :
    Continuous (toWeakDualMeasure 𝒳 α) := by
  have : CompactSpace (hyperrectSet 𝒳 α) := compactSpace_hyperrectSet 𝒳 α
  refine WeakDual.continuous_of_continuous_eval fun g ↦ ?_
  simpa only [toWeakDualMeasure_apply] using FiniteMeasure.continuous_integral_continuousMap g

private lemma finiteMeasure_mass_add {Ω : Type*} [MeasurableSpace Ω]
    (μ₁ μ₂ : FiniteMeasure Ω) : (μ₁ + μ₂).mass = μ₁.mass + μ₂.mass := by
  rw [← ENNReal.coe_inj, ENNReal.coe_add, FiniteMeasure.ennreal_mass, FiniteMeasure.ennreal_mass,
    FiniteMeasure.ennreal_mass, FiniteMeasure.toMeasure_add, add_apply]

private lemma finiteMeasure_mass_smul {Ω : Type*} [MeasurableSpace Ω]
    (c : ℝ≥0) (μ : FiniteMeasure Ω) : (c • μ).mass = c * μ.mass := by
  rw [← ENNReal.coe_inj, ENNReal.coe_mul, FiniteMeasure.ennreal_mass, FiniteMeasure.ennreal_mass,
    FiniteMeasure.toMeasure_smul, smul_apply, ENNReal.smul_def, smul_eq_mul]

private noncomputable def dualOpACL {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    Lp ℝ 1 (domainMeasure 𝒳) →L[ℝ] C(hyperrectSet 𝒳 α, ℝ) :=
  let _cs : CompactSpace (hyperrectSet 𝒳 α) := compactSpace_hyperrectSet 𝒳 α
  LinearMap.mkContinuous
    { toFun := dualOpA_continuousMap 𝒳 α
      map_add' := fun f g ↦ by ext r; simp
      map_smul' := fun c f ↦ by ext r; simp }
    (Real.exp (max α 0))
    fun f ↦ (ContinuousMap.norm_le (dualOpA_continuousMap 𝒳 α f)
        (mul_nonneg (Real.exp_pos (max α 0)).le (norm_nonneg f))).mpr fun r ↦ by
      rw [dualOpA_continuousMap_apply]
      change ‖r.1 f‖ ≤ Real.exp (max α 0) * ‖f‖
      have hr_norm : ‖WeakDual.toStrongDual r.1‖ ≤ Real.exp (max α 0) := by
        simpa [closedBallSet_def, Metric.mem_closedBall, dist_zero_right] using
          hyperrectSet_subset_closedBallSet_max 𝒳 α r.2
      exact ((WeakDual.toStrongDual r.1).le_opNorm f).trans
        (mul_le_mul_of_nonneg_right hr_norm (norm_nonneg f))

private lemma dualOpACL_apply {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (f : Lp ℝ 1 (domainMeasure 𝒳)) (r : hyperrectSet 𝒳 α) :
    dualOpACL 𝒳 α f r = dualOpA 𝒳 f r.1 := by
  change dualOpA_continuousMap 𝒳 α f r = dualOpA 𝒳 f r.1
  rw [dualOpA_continuousMap_apply, dualOpA_apply]

private noncomputable def l1IntegralCLM {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) : Lp ℝ 1 (domainMeasure 𝒳) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ x, f x ∂(domainMeasure 𝒳)
      map_add' := fun f g ↦ (integral_congr_ae (Lp.coeFn_add f g)).trans
        (integral_add (memLp_one_iff_integrable.mp (Lp.memLp f))
          (memLp_one_iff_integrable.mp (Lp.memLp g)))
      map_smul' := fun c f ↦ (integral_congr_ae (Lp.coeFn_smul c f)).trans
        ((integral_const_mul c _).trans (by simp [smul_eq_mul])) }
    1
    fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul]
      exact (norm_integral_le_integral_norm _).trans_eq (L1.norm_eq_integral_norm f).symm

private lemma l1IntegralCLM_apply {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (f : Lp ℝ 1 (domainMeasure 𝒳)) :
    l1IntegralCLM 𝒳 f = ∫ x, f x ∂(domainMeasure 𝒳) := rfl

private lemma isClosedEmbedding_hyperrect_to_closedBall' {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) {α : ℝ} (hα : 0 ≤ α) :
    let ιKB : hyperrectSet 𝒳 α → closedBallSet 𝒳 α :=
      fun r ↦ ⟨r.1, hyperrectSet_subset_closedBallSet 𝒳 hα r.2⟩
    IsClosedEmbedding ιKB := by
  intro ιKB
  have hrange : Set.range ιKB = { r : closedBallSet 𝒳 α | r.1 ∈ hyperrectSet 𝒳 α } :=
    Set.ext fun r ↦ ⟨fun ⟨⟨_, hy⟩, hyr⟩ ↦ hyr ▸ hy, fun hr ↦ ⟨⟨r.1, hr⟩, rfl⟩⟩
  exact ⟨IsEmbedding.subtypeVal.codRestrict _ _,
    hrange ▸ (isClosed_hyperrectSet 𝒳 α).preimage continuous_subtype_val⟩

private noncomputable def hyperrectWeakDualBall {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))] (M : ℝ≥0) :
    Set (WeakDual ℝ C(hyperrectSet 𝒳 α, ℝ)) :=
  (toWeakDualMeasure 𝒳 α) '' { μ : FiniteMeasure (hyperrectSet 𝒳 α) | μ.mass ≤ M }

private lemma hyperrectWeakDualBall_nonempty {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))] (M : ℝ≥0) :
    (hyperrectWeakDualBall 𝒳 α M).Nonempty :=
  ⟨toWeakDualMeasure 𝒳 α 0, 0, by simp [FiniteMeasure.zero_mass], rfl⟩

private lemma hyperrectWeakDualBall_isCompact {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))] (M : ℝ≥0) :
    IsCompact (hyperrectWeakDualBall 𝒳 α M) := by
  have : CompactSpace (hyperrectSet 𝒳 α) := compactSpace_hyperrectSet 𝒳 α
  exact (isCompact_setOfPred_finiteMeasure_le_of_compactSpace (hyperrectSet 𝒳 α) M).image
    (continuous_toWeakDualMeasure 𝒳 α)

private lemma finiteMeasure_convex_mass_le {Ω : Type*} [MeasurableSpace Ω]
    {μ₁ μ₂ : FiniteMeasure Ω} {M : ℝ≥0} (hμ₁ : μ₁.mass ≤ M) (hμ₂ : μ₂.mass ≤ M)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a.toNNReal • μ₁ + b.toNNReal • μ₂).mass ≤ M := by
  rw [finiteMeasure_mass_add, finiteMeasure_mass_smul, finiteMeasure_mass_smul]
  have h1 : a.toNNReal * μ₁.mass + b.toNNReal * μ₂.mass ≤
      a.toNNReal * M + b.toNNReal * M :=
    add_le_add (mul_le_mul_of_nonneg_left hμ₁ (by positivity))
      (mul_le_mul_of_nonneg_left hμ₂ (by positivity))
  have hsum : a.toNNReal + b.toNNReal = 1 :=
    NNReal.coe_injective (by simp [Real.coe_toNNReal a ha, Real.coe_toNNReal b hb, hab])
  exact h1.trans_eq (by rw [← add_mul, hsum, one_mul])

private lemma hyperrectWeakDualBall_convex {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))] (M : ℝ≥0) :
    Convex ℝ (hyperrectWeakDualBall 𝒳 α M) := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨μ₁, hμ₁, rfl⟩
  rcases hy with ⟨μ₂, hμ₂, rfl⟩
  have hadd := toWeakDualMeasure_add 𝒳 α (a.toNNReal • μ₁) (b.toNNReal • μ₂)
  have hsm1 := toWeakDualMeasure_smul 𝒳 α a.toNNReal μ₁
  have hsm2 := toWeakDualMeasure_smul 𝒳 α b.toNNReal μ₂
  rw [Real.coe_toNNReal a ha] at hsm1
  rw [Real.coe_toNNReal b hb] at hsm2
  exact ⟨a.toNNReal • μ₁ + b.toNNReal • μ₂,
    finiteMeasure_convex_mass_le hμ₁ hμ₂ ha hb hab,
    hadd.trans (congrArg₂ (· + ·) hsm1 hsm2)⟩

private noncomputable def dualSaddleL {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ) (i_C : C(hyperrectSet 𝒳 α, ℝ))
    (f : Lp ℝ 1 (domainMeasure 𝒳)) (Λ : WeakDual ℝ C(hyperrectSet 𝒳 α, ℝ)) : ℝ :=
  l1IntegralCLM 𝒳 f - Λ (dualOpACL 𝒳 α f - i_C)

private lemma dualSaddleL_sion_minimax {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (i_C : C(hyperrectSet 𝒳 α, ℝ)) (M : ℝ≥0) :
    (⨆ Λ ∈ hyperrectWeakDualBall 𝒳 α M,
      ⨅ f : Lp ℝ 1 (domainMeasure 𝒳), (dualSaddleL 𝒳 α i_C f Λ : EReal)) =
      ⨅ f : Lp ℝ 1 (domainMeasure 𝒳),
        ⨆ Λ ∈ hyperrectWeakDualBall 𝒳 α M, (dualSaddleL 𝒳 α i_C f Λ : EReal) := by
  let Y_M := hyperrectWeakDualBall 𝒳 α M
  have hYM_conv := hyperrectWeakDualBall_convex 𝒳 α M
  have hL_eq_f : ∀ Λ (f : Lp ℝ 1 (domainMeasure 𝒳)), dualSaddleL 𝒳 α i_C f Λ =
      (l1IntegralCLM 𝒳 - (WeakDual.toStrongDual Λ).comp (dualOpACL 𝒳 α)) f + Λ i_C :=
    fun Λ f ↦ by
      dsimp only [dualSaddleL]
      rw [sub_apply, ContinuousLinearMap.comp_apply, WeakDual.toStrongDual_apply, map_sub]
      ring
  have hcont_f : ∀ Λ, ContinuousOn (fun f ↦ dualSaddleL 𝒳 α i_C f Λ) Set.univ := fun Λ ↦ by
    rw [show (fun f ↦ dualSaddleL 𝒳 α i_C f Λ) =
        fun f ↦ (l1IntegralCLM 𝒳 - (WeakDual.toStrongDual Λ).comp (dualOpACL 𝒳 α)) f + Λ i_C
      from funext (hL_eq_f Λ)]
    exact ((l1IntegralCLM 𝒳 - (WeakDual.toStrongDual Λ).comp (dualOpACL 𝒳 α)).continuous.add
      continuous_const).continuousOn
  have hconv_f : ∀ Λ, ConvexOn ℝ Set.univ (fun f ↦ dualSaddleL 𝒳 α i_C f Λ) := fun Λ ↦ by
    rw [show (fun f ↦ dualSaddleL 𝒳 α i_C f Λ) =
        fun f ↦ (l1IntegralCLM 𝒳 - (WeakDual.toStrongDual Λ).comp (dualOpACL 𝒳 α)) f + Λ i_C
      from funext (hL_eq_f Λ)]
    exact ((l1IntegralCLM 𝒳 - (WeakDual.toStrongDual Λ).comp
      (dualOpACL 𝒳 α)).toLinearMap.convexOn convex_univ).add (convexOn_const _ convex_univ)
  have hcont_Λ : ∀ f, ContinuousOn (fun Λ ↦ dualSaddleL 𝒳 α i_C f Λ) Y_M := fun f ↦
    (continuous_const.sub (WeakDual.eval_continuous (dualOpACL 𝒳 α f - i_C))).continuousOn
  have hconc_Λ : ∀ f, ConcaveOn ℝ Y_M (fun Λ ↦ dualSaddleL 𝒳 α i_C f Λ) := fun f ↦ by
    let E_CL := -WeakDual.eval (dualOpACL 𝒳 α f - i_C)
    rw [show (fun Λ ↦ dualSaddleL 𝒳 α i_C f Λ) = fun Λ ↦ E_CL Λ + l1IntegralCLM 𝒳 f from
      funext fun Λ ↦ by dsimp only [dualSaddleL, E_CL]; rw [neg_apply, WeakDual.eval_apply]; ring]
    exact (E_CL.toLinearMap.concaveOn hYM_conv).add (concaveOn_const _ hYM_conv)
  have hsion_dual :=
    Sion.minimax' (β := ERealᵒᵈ) (X := Y_M)
      (Y := (Set.univ : Set (Lp ℝ 1 (domainMeasure 𝒳))))
      (f := fun Λ f ↦ OrderDual.toDual (dualSaddleL 𝒳 α i_C f Λ : EReal))
      (hyperrectWeakDualBall_nonempty 𝒳 α M) hYM_conv (hyperrectWeakDualBall_isCompact 𝒳 α M)
      (fun f _ ↦ continuous_coe_real_ereal.comp_upperSemicontinuousOn
        (hcont_Λ f).upperSemicontinuousOn EReal.coe_strictMono.monotone)
      (fun f _ ↦ ((hconc_Λ f).quasiconcaveOn.monotone_comp
        EReal.coe_strictMono.monotone).dual)
      convex_univ
      (fun Λ _ ↦ continuous_coe_real_ereal.comp_lowerSemicontinuousOn
        (hcont_f Λ).lowerSemicontinuousOn EReal.coe_strictMono.monotone)
      (fun Λ _ ↦ ((hconv_f Λ).quasiconvexOn.monotone_comp
        EReal.coe_strictMono.monotone).dual)
  have hsion := congrArg OrderDual.ofDual hsion_dual
  simpa only [ofDual_iSup, ofDual_iInf, OrderDual.ofDual_toDual, Set.mem_univ, iInf_pos] using
    hsion

private lemma dualSaddleL_toWeakDualMeasure {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ} (hα : 0 ≤ α)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp₀_int : Integrable p₀ (domainMeasure 𝒳))
    (hp₀_nn : ∀ᵐ x ∂(domainMeasure 𝒳), 0 ≤ p₀ x)
    (hp₀_one : ∫ x, p₀ x ∂(domainMeasure 𝒳) = 1)
    (hsp_int : Integrable (fun x ↦ s x * p₀ x) (domainMeasure 𝒳))
    (i_C : C(hyperrectSet 𝒳 α, ℝ))
    (hi_C : ∀ r : hyperrectSet 𝒳 α, i_C r = contFisherObj 𝒳 p₀ s r.1)
    (f : Lp ℝ 1 (domainMeasure 𝒳)) (μ : FiniteMeasure (hyperrectSet 𝒳 α)) :
    let ιKB : hyperrectSet 𝒳 α → closedBallSet 𝒳 α :=
      fun r ↦ ⟨r.1, hyperrectSet_subset_closedBallSet 𝒳 hα r.2⟩
    dualSaddleL 𝒳 α i_C f (toWeakDualMeasure 𝒳 α μ) =
      dualSaddleG 𝒳 α p₀ s f ((μ : Measure (hyperrectSet 𝒳 α)).map ιKB) := by
  intro ιKB
  have hιKB := isClosedEmbedding_hyperrect_to_closedBall' 𝒳 hα
  have hsupp : ∀ᵐ r ∂((μ : Measure (hyperrectSet 𝒳 α)).map ιKB), r.1 ∈ hyperrectSet 𝒳 α := by
    rw [ae_iff, show { r : closedBallSet 𝒳 α | r.1 ∉ hyperrectSet 𝒳 α } =
      (Subtype.val ⁻¹' hyperrectSet 𝒳 α)ᶜ from rfl,
      Measure.map_apply hιKB.continuous.measurable
        ((isClosed_hyperrectSet 𝒳 α).preimage continuous_subtype_val).measurableSet.compl]
    have hpre : ιKB ⁻¹' (Subtype.val ⁻¹' hyperrectSet 𝒳 α)ᶜ = ∅ := by ext r; simp [ιKB]
    rw [hpre, measure_empty]
  have hint_diff : Integrable (fun r : closedBallSet 𝒳 α ↦
      dualOpA 𝒳 f r.1 - contFisherObj 𝒳 p₀ s r.1)
      ((μ : Measure (hyperrectSet 𝒳 α)).map ιKB) :=
    (integrable_dualOpA 𝒳 α f _).sub
      (integrable_contFisherObj_of_ae_mem_hyperrectSet hp₀_int hp₀_nn hp₀_one hsp_int hsupp)
  have hmap_int : ∫ r : closedBallSet 𝒳 α,
      (dualOpA 𝒳 f r.1 - contFisherObj 𝒳 p₀ s r.1)
      ∂((μ : Measure (hyperrectSet 𝒳 α)).map ιKB) =
      ∫ r : hyperrectSet 𝒳 α, (dualOpACL 𝒳 α f - i_C) r ∂(μ : Measure (hyperrectSet 𝒳 α)) := by
    rw [integral_map hιKB.continuous.aemeasurable hint_diff.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun r ↦ ?_)
    dsimp only [Function.comp_apply, ContinuousMap.coe_sub, Pi.sub_apply, ιKB]
    rw [dualOpACL_apply, hi_C r]
  rw [dualSaddleG_def, dualSaddleL, l1IntegralCLM_apply, toWeakDualMeasure_apply, hmap_int]

private lemma iSup_iInf_dualSaddleL_eq_primal {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳 : MeasurableSet 𝒳) {α : ℝ} (hα : 0 ≤ α)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp₀_int : Integrable p₀ (domainMeasure 𝒳))
    (hp₀_nn : ∀ᵐ x ∂(domainMeasure 𝒳), 0 ≤ p₀ x)
    (hp₀_one : ∫ x, p₀ x ∂(domainMeasure 𝒳) = 1)
    (hsp_int : Integrable (fun x ↦ s x * p₀ x) (domainMeasure 𝒳))
    (i_C : C(hyperrectSet 𝒳 α, ℝ))
    (hi_C : ∀ r : hyperrectSet 𝒳 α, i_C r = contFisherObj 𝒳 p₀ s r.1)
    {M : ℝ≥0} (hM : 1 ≤ M) :
    (⨆ Λ ∈ hyperrectWeakDualBall 𝒳 α M,
      ⨅ f : Lp ℝ 1 (domainMeasure 𝒳), (dualSaddleL 𝒳 α i_C f Λ : EReal)) =
      ((primalFisherSup 𝒳 α p₀ s : ℝ) : EReal) := by
  let K := hyperrectSet 𝒳 α
  let ιKB : K → closedBallSet 𝒳 α :=
    fun r ↦ ⟨r.1, hyperrectSet_subset_closedBallSet 𝒳 hα r.2⟩
  have hιKB := isClosedEmbedding_hyperrect_to_closedBall' 𝒳 hα
  let S_M : Set (FiniteMeasure K) := { μ : FiniteMeasure K | μ.mass ≤ M }
  let P_M : Set (Measure (closedBallSet 𝒳 α)) :=
    { ν | ∃ μ ∈ S_M, ν = (μ : Measure K).map ιKB }
  have hPM_sub : ∀ ν ∈ P_M, IsFiniteMeasure ν ∧ ∀ᵐ r ∂ν, r.1 ∈ hyperrectSet 𝒳 α := by
    rintro _ ⟨μ, _, rfl⟩
    refine ⟨inferInstance, ?_⟩
    rw [ae_iff, show { r : closedBallSet 𝒳 α | r.1 ∉ hyperrectSet 𝒳 α } =
      (Subtype.val ⁻¹' hyperrectSet 𝒳 α)ᶜ from rfl,
      Measure.map_apply hιKB.continuous.measurable
        ((isClosed_hyperrectSet 𝒳 α).preimage continuous_subtype_val).measurableSet.compl]
    have hpre : ιKB ⁻¹' (Subtype.val ⁻¹' hyperrectSet 𝒳 α)ᶜ = ∅ := by ext r; simp [ιKB]
    rw [hpre, measure_empty]
  have hPM_adm : ∀ ν : Measure (closedBallSet 𝒳 α),
      IsAdmissibleHyperrectMeasure 𝒳 α ν → ν ∈ P_M := by
    intro ν hν
    have hrange : Set.range ιKB = { r : closedBallSet 𝒳 α | r.1 ∈ hyperrectSet 𝒳 α } :=
      Set.ext fun r ↦ ⟨fun ⟨⟨_, hy⟩, hyr⟩ ↦ hyr ▸ hy, fun hr ↦ ⟨⟨r.1, hr⟩, rfl⟩⟩
    have hmap : ((ν.comap ιKB).map ιKB) = ν :=
      (hιKB.measurableEmbedding.map_comap ν).trans
        (hrange ▸ Measure.restrict_eq_self_of_ae_mem hν.2.1)
    have huniv_le : (ν.comap ιKB) Set.univ ≤ 1 := by
      rw [← Set.preimage_univ (f := ιKB),
        ← Measure.map_apply hιKB.continuous.measurable MeasurableSet.univ, hmap]
      exact hν.1
    let p : FiniteMeasure K := ⟨ν.comap ιKB, ⟨huniv_le.trans_lt (by norm_num)⟩⟩
    have hmass : p.mass ≤ M := by
      rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass]
      exact huniv_le.trans (le_trans (by simp) (ENNReal.coe_le_coe.mpr hM))
    exact ⟨p, hmass, hmap.symm⟩
  refine le_antisymm ?_ ?_
  · refine (le_trans ?_ (iSup_iInf_dualSaddleG_le_primal h𝒳 hp₀_int hp₀_nn hp₀_one hsp_int hPM_sub))
    refine iSup₂_le ?_
    rintro _ ⟨μ, hμ, rfl⟩
    refine le_iSup₂_of_le ((μ : Measure K).map ιKB) ⟨μ, hμ, rfl⟩ (le_iInf fun f ↦ ?_)
    rw [← dualSaddleL_toWeakDualMeasure hα hp₀_int hp₀_nn hp₀_one hsp_int i_C hi_C f μ]
    exact iInf_le _ f
  · refine (primal_le_iSup_iInf_dualSaddleG h𝒳 hα hp₀_int hp₀_nn hp₀_one hsp_int hPM_adm).trans ?_
    refine iSup₂_le ?_
    rintro _ ⟨μ, hμ, rfl⟩
    refine le_iSup₂_of_le (toWeakDualMeasure 𝒳 α μ) ⟨μ, hμ, rfl⟩ (le_iInf fun f ↦ ?_)
    rw [dualSaddleL_toWeakDualMeasure hα hp₀_int hp₀_nn hp₀_one hsp_int i_C hi_C f μ]
    exact iInf_le _ f

private lemma dual_strong_duality_eps_bound {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳 : MeasurableSet 𝒳) {α : ℝ} (hα : 0 ≤ α)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp₀_int : Integrable p₀ (domainMeasure 𝒳))
    (hp₀_nn : ∀ᵐ x ∂(domainMeasure 𝒳), 0 ≤ p₀ x)
    (hp₀_one : ∫ x, p₀ x ∂(domainMeasure 𝒳) = 1)
    (hsp_int : Integrable (fun x ↦ s x * p₀ x) (domainMeasure 𝒳))
    {ε M : ℝ} (hε : 0 < ε) (hM : 1 < M) :
    dualFisherInf 𝒳 α p₀ s ≤
      primalFisherSup 𝒳 α p₀ s + ε + (primalFisherSup 𝒳 α p₀ s + ε) / (M - 1) := by
  let K := hyperrectSet 𝒳 α
  have : CompactSpace K := compactSpace_hyperrectSet 𝒳 α
  let M_nn : ℝ≥0 := ⟨M, by linarith⟩
  have hM_nn : 1 ≤ M_nn := by exact_mod_cast hM.le
  let i_C : C(K, ℝ) :=
    ⟨fun r : K ↦ contFisherObj 𝒳 p₀ s r.1,
      continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_contFisherObj_hyperrectSet hp₀_int hp₀_nn hp₀_one hsp_int)⟩
  have hminimax := dualSaddleL_sion_minimax 𝒳 α i_C M_nn
  have hI_eq := iSup_iInf_dualSaddleL_eq_primal h𝒳 hα hp₀_int hp₀_nn hp₀_one hsp_int
    i_C (fun _ ↦ rfl) hM_nn
  have hinf_lt : (⨅ f : Lp ℝ 1 (domainMeasure 𝒳),
      ⨆ Λ ∈ hyperrectWeakDualBall 𝒳 α M_nn, (dualSaddleL 𝒳 α i_C f Λ : EReal)) <
      ((primalFisherSup 𝒳 α p₀ s + ε : ℝ) : EReal) := by
    rw [← hminimax, hI_eq, EReal.coe_lt_coe_iff]; linarith
  obtain ⟨f, hf_bd⟩ := iInf_lt_iff.mp hinf_lt
  have hf_each : ∀ μ : FiniteMeasure K, μ.mass ≤ M_nn →
      dualSaddleL 𝒳 α i_C f (toWeakDualMeasure 𝒳 α μ) ≤ primalFisherSup 𝒳 α p₀ s + ε :=
    fun μ hμ ↦ EReal.coe_le_coe_iff.mp
      ((le_iSup₂_of_le (toWeakDualMeasure 𝒳 α μ) ⟨μ, hμ, rfl⟩ le_rfl).trans hf_bd.le)
  have h0_le : ∫ x, f x ∂(domainMeasure 𝒳) ≤ primalFisherSup 𝒳 α p₀ s + ε := by
    have h0 := hf_each 0 (by simp [FiniteMeasure.zero_mass])
    simpa [dualSaddleL, l1IntegralCLM_apply, toWeakDualMeasure_zero, WeakDual.zero_apply'] using h0
  let h_f : C(K, ℝ) := dualOpACL 𝒳 α f - i_C
  have hK_ne : (Set.univ : Set K).Nonempty :=
    ⟨⟨unitWeakDual 𝒳, unitWeakDual_mem_hyperrectSet 𝒳 hα⟩, trivial⟩
  obtain ⟨r_min, -, hr_min⟩ :=
    isCompact_univ.exists_isMinOn hK_ne h_f.continuous.continuousOn
  have h_I_nn : 0 ≤ primalFisherSup 𝒳 α p₀ s :=
    primalFisherSup_nonneg h𝒳 hα hp₀_int hp₀_nn hp₀_one hsp_int
  have h_shift_nn : 0 ≤ (primalFisherSup 𝒳 α p₀ s + ε) / (M - 1) :=
    div_nonneg (by linarith) (sub_pos.mpr hM).le
  by_cases hcase : 0 ≤ h_f r_min
  · have hfeas : IsDualFeasible 𝒳 α p₀ s f := (isDualFeasible_iff 𝒳 α p₀ s).mpr fun r hr ↦ by
      have hmin_le : h_f r_min ≤ h_f ⟨r, hr⟩ := hr_min trivial
      have h2 : h_f ⟨r, hr⟩ = dualOpA 𝒳 f r - contFisherObj 𝒳 p₀ s r := by
        change dualOpACL 𝒳 α f ⟨r, hr⟩ - i_C ⟨r, hr⟩ = _
        rw [dualOpACL_apply]; rfl
      linarith
    have hinf_le : dualFisherInf 𝒳 α p₀ s ≤ ∫ x, f x ∂(domainMeasure 𝒳) := by
      rw [dualFisherInf_def]
      exact csInf_le (bddBelow_dualFisherInf hα hp₀_int hp₀_nn hp₀_one) ⟨f, hfeas, rfl⟩
    linarith
  · rw [not_le] at hcase
    let r₀K : K := ⟨unitWeakDual 𝒳, unitWeakDual_mem_hyperrectSet 𝒳 hα⟩
    let δ₀ : FiniteMeasure K := ⟨Measure.dirac r₀K, inferInstance⟩
    let δ₁ : FiniteMeasure K := ⟨Measure.dirac r_min, inferInstance⟩
    let M1_nn : ℝ≥0 := ⟨M - 1, sub_nonneg.mpr hM.le⟩
    let μ_mix : FiniteMeasure K := δ₀ + M1_nn • δ₁
    have hμ_mix : μ_mix.mass ≤ M_nn := by
      change (δ₀ + M1_nn • δ₁).mass ≤ M_nn
      rw [finiteMeasure_mass_add, finiteMeasure_mass_smul]
      have hδ₀ : δ₀.mass = 1 := by
        rw [← ENNReal.coe_inj, FiniteMeasure.ennreal_mass]; simp [δ₀]
      have hδ₁ : δ₁.mass = 1 := by
        rw [← ENNReal.coe_inj, FiniteMeasure.ennreal_mass]; simp [δ₁]
      rw [hδ₀, hδ₁, mul_one]
      exact NNReal.coe_le_coe.mp (by change (1 : ℝ) + (M - 1) ≤ M; linarith)
    have hmix_eval : toWeakDualMeasure 𝒳 α μ_mix h_f = h_f r₀K + (M - 1) * h_f r_min := by
      rw [toWeakDualMeasure_add, toWeakDualMeasure_smul, WeakDual.add_apply',
        WeakDual.smul_apply', toWeakDualMeasure_apply, toWeakDualMeasure_apply]
      change (∫ r : K, h_f r ∂(Measure.dirac r₀K)) +
          (M - 1) * (∫ r : K, h_f r ∂(Measure.dirac r_min)) = _
      rw [integral_dirac, integral_dirac]
    have hL_mix : dualSaddleL 𝒳 α i_C f (toWeakDualMeasure 𝒳 α μ_mix) =
        contFisherObj 𝒳 p₀ s r₀K.1 - (M - 1) * h_f r_min := by
      dsimp only [dualSaddleL]; rw [hmix_eval]
      have hr₀_eq : h_f r₀K = l1IntegralCLM 𝒳 f - contFisherObj 𝒳 p₀ s r₀K.1 := by
        dsimp only [h_f, ContinuousMap.coe_sub, Pi.sub_apply]
        rw [dualOpACL_apply, show r₀K.1 = unitWeakDual 𝒳 from rfl, dualOpA_unitWeakDual,
          l1IntegralCLM_apply]
        rfl
      rw [hr₀_eq]; ring
    have hr₀_nn : 0 ≤ contFisherObj 𝒳 p₀ s r₀K.1 :=
      contFisherObj_nonneg hp₀_int hp₀_nn hp₀_one r₀K.2
    have hmix_le := hf_each μ_mix hμ_mix
    rw [hL_mix] at hmix_le
    have hneg_bd : -(h_f r_min) ≤ (primalFisherSup 𝒳 α p₀ s + ε) / (M - 1) := by
      rw [le_div_iff₀ (sub_pos.mpr hM)]; linarith
    let c_shift : ℝ := (primalFisherSup 𝒳 α p₀ s + ε) / (M - 1)
    let φ : Lp ℝ 1 (domainMeasure 𝒳) := (memLp_one_iff_integrable.mpr hp₀_int).toLp p₀
    let g_shift : Lp ℝ 1 (domainMeasure 𝒳) := f + c_shift • φ
    have hg_feas : IsDualFeasible 𝒳 α p₀ s g_shift :=
      (isDualFeasible_iff 𝒳 α p₀ s).mpr fun r hr ↦ by
      have hmin_le : h_f r_min ≤ h_f ⟨r, hr⟩ := hr_min trivial
      have hA_r : dualOpA 𝒳 g_shift r = dualOpA 𝒳 f r + c_shift * tildeP 𝒳 p₀ r := by
        rw [dualOpA_apply, dualOpA_apply]
        dsimp only [g_shift, φ]
        rw [map_add, map_smul, smul_eq_mul, ← tildeP_eq_weakDual_apply hp₀_int r]
      have htp := (tildeP_mem_Icc_of_mem_hyperrectSet hp₀_int hp₀_nn hp₀_one hr).1
      have hmul : c_shift ≤ c_shift * tildeP 𝒳 p₀ r := le_mul_of_one_le_right h_shift_nn htp
      have h2 : h_f ⟨r, hr⟩ = dualOpA 𝒳 f r - contFisherObj 𝒳 p₀ s r := by
        change dualOpACL 𝒳 α f ⟨r, hr⟩ - i_C ⟨r, hr⟩ = _
        rw [dualOpACL_apply]; rfl
      linarith
    have hφ_int : ∫ x, φ x ∂(domainMeasure 𝒳) = 1 := by
      rw [integral_congr_ae ((memLp_one_iff_integrable.mpr hp₀_int).coeFn_toLp), hp₀_one]
    have hg_int : ∫ x, g_shift x ∂(domainMeasure 𝒳) =
        (∫ x, f x ∂(domainMeasure 𝒳)) + c_shift := by
      rw [← l1IntegralCLM_apply 𝒳 g_shift]
      dsimp only [g_shift]
      rw [map_add, map_smul, smul_eq_mul, l1IntegralCLM_apply, l1IntegralCLM_apply, hφ_int,
        mul_one]
    have hinf_le : dualFisherInf 𝒳 α p₀ s ≤ ∫ x, g_shift x ∂(domainMeasure 𝒳) := by
      rw [dualFisherInf_def]
      exact csInf_le (bddBelow_dualFisherInf hα hp₀_int hp₀_nn hp₀_one) ⟨g_shift, hg_feas, rfl⟩
    linarith

/-- **Lemma 13 (`lem : Itilde great I`, `FactorizationFisher.tex:3305–3435`)**:
strong duality `Ĩ* ≤ I*`. -/
theorem dual_strong_duality {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳 : MeasurableSet 𝒳) {α : ℝ} (hα : 0 ≤ α)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp₀_int : Integrable p₀ (domainMeasure 𝒳))
    (hp₀_nn : ∀ᵐ x ∂(domainMeasure 𝒳), 0 ≤ p₀ x)
    (hp₀_one : ∫ x, p₀ x ∂(domainMeasure 𝒳) = 1)
    (hsp_int : Integrable (fun x ↦ s x * p₀ x) (domainMeasure 𝒳)) :
    dualFisherInf 𝒳 α p₀ s ≤ primalFisherSup 𝒳 α p₀ s := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let ε' : ℝ := ε / 2
  have hε' : 0 < ε' := half_pos hε
  have hI_nn : 0 ≤ primalFisherSup 𝒳 α p₀ s :=
    primalFisherSup_nonneg h𝒳 hα hp₀_int hp₀_nn hp₀_one hsp_int
  let M : ℝ := 1 + (primalFisherSup 𝒳 α p₀ s + ε') / ε'
  have hM : 1 < M := by
    have : 0 < (primalFisherSup 𝒳 α p₀ s + ε') / ε' := div_pos (by linarith) hε'
    linarith
  have hbd := dual_strong_duality_eps_bound h𝒳 hα hp₀_int hp₀_nn hp₀_one hsp_int hε' hM
  have heq : (primalFisherSup 𝒳 α p₀ s + ε') / (M - 1) = ε' := by
    have hM1 : M - 1 = (primalFisherSup 𝒳 α p₀ s + ε') / ε' := by dsimp only [M]; ring
    rw [hM1, div_div_cancel₀ (by linarith)]
  rw [heq] at hbd
  have hε'_sum : ε' + ε' = ε := add_halves ε
  linarith

/-- Equality of dual and primal optimal values `Ĩ* = I*` (`prop : dual no gap`, Part 1). -/
theorem dualFisherInf_eq_primalFisherSup {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳 : MeasurableSet 𝒳) {α : ℝ} (hα : 0 ≤ α)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp₀_int : Integrable p₀ (domainMeasure 𝒳))
    (hp₀_nn : ∀ᵐ x ∂(domainMeasure 𝒳), 0 ≤ p₀ x)
    (hp₀_one : ∫ x, p₀ x ∂(domainMeasure 𝒳) = 1)
    (hsp_int : Integrable (fun x ↦ s x * p₀ x) (domainMeasure 𝒳)) :
    dualFisherInf 𝒳 α p₀ s = primalFisherSup 𝒳 α p₀ s :=
  le_antisymm
    (dual_strong_duality h𝒳 hα hp₀_int hp₀_nn hp₀_one hsp_int)
    (dual_weak_duality h𝒳 hα hp₀_int hp₀_nn hp₀_one hsp_int)

end StrongDuality

/-! ### 5. Link to `contMaxFisherInfo` and Proposition 3 Part 1 (`dual_no_gap_part1`) -/

section Prop3Part1

private lemma density_facts' {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    {P₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P₀]
    {p₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hp₀_meas : Measurable p₀) (hp₀_nn : ∀ x, 0 ≤ p₀ x)
    (hP₀ : P₀ = (domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (p₀ x))) :
    Integrable p₀ (domainMeasure 𝒳) ∧ ∫ x, p₀ x ∂(domainMeasure 𝒳) = 1 := by
  have hlint : ∫⁻ x, ENNReal.ofReal (p₀ x) ∂(domainMeasure 𝒳) = 1 := by
    have h1 := measure_univ (μ := P₀)
    rwa [hP₀, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  have hint : Integrable p₀ (domainMeasure 𝒳) := ⟨hp₀_meas.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_eNorm, lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (hp₀_nn x), hlint]
    exact ENNReal.one_lt_top⟩
  exact ⟨hint, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hp₀_nn) zero_le_one).mp (by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall hp₀_nn), hlint, ENNReal.ofReal_one])⟩

private lemma integrable_score_mul_density' {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {P : ℝ → Measure (EuclideanSpace ℝ (Fin d))} {θ₀ : ℝ}
    {u : Lp ℝ 2 (P θ₀)} (hP : HasScoreAt P θ₀ u)
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ} (hp₀_meas : Measurable p₀) (hp₀_nn : ∀ x, 0 ≤ p₀ x)
    (hPθ₀ : P θ₀ = (domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (p₀ x)))
    (hu : (u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[P θ₀] s) :
    Integrable (fun x ↦ s x * p₀ x) (domainMeasure 𝒳) := by
  have : IsProbabilityMeasure (P θ₀) := hP.isProbabilityMeasure
  have hu_int := ((Lp.memLp u).integrable one_le_two).congr hu
  rw [hPθ₀, integrable_withDensity_iff hp₀_meas.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hu_int
  exact hu_int.congr (.of_forall fun x ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (hp₀_nn x), mul_comm])

/-- Equivalence of `primalFisherSup` and maximal private Fisher information
`contMaxFisherInfo.{v}` (`FactorizationFisher.tex:1514, 1534`). -/
theorem primalFisherSup_eq_contMaxFisherInfo.{v} {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳_open : IsOpen 𝒳) (h𝒳_ne : 𝒳.Nonempty)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {P : ℝ → Measure (EuclideanSpace ℝ (Fin d))} {θ₀ : ℝ} {u : Lp ℝ 2 (P θ₀)}
    (hP : HasScoreAt P θ₀ u) (hP_ac : ∀ᶠ t in 𝓝 θ₀, P t ≪ domainMeasure 𝒳)
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ} (hp₀_meas : Measurable p₀) (hp₀_nn : ∀ x, 0 ≤ p₀ x)
    (hPθ₀ : P θ₀ = (domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (p₀ x)))
    (hu : (u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[P θ₀] s) {α : ℝ} (hα : 0 < α) :
    primalFisherSup 𝒳 α p₀ s = contMaxFisherInfo.{v} 𝒳 P θ₀ α := by
  have h𝒳 := h𝒳_open.measurableSet
  have : IsProbabilityMeasure (P θ₀) := hP.isProbabilityMeasure
  obtain ⟨hp₀_int, hp₀_one⟩ := density_facts' hp₀_meas hp₀_nn hPθ₀
  have hsp_int := integrable_score_mul_density' hP hp₀_meas hp₀_nn hPθ₀ hu
  have h_ext_eq : sSup { v : ℝ | ∃ μ : Measure (closedBallSet 𝒳 α),
      IsAdmissibleExtremalMeasure 𝒳 α μ ∧
        v = ∫ r : closedBallSet 𝒳 α, contFisherObj 𝒳 p₀ s r.1 ∂μ } =
      primalFisherSup 𝒳 α p₀ s := by
    rw [primalFisherSup_def]
    exact scalar_convex_extremal_sup_eq h𝒳 hα.le
      (continuousOn_contFisherObj_hyperrectSet hp₀_int (.of_forall hp₀_nn) hp₀_one hsp_int)
      (convexOn_contFisherObj_hyperrectSet hp₀_int (.of_forall hp₀_nn) hp₀_one hsp_int)
  have hbdd_P := bddAbove_primalFisherSup (α := α) hp₀_int (.of_forall hp₀_nn) hp₀_one hsp_int
  have h_le : contMaxFisherInfo.{v} 𝒳 P θ₀ α ≤ primalFisherSup 𝒳 α p₀ s := by
    let _mB : MeasurableSpace (ULift.{v} Bool) := borel _
    have : BorelSpace (ULift.{v} Bool) := ⟨rfl⟩
    have : PolishSpace (ULift.{v} Bool) :=
      (Homeomorph.ulift.{v} (X := Bool)).isClosedEmbedding.polishSpace
    let Q₀ : Kernel (EuclideanSpace ℝ (Fin d)) (ULift.{v} Bool) :=
      Kernel.const (EuclideanSpace ℝ (Fin d)) (Measure.dirac (ULift.up true))
    have hne_J : { r : ℝ | ∃ (𝒵 : Type v) (_ : TopologicalSpace 𝒵) (_ : PolishSpace 𝒵)
        (_ : MeasurableSpace 𝒵) (_ : BorelSpace 𝒵)
        (Q : Kernel (EuclideanSpace ℝ (Fin d)) 𝒵),
        IsAlphaLDPKernel 𝒳 Q α ∧
        r = (fisherInfo (fun t ↦ Q ∘ₘ P t) θ₀).toReal }.Nonempty := by
      refine ⟨_, ULift.{v} Bool, inferInstance, inferInstance, inferInstance, inferInstance, Q₀,
        ⟨inferInstance, fun x _ x' _ A _ ↦ ?_⟩, rfl⟩
      simp only [Q₀, Kernel.const_apply]
      exact le_mul_of_one_le_left bot_le
        (by simpa using ENNReal.ofReal_le_ofReal (Real.one_le_exp hα.le))
    rw [contMaxFisherInfo_def]
    refine csSup_le hne_J ?_
    rintro _ ⟨𝒵, _, _, _, _, Q, hQ, rfl⟩
    have : StandardBorelSpace 𝒵 := inferInstance
    obtain ⟨μ, _, hμ_ext_null, hμ_norm, hμ_lo, hμ_hi, hfi_le⟩ :=
      exists_extremalContKernel_fisherInfo_le_kernel h𝒳_open h𝒳_ne hQ hP hP_ac
    have hμ_hyp : ∀ᵐ r ∂μ, r.1 ∈ hyperrectSet 𝒳 α :=
      (ae_iff.mpr hμ_ext_null).mono fun _ hr ↦ extremalSet_subset_hyperrectSet 𝒳 α hr
    have hμ_le_one : μ Set.univ ≤ 1 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ), ← measureReal_def]
      exact (ENNReal.ofReal_le_ofReal hμ_hi).trans_eq ENNReal.ofReal_one
    have h1 := ENNReal.toReal_mono (hP.bind (extremalContKernel 𝒳 α μ)).fisherInfo_ne_top hfi_le
    have h2 : (fisherInfo (fun t ↦ extremalContKernel 𝒳 α μ ∘ₘ P t) θ₀).toReal =
        ∫ r : closedBallSet 𝒳 α, contFisherObj 𝒳 p₀ s r.1 ∂μ :=
      toReal_fisherInfo_bind_extremalContKernel_eq_integral h𝒳
        (lt_of_lt_of_le (Real.exp_pos (-α)) hμ_lo) hμ_hyp hμ_norm hP hp₀_meas hp₀_nn hPθ₀ hu
    have h3 : ∫ r : closedBallSet 𝒳 α, contFisherObj 𝒳 p₀ s r.1 ∂μ ≤
        primalFisherSup 𝒳 α p₀ s := by
      rw [primalFisherSup_def]
      exact le_csSup hbdd_P ⟨μ, ⟨hμ_le_one, hμ_hyp, hμ_norm⟩, rfl⟩
    exact h1.trans (h2 ▸ h3)
  have h_ge : primalFisherSup 𝒳 α p₀ s ≤ contMaxFisherInfo.{v} 𝒳 P θ₀ α := by
    rw [← h_ext_eq]
    obtain ⟨μ₀, _, hμ₀_ext_null, hμ₀_norm, -, hμ₀_hi, -⟩ :=
      continuous_fisher_lower_bound_extremal h𝒳_open h𝒳_ne hP hp₀_meas hp₀_nn hPθ₀ hu hα.le
    have hμ₀_adm : IsAdmissibleExtremalMeasure 𝒳 α μ₀ := by
      refine ⟨?_, ae_iff.mpr hμ₀_ext_null, hμ₀_norm⟩
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ₀ Set.univ), ← measureReal_def]
      exact (ENNReal.ofReal_le_ofReal hμ₀_hi).trans_eq ENNReal.ofReal_one
    refine csSup_le ⟨_, μ₀, hμ₀_adm, rfl⟩ ?_
    rintro _ ⟨μ, hμ, rfl⟩
    have : IsFiniteMeasure μ := ⟨hμ.1.trans_lt (by norm_num)⟩
    have hμ_hyp : ∀ᵐ r ∂μ, r.1 ∈ hyperrectSet 𝒳 α :=
      hμ.2.1.mono fun _ hr ↦ extremalSet_subset_hyperrectSet 𝒳 α hr
    have hmass := mass_bounds_of_extremalContNormalized h𝒳
      (domainMeasure_ne_zero_of_isOpen_nonempty h𝒳_open h𝒳_ne) hμ_hyp hμ.2.2
    have hμ_pos : 0 < μ.real Set.univ := lt_of_lt_of_le (Real.exp_pos (-α)) hmass.1
    have hfi_eq : (fisherInfo (fun t ↦ extremalContKernel 𝒳 α μ ∘ₘ P t) θ₀).toReal =
        ∫ r : closedBallSet 𝒳 α, contFisherObj 𝒳 p₀ s r.1 ∂μ :=
      toReal_fisherInfo_bind_extremalContKernel_eq_integral h𝒳 hμ_pos hμ_hyp hμ.2.2 hP
        hp₀_meas hp₀_nn hPθ₀ hu
    exact hfi_eq ▸
      toReal_fisherInfo_extremalContKernel_le_contMaxFisherInfo.{v} h𝒳_open h𝒳_ne hP hP_ac
        hp₀_meas hp₀_nn hPθ₀ hu hμ_hyp hmass.1 hmass.2
  exact le_antisymm h_ge h_le

/-- **Proposition 3, Part 1 (`prop : dual no gap`, `FactorizationFisher.tex:1542`)**:
strong duality `Ĩ* = I* = J^{max, α}_{θ₀}`. -/
theorem dual_no_gap_part1.{v} {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳_open : IsOpen 𝒳) (h𝒳_ne : 𝒳.Nonempty)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {P : ℝ → Measure (EuclideanSpace ℝ (Fin d))} {θ₀ : ℝ} {u : Lp ℝ 2 (P θ₀)}
    (hP : HasScoreAt P θ₀ u) (hP_ac : ∀ᶠ t in 𝓝 θ₀, P t ≪ domainMeasure 𝒳)
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ} (hp₀_meas : Measurable p₀) (hp₀_nn : ∀ x, 0 ≤ p₀ x)
    (hPθ₀ : P θ₀ = (domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (p₀ x)))
    (hu : (u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[P θ₀] s) {α : ℝ} (hα : 0 < α) :
    dualFisherInf 𝒳 α p₀ s = primalFisherSup 𝒳 α p₀ s ∧
      primalFisherSup 𝒳 α p₀ s = contMaxFisherInfo.{v} 𝒳 P θ₀ α := by
  have : IsProbabilityMeasure (P θ₀) := hP.isProbabilityMeasure
  obtain ⟨hp₀_int, hp₀_one⟩ := density_facts' hp₀_meas hp₀_nn hPθ₀
  have hsp_int := integrable_score_mul_density' hP hp₀_meas hp₀_nn hPθ₀ hu
  exact ⟨dualFisherInf_eq_primalFisherSup h𝒳_open.measurableSet hα.le hp₀_int (.of_forall hp₀_nn)
      hp₀_one hsp_int,
    primalFisherSup_eq_contMaxFisherInfo.{v} h𝒳_open h𝒳_ne hP hP_ac hp₀_meas hp₀_nn hPθ₀ hu hα⟩

end Prop3Part1

/-! ### 6. Unconditional Non-Vacuity Witness -/

section DualWitness

/-- **Non-vacuity witness**: on `unitDomainIoo` with the tilted Bernoulli model from
`exists_continuous_fisher_witness` and `α = 1`, both `dual_strong_duality` and
`dual_no_gap_part1` hold with strictly positive common value
`0 < dualFisherInf 𝒳 α p₀ s = primalFisherSup 𝒳 α p₀ s = contMaxFisherInfo.{v} 𝒳 P θ₀ α`. -/
theorem exists_dual_weak_strong_witness.{v} :
    ∃ (𝒳 : Set (EuclideanSpace ℝ (Fin 1))) (α : ℝ)
      (_ : MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))))
      (_ : BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))))
      (P : ℝ → Measure (EuclideanSpace ℝ (Fin 1))) (θ₀ : ℝ) (u : Lp ℝ 2 (P θ₀))
      (p₀ s : EuclideanSpace ℝ (Fin 1) → ℝ),
      IsOpen 𝒳 ∧ 𝒳.Nonempty ∧ 0 < α ∧ HasScoreAt P θ₀ u ∧
        (∀ᶠ t in 𝓝 θ₀, P t ≪ domainMeasure 𝒳) ∧
        Measurable p₀ ∧ (∀ x, 0 ≤ p₀ x) ∧
        P θ₀ = (domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (p₀ x)) ∧
        (u : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[P θ₀] s ∧
        0 < dualFisherInf 𝒳 α p₀ s ∧
        dualFisherInf 𝒳 α p₀ s = primalFisherSup 𝒳 α p₀ s ∧
        primalFisherSup 𝒳 α p₀ s = contMaxFisherInfo.{v} 𝒳 P θ₀ α := by
  obtain ⟨𝒳, P, θ₀, u, p₀, s, h𝒳_open, h𝒳_ne, hP, hP_ac, hp₀_meas, hp₀_nn, hPθ₀, hu, _, hpos⟩ :=
    exists_continuous_fisher_witness.{v}
  let _mW : MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) := borel _
  have _bW : BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) := ⟨rfl⟩
  have ⟨h1, h2⟩ :=
    dual_no_gap_part1.{v} h𝒳_open h𝒳_ne hP hP_ac hp₀_meas hp₀_nn hPθ₀ hu one_pos
  have hJ_pos : 0 < contMaxFisherInfo.{v} 𝒳 P θ₀ 1 := hpos 1 one_pos
  exact ⟨𝒳, 1, _mW, _bW, P, θ₀, u, p₀, s, h𝒳_open, h𝒳_ne, one_pos, hP, hP_ac, hp₀_meas, hp₀_nn,
    hPθ₀, hu, (h1.trans h2).symm ▸ hJ_pos, h1, h2⟩

end DualWitness

end Papers.arxiv_2507_21769
