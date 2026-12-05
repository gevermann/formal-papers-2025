module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liviu Aolaritei, Bart P. G. Van Parys,
   Henry Lam, Michael I. Jordan, "Stochastic Optimization with Optimal Importance Sampling",
   arXiv:2504.03560, https://arxiv.org/abs/2504.03560. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03560.PolyhedralOptimality
public import Papers.arxiv_2504_03560.ImportanceSampling

import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.Gradient

/-!
# Variance-Minimization Objective and KKT Conditions for Optimal IS

Measurability of polyhedral active-set projectors, variance-minimization objective `v(θ, μ)`,
convexity and differentiability under dominated likelihood-ratio classes (`AssumptionIS`), and
polyhedral KKT optimality of `μ*` (`arXiv:2504.03560`, Section 4) under standard Lean axioms.
-/

public section
open Bornology Filter InnerProductSpace MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal Matrix MeasureTheory NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2504_03560
attribute [local simp] activeMatrix_apply toEuclideanLin_activeMatrix_apply activeRhs_apply
  inactiveMatrix_apply inactiveRhs_apply mem_polyhedron_iff mem_activeFinset_iff
  mem_inactiveFinset_iff mem_activeNullspace_iff activeProjector_comp_self
  activeProjector_apply_idem activeProjector_comp_adjoint_activeMatrix
  toEuclideanLin_activeProjectorMatrix expectedObj_apply stochGrad_apply hessianLin_apply
  toEuclideanLin_hessianMatrix rmSAIter_zero rmSAIter_succ prSAIter_zero prSAIter_succ
  ndaAvg_apply ndaProxObj_apply ndaStep_univ ndaIter_zero ndaIter_succ projHessian_apply
  toEuclideanLin_projHessianPseudoInvMatrix rnISStochGrad_apply paramISStochGrad_apply
  expTiltCgf_apply expTiltRatio_apply expTiltMeasure_apply_eq nqeObj_apply
local notation:1024 "EucV " n:1024 => EuclideanSpace ℝ (Fin n)
local notation:1024 "Mat " m:1024 n:1024 => Matrix (Fin m) (Fin n) ℝ
local notation:1024 "toLin " M:1024 => Matrix.toEuclideanLin M
local notation "toCLM" => LinearMap.toContinuousLinearMap
local notation "covM" => TauCeti.covMatrix

variable {p s r q m : ℕ}

/-! ### 1. Measurability of Active Projectors and Variance-Minimization Objective -/

theorem measurableSet_activeFinset_eq (A : Mat p s) (b : Fin p → ℝ) (S : Finset (Fin p)) :
    MeasurableSet {θ : EucV s | activeFinset A b θ = S} := by
  have hset : {θ : EucV s | activeFinset A b θ = S} =
      ⋂ j : Fin p, if j ∈ S then {θ | (A *ᵥ θ.ofLp) j = b j}
        else {θ | (A *ᵥ θ.ofLp) j ≠ b j} := by
    ext θ; simp only [mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, mem_activeFinset_iff]
    refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩ <;> specialize h j <;> split_ifs at * <;> tauto
  rw [hset]; refine MeasurableSet.iInter fun j ↦ ?_
  have hc : Continuous fun θ : EucV s ↦ (A *ᵥ θ.ofLp) j := by
    rw [show (fun θ : EucV s ↦ (A *ᵥ θ.ofLp) j) = fun θ ↦ toLin A θ j by
      ext; simp [Matrix.toLpLin_apply]]
    exact (EuclideanSpace.proj j).continuous.comp (toCLM (toLin A)).continuous
  split_ifs
  · exact (isClosed_eq hc continuous_const).measurableSet
  · exact (isOpen_ne_fun hc continuous_const).measurableSet

private lemma measurable_of_congr_activeFinset {β : Type*} [MeasurableSpace β]
    (A : Mat p s) (b : Fin p → ℝ) {f : EucV s → β}
    (hcongr : ∀ θ₁ θ₂, activeFinset A b θ₁ = activeFinset A b θ₂ → f θ₁ = f θ₂) :
    Measurable f := by
  classical
  intro U _
  have hpre : f ⁻¹' U = ⋃ S : Finset (Fin p),
      if ∃ θ, activeFinset A b θ = S ∧ f θ ∈ U then {θ | activeFinset A b θ = S} else ∅ := by
    ext θ; simp only [Set.mem_preimage, Set.mem_iUnion]
    refine ⟨fun hU ↦ ⟨activeFinset A b θ, ?_⟩, fun ⟨S, hS⟩ ↦ ?_⟩
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨θ, rfl, hU⟩ h]; rfl
    · split_ifs at hS with hex
      · rcases hex with ⟨θ', hS', hU'⟩; rwa [hcongr θ θ' (hS.trans hS'.symm)]
      · exact False.elim hS
  rw [hpre]; refine MeasurableSet.iUnion fun S ↦ ?_
  split_ifs
  · exact measurableSet_activeFinset_eq A b S
  · exact MeasurableSet.empty

/-- Borel measurability of `θ ↦ activeProjectorMatrix A b θ` via finite active-set partition. -/
theorem measurable_activeProjectorMatrix (A : Mat p s) (b : Fin p → ℝ) :
    Measurable (activeProjectorMatrix A b) :=
  measurable_of_congr_activeFinset A b fun θ₁ θ₂ h ↦ by
    rw [activeProjectorMatrix_def, activeProjectorMatrix_def, activeProjector_congr_activeFinset h]

/-- Borel measurability of `θ ↦ toCLM (activeProjector A b θ)` as a continuous linear map. -/
theorem measurable_activeProjector (A : Mat p s) (b : Fin p → ℝ) :
    Measurable (fun θ : EucV s ↦ toCLM (activeProjector A b θ)) :=
  measurable_of_congr_activeFinset A b fun _ _ h ↦
    congrArg toCLM (activeProjector_congr_activeFinset h)

theorem measurable_activeProjector_apply {α : Type*} [MeasurableSpace α]
    (A : Mat p s) (b : Fin p → ℝ) {g₁ g₂ : α → EucV s}
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) :
    Measurable (fun a ↦ activeProjector A b (g₁ a) (g₂ a)) :=
  isBoundedBilinearMap_apply.continuous.measurable.comp
    (((measurable_activeProjector A b).comp hg₁).prodMk hg₂)

section VarObjDefs
variable (A : Mat p s) (b : Fin p → ℝ) (ℙ₀ : Measure (EucV r))
  (G : EucV s → EucV r → EucV s) (ℓ : EucV r → EucV m → ℝ)
  (θ : EucV s) (μ : EucV m) (x : EucV r)

/-- Sample variance loss `V(θ, μ, x) = ‖P_{A_a^θ} G(θ, x)‖² ℓ(x, μ)`. -/
noncomputable def isVarLoss : ℝ := ‖activeProjector A b θ (G θ x)‖ ^ 2 * ℓ x μ
theorem isVarLoss_def :
    isVarLoss A b G ℓ = fun θ μ x ↦ ‖activeProjector A b θ (G θ x)‖ ^ 2 * ℓ x μ := by rfl
@[local simp] theorem isVarLoss_apply :
    isVarLoss A b G ℓ θ μ x = ‖activeProjector A b θ (G θ x)‖ ^ 2 * ℓ x μ := by rfl

/-- Expected importance-sampling variance objective `v(θ, μ) = ∫ V(θ, μ, x) dℙ₀(x)`. -/
noncomputable def isVarObj : ℝ := ∫ y, isVarLoss A b G ℓ θ μ y ∂ℙ₀
theorem isVarObj_def :
    isVarObj A b ℙ₀ G ℓ = fun θ μ ↦ ∫ y, isVarLoss A b G ℓ θ μ y ∂ℙ₀ := by rfl
@[local simp] theorem isVarObj_apply :
    isVarObj A b ℙ₀ G ℓ θ μ = ∫ y, isVarLoss A b G ℓ θ μ y ∂ℙ₀ := by rfl

/-- Sample gradient `H(θ, μ, x) = ‖P_{A_a^θ} G(θ, x)‖² • ∇_μ ℓ(x, μ)` of `isVarLoss` in `μ`. -/
noncomputable def isVarStochGrad : EucV m :=
  ‖activeProjector A b θ (G θ x)‖ ^ 2 • gradient (fun μ' ↦ ℓ x μ') μ
theorem isVarStochGrad_def : isVarStochGrad A b G ℓ =
    fun θ μ x ↦ ‖activeProjector A b θ (G θ x)‖ ^ 2 • gradient (fun μ' ↦ ℓ x μ') μ := by rfl
@[local simp] theorem isVarStochGrad_apply : isVarStochGrad A b G ℓ θ μ x =
    ‖activeProjector A b θ (G θ x)‖ ^ 2 • gradient (fun μ' ↦ ℓ x μ') μ := by rfl
end VarObjDefs
attribute [local simp] isVarLoss_apply isVarObj_apply isVarStochGrad_apply

theorem memLp_two_activeProjector_paramISStochGrad {ℳ : Set (EucV m)} {ℙ₀ : Measure (EucV r)}
    [SigmaFinite ℙ₀] {ℙ_IS : EucV m → Measure (EucV r)} {ℓ : EucV r → EucV m → ℝ}
    (hF : IsParametricISFamily ℳ ℙ₀ ℙ_IS ℓ) {μ : EucV m} (hμ : μ ∈ ℳ)
    (A : Mat p s) (b : Fin p → ℝ) {G : EucV s → EucV r → EucV s} {θ : EucV s}
    (hG_meas : Measurable (G θ)) (hG_sq : Integrable (fun x ↦ ‖G θ x‖ ^ 2 * ℓ x μ) ℙ₀) :
    MemLp (fun x ↦ activeProjector A b θ (paramISStochGrad G ℓ μ θ x)) 2 (ℙ_IS μ) := by
  have := hF.isProb μ hμ
  have hm : AEStronglyMeasurable
      (fun x ↦ activeProjector A b θ (paramISStochGrad G ℓ μ θ x)) (ℙ_IS μ) := by
    simp_rw [paramISStochGrad_apply]
    exact ((toCLM (activeProjector A b θ)).measurable.comp
      ((hF.measurable_ℓ μ hμ).smul hG_meas)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  have hdom : Integrable (fun x ↦ ‖paramISStochGrad G ℓ μ θ x‖ ^ 2) (ℙ_IS μ) := by
    refine ((integrable_rnDeriv_smul_iff (hF.absCont μ hμ)).mpr hG_sq).congr ?_
    filter_upwards [hF.rnDeriv_ae_eq μ hμ] with x hx
    rw [smul_eq_mul, hx, paramISStochGrad_apply, norm_smul,
      Real.norm_of_nonneg (hF.nonneg_ℓ x μ)]; ring
  exact hdom.mono' (hm.norm.pow 2) (Eventually.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_activeProjector_apply_le A b θ _) 2)

/-- At a KKT-optimal point `θStar` where `P_{A_a*} ∇f(θStar) = 0`, the projected IS covariance
trace simplifies to `isVarObj A b ℙ₀ G ℓ θStar μ`. -/
theorem projISVarTrace_eq_isVarObj_at_opt {ℳ : Set (EucV m)} {ℙ₀ : Measure (EucV r)}
    [IsProbabilityMeasure ℙ₀] {ℙ_IS : EucV m → Measure (EucV r)} {ℓ : EucV r → EucV m → ℝ}
    (hF : IsParametricISFamily ℳ ℙ₀ ℙ_IS ℓ) {μ : EucV m} (hμ : μ ∈ ℳ)
    (A : Mat p s) (b : Fin p → ℝ) {f : EucV s → ℝ} {G : EucV s → EucV r → EucV s} {θStar : EucV s}
    (hY : MemLp (fun x ↦ activeProjector A b θStar (paramISStochGrad G ℓ μ θStar x)) 2 (ℙ_IS μ))
    (hG_int : Integrable (G θStar) ℙ₀) (hmean : ∫ x, G θStar x ∂ℙ₀ = gradient f θStar)
    (hkkt : activeProjector A b θStar (gradient f θStar) = 0) :
    (covM ((ℙ_IS μ).map (fun x ↦
        activeProjector A b θStar (paramISStochGrad G ℓ μ θStar x)))).trace =
      isVarObj A b ℙ₀ G ℓ θStar μ ∧
    projISVarTrace A b ℙ₀ (ℙ_IS μ) G θStar = isVarObj A b ℙ₀ G ℓ θStar μ := by
  have := hF.isProb μ hμ
  have hproj_mean : ∫ x, activeProjector A b θStar (G θStar x) ∂ℙ₀ = 0 := by
    have hc := (toCLM (activeProjector A b θStar)).integral_comp_comm hG_int
    change ∫ x, activeProjector A b θStar (G θStar x) ∂ℙ₀ =
      activeProjector A b θStar (∫ x, G θStar x ∂ℙ₀) at hc
    rw [hc, hmean, hkkt]
  have h1 : (covM ((ℙ_IS μ).map (fun x ↦
      activeProjector A b θStar (paramISStochGrad G ℓ μ θStar x)))).trace =
      isVarObj A b ℙ₀ G ℓ θStar μ := by
    rw [hF.covMatrix_trace_paramISStochGrad_eq hμ A b hY, hproj_mean, norm_zero, sq, mul_zero,
      sub_zero, isVarObj_apply]; rfl
  have hae : (fun x ↦ activeProjector A b θStar (paramISStochGrad G ℓ μ θStar x)) =ᵐ[ℙ_IS μ]
      fun x ↦ activeProjector A b θStar (rnISStochGrad G ℙ₀ (ℙ_IS μ) θStar x) :=
    (hF.rnDeriv_ae_eq μ hμ).mono fun x hx ↦ by
      simp [paramISStochGrad_apply, rnISStochGrad_apply, hx]
  exact ⟨h1, by rw [projISVarTrace_def, ← Measure.map_congr hae, h1]⟩

/-! ### 2. `AssumptionIS`, Convexity and Differentiability of `v`, and KKT Conditions -/

/-- Structural assumptions on the importance-sampling variance minimization problem. -/
structure AssumptionIS (A : Mat p s) (b : Fin p → ℝ) (C : Mat q m) (d : Fin q → ℝ)
    (U_ℳ : Set (EucV m)) (ℙ₀ : Measure (EucV r)) (G : EucV s → EucV r → EucV s)
    (ℓ : EucV r → EucV m → ℝ) (θStar : EucV s) (μStar : EucV m) (G_M H_M : ℝ) : Prop where
  /-- Openness of the ambient domain `U_ℳ` on which `ℓ(x, ·)` is log-convex and differentiable. -/
  isOpen_domain : IsOpen U_ℳ
  /-- Inclusion of the polyhedral IS feasible set `polyhedron C d` in `U_ℳ`. -/
  polyhedron_subset_domain : polyhedron C d ⊆ U_ℳ
  /-- Structural likelihood-ratio regularity on `U_ℳ`. -/
  isClass : AssumptionISClass U_ℳ ℓ
  /-- Feasibility of the optimal IS parameter `μStar`. -/
  mem_polyhedron : μStar ∈ polyhedron C d
  /-- Strict global optimality of `μStar` for `isVarObj A b ℙ₀ G ℓ θStar` on `polyhedron C d`. -/
  unique_minimizer : ∀ μ ∈ polyhedron C d, μ ≠ μStar →
    isVarObj A b ℙ₀ G ℓ θStar μStar < isVarObj A b ℙ₀ G ℓ θStar μ
  /-- Twice continuous differentiability of `isVarObj A b ℙ₀ G ℓ θStar` near `μStar`. -/
  contDiffOn_two : ∃ W : Set (EucV m), IsOpen W ∧ μStar ∈ W ∧
    ContDiffOn ℝ 2 (isVarObj A b ℙ₀ G ℓ θStar) W
  /-- Symmetric positive definiteness of the Euclidean Hessian of `v(θStar, ·)` at `μStar`. -/
  posDef_hessian : (hessianMatrix (isVarObj A b ℙ₀ G ℓ θStar) μStar).PosDef
  /-- Boundedness of the polyhedral IS parameter set `polyhedron C d`. -/
  isBounded : IsBounded (polyhedron C d)
  /-- Nonnegativity of the second-moment bound `G_M`. -/
  nonneg_G_M : 0 ≤ G_M
  /-- Nonnegativity of the second-moment bound `H_M`. -/
  nonneg_H_M : 0 ≤ H_M
  /-- Integrability of `‖G(θ, x)‖² ℓ(x, μ)` over `ℙ₀` on `polyhedron A b × U_ℳ`. -/
  integrable_G_sq : ∀ θ ∈ polyhedron A b, ∀ μ ∈ U_ℳ,
    Integrable (fun x ↦ ‖G θ x‖ ^ 2 * ℓ x μ) ℙ₀
  /-- Uniform bound `∫ ‖G(θ, x)‖² ℓ(x, μ) dℙ₀ ≤ G_M²` on `polyhedron A b × polyhedron C d`. -/
  bound_G_sq : ∀ θ ∈ polyhedron A b, ∀ μ ∈ polyhedron C d,
    ∫ x, ‖G θ x‖ ^ 2 * ℓ x μ ∂ℙ₀ ≤ G_M ^ 2
  /-- Integrability of `‖H(θ, μ, x)‖²` over `ℙ₀` on `polyhedron A b × polyhedron C d`. -/
  integrable_H_sq : ∀ θ ∈ polyhedron A b, ∀ μ ∈ polyhedron C d,
    Integrable (fun x ↦ ‖activeProjector A b θ (G θ x)‖ ^ 4 *
      ‖gradient (fun μ' ↦ ℓ x μ') μ‖ ^ 2) ℙ₀
  /-- Uniform bound `∫ ‖H(θ, μ, x)‖² dℙ₀ ≤ H_M²` on `polyhedron A b × polyhedron C d`. -/
  bound_H_sq : ∀ θ ∈ polyhedron A b, ∀ μ ∈ polyhedron C d,
    ∫ x, ‖activeProjector A b θ (G θ x)‖ ^ 4 * ‖gradient (fun μ' ↦ ℓ x μ') μ‖ ^ 2 ∂ℙ₀ ≤ H_M ^ 2

theorem assumptionIS_iff {A : Mat p s} {b : Fin p → ℝ} {C : Mat q m} {d : Fin q → ℝ}
    {U_ℳ : Set (EucV m)} {ℙ₀ : Measure (EucV r)} {G : EucV s → EucV r → EucV s}
    {ℓ : EucV r → EucV m → ℝ} {θStar : EucV s} {μStar : EucV m} {G_M H_M : ℝ} :
    AssumptionIS A b C d U_ℳ ℙ₀ G ℓ θStar μStar G_M H_M ↔
      IsOpen U_ℳ ∧ polyhedron C d ⊆ U_ℳ ∧ AssumptionISClass U_ℳ ℓ ∧ μStar ∈ polyhedron C d ∧
      (∀ μ ∈ polyhedron C d, μ ≠ μStar →
        isVarObj A b ℙ₀ G ℓ θStar μStar < isVarObj A b ℙ₀ G ℓ θStar μ) ∧
      (∃ W, IsOpen W ∧ μStar ∈ W ∧ ContDiffOn ℝ 2 (isVarObj A b ℙ₀ G ℓ θStar) W) ∧
      (hessianMatrix (isVarObj A b ℙ₀ G ℓ θStar) μStar).PosDef ∧ IsBounded (polyhedron C d) ∧
      0 ≤ G_M ∧ 0 ≤ H_M ∧
      (∀ θ ∈ polyhedron A b, ∀ μ ∈ U_ℳ, Integrable (fun x ↦ ‖G θ x‖ ^ 2 * ℓ x μ) ℙ₀) ∧
      (∀ θ ∈ polyhedron A b, ∀ μ ∈ polyhedron C d, ∫ x, ‖G θ x‖ ^ 2 * ℓ x μ ∂ℙ₀ ≤ G_M ^ 2) ∧
      (∀ θ ∈ polyhedron A b, ∀ μ ∈ polyhedron C d, Integrable (fun x ↦
        ‖activeProjector A b θ (G θ x)‖ ^ 4 * ‖gradient (fun μ' ↦ ℓ x μ') μ‖ ^ 2) ℙ₀) ∧
      ∀ θ ∈ polyhedron A b, ∀ μ ∈ polyhedron C d, ∫ x,
        ‖activeProjector A b θ (G θ x)‖ ^ 4 * ‖gradient (fun μ' ↦ ℓ x μ') μ‖ ^ 2 ∂ℙ₀ ≤ H_M ^ 2 :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12, h.13, h.14⟩,
   fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩

theorem AssumptionIS.integrable_isVarLoss
    {A : Mat p s} {b : Fin p → ℝ} {C : Mat q m} {d : Fin q → ℝ} {U_ℳ : Set (EucV m)}
    {ℙ₀ : Measure (EucV r)} {G : EucV s → EucV r → EucV s} {ℓ : EucV r → EucV m → ℝ}
    {θStar : EucV s} {μStar : EucV m} {G_M H_M : ℝ}
    (hIS : AssumptionIS A b C d U_ℳ ℙ₀ G ℓ θStar μStar G_M H_M)
    {θ : EucV s} (hθ : θ ∈ polyhedron A b) (hG_meas : AEStronglyMeasurable (G θ) ℙ₀)
    (hℓ_meas : ∀ μ ∈ U_ℳ, AEStronglyMeasurable (fun x ↦ ℓ x μ) ℙ₀)
    {μ : EucV m} (hμ : μ ∈ U_ℳ) :
    Integrable (isVarLoss A b G ℓ θ μ) ℙ₀ := by
  have hp_meas : AEStronglyMeasurable (fun x ↦ ‖activeProjector A b θ (G θ x)‖ ^ 2) ℙ₀ :=
    (((toCLM (activeProjector A b θ)).continuous.comp_aestronglyMeasurable hG_meas).norm).pow 2
  refine (hIS.integrable_G_sq θ hθ μ hμ).mono' (hp_meas.mul (hℓ_meas μ hμ))
    (Eventually.of_forall fun x ↦ ?_)
  have hℓ_nn : 0 ≤ ℓ x μ := (hIS.isClass.pos_ℓ x μ hμ).le
  rw [isVarLoss_apply, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hℓ_nn)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (norm_activeProjector_apply_le A b θ _) 2) hℓ_nn

/-- Directional derivative along a ray `t ↦ ψ (μ + t • v)` from a gradient `HasGradientAt`. -/
theorem hasDerivAt_ray_of_hasGradientAt {ψ : EucV m → ℝ} {μ v g : EucV m}
    (hg : HasGradientAt ψ g μ) :
    HasDerivAt (fun t : ℝ ↦ ψ (μ + t • v)) ⟪g, v⟫ 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ μ + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add μ
  have hg0 : HasFDerivAt ψ (toDual ℝ (EucV m) g) (μ + (0 : ℝ) • v) := by
    simpa using hg.hasFDerivAt
  simpa [Function.comp_def, toDual_apply_apply] using hg0.comp_hasDerivAt 0 h1

private lemma convex_diff_quotient_bounds {U : Set (EucV m)} {ψ : EucV m → ℝ}
    (hconv : ConvexOn ℝ U ψ) {μ v g : EucV m} (hg : HasGradientAt ψ g μ)
    {δ : ℝ} (hδ : 0 < δ) (hp : μ + δ • v ∈ U) (hm : μ - δ • v ∈ U) (h0 : μ ∈ U) :
    (∀ t ∈ Set.Ioc 0 δ,
      -(ψ (μ - δ • v) - ψ μ) / δ ≤ (ψ (μ + t • v) - ψ μ) / t ∧
        (ψ (μ + t • v) - ψ μ) / t ≤ (ψ (μ + δ • v) - ψ μ) / δ) ∧
    HasDerivAt (fun t : ℝ ↦ ψ (μ + t • v)) ⟪g, v⟫ 0 ∧
    -(ψ (μ - δ • v) - ψ μ) / δ ≤ ⟪g, v⟫ ∧ ⟪g, v⟫ ≤ (ψ (μ + δ • v) - ψ μ) / δ := by
  have hd := hasDerivAt_ray_of_hasGradientAt hg (v := v)
  have hbounds : ∀ t ∈ Set.Ioc 0 δ,
      -(ψ (μ - δ • v) - ψ μ) / δ ≤ (ψ (μ + t • v) - ψ μ) / t ∧
        (ψ (μ + t • v) - ψ μ) / t ≤ (ψ (μ + δ • v) - ψ μ) / δ := fun t ⟨ht0, htδ⟩ ↦ by
    have ht_eq : (1 - t / δ) • μ + (t / δ) • (μ + δ • v) = μ + t • v := by
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hδ.ne']; ring
    have ha : 0 ≤ 1 - t / δ := sub_nonneg.mpr ((div_le_one hδ).mpr htδ)
    have hb : 0 ≤ t / δ := div_nonneg ht0.le hδ.le
    have ht_mem : μ + t • v ∈ U := ht_eq ▸ hconv.1 h0 hp ha hb (by ring)
    have hub : (ψ (μ + t • v) - ψ μ) / t ≤ (ψ (μ + δ • v) - ψ μ) / δ := by
      have hc := hconv.2 h0 hp ha hb (by ring)
      rw [ht_eq] at hc; simp only [smul_eq_mul] at hc
      have hm1 := mul_le_mul_of_nonneg_left hc hδ.le
      field_simp [hδ.ne'] at hm1
      rw [div_le_div_iff₀ ht0 hδ]; linarith
    have hlb : -(ψ (μ - δ • v) - ψ μ) / δ ≤ (ψ (μ + t • v) - ψ μ) / t := by
      have hs_pos : 0 < t + δ := by linarith
      have hc := hconv.2 ht_mem hm (div_nonneg hδ.le hs_pos.le) (div_nonneg ht0.le hs_pos.le)
        (by field_simp [hs_pos.ne']; ring)
      rw [show (δ / (t + δ)) • (μ + t • v) + (t / (t + δ)) • (μ - δ • v) = μ by
        ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hs_pos.ne']; ring] at hc
      simp only [smul_eq_mul] at hc
      have hm1 := mul_le_mul_of_nonneg_left hc hs_pos.le
      field_simp [hs_pos.ne'] at hm1
      rw [div_le_div_iff₀ hδ ht0]; linarith
    exact ⟨hlb, hub⟩
  have hlim : Tendsto (fun t : ℝ ↦ (ψ (μ + t • v) - ψ μ) / t) (𝓝[>] 0) (𝓝 ⟪g, v⟫) := by
    simpa [div_eq_inv_mul, sub_zero] using hd.tendsto_slope_zero_right
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioc 0 δ := Ioc_mem_nhdsGT hδ
  exact ⟨hbounds, hd, ge_of_tendsto hlim (hev.mono fun t ht ↦ (hbounds t ht).1),
    le_of_tendsto hlim (hev.mono fun t ht ↦ (hbounds t ht).2)⟩

/-- Convexity and differentiability of `v(θ, μ) = isVarObj A b ℙ₀ G ℓ θ μ` on `U_ℳ`, with
`∇_μ v(θ, μ) = ∫ H(θ, μ, x) dℙ₀(x)`. -/
theorem convexOn_and_hasGradientAt_isVarObj {U_ℳ : Set (EucV m)} {ℙ₀ : Measure (EucV r)}
    (A : Mat p s) (b : Fin p → ℝ) (G : EucV s → EucV r → EucV s) {ℓ : EucV r → EucV m → ℝ}
    (θ : EucV s) (hU_open : IsOpen U_ℳ) (hClass : AssumptionISClass U_ℳ ℓ)
    (hV_int : ∀ μ ∈ U_ℳ, Integrable (isVarLoss A b G ℓ θ μ) ℙ₀) :
    ConvexOn ℝ U_ℳ (isVarObj A b ℙ₀ G ℓ θ) ∧
      ∀ μ ∈ U_ℳ, Integrable (isVarStochGrad A b G ℓ θ μ) ℙ₀ ∧
        HasGradientAt (isVarObj A b ℙ₀ G ℓ θ) (∫ x, isVarStochGrad A b G ℓ θ μ x ∂ℙ₀) μ := by
  let φ (x : EucV r) (μ : EucV m) : ℝ := isVarLoss A b G ℓ θ μ x
  let Ψ (μ : EucV m) : ℝ := isVarObj A b ℙ₀ G ℓ θ μ
  have hφ_conv (x : EucV r) : ConvexOn ℝ U_ℳ (φ x) :=
    ⟨hClass.convex_domain, fun u hu v hv a c ha hc hac ↦ by
      simpa only [φ, isVarLoss_apply, smul_eq_mul, mul_add, mul_left_comm] using
        mul_le_mul_of_nonneg_left ((hClass.convexOn_ℓ x).2 hu hv ha hc hac) (sq_nonneg _)⟩
  have hΨ_conv : ConvexOn ℝ U_ℳ Ψ := by
    refine ⟨hClass.convex_domain, fun u hu v hv a c ha hc hac ↦ ?_⟩
    have hu_i := (hV_int u hu).const_mul a; have hv_i := (hV_int v hv).const_mul c
    refine (integral_mono (hV_int _ (hClass.convex_domain hu hv ha hc hac)) (hu_i.add hv_i)
      fun x ↦ (hφ_conv x).2 hu hv ha hc hac).trans_eq ?_
    change ∫ x, a * φ x u + c * φ x v ∂ℙ₀ = _
    rw [integral_add hu_i hv_i, integral_const_mul, integral_const_mul]; rfl
  refine ⟨hΨ_conv, fun μ hμ ↦ ?_⟩
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU_open.mem_nhds hμ)
  have hmem_ball {v : EucV m} (hv : ‖v‖ ≤ 1) {t : ℝ} (ht : |t| ≤ δ) : μ + t • v ∈ U_ℳ :=
    hball <| mem_closedBall_iff_norm.mpr <| by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hv (abs_nonneg t)).trans (by linarith)
  have hφ_grad (x : EucV r) : HasGradientAt (φ x) (isVarStochGrad A b G ℓ θ μ x) μ := by
    rw [hasGradientAt_iff_hasFDerivAt, isVarStochGrad_apply, map_smul]
    exact ((hClass.differentiableAt x μ hμ).hasGradientAt.hasFDerivAt).const_smul
      (‖activeProjector A b θ (G θ x)‖ ^ 2)
  have hdir {v : EucV m} (hv : ‖v‖ ≤ 1) :
      Integrable (fun x ↦ ⟪isVarStochGrad A b G ℓ θ μ x, v⟫) ℙ₀ ∧
        Tendsto (fun t : ℝ ↦ t⁻¹ * (Ψ (μ + t • v) - Ψ μ)) (𝓝[>] 0)
          (𝓝 (∫ x, ⟪isVarStochGrad A b G ℓ θ μ x, v⟫ ∂ℙ₀)) := by
    have hp : μ + δ • v ∈ U_ℳ := hmem_ball hv (by rw [abs_of_pos hδ_pos])
    have hm : μ - δ • v ∈ U_ℳ := by
      rw [sub_eq_add_neg, ← neg_smul]; exact hmem_ball hv (by rw [abs_neg, abs_of_pos hδ_pos])
    let B (x : EucV r) : ℝ := |(φ x (μ + δ • v) - φ x μ) / δ| + |(φ x (μ - δ • v) - φ x μ) / δ|
    have hB_int : Integrable B ℙ₀ :=
      (((hV_int _ hp).sub (hV_int μ hμ)).div_const δ).norm.add
        (((hV_int _ hm).sub (hV_int μ hμ)).div_const δ).norm
    have hpt (x : EucV r) := convex_diff_quotient_bounds (hφ_conv x) (hφ_grad x) hδ_pos hp hm hμ
    have hseq_meas (k : ℕ) : AEStronglyMeasurable
        (fun x ↦ (φ x (μ + (δ / (k + 1 : ℝ)) • v) - φ x μ) / (δ / (k + 1 : ℝ))) ℙ₀ := by
      have hk_le : |δ / (k + 1 : ℝ)| ≤ δ := by
        rw [abs_of_pos (div_pos hδ_pos (Nat.cast_add_one_pos k))]
        exact div_le_self hδ_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
      exact (((hV_int _ (hmem_ball hv hk_le)).sub (hV_int μ hμ)).div_const _).aestronglyMeasurable
    have hseq_lim (x : EucV r) : Tendsto
        (fun k : ℕ ↦ (φ x (μ + (δ / (k + 1 : ℝ)) • v) - φ x μ) / (δ / (k + 1 : ℝ))) atTop
        (𝓝 ⟪isVarStochGrad A b G ℓ θ μ x, v⟫) := by
      have ht0 : Tendsto (fun k : ℕ ↦ δ / (k + 1 : ℝ)) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
          Eventually.of_forall fun k ↦ div_pos hδ_pos (Nat.cast_add_one_pos k)⟩
      have hsl : Tendsto (fun t : ℝ ↦ (φ x (μ + t • v) - φ x μ) / t) (𝓝[>] 0)
          (𝓝 ⟪isVarStochGrad A b G ℓ θ μ x, v⟫) := by
        simpa [div_eq_inv_mul, sub_zero] using (hpt x).2.1.tendsto_slope_zero_right
      exact hsl.comp ht0
    have hg_meas : AEStronglyMeasurable (fun x ↦ ⟪isVarStochGrad A b G ℓ θ μ x, v⟫) ℙ₀ :=
      aestronglyMeasurable_of_tendsto_ae atTop hseq_meas (Eventually.of_forall hseq_lim)
    have habs_bound {x : EucV r} {y : ℝ}
        (h1 : -(φ x (μ - δ • v) - φ x μ) / δ ≤ y) (h2 : y ≤ (φ x (μ + δ • v) - φ x μ) / δ) :
        |y| ≤ B x := by
      rw [neg_div] at h1
      have ha1 := le_abs_self ((φ x (μ + δ • v) - φ x μ) / δ)
      have ha2 := le_abs_self ((φ x (μ - δ • v) - φ x μ) / δ)
      have hn1 := abs_nonneg ((φ x (μ + δ • v) - φ x μ) / δ)
      have hn2 := abs_nonneg ((φ x (μ - δ • v) - φ x μ) / δ)
      exact abs_le.mpr ⟨by dsimp only [B]; linarith, by dsimp only [B]; linarith⟩
    have hg_int : Integrable (fun x ↦ ⟪isVarStochGrad A b G ℓ θ μ x, v⟫) ℙ₀ :=
      hB_int.mono' hg_meas (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact habs_bound (hpt x).2.2.1 (hpt x).2.2.2)
    have hdom : Tendsto (fun t : ℝ ↦ ∫ x, (φ x (μ + t • v) - φ x μ) / t ∂ℙ₀) (𝓝[>] 0)
        (𝓝 (∫ x, ⟪isVarStochGrad A b G ℓ θ μ x, v⟫ ∂ℙ₀)) := by
      refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hB_int
        (Eventually.of_forall fun x ↦ by
          simpa [div_eq_inv_mul, sub_zero] using (hpt x).2.1.tendsto_slope_zero_right)
      · filter_upwards [Ioc_mem_nhdsGT hδ_pos] with t ⟨ht0, htδ⟩
        exact (((hV_int _ (hmem_ball hv (by rw [abs_of_pos ht0]; exact htδ))).sub
          (hV_int μ hμ)).div_const t).aestronglyMeasurable
      · filter_upwards [Ioc_mem_nhdsGT hδ_pos] with t ht
        exact Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]; exact habs_bound ((hpt x).1 t ht).1 ((hpt x).1 t ht).2
    refine ⟨hg_int, hdom.congr' ?_⟩
    filter_upwards [Ioc_mem_nhdsGT hδ_pos] with t ⟨ht0, htδ⟩
    have hi := hV_int _ (hmem_ball hv (by rw [abs_of_pos ht0]; exact htδ))
    simp_rw [div_eq_inv_mul]
    rw [integral_const_mul, integral_sub hi (hV_int μ hμ)]; rfl
  let e (i : Fin m) : EucV m := EuclideanSpace.single i 1
  have he_norm (i : Fin m) : ‖e i‖ ≤ 1 := by simp [e]
  have hH_int : Integrable (isVarStochGrad A b G ℓ θ μ) ℙ₀ := by
    have hdecomp : isVarStochGrad A b G ℓ θ μ =
        fun x ↦ ∑ i : Fin m, ⟪isVarStochGrad A b G ℓ θ μ x, e i⟫ • e i := by
      ext x j; simp [e, PiLp.inner_apply, Pi.single_apply]
    rw [hdecomp]
    suffices ∀ s : Finset (Fin m),
        Integrable (fun x ↦ ∑ i ∈ s, ⟪isVarStochGrad A b G ℓ θ μ x, e i⟫ • e i) ℙ₀ from
      this Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]; exact ((hdir (he_norm i)).1.smul_const (e i)).add ih
  refine ⟨hH_int, ?_⟩
  set g : EucV m := ∫ x, isVarStochGrad A b G ℓ θ μ x ∂ℙ₀
  have hcomm_inner (w : EucV m) : ∫ x, ⟪isVarStochGrad A b G ℓ θ μ x, w⟫ ∂ℙ₀ = ⟪g, w⟫ := by
    have hc := (innerSL ℝ w).integral_comp_comm hH_int
    change ∫ x, ⟪w, isVarStochGrad A b G ℓ θ μ x⟫ ∂ℙ₀ = ⟪w, g⟫ at hc
    rw [real_inner_comm w g, ← hc]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_comm w _)
  let R (h : EucV m) : ℝ := Ψ (μ + h) - Ψ μ - ⟪g, h⟫
  have hR_subgrad {h : EucV m} (hh : μ + h ∈ U_ℳ) : 0 ≤ R h := by
    have hpt_sub (x : EucV r) : 0 ≤ φ x (μ + h) - φ x μ - ⟪isVarStochGrad A b G ℓ θ μ x, h⟫ := by
      have hd := hasDerivAt_ray_of_hasGradientAt (hφ_grad x) (v := h)
      have hub : ∀ᶠ t : ℝ in 𝓝[>] 0, (φ x (μ + t • h) - φ x μ) / t ≤ φ x (μ + h) - φ x μ := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
        have hc := (hφ_conv x).2 hμ hh (sub_nonneg.mpr ht1.le) ht0.le (by ring)
        rw [show (1 - t) • μ + t • (μ + h) = μ + t • h by simp; module] at hc
        simp only [smul_eq_mul] at hc; rw [div_le_iff₀ ht0]; linarith
      have hlim : Tendsto (fun t : ℝ ↦ (φ x (μ + t • h) - φ x μ) / t) (𝓝[>] 0)
          (𝓝 ⟪isVarStochGrad A b G ℓ θ μ x, h⟫) := by
        simpa [div_eq_inv_mul, sub_zero] using hd.tendsto_slope_zero_right
      linarith [le_of_tendsto hlim hub]
    have hi_in : Integrable (fun x ↦ ⟪isVarStochGrad A b G ℓ θ μ x, h⟫) ℙ₀ :=
      ((innerSL ℝ h).integrable_comp hH_int).congr
        (Eventually.of_forall fun x ↦ real_inner_comm _ h)
    have hsub_int : Integrable (fun x ↦ isVarLoss A b G ℓ θ (μ + h) x - isVarLoss A b G ℓ θ μ x)
        ℙ₀ := (hV_int _ hh).sub (hV_int μ hμ)
    have hle : 0 ≤ ∫ x, (φ x (μ + h) - φ x μ - ⟪isVarStochGrad A b G ℓ θ μ x, h⟫) ∂ℙ₀ :=
      integral_nonneg fun x ↦ hpt_sub x
    dsimp only [φ, R, Ψ] at hle ⊢
    rw [integral_sub hsub_int hi_in, integral_sub (hV_int _ hh) (hV_int μ hμ),
      hcomm_inner h] at hle
    simpa only [isVarObj_apply] using hle
  have hR_conv : ConvexOn ℝ {h | μ + h ∈ U_ℳ} R := by
    have hcomb {u v : EucV m} {a c : ℝ} (hac : a + c = 1) :
        a • (μ + u) + c • (μ + v) = μ + (a • u + c • v) := by
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination μ i * hac
    refine ⟨fun u hu v hv a c ha hc hac ↦ ?_, fun u hu v hv a c ha hc hac ↦ ?_⟩
    · change μ + (a • u + c • v) ∈ U_ℳ
      rw [← hcomb hac]; exact hClass.convex_domain hu hv ha hc hac
    · have hc := hΨ_conv.2 hu hv ha hc hac
      rw [hcomb hac] at hc
      simp only [R, smul_eq_mul, inner_add_right, inner_smul_right] at hc ⊢
      linarith [show a * Ψ μ + c * Ψ μ = Ψ μ by linear_combination Ψ μ * hac]
  have hR_ray {v : EucV m} (hv : ‖v‖ ≤ 1) :
      Tendsto (fun t : ℝ ↦ t⁻¹ * R (t • v)) (𝓝[>] 0) (𝓝 0) := by
    have hsub := (hdir hv).2.sub_const ⟪g, v⟫
    rw [hcomm_inner v, sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp only [R]; rw [inner_smul_right]; field_simp [ht.ne']
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · refine Asymptotics.isLittleO_iff.mpr fun c _ ↦ Eventually.of_forall fun h ↦ ?_
    rw [Subsingleton.elim h 0]; simp
  · refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    have hm_pos' : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    have hray_sum := tendsto_finsetSum Finset.univ fun (i : Fin m) _ ↦
      (hR_ray (he_norm i)).add (hR_ray (by rw [norm_neg]; exact he_norm i))
    simp only [add_zero, Finset.sum_const_zero] at hray_sum
    obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhdsWithin_nhds.mp hray_sum (c / m) (by positivity)
    let r₀ := min (δ / m) (η / (2 * m))
    filter_upwards [Metric.ball_mem_nhds (0 : EucV m) (by positivity : 0 < r₀)] with h hh
    change ‖R h‖ ≤ c * ‖h‖
    by_cases hh0 : h = 0
    · subst hh0; simp [R]
    · rw [mem_ball_zero_iff] at hh
      let L : ℝ := ∑ i : Fin m, |h i|
      have hL_pos : 0 < L := by
        obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, h i₀ ≠ 0 := by
          by_contra! hall; exact hh0 (by ext i; exact hall i)
        exact Finset.sum_pos' (fun _ _ ↦ abs_nonneg _) ⟨i₀, Finset.mem_univ i₀, abs_pos.mpr hi₀⟩
      have hL_le : L ≤ (m : ℝ) * ‖h‖ :=
        (Finset.sum_le_sum fun i _ ↦ by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h i).trans_eq (by simp)
      have hL_lt_δ : L ≤ δ := by
        have h1 := mul_lt_mul_of_pos_left (hh.trans_le (min_le_left _ _)) hm_pos'
        rw [mul_div_cancel₀ _ hm_pos'.ne'] at h1; linarith
      have hL_lt_η : L < η := by
        have h1 := mul_lt_mul_of_pos_left (hh.trans_le (min_le_right _ _)) hm_pos'
        have h2 : (m : ℝ) * (η / (2 * m)) = η / 2 := by field_simp [hm_pos'.ne']
        linarith
      let sgn (i : Fin m) : EucV m := if 0 ≤ h i then e i else -e i
      have hsgn_mem (i : Fin m) : μ + L • sgn i ∈ U_ℳ := by
        refine hmem_ball ?_ (by rw [abs_of_pos hL_pos]; exact hL_lt_δ)
        dsimp only [sgn]; split_ifs <;> simp [he_norm]
      have hh_eq : ∑ i : Fin m, (|h i| / L) • (L • sgn i) = h := by
        apply ofLp_injective 2; ext j
        simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        have hstep (i : Fin m) : |h i| / L * (L * (sgn i).ofLp j) = h i * (e i).ofLp j := by
          rw [← mul_assoc, div_mul_cancel₀ _ hL_pos.ne']
          dsimp only [sgn]; split_ifs with hhi
          · rw [abs_of_nonneg hhi]
          · rw [abs_of_neg (not_le.mp hhi)]; simp
        simp_rw [hstep]; simp [e]
      have hjensen := hR_conv.map_sum_le (t := Finset.univ) (w := fun i ↦ |h i| / L)
        (p := fun i ↦ L • sgn i) (fun _ _ ↦ div_nonneg (abs_nonneg _) hL_pos.le)
        (by rw [← Finset.sum_div, div_self hL_pos.ne']) (fun i _ ↦ hsgn_mem i)
      rw [hh_eq] at hjensen
      have hR_pos (i : Fin m) : 0 ≤ R (L • e i) ∧ 0 ≤ R (L • -e i) :=
        ⟨hR_subgrad (hmem_ball (he_norm i) (by rw [abs_of_pos hL_pos]; exact hL_lt_δ)),
         hR_subgrad (hmem_ball (by rw [norm_neg]; exact he_norm i)
           (by rw [abs_of_pos hL_pos]; exact hL_lt_δ))⟩
      have hterm_le (i : Fin m) :
          (|h i| / L) * R (L • sgn i) ≤ R (L • e i) + R (L • -e i) := by
        have hw1 : |h i| / L ≤ 1 := (div_le_one hL_pos).mpr
          (Finset.single_le_sum (fun j _ ↦ abs_nonneg (h j)) (Finset.mem_univ i))
        dsimp only [sgn]; split_ifs <;> nlinarith [(hR_pos i).1, (hR_pos i).2]
      have hR_le : R h ≤ L * ∑ i : Fin m, (L⁻¹ * R (L • e i) + L⁻¹ * R (L • -e i)) := by
        simp only [smul_eq_mul] at hjensen
        refine hjensen.trans ((Finset.sum_le_sum fun i _ ↦ hterm_le i).trans_eq ?_)
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by field_simp [hL_pos.ne']
      have hsmall := hη hL_pos (by rw [Real.dist_eq, sub_zero, abs_of_pos hL_pos]; exact hL_lt_η)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦
        add_nonneg (mul_nonneg (inv_nonneg.mpr hL_pos.le) (hR_pos i).1)
          (mul_nonneg (inv_nonneg.mpr hL_pos.le) (hR_pos i).2))] at hsmall
      have hRh_nn : 0 ≤ R h := hR_subgrad (hball <| mem_closedBall_iff_norm.mpr <| by
        rw [add_sub_cancel_left]
        exact (hh.trans_le (min_le_left _ _)).le.trans
          (div_le_self hδ_pos.le (by exact_mod_cast hm_pos)))
      rw [Real.norm_of_nonneg hRh_nn]
      exact (hR_le.trans (mul_le_mul_of_nonneg_left hsmall.le hL_pos.le)).trans
        ((mul_le_mul_of_nonneg_right hL_le (by positivity)).trans_eq (by field_simp [hm_pos'.ne']))

theorem gradient_isVarObj {U_ℳ : Set (EucV m)} {ℙ₀ : Measure (EucV r)}
    (A : Mat p s) (b : Fin p → ℝ) (G : EucV s → EucV r → EucV s) {ℓ : EucV r → EucV m → ℝ}
    (θ : EucV s) (hU_open : IsOpen U_ℳ) (hClass : AssumptionISClass U_ℳ ℓ)
    (hV_int : ∀ μ ∈ U_ℳ, Integrable (isVarLoss A b G ℓ θ μ) ℙ₀) {μ : EucV m} (hμ : μ ∈ U_ℳ) :
    gradient (isVarObj A b ℙ₀ G ℓ θ) μ = ∫ x, isVarStochGrad A b G ℓ θ μ x ∂ℙ₀ :=
  ((convexOn_and_hasGradientAt_isVarObj A b G θ hU_open hClass hV_int).2 μ hμ).2.gradient

/-- Polyhedral KKT and variational optimality conditions for the optimal IS parameter `μStar`. -/
theorem AssumptionIS.kkt_optimality_conditions {A : Mat p s} {b : Fin p → ℝ} {C : Mat q m}
    {d : Fin q → ℝ} {U_ℳ : Set (EucV m)} {ℙ₀ : Measure (EucV r)}
    {G : EucV s → EucV r → EucV s} {ℓ : EucV r → EucV m → ℝ} {θStar : EucV s} {μStar : EucV m}
    {G_M H_M : ℝ} (h : AssumptionIS A b C d U_ℳ ℙ₀ G ℓ θStar μStar G_M H_M) :
    toLin (activeMatrix C d μStar) μStar - activeRhs C d μStar = 0 ∧
      activeProjector C d μStar (gradient (isVarObj A b ℙ₀ G ℓ θStar) μStar) = 0 ∧
      ∀ μ ∈ polyhedron C d, 0 ≤ ⟪gradient (isVarObj A b ℙ₀ G ℓ θStar) μStar, μ - μStar⟫ := by
  have hmin : IsMinOn (isVarObj A b ℙ₀ G ℓ θStar) (polyhedron C d) μStar :=
    fun μ hμ ↦ if hne : μ = μStar then hne ▸ le_rfl else (h.unique_minimizer μ hμ hne).le
  rcases h.contDiffOn_two with ⟨W, hWo, hWm, hWc⟩
  have hdiff : DifferentiableAt ℝ (isVarObj A b ℙ₀ G ℓ θStar) μStar :=
    ((hWc.contDiffAt (hWo.mem_nhds hWm)).of_le
      (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero
  obtain ⟨hact, hproj⟩ := fact_optimality_conditions h.mem_polyhedron hmin.isLocalMinOn hdiff
  obtain ⟨lam, hlam_nn, hstat, hcomp⟩ :=
    exists_kkt_of_isLocalMinOn_polyhedron h.mem_polyhedron hmin.isLocalMinOn hdiff
  refine ⟨hact, hproj, fun μ hμ ↦ ?_⟩
  have hsum : ∑ j : Fin q, ((C *ᵥ μStar.ofLp) j - d j) * lam j = 0 :=
    Finset.sum_eq_zero fun j _ ↦ hcomp j
  have hinner : ⟪toLin C.transpose (toLp 2 lam), μ - μStar⟫ =
      ∑ j : Fin q, lam j * (C *ᵥ (μ - μStar).ofLp) j := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [eq_neg_of_add_eq_zero_left hstat, inner_neg_left, hinner]
  have hlin : ∑ j : Fin q, lam j * (C *ᵥ (μ - μStar).ofLp) j =
      ∑ j : Fin q, lam j * ((C *ᵥ μ.ofLp) j - d j) -
        ∑ j : Fin q, ((C *ᵥ μStar.ofLp) j - d j) * lam j := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (C *ᵥ (μ - μStar).ofLp) j = (C *ᵥ μ.ofLp) j - (C *ᵥ μStar.ofLp) j by
      simp [Matrix.mulVec_sub]]; ring
  linarith [Finset.sum_nonpos fun j (_ : j ∈ Finset.univ) ↦
    mul_nonpos_of_nonneg_of_nonpos (hlam_nn j) (sub_nonpos.mpr (mem_polyhedron_iff.mp hμ j))]

end Papers.arxiv_2504_03560
