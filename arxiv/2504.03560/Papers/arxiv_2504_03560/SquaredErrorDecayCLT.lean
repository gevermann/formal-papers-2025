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

public import Papers.arxiv_2504_03560.AlmostSureConvergence
public import Papers.arxiv_2504_03560.ActiveSetIdentification
public import Papers.arxiv_2504_03560.NoiseArrayCLT
import PaperLib.Probability.StochasticApproximation.StepSize
import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import PaperLib.Analysis.SpecificLimits.StolzCesaro

/-!
# Active-Face Projected Step and Squared-Error Decay (`arXiv:2504.03560`, Lemma D.1)

This module formalizes:
1. The exact KKT projected step identity `ndaStep_projected_step_on_active_face` along the optimal
   active face of a polyhedron; and
2. **Lemma D.1** (`lemma_assump_conv_CLT`): almost-sure $O(n^{-\gamma})$ expectation decay on
   adapted stopped active-face events, yielding
   $(\sqrt{n})^{-1} \sum_{k < n} (\|\theta_k - \theta^\star\|^2 + \|\mu_k - \mu^\star\|^2) \to 0$
   almost surely for $\gamma \in (1/2, 1)$ (bypassing the invalid harmonic-root summability claim
   $\sum 1/(\alpha_{k+1}\sqrt{k}) < \infty$ in the source proof, refuted by
   `not_summable_inv_ndaStepSize_mul_sqrt`), under standard Lean axioms.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix

namespace Papers.arxiv_2504_03560

attribute [local simp] mem_polyhedron_iff mem_activeFinset_iff mem_inactiveFinset_iff
  mem_activeNullspace_iff activeProjector_comp_self activeProjector_apply_idem
  isVarLoss_apply isVarObj_apply isVarStochGrad_apply paramISStochGrad_apply
  coupledGSeq_apply coupledHSeq_apply coupledNDATheta_zero coupledNDAMu_zero
  coupledNDATheta_succ coupledNDAMu_succ ndaStepSize_zero ndaStepSize_succ
  ndaStepClock_zero ndaStepClock_succ

local notation:1024 "EucV " n:1024 => EuclideanSpace ℝ (Fin n)
local notation:1024 "Mat " m:1024 n:1024 => Matrix (Fin m) (Fin n) ℝ

variable {p s r q m : ℕ}

/-! ### 1. Exact KKT Projected Step Identity on the Optimal Active Face -/

/-- Along coupled NDA initialized at `θ₀ ∈ polyhedron A b` and `μ₀ ∈ polyhedron C d`, every iterate
`n : ℕ` (including `n = 0`) equals `ndaStep` applied to the partial dual sum over `Finset.range n`.
-/
theorem coupledNDA_eq_ndaStep_range {Ω : Type*} {A : Mat p s} {b : Fin p → ℝ} {C : Mat q m}
    {d : Fin q → ℝ} (G : EucV s → EucV r → EucV s) (ℓ : EucV r → EucV m → ℝ) (α_seq : ℕ → ℝ)
    (X_IS X_nom : ℕ → Ω → EucV r) {θ₀ : EucV s} (hθ₀ : θ₀ ∈ polyhedron A b) {μ₀ : EucV m}
    (hμ₀ : μ₀ ∈ polyhedron C d) (n : ℕ) (ω : Ω) :
    coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ n ω =
      ndaStep (polyhedron A b) θ₀
        (∑ k ∈ Finset.range n,
          α_seq k • coupledGSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω) ∧
    coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ n ω =
      ndaStep (polyhedron C d) μ₀
        (∑ k ∈ Finset.range n,
          α_seq k • coupledHSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω) := by
  cases n with
  | zero =>
    simp [ndaStep_zero_of_mem (isClosed_polyhedron A b) (convex_polyhedron A b) hθ₀,
      ndaStep_zero_of_mem (isClosed_polyhedron C d) (convex_polyhedron C d) hμ₀]
  | succ k => exact ⟨coupledNDATheta_succ .., coupledNDAMu_succ ..⟩

/-- **Exact KKT projected step identity on the optimal active face**: if two dual-averaging states
`x₁ = ndaStep (polyhedron A b) θ₀ S₁` and `x₂ = ndaStep (polyhedron A b) θ₀ S₂` both satisfy the
active equalities and strict inactive inequalities of `θStar ∈ polyhedron A b`, then both
`x₁ - θStar` and `x₂ - θStar` lie in `activeNullspace A b θStar`, and
`x₂ - θStar = (x₁ - θStar) - activeProjector A b θStar (S₂ - S₁) =
activeProjector A b θStar ((x₁ - θStar) - (S₂ - S₁))`. -/
theorem ndaStep_projected_step_on_active_face {A : Mat p s} {b : Fin p → ℝ}
    {θ₀ θStar S₁ S₂ : EucV s} (hθ₀ : θ₀ ∈ polyhedron A b) (hθStar : θStar ∈ polyhedron A b)
    (hact₁ : ∀ j ∈ activeFinset A b θStar,
      (A *ᵥ (ndaStep (polyhedron A b) θ₀ S₁).ofLp) j = b j)
    (hinact₁ : ∀ j ∈ inactiveFinset A b θStar,
      (A *ᵥ (ndaStep (polyhedron A b) θ₀ S₁).ofLp) j < b j)
    (hact₂ : ∀ j ∈ activeFinset A b θStar,
      (A *ᵥ (ndaStep (polyhedron A b) θ₀ S₂).ofLp) j = b j)
    (hinact₂ : ∀ j ∈ inactiveFinset A b θStar,
      (A *ᵥ (ndaStep (polyhedron A b) θ₀ S₂).ofLp) j < b j) :
    let x₁ := ndaStep (polyhedron A b) θ₀ S₁
    let x₂ := ndaStep (polyhedron A b) θ₀ S₂
    x₁ - θStar ∈ activeNullspace A b θStar ∧
      x₂ - θStar ∈ activeNullspace A b θStar ∧
      x₂ - θStar = (x₁ - θStar) - activeProjector A b θStar (S₂ - S₁) ∧
      x₂ - θStar = activeProjector A b θStar ((x₁ - θStar) - (S₂ - S₁)) := by
  dsimp only
  set x₁ := ndaStep (polyhedron A b) θ₀ S₁
  set x₂ := ndaStep (polyhedron A b) θ₀ S₂
  set P := activeProjector A b θStar
  have hmem_null {x : EucV s} (hact : ∀ j ∈ activeFinset A b θStar, (A *ᵥ x.ofLp) j = b j) :
      x - θStar ∈ activeNullspace A b θStar :=
    mem_activeNullspace_iff.mpr fun j hj ↦ by
      rw [WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply, hact j hj,
        mem_activeFinset_iff.mp hj, sub_self]
  have hn₁ : x₁ - θStar ∈ activeNullspace A b θStar := hmem_null hact₁
  have hn₂ : x₂ - θStar ∈ activeNullspace A b θStar := hmem_null hact₂
  have hP_self {u : EucV s} (hu : u ∈ activeNullspace A b θStar) : P u = u := by
    dsimp only [P]
    rw [activeProjector_eq_starProjection]
    exact Submodule.starProjection_eq_self_iff.mpr hu
  have hkkt_proj {S : EucV s}
      (hinact : ∀ j ∈ inactiveFinset A b θStar,
        (A *ᵥ (ndaStep (polyhedron A b) θ₀ S).ofLp) j < b j) :
      P (S + (ndaStep (polyhedron A b) θ₀ S - θ₀)) = 0 := by
    obtain ⟨lam, _, hstat, hcomp⟩ := exists_kkt_ndaStep_polyhedron ⟨θ₀, hθ₀⟩ θ₀ S
    have hP_at : P (A.transpose.toEuclideanLin (WithLp.toLp 2 lam)) = 0 := by
      dsimp only [P]
      rw [activeProjector_eq_starProjection]
      change (activeNullspace A b θStar).starProjection _ = 0
      rw [Submodule.starProjection_apply_eq_zero_iff]
      refine (Submodule.mem_orthogonal (activeNullspace A b θStar) _).mpr fun v hv ↦ ?_
      have hadj : A.transpose.toEuclideanLin = A.toEuclideanLin.adjoint := by
        simpa using Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
      rw [hadj, LinearMap.adjoint_inner_right]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : j ∈ activeFinset A b θStar
      · simp [mem_activeNullspace_iff.mp hv j hj]
      · have hlt : (A *ᵥ θStar.ofLp) j < b j :=
          lt_of_le_of_ne (mem_polyhedron_iff.mp hθStar j) (mt mem_activeFinset_iff.mpr hj)
        have hlam0 : lam j = 0 :=
          (mul_eq_zero.mp (hcomp j)).resolve_left
            (sub_ne_zero.mpr (hinact j (mem_inactiveFinset_iff.mpr hlt)).ne)
        simp [hlam0]
    have h0 := congr_arg P hstat
    rw [map_add, map_zero, hP_at, add_zero] at h0
    exact h0
  have hp₁ := hkkt_proj hinact₁
  have hp₂ := hkkt_proj hinact₂
  have hdiff : P (S₂ - S₁) + (x₂ - θStar) - (x₁ - θStar) = 0 := by
    have hsub : P ((S₂ + (x₂ - θ₀)) - (S₁ + (x₁ - θ₀))) = 0 := by
      rw [map_sub, hp₂, hp₁, sub_self]
    have hrew : (S₂ + (x₂ - θ₀)) - (S₁ + (x₁ - θ₀)) =
        (S₂ - S₁) + (x₂ - θStar) - (x₁ - θStar) := by abel
    rw [hrew, map_sub, map_add, hP_self hn₁, hP_self hn₂] at hsub
    exact hsub
  have hstep : x₂ - θStar = (x₁ - θStar) - P (S₂ - S₁) :=
    eq_sub_of_add_eq' (eq_of_sub_eq_zero hdiff)
  exact ⟨hn₁, hn₂, hstep, by rw [map_sub, hP_self hn₁, ← hstep]⟩

/-! ### 2. Lemma D.1: Squared-Error Kronecker Decay for Asymptotic Normality -/

/-- **Lemma D.1 (`arXiv:2504.03560`)**: under `AssumptionSO`, `IsParametricISFamily`,
`AssumptionIS`, `AssumptionRegI`, `AssumptionRegII`, `AssumptionRegIII`, and `IsAdaptiveISSampling`
with polynomial step sizes `α_n = α / n^γ` (`α > 0`, `1 / 2 < γ < 1`), the weighted squared iterate
errors `(√(k + 1))⁻¹ * (‖θ_k - θ*‖² + ‖μ_k - μ*‖²)` are almost surely summable, and
`(√n)⁻¹ * ∑_{k < n} (‖θ_k - θ*‖² + ‖μ_k - μ*‖²) → 0` almost surely as `n → ∞`. -/
theorem lemma_assump_conv_CLT {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Mat p s} {b : Fin p → ℝ} {C : Mat q m} {d : Fin q → ℝ} {U_ℳ : Set (EucV m)}
    {ℙ₀ : Measure (EucV r)} [IsProbabilityMeasure ℙ₀] {ℙ_IS : EucV m → Measure (EucV r)}
    {f : EucV s → ℝ} {G : EucV s → EucV r → EucV s} {ℓ : EucV r → EucV m → ℝ}
    {θStar : EucV s} {μStar : EucV m} {G_M H_M α γ : ℝ}
    (hα : 0 < α) (hγ₁ : 1 / 2 < γ) (hγ₂ : γ < 1)
    {θ₀ : EucV s} (hθ₀ : θ₀ ∈ polyhedron A b) {μ₀ : EucV m} (hμ₀ : μ₀ ∈ polyhedron C d)
    {X_IS X_nom : ℕ → Ω → EucV r}
    (hSO : AssumptionSO A b f θStar)
    (hF : IsParametricISFamily (polyhedron C d) ℙ₀ ℙ_IS ℓ)
    (hIS : AssumptionIS A b C d U_ℳ ℙ₀ G ℓ θStar μStar G_M H_M)
    (hRegI : AssumptionRegI A b C d ℙ₀ f G ℓ θStar μStar)
    (hRegII : AssumptionRegII A b C d ℙ₀ f G ℓ θStar μStar)
    (hRegIII : AssumptionRegIII A b C d ℙ₀ f G ℓ θStar μStar)
    (hG_meas : Measurable (Function.uncurry G)) (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hmean : ∀ θ ∈ polyhedron A b, ∫ x, G θ x ∂ℙ₀ = gradient f θ)
    (hAdapt : IsAdaptiveISSampling ℱ P ℙ₀ ℙ_IS
      (coupledNDAMu A b C d G ℓ (fun k ↦ ndaStepSize α γ (k + 1)) X_IS X_nom θ₀ μ₀)
      X_IS X_nom) :
    let α_seq := fun k ↦ ndaStepSize α γ (k + 1)
    let θ_seq := coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
    let μ_seq := coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
    (∀ᵐ ω ∂P, Summable fun k : ℕ ↦
      (√((k : ℝ) + 1))⁻¹ * (‖θ_seq k ω - θStar‖ ^ 2 + ‖μ_seq k ω - μStar‖ ^ 2)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹ *
      ∑ k ∈ Finset.range n, (‖θ_seq k ω - θStar‖ ^ 2 + ‖μ_seq k ω - μStar‖ ^ 2))
      atTop (𝓝 0)) := by
  dsimp only
  let α_seq : ℕ → ℝ := fun k ↦ ndaStepSize α γ (k + 1)
  set θ_seq := coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
  set μ_seq := coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
  set G_seq := coupledGSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
  set H_seq := coupledHSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
  obtain ⟨c_θ, ε_θ, hc_θ, hε_θ, htaylor_θ⟩ := hRegIII.taylor_theta
  obtain ⟨c_μ, ε_μ, hc_μ, hε_μ, htaylor_μ⟩ := hRegIII.taylor_mu
  obtain ⟨ρ, hρ, hcoerc_θ, hcoerc_μ⟩ := hRegIII.restricted_strong_convex
  obtain ⟨c₃, hlip_θ⟩ := hRegI.var_grad_theta_lip
  let c₃' : ℝ := max c₃ 1
  have hc₃'_pos : 0 < c₃' := lt_of_lt_of_le zero_lt_one (le_max_right c₃ 1)
  have hsum_c_pos : 0 < c_θ + c_μ + c₃' := by positivity
  let r₀ : ℝ := min (min ε_θ ε_μ) (ρ / (4 * (c_θ + c_μ + c₃')))
  have hr₀_pos : 0 < r₀ := lt_min (lt_min hε_θ hε_μ) (div_pos hρ (by positivity))
  have hr₀_εθ : r₀ ≤ ε_θ := (min_le_left _ _).trans (min_le_left _ _)
  have hr₀_εμ : r₀ ≤ ε_μ := (min_le_left _ _).trans (min_le_right _ _)
  have hr₀_prod : (c_θ + c_μ + c₃') * r₀ ≤ ρ / 4 := by
    have hle : r₀ ≤ ρ / (4 * (c_θ + c_μ + c₃')) := min_le_right _ _
    exact (mul_le_mul_of_nonneg_left hle hsum_c_pos.le).trans_eq
      (by field_simp [hsum_c_pos.ne'])
  have hcθ_r₀ : c_θ * r₀ ≤ ρ / 4 := by nlinarith [hr₀_pos, hc_μ, hc₃'_pos]
  have hcμ_r₀ : c_μ * r₀ ≤ ρ / 4 := by nlinarith [hr₀_pos, hc_θ, hc₃'_pos]
  have hc₃_r₀ : c₃' * r₀ ≤ ρ / 4 := by nlinarith [hr₀_pos, hc_θ, hc_μ]
  have hθ_mem (k : ℕ) := coupledNDATheta_mem A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ hθ₀ k
  have hμ_mem (k : ℕ) := coupledNDAMu_mem A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ hμ₀ k
  have hsm (k : ℕ) := stronglyMeasurable_coupledNDA ℱ A b C d hIS.isOpen_domain
    hIS.polyhedron_subset_domain hG_meas hℓ_meas hIS.isClass.differentiableAt α_seq
    hAdapt.stronglyMeasurable_X_IS hAdapt.stronglyMeasurable_X_nom θ₀ hμ₀ k
  have hkkt_θ := hSO.fact_optimality_conditions.2
  have hkkt_μ := hIS.kkt_optimality_conditions.2.1
  let Good (j : ℕ) : Set Ω :=
    {ω | (∀ i ∈ activeFinset A b θStar, (A *ᵥ (θ_seq j ω).ofLp) i = b i) ∧
      (∀ i ∈ inactiveFinset A b θStar, (A *ᵥ (θ_seq j ω).ofLp) i < b i) ∧
      (∀ i ∈ activeFinset C d μStar, (C *ᵥ (μ_seq j ω).ofLp) i = d i) ∧
      (∀ i ∈ inactiveFinset C d μStar, (C *ᵥ (μ_seq j ω).ofLp) i < d i) ∧
      ‖θ_seq j ω - θStar‖ ≤ r₀ ∧ ‖μ_seq j ω - μStar‖ ≤ r₀}
  have hGood_meas (j : ℕ) : MeasurableSet[ℱ j] (Good j) := by
    let goodSet : Set (EucV s × EucV m) :=
      (⋂ i ∈ activeFinset A b θStar, {z | (A *ᵥ z.1.ofLp) i = b i}) ∩
      ((⋂ i ∈ inactiveFinset A b θStar, {z | (A *ᵥ z.1.ofLp) i < b i}) ∩
      ((⋂ i ∈ activeFinset C d μStar, {z | (C *ᵥ z.2.ofLp) i = d i}) ∩
      ((⋂ i ∈ inactiveFinset C d μStar, {z | (C *ᵥ z.2.ofLp) i < d i}) ∩
      ({z | ‖z.1 - θStar‖ ≤ r₀} ∩ {z | ‖z.2 - μStar‖ ≤ r₀}))))
    have hcA (i : Fin p) : Continuous fun z : EucV s × EucV m ↦ (A *ᵥ z.1.ofLp) i := by
      simp only [Matrix.mulVec, dotProduct]; fun_prop
    have hcC (i : Fin q) : Continuous fun z : EucV s × EucV m ↦ (C *ᵥ z.2.ofLp) i := by
      simp only [Matrix.mulVec, dotProduct]; fun_prop
    have hgm : MeasurableSet goodSet :=
      (Finset.measurableSet_biInter _ fun i _ ↦
        (isClosed_eq (hcA i) continuous_const).measurableSet).inter
      ((Finset.measurableSet_biInter _ fun i _ ↦
        (isOpen_lt (hcA i) continuous_const).measurableSet).inter
      ((Finset.measurableSet_biInter _ fun i _ ↦
        (isClosed_eq (hcC i) continuous_const).measurableSet).inter
      ((Finset.measurableSet_biInter _ fun i _ ↦
        (isOpen_lt (hcC i) continuous_const).measurableSet).inter
      ((isClosed_le (continuous_fst.sub continuous_const).norm continuous_const).measurableSet.inter
        (isClosed_le (continuous_snd.sub continuous_const).norm continuous_const).measurableSet))))
    have heq : Good j = (fun ω ↦ (θ_seq j ω, μ_seq j ω)) ⁻¹' goodSet := by
      ext ω
      simp only [Good, goodSet, Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_ofPred_eq]
    rw [heq]
    exact ((hsm j).1.prodMk (hsm j).2.1).measurable hgm
  have hdrift {j : ℕ} {ω : Ω} (h : ω ∈ Good j) :
      let u := θ_seq j ω - θStar
      let w := μ_seq j ω - μStar
      (ρ / 2) * (‖u‖ ^ 2 + ‖w‖ ^ 2) ≤
        ⟪gradient f (θ_seq j ω), u⟫ +
          ⟪gradient (isVarObj A b ℙ₀ G ℓ (θ_seq j ω)) (μ_seq j ω), w⟫ := by
    obtain ⟨hθ_a, hθ_i, hμ_a, _, hu_r, hw_r⟩ := h
    intro u w
    have hu_null : u ∈ activeNullspace A b θStar :=
      mem_activeNullspace_iff.mpr fun i hi ↦ by
        simp [u, Matrix.mulVec_sub, hθ_a i hi, mem_activeFinset_iff.mp hi]
    have hw_null : w ∈ activeNullspace C d μStar :=
      mem_activeNullspace_iff.mpr fun i hi ↦ by
        simp [w, Matrix.mulVec_sub, hμ_a i hi, mem_activeFinset_iff.mp hi]
    have hu_g0 : ⟪gradient f θStar, u⟫ = 0 := by
      have hp : activeProjector A b θStar u = u := by
        rw [activeProjector_eq_starProjection]
        exact Submodule.starProjection_eq_self_iff.mpr hu_null
      rw [← hp, ← isSymmetric_activeProjector A b θStar, hkkt_θ, inner_zero_left]
    have hw_v0 : ⟪gradient (isVarObj A b ℙ₀ G ℓ θStar) μStar, w⟫ = 0 := by
      have hp : activeProjector C d μStar w = w := by
        rw [activeProjector_eq_starProjection]
        exact Submodule.starProjection_eq_self_iff.mpr hw_null
      rw [← hp, ← isSymmetric_activeProjector C d μStar, hkkt_μ, inner_zero_left]
    set rem_θ := gradient f (θ_seq j ω) - gradient f θStar - hessianLin f θStar u
    have hrem_θ : ‖rem_θ‖ ≤ c_θ * ‖u‖ ^ 2 :=
      htaylor_θ (θ_seq j ω) (hθ_mem j ω) (hu_r.trans hr₀_εθ)
    have h_in_θ : (3 * ρ / 4) * ‖u‖ ^ 2 ≤ ⟪gradient f (θ_seq j ω), u⟫ := by
      have hsplit : gradient f (θ_seq j ω) =
          gradient f θStar + hessianLin f θStar u + rem_θ := by dsimp only [rem_θ]; abel
      rw [hsplit, inner_add_left, inner_add_left, hu_g0, zero_add,
        real_inner_comm u (hessianLin f θStar u), real_inner_comm u rem_θ]
      have hcs : -⟪u, rem_θ⟫ ≤ (ρ / 4) * ‖u‖ ^ 2 := by
        calc -⟪u, rem_θ⟫ ≤ ‖u‖ * ‖rem_θ‖ := neg_le_iff_add_nonneg.mpr <| by
              linarith [abs_real_inner_le_norm u rem_θ, neg_abs_le ⟪u, rem_θ⟫]
          _ ≤ ‖u‖ * (c_θ * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left hrem_θ (norm_nonneg u)
          _ = (c_θ * ‖u‖) * ‖u‖ ^ 2 := by ring
          _ ≤ (ρ / 4) * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right
              ((mul_le_mul_of_nonneg_left hu_r hc_θ.le).trans hcθ_r₀) (sq_nonneg _)
      linarith [hcoerc_θ u hu_null]
    set rem_μ := gradient (isVarObj A b ℙ₀ G ℓ θStar) (μ_seq j ω) -
      gradient (isVarObj A b ℙ₀ G ℓ θStar) μStar -
      hessianLin (isVarObj A b ℙ₀ G ℓ θStar) μStar w
    set diff_θ := gradient (isVarObj A b ℙ₀ G ℓ (θ_seq j ω)) (μ_seq j ω) -
      gradient (isVarObj A b ℙ₀ G ℓ θStar) (μ_seq j ω)
    have hrem_μ : ‖rem_μ‖ ≤ c_μ * ‖w‖ ^ 2 :=
      htaylor_μ (μ_seq j ω) (hμ_mem j ω) (hw_r.trans hr₀_εμ)
    have hdiff_θ : ‖diff_θ‖ ≤ c₃' * ‖u‖ ^ 2 :=
      (hlip_θ (μ_seq j ω) (hμ_mem j ω) (θ_seq j ω) (hθ_mem j ω) hθ_a hθ_i).trans
        (mul_le_mul_of_nonneg_right (le_max_left c₃ 1) (sq_nonneg _))
    have h_in_μ : (3 * ρ / 4) * ‖w‖ ^ 2 - (ρ / 4) * ‖u‖ ^ 2 ≤
        ⟪gradient (isVarObj A b ℙ₀ G ℓ (θ_seq j ω)) (μ_seq j ω), w⟫ := by
      have hsplit : gradient (isVarObj A b ℙ₀ G ℓ (θ_seq j ω)) (μ_seq j ω) =
          gradient (isVarObj A b ℙ₀ G ℓ θStar) μStar +
            hessianLin (isVarObj A b ℙ₀ G ℓ θStar) μStar w + rem_μ + diff_θ := by
        dsimp only [rem_μ, diff_θ]; abel
      rw [hsplit, inner_add_left, inner_add_left, inner_add_left, hw_v0, zero_add,
        real_inner_comm w (hessianLin (isVarObj A b ℙ₀ G ℓ θStar) μStar w),
        real_inner_comm w rem_μ]
      have hcs₁ : -⟪w, rem_μ⟫ ≤ (ρ / 4) * ‖w‖ ^ 2 := by
        calc -⟪w, rem_μ⟫ ≤ ‖w‖ * ‖rem_μ‖ := neg_le_iff_add_nonneg.mpr <| by
              linarith [abs_real_inner_le_norm w rem_μ, neg_abs_le ⟪w, rem_μ⟫]
          _ ≤ ‖w‖ * (c_μ * ‖w‖ ^ 2) := mul_le_mul_of_nonneg_left hrem_μ (norm_nonneg w)
          _ = (c_μ * ‖w‖) * ‖w‖ ^ 2 := by ring
          _ ≤ (ρ / 4) * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right
              ((mul_le_mul_of_nonneg_left hw_r hc_μ.le).trans hcμ_r₀) (sq_nonneg _)
      have hcs₂ : -⟪diff_θ, w⟫ ≤ (ρ / 4) * ‖u‖ ^ 2 := by
        calc -⟪diff_θ, w⟫ ≤ ‖diff_θ‖ * ‖w‖ := neg_le_iff_add_nonneg.mpr <| by
              linarith [abs_real_inner_le_norm diff_θ w, neg_abs_le ⟪diff_θ, w⟫]
          _ ≤ (c₃' * ‖u‖ ^ 2) * r₀ :=
              mul_le_mul hdiff_θ hw_r (norm_nonneg w) (by positivity)
          _ = (c₃' * r₀) * ‖u‖ ^ 2 := by ring
          _ ≤ (ρ / 4) * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hc₃_r₀ (sq_nonneg _)
      linarith [hcoerc_μ w hw_null]
    nlinarith [sq_nonneg ‖w‖]
  have hstop_sum (K : ℕ) : ∀ᵐ ω ∂P, (∀ j ≥ K, ω ∈ Good j) →
      Summable fun k : ℕ ↦
        (√((k : ℝ) + 1))⁻¹ * (‖θ_seq k ω - θStar‖ ^ 2 + ‖μ_seq k ω - μStar‖ ^ 2) := by
    let S_ev (k : ℕ) : Set Ω := if K ≤ k then ⋂ j ∈ Finset.Icc K k, Good j else ∅
    have hS_meas (k : ℕ) : MeasurableSet[ℱ k] (S_ev k) := by
      by_cases hk : K ≤ k
      · simp only [S_ev, hk, ↓reduceIte]
        exact Finset.measurableSet_biInter _ fun j hj ↦
          ℱ.mono (Finset.mem_Icc.mp hj).2 _ (hGood_meas j)
      · simp [S_ev, hk]
    have hS_good {k : ℕ} {ω : Ω} (hω : ω ∈ S_ev k) : K ≤ k ∧ ω ∈ Good k := by
      by_cases hk : K ≤ k
      · simp only [S_ev, hk, ↓reduceIte, mem_iInter] at hω
        exact ⟨hk, hω k (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)⟩
      · simp [S_ev, hk] at hω
    let u_K (k : ℕ) : Ω → EucV s := (S_ev k).indicator fun ω ↦ θ_seq k ω - θStar
    let w_K (k : ℕ) : Ω → EucV m := (S_ev k).indicator fun ω ↦ μ_seq k ω - μStar
    let V_K (k : ℕ) (ω : Ω) : ℝ := ‖u_K k ω‖ ^ 2 + ‖w_K k ω‖ ^ 2
    have hu_sm (k : ℕ) : StronglyMeasurable[ℱ k] (u_K k) :=
      ((hsm k).1.sub stronglyMeasurable_const).indicator (hS_meas k)
    have hw_sm (k : ℕ) : StronglyMeasurable[ℱ k] (w_K k) :=
      ((hsm k).2.1.sub stronglyMeasurable_const).indicator (hS_meas k)
    have hu_bd (k : ℕ) (ω : Ω) : ‖u_K k ω‖ ≤ r₀ := by
      by_cases hω : ω ∈ S_ev k
      · simp only [u_K, indicator_of_mem hω]
        exact (hS_good hω).2.2.2.2.2.1
      · simp [u_K, indicator_of_notMem hω, hr₀_pos.le]
    have hw_bd (k : ℕ) (ω : Ω) : ‖w_K k ω‖ ≤ r₀ := by
      by_cases hω : ω ∈ S_ev k
      · simp only [w_K, indicator_of_mem hω]
        exact (hS_good hω).2.2.2.2.2.2
      · simp [w_K, indicator_of_notMem hω, hr₀_pos.le]
    have hV_int (k : ℕ) : Integrable (V_K k) P := by
      have hV_sm : StronglyMeasurable (V_K k) :=
        (((hu_sm k).mono (ℱ.le k)).norm.pow 2).add (((hw_sm k).mono (ℱ.le k)).norm.pow 2)
      refine (integrable_const (2 * r₀ ^ 2)).mono' hV_sm.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      have h1 : ‖u_K k ω‖ ^ 2 ≤ r₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hu_bd k ω) 2
      have h2 : ‖w_K k ω‖ ^ 2 ≤ r₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hw_bd k ω) 2
      change ‖u_K k ω‖ ^ 2 + ‖w_K k ω‖ ^ 2 ≤ 2 * r₀ ^ 2; linarith
    have hpt (k : ℕ) (hk : K ≤ k) (ω : Ω) :
        V_K (k + 1) ω ≤ V_K k ω - 2 * α_seq k *
          (⟪G_seq k ω, u_K k ω⟫ + ⟪H_seq k ω, w_K k ω⟫) +
          α_seq k ^ 2 * (‖G_seq k ω‖ ^ 2 + ‖H_seq k ω‖ ^ 2) := by
      have ha_nn : 0 ≤ α_seq k := ndaStepSize_nonneg hα.le γ (k + 1)
      have hexp : ‖u_K k ω - α_seq k • G_seq k ω‖ ^ 2 +
            ‖w_K k ω - α_seq k • H_seq k ω‖ ^ 2 =
          V_K k ω - 2 * α_seq k * (⟪G_seq k ω, u_K k ω⟫ + ⟪H_seq k ω, w_K k ω⟫) +
            α_seq k ^ 2 * (‖G_seq k ω‖ ^ 2 + ‖H_seq k ω‖ ^ 2) := by
        rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, real_inner_smul_right,
          norm_smul, norm_smul, Real.norm_of_nonneg ha_nn,
          real_inner_comm (u_K k ω), real_inner_comm (w_K k ω)]
        dsimp only [V_K]; ring
      rw [← hexp]
      by_cases h1 : ω ∈ S_ev (k + 1)
      · have h0 : ω ∈ S_ev k := by
          simp only [S_ev, hk, hk.trans (Nat.le_succ k), ↓reduceIte, mem_iInter] at h1 ⊢
          exact fun j hj ↦ h1 j (Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ k)⟩)
        have hgk := (hS_good h0).2
        have hgk1 := (hS_good h1).2
        have hr0 := coupledNDA_eq_ndaStep_range (A := A) (b := b) (C := C) (d := d)
          G ℓ α_seq X_IS X_nom hθ₀ hμ₀ k ω
        have hr1 := coupledNDA_eq_ndaStep_range (A := A) (b := b) (C := C) (d := d)
          G ℓ α_seq X_IS X_nom hθ₀ hμ₀ (k + 1) ω
        have hθ_r0 : θ_seq k ω = ndaStep (polyhedron A b) θ₀
            (∑ j ∈ Finset.range k, α_seq j • G_seq j ω) := hr0.1
        have hθ_r1 : θ_seq (k + 1) ω = ndaStep (polyhedron A b) θ₀
            (∑ j ∈ Finset.range (k + 1), α_seq j • G_seq j ω) := hr1.1
        have hμ_r0 : μ_seq k ω = ndaStep (polyhedron C d) μ₀
            (∑ j ∈ Finset.range k, α_seq j • H_seq j ω) := hr0.2
        have hμ_r1 : μ_seq (k + 1) ω = ndaStep (polyhedron C d) μ₀
            (∑ j ∈ Finset.range (k + 1), α_seq j • H_seq j ω) := hr1.2
        have hstep_θ := (ndaStep_projected_step_on_active_face hθ₀ hSO.mem_polyhedron
          (by rw [← hθ_r0]; exact hgk.1)
          (by rw [← hθ_r0]; exact hgk.2.1)
          (by rw [← hθ_r1]; exact hgk1.1)
          (by rw [← hθ_r1]; exact hgk1.2.1)).2.2.2
        have hstep_μ := (ndaStep_projected_step_on_active_face hμ₀ hIS.mem_polyhedron
          (by rw [← hμ_r0]; exact hgk.2.2.1)
          (by rw [← hμ_r0]; exact hgk.2.2.2.1)
          (by rw [← hμ_r1]; exact hgk1.2.2.1)
          (by rw [← hμ_r1]; exact hgk1.2.2.2.1)).2.2.2
        rw [← hθ_r0, ← hθ_r1, Finset.sum_range_succ, add_sub_cancel_left] at hstep_θ
        rw [← hμ_r0, ← hμ_r1, Finset.sum_range_succ, add_sub_cancel_left] at hstep_μ
        dsimp only [V_K, u_K, w_K]
        rw [indicator_of_mem h1, indicator_of_mem h1, indicator_of_mem h0, indicator_of_mem h0,
          hstep_θ, hstep_μ]
        exact add_le_add
          (pow_le_pow_left₀ (norm_nonneg _) (norm_activeProjector_apply_le A b θStar _) 2)
          (pow_le_pow_left₀ (norm_nonneg _) (norm_activeProjector_apply_le C d μStar _) 2)
      · dsimp only [V_K, u_K, w_K]
        rw [indicator_of_notMem h1, indicator_of_notMem h1]
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        positivity
    let e (k : ℕ) : ℝ := ∫ ω, V_K k ω ∂P
    have he_nn (k : ℕ) : 0 ≤ e k :=
      integral_nonneg fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
    have he_rec (k : ℕ) (hk : K ≤ k) :
        e (k + 1) ≤ (1 - ρ * ProbabilityTheory.polyStepSize α 1 γ k) * e k +
          (G_M ^ 2 + H_M ^ 2) * ProbabilityTheory.polyStepSize α 1 γ k ^ 2 := by
      have hcG := condExp_coupledGSeq hF hIS hG_meas hℓ_meas hmean hθ₀ hμ₀ hAdapt k
      have hcG2 := condExp_norm_coupledGSeq_sq_le hF hIS hG_meas hℓ_meas hmean hθ₀ hμ₀ hAdapt k
      have hcH := condExp_coupledHSeq hF hIS hG_meas hℓ_meas hθ₀ hμ₀ hAdapt k
      have hcH2 := condExp_norm_coupledHSeq_sq_le hF hIS hG_meas hℓ_meas hθ₀ hμ₀ hAdapt k
      have hGu_int : Integrable (fun ω ↦ ⟪G_seq k ω, u_K k ω⟫) P := by
        refine (hcG.1.norm.const_mul r₀).mono'
          (((hsm k).2.2.1.mono (ℱ.le (k + 1))).inner
            ((hu_sm k).mono (ℱ.le k))).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
        change ‖⟪G_seq k ω, u_K k ω⟫‖ ≤ r₀ * ‖G_seq k ω‖
        exact (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_left (hu_bd k ω) (norm_nonneg _)).trans_eq (mul_comm _ _))
      have hHw_int : Integrable (fun ω ↦ ⟪H_seq k ω, w_K k ω⟫) P := by
        refine (hcH.1.norm.const_mul r₀).mono'
          (((hsm k).2.2.2.mono (ℱ.le (k + 1))).inner
            ((hw_sm k).mono (ℱ.le k))).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
        change ‖⟪H_seq k ω, w_K k ω⟫‖ ≤ r₀ * ‖H_seq k ω‖
        exact (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_left (hw_bd k ω) (norm_nonneg _)).trans_eq (mul_comm _ _))
      have hgf_int : Integrable (fun ω ↦ ⟪gradient f (θ_seq k ω), u_K k ω⟫) P := by
        have hbil := condExp_bilin_of_stronglyMeasurable_right (innerSL ℝ) (μ := P) (m := ℱ k)
          (hu_sm k) hGu_int hcG.1
        have hae : P[fun ω ↦ ⟪G_seq k ω, u_K k ω⟫ | ℱ k] =ᵐ[P]
            fun ω ↦ ⟪gradient f (θ_seq k ω), u_K k ω⟫ := by
          filter_upwards [hbil, hcG.2] with ω hb hg
          change P[fun ω' ↦ ⟪G_seq k ω', u_K k ω'⟫ | ℱ k] ω = ⟪P[G_seq k | ℱ k] ω, u_K k ω⟫ at hb
          rw [hb, hg]
        exact integrable_condExp.congr hae
      have hgv_int : Integrable
          (fun ω ↦ ⟪gradient (isVarObj A b ℙ₀ G ℓ (θ_seq k ω)) (μ_seq k ω), w_K k ω⟫) P := by
        have hbil := condExp_bilin_of_stronglyMeasurable_right (innerSL ℝ) (μ := P) (m := ℱ k)
          (hw_sm k) hHw_int hcH.1
        have hae : P[fun ω ↦ ⟪H_seq k ω, w_K k ω⟫ | ℱ k] =ᵐ[P]
            fun ω ↦ ⟪gradient (isVarObj A b ℙ₀ G ℓ (θ_seq k ω)) (μ_seq k ω), w_K k ω⟫ := by
          filter_upwards [hbil, hcH.2.2] with ω hb hg
          change P[fun ω' ↦ ⟪H_seq k ω', w_K k ω'⟫ | ℱ k] ω = ⟪P[H_seq k | ℱ k] ω, w_K k ω⟫ at hb
          rw [hb, hg]
        exact integrable_condExp.congr hae
      have hGu_eq : ∫ ω, ⟪G_seq k ω, u_K k ω⟫ ∂P =
          ∫ ω, ⟪gradient f (θ_seq k ω), u_K k ω⟫ ∂P := by
        rw [← integral_condExp (ℱ.le k)]
        refine integral_congr_ae ?_
        filter_upwards [condExp_bilin_of_stronglyMeasurable_right (innerSL ℝ) (μ := P) (m := ℱ k)
          (hu_sm k) hGu_int hcG.1, hcG.2] with ω hb hg
        change P[fun ω' ↦ ⟪G_seq k ω', u_K k ω'⟫ | ℱ k] ω = ⟪P[G_seq k | ℱ k] ω, u_K k ω⟫ at hb
        rw [hb, hg]
      have hHw_eq : ∫ ω, ⟪H_seq k ω, w_K k ω⟫ ∂P =
          ∫ ω, ⟪gradient (isVarObj A b ℙ₀ G ℓ (θ_seq k ω)) (μ_seq k ω), w_K k ω⟫ ∂P := by
        rw [← integral_condExp (ℱ.le k)]
        refine integral_congr_ae ?_
        filter_upwards [condExp_bilin_of_stronglyMeasurable_right (innerSL ℝ) (μ := P) (m := ℱ k)
          (hw_sm k) hHw_int hcH.1, hcH.2.2] with ω hb hg
        change P[fun ω' ↦ ⟪H_seq k ω', w_K k ω'⟫ | ℱ k] ω = ⟪P[H_seq k | ℱ k] ω, w_K k ω⟫ at hb
        rw [hb, hg]
      have h_drift_int : (ρ / 2) * e k ≤
          ∫ ω, ⟪gradient f (θ_seq k ω), u_K k ω⟫ ∂P +
            ∫ ω, ⟪gradient (isVarObj A b ℙ₀ G ℓ (θ_seq k ω)) (μ_seq k ω), w_K k ω⟫ ∂P := by
        rw [← integral_const_mul, ← integral_add hgf_int hgv_int]
        refine integral_mono ((hV_int k).const_mul _) (hgf_int.add hgv_int) fun ω ↦ ?_
        dsimp only [Pi.add_apply]
        by_cases hω : ω ∈ S_ev k
        · dsimp only [V_K, u_K, w_K]
          rw [indicator_of_mem hω, indicator_of_mem hω]
          exact hdrift (hS_good hω).2
        · dsimp only [V_K, u_K, w_K]
          rw [indicator_of_notMem hω, indicator_of_notMem hω]; simp
      have hG2_le : ∫ ω, ‖G_seq k ω‖ ^ 2 ∂P ≤ G_M ^ 2 := by
        rw [← integral_condExp (ℱ.le k)]
        refine (integral_mono_ae integrable_condExp (integrable_const _) hcG2.2).trans ?_
        simp
      have hH2_le : ∫ ω, ‖H_seq k ω‖ ^ 2 ∂P ≤ H_M ^ 2 := by
        rw [← integral_condExp (ℱ.le k)]
        refine (integral_mono_ae integrable_condExp (integrable_const _) hcH2.2).trans ?_
        simp
      have hint_d : Integrable (fun ω ↦ 2 * α_seq k * (⟪G_seq k ω, u_K k ω⟫ + ⟪H_seq k ω, w_K k ω⟫))
          P := (hGu_int.add hHw_int).const_mul (2 * α_seq k)
      have hint_s : Integrable (fun ω ↦ α_seq k ^ 2 * (‖G_seq k ω‖ ^ 2 + ‖H_seq k ω‖ ^ 2)) P :=
        (hcG2.1.add hcH2.1).const_mul (α_seq k ^ 2)
      have hstep_int : ∫ ω, V_K (k + 1) ω ∂P ≤
          ∫ ω, ((V_K k ω - 2 * α_seq k * (⟪G_seq k ω, u_K k ω⟫ + ⟪H_seq k ω, w_K k ω⟫)) +
            α_seq k ^ 2 * (‖G_seq k ω‖ ^ 2 + ‖H_seq k ω‖ ^ 2)) ∂P :=
        integral_mono (hV_int (k + 1)) (((hV_int k).sub hint_d).add hint_s) (hpt k hk)
      rw [integral_add (f := fun ω ↦ V_K k ω -
            2 * α_seq k * (⟪G_seq k ω, u_K k ω⟫ + ⟪H_seq k ω, w_K k ω⟫))
          (g := fun ω ↦ α_seq k ^ 2 * (‖G_seq k ω‖ ^ 2 + ‖H_seq k ω‖ ^ 2))
          ((hV_int k).sub hint_d) hint_s,
        integral_sub (f := V_K k)
          (g := fun ω ↦ 2 * α_seq k * (⟪G_seq k ω, u_K k ω⟫ + ⟪H_seq k ω, w_K k ω⟫))
          (hV_int k) hint_d] at hstep_int
      change e (k + 1) ≤ e k - ∫ ω, 2 * α_seq k * (⟪G_seq k ω, u_K k ω⟫ + ⟪H_seq k ω, w_K k ω⟫) ∂P +
        ∫ ω, α_seq k ^ 2 * (‖G_seq k ω‖ ^ 2 + ‖H_seq k ω‖ ^ 2) ∂P at hstep_int
      rw [integral_const_mul, integral_add hGu_int hHw_int, hGu_eq, hHw_eq,
        integral_const_mul, integral_add hcG2.1 hcH2.1] at hstep_int
      have ha_eq : α_seq k = ProbabilityTheory.polyStepSize α 1 γ k :=
        ndaStepSize_succ_eq_polyStepSize α γ k
      have ha_nn : 0 ≤ ProbabilityTheory.polyStepSize α 1 γ k :=
        ProbabilityTheory.polyStepSize_nonneg hα.le zero_lt_one k
      rw [ha_eq] at hstep_int
      nlinarith [sq_nonneg (ProbabilityTheory.polyStepSize α 1 γ k)]
    obtain ⟨M, hM_nn, hM_le⟩ := ProbabilityTheory.chung_rate_subharmonic_bigO he_nn hα zero_lt_one
      (by linarith) hγ₂ hρ (by positivity) he_rec
    have hsum_poly : Summable fun k : ℕ ↦
        (√((k : ℝ) + 1))⁻¹ * ProbabilityTheory.polyStepSize α 1 γ k := by
      have heq : (fun k : ℕ ↦ (√((k : ℝ) + 1))⁻¹ * ProbabilityTheory.polyStepSize α 1 γ k) =
          ProbabilityTheory.polyStepSize α 1 (γ + 1 / 2) := by
        ext k
        have hk1 : 0 < (k : ℝ) + 1 := by positivity
        rw [ProbabilityTheory.polyStepSize_apply, ProbabilityTheory.polyStepSize_apply,
          Real.sqrt_eq_rpow, Real.rpow_add hk1]
        field_simp [(Real.rpow_pos_of_pos hk1 (1 / 2)).ne',
          (Real.rpow_pos_of_pos hk1 γ).ne']
      rw [heq, ProbabilityTheory.summable_polyStepSize_iff hα zero_lt_one]
      linarith
    have hsum_int : Summable fun k : ℕ ↦ ∫ ω, (√((k : ℝ) + 1))⁻¹ * V_K k ω ∂P :=
      Summable.of_nonneg_of_le
        (fun k ↦ integral_nonneg fun _ ↦ mul_nonneg (by positivity)
          (add_nonneg (sq_nonneg _) (sq_nonneg _)))
        (fun k ↦ by
          rw [integral_const_mul]
          exact (mul_le_mul_of_nonneg_left (hM_le k) (by positivity)).trans_eq (by ring))
        (hsum_poly.mul_left M)
    have hae_V := MeasureTheory.ae_summable_of_nonneg_of_summable_integral
      (fun k ↦ (hV_int k).const_mul _)
      (fun k ↦ Eventually.of_forall fun _ ↦
        mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      hsum_int
    filter_upwards [hae_V] with ω hsum_ω hgood_all
    rw [← summable_nat_add_iff K] at hsum_ω ⊢
    refine hsum_ω.congr fun m ↦ ?_
    have hm : K ≤ m + K := Nat.le_add_left K m
    have hmem_S : ω ∈ S_ev (m + K) := by
      simp only [S_ev, hm, ↓reduceIte, mem_iInter]
      exact fun j hj ↦ hgood_all j (Finset.mem_Icc.mp hj).1
    dsimp only [V_K, u_K, w_K]
    rw [indicator_of_mem hmem_S, indicator_of_mem hmem_S]
  have has_conv := (thm_as_conv hα hγ₁ hγ₂.le hθ₀ hμ₀ hSO hF hIS hRegI hG_meas hℓ_meas
    hmean hAdapt).1
  have hident := prop_fin_time_ident hα hγ₁ hγ₂.le hθ₀ hμ₀ hSO hF hIS hRegI hRegII hG_meas
    hℓ_meas hmean hAdapt
  have hsum_ae : ∀ᵐ ω ∂P, Summable fun k : ℕ ↦
      (√((k : ℝ) + 1))⁻¹ * (‖θ_seq k ω - θStar‖ ^ 2 + ‖μ_seq k ω - μStar‖ ^ 2) := by
    filter_upwards [ae_all_iff.mpr hstop_sum, has_conv, hident] with ω hall hlim ⟨N₁, hN₁⟩
    have hθ_lim : Tendsto (fun k ↦ ‖θ_seq k ω - θStar‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp ((continuous_fst.tendsto _).comp hlim)
    have hμ_lim : Tendsto (fun k ↦ ‖μ_seq k ω - μStar‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp ((continuous_snd.tendsto _).comp hlim)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hθ_lim.eventually (ge_mem_nhds hr₀_pos))
    obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp (hμ_lim.eventually (ge_mem_nhds hr₀_pos))
    let K := max N₁ (max N₂ N₃)
    refine hall K fun j hj ↦ ?_
    obtain ⟨ha₁, hi₁, _, _, ha₂, hi₂, _, _⟩ := hN₁ j ((le_max_left _ _).trans hj)
    have hr₁ := hN₂ j (((le_max_left N₂ N₃).trans (le_max_right N₁ _)).trans hj)
    have hr₂ := hN₃ j (((le_max_right N₂ N₃).trans (le_max_right N₁ _)).trans hj)
    exact ⟨ha₁, hi₁, ha₂, hi₂, hr₁, hr₂⟩
  refine ⟨hsum_ae, hsum_ae.mono fun ω hsum_ω ↦ ?_⟩
  let b_kr (k : ℕ) : ℝ := √((k : ℝ) + 1)
  let d_err (k : ℕ) : ℝ := ‖θ_seq k ω - θStar‖ ^ 2 + ‖μ_seq k ω - μStar‖ ^ 2
  have hb_pos (k : ℕ) : 0 < b_kr k := Real.sqrt_pos.mpr (by positivity)
  have hb_mono : Monotone b_kr := fun i j hij ↦
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hb_top : Tendsto b_kr atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hkron := Filter.tendsto_inv_smul_sum_kronecker hb_pos hb_mono hb_top
    hsum_ω.hasSum.tendsto_sum_nat
  have hkron' : Tendsto (fun n : ℕ ↦ (√((n : ℝ) + 1))⁻¹ * ∑ k ∈ Finset.range n, d_err k)
      atTop (𝓝 0) := by
    refine hkron.congr fun n ↦ ?_
    simp only [b_kr, d_err, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← mul_assoc, mul_inv_cancel₀ (hb_pos k).ne', one_mul]
  refine squeeze_zero (fun n ↦ mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))) (fun n ↦ ?_)
    (by simpa only [mul_zero] using hkron'.const_mul √2)
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hpos1 : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hle_sqrt : √((n : ℝ) + 1) ≤ √2 * √(n : ℝ) := by
      rw [← Real.sqrt_mul zero_le_two]
      exact Real.sqrt_le_sqrt (by
        have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
        linarith)
    have hinv_le : (√(n : ℝ))⁻¹ ≤ √2 * (√((n : ℝ) + 1))⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr hn_pos)]
      calc 1 = √((n : ℝ) + 1) * (√((n : ℝ) + 1))⁻¹ := (mul_inv_cancel₀ hpos1.ne').symm
        _ ≤ (√2 * √(n : ℝ)) * (√((n : ℝ) + 1))⁻¹ :=
            mul_le_mul_of_nonneg_right hle_sqrt (inv_nonneg.mpr hpos1.le)
        _ = √2 * (√((n : ℝ) + 1))⁻¹ * √(n : ℝ) := by ring
    exact (mul_le_mul_of_nonneg_right hinv_le
      (Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq
      (mul_assoc _ _ _)

end Papers.arxiv_2504_03560
