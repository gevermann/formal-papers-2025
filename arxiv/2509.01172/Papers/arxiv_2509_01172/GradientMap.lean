module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Michal Yemini, and
   Hoi-To Wai, "Asynchronous and Stochastic Distributed Resource Allocation",
   arXiv:2509.01172 (v1), https://arxiv.org/abs/2509.01172. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2509_01172.Problem

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.Convex.Strong

/-!
# Strong Monotonicity, Lipschitz Continuity of $\Phi$, and Saddle-Point Existence

This module establishes Lemma 1 (`\label{lem:grd_map}`) and the unique existence and variational
characterization of the saddle point $(\theta^\star, \lambda^\star)$ of the regularized problem
`(Q:min-max)` in `arXiv:2509.01172v1`, Section 3.

## Main declarations

* `minStrongConv`, `strongMonoModulus`, `maxSmooth`,
  `consSmoothNorm`, `gradMapLipRep`: monotonicity and repaired Lipschitz
  constants for $\Phi$.
* `isStronglyMonotoneOperatorOn_primalDualGradMap`: Lemma 1 strong monotonicity of
  $\Phi$ with modulus $\mu = \min\{\upsilon, \min_i \mu_i\}$ on `primalDualSet C Λ`.
* `lipschitzOn_primalDualGradMap`,
  `lipschitzOn_primalDualGradMap_of_zero_mem`: repaired Lemma 1 Lipschitz bound
  $L_{\mathrm{rep}} = \sqrt{(L_{\max} + \sqrt{m} M + D_\Lambda L_{\mathrm{g}})^2 +
  (\sqrt{m} M + \upsilon)^2}$ (with $D_\Lambda = D$ when $0 \in \Lambda$).
* `isSaddlePointOn_regLagrangian_iff_isVariationalInequalitySol`,
  `existsUnique_saddlePoint_regLagrangian`: VI equivalence and unique saddle point
  existence for `(Q:min-max)`.
* `saddlePoint_primal_metricProj_eq`,
  `saddlePoint_dual_metricProj_eq`: projected fixed-point identities at $(\theta^\star,
  \lambda^\star)$ for any nonnegative step factor.

## Source correspondence

* `\label{lem:grd_map}` (`main_cdc.tex` ll. 540–554):
  `isStronglyMonotoneOperatorOn_primalDualGradMap`,
  `lipschitzOn_primalDualGradMap`.
* `\label{Q:min-max}` (`main_cdc.tex` ll. 248–253):
  `isSaddlePointOn_regLagrangian_iff_isVariationalInequalitySol`,
  `existsUnique_saddlePoint_regLagrangian`.
-/

@[expose] public section

open scoped InnerProductSpace BigOperators Topology

namespace Papers.arxiv_2509_01172

open Optimization

/-! ### Constants for Lemma 1 (`lem:grd_map`) -/

section Constants

variable {n m : ℕ}

/-- Minimum local strong convexity constant `minᵢ μᵢ` (totalized to `0` if `n = 0`). -/
def minStrongConv (μ_f : Fin n → ℝ) : ℝ :=
  if h : 0 < n then Finset.univ.inf' ⟨⟨0, h⟩, Finset.mem_univ _⟩ μ_f else 0

/-- Definitional unfolding of `minStrongConv`. -/
theorem minStrongConv_def (μ_f : Fin n → ℝ) :
    minStrongConv μ_f =
      if h : 0 < n then Finset.univ.inf' ⟨⟨0, h⟩, Finset.mem_univ _⟩ μ_f else 0 := rfl

/-- When `0 < n`, `minStrongConv μ_f` bounds every `μ_f i` from below. -/
theorem minStrongConv_le (hn : 0 < n) (μ_f : Fin n → ℝ) (i : Fin n) :
    minStrongConv μ_f ≤ μ_f i := by
  rw [minStrongConv_def, dite_eq_left hn]
  exact Finset.inf'_le _ (Finset.mem_univ i)

/-- When `0 < n` and every `μ_f i > 0`, `minStrongConv μ_f > 0`. -/
theorem minStrongConv_pos (hn : 0 < n) {μ_f : Fin n → ℝ} (hμ : ∀ i, 0 < μ_f i) :
    0 < minStrongConv μ_f := by
  rw [minStrongConv_def, dite_eq_left hn]
  exact (Finset.lt_inf'_iff _).mpr fun i _ ↦ hμ i

/-- Strong monotonicity modulus `μ = min υ (minᵢ μᵢ)` of the primal-dual gradient map. -/
def strongMonoModulus (υ : ℝ) (μ_f : Fin n → ℝ) : ℝ :=
  min υ (minStrongConv μ_f)

/-- Definitional unfolding of `strongMonoModulus`. -/
theorem strongMonoModulus_def (υ : ℝ) (μ_f : Fin n → ℝ) :
    strongMonoModulus υ μ_f = min υ (minStrongConv μ_f) := rfl

/-- Positivity of `strongMonoModulus υ μ_f` when `0 < n`, `0 < υ`, and `∀ i, 0 < μ_f i`. -/
theorem strongMonoModulus_pos (hn : 0 < n) {υ : ℝ} (hυ : 0 < υ) {μ_f : Fin n → ℝ}
    (hμ : ∀ i, 0 < μ_f i) : 0 < strongMonoModulus υ μ_f :=
  lt_min hυ (minStrongConv_pos hn hμ)

/-- Maximum local smoothness constant `L_max = maxᵢ Lᵢ` (totalized to `0` if `n = 0`). -/
def maxSmooth (L_f : Fin n → ℝ) : ℝ :=
  if h : 0 < n then Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ L_f else 0

/-- Definitional unfolding of `maxSmooth`. -/
theorem maxSmooth_def (L_f : Fin n → ℝ) :
    maxSmooth L_f =
      if h : 0 < n then Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ L_f else 0 := rfl

/-- Upper bound `L_f i ≤ maxSmooth L_f` for `0 < n`. -/
theorem le_maxSmooth (hn : 0 < n) (L_f : Fin n → ℝ) (i : Fin n) :
    L_f i ≤ maxSmooth L_f := by
  rw [maxSmooth_def, dite_eq_left hn]
  exact Finset.le_sup' _ (Finset.mem_univ i)

/-- Nonnegativity of `maxSmooth L_f` when `0 < n` and each `0 ≤ L_f i`. -/
theorem maxSmooth_nonneg (hn : 0 < n) {L_f : Fin n → ℝ} (hL : ∀ i, 0 ≤ L_f i) :
    0 ≤ maxSmooth L_f :=
  (hL ⟨0, hn⟩).trans (le_maxSmooth hn L_f ⟨0, hn⟩)

/-- Aggregated constraint smoothness constant `L_g = √(∑ⱼ Lⱼ²)`. -/
noncomputable def consSmoothNorm (L_g : Fin m → ℝ) : ℝ :=
  Real.sqrt (∑ j : Fin m, L_g j ^ 2)

/-- Definitional unfolding of `consSmoothNorm`. -/
theorem consSmoothNorm_def (L_g : Fin m → ℝ) :
    consSmoothNorm L_g = Real.sqrt (∑ j : Fin m, L_g j ^ 2) := rfl

/-- Nonnegativity of `consSmoothNorm`. -/
theorem consSmoothNorm_nonneg (L_g : Fin m → ℝ) : 0 ≤ consSmoothNorm L_g :=
  Real.sqrt_nonneg _

/-- Repaired Lemma 1 Lipschitz constant
`√((L_max + √m * M + D_Λ * L_g)^2 + (√m * M + υ)^2)`. -/
noncomputable def gradMapLipRep (m : ℕ) (L_max M D_Λ L_g_norm υ : ℝ) : ℝ :=
  Real.sqrt ((L_max + Real.sqrt m * M + D_Λ * L_g_norm) ^ 2 + (Real.sqrt m * M + υ) ^ 2)

/-- Definitional unfolding of `gradMapLipRep`. -/
theorem gradMapLipRep_def (m : ℕ) (L_max M D_Λ L_g_norm υ : ℝ) :
    gradMapLipRep m L_max M D_Λ L_g_norm υ =
      Real.sqrt ((L_max + Real.sqrt m * M + D_Λ * L_g_norm) ^ 2 +
        (Real.sqrt m * M + υ) ^ 2) := rfl

/-- Nonnegativity of `gradMapLipRep`. -/
theorem gradMapLipRep_nonneg (m : ℕ) (L_max M D_Λ L_g_norm υ : ℝ) :
    0 ≤ gradMapLipRep m L_max M D_Λ L_g_norm υ :=
  Real.sqrt_nonneg _

end Constants

/-! ### Strong Monotonicity and Lipschitz Continuity of $\Phi$ (Lemma 1) -/

section Lemma1

variable {n d m : ℕ}

private theorem convexOn_inner_gradient_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {S : Set E} {φ : E → ℝ} {gφ : E}
    (hconv : ConvexOn ℝ S φ) {x y : E} (hx : x ∈ S) (hy : y ∈ S)
    (hg : HasGradientAt φ gφ x) :
    ⟪gφ, y - x⟫_ℝ ≤ φ y - φ x := by
  have h1 := (strongConvexOn_zero.mpr hconv).add_add_le_of_hasFDerivWithinAt hx hy
    hg.hasFDerivAt.hasFDerivWithinAt
  simp only [InnerProductSpace.toDual_apply_apply, zero_div, zero_mul, add_zero] at h1
  linarith

/-- **Lemma 1 (Strong Monotonicity, `\label{lem:grd_map}`)**: under Assumptions A2–A3,
$\Lambda \subseteq \mathbb{R}_+^m$, and `0 < n`, the primal-dual gradient map `primalDualGradMap`
is `(strongMonoModulus υ μ_f)`-strongly monotone on `primalDualSet C Λ`. -/
theorem isStronglyMonotoneOperatorOn_primalDualGradMap (hn : 0 < n) (υ : ℝ)
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))} {Λ : Set (DualVec m)}
    (hΛ_nonneg : ∀ lam ∈ Λ, ∀ j, 0 ≤ lam j)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L_f μ_f : Fin n → ℝ}
    (hA2 : IsSmoothStronglyConvexLocalObj C f gradf L_f μ_f)
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L_g : Fin m → ℝ}
    (hA3 : IsConvexSmoothResourceCons C g gradg L_g) :
    GameTheory.IsStronglyMonotoneOperatorOn (primalDualSet C Λ)
      (strongMonoModulus υ μ_f) (primalDualGradMap υ gradf gradg g) := by
  intro w hw w' hw'
  rw [mem_primalDualSet_iff] at hw hw'
  have hprimal_gradf : ∑ i : Fin n, μ_f i * ‖w.fst i - w'.fst i‖ ^ 2 ≤
      ∑ i : Fin n, ⟪gradf i (w.fst i) - gradf i (w'.fst i), w.fst i - w'.fst i⟫_ℝ := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := (hA2 i).2.2.2.2 (w.fst i) (hw.1 i) (w'.fst i) (hw'.1 i)
    have h2 := (hA2 i).2.2.2.2 (w'.fst i) (hw'.1 i) (w.fst i) (hw.1 i)
    rw [show w'.fst i - w.fst i = -(w.fst i - w'.fst i) by abel, norm_neg, inner_neg_right] at h1
    rw [inner_sub_left]
    linarith
  have hcpl_id : ∑ i : Fin n,
      ⟪((n : ℝ)⁻¹) • jacMul gradg (avgPrimal w.fst) w.snd -
        ((n : ℝ)⁻¹) • jacMul gradg (avgPrimal w'.fst) w'.snd, w.fst i - w'.fst i⟫_ℝ =
      ⟪jacMul gradg (avgPrimal w.fst) w.snd - jacMul gradg (avgPrimal w'.fst) w'.snd,
        avgPrimal w.fst - avgPrimal w'.fst⟫_ℝ := by
    have hsum_sub : ((n : ℝ)⁻¹) • ∑ i : Fin n, (w.fst i - w'.fst i) =
        avgPrimal w.fst - avgPrimal w'.fst := by
      rw [avgPrimal_def, avgPrimal_def, ← smul_sub, ← Finset.sum_sub_distrib]
    simp_rw [← smul_sub, real_inner_smul_left]
    rw [← Finset.mul_sum, ← inner_sum, ← real_inner_smul_right, hsum_sub]
  have havg1 : avgPrimal w.fst ∈ convexHull ℝ (⋃ i : Fin n, C i) :=
    avgPrimal_mem_convexHull hn hw.1
  have havg2 : avgPrimal w'.fst ∈ convexHull ℝ (⋃ i : Fin n, C i) :=
    avgPrimal_mem_convexHull hn hw'.1
  have hcpl_nonneg : 0 ≤
      ⟪jacMul gradg (avgPrimal w.fst) w.snd - jacMul gradg (avgPrimal w'.fst) w'.snd,
        avgPrimal w.fst - avgPrimal w'.fst⟫_ℝ +
      ⟪-(gVec g (avgPrimal w.fst) - υ • w.snd) -
        (-(gVec g (avgPrimal w'.fst) - υ • w'.snd)), w.snd - w'.snd⟫_ℝ -
      υ * ‖w.snd - w'.snd‖ ^ 2 := by
    have h1 : ⟪jacMul gradg (avgPrimal w.fst) w.snd - jacMul gradg (avgPrimal w'.fst) w'.snd,
        avgPrimal w.fst - avgPrimal w'.fst⟫_ℝ =
        ∑ j : Fin m, (w.snd j * ⟪gradg j (avgPrimal w.fst), avgPrimal w.fst - avgPrimal w'.fst⟫_ℝ -
          w'.snd j * ⟪gradg j (avgPrimal w'.fst), avgPrimal w.fst - avgPrimal w'.fst⟫_ℝ) := by
      simp only [inner_sub_left, jacMul_def, sum_inner, real_inner_smul_left,
        Finset.sum_sub_distrib]
    have h2 : ⟪-(gVec g (avgPrimal w.fst) - υ • w.snd) -
        (-(gVec g (avgPrimal w'.fst) - υ • w'.snd)), w.snd - w'.snd⟫_ℝ =
        υ * ‖w.snd - w'.snd‖ ^ 2 -
          ∑ j : Fin m, (w.snd j - w'.snd j) * (g j (avgPrimal w.fst) - g j (avgPrimal w'.fst)) := by
      rw [show -(gVec g (avgPrimal w.fst) - υ • w.snd) -
          (-(gVec g (avgPrimal w'.fst) - υ • w'.snd)) =
          υ • (w.snd - w'.snd) - (gVec g (avgPrimal w.fst) - gVec g (avgPrimal w'.fst)) by
        rw [smul_sub]; abel]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, PiLp.inner_apply]
      congr 1
    rw [h1, h2]
    set S1 := ∑ j : Fin m,
      (w.snd j * ⟪gradg j (avgPrimal w.fst), avgPrimal w.fst - avgPrimal w'.fst⟫_ℝ -
        w'.snd j * ⟪gradg j (avgPrimal w'.fst), avgPrimal w.fst - avgPrimal w'.fst⟫_ℝ)
    set S2 := ∑ j : Fin m,
      (w.snd j - w'.snd j) * (g j (avgPrimal w.fst) - g j (avgPrimal w'.fst))
    rw [show S1 + (υ * ‖w.snd - w'.snd‖ ^ 2 - S2) - υ * ‖w.snd - w'.snd‖ ^ 2 = S1 - S2 by ring]
    dsimp only [S1, S2]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have hconv1 := convexOn_inner_gradient_sub_le (hA3 j).2.1 havg1 havg2
      ((hA3 j).2.2.1 _ havg1)
    have hconv2 := convexOn_inner_gradient_sub_le (hA3 j).2.1 havg2 havg1
      ((hA3 j).2.2.1 _ havg2)
    rw [show avgPrimal w'.fst - avgPrimal w.fst = -(avgPrimal w.fst - avgPrimal w'.fst) by abel,
      inner_neg_right] at hconv1
    have hwj := hΛ_nonneg w.snd hw.2 j
    have hw'j := hΛ_nonneg w'.snd hw'.2 j
    have ha : 0 ≤ w.snd j * (g j (avgPrimal w'.fst) - g j (avgPrimal w.fst) +
        ⟪gradg j (avgPrimal w.fst), avgPrimal w.fst - avgPrimal w'.fst⟫_ℝ) :=
      mul_nonneg hwj (by linarith)
    have hb : 0 ≤ w'.snd j * (g j (avgPrimal w.fst) - g j (avgPrimal w'.fst) -
        ⟪gradg j (avgPrimal w'.fst), avgPrimal w.fst - avgPrimal w'.fst⟫_ℝ) :=
      mul_nonneg hw'j (by linarith)
    linarith
  have hprimal_split :
      ⟪(primalDualGradMap υ gradf gradg g w - primalDualGradMap υ gradf gradg g w').fst,
          w.fst - w'.fst⟫_ℝ =
        ∑ i : Fin n, ⟪gradf i (w.fst i) - gradf i (w'.fst i), w.fst i - w'.fst i⟫_ℝ +
        ⟪jacMul gradg (avgPrimal w.fst) w.snd - jacMul gradg (avgPrimal w'.fst) w'.snd,
          avgPrimal w.fst - avgPrimal w'.fst⟫_ℝ := by
    rw [PiLp.inner_apply]
    have hcoord : ∀ i : Fin n,
        (primalDualGradMap υ gradf gradg g w - primalDualGradMap υ gradf gradg g w').fst i =
          (gradf i (w.fst i) - gradf i (w'.fst i)) +
          (((n : ℝ)⁻¹) • jacMul gradg (avgPrimal w.fst) w.snd -
            ((n : ℝ)⁻¹) • jacMul gradg (avgPrimal w'.fst) w'.snd) := fun i ↦ by
      simp only [WithLp.sub_fst, PiLp.sub_apply, primalDualGradMap_fst, gradPrimalL_def]
      abel
    simp_rw [hcoord, inner_add_left, Finset.sum_add_distrib, PiLp.sub_apply, hcpl_id]
  have hmod_primal : strongMonoModulus υ μ_f * ‖w.fst - w'.fst‖ ^ 2 ≤
      ∑ i : Fin n, μ_f i * ‖w.fst i - w'.fst i‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (minStrongConv_le hn μ_f i)) (sq_nonneg _)
  have hmod_dual : strongMonoModulus υ μ_f * ‖w.snd - w'.snd‖ ^ 2 ≤ υ * ‖w.snd - w'.snd‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have hnorm_sq : ‖w - w'‖ ^ 2 = ‖w.fst - w'.fst‖ ^ 2 + ‖w.snd - w'.snd‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 (w - w')
  rw [WithLp.prod_inner_apply]
  change strongMonoModulus υ μ_f * ‖w - w'‖ ^ 2 ≤
    ⟪(primalDualGradMap υ gradf gradg g w - primalDualGradMap υ gradf gradg g w').fst,
        w.fst - w'.fst⟫_ℝ +
      ⟪-(gVec g (avgPrimal w.fst) - υ • w.snd) - -(gVec g (avgPrimal w'.fst) - υ • w'.snd),
        w.snd - w'.snd⟫_ℝ
  rw [hprimal_split, hnorm_sq, mul_add]
  linarith

/-- **Lemma 1 (Repaired Lipschitz Continuity, `\label{lem:grd_map}`)**: under Assumptions A1–A3,
convexity of `C i`, `0 < n`, `0 ≤ υ`, and `∀ lam ∈ Λ, ‖lam‖ ≤ D_Λ`, the primal-dual gradient map
`primalDualGradMap` is Lipschitz on `primalDualSet C Λ` with constant
`gradMapLipRep m (maxSmooth L_f) M D_Λ (consSmoothNorm L_g) υ`. -/
theorem lipschitzOn_primalDualGradMap (hn : 0 < n) {υ D M D_Λ : ℝ} (hυ : 0 ≤ υ) (hD_Λ : 0 ≤ D_Λ)
    {ZSpace : Fin n → Type*} [∀ i, MeasurableSpace (ZSpace i)] [∀ i, TopologicalSpace (ZSpace i)]
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))} (hC_cv : ∀ i, Convex ℝ (C i))
    {Λ : Set (DualVec m)} (hΛ_bd : ∀ lam ∈ Λ, ‖lam‖ ≤ D_Λ)
    {𝒟 : ∀ i, MeasureTheory.Measure (ZSpace i)}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L_f μ_f : Fin n → ℝ}
    (hA2 : IsSmoothStronglyConvexLocalObj C f gradf L_f μ_f)
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L_g : Fin m → ℝ}
    (hA3 : IsConvexSmoothResourceCons C g gradg L_g)
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M) :
    ∀ w ∈ primalDualSet C Λ, ∀ w' ∈ primalDualSet C Λ,
      ‖primalDualGradMap υ gradf gradg g w - primalDualGradMap υ gradf gradg g w'‖ ≤
        gradMapLipRep m (maxSmooth L_f) M D_Λ (consSmoothNorm L_g) υ * ‖w - w'‖ := by
  intro w hw w' hw'
  rw [mem_primalDualSet_iff] at hw hw'
  set Lmax := maxSmooth L_f
  set Lg := consSmoothNorm L_g
  have hLmax_nonneg : 0 ≤ Lmax := maxSmooth_nonneg hn fun i ↦ (hA2 i).1
  have hLg_nonneg : 0 ≤ Lg := consSmoothNorm_nonneg L_g
  have hM_nonneg : 0 ≤ M := hA1.2.1.le
  have havg1 : avgPrimal w.fst ∈ convexHull ℝ (⋃ i : Fin n, C i) :=
    avgPrimal_mem_convexHull hn hw.1
  have havg2 : avgPrimal w'.fst ∈ convexHull ℝ (⋃ i : Fin n, C i) :=
    avgPrimal_mem_convexHull hn hw'.1
  have hS_conv : Convex ℝ (avgPrimal '' productSet C) := by
    let avgLM : PrimalVec n d →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      { toFun := avgPrimal
        map_add' := avgPrimal_add
        map_smul' := fun c x ↦ avgPrimal_smul c x }
    exact (convex_productSet hC_cv).linear_image avgLM
  have hS_grad : ∀ j, ∀ x ∈ avgPrimal '' productSet C, HasGradientAt (g j) (gradg j x) x := by
    rintro j _ ⟨θ, hθ, rfl⟩
    exact (hA3 j).2.2.1 _ (avgPrimal_mem_convexHull hn hθ)
  have hS_bd : ∀ x ∈ avgPrimal '' productSet C, ∀ j, ‖gradg j x‖ ≤ M := by
    rintro _ ⟨θ, hθ, rfl⟩ j
    exact hA1.2.2.2.2.1 θ hθ j
  have hg_diff : ‖gVec g (avgPrimal w.fst) - gVec g (avgPrimal w'.fst)‖ ≤
      Real.sqrt m * M * ‖w.fst - w'.fst‖ := by
    have h1 := norm_gVec_sub_le hS_conv hM_nonneg hS_grad hS_bd
      ⟨w.fst, hw.1, rfl⟩ ⟨w'.fst, hw'.1, rfl⟩
    have h2 := norm_avgPrimal_sub_le_norm hn w.fst w'.fst
    calc ‖gVec g (avgPrimal w.fst) - gVec g (avgPrimal w'.fst)‖
        ≤ Real.sqrt m * M * ‖avgPrimal w.fst - avgPrimal w'.fst‖ := h1
      _ ≤ Real.sqrt m * M * ‖w.fst - w'.fst‖ := by gcongr
  have hdual_norm : ‖(primalDualGradMap υ gradf gradg g w -
      primalDualGradMap υ gradf gradg g w').snd‖ ≤
      Real.sqrt m * M * ‖w.fst - w'.fst‖ + υ * ‖w.snd - w'.snd‖ := by
    rw [WithLp.sub_snd, primalDualGradMap_snd, primalDualGradMap_snd, gradDualL_def, gradDualL_def]
    rw [show -(gVec g (avgPrimal w.fst) - υ • w.snd) -
        (-(gVec g (avgPrimal w'.fst) - υ • w'.snd)) =
        -(gVec g (avgPrimal w.fst) - gVec g (avgPrimal w'.fst)) + υ • (w.snd - w'.snd) by
      rw [smul_sub]; abel]
    calc ‖-(gVec g (avgPrimal w.fst) - gVec g (avgPrimal w'.fst)) + υ • (w.snd - w'.snd)‖
        ≤ ‖-(gVec g (avgPrimal w.fst) - gVec g (avgPrimal w'.fst))‖ +
            ‖υ • (w.snd - w'.snd)‖ := norm_add_le _ _
      _ = ‖gVec g (avgPrimal w.fst) - gVec g (avgPrimal w'.fst)‖ + υ * ‖w.snd - w'.snd‖ := by
          rw [norm_neg, norm_smul, Real.norm_of_nonneg hυ]
      _ ≤ Real.sqrt m * M * ‖w.fst - w'.fst‖ + υ * ‖w.snd - w'.snd‖ := by gcongr
  let df : PrimalVec n d := WithLp.toLp 2 (fun i ↦ gradf i (w.fst i) - gradf i (w'.fst i))
  let u : EuclideanSpace ℝ (Fin d) :=
    jacMul gradg (avgPrimal w.fst) w.snd - jacMul gradg (avgPrimal w'.fst) w'.snd
  let dc : PrimalVec n d := WithLp.toLp 2 (fun _ ↦ ((n : ℝ)⁻¹) • u)
  have hdf_norm : ‖df‖ ≤ Lmax * ‖w.fst - w'.fst‖ := by
    have hsq : ‖df‖ ^ 2 ≤ (Lmax * ‖w.fst - w'.fst‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      change ‖gradf i (w.fst i) - gradf i (w'.fst i)‖ ^ 2 ≤ Lmax ^ 2 * ‖w.fst i - w'.fst i‖ ^ 2
      have hli := (hA2 i).2.2.2.1 (w.fst i) (hw.1 i) (w'.fst i) (hw'.1 i)
      have hle : ‖gradf i (w.fst i) - gradf i (w'.fst i)‖ ≤ Lmax * ‖w.fst i - w'.fst i‖ :=
        hli.trans (mul_le_mul_of_nonneg_right (le_maxSmooth hn L_f i) (norm_nonneg _))
      calc ‖gradf i (w.fst i) - gradf i (w'.fst i)‖ ^ 2
          ≤ (Lmax * ‖w.fst i - w'.fst i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = Lmax ^ 2 * ‖w.fst i - w'.fst i‖ ^ 2 := by ring
    exact le_of_sq_le_sq hsq (mul_nonneg hLmax_nonneg (norm_nonneg _))
  have hdc_norm : ‖dc‖ ≤ (1 / Real.sqrt n) * ‖u‖ := by
    rw [PiLp.norm_eq_of_L2]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hid : ∑ _i : Fin n, ‖((n : ℝ)⁻¹) • u‖ ^ 2 = ((1 / Real.sqrt n) * ‖u‖) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)), mul_pow]
      rw [inv_pow, one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      field_simp [hn_ne]
    rw [hid, Real.sqrt_sq (by positivity)]
  have hu_norm : ‖u‖ ≤ Real.sqrt m * M * ‖w.snd - w'.snd‖ +
      D_Λ * Lg * ‖avgPrimal w.fst - avgPrimal w'.fst‖ := by
    have hu_split : u = jacMul gradg (avgPrimal w.fst) (w.snd - w'.snd) +
        (jacMul gradg (avgPrimal w.fst) w'.snd - jacMul gradg (avgPrimal w'.fst) w'.snd) := by
      dsimp only [u]; rw [← jacMul_sub_dual]; abel
    rw [hu_split]
    have h1 := norm_jacMul_le (hA1.2.2.2.2.1 w.fst hw.1) (w.snd - w'.snd)
    have h2 := norm_jacMul_sub_le (x := avgPrimal w.fst) (y := avgPrimal w'.fst)
      (fun j ↦ (hA3 j).2.2.2 _ havg1 _ havg2) w'.snd
    have hlam_bd : ‖w'.snd‖ ≤ D_Λ := hΛ_bd w'.snd hw'.2
    have h2' : ‖jacMul gradg (avgPrimal w.fst) w'.snd - jacMul gradg (avgPrimal w'.fst) w'.snd‖ ≤
        D_Λ * Lg * ‖avgPrimal w.fst - avgPrimal w'.fst‖ := by
      calc ‖jacMul gradg (avgPrimal w.fst) w'.snd - jacMul gradg (avgPrimal w'.fst) w'.snd‖
          ≤ Lg * ‖w'.snd‖ * ‖avgPrimal w.fst - avgPrimal w'.fst‖ := h2
        _ ≤ Lg * D_Λ * ‖avgPrimal w.fst - avgPrimal w'.fst‖ := by gcongr
        _ = D_Λ * Lg * ‖avgPrimal w.fst - avgPrimal w'.fst‖ := by ring
    exact (norm_add_le _ _).trans (add_le_add h1 h2')
  have hprimal_norm : ‖(primalDualGradMap υ gradf gradg g w -
      primalDualGradMap υ gradf gradg g w').fst‖ ≤
      (Lmax + D_Λ * Lg) * ‖w.fst - w'.fst‖ + Real.sqrt m * M * ‖w.snd - w'.snd‖ := by
    have hsplit : (primalDualGradMap υ gradf gradg g w -
        primalDualGradMap υ gradf gradg g w').fst = df + dc := by
      ext i
      simp only [WithLp.sub_fst, PiLp.sub_apply, PiLp.add_apply, primalDualGradMap_fst,
        gradPrimalL_def, df, dc, u, smul_sub]
      abel
    rw [hsplit]
    have h1_sqrt : (1 : ℝ) ≤ Real.sqrt n := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
    have hinv_le : 1 / Real.sqrt n ≤ 1 := div_le_one_of_le₀ h1_sqrt (Real.sqrt_nonneg n)
    have hdc_bd : ‖dc‖ ≤ Real.sqrt m * M * ‖w.snd - w'.snd‖ +
        D_Λ * Lg * ‖w.fst - w'.fst‖ := by
      have havg := norm_avgPrimal_sub_le_norm hn w.fst w'.fst
      have havg_sq : (1 / Real.sqrt n) * (Real.sqrt m * M * ‖w.snd - w'.snd‖ +
          D_Λ * Lg * ‖avgPrimal w.fst - avgPrimal w'.fst‖) ≤
          Real.sqrt m * M * ‖w.snd - w'.snd‖ + D_Λ * Lg * ‖w.fst - w'.fst‖ := by
        calc (1 / Real.sqrt n) * (Real.sqrt m * M * ‖w.snd - w'.snd‖ +
              D_Λ * Lg * ‖avgPrimal w.fst - avgPrimal w'.fst‖)
            ≤ 1 * (Real.sqrt m * M * ‖w.snd - w'.snd‖ +
              D_Λ * Lg * ‖avgPrimal w.fst - avgPrimal w'.fst‖) :=
              mul_le_mul_of_nonneg_right hinv_le (by positivity)
          _ = Real.sqrt m * M * ‖w.snd - w'.snd‖ +
              D_Λ * Lg * ‖avgPrimal w.fst - avgPrimal w'.fst‖ := one_mul _
          _ ≤ Real.sqrt m * M * ‖w.snd - w'.snd‖ + D_Λ * Lg * ‖w.fst - w'.fst‖ := by gcongr
      exact hdc_norm.trans ((mul_le_mul_of_nonneg_left hu_norm (by positivity)).trans havg_sq)
    calc ‖df + dc‖ ≤ ‖df‖ + ‖dc‖ := norm_add_le df dc
      _ ≤ Lmax * ‖w.fst - w'.fst‖ +
          (Real.sqrt m * M * ‖w.snd - w'.snd‖ + D_Λ * Lg * ‖w.fst - w'.fst‖) :=
          add_le_add hdf_norm hdc_bd
      _ = (Lmax + D_Λ * Lg) * ‖w.fst - w'.fst‖ + Real.sqrt m * M * ‖w.snd - w'.snd‖ := by ring
  have hsq_total : ‖primalDualGradMap υ gradf gradg g w -
      primalDualGradMap υ gradf gradg g w'‖ ^ 2 ≤
      (gradMapLipRep m Lmax M D_Λ Lg υ * ‖w - w'‖) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    set X := ‖w.fst - w'.fst‖
    set Y := ‖w.snd - w'.snd‖
    have hX : 0 ≤ X := norm_nonneg _
    have hY : 0 ≤ Y := norm_nonneg _
    have hP_sq : ‖(primalDualGradMap υ gradf gradg g w -
        primalDualGradMap υ gradf gradg g w').fst‖ ^ 2 ≤
        ((Lmax + D_Λ * Lg) ^ 2 + (Real.sqrt m * M) ^ 2) * (X ^ 2 + Y ^ 2) := by
      have hp1 := pow_le_pow_left₀ (norm_nonneg _) hprimal_norm 2
      have hcs : ((Lmax + D_Λ * Lg) * X + Real.sqrt m * M * Y) ^ 2 ≤
          ((Lmax + D_Λ * Lg) ^ 2 + (Real.sqrt m * M) ^ 2) * (X ^ 2 + Y ^ 2) := by
        nlinarith [sq_nonneg ((Lmax + D_Λ * Lg) * Y - Real.sqrt m * M * X)]
      exact hp1.trans hcs
    have hD_sq : ‖(primalDualGradMap υ gradf gradg g w -
        primalDualGradMap υ gradf gradg g w').snd‖ ^ 2 ≤
        ((Real.sqrt m * M) ^ 2 + υ ^ 2) * (X ^ 2 + Y ^ 2) := by
      have hd1 := pow_le_pow_left₀ (norm_nonneg _) hdual_norm 2
      have hcs : (Real.sqrt m * M * X + υ * Y) ^ 2 ≤
          ((Real.sqrt m * M) ^ 2 + υ ^ 2) * (X ^ 2 + Y ^ 2) := by
        nlinarith [sq_nonneg (Real.sqrt m * M * Y - υ * X)]
      exact hd1.trans hcs
    have hcoef : ((Lmax + D_Λ * Lg) ^ 2 + (Real.sqrt m * M) ^ 2) +
        ((Real.sqrt m * M) ^ 2 + υ ^ 2) ≤
        (Lmax + Real.sqrt m * M + D_Λ * Lg) ^ 2 + (Real.sqrt m * M + υ) ^ 2 := by
      nlinarith [mul_nonneg hLmax_nonneg (mul_nonneg (Real.sqrt_nonneg m) hM_nonneg),
        mul_nonneg (mul_nonneg hD_Λ hLg_nonneg) (mul_nonneg (Real.sqrt_nonneg m) hM_nonneg),
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg m) hM_nonneg) hυ]
    have hrad : 0 ≤ (Lmax + Real.sqrt m * M + D_Λ * Lg) ^ 2 + (Real.sqrt m * M + υ) ^ 2 := by
      positivity
    rw [mul_pow, gradMapLipRep_def, Real.sq_sqrt hrad, WithLp.prod_norm_sq_eq_of_L2]
    change _ ≤ _ * (X ^ 2 + Y ^ 2)
    have hXY : 0 ≤ X ^ 2 + Y ^ 2 := by positivity
    calc ‖(primalDualGradMap υ gradf gradg g w - primalDualGradMap υ gradf gradg g w').fst‖ ^ 2 +
          ‖(primalDualGradMap υ gradf gradg g w - primalDualGradMap υ gradf gradg g w').snd‖ ^ 2
        ≤ (((Lmax + D_Λ * Lg) ^ 2 + (Real.sqrt m * M) ^ 2) +
            ((Real.sqrt m * M) ^ 2 + υ ^ 2)) * (X ^ 2 + Y ^ 2) := by linarith
      _ ≤ ((Lmax + Real.sqrt m * M + D_Λ * Lg) ^ 2 + (Real.sqrt m * M + υ) ^ 2) *
            (X ^ 2 + Y ^ 2) := mul_le_mul_of_nonneg_right hcoef hXY
  exact le_of_sq_le_sq hsq_total
    (mul_nonneg (gradMapLipRep_nonneg _ _ _ _ _ _) (norm_nonneg _))

/-- Specialization of `lipschitzOn_primalDualGradMap` when `0 ∈ Λ` (so `‖λ‖ ≤ D`). -/
theorem lipschitzOn_primalDualGradMap_of_zero_mem (hn : 0 < n) {υ D M : ℝ} (hυ : 0 ≤ υ)
    {ZSpace : Fin n → Type*} [∀ i, MeasurableSpace (ZSpace i)] [∀ i, TopologicalSpace (ZSpace i)]
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))} (hC_cv : ∀ i, Convex ℝ (C i))
    {Λ : Set (DualVec m)} (hΛ_zero : (0 : DualVec m) ∈ Λ)
    {𝒟 : ∀ i, MeasureTheory.Measure (ZSpace i)}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L_f μ_f : Fin n → ℝ}
    (hA2 : IsSmoothStronglyConvexLocalObj C f gradf L_f μ_f)
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L_g : Fin m → ℝ}
    (hA3 : IsConvexSmoothResourceCons C g gradg L_g)
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M) :
    ∀ w ∈ primalDualSet C Λ, ∀ w' ∈ primalDualSet C Λ,
      ‖primalDualGradMap υ gradf gradg g w - primalDualGradMap υ gradf gradg g w'‖ ≤
        gradMapLipRep m (maxSmooth L_f) M D (consSmoothNorm L_g) υ * ‖w - w'‖ :=
  lipschitzOn_primalDualGradMap hn hυ hA1.1.le hC_cv
    (fun lam hlam ↦ by simpa only [sub_zero] using hA1.2.2.2.1 lam hlam 0 hΛ_zero)
    hA2 hA3 hA1

end Lemma1

/-! ### Variational Inequality Equivalence and Unique Saddle Point Existence -/

section SaddlePoint

variable {n d m : ℕ}

/-- Equivalence between saddle points of `regLagrangian υ f g` on `(∏ᵢ Cᵢ) × Λ` and solutions
of the Stampacchia variational inequality `VI(primalDualSet C Λ, primalDualGradMap)` under A2–A3
and `Λ ⊆ ℝ₊ᵐ`. -/
theorem isSaddlePointOn_regLagrangian_iff_isVariationalInequalitySol (hn : 0 < n) {υ : ℝ}
    (hυ : 0 ≤ υ)
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))} (hC_cv : ∀ i, Convex ℝ (C i))
    {Λ : Set (DualVec m)} (hΛ_cv : Convex ℝ Λ) (hΛ_nonneg : ∀ lam ∈ Λ, ∀ j, 0 ≤ lam j)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L_f μ_f : Fin n → ℝ}
    (hA2 : IsSmoothStronglyConvexLocalObj C f gradf L_f μ_f)
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L_g : Fin m → ℝ}
    (hA3 : IsConvexSmoothResourceCons C g gradg L_g)
    {θStar : PrimalVec n d} {lamStar : DualVec m}
    (hθStar : θStar ∈ productSet C) (hlamStar : lamStar ∈ Λ) :
    IsSaddlePointOn (productSet C) Λ (regLagrangian υ f g) θStar lamStar ↔
      GameTheory.IsVariationalInequalitySol (primalDualSet C Λ)
        (primalDualGradMap υ gradf gradg g) (WithLp.toLp 2 (θStar, lamStar)) := by
  rw [GameTheory.isVariationalInequalitySol_iff]
  have hw_mem : WithLp.toLp 2 (θStar, lamStar) ∈ primalDualSet C Λ := ⟨hθStar, hlamStar⟩
  have havg_star : avgPrimal θStar ∈ convexHull ℝ (⋃ i : Fin n, C i) :=
    avgPrimal_mem_convexHull hn hθStar
  refine ⟨fun hsaddle ↦ ⟨hw_mem, fun y hy ↦ ?_⟩, fun ⟨_, hvi⟩ θ hθ lam hlam ↦ ?_⟩
  · rw [mem_primalDualSet_iff] at hy
    rw [WithLp.prod_inner_apply]
    have hprimal : 0 ≤ ⟪WithLp.toLp 2 (gradPrimalL gradf gradg θStar lamStar),
        y.fst - θStar⟫_ℝ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
        regLagrangian υ f g (WithLp.toLp 2 (Function.update (WithLp.ofLp θStar) i z)) lamStar
      have hmin : ∀ z ∈ C i, φ (θStar i) ≤ φ z := fun z hz ↦ by
        have hmem_z : WithLp.toLp 2 (Function.update (WithLp.ofLp θStar) i z) ∈ productSet C := by
          intro r
          change Function.update (WithLp.ofLp θStar) i z r ∈ C r
          by_cases hr : r = i
          · subst hr; rw [Function.update_self]; exact hz
          · rw [Function.update_of_ne hr]; exact hθStar r
        have hupd : WithLp.toLp 2 (Function.update (WithLp.ofLp θStar) i (θStar i)) = θStar :=
          PiLp.ext fun r ↦ by
            change Function.update (WithLp.ofLp θStar) i (θStar i) r = θStar r
            by_cases hr : r = i
            · subst hr; exact Function.update_self _ _ _
            · exact Function.update_of_ne hr (θStar i) (WithLp.ofLp θStar)
        have hsd := hsaddle _ hmem_z _ hlamStar
        simpa only [φ, hupd] using hsd
      have hgrad : HasGradientAt φ (gradPrimalL gradf gradg θStar lamStar i) (θStar i) :=
        hasGradientAt_regLagrangian_primal ((hA2 i).2.2.1 _ (hθStar i))
          fun j ↦ (hA3 j).2.2.1 _ havg_star
      let ψ : ℝ → ℝ := fun t ↦ φ (θStar i + t • (y.fst i - θStar i))
      have hderiv : HasDerivAt ψ
          ⟪gradPrimalL gradf gradg θStar lamStar i, y.fst i - θStar i⟫_ℝ 0 := by
        have hline : HasDerivAt (fun t : ℝ ↦ θStar i + t • (y.fst i - θStar i))
            (y.fst i - θStar i) 0 := by
          simpa only [one_smul] using
            ((hasDerivAt_id' (0 : ℝ)).smul_const (y.fst i - θStar i)).const_add (θStar i)
        simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
          hgrad.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
      have htend := (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp
        hderiv.hasDerivWithinAt
      refine ge_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hmem_t : θStar i + t • (y.fst i - θStar i) ∈ C i := by
        have heq : (1 - t) • θStar i + t • y.fst i = θStar i + t • (y.fst i - θStar i) := by
          rw [sub_smul, one_smul, smul_sub]; abel
        rw [← heq]
        exact hC_cv i (hθStar i) (hy.1 i) (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      dsimp only [ψ]
      rw [slope_def_field, zero_smul, add_zero, sub_zero]
      exact div_nonneg (sub_nonneg.mpr (hmin _ hmem_t)) ht.1.le
    have hdual : 0 ≤ ⟪-gradDualL υ g θStar lamStar, y.snd - lamStar⟫_ℝ := by
      let ψ : ℝ → ℝ := fun t ↦ regLagrangian υ f g θStar (lamStar + t • (y.snd - lamStar))
      have hgrad := hasGradientAt_regLagrangian_dual υ f g θStar lamStar
      have hderiv : HasDerivAt ψ ⟪gradDualL υ g θStar lamStar, y.snd - lamStar⟫_ℝ 0 := by
        have hline : HasDerivAt (fun t : ℝ ↦ lamStar + t • (y.snd - lamStar))
            (y.snd - lamStar) 0 := by
          simpa only [one_smul] using
            ((hasDerivAt_id' (0 : ℝ)).smul_const (y.snd - lamStar)).const_add lamStar
        simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
          hgrad.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
      have htend := (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp
        hderiv.hasDerivWithinAt
      rw [inner_neg_left, neg_nonneg]
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hmem_t : lamStar + t • (y.snd - lamStar) ∈ Λ := by
        have heq : (1 - t) • lamStar + t • y.snd = lamStar + t • (y.snd - lamStar) := by
          rw [sub_smul, one_smul, smul_sub]; abel
        rw [← heq]
        exact hΛ_cv hlamStar hy.2 (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      dsimp only [ψ]
      rw [slope_def_field, zero_smul, add_zero, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hsaddle _ hθStar _ hmem_t)) ht.1.le
    change 0 ≤ ⟪(primalDualGradMap υ gradf gradg g (WithLp.toLp 2 (θStar, lamStar))).ofLp.1,
        (y - WithLp.toLp 2 (θStar, lamStar)).ofLp.1⟫_ℝ +
      ⟪(primalDualGradMap υ gradf gradg g (WithLp.toLp 2 (θStar, lamStar))).ofLp.2,
        (y - WithLp.toLp 2 (θStar, lamStar)).ofLp.2⟫_ℝ
    exact add_nonneg hprimal hdual
  · have hvi_dual := hvi (WithLp.toLp 2 (θStar, lam)) ⟨hθStar, hlam⟩
    rw [WithLp.prod_inner_apply] at hvi_dual
    change 0 ≤ ⟪WithLp.toLp 2 (gradPrimalL gradf gradg θStar lamStar), θStar - θStar⟫_ℝ +
      ⟪-gradDualL υ g θStar lamStar, lam - lamStar⟫_ℝ at hvi_dual
    rw [sub_self, inner_zero_right, zero_add] at hvi_dual
    have hvi_primal := hvi (WithLp.toLp 2 (θ, lamStar)) ⟨hθ, hlamStar⟩
    rw [WithLp.prod_inner_apply] at hvi_primal
    change 0 ≤ ⟪WithLp.toLp 2 (gradPrimalL gradf gradg θStar lamStar), θ - θStar⟫_ℝ +
      ⟪-gradDualL υ g θStar lamStar, lamStar - lamStar⟫_ℝ at hvi_primal
    rw [sub_self, inner_zero_right, add_zero] at hvi_primal
    have hstep1 : regLagrangian υ f g θStar lam ≤ regLagrangian υ f g θStar lamStar := by
      have hid : regLagrangian υ f g θStar lamStar - regLagrangian υ f g θStar lam =
          ⟪-gradDualL υ g θStar lamStar, lam - lamStar⟫_ℝ + (υ / 2) * ‖lam - lamStar‖ ^ 2 := by
        simp only [regLagrangian_def, gradDualL_def, inner_neg_left, inner_sub_left,
          inner_sub_right, real_inner_smul_left, real_inner_self_eq_norm_sq]
        rw [norm_sub_sq_real, real_inner_comm lam lamStar,
          real_inner_comm lamStar (gVec g (avgPrimal θStar)),
          real_inner_comm lam (gVec g (avgPrimal θStar))]
        ring
      have h2 : 0 ≤ (υ / 2) * ‖lam - lamStar‖ ^ 2 := by positivity
      linarith
    have hstep2 : regLagrangian υ f g θStar lamStar ≤ regLagrangian υ f g θ lamStar := by
      have havg_θ : avgPrimal θ ∈ convexHull ℝ (⋃ i : Fin n, C i) :=
        avgPrimal_mem_convexHull hn hθ
      have hsum_f : ∑ i : Fin n, ⟪gradf i (θStar i), θ i - θStar i⟫_ℝ ≤
          ∑ i : Fin n, (f i (θ i) - f i (θStar i)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hsc := (hA2 i).2.2.2.2 (θStar i) (hθStar i) (θ i) (hθ i)
        have h3 : 0 ≤ (μ_f i / 2) * ‖θ i - θStar i‖ ^ 2 :=
          mul_nonneg (div_nonneg (hA2 i).2.1.le (by norm_num)) (sq_nonneg _)
        linarith
      have hsum_g : ⟪((n : ℝ)⁻¹) • jacMul gradg (avgPrimal θStar) lamStar,
          ∑ i : Fin n, (θ i - θStar i)⟫_ℝ ≤
          ⟪lamStar, gVec g (avgPrimal θ) - gVec g (avgPrimal θStar)⟫_ℝ := by
        have heq_avg : ((n : ℝ)⁻¹) • ∑ i : Fin n, (θ i - θStar i) =
            avgPrimal θ - avgPrimal θStar := by
          rw [avgPrimal_def, avgPrimal_def, ← smul_sub, ← Finset.sum_sub_distrib]
        have heq_g : ⟪lamStar, gVec g (avgPrimal θ) - gVec g (avgPrimal θStar)⟫_ℝ =
            ∑ j : Fin m, lamStar j * (g j (avgPrimal θ) - g j (avgPrimal θStar)) := by
          rw [PiLp.inner_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [RCLike.inner_apply, mul_comm]
        have heq_jac :
            ⟪jacMul gradg (avgPrimal θStar) lamStar, avgPrimal θ - avgPrimal θStar⟫_ℝ =
            ∑ j : Fin m,
              lamStar j * ⟪gradg j (avgPrimal θStar), avgPrimal θ - avgPrimal θStar⟫_ℝ := by
          simp only [jacMul_def, sum_inner, real_inner_smul_left]
        rw [real_inner_smul_left, ← real_inner_smul_right, heq_avg, heq_g, heq_jac]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul_of_nonneg_left
          (convexOn_inner_gradient_sub_le (hA3 j).2.1 havg_star havg_θ ((hA3 j).2.2.1 _ havg_star))
          (hΛ_nonneg lamStar hlamStar j)
      have hsplit : ⟪WithLp.toLp 2 (gradPrimalL gradf gradg θStar lamStar), θ - θStar⟫_ℝ =
          ∑ i : Fin n, ⟪gradf i (θStar i), θ i - θStar i⟫_ℝ +
          ⟪((n : ℝ)⁻¹) • jacMul gradg (avgPrimal θStar) lamStar,
            ∑ i : Fin n, (θ i - θStar i)⟫_ℝ := by
        rw [PiLp.inner_apply]
        have hitem : ∀ i : Fin n,
            ⟪(WithLp.toLp 2 (gradPrimalL gradf gradg θStar lamStar)) i, (θ - θStar) i⟫_ℝ =
              ⟪gradf i (θStar i), θ i - θStar i⟫_ℝ +
              ⟪((n : ℝ)⁻¹) • jacMul gradg (avgPrimal θStar) lamStar, θ i - θStar i⟫_ℝ := fun i ↦ by
          change ⟪gradf i (θStar i) + ((n : ℝ)⁻¹) • jacMul gradg (avgPrimal θStar) lamStar,
            θ i - θStar i⟫_ℝ = _
          rw [inner_add_left]
        simp_rw [hitem, Finset.sum_add_distrib, ← inner_sum]
      have hdiff : regLagrangian υ f g θ lamStar - regLagrangian υ f g θStar lamStar =
          (∑ i : Fin n, (f i (θ i) - f i (θStar i))) +
            ⟪lamStar, gVec g (avgPrimal θ) - gVec g (avgPrimal θStar)⟫_ℝ := by
        simp only [regLagrangian_def, inner_sub_right, Finset.sum_sub_distrib]
        ring
      linarith
    exact hstep1.trans hstep2

/-- **Unique saddle point existence** for `(Q:min-max)` under A1–A3, nonempty closed convex
`C i` and `Λ ⊆ ℝ₊ᵐ`, `0 < n`, `0 < υ`, and `∀ lam ∈ Λ, ‖lam‖ ≤ D_Λ` (e.g. `0 ∈ Λ`). -/
theorem existsUnique_saddlePoint_regLagrangian (hn : 0 < n) {υ D M D_Λ : ℝ} (hυ : 0 < υ)
    (hD_Λ : 0 ≤ D_Λ) {ZSpace : Fin n → Type*} [∀ i, MeasurableSpace (ZSpace i)]
    [∀ i, TopologicalSpace (ZSpace i)]
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : ∀ i, (C i).Nonempty) (hC_cl : ∀ i, IsClosed (C i)) (hC_cv : ∀ i, Convex ℝ (C i))
    {Λ : Set (DualVec m)} (hΛ_ne : Λ.Nonempty) (hΛ_cl : IsClosed Λ) (hΛ_cv : Convex ℝ Λ)
    (hΛ_nonneg : ∀ lam ∈ Λ, ∀ j, 0 ≤ lam j) (hΛ_bd : ∀ lam ∈ Λ, ‖lam‖ ≤ D_Λ)
    {𝒟 : ∀ i, MeasureTheory.Measure (ZSpace i)}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L_f μ_f : Fin n → ℝ}
    (hA2 : IsSmoothStronglyConvexLocalObj C f gradf L_f μ_f)
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L_g : Fin m → ℝ}
    (hA3 : IsConvexSmoothResourceCons C g gradg L_g)
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M) :
    ∃! wStar : PrimalVec n d × DualVec m,
      wStar.1 ∈ productSet C ∧ wStar.2 ∈ Λ ∧
        IsSaddlePointOn (productSet C) Λ (regLagrangian υ f g) wStar.1 wStar.2 := by
  set μ := strongMonoModulus υ μ_f
  set L := gradMapLipRep m (maxSmooth L_f) M D_Λ (consSmoothNorm L_g) υ
  have hμ : 0 < μ := strongMonoModulus_pos hn hυ fun i ↦ (hA2 i).2.1
  have hstrong := isStronglyMonotoneOperatorOn_primalDualGradMap hn υ hΛ_nonneg hA2 hA3
  have hlip := lipschitzOn_primalDualGradMap hn hυ.le hD_Λ hC_cv hΛ_bd hA2 hA3 hA1
  obtain ⟨zStar, hz_vi, hz_uniq⟩ :=
    GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
      (nonempty_primalDualSet hC_ne hΛ_ne) (isComplete_primalDualSet hC_cl hΛ_cl)
    (convex_primalDualSet hC_cv hΛ_cv) hμ (le_max_left μ L) hstrong
    fun x hx y hy ↦ (hlip x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_right μ L)
      (norm_nonneg _))
  have hz_mem : zStar.fst ∈ productSet C ∧ zStar.snd ∈ Λ := hz_vi.mem
  refine ⟨(zStar.fst, zStar.snd), ⟨hz_mem.1, hz_mem.2, ?_⟩, ?_⟩
  · have hiff := isSaddlePointOn_regLagrangian_iff_isVariationalInequalitySol
      hn hυ.le hC_cv hΛ_cv hΛ_nonneg hA2 hA3 hz_mem.1 hz_mem.2
    have hzeta : WithLp.toLp 2 (zStar.fst, zStar.snd) = zStar := rfl
    exact hiff.mpr (by rw [hzeta]; exact hz_vi)
  · rintro ⟨θ, lam⟩ ⟨hθ, hlam, hs⟩
    have hvi : GameTheory.IsVariationalInequalitySol (primalDualSet C Λ)
        (primalDualGradMap υ gradf gradg g) (WithLp.toLp 2 (θ, lam)) :=
      (isSaddlePointOn_regLagrangian_iff_isVariationalInequalitySol
        hn hυ.le hC_cv hΛ_cv hΛ_nonneg hA2 hA3 hθ hlam).mp hs
    have heq := hz_uniq (WithLp.toLp 2 (θ, lam)) hvi
    exact Prod.ext (congrArg WithLp.fst heq) (congrArg WithLp.snd heq)

/-- Projected fixed-point identity for each primal coordinate at the saddle point, valid for any
nonnegative scalar `c ≥ 0`. -/
theorem saddlePoint_primal_metricProj_eq (hn : 0 < n) {υ : ℝ} (hυ : 0 ≤ υ)
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hC_cl : ∀ i, IsClosed (C i)) (hC_cv : ∀ i, Convex ℝ (C i))
    {Λ : Set (DualVec m)} (hΛ_cv : Convex ℝ Λ) (hΛ_nonneg : ∀ lam ∈ Λ, ∀ j, 0 ≤ lam j)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L_f μ_f : Fin n → ℝ}
    (hA2 : IsSmoothStronglyConvexLocalObj C f gradf L_f μ_f)
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L_g : Fin m → ℝ}
    (hA3 : IsConvexSmoothResourceCons C g gradg L_g)
    {θStar : PrimalVec n d} {lamStar : DualVec m}
    (hθStar : θStar ∈ productSet C) (hlamStar : lamStar ∈ Λ)
    (hsaddle : IsSaddlePointOn (productSet C) Λ (regLagrangian υ f g) θStar lamStar)
    {c : ℝ} (hc : 0 ≤ c) (i : Fin n) :
    θStar i = metricProj (C i)
      (θStar i - c • gradPrimalL gradf gradg θStar lamStar i) := by
  have hvi := (isSaddlePointOn_regLagrangian_iff_isVariationalInequalitySol
    hn hυ hC_cv hΛ_cv hΛ_nonneg hA2 hA3 hθStar hlamStar).mp hsaddle
  rw [eq_metricProj_iff ⟨θStar i, hθStar i⟩ (hC_cl i) (hC_cv i)]
  refine ⟨hθStar i, fun y hy ↦ ?_⟩
  classical
  let yθ : PrimalVec n d := WithLp.toLp 2 (Function.update (WithLp.ofLp θStar) i y)
  have hyθ : yθ ∈ productSet C := fun r ↦ by
    change Function.update (WithLp.ofLp θStar) i y r ∈ C r
    by_cases hr : r = i
    · subst hr; rw [Function.update_self]; exact hy
    · rw [Function.update_of_ne hr]; exact hθStar r
  have htest := hvi.inner_nonneg (y := WithLp.toLp 2 (yθ, lamStar)) ⟨hyθ, hlamStar⟩
  rw [WithLp.prod_inner_apply] at htest
  have hfst : (WithLp.toLp 2 (yθ, lamStar) - WithLp.toLp 2 (θStar, lamStar)).ofLp.1 =
      yθ - θStar := rfl
  have hsnd : (WithLp.toLp 2 (yθ, lamStar) - WithLp.toLp 2 (θStar, lamStar)).ofLp.2 =
      0 := by change lamStar - lamStar = 0; exact sub_self lamStar
  have hgrad1 : (primalDualGradMap υ gradf gradg g (WithLp.toLp 2 (θStar, lamStar))).ofLp.1 =
      WithLp.toLp 2 (gradPrimalL gradf gradg θStar lamStar) := rfl
  rw [hfst, hsnd, hgrad1, inner_zero_right, add_zero, PiLp.inner_apply,
    Finset.sum_eq_single i] at htest
  · have hcomp : (yθ - θStar) i = y - θStar i := by
      change Function.update (WithLp.ofLp θStar) i y i - θStar i = y - θStar i
      rw [Function.update_self]
    have hgrad_i : (WithLp.toLp 2 (gradPrimalL gradf gradg θStar lamStar)) i =
        gradPrimalL gradf gradg θStar lamStar i := rfl
    rw [hcomp, hgrad_i] at htest
    rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left, neg_nonpos]
    exact mul_nonneg hc htest
  · intro r _ hne
    have hzero : (yθ - θStar) r = 0 := by
      change Function.update (WithLp.ofLp θStar) i y r - θStar r = 0
      rw [Function.update_of_ne hne, sub_self]
    rw [hzero, inner_zero_right]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Projected fixed-point identity for the dual multiplier at the saddle point, valid for any
nonnegative scalar `c ≥ 0`. -/
theorem saddlePoint_dual_metricProj_eq (hn : 0 < n) {υ : ℝ} (hυ : 0 ≤ υ)
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))} (hC_cv : ∀ i, Convex ℝ (C i))
    {Λ : Set (DualVec m)} (hΛ_cl : IsClosed Λ) (hΛ_cv : Convex ℝ Λ)
    (hΛ_nonneg : ∀ lam ∈ Λ, ∀ j, 0 ≤ lam j)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L_f μ_f : Fin n → ℝ}
    (hA2 : IsSmoothStronglyConvexLocalObj C f gradf L_f μ_f)
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L_g : Fin m → ℝ}
    (hA3 : IsConvexSmoothResourceCons C g gradg L_g)
    {θStar : PrimalVec n d} {lamStar : DualVec m}
    (hθStar : θStar ∈ productSet C) (hlamStar : lamStar ∈ Λ)
    (hsaddle : IsSaddlePointOn (productSet C) Λ (regLagrangian υ f g) θStar lamStar)
    {c : ℝ} (hc : 0 ≤ c) :
    lamStar = metricProj Λ (lamStar + c • gradDualL υ g θStar lamStar) := by
  have hvi := (isSaddlePointOn_regLagrangian_iff_isVariationalInequalitySol
    hn hυ hC_cv hΛ_cv hΛ_nonneg hA2 hA3 hθStar hlamStar).mp hsaddle
  rw [eq_metricProj_iff ⟨lamStar, hlamStar⟩ hΛ_cl hΛ_cv]
  refine ⟨hlamStar, fun y hy ↦ ?_⟩
  have htest := hvi.inner_nonneg (y := WithLp.toLp 2 (θStar, y)) ⟨hθStar, hy⟩
  rw [WithLp.prod_inner_apply] at htest
  have hfst : (WithLp.toLp 2 (θStar, y) - WithLp.toLp 2 (θStar, lamStar)).ofLp.1 = 0 := by
    change θStar - θStar = 0; exact sub_self θStar
  have hsnd : (WithLp.toLp 2 (θStar, y) - WithLp.toLp 2 (θStar, lamStar)).ofLp.2 =
      y - lamStar := rfl
  have hgrad2 : (primalDualGradMap υ gradf gradg g (WithLp.toLp 2 (θStar, lamStar))).ofLp.2 =
      -gradDualL υ g θStar lamStar := rfl
  rw [hfst, hsnd, hgrad2, inner_zero_right, zero_add, inner_neg_left, neg_nonneg] at htest
  rw [add_sub_cancel_left, real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos hc htest

end SaddlePoint

end Papers.arxiv_2509_01172
