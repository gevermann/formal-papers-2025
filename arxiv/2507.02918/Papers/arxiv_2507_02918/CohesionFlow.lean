module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan Laplace Mermoud, "Attraction of the
   core and the cohesion flow", arXiv:2507.02918, https://arxiv.org/abs/2507.02918v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2507_02918.Dissatisfaction
public import TauCeti.Dynamics.Flow.Basic
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Analysis.Calculus.Gradient


/-!
# The Cohesion Vector Field, Potential Identity, and Existence/Uniqueness of Cohesion Curves

This module formalizes the cohesion vector field $\varphi$ and its global dynamical system from
`arXiv:2507.02918v1` ("Attraction of the core and the cohesion flow" by Dylan Laplace Mermoud):

- **The cohesion vector field $\varphi$**:
  `cohesionField v x = ∑ S ∈ aggrievedCoalitions v x, e_S(x) • η^S`, its totalized representation
  `∑ S : Coalition N, max 0 (e_S(x)) • η^S`, its piecewise-affine structure on regions, and its
  evaluation `(2, 1, -3)` on the 3-player benchmark game `exampleGame` at `(-4, -3, 7)`.
- **Global Lipschitzness and potential identity**: `lipschitzWith_cohesionField` showing
  $\varphi$ is globally Lipschitz on $X$, `hasGradientAt_dissatisfaction` and
  `cohesionField_eq_neg_gradient_dissatisfaction` proving $\varphi = -\nabla \vartheta$, and
  `contDiff_dissatisfaction` establishing $\vartheta \in C^1(X, \mathbb{R})$.
- **Core equilibrium characterization**: unconditional inclusion `C(v) ⊆ {x ∈ X | φ(x) = 0}` and the
  repaired equivalence `C(v) = {x ∈ X | φ(x) = 0}` for balanced normalized games
  (`coreSet_eq_cohesionField_zero`).
- **Cohesion curves and global flow**: `cohesionFlow` via `TauCeti.flowOfLipschitz`, existence and
  uniqueness of global cohesion curves `existsUnique_cohesionCurve`, and flow invariance
  `isInvariant_coreSet_cohesionFlow` of the core.

## Main declarations

- `cohesionField`, `cohesionField_def`, `cohesionField_eq_sum_univ`, `regionMatrix`, `regionBias`,
  `cohesionField_eq_neg_regionMatrix_add_regionBias`, `cohesionField_examplePreimputation`.
- `cohesionLipConst`, `lipschitzWith_cohesionField`, `continuous_cohesionField`.
- `hasGradientAt_dissatisfaction`, `gradient_dissatisfaction`,
  `cohesionField_eq_neg_gradient_dissatisfaction`, `contDiff_dissatisfaction`.
- `cohesionField_eq_zero_of_mem_coreSet`, `mem_coreSet_iff_cohesionField_eq_zero`,
  `coreSet_eq_cohesionField_zero`.
- `IsCohesionCurve`, `cohesionFlow`, `cohesionCurve`, `isCohesionCurve_cohesionCurve`,
  `eq_cohesionCurve_of_isCohesionCurve`, `existsUnique_cohesionCurve`,
  `isInvariant_coreSet_cohesionFlow`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2507.02918v1`):
- Section 4: definition of $\varphi$, Example 2, piecewise-affine form on
  regions, potential relation $\varphi = -\nabla \vartheta$, Proposition 3, cohesion curves and
  evolution map $\Phi$, and Theorem 1.
- Appendix A & Appendix B: proofs of Proposition 3 and Theorem 1.

## Formalization Notes

- In Section 4, Proposition 3 states that for *any* game $(N, v)$,
  $C(v) = \{x \in X \mid \varphi(x) = 0\}$. When $(N, v)$ is unbalanced, $\varphi(x)$ can vanish at
  preimputations outside the core (even when $C(v) = \emptyset$). We formalize the unconditional
  inclusion `C(v) ⊆ {x ∈ X | φ(x) = 0}` for all games (`cohesionField_eq_zero_of_mem_coreSet`) and
  the full equality `C(v) = {x ∈ X | φ(x) = 0}` under balancedness
  (`coreSet_eq_cohesionField_zero`), with the unbalanced counterexample in
  `ErrataCounterexamples.lean`.
-/

@[expose] public section

open Filter Finset Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace Gradient NNReal ContDiff

namespace Papers.arxiv_2507_02918

section CohesionFieldAndPiecewiseAffine

/-- The positive semidefinite operator `A_ℱ(x) = ∑ S ∈ ℱ, ⟪x, η^S⟫ • η^S` associated with a
collection of coalitions `ℱ`. -/
noncomputable def regionMatrix (N : Type*) [Fintype N] [Nonempty N]
    (ℱ : Finset (Coalition N)) (x : Preimputation N) : Preimputation N :=
  ∑ S ∈ ℱ, ⟪x, coalitionDirection N S.1⟫_ℝ • coalitionDirection N S.1

/-- Definitional equality for `regionMatrix`. -/
lemma regionMatrix_def (N : Type*) [Fintype N] [Nonempty N]
    (ℱ : Finset (Coalition N)) (x : Preimputation N) :
    regionMatrix N ℱ x =
      ∑ S ∈ ℱ, ⟪x, coalitionDirection N S.1⟫_ℝ • coalitionDirection N S.1 := rfl

section CohesionField

variable {N : Type*} [Fintype N] [Nonempty N]

/-- The cohesion vector field `φ(x) = ∑ S ∈ φ(x), e_S(x) • η^S` on `Preimputation N`. -/
noncomputable def cohesionField (v : Coalition N → ℝ) (x : Preimputation N) : Preimputation N :=
  ∑ S ∈ aggrievedCoalitions v x, excess v x S • coalitionDirection N S.1

/-- Definitional equality for `cohesionField`. -/
lemma cohesionField_def (v : Coalition N → ℝ) (x : Preimputation N) :
    cohesionField v x =
      ∑ S ∈ aggrievedCoalitions v x, excess v x S • coalitionDirection N S.1 := rfl

/-- Totalized form `φ(x) = ∑ S ∈ N, max 0 (e_S(x)) • η^S` over all coalitions. -/
theorem cohesionField_eq_sum_univ (v : Coalition N → ℝ) (x : Preimputation N) :
    cohesionField v x =
      ∑ S : Coalition N, max 0 (excess v x S) • coalitionDirection N S.1 := by
  classical
  rw [cohesionField_def]
  have hterm : ∀ S : Coalition N,
      max 0 (excess v x S) • coalitionDirection N S.1 =
        if S ∈ aggrievedCoalitions v x then excess v x S • coalitionDirection N S.1 else 0 :=
    fun S ↦ by
      split_ifs with hmem
      · rw [max_eq_right (mem_aggrievedCoalitions_iff.mp hmem).le]
      · have hle : excess v x S ≤ 0 := not_lt.mp (by simpa [mem_aggrievedCoalitions_iff] using hmem)
        rw [max_eq_left hle, zero_smul]
  simp_rw [hterm, ← Finset.sum_filter]
  refine Finset.sum_congr (by ext S; simp) fun _ _ ↦ rfl

/-- The constant drift vector `b_ℱ = ∑ S ∈ ℱ, v(S) • η^S` on the region `φ(x) = ℱ`. -/
noncomputable def regionBias (v : Coalition N → ℝ) (ℱ : Finset (Coalition N)) :
    Preimputation N :=
  ∑ S ∈ ℱ, v S • coalitionDirection N S.1

/-- Definitional equality for `regionBias`. -/
lemma regionBias_def (v : Coalition N → ℝ) (ℱ : Finset (Coalition N)) :
    regionBias v ℱ = ∑ S ∈ ℱ, v S • coalitionDirection N S.1 := rfl

/-- Piecewise-affine representation `φ(x) = -A_{φ(x)}(x) + b_{φ(x)}`. -/
theorem cohesionField_eq_neg_regionMatrix_add_regionBias
    (v : Coalition N → ℝ) (x : Preimputation N) :
    cohesionField v x =
      -regionMatrix N (aggrievedCoalitions v x) x +
        regionBias v (aggrievedCoalitions v x) := by
  rw [cohesionField_def, regionMatrix_def, regionBias_def, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [excess_def, ← inner_coalitionDirection_eq_coalitionPayoff x S.1, sub_smul, sub_eq_neg_add]

/-- On any region `{x | φ(x) = ℱ}`, `φ(x)` equals the single affine map `-A_ℱ(x) + b_ℱ`. -/
theorem cohesionField_eqOn_region (v : Coalition N → ℝ) (ℱ : Finset (Coalition N)) :
    Set.EqOn (cohesionField v) (fun x ↦ -regionMatrix N ℱ x + regionBias v ℱ)
      {x : Preimputation N | aggrievedCoalitions v x = ℱ} := by
  intro x hx
  rw [cohesionField_eq_neg_regionMatrix_add_regionBias, hx]

end CohesionField

end CohesionFieldAndPiecewiseAffine

section ExampleCohesionField

private lemma sum_fin3_nonempty (f : Finset (Fin 3) → ℝ) :
    ∑ S : Coalition (Fin 3), f S.1 =
      f {0} + f {1} + f {2} + f {0, 1} + f {0, 2} + f {1, 2} + f {0, 1, 2} := by
  have hbij : ∑ S : Coalition (Fin 3), f S.1 =
      ∑ S ∈ (Finset.univ.powerset.filter Finset.Nonempty), f S := by
    refine Finset.sum_bij (fun S _ ↦ S.1)
      (fun S _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), S.2⟩)
      (fun S₁ S₂ _ _ h ↦ Subtype.ext h)
      (fun S hS ↦ ⟨⟨S, (Finset.mem_filter.mp hS).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hdom : Finset.univ.powerset.filter Finset.Nonempty =
      ({{0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} : Finset (Finset (Fin 3))) := by
    decide
  rw [hbij, hdom]
  iterate 6 rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

/-- For the symmetric 3-player game `exampleGame` (`v(S) = -(3/2)|S||N \ S|`) at
`x = (-4, -3, 7)`, the cohesion vector field evaluates to `φ(x) = (2, 1, -3)`. -/
theorem cohesionField_examplePreimputation :
    (cohesionField exampleGame examplePreimputation : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 ![(2 : ℝ), 1, -3] := by
  rw [cohesionField_eq_sum_univ]
  have hsub : ∀ S : Coalition (Fin 3),
      (Finset.univ \ S.1).card = 3 - S.1.card := fun S ↦ by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  ext i
  rw [Submodule.coe_sum]
  change (∑ S : Coalition (Fin 3),
      (max 0 (excess exampleGame examplePreimputation S) •
        coalitionDirection (Fin 3) S.1 : EuclideanSpace ℝ (Fin 3)) i) =
    ![(2 : ℝ), 1, -3] i
  let g : Finset (Fin 3) → ℝ := fun S ↦
    max 0 (-(3 / 2 : ℝ) * (S.card : ℝ) * ((3 - S.card : ℕ) : ℝ) -
      ∑ j ∈ S, ![(-4 : ℝ), -3, 7] j) *
      ((if i ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / 3)
  have hcoe : (∑ S : Coalition (Fin 3),
      (max 0 (excess exampleGame examplePreimputation S) •
        coalitionDirection (Fin 3) S.1 : EuclideanSpace ℝ (Fin 3)) i) =
      ∑ S : Coalition (Fin 3), g S.1 := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp only [g, PiLp.smul_apply, smul_eq_mul, excess_apply, exampleGame_def,
      hsub S, examplePreimputation_apply, coalitionDirection_apply]
    congr 2
    by_cases hi : i ∈ S.1 <;> simp [hi]
  rw [hcoe, sum_fin3_nonempty g]
  fin_cases i <;>
    · simp [g, Finset.sum_insert]
      norm_num

end ExampleCohesionField

section LipschitzAndGradient

/-- Explicit global Lipschitz constant `∑ S ∈ N, ‖η^S‖^2` for the cohesion vector field `φ`. -/
noncomputable def cohesionLipConst (N : Type*) [Fintype N] [Nonempty N] : ℝ≥0 :=
  ⟨∑ S : Coalition N, ‖coalitionDirection N S.1‖ ^ 2,
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩

/-- Definitional equality for `cohesionLipConst`. -/
lemma coe_cohesionLipConst (N : Type*) [Fintype N] [Nonempty N] :
    (cohesionLipConst N : ℝ) = ∑ S : Coalition N, ‖coalitionDirection N S.1‖ ^ 2 := rfl

section LipschitzAndGradientFacts

variable {N : Type*} [Fintype N] [Nonempty N]

/-- The cohesion vector field `φ` is globally Lipschitz continuous on `Preimputation N`. -/
theorem lipschitzWith_cohesionField (v : Coalition N → ℝ) :
    LipschitzWith (cohesionLipConst N) (cohesionField v) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, cohesionField_eq_sum_univ, cohesionField_eq_sum_univ,
    ← Finset.sum_sub_distrib]
  calc
    ‖∑ S : Coalition N,
        (max 0 (excess v x S) • coalitionDirection N S.1 -
          max 0 (excess v y S) • coalitionDirection N S.1)‖
        ≤ ∑ S : Coalition N,
            ‖max 0 (excess v x S) • coalitionDirection N S.1 -
              max 0 (excess v y S) • coalitionDirection N S.1‖ := norm_sum_le _ _
    _ = ∑ S : Coalition N,
          |max 0 (excess v x S) - max 0 (excess v y S)| * ‖coalitionDirection N S.1‖ := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ S : Coalition N,
          ‖coalitionDirection N S.1‖ ^ 2 * ‖x - y‖ := by
        refine Finset.sum_le_sum fun S _ ↦ ?_
        have h1 : |max 0 (excess v x S) - max 0 (excess v y S)| ≤
            |excess v x S - excess v y S| := by
          rw [← Real.dist_eq, ← Real.dist_eq]
          simpa using
            (LipschitzWith.id.const_max (0 : ℝ)).dist_le_mul (excess v x S) (excess v y S)
        have h2 : |excess v x S - excess v y S| ≤ ‖coalitionDirection N S.1‖ * ‖x - y‖ := by
          have hsub : excess v x S - excess v y S = -⟪x - y, coalitionDirection N S.1⟫_ℝ := by
            rw [excess_def, excess_def, ← inner_coalitionDirection_eq_coalitionPayoff x S.1,
              ← inner_coalitionDirection_eq_coalitionPayoff y S.1, inner_sub_left]
            ring
          rw [hsub, abs_neg, ← Real.norm_eq_abs, real_inner_comm]
          exact norm_inner_le_norm (coalitionDirection N S.1) (x - y)
        have h12 := h1.trans h2
        calc
          |max 0 (excess v x S) - max 0 (excess v y S)| * ‖coalitionDirection N S.1‖
              ≤ (‖coalitionDirection N S.1‖ * ‖x - y‖) * ‖coalitionDirection N S.1‖ :=
                mul_le_mul_of_nonneg_right h12 (norm_nonneg _)
          _ = ‖coalitionDirection N S.1‖ ^ 2 * ‖x - y‖ := by ring
    _ = (cohesionLipConst N : ℝ) * ‖x - y‖ := by
        rw [← Finset.sum_mul, coe_cohesionLipConst]

/-- The cohesion vector field `φ` is continuous on `Preimputation N`. -/
theorem continuous_cohesionField (v : Coalition N → ℝ) :
    Continuous (cohesionField v) :=
  (lipschitzWith_cohesionField v).continuous

private lemma hasDerivAt_half_max_zero_sq (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (max 0 t) ^ 2) (max 0 u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [max_eq_left hu.le]
    have hev : (fun t : ℝ ↦ (1 / 2 : ℝ) * (max 0 t) ^ 2) =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hu] with t ht
      rw [max_eq_left (le_of_lt ht)]
      norm_num
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
  · simp only [max_self]
    rw [hasDerivAt_iff_isLittleO]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 2 * c)] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    simp only [sub_zero, smul_zero, Real.norm_eq_abs]
    have h0 : (1 / 2 : ℝ) * (max 0 (0 : ℝ)) ^ 2 = 0 := by norm_num
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * (max 0 t) ^ 2 := by positivity
    rw [h0, sub_zero, abs_of_nonneg hnonneg]
    have hmax_le : max 0 t ≤ |t| := max_le (abs_nonneg t) (le_abs_self t)
    have hmax_nonneg : 0 ≤ max 0 t := le_max_left 0 t
    calc
      (1 / 2 : ℝ) * (max 0 t) ^ 2
          ≤ (1 / 2 : ℝ) * |t| ^ 2 := by gcongr
      _ = (1 / 2 : ℝ) * |t| * |t| := by ring
      _ ≤ c * |t| := by
          gcongr
          linarith
  · rw [max_eq_right hu.le]
    have hev : (fun t : ℝ ↦ (1 / 2 : ℝ) * (max 0 t) ^ 2) =ᶠ[𝓝 u]
        fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 := by
      filter_upwards [Ioi_mem_nhds hu] with t ht
      rw [max_eq_right (le_of_lt ht)]
    have hderiv : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) u u := by
      simpa using ((hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ))
    exact hderiv.congr_of_eventuallyEq hev

/-- The dissatisfaction field `ϑ` has gradient `-φ(x)` at every preimputation `x ∈ X`. -/
theorem hasGradientAt_dissatisfaction (v : Coalition N → ℝ) (x : Preimputation N) :
    HasGradientAt (dissatisfaction v) (-cohesionField v x) x := by
  have hterm : ∀ S : Coalition N,
      HasGradientAt (fun y : Preimputation N ↦ (1 / 2 : ℝ) * (max 0 (excess v y S)) ^ 2)
        (-(max 0 (excess v x S) • coalitionDirection N S.1)) x := by
    intro S
    let L : Preimputation N →L[ℝ] ℝ := -(innerSL ℝ (coalitionDirection N S.1))
    have hex_eq : (fun y : Preimputation N ↦ excess v y S) =
        fun y : Preimputation N ↦ v S + L y := by
      ext y
      simp only [L, neg_apply, innerSL_apply_apply, real_inner_comm,
        inner_coalitionDirection_eq_coalitionPayoff, excess_def]
      ring
    have hex_deriv : HasFDerivAt (fun y : Preimputation N ↦ excess v y S) L x := by
      rw [hex_eq]
      simpa using (L.hasFDerivAt.const_add (v S))
    have hcomp := (hasDerivAt_half_max_zero_sq (excess v x S)).comp_hasFDerivAt x hex_deriv
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hcomp.congr_fderiv ?_
    ext y
    simp only [L, smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul, map_neg, map_smul,
      InnerProductSpace.toDual_apply_apply, real_inner_comm]
    ring
  have hsum : HasFDerivAt
      (fun y : Preimputation N ↦ ∑ S : Coalition N, (1 / 2 : ℝ) * (max 0 (excess v y S)) ^ 2)
      (∑ S : Coalition N,
        InnerProductSpace.toDual ℝ (Preimputation N)
          (-(max 0 (excess v x S) • coalitionDirection N S.1))) x :=
    HasFDerivAt.fun_sum fun S (_ : S ∈ (Finset.univ : Finset (Coalition N))) ↦
      (hterm S).hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfun : (fun y : Preimputation N ↦
      ∑ S : Coalition N, (1 / 2 : ℝ) * (max 0 (excess v y S)) ^ 2) = dissatisfaction v := by
    ext y
    rw [dissatisfaction_def, Finset.mul_sum]
  have hgrad : (∑ S : Coalition N,
      InnerProductSpace.toDual ℝ (Preimputation N)
        (-(max 0 (excess v x S) • coalitionDirection N S.1))) =
      InnerProductSpace.toDual ℝ (Preimputation N) (-cohesionField v x) := by
    rw [← map_sum, Finset.sum_neg_distrib, ← cohesionField_eq_sum_univ]
  rwa [hfun, hgrad] at hsum

/-- Formula `∇_x ϑ = -φ(x)` at every preimputation `x ∈ X`. -/
theorem gradient_dissatisfaction (v : Coalition N → ℝ) (x : Preimputation N) :
    ∇ (dissatisfaction v) x = -cohesionField v x :=
  (hasGradientAt_dissatisfaction v x).gradient

/-- Potential identity `φ(x) = -∇_x ϑ` relating the cohesion and dissatisfaction fields. -/
theorem cohesionField_eq_neg_gradient_dissatisfaction
    (v : Coalition N → ℝ) (x : Preimputation N) :
    cohesionField v x = -∇ (dissatisfaction v) x := by
  rw [gradient_dissatisfaction, neg_neg]

/-- The dissatisfaction field `ϑ` is continuously differentiable (`C^1`) on `Preimputation N`. -/
theorem contDiff_dissatisfaction (v : Coalition N → ℝ) :
    ContDiff ℝ 1 (dissatisfaction v) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hasGradientAt_dissatisfaction v x).differentiableAt, ?_⟩
  have hfderiv : fderiv ℝ (dissatisfaction v) =
      fun x ↦ (InnerProductSpace.toDual ℝ (Preimputation N)) (-cohesionField v x) := by
    ext x y
    exact (hasGradientAt_dissatisfaction v x).hasFDerivAt.fderiv ▸ rfl
  rw [hfderiv]
  exact (InnerProductSpace.toDual ℝ (Preimputation N)).continuous.comp
    (continuous_cohesionField v).neg

end LipschitzAndGradientFacts

end LipschitzAndGradient

section CoreEquilibriumCharacterization

variable {N : Type*} [Fintype N] [Nonempty N]

/-- Every core preimputation `x ∈ C(v)` is an equilibrium `φ(x) = 0` of the cohesion field
(valid for any TU game `(N, v)`). -/
theorem cohesionField_eq_zero_of_mem_coreSet {v : Coalition N → ℝ} {x : Preimputation N}
    (hx : x ∈ coreSet v) :
    cohesionField v x = 0 := by
  rw [cohesionField_def, aggrievedCoalitions_eq_empty_iff_mem_coreSet.mpr hx, Finset.sum_empty]

/-- Unconditional subset inclusion `C(v) ⊆ {x ∈ X | φ(x) = 0}` for any game `(N, v)`. -/
theorem coreSet_subset_cohesionField_zero (v : Coalition N → ℝ) :
    coreSet v ⊆ {x : Preimputation N | cohesionField v x = 0} :=
  fun _ hx ↦ cohesionField_eq_zero_of_mem_coreSet hx

/-- Core equilibrium characterization for balanced normalized TU games: if `(N, v)` is balanced and
`v(N) = 0`, then `x ∈ C(v)` if and only if `φ(x) = 0`. -/
theorem mem_coreSet_iff_cohesionField_eq_zero {v : Coalition N → ℝ}
    (hv : IsBalancedGame v) (hvN : v (grandCoalition N) = 0) (x : Preimputation N) :
    x ∈ coreSet v ↔ cohesionField v x = 0 := by
  refine ⟨cohesionField_eq_zero_of_mem_coreSet, fun hφ ↦ ?_⟩
  by_contra hx
  obtain ⟨hne, hunb⟩ := aggrievedCoalitions_nonempty_unbalanced_of_notMem_coreSet hv hvN hx
  have hbal : IsBalancedCollection (aggrievedCoalitions v x) :=
    (isBalancedCollection_iff_exists_pos_weights_sum_eq_zero hne).mpr
      ⟨fun S ↦ excess v x S, fun S hS ↦ mem_aggrievedCoalitions_iff.mp hS, hφ⟩
  exact hunb (aggrievedCoalitions v x) Finset.Subset.rfl hbal

/-- Set-equality form of core equilibrium characterization for balanced normalized games:
`C(v) = {x ∈ X | φ(x) = 0}`. -/
theorem coreSet_eq_cohesionField_zero {v : Coalition N → ℝ}
    (hv : IsBalancedGame v) (hvN : v (grandCoalition N) = 0) :
    coreSet v = {x : Preimputation N | cohesionField v x = 0} := by
  ext x
  exact mem_coreSet_iff_cohesionField_eq_zero hv hvN x

end CoreEquilibriumCharacterization

section GlobalCauchyLipschitz

/-- Global Cauchy–Lipschitz theorem for an autonomous vector field: if `f : H → H` is globally
Lipschitz on a real Banach space `H`, then for every initial state `y ∈ H`, the initial value
problem `γ'(t) = f(γ(t))`, `γ(0) = y` admits a unique continuously differentiable global
solution `γ : ℝ → H`. -/
theorem existsUnique_globalODE_of_lipschitzWith {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] {f : H → H} {K : ℝ≥0} (hf : LipschitzWith K f)
    (y : H) :
    ∃! γ : ℝ → H, ContDiff ℝ 1 γ ∧ γ 0 = y ∧ ∀ t : ℝ, HasDerivAt γ (f (γ t)) t := by
  let γ : ℝ → H := fun t ↦ TauCeti.flowOfLipschitz f hf t y
  have hderiv : ∀ t : ℝ, HasDerivAt γ (f (γ t)) t :=
    TauCeti.hasDerivAt_flowOfLipschitz hf y
  have hcont : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt
  have hc1 : ContDiff ℝ 1 γ := contDiff_one_iff_fderiv.mpr
    ⟨fun t ↦ (hderiv t).differentiableAt, by
      have hfd_eq : fderiv ℝ γ = fun t ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f (γ t)) :=
        funext fun t ↦ (hderiv t).hasFDerivAt.fderiv
      rw [hfd_eq]
      exact (ContinuousLinearMap.smulRightL ℝ ℝ H 1).continuous.comp (hf.continuous.comp hcont)⟩
  refine ⟨γ, ⟨hc1, Flow.map_zero_apply _ y, hderiv⟩, fun η ⟨_, hη0, hηd⟩ ↦ funext fun t ↦ ?_⟩
  simpa [γ, hη0] using TauCeti.eq_flowOfLipschitz hf hηd t

end GlobalCauchyLipschitz

section CohesionCurvesAndFlow

variable {N : Type*} [Fintype N] [Nonempty N]

/-- A global cohesion curve through `x ∈ X`: a continuous curve `γ : ℝ → X` with `γ(0) = x` and
`γ'(t) = φ(γ(t))` for all `t ∈ ℝ`. -/
def IsCohesionCurve (v : Coalition N → ℝ) (x : Preimputation N)
    (γ : ℝ → Preimputation N) : Prop :=
  Continuous γ ∧ γ 0 = x ∧ ∀ t : ℝ, HasDerivAt γ (cohesionField v (γ t)) t

/-- Definitional equality for `IsCohesionCurve`. -/
lemma isCohesionCurve_def (v : Coalition N → ℝ) (x : Preimputation N)
    (γ : ℝ → Preimputation N) :
    IsCohesionCurve v x γ =
      (Continuous γ ∧ γ 0 = x ∧ ∀ t : ℝ, HasDerivAt γ (cohesionField v (γ t)) t) := rfl

@[simp, grind =]
lemma isCohesionCurve_iff {v : Coalition N → ℝ} {x : Preimputation N}
    {γ : ℝ → Preimputation N} :
    IsCohesionCurve v x γ ↔
      Continuous γ ∧ γ 0 = x ∧ ∀ t : ℝ, HasDerivAt γ (cohesionField v (γ t)) t := Iff.rfl

/-- The global cohesion flow `Φ : ℝ → X → X` generated by the globally Lipschitz vector field
`φ` via Cauchy–Lipschitz (`TauCeti.flowOfLipschitz`). -/
noncomputable def cohesionFlow (v : Coalition N → ℝ) : Flow ℝ (Preimputation N) :=
  TauCeti.flowOfLipschitz (cohesionField v) (lipschitzWith_cohesionField v)

/-- Definitional equality for `cohesionFlow`. -/
lemma cohesionFlow_def (v : Coalition N → ℝ) :
    cohesionFlow v =
      TauCeti.flowOfLipschitz (cohesionField v) (lipschitzWith_cohesionField v) := rfl

/-- The cohesion curve `γ_x(t) = Φ(t, x)` starting at a preimputation `x ∈ X`. -/
noncomputable def cohesionCurve (v : Coalition N → ℝ) (x : Preimputation N) (t : ℝ) :
    Preimputation N :=
  cohesionFlow v t x

/-- Definitional equality for `cohesionCurve`. -/
lemma cohesionCurve_def (v : Coalition N → ℝ) (x : Preimputation N) (t : ℝ) :
    cohesionCurve v x t = cohesionFlow v t x := rfl

@[simp]
lemma cohesionCurve_zero (v : Coalition N → ℝ) (x : Preimputation N) :
    cohesionCurve v x 0 = x := by
  rw [cohesionCurve_def, Flow.map_zero_apply]

/-- Every `cohesionCurve v x` satisfies the cohesion ODE `γ'(t) = φ(γ(t))` at all `t ∈ ℝ`. -/
theorem hasDerivAt_cohesionCurve (v : Coalition N → ℝ) (x : Preimputation N) (t : ℝ) :
    HasDerivAt (cohesionCurve v x) (cohesionField v (cohesionCurve v x t)) t :=
  TauCeti.hasDerivAt_flowOfLipschitz (lipschitzWith_cohesionField v) x t

/-- The curve `cohesionCurve v x` is a valid global cohesion curve through `x`. -/
theorem isCohesionCurve_cohesionCurve (v : Coalition N → ℝ) (x : Preimputation N) :
    IsCohesionCurve v x (cohesionCurve v x) :=
  ⟨(cohesionFlow v).continuous continuous_id continuous_const, cohesionCurve_zero v x,
    hasDerivAt_cohesionCurve v x⟩

/-- Any global cohesion curve through `x` coincides pointwise with `cohesionCurve v x`. -/
theorem eq_cohesionCurve_of_isCohesionCurve {v : Coalition N → ℝ} {x : Preimputation N}
    {γ : ℝ → Preimputation N} (hγ : IsCohesionCurve v x γ) (t : ℝ) :
    γ t = cohesionCurve v x t := by
  have hsol := TauCeti.eq_flowOfLipschitz (lipschitzWith_cohesionField v) hγ.2.2 t
  rw [hγ.2.1] at hsol
  exact hsol

/-- Global existence and uniqueness of cohesion curves: for every preimputation `x ∈ X`, there
exists a unique global cohesion curve `γ : ℝ → X` through `x`. -/
theorem existsUnique_cohesionCurve (v : Coalition N → ℝ) (x : Preimputation N) :
    ∃! γ : ℝ → Preimputation N, IsCohesionCurve v x γ :=
  ⟨cohesionCurve v x, isCohesionCurve_cohesionCurve v x, fun _ hγ ↦
    funext (eq_cohesionCurve_of_isCohesionCurve hγ)⟩

/-- Every preimputation in the core `C(v)` is stationary under `cohesionFlow v`. -/
theorem forall_cohesionFlow_eq_self_of_mem_coreSet {v : Coalition N → ℝ} {x : Preimputation N}
    (hx : x ∈ coreSet v) (t : ℝ) :
    cohesionFlow v t x = x :=
  (TauCeti.forall_flowOfLipschitz_eq_self_iff (lipschitzWith_cohesionField v) x).mpr
    (cohesionField_eq_zero_of_mem_coreSet hx) t

/-- The core `C(v)` is invariant under the cohesion flow `cohesionFlow v`. -/
theorem isInvariant_coreSet_cohesionFlow (v : Coalition N → ℝ) :
    IsInvariant (cohesionFlow v) (coreSet v) := by
  intro t x hx
  rw [forall_cohesionFlow_eq_self_of_mem_coreSet hx t]
  exact hx

end CohesionCurvesAndFlow

end Papers.arxiv_2507_02918
