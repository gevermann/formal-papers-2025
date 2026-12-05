module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Engelstein, Ignasi Guillén-Mola,
   "Unique continuation for locally uniformly distributed measures", arXiv:2501.13869,
   https://arxiv.org/abs/2501.13869v2, DOI: https://doi.org/10.1007/s12220-025-01978-6. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_13869.Defs
public import Papers.arxiv_2501_13869.UniformIntegrals
public import Papers.arxiv_2501_13869.MeanCurvature
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.Analysis.Calculus.SecondOrderTaylor

/-!
# Sphere Quadratic Identity and Key Equality for Locally Uniform Measures

Formalizes the second-order Taylor asymptotic estimates, the unit-sphere Hessian/quadratic-form
identity, and the key equality relating the first moment vector $\widetilde{b}_{0, r}$ and the
graph Laplacian $\Delta\varphi(0)$ to the integral of squared normal height
(`arXiv:2501.13869v2`, Section 3.1):

1. **Second-order Taylor little-$o$ expansion**: for $C^2$ maps with $\varphi(0) = 0$ and
   $D\varphi(0) = 0$, $\varphi(x') - \frac{1}{2} D^2\varphi(0)(x', x') = o(\|x'\|^2)$ as
   $x' \to 0$, giving $\varphi(x') = O(\|x'\|^2)$.
2. **Sphere identity (`lemma:equality for every e in sphere`)**: under a local $C^2$ graph chart
   at $0 \in \mathrm{supp}\,\mu$ with horizontal tangent space $\mathbb{R}^k \times \{0\}^m$
   and $0 < r < 1/2$, every unit vector $e \in \mathbb{S}^{k-1}$ satisfies
   $\langle b_{0, r}, (0, D^2\varphi(0)(e, e)) \rangle = 1 - Q_{0, r}((e, 0))$.
3. **Key equality (`lemma:key equality`)**: summing the rescaled sphere identity over the
   standard orthonormal basis of $\mathbb{R}^k$ and applying `uniform_integral_norm_sq` gives
   $\frac{1}{2} \langle \widetilde{b}_{0, r}, (0, \Delta\varphi(0)) \rangle =
   \int_{B(0, r)} \|y''\|^2 \, d\mu(y)$ for all $k \ge 0$ (including $k = 0$).

## Main declarations

- `Papers.arxiv_2501_13869.taylor_second_order_isLittleO`
- `Papers.arxiv_2501_13869.sub_half_fderiv_two_isLittleO_norm_sq`
- `Papers.arxiv_2501_13869.coord_sub_half_fderiv_two_isLittleO_norm_sq`
- `Papers.arxiv_2501_13869.isBigO_norm_sq_of_contDiff_two`
- `Papers.arxiv_2501_13869.isLittleO_norm_of_contDiff_two`
- `Papers.arxiv_2501_13869.inner_bVec_fderiv_two_add_qForm_sub_norm_sq_isLittleO`
- `Papers.arxiv_2501_13869.inner_bVec_fderiv_fderiv_eq`
- `Papers.arxiv_2501_13869.inner_bVec_fderiv_fderiv_eq_of_mem_sphere`
- `Papers.arxiv_2501_13869.sum_bVec_hessian_eq_one_sub_qForm`
- `Papers.arxiv_2501_13869.sum_bVec_hessian_eq_one_sub_qForm_of_mem_sphere`
- `Papers.arxiv_2501_13869.half_inner_bVecTilde_graphLaplacian_eq`
- `Papers.arxiv_2501_13869.key_equality`
- `Papers.arxiv_2501_13869.integral_norm_sq_splitSecond_eq_zero_of_hasVanishingMeanCurvatureAt`
- `Papers.arxiv_2501_13869.sum_integral_splitSecond_sq_eq_zero_of_hasVanishingMeanCurvatureAt`

## Source correspondence (`main.tex`, `arXiv:2501.13869v2`)

- Second-order Taylor expansion at `0` (L591–595):
  `sub_half_fderiv_two_isLittleO_norm_sq`, `coord_sub_half_fderiv_two_isLittleO_norm_sq`.
- Eq. `(e:almostontangentplane)` (L617–620):
  `inner_bVec_fderiv_two_add_qForm_sub_norm_sq_isLittleO`.
- Lemma `lemma:equality for every e in sphere`, Eq. `(eq:equality for every e in sphere)`
  (L585–625): `inner_bVec_fderiv_fderiv_eq`, `inner_bVec_fderiv_fderiv_eq_of_mem_sphere`,
  `sum_bVec_hessian_eq_one_sub_qForm`, `sum_bVec_hessian_eq_one_sub_qForm_of_mem_sphere`.
- Lemma `lemma:key equality` (L540–545, proof L629–643):
  `half_inner_bVecTilde_graphLaplacian_eq`, `key_equality`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_13869

open Asymptotics Filter MeasureTheory Metric Set
open scoped RealInnerProductSpace Topology

section SecondOrderTaylorExpansion

/-- Second-order Fréchet Taylor expansion in little-$o$ form for a $C^2$ map `f : E → F` on a
proper normed space `E` into a complete normed space `F`. -/
theorem taylor_second_order_isLittleO {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} (hf : ContDiff ℝ 2 f) (x : E) :
    (fun h : E ↦ f (x + h) - f x - fderiv ℝ f x h -
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) x h h) =o[𝓝 (0 : E)]
      (fun h : E ↦ ‖h‖ ^ 2) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ0, hδ⟩ := hf.exists_norm_taylorRemainder2_le_of_isCompact isCompact_singleton hc
  refine Filter.Eventually.mono (Metric.ball_mem_nhds (0 : E) hδ0) fun h hh ↦ ?_
  have hh' : ‖h‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hh
  simpa [ContDiff.taylorRemainder2_apply, Real.norm_of_nonneg (sq_nonneg ‖h‖)] using
    hδ x rfl h hh'

/-- Second-order Taylor little-$o$ expansion at `0` for a $C^2$ map $\varphi : E \to F$ with
$\varphi(0) = 0$ and $D\varphi(0) = 0$. -/
theorem sub_half_fderiv_two_isLittleO_norm_sq {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {φ : E → F} (hφ : ContDiff ℝ 2 φ) (hφ0 : φ 0 = 0)
    (hfd : fderiv ℝ φ 0 = 0) :
    (fun x' : E ↦ φ x' - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ φ) 0 x' x') =o[𝓝 (0 : E)]
      (fun x' : E ↦ ‖x'‖ ^ 2) := by
  simpa [hφ0, hfd] using taylor_second_order_isLittleO hφ 0

/-- Coordinatewise second-order Taylor little-$o$ expansion at `0` for a $C^2$ map
$\varphi : \mathbb{R}^k \to \mathbb{R}^m$ with $\varphi(0) = 0$ and $D\varphi(0) = 0$. -/
theorem coord_sub_half_fderiv_two_isLittleO_norm_sq {k m : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (hφ : ContDiff ℝ 2 φ) (hφ0 : φ 0 = 0) (hfd : fderiv ℝ φ 0 = 0) (j : Fin m) :
    (fun x' : EuclideanSpace ℝ (Fin k) ↦
      φ x' j - (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ (fun u ↦ φ u j)) 0 x' x') =o[𝓝 0]
      (fun x' : EuclideanSpace ℝ (Fin k) ↦ ‖x'‖ ^ 2) := by
  have hmain := sub_half_fderiv_two_isLittleO_norm_sq hφ hφ0 hfd
  rw [Asymptotics.isLittleO_iff] at hmain ⊢
  intro c hc
  filter_upwards [hmain hc] with x' hx'
  have hcoord : fderiv ℝ (fderiv ℝ (fun u ↦ φ u j)) 0 x' x' =
      fderiv ℝ (fderiv ℝ φ) 0 x' x' j :=
    fderiv_fderiv_coord_apply hφ.contDiffAt j x' x'
  have hdiff : φ x' j - (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ (fun u ↦ φ u j)) 0 x' x' =
      (φ x' - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ φ) 0 x' x') j := by
    rw [hcoord]
    simp [smul_eq_mul]
  rw [hdiff, Real.norm_eq_abs]
  exact (PiLp.norm_apply_le _ j).trans hx'

/-- Quadratic upper bound near `0` for a $C^2$ map $\varphi : E \to F$ satisfying $\varphi(0) = 0$
and $D\varphi(0) = 0$. -/
theorem isBigO_norm_sq_of_contDiff_two {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {φ : E → F} (hφ : ContDiff ℝ 2 φ) (hφ0 : φ 0 = 0) (hfd : fderiv ℝ φ 0 = 0) :
    φ =O[𝓝 (0 : E)] (fun x' : E ↦ ‖x'‖ ^ 2) := by
  have hquad : (fun x' : E ↦ (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ φ) 0 x' x') =O[𝓝 (0 : E)]
      (fun x' : E ↦ ‖x'‖ ^ 2) := by
    refine Asymptotics.IsBigO.of_bound ((1 / 2 : ℝ) * ‖fderiv ℝ (fderiv ℝ φ) 0‖) ?_
    refine Filter.Eventually.of_forall fun x' ↦ ?_
    have hbilin : ‖fderiv ℝ (fderiv ℝ φ) 0 x' x'‖ ≤
        ‖fderiv ℝ (fderiv ℝ φ) 0‖ * ‖x'‖ ^ 2 := by
      calc
        ‖fderiv ℝ (fderiv ℝ φ) 0 x' x'‖ ≤ ‖fderiv ℝ (fderiv ℝ φ) 0 x'‖ * ‖x'‖ :=
          (fderiv ℝ (fderiv ℝ φ) 0 x').le_opNorm x'
        _ ≤ (‖fderiv ℝ (fderiv ℝ φ) 0‖ * ‖x'‖) * ‖x'‖ :=
          mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ φ) 0).le_opNorm x') (norm_nonneg x')
        _ = ‖fderiv ℝ (fderiv ℝ φ) 0‖ * ‖x'‖ ^ 2 := by ring
    rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
      Real.norm_of_nonneg (sq_nonneg ‖x'‖)]
    calc
      (1 / 2 : ℝ) * ‖fderiv ℝ (fderiv ℝ φ) 0 x' x'‖
        ≤ (1 / 2 : ℝ) * (‖fderiv ℝ (fderiv ℝ φ) 0‖ * ‖x'‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hbilin (by positivity)
      _ = (1 / 2 : ℝ) * ‖fderiv ℝ (fderiv ℝ φ) 0‖ * ‖x'‖ ^ 2 := by ring
  have hsum := (sub_half_fderiv_two_isLittleO_norm_sq hφ hφ0 hfd).isBigO.add hquad
  simpa [sub_add_cancel] using hsum

/-- Little-$o$ bound `φ =o[𝓝 0] (fun x' ↦ ‖x'‖)` when $\varphi$ is $C^2$ with $\varphi(0) = 0$
and $D\varphi(0) = 0$. -/
theorem isLittleO_norm_of_contDiff_two {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {φ : E → F} (hφ : ContDiff ℝ 2 φ) (hφ0 : φ 0 = 0) (hfd : fderiv ℝ φ 0 = 0) :
    φ =o[𝓝 (0 : E)] (fun x' : E ↦ ‖x'‖) := by
  have hsq : (fun x' : E ↦ ‖x'‖ ^ 2) =o[𝓝 (0 : E)] (fun x' : E ↦ ‖x'‖) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    refine Filter.Eventually.mono (Metric.ball_mem_nhds (0 : E) hc) fun x' hx' ↦ ?_
    have hx'_lt : ‖x'‖ < c := by simpa [Metric.mem_ball, dist_zero_right] using hx'
    rw [Real.norm_of_nonneg (sq_nonneg ‖x'‖), Real.norm_of_nonneg (norm_nonneg x'), sq]
    exact mul_le_mul_of_nonneg_right hx'_lt.le (norm_nonneg x')
  exact (isBigO_norm_sq_of_contDiff_two hφ hφ0 hfd).trans_isLittleO hsq

end SecondOrderTaylorExpansion

section QuadraticFormAndMomentHelpers

/-- Quadratic homogeneity of the unnormalized second moment form `qFormTilde`. -/
theorem qFormTilde_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (z : E) (r c : ℝ) (x : E) :
    qFormTilde μ z r (c • x) = c ^ 2 * qFormTilde μ z r x := by
  rw [qFormTilde_apply, qFormTilde_apply, ← integral_const_mul]
  congr 1
  ext y
  rw [real_inner_smul_left]
  ring

/-- Quadratic homogeneity of the normalized second moment form `qForm`. -/
theorem qForm_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (k : ℕ) (μ : Measure E) (z : E) (r c : ℝ) (x : E) :
    qForm k μ z r (c • x) = c ^ 2 * qForm k μ z r x := by
  rw [qForm_apply, qForm_apply, qFormTilde_smul]
  ring

/-- Evaluation of `qFormTilde μ 0 r` on the `i`-th horizontal basis vector equals the second
moment of the `i`-th tangential coordinate on `Metric.ball 0 r`. -/
theorem qFormTilde_ambientPair_single_zero {k m n : ℕ} (hkm : k + m = n + 1)
    (μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))) (r : ℝ) (i : Fin k) :
    qFormTilde μ 0 r (ambientPair hkm (EuclideanSpace.single i (1 : ℝ), 0)) =
      ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r, (splitFirst hkm y i) ^ 2 ∂μ := by
  rw [qFormTilde_apply]
  refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun y _ ↦ ?_
  dsimp only
  rw [sub_zero, inner_eq_split hkm, splitFirst_ambientPair, splitSecond_ambientPair,
    inner_zero_left, add_zero, EuclideanSpace.inner_single_left, map_one, one_mul]

/-- Integrability of `y ↦ (splitFirst hkm y i) ^ 2` on `Metric.ball 0 r` for a locally
`k`-uniform measure. -/
theorem integrableOn_sq_splitFirst_coord_ball {k m n : ℕ} (hkm : k + m = n + 1)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : IsLocallyUniformMeasure k μ)
    (hz : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ μ.support) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (i : Fin k) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ (splitFirst hkm y i) ^ 2)
      (Metric.ball 0 r) μ := by
  have heq : (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ (splitFirst hkm y i) ^ 2) =
      fun y ↦ ⟪ambientPair hkm (EuclideanSpace.single i (1 : ℝ), 0), y - 0⟫ ^ 2 := by
    ext y
    rw [sub_zero, inner_eq_split hkm, splitFirst_ambientPair, splitSecond_ambientPair,
      inner_zero_left, add_zero, EuclideanSpace.inner_single_left, map_one, one_mul]
  rw [heq]
  exact integrableOn_sq_inner_ball hμ hz hr0 hr1 _

/-- Integrability of `y ↦ (splitSecond hkm y j) ^ 2` on `Metric.ball 0 r` for a locally
`k`-uniform measure. -/
theorem integrableOn_sq_splitSecond_coord_ball {k m n : ℕ} (hkm : k + m = n + 1)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : IsLocallyUniformMeasure k μ)
    (hz : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ μ.support) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (j : Fin m) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ (splitSecond hkm y j) ^ 2)
      (Metric.ball 0 r) μ := by
  have heq : (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ (splitSecond hkm y j) ^ 2) =
      fun y ↦ ⟪ambientPair hkm (0, EuclideanSpace.single j (1 : ℝ)), y - 0⟫ ^ 2 := by
    ext y
    rw [sub_zero, inner_eq_split hkm, splitFirst_ambientPair, splitSecond_ambientPair,
      inner_zero_left, zero_add, EuclideanSpace.inner_single_left, map_one, one_mul]
  rw [heq]
  exact integrableOn_sq_inner_ball hμ hz hr0 hr1 _

/-- Integrability of `y ↦ ‖splitFirst hkm y‖ ^ 2` on `Metric.ball 0 r` for a locally
`k`-uniform measure. -/
theorem integrableOn_norm_sq_splitFirst_ball {k m n : ℕ} (hkm : k + m = n + 1)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : IsLocallyUniformMeasure k μ)
    (hz : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ μ.support) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖splitFirst hkm y‖ ^ 2)
      (Metric.ball 0 r) μ := by
  have heq : (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖splitFirst hkm y‖ ^ 2) =
      fun y ↦ ∑ i : Fin k, (splitFirst hkm y i) ^ 2 := by
    ext y
    exact EuclideanSpace.real_norm_sq_eq _
  rw [heq]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrableOn_sq_splitFirst_coord_ball hkm hμ hz hr0 hr1 i

/-- Integrability of `y ↦ ‖splitSecond hkm y‖ ^ 2` on `Metric.ball 0 r` for a locally
`k`-uniform measure. -/
theorem integrableOn_norm_sq_splitSecond_ball {k m n : ℕ} (hkm : k + m = n + 1)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : IsLocallyUniformMeasure k μ)
    (hz : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ μ.support) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖splitSecond hkm y‖ ^ 2)
      (Metric.ball 0 r) μ := by
  have heq : (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖splitSecond hkm y‖ ^ 2) =
      fun y ↦ ∑ j : Fin m, (splitSecond hkm y j) ^ 2 := by
    ext y
    exact EuclideanSpace.real_norm_sq_eq _
  rw [heq]
  exact integrable_finsetSum Finset.univ fun j _ ↦
    integrableOn_sq_splitSecond_coord_ball hkm hμ hz hr0 hr1 j

private lemma norm_ambientPair_zero_right {k m N : ℕ} (hkm : k + m = N)
    (x' : EuclideanSpace ℝ (Fin k)) :
    ‖ambientPair hkm (x', (0 : EuclideanSpace ℝ (Fin m)))‖ = ‖x'‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_ambientPair, norm_zero, zero_pow two_ne_zero, add_zero]

private lemma norm_ambientPair_zero_left {k m N : ℕ} (hkm : k + m = N)
    (y' : EuclideanSpace ℝ (Fin m)) :
    ‖ambientPair hkm ((0 : EuclideanSpace ℝ (Fin k)), y')‖ = ‖y'‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_ambientPair, norm_zero, zero_pow two_ne_zero, zero_add]

private lemma qForm_graphImmersionCodim_sub_horizontal_abs_le {k m n : ℕ} (hkm : k + m = n + 1)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : IsLocallyUniformMeasure k μ)
    (hz : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ μ.support) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m))
    (x' : EuclideanSpace ℝ (Fin k)) :
    |qForm k μ 0 r (graphImmersionCodim hkm φ x') -
        qForm k μ 0 r (ambientPair hkm (x', 0))| ≤
      (k + 2 : ℝ) * (2 * ‖x'‖ * ‖φ x'‖ + ‖φ x'‖ ^ 2) := by
  let x := graphImmersionCodim hkm φ x'
  let u := ambientPair hkm (x', 0)
  let v := ambientPair hkm (0, φ x')
  have hx_eq : x = u + v := by
    dsimp only [x, u, v]
    rw [graphImmersionCodim_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hint_x := integrableOn_sq_inner_ball hμ hz hr0 hr1 x
  have hint_u := integrableOn_sq_inner_ball hμ hz hr0 hr1 u
  have htilde_diff :
      qFormTilde μ 0 r x - qFormTilde μ 0 r u =
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r,
          (2 * ⟪u, y⟫ * ⟪v, y⟫ + ⟪v, y⟫ ^ 2) ∂μ := by
    rw [qFormTilde_apply, qFormTilde_apply, ← integral_sub hint_x hint_u]
    refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun y _ ↦ ?_
    rw [sub_zero, hx_eq, inner_add_left]
    ring
  have hbd : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r,
      ‖2 * ⟪u, y⟫ * ⟪v, y⟫ + ⟪v, y⟫ ^ 2‖ ≤
        r ^ 2 * (2 * ‖x'‖ * ‖φ x'‖ + ‖φ x'‖ ^ 2) := by
    intro y hy
    have hy_lt : ‖y‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hy
    have hu_bd : |⟪u, y⟫| ≤ ‖x'‖ * r := by
      calc
        |⟪u, y⟫| ≤ ‖u‖ * ‖y‖ := abs_real_inner_le_norm u y
        _ = ‖x'‖ * ‖y‖ := by rw [norm_ambientPair_zero_right hkm x']
        _ ≤ ‖x'‖ * r := mul_le_mul_of_nonneg_left hy_lt.le (norm_nonneg x')
    have hv_bd : |⟪v, y⟫| ≤ ‖φ x'‖ * r := by
      calc
        |⟪v, y⟫| ≤ ‖v‖ * ‖y‖ := abs_real_inner_le_norm v y
        _ = ‖φ x'‖ * ‖y‖ := by rw [norm_ambientPair_zero_left hkm (φ x')]
        _ ≤ ‖φ x'‖ * r := mul_le_mul_of_nonneg_left hy_lt.le (norm_nonneg (φ x'))
    rw [Real.norm_eq_abs]
    calc
      |2 * ⟪u, y⟫ * ⟪v, y⟫ + ⟪v, y⟫ ^ 2|
        ≤ |2 * ⟪u, y⟫ * ⟪v, y⟫| + |⟪v, y⟫ ^ 2| := abs_add_le _ _
      _ = 2 * |⟪u, y⟫| * |⟪v, y⟫| + |⟪v, y⟫| ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
      _ ≤ 2 * (‖x'‖ * r) * (‖φ x'‖ * r) + (‖φ x'‖ * r) ^ 2 := by gcongr
      _ = r ^ 2 * (2 * ‖x'‖ * ‖φ x'‖ + ‖φ x'‖ ^ 2) := by ring
  have hnorm_tilde :
      |qFormTilde μ 0 r x - qFormTilde μ 0 r u| ≤
        (r ^ 2 * (2 * ‖x'‖ * ‖φ x'‖ + ‖φ x'‖ ^ 2)) * (ballVolume k * r ^ k) := by
    have hle := norm_setIntegral_le_of_norm_le_const (measure_ball_lt_top hμ hz hr0 hr1) hbd
    rw [Real.norm_eq_abs, ← htilde_diff, measureReal_ball_eq hμ hz hr0 hr1] at hle
    exact hle
  have hcoef_nn : 0 ≤ (k + 2 : ℝ) / (ballVolume k * r ^ (k + 2)) := by
    have := (ballVolume_pos k).le
    positivity
  rw [qForm_apply, qForm_apply, ← mul_sub, abs_mul, abs_of_nonneg hcoef_nn]
  calc
    ((k + 2 : ℝ) / (ballVolume k * r ^ (k + 2))) * |qFormTilde μ 0 r x - qFormTilde μ 0 r u|
      ≤ ((k + 2 : ℝ) / (ballVolume k * r ^ (k + 2))) *
          ((r ^ 2 * (2 * ‖x'‖ * ‖φ x'‖ + ‖φ x'‖ ^ 2)) * (ballVolume k * r ^ k)) :=
        mul_le_mul_of_nonneg_left hnorm_tilde hcoef_nn
    _ = (k + 2 : ℝ) * (2 * ‖x'‖ * ‖φ x'‖ + ‖φ x'‖ ^ 2) := by
        have hw : ballVolume k ≠ 0 := ballVolume_ne_zero k
        have hrk : r ^ k ≠ 0 := (pow_pos hr0 k).ne'
        have hr2 : r ^ 2 ≠ 0 := (pow_pos hr0 2).ne'
        rw [show r ^ (k + 2) = r ^ k * r ^ 2 by ring]
        field_simp [hw, hrk, hr2]

end QuadraticFormAndMomentHelpers

section EqualityForEveryEInSphere

/-- Asymptotic expansion along the horizontal tangent plane at `0` (`e:almostontangentplane`):
$\langle b_{0, r}, (0, D^2\varphi(0)(x', x')) \rangle + Q_{0, r}((x', 0)) - \|x'\|^2 =
o(\|x'\|^2)$ as $x' \to 0$. -/
theorem inner_bVec_fderiv_two_add_qForm_sub_norm_sq_isLittleO {k m n : ℕ} (hkm : k + m = n + 1)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : IsLocallyUniformMeasure k μ)
    (hz : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ μ.support)
    {r₀ r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (hgraph : IsLocallyC2GraphAt hkm μ.support r₀ φ) :
    (fun x' : EuclideanSpace ℝ (Fin k) ↦
      ⟪bVec k μ 0 r, ambientPair hkm (0, fderiv ℝ (fderiv ℝ φ) 0 x' x')⟫ +
        qForm k μ 0 r (ambientPair hkm (x', 0)) - ‖x'‖ ^ 2) =o[𝓝 (0 : EuclideanSpace ℝ (Fin k))]
      (fun x' : EuclideanSpace ℝ (Fin k) ↦ ‖x'‖ ^ 2) := by
  rcases (isLocallyC2GraphAt_iff hkm).mp hgraph with ⟨hr₀, hC2, hφ0, hfd, hset⟩
  have horth := splitFirst_bVec_eq_zero hkm hμ hz hr0 hr1 hgraph
  obtain ⟨C, hC_pos, hDKT⟩ := inequality_bVec_qForm_modulus hμ
  have hφ_bigO := isBigO_norm_sq_of_contDiff_two hC2 hφ0 hfd
  have hφ_littleO := isLittleO_norm_of_contDiff_two hC2 hφ0 hfd
  have hdiff_cont : Continuous (graphImmersionCodim hkm φ) := by
    have hcont : Continuous φ := hC2.continuous
    rw [graphImmersionCodim_def]
    fun_prop
  have h0_img : graphImmersionCodim hkm φ 0 = 0 := by
    rw [graphImmersionCodim_apply, hφ0, Prod.mk_zero_zero, map_zero]
  have h_ball_r0 : ∀ᶠ x' in 𝓝 (0 : EuclideanSpace ℝ (Fin k)),
      graphImmersionCodim hkm φ x' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r₀ :=
    hdiff_cont.continuousAt.tendsto (by rw [h0_img]; exact Metric.ball_mem_nhds 0 hr₀)
  have h_ball_r2 : ∀ᶠ x' in 𝓝 (0 : EuclideanSpace ℝ (Fin k)),
      graphImmersionCodim hkm φ x' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (r / 2) :=
    hdiff_cont.continuousAt.tendsto
      (by rw [h0_img]; exact Metric.ball_mem_nhds 0 (by positivity))
  have h_φ_le_norm : ∀ᶠ x' in 𝓝 (0 : EuclideanSpace ℝ (Fin k)), ‖φ x'‖ ≤ ‖x'‖ := by
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hφ_littleO.eventuallyLE
  have h_dkt_o : (fun x' : EuclideanSpace ℝ (Fin k) ↦
      ⟪(2 : ℝ) • bVec k μ 0 r, graphImmersionCodim hkm φ x'⟫ +
        qForm k μ 0 r (graphImmersionCodim hkm φ x') -
        ‖graphImmersionCodim hkm φ x'‖ ^ 2) =o[𝓝 (0 : EuclideanSpace ℝ (Fin k))]
      (fun x' : EuclideanSpace ℝ (Fin k) ↦ ‖x'‖ ^ 2) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hball_eps : ∀ᶠ x' in 𝓝 (0 : EuclideanSpace ℝ (Fin k)),
        ‖x'‖ < c * r / (8 * C) := by
      have hc' : 0 < c * r / (8 * C) := by positivity
      refine Filter.Eventually.mono (Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin k)) hc')
        fun x' hx' ↦ ?_
      simpa [Metric.mem_ball, dist_zero_right] using hx'
    filter_upwards [h_ball_r0, h_ball_r2, h_φ_le_norm, hball_eps] with x' hx0 hxr2 hφle hxeps
    have hx_supp : graphImmersionCodim hkm φ x' ∈ μ.support := by
      have hin : graphImmersionCodim hkm φ x' ∈
          Set.range (graphImmersionCodim hkm φ) ∩
            Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r₀ := ⟨⟨x', rfl⟩, hx0⟩
      rw [← hset] at hin
      exact hin.1
    have hdk := hDKT hz hr0 hr1 ⟨hx_supp, hxr2⟩
    rw [sub_zero] at hdk
    have hx_norm_le : ‖graphImmersionCodim hkm φ x'‖ ≤ 2 * ‖x'‖ := by
      have hsq : ‖graphImmersionCodim hkm φ x'‖ ^ 2 ≤ (2 * ‖x'‖) ^ 2 := by
        rw [graphImmersionCodim_apply, norm_sq_ambientPair]
        have hφsq : ‖φ x'‖ ^ 2 ≤ ‖x'‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hφle 2
        nlinarith [sq_nonneg ‖x'‖]
      exact le_of_sq_le_sq hsq (by positivity)
    have hx3_le : ‖graphImmersionCodim hkm φ x'‖ ^ 3 ≤ 8 * ‖x'‖ ^ 3 := by
      calc
        ‖graphImmersionCodim hkm φ x'‖ ^ 3 ≤ (2 * ‖x'‖) ^ 3 :=
          pow_le_pow_left₀ (norm_nonneg _) hx_norm_le 3
        _ = 8 * ‖x'‖ ^ 3 := by ring
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg ‖x'‖)]
    calc
      |⟪(2 : ℝ) • bVec k μ 0 r, graphImmersionCodim hkm φ x'⟫ +
          qForm k μ 0 r (graphImmersionCodim hkm φ x') -
          ‖graphImmersionCodim hkm φ x'‖ ^ 2|
        ≤ C * (‖graphImmersionCodim hkm φ x'‖ ^ 3 / r) := hdk
      _ ≤ C * (8 * ‖x'‖ ^ 3 / r) := by gcongr
      _ = (8 * C / r * ‖x'‖) * ‖x'‖ ^ 2 := by ring
      _ ≤ c * ‖x'‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ‖x'‖)
          calc
            8 * C / r * ‖x'‖ ≤ 8 * C / r * (c * r / (8 * C)) :=
              mul_le_mul_of_nonneg_left hxeps.le (by positivity)
            _ = c := by
                have hCne : C ≠ 0 := hC_pos.ne'
                have hrne : r ≠ 0 := hr0.ne'
                field_simp [hCne, hrne]
  have hb_o : (fun x' : EuclideanSpace ℝ (Fin k) ↦
      ⟪(2 : ℝ) • bVec k μ 0 r, graphImmersionCodim hkm φ x'⟫ -
        ⟪bVec k μ 0 r, ambientPair hkm (0, fderiv ℝ (fderiv ℝ φ) 0 x' x')⟫) =o[𝓝 0]
      (fun x' : EuclideanSpace ℝ (Fin k) ↦ ‖x'‖ ^ 2) := by
    have htay := sub_half_fderiv_two_isLittleO_norm_sq hC2 hφ0 hfd
    rw [Asymptotics.isLittleO_iff] at htay ⊢
    intro c hc
    let B : ℝ := 2 * ‖bVec k μ 0 r‖ + 1
    have hB : 0 < B := by positivity
    filter_upwards [htay (show 0 < c / B by positivity)] with x' hx'
    have hsub_eq :
        ⟪(2 : ℝ) • bVec k μ 0 r, graphImmersionCodim hkm φ x'⟫ -
            ⟪bVec k μ 0 r, ambientPair hkm (0, fderiv ℝ (fderiv ℝ φ) 0 x' x')⟫ =
          2 * ⟪bVec k μ 0 r,
            ambientPair hkm (0, φ x' - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ φ) 0 x' x')⟫ := by
      have h1 : ⟪(2 : ℝ) • bVec k μ 0 r, graphImmersionCodim hkm φ x'⟫ =
          2 * ⟪bVec k μ 0 r, ambientPair hkm (0, φ x')⟫ := by
        rw [graphImmersionCodim_apply, real_inner_smul_left]
        simp only [inner_eq_split hkm, splitFirst_ambientPair, splitSecond_ambientPair, horth,
          inner_zero_left, zero_add]
      have h2 : ⟪bVec k μ 0 r, ambientPair hkm (0, fderiv ℝ (fderiv ℝ φ) 0 x' x')⟫ =
          2 * ⟪bVec k μ 0 r,
            ambientPair hkm (0, (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ φ) 0 x' x')⟫ := by
        have hmap : ambientPair hkm (0, fderiv ℝ (fderiv ℝ φ) 0 x' x') =
            (2 : ℝ) • ambientPair hkm (0, (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ φ) 0 x' x') := by
          rw [← map_smul, Prod.smul_mk, smul_zero, smul_smul]
          norm_num
        rw [hmap, real_inner_smul_right]
      rw [h1, h2, ← mul_sub, ← inner_sub_right, ← map_sub, Prod.mk_sub_mk, sub_zero]
    rw [hsub_eq, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.norm_of_nonneg (sq_nonneg ‖x'‖)]
    rw [Real.norm_of_nonneg (sq_nonneg ‖x'‖)] at hx'
    calc
      2 * |⟪bVec k μ 0 r,
          ambientPair hkm (0, φ x' - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ φ) 0 x' x')⟫|
        ≤ 2 * (‖bVec k μ 0 r‖ *
            ‖ambientPair hkm (0, φ x' - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ φ) 0 x' x')‖) := by
          gcongr; exact abs_real_inner_le_norm _ _
      _ = (2 * ‖bVec k μ 0 r‖) * ‖φ x' - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ φ) 0 x' x'‖ := by
          rw [norm_ambientPair_zero_left, mul_assoc]
      _ ≤ B * ((c / B) * ‖x'‖ ^ 2) := by
          refine mul_le_mul (by linarith) hx' (norm_nonneg _) hB.le
      _ = c * ‖x'‖ ^ 2 := by have hBne : B ≠ 0 := hB.ne'; field_simp [hBne]
  have hq_o : (fun x' : EuclideanSpace ℝ (Fin k) ↦
      qForm k μ 0 r (graphImmersionCodim hkm φ x') -
        qForm k μ 0 r (ambientPair hkm (x', 0))) =o[𝓝 (0 : EuclideanSpace ℝ (Fin k))]
      (fun x' : EuclideanSpace ℝ (Fin k) ↦ ‖x'‖ ^ 2) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨M, hM_pos, hM⟩ := Asymptotics.isBigO_iff'.mp hφ_bigO
    let K : ℝ := (k + 2 : ℝ) * (2 * M + M ^ 2)
    have hK_pos : 0 < K := by positivity
    have hball_M : ∀ᶠ x' in 𝓝 (0 : EuclideanSpace ℝ (Fin k)), ‖x'‖ ≤ 1 ∧ ‖x'‖ ≤ c / K := by
      have hmin : 0 < min (1 : ℝ) (c / K) := lt_min one_pos (by positivity)
      refine Filter.Eventually.mono (Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin k)) hmin)
        fun x' hx' ↦ ?_
      have hx'_lt : ‖x'‖ < min (1 : ℝ) (c / K) := by
        simpa [Metric.mem_ball, dist_zero_right] using hx'
      exact ⟨hx'_lt.le.trans (min_le_left _ _), hx'_lt.le.trans (min_le_right _ _)⟩
    filter_upwards [hM, hball_M] with x' hφM ⟨hx1, hxK⟩
    rw [Real.norm_of_nonneg (sq_nonneg ‖x'‖)] at hφM ⊢
    rw [Real.norm_eq_abs]
    have hdiff := qForm_graphImmersionCodim_sub_horizontal_abs_le hkm hμ hz hr0 (by linarith) φ x'
    have hterm1 : 2 * ‖x'‖ * ‖φ x'‖ ≤ 2 * M * ‖x'‖ ^ 3 := by
      calc
        2 * ‖x'‖ * ‖φ x'‖ ≤ 2 * ‖x'‖ * (M * ‖x'‖ ^ 2) := by gcongr
        _ = 2 * M * ‖x'‖ ^ 3 := by ring
    have hterm2 : ‖φ x'‖ ^ 2 ≤ M ^ 2 * ‖x'‖ ^ 4 := by
      calc
        ‖φ x'‖ ^ 2 ≤ (M * ‖x'‖ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hφM 2
        _ = M ^ 2 * ‖x'‖ ^ 4 := by ring
    have hx4_le : ‖x'‖ ^ 4 ≤ ‖x'‖ ^ 3 := by
      calc
        ‖x'‖ ^ 4 = ‖x'‖ * ‖x'‖ ^ 3 := by ring
        _ ≤ 1 * ‖x'‖ ^ 3 := mul_le_mul_of_nonneg_right hx1 (pow_nonneg (norm_nonneg _) 3)
        _ = ‖x'‖ ^ 3 := one_mul _
    calc
      |qForm k μ 0 r (graphImmersionCodim hkm φ x') - qForm k μ 0 r (ambientPair hkm (x', 0))|
        ≤ (k + 2 : ℝ) * (2 * ‖x'‖ * ‖φ x'‖ + ‖φ x'‖ ^ 2) := hdiff
      _ ≤ (k + 2 : ℝ) * (2 * M * ‖x'‖ ^ 3 + M ^ 2 * ‖x'‖ ^ 4) := by gcongr
      _ ≤ (k + 2 : ℝ) * (2 * M * ‖x'‖ ^ 3 + M ^ 2 * ‖x'‖ ^ 3) := by gcongr
      _ = (K * ‖x'‖) * ‖x'‖ ^ 2 := by dsimp only [K]; ring
      _ ≤ (K * (c / K)) * ‖x'‖ ^ 2 := by gcongr
      _ = c * ‖x'‖ ^ 2 := by have hKne : K ≠ 0 := hK_pos.ne'; field_simp [hKne]
  have hnorm_o : (fun x' : EuclideanSpace ℝ (Fin k) ↦
      ‖graphImmersionCodim hkm φ x'‖ ^ 2 - ‖x'‖ ^ 2) =o[𝓝 (0 : EuclideanSpace ℝ (Fin k))]
      (fun x' : EuclideanSpace ℝ (Fin k) ↦ ‖x'‖ ^ 2) := by
    have hsq_eq : (fun x' : EuclideanSpace ℝ (Fin k) ↦
        ‖graphImmersionCodim hkm φ x'‖ ^ 2 - ‖x'‖ ^ 2) = fun x' ↦ ‖φ x'‖ ^ 2 := by
      ext x'
      rw [graphImmersionCodim_apply, norm_sq_ambientPair]
      ring
    rw [hsq_eq, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨M, hM_pos, hM⟩ := Asymptotics.isBigO_iff'.mp hφ_bigO
    have hball_M : ∀ᶠ x' in 𝓝 (0 : EuclideanSpace ℝ (Fin k)), ‖x'‖ ^ 2 ≤ c / M ^ 2 := by
      have hsqrt : 0 < Real.sqrt (c / M ^ 2) := Real.sqrt_pos.mpr (by positivity)
      refine Filter.Eventually.mono (Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin k)) hsqrt)
        fun x' hx' ↦ ?_
      have hx'_lt : ‖x'‖ < Real.sqrt (c / M ^ 2) := by
        simpa [Metric.mem_ball, dist_zero_right] using hx'
      have hsq_lt : ‖x'‖ ^ 2 < (Real.sqrt (c / M ^ 2)) ^ 2 :=
        pow_lt_pow_left₀ hx'_lt (norm_nonneg _) two_ne_zero
      rw [Real.sq_sqrt (by positivity)] at hsq_lt
      exact hsq_lt.le
    filter_upwards [hM, hball_M] with x' hφM hx_sq
    rw [Real.norm_of_nonneg (sq_nonneg ‖x'‖)] at hφM ⊢
    rw [Real.norm_of_nonneg (sq_nonneg ‖φ x'‖)]
    calc
      ‖φ x'‖ ^ 2 ≤ (M * ‖x'‖ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hφM 2
      _ = (M ^ 2 * ‖x'‖ ^ 2) * ‖x'‖ ^ 2 := by ring
      _ ≤ (M ^ 2 * (c / M ^ 2)) * ‖x'‖ ^ 2 := by gcongr
      _ = c * ‖x'‖ ^ 2 := by have hMne : M ≠ 0 := hM_pos.ne'; field_simp [hMne]
  have hcomb := ((h_dkt_o.sub hb_o).sub hq_o).add hnorm_o
  refine hcomb.congr_left fun x' ↦ ?_
  ring

/-- Unit-sphere Hessian and quadratic-form identity (`lemma:equality for every e in sphere`,
vector form): under `IsLocallyC2GraphAt hkm μ.support r₀ φ`, $0 \in \mathrm{supp}\,\mu$,
$0 < r < 1/2$, and $\|e\| = 1$,
$\langle b_{0, r}, (0, D^2\varphi(0)(e, e)) \rangle = 1 - Q_{0, r}((e, 0))$. -/
theorem inner_bVec_fderiv_fderiv_eq {k m n : ℕ} (hkm : k + m = n + 1)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : IsLocallyUniformMeasure k μ)
    (hz : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ μ.support)
    {r₀ r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (hgraph : IsLocallyC2GraphAt hkm μ.support r₀ φ)
    {e : EuclideanSpace ℝ (Fin k)} (he : ‖e‖ = 1) :
    ⟪bVec k μ 0 r, ambientPair hkm (0, fderiv ℝ (fderiv ℝ φ) 0 e e)⟫ =
      1 - qForm k μ 0 r (ambientPair hkm (e, 0)) := by
  let L : ℝ := ⟪bVec k μ 0 r, ambientPair hkm (0, fderiv ℝ (fderiv ℝ φ) 0 e e)⟫ +
    qForm k μ 0 r (ambientPair hkm (e, 0)) - 1
  suffices hL : L = 0 by linarith [show L = _ from rfl]
  have ho := inner_bVec_fderiv_two_add_qForm_sub_norm_sq_isLittleO hkm hμ hz hr0 hr1 hgraph
  rw [Asymptotics.isLittleO_iff] at ho
  have h_abs_le : ∀ δ > 0, |L| ≤ δ := by
    intro δ hδ
    have htend : Tendsto (fun ε : ℝ ↦ ε • e) (𝓝[>] 0) (𝓝 (0 : EuclideanSpace ℝ (Fin k))) := by
      have hc : Continuous (fun ε : ℝ ↦ ε • e) := continuous_id.smul continuous_const
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |L| * ε ^ 2 ≤ δ * ε ^ 2 := by
      filter_upwards [htend.eventually (ho hδ), self_mem_nhdsWithin] with ε hε hε0
      have hscale :
          ⟪bVec k μ 0 r, ambientPair hkm (0, fderiv ℝ (fderiv ℝ φ) 0 (ε • e) (ε • e))⟫ +
              qForm k μ 0 r (ambientPair hkm (ε • e, 0)) - ‖ε • e‖ ^ 2 =
            ε ^ 2 * L := by
        have hhess :
            ⟪bVec k μ 0 r, ambientPair hkm (0, fderiv ℝ (fderiv ℝ φ) 0 (ε • e) (ε • e))⟫ =
              ε ^ 2 * ⟪bVec k μ 0 r, ambientPair hkm (0, fderiv ℝ (fderiv ℝ φ) 0 e e)⟫ := by
          have h1 : fderiv ℝ (fderiv ℝ φ) 0 (ε • e) (ε • e) =
              ε ^ 2 • fderiv ℝ (fderiv ℝ φ) 0 e e := by
            rw [map_smul, map_smul, smul_apply, smul_smul, sq]
          have h2 : ambientPair hkm (0, ε ^ 2 • fderiv ℝ (fderiv ℝ φ) 0 e e) =
              ε ^ 2 • ambientPair hkm (0, fderiv ℝ (fderiv ℝ φ) 0 e e) := by
            have hm := (ambientPair hkm).map_smul (ε ^ 2) (0, fderiv ℝ (fderiv ℝ φ) 0 e e)
            simpa only [Prod.smul_mk, smul_zero] using hm
          rw [h1, h2, real_inner_smul_right]
        have hq : qForm k μ 0 r (ambientPair hkm (ε • e, 0)) =
            ε ^ 2 * qForm k μ 0 r (ambientPair hkm (e, 0)) := by
          have h2 : ambientPair hkm (ε • e, 0) = ε • ambientPair hkm (e, 0) := by
            have hm := (ambientPair hkm).map_smul ε (e, (0 : EuclideanSpace ℝ (Fin m)))
            simpa only [Prod.smul_mk, smul_zero] using hm
          rw [h2, qForm_smul]
        have hn : ‖ε • e‖ ^ 2 = ε ^ 2 := by
          rw [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
        rw [hhess, hq, hn]
        dsimp only [L]
        ring
      have hε_norm : ‖‖ε • e‖ ^ 2‖ = ε ^ 2 := by
        simp [norm_smul, he]
      rw [hscale, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ε), hε_norm,
        mul_comm (ε ^ 2) |L|] at hε
      exact hε
    obtain ⟨ε, hε_le, hε_pos⟩ := (hev.and self_mem_nhdsWithin).exists
    exact le_of_mul_le_mul_right hε_le (sq_pos_of_pos hε_pos)
  by_contra hne
  have hpos : 0 < |L| / 2 := div_pos (abs_pos.mpr hne) two_pos
  linarith [h_abs_le (|L| / 2) hpos]

/-- Unit-sphere Hessian and quadratic-form identity (`lemma:equality for every e in sphere`,
metric-sphere form) for `e ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1`. -/
theorem inner_bVec_fderiv_fderiv_eq_of_mem_sphere {k m n : ℕ} (hkm : k + m = n + 1)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : IsLocallyUniformMeasure k μ)
    (hz : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ μ.support)
    {r₀ r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (hgraph : IsLocallyC2GraphAt hkm μ.support r₀ φ)
    {e : EuclideanSpace ℝ (Fin k)} (he : e ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    ⟪bVec k μ 0 r, ambientPair hkm (0, fderiv ℝ (fderiv ℝ φ) 0 e e)⟫ =
      1 - qForm k μ 0 r (ambientPair hkm (e, 0)) :=
  inner_bVec_fderiv_fderiv_eq hkm hμ hz hr0 hr1 hgraph
    (by simpa [Metric.mem_sphere, dist_zero_right] using he)

/-- Coordinate form of `lemma:equality for every e in sphere`: for every unit vector `e` in
$\mathbb{R}^k$,
$\sum_{j} b_{0, r}^{\,k+j} \langle \nabla^2\varphi_j(0) e, e \rangle = 1 - Q_{0, r}((e, 0))$. -/
theorem sum_bVec_hessian_eq_one_sub_qForm {k m n : ℕ} (hkm : k + m = n + 1)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : IsLocallyUniformMeasure k μ)
    (hz : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ μ.support)
    {r₀ r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (hgraph : IsLocallyC2GraphAt hkm μ.support r₀ φ)
    {e : EuclideanSpace ℝ (Fin k)} (he : ‖e‖ = 1) :
    ∑ j : Fin m, bVec k μ 0 r (finSumEquivOfEq hkm (Sum.inr j)) *
        fderiv ℝ (fderiv ℝ (fun u ↦ φ u j)) 0 e e =
      1 - qForm k μ 0 r (ambientPair hkm (e, 0)) := by
  have hC2 := ((isLocallyC2GraphAt_iff hkm).mp hgraph).2.1
  rw [← inner_bVec_fderiv_fderiv_eq hkm hμ hz hr0 hr1 hgraph he, inner_eq_split hkm,
    splitFirst_ambientPair, splitSecond_ambientPair, inner_zero_right, zero_add,
    PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [splitSecond_apply, fderiv_fderiv_coord_apply hC2.contDiffAt j e e, RCLike.inner_apply]
  simp [mul_comm]

/-- Coordinate form of `lemma:equality for every e in sphere` for
`e ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1`. -/
theorem sum_bVec_hessian_eq_one_sub_qForm_of_mem_sphere {k m n : ℕ} (hkm : k + m = n + 1)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : IsLocallyUniformMeasure k μ)
    (hz : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ μ.support)
    {r₀ r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (hgraph : IsLocallyC2GraphAt hkm μ.support r₀ φ)
    {e : EuclideanSpace ℝ (Fin k)} (he : e ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    ∑ j : Fin m, bVec k μ 0 r (finSumEquivOfEq hkm (Sum.inr j)) *
        fderiv ℝ (fderiv ℝ (fun u ↦ φ u j)) 0 e e =
      1 - qForm k μ 0 r (ambientPair hkm (e, 0)) :=
  sum_bVec_hessian_eq_one_sub_qForm hkm hμ hz hr0 hr1 hgraph
    (by simpa [Metric.mem_sphere, dist_zero_right] using he)

end EqualityForEveryEInSphere

section KeyEquality

/-- Vector form of the key identity (`lemma:key equality`): under `IsLocallyC2GraphAt hkm
μ.support r₀ φ`, $0 \in \mathrm{supp}\,\mu$, and $0 < r < 1/2$,
$\frac{1}{2} \langle \widetilde{b}_{0, r}, (0, \Delta\varphi(0)) \rangle =
\int_{B(0, r)} \|y''\|^2 \, d\mu(y)$, valid for all $k \ge 0$ (including $k = 0$). -/
theorem half_inner_bVecTilde_graphLaplacian_eq {k m n : ℕ} (hkm : k + m = n + 1)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : IsLocallyUniformMeasure k μ)
    (hz : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ μ.support)
    {r₀ r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (hgraph : IsLocallyC2GraphAt hkm μ.support r₀ φ) :
    (1 / 2 : ℝ) * ⟪bVecTilde μ 0 r, ambientPair hkm (0, graphLaplacian φ 0)⟫ =
      ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r, ‖splitSecond hkm y‖ ^ 2 ∂μ := by
  have hC2 := ((isLocallyC2GraphAt_iff hkm).mp hgraph).2.1
  let c : ℝ := ballVolume k * r ^ (k + 2) / ((k : ℝ) + 2)
  have hterm : ∀ i : Fin k,
      (1 / 2 : ℝ) * ⟪bVecTilde μ 0 r, ambientPair hkm
          (0, fderiv ℝ (fderiv ℝ φ) 0 (EuclideanSpace.single i 1) (EuclideanSpace.single i 1))⟫ =
        c - ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r,
          (splitFirst hkm y i) ^ 2 ∂μ := by
    intro i
    have hunit : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 :=
      EuclideanSpace.orthonormal_single.norm_eq_one i
    have hsph := inner_bVec_fderiv_fderiv_eq hkm hμ hz hr0 hr1 hgraph hunit
    have hmul := congrArg (fun t : ℝ ↦ c * t) hsph
    have hlhs : c * ⟪bVec k μ 0 r, ambientPair hkm
        (0, fderiv ℝ (fderiv ℝ φ) 0 (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1))⟫ =
        (1 / 2 : ℝ) * ⟪bVecTilde μ 0 r, ambientPair hkm
          (0, fderiv ℝ (fderiv ℝ φ) 0 (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1))⟫ := by
      rw [bVecTilde_eq_smul_bVec k μ 0 hr0.ne', real_inner_smul_left]
      dsimp only [c]
      ring
    have hrhs : c * (1 - qForm k μ 0 r (ambientPair hkm (EuclideanSpace.single i (1 : ℝ), 0))) =
        c - ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r,
          (splitFirst hkm y i) ^ 2 ∂μ := by
      rw [mul_sub, mul_one, ← qFormTilde_eq_mul_qForm k μ 0 hr0.ne',
        qFormTilde_ambientPair_single_zero]
    rw [← hlhs, hmul, hrhs]
  have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hterm i
  have hsum_lhs :
      ∑ i : Fin k, (1 / 2 : ℝ) * ⟪bVecTilde μ 0 r, ambientPair hkm
          (0, fderiv ℝ (fderiv ℝ φ) 0 (EuclideanSpace.single i 1) (EuclideanSpace.single i 1))⟫ =
        (1 / 2 : ℝ) * ⟪bVecTilde μ 0 r, ambientPair hkm (0, graphLaplacian φ 0)⟫ := by
    rw [← Finset.mul_sum, ← inner_sum, ← map_sum]
    have hpair_sum :
        (∑ i : Fin k, ((0 : EuclideanSpace ℝ (Fin k)),
            fderiv ℝ (fderiv ℝ φ) 0 (EuclideanSpace.single i 1) (EuclideanSpace.single i 1))) =
          (0, graphLaplacian φ 0) := by
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum, Finset.sum_const_zero]
      · rw [Prod.snd_sum, graphLaplacian_eq_sum_fderiv hC2.contDiffAt]
    rw [hpair_sum]
  have hsum_rhs :
      ∑ i : Fin k, (c - ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r,
          (splitFirst hkm y i) ^ 2 ∂μ) =
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r,
          ‖splitSecond hkm y‖ ^ 2 ∂μ := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hkc : (k : ℝ) * c =
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r, ‖y - 0‖ ^ 2 ∂μ := by
      rw [uniform_integral_norm_sq hμ hz hr0 (by linarith)]
      dsimp only [c]
      ring
    have hsum_int :
        ∑ i : Fin k, ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r,
            (splitFirst hkm y i) ^ 2 ∂μ =
          ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r,
            ‖splitFirst hkm y‖ ^ 2 ∂μ := by
      rw [← integral_finsetSum Finset.univ fun i _ ↦
        integrableOn_sq_splitFirst_coord_ball hkm hμ hz hr0 (by linarith) i]
      refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun y _ ↦ ?_
      exact (EuclideanSpace.real_norm_sq_eq (splitFirst hkm y)).symm
    rw [hkc, hsum_int, ← integral_sub (integrableOn_norm_sq_ball hμ hz hr0 (by linarith))
      (integrableOn_norm_sq_splitFirst_ball hkm hμ hz hr0 (by linarith))]
    refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun y _ ↦ ?_
    rw [sub_zero, norm_sq_eq_split hkm y, add_sub_cancel_left]
  rw [← hsum_lhs, ← hsum_rhs]
  exact hsum

/-- Sum of coordinatewise normal-height second moments equals the second-moment integral of
`‖splitSecond hkm y‖ ^ 2` on `Metric.ball 0 r`. -/
theorem sum_integral_sq_splitSecond_eq_integral_norm_sq {k m n : ℕ} (hkm : k + m = n + 1)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : IsLocallyUniformMeasure k μ)
    (hz : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ μ.support) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∑ j : Fin m, ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r,
        (splitSecond hkm y j) ^ 2 ∂μ =
      ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r,
        ‖splitSecond hkm y‖ ^ 2 ∂μ := by
  rw [← integral_finsetSum Finset.univ fun j _ ↦
    integrableOn_sq_splitSecond_coord_ball hkm hμ hz hr0 hr1 j]
  refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun y _ ↦ ?_
  exact (EuclideanSpace.real_norm_sq_eq (splitSecond hkm y)).symm

/-- Coordinate form of the key identity (`lemma:key equality`):
$\frac{1}{2} \sum_{j} \widetilde{b}_{0, r}^{\,k+j} (\Delta\varphi(0))_j =
\sum_{j} \int_{B(0, r)} (y''_j)^2 \, d\mu(y)$, valid for all $k \ge 0$ (including $k = 0$). -/
theorem key_equality {k m n : ℕ} (hkm : k + m = n + 1)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : IsLocallyUniformMeasure k μ)
    (hz : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ μ.support)
    {r₀ r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (hgraph : IsLocallyC2GraphAt hkm μ.support r₀ φ) :
    (1 / 2 : ℝ) * ∑ j : Fin m,
        bVecTilde μ 0 r (finSumEquivOfEq hkm (Sum.inr j)) * graphLaplacian φ 0 j =
      ∑ j : Fin m, ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r,
        (splitSecond hkm y j) ^ 2 ∂μ := by
  have hvec := half_inner_bVecTilde_graphLaplacian_eq hkm hμ hz hr0 hr1 hgraph
  have hlhs : (1 / 2 : ℝ) * ⟪bVecTilde μ 0 r, ambientPair hkm (0, graphLaplacian φ 0)⟫ =
      (1 / 2 : ℝ) * ∑ j : Fin m,
        bVecTilde μ 0 r (finSumEquivOfEq hkm (Sum.inr j)) * graphLaplacian φ 0 j := by
    congr 1
    rw [inner_eq_split hkm, splitFirst_ambientPair, splitSecond_ambientPair, inner_zero_right,
      zero_add, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [splitSecond_apply, RCLike.inner_apply]
    simp [mul_comm]
  rw [← hlhs, hvec, sum_integral_sq_splitSecond_eq_integral_norm_sq hkm hμ hz hr0 (by linarith)]

/-- Vanishing of the second-moment integral of normal height when `graphLaplacian φ 0 = 0`. -/
theorem integral_norm_sq_splitSecond_eq_zero_of_graphLaplacian_eq_zero {k m n : ℕ}
    (hkm : k + m = n + 1) {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : IsLocallyUniformMeasure k μ)
    (hz : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ μ.support)
    {r₀ r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (hgraph : IsLocallyC2GraphAt hkm μ.support r₀ φ) (hlap : graphLaplacian φ 0 = 0) :
    ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r,
      ‖splitSecond hkm y‖ ^ 2 ∂μ = 0 := by
  have h := half_inner_bVecTilde_graphLaplacian_eq hkm hμ hz hr0 hr1 hgraph
  rw [hlap, Prod.mk_zero_zero, map_zero, inner_zero_right, mul_zero] at h
  exact h.symm

/-- Vanishing of the second-moment integral of normal height when the normalized mean curvature
vector vanishes at `0` in a local $C^2$ graph chart. -/
theorem integral_norm_sq_splitSecond_eq_zero_of_normalizedMeanCurvature_eq_zero {k m n : ℕ}
    (hkm : k + m = n + 1) {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : IsLocallyUniformMeasure k μ)
    (hz : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ μ.support)
    {r₀ r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (hgraph : IsLocallyC2GraphAt hkm μ.support r₀ φ)
    (hH : normalizedMeanCurvature (graphImmersionCodim hkm φ) 0 = 0) :
    ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r,
      ‖splitSecond hkm y‖ ^ 2 ∂μ = 0 := by
  refine integral_norm_sq_splitSecond_eq_zero_of_graphLaplacian_eq_zero
    hkm hμ hz hr0 hr1 hgraph ?_
  by_cases hk : k = 0
  · subst hk; exact graphLaplacian_eq_zero_of_zero_dim φ 0
  · have hC2 := ((isLocallyC2GraphAt_iff hkm).mp hgraph).2.1
    have hfd := ((isLocallyC2GraphAt_iff hkm).mp hgraph).2.2.2.1
    exact (normalizedMeanCurvature_graphImmersionCodim_flat_eq_zero_iff hkm
      (Nat.pos_of_ne_zero hk) hC2.contDiffAt hfd).mp hH

/-- Coordinatewise vanishing of normal-height second moments when normalized mean curvature
vanishes at `0` in a local $C^2$ graph chart. -/
theorem sum_integral_splitSecond_sq_eq_zero_of_normalizedMeanCurvature_eq_zero {k m n : ℕ}
    (hkm : k + m = n + 1) {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : IsLocallyUniformMeasure k μ)
    (hz : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ μ.support)
    {r₀ r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (hgraph : IsLocallyC2GraphAt hkm μ.support r₀ φ)
    (hH : normalizedMeanCurvature (graphImmersionCodim hkm φ) 0 = 0) :
    ∑ j : Fin m, ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r,
      (splitSecond hkm y j) ^ 2 ∂μ = 0 := by
  rw [sum_integral_sq_splitSecond_eq_integral_norm_sq hkm hμ hz hr0 (by linarith)]
  exact integral_norm_sq_splitSecond_eq_zero_of_normalizedMeanCurvature_eq_zero
    hkm hμ hz hr0 hr1 hgraph hH

/-- Vanishing of the normal-height second-moment integral under `HasVanishingMeanCurvatureAt k
μ.support 0` and a horizontal local $C^2$ graph chart at `0`. -/
theorem integral_norm_sq_splitSecond_eq_zero_of_hasVanishingMeanCurvatureAt {k m n : ℕ}
    (hkm : k + m = n + 1) {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : IsLocallyUniformMeasure k μ)
    (hz : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ μ.support)
    {r₀ r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (hgraph : IsLocallyC2GraphAt hkm μ.support r₀ φ)
    (hH : HasVanishingMeanCurvatureAt k μ.support 0) :
    ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r,
      ‖splitSecond hkm y‖ ^ 2 ∂μ = 0 := by
  refine integral_norm_sq_splitSecond_eq_zero_of_graphLaplacian_eq_zero
    hkm hμ hz hr0 hr1 hgraph ?_
  exact graphLaplacian_eq_zero_of_hasVanishingMeanCurvatureAt hkm hH
    (Φ := LinearIsometryEquiv.refl ℝ _) (by simpa using hgraph)

/-- Coordinatewise vanishing of normal-height second moments under `HasVanishingMeanCurvatureAt k
μ.support 0` and a horizontal local $C^2$ graph chart at `0`. -/
theorem sum_integral_splitSecond_sq_eq_zero_of_hasVanishingMeanCurvatureAt {k m n : ℕ}
    (hkm : k + m = n + 1) {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : IsLocallyUniformMeasure k μ)
    (hz : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ μ.support)
    {r₀ r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (hgraph : IsLocallyC2GraphAt hkm μ.support r₀ φ)
    (hH : HasVanishingMeanCurvatureAt k μ.support 0) :
    ∑ j : Fin m, ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r,
      (splitSecond hkm y j) ^ 2 ∂μ = 0 := by
  rw [sum_integral_sq_splitSecond_eq_integral_norm_sq hkm hμ hz hr0 (by linarith)]
  exact integral_norm_sq_splitSecond_eq_zero_of_hasVanishingMeanCurvatureAt
    hkm hμ hz hr0 hr1 hgraph hH

end KeyEquality

end Papers.arxiv_2501_13869
