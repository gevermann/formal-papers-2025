module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Baeza, Pep Mulet, David Zorío,
   "High Order Boundary Extrapolation Technique for Finite Difference Methods on Complex Domains
   with Cartesian Meshes", arXiv:2501.17103, https://arxiv.org/abs/2501.17103v1, DOI:
   https://doi.org/10.1007/s10915-015-0043-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2501_17103.ThresholdExtrapolation
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Smooth Threshold Asymptotics, Derivative-Term Necessity, and 2D Normal-Line Extrapolation

Formalization under standard Lean axioms of the asymptotic accuracy of threshold-based boundary
extrapolation on smooth regions (`O(h^M)` substencil and candidate bounds, iterated derivative
convergence, convergence of the threshold quotient to `1` at rate `O(h^{M - k_0})`, eventual
full-stencil acceptance, and `O(h^R)` extrapolation accuracy), the necessity of `D(x_i)` near
smooth extrema where lower-order derivatives vanish, and two-stage 2D normal-line and rotated
solid-wall vector extrapolation from Antonio Baeza, Pep Mulet, and David Zorío
(`arXiv:2501.17103v1`).

## Main declarations

* `Extrapolation.scaledStencil`, `Extrapolation.closestNodeIdx_scaledStencil`,
  `Extrapolation.taylorPoly`, `Extrapolation.isBigO_sub_substencilPoly_eval`,
  `Extrapolation.isBigO_sub_candidateVal`.
* `Extrapolation.isBigO_iterated_derivative_substencilPoly_sub`,
  `Extrapolation.tendsto_iterated_derivative_substencilPoly`,
  `Extrapolation.thresholdNumerator`, `Extrapolation.thresholdDenominator`,
  `Extrapolation.thresholdQuotient`, `Extrapolation.eventually_pos_thresholdDenominator`,
  `Extrapolation.isBigO_thresholdQuotient_sub_one`, `Extrapolation.tendsto_thresholdQuotient_one`,
  `Extrapolation.eventually_thresholdExtrapolate_eq_full_stencil`,
  `Extrapolation.isBigO_sub_thresholdExtrapolate`.
* `Extrapolation.thresholdIndexSetNoDeriv`, `Extrapolation.erraticSmoothFn`,
  `Extrapolation.erraticNodes`, `Extrapolation.erraticTarget`,
  `Extrapolation.eventually_notMem_thresholdIndexSetNoDeriv_erratic`,
  `Extrapolation.eventually_thresholdIndexSet_erratic_eq_univ`.
* `Extrapolation.normalStepRatio2D`, `Extrapolation.normalParamInflow2D`,
  `Extrapolation.normalParamOutflow2D`, `Extrapolation.stage1SliceExtrapolate2D`,
  `Extrapolation.twoStageExtrapolateOutflow2D`, `Extrapolation.twoStageExtrapolateInflow2D`,
  `Extrapolation.tangentialComp2D`, `Extrapolation.normalComp2D`,
  `Extrapolation.wallVectorExtrapolate2D`, `Extrapolation.solidWallVectorExtrapolate2D`,
  `Extrapolation.twoStageExtrapolate2D_mvPolynomial_exact`,
  `Extrapolation.twoStageExtrapolate2D_affine_exact`,
  `Extrapolation.solidWallVectorExtrapolate2D_mvPolynomial_exact`,
  `Extrapolation.solidWallVectorExtrapolate2D_affine_exact`.

## Source correspondence

`BMZ16a.tex` (`arXiv:2501.17103v1`):
* Section 4.2 (`\eqref{ordr}`, `\eqref{vi}`, `\eqref{eq:Idelta}`, `\eqref{eq:udef}`) and Section
  5.1 (lines 626–728, 1038–1047): `scaledStencil` to `isBigO_sub_thresholdExtrapolate`.
* Section 4.2 and Section 5.1 Example 2 `\label{erratic}` (lines 678–691, 1049–1079):
  `thresholdIndexSetNoDeriv` to `eventually_thresholdIndexSet_erratic_eq_univ`.
* Section 3.2 `\label{ss:nl}`, Section 3.2.1 `\label{sss:choice_nodes_nl}`, and Section 4.2
  (lines 367–388, 521–537, 800–821): `normalStepRatio2D` to
  `solidWallVectorExtrapolate2D_affine_exact`.

## Formalization Notes

None.
-/
public section
open Filter Set
open scoped Polynomial Topology RealInnerProductSpace
namespace Papers.arxiv_2501_17103.Extrapolation

/-! ### 1. Scaled Stencils, Smooth Interpolation Bounds, and Candidate Bounds -/
section ScaledStencilsAndSmoothError
variable {R M : ℕ}
/-- Scaled 1D stencil `x_i(h) = x₀ + c_i * h` centered at `x₀` with reference offsets `c`. -/
def scaledStencil (x₀ : ℝ) (c : Fin R → ℝ) (h : ℝ) (i : Fin R) : ℝ := x₀ + c i * h
lemma scaledStencil_def (x₀ : ℝ) (c : Fin R → ℝ) (h : ℝ) :
    scaledStencil x₀ c h = fun i : Fin R ↦ x₀ + c i * h := by rfl
@[simp, grind =] lemma scaledStencil_apply (x₀ : ℝ) (c : Fin R → ℝ) (h : ℝ) (i : Fin R) :
    scaledStencil x₀ c h i = x₀ + c i * h := by rfl
/-- For `StrictMono c` and `0 < h`, `scaledStencil x₀ c h` is strictly increasing. -/
theorem strictMono_scaledStencil (x₀ : ℝ) {c : Fin R → ℝ} (hc : StrictMono c) {h : ℝ}
    (hh : 0 < h) : StrictMono (scaledStencil x₀ c h) := fun _ _ hij ↦ by
  rw [scaledStencil_apply, scaledStencil_apply]; linarith [mul_lt_mul_of_pos_right (hc hij) hh]
/-- Closest-node invariance under positive step scaling `h > 0`. -/
theorem isClosestNode_scaledStencil_iff (x₀ : ℝ) (c : Fin R → ℝ) {h : ℝ} (hh : 0 < h)
    (cStar : ℝ) (i₀ : Fin R) :
    IsClosestNode (scaledStencil x₀ c h) (x₀ + cStar * h) i₀ ↔ IsClosestNode c cStar i₀ := by
  simp only [isClosestNode_iff, scaledStencil_apply]
  have hdiff : ∀ j : Fin R, |(x₀ + c j * h) - (x₀ + cStar * h)| = |c j - cStar| * h := fun j ↦ by
    rw [show (x₀ + c j * h) - (x₀ + cStar * h) = (c j - cStar) * h by ring,
      abs_mul, abs_of_pos hh]
  simp_rw [hdiff]
  exact ⟨fun H i ↦ le_of_mul_le_mul_right (H i) hh,
    fun H i ↦ mul_le_mul_of_nonneg_right (H i) hh.le⟩
/-- For `0 < h`, `closestNodeIdx` on `scaledStencil x₀ c h` at `x₀ + cStar * h` equals
`closestNodeIdx hR c cStar`. -/
theorem closestNodeIdx_scaledStencil (hR : 1 ≤ R) (x₀ : ℝ) (c : Fin R → ℝ) {h : ℝ} (hh : 0 < h)
    (cStar : ℝ) :
    closestNodeIdx hR (scaledStencil x₀ c h) (x₀ + cStar * h) = closestNodeIdx hR c cStar :=
  le_antisymm
    (closestNodeIdx_le_of_isClosestNode hR ((isClosestNode_scaledStencil_iff x₀ c hh cStar _).mpr
      (isClosestNode_closestNodeIdx hR c cStar)))
    (closestNodeIdx_le_of_isClosestNode hR ((isClosestNode_scaledStencil_iff x₀ c hh cStar _).mp
      (isClosestNode_closestNodeIdx hR (scaledStencil x₀ c h) (x₀ + cStar * h))))
/-- Degree-`< M` Taylor polynomial `∑ k ∈ range M, (u^{(k)}(x₀) / k!) (X - x₀)^k` in `ℝ[X]`. -/
noncomputable def taylorPoly (u : ℝ → ℝ) (x₀ : ℝ) (M : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range M,
    Polynomial.C (iteratedDeriv k u x₀ / (k.factorial : ℝ)) * (Polynomial.X - Polynomial.C x₀) ^ k
lemma taylorPoly_def : taylorPoly = fun u x₀ M ↦ ∑ k ∈ Finset.range M,
    Polynomial.C (iteratedDeriv k u x₀ / (k.factorial : ℝ)) *
      (Polynomial.X - Polynomial.C x₀) ^ k := by rfl
@[simp, grind =] lemma taylorPoly_apply (u : ℝ → ℝ) (x₀ : ℝ) (M : ℕ) :
    taylorPoly u x₀ M = ∑ k ∈ Finset.range M,
      Polynomial.C (iteratedDeriv k u x₀ / (k.factorial : ℝ)) *
        (Polynomial.X - Polynomial.C x₀) ^ k := by rfl
/-- Evaluation of `taylorPoly u x₀ M` at `z : ℝ`. -/
theorem eval_taylorPoly (u : ℝ → ℝ) (x₀ z : ℝ) (M : ℕ) :
    (taylorPoly u x₀ M).eval z =
      ∑ k ∈ Finset.range M, (iteratedDeriv k u x₀ / (k.factorial : ℝ)) * (z - x₀) ^ k := by
  rw [taylorPoly_apply, Polynomial.eval_finsetSum]; exact Finset.sum_congr rfl fun k _ ↦ by simp
/-- For `1 ≤ M`, `(taylorPoly u x₀ M).natDegree < M`. -/
theorem natDegree_taylorPoly_lt (hM : 1 ≤ M) (u : ℝ → ℝ) (x₀ : ℝ) :
    (taylorPoly u x₀ M).natDegree < M := by
  rw [taylorPoly_apply]
  have hle : (∑ k ∈ Finset.range M, Polynomial.C (iteratedDeriv k u x₀ / (k.factorial : ℝ)) *
      (Polynomial.X - Polynomial.C x₀) ^ k).natDegree ≤ M - 1 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ by
      have hk_lt : k < M := Finset.mem_range.mp hk
      have hX : (Polynomial.X - Polynomial.C x₀).natDegree ≤ 1 := by simp
      have hk1 := Nat.mul_le_mul_left k hX
      refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_pow_le.trans ?_)
      omega
  omega
private lemma isBigO_fin_select {ι : Type*} [Finite ι] {l : Filter ℝ} {g : ℝ → ℝ}
    {f : ι → ℝ → ℝ} (hf : ∀ r : ι, f r =O[l] g) (sel : ℝ → ι) :
    (fun h ↦ f (sel h) h) =O[l] g := by
  cases nonempty_fintype ι
  have hsum : (fun h ↦ ∑ r : ι, ‖f r h‖) =O[l] g :=
    (Asymptotics.IsBigO.sum (s := (Finset.univ : Finset ι)) fun r _ ↦ (hf r).norm_left).congr'
      (Filter.Eventually.of_forall fun h ↦ Finset.sum_apply h Finset.univ _)
      Filter.EventuallyEq.rfl
  refine Asymptotics.IsBigO.trans (Asymptotics.isBigO_of_le l fun h ↦ ?_) hsum
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
  exact Finset.single_le_sum (f := fun r ↦ ‖f r h‖) (fun _ _ ↦ norm_nonneg _)
    (Finset.mem_univ (sel h))
private lemma isBigO_taylorPoly_remainder {M : ℕ} (hM : 1 ≤ M) {U : Set ℝ} (hU : IsOpen U)
    {x₀ : ℝ} (hx₀ : x₀ ∈ U) {u : ℝ → ℝ} (hu : ContDiffOn ℝ M u U) (α : ℝ) :
    (fun h : ℝ ↦ u (x₀ + α * h) - (taylorPoly u x₀ M).eval (x₀ + α * h)) =O[𝓝[>] (0 : ℝ)]
      (fun h : ℝ ↦ h ^ M) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  set B : Set ℝ := Metric.ball x₀ ε
  have hx₀B : x₀ ∈ B := Metric.mem_ball_self hε
  have htay_o := taylor_isLittleO (convex_ball x₀ ε) hx₀B (hu.mono hball)
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds x₀ hε)] at htay_o
  have hM_eq : (M - 1) + 1 = M := by omega
  have hM_cast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast hM_eq
  have hpoly_eq : ∀ z : ℝ, taylorWithinEval u M B x₀ z = (taylorPoly u x₀ M).eval z +
      (((M : ℝ) * (M - 1).factorial)⁻¹ * (z - x₀) ^ M) * iteratedDerivWithin M u B x₀ := fun z ↦ by
    conv_lhs => rw [← hM_eq, taylorWithinEval_succ, hM_eq]
    rw [taylor_within_apply, hM_eq, eval_taylorPoly, hM_cast]; simp only [smul_eq_mul]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball hx₀B]; ring
  let K : ℝ := ((M : ℝ) * (M - 1).factorial)⁻¹ * iteratedDerivWithin M u B x₀
  have hbig_x : (fun z : ℝ ↦ u z - (taylorPoly u x₀ M).eval z) =O[𝓝 x₀]
      (fun z : ℝ ↦ (z - x₀) ^ M) :=
    (htay_o.isBigO.add ((Asymptotics.isBigO_refl (fun z : ℝ ↦ (z - x₀) ^ M)
      (𝓝 x₀)).const_mul_left K)).congr'
      (Filter.Eventually.of_forall fun z ↦ by dsimp only [K]; rw [hpoly_eq z]; ring)
      Filter.EventuallyEq.rfl
  have hcont : Continuous (fun h : ℝ ↦ x₀ + α * h) := by fun_prop
  have htend : Tendsto (fun h : ℝ ↦ x₀ + α * h) (𝓝 0) (𝓝 x₀) := by simpa using hcont.tendsto 0
  have hpow : (fun h : ℝ ↦ ((x₀ + α * h) - x₀) ^ M) =O[𝓝 0] (fun h : ℝ ↦ h ^ M) := by
    rw [show (fun h : ℝ ↦ ((x₀ + α * h) - x₀) ^ M) = fun h : ℝ ↦ α ^ M * h ^ M by ext h; ring]
    exact (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ M) (𝓝 0)).const_mul_left (α ^ M)
  exact ((hbig_x.comp_tendsto htend).trans hpow).mono nhdsWithin_le_nhds
private lemma isBigO_sub_interpolate_scaledStencil {K M : ℕ} (hM : 1 ≤ M) (hMK : M ≤ K)
    {ξ : Fin K → ℝ} (hξ : StrictMono ξ) {U : Set ℝ} (hU : IsOpen U) {x₀ : ℝ} (hx₀ : x₀ ∈ U)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ M u U) (τ : ℝ) :
    (fun h : ℝ ↦ u (x₀ + τ * h) - (Lagrange.interpolate Finset.univ (scaledStencil x₀ ξ h)
      (u ∘ scaledStencil x₀ ξ h)).eval (x₀ + τ * h)) =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ M) := by
  let T : Polynomial ℝ := taylorPoly u x₀ M
  have hT_deg : T.degree < (Finset.univ : Finset (Fin K)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr ((natDegree_taylorPoly_lt hM u x₀).trans_le hMK))
  have hlin : ∀ᶠ h : ℝ in 𝓝[>] 0,
      (Lagrange.interpolate Finset.univ (scaledStencil x₀ ξ h)
        (u ∘ scaledStencil x₀ ξ h)).eval (x₀ + τ * h) - T.eval (x₀ + τ * h) =
        ∑ j : Fin K, (Lagrange.basis Finset.univ ξ j).eval τ *
          (u (x₀ + ξ j * h) - T.eval (x₀ + ξ j * h)) := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hinj : Set.InjOn (scaledStencil x₀ ξ h) ↑(Finset.univ : Finset (Fin K)) :=
      (strictMono_scaledStencil x₀ hξ hh).injective.injOn
    conv_lhs =>
      rw [← congrArg (Polynomial.eval (x₀ + τ * h)) (Lagrange.eq_interpolate hinj hT_deg).symm]
    rw [← Polynomial.eval_sub, ← map_sub, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsc : scaledStencil x₀ ξ h = fun k ↦ x₀ + h * ξ k := by ext k; simp [mul_comm]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Pi.sub_apply, Function.comp_apply,
      scaledStencil_apply, hsc, show x₀ + τ * h = x₀ + h * τ by ring,
      Lagrange.eval_basis_affine hh.ne' j τ, mul_comm]
  have hinterp_diff : (fun h : ℝ ↦ (Lagrange.interpolate Finset.univ (scaledStencil x₀ ξ h)
      (u ∘ scaledStencil x₀ ξ h)).eval (x₀ + τ * h) - T.eval (x₀ + τ * h)) =O[𝓝[>] (0 : ℝ)]
      (fun h : ℝ ↦ h ^ M) :=
    (Asymptotics.IsBigO.sum (s := (Finset.univ : Finset (Fin K))) fun j _ ↦
      (isBigO_taylorPoly_remainder hM hU hx₀ hu (ξ j)).const_mul_left _).congr'
      (by filter_upwards [hlin] with h hh_lin; rw [Finset.sum_apply, ← hh_lin])
      Filter.EventuallyEq.rfl
  exact ((isBigO_taylorPoly_remainder hM hU hx₀ hu τ).sub hinterp_diff).congr'
    (Filter.Eventually.of_forall fun _ ↦ by dsimp [T]; ring) Filter.EventuallyEq.rfl
/-- Smooth substencil `O(h^M)` error (`\eqref{ordr}`) at `x₀ + τ * h` for any selector `rSel`. -/
theorem isBigO_sub_substencilPoly_eval (hM : 1 ≤ M) (hMR : M ≤ R) {c : Fin R → ℝ}
    (hc : StrictMono c) {U : Set ℝ} (hU : IsOpen U) {x₀ : ℝ} (hx₀ : x₀ ∈ U) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ M u U) (rSel : ℝ → Fin (R - M + 1)) (τ : ℝ) :
    (fun h : ℝ ↦ u (x₀ + τ * h) -
      (substencilPoly hMR (scaledStencil x₀ c h) (u ∘ scaledStencil x₀ c h) (rSel h)).eval
        (x₀ + τ * h)) =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ M) := by
  refine isBigO_fin_select (f := fun r h ↦ u (x₀ + τ * h) -
    (substencilPoly hMR (scaledStencil x₀ c h) (u ∘ scaledStencil x₀ c h) r).eval (x₀ + τ * h))
    (fun r ↦ ?_) rSel
  have hrew : ∀ h : ℝ, substencilPoly hMR (scaledStencil x₀ c h) (u ∘ scaledStencil x₀ c h) r =
      Lagrange.interpolate Finset.univ (scaledStencil x₀ (substencilNodes hMR c r) h)
        (u ∘ scaledStencil x₀ (substencilNodes hMR c r) h) := fun h ↦ by
    have hv : substencilNodes hMR (scaledStencil x₀ c h) r =
        scaledStencil x₀ (substencilNodes hMR c r) h := by ext j; simp
    have hu' : substencilValues hMR (u ∘ scaledStencil x₀ c h) r =
        u ∘ scaledStencil x₀ (substencilNodes hMR c r) h := by ext j; simp
    rw [substencilPoly_apply, hv, hu']
  simpa only [hrew] using
    isBigO_sub_interpolate_scaledStencil hM le_rfl (strictMono_substencilNodes hMR hc r) hU hx₀
      hu τ
/-- Smooth substencil `O(h^M)` error at every stencil node `scaledStencil x₀ c h i`
(`\eqref{ordr}`). -/
theorem isBigO_sub_substencilPoly_at_node (hM : 1 ≤ M) (hMR : M ≤ R) {c : Fin R → ℝ}
    (hc : StrictMono c) {U : Set ℝ} (hU : IsOpen U) {x₀ : ℝ} (hx₀ : x₀ ∈ U) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ M u U) (r : Fin (R - M + 1)) (i : Fin R) :
    (fun h : ℝ ↦ u (scaledStencil x₀ c h i) -
      (substencilPoly hMR (scaledStencil x₀ c h) (u ∘ scaledStencil x₀ c h) r).eval
        (scaledStencil x₀ c h i)) =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ M) := by
  simpa only [scaledStencil_apply] using
    isBigO_sub_substencilPoly_eval hM hMR hc hU hx₀ hu (fun _ ↦ r) (c i)
/-- Candidate nodal `O(h^M)` bound (`u(x_i) - v_i = O(h^M)`) for any selector `rSel`. -/
theorem isBigO_sub_candidateVal (hM : 1 ≤ M) (hMR : M ≤ R) {c : Fin R → ℝ} (hc : StrictMono c)
    {U : Set ℝ} (hU : IsOpen U) {x₀ : ℝ} (hx₀ : x₀ ∈ U) {u : ℝ → ℝ} (hu : ContDiffOn ℝ M u U)
    (i₀ i : Fin R) (rSel : ℝ → Fin (R - M + 1)) :
    (fun h : ℝ ↦ u (scaledStencil x₀ c h i) - candidateVal (u ∘ scaledStencil x₀ c h) i₀
      (substencilPoly hMR (scaledStencil x₀ c h) (u ∘ scaledStencil x₀ c h) (rSel h))
      (scaledStencil x₀ c h) i) =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ M) := by
  refine ((isBigO_sub_substencilPoly_eval hM hMR hc hU hx₀ hu rSel (c i)).sub
    (isBigO_sub_substencilPoly_eval hM hMR hc hU hx₀ hu rSel (c i₀))).congr'
    (Filter.Eventually.of_forall fun _ ↦ ?_) Filter.EventuallyEq.rfl
  simp only [candidateVal_apply, Function.comp_apply, scaledStencil_apply]; ring
end ScaledStencilsAndSmoothError

/-! ### 2. Iterated Derivative Convergence, Threshold Quotient Limit, and `O(h^R)` Accuracy -/
section DerivativeConvergenceAndFullStencil
variable {R M : ℕ}
private lemma iterate_derivative_comp_affine {Q L : Polynomial ℝ} {x₀ h : ℝ} (hh : h ≠ 0)
    (hcomp : Q.comp (Polynomial.C x₀ + Polynomial.C h * Polynomial.X) = L) (k : ℕ) :
    (Polynomial.derivative^[k] Q).comp (Polynomial.C x₀ + Polynomial.C h * Polynomial.X) =
      Polynomial.C ((h⁻¹) ^ k) * (Polynomial.derivative^[k] L) := by
  induction k with
  | zero => simp [hcomp]
  | succ k ih =>
    have hd := congrArg Polynomial.derivative ih
    rw [Polynomial.derivative_comp, Polynomial.derivative_C_mul] at hd
    have haff : (Polynomial.C x₀ + Polynomial.C h * Polynomial.X).derivative = Polynomial.C h := by
      simp
    rw [haff, ← Function.iterate_succ_apply' Polynomial.derivative k Q,
      ← Function.iterate_succ_apply' Polynomial.derivative k L] at hd
    calc (Polynomial.derivative^[k + 1] Q).comp (Polynomial.C x₀ + Polynomial.C h * Polynomial.X)
        = Polynomial.C h⁻¹ * (Polynomial.C h *
            (Polynomial.derivative^[k + 1] Q).comp
              (Polynomial.C x₀ + Polynomial.C h * Polynomial.X)) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hh, map_one, one_mul]
      _ = Polynomial.C h⁻¹ * (Polynomial.C ((h⁻¹) ^ k) * Polynomial.derivative^[k + 1] L) := by
            rw [hd]
      _ = Polynomial.C ((h⁻¹) ^ (k + 1)) * Polynomial.derivative^[k + 1] L := by
            rw [← mul_assoc, ← map_mul, pow_succ']
/-- Affine scaling of `k`-th derivatives of Lagrange basis polynomials (`h ≠ 0`). -/
theorem eval_iterate_derivative_basis_affine {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {ξ : ι → ℝ} {x₀ h : ℝ} (hh : h ≠ 0) (k : ℕ) (j : ι) (τ : ℝ) :
    (Polynomial.derivative^[k] (Lagrange.basis s (fun m ↦ x₀ + h * ξ m) j)).eval (x₀ + h * τ) =
      (h⁻¹) ^ k * (Polynomial.derivative^[k] (Lagrange.basis s ξ j)).eval τ := by
  have hcomp : (Lagrange.basis s (fun m ↦ x₀ + h * ξ m) j).comp
      (Polynomial.C x₀ + Polynomial.C h * Polynomial.X) = Lagrange.basis s ξ j :=
    Polynomial.funext fun t ↦ by
      simpa [Polynomial.eval_comp] using Lagrange.eval_basis_affine hh j t
  simpa [Polynomial.eval_comp] using
    congrArg (Polynomial.eval τ) (iterate_derivative_comp_affine hh hcomp k)
private lemma iterate_derivative_linear_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (P : ι → Polynomial ℝ) (k : ℕ) :
    Polynomial.derivative^[k] (∑ j ∈ s, Polynomial.C (a j) * P j) =
      ∑ j ∈ s, Polynomial.C (a j) * Polynomial.derivative^[k] (P j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Polynomial.derivative_C_mul, Function.iterate_succ_apply' Polynomial.derivative k (P j)]
private lemma iterate_derivative_X_sub_C_pow (x₀ : ℝ) (j k : ℕ) :
    Polynomial.derivative^[k] ((Polynomial.X - Polynomial.C x₀) ^ j) =
      Polynomial.C (j.descFactorial k : ℝ) * (Polynomial.X - Polynomial.C x₀) ^ (j - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_C_mul]
    rcases le_or_gt j k with hjk | hkj
    · rw [Nat.sub_eq_zero_of_le hjk, Nat.sub_eq_zero_of_le (by omega : j ≤ k + 1), pow_zero,
        Polynomial.derivative_one, mul_zero,
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : j < k + 1)]; simp
    · have hm : j - k = (j - (k + 1)) + 1 := by omega
      have hcast : ((j - (k + 1) : ℕ) : ℝ) + 1 = ((j - k : ℕ) : ℝ) := by exact_mod_cast hm.symm
      rw [hm, Polynomial.derivative_pow_succ, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, mul_one, ← mul_assoc, ← map_mul,
        Nat.descFactorial_succ, Nat.cast_mul]; congr 2; rw [hcast]; ring
private lemma eval_iterate_derivative_taylorPoly_self {M k : ℕ} (hk : k < M) (u : ℝ → ℝ)
    (x₀ : ℝ) :
    (Polynomial.derivative^[k] (taylorPoly u x₀ M)).eval x₀ = iteratedDeriv k u x₀ := by
  rw [taylorPoly_apply, iterate_derivative_linear_sum, Polynomial.eval_finsetSum,
    Finset.sum_eq_single k]
  · rw [iterate_derivative_X_sub_C_pow, Nat.sub_self, pow_zero, mul_one,
      Nat.descFactorial_self, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C]
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  · intro j _ hjk; rw [iterate_derivative_X_sub_C_pow]
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]; simp
    · simp [zero_pow (by omega : j - k ≠ 0)]
  · intro hk_notMem; exact absurd (Finset.mem_range.mpr hk) hk_notMem
/-- Iterated derivative `O(h^{M - k})` approximation (`k < M`) for any selector `rSel`. -/
theorem isBigO_iterated_derivative_substencilPoly_sub {k : ℕ} (hk : k < M) (hMR : M ≤ R)
    {c : Fin R → ℝ} (hc : StrictMono c) {U : Set ℝ} (hU : IsOpen U) {x₀ : ℝ} (hx₀ : x₀ ∈ U)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ M u U) (rSel : ℝ → Fin (R - M + 1)) (τ : ℝ) :
    (fun h : ℝ ↦
      (Polynomial.derivative^[k]
        (substencilPoly hMR (scaledStencil x₀ c h) (u ∘ scaledStencil x₀ c h) (rSel h))).eval
          (x₀ + τ * h) -
      (Polynomial.derivative^[k] (taylorPoly u x₀ M)).eval (x₀ + τ * h)) =O[𝓝[>] (0 : ℝ)]
      (fun h : ℝ ↦ h ^ (M - k)) := by
  have hM : 1 ≤ M := by omega
  let T : Polynomial ℝ := taylorPoly u x₀ M
  refine isBigO_fin_select (f := fun r h ↦
    (Polynomial.derivative^[k]
      (substencilPoly hMR (scaledStencil x₀ c h) (u ∘ scaledStencil x₀ c h) r)).eval
        (x₀ + τ * h) - (Polynomial.derivative^[k] T).eval (x₀ + τ * h)) (fun r ↦ ?_) rSel
  let ξ : Fin M → ℝ := substencilNodes hMR c r
  have hlin : ∀ᶠ h : ℝ in 𝓝[>] 0,
      (Polynomial.derivative^[k]
        (substencilPoly hMR (scaledStencil x₀ c h) (u ∘ scaledStencil x₀ c h) r)).eval
          (x₀ + τ * h) - (Polynomial.derivative^[k] T).eval (x₀ + τ * h) =
      ∑ j : Fin M, (Polynomial.derivative^[k] (Lagrange.basis Finset.univ ξ j)).eval τ *
        ((u (x₀ + ξ j * h) - T.eval (x₀ + ξ j * h)) * (h⁻¹) ^ k) := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hTeq : substencilPoly hMR (scaledStencil x₀ c h)
        (fun i ↦ T.eval (scaledStencil x₀ c h i)) r = T :=
      substencilPoly_eq_of_eval_eq hMR (strictMono_scaledStencil x₀ hc hh)
        (natDegree_taylorPoly_lt hM u x₀) (fun _ ↦ rfl) r
    have hdiff_poly : substencilPoly hMR (scaledStencil x₀ c h) (u ∘ scaledStencil x₀ c h) r - T =
        ∑ j : Fin M, Polynomial.C (u (x₀ + ξ j * h) - T.eval (x₀ + ξ j * h)) *
          Lagrange.basis Finset.univ (fun m ↦ x₀ + h * ξ m) j := by
      conv_lhs => rw [← hTeq]
      rw [substencilPoly_apply, substencilPoly_apply, ← map_sub, Lagrange.interpolate_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      · simp [ξ]
      · congr 1; ext m; simp [ξ, mul_comm]
    have hder_sub : Polynomial.derivative^[k]
          (substencilPoly hMR (scaledStencil x₀ c h) (u ∘ scaledStencil x₀ c h) r) -
        Polynomial.derivative^[k] T =
        Polynomial.derivative^[k]
          (substencilPoly hMR (scaledStencil x₀ c h) (u ∘ scaledStencil x₀ c h) r - T) := by
      have hadd := iterate_derivative_linear_sum (Finset.univ : Finset (Fin 2))
        ![1, -1] ![substencilPoly hMR (scaledStencil x₀ c h) (u ∘ scaledStencil x₀ c h) r, T] k
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_neg,
        one_mul, neg_one_mul, ← sub_eq_add_neg] at hadd
      exact hadd.symm
    rw [← Polynomial.eval_sub, hder_sub, hdiff_poly, iterate_derivative_linear_sum,
      Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, show x₀ + τ * h = x₀ + h * τ by ring,
      eval_iterate_derivative_basis_affine hh.ne' k j τ]; ring
  have hterm : ∀ j : Fin M,
      (fun h : ℝ ↦ (u (x₀ + ξ j * h) - T.eval (x₀ + ξ j * h)) * (h⁻¹) ^ k) =O[𝓝[>] (0 : ℝ)]
        (fun h : ℝ ↦ h ^ (M - k)) := fun j ↦
    ((isBigO_taylorPoly_remainder hM hU hx₀ hu (ξ j)).mul
      (Asymptotics.isBigO_refl (fun h : ℝ ↦ (h⁻¹) ^ k) _)).congr' Filter.EventuallyEq.rfl (by
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      rw [show h ^ M = h ^ (M - k) * h ^ k by rw [← pow_add, Nat.sub_add_cancel hk.le],
        mul_assoc, ← mul_pow, mul_inv_cancel₀ hh.ne', one_pow, mul_one])
  exact (Asymptotics.IsBigO.sum (s := (Finset.univ : Finset (Fin M))) fun j _ ↦
    (hterm j).const_mul_left _).congr'
    (by filter_upwards [hlin] with h hh_lin; rw [Finset.sum_apply, ← hh_lin])
    Filter.EventuallyEq.rfl
/-- Iterated derivative convergence (`k < M`) to `iteratedDeriv k u x₀` as `h → 0⁺`. -/
theorem tendsto_iterated_derivative_substencilPoly {k : ℕ} (hk : k < M) (hMR : M ≤ R)
    {c : Fin R → ℝ} (hc : StrictMono c) {U : Set ℝ} (hU : IsOpen U) {x₀ : ℝ} (hx₀ : x₀ ∈ U)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ M u U) (rSel : ℝ → Fin (R - M + 1)) (τ : ℝ) :
    Tendsto (fun h : ℝ ↦
      (Polynomial.derivative^[k]
        (substencilPoly hMR (scaledStencil x₀ c h) (u ∘ scaledStencil x₀ c h) (rSel h))).eval
          (x₀ + τ * h)) (𝓝[>] (0 : ℝ)) (𝓝 (iteratedDeriv k u x₀)) := by
  have hc0 : Continuous (fun h : ℝ ↦ h ^ (M - k)) := continuous_pow (M - k)
  have hpow0 : Tendsto (fun h : ℝ ↦ h ^ (M - k)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [zero_pow (by omega : M - k ≠ 0)] using
      (hc0.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hdiff0 := (isBigO_iterated_derivative_substencilPoly_sub hk hMR hc hU hx₀ hu rSel
    τ).trans_tendsto hpow0
  have hT_cont : Continuous (fun h : ℝ ↦
      (Polynomial.derivative^[k] (taylorPoly u x₀ M)).eval (x₀ + τ * h)) :=
    (Lagrange.contDiff_polynomial_eval _ 0).continuous.comp (by fun_prop)
  have ht := (hT_cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  rw [show x₀ + τ * (0 : ℝ) = x₀ by ring, eval_iterate_derivative_taylorPoly_self hk u x₀] at ht
  simpa using hdiff0.add ht
/-- Numerator `|u_i - u_{i_0}| + D(x_i)` of the threshold quotient in `\eqref{eq:Idelta}`. -/
noncomputable def thresholdNumerator (M : ℕ) (x u : Fin R → ℝ) (i₀ : Fin R) (p : Polynomial ℝ)
    (i : Fin R) : ℝ := |u i - u i₀| + derivCorrection M (x i₀) p (x i)
lemma thresholdNumerator_def : @thresholdNumerator R = fun M x u i₀ p i ↦
    |u i - u i₀| + derivCorrection M (x i₀) p (x i) := by rfl
@[simp, grind =] lemma thresholdNumerator_apply (M : ℕ) (x u : Fin R → ℝ) (i₀ : Fin R)
    (p : Polynomial ℝ) (i : Fin R) :
    thresholdNumerator M x u i₀ p i = |u i - u i₀| + derivCorrection M (x i₀) p (x i) := by rfl
/-- Denominator `|v_i - u_{i_0}| + D(x_i)` of the threshold quotient in `\eqref{eq:Idelta}`. -/
noncomputable def thresholdDenominator (M : ℕ) (x u : Fin R → ℝ) (i₀ : Fin R) (p : Polynomial ℝ)
    (i : Fin R) : ℝ := |candidateVal u i₀ p x i - u i₀| + derivCorrection M (x i₀) p (x i)
lemma thresholdDenominator_def : @thresholdDenominator R = fun M x u i₀ p i ↦
    |candidateVal u i₀ p x i - u i₀| + derivCorrection M (x i₀) p (x i) := by rfl
@[simp, grind =] lemma thresholdDenominator_apply (M : ℕ) (x u : Fin R → ℝ) (i₀ : Fin R)
    (p : Polynomial ℝ) (i : Fin R) : thresholdDenominator M x u i₀ p i =
      |candidateVal u i₀ p x i - u i₀| + derivCorrection M (x i₀) p (x i) := by rfl
/-- Threshold quotient `(|u_i - u_{i_0}| + D(x_i)) / (|v_i - u_{i_0}| + D(x_i))`. -/
noncomputable def thresholdQuotient (M : ℕ) (x u : Fin R → ℝ) (i₀ : Fin R) (p : Polynomial ℝ)
    (i : Fin R) : ℝ := thresholdNumerator M x u i₀ p i / thresholdDenominator M x u i₀ p i
lemma thresholdQuotient_def : @thresholdQuotient R = fun M x u i₀ p i ↦
    thresholdNumerator M x u i₀ p i / thresholdDenominator M x u i₀ p i := by rfl
@[simp, grind =] lemma thresholdQuotient_apply (M : ℕ) (x u : Fin R → ℝ) (i₀ : Fin R)
    (p : Polynomial ℝ) (i : Fin R) : thresholdQuotient M x u i₀ p i =
      thresholdNumerator M x u i₀ p i / thresholdDenominator M x u i₀ p i := by rfl
private lemma threshold_filter_le {δ num den err B : ℝ} (hδ : δ < 1) (hnd : |num - den| ≤ err)
    (herr : |δ| * err ≤ (1 - δ) * B) (hB : B ≤ den) : δ * num ≤ den := by
  have h1 : |δ * (num - den)| ≤ |δ| * err := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hnd (abs_nonneg δ)
  have h2 : (1 - δ) * B ≤ (1 - δ) * den := mul_le_mul_of_nonneg_left hB (by linarith)
  linarith [(le_abs_self (δ * (num - den))).trans ((h1.trans herr).trans h2)]
private lemma eventually_derivCorrection_lower_bound {k₀ : ℕ} (hk₀ : k₀ ∈ Finset.Ico 1 M)
    (hMR : M ≤ R) {c : Fin R → ℝ} (hc : StrictMono c) {U : Set ℝ} (hU : IsOpen U) {x₀ : ℝ}
    (hx₀ : x₀ ∈ U) {u : ℝ → ℝ} (hu : ContDiffOn ℝ M u U)
    (hderiv : iteratedDeriv k₀ u x₀ ≠ 0) (rSel : ℝ → Fin (R - M + 1)) (i₀ : Fin R)
    {τ : ℝ} (hτ : τ ≠ c i₀) :
    ∃ γ > (0 : ℝ), ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      γ * h ^ k₀ ≤ derivCorrection M (scaledStencil x₀ c h i₀)
        (substencilPoly hMR (scaledStencil x₀ c h) (u ∘ scaledStencil x₀ c h) (rSel h))
        (x₀ + τ * h) := by
  have hk_lt : k₀ < M := (Finset.mem_Ico.mp hk₀).2
  have htend := (tendsto_iterated_derivative_substencilPoly hk_lt hMR hc hU hx₀ hu rSel
    (c i₀)).abs
  have habs_pos : 0 < |iteratedDeriv k₀ u x₀| := abs_pos.mpr hderiv
  have hev_half := htend.eventually (Ici_mem_nhds (half_lt_self habs_pos))
  have hgap : 0 < |τ - c i₀| ^ k₀ := pow_pos (abs_pos.mpr (sub_ne_zero.mpr hτ)) k₀
  refine ⟨|τ - c i₀| ^ k₀ * (|iteratedDeriv k₀ u x₀| / 2), mul_pos hgap (half_pos habs_pos), ?_⟩
  filter_upwards [self_mem_nhdsWithin, hev_half] with h (hh : 0 < h) hhalf
  rw [derivCorrection_apply]
  let term := fun j : ℕ ↦ |(x₀ + τ * h - scaledStencil x₀ c h i₀) ^ j *
    (Polynomial.derivative^[j]
      (substencilPoly hMR (scaledStencil x₀ c h) (u ∘ scaledStencil x₀ c h) (rSel h))).eval
        (scaledStencil x₀ c h i₀)|
  refine le_trans ?_ (Finset.single_le_sum (f := term) (fun _ _ ↦ abs_nonneg _) hk₀)
  dsimp only [term]
  rw [scaledStencil_apply, show (x₀ + τ * h) - (x₀ + c i₀ * h) = (τ - c i₀) * h by ring,
    abs_mul, abs_pow, abs_mul, abs_of_pos hh, mul_pow]
  calc |τ - c i₀| ^ k₀ * (|iteratedDeriv k₀ u x₀| / 2) * h ^ k₀
      = (|τ - c i₀| ^ k₀ * h ^ k₀) * (|iteratedDeriv k₀ u x₀| / 2) := by ring
    _ ≤ (|τ - c i₀| ^ k₀ * h ^ k₀) * _ := mul_le_mul_of_nonneg_left hhalf (by positivity)
/-- Explicit denominator positivity guard when `k₀ ∈ [1, M)`, `iteratedDeriv k₀ u x₀ ≠ 0`, and
`i ≠ i₀`. -/
theorem eventually_pos_thresholdDenominator {k₀ : ℕ} (hk₀ : k₀ ∈ Finset.Ico 1 M) (hMR : M ≤ R)
    {c : Fin R → ℝ} (hc : StrictMono c) {U : Set ℝ} (hU : IsOpen U) {x₀ : ℝ} (hx₀ : x₀ ∈ U)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ M u U) (hderiv : iteratedDeriv k₀ u x₀ ≠ 0)
    {i₀ i : Fin R} (hi : i ≠ i₀) (rSel : ℝ → Fin (R - M + 1)) :
    ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      0 < thresholdDenominator M (scaledStencil x₀ c h) (u ∘ scaledStencil x₀ c h) i₀
        (substencilPoly hMR (scaledStencil x₀ c h) (u ∘ scaledStencil x₀ c h) (rSel h)) i := by
  obtain ⟨γ, hγ, hev⟩ := eventually_derivCorrection_lower_bound hk₀ hMR hc hU hx₀ hu hderiv rSel
    i₀ (fun heq ↦ hi (hc.injective heq))
  filter_upwards [self_mem_nhdsWithin, hev] with h (hh : 0 < h) hlb
  rw [thresholdDenominator_apply]
  have hlb' : γ * h ^ k₀ ≤ derivCorrection M (scaledStencil x₀ c h i₀)
      (substencilPoly hMR (scaledStencil x₀ c h) (u ∘ scaledStencil x₀ c h) (rSel h))
      (scaledStencil x₀ c h i) := by rwa [scaledStencil_apply x₀ c h i]
  exact lt_of_lt_of_le (mul_pos hγ (pow_pos hh k₀))
    (hlb'.trans (le_add_of_nonneg_left (abs_nonneg _)))
/-- Quantitative `O(h^{M - k₀})` convergence rate of `thresholdQuotient - 1`. -/
theorem isBigO_thresholdQuotient_sub_one {k₀ : ℕ} (hk₀ : k₀ ∈ Finset.Ico 1 M) (hMR : M ≤ R)
    {c : Fin R → ℝ} (hc : StrictMono c) {U : Set ℝ} (hU : IsOpen U) {x₀ : ℝ} (hx₀ : x₀ ∈ U)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ M u U) (hderiv : iteratedDeriv k₀ u x₀ ≠ 0)
    {i₀ i : Fin R} (hi : i ≠ i₀) (rSel : ℝ → Fin (R - M + 1)) :
    (fun h : ℝ ↦ thresholdQuotient M (scaledStencil x₀ c h) (u ∘ scaledStencil x₀ c h) i₀
        (substencilPoly hMR (scaledStencil x₀ c h) (u ∘ scaledStencil x₀ c h) (rSel h)) i - 1)
      =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ (M - k₀)) := by
  have hM : 1 ≤ M := (Finset.mem_Ico.mp hk₀).1.trans (Finset.mem_Ico.mp hk₀).2.le
  have hk_lt : k₀ < M := (Finset.mem_Ico.mp hk₀).2
  obtain ⟨γ, hγ, hev_lb⟩ := eventually_derivCorrection_lower_bound hk₀ hMR hc hU hx₀ hu hderiv
    rSel i₀ (fun heq ↦ hi (hc.injective heq))
  obtain ⟨C, hC_ev⟩ := (isBigO_sub_candidateVal hM hMR hc hU hx₀ hu i₀ i rSel).bound
  refine Asymptotics.IsBigO.of_bound ((max C 0) / γ) ?_
  filter_upwards [self_mem_nhdsWithin, hev_lb, hC_ev] with h (hh : 0 < h) hlb hCb
  set xh := scaledStencil x₀ c h; set uh := u ∘ xh
  set ph := substencilPoly hMR xh uh (rSel h)
  set num := thresholdNumerator M xh uh i₀ ph i
  set den := thresholdDenominator M xh uh i₀ ph i
  have hlb' : γ * h ^ k₀ ≤ derivCorrection M (xh i₀) ph (xh i) := by
    rwa [show xh i = x₀ + c i * h from scaledStencil_apply x₀ c h i]
  have hden_lb : γ * h ^ k₀ ≤ den := by
    rw [show den = |candidateVal uh i₀ ph xh i - uh i₀| + derivCorrection M (xh i₀) ph (xh i) from
      thresholdDenominator_apply M xh uh i₀ ph i]
    exact hlb'.trans (le_add_of_nonneg_left (abs_nonneg _))
  have hden_pos : 0 < den := lt_of_lt_of_le (mul_pos hγ (pow_pos hh k₀)) hden_lb
  have hnum_sub_den : |num - den| ≤ max C 0 * h ^ M := by
    have htri : |num - den| ≤ |u (xh i) - candidateVal uh i₀ ph xh i| := by
      rw [show num = |uh i - uh i₀| + derivCorrection M (xh i₀) ph (xh i) from
          thresholdNumerator_apply M xh uh i₀ ph i,
        show den = |candidateVal uh i₀ ph xh i - uh i₀| + derivCorrection M (xh i₀) ph (xh i) from
          thresholdDenominator_apply M xh uh i₀ ph i, add_sub_add_right_eq_sub]
      refine (abs_abs_sub_abs_le _ _).trans_eq ?_
      congr 1; dsimp only [uh, Function.comp_apply]; ring
    have h1 := hCb.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg (h ^ M)))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_pos hh] at h1
    exact htri.trans h1
  rw [thresholdQuotient_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_pos hh,
    div_sub_one hden_pos.ne', abs_div, abs_of_pos hden_pos]
  calc |num - den| / den
      ≤ (max C 0 * h ^ M) / (γ * h ^ k₀) :=
        div_le_div₀ (by positivity) hnum_sub_den (mul_pos hγ (pow_pos hh k₀)) hden_lb
    _ = ((max C 0) / γ) * h ^ (M - k₀) := by
        rw [show h ^ M = h ^ (M - k₀) * h ^ k₀ by rw [← pow_add, Nat.sub_add_cancel hk_lt.le]]
        field_simp [hγ.ne', (pow_pos hh k₀).ne']
/-- Line-1043 threshold quotient limit: `thresholdQuotient → 1` as `h → 0⁺`. -/
theorem tendsto_thresholdQuotient_one {k₀ : ℕ} (hk₀ : k₀ ∈ Finset.Ico 1 M) (hMR : M ≤ R)
    {c : Fin R → ℝ} (hc : StrictMono c) {U : Set ℝ} (hU : IsOpen U) {x₀ : ℝ} (hx₀ : x₀ ∈ U)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ M u U) (hderiv : iteratedDeriv k₀ u x₀ ≠ 0)
    {i₀ i : Fin R} (hi : i ≠ i₀) (rSel : ℝ → Fin (R - M + 1)) :
    Tendsto (fun h : ℝ ↦ thresholdQuotient M (scaledStencil x₀ c h) (u ∘ scaledStencil x₀ c h) i₀
        (substencilPoly hMR (scaledStencil x₀ c h) (u ∘ scaledStencil x₀ c h) (rSel h)) i)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hk_lt : k₀ < M := (Finset.mem_Ico.mp hk₀).2
  have hc0 : Continuous (fun h : ℝ ↦ h ^ (M - k₀)) := continuous_pow (M - k₀)
  have hpow0 : Tendsto (fun h : ℝ ↦ h ^ (M - k₀)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [zero_pow (by omega : M - k₀ ≠ 0)] using
      (hc0.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simpa using ((isBigO_thresholdQuotient_sub_one hk₀ hMR hc hU hx₀ hu hderiv hi
    rSel).trans_tendsto hpow0).add_const (1 : ℝ)
/-- Eventual full-stencil acceptance (`thresholdIndexSet = Finset.univ`,
`contiguousThresholdStencil = Finset.univ`, and agreement with full-stencil extrapolation). -/
theorem eventually_thresholdExtrapolate_eq_full_stencil (hM : 1 ≤ M) (hMR : M ≤ R) {δ δ' : ℝ}
    (hδ : δ < 1) (hδ' : δ' < 1) {c : Fin R → ℝ} (hc : StrictMono c) {U : Set ℝ} (hU : IsOpen U)
    {x₀ : ℝ} (hx₀ : x₀ ∈ U) {u : ℝ → ℝ} (hu : ContDiffOn ℝ M u U)
    (hderiv : ∃ k₀ ∈ Finset.Ico 1 M, iteratedDeriv k₀ u x₀ ≠ 0) (cStar : ℝ) :
    let i₀ := closestNodeIdx (hM.trans hMR) c cStar
    ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      let xh := scaledStencil x₀ c h
      let uh := u ∘ xh
      let ph := substencilPoly hMR xh uh (smoothestSubstencilIdx hM hMR xh uh)
      thresholdIndexSet M δ xh uh i₀ ph = Finset.univ ∧
        contiguousThresholdStencil M δ xh uh i₀ ph = Finset.univ ∧
        thresholdExtrapolate hM hMR δ δ' xh uh (x₀ + cStar * h) =
          lagrangeStencilExtrapolate Finset.univ xh uh (x₀ + cStar * h) := by
  dsimp only; rcases hderiv with ⟨k₀, hk₀, hk₀_ne⟩
  let i₀ := closestNodeIdx (hM.trans hMR) c cStar
  let rSel : ℝ → Fin (R - M + 1) := fun h ↦
    smoothestSubstencilIdx hM hMR (scaledStencil x₀ c h) (u ∘ scaledStencil x₀ c h)
  have hev_nodes : ∀ i : Fin R, ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      i ∈ thresholdIndexSet M δ (scaledStencil x₀ c h) (u ∘ scaledStencil x₀ c h) i₀
        (substencilPoly hMR (scaledStencil x₀ c h) (u ∘ scaledStencil x₀ c h) (rSel h)) := by
    intro i; by_cases hi : i = i₀
    · subst hi; exact Filter.Eventually.of_forall fun _ ↦ base_mem_thresholdIndexSet M δ _ _ i₀ _
    · have hpos := eventually_pos_thresholdDenominator hk₀ hMR hc hU hx₀ hu hk₀_ne hi rSel
      have htend := tendsto_thresholdQuotient_one hk₀ hMR hc hU hx₀ hu hk₀_ne hi rSel
      have hev_q := (tendsto_const_nhds.sub (htend.const_mul δ)).eventually
        (Ioi_mem_nhds (by linarith : (0 : ℝ) < 1 - δ * 1))
      filter_upwards [hpos, hev_q] with h hden hq
      rw [mem_thresholdIndexSet_iff]; change 0 < 1 - δ * thresholdQuotient M _ _ _ _ _ at hq
      rw [thresholdQuotient_apply] at hq
      have hmul := mul_pos hden hq
      have hrew : ∀ d n : ℝ, d ≠ 0 → d * (1 - δ * (n / d)) = d - δ * n := fun d n hd ↦ by
        field_simp [hd]
      rw [hrew _ _ hden.ne', thresholdDenominator_apply, thresholdNumerator_apply] at hmul; linarith
  have hev_all : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      thresholdIndexSet M δ (scaledStencil x₀ c h) (u ∘ scaledStencil x₀ c h) i₀
        (substencilPoly hMR (scaledStencil x₀ c h) (u ∘ scaledStencil x₀ c h) (rSel h)) =
      Finset.univ := by
    filter_upwards [Filter.eventually_all.mpr hev_nodes] with h hall
    ext i; exact ⟨fun _ ↦ Finset.mem_univ i, fun _ ↦ hall i⟩
  have hev_apost : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      let xh := scaledStencil x₀ c h; let uh := u ∘ xh
      let ph := substencilPoly hMR xh uh (rSel h)
      let uStar := lagrangeStencilExtrapolate Finset.univ xh uh (x₀ + cStar * h)
      aposterioriFilter M δ' (xh i₀) (uh i₀) (x₀ + cStar * h) uStar ph = uStar := by
    by_cases hcStar : cStar = c i₀
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h); dsimp only
      have huStar : lagrangeStencilExtrapolate Finset.univ (scaledStencil x₀ c h)
          (u ∘ scaledStencil x₀ c h) (x₀ + cStar * h) = (u ∘ scaledStencil x₀ c h) i₀ := by
        rw [show x₀ + cStar * h = scaledStencil x₀ c h i₀ by simp [hcStar],
          lagrangeStencilExtrapolate_apply]
        exact Lagrange.eval_interpolate_at_node _
          (strictMono_scaledStencil x₀ hc hh).injective.injOn (Finset.mem_univ i₀)
      rw [aposterioriFilter_apply, huStar]; split_ifs <;> rfl
    · obtain ⟨γ, hγ, hev_lb⟩ :=
        eventually_derivCorrection_lower_bound hk₀ hMR hc hU hx₀ hu hk₀_ne rSel i₀ hcStar
      obtain ⟨C, hC_ev⟩ := (((isBigO_sub_substencilPoly_eval hM hMR hc hU hx₀ hu rSel cStar).sub
        (isBigO_sub_interpolate_scaledStencil hM hMR hc hU hx₀ hu cStar)).sub
        (isBigO_sub_substencilPoly_eval hM hMR hc hU hx₀ hu rSel (c i₀))).bound
      have hk_lt : k₀ < M := (Finset.mem_Ico.mp hk₀).2
      have hpow0 : Tendsto (fun h : ℝ ↦ h ^ (M - k₀)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc0 : Continuous (fun h : ℝ ↦ h ^ (M - k₀)) := continuous_pow (M - k₀)
        simpa [zero_pow (by omega : M - k₀ ≠ 0)] using
          (hc0.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have ht0 : Tendsto (fun h : ℝ ↦ |δ'| * max C 0 * h ^ (M - k₀)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using hpow0.const_mul (|δ'| * max C 0)
      filter_upwards [self_mem_nhdsWithin, hev_lb, hC_ev,
        ht0.eventually (Iic_mem_nhds (mul_pos (sub_pos.mpr hδ') hγ))] with h (hh : 0 < h) hlb hCb
        hsm
      dsimp only
      set xh := scaledStencil x₀ c h; set uh := u ∘ xh; set ph := substencilPoly hMR xh uh (rSel h)
      set uStar := lagrangeStencilExtrapolate Finset.univ xh uh (x₀ + cStar * h)
      set D := derivCorrection M (xh i₀) ph (x₀ + cStar * h)
      have hsm' : |δ'| * max C 0 * h ^ (M - k₀) ≤ (1 - δ') * γ := hsm
      have hid : (uStar - uh i₀) - (ph.eval (x₀ + cStar * h) - ph.eval (xh i₀)) =
          ((u (x₀ + cStar * h) - ph.eval (x₀ + cStar * h)) -
            (u (x₀ + cStar * h) - (Lagrange.interpolate Finset.univ xh uh).eval
              (x₀ + cStar * h))) - (u (x₀ + c i₀ * h) - ph.eval (x₀ + c i₀ * h)) := by
        rw [show uStar = (Lagrange.interpolate Finset.univ xh uh).eval (x₀ + cStar * h) from
          lagrangeStencilExtrapolate_apply _ _ _ _,
          show xh i₀ = x₀ + c i₀ * h from scaledStencil_apply x₀ c h i₀,
          show uh i₀ = u (x₀ + c i₀ * h) by simp [uh, xh]]; ring
      have hCb' := hCb.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg (h ^ M)))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_pos hh] at hCb'
      have hnd : |(|uStar - uh i₀| + D) - (|ph.eval (x₀ + cStar * h) - ph.eval (xh i₀)| + D)| ≤
          max C 0 * h ^ M := by
        rw [add_sub_add_right_eq_sub]; exact (abs_abs_sub_abs_le _ _).trans (hid ▸ hCb')
      have herr : |δ'| * (max C 0 * h ^ M) ≤ (1 - δ') * (γ * h ^ k₀) := by
        rw [show h ^ M = h ^ (M - k₀) * h ^ k₀ by rw [← pow_add, Nat.sub_add_cancel hk_lt.le],
          show |δ'| * (max C 0 * (h ^ (M - k₀) * h ^ k₀)) =
            (|δ'| * max C 0 * h ^ (M - k₀)) * h ^ k₀ by ring,
          show (1 - δ') * (γ * h ^ k₀) = ((1 - δ') * γ) * h ^ k₀ by ring]
        exact mul_le_mul_of_nonneg_right hsm' (pow_nonneg hh.le k₀)
      have hineq := threshold_filter_le hδ' hnd herr
        (hlb.trans (le_add_of_nonneg_left (abs_nonneg _)))
      rw [aposterioriFilter_apply]; exact ite_eq_left_iff.mpr fun hnot ↦ absurd hineq hnot
  filter_upwards [self_mem_nhdsWithin, hev_all, hev_apost] with h (hh : 0 < h) hset hapost
  have hi₀_eq := closestNodeIdx_scaledStencil (hM.trans hMR) x₀ c hh cStar
  have hcontig : contiguousThresholdStencil M δ (scaledStencil x₀ c h) (u ∘ scaledStencil x₀ c h)
      i₀ (substencilPoly hMR (scaledStencil x₀ c h) (u ∘ scaledStencil x₀ c h) (rSel h)) =
      Finset.univ := by rw [contiguousThresholdStencil_def, hset, contiguousStencil_univ]
  refine ⟨hset, hcontig, ?_⟩
  rw [thresholdExtrapolate_apply, hi₀_eq]
  change aposterioriFilter M δ' _ _ (x₀ + cStar * h)
    (lagrangeStencilExtrapolate
      (contiguousThresholdStencil M δ (scaledStencil x₀ c h) (u ∘ scaledStencil x₀ c h) i₀
        (substencilPoly hMR (scaledStencil x₀ c h) (u ∘ scaledStencil x₀ c h) (rSel h)))
      (scaledStencil x₀ c h) (u ∘ scaledStencil x₀ c h) (x₀ + cStar * h)) _ = _
  rw [hcontig]; exact hapost
/-- Full `O(h^R)` smooth extrapolation accuracy when `ContDiffOn ℝ R u U` and `δ < 1`, `δ' < 1`. -/
theorem isBigO_sub_thresholdExtrapolate (hM : 1 ≤ M) (hMR : M ≤ R) {δ δ' : ℝ} (hδ : δ < 1)
    (hδ' : δ' < 1) {c : Fin R → ℝ} (hc : StrictMono c) {U : Set ℝ} (hU : IsOpen U) {x₀ : ℝ}
    (hx₀ : x₀ ∈ U) {u : ℝ → ℝ} (hu : ContDiffOn ℝ R u U)
    (hderiv : ∃ k₀ ∈ Finset.Ico 1 M, iteratedDeriv k₀ u x₀ ≠ 0) (cStar : ℝ) :
    (fun h : ℝ ↦ u (x₀ + cStar * h) -
      thresholdExtrapolate hM hMR δ δ' (scaledStencil x₀ c h) (u ∘ scaledStencil x₀ c h)
        (x₀ + cStar * h)) =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ R) := by
  have hev := eventually_thresholdExtrapolate_eq_full_stencil hM hMR hδ hδ' hc hU hx₀
    (hu.of_le (by exact_mod_cast hMR)) hderiv cStar
  refine (isBigO_sub_interpolate_scaledStencil (hM.trans hMR) le_rfl hc hU hx₀ hu cStar).congr'
    ?_ Filter.EventuallyEq.rfl
  filter_upwards [hev] with h hh_eq; rw [hh_eq.2.2, lagrangeStencilExtrapolate_apply]
end DerivativeConvergenceAndFullStencil

/-! ### 3. Example 2: Omitting `D(x_i)` Causes Node Rejection Near Smooth Extrema -/
section ErraticOmissionWithoutDerivCorrection
/-- Uncorrected threshold index set omitting `D(x_i)`: tests `δ * |u_i - u_{i_0}| ≤ |v_i - u_{i_0}|`
as in Section 5.1 Example 2. -/
noncomputable def thresholdIndexSetNoDeriv {R : ℕ} (δ : ℝ) (x u : Fin R → ℝ) (i₀ : Fin R)
    (p : Polynomial ℝ) : Finset (Fin R) :=
  @Finset.filter (Fin R) (fun i ↦ δ * |u i - u i₀| ≤ |candidateVal u i₀ p x i - u i₀|)
    (Classical.decPred _) Finset.univ
lemma thresholdIndexSetNoDeriv_def {R : ℕ} : @thresholdIndexSetNoDeriv R = fun δ x u i₀ p ↦
    @Finset.filter (Fin R) (fun i ↦ δ * |u i - u i₀| ≤ |candidateVal u i₀ p x i - u i₀|)
      (Classical.decPred _) Finset.univ := by rfl
@[simp, grind =] lemma mem_thresholdIndexSetNoDeriv_iff {R : ℕ} {δ : ℝ} {x u : Fin R → ℝ}
    {i₀ i : Fin R} {p : Polynomial ℝ} : i ∈ thresholdIndexSetNoDeriv δ x u i₀ p ↔
      δ * |u i - u i₀| ≤ |candidateVal u i₀ p x i - u i₀| := by
  simp [thresholdIndexSetNoDeriv, @Finset.mem_filter]
/-- Fixed smooth polynomial `u(x) = x^2 + x^3` with `u'(0) = 0` and `u''(0) = 2 ≠ 0`. -/
def erraticSmoothFn (x : ℝ) : ℝ := x ^ 2 + x ^ 3
lemma erraticSmoothFn_def : erraticSmoothFn = fun x : ℝ ↦ x ^ 2 + x ^ 3 := by rfl
@[simp, grind =] lemma erraticSmoothFn_apply (x : ℝ) : erraticSmoothFn x = x ^ 2 + x ^ 3 := by rfl
/-- Derivatives of `erraticSmoothFn` at the smooth extremum `0`: `u'(0) = 0` and `u''(0) = 2`. -/
theorem deriv_erraticSmoothFn_zero :
    deriv erraticSmoothFn 0 = 0 ∧ iteratedDeriv 2 erraticSmoothFn 0 = 2 := by
  have hd1 : deriv erraticSmoothFn = fun x : ℝ ↦ 2 * x + 3 * x ^ 2 := funext fun x ↦ by
    rw [erraticSmoothFn_def]; convert ((hasDerivAt_pow 2 x).add (hasDerivAt_pow 3 x)).deriv using 1
    ring
  have hd2_at : HasDerivAt (fun x : ℝ ↦ 2 * x + 3 * x ^ 2) (2 * 1 + 3 * (2 * (0 : ℝ) ^ 1)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_mul 2).add ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 3)
  refine ⟨by rw [hd1]; ring, ?_⟩
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2_at.deriv]; ring
/-- Five-point equispaced stencil `x_k(h) = (k - 2) h - (1 / 2) h^2` converging to `0`. -/
noncomputable def erraticNodes (h : ℝ) (k : Fin 5) : ℝ :=
  ((k.val : ℝ) - 2) * h - (1 / 2 : ℝ) * h ^ 2
lemma erraticNodes_def (h : ℝ) :
    erraticNodes h = fun k : Fin 5 ↦ ((k.val : ℝ) - 2) * h - (1 / 2 : ℝ) * h ^ 2 := by rfl
@[simp, grind =] lemma erraticNodes_apply (h : ℝ) (k : Fin 5) :
    erraticNodes h k = ((k.val : ℝ) - 2) * h - (1 / 2 : ℝ) * h ^ 2 := by rfl
/-- Ghost extrapolation target `x^*(h) = -3 h - (1 / 2) h^2` converging to `0` as `h → 0⁺`. -/
noncomputable def erraticTarget (h : ℝ) : ℝ := -3 * h - (1 / 2 : ℝ) * h ^ 2
lemma erraticTarget_def : erraticTarget = fun h : ℝ ↦ -3 * h - (1 / 2 : ℝ) * h ^ 2 := by rfl
@[simp, grind =] lemma erraticTarget_apply (h : ℝ) :
    erraticTarget h = -3 * h - (1 / 2 : ℝ) * h ^ 2 := by rfl
/-- For `0 < h`, `erraticNodes h` is strictly increasing. -/
theorem strictMono_erraticNodes {h : ℝ} (hh : 0 < h) : StrictMono (erraticNodes h) := fun i j hij ↦
  by simp only [erraticNodes_apply]; nlinarith [show (i.val : ℝ) < j.val from Nat.cast_lt.mpr hij]
/-- For `0 < h`, the closest stencil node to `erraticTarget h` is index `0`. -/
theorem closestNodeIdx_erraticNodes {h : ℝ} (hh : 0 < h) :
    closestNodeIdx (by decide : 1 ≤ 5) (erraticNodes h) (erraticTarget h) = 0 :=
  closestNodeIdx_eq_zero_of_le_first (by decide : 1 ≤ 5) (strictMono_erraticNodes hh) (by
    simp only [erraticTarget_apply, erraticNodes_apply, Nat.cast_zero]; linarith)
private lemma quad_poly_props (a b c : ℝ) :
    let P := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
    P.natDegree ≤ 2 ∧ P.derivative = Polynomial.C (2 * a) * Polynomial.X + Polynomial.C b ∧
      (Polynomial.C (2 * a) * Polynomial.X + Polynomial.C b).derivative =
        Polynomial.C (2 * a) := by
  dsimp only
  have hd1 : (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
      Polynomial.C c).derivative = Polynomial.C (2 * a) * Polynomial.X + Polynomial.C b := by
    rw [Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_C_mul,
      Polynomial.derivative_C_mul, Polynomial.derivative_C, Polynomial.derivative_X_pow,
      Polynomial.derivative_X, show (2 - 1 : ℕ) = 1 from rfl, pow_one, ← mul_assoc, ← map_mul,
      mul_comm a, Nat.cast_ofNat, mul_one, add_zero]
  have hd2 : (Polynomial.C (2 * a) * Polynomial.X + Polynomial.C b).derivative =
      Polynomial.C (2 * a) := by
    rw [Polynomial.derivative_add, Polynomial.derivative_C_mul, Polynomial.derivative_X,
      Polynomial.derivative_C, mul_one, add_zero]
  refine ⟨(Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp)), hd1, hd2⟩
  exact (Polynomial.natDegree_add_le _ _).trans (max_le
    ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
    ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
private noncomputable def erraticSubstencilExplicit (h : ℝ) (r : Fin 3) : Polynomial ℝ :=
  let s : ℝ := ((r.val : ℝ) - 1) * h - (1 / 2 : ℝ) * h ^ 2
  Polynomial.C (1 + 3 * s) * Polynomial.X ^ 2 +
    Polynomial.C (h ^ 2 - 3 * s ^ 2) * Polynomial.X + Polynomial.C (s ^ 3 - s * h ^ 2)
private lemma substencilPoly_erratic_eq {h : ℝ} (hh : 0 < h) (r : Fin 3) :
    substencilPoly (by decide : 3 ≤ 5) (erraticNodes h) (erraticSmoothFn ∘ erraticNodes h) r =
      erraticSubstencilExplicit h r := by
  let s : ℝ := ((r.val : ℝ) - 1) * h - (1 / 2 : ℝ) * h ^ 2
  have hdeg : (erraticSubstencilExplicit h r).natDegree < 3 :=
    Nat.lt_succ_of_le (quad_poly_props (1 + 3 * s) (h ^ 2 - 3 * s ^ 2) (s ^ 3 - s * h ^ 2)).1
  have hdeg' : (erraticSubstencilExplicit h r).degree < (Finset.univ : Finset (Fin 3)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hdeg)
  rw [substencilPoly_apply]
  have hvals : substencilValues (by decide : 3 ≤ 5) (erraticSmoothFn ∘ erraticNodes h) r =
      fun j : Fin 3 ↦ (erraticSubstencilExplicit h r).eval
        (substencilNodes (by decide : 3 ≤ 5) (erraticNodes h) r j) := by
    ext j
    simp only [substencilValues_apply, substencilNodes_apply, Function.comp_apply,
      erraticSmoothFn_apply, erraticNodes_apply, erraticSubstencilExplicit, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    fin_cases j <;> dsimp [s] <;> push_cast <;> ring
  rw [hvals]
  exact (Lagrange.eq_interpolate
    (strictMono_substencilNodes (by decide : 3 ≤ 5) (strictMono_erraticNodes hh) r).injective.injOn
    hdeg').symm
private lemma substencilIndicator_erratic_formula {h : ℝ} (hh : 0 < h) (r : Fin 3) :
    let s : ℝ := ((r.val : ℝ) - 1) * h - (1 / 2 : ℝ) * h ^ 2
    substencilIndicator (by decide : 1 ≤ 3) (by decide : 3 ≤ 5) (erraticNodes h)
        (erraticSmoothFn ∘ erraticNodes h) r =
      4 * h ^ 2 * (2 * s + 3 * s ^ 2 + h ^ 2) ^ 2 + (208 / 3 : ℝ) * h ^ 4 * (1 + 3 * s) ^ 2 := by
  dsimp only
  let s : ℝ := ((r.val : ℝ) - 1) * h - (1 / 2 : ℝ) * h ^ 2
  rcases quad_poly_props (1 + 3 * s) (h ^ 2 - 3 * s ^ 2) (s ^ 3 - s * h ^ 2) with ⟨_, hp1, hp2⟩
  have ha : erraticNodes h ⟨r.val, by omega⟩ = s - h := by
    simp only [erraticNodes_apply]; dsimp [s]; ring
  have hb : erraticNodes h ⟨r.val + 3 - 1, by omega⟩ = s + h := by
    rw [erraticNodes_apply]
    have hidx : ((r.val + 3 - 1 : ℕ) : ℝ) = (r.val : ℝ) + 2 := by
      exact_mod_cast (show r.val + 3 - 1 = r.val + 2 by omega)
    dsimp only; rw [hidx]; dsimp [s]; ring
  rw [substencilIndicator_apply, substencilPoly_erratic_eq hh r, polySmoothnessIndicator_apply,
    show Finset.Ico 1 3 = {1, 2} by decide, Finset.sum_pair (by decide), ha, hb,
    show (s + h) - (s - h) = 2 * h by ring]
  change (∫ t in (s - h)..(s + h),
        (2 * h) ^ 1 * ((erraticSubstencilExplicit h r).derivative.eval t) ^ 2) +
      (∫ t in (s - h)..(s + h),
        (2 * h) ^ 3 * ((erraticSubstencilExplicit h r).derivative.derivative.eval t) ^ 2) = _
  dsimp only [erraticSubstencilExplicit]; rw [hp1, hp2]
  let A : ℝ := 2 * s + 3 * s ^ 2 + h ^ 2; let B : ℝ := 2 * (1 + 3 * s)
  have hlin : ∀ t : ℝ, (2 * h) ^ 1 * ((Polynomial.C (2 * (1 + 3 * s)) * Polynomial.X +
        Polynomial.C (h ^ 2 - 3 * s ^ 2)).eval t) ^ 2 =
      2 * h * A ^ 2 + (4 * h * A * B) * (t - s) + (2 * h * B ^ 2) * (t - s) ^ 2 := fun t ↦ by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    dsimp [A, B]; ring
  have hc_ev : ∀ t : ℝ,
      ((Polynomial.C (2 * (1 + 3 * s)) : Polynomial ℝ).eval t) ^ 2 = (2 * (1 + 3 * s)) ^ 2 :=
    fun _ ↦ by rw [Polynomial.eval_C]
  simp_rw [hlin, hc_ev]
  have hc1 : IntervalIntegrable (fun _ : ℝ ↦ 2 * h * A ^ 2) MeasureTheory.volume
      (s - h) (s + h) := continuous_const.intervalIntegrable _ _
  have hc2 : IntervalIntegrable (fun t : ℝ ↦ (4 * h * A * B) * (t - s)) MeasureTheory.volume
      (s - h) (s + h) :=
    (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _
  have hc3 : IntervalIntegrable (fun t : ℝ ↦ (2 * h * B ^ 2) * (t - s) ^ 2) MeasureTheory.volume
      (s - h) (s + h) :=
    (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hc1.add hc2) hc3, intervalIntegral.integral_add hc1 hc2,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right (fun u ↦ u) s,
    intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ 2) s, intervalIntegral.integral_const]
  simp only [sub_sub_cancel_left, add_sub_cancel_left, smul_eq_mul]
  have hp_one : ∫ u in (-h)..h, u = 0 := by simp
  have hp_two : ∫ u in (-h)..h, u ^ 2 = (2 / 3 : ℝ) * h ^ 3 := by rw [integral_pow]; ring
  rw [hp_one, hp_two]; dsimp [A, B]; ring
private lemma eventually_smoothestSubstencilIdx_erratic :
    ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      smoothestSubstencilIdx (by decide : 1 ≤ 3) (by decide : 3 ≤ 5) (erraticNodes h)
        (erraticSmoothFn ∘ erraticNodes h) = 1 := by
  let ind (h : ℝ) (r : Fin 3) : ℝ := substencilIndicator (by decide : 1 ≤ 3) (by decide : 3 ≤ 5)
    (erraticNodes h) (erraticSmoothFn ∘ erraticNodes h) r
  have hlim : ∀ r : Fin 3, Tendsto (fun h : ℝ ↦ ind h r / h ^ 4) (𝓝[>] (0 : ℝ))
      (𝓝 (if r = 1 then (208 / 3 : ℝ) else 256 / 3)) := fun r ↦ by
    let g : ℝ → ℝ := fun h ↦
      let c : ℝ := (r.val : ℝ) - 1
      4 * (2 * c + 3 * c ^ 2 * h - 3 * c * h ^ 2 + (3 / 4 : ℝ) * h ^ 3) ^ 2 +
        (208 / 3 : ℝ) * (1 + 3 * c * h - (3 / 2 : ℝ) * h ^ 2) ^ 2
    have heq : (fun h : ℝ ↦ ind h r / h ^ 4) =ᶠ[𝓝[>] (0 : ℝ)] g := by
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      dsimp only [ind, g]; rw [substencilIndicator_erratic_formula hh r]; field_simp [hh.ne']; ring
    have hc : Continuous g := by dsimp [g]; fun_prop
    have ht0 : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (if r = 1 then (208 / 3 : ℝ) else 256 / 3)) := by
      convert (hc.tendsto 0).mono_left nhdsWithin_le_nhds using 2
      fin_cases r <;> simp [g] <;> norm_num
    exact ht0.congr' heq.symm
  have hev1 := (hlim 1).eventually (Iio_mem_nhds (by norm_num : (208 / 3 : ℝ) < 75))
  have hev0 := (hlim 0).eventually (Ioi_mem_nhds (by norm_num : (80 : ℝ) < 256 / 3))
  have hev2 := (hlim 2).eventually (Ioi_mem_nhds (by norm_num : (80 : ℝ) < 256 / 3))
  filter_upwards [self_mem_nhdsWithin, hev1, hev0, hev2] with h (hh : 0 < h) h1 h0 h2
  have hp4 : 0 < h ^ 4 := pow_pos hh 4
  have hlt0 : ind h 1 < ind h 0 :=
    (div_lt_div_iff_of_pos_right hp4).mp (h1.trans (by linarith : (75 : ℝ) < ind h 0 / h ^ 4))
  have hlt2 : ind h 1 < ind h 2 :=
    (div_lt_div_iff_of_pos_right hp4).mp (h1.trans (by linarith : (75 : ℝ) < ind h 2 / h ^ 4))
  have hsm_cur := isSmoothestSubstencil_smoothestSubstencilIdx (by decide : 1 ≤ 3)
    (by decide : 3 ≤ 5) (erraticNodes h) (erraticSmoothFn ∘ erraticNodes h)
  generalize smoothestSubstencilIdx (by decide : 1 ≤ 3) (by decide : 3 ≤ 5)
    (erraticNodes h) (erraticSmoothFn ∘ erraticNodes h) = r₀ at hsm_cur
  rw [isSmoothestSubstencil_iff] at hsm_cur
  fin_cases r₀
  · exact absurd (hsm_cur 1) hlt0.not_ge
  · rfl
  · exact absurd (hsm_cur 1) hlt2.not_ge
/-- Example 2: without `D(x_i)`, for EVERY `0 < δ` (including `δ = 1 / 5` from
Table 6), node `(4 : Fin 5)` is eventually rejected on `u(x) = x^2 + x^3` as `h → 0⁺`. -/
theorem eventually_notMem_thresholdIndexSetNoDeriv_erratic {δ : ℝ} (hδ : 0 < δ) :
    let hM : 1 ≤ 3 := by decide
    let hMR : 3 ≤ 5 := by decide
    ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      let xh := erraticNodes h
      let uh := erraticSmoothFn ∘ xh
      let ph := substencilPoly hMR xh uh (smoothestSubstencilIdx hM hMR xh uh)
      (4 : Fin 5) ∉ thresholdIndexSetNoDeriv δ xh uh 0 ph := by
  dsimp only
  have hc : ContinuousAt (fun h : ℝ ↦ h ^ 2 / (4 + h ^ 2)) 0 :=
    (continuous_pow 2).continuousAt.div
      (continuous_const.add (continuous_pow 2)).continuousAt (by norm_num)
  have hrat : Tendsto (fun h : ℝ ↦ h ^ 2 / (4 + h ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, eventually_smoothestSubstencilIdx_erratic,
    hrat.eventually (Iio_mem_nhds hδ)] with h (hh : 0 < h) hr₀ hlt
  rw [hr₀, substencilPoly_erratic_eq hh 1, mem_thresholdIndexSetNoDeriv_iff]
  have hu_diff : (erraticSmoothFn ∘ erraticNodes h) 4 - (erraticSmoothFn ∘ erraticNodes h) 0 =
      3 * h ^ 3 * (4 + h ^ 2) := by
    simp only [Function.comp_apply, erraticSmoothFn_apply, erraticNodes_apply, Fin.val_zero,
      Nat.cast_zero, show ((4 : Fin 5).val : ℝ) = 4 by norm_num]; ring
  have hv_diff : candidateVal (erraticSmoothFn ∘ erraticNodes h) 0
        (erraticSubstencilExplicit h 1) (erraticNodes h) 4 -
      (erraticSmoothFn ∘ erraticNodes h) 0 = 3 * h ^ 5 := by
    rw [candidateVal_sub_base]
    simp only [erraticSubstencilExplicit, erraticNodes_apply, Fin.val_one, Nat.cast_one,
      Fin.val_zero, Nat.cast_zero, show ((4 : Fin 5).val : ℝ) = 4 by norm_num,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X]; ring
  rw [hu_diff, hv_diff, abs_of_pos (by positivity), abs_of_pos (by positivity)]
  intro hineq
  have hle_div : δ ≤ (3 * h ^ 5) / (3 * h ^ 3 * (4 + h ^ 2)) :=
    (le_div_iff₀ (by positivity)).mpr hineq
  have hsimp : (3 * h ^ 5) / (3 * h ^ 3 * (4 + h ^ 2)) = h ^ 2 / (4 + h ^ 2) := by
    field_simp [hh.ne', (show (4 + h ^ 2 : ℝ) ≠ 0 by positivity)]
  have hlt' : h ^ 2 / (4 + h ^ 2) < δ := hlt
  linarith [hle_div, hsimp ▸ hlt']
/-- Contrast with `D(x_i)` included: for EVERY `δ < 1` and `δ' < 1`, eventually `thresholdIndexSet
3 δ = Finset.univ`, `contiguousThresholdStencil 3 δ = Finset.univ`, and `thresholdExtrapolate`
reproduces `erraticSmoothFn (erraticTarget h)` exactly. -/
theorem eventually_thresholdIndexSet_erratic_eq_univ {δ δ' : ℝ} (hδ : δ < 1) (hδ' : δ' < 1) :
    let hM : 1 ≤ 3 := by decide
    let hMR : 3 ≤ 5 := by decide
    ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      let xh := erraticNodes h
      let uh := erraticSmoothFn ∘ xh
      let ph := substencilPoly hMR xh uh (smoothestSubstencilIdx hM hMR xh uh)
      thresholdIndexSet 3 δ xh uh 0 ph = Finset.univ ∧
        contiguousThresholdStencil 3 δ xh uh 0 ph = Finset.univ ∧
        thresholdExtrapolate hM hMR δ δ' xh uh (erraticTarget h) =
          erraticSmoothFn (erraticTarget h) := by
  dsimp only
  have ht1 : Tendsto (fun h : ℝ ↦ |δ| * 12 * h) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (continuous_id.const_mul (|δ| * 12)).tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto (fun h : ℝ ↦ |δ'| * 18 * h) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (continuous_id.const_mul (|δ'| * 18)).tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hev_hhalf : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), h < 1 / 2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [self_mem_nhdsWithin, eventually_smoothestSubstencilIdx_erratic, hev_hhalf,
    ht1.eventually (Iic_mem_nhds (by linarith : (0 : ℝ) < (1 - δ) * 1)),
    ht2.eventually (Iic_mem_nhds (by linarith : (0 : ℝ) < (1 - δ') * 1))] with
    h (hh : 0 < h) hr₀ hh_half hδ_sm hδ'_sm
  let xh := erraticNodes h; let uh := erraticSmoothFn ∘ xh
  let P1 := erraticSubstencilExplicit h 1
  have hδ_sm' : |δ| * 12 * h ≤ (1 - δ) * 1 := hδ_sm
  have hδ'_sm' : |δ'| * 18 * h ≤ (1 - δ') * 1 := hδ'_sm
  have hp_eq : substencilPoly (by decide : 3 ≤ 5) xh uh
      (smoothestSubstencilIdx (by decide : 1 ≤ 3) (by decide : 3 ≤ 5) xh uh) = P1 := by
    rw [hr₀]; exact substencilPoly_erratic_eq hh 1
  have hp1_d2 : ∀ z : ℝ, (Polynomial.derivative^[2] P1).eval z = 2 - 3 * h ^ 2 := fun z ↦ by
    let s1 : ℝ := ((1 : ℝ) - 1) * h - (1 / 2 : ℝ) * h ^ 2
    rcases quad_poly_props (1 + 3 * s1) (h ^ 2 - 3 * s1 ^ 2) (s1 ^ 3 - s1 * h ^ 2) with
      ⟨_, hd1, hd2⟩
    change (P1.derivative.derivative).eval z = _
    dsimp only [P1, erraticSubstencilExplicit]; simp only [Fin.val_one, Nat.cast_one]
    rw [hd1, hd2, Polynomial.eval_C]; dsimp [s1]; ring
  have hd2_ge1 : 1 ≤ |2 - 3 * h ^ 2| := (show 1 ≤ 2 - 3 * h ^ 2 by nlinarith).trans (le_abs_self _)
  have hD_lb : ∀ z : ℝ, |z - xh 0| ^ 2 ≤ derivCorrection 3 (xh 0) P1 z := fun z ↦ by
    rw [derivCorrection_apply]
    let term := fun j : ℕ ↦ |(z - xh 0) ^ j * (Polynomial.derivative^[j] P1).eval (xh 0)|
    refine le_trans ?_ (Finset.single_le_sum (f := term) (fun _ _ ↦ abs_nonneg _)
      (show 2 ∈ Finset.Ico 1 3 by decide))
    dsimp only [term]; rw [hp1_d2, abs_mul, abs_pow]
    exact le_mul_of_one_le_right (by positivity) hd2_ge1
  have hset : thresholdIndexSet 3 δ xh uh 0 P1 = Finset.univ := by
    ext i; simp only [Finset.mem_univ, iff_true]
    by_cases hi0 : i = 0
    · subst hi0; exact base_mem_thresholdIndexSet 3 δ xh uh 0 P1
    · rw [mem_thresholdIndexSet_iff]
      have hge1 : (1 : ℝ) ≤ i.val :=
        by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun hv ↦ hi0 (Fin.ext hv))
      have hdist : h ≤ |xh i - xh 0| := by
        rw [show xh i - xh 0 = (i.val : ℝ) * h by
          simp only [xh, erraticNodes_apply, Fin.val_zero, Nat.cast_zero]; ring,
          abs_of_pos (by positivity)]; nlinarith
      have herr_i : |(uh i - uh 0) - (candidateVal uh 0 P1 xh i - uh 0)| ≤ 12 * h ^ 3 := by
        rw [candidateVal_sub_base]
        have hval : (uh i - uh 0) - (P1.eval (xh i) - P1.eval (xh 0)) =
            (if i = 4 then (12 : ℝ) else 6) * h ^ 3 := by
          fin_cases i
          · exact absurd rfl hi0
          all_goals
            simp only [uh, xh, P1, Function.comp_apply, erraticSmoothFn_apply,
              erraticSubstencilExplicit, erraticNodes_apply, Polynomial.eval_add,
              Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
            push_cast; norm_num; ring
        rw [hval, abs_mul, abs_of_pos (pow_pos hh 3)]
        have hcoeff : |(if i = 4 then (12 : ℝ) else 6)| ≤ 12 := by split_ifs <;> norm_num
        exact mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hh.le 3)
      have hnd : |(|uh i - uh 0| + derivCorrection 3 (xh 0) P1 (xh i)) -
          (|candidateVal uh 0 P1 xh i - uh 0| + derivCorrection 3 (xh 0) P1 (xh i))| ≤
          12 * h ^ 3 := by
        rw [add_sub_add_right_eq_sub]; exact (abs_abs_sub_abs_le _ _).trans herr_i
      have herr : |δ| * (12 * h ^ 3) ≤ (1 - δ) * h ^ 2 := by
        calc |δ| * (12 * h ^ 3) = (|δ| * 12 * h) * h ^ 2 := by ring
          _ ≤ ((1 - δ) * 1) * h ^ 2 := mul_le_mul_of_nonneg_right hδ_sm' (sq_nonneg h)
          _ = (1 - δ) * h ^ 2 := by ring
      exact threshold_filter_le hδ hnd herr
        (((pow_le_pow_left₀ hh.le hdist 2).trans (hD_lb (xh i))).trans
          (le_add_of_nonneg_left (abs_nonneg _)))
  have hcontig : contiguousThresholdStencil 3 δ xh uh 0 P1 = Finset.univ := by
    rw [contiguousThresholdStencil_def, hset, contiguousStencil_univ]
  let Q : Polynomial ℝ := Polynomial.X ^ 2 + Polynomial.X ^ 3
  have hQ_eval : ∀ z : ℝ, Q.eval z = erraticSmoothFn z := fun z ↦ by simp [Q]
  have hQ_deg : Q.degree < (Finset.univ : Finset (Fin 5)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have hnd : Q.natDegree ≤ 3 := (Polynomial.natDegree_add_le _ _).trans (by simp)
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_of_le_of_lt hnd (by decide : 3 < 5)))
  have huStar : lagrangeStencilExtrapolate Finset.univ xh uh (erraticTarget h) =
      erraticSmoothFn (erraticTarget h) := by
    rw [lagrangeStencilExtrapolate_apply,
      show uh = fun i ↦ Q.eval (xh i) by ext i; simp [uh, hQ_eval],
      ← Lagrange.eq_interpolate (strictMono_erraticNodes hh).injective.injOn hQ_deg, hQ_eval]
  refine ⟨hp_eq ▸ hset, hp_eq ▸ hcontig, ?_⟩
  rw [thresholdExtrapolate_apply, closestNodeIdx_erraticNodes hh, hp_eq, hcontig, huStar,
    aposterioriFilter_apply]
  have hdist_star : |erraticTarget h - xh 0| = h := by
    rw [show erraticTarget h - xh 0 = -h by
      simp only [erraticTarget_apply, xh, erraticNodes_apply, Fin.val_zero, Nat.cast_zero]; ring,
      abs_neg, abs_of_pos hh]
  have hval : (erraticSmoothFn (erraticTarget h) - uh 0) -
      (P1.eval (erraticTarget h) - P1.eval (xh 0)) = -18 * h ^ 3 := by
    simp only [uh, xh, P1, Function.comp_apply, erraticSmoothFn_apply, erraticTarget_apply,
      erraticSubstencilExplicit, erraticNodes_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero,
      Nat.cast_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]; ring
  have hndS : |(|erraticSmoothFn (erraticTarget h) - uh 0| +
        derivCorrection 3 (xh 0) P1 (erraticTarget h)) -
      (|P1.eval (erraticTarget h) - P1.eval (xh 0)| +
        derivCorrection 3 (xh 0) P1 (erraticTarget h))| ≤ 18 * h ^ 3 := by
    rw [add_sub_add_right_eq_sub]; refine (abs_abs_sub_abs_le _ _).trans ?_
    rw [hval, abs_mul, show |(-18 : ℝ)| = 18 by norm_num, abs_of_pos (pow_pos hh 3)]
  have herrS : |δ'| * (18 * h ^ 3) ≤ (1 - δ') * h ^ 2 := by
    calc |δ'| * (18 * h ^ 3) = (|δ'| * 18 * h) * h ^ 2 := by ring
      _ ≤ ((1 - δ') * 1) * h ^ 2 := mul_le_mul_of_nonneg_right hδ'_sm' (sq_nonneg h)
      _ = (1 - δ') * h ^ 2 := by ring
  have hD_star := hD_lb (erraticTarget h); rw [hdist_star] at hD_star
  have hineqS := threshold_filter_le hδ' hndS herrS
    (hD_star.trans (le_add_of_nonneg_left (abs_nonneg _)))
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd hineqS hnot
end ErraticOmissionWithoutDerivCorrection

/-! ### 4. Two-Stage 2D Normal-Line & Rotated Solid-Wall Vector Extrapolation -/
section TwoStageNormalLine2D
variable {R M : ℕ}
private lemma ext_fin2 {u w : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = w 0) (h1 : u 1 = w 1) :
    u = w := by ext i; fin_cases i; exacts [h0, h1]
/-- Step ratio `α ≥ 1` along the 2D normal line `cStar + s • (p - cStar)`. -/
noncomputable def normalStepRatio2D (cStar p : EuclideanSpace ℝ (Fin 2)) (hx hy : ℝ) : ℝ :=
  let v := p - cStar
  if |v 1| ≤ |v 0| then (CartesianMesh.outwardRound (v 0 / hx) : ℝ) * hx / v 0
  else (CartesianMesh.outwardRound (v 1 / hy) : ℝ) * hy / v 1
lemma normalStepRatio2D_def : normalStepRatio2D = fun cStar p hx hy ↦
    let v := p - cStar
    if |v 1| ≤ |v 0| then (CartesianMesh.outwardRound (v 0 / hx) : ℝ) * hx / v 0
    else (CartesianMesh.outwardRound (v 1 / hy) : ℝ) * hy / v 1 := by rfl
@[simp, grind =] lemma normalStepRatio2D_apply (cStar p : EuclideanSpace ℝ (Fin 2)) (hx hy : ℝ) :
    normalStepRatio2D cStar p hx hy =
      if |(p - cStar) 1| ≤ |(p - cStar) 0| then
        (CartesianMesh.outwardRound ((p - cStar) 0 / hx) : ℝ) * hx / (p - cStar) 0
      else
        (CartesianMesh.outwardRound ((p - cStar) 1 / hy) : ℝ) * hy / (p - cStar) 1 := by rfl
/-- Normal-line parameter `s_i = (i + 1) * normalStepRatio2D` for outflow nodes
`N'_1, ..., N'_R`. -/
noncomputable def normalParamOutflow2D (cStar p : EuclideanSpace ℝ (Fin 2)) (hx hy : ℝ)
    (i : Fin R) : ℝ := ((i.val + 1 : ℕ) : ℝ) * normalStepRatio2D cStar p hx hy
lemma normalParamOutflow2D_def (cStar p : EuclideanSpace ℝ (Fin 2)) (hx hy : ℝ) :
    @normalParamOutflow2D R cStar p hx hy =
      fun i : Fin R ↦ ((i.val + 1 : ℕ) : ℝ) * normalStepRatio2D cStar p hx hy := by rfl
@[simp, grind =] lemma normalParamOutflow2D_apply (cStar p : EuclideanSpace ℝ (Fin 2)) (hx hy : ℝ)
    (i : Fin R) : normalParamOutflow2D cStar p hx hy i =
      ((i.val + 1 : ℕ) : ℝ) * normalStepRatio2D cStar p hx hy := by rfl
/-- Normal-line parameter `s_i` for inflow/Dirichlet nodes `{p, N'_2, ...}` (`s_0 = 1` at `p`). -/
noncomputable def normalParamInflow2D (cStar p : EuclideanSpace ℝ (Fin 2)) (hx hy : ℝ)
    (i : Fin R) : ℝ :=
  if i.val = 0 then 1 else ((i.val + 1 : ℕ) : ℝ) * normalStepRatio2D cStar p hx hy
lemma normalParamInflow2D_def (cStar p : EuclideanSpace ℝ (Fin 2)) (hx hy : ℝ) :
    @normalParamInflow2D R cStar p hx hy = fun i : Fin R ↦
      if i.val = 0 then 1 else ((i.val + 1 : ℕ) : ℝ) * normalStepRatio2D cStar p hx hy := by rfl
@[simp, grind =] lemma normalParamInflow2D_apply (cStar p : EuclideanSpace ℝ (Fin 2)) (hx hy : ℝ)
    (i : Fin R) : normalParamInflow2D cStar p hx hy i =
      if i.val = 0 then 1 else ((i.val + 1 : ℕ) : ℝ) * normalStepRatio2D cStar p hx hy := by rfl
private lemma one_le_normalStepRatio2D {cStar p : EuclideanSpace ℝ (Fin 2)} (hp : p - cStar ≠ 0)
    {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) : 1 ≤ normalStepRatio2D cStar p hx hy := by
  rw [normalStepRatio2D_apply]; split_ifs with hdom
  · exact CartesianMesh.one_le_outwardRound_mul_div (fun h0 ↦
      hp (ext_fin2 h0 (abs_nonpos_iff.mp (by rwa [h0, abs_zero] at hdom)))) hhx
  · push Not at hdom; exact CartesianMesh.one_le_outwardRound_mul_div (fun h1 ↦ by
      rw [h1, abs_zero] at hdom; exact (abs_nonneg _).not_gt hdom) hhy
/-- Strict monotonicity of `normalParamOutflow2D` along the normal ray (`0 < hx`, `0 < hy`). -/
theorem strictMono_normalParamOutflow2D {cStar p : EuclideanSpace ℝ (Fin 2)} (hp : p - cStar ≠ 0)
    {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) :
    StrictMono (@normalParamOutflow2D R cStar p hx hy) := fun _ _ hij ↦ by
  simp only [normalParamOutflow2D_apply]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Nat.add_lt_add_right hij 1))
    (zero_lt_one.trans_le (one_le_normalStepRatio2D hp hhx hhy))
/-- Strict monotonicity of `normalParamInflow2D` along the normal ray (`0 < hx`, `0 < hy`). -/
theorem strictMono_normalParamInflow2D {cStar p : EuclideanSpace ℝ (Fin 2)} (hp : p - cStar ≠ 0)
    {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) :
    StrictMono (@normalParamInflow2D R cStar p hx hy) := fun i j hij ↦ by
  have hα := one_le_normalStepRatio2D hp hhx hhy
  have hij_val : i.val < j.val := hij; have hj0 : j.val ≠ 0 := by omega
  simp only [normalParamInflow2D_apply]
  by_cases hi0 : i.val = 0 <;> simp only [hi0, hj0, ↓reduceIte]
  · have hj2 : (2 : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ j.val + 1 by omega)
    nlinarith
  · exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Nat.add_lt_add_right hij_val 1))
      (zero_lt_one.trans_le hα)
/-- Collinearity of `normalNodesOutflow2D` with `cStar + s_i • (p - cStar)`. -/
theorem normalNodesOutflow2D_eq_param {cStar p : EuclideanSpace ℝ (Fin 2)} (hp : p - cStar ≠ 0)
    (hx hy : ℝ) (i : Fin R) :
    CartesianMesh.normalNodesOutflow2D cStar p hx hy R i =
      cStar + normalParamOutflow2D cStar p hx hy i • (p - cStar) := by
  rw [CartesianMesh.normalNodesOutflow2D_apply, CartesianMesh.normalAuxNode2D_def,
    normalParamOutflow2D_apply, normalStepRatio2D_apply]; dsimp only; split_ifs with hdom
  · have hv0 : p 0 - cStar 0 ≠ 0 := fun h0 ↦ hp (ext_fin2 h0
      (abs_nonpos_iff.mp (by have h0' : (p - cStar) 0 = 0 := h0; rwa [h0', abs_zero] at hdom)))
    exact ext_fin2 (by simp [smul_eq_mul]; field_simp [hv0]) (by simp [smul_eq_mul]; ring)
  · push Not at hdom
    have hv1 : p 1 - cStar 1 ≠ 0 := fun h1 ↦ by
      have h1' : (p - cStar) 1 = 0 := h1
      rw [h1', abs_zero] at hdom; linarith [abs_nonneg ((p - cStar) 0)]
    exact ext_fin2 (by simp [smul_eq_mul]; ring) (by simp [smul_eq_mul]; field_simp [hv1])
/-- Collinearity of `normalNodesInflow2D` with `cStar + s_i • (p - cStar)`. -/
theorem normalNodesInflow2D_eq_param {cStar p : EuclideanSpace ℝ (Fin 2)} (hp : p - cStar ≠ 0)
    (hx hy : ℝ) (i : Fin R) :
    CartesianMesh.normalNodesInflow2D cStar p hx hy R i =
      cStar + normalParamInflow2D cStar p hx hy i • (p - cStar) := by
  rw [CartesianMesh.normalNodesInflow2D_apply, normalParamInflow2D_apply]; split_ifs with hi0
  · simp
  · simpa [CartesianMesh.normalNodesOutflow2D_apply, normalParamOutflow2D_apply] using
      normalNodesOutflow2D_eq_param hp hx hy i
/-- Stage-1 1D slice threshold interpolation/extrapolation at a normal-line point `qPt`. -/
noncomputable def stage1SliceExtrapolate2D (hM : 1 ≤ M) (hMR : M ≤ R) (δ δ' : ℝ)
    (cStar p : EuclideanSpace ℝ (Fin 2)) (xBar yBar hx hy : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (qPt : EuclideanSpace ℝ (Fin 2)) (jStart : ℤ) : ℝ :=
  if |(p - cStar) 1| ≤ |(p - cStar) 0| then
    thresholdExtrapolate hM hMR δ δ'
      (fun m ↦ CartesianMesh.meshCoord yBar hy (jStart + (m.val : ℤ)))
      (fun m ↦ u (CartesianMesh.point2D (qPt 0)
        (CartesianMesh.meshCoord yBar hy (jStart + (m.val : ℤ))))) (qPt 1)
  else
    thresholdExtrapolate hM hMR δ δ'
      (fun m ↦ CartesianMesh.meshCoord xBar hx (jStart + (m.val : ℤ)))
      (fun m ↦ u (CartesianMesh.point2D
        (CartesianMesh.meshCoord xBar hx (jStart + (m.val : ℤ))) (qPt 1))) (qPt 0)
lemma stage1SliceExtrapolate2D_def (hM : 1 ≤ M) (hMR : M ≤ R) :
    stage1SliceExtrapolate2D hM hMR = fun δ δ' cStar p xBar yBar hx hy u qPt jStart ↦
      if |(p - cStar) 1| ≤ |(p - cStar) 0| then
        thresholdExtrapolate hM hMR δ δ'
          (fun m ↦ CartesianMesh.meshCoord yBar hy (jStart + (m.val : ℤ)))
          (fun m ↦ u (CartesianMesh.point2D (qPt 0)
            (CartesianMesh.meshCoord yBar hy (jStart + (m.val : ℤ))))) (qPt 1)
      else
        thresholdExtrapolate hM hMR δ δ'
          (fun m ↦ CartesianMesh.meshCoord xBar hx (jStart + (m.val : ℤ)))
          (fun m ↦ u (CartesianMesh.point2D
            (CartesianMesh.meshCoord xBar hx (jStart + (m.val : ℤ))) (qPt 1))) (qPt 0) := by rfl
@[simp, grind =] lemma stage1SliceExtrapolate2D_apply (hM : 1 ≤ M) (hMR : M ≤ R) (δ δ' : ℝ)
    (cStar p : EuclideanSpace ℝ (Fin 2)) (xBar yBar hx hy : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (qPt : EuclideanSpace ℝ (Fin 2)) (jStart : ℤ) :
    stage1SliceExtrapolate2D hM hMR δ δ' cStar p xBar yBar hx hy u qPt jStart =
      if |(p - cStar) 1| ≤ |(p - cStar) 0| then
        thresholdExtrapolate hM hMR δ δ'
          (fun m ↦ CartesianMesh.meshCoord yBar hy (jStart + (m.val : ℤ)))
          (fun m ↦ u (CartesianMesh.point2D (qPt 0)
            (CartesianMesh.meshCoord yBar hy (jStart + (m.val : ℤ))))) (qPt 1)
      else
        thresholdExtrapolate hM hMR δ δ'
          (fun m ↦ CartesianMesh.meshCoord xBar hx (jStart + (m.val : ℤ)))
          (fun m ↦ u (CartesianMesh.point2D
            (CartesianMesh.meshCoord xBar hx (jStart + (m.val : ℤ))) (qPt 1))) (qPt 0) := by rfl
/-- Two-stage 2D outflow normal-line threshold extrapolation at ghost cell `cStar`. -/
noncomputable def twoStageExtrapolateOutflow2D (hM : 1 ≤ M) (hMR : M ≤ R) (δ δ' : ℝ)
    (cStar p : EuclideanSpace ℝ (Fin 2)) (xBar yBar hx hy : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (jStencils : Fin R → ℤ) : ℝ :=
  thresholdExtrapolate hM hMR δ δ' (normalParamOutflow2D cStar p hx hy)
    (fun i ↦ stage1SliceExtrapolate2D hM hMR δ δ' cStar p xBar yBar hx hy u
      (CartesianMesh.normalNodesOutflow2D cStar p hx hy R i) (jStencils i)) 0
lemma twoStageExtrapolateOutflow2D_def (hM : 1 ≤ M) (hMR : M ≤ R) :
    twoStageExtrapolateOutflow2D hM hMR = fun δ δ' cStar p xBar yBar hx hy u jStencils ↦
      thresholdExtrapolate hM hMR δ δ' (normalParamOutflow2D cStar p hx hy)
        (fun i ↦ stage1SliceExtrapolate2D hM hMR δ δ' cStar p xBar yBar hx hy u
          (CartesianMesh.normalNodesOutflow2D cStar p hx hy R i) (jStencils i)) 0 := by rfl
@[simp, grind =] lemma twoStageExtrapolateOutflow2D_apply (hM : 1 ≤ M) (hMR : M ≤ R) (δ δ' : ℝ)
    (cStar p : EuclideanSpace ℝ (Fin 2)) (xBar yBar hx hy : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (jStencils : Fin R → ℤ) :
    twoStageExtrapolateOutflow2D hM hMR δ δ' cStar p xBar yBar hx hy u jStencils =
      thresholdExtrapolate hM hMR δ δ' (normalParamOutflow2D cStar p hx hy)
        (fun i ↦ stage1SliceExtrapolate2D hM hMR δ δ' cStar p xBar yBar hx hy u
          (CartesianMesh.normalNodesOutflow2D cStar p hx hy R i) (jStencils i)) 0 := by rfl
/-- Two-stage 2D inflow/Dirichlet normal-line threshold extrapolation at ghost cell `cStar` with
prescribed boundary value `uBdry` at `p` (`s_0 = 1`). -/
noncomputable def twoStageExtrapolateInflow2D (hM : 1 ≤ M) (hMR : M ≤ R) (δ δ' : ℝ)
    (cStar p : EuclideanSpace ℝ (Fin 2)) (xBar yBar hx hy : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (uBdry : ℝ) (jStencils : Fin R → ℤ) : ℝ :=
  thresholdExtrapolate hM hMR δ δ' (normalParamInflow2D cStar p hx hy)
    (fun i ↦ if i.val = 0 then uBdry
      else stage1SliceExtrapolate2D hM hMR δ δ' cStar p xBar yBar hx hy u
        (CartesianMesh.normalNodesInflow2D cStar p hx hy R i) (jStencils i)) 0
lemma twoStageExtrapolateInflow2D_def (hM : 1 ≤ M) (hMR : M ≤ R) :
    twoStageExtrapolateInflow2D hM hMR = fun δ δ' cStar p xBar yBar hx hy u uBdry jStencils ↦
      thresholdExtrapolate hM hMR δ δ' (normalParamInflow2D cStar p hx hy)
        (fun i ↦ if i.val = 0 then uBdry
          else stage1SliceExtrapolate2D hM hMR δ δ' cStar p xBar yBar hx hy u
            (CartesianMesh.normalNodesInflow2D cStar p hx hy R i) (jStencils i)) 0 := by rfl
@[simp, grind =] lemma twoStageExtrapolateInflow2D_apply (hM : 1 ≤ M) (hMR : M ≤ R) (δ δ' : ℝ)
    (cStar p : EuclideanSpace ℝ (Fin 2)) (xBar yBar hx hy : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (uBdry : ℝ) (jStencils : Fin R → ℤ) :
    twoStageExtrapolateInflow2D hM hMR δ δ' cStar p xBar yBar hx hy u uBdry jStencils =
      thresholdExtrapolate hM hMR δ δ' (normalParamInflow2D cStar p hx hy)
        (fun i ↦ if i.val = 0 then uBdry
          else stage1SliceExtrapolate2D hM hMR δ δ' cStar p xBar yBar hx hy u
            (CartesianMesh.normalNodesInflow2D cStar p hx hy R i) (jStencils i)) 0 := by rfl
/-- Tangential scalar component `v^t(z) = ⟪v(z), t⃗⟫` in the boundary frame of `(cStar, p)`. -/
noncomputable def tangentialComp2D (cStar p : EuclideanSpace ℝ (Fin 2))
    (vField : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2)) : ℝ := inner ℝ (vField z) (CartesianMesh.unitTangent2D cStar p)
lemma tangentialComp2D_def (cStar p : EuclideanSpace ℝ (Fin 2)) :
    tangentialComp2D cStar p = fun vField z ↦
      inner ℝ (vField z) (CartesianMesh.unitTangent2D cStar p) := by rfl
@[simp, grind =] lemma tangentialComp2D_apply (cStar p : EuclideanSpace ℝ (Fin 2))
    (vField : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2)) : tangentialComp2D cStar p vField z =
      inner ℝ (vField z) (CartesianMesh.unitTangent2D cStar p) := by rfl
/-- Normal scalar component `v^n(z) = ⟪v(z), n⃗⟫` in the boundary frame of `(cStar, p)`. -/
noncomputable def normalComp2D (cStar p : EuclideanSpace ℝ (Fin 2))
    (vField : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2)) : ℝ := inner ℝ (vField z) (CartesianMesh.unitNormal2D cStar p)
lemma normalComp2D_def (cStar p : EuclideanSpace ℝ (Fin 2)) :
    normalComp2D cStar p = fun vField z ↦
      inner ℝ (vField z) (CartesianMesh.unitNormal2D cStar p) := by rfl
@[simp, grind =] lemma normalComp2D_apply (cStar p : EuclideanSpace ℝ (Fin 2))
    (vField : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2)) : normalComp2D cStar p vField z =
      inner ℝ (vField z) (CartesianMesh.unitNormal2D cStar p) := by rfl
/-- Rotated boundary vector extrapolation `v^t(c_*) • t⃗ + v^n(c_*) • n⃗` with prescribed wall
normal component `vnBdry`. -/
noncomputable def wallVectorExtrapolate2D (hM : 1 ≤ M) (hMR : M ≤ R) (δ δ' : ℝ)
    (cStar p : EuclideanSpace ℝ (Fin 2)) (xBar yBar hx hy : ℝ)
    (vField : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (vnBdry : ℝ)
    (jStencilsTan jStencilsNorm : Fin R → ℤ) : EuclideanSpace ℝ (Fin 2) :=
  twoStageExtrapolateOutflow2D hM hMR δ δ' cStar p xBar yBar hx hy
      (tangentialComp2D cStar p vField) jStencilsTan • CartesianMesh.unitTangent2D cStar p +
  twoStageExtrapolateInflow2D hM hMR δ δ' cStar p xBar yBar hx hy
      (normalComp2D cStar p vField) vnBdry jStencilsNorm • CartesianMesh.unitNormal2D cStar p
lemma wallVectorExtrapolate2D_def (hM : 1 ≤ M) (hMR : M ≤ R) :
    wallVectorExtrapolate2D hM hMR =
      fun δ δ' cStar p xBar yBar hx hy vField vnBdry jStencilsTan jStencilsNorm ↦
        twoStageExtrapolateOutflow2D hM hMR δ δ' cStar p xBar yBar hx hy
            (tangentialComp2D cStar p vField) jStencilsTan • CartesianMesh.unitTangent2D cStar p +
        twoStageExtrapolateInflow2D hM hMR δ δ' cStar p xBar yBar hx hy
            (normalComp2D cStar p vField) vnBdry jStencilsNorm •
          CartesianMesh.unitNormal2D cStar p := by rfl
@[simp, grind =] lemma wallVectorExtrapolate2D_apply (hM : 1 ≤ M) (hMR : M ≤ R) (δ δ' : ℝ)
    (cStar p : EuclideanSpace ℝ (Fin 2)) (xBar yBar hx hy : ℝ)
    (vField : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (vnBdry : ℝ)
    (jStencilsTan jStencilsNorm : Fin R → ℤ) :
    wallVectorExtrapolate2D hM hMR δ δ' cStar p xBar yBar hx hy vField vnBdry
        jStencilsTan jStencilsNorm =
      twoStageExtrapolateOutflow2D hM hMR δ δ' cStar p xBar yBar hx hy
          (tangentialComp2D cStar p vField) jStencilsTan • CartesianMesh.unitTangent2D cStar p +
      twoStageExtrapolateInflow2D hM hMR δ δ' cStar p xBar yBar hx hy
          (normalComp2D cStar p vField) vnBdry jStencilsNorm •
        CartesianMesh.unitNormal2D cStar p := by rfl
/-- Solid-wall reflective boundary vector extrapolation setting `v^n(N(c_*)) = 0` (`vnBdry = 0`). -/
noncomputable def solidWallVectorExtrapolate2D (hM : 1 ≤ M) (hMR : M ≤ R) (δ δ' : ℝ)
    (cStar p : EuclideanSpace ℝ (Fin 2)) (xBar yBar hx hy : ℝ)
    (vField : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (jStencilsTan jStencilsNorm : Fin R → ℤ) : EuclideanSpace ℝ (Fin 2) :=
  wallVectorExtrapolate2D hM hMR δ δ' cStar p xBar yBar hx hy vField 0 jStencilsTan jStencilsNorm
lemma solidWallVectorExtrapolate2D_def (hM : 1 ≤ M) (hMR : M ≤ R) :
    solidWallVectorExtrapolate2D hM hMR =
      fun δ δ' cStar p xBar yBar hx hy vField jStencilsTan jStencilsNorm ↦
        wallVectorExtrapolate2D hM hMR δ δ' cStar p xBar yBar hx hy vField 0
          jStencilsTan jStencilsNorm := by rfl
@[simp, grind =] lemma solidWallVectorExtrapolate2D_apply (hM : 1 ≤ M) (hMR : M ≤ R) (δ δ' : ℝ)
    (cStar p : EuclideanSpace ℝ (Fin 2)) (xBar yBar hx hy : ℝ)
    (vField : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (jStencilsTan jStencilsNorm : Fin R → ℤ) :
    solidWallVectorExtrapolate2D hM hMR δ δ' cStar p xBar yBar hx hy vField
        jStencilsTan jStencilsNorm =
      wallVectorExtrapolate2D hM hMR δ δ' cStar p xBar yBar hx hy vField 0
        jStencilsTan jStencilsNorm := by rfl
private lemma mvPoly_line_restriction {P : MvPolynomial (Fin 2) ℝ} (hdeg : P.totalDegree < M)
    (hM : 1 ≤ M) (a₀ b₀ a₁ b₁ : ℝ) :
    ∃ q : Polynomial ℝ, q.natDegree < M ∧ ∀ (X : Fin 2 → ℝ) (t : ℝ),
      X 0 = a₀ + a₁ * t → X 1 = b₀ + b₁ * t → MvPolynomial.eval X P = q.eval t := by
  let L₀ : Polynomial ℝ := Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X
  let L₁ : Polynomial ℝ := Polynomial.C b₀ + Polynomial.C b₁ * Polynomial.X
  let q : Polynomial ℝ := ∑ d ∈ P.support, Polynomial.C (P.coeff d) * (L₀ ^ d 0 * L₁ ^ d 1)
  have hL₀ : L₀.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans
    (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
  have hL₁ : L₁.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans
    (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
  refine ⟨q, ?_, fun X t h0 h1 ↦ ?_⟩
  · have hle : q.natDegree ≤ M - 1 := Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd ↦ by
      have hd_tot : d 0 + d 1 ≤ P.totalDegree := by
        simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using MvPolynomial.le_totalDegree hd
      refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le.trans ?_)
      have hp0 := Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left (d 0) hL₀)
      have hp1 := Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left (d 1) hL₁)
      omega
    omega
  · rw [MvPolynomial.eval_eq', Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Fin.prod_univ_two, h0, h1]; simp [L₀, L₁]
/-- Exact reproduction of `stage1SliceExtrapolate2D`, `twoStageExtrapolateOutflow2D`, and
`twoStageExtrapolateInflow2D` on every bivariate polynomial `P : MvPolynomial (Fin 2) ℝ` of total
degree `< M` (`δ ≤ 1`, `δ' ≤ 1`, `0 < hx`, `0 < hy`, `p - cStar ≠ 0`). -/
theorem twoStageExtrapolate2D_mvPolynomial_exact (hM : 1 ≤ M) (hMR : M ≤ R) {δ δ' : ℝ}
    (hδ : δ ≤ 1) (hδ' : δ' ≤ 1) {cStar p : EuclideanSpace ℝ (Fin 2)} (hp : p - cStar ≠ 0)
    (xBar yBar : ℝ) {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) {P : MvPolynomial (Fin 2) ℝ}
    (hdeg : P.totalDegree < M) (jStencils : Fin R → ℤ) :
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ MvPolynomial.eval (fun k : Fin 2 ↦ z k) P
    (∀ (qPt : EuclideanSpace ℝ (Fin 2)) (jStart : ℤ),
      stage1SliceExtrapolate2D hM hMR δ δ' cStar p xBar yBar hx hy u qPt jStart = u qPt) ∧
    twoStageExtrapolateOutflow2D hM hMR δ δ' cStar p xBar yBar hx hy u jStencils = u cStar ∧
    twoStageExtrapolateInflow2D hM hMR δ δ' cStar p xBar yBar hx hy u (u p) jStencils = u cStar :=
  by
  dsimp only
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ MvPolynomial.eval (fun k : Fin 2 ↦ z k) P
  have hstage1 : ∀ (qPt : EuclideanSpace ℝ (Fin 2)) (jStart : ℤ),
      stage1SliceExtrapolate2D hM hMR δ δ' cStar p xBar yBar hx hy u qPt jStart = u qPt := by
    intro qPt jStart; rw [stage1SliceExtrapolate2D_apply]; split_ifs with hdom
    · obtain ⟨q, hq_deg, hq_ev⟩ := mvPoly_line_restriction hdeg hM (qPt 0) 0 0 1
      have hmono : StrictMono (fun m : Fin R ↦
          CartesianMesh.meshCoord yBar hy (jStart + (m.val : ℤ))) :=
        fun a b hab ↦ CartesianMesh.strictMono_meshCoord yBar hhy (by
          have hlt : (a.val : ℤ) < b.val := Int.ofNat_lt.mpr hab; omega)
      have hvals : ∀ m : Fin R, u (CartesianMesh.point2D (qPt 0)
            (CartesianMesh.meshCoord yBar hy (jStart + (m.val : ℤ)))) =
          q.eval (CartesianMesh.meshCoord yBar hy (jStart + (m.val : ℤ))) := fun _ ↦
        hq_ev _ _ (by simp) (by simp)
      rw [(thresholdExtrapolate_eval_poly_of_natDegree_lt hM hMR hδ hδ' hmono hq_deg hvals
        (qPt 1)).2.2.2.2]
      exact (hq_ev (fun k ↦ qPt k) (qPt 1) (by ring) (by ring)).symm
    · obtain ⟨q, hq_deg, hq_ev⟩ := mvPoly_line_restriction hdeg hM 0 (qPt 1) 1 0
      have hmono : StrictMono (fun m : Fin R ↦
          CartesianMesh.meshCoord xBar hx (jStart + (m.val : ℤ))) :=
        fun a b hab ↦ CartesianMesh.strictMono_meshCoord xBar hhx (by
          have hlt : (a.val : ℤ) < b.val := Int.ofNat_lt.mpr hab; omega)
      have hvals : ∀ m : Fin R, u (CartesianMesh.point2D
            (CartesianMesh.meshCoord xBar hx (jStart + (m.val : ℤ))) (qPt 1)) =
          q.eval (CartesianMesh.meshCoord xBar hx (jStart + (m.val : ℤ))) := fun _ ↦
        hq_ev _ _ (by simp) (by simp)
      rw [(thresholdExtrapolate_eval_poly_of_natDegree_lt hM hMR hδ hδ' hmono hq_deg hvals
        (qPt 0)).2.2.2.2]
      exact (hq_ev (fun k ↦ qPt k) (qPt 0) (by ring) (by ring)).symm
  obtain ⟨qN, hqN_deg, hqN_ev⟩ :=
    mvPoly_line_restriction hdeg hM (cStar 0) (cStar 1) ((p - cStar) 0) ((p - cStar) 1)
  have hline : ∀ t : ℝ, u (cStar + t • (p - cStar)) = qN.eval t := fun t ↦
    hqN_ev _ t (by simp [mul_comm]) (by simp [mul_comm])
  refine ⟨hstage1, ?_, ?_⟩
  · rw [twoStageExtrapolateOutflow2D_apply]
    have hw : ∀ i : Fin R, stage1SliceExtrapolate2D hM hMR δ δ' cStar p xBar yBar hx hy u
          (CartesianMesh.normalNodesOutflow2D cStar p hx hy R i) (jStencils i) =
        qN.eval (normalParamOutflow2D cStar p hx hy i) := fun i ↦ by
      rw [hstage1, normalNodesOutflow2D_eq_param hp hx hy i, hline]
    rw [(thresholdExtrapolate_eval_poly_of_natDegree_lt hM hMR hδ hδ'
      (strictMono_normalParamOutflow2D hp hhx hhy) hqN_deg hw 0).2.2.2.2]
    simpa using (hline 0).symm
  · rw [twoStageExtrapolateInflow2D_apply]
    have hw : ∀ i : Fin R, (if i.val = 0 then u p
          else stage1SliceExtrapolate2D hM hMR δ δ' cStar p xBar yBar hx hy u
            (CartesianMesh.normalNodesInflow2D cStar p hx hy R i) (jStencils i)) =
        qN.eval (normalParamInflow2D cStar p hx hy i) := fun i ↦ by
      split_ifs with hi0
      · rw [normalParamInflow2D_apply, ite_eq_left_iff.mpr fun hnot ↦ absurd hi0 hnot]
        simpa using hline 1
      · rw [hstage1, normalNodesInflow2D_eq_param hp hx hy i, hline]
    rw [(thresholdExtrapolate_eval_poly_of_natDegree_lt hM hMR hδ hδ'
      (strictMono_normalParamInflow2D hp hhx hhy) hqN_deg hw 0).2.2.2.2]
    simpa using (hline 0).symm
private lemma totalDegree_affine_lt {M : ℕ} (hM2 : 2 ≤ M) (a b c : ℝ) :
    (MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) +
      MvPolynomial.C b * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C c).totalDegree < M := by
  have h1 : (MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) +
      MvPolynomial.C b * MvPolynomial.X (1 : Fin 2)).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le
      ((MvPolynomial.totalDegree_mul _ _).trans (by simp))
      ((MvPolynomial.totalDegree_mul _ _).trans (by simp)))
  have h2 := (MvPolynomial.totalDegree_add _ (MvPolynomial.C c)).trans (max_le h1 (by simp))
  omega
/-- Affine-linear 2D scalar exactness (`2 ≤ M ≤ R`, `δ ≤ 1`, `δ' ≤ 1`). -/
theorem twoStageExtrapolate2D_affine_exact (hM2 : 2 ≤ M) (hMR : M ≤ R) {δ δ' : ℝ}
    (hδ : δ ≤ 1) (hδ' : δ' ≤ 1) {cStar p : EuclideanSpace ℝ (Fin 2)} (hp : p - cStar ≠ 0)
    (xBar yBar : ℝ) {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) (a b c : ℝ)
    (jStencils : Fin R → ℤ) :
    let hM : 1 ≤ M := Nat.one_le_of_lt hM2
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ a * z 0 + b * z 1 + c
    twoStageExtrapolateOutflow2D hM hMR δ δ' cStar p xBar yBar hx hy u jStencils = u cStar ∧
    twoStageExtrapolateInflow2D hM hMR δ δ' cStar p xBar yBar hx hy u (u p) jStencils = u cStar :=
  by
  dsimp only
  let P : MvPolynomial (Fin 2) ℝ := MvPolynomial.C a * MvPolynomial.X 0 +
    MvPolynomial.C b * MvPolynomial.X 1 + MvPolynomial.C c
  have hev_pt : ∀ z : EuclideanSpace ℝ (Fin 2),
      MvPolynomial.eval (fun k : Fin 2 ↦ z k) P = a * z 0 + b * z 1 + c := fun z ↦ by simp [P]
  have hev : (fun z : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval (fun k : Fin 2 ↦ z k) P) =
      fun z ↦ a * z 0 + b * z 1 + c := funext hev_pt
  have hex := (twoStageExtrapolate2D_mvPolynomial_exact (Nat.one_le_of_lt hM2) hMR hδ hδ' hp xBar
    yBar hhx hhy (totalDegree_affine_lt hM2 a b c) jStencils).2
  dsimp only at hex; rwa [hev, hev_pt p, hev_pt cStar] at hex
/-- Exact reproduction of `solidWallVectorExtrapolate2D` at `cStar` on every 2D polynomial vector
field `(P₀, P₁)` of total degree `< M` satisfying `⟪v(p), unitNormal2D cStar p⟫ = 0`. -/
theorem solidWallVectorExtrapolate2D_mvPolynomial_exact (hM : 1 ≤ M) (hMR : M ≤ R) {δ δ' : ℝ}
    (hδ : δ ≤ 1) (hδ' : δ' ≤ 1) {cStar p : EuclideanSpace ℝ (Fin 2)} (hne : cStar ≠ p)
    (xBar yBar : ℝ) {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy)
    {P₀ P₁ : MvPolynomial (Fin 2) ℝ} (hdeg₀ : P₀.totalDegree < M) (hdeg₁ : P₁.totalDegree < M)
    (hslip : inner ℝ
      (CartesianMesh.point2D (MvPolynomial.eval (fun k : Fin 2 ↦ p k) P₀)
        (MvPolynomial.eval (fun k : Fin 2 ↦ p k) P₁))
      (CartesianMesh.unitNormal2D cStar p) = 0)
    (jStencilsTan jStencilsNorm : Fin R → ℤ) :
    let vField : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦
      CartesianMesh.point2D (MvPolynomial.eval (fun k : Fin 2 ↦ z k) P₀)
        (MvPolynomial.eval (fun k : Fin 2 ↦ z k) P₁)
    solidWallVectorExtrapolate2D hM hMR δ δ' cStar p xBar yBar hx hy vField
        jStencilsTan jStencilsNorm = vField cStar := by
  dsimp only
  have hp : p - cStar ≠ 0 := sub_ne_zero.mpr hne.symm
  let vField : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦
    CartesianMesh.point2D (MvPolynomial.eval (fun k : Fin 2 ↦ z k) P₀)
      (MvPolynomial.eval (fun k : Fin 2 ↦ z k) P₁)
  let tVec := CartesianMesh.unitTangent2D cStar p
  let nVec := CartesianMesh.unitNormal2D cStar p
  let PT : MvPolynomial (Fin 2) ℝ := MvPolynomial.C (tVec 0) * P₀ + MvPolynomial.C (tVec 1) * P₁
  let PN : MvPolynomial (Fin 2) ℝ := MvPolynomial.C (nVec 0) * P₀ + MvPolynomial.C (nVec 1) * P₁
  have hdegT : PT.totalDegree < M :=
    lt_of_le_of_lt (MvPolynomial.totalDegree_add _ _) (max_lt
      (lt_of_le_of_lt (MvPolynomial.totalDegree_mul _ _) (by simpa using hdeg₀))
      (lt_of_le_of_lt (MvPolynomial.totalDegree_mul _ _) (by simpa using hdeg₁)))
  have hdegN : PN.totalDegree < M :=
    lt_of_le_of_lt (MvPolynomial.totalDegree_add _ _) (max_lt
      (lt_of_le_of_lt (MvPolynomial.totalDegree_mul _ _) (by simpa using hdeg₀))
      (lt_of_le_of_lt (MvPolynomial.totalDegree_mul _ _) (by simpa using hdeg₁)))
  have htan_eq : tangentialComp2D cStar p vField =
      fun z ↦ MvPolynomial.eval (fun k : Fin 2 ↦ z k) PT := by
    ext z; rw [tangentialComp2D_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp [vField, PT, tVec, mul_comm]
  have hnorm_eq : normalComp2D cStar p vField =
      fun z ↦ MvPolynomial.eval (fun k : Fin 2 ↦ z k) PN := by
    ext z; rw [normalComp2D_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp [vField, PN, nVec, mul_comm]
  have hbc : MvPolynomial.eval (fun k : Fin 2 ↦ p k) PN = 0 := by
    rw [← congrFun hnorm_eq p, normalComp2D_apply]; exact hslip
  have hT_ex := (twoStageExtrapolate2D_mvPolynomial_exact hM hMR hδ hδ' hp xBar yBar hhx hhy hdegT
    jStencilsTan).2.1
  have hN_ex := (twoStageExtrapolate2D_mvPolynomial_exact hM hMR hδ hδ' hp xBar yBar hhx hhy hdegN
    jStencilsNorm).2.2
  dsimp only at hT_ex hN_ex
  rw [solidWallVectorExtrapolate2D_apply, wallVectorExtrapolate2D_apply, htan_eq, hnorm_eq, hT_ex,
    ← hbc, hN_ex, ← congrFun htan_eq cStar, ← congrFun hnorm_eq cStar, tangentialComp2D_apply,
    normalComp2D_apply]
  exact CartesianMesh.tangent_add_normal_smul_eq hne (vField cStar)
/-- Affine-linear 2D solid-wall vector exactness (`2 ≤ M ≤ R`, `δ ≤ 1`, `δ' ≤ 1`). -/
theorem solidWallVectorExtrapolate2D_affine_exact (hM2 : 2 ≤ M) (hMR : M ≤ R) {δ δ' : ℝ}
    (hδ : δ ≤ 1) (hδ' : δ' ≤ 1) {cStar p : EuclideanSpace ℝ (Fin 2)} (hne : cStar ≠ p)
    (xBar yBar : ℝ) {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) (a₀ b₀ c₀ a₁ b₁ c₁ : ℝ)
    (hslip : inner ℝ (CartesianMesh.point2D (a₀ * p 0 + b₀ * p 1 + c₀) (a₁ * p 0 + b₁ * p 1 + c₁))
      (CartesianMesh.unitNormal2D cStar p) = 0)
    (jStencilsTan jStencilsNorm : Fin R → ℤ) :
    let hM : 1 ≤ M := Nat.one_le_of_lt hM2
    let vField : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦
      CartesianMesh.point2D (a₀ * z 0 + b₀ * z 1 + c₀) (a₁ * z 0 + b₁ * z 1 + c₁)
    solidWallVectorExtrapolate2D hM hMR δ δ' cStar p xBar yBar hx hy vField
        jStencilsTan jStencilsNorm = vField cStar := by
  dsimp only
  let P₀ : MvPolynomial (Fin 2) ℝ := MvPolynomial.C a₀ * MvPolynomial.X 0 +
    MvPolynomial.C b₀ * MvPolynomial.X 1 + MvPolynomial.C c₀
  let P₁ : MvPolynomial (Fin 2) ℝ := MvPolynomial.C a₁ * MvPolynomial.X 0 +
    MvPolynomial.C b₁ * MvPolynomial.X 1 + MvPolynomial.C c₁
  have hv_pt : ∀ z : EuclideanSpace ℝ (Fin 2),
      CartesianMesh.point2D (MvPolynomial.eval (fun k : Fin 2 ↦ z k) P₀)
        (MvPolynomial.eval (fun k : Fin 2 ↦ z k) P₁) =
      CartesianMesh.point2D (a₀ * z 0 + b₀ * z 1 + c₀) (a₁ * z 0 + b₁ * z 1 + c₁) :=
    fun z ↦ by apply ext_fin2 <;> simp [P₀, P₁]
  have hv : (fun z : EuclideanSpace ℝ (Fin 2) ↦
      CartesianMesh.point2D (MvPolynomial.eval (fun k : Fin 2 ↦ z k) P₀)
        (MvPolynomial.eval (fun k : Fin 2 ↦ z k) P₁)) =
      fun z ↦ CartesianMesh.point2D (a₀ * z 0 + b₀ * z 1 + c₀) (a₁ * z 0 + b₁ * z 1 + c₁) :=
    funext hv_pt
  have hslip' : inner ℝ
      (CartesianMesh.point2D (MvPolynomial.eval (fun k : Fin 2 ↦ p k) P₀)
        (MvPolynomial.eval (fun k : Fin 2 ↦ p k) P₁))
      (CartesianMesh.unitNormal2D cStar p) = 0 := by rwa [hv_pt p]
  have hex := solidWallVectorExtrapolate2D_mvPolynomial_exact (Nat.one_le_of_lt hM2) hMR hδ hδ'
    hne xBar yBar hhx hhy (totalDegree_affine_lt hM2 a₀ b₀ c₀)
    (totalDegree_affine_lt hM2 a₁ b₁ c₁) hslip' jStencilsTan jStencilsNorm
  dsimp only at hex; rwa [hv, hv_pt cStar] at hex
end TwoStageNormalLine2D
end Papers.arxiv_2501_17103.Extrapolation
