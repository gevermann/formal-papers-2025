module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yushen Huang, Yifan Sun, "Proximal Flow
   Inspired Multi-Step Methods", arXiv:2501.08146v1, https://arxiv.org/abs/2501.08146v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2501_08146.Defs

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.CompleteSquare

/-!
# Exact Multi-Step Proximal Point Convergence Over General Functions

Formalization of Sections 5.1–5.3 ("Convergence over general functions" — exact multi-step
proximal point steps) of Yushen Huang and Yifan Sun, *Proximal Flow Inspired Multi-Step Methods*
(`arXiv:2501.08146v1`), on `EuclideanSpace ℝ (Fin n)` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `proximalStationarityError`, `weakConvexCoeffDelta`: proximal variational error `\epsilon_\beta`
  and weakly convex history-difference coefficient `\delta(\xi)`.
* `proxOp_mem_moreauYosidaResolvent`, `smul_sub_proxOp_mem_clarkeGradSet`,
  `proxOp_eq_sub_smul_grad`, `eq_proxOp_iff_isMinOn`,
  `existsUnique_isMinOn_of_strongConvexOn`, `norm_proxOp_sub_min_le_of_strongConvexOn`:
  proximal optimality, minimizer existence/uniqueness, and strong-convexity contraction API.
* `sublinearWindowMaxIdx`, `sublinearChainIdx`, `sublinear_seq_chain`,
  `sublinear_seq_chain_of_weights`, `sublinear_seq_chain_and_bound_of_weights`,
  `sublinear_seq_bound_of_weights`: explicit window-maximizing index chain and floor-exponent
  sublinear/linear contraction lemmas.
* `exactPPM_stronglyConvex_rate`, `exactPPM_signedWeights_rate`,
  `exactPPM_signedWeights_rate_at`: exact multi-step PPM linear convergence under strong convexity
  for nonnegative and signed affine history weights.
* `prox_lipschitz_weaklyConvex`, `prox_lipschitz_weaklyConvex_negMu`,
  `exactPPM_weaklyConvex_stationarity`: proximal Lipschitz bounds and sublinear proximal
  stationarity under weak convexity.
* `counterexample_lemma_sublinear_signed`, `counterexample_ceil_exponent_exact_and_inexact`,
  `counterexample_lemma_nonexpensive_strict`, `counterexample_weaklyConvex_stationarity_sign`,
  `counterexample_weaklyConvex_min_window_zero`: source-preprint counterexamples.

## Source correspondence

Anchored to `theoretical.tex` (`arXiv:2501.08146v1`, lines 91–408):
* `\label{lem:sublinearseq}` and Remark (lines 93–157): `sublinearWindowMaxIdx`,
  `sublinearChainIdx`, `sublinear_seq_chain`, `sublinear_seq_chain_of_weights`,
  `sublinear_seq_chain_and_bound_of_weights`, `sublinear_seq_bound_of_weights`.
* `\label{th:stronglyconvex}` (lines 168–223): `exactPPM_stronglyConvex_rate`.
* `\label{th:stronglyconvex-anyxi}` (lines 238–264): `exactPPM_signedWeights_rate_at`,
  `exactPPM_signedWeights_rate`.
* `\label{lem:nonexpensive}` (lines 274–279): `prox_lipschitz_weaklyConvex`,
  `prox_lipschitz_weaklyConvex_negMu`.
* `\label{th:Non_convex_conv}` (lines 288–404): `exactPPM_weaklyConvex_stationarity`.

## Formalization Notes

* Lemma 5.1 (`lem:sublinearseq`, lines 93–157): requires `0 ≤ a_k` when `ξ` has negative entries,
  upper index `τ` (not `k`) in `∑ |ξ_i|`, and floor `⌊k / τ⌋` rather than ceiling `⌈k / τ⌉`
  (also affecting Theorem 5.4 and Theorem 5.7); witnessed by
  `counterexample_lemma_sublinear_signed` and `counterexample_ceil_exponent_exact_and_inexact`.
* Lemma 5.5 (`lem:nonexpensive`, lines 274–279): strict `<` fails at `x = y` (requires `≤`), and
  uses weak-convexity sign `1 - β μ` opposite to the `μ ≤ 0` convention; witnessed by
  `counterexample_lemma_nonexpensive_strict`.
* Theorem 5.6 (`th:Non_convex_conv`, lines 288–316): writes `1 / (1 - μ β)` instead of
  `1 / (1 + μ β)` when `μ < 0` (`counterexample_weaklyConvex_stationarity_sign`), and writes the
  minimum over `0 ≤ s ≤ k` (with a bound-variable typo `x^{(k)}`) instead of the shifted
  post-history window `τ + 1 ≤ s ≤ τ + k` (`counterexample_weaklyConvex_min_window_zero`, which
  also refutes the same `0 ≤ s ≤ k` window typo in Theorem 5.8 at line 509).
-/

public section

open Filter Set Topology
open scoped RealInnerProductSpace Gradient NNReal

namespace Papers.arxiv_2501_08146

/-! ### Proximal Stationarity Error, History Coefficient, and Weak-Convexity API -/

section GeneralProxAPI

/-- Proximal variational error `ε_β(x) = ‖β⁻¹ • (proxOp F β x - x)‖`. -/
noncomputable def proximalStationarityError {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (F : E → ℝ) (β : ℝ) (x : E) : ℝ :=
  ‖β⁻¹ • (proxOp F β x - x)‖

/-- Definitional unfolding of `proximalStationarityError`. -/
theorem proximalStationarityError_def {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (F : E → ℝ) (β : ℝ) (x : E) :
    proximalStationarityError F β x = ‖β⁻¹ • (proxOp F β x - x)‖ := by rfl

/-- Division expression for `proximalStationarityError` when `0 < β`. -/
theorem proximalStationarityError_eq_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) {β : ℝ} (hβ : 0 < β) (x : E) :
    proximalStationarityError F β x = ‖proxOp F β x - x‖ / β := by
  rw [proximalStationarityError_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hβ.le),
    inv_mul_eq_div]

/-- History-difference coefficient `δ(ξ) = (τ - 1) ∑_{j=1}^{τ-1} ∑_{i=1}^j (τ - i) ξ_i²`. -/
def weakConvexCoeffDelta {τ : ℕ} (ξ : Fin τ → ℝ) : ℝ :=
  ((τ : ℝ) - 1) * ∑ j : Fin (τ - 1), ∑ i : Fin (τ - 1),
    if i.1 ≤ j.1 then ((τ : ℝ) - 1 - (i.1 : ℝ)) * (ξ ⟨i.1, by omega⟩) ^ 2 else 0

/-- Definitional unfolding of `weakConvexCoeffDelta`. -/
theorem weakConvexCoeffDelta_def {τ : ℕ} (ξ : Fin τ → ℝ) :
    weakConvexCoeffDelta ξ = ((τ : ℝ) - 1) * ∑ j : Fin (τ - 1), ∑ i : Fin (τ - 1),
      if i.1 ≤ j.1 then ((τ : ℝ) - 1 - (i.1 : ℝ)) * (ξ ⟨i.1, by omega⟩) ^ 2 else 0 := by rfl

/-- `weakConvexCoeffDelta ξ` is always nonnegative. -/
theorem weakConvexCoeffDelta_nonneg {τ : ℕ} (ξ : Fin τ → ℝ) : 0 ≤ weakConvexCoeffDelta ξ := by
  rw [weakConvexCoeffDelta_def]
  rcases eq_or_ne τ 0 with rfl | hτ
  · simp
  · have h1τ : (1 : ℝ) ≤ τ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hτ
    refine mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun i _ ↦ ?_)
    split_ifs <;> [skip; exact le_rfl]
    have hi : (i.1 : ℝ) ≤ (τ : ℝ) - 1 := by
      have h' : (i.1 : ℝ) ≤ ((τ - 1 : ℕ) : ℝ) := by exact_mod_cast i.2.le
      rwa [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hτ), Nat.cast_one] at h'
    exact mul_nonneg (sub_nonneg.2 hi) (sq_nonneg _)

/-- For `τ = 1`, `weakConvexCoeffDelta ξ = 0`. -/
@[simp, grind =] theorem weakConvexCoeffDelta_one (ξ : Fin 1 → ℝ) :
    weakConvexCoeffDelta ξ = 0 := by
  simp [weakConvexCoeffDelta_def]

/-- For `τ = 2`, `weakConvexCoeffDelta ξ = (ξ 0) ^ 2`. -/
@[simp, grind =] theorem weakConvexCoeffDelta_two (ξ : Fin 2 → ℝ) :
    weakConvexCoeffDelta ξ = (ξ 0) ^ 2 := by
  simp [weakConvexCoeffDelta_def]; ring

private lemma continuous_of_isWeaklyConvex {n : ℕ} {ρ : ℝ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : NonsmoothOptimization.IsWeaklyConvex ρ F) : Continuous F := by
  have hc := (NonsmoothOptimization.isWeaklyConvex_iff.1 hF).locallyLipschitz.continuous.sub
    ((continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin n) ↦ ρ / 2).mul
      (continuous_norm.pow 2))
  convert hc using 1; ext z; simp

/-- A `μ`-strongly convex function on `E` is `(-μ)`-weakly convex. -/
theorem isWeaklyConvex_neg_of_strongConvexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : ℝ} {F : E → ℝ} (hF : StrongConvexOn Set.univ μ F) :
    NonsmoothOptimization.IsWeaklyConvex (-μ) F := by
  rw [NonsmoothOptimization.isWeaklyConvex_iff]
  convert strongConvexOn_iff_convex.1 hF using 2 with z; ring

private lemma subgradient_le_of_strongConvexOn {n : ℕ} {μ : ℝ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : StrongConvexOn Set.univ μ F) {x v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ NonsmoothOptimization.clarkeGradSet F x) (y : EuclideanSpace ℝ (Fin n)) :
    F x + ⟪v, y - x⟫ + (μ / 2) * ‖y - x‖ ^ 2 ≤ F y := by
  have hwc := isWeaklyConvex_neg_of_strongConvexOn hF
  linarith [hwc.subgradient_le (continuous_of_isWeaklyConvex hwc) hv y]

/-- On `EuclideanSpace ℝ (Fin n)`, `proxOp F β x` lies in `TauCeti.moreauYosidaResolvent`. -/
theorem proxOp_mem_moreauYosidaResolvent {n : ℕ} {ρ β : ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : NonsmoothOptimization.IsWeaklyConvex ρ F)
    (hβ : 0 < β) (hρβ : 0 < 1 - ρ * β) (x : EuclideanSpace ℝ (Fin n)) :
    proxOp F β x ∈ TauCeti.moreauYosidaResolvent (fun z ↦ (F z : EReal)) β.toNNReal x := by
  rw [proxOp_def]
  exact NonsmoothOptimization.proximalMap_mem_moreauYosidaResolvent_of_isWeaklyConvex hF
    (continuous_of_isWeaklyConvex hF) (Real.toNNReal_pos.2 hβ)
    (by rwa [Real.coe_toNNReal β hβ.le]) x

/-- On `EuclideanSpace ℝ (Fin n)`, `β⁻¹ • (x - proxOp F β x)` belongs to
`clarkeGradSet F (proxOp F β x)` whenever `0 < β` and `0 < 1 - ρ * β`. -/
theorem smul_sub_proxOp_mem_clarkeGradSet {n : ℕ} {ρ β : ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : NonsmoothOptimization.IsWeaklyConvex ρ F)
    (hβ : 0 < β) (hρβ : 0 < 1 - ρ * β) (x : EuclideanSpace ℝ (Fin n)) :
    β⁻¹ • (x - proxOp F β x) ∈ NonsmoothOptimization.clarkeGradSet F (proxOp F β x) := by
  have hcoe : (β.toNNReal : ℝ) = β := Real.coe_toNNReal β hβ.le
  have hmem := NonsmoothOptimization.smul_sub_proximalMap_mem_clarkeGradSet hF
    (continuous_of_isWeaklyConvex hF) (Real.toNNReal_pos.2 hβ) (by rwa [hcoe]) x
  rw [proxOp_def]; rwa [hcoe] at hmem

/-- Optimality equation `proxOp F β x = x - β • gradF (proxOp F β x)` when `F` has gradient
`gradF` everywhere and `0 < β`, `0 < 1 - ρ * β`. -/
theorem proxOp_eq_sub_smul_grad {n : ℕ} {ρ β : ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : NonsmoothOptimization.IsWeaklyConvex ρ F)
    (hβ : 0 < β) (hρβ : 0 < 1 - ρ * β)
    {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hgrad : ∀ z, HasGradientAt F (gradF z) z) (x : EuclideanSpace ℝ (Fin n)) :
    proxOp F β x = x - β • gradF (proxOp F β x) := by
  have hmem := proxOp_mem_moreauYosidaResolvent hF hβ hρβ x
  have hcoe : (β.toNNReal : ℝ) = β := Real.coe_toNNReal β hβ.le
  set p := proxOp F β x
  have hmin : IsMinOn (fun z ↦ F z + (1 / (2 * β)) * ‖z - x‖ ^ 2) Set.univ p := by
    rw [isMinOn_univ_iff]; intro z
    have hle := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent
      (Real.toNNReal_pos.2 hβ) hmem z
    simp only [dist_eq_norm, ← EReal.coe_add, EReal.coe_le_coe_iff, hcoe] at hle
    rw [norm_sub_rev x p, norm_sub_rev x z] at hle
    linarith [show ‖p - x‖ ^ 2 / (2 * β) = (1 / (2 * β)) * ‖p - x‖ ^ 2 by ring,
      show ‖z - x‖ ^ 2 / (2 * β) = (1 / (2 * β)) * ‖z - x‖ ^ 2 by ring]
  have hquad : HasFDerivAt (fun z ↦ (1 / (2 * β)) * ‖z - x‖ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (β⁻¹ • (p - x))) p := by
    refine (((hasStrictFDerivAt_norm_sq (p - x)).hasFDerivAt.comp p
      ((hasFDerivAt_id p).sub_const x)).const_mul (1 / (2 * β))).congr_fderiv ?_
    ext d; simp only [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply,
      real_inner_smul_left, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    have hβne : β ≠ 0 := hβ.ne'; field_simp
  have hsum : HasFDerivAt (fun z ↦ F z + (1 / (2 * β)) * ‖z - x‖ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradF p + β⁻¹ • (p - x))) p := by
    convert (hgrad p).hasFDerivAt.add hquad using 1; simp only [map_add]
  have hinj : gradF p + β⁻¹ • (p - x) = 0 :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
      (by simpa [map_zero] using
        IsLocalMin.hasFDerivAt_eq_zero (hmin.isLocalMin Filter.univ_mem) hsum)
  have hpx : p - x = -(β • gradF p) := by
    calc p - x = β • (β⁻¹ • (p - x)) := by rw [smul_smul, mul_inv_cancel₀ hβ.ne', one_smul]
      _ = -(β • gradF p) := by rw [eq_neg_of_add_eq_zero_right hinj, smul_neg]
  calc p = x + (p - x) := by abel
    _ = x - β • gradF p := by rw [hpx]; abel

/-- Uniqueness characterization of `proxOp`: `p = proxOp F β x` iff `p` minimizes
`z ↦ F z + (1 / (2 * β)) * ‖x - z‖ ^ 2` globally on `EuclideanSpace ℝ (Fin n)`. -/
theorem eq_proxOp_iff_isMinOn {n : ℕ} {ρ β : ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : NonsmoothOptimization.IsWeaklyConvex ρ F)
    (hβ : 0 < β) (hρβ : 0 < 1 - ρ * β) (x p : EuclideanSpace ℝ (Fin n)) :
    p = proxOp F β x ↔ IsMinOn (fun z ↦ F z + (1 / (2 * β)) * ‖x - z‖ ^ 2) Set.univ p := by
  have hβ_nn : 0 < β.toNNReal := Real.toNNReal_pos.2 hβ
  have hcoe : (β.toNNReal : ℝ) = β := Real.coe_toNNReal β hβ.le
  have huniq := NonsmoothOptimization.existsUnique_mem_moreauYosidaResolvent_of_isWeaklyConvex hF
    (continuous_of_isWeaklyConvex hF) hβ_nn (by rwa [hcoe]) x
  have hmem_prox := proxOp_mem_moreauYosidaResolvent hF hβ hρβ x
  have hres_iff : ∀ q : EuclideanSpace ℝ (Fin n),
      q ∈ TauCeti.moreauYosidaResolvent (fun z ↦ (F z : EReal)) β.toNNReal x ↔
        IsMinOn (fun z ↦ F z + (1 / (2 * β)) * ‖x - z‖ ^ 2) Set.univ q := fun q ↦ by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, isMinOn_univ_iff]
    refine forall_congr' fun z ↦ ?_
    simp_rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hβ_nn, dist_eq_norm, ← EReal.coe_add,
      EReal.coe_le_coe_iff, hcoe, one_div, inv_mul_eq_div]
  rw [← hres_iff p]; exact ⟨fun h ↦ h ▸ hmem_prox, fun hp ↦ huniq.unique hp hmem_prox⟩

/-- Existence and uniqueness of a global minimizer for a `μ`-strongly convex function (`μ > 0`). -/
theorem existsUnique_isMinOn_of_strongConvexOn {n : ℕ} {μ : ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hμ : 0 < μ) (hF : StrongConvexOn Set.univ μ F) :
    ∃! x_star : EuclideanSpace ℝ (Fin n), IsMinOn F Set.univ x_star := by
  have hcont := continuous_of_isWeaklyConvex (isWeaklyConvex_neg_of_strongConvexOn hF)
  have hg_wc : NonsmoothOptimization.IsWeaklyConvex 0 (fun z ↦ F z - (μ / 2) * ‖z‖ ^ 2) := by
    simpa [NonsmoothOptimization.isWeaklyConvex_iff] using strongConvexOn_iff_convex.1 hF
  have hg_cont := hcont.sub ((continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin n) ↦
    μ / 2).mul (continuous_norm.pow 2))
  obtain ⟨v₀, hv₀⟩ := NonsmoothOptimization.nonempty_clarkeGradSet_of_isLocallyLipschitzAt
    (hg_wc.isLocallyLipschitzAt hg_cont 0)
  have hlb : ∀ x : EuclideanSpace ℝ (Fin n), F 0 - ‖v₀‖ * ‖x‖ + (μ / 2) * ‖x‖ ^ 2 ≤ F x :=
    fun x ↦ by
      have hsub := hg_wc.subgradient_le hg_cont hv₀ x
      simp only [sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, zero_div] at hsub
      linarith [show -⟪v₀, x⟫ ≤ ‖v₀‖ * ‖x‖ by
        rw [← inner_neg_left]; exact (real_inner_le_norm _ _).trans_eq (by rw [norm_neg])]
  set R : ℝ := max 1 (2 * (‖v₀‖ + 1) / μ)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨x_star, _, hx_min⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self hR_pos.le⟩ hcont.continuousOn
  have hx_min_all : IsMinOn F Set.univ x_star := by
    rw [isMinOn_univ_iff]; intro y
    by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R
    · exact hx_min hy
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
      have h1 : ‖v₀‖ + 1 < (μ / 2) * ‖y‖ := by
        linarith [(div_lt_iff₀ hμ).1 (lt_of_le_of_lt (le_max_right _ _) hy)]
      have h2 : 1 < ‖y‖ * ((μ / 2) * ‖y‖ - ‖v₀‖) := by
        nlinarith [lt_of_le_of_lt (le_max_left _ _) hy]
      exact le_of_lt (lt_of_le_of_lt (hx_min (Metric.mem_closedBall_self hR_pos.le))
        (by linarith [hlb y,
          show ‖y‖ * ((μ / 2) * ‖y‖ - ‖v₀‖) = (μ / 2) * ‖y‖ ^ 2 - ‖v₀‖ * ‖y‖ by ring]))
  refine ⟨x_star, hx_min_all, fun y hy ↦ ?_⟩; by_contra hne
  have hsc := (hF.strictConvexOn hμ).2 (mem_univ x_star) (mem_univ y) (Ne.symm hne)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hsc
  linarith [(isMinOn_univ_iff.1 hx_min_all) ((1 / 2 : ℝ) • x_star + (1 / 2 : ℝ) • y),
    (isMinOn_univ_iff.1 hy) x_star]

private lemma isMinOn_quadratic_growth {n : ℕ} {μ : ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : StrongConvexOn Set.univ μ F)
    {x_star : EuclideanSpace ℝ (Fin n)} (hmin : IsMinOn F Set.univ x_star)
    (z : EuclideanSpace ℝ (Fin n)) : F x_star + (μ / 2) * ‖z - x_star‖ ^ 2 ≤ F z := by
  have hsec : ∀ t : ℝ, 0 < t → t < 1 →
      F x_star + (1 - t) * (μ / 2) * ‖z - x_star‖ ^ 2 ≤ F z := fun t ht0 ht1 ↦ by
    have hw := hF.2 (mem_univ x_star) (mem_univ z) (sub_nonneg.2 ht1.le) ht0.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hw; rw [norm_sub_rev x_star z] at hw
    have hm := (isMinOn_univ_iff.1 hmin) ((1 - t) • x_star + t • z)
    exact le_of_mul_le_mul_left (by linarith) ht0
  have hlim : Tendsto (fun t : ℝ ↦ F x_star + (1 - t) * (μ / 2) * ‖z - x_star‖ ^ 2)
      (𝓝[>] 0) (𝓝 (F x_star + (μ / 2) * ‖z - x_star‖ ^ 2)) := by
    have ht : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds.sub
        (continuousWithinAt_id : ContinuousWithinAt id (Ioi (0 : ℝ)) 0))
    simpa using tendsto_const_nhds.add ((ht.mul_const (μ / 2)).mul_const (‖z - x_star‖ ^ 2))
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ⟨ht0, ht1⟩
  exact hsec t ht0 ht1

/-- One-step contraction of `proxOp F β` toward a global minimizer `x_star` of a `μ`-strongly
convex function (`μ > 0`, `β > 0`). -/
theorem norm_proxOp_sub_min_le_of_strongConvexOn {n : ℕ} {μ β : ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hμ : 0 < μ) (hF : StrongConvexOn Set.univ μ F)
    (hβ : 0 < β) {x_star : EuclideanSpace ℝ (Fin n)} (hmin : IsMinOn F Set.univ x_star)
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖proxOp F β y - x_star‖ ≤ (1 / (1 + β * μ)) * ‖y - x_star‖ := by
  have hwc := isWeaklyConvex_neg_of_strongConvexOn hF
  set p := proxOp F β y; set ζ := β⁻¹ • (y - p)
  have hq := isMinOn_quadratic_growth hF hmin p
  have hsub := subgradient_le_of_strongConvexOn hF
    (smul_sub_proxOp_mem_clarkeGradSet hwc hβ (by nlinarith) y) x_star
  rw [norm_sub_rev x_star p, show x_star - p = -(p - x_star) by abel, inner_neg_right] at hsub
  have hinner : μ * ‖p - x_star‖ ^ 2 ≤ ⟪ζ, p - x_star⟫ := by linarith
  have hnorm : μ * ‖p - x_star‖ ≤ ‖ζ‖ := by
    by_cases hp : ‖p - x_star‖ = 0
    · rw [hp, mul_zero]; exact norm_nonneg ζ
    · refine le_of_mul_le_mul_right ?_ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp))
      rw [mul_assoc, ← sq]; exact hinner.trans (real_inner_le_norm _ _)
  have hsq_eq : ‖y - x_star‖ ^ 2 =
      ‖p - x_star‖ ^ 2 + β ^ 2 * ‖ζ‖ ^ 2 + 2 * β * ⟪ζ, p - x_star⟫ := by
    rw [show y - x_star = (p - x_star) + β • ζ by
      simp only [ζ, smul_smul, mul_inv_cancel₀ hβ.ne', one_smul]; abel, norm_add_sq_real,
      norm_smul, Real.norm_of_nonneg hβ.le, mul_pow, real_inner_smul_right,
      real_inner_comm (p - x_star) ζ]; ring
  have hnorm_sq : μ ^ 2 * ‖p - x_star‖ ^ 2 ≤ ‖ζ‖ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (by positivity : 0 ≤ μ * ‖p - x_star‖) hnorm 2
  have hsq_ge : ((1 + β * μ) * ‖p - x_star‖) ^ 2 ≤ ‖y - x_star‖ ^ 2 := by
    nlinarith [sq_nonneg β, hβ.le, show ((1 + β * μ) * ‖p - x_star‖) ^ 2 = ‖p - x_star‖ ^ 2 +
      β ^ 2 * (μ ^ 2 * ‖p - x_star‖ ^ 2) + 2 * β * (μ * ‖p - x_star‖ ^ 2) by ring]
  rw [one_div]; exact (le_inv_mul_iff₀ (by positivity)).2
    ((abs_le_of_sq_le_sq' hsq_ge (norm_nonneg _)).2)

/-- Weighted `ℓ₁` deviation bound for an affine multi-step combination (`∑ ξ_i = 1`). -/
theorem norm_multistepMix_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ : ℕ} {ξ : Fin τ → ℝ} (hξ_sum : ∑ i, ξ i = 1) (x : ℕ → E) (x_star : E) (k : ℕ) :
    ‖multistepMix ξ x k - x_star‖ ≤
      ∑ i : Fin τ, |ξ i| * ‖x (k + 1 - τ + i.1) - x_star‖ := by
  have hmix : multistepMix ξ x k - x_star =
      ∑ i : Fin τ, ξ i • (x (k + 1 - τ + i.1) - x_star) := by
    rw [multistepMix_def]
    conv_lhs => rhs; rw [show x_star = ∑ i : Fin τ, ξ i • x_star by
      rw [← Finset.sum_smul, hξ_sum, one_smul]]
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
  rw [hmix]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]

/-- First-order quadratic lower bound for a differentiable `ρ`-weakly convex function. -/
theorem subgradient_le_of_hasGradientAt_isWeaklyConvex {n : ℕ} {ρ : ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : NonsmoothOptimization.IsWeaklyConvex ρ F)
    {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hgrad : ∀ z, HasGradientAt F (gradF z) z) (x y : EuclideanSpace ℝ (Fin n)) :
    F x + ⟪gradF x, y - x⟫ - (ρ / 2) * ‖y - x‖ ^ 2 ≤ F y := by
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ F z + (ρ / 2) * ‖z‖ ^ 2
  have hg_conv : ConvexOn ℝ Set.univ g := NonsmoothOptimization.isWeaklyConvex_iff.1 hF
  have hquad : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (ρ / 2) * ‖z‖ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (ρ • x)) x := by
    refine ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (ρ / 2)).congr_fderiv ?_
    ext d; simp only [smul_apply, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply,
      real_inner_smul_left, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring
  have hg_grad : HasGradientAt g (gradF x + ρ • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert (hgrad x).hasFDerivAt.add hquad using 1; simp [map_add]
  have hline : HasDerivAt (fun t : ℝ ↦ g (x + t • (y - x))) ⟪gradF x + ρ • x, y - x⟫ 0 := by
    have h0 : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ) |>.smul_const (y - x)).const_add x
    have hc := (by simpa using hg_grad.hasFDerivAt : HasFDerivAt g
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradF x + ρ • x))
      (x + (0 : ℝ) • (y - x))).comp_hasDerivAt 0 h0
    change HasDerivAt (fun t : ℝ ↦ g (x + t • (y - x))) _ 0 at hc
    simpa [InnerProductSpace.toDual_apply_apply, inner_add_left, real_inner_smul_left] using hc
  have hsec : ∀ t : ℝ, 0 < t → t ≤ 1 → (g (x + t • (y - x)) - g x) / t ≤ g y - g x := by
    intro t ht0 ht1
    have hc := hg_conv.2 (mem_univ x) (mem_univ y) (sub_nonneg.2 ht1) ht0.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hc
    rw [show (1 - t) • x + t • y = x + t • (y - x) by module] at hc; rw [div_le_iff₀ ht0]; linarith
  have hconv_sub : ⟪gradF x + ρ • x, y - x⟫ ≤ g y - g x := by
    refine le_of_tendsto (by simpa [slope_def_field, div_eq_inv_mul, zero_add] using
      hline.tendsto_slope_zero_right) ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ⟨ht0, ht1⟩
    simpa [div_eq_inv_mul] using hsec t ht0 ht1
  have hid : g y - g x - ⟪gradF x + ρ • x, y - x⟫ =
      F y - (F x + ⟪gradF x, y - x⟫ - (ρ / 2) * ‖y - x‖ ^ 2) := by
    simp only [g]; rw [inner_add_left, real_inner_smul_left, norm_sub_sq_real,
      show ⟪x, y - x⟫ = ⟪x, y⟫ - ‖x‖ ^ 2 by rw [inner_sub_right, real_inner_self_eq_norm_sq],
      real_inner_comm y x]; ring
  linarith

private lemma norm_sum_sq_le_card_mul_sum_norm_sq {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (f : ι → E) : ‖∑ i ∈ s, f i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  simpa using (show ‖∑ i ∈ s, f i‖ ^ 2 ≤ (∑ i ∈ s, (1 : ℝ) * ‖f i‖) ^ 2 by
    simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s f) 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖f i‖))

private lemma sum_norm_mix_sub_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {τ : ℕ} (hτ : 1 ≤ τ) {ξ : Fin τ → ℝ} (hξ_sum : ∑ i : Fin τ, ξ i = 1)
    (x : ℕ → E) (k : ℕ) :
    ∑ p ∈ Finset.range k, ‖multistepMix ξ x (τ + p) - x (τ + p)‖ ^ 2 ≤
      weakConvexCoeffDelta ξ * ((∑ s : Fin τ, ‖x (s.1 + 1) - x s.1‖ ^ 2) +
        ∑ p ∈ Finset.range k, ‖x (τ + p + 1) - x (τ + p)‖ ^ 2) := by
  rcases eq_or_lt_of_le hτ with rfl | hτ2
  · simp [show ∀ p : ℕ, multistepMix ξ x (1 + p) - x (1 + p) = 0 from fun p ↦ by
      simp [multistepMix_def, show ξ 0 = 1 by simpa using hξ_sum]]
  have hτ_pos : (0 : ℝ) < (τ : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ τ := by exact_mod_cast hτ2
    linarith
  let c : Fin (τ - 1) → Fin (τ - 1) → ℝ := fun i r ↦
    if i.1 ≤ r.1 then ((τ : ℝ) - 1 - (i.1 : ℝ)) * (ξ ⟨i.1, by omega⟩) ^ 2 else 0
  have hstep_j : ∀ p : ℕ, ‖multistepMix ξ x (τ + p) - x (τ + p)‖ ^ 2 ≤
      ((τ : ℝ) - 1) * ∑ r, (∑ i, c i r) * ‖x (p + r.1 + 2) - x (p + r.1 + 1)‖ ^ 2 := fun p ↦ by
    let g : ℕ → E := fun i ↦ if h : i < τ then ξ ⟨i, h⟩ • (x (p + i + 1) - x (τ + p)) else 0
    have hsplit_mix : multistepMix ξ x (τ + p) - x (τ + p) =
        ∑ i : Fin (τ - 1), ξ ⟨i.1, by omega⟩ • (x (p + i.1 + 1) - x (τ + p)) := by
      rw [multistepMix_def]; conv_lhs => rhs; rw [show x (τ + p) = ∑ i : Fin τ, ξ i • x (τ + p) by
        rw [← Finset.sum_smul, hξ_sum, one_smul]]
      rw [← Finset.sum_sub_distrib, show (∑ i : Fin τ, (ξ i • x (τ + p + 1 - τ + i.1) -
          ξ i • x (τ + p))) = ∑ i ∈ Finset.range τ, g i by
        rw [← Fin.sum_univ_eq_sum_range g τ]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [g, dite_eq_left i.2, ← smul_sub,
          show τ + p + 1 - τ + i.1 = p + i.1 + 1 by omega],
        show (∑ i : Fin (τ - 1), ξ ⟨i.1, by omega⟩ • (x (p + i.1 + 1) - x (τ + p))) =
          ∑ i ∈ Finset.range (τ - 1), g i by
        rw [← Fin.sum_univ_eq_sum_range g (τ - 1)]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [g, dite_eq_left (by omega : i.1 < τ)],
        show Finset.range τ = insert (τ - 1) (Finset.range (τ - 1)) by
        ext i; simp only [Finset.mem_range, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
      simp [g, dite_eq_left (by omega : τ - 1 < τ), show p + (τ - 1) + 1 = τ + p by omega]
    have hcs1 : ‖multistepMix ξ x (τ + p) - x (τ + p)‖ ^ 2 ≤ ((τ : ℝ) - 1) *
        ∑ i : Fin (τ - 1), (ξ ⟨i.1, by omega⟩) ^ 2 * ‖x (p + i.1 + 1) - x (τ + p)‖ ^ 2 := by
      rw [hsplit_mix]
      simpa only [Finset.card_fin, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        Nat.cast_sub hτ, Nat.cast_one] using norm_sum_sq_le_card_mul_sum_norm_sq
          (Finset.univ : Finset (Fin (τ - 1)))
          (fun i ↦ ξ ⟨i.1, by omega⟩ • (x (p + i.1 + 1) - x (τ + p)))
    have htele : ∀ i : Fin (τ - 1), ‖x (p + i.1 + 1) - x (τ + p)‖ ^ 2 ≤
        ((τ : ℝ) - 1 - (i.1 : ℝ)) * ∑ r : Fin (τ - 1),
          if i.1 ≤ r.1 then ‖x (p + r.1 + 2) - x (p + r.1 + 1)‖ ^ 2 else 0 := fun i ↦ by
      have hIco : ∀ a b, a ≤ b → ∑ r ∈ Finset.Ico a b, (x (p + r + 2) - x (p + r + 1)) =
          x (p + b + 1) - x (p + a + 1) := fun a b hab ↦ by
        induction b, hab using Nat.le_induction with
        | base => simp
        | succ b hab ih =>
          rw [Finset.sum_Ico_succ_top hab, ih, show p + (b + 1) + 1 = p + b + 2 by omega]; abel
      rw [norm_sub_rev, show x (τ + p) - x (p + i.1 + 1) = ∑ r ∈ Finset.Ico i.1 (τ - 1),
        (x (p + r + 2) - x (p + r + 1)) by
        rw [hIco i.1 (τ - 1) i.2.le, show p + (τ - 1) + 1 = τ + p by omega]]
      have hb := norm_sum_sq_le_card_mul_sum_norm_sq (Finset.Ico i.1 (τ - 1))
        (fun r ↦ x (p + r + 2) - x (p + r + 1))
      rw [Nat.card_Ico, Nat.cast_sub i.2.le, Nat.cast_sub hτ, Nat.cast_one, show
        ∑ r ∈ Finset.Ico i.1 (τ - 1), ‖x (p + r + 2) - x (p + r + 1)‖ ^ 2 = ∑ r : Fin (τ - 1),
          if i.1 ≤ r.1 then ‖x (p + r.1 + 2) - x (p + r.1 + 1)‖ ^ 2 else 0 by
        symm; rw [Fin.sum_univ_eq_sum_range (fun r ↦ if i.1 ≤ r then
          ‖x (p + r + 2) - x (p + r + 1)‖ ^ 2 else 0) (τ - 1), ← Finset.sum_filter]
        exact Finset.sum_congr (by ext r; simp [Finset.mem_Ico, Finset.mem_filter]; omega)
          fun _ _ ↦ rfl] at hb
      exact hb
    have hswap : ∑ i : Fin (τ - 1), (ξ ⟨i.1, by omega⟩) ^ 2 * (((τ : ℝ) - 1 - (i.1 : ℝ)) *
        ∑ r : Fin (τ - 1), if i.1 ≤ r.1 then ‖x (p + r.1 + 2) - x (p + r.1 + 1)‖ ^ 2 else 0) =
        ∑ r, (∑ i, c i r) * ‖x (p + r.1 + 2) - x (p + r.1 + 1)‖ ^ 2 := by
      have h1 : ∀ i : Fin (τ - 1), (ξ ⟨i.1, by omega⟩) ^ 2 * (((τ : ℝ) - 1 - (i.1 : ℝ)) *
          ∑ r : Fin (τ - 1), if i.1 ≤ r.1 then ‖x (p + r.1 + 2) - x (p + r.1 + 1)‖ ^ 2 else 0) =
          ∑ r, c i r * ‖x (p + r.1 + 2) - x (p + r.1 + 1)‖ ^ 2 := fun i ↦ by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by dsimp only [c]; split_ifs <;> ring
      rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ (Finset.sum_mul _ _ _).symm
    exact hcs1.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (htele i) (sq_nonneg _)) hτ_pos.le).trans_eq
        (congrArg (fun z ↦ ((τ : ℝ) - 1) * z) hswap))
  have hsum_p : ∑ p ∈ Finset.range k, ‖multistepMix ξ x (τ + p) - x (τ + p)‖ ^ 2 ≤
      ((τ : ℝ) - 1) * ∑ r : Fin (τ - 1), (∑ i, c i r) *
        ∑ p ∈ Finset.range k, ‖x (p + r.1 + 2) - x (p + r.1 + 1)‖ ^ 2 := by
    refine (Finset.sum_le_sum fun p _ ↦ hstep_j p).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
    exact Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
  have hshift_r : ∀ r : Fin (τ - 1),
      ∑ p ∈ Finset.range k, ‖x (p + r.1 + 2) - x (p + r.1 + 1)‖ ^ 2 ≤
        ∑ s ∈ Finset.range (τ + k), ‖x (s + 1) - x s‖ ^ 2 := fun r ↦ by
    rw [show ∑ p ∈ Finset.range k, ‖x (p + r.1 + 2) - x (p + r.1 + 1)‖ ^ 2 =
      ∑ s ∈ (Finset.range k).image (fun p ↦ p + r.1 + 1), ‖x (s + 1) - x s‖ ^ 2 by
        rw [Finset.sum_image (fun a _ b _ hab ↦ by omega)]]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun s hs ↦ ?_) (fun _ _ _ ↦ sq_nonneg _)
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hs; rw [Finset.mem_range] at hp ⊢; omega
  rw [← show ∑ s ∈ Finset.range (τ + k), ‖x (s + 1) - x s‖ ^ 2 =
    (∑ s : Fin τ, ‖x (s.1 + 1) - x s.1‖ ^ 2) +
      ∑ p ∈ Finset.range k, ‖x (τ + p + 1) - x (τ + p)‖ ^ 2 by
    rw [Finset.sum_range_add, Fin.sum_univ_eq_sum_range (fun s ↦ ‖x (s + 1) - x s‖ ^ 2) τ]]
  refine hsum_p.trans ?_; rw [weakConvexCoeffDelta_def, mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
    (hshift_r r) (Finset.sum_nonneg fun i _ ↦ ?_)) hτ_pos.le
  dsimp only [c]; split_ifs <;> [skip; exact le_rfl]
  have hi : (i.1 : ℝ) ≤ (τ : ℝ) - 1 := by
    have h' : (i.1 : ℝ) ≤ ((τ - 1 : ℕ) : ℝ) := by exact_mod_cast i.2.le
    rwa [Nat.cast_sub hτ, Nat.cast_one] at h'
  exact mul_nonneg (sub_nonneg.2 hi) (sq_nonneg _)

/-- Averaged telescoping descent bound converting a per-step Lyapunov inequality with mixing-error
penalty into an existential stationarity bound over the shifted window `[τ + 1, τ + k]`. -/
theorem stationarity_avg_bound_of_descent {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {τ k : ℕ} (hτ : 1 ≤ τ) (hk : 1 ≤ k) {F : E → ℝ} {F_star β : ℝ}
    (hF_lb : ∀ z, F_star ≤ F z) (hβ_pos : 0 < β) {ξ : Fin τ → ℝ} (hξ_sum : ∑ i, ξ i = 1)
    {x : ℕ → E} {err : ℕ → ℝ} (herr_nn : ∀ m, 0 ≤ err m) {c_step c_mix : ℝ}
    (hc_mix : 0 ≤ c_mix) (hcoef : c_mix * weakConvexCoeffDelta ξ ≤ c_step)
    (hstep_j : ∀ p : ℕ, F (x (τ + p)) - F (x (τ + p + 1)) ≥
      (β / 2) * (err (τ + p + 1)) ^ 2 + c_step * ‖x (τ + p + 1) - x (τ + p)‖ ^ 2 -
        c_mix * ‖multistepMix ξ x (τ + p) - x (τ + p)‖ ^ 2) :
    ∃ p₀ < k, err (τ + p₀ + 1) ≤ Real.sqrt (2 * (F (x τ) - F_star) / (k * β) +
      2 * (c_mix * β) * weakConvexCoeffDelta ξ *
        (∑ r : Fin τ, ‖x (r.1 + 1) - x r.1‖ ^ 2) / (k * β ^ 2)) := by
  have hβne : β ≠ 0 := hβ_pos.ne'
  have hkne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hbound : (β / 2) * ∑ p ∈ Finset.range k, (err (τ + p + 1)) ^ 2 ≤ (F (x τ) - F_star) +
      c_mix * weakConvexCoeffDelta ξ * ∑ r : Fin τ, ‖x (r.1 + 1) - x r.1‖ ^ 2 := by
    have htele : ∑ p ∈ Finset.range k, (F (x (τ + p)) - F (x (τ + p + 1))) =
        F (x τ) - F (x (τ + k)) := by
      simpa [Nat.add_assoc] using Finset.sum_range_sub' (fun m ↦ F (x (τ + m))) k
    have hs := Finset.sum_le_sum fun p (_ : p ∈ Finset.range k) ↦ hstep_j p
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    rw [← Finset.sum_sub_distrib, htele] at hs
    have hmix_mul := mul_le_mul_of_nonneg_left (sum_norm_mix_sub_sq_le hτ hξ_sum x k) hc_mix
    have hdrop := mul_nonneg (sub_nonneg.2 hcoef)
      (Finset.sum_nonneg fun p (_ : p ∈ Finset.range k) ↦ sq_nonneg ‖x (τ + p + 1) - x (τ + p)‖)
    linarith [hF_lb (x (τ + k)), show c_mix * (weakConvexCoeffDelta ξ *
      ((∑ s : Fin τ, ‖x (s.1 + 1) - x s.1‖ ^ 2) +
        ∑ p ∈ Finset.range k, ‖x (τ + p + 1) - x (τ + p)‖ ^ 2)) =
      c_mix * weakConvexCoeffDelta ξ * ∑ s : Fin τ, ‖x (s.1 + 1) - x s.1‖ ^ 2 +
        (c_mix * weakConvexCoeffDelta ξ) *
          ∑ p ∈ Finset.range k, ‖x (τ + p + 1) - x (τ + p)‖ ^ 2 by ring,
      show (c_step - c_mix * weakConvexCoeffDelta ξ) *
        ∑ p ∈ Finset.range k, ‖x (τ + p + 1) - x (τ + p)‖ ^ 2 =
      c_step * ∑ p ∈ Finset.range k, ‖x (τ + p + 1) - x (τ + p)‖ ^ 2 -
        (c_mix * weakConvexCoeffDelta ξ) *
          ∑ p ∈ Finset.range k, ‖x (τ + p + 1) - x (τ + p)‖ ^ 2 by ring]
  have havg : (∑ p ∈ Finset.range k, (err (τ + p + 1)) ^ 2) / k ≤
      2 * (F (x τ) - F_star) / (k * β) + 2 * (c_mix * β) * weakConvexCoeffDelta ξ *
        (∑ r : Fin τ, ‖x (r.1 + 1) - x r.1‖ ^ 2) / (k * β ^ 2) := by
    have hmul2 := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 2 / (k * β))
    rwa [show 2 / (k * β) * ((β / 2) * ∑ p ∈ Finset.range k, (err (τ + p + 1)) ^ 2) =
      (∑ p ∈ Finset.range k, (err (τ + p + 1)) ^ 2) / k by field_simp,
      show 2 / (k * β) * ((F (x τ) - F_star) + c_mix * weakConvexCoeffDelta ξ *
        ∑ r : Fin τ, ‖x (r.1 + 1) - x r.1‖ ^ 2) = 2 * (F (x τ) - F_star) / (k * β) + 2 *
        (c_mix * β) * weakConvexCoeffDelta ξ * (∑ r : Fin τ, ‖x (r.1 + 1) - x r.1‖ ^ 2) /
          (k * β ^ 2) by field_simp] at hmul2
  obtain ⟨p₀, hp₀, hp₀_min⟩ := Finset.exists_min_image (Finset.range k)
    (fun p ↦ (err (τ + p + 1)) ^ 2) ⟨0, Finset.mem_range.2 hk⟩
  refine ⟨p₀, Finset.mem_range.1 hp₀, ?_⟩
  rw [← Real.sqrt_sq (herr_nn (τ + p₀ + 1))]
  refine Real.sqrt_le_sqrt (((le_div_iff₀ (by exact_mod_cast hk)).2 ?_).trans havg)
  simpa [mul_comm] using Finset.sum_le_sum fun p hp ↦ hp₀_min p hp

end GeneralProxAPI

/-! ### Multi-Step Sublinear Sequence Lemma -/

section SublinearSeq

private noncomputable def windowBestIdx (a : ℕ → ℝ) (base : ℕ) : ℕ → ℕ
  | 0 => base
  | j + 1 =>
    let best := windowBestIdx a base j
    if a best ≤ a (base + (j + 1)) then base + (j + 1) else best

private lemma windowBestIdx_ge (a : ℕ → ℝ) (base n : ℕ) :
    base ≤ windowBestIdx a base n := by
  induction n with
  | zero => exact le_rfl
  | succ j ih =>
    dsimp only [windowBestIdx]
    split_ifs <;> omega

private lemma windowBestIdx_le (a : ℕ → ℝ) (base n : ℕ) :
    windowBestIdx a base n ≤ base + n := by
  induction n with
  | zero => simp [windowBestIdx]
  | succ j ih =>
    dsimp only [windowBestIdx]
    split_ifs <;> omega

private lemma le_windowBestIdx (a : ℕ → ℝ) (base n : ℕ) :
    ∀ j ≤ n, a (base + j) ≤ a (windowBestIdx a base n) := by
  induction n with
  | zero => intro j hj; obtain rfl := Nat.le_zero.1 hj; simp [windowBestIdx]
  | succ n ih =>
    intro j hj
    dsimp only [windowBestIdx]
    split_ifs with h
    · rcases eq_or_lt_of_le hj with rfl | hlt
      · exact le_rfl
      · exact (ih j (Nat.lt_succ_iff.1 hlt)).trans h
    · rcases eq_or_lt_of_le hj with rfl | hlt
      · exact (not_le.1 h).le
      · exact ih j (Nat.lt_succ_iff.1 hlt)

/-- Explicit maximizing index selector in the `τ`-step lookback window `{m - τ, ..., m - 1}`. -/
noncomputable def sublinearWindowMaxIdx (τ : ℕ) (a : ℕ → ℝ) (m : ℕ) : ℕ :=
  windowBestIdx a (m - τ) (τ - 1)

/-- For `1 ≤ τ ≤ m`, `sublinearWindowMaxIdx τ a m` lies in `[m - τ, m)`. -/
theorem sublinearWindowMaxIdx_mem {τ m : ℕ} (hτ : 1 ≤ τ) (hm : τ ≤ m) (a : ℕ → ℝ) :
    m - τ ≤ sublinearWindowMaxIdx τ a m ∧ sublinearWindowMaxIdx τ a m < m := by
  refine ⟨windowBestIdx_ge a (m - τ) (τ - 1), ?_⟩
  have hle := windowBestIdx_le a (m - τ) (τ - 1)
  dsimp only [sublinearWindowMaxIdx]
  omega

/-- For `1 ≤ τ`, `sublinearWindowMaxIdx τ a m` maximizes `a` over `{m - τ + i | i : Fin τ}`. -/
theorem apply_le_sublinearWindowMaxIdx {τ m : ℕ} (hτ : 1 ≤ τ) (a : ℕ → ℝ) (i : Fin τ) :
    a (m - τ + i.1) ≤ a (sublinearWindowMaxIdx τ a m) :=
  le_windowBestIdx a (m - τ) (τ - 1) i.1 (by omega)

/-- Explicit iterated window-maximizing index chain starting at `k`: while `τ ≤ idx t`, sets
`idx (t + 1) = sublinearWindowMaxIdx τ a (idx t)`. -/
noncomputable def sublinearChainIdx (τ : ℕ) (a : ℕ → ℝ) (k : ℕ) : ℕ → ℕ
  | 0 => k
  | t + 1 =>
    let cur := sublinearChainIdx τ a k t
    if τ ≤ cur then sublinearWindowMaxIdx τ a cur else cur

/-- Initial value `sublinearChainIdx τ a k 0 = k`. -/
@[simp, grind =] theorem sublinearChainIdx_zero (τ : ℕ) (a : ℕ → ℝ) (k : ℕ) :
    sublinearChainIdx τ a k 0 = k := by rfl

/-- Step equation for `sublinearChainIdx`. -/
theorem sublinearChainIdx_succ (τ : ℕ) (a : ℕ → ℝ) (k t : ℕ) :
    sublinearChainIdx τ a k (t + 1) =
      if τ ≤ sublinearChainIdx τ a k t then
        sublinearWindowMaxIdx τ a (sublinearChainIdx τ a k t)
      else sublinearChainIdx τ a k t := by rfl

private lemma sublinearChainIdx_shift (τ : ℕ) (a : ℕ → ℝ) {k : ℕ} (hk : τ ≤ k) (t : ℕ) :
    sublinearChainIdx τ a k (t + 1) =
      sublinearChainIdx τ a (sublinearWindowMaxIdx τ a k) t := by
  induction t with
  | zero => simp [sublinearChainIdx_succ, hk]
  | succ t ih => rw [sublinearChainIdx_succ, ih]; rfl

private lemma exists_sublinearChainIdx_stop {τ : ℕ} (hτ : 1 ≤ τ) (a : ℕ → ℝ) (k : ℕ) :
    ∃ m : ℕ, k / τ ≤ m ∧ sublinearChainIdx τ a k m < τ ∧
      ∀ t < m, τ ≤ sublinearChainIdx τ a k t := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < τ
    · refine ⟨0, by rw [Nat.div_eq_of_lt hk], by simpa using hk,
        fun _ ht ↦ (Nat.not_lt_zero _ ht).elim⟩
    · have hkτ : τ ≤ k := Nat.le_of_not_lt hk
      obtain ⟨hk'_ge, hk'_lt⟩ := sublinearWindowMaxIdx_mem hτ hkτ a
      obtain ⟨m', hm'_div, hm'_lt, hm'_ge⟩ := ih (sublinearWindowMaxIdx τ a k) hk'_lt
      refine ⟨m' + 1, ?_, by rwa [sublinearChainIdx_shift τ a hkτ], fun t ht ↦ ?_⟩
      · have hdiv : k / τ = (k - τ) / τ + 1 := by
          conv_lhs => rw [← Nat.sub_add_cancel hkτ]; exact Nat.add_div_right (k - τ) hτ
        have := Nat.div_le_div_right (c := τ) hk'_ge; omega
      · cases t with
        | zero => simpa using hkτ
        | succ s => rw [sublinearChainIdx_shift τ a hkτ]; exact hm'_ge s (by omega)

/-- Sharp chain contraction lemma for multi-step sublinear sequences with explicit maximizing
index chain `idx = sublinearChainIdx τ a k`, terminating in `{0, ..., τ - 1}` with at least
`⌊k / τ⌋` steps and monotone chain `r ^ t * a (idx t) ≤ r ^ (t + 1) * a (idx (t + 1))`. -/
theorem sublinear_seq_chain {τ : ℕ} (hτ : 1 ≤ τ) {r : ℝ} (hr : 0 ≤ r) (a : ℕ → ℝ)
    (hrec : ∀ k : ℕ, τ ≤ k →
      a k ≤ r * Finset.univ.sup' ⟨⟨0, hτ⟩, Finset.mem_univ _⟩ (fun i : Fin τ ↦ a (k - τ + i.1))) :
    ∀ k : ℕ, let idx := sublinearChainIdx τ a k
      ∃ m : ℕ, k / τ ≤ m ∧ idx 0 = k ∧ idx m < τ ∧
        (∀ t < m, τ ≤ idx t ∧ idx (t + 1) < idx t) ∧
        (∀ t < m, ∀ i : Fin τ, a (idx t - τ + i.1) ≤ a (idx (t + 1))) ∧
        (∀ t < m, r ^ t * a (idx t) ≤ r ^ (t + 1) * a (idx (t + 1))) ∧
        (∀ t ≤ m, a k ≤ r ^ t * a (idx t)) := by
  intro k idx
  obtain ⟨m, hm_div, hm_lt, hm_ge⟩ := exists_sublinearChainIdx_stop hτ a k
  have hstep_dec : ∀ t < m, τ ≤ idx t ∧ idx (t + 1) < idx t := fun t ht ↦ by
    have hτt : τ ≤ idx t := hm_ge t ht
    have hsucc : idx (t + 1) = sublinearWindowMaxIdx τ a (idx t) := by
      simp only [idx, sublinearChainIdx_succ, hτt, ↓reduceIte]
    rw [hsucc]; exact ⟨hτt, (sublinearWindowMaxIdx_mem hτ hτt a).2⟩
  have hmax : ∀ t < m, ∀ i : Fin τ, a (idx t - τ + i.1) ≤ a (idx (t + 1)) := fun t ht i ↦ by
    have hτt : τ ≤ idx t := hm_ge t ht
    rw [show idx (t + 1) = sublinearWindowMaxIdx τ a (idx t) by
      simp only [idx, sublinearChainIdx_succ, hτt, ↓reduceIte]]
    exact apply_le_sublinearWindowMaxIdx hτ a i
  have hstep_le : ∀ t < m, a (idx t) ≤ r * a (idx (t + 1)) := fun t ht ↦ by
    refine (hrec (idx t) (hm_ge t ht)).trans (mul_le_mul_of_nonneg_left ?_ hr)
    exact Finset.sup'_le _ _ fun i _ ↦ hmax t ht i
  have hchain : ∀ t < m, r ^ t * a (idx t) ≤ r ^ (t + 1) * a (idx (t + 1)) := fun t ht ↦ by
    calc r ^ t * a (idx t) ≤ r ^ t * (r * a (idx (t + 1))) :=
          mul_le_mul_of_nonneg_left (hstep_le t ht) (pow_nonneg hr t)
      _ = r ^ (t + 1) * a (idx (t + 1)) := by ring
  have hpow : ∀ t ≤ m, a k ≤ r ^ t * a (idx t) := fun t ht ↦ by
    induction t with
    | zero => simp [idx]
    | succ s ih => exact (ih (by omega)).trans (hchain s (by omega))
  exact ⟨m, hm_div, rfl, hm_lt, hstep_dec, hmax, hchain, hpow⟩

private lemma sup'_rec_of_weights {τ : ℕ} (hτ : 1 ≤ τ) {c : ℝ} (hc : 0 ≤ c)
    (ξ : Fin τ → ℝ) {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hrec : ∀ k : ℕ, τ ≤ k → a k ≤ c * ∑ i : Fin τ, ξ i * a (k - τ + i.1)) :
    ∀ k : ℕ, τ ≤ k →
      a k ≤ (c * ∑ i : Fin τ, |ξ i|) *
        Finset.univ.sup' ⟨⟨0, hτ⟩, Finset.mem_univ _⟩ (fun i : Fin τ ↦ a (k - τ + i.1)) := by
  intro k hk
  set M := Finset.univ.sup' ⟨⟨0, hτ⟩, Finset.mem_univ _⟩ (fun i : Fin τ ↦ a (k - τ + i.1))
  have hsum_le : ∑ i : Fin τ, ξ i * a (k - τ + i.1) ≤ (∑ i : Fin τ, |ξ i|) * M := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (ha _)).trans (mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun m : Fin τ ↦ a (k - τ + m.1)) (Finset.mem_univ i)) (abs_nonneg _))
  exact (hrec k hk).trans ((mul_le_mul_of_nonneg_left hsum_le hc).trans_eq (by ring))

/-- Weighted sublinear chain lemma deriving the monotone chain `r ^ t * a (idx t) ≤ r ^ (t + 1) *
a (idx (t + 1))` for the explicit maximizing-index chain `idx = sublinearChainIdx τ a k` directly
from a linear multi-step recurrence `a k ≤ c * ∑ i, ξ i * a (k - τ + i)`. -/
theorem sublinear_seq_chain_of_weights {τ : ℕ} (hτ : 1 ≤ τ) {c : ℝ} (hc : 0 ≤ c)
    (ξ : Fin τ → ℝ) {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hrec : ∀ k : ℕ, τ ≤ k → a k ≤ c * ∑ i : Fin τ, ξ i * a (k - τ + i.1)) :
    ∀ k : ℕ, let r : ℝ := c * ∑ i : Fin τ, |ξ i|
      let idx := sublinearChainIdx τ a k
      ∃ m : ℕ, k / τ ≤ m ∧ idx 0 = k ∧ idx m < τ ∧
        (∀ t < m, τ ≤ idx t ∧ idx (t + 1) < idx t) ∧
        (∀ t < m, ∀ i : Fin τ, a (idx t - τ + i.1) ≤ a (idx (t + 1))) ∧
        (∀ t < m, r ^ t * a (idx t) ≤ r ^ (t + 1) * a (idx (t + 1))) ∧
        (∀ t ≤ m, a k ≤ r ^ t * a (idx t)) := by
  have hr_nn : 0 ≤ c * ∑ i : Fin τ, |ξ i| :=
    mul_nonneg hc (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  exact sublinear_seq_chain hτ hr_nn a (sup'_rec_of_weights hτ hc ξ ha hrec)

/-- Complete multi-step sublinear sequence theorem deriving BOTH the monotone chain
`r ^ t * a (idx t) ≤ r ^ (t + 1) * a (idx (t + 1))` (with explicit window-maximizing chain
`idx = sublinearChainIdx τ a k`) AND the geometric decay bound `a k ≤ r ^ ⌊k / τ⌋ * max_{j<τ} a j`
directly from the multi-step recurrence when `r = c * ∑ i, |ξ i| ≤ 1`. -/
theorem sublinear_seq_chain_and_bound_of_weights {τ : ℕ} (hτ : 1 ≤ τ) {c : ℝ} (hc : 0 ≤ c)
    (ξ : Fin τ → ℝ) {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (hr_le : c * ∑ i : Fin τ, |ξ i| ≤ 1)
    (hrec : ∀ k : ℕ, τ ≤ k → a k ≤ c * ∑ i : Fin τ, ξ i * a (k - τ + i.1)) :
    ∀ k : ℕ, let r : ℝ := c * ∑ i : Fin τ, |ξ i|
      let idx := sublinearChainIdx τ a k
      ∃ m : ℕ, k / τ ≤ m ∧ idx 0 = k ∧ idx m < τ ∧
        (∀ t < m, r ^ t * a (idx t) ≤ r ^ (t + 1) * a (idx (t + 1))) ∧
        (∀ t ≤ m, a k ≤ r ^ t * a (idx t)) ∧
        a k ≤ r ^ (k / τ) *
          Finset.univ.sup' ⟨⟨0, hτ⟩, Finset.mem_univ _⟩ (fun j : Fin τ ↦ a j) := by
  intro k r idx
  have hr_nn : 0 ≤ r := mul_nonneg hc (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  obtain ⟨m, hm_div, hidx0, hidxm, _, _, hchain, hpow⟩ :=
    sublinear_seq_chain_of_weights hτ hc ξ ha hrec k
  refine ⟨m, hm_div, hidx0, hidxm, hchain, hpow, ?_⟩
  exact (hpow m le_rfl).trans ((mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hr_nn hr_le hm_div) (ha _)).trans (mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun j : Fin τ ↦ a j) (Finset.mem_univ ⟨idx m, hidxm⟩))
      (pow_nonneg hr_nn _)))

/-- Floor-exponent contraction bound `a k ≤ (c * ∑ |ξ_i|) ^ ⌊k / τ⌋ * max_{j < τ} a j`
derived from a multi-step linear recurrence with `c * ∑ |ξ_i| ≤ 1`. -/
theorem sublinear_seq_bound_of_weights {τ : ℕ} (hτ : 1 ≤ τ) {c : ℝ} (hc : 0 ≤ c)
    (ξ : Fin τ → ℝ) {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (hr_le : c * ∑ i : Fin τ, |ξ i| ≤ 1)
    (hrec : ∀ k : ℕ, τ ≤ k → a k ≤ c * ∑ i : Fin τ, ξ i * a (k - τ + i.1)) :
    ∀ k : ℕ, a k ≤ (c * ∑ i : Fin τ, |ξ i|) ^ (k / τ) *
      Finset.univ.sup' ⟨⟨0, hτ⟩, Finset.mem_univ _⟩ (fun j : Fin τ ↦ a j) :=
  fun k ↦ (sublinear_seq_chain_and_bound_of_weights hτ hc ξ ha hr_le hrec k).choose_spec.2.2.2.2.2

end SublinearSeq

/-! ### Exact Multi-Step PPM for Strongly Convex Functions -/

section StronglyConvexExact

/-- Linear convergence for exact multi-step PPM with signed affine weights (`∑ ξ_i = 1`),
`β > 0`, and `β ≥ (∑ |ξ_i| - 1) / μ` toward a given global minimizer `x_star`. -/
theorem exactPPM_signedWeights_rate_at {n τ : ℕ} (hτ : 1 ≤ τ)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {μ β : ℝ} (hμ : 0 < μ)
    (hF : StrongConvexOn Set.univ μ F) (hβ_pos : 0 < β)
    {ξ : Fin τ → ℝ} (hξ_sum : ∑ i, ξ i = 1) (hβ_min : (∑ i : Fin τ, |ξ i| - 1) / μ ≤ β)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hx : IsExactMultiStepPPM F β ξ x)
    {x_star : EuclideanSpace ℝ (Fin n)} (hmin : IsMinOn F Set.univ x_star) :
    ∀ k : ℕ, ‖x k - x_star‖ ≤ ((∑ i : Fin τ, |ξ i|) / (1 + β * μ)) ^ (k / τ) *
      Finset.univ.sup' ⟨⟨0, hτ⟩, Finset.mem_univ _⟩ (fun j : Fin τ ↦ ‖x j - x_star‖) := by
  have hc : 0 ≤ 1 / (1 + β * μ) := by positivity
  have hr_le : (1 / (1 + β * μ)) * ∑ i : Fin τ, |ξ i| ≤ 1 := by
    rw [one_div, inv_mul_eq_div, div_le_one (by positivity)]
    linarith [(div_le_iff₀ hμ).1 hβ_min]
  simpa [one_div, inv_mul_eq_div, abs_abs] using sublinear_seq_bound_of_weights hτ hc
    (fun i ↦ |ξ i|) (fun k ↦ norm_nonneg (x k - x_star)) (by simpa [abs_abs] using hr_le)
    (fun m hm ↦ by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, (Nat.sub_add_cancel (le_trans hτ hm)).symm⟩
      rw [(isExactMultiStepPPM_iff F β ξ x).1 hx k (by omega)]
      exact (norm_proxOp_sub_min_le_of_strongConvexOn hμ hF hβ_pos hmin _).trans
        (mul_le_mul_of_nonneg_left (norm_multistepMix_sub_le hξ_sum x x_star k) hc))

/-- Linear convergence and unique minimizer existence for exact multi-step PPM with signed affine
weights (`∑ ξ_i = 1`), `β > 0`, and `β ≥ (∑ |ξ_i| - 1) / μ`. -/
theorem exactPPM_signedWeights_rate {n τ : ℕ} (hτ : 1 ≤ τ)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {μ β : ℝ} (hμ : 0 < μ)
    (hF : StrongConvexOn Set.univ μ F) (hβ_pos : 0 < β)
    {ξ : Fin τ → ℝ} (hξ_sum : ∑ i, ξ i = 1) (hβ_min : (∑ i : Fin τ, |ξ i| - 1) / μ ≤ β)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hx : IsExactMultiStepPPM F β ξ x) :
    ∃! x_star : EuclideanSpace ℝ (Fin n), IsMinOn F Set.univ x_star ∧
      ∀ k : ℕ, ‖x k - x_star‖ ≤ ((∑ i : Fin τ, |ξ i|) / (1 + β * μ)) ^ (k / τ) *
        Finset.univ.sup' ⟨⟨0, hτ⟩, Finset.mem_univ _⟩ (fun j : Fin τ ↦ ‖x j - x_star‖) := by
  obtain ⟨x_star, hmin, huniq⟩ := existsUnique_isMinOn_of_strongConvexOn hμ hF
  exact ⟨x_star, ⟨hmin, exactPPM_signedWeights_rate_at hτ hμ hF hβ_pos hξ_sum hβ_min hx hmin⟩,
    fun y ⟨hy, _⟩ ↦ huniq y hy⟩

/-- Linear convergence rate for exact multi-step proximal point iterations on a `μ`-strongly
convex function (`μ > 0`) with nonnegative affine weights (`∑ ξ_i = 1`, `ξ_i ≥ 0`). -/
theorem exactPPM_stronglyConvex_rate {n τ : ℕ} (hτ : 1 ≤ τ)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {μ β : ℝ} (hμ : 0 < μ)
    (hF : StrongConvexOn Set.univ μ F) (hβ : 0 < β)
    {ξ : Fin τ → ℝ} (hξ_nn : ∀ i, 0 ≤ ξ i) (hξ_sum : ∑ i, ξ i = 1)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hx : IsExactMultiStepPPM F β ξ x) :
    ∃! x_star : EuclideanSpace ℝ (Fin n), IsMinOn F Set.univ x_star ∧
      ∀ k : ℕ, ‖x k - x_star‖ ≤ (1 / (1 + β * μ)) ^ (k / τ) *
        Finset.univ.sup' ⟨⟨0, hτ⟩, Finset.mem_univ _⟩ (fun j : Fin τ ↦ ‖x j - x_star‖) := by
  have hsum_abs : ∑ i : Fin τ, |ξ i| = 1 := by simpa [abs_of_nonneg (hξ_nn _)] using hξ_sum
  obtain ⟨x_star, hmin, huniq⟩ := existsUnique_isMinOn_of_strongConvexOn hμ hF
  have hrate := exactPPM_signedWeights_rate_at hτ hμ hF hβ hξ_sum
    (by rw [hsum_abs, sub_self, zero_div]; exact hβ.le) hx hmin
  rw [hsum_abs] at hrate; exact ⟨x_star, ⟨hmin, hrate⟩, fun y ⟨hy, _⟩ ↦ huniq y hy⟩

end StronglyConvexExact

/-! ### Proximal Lipschitzness and Exact Weakly Convex Stationarity -/

section WeaklyConvexExact

/-- Sharp non-strict Lipschitz continuity of `proxOp F β` for `ρ`-weakly convex functions on
`EuclideanSpace ℝ (Fin n)` with `0 < β` and `0 < 1 - ρ * β`. -/
theorem prox_lipschitz_weaklyConvex {n : ℕ} {ρ β : ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : NonsmoothOptimization.IsWeaklyConvex ρ F)
    (hβ : 0 < β) (hρβ : 0 < 1 - ρ * β) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖proxOp F β x - proxOp F β y‖ ≤ (1 / (1 - ρ * β)) * ‖x - y‖ := by
  have hcont := continuous_of_isWeaklyConvex hF; set px := proxOp F β x; set py := proxOp F β y
  have h1 := hF.subgradient_le hcont (smul_sub_proxOp_mem_clarkeGradSet hF hβ hρβ x) py
  have h2 := hF.subgradient_le hcont (smul_sub_proxOp_mem_clarkeGradSet hF hβ hρβ y) px
  rw [norm_sub_rev py px] at h1
  have hmono : -ρ * ‖px - py‖ ^ 2 ≤ β⁻¹ * (⟪x - y, px - py⟫ - ‖px - py‖ ^ 2) := by
    have h0 : -ρ * ‖px - py‖ ^ 2 ≤ ⟪β⁻¹ • (x - px) - β⁻¹ • (y - py), px - py⟫ := by
      linarith [show ⟪β⁻¹ • (x - px), py - px⟫ + ⟪β⁻¹ • (y - py), px - py⟫ =
        -⟪β⁻¹ • (x - px) - β⁻¹ • (y - py), px - py⟫ by
        rw [show py - px = -(px - py) by abel, inner_neg_right, inner_sub_left]; ring]
    rwa [← smul_sub, real_inner_smul_left, show (x - px) - (y - py) = (x - y) - (px - py) by abel,
      inner_sub_left, real_inner_self_eq_norm_sq] at h0
  have hsq : (1 - ρ * β) * ‖px - py‖ ^ 2 ≤ ‖x - y‖ * ‖px - py‖ := by
    have hmul := mul_le_mul_of_nonneg_left hmono hβ.le
    have hcancel : β * (β⁻¹ * (⟪x - y, px - py⟫ - ‖px - py‖ ^ 2)) =
        ⟪x - y, px - py⟫ - ‖px - py‖ ^ 2 := by rw [← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul]
    nlinarith [real_inner_le_norm (x - y) (px - py)]
  by_cases hp : ‖px - py‖ = 0
  · rw [hp]; positivity
  · rw [one_div]; refine (le_inv_mul_iff₀ hρβ).2 (le_of_mul_le_mul_right ?_
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp)))
    linarith [show (1 - ρ * β) * ‖px - py‖ * ‖px - py‖ = (1 - ρ * β) * ‖px - py‖ ^ 2 by ring]

/-- Proximal Lipschitz bound under the `μ`-convexity convention (`IsWeaklyConvex (-μ) F`). -/
theorem prox_lipschitz_weaklyConvex_negMu {n : ℕ} {μ β : ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : NonsmoothOptimization.IsWeaklyConvex (-μ) F)
    (hβ : 0 < β) (hβμ : 0 < 1 + β * μ) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖proxOp F β x - proxOp F β y‖ ≤ (1 / (1 + β * μ)) * ‖x - y‖ := by
  have h := prox_lipschitz_weaklyConvex hF hβ (by linarith) x y
  rwa [show 1 - -μ * β = 1 + β * μ by ring] at h

private lemma exact_step_descent_aux {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ} {μ β : ℝ}
    (hF : NonsmoothOptimization.IsWeaklyConvex (-μ) F) (hcont : Continuous F)
    (hβ_pos : 0 < β) (hρβ : 0 < 1 - (-μ) * β)
    (x_cur x_mix x_nxt : EuclideanSpace ℝ (Fin n)) (hupd : x_nxt = proxOp F β x_mix) :
    F x_cur - F x_nxt ≥ (β / 2) * ‖β⁻¹ • (x_mix - x_nxt)‖ ^ 2 +
      (1 / (2 * β) + μ / 2) * ‖x_nxt - x_cur‖ ^ 2 - (1 / (2 * β)) * ‖x_mix - x_cur‖ ^ 2 := by
  subst hupd; set p := proxOp F β x_mix; set ζ := β⁻¹ • (x_mix - p)
  have hsub := hF.subgradient_le hcont
    (smul_sub_proxOp_mem_clarkeGradSet hF hβ_pos hρβ x_mix) x_cur
  have hns := norm_sub_sq_real (β • ζ) (x_cur - p)
  rw [show ⟪ζ, x_cur - p⟫ = (1 / (2 * β)) * (‖β • ζ‖ ^ 2 + ‖p - x_cur‖ ^ 2 -
    ‖β • ζ - (x_cur - p)‖ ^ 2) by
      rw [real_inner_smul_left, norm_sub_rev x_cur p] at hns; field_simp at hns ⊢; linarith,
    show ‖β • ζ‖ ^ 2 = β ^ 2 * ‖ζ‖ ^ 2 by rw [norm_smul, Real.norm_of_nonneg hβ_pos.le, mul_pow],
    show β • ζ - (x_cur - p) = x_mix - x_cur by
      simp only [ζ, smul_smul, mul_inv_cancel₀ hβ_pos.ne', one_smul]; abel,
    show (1 / (2 * β)) * (β ^ 2 * ‖ζ‖ ^ 2 + ‖p - x_cur‖ ^ 2 - ‖x_mix - x_cur‖ ^ 2) =
      (β / 2) * ‖ζ‖ ^ 2 + (1 / (2 * β)) * ‖p - x_cur‖ ^ 2 -
        (1 / (2 * β)) * ‖x_mix - x_cur‖ ^ 2 by field_simp, norm_sub_rev x_cur p] at hsub
  linarith

/-- Sublinear proximal-stationarity bound for exact multi-step PPM on a `μ`-weakly convex
function (`IsWeaklyConvex (-μ) F`, `0 < β`, `0 < 1 + β * μ`, `δ(ξ) ≤ 1 + β * μ`). -/
theorem exactPPM_weaklyConvex_stationarity {n τ k : ℕ} (hτ : 1 ≤ τ) (hk : 1 ≤ k)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {μ β F_star : ℝ}
    (hF : NonsmoothOptimization.IsWeaklyConvex (-μ) F) (hF_lb : ∀ z, F_star ≤ F z)
    {ξ : Fin τ → ℝ} (hξ_sum : ∑ i, ξ i = 1)
    (hβ_pos : 0 < β) (hβμ_pos : 0 < 1 + β * μ) (hβ_step : weakConvexCoeffDelta ξ ≤ 1 + β * μ)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hx : IsExactMultiStepPPM F β ξ x) :
    ∃ s ∈ Finset.Icc 1 k, proximalStationarityError F β (x (τ + s)) ≤
      (1 / (1 + β * μ)) * Real.sqrt (2 * (F (x τ) - F_star) / (k * β) +
        weakConvexCoeffDelta ξ * (∑ r : Fin τ, ‖x (r.1 + 1) - x r.1‖ ^ 2) / (k * β ^ 2)) := by
  have hcont := continuous_of_isWeaklyConvex hF; have hρβ : 0 < 1 - (-μ) * β := by linarith
  have hx' := (isExactMultiStepPPM_iff F β ξ x).1 hx
  have hstep_j : ∀ p : ℕ, F (x (τ + p)) - F (x (τ + p + 1)) ≥
      (β / 2) * (‖β⁻¹ • (multistepMix ξ x (τ + p + 1 - 1) - x (τ + p + 1))‖) ^ 2 +
        (1 / (2 * β) + μ / 2) * ‖x (τ + p + 1) - x (τ + p)‖ ^ 2 -
        (1 / (2 * β)) * ‖multistepMix ξ x (τ + p) - x (τ + p)‖ ^ 2 := fun p ↦ by
    simpa only [Nat.add_sub_cancel] using exact_step_descent_aux hF hcont hβ_pos hρβ
      (x (τ + p)) (multistepMix ξ x (τ + p)) (x (τ + p + 1)) (hx' (τ + p) (by omega))
  have hcoef : (1 / (2 * β)) * weakConvexCoeffDelta ξ ≤ 1 / (2 * β) + μ / 2 := by
    rw [← sub_nonneg, show 1 / (2 * β) + μ / 2 - (1 / (2 * β)) * weakConvexCoeffDelta ξ =
      (1 + β * μ - weakConvexCoeffDelta ξ) / (2 * β) by field_simp]
    exact div_nonneg (sub_nonneg.2 hβ_step) (by positivity)
  obtain ⟨p₀, hp₀, hp₀_le⟩ := stationarity_avg_bound_of_descent hτ hk hF_lb hβ_pos hξ_sum
    (err := fun m ↦ ‖β⁻¹ • (multistepMix ξ x (m - 1) - x m)‖)
    (fun _ ↦ norm_nonneg _) (by positivity) hcoef hstep_j
  rw [show 2 * ((1 / (2 * β)) * β) * weakConvexCoeffDelta ξ = weakConvexCoeffDelta ξ by
    field_simp] at hp₀_le
  refine ⟨p₀ + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
  have herr : proximalStationarityError F β (x (τ + (p₀ + 1))) ≤
      (1 / (1 + β * μ)) * ‖β⁻¹ • (multistepMix ξ x (τ + p₀ + 1 - 1) - x (τ + p₀ + 1))‖ := by
    have hlip := prox_lipschitz_weaklyConvex_negMu hF hβ_pos hβμ_pos
      (x (τ + p₀ + 1)) (multistepMix ξ x (τ + p₀))
    rw [← hx' (τ + p₀) (by omega)] at hlip
    rwa [Nat.add_sub_cancel, show τ + (p₀ + 1) = τ + p₀ + 1 by omega,
      proximalStationarityError_eq_div F hβ_pos, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hβ_pos.le), inv_mul_eq_div,
      norm_sub_rev (multistepMix ξ x (τ + p₀)) (x (τ + p₀ + 1)), mul_div_assoc',
      div_le_div_iff_of_pos_right hβ_pos]
  exact herr.trans (mul_le_mul_of_nonneg_left hp₀_le (by positivity))

end WeaklyConvexExact

/-! ### Exact and Sublinear-Sequence Counterexamples on `EuclideanSpace ℝ (Fin 1)` -/

section ExactCounterexamples

private noncomputable def twoStepPair {E : Type*} (a b : E) (s : ℕ → E → E → E) : ℕ → E × E
  | 0 => (a, b)
  | m + 1 => let p := twoStepPair a b s m; (p.2, s m p.1 p.2)

private noncomputable def twoStepSeq {E : Type*} (a b : E) (s : ℕ → E → E → E) (k : ℕ) : E :=
  (twoStepPair a b s k).1

private lemma twoStepSeq_zero {E : Type*} (a b : E) (s : ℕ → E → E → E) :
    twoStepSeq a b s 0 = a := by rfl

private lemma twoStepSeq_one {E : Type*} (a b : E) (s : ℕ → E → E → E) :
    twoStepSeq a b s 1 = b := by rfl

private lemma twoStepSeq_add_two {E : Type*} (a b : E) (s : ℕ → E → E → E) (m : ℕ) :
    twoStepSeq a b s (m + 2) = s m (twoStepSeq a b s m) (twoStepSeq a b s (m + 1)) := by rfl

/-- Coordinate expansion of `multistepMix` for `τ = 2`. -/
theorem multistepMix_two {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ξ : Fin 2 → ℝ) (x : ℕ → E) (m : ℕ) :
    multistepMix ξ x (m + 1) = ξ 0 • x m + ξ 1 • x (m + 1) := by
  simp only [multistepMix_def, Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
  rw [show m + 1 + 1 - 2 + 0 = m by omega, show m + 1 + 1 - 2 + 1 = m + 1 by omega]

/-- Two-element supremum simplifies to `max`. -/
theorem sup'_fin2 (f : Fin 2 → ℝ) :
    Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ f = max (f 0) (f 1) :=
  le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by fin_cases j <;> simp)
    (max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1)))

/-- The half-squared norm `z ↦ (1 / 2) * ‖z‖ ^ 2` is `1`-strongly convex on
`EuclideanSpace ℝ (Fin n)`. -/
theorem strongConvexOn_half_norm_sq (n : ℕ) :
    StrongConvexOn Set.univ (1 : ℝ) (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  convert convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (Set.univ : Set _)) using 1; ext x; ring

/-- Exact proximal map of `z ↦ (1 / 2) * ‖z‖ ^ 2` with step `β > 0`. -/
theorem proxOp_half_norm_sq {n : ℕ} {β : ℝ} (hβ : 0 < β) (x : EuclideanSpace ℝ (Fin n)) :
    proxOp (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) β x =
      (1 / (1 + β)) • x := by
  have hF := isWeaklyConvex_neg_of_strongConvexOn (strongConvexOn_half_norm_sq n)
  symm; rw [eq_proxOp_iff_isMinOn hF hβ (by linarith), isMinOn_univ_iff]; intro z
  have hid := TauCeti.norm_sq_div_two_add_norm_sub_sq_div hβ.ne' (by positivity : 1 + β ≠ 0) x z
  have hdiff : x - (1 / (1 + β)) • x = (β / (1 + β)) • x := by
    calc x - (1 / (1 + β)) • x = (1 - 1 / (1 + β)) • x := by rw [sub_smul, one_smul]
      _ = (β / (1 + β)) • x := by congr 1; field_simp; ring
  rw [show (1 / 2 : ℝ) * ‖z‖ ^ 2 + (1 / (2 * β)) * ‖x - z‖ ^ 2 =
    ‖z‖ ^ 2 / 2 + ‖x - z‖ ^ 2 / (2 * β) by ring,
    show (1 / 2 : ℝ) * ‖(1 / (1 + β)) • x‖ ^ 2 +
      (1 / (2 * β)) * ‖x - (1 / (1 + β)) • x‖ ^ 2 = ‖x‖ ^ 2 / (2 * (1 + β)) by
      rw [hdiff, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity), mul_pow, mul_pow]; field_simp, hid]
  exact le_add_of_nonneg_right (by positivity)

/-- Gradient of `z ↦ (1 / 2) * ‖z‖ ^ 2` at `x` is `x`. -/
theorem hasGradientAt_half_norm_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext d; simp only [smul_apply, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring

/-- Counterexample showing that a multi-step linear recurrence with signed weights fails the
absolute-weight chain inequality when the sequence is permitted to take negative values. -/
theorem counterexample_lemma_sublinear_signed :
    let ξ : Fin 2 → ℝ := ![-1 / 3, 4 / 3]; let a : ℕ → ℝ := fun _ ↦ -1
    (∀ k : ℕ, 2 ≤ k → a k ≤ ∑ i : Fin 2, ξ i * a (k - 2 + i.1)) ∧
    ∀ i₁ : ℕ, i₁ < 2 → ¬ (a 2 ≤ (∑ i : Fin 2, |ξ i|) * a i₁) := by
  intro ξ a; refine ⟨fun k hk ↦ ?_, fun i₁ _ ↦ ?_⟩ <;> simp [ξ, a, Fin.sum_univ_two] <;> norm_num

/-- Counterexample showing that a ceiling exponent `⌈k / τ⌉` fails at `k = 3, τ = 2` for both
exact and `0`-contractive multi-step proximal point iterations on `(1 / 2) * ‖z‖ ^ 2`. -/
theorem counterexample_ceil_exponent_exact_and_inexact :
    let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let ξ : Fin 2 → ℝ := ![1, 0]
    ∃ y : ℕ → EuclideanSpace ℝ (Fin 1),
      y 0 = vec1 0 ∧ y 1 = vec1 1 ∧ IsExactMultiStepPPM F 1 ξ y ∧ IsInexactMultiStepPPM F 1 0 ξ y ∧
      ((1 / 2 : ℝ) ^ (Nat.ceil ((3 : ℝ) / 2))) *
        Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j : Fin 2 ↦ ‖y j‖) < ‖y 3‖ := by
  intro F ξ; let y := twoStepSeq (vec1 0) (vec1 1) (fun _ a _ ↦ proxOp F 1 a)
  have hexact : IsExactMultiStepPPM F 1 ξ y := by
    rw [isExactMultiStepPPM_iff]; intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
    rw [multistepMix_two, show m + 1 + 1 = m + 2 by omega]
    dsimp only [y]; rw [twoStepSeq_add_two]; simp [ξ]
  refine ⟨y, rfl, rfl, hexact, hexact.isInexactMultiStepPPM le_rfl, ?_⟩
  rw [sup'_fin2, show Nat.ceil ((3 : ℝ) / 2) = 2 by rw [Nat.ceil_eq_iff (by norm_num)]; norm_num,
    show y 3 = vec1 (1 / 2) by
      dsimp only [y]; rw [show (3 : ℕ) = 1 + 2 by rfl, twoStepSeq_add_two, twoStepSeq_one,
        proxOp_half_norm_sq zero_lt_one, vec1_smul, mul_one]; norm_num]
  change (1 / 2 : ℝ) ^ 2 * max ‖twoStepSeq (vec1 0) (vec1 1) _ 0‖
    ‖twoStepSeq (vec1 0) (vec1 1) _ 1‖ < ‖vec1 (1 / 2)‖
  rw [twoStepSeq_zero, twoStepSeq_one, norm_vec1, norm_vec1, norm_vec1]; norm_num

/-- Counterexample showing strict Lipschitz inequality fails for `proxOp F β` at `x = y`, while
non-strict `≤` holds with equality on `F(z) = -(1 / 2) ‖z‖^2` (`IsWeaklyConvex 1 F`) at
`β = 1 / 2` for distinct points. -/
theorem counterexample_lemma_nonexpensive_strict :
    (∀ (n : ℕ) (F : EuclideanSpace ℝ (Fin n) → ℝ) (β μ : ℝ)
      (x : EuclideanSpace ℝ (Fin n)),
      ¬ (‖proxOp F β x - proxOp F β x‖ < (1 / (1 - β * μ)) * ‖x - x‖)) ∧
    (let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ -(1 / 2 : ℝ) * ‖z‖ ^ 2
     NonsmoothOptimization.IsWeaklyConvex 1 F ∧
     ‖proxOp F (1 / 2) (vec1 1) - proxOp F (1 / 2) (vec1 0)‖ =
       (1 / (1 - (1 / 2 : ℝ) * 1)) * ‖vec1 1 - vec1 0‖) := by
  refine ⟨fun n F β μ x ↦ by simp, ?_⟩; intro F
  have hwc : NonsmoothOptimization.IsWeaklyConvex 1 F := by
    rw [NonsmoothOptimization.isWeaklyConvex_iff]
    convert convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (Set.univ : Set _)) using 1
    ext z; simp only [F]; ring
  have hprox : ∀ t : ℝ, proxOp F (1 / 2) (vec1 t) = vec1 (2 * t) := fun t ↦ by
    symm; rw [eq_proxOp_iff_isMinOn hwc (by norm_num) (by norm_num), isMinOn_univ_iff]; intro z
    simp only [F]
    rw [show ‖z‖ ^ 2 = (z 0) ^ 2 by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp,
      show ‖vec1 t - z‖ ^ 2 = (t - z 0) ^ 2 by
        conv_lhs =>
          rw [show z = vec1 (z 0) by ext i; fin_cases i; rfl, vec1_sub, norm_vec1, sq_abs]]
    simp only [vec1_sub, norm_vec1, sq_abs]; nlinarith [sq_nonneg (z 0 - 2 * t)]
  refine ⟨hwc, ?_⟩; rw [hprox 1, hprox 0, vec1_sub, vec1_sub, norm_vec1, norm_vec1]; norm_num

/-- Nonconvex, `C^1`, `1`-weakly convex, bounded-below 1D test function separating `1 / (1 - μ β)`
from `1 / (1 + μ β)` when `μ < 0`. -/
noncomputable def bumpNonconvexFun (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  5 - x 0 + (3 / 2) * (max (-1 - x 0) 0) ^ 2 + (1 / 2) * (max (x 0) 0) ^ 2 +
    100 * (max (x 0 - 5) 0) ^ 2 - (1 / 2) * ‖x‖ ^ 2

/-- Definitional unfolding of `bumpNonconvexFun`. -/
theorem bumpNonconvexFun_def (x : EuclideanSpace ℝ (Fin 1)) :
    bumpNonconvexFun x = 5 - x 0 + (3 / 2) * (max (-1 - x 0) 0) ^ 2 +
      (1 / 2) * (max (x 0) 0) ^ 2 + 100 * (max (x 0 - 5) 0) ^ 2 - (1 / 2) * ‖x‖ ^ 2 := by rfl

private lemma convexOn_max_zero_sq : ConvexOn ℝ Set.univ (fun t : ℝ ↦ (max t 0) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  have hmax_le : max (a * x + b * y) 0 ≤ a * max x 0 + b * max y 0 := max_le
    (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
    (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
  nlinarith [pow_le_pow_left₀ (le_max_right (a * x + b * y) 0) hmax_le 2,
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg (max x 0 - max y 0)),
    show (a + b) * (a * max x 0 ^ 2 + b * max y 0 ^ 2) - (a * max x 0 + b * max y 0) ^ 2 =
      a * b * (max x 0 - max y 0) ^ 2 by ring, hab]

private lemma convexOn_max_zero_sq_comp {c d : ℝ} :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 1) ↦ (max (c * x 0 + d) 0) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [show c * (a * x 0 + b * y 0) + d = a * (c * x 0 + d) + b * (c * y 0 + d) by
    calc c * (a * x 0 + b * y 0) + d = c * (a * x 0 + b * y 0) + (a + b) * d := by rw [hab, one_mul]
      _ = a * (c * x 0 + d) + b * (c * y 0 + d) := by ring]
  exact convexOn_max_zero_sq.2 (mem_univ _) (mem_univ _) ha hb hab

/-- Counterexample showing that replacing `1 / (1 + β * μ)` by `1 / (1 - μ * β)` fails for a
nonconvex `(-1)`-weakly convex objective (`μ = -1 < 0`) with `β = 9 / 10`. -/
theorem counterexample_weaklyConvex_stationarity_sign :
    let F := bumpNonconvexFun; let ξ : Fin 1 → ℝ := ![1]
    NonsmoothOptimization.IsWeaklyConvex 1 F ∧ ¬ ConvexOn ℝ Set.univ F ∧
    (∀ z, -(1 / 400 : ℝ) ≤ F z) ∧
    ∃ x : ℕ → EuclideanSpace ℝ (Fin 1),
      x 0 = vec1 0 ∧ IsExactMultiStepPPM F (9 / 10) ξ x ∧
      ∀ s ∈ Finset.Icc 1 3, (1 / (1 - (-1 : ℝ) * (9 / 10))) * Real.sqrt
        (2 * (F (x 1) - (-(1 / 400 : ℝ))) / (3 * (9 / 10)) +
          weakConvexCoeffDelta ξ * (∑ r : Fin 1, ‖x (r.1 + 1) - x r.1‖ ^ 2) /
            (3 * (9 / 10 : ℝ) ^ 2)) < proximalStationarityError F (9 / 10) (x (1 + s)) := by
  intro F ξ
  have hwc : NonsmoothOptimization.IsWeaklyConvex 1 F := by
    rw [NonsmoothOptimization.isWeaklyConvex_iff]
    have hlin : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 1) ↦ 5 - x 0) :=
      ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linarith [show (5 : ℝ) = a * 5 + b * 5 by rw [← add_mul, hab, one_mul]]⟩
    convert ((hlin.add ((convexOn_max_zero_sq_comp (c := -1) (d := -1)).smul
      (by norm_num : (0 : ℝ) ≤ 3 / 2))).add ((convexOn_max_zero_sq_comp (c := 1) (d := 0)).smul
        (by norm_num : (0 : ℝ) ≤ 1 / 2))).add
          ((convexOn_max_zero_sq_comp (c := 1) (d := -5)).smul (by norm_num : (0 : ℝ) ≤ 100))
      using 1
    ext x; simp only [F, bumpNonconvexFun_def, Pi.add_apply, smul_eq_mul,
      show ∀ t : ℝ, -1 * t + -1 = -1 - t from fun _ ↦ by ring,
      show ∀ t : ℝ, 1 * t + 0 = t from fun _ ↦ by ring,
      show ∀ t : ℝ, 1 * t + -5 = t - 5 from fun _ ↦ by ring]; ring
  have hnot_conv : ¬ ConvexOn ℝ Set.univ F := fun hc ↦ by
    have hmid := hc.2 (mem_univ (vec1 (-1))) (mem_univ (vec1 0))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, vec1_smul, vec1_add, F, bumpNonconvexFun_def, vec1_apply, norm_vec1,
      sq_abs] at hmid; norm_num at hmid
  have hlb : ∀ z : EuclideanSpace ℝ (Fin 1), -(1 / 400 : ℝ) ≤ F z := fun z ↦ by
    simp only [F, bumpNonconvexFun_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Fin.isValue,
      Real.norm_eq_abs, sq_abs]; set t := z 0
    rcases le_or_gt t 0 with ht0 | ht0
    · rcases le_or_gt t (-1) with hm1 | hm1
      · rw [max_eq_left (by linarith : 0 ≤ -1 - t)]
        nlinarith [sq_nonneg (t + 1), sq_nonneg (max t 0), sq_nonneg (max (t - 5) 0)]
      · nlinarith [sq_nonneg (t + 1), sq_nonneg (max (-1 - t) 0), sq_nonneg (max t 0),
          sq_nonneg (max (t - 5) 0)]
    · rw [max_eq_left ht0.le]; rcases le_or_gt t 5 with ht5 | ht5
      · nlinarith [sq_nonneg (max (-1 - t) 0), sq_nonneg (max (t - 5) 0)]
      · rw [max_eq_left (sub_nonneg.2 ht5.le)]
        nlinarith [sq_nonneg (t - 5 - 1 / 200), sq_nonneg (max (-1 - t) 0)]
  have hprox : ∀ t : ℝ, 0 ≤ t → t ≤ 4 →
      proxOp F (9 / 10) (vec1 t) = vec1 (t + 9 / 10) := fun t ht0 ht4 ↦ by
    symm; rw [eq_proxOp_iff_isMinOn hwc (by norm_num) (by norm_num), isMinOn_univ_iff]; intro z
    have hdt : ‖vec1 t - z‖ ^ 2 = (z 0 - t) ^ 2 := by
      have hz : z = vec1 (z 0) := by ext i; fin_cases i; rfl
      conv_lhs => rw [hz, vec1_sub, norm_vec1, sq_abs]
      ring
    rw [hdt, show ‖vec1 t - vec1 (t + 9 / 10)‖ ^ 2 = (9 / 10 : ℝ) ^ 2 by
      rw [vec1_sub, norm_vec1, sq_abs]; ring,
      show F (vec1 (t + 9 / 10)) = 5 - (t + 9 / 10) by
        simp only [F, bumpNonconvexFun_def, vec1_apply, norm_vec1, sq_abs]
        rw [max_eq_right (by linarith), max_eq_left (by linarith),
          max_eq_right (by linarith)]; ring,
      show (1 : ℝ) / (2 * (9 / 10)) = 5 / 9 by norm_num]
    simp only [F, bumpNonconvexFun_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Fin.isValue,
      Real.norm_eq_abs, sq_abs]; set s := z 0
    rcases le_or_gt s 0 with hs0 | hs0
    · rw [max_eq_right hs0]; nlinarith [sq_nonneg s, sq_nonneg (t + 9 / 10),
        sq_nonneg (max (-1 - s) 0), sq_nonneg (max (s - 5) 0),
        show (5 / 9 : ℝ) * (s - (t + 9 / 10)) ^ 2 - (1 / 2) * s ^ 2 =
          (1 / 18) * s ^ 2 + (10 / 9) * (t + 9 / 10) * (-s) + (5 / 9) * (t + 9 / 10) ^ 2 by ring]
    · rw [max_eq_left hs0.le]
      nlinarith [sq_nonneg (s - (t + 9 / 10)), sq_nonneg (max (-1 - s) 0),
        sq_nonneg (max (s - 5) 0)]
  let x : ℕ → EuclideanSpace ℝ (Fin 1) := Nat.rec (vec1 0) (fun _ prev ↦ proxOp F (9 / 10) prev)
  have hx_val : ∀ m : ℕ, m ≤ 4 → x m = vec1 ((m : ℝ) * (9 / 10)) := fun m hm ↦ by
    induction m with
    | zero => simp [x]
    | succ m ih =>
      have hm3 : (m : ℝ) ≤ 3 := by exact_mod_cast (by omega : m ≤ 3)
      change proxOp F (9 / 10) (x m) = _
      rw [ih (by omega), hprox _ (by positivity) (by linarith)]; push_cast; congr 1; ring
  have hexact : IsExactMultiStepPPM F (9 / 10) ξ x := by
    rw [isExactMultiStepPPM_iff]; intro _ _
    simp only [ξ, multistepMix_one]; rfl
  refine ⟨hwc, hnot_conv, hlb, x, rfl, hexact, fun s hs ↦ ?_⟩
  have hs_le : s ≤ 3 := (Finset.mem_Icc.1 hs).2
  have hs_real : ((1 + s : ℕ) : ℝ) * (9 / 10) ≤ 4 := by
    have : (s : ℝ) ≤ 3 := by exact_mod_cast hs_le
    push_cast; linarith
  have hsq : Real.sqrt (2 * (5 - 9 / 10 - -(1 / 400 : ℝ)) / (3 * (9 / 10))) < 19 / 10 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [weakConvexCoeffDelta_one, zero_mul, zero_div, add_zero, show F (x 1) = 5 - 9 / 10 by
      rw [hx_val 1 (by omega)]; simp only [F, bumpNonconvexFun_def, vec1_apply, norm_vec1, sq_abs]
      rw [max_eq_right (by norm_num), max_eq_left (by norm_num), max_eq_right (by norm_num)]; ring,
    show proximalStationarityError F (9 / 10) (x (1 + s)) = 1 by
      rw [proximalStationarityError_eq_div F (by norm_num), hx_val (1 + s) (by omega),
        hprox _ (by positivity) hs_real, vec1_sub, norm_vec1]; norm_num,
    show (1 / (1 - (-1 : ℝ) * (9 / 10))) = 10 / 19 by norm_num]; linarith

/-- Counterexample showing that taking the minimum over `0 ≤ s ≤ k` (rather than the shifted
window `τ + 1 ≤ s ≤ τ + k`) fails at `k = 1`, `τ = 2`, `β = 2`, `ξ = ![0, 1]` on
`F(z) = (1 / 2) * ‖z‖ ^ 2` for both proximal variational error and gradient norm. -/
theorem counterexample_weaklyConvex_min_window_zero :
    let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let gradF : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let ξ : Fin 2 → ℝ := ![0, 1]
    NonsmoothOptimization.IsWeaklyConvex (-0) F ∧
    (∀ z, HasGradientAt F (gradF z) z) ∧ (∀ z w, ‖gradF z - gradF w‖ ≤ 1 * ‖z - w‖) ∧
    (∀ z, (0 : ℝ) ≤ F z) ∧ IsMinOn F Set.univ 0 ∧ (∑ i : Fin 2, ξ i = 1) ∧
    weakConvexCoeffDelta ξ = 0 ∧
    ∃ x : ℕ → EuclideanSpace ℝ (Fin 1),
      x 0 = vec1 9 ∧ x 1 = vec1 9 ∧ x 2 = vec1 3 ∧ x 3 = vec1 1 ∧
      IsExactMultiStepPPM F 2 ξ x ∧ IsInexactMultiStepPPM F 2 0 ξ x ∧
      ∀ s ∈ Finset.Icc 0 1,
        (1 / (1 - 0 * 2 : ℝ)) * Real.sqrt (2 * (F (x 2) - 0) / (1 * 2) +
          weakConvexCoeffDelta ξ * (∑ r : Fin 2, ‖x (r.1 + 1) - x r.1‖ ^ 2) / (1 * 2 ^ 2)) <
          proximalStationarityError F 2 (x s) ∧
        Real.sqrt (2 * (F (x 2) - 0) / (1 * 2) +
          weakConvexCoeffDelta ξ * (∑ r : Fin 2, ‖x (r.1 + 1) - x r.1‖ ^ 2) / (1 * 2 ^ 2)) <
          ‖gradF (x s)‖ ∧
        Real.sqrt (2 * (F (x 2) - 0) / (1 * 2) +
          weakConvexCoeffDelta ξ * (∑ r : Fin 2, ‖x (r.1 + 1) - x r.1‖ ^ 2) / (1 * 2 ^ 2)) <
          ‖gradF (x (s + 1))‖ := by
  intro F gradF ξ
  have hwc : NonsmoothOptimization.IsWeaklyConvex (-0) F := by
    rw [neg_zero]; exact (isWeaklyConvex_neg_of_strongConvexOn (strongConvexOn_half_norm_sq 1)).mono
      (by norm_num)
  have hpx : ∀ t : ℝ, proxOp F 2 (vec1 t) = vec1 (t / 3) := fun t ↦ by
    change proxOp (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) 2 (vec1 t) = _
    rw [proxOp_half_norm_sq (by norm_num : (0 : ℝ) < 2), vec1_smul]; congr 1; ring
  let x := twoStepSeq (vec1 9) (vec1 9) (fun _ _ b ↦ proxOp F 2 b)
  have hx0 : x 0 = vec1 9 := rfl
  have hx1 : x 1 = vec1 9 := rfl
  have hx2 : x 2 = vec1 3 := by
    change proxOp F 2 (x 1) = vec1 3
    rw [hx1, hpx]; congr 1; norm_num
  have hx3 : x 3 = vec1 1 := by
    dsimp only [x]; rw [show (3 : ℕ) = 1 + 2 by rfl, twoStepSeq_add_two]
    change proxOp F 2 (x 2) = vec1 1
    rw [hx2, hpx]; congr 1; norm_num
  have hexact : IsExactMultiStepPPM F 2 ξ x := by
    rw [isExactMultiStepPPM_iff]; intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
    rw [multistepMix_two, show m + 1 + 1 = m + 2 by omega]
    dsimp only [x]; rw [twoStepSeq_add_two]; simp [ξ]
  have hδ : weakConvexCoeffDelta ξ = 0 := by
    rw [weakConvexCoeffDelta_two]; simp [ξ]
  have hFx2 : F (x 2) = 9 / 2 := by
    rw [hx2]; change (1 / 2 : ℝ) * ‖vec1 3‖ ^ 2 = 9 / 2; rw [norm_vec1]; norm_num
  have hsqrt_lt3 : Real.sqrt (9 / 2 : ℝ) < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨hwc, fun z ↦ hasGradientAt_half_norm_sq z, fun z w ↦ by simp [gradF],
    fun z ↦ by positivity,
    isMinOn_univ_iff.2 fun z ↦ by
      simp only [F, norm_zero, zero_pow two_ne_zero, mul_zero]; positivity,
    by simp [ξ, Fin.sum_univ_two], hδ, x, hx0, hx1, hx2, hx3, hexact,
    hexact.isInexactMultiStepPPM le_rfl, fun s hs ↦ ?_⟩
  rw [hδ]
  simp only [zero_mul, zero_div, add_zero, sub_zero, one_mul, hFx2,
    show (2 * (9 / 2) / 2 : ℝ) = 9 / 2 by norm_num, div_self (one_ne_zero' ℝ)]
  have herr_9 : proximalStationarityError F 2 (vec1 9) = 3 := by
    rw [proximalStationarityError_eq_div F (by norm_num), hpx, vec1_sub, norm_vec1]; norm_num
  have hgs_val : ∀ u ∈ ({vec1 9, vec1 3} : Set (EuclideanSpace ℝ (Fin 1))),
      3 ≤ ‖gradF u‖ := by
    rintro u (rfl | rfl) <;> simp [gradF, norm_vec1]; norm_num
  have hs_cases : s = 0 ∨ s = 1 := by
    have := (Finset.mem_Icc.1 hs).2; omega
  rcases hs_cases with rfl | rfl
  · refine ⟨?_, ?_, ?_⟩
    · rw [hx0, herr_9]; exact hsqrt_lt3
    · rw [hx0]; exact hsqrt_lt3.trans_le (hgs_val (vec1 9) (by simp))
    · rw [hx1]; exact hsqrt_lt3.trans_le (hgs_val (vec1 9) (by simp))
  · refine ⟨?_, ?_, ?_⟩
    · rw [hx1, herr_9]; exact hsqrt_lt3
    · rw [hx1]; exact hsqrt_lt3.trans_le (hgs_val (vec1 9) (by simp))
    · rw [hx2]; exact hsqrt_lt3.trans_le (hgs_val (vec1 3) (by simp))

end ExactCounterexamples

end Papers.arxiv_2501_08146
