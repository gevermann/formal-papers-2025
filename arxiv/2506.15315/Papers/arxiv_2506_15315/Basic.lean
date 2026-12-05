module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anne Gagneux, Mathurin Massias, and Emmanuel
   Soubies, "Proximal Operators of Sorted Nonconvex Penalties", arXiv:2506.15315 (v1),
   https://arxiv.org/abs/2506.15315v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign
public import TauCeti.Analysis.GradientFlow.MoreauYosida.Basic

import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Basic Properties of Proximal Operators of Sorted Nonconvex Penalties

This module sets up the carriers, general sorted penalty kernels, proximal mappings, existence of
proximal minimizers, and the symmetry/isotonic reductions for proximal operators of sorted
penalties on `EuclideanSpace ℝ (Fin p)`.

## Main declarations

* `Papers.arxiv_2506_15315.sortedAbs`, `Papers.arxiv_2506_15315.nonnegAntitoneCone`,
  `Papers.arxiv_2506_15315.IsSortedWeights`, `Papers.arxiv_2506_15315.slopePenalty`
* `Papers.arxiv_2506_15315.IsSortedPenaltyKernel`,
  `Papers.arxiv_2506_15315.isSortedPenaltyKernel_slope`,
  `Papers.arxiv_2506_15315.sortedPenalty`,
  `Papers.arxiv_2506_15315.sortedProxObj`,
  `Papers.arxiv_2506_15315.unsortedProxObj`
* `Papers.arxiv_2506_15315.proxMap`,
  `Papers.arxiv_2506_15315.proxMap_eq_moreauYosidaResolvent`,
  `Papers.arxiv_2506_15315.proxMapReal`,
  `Papers.arxiv_2506_15315.proxMap_nonempty`,
  `Papers.arxiv_2506_15315.proxMapReal_sortedPenalty_nonempty`
* `Papers.arxiv_2506_15315.mem_proxMapReal_sign`,
  `Papers.arxiv_2506_15315.mem_proxMapReal_mono`,
  `Papers.arxiv_2506_15315.signMul`, `Papers.arxiv_2506_15315.permVec`,
  `Papers.arxiv_2506_15315.proxMapReal_sortedPenalty_eq_sign_perm`,
  `Papers.arxiv_2506_15315.proxMapReal_sortedPenalty_inter_cone`,
  `Papers.arxiv_2506_15315.exists_mem_cone_of_mem_proxMapReal`,
  `Papers.arxiv_2506_15315.proxMapReal_sortedPenalty_eq_argmin_cone_of_strictAnti`,
  `Papers.arxiv_2506_15315.rearrangement_inner_le`
* `Papers.arxiv_2506_15315.constrainedOpt_of_isMinOn_penalized`,
  `Papers.arxiv_2506_15315.exists_nonneg_constrainedOpt_of_isMinOn_penalized`

## Source correspondence

Read against `TSP_clean.tex` (`arXiv:2506.15315v1`):

* `\label{def:slope}`: `Papers.arxiv_2506_15315.slopePenalty`,
  `Papers.arxiv_2506_15315.sortedPenalty_slope_eq`.
* `\label{hyp:gen}`: `Papers.arxiv_2506_15315.IsSortedWeights`,
  `Papers.arxiv_2506_15315.IsSortedPenaltyKernel`,
  `Papers.arxiv_2506_15315.sortedPenalty`.
* `\label{def:prox}`: `Papers.arxiv_2506_15315.proxMap`,
  `Papers.arxiv_2506_15315.proxMapReal`,
  `Papers.arxiv_2506_15315.proxMap_eq_moreauYosidaResolvent`.
* `\label{prop:nonempty-prox}`: `Papers.arxiv_2506_15315.proxMap_nonempty`,
  `Papers.arxiv_2506_15315.proxMapReal_sortedPenalty_nonempty`.
* `\label{prop:sign}`: `Papers.arxiv_2506_15315.mem_proxMapReal_sign`.
* `\label{prop:mono}`: `Papers.arxiv_2506_15315.mem_proxMapReal_mono`.
* `\label{prop:comput_prox}`: `Papers.arxiv_2506_15315.proxMapReal_sortedPenalty_eq_sign_perm`,
  `Papers.arxiv_2506_15315.proxMapReal_sortedPenalty_eq_sign_perm_sortedAbs`.
* `\label{prop:prox_cone}`: `Papers.arxiv_2506_15315.proxMapReal_sortedPenalty_inter_cone`,
  `Papers.arxiv_2506_15315.exists_mem_cone_of_mem_proxMapReal`,
  `Papers.arxiv_2506_15315.proxMapReal_sortedPenalty_eq_argmin_cone_of_strictAnti`.
* `\label{app:details_clustering}`:
  `Papers.arxiv_2506_15315.constrainedOpt_of_isMinOn_penalized`,
  `Papers.arxiv_2506_15315.exists_nonneg_constrainedOpt_of_isMinOn_penalized`.

## Formalization Notes

In `\label{prop:prox_cone}`, when `y ∈ nonnegAntitoneCone p` has tied coordinates (`y i = y j` for
`i < j`), a non-sorted permutation of a minimizer in the tied coordinates can also lie in
`proxMapReal (sortedPenalty ψ lam) η y` (because `\label{prop:mono}` only constrains strict
inequalities `y i < y j`), whereas the right-hand side is restricted to `nonnegAntitoneCone p`.
We formalize the exact intersection identity (`proxMapReal_sortedPenalty_inter_cone`), the fact
that sorting the absolute values of any global minimizer yields a constrained minimizer in the
cone (`exists_mem_cone_of_mem_proxMapReal`), and the full set equality when `y` is strictly
antitone (`proxMapReal_sortedPenalty_eq_argmin_cone_of_strictAnti`).
-/

public section

open Filter Finset Function Set Topology
open scoped NNReal

namespace Papers.arxiv_2506_15315

/-! ### 1. Carriers: sorted magnitudes, nonnegative antitone cone, and sorted penalties -/

section Carriers

variable {p : ℕ}

/-- The coordinates of `x ∈ ℝ^p` in absolute value, sorted in non-increasing order. -/
noncomputable def sortedAbs (x : EuclideanSpace ℝ (Fin p)) : Fin p → ℝ :=
  TauCeti.decSort (fun i ↦ |x i|)

theorem sortedAbs_def (x : EuclideanSpace ℝ (Fin p)) :
    sortedAbs x = TauCeti.decSort (fun i ↦ |x i|) := by rw [sortedAbs]

/-- `sortedAbs x` is antitone (non-increasing). -/
theorem sortedAbs_antitone (x : EuclideanSpace ℝ (Fin p)) : Antitone (sortedAbs x) :=
  TauCeti.decSort_antitone (fun i ↦ |x i|)

/-- Every entry of `sortedAbs x` is nonnegative. -/
theorem sortedAbs_nonneg (x : EuclideanSpace ℝ (Fin p)) (i : Fin p) : 0 ≤ sortedAbs x i := by
  rw [sortedAbs_def, TauCeti.decSort_eq_comp_sortDesc]
  exact abs_nonneg _

/-- Permuting the coordinates of `x` does not change `sortedAbs x`. -/
@[simp]
theorem sortedAbs_comp_perm (x : EuclideanSpace ℝ (Fin p)) (σ : Equiv.Perm (Fin p)) :
    sortedAbs (WithLp.toLp 2 (fun i ↦ x (σ i))) = sortedAbs x := by
  rw [sortedAbs_def, sortedAbs_def]
  exact TauCeti.decSort_comp_perm (fun i ↦ |x i|) σ

/-- Taking entrywise absolute values does not change `sortedAbs x`. -/
@[simp]
theorem sortedAbs_abs (x : EuclideanSpace ℝ (Fin p)) :
    sortedAbs (WithLp.toLp 2 (fun i ↦ |x i|)) = sortedAbs x := by
  simp [sortedAbs_def, abs_abs]

/-- Multiplying each coordinate of `x` by a sign in `{-1, 1}` does not change `sortedAbs x`. -/
theorem sortedAbs_sign_mul (x : EuclideanSpace ℝ (Fin p)) (s : Fin p → ℝ)
    (hs : ∀ i, |s i| = 1) :
    sortedAbs (WithLp.toLp 2 (fun i ↦ s i * x i)) = sortedAbs x := by
  simp [sortedAbs_def, abs_mul, hs]

/-- The cone `K_p^+` of nonnegative, non-increasing vectors in `ℝ^p`. -/
def nonnegAntitoneCone (p : ℕ) : Set (EuclideanSpace ℝ (Fin p)) :=
  {x | Antitone (fun i ↦ x i) ∧ ∀ i, 0 ≤ x i}

@[simp]
theorem mem_nonnegAntitoneCone_iff {x : EuclideanSpace ℝ (Fin p)} :
    x ∈ nonnegAntitoneCone p ↔ Antitone (fun i ↦ x i) ∧ ∀ i, 0 ≤ x i := Iff.rfl

/-- For `x ∈ nonnegAntitoneCone p`, `sortedAbs x` coincides with `x`. -/
theorem sortedAbs_eq_self_of_mem_cone {x : EuclideanSpace ℝ (Fin p)}
    (hx : x ∈ nonnegAntitoneCone p) : sortedAbs x = fun i ↦ x i := by
  rw [sortedAbs_def]
  have habs : (fun i ↦ |x i|) = fun i ↦ x i := by
    ext i
    exact abs_of_nonneg (hx.2 i)
  rw [habs]
  exact TauCeti.decSort_eq_self_of_antitone hx.1

/-- The zero vector lies in `nonnegAntitoneCone p`. -/
theorem zero_mem_nonnegAntitoneCone (p : ℕ) :
    (0 : EuclideanSpace ℝ (Fin p)) ∈ nonnegAntitoneCone p :=
  ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩

/-- `nonnegAntitoneCone p` is convex. -/
theorem convex_nonnegAntitoneCone (p : ℕ) : Convex ℝ (nonnegAntitoneCone p) := by
  intro x hx y hy a b ha hb _
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (hx.1 hij) ha
    have h2 := mul_le_mul_of_nonneg_left (hy.1 hij) hb
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using add_le_add h1 h2
  · have h1 := mul_nonneg ha (hx.2 i)
    have h2 := mul_nonneg hb (hy.2 i)
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using add_nonneg h1 h2

/-- `nonnegAntitoneCone p` is closed in `EuclideanSpace ℝ (Fin p)`. -/
theorem isClosed_nonnegAntitoneCone (p : ℕ) : IsClosed (nonnegAntitoneCone p) := by
  have heq : nonnegAntitoneCone p =
      (⋂ i : Fin p, ⋂ j : Fin p, ⋂ (_ : i ≤ j),
        {x : EuclideanSpace ℝ (Fin p) | x j ≤ x i}) ∩
      (⋂ i : Fin p, {x : EuclideanSpace ℝ (Fin p) | 0 ≤ x i}) := by
    ext x
    simp [nonnegAntitoneCone, Antitone]
  rw [heq]
  refine IsClosed.inter ?_ ?_
  · refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ ?_
    exact isClosed_le (PiLp.continuous_apply 2 _ j) (PiLp.continuous_apply 2 _ i)
  · refine isClosed_iInter fun i ↦ ?_
    exact isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)

/-- A valid non-increasing sequence of nonnegative sorted regularization weights with at least one
strict decrease. -/
structure IsSortedWeights (lam : Fin p → ℝ) : Prop where
  /-- The weights are non-increasing. -/
  antitone : Antitone lam
  /-- The weights are nonnegative. -/
  nonneg : ∀ i, 0 ≤ lam i
  /-- There is at least one strict inequality among the weights. -/
  exists_strict : ∃ i j, lam i > lam j

/-- The sorted `ℓ₁` (SLOPE / OWL) penalty `∑ i, lam i * |x_(i)|`. -/
noncomputable def slopePenalty (lam : Fin p → ℝ) (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ i : Fin p, lam i * sortedAbs x i

theorem slopePenalty_def (lam : Fin p → ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    slopePenalty lam x = ∑ i : Fin p, lam i * sortedAbs x i := by rw [slopePenalty]

/-- Regularity, concavity, and monotonicity hypotheses on the scalar penalty kernel `ψ(z, λ)`
defining a sorted nonconvex penalty. -/
structure IsSortedPenaltyKernel (ψ : ℝ → ℝ → ℝ) : Prop where
  /-- A zero weight contributes zero penalty for every nonnegative argument. -/
  zero_right : ∀ z, 0 ≤ z → ψ z 0 = 0
  /-- For `λ > 0`, `z ↦ ψ(z, λ)` is continuous on `[0, ∞)`. -/
  continuousOn : ∀ lam > 0, ContinuousOn (fun z ↦ ψ z lam) (Set.Ici 0)
  /-- For `λ > 0`, `z ↦ ψ(z, λ)` is non-decreasing on `[0, ∞)`. -/
  monotoneOn : ∀ lam > 0, MonotoneOn (fun z ↦ ψ z lam) (Set.Ici 0)
  /-- For `λ > 0`, `z ↦ ψ(z, λ)` is concave on `[0, ∞)`. -/
  concaveOn : ∀ lam > 0, ConcaveOn ℝ (Set.Ici 0) (fun z ↦ ψ z lam)
  /-- For `λ > 0`, `ψ(0, λ) = 0`. -/
  map_zero : ∀ lam > 0, ψ 0 lam = 0
  /-- For `λ > 0`, `z ↦ ψ(z, λ)` is `C¹` on `(0, ∞)`. -/
  contDiffOn_Ioi : ∀ lam > 0, ContDiffOn ℝ 1 (fun z ↦ ψ z lam) (Set.Ioi 0)
  /-- For `λ > 0`, the right derivative limit `lim_{z → 0⁺} ψ'(z, λ)` exists in `[0, +∞]`. -/
  exists_deriv_limit_zero : ∀ lam > 0, ∃ L : EReal, 0 ≤ L ∧
    Filter.Tendsto (fun z ↦ ((deriv (fun t ↦ ψ t lam) z : ℝ) : EReal))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds L)
  /-- For every `z > 0`, `λ ↦ ψ'(z, λ)` is non-decreasing on `(0, ∞)`. -/
  deriv_mono_lam : ∀ z > 0, MonotoneOn (fun lam ↦ deriv (fun t ↦ ψ t lam) z) (Set.Ioi 0)

/-- The linear SLOPE kernel `(z, λ) ↦ λ * z` satisfies `IsSortedPenaltyKernel`. -/
theorem isSortedPenaltyKernel_slope : IsSortedPenaltyKernel (fun z lam ↦ lam * z) where
  zero_right _ _ := zero_mul _
  continuousOn lam _ := (continuous_const.mul continuous_id).continuousOn
  monotoneOn lam hlam _ _ _ _ hab := mul_le_mul_of_nonneg_left hab hlam.le
  concaveOn lam _ := ⟨convex_Ici 0, fun x _ y _ a b _ _ _ ↦ by
    simp only [smul_eq_mul]
    linarith⟩
  map_zero lam _ := mul_zero lam
  contDiffOn_Ioi lam _ := (contDiff_const.mul contDiff_id).contDiffOn
  exists_deriv_limit_zero lam hlam := by
    refine ⟨(lam : EReal), by exact_mod_cast hlam.le, ?_⟩
    have hd : (fun z : ℝ ↦ ((deriv (fun t ↦ lam * t) z : ℝ) : EReal)) =
        fun _ ↦ (lam : EReal) := by
      ext z
      have hdz : deriv (fun t : ℝ ↦ lam * t) z = lam := by
        rw [deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
      rw [hdz]
    rw [hd]; exact tendsto_const_nhds
  deriv_mono_lam z _ l₁ _ l₂ _ hle := by
    change deriv (fun t : ℝ ↦ l₁ * t) z ≤ deriv (fun t : ℝ ↦ l₂ * t) z
    have h1 : deriv (fun t : ℝ ↦ l₁ * t) z = l₁ := by
      rw [deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
    have h2 : deriv (fun t : ℝ ↦ l₂ * t) z = l₂ := by
      rw [deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
    rw [h1, h2]; exact hle

/-- The general sorted penalty `Ψ(x) = ∑ i, ψ(|x_(i)|, λ_i)`. -/
noncomputable def sortedPenalty (ψ : ℝ → ℝ → ℝ) (lam : Fin p → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ i : Fin p, ψ (sortedAbs x i) (lam i)

theorem sortedPenalty_def (ψ : ℝ → ℝ → ℝ) (lam : Fin p → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    sortedPenalty ψ lam x = ∑ i : Fin p, ψ (sortedAbs x i) (lam i) := by rw [sortedPenalty]

/-- The sorted penalty with linear kernel `(z, λ) ↦ λ * z` equals `slopePenalty`. -/
theorem sortedPenalty_slope_eq (lam : Fin p → ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    sortedPenalty (fun z l ↦ l * z) lam x = slopePenalty lam x := by
  rw [sortedPenalty_def, slopePenalty_def]

/-- For `z ≥ 0` and `λ ≥ 0`, a sorted penalty kernel satisfies `0 ≤ ψ(z, λ)`. -/
theorem IsSortedPenaltyKernel.nonneg {ψ : ℝ → ℝ → ℝ} (hψ : IsSortedPenaltyKernel ψ)
    {z lam : ℝ} (hz : 0 ≤ z) (hlam : 0 ≤ lam) : 0 ≤ ψ z lam := by
  rcases hlam.eq_or_lt with rfl | hpos
  · rw [hψ.zero_right z hz]
  · rw [← hψ.map_zero lam hpos]
    exact hψ.monotoneOn lam hpos self_mem_Ici hz hz

/-- For `λ ≥ 0`, `z ↦ ψ(z, λ)` is non-decreasing on `[0, ∞)`. -/
theorem IsSortedPenaltyKernel.monotoneOn_of_nonneg {ψ : ℝ → ℝ → ℝ} (hψ : IsSortedPenaltyKernel ψ)
    {lam : ℝ} (hlam : 0 ≤ lam) : MonotoneOn (fun z ↦ ψ z lam) (Set.Ici 0) := by
  rcases hlam.eq_or_lt with rfl | hpos
  · intro a ha b hb _
    change ψ a 0 ≤ ψ b 0
    rw [hψ.zero_right a ha, hψ.zero_right b hb]
  · exact hψ.monotoneOn lam hpos

/-- For `λ ≥ 0`, `z ↦ ψ(z, λ)` is continuous on `[0, ∞)`. -/
theorem IsSortedPenaltyKernel.continuousOn_of_nonneg {ψ : ℝ → ℝ → ℝ}
    (hψ : IsSortedPenaltyKernel ψ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ContinuousOn (fun z ↦ ψ z lam) (Set.Ici 0) := by
  rcases hlam.eq_or_lt with rfl | hpos
  · exact continuousOn_const.congr fun z hz ↦ hψ.zero_right z hz
  · exact hψ.continuousOn lam hpos

/-- The sorted penalty is nonnegative for nonnegative weights. -/
theorem sortedPenalty_nonneg {ψ : ℝ → ℝ → ℝ} (hψ : IsSortedPenaltyKernel ψ)
    {lam : Fin p → ℝ} (hlam : ∀ i, 0 ≤ lam i) (x : EuclideanSpace ℝ (Fin p)) :
    0 ≤ sortedPenalty ψ lam x :=
  Finset.sum_nonneg fun i _ ↦ hψ.nonneg (sortedAbs_nonneg x i) (hlam i)

/-- Taking coordinatewise absolute values preserves `sortedPenalty`. -/
@[simp]
theorem sortedPenalty_abs (ψ : ℝ → ℝ → ℝ) (lam : Fin p → ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    sortedPenalty ψ lam (WithLp.toLp 2 (fun i ↦ |x i|)) = sortedPenalty ψ lam x := by
  simp [sortedPenalty_def]

/-- Permuting coordinates preserves `sortedPenalty`. -/
@[simp]
theorem sortedPenalty_comp_perm (ψ : ℝ → ℝ → ℝ) (lam : Fin p → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (σ : Equiv.Perm (Fin p)) :
    sortedPenalty ψ lam (WithLp.toLp 2 (fun i ↦ x (σ i))) = sortedPenalty ψ lam x := by
  simp [sortedPenalty_def]

/-- On `nonnegAntitoneCone p`, `sortedPenalty` reduces to the unsorted sum
`∑ i, ψ (x i) (lam i)`. -/
theorem sortedPenalty_eq_unsorted_of_mem_cone (ψ : ℝ → ℝ → ℝ) (lam : Fin p → ℝ)
    {x : EuclideanSpace ℝ (Fin p)} (hx : x ∈ nonnegAntitoneCone p) :
    sortedPenalty ψ lam x = ∑ i : Fin p, ψ (x i) (lam i) := by
  simp [sortedPenalty_def, sortedAbs_eq_self_of_mem_cone hx]

/-- Coordinatewise magnitude dominance implies dominance of the sorted penalty. -/
theorem sortedPenalty_le_of_abs_le {ψ : ℝ → ℝ → ℝ} (hψ : IsSortedPenaltyKernel ψ)
    {lam : Fin p → ℝ} (hlam : ∀ i, 0 ≤ lam i) {x z : EuclideanSpace ℝ (Fin p)}
    (hxz : ∀ i, |x i| ≤ |z i|) :
    sortedPenalty ψ lam x ≤ sortedPenalty ψ lam z := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hdec : sortedAbs x i ≤ sortedAbs z i :=
    TauCeti.decSort_mono (x := fun j ↦ |x j|) (y := fun j ↦ |z j|) hxz i
  exact hψ.monotoneOn_of_nonneg (hlam i) (sortedAbs_nonneg x i) (sortedAbs_nonneg z i) hdec

private lemma decSort_add_const {n : ℕ} (u : Fin n → ℝ) (c : ℝ) :
    TauCeti.decSort (fun i ↦ u i + c) = fun i ↦ TauCeti.decSort u i + c :=
  TauCeti.decSort_comp_monotone (f := fun t : ℝ ↦ t + c)
    (fun _ _ h ↦ add_le_add_left h c) u

private lemma abs_decSort_sub_le {n : ℕ} (u v : Fin n → ℝ) (δ : ℝ)
    (huv : ∀ i, |u i - v i| ≤ δ) (j : Fin n) :
    |TauCeti.decSort u j - TauCeti.decSort v j| ≤ δ := by
  have h1 : ∀ i, u i ≤ v i + δ := fun i ↦ by linarith [(abs_le.mp (huv i)).2]
  have h2 : ∀ i, v i ≤ u i + δ := fun i ↦ by linarith [(abs_le.mp (huv i)).1]
  have hd1 := TauCeti.decSort_mono h1 j
  have hd2 := TauCeti.decSort_mono h2 j
  rw [decSort_add_const] at hd1 hd2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma continuous_sortedAbs_apply (i : Fin p) :
    Continuous (fun x : EuclideanSpace ℝ (Fin p) ↦ sortedAbs x i) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy ↦ ?_⟩
  rw [Real.dist_eq]
  have hcoord : ∀ j, |(|y j|) - (|x j|)| ≤ dist y x := fun j ↦ by
    have h1 : |(|y j|) - (|x j|)| ≤ |y j - x j| := abs_abs_sub_abs_le (y j) (x j)
    have h2 : |y j - x j| ≤ dist y x := by
      simpa [Real.dist_eq] using PiLp.dist_apply_le y x j
    exact h1.trans h2
  exact (abs_decSort_sub_le (fun j ↦ |y j|) (fun j ↦ |x j|) (dist y x) hcoord i).trans_lt hy

/-- The sorted penalty `x ↦ sortedPenalty ψ lam x` is continuous on `EuclideanSpace ℝ (Fin p)`. -/
theorem continuous_sortedPenalty {ψ : ℝ → ℝ → ℝ} (hψ : IsSortedPenaltyKernel ψ)
    {lam : Fin p → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    Continuous (sortedPenalty ψ lam) := by
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  exact (hψ.continuousOn_of_nonneg (hlam i)).comp_continuous (continuous_sortedAbs_apply i)
    (fun x ↦ sortedAbs_nonneg x i)

/-- The sorted proximal objective `Q_{ηΨ}(x; y) = (1 / (2 η)) ‖y - x‖² + Ψ(x)`. -/
noncomputable def sortedProxObj (ψ : ℝ → ℝ → ℝ) (lam : Fin p → ℝ) (η : ℝ)
    (y x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 / (2 * η)) * ‖y - x‖ ^ 2 + sortedPenalty ψ lam x

theorem sortedProxObj_def (ψ : ℝ → ℝ → ℝ) (lam : Fin p → ℝ) (η : ℝ)
    (y x : EuclideanSpace ℝ (Fin p)) :
    sortedProxObj ψ lam η y x = (1 / (2 * η)) * ‖y - x‖ ^ 2 + sortedPenalty ψ lam x := by
  rw [sortedProxObj]

/-- The unsorted proximal objective `P_{ηψ}(x; y) = ∑ i, ψ(x_i, λ_i) + (1 / (2 η)) ‖y - x‖²`. -/
noncomputable def unsortedProxObj (ψ : ℝ → ℝ → ℝ) (lam : Fin p → ℝ) (η : ℝ)
    (y x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ i : Fin p, ψ (x i) (lam i) + (1 / (2 * η)) * ‖y - x‖ ^ 2

theorem unsortedProxObj_def (ψ : ℝ → ℝ → ℝ) (lam : Fin p → ℝ) (η : ℝ)
    (y x : EuclideanSpace ℝ (Fin p)) :
    unsortedProxObj ψ lam η y x =
      ∑ i : Fin p, ψ (x i) (lam i) + (1 / (2 * η)) * ‖y - x‖ ^ 2 := by
  rw [unsortedProxObj]

/-- On `nonnegAntitoneCone p`, `sortedProxObj` and `unsortedProxObj` agree. -/
theorem sortedProxObj_eq_unsortedProxObj_of_mem_cone (ψ : ℝ → ℝ → ℝ) (lam : Fin p → ℝ) (η : ℝ)
    (y : EuclideanSpace ℝ (Fin p)) {x : EuclideanSpace ℝ (Fin p)}
    (hx : x ∈ nonnegAntitoneCone p) :
    sortedProxObj ψ lam η y x = unsortedProxObj ψ lam η y x := by
  rw [sortedProxObj_def, unsortedProxObj_def, sortedPenalty_eq_unsorted_of_mem_cone ψ lam hx,
    add_comm]

end Carriers

/-! ### 2. Proximal mapping and existence of proximal minimizers -/

section ProximalMapping

variable {p : ℕ}

/-- The proximal mapping `prox_Ψ(y) = argmin_z { Ψ(z) + (1/2) ‖z - y‖² }` for an extended-real
valued function `Ψ : ℝ^p → EReal`. -/
noncomputable def proxMap (Ψ : EuclideanSpace ℝ (Fin p) → EReal)
    (y : EuclideanSpace ℝ (Fin p)) : Set (EuclideanSpace ℝ (Fin p)) :=
  {x | IsMinOn (fun z ↦ Ψ z + (((1 / 2 : ℝ) * ‖z - y‖ ^ 2 : ℝ) : EReal)) Set.univ x}

theorem proxMap_def (Ψ : EuclideanSpace ℝ (Fin p) → EReal)
    (y : EuclideanSpace ℝ (Fin p)) :
    proxMap Ψ y =
      {x | IsMinOn (fun z ↦ Ψ z + (((1 / 2 : ℝ) * ‖z - y‖ ^ 2 : ℝ) : EReal)) Set.univ x} := by
  rw [proxMap]

@[simp]
theorem mem_proxMap_iff {Ψ : EuclideanSpace ℝ (Fin p) → EReal}
    {y x : EuclideanSpace ℝ (Fin p)} :
    x ∈ proxMap Ψ y ↔
      IsMinOn (fun z ↦ Ψ z + (((1 / 2 : ℝ) * ‖z - y‖ ^ 2 : ℝ) : EReal)) Set.univ x := Iff.rfl

/-- `proxMap Ψ y` coincides with `TauCeti.moreauYosidaResolvent Ψ 1 y`. -/
theorem proxMap_eq_moreauYosidaResolvent (Ψ : EuclideanSpace ℝ (Fin p) → EReal)
    (y : EuclideanSpace ℝ (Fin p)) :
    proxMap Ψ y = TauCeti.moreauYosidaResolvent Ψ 1 y := by
  ext x
  rw [mem_proxMap_iff, TauCeti.mem_moreauYosidaResolvent_iff_isMinOn]
  have hfun : (fun z : EuclideanSpace ℝ (Fin p) ↦
      Ψ z + (((1 / 2 : ℝ) * ‖z - y‖ ^ 2 : ℝ) : EReal)) =
      fun z ↦ Ψ z + ((edist y z ^ 2 / (2 * (1 : ℝ≥0)) : ENNReal) : EReal) := by
    ext z
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one]
    congr 2
    rw [dist_comm, dist_eq_norm, NNReal.coe_one, mul_one, one_div, inv_mul_eq_div]
  rw [hfun]

/-- The proximal mapping `prox_{ηΨ}(y)` of a real-valued penalty `Ψ : ℝ^p → ℝ` with stepsize `η`. -/
noncomputable def proxMapReal (Ψ : EuclideanSpace ℝ (Fin p) → ℝ) (η : ℝ)
    (y : EuclideanSpace ℝ (Fin p)) : Set (EuclideanSpace ℝ (Fin p)) :=
  {x | IsMinOn (fun z ↦ η * Ψ z + (1 / 2 : ℝ) * ‖z - y‖ ^ 2) Set.univ x}

theorem proxMapReal_def (Ψ : EuclideanSpace ℝ (Fin p) → ℝ) (η : ℝ)
    (y : EuclideanSpace ℝ (Fin p)) :
    proxMapReal Ψ η y =
      {x | IsMinOn (fun z ↦ η * Ψ z + (1 / 2 : ℝ) * ‖z - y‖ ^ 2) Set.univ x} := by
  rw [proxMapReal]

@[simp]
theorem mem_proxMapReal_iff {Ψ : EuclideanSpace ℝ (Fin p) → ℝ} {η : ℝ}
    {y x : EuclideanSpace ℝ (Fin p)} :
    x ∈ proxMapReal Ψ η y ↔
      IsMinOn (fun z ↦ η * Ψ z + (1 / 2 : ℝ) * ‖z - y‖ ^ 2) Set.univ x := Iff.rfl

/-- `proxMapReal Ψ η y` agrees with `proxMap (fun z ↦ ((η * Ψ z : ℝ) : EReal)) y`. -/
theorem proxMapReal_eq_proxMap (Ψ : EuclideanSpace ℝ (Fin p) → ℝ) (η : ℝ)
    (y : EuclideanSpace ℝ (Fin p)) :
    proxMapReal Ψ η y = proxMap (fun z ↦ ((η * Ψ z : ℝ) : EReal)) y := by
  ext x
  simp only [mem_proxMapReal_iff, mem_proxMap_iff, isMinOn_univ_iff]
  constructor <;> intro h z
  · rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact h z
  · have hz := h z
    rwa [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hz

/-- For `η > 0`, `x ∈ proxMapReal (sortedPenalty ψ lam) η y` iff `x` minimizes
`sortedProxObj ψ lam η y` globally. -/
theorem mem_proxMapReal_iff_isMinOn_sortedProxObj {ψ : ℝ → ℝ → ℝ} {lam : Fin p → ℝ}
    {η : ℝ} (hη : 0 < η) {y x : EuclideanSpace ℝ (Fin p)} :
    x ∈ proxMapReal (sortedPenalty ψ lam) η y ↔
      IsMinOn (sortedProxObj ψ lam η y) Set.univ x := by
  simp only [mem_proxMapReal_iff, isMinOn_univ_iff, sortedProxObj_def]
  have hmul (z : EuclideanSpace ℝ (Fin p)) :
      η * ((1 / (2 * η)) * ‖y - z‖ ^ 2 + sortedPenalty ψ lam z) =
        η * sortedPenalty ψ lam z + (1 / 2 : ℝ) * ‖z - y‖ ^ 2 := by
    rw [norm_sub_rev y z]
    field_simp [hη.ne']
    ring
  constructor <;> intro h z
  · have hz := h z
    rw [← hmul x, ← hmul z] at hz
    exact le_of_mul_le_mul_left hz hη
  · rw [← hmul x, ← hmul z]
    exact mul_le_mul_of_nonneg_left (h z) hη.le

/-- For `η > 0`, `proxMapReal Ψ η y` equals `TauCeti.moreauYosidaResolvent (fun z ↦ (Ψ z : EReal))
⟨η, hη.le⟩ y`. -/
theorem proxMapReal_eq_moreauYosidaResolvent (Ψ : EuclideanSpace ℝ (Fin p) → ℝ)
    {η : ℝ} (hη : 0 < η) (y : EuclideanSpace ℝ (Fin p)) :
    proxMapReal Ψ η y =
      TauCeti.moreauYosidaResolvent (fun z ↦ (Ψ z : EReal)) (⟨η, hη.le⟩ : ℝ≥0) y := by
  let τ : ℝ≥0 := ⟨η, hη.le⟩
  have hτ : (0 : ℝ≥0) < τ := NNReal.coe_pos.mp hη
  have hτ_coe : (τ : ℝ) = η := rfl
  change proxMapReal Ψ η y = TauCeti.moreauYosidaResolvent (fun z ↦ (Ψ z : EReal)) τ y
  have hscale (w : EuclideanSpace ℝ (Fin p)) :
      η * (Ψ w + dist y w ^ 2 / (2 * η)) = η * Ψ w + (1 / 2 : ℝ) * ‖w - y‖ ^ 2 := by
    rw [dist_comm, dist_eq_norm]; field_simp [hη.ne']
  ext x
  rw [mem_proxMapReal_iff, TauCeti.mem_moreauYosidaResolvent_iff_isMinOn,
    isMinOn_univ_iff, isMinOn_univ_iff]
  constructor <;> intro h z
  · rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff, hτ_coe]
    exact le_of_mul_le_mul_left (by rw [hscale x, hscale z]; exact h z) hη
  · have hz := h z
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff, hτ_coe] at hz
    simpa only [hscale x, hscale z] using mul_le_mul_of_nonneg_left hz hη.le

/-- Existence of a proximal point for a proper, lower semicontinuous function whose quadratic
perturbation is coercive. -/
theorem proxMap_nonempty {Ψ : EuclideanSpace ℝ (Fin p) → EReal}
    {y : EuclideanSpace ℝ (Fin p)}
    (hproper : (∀ z, Ψ z ≠ ⊥) ∧ ∃ z₀, Ψ z₀ ≠ ⊤)
    (hlsc : LowerSemicontinuous Ψ)
    (hcoercive : Filter.Tendsto
      (fun z ↦ Ψ z + (((1 / 2 : ℝ) * ‖z - y‖ ^ 2 : ℝ) : EReal))
      (Filter.cocompact (EuclideanSpace ℝ (Fin p))) (nhds ⊤)) :
    (proxMap Ψ y).Nonempty := by
  let f : EuclideanSpace ℝ (Fin p) → EReal :=
    fun z ↦ Ψ z + (((1 / 2 : ℝ) * ‖z - y‖ ^ 2 : ℝ) : EReal)
  have hq_cont : Continuous (fun w : EuclideanSpace ℝ (Fin p) ↦ (1 / 2 : ℝ) * ‖w - y‖ ^ 2) :=
    continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)
  have hf_lsc : LowerSemicontinuous f := fun z a ha ↦ by
    have hbot : ∀ w, (⊥ : EReal) < f w := fun w ↦ bot_lt_iff_ne_bot.mpr <| by
      change Ψ w + (((1 / 2 : ℝ) * ‖w - y‖ ^ 2 : ℝ) : EReal) ≠ ⊥
      rw [ne_eq, EReal.add_eq_bot_iff]; exact not_or.mpr ⟨hproper.1 w, EReal.coe_ne_bot _⟩
    cases hΨz : Ψ z using EReal.rec with
    | bot => exact absurd hΨz (hproper.1 z)
    | top =>
      cases a using EReal.rec with
      | bot => exact Filter.Eventually.of_forall hbot
      | top =>
        change (⊤ : EReal) < Ψ z + (((1 / 2 : ℝ) * ‖z - y‖ ^ 2 : ℝ) : EReal) at ha
        rw [hΨz, EReal.top_add_coe] at ha; exact absurd ha (lt_irrefl _)
      | coe r =>
        let qz : ℝ := (1 / 2 : ℝ) * ‖z - y‖ ^ 2
        have hq_nhds := hq_cont.continuousAt.eventually (Ioi_mem_nhds (by linarith : qz - 1 < qz))
        have hΨ_nhds : ∀ᶠ w in 𝓝 z, ((r - (qz - 1) : ℝ) : EReal) < Ψ w := by
          refine hlsc z _ ?_; change ((r - (qz - 1) : ℝ) : EReal) < Ψ z
          rw [hΨz]; exact EReal.coe_lt_top _
        filter_upwards [hq_nhds, hΨ_nhds] with w hqw hΨw
        calc (r : EReal) = ((r - (qz - 1) : ℝ) : EReal) + ((qz - 1 : ℝ) : EReal) := by
              rw [← EReal.coe_add]; congr 1; ring
          _ < f w := EReal.add_lt_add hΨw (EReal.coe_lt_coe_iff.mpr hqw)
    | coe s =>
      let qz : ℝ := (1 / 2 : ℝ) * ‖z - y‖ ^ 2
      change a < Ψ z + (((1 / 2 : ℝ) * ‖z - y‖ ^ 2 : ℝ) : EReal) at ha
      rw [hΨz, ← EReal.coe_add] at ha
      cases a using EReal.rec with
      | bot => exact Filter.Eventually.of_forall hbot
      | top => exact absurd ha not_top_lt
      | coe r =>
        have hr : r < s + qz := EReal.coe_lt_coe_iff.mp ha
        let δ : ℝ := (s + qz - r) / 2
        have hδ : 0 < δ := by positivity
        have hΨ_nhds : ∀ᶠ w in 𝓝 z, ((s - δ : ℝ) : EReal) < Ψ w := by
          refine hlsc z _ ?_; change ((s - δ : ℝ) : EReal) < Ψ z
          rw [hΨz]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
        have hq_nhds := hq_cont.continuousAt.eventually (Ioi_mem_nhds (by linarith : qz - δ < qz))
        filter_upwards [hΨ_nhds, hq_nhds] with w hΨw hqw
        calc (r : EReal) = ((s - δ : ℝ) : EReal) + ((qz - δ : ℝ) : EReal) := by
              rw [← EReal.coe_add]; congr 1; simp only [δ]; ring
          _ < f w := EReal.add_lt_add hΨw (EReal.coe_lt_coe_iff.mpr hqw)
  obtain ⟨z₀, hz₀⟩ := hproper.2
  have hcoerc_ev : ∀ᶠ z in Filter.cocompact (EuclideanSpace ℝ (Fin p)), f z₀ < f z :=
    hcoercive.eventually (Ioi_mem_nhds (EReal.add_lt_top hz₀ (EReal.coe_ne_top _)))
  rcases Filter.hasBasis_cocompact.eventually_iff.mp hcoerc_ev with ⟨K, hK, hKf⟩
  obtain ⟨x, _, hxmin⟩ := (hf_lsc.lowerSemicontinuousOn (insert z₀ K)).exists_isMinOn
    (insert_nonempty z₀ K) (hK.insert z₀)
  refine ⟨x, (mem_proxMap_iff.mpr (isMinOn_univ_iff.mpr fun z ↦ ?_))⟩
  by_cases hz : z ∈ insert z₀ K
  · exact hxmin hz
  · exact (hxmin (Or.inl rfl)).trans (hKf fun h ↦ hz (Or.inr h)).le

/-- Existence of a proximal point for `sortedPenalty ψ lam` when `ψ` satisfies
`IsSortedPenaltyKernel`, the weights are nonnegative, and `η > 0`. -/
theorem proxMapReal_sortedPenalty_nonempty {ψ : ℝ → ℝ → ℝ} (hψ : IsSortedPenaltyKernel ψ)
    {lam : Fin p → ℝ} (hlam : ∀ i, 0 ≤ lam i) {η : ℝ} (hη : 0 < η)
    (y : EuclideanSpace ℝ (Fin p)) :
    (proxMapReal (sortedPenalty ψ lam) η y).Nonempty := by
  rw [proxMapReal_eq_proxMap]
  refine proxMap_nonempty ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩ ?_ ?_
  · exact (continuous_coe_real_ereal.comp
      (continuous_const.mul (continuous_sortedPenalty hψ hlam))).lowerSemicontinuous
  · rw [EReal.tendsto_nhds_top_iff_real]
    intro M
    have hnorm : Filter.Tendsto (fun z : EuclideanSpace ℝ (Fin p) ↦ ‖z‖)
        (Filter.cocompact (EuclideanSpace ℝ (Fin p))) atTop := tendsto_norm_cocompact_atTop
    have hdist : Filter.Tendsto (fun z : EuclideanSpace ℝ (Fin p) ↦ ‖z - y‖)
        (Filter.cocompact (EuclideanSpace ℝ (Fin p))) atTop := by
      rw [Filter.tendsto_atTop]
      intro b
      filter_upwards [hnorm.eventually (eventually_ge_atTop (b + ‖y‖))] with z hz
      have htri : ‖z‖ ≤ ‖z - y‖ + ‖y‖ := by simpa [sub_add_cancel] using norm_add_le (z - y) y
      linarith
    have hsq : Filter.Tendsto (fun z : EuclideanSpace ℝ (Fin p) ↦ (1 / 2 : ℝ) * ‖z - y‖ ^ 2)
        (Filter.cocompact (EuclideanSpace ℝ (Fin p))) atTop :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop
        (by norm_num : (0 : ℝ) < 1 / 2)).comp hdist
    filter_upwards [hsq.eventually (eventually_gt_atTop M)] with z hz
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
    linarith [mul_nonneg hη.le (sortedPenalty_nonneg hψ hlam z)]

end ProximalMapping

/-! ### 3. Sign, monotonicity, permutation symmetry, and isotonic cone reduction -/

section ProxReductions

variable {p : ℕ}

private lemma norm_sq_sub_eq_sum (y x : EuclideanSpace ℝ (Fin p)) :
    ‖y - x‖ ^ 2 = ∑ i : Fin p, (y i - x i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

private lemma norm_sq_sub_eq_sum' (x y : EuclideanSpace ℝ (Fin p)) :
    ‖x - y‖ ^ 2 = ∑ i : Fin p, (x i - y i) ^ 2 :=
  norm_sq_sub_eq_sum x y

/-- Any minimizer `x ∈ proxMapReal (sortedPenalty ψ lam) η y` agrees in sign with `y`
coordinatewise (`0 ≤ x i * y i`), and vanishes wherever `y i = 0`. -/
theorem mem_proxMapReal_sign {ψ : ℝ → ℝ → ℝ} (hψ : IsSortedPenaltyKernel ψ)
    {lam : Fin p → ℝ} (hlam : ∀ i, 0 ≤ lam i) {η : ℝ} (hη : 0 < η)
    {y x : EuclideanSpace ℝ (Fin p)}
    (hx : x ∈ proxMapReal (sortedPenalty ψ lam) η y) :
    (∀ i, 0 ≤ x i * y i) ∧ (∀ i, y i = 0 → x i = 0) := by
  have hmin := (mem_proxMapReal_iff.mp hx)
  rw [isMinOn_univ_iff] at hmin
  refine ⟨fun i ↦ ?_, fun i hyi ↦ ?_⟩
  · by_contra hneg
    push Not at hneg
    let x' : EuclideanSpace ℝ (Fin p) :=
      WithLp.toLp 2 (Function.update (fun j ↦ x j) i (-x i))
    have habs : ∀ j, |x' j| = |x j| := fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp [x']
      · simp [x', hj]
    have hpen : sortedPenalty ψ lam x' = sortedPenalty ψ lam x := by
      simp [sortedPenalty_def, sortedAbs_def, habs]
    have hle := hmin x'
    rw [hpen, norm_sq_sub_eq_sum' x y, norm_sq_sub_eq_sum' x' y] at hle
    have hdiff : ∑ j : Fin p, (x' j - y j) ^ 2 - ∑ j : Fin p, (x j - y j) ^ 2 =
        4 * (x i * y i) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i (fun j _ hj ↦ by simp [x', hj])
        (fun h ↦ absurd (Finset.mem_univ i) h)]
      simp only [x', Function.update_self]; ring
    linarith
  · by_contra hxi
    let x' : EuclideanSpace ℝ (Fin p) :=
      WithLp.toLp 2 (Function.update (fun j ↦ x j) i 0)
    have habs : ∀ j, |x' j| ≤ |x j| := fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp [x']
      · simp [x', hj]
    have hpen : sortedPenalty ψ lam x' ≤ sortedPenalty ψ lam x :=
      sortedPenalty_le_of_abs_le hψ hlam habs
    have hle := hmin x'
    rw [norm_sq_sub_eq_sum' x y, norm_sq_sub_eq_sum' x' y] at hle
    have hdiff : ∑ j : Fin p, (x' j - y j) ^ 2 - ∑ j : Fin p, (x j - y j) ^ 2 =
        -(x i) ^ 2 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i (fun j _ hj ↦ by simp [x', hj])
        (fun h ↦ absurd (Finset.mem_univ i) h)]
      simp only [x', Function.update_self, hyi]; ring
    have hpos : 0 < (x i) ^ 2 := sq_pos_of_ne_zero hxi
    have hpen' : η * sortedPenalty ψ lam x' ≤ η * sortedPenalty ψ lam x :=
      mul_le_mul_of_nonneg_left hpen hη.le
    linarith

/-- Any minimizer `x ∈ proxMapReal (sortedPenalty ψ lam) η y` preserves strict order of
coordinates of `y`: `y i < y j → x i ≤ x j`. -/
theorem mem_proxMapReal_mono {ψ : ℝ → ℝ → ℝ} {lam : Fin p → ℝ} {η : ℝ}
    {y x : EuclideanSpace ℝ (Fin p)}
    (hx : x ∈ proxMapReal (sortedPenalty ψ lam) η y) :
    ∀ i j, y i < y j → x i ≤ x j := by
  have hmin := (mem_proxMapReal_iff.mp hx)
  rw [isMinOn_univ_iff] at hmin
  intro i j hyij
  by_contra hxij
  push Not at hxij
  have hij : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hyij
  let x' : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (fun k ↦ x (Equiv.swap i j k))
  have hpen : sortedPenalty ψ lam x' = sortedPenalty ψ lam x :=
    sortedPenalty_comp_perm ψ lam x (Equiv.swap i j)
  have hle := hmin x'
  rw [hpen, norm_sq_sub_eq_sum' x y, norm_sq_sub_eq_sum' x' y] at hle
  have hdiff : ∑ k : Fin p, (x' k - y k) ^ 2 - ∑ k : Fin p, (x k - y k) ^ 2 =
      2 * (y i - y j) * (x i - x j) := by
    rw [← Finset.sum_sub_distrib]
    have hsupp : ∀ k ∈ (Finset.univ : Finset (Fin p)), k ∉ ({i, j} : Finset (Fin p)) →
        (x' k - y k) ^ 2 - (x k - y k) ^ 2 = 0 := by
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [x', Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]
    rw [← Finset.sum_subset (Finset.subset_univ {i, j}) hsupp, Finset.sum_pair hij]
    simp only [x', Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  have hprod : (y i - y j) * (x i - x j) < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.mpr hyij) (sub_pos.mpr hxij)
  linarith

/-- Coordinatewise sign multiplication `i ↦ Real.sign (y i) * x i`. -/
noncomputable def signMul (y x : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (fun i ↦ Real.sign (y i) * x i)

theorem signMul_def (y x : EuclideanSpace ℝ (Fin p)) :
    signMul y x = WithLp.toLp 2 (fun i ↦ Real.sign (y i) * x i) := by rw [signMul]

@[simp]
theorem signMul_apply (y x : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    signMul y x i = Real.sign (y i) * x i := by rw [signMul_def]

/-- Coordinate permutation `i ↦ x (σ i)`. -/
def permVec (σ : Equiv.Perm (Fin p)) (x : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (fun i ↦ x (σ i))

theorem permVec_def (σ : Equiv.Perm (Fin p)) (x : EuclideanSpace ℝ (Fin p)) :
    permVec σ x = WithLp.toLp 2 (fun i ↦ x (σ i)) := by rw [permVec]

@[simp]
theorem permVec_apply (σ : Equiv.Perm (Fin p)) (x : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    permVec σ x i = x (σ i) := by rw [permVec_def]

private lemma norm_sq_permVec_sub (σ : Equiv.Perm (Fin p)) (u v : EuclideanSpace ℝ (Fin p)) :
    ‖permVec σ u - permVec σ v‖ ^ 2 = ‖u - v‖ ^ 2 := by
  rw [norm_sq_sub_eq_sum, norm_sq_sub_eq_sum]
  exact Equiv.sum_comp σ (fun i ↦ (u i - v i) ^ 2)

private lemma permVec_inv_cancel (σ : Equiv.Perm (Fin p)) (z : EuclideanSpace ℝ (Fin p)) :
    permVec σ (permVec σ⁻¹ z) = z := by
  ext i; simp [permVec_apply]

private lemma sortedPenalty_permVec (ψ : ℝ → ℝ → ℝ) (lam : Fin p → ℝ)
    (σ : Equiv.Perm (Fin p)) (x : EuclideanSpace ℝ (Fin p)) :
    sortedPenalty ψ lam (permVec σ x) = sortedPenalty ψ lam x :=
  sortedPenalty_comp_perm ψ lam x σ

/-- Permutation equivariance of `proxMapReal (sortedPenalty ψ lam) η`. -/
theorem proxMapReal_sortedPenalty_perm (ψ : ℝ → ℝ → ℝ) (lam : Fin p → ℝ) (η : ℝ)
    (y : EuclideanSpace ℝ (Fin p)) (σ : Equiv.Perm (Fin p)) :
    proxMapReal (sortedPenalty ψ lam) η y =
      permVec σ⁻¹ '' proxMapReal (sortedPenalty ψ lam) η (permVec σ y) := by
  ext x
  constructor
  · intro hx
    refine ⟨permVec σ x, ?_, by ext i; simp [permVec_apply]⟩
    rw [mem_proxMapReal_iff, isMinOn_univ_iff] at hx ⊢
    intro z
    have h1 := hx (permVec σ⁻¹ z)
    have hnorm2 := norm_sq_permVec_sub σ (permVec σ⁻¹ z) y
    rw [permVec_inv_cancel] at hnorm2
    rw [sortedPenalty_permVec, norm_sq_permVec_sub, ← sortedPenalty_permVec ψ lam σ⁻¹ z,
      hnorm2]
    exact h1
  · rintro ⟨q, hq, rfl⟩
    rw [mem_proxMapReal_iff, isMinOn_univ_iff] at hq ⊢
    intro z
    have h1 := hq (permVec σ z)
    have hnorm1 := norm_sq_permVec_sub σ (permVec σ⁻¹ q) y
    rw [permVec_inv_cancel] at hnorm1
    rw [sortedPenalty_permVec, ← hnorm1, ← sortedPenalty_permVec ψ lam σ z,
      ← norm_sq_permVec_sub σ z y]
    exact h1

private lemma sortedPenalty_flipSign (ψ : ℝ → ℝ → ℝ) (lam : Fin p → ℝ)
    (y z : EuclideanSpace ℝ (Fin p)) :
    sortedPenalty ψ lam (WithLp.toLp 2 (fun i ↦ (if y i < 0 then (-1 : ℝ) else 1) * z i)) =
      sortedPenalty ψ lam z := by
  simp only [sortedPenalty_def]
  rw [sortedAbs_sign_mul z _ fun i ↦ by split_ifs <;> norm_num]

private lemma norm_sq_flipSign_sub_abs (y z : EuclideanSpace ℝ (Fin p)) :
    ‖WithLp.toLp 2 (fun i ↦ (if y i < 0 then (-1 : ℝ) else 1) * z i) -
      WithLp.toLp 2 (fun i ↦ |y i|)‖ ^ 2 = ‖z - y‖ ^ 2 := by
  rw [norm_sq_sub_eq_sum', norm_sq_sub_eq_sum']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only
  split_ifs with h
  · rw [abs_of_neg h]; ring
  · rw [abs_of_nonneg (not_lt.mp h)]; ring

private lemma norm_sq_flipSign_sub (y z : EuclideanSpace ℝ (Fin p)) :
    ‖WithLp.toLp 2 (fun i ↦ (if y i < 0 then (-1 : ℝ) else 1) * z i) - y‖ ^ 2 =
      ‖z - WithLp.toLp 2 (fun i ↦ |y i|)‖ ^ 2 := by
  rw [norm_sq_sub_eq_sum', norm_sq_sub_eq_sum']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only
  split_ifs with h
  · rw [abs_of_neg h]; ring
  · rw [abs_of_nonneg (not_lt.mp h)]; ring

/-- Sign symmetry of `proxMapReal (sortedPenalty ψ lam) η`: recovering the proximal set at `y`
from the proximal set at `|y|`. -/
theorem proxMapReal_sortedPenalty_eq_signMul_abs {ψ : ℝ → ℝ → ℝ} (hψ : IsSortedPenaltyKernel ψ)
    {lam : Fin p → ℝ} (hlam : ∀ i, 0 ≤ lam i) {η : ℝ} (hη : 0 < η)
    (y : EuclideanSpace ℝ (Fin p)) :
    proxMapReal (sortedPenalty ψ lam) η y =
      signMul y '' proxMapReal (sortedPenalty ψ lam) η (WithLp.toLp 2 (fun i ↦ |y i|)) := by
  let yabs : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (fun i ↦ |y i|)
  ext x
  constructor
  · intro hx
    obtain ⟨hxy, hzero⟩ := mem_proxMapReal_sign hψ hlam hη hx
    let q : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (fun i ↦ |x i|)
    refine ⟨q, ?_, ?_⟩
    · rw [mem_proxMapReal_iff, isMinOn_univ_iff] at hx ⊢
      intro z
      let z' : EuclideanSpace ℝ (Fin p) :=
        WithLp.toLp 2 (fun i ↦ (if y i < 0 then (-1 : ℝ) else 1) * z i)
      have hpenq : sortedPenalty ψ lam q = sortedPenalty ψ lam x := sortedPenalty_abs ψ lam x
      have hnormq : ‖q - yabs‖ ^ 2 = ‖x - y‖ ^ 2 := by
        rw [norm_sq_sub_eq_sum', norm_sq_sub_eq_sum']
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hmul : |x i| * |y i| = x i * y i := by rw [← abs_mul, abs_of_nonneg (hxy i)]
        have hx2 : |x i| ^ 2 = x i ^ 2 := sq_abs _
        have hy2 : |y i| ^ 2 = y i ^ 2 := sq_abs _
        simp only [q, yabs]; nlinarith
      have h1 := hx z'
      rw [hpenq, hnormq, ← sortedPenalty_flipSign ψ lam y z, ← norm_sq_flipSign_sub y z]
      exact h1
    · ext i; simp only [signMul_apply, q]
      rcases lt_trichotomy (y i) 0 with hyi | hyi | hyi
      · rw [Real.sign_of_neg hyi, abs_of_nonpos (nonpos_of_mul_nonneg_left (hxy i) hyi)]; ring
      · rw [hyi, Real.sign_zero, zero_mul, hzero i hyi]
      · rw [Real.sign_of_pos hyi, abs_of_nonneg (nonneg_of_mul_nonneg_left (hxy i) hyi)]; ring
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨_, hqzero⟩ := mem_proxMapReal_sign hψ hlam hη hq
    rw [mem_proxMapReal_iff, isMinOn_univ_iff] at hq ⊢
    intro z
    let z' : EuclideanSpace ℝ (Fin p) :=
      WithLp.toLp 2 (fun i ↦ (if y i < 0 then (-1 : ℝ) else 1) * z i)
    have hpenq : sortedPenalty ψ lam (signMul y q) = sortedPenalty ψ lam q := by
      have habs : (fun i ↦ |signMul y q i|) = fun i ↦ |q i| := by
        ext i; simp only [signMul_apply, abs_mul]
        by_cases hyi : y i = 0
        · simp [hyi, hqzero i (by simp [hyi])]
        · rcases Real.sign_apply_eq_of_ne_zero (y i) hyi with hs | hs <;> simp [hs]
      rw [sortedPenalty_def, sortedPenalty_def, sortedAbs_def, sortedAbs_def, habs]
    have hnormq : ‖signMul y q - y‖ ^ 2 = ‖q - yabs‖ ^ 2 := by
      rw [norm_sq_sub_eq_sum', norm_sq_sub_eq_sum']
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [signMul_apply, yabs]
      by_cases hyi : y i = 0
      · simp [hyi, hqzero i (by simp [hyi])]
      · rcases lt_trichotomy (y i) 0 with hy_neg | hy0 | hy_pos
        · rw [Real.sign_of_neg hy_neg, abs_of_neg hy_neg]; ring
        · exact absurd hy0 hyi
        · rw [Real.sign_of_pos hy_pos, abs_of_pos hy_pos]; ring
    have h1 := hq z'
    rw [hpenq, hnormq, ← sortedPenalty_flipSign ψ lam y z, ← norm_sq_flipSign_sub_abs y z]
    exact h1

/-- Reduction of the proximal mapping at any `y ∈ ℝ^p` to the permuted nonnegative vector
`i ↦ |y (σ i)|` via sign multiplication and inverse permutation. -/
theorem proxMapReal_sortedPenalty_eq_sign_perm {ψ : ℝ → ℝ → ℝ} (hψ : IsSortedPenaltyKernel ψ)
    {lam : Fin p → ℝ} (hlam : ∀ i, 0 ≤ lam i) {η : ℝ} (hη : 0 < η)
    (y : EuclideanSpace ℝ (Fin p)) (σ : Equiv.Perm (Fin p)) :
    proxMapReal (sortedPenalty ψ lam) η y =
      (fun q ↦ signMul y (permVec σ⁻¹ q)) ''
        proxMapReal (sortedPenalty ψ lam) η (WithLp.toLp 2 (fun i ↦ |y (σ i)|)) := by
  rw [proxMapReal_sortedPenalty_eq_signMul_abs hψ hlam hη y,
    proxMapReal_sortedPenalty_perm ψ lam η (WithLp.toLp 2 (fun i ↦ |y i|)) σ, ← Set.image_comp]
  rfl

/-- Reduction of the proximal mapping at any `y ∈ ℝ^p` to `sortedAbs y` via any sorting
permutation `σ` of `|y|`. -/
theorem proxMapReal_sortedPenalty_eq_sign_perm_sortedAbs {ψ : ℝ → ℝ → ℝ}
    (hψ : IsSortedPenaltyKernel ψ) {lam : Fin p → ℝ} (hlam : ∀ i, 0 ≤ lam i) {η : ℝ}
    (hη : 0 < η) (y : EuclideanSpace ℝ (Fin p)) (σ : Equiv.Perm (Fin p))
    (hσ : Antitone (fun i ↦ |y (σ i)|)) :
    proxMapReal (sortedPenalty ψ lam) η y =
      (fun q ↦ signMul y (permVec σ⁻¹ q)) ''
        proxMapReal (sortedPenalty ψ lam) η (WithLp.toLp 2 (sortedAbs y)) := by
  have hsorted : (fun i ↦ |y (σ i)|) = sortedAbs y := by
    rw [sortedAbs_def, ← TauCeti.decSort_comp_perm (fun i ↦ |y i|) σ]
    exact (TauCeti.decSort_eq_self_of_antitone hσ).symm
  rw [← hsorted]
  exact proxMapReal_sortedPenalty_eq_sign_perm hψ hlam hη y σ

/-- Rearrangement inequality for squared Euclidean distance to `y ∈ nonnegAntitoneCone p`:
replacing `x` by `sortedAbs x` does not increase `‖y - x‖²`. -/
theorem rearrangement_inner_le {y : EuclideanSpace ℝ (Fin p)}
    (hy : y ∈ nonnegAntitoneCone p) (x : EuclideanSpace ℝ (Fin p)) :
    ‖y - WithLp.toLp 2 (sortedAbs x)‖ ^ 2 ≤ ‖y - x‖ ^ 2 := by
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort (fun i ↦ |x i|)
  have hsorted_eq : sortedAbs x = fun i ↦ |x (σ i)| := by
    rw [sortedAbs_def, hσ]; rfl
  have hsum_sq : ∑ i : Fin p, (sortedAbs x i) ^ 2 = ∑ i : Fin p, (x i) ^ 2 := by
    rw [hsorted_eq]
    calc ∑ i : Fin p, |x (σ i)| ^ 2 = ∑ i : Fin p, (x (σ i)) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ sq_abs _
      _ = ∑ i : Fin p, (x i) ^ 2 := Equiv.sum_comp σ (fun i ↦ (x i) ^ 2)
  have hmono : Monovary (fun i ↦ y i) (sortedAbs x) := hy.1.monovary (sortedAbs_antitone x)
  have hrearr : ∑ i : Fin p, y i * sortedAbs x (σ⁻¹ i) ≤ ∑ i : Fin p, y i * sortedAbs x i := by
    simpa [smul_eq_mul] using hmono.sum_smul_comp_perm_le_sum_smul (σ := σ⁻¹)
  have hinner_abs : ∑ i : Fin p, y i * x i ≤ ∑ i : Fin p, y i * |x i| :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (le_abs_self (x i)) (hy.2 i)
  have hcomp_inv : ∑ i : Fin p, y i * |x i| = ∑ i : Fin p, y i * sortedAbs x (σ⁻¹ i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hsorted_eq]; simp
  have hinner : ∑ i : Fin p, y i * x i ≤ ∑ i : Fin p, y i * sortedAbs x i :=
    hinner_abs.trans (hcomp_inv ▸ hrearr)
  rw [norm_sq_sub_eq_sum, norm_sq_sub_eq_sum]
  have hexp (u : Fin p → ℝ) : ∑ i : Fin p, (y i - u i) ^ 2 =
      ∑ i : Fin p, (y i) ^ 2 - 2 * ∑ i : Fin p, y i * u i + ∑ i : Fin p, (u i) ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  rw [hexp (WithLp.toLp 2 (sortedAbs x)), hexp x, hsum_sq]
  linarith

private lemma sortedPenalty_sortedAbs (ψ : ℝ → ℝ → ℝ) (lam : Fin p → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    sortedPenalty ψ lam (WithLp.toLp 2 (sortedAbs x)) = sortedPenalty ψ lam x := by
  have hxK : WithLp.toLp 2 (sortedAbs x) ∈ nonnegAntitoneCone p :=
    ⟨sortedAbs_antitone x, sortedAbs_nonneg x⟩
  rw [sortedPenalty_eq_unsorted_of_mem_cone ψ lam hxK, sortedPenalty_def]

/-- For `y ∈ nonnegAntitoneCone p`, the minimizers of `sortedPenalty ψ lam` that lie in
`nonnegAntitoneCone p` are precisely the minimizers of `unsortedProxObj ψ lam η y` over
`nonnegAntitoneCone p`. -/
theorem proxMapReal_sortedPenalty_inter_cone {ψ : ℝ → ℝ → ℝ} {lam : Fin p → ℝ}
    {η : ℝ} (hη : 0 < η) {y : EuclideanSpace ℝ (Fin p)} (hy : y ∈ nonnegAntitoneCone p) :
    proxMapReal (sortedPenalty ψ lam) η y ∩ nonnegAntitoneCone p =
      {x ∈ nonnegAntitoneCone p |
        IsMinOn (unsortedProxObj ψ lam η y) (nonnegAntitoneCone p) x} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_proxMapReal_iff_isMinOn_sortedProxObj hη]
  constructor
  · rintro ⟨hmin, hxK⟩
    refine ⟨hxK, fun z hzK ↦ ?_⟩
    change unsortedProxObj ψ lam η y x ≤ unsortedProxObj ψ lam η y z
    rw [← sortedProxObj_eq_unsortedProxObj_of_mem_cone ψ lam η y hxK,
      ← sortedProxObj_eq_unsortedProxObj_of_mem_cone ψ lam η y hzK]
    exact hmin (Set.mem_univ z)
  · rintro ⟨hxK, hmin⟩
    refine ⟨fun z _ ↦ ?_, hxK⟩
    change sortedProxObj ψ lam η y x ≤ sortedProxObj ψ lam η y z
    let z' : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (sortedAbs z)
    have hz'K : z' ∈ nonnegAntitoneCone p :=
      ⟨sortedAbs_antitone z, sortedAbs_nonneg z⟩
    have h1 : sortedProxObj ψ lam η y x ≤ sortedProxObj ψ lam η y z' := by
      rw [sortedProxObj_eq_unsortedProxObj_of_mem_cone ψ lam η y hxK,
        sortedProxObj_eq_unsortedProxObj_of_mem_cone ψ lam η y hz'K]
      exact hmin hz'K
    have h2 : sortedProxObj ψ lam η y z' ≤ sortedProxObj ψ lam η y z := by
      rw [sortedProxObj_def, sortedProxObj_def, sortedPenalty_sortedAbs]
      have hdist : ‖y - z'‖ ^ 2 ≤ ‖y - z‖ ^ 2 := rearrangement_inner_le hy z
      have hc : 0 ≤ (1 : ℝ) / (2 * η) := by positivity
      linarith [mul_le_mul_of_nonneg_left hdist hc]
    exact h1.trans h2

/-- If `y ∈ nonnegAntitoneCone p` and `x ∈ proxMapReal (sortedPenalty ψ lam) η y`, then
`sortedAbs x` is a minimizer of `unsortedProxObj ψ lam η y` over `nonnegAntitoneCone p`. -/
theorem exists_mem_cone_of_mem_proxMapReal {ψ : ℝ → ℝ → ℝ} {lam : Fin p → ℝ}
    {η : ℝ} (hη : 0 < η) {y x : EuclideanSpace ℝ (Fin p)} (hy : y ∈ nonnegAntitoneCone p)
    (hx : x ∈ proxMapReal (sortedPenalty ψ lam) η y) :
    WithLp.toLp 2 (sortedAbs x) ∈
      {z ∈ nonnegAntitoneCone p |
        IsMinOn (unsortedProxObj ψ lam η y) (nonnegAntitoneCone p) z} := by
  let x' : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (sortedAbs x)
  have hx'K : x' ∈ nonnegAntitoneCone p := ⟨sortedAbs_antitone x, sortedAbs_nonneg x⟩
  have hmin : IsMinOn (sortedProxObj ψ lam η y) Set.univ x :=
    (mem_proxMapReal_iff_isMinOn_sortedProxObj hη).mp hx
  have hx'_le : sortedProxObj ψ lam η y x' ≤ sortedProxObj ψ lam η y x := by
    rw [sortedProxObj_def, sortedProxObj_def, sortedPenalty_sortedAbs]
    have hdist : ‖y - x'‖ ^ 2 ≤ ‖y - x‖ ^ 2 := rearrangement_inner_le hy x
    have hc : 0 ≤ (1 : ℝ) / (2 * η) := by positivity
    linarith [mul_le_mul_of_nonneg_left hdist hc]
  have hx'_mem : x' ∈ proxMapReal (sortedPenalty ψ lam) η y := by
    rw [mem_proxMapReal_iff_isMinOn_sortedProxObj hη]
    intro z hz
    exact hx'_le.trans (hmin hz)
  rw [← proxMapReal_sortedPenalty_inter_cone hη hy]
  exact ⟨hx'_mem, hx'K⟩

/-- When `y ∈ nonnegAntitoneCone p` is strictly antitone, every proximal point automatically lies
in `nonnegAntitoneCone p`, giving full equality with the constrained isotonic minimizer set. -/
theorem proxMapReal_sortedPenalty_eq_argmin_cone_of_strictAnti {ψ : ℝ → ℝ → ℝ}
    (hψ : IsSortedPenaltyKernel ψ) {lam : Fin p → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {η : ℝ} (hη : 0 < η) {y : EuclideanSpace ℝ (Fin p)}
    (hy : y ∈ nonnegAntitoneCone p) (hstrict : StrictAnti (fun i ↦ y i)) :
    proxMapReal (sortedPenalty ψ lam) η y =
      {x ∈ nonnegAntitoneCone p |
        IsMinOn (unsortedProxObj ψ lam η y) (nonnegAntitoneCone p) x} := by
  rw [← proxMapReal_sortedPenalty_inter_cone hη hy]
  refine Set.Subset.antisymm (fun x hx ↦ ⟨hx, ?_⟩) Set.inter_subset_left
  obtain ⟨hsign, hzero⟩ := mem_proxMapReal_sign hψ hlam hη hx
  have hmono := mem_proxMapReal_mono hx
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact hmono j i (hstrict hlt)
  · rcases (hy.2 i).eq_or_lt with hy0 | hypos
    · rw [hzero i hy0.symm]
    · exact nonneg_of_mul_nonneg_left (hsign i) hypos

end ProxReductions

/-! ### 5. Penalized-to-Constrained Reduction (Appendix A) -/

section PenalizedToConstrained

/-- Any global minimizer `xstar` of a penalized objective `g + Ψ` also minimizes `g` over the
sublevel set `{z | Ψ z ≤ Ψ xstar}` (Appendix A). -/
theorem constrainedOpt_of_isMinOn_penalized {α : Type*} {g Ψ : α → ℝ} {xstar : α}
    (hmin : IsMinOn (fun z ↦ g z + Ψ z) Set.univ xstar) :
    IsMinOn g {z | Ψ z ≤ Ψ xstar} xstar := by
  intro z hz
  change g xstar ≤ g z
  have hle : g xstar + Ψ xstar ≤ g z + Ψ z := hmin (Set.mem_univ z)
  have hΨ : Ψ z ≤ Ψ xstar := hz
  linarith

/-- If `Ψ` is nonnegative and `xstar` globally minimizes `g + Ψ`, then there exists `τ ≥ 0`
(namely `τ = Ψ xstar`) such that `Ψ xstar ≤ τ` and `xstar` minimizes `g` over `{z | Ψ z ≤ τ}`
(Appendix A). -/
theorem exists_nonneg_constrainedOpt_of_isMinOn_penalized {α : Type*} {g Ψ : α → ℝ} {xstar : α}
    (hΨ : ∀ z, 0 ≤ Ψ z) (hmin : IsMinOn (fun z ↦ g z + Ψ z) Set.univ xstar) :
    ∃ τ : ℝ, 0 ≤ τ ∧ Ψ xstar ≤ τ ∧ IsMinOn g {z | Ψ z ≤ τ} xstar :=
  ⟨Ψ xstar, hΨ xstar, le_rfl, constrainedOpt_of_isMinOn_penalized hmin⟩

end PenalizedToConstrained

end Papers.arxiv_2506_15315
