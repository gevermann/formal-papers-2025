module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zepeng Wang, Juan Peypouquet, "Convergence
   Rate Analysis for Monotone Accelerated Proximal Gradient Method", arXiv:2507.00939 (v3),
   https://arxiv.org/abs/2507.00939. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Papers.arxiv_2507_00939.Energy

import PaperLib.Analysis.SpecificLimits.StolzCesaro
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Sublinear Convergence Rate, Iterate Boundedness, and Limit-Point Optimality in the Convex Case

Convex-case (`μ = 0`) convergence analysis for the Monotone Accelerated Proximal-gradient Method
(`M-APM`) in Wang and Peypouquet (`arXiv:2507.00939v3`), establishing the `O(1 / k^2)` objective
rate `F(y_k) - F(xStar) ≤ ‖x_0 - xStar‖ ^ 2 / (2 * γ * s * t_k * (t_k - 1))` for `k ≥ 1`,
`s ∈ (0, 1 / L]`, and `γ ∈ (0, 2 - s * L]`, norm boundedness of all three iterate sequences
`(x_k)`, `(y_k)`, `(z_k)`, a discrete first-order asymptotic recurrence lemma via Stolz–Cesàro
summation, and weak and norm subsequential limit optimality of `(x_k)`, `(y_k)`, `(z_k)` for
`s ∈ (0, 1 / L]` and `γ ∈ (0, 2 - s * L)`.

## Main declarations

* `Papers.arxiv_2507_00939.IsCompositeObjective.quasiconvexOn_erealCompositeObj`,
  `Papers.arxiv_2507_00939.IsCompositeObjective.lowerSemicontinuous_weak_erealCompositeObj`,
  `Papers.arxiv_2507_00939.exists_tendsto_subseq_toWeakSpace_of_isBounded_range`: quasiconvexity
  and weak lower semicontinuity of `erealCompositeObj f g`, and sequential weak compactness in a
  real Hilbert space.
* `Papers.arxiv_2507_00939.IsMAPMSeq.compositeObj_y_le`,
  `Papers.arxiv_2507_00939.IsMAPMSeq.compositeObj_y_le_convex`,
  `Papers.arxiv_2507_00939.IsMAPMSeq.compositeObj_y_succ_sub_le_convex`,
  `Papers.arxiv_2507_00939.IsMAPMSeq.isMinOn_of_weak_mapClusterPt_y`,
  `Papers.arxiv_2507_00939.IsMAPMSeq.isMinOn_of_tendsto_subseq_toWeakSpace_y`,
  `Papers.arxiv_2507_00939.IsMAPMSeq.convex_rate_and_weak_subseq_min`,
  `Papers.arxiv_2507_00939.mapmY_convex_rate_and_weak_subseq_min`: `O(1 / (t_k (t_k - 1)))` rate
  for `k ≥ 1` and weak cluster/subsequential limit optimality of `(y_k)` (`s ∈ (0, 1 / L]`,
  `γ ∈ (0, 2 - s * L]`).
* `Papers.arxiv_2507_00939.IsMAPMSeq.isBounded_range`,
  `Papers.arxiv_2507_00939.mapm_isBounded_range`: norm boundedness of `(x_k)`, `(y_k)`, `(z_k)`.
* `Papers.arxiv_2507_00939.tendsto_of_tendsto_add_mul_sub`,
  `Papers.arxiv_2507_00939.tendsto_of_tendsto_add_mul_sub_of_not_summable`: discrete recurrence
  limit lemma via Stolz–Cesàro summation.
* `Papers.arxiv_2507_00939.IsMAPMSeq.summable_nesterovWeight_sq_mul_norm_gradMapping_sq`,
  `Papers.arxiv_2507_00939.IsMAPMSeq.tendsto_norm_smul_nesterovWeight_gradMapping`,
  `Papers.arxiv_2507_00939.IsMAPMSeq.tendsto_norm_nesterovWeight_smul_sub_x_z`,
  `Papers.arxiv_2507_00939.IsMAPMSeq.tendsto_norm_sub_x_z`,
  `Papers.arxiv_2507_00939.IsMAPMSeq.tendsto_norm_sub_x_y`,
  `Papers.arxiv_2507_00939.IsMAPMSeq.tendsto_norm_sub_z_y`,
  `Papers.arxiv_2507_00939.IsMAPMSeq.weak_subseq_limits_mem_argmin`,
  `Papers.arxiv_2507_00939.IsMAPMSeq.norm_subseq_limits_mem_argmin`,
  `Papers.arxiv_2507_00939.mapm_weak_subseq_limits_mem_argmin`,
  `Papers.arxiv_2507_00939.mapm_norm_subseq_limits_mem_argmin`: iterate-difference vanishing and
  weak/norm subsequential limit optimality (`s ∈ (0, 1 / L]`, `γ ∈ (0, 2 - s * L)`).

## Source correspondence

* `main.tex` (`arXiv:2507.00939v3`), Section 3:
  * Theorem 2:
    `IsCompositeObjective.quasiconvexOn_erealCompositeObj`,
    `IsCompositeObjective.lowerSemicontinuous_weak_erealCompositeObj`,
    `IsMAPMSeq.compositeObj_y_le`, `IsMAPMSeq.compositeObj_y_le_convex`,
    `IsMAPMSeq.compositeObj_y_succ_sub_le_convex`, `IsMAPMSeq.isMinOn_of_weak_mapClusterPt_y`,
    `IsMAPMSeq.isMinOn_of_tendsto_subseq_toWeakSpace_y`,
    `IsMAPMSeq.convex_rate_and_weak_subseq_min`, `mapmY_convex_rate_and_weak_subseq_min`.
  * Lemma 3:
    `IsMAPMSeq.isBounded_range`, `mapm_isBounded_range`.
  * Lemma 4:
    `tendsto_of_tendsto_add_mul_sub`, `tendsto_of_tendsto_add_mul_sub_of_not_summable`.
  * Theorem 5 (unlabelled theorem):
    `exists_tendsto_subseq_toWeakSpace_of_isBounded_range`,
    `IsMAPMSeq.summable_nesterovWeight_sq_mul_norm_gradMapping_sq`,
    `IsMAPMSeq.tendsto_norm_smul_nesterovWeight_gradMapping`,
    `IsMAPMSeq.tendsto_norm_nesterovWeight_smul_sub_x_z`, `IsMAPMSeq.tendsto_norm_sub_x_z`,
    `IsMAPMSeq.tendsto_norm_sub_x_y`, `IsMAPMSeq.tendsto_norm_sub_z_y`,
    `IsMAPMSeq.weak_subseq_limits_mem_argmin`, `IsMAPMSeq.norm_subseq_limits_mem_argmin`,
    `mapm_weak_subseq_limits_mem_argmin`, `mapm_norm_subseq_limits_mem_argmin`.

## References

* Z. Wang and J. Peypouquet, *Convergence Rate Analysis for Monotone Accelerated Proximal Gradient
  Method*, `arXiv:2507.00939v3`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_00939

open Bornology Filter Set Topology TauCeti
open scoped RealInnerProductSpace

/-! ### Weak lower semicontinuity and sequential weak compactness in Hilbert spaces -/

section WeakPreliminaries

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace IsCompositeObjective

/-- Under `IsCompositeObjective`, the extended-real composite objective `erealCompositeObj f g`
is quasiconvex on `Set.univ`. -/
theorem quasiconvexOn_erealCompositeObj {f : H → ℝ} {grad_f : H → H} {g : H → EReal}
    {L μ : ℝ} (h : IsCompositeObjective f grad_f g L μ) :
    QuasiconvexOn ℝ univ (erealCompositeObj f g) := by
  refine convex_univ.quasiconvexOn_of_convex_le fun c ↦ ?_
  rcases eq_or_ne c ⊤ with rfl | hc_top
  · have heq : {x : H | erealCompositeObj f g x ≤ ⊤} = univ :=
      eq_univ_of_forall fun _ ↦ mem_ofPred.2 le_top
    rw [heq]
    exact convex_univ
  rcases eq_or_ne c ⊥ with rfl | hc_bot
  · have heq : {x : H | erealCompositeObj f g x ≤ ⊥} = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦
        h.isProper_erealCompositeObj.ne_bot x (le_bot_iff.1 (mem_ofPred.1 hx))
    rw [heq]
    exact convex_empty
  set r : ℝ := c.toReal
  rw [← EReal.coe_toReal hc_top hc_bot]
  intro x hx y hy a b ha hb hab
  have hpx : (x, r) ∈ {p : H × ℝ | erealCompositeObj f g p.1 ≤ p.2} :=
    mem_ofPred.2 (mem_ofPred.1 hx)
  have hpy : (y, r) ∈ {p : H × ℝ | erealCompositeObj f g p.1 ≤ p.2} :=
    mem_ofPred.2 (mem_ofPred.1 hy)
  have hcomb : erealCompositeObj f g (a • (x, r) + b • (y, r)).1 ≤
      ((a • (x, r) + b • (y, r)).2 : EReal) :=
    mem_ofPred.1 (h.convex_epigraph_erealCompositeObj hpx hpy ha hb hab)
  have hfst : (a • (x, r) + b • (y, r)).1 = a • x + b • y := rfl
  have hsnd : (a • (x, r) + b • (y, r)).2 = r := by
    change a * r + b * r = r
    calc a * r + b * r = (a + b) * r := (add_mul a b r).symm
      _ = 1 * r := by rw [hab]
      _ = r := one_mul r
  rw [hfst, hsnd] at hcomb
  exact mem_ofPred.2 hcomb

/-- Under `IsCompositeObjective`, the extended-real composite objective `erealCompositeObj f g`
is lower semicontinuous with respect to the weak topology `WeakSpace ℝ H`. -/
theorem lowerSemicontinuous_weak_erealCompositeObj {f : H → ℝ} {grad_f : H → H} {g : H → EReal}
    {L μ : ℝ} (h : IsCompositeObjective f grad_f g L μ) :
    LowerSemicontinuous fun u : WeakSpace ℝ H ↦ erealCompositeObj f g ((toWeakSpace ℝ H).symm u) :=
  h.quasiconvexOn_erealCompositeObj.lowerSemicontinuous_comp_toWeakSpace_symm
    h.lowerSemicontinuous_erealCompositeObj

end IsCompositeObjective

end InnerProduct

section HilbertWeakCompact

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every norm-bounded sequence in a real Hilbert space admits a weakly convergent subsequence. -/
theorem exists_tendsto_subseq_toWeakSpace_of_isBounded_range {u : ℕ → H}
    (hbdd : IsBounded (Set.range u)) :
    ∃ uBar : H, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (u (φ n))) atTop (𝓝 (toWeakSpace ℝ H uBar)) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hbdd
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    surjective_inclusionInDoubleDual_of_uniformConvexSpace (𝕜 := ℝ) (E := H)
  have hcomp : IsCompact (toWeakSpace ℝ H '' Metric.closedBall (0 : H) R) :=
    isCompact_toWeakSpace_closedBall hrefl 0 R
  have hseq : IsSeqCompact (toWeakSpace ℝ H '' Metric.closedBall (0 : H) R) :=
    isSeqCompact_toWeakSpace_of_isCompact hcomp
  have hmem : ∀ n : ℕ, toWeakSpace ℝ H (u n) ∈
      toWeakSpace ℝ H '' Metric.closedBall (0 : H) R := fun n ↦
    mem_image_of_mem (toWeakSpace ℝ H) (mem_closedBall_zero_iff.2 (hR (u n) (mem_range_self n)))
  obtain ⟨_, ⟨uBar, _, rfl⟩, φ, hφ, hlim⟩ := hseq hmem
  exact ⟨uBar, φ, hφ, hlim⟩

end HilbertWeakCompact

end WeakPreliminaries

/-! ### Sublinear `O(1 / k^2)` objective rate and weak subsequential optimality of `(y_k)` -/

section ConvexObjectiveRate

private lemma tendsto_nesterovWeight_atTop : Tendsto nesterovWeight atTop atTop :=
  tendsto_atTop_mono half_add_two_le_nesterovWeight
    ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const zero_lt_two)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

namespace IsMAPMSeq

/-- Objective value bound along an `M-APM` sequence with `s ∈ Ioc 0 (1 / L)` and
`γ ∈ Ioc 0 (2 - s * L)` relative to any point `xStar` with `g xStar ≠ ⊤`, for every `k ≥ 1`:
`F(y_k) - F(xStar) ≤ ‖x_0 - xStar‖ ^ 2 / (2 * γ * s * t_k * (t_k - 1))`. -/
theorem compositeObj_y_le {f : H → ℝ} {grad_f : H → H} {g : H → EReal} {L μ s γ : ℝ}
    {x y z : ℕ → H} (hF : IsCompositeObjective f grad_f g L μ) (hs : s ∈ Ioc 0 (1 / L))
    (hγ : γ ∈ Ioc 0 (2 - s * L)) (h : IsMAPMSeq f grad_f g s γ x y z) {xStar : H}
    (hxStar : g xStar ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) :
    compositeObj f g (y k) - compositeObj f g xStar ≤
      ‖x 0 - xStar‖ ^ 2 / (2 * γ * s * nesterovWeight k * (nesterovWeight k - 1)) := by
  cases k with
  | zero => omega
  | succ m =>
    have htk_sub_pos : 0 < nesterovWeight (m + 1) - 1 := sub_pos.2 (one_lt_nesterovWeight_succ m)
    have hden_pos :
        0 < 2 * γ * s * nesterovWeight (m + 1) * (nesterovWeight (m + 1) - 1) :=
      mul_pos (mul_pos (mul_pos (mul_pos zero_lt_two hγ.1) hs.1) (nesterovWeight_pos (m + 1)))
        htk_sub_pos
    have henergy_le : γ * s * nesterovWeight (m + 1) * (nesterovWeight (m + 1) - 1) *
        (compositeObj f g (y (m + 1)) - compositeObj f g xStar) ≤
        (1 / 2 : ℝ) * ‖x 0 - xStar‖ ^ 2 := by
      calc γ * s * nesterovWeight (m + 1) * (nesterovWeight (m + 1) - 1) *
            (compositeObj f g (y (m + 1)) - compositeObj f g xStar)
          ≤ mapmEnergy f g s γ x y xStar (m + 1) := by
            rw [mapmEnergy_def]
            linarith [sq_nonneg ‖mapmXi x y (m + 1) - xStar‖]
        _ ≤ mapmEnergy f g s γ x y xStar 0 :=
            h.antitone_energy hF hs.1 hγ.1.le hγ.2 hxStar (Nat.zero_le (m + 1))
        _ = (1 / 2 : ℝ) * ‖x 0 - xStar‖ ^ 2 := mapmEnergy_zero f g s γ x y xStar
    rw [le_div_iff₀ hden_pos]
    have hscaled : (compositeObj f g (y (m + 1)) - compositeObj f g xStar) *
        (2 * γ * s * nesterovWeight (m + 1) * (nesterovWeight (m + 1) - 1)) =
        2 * (γ * s * nesterovWeight (m + 1) * (nesterovWeight (m + 1) - 1) *
          (compositeObj f g (y (m + 1)) - compositeObj f g xStar)) := by ring
    rw [hscaled]
    linarith

/-- Convex-case (`μ = 0`) objective convergence rate along an `M-APM` sequence with
`s ∈ Ioc 0 (1 / L)` and `γ ∈ Ioc 0 (2 - s * L)` relative to a global minimizer `xStar` of
`erealCompositeObj f g`, for every `k ≥ 1`:
`F(y_k) - F(xStar) ≤ ‖x_0 - xStar‖ ^ 2 / (2 * γ * s * t_k * (t_k - 1))`. -/
theorem compositeObj_y_le_convex {f : H → ℝ} {grad_f : H → H} {g : H → EReal}
    {L s γ : ℝ} {x y z : ℕ → H} (hF : IsCompositeObjective f grad_f g L 0)
    (hs : s ∈ Ioc 0 (1 / L)) (hγ : γ ∈ Ioc 0 (2 - s * L))
    (h : IsMAPMSeq f grad_f g s γ x y z) {xStar : H}
    (hmin : IsMinOn (erealCompositeObj f g) univ xStar) {k : ℕ} (hk : 1 ≤ k) :
    compositeObj f g (y k) - compositeObj f g xStar ≤
      ‖x 0 - xStar‖ ^ 2 / (2 * γ * s * nesterovWeight k * (nesterovWeight k - 1)) :=
  h.compositeObj_y_le hF hs hγ (ne_top_of_isMinOn_erealCompositeObj hF.isProper hmin) hk

/-- Shifted-index (`k + 1`) form of `compositeObj_y_le_convex` using `t_{k+1} (t_{k+1} - 1) =
t_k^2`: `F(y_{k+1}) - F(xStar) ≤ ‖x_0 - xStar‖ ^ 2 / (2 * γ * s * t_k ^ 2)`. -/
theorem compositeObj_y_succ_sub_le_convex {f : H → ℝ} {grad_f : H → H} {g : H → EReal}
    {L s γ : ℝ} {x y z : ℕ → H} (hF : IsCompositeObjective f grad_f g L 0)
    (hs : s ∈ Ioc 0 (1 / L)) (hγ : γ ∈ Ioc 0 (2 - s * L))
    (h : IsMAPMSeq f grad_f g s γ x y z) {xStar : H}
    (hmin : IsMinOn (erealCompositeObj f g) univ xStar) (k : ℕ) :
    compositeObj f g (y (k + 1)) - compositeObj f g xStar ≤
      ‖x 0 - xStar‖ ^ 2 / (2 * γ * s * nesterovWeight k ^ 2) := by
  refine (h.compositeObj_y_le_convex hF hs hγ hmin (Nat.succ_pos k)).trans_eq ?_
  have hsq : nesterovWeight (k + 1) * (nesterovWeight (k + 1) - 1) = nesterovWeight k ^ 2 := by
    calc nesterovWeight (k + 1) * (nesterovWeight (k + 1) - 1)
        = nesterovWeight (k + 1) ^ 2 - nesterovWeight (k + 1) := by ring
      _ = nesterovWeight k ^ 2 := nesterovWeight_sq_sub k
  rw [mul_assoc (2 * γ * s) (nesterovWeight (k + 1)) (nesterovWeight (k + 1) - 1), hsq]

/-- In the convex setting (`μ = 0`) with `s ∈ Ioc 0 (1 / L)`, `γ ∈ Ioc 0 (2 - s * L)`, and
nonempty solution set, every weak cluster point `yBar` of `(y_k)` globally minimizes
`erealCompositeObj f g`. -/
theorem isMinOn_of_weak_mapClusterPt_y {f : H → ℝ} {grad_f : H → H} {g : H → EReal}
    {L s γ : ℝ} {x y z : ℕ → H} (hF : IsCompositeObjective f grad_f g L 0)
    (hs : s ∈ Ioc 0 (1 / L)) (hγ : γ ∈ Ioc 0 (2 - s * L))
    (h : IsMAPMSeq f grad_f g s γ x y z)
    (hex : ∃ xStar : H, IsMinOn (erealCompositeObj f g) univ xStar) {yBar : H}
    (hyBar : MapClusterPt (toWeakSpace ℝ H yBar) atTop (fun k ↦ toWeakSpace ℝ H (y k))) :
    IsMinOn (erealCompositeObj f g) univ yBar := by
  obtain ⟨xStar, hmin⟩ := hex
  have hxStar : g xStar ≠ ⊤ := ne_top_of_isMinOn_erealCompositeObj hF.isProper hmin
  set FStar : ℝ := compositeObj f g xStar
  have hrate_zero : Tendsto (fun k : ℕ ↦ ‖x 0 - xStar‖ ^ 2 / (2 * γ * s * nesterovWeight k ^ 2))
      atTop (𝓝 0) := by
    have hden_top : Tendsto (fun k : ℕ ↦ 2 * γ * s * nesterovWeight k ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_nesterovWeight_atTop
        |>.const_mul_atTop (mul_pos (mul_pos zero_lt_two hγ.1) hs.1)
    simpa [div_eq_mul_inv] using
      tendsto_const_nhds.mul hden_top.inv_tendsto_atTop
  have hle_eps : ∀ ε : ℝ, 0 < ε →
      erealCompositeObj f g yBar ≤ ((FStar + ε : ℝ) : EReal) := by
    intro ε hε
    set S : Set (WeakSpace ℝ H) :=
      {w | erealCompositeObj f g ((toWeakSpace ℝ H).symm w) ≤ ((FStar + ε : ℝ) : EReal)}
    have hS_closed : IsClosed S :=
      (lowerSemicontinuous_iff_isClosed_preimage.1 hF.lowerSemicontinuous_weak_erealCompositeObj)
        ((FStar + ε : ℝ) : EReal)
    obtain ⟨K, hK⟩ := (hrate_zero.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
    have hev : ∀ᶠ n : ℕ in atTop, toWeakSpace ℝ H (y n) ∈ S := by
      filter_upwards [eventually_ge_atTop (K + 1)] with n hn
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
      have hk : K ≤ k := by omega
      have hbound : compositeObj f g (y (k + 1)) ≤ FStar + ε := by
        linarith [h.compositeObj_y_succ_sub_le_convex hF hs hγ hmin k, hK k hk]
      change erealCompositeObj f g ((toWeakSpace ℝ H).symm (toWeakSpace ℝ H (y (k + 1)))) ≤
        ((FStar + ε : ℝ) : EReal)
      rw [LinearEquiv.symm_apply_apply,
        erealCompositeObj_eq_coe_compositeObj (hF.isProper.ne_bot _) (h.y_succ_ne_top hF hs.1 k)]
      exact EReal.coe_le_coe_iff.2 hbound
    have hmem : toWeakSpace ℝ H yBar ∈ S := hS_closed.mem_of_mapClusterPt hyBar hev
    simpa only [S, mem_ofPred_eq, LinearEquiv.symm_apply_apply] using hmem
  have hyBar_ne_top : erealCompositeObj f g yBar ≠ ⊤ := by
    intro htop
    have h1 := hle_eps 1 zero_lt_one
    rw [htop, top_le_iff] at h1
    exact EReal.coe_ne_top _ h1
  have hyBar_le_xStar : erealCompositeObj f g yBar ≤ erealCompositeObj f g xStar := by
    rw [← EReal.coe_toReal hyBar_ne_top (hF.isProper_erealCompositeObj.ne_bot yBar),
      erealCompositeObj_eq_coe_compositeObj (hF.isProper.ne_bot xStar) hxStar,
      EReal.coe_le_coe_iff]
    by_contra! hgt
    set ε : ℝ := ((erealCompositeObj f g yBar).toReal - FStar) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have h1 := hle_eps ε hε
    rw [← EReal.coe_toReal hyBar_ne_top (hF.isProper_erealCompositeObj.ne_bot yBar),
      EReal.coe_le_coe_iff] at h1
    dsimp only [ε] at h1
    linarith
  intro w hw
  exact hyBar_le_xStar.trans (hmin hw)

/-- In the convex setting (`μ = 0`) with `s ∈ Ioc 0 (1 / L)`, `γ ∈ Ioc 0 (2 - s * L)`, and
nonempty solution set, every weak subsequential limit point `yBar` of `(y_k)` globally minimizes
`erealCompositeObj f g`. -/
theorem isMinOn_of_tendsto_subseq_toWeakSpace_y {f : H → ℝ} {grad_f : H → H} {g : H → EReal}
    {L s γ : ℝ} {x y z : ℕ → H} (hF : IsCompositeObjective f grad_f g L 0)
    (hs : s ∈ Ioc 0 (1 / L)) (hγ : γ ∈ Ioc 0 (2 - s * L))
    (h : IsMAPMSeq f grad_f g s γ x y z)
    (hex : ∃ xStar : H, IsMinOn (erealCompositeObj f g) univ xStar) {yBar : H} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ H (y (φ n))) atTop (𝓝 (toWeakSpace ℝ H yBar))) :
    IsMinOn (erealCompositeObj f g) univ yBar :=
  h.isMinOn_of_weak_mapClusterPt_y hF hs hγ hex
    (MapClusterPt.of_comp hφ.tendsto_atTop hlim.mapClusterPt)

/-- In the convex setting (`μ = 0`) with `s ∈ Ioc 0 (1 / L)`, `γ ∈ Ioc 0 (2 - s * L)`, and global
minimizer `xStar`, `M-APM` achieves
`F(y_k) - F(xStar) ≤ ‖x_0 - xStar‖ ^ 2 / (2 * γ * s * t_k * (t_k - 1))` for every `k ≥ 1`, and
every weak subsequential limit point of `(y_k)` minimizes `erealCompositeObj f g`. -/
theorem convex_rate_and_weak_subseq_min {f : H → ℝ} {grad_f : H → H} {g : H → EReal}
    {L s γ : ℝ} {x y z : ℕ → H} (hF : IsCompositeObjective f grad_f g L 0)
    (hs : s ∈ Ioc 0 (1 / L)) (hγ : γ ∈ Ioc 0 (2 - s * L))
    (h : IsMAPMSeq f grad_f g s γ x y z) {xStar : H}
    (hmin : IsMinOn (erealCompositeObj f g) univ xStar) :
    (∀ k : ℕ, 1 ≤ k →
      compositeObj f g (y k) - compositeObj f g xStar ≤
        ‖x 0 - xStar‖ ^ 2 / (2 * γ * s * nesterovWeight k * (nesterovWeight k - 1))) ∧
      (∀ yBar : H, ∀ φ : ℕ → ℕ, StrictMono φ →
        Tendsto (fun n ↦ toWeakSpace ℝ H (y (φ n))) atTop (𝓝 (toWeakSpace ℝ H yBar)) →
        IsMinOn (erealCompositeObj f g) univ yBar) :=
  ⟨fun _ hk ↦ h.compositeObj_y_le_convex hF hs hγ hmin hk,
    fun _ _ hφ hlim ↦ h.isMinOn_of_tendsto_subseq_toWeakSpace_y hF hs hγ ⟨xStar, hmin⟩ hφ hlim⟩

end IsMAPMSeq

/-- Specialization of `IsMAPMSeq.convex_rate_and_weak_subseq_min` to the canonical `M-APM`
trajectory `(mapmX, mapmY, mapmZ)` starting from `(x₀, y₀)`. -/
theorem mapmY_convex_rate_and_weak_subseq_min {f : H → ℝ} {grad_f : H → H} {g : H → EReal}
    {L s γ : ℝ} (hF : IsCompositeObjective f grad_f g L 0) (hs : s ∈ Ioc 0 (1 / L))
    (hγ : γ ∈ Ioc 0 (2 - s * L)) (x₀ y₀ : H) {xStar : H}
    (hmin : IsMinOn (erealCompositeObj f g) univ xStar) :
    (∀ k : ℕ, 1 ≤ k →
      compositeObj f g (mapmY f grad_f g s γ x₀ y₀ k) - compositeObj f g xStar ≤
        ‖x₀ - xStar‖ ^ 2 / (2 * γ * s * nesterovWeight k * (nesterovWeight k - 1))) ∧
      (∀ yBar : H, ∀ φ : ℕ → ℕ, StrictMono φ →
        Tendsto (fun n ↦ toWeakSpace ℝ H (mapmY f grad_f g s γ x₀ y₀ (φ n))) atTop
          (𝓝 (toWeakSpace ℝ H yBar)) →
        IsMinOn (erealCompositeObj f g) univ yBar) :=
  by simpa only [mapmX_zero] using
    (isMAPMSeq_mapm f grad_f g s γ x₀ y₀).convex_rate_and_weak_subseq_min hF hs hγ hmin

end ConvexObjectiveRate

/-! ### Norm boundedness of `M-APM` iterates -/

section BoundedIterates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

namespace IsMAPMSeq

/-- In the convex setting (`μ = 0`) with `s ∈ Ioc 0 (1 / L)`, `γ ∈ Ioc 0 (2 - s * L)`, and
nonempty solution set, all three iterate sequences `(x_k)`, `(y_k)`, and `(z_k)` of `M-APM` have
norm-bounded ranges. -/
theorem isBounded_range {f : H → ℝ} {grad_f : H → H} {g : H → EReal} {L s γ : ℝ}
    {x y z : ℕ → H} (hF : IsCompositeObjective f grad_f g L 0) (hs : s ∈ Ioc 0 (1 / L))
    (hγ : γ ∈ Ioc 0 (2 - s * L)) (h : IsMAPMSeq f grad_f g s γ x y z)
    (hex : ∃ xStar : H, IsMinOn (erealCompositeObj f g) univ xStar) :
    IsBounded (Set.range x) ∧ IsBounded (Set.range y) ∧ IsBounded (Set.range z) := by
  obtain ⟨xStar, hmin⟩ := hex
  set E0 : ℝ := mapmEnergy f g s γ x y xStar 0
  have hE0_nonneg : 0 ≤ E0 := h.mapmEnergy_nonneg hF hs.1 hγ.1.le hmin 0
  have hxi_bound : ∀ k : ℕ, ‖mapmXi x y k - xStar‖ ≤ Real.sqrt (2 * E0) := by
    intro k
    have hEk_le : mapmEnergy f g s γ x y xStar k ≤ E0 :=
      h.antitone_energy_of_isMinOn hF hs hγ hmin (Nat.zero_le k)
    have hterm_nonneg : 0 ≤ γ * s * nesterovWeight k * (nesterovWeight k - 1) *
        (compositeObj f g (y k) - compositeObj f g xStar) := by
      cases k with
      | zero => rw [nesterovWeight_zero, sub_self, mul_zero, zero_mul]
      | succ m =>
        have hsub := sub_nonneg.2 (compositeObj_le_of_isMinOn_erealCompositeObj hF.isProper hmin
          (h.y_succ_ne_top hF hs.1 m))
        have htm := sub_nonneg.2 (one_le_nesterovWeight (m + 1))
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hγ.1.le hs.1.le)
          (nesterovWeight_pos (m + 1)).le) htm) hsub
    have hsq : ‖mapmXi x y k - xStar‖ ^ 2 ≤ 2 * E0 := by
      rw [mapmEnergy_def] at hEk_le
      linarith
    exact (Real.le_sqrt (norm_nonneg _) (mul_nonneg zero_le_two hE0_nonneg)).2 hsq
  set M : ℝ := Real.sqrt (2 * E0) + ‖xStar‖
  have hxi_norm : ∀ k : ℕ, ‖mapmXi x y k‖ ≤ M := fun k ↦ by
    calc ‖mapmXi x y k‖ = ‖(mapmXi x y k - xStar) + xStar‖ := by rw [sub_add_cancel]
      _ ≤ ‖mapmXi x y k - xStar‖ + ‖xStar‖ := norm_add_le _ _
      _ ≤ M := add_le_add (hxi_bound k) le_rfl
  have h1m_nonneg (k : ℕ) : 0 ≤ 1 - 1 / nesterovWeight k :=
    sub_nonneg.2 (div_le_one_of_le₀ (one_le_nesterovWeight k) (nesterovWeight_pos k).le)
  have hinv_nonneg (k : ℕ) : 0 ≤ 1 / nesterovWeight k :=
    div_nonneg zero_le_one (nesterovWeight_pos k).le
  have havg_max : ∀ {k : ℕ} {A B C' : ℝ}, A ≤ C' → B ≤ C' →
      (1 - 1 / nesterovWeight k) * A + (1 / nesterovWeight k) * B ≤ C' := by
    intro k A B C' hA hB
    calc (1 - 1 / nesterovWeight k) * A + (1 / nesterovWeight k) * B
        ≤ (1 - 1 / nesterovWeight k) * C' + (1 / nesterovWeight k) * C' :=
          add_le_add (mul_le_mul_of_nonneg_left hA (h1m_nonneg k))
            (mul_le_mul_of_nonneg_left hB (hinv_nonneg k))
      _ = C' := by ring
  have hx_comb : ∀ k : ℕ,
      x k = (1 - 1 / nesterovWeight k) • y k + (1 / nesterovWeight k) • mapmXi x y k := by
    intro k
    have hcoef1 : 1 / nesterovWeight k * (nesterovWeight k - 1) = 1 - 1 / nesterovWeight k := by
      rw [mul_sub, mul_one, one_div_mul_cancel (nesterovWeight_pos k).ne']
    rw [mapmXi_def, smul_add, smul_smul, hcoef1, sub_smul, one_smul, sub_smul, one_smul, smul_sub]
    abel
  have hx_step : ∀ k : ℕ,
      ‖x k‖ ≤ (1 - 1 / nesterovWeight k) * ‖y k‖ + (1 / nesterovWeight k) * M := fun k ↦ by
    calc ‖x k‖ ≤ ‖(1 - 1 / nesterovWeight k) • y k‖ +
            ‖(1 / nesterovWeight k) • mapmXi x y k‖ := by
          rw [hx_comb k]; exact norm_add_le _ _
      _ = (1 - 1 / nesterovWeight k) * ‖y k‖ + (1 / nesterovWeight k) * ‖mapmXi x y k‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (h1m_nonneg k),
            Real.norm_of_nonneg (hinv_nonneg k)]
      _ ≤ (1 - 1 / nesterovWeight k) * ‖y k‖ + (1 / nesterovWeight k) * M :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (hxi_norm k) (hinv_nonneg k))
  set C : ℝ := (1 + 2 / γ) * M
  have hz_step : ∀ k : ℕ, ‖z k‖ ≤ max ‖y k‖ C := by
    intro k
    have hγtk_nonneg : 0 ≤ 1 / (γ * nesterovWeight k) :=
      div_nonneg zero_le_one (mul_pos hγ.1 (nesterovWeight_pos k)).le
    have hz_eq :
        z k = x k + (1 / (γ * nesterovWeight k)) • (mapmXi x y (k + 1) - mapmXi x y k) := by
      rw [h.mapmXi_succ_sub_eq_smul_sub hs.1 k, smul_smul,
        one_div_mul_cancel (mul_pos hγ.1 (nesterovWeight_pos k)).ne', one_smul]
      abel
    have halg_C :
        ((1 - 1 / nesterovWeight k) * ‖y k‖ + (1 / nesterovWeight k) * M) +
            (1 / (γ * nesterovWeight k)) * (M + M) =
          (1 - 1 / nesterovWeight k) * ‖y k‖ + (1 / nesterovWeight k) * C := by
      dsimp only [C]; simp only [div_eq_mul_inv, mul_inv_rev]; ring
    calc ‖z k‖
        ≤ ‖x k‖ +
            ‖(1 / (γ * nesterovWeight k)) • (mapmXi x y (k + 1) - mapmXi x y k)‖ := by
          rw [hz_eq]; exact norm_add_le _ _
      _ = ‖x k‖ + (1 / (γ * nesterovWeight k)) * ‖mapmXi x y (k + 1) - mapmXi x y k‖ := by
          rw [norm_smul, Real.norm_of_nonneg hγtk_nonneg]
      _ ≤ ‖x k‖ + (1 / (γ * nesterovWeight k)) * (‖mapmXi x y (k + 1)‖ + ‖mapmXi x y k‖) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hγtk_nonneg)
      _ ≤ ((1 - 1 / nesterovWeight k) * ‖y k‖ + (1 / nesterovWeight k) * M) +
            (1 / (γ * nesterovWeight k)) * (M + M) :=
          add_le_add (hx_step k)
            (mul_le_mul_of_nonneg_left (add_le_add (hxi_norm (k + 1)) (hxi_norm k)) hγtk_nonneg)
      _ = (1 - 1 / nesterovWeight k) * ‖y k‖ + (1 / nesterovWeight k) * C := halg_C
      _ ≤ max ‖y k‖ C := havg_max (le_max_left ‖y k‖ C) (le_max_right ‖y k‖ C)
  set By : ℝ := max ‖y 0‖ C
  have hy_norm : ∀ k : ℕ, ‖y k‖ ≤ By := by
    intro k
    induction k with
    | zero => exact le_max_left ‖y 0‖ C
    | succ k ih =>
      rw [h.y_succ_eq k]
      rcases mapmNextY_eq_or f g (z k) (y k) with heq | heq
      · rw [heq]; exact (hz_step k).trans (max_le ih (le_max_right ‖y 0‖ C))
      · rw [heq]; exact ih
  have hz_norm : ∀ k : ℕ, ‖z k‖ ≤ By := fun k ↦
    (hz_step k).trans (max_le (hy_norm k) (le_max_right ‖y 0‖ C))
  have hx_norm : ∀ k : ℕ, ‖x k‖ ≤ max By M := fun k ↦
    (hx_step k).trans (havg_max ((hy_norm k).trans (le_max_left By M)) (le_max_right By M))
  exact ⟨isBounded_iff_forall_norm_le.2 ⟨max By M, by rintro _ ⟨k, rfl⟩; exact hx_norm k⟩,
    isBounded_iff_forall_norm_le.2 ⟨By, by rintro _ ⟨k, rfl⟩; exact hy_norm k⟩,
    isBounded_iff_forall_norm_le.2 ⟨By, by rintro _ ⟨k, rfl⟩; exact hz_norm k⟩⟩

end IsMAPMSeq

/-- Specialization of `IsMAPMSeq.isBounded_range` to the canonical `M-APM` trajectory
`(mapmX, mapmY, mapmZ)` starting from `(x₀, y₀)`. -/
theorem mapm_isBounded_range {f : H → ℝ} {grad_f : H → H} {g : H → EReal} {L s γ : ℝ}
    (hF : IsCompositeObjective f grad_f g L 0) (hs : s ∈ Ioc 0 (1 / L))
    (hγ : γ ∈ Ioc 0 (2 - s * L)) (x₀ y₀ : H)
    (hex : ∃ xStar : H, IsMinOn (erealCompositeObj f g) univ xStar) :
    IsBounded (Set.range (mapmX f grad_f g s γ x₀ y₀)) ∧
      IsBounded (Set.range (mapmY f grad_f g s γ x₀ y₀)) ∧
      IsBounded (Set.range (mapmZ f grad_f g s γ x₀ y₀)) :=
  (isMAPMSeq_mapm f grad_f g s γ x₀ y₀).isBounded_range hF hs hγ hex

end BoundedIterates

/-! ### Discrete first-order asymptotic recurrence lemma -/

section AsymptoticRecurrenceLemma

/-- If `ζ : ℕ → ℝ` is strictly positive with `∑_{k < n} (1 / ζ k) → +∞` and
`u (k + 1) + ζ k * (u (k + 1) - u k) → c`, then `u k → c` as `k → ∞`. -/
theorem tendsto_of_tendsto_add_mul_sub {u ζ : ℕ → ℝ} {c : ℝ}
    (hζ : ∀ k : ℕ, 0 < ζ k)
    (hdiv : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, 1 / ζ k) atTop atTop)
    (hlim : Tendsto (fun k ↦ u (k + 1) + ζ k * (u (k + 1) - u k)) atTop (𝓝 c)) :
    Tendsto u atTop (𝓝 c) := by
  let P : ℕ → ℝ := fun n ↦ ∏ k ∈ Finset.range n, (1 + 1 / ζ k)
  have hP_one : ∀ n : ℕ, 1 ≤ P n := by
    intro n
    induction n with
    | zero => simp [P]
    | succ k ih =>
      dsimp only [P] at ih ⊢
      rw [Finset.prod_range_succ]
      have hpos : 0 ≤ 1 / ζ k := div_nonneg zero_le_one (hζ k).le
      nlinarith
  have hP_pos : ∀ n : ℕ, 0 < P n := fun n ↦ zero_lt_one.trans_le (hP_one n)
  have hP_diff : ∀ k : ℕ, P (k + 1) - P k = P k / ζ k := fun k ↦ by
    dsimp only [P]
    rw [Finset.prod_range_succ]
    ring
  have hP_mono : StrictMono P := strictMono_nat_of_lt_succ fun k ↦ by
    have hpos : 0 < P k / ζ k := div_pos (hP_pos k) (hζ k)
    linarith [hP_diff k]
  have hP_lower : ∀ n : ℕ, 1 + ∑ k ∈ Finset.range n, 1 / ζ k ≤ P n := by
    intro n
    induction n with
    | zero => simp [P]
    | succ k ih =>
      dsimp only [P] at ih ⊢
      rw [Finset.sum_range_succ, Finset.prod_range_succ]
      have h1 : 1 ≤ ∏ i ∈ Finset.range k, (1 + 1 / ζ i) := hP_one k
      have h2 : 0 ≤ 1 / ζ k := div_nonneg zero_le_one (hζ k).le
      nlinarith
  have hP_top : Tendsto P atTop atTop :=
    tendsto_atTop_mono hP_lower (tendsto_const_nhds.add_atTop hdiv)
  have hquot : Tendsto
      (fun k ↦ (P (k + 1) - P k)⁻¹ • (P (k + 1) * u (k + 1) - P k * u k)) atTop (𝓝 c) := by
    refine hlim.congr fun k ↦ ?_
    have hPk_ne : P k ≠ 0 := (hP_pos k).ne'
    have hζk_ne : ζ k ≠ 0 := (hζ k).ne'
    have hstep : P (k + 1) = P k * (1 + 1 / ζ k) := Finset.prod_range_succ _ k
    rw [hP_diff k, hstep, smul_eq_mul]
    field_simp [hPk_ne, hζk_ne]
    ring
  have hsc := tendsto_stolz_cesaro_atTop (a := fun n ↦ P n * u n) hP_mono hP_top hquot
  refine hsc.congr fun n ↦ ?_
  rw [smul_eq_mul, inv_mul_cancel_left₀ (hP_pos n).ne']

/-- Formulation of `tendsto_of_tendsto_add_mul_sub` under non-summability `¬ Summable (1 / ζ ·)`. -/
theorem tendsto_of_tendsto_add_mul_sub_of_not_summable {u ζ : ℕ → ℝ} {c : ℝ}
    (hζ : ∀ k : ℕ, 0 < ζ k)
    (hdiv : ¬ Summable fun k ↦ 1 / ζ k)
    (hlim : Tendsto (fun k ↦ u (k + 1) + ζ k * (u (k + 1) - u k)) atTop (𝓝 c)) :
    Tendsto u atTop (𝓝 c) :=
  tendsto_of_tendsto_add_mul_sub hζ
    ((not_summable_iff_tendsto_nat_atTop_of_nonneg fun k ↦ div_nonneg zero_le_one (hζ k).le).1
      hdiv)
    hlim

end AsymptoticRecurrenceLemma

/-! ### Optimality of subsequential limit points for `s ∈ (0, 1 / L]` and `γ ∈ (0, 2 - s * L)` -/

section SubseqLimitOptimality

private lemma tendsto_toWeakSpace_of_tendsto_norm_sub {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {u v : ℕ → H}
    (huv : Tendsto (fun k ↦ ‖u k - v k‖) atTop (𝓝 0)) {w : H} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ H (u (φ n))) atTop (𝓝 (toWeakSpace ℝ H w))) :
    Tendsto (fun n ↦ toWeakSpace ℝ H (v (φ n))) atTop (𝓝 (toWeakSpace ℝ H w)) := by
  have hsub : Tendsto (fun n ↦ u (φ n) - v (φ n)) atTop (𝓝 0) :=
    (tendsto_zero_iff_norm_tendsto_zero.2 huv).comp hφ.tendsto_atTop
  have hweak_sub : Tendsto (fun n ↦ toWeakSpace ℝ H (u (φ n)) - toWeakSpace ℝ H (v (φ n)))
      atTop (𝓝 0) := by
    have hc := ((toWeakSpaceCLM ℝ H).continuous.tendsto 0).comp hsub
    rw [map_zero] at hc
    exact hc.congr fun n ↦ by simp [map_sub]
  have hdiff := hu.sub hweak_sub
  rw [sub_zero] at hdiff
  exact hdiff.congr fun n ↦ sub_sub_cancel _ _

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

namespace IsMAPMSeq

/-- In the convex setting (`μ = 0`) with `s ∈ Ioc 0 (1 / L)`, `γ ∈ Ioo 0 (2 - s * L)`, and
nonempty solution set, `∑_k t_k^2 * ‖s • G_s(x_k)‖^2` is summable. -/
theorem summable_nesterovWeight_sq_mul_norm_gradMapping_sq {f : H → ℝ} {grad_f : H → H}
    {g : H → EReal} {L s γ : ℝ} {x y z : ℕ → H} (hF : IsCompositeObjective f grad_f g L 0)
    (hs : s ∈ Ioc 0 (1 / L)) (hγ : γ ∈ Ioo 0 (2 - s * L))
    (h : IsMAPMSeq f grad_f g s γ x y z)
    (hex : ∃ xStar : H, IsMinOn (erealCompositeObj f g) univ xStar) :
    Summable fun k : ℕ ↦
      nesterovWeight k ^ 2 * ‖s • gradMapping grad_f g (Real.toNNReal s) (x k)‖ ^ 2 := by
  obtain ⟨xStar, hmin⟩ := hex
  set c : ℝ := γ * (2 - γ - s * L) / 2
  have hc_pos : 0 < c := div_pos (mul_pos hγ.1 (by linarith [hγ.2])) zero_lt_two
  set term : ℕ → ℝ := fun k ↦
    nesterovWeight k ^ 2 * ‖s • gradMapping grad_f g (Real.toNNReal s) (x k)‖ ^ 2
  have hstep : ∀ k : ℕ,
      c * term k ≤ mapmEnergy f g s γ x y xStar k - mapmEnergy f g s γ x y xStar (k + 1) := by
    intro k
    have hdiff := h.energy_succ_sub_le_of_isMinOn hF hs.1 hγ.1.le hmin k
    have halg : c * term k =
        -(-(γ * nesterovWeight k ^ 2 * (2 - γ - s * L) / 2) *
            ‖s • gradMapping grad_f g (Real.toNNReal s) (x k)‖ ^ 2 -
          (0 * γ * s * nesterovWeight k * (nesterovWeight k - 1) / 2) * ‖x k - y k‖ ^ 2 -
          (0 * γ * s * nesterovWeight k / 2) * ‖x k - xStar‖ ^ 2) := by
      dsimp only [c, term]; ring
    linarith
  refine summable_of_sum_range_le (fun k ↦ by dsimp only [term]; positivity)
    (c := mapmEnergy f g s γ x y xStar 0 / c) fun n ↦ ?_
  rw [le_div_iff₀ hc_pos, mul_comm]
  calc c * ∑ k ∈ Finset.range n, term k
      = ∑ k ∈ Finset.range n, c * term k := Finset.mul_sum _ _ _
    _ ≤ ∑ k ∈ Finset.range n,
          (mapmEnergy f g s γ x y xStar k - mapmEnergy f g s γ x y xStar (k + 1)) :=
        Finset.sum_le_sum fun k _ ↦ hstep k
    _ = mapmEnergy f g s γ x y xStar 0 - mapmEnergy f g s γ x y xStar n :=
        Finset.sum_range_sub' (mapmEnergy f g s γ x y xStar) n
    _ ≤ mapmEnergy f g s γ x y xStar 0 :=
        sub_le_self _ (h.mapmEnergy_nonneg hF hs.1 hγ.1.le hmin n)

/-- In the convex setting (`μ = 0`) with `s ∈ Ioc 0 (1 / L)`, `γ ∈ Ioo 0 (2 - s * L)`, and
nonempty solution set, `‖(s * t_k) • G_s(x_k)‖ → 0` as `k → ∞`. -/
theorem tendsto_norm_smul_nesterovWeight_gradMapping {f : H → ℝ} {grad_f : H → H}
    {g : H → EReal} {L s γ : ℝ} {x y z : ℕ → H} (hF : IsCompositeObjective f grad_f g L 0)
    (hs : s ∈ Ioc 0 (1 / L)) (hγ : γ ∈ Ioo 0 (2 - s * L))
    (h : IsMAPMSeq f grad_f g s γ x y z)
    (hex : ∃ xStar : H, IsMinOn (erealCompositeObj f g) univ xStar) :
    Tendsto (fun k : ℕ ↦
      ‖(s * nesterovWeight k) • gradMapping grad_f g (Real.toNNReal s) (x k)‖)
      atTop (𝓝 0) := by
  have hsq_zero :=
    (h.summable_nesterovWeight_sq_mul_norm_gradMapping_sq hF hs hγ hex).tendsto_atTop_zero
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun k ↦ ?_
  have htk_nonneg : 0 ≤ nesterovWeight k := (nesterovWeight_pos k).le
  have heq :
      ‖(s * nesterovWeight k) • gradMapping grad_f g (Real.toNNReal s) (x k)‖ ^ 2 =
        nesterovWeight k ^ 2 * ‖s • gradMapping grad_f g (Real.toNNReal s) (x k)‖ ^ 2 := by
    rw [mul_comm s (nesterovWeight k), mul_smul, norm_smul (nesterovWeight k),
      Real.norm_of_nonneg htk_nonneg, mul_pow]
  change Real.sqrt (nesterovWeight k ^ 2 *
    ‖s • gradMapping grad_f g (Real.toNNReal s) (x k)‖ ^ 2) = _
  rw [← heq, Real.sqrt_sq (norm_nonneg _)]

/-- In the convex setting (`μ = 0`) with `s ∈ Ioc 0 (1 / L)`, `γ ∈ Ioo 0 (2 - s * L)`, and
nonempty solution set, `‖t_k • (x_k - z_k)‖ → 0` as `k → ∞`. -/
theorem tendsto_norm_nesterovWeight_smul_sub_x_z {f : H → ℝ} {grad_f : H → H}
    {g : H → EReal} {L s γ : ℝ} {x y z : ℕ → H} (hF : IsCompositeObjective f grad_f g L 0)
    (hs : s ∈ Ioc 0 (1 / L)) (hγ : γ ∈ Ioo 0 (2 - s * L))
    (h : IsMAPMSeq f grad_f g s γ x y z)
    (hex : ∃ xStar : H, IsMinOn (erealCompositeObj f g) univ xStar) :
    Tendsto (fun k : ℕ ↦ ‖nesterovWeight k • (x k - z k)‖) atTop (𝓝 0) := by
  refine (h.tendsto_norm_smul_nesterovWeight_gradMapping hF hs hγ hex).congr fun k ↦ ?_
  have hsub : x k - z k = s • gradMapping grad_f g (Real.toNNReal s) (x k) := by
    rw [h.z_eq_sub_smul_gradMapping hs.1 k]
    abel
  rw [hsub, smul_smul, mul_comm (nesterovWeight k) s]

/-- In the convex setting (`μ = 0`) with `s ∈ Ioc 0 (1 / L)`, `γ ∈ Ioo 0 (2 - s * L)`, and
nonempty solution set, `‖x_k - z_k‖ → 0` as `k → ∞`. -/
theorem tendsto_norm_sub_x_z {f : H → ℝ} {grad_f : H → H}
    {g : H → EReal} {L s γ : ℝ} {x y z : ℕ → H} (hF : IsCompositeObjective f grad_f g L 0)
    (hs : s ∈ Ioc 0 (1 / L)) (hγ : γ ∈ Ioo 0 (2 - s * L))
    (h : IsMAPMSeq f grad_f g s γ x y z)
    (hex : ∃ xStar : H, IsMinOn (erealCompositeObj f g) univ xStar) :
    Tendsto (fun k : ℕ ↦ ‖x k - z k‖) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (h.tendsto_norm_nesterovWeight_smul_sub_x_z hF hs hγ hex)
  have htk_ge : 1 ≤ nesterovWeight k := one_le_nesterovWeight k
  rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans htk_ge)]
  exact le_mul_of_one_le_left (norm_nonneg _) htk_ge

/-- In the convex setting (`μ = 0`) with `s ∈ Ioc 0 (1 / L)`, `γ ∈ Ioo 0 (2 - s * L)`, and
nonempty solution set, `‖x_k - y_k‖ → 0` as `k → ∞`. -/
theorem tendsto_norm_sub_x_y {f : H → ℝ} {grad_f : H → H}
    {g : H → EReal} {L s γ : ℝ} {x y z : ℕ → H} (hF : IsCompositeObjective f grad_f g L 0)
    (hs : s ∈ Ioc 0 (1 / L)) (hγ : γ ∈ Ioo 0 (2 - s * L))
    (h : IsMAPMSeq f grad_f g s γ x y z)
    (hex : ∃ xStar : H, IsMinOn (erealCompositeObj f g) univ xStar) :
    Tendsto (fun k : ℕ ↦ ‖x k - y k‖) atTop (𝓝 0) := by
  set u : ℕ → H := fun k ↦ x k - (1 - 1 / nesterovWeight k) • y k
  have htu_eq : ∀ k : ℕ, nesterovWeight k • u k = mapmXi x y k := fun k ↦ by
    dsimp only [u]
    rw [smul_sub, smul_smul, mul_sub, mul_one, mul_one_div_cancel (nesterovWeight_pos k).ne',
      mapmXi_def, sub_smul, one_smul, sub_smul, one_smul, smul_sub]
    abel
  have htu_diff_zero :
      Tendsto (fun k : ℕ ↦ ‖nesterovWeight (k + 1) • u (k + 1) - nesterovWeight k • u k‖)
        atTop (𝓝 0) := by
    have hmul : Tendsto (fun k : ℕ ↦
        γ * ‖(s * nesterovWeight k) • gradMapping grad_f g (Real.toNNReal s) (x k)‖)
        atTop (𝓝 0) := by
      have h0 := (h.tendsto_norm_smul_nesterovWeight_gradMapping hF hs hγ hex).const_mul γ
      rwa [mul_zero] at h0
    refine hmul.congr fun k ↦ Eq.symm ?_
    rw [htu_eq (k + 1), htu_eq k, h.mapmXi_succ_sub hs.1 k, neg_smul, norm_neg,
      show γ * s * nesterovWeight k = γ * (s * nesterovWeight k) from mul_assoc γ s _,
      mul_smul, norm_smul, Real.norm_of_nonneg hγ.1.le]
  have hnorm_diff_zero :
      Tendsto (fun k : ℕ ↦ nesterovWeight (k + 1) * ‖u (k + 1)‖ - nesterovWeight k * ‖u k‖)
        atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k ↦ ?_) htu_diff_zero
    rw [Real.norm_eq_abs,
      ← show ‖nesterovWeight (k + 1) • u (k + 1)‖ = nesterovWeight (k + 1) * ‖u (k + 1)‖ by
        rw [norm_smul, Real.norm_of_nonneg (nesterovWeight_pos (k + 1)).le],
      ← show ‖nesterovWeight k • u k‖ = nesterovWeight k * ‖u k‖ by
        rw [norm_smul, Real.norm_of_nonneg (nesterovWeight_pos k).le]]
    exact abs_norm_sub_norm_le _ _
  set d : ℕ → ℝ := fun k ↦ nesterovWeight (k + 1) - nesterovWeight k
  set ζ : ℕ → ℝ := fun k ↦ nesterovWeight k / d k
  have hd_pos : ∀ k : ℕ, 0 < d k := fun k ↦
    (by norm_num : (0 : ℝ) < 1 / 2).trans (half_lt_nesterovWeight_succ_sub k)
  have hζ_pos : ∀ k : ℕ, 0 < ζ k := fun k ↦ div_pos (nesterovWeight_pos k) (hd_pos k)
  have hrec_zero : Tendsto (fun k : ℕ ↦ ‖u (k + 1)‖ + ζ k * (‖u (k + 1)‖ - ‖u k‖))
      atTop (𝓝 0) := by
    have h2 : Tendsto
        (fun k : ℕ ↦ 2 * |nesterovWeight (k + 1) * ‖u (k + 1)‖ - nesterovWeight k * ‖u k‖|)
        atTop (𝓝 0) := by
      simpa using hnorm_diff_zero.abs.const_mul 2
    refine squeeze_zero_norm (fun k ↦ ?_) h2
    have hdk_ne : d k ≠ 0 := (hd_pos k).ne'
    have hinv_le : (d k)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (hd_pos k) zero_lt_two]
      simpa only [one_div] using (half_lt_nesterovWeight_succ_sub k).le
    have hid : ‖u (k + 1)‖ + ζ k * (‖u (k + 1)‖ - ‖u k‖) =
        (d k)⁻¹ * (nesterovWeight (k + 1) * ‖u (k + 1)‖ - nesterovWeight k * ‖u k‖) := by
      dsimp only [ζ]; rw [inv_eq_one_div]; field_simp [hdk_ne]; dsimp only [d]; ring
    rw [Real.norm_eq_abs, hid, abs_mul, abs_of_pos (inv_pos.2 (hd_pos k))]
    exact mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)
  have hdiv : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, 1 / ζ k) atTop atTop := by
    have hterm_ge : ∀ k : ℕ, (1 / 2 : ℝ) * (1 / ((k : ℝ) + 1)) ≤ 1 / ζ k := fun k ↦ by
      have htk_pos : 0 < nesterovWeight k := nesterovWeight_pos k
      rw [one_div_div (nesterovWeight k) (d k)]
      calc (1 / 2 : ℝ) * (1 / ((k : ℝ) + 1)) = (1 / 2 : ℝ) / ((k : ℝ) + 1) := by ring
        _ ≤ (1 / 2 : ℝ) / nesterovWeight k :=
            div_le_div_of_nonneg_left (by positivity) htk_pos (nesterovWeight_le_add_one k)
        _ ≤ d k / nesterovWeight k :=
            div_le_div_of_nonneg_right (half_lt_nesterovWeight_succ_sub k).le htk_pos.le
    have hsum_ge : ∀ n : ℕ,
        (1 / 2 : ℝ) * (∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1))) ≤
          ∑ k ∈ Finset.range n, 1 / ζ k := fun n ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hterm_ge k
    exact tendsto_atTop_mono hsum_ge
      (Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop (by positivity))
  have hu_zero : Tendsto (fun k : ℕ ↦ ‖u k‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_add_mul_sub hζ_pos hdiv hrec_zero
  obtain ⟨_, hy_bdd, _⟩ := h.isBounded_range hF hs ⟨hγ.1, hγ.2.le⟩ hex
  obtain ⟨Cy, hCy⟩ := isBounded_iff_forall_norm_le.1 hy_bdd
  have hrhs_zero : Tendsto (fun k : ℕ ↦ ‖u k‖ + Cy / nesterovWeight k) atTop (𝓝 0) := by
    have hCy_div : Tendsto (fun k : ℕ ↦ Cy / nesterovWeight k) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        tendsto_const_nhds.mul tendsto_nesterovWeight_atTop.inv_tendsto_atTop
    have hadd := hu_zero.add hCy_div
    rwa [add_zero] at hadd
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hrhs_zero
  have htk_pos : 0 < nesterovWeight k := nesterovWeight_pos k
  have hinv_nonneg : 0 ≤ 1 / nesterovWeight k := div_nonneg zero_le_one htk_pos.le
  have hxy : x k - y k = u k - (1 / nesterovWeight k) • y k := by
    dsimp only [u]
    rw [sub_smul, one_smul]
    abel
  calc ‖x k - y k‖
      ≤ ‖u k‖ + ‖(1 / nesterovWeight k) • y k‖ := by rw [hxy]; exact norm_sub_le _ _
    _ = ‖u k‖ + (1 / nesterovWeight k) * ‖y k‖ := by
        rw [norm_smul, Real.norm_of_nonneg hinv_nonneg]
    _ ≤ ‖u k‖ + (1 / nesterovWeight k) * Cy :=
        add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (hCy (y k) (mem_range_self k)) hinv_nonneg)
    _ = ‖u k‖ + Cy / nesterovWeight k := by ring

/-- In the convex setting (`μ = 0`) with `s ∈ Ioc 0 (1 / L)`, `γ ∈ Ioo 0 (2 - s * L)`, and
nonempty solution set, `‖z_k - y_k‖ → 0` as `k → ∞`. -/
theorem tendsto_norm_sub_z_y {f : H → ℝ} {grad_f : H → H}
    {g : H → EReal} {L s γ : ℝ} {x y z : ℕ → H} (hF : IsCompositeObjective f grad_f g L 0)
    (hs : s ∈ Ioc 0 (1 / L)) (hγ : γ ∈ Ioo 0 (2 - s * L))
    (h : IsMAPMSeq f grad_f g s γ x y z)
    (hex : ∃ xStar : H, IsMinOn (erealCompositeObj f g) univ xStar) :
    Tendsto (fun k : ℕ ↦ ‖z k - y k‖) atTop (𝓝 0) := by
  have hsum : Tendsto (fun k : ℕ ↦ ‖x k - z k‖ + ‖x k - y k‖) atTop (𝓝 0) := by
    have hadd := (h.tendsto_norm_sub_x_z hF hs hγ hex).add (h.tendsto_norm_sub_x_y hF hs hγ hex)
    rwa [add_zero] at hadd
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum
  calc ‖z k - y k‖ = ‖-(x k - z k) + (x k - y k)‖ := by congr 1; abel
    _ ≤ ‖-(x k - z k)‖ + ‖x k - y k‖ := norm_add_le _ _
    _ = ‖x k - z k‖ + ‖x k - y k‖ := by rw [norm_neg]

/-- In the convex setting (`μ = 0`) with `s ∈ Ioc 0 (1 / L)`, `γ ∈ Ioo 0 (2 - s * L)`, and
nonempty solution set, each of the `M-APM` sequences `(x_k)`, `(y_k)`, and `(z_k)` admits at
least one weak subsequential limit point, and every weak subsequential limit point of `(x_k)`,
`(y_k)`, or `(z_k)` globally minimizes `erealCompositeObj f g`. -/
theorem weak_subseq_limits_mem_argmin {f : H → ℝ} {grad_f : H → H}
    {g : H → EReal} {L s γ : ℝ} {x y z : ℕ → H} (hF : IsCompositeObjective f grad_f g L 0)
    (hs : s ∈ Ioc 0 (1 / L)) (hγ : γ ∈ Ioo 0 (2 - s * L))
    (h : IsMAPMSeq f grad_f g s γ x y z)
    (hex : ∃ xStar : H, IsMinOn (erealCompositeObj f g) univ xStar) :
    (∃ w : H, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (x (φ n))) atTop (𝓝 (toWeakSpace ℝ H w))) ∧
    (∃ w : H, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (y (φ n))) atTop (𝓝 (toWeakSpace ℝ H w))) ∧
    (∃ w : H, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (z (φ n))) atTop (𝓝 (toWeakSpace ℝ H w))) ∧
    (∀ w : H, ∀ φ : ℕ → ℕ, StrictMono φ →
      Tendsto (fun n ↦ toWeakSpace ℝ H (x (φ n))) atTop (𝓝 (toWeakSpace ℝ H w)) →
      IsMinOn (erealCompositeObj f g) univ w) ∧
    (∀ w : H, ∀ φ : ℕ → ℕ, StrictMono φ →
      Tendsto (fun n ↦ toWeakSpace ℝ H (y (φ n))) atTop (𝓝 (toWeakSpace ℝ H w)) →
      IsMinOn (erealCompositeObj f g) univ w) ∧
    (∀ w : H, ∀ φ : ℕ → ℕ, StrictMono φ →
      Tendsto (fun n ↦ toWeakSpace ℝ H (z (φ n))) atTop (𝓝 (toWeakSpace ℝ H w)) →
      IsMinOn (erealCompositeObj f g) univ w) := by
  have hγ_ioc : γ ∈ Ioc 0 (2 - s * L) := ⟨hγ.1, hγ.2.le⟩
  obtain ⟨hbdd_x, hbdd_y, hbdd_z⟩ := h.isBounded_range hF hs hγ_ioc hex
  have hy_min : ∀ w : H, ∀ φ : ℕ → ℕ, StrictMono φ →
      Tendsto (fun n ↦ toWeakSpace ℝ H (y (φ n))) atTop (𝓝 (toWeakSpace ℝ H w)) →
      IsMinOn (erealCompositeObj f g) univ w :=
    fun _ _ hφ hlim ↦ h.isMinOn_of_tendsto_subseq_toWeakSpace_y hF hs hγ_ioc hex hφ hlim
  have hxy := h.tendsto_norm_sub_x_y hF hs hγ hex
  have hzy := h.tendsto_norm_sub_z_y hF hs hγ hex
  exact ⟨exists_tendsto_subseq_toWeakSpace_of_isBounded_range hbdd_x,
    exists_tendsto_subseq_toWeakSpace_of_isBounded_range hbdd_y,
    exists_tendsto_subseq_toWeakSpace_of_isBounded_range hbdd_z,
    fun w φ hφ hx_lim ↦ hy_min w φ hφ (tendsto_toWeakSpace_of_tendsto_norm_sub hxy hφ hx_lim),
    hy_min,
    fun w φ hφ hz_lim ↦ hy_min w φ hφ (tendsto_toWeakSpace_of_tendsto_norm_sub hzy hφ hz_lim)⟩

/-- In the convex setting (`μ = 0`) with `s ∈ Ioc 0 (1 / L)`, `γ ∈ Ioo 0 (2 - s * L)`, and
nonempty solution set, every norm subsequential limit point of `(x_k)`, `(y_k)`, or `(z_k)`
globally minimizes `erealCompositeObj f g`. -/
theorem norm_subseq_limits_mem_argmin {f : H → ℝ} {grad_f : H → H}
    {g : H → EReal} {L s γ : ℝ} {x y z : ℕ → H} (hF : IsCompositeObjective f grad_f g L 0)
    (hs : s ∈ Ioc 0 (1 / L)) (hγ : γ ∈ Ioo 0 (2 - s * L))
    (h : IsMAPMSeq f grad_f g s γ x y z)
    (hex : ∃ xStar : H, IsMinOn (erealCompositeObj f g) univ xStar) :
    (∀ w : H, ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (fun n ↦ x (φ n)) atTop (𝓝 w) →
      IsMinOn (erealCompositeObj f g) univ w) ∧
    (∀ w : H, ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (fun n ↦ y (φ n)) atTop (𝓝 w) →
      IsMinOn (erealCompositeObj f g) univ w) ∧
    (∀ w : H, ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (fun n ↦ z (φ n)) atTop (𝓝 w) →
      IsMinOn (erealCompositeObj f g) univ w) := by
  obtain ⟨_, _, _, hx_min, hy_min, hz_min⟩ := h.weak_subseq_limits_mem_argmin hF hs hγ hex
  have to_weak {u : ℕ → H} {w : H} (hu : Tendsto u atTop (𝓝 w)) :
      Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H w)) :=
    ((toWeakSpaceCLM ℝ H).continuous.tendsto w).comp hu
  exact ⟨fun w φ hφ hlim ↦ hx_min w φ hφ (to_weak hlim),
    fun w φ hφ hlim ↦ hy_min w φ hφ (to_weak hlim),
    fun w φ hφ hlim ↦ hz_min w φ hφ (to_weak hlim)⟩

end IsMAPMSeq

/-- Specialization of `IsMAPMSeq.weak_subseq_limits_mem_argmin` to the canonical `M-APM`
trajectory `(mapmX, mapmY, mapmZ)` starting from `(x₀, y₀)`. -/
theorem mapm_weak_subseq_limits_mem_argmin {f : H → ℝ} {grad_f : H → H}
    {g : H → EReal} {L s γ : ℝ} (hF : IsCompositeObjective f grad_f g L 0)
    (hs : s ∈ Ioc 0 (1 / L)) (hγ : γ ∈ Ioo 0 (2 - s * L)) (x₀ y₀ : H)
    (hex : ∃ xStar : H, IsMinOn (erealCompositeObj f g) univ xStar) :
    (∃ w : H, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (mapmX f grad_f g s γ x₀ y₀ (φ n))) atTop
        (𝓝 (toWeakSpace ℝ H w))) ∧
    (∃ w : H, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (mapmY f grad_f g s γ x₀ y₀ (φ n))) atTop
        (𝓝 (toWeakSpace ℝ H w))) ∧
    (∃ w : H, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (mapmZ f grad_f g s γ x₀ y₀ (φ n))) atTop
        (𝓝 (toWeakSpace ℝ H w))) ∧
    (∀ w : H, ∀ φ : ℕ → ℕ, StrictMono φ →
      Tendsto (fun n ↦ toWeakSpace ℝ H (mapmX f grad_f g s γ x₀ y₀ (φ n))) atTop
        (𝓝 (toWeakSpace ℝ H w)) →
      IsMinOn (erealCompositeObj f g) univ w) ∧
    (∀ w : H, ∀ φ : ℕ → ℕ, StrictMono φ →
      Tendsto (fun n ↦ toWeakSpace ℝ H (mapmY f grad_f g s γ x₀ y₀ (φ n))) atTop
        (𝓝 (toWeakSpace ℝ H w)) →
      IsMinOn (erealCompositeObj f g) univ w) ∧
    (∀ w : H, ∀ φ : ℕ → ℕ, StrictMono φ →
      Tendsto (fun n ↦ toWeakSpace ℝ H (mapmZ f grad_f g s γ x₀ y₀ (φ n))) atTop
        (𝓝 (toWeakSpace ℝ H w)) →
      IsMinOn (erealCompositeObj f g) univ w) :=
  (isMAPMSeq_mapm f grad_f g s γ x₀ y₀).weak_subseq_limits_mem_argmin hF hs hγ hex

/-- Specialization of `IsMAPMSeq.norm_subseq_limits_mem_argmin` to the canonical `M-APM`
trajectory `(mapmX, mapmY, mapmZ)` starting from `(x₀, y₀)`. -/
theorem mapm_norm_subseq_limits_mem_argmin {f : H → ℝ} {grad_f : H → H}
    {g : H → EReal} {L s γ : ℝ} (hF : IsCompositeObjective f grad_f g L 0)
    (hs : s ∈ Ioc 0 (1 / L)) (hγ : γ ∈ Ioo 0 (2 - s * L)) (x₀ y₀ : H)
    (hex : ∃ xStar : H, IsMinOn (erealCompositeObj f g) univ xStar) :
    (∀ w : H, ∀ φ : ℕ → ℕ, StrictMono φ →
      Tendsto (fun n ↦ mapmX f grad_f g s γ x₀ y₀ (φ n)) atTop (𝓝 w) →
      IsMinOn (erealCompositeObj f g) univ w) ∧
    (∀ w : H, ∀ φ : ℕ → ℕ, StrictMono φ →
      Tendsto (fun n ↦ mapmY f grad_f g s γ x₀ y₀ (φ n)) atTop (𝓝 w) →
      IsMinOn (erealCompositeObj f g) univ w) ∧
    (∀ w : H, ∀ φ : ℕ → ℕ, StrictMono φ →
      Tendsto (fun n ↦ mapmZ f grad_f g s γ x₀ y₀ (φ n)) atTop (𝓝 w) →
      IsMinOn (erealCompositeObj f g) univ w) :=
  (isMAPMSeq_mapm f grad_f g s γ x₀ y₀).norm_subseq_limits_mem_argmin hF hs hγ hex

end SubseqLimitOptimality

end Papers.arxiv_2507_00939

end
