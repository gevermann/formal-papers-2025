module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armando W. Gutiérrez, Olavi Nevanlinna,
   "Metric functionals and weak convergence", arXiv:2506.04154 (v1),
   https://arxiv.org/abs/2506.04154, DOI: https://doi.org/10.4171/zaa/1828. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.FullRotundity
public import PaperLib.Analysis.NormedSpace.Rainwater
public import PaperLib.Geometry.Horofunction.Normed
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2506_04154.Defs
public import Papers.arxiv_2506_04154.MetricFunctionals
public import Papers.arxiv_2506_04154.SequenceExamples

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Main Theorems on $d$-Weak Convergence in Normed and $W$-Convex Spaces

Formalization of the main theorems, examples, and counterexamples from Section 1 and Section 4 of
Armando W. Gutiérrez and Olavi Nevanlinna, *Metric functionals and weak convergence*
(`dWeakConvergence.tex`, `arXiv:2506.04154v1`), proved under
standard Lean axioms.

## Main declarations

Inside `namespace Papers.arxiv_2506_04154`:
- **Uniqueness of $d$-weak limits in normed spaces**:
  `eq_of_dWeakTendsto`, `subsingleton_dWeakLimits`.
- **Equivalence of $d$-weak and weak convergence on bounded sequences & weak lower bound**:
  `dWeakTendsto_iff_tendsto_toWeakSpace`, `dist_le_liminf_of_tendsto_toWeakSpace`,
  `not_tendsto_toWeakSpace_lpOne_single`.
- **Boundedness of $d$-weakly convergent sequences vs. $C([0, 1], \mathbb{R})$ counterexample**:
  `isBounded_of_dWeakTendsto_lpOne`,
  `tendsto_toWeakSpace_of_dWeakTendsto_of_strictConvexSpace_dual`,
  `isBounded_of_dWeakTendsto_of_strictConvexSpace_dual`,
  `spikeSeq`, `norm_spikeSeq`, `not_isBounded_range_spikeSeq`,
  `dWeakTendsto_spikeSeq_zero`, `exists_unbounded_dWeakTendsto_continuousMap_Icc`.
- **Linear combinations of $d$-weakly and strongly convergent sequences**:
  `dWeakTendsto_add_smul`.
- **Subspace example $\{0, e_1, 2 e_2, \dots\} \subset \ell_1$**:
  `introSubspace`, `introSubspaceSeq`,
  `closure_range_metricInternalMap_introSubspace_eq_range`,
  `not_isBounded_range_introSubspace`, `dWeakLimits_introSubspace_eq_univ`,
  `dWeakLimits_introSubspace_succ_eq_univ`.
- **$W$-convexity and closedness of $d$-weak limit sets**:
  `isTakahashiConvexSet_dWeakLimits`, `isClosed_dWeakLimits`,
  `exists_isTakahashiConvexSet_and_isClosed_dWeakLimits`.

## Source correspondence

In `dWeakConvergence.tex` (`arXiv:2506.04154v1`):
- Theorem 1.2 (`\label{thm:unique}`, lines 114--118; proof lines 897--916):
  `eq_of_dWeakTendsto`, `subsingleton_dWeakLimits`.
- Theorem 1.3 (`\label{thm:dWeakANDstWeak}`, lines 124--129; proof lines 918--957):
  `dWeakTendsto_iff_tendsto_toWeakSpace`.
- Theorem 1.4 (`\label{thm:UnbNoWeak}`, lines 134--138; proof lines 959--983) and Conjecture 1.5
  (lines 140--142):
  - True $\ell_1$ case: `isBounded_of_dWeakTendsto_lpOne`.
  - True strictly-convex-dual case:
    `tendsto_toWeakSpace_of_dWeakTendsto_of_strictConvexSpace_dual`,
    `isBounded_of_dWeakTendsto_of_strictConvexSpace_dual`.
  - Counterexample on $C([0, 1], \mathbb{R})$ refuting the $C[0, 1]$ clause and Conjecture 1.5:
    `spikeSeq`, `not_isBounded_range_spikeSeq`, `dWeakTendsto_spikeSeq_zero`,
    `exists_unbounded_dWeakTendsto_continuousMap_Icc`.
- Theorem 1.6 (`\label{thm:dWeakOfLinComb}`, lines 148--158; proof lines 1018--1037):
  `dWeakTendsto_add_smul`.
- Section 1 inline metric-subspace example (lines 165--169):
  `introSubspace`, `introSubspaceSeq`,
  `closure_range_metricInternalMap_introSubspace_eq_range`,
  `not_isBounded_range_introSubspace`, `dWeakLimits_introSubspace_eq_univ`,
  `dWeakLimits_introSubspace_succ_eq_univ`.
- Theorem 1.7 (`\label{thm:dWeakInWconvex}`, lines 177--180; proof lines 1039--1065):
  `isTakahashiConvexSet_dWeakLimits`, `isClosed_dWeakLimits`,
  `exists_isTakahashiConvexSet_and_isClosed_dWeakLimits`.
- Remark 3.4 (lines 619--623): `dist_le_liminf_of_tendsto_toWeakSpace`.
- Section 3 conclusion (weak non-convergence of $e_n$ in $\ell_1$, lines 890--893):
  `not_tendsto_toWeakSpace_lpOne_single`.

## Formalization Notes

In Theorem 1.4 (`\label{thm:UnbNoWeak}`, lines 134--138; proof lines 962--975), the claim that no
unbounded sequence in $C[0, 1]$ converges $d$-weakly relies on the assertion (lines 965--970)
that every unbounded sequence $(f_n)$ in $C[0, 1]$ admits a single point $\tau \in [0, 1]$ and a
subsequence with $|f_{n_i}(\tau)| \to \infty$. This fails for moving tent spikes `spikeSeq`
supported on $[1 / (n + 2), 1 / (n + 1)]$ of height $n$: `spikeSeq` is unbounded in
$C([0, 1], \mathbb{R})$ (`not_isBounded_range_spikeSeq`) yet converges $d$-weakly to $0$
(`dWeakTendsto_spikeSeq_zero`). Consequently, `exists_unbounded_dWeakTendsto_continuousMap_Icc`
also resolves Conjecture 1.5 (lines 140--142) in the negative. The $\ell_1$ and
strictly-convex-dual clauses of Theorem 1.4 hold as stated.
-/

public section

open Bornology Filter Function Metric Set Topology
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2506_04154

/-! ### Internal basepoint and dual-extreme-point helpers -/

section Helpers

private lemma dWeakTendsto_iff_dWeakTendstoAt {X : Type*} [PseudoMetricSpace X] (o : X)
    {x : ℕ → X} {z : X} :
    DWeakTendsto x z ↔ DWeakTendstoAt o x z := by
  refine ⟨fun h ↦ dWeakTendsto_iff.mp h o, fun ho ↦ dWeakTendsto_iff.mpr fun o' ↦ ?_⟩
  rw [dWeakTendstoAt_iff]
  intro h hh
  let Ψ : (X → ℝ) → (X → ℝ) := fun f y ↦ f y - f o
  have hΨ_cont : Continuous Ψ :=
    continuous_pi fun y ↦ (continuous_apply y).sub (continuous_apply o)
  have hΨ_sub : Ψ '' Set.range (Metric.metricInternalMap o') ⊆
      Set.range (Metric.metricInternalMap o) := by
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    refine ⟨w, funext fun y ↦ ?_⟩
    simp only [Ψ, Metric.metricInternalMap_apply]
    ring
  have hΨ_mem : Ψ h ∈ closure (Set.range (Metric.metricInternalMap o)) :=
    closure_mono hΨ_sub (image_closure_subset_closure_image hΨ_cont ⟨h, hh, rfl⟩)
  have hlim := dWeakTendstoAt_iff.mp ho (Ψ h) hΨ_mem
  rw [Filter.le_liminf_iff]
  intro b hb
  obtain ⟨r, hbr, hrz⟩ : ∃ r : ℝ, b ≤ (r : EReal) ∧ r < h z := by
    induction b using EReal.rec with
    | bot => exact ⟨h z - 1, bot_le, by linarith⟩
    | coe b₀ => exact ⟨b₀, le_rfl, EReal.coe_lt_coe_iff.mp hb⟩
    | top => exact (not_top_lt hb).elim
  have hlt : ((r - h o : ℝ) : EReal) < Filter.liminf (fun n ↦ (Ψ h (x n) : EReal)) atTop :=
    (EReal.coe_lt_coe_iff.mpr (by dsimp [Ψ]; linarith)).trans_le hlim
  filter_upwards [Filter.eventually_lt_of_lt_liminf hlt] with n hn
  have hn' : r - h o < h (x n) - h o := EReal.coe_lt_coe_iff.mp hn
  exact hbr.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))

private lemma tendsto_of_ereal_le_liminf_and_neg {u : ℕ → ℝ} {c : ℝ}
    (h1 : (c : EReal) ≤ Filter.liminf (fun n ↦ (u n : EReal)) Filter.atTop)
    (h2 : ((-c : ℝ) : EReal) ≤ Filter.liminf (fun n ↦ ((-u n : ℝ) : EReal)) Filter.atTop) :
    Tendsto u Filter.atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hlt1 : ((c - δ : ℝ) : EReal) < Filter.liminf (fun n ↦ (u n : EReal)) Filter.atTop :=
    (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le h1
  have hev1 : ∀ᶠ n in Filter.atTop, c - δ < u n := by
    filter_upwards [Filter.eventually_lt_of_lt_liminf hlt1] with n hn
    exact EReal.coe_lt_coe_iff.mp hn
  have hlt2 : ((-c - δ : ℝ) : EReal) <
      Filter.liminf (fun n ↦ ((-u n : ℝ) : EReal)) Filter.atTop :=
    (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le h2
  have hev2 : ∀ᶠ n in Filter.atTop, u n < c + δ := by
    filter_upwards [Filter.eventually_lt_of_lt_liminf hlt2] with n hn
    have hn' := EReal.coe_lt_coe_iff.mp hn
    linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev1.and hev2)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(hN n hn).1], by linarith [(hN n hn).2]⟩

private lemma neg_mem_extremePoints_closedBall {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {g : StrongDual ℝ E}
    (hg : g ∈ Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℝ E) 1)) :
    -g ∈ Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℝ E) 1) := by
  refine mem_extremePoints_iff_left.mpr ⟨by simpa using hg.1, fun y₁ hy₁ y₂ hy₂ hseg ↦ ?_⟩
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
  have hseg' : g ∈ openSegment ℝ (-y₁) (-y₂) :=
    ⟨a, b, ha, hb, hab, by rw [smul_neg, smul_neg, ← neg_add, hcomb, neg_neg]⟩
  have heq : -y₁ = g :=
    (mem_extremePoints_iff_left.mp hg).2 (-y₁) (by simpa using hy₁) (-y₂) (by simpa using hy₂)
      hseg'
  exact neg_inj.mp (by simpa using heq)

private lemma tendsto_eval_of_dWeakTendsto_of_mem_extremePoints {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {x : ℕ → E} {z : E}
    (hx : DWeakTendsto x z) {g : StrongDual ℝ E}
    (hg : g ∈ Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℝ E) 1)) :
    Tendsto (fun n ↦ g (x n)) atTop (𝓝 (g z)) := by
  have hg_mem := NormedSpace.extremePoints_dual_closedBall_subset_metricCompactification hg
  have hng_mem := NormedSpace.extremePoints_dual_closedBall_subset_metricCompactification
    (neg_mem_extremePoints_closedBall hg)
  have h1 := dWeakTendstoAt_iff.mp (dWeakTendsto_iff.mp hx 0) _ hg_mem
  have h2 := dWeakTendstoAt_iff.mp (dWeakTendsto_iff.mp hx 0) _ hng_mem
  exact tendsto_of_ereal_le_liminf_and_neg h1 h2

end Helpers

/-! ### Uniqueness of $d$-weak limits in normed spaces -/

section Uniqueness

/-- In a real normed space, $d$-weak limits of sequences are unique. -/
theorem eq_of_dWeakTendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℕ → E} {u v : E} (hu : DWeakTendsto x u) (hv : DWeakTendsto x v) :
    u = v := by
  have hext_eq : ∀ g ∈ Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℝ E) 1),
      g u = g v := fun g hg ↦
    tendsto_nhds_unique
      (tendsto_eval_of_dWeakTendsto_of_mem_extremePoints hu hg)
      (tendsto_eval_of_dWeakTendsto_of_mem_extremePoints hv hg)
  let K : Set (WeakDual ℝ E) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1
  have hK_comp : IsCompact K := WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) 1
  have hK_conv : Convex ℝ K :=
    (convex_closedBall (0 : StrongDual ℝ E) 1).linear_preimage WeakDual.toStrongDual.toLinearMap
  let Z : Set (WeakDual ℝ E) := {φ : WeakDual ℝ E | φ u = φ v}
  have hZ_closed : IsClosed Z :=
    isClosed_eq (WeakDual.eval_continuous u) (WeakDual.eval_continuous v)
  have hZ_conv : Convex ℝ Z := fun φ₁ h₁ φ₂ h₂ a b _ _ _ ↦ by
    change a * φ₁ u + b * φ₂ u = a * φ₁ v + b * φ₂ v
    rw [h₁, h₂]
  have hK_ext_sub : K.extremePoints ℝ ⊆ Z := by
    intro φ hφ
    have himg : WeakDual.toStrongDual '' K.extremePoints ℝ =
        Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℝ E) 1) := by
      rw [image_extremePoints]
      congr 1
      exact WeakDual.toStrongDual.toEquiv.image_preimage _
    have hstrong : WeakDual.toStrongDual φ ∈
        Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℝ E) 1) := by
      rw [← himg]
      exact ⟨φ, hφ, rfl⟩
    exact hext_eq (WeakDual.toStrongDual φ) hstrong
  have hK_sub : K ⊆ Z := by
    rw [← closure_convexHull_extremePoints hK_comp hK_conv]
    exact closure_minimal (convexHull_min hK_ext_sub hZ_conv) hZ_closed
  have hforall_dual : ∀ f : StrongDual ℝ E, f u = f v := fun f ↦ by
    by_cases hf0 : ‖f‖ = 0
    · rw [norm_eq_zero.mp hf0]
      simp
    · have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf0)
      have hf_mem : StrongDual.toWeakDual (‖f‖⁻¹ • f) ∈ K := by
        simp only [K, Set.mem_preimage, StrongDual.toStrongDual_toWeakDual,
          mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hf_pos.le),
          inv_mul_cancel₀ hf0, le_rfl]
      have hscaled : (‖f‖⁻¹ • f) u = (‖f‖⁻¹ • f) v := hK_sub hf_mem
      simpa only [smul_apply, smul_eq_mul,
        mul_eq_mul_left_iff, inv_eq_zero, hf0, or_false] using hscaled
  by_contra huv
  have hnorm_ne : ‖u - v‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr huv)
  obtain ⟨f, -, hf_uv⟩ := exists_dual_vector ℝ (u - v) hnorm_ne
  rw [map_sub, hforall_dual f, sub_self] at hf_uv
  exact hnorm_ne hf_uv.symm

/-- The set `dWeakLimits x` of $d$-weak limits of any sequence in a real normed space contains at
most one element. -/
theorem subsingleton_dWeakLimits {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℕ → E) : (dWeakLimits x).Subsingleton :=
  fun _ hu _ hv ↦ eq_of_dWeakTendsto (mem_dWeakLimits_iff.mp hu) (mem_dWeakLimits_iff.mp hv)

end Uniqueness

/-! ### Equivalence of $d$-weak and standard weak convergence for bounded sequences -/

section BoundedWeakEquivalence

/-- For any bounded sequence `(x n)` in a real normed space `E` and any `z : E`, `(x n)` converges
$d$-weakly to `z` if and only if `(x n)` converges weakly to `z`. -/
theorem dWeakTendsto_iff_tendsto_toWeakSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℕ → E} (hx : Bornology.IsBounded (Set.range x)) {z : E} :
    DWeakTendsto x z ↔
      Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E z)) := by
  refine ⟨fun hd ↦ NormedSpace.tendsto_toWeakSpace_of_forall_mem_extremePoints_real hx
      fun a ha ↦ tendsto_eval_of_dWeakTendsto_of_mem_extremePoints hd ha, fun hw ↦ ?_⟩
  rw [dWeakTendsto_iff_dWeakTendstoAt (0 : E)]
  by_contra hnot
  rw [dWeakTendstoAt_iff] at hnot
  push Not at hnot
  obtain ⟨h, hh, hlt⟩ := hnot
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hx
  have hlim_ge : ((-R : ℝ) : EReal) ≤ Filter.liminf (fun n ↦ (h (x n) : EReal)) atTop := by
    rw [Filter.le_liminf_iff]
    intro b hb
    refine Eventually.of_forall fun n ↦ ?_
    have hxn_le : |h (x n)| ≤ R := by
      calc |h (x n)| ≤ dist (x n) 0 :=
            Metric.abs_le_of_mem_closure_range_metricInternalMap hh (x n)
        _ = ‖x n‖ := dist_zero_right (x n)
        _ ≤ R := hR (x n) (mem_range_self n)
    exact hb.trans_le (EReal.coe_le_coe_iff.mpr (by linarith [(abs_le.mp hxn_le).1]))
  have hlim_bot : Filter.liminf (fun n ↦ (h (x n) : EReal)) atTop ≠ ⊥ := fun hbot ↦ by
    rw [hbot] at hlim_ge
    exact (not_le_of_gt (EReal.bot_lt_coe (-R))) hlim_ge
  have hlim_top : Filter.liminf (fun n ↦ (h (x n) : EReal)) atTop ≠ ⊤ :=
    (hlt.trans (EReal.coe_lt_top (h z))).ne
  let L : ℝ := (Filter.liminf (fun n ↦ (h (x n) : EReal)) atTop).toReal
  have hL_coe : (L : EReal) = Filter.liminf (fun n ↦ (h (x n) : EReal)) atTop :=
    EReal.coe_toReal hlim_top hlim_bot
  have hA_lt : L < h z := EReal.coe_lt_coe_iff.mp (hL_coe.trans_lt hlt)
  let ε : ℝ := (h z - L) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hlim_lt : Filter.liminf (fun n ↦ (h (x n) : EReal)) atTop < ((L + ε : ℝ) : EReal) := by
    rw [← hL_coe]
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  have hfreq : ∃ᶠ n in atTop, h (x n) ≤ L + ε :=
    (Filter.frequently_lt_of_liminf_lt (h := hlim_lt)).mono fun n hn ↦
      (EReal.coe_lt_coe_iff.mp hn).le
  obtain ⟨φ, hφ_mono, hφ⟩ := Filter.extraction_of_frequently_atTop hfreq
  let Y : Set E := {y : E | h y ≤ L + ε}
  have hconv_h :
      IsTakahashiConvexFun (fun (u v : E) (t : unitInterval) ↦ (1 - (t : ℝ)) • u + (t : ℝ) • v)
        h :=
    isTakahashiConvexFun_of_mem_closure_range_metricInternalMap (isTakahashiConvex_linear E) hh
  have hY_conv : Convex ℝ Y := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    let t : unitInterval := ⟨b, hb, by linarith⟩
    have h1t : 1 - (t : ℝ) = a := by change 1 - b = a; linarith
    have hineq := isTakahashiConvexFun_iff.mp hconv_h y₁ y₂ t
    simp only [t, h1t] at hineq
    simp only [Y, Set.mem_ofPred_eq] at hy₁ hy₂ ⊢
    calc h (a • y₁ + b • y₂) ≤ a * h y₁ + b * h y₂ := hineq
      _ ≤ a * (L + ε) + b * (L + ε) := by gcongr
      _ = (a + b) * (L + ε) := by ring
      _ = L + ε := by rw [hab, one_mul]
  have hY_closed : IsClosed Y :=
    isClosed_le (Metric.lipschitzWith_one_of_mem_closure_range_metricInternalMap hh).continuous
      continuous_const
  have hzY : z ∉ Y := by
    simp only [Y, Set.mem_ofPred_eq, not_le]
    dsimp [ε]
    linarith
  obtain ⟨f, B, hfz, hfY⟩ := geometric_hahn_banach_point_closed hY_conv hY_closed hzY
  have hf_subseq : Tendsto (fun i ↦ f (x (φ i))) atTop (𝓝 (f z)) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw f).comp hφ_mono.tendsto_atTop
  have hB_le : B ≤ f z :=
    ge_of_tendsto hf_subseq (Eventually.of_forall fun i ↦ (hfY (x (φ i)) (hφ i)).le)
  linarith

end BoundedWeakEquivalence

/-! ### Boundedness of $d$-weakly convergent sequences and the $C([0, 1], \mathbb{R})$ spike -/

section UnboundedSequences

/-- Every $d$-weakly convergent sequence in $\ell_1$ is norm-bounded. -/
theorem isBounded_of_dWeakTendsto_lpOne {x : ℕ → lp (fun _ : ℕ ↦ ℝ) 1}
    {z : lp (fun _ : ℕ ↦ ℝ) 1} (hx : DWeakTendsto x z) :
    Bornology.IsBounded (Set.range x) :=
  isBounded_range_of_tendsto x (tendsto_of_dWeakTendsto_lpOne hx)

/-- In a real normed space whose continuous dual is strictly convex, every $d$-weakly convergent
sequence converges in the standard weak topology (without assuming boundedness a priori). -/
theorem tendsto_toWeakSpace_of_dWeakTendsto_of_strictConvexSpace_dual (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ (StrongDual ℝ E)]
    {x : ℕ → E} {z : E} (hx : DWeakTendsto x z) :
    Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E z)) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro f
  by_cases hf0 : ‖f‖ = 0
  · rw [norm_eq_zero.mp hf0]
    simp only [zero_apply]
    exact tendsto_const_nhds
  · have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf0)
    let f₀ : StrongDual ℝ E := ‖f‖⁻¹ • f
    have hf₀_sphere : f₀ ∈ Metric.sphere (0 : StrongDual ℝ E) 1 := by
      rw [mem_sphere_zero_iff_norm]
      dsimp [f₀]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hf_pos.le), inv_mul_cancel₀ hf0]
    have hf₀_ext : f₀ ∈ Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℝ E) 1) :=
      NormedSpace.strictConvexSpace_iff_sphere_subset_extremePoints.mp inferInstance hf₀_sphere
    have hf₀_lim := tendsto_eval_of_dWeakTendsto_of_mem_extremePoints hx hf₀_ext
    have hmul : Tendsto (fun n ↦ ‖f‖ * f₀ (x n)) atTop (𝓝 (f z)) := by
      have hz_eq : ‖f‖ * f₀ z = f z := by
        simp [f₀, smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hf0]
      simpa only [hz_eq] using hf₀_lim.const_mul ‖f‖
    refine hmul.congr fun n ↦ ?_
    simp [f₀, smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hf0]

/-- In a real normed space whose continuous dual is strictly convex, every $d$-weakly convergent
sequence is norm-bounded. -/
theorem isBounded_of_dWeakTendsto_of_strictConvexSpace_dual (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ (StrongDual ℝ E)]
    {x : ℕ → E} {z : E} (hx : DWeakTendsto x z) :
    Bornology.IsBounded (Set.range x) :=
  (tendsto_toWeakSpace_of_dWeakTendsto_of_strictConvexSpace_dual E
    hx).isBounded_range_of_toWeakSpace

/-- Moving tent spike sequence in $C([0, 1], \mathbb{R})$ supported on
$[1 / (n + 2), 1 / (n + 1)]$ with peak height $n$. -/
def spikeSeq (n : ℕ) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun t ↦ (n : ℝ) *
      max 0 (1 - |2 * (((n : ℝ) + 1) * (((n : ℝ) + 2) * t.1 - 1)) - 1|), by
    fun_prop⟩

/-- Definitional unfolding of `spikeSeq`. -/
theorem spikeSeq_def (n : ℕ) :
    spikeSeq n =
      ⟨fun t ↦ (n : ℝ) *
          max 0 (1 - |2 * (((n : ℝ) + 1) * (((n : ℝ) + 2) * t.1 - 1)) - 1|), by
        fun_prop⟩ :=
  (rfl)

/-- Pointwise evaluation of `spikeSeq`. -/
@[simp, grind =]
theorem spikeSeq_apply (n : ℕ) (t : Set.Icc (0 : ℝ) 1) :
    spikeSeq n t =
      (n : ℝ) * max 0 (1 - |2 * (((n : ℝ) + 1) * (((n : ℝ) + 2) * t.1 - 1)) - 1|) :=
  (rfl)

private lemma spikeSeq_eq_zero_of_le (n : ℕ) {t : Set.Icc (0 : ℝ) 1}
    (ht : t.1 ≤ 1 / ((n : ℝ) + 2)) :
    spikeSeq n t = 0 := by
  rw [spikeSeq_apply]
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hn1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have hmul : ((n : ℝ) + 2) * t.1 ≤ 1 := by
    rwa [le_div_iff₀' hn2] at ht
  have hu : ((n : ℝ) + 1) * (((n : ℝ) + 2) * t.1 - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hn1 (by linarith)
  have habs : 1 ≤ |2 * (((n : ℝ) + 1) * (((n : ℝ) + 2) * t.1 - 1)) - 1| := by
    have hneg : 2 * (((n : ℝ) + 1) * (((n : ℝ) + 2) * t.1 - 1)) - 1 ≤ -1 := by linarith
    linarith [neg_le_abs (2 * (((n : ℝ) + 1) * (((n : ℝ) + 2) * t.1 - 1)) - 1)]
  rw [max_eq_left (by linarith), mul_zero]

private lemma spikeSeq_eq_zero_of_ge (n : ℕ) {t : Set.Icc (0 : ℝ) 1}
    (ht : 1 / ((n : ℝ) + 1) ≤ t.1) :
    spikeSeq n t = 0 := by
  rw [spikeSeq_apply]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hmul : 1 ≤ ((n : ℝ) + 1) * t.1 := by
    rwa [div_le_iff₀' hn1] at ht
  have hu : 1 ≤ ((n : ℝ) + 1) * (((n : ℝ) + 2) * t.1 - 1) := by
    have hid : ((n : ℝ) + 1) * (((n : ℝ) + 2) * t.1 - 1) =
        ((n : ℝ) + 2) * (((n : ℝ) + 1) * t.1) - ((n : ℝ) + 1) := by ring
    rw [hid]
    nlinarith
  have habs : 1 ≤ |2 * (((n : ℝ) + 1) * (((n : ℝ) + 2) * t.1 - 1)) - 1| :=
    (by linarith : (1 : ℝ) ≤ 2 * (((n : ℝ) + 1) * (((n : ℝ) + 2) * t.1 - 1)) - 1).trans
      (le_abs_self _)
  rw [max_eq_left (by linarith), mul_zero]

/-- The supremum norm of `spikeSeq n` in $C([0, 1], \mathbb{R})$ equals $n$. -/
theorem norm_spikeSeq (n : ℕ) : ‖spikeSeq n‖ = (n : ℝ) := by
  refine le_antisymm ?_ ?_
  · refine (ContinuousMap.norm_le (spikeSeq n) (Nat.cast_nonneg n)).mpr fun t ↦ ?_
    rw [Real.norm_eq_abs, spikeSeq_apply]
    have h0 : 0 ≤ max (0 : ℝ)
        (1 - |2 * (((n : ℝ) + 1) * (((n : ℝ) + 2) * t.1 - 1)) - 1|) := le_max_left _ _
    have h1 : max (0 : ℝ)
        (1 - |2 * (((n : ℝ) + 1) * (((n : ℝ) + 2) * t.1 - 1)) - 1|) ≤ 1 :=
      max_le zero_le_one (sub_le_self 1 (abs_nonneg _))
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) h0)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg n) h1
  · let tm : ℝ := (2 * (n : ℝ) + 3) / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2))
    have hden : (0 : ℝ) < 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2) := by positivity
    have htm_mem : tm ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_one hden]
      nlinarith
    have heval : spikeSeq n ⟨tm, htm_mem⟩ = (n : ℝ) := by
      rw [spikeSeq_apply]
      have hzero : 2 * (((n : ℝ) + 1) * (((n : ℝ) + 2) * tm - 1)) - 1 = 0 := by
        dsimp [tm]
        have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
        have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
        field_simp [hn1, hn2]
        ring
      rw [hzero, abs_zero, sub_zero, max_eq_right zero_le_one, mul_one]
    simpa only [heval, Real.norm_natCast] using ContinuousMap.norm_coe_le_norm (spikeSeq n)
      ⟨tm, htm_mem⟩

/-- The range of `spikeSeq` is unbounded in $C([0, 1], \mathbb{R})$. -/
theorem not_isBounded_range_spikeSeq : ¬ Bornology.IsBounded (Set.range spikeSeq) := by
  intro hbdd
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
  obtain ⟨n, hn⟩ := exists_nat_gt R
  have hle : (n : ℝ) ≤ R := by
    simpa only [norm_spikeSeq] using hR (spikeSeq n) (mem_range_self n)
  linarith

/-- The unbounded moving spike sequence `spikeSeq` in $C([0, 1], \mathbb{R})$ converges $d$-weakly
to $0$. -/
theorem dWeakTendsto_spikeSeq_zero :
    DWeakTendsto spikeSeq (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) := by
  let K := Set.Icc (0 : ℝ) 1
  let E := C(K, ℝ)
  rw [dWeakTendsto_iff_dWeakTendstoAt (0 : E), dWeakTendstoAt_iff]
  intro h hh
  have hh0 : h (0 : E) = 0 := Metric.apply_base_of_mem_closure_range_metricInternalMap hh
  rw [hh0]
  suffices hev : ∀ᶠ n in atTop, 0 ≤ h (spikeSeq n) by
    rw [Filter.le_liminf_iff]
    intro b hb
    filter_upwards [hev] with n hn
    exact hb.trans_le (EReal.coe_nonneg.mpr hn)
  obtain ⟨l, hl, hlim⟩ := exists_tendsto_metricInternalMap_of_mem_closure hh
  have hex_max (w : E) : ∃ t : K, |w t| = ‖w‖ := by
    have hKne : (Set.univ : Set K).Nonempty := ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, mem_univ _⟩
    obtain ⟨t, -, ht⟩ := isCompact_univ.exists_isMaxOn hKne
      (continuous_norm.comp w.continuous).continuousOn
    refine ⟨t, le_antisymm (ContinuousMap.norm_coe_le_norm w t) ?_⟩
    exact (ContinuousMap.norm_le w (abs_nonneg (w t))).mpr fun s ↦ ht (mem_univ s)
  choose τ hτ using hex_max
  have hmap_ne : (Filter.map τ l).NeBot := Filter.map_neBot
  obtain ⟨t_inf, ht_inf⟩ := exists_clusterPt_of_compactSpace (Filter.map τ l)
  obtain ⟨U, hUl, hU_lim⟩ := mapClusterPt_iff_ultrafilter.mp ht_inf
  have hval_lim : Tendsto (fun w : E ↦ (τ w).1) (↑U) (𝓝 t_inf.1) :=
    continuous_subtype_val.continuousAt.tendsto.comp hU_lim
  have hinternal_nonneg {n : ℕ} {w : E} (hzero : spikeSeq n (τ w) = 0) :
      0 ≤ Metric.metricInternalMap (0 : E) w (spikeSeq n) := by
    have hnorm_ge : ‖w‖ ≤ ‖spikeSeq n - w‖ := by
      calc ‖w‖ = |w (τ w)| := (hτ w).symm
        _ = |spikeSeq n (τ w) - w (τ w)| := by rw [hzero, zero_sub, abs_neg]
        _ = ‖(spikeSeq n - w) (τ w)‖ := rfl
        _ ≤ ‖spikeSeq n - w‖ := ContinuousMap.norm_coe_le_norm (spikeSeq n - w) (τ w)
    simp only [Metric.metricInternalMap_apply, dist_eq_norm, zero_sub, norm_neg]
    linarith
  rcases eq_or_lt_of_le t_inf.2.1 with ht0 | ht_pos
  · refine Eventually.of_forall fun n ↦ ?_
    have ha_pos : t_inf.1 < 1 / ((n : ℝ) + 2) := by
      rw [← ht0]
      positivity
    have hev_w : ∀ᶠ w : E in (↑U : Filter E),
        0 ≤ Metric.metricInternalMap (0 : E) w (spikeSeq n) := by
      filter_upwards [hval_lim.eventually (Iio_mem_nhds ha_pos)] with w hw
      exact hinternal_nonneg (spikeSeq_eq_zero_of_le n hw.le)
    exact ge_of_tendsto ((hlim (spikeSeq n)).mono_left hUl) hev_w
  · obtain ⟨N, hN⟩ := exists_nat_one_div_lt ht_pos
    filter_upwards [eventually_ge_atTop N] with n hn
    have hb_lt : 1 / ((n : ℝ) + 1) < t_inf.1 := by
      refine (one_div_le_one_div_of_le (by positivity) ?_).trans_lt hN
      exact_mod_cast Nat.add_le_add_right hn 1
    have hev_w : ∀ᶠ w : E in (↑U : Filter E),
        0 ≤ Metric.metricInternalMap (0 : E) w (spikeSeq n) := by
      filter_upwards [hval_lim.eventually (Ioi_mem_nhds hb_lt)] with w hw
      exact hinternal_nonneg (spikeSeq_eq_zero_of_ge n hw.le)
    exact ge_of_tendsto ((hlim (spikeSeq n)).mono_left hUl) hev_w

/-- Existence of an unbounded sequence in the real Banach space $C([0, 1], \mathbb{R})$ that
converges $d$-weakly. -/
theorem exists_unbounded_dWeakTendsto_continuousMap_Icc :
    ∃ (x : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ)) (z : C(Set.Icc (0 : ℝ) 1, ℝ)),
      ¬ Bornology.IsBounded (Set.range x) ∧ DWeakTendsto x z :=
  ⟨spikeSeq, 0, not_isBounded_range_spikeSeq, dWeakTendsto_spikeSeq_zero⟩

end UnboundedSequences

/-! ### Linear combinations of $d$-weakly and strongly convergent sequences -/

section LinearCombinations

private lemma liminf_ereal_le_of_tendsto_abs_sub_zero {u₁ u₂ : ℕ → ℝ}
    (hdiff : Tendsto (fun n ↦ |u₂ n - u₁ n|) atTop (𝓝 0)) :
    Filter.liminf (fun n ↦ (u₁ n : EReal)) atTop ≤
      Filter.liminf (fun n ↦ (u₂ n : EReal)) atTop := by
  rw [Filter.le_liminf_iff]
  intro b hb
  obtain ⟨r₁, r₂, hbr₁, hr₁₂, hr₂L⟩ :
      ∃ r₁ r₂ : ℝ, b ≤ (r₁ : EReal) ∧ r₁ < r₂ ∧
        (r₂ : EReal) < Filter.liminf (fun n ↦ (u₁ n : EReal)) atTop := by
    generalize hL : Filter.liminf (fun n ↦ (u₁ n : EReal)) atTop = L at hb ⊢
    induction L using EReal.rec with
    | bot => exact (not_lt_bot hb).elim
    | coe c =>
      induction b using EReal.rec with
      | bot => exact ⟨c - 2, c - 1, bot_le, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      | coe b₀ =>
        have hb₀ : b₀ < c := EReal.coe_lt_coe_iff.mp hb
        exact ⟨b₀, (b₀ + c) / 2, le_rfl, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      | top => exact (not_top_lt hb).elim
    | top =>
      induction b using EReal.rec with
      | bot => exact ⟨0, 1, bot_le, zero_lt_one, EReal.coe_lt_top 1⟩
      | coe b₀ => exact ⟨b₀, b₀ + 1, le_rfl, by linarith, EReal.coe_lt_top (b₀ + 1)⟩
      | top => exact (not_top_lt hb).elim
  have hev_u₁ : ∀ᶠ n in atTop, r₂ < u₁ n :=
    (Filter.eventually_lt_of_lt_liminf hr₂L).mono fun _ hn ↦ EReal.coe_lt_coe_iff.mp hn
  have hev_diff : ∀ᶠ n in atTop, |u₂ n - u₁ n| < r₂ - r₁ := by
    simpa only [Real.dist_eq, sub_zero, abs_abs] using
      hdiff.eventually (Metric.ball_mem_nhds 0 (sub_pos.mpr hr₁₂))
  filter_upwards [hev_u₁, hev_diff] with n hn₁ hn₂
  have hu₂ : r₁ < u₂ n := by linarith [(abs_lt.mp hn₂).1]
  exact hbr₁.trans_lt (EReal.coe_lt_coe_iff.mpr hu₂)

private lemma liminf_ereal_eq_of_tendsto_abs_sub_zero {u₁ u₂ : ℕ → ℝ}
    (hdiff : Tendsto (fun n ↦ |u₂ n - u₁ n|) atTop (𝓝 0)) :
    Filter.liminf (fun n ↦ (u₁ n : EReal)) atTop =
      Filter.liminf (fun n ↦ (u₂ n : EReal)) atTop :=
  le_antisymm (liminf_ereal_le_of_tendsto_abs_sub_zero hdiff)
    (liminf_ereal_le_of_tendsto_abs_sub_zero (by simpa only [abs_sub_comm] using hdiff))

/-- If `(x n)` converges $d$-weakly to `u` and `(y n)` converges in norm to `v` in a real normed
space, then `s • x n + t • y n` converges $d$-weakly to `s • u + t • v` for all `s, t : ℝ`. -/
theorem dWeakTendsto_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : ℕ → E} {u v : E} (s t : ℝ) (hx : DWeakTendsto x u) (hy : Tendsto y atTop (𝓝 v)) :
    DWeakTendsto (fun n ↦ s • x n + t • y n) (s • u + t • v) := by
  rw [dWeakTendsto_iff_dWeakTendstoAt (0 : E), dWeakTendstoAt_iff]
  intro h hh
  obtain ⟨η, hη_mem, hη_eq⟩ := exists_mem_closure_range_metricInternalMap_linear_combo s t v hh
  have hη_lim : (η u : EReal) ≤ Filter.liminf (fun n ↦ (η (x n) : EReal)) atTop :=
    dWeakTendstoAt_iff.mp (dWeakTendsto_iff.mp hx 0) η hη_mem
  have hstep1 : (h (s • u + t • v) : EReal) ≤
      Filter.liminf (fun n ↦ (h (s • x n + t • v) : EReal)) atTop := by
    by_cases hs : s = 0
    · rw [Filter.le_liminf_iff]
      intro b hb
      exact Eventually.of_forall fun n ↦ by simpa [hs] using hb
    · have habs : 0 < |s| := abs_pos.mpr hs
      rw [Filter.le_liminf_iff]
      intro b hb
      obtain ⟨r, hbr, hru⟩ : ∃ r : ℝ, b ≤ (r : EReal) ∧ r < h (s • u + t • v) := by
        induction b using EReal.rec with
        | bot => exact ⟨h (s • u + t • v) - 1, bot_le, by linarith⟩
        | coe b₀ => exact ⟨b₀, le_rfl, EReal.coe_lt_coe_iff.mp hb⟩
        | top => exact (not_top_lt hb).elim
      have hdiv_lt : (r - h (t • v)) / |s| < η u := by
        rw [div_lt_iff₀ habs]
        linarith [hη_eq u]
      have hlt_liminf : (((r - h (t • v)) / |s| : ℝ) : EReal) <
          Filter.liminf (fun n ↦ (η (x n) : EReal)) atTop :=
        (EReal.coe_lt_coe_iff.mpr hdiv_lt).trans_le hη_lim
      filter_upwards [Filter.eventually_lt_of_lt_liminf hlt_liminf] with n hn
      have hn' : (r - h (t • v)) / |s| < η (x n) := EReal.coe_lt_coe_iff.mp hn
      have hr_lt : r < h (s • x n + t • v) := by
        rw [hη_eq (x n)]
        have hmul := (div_lt_iff₀ habs).mp hn'
        linarith
      exact hbr.trans_lt (EReal.coe_lt_coe_iff.mpr hr_lt)
  have hdiff_zero : Tendsto
      (fun n ↦ |h (s • x n + t • y n) - h (s • x n + t • v)|) atTop (𝓝 0) := by
    have hnorm_zero : Tendsto (fun n ↦ ‖t • (y n - v)‖) atTop (𝓝 0) := by
      have hsub : Tendsto (fun n ↦ t • (y n - v)) atTop (𝓝 0) := by
        simpa only [sub_self, smul_zero] using (hy.sub_const v).const_smul t
      simpa only [norm_zero] using hsub.norm
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hnorm_zero
    calc |h (s • x n + t • y n) - h (s • x n + t • v)|
        ≤ dist (s • x n + t • y n) (s • x n + t • v) :=
          abs_sub_le_of_mem_closure_range_metricInternalMap hh _ _
      _ = ‖t • (y n - v)‖ := by
          rw [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub]
  have hstep2 : Filter.liminf (fun n ↦ (h (s • x n + t • v) : EReal)) atTop =
      Filter.liminf (fun n ↦ (h (s • x n + t • y n) : EReal)) atTop :=
    liminf_ereal_eq_of_tendsto_abs_sub_zero hdiff_zero
  exact hstep1.trans_eq hstep2

end LinearCombinations

/-! ### Metric subspace $\{0, e_1, 2 e_2, \dots\} \subset \ell_1$ example -/

section IntroSubspaceExample

/-- The subset $\{0\} \cup \{n e_n \mid n \in \mathbb{N}\}$ of $\ell_1$, equipped with the
induced subspace metric. -/
noncomputable def introSubspace : Set (lp (fun _ : ℕ ↦ ℝ) 1) :=
  insert 0 (Set.range fun n : ℕ ↦ (n : ℝ) • lp.single 1 n (1 : ℝ))

/-- Definitional unfolding of `introSubspace`. -/
theorem introSubspace_def :
    introSubspace = insert 0 (Set.range fun n : ℕ ↦ (n : ℝ) • lp.single 1 n (1 : ℝ)) :=
  (rfl)

/-- Membership characterization for `introSubspace`. -/
@[simp, grind =]
theorem mem_introSubspace_iff {y : lp (fun _ : ℕ ↦ ℝ) 1} :
    y ∈ introSubspace ↔ y = 0 ∨ ∃ n : ℕ, (n : ℝ) • lp.single 1 n (1 : ℝ) = y := by
  simp only [introSubspace_def, Set.mem_insert_iff, Set.mem_range]

/-- The sequence $n \mapsto n e_n$ in `introSubspace`. -/
noncomputable def introSubspaceSeq (n : ℕ) : introSubspace :=
  ⟨(n : ℝ) • lp.single 1 n (1 : ℝ), mem_introSubspace_iff.mpr (Or.inr ⟨n, rfl⟩)⟩

/-- Definitional unfolding of `introSubspaceSeq`. -/
theorem introSubspaceSeq_def (n : ℕ) :
    introSubspaceSeq n =
      ⟨(n : ℝ) • lp.single 1 n (1 : ℝ), mem_introSubspace_iff.mpr (Or.inr ⟨n, rfl⟩)⟩ :=
  (rfl)

/-- Underlying vector in $\ell_1$ of `introSubspaceSeq n`. -/
@[simp, grind =]
theorem introSubspaceSeq_coe (n : ℕ) :
    (introSubspaceSeq n).1 = (n : ℝ) • lp.single 1 n (1 : ℝ) :=
  (rfl)

private lemma exists_introSubspaceSeq_eq (y : introSubspace) :
    ∃ m : ℕ, introSubspaceSeq m = y := by
  rcases mem_introSubspace_iff.mp y.2 with hy0 | ⟨m, hm⟩
  · refine ⟨0, Subtype.ext ?_⟩
    simp [hy0]
  · exact ⟨m, Subtype.ext hm⟩

private lemma injective_introSubspaceSeq : Function.Injective introSubspaceSeq := by
  intro m n hmn
  have hnorm : ‖(introSubspaceSeq m).1‖ = ‖(introSubspaceSeq n).1‖ :=
    congrArg (fun y : introSubspace ↦ ‖y.1‖) hmn
  simp only [introSubspaceSeq_coe, norm_natCast_smul_single] at hnorm
  exact Nat.cast_injective hnorm

private lemma dist_introSubspaceSeq_of_ne {m n : ℕ} (hmn : m ≠ n) :
    dist (introSubspaceSeq m) (introSubspaceSeq n) = (m : ℝ) + (n : ℝ) := by
  have hp1 : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by simp
  rw [Subtype.dist_eq, dist_eq_norm, introSubspaceSeq_coe, introSubspaceSeq_coe]
  have hid := norm_sub_smul_single_rpow hp1
    ((m : ℝ) • lp.single 1 m (1 : ℝ)) n (n : ℝ)
  simp only [ENNReal.toReal_one, Real.rpow_one] at hid
  have hcoord : ((m : ℝ) • (lp.single 1 m (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 1)) n = 0 := by
    simp [lp.coeFn_smul, lp.coeFn_single, Pi.single_eq_of_ne hmn.symm]
  rw [hid, hcoord, norm_natCast_smul_single 1 m, abs_zero, sub_zero, zero_sub, abs_neg,
    abs_of_nonneg (Nat.cast_nonneg n)]

private lemma metricInternalMap_introSubspace_apply_of_ne {w y : introSubspace} (hwy : y ≠ w) :
    Metric.metricInternalMap (introSubspaceSeq 0) w y = ‖y.1‖ := by
  obtain ⟨k, rfl⟩ := exists_introSubspaceSeq_eq w
  obtain ⟨m, rfl⟩ := exists_introSubspaceSeq_eq y
  have hmk : m ≠ k := fun h ↦ hwy (congrArg introSubspaceSeq h)
  rw [Metric.metricInternalMap_apply, dist_introSubspaceSeq_of_ne hmk]
  have h0k : dist (introSubspaceSeq 0) (introSubspaceSeq k) = (k : ℝ) := by
    rw [Subtype.dist_eq, dist_eq_norm, introSubspaceSeq_coe, introSubspaceSeq_coe]
    simp [norm_natCast_smul_single]
  rw [h0k, introSubspaceSeq_coe, norm_natCast_smul_single 1 m]
  ring

/-- Every metric functional on `introSubspace` based at `0` is internal. -/
theorem closure_range_metricInternalMap_introSubspace_eq_range :
    closure (Set.range (Metric.metricInternalMap (introSubspaceSeq 0))) =
      Set.range (Metric.metricInternalMap (introSubspaceSeq 0)) := by
  refine Subset.antisymm (fun h hh ↦ ?_) subset_closure
  let o : introSubspace := introSubspaceSeq 0
  by_cases hall : ∀ y : introSubspace, h y = Metric.metricInternalMap o o y
  · exact ⟨o, (funext hall).symm⟩
  · push Not at hall
    obtain ⟨y₁, hy₁⟩ := hall
    have h0y₁ : Metric.metricInternalMap o o y₁ = ‖y₁.1‖ := by
      rw [Metric.metricInternalMap_apply, dist_self, sub_zero, Subtype.dist_eq, dist_eq_norm]
      simp [o]
    let δ : ℝ := |h y₁ - ‖y₁.1‖|
    have hδ_pos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr (h0y₁ ▸ hy₁))
    have hmem_singleton :
        h ∈ closure ({Metric.metricInternalMap o y₁} : Set (introSubspace → ℝ)) := by
      rw [mem_closure_iff_nhds]
      intro V hV
      let U : Set (introSubspace → ℝ) := {f : introSubspace → ℝ | |f y₁ - h y₁| < δ}
      have hU_nhds : U ∈ 𝓝 h := by
        refine IsOpen.mem_nhds ?_ ?_
        · exact isOpen_lt (((continuous_apply y₁).sub continuous_const).abs) continuous_const
        · simpa [U] using hδ_pos
      obtain ⟨_, ⟨hV_mem, hU_mem⟩, w, rfl⟩ := mem_closure_iff_nhds.mp hh (V ∩ U)
        (Filter.inter_mem hV hU_nhds)
      have hwy₁ : w = y₁ := by
        by_contra hne
        have heq := metricInternalMap_introSubspace_apply_of_ne (Ne.symm hne)
        have hlt : |Metric.metricInternalMap o w y₁ - h y₁| < δ := hU_mem
        rw [heq, abs_sub_comm] at hlt
        exact lt_irrefl δ hlt
      subst hwy₁
      exact ⟨Metric.metricInternalMap o w, hV_mem, rfl⟩
    rw [isClosed_singleton.closure_eq, Set.mem_singleton_iff] at hmem_singleton
    exact ⟨y₁, hmem_singleton.symm⟩

/-- The sequence `introSubspaceSeq` ($n \mapsto n e_n$) is unbounded in `introSubspace`. -/
theorem not_isBounded_range_introSubspace :
    ¬ Bornology.IsBounded (Set.range introSubspaceSeq) := by
  intro hbdd
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (introSubspaceSeq 0)).mp hbdd
  obtain ⟨n, hn⟩ := exists_nat_gt R
  have hmem : introSubspaceSeq n ∈ Metric.closedBall (introSubspaceSeq 0) R :=
    hR (mem_range_self n)
  rw [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm, introSubspaceSeq_coe,
    introSubspaceSeq_coe] at hmem
  simp only [Nat.cast_zero, zero_smul, sub_zero, norm_natCast_smul_single] at hmem
  linarith

/-- In the metric subspace `introSubspace`, the unbounded sequence `introSubspaceSeq` converges
$d$-weakly to every point of `introSubspace`. -/
theorem dWeakLimits_introSubspace_eq_univ :
    dWeakLimits introSubspaceSeq = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun z ↦ mem_dWeakLimits_iff.mpr ?_
  rw [dWeakTendsto_iff_dWeakTendstoAt (introSubspaceSeq 0), dWeakTendstoAt_iff]
  intro h hh
  rw [closure_range_metricInternalMap_introSubspace_eq_range] at hh
  obtain ⟨w, rfl⟩ := hh
  obtain ⟨k, rfl⟩ := exists_introSubspaceSeq_eq w
  rw [Filter.le_liminf_iff]
  intro b hb
  let M : ℕ := max (k + 1) (Nat.ceil (Metric.metricInternalMap (introSubspaceSeq 0)
    (introSubspaceSeq k) z))
  filter_upwards [eventually_ge_atTop M] with n hn
  have hnk : n ≠ k := by omega
  have hval : Metric.metricInternalMap (introSubspaceSeq 0) (introSubspaceSeq k)
      (introSubspaceSeq n) = (n : ℝ) := by
    rw [metricInternalMap_introSubspace_apply_of_ne
      (fun h ↦ hnk (injective_introSubspaceSeq h)), introSubspaceSeq_coe,
      norm_natCast_smul_single 1 n]
  have hle : Metric.metricInternalMap (introSubspaceSeq 0) (introSubspaceSeq k) z ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right (k + 1) _).trans hn)
  rw [hval]
  exact hb.trans_le (EReal.coe_le_coe_iff.mpr hle)

/-- Shifting `introSubspaceSeq` to the $1$-indexed sequence $n \mapsto (n + 1) e_{n + 1}$ likewise
converges $d$-weakly to every point of `introSubspace`. -/
theorem dWeakLimits_introSubspace_succ_eq_univ :
    dWeakLimits (fun n ↦ introSubspaceSeq (n + 1)) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun z ↦ mem_dWeakLimits_iff.mpr ?_
  have hz : DWeakTendsto introSubspaceSeq z := by
    have hmem : z ∈ dWeakLimits introSubspaceSeq := by
      rw [dWeakLimits_introSubspace_eq_univ]
      exact mem_univ z
    exact mem_dWeakLimits_iff.mp hmem
  rw [dWeakTendsto_iff]
  intro o
  rw [dWeakTendstoAt_iff]
  intro h hh
  have h0 := dWeakTendstoAt_iff.mp (dWeakTendsto_iff.mp hz o) h hh
  rw [Filter.le_liminf_iff]
  intro b hb
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_lt_liminf (hb.trans_le h0))
  exact Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ hN (n + 1) (by omega)⟩

end IntroSubspaceExample

/-! ### Takahashi $W$-convexity and closedness of $d$-weak limit sets -/

section WConvexLimitSet

/-- In a pseudometric space equipped with a Takahashi convex combination map `W`, the set
`dWeakLimits x` of $d$-weak limits of any sequence `(x n)` is $W$-convex. -/
theorem isTakahashiConvexSet_dWeakLimits {X : Type*} [PseudoMetricSpace X]
    {W : X → X → unitInterval → X} (hW : IsTakahashiConvex W) (x : ℕ → X) :
    IsTakahashiConvexSet W (dWeakLimits x) := by
  rw [isTakahashiConvexSet_iff]
  intro z₁ hz₁ z₂ hz₂ s
  rw [mem_dWeakLimits_iff] at hz₁ hz₂ ⊢
  rw [dWeakTendsto_iff]
  intro o
  rw [dWeakTendstoAt_iff]
  intro h hh
  have hconv : IsTakahashiConvexFun W h :=
    isTakahashiConvexFun_of_mem_closure_range_metricInternalMap hW hh
  let c : ℝ := max (h z₁) (h z₂)
  have hw_le : h (W z₁ z₂ s) ≤ c := by
    have hs0 : 0 ≤ (s : ℝ) := s.2.1
    have hs1 : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.2.2
    have hz₁_le : h z₁ ≤ c := le_max_left _ _
    have hz₂_le : h z₂ ≤ c := le_max_right _ _
    calc h (W z₁ z₂ s) ≤ (1 - (s : ℝ)) * h z₁ + (s : ℝ) * h z₂ :=
          isTakahashiConvexFun_iff.mp hconv z₁ z₂ s
      _ ≤ (1 - (s : ℝ)) * c + (s : ℝ) * c := by gcongr
      _ = c := by ring
  have hc_ereal : (c : EReal) = max (h z₁ : EReal) (h z₂ : EReal) := by
    dsimp [c]
    rcases le_total (h z₁) (h z₂) with hle | hle
    · rw [max_eq_right hle, max_eq_right (EReal.coe_le_coe_iff.mpr hle)]
    · rw [max_eq_left hle, max_eq_left (EReal.coe_le_coe_iff.mpr hle)]
  have hmax_le : max (h z₁ : EReal) (h z₂ : EReal) ≤
      Filter.liminf (fun n ↦ (h (x n) : EReal)) atTop :=
    sup_le (dWeakTendstoAt_iff.mp (dWeakTendsto_iff.mp hz₁ o) h hh)
      (dWeakTendstoAt_iff.mp (dWeakTendsto_iff.mp hz₂ o) h hh)
  exact (EReal.coe_le_coe_iff.mpr hw_le).trans (hc_ereal.trans_le hmax_le)

/-- In any pseudometric space, the set `dWeakLimits x` of $d$-weak limits of any sequence `(x n)`
is closed. -/
theorem isClosed_dWeakLimits {X : Type*} [PseudoMetricSpace X] (x : ℕ → X) :
    IsClosed (dWeakLimits x) := by
  have heq : dWeakLimits x =
      ⋂ (o : X) (h : closure (Set.range (Metric.metricInternalMap o))),
        {z : X | (h.1 z : EReal) ≤ Filter.liminf (fun n ↦ (h.1 (x n) : EReal)) atTop} := by
    ext z
    simp [mem_dWeakLimits_iff, dWeakTendsto_iff, dWeakTendstoAt_iff]
  rw [heq]
  refine isClosed_iInter fun o ↦ isClosed_iInter fun h ↦ ?_
  have hcont : Continuous (fun z : X ↦ (h.1 z : EReal)) :=
    continuous_coe_real_ereal.comp
      (Metric.lipschitzWith_one_of_mem_closure_range_metricInternalMap h.2).continuous
  exact isClosed_le hcont continuous_const

/-- In a $W$-convex pseudometric space `X`, the set `dWeakLimits x` of all $d$-weak limits of any
sequence `(x n)` is both $W$-convex (for a Takahashi convex combination structure on `X`) and
closed. -/
theorem exists_isTakahashiConvexSet_and_isClosed_dWeakLimits {X : Type*} [PseudoMetricSpace X]
    (hX : IsWConvex X) (x : ℕ → X) :
    (∃ W : X → X → unitInterval → X,
      IsTakahashiConvex W ∧ IsTakahashiConvexSet W (dWeakLimits x)) ∧
      IsClosed (dWeakLimits x) := by
  obtain ⟨W, hW⟩ := isWConvex_iff.mp hX
  exact ⟨⟨W, hW, isTakahashiConvexSet_dWeakLimits hW x⟩, isClosed_dWeakLimits x⟩

end WConvexLimitSet

/-! ### Weak sequential lower semicontinuity of distance and $\ell_1$ weak non-convergence -/

section WeakLowerBound

/-- In any real normed space, if a sequence `(x n)` converges weakly to `z`, then
`dist z w ≤ liminf_{n → ∞} dist (x n) w` for every `w : E`. -/
theorem dist_le_liminf_of_tendsto_toWeakSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x : ℕ → E} {z : E}
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E z))) (w : E) :
    (dist z w : EReal) ≤ Filter.liminf (fun n ↦ (dist (x n) w : EReal)) Filter.atTop := by
  by_cases hzw : z = w
  · subst hzw
    rw [dist_self, EReal.coe_zero, Filter.le_liminf_iff]
    intro b hb
    exact Eventually.of_forall fun n ↦
      hb.trans_le (EReal.coe_le_coe_iff.mpr dist_nonneg)
  · have hne : ‖z - w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzw)
    obtain ⟨f, hf_norm, hf_zw⟩ := exists_dual_vector ℝ (z - w) hne
    have hflim : Tendsto (fun n ↦ f (x n) - f w) atTop (𝓝 (dist z w)) := by
      have h1 : Tendsto (fun n ↦ f (x n)) atTop (𝓝 (f z)) :=
        TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx f
      have h2 : f z - f w = dist z w := by
        rw [← map_sub, hf_zw, RCLike.ofReal_real_eq_id, id_eq, dist_eq_norm]
      simpa only [h2] using h1.sub_const (f w)
    rw [Filter.le_liminf_iff]
    intro b hb
    induction b with
    | bot => exact Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
    | top => exact (not_lt_of_ge le_top hb).elim
    | coe r =>
      have hr : r < dist z w := EReal.coe_lt_coe_iff.mp hb
      filter_upwards [(tendsto_order.mp hflim).1 r hr] with n hn
      have hle : f (x n) - f w ≤ dist (x n) w := by
        calc
          f (x n) - f w = f (x n - w) := (map_sub f (x n) w).symm
          _ ≤ |f (x n - w)| := le_abs_self _
          _ ≤ ‖f‖ * ‖x n - w‖ := f.le_opNorm (x n - w)
          _ = dist (x n) w := by rw [hf_norm, one_mul, dist_eq_norm]
      exact EReal.coe_lt_coe_iff.mpr (hn.trans_le hle)

/-- The standard basis sequence `(lp.single 1 n 1)` in $\ell_1(\mathbb{N}, \mathbb{R})$ does not
converge weakly to `0` (whereas it $\Delta$-converges to `0`). -/
theorem not_tendsto_toWeakSpace_lpOne_single :
    ¬ Tendsto (fun n : ℕ ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1) (lp.single 1 n (1 : ℝ)))
      atTop (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1) 0)) := by
  intro hw
  have hb : Bornology.IsBounded
      (Set.range fun n : ℕ ↦ (lp.single 1 n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 1)) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [lp.norm_single (E := fun _ : ℕ ↦ ℝ) (p := 1) zero_lt_one n (1 : ℝ), norm_one]
  have hd : DWeakTendsto (fun n : ℕ ↦ (lp.single 1 n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 1)) 0 :=
    (dWeakTendsto_iff_tendsto_toWeakSpace hb).mpr hw
  obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp (tendsto_of_dWeakTendsto_lpOne hd)) (1 / 2)
    (by norm_num)
  have h1 := hn n le_rfl
  rw [dist_zero_right, lp.norm_single (E := fun _ : ℕ ↦ ℝ) (p := 1) zero_lt_one n (1 : ℝ),
    norm_one] at h1
  norm_num at h1

end WeakLowerBound

end Papers.arxiv_2506_04154
