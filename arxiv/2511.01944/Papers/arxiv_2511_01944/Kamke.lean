module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dušan Oberta, "On the existence of
   solutions of fractional differential equations in Banach spaces", arXiv:2511.01944v1,
   https://arxiv.org/abs/2511.01944v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_01944.Noncompactness
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Piecewise
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Function-Space Measures of Non-Compactness and Kamke Functions

This module formalizes evaluation slices, modulus of continuity suprema, singular-kernel Bochner
integral non-compactness estimates, the induced measure of non-compactness on `C(Set.Icc a b, E)`,
and fractional Kamke comparison functions of order $\alpha$ under standard Lean axioms for Dušan
Oberta, *On the existence of solutions of fractional differential equations in Banach spaces*
(`arXiv:2511.01944v1`).

## Main declarations

* `Papers.«arxiv-2511.01944».evalSlice`, `Papers.«arxiv-2511.01944».modulusSup`,
  `Papers.«arxiv-2511.01944».abs_sub_measure_evalSlice_le`,
  `Papers.«arxiv-2511.01944».continuous_measure_evalSlice`: evaluation slices, uniform modulus of
  continuity supremum, and slice-measure continuity for sublinear measures of non-compactness.
* `Papers.«arxiv-2511.01944».measure_singularKernel_integral_le`,
  `Papers.«arxiv-2511.01944».continuousMapMNC`,
  `Papers.«arxiv-2511.01944».tendsto_modulusSup_nhdsGT_zero`,
  `Papers.«arxiv-2511.01944».isMeasureOfNoncompactness_continuousMapMNC`: singular-kernel Bochner
  integral inequality and induced measure of non-compactness on `C(Set.Icc a b, E)`.
* `Papers.«arxiv-2511.01944».IsKamkeFunction`,
  `Papers.«arxiv-2511.01944».IsKamkeFunction.mono_right`,
  `Papers.«arxiv-2511.01944».isKamkeFunction_const_mul_rpow`,
  `Papers.«arxiv-2511.01944».isKamkeFunction_const_mul_rpow_of_nonneg`,
  `Papers.«arxiv-2511.01944».isKamkeFunction_mul_rpow`,
  `Papers.«arxiv-2511.01944».not_isKamkeFunction_rpow_half`: fractional Kamke functions of order
  $\alpha$, subinterval restriction, superlinear examples, and sublinear sharpness witness.

## Source correspondence

* `main.tex` (Sections 2.6–2.7 and 4.1):
  * `\label{lm_02}`: `Papers.«arxiv-2511.01944».abs_sub_measure_evalSlice_le`.
  * `\label{lm_03}`: `Papers.«arxiv-2511.01944».measure_singularKernel_integral_le`.
  * `\label{lm_04}`: `Papers.«arxiv-2511.01944».continuousMapMNC`,
    `Papers.«arxiv-2511.01944».tendsto_modulusSup_nhdsGT_zero`,
    `Papers.«arxiv-2511.01944».isMeasureOfNoncompactness_continuousMapMNC`.
  * `\label{def_08}`: `Papers.«arxiv-2511.01944».IsKamkeFunction`,
    `Papers.«arxiv-2511.01944».IsKamkeFunction.mono_right`.
  * `\label{thm_16}`: `Papers.«arxiv-2511.01944».isKamkeFunction_const_mul_rpow`,
    `Papers.«arxiv-2511.01944».isKamkeFunction_const_mul_rpow_of_nonneg`.
  * `\label{rem_16}`: `Papers.«arxiv-2511.01944».isKamkeFunction_mul_rpow`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology Bornology
open scoped NNReal Pointwise

namespace Papers.arxiv_2511_01944

/-! ### Evaluation Slices, Modulus Supremum, and Measures of Non-Compactness on `C([a, b], E)` -/

section ContinuousMapNoncompactness

private lemma integrableOn_sub_rpow_Ioo_local {α a x : ℝ} (hα : 0 < α) (hax : a ≤ x) :
    IntegrableOn (fun s : ℝ ↦ (x - s) ^ (α - 1)) (Ioo a x) := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 (x - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h1 : IntervalIntegrable (fun s : ℝ ↦ (x - s) ^ (α - 1)) volume a x := by
    simpa [sub_self] using (h0.comp_sub_left x).symm
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hax).mp h1

private lemma integral_sub_rpow_Ioo_local {α a x : ℝ} (hα : 0 < α) (hax : a ≤ x) :
    (∫ s in Ioo a x, (x - s) ^ (α - 1)) = (x - a) ^ α / α := by
  rcases eq_or_lt_of_le hax with rfl | hlt
  · simp [Real.zero_rpow hα.ne']
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hax,
      intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (α - 1)) x, sub_self,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα.ne', sub_zero]

private lemma integrableOn_sub_rpow_smul_of_continuousOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {α a t : ℝ} {g : ℝ → E}
    (hα : 0 < α) (hg : ContinuousOn g (Icc a t)) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (α - 1) • g s) (Ioo a t) := by
  have hrl : IntegrableOn (fun s ↦ ((t - s) ^ (α - 1) / Real.Gamma α) • g s) (Ioo a t) :=
    riemannLiouvilleIntegrable_iff.mp (ContinuousOn.riemannLiouvilleIntegrable hα hg)
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  exact IntegrableOn.congr_fun (hrl.smul (Real.Gamma α))
    (fun s _ ↦ by rw [Pi.smul_apply, smul_smul, mul_div_cancel₀ _ hG.ne']) measurableSet_Ioo

private lemma integrableOn_sub_rpow_mul_of_continuousOn {α a t : ℝ} {g : ℝ → ℝ}
    (hα : 0 < α) (hg : ContinuousOn g (Icc a t)) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (α - 1) * g s) (Ioo a t) :=
  integrableOn_sub_rpow_smul_of_continuousOn hα hg

private lemma cantor_sInter_of_compact_member {E : Type*} [TopologicalSpace E] [T2Space E]
    {ℱ : Set (Set E)} (hℱ : ∀ X ∈ ℱ, IsClosed X ∧ X.Nonempty)
    (htot : ∀ X ∈ ℱ, ∀ Y ∈ ℱ, X ⊆ Y ∨ Y ⊆ X)
    {A : Set E} (hAℱ : A ∈ ℱ) (hA_comp : IsCompact A) :
    (⋂₀ ℱ).Nonempty := by
  let _ : Nonempty ℱ := ⟨⟨A, hAℱ⟩⟩
  let t : ℱ → Set E := fun X ↦ A ∩ X.1
  have htd : Directed (· ⊇ ·) t := fun X Y ↦ by
    rcases htot X.1 X.2 Y.1 Y.2 with hXY | hYX
    · exact ⟨X, fun _ hz ↦ hz, fun _ hz ↦ ⟨hz.1, hXY hz.2⟩⟩
    · exact ⟨Y, fun _ hz ↦ ⟨hz.1, hYX hz.2⟩, fun _ hz ↦ hz⟩
  have htn : ∀ X : ℱ, (t X).Nonempty := fun X ↦ by
    change (A ∩ X.1).Nonempty
    rcases htot A hAℱ X.1 X.2 with hAX | hXA
    · rw [inter_eq_left.mpr hAX]; exact (hℱ A hAℱ).2
    · rw [inter_eq_right.mpr hXA]; exact (hℱ X.1 X.2).2
  have htcl : ∀ X : ℱ, IsClosed (t X) := fun X ↦ hA_comp.isClosed.inter (hℱ X.1 X.2).1
  have htc : ∀ X : ℱ, IsCompact (t X) := fun X ↦
    hA_comp.of_isClosed_subset (htcl X) inter_subset_left
  obtain ⟨z, hz⟩ :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t htd htn htc htcl
  exact ⟨z, mem_sInter.mpr fun X hX ↦ (mem_iInter.mp hz ⟨X, hX⟩).2⟩

private lemma exists_antitone_chain_sInter_eq {E : Type*}
    {ℱ : Set (Set E)} {μ : Set E → ℝ} (hpos : ∀ X ∈ ℱ, 0 < μ X)
    (hmono : ∀ {X Y : Set E}, X ∈ ℱ → Y ∈ ℱ → X ⊆ Y → μ X ≤ μ Y)
    (htot : ∀ X ∈ ℱ, ∀ Y ∈ ℱ, X ⊆ Y ∨ Y ⊆ X) (hε : ∀ ε > 0, ∃ X ∈ ℱ, μ X ≤ ε) :
    ∃ A : ℕ → Set E, (∀ n, A n ∈ ℱ) ∧ Antitone A ∧
      (∀ n, μ (A n) ≤ 1 / ((n : ℝ) + 1)) ∧ ⋂₀ ℱ = ⋂ n, A n := by
  obtain ⟨A0, hA0_mem, hA0_le⟩ := hε 1 one_pos
  have hstep : ∀ (B : {X : Set E // X ∈ ℱ}) (k : ℕ),
      ∃ C : {X : Set E // X ∈ ℱ}, C.1 ⊆ B.1 ∧ μ C.1 ≤ 1 / ((k : ℝ) + 1) := fun B k ↦ by
    obtain ⟨C, hC_mem, hC_le⟩ :=
      hε _ (lt_min (half_pos (hpos B.1 B.2)) Nat.one_div_pos_of_nat)
    refine ⟨⟨C, hC_mem⟩, ?_, hC_le.trans (min_le_right _ _)⟩
    rcases htot C hC_mem B.1 B.2 with hCB | hBC
    · exact hCB
    · linarith [hpos B.1 B.2, hmono B.2 hC_mem hBC, hC_le.trans (min_le_left _ _)]
  choose nxt hnxt_sub hnxt_le using hstep
  let seq : ℕ → {X : Set E // X ∈ ℱ} := Nat.rec ⟨A0, hA0_mem⟩ fun k B ↦ nxt B (k + 1)
  have hseq_le : ∀ n : ℕ, μ (seq n).1 ≤ 1 / ((n : ℝ) + 1) := by
    rintro (_ | k)
    · simpa [seq] using hA0_le
    · exact hnxt_le (seq k) (k + 1)
  refine ⟨fun n ↦ (seq n).1, fun n ↦ (seq n).2,
    antitone_nat_of_succ_le (fun k ↦ hnxt_sub (seq k) (k + 1)), hseq_le, ?_⟩
  refine Subset.antisymm (subset_iInter fun n ↦ sInter_subset_of_mem (seq n).2) fun z hz ↦ ?_
  rw [mem_sInter]; intro X hXℱ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (hpos X hXℱ)
  have hsub : (seq k).1 ⊆ X :=
    (htot (seq k).1 (seq k).2 X hXℱ).elim id fun h2 ↦ by
      linarith [hmono hXℱ (seq k).2 h2, hseq_le k]
  exact hsub (mem_iInter.mp hz k)

/-- The evaluation slice $X(t) = \{x(t) \mid x \in X\} \subseteq E$ of a family
`X : Set C(Set.Icc a b, E)` at `t : Set.Icc a b`. -/
def evalSlice {E : Type*} [TopologicalSpace E] {a b : ℝ}
    (X : Set C(Set.Icc a b, E)) (t : Set.Icc a b) : Set E :=
  (fun x : C(Set.Icc a b, E) ↦ x t) '' X

/-- Definitional unfolding of `evalSlice`. -/
lemma evalSlice_def {E : Type*} [TopologicalSpace E] {a b : ℝ}
    (X : Set C(Set.Icc a b, E)) (t : Set.Icc a b) :
    evalSlice X t = (fun x : C(Set.Icc a b, E) ↦ x t) '' X := rfl

@[simp, grind =]
theorem mem_evalSlice_iff {E : Type*} [TopologicalSpace E] {a b : ℝ}
    {X : Set C(Set.Icc a b, E)} {t : Set.Icc a b} {y : E} :
    y ∈ evalSlice X t ↔ ∃ x ∈ X, x t = y := Iff.rfl

/-- Evaluation slices of nonempty bounded families in `C(Set.Icc a b, E)` are nonempty and
bounded in `E`. -/
theorem IsNonemptyBounded.evalSlice {E : Type*} [SeminormedAddCommGroup E] {a b : ℝ}
    {X : Set C(Set.Icc a b, E)} (hX : IsNonemptyBounded X) (t : Set.Icc a b) :
    IsNonemptyBounded (evalSlice X t) := by
  refine ⟨hX.1.image _, ?_⟩
  have hlip : LipschitzWith 1 (fun x : C(Set.Icc a b, E) ↦ x t) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa only [NNReal.coe_one, one_mul] using
        (ContinuousMap.dist_apply_le_dist (f := x) (g := y) t)
  exact hlip.isBounded_image hX.2

/-- The uniform modulus of continuity supremum
$\omega_0(X, \delta) = \sup_{x \in X} \sup_{|t - s| \le \delta} \|x(t) - x(s)\|_E$
of a family `X : Set C(Set.Icc a b, E)`. -/
noncomputable def modulusSup {E : Type*} [SeminormedAddCommGroup E] {a b : ℝ}
    (X : Set C(Set.Icc a b, E)) (δ : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ X, ∃ t : Icc a b, ∃ s : Icc a b, |t.1 - s.1| ≤ δ ∧ r = ‖x t - x s‖}

/-- Definitional unfolding of `modulusSup`. -/
lemma modulusSup_def {E : Type*} [SeminormedAddCommGroup E] {a b : ℝ}
    (X : Set C(Set.Icc a b, E)) (δ : ℝ) :
    modulusSup X δ =
      sSup {r : ℝ | ∃ x ∈ X, ∃ t : Icc a b, ∃ s : Icc a b, |t.1 - s.1| ≤ δ ∧ r = ‖x t - x s‖} :=
  rfl

private lemma nonempty_modulusSet {E : Type*} [SeminormedAddCommGroup E] {a b : ℝ} (hab : a ≤ b)
    {X : Set C(Set.Icc a b, E)} (hX : X.Nonempty) {δ : ℝ} (hδ : 0 ≤ δ) :
    {r : ℝ |
      ∃ x ∈ X, ∃ t : Icc a b, ∃ s : Icc a b, |t.1 - s.1| ≤ δ ∧ r = ‖x t - x s‖}.Nonempty := by
  obtain ⟨x, hx⟩ := hX
  let t₀ : Icc a b := ⟨a, le_rfl, hab⟩
  exact ⟨0, x, hx, t₀, t₀, by simpa using hδ, by simp⟩

private lemma bddAbove_modulusSet {E : Type*} [SeminormedAddCommGroup E] {a b : ℝ}
    {X : Set C(Set.Icc a b, E)} (hX : IsBounded X) (δ : ℝ) :
    BddAbove
      {r : ℝ | ∃ x ∈ X, ∃ t : Icc a b, ∃ s : Icc a b, |t.1 - s.1| ≤ δ ∧ r = ‖x t - x s‖} := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hX
  refine ⟨2 * max R 0, ?_⟩
  rintro _ ⟨x, hx, t, s, -, rfl⟩
  have hxt := (ContinuousMap.norm_coe_le_norm x t).trans ((hR x hx).trans (le_max_left R 0))
  have hxs := (ContinuousMap.norm_coe_le_norm x s).trans ((hR x hx).trans (le_max_left R 0))
  exact (norm_sub_le (x t) (x s)).trans (by linarith)

/-- Nonnegativity of `modulusSup`. -/
theorem modulusSup_nonneg {E : Type*} [SeminormedAddCommGroup E] {a b : ℝ}
    (X : Set C(Set.Icc a b, E)) (δ : ℝ) : 0 ≤ modulusSup X δ :=
  Real.sSup_nonneg (by rintro _ ⟨x, _, t, s, -, rfl⟩; exact norm_nonneg _)

/-- Pointwise bound by `modulusSup` when `|t - s| ≤ δ`. -/
theorem norm_sub_le_modulusSup {E : Type*} [SeminormedAddCommGroup E] {a b : ℝ}
    {X : Set C(Set.Icc a b, E)} (hX : IsBounded X) {x : C(Set.Icc a b, E)} (hx : x ∈ X)
    {t s : Icc a b} {δ : ℝ} (hts : |t.1 - s.1| ≤ δ) :
    ‖x t - x s‖ ≤ modulusSup X δ :=
  le_csSup (bddAbove_modulusSet hX δ) ⟨x, hx, t, s, hts, rfl⟩

/-- Upper bound criterion for `modulusSup` on nonempty sets when `a ≤ b` and `0 ≤ δ`. -/
theorem modulusSup_le {E : Type*} [SeminormedAddCommGroup E] {a b : ℝ} (hab : a ≤ b)
    {X : Set C(Set.Icc a b, E)} (hX : X.Nonempty) {δ C : ℝ} (hδ : 0 ≤ δ)
    (hC : ∀ x ∈ X, ∀ t s : Icc a b, |t.1 - s.1| ≤ δ → ‖x t - x s‖ ≤ C) :
    modulusSup X δ ≤ C :=
  csSup_le (nonempty_modulusSet hab hX hδ)
    (by rintro _ ⟨x, hx, t, s, hts, rfl⟩; exact hC x hx t s hts)

/-- Monotonicity of `modulusSup X δ` in `δ ≥ 0`. -/
theorem modulusSup_mono_right {E : Type*} [SeminormedAddCommGroup E] {a b : ℝ} (hab : a ≤ b)
    {X : Set C(Set.Icc a b, E)} (hX : IsNonemptyBounded X) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 ≤ δ₁) (hδ : δ₁ ≤ δ₂) :
    modulusSup X δ₁ ≤ modulusSup X δ₂ :=
  modulusSup_le hab hX.1 hδ₁ fun _ hx _ _ hts ↦
    norm_sub_le_modulusSup hX.2 hx (hts.trans hδ)

/-- Monotonicity of `modulusSup X δ` in the set `X`. -/
theorem modulusSup_mono_left {E : Type*} [SeminormedAddCommGroup E] {a b : ℝ} (hab : a ≤ b)
    {X Y : Set C(Set.Icc a b, E)} (hX : X.Nonempty) (hY : IsBounded Y) (hXY : X ⊆ Y)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    modulusSup X δ ≤ modulusSup Y δ :=
  modulusSup_le hab hX hδ fun _ hx _ _ hts ↦
    norm_sub_le_modulusSup hY (hXY hx) hts

/-- **Evaluation-slice continuity estimate**: for any sublinear measure of non-compactness `μ` in
`E`, `X ∈ ℳ_{C([a, b], E)}`, and `t, s ∈ [a, b]`,
`|μ(X(t)) - μ(X(s))| ≤ μ(closedBall 0 1) * modulusSup X |t - s|`. -/
theorem abs_sub_measure_evalSlice_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Set E → ℝ} (hμ : IsSublinearMNC μ) {a b : ℝ}
    {X : Set C(Set.Icc a b, E)} (hX : IsNonemptyBounded X) (t s : Icc a b) :
    |μ (evalSlice X t) - μ (evalSlice X s)| ≤
      μ (closedBall (0 : E) 1) * modulusSup X |t.1 - s.1| := by
  have hstep : ∀ u v : Icc a b,
      μ (evalSlice X u) - μ (evalSlice X v) ≤
        μ (closedBall (0 : E) 1) * modulusSup X |u.1 - v.1| := fun u v ↦ by
    set R : ℝ := modulusSup X |u.1 - v.1|
    have hR_nn : 0 ≤ R := modulusSup_nonneg X _
    have hB := isNonemptyBounded_closedBall (0 : E) zero_le_one
    have hsub : evalSlice X u ⊆ evalSlice X v + R • closedBall (0 : E) 1 := by
      rintro _ ⟨x, hx, rfl⟩
      have hnorm : ‖x u - x v‖ ≤ R := norm_sub_le_modulusSup hX.2 hx le_rfl
      rcases eq_or_lt_of_le hR_nn with hR0 | hR_pos
      · have hzero : x u - x v = 0 := norm_le_zero_iff.mp (hnorm.trans_eq hR0.symm)
        refine ⟨x v, ⟨x, hx, rfl⟩, 0, ⟨0, mem_closedBall_self zero_le_one, smul_zero R⟩, ?_⟩
        change x v + 0 = x u
        rw [add_zero, sub_eq_zero.mp hzero]
      · refine ⟨x v, ⟨x, hx, rfl⟩, R • (R⁻¹ • (x u - x v)),
          ⟨R⁻¹ • (x u - x v), ?_, rfl⟩, ?_⟩
        · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hR_pos)]
          exact (inv_mul_le_iff₀ hR_pos).mpr (by simpa only [mul_one] using hnorm)
        · change x v + R • (R⁻¹ • (x u - x v)) = x u
          rw [smul_inv_smul₀ hR_pos.ne', add_sub_cancel]
    have hle := (hμ.mono (hX.evalSlice u) ((hX.evalSlice v).add (hB.smul R)) hsub).trans
      (hμ.map_add_le (hX.evalSlice v) (hB.smul R))
    rw [hμ.map_smul R hB, abs_of_nonneg hR_nn] at hle
    linarith
  rw [abs_sub_le_iff]
  exact ⟨hstep t s, by simpa only [abs_sub_comm s.1 t.1] using hstep s t⟩

/-- If `X` is nonempty, bounded, and uniformly equicontinuous on `[a, b]`, then
`modulusSup X δ → 0` as `δ → 0⁺`. -/
theorem tendsto_modulusSup_zero_of_uniformEquicontinuous {E : Type*} [SeminormedAddCommGroup E]
    {a b : ℝ} (hab : a ≤ b) {X : Set C(Set.Icc a b, E)} (hX : IsNonemptyBounded X)
    (hequi : UniformEquicontinuous (fun (u : X) (s : Icc a b) ↦ (u : C(Set.Icc a b, E)) s)) :
    Tendsto (modulusSup X) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  rw [Metric.uniformEquicontinuous_iff] at hequi
  obtain ⟨δ, hδ_pos, hδ⟩ := hequi (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun η hη_gt hη_dist ↦ ?_⟩
  have hη_nn : 0 ≤ η := (mem_Ioi.mp hη_gt).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hη_nn] at hη_dist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (modulusSup_nonneg X η)]
  have hle : modulusSup X η ≤ ε / 2 :=
    modulusSup_le hab hX.1 hη_nn fun u hu t s hts ↦ by
      have hdist_ts : dist t s < δ := by
        rw [Subtype.dist_eq, Real.dist_eq]; exact hts.trans_lt hη_dist
      have hu_lt := hδ t s hdist_ts ⟨u, hu⟩
      rw [dist_eq_norm] at hu_lt
      exact hu_lt.le
  linarith

/-- For a sublinear measure of non-compactness `μ` and a nonempty bounded uniformly equicontinuous
family `X : Set C(Set.Icc a b, E)`, the slice-measure map `s ↦ μ (evalSlice X s)` is continuous
on `[a, b]`. -/
theorem continuous_measure_evalSlice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Set E → ℝ} (hμ : IsSublinearMNC μ) {a b : ℝ} (hab : a ≤ b)
    {X : Set C(Set.Icc a b, E)} (hX : IsNonemptyBounded X)
    (hequi : UniformEquicontinuous (fun (u : X) (s : Icc a b) ↦ (u : C(Set.Icc a b, E)) s)) :
    Continuous (fun s : Icc a b ↦ μ (evalSlice X s)) := by
  rw [Metric.continuous_iff]
  intro s ε hε
  have hlim := tendsto_modulusSup_zero_of_uniformEquicontinuous hab hX hequi
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim
  set C := μ (closedBall (0 : E) 1) + 1
  have hC_pos : 0 < C := by
    have := hμ.nonneg (isNonemptyBounded_closedBall (0 : E) zero_le_one)
    dsimp only [C]; linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := hlim (ε / C) (div_pos hε hC_pos)
  refine ⟨δ, hδ_pos, fun t hts ↦ ?_⟩
  rw [Real.dist_eq]
  rcases eq_or_lt_of_le (abs_nonneg (t.1 - s.1)) with h0 | hpos
  · rw [Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp h0.symm)), sub_self, abs_zero]
    exact hε
  · have hts_lt : |t.1 - s.1| < δ := by rwa [Subtype.dist_eq, Real.dist_eq] at hts
    have hmod_lt : modulusSup X |t.1 - s.1| < ε / C := by
      have h1 := hδ hpos (by simpa only [Real.dist_eq, sub_zero, abs_of_pos hpos] using hts_lt)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (modulusSup_nonneg _ _)] at h1
    calc
      |μ (evalSlice X t) - μ (evalSlice X s)|
        ≤ μ (closedBall (0 : E) 1) * modulusSup X |t.1 - s.1| :=
          abs_sub_measure_evalSlice_le hμ hX t s
      _ ≤ C * modulusSup X |t.1 - s.1| :=
          mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (modulusSup_nonneg _ _)
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hmod_lt hC_pos
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'

private lemma mem_finset_sum_pointwise {E ι : Type*} [AddCommMonoid E]
    (s : Finset ι) {f : ι → E} {P : ι → Set E} (h : ∀ i ∈ s, f i ∈ P i) :
    (∑ i ∈ s, f i) ∈ ∑ i ∈ s, P i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact Set.add_mem_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma sum_adjacent_Ioo_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {τ : ℕ → ℝ} (hτ_mono : Monotone τ) {g : ℝ → E}
    (hint : IntegrableOn g (Ioo (τ 0) (τ N))) :
    (∫ s in Ioo (τ 0) (τ N), g s) =
      ∑ j ∈ Finset.range N, ∫ s in Ioo (τ j) (τ (j + 1)), g s := by
  have hint_adj : ∀ k < N, IntervalIntegrable g volume (τ k) (τ (k + 1)) := fun k hk ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (hτ_mono (Nat.le_succ k))).mpr
      (hint.mono_set (Ioo_subset_Ioo (hτ_mono (Nat.zero_le k))
        (hτ_mono (Nat.succ_le_of_lt hk))))
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint_adj
  have hterm : ∀ j ∈ Finset.range N,
      (∫ s in Ioo (τ j) (τ (j + 1)), g s) = ∫ s in τ j..τ (j + 1), g s := fun j _ ↦ by
    rw [intervalIntegral.integral_of_le (hτ_mono (Nat.le_succ j)), integral_Ioc_eq_integral_Ioo]
  rw [Finset.sum_congr rfl hterm, hsum,
    intervalIntegral.integral_of_le (hτ_mono (Nat.zero_le N)), integral_Ioc_eq_integral_Ioo]

/-- **Singular-kernel Bochner integral inequality for sublinear measures of non-compactness**:
for a real Banach space `E`, a sublinear measure of non-compactness `μ` in `E`, `0 < α`, `a ≤ b`,
a nonempty bounded uniformly equicontinuous family `X : Set C(Set.Icc a b, E)`, and `t ∈ [a, b]`,
`μ({∫ s in Ioo a t, (t - s)^(α - 1) • IccExtend hab u s | u ∈ X}) ≤
∫ s in Ioo a t, (t - s)^(α - 1) * μ({IccExtend hab u s | u ∈ X})`. -/
theorem measure_singularKernel_integral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {μ : Set E → ℝ} (hμ : IsSublinearMNC μ)
    {α a b t : ℝ} (hα : 0 < α) (hab : a ≤ b)
    {X : Set C(Set.Icc a b, E)} (hX : IsNonemptyBounded X)
    (hequi : UniformEquicontinuous (fun (u : X) (s : Icc a b) ↦ (u : C(Set.Icc a b, E)) s))
    (ht : t ∈ Icc a b) :
    μ ((fun u : C(Set.Icc a b, E) ↦
          ∫ s in Ioo a t, (t - s) ^ (α - 1) • IccExtend hab u s) '' X) ≤
      ∫ s in Ioo a t, (t - s) ^ (α - 1) *
        μ ((fun u : C(Set.Icc a b, E) ↦ IccExtend hab u s) '' X) := by
  let T : C(Set.Icc a b, E) → E := fun u ↦
    ∫ s in Ioo a t, (t - s) ^ (α - 1) • IccExtend hab u s
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · have himg : T '' X = {0} := by
      obtain ⟨u₀, hu₀⟩ := hX.1
      ext y
      simp only [T, Ioo_self, setIntegral_empty, mem_image, mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨u₀, hu₀, hy.symm⟩⟩
    rw [himg, Ioo_self, setIntegral_empty, hμ.map_zero_singleton]
  · set φ : ℝ → ℝ := fun s ↦ μ ((fun u : C(Set.Icc a b, E) ↦ IccExtend hab u s) '' X)
    have hφ_cont : ContinuousOn φ (Icc a b) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_measure_evalSlice hμ hab hX hequi).congr fun s ↦ by
        simp [φ, evalSlice_def, IccExtend_of_mem hab _ s.2]
    have hφ_cont_at : ContinuousOn φ (Icc a t) := hφ_cont.mono (Icc_subset_Icc_right ht.2)
    have hT_bdd : IsNonemptyBounded (T '' X) := by
      refine ⟨hX.1.image T, ?_⟩
      obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hX.2
      refine isBounded_iff_forall_norm_le.mpr
        ⟨Real.Gamma α * (max R 0 * (t - a) ^ α / Real.Gamma (α + 1)), ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
      have hEq : T u = Real.Gamma α • riemannLiouvilleIntegral α a (IccExtend hab u) t := by
        rw [riemannLiouvilleIntegral_def, ← integral_smul]
        exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
          rw [smul_smul, mul_div_cancel₀ _ hG.ne']
      rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_pos hG]
      refine mul_le_mul_of_nonneg_left
        (norm_riemannLiouvilleIntegral_le hα hat.le fun s hs ↦ ?_) hG.le
      have hs_mem : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      rw [IccExtend_of_mem hab u hs_mem]
      exact (ContinuousMap.norm_coe_le_norm u ⟨s, hs_mem⟩).trans
        ((hR u hu).trans (le_max_left R 0))
    have huc_φ := isCompact_Icc.uniformContinuousOn_of_continuous hφ_cont_at
    rw [Metric.uniformContinuousOn_iff] at huc_φ
    rw [Metric.uniformEquicontinuous_iff] at hequi
    set A : ℝ := (t - a) ^ α / α
    have hA_pos : 0 < A := div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hat) α) hα
    have hB_bdd := isNonemptyBounded_closedBall (0 : E) zero_le_one
    have hB_nn : 0 ≤ μ (closedBall (0 : E) 1) := hμ.nonneg hB_bdd
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    set denom : ℝ := A * (μ (closedBall (0 : E) 1) + 1)
    have hdenom_pos : 0 < denom := mul_pos hA_pos (by linarith)
    set ε : ℝ := η / denom
    have hε_pos : 0 < ε := div_pos hη hdenom_pos
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hequi (ε / 2) (half_pos hε_pos)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := huc_φ (ε / 2) (half_pos hε_pos)
    obtain ⟨N, hN⟩ := exists_nat_gt ((t - a) / min δ₁ δ₂)
    have hN_pos : 0 < N :=
      Nat.cast_pos.mp ((div_pos (sub_pos.mpr hat) (lt_min hδ₁_pos hδ₂_pos)).trans hN)
    have hN_real_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    let τ : ℕ → ℝ := fun j ↦ a + (j : ℝ) / (N : ℝ) * (t - a)
    have hτ0 : τ 0 = a := by simp [τ]
    have hτN : τ N = t := by
      dsimp only [τ]; rw [div_self hN_real_pos.ne', one_mul, add_sub_cancel]
    have hτ_mono : Monotone τ := fun i j hij ↦ by
      dsimp only [τ]; gcongr
    have hτ_mem_at : ∀ j ≤ N, τ j ∈ Icc a t := fun j hj ↦
      ⟨hτ0 ▸ hτ_mono (Nat.zero_le j), hτN ▸ hτ_mono hj⟩
    have hτ_mem_ab : ∀ j ≤ N, τ j ∈ Icc a b := fun j hj ↦
      Icc_subset_Icc_right ht.2 (hτ_mem_at j hj)
    have hmesh : (t - a) / (N : ℝ) < min δ₁ δ₂ :=
      (div_lt_iff₀ hN_real_pos).mpr
        ((div_lt_iff₀ (lt_min hδ₁_pos hδ₂_pos)).mp hN |>.trans_eq (mul_comm _ _))
    have hstep_len : ∀ j : ℕ, τ (j + 1) - τ j = (t - a) / (N : ℝ) := fun j ↦ by
      dsimp only [τ]; push_cast; ring
    let c : ℕ → ℝ := fun j ↦ ∫ s in Ioo (τ j) (τ (j + 1)), (t - s) ^ (α - 1)
    have hc_nn : ∀ j < N, 0 ≤ c j := fun j hj ↦
      setIntegral_nonneg measurableSet_Ioo fun s hs ↦
        Real.rpow_nonneg
          (sub_pos.mpr (hs.2.trans_le (hτN ▸ hτ_mono (Nat.succ_le_of_lt hj)))).le _
    have hint_ker_all : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (α - 1)) (Ioo a t) :=
      integrableOn_sub_rpow_Ioo_local hα hat.le
    have hsum_c : ∑ j ∈ Finset.range N, c j = A := by
      have h := sum_adjacent_Ioo_eq (N := N) hτ_mono (by rwa [hτ0, hτN])
      rw [hτ0, hτN, integral_sub_rpow_Ioo_local hα hat.le] at h
      exact h.symm
    let S : C(Set.Icc a b, E) → E := fun u ↦
      ∑ j ∈ Finset.range N, c j • IccExtend hab u (τ (j + 1))
    have happrox_u : ∀ u ∈ X, ‖T u - S u‖ ≤ A * ε := fun u hu ↦ by
      have hu_cont_at : ContinuousOn (IccExtend hab u) (Icc a t) :=
        (continuous_IccExtend_iff.mpr u.continuous).continuousOn
      have hint_u_all := integrableOn_sub_rpow_smul_of_continuousOn hα hu_cont_at
      have hTu_sum : T u = ∑ j ∈ Finset.range N,
          ∫ s in Ioo (τ j) (τ (j + 1)), (t - s) ^ (α - 1) • IccExtend hab u s := by
        have h := sum_adjacent_Ioo_eq (N := N) hτ_mono
          (g := fun s ↦ (t - s) ^ (α - 1) • IccExtend hab u s) (by rwa [hτ0, hτN])
        rwa [hτ0, hτN] at h
      have hSu_sum : S u = ∑ j ∈ Finset.range N,
          ∫ s in Ioo (τ j) (τ (j + 1)), (t - s) ^ (α - 1) • IccExtend hab u (τ (j + 1)) :=
        Finset.sum_congr rfl fun j _ ↦ (integral_smul_const _ _).symm
      rw [hTu_sum, hSu_sum, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hterm_le : ∀ j ∈ Finset.range N,
          ‖(∫ s in Ioo (τ j) (τ (j + 1)), (t - s) ^ (α - 1) • IccExtend hab u s) -
              ∫ s in Ioo (τ j) (τ (j + 1)), (t - s) ^ (α - 1) • IccExtend hab u (τ (j + 1))‖ ≤
            c j * ε := fun j hj ↦ by
        have hj_lt : j < N := Finset.mem_range.mp hj
        have hsub_at : Ioo (τ j) (τ (j + 1)) ⊆ Ioo a t :=
          Ioo_subset_Ioo (hτ_mem_at j hj_lt.le).1
            (hτ_mem_at (j + 1) (Nat.succ_le_of_lt hj_lt)).2
        have hint_ker_j := hint_ker_all.mono_set hsub_at
        rw [← integral_sub (hint_u_all.mono_set hsub_at) (hint_ker_j.smul_const _)]
        refine (norm_integral_le_of_norm_le (hint_ker_j.mul_const ε) ?_).trans_eq
          (integral_mul_const ε _)
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hs_ab : s ∈ Icc a b := ⟨(hsub_at hs).1.le, (hsub_at hs).2.le.trans ht.2⟩
        have hτ_ab : τ (j + 1) ∈ Icc a b := hτ_mem_ab (j + 1) (Nat.succ_le_of_lt hj_lt)
        rw [← smul_sub, norm_smul, Real.norm_eq_abs,
          abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr (hsub_at hs).2) _),
          IccExtend_of_mem hab u hs_ab, IccExtend_of_mem hab u hτ_ab]
        refine mul_le_mul_of_nonneg_left ?_
          (Real.rpow_pos_of_pos (sub_pos.mpr (hsub_at hs).2) _).le
        have hdist : dist (⟨s, hs_ab⟩ : Icc a b) ⟨τ (j + 1), hτ_ab⟩ < δ₁ := by
          rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hs.2)]
          linarith [hs.1, hstep_len j, hmesh.trans_le (min_le_left _ _)]
        have hlt := hδ₁ ⟨s, hs_ab⟩ ⟨τ (j + 1), hτ_ab⟩ hdist ⟨u, hu⟩
        rw [dist_eq_norm] at hlt
        linarith
      calc
        ∑ j ∈ Finset.range N, _ ≤ ∑ j ∈ Finset.range N, c j * ε := Finset.sum_le_sum hterm_le
        _ = A * ε := by rw [← Finset.sum_mul, hsum_c]
    have hR_pos : 0 < A * ε := mul_pos hA_pos hε_pos
    let P : ℕ → Set E := fun j ↦
      c j • ((fun u : C(Set.Icc a b, E) ↦ IccExtend hab u (τ (j + 1))) '' X)
    have hP_img_eq : ∀ (j : ℕ) (hj_lt : j < N),
        ((fun u : C(Set.Icc a b, E) ↦ IccExtend hab u (τ (j + 1))) '' X) =
          evalSlice X ⟨τ (j + 1), hτ_mem_ab (j + 1) (Nat.succ_le_of_lt hj_lt)⟩ :=
      fun j hj_lt ↦ by
        ext y
        simp [evalSlice_def, IccExtend_of_mem hab _ (hτ_mem_ab (j + 1) (Nat.succ_le_of_lt hj_lt))]
    have hP_bdd : ∀ j ∈ Finset.range N, IsNonemptyBounded (P j) := fun j hj ↦ by
      have hj_lt : j < N := Finset.mem_range.mp hj
      change IsNonemptyBounded
        (c j • ((fun u : C(Set.Icc a b, E) ↦ IccExtend hab u (τ (j + 1))) '' X))
      rw [hP_img_eq j hj_lt]
      exact (hX.evalSlice _).smul (c j)
    obtain ⟨hsumP_bdd, hsumP_le⟩ := hμ.finset_sum_le (Finset.range N) hP_bdd
    have hT_sub : T '' X ⊆ (A * ε) • closedBall (0 : E) 1 + ∑ j ∈ Finset.range N, P j := by
      rintro _ ⟨u, hu, rfl⟩
      have hSu_mem : S u ∈ ∑ j ∈ Finset.range N, P j :=
        mem_finset_sum_pointwise (Finset.range N) fun j _ ↦
          ⟨IccExtend hab u (τ (j + 1)), ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨(A * ε) • ((A * ε)⁻¹ • (T u - S u)),
        ⟨(A * ε)⁻¹ • (T u - S u), ?_, rfl⟩, S u, hSu_mem, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hR_pos)]
        exact (inv_mul_le_iff₀ hR_pos).mpr (by simpa only [mul_one] using happrox_u u hu)
      · change (A * ε) • ((A * ε)⁻¹ • (T u - S u)) + S u = T u
        rw [smul_inv_smul₀ hR_pos.ne', sub_add_cancel]
    have hμ_T_le : μ (T '' X) ≤
        A * ε * μ (closedBall (0 : E) 1) + ∑ j ∈ Finset.range N, c j * φ (τ (j + 1)) := by
      have h1 := (hμ.mono hT_bdd ((hB_bdd.smul (A * ε)).add hsumP_bdd) hT_sub).trans
        (hμ.map_add_le (hB_bdd.smul (A * ε)) hsumP_bdd)
      rw [hμ.map_smul (A * ε) hB_bdd, abs_of_pos hR_pos] at h1
      refine h1.trans (add_le_add le_rfl (hsumP_le.trans (Finset.sum_le_sum fun j hj ↦ ?_)))
      have hj_lt : j < N := Finset.mem_range.mp hj
      dsimp only [P, φ]
      rw [hμ.map_smul (c j) (by rw [hP_img_eq j hj_lt]; exact hX.evalSlice _),
        abs_of_nonneg (hc_nn j hj_lt)]
    have hint_φ_all := integrableOn_sub_rpow_mul_of_continuousOn hα hφ_cont_at
    have hsum_φ_le : ∑ j ∈ Finset.range N, c j * φ (τ (j + 1)) ≤
        (∫ s in Ioo a t, (t - s) ^ (α - 1) * φ s) + A * ε := by
      have hRHS_sum : (∫ s in Ioo a t, (t - s) ^ (α - 1) * φ s) =
          ∑ j ∈ Finset.range N, ∫ s in Ioo (τ j) (τ (j + 1)), (t - s) ^ (α - 1) * φ s := by
        have h := sum_adjacent_Ioo_eq (N := N) hτ_mono
          (g := fun s ↦ (t - s) ^ (α - 1) * φ s) (by rwa [hτ0, hτN])
        rwa [hτ0, hτN] at h
      rw [hRHS_sum, ← hsum_c, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj_lt : j < N := Finset.mem_range.mp hj
      have hsub_at : Ioo (τ j) (τ (j + 1)) ⊆ Ioo a t :=
        Ioo_subset_Ioo (hτ_mem_at j hj_lt.le).1
          (hτ_mem_at (j + 1) (Nat.succ_le_of_lt hj_lt)).2
      have hint_ker_j := hint_ker_all.mono_set hsub_at
      have hint_φ_j := hint_φ_all.mono_set hsub_at
      have hint_rhs : IntegrableOn
          (fun s : ℝ ↦ (t - s) ^ (α - 1) * (φ s + ε)) (Ioo (τ j) (τ (j + 1))) :=
        IntegrableOn.congr_fun (hint_φ_j.add (hint_ker_j.mul_const ε))
          (fun s _ ↦ by change (t - s) ^ (α - 1) * φ s + (t - s) ^ (α - 1) * ε = _; ring)
          measurableSet_Ioo
      have hlhs : c j * φ (τ (j + 1)) =
          ∫ s in Ioo (τ j) (τ (j + 1)), (t - s) ^ (α - 1) * φ (τ (j + 1)) :=
        (integral_mul_const _ _).symm
      have hrhs : (∫ s in Ioo (τ j) (τ (j + 1)), (t - s) ^ (α - 1) * φ s) + c j * ε =
          ∫ s in Ioo (τ j) (τ (j + 1)), (t - s) ^ (α - 1) * (φ s + ε) := by
        have hadd := (integral_add hint_φ_j (hint_ker_j.mul_const ε)).symm
        rw [integral_mul_const] at hadd
        exact hadd.trans (setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
          change (t - s) ^ (α - 1) * φ s + (t - s) ^ (α - 1) * ε = _; ring)
      rw [hlhs, hrhs]
      refine setIntegral_mono_on (hint_ker_j.mul_const _) hint_rhs measurableSet_Ioo fun s hs ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_
        (Real.rpow_pos_of_pos (sub_pos.mpr (hsub_at hs).2) _).le
      have hdist : dist (τ (j + 1)) s < δ₂ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.2)]
        linarith [hs.1, hstep_len j, hmesh.trans_le (min_le_right _ _)]
      have hlt := hδ₂ (τ (j + 1)) (hτ_mem_at (j + 1) (Nat.succ_le_of_lt hj_lt)) s
        (Ioo_subset_Icc_self (hsub_at hs)) hdist
      rw [Real.dist_eq] at hlt
      linarith [le_abs_self (φ (τ (j + 1)) - φ s)]
    have hcalc : A * ε * μ (closedBall (0 : E) 1) + A * ε = η := by
      dsimp only [ε, denom]; field_simp [hdenom_pos.ne']
    linarith

/-- Induced measure of non-compactness on `C(Set.Icc a b, E)` constructed from a measure of
non-compactness `μ` in `E`:
`M(X) = (⨅ ε > 0, modulusSup X ε) + sSup {μ(X(t)) | t ∈ [a, b]}`. -/
noncomputable def continuousMapMNC {E : Type*} [SeminormedAddCommGroup E]
    (a b : ℝ) (μ : Set E → ℝ) (X : Set C(Set.Icc a b, E)) : ℝ :=
  (⨅ ε : {ε : ℝ // 0 < ε}, modulusSup X ε.1) +
    sSup (range fun t : Icc a b ↦ μ (evalSlice X t))

/-- Definitional unfolding of `continuousMapMNC`. -/
lemma continuousMapMNC_def {E : Type*} [SeminormedAddCommGroup E]
    (a b : ℝ) (μ : Set E → ℝ) (X : Set C(Set.Icc a b, E)) :
    continuousMapMNC a b μ X =
      (⨅ ε : {ε : ℝ // 0 < ε}, modulusSup X ε.1) +
        sSup (range fun t : Icc a b ↦ μ (evalSlice X t)) :=
  rfl

/-- As `ε → 0⁺`, `modulusSup X ε` converges monotonically to
`⨅ ε : {ε : ℝ // 0 < ε}, modulusSup X ε.1`. -/
theorem tendsto_modulusSup_nhdsGT_zero {E : Type*} [SeminormedAddCommGroup E] {a b : ℝ}
    (hab : a ≤ b) {X : Set C(Set.Icc a b, E)} (hX : IsNonemptyBounded X) :
    Tendsto (modulusSup X) (𝓝[>] 0) (𝓝 (⨅ ε : {ε : ℝ // 0 < ε}, modulusSup X ε.1)) := by
  have hbdd : BddBelow (range fun ε : {ε : ℝ // 0 < ε} ↦ modulusSup X ε.1) :=
    ⟨0, by rintro _ ⟨ε, rfl⟩; exact modulusSup_nonneg X ε.1⟩
  let _ : Nonempty {ε : ℝ // 0 < ε} := ⟨⟨1, one_pos⟩⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨ε₀, hε₀_lt⟩ := exists_lt_of_ciInf_lt
    (lt_add_of_pos_right (⨅ ε : {ε : ℝ // 0 < ε}, modulusSup X ε.1) hη)
  refine ⟨ε₀.1, ε₀.2, fun δ hδ_gt hδ_dist ↦ ?_⟩
  have hδ_pos : 0 < δ := mem_Ioi.mp hδ_gt
  rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos] at hδ_dist
  have hlo : (⨅ ε : {ε : ℝ // 0 < ε}, modulusSup X ε.1) ≤ modulusSup X δ :=
    ciInf_le hbdd ⟨δ, hδ_pos⟩
  have hhi : modulusSup X δ ≤ modulusSup X ε₀.1 :=
    modulusSup_mono_right hab hX hδ_pos.le hδ_dist.le
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

private lemma bddAbove_range_measure_evalSlice {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Set E → ℝ} (hμ : IsMeasureOfNoncompactness μ) {a b : ℝ}
    {X : Set C(Set.Icc a b, E)} (hX : IsNonemptyBounded X) :
    BddAbove (range fun t : Icc a b ↦ μ (evalSlice X t)) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hX.2
  refine ⟨μ (closedBall (0 : E) (max R 0)), ?_⟩
  rintro _ ⟨t, rfl⟩
  refine hμ.mono (hX.evalSlice t) (isNonemptyBounded_closedBall 0 (le_max_right R 0)) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact mem_closedBall_zero_iff.mpr
    ((ContinuousMap.norm_coe_le_norm x t).trans ((hR x hx).trans (le_max_left R 0)))

private lemma forall_eventually_infDist_lt_of_antitone_measure_tendsto_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Set E → ℝ}
    (hμ : IsMeasureOfNoncompactness μ) (Y : ℕ → Set E) (hanti : Antitone Y)
    (hY : ∀ k, IsClosed (Y k) ∧ IsNonemptyBounded (Y k))
    (hlim : Tendsto (fun k ↦ μ (Y k)) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ y ∈ Y k, infDist y (⋂ m, Y m) < δ := by
  set Yinf : Set E := ⋂ m, Y m
  by_contra hcontra
  push Not at hcontra
  let Z : ℕ → Set E := fun k ↦ {y ∈ Y k | δ ≤ infDist y Yinf}
  have hZ_sub : ∀ k, Z k ⊆ Y k := fun k _ hy ↦ hy.1
  have hZ_anti : Antitone Z := fun i j hij _ hy ↦ ⟨hanti hij hy.1, hy.2⟩
  have hZ_ne : ∀ k, (Z k).Nonempty := fun k ↦ by
    obtain ⟨m, hkm, y, hyY, hyδ⟩ := hcontra k
    exact ⟨y, hanti hkm hyY, hyδ⟩
  have hZ_cl_bdd : ∀ k, IsClosed (Z k) ∧ IsNonemptyBounded (Z k) := fun k ↦ by
    have hcl : IsClosed (Z k) :=
      (hY k).1.inter (isClosed_le continuous_const (continuous_infDist_pt Yinf))
    exact ⟨hcl, hZ_ne k, (hY k).2.2.subset (hZ_sub k)⟩
  have hZ_lim : Tendsto (fun k ↦ μ (Z k)) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ hμ.nonneg (hZ_cl_bdd k).2)
      (fun k ↦ hμ.mono (hZ_cl_bdd k).2 (hY k).2 (hZ_sub k)) hlim
  obtain ⟨⟨z, hz⟩, -, -⟩ := hμ.cantor_iInter_nat Z hZ_anti hZ_cl_bdd hZ_lim
  have hz_Yinf : z ∈ Yinf := mem_iInter.mpr fun m ↦ (mem_iInter.mp hz m).1
  have hz_ge : δ ≤ infDist z Yinf := (mem_iInter.mp hz 0).2
  rw [infDist_zero_of_mem hz_Yinf] at hz_ge
  linarith

private lemma continuousMapMNC_nonneg_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (hab : a ≤ b)
    {μ : Set E → ℝ} (hμ : IsMeasureOfNoncompactness μ)
    {X : Set C(Set.Icc a b, E)} (hX : IsNonemptyBounded X) :
    0 ≤ continuousMapMNC a b μ X := by
  let a₀ : Icc a b := ⟨a, le_rfl, hab⟩
  refine add_nonneg (Real.iInf_nonneg fun ε ↦ modulusSup_nonneg X ε.1) ?_
  exact (hμ.nonneg (hX.evalSlice a₀)).trans
    (le_csSup (bddAbove_range_measure_evalSlice hμ hX) (mem_range_self a₀))

private lemma continuousMapMNC_eq_zero_imp_relCompact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (hab : a ≤ b)
    {μ : Set E → ℝ} (hμ : IsMeasureOfNoncompactness μ)
    {X : Set C(Set.Icc a b, E)} (hX : IsNonemptyBounded X)
    (hM0 : continuousMapMNC a b μ X = 0) :
    IsNonemptyRelCompact X := by
  let a₀ : Icc a b := ⟨a, le_rfl, hab⟩
  let _ : Nonempty {ε : ℝ // 0 < ε} := ⟨⟨1, one_pos⟩⟩
  have hmod_nn : 0 ≤ ⨅ ε : {ε : ℝ // 0 < ε}, modulusSup X ε.1 :=
    Real.iInf_nonneg fun ε ↦ modulusSup_nonneg X ε.1
  have hsup_nn : 0 ≤ sSup (range fun t : Icc a b ↦ μ (evalSlice X t)) :=
    (hμ.nonneg (hX.evalSlice a₀)).trans
      (le_csSup (bddAbove_range_measure_evalSlice hμ hX) (mem_range_self a₀))
  rw [continuousMapMNC_def] at hM0
  have hmod0 : (⨅ ε : {ε : ℝ // 0 < ε}, modulusSup X ε.1) = 0 := by linarith
  have hsup0 : sSup (range fun t : Icc a b ↦ μ (evalSlice X t)) = 0 := by linarith
  have hequi : Equicontinuous (fun (x : X) (t : Icc a b) ↦ (x : C(Set.Icc a b, E)) t) := by
    refine UniformEquicontinuous.equicontinuous ?_
    rw [Metric.uniformEquicontinuous_iff]
    intro η hη
    obtain ⟨ε₀, hε₀⟩ := exists_lt_of_ciInf_lt (by rw [hmod0]; exact half_pos hη)
    refine ⟨ε₀.1, ε₀.2, fun t s hts x ↦ ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq] at hts
    rw [dist_eq_norm]
    exact ((norm_sub_le_modulusSup hX.2 x.2 hts.le).trans_lt hε₀).trans (half_lt_self hη)
  have hpt : ∀ t : Icc a b, ∃ Q : Set E, IsCompact Q ∧ ∀ x : X, (x : C(Set.Icc a b, E)) t ∈ Q :=
    fun t ↦ by
      have ht_le : μ (evalSlice X t) ≤ 0 :=
        (le_csSup (bddAbove_range_measure_evalSlice hμ hX) (mem_range_self t)).trans_eq hsup0
      have ht0 : μ (evalSlice X t) = 0 := le_antisymm ht_le (hμ.nonneg (hX.evalSlice t))
      have hrel := hμ.ker_subset_relCompact (hX.evalSlice t) ht0
      exact ⟨closure (evalSlice X t), hrel.2, fun x ↦ subset_closure ⟨x.1, x.2, rfl⟩⟩
  have hcomp := ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi hpt
  rw [Subtype.range_coe] at hcomp
  exact ⟨hX.1, hcomp⟩

/-- **Induced measure of non-compactness on `C(Set.Icc a b, E)`**: for a real Banach space `E`,
`a ≤ b`, and any measure of non-compactness `μ` in `E`, `continuousMapMNC a b μ` is a measure of
non-compactness in `C(Set.Icc a b, E)`. -/
theorem isMeasureOfNoncompactness_continuousMapMNC {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a ≤ b)
    {μ : Set E → ℝ} (hμ : IsMeasureOfNoncompactness μ) :
    IsMeasureOfNoncompactness (continuousMapMNC a b μ) := by
  let a₀ : Icc a b := ⟨a, le_rfl, hab⟩
  let _ : Nonempty (Icc a b) := ⟨a₀⟩
  let _ : Nonempty {ε : ℝ // 0 < ε} := ⟨⟨1, one_pos⟩⟩
  have hbdd_mod : ∀ X : Set C(Set.Icc a b, E),
      BddBelow (range fun ε : {ε : ℝ // 0 < ε} ↦ modulusSup X ε.1) := fun X ↦
    ⟨0, by rintro _ ⟨ε, rfl⟩; exact modulusSup_nonneg X ε.1⟩
  have hmono_M : ∀ {X Y : Set C(Set.Icc a b, E)},
      IsNonemptyBounded X → IsNonemptyBounded Y → X ⊆ Y →
        continuousMapMNC a b μ X ≤ continuousMapMNC a b μ Y :=
    fun {X Y} hX hY hXY ↦ add_le_add
      (ciInf_mono (hbdd_mod X) fun ε ↦ modulusSup_mono_left hab hX.1 hY.2 hXY ε.2.le)
      (csSup_le (range_nonempty _) <| by
        rintro _ ⟨t, rfl⟩
        exact (hμ.mono (hX.evalSlice t) (hY.evalSlice t) (image_mono hXY)).trans
          (le_csSup (bddAbove_range_measure_evalSlice hμ hY) (mem_range_self t)))
  refine
    { nonneg := fun {X} hX ↦ continuousMapMNC_nonneg_aux hab hμ hX
      ker_nonempty := ?_
      ker_subset_relCompact := fun {X} hX h0 ↦ continuousMapMNC_eq_zero_imp_relCompact hab hμ hX h0
      map_closure := fun {X} hX ↦ ?_
      mono := fun {X Y} hX hY hXY ↦ hmono_M hX hY hXY
      map_convexHull := fun {X} hX ↦ ?_
      map_convex_comb := fun {X Y} hX hY {c} hc ↦ ?_
      cantor_sInter := fun {ℱ} hℱ_ne hℱ htot hε ↦ ?_ }
  · obtain ⟨Z, hZ_bdd, hZ0⟩ := hμ.ker_nonempty
    let K : Set C(Set.Icc a b, E) := (ContinuousMap.const (Icc a b)) '' Z
    have hK_bdd : IsNonemptyBounded K := by
      refine ⟨hZ_bdd.1.image _, ?_⟩
      have hlip : LipschitzWith 1 (ContinuousMap.const (Icc a b) : E → C(Set.Icc a b, E)) :=
        LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
          rw [NNReal.coe_one, one_mul]
          exact (ContinuousMap.dist_le dist_nonneg).mpr fun _ ↦ le_rfl
      exact hlip.isBounded_image hZ_bdd.2
    have hK_mod0 : ∀ ε : {ε : ℝ // 0 < ε}, modulusSup K ε.1 = 0 := fun ε ↦
      le_antisymm
        (modulusSup_le hab hK_bdd.1 ε.2.le <| by rintro _ ⟨z, -, rfl⟩ _ _ -; simp)
        (modulusSup_nonneg K ε.1)
    have hK_slice : ∀ t : Icc a b, evalSlice K t = Z := fun t ↦ by
      ext y; simp [K, evalSlice_def]
    exact ⟨K, hK_bdd, by simp [continuousMapMNC_def, hK_mod0, hK_slice, hZ0]⟩
  · refine le_antisymm ?_ (hmono_M hX hX.closure subset_closure)
    refine add_le_add ?_ ?_
    · refine ciInf_mono (hbdd_mod (closure X)) fun ε ↦ ?_
      refine modulusSup_le hab hX.closure.1 ε.2.le fun x hx t s hts ↦ ?_
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      obtain ⟨y, hyX, hxy⟩ := Metric.mem_closure_iff.mp hx (δ / 2) (half_pos hδ)
      have hxt : ‖x t - y t‖ < δ / 2 := by
        rw [← dist_eq_norm]
        exact (ContinuousMap.dist_apply_le_dist (f := x) (g := y) t).trans_lt hxy
      have hxs : ‖x s - y s‖ < δ / 2 := by
        rw [← dist_eq_norm]
        exact (ContinuousMap.dist_apply_le_dist (f := x) (g := y) s).trans_lt hxy
      have hy_mod := norm_sub_le_modulusSup hX.2 hyX hts
      have htri : ‖x t - x s‖ ≤ ‖x t - y t‖ + ‖y t - y s‖ + ‖y s - x s‖ := by
        calc
          ‖x t - x s‖ = ‖(x t - y t) + (y t - y s) + (y s - x s)‖ := by congr 1; abel
          _ ≤ ‖(x t - y t) + (y t - y s)‖ + ‖y s - x s‖ := norm_add_le _ _
          _ ≤ ‖x t - y t‖ + ‖y t - y s‖ + ‖y s - x s‖ := add_le_add (norm_add_le _ _) le_rfl
      rw [norm_sub_rev (y s) (x s)] at htri
      linarith
    · refine csSup_le (range_nonempty _) ?_
      rintro _ ⟨t, rfl⟩
      change μ (evalSlice (closure X) t) ≤ _
      have hsub : evalSlice (closure X) t ⊆ closure (evalSlice X t) :=
        image_closure_subset_closure_image (continuous_eval_const t)
      calc
        μ (evalSlice (closure X) t)
          ≤ μ (closure (evalSlice X t)) :=
            hμ.mono (hX.closure.evalSlice t) (hX.evalSlice t).closure hsub
        _ = μ (evalSlice X t) := hμ.map_closure (hX.evalSlice t)
        _ ≤ sSup (range fun s : Icc a b ↦ μ (evalSlice X s)) :=
            le_csSup (bddAbove_range_measure_evalSlice hμ hX) (mem_range_self t)
  · refine le_antisymm ?_ (hmono_M hX hX.convexHull (subset_convexHull ℝ X))
    refine add_le_add ?_ ?_
    · refine ciInf_mono (hbdd_mod (convexHull ℝ X)) fun ε ↦ ?_
      refine modulusSup_le hab hX.convexHull.1 ε.2.le fun x hx t s hts ↦ ?_
      let S : Set C(Set.Icc a b, E) := {u | ‖u t - u s‖ ≤ modulusSup X ε.1}
      have hS_conv : Convex ℝ S := by
        intro u hu v hv p q hp hq hpq
        change ‖(p • u + q • v) t - (p • u + q • v) s‖ ≤ modulusSup X ε.1
        have heq : (p • u + q • v) t - (p • u + q • v) s =
            p • (u t - u s) + q • (v t - v s) := by
          simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply]; module
        rw [heq]
        calc
          ‖p • (u t - u s) + q • (v t - v s)‖
            ≤ ‖p • (u t - u s)‖ + ‖q • (v t - v s)‖ := norm_add_le _ _
          _ = p * ‖u t - u s‖ + q * ‖v t - v s‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg hp, abs_of_nonneg hq]
          _ ≤ p * modulusSup X ε.1 + q * modulusSup X ε.1 :=
            add_le_add (mul_le_mul_of_nonneg_left hu hp) (mul_le_mul_of_nonneg_left hv hq)
          _ = modulusSup X ε.1 := by linear_combination modulusSup X ε.1 * hpq
      exact convexHull_min (fun u hu ↦ norm_sub_le_modulusSup hX.2 hu hts) hS_conv hx
    · refine csSup_le (range_nonempty _) ?_
      rintro _ ⟨t, rfl⟩
      change μ (evalSlice (convexHull ℝ X) t) ≤ _
      let ev_lin : C(Set.Icc a b, E) →ₗ[ℝ] E :=
        { toFun := fun u ↦ u t, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have himg : evalSlice (convexHull ℝ X) t = convexHull ℝ (evalSlice X t) :=
        ev_lin.image_convexHull X
      rw [himg, hμ.map_convexHull (hX.evalSlice t)]
      exact le_csSup (bddAbove_range_measure_evalSlice hμ hX) (mem_range_self t)
  · have hcomb_mod : ∀ ε : {ε : ℝ // 0 < ε},
        modulusSup (c • X + (1 - c) • Y) ε.1 ≤
          c * modulusSup X ε.1 + (1 - c) * modulusSup Y ε.1 := fun ε ↦ by
      refine modulusSup_le hab ((hX.smul c).add (hY.smul (1 - c))).1 ε.2.le ?_
      rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩ t s hts
      have heq : (c • x + (1 - c) • y) t - (c • x + (1 - c) • y) s =
          c • (x t - x s) + (1 - c) • (y t - y s) := by
        simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply]; module
      rw [heq]
      calc
        ‖c • (x t - x s) + (1 - c) • (y t - y s)‖
          ≤ ‖c • (x t - x s)‖ + ‖(1 - c) • (y t - y s)‖ := norm_add_le _ _
        _ = c * ‖x t - x s‖ + (1 - c) * ‖y t - y s‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg hc.1, abs_of_nonneg (sub_nonneg.mpr hc.2)]
        _ ≤ c * modulusSup X ε.1 + (1 - c) * modulusSup Y ε.1 :=
          add_le_add
            (mul_le_mul_of_nonneg_left (norm_sub_le_modulusSup hX.2 hx hts) hc.1)
            (mul_le_mul_of_nonneg_left (norm_sub_le_modulusSup hY.2 hy hts)
              (sub_nonneg.mpr hc.2))
    have hinf_le : (⨅ ε : {ε : ℝ // 0 < ε}, modulusSup (c • X + (1 - c) • Y) ε.1) ≤
        c * (⨅ ε : {ε : ℝ // 0 < ε}, modulusSup X ε.1) +
          (1 - c) * (⨅ ε : {ε : ℝ // 0 < ε}, modulusSup Y ε.1) := by
      refine le_of_forall_pos_le_add fun η hη ↦ ?_
      obtain ⟨ε₁, hε₁⟩ := exists_lt_of_ciInf_lt
        (lt_add_of_pos_right (⨅ ε : {ε : ℝ // 0 < ε}, modulusSup X ε.1) (half_pos hη))
      obtain ⟨ε₂, hε₂⟩ := exists_lt_of_ciInf_lt
        (lt_add_of_pos_right (⨅ ε : {ε : ℝ // 0 < ε}, modulusSup Y ε.1) (half_pos hη))
      let ε₀ : {ε : ℝ // 0 < ε} := ⟨min ε₁.1 ε₂.1, lt_min ε₁.2 ε₂.2⟩
      have hX₀ := (modulusSup_mono_right hab hX ε₀.2.le (min_le_left _ _)).trans hε₁.le
      have hY₀ := (modulusSup_mono_right hab hY ε₀.2.le (min_le_right _ _)).trans hε₂.le
      have hle := (ciInf_le (hbdd_mod _) ε₀).trans (hcomb_mod ε₀)
      have hlin : c * modulusSup X ε₀.1 + (1 - c) * modulusSup Y ε₀.1 ≤
          c * ((⨅ ε : {ε : ℝ // 0 < ε}, modulusSup X ε.1) + η / 2) +
            (1 - c) * ((⨅ ε : {ε : ℝ // 0 < ε}, modulusSup Y ε.1) + η / 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hX₀ hc.1)
          (mul_le_mul_of_nonneg_left hY₀ (sub_nonneg.mpr hc.2))
      linarith
    have hsup_le :
        sSup (range fun t : Icc a b ↦ μ (evalSlice (c • X + (1 - c) • Y) t)) ≤
          c * sSup (range fun t : Icc a b ↦ μ (evalSlice X t)) +
            (1 - c) * sSup (range fun t : Icc a b ↦ μ (evalSlice Y t)) := by
      refine csSup_le (range_nonempty _) ?_
      rintro _ ⟨t, rfl⟩
      change μ (evalSlice (c • X + (1 - c) • Y) t) ≤ _
      have hslice_eq : evalSlice (c • X + (1 - c) • Y) t =
          c • evalSlice X t + (1 - c) • evalSlice Y t := by
        ext z
        simp only [evalSlice_def, mem_image, Set.mem_add]
        constructor
        · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
          exact ⟨c • x t, ⟨x t, ⟨x, hx, rfl⟩, rfl⟩, (1 - c) • y t,
            ⟨y t, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, _, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
          exact ⟨c • x + (1 - c) • y, ⟨c • x, ⟨x, hx, rfl⟩, (1 - c) • y,
            ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      rw [hslice_eq]
      exact (hμ.map_convex_comb (hX.evalSlice t) (hY.evalSlice t) hc).trans
        (add_le_add
          (mul_le_mul_of_nonneg_left
            (le_csSup (bddAbove_range_measure_evalSlice hμ hX) (mem_range_self t)) hc.1)
          (mul_le_mul_of_nonneg_left
            (le_csSup (bddAbove_range_measure_evalSlice hμ hY) (mem_range_self t))
            (sub_nonneg.mpr hc.2)))
    rw [continuousMapMNC_def, continuousMapMNC_def, continuousMapMNC_def]
    linarith
  · have hM_nn : ∀ Z ∈ ℱ, 0 ≤ continuousMapMNC a b μ Z := fun Z hZ ↦
      continuousMapMNC_nonneg_aux hab hμ (hℱ Z hZ).2
    have hsInter_ne : (⋂₀ ℱ).Nonempty := by
      by_cases hex0 : ∃ A ∈ ℱ, continuousMapMNC a b μ A = 0
      · obtain ⟨A, hAℱ, hA0⟩ := hex0
        have hrel := continuousMapMNC_eq_zero_imp_relCompact hab hμ (hℱ A hAℱ).2 hA0
        have hA_comp : IsCompact A := by
          rw [isNonemptyRelCompact_iff, (hℱ A hAℱ).1.closure_eq] at hrel
          exact hrel.2
        exact cantor_sInter_of_compact_member
          (fun Z hZ ↦ ⟨(hℱ Z hZ).1, (hℱ Z hZ).2.1⟩) htot hAℱ hA_comp
      · push Not at hex0
        have hpos : ∀ Z ∈ ℱ, 0 < continuousMapMNC a b μ Z := fun Z hZ ↦
          lt_of_le_of_ne (hM_nn Z hZ) (Ne.symm (hex0 Z hZ))
        obtain ⟨A, hAℱ, hanti, hA_le, hsInter_eq⟩ := exists_antitone_chain_sInter_eq hpos
          (fun hX hY hXY ↦ hmono_M (hℱ _ hX).2 (hℱ _ hY).2 hXY) htot hε
        choose x hxA using fun k : ℕ ↦ (hℱ (A k) (hAℱ k)).2.1
        have hequi_x : Equicontinuous (fun k : ℕ ↦ ⇑(x k)) := by
          refine UniformEquicontinuous.equicontinuous ?_
          rw [Metric.uniformEquicontinuous_iff]
          intro η hη
          obtain ⟨K, hK⟩ := exists_nat_one_div_lt (half_pos hη)
          have hAK_bdd : IsNonemptyBounded (A K) := (hℱ (A K) (hAℱ K)).2
          have hmod_le_AK : (⨅ ε : {ε : ℝ // 0 < ε}, modulusSup (A K) ε.1) ≤
              continuousMapMNC a b μ (A K) := by
            have hsup_nn : 0 ≤ sSup (range fun t : Icc a b ↦ μ (evalSlice (A K) t)) :=
              (hμ.nonneg (hAK_bdd.evalSlice a₀)).trans
                (le_csSup (bddAbove_range_measure_evalSlice hμ hAK_bdd) (mem_range_self a₀))
            rw [continuousMapMNC_def]; linarith
          obtain ⟨ε₁, hε₁⟩ := exists_lt_of_ciInf_lt ((hmod_le_AK.trans (hA_le K)).trans_lt hK)
          let S_fin : Finset ℕ := Finset.range K
          have hhead_equi : UniformEquicontinuous
              (fun (j : S_fin) (t : Icc a b) ↦ x j.1 t) := by
            refine CompactSpace.uniformEquicontinuous_of_equicontinuous fun t₀ ↦ ?_
            rw [Metric.equicontinuousAt_iff_right]
            intro r hr
            have hev : ∀ᶠ t in 𝓝 t₀, ∀ j ∈ (S_fin : Set ℕ), dist (x j t₀) (x j t) < r :=
              S_fin.finite_toSet.eventually_all.mpr fun j _ ↦
                (Metric.continuousAt_iff'.mp ((x j).continuous.continuousAt (x := t₀)) r hr).mono
                  fun _ h ↦ by rwa [dist_comm]
            exact hev.mono fun t ht j ↦ ht j.1 j.2
          rw [Metric.uniformEquicontinuous_iff] at hhead_equi
          obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hhead_equi η hη
          refine ⟨min ε₁.1 δ₂, lt_min ε₁.2 hδ₂_pos, fun t s hts k ↦ ?_⟩
          rcases lt_or_ge k K with hkK | hKk
          · exact hδ₂ t s (hts.trans_le (min_le_right _ _)) ⟨k, Finset.mem_range.mpr hkK⟩
          · have hx_in : x k ∈ A K := hanti hKk (hxA k)
            have hts_le : |t.1 - s.1| ≤ ε₁.1 := by
              rw [Subtype.dist_eq, Real.dist_eq] at hts
              exact (hts.trans_le (min_le_left _ _)).le
            rw [dist_eq_norm]
            exact ((norm_sub_le_modulusSup hAK_bdd.2 hx_in hts_le).trans_lt hε₁).trans
              (half_lt_self hη)
        have hpt_x : ∀ t : Icc a b, ∃ Q : Set E, IsCompact Q ∧ ∀ k : ℕ, x k t ∈ Q := fun t ↦ by
          let Y : ℕ → Set E := fun k ↦ closure (evalSlice (A k) t)
          have hY_anti : Antitone Y := fun i j hij ↦ closure_mono (image_mono (hanti hij))
          have hY_cl_bdd : ∀ k, IsClosed (Y k) ∧ IsNonemptyBounded (Y k) := fun k ↦
            ⟨isClosed_closure, ((hℱ (A k) (hAℱ k)).2.evalSlice t).closure⟩
          have hY_lim : Tendsto (fun k ↦ μ (Y k)) atTop (𝓝 0) := by
            refine squeeze_zero (fun k ↦ hμ.nonneg (hY_cl_bdd k).2) (fun k ↦ ?_)
              tendsto_one_div_add_atTop_nhds_zero_nat
            have hAK_bdd := (hℱ (A k) (hAℱ k)).2
            rw [hμ.map_closure (hAK_bdd.evalSlice t)]
            have hle_sup : μ (evalSlice (A k) t) ≤ continuousMapMNC a b μ (A k) := by
              have hmod_nn := Real.iInf_nonneg fun ε : {ε : ℝ // 0 < ε} ↦
                modulusSup_nonneg (A k) ε.1
              have hle_sSup := le_csSup (bddAbove_range_measure_evalSlice hμ hAK_bdd)
                (mem_range_self t)
              rw [continuousMapMNC_def]; linarith
            exact hle_sup.trans (hA_le k)
          obtain ⟨hYinf_ne, -, hYinf_comp⟩ := hμ.cantor_iInter_nat Y hY_anti hY_cl_bdd hY_lim
          have htb : TotallyBounded (range fun k : ℕ ↦ x k t) := by
            rw [totallyBounded_iff_hasFiniteEpsNet]
            intro r hr
            obtain ⟨S_net, hS_fin, hS_net⟩ :=
              totallyBounded_iff_hasFiniteEpsNet.mp hYinf_comp.totallyBounded
                (r / 2) (half_pos hr)
            obtain ⟨K, hK⟩ := forall_eventually_infDist_lt_of_antitone_measure_tendsto_zero
              hμ Y hY_anti hY_cl_bdd hY_lim (half_pos hr)
            let headPts : Set E := (fun k : ℕ ↦ x k t) '' (Finset.range K : Set ℕ)
            refine ⟨S_net ∪ headPts, hS_fin.union ((Finset.finite_toSet _).image _), ?_⟩
            rintro _ ⟨k, rfl⟩
            rcases lt_or_ge k K with hkK | hKk
            · exact ⟨x k t, Or.inr ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr hkK), rfl⟩,
                by simpa only [dist_self] using hr⟩
            · obtain ⟨y, hy_inf, hxy_lt⟩ := (infDist_lt_iff hYinf_ne).mp
                (hK k hKk (x k t) (subset_closure ⟨x k, hxA k, rfl⟩))
              obtain ⟨s, hs_net, hys_lt⟩ := hS_net y hy_inf
              exact ⟨s, Or.inl hs_net, (dist_triangle (x k t) y s).trans_lt (by linarith)⟩
          exact ⟨closure (range fun k : ℕ ↦ x k t),
            htb.closure.isCompact_of_isClosed isClosed_closure,
            fun k ↦ subset_closure (mem_range_self k)⟩
        have hcomp_x := ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi_x hpt_x
        obtain ⟨z, -, φ, hφ, hlim⟩ :=
          hcomp_x.tendsto_subseq fun k ↦ subset_closure (mem_range_self k)
        rw [hsInter_eq]
        refine ⟨z, mem_iInter.mpr fun k ↦ (hℱ (A k) (hAℱ k)).1.mem_of_tendsto hlim ?_⟩
        filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop k] with m hm
        exact hanti hm (hxA (φ m))
    obtain ⟨B₀, hB₀ℱ⟩ := hℱ_ne
    have hsInter_bdd : IsNonemptyBounded (⋂₀ ℱ) :=
      ⟨hsInter_ne, (hℱ B₀ hB₀ℱ).2.2.subset (sInter_subset_of_mem hB₀ℱ)⟩
    refine ⟨hsInter_ne, le_antisymm ?_ (continuousMapMNC_nonneg_aux hab hμ hsInter_bdd)⟩
    refine le_of_forall_pos_le_add fun ε hε_pos ↦ ?_
    rw [zero_add]
    obtain ⟨Y, hYℱ, hYε⟩ := hε ε hε_pos
    exact (hmono_M hsInter_bdd (hℱ Y hYℱ).2 (sInter_subset_of_mem hYℱ)).trans hYε

end ContinuousMapNoncompactness

/-! ### Kamke Functions of Order $\alpha$ -/

section KamkeFunctions

/-- **Kamke function of order `α` on `[a, b]`**: a nonnegative comparison function
`w : ℝ × ℝ → ℝ` on `[a, b] × [0, ∞)` that is continuous on `[a, b] × [0, ∞)`, satisfies
`w (t, 0) = 0` for all `t ∈ [a, b]`, and admits `u ≡ 0` as the sole nonnegative continuous
subsolution of the singular-kernel Volterra inequality
`u t ≤ (Γ α)⁻¹ * ∫ s in Ioo a t, (t - s)^(α - 1) * w (s, u s)` on `[a, b]` satisfying
`lim_{t → a⁺} u t / (t - a)^α = 0`. -/
structure IsKamkeFunction (α a b : ℝ) (w : ℝ × ℝ → ℝ) : Prop where
  /-- Nonnegativity of `w (t, s)` on `[a, b] × [0, ∞)`. -/
  nonneg : ∀ t ∈ Icc a b, ∀ s : ℝ, 0 ≤ s → 0 ≤ w (t, s)
  /-- Continuity of `w` on `[a, b] × [0, ∞)`. -/
  continuousOn : ContinuousOn w (Icc a b ×ˢ Ici 0)
  /-- Vanishing along `s = 0` for `t ∈ [a, b]`. -/
  zero_right : ∀ t ∈ Icc a b, w (t, 0) = 0
  /-- Uniqueness of the zero subsolution under the fractional initial-rate condition. -/
  eq_zero_of_subsolution :
    ∀ u : ℝ → ℝ, ContinuousOn u (Icc a b) →
      (∀ t ∈ Icc a b, 0 ≤ u t) →
      (∀ t ∈ Icc a b,
        u t ≤ (Real.Gamma α)⁻¹ * ∫ s in Ioo a t, (t - s) ^ (α - 1) * w (s, u s)) →
      Tendsto (fun t ↦ u t / (t - a) ^ α) (𝓝[Ioc a b] a) (𝓝 0) →
      ∀ t ∈ Icc a b, u t = 0

/-- **Subinterval restriction of a Kamke function**: if `0 < α`, `a < b`, `b ≤ b'`, and `w` is a
Kamke function of order `α` on `[a, b']`, then `w` is also a Kamke function of order `α` on the
subinterval `[a, b]`. -/
theorem IsKamkeFunction.mono_right {α a b b' : ℝ} {w : ℝ × ℝ → ℝ}
    (hα : 0 < α) (hab : a < b) (hbb' : b ≤ b') (hw : IsKamkeFunction α a b' w) :
    IsKamkeFunction α a b w where
  nonneg t ht := hw.nonneg t (Icc_subset_Icc_right hbb' ht)
  continuousOn := hw.continuousOn.mono (Set.prod_mono (Icc_subset_Icc_right hbb') Subset.rfl)
  zero_right t ht := hw.zero_right t (Icc_subset_Icc_right hbb' ht)
  eq_zero_of_subsolution v hv_cont hv_nn hv_sub hv_lim := by
    have hab' : a ≤ b' := hab.le.trans hbb'
    have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
    let ψ_ext : ℝ → ℝ := fun s ↦ w (min s b, v (min s b))
    have hmin_mem : ∀ s ∈ Icc a b', min s b ∈ Icc a b := fun s hs ↦
      ⟨le_min hs.1 hab.le, min_le_right s b⟩
    have hmin_cont : ContinuousOn (fun s : ℝ ↦ min s b) (Icc a b') :=
      (continuous_id.min continuous_const).continuousOn
    have hψ_cont : ContinuousOn ψ_ext (Icc a b') :=
      hw.continuousOn.comp (hmin_cont.prodMk (hv_cont.comp hmin_cont hmin_mem)) fun s hs ↦
        ⟨Icc_subset_Icc_right hbb' (hmin_mem s hs), hv_nn _ (hmin_mem s hs)⟩
    have hψ_nn : ∀ s ∈ Icc a b, 0 ≤ w (s, v s) := fun s hs ↦
      hw.nonneg s (Icc_subset_Icc_right hbb' hs) (v s) (hv_nn s hs)
    let g : ℝ → ℝ := fun t ↦
      riemannLiouvilleIntegral α a ψ_ext t - ψ_ext b * (t - b) ^ α / Real.Gamma (α + 1)
    have hg_cont : ContinuousOn g (Icc b b') := by
      have h1 := (continuousOn_riemannLiouvilleIntegral hα hab' hψ_cont).mono
        (Icc_subset_Icc_left hab.le)
      have h2 : ContinuousOn
          (fun t : ℝ ↦ ψ_ext b * (t - b) ^ α / Real.Gamma (α + 1)) (Icc b b') :=
        ((ContinuousOn.const_mul
          ((continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr hα.le) _).div_const
          _)
      exact h1.sub h2
    have hg_eq_trunc : ∀ t ∈ Icc b b',
        g t = (Real.Gamma α)⁻¹ * ∫ s in Ioo a b, (t - s) ^ (α - 1) * w (s, v s) := fun t ht ↦ by
      have hint_all : IntegrableOn
          (fun s : ℝ ↦ ((t - s) ^ (α - 1) / Real.Gamma α) * ψ_ext s) (Ioo a t) :=
        riemannLiouvilleIntegrable_iff.mp
          (ContinuousOn.riemannLiouvilleIntegrable hα (hψ_cont.mono (Icc_subset_Icc_right ht.2)))
      have hsplit : riemannLiouvilleIntegral α a ψ_ext t =
          (∫ s in Ioo a b, ((t - s) ^ (α - 1) / Real.Gamma α) * ψ_ext s) +
            ∫ s in Ioo b t, ((t - s) ^ (α - 1) / Real.Gamma α) * ψ_ext s := by
        rw [riemannLiouvilleIntegral_def]
        simp_rw [smul_eq_mul]
        rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
          ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (hab.le.trans ht.1),
          ← intervalIntegral.integral_of_le hab.le,
          ← intervalIntegral.integral_of_le ht.1]
        exact (intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr
            (hint_all.mono_set (Ioo_subset_Ioo_right ht.1)))
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
            (hint_all.mono_set (Ioo_subset_Ioo_left hab.le)))).symm
      have hleft : (∫ s in Ioo a b, ((t - s) ^ (α - 1) / Real.Gamma α) * ψ_ext s) =
          (Real.Gamma α)⁻¹ * ∫ s in Ioo a b, (t - s) ^ (α - 1) * w (s, v s) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          dsimp only [ψ_ext]; rw [min_eq_left hs.2.le]; ring
      have hright : (∫ s in Ioo b t, ((t - s) ^ (α - 1) / Real.Gamma α) * ψ_ext s) =
          ψ_ext b * (t - b) ^ α / Real.Gamma (α + 1) := by
        have hconst : (∫ s in Ioo b t, ((t - s) ^ (α - 1) / Real.Gamma α) * ψ_ext s) =
            (ψ_ext b / Real.Gamma α) * ∫ s in Ioo b t, (t - s) ^ (α - 1) := by
          rw [← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
            dsimp only [ψ_ext]; rw [min_eq_right hs.1.le, min_self]; ring
        rw [hconst, integral_sub_rpow_Ioo_local hα ht.1, Real.Gamma_add_one hα.ne']
        field_simp [hα.ne', hG.ne']
      dsimp only [g]
      rw [hsplit, hleft, hright, add_sub_cancel_right]
    let u : ℝ → ℝ := Set.piecewise (Iic b) v (fun t ↦ min (v b) (g t))
    have hub : min (v b) (g b) = v b :=
      min_eq_left <| (hv_sub b ⟨hab.le, le_rfl⟩).trans_eq (hg_eq_trunc b ⟨le_rfl, hbb'⟩).symm
    have hu_cont : ContinuousOn u (Icc a b') := by
      have h_union : Icc a b' = Icc a b ∪ Icc b b' := (Icc_union_Icc_eq_Icc hab.le hbb').symm
      rw [h_union, continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc]
      refine ⟨hv_cont.congr fun t ht ↦ ?_,
        (((continuous_const (y := v b)).min continuous_id).comp_continuousOn hg_cont).congr ?_⟩
      · exact piecewise_eq_of_mem _ _ _ ht.2
      · intro t ht
        rcases eq_or_lt_of_le ht.1 with rfl | hbt
        · dsimp only [u, Function.comp_apply, id_eq]
          rw [piecewise_eq_of_mem (Iic b) _ _ (mem_Iic.mpr le_rfl), hub]
        · exact piecewise_eq_of_notMem _ _ _ (not_le.mpr hbt)
    have hu_nn : ∀ t ∈ Icc a b', 0 ≤ u t := fun t ht ↦ by
      dsimp only [u, piecewise]
      split_ifs with htb
      · exact hv_nn t ⟨ht.1, htb⟩
      · refine le_min (hv_nn b ⟨hab.le, le_rfl⟩) ?_
        rw [hg_eq_trunc t ⟨le_of_not_ge htb, ht.2⟩]
        refine mul_nonneg (inv_nonneg.mpr hG.le)
          (setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_)
        exact mul_nonneg (Real.rpow_pos_of_pos (by linarith [hs.2, le_of_not_ge htb]) _).le
          (hψ_nn s (Ioo_subset_Icc_self hs))
    have hu_sub : ∀ t ∈ Icc a b',
        u t ≤ (Real.Gamma α)⁻¹ * ∫ s in Ioo a t, (t - s) ^ (α - 1) * w (s, u s) := fun t ht ↦ by
      by_cases htb : t ≤ b
      · dsimp only [u]; rw [piecewise_eq_of_mem (Iic b) _ _ (mem_Iic.mpr htb)]
        have hcongr : (∫ s in Ioo a t, (t - s) ^ (α - 1) * w (s, u s)) =
            ∫ s in Ioo a t, (t - s) ^ (α - 1) * w (s, v s) :=
          setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
            dsimp only [u]; rw [piecewise_eq_of_mem (Iic b) _ _ (mem_Iic.mpr (hs.2.le.trans htb))]
        rw [hcongr]
        exact hv_sub t ⟨ht.1, htb⟩
      · have hbt : b < t := lt_of_not_ge htb
        dsimp only [u]; rw [piecewise_eq_of_notMem (Iic b) _ _ htb]
        calc
          min (v b) (g t) ≤ g t := min_le_right _ _
          _ = (Real.Gamma α)⁻¹ * ∫ s in Ioo a b, (t - s) ^ (α - 1) * w (s, u s) := by
            rw [hg_eq_trunc t ⟨hbt.le, ht.2⟩]
            congr 1
            exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
              dsimp only [u]
              rw [piecewise_eq_of_mem (Iic b) _ _ (mem_Iic.mpr hs.2.le)]
          _ ≤ (Real.Gamma α)⁻¹ * ∫ s in Ioo a t, (t - s) ^ (α - 1) * w (s, u s) := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hG.le)
            have hw_u_cont : ContinuousOn (fun s ↦ w (s, u s)) (Icc a t) :=
              hw.continuousOn.comp
                (continuousOn_id.prodMk (hu_cont.mono (Icc_subset_Icc_right ht.2)))
                fun s hs ↦ ⟨Icc_subset_Icc_right ht.2 hs, hu_nn s (Icc_subset_Icc_right ht.2 hs)⟩
            refine setIntegral_mono_set
              (integrableOn_sub_rpow_mul_of_continuousOn hα hw_u_cont) ?_
              (Eventually.of_forall (Ioo_subset_Ioo_right hbt.le))
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            exact mul_nonneg (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _).le
              (hw.nonneg s ⟨hs.1.le, hs.2.le.trans ht.2⟩ (u s)
                (hu_nn s ⟨hs.1.le, hs.2.le.trans ht.2⟩))
    have hu_lim : Tendsto (fun t ↦ u t / (t - a) ^ α) (𝓝[Ioc a b'] a) (𝓝 0) := by
      have hnhds : 𝓝[Ioc a b'] a = 𝓝[Ioc a b] a := by
        refine nhdsWithin_eq_nhdsWithin' (Iio_mem_nhds hab) ?_
        ext s; simp only [mem_inter_iff, mem_Ioc, mem_Iio]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨⟨h1, h3.le⟩, h3⟩,
          fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨⟨h1, h3.le.trans hbb'⟩, h3⟩⟩
      rw [hnhds]
      refine hv_lim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      dsimp only [u]
      rw [piecewise_eq_of_mem (Iic b) _ _ (mem_Iic.mpr hs.2)]
    have hu0 := hw.eq_zero_of_subsolution u hu_cont hu_nn hu_sub hu_lim
    intro t ht
    have h := hu0 t (Icc_subset_Icc_right hbb' ht)
    dsimp only [u] at h
    rwa [piecewise_eq_of_mem (Iic b) _ _ (mem_Iic.mpr ht.2)] at h

private lemma linear_subsolution_eq_zero {α a b L : ℝ} (hα : 0 < α) (hab : a ≤ b) (hL : 0 ≤ L)
    {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Icc a b))
    (hu_nn : ∀ t ∈ Icc a b, 0 ≤ u t)
    (hu_sub : ∀ t ∈ Icc a b, u t ≤ L * riemannLiouvilleIntegral α a u t) :
    ∀ t ∈ Icc a b, u t = 0 := by
  let _ : Nonempty (Icc a b) := ⟨⟨a, le_rfl, hab⟩⟩
  set U : ℝ := sSup (u '' Icc a b)
  have hU_bdd : BddAbove (u '' Icc a b) := (isCompact_Icc.image_of_continuousOn hu_cont).bddAbove
  have hU_nn : 0 ≤ U :=
    (hu_nn a ⟨le_rfl, hab⟩).trans (le_csSup hU_bdd (mem_image_of_mem u ⟨le_rfl, hab⟩))
  have hu_le_U : ∀ t ∈ Icc a b, u t ≤ U := fun t ht ↦
    le_csSup hU_bdd (mem_image_of_mem u ht)
  let clamp : ℝ → ℝ := fun s ↦ max a (min b s)
  have hclamp_mem : ∀ s, clamp s ∈ Icc a b := fun s ↦
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  let u_ext : ℝ → ℝ := fun s ↦ u (clamp s)
  have hu_ext_cont : ContinuousOn u_ext (Icc a b) :=
    (hu_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      hclamp_mem).continuousOn
  have hu_ext_eq : EqOn u_ext u (Icc a b) := fun s hs ↦ by
    dsimp only [u_ext, clamp]; rw [min_eq_right hs.2, max_eq_right hs.1]
  have hu_ext_le_U : ∀ s ∈ Icc a b, u_ext s ≤ U := fun s hs ↦ by
    rw [hu_ext_eq hs]; exact hu_le_U s hs
  have hu_ext_sub : ∀ t ∈ Icc a b, u_ext t ≤ L * riemannLiouvilleIntegral α a u_ext t :=
    fun t ht ↦ by
      rw [hu_ext_eq ht, riemannLiouvilleIntegral_congr fun s hs ↦
        hu_ext_eq ⟨hs.1.le, hs.2.le.trans ht.2⟩]
      exact hu_sub t ht
  have hrl_le_const : ∀ {β t : ℝ}, 0 < β → t ∈ Icc a b →
      riemannLiouvilleIntegral β a u_ext t ≤ (b - a) ^ β / Real.Gamma (β + 1) * U :=
    fun {β t} hβ ht ↦ by
      have hmono := riemannLiouvilleIntegral_mono_on hβ
        (ContinuousOn.riemannLiouvilleIntegrable hβ
          (hu_ext_cont.mono (Icc_subset_Icc_right ht.2)))
        (ContinuousOn.riemannLiouvilleIntegrable hβ continuousOn_const)
        fun s hs ↦ hu_ext_le_U s ⟨hs.1.le, hs.2.le.trans ht.2⟩
      rw [riemannLiouvilleIntegral_const hβ ht.1 U, smul_eq_mul] at hmono
      have hG1 : 0 < Real.Gamma (β + 1) := Real.Gamma_pos_of_pos (by linarith)
      have hpow_le := Real.rpow_le_rpow (sub_nonneg.mpr ht.1) (sub_le_sub_right ht.2 a) hβ.le
      exact hmono.trans (by gcongr)
  have hiter : ∀ (k : ℕ), k ≥ 1 →
      (∀ t ∈ Icc a b,
        u_ext t ≤ L ^ k * riemannLiouvilleIntegral ((k : ℝ) * α) a u_ext t) ∧
      (∀ t ∈ Icc a b,
        u_ext t ≤ U * (L * (b - a) ^ α) ^ k / Real.Gamma ((k : ℝ) * α + 1)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      simp only [Nat.cast_one, one_mul, pow_one]
      refine ⟨hu_ext_sub, fun t ht ↦ ?_⟩
      calc
        u_ext t ≤ L * riemannLiouvilleIntegral α a u_ext t := hu_ext_sub t ht
        _ ≤ L * ((b - a) ^ α / Real.Gamma (α + 1) * U) :=
          mul_le_mul_of_nonneg_left (hrl_le_const hα ht) hL
        _ = U * (L * (b - a) ^ α) / Real.Gamma (α + 1) := by ring
    | succ k hk ih =>
      have hk_pos : 0 < k := Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
      have hkα_pos : 0 < (k : ℝ) * α := mul_pos (Nat.cast_pos.mpr hk_pos) hα
      have hk1α_pos : 0 < ((k + 1 : ℕ) : ℝ) * α := by positivity
      have hstep1 : ∀ t ∈ Icc a b,
          u_ext t ≤ L ^ (k + 1) *
            riemannLiouvilleIntegral (((k + 1 : ℕ) : ℝ) * α) a u_ext t := fun t ht ↦ by
        have hrl_cont := continuousOn_riemannLiouvilleIntegral hkα_pos hab hu_ext_cont
        have hmono := riemannLiouvilleIntegral_mono_on hα
          (ContinuousOn.riemannLiouvilleIntegrable hα
            (hu_ext_cont.mono (Icc_subset_Icc_right ht.2)))
          (ContinuousOn.riemannLiouvilleIntegrable hα
            ((hrl_cont.const_smul (L ^ k)).mono (Icc_subset_Icc_right ht.2)))
          fun s hs ↦ ih.1 s ⟨hs.1.le, hs.2.le.trans ht.2⟩
        change riemannLiouvilleIntegral α a u_ext t ≤
          riemannLiouvilleIntegral α a
            ((L ^ k) • riemannLiouvilleIntegral ((k : ℝ) * α) a u_ext) t at hmono
        rw [riemannLiouvilleIntegral_const_smul, smul_eq_mul,
          riemannLiouvilleIntegral_riemannLiouvilleIntegral hα hkα_pos hu_ext_cont ht,
          show α + (k : ℝ) * α = ((k + 1 : ℕ) : ℝ) * α by push_cast; ring] at hmono
        calc
          u_ext t ≤ L * riemannLiouvilleIntegral α a u_ext t := hu_ext_sub t ht
          _ ≤ L * (L ^ k * riemannLiouvilleIntegral (((k + 1 : ℕ) : ℝ) * α) a u_ext t) :=
            mul_le_mul_of_nonneg_left hmono hL
          _ = L ^ (k + 1) * riemannLiouvilleIntegral (((k + 1 : ℕ) : ℝ) * α) a u_ext t := by
            rw [pow_succ']; ring
      refine ⟨hstep1, fun t ht ↦ ?_⟩
      have hrpow_pow : (b - a) ^ (((k + 1 : ℕ) : ℝ) * α) = ((b - a) ^ α) ^ (k + 1) := by
        rw [mul_comm, Real.rpow_mul (sub_nonneg.mpr hab), Real.rpow_natCast]
      calc
        u_ext t ≤ L ^ (k + 1) * riemannLiouvilleIntegral (((k + 1 : ℕ) : ℝ) * α) a u_ext t :=
          hstep1 t ht
        _ ≤ L ^ (k + 1) * ((b - a) ^ (((k + 1 : ℕ) : ℝ) * α) /
              Real.Gamma (((k + 1 : ℕ) : ℝ) * α + 1) * U) :=
          mul_le_mul_of_nonneg_left (hrl_le_const hk1α_pos ht) (pow_nonneg hL _)
        _ = U * (L * (b - a) ^ α) ^ (k + 1) / Real.Gamma (((k + 1 : ℕ) : ℝ) * α + 1) := by
          rw [hrpow_pow, mul_pow]; ring
  obtain ⟨p, hp⟩ := exists_nat_gt (1 / α)
  have hp_gt : 1 < (p : ℝ) * α := (div_lt_iff₀ hα).mp hp
  have hp_pos : 1 ≤ p := by
    have : 0 < (p : ℝ) := (div_pos one_pos hα).trans hp
    exact Nat.succ_le_of_lt (Nat.cast_pos.mp this)
  have hGamma_ge : ∀ m : ℕ, (Nat.factorial m : ℝ) ≤
      Real.Gamma (((m + 1) * p : ℕ) * α + 1) := fun m ↦ by
    induction m with
    | zero =>
      simp only [Nat.factorial_zero, Nat.cast_one, zero_add, one_mul]
      have hgt2 : 2 < (p : ℝ) * α + 1 := by linarith
      calc
        (1 : ℝ) = Real.Gamma 2 := Real.Gamma_two.symm
        _ ≤ Real.Gamma ((p : ℝ) * α + 1) :=
          (Real.Gamma_strictMonoOn_Ici (le_refl (2 : ℝ)) hgt2.le hgt2).le
    | succ m ih =>
      have hm_le : ((m + 1 : ℕ) : ℝ) ≤ (((m + 1) * p : ℕ) : ℝ) * α + 1 := by
        have h2 : ((m + 1 : ℕ) : ℝ) * 1 ≤ ((m + 1 : ℕ) : ℝ) * ((p : ℝ) * α) :=
          mul_le_mul_of_nonneg_left hp_gt.le (Nat.cast_nonneg _)
        push_cast at h2 ⊢; linarith
      have h2_le_lhs : (2 : ℝ) ≤ (((m + 1) * p : ℕ) : ℝ) * α + 2 := by
        have : 0 ≤ (((m + 1) * p : ℕ) : ℝ) * α := by positivity
        linarith
      have hlhs_le_rhs : (((m + 1) * p : ℕ) : ℝ) * α + 2 ≤
          (((m + 2) * p : ℕ) : ℝ) * α + 1 := by
        have hdiff : (((m + 2) * p : ℕ) : ℝ) * α - (((m + 1) * p : ℕ) : ℝ) * α = (p : ℝ) * α := by
          push_cast; ring
        linarith
      have hmono_G : Real.Gamma ((((m + 1) * p : ℕ) : ℝ) * α + 2) ≤
          Real.Gamma ((((m + 2) * p : ℕ) : ℝ) * α + 1) := by
        rcases eq_or_lt_of_le hlhs_le_rhs with heq | hlt
        · rw [heq]
        · exact (Real.Gamma_strictMonoOn_Ici h2_le_lhs (h2_le_lhs.trans hlhs_le_rhs) hlt).le
      have hpos_arg : 0 < (((m + 1) * p : ℕ) : ℝ) * α + 1 := by positivity
      calc
        (Nat.factorial (m + 1) : ℝ) = ((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        _ ≤ ((((m + 1) * p : ℕ) : ℝ) * α + 1) *
              Real.Gamma ((((m + 1) * p : ℕ) : ℝ) * α + 1) :=
          mul_le_mul hm_le ih (Nat.cast_nonneg _) hpos_arg.le
        _ = Real.Gamma ((((m + 1) * p : ℕ) : ℝ) * α + 2) := by
          rw [show (((m + 1) * p : ℕ) : ℝ) * α + 2 =
            ((((m + 1) * p : ℕ) : ℝ) * α + 1) + 1 by ring, Real.Gamma_add_one hpos_arg.ne']
        _ ≤ Real.Gamma ((((m + 2) * p : ℕ) : ℝ) * α + 1) := hmono_G
  set B : ℝ := (L * (b - a) ^ α) ^ p
  intro t ht
  refine le_antisymm ?_ (hu_nn t ht)
  have hbound_m : ∀ m : ℕ, u t ≤ (U * B) * (B ^ m / (Nat.factorial m : ℝ)) := fun m ↦ by
    have h1 := (hiter ((m + 1) * p) (Nat.mul_le_mul (Nat.succ_pos m) hp_pos)).2 t ht
    rw [hu_ext_eq ht] at h1
    have hpow_eq : (L * (b - a) ^ α) ^ ((m + 1) * p) = B * B ^ m := by
      dsimp only [B]
      rw [Nat.mul_comm (m + 1) p, pow_mul, pow_succ']
    have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    calc
      u t ≤ U * (L * (b - a) ^ α) ^ ((m + 1) * p) /
            Real.Gamma ((((m + 1) * p : ℕ) : ℝ) * α + 1) := h1
      _ ≤ U * (L * (b - a) ^ α) ^ ((m + 1) * p) / (Nat.factorial m : ℝ) :=
        div_le_div_of_nonneg_left
          (mul_nonneg hU_nn
            (pow_nonneg (mul_nonneg hL (Real.rpow_nonneg (sub_nonneg.mpr hab) α)) _))
          hfac_pos (hGamma_ge m)
      _ = (U * B) * (B ^ m / (Nat.factorial m : ℝ)) := by rw [hpow_eq]; ring
  have hlim_zero :
      Tendsto (fun m : ℕ ↦ (U * B) * (B ^ m / (Nat.factorial m : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (FloorSemiring.tendsto_pow_div_factorial_atTop B).const_mul (U * B)
  exact ge_of_tendsto' hlim_zero hbound_m

/-- **Superlinear Kamke function theorem** (nonnegative constant form): for `0 < α`, `a ≤ b`,
`0 ≤ H`, and `1 ≤ lam`, the function `w(t, s) = H * s ^ lam` is a Kamke function of order `α` on
`[a, b]`. -/
theorem isKamkeFunction_const_mul_rpow_of_nonneg {α a b H lam : ℝ}
    (hα : 0 < α) (hab : a ≤ b) (hH : 0 ≤ H) (hlam : 1 ≤ lam) :
    IsKamkeFunction α a b (fun p ↦ H * p.2 ^ lam) where
  nonneg _ _ s hs := mul_nonneg hH (Real.rpow_nonneg hs lam)
  continuousOn :=
    continuousOn_const.mul (continuousOn_snd.rpow_const fun _ _ ↦ Or.inr (by linarith))
  zero_right _ _ := by simp [Real.zero_rpow (by linarith : lam ≠ 0)]
  eq_zero_of_subsolution u hu_cont hu_nn hu_sub _ := by
    let _ : Nonempty (Icc a b) := ⟨⟨a, le_rfl, hab⟩⟩
    set U : ℝ := sSup (u '' Icc a b)
    have hU_bdd : BddAbove (u '' Icc a b) :=
      (isCompact_Icc.image_of_continuousOn hu_cont).bddAbove
    have hU_nn : 0 ≤ U :=
      (hu_nn a ⟨le_rfl, hab⟩).trans (le_csSup hU_bdd (mem_image_of_mem u ⟨le_rfl, hab⟩))
    have hu_le_U : ∀ s ∈ Icc a b, u s ≤ U := fun s hs ↦
      le_csSup hU_bdd (mem_image_of_mem u hs)
    set L : ℝ := H * U ^ (lam - 1)
    have hL_nn : 0 ≤ L := mul_nonneg hH (Real.rpow_nonneg hU_nn _)
    have hpow_le : ∀ s ∈ Icc a b, H * (u s) ^ lam ≤ L * u s := fun s hs ↦ by
      rcases eq_or_lt_of_le (hu_nn s hs) with hus0 | hus_pos
      · rw [← hus0, Real.zero_rpow (by linarith : lam ≠ 0), mul_zero, mul_zero]
      · rw [show (u s) ^ lam = (u s) ^ (lam - 1) * u s by
          rw [← Real.rpow_add_one hus_pos.ne', sub_add_cancel], ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hus_pos.le (hu_le_U s hs) (sub_nonneg.mpr hlam)) hH) hus_pos.le
    have hu_lin : ∀ t ∈ Icc a b, u t ≤ L * riemannLiouvilleIntegral α a u t := fun t ht ↦ by
      have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
      have hint_w := integrableOn_sub_rpow_mul_of_continuousOn hα
        (g := fun s ↦ H * (u s) ^ lam)
        ((continuousOn_const (c := H)).mul
          ((hu_cont.mono (Icc_subset_Icc_right ht.2)).rpow_const fun _ _ ↦ Or.inr (by linarith)))
      have hint_L := integrableOn_sub_rpow_mul_of_continuousOn hα
        (g := fun s ↦ L * u s)
        ((continuousOn_const (c := L)).mul (hu_cont.mono (Icc_subset_Icc_right ht.2)))
      have hint_mono : (∫ s in Ioo a t, (t - s) ^ (α - 1) * (H * (u s) ^ lam)) ≤
          ∫ s in Ioo a t, (t - s) ^ (α - 1) * (L * u s) :=
        setIntegral_mono_on hint_w hint_L measurableSet_Ioo fun s hs ↦
          mul_le_mul_of_nonneg_left (hpow_le s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
            (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _).le
      have hrhs_eq : (Real.Gamma α)⁻¹ * (∫ s in Ioo a t, (t - s) ^ (α - 1) * (L * u s)) =
          L * riemannLiouvilleIntegral α a u t := by
        rw [riemannLiouvilleIntegral_def, ← integral_const_mul, ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
          rw [smul_eq_mul]; ring
      exact (hu_sub t ht).trans
        ((mul_le_mul_of_nonneg_left hint_mono (inv_nonneg.mpr hG.le)).trans_eq hrhs_eq)
    exact linear_subsolution_eq_zero hα hab hL_nn hu_cont hu_nn hu_lin

/-- **Superlinear Kamke function theorem**: for `0 < α`, `a ≤ b`, `0 < H`, and `1 ≤ lam`, the
function `w(t, s) = H * s ^ lam` is a Kamke function of order `α` on `[a, b]`. -/
theorem isKamkeFunction_const_mul_rpow {α a b H lam : ℝ}
    (hα : 0 < α) (hab : a ≤ b) (hH : 0 < H) (hlam : 1 ≤ lam) :
    IsKamkeFunction α a b (fun p ↦ H * p.2 ^ lam) :=
  isKamkeFunction_const_mul_rpow_of_nonneg hα hab hH.le hlam

/-- **Variable-coefficient superlinear Kamke function**: for `0 < α`, `a ≤ b`, any continuous
nonnegative coefficient `h : ℝ → ℝ` on `[a, b]`, and `1 ≤ lam`, the function
`w(t, s) = h t * s ^ lam` is a Kamke function of order `α` on `[a, b]`. -/
theorem isKamkeFunction_mul_rpow {α a b lam : ℝ} {h : ℝ → ℝ}
    (hα : 0 < α) (hab : a ≤ b) (hh_cont : ContinuousOn h (Icc a b))
    (hh_nn : ∀ t ∈ Icc a b, 0 ≤ h t) (hlam : 1 ≤ lam) :
    IsKamkeFunction α a b (fun p ↦ h p.1 * p.2 ^ lam) where
  nonneg t ht s hs := mul_nonneg (hh_nn t ht) (Real.rpow_nonneg hs lam)
  continuousOn :=
    (hh_cont.comp (continuousOn_fst (s := Icc a b ×ˢ Ici 0)) fun _ hp ↦ hp.1).mul
      (continuousOn_snd.rpow_const fun _ _ ↦ Or.inr (by linarith))
  zero_right _ _ := by simp [Real.zero_rpow (by linarith : lam ≠ 0)]
  eq_zero_of_subsolution u hu_cont hu_nn hu_sub hu_lim := by
    let _ : Nonempty (Icc a b) := ⟨⟨a, le_rfl, hab⟩⟩
    set H : ℝ := max 1 (sSup (h '' Icc a b))
    have hH_pos : 0 < H := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hh_bdd : BddAbove (h '' Icc a b) :=
      (isCompact_Icc.image_of_continuousOn hh_cont).bddAbove
    have hh_le_H : ∀ s ∈ Icc a b, h s ≤ H := fun s hs ↦
      (le_csSup hh_bdd (mem_image_of_mem h hs)).trans (le_max_right _ _)
    refine (isKamkeFunction_const_mul_rpow hα hab hH_pos hlam).eq_zero_of_subsolution
      u hu_cont hu_nn (fun t ht ↦ ?_) hu_lim
    have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
    have hint1 := integrableOn_sub_rpow_mul_of_continuousOn hα
      (g := fun s ↦ h s * (u s) ^ lam)
      ((hh_cont.mono (Icc_subset_Icc_right ht.2)).mul
        ((hu_cont.mono (Icc_subset_Icc_right ht.2)).rpow_const fun _ _ ↦ Or.inr (by linarith)))
    have hint2 := integrableOn_sub_rpow_mul_of_continuousOn hα
      (g := fun s ↦ H * (u s) ^ lam)
      ((continuousOn_const (c := H)).mul
        ((hu_cont.mono (Icc_subset_Icc_right ht.2)).rpow_const fun _ _ ↦ Or.inr (by linarith)))
    refine (hu_sub t ht).trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hG.le))
    refine setIntegral_mono_on hint1 hint2 measurableSet_Ioo fun s hs ↦ ?_
    have hs_ab : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hh_le_H s hs_ab) (Real.rpow_nonneg (hu_nn s hs_ab) lam))
      (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _).le

/-- Sharpness witness for `IsKamkeFunction`: the sublinear power `w(t, s) = s ^ (1 / 2)` is not a
Kamke function of order `1` on `[0, 1]`, because `u(t) = t ^ 2 / 4` is a positive subsolution
satisfying `u(t) / t → 0` as `t → 0⁺`. -/
theorem not_isKamkeFunction_rpow_half :
    ¬ IsKamkeFunction 1 0 1 (fun p ↦ p.2 ^ (1 / 2 : ℝ)) := by
  intro hw
  let u : ℝ → ℝ := fun t ↦ t ^ 2 / 4
  have hu_cont : ContinuousOn u (Icc 0 1) := ((continuous_pow 2).div_const 4).continuousOn
  have hu_nn : ∀ t ∈ Icc 0 1, 0 ≤ u t := fun _ _ ↦ by dsimp only [u]; positivity
  have hu_sub : ∀ t ∈ Icc 0 1,
      u t ≤ (Real.Gamma 1)⁻¹ * ∫ s in Ioo 0 t, (t - s) ^ ((1 : ℝ) - 1) * (u s) ^ (1 / 2 : ℝ) := by
    intro t ht
    rw [Real.Gamma_one, inv_one, one_mul]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [u]
    · have hcongr : (∫ s in Ioo 0 t, (t - s) ^ ((1 : ℝ) - 1) * (u s) ^ (1 / 2 : ℝ)) =
          ∫ s in Ioo 0 t, s / 2 :=
        setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          dsimp only [u]
          have hs_nn : 0 ≤ s := hs.1.le
          rw [sub_self, Real.rpow_zero, one_mul, show s ^ 2 / 4 = (s / 2) ^ (2 : ℝ) by
            rw [Real.rpow_two]; ring, ← Real.rpow_mul (by positivity),
            show (2 : ℝ) * (1 / 2 : ℝ) = 1 by ring, Real.rpow_one]
      rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht_pos.le,
        intervalIntegral.integral_div, integral_id]
      dsimp only [u]; linarith
  have hu_lim : Tendsto (fun t ↦ u t / (t - 0) ^ (1 : ℝ)) (𝓝[Ioc 0 1] 0) (𝓝 0) := by
    have hcont0 : Tendsto (fun t : ℝ ↦ t / 4) (𝓝[Ioc 0 1] 0) (𝓝 0) := by
      simpa using ((continuous_id.div_const (4 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    refine hcont0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_ne : t ≠ 0 := ht.1.ne'
    dsimp only [u]; rw [sub_zero, Real.rpow_one]; field_simp [ht_ne]
  have h1 := hw.eq_zero_of_subsolution u hu_cont hu_nn hu_sub hu_lim 1 ⟨zero_le_one, le_rfl⟩
  dsimp only [u] at h1
  norm_num at h1

end KamkeFunctions

end Papers.arxiv_2511_01944
