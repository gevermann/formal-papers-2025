module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Biagio Ricceri, "A constrained
   approximation theorem for integral functionals on $L^p$", arXiv:2512.08347,
   https://arxiv.org/abs/2512.08347. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2512_08347.Theorem3

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Supplement to Theorem 3: $AC([a, b], E)$ Norm and Variation Inequalities, Localized
Carathéodory Regularity, $C_0(\mathbb{N}, \mathbb{R})$ Refutation, and Joint Witnesses

This module complements `Papers.«arxiv-2512.08347».Theorem3` with:

1. **Triangle inequality, homogeneity, and total-variation bounds for `acNorm`**
   (`Papers.«arxiv-2512.08347».acNorm_add_le`, `Papers.«arxiv-2512.08347».acNorm_smul`,
   `Papers.«arxiv-2512.08347».acNorm_sub_le`,
   `Papers.«arxiv-2512.08347».eVariationOn_le_ofReal_acNorm_of_isAbsolutelyContinuousOn`,
   `Papers.«arxiv-2512.08347».tendsto_eVariationOn_of_tendstoInAC`): completing the norm axioms on
   `ODE.IsAbsolutelyContinuousOn` alongside `acNorm_nonneg` and `acNorm_eq_zero_iff`, bounding
   total variation `eVariationOn` by `acNorm`, and showing that `TendstoInAC` implies
   total-variation convergence on $[a, b]$.
2. **Interval-localized Carathéodory regularity in Theorem 3**
   (`Papers.«arxiv-2512.08347».constrained_approximation_bochner_ac_on`,
   `Papers.«arxiv-2512.08347».constrained_approximation_ac_of_finiteDimensional_on`): proving
   Theorem 3 (both for Bochner-absolutely-continuous curves and on finite-dimensional spaces) when
   `f_seq n` is only assumed to be a Carathéodory integrand on $[a, b] \times E$ rather than on
   all of $\mathbb{R} \times E$.
3. **Bochner absolute continuity of a.e. differentiable curves in $C_0(\mathbb{N}, \mathbb{R})$
   and refutation of sequential approximation**
   (`Papers.«arxiv-2512.08347».isAbsolutelyContinuousOn_of_ae_differentiableAt_zeroAtInfty`,
   `Papers.«arxiv-2512.08347».le_eVariationOn_sub_rnpCounterexampleCurve_of_ae_differentiableAt`,
   `Papers.«arxiv-2512.08347».not_exists_ae_differentiableAt_ac_approx_of_rnpCounterexampleCurve`,
   `Papers.«arxiv-2512.08347».not_theorem3_unrepaired_zeroAtInfty`):
   every classical `AbsolutelyContinuousOnInterval` curve into $C_0(\mathbb{N}, \mathbb{R})$ that
   is a.e. Fréchet differentiable on $[a, b]$ is a Bochner primitive, so no sequence of a.e.
   differentiable `AbsolutelyContinuousOnInterval` curves can converge in total variation on
   $[0, 1]$ to `rnpCounterexampleCurve`, yielding a full-hypothesis counterexample to the
   unrepaired Theorem 3 statement on $C_0(\mathbb{N}, \mathbb{R})$.
4. **Joint-satisfiability witness for Theorem 3**
   (`Papers.«arxiv-2512.08347».witness_theorem3_bochner_and_finiteDim_ac`): explicit non-degenerate
   instantiation of both `constrained_approximation_bochner_ac` on $\ell^2(\mathbb{N}, \mathbb{R})$
   and `constrained_approximation_ac_of_finiteDimensional` on $\mathbb{R}^2$.
-/

public section

namespace Papers.arxiv_2512_08347

open Filter Function MeasureTheory Set
open scoped Cardinal ENNReal NNReal Topology ZeroAtInfty

/-! ### 1. Triangle Inequality and Homogeneity of `acNorm` -/

section ACNormTriangle

private lemma isAbsolutelyContinuousOn_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (r : ℝ) {a b : ℝ} {u : ℝ → E}
    (hu : ODE.IsAbsolutelyContinuousOn u a b) :
    ODE.IsAbsolutelyContinuousOn (fun t ↦ r • u t) a b := by
  obtain ⟨v, hv_ii, hu_rep⟩ := ODE.isAbsolutelyContinuousOn_iff.mp hu
  refine ODE.isAbsolutelyContinuousOn_iff.mpr ⟨fun t ↦ r • v t, hv_ii.smul r, fun t ht ↦ ?_⟩
  rw [hu_rep t ht, smul_add, intervalIntegral.integral_smul]

private lemma isAbsolutelyContinuousOn_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} {u v : ℝ → E}
    (hu : ODE.IsAbsolutelyContinuousOn u a b) (hv : ODE.IsAbsolutelyContinuousOn v a b) :
    ODE.IsAbsolutelyContinuousOn (fun t ↦ u t - v t) a b := by
  obtain ⟨u', hu'_ii, hu_rep⟩ := ODE.isAbsolutelyContinuousOn_iff.mp hu
  obtain ⟨v', hv'_ii, hv_rep⟩ := ODE.isAbsolutelyContinuousOn_iff.mp hv
  refine ODE.isAbsolutelyContinuousOn_iff.mpr ⟨fun t ↦ u' t -
    v' t, hu'_ii.sub hv'_ii, fun t ht ↦ ?_⟩
  have hsub : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]
    exact Icc_subset_Icc_right ht.2
  rw [hu_rep t ht, hv_rep t ht,
    intervalIntegral.integral_sub (hu'_ii.mono_set hsub) (hv'_ii.mono_set hsub)]
  abel

/-- Triangle inequality for `acNorm` on Bochner-absolutely-continuous curves over $[a, b]$. -/
theorem acNorm_add_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (hab : a ≤ b) {u v : ℝ → E}
    (hu : ODE.IsAbsolutelyContinuousOn u a b) (hv : ODE.IsAbsolutelyContinuousOn v a b) :
    acNorm a b (fun t ↦ u t + v t) ≤ acNorm a b u + acNorm a b v := by
  obtain ⟨u', hu'_ii, hu_rep⟩ := ODE.isAbsolutelyContinuousOn_iff.mp hu
  obtain ⟨v', hv'_ii, hv_rep⟩ := ODE.isAbsolutelyContinuousOn_iff.mp hv
  have hae_u : ∀ᵐ t ∂(volume.restrict (Icc a b)), HasDerivAt u (u' t) t :=
    ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hab hu'_ii hu_rep
  have hae_v : ∀ᵐ t ∂(volume.restrict (Icc a b)), HasDerivAt v (v' t) t :=
    ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hab hv'_ii hv_rep
  have hae_Ioc_u : ∀ᵐ t ∂(volume.restrict (Ioc a b)), HasDerivAt u (u' t) t :=
    ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hae_u
  have hae_Ioc_v : ∀ᵐ t ∂(volume.restrict (Ioc a b)), HasDerivAt v (v' t) t :=
    ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hae_v
  have hint_u : ∫ t in a..b, ‖deriv u t‖ = ∫ t in Ioc a b, ‖u' t‖ := by
    rw [intervalIntegral.integral_of_le hab]
    exact integral_congr_ae (hae_Ioc_u.mono fun _ ht ↦ congrArg norm ht.deriv)
  have hint_v : ∫ t in a..b, ‖deriv v t‖ = ∫ t in Ioc a b, ‖v' t‖ := by
    rw [intervalIntegral.integral_of_le hab]
    exact integral_congr_ae (hae_Ioc_v.mono fun _ ht ↦ congrArg norm ht.deriv)
  have hint_add : ∫ t in a..b, ‖deriv (fun s ↦ u s + v s) t‖ =
      ∫ t in Ioc a b, ‖u' t + v' t‖ := by
    rw [intervalIntegral.integral_of_le hab]
    refine integral_congr_ae ?_
    filter_upwards [hae_Ioc_u, hae_Ioc_v] with t htu htv
    exact congrArg norm (htu.add htv).deriv
  have hu'_Ioc : IntegrableOn u' (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hu'_ii
  have hv'_Ioc : IntegrableOn v' (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hv'_ii
  have hint_le : ∫ t in a..b, ‖deriv (fun s ↦ u s + v s) t‖ ≤
      (∫ t in a..b, ‖deriv u t‖) + ∫ t in a..b, ‖deriv v t‖ := by
    rw [hint_add, hint_u, hint_v, ← integral_add hu'_Ioc.norm hv'_Ioc.norm]
    exact integral_mono (hu'_Ioc.add hv'_Ioc).norm (hu'_Ioc.norm.add hv'_Ioc.norm)
      fun t ↦ norm_add_le (u' t) (v' t)
  simp only [acNorm_def]
  linarith [norm_add_le (u a) (v a)]

/-- Absolute homogeneity of `acNorm` under real scalar multiplication on $[a, b]$. -/
theorem acNorm_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (r : ℝ) {a b : ℝ} (hab : a ≤ b) {u : ℝ → E}
    (hu : ODE.IsAbsolutelyContinuousOn u a b) :
    acNorm a b (fun t ↦ r • u t) = |r| * acNorm a b u := by
  obtain ⟨u', hu'_ii, hu_rep⟩ := ODE.isAbsolutelyContinuousOn_iff.mp hu
  have hae_Ioc : ∀ᵐ t ∂(volume.restrict (Ioc a b)), HasDerivAt u (u' t) t :=
    ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
      (ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hab hu'_ii hu_rep)
  have hint_u : ∫ t in a..b, ‖deriv u t‖ = ∫ t in Ioc a b, ‖u' t‖ := by
    rw [intervalIntegral.integral_of_le hab]
    exact integral_congr_ae (hae_Ioc.mono fun _ ht ↦ congrArg norm ht.deriv)
  have hint_smul : ∫ t in a..b, ‖deriv (fun s ↦ r • u s) t‖ =
      |r| * ∫ t in a..b, ‖deriv u t‖ := by
    rw [intervalIntegral.integral_of_le hab, hint_u, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hae_Ioc] with t ht
    have hdt : deriv (fun s ↦ r • u s) t = r • u' t := (ht.const_smul r).deriv
    rw [hdt, norm_smul, Real.norm_eq_abs]
  rw [acNorm_def, acNorm_def, norm_smul, Real.norm_eq_abs, hint_smul, mul_add]

/-- Subadditivity of `acNorm` for differences of Bochner-absolutely-continuous curves. -/
theorem acNorm_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (hab : a ≤ b) {u v : ℝ → E}
    (hu : ODE.IsAbsolutelyContinuousOn u a b) (hv : ODE.IsAbsolutelyContinuousOn v a b) :
    acNorm a b (fun t ↦ u t - v t) ≤ acNorm a b u + acNorm a b v := by
  have heq : (fun t ↦ u t - v t) = fun t ↦ u t + (-1 : ℝ) • v t := by
    ext t
    rw [neg_one_smul, sub_eq_add_neg]
  rw [heq]
  have h1 := acNorm_add_le hab hu (isAbsolutelyContinuousOn_smul (-1 : ℝ) hv)
  have h2 := acNorm_smul (-1 : ℝ) hab hv
  rw [abs_neg, abs_one, one_mul] at h2
  linarith

/-- Total variation `eVariationOn w (Icc a b)` of a Bochner-absolutely-continuous curve on
$[a, b]$ ($a \le b$) is bounded above by `ENNReal.ofReal (acNorm a b w)`. -/
theorem eVariationOn_le_ofReal_acNorm_of_isAbsolutelyContinuousOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a ≤ b)
    {w : ℝ → E} (hw : ODE.IsAbsolutelyContinuousOn w a b) :
    eVariationOn w (Icc a b) ≤ ENNReal.ofReal (acNorm a b w) := by
  obtain ⟨v, hv_ii, hw_rep⟩ := ODE.isAbsolutelyContinuousOn_iff.mp hw
  have hae_Ioc : ∀ᵐ t ∂(volume.restrict (Ioc a b)), HasDerivAt w (v t) t :=
    ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
      (ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hab hv_ii hw_rep)
  have hint_eq : ∫ t in a..b, ‖deriv w t‖ = ∫ t in a..b, ‖v t‖ := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    exact integral_congr_ae (hae_Ioc.mono fun _ ht ↦ congrArg norm ht.deriv)
  rw [eVariationOn.eVariationOn_eq_strictMonoOn]
  refine iSup_le fun ⟨n, pt, hpt_mono, hpt_mem⟩ ↦ ?_
  have hterm : ∀ i ∈ Finset.range n,
      dist (w (pt (i + 1))) (w (pt i)) ≤ ∫ s in pt i..pt (i + 1), ‖v s‖ := by
    intro i hi
    have hi_lt : i < n := Finset.mem_range.mp hi
    have hi0 : pt i ∈ Icc a b := hpt_mem i hi_lt.le
    have hi1 : pt (i + 1) ∈ Icc a b := hpt_mem (i + 1) hi_lt
    have hle_i : pt i ≤ pt (i + 1) :=
      hpt_mono.monotoneOn hi_lt.le hi_lt (Nat.le_succ i)
    have h0i : IntervalIntegrable v volume a (pt i) :=
      hv_ii.mono_set (by
        rw [uIcc_of_le hi0.1, uIcc_of_le hab]
        exact Icc_subset_Icc_right hi0.2)
    have hii1 : IntervalIntegrable v volume (pt i) (pt (i + 1)) :=
      hv_ii.mono_set (by
        rw [uIcc_of_le hle_i, uIcc_of_le hab]
        exact Icc_subset_Icc hi0.1 hi1.2)
    have hw_sub : w (pt (i + 1)) - w (pt i) = ∫ s in pt i..pt (i + 1), v s := by
      rw [hw_rep (pt (i + 1)) hi1, hw_rep (pt i) hi0,
        ← intervalIntegral.integral_add_adjacent_intervals h0i hii1]
      abel
    rw [dist_eq_norm, hw_sub]
    exact intervalIntegral.norm_integral_le_integral_norm hle_i
  have hsum_le : (∑ i ∈ Finset.range n, dist (w (pt (i + 1))) (w (pt i))) ≤
      acNorm a b w := by
    have hint_sub : ∀ i < n, IntervalIntegrable (fun s ↦ ‖v s‖) volume (pt i) (pt (i + 1)) := by
      intro i hi
      have hi0 : pt i ∈ Icc a b := hpt_mem i hi.le
      have hi1 : pt (i + 1) ∈ Icc a b := hpt_mem (i + 1) hi
      have hle_i : pt i ≤ pt (i + 1) :=
        hpt_mono.monotoneOn hi.le hi (Nat.le_succ i)
      exact hv_ii.norm.mono_set (by
        rw [uIcc_of_le hle_i, uIcc_of_le hab]
        exact Icc_subset_Icc hi0.1 hi1.2)
    have hadj : (∑ i ∈ Finset.range n, ∫ s in pt i..pt (i + 1), ‖v s‖) ≤
        ∫ s in a..b, ‖v s‖ := by
      have h0n : pt 0 ≤ pt n :=
        hpt_mono.monotoneOn (mem_Iic.mpr (Nat.zero_le n)) (mem_Iic.mpr le_rfl) (Nat.zero_le n)
      rw [intervalIntegral.sum_integral_adjacent_intervals hint_sub,
        intervalIntegral.integral_of_le h0n, intervalIntegral.integral_of_le hab]
      exact setIntegral_mono_set ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hv_ii).norm
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Filter.Eventually.of_forall fun _ hx ↦
          Ioc_subset_Ioc (hpt_mem 0 (mem_Iic.mpr (Nat.zero_le n))).1
            (hpt_mem n (mem_Iic.mpr le_rfl)).2 hx)
    calc (∑ i ∈ Finset.range n, dist (w (pt (i + 1))) (w (pt i)))
        ≤ ∑ i ∈ Finset.range n, ∫ s in pt i..pt (i + 1), ‖v s‖ := Finset.sum_le_sum hterm
      _ ≤ ∫ s in a..b, ‖v s‖ := hadj
      _ = ∫ s in a..b, ‖deriv w s‖ := hint_eq.symm
      _ ≤ ‖w a‖ + ∫ s in a..b, ‖deriv w s‖ := le_add_of_nonneg_left (norm_nonneg (w a))
      _ = acNorm a b w := (acNorm_def a b w).symm
  calc (∑ i ∈ Finset.range n, edist (w (pt (i + 1))) (w (pt i)))
      = ENNReal.ofReal (∑ i ∈ Finset.range n, dist (w (pt (i + 1))) (w (pt i))) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ dist_nonneg]
          exact Finset.sum_congr rfl fun _ _ ↦ edist_dist _ _
    _ ≤ ENNReal.ofReal (acNorm a b w) := ENNReal.ofReal_le_ofReal hsum_le

/-- Convergence in $AC([a, b], E)$ (`TendstoInAC a b u_seq u`, $a \le b$) implies convergence
of `u_seq n - u` to `0` in total variation `eVariationOn _ (Icc a b)`. -/
theorem tendsto_eVariationOn_of_tendstoInAC {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a ≤ b)
    {u_seq : ℕ → ℝ → E} {u : ℝ → E} (hu : TendstoInAC a b u_seq u) :
    Tendsto (fun n ↦ eVariationOn (fun t ↦ u_seq n t - u t) (Icc a b)) atTop (𝓝 0) := by
  obtain ⟨hu_ac, hu_seq_ac, hac_tend⟩ := tendstoInAC_iff.mp hu
  have hupper :
      Tendsto (fun n ↦ ENNReal.ofReal (acNorm a b (fun t ↦ u_seq n t - u t))) atTop (𝓝 0) := by
    have h0 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hac_tend
    rwa [Function.comp_def, ENNReal.ofReal_zero] at h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ ↦ zero_le)
    (fun n ↦ eVariationOn_le_ofReal_acNorm_of_isAbsolutelyContinuousOn hab
      (isAbsolutelyContinuousOn_sub (hu_seq_ac n) hu_ac))

end ACNormTriangle

/-! ### 2. Theorem 3 with Carathéodory Hypothesis Localized to $[a, b] \times E$ -/

section LocalizedCaratheodory

private lemma measurable_indicator_Icc {a b : ℝ} {g : ℝ → ℝ}
    (hg : Measurable (fun t : Icc a b ↦ g t.1)) :
    Measurable ((Icc a b).indicator g) := by
  intro s hs
  have h_emb : MeasurableEmbedding (Subtype.val : Icc a b → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hV : MeasurableSet (Subtype.val '' ((fun t : Icc a b ↦ g t.1) ⁻¹' s)) :=
    h_emb.measurableSet_image.mpr (hg hs)
  by_cases h0 : (0 : ℝ) ∈ s
  · have hpre : (Icc a b).indicator g ⁻¹' s =
        (Icc a b)ᶜ ∪ Subtype.val '' ((fun t : Icc a b ↦ g t.1) ⁻¹' s) := by
      ext t
      simp only [mem_preimage, mem_union, mem_compl_iff, mem_image, Subtype.exists,
        exists_and_right, exists_eq_right]
      by_cases ht : t ∈ Icc a b <;> simp [ht, h0]
    rw [hpre]
    exact measurableSet_Icc.compl.union hV
  · have hpre : (Icc a b).indicator g ⁻¹' s =
        Subtype.val '' ((fun t : Icc a b ↦ g t.1) ⁻¹' s) := by
      ext t
      simp only [mem_preimage, mem_image, Subtype.exists, exists_and_right, exists_eq_right]
      by_cases ht : t ∈ Icc a b <;> simp [ht, h0]
    rw [hpre]
    exact hV

/-- **Boundary-constrained approximation in Bochner $AC([a, b], E)$ (localized Carathéodory
regularity)**: same conclusion as `constrained_approximation_bochner_ac`, requiring `f_seq n` to be
a Carathéodory integrand only on $[a, b] \times E$. -/
theorem constrained_approximation_bochner_ac_on {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E] {a b : ℝ} (hab : a ≤ b)
    {f_seq : ℕ → ℝ → E → ℝ}
    (hf_seq : ∀ n, IsCaratheodoryIntegrand (fun (t : Icc a b) (x : E) ↦ f_seq n t.1 x))
    {M : ℝ → ℝ} (hM : IntegrableOn M (Icc a b) volume) {c : ℝ} (hc : 0 ≤ c)
    (hbound_seq : ∀ n, ∀ᵐ t ∂(volume.restrict (Icc a b)), ∀ x : E,
      |f_seq n t x| ≤ M t + c * ‖x‖)
    {f : ℝ → E → ℝ}
    (hlim : ∀ t ∈ Icc a b, ∀ x : E, Tendsto (fun n ↦ f_seq n t x) atTop (𝓝 (f t x)))
    (hbound_lim : ∀ᵐ t ∂(volume.restrict (Icc a b)), ∀ x : E, |f t x| ≤ M t)
    (hD : 0 < volume (Icc a b ∩ noGlobalExtremaSet f))
    (r₀ r₁ : ℝ) {η : StrongDual ℝ E} (hη : η ≠ 0)
    {u : ℝ → E} (hu : ODE.IsAbsolutelyContinuousOn u a b)
    (hua : η (u a) = r₀) (hub : η (u b) = r₁)
    {lam : ℕ → ℝ} (hlam : Tendsto lam atTop (𝓝 (∫ t in a..b, f t (deriv u t)))) :
    ∃ (u_seq : ℕ → ℝ → E) (N : ℕ),
      TendstoInAC a b u_seq u ∧
      (∀ n, AbsolutelyContinuousOnInterval (u_seq n) a b) ∧
      (∀ n, η (u_seq n a) = r₀) ∧
      (∀ n, η (u_seq n b) = r₁) ∧
      ∀ n ≥ N, ∫ t in a..b, f_seq n t (deriv (u_seq n) t) = lam n := by
  let F_seq : ℕ → ℝ → E → ℝ := fun n t x ↦ (Icc a b).indicator (fun s ↦ f_seq n s x) t
  have hF_seq : ∀ n, IsCaratheodoryIntegrand (F_seq n) := fun n ↦ by
    rw [isCaratheodoryIntegrand_iff]
    refine ⟨fun x ↦ measurable_indicator_Icc ((hf_seq n).measurable_fst x), fun t ↦ ?_⟩
    by_cases ht : t ∈ Icc a b
    · have heq : F_seq n t = f_seq n t := funext fun x ↦ indicator_of_mem ht _
      rw [heq]
      exact (hf_seq n).continuous_snd ⟨t, ht⟩
    · have heq : F_seq n t = fun _ ↦ 0 := funext fun x ↦ indicator_of_notMem ht _
      rw [heq]
      exact continuous_const
  have hF_bound : ∀ n, ∀ᵐ t ∂(volume.restrict (Icc a b)), ∀ x : E,
      |F_seq n t x| ≤ M t + c * ‖x‖ := fun n ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hbound_seq n] with t ht hbt x
    simp only [F_seq, indicator_of_mem ht]
    exact hbt x
  have hF_lim : ∀ t ∈ Icc a b, ∀ x : E, Tendsto (fun n ↦ F_seq n t x) atTop (𝓝 (f t x)) := by
    intro t ht x
    simp only [F_seq, indicator_of_mem ht]
    exact hlim t ht x
  obtain ⟨u_seq, N, htend, hu_seq_ac, hua_seq, hub_seq, hint_seq⟩ :=
    constrained_approximation_bochner_ac hab hF_seq hM hc hF_bound hF_lim hbound_lim hD
      r₀ r₁ hη hu hua hub hlam
  refine ⟨u_seq, N, htend, hu_seq_ac, hua_seq, hub_seq, fun n hn ↦ ?_⟩
  have hint_eq : ∫ t in a..b, F_seq n t (deriv (u_seq n) t) =
      ∫ t in a..b, f_seq n t (deriv (u_seq n) t) := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      simp only [F_seq, indicator_of_mem (Ioc_subset_Icc_self ht)]
  rw [← hint_eq]
  exact hint_seq n hn

/-- **Boundary-constrained approximation in $AC([a, b], E)$ on finite-dimensional Banach spaces
(localized Carathéodory regularity)**: when $E$ is finite-dimensional over $\mathbb{R}$, classical
interval absolute continuity (`AbsolutelyContinuousOnInterval u a b`) coincides with Bochner
absolute continuity, so boundary- and derivative-integral-constrained approximation in
$AC([a, b], E)$ holds directly when `f_seq n` is Carathéodory on $[a, b] \times E$. -/
theorem constrained_approximation_ac_of_finiteDimensional_on {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {a b : ℝ} (hab : a ≤ b)
    {f_seq : ℕ → ℝ → E → ℝ}
    (hf_seq : ∀ n, IsCaratheodoryIntegrand (fun (t : Icc a b) (x : E) ↦ f_seq n t.1 x))
    {M : ℝ → ℝ} (hM : IntegrableOn M (Icc a b) volume) {c : ℝ} (hc : 0 ≤ c)
    (hbound_seq : ∀ n, ∀ᵐ t ∂(volume.restrict (Icc a b)), ∀ x : E,
      |f_seq n t x| ≤ M t + c * ‖x‖)
    {f : ℝ → E → ℝ}
    (hlim : ∀ t ∈ Icc a b, ∀ x : E, Tendsto (fun n ↦ f_seq n t x) atTop (𝓝 (f t x)))
    (hbound_lim : ∀ᵐ t ∂(volume.restrict (Icc a b)), ∀ x : E, |f t x| ≤ M t)
    (hD : 0 < volume (Icc a b ∩ noGlobalExtremaSet f))
    (r₀ r₁ : ℝ) {η : StrongDual ℝ E} (hη : η ≠ 0)
    {u : ℝ → E} (hu : AbsolutelyContinuousOnInterval u a b)
    (hua : η (u a) = r₀) (hub : η (u b) = r₁)
    {lam : ℕ → ℝ} (hlam : Tendsto lam atTop (𝓝 (∫ t in a..b, f t (deriv u t)))) :
    ∃ (u_seq : ℕ → ℝ → E) (N : ℕ),
      (∀ n, AbsolutelyContinuousOnInterval (u_seq n) a b) ∧
      Tendsto (fun n ↦ acNorm a b (fun t ↦ u_seq n t - u t)) atTop (𝓝 0) ∧
      (∀ n, η (u_seq n a) = r₀) ∧
      (∀ n, η (u_seq n b) = r₁) ∧
      ∀ n ≥ N, ∫ t in a..b, f_seq n t (deriv (u_seq n) t) = lam n := by
  have hu_bochner : ODE.IsAbsolutelyContinuousOn u a b := by
    refine ODE.isAbsolutelyContinuousOn_iff.mpr
      ⟨deriv u, hu.intervalIntegrable_deriv_of_finiteDimensional, fun t ht ↦ ?_⟩
    have hsub : uIcc a t ⊆ uIcc a b := by
      rw [uIcc_of_le ht.1, uIcc_of_le hab]
      exact Icc_subset_Icc_right ht.2
    have hftc := (hu.mono hsub).integral_deriv_eq_sub_of_finiteDimensional
    rw [hftc, add_sub_cancel]
  obtain ⟨u_seq, N, h_tend_ac, hu_seq_ac, hua_seq, hub_seq, hint_seq⟩ :=
    constrained_approximation_bochner_ac_on hab hf_seq hM hc hbound_seq hlim hbound_lim hD
      r₀ r₁ hη hu_bochner hua hub hlam
  rw [tendstoInAC_iff] at h_tend_ac
  exact ⟨u_seq, N, hu_seq_ac, h_tend_ac.2.2, hua_seq, hub_seq, hint_seq⟩

end LocalizedCaratheodory

/-! ### 3. Bochner Differentiability in $C_0(\mathbb{N}, \mathbb{R})$ and RNP Refutation -/

section ZeroAtInftyBochnerAndRefutation

private noncomputable def coordEvalCLM (k : ℕ) : C₀(ℕ, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f k
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun f ↦ by
      rw [one_mul]
      exact BoundedContinuousFunction.norm_coe_le_norm f.toBCF k

private lemma coordEvalCLM_apply (k : ℕ) (f : C₀(ℕ, ℝ)) : coordEvalCLM k f = f k :=
  rfl

private lemma enorm_sub_eq_ofReal_smul_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ : ℝ} (hδ : 0 < δ) (x y : E) :
    edist x y = ENNReal.ofReal δ * ‖δ⁻¹ • (x - y)‖ₑ := by
  have h1 : ‖x - y‖ = δ * ‖δ⁻¹ • (x - y)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ, mul_inv_cancel_left₀ hδ.ne']
  rw [edist_dist, dist_eq_norm, h1, ENNReal.ofReal_mul hδ.le, ofReal_norm]

private lemma sum_indicator_uniform_partition {a b δ : ℝ} (hδ : 0 < δ) (m : ℕ)
    (hb : a + ((m : ℝ) + 2) * δ = b) (F : ℝ → ℝ≥0∞) (t : ℝ) :
    (∑ i ∈ Finset.range (m + 1),
      (Ico (a + (i : ℝ) * δ) (a + ((i : ℝ) + 1) * δ)).indicator F t) =
      (Ico a (b - δ)).indicator F t := by
  by_cases ht : t ∈ Ico a (b - δ)
  · rw [indicator_of_mem ht]
    have hta : 0 ≤ (t - a) / δ := div_nonneg (sub_nonneg.mpr ht.1) hδ.le
    have htb : (t - a) / δ < ((m + 1 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ hδ]
      push_cast
      linarith [ht.2]
    let i₀ : ℕ := Nat.floor ((t - a) / δ)
    have hi₀_lt : i₀ < m + 1 := (Nat.floor_lt hta).mpr htb
    have hi₀_le : (i₀ : ℝ) ≤ (t - a) / δ := Nat.floor_le hta
    have hi₀_gt : (t - a) / δ < (i₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hmem_i₀ : t ∈ Ico (a + (i₀ : ℝ) * δ) (a + ((i₀ : ℝ) + 1) * δ) := by
      refine ⟨?_, ?_⟩
      · have h1 : (i₀ : ℝ) * δ ≤ t - a := (le_div_iff₀ hδ).mp hi₀_le
        linarith
      · have h2 : t - a < ((i₀ : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp hi₀_gt
        linarith
    rw [Finset.sum_eq_single i₀]
    · exact indicator_of_mem hmem_i₀ F
    · intro j _ hji₀
      have hnot : t ∉ Ico (a + (j : ℝ) * δ) (a + ((j : ℝ) + 1) * δ) := by
        rintro ⟨hj1, hj2⟩
        rcases lt_or_gt_of_ne hji₀ with hlt | hgt
        · have hle : (j : ℝ) + 1 ≤ i₀ := by exact_mod_cast hlt
          have hmul : ((j : ℝ) + 1) * δ ≤ (i₀ : ℝ) * δ :=
            mul_le_mul_of_nonneg_right hle hδ.le
          linarith [hmem_i₀.1]
        · have hle : (i₀ : ℝ) + 1 ≤ j := by exact_mod_cast hgt
          have hmul : ((i₀ : ℝ) + 1) * δ ≤ (j : ℝ) * δ :=
            mul_le_mul_of_nonneg_right hle hδ.le
          linarith [hmem_i₀.2]
      exact indicator_of_notMem hnot F
    · intro hi₀_not
      exact False.elim (hi₀_not (Finset.mem_range.mpr hi₀_lt))
  · rw [indicator_of_notMem ht]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_le : (j : ℝ) ≤ m := by
      have hj_lt : j < m + 1 := Finset.mem_range.mp hj
      exact_mod_cast Nat.lt_succ_iff.mp hj_lt
    have hnot : t ∉ Ico (a + (j : ℝ) * δ) (a + ((j : ℝ) + 1) * δ) := by
      rintro ⟨hj1, hj2⟩
      apply ht
      refine ⟨?_, ?_⟩
      · have h0 : 0 ≤ (j : ℝ) * δ := mul_nonneg (Nat.cast_nonneg j) hδ.le
        linarith
      · have hmul : ((j : ℝ) + 1) * δ ≤ ((m : ℝ) + 1) * δ :=
          mul_le_mul_of_nonneg_right (by linarith) hδ.le
        linarith
    exact indicator_of_notMem hnot F

private lemma lintegral_Ico_uniform_dq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w w_ext : ℝ → E} {a b : ℝ} (hab : a < b)
    (hw_eq : ∀ t ∈ Icc a b, w_ext t = w t)
    (hw_ext_cont : Continuous w_ext) (m : ℕ) :
    let δ : ℝ := (b - a) / ((m : ℝ) + 2)
    ∫⁻ t in Ico a (b - δ), ‖δ⁻¹ • (w_ext (t + δ) - w_ext t)‖ₑ ∂volume ≤
      eVariationOn w (Icc a b) := by
  intro δ
  have hδ : 0 < δ := div_pos (sub_pos.mpr hab) (by positivity)
  have hb_eq : a + ((m : ℝ) + 2) * δ = b := by
    dsimp only [δ]
    have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hm2]
    ring
  let F : ℝ → ℝ≥0∞ := fun t ↦ ‖δ⁻¹ • (w_ext (t + δ) - w_ext t)‖ₑ
  have hF_cont : Continuous F :=
    continuous_eNorm.comp
      (((hw_ext_cont.comp (continuous_id.add continuous_const)).sub
        hw_ext_cont).const_smul δ⁻¹)
  have hF_meas : Measurable F := hF_cont.measurable
  have h_ptwise_u : ∀ u ∈ Ico (0 : ℝ) δ,
      (∑ i ∈ Finset.range (m + 1),
        ENNReal.ofReal δ * F (a + (i : ℝ) * δ + u)) ≤
      eVariationOn w (Icc a b) := by
    intro u hu
    let pt : ℕ → ℝ := fun i ↦ a + u + (i : ℝ) * δ
    have hpt_mono : Monotone pt := fun i j hij ↦ by
      dsimp only [pt]
      gcongr
    have hpt_mem : ∀ i ≤ m + 1, pt i ∈ Icc a b := by
      intro i hi
      have hi_real : (i : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hi
      have hmul : (i : ℝ) * δ ≤ ((m : ℝ) + 1) * δ :=
        mul_le_mul_of_nonneg_right hi_real hδ.le
      refine ⟨?_, ?_⟩
      · have h0 : 0 ≤ (i : ℝ) * δ := mul_nonneg (Nat.cast_nonneg i) hδ.le
        linarith [hu.1]
      · dsimp only [pt]
        linarith [hu.2]
    have hsum_eq : (∑ i ∈ Finset.range (m + 1), ENNReal.ofReal δ * F (a + (i : ℝ) * δ + u)) =
        ∑ i ∈ Finset.range (m + 1), edist (w (pt (i + 1))) (w (pt i)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < m + 1 := Finset.mem_range.mp hi
      have hi0 : pt i ∈ Icc a b := hpt_mem i hi_lt.le
      have hi1 : pt (i + 1) ∈ Icc a b := hpt_mem (i + 1) hi_lt
      have hpt_succ : pt (i + 1) = a + (i : ℝ) * δ + u + δ := by
        dsimp only [pt]
        push_cast
        ring
      have hpt_curr : pt i = a + (i : ℝ) * δ + u := by
        dsimp only [pt]
        ring
      rw [← hw_eq _ hi1, ← hw_eq _ hi0, hpt_succ, hpt_curr,
        enorm_sub_eq_ofReal_smul_inv hδ]
    rw [hsum_eq]
    exact eVariationOn.sum_le_of_monotoneOn_Iic (hpt_mono.monotoneOn _) hpt_mem
  have h_int_u :
      (∫⁻ u in Ico (0 : ℝ) δ,
        ∑ i ∈ Finset.range (m + 1), ENNReal.ofReal δ * F (a + (i : ℝ) * δ + u) ∂volume) ≤
      ENNReal.ofReal δ * eVariationOn w (Icc a b) := by
    calc (∫⁻ u in Ico (0 : ℝ) δ,
            ∑ i ∈ Finset.range (m + 1), ENNReal.ofReal δ * F (a + (i : ℝ) * δ + u) ∂volume)
        ≤ ∫⁻ _u in Ico (0 : ℝ) δ, eVariationOn w (Icc a b) ∂volume :=
            setLIntegral_mono' measurableSet_Ico fun u hu ↦ h_ptwise_u u hu
      _ = ENNReal.ofReal δ * eVariationOn w (Icc a b) := by
            rw [setLIntegral_const, Real.volume_Ico, sub_zero, mul_comm]
  have h_lhs_eq :
      (∫⁻ u in Ico (0 : ℝ) δ,
        ∑ i ∈ Finset.range (m + 1), ENNReal.ofReal δ * F (a + (i : ℝ) * δ + u) ∂volume) =
      ENNReal.ofReal δ * ∫⁻ t in Ico a (b - δ), F t ∂volume := by
    have hmeas_term : ∀ i ∈ Finset.range (m + 1),
        Measurable (fun u : ℝ ↦ ENNReal.ofReal δ * F (a + (i : ℝ) * δ + u)) := fun i _ ↦
      measurable_const.mul (hF_meas.comp (measurable_const.add measurable_id))
    rw [lintegral_finsetSum _ hmeas_term]
    have hshift : ∀ i : ℕ,
        (∫⁻ u in Ico (0 : ℝ) δ, ENNReal.ofReal δ * F (a + (i : ℝ) * δ + u) ∂volume) =
        ENNReal.ofReal δ *
          ∫⁻ t, (Ico (a + (i : ℝ) * δ) (a + ((i : ℝ) + 1) * δ)).indicator F t ∂volume := by
      intro i
      let c : ℝ := a + (i : ℝ) * δ
      let G : ℝ → ℝ≥0∞ := (Ico (a + (i : ℝ) * δ) (a + ((i : ℝ) + 1) * δ)).indicator F
      have hG_meas : Measurable G := hF_meas.indicator measurableSet_Ico
      have hmp : MeasurePreserving (fun u : ℝ ↦ u + c) volume volume :=
        measurePreserving_add_right volume c
      have h_ind_u : ∀ u : ℝ,
          (Ico (0 : ℝ) δ).indicator (fun x ↦ ENNReal.ofReal δ * F (c + x)) u =
          ENNReal.ofReal δ * G (u + c) := by
        intro u
        by_cases hu : u ∈ Ico (0 : ℝ) δ
        · have huc : u + c ∈ Ico (a + (i : ℝ) * δ) (a + ((i : ℝ) + 1) * δ) := by
            dsimp only [c]
            refine ⟨by linarith [hu.1], ?_⟩
            have h1 : ((i : ℝ) + 1) * δ = (i : ℝ) * δ + δ := by ring
            linarith [hu.2]
          rw [indicator_of_mem hu]
          dsimp only [G]
          rw [indicator_of_mem huc, add_comm u c]
        · have huc : u + c ∉ Ico (a + (i : ℝ) * δ) (a + ((i : ℝ) + 1) * δ) := by
            intro hmem
            apply hu
            dsimp only [c] at hmem
            have h1 : ((i : ℝ) + 1) * δ = (i : ℝ) * δ + δ := by ring
            exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
          rw [indicator_of_notMem hu]
          dsimp only [G]
          rw [indicator_of_notMem huc, mul_zero]
      rw [← lintegral_indicator measurableSet_Ico]
      have hfun :
          (fun u ↦ (Ico (0 : ℝ) δ).indicator (fun x ↦ ENNReal.ofReal δ * F (c + x)) u) =
          fun u ↦ ENNReal.ofReal δ * G (u + c) := funext h_ind_u
      have hG_shift : Measurable (fun u : ℝ ↦ G (u + c)) :=
        hG_meas.comp (measurable_add_const c)
      rw [hfun, lintegral_const_mul _ hG_shift, hmp.lintegral_comp hG_meas]
    simp_rw [hshift, ← Finset.mul_sum,
      ← lintegral_finsetSum (Finset.range (m + 1)) fun i _ ↦ hF_meas.indicator measurableSet_Ico]
    have hsum_fn : (fun t ↦ ∑ i ∈ Finset.range (m + 1),
        (Ico (a + (i : ℝ) * δ) (a + ((i : ℝ) + 1) * δ)).indicator F t) =
        (Ico a (b - δ)).indicator F :=
      funext (sum_indicator_uniform_partition hδ m hb_eq F)
    rw [hsum_fn, lintegral_indicator measurableSet_Ico]
  rw [h_lhs_eq] at h_int_u
  have hδ_pos : (0 : ℝ≥0∞) < ENNReal.ofReal δ := ENNReal.ofReal_pos.mpr hδ
  have hδ_top : ENNReal.ofReal δ ≠ ⊤ := ENNReal.ofReal_ne_top
  exact (ENNReal.mul_le_mul_iff_right hδ_pos.ne' hδ_top).mp h_int_u

/-- Every classical interval-absolutely-continuous curve
$w : \mathbb{R} \to C_0(\mathbb{N}, \mathbb{R})$ on $[a, b]$ ($a \le b$) that is Fréchet
differentiable Lebesgue-almost everywhere on $[a, b]$ is Bochner-absolutely-continuous
(`ODE.IsAbsolutelyContinuousOn w a b`). -/
theorem isAbsolutelyContinuousOn_of_ae_differentiableAt_zeroAtInfty
    {w : ℝ → C₀(ℕ, ℝ)} {a b : ℝ} (hab : a ≤ b)
    (hw_ac : AbsolutelyContinuousOnInterval w a b)
    (hw_diff : ∀ᵐ t ∂(volume.restrict (Icc a b)), DifferentiableAt ℝ w t) :
    ODE.IsAbsolutelyContinuousOn w a b := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · refine ODE.isAbsolutelyContinuousOn_iff.mpr ⟨0, intervalIntegrable_const, fun t ht ↦ ?_⟩
    have hta : t = a := le_antisymm ht.2 ht.1
    rw [hta, intervalIntegral.integral_same, add_zero]
  · let w_ext : ℝ → C₀(ℕ, ℝ) := fun t ↦ w (max a (min b t))
    have hw_contOn : ContinuousOn w (Icc a b) := by
      have h := hw_ac.continuousOn
      rwa [uIcc_of_le hab] at h
    have hw_ext_cont : Continuous w_ext := by
      refine hw_contOn.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
        fun t ↦ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
    have hw_ext_eq : ∀ t ∈ Icc a b, w_ext t = w t := fun t ht ↦ by
      dsimp only [w_ext]
      rw [min_eq_right ht.2, max_eq_right ht.1]
    have hae_diff_Ioo : ∀ᵐ t ∂(volume.restrict (Ioo a b)), HasDerivAt w (deriv w t) t := by
      have h1 : ∀ᵐ t ∂(volume.restrict (Ioo a b)), DifferentiableAt ℝ w t :=
        ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) hw_diff
      exact h1.mono fun _ ht ↦ ht.hasDerivAt
    have haesm_Ioc : AEStronglyMeasurable (deriv w) (volume.restrict (Ioc a b)) := by
      let dq : ℕ → ℝ → C₀(ℕ, ℝ) :=
        fun n t ↦ ((n : ℝ) + 1) • (w_ext (t + 1 / ((n : ℝ) + 1)) - w_ext t)
      have hdq_aesm : ∀ n : ℕ, AEStronglyMeasurable (dq n) (volume.restrict (Ioo a b)) := fun n ↦
        ((hw_ext_cont.comp (continuous_id.add continuous_const)).sub
          hw_ext_cont).const_smul ((n : ℝ) + 1) |>.aestronglyMeasurable
      have hae_tend : ∀ᵐ t ∂(volume.restrict (Ioo a b)),
          Tendsto (fun n ↦ dq n t) atTop (𝓝 (deriv w t)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_diff_Ioo] with t ht hd
        have hstep_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
          tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
            Eventually.of_forall fun n ↦ mem_Ioi.mpr (by positivity)⟩
        have hslope : Tendsto
            (fun n : ℕ ↦ ((n : ℝ) + 1) • (w (t + 1 / ((n : ℝ) + 1)) - w t))
            atTop (𝓝 (deriv w t)) := by
          have h1 := hd.tendsto_slope_zero_right.comp hstep_tend
          simpa only [Function.comp_def, one_div, inv_inv] using h1
        refine hslope.congr' ?_
        have hev_lt : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / ((n : ℝ) + 1) < b - t :=
          tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds (sub_pos.mpr ht.2))
        refine hev_lt.mono fun n hn ↦ ?_
        have ht_Icc : t ∈ Icc a b := Ioo_subset_Icc_self ht
        have htd_Icc : t + 1 / ((n : ℝ) + 1) ∈ Icc a b :=
          ⟨by linarith [ht.1, (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))], by linarith⟩
        dsimp only [dq]
        rw [hw_ext_eq _ htd_Icc, hw_ext_eq _ ht_Icc]
      have haesm_Ioo : AEStronglyMeasurable (deriv w) (volume.restrict (Ioo a b)) :=
        aestronglyMeasurable_of_tendsto_ae atTop hdq_aesm hae_tend
      rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at haesm_Ioo
    have hlint_lt_top : ∫⁻ t in Ioc a b, ‖deriv w t‖ₑ ∂volume < ⊤ := by
      let g : ℕ → ℝ → ℝ≥0∞ := fun m t ↦
        let δ : ℝ := (b - a) / ((m : ℝ) + 2)
        (Ico a (b - δ)).indicator (fun s ↦ ‖δ⁻¹ • (w_ext (s + δ) - w_ext s)‖ₑ) t
      have hg_meas : ∀ m : ℕ, Measurable (g m) := fun m ↦ by
        let δ : ℝ := (b - a) / ((m : ℝ) + 2)
        exact (continuous_eNorm.comp (((hw_ext_cont.comp (continuous_id.add continuous_const)).sub
          hw_ext_cont).const_smul δ⁻¹)).measurable.indicator measurableSet_Ico
      have hg_bound : ∀ m : ℕ, ∫⁻ t in Ioo a b, g m t ∂volume ≤ eVariationOn w (Icc a b) := by
        intro m
        let δ : ℝ := (b - a) / ((m : ℝ) + 2)
        calc ∫⁻ t in Ioo a b, g m t ∂volume
            ≤ ∫⁻ t, g m t ∂volume := setLIntegral_le_lintegral (Ioo a b) (g m)
          _ = ∫⁻ t in Ico a (b - δ), ‖δ⁻¹ • (w_ext (t + δ) - w_ext t)‖ₑ ∂volume :=
                lintegral_indicator measurableSet_Ico _
          _ ≤ eVariationOn w (Icc a b) :=
                lintegral_Ico_uniform_dq_le hab_lt hw_ext_eq hw_ext_cont m
      have hae_liminf : ∀ᵐ t ∂(volume.restrict (Ioo a b)),
          ‖deriv w t‖ₑ = liminf (fun m ↦ g m t) atTop := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_diff_Ioo] with t ht hd
        have hδ_tend0 : Tendsto (fun m : ℕ ↦ (b - a) / ((m : ℝ) + 2)) atTop (𝓝 0) := by
          have h1 := (tendsto_const_nhds (x := b - a)).mul
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
          rw [mul_zero] at h1
          refine h1.congr fun m ↦ ?_
          simp only [Function.comp_def]
          push_cast
          ring
        have hδ_within : Tendsto (fun m : ℕ ↦ (b - a) / ((m : ℝ) + 2)) atTop (𝓝[>] 0) :=
          tendsto_nhdsWithin_iff.mpr ⟨hδ_tend0,
            Eventually.of_forall fun m ↦ mem_Ioi.mpr (div_pos (sub_pos.mpr hab_lt) (by positivity))⟩
        have hslope : Tendsto
            (fun m : ℕ ↦ ‖((b - a) / ((m : ℝ) + 2))⁻¹ •
              (w (t + (b - a) / ((m : ℝ) + 2)) - w t)‖ₑ)
            atTop (𝓝 ‖deriv w t‖ₑ) :=
          continuous_eNorm.continuousAt.tendsto.comp (hd.tendsto_slope_zero_right.comp hδ_within)
        have hgm_tend : Tendsto (fun m ↦ g m t) atTop (𝓝 ‖deriv w t‖ₑ) := by
          refine hslope.congr' ?_
          have hev_lt : ∀ᶠ m : ℕ in atTop, (b - a) / ((m : ℝ) + 2) < b - t :=
            hδ_tend0.eventually (Iio_mem_nhds (sub_pos.mpr ht.2))
          refine hev_lt.mono fun m hm ↦ ?_
          let δ : ℝ := (b - a) / ((m : ℝ) + 2)
          have ht_Ico : t ∈ Ico a (b - δ) := ⟨ht.1.le, by dsimp only [δ]; linarith⟩
          have ht_Icc : t ∈ Icc a b := Ioo_subset_Icc_self ht
          have htd_Icc : t + δ ∈ Icc a b :=
            ⟨by linarith [ht.1, div_pos (sub_pos.mpr hab_lt) (by positivity : (0 : ℝ) < (m : ℝ) +
              2)],
              by dsimp only [δ]; linarith⟩
          dsimp only [g]
          rw [indicator_of_mem ht_Ico, hw_ext_eq _ htd_Icc, hw_ext_eq _ ht_Icc]
        exact hgm_tend.liminf_eq.symm
      have hbv : eVariationOn w (Icc a b) < ⊤ := by
        have h := hw_ac.boundedVariationOn
        rw [uIcc_of_le hab] at h
        exact h.lt_top
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      calc ∫⁻ t in Ioo a b, ‖deriv w t‖ₑ ∂volume
          = ∫⁻ t in Ioo a b, liminf (fun m ↦ g m t) atTop ∂volume :=
              lintegral_congr_ae hae_liminf
        _ ≤ liminf (fun m ↦ ∫⁻ t in Ioo a b, g m t ∂volume) atTop :=
              lintegral_liminf_le' fun m ↦ (hg_meas m).aemeasurable
        _ ≤ eVariationOn w (Icc a b) :=
              liminf_le_of_frequently_le' (Eventually.of_forall hg_bound).frequently
        _ < ⊤ := hbv
    have hv_ii : IntervalIntegrable (deriv w) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr ⟨haesm_Ioc, hlint_lt_top⟩
    refine ODE.isAbsolutelyContinuousOn_iff.mpr ⟨deriv w, hv_ii, fun t ht ↦ ?_⟩
    ext m
    change w t m = w a m + (∫ s in a..t, deriv w s) m
    have hv_sub : IntervalIntegrable (deriv w) volume a t :=
      hv_ii.mono_set (by
        rw [uIcc_of_le ht.1, uIcc_of_le hab]
        exact Icc_subset_Icc_right ht.2)
    have hcomm : (coordEvalCLM m) (∫ s in a..t, deriv w s) =
        ∫ s in a..t, coordEvalCLM m (deriv w s) :=
      ((coordEvalCLM m).intervalIntegral_comp_comm hv_sub).symm
    have hcoord_ac : AbsolutelyContinuousOnInterval (fun s ↦ coordEvalCLM m (w s)) a t :=
      ((coordEvalCLM m).lipschitzWith.comp_absolutelyContinuousOnInterval hw_ac).mono (by
        rw [uIcc_of_le ht.1, uIcc_of_le hab]
        exact Icc_subset_Icc_right ht.2)
    have hftc : ∫ s in a..t, deriv (fun r ↦ coordEvalCLM m (w r)) s =
        coordEvalCLM m (w t) - coordEvalCLM m (w a) :=
      hcoord_ac.integral_deriv_eq_sub_of_finiteDimensional
    have hae_coord_deriv : ∀ᵐ s ∂(volume.restrict (Ioc a t)),
        deriv (fun r ↦ coordEvalCLM m (w r)) s = coordEvalCLM m (deriv w s) := by
      have hsub : ∀ᵐ s ∂(volume.restrict (Ioc a t)), DifferentiableAt ℝ w s :=
        ae_mono (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
          le_rfl) hw_diff
      exact hsub.mono fun s hs ↦
        ((coordEvalCLM m).hasFDerivAt.comp_hasDerivAt s hs.hasDerivAt).deriv
    have hint_coord_eq : ∫ s in a..t, deriv (fun r ↦ coordEvalCLM m (w r)) s =
        ∫ s in a..t, coordEvalCLM m (deriv w s) := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      exact integral_congr_ae hae_coord_deriv
    rw [← coordEvalCLM_apply m (w t), ← coordEvalCLM_apply m (w a),
      ← coordEvalCLM_apply m (∫ s in a..t, deriv w s), hcomm, ← hint_coord_eq, hftc]
    ring

/-- Every classical `AbsolutelyContinuousOnInterval` curve $w : \mathbb{R} \to
C_0(\mathbb{N}, \mathbb{R})$ on $[0, 1]$ that is Fréchet differentiable a.e. on $[0, 1]$ has
total-variation distance at least $2 / \pi$ from `rnpCounterexampleCurve`. -/
theorem le_eVariationOn_sub_rnpCounterexampleCurve_of_ae_differentiableAt
    {w : ℝ → C₀(ℕ, ℝ)} (hw_ac : AbsolutelyContinuousOnInterval w 0 1)
    (hw_diff : ∀ᵐ t ∂(volume.restrict (Icc 0 1)), DifferentiableAt ℝ w t) :
    ENNReal.ofReal (2 / Real.pi) ≤
      eVariationOn (fun t ↦ w t - rnpCounterexampleCurve t) (Icc 0 1) :=
  le_eVariationOn_sub_rnpCounterexampleCurve
    (isAbsolutelyContinuousOn_of_ae_differentiableAt_zeroAtInfty zero_le_one hw_ac hw_diff)

/-- **Refutation of sequential approximation in $C_0(\mathbb{N}, \mathbb{R})$**:
`rnpCounterexampleCurve` is `AbsolutelyContinuousOnInterval` on $[0, 1]$ and vanishes at both
endpoints under the nonzero continuous linear functional $\eta(f) = f(0)$, yet is nowhere Fréchet
differentiable on $\mathbb{R}$ and admits no sequence of a.e. differentiable
`AbsolutelyContinuousOnInterval` curves converging to it in total variation on $[0, 1]$. -/
theorem not_exists_ae_differentiableAt_ac_approx_of_rnpCounterexampleCurve :
    ∃ η : StrongDual ℝ C₀(ℕ, ℝ),
      η ≠ 0 ∧
      (∀ f : C₀(ℕ, ℝ), η f = f 0) ∧
      AbsolutelyContinuousOnInterval rnpCounterexampleCurve 0 1 ∧
      η (rnpCounterexampleCurve 0) = 0 ∧
      η (rnpCounterexampleCurve 1) = 0 ∧
      (∀ t : ℝ, ¬ DifferentiableAt ℝ rnpCounterexampleCurve t) ∧
      ¬ ∃ w_seq : ℕ → ℝ → C₀(ℕ, ℝ),
        (∀ n, AbsolutelyContinuousOnInterval (w_seq n) 0 1) ∧
        (∀ n, ∀ᵐ t ∂(volume.restrict (Icc 0 1)), DifferentiableAt ℝ (w_seq n) t) ∧
        Tendsto (fun n ↦ eVariationOn (fun t ↦ w_seq n t - rnpCounterexampleCurve t) (Icc 0 1))
          atTop (𝓝 0) := by
  let η : StrongDual ℝ C₀(ℕ, ℝ) := coordEvalCLM 0
  have hη_ne : η ≠ 0 := by
    let f₀ : C₀(ℕ, ℝ) :=
      { toFun := fun k ↦ if k = 0 then 1 else 0
        continuous_toFun := continuous_of_discreteTopology
        zero_at_infty' := by
          refine tendsto_const_nhds.congr' ?_
          change {k : ℕ | (0 : ℝ) = if k = 0 then 1 else 0} ∈ cocompact ℕ
          rw [mem_cocompact]
          refine ⟨({0} : Set ℕ), isCompact_singleton, fun k hk ↦ ?_⟩
          have hk0 : k ≠ 0 := by simpa using hk
          simp [hk0] }
    intro h0
    have h1 : η f₀ = 0 := by rw [h0]; rfl
    have h2 : η f₀ = 1 := by simp [η, coordEvalCLM_apply, f₀]
    linarith
  refine ⟨η, hη_ne, fun _ ↦ rfl, absolutelyContinuousOnInterval_rnpCounterexampleCurve,
    ?_, ?_, not_differentiableAt_rnpCounterexampleCurve, ?_⟩
  · simp [η, coordEvalCLM_apply]
  · simp [η, coordEvalCLM_apply, Real.sin_pi]
  · rintro ⟨w_seq, hw_ac, hw_diff, htend⟩
    have hle : ENNReal.ofReal (2 / Real.pi) ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun n ↦
        le_eVariationOn_sub_rnpCounterexampleCurve_of_ae_differentiableAt (hw_ac n) (hw_diff n)
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (2 / Real.pi) :=
      ENNReal.ofReal_pos.mpr (div_pos two_pos Real.pi_pos)
    exact (lt_of_lt_of_le hpos hle).false

/-- **Full-hypothesis counterexample to the unrepaired Theorem 3 on $C_0(\mathbb{N}, \mathbb{R})$**:
on the complete separable real Banach space $E = C_0(\mathbb{N}, \mathbb{R})$ and interval $[0, 1]$,
all standing and local hypotheses of Theorem 3 hold for $M(t) = \pi / 2 + 1$, $c = 1$,
$f_n(t, x) = \arctan(x_0) + \frac{1}{n + 1}$, $f(t, x) = \arctan(x_0)$, $\eta(x) = x_0$, and
$u = \text{rnpCounterexampleCurve}$, yet $u$ is nowhere Fréchet differentiable on $\mathbb{R}$
and cannot be approximated in total variation on $[0, 1]$ by any sequence of a.e. differentiable
`AbsolutelyContinuousOnInterval` curves. -/
theorem not_theorem3_unrepaired_zeroAtInfty :
    let E := C₀(ℕ, ℝ)
    let M : ℝ → ℝ := fun _ ↦ Real.pi / 2 + 1
    let c : ℝ := 1
    let f_seq : ℕ → ℝ → E → ℝ := fun n _ x ↦ Real.arctan (x 0) + 1 / ((n : ℝ) + 1)
    let f : ℝ → E → ℝ := fun _ x ↦ Real.arctan (x 0)
    let u : ℝ → E := rnpCounterexampleCurve
    CompleteSpace E ∧
    TopologicalSpace.SeparableSpace E ∧
    (∀ n, IsCaratheodoryIntegrand (f_seq n)) ∧
    IntegrableOn M (Icc (0 : ℝ) 1) volume ∧
    0 ≤ c ∧
    (∀ n, ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), ∀ x : E,
      |f_seq n t x| ≤ M t + c * ‖x‖) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : E, Tendsto (fun n ↦ f_seq n t x) atTop (𝓝 (f t x))) ∧
    (∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), ∀ x : E, |f t x| ≤ M t) ∧
    0 < volume (Icc (0 : ℝ) 1 ∩ noGlobalExtremaSet f) ∧
    ∃ η : StrongDual ℝ E,
      η ≠ 0 ∧
      (∀ x : E, η x = x 0) ∧
      AbsolutelyContinuousOnInterval u 0 1 ∧
      η (u 0) = 0 ∧
      η (u 1) = 0 ∧
      (∀ t : ℝ, ¬ DifferentiableAt ℝ u t) ∧
      ¬ ∃ u_seq : ℕ → ℝ → E,
        (∀ n, AbsolutelyContinuousOnInterval (u_seq n) 0 1) ∧
        (∀ n, ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), DifferentiableAt ℝ (u_seq n) t) ∧
        Tendsto (fun n ↦ eVariationOn (fun t ↦ u_seq n t - u t) (Icc (0 : ℝ) 1))
          atTop (𝓝 0) := by
  let E := C₀(ℕ, ℝ)
  let M : ℝ → ℝ := fun _ ↦ Real.pi / 2 + 1
  let f_seq : ℕ → ℝ → E → ℝ := fun n _ x ↦ Real.arctan (x 0) + 1 / ((n : ℝ) + 1)
  let f : ℝ → E → ℝ := fun _ x ↦ Real.arctan (x 0)
  have hf_seq : ∀ n, IsCaratheodoryIntegrand (f_seq n) := fun n ↦
    ⟨fun _ ↦ measurable_const,
     fun _ ↦ (Real.continuous_arctan.comp (coordEvalCLM 0).continuous).add
       (continuous_const : Continuous (fun _ : E ↦ (1 : ℝ) / ((n : ℝ) + 1)))⟩
  have hM : IntegrableOn M (Icc (0 : ℝ) 1) volume :=
    integrableOn_const measure_Icc_lt_top.ne
  have hbound_seq : ∀ n, ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), ∀ x : E,
      |f_seq n t x| ≤ M t + 1 * ‖x‖ := fun n ↦
    Eventually.of_forall fun t x ↦ by
      dsimp only [f_seq, M]
      rw [one_mul]
      have hat : |Real.arctan (x 0)| ≤ Real.pi / 2 :=
        abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan (x 0)).le, (Real.arctan_lt_pi_div_two (x 0)).le⟩
      have hdiv : |(1 : ℝ) / ((n : ℝ) + 1)| ≤ 1 := by
        rw [abs_of_pos (by positivity)]
        exact div_le_one_of_le₀ (by linarith) (by positivity)
      exact (abs_add_le _ _).trans (add_le_add hat hdiv) |>.trans
        (le_add_of_nonneg_right (norm_nonneg x))
  have hlim : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : E,
      Tendsto (fun n ↦ f_seq n t x) atTop (𝓝 (f t x)) := fun _ _ x ↦ by
    have h := (tendsto_const_nhds (x := Real.arctan (x 0))).add
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [f_seq, f, add_zero] using h
  have hbound_lim : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), ∀ x : E, |f t x| ≤ M t :=
    Eventually.of_forall fun _ x ↦ by
      dsimp only [f, M]
      have hat : |Real.arctan (x 0)| ≤ Real.pi / 2 :=
        abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan (x 0)).le, (Real.arctan_lt_pi_div_two (x 0)).le⟩
      linarith
  let diracZero : ℝ → C₀(ℕ, ℝ) := fun r ↦
    { toFun := fun k ↦ if k = 0 then r else 0
      continuous_toFun := continuous_of_discreteTopology
      zero_at_infty' := by
        refine tendsto_const_nhds.congr' ?_
        change {k : ℕ | (0 : ℝ) = if k = 0 then r else 0} ∈ cocompact ℕ
        rw [mem_cocompact]
        refine ⟨({0} : Set ℕ), isCompact_singleton, fun k hk ↦ ?_⟩
        have hk0 : k ≠ 0 := by simpa using hk
        simp [hk0] }
  have hD : 0 < volume (Icc (0 : ℝ) 1 ∩ noGlobalExtremaSet f) := by
    have hsub : Icc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 ∩ noGlobalExtremaSet f := by
      intro t ht
      refine ⟨ht, ?_⟩
      rw [mem_noGlobalExtremaSet_iff, hasNoGlobalExtrema_iff_forall_exists_lt_and_gt]
      intro y
      refine ⟨⟨diracZero (y 0 - 1), ?_⟩, ⟨diracZero (y 0 + 1), ?_⟩⟩
      · dsimp only [f]
        change Real.arctan (diracZero (y 0 - 1) 0) < Real.arctan (y 0)
        simp only [diracZero, ZeroAtInftyContinuousMap.coe_mk, ↓reduceIte]
        exact Real.arctan_strictMono (by linarith)
      · dsimp only [f]
        change Real.arctan (y 0) < Real.arctan (diracZero (y 0 + 1) 0)
        simp only [diracZero, ZeroAtInftyContinuousMap.coe_mk, ↓reduceIte]
        exact Real.arctan_strictMono (by linarith)
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Real.volume_Icc]
    norm_num
  obtain ⟨η, hη_ne, hη_apply, hu_ac, hu0, hu1, hu_ndiff, h_no_approx⟩ :=
    not_exists_ae_differentiableAt_ac_approx_of_rnpCounterexampleCurve
  exact ⟨completeSpace_zeroAtInfty_nat_real, separableSpace_zeroAtInfty_nat_real,
    hf_seq, hM, zero_le_one, hbound_seq, hlim, hbound_lim, hD,
    ⟨η, hη_ne, hη_apply, hu_ac, hu0, hu1, hu_ndiff, h_no_approx⟩⟩

end ZeroAtInftyBochnerAndRefutation

/-! ### 4. Joint-Satisfiability Witness for Theorem 3 -/

section Theorem3Witness

private abbrev witnessSeqL2 : Type := lp (fun _ : ℕ ↦ ℝ) 2

private lemma witnessSeqL2_not_finiteDimensional :
    ¬ FiniteDimensional ℝ witnessSeqL2 := by
  intro hfd
  have hli : LinearIndependent ℝ (fun i : ℕ ↦ lp.single 2 i (1 : ℝ)) :=
    lp.linearIndependent_single_one
  have hlt : #ℕ < ℵ₀ := hli.lt_aleph0_of_finiteDimensional
  rw [Cardinal.mk_nat] at hlt
  exact lt_irrefl ℵ₀ hlt

private noncomputable def witnessEuclidCoordZeroCLM :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x.ofLp 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun x ↦ by
      rw [one_mul, Real.norm_eq_abs]
      exact PiLp.norm_apply_le x 0

private lemma witnessEuclidCoordZeroCLM_apply (x : EuclideanSpace ℝ (Fin 2)) :
    witnessEuclidCoordZeroCLM x = x.ofLp 0 :=
  rfl

/-- **Non-degenerate joint-satisfiability witness for Theorem 3**:
simultaneously instantiates `constrained_approximation_bochner_ac` on the infinite-dimensional
separable Hilbert space $E = \ell^2(\mathbb{N}, \mathbb{R})$ (`a = 0`, `b = 1`, `r₀ = 0`, `r₁ = 1`,
non-constant curve $u(t) = t \, e_0$, $\eta(x) = x_0$,
$f_n(t, x) = \arctan(x_0) + \frac{1}{n + 1}$, $f(t, x) = \arctan(x_0)$,
$\lambda_n = \frac{\pi}{4} + \frac{1}{n + 1}$) and
`constrained_approximation_ac_of_finiteDimensional` on $\mathbb{R}^2$. -/
theorem witness_theorem3_bochner_and_finiteDim_ac :
    let E := lp (fun _ : ℕ ↦ ℝ) 2
    let e₀ : E := lp.single 2 0 (1 : ℝ)
    let u : ℝ → E := fun t ↦ t • e₀
    let f_seq : ℕ → ℝ → E → ℝ := fun n _ x ↦ Real.arctan (x 0) + 1 / ((n : ℝ) + 1)
    let f : ℝ → E → ℝ := fun _ x ↦ Real.arctan (x 0)
    let lam : ℕ → ℝ := fun n ↦ Real.pi / 4 + 1 / ((n : ℝ) + 1)
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let e₂ : E₂ := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let u₂ : ℝ → E₂ := fun t ↦ t • e₂
    let f₂_seq : ℕ → ℝ → E₂ → ℝ := fun n _ x ↦ Real.arctan (x.ofLp 0) + 1 / ((n : ℝ) + 1)
    let f₂ : ℝ → E₂ → ℝ := fun _ x ↦ Real.arctan (x.ofLp 0)
    ¬ FiniteDimensional ℝ E ∧
    TopologicalSpace.SeparableSpace E ∧
    u 0 ≠ u 1 ∧
    (∃ η : StrongDual ℝ E,
      η ≠ 0 ∧
      (∀ x : E, η x = x 0) ∧
      η (u 0) = 0 ∧
      η (u 1) = 1 ∧
      ∫ t in (0 : ℝ)..1, f t (deriv u t) = Real.pi / 4 ∧
      Tendsto lam atTop (𝓝 (∫ t in (0 : ℝ)..1, f t (deriv u t))) ∧
      ∃ (u_seq : ℕ → ℝ → E) (N : ℕ),
        TendstoInAC 0 1 u_seq u ∧
        (∀ n, AbsolutelyContinuousOnInterval (u_seq n) 0 1) ∧
        (∀ n, η (u_seq n 0) = 0) ∧
        (∀ n, η (u_seq n 1) = 1) ∧
        ∀ n ≥ N, ∫ t in (0 : ℝ)..1, f_seq n t (deriv (u_seq n) t) = lam n) ∧
    (FiniteDimensional ℝ E₂ ∧
      u₂ 0 ≠ u₂ 1 ∧
      ∃ η₂ : StrongDual ℝ E₂,
        η₂ ≠ 0 ∧
        (∀ x : E₂, η₂ x = x.ofLp 0) ∧
        η₂ (u₂ 0) = 0 ∧
        η₂ (u₂ 1) = 1 ∧
        ∫ t in (0 : ℝ)..1, f₂ t (deriv u₂ t) = Real.pi / 4 ∧
        Tendsto lam atTop (𝓝 (∫ t in (0 : ℝ)..1, f₂ t (deriv u₂ t))) ∧
        ∃ (u₂_seq : ℕ → ℝ → E₂) (N₂ : ℕ),
          (∀ n, AbsolutelyContinuousOnInterval (u₂_seq n) 0 1) ∧
          Tendsto (fun n ↦ acNorm 0 1 (fun t ↦ u₂_seq n t - u₂ t)) atTop (𝓝 0) ∧
          (∀ n, η₂ (u₂_seq n 0) = 0) ∧
          (∀ n, η₂ (u₂_seq n 1) = 1) ∧
          ∀ n ≥ N₂, ∫ t in (0 : ℝ)..1, f₂_seq n t (deriv (u₂_seq n) t) = lam n) := by
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let E := witnessSeqL2
  let e₀ : E := lp.single 2 0 (1 : ℝ)
  let u : ℝ → E := fun t ↦ t • e₀
  let f_seq : ℕ → ℝ → E → ℝ := fun n _ x ↦ Real.arctan (x 0) + 1 / ((n : ℝ) + 1)
  let f : ℝ → E → ℝ := fun _ x ↦ Real.arctan (x 0)
  let lam : ℕ → ℝ := fun n ↦ Real.pi / 4 + 1 / ((n : ℝ) + 1)
  have hSep : TopologicalSpace.SeparableSpace E := lp.separableSpace (by norm_num)
  let η : StrongDual ℝ E := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0
  have hη_apply : ∀ x : E, η x = x 0 := fun x ↦ lp.evalCLM_apply 0 x
  have he₀_zero : e₀ 0 = 1 := by simp [e₀]
  have hη_ne : η ≠ 0 := by
    intro h0
    have h1 : η e₀ = 0 := by rw [h0]; rfl
    rw [hη_apply, he₀_zero] at h1
    norm_num at h1
  have hu0 : η (u 0) = 0 := by
    rw [hη_apply]
    simp [u]
  have hu1 : η (u 1) = 1 := by
    rw [hη_apply]
    simp [u, he₀_zero]
  have hu_ne : u 0 ≠ u 1 := by
    intro h01
    have h := congrArg η h01
    rw [hu0, hu1] at h
    norm_num at h
  have hu_bochner : ODE.IsAbsolutelyContinuousOn u 0 1 := by
    refine ODE.isAbsolutelyContinuousOn_iff.mpr ⟨fun _ ↦ e₀, intervalIntegrable_const, fun t _ ↦ ?_⟩
    dsimp only [u]
    rw [intervalIntegral.integral_const, sub_zero, zero_smul, zero_add]
  have hderiv_u : ∀ t : ℝ, deriv u t = e₀ := fun t ↦ by
    have hd : HasDerivAt u ((1 : ℝ) • e₀) t := (hasDerivAt_id t).smul_const e₀
    rw [one_smul] at hd
    exact hd.deriv
  have hint_u : ∫ t in (0 : ℝ)..1, f t (deriv u t) = Real.pi / 4 := by
    have hcongr : (fun t ↦ f t (deriv u t)) = fun _ ↦ Real.pi / 4 := by
      ext t
      dsimp only [f]
      rw [hderiv_u t, he₀_zero, Real.arctan_one]
    rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  have hlam : Tendsto lam atTop (𝓝 (∫ t in (0 : ℝ)..1, f t (deriv u t))) := by
    rw [hint_u]
    have h := (tendsto_const_nhds (x := Real.pi / 4)).add
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [lam, add_zero] using h
  let M : ℝ → ℝ := fun _ ↦ Real.pi / 2 + 1
  have hM : IntegrableOn M (Icc (0 : ℝ) 1) volume :=
    integrableOn_const measure_Icc_lt_top.ne
  have hf_seq : ∀ n, IsCaratheodoryIntegrand (f_seq n) := fun n ↦
    ⟨fun _ ↦ measurable_const,
     fun _ ↦ (Real.continuous_arctan.comp η.continuous).add
       (continuous_const : Continuous (fun _ : E ↦ (1 : ℝ) / ((n : ℝ) + 1)))⟩
  have hbound_seq : ∀ n, ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), ∀ x : E,
      |f_seq n t x| ≤ M t + 1 * ‖x‖ := fun n ↦
    Eventually.of_forall fun t x ↦ by
      dsimp only [f_seq, M]
      rw [one_mul]
      have hat : |Real.arctan (x 0)| ≤ Real.pi / 2 :=
        abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan (x 0)).le, (Real.arctan_lt_pi_div_two (x 0)).le⟩
      have hdiv : |(1 : ℝ) / ((n : ℝ) + 1)| ≤ 1 := by
        rw [abs_of_pos (by positivity)]
        exact div_le_one_of_le₀ (by linarith) (by positivity)
      exact (abs_add_le _ _).trans (add_le_add hat hdiv) |>.trans
        (le_add_of_nonneg_right (norm_nonneg x))
  have hlim : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : E,
      Tendsto (fun n ↦ f_seq n t x) atTop (𝓝 (f t x)) := fun _ _ x ↦ by
    have h := (tendsto_const_nhds (x := Real.arctan (x 0))).add
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [f_seq, f, add_zero] using h
  have hbound_lim : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), ∀ x : E, |f t x| ≤ M t :=
    Eventually.of_forall fun _ x ↦ by
      dsimp only [f, M]
      have hat : |Real.arctan (x 0)| ≤ Real.pi / 2 :=
        abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan (x 0)).le, (Real.arctan_lt_pi_div_two (x 0)).le⟩
      linarith
  have hD : 0 < volume (Icc (0 : ℝ) 1 ∩ noGlobalExtremaSet f) := by
    have hsub : Icc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 ∩ noGlobalExtremaSet f := by
      intro t ht
      refine ⟨ht, ?_⟩
      rw [mem_noGlobalExtremaSet_iff, hasNoGlobalExtrema_iff_forall_exists_lt_and_gt]
      intro y
      refine ⟨⟨lp.single 2 0 (y 0 - 1), ?_⟩, ⟨lp.single 2 0 (y 0 + 1), ?_⟩⟩
      · dsimp only [f]
        simp only [lp.single_apply_self]
        exact Real.arctan_strictMono (by linarith)
      · dsimp only [f]
        simp only [lp.single_apply_self]
        exact Real.arctan_strictMono (by linarith)
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Real.volume_Icc]
    norm_num
  obtain ⟨u_seq, N, htend_ac, hu_seq_ac, hua_seq, hub_seq, hint_seq⟩ :=
    constrained_approximation_bochner_ac zero_le_one hf_seq hM zero_le_one hbound_seq hlim
      hbound_lim hD 0 1 hη_ne hu_bochner hu0 hu1 hlam
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let e₂ : E₂ := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let u₂ : ℝ → E₂ := fun t ↦ t • e₂
  let f₂_seq : ℕ → ℝ → E₂ → ℝ := fun n _ x ↦ Real.arctan (x.ofLp 0) + 1 / ((n : ℝ) + 1)
  let f₂ : ℝ → E₂ → ℝ := fun _ x ↦ Real.arctan (x.ofLp 0)
  let η₂ : StrongDual ℝ E₂ := witnessEuclidCoordZeroCLM
  have he₂_zero : e₂.ofLp 0 = 1 := by simp [e₂, EuclideanSpace.single]
  have hη₂_ne : η₂ ≠ 0 := by
    intro h0
    have h1 : η₂ e₂ = 0 := by rw [h0]; rfl
    rw [witnessEuclidCoordZeroCLM_apply, he₂_zero] at h1
    norm_num at h1
  have hu₂0 : η₂ (u₂ 0) = 0 := by
    rw [witnessEuclidCoordZeroCLM_apply]
    simp [u₂]
  have hu₂1 : η₂ (u₂ 1) = 1 := by
    rw [witnessEuclidCoordZeroCLM_apply]
    simp [u₂, he₂_zero]
  have hu₂_ne : u₂ 0 ≠ u₂ 1 := by
    intro h01
    have h := congrArg η₂ h01
    rw [hu₂0, hu₂1] at h
    norm_num at h
  have hu₂_bochner : ODE.IsAbsolutelyContinuousOn u₂ 0 1 := by
    refine ODE.isAbsolutelyContinuousOn_iff.mpr ⟨fun _ ↦ e₂, intervalIntegrable_const, fun t _ ↦ ?_⟩
    dsimp only [u₂]
    rw [intervalIntegral.integral_const, sub_zero, zero_smul, zero_add]
  have hu₂_ac : AbsolutelyContinuousOnInterval u₂ 0 1 :=
    isAbsolutelyContinuousOn_imp_absolutelyContinuousOnInterval zero_le_one hu₂_bochner
  have hderiv_u₂ : ∀ t : ℝ, deriv u₂ t = e₂ := fun t ↦ by
    have hd : HasDerivAt u₂ ((1 : ℝ) • e₂) t := (hasDerivAt_id t).smul_const e₂
    rw [one_smul] at hd
    exact hd.deriv
  have hint_u₂ : ∫ t in (0 : ℝ)..1, f₂ t (deriv u₂ t) = Real.pi / 4 := by
    have hcongr : (fun t ↦ f₂ t (deriv u₂ t)) = fun _ ↦ Real.pi / 4 := by
      ext t
      dsimp only [f₂]
      rw [hderiv_u₂ t, he₂_zero, Real.arctan_one]
    rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  have hlam₂ : Tendsto lam atTop (𝓝 (∫ t in (0 : ℝ)..1, f₂ t (deriv u₂ t))) := by
    rw [hint_u₂]
    have h := (tendsto_const_nhds (x := Real.pi / 4)).add
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [lam, add_zero] using h
  have hf₂_seq : ∀ n, IsCaratheodoryIntegrand (f₂_seq n) := fun n ↦
    ⟨fun _ ↦ measurable_const,
     fun _ ↦ (Real.continuous_arctan.comp η₂.continuous).add
       (continuous_const : Continuous (fun _ : E₂ ↦ (1 : ℝ) / ((n : ℝ) + 1)))⟩
  have hbound₂_seq : ∀ n, ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), ∀ x : E₂,
      |f₂_seq n t x| ≤ M t + 1 * ‖x‖ := fun n ↦
    Eventually.of_forall fun t x ↦ by
      dsimp only [f₂_seq, M]
      rw [one_mul]
      have hat : |Real.arctan (x.ofLp 0)| ≤ Real.pi / 2 :=
        abs_le.mpr
          ⟨(Real.neg_pi_div_two_lt_arctan (x.ofLp 0)).le,
           (Real.arctan_lt_pi_div_two (x.ofLp 0)).le⟩
      have hdiv : |(1 : ℝ) / ((n : ℝ) + 1)| ≤ 1 := by
        rw [abs_of_pos (by positivity)]
        exact div_le_one_of_le₀ (by linarith) (by positivity)
      exact (abs_add_le _ _).trans (add_le_add hat hdiv) |>.trans
        (le_add_of_nonneg_right (norm_nonneg x))
  have hlim₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : E₂,
      Tendsto (fun n ↦ f₂_seq n t x) atTop (𝓝 (f₂ t x)) := fun _ _ x ↦ by
    have h := (tendsto_const_nhds (x := Real.arctan (x.ofLp 0))).add
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [f₂_seq, f₂, add_zero] using h
  have hbound₂_lim : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), ∀ x : E₂, |f₂ t x| ≤ M t :=
    Eventually.of_forall fun _ x ↦ by
      dsimp only [f₂, M]
      have hat : |Real.arctan (x.ofLp 0)| ≤ Real.pi / 2 :=
        abs_le.mpr
          ⟨(Real.neg_pi_div_two_lt_arctan (x.ofLp 0)).le,
           (Real.arctan_lt_pi_div_two (x.ofLp 0)).le⟩
      linarith
  have hD₂ : 0 < volume (Icc (0 : ℝ) 1 ∩ noGlobalExtremaSet f₂) := by
    have hsub : Icc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 ∩ noGlobalExtremaSet f₂ := by
      intro t ht
      refine ⟨ht, ?_⟩
      rw [mem_noGlobalExtremaSet_iff, hasNoGlobalExtrema_iff_forall_exists_lt_and_gt]
      intro y
      refine ⟨⟨EuclideanSpace.single (0 : Fin 2) (y.ofLp 0 - 1), ?_⟩,
        ⟨EuclideanSpace.single (0 : Fin 2) (y.ofLp 0 + 1), ?_⟩⟩
      · dsimp only [f₂]
        simp only [EuclideanSpace.single, PiLp.ofLp_single, Pi.single_eq_same]
        exact Real.arctan_strictMono (by linarith)
      · dsimp only [f₂]
        simp only [EuclideanSpace.single, PiLp.ofLp_single, Pi.single_eq_same]
        exact Real.arctan_strictMono (by linarith)
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Real.volume_Icc]
    norm_num
  obtain ⟨u₂_seq, N₂, hu₂_seq_ac, htend₂_ac, hu₂a_seq, hu₂b_seq, hint₂_seq⟩ :=
    constrained_approximation_ac_of_finiteDimensional zero_le_one hf₂_seq hM zero_le_one hbound₂_seq
      hlim₂ hbound₂_lim hD₂ 0 1 hη₂_ne hu₂_ac hu₂0 hu₂1 hlam₂
  exact ⟨witnessSeqL2_not_finiteDimensional, hSep, hu_ne,
    ⟨η, hη_ne, hη_apply, hu0, hu1, hint_u, hlam,
      ⟨u_seq, N, htend_ac, hu_seq_ac, hua_seq, hub_seq, hint_seq⟩⟩,
    ⟨inferInstance, hu₂_ne,
      ⟨η₂, hη₂_ne, witnessEuclidCoordZeroCLM_apply, hu₂0, hu₂1, hint_u₂, hlam₂,
        ⟨u₂_seq, N₂, hu₂_seq_ac, htend₂_ac, hu₂a_seq, hu₂b_seq, hint₂_seq⟩⟩⟩⟩

end Theorem3Witness

end Papers.arxiv_2512_08347
