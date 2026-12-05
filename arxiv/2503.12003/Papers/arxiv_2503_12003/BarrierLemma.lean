module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Usevitch, Jackson Sahleen, "Safety
   for Time-Varying Parameterized Sets Using Control Barrier Function Methods",
   arXiv:2503.12003, https://arxiv.org/abs/2503.12003v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12003.DistanceKKTDefs
public import Papers.arxiv_2503_12003.LogSumExpSet

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Section III-C (Part 1): Safety Implication, Lemma 8 (CBF Comparison), and CBF-QP Properties

This module formalizes the first part of Section III-C (`\label{sec:computing_safe_input}`,
`root.tex:423-477`) of James Usevitch and Jackson Sahleen, *"Safety for Time-Varying Parameterized
Sets Using Control Barrier Function Methods"* (`arXiv:2503.12003v1`):

1. **Safety Implication of $h_j(\bm \lambda_E, \bm \lambda_j) \ge 0$ (`root.tex:427-434`)**:
   `lseMinSqDist_nonpos_of_not_disjoint`, `disjoint_lseOverapproxSet_of_setCbf_nonneg`, and
   `disjoint_unsafeSet_of_forall_setCbf_nonneg`.
2. **Lemma 8 (`\label{lem:hdot_geq_0}`, `\cite{glotfelter2017nonsmooth}, Lemma 2`,
   `root.tex:437-440`)**:
   - Right-derivative form: `nonneg_of_hasDerivWithinAt_ge_neg_extendedClassK`,
     `exists_classKL_and_nonneg_of_deriv_ge_neg_extendedClassK` (with `LocallyLipschitz α`), and
     `gt_neg_of_hasDerivWithinAt_ge_neg_extendedClassK`.
   - Absolutely continuous / almost-everywhere derivative form (matching `root.tex:439` directly):
     `nonneg_of_ae_deriv_ge_neg_extendedClassK` and
     `exists_classKL_and_nonneg_of_ae_deriv_ge_neg_extendedClassK`.
3. **CBF-QP Convexity, Closedness, Uniqueness, and Chain Rule (`root.tex:443-477`)**:
   `hasDerivAt_setCbf_eq_cbfLieDerivLHS`, `cbfLieDerivLHS_affine_comb`,
   `convex_feasibleSafeControlSet`, `isClosed_feasibleSafeControlSet`, and
   `unique_isSafeControlQPOptimal`.
-/

public section

namespace Papers.arxiv_2503_12003

open ContDiff Filter Matrix MeasureTheory Metric Set Topology
open scoped NNReal RealInnerProductSpace

/-! ## 1. Safety Implication of $h_j(\bm \lambda_E, \bm \lambda_j) \ge 0$ (`root.tex:427-434`) -/

private theorem bddBelow_image_halfNormSubSq {N : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))) :
    BddBelow ((fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      halfNormSubSq p.1 p.2) '' S) := by
  refine ⟨0, ?_⟩; rintro _ ⟨p, _, rfl⟩; exact halfNormSubSq_nonneg p.1 p.2

/-- If $(S_E)_\epsilon^+(\bm \lambda_E)$ and $(\overline{S}_j)_\epsilon^+(\bm \lambda_j)$ are not
disjoint, then $d_\epsilon^+(\bm \lambda_E, \bm \lambda_j) \le 0$. -/
theorem lseMinSqDist_nonpos_of_not_disjoint {N ME Mj nFE nFj : ℕ}
    {FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ}
    {Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ}
    {ε : ℝ} {lamE : EuclideanSpace ℝ (Fin ME)} {lamj : EuclideanSpace ℝ (Fin Mj)}
    (hNotDisj : ¬ Disjoint (lseOverapproxSet FE ε lamE) (lseOverapproxSet Fj ε lamj)) :
    lseMinSqDist FE Fj ε lamE lamj ≤ 0 := by
  rw [Set.not_disjoint_iff] at hNotDisj
  rcases hNotDisj with ⟨x, hxE, hxj⟩
  rw [lseMinSqDist_def]
  exact csInf_le (bddBelow_image_halfNormSubSq _)
    ⟨(x, x), mem_lseDistFeasibleSet_iff.mpr ⟨hxE, hxj⟩, halfNormSubSq_self x⟩

/-- If $R > 0$ and $h_j(\bm \lambda_E, \bm \lambda_j) \ge 0$, then
$(S_E)_\epsilon^+(\bm \lambda_E)$ and $(\overline{S}_j)_\epsilon^+(\bm \lambda_j)$ are disjoint;
and under $S_E(\bm \lambda_E) \subseteq (S_E)_\epsilon^+(\bm \lambda_E)$ and
$\mathrm{cl}(\overline{S}_j(\bm \lambda_j)) \subseteq (\overline{S}_j)_\epsilon^+(\bm \lambda_j)$,
$S_E(\bm \lambda_E)$ is disjoint from $\mathrm{cl}(\overline{S}_j(\bm \lambda_j))$ and
$\overline{S}_j(\bm \lambda_j)$ (`root.tex:431-434`). -/
theorem disjoint_lseOverapproxSet_of_setCbf_nonneg {N ME Mj nFE nFj : ℕ}
    {SE : EuclideanSpace ℝ (Fin ME) → Set (EuclideanSpace ℝ (Fin N))}
    {Sbarj : EuclideanSpace ℝ (Fin Mj) → Set (EuclideanSpace ℝ (Fin N))}
    {FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ}
    {Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ}
    {ε R : ℝ} {lamE : EuclideanSpace ℝ (Fin ME)} {lamj : EuclideanSpace ℝ (Fin Mj)}
    (hR : 0 < R) (hCbf : 0 ≤ setCbf FE Fj ε R lamE lamj)
    (hSE : SE lamE ⊆ lseOverapproxSet FE ε lamE)
    (hSbar : closure (Sbarj lamj) ⊆ lseOverapproxSet Fj ε lamj) :
    Disjoint (lseOverapproxSet FE ε lamE) (lseOverapproxSet Fj ε lamj) ∧
      Disjoint (SE lamE) (closure (Sbarj lamj)) ∧ Disjoint (SE lamE) (Sbarj lamj) := by
  have hDisjOver : Disjoint (lseOverapproxSet FE ε lamE) (lseOverapproxSet Fj ε lamj) := by
    by_contra hNotDisj
    linarith [lseMinSqDist_nonpos_of_not_disjoint hNotDisj, setCbf_nonneg_iff.mp hCbf]
  have hDisjCl : Disjoint (SE lamE) (closure (Sbarj lamj)) := hDisjOver.mono hSE hSbar
  exact ⟨hDisjOver, hDisjCl, hDisjCl.mono_right subset_closure⟩

/-- Under Assumption 1 (`UnsafeUnionAssumption S proj Sbar`), if $R > 0$,
$S_E(\bm \lambda_E) \subseteq (S_E)_\epsilon^+(\bm \lambda_E)$,
$\mathrm{cl}(\overline{S}_j(\bm \lambda_j)) \subseteq (\overline{S}_j)_\epsilon^+(\bm \lambda_j)$
for all $j$, and $h_j(\bm \lambda_E, \bm \lambda_j) \ge 0$ for all $j = 1, \dots, J$, then
$S_E(\bm \lambda_E) \cap \overline{S}(\bm \lambda) = \emptyset$ and
$S_E(\bm \lambda_E) \subseteq S(\bm \lambda)$ (`root.tex:427-434`). -/
theorem disjoint_unsafeSet_of_forall_setCbf_nonneg {N ME M J nFE : ℕ} {Mj nFj : Fin J → ℕ}
    {SE : EuclideanSpace ℝ (Fin ME) → Set (EuclideanSpace ℝ (Fin N))}
    {S : EuclideanSpace ℝ (Fin M) → Set (EuclideanSpace ℝ (Fin N))}
    {proj : ∀ j : Fin J, EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin (Mj j))}
    {Sbar : ∀ j : Fin J, EuclideanSpace ℝ (Fin (Mj j)) → Set (EuclideanSpace ℝ (Fin N))}
    {FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ}
    {Fj : ∀ j : Fin J, Fin (nFj j) → EuclideanSpace ℝ (Fin N) →
      EuclideanSpace ℝ (Fin (Mj j)) → ℝ}
    {ε R : ℝ} {lamE : EuclideanSpace ℝ (Fin ME)} {lam : EuclideanSpace ℝ (Fin M)}
    (hUnsafe : UnsafeUnionAssumption S proj Sbar) (hR : 0 < R)
    (hSE : SE lamE ⊆ lseOverapproxSet FE ε lamE)
    (hSbar : ∀ j : Fin J,
      closure (Sbar j (proj j lam)) ⊆ lseOverapproxSet (Fj j) ε (proj j lam))
    (hCbf : ∀ j : Fin J, 0 ≤ setCbf FE (Fj j) ε R lamE (proj j lam)) :
    Disjoint (SE lamE) (unsafeSet S lam) ∧ SE lamE ⊆ S lam := by
  have hDisjUnion : Disjoint (SE lamE) (⋃ j : Fin J, closure (Sbar j (proj j lam))) :=
    Set.disjoint_iUnion_right.mpr fun j ↦
      (disjoint_lseOverapproxSet_of_setCbf_nonneg hR (hCbf j) hSE (hSbar j)).2.1
  have hDisjUnsafe : Disjoint (SE lamE) (unsafeSet S lam) :=
    hDisjUnion.mono_right (unsafeUnionAssumption_iff.mp hUnsafe lam)
  refine ⟨hDisjUnsafe, ?_⟩
  rwa [unsafeSet_def, Set.disjoint_compl_right_iff_subset] at hDisjUnsafe

/-! ## 2. Lemma 8: Forward Nonnegativity and Class-$\mathcal{KL}$ Bound (`root.tex:437-440`) -/

private theorem exists_last_ge_of_continuousOn {g : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (hga : c ≤ g a) (hgb : g b < c) :
    ∃ τ ∈ Ico a b, g τ = c ∧ ∀ s ∈ Icc τ b, g s ≤ c := by
  let A : Set ℝ := {s ∈ Icc a b | c ≤ g s}
  have hA_closed : IsClosed A := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let τ := sSup A
  have hmem : τ ∈ A := hA_closed.csSup_mem ⟨a, ⟨le_rfl, hab⟩, hga⟩ ⟨b, fun _ hs ↦ hs.1.2⟩
  have hlt : τ < b := lt_of_le_of_ne hmem.1.2 fun h ↦ by linarith [h ▸ hmem.2]
  have hle_after : ∀ s ∈ Ioc τ b, g s ≤ c := fun s hs ↦ by
    by_contra hnot
    exact (not_le_of_gt hs.1)
      (le_csSup ⟨b, fun _ h ↦ h.1.2⟩ ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, (not_le.mp hnot).le⟩)
  have hle_τ : g τ ≤ c := by
    have hcont : ContinuousWithinAt g (Ioc τ b) τ :=
      (hg τ hmem.1).mono fun s hs ↦ ⟨hmem.1.1.trans hs.1.le, hs.2⟩
    have hne : (𝓝[Ioc τ b] τ).NeBot := by rw [nhdsWithin_Ioc_eq_nhdsGT hlt]; infer_instance
    exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ hle_after s hs)
  refine ⟨τ, ⟨hmem.1.1, hlt⟩, le_antisymm hle_τ hmem.2, fun s hs ↦ ?_⟩
  exact hs.1.eq_or_lt.elim (fun h ↦ h ▸ hle_τ) fun hgt ↦ hle_after s ⟨hgt, hs.2⟩

/-- **Lemma 8 (Forward Nonnegativity, Right-Derivative Form)** (`\label{lem:hdot_geq_0}`,
`\cite{glotfelter2017nonsmooth}, Lemma 2`, `root.tex:437-440`): if $\alpha : \mathbb{R} \to
\mathbb{R}$ is an extended class-$\mathcal{K}$ function, $h : \mathbb{R} \to \mathbb{R}$ is
continuous on $[t_0, t_1]$ with $h(t_0) \ge 0$, and $\dot{h}(t) \ge -\alpha(h(t))$ on $[t_0, t_1)$,
then $h(t) \ge 0$ for all $t \in [t_0, t_1]$. -/
theorem nonneg_of_hasDerivWithinAt_ge_neg_extendedClassK {α h h' : ℝ → ℝ} {t0 t1 : ℝ}
    (hα : IsExtendedClassK α) (hh_cont : ContinuousOn h (Icc t0 t1)) (hh0 : 0 ≤ h t0)
    (hh_deriv : ∀ t ∈ Ico t0 t1, HasDerivWithinAt h (h' t) (Ici t) t)
    (hh_ge : ∀ t ∈ Ico t0 t1, -α (h t) ≤ h' t) :
    ∀ t ∈ Icc t0 t1, 0 ≤ h t := by
  obtain ⟨_, hα0, hα_mono⟩ := isExtendedClassK_iff.mp hα
  intro t ht
  by_contra hlt; push Not at hlt
  obtain ⟨τ, hτ, hτ_zero, hle_zero⟩ :=
    exists_last_ge_of_continuousOn ht.1 (hh_cont.mono (Icc_subset_Icc_right ht.2)) hh0 hlt
  have hsub : Icc τ t ⊆ Icc t0 t1 := fun s hs ↦ ⟨hτ.1.trans hs.1, hs.2.trans ht.2⟩
  have hV_cont : ContinuousOn (fun s ↦ -h s) (Icc τ t) := (hh_cont.mono hsub).neg
  have hV_deriv : ∀ s ∈ Ico τ t, HasDerivWithinAt (fun u ↦ -h u) (-h' s) (Ici s) s :=
    fun s hs ↦ (hh_deriv s ⟨hτ.1.trans hs.1, hs.2.trans_le ht.2⟩).neg
  have hV_le : ∀ s ∈ Ico τ t, -h' s ≤ -(0 : ℝ) * (-h s) := by
    intro s hs
    have hα_nonpos : α (h s) ≤ 0 := by
      rw [← hα0]; exact hα_mono.monotone (hle_zero s (Ico_subset_Icc_self hs))
    linarith [hh_ge s ⟨hτ.1.trans hs.1, hs.2.trans_le ht.2⟩]
  have hbound := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
    hV_cont hV_deriv hV_le ⟨hτ.2.le, le_rfl⟩
  rw [hτ_zero, neg_zero, zero_mul] at hbound; linarith

/-- Elementary linear domination on $[0, a]$ for a locally Lipschitz extended class-$\mathcal{K}$
function: from local Lipschitzness at $0$ and monotonicity on $[\delta, a]$, there exists $c > 0$
such that $\alpha(r) \le c r$ for all $r \in [0, a]$. -/
private theorem exists_pos_mul_ge_on_Icc_of_locallyLipschitz {α : ℝ → ℝ} {a : ℝ}
    (hα : IsExtendedClassK α) (hLip : LocallyLipschitz α) (ha : 0 ≤ a) :
    ∃ c : ℝ, 0 < c ∧ ∀ r ∈ Icc 0 a, α r ≤ c * r := by
  obtain ⟨_, hα0, hα_mono⟩ := isExtendedClassK_iff.mp hα
  obtain ⟨K0, t, ht_nhds, hLip0⟩ := hLip 0
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp ht_nhds
  let c : ℝ := max (max (K0 : ℝ) (α a / δ)) 1
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  have hc_K0 : (K0 : ℝ) ≤ c := (le_max_left _ _).trans (le_max_left _ 1)
  have hc_div : α a / δ ≤ c := (le_max_right _ _).trans (le_max_left _ 1)
  refine ⟨c, hc_pos, fun r hr ↦ ?_⟩
  by_cases hlt : r < δ
  · have hr_mem : r ∈ t := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr.1]; exact hlt)
    have h0_mem : (0 : ℝ) ∈ t := hball (Metric.mem_ball_self hδ_pos)
    have hα_nonneg : 0 ≤ α r := by rw [← hα0]; exact hα_mono.monotone hr.1
    have hdist := hLip0.dist_le_mul r hr_mem 0 h0_mem
    rw [hα0, Real.dist_eq, sub_zero, abs_of_nonneg hα_nonneg,
      Real.dist_eq, sub_zero, abs_of_nonneg hr.1] at hdist
    exact hdist.trans (mul_le_mul_of_nonneg_right hc_K0 hr.1)
  · push Not at hlt
    have hα_le_a : α r ≤ α a := hα_mono.monotone hr.2
    have hαa_nonneg : 0 ≤ α a := by rw [← hα0]; exact hα_mono.monotone ha
    have h1 : α a ≤ (α a / δ) * r := by
      have hmul : α a / δ * δ ≤ α a / δ * r :=
        mul_le_mul_of_nonneg_left hlt (div_nonneg hαa_nonneg hδ_pos.le)
      rwa [div_mul_cancel₀ _ hδ_pos.ne'] at hmul
    exact hα_le_a.trans (h1.trans (mul_le_mul_of_nonneg_right hc_div hr.1))

/-- **Lemma 8 (Locally Lipschitz, Right-Derivative Form)** (`\label{lem:hdot_geq_0}`,
`\cite{glotfelter2017nonsmooth}, Lemma 2`, `root.tex:437-440`): if $\alpha : \mathbb{R} \to
\mathbb{R}$ is a locally Lipschitz extended class-$\mathcal{K}$ function, $h$ is continuous on
$[t_0, t_1]$ with $h(t_0) \ge 0$, and $\dot{h}(t) \ge -\alpha(h(t))$ on $[t_0, t_1)$, then there
exists a class-$\mathcal{KL}$ function $\beta$ such that $\beta(h(t_0), t - t_0) \le h(t)$ and
$0 \le h(t)$ for all $t \in [t_0, t_1]$. -/
theorem exists_classKL_and_nonneg_of_deriv_ge_neg_extendedClassK
    {α h h' : ℝ → ℝ} {t0 t1 : ℝ}
    (hα : IsExtendedClassK α) (hLip : LocallyLipschitz α)
    (hh_cont : ContinuousOn h (Icc t0 t1)) (hh0 : 0 ≤ h t0)
    (hh_deriv : ∀ t ∈ Ico t0 t1, HasDerivWithinAt h (h' t) (Ici t) t)
    (hh_ge : ∀ t ∈ Ico t0 t1, -α (h t) ≤ h' t) :
    ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
      ∀ t ∈ Icc t0 t1, β (h t0) (t - t0) ≤ h t ∧ 0 ≤ h t := by
  obtain ⟨c, hc_pos, hc_bound⟩ := exists_pos_mul_ge_on_Icc_of_locallyLipschitz hα hLip hh0
  refine ⟨fun r s ↦ 1 * r * Real.exp (-c * s), ODE.isClassKL_mul_exp zero_lt_one hc_pos, ?_⟩
  have hnonneg : ∀ t ∈ Icc t0 t1, 0 ≤ h t :=
    nonneg_of_hasDerivWithinAt_ge_neg_extendedClassK hα hh_cont hh0 hh_deriv hh_ge
  intro t ht; refine ⟨?_, hnonneg t ht⟩; dsimp only; rw [one_mul]
  by_cases hge : h t0 ≤ h t
  · have hexp : Real.exp (-c * (t - t0)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    exact (mul_le_of_le_one_right hh0 hexp).trans hge
  · push Not at hge
    obtain ⟨τ, hτ, hτ_eq, hle_h0⟩ :=
      exists_last_ge_of_continuousOn ht.1 (hh_cont.mono (Icc_subset_Icc_right ht.2)) le_rfl hge
    have hsub : Icc τ t ⊆ Icc t0 t1 := fun s hs ↦ ⟨hτ.1.trans hs.1, hs.2.trans ht.2⟩
    have hV_cont : ContinuousOn (fun s ↦ -h s) (Icc τ t) := (hh_cont.mono hsub).neg
    have hV_deriv : ∀ s ∈ Ico τ t, HasDerivWithinAt (fun u ↦ -h u) (-h' s) (Ici s) s :=
      fun s hs ↦ (hh_deriv s ⟨hτ.1.trans hs.1, hs.2.trans_le ht.2⟩).neg
    have hV_le : ∀ s ∈ Ico τ t, -h' s ≤ -c * (-h s) := by
      intro s hs
      have hs_Icc : s ∈ Icc t0 t1 := hsub (Ico_subset_Icc_self hs)
      have hα_le : α (h s) ≤ c * h s :=
        hc_bound (h s) ⟨hnonneg s hs_Icc, hle_h0 s (Ico_subset_Icc_self hs)⟩
      linarith [hh_ge s ⟨hτ.1.trans hs.1, hs.2.trans_le ht.2⟩]
    have hbound := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
      hV_cont hV_deriv hV_le ⟨hτ.2.le, le_rfl⟩
    rw [hτ_eq, ← neg_mul] at hbound
    have hbound' : h t0 * Real.exp (-c * (t - τ)) ≤ h t := by linarith
    have hexp_mono : Real.exp (-c * (t - t0)) ≤ Real.exp (-c * (t - τ)) :=
      Real.exp_le_exp.mpr (by nlinarith [hτ.1])
    exact (mul_le_mul_of_nonneg_left hexp_mono hh0).trans hbound'

/-- **Lemma 8 (Forward Nonnegativity, Absolutely Continuous / a.e. Form)**
(`\label{lem:hdot_geq_0}`, `\cite{glotfelter2017nonsmooth}, Lemma 2`, `root.tex:437-440`):
if $\alpha$ is an extended class-$\mathcal{K}$ function, $h : [t_0, t_1] \to \mathbb{R}$ is
absolutely continuous (`AbsolutelyContinuousOnInterval h t0 t1`), $\dot{h}(s) \ge -\alpha(h(s))$
for almost every $s \in [t_0, t_1]$, and $h(t_0) \ge 0$, then $h(t) \ge 0$ for all
$t \in [t_0, t_1]$. -/
theorem nonneg_of_ae_deriv_ge_neg_extendedClassK {α h : ℝ → ℝ} {t0 t1 : ℝ}
    (hα : IsExtendedClassK α) (hh_ac : AbsolutelyContinuousOnInterval h t0 t1) (hh0 : 0 ≤ h t0)
    (hh_ae : ∀ᵐ s ∂(volume.restrict (Icc t0 t1)), -α (h s) ≤ deriv h s) :
    ∀ t ∈ Icc t0 t1, 0 ≤ h t := by
  obtain ⟨_, hα0, hα_mono⟩ := isExtendedClassK_iff.mp hα
  intro t ht
  have ht01 : t0 ≤ t1 := ht.1.trans ht.2
  have hh_cont : ContinuousOn h (Icc t0 t1) := by
    simpa [uIcc_of_le ht01] using hh_ac.continuousOn
  by_contra hlt; push Not at hlt
  obtain ⟨τ, hτ, hτ_zero, hle_zero⟩ :=
    exists_last_ge_of_continuousOn ht.1 (hh_cont.mono (Icc_subset_Icc_right ht.2)) hh0 hlt
  have hsub_Icc : Icc τ t ⊆ Icc t0 t1 := fun s hs ↦ ⟨hτ.1.trans hs.1, hs.2.trans ht.2⟩
  have h_ae_sub : ∀ᵐ s ∂(volume.restrict (Icc τ t)), 0 ≤ deriv h s := by
    have h1 : ∀ᵐ s ∂(volume.restrict (Icc τ t)), -α (h s) ≤ deriv h s :=
      ae_restrict_of_ae_restrict_of_subset hsub_Icc hh_ae
    filter_upwards [h1, ae_restrict_mem measurableSet_Icc] with s hs_ge hs_mem
    have hα_nonpos : α (h s) ≤ 0 := by
      rw [← hα0]; exact hα_mono.monotone (hle_zero s hs_mem)
    linarith
  have hint_nonneg : 0 ≤ ∫ s in τ..t, deriv h s :=
    intervalIntegral.integral_nonneg_of_ae_restrict hτ.2.le h_ae_sub
  have hh_ac_sub : AbsolutelyContinuousOnInterval h τ t :=
    hh_ac.mono (by rw [uIcc_of_le hτ.2.le, uIcc_of_le ht01]; exact hsub_Icc)
  rw [hh_ac_sub.integral_deriv_eq_sub, hτ_zero, sub_zero] at hint_nonneg
  linarith

/-- **Lemma 8 (Full Absolutely Continuous / a.e. Form with Class-$\mathcal{KL}$ Bound)**
(`\label{lem:hdot_geq_0}`, `\cite{glotfelter2017nonsmooth}, Lemma 2`, `root.tex:437-440`):
if $\alpha : \mathbb{R} \to \mathbb{R}$ is locally Lipschitz and extended class-$\mathcal{K}$,
$h : [t_0, t_1] \to \mathbb{R}$ is absolutely continuous
(`AbsolutelyContinuousOnInterval h t0 t1`), $\dot{h}(s) \ge -\alpha(h(s))$ for almost every
$s \in [t_0, t_1]$, and $h(t_0) \ge 0$, then there exists a class-$\mathcal{KL}$ function $\beta$
such that $\beta(h(t_0), t - t_0) \le h(t)$ and $0 \le h(t)$ for all $t \in [t_0, t_1]$. -/
theorem exists_classKL_and_nonneg_of_ae_deriv_ge_neg_extendedClassK
    {α h : ℝ → ℝ} {t0 t1 : ℝ}
    (hα : IsExtendedClassK α) (hLip : LocallyLipschitz α)
    (hh_ac : AbsolutelyContinuousOnInterval h t0 t1) (hh0 : 0 ≤ h t0)
    (hh_ae : ∀ᵐ s ∂(volume.restrict (Icc t0 t1)), -α (h s) ≤ deriv h s) :
    ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
      ∀ t ∈ Icc t0 t1, β (h t0) (t - t0) ≤ h t ∧ 0 ≤ h t := by
  obtain ⟨c, hc_pos, hc_bound⟩ := exists_pos_mul_ge_on_Icc_of_locallyLipschitz hα hLip hh0
  refine ⟨fun r s ↦ 1 * r * Real.exp (-c * s), ODE.isClassKL_mul_exp zero_lt_one hc_pos, ?_⟩
  have hnonneg : ∀ t ∈ Icc t0 t1, 0 ≤ h t :=
    nonneg_of_ae_deriv_ge_neg_extendedClassK hα hh_ac hh0 hh_ae
  intro t ht; refine ⟨?_, hnonneg t ht⟩; dsimp only; rw [one_mul]
  have ht01 : t0 ≤ t1 := ht.1.trans ht.2
  have hh_cont : ContinuousOn h (Icc t0 t1) := by
    simpa [uIcc_of_le ht01] using hh_ac.continuousOn
  by_cases hge : h t0 ≤ h t
  · have hexp : Real.exp (-c * (t - t0)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    exact (mul_le_of_le_one_right hh0 hexp).trans hge
  · push Not at hge
    obtain ⟨τ, hτ, hτ_eq, hle_h0⟩ :=
      exists_last_ge_of_continuousOn ht.1 (hh_cont.mono (Icc_subset_Icc_right ht.2)) le_rfl hge
    have hsub_Icc : Icc τ t ⊆ Icc t0 t1 := fun s hs ↦ ⟨hτ.1.trans hs.1, hs.2.trans ht.2⟩
    have hh_ac_sub : AbsolutelyContinuousOnInterval h τ t :=
      hh_ac.mono (by rw [uIcc_of_le hτ.2.le, uIcc_of_le ht01]; exact hsub_Icc)
    have hexp_cd : ContDiff ℝ (1 : ℕ∞ω) (fun s : ℝ ↦ Real.exp (c * s)) :=
      Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
    have hexp_ac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ Real.exp (c * s)) τ t :=
      hexp_cd.contDiffOn.absolutelyContinuousOnInterval
    have hexp_deriv : ∀ s : ℝ, deriv (fun y : ℝ ↦ Real.exp (c * y)) s = c * Real.exp (c * s) := by
      intro s
      have h1 : HasDerivAt (fun y : ℝ ↦ c * y) c s := by
        simpa using (hasDerivAt_id s).const_mul c
      simpa [mul_comm] using h1.exp.deriv
    have hibp := hexp_ac.integral_deriv_mul_eq_sub hh_ac_sub
    have h_ae_pos : ∀ᵐ s ∂(volume.restrict (Icc τ t)),
        0 ≤ deriv (fun y : ℝ ↦ Real.exp (c * y)) s * h s + Real.exp (c * s) * deriv h s := by
      have h1 : ∀ᵐ s ∂(volume.restrict (Icc τ t)), -α (h s) ≤ deriv h s :=
        ae_restrict_of_ae_restrict_of_subset hsub_Icc hh_ae
      filter_upwards [h1, ae_restrict_mem measurableSet_Icc] with s hs_ge hs_mem
      rw [hexp_deriv s]
      have hα_le : α (h s) ≤ c * h s :=
        hc_bound (h s) ⟨hnonneg s (hsub_Icc hs_mem), hle_h0 s hs_mem⟩
      have hexp_pos : 0 < Real.exp (c * s) := Real.exp_pos _
      nlinarith
    have hint_ge : 0 ≤ ∫ s in τ..t,
        (deriv (fun y : ℝ ↦ Real.exp (c * y)) s * h s + Real.exp (c * s) * deriv h s) :=
      intervalIntegral.integral_nonneg_of_ae_restrict hτ.2.le h_ae_pos
    rw [hibp] at hint_ge
    have hexp_inv : 0 < Real.exp (-(c * t)) := Real.exp_pos _
    have hmul_le : Real.exp (c * τ) * h t0 * Real.exp (-(c * t)) ≤
        Real.exp (c * t) * h t * Real.exp (-(c * t)) := by
      rw [← hτ_eq]; exact mul_le_mul_of_nonneg_right (by linarith) hexp_inv.le
    have hLHS : Real.exp (c * τ) * h t0 * Real.exp (-(c * t)) =
        h t0 * Real.exp (-c * (t - τ)) := by
      calc
        Real.exp (c * τ) * h t0 * Real.exp (-(c * t))
          = h t0 * (Real.exp (c * τ) * Real.exp (-(c * t))) := by ring
        _ = h t0 * Real.exp (c * τ + -(c * t)) := by rw [← Real.exp_add]
        _ = h t0 * Real.exp (-c * (t - τ)) := by congr 2; ring
    have hRHS : Real.exp (c * t) * h t * Real.exp (-(c * t)) = h t := by
      calc
        Real.exp (c * t) * h t * Real.exp (-(c * t))
          = h t * (Real.exp (c * t) * Real.exp (-(c * t))) := by ring
        _ = h t * Real.exp (c * t + -(c * t)) := by rw [← Real.exp_add]
        _ = h t := by simp
    rw [hLHS, hRHS] at hmul_le
    have hexp_mono : Real.exp (-c * (t - t0)) ≤ Real.exp (-c * (t - τ)) :=
      Real.exp_le_exp.mpr (by nlinarith [hτ.1])
    exact (mul_le_mul_of_nonneg_left hexp_mono hh0).trans hmul_le

/-- If $\alpha$ is an extended class-$\mathcal{K}$ function, $R > 0$, $h$ is continuous on
$[t_0, t_1]$ with $h(s) \ge -R$ on $[t_0, t_1]$, and $\dot{h}(s) \ge -\alpha(h(s))$ on $[t_0, t_1)$,
then $h(t) > -R$ for every $t \in (t_0, t_1]$. -/
theorem gt_neg_of_hasDerivWithinAt_ge_neg_extendedClassK {α h h' : ℝ → ℝ} {t0 t1 R : ℝ}
    (hα : IsExtendedClassK α) (hR : 0 < R) (hh_cont : ContinuousOn h (Icc t0 t1))
    (hh_ge_negR : ∀ s ∈ Icc t0 t1, -R ≤ h s)
    (hh_deriv : ∀ t ∈ Ico t0 t1, HasDerivWithinAt h (h' t) (Ici t) t)
    (hh_ge : ∀ t ∈ Ico t0 t1, -α (h t) ≤ h' t) :
    ∀ t ∈ Ioc t0 t1, -R < h t := by
  obtain ⟨_, hα0, hα_mono⟩ := isExtendedClassK_iff.mp hα
  intro t ⟨ht0, ht1⟩
  by_contra hle; push Not at hle
  have hlt_zero : ∀ s ∈ Icc t0 t, h s < 0 := by
    intro s hs
    by_contra hnonneg; push Not at hnonneg
    have hsub : Icc s t1 ⊆ Icc t0 t1 := fun u hu ↦ ⟨hs.1.trans hu.1, hu.2⟩
    have hge0 := nonneg_of_hasDerivWithinAt_ge_neg_extendedClassK hα (hh_cont.mono hsub) hnonneg
      (fun u hu ↦ hh_deriv u ⟨hs.1.trans hu.1, hu.2⟩)
      (fun u hu ↦ hh_ge u ⟨hs.1.trans hu.1, hu.2⟩) t ⟨hs.2, ht1⟩
    linarith
  have hle_negR : ∀ s ∈ Icc t0 t, h s ≤ -R := by
    intro s hs
    have hsub : Icc s t ⊆ Icc t0 t1 := fun u hu ↦ ⟨hs.1.trans hu.1, hu.2.trans ht1⟩
    have hV_cont : ContinuousOn (fun u ↦ -h u) (Icc s t) := (hh_cont.mono hsub).neg
    have hV_deriv : ∀ u ∈ Ico s t, HasDerivWithinAt (fun v ↦ -h v) (-h' u) (Ici u) u :=
      fun u hu ↦ (hh_deriv u ⟨hs.1.trans hu.1, hu.2.trans_le ht1⟩).neg
    have hV_le : ∀ u ∈ Ico s t, -h' u ≤ -(0 : ℝ) * (-h u) := by
      intro u hu
      have hα_neg : α (h u) < 0 := by
        rw [← hα0]; exact hα_mono (hlt_zero u ⟨hs.1.trans hu.1, hu.2.le⟩)
      linarith [hh_ge u ⟨hs.1.trans hu.1, hu.2.trans_le ht1⟩]
    have hbound := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
      hV_cont hV_deriv hV_le ⟨hs.2, le_rfl⟩
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, neg_le_neg_iff] at hbound
    exact hbound.trans hle
  let c : ℝ := -α (-R)
  have hc_pos : 0 < c := by
    dsimp [c]; rw [neg_pos, ← hα0]; exact hα_mono (by linarith)
  have hsub0 : Icc t0 t ⊆ Icc t0 t1 := Icc_subset_Icc_right ht1
  have hW_cont : ContinuousOn (fun u ↦ -h u + c * u) (Icc t0 t) :=
    (hh_cont.mono hsub0).neg.add (continuousOn_const.mul continuousOn_id)
  have hW_deriv : ∀ u ∈ Ico t0 t,
      HasDerivWithinAt (fun v ↦ -h v + c * v) (-h' u + c) (Ici u) u := by
    intro u hu
    have hd1 := (hh_deriv u ⟨hu.1, hu.2.trans_le ht1⟩).neg
    have hd2 : HasDerivWithinAt (fun v ↦ c * v) (c * 1) (Ici u) u :=
      (hasDerivWithinAt_id u (Ici u)).const_mul c
    rw [mul_one] at hd2
    exact hd1.add hd2
  have hW_le : ∀ u ∈ Ico t0 t, -h' u + c ≤ -(0 : ℝ) * (-h u + c * u) := by
    intro u hu
    have hα_le : α (h u) ≤ α (-R) :=
      hα_mono.monotone (hle_negR u (Ico_subset_Icc_self hu))
    dsimp [c]
    linarith [hh_ge u ⟨hu.1, hu.2.trans_le ht1⟩]
  have hW_bound := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
    hW_cont hW_deriv hW_le ⟨ht0.le, le_rfl⟩
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at hW_bound
  have ht0_ge : -R ≤ h t0 := hh_ge_negR t0 ⟨le_rfl, ht0.le.trans ht1⟩
  nlinarith

/-! ## 3. CBF-QP Convexity, Closedness, Uniqueness, and Chain Rule (`root.tex:443-477`) -/

/-- Chain-rule expansion of $\dot{h}_j(t)$ along $\dot{\bm \lambda}_E = \bm f(\bm \lambda_E) +
\bm g(\bm \lambda_E)\bm u$ and $\dot{\bm \lambda}_j$ into `cbfLieDerivLHS`
(`\label{eq:hdot_expanded}`, `root.tex:445`). -/
theorem hasDerivAt_setCbf_eq_cbfLieDerivLHS {ME PE Mj : ℕ}
    {hj : EuclideanSpace ℝ (Fin ME) × EuclideanSpace ℝ (Fin Mj) → ℝ}
    {f : EuclideanSpace ℝ (Fin ME) → EuclideanSpace ℝ (Fin ME)}
    {g : EuclideanSpace ℝ (Fin ME) → Matrix (Fin ME) (Fin PE) ℝ}
    {lamE : ℝ → EuclideanSpace ℝ (Fin ME)} {lamj : ℝ → EuclideanSpace ℝ (Fin Mj)}
    {dh_dlamE : EuclideanSpace ℝ (Fin ME)} {dh_dlamj dlamj : EuclideanSpace ℝ (Fin Mj)}
    {u : EuclideanSpace ℝ (Fin PE)} {t : ℝ}
    (hhj : HasFDerivAt hj
      ((innerSL ℝ dh_dlamE).comp (ContinuousLinearMap.fst ℝ _ _) +
        (innerSL ℝ dh_dlamj).comp (ContinuousLinearMap.snd ℝ _ _)) (lamE t, lamj t))
    (hlamE : HasDerivAt lamE (controlAffineParamField f g (lamE t) u) t)
    (hlamj : HasDerivAt lamj dlamj t) :
    HasDerivAt (fun s ↦ hj (lamE s, lamj s))
      (cbfLieDerivLHS f g dh_dlamE dh_dlamj (lamE t) dlamj u) t := by
  have hcomp := (hhj.comp t (hlamE.hasFDerivAt.prodMk hlamj.hasFDerivAt)).hasDerivAt
  simpa only [Function.comp_def, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.toSpanSingleton_apply, one_smul, innerSL_apply_apply,
    cbfLieDerivLHS_def] using hcomp

/-- Affine combination identity for `cbfLieDerivLHS` in $\bm u$ when $a + b = 1$
(`root.tex:447`). -/
theorem cbfLieDerivLHS_affine_comb {ME PE Mj : ℕ}
    (f : EuclideanSpace ℝ (Fin ME) → EuclideanSpace ℝ (Fin ME))
    (g : EuclideanSpace ℝ (Fin ME) → Matrix (Fin ME) (Fin PE) ℝ)
    (dh_dlamE : EuclideanSpace ℝ (Fin ME)) (dh_dlamj : EuclideanSpace ℝ (Fin Mj))
    (lamE : EuclideanSpace ℝ (Fin ME)) (dlamj : EuclideanSpace ℝ (Fin Mj))
    (u₁ u₂ : EuclideanSpace ℝ (Fin PE)) {a b : ℝ} (hab : a + b = 1) :
    cbfLieDerivLHS f g dh_dlamE dh_dlamj lamE dlamj (a • u₁ + b • u₂) =
      a * cbfLieDerivLHS f g dh_dlamE dh_dlamj lamE dlamj u₁ +
        b * cbfLieDerivLHS f g dh_dlamE dh_dlamj lamE dlamj u₂ := by
  have hfield :
      controlAffineParamField f g lamE (a • u₁ + b • u₂) =
        a • controlAffineParamField f g lamE u₁ + b • controlAffineParamField f g lamE u₂ := by
    ext i
    simp only [controlAffineParamField_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply]
    calc
      (f lamE).ofLp i + (a * (g lamE *ᵥ u₁.ofLp) i + b * (g lamE *ᵥ u₂.ofLp) i)
        = (a + b) * (f lamE).ofLp i + (a * (g lamE *ᵥ u₁.ofLp) i + b * (g lamE *ᵥ u₂.ofLp) i) := by
          rw [hab, one_mul]
      _ = a * ((f lamE).ofLp i + (g lamE *ᵥ u₁.ofLp) i) +
            b * ((f lamE).ofLp i + (g lamE *ᵥ u₂.ofLp) i) := by ring
  rw [cbfLieDerivLHS_def, cbfLieDerivLHS_def, cbfLieDerivLHS_def, hfield,
    inner_add_right, inner_smul_right, inner_smul_right]
  calc
    a * ⟪dh_dlamE, controlAffineParamField f g lamE u₁⟫ +
        b * ⟪dh_dlamE, controlAffineParamField f g lamE u₂⟫ + ⟪dh_dlamj, dlamj⟫
      = a * ⟪dh_dlamE, controlAffineParamField f g lamE u₁⟫ +
          b * ⟪dh_dlamE, controlAffineParamField f g lamE u₂⟫ +
          (a + b) * ⟪dh_dlamj, dlamj⟫ := by rw [hab, one_mul]
    _ = a * (⟪dh_dlamE, controlAffineParamField f g lamE u₁⟫ + ⟪dh_dlamj, dlamj⟫) +
          b * (⟪dh_dlamE, controlAffineParamField f g lamE u₂⟫ + ⟪dh_dlamj, dlamj⟫) := by ring

/-- The set $K(\bm \lambda_E, \bm \lambda)$ of feasible safety-preserving control inputs
(`feasibleSafeControlSet`, `root.tex:471-475`) is convex. -/
theorem convex_feasibleSafeControlSet {ME PE J : ℕ} {Mj : Fin J → ℕ}
    (f : EuclideanSpace ℝ (Fin ME) → EuclideanSpace ℝ (Fin ME))
    (g : EuclideanSpace ℝ (Fin ME) → Matrix (Fin ME) (Fin PE) ℝ)
    (α : Fin J → ℝ → ℝ) (hjVal : Fin J → ℝ)
    (dh_dlamE : Fin J → EuclideanSpace ℝ (Fin ME))
    (dh_dlamj : ∀ j : Fin J, EuclideanSpace ℝ (Fin (Mj j)))
    (lamE : EuclideanSpace ℝ (Fin ME)) (dlamj : ∀ j : Fin J, EuclideanSpace ℝ (Fin (Mj j))) :
    Convex ℝ (feasibleSafeControlSet f g α hjVal dh_dlamE dh_dlamj lamE dlamj) := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  rw [mem_feasibleSafeControlSet_iff] at hu₁ hu₂ ⊢
  intro j
  rw [cbfLieDerivLHS_affine_comb f g (dh_dlamE j) (dh_dlamj j) lamE (dlamj j) u₁ u₂ hab]
  calc
    -α j (hjVal j) = a * (-α j (hjVal j)) + b * (-α j (hjVal j)) := by
      rw [← add_mul, hab, one_mul]
    _ ≤ a * cbfLieDerivLHS f g (dh_dlamE j) (dh_dlamj j) lamE (dlamj j) u₁ +
          b * cbfLieDerivLHS f g (dh_dlamE j) (dh_dlamj j) lamE (dlamj j) u₂ :=
      add_le_add (mul_le_mul_of_nonneg_left (hu₁ j) ha) (mul_le_mul_of_nonneg_left (hu₂ j) hb)

/-- The set $K(\bm \lambda_E, \bm \lambda)$ of feasible safety-preserving control inputs is
closed (`root.tex:471-475`). -/
theorem isClosed_feasibleSafeControlSet {ME PE J : ℕ} {Mj : Fin J → ℕ}
    (f : EuclideanSpace ℝ (Fin ME) → EuclideanSpace ℝ (Fin ME))
    (g : EuclideanSpace ℝ (Fin ME) → Matrix (Fin ME) (Fin PE) ℝ)
    (α : Fin J → ℝ → ℝ) (hjVal : Fin J → ℝ)
    (dh_dlamE : Fin J → EuclideanSpace ℝ (Fin ME))
    (dh_dlamj : ∀ j : Fin J, EuclideanSpace ℝ (Fin (Mj j)))
    (lamE : EuclideanSpace ℝ (Fin ME)) (dlamj : ∀ j : Fin J, EuclideanSpace ℝ (Fin (Mj j))) :
    IsClosed (feasibleSafeControlSet f g α hjVal dh_dlamE dh_dlamj lamE dlamj) := by
  have hEq : feasibleSafeControlSet f g α hjVal dh_dlamE dh_dlamj lamE dlamj =
      ⋂ j : Fin J,
        {u | -α j (hjVal j) ≤ cbfLieDerivLHS f g (dh_dlamE j) (dh_dlamj j) lamE (dlamj j) u} := by
    ext u; simp
  rw [hEq]
  refine isClosed_iInter fun j ↦ isClosed_le continuous_const ?_
  change Continuous (fun u : EuclideanSpace ℝ (Fin PE) ↦
    cbfLieDerivLHS f g (dh_dlamE j) (dh_dlamj j) lamE (dlamj j) u)
  have hfun : (fun u : EuclideanSpace ℝ (Fin PE) ↦
      cbfLieDerivLHS f g (dh_dlamE j) (dh_dlamj j) lamE (dlamj j) u) =
      fun (u : EuclideanSpace ℝ (Fin PE)) ↦
        (∑ i : Fin ME, ((f lamE).ofLp i + ∑ k : Fin PE, g lamE i k * u.ofLp k) *
          (dh_dlamE j).ofLp i) + ⟪dh_dlamj j, dlamj j⟫ := by
    ext u
    simp [cbfLieDerivLHS_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      controlAffineParamField_apply, Matrix.mulVec]
  rw [hfun]
  fun_prop

/-- Because $\|\bm u - \bm u_{\mathrm{nom}}\|_2^2$ is strictly convex and $K$ is convex, any
optimal solution $\bm u^*$ to the CBF-QP (`\label{eq:cbf_qp_multiconstraint}`, `root.tex:459-465`)
is unique. -/
theorem unique_isSafeControlQPOptimal {PE : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin PE))} {uNom u₁ u₂ : EuclideanSpace ℝ (Fin PE)}
    (hK : Convex ℝ K)
    (h1 : IsSafeControlQPOptimal K uNom u₁) (h2 : IsSafeControlQPOptimal K uNom u₂) :
    u₁ = u₂ := by
  rw [isSafeControlQPOptimal_iff] at h1 h2
  let m : EuclideanSpace ℝ (Fin PE) := (2 : ℝ)⁻¹ • u₁ + (2 : ℝ)⁻¹ • u₂
  have hm_mem : m ∈ K := hK h1.1 h2.1 (by positivity) (by positivity) (by norm_num)
  have hle1 : ‖u₁ - uNom‖ ^ 2 ≤ ‖m - uNom‖ ^ 2 := h1.2 m hm_mem
  have hle2 : ‖u₂ - uNom‖ ^ 2 ≤ ‖m - uNom‖ ^ 2 := h2.2 m hm_mem
  let a := u₁ - uNom; let b := u₂ - uNom
  have hm_sub : m - uNom = (2 : ℝ)⁻¹ • (a + b) := by
    dsimp [m, a, b]; ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hpara : ‖u₁ - u₂‖ ^ 2 + 4 * ‖m - uNom‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    have hsub : u₁ - u₂ = a - b := by dsimp [a, b]; abel
    rw [hsub, hm_sub, ← real_inner_self_eq_norm_sq (a - b),
      ← real_inner_self_eq_norm_sq ((2 : ℝ)⁻¹ • (a + b)),
      ← real_inner_self_eq_norm_sq a, ← real_inner_self_eq_norm_sq b]
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_comm b a]
    ring
  have hsq_zero : ‖u₁ - u₂‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero))

end Papers.arxiv_2503_12003
