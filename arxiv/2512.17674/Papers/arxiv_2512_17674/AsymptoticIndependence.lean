module
/- Source paper attribution (adapted work):
Title: On the supremum and its location of the standardized uniform empirical process
Authors: Dietmar Ferger
Source: arXiv:2512.17674 (v1), https://arxiv.org/abs/2512.17674
Copyright: Copyright (c) 2025 Dietmar Ferger
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2512_17674.MaximalInequality

import PaperLib.Probability.Concentration.BoundedLil

/-!
# Interior Negligibility, Maximizer Localization, and Reflection Decomposition

This module formalizes the core Section 2 proof components of Dietmar Ferger, *On the supremum and
its location of the standardized uniform empirical process* (`arXiv:2512.17674v1`):

1. **Interior vs. boundary supremum decomposition**: splitting $I = (0, 1)$ into
   $I_n = [\alpha_n, 1 - \alpha_n]$ and $I \setminus I_n$ with $\alpha_n = (\log \log n)^{-1}$,
   giving $V_n = \max\{Y_n, Z_n\}$.
2. **Interior negligibility**: applying Lemma 1 to
   establish
   $$\mathbb{P}(a_n^{-1} Y_n > \varepsilon) \le
     \varepsilon^{-2} \frac{\log(\alpha_n^{-1}) + 1}{\log \log n} \longrightarrow 0
     \qquad (n \to \infty).$$
3. **Maximizer localization inclusion**: proving
   $\{\tau_n \in (\alpha_n, 1 - \alpha_n]\} \subseteq \{Z_n \le Y_n\} \subseteq \{V_n = Y_n\}$
   via right-continuity and left limits of $Q_n$ at $\tau_n$.
4. **Finite-sample localization bound and reflection mass identity**: bounding
$\mathbb{P}(\tau_n \in (\alpha_n, 1 - \alpha_n])$ in terms of
   $\mathbb{P}(|a_n^{-1} V_n - 1| \ge \varepsilon) + \mathbb{P}(a_n^{-1} Y_n > \varepsilon)$ and
   splitting $\mathbb{P}(a_n V_n - b_n \le y)$ symmetrically across $(0, \alpha_n]$,
   $(\alpha_n, 1 - \alpha_n)$, and $[1 - \alpha_n, 1)$.

## Main declarations

* `Papers.arxiv_2512_17674.jaeschkeTruncSeq`: boundary truncation sequence
  $\alpha_n = (\log \log n)^{-1}$.
* `Papers.arxiv_2512_17674.stdUniformInteriorSup`,
  `Papers.arxiv_2512_17674.stdUniformOuterSup`,
  `Papers.arxiv_2512_17674.stdUniformEmpiricalSup_eq_max_interior_outer`: interior and boundary
  suprema $Y_n, Z_n$ and identity $V_n = \max\{Y_n, Z_n\}$.
* `Papers.arxiv_2512_17674.probReal_inv_jaeschkeScale_mul_interiorSup_gt_le`,
  `Papers.arxiv_2512_17674.tendsto_prob_inv_jaeschkeScale_mul_interiorSup_gt`: interior
  negligibility $a_n^{-1} Y_n \xrightarrow{\mathbb{P}} 0$.
* `Papers.arxiv_2512_17674.maxLoc_mem_Ioc_imp_outerSup_le_interiorSup`,
  `Papers.arxiv_2512_17674.probReal_maxLoc_mem_Ioc_le`: localization and finite-sample bound.
* `Papers.arxiv_2512_17674.probReal_maxLoc_ge_one_sub_and_le_eq`,
  `Papers.arxiv_2512_17674.probReal_jaeschke_le_eq_two_mul_add`: symmetric three-way
  decomposition of the joint distribution.

## Source correspondence

From `MaximizerStandardizedEmpiricalProcess.tex`
(`arXiv:2512.17674v1`, Section 2):

* `\label{zero}`: `Papers.arxiv_2512_17674.jaeschkeTruncSeq`,
  `Papers.arxiv_2512_17674.probReal_inv_jaeschkeScale_mul_interiorSup_gt_le`,
  `Papers.arxiv_2512_17674.tendsto_prob_inv_jaeschkeScale_mul_interiorSup_gt`.
* `\label{tauninIn}`: `Papers.arxiv_2512_17674.maxLoc_mem_Ioc_imp_outerSup_le_interiorSup`,
  `Papers.arxiv_2512_17674.maxLoc_mem_Ioc_imp_empiricalSup_eq_interiorSup`.
* `\label{decomp}`: `Papers.arxiv_2512_17674.probReal_maxLoc_mem_Ioc_le`.
* `\label{step1}`: `Papers.arxiv_2512_17674.probReal_maxLoc_ge_one_sub_and_le_eq`,
  `Papers.arxiv_2512_17674.probReal_jaeschke_le_eq_two_mul_add`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2512_17674

open Filter MeasureTheory Set TauCeti TauCeti.Probability ProbabilityTheory
open scoped ENNReal Finset Topology

/-! ### 1. Truncation sequence $\alpha_n = (\log \log n)^{-1}$ and interior/outer suprema -/

section InteriorOuterSup

/-- Boundary truncation sequence $\alpha_n = (\log \log n)^{-1}$. -/
def jaeschkeTruncSeq (n : ℕ) : ℝ :=
  (Real.log (Real.log (n : ℝ)))⁻¹

lemma jaeschkeTruncSeq_def (n : ℕ) :
    jaeschkeTruncSeq n = (Real.log (Real.log (n : ℝ)))⁻¹ :=
  rfl

lemma jaeschkeTruncSeq_pos_of_sixteen_le {n : ℕ} (hn : 16 ≤ n) :
    0 < jaeschkeTruncSeq n := by
  have hll : 1 < Real.log (Real.log (n : ℝ)) := one_lt_log_log_of_sixteen_le hn
  rw [jaeschkeTruncSeq_def]
  positivity

lemma tendsto_jaeschkeTruncSeq_zero :
    Tendsto jaeschkeTruncSeq atTop (𝓝 0) := by
  have hll : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  exact tendsto_inv_atTop_zero.comp hll

/-- Interior supremum $Y_n = \sup_{t \in [a, 1 - a]} Q_n(t)$ of the standardized uniform
empirical process, guarded to `0` outside the natural domain `0 < n`, `a ∈ (0, 1/2)`, and
`∀ i, x i ∈ (0, 1)`. -/
def stdUniformInteriorSup (n : ℕ) (a : ℝ) (x : Fin n → ℝ) : ℝ :=
  if 0 < n ∧ a ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1 then
    sSup ((fun t : Set.Icc a (1 - a) ↦ stdUniformEmpiricalProcess n x t.1) '' Set.univ)
  else 0

lemma stdUniformInteriorSup_of_domain {n : ℕ} (hn : 0 < n) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2)) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) :
    stdUniformInteriorSup n a x =
      sSup ((fun t : Set.Icc a (1 - a) ↦ stdUniformEmpiricalProcess n x t.1) '' Set.univ) := by
  rw [stdUniformInteriorSup, ite_eq_left ⟨hn, ha, hx⟩]

lemma stdUniformInteriorSup_of_not_domain {n : ℕ} {a : ℝ} {x : Fin n → ℝ}
    (h : ¬ (0 < n ∧ a ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1)) :
    stdUniformInteriorSup n a x = 0 := by
  rw [stdUniformInteriorSup, ite_eq_right h]

/-- Boundary/outer supremum $Z_n = \sup_{t \in (0, 1) \setminus [a, 1 - a]} Q_n(t)$ of the
standardized uniform empirical process, guarded to `0` outside the natural domain. -/
def stdUniformOuterSup (n : ℕ) (a : ℝ) (x : Fin n → ℝ) : ℝ :=
  if 0 < n ∧ a ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1 then
    sSup ((fun t : {t : ℝ // t ∈ Set.Ioo (0 : ℝ) 1 \ Set.Icc a (1 - a)} ↦
      stdUniformEmpiricalProcess n x t.1) '' Set.univ)
  else 0

lemma stdUniformOuterSup_of_domain {n : ℕ} (hn : 0 < n) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2)) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) :
    stdUniformOuterSup n a x =
      sSup ((fun t : {t : ℝ // t ∈ Set.Ioo (0 : ℝ) 1 \ Set.Icc a (1 - a)} ↦
        stdUniformEmpiricalProcess n x t.1) '' Set.univ) := by
  rw [stdUniformOuterSup, ite_eq_left ⟨hn, ha, hx⟩]

private lemma bddAbove_image_stdUniformEmpiricalProcess_Icc {n : ℕ} (hn : 0 < n)
    {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2)) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) :
    BddAbove ((fun t : Set.Icc a (1 - a) ↦ stdUniformEmpiricalProcess n x t.1) '' Set.univ) := by
  obtain ⟨B, hB⟩ := bddAbove_image_stdUniformEmpiricalProcess hn hx
  have h1a : 1 - a < 1 := by linarith [ha.1]
  refine ⟨B, ?_⟩
  rintro _ ⟨⟨t, hta, htb⟩, -, rfl⟩
  exact hB ⟨⟨t, ha.1.trans_le hta, htb.trans_lt h1a⟩, Set.mem_univ _, rfl⟩

private lemma bddAbove_image_stdUniformEmpiricalProcess_outer {n : ℕ} (hn : 0 < n)
    {a : ℝ} {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) :
    BddAbove ((fun t : {t : ℝ // t ∈ Set.Ioo (0 : ℝ) 1 \ Set.Icc a (1 - a)} ↦
      stdUniformEmpiricalProcess n x t.1) '' Set.univ) := by
  obtain ⟨B, hB⟩ := bddAbove_image_stdUniformEmpiricalProcess hn hx
  refine ⟨B, ?_⟩
  rintro _ ⟨⟨t, ht⟩, -, rfl⟩
  exact hB ⟨⟨t, ht.1⟩, Set.mem_univ _, rfl⟩

lemma stdUniformEmpiricalProcess_le_interiorSup {n : ℕ} (hn : 0 < n) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2)) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Set.Icc a (1 - a)) :
    stdUniformEmpiricalProcess n x t ≤ stdUniformInteriorSup n a x := by
  rw [stdUniformInteriorSup_of_domain hn ha hx]
  exact le_csSup (bddAbove_image_stdUniformEmpiricalProcess_Icc hn ha hx)
    ⟨⟨t, ht⟩, Set.mem_univ _, rfl⟩

lemma stdUniformEmpiricalProcess_le_outerSup {n : ℕ} (hn : 0 < n) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2)) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1 \ Set.Icc a (1 - a)) :
    stdUniformEmpiricalProcess n x t ≤ stdUniformOuterSup n a x := by
  rw [stdUniformOuterSup_of_domain hn ha hx]
  exact le_csSup (bddAbove_image_stdUniformEmpiricalProcess_outer hn hx)
    ⟨⟨t, ht⟩, Set.mem_univ _, rfl⟩

lemma stdUniformInteriorSup_nonneg (n : ℕ) (a : ℝ) (x : Fin n → ℝ) :
    0 ≤ stdUniformInteriorSup n a x := by
  by_cases h : 0 < n ∧ a ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1
  · obtain ⟨hn, ha, hx⟩ := h
    exact (stdUniformEmpiricalProcess_nonneg n x a).trans
      (stdUniformEmpiricalProcess_le_interiorSup hn ha hx ⟨le_rfl, by linarith [ha.2]⟩)
  · rw [stdUniformInteriorSup_of_not_domain h]

/-- Countable rational representation of `stdUniformInteriorSup n a x` on the natural domain. -/
theorem stdUniformInteriorSup_eq_iSup_rat {n : ℕ} (hn : 0 < n) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2)) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) :
    stdUniformInteriorSup n a x =
      max (⨆ q : {q : ℚ // (q : ℝ) ∈ Set.Ioo a (1 - a)}, stdUniformEmpiricalProcess n x (q.1 : ℝ))
        (stdUniformEmpiricalProcess n x (1 - a)) := by
  have hq_ne : Nonempty {q : ℚ // (q : ℝ) ∈ Set.Ioo a (1 - a)} := by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show a < 1 - a by linarith [ha.2])
    exact ⟨⟨q, hq1, hq2⟩⟩
  have hq_bdd : BddAbove (Set.range fun q : {q : ℚ // (q : ℝ) ∈ Set.Ioo a (1 - a)} ↦
      stdUniformEmpiricalProcess n x (q.1 : ℝ)) := by
    refine ⟨stdUniformInteriorSup n a x, ?_⟩
    rintro _ ⟨q, rfl⟩
    exact stdUniformEmpiricalProcess_le_interiorSup hn ha hx ⟨q.2.1.le, q.2.2.le⟩
  apply le_antisymm
  · rw [stdUniformInteriorSup_of_domain hn ha hx]
    have hne : ((fun t : Set.Icc a (1 - a) ↦ stdUniformEmpiricalProcess n x t.1) ''
        Set.univ).Nonempty :=
      ⟨stdUniformEmpiricalProcess n x a, ⟨a, le_rfl, by linarith [ha.2]⟩, Set.mem_univ _, rfl⟩
    refine csSup_le hne ?_
    rintro _ ⟨⟨t, hta, htb⟩, -, rfl⟩
    dsimp only
    rcases eq_or_lt_of_le htb with rfl | ht_lt
    · exact le_max_right _ _
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha.1.trans_le hta, ht_lt.trans (by linarith [ha.1])⟩
      have hcont := continuousWithinAt_stdUniformEmpiricalProcess_Ici x ht_mem
      obtain ⟨u, htu, hsub_u⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp
        (hcont.eventually (lt_mem_nhds (sub_lt_self _ hε)))
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < min u (1 - a) from lt_min htu ht_lt)
      have hq_mem : (q : ℝ) ∈ Set.Ioo a (1 - a) :=
        ⟨hta.trans_lt hq1, hq2.trans_le (min_le_right _ _)⟩
      have hq_gt : stdUniformEmpiricalProcess n x t - ε <
          stdUniformEmpiricalProcess n x (q : ℝ) :=
        hsub_u ⟨hq1.le, hq2.trans_le (min_le_left _ _)⟩
      have hq_le : stdUniformEmpiricalProcess n x (q : ℝ) ≤
          ⨆ r : {r : ℚ // (r : ℝ) ∈ Set.Ioo a (1 - a)}, stdUniformEmpiricalProcess n x (r.1 : ℝ) :=
        le_ciSup hq_bdd ⟨q, hq_mem⟩
      linarith [le_max_left
        (⨆ r : {r : ℚ // (r : ℝ) ∈ Set.Ioo a (1 - a)}, stdUniformEmpiricalProcess n x (r.1 : ℝ))
        (stdUniformEmpiricalProcess n x (1 - a))]
  · refine max_le (ciSup_le fun q ↦ ?_) ?_
    · exact stdUniformEmpiricalProcess_le_interiorSup hn ha hx ⟨q.2.1.le, q.2.2.le⟩
    · exact stdUniformEmpiricalProcess_le_interiorSup hn ha hx ⟨by linarith [ha.2], le_rfl⟩

private lemma measurable_iSup_of_countable {α ι : Type*} [MeasurableSpace α] [Countable ι]
    (g : ι → α → ℝ) (hg : ∀ i, Measurable (g i)) :
    Measurable fun x ↦ ⨆ i, g i x :=
  Measurable.iSup hg

private lemma measurable_stdUniformEmpiricalProcess_apply (n : ℕ) (t : ℝ) :
    Measurable fun x : Fin n → ℝ ↦ stdUniformEmpiricalProcess n x t := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : (fun x : Fin 0 → ℝ ↦ stdUniformEmpiricalProcess 0 x t) = fun _ ↦ 0 :=
      funext fun x ↦ stdUniformEmpiricalProcess_zero x t
    rw [hzero]
    exact measurable_const
  · have hfn : (fun x : Fin n → ℝ ↦ stdUniformEmpiricalProcess n x t) = fun x ↦
        |√(n : ℝ) * (@empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x t - t)| / √(t * (1 - t)) :=
      funext fun x ↦ stdUniformEmpiricalProcess_apply_of_pos hn x t
    rw [hfn]
    exact (continuous_abs.measurable.comp (measurable_const.mul
      ((@measurable_empiricalCdfOfFintype_apply (Fin n) _ ⟨⟨0, hn⟩⟩ t).sub
        measurable_const))).div measurable_const

/-- Borel measurability of `stdUniformInteriorSup n a : (Fin n → ℝ) → ℝ`. -/
@[fun_prop]
theorem measurable_stdUniformInteriorSup (n : ℕ) (a : ℝ) :
    Measurable (stdUniformInteriorSup n a) := by
  by_cases hna : 0 < n ∧ a ∈ Set.Ioo (0 : ℝ) (1 / 2)
  · obtain ⟨hn, ha⟩ := hna
    let A : Set (Fin n → ℝ) := {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1}
    have hA_eq : A = ⋂ i : Fin n, (fun x : Fin n → ℝ ↦ x i) ⁻¹' Set.Ioo (0 : ℝ) 1 := by
      ext x; simp [A]
    have hA : MeasurableSet A := by
      rw [hA_eq]
      exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i) measurableSet_Ioo
    have hsup_meas : Measurable fun x : Fin n → ℝ ↦
        ⨆ q : {q : ℚ // (q : ℝ) ∈ Set.Ioo a (1 - a)},
          stdUniformEmpiricalProcess n x (q.1 : ℝ) :=
      measurable_iSup_of_countable
        (fun q : {q : ℚ // (q : ℝ) ∈ Set.Ioo a (1 - a)} ↦ fun x ↦
          stdUniformEmpiricalProcess n x (q.1 : ℝ))
        (fun q ↦ measurable_stdUniformEmpiricalProcess_apply n (q.1 : ℝ))
    have hf : Measurable fun x : Fin n → ℝ ↦
        max (⨆ q : {q : ℚ // (q : ℝ) ∈ Set.Ioo a (1 - a)},
              stdUniformEmpiricalProcess n x (q.1 : ℝ))
          (stdUniformEmpiricalProcess n x (1 - a)) :=
      hsup_meas.max (measurable_stdUniformEmpiricalProcess_apply n (1 - a))
    have hind : stdUniformInteriorSup n a = A.indicator (fun x ↦
        max (⨆ q : {q : ℚ // (q : ℝ) ∈ Set.Ioo a (1 - a)},
              stdUniformEmpiricalProcess n x (q.1 : ℝ))
          (stdUniformEmpiricalProcess n x (1 - a))) := by
      ext x
      by_cases hx : x ∈ A
      · rw [Set.indicator_of_mem hx, stdUniformInteriorSup_eq_iSup_rat hn ha hx]
      · rw [Set.indicator_of_notMem hx, stdUniformInteriorSup_of_not_domain (fun h ↦ hx h.2.2)]
    rw [hind]
    exact hf.indicator hA
  · have hzero : stdUniformInteriorSup n a = fun _ ↦ 0 :=
      funext fun x ↦ stdUniformInteriorSup_of_not_domain (fun h ↦ hna ⟨h.1, h.2.1⟩)
    rw [hzero]
    exact measurable_const

/-- Decomposition $V_n = \max\{Y_n, Z_n\}$ of the overall supremum into interior and outer
suprema on the natural domain. -/
theorem stdUniformEmpiricalSup_eq_max_interior_outer {n : ℕ} (hn : 0 < n) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2)) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) :
    stdUniformEmpiricalSup n x =
      max (stdUniformInteriorSup n a x) (stdUniformOuterSup n a x) := by
  apply le_antisymm
  · rw [stdUniformEmpiricalSup_of_pos_of_mem_Ioo hn hx]
    have hne : ((fun t : Set.Ioo (0 : ℝ) 1 ↦ stdUniformEmpiricalProcess n x t.1) ''
        Set.univ).Nonempty :=
      ⟨stdUniformEmpiricalProcess n x (1 / 2), ⟨(1 / 2 : ℝ), by norm_num⟩, Set.mem_univ _, rfl⟩
    refine csSup_le hne ?_
    rintro _ ⟨⟨t, ht⟩, -, rfl⟩
    by_cases htin : t ∈ Set.Icc a (1 - a)
    · exact (stdUniformEmpiricalProcess_le_interiorSup hn ha hx htin).trans (le_max_left _ _)
    · exact (stdUniformEmpiricalProcess_le_outerSup hn ha hx ⟨ht, htin⟩).trans (le_max_right _ _)
  · refine max_le ?_ ?_
    · rw [stdUniformInteriorSup_of_domain hn ha hx]
      have hne : ((fun t : Set.Icc a (1 - a) ↦ stdUniformEmpiricalProcess n x t.1) ''
          Set.univ).Nonempty :=
        ⟨stdUniformEmpiricalProcess n x a, ⟨a, le_rfl, by linarith [ha.2]⟩, Set.mem_univ _, rfl⟩
      refine csSup_le hne ?_
      rintro _ ⟨⟨t, hta, htb⟩, -, rfl⟩
      exact stdUniformEmpiricalProcess_le_stdUniformEmpiricalSup hn hx
        ⟨ha.1.trans_le hta, htb.trans_lt (by linarith [ha.1])⟩
    · rw [stdUniformOuterSup_of_domain hn ha hx]
      have hne : ((fun t : {t : ℝ // t ∈ Set.Ioo (0 : ℝ) 1 \ Set.Icc a (1 - a)} ↦
          stdUniformEmpiricalProcess n x t.1) '' Set.univ).Nonempty := by
        refine ⟨stdUniformEmpiricalProcess n x (a / 2),
          ⟨a / 2, ⟨⟨by linarith [ha.1], by linarith [ha.2]⟩, ?_⟩⟩, Set.mem_univ _, rfl⟩
        rintro ⟨h1, _⟩; linarith [ha.1]
      refine csSup_le hne ?_
      rintro _ ⟨⟨t, ht⟩, -, rfl⟩
      exact stdUniformEmpiricalProcess_le_stdUniformEmpiricalSup hn hx ht.1

end InteriorOuterSup

/-! ### 2. Interior negligibility -/

section InteriorNegligibility

/-- Explicit finite-sample upper bound on $\mathbb{P}(a_n^{-1} Y_n > \varepsilon)$ deduced from
the two-sided maximal inequality:
$$\mathbb{P}(a_n^{-1} Y_n > \varepsilon) \le
  \varepsilon^{-2} \frac{\log(a^{-1}) + 1}{\log \log n}.$$ -/
theorem probReal_inv_jaeschkeScale_mul_interiorSup_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 16 ≤ n)
    {X : Fin n → Ω → ℝ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (uniformMeasure 0 1) P)
    {a ε : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hε : 0 < ε) :
    P.real {ω | ε < (jaeschkeScale n)⁻¹ * stdUniformInteriorSup n a (fun i ↦ X i ω)} ≤
      ε⁻¹ ^ 2 * ((Real.log a⁻¹ + 1) / Real.log (Real.log (n : ℝ))) := by
  have hn_pos : 0 < n := by omega
  have ha_pos : 0 < jaeschkeScale n := jaeschkeScale_pos_of_sixteen_le hn
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
  let lam : ℝ := ε * jaeschkeScale n / √(n : ℝ)
  have hlam : 0 < lam := by positivity
  have hsub : {ω | ε < (jaeschkeScale n)⁻¹ * stdUniformInteriorSup n a (fun i ↦ X i ω)} ⊆
      {ω | lam * √(n : ℝ) <
        sSup ((fun t : Set.Icc a (1 - a) ↦
          stdUniformEmpiricalProcess n (fun i ↦ X i ω) t.1) '' Set.univ)} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω ⊢
    have hlam_sn : lam * √(n : ℝ) = ε * jaeschkeScale n := by
      dsimp [lam]; field_simp [hsn_pos.ne']
    rw [hlam_sn]
    have hpos_int : 0 < stdUniformInteriorSup n a (fun i ↦ X i ω) := by
      have h1 : 0 < (jaeschkeScale n)⁻¹ * stdUniformInteriorSup n a (fun i ↦ X i ω) :=
        hε.trans hω
      exact pos_of_mul_pos_right h1 (inv_nonneg.mpr ha_pos.le)
    have hx_mem : ∀ i, X i ω ∈ Set.Ioo (0 : ℝ) 1 := by
      by_contra hnot
      rw [stdUniformInteriorSup_of_not_domain (fun h ↦ hnot h.2.2)] at hpos_int
      exact lt_irrefl 0 hpos_int
    rw [stdUniformInteriorSup_of_domain hn_pos ha hx_mem] at hω
    exact (lt_inv_mul_iff₀' ha_pos).mp hω
  have hmax := probReal_sup_Icc_stdUniformEmpiricalProcess_gt_le hn_pos hX_indep hX_law
    ha.1 ha.2.le hlam
  refine (measureReal_mono hsub).trans (hmax.trans ?_)
  have hlog_le : Real.log ((1 - a) / a) ≤ Real.log a⁻¹ := by
    refine Real.log_le_log (div_pos (by linarith [ha.2]) ha.1) ?_
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by linarith [ha.1]) ha.1.le
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) :=
    lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le hn)
  have hasq : jaeschkeScale n ^ 2 = 2 * Real.log (Real.log (n : ℝ)) :=
    jaeschkeScale_sq_of_sixteen_le hn
  have halg : 2 * lam⁻¹ ^ 2 * (n : ℝ)⁻¹ = ε⁻¹ ^ 2 / Real.log (Real.log (n : ℝ)) := by
    dsimp [lam]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hsq_n : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    rw [inv_div, div_pow, mul_pow, hsq_n, hasq]
    field_simp [hε.ne', hll_pos.ne', hn_ne]
  rw [halg, div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (by linarith) hll_pos.le) (sq_nonneg ε⁻¹)

/-- **Interior negligibility**: with $\alpha_n = (\log \log n)^{-1}$,
$$a_n^{-1} Y_n \stackrel{\mathbb{P}}{\longrightarrow} 0 \qquad (n \to \infty).$$ -/
theorem tendsto_prob_inv_jaeschkeScale_mul_interiorSup_gt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : (n : ℕ) → Fin n → Ω → ℝ} (hX_indep : ∀ n, iIndepFun (X n) P)
    (hX_law : ∀ n i, HasLaw (X n i) (uniformMeasure 0 1) P)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun n : ℕ ↦ P.real {ω | ε < (jaeschkeScale n)⁻¹ *
        stdUniformInteriorSup n (jaeschkeTruncSeq n) (fun i ↦ X n i ω)})
      atTop (𝓝 0) := by
  have hll_top : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hrate : Tendsto
      (fun n : ℕ ↦ ε⁻¹ ^ 2 * ((Real.log (jaeschkeTruncSeq n)⁻¹ + 1) /
        Real.log (Real.log (n : ℝ)))) atTop (𝓝 0) := by
    have hlog_div : Tendsto (fun n : ℕ ↦
        (Real.log (Real.log (Real.log (n : ℝ))) + 1) / Real.log (Real.log (n : ℝ)))
        atTop (𝓝 0) := by
      have h1 := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hll_top
      have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.log (Real.log (n : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hll_top
      simpa [add_div] using h1.add h2
    have hmul0 : Tendsto (fun n : ℕ ↦
        ε⁻¹ ^ 2 * ((Real.log (Real.log (Real.log (n : ℝ))) + 1) /
          Real.log (Real.log (n : ℝ)))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hlog_div.const_mul (ε⁻¹ ^ 2)
    refine hmul0.congr fun n ↦ ?_
    rw [jaeschkeTruncSeq_def, inv_inv]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hrate
  filter_upwards [eventually_ge_atTop 16,
    tendsto_jaeschkeTruncSeq_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
    n hn hlt
  exact probReal_inv_jaeschkeScale_mul_interiorSup_gt_le hn (hX_indep n) (hX_law n)
    ⟨jaeschkeTruncSeq_pos_of_sixteen_le hn, hlt⟩ hε

end InteriorNegligibility

/-! ### 3. Maximizer localization inclusion, localization bound,
and symmetry -/

section LocalizationAndSymmetry

/-- **Maximizer localization inclusion**: on `(0, 1)^n` with `0 < n` and `a ∈ (0, 1/2)`, if
$\tau_n(x) \in (a, 1 - a]$, then $Z_n(x) \le Y_n(x)$. -/
theorem maxLoc_mem_Ioc_imp_outerSup_le_interiorSup {n : ℕ} (hn : 0 < n) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2)) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1)
    (htau : stdUniformMaxLoc n x ∈ Set.Ioc a (1 - a)) :
    stdUniformOuterSup n a x ≤ stdUniformInteriorSup n a x := by
  by_contra! hgt
  have hsup_eq : stdUniformEmpiricalSup n x = stdUniformOuterSup n a x := by
    rw [stdUniformEmpiricalSup_eq_max_interior_outer hn ha hx, max_eq_right hgt.le]
  have hatt := max_stdUniformEmpiricalProcess_leftLim_stdUniformMaxLoc hn hx
  rw [hsup_eq] at hatt
  rcases max_choice (stdUniformEmpiricalProcess n x (stdUniformMaxLoc n x))
      (stdUniformEmpiricalLeftLim n x (stdUniformMaxLoc n x)) with hcase | hcase
  · have hle := stdUniformEmpiricalProcess_le_interiorSup hn ha hx ⟨htau.1.le, htau.2⟩
    linarith [hcase.symm.trans hatt]
  · have htau_mem : stdUniformMaxLoc n x ∈ Set.Ioo (0 : ℝ) 1 := stdUniformMaxLoc_mem_Ioo hn hx
    have hlim := tendsto_nhdsLT_stdUniformEmpiricalProcess x htau_mem
    have hleft_le : stdUniformEmpiricalLeftLim n x (stdUniformMaxLoc n x) ≤
        stdUniformInteriorSup n a x := by
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT htau.1] with s hs
      exact stdUniformEmpiricalProcess_le_interiorSup hn ha hx ⟨hs.1.le, hs.2.le.trans htau.2⟩
    linarith [hcase.symm.trans hatt]

/-- When $\tau_n(x) \in (a, 1 - a]$ on `(0, 1)^n` (`0 < n`, `a ∈ (0, 1/2)`), the overall supremum
coincides with the interior supremum ($V_n(x) = Y_n(x)$). -/
theorem maxLoc_mem_Ioc_imp_empiricalSup_eq_interiorSup {n : ℕ} (hn : 0 < n) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2)) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1)
    (htau : stdUniformMaxLoc n x ∈ Set.Ioc a (1 - a)) :
    stdUniformEmpiricalSup n x = stdUniformInteriorSup n a x := by
  rw [stdUniformEmpiricalSup_eq_max_interior_outer hn ha hx,
    max_eq_left (maxLoc_mem_Ioc_imp_outerSup_le_interiorSup hn ha hx htau)]

/-- **Finite-sample localization probability bound**: for every `16 ≤ n`, `a ∈ (0, 1/2)`, and
`ε < 1/2`,
$$\mathbb{P}(\tau_n \in (a, 1 - a]) \le
  \mathbb{P}(|a_n^{-1} V_n - 1| \ge \varepsilon) + \mathbb{P}(a_n^{-1} Y_n > \varepsilon).$$ -/
theorem probReal_maxLoc_mem_Ioc_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 16 ≤ n)
    {X : Fin n → Ω → ℝ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (uniformMeasure 0 1) P)
    {a ε : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hε12 : ε < 1 / 2) :
    P.real {ω | stdUniformMaxLoc n (fun i ↦ X i ω) ∈ Set.Ioc a (1 - a)} ≤
      P.real {ω | ε ≤ |(jaeschkeScale n)⁻¹ *
        stdUniformEmpiricalSup n (fun i ↦ X i ω) - 1|} +
      P.real {ω | ε < (jaeschkeScale n)⁻¹ *
        stdUniformInteriorSup n a (fun i ↦ X i ω)} := by
  have hn_pos : 0 < n := by omega
  have ha_pos : 0 < jaeschkeScale n := jaeschkeScale_pos_of_sixteen_le hn
  have hae_Ioo : ∀ᵐ ω ∂P, ∀ i : Fin n, X i ω ∈ Set.Ioo (0 : ℝ) 1 := by
    filter_upwards [ae_strictMono_and_score_ne hX_indep hX_law] with ω hω
    exact hω.1
  let N_bad : Set Ω := {ω | ¬ ∀ i : Fin n, X i ω ∈ Set.Ioo (0 : ℝ) 1}
  have hN0 : P N_bad = 0 := ae_iff.mp hae_Ioo
  have hN_null : P.real N_bad = 0 := by simp [measureReal_def, hN0]
  have hsub : {ω | stdUniformMaxLoc n (fun i ↦ X i ω) ∈ Set.Ioc a (1 - a)} ⊆
      ({ω | ε ≤ |(jaeschkeScale n)⁻¹ * stdUniformEmpiricalSup n (fun i ↦ X i ω) - 1|} ∪
       {ω | ε < (jaeschkeScale n)⁻¹ * stdUniformInteriorSup n a (fun i ↦ X i ω)}) ∪
      N_bad := by
    intro ω htau
    change stdUniformMaxLoc n (fun i ↦ X i ω) ∈ Set.Ioc a (1 - a) at htau
    by_cases hx : ∀ i : Fin n, X i ω ∈ Set.Ioo (0 : ℝ) 1
    · left
      by_cases hY : ε < (jaeschkeScale n)⁻¹ * stdUniformInteriorSup n a (fun i ↦ X i ω)
      · exact Or.inr hY
      · left
        push Not at hY
        change ε ≤ |(jaeschkeScale n)⁻¹ * stdUniformEmpiricalSup n (fun i ↦ X i ω) - 1|
        rw [maxLoc_mem_Ioc_imp_empiricalSup_eq_interiorSup hn_pos ha hx htau]
        have hnonneg : 0 ≤ (jaeschkeScale n)⁻¹ * stdUniformInteriorSup n a (fun i ↦ X i ω) :=
          mul_nonneg (inv_nonneg.mpr ha_pos.le) (stdUniformInteriorSup_nonneg n a _)
        have h1 : (jaeschkeScale n)⁻¹ * stdUniformInteriorSup n a (fun i ↦ X i ω) - 1 ≤ -ε := by
          linarith
        exact (neg_le_abs _).trans' (by linarith)
    · exact Or.inr hx
  calc P.real {ω | stdUniformMaxLoc n (fun i ↦ X i ω) ∈ Set.Ioc a (1 - a)}
      ≤ P.real (({ω | ε ≤ |(jaeschkeScale n)⁻¹ *
            stdUniformEmpiricalSup n (fun i ↦ X i ω) - 1|} ∪
          {ω | ε < (jaeschkeScale n)⁻¹ *
            stdUniformInteriorSup n a (fun i ↦ X i ω)}) ∪ N_bad) :=
        measureReal_mono hsub
    _ ≤ P.real ({ω | ε ≤ |(jaeschkeScale n)⁻¹ *
            stdUniformEmpiricalSup n (fun i ↦ X i ω) - 1|} ∪
          {ω | ε < (jaeschkeScale n)⁻¹ *
            stdUniformInteriorSup n a (fun i ↦ X i ω)}) + P.real N_bad :=
        measureReal_union_le _ _
    _ ≤ P.real {ω | ε ≤ |(jaeschkeScale n)⁻¹ *
          stdUniformEmpiricalSup n (fun i ↦ X i ω) - 1|} +
        P.real {ω | ε < (jaeschkeScale n)⁻¹ *
          stdUniformInteriorSup n a (fun i ↦ X i ω)} := by
        rw [hN_null, add_zero]
        exact measureReal_union_le _ _

/-- **Reflection equality for the upper boundary tail**: for every `0 < n`, `a ∈ (0, 1/2)`, and
`y : ℝ`,
$$\mathbb{P}(\tau_n \ge 1 - a,\, a_n V_n - b_n \le y) =
  \mathbb{P}(\tau_n \le a,\, a_n V_n - b_n \le y).$$ -/
theorem probReal_maxLoc_ge_one_sub_and_le_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (uniformMeasure 0 1) P)
    (a y : ℝ) :
    P.real {ω | 1 - a ≤ stdUniformMaxLoc n (fun i ↦ X i ω) ∧
        jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X i ω) - jaeschkeShift n ≤ y} =
      P.real {ω | stdUniformMaxLoc n (fun i ↦ X i ω) ≤ a ∧
        jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X i ω) - jaeschkeShift n ≤ y} := by
  have hid := identDistrib_stdUniformMaxLoc_stdUniformEmpiricalSup_one_sub hn hX_indep hX_law
  let S : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.1 ≤ a ∧ jaeschkeScale n * p.2 - jaeschkeShift n ≤ y}
  have hS_meas : MeasurableSet S :=
    (measurable_fst measurableSet_Iic).inter
      (measurableSet_le
        ((measurable_const.mul measurable_snd).sub measurable_const) measurable_const)
  have h1 : {ω | stdUniformMaxLoc n (fun i ↦ X i ω) ≤ a ∧
      jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X i ω) - jaeschkeShift n ≤ y} =
      (fun ω ↦ (stdUniformMaxLoc n (fun i ↦ X i ω),
        stdUniformEmpiricalSup n (fun i ↦ X i ω))) ⁻¹' S := rfl
  have h2 : {ω | 1 - a ≤ stdUniformMaxLoc n (fun i ↦ X i ω) ∧
      jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X i ω) - jaeschkeShift n ≤ y} =
      (fun ω ↦ (1 - stdUniformMaxLoc n (fun i ↦ X i ω),
        stdUniformEmpiricalSup n (fun i ↦ X i ω))) ⁻¹' S := by
    ext ω; simp only [S, Set.mem_ofPred_eq, Set.mem_preimage]; constructor
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, h2⟩
  rw [h1, h2]
  simp only [measureReal_def, hid.measure_mem_eq hS_meas]

/-- **Symmetric three-way decomposition**: for every `0 < n`, `a ∈ (0, 1/2)`, and `y : ℝ`,
$$\mathbb{P}(a_n V_n - b_n \le y) =
  2\,\mathbb{P}(\tau_n \le a,\, a_n V_n - b_n \le y) +
  \mathbb{P}(\tau_n \in (a, 1 - a),\, a_n V_n - b_n \le y).$$ -/
theorem probReal_jaeschke_le_eq_two_mul_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (uniformMeasure 0 1) P)
    {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2)) (y : ℝ) :
    P.real {ω | jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X i ω) -
        jaeschkeShift n ≤ y} =
      2 * P.real {ω | stdUniformMaxLoc n (fun i ↦ X i ω) ≤ a ∧
          jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X i ω) - jaeschkeShift n ≤ y} +
        P.real {ω | stdUniformMaxLoc n (fun i ↦ X i ω) ∈ Set.Ioo a (1 - a) ∧
          jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X i ω) - jaeschkeShift n ≤ y} := by
  have hVec : HasLaw (fun ω i ↦ X i ω) (unifPi n) P := hX_indep.hasLaw_pi hX_law
  have htau_meas : Measurable (stdUniformMaxLoc n) := measurable_stdUniformMaxLoc n
  have hV_meas : Measurable fun x : Fin n → ℝ ↦
      jaeschkeScale n * stdUniformEmpiricalSup n x - jaeschkeShift n :=
    (measurable_const.mul (measurable_stdUniformEmpiricalSup n)).sub measurable_const
  let F_all : Set (Fin n → ℝ) :=
    {x | jaeschkeScale n * stdUniformEmpiricalSup n x - jaeschkeShift n ≤ y}
  let F1 : Set (Fin n → ℝ) :=
    {x | stdUniformMaxLoc n x ≤ a ∧
      jaeschkeScale n * stdUniformEmpiricalSup n x - jaeschkeShift n ≤ y}
  let F2 : Set (Fin n → ℝ) :=
    {x | stdUniformMaxLoc n x ∈ Set.Ioo a (1 - a) ∧
      jaeschkeScale n * stdUniformEmpiricalSup n x - jaeschkeShift n ≤ y}
  let F3 : Set (Fin n → ℝ) :=
    {x | 1 - a ≤ stdUniformMaxLoc n x ∧
      jaeschkeScale n * stdUniformEmpiricalSup n x - jaeschkeShift n ≤ y}
  have hF_all_meas : MeasurableSet F_all := hV_meas measurableSet_Iic
  have hF1_meas : MeasurableSet F1 :=
    (htau_meas measurableSet_Iic).inter (hV_meas measurableSet_Iic)
  have hF2_meas : MeasurableSet F2 :=
    (htau_meas measurableSet_Ioo).inter (hV_meas measurableSet_Iic)
  have hF3_meas : MeasurableSet F3 :=
    (htau_meas measurableSet_Ici).inter (hV_meas measurableSet_Iic)
  have hpart : F_all = (F1 ∪ F2) ∪ F3 := by
    ext x
    simp only [F_all, F1, F2, F3, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioo]
    constructor
    · intro hV
      rcases le_or_gt (stdUniformMaxLoc n x) a with h1 | h1
      · exact Or.inl (Or.inl ⟨h1, hV⟩)
      · rcases lt_or_ge (stdUniformMaxLoc n x) (1 - a) with h2 | h2
        · exact Or.inl (Or.inr ⟨⟨h1, h2⟩, hV⟩)
        · exact Or.inr ⟨h2, hV⟩
    · rintro ((⟨_, hV⟩ | ⟨_, hV⟩) | ⟨_, hV⟩) <;> exact hV
  have hdisj12 : Disjoint F1 F2 := by
    rw [Set.disjoint_left]; rintro x ⟨h1, _⟩ ⟨⟨h2, _⟩, _⟩; linarith
  have hdisj123 : Disjoint (F1 ∪ F2) F3 := by
    rw [Set.disjoint_left]
    rintro x (⟨h1, _⟩ | ⟨⟨_, h2⟩, _⟩) ⟨h3, _⟩ <;> linarith [ha.2]
  have hlaw_all : P.real {ω | jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X i ω) -
      jaeschkeShift n ≤ y} = (unifPi n).real F_all :=
    hVec.measureReal_eq hF_all_meas
  have hlaw_1 : P.real {ω | stdUniformMaxLoc n (fun i ↦ X i ω) ≤ a ∧
      jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X i ω) - jaeschkeShift n ≤ y} =
      (unifPi n).real F1 :=
    hVec.measureReal_eq hF1_meas
  have hlaw_2 : P.real {ω | stdUniformMaxLoc n (fun i ↦ X i ω) ∈ Set.Ioo a (1 - a) ∧
      jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X i ω) - jaeschkeShift n ≤ y} =
      (unifPi n).real F2 :=
    hVec.measureReal_eq hF2_meas
  have hlaw_3 : P.real {ω | 1 - a ≤ stdUniformMaxLoc n (fun i ↦ X i ω) ∧
      jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X i ω) - jaeschkeShift n ≤ y} =
      (unifPi n).real F3 :=
    hVec.measureReal_eq hF3_meas
  have hmeas_sum : (unifPi n).real F_all =
      (unifPi n).real F1 + (unifPi n).real F2 + (unifPi n).real F3 := by
    rw [hpart, measureReal_union hdisj123 hF3_meas,
      measureReal_union hdisj12 hF2_meas]
  rw [hlaw_all, hlaw_1, hlaw_2, hmeas_sum, ← hlaw_3,
    probReal_maxLoc_ge_one_sub_and_le_eq hn hX_indep hX_law a y, hlaw_1]
  ring

end LocalizationAndSymmetry

end Papers.arxiv_2512_17674
