module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter W. Glynn, Zeyu Zheng, "Approximation
   of Markov chain expectations and the key role of stationary distribution convergence",
   arXiv:2505.03168, https://arxiv.org/abs/2505.03168, DOI:
   https://doi.org/10.1017/jpr.2026.10093. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03168.Interchange
public import TauCeti.Probability.Kernel.ClosedClass.Invariance
public import TauCeti.Probability.Kernel.PMF

import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Kernel.Invariance

/-!
# Countable-State Strong Interchange, Absorbing Truncations, and Weighted Limits

This module formalizes the countable-state interchange theory from Section 1 and Section 2 of
Peter W. Glynn and Zeyu Zheng, *Approximation of Markov Chain Expectations and the Key Role of
Stationary Distribution Convergence* (`arXiv:2505.03168`,
`main_in_template.tex`, lines 53–118 and 244–298), building on
`Papers.arxiv_2505_03168.Interchange`:

1. **Countable Scheffé `ℓ¹` bridge, strong interchange, diagonal equivalence, and covariances**:
   `tendsto_tsum_abs_measureReal_singleton_sub_of_pointwise`,
   `tendsto_iSup_tsum_abs_pow_sub_of_pointwise`,
   `forall_tendsto_pow_seq_iff_tendsto_iSup_tsum_abs`, and
   `tendsto_iSup_abs_cov_sub_of_pointwise`.
2. **Absorbing state-space truncations**: `truncateExtendKernel`, `truncateZeroExtendMeasure`,
   `invariant_truncateExtendKernel_truncateZeroExtendMeasure_iff`, and
   `tendsto_iSup_tsum_abs_pow_sub_truncateExtendKernel`.
3. **Weighted countable strong interchange, tightness counterexample, and finite support**:
   `tendsto_iSup_tsum_weighted_abs_pow_sub`,
   `exists_markovKernel_pointwise_not_tendsto_tsum_abs`, and
   `tendsto_iSup_tsum_weighted_abs_pow_sub_of_finite_support`.
4. **Countably infinite `ℕ` catastrophic-reset truncation benchmark**: `limitResetKernel`,
   `resetKernel`, `truncSet`, `truncGeomSubMeasure`, `resetKernel_eq_truncateExtendKernel`,
   `tendsto_iSup_tsum_abs_pow_sub_resetKernel_via_truncateExtend`, `truncGeomPMF`, `limitGeomPMF`,
   `eq_truncGeom_of_invariant_resetKernel`, `eq_limitGeom_of_invariant_limitResetKernel`,
   `tendsto_iSup_tsum_abs_pow_sub_resetKernel`, and
   `tendsto_iSup_tsum_weighted_abs_pow_sub_resetKernel`.

## Main declarations

* `Papers.arxiv_2505_03168.tendsto_tsum_abs_measureReal_singleton_sub_of_pointwise`
* `Papers.arxiv_2505_03168.tendsto_iSup_tsum_abs_pow_sub_of_pointwise`
* `Papers.arxiv_2505_03168.forall_tendsto_pow_seq_iff_tendsto_iSup_tsum_abs`
* `Papers.arxiv_2505_03168.tendsto_iSup_abs_cov_sub_of_pointwise`
* `Papers.arxiv_2505_03168.truncateExtendKernel`,
  `Papers.arxiv_2505_03168.truncateZeroExtendMeasure`,
  `Papers.arxiv_2505_03168.invariant_truncateExtendKernel_truncateZeroExtendMeasure`,
  `Papers.arxiv_2505_03168.tendsto_iSup_tsum_abs_pow_sub_truncateExtendKernel`
* `Papers.arxiv_2505_03168.tendsto_iSup_tsum_weighted_abs_pow_sub`,
  `Papers.arxiv_2505_03168.exists_markovKernel_pointwise_not_tendsto_tsum_abs`,
  `Papers.arxiv_2505_03168.tendsto_iSup_tsum_weighted_abs_pow_sub_of_finite_support`
* `Papers.arxiv_2505_03168.resetKernel`, `Papers.arxiv_2505_03168.limitResetKernel`,
  `Papers.arxiv_2505_03168.truncSet`, `Papers.arxiv_2505_03168.truncGeomSubMeasure`,
  `Papers.arxiv_2505_03168.resetKernel_eq_truncateExtendKernel`,
  `Papers.arxiv_2505_03168.tendsto_iSup_tsum_abs_pow_sub_resetKernel_via_truncateExtend`,
  `Papers.arxiv_2505_03168.truncGeomPMF`, `Papers.arxiv_2505_03168.limitGeomPMF`,
  `Papers.arxiv_2505_03168.eq_truncGeom_of_invariant_resetKernel`,
  `Papers.arxiv_2505_03168.eq_limitGeom_of_invariant_limitResetKernel`,
  `Papers.arxiv_2505_03168.tendsto_iSup_tsum_abs_pow_sub_resetKernel`,
  `Papers.arxiv_2505_03168.tendsto_iSup_tsum_weighted_abs_pow_sub_resetKernel`

## Source correspondence

* `main_in_template.tex` (`arXiv:2505.03168`):
  - Section 1, Eq. `(1.1)`–`(1.6)` & lag-`m` covariances (lines 59–105):
    `forall_tendsto_pow_seq_iff_tendsto_iSup_tsum_abs`, `tendsto_iSup_abs_cov_sub_of_pointwise`.
  - Section 2, Corollary 1 & Scheffé's lemma (lines 244–258):
    `tendsto_tsum_abs_measureReal_singleton_sub_of_pointwise`,
    `tendsto_iSup_tsum_abs_pow_sub_of_pointwise`,
    `exists_markovKernel_pointwise_not_tendsto_tsum_abs`.
  - Section 2, Remark 2.3 absorbing truncations (lines 259–261):
    `truncateExtendKernel`, `truncateZeroExtendMeasure`,
    `tendsto_iSup_tsum_abs_pow_sub_truncateExtendKernel`,
    `tendsto_iSup_tsum_abs_pow_sub_resetKernel_via_truncateExtend`.
  - Section 2, Corollary 2, Eq. `(2.6)`–`(2.9)` (lines 263–298):
    `tendsto_iSup_tsum_weighted_abs_pow_sub`,
    `tendsto_iSup_tsum_weighted_abs_pow_sub_of_finite_support`,
    `tendsto_iSup_tsum_weighted_abs_pow_sub_resetKernel`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2505_03168

/-! ### 1. Countable Scheffé Bridge, Strong Interchange, Diagonal Equivalence, and Covariances -/

section CountableInterchange

variable {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] in
private lemma tendsto_tsum_abs_sub_of_tendsto_tsum {f : ℕ → S → ℝ} {g : S → ℝ}
    (hf_nn : ∀ n y, 0 ≤ f n y) (hg_nn : ∀ y, 0 ≤ g y)
    (hf_sum : ∀ n, Summable (f n)) (hg_sum : Summable g)
    (hpt : ∀ y : S, Tendsto (fun n ↦ f n y) atTop (𝓝 (g y)))
    (htsum : Tendsto (fun n ↦ ∑' y : S, f n y) atTop (𝓝 (∑' y : S, g y))) :
    Tendsto (fun n ↦ ∑' y : S, |f n y - g y|) atTop (𝓝 0) := by
  have hpos_sum : ∀ n, Summable (fun y : S ↦ max (g y - f n y) 0) := fun n ↦
    hg_sum.of_nonneg_of_le (fun _ ↦ le_max_right _ _)
      (fun y ↦ max_le (sub_le_self _ (hf_nn n y)) (hg_nn y))
  have hpos_tend : Tendsto (fun n ↦ ∑' y : S, max (g y - f n y) 0) atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (bound := g)
      (f := fun n y ↦ max (g y - f n y) 0) (g := fun _ : S ↦ (0 : ℝ)) hg_sum
      (fun y ↦ by
        simpa [sub_self, max_self] using
          (tendsto_const_nhds (x := g y)).sub (hpt y) |>.max (tendsto_const_nhds (x := (0 : ℝ))))
      (Eventually.of_forall fun n y ↦ by
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (sub_le_self _ (hf_nn n y)) (hg_nn y))
    simpa using h
  have hsplit : ∀ n, (∑' y : S, |f n y - g y|) =
      (∑' y : S, f n y - ∑' y : S, g y) + 2 * ∑' y : S, max (g y - f n y) 0 := fun n ↦ by
    have hpt_eq : ∀ y : S, |f n y - g y| =
        (f n y - g y) + 2 * max (g y - f n y) 0 := fun y ↦ by
      rcases le_total (f n y) (g y) with hle | hge
      · rw [abs_of_nonpos (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle)]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr hge), max_eq_right (sub_nonpos.mpr hge)]; ring
    simp_rw [hpt_eq]
    rw [((hf_sum n).sub hg_sum).tsum_add ((hpos_sum n).mul_left 2),
      (hf_sum n).tsum_sub hg_sum, (hpos_sum n).tsum_mul_left]
  simp_rw [hsplit]
  simpa using (htsum.sub_const (∑' y : S, g y)).add (hpos_tend.const_mul 2)

private lemma summable_and_tsum_measureReal_singleton (ν : Measure S) [IsProbabilityMeasure ν] :
    Summable (fun y : S ↦ ν.real {y}) ∧ ∑' y : S, ν.real {y} = 1 := by
  have htsum_enn : ∑' y : S, ν {y} = 1 := by
    have hu := ν.tsum_indicator_apply_singleton Set.univ MeasurableSet.univ
    simpa using hu
  have hsum : Summable (fun y : S ↦ ν.real {y}) := by
    simpa only [Measure.real] using
      ENNReal.summable_toReal (htsum_enn ▸ ENNReal.one_ne_top)
  refine ⟨hsum, ?_⟩
  have hto := ENNReal.tsum_toReal_eq (f := fun y : S ↦ ν {y}) (fun y ↦ measure_ne_top ν {y})
  rw [htsum_enn, ENNReal.toReal_one] at hto
  simpa only [Measure.real] using hto.symm

/-- Pointwise singleton convergence of probability measures on a countable state space upgrades
automatically to `ℓ¹` total-variation convergence `∑' y, |(η n).real {y} - η_inf.real {y}| → 0`. -/
theorem tendsto_tsum_abs_measureReal_singleton_sub_of_pointwise
    (η : ℕ → Measure S) [∀ n, IsProbabilityMeasure (η n)]
    (η_inf : Measure S) [IsProbabilityMeasure η_inf]
    (hpt : ∀ y : S, Tendsto (fun n ↦ (η n).real {y}) atTop (𝓝 (η_inf.real {y}))) :
    Tendsto (fun n ↦ ∑' y : S, |(η n).real {y} - η_inf.real {y}|) atTop (𝓝 0) :=
  tendsto_tsum_abs_sub_of_tendsto_tsum
    (fun _ _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_nonneg)
    (fun n ↦ (summable_and_tsum_measureReal_singleton (η n)).1)
    (summable_and_tsum_measureReal_singleton η_inf).1 hpt
    (by
      simp_rw [(summable_and_tsum_measureReal_singleton _).2]
      exact tendsto_const_nhds)

private lemma tendstoInTV_of_pointwise (η : ℕ → Measure S) [∀ n, IsProbabilityMeasure (η n)]
    (η_inf : Measure S) [IsProbabilityMeasure η_inf]
    (hpt : ∀ y : S, Tendsto (fun n ↦ (η n).real {y}) atTop (𝓝 (η_inf.real {y}))) :
    TendstoInTV η η_inf := by
  rw [tendstoInTV_iff]; simp_rw [tvDist_eq_tsum_abs_singleton]
  exact tendsto_tsum_abs_measureReal_singleton_sub_of_pointwise η η_inf hpt

private lemma bddAbove_tsum_abs_pow_sub (Q₁ Q₂ : Kernel S S) [IsMarkovKernel Q₁]
    [IsMarkovKernel Q₂] (x : S) :
    BddAbove (range fun m : ℕ ↦ ∑' y : S, |((Q₁ ^ m) x).real {y} - ((Q₂ ^ m) x).real {y}|) :=
  ⟨2, by
    rintro _ ⟨m, rfl⟩; dsimp only
    rw [← tvDist_eq_tsum_abs_singleton]
    exact tvDist_le_two_of_isProbabilityMeasure _ _⟩

/-- On a countable state space, entrywise transition convergence
`(P n x).real {y} → (P_inf x).real {y}`, pointwise ergodic convergence
`((P_inf ^ m) x).real {y} → π_inf.real {y}`, and pointwise stationary convergence
`(π n).real {y} → π_inf.real {y}` imply uniform-in-time `ℓ¹` strong interchange
`⨆ m : ℕ, ∑' y : S, |((P n ^ m) x).real {y} - ((P_inf ^ m) x).real {y}| → 0` for every `x : S`. -/
theorem tendsto_iSup_tsum_abs_pow_sub_of_pointwise
    (P : ℕ → Kernel S S) [∀ n, IsMarkovKernel (P n)] (P_inf : Kernel S S) [IsMarkovKernel P_inf]
    {π : ℕ → Measure S} [∀ n, IsProbabilityMeasure (π n)] (hπ : ∀ n, (P n).Invariant (π n))
    {π_inf : Measure S} [IsProbabilityMeasure π_inf] (hπ_inf : P_inf.Invariant π_inf)
    (h1 : ∀ x y : S, Tendsto (fun n ↦ (P n x).real {y}) atTop (𝓝 ((P_inf x).real {y})))
    (h2 : ∀ x y : S, Tendsto (fun m ↦ ((P_inf ^ m) x).real {y}) atTop (𝓝 (π_inf.real {y})))
    (h3 : ∀ y : S, Tendsto (fun n ↦ (π n).real {y}) atTop (𝓝 (π_inf.real {y}))) (x : S) :
    Tendsto (fun n ↦ ⨆ m : ℕ, ∑' y : S, |((P n ^ m) x).real {y} - ((P_inf ^ m) x).real {y}|)
      atTop (𝓝 0) := by
  simpa only [tvDist_eq_tsum_abs_singleton] using tendsto_iSup_tvDist_pow_of_interchange P P_inf
    hπ hπ_inf (fun z ↦ tendstoInTV_of_pointwise _ _ (h1 z))
    (fun z ↦ tendstoInTV_of_pointwise _ _ (h2 z)) (tendstoInTV_of_pointwise _ _ h3) x

/-- Equivalence between universal diagonal convergence along every diverging sequence `m_seq → ∞`
and uniform-in-`m` `ℓ¹` strong interchange on a countable state space, given one-step entrywise
transition convergence and pointwise convergence of `(P_inf ^ m) x` to `π_inf`. -/
theorem forall_tendsto_pow_seq_iff_tendsto_iSup_tsum_abs
    (P : ℕ → Kernel S S) [∀ n, IsMarkovKernel (P n)] (P_inf : Kernel S S) [IsMarkovKernel P_inf]
    {π_inf : Measure S} [IsProbabilityMeasure π_inf] (x : S)
    (h1 : ∀ z y : S, Tendsto (fun n ↦ (P n z).real {y}) atTop (𝓝 ((P_inf z).real {y})))
    (h2 : ∀ y : S, Tendsto (fun m ↦ ((P_inf ^ m) x).real {y}) atTop (𝓝 (π_inf.real {y}))) :
    (∀ m_seq : ℕ → ℕ, Tendsto m_seq atTop atTop →
        ∀ y : S, Tendsto (fun n ↦ ((P n ^ (m_seq n)) x).real {y}) atTop (𝓝 (π_inf.real {y}))) ↔
      Tendsto (fun n ↦ ⨆ m : ℕ, ∑' y : S, |((P n ^ m) x).real {y} - ((P_inf ^ m) x).real {y}|)
        atTop (𝓝 0) := by
  classical
  let d : ℕ → ℕ → ℝ := fun n m ↦ tvDist ((P n ^ m) x) ((P_inf ^ m) x)
  have hd_eq : ∀ n m, d n m = ∑' y : S, |((P n ^ m) x).real {y} - ((P_inf ^ m) x).real {y}| :=
    fun n m ↦ tvDist_eq_tsum_abs_singleton
  have hd_bdd : ∀ n, BddAbove (range (fun m : ℕ ↦ d n m)) := fun n ↦
    ⟨2, by rintro _ ⟨m, rfl⟩; exact tvDist_le_two_of_isProbabilityMeasure _ _⟩
  have h2_tv := tendstoInTV_iff.mp (tendstoInTV_of_pointwise (fun m ↦ (P_inf ^ m) x) π_inf h2)
  constructor
  · intro hdiag
    have hfin_m : ∀ m : ℕ, Tendsto (fun n ↦ d n m) atTop (𝓝 0) := fun m ↦ by
      have h1_ipm : ∀ z : S,
          Tendsto (fun n ↦ ipmDist unitBoundedSet (P n z) (P_inf z)) atTop (𝓝 0) := fun z ↦ by
        simpa only [ipmDist_unitBoundedSet_eq_tvDist] using
          tendstoInTV_iff.mp (tendstoInTV_of_pointwise (fun n ↦ P n z) (P_inf z) (h1 z))
      simpa only [d, ipmDist_unitBoundedSet_eq_tvDist] using tendsto_ipmDist_pow_of_one_step
        (fun _ ↦ measurable_of_mem_unitBoundedSet) isUniversallyBounded_unitBoundedSet
        P P_inf (fun n ↦ hasFunctionInclusion_unitBoundedSet (P n)) h1_ipm m x
    simp_rw [← hd_eq]
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot; push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    have hbad : ∀ N : ℕ, ∃ n ≥ N, ∃ m : ℕ, ε / 2 < d n m := fun N ↦ by
      obtain ⟨n, hn, hdist⟩ := hfreq N
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_ciSup_of_le (hd_bdd n) 0 tvDist_nonneg)]
        at hdist
      obtain ⟨m, hm⟩ := (lt_ciSup_iff (hd_bdd n)).mp (by linarith : ε / 2 < ⨆ m : ℕ, d n m)
      exact ⟨n, hn, m, hm⟩
    let m_seq : ℕ → ℕ := fun n ↦
      if h : ∃ m : ℕ, ε / 2 < d n m then Classical.choose h else n
    have hm_atTop : Tendsto m_seq atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro K
      have hchoose : ∀ j ∈ Finset.range (K + 1), ∃ N, ∀ n ≥ N, d n j ≤ ε / 2 := fun j _ ↦ by
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hfin_m j)) (ε / 2) (half_pos hε)
        exact ⟨N, fun n hn ↦ by
          have hlt := hN n hn
          rw [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg] at hlt; exact hlt.le⟩
      choose N_j hN_j using hchoose
      let N_fin : ℕ := (Finset.range (K + 1)).sup fun j ↦
        if hj : j ∈ Finset.range (K + 1) then N_j j hj else 0
      refine ⟨max K N_fin, fun n hn ↦ ?_⟩
      by_cases hex : ∃ m : ℕ, ε / 2 < d n m
      · have hspec : ε / 2 < d n (m_seq n) := by
          simpa only [m_seq, hex, ↓reduceDIte] using Classical.choose_spec hex
        by_contra hltK
        have hj_mem : m_seq n ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
        have hNj : N_j (m_seq n) hj_mem ≤ N_fin := by
          simpa only [hj_mem, ↓reduceDIte] using Finset.le_sup
            (f := fun i ↦ if hi : i ∈ Finset.range (K + 1) then N_j i hi else 0) hj_mem
        linarith [hN_j (m_seq n) hj_mem n (hNj.trans ((le_max_right K N_fin).trans hn))]
      · simp only [m_seq, hex, ↓reduceDIte]; exact (le_max_left K N_fin).trans hn
    have hdiag_tv := tendstoInTV_iff.mp
      (tendstoInTV_of_pointwise (fun n ↦ (P n ^ (m_seq n)) x) π_inf (hdiag m_seq hm_atTop))
    have hd_seq_tend : Tendsto (fun n ↦ d n (m_seq n)) atTop (𝓝 0) := by
      have hbound : ∀ n, d n (m_seq n) ≤
          tvDist ((P n ^ (m_seq n)) x) π_inf + tvDist ((P_inf ^ (m_seq n)) x) π_inf := fun n ↦ by
        simp only [d, ← ipmDist_unitBoundedSet_eq_tvDist]
        rw [ipmDist_comm unitBoundedSet ((P_inf ^ (m_seq n)) x) π_inf]
        exact ipmDist_triangle isUniversallyBounded_unitBoundedSet _ π_inf _
      have hadd : Tendsto
          (fun n ↦ tvDist ((P n ^ (m_seq n)) x) π_inf + tvDist ((P_inf ^ (m_seq n)) x) π_inf)
          atTop (𝓝 0) := by
        simpa only [add_zero, Function.comp_def] using hdiag_tv.add (h2_tv.comp hm_atTop)
      exact squeeze_zero (fun _ ↦ tvDist_nonneg) hbound hadd
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hd_seq_tend) (ε / 2) (half_pos hε)
    obtain ⟨n, hn, m, hm_gt⟩ := hbad N₀
    have hex : ∃ k : ℕ, ε / 2 < d n k := ⟨m, hm_gt⟩
    have hgt : ε / 2 < d n (m_seq n) := by
      simpa only [m_seq, hex, ↓reduceDIte] using Classical.choose_spec hex
    have hlt := hN₀ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg] at hlt; linarith
  · intro hunif m_seq hm y
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hpt_le : ∀ n, ‖((P n ^ (m_seq n)) x).real {y} - π_inf.real {y}‖ ≤
        (⨆ m : ℕ, d n m) + |((P_inf ^ (m_seq n)) x).real {y} - π_inf.real {y}| := fun n ↦ by
      rw [Real.norm_eq_abs]
      have htri : |((P n ^ (m_seq n)) x).real {y} - π_inf.real {y}| ≤
          |((P n ^ (m_seq n)) x).real {y} - ((P_inf ^ (m_seq n)) x).real {y}| +
            |((P_inf ^ (m_seq n)) x).real {y} - π_inf.real {y}| := by
        rw [show ((P n ^ (m_seq n)) x).real {y} - π_inf.real {y} =
          (((P n ^ (m_seq n)) x).real {y} - ((P_inf ^ (m_seq n)) x).real {y}) +
            (((P_inf ^ (m_seq n)) x).real {y} - π_inf.real {y}) by ring]
        exact abs_add_le _ _
      exact htri.trans (add_le_add_left
        ((abs_measureReal_sub_le_tvDist (measurableSet_singleton y)).trans
          (le_ciSup (hd_bdd n) (m_seq n))) _)
    have hunif' : Tendsto (fun n ↦ ⨆ m : ℕ, d n m) atTop (𝓝 0) := by simpa only [hd_eq] using hunif
    have h2_y : Tendsto (fun n ↦ |((P_inf ^ (m_seq n)) x).real {y} - π_inf.real {y}|) atTop (𝓝 0) :=
      by simpa only [Real.norm_eq_abs, Function.comp_def] using
        tendsto_iff_norm_sub_tendsto_zero.mp ((h2 y).comp hm)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hpt_le
      (by simpa only [add_zero] using hunif'.add h2_y)

/-- On a countable state space, entrywise transition convergence, pointwise `P_inf`-ergodicity,
and pointwise stationary convergence imply uniform-in-`(j, m)` lag-`m` covariance convergence
for every bounded observable `f : S → ℝ`. -/
theorem tendsto_iSup_abs_cov_sub_of_pointwise
    (P : ℕ → Kernel S S) [∀ n, IsMarkovKernel (P n)] (P_inf : Kernel S S) [IsMarkovKernel P_inf]
    {π : ℕ → Measure S} [∀ n, IsProbabilityMeasure (π n)] (hπ : ∀ n, (P n).Invariant (π n))
    {π_inf : Measure S} [IsProbabilityMeasure π_inf] (hπ_inf : P_inf.Invariant π_inf)
    (h1 : ∀ x y : S, Tendsto (fun n ↦ (P n x).real {y}) atTop (𝓝 ((P_inf x).real {y})))
    (h2 : ∀ x y : S, Tendsto (fun m ↦ ((P_inf ^ m) x).real {y}) atTop (𝓝 (π_inf.real {y})))
    (h3 : ∀ y : S, Tendsto (fun n ↦ (π n).real {y}) atTop (𝓝 (π_inf.real {y})))
    {f : S → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf_bdd : ∀ z, |f z| ≤ M) (x : S) :
    Tendsto (fun n ↦ ⨆ p : ℕ × ℕ, |chainLagCov (P n) f x p.1 p.2 -
        chainLagCov P_inf f x p.1 p.2|) atTop (𝓝 0) := by
  refine tendsto_iSup_abs_cov_sub_of_interchange P P_inf x (fun z ↦ ?_)
    (tendstoInTV_of_pointwise _ _ (h2 x)) (measurable_of_countable f) hM hf_bdd
  simp_rw [tvDist_eq_tsum_abs_singleton]
  exact tendsto_iSup_tsum_abs_pow_sub_of_pointwise P P_inf hπ hπ_inf h1 h2 h3 z

end CountableInterchange

/-! ### 2. Absorbing State-Space Truncation and Zero-Extended Stationary Laws -/

section TruncationExtension

variable {S : Type*} [MeasurableSpace S]

/-- Canonical absorbing extension of a truncated transition kernel `Q` from a measurable subset
`A ⊆ S` to `S`: states `x ∈ A` follow `Q x`, while states `x ∉ A` transition deterministically
to the anchor state `s₀`. -/
def truncateExtendKernel (A : Set S) (hA : MeasurableSet A) (s₀ : S) (Q : Kernel S S) :
    Kernel S S :=
  @Kernel.piecewise S S _ _ A (Classical.decPred (· ∈ A)) hA Q
    (Kernel.deterministic (fun _ ↦ s₀) measurable_const)

theorem truncateExtendKernel_def (A : Set S) (hA : MeasurableSet A) (s₀ : S) (Q : Kernel S S) :
    truncateExtendKernel A hA s₀ Q = @Kernel.piecewise S S _ _ A (Classical.decPred (· ∈ A)) hA Q
      (Kernel.deterministic (fun _ ↦ s₀) measurable_const) := by rfl

/-- If `Q` is a Markov kernel, its canonical truncation extension `truncateExtendKernel` is a
Markov kernel. -/
instance isMarkovKernel_truncateExtendKernel (A : Set S) (hA : MeasurableSet A) (s₀ : S)
    (Q : Kernel S S) [IsMarkovKernel Q] : IsMarkovKernel (truncateExtendKernel A hA s₀ Q) := by
  rw [truncateExtendKernel_def]
  exact @Kernel.IsMarkovKernel.piecewise S S _ _ Q
    (Kernel.deterministic (fun _ ↦ s₀) measurable_const) A hA (Classical.decPred (· ∈ A))
    ‹_› inferInstance

@[simp, grind =]
theorem truncateExtendKernel_apply_of_mem {A : Set S} (hA : MeasurableSet A) (s₀ : S)
    (Q : Kernel S S) {x : S} (hx : x ∈ A) : truncateExtendKernel A hA s₀ Q x = Q x := by
  rw [truncateExtendKernel, @Kernel.piecewise_apply S S _ _ Q _ A hA (Classical.decPred (· ∈ A))]
  simp [hx]

@[simp, grind =]
theorem truncateExtendKernel_apply_of_notMem {A : Set S} (hA : MeasurableSet A) (s₀ : S)
    (Q : Kernel S S) {x : S} (hx : x ∉ A) :
    truncateExtendKernel A hA s₀ Q x = Measure.dirac s₀ := by
  rw [truncateExtendKernel, @Kernel.piecewise_apply S S _ _ Q _ A hA (Classical.decPred (· ∈ A))]
  simp [hx, Kernel.deterministic_apply]

/-- When the anchor state `s₀` belongs to `A`, every state `x ∉ A` enters `A` in one step with
probability `1`. -/
theorem truncateExtendKernel_apply_mem_of_notMem {A : Set S} (hA : MeasurableSet A) {s₀ : S}
    (hs₀ : s₀ ∈ A) (Q : Kernel S S) {x : S} (hx : x ∉ A) :
    truncateExtendKernel A hA s₀ Q x A = 1 := by
  rw [truncateExtendKernel_apply_of_notMem hA s₀ Q hx, Measure.dirac_apply' _ hA,
    Set.indicator_of_mem hs₀, Pi.one_apply]

/-- If `A` is closed under `Q`, then `A` is also closed under `truncateExtendKernel A hA s₀ Q`. -/
theorem isClosedSet_truncateExtendKernel {A : Set S} (hA : MeasurableSet A) (s₀ : S)
    {Q : Kernel S S} (hclosed : Q.IsClosedSet A) :
    (truncateExtendKernel A hA s₀ Q).IsClosedSet A := by
  rw [Kernel.isClosedSet_def] at hclosed ⊢
  intro x hx; rw [truncateExtendKernel_apply_of_mem hA s₀ Q hx]; exact hclosed x hx

@[simp]
theorem subtype_truncateExtendKernel {A : Set S} (hA : MeasurableSet A) (s₀ : S)
    (Q : Kernel S S) : (truncateExtendKernel A hA s₀ Q).subtype hA = Q.subtype hA := by
  ext x : 1; rw [Kernel.subtype_apply, Kernel.subtype_apply,
    truncateExtendKernel_apply_of_mem hA s₀ Q x.property]

/-- Zero-extension of a measure `ν : Measure A` on a subset `A ⊆ S` to the ambient space `S`
via subtype pushforward, assigning zero mass outside `A`. -/
def truncateZeroExtendMeasure (A : Set S) (ν : Measure A) : Measure S := ν.map Subtype.val

theorem truncateZeroExtendMeasure_def (A : Set S) (ν : Measure A) :
    truncateZeroExtendMeasure A ν = ν.map Subtype.val := by rfl

/-- Zero-extending a probability measure on `A` produces a probability measure on `S`. -/
instance isProbabilityMeasure_truncateZeroExtendMeasure (A : Set S) (ν : Measure A)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (truncateZeroExtendMeasure A ν) := by
  rw [truncateZeroExtendMeasure_def]; infer_instance

@[simp, grind =]
theorem truncateZeroExtendMeasure_apply_singleton_of_mem
    {A : Set S} (hA : MeasurableSet A) (ν : Measure A) {x : S} (hx : x ∈ A) :
    truncateZeroExtendMeasure A ν {x} = ν {⟨x, hx⟩} := by
  rw [truncateZeroExtendMeasure, (MeasurableEmbedding.subtype_coe hA).map_apply]
  congr 1; ext y; exact ⟨fun hy ↦ Subtype.ext hy, fun hy ↦ congrArg Subtype.val hy⟩

@[simp, grind =]
theorem truncateZeroExtendMeasure_apply_singleton_of_notMem [MeasurableSingletonClass S]
    (A : Set S) (ν : Measure A) {x : S} (hx : x ∉ A) : truncateZeroExtendMeasure A ν {x} = 0 := by
  rw [truncateZeroExtendMeasure,
    Measure.map_apply measurable_subtype_coe (measurableSet_singleton x)]
  have hempty : (Subtype.val : A → S) ⁻¹' {x} = ∅ := by
    ext y; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
    rintro rfl; exact hx y.property
  rw [hempty, measure_empty]

@[simp]
theorem truncateZeroExtendMeasure_compl {A : Set S} (hA : MeasurableSet A) (ν : Measure A) :
    truncateZeroExtendMeasure A ν Aᶜ = 0 := by
  rw [truncateZeroExtendMeasure, Measure.map_apply measurable_subtype_coe hA.compl]; simp

/-- When `A` is closed under `Q`, the zero-extended measure `truncateZeroExtendMeasure A ν` is
invariant under `truncateExtendKernel A hA s₀ Q` if and only if `ν` is invariant under the
restricted kernel `Q.subtype hA`. -/
theorem invariant_truncateExtendKernel_truncateZeroExtendMeasure_iff {A : Set S}
    (hA : MeasurableSet A) (s₀ : S) {Q : Kernel S S} (hclosed : Q.IsClosedSet A) (ν : Measure A) :
    (truncateExtendKernel A hA s₀ Q).Invariant (truncateZeroExtendMeasure A ν) ↔
      (Q.subtype hA).Invariant ν := by
  rw [truncateZeroExtendMeasure, ← Kernel.invariant_subtype_iff (truncateExtendKernel A hA s₀ Q)
    hA (isClosedSet_truncateExtendKernel hA s₀ hclosed) ν, subtype_truncateExtendKernel]

/-- If `A` is closed under `Q` and `ν : Measure A` is invariant for the restricted chain
`Q.subtype hA`, then its zero-extension `truncateZeroExtendMeasure A ν` is invariant for
`truncateExtendKernel A hA s₀ Q`. -/
theorem invariant_truncateExtendKernel_truncateZeroExtendMeasure {A : Set S}
    (hA : MeasurableSet A) (s₀ : S) {Q : Kernel S S} (hclosed : Q.IsClosedSet A)
    {ν : Measure A} (hν : (Q.subtype hA).Invariant ν) :
    (truncateExtendKernel A hA s₀ Q).Invariant (truncateZeroExtendMeasure A ν) :=
  (invariant_truncateExtendKernel_truncateZeroExtendMeasure_iff hA s₀ hclosed ν).mpr hν

/-- Along a monotone exhaustion `⋃ n, A n = univ`, entrywise transition convergence of `Q n` to
`P_inf` transfers to `truncateExtendKernel (A n) (hA n) s₀ (Q n)`. -/
theorem tendsto_truncateExtendKernel_of_iUnion_eq_univ
    (A : ℕ → Set S) (hA : ∀ n, MeasurableSet (A n)) (hmono : Monotone A)
    (huniv : (⋃ n, A n) = Set.univ) (s₀ : S)
    (Q : ℕ → Kernel S S) (P_inf : Kernel S S)
    (h1 : ∀ x y : S, Tendsto (fun n ↦ (Q n x).real {y}) atTop (𝓝 ((P_inf x).real {y})))
    (x y : S) :
    Tendsto (fun n ↦ (truncateExtendKernel (A n) (hA n) s₀ (Q n) x).real {y})
      atTop (𝓝 ((P_inf x).real {y})) := by
  obtain ⟨N, hN⟩ := Set.mem_iUnion.mp (huniv.symm ▸ Set.mem_univ x)
  refine (h1 x y).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  rw [truncateExtendKernel_apply_of_mem (hA n) s₀ (Q n) (hmono hn hN)]

/-- Strong interchange for absorbing state-space truncations on a countable state space: if `A n`
is a monotone exhaustion of `S` (`⋃ n, A n = univ`), each `Q n` leaves `A n` closed with restricted
stationary probability law `ν n` on `A n`, `Q n` converges entrywise to an ergodic Markov kernel
`P_inf` with stationary law `π_inf`, and the zero-extended stationary laws
`truncateZeroExtendMeasure (A n) (ν n)` converge pointwise to `π_inf`, then the extended truncated
chains satisfy uniform-in-`m` `ℓ¹` strong interchange. -/
theorem tendsto_iSup_tsum_abs_pow_sub_truncateExtendKernel [Countable S]
    [MeasurableSingletonClass S] (A : ℕ → Set S) (hA : ∀ n, MeasurableSet (A n))
    (hmono : Monotone A) (huniv : (⋃ n, A n) = Set.univ) (s₀ : S)
    (Q : ℕ → Kernel S S) [∀ n, IsMarkovKernel (Q n)] (hclosed : ∀ n, (Q n).IsClosedSet (A n))
    {ν : ∀ n, Measure (A n)} [∀ n, IsProbabilityMeasure (ν n)]
    (hν : ∀ n, ((Q n).subtype (hA n)).Invariant (ν n))
    (P_inf : Kernel S S) [IsMarkovKernel P_inf]
    {π_inf : Measure S} [IsProbabilityMeasure π_inf] (hπ_inf : P_inf.Invariant π_inf)
    (h1 : ∀ x y : S, Tendsto (fun n ↦ (Q n x).real {y}) atTop (𝓝 ((P_inf x).real {y})))
    (h2 : ∀ x y : S, Tendsto (fun m ↦ ((P_inf ^ m) x).real {y}) atTop (𝓝 (π_inf.real {y})))
    (h3 : ∀ y : S, Tendsto (fun n ↦ (truncateZeroExtendMeasure (A n) (ν n)).real {y})
      atTop (𝓝 (π_inf.real {y}))) (x : S) :
    Tendsto (fun n ↦ ⨆ m : ℕ, ∑' y : S,
        |((truncateExtendKernel (A n) (hA n) s₀ (Q n) ^ m) x).real {y} -
          ((P_inf ^ m) x).real {y}|) atTop (𝓝 0) :=
  tendsto_iSup_tsum_abs_pow_sub_of_pointwise
    (fun n ↦ truncateExtendKernel (A n) (hA n) s₀ (Q n)) P_inf
    (fun n ↦ invariant_truncateExtendKernel_truncateZeroExtendMeasure (hA n) s₀ (hclosed n) (hν n))
    hπ_inf (tendsto_truncateExtendKernel_of_iUnion_eq_univ A hA hmono huniv s₀ Q P_inf h1)
    h2 h3 x

end TruncationExtension

/-! ### 3. Weighted Countable Strong Interchange, Tightness Counterexample, and Finite Support -/

section WeightedInterchange

variable {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]

private lemma pi_singleton_pos_eventually_of_irreducible_and_tendsto
    (P_inf : Kernel S S) [P_inf.IsIrreducible Measure.count]
    {π : ℕ → Measure S}
    {π_inf : Measure S} [IsProbabilityMeasure π_inf] (hπ_inf : P_inf.Invariant π_inf)
    (h3 : ∀ y : S, Tendsto (fun n ↦ (π n).real {y}) atTop (𝓝 (π_inf.real {y}))) (x : S) :
    ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ (∀ n ≥ N, δ ≤ (π n).real {x}) ∧ δ ≤ π_inf.real {x} := by
  have hpi_pos : 0 < π_inf.real {x} := by
    refine ENNReal.toReal_pos (?_ : π_inf {x} ≠ 0) (measure_ne_top π_inf {x})
    intro h0
    have h_all_zero : ∀ y : S, π_inf {y} = 0 := fun y ↦ by
      obtain ⟨k, hk⟩ := Kernel.exists_pos_pow_apply_singleton (κ := P_inf) y x
      have hbal := (Kernel.invariant_iff_singleton.mp (hπ_inf.pow k)) x
      have hle_sum : π_inf {y} * (P_inf ^ k) y {x} ≤ π_inf {x} :=
        hbal ▸ le_tsum (fun z ↦ π_inf {z} * (P_inf ^ k) z {x}) y
      rw [h0, nonpos_iff_eq_zero, mul_eq_zero] at hle_sum
      exact hle_sum.resolve_right hk.ne'
    have huniv0 : π_inf Set.univ = 0 := by
      rw [← Measure.tsum_indicator_apply_singleton π_inf Set.univ MeasurableSet.univ]
      simp [h_all_zero]
    exact zero_ne_one (huniv0.symm.trans measure_univ)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (h3 x)) (π_inf.real {x} / 2) (half_pos hpi_pos)
  refine ⟨N, π_inf.real {x} / 2, half_pos hpi_pos, fun n hn ↦ ?_, by linarith⟩
  have hdist := hN n hn; rw [Real.dist_eq, abs_lt] at hdist; linarith

private lemma pow_measureReal_singleton_le_div_of_invariant
    (Q : Kernel S S) {μ : Measure S} [IsProbabilityMeasure μ]
    (hμ : Q.Invariant μ) {x : S} {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ μ.real {x})
    (m : ℕ) (y : S) : ((Q ^ m) x).real {y} ≤ μ.real {y} / δ := by
  have hbal := (Kernel.invariant_iff_singleton.mp (hμ.pow m)) y
  have hle_enn : μ {x} * ((Q ^ m) x) {y} ≤ μ {y} :=
    hbal ▸ le_tsum (fun z ↦ μ {z} * ((Q ^ m) z) {y}) x
  have hle_real : μ.real {x} * ((Q ^ m) x).real {y} ≤ μ.real {y} := by
    simpa only [ENNReal.toReal_mul, Measure.real] using
      ENNReal.toReal_mono (measure_ne_top μ {y}) hle_enn
  rw [le_div_iff₀' hδ_pos]
  exact (mul_le_mul_of_nonneg_right hδ_le measureReal_nonneg).trans hle_real

/-- Weighted strong interchange on a countable state space: if `P n` and an irreducible Markov
kernel `P_inf` satisfy entrywise transition convergence, pointwise `P_inf`-ergodicity, and
pointwise stationary convergence `(π n).real {y} → π_inf.real {y}`, and a nonnegative weight
`w : S → ℝ` satisfies `∑' y, w y * (π n).real {y} → ∑' y, w y * π_inf.real {y}` with summable
expectations, then
`⨆ m : ℕ, ∑' y : S, w y * |((P n ^ m) x).real {y} - ((P_inf ^ m) x).real {y}| → 0`
as `n → ∞` for every `x : S`. -/
theorem tendsto_iSup_tsum_weighted_abs_pow_sub
    (P : ℕ → Kernel S S) [∀ n, IsMarkovKernel (P n)]
    (P_inf : Kernel S S) [IsMarkovKernel P_inf] [P_inf.IsIrreducible Measure.count]
    {π : ℕ → Measure S} [∀ n, IsProbabilityMeasure (π n)] (hπ : ∀ n, (P n).Invariant (π n))
    {π_inf : Measure S} [IsProbabilityMeasure π_inf] (hπ_inf : P_inf.Invariant π_inf)
    (h1 : ∀ x y : S, Tendsto (fun n ↦ (P n x).real {y}) atTop (𝓝 ((P_inf x).real {y})))
    (h2 : ∀ x y : S, Tendsto (fun m ↦ ((P_inf ^ m) x).real {y}) atTop (𝓝 (π_inf.real {y})))
    (h3 : ∀ y : S, Tendsto (fun n ↦ (π n).real {y}) atTop (𝓝 (π_inf.real {y})))
    {w : S → ℝ} (hw_nn : ∀ y : S, 0 ≤ w y)
    (hw_sum : ∀ n, Summable (fun y : S ↦ w y * (π n).real {y}))
    (hw_sum_inf : Summable (fun y : S ↦ w y * π_inf.real {y}))
    (hw_conv : Tendsto (fun n ↦ ∑' y : S, w y * (π n).real {y})
      atTop (𝓝 (∑' y : S, w y * π_inf.real {y}))) (x : S) :
    Tendsto (fun n ↦ ⨆ m : ℕ, ∑' y : S,
        w y * |((P n ^ m) x).real {y} - ((P_inf ^ m) x).real {y}|) atTop (𝓝 0) := by
  classical
  obtain ⟨N₀, δ, hδ_pos, hδ_n, hδ_inf⟩ :=
    pi_singleton_pos_eventually_of_irreducible_and_tendsto P_inf hπ_inf h3 x
  have hmaj_n : ∀ n ≥ N₀, ∀ (m : ℕ) (y : S), ((P n ^ m) x).real {y} ≤ (π n).real {y} / δ :=
    fun n hn ↦ pow_measureReal_singleton_le_div_of_invariant (P n) (hπ n) hδ_pos (hδ_n n hn)
  have hmaj_inf : ∀ (m : ℕ) (y : S), ((P_inf ^ m) x).real {y} ≤ π_inf.real {y} / δ :=
    pow_measureReal_singleton_le_div_of_invariant P_inf hπ_inf hδ_pos hδ_inf
  have hw_L1 := tendsto_tsum_abs_sub_of_tendsto_tsum
    (fun n y ↦ mul_nonneg (hw_nn y) measureReal_nonneg)
    (fun y ↦ mul_nonneg (hw_nn y) measureReal_nonneg)
    hw_sum hw_sum_inf (fun y ↦ (h3 y).const_mul (w y)) hw_conv
  have hunif_l1 := tendsto_iSup_tsum_abs_pow_sub_of_pointwise P P_inf hπ hπ_inf h1 h2 h3 x
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨F₀, hF₀⟩ := (tendsto_tsum_compl_atTop_zero fun y : S ↦ w y * π_inf.real {y}).eventually
    (Metric.ball_mem_nhds 0 (mul_pos (by norm_num : (0 : ℝ) < 1 / 6) (mul_pos hδ_pos hε))) |>.exists
  have htail_inf : ∑' y : {y : S // y ∉ F₀}, w y.1 * π_inf.real {y.1} < (1 / 6) * (δ * ε) := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_nonneg (tsum_nonneg fun y : {y : S // y ∉ F₀} ↦
        mul_nonneg (hw_nn y.1) measureReal_nonneg)] using hF₀
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hw_L1) ((1 / 6) * (δ * ε))
    (mul_pos (by norm_num : (0 : ℝ) < 1 / 6) (mul_pos hδ_pos hε))
  let W_F : ℝ := ∑ y ∈ F₀, w y
  have hWF_nn : 0 ≤ W_F := Finset.sum_nonneg fun y _ ↦ hw_nn y
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hunif_l1) (ε / (3 * (W_F + 1)))
    (div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 3) (by linarith)))
  refine ⟨max N₀ (max N₁ N₂), fun n hn ↦ ?_⟩
  have hn0 : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn2 : N₂ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hw_L1_n : ∑' y : S, |w y * (π n).real {y} - w y * π_inf.real {y}| < (1 / 6) * (δ * ε) := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun y : S ↦
      abs_nonneg (w y * (π n).real {y} - w y * π_inf.real {y}))] using hN₁ n hn1
  have hunif_n : (⨆ m : ℕ, ∑' y : S, |((P n ^ m) x).real {y} - ((P_inf ^ m) x).real {y}|) <
      ε / (3 * (W_F + 1)) := by
    have hnn := le_ciSup_of_le (bddAbove_tsum_abs_pow_sub (P n) P_inf x) 0
      (tsum_nonneg fun _ ↦ abs_nonneg _)
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnn] using hN₂ n hn2
  have hpt_dom : ∀ m (y : S),
      w y * |((P n ^ m) x).real {y} - ((P_inf ^ m) x).real {y}| ≤
        (w y * (π n).real {y} + w y * π_inf.real {y}) / δ := fun m y ↦ by
    have habs : |((P n ^ m) x).real {y} - ((P_inf ^ m) x).real {y}| ≤
        (π n).real {y} / δ + π_inf.real {y} / δ :=
      (abs_sub _ _).trans <| by
        rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg]
        exact add_le_add (hmaj_n n hn0 m y) (hmaj_inf m y)
    calc w y * |((P n ^ m) x).real {y} - ((P_inf ^ m) x).real {y}|
        ≤ w y * ((π n).real {y} / δ + π_inf.real {y} / δ) :=
          mul_le_mul_of_nonneg_left habs (hw_nn y)
      _ = (w y * (π n).real {y} + w y * π_inf.real {y}) / δ := by ring
  have hsum_m : ∀ m : ℕ,
      Summable (fun y : S ↦ w y * |((P n ^ m) x).real {y} - ((P_inf ^ m) x).real {y}|) :=
    fun m ↦ (((hw_sum n).add hw_sum_inf).div_const δ).of_nonneg_of_le
      (fun y ↦ mul_nonneg (hw_nn y) (abs_nonneg _)) (hpt_dom m)
  have htail_n : ∑' y : {y : S // y ∉ F₀}, w y.1 * (π n).real {y.1} ≤ (1 / 3) * (δ * ε) := by
    have hdiff_sub : Summable (fun y : S ↦ |w y * (π n).real {y} - w y * π_inf.real {y}|) :=
      ((hw_sum n).sub hw_sum_inf).abs
    have hsub_le := (hdiff_sub.comp_injective (i := (Subtype.val : {y : S // y ∉ F₀} → S))
      Subtype.val_injective).tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
      (fun _ _ ↦ abs_nonneg _) (fun _ ↦ le_rfl) hdiff_sub
    have hs_n_sub : Summable (fun y : {y : S // y ∉ F₀} ↦ w y.1 * (π n).real {y.1}) :=
      (hw_sum n).comp_injective Subtype.val_injective
    have hs_inf_sub : Summable (fun y : {y : S // y ∉ F₀} ↦ w y.1 * π_inf.real {y.1}) :=
      hw_sum_inf.comp_injective Subtype.val_injective
    have hs_diff_sub : Summable (fun y : {y : S // y ∉ F₀} ↦
        |w y.1 * (π n).real {y.1} - w y.1 * π_inf.real {y.1}|) :=
      hdiff_sub.comp_injective Subtype.val_injective
    have htri_pt : ∀ y : {y : S // y ∉ F₀}, w y.1 * (π n).real {y.1} ≤
        w y.1 * π_inf.real {y.1} + |w y.1 * (π n).real {y.1} - w y.1 * π_inf.real {y.1}| :=
      fun y ↦ by linarith [le_abs_self (w y.1 * (π n).real {y.1} - w y.1 * π_inf.real {y.1})]
    have h_add := hs_n_sub.tsum_le_tsum htri_pt (hs_inf_sub.add hs_diff_sub)
    rw [hs_inf_sub.tsum_add hs_diff_sub] at h_add; linarith
  have hbound_m : ∀ m : ℕ,
      (∑' y : S, w y * |((P n ^ m) x).real {y} - ((P_inf ^ m) x).real {y}|) ≤
        5 * ε / 6 := fun m ↦ by
    rw [← (hsum_m m).sum_add_tsum_compl (s := F₀)]
    have hfin_part : (∑ y ∈ F₀, w y * |((P n ^ m) x).real {y} - ((P_inf ^ m) x).real {y}|) ≤
        ε / 3 := by
      have hl1_m := (le_ciSup (bddAbove_tsum_abs_pow_sub (P n) P_inf x) m).trans hunif_n.le
      have hterm_le : ∀ y ∈ F₀, |((P n ^ m) x).real {y} - ((P_inf ^ m) x).real {y}| ≤
          ε / (3 * (W_F + 1)) := fun y _ ↦
        ((summable_abs_measureReal_singleton_sub (μ := (P n ^ m) x)
          (ν := (P_inf ^ m) x)).le_tsum y (fun _ _ ↦ abs_nonneg _)).trans hl1_m
      calc ∑ y ∈ F₀, w y * |((P n ^ m) x).real {y} - ((P_inf ^ m) x).real {y}|
          ≤ ∑ y ∈ F₀, w y * (ε / (3 * (W_F + 1))) :=
            Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left (hterm_le y hy) (hw_nn y)
        _ = W_F * (ε / (3 * (W_F + 1))) := by rw [← Finset.sum_mul]
        _ ≤ (W_F + 1) * (ε / (3 * (W_F + 1))) := mul_le_mul_of_nonneg_right (by linarith)
            (div_nonneg hε.le (mul_nonneg (by norm_num) (by linarith)))
        _ = ε / 3 := by
            have hpos : W_F + 1 ≠ 0 := by linarith
            field_simp [hpos]
    have htail_part : (∑' y : ↑((↑F₀ : Set S)ᶜ),
          w y.1 * |((P n ^ m) x).real {y.1} - ((P_inf ^ m) x).real {y.1}|) ≤ (1 / 2) * ε := by
      have hpt : ∀ y : ↑((↑F₀ : Set S)ᶜ),
          w y.1 * |((P n ^ m) x).real {y.1} - ((P_inf ^ m) x).real {y.1}| ≤
            (w y.1 * (π n).real {y.1} + w y.1 * π_inf.real {y.1}) / δ := fun y ↦ hpt_dom m y.1
      have hs1 : Summable (fun y : ↑((↑F₀ : Set S)ᶜ) ↦ w y.1 * (π n).real {y.1}) :=
        (hw_sum n).comp_injective Subtype.val_injective
      have hs2 : Summable (fun y : ↑((↑F₀ : Set S)ᶜ) ↦ w y.1 * π_inf.real {y.1}) :=
        hw_sum_inf.comp_injective Subtype.val_injective
      have htsum_le := ((hsum_m m).comp_injective Subtype.val_injective).tsum_le_tsum hpt
        ((hs1.add hs2).div_const δ)
      rw [tsum_div_const, hs1.tsum_add hs2] at htsum_le
      have hdiv_le : ((∑' y : ↑((↑F₀ : Set S)ᶜ), w y.1 * (π n).real {y.1}) +
          (∑' y : ↑((↑F₀ : Set S)ᶜ), w y.1 * π_inf.real {y.1})) / δ ≤ (1 / 2) * ε := by
        rw [div_le_iff₀ hδ_pos]
        have hi : ∑' y : ↑((↑F₀ : Set S)ᶜ), w y.1 * π_inf.real {y.1} < (1 / 6) * (δ * ε) :=
          htail_inf
        have hn' : ∑' y : ↑((↑F₀ : Set S)ᶜ), w y.1 * (π n).real {y.1} ≤ (1 / 3) * (δ * ε) :=
          htail_n
        linarith
      exact htsum_le.trans hdiv_le
    linarith
  have hiSup_le := ciSup_le hbound_m
  have hiSup_nn : 0 ≤ ⨆ m : ℕ, ∑' y : S,
      w y * |((P n ^ m) x).real {y} - ((P_inf ^ m) x).real {y}| :=
    le_ciSup_of_le ⟨5 * ε / 6, by rintro _ ⟨m, rfl⟩; exact hbound_m m⟩ 0
      (tsum_nonneg fun _ ↦ mul_nonneg (hw_nn _) (abs_nonneg _))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hiSup_nn]; linarith

/-- Finite-support specialization of weighted countable strong interchange: when a nonnegative
weight `w : S → ℝ` vanishes outside a finite set `F : Finset S`, summability and expectation
convergence hold automatically from pointwise stationary convergence
`(π n).real {y} → π_inf.real {y}`, so weighted strong interchange holds without an extra
irreducibility or moment hypothesis. -/
theorem tendsto_iSup_tsum_weighted_abs_pow_sub_of_finite_support
    (P : ℕ → Kernel S S) [∀ n, IsMarkovKernel (P n)] (P_inf : Kernel S S) [IsMarkovKernel P_inf]
    {π : ℕ → Measure S} [∀ n, IsProbabilityMeasure (π n)] (hπ : ∀ n, (P n).Invariant (π n))
    {π_inf : Measure S} [IsProbabilityMeasure π_inf] (hπ_inf : P_inf.Invariant π_inf)
    (h1 : ∀ x y : S, Tendsto (fun n ↦ (P n x).real {y}) atTop (𝓝 ((P_inf x).real {y})))
    (h2 : ∀ x y : S, Tendsto (fun m ↦ ((P_inf ^ m) x).real {y}) atTop (𝓝 (π_inf.real {y})))
    (h3 : ∀ y : S, Tendsto (fun n ↦ (π n).real {y}) atTop (𝓝 (π_inf.real {y})))
    {w : S → ℝ} (hw_nn : ∀ y : S, 0 ≤ w y) {F : Finset S}
    (hw_supp : ∀ y : S, y ∉ F → w y = 0) (x : S) :
    Tendsto (fun n ↦ ⨆ m : ℕ, ∑' y : S,
        w y * |((P n ^ m) x).real {y} - ((P_inf ^ m) x).real {y}|) atTop (𝓝 0) := by
  let W : ℝ := ∑ y ∈ F, w y
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun y _ ↦ hw_nn y
  have hunif := tendsto_iSup_tsum_abs_pow_sub_of_pointwise P P_inf hπ hπ_inf h1 h2 h3 x
  have htsum_le : ∀ n m, (∑' y : S, w y * |((P n ^ m) x).real {y} - ((P_inf ^ m) x).real {y}|) ≤
      W * ∑' y : S, |((P n ^ m) x).real {y} - ((P_inf ^ m) x).real {y}| := fun n m ↦ by
    rw [tsum_eq_sum fun y hy ↦ by rw [hw_supp y hy, zero_mul]]
    have hl1_sum := summable_abs_measureReal_singleton_sub (μ := (P n ^ m) x) (ν := (P_inf ^ m) x)
    calc ∑ y ∈ F, w y * |((P n ^ m) x).real {y} - ((P_inf ^ m) x).real {y}|
        ≤ ∑ y ∈ F, w y * ∑' z : S, |((P n ^ m) x).real {z} - ((P_inf ^ m) x).real {z}| :=
          Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
            (hl1_sum.le_tsum y fun _ _ ↦ abs_nonneg _) (hw_nn y)
      _ = W * ∑' z : S, |((P n ^ m) x).real {z} - ((P_inf ^ m) x).real {z}| := by
          rw [← Finset.sum_mul]
  have hsup_le : ∀ n, (⨆ m : ℕ, ∑' y : S,
        w y * |((P n ^ m) x).real {y} - ((P_inf ^ m) x).real {y}|) ≤
      W * ⨆ m : ℕ, ∑' y : S, |((P n ^ m) x).real {y} - ((P_inf ^ m) x).real {y}| := fun n ↦
    ciSup_le fun m ↦ (htsum_le n m).trans
      (mul_le_mul_of_nonneg_left (le_ciSup (bddAbove_tsum_abs_pow_sub (P n) P_inf x) m) hW_nn)
  have hsup_nn : ∀ n, 0 ≤ ⨆ m : ℕ, ∑' y : S,
      w y * |((P n ^ m) x).real {y} - ((P_inf ^ m) x).real {y}| := fun n ↦
    le_ciSup_of_le ⟨W * 2, by
      rintro _ ⟨m, rfl⟩
      refine (htsum_le n m).trans (mul_le_mul_of_nonneg_left ?_ hW_nn)
      rw [← tvDist_eq_tsum_abs_singleton]; exact tvDist_le_two_of_isProbabilityMeasure _ _⟩ 0
      (tsum_nonneg fun y ↦ mul_nonneg (hw_nn y) (abs_nonneg _))
  exact squeeze_zero hsup_nn hsup_le (by simpa only [mul_zero] using hunif.const_mul W)

end WeightedInterchange

section TightnessCounterexample

private def escapeMass (n x y : ℕ) : ℝ≥0∞ :=
  if x = n + 1 then (if y = n + 1 then 1 else 0)
  else if y = 0 then ((n + 1 : ℝ≥0∞) / (n + 2))
  else if y = n + 1 then (1 / (n + 2 : ℝ≥0∞))
  else 0

private def escapeStepPMF (n x : ℕ) : PMF ℕ :=
  ⟨escapeMass n x, CompleteLattice.summable.hasSum_iff.mpr <| by
    by_cases hx : x = n + 1
    · rw [tsum_eq_single (n + 1) fun y hy ↦ by simp [escapeMass, hx, hy]]
      simp [escapeMass, hx]
    · have hne : (0 : ℕ) ≠ n + 1 := Nat.zero_ne_add_one n
      rw [tsum_eq_sum (s := ({0, n + 1} : Finset ℕ)) fun y hy ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
        simp [escapeMass, hx, hy.1, hy.2]]
      rw [Finset.sum_pair hne]
      simp only [escapeMass, hx, ↓reduceIte, hne.symm]
      rw [← ENNReal.add_div, show (n + 1 : ℝ≥0∞) + 1 = n + 2 by ring]
      exact ENNReal.div_self (by positivity) (by finiteness)⟩

/-- Sharpness counterexample on `ℕ` showing that stationary convergence
`(π n).real {y} → π_inf.real {y}` cannot be omitted in countable strong interchange: there exist
Markov kernels `P n` and `P_inf` on `ℕ` with invariant probability measures `π n` and `π_inf`
satisfying entrywise transition convergence `(P n x).real {y} → (P_inf x).real {y}` and
`((P_inf ^ m) x).real {y} → π_inf.real {y}` for all `x, y : ℕ`, while `(π n).real {0} → 0 ≠ 1`
and uniform-in-`m` `ℓ¹` strong interchange fails from state `0`. -/
theorem exists_markovKernel_pointwise_not_tendsto_tsum_abs :
    ∃ (P : ℕ → Kernel ℕ ℕ) (_ : ∀ n, IsMarkovKernel (P n))
      (P_inf : Kernel ℕ ℕ) (_ : IsMarkovKernel P_inf)
      (π : ℕ → Measure ℕ) (_ : ∀ n, IsProbabilityMeasure (π n))
      (π_inf : Measure ℕ) (_ : IsProbabilityMeasure π_inf),
      (∀ n, (P n).Invariant (π n)) ∧ P_inf.Invariant π_inf ∧
      (∀ x y : ℕ, Tendsto (fun n ↦ (P n x).real {y}) atTop (𝓝 ((P_inf x).real {y}))) ∧
      (∀ x y : ℕ, Tendsto (fun m ↦ ((P_inf ^ m) x).real {y}) atTop (𝓝 (π_inf.real {y}))) ∧
      ¬ Tendsto (fun n ↦ (π n).real {0}) atTop (𝓝 (π_inf.real {0})) ∧
      ¬ Tendsto (fun n ↦ ⨆ m : ℕ,
          ∑' y : ℕ, |((P n ^ m) 0).real {y} - ((P_inf ^ m) 0).real {y}|) atTop (𝓝 0) := by
  let P : ℕ → Kernel ℕ ℕ := fun n ↦ Kernel.ofPMF (escapeStepPMF n)
  let P_inf : Kernel ℕ ℕ := Kernel.const ℕ (Measure.dirac 0)
  let π : ℕ → Measure ℕ := fun n ↦ (PMF.pure (n + 1)).toMeasure
  let π_inf : Measure ℕ := Measure.dirac 0
  have hP_apply : ∀ n x y, P n x {y} = escapeMass n x y :=
    fun _ _ _ ↦ Kernel.ofPMF_apply_singleton ..
  have hPinf_pow : ∀ (m : ℕ) (_ : 1 ≤ m) (x y : ℕ), (P_inf ^ m) x {y} = π_inf {y} := by
    intro m hm x y
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [Kernel.pow_add_apply_singleton P_inf k 1 x y, pow_one]
    simp_rw [P_inf, Kernel.const_apply, ENNReal.tsum_mul_right]
    have h1 : ∑' z : ℕ, (P_inf ^ k) x {z} = 1 := by
      simpa [P_inf] using ((P_inf ^ k) x).tsum_indicator_apply_singleton Set.univ MeasurableSet.univ
    rw [h1, one_mul]
  refine ⟨P, inferInstance, P_inf, inferInstance, π, inferInstance, π_inf, inferInstance,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n; rw [Kernel.invariant_ofPMF_toMeasure_iff]; intro y
    rw [tsum_eq_single (n + 1) fun x hx ↦ by simp [PMF.pure_apply, hx]]
    have he : escapeStepPMF n (n + 1) y = escapeMass n (n + 1) y := rfl
    rw [he]; simp [escapeMass, PMF.pure_apply]
  · rw [Kernel.Invariant, Measure.dirac_bind P_inf.measurable, Kernel.const_apply]
  · intro x y
    by_cases hy0 : y = 0
    · subst hy0
      rw [show (P_inf x).real {0} = 1 by simp [P_inf, Measure.real]]
      have hev : ∀ᶠ n in atTop, (P n x).real {0} = 1 - 1 / ((n : ℝ) + 2) := by
        filter_upwards [Filter.eventually_ge_atTop x] with n hn
        have hxne : x ≠ n + 1 := by omega
        rw [Measure.real, hP_apply]
        simp only [escapeMass, hxne, ↓reduceIte, ENNReal.toReal_div]
        have hcast : ((n + 1 : ℝ≥0∞).toReal) / ((n + 2 : ℝ≥0∞).toReal) =
            ((n : ℝ) + 1) / ((n : ℝ) + 2) := by norm_cast
        rw [hcast]; have hpos : (n : ℝ) + 2 ≠ 0 := by positivity
        field_simp [hpos]; ring
      refine (Tendsto.congr' (EventuallyEq.symm hev)) ?_
      have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    · rw [show (P_inf x).real {y} = 0 by simp [P_inf, Measure.real, hy0]]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (max x y)] with n hn
      simp [Measure.real, hP_apply, escapeMass, show x ≠ n + 1 by omega, hy0,
        show y ≠ n + 1 by omega]
  · intro x y; refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    simp [Measure.real, hPinf_pow m hm x y]
  · have hpi_n : ∀ n, (π n).real {0} = 0 := fun n ↦ by
      simp [π, Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0),
        PMF.pure_apply]
    simp_rw [hpi_n, show π_inf.real {0} = 1 by simp [π_inf, Measure.real]]
    exact fun h ↦ by linarith [tendsto_nhds_unique h tendsto_const_nhds]
  · intro htend
    have hpow_supp : ∀ n m z, z ≠ 0 → z ≠ n + 1 → (P n ^ m) 0 {z} = 0 := by
      intro n m; induction m with
      | zero =>
        intro z hz0 _
        rw [show (P n ^ 0 : Kernel ℕ ℕ) = Kernel.id from rfl, Kernel.id_apply]; simp [hz0]
      | succ m _ =>
        intro z hz0 hzn; rw [Kernel.pow_add_apply_singleton (P n) m 1 0 z, pow_one]
        refine tsum_eq_zero_iff.mpr fun w ↦ ?_
        rw [hP_apply]; by_cases hw : w = n + 1 <;> simp [escapeMass, hw, hz0, hzn]
    have hpow_zero : ∀ n m, (P n ^ m) 0 {0} = (((n + 1 : ℝ≥0∞) / (n + 2))) ^ m := by
      intro n m; induction m with
      | zero =>
        rw [show (P n ^ 0 : Kernel ℕ ℕ) = Kernel.id from rfl, Kernel.id_apply, pow_zero]; simp
      | succ m ih =>
        rw [Kernel.pow_add_apply_singleton (P n) m 1 0 0, pow_one, tsum_eq_single 0 fun w hw ↦ ?_]
        · rw [ih, hP_apply, pow_succ]; simp [escapeMass]
        · by_cases hwn : w = n + 1
          · subst hwn; rw [hP_apply]; simp [escapeMass]
          · rw [hpow_supp n m w hw hwn, zero_mul]
    have hsup_ge : ∀ n : ℕ,
        (1 / 2 : ℝ) ≤ ⨆ m : ℕ, ∑' y : ℕ, |((P n ^ m) 0).real {y} - ((P_inf ^ m) 0).real {y}| :=
      fun n ↦ by
        let q : ℝ := ((n : ℝ) + 1) / ((n : ℝ) + 2)
        have hq_nn : 0 ≤ q := by positivity
        obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn
          ((div_lt_one (by positivity)).mpr (by linarith)))) (1 / 2) (by norm_num)
        have hqM : q ^ (M + 1) < 1 / 2 := by
          simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hq_nn _)] using
            hM (M + 1) (Nat.le_succ M)
        have hp_n_M : ((P n ^ (M + 1)) 0).real {0} = q ^ (M + 1) := by
          rw [Measure.real, hpow_zero n (M + 1), ENNReal.toReal_pow, ENNReal.toReal_div,
            show (n + 1 : ℝ≥0∞).toReal = (n : ℝ) + 1 by norm_cast,
            show (n + 2 : ℝ≥0∞).toReal = (n : ℝ) + 2 by norm_cast]
        have hp_inf_M : ((P_inf ^ (M + 1)) 0).real {0} = 1 := by
          simp [Measure.real, hPinf_pow (M + 1) (Nat.succ_pos M) 0 0, π_inf]
        have h0_diff : (1 / 2 : ℝ) ≤
            |((P n ^ (M + 1)) 0).real {0} - ((P_inf ^ (M + 1)) 0).real {0}| := by
          rw [hp_n_M, hp_inf_M, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
        have htsum_ge := (summable_abs_measureReal_singleton_sub (μ := (P n ^ (M + 1)) 0)
          (ν := (P_inf ^ (M + 1)) 0)).le_tsum 0 fun _ _ ↦ abs_nonneg _
        exact (h0_diff.trans htsum_ge).trans
          (le_ciSup (bddAbove_tsum_abs_pow_sub (P n) P_inf 0) (M + 1))
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (1 / 4) (by norm_num)
    have hlt := hN N le_rfl; have hge := hsup_ge N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)] at hlt; linarith

end TightnessCounterexample

/-! ### 4. Countably Infinite `ℕ` Catastrophic-Reset Truncation Benchmark -/

section CatastrophicResetBenchmark

/-- One-step PMF of the infinite catastrophic-reset chain on `ℕ`: from state `x`, jump to `0`
with probability `1 / 2` and to `x + 1` with probability `1 / 2`. -/
def limitResetStepPMF (x : ℕ) : PMF ℕ :=
  ⟨fun y ↦ if y = 0 then (1 / 2 : ℝ≥0∞) else if y = x + 1 then (1 / 2 : ℝ≥0∞) else 0,
    CompleteLattice.summable.hasSum_iff.mpr <| by
      have hne : (0 : ℕ) ≠ x + 1 := Nat.zero_ne_add_one x
      rw [tsum_eq_sum (s := ({0, x + 1} : Finset ℕ)) fun y hy ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
        simp [hy.1, hy.2]]
      rw [Finset.sum_pair hne]
      simp only [↓reduceIte, hne.symm]
      exact ENNReal.add_halves 1⟩

theorem limitResetStepPMF_def (x y : ℕ) :
    limitResetStepPMF x y =
      if y = 0 then (1 / 2 : ℝ≥0∞) else if y = x + 1 then (1 / 2 : ℝ≥0∞) else 0 := by rfl

@[simp, grind =]
theorem limitResetStepPMF_zero (x : ℕ) : limitResetStepPMF x 0 = 1 / 2 := by rfl

@[simp, grind =]
theorem limitResetStepPMF_succ (x y : ℕ) :
    limitResetStepPMF x (y + 1) = if y = x then 1 / 2 else 0 := by
  rw [limitResetStepPMF_def]; simp

/-- One-step PMF of the `n`-truncated catastrophic-reset chain on `ℕ`: states `x < n` evolve via
`limitResetStepPMF x`, while states `x ≥ n` reset deterministically to `0`. -/
def resetStepPMF (n x : ℕ) : PMF ℕ := if x < n then limitResetStepPMF x else PMF.pure 0

theorem resetStepPMF_def (n x : ℕ) :
    resetStepPMF n x = if x < n then limitResetStepPMF x else PMF.pure 0 := by rfl

@[simp, grind =]
theorem resetStepPMF_of_lt {n x : ℕ} (hx : x < n) : resetStepPMF n x = limitResetStepPMF x := by
  rw [resetStepPMF_def]; simp [hx]

@[simp, grind =]
theorem resetStepPMF_of_not_lt {n x : ℕ} (hx : ¬ x < n) : resetStepPMF n x = PMF.pure 0 := by
  rw [resetStepPMF_def]; simp [hx]

/-- Transition kernel of the `n`-truncated catastrophic-reset Markov chain on `ℕ`. -/
def resetKernel (n : ℕ) : Kernel ℕ ℕ := Kernel.ofPMF (resetStepPMF n)

theorem resetKernel_def (n : ℕ) : resetKernel n = Kernel.ofPMF (resetStepPMF n) := by rfl

/-- Transition kernel of the countably infinite catastrophic-reset Markov chain on `ℕ`. -/
def limitResetKernel : Kernel ℕ ℕ := Kernel.ofPMF limitResetStepPMF

theorem limitResetKernel_def : limitResetKernel = Kernel.ofPMF limitResetStepPMF := by rfl

/-- Each truncated catastrophic-reset kernel `resetKernel n` is a Markov kernel. -/
instance isMarkovKernel_resetKernel (n : ℕ) : IsMarkovKernel (resetKernel n) := by
  rw [resetKernel_def]; infer_instance

/-- The limiting catastrophic-reset kernel `limitResetKernel` is a Markov kernel. -/
instance isMarkovKernel_limitResetKernel : IsMarkovKernel limitResetKernel := by
  rw [limitResetKernel_def]; infer_instance

@[simp, grind =]
theorem resetKernel_apply_singleton (n x y : ℕ) : resetKernel n x {y} = resetStepPMF n x y := by
  rw [resetKernel_def, Kernel.ofPMF_apply_singleton]

@[simp, grind =]
theorem limitResetKernel_apply_singleton (x y : ℕ) :
    limitResetKernel x {y} = limitResetStepPMF x y := by
  rw [limitResetKernel_def, Kernel.ofPMF_apply_singleton]

private lemma sum_geometric_half_succ (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (1 / 2 : ℝ≥0∞) ^ (k + 1)) = 1 - (1 / 2 : ℝ≥0∞) ^ (n + 1) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_one, pow_one]
    exact (ENNReal.sub_eq_of_eq_add (by finiteness) (ENNReal.add_halves 1).symm).symm
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hpow : (1 / 2 : ℝ≥0∞) ^ (n + 1) =
        (1 / 2 : ℝ≥0∞) ^ (n + 2) + (1 / 2 : ℝ≥0∞) ^ (n + 2) := by
      calc (1 / 2 : ℝ≥0∞) ^ (n + 1)
          = (1 / 2 : ℝ≥0∞) ^ (n + 1) * (1 / 2 + 1 / 2) := by rw [ENNReal.add_halves, mul_one]
        _ = (1 / 2 : ℝ≥0∞) ^ (n + 2) + (1 / 2 : ℝ≥0∞) ^ (n + 2) := by rw [mul_add, ← pow_succ]
    have hle : (1 / 2 : ℝ≥0∞) ^ (n + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    exact (ENNReal.sub_eq_of_eq_add (by finiteness) <| by
      calc 1 = (1 - (1 / 2 : ℝ≥0∞) ^ (n + 1)) + (1 / 2 : ℝ≥0∞) ^ (n + 1) :=
            (tsub_add_cancel_of_le hle).symm
        _ = (1 - (1 / 2 : ℝ≥0∞) ^ (n + 1)) + (1 / 2 : ℝ≥0∞) ^ (n + 2) +
              (1 / 2 : ℝ≥0∞) ^ (n + 2) := by rw [hpow, add_assoc]).symm

private lemma one_sub_half_pow_pos (n : ℕ) : 0 < (1 : ℝ≥0∞) - (1 / 2 : ℝ≥0∞) ^ (n + 1) := by
  rw [← sum_geometric_half_succ]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (f := fun k : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ (k + 1)) (fun _ _ ↦ by positivity)
    (Finset.mem_range.mpr (Nat.succ_pos n)))
  simp

private lemma one_sub_half_pow_ne_top (n : ℕ) : (1 : ℝ≥0∞) - (1 / 2 : ℝ≥0∞) ^ (n + 1) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self

/-- Stationary truncated geometric PMF on `{0, …, n}` for `resetKernel n`, assigning mass
`((1 / 2) ^ (y + 1)) / (1 - (1 / 2) ^ (n + 1))` to `y ≤ n` and `0` to `y > n`. -/
def truncGeomPMF (n : ℕ) : PMF ℕ :=
  ⟨fun y ↦ if y ≤ n then ((1 / 2 : ℝ≥0∞) ^ (y + 1)) / (1 - (1 / 2 : ℝ≥0∞) ^ (n + 1)) else 0,
    CompleteLattice.summable.hasSum_iff.mpr <| by
      rw [tsum_eq_sum (s := Finset.range (n + 1)) fun y hy ↦ by
        simp [show ¬ y ≤ n from fun hle ↦ hy (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))]]
      have hcongr : (∑ y ∈ Finset.range (n + 1),
          if y ≤ n then ((1 / 2 : ℝ≥0∞) ^ (y + 1)) / (1 - (1 / 2 : ℝ≥0∞) ^ (n + 1)) else 0) =
          ∑ y ∈ Finset.range (n + 1),
            ((1 / 2 : ℝ≥0∞) ^ (y + 1)) * (1 - (1 / 2 : ℝ≥0∞) ^ (n + 1))⁻¹ :=
        Finset.sum_congr rfl fun y hy ↦ by
          simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hy), div_eq_mul_inv]
      rw [hcongr, ← Finset.sum_mul, sum_geometric_half_succ]
      exact ENNReal.mul_inv_cancel (one_sub_half_pow_pos n).ne' (one_sub_half_pow_ne_top n)⟩

theorem truncGeomPMF_def (n y : ℕ) : truncGeomPMF n y =
    if y ≤ n then ((1 / 2 : ℝ≥0∞) ^ (y + 1)) / (1 - (1 / 2 : ℝ≥0∞) ^ (n + 1)) else 0 := by rfl

@[simp, grind =]
theorem truncGeomPMF_apply_of_le {n y : ℕ} (hy : y ≤ n) :
    truncGeomPMF n y = ((1 / 2 : ℝ≥0∞) ^ (y + 1)) / (1 - (1 / 2 : ℝ≥0∞) ^ (n + 1)) := by
  rw [truncGeomPMF_def]; simp [hy]

@[simp, grind =]
theorem truncGeomPMF_apply_of_gt {n y : ℕ} (hy : n < y) : truncGeomPMF n y = 0 := by
  rw [truncGeomPMF_def]; simp [not_le.mpr hy]

/-- Stationary geometric PMF `y ↦ (1 / 2) ^ (y + 1)` on `ℕ` for `limitResetKernel`. -/
def limitGeomPMF : PMF ℕ :=
  ⟨fun y ↦ (1 / 2 : ℝ≥0∞) ^ (y + 1), CompleteLattice.summable.hasSum_iff.mpr <| by
    simp_rw [pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
      ENNReal.sub_eq_of_eq_add (by finiteness) (ENNReal.add_halves 1).symm]
    exact ENNReal.mul_inv_cancel (by norm_num) (by finiteness)⟩

theorem limitGeomPMF_def : (limitGeomPMF : ℕ → ℝ≥0∞) = fun y ↦ (1 / 2 : ℝ≥0∞) ^ (y + 1) := by rfl

@[simp, grind =]
theorem limitGeomPMF_apply (y : ℕ) : limitGeomPMF y = (1 / 2 : ℝ≥0∞) ^ (y + 1) := by rfl

/-- The truncated geometric law `(truncGeomPMF n).toMeasure` is invariant under `resetKernel n`. -/
theorem invariant_resetKernel_truncGeom (n : ℕ) :
    (resetKernel n).Invariant (truncGeomPMF n).toMeasure := by
  rw [resetKernel_def, Kernel.invariant_ofPMF_toMeasure_iff]; intro y
  let Z : ℝ≥0∞ := 1 - (1 / 2 : ℝ≥0∞) ^ (n + 1)
  have hZ0 : Z ≠ 0 := (one_sub_half_pow_pos n).ne'
  have hZtop : Z ≠ ∞ := one_sub_half_pow_ne_top n
  rcases y with _ | y
  · have hsum_eq : (∑' x : ℕ, truncGeomPMF n x * resetStepPMF n x 0) =
        (∑ x ∈ Finset.range n, truncGeomPMF n x * (1 / 2)) + truncGeomPMF n n := by
      rw [tsum_eq_sum (s := Finset.range (n + 1)) fun x hx ↦ by
        rw [truncGeomPMF_apply_of_gt (by simp only [Finset.mem_range, not_lt] at hx; omega),
          zero_mul]]
      rw [Finset.sum_range_succ, resetStepPMF_of_not_lt (lt_irrefl n)]
      simp only [PMF.pure_apply, ↓reduceIte, mul_one]; congr 1
      exact Finset.sum_congr rfl fun x hx ↦ by
        rw [resetStepPMF_of_lt (Finset.mem_range.mp hx), limitResetStepPMF_zero]
    rw [hsum_eq, show truncGeomPMF n n = truncGeomPMF n n * (1 / 2) + truncGeomPMF n n * (1 / 2) by
      rw [← mul_add, ENNReal.add_halves 1, mul_one], ← add_assoc]
    have hfull : (∑ x ∈ Finset.range n, truncGeomPMF n x * (1 / 2)) +
        truncGeomPMF n n * (1 / 2) = 1 / 2 := by
      rw [← Finset.sum_range_succ (fun x ↦ truncGeomPMF n x * (1 / 2)) n, ← Finset.sum_mul,
        show (∑ x ∈ Finset.range (n + 1), truncGeomPMF n x) = 1 by
          rw [← (truncGeomPMF n).tsum_coe]
          exact (tsum_eq_sum fun x hx ↦ truncGeomPMF_apply_of_gt
            (by simp only [Finset.mem_range, not_lt] at hx; omega)).symm, one_mul]
    rw [hfull, truncGeomPMF_apply_of_le (le_rfl : n ≤ n), truncGeomPMF_apply_of_le (Nat.zero_le n)]
    change (1 / 2 : ℝ≥0∞) + (((1 / 2 : ℝ≥0∞) ^ (n + 1)) / Z) * (1 / 2) = ((1 / 2 : ℝ≥0∞) ^ 1) / Z
    rw [pow_one, div_eq_mul_inv _ Z, div_eq_mul_inv _ Z]
    have hfact : (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0∞) * Z) * Z⁻¹ := by
      rw [mul_assoc, ENNReal.mul_inv_cancel hZ0 hZtop, mul_one]
    rw [show ((1 / 2 : ℝ≥0∞) ^ (n + 1) * Z⁻¹) * (1 / 2) =
      ((1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (n + 1)) * Z⁻¹ by ring]; nth_rw 1 [hfact]
    rw [← add_mul, ← mul_add,
      tsub_add_cancel_of_le (pow_le_one₀ (by positivity) (by norm_num)), mul_one]
  · by_cases hyn : y < n
    · rw [tsum_eq_single y fun x hx ↦ ?_]
      · rw [resetStepPMF_of_lt hyn, limitResetStepPMF_succ]; simp only [↓reduceIte]
        rw [truncGeomPMF_apply_of_le hyn.le, truncGeomPMF_apply_of_le (Nat.succ_le_of_lt hyn)]
        change (((1 / 2 : ℝ≥0∞) ^ (y + 1)) / Z) * (1 / 2) = ((1 / 2 : ℝ≥0∞) ^ (y + 2)) / Z
        rw [div_eq_mul_inv _ Z, div_eq_mul_inv _ Z, show y + 2 = (y + 1) + 1 from rfl, pow_succ]
        ring
      · by_cases hxn : x < n
        · rw [resetStepPMF_of_lt hxn, limitResetStepPMF_succ]; simp [hx.symm]
        · rw [resetStepPMF_of_not_lt hxn]; simp [PMF.pure_apply]
    · rw [truncGeomPMF_apply_of_gt (by omega : n < y + 1)]
      refine tsum_eq_zero_iff.mpr fun x ↦ ?_
      by_cases hxn : x < n
      · rw [resetStepPMF_of_lt hxn, limitResetStepPMF_succ]; simp [show y ≠ x by omega]
      · rw [resetStepPMF_of_not_lt hxn]; simp [PMF.pure_apply]

/-- The geometric law `limitGeomPMF.toMeasure` is invariant under `limitResetKernel`. -/
theorem invariant_limitResetKernel_limitGeom :
    limitResetKernel.Invariant limitGeomPMF.toMeasure := by
  rw [limitResetKernel_def, Kernel.invariant_ofPMF_toMeasure_iff]; intro y
  rcases y with _ | y
  · simp_rw [limitResetStepPMF_zero, ENNReal.tsum_mul_right, limitGeomPMF.tsum_coe, one_mul]
    rw [limitGeomPMF_apply, pow_one]
  · rw [tsum_eq_single y fun x hx ↦ by rw [limitResetStepPMF_succ]; simp [hx.symm],
      limitResetStepPMF_succ]; simp only [↓reduceIte, limitGeomPMF_apply]; rw [← pow_succ]

/-- Uniqueness of the stationary probability measure of `resetKernel n`: every `resetKernel n`-
invariant probability measure on `ℕ` equals `(truncGeomPMF n).toMeasure`. -/
theorem eq_truncGeom_of_invariant_resetKernel (n : ℕ) {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ : (resetKernel n).Invariant μ) : μ = (truncGeomPMF n).toMeasure := by
  have hrec : ∀ (ν : Measure ℕ), (resetKernel n).Invariant ν →
      (∀ z : ℕ, n < z → ν {z} = 0) ∧ ∀ y ≤ n, ν {y} = ν {0} * (1 / 2 : ℝ≥0∞) ^ y := by
    intro ν hν; have hbal := Kernel.invariant_iff_singleton.mp hν
    refine ⟨fun z hz ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z ≠ 0)
      rw [← hbal (y + 1)]; refine tsum_eq_zero_iff.mpr fun x ↦ ?_
      rw [resetKernel_apply_singleton]
      by_cases hxn : x < n
      · rw [resetStepPMF_of_lt hxn, limitResetStepPMF_succ]; simp [show y ≠ x by omega]
      · rw [resetStepPMF_of_not_lt hxn]; simp [PMF.pure_apply]
    · induction y with
      | zero => intro _; simp
      | succ y ih =>
        intro hy_le; have hyn : y < n := Nat.lt_of_succ_le hy_le
        rw [← hbal (y + 1), tsum_eq_single y fun x hx ↦ ?_]
        · rw [resetKernel_apply_singleton, resetStepPMF_of_lt hyn, limitResetStepPMF_succ]
          simp only [↓reduceIte]; rw [ih hyn.le, pow_succ, mul_assoc]
        · rw [resetKernel_apply_singleton]
          by_cases hxn : x < n
          · rw [resetStepPMF_of_lt hxn, limitResetStepPMF_succ]; simp [hx.symm]
          · rw [resetStepPMF_of_not_lt hxn]; simp [PMF.pure_apply]
  obtain ⟨hμ_gt, hμ_le⟩ := hrec μ hμ
  obtain ⟨hπ_gt, hπ_le⟩ := hrec (truncGeomPMF n).toMeasure (invariant_resetKernel_truncGeom n)
  let S_n : ℝ≥0∞ := ∑ y ∈ Finset.range (n + 1), (1 / 2 : ℝ≥0∞) ^ y
  have hS_pos : S_n ≠ 0 := ne_of_gt <| lt_of_lt_of_le zero_lt_one <| by
    simpa [S_n] using Finset.single_le_sum (f := fun y : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ y)
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.succ_pos n))
  have hS_top : S_n ≠ ∞ :=
    ne_of_lt (ENNReal.sum_lt_top.mpr fun _ _ ↦ (ENNReal.pow_ne_top (by finiteness)).lt_top)
  have hmass_eq : ∀ (ν : Measure ℕ) [IsProbabilityMeasure ν],
      (∀ z : ℕ, n < z → ν {z} = 0) → (∀ y ≤ n, ν {y} = ν {0} * (1 / 2 : ℝ≥0∞) ^ y) →
      ν {0} * S_n = 1 := fun ν _ hgt hle ↦ by
    have huniv : ∑' y : ℕ, ν {y} = 1 := by
      simpa using ν.tsum_indicator_apply_singleton Set.univ MeasurableSet.univ
    rw [← huniv, tsum_eq_sum (s := Finset.range (n + 1)) fun y hy ↦
      hgt y (by simp only [Finset.mem_range, not_lt] at hy; omega), Finset.mul_sum]
    exact Finset.sum_congr rfl fun y hy ↦
      (hle y (Nat.lt_succ_iff.mp (Finset.mem_range.mp hy))).symm
  have h0_eq : μ {0} = (truncGeomPMF n).toMeasure {0} :=
    (ENNReal.mul_left_inj hS_pos hS_top).mp
      ((hmass_eq μ hμ_gt hμ_le).trans (hmass_eq _ hπ_gt hπ_le).symm)
  refine Measure.ext_iff_singleton.mpr fun y ↦ ?_
  by_cases hy : y ≤ n
  · rw [hμ_le y hy, hπ_le y hy, h0_eq]
  · rw [hμ_gt y (not_le.mp hy), hπ_gt y (not_le.mp hy)]

/-- Uniqueness of the stationary probability measure of `limitResetKernel`: every
`limitResetKernel`-invariant probability measure on `ℕ` equals `limitGeomPMF.toMeasure`. -/
theorem eq_limitGeom_of_invariant_limitResetKernel {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ : limitResetKernel.Invariant μ) : μ = limitGeomPMF.toMeasure := by
  have hbal := Kernel.invariant_iff_singleton.mp hμ
  have huniv : ∑' x : ℕ, μ {x} = 1 := by
    simpa using μ.tsum_indicator_apply_singleton Set.univ MeasurableSet.univ
  have h0 : μ {0} = 1 / 2 := by
    rw [← hbal 0]; simp_rw [limitResetKernel_apply_singleton, limitResetStepPMF_zero,
      ENNReal.tsum_mul_right, huniv, one_mul]
  have h_all : ∀ y : ℕ, μ {y} = (1 / 2 : ℝ≥0∞) ^ (y + 1) := fun y ↦ by
    induction y with
    | zero => simpa using h0
    | succ y ih =>
      rw [← hbal (y + 1), tsum_eq_single y fun x hx ↦ by
        rw [limitResetKernel_apply_singleton, limitResetStepPMF_succ]; simp [hx.symm]]
      rw [limitResetKernel_apply_singleton, limitResetStepPMF_succ]
      simp only [↓reduceIte]; rw [ih, ← pow_succ]
  refine Measure.ext_iff_singleton.mpr fun y ↦ ?_
  rw [h_all y, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), limitGeomPMF_apply]

/-- The infinite catastrophic-reset kernel `limitResetKernel` is irreducible with respect to
counting measure on `ℕ`. -/
instance isIrreducible_limitResetKernel : Kernel.IsIrreducible Measure.count limitResetKernel := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]; intro x y
  refine (Kernel.reaches_of_pos (y := 0) (by simp [limitResetKernel_apply_singleton])).trans ?_
  induction y with
  | zero => exact Kernel.Reaches.refl 0
  | succ y ih =>
    exact ih.trans (Kernel.reaches_of_pos (by simp [limitResetKernel_apply_singleton]))

/-- The infinite catastrophic-reset kernel `limitResetKernel` is aperiodic on `ℕ`. -/
theorem isAperiodic_limitResetKernel : limitResetKernel.IsAperiodic := by
  rw [Kernel.isAperiodic_iff_period_eq_one (x := 0)]
  exact Kernel.period_eq_one_of_pos_apply (by simp [limitResetKernel_apply_singleton])

/-- Finite truncation subset `{x : ℕ | x ≤ n}` exhausting `ℕ`. -/
def truncSet (n : ℕ) : Set ℕ := {x : ℕ | x ≤ n}

theorem truncSet_def (n : ℕ) : truncSet n = {x : ℕ | x ≤ n} := by rfl

@[simp, grind =]
theorem mem_truncSet_iff {n x : ℕ} : x ∈ truncSet n ↔ x ≤ n := by rfl

/-- The truncation sets `truncSet n = {x : ℕ | x ≤ n}` form a monotone family exhausting `ℕ`. -/
theorem monotone_truncSet : Monotone truncSet := fun _ _ hmn _ hx ↦ le_trans hx hmn

/-- The union `⋃ n, truncSet n` equals the entire state space `ℕ`. -/
theorem iUnion_truncSet : (⋃ n : ℕ, truncSet n) = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨x, mem_truncSet_iff.mpr le_rfl⟩

/-- Each finite truncation set `truncSet n` is closed under `resetKernel n`. -/
theorem isClosedSet_resetKernel_truncSet (n : ℕ) : (resetKernel n).IsClosedSet (truncSet n) := by
  rw [Kernel.isClosedSet_def]; intro x _
  rw [← Measure.tsum_indicator_apply_singleton _ _ MeasurableSet.of_discrete]
  refine tsum_eq_zero_iff.mpr fun y ↦ ?_
  by_cases hy : y ∈ (truncSet n)ᶜ
  · rw [Set.indicator_of_mem hy]
    have hgt : n < y := not_le.mp (hy : ¬ y ≤ n)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
    rw [resetKernel_apply_singleton]
    by_cases hxn : x < n
    · rw [resetStepPMF_of_lt hxn, limitResetStepPMF_succ]; simp [show k ≠ x by omega]
    · rw [resetStepPMF_of_not_lt hxn]; simp [PMF.pure_apply]
  · exact Set.indicator_of_notMem hy _

private lemma truncGeom_compl_truncSet (n : ℕ) :
    (truncGeomPMF n).toMeasure (truncSet n)ᶜ = 0 := by
  rw [← Measure.tsum_indicator_apply_singleton _ _ MeasurableSet.of_discrete]
  refine tsum_eq_zero_iff.mpr fun y ↦ ?_
  by_cases hy : y ∈ (truncSet n)ᶜ
  · rw [Set.indicator_of_mem hy, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
      truncGeomPMF_apply_of_gt (not_le.mp (hy : ¬ y ≤ n))]
  · exact Set.indicator_of_notMem hy _

/-- Stationary probability measure of the restricted chain `(resetKernel n).subtype` on
`truncSet n = {x : ℕ | x ≤ n}`. -/
def truncGeomSubMeasure (n : ℕ) : Measure (truncSet n) :=
  ((truncGeomPMF n).toMeasure).comap Subtype.val

theorem truncGeomSubMeasure_def (n : ℕ) :
    truncGeomSubMeasure n = ((truncGeomPMF n).toMeasure).comap Subtype.val := by rfl

/-- Each restricted stationary measure `truncGeomSubMeasure n` is a probability measure on
`truncSet n`. -/
instance isProbabilityMeasure_truncGeomSubMeasure (n : ℕ) :
    IsProbabilityMeasure (truncGeomSubMeasure n) := by
  rw [truncGeomSubMeasure_def]
  exact (MeasurableEmbedding.subtype_coe MeasurableSet.of_discrete).isProbabilityMeasure_comap <| by
    simpa only [Subtype.range_coe] using
      (ae_iff.mpr (truncGeom_compl_truncSet n) : ∀ᵐ x ∂(truncGeomPMF n).toMeasure, x ∈ truncSet n)

/-- Zero-extending `truncGeomSubMeasure n` from `truncSet n` to `ℕ` recovers
`(truncGeomPMF n).toMeasure`. -/
@[simp]
theorem truncateZeroExtendMeasure_truncGeomSubMeasure (n : ℕ) :
    truncateZeroExtendMeasure (truncSet n) (truncGeomSubMeasure n) =
      (truncGeomPMF n).toMeasure := by
  rw [truncateZeroExtendMeasure_def, truncGeomSubMeasure_def,
    map_comap_subtype_coe MeasurableSet.of_discrete,
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (truncGeom_compl_truncSet n))]

/-- The restricted measure `truncGeomSubMeasure n` is invariant under the subtype-restricted chain
`(resetKernel n).subtype` on `truncSet n`. -/
theorem invariant_subtype_resetKernel_truncGeomSubMeasure (n : ℕ) :
    ((resetKernel n).subtype (MeasurableSet.of_discrete : MeasurableSet (truncSet n))).Invariant
      (truncGeomSubMeasure n) := by
  rw [truncGeomSubMeasure_def, Kernel.invariant_comap_subtype_iff (resetKernel n)
    MeasurableSet.of_discrete (isClosedSet_resetKernel_truncSet n) _ (truncGeom_compl_truncSet n)]
  exact invariant_resetKernel_truncGeom n

/-- Every `resetKernel n` coincides with its absorbing truncation extension
`truncateExtendKernel (truncSet n) _ 0 (resetKernel n)` with anchor state `0`. -/
theorem resetKernel_eq_truncateExtendKernel (n : ℕ) :
    resetKernel n =
      truncateExtendKernel (truncSet n) MeasurableSet.of_discrete 0 (resetKernel n) := by
  ext x : 1
  by_cases hx : x ∈ truncSet n
  · exact (truncateExtendKernel_apply_of_mem MeasurableSet.of_discrete 0 (resetKernel n) hx).symm
  · rw [truncateExtendKernel_apply_of_notMem MeasurableSet.of_discrete 0 (resetKernel n) hx]
    have hnot_lt : ¬ x < n := fun hlt ↦ hx (mem_truncSet_iff.mpr (le_of_lt hlt))
    refine Measure.ext_iff_singleton.mpr fun y ↦ ?_
    rw [resetKernel_apply_singleton, resetStepPMF_of_not_lt hnot_lt, PMF.pure_apply,
      Measure.dirac_apply' _ (measurableSet_singleton y)]
    by_cases hy0 : y = 0 <;> simp [hy0]

private lemma tendsto_resetKernel_singleton (x y : ℕ) :
    Tendsto (fun n ↦ (resetKernel n x).real {y}) atTop (𝓝 ((limitResetKernel x).real {y})) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (x + 1)] with n hn
  simp [Measure.real, resetKernel_apply_singleton, limitResetKernel_apply_singleton,
    resetStepPMF_of_lt (Nat.lt_of_succ_le hn)]

private lemma tendsto_pow_limitResetKernel_singleton (x y : ℕ) :
    Tendsto (fun m ↦ ((limitResetKernel ^ m) x).real {y})
      atTop (𝓝 (limitGeomPMF.toMeasure.real {y})) := by
  have htv : Tendsto (fun m ↦ tvDist ((limitResetKernel ^ m) x) limitGeomPMF.toMeasure)
      atTop (𝓝 0) := by
    simpa only [Measure.dirac_bind (Kernel.measurable _)] using
      invariant_limitResetKernel_limitGeom.tendsto_tvDist_pow_comp
        isAperiodic_limitResetKernel (Measure.dirac x)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) htv
  rw [Real.norm_eq_abs]; exact abs_measureReal_sub_le_tvDist (measurableSet_singleton y)

private lemma truncGeom_toMeasure_real_of_le {n y : ℕ} (hy : y ≤ n) :
    (truncGeomPMF n).toMeasure.real {y} =
      ((1 / 2 : ℝ) ^ (y + 1)) / (1 - (1 / 2 : ℝ) ^ (n + 1)) := by
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
    truncGeomPMF_apply_of_le hy, ENNReal.toReal_div, ENNReal.toReal_pow,
    ENNReal.toReal_sub_of_le (pow_le_one₀ (by positivity) (by norm_num)) ENNReal.one_ne_top,
    ENNReal.toReal_pow]; simp

private lemma truncGeom_toMeasure_real_of_gt {n y : ℕ} (hy : n < y) :
    (truncGeomPMF n).toMeasure.real {y} = 0 := by
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
    truncGeomPMF_apply_of_gt hy, ENNReal.toReal_zero]

private lemma limitGeom_toMeasure_real (y : ℕ) :
    limitGeomPMF.toMeasure.real {y} = (1 / 2 : ℝ) ^ (y + 1) := by
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
    limitGeomPMF_apply]; simp [ENNReal.toReal_pow]

private lemma tendsto_truncGeom_singleton (y : ℕ) :
    Tendsto (fun n ↦ (truncGeomPMF n).toMeasure.real {y})
      atTop (𝓝 (limitGeomPMF.toMeasure.real {y})) := by
  rw [limitGeom_toMeasure_real]
  have hev : ∀ᶠ n in atTop, (truncGeomPMF n).toMeasure.real {y} =
      ((1 / 2 : ℝ) ^ (y + 1)) * (1 - (1 / 2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [Filter.eventually_ge_atTop y] with n hn
    rw [truncGeom_toMeasure_real_of_le hn, div_eq_mul_inv]
  refine (Tendsto.congr' (EventuallyEq.symm hev)) ?_
  have hpow0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)
  have hden : Tendsto (fun n : ℕ ↦ (1 - (1 / 2 : ℝ) ^ (n + 1))⁻¹) atTop (𝓝 (1 - 0)⁻¹) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow0).inv₀ (by norm_num)
  simpa only [sub_zero, inv_one, mul_one] using hden.const_mul ((1 / 2 : ℝ) ^ (y + 1))

/-- Absorbing-truncation benchmark on `ℕ`: applying
`tendsto_iSup_tsum_abs_pow_sub_truncateExtendKernel` to
`(truncSet n, resetKernel n, truncGeomSubMeasure n)` yields uniform-in-`m` `ℓ¹` strong
interchange. -/
theorem tendsto_iSup_tsum_abs_pow_sub_resetKernel_via_truncateExtend (x : ℕ) :
    Tendsto (fun n ↦ ⨆ m : ℕ, ∑' y : ℕ,
        |((truncateExtendKernel (truncSet n) MeasurableSet.of_discrete 0 (resetKernel n) ^ m)
            x).real {y} - ((limitResetKernel ^ m) x).real {y}|) atTop (𝓝 0) :=
  tendsto_iSup_tsum_abs_pow_sub_truncateExtendKernel truncSet (fun _ ↦ MeasurableSet.of_discrete)
    monotone_truncSet iUnion_truncSet 0 resetKernel isClosedSet_resetKernel_truncSet
    invariant_subtype_resetKernel_truncGeomSubMeasure limitResetKernel
    invariant_limitResetKernel_limitGeom tendsto_resetKernel_singleton
    tendsto_pow_limitResetKernel_singleton
    (fun y ↦ by simp_rw [truncateZeroExtendMeasure_truncGeomSubMeasure]; exact
      tendsto_truncGeom_singleton y) x

/-- Unweighted `ℓ¹` strong interchange for the countably infinite catastrophic-reset truncation
benchmark on `ℕ`:
`⨆ m : ℕ, ∑' y : ℕ, |((resetKernel n ^ m) x).real {y} - ((limitResetKernel ^ m) x).real {y}| → 0`
as `n → ∞` for every starting state `x : ℕ`. -/
theorem tendsto_iSup_tsum_abs_pow_sub_resetKernel (x : ℕ) :
    Tendsto (fun n ↦ ⨆ m : ℕ,
        ∑' y : ℕ, |((resetKernel n ^ m) x).real {y} - ((limitResetKernel ^ m) x).real {y}|)
      atTop (𝓝 0) :=
  tendsto_iSup_tsum_abs_pow_sub_of_pointwise resetKernel limitResetKernel
    invariant_resetKernel_truncGeom invariant_limitResetKernel_limitGeom
    tendsto_resetKernel_singleton tendsto_pow_limitResetKernel_singleton
    tendsto_truncGeom_singleton x

/-- Unbounded-weight strong interchange for the countably infinite catastrophic-reset truncation
benchmark on `ℕ` with linear weight `w y = (y : ℝ) + 1` as `n → ∞` for every starting state
`x : ℕ`. -/
theorem tendsto_iSup_tsum_weighted_abs_pow_sub_resetKernel (x : ℕ) :
    Tendsto (fun n ↦ ⨆ m : ℕ, ∑' y : ℕ, ((y : ℝ) + 1) *
        |((resetKernel n ^ m) x).real {y} - ((limitResetKernel ^ m) x).real {y}|) atTop (𝓝 0) := by
  have hw_sum : ∀ n : ℕ,
      Summable (fun y : ℕ ↦ ((y : ℝ) + 1) * (truncGeomPMF n).toMeasure.real {y}) := fun n ↦
    summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun y hy ↦ by
      rw [truncGeom_toMeasure_real_of_gt (by simp only [Finset.mem_range, not_lt] at hy; omega),
        mul_zero]
  have hw_sum_inf : Summable (fun y : ℕ ↦ ((y : ℝ) + 1) * limitGeomPMF.toMeasure.real {y}) := by
    simp_rw [limitGeom_toMeasure_real]
    refine ((summable_choose_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) 1
      (by norm_num)).mul_right (1 / 2 : ℝ)).congr fun y ↦ ?_
    rw [Nat.choose_one_right, Nat.cast_add, Nat.cast_one, pow_succ, mul_assoc]
  have hw_conv : Tendsto
      (fun n ↦ ∑' y : ℕ, ((y : ℝ) + 1) * (truncGeomPMF n).toMeasure.real {y})
      atTop (𝓝 (∑' y : ℕ, ((y : ℝ) + 1) * limitGeomPMF.toMeasure.real {y})) := by
    have hrew : ∀ n : ℕ, (∑' y : ℕ, ((y : ℝ) + 1) * (truncGeomPMF n).toMeasure.real {y}) =
        (∑ y ∈ Finset.range (n + 1), ((y : ℝ) + 1) * limitGeomPMF.toMeasure.real {y}) *
          (1 - (1 / 2 : ℝ) ^ (n + 1))⁻¹ := fun n ↦ by
      rw [tsum_eq_sum (s := Finset.range (n + 1)) fun y hy ↦ by
        rw [truncGeom_toMeasure_real_of_gt (by simp only [Finset.mem_range, not_lt] at hy; omega),
          mul_zero]]
      rw [← div_eq_mul_inv, Finset.sum_div]
      exact Finset.sum_congr rfl fun y hy ↦ by
        rw [truncGeom_toMeasure_real_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)),
          limitGeom_toMeasure_real, mul_div_assoc]
    simp_rw [hrew]
    have hnum := hw_sum_inf.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have hpow0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)
    have hden : Tendsto (fun n : ℕ ↦ (1 - (1 / 2 : ℝ) ^ (n + 1))⁻¹) atTop (𝓝 (1 - 0)⁻¹) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow0).inv₀ (by norm_num)
    simpa only [sub_zero, inv_one, mul_one, Function.comp_def] using hnum.mul hden
  exact tendsto_iSup_tsum_weighted_abs_pow_sub resetKernel limitResetKernel
    invariant_resetKernel_truncGeom invariant_limitResetKernel_limitGeom
    tendsto_resetKernel_singleton tendsto_pow_limitResetKernel_singleton
    tendsto_truncGeom_singleton (fun y ↦ by positivity) hw_sum hw_sum_inf hw_conv x

end CatastrophicResetBenchmark

end Papers.arxiv_2505_03168
