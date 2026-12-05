module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Khartov, "Denseness in total
   variation and the class of rational-infinitely divisible distributions", arXiv:2510.24219,
   https://arxiv.org/abs/2510.24219. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_24219.MainTools

import PaperLib.Probability.LevyProcess.DiscreteQuasiPillar
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Denseness in Variation for Discrete Lattice and Mixed Distributions

Formalizes Khartov's positive approximation theorems in total variation for discrete lattice
distribution functions and mixtures of discrete lattice and absolutely continuous distribution
functions under standard Lean axioms:

1. `th_DiscLTV` and `co_th_DiscLTV`: `RIDdiscOn L` is dense in variation in `DFdiscOn L` for
   every nonempty subset `L` of a lattice, and `RIDdiscLat` is dense in variation in `DFdiscLat`.
2. `th_Mixdabs` and `co_th_Mixdabs`: `RIDmixDiscAbsOn L S` is dense in variation in
   `mixClass (DFdiscOn L) (DFabsOn S)` whenever `DFabsOn S` is nonempty and `L` is a nonempty
   subset of a lattice, and `RIDmixLatAbs` is dense in variation in `mixClass DFdiscLat DFabs`.

## Source correspondence

- `arXiv:2510.24219v2`, `\label{th_DiscLTV}` (`DensenessQ_Arxiv_v2.tex`): `th_DiscLTV`.
- `arXiv:2510.24219v2`, `\label{co_th_DiscLTV}` (`DensenessQ_Arxiv_v2.tex`): `co_th_DiscLTV`.
- `arXiv:2510.24219v2`, `\label{th_Mixdabs}` (`DensenessQ_Arxiv_v2.tex`): `th_Mixdabs`.
- `arXiv:2510.24219v2`, unlabelled corollary after `\label{th_Mixdabs}` (`DensenessQ_Arxiv_v2.tex`):
  `co_th_Mixdabs`.
-/

public section

namespace Papers.arxiv_2510_24219

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal MeasureTheory NNReal

/-! ### Discrete lattice decomposition, compact truncation, and `th_DiscLTV` -/

private lemma cdfSupp_diracCdf (γ : ℝ) : cdfSupp (diracCdf γ) = {γ} := by
  rw [cdfSupp_eq_support_cdfMeasure (diracCdf_mem_DF γ), cdfMeasure_diracCdf,
    Measure.support_dirac, isClosed_singleton.closure_eq]

private lemma eq_diracCdf_of_cdfSupp_subset_singleton {F : ℝ → ℝ} (hF : F ∈ DF) {γ : ℝ}
    (hsub : cdfSupp F ⊆ {γ}) : F = diracCdf γ := by
  have hcompl : cdfMeasure F {γ}ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hsub) (cdfMeasure_compl_cdfSupp hF)
  have hmeas : cdfMeasure F = Measure.dirac γ := by
    ext s hs
    by_cases hγ : γ ∈ s
    · have huniv : cdfMeasure F s + cdfMeasure F sᶜ = 1 := by
        rw [measure_add_measure_compl hs, measure_univ]
      have hsc : cdfMeasure F sᶜ = 0 :=
        measure_mono_null (compl_subset_compl.mpr (singleton_subset_iff.mpr hγ)) hcompl
      rw [Measure.dirac_apply' γ hs, indicator_of_mem hγ, Pi.one_apply]
      rwa [hsc, add_zero] at huniv
    · rw [Measure.dirac_apply' γ hs, indicator_of_notMem hγ]
      exact measure_mono_null (subset_compl_singleton_iff.mpr hγ) hcompl
  exact (cdfMeasure_eq_iff hF (diracCdf_mem_DF γ)).mp (hmeas.trans (cdfMeasure_diracCdf γ).symm)

private lemma cdfMeasure_Ioc_pos_iff_sub_pos {F : ℝ → ℝ} (hF_df : F ∈ DF) {x y : ℝ} (hxy : x ≤ y) :
    0 < F y - F x ↔ 0 < cdfMeasure F (Ioc x y) := by
  have hsdiff : Iic y \ Iic x = Ioc x y := by ext z; simp
  rw [apply_eq_cdfMeasure_real_Iic hF_df, apply_eq_cdfMeasure_real_Iic hF_df, measureReal_def,
    measureReal_def,
    ← ENNReal.toReal_sub_of_le (measure_mono (Iic_subset_Iic.mpr hxy)) (measure_ne_top _ _),
    ← measure_sdiff (Iic_subset_Iic.mpr hxy) measurableSet_Iic.nullMeasurableSet
      (measure_ne_top _ _),
    hsdiff, ENNReal.toReal_pos_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, measure_lt_top _ _⟩⟩

private lemma lattice_measure_decomp {F : ℝ → ℝ} (hF_df : F ∈ DF) {a b : ℝ} (hb : 0 < b)
    (hsub : cdfSupp F ⊆ {x : ℝ | ∃ k : ℤ, x = a + b * (k : ℝ)}) :
    let latPt : ℤ → ℝ := fun k ↦ a + b * (k : ℝ)
    let p : ℤ → ℝ := fun k ↦ (cdfMeasure F).real {latPt k}
    (∀ k : ℤ, 0 ≤ p k) ∧ Summable p ∧ (∑' k : ℤ, p k = 1) ∧
      cdfMeasure F = Measure.sum (fun k : ℤ ↦ ENNReal.ofReal (p k) • Measure.dirac (latPt k)) ∧
      ∀ k : ℤ, latPt k ∈ cdfSupp F ↔ 0 < p k := by
  intro latPt p
  have hinj : Function.Injective latPt := by
    intro j k hjk
    have hmul : b * (j : ℝ) = b * (k : ℝ) := add_left_cancel hjk
    exact Int.cast_injective (mul_left_cancel₀ hb.ne' hmul)
  have hS_eq : {x : ℝ | ∃ k : ℤ, x = a + b * (k : ℝ)} = range latPt := by
    ext x; simp [latPt, eq_comm]
  have hrange_compl : cdfMeasure F (range latPt)ᶜ = 0 :=
    hS_eq ▸ (cdfSupp_subset_lattice_iff hF_df a hb).mp hsub
  have hdecomp :
      cdfMeasure F = Measure.sum (fun k : ℤ ↦ ENNReal.ofReal (p k) • Measure.dirac (latPt k)) := by
    ext s hs
    have hdisj : Pairwise fun j k : ℤ ↦ Disjoint (s ∩ {latPt j}) (s ∩ {latPt k}) :=
      fun j k hjk ↦ Disjoint.mono inter_subset_right inter_subset_right
        (disjoint_singleton.mpr (hinj.ne hjk))
    have hunion : s ∩ range latPt = ⋃ k : ℤ, s ∩ {latPt k} := by
      ext y; simp [range, eq_comm]
    have hnull_sdiff : cdfMeasure F (s \ range latPt) = 0 :=
      measure_mono_null (fun _ hx ↦ hx.2) hrange_compl
    rw [← measure_inter_add_sdiff s (countable_range latPt).measurableSet,
      hnull_sdiff, add_zero, hunion,
      measure_iUnion hdisj fun k ↦ hs.inter (measurableSet_singleton _),
      Measure.sum_apply _ hs]
    refine tsum_congr fun k ↦ ?_
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    by_cases hk : latPt k ∈ s
    · rw [inter_eq_right.mpr (singleton_subset_iff.mpr hk), indicator_of_mem hk, Pi.one_apply,
        mul_one]
      dsimp only [p]
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    · rw [inter_singleton_eq_empty.mpr hk, measure_empty, indicator_of_notMem hk, mul_zero]
  have hp_nn : ∀ k : ℤ, 0 ≤ p k := fun _ ↦ measureReal_nonneg
  have huniv_tsum : (∑' k : ℤ, ENNReal.ofReal (p k)) = 1 := by
    have h1 := congrArg (fun μ : Measure ℝ ↦ μ univ) hdecomp
    simp only [measure_univ, Measure.sum_apply _ MeasurableSet.univ, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, mem_univ, indicator_of_mem, Pi.one_apply,
      mul_one] at h1
    exact h1.symm
  have hp_sum : Summable p := by
    have hne_top : (∑' k : ℤ, ENNReal.ofReal (p k)) ≠ ⊤ := by
      rw [huniv_tsum]; exact ENNReal.one_ne_top
    simpa [p, measureReal_def] using ENNReal.summable_toReal hne_top
  have hp_one : ∑' k : ℤ, p k = 1 := by
    have h := congrArg ENNReal.toReal huniv_tsum
    rw [ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top), ENNReal.toReal_one] at h
    simpa [ENNReal.toReal_ofReal (hp_nn _)] using h
  refine ⟨hp_nn, hp_sum, hp_one, hdecomp, fun k ↦ ?_⟩
  have hpos_iff : 0 < p k ↔ 0 < cdfMeasure F {latPt k} := by
    dsimp only [p]
    rw [measureReal_def, ENNReal.toReal_pos_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, measure_lt_top _ _⟩⟩
  rw [hpos_iff, mem_cdfSupp_iff]
  refine ⟨fun hsupp ↦ ?_, fun hpos ε hε ↦ ?_⟩
  · have hlt :=
      (cdfMeasure_Ioc_pos_iff_sub_pos hF_df (by linarith)).mp (hsupp (b / 2) (half_pos hb))
    have hsub_ioc : Ioc (latPt k - b / 2) (latPt k + b / 2) ∩ range latPt ⊆ {latPt k} := by
      rintro y ⟨hy, j, hj⟩
      dsimp only [latPt] at hy hj
      rw [← hj] at hy
      simp only [mem_Ioc] at hy
      have h1 : (-1 : ℝ) < (j : ℝ) - (k : ℝ) := by nlinarith
      have h2 : (j : ℝ) - (k : ℝ) < 1 := by nlinarith
      have hlt1 : (-1 : ℤ) < j - k := Int.cast_lt (R := ℝ).mp (by push_cast; exact h1)
      have hle1 : j - k < 1 := Int.cast_lt (R := ℝ).mp (by push_cast; exact h2)
      have hjk : j = k := by omega
      rw [← hj]; dsimp only [latPt]; simp [hjk]
    refine hlt.trans_le ?_
    have hnull_sdiff : cdfMeasure F (Ioc (latPt k - b / 2) (latPt k + b / 2) \ range latPt) = 0 :=
      measure_mono_null (fun _ hx ↦ hx.2) hrange_compl
    rw [← measure_inter_add_sdiff (Ioc (latPt k - b / 2) (latPt k + b / 2))
      (countable_range latPt).measurableSet, hnull_sdiff, add_zero]
    exact measure_mono hsub_ioc
  · have hmono : cdfMeasure F {latPt k} ≤ cdfMeasure F (Ioc (latPt k - ε) (latPt k + ε)) :=
      measure_mono (singleton_subset_iff.mpr ⟨by linarith, by linarith⟩)
    exact (cdfMeasure_Ioc_pos_iff_sub_pos hF_df (by linarith)).mpr (hpos.trans_le hmono)

private lemma exists_lattice_trunc_indices {p : ℤ → ℝ} (hp_nn : ∀ k, 0 ≤ p k)
    (hp_sum : Summable p) {k₁ k₂ : ℤ} (hk₁ : 0 < p k₁) (hk₂ : 0 < p k₂) {η : ℝ} (hη : 0 < η) :
    ∃ K₁ K₂ : ℤ, K₁ ≤ k₁ ∧ k₂ ≤ K₂ ∧ 0 < p K₁ ∧ 0 < p K₂ ∧
      (∑' k : {k : ℤ // k < K₁}, p k) < η ∧ (∑' k : {k : ℤ // K₂ < k}, p k) < η := by
  obtain ⟨s, hs_ev⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hp_sum.hasSum η hη)
  have hs := hs_ev s le_rfl
  rw [Real.dist_eq, abs_sub_lt_iff] at hs
  let M : ℤ := max (max (|k₁| + 1) (|k₂| + 1)) ((s.sup (fun k ↦ k.natAbs) : ℕ) + 1)
  have hs_sub : s ⊆ Finset.Icc (-M) M := by
    intro k hk
    have hle : (k.natAbs : ℤ) ≤ (s.sup (fun j ↦ j.natAbs) : ℕ) :=
      Int.ofNat_le.mpr (Finset.le_sup hk)
    have hM : |k| ≤ M := by
      rw [Int.abs_eq_natAbs]
      exact hle.trans ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _))
    rw [Finset.mem_Icc, ← abs_le]
    exact hM
  have hcomp_lt : (∑' k : ℤ, (s : Set ℤ)ᶜ.indicator p k) < η := by
    have hadd := hp_sum.sum_add_tsum_compl (s := s)
    rw [← tsum_subtype (s : Set ℤ)ᶜ p]
    linarith [hs.2]
  have htail_left {K : ℤ} (hK : K ≤ -M) : (∑' k : {k : ℤ // k < K}, p k) < η := by
    have hsub : {k : ℤ | k < K} ⊆ (s : Set ℤ)ᶜ := fun k hk hks ↦ by
      have hmem := (Finset.mem_Icc.mp (hs_sub hks)).1
      change k < K at hk
      omega
    change (∑' k : ↑{k : ℤ | k < K}, p k) < η
    rw [tsum_subtype {k : ℤ | k < K} p]
    exact (Summable.tsum_le_tsum
      (fun k ↦ indicator_le_indicator_of_subset hsub (fun _ ↦ hp_nn _) k)
      (hp_sum.indicator _) (hp_sum.indicator _)).trans_lt hcomp_lt
  have htail_right {K : ℤ} (hK : M ≤ K) : (∑' k : {k : ℤ // K < k}, p k) < η := by
    have hsub : {k : ℤ | K < k} ⊆ (s : Set ℤ)ᶜ := fun k hk hks ↦ by
      have hmem := (Finset.mem_Icc.mp (hs_sub hks)).2
      change K < k at hk
      omega
    change (∑' k : ↑{k : ℤ | K < k}, p k) < η
    rw [tsum_subtype {k : ℤ | K < k} p]
    exact (Summable.tsum_le_tsum
      (fun k ↦ indicator_le_indicator_of_subset hsub (fun _ ↦ hp_nn _) k)
      (hp_sum.indicator _) (hp_sum.indicator _)).trans_lt hcomp_lt
  let A₁ : Set ℤ := {k : ℤ | k ≤ k₁ ∧ 0 < p k}
  have hk₁A₁ : k₁ ∈ A₁ := ⟨le_rfl, hk₁⟩
  obtain ⟨K₁, hK₁_le, hK₁_pos, hK₁_tail⟩ :
      ∃ K₁ : ℤ, K₁ ≤ k₁ ∧ 0 < p K₁ ∧ (∑' k : {k : ℤ // k < K₁}, p k) < η := by
    by_cases hfin : A₁.Finite
    · let K₁ := hfin.toFinset.min' ⟨k₁, hfin.mem_toFinset.mpr hk₁A₁⟩
      have hK₁A₁ : K₁ ∈ A₁ := hfin.mem_toFinset.mp (Finset.min'_mem _ _)
      refine ⟨K₁, hK₁A₁.1, hK₁A₁.2, ?_⟩
      have hzero : ∀ k : {k : ℤ // k < K₁}, p k = 0 := by
        rintro ⟨k, hk⟩
        by_contra hne
        have hpos : 0 < p k := lt_of_le_of_ne (hp_nn k) (Ne.symm hne)
        have hkA₁ : k ∈ A₁ := ⟨(le_of_lt hk).trans hK₁A₁.1, hpos⟩
        have hmin : K₁ ≤ k := Finset.min'_le _ _ (hfin.mem_toFinset.mpr hkA₁)
        omega
      simp [hzero, hη]
    · have hnot_sub : ¬ A₁ ⊆ (Finset.Icc (-M) k₁ : Set ℤ) := fun hsub ↦
        hfin ((Finset.finite_toSet _).subset hsub)
      obtain ⟨K₁, hK₁A₁, hnot_mem⟩ := Set.not_subset.mp hnot_sub
      simp only [Finset.coe_Icc, mem_Icc, not_and_or, not_le] at hnot_mem
      have hK₁M : K₁ ≤ -M := by
        rcases hnot_mem with hlt | hgt
        · exact le_of_lt hlt
        · exact absurd hK₁A₁.1 (not_le.mpr hgt)
      exact ⟨K₁, hK₁A₁.1, hK₁A₁.2, htail_left hK₁M⟩
  let A₂ : Set ℤ := {k : ℤ | k₂ ≤ k ∧ 0 < p k}
  have hk₂A₂ : k₂ ∈ A₂ := ⟨le_rfl, hk₂⟩
  obtain ⟨K₂, hK₂_ge, hK₂_pos, hK₂_tail⟩ :
      ∃ K₂ : ℤ, k₂ ≤ K₂ ∧ 0 < p K₂ ∧ (∑' k : {k : ℤ // K₂ < k}, p k) < η := by
    by_cases hfin : A₂.Finite
    · let K₂ := hfin.toFinset.max' ⟨k₂, hfin.mem_toFinset.mpr hk₂A₂⟩
      have hK₂A₂ : K₂ ∈ A₂ := hfin.mem_toFinset.mp (Finset.max'_mem _ _)
      refine ⟨K₂, hK₂A₂.1, hK₂A₂.2, ?_⟩
      have hzero : ∀ k : {k : ℤ // K₂ < k}, p k = 0 := by
        rintro ⟨k, hk⟩
        by_contra hne
        have hpos : 0 < p k := lt_of_le_of_ne (hp_nn k) (Ne.symm hne)
        have hkA₂ : k ∈ A₂ := ⟨hK₂A₂.1.trans (le_of_lt hk), hpos⟩
        have hmax : k ≤ K₂ := Finset.le_max' _ _ (hfin.mem_toFinset.mpr hkA₂)
        omega
      simp [hzero, hη]
    · have hnot_sub : ¬ A₂ ⊆ (Finset.Icc k₂ M : Set ℤ) := fun hsub ↦
        hfin ((Finset.finite_toSet _).subset hsub)
      obtain ⟨K₂, hK₂A₂, hnot_mem⟩ := Set.not_subset.mp hnot_sub
      simp only [Finset.coe_Icc, mem_Icc, not_and_or, not_le] at hnot_mem
      have hK₂M : M ≤ K₂ := by
        rcases hnot_mem with hlt | hgt
        · exact absurd hK₂A₂.1 (not_le.mpr hlt)
        · exact le_of_lt hgt
      exact ⟨K₂, hK₂A₂.1, hK₂A₂.2, htail_right hK₂M⟩
  exact ⟨K₁, K₂, hK₁_le, hK₂_ge, hK₁_pos, hK₂_pos, hK₁_tail, hK₂_tail⟩

private lemma exists_discL_bounded_approx {L : Set ℝ} (_hL_ne : L.Nonempty)
    (hL_lat : IsLatticeSubset L) {F : ℝ → ℝ} (hF : F ∈ DFdiscOn L) {ε : ℝ} (hε : 0 < ε) :
    ∃ G ∈ RIDdiscOn L, Bornology.IsBounded (cdfSupp G) ∧ totalVar (G - F) < ε := by
  obtain ⟨hF_disc, hF_suppL⟩ := mem_DFdiscOn_iff.mp hF
  have hF_df : F ∈ DF := (mem_DFdisc_iff.mp hF_disc).1
  by_cases htwo : ∃ x₁ ∈ cdfSupp F, ∃ x₂ ∈ cdfSupp F, x₁ < x₂
  · obtain ⟨x₁, hx₁, x₂, hx₂, hx₁₂⟩ := htwo
    obtain ⟨a, b, hb, hL_sub⟩ := isLatticeSubset_iff.mp hL_lat
    let latPt : ℤ → ℝ := fun k ↦ a + b * (k : ℝ)
    let p : ℤ → ℝ := fun k ↦ (cdfMeasure F).real {latPt k}
    obtain ⟨hp_nn_raw, hp_sum, hp_one, hdecomp, hsupp_iff⟩ :=
      lattice_measure_decomp hF_df hb (hF_suppL.trans hL_sub)
    have hp_nn : ∀ k : ℤ, 0 ≤ p k := hp_nn_raw
    obtain ⟨k₁, hk₁_eq⟩ := hL_sub (hF_suppL hx₁)
    obtain ⟨k₂, hk₂_eq⟩ := hL_sub (hF_suppL hx₂)
    have hk₁_pos : 0 < p k₁ :=
      (hsupp_iff k₁).mp (by dsimp only [latPt]; rw [← hk₁_eq]; exact hx₁)
    have hk₂_pos : 0 < p k₂ :=
      (hsupp_iff k₂).mp (by dsimp only [latPt]; rw [← hk₂_eq]; exact hx₂)
    have hk₁₂ : k₁ < k₂ := by
      have hmul : b * (k₁ : ℝ) < b * (k₂ : ℝ) := by linarith [hk₁_eq, hk₂_eq]
      exact Int.cast_lt.mp (lt_of_mul_lt_mul_left hmul hb.le)
    let ε₀ : ℝ := min (ε / 4) (1 / 2)
    have hε₀_pos : 0 < ε₀ := lt_min (by linarith) (by norm_num)
    have hε₀_le_half : ε₀ ≤ 1 / 2 := min_le_right _ _
    have hε₀_le_quarter : 4 * ε₀ ≤ ε := by linarith [min_le_left (ε / 4) (1 / 2)]
    obtain ⟨K₁, K₂, hK₁_le, hK₂_ge, hK₁_pos_raw, hK₂_pos_raw, hK₁_tail, hK₂_tail⟩ :=
      exists_lattice_trunc_indices hp_nn hp_sum hk₁_pos hk₂_pos (half_pos hε₀_pos)
    have hK₁_pos : 0 < p K₁ := hK₁_pos_raw
    have hK₂_pos : 0 < p K₂ := hK₂_pos_raw
    have hK₁₂ : K₁ < K₂ := lt_of_le_of_lt hK₁_le (lt_of_lt_of_le hk₁₂ hK₂_ge)
    let q₁ : ℝ := ∑' k : {k : ℤ // k < K₁}, p k
    let q₂ : ℝ := ∑' k : {k : ℤ // K₂ < k}, p k
    have hq₁_nn : 0 ≤ q₁ := tsum_nonneg fun k ↦ hp_nn k
    have hq₂_nn : 0 ≤ q₂ := tsum_nonneg fun k ↦ hp_nn k
    let pTil : ℤ → ℝ := fun k ↦
      if k < K₁ then 0
      else if k = K₁ then p K₁ + q₁
      else if k < K₂ then p k
      else if k = K₂ then p K₂ + q₂
      else 0
    have hpTil_nn : ∀ k : ℤ, 0 ≤ pTil k := fun k ↦ by
      dsimp only [pTil]
      split_ifs <;> linarith [hp_nn k, hq₁_nn, hq₂_nn]
    have hpTil_supp : Function.support pTil ⊆ (Finset.Icc K₁ K₂ : Set ℤ) := by
      intro k hk
      simp only [Function.mem_support, ne_eq, pTil] at hk
      rw [Finset.coe_Icc, mem_Icc]
      split_ifs at hk with h1 h2 h3 h4
      all_goals try exact absurd rfl hk
      all_goals omega
    have hpTil_sum : Summable pTil :=
      summable_of_ne_finset_zero fun k hk ↦ by
        by_contra hne
        exact hk (Finset.mem_coe.mp (hpTil_supp (Function.mem_support.mpr hne)))
    have hpTil_diff : ∀ k : ℤ, |pTil k - p k| =
        if k < K₁ then p k
        else if k = K₁ then q₁
        else if k < K₂ then 0
        else if k = K₂ then q₂
        else p k := fun k ↦ by
      dsimp only [pTil]
      split_ifs with h1 h2 h3 h4
      · simp [abs_of_nonneg (hp_nn k)]
      · simp [h2, abs_of_nonneg hq₁_nn]
      · simp
      · simp [h4, abs_of_nonneg hq₂_nn]
      · simp [abs_of_nonneg (hp_nn k)]
    have hpart (g : ℤ → ℝ) (hg : Summable g) :
        (∑' k : ℤ, g k) =
          (∑' k : {k : ℤ // k < K₁}, g k) + g K₁ +
          (∑' k : {k : ℤ // K₁ < k ∧ k < K₂}, g k) + g K₂ +
          (∑' k : {k : ℤ // K₂ < k}, g k) := by
      let S₁ : Set ℤ := {k : ℤ | k < K₁}
      let S₂ : Set ℤ := {k : ℤ | k = K₁}
      let S₃ : Set ℤ := {k : ℤ | K₁ < k ∧ k < K₂}
      let S₄ : Set ℤ := {k : ℤ | k = K₂}
      let S₅ : Set ℤ := {k : ℤ | K₂ < k}
      have hdecomp_g : g = S₁.indicator g + S₂.indicator g + S₃.indicator g +
          S₄.indicator g + S₅.indicator g := by
        ext k
        simp only [Pi.add_apply, indicator_apply, S₁, S₂, S₃, S₄, S₅, Set.mem_ofPred_eq]
        split_ifs <;> first | omega | ring
      have h1 : (∑' k : ℤ, S₁.indicator g k) = ∑' k : {k : ℤ // k < K₁}, g k :=
        (tsum_subtype S₁ g).symm
      have h2 : (∑' k : ℤ, S₂.indicator g k) = g K₁ := by
        have heq : S₂.indicator g = fun k : ℤ ↦ if k = K₁ then g k else 0 := by
          ext k; simp [S₂, indicator_apply]
        rw [heq, tsum_ite_eq]
      have h3 : (∑' k : ℤ, S₃.indicator g k) = ∑' k : {k : ℤ // K₁ < k ∧ k < K₂}, g k :=
        (tsum_subtype S₃ g).symm
      have h4 : (∑' k : ℤ, S₄.indicator g k) = g K₂ := by
        have heq : S₄.indicator g = fun k : ℤ ↦ if k = K₂ then g k else 0 := by
          ext k; simp [S₄, indicator_apply]
        rw [heq, tsum_ite_eq]
      have h5 : (∑' k : ℤ, S₅.indicator g k) = ∑' k : {k : ℤ // K₂ < k}, g k :=
        (tsum_subtype S₅ g).symm
      have hs1 := hg.indicator S₁
      have hs2 := hg.indicator S₂
      have hs3 := hg.indicator S₃
      have hs4 := hg.indicator S₄
      have hs5 := hg.indicator S₅
      conv_lhs => rw [hdecomp_g]
      simp only [Pi.add_apply]
      rw [Summable.tsum_add (((hs1.add hs2).add hs3).add hs4) hs5,
        Summable.tsum_add ((hs1.add hs2).add hs3) hs4,
        Summable.tsum_add (hs1.add hs2) hs3,
        Summable.tsum_add hs1 hs2, h1, h2, h3, h4, h5]
    have hpTil_one : ∑' k : ℤ, pTil k = 1 := by
      have h1 := hpart pTil hpTil_sum
      have h2 := hpart p hp_sum
      have hl : (∑' k : {k : ℤ // k < K₁}, pTil k) = 0 := by
        have hzero : ∀ k : {k : ℤ // k < K₁}, pTil k = 0 := by
          rintro ⟨k, hk⟩; dsimp only [pTil]; exact ite_eq_left_iff.mpr fun h ↦ absurd hk h
        simp [hzero]
      have hm : (∑' k : {k : ℤ // K₁ < k ∧ k < K₂}, pTil k) =
          ∑' k : {k : ℤ // K₁ < k ∧ k < K₂}, p k := by
        refine tsum_congr fun ⟨k, hk1, hk2⟩ ↦ ?_
        dsimp only [pTil]; split_ifs <;> first | rfl | omega
      have hr : (∑' k : {k : ℤ // K₂ < k}, pTil k) = 0 := by
        have hzero : ∀ k : {k : ℤ // K₂ < k}, pTil k = 0 := by
          rintro ⟨k, hk⟩; dsimp only [pTil]; split_ifs <;> first | rfl | omega
        simp [hzero]
      have hK₁_val : pTil K₁ = p K₁ + q₁ := by dsimp only [pTil]; split_ifs <;> first | rfl | omega
      have hK₂_val : pTil K₂ = p K₂ + q₂ := by dsimp only [pTil]; split_ifs <;> first | rfl | omega
      rw [hl, hm, hr, hK₁_val, hK₂_val] at h1
      linarith [hp_one]
    have hdiff_sum : (∑' k : ℤ, |pTil k - p k|) = 2 * (q₁ + q₂) := by
      have h1 := hpart (fun k ↦ |pTil k - p k|) (hpTil_sum.sub hp_sum).abs
      have hl : (∑' k : {k : ℤ // k < K₁}, |pTil k - p k|) = q₁ := by
        have heq : ∀ k : {k : ℤ // k < K₁}, |pTil k - p k| = p k := by
          rintro ⟨k, hk⟩; dsimp only; rw [hpTil_diff]
          exact ite_eq_left_iff.mpr fun h ↦ absurd hk h
        simp [q₁, heq]
      have hm : (∑' k : {k : ℤ // K₁ < k ∧ k < K₂}, |pTil k - p k|) = 0 := by
        have hzero : ∀ k : {k : ℤ // K₁ < k ∧ k < K₂}, |pTil k - p k| = 0 := by
          rintro ⟨k, hk1, hk2⟩; dsimp only; rw [hpTil_diff]; split_ifs <;> first | rfl | omega
        simp [hzero]
      have hr : (∑' k : {k : ℤ // K₂ < k}, |pTil k - p k|) = q₂ := by
        have heq : ∀ k : {k : ℤ // K₂ < k}, |pTil k - p k| = p k := by
          rintro ⟨k, hk⟩; dsimp only; rw [hpTil_diff]; split_ifs <;> first | rfl | omega
        simp [q₂, heq]
      have hK₁_d : |pTil K₁ - p K₁| = q₁ := by rw [hpTil_diff]; split_ifs <;> first | rfl | omega
      have hK₂_d : |pTil K₂ - p K₂| = q₂ := by rw [hpTil_diff]; split_ifs <;> first | rfl | omega
      rw [hl, hm, hr, hK₁_d, hK₂_d] at h1
      linarith
    let μTil : Measure ℝ :=
      Measure.sum (fun k : ℤ ↦ ENNReal.ofReal (pTil k) • Measure.dirac (latPt k))
    have hμTil_prob : IsProbabilityMeasure μTil := ⟨by
      simp only [μTil, Measure.sum_apply _ MeasurableSet.univ, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ MeasurableSet.univ, mem_univ, indicator_of_mem, Pi.one_apply,
        mul_one, ← ENNReal.ofReal_tsum_of_nonneg hpTil_nn hpTil_sum, hpTil_one, ENNReal.ofReal_one]⟩
    let FTil : ℝ → ℝ := cdf μTil
    have hFTil_df : FTil ∈ DF := cdf_mem_DF μTil
    have hFTil_meas : cdfMeasure FTil = μTil := cdfMeasure_cdf μTil
    have hinj : Function.Injective latPt := fun j k hjk ↦
      Int.cast_injective (mul_left_cancel₀ hb.ne' (add_left_cancel hjk))
    have hFTil_tv : totalVar (FTil - F) < 2 * ε₀ := by
      rw [totalVar_sub_of_cdfMeasure_sum_dirac hFTil_df hF_df hinj hpTil_nn hp_nn hpTil_sum
        hp_sum hFTil_meas hdecomp, hdiff_sum]
      linarith
    have hFTil_supp_icc : cdfSupp FTil ⊆ Icc (latPt K₁) (latPt K₂) := by
      rw [cdfSupp_subset_iff_cdfMeasure_compl_eq_zero hFTil_df isClosed_Icc, hFTil_meas,
        Measure.sum_apply _ isClosed_Icc.measurableSet.compl, tsum_eq_zero_iff]
      intro k
      simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ isClosed_Icc.measurableSet.compl,
        indicator_apply]
      split_ifs with hk
      · have hnot_icc : k ∉ Finset.Icc K₁ K₂ := by
          rw [Finset.mem_Icc]; intro hmem
          apply hk
          refine ⟨?_, ?_⟩
          · dsimp only [latPt]; gcongr; exact Int.cast_le.mpr hmem.1
          · dsimp only [latPt]; gcongr; exact Int.cast_le.mpr hmem.2
        have hp0 : pTil k = 0 := by
          by_contra hne
          exact hnot_icc (Finset.mem_coe.mp (hpTil_supp (Function.mem_support.mpr hne)))
        simp [hp0]
      · simp
    have hb_FTil : Bornology.IsBounded (cdfSupp FTil) :=
      isCompact_Icc.isBounded.subset hFTil_supp_icc
    have hFTil_supp_lat : cdfSupp FTil ⊆ {x : ℝ | ∃ k : ℤ, x = a + b * (k : ℝ)} := by
      rw [cdfSupp_subset_iff_cdfMeasure_compl_eq_zero hFTil_df (isClosed_lattice a hb),
        hFTil_meas, Measure.sum_apply _ (isClosed_lattice a hb).measurableSet.compl,
        tsum_eq_zero_iff]
      intro k
      have hmem : latPt k ∈ {y : ℝ | ∃ j : ℤ, y = a + b * (j : ℝ)} := ⟨k, rfl⟩
      simp [Measure.dirac_apply' _ (isClosed_lattice a hb).measurableSet.compl, hmem]
    obtain ⟨_, _, _, _, hFTil_supp_iff⟩ := lattice_measure_decomp hFTil_df hb hFTil_supp_lat
    have hFTil_p (k : ℤ) : (cdfMeasure FTil).real {latPt k} = pTil k := by
      rw [hFTil_meas, measureReal_def, Measure.sum_apply _ (measurableSet_singleton _),
        tsum_eq_single k]
      · simp [ENNReal.toReal_ofReal (hpTil_nn k)]
      · intro j hj
        simp [Measure.dirac_apply' _ (measurableSet_singleton _), hinj.ne hj]
    have hFTil_suppL : cdfSupp FTil ⊆ L := by
      intro x hx
      obtain ⟨k, rfl⟩ := hFTil_supp_lat hx
      have hpTil_pos : 0 < pTil k := hFTil_p k ▸ (hFTil_supp_iff k).mp hx
      have hp_pos : 0 < p k := by
        dsimp only [pTil] at hpTil_pos
        split_ifs at hpTil_pos with h1 h2 h3 h4
        · linarith
        · rw [h2]; exact hK₁_pos
        · exact hpTil_pos
        · rw [h4]; exact hK₂_pos
        · linarith
      exact hF_suppL ((hsupp_iff k).mpr hp_pos)
    have hK₁_mem : latPt K₁ ∈ cdfSupp FTil := by
      change (fun k ↦ a + b * (k : ℝ)) K₁ ∈ cdfSupp FTil
      rw [hFTil_supp_iff]
      change 0 < (cdfMeasure FTil).real {latPt K₁}
      rw [hFTil_p]
      dsimp only [pTil]; split_ifs <;> first | omega | linarith
    have hK₂_mem : latPt K₂ ∈ cdfSupp FTil := by
      change (fun k ↦ a + b * (k : ℝ)) K₂ ∈ cdfSupp FTil
      rw [hFTil_supp_iff]
      change 0 < (cdfMeasure FTil).real {latPt K₂}
      rw [hFTil_p]
      dsimp only [pTil]; split_ifs <;> first | omega | linarith
    have hinf_eq : sInf (cdfSupp FTil) = latPt K₁ :=
      le_antisymm (csInf_le hb_FTil.bddBelow hK₁_mem)
        (le_csInf (cdfSupp_nonempty hFTil_df) fun x hx ↦ (hFTil_supp_icc hx).1)
    have hsup_eq : sSup (cdfSupp FTil) = latPt K₂ :=
      le_antisymm (csSup_le (cdfSupp_nonempty hFTil_df) fun x hx ↦ (hFTil_supp_icc hx).2)
        (le_csSup hb_FTil.bddAbove hK₂_mem)
    let γ : ℝ := latPt K₁
    have hγ_ne_cext : γ ≠ cext FTil := by
      rw [cext_def, hinf_eq, hsup_eq]
      have hlt_lat : latPt K₁ < latPt K₂ := by dsimp only [latPt]; gcongr
      linarith
    obtain ⟨_, hlm⟩ := lm_key hFTil_df hb_FTil (fun _ ↦ hγ_ne_cext)
    obtain ⟨δ, hδ, hδ_ne⟩ := hlm ⟨hε₀_pos, hε₀_le_half.trans (by norm_num)⟩
    let G : ℝ → ℝ := fun x ↦ δ * diracCdf γ x + (1 - δ) * FTil x
    have hδ_icc : δ ∈ Icc (0 : ℝ) 1 :=
      ⟨hδ.1.le, hδ.2.le.trans (hε₀_le_half.trans (by norm_num))⟩
    have hG_df : G ∈ DF := convexComb_mem_DF (diracCdf_mem_DF γ) hFTil_df hδ_icc
    have hG_disc : G ∈ DFdisc := by
      let S_cnt : Set ℝ := {γ} ∪ range latPt
      have hS_cnt : S_cnt.Countable := (countable_singleton γ).union (countable_range latPt)
      refine mem_DFdisc_iff.mpr ⟨hG_df, S_cnt, hS_cnt, ?_⟩
      rw [cdfMeasure_convexComb (diracCdf_mem_DF γ) hFTil_df hδ_icc, cdfMeasure_diracCdf,
        hFTil_meas]
      have h1 : γ ∉ S_cntᶜ := fun h ↦ h (Or.inl rfl)
      have h2 : ∀ k : ℤ, latPt k ∉ S_cntᶜ := fun k h ↦ h (Or.inr ⟨k, rfl⟩)
      have hdir0 : (Measure.dirac γ) S_cntᶜ = 0 := by
        rw [Measure.dirac_apply' _ hS_cnt.measurableSet.compl, indicator_of_notMem h1]
      have hsum0 : (Measure.sum fun k : ℤ ↦ ENNReal.ofReal (pTil k) • Measure.dirac (latPt k))
          S_cntᶜ = 0 := by
        rw [Measure.sum_apply _ hS_cnt.measurableSet.compl, tsum_eq_zero_iff]
        intro k
        simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS_cnt.measurableSet.compl,
          indicator_of_notMem (h2 k), mul_zero]
      dsimp only [μTil]
      simp [hdir0, hsum0]
    have hG_supp_eq : cdfSupp G = cdfSupp FTil := by
      rw [cdfSupp_convexComb (diracCdf_mem_DF γ) hFTil_df hδ.1
        (lt_of_lt_of_le hδ.2 (hε₀_le_half.trans (by norm_num))), cdfSupp_diracCdf]
      exact union_eq_right.mpr (singleton_subset_iff.mpr hK₁_mem)
    have hG_on : G ∈ DFdiscOn L := mem_DFdiscOn_iff.mpr ⟨hG_disc, hG_supp_eq ▸ hFTil_suppL⟩
    have hG_rid : G ∈ RID := by
      rw [fact_discL (DFdiscOn_subset_DFdiscLat hL_lat hG_on)]
      intro t
      rw [cdfCharFun_convexComb (diracCdf_mem_DF γ) hFTil_df hδ_icc t, cdfCharFun_diracCdf]
      have hexp : Complex.exp (Complex.I * (γ : ℂ) * (t : ℂ)) =
          Complex.exp (Complex.I * (t : ℂ) * (γ : ℂ)) := by congr 1; ring
      rw [hexp]
      exact hδ_ne t
    have hG_FTil_tv : totalVar (G - FTil) < 2 * ε₀ := by
      have hsub_eq : G - FTil = δ • (diracCdf γ - FTil) := by
        ext x; dsimp only [G, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hsub_eq, totalVar_smul, abs_of_pos hδ.1]
      have hle : totalVar (diracCdf γ - FTil) ≤ 2 := by
        calc totalVar (diracCdf γ - FTil)
            ≤ totalVar (diracCdf γ) + totalVar FTil :=
              totalVar_sub_le (boundedVariationOn_of_mem_DF (diracCdf_mem_DF γ))
                (boundedVariationOn_of_mem_DF hFTil_df)
          _ = 1 + 1 := by
              rw [totalVar_of_mem_DF (diracCdf_mem_DF γ), totalVar_of_mem_DF hFTil_df]
          _ = 2 := by norm_num
      nlinarith [hδ.1, hδ.2]
    have hG_tv : totalVar (G - F) < ε := by
      have hbv1 : BoundedVariationOn (G - FTil) univ :=
        (boundedVariationOn_of_mem_DF hG_df).sub (boundedVariationOn_of_mem_DF hFTil_df)
      have hbv2 : BoundedVariationOn (FTil - F) univ :=
        (boundedVariationOn_of_mem_DF hFTil_df).sub (boundedVariationOn_of_mem_DF hF_df)
      calc totalVar (G - F)
          ≤ totalVar (G - FTil) + totalVar (FTil - F) := totalVar_triangle hbv1 hbv2
        _ < 2 * ε₀ + 2 * ε₀ := add_lt_add hG_FTil_tv hFTil_tv
        _ = 4 * ε₀ := by ring
        _ ≤ ε := hε₀_le_quarter
    exact ⟨G, mem_RIDdiscOn_iff.mpr ⟨hG_rid, hG_on⟩, hG_supp_eq ▸ hb_FTil, hG_tv⟩
  · push Not at htwo
    obtain ⟨γ, hγ⟩ := cdfSupp_nonempty hF_df
    have hsub_sing : cdfSupp F ⊆ {γ} := fun x hx ↦ by
      rw [mem_singleton_iff]
      rcases lt_trichotomy x γ with hlt | heq | hgt
      · exact absurd hlt (not_lt.mpr (htwo x hx γ hγ))
      · exact heq
      · exact absurd hgt (not_lt.mpr (htwo γ hγ x hx))
    have hF_eq : F = diracCdf γ := eq_diracCdf_of_cdfSupp_subset_singleton hF_df hsub_sing
    refine ⟨diracCdf γ, mem_RIDdiscOn_iff.mpr ⟨diracCdf_mem_RID γ,
      mem_DFdiscOn_iff.mpr ⟨diracCdf_mem_DFdisc γ,
        (cdfSupp_diracCdf γ).symm ▸ singleton_subset_iff.mpr (hF_suppL hγ)⟩⟩,
      (cdfSupp_diracCdf γ).symm ▸ Bornology.isBounded_singleton, ?_⟩
    rw [hF_eq, sub_self, totalVar_def, (eVariationOn.eq_zero_iff _).mpr fun _ _ _ _ ↦ by simp,
      ENNReal.toReal_zero]
    exact hε

/-- **Denseness in variation on lattice subsets**: for every nonempty subset `L` of a lattice,
`RIDdiscOn L` is dense in variation in `DFdiscOn L`. -/
theorem th_DiscLTV {L : Set ℝ} (hL_ne : L.Nonempty) (hL_lat : IsLatticeSubset L) :
    DenseInVariation (RIDdiscOn L) (DFdiscOn L) := by
  rw [denseInVariation_def]
  intro F hF ε hε
  obtain ⟨G, hG_rid, _, hG_tv⟩ := exists_discL_bounded_approx hL_ne hL_lat hF hε
  exact ⟨G, hG_rid, hG_tv⟩

/-- **Denseness in variation for discrete lattice laws**: `RIDdiscLat` is dense in variation in
`DFdiscLat`. -/
theorem co_th_DiscLTV : DenseInVariation RIDdiscLat DFdiscLat := by
  rw [denseInVariation_def]
  intro F hF ε hε
  obtain ⟨hF_disc, a, b, hb, hsub⟩ := mem_DFdiscLat_iff.mp hF
  let L : Set ℝ := {x : ℝ | ∃ k : ℤ, x = a + b * (k : ℝ)}
  have hL_ne : L.Nonempty := ⟨a, 0, by simp⟩
  have hL_lat : IsLatticeSubset L := isLatticeSubset_iff.mpr ⟨a, b, hb, Subset.rfl⟩
  have hF_on : F ∈ DFdiscOn L := mem_DFdiscOn_iff.mpr ⟨hF_disc, hsub⟩
  obtain ⟨G, hG_on, hG_tv⟩ := (denseInVariation_def _ _).mp (th_DiscLTV hL_ne hL_lat) F hF_on ε hε
  exact ⟨G, RIDdiscOn_subset_RIDdiscLat hL_lat hG_on, hG_tv⟩

/-! ### Truncated density helpers and `th_Mixdabs` / `co_th_Mixdabs` -/

private lemma trunc_density_props {F_a p : ℝ → ℝ} {S : Set ℝ} (hFa_supp : cdfSupp F_a ⊆ S)
    (hp_meas : Measurable p) (hp_nn : ∀ x, 0 ≤ p x) (hp_int : Integrable p volume)
    (hp_one : ∫ x, p x = 1) (hFa_eq : ∀ x, F_a x = ∫ u in Iic x, p u)
    {α β : ℝ} (_hαβ : α ≤ β) (hc_pos : 0 < ∫ u in Icc α β, p u) :
    let c : ℝ := ∫ u in Icc α β, p u
    let p_tr : ℝ → ℝ := fun x ↦ c⁻¹ * indicator (Icc α β) p x
    let F_tr : ℝ → ℝ := fun x ↦ ∫ u in Iic x, p_tr u
    F_tr ∈ DFabsOn S ∧ cdfSupp F_tr ⊆ cdfSupp F_a ∩ Icc α β ∧
      Bornology.IsBounded (cdfSupp F_tr) ∧ lextReal F_tr < rextReal F_tr ∧
      totalVar (F_a - F_tr) ≤ 2 * (1 - c) ∧
      ∀ x ≤ β, 0 < F_tr x ↔ 0 < ∫ u in Icc α x, p u := by
  intro c p_tr F_tr
  have hp_tr_meas : Measurable p_tr := (hp_meas.indicator measurableSet_Icc).const_mul c⁻¹
  have hp_tr_nn : ∀ x, 0 ≤ p_tr x := fun x ↦
    mul_nonneg (inv_nonneg.mpr hc_pos.le) (indicator_nonneg (fun u _ ↦ hp_nn u) x)
  have hp_tr_int : Integrable p_tr volume := (hp_int.indicator measurableSet_Icc).const_mul c⁻¹
  have hp_tr_one : ∫ x, p_tr x = 1 := by
    simp only [p_tr, integral_const_mul, integral_indicator measurableSet_Icc]
    exact inv_mul_cancel₀ hc_pos.ne'
  obtain ⟨hFtr_abs, hFtr_meas⟩ :=
    mem_DFabs_of_density hp_tr_nn hp_tr_int hp_tr_one (fun _ ↦ rfl)
  obtain ⟨hFa_abs, hFa_meas⟩ := mem_DFabs_of_density hp_nn hp_int hp_one hFa_eq
  have hFtr_df : F_tr ∈ DF := (mem_DFabs_iff.mp hFtr_abs).1
  have hFa_df : F_a ∈ DF := (mem_DFabs_iff.mp hFa_abs).1
  have hsupp_icc : cdfSupp F_tr ⊆ Icc α β := by
    rw [cdfSupp_subset_iff_cdfMeasure_compl_eq_zero hFtr_df isClosed_Icc, hFtr_meas,
      withDensity_apply _ isClosed_Icc.measurableSet.compl,
      lintegral_eq_zero_iff hp_tr_meas.ennreal_ofReal]
    refine ae_restrict_of_forall_mem measurableSet_Icc.compl fun x hx ↦ ?_
    simp [p_tr, indicator_of_notMem hx]
  have hsupp_Fa : cdfSupp F_tr ⊆ cdfSupp F_a := by
    rw [cdfSupp_subset_iff_cdfMeasure_compl_eq_zero hFtr_df (isClosed_cdfSupp hFa_df), hFtr_meas,
      withDensity_apply _ (isClosed_cdfSupp hFa_df).measurableSet.compl]
    have hFa_compl : (∫⁻ x in (cdfSupp F_a)ᶜ, ENNReal.ofReal (p x)) = 0 := by
      rw [← withDensity_apply _ (isClosed_cdfSupp hFa_df).measurableSet.compl, ← hFa_meas]
      exact cdfMeasure_compl_cdfSupp hFa_df
    have hae_p0 : ∀ᵐ x ∂volume.restrict (cdfSupp F_a)ᶜ, p x = 0 := by
      have hae_enn := (lintegral_eq_zero_iff hp_meas.ennreal_ofReal).mp hFa_compl
      filter_upwards [hae_enn] with x hx
      exact (ENNReal.ofReal_eq_zero.mp hx).antisymm (hp_nn x)
    refine (lintegral_eq_zero_iff hp_tr_meas.ennreal_ofReal).mpr ?_
    filter_upwards [hae_p0] with x hx
    dsimp only [p_tr]
    simp [indicator_apply, hx]
  have hsupp_sub : cdfSupp F_tr ⊆ cdfSupp F_a ∩ Icc α β := subset_inter hsupp_Fa hsupp_icc
  have hFtr_on : F_tr ∈ DFabsOn S :=
    mem_DFabsOn_iff.mpr ⟨hFtr_abs, hsupp_Fa.trans hFa_supp⟩
  have hb_Ftr : Bornology.IsBounded (cdfSupp F_tr) := isCompact_Icc.isBounded.subset hsupp_icc
  have hlext_lt : lextReal F_tr < rextReal F_tr := by
    rw [lextReal_def, rextReal_def]
    have hle : sInf (cdfSupp F_tr) ≤ sSup (cdfSupp F_tr) :=
      sInf_cdfSupp_le_sSup_cdfSupp hFtr_df hb_Ftr
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hsing : cdfSupp F_tr ⊆ {sInf (cdfSupp F_tr)} := fun x hx ↦ by
      rw [mem_singleton_iff]
      have h1 : sInf (cdfSupp F_tr) ≤ x := csInf_le hb_Ftr.bddBelow hx
      have h2 : x ≤ sSup (cdfSupp F_tr) := le_csSup hb_Ftr.bddAbove hx
      linarith
    have hcompl0 : cdfMeasure F_tr {sInf (cdfSupp F_tr)}ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr hsing) (cdfMeasure_compl_cdfSupp hFtr_df)
    have hsing0 : cdfMeasure F_tr {sInf (cdfSupp F_tr)} = 0 :=
      (mem_DFabs_iff.mp hFtr_abs).2 (measure_singleton _)
    have huniv0 : cdfMeasure F_tr univ = 0 := by
      rw [← union_compl_self {sInf (cdfSupp F_tr)},
        measure_union disjoint_compl_right (measurableSet_singleton _).compl, hsing0, hcompl0,
        add_zero]
    simp at huniv0
  have hc_le_one : c ≤ 1 := by
    rw [← hp_one]
    exact setIntegral_le_integral hp_int (ae_of_all _ hp_nn)
  have htv : totalVar (F_a - F_tr) ≤ 2 * (1 - c) := by
    have h1 : totalVar (fun x ↦ F_a x - c * F_tr x) = 1 - c := by
      rw [totalVar_sub_smul_of_density hc_pos.le hp_nn hp_tr_nn hp_int hp_tr_int hFa_eq
        (fun _ ↦ rfl)]
      have habs_eq : ∀ x : ℝ, |p x - c * p_tr x| = indicator (Icc α β)ᶜ p x := fun x ↦ by
        dsimp only [p_tr]
        rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
        by_cases hx : x ∈ Icc α β
        · simp [hx]
        · rw [indicator_of_notMem hx, sub_zero, abs_of_nonneg (hp_nn x),
            indicator_of_mem (mem_compl hx)]
      have hcompl_eq : ∫ x in (Icc α β)ᶜ, p x = 1 - c := by
        have hadd := integral_add_compl (measurableSet_Icc (a := α) (b := β)) hp_int
        dsimp only [c]
        linarith [hp_one]
      rw [integral_congr_ae (ae_of_all _ habs_eq),
        integral_indicator measurableSet_Icc.compl, hcompl_eq]
    have hsub_split : F_a - F_tr = (fun x ↦ F_a x - c * F_tr x) - (1 - c) • F_tr := by
      ext x; simp; ring
    have hbv1 : BoundedVariationOn (fun x ↦ F_a x - c * F_tr x) univ := by
      have h_eq : (fun x ↦ F_a x - c * F_tr x) = F_a - c • F_tr := by ext x; simp
      rw [h_eq]
      exact (boundedVariationOn_of_mem_DF hFa_df).sub
        (boundedVariationOn_smul c (boundedVariationOn_of_mem_DF hFtr_df))
    have hbv2 : BoundedVariationOn ((1 - c) • F_tr) univ :=
      boundedVariationOn_smul (1 - c) (boundedVariationOn_of_mem_DF hFtr_df)
    calc totalVar (F_a - F_tr)
        ≤ totalVar (fun x ↦ F_a x - c * F_tr x) + totalVar ((1 - c) • F_tr) := by
          rw [hsub_split]; exact totalVar_sub_le hbv1 hbv2
      _ = (1 - c) + |1 - c| * totalVar F_tr := by rw [h1, totalVar_smul]
      _ = 2 * (1 - c) := by
          rw [abs_of_nonneg (sub_nonneg.mpr hc_le_one), totalVar_of_mem_DF hFtr_df]
          ring
  refine ⟨hFtr_on, hsupp_sub, hb_Ftr, hlext_lt, htv, fun x hxβ ↦ ?_⟩
  have hFtr_x : F_tr x = c⁻¹ * ∫ u in Icc α x, p u := by
    dsimp only [F_tr, p_tr]
    rw [integral_const_mul, ← integral_indicator measurableSet_Iic,
      ← integral_indicator measurableSet_Icc]
    congr 2
    ext u
    simp only [indicator_apply, mem_Iic, mem_Icc]
    by_cases hux : u ≤ x <;> by_cases hαu : α ≤ u
    · simp [hux, hαu, hux.trans hxβ]
    · simp [hux, hαu]
    · simp [hux, hαu]
    · simp [hux, hαu]
  rw [hFtr_x, mul_pos_iff_of_pos_left (inv_pos.mpr hc_pos)]

private lemma exists_symm_trunc_radius {p : ℝ → ℝ} (hp_meas : Measurable p) (hp_nn : ∀ x, 0 ≤ p x)
    (hp_int : Integrable p volume) (hp_one : ∫ x, p x = 1) {η : ℝ} (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ 1 - η < ∫ u in Icc (-r) r, p u := by
  let f : ℕ → ℝ → ℝ := fun n ↦ indicator (Icc (-(n : ℝ)) (n : ℝ)) p
  have htend : Tendsto (fun n : ℕ ↦ ∫ u, f n u) atTop (𝓝 (∫ u, p u)) := by
    refine tendsto_integral_filter_of_dominated_convergence p
      (.of_forall fun n ↦ (hp_meas.indicator measurableSet_Icc).aestronglyMeasurable)
      (.of_forall fun n ↦ .of_forall fun x ↦ ?_) hp_int (.of_forall fun x ↦ ?_)
    · dsimp only [f]
      rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun u _ ↦ hp_nn u) x)]
      simp only [indicator_apply]
      split_ifs <;> linarith [hp_nn x]
    · obtain ⟨N, hN⟩ := exists_nat_ge |x|
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hle : |x| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
      have hx_mem : x ∈ Icc (-(n : ℝ)) (n : ℝ) := mem_Icc.mpr (abs_le.mp hle)
      simp [f, hx_mem]
  rw [hp_one] at htend
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htend.eventually (Ioi_mem_nhds (sub_lt_self 1 hη)))
  let N : ℕ := max N₀ 1
  refine ⟨(N : ℝ), Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _)), ?_⟩
  have hval := hN₀ N (le_max_left _ _)
  simpa [f, integral_indicator measurableSet_Icc] using hval

private lemma mix_point_mass_mem_RIDmixDiscAbsOn {L S : Set ℝ} (hL_lat : IsLatticeSubset L)
    {γ : ℝ} (hγ : γ ∈ L) {F_d F_a : ℝ → ℝ} (hFd : F_d ∈ DFdiscOn L) (hFa : F_a ∈ DFabsOn S)
    {c_d δ : ℝ} (hc_d : c_d ∈ Ico (0 : ℝ) 1) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hcf_mix : ∀ t : ℝ, (δ : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (γ : ℂ)) +
      (1 - (δ : ℂ)) * cdfCharFun (fun x ↦ c_d * F_d x + (1 - c_d) * F_a x) t ≠ 0)
    (hcf_disc : c_d ≠ 0 → ∀ t : ℝ, (δ : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (γ : ℂ)) +
      ((1 - δ) * c_d : ℝ) * cdfCharFun F_d t ≠ 0) :
    (fun x ↦ δ * diracCdf γ x + (1 - δ) * (c_d * F_d x + (1 - c_d) * F_a x)) ∈
      RIDmixDiscAbsOn L S := by
  obtain ⟨hFd_disc, hFd_supp⟩ := mem_DFdiscOn_iff.mp hFd
  obtain ⟨hFd_df, S_d, hSd_cnt, hSd_null⟩ := mem_DFdisc_iff.mp hFd_disc
  obtain ⟨hFa_abs, _⟩ := mem_DFabsOn_iff.mp hFa
  have hFa_df : F_a ∈ DF := (mem_DFabs_iff.mp hFa_abs).1
  let w : ℝ := δ + (1 - δ) * c_d
  have hw_pos : 0 < w := by
    have : 0 ≤ (1 - δ) * c_d := mul_nonneg (sub_nonneg.mpr hδ.2.le) hc_d.1
    linarith [hδ.1]
  have hw_lt_one : w < 1 := by
    have : 0 < (1 - δ) * (1 - c_d) := mul_pos (sub_pos.mpr hδ.2) (sub_pos.mpr hc_d.2)
    linarith
  let α : ℝ := δ / w
  have hα_icc : α ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hδ.1.le hw_pos.le,
      (div_le_one hw_pos).mpr (by linarith [mul_nonneg (sub_nonneg.mpr hδ.2.le) hc_d.1])⟩
  have h1mα : 1 - α = (1 - δ) * c_d / w := by
    dsimp only [α, w]
    rw [one_sub_div hw_pos.ne']
    congr 1; ring
  let Fd_circ : ℝ → ℝ := fun x ↦ α * diracCdf γ x + (1 - α) * F_d x
  have hFd_circ_df : Fd_circ ∈ DF := convexComb_mem_DF (diracCdf_mem_DF γ) hFd_df hα_icc
  have hFd_circ_disc : Fd_circ ∈ DFdisc := by
    let S_all : Set ℝ := {γ} ∪ S_d
    refine mem_DFdisc_iff.mpr ⟨hFd_circ_df, S_all, (countable_singleton γ).union hSd_cnt, ?_⟩
    rw [cdfMeasure_convexComb (diracCdf_mem_DF γ) hFd_df hα_icc, cdfMeasure_diracCdf]
    have h1 : γ ∉ S_allᶜ := fun h ↦ h (Or.inl rfl)
    have h2 : cdfMeasure F_d S_allᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr subset_union_right) hSd_null
    have hdir0 : (Measure.dirac γ) S_allᶜ = 0 := by
      rw [Measure.dirac_apply' _ ((countable_singleton γ).union hSd_cnt).measurableSet.compl,
        indicator_of_notMem h1]
    simp [hdir0, h2]
  have hFd_circ_supp : cdfSupp Fd_circ ⊆ L := by
    by_cases hα1 : α = 1
    · have hFd_eq : Fd_circ = diracCdf γ := by ext x; simp [Fd_circ, hα1]
      rw [hFd_eq, cdfSupp_diracCdf]
      exact singleton_subset_iff.mpr hγ
    · have hα_pos : 0 < α := div_pos hδ.1 hw_pos
      have hα_lt : α < 1 := lt_of_le_of_ne hα_icc.2 hα1
      rw [cdfSupp_convexComb (diracCdf_mem_DF γ) hFd_df hα_pos hα_lt, cdfSupp_diracCdf]
      exact union_subset (singleton_subset_iff.mpr hγ) hFd_supp
  have hFd_circ_on : Fd_circ ∈ DFdiscOn L := mem_DFdiscOn_iff.mpr ⟨hFd_circ_disc, hFd_circ_supp⟩
  let F_mix : ℝ → ℝ := fun x ↦ c_d * F_d x + (1 - c_d) * F_a x
  have hFmix_df : F_mix ∈ DF := convexComb_mem_DF hFd_df hFa_df ⟨hc_d.1, hc_d.2.le⟩
  let F_circ : ℝ → ℝ := fun x ↦ δ * diracCdf γ x + (1 - δ) * F_mix x
  have hFcirc_eq : ∀ x : ℝ, F_circ x = w * Fd_circ x + (1 - w) * F_a x := fun x ↦ by
    dsimp only [F_circ, F_mix, Fd_circ, α]
    rw [h1mα]
    field_simp [hw_pos.ne']
    dsimp only [w]
    ring
  have hFcirc_mix : F_circ ∈ mixClass (DFdiscOn L) (DFabsOn S) :=
    mem_mixClass_iff.mpr ⟨w, ⟨hw_pos.le, hw_lt_one.le⟩, Fd_circ, hFd_circ_on, F_a, hFa, hFcirc_eq⟩
  have hFcirc_rid : F_circ ∈ RID := by
    rw [fact_discLabs (DFdiscOn_subset_DFdiscLat hL_lat hFd_circ_on) hFa_abs
      ⟨hw_pos, hw_lt_one.le⟩ hFcirc_eq]
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [cdfCharFun_convexComb (diracCdf_mem_DF γ) hFd_df hα_icc t, cdfCharFun_diracCdf]
      by_cases hcd0 : c_d = 0
      · have hα_eq1 : α = 1 := by simp [α, w, hcd0, div_self hδ.1.ne']
        simp [hα_eq1, Complex.exp_ne_zero]
      · have hexp : Complex.exp (Complex.I * (γ : ℂ) * (t : ℂ)) =
            Complex.exp (Complex.I * (t : ℂ) * (γ : ℂ)) := by congr 1; ring
        have h1mα_c : 1 - (α : ℂ) = (((1 - δ) * c_d / w : ℝ) : ℂ) := by
          rw [← Complex.ofReal_one, ← Complex.ofReal_sub, h1mα]
        rw [hexp, h1mα_c]
        dsimp only [α]
        push_cast
        have hrew : ((δ : ℂ) / (w : ℂ)) * Complex.exp (Complex.I * (t : ℂ) * (γ : ℂ)) +
            ((1 - (δ : ℂ)) * (c_d : ℂ) / (w : ℂ)) * cdfCharFun F_d t =
            ((δ : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (γ : ℂ)) +
              ((1 - δ) * c_d : ℝ) * cdfCharFun F_d t) / (w : ℂ) := by
          push_cast; ring
        rw [hrew]
        exact div_ne_zero (hcf_disc hcd0 t) (Complex.ofReal_ne_zero.mpr hw_pos.ne')
    · rw [cdfCharFun_convexComb (diracCdf_mem_DF γ) hFmix_df ⟨hδ.1.le, hδ.2.le⟩ t,
        cdfCharFun_diracCdf]
      have hexp : Complex.exp (Complex.I * (γ : ℂ) * (t : ℂ)) =
          Complex.exp (Complex.I * (t : ℂ) * (γ : ℂ)) := by congr 1; ring
      rw [hexp]
      exact hcf_mix t
  exact mem_RIDmixDiscAbsOn_iff.mpr ⟨hFcirc_rid, hFcirc_mix⟩

/-- **Denseness in variation for lattice-plus-absolutely-continuous mixtures**: whenever
`DFabsOn S` is nonempty and `L` is a nonempty subset of a lattice, `RIDmixDiscAbsOn L S` is dense
in variation in `mixClass (DFdiscOn L) (DFabsOn S)`. -/
theorem th_Mixdabs {S : Set ℝ} (hS : (DFabsOn S).Nonempty) {L : Set ℝ}
    (hL_ne : L.Nonempty) (hL_lat : IsLatticeSubset L) :
    DenseInVariation (RIDmixDiscAbsOn L S) (mixClass (DFdiscOn L) (DFabsOn S)) := by
  rw [denseInVariation_def]
  intro F hF ε hε
  obtain ⟨c_d, hc_d, F_d, hFd, F_a, hFa, hF_eq⟩ := mem_mixClass_iff.mp hF
  obtain ⟨hFd_disc, hFd_suppL⟩ := mem_DFdiscOn_iff.mp hFd
  obtain ⟨hFa_abs, hFa_suppS⟩ := mem_DFabsOn_iff.mp hFa
  have hFd_df : F_d ∈ DF := (mem_DFdisc_iff.mp hFd_disc).1
  have hFa_df : F_a ∈ DF := (mem_DFabs_iff.mp hFa_abs).1
  have hF_fun : F = fun x ↦ c_d * F_d x + (1 - c_d) * F_a x := funext hF_eq
  have hF_df : F ∈ DF := hF_fun ▸ convexComb_mem_DF hFd_df hFa_df hc_d
  by_cases hcd1 : c_d = 1
  · have hF_eq_Fd : F = F_d := by ext x; simp [hF_eq x, hcd1]
    obtain ⟨G, hG_rid, hG_tv⟩ :=
      (denseInVariation_def _ _).mp (th_DiscLTV hL_ne hL_lat) F (hF_eq_Fd ▸ hFd) ε hε
    obtain ⟨hG_r, hG_on⟩ := mem_RIDdiscOn_iff.mp hG_rid
    obtain ⟨Fa₀, hFa₀⟩ := hS
    refine ⟨G, mem_RIDmixDiscAbsOn_iff.mpr ⟨hG_r, mem_mixClass_iff.mpr
      ⟨1, ⟨zero_le_one, le_rfl⟩, G, hG_on, Fa₀, hFa₀, fun x ↦ by simp⟩⟩, hG_tv⟩
  · have hcd_ico : c_d ∈ Ico (0 : ℝ) 1 := ⟨hc_d.1, lt_of_le_of_ne hc_d.2 hcd1⟩
    obtain ⟨p, hp_meas, hp_nn, hp_int, hp_one, hFa_p⟩ :=
      mem_DFabs_iff_exists_density.mp hFa_abs
    by_cases hL_two : ∃ x₁ ∈ L, ∃ x₂ ∈ L, x₁ ≠ x₂
    · obtain ⟨x₁, hx₁L, x₂, hx₂L, hx₁₂⟩ := hL_two
      let η : ℝ := min (ε / 5) (1 / 4)
      have hη_pos : 0 < η := lt_min (by linarith) (by norm_num)
      have hη_le_quarter : η ≤ 1 / 4 := min_le_right _ _
      have hη_lt_ε : 4 * η < ε := by linarith [min_le_left (ε / 5) (1 / 4)]
      obtain ⟨Fd_η, hFdη_rid, hb_Fdη, hFdη_tv⟩ :=
        exists_discL_bounded_approx hL_ne hL_lat hFd hη_pos
      obtain ⟨hFdη_r, hFdη_on⟩ := mem_RIDdiscOn_iff.mp hFdη_rid
      have hFdη_df : Fd_η ∈ DF := (mem_DFdisc_iff.mp (mem_DFdiscOn_iff.mp hFdη_on).1).1
      obtain ⟨_, a, b, hb, hFdη_lat⟩ :=
        mem_DFdiscLat_iff.mp (DFdiscOn_subset_DFdiscLat hL_lat hFdη_on)
      have hlat_null : cdfMeasure Fd_η {x : ℝ | ∃ k : ℤ, x = a + b * (k : ℝ)}ᶜ = 0 :=
        (cdfSupp_subset_lattice_iff hFdη_df a hb).mp hFdη_lat
      obtain ⟨μ_d, hμd_pos, hμd_le⟩ :=
        (isQuasiInfinitelyDivisible_lattice_iff_exists_pos_le_norm_charFun hb hlat_null).mp
          (mem_RID_iff.mp hFdη_r).2
      obtain ⟨r, hr_pos, hr_int⟩ := exists_symm_trunc_radius hp_meas hp_nn hp_int hp_one hη_pos
      have hc_pos : 0 < ∫ u in Icc (-r) r, p u := by linarith
      obtain ⟨hFaη_on, _, hb_Faη, _, hFaη_tv, _⟩ :=
        trunc_density_props hFa_suppS hp_meas hp_nn hp_int hp_one hFa_p (by linarith) hc_pos
      let Fa_η : ℝ → ℝ := fun x ↦
        ∫ u in Iic x, (∫ v in Icc (-r) r, p v)⁻¹ * indicator (Icc (-r) r) p u
      have hFaη_df : Fa_η ∈ DF := (mem_DFabs_iff.mp (mem_DFabsOn_iff.mp hFaη_on).1).1
      let F_η : ℝ → ℝ := fun x ↦ c_d * Fd_η x + (1 - c_d) * Fa_η x
      have hFη_df : F_η ∈ DF := convexComb_mem_DF hFdη_df hFaη_df hc_d
      have hb_Fη : Bornology.IsBounded (cdfSupp F_η) := by
        by_cases hcd0 : c_d = 0
        · have hFη_eq : F_η = Fa_η := by ext x; simp [F_η, hcd0]
          exact hFη_eq ▸ hb_Faη
        · rw [cdfSupp_convexComb hFdη_df hFaη_df (lt_of_le_of_ne hcd_ico.1 (Ne.symm hcd0))
            hcd_ico.2]
          exact hb_Fdη.union hb_Faη
      obtain ⟨γ₂, hγ₂L, hγ₂_ne_cext⟩ : ∃ γ₂ ∈ L, γ₂ ≠ cext F_η := by
        by_cases h1 : x₁ = cext F_η
        · exact ⟨x₂, hx₂L, fun h2 ↦ hx₁₂ (h1.trans h2.symm)⟩
        · exact ⟨x₁, hx₁L, h1⟩
      let τ : ℝ := if c_d = 0 then η else min η ((1 - η) * c_d * μ_d)
      have hτ_pos : 0 < τ := by
        dsimp only [τ]
        split_ifs with hcd0
        · exact hη_pos
        · have hcd_pos : 0 < c_d := lt_of_le_of_ne hcd_ico.1 (Ne.symm hcd0)
          exact lt_min hη_pos (mul_pos (mul_pos (by linarith) hcd_pos) hμd_pos)
      have hτ_le_η : τ ≤ η := by
        dsimp only [τ]
        split_ifs
        · exact le_rfl
        · exact min_le_left _ _
      obtain ⟨_, hlm⟩ := lm_key hFη_df hb_Fη (fun _ ↦ hγ₂_ne_cext)
      obtain ⟨δ, hδ, hδ_ne⟩ := hlm ⟨hτ_pos, hτ_le_η.trans (hη_le_quarter.trans (by norm_num))⟩
      have hδ_ioo : δ ∈ Ioo (0 : ℝ) 1 :=
        ⟨hδ.1, hδ.2.trans_le (hτ_le_η.trans (hη_le_quarter.trans (by norm_num)))⟩
      let F_circ : ℝ → ℝ := fun x ↦ δ * diracCdf γ₂ x + (1 - δ) * F_η x
      have hFcirc_rid : F_circ ∈ RIDmixDiscAbsOn L S := by
        refine mix_point_mass_mem_RIDmixDiscAbsOn hL_lat hγ₂L hFdη_on hFaη_on hcd_ico hδ_ioo
          hδ_ne fun hcd0 t ↦ ?_
        have hcd_pos : 0 < c_d := lt_of_le_of_ne hcd_ico.1 (Ne.symm hcd0)
        have hτ_le_prod : τ ≤ (1 - η) * c_d * μ_d := by
          dsimp only [τ]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcd0]; exact min_le_right _ _
        have hδ_lt_prod : δ < (1 - δ) * c_d * ‖cdfCharFun Fd_η t‖ := by
          have h1 : (1 - η) * c_d * μ_d ≤ (1 - δ) * c_d * ‖cdfCharFun Fd_η t‖ := by
            have h1d : 1 - η ≤ 1 - δ := by linarith [hδ.2, hτ_le_η]
            have hcf_ge : μ_d ≤ ‖cdfCharFun Fd_η t‖ := by rw [cdfCharFun_apply]; exact hμd_le t
            calc (1 - η) * c_d * μ_d
                ≤ (1 - δ) * c_d * μ_d := by gcongr
              _ ≤ (1 - δ) * c_d * ‖cdfCharFun Fd_η t‖ := by
                  gcongr
                  exact mul_nonneg (by linarith [hδ_ioo.2]) hcd_pos.le
          linarith [hδ.2, hτ_le_prod]
        intro hzero
        have heq_neg : ((1 - δ) * c_d : ℝ) * cdfCharFun Fd_η t =
            -((δ : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (γ₂ : ℂ))) :=
          eq_neg_of_add_eq_zero_right hzero
        have hnorm := congrArg norm heq_neg
        rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (by linarith [hδ_ioo.2]) hcd_pos.le),
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ.1, Complex.norm_exp] at hnorm
        have hexp1 : Real.exp ((Complex.I * (t : ℂ) * (γ₂ : ℂ)).re) = 1 := by
          have hre : (Complex.I * (t : ℂ) * (γ₂ : ℂ)).re = 0 := by
            simp [Complex.mul_re]
          rw [hre, Real.exp_zero]
        rw [hexp1, mul_one] at hnorm
        linarith
      have hF_Fη_tv : totalVar (F - F_η) < 2 * η := by
        have hsplit : F - F_η = c_d • (F_d - Fd_η) + (1 - c_d) • (F_a - Fa_η) := by
          ext x; dsimp only [F_η, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [hF_eq x]; ring
        have hbv1 : BoundedVariationOn (c_d • (F_d - Fd_η)) univ :=
          boundedVariationOn_smul c_d
            ((boundedVariationOn_of_mem_DF hFd_df).sub (boundedVariationOn_of_mem_DF hFdη_df))
        have hbv2 : BoundedVariationOn ((1 - c_d) • (F_a - Fa_η)) univ :=
          boundedVariationOn_smul (1 - c_d)
            ((boundedVariationOn_of_mem_DF hFa_df).sub (boundedVariationOn_of_mem_DF hFaη_df))
        have h1 : totalVar (F_d - Fd_η) ≤ η := by
          rw [totalVar_sub_comm]; exact hFdη_tv.le
        calc totalVar (F - F_η)
            ≤ totalVar (c_d • (F_d - Fd_η)) + totalVar ((1 - c_d) • (F_a - Fa_η)) := by
              rw [hsplit]; exact totalVar_add_le hbv1 hbv2
          _ = c_d * totalVar (F_d - Fd_η) + (1 - c_d) * totalVar (F_a - Fa_η) := by
              rw [totalVar_smul, totalVar_smul, abs_of_nonneg hcd_ico.1,
                abs_of_nonneg (sub_nonneg.mpr hcd_ico.2.le)]
          _ ≤ c_d * η + (1 - c_d) * (2 * (1 - ∫ u in Icc (-r) r, p u)) :=
              add_le_add (mul_le_mul_of_nonneg_left h1 hcd_ico.1)
                (mul_le_mul_of_nonneg_left hFaη_tv (sub_nonneg.mpr hcd_ico.2.le))
          _ < c_d * η + (1 - c_d) * (2 * η) := by
              have h1mc : 0 < 1 - c_d := sub_pos.mpr hcd_ico.2
              nlinarith
          _ = (2 - c_d) * η := by ring
          _ ≤ 2 * η := by nlinarith [hcd_ico.1]
      have hFη_Fcirc_tv : totalVar (F_η - F_circ) < 2 * η := by
        have hsplit : F_η - F_circ = δ • (F_η - diracCdf γ₂) := by
          ext x; dsimp only [F_circ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hsplit, totalVar_smul, abs_of_pos hδ.1]
        have hle2 : totalVar (F_η - diracCdf γ₂) ≤ 2 := by
          calc totalVar (F_η - diracCdf γ₂)
              ≤ totalVar F_η + totalVar (diracCdf γ₂) :=
                totalVar_sub_le (boundedVariationOn_of_mem_DF hFη_df)
                  (boundedVariationOn_of_mem_DF (diracCdf_mem_DF γ₂))
            _ = 1 + 1 := by
                rw [totalVar_of_mem_DF hFη_df, totalVar_of_mem_DF (diracCdf_mem_DF γ₂)]
            _ = 2 := by norm_num
        nlinarith [hδ.1, hδ.2, hτ_le_η]
      have hFcirc_df : F_circ ∈ DF :=
        convexComb_mem_DF (diracCdf_mem_DF γ₂) hFη_df ⟨hδ_ioo.1.le, hδ_ioo.2.le⟩
      have htot : totalVar (F_circ - F) < ε := by
        rw [totalVar_sub_comm]
        calc totalVar (F - F_circ)
            ≤ totalVar (F - F_η) + totalVar (F_η - F_circ) :=
              totalVar_triangle
                ((boundedVariationOn_of_mem_DF hF_df).sub (boundedVariationOn_of_mem_DF hFη_df))
                ((boundedVariationOn_of_mem_DF hFη_df).sub (boundedVariationOn_of_mem_DF hFcirc_df))
          _ < 2 * η + 2 * η := add_lt_add hF_Fη_tv hFη_Fcirc_tv
          _ = 4 * η := by ring
          _ < ε := hη_lt_ε
      exact ⟨F_circ, hFcirc_rid, htot⟩
    · push Not at hL_two
      obtain ⟨γ₁, hγ₁L⟩ := hL_ne
      have hFd_sing : cdfSupp F_d ⊆ {γ₁} := fun x hx ↦
        mem_singleton_iff.mpr (hL_two x (hFd_suppL hx) γ₁ hγ₁L)
      have hFd_eq : F_d = diracCdf γ₁ := eq_diracCdf_of_cdfSupp_subset_singleton hFd_df hFd_sing
      have hdir_on : diracCdf γ₁ ∈ DFdiscOn L := hFd_eq ▸ hFd
      let η : ℝ := min (ε / 7) (1 / 4)
      have hη_pos : 0 < η := lt_min (by linarith) (by norm_num)
      have hη_le_quarter : η ≤ 1 / 4 := min_le_right _ _
      have hη_lt_ε : 6 * η < ε := by linarith [min_le_left (ε / 7) (1 / 4)]
      obtain ⟨r, hr_pos, hr_int⟩ := exists_symm_trunc_radius hp_meas hp_nn hp_int hp_one hη_pos
      have hc_pos : 0 < ∫ u in Icc (-r) r, p u := by linarith
      obtain ⟨hFaη_on, hFaη_supp, hb_Faη, hlext_lt_rext, hFaη_tv, _⟩ :=
        trunc_density_props hFa_suppS hp_meas hp_nn hp_int hp_one hFa_p (by linarith) hc_pos
      let Fa_η : ℝ → ℝ := fun x ↦
        ∫ u in Iic x, (∫ v in Icc (-r) r, p v)⁻¹ * indicator (Icc (-r) r) p u
      have hFaη_df : Fa_η ∈ DF := (mem_DFabs_iff.mp (mem_DFabsOn_iff.mp hFaη_on).1).1
      let F_η : ℝ → ℝ := fun x ↦ c_d * diracCdf γ₁ x + (1 - c_d) * Fa_η x
      have hFη_df : F_η ∈ DF := convexComb_mem_DF (diracCdf_mem_DF γ₁) hFaη_df hc_d
      have hb_Fη : Bornology.IsBounded (cdfSupp F_η) := by
        by_cases hcd0 : c_d = 0
        · have hFη_eq : F_η = Fa_η := by ext x; simp [F_η, hcd0]
          exact hFη_eq ▸ hb_Faη
        · rw [cdfSupp_convexComb (diracCdf_mem_DF γ₁) hFaη_df
            (lt_of_le_of_ne hcd_ico.1 (Ne.symm hcd0)) hcd_ico.2, cdfSupp_diracCdf]
          exact Bornology.isBounded_singleton.union hb_Faη
      have hdisc_nonvanish : ∀ {δ : ℝ}, δ ∈ Ioo (0 : ℝ) 1 → c_d ≠ 0 → ∀ t : ℝ,
          (δ : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (γ₁ : ℂ)) +
            ((1 - δ) * c_d : ℝ) * cdfCharFun (diracCdf γ₁) t ≠ 0 := by
        intro δ hδ hcd0 t
        rw [cdfCharFun_diracCdf]
        have hexp : Complex.exp (Complex.I * (γ₁ : ℂ) * (t : ℂ)) =
            Complex.exp (Complex.I * (t : ℂ) * (γ₁ : ℂ)) := by congr 1; ring
        rw [hexp, ← add_mul]
        have hw_pos : 0 < δ + (1 - δ) * c_d := by
          have : 0 ≤ (1 - δ) * c_d := mul_nonneg (sub_nonneg.mpr hδ.2.le) hcd_ico.1
          linarith [hδ.1]
        have hcoe_ne : ((δ : ℂ) + (((1 - δ) * c_d : ℝ) : ℂ)) ≠ 0 := by
          rw [← Complex.ofReal_add]
          exact Complex.ofReal_ne_zero.mpr hw_pos.ne'
        exact mul_ne_zero hcoe_ne (Complex.exp_ne_zero _)
      by_cases hcext : cext F_η ≠ γ₁
      · obtain ⟨_, hlm⟩ := lm_key hFη_df hb_Fη (fun _ ↦ hcext.symm)
        obtain ⟨δ, hδ, hδ_ne⟩ := hlm ⟨hη_pos, hη_le_quarter.trans (by norm_num)⟩
        have hδ_ioo : δ ∈ Ioo (0 : ℝ) 1 :=
          ⟨hδ.1, hδ.2.trans_le (hη_le_quarter.trans (by norm_num))⟩
        let F_circ : ℝ → ℝ := fun x ↦ δ * diracCdf γ₁ x + (1 - δ) * F_η x
        have hFcirc_rid : F_circ ∈ RIDmixDiscAbsOn L S :=
          mix_point_mass_mem_RIDmixDiscAbsOn hL_lat hγ₁L hdir_on hFaη_on hcd_ico hδ_ioo
            hδ_ne (hdisc_nonvanish hδ_ioo)
        have hF_Fη_tv : totalVar (F - F_η) < 2 * η := by
          have hsplit : F - F_η = (1 - c_d) • (F_a - Fa_η) := by
            ext x; dsimp only [F_η, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            rw [hF_eq x, hFd_eq]; ring
          rw [hsplit, totalVar_smul, abs_of_nonneg (sub_nonneg.mpr hcd_ico.2.le)]
          have h1mc_le : 1 - c_d ≤ 1 := by linarith [hcd_ico.1]
          calc (1 - c_d) * totalVar (F_a - Fa_η)
              ≤ 1 * (2 * (1 - ∫ u in Icc (-r) r, p u)) :=
                mul_le_mul h1mc_le hFaη_tv (totalVar_nonneg _) zero_le_one
            _ < 2 * η := by linarith
        have hFcirc_df : F_circ ∈ DF :=
          convexComb_mem_DF (diracCdf_mem_DF γ₁) hFη_df ⟨hδ_ioo.1.le, hδ_ioo.2.le⟩
        have hFη_Fcirc_tv : totalVar (F_η - F_circ) < 2 * η := by
          have hsplit : F_η - F_circ = δ • (F_η - diracCdf γ₁) := by
            ext x; dsimp only [F_circ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [hsplit, totalVar_smul, abs_of_pos hδ.1]
          have hle2 : totalVar (F_η - diracCdf γ₁) ≤ 2 := by
            calc totalVar (F_η - diracCdf γ₁)
                ≤ totalVar F_η + totalVar (diracCdf γ₁) :=
                  totalVar_sub_le (boundedVariationOn_of_mem_DF hFη_df)
                    (boundedVariationOn_of_mem_DF (diracCdf_mem_DF γ₁))
              _ = 1 + 1 := by
                  rw [totalVar_of_mem_DF hFη_df, totalVar_of_mem_DF (diracCdf_mem_DF γ₁)]
              _ = 2 := by norm_num
          nlinarith [hδ.1, hδ.2]
        have htot : totalVar (F_circ - F) < ε := by
          rw [totalVar_sub_comm]
          calc totalVar (F - F_circ)
              ≤ totalVar (F - F_η) + totalVar (F_η - F_circ) :=
                totalVar_triangle
                  ((boundedVariationOn_of_mem_DF hF_df).sub (boundedVariationOn_of_mem_DF hFη_df))
                  ((boundedVariationOn_of_mem_DF hFη_df).sub
                    (boundedVariationOn_of_mem_DF hFcirc_df))
            _ < 2 * η + 2 * η := add_lt_add hF_Fη_tv hFη_Fcirc_tv
            _ = 4 * η := by ring
            _ < ε := by linarith
        exact ⟨F_circ, hFcirc_rid, htot⟩
      · push Not at hcext
        let a₀ : ℝ := sInf (cdfSupp Fa_η)
        let b₀ : ℝ := sSup (cdfSupp Fa_η)
        have ha₀_lt_b₀ : a₀ < b₀ := by
          dsimp only [a₀, b₀]; rwa [← lextReal_def, ← rextReal_def]
        have ha₀_mem : a₀ ∈ cdfSupp Fa_η := sInf_mem_cdfSupp hFaη_df hb_Faη
        have hb₀_mem : b₀ ∈ cdfSupp Fa_η := sSup_mem_cdfSupp hFaη_df hb_Faη
        have ha₀_ge : -r ≤ a₀ := (hFaη_supp ha₀_mem).2.1
        have hb₀_le : b₀ ≤ r := (hFaη_supp hb₀_mem).2.2
        have hγ₁_bounds : a₀ < γ₁ ∧ γ₁ < b₀ := by
          by_cases hcd0 : c_d = 0
          · have hFη_eq : F_η = Fa_η := by ext x; simp [F_η, hcd0]
            have hcext' : (a₀ + b₀) / 2 = γ₁ := by
              rw [← cext_def, ← hFη_eq, hcext]
            exact ⟨by linarith [ha₀_lt_b₀], by linarith [ha₀_lt_b₀]⟩
          · have hsupp_Fη : cdfSupp F_η = {γ₁} ∪ cdfSupp Fa_η := by
              rw [cdfSupp_convexComb (diracCdf_mem_DF γ₁) hFaη_df
                (lt_of_le_of_ne hcd_ico.1 (Ne.symm hcd0)) hcd_ico.2, cdfSupp_diracCdf]
            have hinf_Fη : sInf (cdfSupp F_η) = min γ₁ a₀ := by
              have hb_union : Bornology.IsBounded ({γ₁} ∪ cdfSupp Fa_η) := hsupp_Fη ▸ hb_Fη
              rw [hsupp_Fη]
              refine le_antisymm ?_ ?_
              · exact le_min (csInf_le hb_union.bddBelow (Or.inl rfl))
                  (csInf_le hb_union.bddBelow (Or.inr ha₀_mem))
              · refine le_csInf (Set.insert_nonempty γ₁ _) ?_
                rintro x (rfl | hx)
                · exact min_le_left _ _
                · exact (min_le_right _ _).trans (csInf_le hb_Faη.bddBelow hx)
            have hsup_Fη : sSup (cdfSupp F_η) = max γ₁ b₀ := by
              have hb_union : Bornology.IsBounded ({γ₁} ∪ cdfSupp Fa_η) := hsupp_Fη ▸ hb_Fη
              rw [hsupp_Fη]
              refine le_antisymm ?_ ?_
              · refine csSup_le (Set.insert_nonempty γ₁ _) ?_
                rintro x (rfl | hx)
                · exact le_max_left _ _
                · exact (le_csSup hb_Faη.bddAbove hx).trans (le_max_right _ _)
              · exact max_le (le_csSup hb_union.bddAbove (Or.inl rfl))
                  (le_csSup hb_union.bddAbove (Or.inr hb₀_mem))
            have hcext' : (min γ₁ a₀ + max γ₁ b₀) / 2 = γ₁ := by
              rw [← hinf_Fη, ← hsup_Fη, ← cext_def, hcext]
            refine ⟨?_, ?_⟩
            · by_contra hle; push Not at hle
              rw [min_eq_left hle, max_eq_right (hle.trans ha₀_lt_b₀.le)] at hcext'
              linarith [ha₀_lt_b₀]
            · by_contra hle; push Not at hle
              rw [max_eq_left hle, min_eq_right (ha₀_lt_b₀.le.trans hle)] at hcext'
              linarith [ha₀_lt_b₀]
        have hcext_Faη : (a₀ + b₀) / 2 = γ₁ := by
          by_cases hcd0 : c_d = 0
          · have hFη_eq : F_η = Fa_η := by ext x; simp [F_η, hcd0]
            rw [← cext_def, ← hFη_eq, hcext]
          · have hsupp_Fη : cdfSupp F_η = {γ₁} ∪ cdfSupp Fa_η := by
              rw [cdfSupp_convexComb (diracCdf_mem_DF γ₁) hFaη_df
                (lt_of_le_of_ne hcd_ico.1 (Ne.symm hcd0)) hcd_ico.2, cdfSupp_diracCdf]
            have hinf_eq : sInf (cdfSupp F_η) = a₀ := by
              have hb_union : Bornology.IsBounded ({γ₁} ∪ cdfSupp Fa_η) := hsupp_Fη ▸ hb_Fη
              rw [hsupp_Fη]
              refine le_antisymm (csInf_le hb_union.bddBelow (Or.inr ha₀_mem))
                (le_csInf (Set.insert_nonempty γ₁ _) ?_)
              rintro x (rfl | hx)
              · exact hγ₁_bounds.1.le
              · exact csInf_le hb_Faη.bddBelow hx
            have hsup_eq : sSup (cdfSupp F_η) = b₀ := by
              have hb_union : Bornology.IsBounded ({γ₁} ∪ cdfSupp Fa_η) := hsupp_Fη ▸ hb_Fη
              rw [hsupp_Fη]
              refine le_antisymm (csSup_le (Set.insert_nonempty γ₁ _) ?_)
                (le_csSup hb_union.bddAbove (Or.inr hb₀_mem))
              rintro x (rfl | hx)
              · exact hγ₁_bounds.2.le
              · exact le_csSup hb_Faη.bddAbove hx
            rw [← hinf_eq, ← hsup_eq, ← cext_def, hcext]
        have hb₀_tail0 : ∫ u in Icc b₀ r, p u = 0 := by
          have hioc0 : cdfMeasure Fa_η (Ioc b₀ r) = 0 := by
            refine measure_mono_null (fun x hx ↦ ?_) (cdfMeasure_compl_cdfSupp hFaη_df)
            intro hx_supp
            exact not_lt.mpr (le_csSup hb_Faη.bddAbove hx_supp) hx.1
          obtain ⟨_, hFaη_meas⟩ := mem_DFabs_of_density
            (fun x ↦ mul_nonneg (inv_nonneg.mpr hc_pos.le)
              (indicator_nonneg (fun u _ ↦ hp_nn u) x))
            ((hp_int.indicator measurableSet_Icc).const_mul (∫ v in Icc (-r) r, p v)⁻¹)
            (by simp only [integral_const_mul, integral_indicator measurableSet_Icc];
                exact inv_mul_cancel₀ hc_pos.ne')
            (fun _ ↦ rfl)
          rw [hFaη_meas, withDensity_apply _ measurableSet_Ioc,
            ← ofReal_integral_eq_lintegral_ofReal
              ((hp_int.indicator measurableSet_Icc).const_mul _).integrableOn
              (ae_of_all _ fun x ↦ mul_nonneg (inv_nonneg.mpr hc_pos.le)
                (indicator_nonneg (fun u _ ↦ hp_nn u) x)),
            ENNReal.ofReal_eq_zero] at hioc0
          have hint_ioc0 : ∫ u in Ioc b₀ r, p u = 0 := by
            have hnonneg : 0 ≤ ∫ u in Ioc b₀ r, p u := setIntegral_nonneg measurableSet_Ioc
              (fun u _ ↦ hp_nn u)
            have hle0 : (∫ v in Icc (-r) r, p v)⁻¹ * ∫ u in Ioc b₀ r, p u ≤ 0 := by
              have heq : (∫ u in Ioc b₀ r, (∫ v in Icc (-r) r, p v)⁻¹ *
                  indicator (Icc (-r) r) p u) =
                  (∫ v in Icc (-r) r, p v)⁻¹ * ∫ u in Ioc b₀ r, p u := by
                rw [integral_const_mul]
                congr 1
                refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
                have hmem_icc : u ∈ Icc (-r) r :=
                  mem_Icc.mpr ⟨by linarith [hγ₁_bounds.1, ha₀_ge, hu.1], hu.2⟩
                rw [indicator_of_mem hmem_icc]
              linarith
            exact le_antisymm
              (nonpos_of_mul_nonpos_right hle0 (inv_pos.mpr hc_pos)) hnonneg
          rwa [integral_Icc_eq_integral_Ioc]
        have hFa_cont : Continuous F_a := (mem_DFcont_iff.mp (DFabs_subset_DFcont hFa_abs)).2
        have hg_cont : Continuous (fun t : ℝ ↦ F_a r - F_a t) := continuous_const.sub hFa_cont
        have hg_b₀ : F_a r - F_a b₀ = 0 := by
          have hsdiff : Iic r \ Iic b₀ = Ioc b₀ r := by ext x; simp
          rw [hFa_p r, hFa_p b₀, ← setIntegral_sdiff measurableSet_Iic
            hp_int.integrableOn (Iic_subset_Iic.mpr hb₀_le), hsdiff,
            ← integral_Icc_eq_integral_Ioc, hb₀_tail0]
        obtain ⟨δ_r, hδr_pos, hδr_lt⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt η hη_pos
        let r_hat : ℝ := max ((γ₁ + b₀) / 2) (b₀ - δ_r / 2)
        have hrhat_gt_γ₁ : γ₁ < r_hat :=
          lt_of_lt_of_le (by linarith [hγ₁_bounds.2]) (le_max_left _ _)
        have hrhat_lt_b₀ : r_hat < b₀ := max_lt (by linarith [hγ₁_bounds.2]) (by linarith)
        have hrhat_tail : ∫ u in Icc r_hat r, p u < η := by
          have hdist : dist r_hat b₀ < δ_r := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hrhat_lt_b₀), neg_sub]
            linarith [le_max_right ((γ₁ + b₀) / 2) (b₀ - δ_r / 2)]
          have hval := hδr_lt hdist
          have hsdiff : Iic r \ Iic r_hat = Ioc r_hat r := by ext x; simp
          have hdiff_eq : F_a r - F_a r_hat = ∫ u in Icc r_hat r, p u := by
            rw [hFa_p r, hFa_p r_hat, ← setIntegral_sdiff measurableSet_Iic
              hp_int.integrableOn (Iic_subset_Iic.mpr (hrhat_lt_b₀.le.trans hb₀_le)), hsdiff,
              ← integral_Icc_eq_integral_Ioc]
          rw [hg_b₀, Real.dist_eq, sub_zero, hdiff_eq,
            abs_of_nonneg (setIntegral_nonneg measurableSet_Icc fun u _ ↦ hp_nn u)] at hval
          exact hval
        have hc_split : (∫ u in Icc (-r) r, p u) =
            (∫ u in Icc (-r) r_hat, p u) + ∫ u in Icc r_hat r, p u := by
          have hunion : Icc (-r) r_hat ∪ Ioc r_hat r = Icc (-r) r :=
            Icc_union_Ioc_eq_Icc (by linarith [hγ₁_bounds.1, ha₀_ge])
              (hrhat_lt_b₀.le.trans hb₀_le)
          have hdisj : Disjoint (Icc (-r) r_hat) (Ioc r_hat r) :=
            Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt.mpr hx1.2 hx2.1
          rw [← hunion, setIntegral_union hdisj measurableSet_Ioc
            hp_int.integrableOn hp_int.integrableOn]
          congr 1
          exact (integral_Icc_eq_integral_Ioc).symm
        have hc_hat_gt : 1 - 2 * η < ∫ u in Icc (-r) r_hat, p u := by linarith
        have hc_hat_pos : 0 < ∫ u in Icc (-r) r_hat, p u := by linarith
        obtain ⟨hFah_on, hFah_supp, hb_Fah, _, hFah_tv, hFah_pos_iff⟩ :=
          trunc_density_props hFa_suppS hp_meas hp_nn hp_int hp_one hFa_p
            (by linarith [hγ₁_bounds.1, ha₀_ge]) hc_hat_pos
        let Fa_hat : ℝ → ℝ := fun x ↦
          ∫ u in Iic x, (∫ v in Icc (-r) r_hat, p v)⁻¹ * indicator (Icc (-r) r_hat) p u
        have hFah_df : Fa_hat ∈ DF := (mem_DFabs_iff.mp (mem_DFabsOn_iff.mp hFah_on).1).1
        let F_hat : ℝ → ℝ := fun x ↦ c_d * diracCdf γ₁ x + (1 - c_d) * Fa_hat x
        have hFh_df : F_hat ∈ DF := convexComb_mem_DF (diracCdf_mem_DF γ₁) hFah_df hc_d
        have hb_Fh : Bornology.IsBounded (cdfSupp F_hat) := by
          by_cases hcd0 : c_d = 0
          · have hFh_eq : F_hat = Fa_hat := by ext x; simp [F_hat, hcd0]
            exact hFh_eq ▸ hb_Fah
          · rw [cdfSupp_convexComb (diracCdf_mem_DF γ₁) hFah_df
              (lt_of_le_of_ne hcd_ico.1 (Ne.symm hcd0)) hcd_ico.2, cdfSupp_diracCdf]
            exact Bornology.isBounded_singleton.union hb_Fah
        let δ_x : ℝ := min ((r_hat - a₀) / 2) ((b₀ - r_hat) / 2)
        have hδx_pos : 0 < δ_x := lt_min (by linarith [hγ₁_bounds.1]) (by linarith)
        have hFah_at_aδ : 0 < Fa_hat (a₀ + δ_x) := by
          rw [hFah_pos_iff (a₀ + δ_x)
            (by linarith [min_le_left ((r_hat - a₀) / 2) ((b₀ - r_hat) / 2)])]
          have hFaη_pos : 0 < Fa_η (a₀ + δ_x) := by
            have hdiff : 0 < Fa_η (a₀ + δ_x) - Fa_η (a₀ - δ_x) :=
              (mem_cdfSupp_iff.mp ha₀_mem) δ_x hδx_pos
            have hnn : 0 ≤ Fa_η (a₀ - δ_x) := (mem_DF_iff.mp hFaη_df).nonneg _
            linarith
          have hiff_Faη := (trunc_density_props hFa_suppS hp_meas hp_nn hp_int hp_one hFa_p
            (by linarith) hc_pos).2.2.2.2.2 (a₀ + δ_x)
            (by linarith [min_le_left ((r_hat - a₀) / 2) ((b₀ - r_hat) / 2), hrhat_lt_b₀, hb₀_le])
          exact hiff_Faη.mp hFaη_pos
        have hsupp_le_aδ : ∃ y ∈ cdfSupp Fa_hat, y ≤ a₀ + δ_x := by
          by_contra hno
          push Not at hno
          have hnull : cdfMeasure Fa_hat (Iic (a₀ + δ_x)) = 0 :=
            measure_mono_null (s := Iic (a₀ + δ_x)) (t := (cdfSupp Fa_hat)ᶜ)
              (fun y hy hy_supp ↦ not_le.mpr (hno y hy_supp) (mem_Iic.mp hy))
              (cdfMeasure_compl_cdfSupp hFah_df)
          have hval0 : Fa_hat (a₀ + δ_x) = 0 := by
            rw [apply_eq_cdfMeasure_real_Iic hFah_df, measureReal_def, hnull, ENNReal.toReal_zero]
          linarith
        obtain ⟨y₀, hy₀_supp, hy₀_le⟩ := hsupp_le_aδ
        have hinf_Fah : sInf (cdfSupp Fa_hat) ≤ a₀ + δ_x :=
          (csInf_le hb_Fah.bddBelow hy₀_supp).trans hy₀_le
        have hsup_Fah : sSup (cdfSupp Fa_hat) ≤ r_hat :=
          csSup_le (cdfSupp_nonempty hFah_df) fun y hy ↦ (hFah_supp hy).2.2
        have hcext_Fh_ne : cext F_hat ≠ γ₁ := by
          have hinf_Fh : sInf (cdfSupp F_hat) ≤ a₀ + δ_x := by
            by_cases hcd0 : c_d = 0
            · have hFh_eq : F_hat = Fa_hat := by ext x; simp [F_hat, hcd0]
              exact hFh_eq ▸ hinf_Fah
            · have hsupp_Fh : cdfSupp F_hat = {γ₁} ∪ cdfSupp Fa_hat := by
                rw [cdfSupp_convexComb (diracCdf_mem_DF γ₁) hFah_df
                  (lt_of_le_of_ne hcd_ico.1 (Ne.symm hcd0)) hcd_ico.2, cdfSupp_diracCdf]
              have hb_union : Bornology.IsBounded ({γ₁} ∪ cdfSupp Fa_hat) := hsupp_Fh ▸ hb_Fh
              rw [hsupp_Fh]
              exact (csInf_le hb_union.bddBelow (Or.inr hy₀_supp)).trans hy₀_le
          have hsup_Fh : sSup (cdfSupp F_hat) ≤ r_hat := by
            by_cases hcd0 : c_d = 0
            · have hFh_eq : F_hat = Fa_hat := by ext x; simp [F_hat, hcd0]
              exact hFh_eq ▸ hsup_Fah
            · have hsupp_Fh : cdfSupp F_hat = {γ₁} ∪ cdfSupp Fa_hat := by
                rw [cdfSupp_convexComb (diracCdf_mem_DF γ₁) hFah_df
                  (lt_of_le_of_ne hcd_ico.1 (Ne.symm hcd0)) hcd_ico.2, cdfSupp_diracCdf]
              rw [hsupp_Fh]
              refine csSup_le (Set.insert_nonempty γ₁ _) ?_
              rintro y (rfl | hy)
              · exact hrhat_gt_γ₁.le
              · exact (hFah_supp hy).2.2
          rw [cext_def]
          have hδx_le2 : δ_x ≤ (b₀ - r_hat) / 2 := min_le_right _ _
          linarith [hcext_Faη]
        obtain ⟨_, hlm⟩ := lm_key hFh_df hb_Fh (fun _ ↦ hcext_Fh_ne.symm)
        obtain ⟨δ, hδ, hδ_ne⟩ := hlm ⟨hη_pos, hη_le_quarter.trans (by norm_num)⟩
        have hδ_ioo : δ ∈ Ioo (0 : ℝ) 1 :=
          ⟨hδ.1, hδ.2.trans_le (hη_le_quarter.trans (by norm_num))⟩
        let F_circ : ℝ → ℝ := fun x ↦ δ * diracCdf γ₁ x + (1 - δ) * F_hat x
        have hFcirc_rid : F_circ ∈ RIDmixDiscAbsOn L S :=
          mix_point_mass_mem_RIDmixDiscAbsOn hL_lat hγ₁L hdir_on hFah_on hcd_ico hδ_ioo
            hδ_ne (hdisc_nonvanish hδ_ioo)
        have hF_Fh_tv : totalVar (F - F_hat) < 4 * η := by
          have hsplit : F - F_hat = (1 - c_d) • (F_a - Fa_hat) := by
            ext x; dsimp only [F_hat, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            rw [hF_eq x, hFd_eq]; ring
          rw [hsplit, totalVar_smul, abs_of_nonneg (sub_nonneg.mpr hcd_ico.2.le)]
          have h1mc_le : 1 - c_d ≤ 1 := by linarith [hcd_ico.1]
          calc (1 - c_d) * totalVar (F_a - Fa_hat)
              ≤ 1 * (2 * (1 - ∫ u in Icc (-r) r_hat, p u)) :=
                mul_le_mul h1mc_le hFah_tv (totalVar_nonneg _) zero_le_one
            _ < 4 * η := by linarith
        have hFcirc_df : F_circ ∈ DF :=
          convexComb_mem_DF (diracCdf_mem_DF γ₁) hFh_df ⟨hδ_ioo.1.le, hδ_ioo.2.le⟩
        have hFh_Fcirc_tv : totalVar (F_hat - F_circ) < 2 * η := by
          have hsplit : F_hat - F_circ = δ • (F_hat - diracCdf γ₁) := by
            ext x; dsimp only [F_circ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [hsplit, totalVar_smul, abs_of_pos hδ.1]
          have hle2 : totalVar (F_hat - diracCdf γ₁) ≤ 2 := by
            calc totalVar (F_hat - diracCdf γ₁)
                ≤ totalVar F_hat + totalVar (diracCdf γ₁) :=
                  totalVar_sub_le (boundedVariationOn_of_mem_DF hFh_df)
                    (boundedVariationOn_of_mem_DF (diracCdf_mem_DF γ₁))
              _ = 1 + 1 := by
                  rw [totalVar_of_mem_DF hFh_df, totalVar_of_mem_DF (diracCdf_mem_DF γ₁)]
              _ = 2 := by norm_num
          nlinarith [hδ.1, hδ.2]
        have htot : totalVar (F_circ - F) < ε := by
          rw [totalVar_sub_comm]
          calc totalVar (F - F_circ)
              ≤ totalVar (F - F_hat) + totalVar (F_hat - F_circ) :=
                totalVar_triangle
                  (BoundedVariationOn.sub (boundedVariationOn_of_mem_DF hF_df)
                    (boundedVariationOn_of_mem_DF hFh_df))
                  (BoundedVariationOn.sub (boundedVariationOn_of_mem_DF hFh_df)
                    (boundedVariationOn_of_mem_DF hFcirc_df))
            _ < 4 * η + 2 * η := add_lt_add hF_Fh_tv hFh_Fcirc_tv
            _ = 6 * η := by ring
            _ < ε := hη_lt_ε
        exact ⟨F_circ, hFcirc_rid, htot⟩

/-- **Denseness in variation for lattice-plus-absolutely-continuous mixtures**: `RIDmixLatAbs` is
dense in variation in `mixClass DFdiscLat DFabs`. -/
theorem co_th_Mixdabs : DenseInVariation RIDmixLatAbs (mixClass DFdiscLat DFabs) := by
  rw [denseInVariation_def]
  intro F hF ε hε
  obtain ⟨c_d, hc_d, F_d, hFd, F_a, hFa, hF_eq⟩ := mem_mixClass_iff.mp hF
  obtain ⟨hFd_disc, a, b, hb, hsub⟩ := mem_DFdiscLat_iff.mp hFd
  let L : Set ℝ := {x : ℝ | ∃ k : ℤ, x = a + b * (k : ℝ)}
  have hL_ne : L.Nonempty := ⟨a, 0, by simp⟩
  have hL_lat : IsLatticeSubset L := isLatticeSubset_iff.mpr ⟨a, b, hb, Subset.rfl⟩
  have hFd_on : F_d ∈ DFdiscOn L := mem_DFdiscOn_iff.mpr ⟨hFd_disc, hsub⟩
  have hFa_on : F_a ∈ DFabsOn univ := DFabsOn_univ.symm ▸ hFa
  have hS_ne : (DFabsOn univ).Nonempty := ⟨F_a, hFa_on⟩
  have hF_on : F ∈ mixClass (DFdiscOn L) (DFabsOn univ) :=
    mem_mixClass_iff.mpr ⟨c_d, hc_d, F_d, hFd_on, F_a, hFa_on, hF_eq⟩
  obtain ⟨G, hG_on, hG_tv⟩ :=
    (denseInVariation_def _ _).mp (th_Mixdabs hS_ne hL_ne hL_lat) F hF_on ε hε
  exact ⟨G, RIDmixDiscAbsOn_subset_RIDmixLatAbs hL_lat hG_on, hG_tv⟩

end Papers.arxiv_2510_24219
