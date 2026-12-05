module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianhong Zhao, "A finite dimensional trace
   formula", arXiv:2505.14947 (v1), https://arxiv.org/abs/2505.14947. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Papers.arxiv_2505_14947.Defs
public import Papers.arxiv_2505_14947.EigenvalueSpeed
public import Papers.arxiv_2505_14947.LocalPoissonLimits

import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff

/-!
# Unweighted Finite-Dimensional Trace Formula and Compact-Support Weighted Limit

This module proves:

* finiteness of the zero set of `spectralDet U` on any compact interval under `HasSimpleUnitZeros`
  (`finite_zeros_Icc_of_hasSimpleUnitZeros`);
* the Abel–Poisson limit and exact trace formula for compactly supported test functions
  (`tendsto_weightedTrace_abelPoisson_hasCompactSupport`,
  `weightedTraceFormula_hasCompactSupport`), without requiring global RHS point-mass summability;
* general polynomial-growth / nonnegative-weight bridges from Fourier-trace summability to
  tempered-distribution equality (`summable_of_poly_growth_Icc`,
  `traceFormula_of_summable_rhs`, `traceFormula_of_nonneg_weight`);
* automatic polynomial-growth and absolute summability of the unweighted point-mass series on
  `𝓢(ℝ, ℂ)` from Fourier-trace summability (`summable_inv_speed_mul_of_forall_summable`);
* Theorem 2.2 of Tianhong Zhao, *A finite dimensional trace formula* (`arXiv:2505.14947v1`):
  the unweighted trace formula in `𝓢'(ℝ, ℂ)` (`theorem_2_2_unweighted_trace_formula`) together
  with the Abel–Poisson eigenvalue spectral-kernel form
  (`theorem_2_2_abelPoisson_eigenvalue_limit`).

## Main declarations

* `Papers.«arxiv-2505.14947».finite_zeros_Icc_of_hasSimpleUnitZeros`
* `Papers.«arxiv-2505.14947».tendsto_weightedTrace_abelPoisson_hasCompactSupport`
* `Papers.«arxiv-2505.14947».weightedTraceFormula_hasCompactSupport`
* `Papers.«arxiv-2505.14947».summable_of_poly_growth_Icc`
* `Papers.«arxiv-2505.14947».traceFormula_of_summable_rhs`
* `Papers.«arxiv-2505.14947».traceFormula_of_nonneg_weight`
* `Papers.«arxiv-2505.14947».fixedRayleigh_one_eq_one_of_simple`
* `Papers.«arxiv-2505.14947».summable_inv_speed_mul_of_forall_summable`
* `Papers.«arxiv-2505.14947».theorem_2_2_unweighted_trace_formula`
* `Papers.«arxiv-2505.14947».poissonKernelOfRoots`
* `Papers.«arxiv-2505.14947».theorem_2_2_abelPoisson_eigenvalue_limit`

## Source correspondence

* `document.tex` (`arXiv:2505.14947v1`):
  - Section 2, Theorem 2.2 (lines 140–171): `summable_inv_speed_mul_of_forall_summable`,
    `theorem_2_2_unweighted_trace_formula`, `theorem_2_2_abelPoisson_eigenvalue_limit`.
  - Section 2, Abel–Poisson limit step for compactly supported tests (lines 151–171, 193–200):
    `tendsto_weightedTrace_abelPoisson_hasCompactSupport`, `weightedTraceFormula_hasCompactSupport`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Real SchwartzMap Set Topology
open scoped ContDiff InnerProductSpace Matrix

namespace Papers.arxiv_2505_14947

/-! ### Compact-Support Weighted Trace Formula -/

section CompactSupportTraceFormula

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Under `HasSimpleUnitZeros`, a smooth unitary matrix family `U` has only finitely many
solutions to `spectralDet U k = 0` in any compact interval `[a, b]`. -/
theorem finite_zeros_Icc_of_hasSimpleUnitZeros {U : ℝ → Matrix n n ℂ}
    (hUsmooth : open scoped Matrix.Norms.Elementwise in ContDiff ℝ ∞ U)
    (hU : ∀ k : ℝ, U k ∈ Matrix.unitaryGroup n ℂ)
    (hsimple : HasSimpleUnitZeros U) (a b : ℝ) :
    {k : ℝ | k ∈ Set.Icc a b ∧ spectralDet U k = 0}.Finite := by
  by_contra hinf
  obtain ⟨k₀, ⟨_, hacc⟩⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc
    fun _ hx ↦ hx.1
  have hcont_det : Continuous (spectralDet U) := by
    have h1 : spectralDet U = fun k : ℝ ↦ (U k - 1).det := funext fun k ↦ spectralDet_def U k
    rw [h1]
    open scoped Matrix.Norms.Elementwise in
    exact (hUsmooth.continuous.sub continuous_const).matrix_det
  have hdet0 : spectralDet U k₀ = 0 := by
    rw [accPt_iff_frequently_nhdsNE] at hacc
    exact tendsto_nhds_unique_of_frequently_eq hcont_det.continuousAt.tendsto
      tendsto_const_nhds ((hacc.filter_mono nhdsWithin_le_nhds).mono fun k hk ↦ hk.2)
  have hderiv0 := (hasSimpleUnitZeros_iff U).mp hsimple k₀ hdet0
  obtain ⟨δ, hδ_pos, huniq, _⟩ := exists_pos_tendsto_abelPoisson_integral_simple_zero
    (A := fun _ ↦ 1) (open scoped Matrix.Norms.Elementwise in hUsmooth.contDiffAt) hU
    (.of_forall fun _ ↦ continuousAt_const) hdet0 hderiv0
  rw [accPt_iff_frequently_nhdsNE] at hacc
  obtain ⟨k₁, hk₁_mem, hk₁_ne⟩ :=
    ((hacc.and_eventually (nhdsWithin_le_nhds (Metric.ball_mem_nhds k₀ hδ_pos))).and_eventually
      self_mem_nhdsWithin).exists
  have hlt : |k₁ - k₀| < δ := by simpa [Real.dist_eq] using hk₁_mem.2
  rw [abs_lt] at hlt
  have hk₁_icc : k₁ ∈ Set.Icc (k₀ - δ) (k₀ + δ) := ⟨by linarith [hlt.1], by linarith [hlt.2]⟩
  exact hk₁_ne ((huniq k₁ hk₁_icc).mp hk₁_mem.1.2)

private lemma tendsto_abelPoisson_interval_aux
    {U A : ℝ → Matrix n n ℂ}
    (hUc : open scoped Matrix.Norms.Elementwise in ContDiff ℝ ∞ U)
    (hU : ∀ k : ℝ, U k ∈ Matrix.unitaryGroup n ℂ)
    (hsimple : HasSimpleUnitZeros U)
    (hAc : Continuous A) :
    ∀ (N : ℕ) {c d : ℝ}, c ≤ d →
      spectralDet U c ≠ 0 → spectralDet U d ≠ 0 →
      (finite_zeros_Icc_of_hasSimpleUnitZeros hUc hU hsimple c d).toFinset.card ≤ N →
      ∀ (g : ℝ → ℂ), ContinuousOn g (Set.Icc c d) →
        Tendsto (fun t : ℝ ↦ (1 / (2 * Real.pi : ℂ)) *
          ∫ k in c..d, (∑' m : ℤ, (t ^ m.natAbs : ℂ) * (U k ^ m * A k).trace) * g k)
          (𝓝[<] 1)
          (𝓝 (∑ k₀ ∈ (finite_zeros_Icc_of_hasSimpleUnitZeros hUc hU hsimple c d).toFinset,
            (fixedRayleigh (U k₀) (A k₀) / (‖eigenvalueSpeed U k₀‖ : ℂ)) * g k₀)) := by
  intro N
  induction N with
  | zero =>
    intro c d hcd _ _ hcard g hg
    have hZ_empty : (finite_zeros_Icc_of_hasSimpleUnitZeros hUc hU hsimple c d).toFinset = ∅ :=
      Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    have hno : ∀ k ∈ Set.Icc c d, spectralDet U k ≠ 0 := fun k hk h0 ↦ by
      have hk_mem : k ∈ (finite_zeros_Icc_of_hasSimpleUnitZeros hUc hU hsimple c d).toFinset :=
        (Set.Finite.mem_toFinset _).mpr ⟨hk, h0⟩
      rw [hZ_empty] at hk_mem
      exact (Finset.notMem_empty k hk_mem).elim
    rw [hZ_empty, Finset.sum_empty]
    have hUc_cont : Continuous U := by open scoped Matrix.Norms.Elementwise in exact hUc.continuous
    exact tendsto_abelPoisson_integral_zero_of_no_zero hcd hUc_cont.continuousOn
      (fun k _ ↦ hU k) hAc.continuousOn hg hno
  | succ N ih =>
    intro c d hcd hdet_c hdet_d hcard g hg
    let Zcd := (finite_zeros_Icc_of_hasSimpleUnitZeros hUc hU hsimple c d).toFinset
    by_cases hne : Zcd.Nonempty
    · let k₀ : ℝ := Zcd.min' hne
      have hk₀_mem : k₀ ∈ Zcd := Finset.min'_mem Zcd hne
      have hk₀_spec : k₀ ∈ Set.Icc c d ∧ spectralDet U k₀ = 0 :=
        (Set.Finite.mem_toFinset _).mp hk₀_mem
      have hck₀ : c < k₀ := lt_of_le_of_ne hk₀_spec.1.1 fun h ↦ hdet_c (h ▸ hk₀_spec.2)
      have hk₀d : k₀ < d := lt_of_le_of_ne hk₀_spec.1.2 fun h ↦ hdet_d (h.symm ▸ hk₀_spec.2)
      have hderiv0 : deriv (spectralDet U) k₀ ≠ 0 :=
        (hasSimpleUnitZeros_iff U).mp hsimple k₀ hk₀_spec.2
      obtain ⟨δ, hδ_pos, huniq, hlocal⟩ := exists_pos_tendsto_abelPoisson_integral_simple_zero
        (open scoped Matrix.Norms.Elementwise in hUc.contDiffAt) hU
        (.of_forall fun _ ↦ hAc.continuousAt) hk₀_spec.2 hderiv0
      let a' : ℝ := max c (k₀ - δ / 2)
      let b' : ℝ := min (k₀ + δ / 2) ((k₀ + d) / 2)
      have ha'_ge : k₀ - δ ≤ a' := le_max_of_le_right (by linarith)
      have hca' : c ≤ a' := le_max_left _ _
      have ha'k₀ : a' < k₀ := max_lt hck₀ (by linarith)
      have hk₀b' : k₀ < b' := lt_min (by linarith) (by linarith)
      have hb'_le : b' ≤ k₀ + δ := (min_le_left _ _).trans (by linarith)
      have hb'd : b' ≤ d := (min_le_right _ _).trans (by linarith)
      have ha'_icc : a' ∈ Set.Icc (k₀ - δ) (k₀ + δ) := ⟨ha'_ge, by linarith⟩
      have hb'_icc : b' ∈ Set.Icc (k₀ - δ) (k₀ + δ) := ⟨by linarith, hb'_le⟩
      have hdet_a' : spectralDet U a' ≠ 0 := fun h0 ↦
        ha'k₀.ne ((huniq a' ha'_icc).mp h0)
      have hdet_b' : spectralDet U b' ≠ 0 := fun h0 ↦
        hk₀b'.ne' ((huniq b' hb'_icc).mp h0)
      have hno_left : ∀ k ∈ Set.Icc c a', spectralDet U k ≠ 0 := fun k hk h0 ↦ by
        have hk_mem : k ∈ Zcd := (Set.Finite.mem_toFinset _).mpr
          ⟨⟨hk.1, hk.2.trans (ha'k₀.le.trans hk₀d.le)⟩, h0⟩
        have hle := Finset.min'_le Zcd k hk_mem
        linarith [hk.2, ha'k₀]
      have hUc_cont : Continuous U := by
        open scoped Matrix.Norms.Elementwise in exact hUc.continuous
      have hlim_left := tendsto_abelPoisson_integral_zero_of_no_zero hca'
        hUc_cont.continuousOn (fun k _ ↦ hU k) hAc.continuousOn
        (hg.mono (Set.Icc_subset_Icc_right (ha'k₀.le.trans hk₀d.le))) hno_left
      have hlim_mid := hlocal ha'_ge ha'k₀ hk₀b' hb'_le
        (hg.mono (Set.Icc_subset_Icc hca' hb'd))
      let Zbd := (finite_zeros_Icc_of_hasSimpleUnitZeros hUc hU hsimple b' d).toFinset
      have hZbd_eq : Zbd = Zcd.erase k₀ := by
        ext z
        simp only [Zbd, Zcd, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_erase]
        constructor
        · rintro ⟨⟨hz1, hz2⟩, hz0⟩
          exact ⟨by linarith, ⟨⟨(hca'.trans ha'k₀.le |>.trans hk₀b'.le).trans hz1, hz2⟩, hz0⟩⟩
        · rintro ⟨hzne, ⟨⟨hz1, hz2⟩, hz0⟩⟩
          have hz_ge : k₀ < z := lt_of_le_of_ne (Finset.min'_le Zcd z
            ((Set.Finite.mem_toFinset _).mpr ⟨⟨hz1, hz2⟩, hz0⟩)) (Ne.symm hzne)
          by_contra hnot
          have hz_lt : z < b' := lt_of_not_ge fun hle ↦ hnot ⟨⟨hle, hz2⟩, hz0⟩
          have hz_icc : z ∈ Set.Icc (k₀ - δ) (k₀ + δ) := ⟨by linarith, hz_lt.le.trans hb'_le⟩
          exact hzne ((huniq z hz_icc).mp hz0)
      have hcard_bd : Zbd.card ≤ N := by
        have hlt : Zbd.card < Zcd.card := by
          rw [hZbd_eq]; exact Finset.card_erase_lt_of_mem hk₀_mem
        change Zcd.card ≤ N + 1 at hcard
        omega
      have hlim_right := ih hb'd hdet_b' hdet_d hcard_bd g
        (hg.mono (Set.Icc_subset_Icc_left (hca'.trans (ha'k₀.le.trans hk₀b'.le))))
      have hsum_target :
          0 + (fixedRayleigh (U k₀) (A k₀) / (‖eigenvalueSpeed U k₀‖ : ℂ)) * g k₀ +
            ∑ z ∈ Zbd, (fixedRayleigh (U z) (A z) / (‖eigenvalueSpeed U z‖ : ℂ)) * g z =
          ∑ z ∈ Zcd, (fixedRayleigh (U z) (A z) / (‖eigenvalueSpeed U z‖ : ℂ)) * g z := by
        rw [zero_add, hZbd_eq]
        exact Finset.add_sum_erase Zcd
          (fun z ↦ (fixedRayleigh (U z) (A z) / (‖eigenvalueSpeed U z‖ : ℂ)) * g z) hk₀_mem
      rw [← hsum_target]
      refine ((hlim_left.add hlim_mid).add hlim_right).congr' ?_
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht
      have ht_abs : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩
      obtain ⟨Mcd, hMcd⟩ := open scoped Matrix.Norms.Elementwise in
        isCompact_Icc.exists_bound_of_continuousOn
          (hAc.continuousOn : ContinuousOn A (Set.Icc c d))
      have hMcd_nn : 0 ≤ Mcd := open scoped Matrix.Norms.Elementwise in
        (norm_nonneg (A c)).trans (hMcd c ⟨le_rfl, hcd⟩)
      have htsum_cont : ContinuousOn
          (fun k : ℝ ↦ (∑' m : ℤ, (t ^ m.natAbs : ℂ) * (U k ^ m * A k).trace) * g k)
          (Set.Icc c d) := by
        refine (continuousOn_tsum
          (u := fun m : ℤ ↦ |t| ^ m.natAbs * ((Fintype.card n : ℝ) ^ 2 * Mcd))
          (fun m ↦ continuousOn_const.mul
            (((continuous_zpow_unitary hUc_cont hU m).matrix_mul hAc).matrix_trace.continuousOn))
          ((summable_abs_pow_natAbs ht_abs).mul_right _) fun m k hk ↦ ?_).mul hg
        have hAentry : ∀ i j : n, ‖A k i j‖ ≤ Mcd := by
          open scoped Matrix.Norms.Elementwise in exact (Matrix.norm_le_iff hMcd_nn).mp (hMcd k hk)
        change ‖(t ^ m.natAbs : ℂ) * (U k ^ m * A k).trace‖ ≤ _
        rw [norm_mul, norm_pow, Complex.norm_real]
        exact mul_le_mul_of_nonneg_left
          (norm_trace_zpow_mul_le_at (hU k) hMcd_nn hAentry m) (by positivity)
      have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((htsum_cont.mono (Set.Icc_subset_Icc_right
          (ha'k₀.le.trans hk₀d.le))).intervalIntegrable_of_Icc hca')
        ((htsum_cont.mono (Set.Icc_subset_Icc hca' hb'd)).intervalIntegrable_of_Icc
          (ha'k₀.le.trans hk₀b'.le))
      have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((htsum_cont.mono (Set.Icc_subset_Icc_right hb'd)).intervalIntegrable_of_Icc
          (hca'.trans (ha'k₀.le.trans hk₀b'.le)))
        ((htsum_cont.mono (Set.Icc_subset_Icc_left
          (hca'.trans (ha'k₀.le.trans hk₀b'.le)))).intervalIntegrable_of_Icc hb'd)
      rw [← h1] at h2
      rw [← mul_add, ← mul_add, h2]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hno : ∀ k ∈ Set.Icc c d, spectralDet U k ≠ 0 := fun k hk h0 ↦ by
        have hk_mem : k ∈ Zcd := (Set.Finite.mem_toFinset _).mpr ⟨hk, h0⟩
        rw [hne] at hk_mem
        exact (Finset.notMem_empty k hk_mem).elim
      change Tendsto (fun t : ℝ ↦ (1 / (2 * Real.pi : ℂ)) *
          ∫ k in c..d, (∑' m : ℤ, (t ^ m.natAbs : ℂ) * (U k ^ m * A k).trace) * g k)
        (𝓝[<] 1) (𝓝 (∑ k₀ ∈ Zcd, _))
      rw [hne, Finset.sum_empty]
      have hUc_cont : Continuous U := by
        open scoped Matrix.Norms.Elementwise in exact hUc.continuous
      exact tendsto_abelPoisson_integral_zero_of_no_zero hcd hUc_cont.continuousOn
        (fun k _ ↦ hU k) hAc.continuousOn hg hno

/-- Abel–Poisson weighted trace formula for any continuous compactly supported test function `g`
without requiring global Fourier summability. -/
theorem tendsto_weightedTrace_abelPoisson_hasCompactSupport
    {U A : ℝ → Matrix n n ℂ} {g : ℝ → ℂ}
    (hUc : open scoped Matrix.Norms.Elementwise in ContDiff ℝ ∞ U)
    (hU : ∀ k : ℝ, U k ∈ Matrix.unitaryGroup n ℂ)
    (hsimple : HasSimpleUnitZeros U)
    (hAc : Continuous A)
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    ∀ {a b : ℝ}, a < b → tsupport g ⊆ Set.Ioo a b →
      Tendsto (fun t : ℝ ↦ (1 / (2 * Real.pi : ℂ)) *
        ∑' m : ℤ, (t ^ m.natAbs : ℂ) * ∫ k : ℝ, (U k ^ m * A k).trace * g k)
        (𝓝[<] 1)
        (𝓝 (∑ k₀ ∈ (finite_zeros_Icc_of_hasSimpleUnitZeros hUc hU hsimple a b).toFinset,
          (fixedRayleigh (U k₀) (A k₀) / (‖eigenvalueSpeed U k₀‖ : ℂ)) * g k₀)) := by
  intro a b hab htsupp
  have hUc_cont : Continuous U := by open scoped Matrix.Norms.Elementwise in exact hUc.continuous
  have hg_int : Integrable (fun k : ℝ ↦ ‖g k‖) :=
    hg_cont.norm.integrable_of_hasCompactSupport hg_supp.norm
  obtain ⟨MA, hMA⟩ := open scoped Matrix.Norms.Elementwise in
    isCompact_Icc.exists_bound_of_continuousOn
      (hAc.continuousOn : ContinuousOn A (Set.Icc a b))
  have hMA_nn : 0 ≤ MA := open scoped Matrix.Norms.Elementwise in
    (norm_nonneg (A a)).trans (hMA a (left_mem_Icc.mpr hab.le))
  have hswap : ∀ {t : ℝ}, |t| < 1 →
      (1 / (2 * Real.pi : ℂ)) *
        ∑' m : ℤ, (t ^ m.natAbs : ℂ) * ∫ k : ℝ, (U k ^ m * A k).trace * g k =
        (1 / (2 * Real.pi : ℂ)) * ∫ k in a..b,
          (∑' m : ℤ, (t ^ m.natAbs : ℂ) * (U k ^ m * A k).trace) * g k := fun {t} ht ↦ by
    congr 1
    have hAentry : ∀ k : ℝ, g k ≠ 0 → ∀ i j : n, ‖A k i j‖ ≤ MA := fun k hgk ↦ by
      have hk_ab : k ∈ Set.Icc a b := Set.Ioo_subset_Icc_self (htsupp (subset_tsupport g hgk))
      open scoped Matrix.Norms.Elementwise in exact (Matrix.norm_le_iff hMA_nn).mp (hMA k hk_ab)
    rw [tsum_abelPoisson_integral_eq_integral_tsum_of_support hUc_cont hU hAc hg_cont hg_int
      hMA_nn hAentry ht, intervalIntegral.integral_of_le hab.le]
    refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun k hk ↦ ?_).symm
    have hgk0 : g k = 0 := image_eq_zero_of_notMem_tsupport
      fun hmem ↦ hk (Set.Ioo_subset_Ioc_self (htsupp hmem))
    simp [hgk0]
  have hzero_bdy :
      ∀ {c d : ℝ}, a ≤ c → c ≤ d → d ≤ b → tsupport g ⊆ Set.Icc c d →
        ∀ k ∈ (finite_zeros_Icc_of_hasSimpleUnitZeros hUc hU hsimple a b).toFinset,
          k ∉ (finite_zeros_Icc_of_hasSimpleUnitZeros hUc hU hsimple c d).toFinset →
            (fixedRayleigh (U k) (A k) / (‖eigenvalueSpeed U k‖ : ℂ)) * g k = 0 := by
    intro c d _ _ _ hsub_cd k hk hnot
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hk hnot
    have hk_not_supp : k ∉ tsupport g := fun hmem ↦ hnot ⟨hsub_cd hmem, hk.2⟩
    simp [image_eq_zero_of_notMem_tsupport hk_not_supp]
  by_cases hne_supp : (tsupport g).Nonempty
  · obtain ⟨m₁, hm₁_mem, hm₁_min⟩ := hg_supp.isCompact.exists_isMinOn hne_supp continuousOn_id
    obtain ⟨m₂, hm₂_mem, hm₂_max⟩ := hg_supp.isCompact.exists_isMaxOn hne_supp continuousOn_id
    have hm₁_oo := htsupp hm₁_mem
    have hm₂_oo := htsupp hm₂_mem
    let Zab := (finite_zeros_Icc_of_hasSimpleUnitZeros hUc hU hsimple a b).toFinset
    have exists_non_zero_in_Ioo : ∀ {u v : ℝ}, u < v → a ≤ u → v ≤ b →
        ∃ x ∈ Set.Ioo u v, spectralDet U x ≠ 0 := by
      intro u v huv hau hvb
      have hinf : (Set.Ioo u v).Infinite := Set.Ioo_infinite huv
      obtain ⟨x, hx_oo, hx_not⟩ := (hinf.sdiff Zab.finite_toSet).nonempty
      refine ⟨x, hx_oo, fun h0 ↦ hx_not ?_⟩
      exact (Set.Finite.mem_toFinset _).mpr ⟨⟨hau.trans hx_oo.1.le, hx_oo.2.le.trans hvb⟩, h0⟩
    obtain ⟨c, hc_oo, hdet_c⟩ := exists_non_zero_in_Ioo hm₁_oo.1 le_rfl hm₁_oo.2.le
    obtain ⟨d, hd_oo, hdet_d⟩ := exists_non_zero_in_Ioo hm₂_oo.2 hm₂_oo.1.le le_rfl
    have hm₁m₂ : m₁ ≤ m₂ := hm₁_min hm₂_mem
    have hcd : c ≤ d := (hc_oo.2.le.trans hm₁m₂).trans hd_oo.1.le
    have hsub_cd : tsupport g ⊆ Set.Icc c d := fun x hx ↦
      ⟨hc_oo.2.le.trans (hm₁_min hx), (hm₂_max hx).trans hd_oo.1.le⟩
    have hsub_oo : tsupport g ⊆ Set.Ioo c d := fun x hx ↦
      ⟨hc_oo.2.trans_le (hm₁_min hx), (hm₂_max hx).trans_lt hd_oo.1⟩
    have hZcd_sub : (finite_zeros_Icc_of_hasSimpleUnitZeros hUc hU hsimple c d).toFinset ⊆ Zab :=
      fun k hk ↦ by
        simp only [Zab, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hk ⊢
        exact ⟨⟨hc_oo.1.le.trans hk.1.1, hk.1.2.trans hd_oo.2.le⟩, hk.2⟩
    have hsum_eq :
        ∑ k₀ ∈ (finite_zeros_Icc_of_hasSimpleUnitZeros hUc hU hsimple c d).toFinset,
          (fixedRayleigh (U k₀) (A k₀) / (‖eigenvalueSpeed U k₀‖ : ℂ)) * g k₀ =
        ∑ k₀ ∈ Zab, (fixedRayleigh (U k₀) (A k₀) / (‖eigenvalueSpeed U k₀‖ : ℂ)) * g k₀ :=
      Finset.sum_subset hZcd_sub fun k hk hnot ↦
        hzero_bdy hc_oo.1.le hcd hd_oo.2.le hsub_cd k hk hnot
    have hlim := tendsto_abelPoisson_interval_aux hUc hU hsimple hAc _ hcd hdet_c hdet_d le_rfl g
      hg_cont.continuousOn
    rw [hsum_eq] at hlim
    refine hlim.congr' ?_
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht
    have ht_abs : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩
    rw [hswap ht_abs]
    congr 1
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hcd,
      MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun k hk ↦ by
        have hg0 : g k = 0 := image_eq_zero_of_notMem_tsupport fun hs ↦
          hk (Set.Ioo_subset_Ioc_self (hsub_oo hs))
        simp [hg0],
      MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun k hk ↦ by
        have hg0 : g k = 0 := image_eq_zero_of_notMem_tsupport fun hs ↦
          hk (Set.Ioo_subset_Ioc_self (htsupp hs))
        simp [hg0]]
  · rw [Set.not_nonempty_iff_eq_empty] at hne_supp
    have hg0 : ∀ k, g k = 0 := fun k ↦ image_eq_zero_of_notMem_tsupport (by simp [hne_supp])
    simp [hg0]

/-- Exact weighted trace formula for any compactly supported Schwartz test function `g` whose
Fourier trace coefficients are summable at `g`. -/
theorem weightedTraceFormula_hasCompactSupport
    {U A : ℝ → Matrix n n ℂ} {g : 𝓢(ℝ, ℂ)}
    (hUc : open scoped Matrix.Norms.Elementwise in ContDiff ℝ ∞ U)
    (hU : ∀ k : ℝ, U k ∈ Matrix.unitaryGroup n ℂ)
    (hsimple : HasSimpleUnitZeros U)
    (hAc : Continuous A)
    (hAb : IsUniformlyBoundedMatrix A)
    (hg_supp : HasCompactSupport (g : ℝ → ℂ))
    {a b : ℝ} (hab : a < b) (htsupp : tsupport (g : ℝ → ℂ) ⊆ Set.Ioo a b)
    (hsum_g : Summable (fun m : ℤ ↦ weightedTraceDist U A m g)) :
    (1 / (2 * Real.pi : ℂ)) * ∑' m : ℤ, weightedTraceDist U A m g =
      ∑ k₀ ∈ (finite_zeros_Icc_of_hasSimpleUnitZeros hUc hU hsimple a b).toFinset,
        (fixedRayleigh (U k₀) (A k₀) / (‖eigenvalueSpeed U k₀‖ : ℂ)) * g k₀ := by
  have hUc_cont : Continuous U := by open scoped Matrix.Norms.Elementwise in exact hUc.continuous
  have hlim_abel := (tendsto_const_nhds (x := (1 / (2 * Real.pi : ℂ)))).mul
    (tendsto_abelPoisson_tsum_of_summable hsum_g)
  have hlim_int := tendsto_weightedTrace_abelPoisson_hasCompactSupport hUc hU hsimple hAc
    g.continuous hg_supp hab htsupp
  have heq : (fun t : ℝ ↦ (1 / (2 * Real.pi : ℂ)) *
      ∑' m : ℤ, (t ^ m.natAbs : ℂ) * weightedTraceDist U A m g) =
      fun t : ℝ ↦ (1 / (2 * Real.pi : ℂ)) *
        ∑' m : ℤ, (t ^ m.natAbs : ℂ) * ∫ k : ℝ, (U k ^ m * A k).trace * g k := by
    funext t
    congr 1
    exact tsum_congr fun m ↦ by rw [weightedTraceDist_apply hUc_cont hU hAc hAb m g]
  rw [heq] at hlim_abel
  exact tendsto_nhds_unique hlim_abel hlim_int

end CompactSupportTraceFormula

/-! ### General Weighted Trace Bridges (Polynomial Growth and Nonnegative Weights) -/

section WeightedTraceBridges

variable {n : Type*} [Fintype n] [DecidableEq n]

private abbrev bumpCutoff0 : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

private def bumpCutoffC : ℝ → ℂ := fun ξ ↦ (bumpCutoff0 ξ : ℂ)

private lemma contDiff_bumpCutoffC : ContDiff ℝ ∞ bumpCutoffC :=
  Complex.ofRealCLM.contDiff.comp bumpCutoff0.contDiff

private lemma bumpCutoffC_eq_zero_eventually {y : ℝ} (hy : y ∉ closedBall (0 : ℝ) 2) :
    bumpCutoffC =ᶠ[𝓝 y] 0 := by
  have hmem : (closedBall (0 : ℝ) 2)ᶜ ∈ 𝓝 y := isClosed_closedBall.isOpen_compl.mem_nhds hy
  filter_upwards [hmem] with z hz
  have hz_ball : z ∉ ball (0 : ℝ) bumpCutoff0.rOut := fun h ↦ hz (ball_subset_closedBall h)
  have h0 : bumpCutoff0 z = 0 := by
    by_contra hne
    have hsupp : z ∈ Function.support bumpCutoff0 := Function.mem_support.mpr hne
    rw [bumpCutoff0.support_eq] at hsupp
    exact hz_ball hsupp
  simp [bumpCutoffC, h0]

private lemma bumpCutoffC_iteratedDeriv_bound (d : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x : ℝ, ‖iteratedDeriv d bumpCutoffC x‖ ≤ D := by
  have hcont_d : Continuous (iteratedDeriv d bumpCutoffC) :=
    contDiff_bumpCutoffC.continuous_iteratedDeriv d
      (by exact_mod_cast (le_top : (d : ℕ∞) ≤ ⊤))
  obtain ⟨D, hD⟩ :=
    (isCompact_closedBall (0 : ℝ) 2).exists_bound_of_continuousOn hcont_d.continuousOn
  refine ⟨max D 0, le_max_right D 0, fun x ↦ ?_⟩
  by_cases hx : x ∈ closedBall (0 : ℝ) 2
  · exact (hD x hx).trans (le_max_left D 0)
  · rw [(bumpCutoffC_eq_zero_eventually hx).iteratedDeriv_eq d]
    simp [le_max_right D 0]

private lemma temperedDistribution_sum_apply {ι : Type*} (s : Finset ι) (F : ι → 𝓢'(ℝ, ℂ))
    (g : 𝓢(ℝ, ℂ)) : (∑ i ∈ s, F i) g = ∑ i ∈ s, F i g := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg (F a g + ·) ih

private lemma poly_growth_Icc_of_nonneg_weight
    {U A : ℝ → Matrix n n ℂ}
    (hUc : open scoped Matrix.Norms.Elementwise in ContDiff ℝ ∞ U)
    (hU : ∀ k : ℝ, U k ∈ Matrix.unitaryGroup n ℂ)
    (hsimple : HasSimpleUnitZeros U)
    (hAc : Continuous A) (hAb : IsUniformlyBoundedMatrix A)
    {c : ℂ} (w : ℝ → ℝ)
    (hw : ∀ k₀ : ℝ, spectralDet U k₀ = 0 →
      0 ≤ w k₀ ∧ c * (fixedRayleigh (U k₀) (A k₀) / (‖eigenvalueSpeed U k₀‖ : ℂ)) = (w k₀ : ℂ))
    (hsum : ∀ g : 𝓢(ℝ, ℂ), Summable (fun m : ℤ ↦ weightedTraceDist U A m g)) :
    ∃ (S : 𝓢'(ℝ, ℂ)) (C : ℝ) (K : ℕ), 0 ≤ C ∧
      HasSum (fun m : ℤ ↦ (c / (2 * Real.pi : ℂ)) • weightedTraceDist U A m) S ∧
      (∀ g : 𝓢(ℝ, ℂ), S g = (c / (2 * Real.pi : ℂ)) * ∑' m : ℤ, weightedTraceDist U A m g) ∧
      ∀ m : ℤ,
        ∑ k₀ ∈ (finite_zeros_Icc_of_hasSimpleUnitZeros hUc hU hsimple
          ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)).toFinset,
          w k₀ ≤ C * (1 + |(m : ℝ)|) ^ K := by
  obtain ⟨S, hS_sum, hS_apply⟩ := exists_hasSum_temperedDistribution_of_forall_summable
    (fun m : ℤ ↦ (c / (2 * Real.pi : ℂ)) • weightedTraceDist U A m)
    fun g ↦ by
      have hg := (hsum g).mul_left (c / (2 * Real.pi : ℂ))
      have heq : (fun m : ℤ ↦ ((c / (2 * Real.pi : ℂ)) • weightedTraceDist U A m) g) =
          fun m : ℤ ↦ (c / (2 * Real.pi : ℂ)) * weightedTraceDist U A m g := funext fun _ ↦ rfl
      rwa [heq]
  have hS_eq : ∀ g : 𝓢(ℝ, ℂ), S g = (c / (2 * Real.pi : ℂ)) * ∑' m : ℤ, weightedTraceDist U A m g :=
    fun g ↦ by rw [hS_apply g, ← tsum_mul_left]; exact tsum_congr fun _ ↦ rfl
  let q : Seminorm ℂ 𝓢(ℝ, ℂ) := (normSeminorm ℂ ℂ).comp S.toLinearMap
  have hq_cont : Continuous q := continuous_norm.comp S.continuous
  obtain ⟨s, C_nn, -, hC_bound⟩ :=
    Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ ℝ ℂ) q hq_cont
  let D : ℕ → ℝ := fun d ↦ (bumpCutoffC_iteratedDeriv_bound d).choose
  have hD_spec : ∀ d : ℕ, 0 ≤ D d ∧ ∀ x : ℝ, ‖iteratedDeriv d bumpCutoffC x‖ ≤ D d :=
    fun d ↦ (bumpCutoffC_iteratedDeriv_bound d).choose_spec
  let K : ℕ := s.sup Prod.fst
  let C_sup : ℝ := s.sum fun p ↦ 2 ^ p.1 * D p.2
  have hC_sup_nn : 0 ≤ C_sup := Finset.sum_nonneg fun p _ ↦
    mul_nonneg (pow_nonneg (by norm_num) p.1) (hD_spec p.2).1
  refine ⟨S, (C_nn : ℝ) * C_sup, K, mul_nonneg C_nn.coe_nonneg hC_sup_nn, hS_sum, hS_eq, ?_⟩
  intro m
  let φ : ℝ → ℂ := fun k ↦ bumpCutoffC (k - (m : ℝ))
  have hφ_supp : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (m : ℝ) - 2)
      (b := (m : ℝ) + 2)) fun k hk ↦ ?_
    have hk_ne : bumpCutoff0 (k - (m : ℝ)) ≠ 0 := fun h0 ↦ hk (by simp [φ, bumpCutoffC, h0])
    have hk_ball : k - (m : ℝ) ∈ ball (0 : ℝ) 2 := by
      change k - (m : ℝ) ∈ ball (0 : ℝ) bumpCutoff0.rOut
      rw [← bumpCutoff0.support_eq]
      exact Function.mem_support.mpr hk_ne
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at hk_ball
    exact ⟨by linarith, by linarith⟩
  have hφ_tsupp : tsupport φ ⊆ Set.Ioo ((m : ℝ) - 3) ((m : ℝ) + 3) := by
    have hsub : Function.support φ ⊆ Set.Icc ((m : ℝ) - 2) ((m : ℝ) + 2) := fun k hk ↦ by
      have hk_ne : bumpCutoff0 (k - (m : ℝ)) ≠ 0 := fun h0 ↦ hk (by simp [φ, bumpCutoffC, h0])
      have hk_ball : k - (m : ℝ) ∈ ball (0 : ℝ) 2 := by
        change k - (m : ℝ) ∈ ball (0 : ℝ) bumpCutoff0.rOut
        rw [← bumpCutoff0.support_eq]
        exact Function.mem_support.mpr hk_ne
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at hk_ball
      exact ⟨by linarith, by linarith⟩
    exact (closure_minimal hsub isClosed_Icc).trans
      (Set.Icc_subset_Ioo (by linarith) (by linarith))
  have hφ_cont : ContDiff ℝ ∞ φ := contDiff_bumpCutoffC.comp (contDiff_id.sub contDiff_const)
  let ψ : 𝓢(ℝ, ℂ) := hφ_supp.toSchwartzMap hφ_cont
  have hψ_apply : ∀ k : ℝ, ψ k = bumpCutoffC (k - (m : ℝ)) := fun _ ↦ rfl
  have hψ_sem : ∀ p ∈ s,
      schwartzSeminormFamily ℂ ℝ ℂ p ψ ≤ C_sup * (1 + |(m : ℝ)|) ^ K := fun p hp ↦ by
    rcases p with ⟨a, d⟩
    rw [schwartzSeminormFamily_apply]
    have hpow_le : (1 + |(m : ℝ)|) ^ a ≤ (1 + |(m : ℝ)|) ^ K :=
      pow_le_pow_right₀ (by linarith [abs_nonneg (m : ℝ)]) (Finset.le_sup (f := Prod.fst) hp)
    have hterm_le : 2 ^ a * D d ≤ C_sup :=
      Finset.single_le_sum (fun r _ ↦ mul_nonneg (pow_nonneg (by norm_num) r.1)
        (hD_spec r.2).1) hp
    have hbound_x : ∀ x : ℝ, |x| ^ a * ‖iteratedDeriv d (⇑ψ) x‖ ≤
        C_sup * (1 + |(m : ℝ)|) ^ K := fun x ↦ by
      have hderiv : iteratedDeriv d (⇑ψ) x = iteratedDeriv d bumpCutoffC (x - (m : ℝ)) := by
        have hfun : (⇑ψ : ℝ → ℂ) = fun y ↦ bumpCutoffC (y - (m : ℝ)) := rfl
        rw [hfun, iteratedDeriv_comp_sub_const]
      rw [hderiv]
      by_cases hx : x - (m : ℝ) ∈ closedBall (0 : ℝ) 2
      · rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hx
        have hx_le : |x| ≤ 2 * (1 + |(m : ℝ)|) := by
          have h1 := abs_sub_abs_le_abs_sub x (m : ℝ)
          linarith [abs_nonneg (m : ℝ)]
        have hpow_x : |x| ^ a ≤ 2 ^ a * (1 + |(m : ℝ)|) ^ a :=
          (pow_le_pow_left₀ (abs_nonneg x) hx_le a).trans_eq (mul_pow 2 _ a)
        calc |x| ^ a * ‖iteratedDeriv d bumpCutoffC (x - (m : ℝ))‖
            ≤ (2 ^ a * (1 + |(m : ℝ)|) ^ a) * D d :=
              mul_le_mul hpow_x ((hD_spec d).2 _) (norm_nonneg _) (by positivity)
          _ = (2 ^ a * D d) * (1 + |(m : ℝ)|) ^ a := by ring
          _ ≤ C_sup * (1 + |(m : ℝ)|) ^ K :=
              mul_le_mul hterm_le hpow_le (by positivity) hC_sup_nn
      · rw [(bumpCutoffC_eq_zero_eventually hx).iteratedDeriv_eq d]
        simp [mul_nonneg hC_sup_nn (by positivity : 0 ≤ (1 + |(m : ℝ)|) ^ K)]
    exact SchwartzMap.seminorm_le_bound' ℂ a d ψ
      (mul_nonneg hC_sup_nn (by positivity)) hbound_x
  have hS_norm_le : ‖S ψ‖ ≤ (C_nn : ℝ) * C_sup * (1 + |(m : ℝ)|) ^ K := by
    have h1 := hC_bound ψ
    change ‖S ψ‖ ≤ (C_nn : ℝ) * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) ψ at h1
    have hsup_le_aux : ∀ t : Finset (ℕ × ℕ), t ⊆ s →
        (t.sup (schwartzSeminormFamily ℂ ℝ ℂ)) ψ ≤ C_sup * (1 + |(m : ℝ)|) ^ K := by
      intro t ht
      induction t using Finset.induction_on with
      | empty => simpa using mul_nonneg hC_sup_nn (by positivity)
      | @insert a t ha ih =>
        rw [Finset.sup_insert]
        exact max_le (hψ_sem a (ht (Finset.mem_insert_self a t)))
          (ih fun x hx ↦ ht (Finset.mem_insert_of_mem hx))
    have hsup_le : (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) ψ ≤ C_sup * (1 + |(m : ℝ)|) ^ K :=
      hsup_le_aux s Finset.Subset.rfl
    calc ‖S ψ‖ ≤ (C_nn : ℝ) * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) ψ := h1
      _ ≤ (C_nn : ℝ) * (C_sup * (1 + |(m : ℝ)|) ^ K) :=
          mul_le_mul_of_nonneg_left hsup_le C_nn.coe_nonneg
      _ = (C_nn : ℝ) * C_sup * (1 + |(m : ℝ)|) ^ K := by ring
  have hformula := weightedTraceFormula_hasCompactSupport hUc hU hsimple hAc hAb
    (hφ_supp : HasCompactSupport (⇑ψ)) (show (m : ℝ) - 3 < (m : ℝ) + 3 by linarith)
    (hφ_tsupp : tsupport (⇑ψ) ⊆ Set.Ioo ((m : ℝ) - 3) ((m : ℝ) + 3)) (hsum ψ)
  have hS_formula : S ψ =
      ∑ k₀ ∈ (finite_zeros_Icc_of_hasSimpleUnitZeros hUc hU hsimple
        ((m : ℝ) - 3) ((m : ℝ) + 3)).toFinset, (w k₀ : ℂ) * ψ k₀ := by
    rw [hS_eq ψ, show (c / (2 * Real.pi : ℂ)) * ∑' r : ℤ, weightedTraceDist U A r ψ =
        c * ((1 / (2 * Real.pi : ℂ)) * ∑' r : ℤ, weightedTraceDist U A r ψ) by ring]
    rw [hformula, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₀ hk₀ ↦ ?_
    have hk₀_det : spectralDet U k₀ = 0 := ((Set.Finite.mem_toFinset _).mp hk₀).2
    rw [← mul_assoc, (hw k₀ hk₀_det).2]
  have hre_eq : (S ψ).re =
      ∑ k₀ ∈ (finite_zeros_Icc_of_hasSimpleUnitZeros hUc hU hsimple
        ((m : ℝ) - 3) ((m : ℝ) + 3)).toFinset, w k₀ * bumpCutoff0 (k₀ - (m : ℝ)) := by
    rw [hS_formula, Complex.re_sum]
    refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
    rw [hψ_apply k₀]
    simp [bumpCutoffC]
  have hZ_sub :
      (finite_zeros_Icc_of_hasSimpleUnitZeros hUc hU hsimple
        ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)).toFinset ⊆
      (finite_zeros_Icc_of_hasSimpleUnitZeros hUc hU hsimple
        ((m : ℝ) - 3) ((m : ℝ) + 3)).toFinset := fun k₀ hk₀ ↦ by
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hk₀ ⊢
    exact ⟨⟨by linarith [hk₀.1.1], by linarith [hk₀.1.2]⟩, hk₀.2⟩
  have hsum_le_re :
      ∑ k₀ ∈ (finite_zeros_Icc_of_hasSimpleUnitZeros hUc hU hsimple
        ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)).toFinset, w k₀ ≤ (S ψ).re := by
    rw [hre_eq]
    calc ∑ k₀ ∈ (finite_zeros_Icc_of_hasSimpleUnitZeros hUc hU hsimple
            ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)).toFinset, w k₀
        = ∑ k₀ ∈ (finite_zeros_Icc_of_hasSimpleUnitZeros hUc hU hsimple
            ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)).toFinset,
            w k₀ * bumpCutoff0 (k₀ - (m : ℝ)) := by
          refine Finset.sum_congr rfl fun k₀ hk₀ ↦ ?_
          have hk₀_icc := ((Set.Finite.mem_toFinset _).mp hk₀).1
          have hball : k₀ - (m : ℝ) ∈ closedBall (0 : ℝ) bumpCutoff0.rIn := by
            change k₀ - (m : ℝ) ∈ closedBall (0 : ℝ) 1
            rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le]
            exact ⟨by linarith [hk₀_icc.1], by linarith [hk₀_icc.2]⟩
          rw [bumpCutoff0.one_of_mem_closedBall hball, mul_one]
      _ ≤ ∑ k₀ ∈ (finite_zeros_Icc_of_hasSimpleUnitZeros hUc hU hsimple
            ((m : ℝ) - 3) ((m : ℝ) + 3)).toFinset, w k₀ * bumpCutoff0 (k₀ - (m : ℝ)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hZ_sub fun k₀ hk₀ _ ↦ ?_
          have hk₀_det : spectralDet U k₀ = 0 := ((Set.Finite.mem_toFinset _).mp hk₀).2
          exact mul_nonneg (hw k₀ hk₀_det).1 (bumpCutoff0.nonneg' _)
  exact hsum_le_re.trans ((Complex.re_le_norm (S ψ)).trans hS_norm_le)

/-- Polynomial growth of local `Icc` sums of `‖w k₀‖` across unit intervals `[m - 1/2, m + 1/2]`
implies absolute summability of `k₀ ↦ w k₀.1 * g k₀.1` for every Schwartz test `g : 𝓢(ℝ, ℂ)`. -/
theorem summable_of_poly_growth_Icc
    {U : ℝ → Matrix n n ℂ}
    (hUc : open scoped Matrix.Norms.Elementwise in ContDiff ℝ ∞ U)
    (hU : ∀ k : ℝ, U k ∈ Matrix.unitaryGroup n ℂ)
    (hsimple : HasSimpleUnitZeros U)
    {w : ℝ → ℂ} {C : ℝ} {K : ℕ} (hC : 0 ≤ C)
    (hpoly : ∀ m : ℤ,
      ∑ k₀ ∈ (finite_zeros_Icc_of_hasSimpleUnitZeros hUc hU hsimple
        ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)).toFinset,
        ‖w k₀‖ ≤ C * (1 + |(m : ℝ)|) ^ K)
    (g : 𝓢(ℝ, ℂ)) :
    Summable (fun k₀ : {k₀ : ℝ // spectralDet U k₀ = 0} ↦ ‖w k₀.1 * g k₀.1‖) := by
  obtain ⟨M₀, _, hM₀⟩ := g.decay 0 0
  obtain ⟨M₁, _, hM₁⟩ := g.decay (K + 2) 0
  let M : ℝ := max M₀ M₁ * 2 ^ (K + 2)
  have hM_nn : 0 ≤ M := by positivity
  have hg_decay : ∀ k : ℝ, ‖g k‖ ≤ M / (1 + |k|) ^ (K + 2) := fun k ↦ by
    have hpow_g : (1 + |k|) ^ (K + 2) * ‖g k‖ ≤ M := by
      have h1k : 1 + |k| ≤ 2 * max 1 |k| := by linarith [le_max_left 1 |k|, le_max_right 1 |k|]
      have hpow : (1 + |k|) ^ (K + 2) ≤ 2 ^ (K + 2) * (max 1 |k|) ^ (K + 2) :=
        (pow_le_pow_left₀ (by positivity) h1k (K + 2)).trans_eq (mul_pow 2 _ _)
      have hmax_pow : (max 1 |k|) ^ (K + 2) * ‖g k‖ ≤ max M₀ M₁ := by
        rcases le_total |k| 1 with hk1 | hk1
        · rw [max_eq_left hk1, one_pow, one_mul]
          have h0 : ‖g k‖ ≤ M₀ := by simpa using hM₀ k
          exact h0.trans (le_max_left _ _)
        · rw [max_eq_right hk1]
          have h1 : |k| ^ (K + 2) * ‖g k‖ ≤ M₁ := by simpa using hM₁ k
          exact h1.trans (le_max_right _ _)
      calc (1 + |k|) ^ (K + 2) * ‖g k‖
          ≤ (2 ^ (K + 2) * (max 1 |k|) ^ (K + 2)) * ‖g k‖ :=
            mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
        _ = 2 ^ (K + 2) * ((max 1 |k|) ^ (K + 2) * ‖g k‖) := by ring
        _ ≤ 2 ^ (K + 2) * max M₀ M₁ :=
            mul_le_mul_of_nonneg_left hmax_pow (by positivity)
        _ = M := by dsimp [M]; ring
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  let maj : ℤ → ℝ := fun m ↦ (C * M * 2 ^ (K + 2)) * (1 / (m : ℝ) ^ 2 + if m = 0 then 1 else 0)
  have hmaj_sum : Summable maj := by
    refine (((Real.summable_one_div_int_pow (p := 2)).mpr one_lt_two).add ?_).mul_left _
    exact (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable
  refine summable_of_sum_le (fun _ ↦ norm_nonneg _) (c := ∑' m : ℤ, maj m) fun u ↦ ?_
  let Mfin : Finset ℤ := u.image fun z ↦ Int.floor (z.1 + 1 / 2)
  have hdecomp :
      ∑ z ∈ u, ‖w z.1 * g z.1‖ =
        ∑ m ∈ Mfin, ∑ z ∈ u.filter (fun z ↦ Int.floor (z.1 + 1 / 2) = m), ‖w z.1 * g z.1‖ := by
    rw [Finset.sum_fiberwise_of_maps_to fun z hz ↦ Finset.mem_image_of_mem _ hz]
  rw [hdecomp]
  have hfiber_le : ∀ m ∈ Mfin,
      (∑ z ∈ u.filter (fun z ↦ Int.floor (z.1 + 1 / 2) = m), ‖w z.1 * g z.1‖) ≤ maj m :=
    fun m _ ↦ by
      let Zm := (finite_zeros_Icc_of_hasSimpleUnitZeros hUc hU hsimple
        ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)).toFinset
      let um := u.filter (fun z ↦ Int.floor (z.1 + 1 / 2) = m)
      have hterm_le : ∀ z ∈ um,
          ‖w z.1 * g z.1‖ ≤ ‖w z.1‖ * (M * 2 ^ (K + 2) / (1 + |(m : ℝ)|) ^ (K + 2)) := by
        intro z hz
        have hfl : Int.floor (z.1 + 1 / 2) = m := (Finset.mem_filter.mp hz).2
        have hlo : (m : ℝ) ≤ z.1 + 1 / 2 := hfl ▸ Int.floor_le (z.1 + 1 / 2)
        have hhi : z.1 + 1 / 2 < (m : ℝ) + 1 := hfl ▸ Int.lt_floor_add_one (z.1 + 1 / 2)
        have hm_le_z : 1 + |(m : ℝ)| ≤ 2 * (1 + |z.1|) := by
          have habs : |(m : ℝ)| ≤ |z.1| + 1 := by
            rw [abs_le]; constructor <;> linarith [neg_abs_le z.1, le_abs_self z.1]
          linarith [abs_nonneg z.1]
        have hpow_z : (1 + |(m : ℝ)|) ^ (K + 2) ≤ 2 ^ (K + 2) * (1 + |z.1|) ^ (K + 2) :=
          (pow_le_pow_left₀ (by positivity) hm_le_z (K + 2)).trans_eq (mul_pow 2 _ _)
        have hg_z : ‖g z.1‖ ≤ M * 2 ^ (K + 2) / (1 + |(m : ℝ)|) ^ (K + 2) := by
          refine (hg_decay z.1).trans ?_
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          calc M * (1 + |(m : ℝ)|) ^ (K + 2)
              ≤ M * (2 ^ (K + 2) * (1 + |z.1|) ^ (K + 2)) :=
                mul_le_mul_of_nonneg_left hpow_z hM_nn
            _ = M * 2 ^ (K + 2) * (1 + |z.1|) ^ (K + 2) := by ring
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left hg_z (norm_nonneg _)
      have hsum_map :
          (∑ z ∈ um, ‖w z.1‖ * (M * 2 ^ (K + 2) / (1 + |(m : ℝ)|) ^ (K + 2))) ≤
          (∑ k₀ ∈ Zm, ‖w k₀‖) * (M * 2 ^ (K + 2) / (1 + |(m : ℝ)|) ^ (K + 2)) := by
        rw [← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [← Finset.sum_image (f := fun k₀ ↦ ‖w k₀‖) (g := Subtype.val)
          (fun _ _ _ _ hab ↦ Subtype.ext hab)]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ norm_nonneg _
        intro k₀ hk₀
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hk₀
        have hfl : Int.floor (z.1 + 1 / 2) = m := (Finset.mem_filter.mp hz).2
        have hlo : (m : ℝ) ≤ z.1 + 1 / 2 := hfl ▸ Int.floor_le (z.1 + 1 / 2)
        have hhi : z.1 + 1 / 2 < (m : ℝ) + 1 := hfl ▸ Int.lt_floor_add_one (z.1 + 1 / 2)
        exact (Set.Finite.mem_toFinset _).mpr ⟨⟨by linarith, by linarith⟩, z.2⟩
      have hm_maj : (1 / (1 + |(m : ℝ)|) ^ 2) ≤ 1 / (m : ℝ) ^ 2 + if m = 0 then 1 else 0 := by
        by_cases hm0 : m = 0
        · subst hm0; simp
        · have hm_ne : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm0
          simp only [hm0, ↓reduceIte, add_zero]
          rw [one_div_le_one_div (by positivity) (sq_pos_of_ne_zero hm_ne)]
          calc (m : ℝ) ^ 2 = |(m : ℝ)| ^ 2 := (sq_abs _).symm
            _ ≤ (1 + |(m : ℝ)|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
      have hpos1 : (1 + |(m : ℝ)|) ≠ 0 := by positivity
      calc (∑ z ∈ um, ‖w z.1 * g z.1‖)
          ≤ ∑ z ∈ um, ‖w z.1‖ * (M * 2 ^ (K + 2) / (1 + |(m : ℝ)|) ^ (K + 2)) :=
            Finset.sum_le_sum hterm_le
        _ ≤ (∑ k₀ ∈ Zm, ‖w k₀‖) * (M * 2 ^ (K + 2) / (1 + |(m : ℝ)|) ^ (K + 2)) := hsum_map
        _ ≤ (C * (1 + |(m : ℝ)|) ^ K) * (M * 2 ^ (K + 2) / (1 + |(m : ℝ)|) ^ (K + 2)) :=
            mul_le_mul_of_nonneg_right (hpoly m) (by positivity)
        _ = (C * M * 2 ^ (K + 2)) * (1 / (1 + |(m : ℝ)|) ^ 2) := by
            have hk_mul : (1 + |(m : ℝ)|) ^ (K + 2) =
                (1 + |(m : ℝ)|) ^ K * (1 + |(m : ℝ)|) ^ 2 := pow_add _ _ _
            rw [hk_mul]
            field_simp [hpos1]
        _ ≤ maj m := mul_le_mul_of_nonneg_left hm_maj
            (mul_nonneg (mul_nonneg hC hM_nn) (by positivity))
  calc (∑ m ∈ Mfin, ∑ z ∈ u.filter (fun z ↦ Int.floor (z.1 + 1 / 2) = m), ‖w z.1 * g z.1‖)
      ≤ ∑ m ∈ Mfin, maj m := Finset.sum_le_sum hfiber_le
    _ ≤ ∑' m : ℤ, maj m := hmaj_sum.sum_le_tsum Mfin fun _ _ ↦
        mul_nonneg (mul_nonneg (mul_nonneg hC hM_nn) (by positivity))
          (add_nonneg (by positivity) (by split_ifs <;> norm_num))

private lemma bumpCutoff_smulLeftCLM_apply (N : ℕ) (g : 𝓢(ℝ, ℂ)) (x : ℝ) :
    SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (bumpCutoff0 : ℝ → ℝ) (((2 : ℝ) ^ N)⁻¹ • ξ)) g x =
      (bumpCutoff0 (((2 : ℝ) ^ N)⁻¹ • x) : ℂ) * g x := by
  have htem : (bumpCutoff0 : ℝ → ℝ).HasTemperateGrowth :=
    bumpCutoff0.hasCompactSupport.hasTemperateGrowth bumpCutoff0.contDiff
  rw [SchwartzMap.smulLeftCLM_comp_inv_smul_apply htem ((2 : ℝ) ^ N) g x, Complex.real_smul]

private lemma bumpCutoff_smulLeftCLM_tendsto (g : 𝓢(ℝ, ℂ)) :
    Tendsto (fun N : ℕ ↦
      SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (bumpCutoff0 : ℝ → ℝ) (((2 : ℝ) ^ N)⁻¹ • ξ)) g)
      atTop (𝓝 g) := by
  refine (SchwartzMap.tendsto_smulLeftCLM_contDiffBump_two_pow bumpCutoff0 g).congr fun N ↦ ?_
  have hc : (fun ξ : ℝ ↦ bumpCutoff0 (((2 : ℝ) ^ N)⁻¹ • ξ)).HasTemperateGrowth :=
    (bumpCutoff0.hasCompactSupport.hasTemperateGrowth bumpCutoff0.contDiff).comp
      (((2 : ℝ) ^ N)⁻¹ • ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth
  rw [← SchwartzMap.smulLeftCLM_ofReal ℂ hc, RCLike.ofReal_eq_complex_ofReal]

private lemma bumpCutoff_smulLeftCLM_hasCompactSupport (N : ℕ) (g : 𝓢(ℝ, ℂ)) :
    HasCompactSupport
      (SchwartzMap.smulLeftCLM ℂ
        (fun ξ ↦ (bumpCutoff0 : ℝ → ℝ) (((2 : ℝ) ^ N)⁻¹ • ξ)) g : ℝ → ℂ) :=
  SchwartzMap.hasCompactSupport_smulLeftCLM_comp_inv_smul bumpCutoff0.hasCompactSupport
    (by positivity : ((2 : ℝ) ^ N) ≠ 0) g

private lemma bumpCutoff_smulLeftCLM_tsupport_subset (N : ℕ) (g : 𝓢(ℝ, ℂ)) :
    tsupport
      (SchwartzMap.smulLeftCLM ℂ
        (fun ξ ↦ (bumpCutoff0 : ℝ → ℝ) (((2 : ℝ) ^ N)⁻¹ • ξ)) g : ℝ → ℂ) ⊆
      Set.Ioo (-(2 ^ (N + 2))) (2 ^ (N + 2)) := by
  have hsub : Function.support
      (SchwartzMap.smulLeftCLM ℂ
        (fun ξ ↦ (bumpCutoff0 : ℝ → ℝ) (((2 : ℝ) ^ N)⁻¹ • ξ)) g : ℝ → ℂ) ⊆
      Set.Icc (-(2 ^ (N + 1))) (2 ^ (N + 1)) := fun x hx ↦ by
    have hne0 : (bumpCutoff0 (((2 : ℝ) ^ N)⁻¹ • x) : ℂ) * g x ≠ 0 := by
      rw [Function.mem_support, bumpCutoff_smulLeftCLM_apply] at hx
      exact hx
    have hφ_ne : bumpCutoff0 (((2 : ℝ) ^ N)⁻¹ • x) ≠ 0 := fun h0 ↦
      hne0 (by rw [h0, Complex.ofReal_zero, zero_mul])
    have hball : ((2 : ℝ) ^ N)⁻¹ • x ∈ ball (0 : ℝ) bumpCutoff0.rOut := by
      rw [← bumpCutoff0.support_eq]
      exact Function.mem_support.mpr hφ_ne
    rw [mem_ball_zero_iff, smul_eq_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_inv, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ N),
      inv_mul_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ N)] at hball
    have heq : (2 : ℝ) ^ N * bumpCutoff0.rOut = 2 ^ (N + 1) := by dsimp [bumpCutoff0]; ring
    have h2 : |x| < 2 ^ (N + 1) := heq ▸ hball
    exact ⟨(abs_lt.mp h2).1.le, (abs_lt.mp h2).2.le⟩
  have hlt_pow : (2 : ℝ) ^ (N + 1) < 2 ^ (N + 2) := by
    have hpos : (0 : ℝ) < 2 ^ (N + 1) := by positivity
    rw [pow_succ (2 : ℝ) (N + 1)]
    linarith
  exact (closure_minimal hsub isClosed_Icc).trans (Set.Icc_subset_Ioo (by linarith) hlt_pow)

private lemma bumpCutoff_eventually_one_at (x : ℝ) :
    ∀ᶠ N : ℕ in atTop, bumpCutoff0 (((2 : ℝ) ^ N)⁻¹ • x) = 1 := by
  obtain ⟨N₀, hN₀⟩ := pow_unbounded_of_one_lt (|x| + 1) (by norm_num : (1 : ℝ) < 2)
  refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
  have hpow_le : (2 : ℝ) ^ N₀ ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hN
  have hmem : ((2 : ℝ) ^ N)⁻¹ • x ∈ closedBall (0 : ℝ) bumpCutoff0.rIn := by
    change ((2 : ℝ) ^ N)⁻¹ • x ∈ closedBall (0 : ℝ) 1
    rw [mem_closedBall_zero_iff, smul_eq_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_inv, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ N),
      inv_mul_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ N)]
    have hlt : |x| < (2 : ℝ) ^ N := (by linarith [abs_nonneg x] : |x| < |x| + 1).trans
      (hN₀.trans_le hpow_le)
    linarith
  exact bumpCutoff0.one_of_mem_closedBall hmem

private lemma bumpCutoff_norm_le (x : ℝ) :
    ∀ N : ℕ, ‖(bumpCutoff0 (((2 : ℝ) ^ N)⁻¹ • x) : ℂ)‖ ≤ 1 := fun N ↦ by
  rw [Complex.norm_real, Real.norm_of_nonneg (bumpCutoff0.nonneg' _)]
  exact bumpCutoff0.le_one

/-- Trace formula equivalence in `𝓢'(ℝ, ℂ)` whenever both the Fourier trace side and the spectral
point-mass side are summable on every `g : 𝓢(ℝ, ℂ)`. -/
theorem traceFormula_of_summable_rhs
    {U A : ℝ → Matrix n n ℂ}
    (hUc : open scoped Matrix.Norms.Elementwise in ContDiff ℝ ∞ U)
    (hU : ∀ k : ℝ, U k ∈ Matrix.unitaryGroup n ℂ)
    (hsimple : HasSimpleUnitZeros U)
    (hAc : Continuous A) (hAb : IsUniformlyBoundedMatrix A)
    (c : ℂ)
    (hsumL : ∀ g : 𝓢(ℝ, ℂ), Summable (fun m : ℤ ↦ weightedTraceDist U A m g))
    (hsumR : ∀ g : 𝓢(ℝ, ℂ), Summable (fun k₀ : {k₀ : ℝ // spectralDet U k₀ = 0} ↦
      (c * (fixedRayleigh (U k₀.1) (A k₀.1) / (‖eigenvalueSpeed U k₀.1‖ : ℂ))) * g k₀.1)) :
    ∃ S : 𝓢'(ℝ, ℂ),
      HasSum (fun m : ℤ ↦ (c / (2 * Real.pi : ℂ)) • weightedTraceDist U A m) S ∧
      HasSum (fun k₀ : {k₀ : ℝ // spectralDet U k₀ = 0} ↦
        (c * (fixedRayleigh (U k₀.1) (A k₀.1) / (‖eigenvalueSpeed U k₀.1‖ : ℂ))) •
          TemperedDistribution.delta k₀.1) S ∧
      ∀ g : 𝓢(ℝ, ℂ),
        (c / (2 * Real.pi : ℂ)) * ∑' m : ℤ, weightedTraceDist U A m g =
          ∑' k₀ : {k₀ : ℝ // spectralDet U k₀ = 0},
            (c * (fixedRayleigh (U k₀.1) (A k₀.1) / (‖eigenvalueSpeed U k₀.1‖ : ℂ))) * g k₀.1 := by
  obtain ⟨S, hS_sum, hS_apply⟩ := exists_hasSum_temperedDistribution_of_forall_summable
    (fun m : ℤ ↦ (c / (2 * Real.pi : ℂ)) • weightedTraceDist U A m)
    fun g ↦ by
      have hg := (hsumL g).mul_left (c / (2 * Real.pi : ℂ))
      have heq : (fun m : ℤ ↦ ((c / (2 * Real.pi : ℂ)) • weightedTraceDist U A m) g) =
          fun m : ℤ ↦ (c / (2 * Real.pi : ℂ)) * weightedTraceDist U A m g := funext fun _ ↦ rfl
      rwa [heq]
  have hS_eq : ∀ g : 𝓢(ℝ, ℂ), S g = (c / (2 * Real.pi : ℂ)) * ∑' m : ℤ, weightedTraceDist U A m g :=
    fun g ↦ by rw [hS_apply g, ← tsum_mul_left]; exact tsum_congr fun _ ↦ rfl
  let w : ℝ → ℂ := fun k₀ ↦
    c * (fixedRayleigh (U k₀) (A k₀) / (‖eigenvalueSpeed U k₀‖ : ℂ))
  have hpoint : ∀ g : 𝓢(ℝ, ℂ),
      S g = ∑' k₀ : {k₀ : ℝ // spectralDet U k₀ = 0}, w k₀.1 * g k₀.1 := fun g ↦ by
    let gCut : ℕ → 𝓢(ℝ, ℂ) := fun N ↦
      SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (bumpCutoff0 : ℝ → ℝ) (((2 : ℝ) ^ N)⁻¹ • ξ)) g
    have hLHS_lim : Tendsto (fun N : ℕ ↦ S (gCut N)) atTop (𝓝 (S g)) :=
      S.continuous.continuousAt.tendsto.comp (bumpCutoff_smulLeftCLM_tendsto g)
    have hsum_norm : Summable (fun k₀ : {k₀ : ℝ // spectralDet U k₀ = 0} ↦ ‖w k₀.1 * g k₀.1‖) :=
      summable_norm_iff.mpr (hsumR g)
    have hRHS_lim : Tendsto (fun N : ℕ ↦
        ∑' k₀ : {k₀ : ℝ // spectralDet U k₀ = 0}, w k₀.1 * gCut N k₀.1) atTop
        (𝓝 (∑' k₀ : {k₀ : ℝ // spectralDet U k₀ = 0}, w k₀.1 * g k₀.1)) := by
      refine tendsto_tsum_of_dominated_convergence hsum_norm (fun k₀ ↦ ?_) ?_
      · have hev : ∀ᶠ N : ℕ in atTop, w k₀.1 * gCut N k₀.1 = w k₀.1 * g k₀.1 := by
          filter_upwards [bumpCutoff_eventually_one_at k₀.1] with N hN
          dsimp only [gCut]
          rw [bumpCutoff_smulLeftCLM_apply, hN, Complex.ofReal_one, one_mul]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
      · refine Filter.Eventually.of_forall fun N k₀ ↦ ?_
        dsimp only [gCut]
        rw [bumpCutoff_smulLeftCLM_apply, ← mul_assoc]
        calc ‖w k₀.1 * (bumpCutoff0 (((2 : ℝ) ^ N)⁻¹ • k₀.1) : ℂ) * g k₀.1‖
            = ‖w k₀.1‖ * ‖(bumpCutoff0 (((2 : ℝ) ^ N)⁻¹ • k₀.1) : ℂ)‖ * ‖g k₀.1‖ := by
                rw [norm_mul, norm_mul]
          _ ≤ ‖w k₀.1‖ * 1 * ‖g k₀.1‖ := by gcongr; exact bumpCutoff_norm_le k₀.1 N
          _ = ‖w k₀.1 * g k₀.1‖ := by rw [mul_one, ← norm_mul]
    have hS_eq_N : ∀ N : ℕ, S (gCut N) =
        ∑' k₀ : {k₀ : ℝ // spectralDet U k₀ = 0}, w k₀.1 * gCut N k₀.1 := fun N ↦ by
      have hsupp_N := bumpCutoff_smulLeftCLM_hasCompactSupport N g
      have htsupp_N := bumpCutoff_smulLeftCLM_tsupport_subset N g
      have hlt_N : -(2 : ℝ) ^ (N + 2) < 2 ^ (N + 2) := by
        linarith [pow_pos (by norm_num : (0 : ℝ) < 2) (N + 2)]
      have hform := weightedTraceFormula_hasCompactSupport hUc hU hsimple hAc hAb hsupp_N
        hlt_N htsupp_N (hsumL (gCut N))
      have hfin_N := finite_zeros_Icc_of_hasSimpleUnitZeros hUc hU hsimple
        (-(2 ^ (N + 2))) (2 ^ (N + 2))
      let ZN := hfin_N.toFinset
      have hLHS_ZN : S (gCut N) = ∑ k₀ ∈ ZN, w k₀ * gCut N k₀ := by
        rw [hS_eq (gCut N),
          show (c / (2 * Real.pi : ℂ)) * ∑' m : ℤ, weightedTraceDist U A m (gCut N) =
            c * ((1 / (2 * Real.pi : ℂ)) * ∑' m : ℤ, weightedTraceDist U A m (gCut N)) by ring,
          hform, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
        dsimp only [w]
        ring
      let fSN : ↥ZN ↪ {k₀ : ℝ // spectralDet U k₀ = 0} :=
        ⟨fun z ↦ ⟨z.1, (hfin_N.mem_toFinset.mp z.2).2⟩,
          fun _ _ hab ↦ Subtype.ext (congrArg (fun x : {k₀ : ℝ // spectralDet U k₀ = 0} ↦ x.1) hab)⟩
      let SN : Finset {k₀ : ℝ // spectralDet U k₀ = 0} := ZN.attach.map fSN
      have hzero_out : ∀ k₀ : {k₀ : ℝ // spectralDet U k₀ = 0}, k₀ ∉ SN →
          w k₀.1 * gCut N k₀.1 = 0 := fun k₀ hk₀ ↦ by
        have hnot_icc : k₀.1 ∉ Set.Icc (-(2 ^ (N + 2))) (2 ^ (N + 2)) := fun hicc ↦ hk₀ <|
          Finset.mem_map.mpr ⟨⟨k₀.1, hfin_N.mem_toFinset.mpr ⟨hicc, k₀.2⟩⟩,
            Finset.mem_attach _ _, rfl⟩
        have hg0 : (gCut N : ℝ → ℂ) k₀.1 = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
          hnot_icc (Set.Ioo_subset_Icc_self (htsupp_N hmem))
        simp [hg0]
      rw [hLHS_ZN, tsum_eq_sum hzero_out, Finset.sum_map]
      exact (Finset.sum_attach ZN (fun k₀ ↦ w k₀ * gCut N k₀)).symm
    exact tendsto_nhds_unique hLHS_lim (hRHS_lim.congr' (.of_forall fun N ↦ (hS_eq_N N).symm))
  refine ⟨S, hS_sum, ?_, fun g ↦ (hS_eq g).symm.trans (hpoint g)⟩
  rw [HasSum, PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
  intro g
  have heq : (fun s : Finset {k₀ : ℝ // spectralDet U k₀ = 0} ↦
      (∑ k₀ ∈ s, w k₀.1 • TemperedDistribution.delta k₀.1) g) =
      fun s ↦ ∑ k₀ ∈ s, w k₀.1 * g k₀.1 := by
    funext s
    rw [temperedDistribution_sum_apply]
    refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
    change (w k₀.1 • TemperedDistribution.delta k₀.1) g = _
    rw [smul_apply, TemperedDistribution.delta_apply, smul_eq_mul]
  rw [heq, hpoint g]
  exact (hsumR g).hasSum

/-- Automatic `𝓢'(ℝ, ℂ)` trace formula whenever a scalar multiple `c` turns every spectral point
mass into a nonnegative real weight `w k₀ ≥ 0`, without needing any extra RHS growth condition. -/
theorem traceFormula_of_nonneg_weight
    {U A : ℝ → Matrix n n ℂ}
    (hUc : open scoped Matrix.Norms.Elementwise in ContDiff ℝ ∞ U)
    (hU : ∀ k : ℝ, U k ∈ Matrix.unitaryGroup n ℂ)
    (hsimple : HasSimpleUnitZeros U)
    (hAc : Continuous A) (hAb : IsUniformlyBoundedMatrix A)
    (c : ℂ) (w : ℝ → ℝ)
    (hw : ∀ k₀ : ℝ, spectralDet U k₀ = 0 →
      0 ≤ w k₀ ∧ c * (fixedRayleigh (U k₀) (A k₀) / (‖eigenvalueSpeed U k₀‖ : ℂ)) = (w k₀ : ℂ))
    (hsum : ∀ g : 𝓢(ℝ, ℂ), Summable (fun m : ℤ ↦ weightedTraceDist U A m g)) :
    (∀ g : 𝓢(ℝ, ℂ), Summable (fun k₀ : {k₀ : ℝ // spectralDet U k₀ = 0} ↦
      ‖(w k₀.1 : ℂ) * g k₀.1‖)) ∧
    ∃ S : 𝓢'(ℝ, ℂ),
      HasSum (fun m : ℤ ↦ (c / (2 * Real.pi : ℂ)) • weightedTraceDist U A m) S ∧
      HasSum (fun k₀ : {k₀ : ℝ // spectralDet U k₀ = 0} ↦
        (w k₀.1 : ℂ) • TemperedDistribution.delta k₀.1) S ∧
      ∀ g : 𝓢(ℝ, ℂ),
        (c / (2 * Real.pi : ℂ)) * ∑' m : ℤ, weightedTraceDist U A m g =
          ∑' k₀ : {k₀ : ℝ // spectralDet U k₀ = 0}, (w k₀.1 : ℂ) * g k₀.1 := by
  obtain ⟨_, C, K, hC_nn, _, _, hpoly⟩ :=
    poly_growth_Icc_of_nonneg_weight hUc hU hsimple hAc hAb w hw hsum
  have hpoly_norm : ∀ m : ℤ,
      ∑ k₀ ∈ (finite_zeros_Icc_of_hasSimpleUnitZeros hUc hU hsimple
        ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)).toFinset,
        ‖(w k₀ : ℂ)‖ ≤ C * (1 + |(m : ℝ)|) ^ K := fun m ↦ by
    refine (Finset.sum_le_sum fun k₀ hk₀ ↦ ?_).trans (hpoly m)
    have hk₀_det : spectralDet U k₀ = 0 := ((Set.Finite.mem_toFinset _).mp hk₀).2
    rw [Complex.norm_real, Real.norm_of_nonneg (hw k₀ hk₀_det).1]
  have hsum_w : ∀ g : 𝓢(ℝ, ℂ), Summable (fun k₀ : {k₀ : ℝ // spectralDet U k₀ = 0} ↦
      ‖(w k₀.1 : ℂ) * g k₀.1‖) :=
    summable_of_poly_growth_Icc hUc hU hsimple hC_nn hpoly_norm
  have hsumR : ∀ g : 𝓢(ℝ, ℂ), Summable (fun k₀ : {k₀ : ℝ // spectralDet U k₀ = 0} ↦
      (c * (fixedRayleigh (U k₀.1) (A k₀.1) / (‖eigenvalueSpeed U k₀.1‖ : ℂ))) * g k₀.1) :=
    fun g ↦ by
      have heq : (fun k₀ : {k₀ : ℝ // spectralDet U k₀ = 0} ↦
          (c * (fixedRayleigh (U k₀.1) (A k₀.1) / (‖eigenvalueSpeed U k₀.1‖ : ℂ))) * g k₀.1) =
          fun k₀ ↦ (w k₀.1 : ℂ) * g k₀.1 := funext fun k₀ ↦ by rw [(hw k₀.1 k₀.2).2]
      rw [heq]
      exact (hsum_w g).of_norm
  obtain ⟨S, hSL, hSR, hpoint⟩ :=
    traceFormula_of_summable_rhs hUc hU hsimple hAc hAb c hsum hsumR
  refine ⟨hsum_w, S, hSL, ?_, fun g ↦ ?_⟩
  · have hcongr : (fun k₀ : {k₀ : ℝ // spectralDet U k₀ = 0} ↦
        (c * (fixedRayleigh (U k₀.1) (A k₀.1) / (‖eigenvalueSpeed U k₀.1‖ : ℂ))) •
          TemperedDistribution.delta k₀.1) =
        fun k₀ ↦ (w k₀.1 : ℂ) • TemperedDistribution.delta k₀.1 :=
      funext fun k₀ ↦ by rw [(hw k₀.1 k₀.2).2]
    rwa [hcongr] at hSR
  · rw [hpoint g]
    exact tsum_congr fun k₀ ↦ by rw [(hw k₀.1 k₀.2).2]

end WeightedTraceBridges

/-! ### Theorem 2.2: Unweighted Trace Formula in `𝓢'(ℝ, ℂ)` -/

section UnweightedTraceFormula

private lemma isUniformlyBoundedMatrix_one {n : Type*} [DecidableEq n] :
    IsUniformlyBoundedMatrix (fun _ : ℝ ↦ (1 : Matrix n n ℂ)) := by
  rw [isUniformlyBoundedMatrix_iff]
  refine ⟨1, fun _ i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.one_apply_ne hij]

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma traceDist_eq_weightedTraceDist_one (U : ℝ → Matrix n n ℂ) (m : ℤ) :
    traceDist U m = weightedTraceDist U (fun _ ↦ 1) m := by
  simp only [traceDist_def, weightedTraceDist_def, mul_one]

/-- For a smooth unitary curve with simple unit zeros, `fixedRayleigh (U k₀) 1 = 1` at every zero
`k₀` of `spectralDet U`. -/
theorem fixedRayleigh_one_eq_one_of_simple {U : ℝ → Matrix n n ℂ} {k₀ : ℝ}
    (hU : U k₀ ∈ Matrix.unitaryGroup n ℂ)
    (hUdiff : open scoped Matrix.Norms.Elementwise in DifferentiableAt ℝ U k₀)
    (hdet0 : spectralDet U k₀ = 0) (hderiv0 : deriv (spectralDet U) k₀ ≠ 0) :
    fixedRayleigh (U k₀) 1 = 1 := by
  rw [fixedRayleigh_one_right,
    finrank_fixedSubspace_eq_one_of_simple (isStarNormal_of_mem_unitary hU) hUdiff hdet0 hderiv0,
    Nat.cast_one]

private lemma unweighted_weight_spec {U : ℝ → Matrix n n ℂ}
    (hUc : open scoped Matrix.Norms.Elementwise in ContDiff ℝ ∞ U)
    (hU : ∀ k : ℝ, U k ∈ Matrix.unitaryGroup n ℂ)
    (hsimple : HasSimpleUnitZeros U) :
    ∀ k₀ : ℝ, spectralDet U k₀ = 0 →
      0 ≤ 1 / ‖eigenvalueSpeed U k₀‖ ∧
        (1 : ℂ) * (fixedRayleigh (U k₀) 1 / (‖eigenvalueSpeed U k₀‖ : ℂ)) =
          ((1 / ‖eigenvalueSpeed U k₀‖ : ℝ) : ℂ) := by
  intro k₀ hk₀
  have hUdiff : open scoped Matrix.Norms.Elementwise in DifferentiableAt ℝ U k₀ := by
    open scoped Matrix.Norms.Elementwise in exact hUc.differentiable (by simp) k₀
  have hderiv0 := (hasSimpleUnitZeros_iff U).mp hsimple k₀ hk₀
  refine ⟨by positivity, ?_⟩
  rw [one_mul, fixedRayleigh_one_eq_one_of_simple (hU k₀) hUdiff hk₀ hderiv0, Complex.ofReal_div,
    Complex.ofReal_one]

/-- Under `HasSimpleUnitZeros` and Schwartz-testable summability of `traceDist U`, the unweighted
spectral point-mass series is automatically absolutely summable for every `g : 𝓢(ℝ, ℂ)`. -/
theorem summable_inv_speed_mul_of_forall_summable
    {U : ℝ → Matrix n n ℂ}
    (hUc : open scoped Matrix.Norms.Elementwise in ContDiff ℝ ∞ U)
    (hU : ∀ k : ℝ, U k ∈ Matrix.unitaryGroup n ℂ)
    (hsimple : HasSimpleUnitZeros U)
    (hsum : ∀ g : 𝓢(ℝ, ℂ), Summable (fun m : ℤ ↦ traceDist U m g))
    (g : 𝓢(ℝ, ℂ)) :
    Summable (fun k₀ : {k₀ : ℝ // spectralDet U k₀ = 0} ↦
      ‖(1 / (‖eigenvalueSpeed U k₀.1‖ : ℂ)) * g k₀.1‖) := by
  have hsum' : ∀ h : 𝓢(ℝ, ℂ), Summable (fun m : ℤ ↦ weightedTraceDist U (fun _ ↦ 1) m h) :=
    fun h ↦ by simpa only [traceDist_eq_weightedTraceDist_one] using hsum h
  obtain ⟨habs, -⟩ := traceFormula_of_nonneg_weight hUc hU hsimple continuous_const
    isUniformlyBoundedMatrix_one (1 : ℂ) (fun k₀ ↦ 1 / ‖eigenvalueSpeed U k₀‖)
    (unweighted_weight_spec hUc hU hsimple) hsum'
  simpa only [Complex.ofReal_div, Complex.ofReal_one] using habs g

/-- Theorem 2.2 of Zhao (`arXiv:2505.14947v1`): unweighted trace formula for a smooth unitary
matrix family `U` with simple unit zeros and Schwartz-summable Fourier traces, holding as an
equality of `HasSum` expansions in `𝓢'(ℝ, ℂ)` and pointwise on every `g : 𝓢(ℝ, ℂ)`. -/
theorem theorem_2_2_unweighted_trace_formula
    {U : ℝ → Matrix n n ℂ}
    (hUc : open scoped Matrix.Norms.Elementwise in ContDiff ℝ ∞ U)
    (hU : ∀ k : ℝ, U k ∈ Matrix.unitaryGroup n ℂ)
    (hsimple : HasSimpleUnitZeros U)
    (hsum : ∀ g : 𝓢(ℝ, ℂ), Summable (fun m : ℤ ↦ traceDist U m g)) :
    ∃ S : 𝓢'(ℝ, ℂ),
      HasSum (fun m : ℤ ↦ (1 / (2 * Real.pi : ℂ)) • traceDist U m) S ∧
      HasSum (fun k₀ : {k₀ : ℝ // spectralDet U k₀ = 0} ↦
        (1 / (‖eigenvalueSpeed U k₀.1‖ : ℂ)) • TemperedDistribution.delta k₀.1) S ∧
      ∀ g : 𝓢(ℝ, ℂ),
        (1 / (2 * Real.pi : ℂ)) * ∑' m : ℤ, traceDist U m g =
          ∑' k₀ : {k₀ : ℝ // spectralDet U k₀ = 0},
            (1 / (‖eigenvalueSpeed U k₀.1‖ : ℂ)) * g k₀.1 := by
  have hsum' : ∀ h : 𝓢(ℝ, ℂ), Summable (fun m : ℤ ↦ weightedTraceDist U (fun _ ↦ 1) m h) :=
    fun h ↦ by simpa only [traceDist_eq_weightedTraceDist_one] using hsum h
  obtain ⟨_, S, hSL, hSR, hpt⟩ := traceFormula_of_nonneg_weight hUc hU hsimple continuous_const
    isUniformlyBoundedMatrix_one (1 : ℂ) (fun k₀ ↦ 1 / ‖eigenvalueSpeed U k₀‖)
    (unweighted_weight_spec hUc hU hsimple) hsum'
  refine ⟨S, ?_, ?_, fun g ↦ ?_⟩
  · simpa only [traceDist_eq_weightedTraceDist_one] using hSL
  · simpa only [Complex.ofReal_div, Complex.ofReal_one] using hSR
  · simpa only [traceDist_eq_weightedTraceDist_one, Complex.ofReal_div, Complex.ofReal_one] using
      hpt g

/-- Spectral Poisson-kernel trace `(1 - t²) ∑_λ 1 / |t - λ|²` over the characteristic-polynomial
roots of a matrix `M`. -/
def poissonKernelOfRoots (t : ℝ) (M : Matrix n n ℂ) : ℂ :=
  (M.charpoly.roots.map
    fun z : ℂ ↦ (((1 - t ^ 2 : ℝ) / ‖(t : ℂ) - z‖ ^ 2 : ℝ) : ℂ)).sum

theorem poissonKernelOfRoots_def (t : ℝ) (M : Matrix n n ℂ) :
    poissonKernelOfRoots t M =
      (M.charpoly.roots.map
        fun z : ℂ ↦ (((1 - t ^ 2 : ℝ) / ‖(t : ℂ) - z‖ ^ 2 : ℝ) : ℂ)).sum := by rfl

/-- Pointwise identity `(1 / (2π)) ∑' m : ℤ, t^{|m|} tr(U^m) = (1 / (2π)) ∑_λ (1 - t²) / |t - λ|²`
for any unitary matrix `U` and `|t| < 1`. -/
theorem trace_abelPoisson_zpow_eq_poissonKernelOfRoots
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) {t : ℝ} (ht : |t| < 1) :
    (1 / (2 * Real.pi : ℂ)) * (∑' m : ℤ, (t ^ m.natAbs : ℂ) * (U ^ m).trace) =
      (1 / (2 * Real.pi : ℂ)) * poissonKernelOfRoots t U := by
  obtain ⟨V, hV, d, hUVd⟩ :=
    (Matrix.isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star U).mp
      (isStarNormal_of_mem_unitary hU)
  have hspec := trace_abelPoisson_zpow_mul_eq_spectral hU hV hUVd 1 ht
  simp only [mul_one] at hspec
  have hinner : ∀ i : n,
      ⟪V.toEuclideanLin (EuclideanSpace.single i (1 : ℂ)),
        (1 : Matrix n n ℂ).toEuclideanLin (V.toEuclideanLin (EuclideanSpace.single i (1 : ℂ)))⟫_ℂ =
        1 := fun i ↦ by
    have hisom := (Matrix.mem_unitaryGroup_iff_inner_toEuclideanCLM (M := V)).mp hV
      (EuclideanSpace.single i (1 : ℂ)) (EuclideanSpace.single i (1 : ℂ))
    rw [Matrix.toEuclideanCLM_apply] at hisom
    rw [Matrix.toLpLin_one, LinearMap.id_apply, hisom,
      EuclideanSpace.inner_single_left, PiLp.single_apply]
    simp
  have hroots : U.charpoly.roots = Finset.univ.val.map d := by
    have hV_left : star V * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
    have hchar : U.charpoly = (Matrix.diagonal d).charpoly := by
      rw [hUVd, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hV_left, Matrix.one_mul]
    rw [hchar, Matrix.charpoly_diagonal]
    have hprod : (∏ i : n, (Polynomial.X - Polynomial.C (d i))) =
        ((Finset.univ.val.map d).map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
      rfl
    rw [hprod, Polynomial.roots_multiset_prod_X_sub_C]
  rw [hspec]
  congr 1
  rw [poissonKernelOfRoots_def, hroots, Multiset.map_map]
  simp only [Function.comp_apply, Finset.sum_map_val]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hinner i, mul_one]

/-- Regularized `t → 1⁻` eigenvalue Poisson-kernel identity in Theorem 2.2 of Zhao
(`arXiv:2505.14947v1`): for `|t| < 1`, the Abel–Poisson regularized Fourier trace matches the
spectral Poisson-kernel integral against `g`, and both converge as `t → 1⁻` to the spectral sum. -/
theorem theorem_2_2_abelPoisson_eigenvalue_limit
    {U : ℝ → Matrix n n ℂ}
    (hUc : open scoped Matrix.Norms.Elementwise in ContDiff ℝ ∞ U)
    (hU : ∀ k : ℝ, U k ∈ Matrix.unitaryGroup n ℂ)
    (hsimple : HasSimpleUnitZeros U)
    (hsum : ∀ g : 𝓢(ℝ, ℂ), Summable (fun m : ℤ ↦ traceDist U m g))
    (g : 𝓢(ℝ, ℂ)) :
    (∀ {t : ℝ}, |t| < 1 →
      (1 / (2 * Real.pi : ℂ)) * ∑' m : ℤ, (t ^ m.natAbs : ℂ) * traceDist U m g =
        (1 / (2 * Real.pi : ℂ)) * ∫ k : ℝ, poissonKernelOfRoots t (U k) * g k) ∧
    Tendsto (fun t : ℝ ↦ (1 / (2 * Real.pi : ℂ)) * ∫ k : ℝ, poissonKernelOfRoots t (U k) * g k)
      (𝓝[<] 1)
      (𝓝 (∑' k₀ : {k₀ : ℝ // spectralDet U k₀ = 0},
        (1 / (‖eigenvalueSpeed U k₀.1‖ : ℂ)) * g k₀.1)) := by
  have hUc_cont : Continuous U := by open scoped Matrix.Norms.Elementwise in exact hUc.continuous
  have hid : ∀ {t : ℝ}, |t| < 1 →
      (1 / (2 * Real.pi : ℂ)) * ∑' m : ℤ, (t ^ m.natAbs : ℂ) * traceDist U m g =
        (1 / (2 * Real.pi : ℂ)) * ∫ k : ℝ, poissonKernelOfRoots t (U k) * g k := by
    intro t ht
    congr 1
    have htr : (∑' m : ℤ, (t ^ m.natAbs : ℂ) * traceDist U m g) =
        ∑' m : ℤ, (t ^ m.natAbs : ℂ) * ∫ k : ℝ, (U k ^ m * 1).trace * g k :=
      tsum_congr fun m ↦ by rw [traceDist_apply hUc_cont hU m g]; simp
    have hswap := tsum_abelPoisson_integral_eq_integral_tsum
      (A := fun _ ↦ (1 : Matrix n n ℂ)) hUc_cont hU continuous_const
      g.continuous (g.integrable.norm) zero_le_one
      (fun _ i j ↦ by
        by_cases hij : i = j
        · subst hij; simp
        · rw [Matrix.one_apply_ne hij]; simp)
      ht
    rw [htr, hswap]
    refine integral_congr_ae (.of_forall fun k ↦ ?_)
    have hpt := trace_abelPoisson_zpow_eq_poissonKernelOfRoots (hU k) ht
    have hc : (1 / (2 * Real.pi : ℂ)) ≠ 0 :=
      one_div_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    have hpt' : (∑' m : ℤ, (t ^ m.natAbs : ℂ) * (U k ^ m).trace) = poissonKernelOfRoots t (U k) :=
      mul_left_cancel₀ hc hpt
    simp only [mul_one, hpt']
  refine ⟨fun ht ↦ hid ht, ?_⟩
  obtain ⟨_, _, _, hpoint⟩ := theorem_2_2_unweighted_trace_formula hUc hU hsimple hsum
  have hlim_abel := (tendsto_const_nhds (x := (1 / (2 * Real.pi : ℂ)))).mul
    (tendsto_abelPoisson_tsum_of_summable (hsum g))
  rw [hpoint g] at hlim_abel
  refine hlim_abel.congr' ?_
  have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
    inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1)))
      self_mem_nhdsWithin
  filter_upwards [hmem] with t ht
  exact hid (abs_lt.mpr ⟨ht.1, ht.2⟩)

end UnweightedTraceFormula

end Papers.arxiv_2505_14947

end

end
