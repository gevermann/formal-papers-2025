module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Elokhin, "Asymptotics for a class of
   singular integrals of quotients with highly degenerate denominators", arXiv:2509.21604 (v1),
   https://arxiv.org/abs/2509.21604. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_21604/README.md.
-/

public import Papers.arxiv_2509_21604.ApplicationsAndRemarks
public import Papers.arxiv_2509_21604.FourWaveTorus
public import Papers.arxiv_2509_21604.MainAsymptotics

import Papers.arxiv_2509_21604.Remark12CounterexampleFamily
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Compactness.Compact
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Topology.Circle.AddCircle

/-!
# Counterexample to Remark 1.2 for Parameter-Varying Phases and Four-Wave Radius Collapse

Establishes two counterexamples concerning the parameter-uniform asymptotic claim in **Remark 1.2**
(`integrals_en_7_.tex` lines 100–102) of Alexey Elokhin, *Asymptotics for a class of singular
integrals of quotients with highly degenerate denominators* (`arXiv:2509.21604v1`), proved under
standard Lean axioms:

* `Papers.arxiv_2509_21604.not_remark_1_2_of_uniform_C5_Omega`: on the compact flat Riemannian
  22-torus `FourWaveTorusSpace 11` (`d = 22 \ge 4 \cdot 5`, `q = 5`, `\chi_{22, 20}(\nu) = 1`),
  there exist a compact parameter space `K`, a fixed `k`-independent `C^\infty` amplitude `F`, and
  a family `\Omega : K \to M \to \mathbb{R}` that is jointly `C^5`-continuous with uniform local
  `C^5` derivative bounds, nonempty zero sets, a nonempty critical zero set, and a uniform `q = 5`
  degeneracy lower bound on a uniform radius `r_0 > 0`, yet no `k`-independent constant `C > 0`
  holds in `\eqref{statement}` even at fixed `\rho = 0`.
* `Papers.arxiv_2509_21604.fourWaveTorus_no_uniform_degeneracy_radius`: in the four-wave torus
  model `fourWaveOmegaTorus k` (`n \ge 1`), pairs of distinct critical zeros collide arbitrarily
  closely as `k \to (\pi/2, \dots, \pi/2)`, ruling out any parameter-uniform degeneracy radius
  `r_0 > 0`.
-/

public section

open Bundle Filter MeasureTheory Metric Module Riemannian.Tensor Set TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal Topology
open scoped Papers.arxiv_2509_21604

noncomputable section

namespace Papers.arxiv_2509_21604

/-! ### Local chart transfer of uniform `C^5` convergence and injectivity on a small cube -/

/-- Local chart transfer of uniform `C^5` convergence around any target point `y₀`. -/
private lemma c5FamilyOmega_chart_uniform_approx (x₀ : FourWaveTorusSpace 11)
    {y₀ : E11} (hy₀ : y₀ ∈ (extChartAt (fourWaveModel 11) x₀).target) :
    ∃ r > 0, closedBall y₀ r ⊆ (extChartAt (fourWaveModel 11) x₀).target ∧
      ∃ C > 0, ∀ m : ℕ, ∀ j ≤ 5, ∀ y ∈ closedBall y₀ r,
        ‖iteratedFDeriv ℝ j
            (c5ModeOmega m ∘ (extChartAt (fourWaveModel 11) x₀).symm) y -
          iteratedFDeriv ℝ j
            (c5BaseOmega ∘ (extChartAt (fourWaveModel 11) x₀).symm) y‖ ≤
          C / ((m : ℝ) + 2) := by
  obtain ⟨C_Δ, hC_Δ_pos, hC_Δ⟩ := norm_iteratedFDeriv_c5DiffLift_le
  let e := extChartAt (fourWaveModel 11) x₀
  let p₀ := e.symm y₀
  obtain ⟨q₀, hq₀⟩ := surjective_fourWaveCover 11 p₀
  have hloc := isLocalDiffeomorph_fourWaveCover 11 ∞ (by simp) q₀
  let s := hloc.localInverse
  have hs_open : IsOpen s.source := hloc.localInverse_open_source
  have hp₀_mem : p₀ ∈ s.source := hq₀ ▸ hloc.localInverse_mem_source
  have htgt_open : IsOpen e.target := isOpen_extChartAt_target x₀
  have hsymm_cont : ContinuousOn e.symm e.target := continuousOn_extChartAt_symm x₀
  let N : Set E11 := e.target ∩ (e.symm ⁻¹' s.source)
  have hN_open : IsOpen N := hsymm_cont.isOpen_inter_preimage htgt_open hs_open
  have hy₀_N : y₀ ∈ N := ⟨hy₀, hp₀_mem⟩
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hN_open y₀ hy₀_N
  let r : ℝ := R / 2
  have hr_pos : 0 < r := half_pos hR_pos
  have hball_sub_N : closedBall y₀ r ⊆ N :=
    (closedBall_subset_ball (half_lt_self hR_pos)).trans hR_sub
  let φ : E11 → E11 := s ∘ e.symm
  have hφ_smooth : ContDiffOn ℝ ∞ φ N := by
    rw [← contMDiffOn_iff_contDiffOn]
    have he_smooth : ContMDiffOn 𝓘(ℝ, E11) (fourWaveModel 11) ∞ e.symm e.target :=
      contMDiffOn_extChartAt_symm x₀
    have hmap : MapsTo e.symm N s.source := fun y hy ↦ hy.2
    exact hloc.contMDiffOn_localInverse.comp (he_smooth.mono inter_subset_left) hmap
  have hφ_bd_each : ∀ i : ℕ, ∃ D ≥ 0, ∀ y ∈ closedBall y₀ r,
      ‖iteratedFDerivWithin ℝ i φ N y‖ ≤ D := by
    intro i
    have hcont : ContinuousOn (fun y : E11 ↦ ‖iteratedFDerivWithin ℝ i φ N y‖) (closedBall y₀ r) :=
      ((hφ_smooth.continuousOn_iteratedFDerivWithin (by simp) hN_open.uniqueDiffOn).mono
        hball_sub_N).norm
    obtain ⟨D, hD⟩ := (isCompact_closedBall y₀ r).exists_bound_of_continuousOn hcont
    refine ⟨max D 0, le_max_right _ _, fun y hy ↦ ?_⟩
    have h1 := hD y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  choose D hD0 hD using hφ_bd_each
  let D_max : ℝ := max 1 (∑ i ∈ Finset.range 6, D i)
  have hD_max_ge1 : 1 ≤ D_max := le_max_left _ _
  refine ⟨r, hr_pos, hball_sub_N.trans inter_subset_left, 120 * C_Δ * D_max ^ 5,
    by positivity, fun m j hj y hy ↦ ?_⟩
  have hyN : y ∈ N := hball_sub_N hy
  have hmode_cd : ContDiffAt ℝ ∞ (c5ModeOmega m ∘ e.symm) y := by
    have h1 : ContMDiffAt 𝓘(ℝ, E11) 𝓘(ℝ) ∞ (c5ModeOmega m ∘ e.symm) y :=
      (contMDiff_c5ModeOmega m _).comp y
        ((contMDiffOn_extChartAt_symm x₀).contMDiffAt (htgt_open.mem_nhds hyN.1))
    rwa [contMDiffAt_iff_contDiffAt] at h1
  have hbase_cd : ContDiffAt ℝ ∞ (c5BaseOmega ∘ e.symm) y := by
    have h1 : ContMDiffAt 𝓘(ℝ, E11) 𝓘(ℝ) ∞ (c5BaseOmega ∘ e.symm) y :=
      (contMDiff_c5BaseOmega _).comp y
        ((contMDiffOn_extChartAt_symm x₀).contMDiffAt (htgt_open.mem_nhds hyN.1))
    rwa [contMDiffAt_iff_contDiffAt] at h1
  have hsub_eq : iteratedFDeriv ℝ j (c5ModeOmega m ∘ e.symm) y -
      iteratedFDeriv ℝ j (c5BaseOmega ∘ e.symm) y =
      iteratedFDerivWithin ℝ j (c5DiffLift m ∘ φ) N y := by
    rw [← iteratedFDeriv_sub_apply (hmode_cd.of_le (by simp)) (hbase_cd.of_le (by simp))]
    have hev : (c5ModeOmega m ∘ e.symm - c5BaseOmega ∘ e.symm) =ᶠ[𝓝 y]
        (c5DiffLift m ∘ φ) := by
      filter_upwards [hN_open.mem_nhds hyN] with z hz
      have hcov_inv : fourWaveCover 11 (φ z) = e.symm z := hloc.localInverse_right_inv hz.2
      simp only [Pi.sub_apply, Function.comp_apply]
      rw [← hcov_inv, c5ModeOmega_sub_base_cover]
    rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
    have hcomp_cd : ContDiffAt ℝ j (c5DiffLift m ∘ φ) y :=
      ((contDiff_c5DiffLift m).contDiffAt.comp y
        (hφ_smooth.contDiffAt (hN_open.mem_nhds hyN))).of_le (by simp)
    exact (iteratedFDerivWithin_eq_iteratedFDeriv hN_open.uniqueDiffOn hcomp_cd hyN).symm
  rw [hsub_eq]
  have hcomp_bd := norm_iteratedFDerivWithin_comp_le
    (hg := (contDiff_c5DiffLift m).contDiffOn) (hf := hφ_smooth) (hn := by simp)
    (ht := uniqueDiffOn_univ) (hs := hN_open.uniqueDiffOn)
    (hst := mapsTo_univ φ N) (hx := hyN)
    (C := C_Δ / ((m : ℝ) + 2)) (D := D_max)
    (fun i hi ↦ by
      rw [iteratedFDerivWithin_univ]
      exact hC_Δ m i (hi.trans hj) (φ y))
    (fun i hi1 hij ↦ by
      have hmem : i ∈ Finset.range 6 := Finset.mem_range.mpr (by omega)
      have h1 : ‖iteratedFDerivWithin ℝ i φ N y‖ ≤ D_max :=
        ((hD i y hy).trans (Finset.single_le_sum (fun l _ ↦ hD0 l) hmem)).trans (le_max_right _ _)
      have h2 : D_max ≤ D_max ^ i := by simpa using pow_le_pow_right₀ hD_max_ge1 hi1
      exact h1.trans h2)
  refine hcomp_bd.trans ?_
  have hfac : (j.factorial : ℝ) ≤ 120 := by
    have hnat : j.factorial ≤ Nat.factorial 5 := Nat.factorial_le hj
    exact_mod_cast hnat
  have hpow : D_max ^ j ≤ D_max ^ 5 := pow_le_pow_right₀ hD_max_ge1 hj
  have h1 : (j.factorial : ℝ) * (C_Δ / ((m : ℝ) + 2)) * D_max ^ j ≤
      120 * (C_Δ / ((m : ℝ) + 2)) * D_max ^ 5 :=
    mul_le_mul (mul_le_mul_of_nonneg_right hfac (by positivity)) hpow (by positivity)
      (by positivity)
  have h2 : 120 * (C_Δ / ((m : ℝ) + 2)) * D_max ^ 5 = 120 * C_Δ * D_max ^ 5 / ((m : ℝ) + 2) := by
    ring
  linarith

private lemma continuous_uncurry_c5FamilyOmega :
    Continuous (Function.uncurry c5FamilyOmega) := by
  obtain ⟨C_Δ, hC_Δ_pos, hC_Δ⟩ := norm_iteratedFDeriv_c5DiffLift_le
  have hsup : ∀ m : ℕ, ∀ p : FourWaveTorusSpace 11,
      |c5ModeOmega m p - c5BaseOmega p| ≤ C_Δ / ((m : ℝ) + 2) := by
    intro m p
    obtain ⟨q, rfl⟩ := surjective_fourWaveCover 11 p
    rw [c5ModeOmega_sub_base_cover]
    have h := hC_Δ m 0 (by norm_num) q
    rwa [iteratedFDeriv_zero_eq_comp, Function.comp_apply, LinearIsometryEquiv.norm_map,
      Real.norm_eq_abs] at h
  rw [continuous_iff_continuousAt]
  rintro ⟨k, p⟩
  rcases k.2 with hk0 | ⟨m, hm⟩
  · have hk_eq : k = ⟨0, mem_insert 0 _⟩ := Subtype.ext hk0
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hbase_cont := Metric.continuousAt_iff.mp
      (contMDiff_c5BaseOmega.continuous.continuousAt (x := p)) (ε / 2) (half_pos hε)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hbase_cont
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * C_Δ / ε)
    let δ : ℝ := min δ₁ (1 / ((N : ℝ) + 2))
    refine ⟨δ, lt_min hδ₁_pos (by positivity), fun ⟨k', p'⟩ hdist ↦ ?_⟩
    have hp_dist : dist p' p < δ₁ :=
      ((le_max_right _ _).trans_lt hdist).trans_le (min_le_left _ _)
    have hk_dist : dist k' k < 1 / ((N : ℝ) + 2) :=
      ((le_max_left _ _).trans_lt hdist).trans_le (min_le_right _ _)
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, hk_eq, c5FamilyOmega_at_zero,
      Real.dist_eq]
    have hbase_lt : |c5BaseOmega p' - c5BaseOmega p| < ε / 2 := by
      simpa [Real.dist_eq] using hδ₁ hp_dist
    rcases k'.2 with hk'0 | ⟨m, hm⟩
    · have hk'_eq : k' = ⟨0, mem_insert 0 _⟩ := Subtype.ext hk'0
      rw [hk'_eq, c5FamilyOmega_at_zero]
      linarith
    · have hk'_eq : k' = ⟨1 / ((m : ℝ) + 2), mem_insert_of_mem 0 ⟨m, rfl⟩⟩ := Subtype.ext hm.symm
      rw [hk'_eq, c5FamilyOmega_at_mode]
      rw [Subtype.dist_eq, hk0, ← hm, Real.dist_eq, sub_zero,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 2))] at hk_dist
      have hmN : (N : ℝ) + 2 < (m : ℝ) + 2 := by
        rwa [one_div_lt_one_div (by positivity) (by positivity)] at hk_dist
      have hdiff_lt : |c5ModeOmega m p' - c5BaseOmega p'| < ε / 2 := by
        refine (hsup m p').trans_lt ?_
        rw [div_lt_iff₀ (by positivity)]
        have h1 : 2 * C_Δ < ((m : ℝ) + 2) * ε := by
          have hN' : 2 * C_Δ / ε < (m : ℝ) + 2 := by linarith
          exact (div_lt_iff₀ hε).mp hN'
        linarith
      have htri : |c5ModeOmega m p' - c5BaseOmega p| ≤
          |c5ModeOmega m p' - c5BaseOmega p'| + |c5BaseOmega p' - c5BaseOmega p| := by
        simpa using abs_add_le (c5ModeOmega m p' - c5BaseOmega p') (c5BaseOmega p' - c5BaseOmega p)
      linarith
  · have hk_eq : k = ⟨1 / ((m : ℝ) + 2), mem_insert_of_mem 0 ⟨m, rfl⟩⟩ := Subtype.ext hm.symm
    have hev : ∀ᶠ q : c5ParamSet × FourWaveTorusSpace 11 in 𝓝 (k, p),
        Function.uncurry c5FamilyOmega q = c5ModeOmega m q.2 := by
      have hnhds : {k' : c5ParamSet | k' = k} ×ˢ Set.univ ∈ 𝓝 (k, p) := by
        rw [nhds_prod_eq]
        exact Filter.prod_mem_prod (hk_eq ▸ c5ParamSet_eq_eventually m) Filter.univ_mem
      filter_upwards [hnhds] with q hq
      rw [Function.uncurry_apply_pair, hq.1, hk_eq, c5FamilyOmega_at_mode]
    have hcont_m : ContinuousAt
        (fun q : c5ParamSet × FourWaveTorusSpace 11 ↦ c5ModeOmega m q.2) (k, p) :=
      ((contMDiff_c5ModeOmega m).continuous.comp continuous_snd).continuousAt
    exact hcont_m.congr (hev.mono fun _ h ↦ h.symm)

private lemma c5FamilyOmega_uniform_chart_bounds (x₀ : FourWaveTorusSpace 11) :
    ∃ V ∈ 𝓝 x₀, V ⊆ (extChartAt (fourWaveModel 11) x₀).source ∧
      ∃ B > 0, ∀ k : c5ParamSet, ∀ y ∈ extChartAt (fourWaveModel 11) x₀ '' V, ∀ j ≤ 5,
        ‖iteratedFDeriv ℝ j (c5FamilyOmega k ∘ (extChartAt (fourWaveModel 11) x₀).symm) y‖ ≤ B := by
  let e := extChartAt (fourWaveModel 11) x₀
  let y₀ := e x₀
  have hy₀ : y₀ ∈ e.target := e.map_source (mem_extChartAt_source x₀)
  obtain ⟨r, hr_pos, hr_sub, C, hC_pos, happrox⟩ := c5FamilyOmega_chart_uniform_approx x₀ hy₀
  have hbase_cd : ContDiffOn ℝ ∞ (c5BaseOmega ∘ e.symm) e.target := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact contMDiff_c5BaseOmega.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)
  have hbase_bd_each : ∀ j : ℕ, ∃ M ≥ 0, ∀ y ∈ closedBall y₀ r,
      ‖iteratedFDeriv ℝ j (c5BaseOmega ∘ e.symm) y‖ ≤ M := by
    intro j
    have htgt_open : IsOpen e.target := isOpen_extChartAt_target x₀
    have hcont : ContinuousOn (fun y : E11 ↦ ‖iteratedFDeriv ℝ j (c5BaseOmega ∘ e.symm) y‖)
        (closedBall y₀ r) := by
      have h1 : ContinuousOn
          (fun y : E11 ↦ ‖iteratedFDerivWithin ℝ j (c5BaseOmega ∘ e.symm) e.target y‖)
          (closedBall y₀ r) :=
        ((hbase_cd.continuousOn_iteratedFDerivWithin (by simp) htgt_open.uniqueDiffOn).mono
          hr_sub).norm
      refine h1.congr fun y hy ↦ ?_
      have hy_t : y ∈ e.target := hr_sub hy
      dsimp only
      rw [iteratedFDerivWithin_eq_iteratedFDeriv htgt_open.uniqueDiffOn
        ((hbase_cd.contDiffAt (htgt_open.mem_nhds hy_t)).of_le (by simp)) hy_t]
    obtain ⟨M, hM⟩ := (isCompact_closedBall y₀ r).exists_bound_of_continuousOn hcont
    refine ⟨max M 0, le_max_right _ _, fun y hy ↦ ?_⟩
    have h1 := hM y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  choose M hM0 hM using hbase_bd_each
  let V : Set (FourWaveTorusSpace 11) := e.source ∩ (e ⁻¹' ball y₀ r)
  have hV_mem : V ∈ 𝓝 x₀ := by
    have hcont : ContinuousAt e x₀ := continuousAt_extChartAt x₀
    exact Filter.inter_mem (extChartAt_source_mem_nhds x₀)
      (hcont.preimage_mem_nhds (Metric.ball_mem_nhds y₀ hr_pos))
  refine ⟨V, hV_mem, inter_subset_left, 1 + C + ∑ j ∈ Finset.range 6, M j,
    by
      have hsum0 : 0 ≤ ∑ j ∈ Finset.range 6, M j := Finset.sum_nonneg fun j _ ↦ hM0 j
      linarith,
    fun k y hy j hj ↦ ?_⟩
  obtain ⟨x, hxV, rfl⟩ := hy
  have hy_cb : e x ∈ closedBall y₀ r := ball_subset_closedBall hxV.2
  have hmem : j ∈ Finset.range 6 := Finset.mem_range.mpr (by omega)
  have hMj : M j ≤ ∑ l ∈ Finset.range 6, M l := Finset.single_le_sum (fun l _ ↦ hM0 l) hmem
  rcases k.2 with hk0 | ⟨m, hm⟩
  · have hk_eq : k = ⟨0, mem_insert 0 _⟩ := Subtype.ext hk0
    have hfn : c5FamilyOmega k ∘ e.symm = c5BaseOmega ∘ e.symm :=
      funext fun z ↦ by
        dsimp only [Function.comp_apply]
        rw [hk_eq, c5FamilyOmega_at_zero]
    rw [hfn]
    linarith [hM j (e x) hy_cb]
  · have hk_eq : k = ⟨1 / ((m : ℝ) + 2), mem_insert_of_mem 0 ⟨m, rfl⟩⟩ := Subtype.ext hm.symm
    have hfn : c5FamilyOmega k ∘ e.symm = c5ModeOmega m ∘ e.symm :=
      funext fun z ↦ by
        dsimp only [Function.comp_apply]
        rw [hk_eq, c5FamilyOmega_at_mode]
    rw [hfn]
    have hdiff := happrox m j hj (e x) hy_cb
    have hdiv_le : C / ((m : ℝ) + 2) ≤ C :=
      div_le_self hC_pos.le (by linarith : (1 : ℝ) ≤ (m : ℝ) + 2)
    have htri := norm_le_norm_sub_add
      (iteratedFDeriv ℝ j (c5ModeOmega m ∘ e.symm) (e x))
      (iteratedFDeriv ℝ j (c5BaseOmega ∘ e.symm) (e x))
    linarith [hM j (e x) hy_cb]

private lemma c5FamilyOmega_chart_continuousOn (x₀ : FourWaveTorusSpace 11) {j : ℕ} (hj : j ≤ 5) :
    ContinuousOn
      (fun p : c5ParamSet × E11 ↦
        iteratedFDeriv ℝ j (c5FamilyOmega p.1 ∘ (extChartAt (fourWaveModel 11) x₀).symm) p.2)
      (Set.univ ×ˢ (extChartAt (fourWaveModel 11) x₀).target) := by
  let e := extChartAt (fourWaveModel 11) x₀
  have htgt_open : IsOpen e.target := isOpen_extChartAt_target x₀
  refine ContinuousOn.congr (f := fun p : c5ParamSet × E11 ↦
      iteratedFDeriv ℝ j (c5FamilyOmega p.1 ∘ e.symm) p.2) ?_ (fun _ _ ↦ rfl)
  intro ⟨k, y₀⟩ ⟨_, hy₀⟩
  refine ContinuousAt.continuousWithinAt ?_
  have hbase_cd : ContDiffOn ℝ ∞ (c5BaseOmega ∘ e.symm) e.target := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact contMDiff_c5BaseOmega.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)
  have hbase_cont :
      ContinuousAt (fun y : E11 ↦ iteratedFDeriv ℝ j (c5BaseOmega ∘ e.symm) y) y₀ := by
    have h1 := (hbase_cd.continuousOn_iteratedFDerivWithin (m := j) (by simp)
      htgt_open.uniqueDiffOn).continuousAt (htgt_open.mem_nhds hy₀)
    refine h1.congr ?_
    filter_upwards [htgt_open.mem_nhds hy₀] with y hy
    exact iteratedFDerivWithin_eq_iteratedFDeriv htgt_open.uniqueDiffOn
      ((hbase_cd.contDiffAt (htgt_open.mem_nhds hy)).of_le (by simp)) hy
  rcases k.2 with hk0 | ⟨m, hm⟩
  · have hk_eq : k = ⟨0, mem_insert 0 _⟩ := Subtype.ext hk0
    obtain ⟨r, hr_pos, _, C, hC_pos, happrox⟩ := c5FamilyOmega_chart_uniform_approx x₀ hy₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hbase_cont (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * C / ε)
    let δ : ℝ := min (min δ₁ r) (1 / ((N : ℝ) + 2))
    refine ⟨δ, lt_min (lt_min hδ₁_pos hr_pos) (by positivity), fun ⟨k', y'⟩ hdist ↦ ?_⟩
    have hy_δ₁ : dist y' y₀ < δ₁ :=
      ((le_max_right _ _).trans_lt hdist).trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hy_r : y' ∈ closedBall y₀ r := by
      have h : dist y' y₀ < r :=
        ((le_max_right _ _).trans_lt hdist).trans_le ((min_le_left _ _).trans (min_le_right _ _))
      exact Metric.mem_closedBall.mpr h.le
    have hk_dist : dist k' k < 1 / ((N : ℝ) + 2) :=
      ((le_max_left _ _).trans_lt hdist).trans_le (min_le_right _ _)
    have hfn0 : c5FamilyOmega k ∘ e.symm = c5BaseOmega ∘ e.symm :=
      funext fun z ↦ by
        dsimp only [Function.comp_apply]
        rw [hk_eq, c5FamilyOmega_at_zero]
    rw [hfn0]
    have hbase_lt : dist (iteratedFDeriv ℝ j (c5BaseOmega ∘ e.symm) y')
        (iteratedFDeriv ℝ j (c5BaseOmega ∘ e.symm) y₀) < ε / 2 := hδ₁ hy_δ₁
    rcases k'.2 with hk'0 | ⟨m, hm⟩
    · have hk'_eq : k' = ⟨0, mem_insert 0 _⟩ := Subtype.ext hk'0
      have hfn' : c5FamilyOmega k' ∘ e.symm = c5BaseOmega ∘ e.symm :=
        funext fun z ↦ by
          dsimp only [Function.comp_apply]
          rw [hk'_eq, c5FamilyOmega_at_zero]
      rw [hfn']
      linarith
    · have hk'_eq : k' = ⟨1 / ((m : ℝ) + 2), mem_insert_of_mem 0 ⟨m, rfl⟩⟩ := Subtype.ext hm.symm
      have hfn' : c5FamilyOmega k' ∘ e.symm = c5ModeOmega m ∘ e.symm :=
        funext fun z ↦ by
          dsimp only [Function.comp_apply]
          rw [hk'_eq, c5FamilyOmega_at_mode]
      rw [hfn']
      rw [Subtype.dist_eq, hk0, ← hm, Real.dist_eq, sub_zero,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 2))] at hk_dist
      have hmN : (N : ℝ) + 2 < (m : ℝ) + 2 := by
        rwa [one_div_lt_one_div (by positivity) (by positivity)] at hk_dist
      have hdiff_lt : dist (iteratedFDeriv ℝ j (c5ModeOmega m ∘ e.symm) y')
          (iteratedFDeriv ℝ j (c5BaseOmega ∘ e.symm) y') < ε / 2 := by
        rw [dist_eq_norm]
        refine (happrox m j hj y' hy_r).trans_lt ?_
        rw [div_lt_iff₀ (by positivity)]
        have h1 : 2 * C < ((m : ℝ) + 2) * ε := by
          have hN' : 2 * C / ε < (m : ℝ) + 2 := by linarith
          exact (div_lt_iff₀ hε).mp hN'
        linarith
      exact (dist_triangle _ (iteratedFDeriv ℝ j (c5BaseOmega ∘ e.symm) y') _).trans_lt
        (by linarith)
  · have hk_eq : k = ⟨1 / ((m : ℝ) + 2), mem_insert_of_mem 0 ⟨m, rfl⟩⟩ := Subtype.ext hm.symm
    have hmode_cd : ContDiffOn ℝ ∞ (c5ModeOmega m ∘ e.symm) e.target := by
      rw [← contMDiffOn_iff_contDiffOn]
      exact (contMDiff_c5ModeOmega m).comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)
    have hmode_cont :
        ContinuousAt (fun y : E11 ↦ iteratedFDeriv ℝ j (c5ModeOmega m ∘ e.symm) y) y₀ := by
      have h1 := (hmode_cd.continuousOn_iteratedFDerivWithin (m := j) (by simp)
        htgt_open.uniqueDiffOn).continuousAt (htgt_open.mem_nhds hy₀)
      refine h1.congr ?_
      filter_upwards [htgt_open.mem_nhds hy₀] with y hy
      exact iteratedFDerivWithin_eq_iteratedFDeriv htgt_open.uniqueDiffOn
        ((hmode_cd.contDiffAt (htgt_open.mem_nhds hy)).of_le (by simp)) hy
    have hev : ∀ᶠ q : c5ParamSet × E11 in 𝓝 (k, y₀),
        iteratedFDeriv ℝ j (c5FamilyOmega q.1 ∘ e.symm) q.2 =
          iteratedFDeriv ℝ j (c5ModeOmega m ∘ e.symm) q.2 := by
      have hnhds : {k' : c5ParamSet | k' = k} ×ˢ Set.univ ∈ 𝓝 (k, y₀) := by
        rw [nhds_prod_eq]
        exact Filter.prod_mem_prod (hk_eq ▸ c5ParamSet_eq_eventually m) Filter.univ_mem
      filter_upwards [hnhds] with q hq
      have hfn : c5FamilyOmega q.1 ∘ e.symm = c5ModeOmega m ∘ e.symm :=
        funext fun z ↦ by
          dsimp only [Function.comp_apply]
          rw [show q.1 = k from hq.1, hk_eq, c5FamilyOmega_at_mode]
      rw [hfn]
    exact (hmode_cont.comp continuous_snd.continuousAt).congr (hev.mono fun _ h ↦ h.symm)

private lemma fourWaveCover11_injOn_cube {r : ℝ} (hr : r ≤ 1) :
    InjOn (fourWaveCover 11)
      ({q : E11 | (∀ i : Fin 11, q.1 i ∈ Ioo (-r) r) ∧ (∀ i : Fin 11, q.2 i ∈ Ioo (-r) r)}) := by
  intro q₁ hq₁ q₂ hq₂ heq
  have hof := congrArg TauCeti.WithMetric.ofWithMetric heq
  simp only [ofWithMetric_fourWaveCover, Prod.mk.injEq] at hof
  have hcoord : ∀ a b : ℝ, a ∈ Ioo (-r) r → b ∈ Ioo (-r) r →
      (a : AddCircle (2 * Real.pi)) = (b : AddCircle (2 * Real.pi)) → a = b := by
    intro a b ha hb hab
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hab
    obtain ⟨z, hz⟩ := hab
    have hdiff : |b - a| < 2 * Real.pi := by
      have h1 : |b - a| < 2 * r := abs_lt.mpr ⟨by linarith [ha.2, hb.1], by linarith [ha.1, hb.2]⟩
      linarith [Real.pi_gt_three]
    have hz0 : z = 0 := by
      by_contra hzne
      have habs : (1 : ℝ) ≤ |(z : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |z| := Int.one_le_abs hzne
        exact_mod_cast h1
      have hba : b - a = (z : ℝ) * (2 * Real.pi) := by
        have h1 : -a + b = (z : ℝ) * (2 * Real.pi) := by simpa [zsmul_eq_mul] using hz.symm
        linarith
      rw [hba, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hdiff
      nlinarith [Real.pi_gt_three]
    subst hz0
    simp only [zero_zsmul] at hz
    linarith [neg_add_eq_zero.mp hz.symm]
  refine Prod.ext (funext fun i ↦ hcoord _ _ (hq₁.1 i) (hq₂.1 i) ?_)
    (funext fun i ↦ hcoord _ _ (hq₁.2 i) (hq₂.2 i) ?_)
  · simpa only [torus2PiCover_apply] using congrFun hof.1 i
  · simpa only [torus2PiCover_apply] using congrFun hof.2 i

/-! ### Theorem 1: Counterexample to Remark 1.2 for uniform-`C^5` varying `\Omega_k` -/

/-- **Counterexample to Remark 1.2 (`integrals_en_7_.tex` lines 100–102) for parameter-varying
phases `\Omega_k`**: on the compact flat Riemannian 22-torus `FourWaveTorusSpace 11`
(`d = 22 \ge 4 \cdot 5`, `\chi_{22, 20}(\nu) = 1`), even with a compact parameter space `K`, a
fixed `k`-independent `C^\infty` amplitude `F`, and a family `\Omega : K \to M \to \mathbb{R}`
that is jointly `C^5`-continuous with uniform local `C^5` derivative bounds, nonempty zero sets,
a nonempty critical zero set, and a uniform `q = 5` degeneracy lower bound on a uniform radius
`r_0 > 0`, no `k`-independent constant `C > 0` exists in `\eqref{statement}` even at fixed
`\rho = 0`. -/
theorem not_remark_1_2_of_uniform_C5_Omega :
    ∃ (K : Type) (_ : TopologicalSpace K) (_ : CompactSpace K)
      (F : FourWaveTorusSpace 11 → ℝ) (Ω : K → FourWaveTorusSpace 11 → ℝ)
      (hΩ : ∀ k : K, ContMDiff (fourWaveModel 11) 𝓘(ℝ) 5 (Ω k)),
      ContMDiff (fourWaveModel 11) 𝓘(ℝ) 2 F ∧
      Continuous (Function.uncurry Ω) ∧
      (∀ x₀ : FourWaveTorusSpace 11, ∃ V ∈ 𝓝 x₀, V ⊆ (extChartAt (fourWaveModel 11) x₀).source ∧
        ∃ B > 0, ∀ k : K, ∀ y ∈ extChartAt (fourWaveModel 11) x₀ '' V, ∀ j ≤ 5,
          ‖iteratedFDeriv ℝ j (Ω k ∘ (extChartAt (fourWaveModel 11) x₀).symm) y‖ ≤ B) ∧
      (∀ x₀ : FourWaveTorusSpace 11, ∀ j ≤ 5,
        ContinuousOn
          (fun p : K × ((Fin 11 → ℝ) × (Fin 11 → ℝ)) ↦
            iteratedFDeriv ℝ j (Ω p.1 ∘ (extChartAt (fourWaveModel 11) x₀).symm) p.2)
          (Set.univ ×ˢ (extChartAt (fourWaveModel 11) x₀).target)) ∧
      (∀ k : K, (zeroLevelSet (Ω k)).Nonempty) ∧
      (∃ k₀ : K, (criticalZeroSet (fourWaveModel 11) (Ω k₀)).Nonempty) ∧
      (∃ C_deg > 0,
        HasUniformDegeneracyLowerBound (I := fourWaveModel 11) Ω C_deg 5 ∧
        ∃ r₀ > 0, ∀ k : K, ∀ a ∈ criticalZeroSet (fourWaveModel 11) (Ω k),
          ∀ b : FourWaveTorusSpace 11, (edist a b).toReal < r₀ →
            C_deg * (edist a b).toReal ^ (5 : ℝ) ≤
              covectorNormGrad (I := fourWaveModel 11) (Ω k) b) ∧
      ¬ ∃ C > 0, ∀ k : K, ∀ {ν : ℝ}, 0 < ν → ν ≤ 1 / 2 →
        |singularIntegral (fourWaveModel 11) (FourWaveTorusSpace 11) F (Ω k) 0 ν -
          ν⁻¹ * Real.exp (-|(0 : ℝ)|) *
            asymptoticIntegral (fourWaveModel 11) (FourWaveTorusSpace 11)
              toContMDiffRiemannianMetric F (Ω k) (hΩ k)| ≤
          C * chiFactor (Module.finrank ℝ ((Fin 11 → ℝ) × (Fin 11 → ℝ)) : ℝ) (4 * 5) ν := by
  have _ : CompactSpace (FourWaveTorusSpace 11) :=
    (TauCeti.WithMetric.homeomorph (fourWaveProdMetric 11)).symm.compactSpace
  have _ : CompactSpace c5ParamSet := isCompact_iff_compactSpace.mp isCompact_c5ParamSet
  have hunif_rad : ∀ k : c5ParamSet, ∀ a ∈ criticalZeroSet (fourWaveModel 11) (c5FamilyOmega k),
      ∀ b : FourWaveTorusSpace 11, (edist a b).toReal < 1 / 20 →
        (1 / 128 : ℝ) * (edist a b).toReal ^ (5 : ℝ) ≤
          covectorNormGrad (I := fourWaveModel 11) (c5FamilyOmega k) b := by
    intro k a ha b hb
    rcases k.2 with hk0 | ⟨m, hm⟩
    · have hk_eq : k = ⟨0, mem_insert 0 _⟩ := Subtype.ext hk0
      have hfn : c5FamilyOmega k = c5BaseOmega :=
        funext fun p ↦ by rw [hk_eq, c5FamilyOmega_at_zero]
      rw [hfn] at ha ⊢
      rw [criticalZeroSet_c5BaseOmega, mem_singleton_iff] at ha
      subst ha
      exact c5BaseOmega_degeneracy_radius b hb
    · have hk_eq : k = ⟨1 / ((m : ℝ) + 2), mem_insert_of_mem 0 ⟨m, rfl⟩⟩ := Subtype.ext hm.symm
      have hfn : c5FamilyOmega k = c5ModeOmega m :=
        funext fun p ↦ by rw [hk_eq, c5FamilyOmega_at_mode]
      rw [hfn, criticalZeroSet_c5ModeOmega_eq_empty] at ha
      exact ha.elim
  have hcrit_nonempty : ∃ k₀ : c5ParamSet,
      (criticalZeroSet (fourWaveModel 11) (c5FamilyOmega k₀)).Nonempty := by
    refine ⟨⟨0, mem_insert 0 _⟩, fourWaveCover 11 (0, 0), ?_⟩
    have hfn : c5FamilyOmega ⟨0, mem_insert 0 _⟩ = c5BaseOmega :=
      funext c5FamilyOmega_at_zero
    rw [hfn, criticalZeroSet_c5BaseOmega]
    exact mem_singleton _
  refine ⟨c5ParamSet, inferInstance, inferInstance, c5AmpF, c5FamilyOmega, contMDiff_c5FamilyOmega,
    contMDiff_c5AmpF, continuous_uncurry_c5FamilyOmega, c5FamilyOmega_uniform_chart_bounds,
    fun x₀ _ hj ↦ c5FamilyOmega_chart_continuousOn x₀ hj, zeroLevelSet_c5FamilyOmega_nonempty,
    hcrit_nonempty, ⟨1 / 128, by norm_num, ?_, 1 / 20, by norm_num, hunif_rad⟩, ?_⟩
  · intro k a ha
    refine ⟨Metric.ball a (1 / 20), Metric.ball_mem_nhds a (by norm_num), fun b hb ↦ ?_⟩
    have hdist : (edist a b).toReal < 1 / 20 := by
      have h1 : dist a b < 1 / 20 := by simpa [Metric.mem_ball, dist_comm] using hb
      rwa [edist_dist, ENNReal.toReal_ofReal dist_nonneg]
    exact hunif_rad k a ha b hdist
  · rintro ⟨C, hC_pos, hC_all⟩
    let μ := TauCeti.riemannianVolume (fourWaveModel 11) (FourWaveTorusSpace 11)
    have _ : IsLocallyFiniteMeasure μ := TauCeti.isLocallyFiniteMeasure_riemannianVolume
    have _ : IsFiniteMeasure μ := CompactSpace.isFiniteMeasure
    let c₀ : ℝ := (1 / 5 : ℝ) ^ 22 * 50
    have hc₀_pos : 0 < c₀ := by positivity
    obtain ⟨m, hm⟩ := exists_nat_gt (C / c₀)
    let k_m : c5ParamSet := ⟨1 / ((m : ℝ) + 2), mem_insert_of_mem 0 ⟨m, rfl⟩⟩
    have hfn_m : c5FamilyOmega k_m = c5ModeOmega m :=
      funext fun p ↦ c5FamilyOmega_at_mode m p
    let ν : ℝ := c5Eps m
    have hν_pos : 0 < ν := c5Eps_pos m
    have hν_half : ν ≤ 1 / 2 := c5Eps_le_half m
    have hasymp0 : asymptoticIntegral (fourWaveModel 11) (FourWaveTorusSpace 11)
        toContMDiffRiemannianMetric c5AmpF (c5FamilyOmega k_m)
        (contMDiff_c5FamilyOmega k_m) = 0 := by
      change Real.pi * ∫ y : regularZeroSet (fourWaveModel 11) (c5FamilyOmega k_m),
        c5AmpF y.1 / covectorNormGrad (I := fourWaveModel 11) (c5FamilyOmega k_m) y.1
        ∂regularZeroVolume toContMDiffRiemannianMetric (contMDiff_c5FamilyOmega k_m) = 0
      have hzero : (fun y : regularZeroSet (fourWaveModel 11) (c5FamilyOmega k_m) ↦
          c5AmpF y.1 / covectorNormGrad (I := fourWaveModel 11) (c5FamilyOmega k_m) y.1) =
          fun _ ↦ 0 := by
        ext y
        have hΩ0 : c5ModeOmega m y.1 = 0 :=
          (congrFun hfn_m y.1).symm.trans ((mem_regularZeroSet _).mp y.2).1
        have hR1 : 1 ≤ torusRadial y.1 := c5ModeOmega_zero_implies_radial_ge_one m hΩ0
        rw [c5AmpF_eq_zero_of_ge (by linarith), zero_div]
      rw [hzero, integral_zero, mul_zero]
    let a_m : ℝ := c5Delta m / 10
    have ha_pos : 0 < a_m := div_pos (c5Delta_pos m) (by norm_num)
    have ha_le1 : a_m ≤ 1 := by
      dsimp only [a_m]
      linarith [c5Delta_le m]
    let Q : Set E11 :=
      (Set.pi Set.univ fun _ : Fin 11 ↦ Ioo (-a_m) a_m) ×ˢ
        (Set.pi Set.univ fun _ : Fin 11 ↦ Ioo (-a_m) a_m)
    have hQ_sub : Q ⊆ {q : E11 |
        (∀ i : Fin 11, q.1 i ∈ Ioo (-a_m) a_m) ∧ (∀ i : Fin 11, q.2 i ∈ Ioo (-a_m) a_m)} := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      exact ⟨fun i ↦ hx i (mem_univ i), fun i ↦ hy i (mem_univ i)⟩
    have hQ_open : IsOpen Q :=
      (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo).prod
        (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo)
    have hQ_meas : MeasurableSet Q := hQ_open.measurableSet
    have hS_open : IsOpen (fourWaveCover 11 '' Q) :=
      (isLocalDiffeomorph_fourWaveCover 11 1 le_rfl).isOpenMap Q hQ_open
    have hS_meas : MeasurableSet (fourWaveCover 11 '' Q) := hS_open.measurableSet
    let b_std := (Pi.basisFun ℝ (Fin 11)).prod (Pi.basisFun ℝ (Fin 11))
    have hvol_eq : μ (fourWaveCover 11 '' Q) = b_std.addHaar Q := by
      have h1 := b_std.setLIntegral_riemannianVolume_image_of_injOn
        (I := fourWaveModel 11) (M := FourWaveTorusSpace 11)
        rfl hQ_meas
        ((fourWaveCover11_injOn_cube ha_le1).mono hQ_sub)
        (fun q _ ↦ ((contMDiff_fourWaveCover 11 1) q).mdifferentiableAt one_ne_zero)
        (fun _ ↦ (1 : ℝ≥0∞))
      simp only [lintegral_one, Measure.restrict_apply_univ, mul_one] at h1
      rw [h1]
      have hjac : ∀ q ∈ Q, ENNReal.ofReal
          (TauCeti.riemannianJacobian (I := fourWaveModel 11) b_std (fourWaveCover 11) q) = 1 := by
        intro q _
        rw [TauCeti.riemannianJacobian_eq_sqrt_det_gram]
        have hgram : Matrix.gram ℝ (fun i ↦ mfderiv 𝓘(ℝ, E11)
            (fourWaveModel 11) (fourWaveCover 11) q (b_std i)) = 1 := by
          have hid : ∀ i : Fin 11 ⊕ Fin 11, mfderiv 𝓘(ℝ, E11)
              (fourWaveModel 11) (fourWaveCover 11) q (b_std i) =
              (b_std i : TangentSpace (fourWaveModel 11) (fourWaveCover 11 q)) := fun i ↦ by
            rw [mfderiv_fourWaveCover]; rfl
          ext i j
          rw [Matrix.gram_apply, inner_fourWaveTorusSpace, hid i, hid j, Matrix.one_apply]
          rcases i with i | i <;> rcases j with j | j <;>
            simp [b_std, Pi.basisFun_apply, Pi.single_apply, eq_comm]
        rw [hgram, Matrix.det_one, Real.sqrt_one, ENNReal.ofReal_one]
      rw [setLIntegral_congr_fun hQ_meas hjac, setLIntegral_one]
    have haddHaar_eq : b_std.addHaar = (volume : Measure E11) := by
      have _ : (volume : Measure (Fin 11 → ℝ)).IsAddHaarMeasure :=
        MeasureTheory.isAddHaarMeasure_volume_pi (Fin 11)
      have _ : (volume : Measure E11).IsAddHaarMeasure := by
        rw [Measure.volume_eq_prod]; infer_instance
      have hpar : volume (parallelepiped (⇑b_std : (Fin 11 ⊕ Fin 11) → _)) = 1 := by
        have heq : parallelepiped (⇑b_std : (Fin 11 ⊕ Fin 11) → _) =
            (Set.pi Set.univ fun _ : Fin 11 ↦ Icc (0 : ℝ) 1) ×ˢ
              (Set.pi Set.univ fun _ : Fin 11 ↦ Icc (0 : ℝ) 1) := by
          ext ⟨x, y⟩
          simp only [parallelepiped_basis_eq, Set.mem_prod, Set.mem_univ_pi, Set.mem_Icc]
          constructor
          · intro h
            exact ⟨fun i ↦ by simpa [b_std] using h (Sum.inl i),
              fun i ↦ by simpa [b_std] using h (Sum.inr i)⟩
          · rintro ⟨hx, hy⟩ (i | i)
            · simpa [b_std] using hx i
            · simpa [b_std] using hy i
        rw [heq, Measure.volume_eq_prod, Measure.prod_prod, MeasureTheory.volume_pi_pi]
        simp [Real.volume_Icc]
      have hsmul := Measure.isAddLeftInvariant_eq_smul_of_innerRegular
        b_std.addHaar (volume : Measure E11)
      have hval := congrArg (fun ν' : Measure E11 ↦
        ν' (parallelepiped (⇑b_std : (Fin 11 ⊕ Fin 11) → _))) hsmul
      rw [b_std.addHaar_self, smul_apply, hpar, ENNReal.smul_def, smul_eq_mul, mul_one] at hval
      have hc1 : b_std.addHaar.addHaarScalarFactor (volume : Measure E11) = 1 :=
        ENNReal.coe_eq_one.mp hval.symm
      rw [hsmul, hc1, one_smul]
    have hvol_Q : (b_std.addHaar Q).toReal = (2 * a_m) ^ 22 := by
      rw [haddHaar_eq]
      dsimp only [Q]
      rw [Measure.volume_eq_prod, Measure.prod_prod, MeasureTheory.volume_pi_pi]
      simp only [Real.volume_Ioo, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rw [← pow_add, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
    let g_int : FourWaveTorusSpace 11 → ℝ :=
      fun p ↦ (c5AmpF p * Real.cos (0 * ν⁻¹ * c5FamilyOmega k_m p)) /
        (c5FamilyOmega k_m p ^ 2 + ν ^ 2)
    have hg_nonneg : ∀ p, 0 ≤ g_int p := fun p ↦ by
      dsimp only [g_int]
      rw [zero_mul, zero_mul, Real.cos_zero, mul_one]
      exact div_nonneg (c5AmpF_nonneg p) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hg_cont : Continuous g_int := by
      dsimp only [g_int]
      have hΩ_cont : Continuous (c5FamilyOmega k_m) := (contMDiff_c5FamilyOmega k_m).continuous
      exact (contMDiff_c5AmpF.continuous.mul (Real.continuous_cos.comp
        (continuous_const.mul hΩ_cont))).div
        ((hΩ_cont.pow 2).add continuous_const) fun p ↦
          ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hν_pos))
    have hg_int : Integrable g_int μ :=
      hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hg_on_Q : ∀ p ∈ fourWaveCover 11 '' Q, 1 / (2 * ν ^ 2) ≤ g_int p := by
      rintro _ ⟨⟨x, y⟩, hq, rfl⟩
      have hR_le : torusRadial (fourWaveCover 11 (x, y)) ≤ c5Scale m / 2 := by
        have hR_sum : torusRadialLift (x, y) =
            ∑ i : Fin 11, ((1 - Real.cos (x i)) + (1 - Real.cos (y i))) := rfl
        rw [torusRadial_comp_cover, hR_sum]
        have hsum : ∑ i : Fin 11, ((1 - Real.cos (x i)) + (1 - Real.cos (y i))) ≤
            ∑ _i : Fin 11, (a_m ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hxi := hq.1 i (mem_univ i)
          have hyi := hq.2 i (mem_univ i)
          have hx_sq : x i ^ 2 ≤ a_m ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_lt.mpr ⟨hxi.1, hxi.2⟩).le 2
          have hy_sq : y i ^ 2 ≤ a_m ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_lt.mpr ⟨hyi.1, hyi.2⟩).le 2
          linarith [one_sub_cos_le_half_sq (x i), one_sub_cos_le_half_sq (y i)]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat] at hsum
        have ha_sq : a_m ^ 2 = c5Scale m / 100 := by
          dsimp only [a_m]
          rw [c5Scale_eq_sq]
          ring
        linarith [hsum, ha_sq, c5Scale_pos m]
      have hΩ_val : c5FamilyOmega k_m (fourWaveCover 11 (x, y)) = ν := by
        rw [hfn_m, c5ModeOmega_eq_eps_of_radial_le m hR_le]
      have hF_val : c5AmpF (fourWaveCover 11 (x, y)) = 1 :=
        c5AmpF_eq_one_of_le (by linarith [c5Scale_le m])
      dsimp only [g_int]
      rw [zero_mul, zero_mul, Real.cos_zero, mul_one, hF_val, hΩ_val, show ν ^ 2 + ν ^ 2 =
        2 * ν ^ 2 by ring]
    have hsing_ge : c₀ * ((m : ℝ) + 2) ^ 2 ≤
        singularIntegral (fourWaveModel 11) (FourWaveTorusSpace 11)
          c5AmpF (c5FamilyOmega k_m) 0 ν := by
      change c₀ * ((m : ℝ) + 2) ^ 2 ≤ ∫ p, g_int p ∂μ
      have h1 : ∫ p in fourWaveCover 11 '' Q, g_int p ∂μ ≤ ∫ p, g_int p ∂μ :=
        setIntegral_le_integral hg_int (ae_of_all _ hg_nonneg)
      have h2 : ∫ p in fourWaveCover 11 '' Q, (1 / (2 * ν ^ 2)) ∂μ ≤
          ∫ p in fourWaveCover 11 '' Q, g_int p ∂μ :=
        setIntegral_mono_on (integrableOn_const (measure_lt_top μ _).ne) hg_int.integrableOn
          hS_meas hg_on_Q
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol_eq, hvol_Q] at h2
      have hcalc : (2 * a_m) ^ 22 * (1 / (2 * ν ^ 2)) = c₀ * ((m : ℝ) + 2) ^ 2 := by
        have hm_ne : ((m : ℝ) + 2) ≠ 0 := by positivity
        dsimp only [a_m, ν, c₀]
        rw [c5Eps_eq_pow, c5Delta_eq_one_div]
        field_simp [hm_ne]
        ring
      exact hcalc ▸ h2.trans h1
    have hbd := hC_all k_m (ν := ν) hν_pos hν_half
    have hchi : chiFactor (Module.finrank ℝ E11 : ℝ) (4 * 5) ν = 1 := by
      have hfin : Module.finrank ℝ E11 = 22 := by
        rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]
      rw [hfin]
      exact chiFactor_of_ne (by norm_num) _
    have hsing_nonneg :
        0 ≤ singularIntegral (fourWaveModel 11) (FourWaveTorusSpace 11)
          c5AmpF (c5FamilyOmega k_m) 0 ν :=
      integral_nonneg hg_nonneg
    rw [hasymp0, mul_zero, sub_zero, hchi, mul_one, abs_of_nonneg hsing_nonneg] at hbd
    have hC_lt : C < c₀ * ((m : ℝ) + 2) ^ 2 := by
      have h1 : C < c₀ * (m : ℝ) := by
        have := (div_lt_iff₀ hc₀_pos).mp hm
        linarith
      have h2 : (m : ℝ) ≤ ((m : ℝ) + 2) ^ 2 := by nlinarith
      nlinarith
    linarith

/-! ### Theorem 2: Colliding critical zeros in the four-wave torus model -/

/-- For every `n \ge 1`, `C > 0`, `q \in \mathbb{R}`, and `r_0 > 0`, there exist
`k \in \mathbb{T}^n` and distinct critical zeros `a_1, a_2 \in \Psi_k` of `fourWaveOmegaTorus k` at
distance `< r_0`, witnessing that the four-wave torus model admits no parameter-uniform degeneracy
radius `r_0 > 0`. -/
theorem fourWaveTorus_no_uniform_degeneracy_radius {n : ℕ} (hn : 1 ≤ n)
    {C q r₀ : ℝ} (hC : 0 < C) (hr₀ : 0 < r₀) :
    ∃ (k : Torus2Pi n) (a₁ a₂ : FourWaveTorusSpace n),
      a₁ ∈ criticalZeroSet (fourWaveModel n) (fourWaveOmegaTorus k) ∧
      a₂ ∈ criticalZeroSet (fourWaveModel n) (fourWaveOmegaTorus k) ∧
      a₁ ≠ a₂ ∧
      (edist a₁ a₂).toReal < r₀ ∧
      covectorNormGrad (I := fourWaveModel n) (fourWaveOmegaTorus k) a₂ <
        C * (edist a₁ a₂).toReal ^ q := by
  let ε : ℝ := min (1 / 4) (r₀ / (4 * Real.sqrt n + 1))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hr₀ (by positivity))
  have hε_le : ε ≤ 1 / 4 := min_le_left _ _
  have hε_r₀ : 2 * Real.sqrt n * ε < r₀ := by
    have h1 : ε ≤ r₀ / (4 * Real.sqrt n + 1) := min_le_right _ _
    have hden : 0 < 4 * Real.sqrt n + 1 := by positivity
    have h2 : 2 * Real.sqrt n * ε ≤ 2 * Real.sqrt n * (r₀ / (4 * Real.sqrt n + 1)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 2 * Real.sqrt n * (r₀ / (4 * Real.sqrt n + 1)) < r₀ := by
      rw [mul_div_assoc', div_lt_iff₀ hden]
      nlinarith [Real.sqrt_nonneg n]
    exact h2.trans_lt h3
  let k_lift : Fin n → ℝ := fun _ ↦ Real.pi / 2 + ε
  let y_lift : Fin n → ℝ := fun _ ↦ Real.pi / 2 - ε
  let k : Torus2Pi n := torus2PiCover n k_lift
  let a₁ : FourWaveTorusSpace n := fourWaveCover n (k_lift, k_lift)
  let a₂ : FourWaveTorusSpace n := fourWaveCover n (k_lift, y_lift)
  have ha₁ : a₁ ∈ criticalZeroSet (fourWaveModel n) (fourWaveOmegaTorus k) := by
    rw [mem_criticalZeroSet, fourWaveOmegaTorus_comp_cover, fourWaveOmega_self_self]
    refine ⟨rfl, ?_⟩
    rw [mvfderiv_fourWaveOmegaTorus, ← (hasFDerivAt_fourWaveOmega k_lift k_lift k_lift).fderiv]
    change fderiv ℝ (fun p ↦ fourWaveOmega k_lift p.1 p.2) (k_lift, k_lift) =
      (0 : ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] ℝ)
    rw [← isCriticalFourWave_iff_fderiv, isCriticalFourWave_iff_sin]
    intro i
    simp [show k_lift i + k_lift i - k_lift i = k_lift i by ring]
  have ha₂ : a₂ ∈ criticalZeroSet (fourWaveModel n) (fourWaveOmegaTorus k) := by
    rw [mem_criticalZeroSet, fourWaveOmegaTorus_comp_cover]
    have hsum : k_lift + y_lift - k_lift = y_lift := by ext i; dsimp [k_lift, y_lift]; ring
    refine ⟨by simp [fourWaveOmega_def, hsum], ?_⟩
    rw [mvfderiv_fourWaveOmegaTorus, ← (hasFDerivAt_fourWaveOmega k_lift k_lift y_lift).fderiv]
    change fderiv ℝ (fun p ↦ fourWaveOmega k_lift p.1 p.2) (k_lift, y_lift) =
      (0 : ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] ℝ)
    rw [← isCriticalFourWave_iff_fderiv, isCriticalFourWave_iff_sin]
    intro i
    have hz : k_lift i + y_lift i - k_lift i = y_lift i := by ring
    rw [hz]
    refine ⟨?_, rfl⟩
    dsimp only [k_lift, y_lift]
    rw [Real.sin_add, Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]
    ring
  have hne : a₁ ≠ a₂ := by
    intro heq
    have hof := congrArg (fun p : FourWaveTorusSpace n ↦ p.ofWithMetric.2 ⟨0, hn⟩) heq
    simp only [a₁, a₂, ofWithMetric_fourWaveCover, torus2PiCover_apply] at hof
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hof
    obtain ⟨z, hz⟩ := hof
    have hdiff : (z : ℝ) * (2 * Real.pi) = -(2 * ε) := by
      have h1 : -k_lift ⟨0, hn⟩ + y_lift ⟨0, hn⟩ = (z : ℝ) * (2 * Real.pi) := by
        simpa [zsmul_eq_mul] using hz.symm
      dsimp only [k_lift, y_lift] at h1
      linarith
    have hne0 : z ≠ 0 := by
      intro hz0
      subst hz0
      simp only [Int.cast_zero, zero_mul] at hdiff
      linarith
    have habs_z : (1 : ℝ) ≤ |(z : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |z| := Int.one_le_abs hne0
      exact_mod_cast h1
    have h1 : 2 * Real.pi ≤ |(z : ℝ) * (2 * Real.pi)| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      nlinarith [Real.pi_pos]
    rw [hdiff, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * ε)] at h1
    linarith [Real.pi_gt_three]
  have hdist_lt : (edist a₁ a₂).toReal < r₀ := by
    have hle := edist_fourWaveCover_le_sqrt_sum_sq k_lift k_lift k_lift y_lift
    have hsum : ∑ i : Fin n, ((k_lift i - k_lift i) ^ 2 + (y_lift i - k_lift i) ^ 2) =
        (n : ℝ) * (2 * ε) ^ 2 := by
      have hterm : ∀ i : Fin n, (k_lift i - k_lift i) ^ 2 + (y_lift i - k_lift i) ^ 2 =
          (2 * ε) ^ 2 := fun i ↦ by
        dsimp only [k_lift, y_lift]; ring
      simp_rw [hterm]
      simp
    rw [hsum, Real.sqrt_mul (Nat.cast_nonneg n),
      Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * ε)] at hle
    have hcomm : Real.sqrt n * (2 * ε) = 2 * Real.sqrt n * ε := by ring
    exact hle.trans_lt (by linarith)
  have hgrad0 : covectorNormGrad (I := fourWaveModel n) (fourWaveOmegaTorus k) a₂ = 0 := by
    have hmv : mvfderiv (fourWaveModel n) (fourWaveOmegaTorus k) a₂ = 0 :=
      ((mem_criticalZeroSet _).mp ha₂).2
    change ‖rieszDual (I := fourWaveModel n) a₂
      (mvfderiv (fourWaveModel n) (fourWaveOmegaTorus k) a₂)‖ = 0
    rw [hmv, map_zero, norm_zero]
  have hdist_pos : 0 < (edist a₁ a₂).toReal :=
    ENNReal.toReal_pos (mt edist_eq_zero.mp hne) (edist_ne_top a₁ a₂)
  refine ⟨k, a₁, a₂, ha₁, ha₂, hne, hdist_lt, ?_⟩
  rw [hgrad0]
  exact mul_pos hC (Real.rpow_pos_of_pos hdist_pos q)

end Papers.arxiv_2509_21604
