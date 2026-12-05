module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sander C. Hille, Rainey Lyons, Adrian
   Muntean, "Invariance properties of the solution operator for measure-valued semilinear
   transport equations", arXiv:2501.18026v1, https://arxiv.org/abs/2501.18026. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18026.BoundedWeakLimits
public import PaperLib.MeasureTheory.Measure.FortetMourier

import PaperLib.MeasureTheory.Measure.PolishFiniteMeasure
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.TietzeExtension
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Weak Limits of $L^p$-Density Measures and Completeness of the Positive Cone

This module formalizes the equivalence between weak convergence of finite nonnegative Borel
measures on a Polish metric space and Fortet–Mourier norm convergence, completeness of the
positive cone in `FortetMourierMeasure`, Theorem 3.2 (`Lem:BoundedWeakLimits`), and
Corollary 3.3 (`clry:Lp-part closed in weak measure topo`) from Section 3 of Hille, Lyons, and
Muntean (`arXiv:2501.18026v1`), all proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2501.18026».tendsto_finiteMeasure_iff_tendsto_ofFiniteMeasure`: equivalence
  between narrow convergence in `FiniteMeasure S` and norm convergence in `FortetMourierMeasure S`
  on Polish metric spaces.
* `Papers.«arxiv-2501.18026».isComplete_nonneg_fortetMourierMeasure`: completeness of the
  positive cone `{μ : FortetMourierMeasure S | 0 ≤ μ}` on complete separable metric spaces.
* `Papers.«arxiv-2501.18026».boundedWeakLimits_sigmaCompact`,
  `Papers.«arxiv-2501.18026».boundedWeakLimits_lp_density`,
  `Papers.«arxiv-2501.18026».boundedWeakLimits_lp_density_of_ball`: concentration on a
  $\sigma$-compact set $S_*$ with $\sigma$-finite restricted reference measure $\nu_*$,
  absolute continuity $\mu_* \ll \nu_* \ll \nu$, and $L^p$-norm bound for the Radon–Nikodym
  density when $1 < p \le \infty$ (Theorem 3.2).
* `Papers.«arxiv-2501.18026».lpNonnegBallMeasures`,
  `Papers.«arxiv-2501.18026».isClosed_densityFiniteMeasure_memLpNonnegBall`,
  `Papers.«arxiv-2501.18026».isComplete_ofFiniteMeasure_memLpNonnegBall`: closedness of
  $L^p_{+,M}(\nu)$ in the weak topology and completeness in the Fortet–Mourier norm
  (Corollary 3.3).
-/

public section

namespace Papers.arxiv_2501_18026

open MeasureTheory Filter Set Topology TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### Weak convergence vs Fortet–Mourier norm and positive cone completeness -/

private lemma finiteMeasure_real_univ_eq_mass {S : Type*} [MeasurableSpace S]
    (ρ : FiniteMeasure S) :
    (ρ : Measure S).real Set.univ = (ρ.mass : ℝ) := by
  rw [Measure.real, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]

private lemma isTightMeasureSet_finset_union_singleton {S : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (σ : ℕ → Measure S) (hfin : ∀ n, IsFiniteMeasure (σ n)) (N : ℕ) :
    IsTightMeasureSet (⋃ n ∈ Finset.range N, {σ n}) := by
  induction N with
  | zero =>
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    exact fun _ _ ↦ ⟨∅, isCompact_empty, by simp⟩
  | succ N ih =>
    have hunion : (⋃ n ∈ Finset.range (N + 1), {σ n}) =
        {σ N} ∪ (⋃ n ∈ Finset.range N, {σ n}) := by
      ext μ; simp only [mem_iUnion, mem_singleton_iff, Finset.mem_range, mem_union,
        Nat.lt_succ_iff_lt_or_eq]
      exact ⟨by rintro ⟨i, hi | rfl, rfl⟩; exacts [Or.inr ⟨i, hi, rfl⟩, Or.inl rfl],
        by rintro (rfl | ⟨i, hi, rfl⟩); exacts [⟨N, Or.inr rfl, rfl⟩, ⟨i, Or.inl hi, rfl⟩]⟩
    rw [hunion]
    exact (@isTightMeasureSet_singleton _ _ _ _ _ _ (σ N) (hfin N)).union ih

private lemma isTightMeasureSet_insert_range_of_tendsto {S : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {μs : ℕ → FiniteMeasure S} {μ : FiniteMeasure S} (htend : Tendsto μs atTop (𝓝 μ)) :
    IsTightMeasureSet (insert (μ : Measure S) (Set.range fun n ↦ (μs n : Measure S))) := by
  have hrange : IsTightMeasureSet (Set.range fun n ↦ (μs n : Measure S)) := by
    by_cases hμ0 : μ = 0
    · rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]; intro ε hε
      have hmass_t : Tendsto (fun n ↦ (μs n).mass) atTop (𝓝 0) := by
        simpa [hμ0] using htend.mass
      have hmass0 : Tendsto (fun n ↦ (μs n : Measure S) Set.univ) atTop (𝓝 0) := by
        simpa only [Function.comp_def, ← FiniteMeasure.ennreal_mass, ENNReal.coe_zero] using
          (ENNReal.continuous_coe.tendsto 0).comp hmass_t
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hmass0.eventually (Iic_mem_nhds hε))
      obtain ⟨K, hK, hK_tail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
        (isTightMeasureSet_finset_union_singleton (fun n ↦ (μs n : Measure S))
          (fun _ ↦ inferInstance) N) ε hε
      refine ⟨K, hK, ?_⟩; rintro _ ⟨n, rfl⟩
      by_cases hn : n < N
      · exact hK_tail _ (mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩)
      · exact (measure_mono (subset_univ Kᶜ)).trans (hN n (le_of_not_gt hn))
    · have : Nonempty S := not_isEmpty_iff.mp fun _ ↦
        hμ0 (Subtype.ext (Measure.ext fun s _ ↦ by simp [Set.eq_empty_of_isEmpty s]))
      have htight_norm := TauCeti.isTightMeasureSet_range_of_tendsto
        (FiniteMeasure.tendsto_normalize_of_tendsto htend hμ0)
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (htend.mass.eventually (Metric.ball_mem_nhds μ.mass zero_lt_one))
      let M : ℝ≥0 := max (max ((Finset.range N).sup (fun n ↦ (μs n).mass)) (μ.mass + 1)) 1
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hM : ∀ n, (μs n).mass ≤ M := fun n ↦ le_trans (by
        by_cases hn : n < N
        · exact (Finset.le_sup (f := fun k ↦ (μs k).mass)
            (Finset.mem_range.mpr hn)).trans (le_max_left _ _)
        · have hd : |((μs n).mass : ℝ) - (μ.mass : ℝ)| < 1 := by
            simpa [NNReal.dist_eq] using hN n (le_of_not_gt hn)
          exact (show (μs n).mass ≤ μ.mass + 1 from mod_cast
            (by linarith [(abs_lt.mp hd).2] : ((μs n).mass : ℝ) ≤ (μ.mass : ℝ) + 1)).trans
            (le_max_right _ _)) (le_max_left _ _)
      rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight_norm ⊢
      intro ε hε
      have hδ_pos : 0 < ε / (M : ℝ≥0∞) := ENNReal.div_pos hε.ne' ENNReal.coe_ne_top
      obtain ⟨K, hK, hK_tail⟩ := htight_norm (ε / (M : ℝ≥0∞)) hδ_pos
      refine ⟨K, hK, ?_⟩; rintro _ ⟨n, rfl⟩
      by_cases hn0 : μs n = 0
      · simp [hn0]
      · have hnorm_le := hK_tail ((μs n).normalize : Measure S) ⟨n, rfl⟩
        have hmass_ne : (μs n).mass ≠ 0 := (FiniteMeasure.mass_ne_zero_iff (μs n)).mpr hn0
        have heq_mul : (μs n : Measure S) Kᶜ =
            ((μs n).mass : ℝ≥0∞) * ((μs n).normalize : Measure S) Kᶜ := by
          rw [FiniteMeasure.toMeasure_normalize_eq_of_ne_zero (μ := μs n) hn0,
            Measure.coe_nnreal_smul_apply, ← mul_assoc, ← ENNReal.coe_mul,
            mul_inv_cancel₀ hmass_ne, ENNReal.coe_one, one_mul]
        exact heq_mul ▸ (mul_le_mul' (ENNReal.coe_le_coe.mpr (hM n)) hnorm_le).trans
          ENNReal.mul_div_le
  rw [insert_eq]; exact isTightMeasureSet_singleton.union hrange

private lemma abs_integral_sub_le_of_tight {S : Type*} [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] (ρ : FiniteMeasure S) {K : Set S} (hK : IsCompact K)
    {M ε δ : ℝ} (hδ0 : 0 ≤ δ) (hρ_univ : (ρ : Measure S).real Set.univ ≤ M)
    (hρ_tail : (ρ : Measure S).real Kᶜ ≤ ε / 16)
    {f : BoundedLipschitzMap S ℝ} (hf : ‖f‖ ≤ 1)
    {g : S →ᵇ ℝ} (hg_norm : ‖g‖ ≤ 1) (hg_close : ∀ x ∈ K, |f x - g x| ≤ δ) :
    |∫ x, f x ∂(ρ : Measure S) - ∫ x, g x ∂(ρ : Measure S)| ≤ δ * M + ε / 8 := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hf_int : Integrable (fun x ↦ f x) (ρ : Measure S) :=
    f.toBoundedContinuousFunction.integrable _
  have hg_int : Integrable (fun x ↦ g x) (ρ : Measure S) := g.integrable _
  have hdiff_int : Integrable (fun x ↦ |f x - g x|) (ρ : Measure S) := (hf_int.sub hg_int).abs
  have hbd_K : ∫ x in K, |f x - g x| ∂(ρ : Measure S) ≤ δ * M := by
    calc ∫ x in K, |f x - g x| ∂(ρ : Measure S)
      _ ≤ ∫ _ in K, δ ∂(ρ : Measure S) := setIntegral_mono_on hdiff_int.integrableOn
          (integrableOn_const (measure_ne_top _ _)) hKm hg_close
      _ = δ * (ρ : Measure S).real K := by simp [mul_comm]
      _ ≤ δ * M :=
          mul_le_mul_of_nonneg_left ((measureReal_mono (subset_univ K)).trans hρ_univ) hδ0
  have hbd_Kc : ∫ x in Kᶜ, |f x - g x| ∂(ρ : Measure S) ≤ ε / 8 := by
    have hle2 : ∀ x ∈ Kᶜ, |f x - g x| ≤ 2 := fun x _ ↦ by
      have h1 : |f x| ≤ 1 := by simpa [Real.norm_eq_abs] using (f.norm_apply_le x).trans hf
      have h2 : |g x| ≤ 1 := by
        simpa [Real.norm_eq_abs] using (g.norm_coe_le_norm x).trans hg_norm
      exact (abs_sub _ _).trans (by linarith)
    calc ∫ x in Kᶜ, |f x - g x| ∂(ρ : Measure S)
      _ ≤ ∫ _ in Kᶜ, (2 : ℝ) ∂(ρ : Measure S) := setIntegral_mono_on hdiff_int.integrableOn
          (integrableOn_const (measure_ne_top _ _)) hKm.compl hle2
      _ = 2 * (ρ : Measure S).real Kᶜ := by simp [mul_comm]
      _ ≤ 2 * (ε / 16) := by gcongr
      _ = ε / 8 := by ring
  calc |∫ x, f x ∂(ρ : Measure S) - ∫ x, g x ∂(ρ : Measure S)|
    _ = |∫ x, (f x - g x) ∂(ρ : Measure S)| := by rw [integral_sub hf_int hg_int]
    _ ≤ ∫ x, |f x - g x| ∂(ρ : Measure S) := abs_integral_le_integral_abs
    _ = (∫ x in K, |f x - g x| ∂(ρ : Measure S)) + (∫ x in Kᶜ, |f x - g x| ∂(ρ : Measure S)) :=
        (integral_add_compl hKm hdiff_int).symm
    _ ≤ δ * M + ε / 8 := add_le_add hbd_K hbd_Kc

/-- On a Polish metric space, weak convergence of finite measures is equivalent to convergence
in the Fortet–Mourier norm. -/
theorem tendsto_finiteMeasure_iff_tendsto_ofFiniteMeasure {S : Type*}
    [MetricSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {μs : ℕ → FiniteMeasure S} {μ : FiniteMeasure S} :
    Tendsto μs atTop (𝓝 μ) ↔
      Tendsto (fun n ↦ FortetMourierMeasure.ofFiniteMeasure (μs n)) atTop
        (𝓝 (FortetMourierMeasure.ofFiniteMeasure μ)) := by
  constructor
  · intro htend; rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨K, hK, hK_tail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_insert_range_of_tendsto htend)
      (ENNReal.ofReal (ε / 16)) (ENNReal.ofReal_pos.mpr (by positivity))
    have hmass_real : Tendsto (fun n ↦ (μs n : Measure S).real Set.univ) atTop
        (𝓝 ((μ : Measure S).real Set.univ)) := by
      simp_rw [finiteMeasure_real_univ_eq_mass]
      exact (NNReal.continuous_coe.tendsto μ.mass).comp htend.mass
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hmass_real.eventually (Metric.ball_mem_nhds _ zero_lt_one))
    let M := max ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      (fun n ↦ (μs n : Measure S).real Set.univ) ⊔ ((μ : Measure S).real Set.univ + 1)) 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hM_univ : (μ : Measure S).real Set.univ ≤ M :=
      (by linarith : (μ : Measure S).real Set.univ ≤ (μ : Measure S).real Set.univ + 1).trans
        (le_sup_right.trans (le_max_left _ _))
    have hM_seq : ∀ n, (μs n : Measure S).real Set.univ ≤ M := fun n ↦ le_trans (by
      by_cases hn : n < N + 1
      · exact (Finset.le_sup' (fun k ↦ (μs k : Measure S).real Set.univ)
          (Finset.mem_range.mpr hn)).trans le_sup_left
      · have hd' := hN n (by omega)
        exact (by linarith [(abs_lt.mp (Real.dist_eq _ _ ▸ hd')).2] :
          (μs n : Measure S).real Set.univ ≤ (μ : Measure S).real Set.univ + 1).trans
          le_sup_right) (le_max_left _ _)
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let A : Set (K →ᵇ ℝ) := {g | ‖g‖ ≤ 1 ∧ ∀ x y : K, dist (g x) (g y) ≤ dist x y}
    have hEqui : Equicontinuous ((↑) : A → K → ℝ) := UniformEquicontinuous.equicontinuous
      (Metric.uniformEquicontinuous_iff.mpr fun η hη ↦
        ⟨η, hη, fun x y hxy g ↦ (g.2.2 x y).trans_lt hxy⟩)
    have hcomp : IsCompact (closure A) :=
      BoundedContinuousFunction.arzela_ascoli (Set.Icc (-1 : ℝ) 1) isCompact_Icc A
        (fun g x hg ↦ abs_le.mp
          (by simpa [Real.norm_eq_abs] using (g.norm_coe_le_norm x).trans hg.1)) hEqui
    let δ : ℝ := ε / (8 * M)
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := totallyBounded_iff_subset.mp hcomp.totallyBounded
      {p : (K →ᵇ ℝ) × (K →ᵇ ℝ) | dist p.1 p.2 < δ} (Metric.dist_mem_uniformity hδ_pos)
    choose ext hext_norm hext_res using fun g : K →ᵇ ℝ ↦
      BoundedContinuousFunction.exists_norm_eq_domRestrict_eq_of_closed g hK.isClosed
    have hev_fin : ∀ᶠ n in atTop, ∀ g ∈ ht_fin.toFinset,
        |∫ x, ext g x ∂(μs n : Measure S) - ∫ x, ext g x ∂(μ : Measure S)| < ε / 4 := by
      rw [Filter.eventually_all_finset]; intro g _
      exact ((FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp htend) (ext g)).eventually
        (Metric.ball_mem_nhds _ (by positivity))
    refine hev_fin.mono fun n hn ↦ ?_; rw [dist_eq_norm]
    refine lt_of_le_of_lt ((FortetMourierMeasure.norm_le_iff (by positivity : 0 ≤ 3 * ε / 4)).mpr
      fun f hf ↦ ?_) (by linarith)
    rw [FortetMourierMeasure.integral_sub_boundedLipschitz,
      FortetMourierMeasure.integral_ofFiniteMeasure,
      FortetMourierMeasure.integral_ofFiniteMeasure]
    let fK : K →ᵇ ℝ := f.toBoundedContinuousFunction.domRestrict K
    have hfK_mem : fK ∈ A := by
      refine ⟨(BoundedContinuousFunction.norm_le zero_le_one).mpr fun x ↦
        by simpa [fK] using (f.norm_apply_le x.1).trans hf, fun x y ↦ ?_⟩
      exact (f.dist_apply_le_lipConst_mul_dist x.1 y.1).trans
        (mul_le_of_le_one_left dist_nonneg (f.lipConst_le_norm.trans hf))
    obtain ⟨g₀, hg₀_t, hg₀_dist⟩ := mem_iUnion₂.mp (ht_cov (subset_closure hfK_mem))
    have hg₀_norm : ‖g₀‖ ≤ 1 := by
      have hcl : closure A ⊆ Metric.closedBall (0 : K →ᵇ ℝ) 1 :=
        closure_minimal (fun g hg ↦ by simpa using hg.1) Metric.isClosed_closedBall
      simpa using hcl (ht_sub hg₀_t)
    have hg_close : ∀ x ∈ K, |f x - ext g₀ x| ≤ δ := fun x hx ↦ by
      have h2 : ext g₀ x = g₀ ⟨x, hx⟩ := by
        simpa using congrArg (fun h : K →ᵇ ℝ ↦ h ⟨x, hx⟩) (hext_res g₀)
      change |fK ⟨x, hx⟩ - ext g₀ x| ≤ δ; rw [h2, ← Real.dist_eq]
      exact (BoundedContinuousFunction.dist_coe_le_dist (⟨x, hx⟩ : K)).trans
        (le_of_lt (by simpa [dist_comm] using hg₀_dist))
    have hμ_tail : (μ : Measure S).real Kᶜ ≤ ε / 16 := by
      simpa [measureReal_def, ENNReal.toReal_ofReal (by positivity : 0 ≤ ε / 16)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (hK_tail _ (mem_insert_iff.mpr (Or.inl rfl)))
    have hμn_tail : (μs n : Measure S).real Kᶜ ≤ ε / 16 := by
      simpa [measureReal_def, ENNReal.toReal_ofReal (by positivity : 0 ≤ ε / 16)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (hK_tail _ (mem_insert_of_mem _ ⟨n, rfl⟩))
    have h1 := abs_integral_sub_le_of_tight (μs n) hK hδ_pos.le (hM_seq n) hμn_tail
      hf ((hext_norm g₀).trans_le hg₀_norm) hg_close
    have h2 : |∫ x, ext g₀ x ∂(μs n : Measure S) - ∫ x, ext g₀ x ∂(μ : Measure S)| ≤ ε / 4 :=
      (hn g₀ (ht_fin.mem_toFinset.mpr hg₀_t)).le
    have h3 := abs_integral_sub_le_of_tight μ hK hδ_pos.le hM_univ hμ_tail hf
      ((hext_norm g₀).trans_le hg₀_norm) hg_close
    have hδM : δ * M = ε / 8 := by simp [δ, div_eq_mul_inv]; field_simp [hM_pos.ne']
    rw [hδM] at h1 h3
    calc |∫ x, f x ∂(μs n : Measure S) - ∫ x, f x ∂(μ : Measure S)|
      _ = |(∫ x, f x ∂(μs n : Measure S) - ∫ x, ext g₀ x ∂(μs n : Measure S)) +
            (∫ x, ext g₀ x ∂(μs n : Measure S) - ∫ x, ext g₀ x ∂(μ : Measure S)) +
            (∫ x, ext g₀ x ∂(μ : Measure S) - ∫ x, f x ∂(μ : Measure S))| := by congr 1; ring
      _ ≤ |∫ x, f x ∂(μs n : Measure S) - ∫ x, ext g₀ x ∂(μs n : Measure S)| +
            |∫ x, ext g₀ x ∂(μs n : Measure S) - ∫ x, ext g₀ x ∂(μ : Measure S)| +
            |∫ x, ext g₀ x ∂(μ : Measure S) - ∫ x, f x ∂(μ : Measure S)| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (ε / 8 + ε / 8) + ε / 4 + (ε / 8 + ε / 8) := by
          rw [abs_sub_comm (∫ x, ext g₀ x ∂(μ : Measure S)) (∫ x, f x ∂(μ : Measure S))]
          exact add_le_add (add_le_add h1 h2) h3
      _ = 3 * ε / 4 := by ring
  · intro hfm
    have hint_bl : ∀ f : BoundedLipschitzMap S ℝ, Tendsto (fun n ↦ ∫ x, f x ∂(μs n : Measure S))
        atTop (𝓝 (∫ x, f x ∂(μ : Measure S))) := fun f ↦ by
      simpa only [Function.comp_def, FortetMourierMeasure.integral_ofFiniteMeasure] using
        ((FortetMourierMeasure.continuous_integral_boundedLipschitz f).tendsto
          (FortetMourierMeasure.ofFiniteMeasure μ)).comp hfm
    have hmass_real : Tendsto (fun n ↦ ((μs n).mass : ℝ)) atTop (𝓝 (μ.mass : ℝ)) := by
      have heq : ∀ ρ : FiniteMeasure S,
          ∫ x, (BoundedLipschitzMap.const S (1 : ℝ)) x ∂(ρ : Measure S) =
            (ρ.mass : ℝ) := fun ρ ↦ by
        simp only [BoundedLipschitzMap.const_apply, integral_const, smul_eq_mul, mul_one]
        exact finiteMeasure_real_univ_eq_mass ρ
      simpa only [heq] using hint_bl (BoundedLipschitzMap.const S 1)
    have hmass : Tendsto (fun n ↦ (μs n).mass) atTop (𝓝 μ.mass) :=
      NNReal.tendsto_coe.mp hmass_real
    by_cases hμ0 : μ = 0
    · subst hμ0; exact FiniteMeasure.tendsto_zero_of_tendsto_zero_mass (by simpa using hmass)
    · have : Nonempty S := not_isEmpty_iff.mp fun _ ↦
        hμ0 (Subtype.ext (Measure.ext fun s _ ↦ by simp [Set.eq_empty_of_isEmpty s]))
      have hμ_mass_ne : μ.mass ≠ 0 := (FiniteMeasure.mass_ne_zero_iff μ).mpr hμ0
      have hev_nz : ∀ᶠ n in atTop, μs n ≠ 0 :=
        (hmass.eventually (isOpen_compl_singleton.mem_nhds hμ_mass_ne)).mono fun n hn ↦
          (FiniteMeasure.mass_ne_zero_iff (μs n)).mp hn
      have hnorm : Tendsto (fun n ↦ (μs n).normalize) atTop (𝓝 μ.normalize) := by
        rw [MeasureTheory.tendsto_iff_forall_lipschitz_integral_tendsto]
        intro f ⟨C, hC⟩ ⟨L, hL⟩
        let x₀ : S := Classical.arbitrary S
        let fbl : BoundedLipschitzMap S ℝ :=
          BoundedLipschitzMap.ofLipschitzBound f hL (|f x₀| + C) fun x ↦ by
            rw [Real.norm_eq_abs]
            have hx : |f x - f x₀| ≤ C := by simpa [Real.dist_eq] using hC x x₀
            calc |f x| = |(f x - f x₀) + f x₀| := by ring_nf
              _ ≤ |f x - f x₀| + |f x₀| := abs_add_le _ _
              _ ≤ |f x₀| + C := by linarith
        have hf_eq : ∀ᶠ n in atTop, ∫ x, f x ∂((μs n).normalize : Measure S) =
            ((μs n).mass : ℝ)⁻¹ * ∫ x, fbl x ∂(μs n : Measure S) := hev_nz.mono fun n hn ↦ by
          rw [FiniteMeasure.toMeasure_normalize_eq_of_ne_zero (μ := μs n) hn,
            MeasureTheory.integral_smul_nnreal_measure]; simp [NNReal.smul_def, smul_eq_mul, fbl]
        have hlim_rhs : Tendsto (fun n ↦ ((μs n).mass : ℝ)⁻¹ * ∫ x, fbl x ∂(μs n : Measure S))
            atTop (𝓝 ((μ.mass : ℝ)⁻¹ * ∫ x, fbl x ∂(μ : Measure S))) :=
          (hmass_real.inv₀ (NNReal.coe_ne_zero.mpr hμ_mass_ne)).mul (hint_bl fbl)
        have hrhs : (μ.mass : ℝ)⁻¹ * ∫ x, fbl x ∂(μ : Measure S) =
            ∫ x, f x ∂(μ.normalize : Measure S) := by
          rw [FiniteMeasure.toMeasure_normalize_eq_of_ne_zero (μ := μ) hμ0,
            MeasureTheory.integral_smul_nnreal_measure]; simp [NNReal.smul_def, smul_eq_mul, fbl]
        exact (hrhs ▸ hlim_rhs).congr' (hf_eq.mono fun _ h ↦ h.symm)
      exact (FiniteMeasure.tendsto_normalize_iff_tendsto hμ0).mp ⟨hnorm, hmass⟩

/-- Filter version (over any countably generated filter) of the equivalence between narrow
convergence in `FiniteMeasure S` and norm convergence in `FortetMourierMeasure S`. -/
theorem tendsto_finiteMeasure_iff_tendsto_ofFiniteMeasure_filter {S ι : Type*}
    [MetricSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {L : Filter ι} [L.IsCountablyGenerated]
    {μs : ι → FiniteMeasure S} {μ : FiniteMeasure S} :
    Tendsto μs L (𝓝 μ) ↔
      Tendsto (fun i ↦ FortetMourierMeasure.ofFiniteMeasure (μs i)) L
        (𝓝 (FortetMourierMeasure.ofFiniteMeasure μ)) := by
  rw [tendsto_iff_seq_tendsto, tendsto_iff_seq_tendsto]
  refine ⟨fun h s hs ↦ tendsto_finiteMeasure_iff_tendsto_ofFiniteMeasure.mp (h s hs),
    fun h s hs ↦ tendsto_finiteMeasure_iff_tendsto_ofFiniteMeasure.mpr (h s hs)⟩

/-- Every nonnegative `FortetMourierMeasure S` is the image of a `FiniteMeasure S`. -/
theorem exists_ofFiniteMeasure_eq_of_nonneg {S : Type*} [MeasurableSpace S]
    {μ : FortetMourierMeasure S} (hμ : 0 ≤ μ) :
    ∃ ρ : FiniteMeasure S, FortetMourierMeasure.ofFiniteMeasure ρ = μ := by
  let ρ : FiniteMeasure S :=
    ⟨μ.toSignedMeasure.toJordanDecomposition.posPart, inferInstance⟩
  refine ⟨ρ, ?_⟩
  change FortetMourierMeasure.ofMeasure μ.toSignedMeasure.toJordanDecomposition.posPart = μ
  rw [← FortetMourierMeasure.posPart_def]
  exact FortetMourierMeasure.posPart_eq_self_of_nonneg hμ

/-- The embedding `FortetMourierMeasure.ofFiniteMeasure` sends closed sets in `FiniteMeasure S`
to closed sets in `FortetMourierMeasure S` on Polish metric spaces. -/
theorem isClosed_ofFiniteMeasure_image {S : Type*}
    [MetricSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {A : Set (FiniteMeasure S)} (hA : IsClosed A) :
    IsClosed (FortetMourierMeasure.ofFiniteMeasure '' A) := by
  refine IsSeqClosed.isClosed fun u μ hu htend ↦ ?_
  have hu0 : ∀ n, 0 ≤ u n := fun n ↦
    let ⟨ρ, _, hρ⟩ := hu n; hρ ▸ FortetMourierMeasure.ofFiniteMeasure_nonneg ρ
  obtain ⟨ρ, hρ_eq⟩ := exists_ofFiniteMeasure_eq_of_nonneg
    (FortetMourierMeasure.isClosed_nonneg.mem_of_tendsto htend (Eventually.of_forall hu0))
  choose ρs hρs_mem hρs_eq using hu
  have htend_weak : Tendsto ρs atTop (𝓝 ρ) :=
    tendsto_finiteMeasure_iff_tendsto_ofFiniteMeasure.mpr (by simpa [hρs_eq, hρ_eq] using htend)
  exact ⟨ρ, hA.isSeqClosed hρs_mem htend_weak, hρ_eq⟩

private lemma tightness_step_of_cauchySeq {S : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    (seq : ℕ → S) (hseq : DenseRange seq) {μs : ℕ → FiniteMeasure S}
    (hcauchy : CauchySeq (fun n ↦ FortetMourierMeasure.ofFiniteMeasure (μs n)))
    {r η : ℝ} (hr : 0 < r) (hη : 0 < η) :
    ∃ M : ℕ, ∀ n, (μs n : Measure S) (⋃ j < M, Metric.closedBall (seq j) r)ᶜ ≤
      ENNReal.ofReal η := by
  let L : ℝ := max 1 (2 / r)
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy (η / (2 * L)) (by positivity)
  let C : ℕ → Set S := fun M ↦ ⋃ j < M, Metric.closedBall (seq j) (r / 2)
  have hC_closed : ∀ M, IsClosed (C M) := fun M ↦ by
    rw [show C M = ⋃ j ∈ Finset.range M, Metric.closedBall (seq j) (r / 2) by ext x; simp [C]]
    exact isClosed_biUnion_finset fun _ _ ↦ Metric.isClosed_closedBall
  have hC_compl_anti : Antitone (fun M ↦ (C M)ᶜ) := fun _ _ hab ↦
    compl_subset_compl.mpr (Set.iUnion₂_mono' fun j hj ↦ ⟨j, lt_of_lt_of_le hj hab, Subset.rfl⟩)
  have hC_iInter_empty : (⋂ M : ℕ, (C M)ᶜ) = ∅ := by
    rw [← compl_iUnion, compl_empty_iff]; ext x; simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp hseq x (r / 2) (half_pos hr)
    exact ⟨j + 1, mem_iUnion₂.mpr ⟨j, Nat.lt_succ_self j,
      Metric.mem_closedBall.mpr (by simpa [dist_comm] using hj.le)⟩⟩
  have hex_M : ∀ n ≤ N, ∃ M_n : ℕ, (μs n : Measure S) (C M_n)ᶜ < ENNReal.ofReal (η / 2) :=
    fun n _ ↦ by
      have htend_m : Tendsto (fun M ↦ (μs n : Measure S) (C M)ᶜ) atTop (𝓝 0) := by
        rw [← (by simp [hC_iInter_empty] : (μs n : Measure S) (⋂ M, (C M)ᶜ) = 0)]
        exact tendsto_measure_iInter_atTop
          (fun M ↦ (hC_closed M).measurableSet.compl.nullMeasurableSet)
          hC_compl_anti ⟨0, measure_ne_top _ _⟩
      exact (htend_m.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hη)))).exists
  choose M_of hM_of using hex_M
  let M : ℕ := max 1 ((Finset.range (N + 1)).sup fun n ↦ if hn : n ≤ N then M_of n hn else 0)
  have hM_tail : ∀ n ≤ N, (μs n : Measure S) (C M)ᶜ ≤ ENNReal.ofReal (η / 2) := fun n hn ↦ by
    have h1 : M_of n hn ≤ (Finset.range (N + 1)).sup
        (fun k ↦ if hk : k ≤ N then M_of k hk else 0) := by
      simpa [hn] using Finset.le_sup (f := fun k ↦ if hk : k ≤ N then M_of k hk else 0)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
    exact (measure_mono (hC_compl_anti (h1.trans (le_max_right _ _)))).trans (hM_of n hn).le
  let B : Set S := ⋃ j < M, Metric.closedBall (seq j) r
  have hB_meas : MeasurableSet B := by
    rw [show B = ⋃ j ∈ Finset.range M, Metric.closedBall (seq j) r by ext x; simp [B]]
    exact (isClosed_biUnion_finset fun _ _ ↦ Metric.isClosed_closedBall).measurableSet
  have hCM_sub_B : C M ⊆ B := fun x hx ↦ let ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
    mem_iUnion₂.mpr ⟨j, hj, Metric.closedBall_subset_closedBall (by linarith) hxj⟩
  have hCM_ne : (C M).Nonempty := ⟨seq 0, mem_iUnion₂.mpr
    ⟨0, le_max_left 1 _, Metric.mem_closedBall_self (half_pos hr).le⟩⟩
  let gFun : S → ℝ := fun x ↦ min 1 ((2 / r) * Metric.infDist x (C M))
  have hg_lip : LipschitzWith ⟨2 / r, by positivity⟩ gFun :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      have hmin : |min 1 ((2 / r) * Metric.infDist x (C M)) -
          min 1 ((2 / r) * Metric.infDist y (C M))| ≤
          |(2 / r) * Metric.infDist x (C M) - (2 / r) * Metric.infDist y (C M)| := by
        refine (abs_min_sub_min_le_max 1 _ 1 _).trans_eq ?_; simp
      have hinf : |Metric.infDist x (C M) - Metric.infDist y (C M)| ≤ dist x y := by
        simpa [Real.dist_eq] using (Metric.lipschitz_infDist_pt (C M)).dist_le_mul x y
      calc dist (gFun x) (gFun y)
        _ ≤ |(2 / r) * Metric.infDist x (C M) - (2 / r) * Metric.infDist y (C M)| := by
            simpa [gFun, Real.dist_eq] using hmin
        _ = (2 / r) * |Metric.infDist x (C M) - Metric.infDist y (C M)| := by
            rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
        _ ≤ (2 / r) * dist x y := mul_le_mul_of_nonneg_left hinf (by positivity)
  have hg_bdd : ∀ x, ‖gFun x‖ ≤ 1 := fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (mul_nonneg (by positivity)
      Metric.infDist_nonneg))]; exact min_le_left _ _
  let gBL : BoundedLipschitzMap S ℝ := BoundedLipschitzMap.ofLipschitzBound gFun hg_lip 1 hg_bdd
  have hgBL_norm : ‖gBL‖ ≤ L := BoundedLipschitzMap.norm_le_iff.mpr
    ⟨((BoundedContinuousFunction.norm_le zero_le_one).mpr fun x ↦ hg_bdd x).trans
      (le_max_left _ _), (BoundedLipschitzMap.lipConst_le_iff (by positivity)).mpr fun x y ↦
      (hg_lip.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)⟩
  have hgBL_zero_on_CM : ∀ x ∈ C M, gBL x = 0 := fun x hx ↦ by
    change gFun x = 0; simp [gFun, Metric.infDist_zero_of_mem hx]
  have hgBL_one_on_Bc : ∀ x ∈ Bᶜ, gBL x = 1 := fun x hx ↦ by
    have hle : r / 2 ≤ Metric.infDist x (C M) := (Metric.le_infDist hCM_ne).mpr fun y hy ↦ by
      obtain ⟨j, hjM, hyj⟩ := mem_iUnion₂.mp hy
      have hxj : r < dist x (seq j) := by
        by_contra hle; push Not at hle
        exact hx (mem_iUnion₂.mpr ⟨j, hjM, Metric.mem_closedBall.mpr hle⟩)
      linarith [dist_triangle x y (seq j), Metric.mem_closedBall.mp hyj]
    have hmul : 1 ≤ (2 / r) * Metric.infDist x (C M) :=
      (show (1 : ℝ) = (2 / r) * (r / 2) by field_simp [hr.ne']).trans_le (by gcongr)
    change gFun x = 1; simpa [gFun] using hmul
  refine ⟨M, fun n ↦ ?_⟩
  by_cases hn : n ≤ N
  · exact (measure_mono (compl_subset_compl.mpr hCM_sub_B)).trans
      ((hM_tail n hn).trans (ENNReal.ofReal_le_ofReal (by linarith)))
  · have hNn : N ≤ n := (Nat.lt_of_not_ge hn).le
    have hBc_le_int : (μs n : Measure S).real Bᶜ ≤ ∫ x, gBL x ∂(μs n : Measure S) := by
      rw [← integral_indicator_one hB_meas.compl]
      refine integral_mono ((integrable_indicator_iff hB_meas.compl).mpr
        (integrable_const _).integrableOn) (gBL.toBoundedContinuousFunction.integrable _)
        fun x ↦ by
          by_cases hx : x ∈ Bᶜ
          · rw [indicator_of_mem hx, Pi.one_apply, hgBL_one_on_Bc x hx]
          · rw [indicator_of_notMem hx]; change 0 ≤ gFun x
            exact le_min zero_le_one (mul_nonneg (by positivity) Metric.infDist_nonneg)
    have hN_int_le : ∫ x, gBL x ∂(μs N : Measure S) ≤ (μs N : Measure S).real (C M)ᶜ := by
      have hg_int : Integrable (fun x ↦ gBL x) (μs N : Measure S) :=
        gBL.toBoundedContinuousFunction.integrable _
      rw [← integral_add_compl (hC_closed M).measurableSet hg_int,
        setIntegral_eq_zero_of_forall_eq_zero hgBL_zero_on_CM, zero_add]
      calc ∫ x in (C M)ᶜ, gBL x ∂(μs N : Measure S)
        _ ≤ ∫ _ in (C M)ᶜ, (1 : ℝ) ∂(μs N : Measure S) := setIntegral_mono_on
            hg_int.integrableOn (integrableOn_const (measure_ne_top _ _))
            (hC_closed M).measurableSet.compl fun x _ ↦ by
              change gFun x ≤ 1
              exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hg_bdd x)
        _ = (μs N : Measure S).real (C M)ᶜ := by simp
    have hN_tail_real : (μs N : Measure S).real (C M)ᶜ ≤ η / 2 := by
      simpa [measureReal_def, ENNReal.toReal_ofReal (half_pos hη).le] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (hM_tail N le_rfl)
    have hdiff_le :
        |∫ x, gBL x ∂(μs n : Measure S) - ∫ x, gBL x ∂(μs N : Measure S)| < η / 2 := by
      rw [← FortetMourierMeasure.integral_ofFiniteMeasure (μs n),
        ← FortetMourierMeasure.integral_ofFiniteMeasure (μs N),
        ← FortetMourierMeasure.integral_sub_boundedLipschitz]
      calc |(FortetMourierMeasure.ofFiniteMeasure (μs n) -
              FortetMourierMeasure.ofFiniteMeasure (μs N)).integral gBL|
        _ ≤ ‖FortetMourierMeasure.ofFiniteMeasure (μs n) -
              FortetMourierMeasure.ofFiniteMeasure (μs N)‖ * ‖gBL‖ :=
            FortetMourierMeasure.abs_integral_boundedLipschitz_le _ _
        _ ≤ ‖FortetMourierMeasure.ofFiniteMeasure (μs n) -
              FortetMourierMeasure.ofFiniteMeasure (μs N)‖ * L :=
            mul_le_mul_of_nonneg_left hgBL_norm (norm_nonneg _)
        _ < (η / (2 * L)) * L := by gcongr; simpa [dist_eq_norm] using hN n hNn N le_rfl
        _ = η / 2 := by field_simp [hL_pos.ne']
    have hreal_le : (μs n : Measure S).real Bᶜ ≤ η := by linarith [(abs_sub_lt_iff.mp hdiff_le).1]
    rw [measureReal_def] at hreal_le
    rw [← ENNReal.ofReal_toReal (measure_ne_top (μs n : Measure S) Bᶜ)]
    exact ENNReal.ofReal_le_ofReal hreal_le

/-- On a complete separable metric Borel space, the positive cone
`{μ : FortetMourierMeasure S | 0 ≤ μ}` is complete in the Fortet–Mourier norm. -/
theorem isComplete_nonneg_fortetMourierMeasure {S : Type*}
    [MetricSpace S] [CompleteSpace S] [SeparableSpace S] [MeasurableSpace S] [BorelSpace S] :
    IsComplete {μ : FortetMourierMeasure S | 0 ≤ μ} := by
  rw [← completeSpace_coe_iff_isComplete]
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu_val : CauchySeq (fun n ↦ (u n : FortetMourierMeasure S)) :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ let ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      ⟨N, fun m hm n hn ↦ by simpa [Subtype.dist_eq] using hN m hm n hn⟩
  choose μs hμs using fun n ↦ exists_ofFiniteMeasure_eq_of_nonneg (u n).2
  have hcauchy_fm : CauchySeq (fun n ↦ FortetMourierMeasure.ofFiniteMeasure (μs n)) := by
    simpa [hμs] using hu_val
  obtain ⟨R, _, hR⟩ := cauchySeq_bdd hcauchy_fm
  let C : ℝ≥0 := ⟨‖(u 0 : FortetMourierMeasure S)‖ + R, by positivity⟩
  have hmass : ∀ n, (μs n : Measure S) Set.univ ≤ (C : ENNReal) := fun n ↦ by
    have hle : (μs n : Measure S).real Set.univ ≤ (C : ℝ) := by
      have hdist : ‖FortetMourierMeasure.ofFiniteMeasure (μs n) -
          FortetMourierMeasure.ofFiniteMeasure (μs 0)‖ < R := by simpa [dist_eq_norm] using hR n 0
      calc (μs n : Measure S).real Set.univ
        _ = ‖FortetMourierMeasure.ofFiniteMeasure (μs n)‖ :=
            (FortetMourierMeasure.norm_ofFiniteMeasure (μs n)).symm
        _ ≤ ‖FortetMourierMeasure.ofFiniteMeasure (μs n) -
              FortetMourierMeasure.ofFiniteMeasure (μs 0)‖ +
            ‖FortetMourierMeasure.ofFiniteMeasure (μs 0)‖ := norm_le_norm_sub_add _ _
        _ ≤ R + ‖(u 0 : FortetMourierMeasure S)‖ := by linarith [hdist, congrArg norm (hμs 0)]
        _ = (C : ℝ) := add_comm R _
    rw [measureReal_def] at hle
    rw [← ENNReal.ofReal_toReal (measure_ne_top (μs n : Measure S) Set.univ)]
    simpa using ENNReal.ofReal_le_ofReal hle
  have htight : IsTightMeasureSet (Set.range fun n ↦ (μs n : Measure S)) := by
    by_cases hne : Nonempty S
    · rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]; intro ε hε
      rcases eq_or_ne ε ∞ with rfl | hε_top
      · exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
      · let ε_r : ℝ := ε.toReal
        have hε_r_pos : 0 < ε_r := ENNReal.toReal_pos hε.ne' hε_top
        let seq := TopologicalSpace.denseSeq S
        have hseq : DenseRange seq := TopologicalSpace.denseRange_denseSeq S
        choose M hM using fun k : ℕ ↦ tightness_step_of_cauchySeq seq hseq hcauchy_fm
          (by positivity : 0 < 1 / ((k : ℝ) + 1)) (by positivity : 0 < ε_r / 2 ^ (k + 1))
        let B : ℕ → Set S := fun k ↦ ⋃ j < M k, Metric.closedBall (seq j) (1 / ((k : ℝ) + 1))
        let K : Set S := ⋂ k : ℕ, B k
        have hB_closed : ∀ k, IsClosed (B k) := fun k ↦ by
          rw [show B k = ⋃ j ∈ Finset.range (M k),
            Metric.closedBall (seq j) (1 / ((k : ℝ) + 1)) by ext x; simp [B]]
          exact isClosed_biUnion_finset fun _ _ ↦ Metric.isClosed_closedBall
        have hK_tb : TotallyBounded K := Metric.totallyBounded_iff.mpr fun δ hδ ↦ by
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
          refine ⟨(fun j : ℕ ↦ seq j) '' {j | j < M k},
            ((Set.finite_lt_nat (M k)).image seq), fun x hx ↦ ?_⟩
          obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp ((mem_iInter.mp hx) k)
          exact mem_iUnion₂.mpr ⟨seq j, ⟨j, hj, rfl⟩,
            lt_of_le_of_lt (Metric.mem_closedBall.mp hxj) hk⟩
        refine ⟨K, isCompact_iff_totallyBounded_isComplete.mpr
          ⟨hK_tb, (isClosed_iInter hB_closed).isComplete⟩, ?_⟩
        rintro _ ⟨n, rfl⟩
        have hterm : ∀ k : ℕ, ε_r / 2 ^ (k + 1) = (ε_r / 2) * (1 / 2 : ℝ) ^ k := fun k ↦ by
          rw [pow_succ', one_div_pow]; ring
        have hsumm : Summable fun k : ℕ ↦ ε_r / 2 ^ (k + 1) :=
          ((summable_geometric_two.mul_left (ε_r / 2)).congr fun k ↦ by simp [one_div]).congr
            fun k ↦ (hterm k).symm
        have hsum_eq : (∑' k : ℕ, ε_r / 2 ^ (k + 1)) = ε_r := by
          simp_rw [hterm, tsum_mul_left, tsum_geometric_two]; ring
        calc (μs n : Measure S) Kᶜ
          _ = (μs n : Measure S) (⋃ k : ℕ, (B k)ᶜ) := by rw [compl_iInter]
          _ ≤ ∑' k : ℕ, (μs n : Measure S) (B k)ᶜ := measure_iUnion_le _
          _ ≤ ∑' k : ℕ, ENNReal.ofReal (ε_r / 2 ^ (k + 1)) := tsum_le_tsum fun k ↦ hM k n
          _ = ENNReal.ofReal (∑' k : ℕ, ε_r / 2 ^ (k + 1)) :=
              (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsumm).symm
          _ = ε := by rw [hsum_eq, ENNReal.ofReal_toReal hε_top]
    · rw [not_nonempty_iff] at hne; exact IsTightMeasureSet.of_compactSpace
  obtain ⟨μ₀, φ, hμ₀_fin, hφ_mono, _, hφ_lim⟩ :=
    TauCeti.finite_measure_subseq_limit (fun n ↦ (μs n : Measure S)) C hmass htight
  let μ_lim : FiniteMeasure S := ⟨μ₀, hμ₀_fin⟩
  have hsub_weak : Tendsto (fun k ↦ μs (φ k)) atTop (𝓝 μ_lim) :=
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr hφ_lim
  have hsub_fm : Tendsto (fun k ↦ (u (φ k) : FortetMourierMeasure S)) atTop
      (𝓝 (FortetMourierMeasure.ofFiniteMeasure μ_lim)) := by
    simpa [hμs] using tendsto_finiteMeasure_iff_tendsto_ofFiniteMeasure.mp hsub_weak
  exact ⟨⟨FortetMourierMeasure.ofFiniteMeasure μ_lim,
    FortetMourierMeasure.ofFiniteMeasure_nonneg μ_lim⟩, tendsto_subtype_rng.mpr
      (tendsto_nhds_of_cauchySeq_of_subseq hu_val hφ_mono.tendsto_atTop hsub_fm)⟩

/-! ### Weak limits of $L^p$-density measures (Theorem 3.2) -/

private lemma finiteMeasure_le_liminf_measure_open_of_tendsto {S : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {μs : ℕ → FiniteMeasure S} {μ : FiniteMeasure S}
    (htend : Tendsto μs atTop (𝓝 μ)) {U : Set S} (hU : IsOpen U) :
    (μ : Measure S) U ≤ Filter.liminf (fun n ↦ (μs n : Measure S) U) atTop := by
  let _ : MetricSpace S := TopologicalSpace.completelyMetrizableMetric S
  have hcompl := FiniteMeasure.limsup_measure_closed_le_of_tendsto htend hU.isClosed_compl
  have hmass : Tendsto (fun n ↦ (μs n : Measure S).real Set.univ) atTop
      (𝓝 ((μ : Measure S).real Set.univ)) := by
    simp_rw [finiteMeasure_real_univ_eq_mass]
    exact (NNReal.continuous_coe.tendsto μ.mass).comp htend.mass
  refine le_of_forall_lt fun c hc ↦ ?_
  have hc_real : c.toReal < (μ : Measure S).real U :=
    ENNReal.toReal_strict_mono (measure_ne_top _ _) hc
  let ε : ℝ := ((μ : Measure S).real U - c.toReal) / 3
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr hc_real) (by norm_num)
  have hcb : c < ENNReal.ofReal (c.toReal + ε) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal (hc.trans_le le_top).ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_of_pos_right _ hε_pos)
  have hev_Uc := Filter.eventually_lt_of_limsup_lt (hcompl.trans_lt
    (ENNReal.lt_add_right (measure_ne_top _ _) (ENNReal.ofReal_pos.mpr hε_pos).ne'))
  have hev_univ := hmass.eventually (Ioi_mem_nhds (sub_lt_self _ hε_pos))
  refine hcb.trans_le (Filter.le_liminf_of_le (h := (hev_Uc.and hev_univ).mono fun n
      ⟨hnUc, hnuniv⟩ ↦ ?_))
  have hnUc_real : (μs n : Measure S).real Uᶜ < (μ : Measure S).real Uᶜ + ε := by
    have h1 := ENNReal.toReal_strict_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) hnUc
    rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hε_pos.le] at h1
  rw [measureReal_compl hU.measurableSet, measureReal_compl hU.measurableSet] at hnUc_real
  have hreal_b : c.toReal + ε ≤ (μs n : Measure S).real U := by
    have : (μ : Measure S).real U - c.toReal = 3 * ε := by dsimp [ε]; ring
    linarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top (μs n : Measure S) U)]
  exact ENNReal.ofReal_le_ofReal hreal_b

private lemma sigmaFinite_restrict_of_isSigmaCompact {S : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {ν : Measure S} (hν : IsPositiveRadonMeasure ν)
    {S_star : Set S} (hS : IsSigmaCompact S_star) :
    SigmaFinite (ν.restrict S_star) := by
  let _ : IsFiniteMeasureOnCompacts ν := hν.isFiniteMeasureOnCompacts
  obtain ⟨K, hK_comp, rfl⟩ := hS
  refine Measure.FiniteSpanningSetsIn.sigmaFinite (C := Set.univ)
    { set := fun n ↦ match n with | 0 => (⋃ m, K m)ᶜ | m + 1 => K m
      set_mem := fun _ ↦ trivial
      finite := fun n ↦ by
        cases n with
        | zero =>
          rw [Measure.restrict_apply
            (MeasurableSet.iUnion fun m ↦ (hK_comp m).measurableSet).compl,
            compl_inter_self, measure_empty]; exact ENNReal.zero_lt_top
        | succ m =>
          exact (Measure.le_iff'.mp Measure.restrict_le_self (K m)).trans_lt
            (hK_comp m).measure_lt_top
      spanning := by
        ext x; simp only [mem_iUnion, mem_univ, iff_true]
        by_cases hx : x ∈ ⋃ m, K m
        · obtain ⟨m, hm⟩ := mem_iUnion.mp hx; exact ⟨m + 1, hm⟩
        · exact ⟨0, hx⟩ }

/-- Part (i) of Theorem 3.2 (`Lem:BoundedWeakLimits`): a weakly convergent sequence of
`L^p_+`-density measures `μ_n = f_n dν` and its weak limit `μ_*` are concentrated on a common
`σ`-compact set `S_*`, and `ν_* = ν.restrict S_*` is `σ`-finite. -/
theorem boundedWeakLimits_sigmaCompact {S : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {ν : Measure S} (hν : IsPositiveRadonMeasure ν) {p : ℝ≥0∞}
    {f : ℕ → S → ℝ} (hf : ∀ n, MemLpNonneg ν p (f n)) {μ_star : FiniteMeasure S}
    (htend : Tendsto (fun n ↦ densityFiniteMeasure ν (f n) (hf n).integrable (hf n).ae_nonneg)
      atTop (𝓝 μ_star)) :
    ∃ S_star : Set S, IsSigmaCompact S_star ∧ MeasurableSet S_star ∧
      (μ_star : Measure S) S_starᶜ = 0 ∧
      (∀ n, ((densityFiniteMeasure ν (f n) (hf n).integrable (hf n).ae_nonneg :
        FiniteMeasure S) : Measure S) S_starᶜ = 0) ∧
      SigmaFinite (ν.restrict S_star) := by
  have htight := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_insert_range_of_tendsto htend)
  choose K hK_comp hK_tail using fun m : ℕ ↦
    htight (1 / ((m : ℝ≥0∞) + 1)) (ENNReal.div_pos one_ne_zero (by simp))
  let S_star : Set S := ⋃ m, K m
  have hconc : ∀ ρ ∈ insert (μ_star : Measure S)
      (Set.range fun n ↦ ((densityFiniteMeasure ν (f n) (hf n).integrable
        (hf n).ae_nonneg : FiniteMeasure S) : Measure S)),
      ρ S_starᶜ = 0 := fun ρ hρ ↦ le_antisymm
    (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ by
      obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt (ENNReal.coe_ne_zero.mpr hε.ne')
      calc ρ S_starᶜ ≤ ρ (K m)ᶜ := measure_mono (compl_subset_compl.mpr (subset_iUnion K m))
        _ ≤ 1 / ((m : ℝ≥0∞) + 1) := hK_tail m ρ hρ
        _ ≤ (m : ℝ≥0∞)⁻¹ := by rw [one_div]; exact ENNReal.inv_le_inv.mpr (by simp)
        _ ≤ 0 + (ε : ℝ≥0∞) := by simpa using hm.le) zero_le
  exact ⟨S_star, ⟨K, hK_comp, rfl⟩, MeasurableSet.iUnion fun m ↦ (hK_comp m).measurableSet,
    hconc _ (mem_insert_iff.mpr (Or.inl rfl)), fun n ↦ hconc _ (mem_insert_of_mem _ ⟨n, rfl⟩),
    sigmaFinite_restrict_of_isSigmaCompact hν ⟨K, hK_comp, rfl⟩⟩

/-- Fortet–Mourier norm convergence version of Part (i) of Theorem 3.2
(`Lem:BoundedWeakLimits`). -/
theorem boundedWeakLimits_sigmaCompact_fm {S : Type*}
    [MetricSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {ν : Measure S} (hν : IsPositiveRadonMeasure ν) {p : ℝ≥0∞}
    {f : ℕ → S → ℝ} (hf : ∀ n, MemLpNonneg ν p (f n)) {μ_star : FiniteMeasure S}
    (htend : Tendsto (fun n ↦ FortetMourierMeasure.ofFiniteMeasure
      (densityFiniteMeasure ν (f n) (hf n).integrable (hf n).ae_nonneg))
      atTop (𝓝 (FortetMourierMeasure.ofFiniteMeasure μ_star))) :
    ∃ S_star : Set S, IsSigmaCompact S_star ∧ MeasurableSet S_star ∧
      (μ_star : Measure S) S_starᶜ = 0 ∧
      (∀ n, ((densityFiniteMeasure ν (f n) (hf n).integrable (hf n).ae_nonneg :
        FiniteMeasure S) : Measure S) S_starᶜ = 0) ∧
      SigmaFinite (ν.restrict S_star) :=
  boundedWeakLimits_sigmaCompact hν hf
    (tendsto_finiteMeasure_iff_tendsto_ofFiniteMeasure.mpr htend)

private lemma lp_fin_triangle {p : ℝ} (hp : 1 < p) {N : ℕ} (a b : Fin N → ℝ) :
    (∑ k : Fin N, |a k + b k| ^ p) ^ (1 / p) ≤
      (∑ k : Fin N, |a k| ^ p) ^ (1 / p) + (∑ k : Fin N, |b k| ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  let e := WithLp.equiv (ENNReal.ofReal p) (Fin N → ℝ)
  have hpr : 0 < (ENNReal.ofReal p).toReal := by rw [ENNReal.toReal_ofReal hp0.le]; exact hp0
  have htri := norm_add_le (e.symm a) (e.symm b)
  rw [PiLp.norm_eq_sum hpr, PiLp.norm_eq_sum hpr, PiLp.norm_eq_sum hpr,
    ENNReal.toReal_ofReal hp0.le] at htri
  simpa [e, Real.norm_eq_abs] using htri

private lemma measure_le_liminf_eLpNorm_mul_rpow_of_isOpen {S : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {ν : Measure S} {p : ℝ≥0∞} (hp : 1 < p)
    {f : ℕ → S → ℝ} (hf : ∀ n, MemLpNonneg ν p (f n)) {μ_star : FiniteMeasure S}
    (htend : Tendsto (fun n ↦ densityFiniteMeasure ν (f n) (hf n).integrable (hf n).ae_nonneg)
      atTop (𝓝 μ_star))
    (hlim : Filter.liminf (fun n ↦ eLpNorm (f n) p ν) atTop < ∞)
    {K : ℕ → Set S} (hK_mono : Monotone K) (hK_meas : ∀ m, MeasurableSet (K m))
    {S_star : Set S} (hK_union : (⋃ m, K m) = S_star)
    (hf_conc : ∀ n, ((densityFiniteMeasure ν (f n) (hf n).integrable (hf n).ae_nonneg :
      FiniteMeasure S) : Measure S) S_starᶜ = 0)
    {U : Set S} (hU : IsOpen U) (hνU_top : (ν.restrict S_star) U ≠ ⊤) :
    (μ_star : Measure S) U ≤
      Filter.liminf (fun n ↦ eLpNorm (f n) p ν) atTop *
        ((ν.restrict S_star) U) ^ (1 - 1 / p.toReal) := by
  let M_inf := Filter.liminf (fun n ↦ eLpNorm (f n) p ν) atTop
  let α : ℝ := 1 - 1 / p.toReal
  have hα_nonneg : 0 ≤ α := by
    rcases eq_or_ne p ⊤ with rfl | hp_top
    · simp [α]
    · have hp_gt : 1 < p.toReal :=
        ENNReal.toReal_one ▸ ENNReal.toReal_strict_mono hp_top hp
      exact sub_nonneg.mpr ((div_le_one (zero_lt_one.trans hp_gt)).mpr hp_gt.le)
  let C : ℝ≥0∞ := ((ν.restrict S_star) U) ^ α
  have hC_ne_top : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hα_nonneg hνU_top
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr hδ
  let ε : ℝ≥0∞ := ENNReal.ofReal ((δ : ℝ) / (C.toReal + 1))
  have hlt : M_inf < M_inf + ε :=
    ENNReal.lt_add_right hlim.ne (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  obtain ⟨φ, hφ_mono, hφ⟩ :=
    Filter.extraction_of_frequently_atTop (Filter.frequently_lt_of_liminf_lt (h := hlt))
  have hopen := finiteMeasure_le_liminf_measure_open_of_tendsto
    (htend.comp hφ_mono.tendsto_atTop) hU
  have hbound_j : ∀ j : ℕ, ((densityFiniteMeasure ν (f (φ j)) (hf (φ j)).integrable
      (hf (φ j)).ae_nonneg : FiniteMeasure S) : Measure S) U ≤ (M_inf + ε) * C := fun j ↦ by
    let μj : Measure S := (densityFiniteMeasure ν (f (φ j)) (hf (φ j)).integrable
      (hf (φ j)).ae_nonneg : Measure S)
    have hμj_Km : ∀ m : ℕ, μj (U ∩ K m) ≤ (M_inf + ε) * C := fun m ↦ by
      have hμj_eq : μj (U ∩ K m) = eLpNorm (f (φ j)) 1 (ν.restrict (U ∩ K m)) := by
        rw [densityFiniteMeasure_toMeasure_apply _ _ _ _ (hU.measurableSet.inter (hK_meas m)),
          eLpNorm_one_eq_lintegral_eNorm (hf (φ j)).integrable.aestronglyMeasurable.restrict]
        refine lintegral_congr_ae ((ae_restrict_of_ae (hf (φ j)).ae_nonneg).mono fun x hx ↦ ?_)
        dsimp only; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx]
      have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (μ := ν.restrict (U ∩ K m)) (f := f (φ j)) hp.le
        (hf (φ j)).integrable.aestronglyMeasurable.restrict
      rw [hμj_eq]
      calc eLpNorm (f (φ j)) 1 (ν.restrict (U ∩ K m))
        _ ≤ eLpNorm (f (φ j)) p (ν.restrict (U ∩ K m)) *
              (ν.restrict (U ∩ K m)) Set.univ ^ α := by simpa [α] using hcomp
        _ ≤ eLpNorm (f (φ j)) p ν * C := by
            refine mul_le_mul' (eLpNorm_mono_measure _ Measure.restrict_le_self)
              (ENNReal.rpow_le_rpow ?_ hα_nonneg)
            rw [Measure.restrict_apply_univ, Measure.restrict_apply hU.measurableSet]
            exact measure_mono (inter_subset_inter_right U (hK_union ▸ subset_iUnion K m))
        _ ≤ (M_inf + ε) * C := mul_le_mul' (hφ j).le le_rfl
    have hμj_Sstar : μj (U ∩ S_star) ≤ (M_inf + ε) * C := by
      have hmono : Monotone fun m ↦ U ∩ K m := fun _ _ h ↦ inter_subset_inter_right U (hK_mono h)
      rw [← hK_union, inter_iUnion, hmono.measure_iUnion]; exact iSup_le hμj_Km
    calc μj U ≤ μj ((U ∩ S_star) ∪ S_starᶜ) := measure_mono fun x hx ↦ by
          by_cases hxS : x ∈ S_star; exacts [Or.inl ⟨hx, hxS⟩, Or.inr hxS]
      _ ≤ μj (U ∩ S_star) + μj S_starᶜ := measure_union_le _ _
      _ ≤ (M_inf + ε) * C := by rw [hf_conc (φ j), add_zero]; exact hμj_Sstar
  have hlim_le : Filter.liminf (fun j ↦ ((densityFiniteMeasure ν (f (φ j))
      (hf (φ j)).integrable (hf (φ j)).ae_nonneg : FiniteMeasure S) : Measure S) U)
      atTop ≤ (M_inf + ε) * C :=
    Filter.liminf_le_of_frequently_le' (Eventually.of_forall hbound_j).frequently
  have hε_mul : ε * C ≤ (δ : ℝ≥0∞) := by
    have hmul_r : ((δ : ℝ) / (C.toReal + 1)) * C.toReal ≤ (δ : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    calc ε * C = ε * ENNReal.ofReal C.toReal := by rw [ENNReal.ofReal_toReal hC_ne_top]
      _ = ENNReal.ofReal (((δ : ℝ) / (C.toReal + 1)) * C.toReal) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ (δ : ℝ≥0∞) := (ENNReal.ofReal_le_ofReal hmul_r).trans_eq ENNReal.ofReal_coe_nnreal
  calc (μ_star : Measure S) U ≤ (M_inf + ε) * C := hopen.trans hlim_le
    _ = M_inf * C + ε * C := add_mul M_inf ε C
    _ ≤ M_inf * C + (δ : ℝ≥0∞) := add_le_add le_rfl hε_mul

private lemma measure_le_liminf_eLpNorm_mul_rpow {S : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {ν : Measure S} (hν : IsPositiveRadonMeasure ν) {p : ℝ≥0∞} (hp : 1 < p)
    {f : ℕ → S → ℝ} (hf : ∀ n, MemLpNonneg ν p (f n)) {μ_star : FiniteMeasure S}
    (htend : Tendsto (fun n ↦ densityFiniteMeasure ν (f n) (hf n).integrable (hf n).ae_nonneg)
      atTop (𝓝 μ_star))
    (hlim : Filter.liminf (fun n ↦ eLpNorm (f n) p ν) atTop < ∞)
    {K : ℕ → Set S} (hK_mono : Monotone K) (hK_comp : ∀ m, IsCompact (K m))
    {S_star : Set S} (hK_union : (⋃ m, K m) = S_star)
    (hμ_conc : (μ_star : Measure S) S_starᶜ = 0)
    (hf_conc : ∀ n, ((densityFiniteMeasure ν (f n) (hf n).integrable (hf n).ae_nonneg :
      FiniteMeasure S) : Measure S) S_starᶜ = 0) :
    (∀ m (E : Set S), (μ_star : Measure S) (E ∩ K m) ≤
      Filter.liminf (fun n ↦ eLpNorm (f n) p ν) atTop * (ν (E ∩ K m)) ^ (1 - 1 / p.toReal)) ∧
      ((μ_star : Measure S) ≪ ν.restrict S_star) ∧ ((μ_star : Measure S) ≪ ν) := by
  let _ : IsFiniteMeasureOnCompacts ν := hν.isFiniteMeasureOnCompacts
  let _ : ν.OuterRegular := hν.outerRegular
  let M_inf := Filter.liminf (fun n ↦ eLpNorm (f n) p ν) atTop
  let α : ℝ := 1 - 1 / p.toReal
  have hα_pos : 0 < α := by
    rcases eq_or_ne p ⊤ with rfl | hp_top
    · simp [α]
    · have hp_gt : 1 < p.toReal :=
        ENNReal.toReal_one ▸ ENNReal.toReal_strict_mono hp_top hp
      exact sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp_gt)).mpr hp_gt)
  have hKm : ∀ m (E : Set S), (μ_star : Measure S) (E ∩ K m) ≤ M_inf * (ν (E ∩ K m)) ^ α :=
    fun m E ↦ by
      have hfin : ν (E ∩ K m) ≠ ⊤ :=
        ((measure_mono inter_subset_right).trans_lt (hK_comp m).measure_lt_top).ne
      have hcont : Tendsto (fun δ : ℝ ↦ M_inf * (ν (E ∩ K m) + ENNReal.ofReal δ) ^ α)
          (𝓝[>] 0) (𝓝 (M_inf * (ν (E ∩ K m)) ^ α)) :=
        ((ENNReal.continuous_const_mul hlim.ne).comp ENNReal.continuous_rpow_const).tendsto
          (ν (E ∩ K m)) |>.comp (by
            simpa using ((ENNReal.continuous_ofReal.tendsto 0).mono_left
              nhdsWithin_le_nhds).const_add (ν (E ∩ K m)))
      refine ge_of_tendsto hcont
        (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun δ hδ ↦ ?_))
      obtain ⟨U, hEU, hU_open, hU_lt⟩ := Set.exists_isOpen_lt_add (E ∩ K m) hfin
        (ENNReal.ofReal_pos.mpr hδ).ne'
      have hνU_top : (ν.restrict S_star) U ≠ ⊤ :=
        ((Measure.le_iff'.mp Measure.restrict_le_self U).trans_lt (hU_lt.trans
          (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hfin, ENNReal.ofReal_lt_top⟩))).ne
      calc (μ_star : Measure S) (E ∩ K m) ≤ (μ_star : Measure S) U := measure_mono hEU
        _ ≤ M_inf * ((ν.restrict S_star) U) ^ α := measure_le_liminf_eLpNorm_mul_rpow_of_isOpen
            hp hf htend hlim hK_mono (fun j ↦ (hK_comp j).measurableSet) hK_union hf_conc
            hU_open hνU_top
        _ ≤ M_inf * (ν (E ∩ K m) + ENNReal.ofReal δ) ^ α := mul_le_mul_of_nonneg_left
            (ENNReal.rpow_le_rpow ((Measure.le_iff'.mp Measure.restrict_le_self U).trans
              hU_lt.le) hα_pos.le) zero_le
  have hac_star : (μ_star : Measure S) ≪ ν.restrict S_star := fun E hE0 ↦ by
    have hKm0 : ∀ m, (μ_star : Measure S) (E ∩ K m) = 0 := fun m ↦ by
      have hν0 : ν (E ∩ K m) = 0 := le_antisymm
        ((measure_mono (inter_subset_inter_right E (hK_union ▸ subset_iUnion K m))).trans
          ((Measure.le_restrict_apply _ _).trans hE0.le)) zero_le
      have hle := hKm m E; rw [hν0, ENNReal.zero_rpow_of_pos hα_pos, mul_zero] at hle
      exact le_antisymm hle zero_le
    have hS0 : (μ_star : Measure S) (E ∩ S_star) = 0 := by
      have hmono : Monotone fun m ↦ E ∩ K m := fun _ _ h ↦ inter_subset_inter_right E (hK_mono h)
      rw [← hK_union, inter_iUnion, hmono.measure_iUnion]; simp [hKm0]
    refine le_antisymm ?_ zero_le
    calc (μ_star : Measure S) E
      _ ≤ (μ_star : Measure S) ((E ∩ S_star) ∪ S_starᶜ) := measure_mono fun x hx ↦ by
            by_cases hxS : x ∈ S_star; exacts [Or.inl ⟨hx, hxS⟩, Or.inr hxS]
      _ ≤ (μ_star : Measure S) (E ∩ S_star) + (μ_star : Measure S) S_starᶜ := measure_union_le _ _
      _ = 0 := by rw [hS0, hμ_conc, add_zero]
  exact ⟨hKm, hac_star, hac_star.trans (Measure.restrict_le_self.absolutelyContinuous)⟩

private lemma boundedWeakLimits_eLpNorm_top_le {S : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {ν : Measure S} (hν : IsPositiveRadonMeasure ν) {μ_star : FiniteMeasure S}
    {K : ℕ → Set S} (hK_comp : ∀ m, IsCompact (K m))
    {S_star : Set S} (hK_union : (⋃ m, K m) = S_star)
    (hS_meas : MeasurableSet S_star) (hSigma : SigmaFinite (ν.restrict S_star))
    (hac : (μ_star : Measure S) ≪ ν.restrict S_star) {M : ℝ} (hM0 : 0 ≤ M)
    (hbound : ∀ m (E : Set S), (μ_star : Measure S) (E ∩ K m) ≤ ENNReal.ofReal M * ν (E ∩ K m)) :
    eLpNorm (fun x ↦ ((μ_star : Measure S).rnDeriv (ν.restrict S_star) x).toReal) ⊤
      (ν.restrict S_star) ≤ ENNReal.ofReal M := by
  let _ : IsFiniteMeasureOnCompacts ν := hν.isFiniteMeasureOnCompacts
  let _ : SigmaFinite (ν.restrict S_star) := hSigma
  let ν_star := ν.restrict S_star
  let g₀ : S → ℝ := fun x ↦ ((μ_star : Measure S).rnDeriv ν_star x).toReal
  have hg₀_m : Measurable g₀ := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  rw [eLpNorm_exponent_top hg₀_m.aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_bound ?_
  have hbad_zero : ∀ m k : ℕ, ν (K m ∩ {x | M + 1 / ((k : ℝ) + 1) ≤ g₀ x}) = 0 := fun m k ↦ by
    let E := K m ∩ {x | M + 1 / ((k : ℝ) + 1) ≤ g₀ x}
    have hE_meas : MeasurableSet E :=
      (hK_comp m).measurableSet.inter (measurableSet_le measurable_const hg₀_m)
    by_contra hnz
    have hE_lt : ν E < ⊤ := (measure_mono inter_subset_left).trans_lt (hK_comp m).measure_lt_top
    have hE_real_pos : 0 < ν.real E := ENNReal.toReal_pos hnz hE_lt.ne
    have hν_star_E : ν_star E = ν E := by
      rw [Measure.restrict_apply hE_meas,
        inter_eq_left.mpr (inter_subset_left.trans (hK_union ▸ subset_iUnion K m))]
    have hμ_le : (μ_star : Measure S).real E ≤ M * ν.real E := by
      have h1 := hbound m E
      rw [inter_eq_left.mpr (inter_subset_left : E ⊆ K m)] at h1
      have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE_lt.ne) h1
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM0] at h2
    have hμ_ge : (M + 1 / ((k : ℝ) + 1)) * ν.real E ≤ (μ_star : Measure S).real E := by
      rw [← Measure.setIntegral_toReal_rnDeriv hac E, ← (by
        simp [hν_star_E, Measure.real, mul_comm] : ∫ _ in E, (M + 1 / ((k : ℝ) + 1)) ∂ν_star =
          (M + 1 / ((k : ℝ) + 1)) * ν.real E)]
      exact setIntegral_mono_on (integrableOn_const (by rw [hν_star_E]; exact hE_lt.ne))
        (Measure.integrableOn_toReal_rnDeriv (measure_ne_top _ _)) hE_meas fun x hx ↦ hx.2
    have hk_le := (mul_le_mul_iff_left₀ hE_real_pos).mp (hμ_ge.trans hμ_le)
    linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
  have hnull : ν_star {x | M < ‖g₀ x‖} = 0 := by
    have hsub : {x | M < ‖g₀ x‖} ⊆
        S_starᶜ ∪ ⋃ m : ℕ, ⋃ k : ℕ, (K m ∩ {x | M + 1 / ((k : ℝ) + 1) ≤ g₀ x}) := fun x hx ↦ by
      rw [mem_ofPred_eq, Real.norm_of_nonneg ENNReal.toReal_nonneg] at hx
      by_cases hxS : x ∈ S_star
      · obtain ⟨m, hm⟩ := mem_iUnion.mp (hK_union ▸ hxS)
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
        exact Or.inr (mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨k, hm,
          by change M + 1 / ((k : ℝ) + 1) ≤ g₀ x; linarith⟩⟩)
      · exact Or.inl hxS
    refine measure_mono_null hsub (measure_union_null (by simp [ν_star, hS_meas])
      (measure_iUnion_null fun m ↦ measure_iUnion_null fun k ↦ ?_))
    have hmeas : MeasurableSet (K m ∩ {x | M + 1 / ((k : ℝ) + 1) ≤ g₀ x}) :=
      (hK_comp m).measurableSet.inter (measurableSet_le measurable_const hg₀_m)
    rw [Measure.restrict_apply hmeas]
    exact measure_mono_null inter_subset_left (hbad_zero m k)
  exact ae_iff.mpr (by simpa [not_le] using hnull)

private lemma boundedWeakLimits_partition_sum_le {S : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {ν : Measure S} [IsFiniteMeasureOnCompacts ν] [ν.OuterRegular]
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤)
    {f : ℕ → S → ℝ} (hf : ∀ n, MemLpNonneg ν p (f n)) {μ_star : FiniteMeasure S}
    (htend : Tendsto (fun n ↦ densityFiniteMeasure ν (f n) (hf n).integrable (hf n).ae_nonneg)
      atTop (𝓝 μ_star))
    {K : ℕ → Set S} (hK_comp : ∀ m, IsCompact (K m))
    {S_star : Set S} (hK_union : (⋃ m, K m) = S_star)
    [SigmaFinite (ν.restrict S_star)] (hac : (μ_star : Measure S) ≪ ν.restrict S_star)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hlim : Filter.liminf (fun n ↦ eLpNorm (f n) p ν) atTop ≤ ENNReal.ofReal M)
    (m : ℕ) {N : ℕ} {A : Fin N → Set S}
    (hA : IsFinitePosMeasurablePartition (ν.restrict (K m)) A) :
    ∑ k : Fin N, ((ν.restrict (K m)).real (A k)) ^ (1 - p.toReal) *
      |∫ x in A k, ((μ_star : Measure S).rnDeriv (ν.restrict S_star) x).toReal
        ∂(ν.restrict (K m))| ^ p.toReal ≤ M ^ p.toReal := by
  let ν_star := ν.restrict S_star
  let ν_m := ν.restrict (K m)
  let g₀ : S → ℝ := fun x ↦ ((μ_star : Measure S).rnDeriv ν_star x).toReal
  let pr : ℝ := p.toReal
  have hpr : 1 < pr := by
    dsimp [pr]; rw [← ENNReal.toReal_one]; exact ENNReal.toReal_strict_mono hp_top hp
  have hp0 : 0 < pr := zero_lt_one.trans hpr
  have hp_eq : ENNReal.ofReal pr = p := ENNReal.ofReal_toReal hp_top
  let q_exp : ℝ := 1 - 1 / pr
  have hq_pos : 0 < q_exp := sub_pos.mpr ((div_lt_one hp0).mpr hpr)
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp [Real.rpow_nonneg hM0]
  let B : Fin N → Set S := fun k ↦ A k ∩ K m
  have hB_meas : ∀ k, MeasurableSet (B k) := fun k ↦ (hA.2.1 k).inter (hK_comp m).measurableSet
  have hνm_B : ∀ k, ν_m.real (A k) = ν.real (B k) := fun k ↦ by
    simp [ν_m, Measure.real, Measure.restrict_apply (hA.2.1 k), B]
  have hB_lt_top : ∀ k, ν (B k) ≠ ⊤ := fun k ↦
    ((measure_mono (inter_subset_right : B k ⊆ K m)).trans_lt (hK_comp m).measure_lt_top).ne
  have hB_pos : ∀ k, 0 < ν.real (B k) := fun k ↦ ENNReal.toReal_pos
    (pos_iff_ne_zero.mp (by simpa [B, ← Measure.restrict_apply (hA.2.1 k)] using hA.2.2.2 k))
    (hB_lt_top k)
  have hint_B : ∀ k, ∫ x in A k, g₀ x ∂ν_m = (μ_star : Measure S).real (B k) := fun k ↦ by
    have h1 : ν_m.restrict (A k) = ν.restrict (B k) := by
      simpa [ν_m, B] using Measure.restrict_restrict (hA.2.1 k)
    have h2 : ν_star.restrict (B k) = ν.restrict (B k) := by
      rw [Measure.restrict_restrict (hB_meas k),
        inter_eq_left.mpr ((inter_subset_right : B k ⊆ K m).trans (hK_union ▸ subset_iUnion K m))]
    rw [(Measure.setIntegral_toReal_rnDeriv hac (B k)).symm]; congr 1; exact h1.trans h2.symm
  have h_eps : ∀ ε : ℝ, 0 < ε → (∑ k : Fin N, (ν.real (B k)) ^ (1 - pr) *
        ((μ_star : Measure S).real (B k)) ^ pr) ^ (1 / pr) ≤ M + ε := fun ε hε ↦ by
    let c_max : ℝ := (Finset.univ : Finset (Fin N)).sup'
      ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩ (fun k ↦ (ν.real (B k)) ^ (-q_exp))
    have hc_le : ∀ k : Fin N, (ν.real (B k)) ^ (-q_exp) ≤ c_max := fun k ↦
      Finset.le_sup' (fun j : Fin N ↦ (ν.real (B j)) ^ (-q_exp)) (Finset.mem_univ k)
    have hc_nonneg : 0 ≤ c_max :=
      (Real.rpow_nonneg (hB_pos ⟨0, hN_pos⟩).le _).trans (hc_le ⟨0, hN_pos⟩)
    let η : ℝ := (ε / (3 * (N : ℝ))) / (c_max + 1)
    have hη_pos : 0 < η := by positivity
    let r : ℝ := ((ε / (3 * (N : ℝ))) / ((M + ε / 3 + 1) * (c_max + 1))) ^ (1 / q_exp)
    have hr_pos : 0 < r := Real.rpow_pos_of_pos (by positivity) _
    have hr_q : r ^ q_exp = (ε / (3 * (N : ℝ))) / ((M + ε / 3 + 1) * (c_max + 1)) := by
      dsimp [r]; rw [one_div, Real.rpow_inv_rpow (by positivity) hq_pos.ne']
    choose U hBU hU_open hU_lt using fun k : Fin N ↦
      Set.exists_isOpen_lt_add (B k) (hB_lt_top k) (ENNReal.ofReal_pos.mpr hr_pos).ne'
    have hU_diff_lt : ∀ k : Fin N, ν (U k \ B k) ≤ ENNReal.ofReal r := fun k ↦ by
      rw [measure_sdiff (hBU k) (hB_meas k).nullMeasurableSet (hB_lt_top k), tsub_le_iff_left]
      exact (hU_lt k).le
    have hev_all : ∀ᶠ n in atTop, ∀ k : Fin N, (μ_star : Measure S).real (B k) - η ≤
        ((densityFiniteMeasure ν (f n) (hf n).integrable (hf n).ae_nonneg :
          FiniteMeasure S) : Measure S).real (U k) := by
      rw [Filter.eventually_all]; intro k
      by_cases hkη : (μ_star : Measure S).real (U k) ≤ η
      · refine Eventually.of_forall fun n ↦ ?_
        linarith [measureReal_mono (hBU k) (μ := (μ_star : Measure S)),
          measureReal_nonneg (μ := (densityFiniteMeasure ν (f n) (hf n).integrable
            (hf n).ae_nonneg : Measure S)) (s := U k)]
      · push Not at hkη
        have hlt_lim : ENNReal.ofReal ((μ_star : Measure S).real (U k) - η) <
            Filter.liminf (fun n ↦ ((densityFiniteMeasure ν (f n) (hf n).integrable
              (hf n).ae_nonneg : FiniteMeasure S) : Measure S) (U k)) atTop := by
          have h1 : ENNReal.ofReal ((μ_star : Measure S).real (U k) - η) <
              (μ_star : Measure S) (U k) := by
            rw [← ENNReal.ofReal_toReal (measure_ne_top (μ_star : Measure S) (U k))]
            exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hη_pos hkη)).mpr (by linarith)
          exact h1.trans_le (finiteMeasure_le_liminf_measure_open_of_tendsto htend (hU_open k))
        refine (Filter.eventually_lt_of_lt_liminf hlt_lim).mono fun n hn ↦ ?_
        have hn' := ENNReal.toReal_strict_mono (measure_ne_top _ _) hn
        rw [ENNReal.toReal_ofReal (sub_pos.mpr hkη).le] at hn'
        change (μ_star : Measure S).real (U k) - η < ((densityFiniteMeasure ν (f n)
          (hf n).integrable (hf n).ae_nonneg : FiniteMeasure S) : Measure S).real (U k) at hn'
        linarith [measureReal_mono (hBU k) (μ := (μ_star : Measure S))]
    have hfreq_norm : ∃ᶠ n in atTop, eLpNorm (f n) p ν < ENNReal.ofReal (M + ε / 3) :=
      Filter.frequently_lt_of_liminf_lt (h := hlim.trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)))
    obtain ⟨n, hn_meas, hn_norm⟩ := (hev_all.and_frequently hfreq_norm).exists
    have hn_norm_real : (eLpNorm (f n) p ν).toReal ≤ M + ε / 3 := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn_norm.le
      rwa [ENNReal.toReal_ofReal (by positivity)] at h1
    let a : Fin N → ℝ := fun k ↦ (ν.real (B k)) ^ (-q_exp) * ∫ x in B k, f n x ∂ν
    let b : Fin N → ℝ := fun k ↦ (ν.real (B k)) ^ (-q_exp) * ∫ x in U k \ B k, f n x ∂ν
    let c : Fin N → ℝ := fun k ↦ (ν.real (B k)) ^ (-q_exp) * η
    let d : Fin N → ℝ := fun k ↦ (ν.real (B k)) ^ (-q_exp) * (μ_star : Measure S).real (B k)
    have hpow_q : (-q_exp) * pr = 1 - pr := by dsimp [q_exp]; field_simp [hp0.ne']; ring
    have hsum_d : (∑ k : Fin N, (ν.real (B k)) ^ (1 - pr) *
        ((μ_star : Measure S).real (B k)) ^ pr) ^ (1 / pr) ≤
        (∑ k : Fin N, |(a k + b k) + c k| ^ pr) ^ (1 / pr) := by
      refine Real.rpow_le_rpow (Finset.sum_nonneg fun k _ ↦ mul_nonneg
        (Real.rpow_nonneg (hB_pos k).le _) (Real.rpow_nonneg measureReal_nonneg _))
        (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
      have h_split : ((densityFiniteMeasure ν (f n) (hf n).integrable (hf n).ae_nonneg :
          FiniteMeasure S) : Measure S).real (U k) =
          (∫ x in B k, f n x ∂ν) + ∫ x in U k \ B k, f n x ∂ν := by
        rw [densityFiniteMeasure_measureReal_apply _ _ _ _ (hU_open k).measurableSet]
        conv_lhs => rw [← Set.union_sdiff_cancel (hBU k)]
        exact setIntegral_union disjoint_sdiff_self_right
          ((hU_open k).measurableSet.diff (hB_meas k))
          (hf n).integrable.integrableOn (hf n).integrable.integrableOn
      have hle1 : d k ≤ |(a k + b k) + c k| := le_trans (by
        calc d k = (ν.real (B k)) ^ (-q_exp) * (μ_star : Measure S).real (B k) := rfl
          _ ≤ (ν.real (B k)) ^ (-q_exp) * (((∫ x in B k, f n x ∂ν) +
                ∫ x in U k \ B k, f n x ∂ν) + η) :=
              mul_le_mul_of_nonneg_left (by have := hn_meas k; linarith)
                (Real.rpow_nonneg (hB_pos k).le _)
          _ = (a k + b k) + c k := by dsimp [a, b, c]; ring) (le_abs_self _)
      have hpow_eq : (ν.real (B k)) ^ (1 - pr) * ((μ_star : Measure S).real (B k)) ^ pr =
          (d k) ^ pr := by
        dsimp [d]; rw [Real.mul_rpow (Real.rpow_nonneg (hB_pos k).le _) (by positivity),
          ← Real.rpow_mul (hB_pos k).le, hpow_q]
      exact hpow_eq ▸ Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (hB_pos k).le _)
        measureReal_nonneg) hle1 hp0.le
    have ha_bd : (∑ k : Fin N, |a k| ^ pr) ^ (1 / pr) ≤ M + ε / 3 := by
      have hsum_a : ∑ k : Fin N, |a k| ^ pr =
          ∑ k : Fin N, (ν_m.real (A k)) ^ (1 - pr) * |∫ x in A k, f n x ∂ν_m| ^ pr :=
        Finset.sum_congr rfl fun k _ ↦ by
          have hint_eq : ∫ x in B k, f n x ∂ν = ∫ x in A k, f n x ∂ν_m := by
            rw [show ν_m.restrict (A k) = ν.restrict (B k) by
              simpa [ν_m, B] using Measure.restrict_restrict (hA.2.1 k)]
          dsimp [a]
          rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (hB_pos k).le _),
            Real.mul_rpow (Real.rpow_nonneg (hB_pos k).le _) (abs_nonneg _),
            ← Real.rpow_mul (hB_pos k).le, hpow_q, hνm_B k, hint_eq]
      have : IsFiniteMeasure ν_m :=
        ⟨by rw [Measure.restrict_apply_univ]; exact (hK_comp m).measure_lt_top⟩
      have hpart_fn := partition_sum_le_eLpNorm_rpow ν_m hpr
        (hp_eq.symm ▸ ((hf n).memLp.mono_measure Measure.restrict_le_self)) hA
      have hnorm_m : (eLpNorm (f n) (ENNReal.ofReal pr) ν_m).toReal ≤ M + ε / 3 := by
        rw [hp_eq]; exact (ENNReal.toReal_mono (hf n).memLp.eLpNorm_lt_top.ne
          (eLpNorm_mono_measure _ Measure.restrict_le_self)).trans hn_norm_real
      calc (∑ k : Fin N, |a k| ^ pr) ^ (1 / pr)
        _ ≤ ((eLpNorm (f n) (ENNReal.ofReal pr) ν_m).toReal ^ pr) ^ (1 / pr) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
              (hsum_a ▸ hpart_fn) (by positivity)
        _ ≤ M + ε / 3 := by
            rwa [one_div, Real.rpow_rpow_inv ENNReal.toReal_nonneg hp0.ne']
    have hconst_sum : ∀ v : Fin N → ℝ, (∀ k, |v k| ≤ ε / (3 * (N : ℝ))) →
        (∑ k : Fin N, |v k| ^ pr) ^ (1 / pr) ≤ ε / 3 := fun v hv ↦ by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
      have hN_pos_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
      have hN_rpow : (N : ℝ) * (ε / (3 * (N : ℝ))) ^ pr ≤ (ε / 3) ^ pr := by
        rw [show ε / (3 * (N : ℝ)) = (N : ℝ)⁻¹ * (ε / 3) by ring,
          Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hN_pos_r.le,
          ← Real.rpow_neg hN_pos_r.le, ← mul_assoc,
          ← Real.rpow_one_add' hN_pos_r.le (by linarith : 1 + -pr ≠ 0)]
        exact (mul_le_mul_of_nonneg_right
          (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)) (by positivity)).trans_eq
          (one_mul _)
      have hsum_le : ∑ k : Fin N, |v k| ^ pr ≤ (ε / 3) ^ pr :=
        (Finset.sum_le_sum fun k _ ↦ Real.rpow_le_rpow (abs_nonneg _) (hv k) hp0.le).trans
          (by simpa using hN_rpow)
      exact (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_le
        (by positivity)).trans_eq (by rw [one_div, Real.rpow_rpow_inv (by positivity) hp0.ne'])
    have hb_bd : (∑ k : Fin N, |b k| ^ pr) ^ (1 / pr) ≤ ε / 3 := hconst_sum b fun k ↦ by
      have hint_Uk : ENNReal.ofReal |∫ x in U k \ B k, f n x ∂ν| ≤
          eLpNorm (f n) p ν * ENNReal.ofReal (r ^ q_exp) := by
        have h1 : ENNReal.ofReal |∫ x in U k \ B k, f n x ∂ν| ≤
            eLpNorm (f n) 1 (ν.restrict (U k \ B k)) := by
          rw [← Real.norm_eq_abs, ofReal_norm, eLpNorm_one_eq_lintegral_eNorm
            (hf n).integrable.aestronglyMeasurable.restrict]
          exact eNorm_integral_le_lintegral_eNorm _
        have h2 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
          (μ := ν.restrict (U k \ B k)) (f := f n) hp.le
          (hf n).integrable.aestronglyMeasurable.restrict
        rw [show 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal = q_exp by simp [q_exp, pr]] at h2
        refine h1.trans (h2.trans (mul_le_mul'
          (eLpNorm_mono_measure _ Measure.restrict_le_self) ?_))
        rw [Measure.restrict_apply_univ, ← ENNReal.ofReal_rpow_of_nonneg hr_pos.le hq_pos.le]
        exact ENNReal.rpow_le_rpow (hU_diff_lt k) hq_pos.le
      have hint_real : |∫ x in U k \ B k, f n x ∂ν| ≤ (M + ε / 3) * r ^ q_exp := by
        have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top (hf n).memLp.eLpNorm_lt_top.ne
          ENNReal.ofReal_ne_top) hint_Uk
        rw [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (Real.rpow_nonneg hr_pos.le _)] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hn_norm_real (Real.rpow_nonneg hr_pos.le _))
      dsimp [b]; rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (hB_pos k).le _)]
      calc (ν.real (B k)) ^ (-q_exp) * |∫ x in U k \ B k, f n x ∂ν|
        _ ≤ (c_max + 1) * ((M + ε / 3 + 1) * r ^ q_exp) :=
            mul_le_mul ((hc_le k).trans (by linarith)) (hint_real.trans
              (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hr_pos.le _)))
              (abs_nonneg _) (by positivity)
        _ = ε / (3 * (N : ℝ)) := by
            rw [hr_q]; field_simp [(by positivity : M + ε / 3 + 1 ≠ 0),
              (by positivity : c_max + 1 ≠ 0)]
    have hc_bd : (∑ k : Fin N, |c k| ^ pr) ^ (1 / pr) ≤ ε / 3 := hconst_sum c fun k ↦ by
      dsimp [c]; rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (hB_pos k).le _),
        abs_of_nonneg hη_pos.le]
      calc (ν.real (B k)) ^ (-q_exp) * η ≤ (c_max + 1) * η :=
            mul_le_mul_of_nonneg_right ((hc_le k).trans (by linarith)) hη_pos.le
        _ = ε / (3 * (N : ℝ)) := by dsimp [η]; field_simp [(by positivity : c_max + 1 ≠ 0)]
    calc (∑ k : Fin N, (ν.real (B k)) ^ (1 - pr) *
          ((μ_star : Measure S).real (B k)) ^ pr) ^ (1 / pr)
      _ ≤ (∑ k : Fin N, |(a k + b k) + c k| ^ pr) ^ (1 / pr) := hsum_d
      _ ≤ (∑ k : Fin N, |a k + b k| ^ pr) ^ (1 / pr) +
            (∑ k : Fin N, |c k| ^ pr) ^ (1 / pr) := lp_fin_triangle hpr _ c
      _ ≤ ((∑ k : Fin N, |a k| ^ pr) ^ (1 / pr) + (∑ k : Fin N, |b k| ^ pr) ^ (1 / pr)) +
            (∑ k : Fin N, |c k| ^ pr) ^ (1 / pr) := add_le_add (lp_fin_triangle hpr a b) le_rfl
      _ ≤ (M + ε / 3 + ε / 3) + ε / 3 := add_le_add (add_le_add ha_bd hb_bd) hc_bd
      _ = M + ε := by ring
  have h_eps_pow : ∀ ε : ℝ, 0 < ε → ∑ k : Fin N, (ν_m.real (A k)) ^ (1 - pr) *
        |∫ x in A k, g₀ x ∂ν_m| ^ pr ≤ (M + ε) ^ pr := fun ε hε ↦ by
    have h1 := Real.rpow_le_rpow (by positivity) (h_eps ε hε) hp0.le
    rw [one_div, Real.rpow_inv_rpow (Finset.sum_nonneg fun k _ ↦ mul_nonneg
      (Real.rpow_nonneg (hB_pos k).le _) (Real.rpow_nonneg measureReal_nonneg _)) hp0.ne'] at h1
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)) h1
    rw [hνm_B k, hint_B k, abs_of_nonneg measureReal_nonneg]
  have hcont : Tendsto (fun ε : ℝ ↦ (M + ε) ^ pr) (𝓝[>] 0) (𝓝 (M ^ pr)) := by
    conv_rhs => rw [← add_zero M]
    exact ((Real.continuous_rpow_const (q := pr) hp0.le).tendsto (M + 0)).comp
      (tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds))
  exact ge_of_tendsto hcont (eventually_nhdsWithin_iff.mpr (Eventually.of_forall h_eps_pow))

private lemma boundedWeakLimits_eLpNorm_finite_le {S : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {ν : Measure S} (hν : IsPositiveRadonMeasure ν) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤)
    {f : ℕ → S → ℝ} (hf : ∀ n, MemLpNonneg ν p (f n)) {μ_star : FiniteMeasure S}
    (htend : Tendsto (fun n ↦ densityFiniteMeasure ν (f n) (hf n).integrable (hf n).ae_nonneg)
      atTop (𝓝 μ_star))
    {K : ℕ → Set S} (hK_mono : Monotone K) (hK_comp : ∀ m, IsCompact (K m))
    {S_star : Set S} (hK_union : (⋃ m, K m) = S_star)
    (hS_meas : MeasurableSet S_star) (hSigma : SigmaFinite (ν.restrict S_star))
    (hac : (μ_star : Measure S) ≪ ν.restrict S_star)
    {M : ℝ} (hM0 : 0 ≤ M) (hlim : Filter.liminf (fun n ↦ eLpNorm (f n) p ν) atTop ≤
      ENNReal.ofReal M) :
    eLpNorm (fun x ↦ ((μ_star : Measure S).rnDeriv (ν.restrict S_star) x).toReal) p
      (ν.restrict S_star) ≤ ENNReal.ofReal M := by
  let _ : IsFiniteMeasureOnCompacts ν := hν.isFiniteMeasureOnCompacts
  let _ : ν.OuterRegular := hν.outerRegular
  let _ : SigmaFinite (ν.restrict S_star) := hSigma
  let ν_star := ν.restrict S_star
  let g₀ : S → ℝ := fun x ↦ ((μ_star : Measure S).rnDeriv ν_star x).toReal
  let pr : ℝ := p.toReal
  have hpr : 1 < pr := by
    dsimp [pr]; rw [← ENNReal.toReal_one]; exact ENNReal.toReal_strict_mono hp_top hp
  have hp0 : 0 < pr := zero_lt_one.trans hpr
  have hp_eq : ENNReal.ofReal pr = p := ENNReal.ofReal_toReal hp_top
  have hKm_le : ∀ m : ℕ, eLpNorm g₀ p (ν.restrict (K m)) ≤ ENNReal.ofReal M := fun m ↦ by
    let ν_m := ν.restrict (K m)
    have : IsFiniteMeasure ν_m :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (hK_comp m).measure_lt_top⟩
    have hg₀_int_m : Integrable g₀ ν_m :=
      (integrableOn_univ.mp
        (Measure.integrableOn_toReal_rnDeriv (measure_ne_top _ _))).mono_measure
        (Measure.restrict_mono (hK_union ▸ subset_iUnion K m) le_rfl)
    obtain ⟨hm_lp, hm_le⟩ := eLpNorm_rpow_le_of_partition_sum_le ν_m hpr (Real.rpow_nonneg hM0 pr)
      hg₀_int_m fun _ _ hA ↦ boundedWeakLimits_partition_sum_le hp hp_top hf htend hK_comp
        hK_union hac hM0 hlim m hA
    rw [← hp_eq, ← ENNReal.ofReal_toReal hm_lp.eLpNorm_lt_top.ne]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _) hm_le
      (by positivity : 0 ≤ 1 / pr)
    rwa [one_div, Real.rpow_rpow_inv ENNReal.toReal_nonneg hp0.ne',
      Real.rpow_rpow_inv hM0 hp0.ne'] at hpow
  have hlint_star : ∫⁻ x, ‖g₀ x‖ₑ ^ pr ∂ν_star ≤ (ENNReal.ofReal M) ^ pr := by
    have hmono : Monotone (fun m x ↦ (K m).indicator (fun y ↦ ‖g₀ y‖ₑ ^ pr) x) :=
      fun _ _ hab x ↦ Set.indicator_le_indicator_of_subset (hK_mono hab) (fun _ ↦ zero_le) x
    have hsup : S_star.indicator (fun y ↦ ‖g₀ y‖ₑ ^ pr) =
        fun x ↦ ⨆ m : ℕ, (K m).indicator (fun y ↦ ‖g₀ y‖ₑ ^ pr) x := by
      ext x; refine le_antisymm ?_ (iSup_le fun m ↦ Set.indicator_le_indicator_of_subset
        (hK_union ▸ subset_iUnion K m) (fun _ ↦ zero_le) x)
      by_cases hx : x ∈ S_star
      · obtain ⟨m₀, hm₀⟩ := mem_iUnion.mp (hK_union ▸ hx)
        rw [indicator_of_mem hx]; exact le_iSup_of_le m₀ (by rw [indicator_of_mem hm₀])
      · rw [indicator_of_notMem hx]; exact zero_le
    have hmeas_g : Measurable (fun y ↦ ‖g₀ y‖ₑ ^ pr) :=
      ((continuous_eNorm.measurable.comp
        (Measure.measurable_rnDeriv _ _).ennreal_toReal)).pow_const pr
    calc ∫⁻ x, ‖g₀ x‖ₑ ^ pr ∂ν_star
      _ = ∫⁻ x, S_star.indicator (fun y ↦ ‖g₀ y‖ₑ ^ pr) x ∂ν :=
          (lintegral_indicator hS_meas _).symm
      _ = ⨆ m : ℕ, ∫⁻ x, (K m).indicator (fun y ↦ ‖g₀ y‖ₑ ^ pr) x ∂ν := by
          rw [hsup]
          exact lintegral_iSup (fun m ↦ hmeas_g.indicator (hK_comp m).measurableSet) hmono
      _ = ⨆ m : ℕ, ∫⁻ x, ‖g₀ x‖ₑ ^ pr ∂(ν.restrict (K m)) := by
          congr 1; ext m; exact lintegral_indicator (hK_comp m).measurableSet _
      _ ≤ (ENNReal.ofReal M) ^ pr := iSup_le fun m ↦ by
          have h1 := ENNReal.rpow_le_rpow (hKm_le m) hp0.le
          rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans hp).ne' hp_top
            (Measure.measurable_rnDeriv _ _).ennreal_toReal.aestronglyMeasurable.restrict,
            ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at h1
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans hp).ne' hp_top
    (Measure.measurable_rnDeriv _ _).ennreal_toReal.aestronglyMeasurable]
  have h1 := ENNReal.rpow_le_rpow hlint_star (by positivity : 0 ≤ 1 / pr)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at h1

/-- Part (ii) of Theorem 3.2 (`Lem:BoundedWeakLimits`) on a specified `σ`-compact concentration
set `S_*`. -/
theorem boundedWeakLimits_lp_density_on {S : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {ν : Measure S} (hν : IsPositiveRadonMeasure ν) {p : ℝ≥0∞} (hp : 1 < p)
    {f : ℕ → S → ℝ} (hf : ∀ n, MemLpNonneg ν p (f n)) {μ_star : FiniteMeasure S}
    (htend : Tendsto (fun n ↦ densityFiniteMeasure ν (f n) (hf n).integrable (hf n).ae_nonneg)
      atTop (𝓝 μ_star))
    (hlim : Filter.liminf (fun n ↦ eLpNorm (f n) p ν) atTop < ∞)
    {S_star : Set S} (hS_sigma : IsSigmaCompact S_star)
    (hμ_conc : (μ_star : Measure S) S_starᶜ = 0)
    (hf_conc : ∀ n, ((densityFiniteMeasure ν (f n) (hf n).integrable (hf n).ae_nonneg :
      FiniteMeasure S) : Measure S) S_starᶜ = 0) :
    (μ_star : Measure S) ≪ ν.restrict S_star ∧ (μ_star : Measure S) ≪ ν ∧
      MemLpNonnegBall (ν.restrict S_star) p
        (Filter.liminf (fun n ↦ eLpNorm (f n) p ν) atTop).toReal
        (fun x ↦ ((μ_star : Measure S).rnDeriv (ν.restrict S_star) x).toReal) ∧
      ∃ hg : MemLpNonnegBall ν p
        (Filter.liminf (fun n ↦ eLpNorm (f n) p ν) atTop).toReal
        (S_star.indicator (fun x ↦ ((μ_star : Measure S).rnDeriv (ν.restrict S_star) x).toReal)),
        μ_star = densityFiniteMeasure ν
          (S_star.indicator (fun x ↦ ((μ_star : Measure S).rnDeriv (ν.restrict S_star) x).toReal))
          hg.1.integrable hg.1.ae_nonneg := by
  obtain ⟨K₀, hK₀_comp, hK₀_union⟩ := hS_sigma
  let K : ℕ → Set S := Set.accumulate K₀
  have hK_mono : Monotone K := Set.monotone_accumulate
  have hK_comp : ∀ m, IsCompact (K m) := isCompact_accumulate hK₀_comp
  have hK_union : (⋃ m, K m) = S_star := Set.iUnion_accumulate.trans hK₀_union
  have hS_meas : MeasurableSet S_star :=
    hK_union ▸ MeasurableSet.iUnion fun m ↦ (hK_comp m).measurableSet
  have hSigma : SigmaFinite (ν.restrict S_star) :=
    sigmaFinite_restrict_of_isSigmaCompact hν ⟨K, hK_comp, hK_union⟩
  obtain ⟨hbound, hac_star, hac⟩ := measure_le_liminf_eLpNorm_mul_rpow hν hp hf htend hlim
    hK_mono hK_comp hK_union hμ_conc hf_conc
  let M_inf := Filter.liminf (fun n ↦ eLpNorm (f n) p ν) atTop
  let M : ℝ := M_inf.toReal
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have hM_eq : ENNReal.ofReal M = M_inf := ENNReal.ofReal_toReal hlim.ne
  let ν_star := ν.restrict S_star
  let f_star := (μ_star : Measure S).rnDeriv ν_star
  let g₀ : S → ℝ := fun x ↦ (f_star x).toReal
  let g : S → ℝ := S_star.indicator g₀
  have hg₀_lp : eLpNorm g₀ p ν_star ≤ ENNReal.ofReal M := by
    rcases eq_or_ne p ⊤ with rfl | hp_top
    · exact boundedWeakLimits_eLpNorm_top_le hν hK_comp hK_union hS_meas hSigma hac_star hM0
        fun m E ↦ by simpa [M_inf, hM_eq] using hbound m E
    · exact boundedWeakLimits_eLpNorm_finite_le hν hp hp_top hf htend hK_mono hK_comp
        hK_union hS_meas hSigma hac_star hM0 hM_eq.symm.le
  have hg₀_int : Integrable g₀ ν_star :=
    integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top _ _))
  have hg₀_lt_top : eLpNorm g₀ p ν_star < ⊤ := hg₀_lp.trans_lt ENNReal.ofReal_lt_top
  have hg₀_ball : MemLpNonnegBall ν_star p M g₀ :=
    ⟨⟨hg₀_int, memLp_iff.mpr hg₀_lt_top, Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg⟩,
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hg₀_lp).trans_eq (ENNReal.toReal_ofReal hM0)⟩
  have hg_eLp : eLpNorm g p ν = eLpNorm g₀ p ν_star :=
    eLpNorm_indicator_eq_eLpNorm_restrict hS_meas.nullMeasurableSet
  have hg_ball : MemLpNonnegBall ν p M g :=
    ⟨⟨(integrable_indicator_iff hS_meas).mpr hg₀_int,
      memLp_iff.mpr (hg_eLp ▸ hg₀_lt_top),
      Eventually.of_forall (indicator_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)⟩,
      hg_eLp ▸ hg₀_ball.2⟩
  have hdens : μ_star = densityFiniteMeasure ν g hg_ball.1.integrable hg_ball.1.ae_nonneg := by
    ext s _
    change (μ_star : Measure S) s = (ν.withDensity (fun x ↦ ENNReal.ofReal (g x))) s
    have hwd1 : (fun x ↦ ENNReal.ofReal (g x)) =
        S_star.indicator (fun x ↦ ENNReal.ofReal (g₀ x)) := by
      ext x; by_cases hx : x ∈ S_star <;> simp [g, hx]
    have hwd2 : ν_star.withDensity (fun x ↦ ENNReal.ofReal (g₀ x)) = ν_star.withDensity f_star :=
      withDensity_congr_ae ((Measure.rnDeriv_ne_top _ _).mono fun x hx ↦ ENNReal.ofReal_toReal hx)
    rw [hwd1, withDensity_indicator hS_meas, hwd2,
      Measure.withDensity_rnDeriv_eq (μ_star : Measure S) ν_star hac_star]
  exact ⟨hac_star, hac, hg₀_ball, ⟨hg_ball, hdens⟩⟩

/-- Theorem 3.2 (`Lem:BoundedWeakLimits`): for a weakly convergent sequence of `L^p_+`-density
measures `μ_n = f_n dν` (`1 < p ≤ ∞`) with `liminf_n ‖f_n‖_{L^p(ν)} < ∞`, there exists a
`σ`-compact set `S_*` on which all `μ_n` and `μ_*` concentrate with `σ`-finite
`ν_* = ν.restrict S_*`, `μ_* ≪ ν_* ≪ ν`, and `μ_* = g dν` for `g = f_* 1_{S_*} ∈ L^p_+(ν)`
with `‖g‖_{L^p(ν)} ≤ M`. -/
theorem boundedWeakLimits_lp_density {S : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {ν : Measure S} (hν : IsPositiveRadonMeasure ν) {p : ℝ≥0∞} (hp : 1 < p)
    {f : ℕ → S → ℝ} (hf : ∀ n, MemLpNonneg ν p (f n)) {μ_star : FiniteMeasure S}
    (htend : Tendsto (fun n ↦ densityFiniteMeasure ν (f n) (hf n).integrable (hf n).ae_nonneg)
      atTop (𝓝 μ_star))
    (hlim : Filter.liminf (fun n ↦ eLpNorm (f n) p ν) atTop < ∞) :
    ∃ S_star : Set S, IsSigmaCompact S_star ∧ MeasurableSet S_star ∧
      (μ_star : Measure S) S_starᶜ = 0 ∧
      (∀ n, ((densityFiniteMeasure ν (f n) (hf n).integrable (hf n).ae_nonneg :
        FiniteMeasure S) : Measure S) S_starᶜ = 0) ∧
      SigmaFinite (ν.restrict S_star) ∧
      (μ_star : Measure S) ≪ ν.restrict S_star ∧ (μ_star : Measure S) ≪ ν ∧
      MemLpNonnegBall (ν.restrict S_star) p
        (Filter.liminf (fun n ↦ eLpNorm (f n) p ν) atTop).toReal
        (fun x ↦ ((μ_star : Measure S).rnDeriv (ν.restrict S_star) x).toReal) ∧
      ∃ hg : MemLpNonnegBall ν p
        (Filter.liminf (fun n ↦ eLpNorm (f n) p ν) atTop).toReal
        (S_star.indicator (fun x ↦ ((μ_star : Measure S).rnDeriv (ν.restrict S_star) x).toReal)),
        μ_star = densityFiniteMeasure ν
          (S_star.indicator (fun x ↦ ((μ_star : Measure S).rnDeriv (ν.restrict S_star) x).toReal))
          hg.1.integrable hg.1.ae_nonneg := by
  obtain ⟨S_star, hS_sigma, hS_meas, hμ_conc, hf_conc, hSigma⟩ :=
    boundedWeakLimits_sigmaCompact hν hf htend
  obtain ⟨hac_star, hac, hg₀, hg, hdens⟩ :=
    boundedWeakLimits_lp_density_on hν hp hf htend hlim hS_sigma hμ_conc hf_conc
  exact ⟨S_star, hS_sigma, hS_meas, hμ_conc, hf_conc, hSigma, hac_star, hac, hg₀, ⟨hg, hdens⟩⟩

/-- Uniform-ball version of Theorem 3.2 (`Lem:BoundedWeakLimits`): a weak limit of measures with
densities in `L^p_{+,M}(ν)` (`1 < p ≤ ∞`) has a density in `L^p_{+,M}(ν)`. -/
theorem boundedWeakLimits_lp_density_of_ball {S : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {ν : Measure S} (hν : IsPositiveRadonMeasure ν) {p : ℝ≥0∞} (hp : 1 < p) {M : ℝ}
    {f : ℕ → S → ℝ} (hf : ∀ n, MemLpNonnegBall ν p M (f n)) {μ_star : FiniteMeasure S}
    (htend : Tendsto (fun n ↦ densityFiniteMeasure ν (f n)
      (hf n).1.integrable (hf n).1.ae_nonneg) atTop (𝓝 μ_star)) :
    (μ_star : Measure S) ≪ ν ∧
      ∃ g : S → ℝ, ∃ hg : MemLpNonnegBall ν p M g,
        μ_star = densityFiniteMeasure ν g hg.1.integrable hg.1.ae_nonneg := by
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg.trans (hf 0).2
  have hlim_le : Filter.liminf (fun n ↦ eLpNorm (f n) p ν) atTop ≤ ENNReal.ofReal M :=
    Filter.liminf_le_of_frequently_le' (Eventually.of_forall fun n ↦
      (memLpNonnegBall_iff_eLpNorm_le.mp (hf n)).2.2).frequently
  obtain ⟨S_star, _, _, _, _, _, _, hac, _, ⟨hg, hdens⟩⟩ :=
    boundedWeakLimits_lp_density hν hp (fun n ↦ (hf n).1) htend
      (hlim_le.trans_lt ENNReal.ofReal_lt_top)
  have hM_le := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlim_le).trans_eq
    (ENNReal.toReal_ofReal hM0)
  exact ⟨hac, _, ⟨hg.1, hg.2.trans hM_le⟩, hdens⟩

/-- Fortet–Mourier norm convergence version of Theorem 3.2 (`Lem:BoundedWeakLimits`). -/
theorem boundedWeakLimits_lp_density_fm {S : Type*}
    [MetricSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {ν : Measure S} (hν : IsPositiveRadonMeasure ν) {p : ℝ≥0∞} (hp : 1 < p)
    {f : ℕ → S → ℝ} (hf : ∀ n, MemLpNonneg ν p (f n)) {μ_star : FiniteMeasure S}
    (htend : Tendsto (fun n ↦ FortetMourierMeasure.ofFiniteMeasure
      (densityFiniteMeasure ν (f n) (hf n).integrable (hf n).ae_nonneg))
      atTop (𝓝 (FortetMourierMeasure.ofFiniteMeasure μ_star)))
    (hlim : Filter.liminf (fun n ↦ eLpNorm (f n) p ν) atTop < ∞) :
    ∃ S_star : Set S, IsSigmaCompact S_star ∧ MeasurableSet S_star ∧
      (μ_star : Measure S) S_starᶜ = 0 ∧
      (∀ n, ((densityFiniteMeasure ν (f n) (hf n).integrable (hf n).ae_nonneg :
        FiniteMeasure S) : Measure S) S_starᶜ = 0) ∧
      SigmaFinite (ν.restrict S_star) ∧
      (μ_star : Measure S) ≪ ν.restrict S_star ∧ (μ_star : Measure S) ≪ ν ∧
      MemLpNonnegBall (ν.restrict S_star) p
        (Filter.liminf (fun n ↦ eLpNorm (f n) p ν) atTop).toReal
        (fun x ↦ ((μ_star : Measure S).rnDeriv (ν.restrict S_star) x).toReal) ∧
      ∃ hg : MemLpNonnegBall ν p
        (Filter.liminf (fun n ↦ eLpNorm (f n) p ν) atTop).toReal
        (S_star.indicator (fun x ↦ ((μ_star : Measure S).rnDeriv (ν.restrict S_star) x).toReal)),
        μ_star = densityFiniteMeasure ν
          (S_star.indicator (fun x ↦ ((μ_star : Measure S).rnDeriv (ν.restrict S_star) x).toReal))
          hg.1.integrable hg.1.ae_nonneg :=
  boundedWeakLimits_lp_density hν hp hf
    (tendsto_finiteMeasure_iff_tendsto_ofFiniteMeasure.mpr htend) hlim

/-! ### Closedness and completeness of $L^p_{+,M}(\nu)$ (Corollary 3.3) -/

/-- The subset of `FiniteMeasure S` consisting of density measures `f dν` with
`f ∈ L^p_{+,M}(ν)`. -/
@[expose] def lpNonnegBallMeasures {S : Type*} [MeasurableSpace S] (ν : Measure S)
    (p : ℝ≥0∞) (M : ℝ) : Set (FiniteMeasure S) :=
  {μ : FiniteMeasure S | ∃ f : S → ℝ, ∃ hf : MemLpNonnegBall ν p M f,
    μ = densityFiniteMeasure ν f hf.1.integrable hf.1.ae_nonneg}

theorem lpNonnegBallMeasures_def {S : Type*} [MeasurableSpace S] (ν : Measure S)
    (p : ℝ≥0∞) (M : ℝ) :
    lpNonnegBallMeasures ν p M =
      {μ : FiniteMeasure S | ∃ f : S → ℝ, ∃ hf : MemLpNonnegBall ν p M f,
        μ = densityFiniteMeasure ν f hf.1.integrable hf.1.ae_nonneg} := rfl

@[simp, grind =]
theorem mem_lpNonnegBallMeasures_iff {S : Type*} [MeasurableSpace S] {ν : Measure S}
    {p : ℝ≥0∞} {M : ℝ} {μ : FiniteMeasure S} :
    μ ∈ lpNonnegBallMeasures ν p M ↔
      ∃ f : S → ℝ, ∃ hf : MemLpNonnegBall ν p M f,
        μ = densityFiniteMeasure ν f hf.1.integrable hf.1.ae_nonneg := Iff.rfl

/-- Corollary 3.3 (`clry:Lp-part closed in weak measure topo`), weak-topology part:
for a positive Radon measure `ν` on a Polish space `S`, `1 < p ≤ ∞`, and `M : ℝ`,
`L^p_{+,M}(ν)` is closed in `FiniteMeasure S` with the weak topology. -/
theorem isClosed_densityFiniteMeasure_memLpNonnegBall {S : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {ν : Measure S} (hν : IsPositiveRadonMeasure ν) {p : ℝ≥0∞} (hp : 1 < p) (M : ℝ) :
    IsClosed (lpNonnegBallMeasures ν p M) := by
  let _ : MetricSpace (FiniteMeasure S) :=
    TopologicalSpace.completelyMetrizableMetric (FiniteMeasure S)
  refine IsSeqClosed.isClosed fun u μ hu htend ↦ ?_
  choose f hf hμ_eq using hu
  have htend' : Tendsto (fun n ↦ densityFiniteMeasure ν (f n)
      (hf n).1.integrable (hf n).1.ae_nonneg) atTop (𝓝 μ) := htend.congr fun n ↦ hμ_eq n
  obtain ⟨_, g, hg, hdens⟩ := boundedWeakLimits_lp_density_of_ball hν hp hf htend'
  exact ⟨g, hg, hdens⟩

/-- Corollary 3.3 (`clry:Lp-part closed in weak measure topo`), Fortet–Mourier closedness:
`L^p_{+,M}(ν)` embeds as a closed subset of `FortetMourierMeasure S`. -/
theorem isClosed_ofFiniteMeasure_memLpNonnegBall {S : Type*}
    [MetricSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {ν : Measure S} (hν : IsPositiveRadonMeasure ν) {p : ℝ≥0∞} (hp : 1 < p) (M : ℝ) :
    IsClosed (FortetMourierMeasure.ofFiniteMeasure '' lpNonnegBallMeasures ν p M) :=
  isClosed_ofFiniteMeasure_image (isClosed_densityFiniteMeasure_memLpNonnegBall hν hp M)

/-- Corollary 3.3 (`clry:Lp-part closed in weak measure topo`), closedness inside the positive
cone `{μ : FortetMourierMeasure S | 0 ≤ μ}`. -/
theorem isClosed_subtype_ofFiniteMeasure_memLpNonnegBall {S : Type*}
    [MetricSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {ν : Measure S} (hν : IsPositiveRadonMeasure ν) {p : ℝ≥0∞} (hp : 1 < p) (M : ℝ) :
    IsClosed {μ : {μ : FortetMourierMeasure S | 0 ≤ μ} |
      (μ : FortetMourierMeasure S) ∈
        FortetMourierMeasure.ofFiniteMeasure '' lpNonnegBallMeasures ν p M} :=
  (isClosed_ofFiniteMeasure_memLpNonnegBall hν hp M).preimage continuous_subtype_val

/-- Corollary 3.3 (`clry:Lp-part closed in weak measure topo`), completeness part: on a complete
separable metric Borel space, `L^p_{+,M}(ν)` is complete in `FortetMourierMeasure S`. -/
theorem isComplete_ofFiniteMeasure_memLpNonnegBall {S : Type*}
    [MetricSpace S] [CompleteSpace S] [SeparableSpace S] [MeasurableSpace S] [BorelSpace S]
    {ν : Measure S} (hν : IsPositiveRadonMeasure ν) {p : ℝ≥0∞} (hp : 1 < p) (M : ℝ) :
    IsComplete (FortetMourierMeasure.ofFiniteMeasure '' lpNonnegBallMeasures ν p M) := by
  intro F hF hFQ
  obtain ⟨μ, -, hμ⟩ := isComplete_nonneg_fortetMourierMeasure F hF
    (hFQ.trans (principal_mono.mpr (image_subset_iff.mpr fun ρ _ ↦
      FortetMourierMeasure.ofFiniteMeasure_nonneg ρ)))
  exact ⟨μ, isClosed_iff_clusterPt.mp (isClosed_ofFiniteMeasure_memLpNonnegBall hν hp M) μ
    (hF.1.mono (le_inf hμ hFQ)), hμ⟩

end Papers.arxiv_2501_18026
