module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Emilio Allem, Konstantin Avrachenkov,
   Carlos Hoppen, Hariprasad Manjunath, Lucas Siviero Sibemberg, "Multi-Community Spectral
   Clustering for Geometric Graphs", arXiv:2508.00893 (v1), https://arxiv.org/abs/2508.00893.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2508_00893.ExpectedMoments
public import Papers.arxiv_2508_00893.LimitingMoments

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Papers.arxiv_2508_00893.Combinatorics
import TauCeti.MeasureTheory.Measure.Portmanteau
import TauCeti.Probability.Moments.WeakConvergence

/-!
# Limiting Spectral Density and Interval Multiplicity for SGBM

Formalization of Section 2 and
Section 3 infinite-product concentration of *Multi-Community Spectral Clustering for Geometric
Graphs* (`arXiv:2508.00893v1`), proved under standard Lean axioms.

## Source correspondence

- `main.tex:396-408`: `limitingSpectralMeasure`,
  `limitingDensity_simultaneous`, `limitingDensity` (proved without pointwise Fourier inversion at
  `0`; see `errata_limitingDensity_no_fourier_inversion_at_zero`).
- `main.tex:411-418, 759-776`:
  `spectralMeasureN_Ioo_eq_card_eigenvalues` and `intervalMultiplicity`.

## Formalization Notes

- `main.tex:398, 424, 564`: Theorems 2.1 and 2.2 do not require pointwise Fourier inversion of
  `F_in` and `F_out` at `0` (`errata_limitingDensity_no_fourier_inversion_at_zero`).
-/

public section

namespace Papers.arxiv_2508_00893

open Filter MeasureTheory ProbabilityTheory Matrix UnitAddTorus
open scoped ENNReal NNReal Topology BoundedContinuousFunction

private noncomputable def limitingAtom1 {d : ℕ} (k : ℕ)
    (F_in F_out : UnitAddTorus (Fin d) → ℝ) (z : Fin d → ℤ) : ℝ :=
  (realFourierCoeff F_in z + ((k - 1 : ℕ) : ℝ) * realFourierCoeff F_out z) / (k : ℝ)

private noncomputable def limitingAtom2 {d : ℕ} (k : ℕ)
    (F_in F_out : UnitAddTorus (Fin d) → ℝ) (z : Fin d → ℤ) : ℝ :=
  (realFourierCoeff F_in z - realFourierCoeff F_out z) / (k : ℝ)

/-! ### 1. Infinite Product Space, Tilted Weak Convergence, and Theorem 2.1 -/

section InfiniteProductAndLimitingDensity

/-- Countable product probability measure on `(∀ N, (T^d)^{k(N+1)} × EdgeConfig (k(N+1)))`. -/
noncomputable def sgbmInfMeasure {d k : ℕ} {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (σ : ∀ N : ℕ, Fin (k * (N + 1)) → Fin k) :
    Measure (∀ N : ℕ, (Fin (k * (N + 1)) → UnitAddTorus (Fin d)) × EdgeConfig (k * (N + 1))) :=
  Measure.infinitePi fun N ↦ sgbmJointMeasure (σ N) hm_in hm_out h_in h_out

theorem sgbmInfMeasure_def {d k : ℕ} {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (σ : ∀ N : ℕ, Fin (k * (N + 1)) → Fin k) :
    sgbmInfMeasure hm_in hm_out h_in h_out σ =
      Measure.infinitePi fun N ↦ sgbmJointMeasure (σ N) hm_in hm_out h_in h_out := by rfl

noncomputable instance instIsProbabilityMeasure_sgbmInfMeasure {d k : ℕ}
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (σ : ∀ N : ℕ, Fin (k * (N + 1)) → Fin k) :
    IsProbabilityMeasure (sgbmInfMeasure hm_in hm_out h_in h_out σ) := by
  rw [sgbmInfMeasure_def]
  infer_instance

private lemma summable_four_mul_exp_neg_succ {c : ℝ} (hc : 0 < c) :
    Summable (fun N : ℕ ↦ 4 * Real.exp (-((N + 1 : ℕ) : ℝ) * c)) := by
  refine ((summable_geometric_of_lt_one (Real.exp_nonneg _)
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))).mul_left 4).of_nonneg_of_le
      (fun _ ↦ by positivity) fun N ↦ ?_
  rw [mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 4), ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by push_cast; nlinarith)

/-- On the infinite product SGBM space, empirical spectral moments `μ_n(P_m)` converge almost
surely to `μ(P_m)` simultaneously for all `m ≥ 3`. -/
theorem ae_tendsto_spectralMoment_infinitePi {d k : ℕ} (hk : 2 ≤ k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (heven_in : ∀ x, F_in (-x) = F_in x) (heven_out : ∀ x, F_out (-x) = F_out x)
    (σ : ∀ N : ℕ, Fin (k * (N + 1)) → Fin k) (hσ : ∀ N, IsBalancedAssignment (σ N)) :
    let _ : NeZero k := ⟨by omega⟩
    ∀ᵐ Ω ∂sgbmInfMeasure hm_in hm_out h_in h_out σ, ∀ m : ℕ, 3 ≤ m →
      Tendsto (fun N : ℕ ↦ spectralMoment (Ω N).2 m) atTop
        (nhds (∫ t, t ^ m ∂limitingSpectralMeasure k F_in F_out)) := by
  have : NeZero k := ⟨by omega⟩
  rw [ae_all_iff]
  intro m
  by_cases hm : 3 ≤ m
  · have h_exp := expectedSpectralMoment_tendsto hk hm hm_in hm_out h_in h_out heven_in heven_out
      σ hσ
    have h_ae_diff : ∀ᵐ Ω ∂sgbmInfMeasure hm_in hm_out h_in h_out σ,
        ∀ r : ℕ, ∀ᶠ N in atTop,
          |spectralMoment (Ω N).2 m -
            ∫ q, spectralMoment q.2 m ∂sgbmJointMeasure (σ N) hm_in hm_out h_in h_out| <
          1 / ((r + 1 : ℕ) : ℝ) := by
      rw [ae_all_iff]
      intro r
      set s : ℝ := 1 / ((r + 1 : ℕ) : ℝ)
      have hs : 0 < s := by positivity
      let E : ℕ → Set (∀ N : ℕ, (Fin (k * (N + 1)) → UnitAddTorus (Fin d)) ×
          EdgeConfig (k * (N + 1))) :=
        fun N ↦ {Ω | s ≤ |spectralMoment (Ω N).2 m -
          ∫ q, spectralMoment q.2 m ∂sgbmJointMeasure (σ N) hm_in hm_out h_in h_out|}
      have hsum : Summable (fun N ↦ (sgbmInfMeasure hm_in hm_out h_in h_out σ).real (E N)) := by
        have hbd := summable_four_mul_exp_neg_succ (by positivity : 0 < s ^ 2 / (4 * (m : ℝ) ^ 2))
        refine hbd.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) fun N ↦ ?_
        let S := {p : (Fin (k * (N + 1)) → UnitAddTorus (Fin d)) × EdgeConfig (k * (N + 1)) |
          s ≤ |spectralMoment p.2 m -
            ∫ q, spectralMoment q.2 m ∂sgbmJointMeasure (σ N) hm_in hm_out h_in h_out|}
        have hmS : MeasurableSet S := measurableSet_le measurable_const
          (continuous_abs.measurable.comp
            (((measurable_spectralMoment m).comp measurable_snd).sub_const _))
        have hmp := measurePreserving_eval_infinitePi
          (fun j ↦ sgbmJointMeasure (σ j) hm_in hm_out h_in h_out) N
        rw [MeasureTheory.measureReal_def, sgbmInfMeasure_def,
          show (E N) = Function.eval N ⁻¹' S from rfl,
          hmp.measure_preimage hmS.nullMeasurableSet, ← MeasureTheory.measureReal_def]
        refine (sgbmJointMeasure_abs_spectralMoment_sub_integral_ge_le_exp (by omega) (σ N)
          hm_in hm_out h_in h_out hs.le).trans ?_
        gcongr
        have hkN : ((N + 1 : ℕ) : ℝ) ≤ ((k * (N + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_mul_of_pos_left (N + 1) (by omega)
        rw [show -((k * (N + 1) : ℕ) : ℝ) * s ^ 2 / (4 * (m : ℝ) ^ 2) =
            -((k * (N + 1) : ℕ) : ℝ) * (s ^ 2 / (4 * (m : ℝ) ^ 2)) by ring]
        exact mul_le_mul_of_nonneg_right (neg_le_neg hkN) (by positivity)
      have hlimsup := ProbabilityTheory.measure_limsup_eq_zero_of_summable_measureReal hsum
      rw [ae_iff]
      refine measure_mono_null (fun Ω hΩ ↦ ?_) hlimsup
      simp only [Set.mem_ofPred_eq, Filter.not_eventually, not_lt] at hΩ
      simp only [Filter.limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter, Set.iSup_eq_iUnion,
        Set.mem_iInter, Set.mem_iUnion, exists_prop]
      exact fun K ↦ Filter.frequently_atTop.mp hΩ K
    filter_upwards [h_ae_diff] with Ω hΩ _
    have hdiff0 : Tendsto (fun N : ℕ ↦ spectralMoment (Ω N).2 m -
        ∫ q, spectralMoment q.2 m ∂sgbmJointMeasure (σ N) hm_in hm_out h_in h_out)
        atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨r, hr⟩ := exists_nat_one_div_lt hε
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hΩ r)
      exact ⟨N₀, fun N hN ↦ by
        simpa [Real.dist_eq] using (hN₀ N hN).trans (by push_cast; exact hr)⟩
    simpa [sub_add_cancel, zero_add] using hdiff0.add h_exp
  · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hm

/-- Every normalized empirical spectral measure `μ_n` of a simple graph adjacency matrix is
supported on `[-1, 1]`. -/
theorem spectralMeasureN_compl_Icc_eq_zero {n : ℕ} [NeZero n] (ω : EdgeConfig n) :
    spectralMeasureN (adjMatrixOfEdges ω) (isHermitian_adjMatrixOfEdges ω)
      (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
  let A := adjMatrixOfEdges ω
  let hA := isHermitian_adjMatrixOfEdges ω
  let hB := isHermitian_inv_nat_smul hA
  have hsum_sq : ∑ i : Fin n, hB.eigenvalues i ^ 2 ≤ 1 := by
    have hint := integral_pow_spectralMeasureN A hA 2
    rw [spectralMeasureN_def, integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul,
      Matrix.integral_spectralMeasure, Fintype.card_fin, smul_eq_mul] at hint
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hlhs : (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, hB.eigenvalues i ^ 2) =
        ∑ i : Fin n, hB.eigenvalues i ^ 2 := by field_simp [hn0]
    rw [hlhs, (spectralMoment_apply ω 2).symm] at hint
    exact hint ▸ (abs_le.mp (abs_spectralMoment_le_one (by decide) ω)).2
  rw [spectralMeasureN_apply A hA measurableSet_Icc.compl]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hsq : hB.eigenvalues i ^ 2 ≤ 1 :=
    (Finset.single_le_sum (f := fun j ↦ hB.eigenvalues j ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i)).trans hsum_sq
  have hmem : hB.eigenvalues i ∈ Set.Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem)]

private lemma exists_pos_abs_ge_of_notMem_closure {B : Set ℝ} (hB0 : (0 : ℝ) ∉ closure B) :
    ∃ ξ > 0, ∀ t ∈ B, ξ ≤ |t| := by
  obtain ⟨ξ, hξ, hball⟩ := Metric.mem_nhds_iff.mp (isClosed_closure.isOpen_compl.mem_nhds hB0)
  exact ⟨ξ, hξ, fun t ht ↦ by
    by_contra! hlt
    exact hball (by simpa [Real.dist_eq] using hlt) (subset_closure ht)⟩

private lemma integrable_pow_of_supp_Icc {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (m : ℕ) :
    Integrable (fun t : ℝ ↦ t ^ m) μ := by
  refine (integrable_const (1 : ℝ)).mono' (continuous_pow m).measurable.aestronglyMeasurable ?_
  filter_upwards [ae_iff.mpr hsupp] with t ht
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_one₀ (abs_nonneg t) (abs_le.mpr ht)

private lemma tendsto_measure_of_tendsto_integral_pow_ge_four
    {μs : ℕ → Measure ℝ} {μ : Measure ℝ}
    (hfin : ∀ n, IsFiniteMeasure (μs n))
    (hsupp_s : ∀ n, μs n (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (hint4 : Integrable (fun t : ℝ ↦ t ^ 4) μ)
    (hmom : ∀ m : ℕ, 4 ≤ m → Tendsto (fun n ↦ ∫ t, t ^ m ∂μs n) atTop (nhds (∫ t, t ^ m ∂μ)))
    {B : Set ℝ} (hBm : MeasurableSet B) (hB0 : (0 : ℝ) ∉ closure B) (hBfr : μ (frontier B) = 0) :
    Tendsto (fun n ↦ μs n B) atTop (nhds (μ B)) ∧ μ B ≠ ⊤ := by
  obtain ⟨ξ, hξ, hB_abs⟩ := exists_pos_abs_ge_of_notMem_closure hB0
  let w : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ 4)
  have hw_meas : Measurable w := (continuous_pow 4).measurable.ennreal_ofReal
  have hw_lt : ∀ t : ℝ, w t < ⊤ := fun _ ↦ ENNReal.ofReal_lt_top
  have hw_toReal : ∀ t : ℝ, (w t).toReal = t ^ 4 := fun t ↦ ENNReal.toReal_ofReal (by positivity)
  let νs : ℕ → Measure ℝ := fun n ↦ (μs n).withDensity w
  let ν : Measure ℝ := μ.withDensity w
  have hfin_νs : ∀ n, IsFiniteMeasure (νs n) :=
    fun n ↦ isFiniteMeasure_withDensity_ofReal (integrable_pow_of_supp_Icc (hsupp_s n) 4).2
  have hfin_ν : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hint4.2
  have hν_mom : ∀ j : ℕ,
      Tendsto (fun n ↦ ∫ t, t ^ j ∂νs n) atTop (nhds (∫ t, t ^ j ∂ν)) := fun j ↦ by
    have h_eq : ∀ (ρ : Measure ℝ), ∫ t, t ^ j ∂(ρ.withDensity w) = ∫ t, t ^ (j + 4) ∂ρ :=
      fun ρ ↦ by
        rw [integral_withDensity_eq_integral_toReal_smul hw_meas (ae_of_all _ hw_lt)]
        exact integral_congr_ae (ae_of_all _ fun t ↦ by
          dsimp only; rw [smul_eq_mul, hw_toReal, ← pow_add, add_comm 4 j])
    simpa only [νs, ν, h_eq] using hmom (j + 4) (by omega)
  have hν_univ_real :
      Tendsto (fun n ↦ (νs n Set.univ).toReal) atTop (nhds (ν Set.univ).toReal) := by
    simpa [integral_one, MeasureTheory.measureReal_def] using hν_mom 0
  have hν_univ : Tendsto (fun n ↦ νs n Set.univ) atTop (nhds (ν Set.univ)) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν Set.univ)]
    exact (ENNReal.tendsto_ofReal hν_univ_real).congr fun n ↦
      ENNReal.ofReal_toReal (measure_ne_top (νs n) Set.univ)
  have hB_bound : ∀ (ρ : Measure ℝ), ENNReal.ofReal (ξ ^ 4) * ρ B ≤ (ρ.withDensity w) B :=
    fun ρ ↦ by
      rw [withDensity_apply w hBm, ← setLIntegral_const]
      refine setLIntegral_mono' hBm fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
      simpa [← (by decide : Even 4).pow_abs t] using pow_le_pow_left₀ hξ.le (hB_abs t ht) 4
  have hc_pos : 0 < ENNReal.ofReal (ξ ^ 4) := ENNReal.ofReal_pos.mpr (by positivity)
  have hc_ne_top : ENNReal.ofReal (ξ ^ 4) ≠ ⊤ := ENNReal.ofReal_lt_top.ne
  have hμB_ne_top : μ B ≠ ⊤ := fun htop ↦ by
    have h1 := (hB_bound μ).trans (measure_mono (Set.subset_univ B))
    rw [htop, ENNReal.mul_top hc_pos.ne'] at h1
    exact (measure_lt_top ν Set.univ).not_ge h1
  rcases eq_zero_or_pos (ν Set.univ) with hν0 | hν_pos
  · have hμB0 : μ B = 0 := by
      have h1 := (hB_bound μ).trans (measure_mono (Set.subset_univ B))
      rw [hν0, nonpos_iff_eq_zero, mul_eq_zero] at h1
      exact h1.resolve_left hc_pos.ne'
    have hlim0 : Tendsto (fun n ↦ μs n B) atTop (nhds 0) := by
      have hrhs : Tendsto (fun n ↦ (ENNReal.ofReal (ξ ^ 4))⁻¹ * νs n Set.univ)
          atTop (nhds 0) := by
        have hcm := ENNReal.Tendsto.const_mul hν_univ (a := (ENNReal.ofReal (ξ ^ 4))⁻¹)
          (Or.inr (ENNReal.inv_ne_top.mpr hc_pos.ne'))
        rwa [hν0, mul_zero] at hcm
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
        (fun _ ↦ bot_le) fun n ↦ ?_
      calc μs n B = (ENNReal.ofReal (ξ ^ 4))⁻¹ * (ENNReal.ofReal (ξ ^ 4) * μs n B) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hc_pos.ne' hc_ne_top, one_mul]
        _ ≤ (ENNReal.ofReal (ξ ^ 4))⁻¹ * νs n Set.univ := by
            gcongr; exact (hB_bound (μs n)).trans (measure_mono (Set.subset_univ B))
    exact ⟨hμB0 ▸ hlim0, hμB_ne_top⟩
  · let νsFin : ℕ → FiniteMeasure ℝ := fun n ↦ ⟨νs n, hfin_νs n⟩
    let νFin : FiniteMeasure ℝ := ⟨ν, hfin_ν⟩
    have hνFin_ne : νFin ≠ 0 := fun h ↦ hν_pos.ne' (by
      have h' : (νFin : Measure ℝ) Set.univ = ((0 : FiniteMeasure ℝ) : Measure ℝ) Set.univ :=
        congrArg (fun m : FiniteMeasure ℝ ↦ (m : Measure ℝ) Set.univ) h
      simpa [νFin] using h')
    have hev_ne : ∀ᶠ n in atTop, νsFin n ≠ 0 := by
      filter_upwards [hν_univ.eventually (lt_mem_nhds hν_pos)] with n hn h0
      have h' : (νsFin n : Measure ℝ) Set.univ = ((0 : FiniteMeasure ℝ) : Measure ℝ) Set.univ :=
        congrArg (fun m : FiniteMeasure ℝ ↦ (m : Measure ℝ) Set.univ) h0
      simp only [νsFin] at h'
      exact hn.ne' h'
    let νs₁ : ℕ → ProbabilityMeasure ℝ := fun n ↦ (νsFin n).normalize
    let ν₁ : ProbabilityMeasure ℝ := νFin.normalize
    have hν₁_supp : (ν₁ : Measure ℝ) (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
      rw [FiniteMeasure.toMeasure_normalize_eq_of_ne_zero νFin hνFin_ne,
        Measure.coe_nnreal_smul_apply]
      change _ * ν _ = 0
      rw [(withDensity_absolutelyContinuous μ w) hsupp, mul_zero]
    have hνs₁_int : ∀ j : ℕ, ∀ᶠ n in atTop, Integrable (fun t : ℝ ↦ t ^ j) (νs₁ n : Measure ℝ) :=
      fun j ↦ by
        filter_upwards [hev_ne] with n hn
        rw [FiniteMeasure.toMeasure_normalize_eq_of_ne_zero (νsFin n) hn]
        have hint_νs : Integrable (fun t : ℝ ↦ t ^ j) (νs n) := by
          rw [integrable_withDensity_iff hw_meas (ae_of_all _ hw_lt)]
          simpa [hw_toReal, ← pow_add] using integrable_pow_of_supp_Icc (hsupp_s n) (j + 4)
        exact hint_νs.smul_measure_nnreal
    have hmass_coe : ∀ m : FiniteMeasure ℝ, (m.mass : ℝ) = ((m : Measure ℝ) Set.univ).toReal :=
      fun m ↦ by rw [← ENNReal.coe_toReal, FiniteMeasure.ennreal_mass]
    have hmass_lim : Tendsto (fun n ↦ (νsFin n).mass) atTop (nhds νFin.mass) := by
      rw [← NNReal.tendsto_coe]
      exact hν_univ_real
    have hmass_pos : (0 : ℝ) < (νFin.mass : ℝ) := by
      rw [hmass_coe]; exact ENNReal.toReal_pos hν_pos.ne' (measure_ne_top ν _)
    have hν₁_mom : ∀ j : ℕ,
        Tendsto (fun n ↦ ∫ t, t ^ j ∂(νs₁ n : Measure ℝ)) atTop
          (nhds (∫ t, t ^ j ∂(ν₁ : Measure ℝ))) := fun j ↦ by
      have hlim := ((NNReal.tendsto_coe.mpr hmass_lim).inv₀ hmass_pos.ne').mul (hν_mom j)
      have hr : (νFin.mass : ℝ)⁻¹ * ∫ t, t ^ j ∂ν = ∫ t, t ^ j ∂(ν₁ : Measure ℝ) := by
        rw [FiniteMeasure.toMeasure_normalize_eq_of_ne_zero νFin hνFin_ne,
          integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, NNReal.coe_inv]; rfl
      rw [hr] at hlim
      refine hlim.congr' ?_
      filter_upwards [hev_ne] with n hn
      change _ = ∫ t, t ^ j ∂((νsFin n).normalize : Measure ℝ)
      rw [FiniteMeasure.toMeasure_normalize_eq_of_ne_zero (νsFin n) hn,
        integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, NNReal.coe_inv]; rfl
    have hν₁_conv : Tendsto νs₁ atTop (nhds ν₁) :=
      ProbabilityMeasure.tendsto_of_tendsto_integral_pow isCompact_Icc hν₁_supp hνs₁_int hν₁_mom
    have hνFin_conv : Tendsto νsFin atTop (nhds νFin) := by
      refine FiniteMeasure.tendsto_of_forall_integral_tendsto fun f ↦ ?_
      have hprod := (NNReal.tendsto_coe.mpr hmass_lim).mul
        ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν₁_conv) f)
      have hmul_eq : ∀ {ρFin : FiniteMeasure ℝ}, ρFin ≠ 0 →
          (ρFin.mass : ℝ) * ∫ t, f t ∂(ρFin.normalize : Measure ℝ) =
            ∫ t, f t ∂(ρFin : Measure ℝ) := fun {ρFin} hne ↦ by
        have hmn : (ρFin.mass : ℝ) ≠ 0 :=
          NNReal.coe_ne_zero.mpr ((FiniteMeasure.mass_ne_zero_iff ρFin).mpr hne)
        rw [FiniteMeasure.toMeasure_normalize_eq_of_ne_zero ρFin hne,
          integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, NNReal.coe_inv,
          mul_inv_cancel_left₀ hmn]
      rw [hmul_eq hνFin_ne] at hprod
      refine hprod.congr' ?_
      filter_upwards [hev_ne] with n hn
      exact hmul_eq hn
    let φFun : ℝ → ℝ := fun t ↦ ((max |t| ξ) ^ 4)⁻¹
    have hφ_pos : ∀ t : ℝ, 0 < max |t| ξ := fun t ↦ lt_of_lt_of_le hξ (le_max_right _ _)
    have hφ_cont : Continuous φFun :=
      ((continuous_abs.max continuous_const).pow 4).inv₀ fun t ↦ pow_ne_zero 4 (hφ_pos t).ne'
    have hφ_nn : ∀ t : ℝ, 0 ≤ φFun t := fun t ↦ inv_nonneg.mpr (pow_nonneg (hφ_pos t).le 4)
    have hφ_bd : ∀ t : ℝ, ‖φFun t‖ ≤ (ξ ^ 4)⁻¹ := fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nn t)]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hξ.le (le_max_right |t| ξ) 4)
    let φ : ℝ →ᵇ ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup φFun hφ_cont ((ξ ^ 4)⁻¹) hφ_bd
    let wφ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (φ t)
    have hwφ_meas : Measurable wφ := φ.continuous.measurable.ennreal_ofReal
    have hwφ_lt : ∀ t : ℝ, wφ t < ⊤ := fun _ ↦ ENNReal.ofReal_lt_top
    have hwφ_toReal : ∀ t : ℝ, (wφ t).toReal = φ t := fun t ↦ ENNReal.toReal_ofReal (hφ_nn t)
    have hfin_ρ : ∀ {ρ : Measure ℝ} [IsFiniteMeasure ρ], IsFiniteMeasure (ρ.withDensity wφ) :=
      fun {ρ} _ ↦ isFiniteMeasure_withDensity_ofReal (φ.integrable ρ).2
    let ηsFin : ℕ → FiniteMeasure ℝ := fun n ↦ ⟨(νs n).withDensity wφ, hfin_ρ⟩
    let ηFin : FiniteMeasure ℝ := ⟨ν.withDensity wφ, hfin_ρ⟩
    have hηFin_conv : Tendsto ηsFin atTop (nhds ηFin) := by
      refine FiniteMeasure.tendsto_of_forall_integral_tendsto fun g ↦ ?_
      have h_eq : ∀ (ρ : Measure ℝ), ∫ t, g t ∂(ρ.withDensity wφ) = ∫ t, (φ * g) t ∂ρ :=
        fun ρ ↦ by
          rw [integral_withDensity_eq_integral_toReal_smul hwφ_meas (ae_of_all _ hwφ_lt)]
          exact integral_congr_ae (ae_of_all _ fun t ↦ by
            dsimp only; rw [smul_eq_mul, hwφ_toReal]; rfl)
      have h_eq' :
          ∀ i : ℕ, ∫ t, g t ∂(ηsFin i : Measure ℝ) = ∫ t, (φ * g) t ∂(νsFin i : Measure ℝ) :=
        fun i ↦ h_eq (νs i)
      have h_eq0 : ∫ t, g t ∂(ηFin : Measure ℝ) = ∫ t, (φ * g) t ∂(νFin : Measure ℝ) :=
        h_eq ν
      simp_rw [h_eq', h_eq0]
      exact (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hνFin_conv) (φ * g)
    have hη_fr : (ηFin : Measure ℝ) (frontier B) = 0 :=
      (withDensity_absolutelyContinuous ν wφ) ((withDensity_absolutelyContinuous μ w) hBfr)
    have hport := FiniteMeasure.tendsto_measure_of_null_frontier_of_tendsto hηFin_conv hη_fr
    have heq_B : ∀ (ρ : Measure ℝ), ((ρ.withDensity w).withDensity wφ) B = ρ B := fun ρ ↦ by
      rw [← withDensity_mul ρ hw_meas hwφ_meas, withDensity_apply _ hBm]
      calc ∫⁻ t in B, (w * wφ) t ∂ρ = ∫⁻ _ in B, (1 : ℝ≥0∞) ∂ρ := by
            refine setLIntegral_congr_fun hBm fun t ht ↦ ?_
            have ht4 : t ^ 4 ≠ 0 := pow_ne_zero 4
              fun h0 ↦ (hξ.trans_le (hB_abs t ht)).ne' (by simp [h0])
            have hmul_one : t ^ 4 * φ t = 1 := by
              change t ^ 4 * ((max |t| ξ) ^ 4)⁻¹ = 1
              rw [max_eq_left (hB_abs t ht), (by decide : Even 4).pow_abs t]
              exact mul_inv_cancel₀ ht4
            simp only [Pi.mul_apply, w, wφ, ← ENNReal.ofReal_mul (by positivity : 0 ≤ t ^ 4),
              hmul_one, ENNReal.ofReal_one]
        _ = ρ B := setLIntegral_one B
    have hport' :
        Tendsto (fun n ↦ ((νs n).withDensity wφ) B) atTop (nhds ((ν.withDensity wφ) B)) :=
      hport
    dsimp only [νs, ν] at hport'
    simp_rw [heq_B] at hport'
    exact ⟨hport', hμB_ne_top⟩

/-- For any Borel set `B` with `0 ∉ closure B`, `limitingSpectralMeasure k F_in F_out B < ⊤`. -/
theorem limitingSpectralMeasure_ne_top_of_notMem_closure {d k : ℕ} (hk : 2 ≤ k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    {B : Set ℝ} (hBm : MeasurableSet B) (hB0 : (0 : ℝ) ∉ closure B) :
    limitingSpectralMeasure k F_in F_out B ≠ ⊤ := by
  obtain ⟨ξ, hξ, hB_abs⟩ := exists_pos_abs_ge_of_notMem_closure hB0
  have hint4 :=
    integrable_pow_limitingSpectralMeasure hk (by decide : 2 ≤ 4) hm_in hm_out h_in h_out
  let w : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ 4)
  have hfin_ν : IsFiniteMeasure ((limitingSpectralMeasure k F_in F_out).withDensity w) :=
    isFiniteMeasure_withDensity_ofReal hint4.2
  have hle : ENNReal.ofReal (ξ ^ 4) * limitingSpectralMeasure k F_in F_out B ≤
      ((limitingSpectralMeasure k F_in F_out).withDensity w) Set.univ := by
    calc ENNReal.ofReal (ξ ^ 4) * limitingSpectralMeasure k F_in F_out B
        = ∫⁻ _ in B, ENNReal.ofReal (ξ ^ 4) ∂limitingSpectralMeasure k F_in F_out :=
          (setLIntegral_const B _).symm
      _ ≤ ∫⁻ t in B, w t ∂limitingSpectralMeasure k F_in F_out := by
          refine setLIntegral_mono' hBm fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
          simpa [← (by decide : Even 4).pow_abs t] using pow_le_pow_left₀ hξ.le (hB_abs t ht) 4
      _ = ((limitingSpectralMeasure k F_in F_out).withDensity w) B :=
          (withDensity_apply w hBm).symm
      _ ≤ ((limitingSpectralMeasure k F_in F_out).withDensity w) Set.univ :=
          measure_mono (Set.subset_univ B)
  have hc_pos : 0 < ENNReal.ofReal (ξ ^ 4) := ENNReal.ofReal_pos.mpr (by positivity)
  intro htop
  rw [htop, ENNReal.mul_top hc_pos.ne'] at hle
  exact (measure_lt_top _ Set.univ).not_ge hle

/-- **Simultaneous Theorem 2.1**: outside a single `sgbmInfMeasure`-null
set, `μ_n(B) → μ(B)` simultaneously for all Borel continuity sets `B` bounded away from `0`.
Pointwise Fourier inversion at `0` is not required. -/
theorem limitingDensity_simultaneous {d k : ℕ} (hk : 2 ≤ k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (heven_in : ∀ x, F_in (-x) = F_in x) (heven_out : ∀ x, F_out (-x) = F_out x)
    (σ : ∀ N : ℕ, Fin (k * (N + 1)) → Fin k) (hσ : ∀ N, IsBalancedAssignment (σ N)) :
    let _ : NeZero k := ⟨by omega⟩
    ∀ᵐ Ω ∂sgbmInfMeasure hm_in hm_out h_in h_out σ,
      ∀ B : Set ℝ, MeasurableSet B → (0 : ℝ) ∉ closure B →
        limitingSpectralMeasure k F_in F_out (frontier B) = 0 →
        Tendsto
          (fun N : ℕ ↦
            spectralMeasureN (adjMatrixOfEdges (Ω N).2)
              (isHermitian_adjMatrixOfEdges (Ω N).2) B)
          atTop (nhds (limitingSpectralMeasure k F_in F_out B)) := by
  have : NeZero k := ⟨by omega⟩
  have h_ae := ae_tendsto_spectralMoment_infinitePi hk hm_in hm_out h_in h_out heven_in heven_out
    σ hσ
  filter_upwards [h_ae] with Ω hΩ B hBm hB0 hBfr
  have hfin : ∀ N : ℕ, IsFiniteMeasure
      (spectralMeasureN (adjMatrixOfEdges (Ω N).2) (isHermitian_adjMatrixOfEdges (Ω N).2)) :=
    fun N ↦ ⟨by
      rw [spectralMeasureN_def, smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (measure_lt_top _ _)⟩
  have hsupp_s : ∀ N : ℕ,
      spectralMeasureN (adjMatrixOfEdges (Ω N).2) (isHermitian_adjMatrixOfEdges (Ω N).2)
        (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := fun N ↦ spectralMeasureN_compl_Icc_eq_zero (Ω N).2
  have hsupp := limitingSpectralMeasure_compl_Icc_eq_zero hk h_in h_out
  have hint4 :=
    integrable_pow_limitingSpectralMeasure hk (by decide : 2 ≤ 4) hm_in hm_out h_in h_out
  have hmom : ∀ m : ℕ, 4 ≤ m →
      Tendsto
        (fun N : ℕ ↦ ∫ t, t ^ m ∂spectralMeasureN (adjMatrixOfEdges (Ω N).2)
          (isHermitian_adjMatrixOfEdges (Ω N).2))
        atTop (nhds (∫ t, t ^ m ∂limitingSpectralMeasure k F_in F_out)) := fun m hm ↦ by
    simpa [spectralMoment_def, integral_pow_spectralMeasureN] using hΩ m (by omega)
  exact (tendsto_measure_of_tendsto_integral_pow_ge_four hfin hsupp_s hsupp hint4 hmom hBm hB0
    hBfr).1

/-- Real-valued simultaneous form of Theorem 2.1. -/
theorem limitingDensity_simultaneous_toReal {d k : ℕ} (hk : 2 ≤ k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (heven_in : ∀ x, F_in (-x) = F_in x) (heven_out : ∀ x, F_out (-x) = F_out x)
    (σ : ∀ N : ℕ, Fin (k * (N + 1)) → Fin k) (hσ : ∀ N, IsBalancedAssignment (σ N)) :
    let _ : NeZero k := ⟨by omega⟩
    ∀ᵐ Ω ∂sgbmInfMeasure hm_in hm_out h_in h_out σ,
      ∀ B : Set ℝ, MeasurableSet B → (0 : ℝ) ∉ closure B →
        limitingSpectralMeasure k F_in F_out (frontier B) = 0 →
        Tendsto
          (fun N : ℕ ↦
            (spectralMeasureN (adjMatrixOfEdges (Ω N).2)
              (isHermitian_adjMatrixOfEdges (Ω N).2) B).toReal)
          atTop (nhds (limitingSpectralMeasure k F_in F_out B).toReal) := by
  have : NeZero k := ⟨by omega⟩
  filter_upwards [limitingDensity_simultaneous hk hm_in hm_out h_in h_out heven_in heven_out σ hσ]
    with Ω hΩ B hBm hB0 hBfr
  exact (ENNReal.tendsto_toReal
    (limitingSpectralMeasure_ne_top_of_notMem_closure hk hm_in hm_out h_in h_out hBm hB0)).comp
      (hΩ B hBm hB0 hBfr)

/-- **Theorem 2.1**: for every Borel set `B` with `0 ∉ closure B` and
`μ(frontier B) = 0`, almost surely `μ_n(B) → μ(B)` as `n = k * (N + 1) → ∞`. Pointwise Fourier
inversion at `0` is not needed. -/
theorem limitingDensity {d k : ℕ} (hk : 2 ≤ k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (heven_in : ∀ x, F_in (-x) = F_in x) (heven_out : ∀ x, F_out (-x) = F_out x)
    (σ : ∀ N : ℕ, Fin (k * (N + 1)) → Fin k) (hσ : ∀ N, IsBalancedAssignment (σ N))
    {B : Set ℝ} (hBm : MeasurableSet B) (hB0 : (0 : ℝ) ∉ closure B)
    (hBfr : limitingSpectralMeasure k F_in F_out (frontier B) = 0) :
    let _ : NeZero k := ⟨by omega⟩
    ∀ᵐ Ω ∂sgbmInfMeasure hm_in hm_out h_in h_out σ,
      Tendsto
        (fun N : ℕ ↦
          spectralMeasureN (adjMatrixOfEdges (Ω N).2)
            (isHermitian_adjMatrixOfEdges (Ω N).2) B)
        atTop (nhds (limitingSpectralMeasure k F_in F_out B)) := by
  have : NeZero k := ⟨by omega⟩
  filter_upwards [limitingDensity_simultaneous hk hm_in hm_out h_in h_out heven_in heven_out σ hσ]
    with Ω hΩ
  exact hΩ B hBm hB0 hBfr

/-- Real-valued form of Theorem 2.1. -/
theorem limitingDensity_toReal {d k : ℕ} (hk : 2 ≤ k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (heven_in : ∀ x, F_in (-x) = F_in x) (heven_out : ∀ x, F_out (-x) = F_out x)
    (σ : ∀ N : ℕ, Fin (k * (N + 1)) → Fin k) (hσ : ∀ N, IsBalancedAssignment (σ N))
    {B : Set ℝ} (hBm : MeasurableSet B) (hB0 : (0 : ℝ) ∉ closure B)
    (hBfr : limitingSpectralMeasure k F_in F_out (frontier B) = 0) :
    let _ : NeZero k := ⟨by omega⟩
    ∀ᵐ Ω ∂sgbmInfMeasure hm_in hm_out h_in h_out σ,
      Tendsto
        (fun N : ℕ ↦
          (spectralMeasureN (adjMatrixOfEdges (Ω N).2)
            (isHermitian_adjMatrixOfEdges (Ω N).2) B).toReal)
        atTop (nhds (limitingSpectralMeasure k F_in F_out B).toReal) := by
  have : NeZero k := ⟨by omega⟩
  filter_upwards [limitingDensity_simultaneous_toReal hk hm_in hm_out h_in h_out heven_in heven_out
    σ hσ] with Ω hΩ
  exact hΩ B hBm hB0 hBfr

end InfiniteProductAndLimitingDensity

/-! ### 4. Eigenvalue Counting, Theorem 2.2, and Fourier Erratum -/

section IntervalMultiplicity

/-- For any Hermitian matrix `A : Matrix (Fin n) (Fin n) ℝ` (`[NeZero n]`), the mass
`μ_n((a, b))` equals the number of eigenvalues of `A` in `(a * n, b * n)`. -/
theorem spectralMeasureN_Ioo_eq_card_eigenvalues {n : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (a b : ℝ) :
    (spectralMeasureN A hA (Set.Ioo a b)).toReal =
      ((Finset.univ.filter fun i : Fin n ↦
        hA.eigenvalues i ∈ Set.Ioo (a * (n : ℝ)) (b * (n : ℝ))).card : ℝ) := by
  classical
  let B : Matrix (Fin n) (Fin n) ℝ := (1 / (n : ℝ)) • A
  have hB : B.IsHermitian := isHermitian_inv_nat_smul hA
  let U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU_orth : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * star U := by
    simpa [U, RCLike.ofReal_real_eq_id] using hA.spectral_theorem
  have hB_conj : B = U * Matrix.diagonal (fun i ↦ hA.eigenvalues i / (n : ℝ)) * star U := by
    conv_lhs =>
      dsimp only [B]
      rw [congrArg ((1 / (n : ℝ)) • ·) hspec, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 1; congr 1; ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij, div_eq_inv_mul]
  have hchar : B.charpoly =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (hA.eigenvalues i / (n : ℝ))) := by
    rw [hB_conj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU_orth, Matrix.one_mul,
      Matrix.charpoly_diagonal]
  have hroots : Multiset.map hB.eigenvalues Finset.univ.val =
      Multiset.map (fun i : Fin n ↦ hA.eigenvalues i / (n : ℝ)) Finset.univ.val := by
    have hrB := hB.roots_charpoly_eq_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, Function.id_comp] at hrB
    rw [← hrB, hchar, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun i _ ↦
      Polynomial.X_sub_C_ne_zero _)]
    simp_rw [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  rw [spectralMeasureN_apply A hA measurableSet_Ioo, ENNReal.toReal_sum (fun i _ ↦ by
    simp only [Set.indicator_apply]; split_ifs <;> simp)]
  simp only [Set.indicator_apply, Pi.one_apply, apply_ite ENNReal.toReal, ENNReal.toReal_one,
    ENNReal.toReal_zero, Finset.sum_boole]
  congr 1
  have hfilt : ∀ f : Fin n → ℝ,
      (Finset.univ.filter fun i : Fin n ↦ f i ∈ Set.Ioo a b).card =
        ((Multiset.map f Finset.univ.val).filter (· ∈ Set.Ioo a b)).card := fun f ↦ by
    simp only [Finset.card_def, Finset.filter_val, Multiset.filter_map, Multiset.card_map,
      Function.comp_def]
  rw [hfilt hB.eigenvalues, hroots, ← hfilt (fun i : Fin n ↦ hA.eigenvalues i / (n : ℝ))]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Ioo, lt_div_iff₀ hn_pos,
    div_lt_iff₀ hn_pos]

/-- **Theorem 2.2**: under `k ≥ 2`, even kernels with
`0 < μ_out < μ_in`, balanced assignments `σ`, and the Fourier separation conditions `(24)` and
`(25)`, there exists `ε > 0` such that for every `0 < τ < ε`, a.a.s. `A` has `k - 1` eigenvalues in
`(λ_* - τ n, λ_* + τ n)` and all other eigenvalues at distance at least `ε n` from `λ_*`. -/
theorem intervalMultiplicity {d k : ℕ} (hk : 2 ≤ k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (heven_in : ∀ x, F_in (-x) = F_in x) (heven_out : ∀ x, F_out (-x) = F_out x)
    (σ : ∀ N : ℕ, Fin (k * (N + 1)) → Fin k) (hσ : ∀ N, IsBalancedAssignment (σ N))
    (_hμ_out : 0 < expectedDensity F_out) (hμ : expectedDensity F_out < expectedDensity F_in)
    (h24 : ∀ z : Fin d → ℤ,
      realFourierCoeff F_in z + ((k - 1 : ℕ) : ℝ) * realFourierCoeff F_out z ≠
        expectedDensity F_in - expectedDensity F_out)
    (h25 : ∀ z : Fin d → ℤ, z ≠ 0 →
      realFourierCoeff F_in z - realFourierCoeff F_out z ≠
        expectedDensity F_in - expectedDensity F_out) :
    ∃ ε > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) ε,
      TendstoAAS (fun N ↦ sgbmJointMeasure (σ N) hm_in hm_out h_in h_out) fun N ↦
        {p |
          let hA := isHermitian_adjMatrixOfEdges p.2
          let n := k * (N + 1)
          let lamStar := (expectedDensity F_in - expectedDensity F_out) / (k : ℝ) * (n : ℝ)
          (Finset.univ.filter fun i : Fin n ↦
            hA.eigenvalues i ∈ Set.Ioo (lamStar - τ * (n : ℝ)) (lamStar + τ * (n : ℝ))).card =
              k - 1 ∧
            ∀ i : Fin n,
              hA.eigenvalues i ∉
                Set.Ioo (lamStar - τ * (n : ℝ)) (lamStar + τ * (n : ℝ)) →
              ε * (n : ℝ) ≤ |hA.eigenvalues i - lamStar|} := by
  classical
  have : NeZero k := ⟨by omega⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let lamNorm : ℝ := (expectedDensity F_in - expectedDensity F_out) / (k : ℝ)
  have hlamNorm : 0 < lamNorm := div_pos (sub_pos.mpr hμ) hk_pos
  let atom1 : (Fin d → ℤ) → ℝ := limitingAtom1 k F_in F_out
  let atom2 : (Fin d → ℤ) → ℝ := limitingAtom2 k F_in F_out
  have hatom1_lim : Tendsto atom1 Filter.cofinite (nhds 0) := by
    have h1 := tendsto_realFourierCoeff_cofinite_zero_of_mem_Icc hm_in h_in
    have h2 := tendsto_realFourierCoeff_cofinite_zero_of_mem_Icc hm_out h_out
    change Tendsto (fun z ↦ (realFourierCoeff F_in z +
      ((k - 1 : ℕ) : ℝ) * realFourierCoeff F_out z) / (k : ℝ)) Filter.cofinite (nhds 0)
    simpa using (h1.add (h2.const_mul ((k - 1 : ℕ) : ℝ))).div_const (k : ℝ)
  have hatom2_lim : Tendsto atom2 Filter.cofinite (nhds 0) := by
    have h1 := tendsto_realFourierCoeff_cofinite_zero_of_mem_Icc hm_in h_in
    have h2 := tendsto_realFourierCoeff_cofinite_zero_of_mem_Icc hm_out h_out
    change Tendsto (fun z ↦ (realFourierCoeff F_in z - realFourierCoeff F_out z) / (k : ℝ))
      Filter.cofinite (nhds 0)
    simpa using (h1.sub h2).div_const (k : ℝ)
  have hfin_bad : {z : Fin d → ℤ | ¬ (|atom1 z| < lamNorm / 2 ∧ |atom2 z| < lamNorm / 2)}.Finite :=
    Filter.eventually_cofinite.mp <|
      ((Metric.tendsto_nhds.mp hatom1_lim (lamNorm / 2) (by positivity)).and
        (Metric.tendsto_nhds.mp hatom2_lim (lamNorm / 2) (by positivity))).mono fun z hz ↦
        ⟨by simpa [Real.dist_eq] using hz.1, by simpa [Real.dist_eq] using hz.2⟩
  let S : Finset (Fin d → ℤ) := insert 0 hfin_bad.toFinset
  let D : Finset ℝ :=
    (S.image fun z ↦ |atom1 z - lamNorm|) ∪ ((S.erase 0).image fun z ↦ |atom2 z - lamNorm|)
  have hD_ne : D.Nonempty :=
    ⟨|atom1 0 - lamNorm|, Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨0, Finset.mem_insert_self _ _, rfl⟩)⟩
  have hD_pos : ∀ r ∈ D, 0 < r := fun r hr ↦ by
    rcases Finset.mem_union.mp hr with hr1 | hr2
    · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hr1
      refine abs_pos.mpr (sub_ne_zero.mpr fun h ↦ h24 z ?_)
      have h' := congrArg (· * (k : ℝ)) h
      simp only [atom1, limitingAtom1, lamNorm] at h'
      field_simp [hk_pos.ne'] at h'; exact h'
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hr2
      refine abs_pos.mpr (sub_ne_zero.mpr fun h ↦ h25 z (Finset.ne_of_mem_erase hz) ?_)
      have h' := congrArg (· * (k : ℝ)) h
      simp only [atom2, limitingAtom2, lamNorm] at h'
      field_simp [hk_pos.ne'] at h'; exact h'
  let δ : ℝ := D.min' hD_ne
  have hδ_pos : 0 < δ := hD_pos δ (Finset.min'_mem D hD_ne)
  let ε : ℝ := min (lamNorm / 3) (δ / 2)
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have h_away : ∀ r ∈ Set.Ioc (0 : ℝ) ε, ∀ z : Fin d → ℤ,
      r < |atom1 z - lamNorm| ∧ (z ≠ 0 → r < |atom2 z - lamNorm|) := fun r hr z ↦ by
    have h_outS : z ∉ S → |atom1 z| < lamNorm / 2 ∧ |atom2 z| < lamNorm / 2 := fun hzS ↦ by
      have hz_not : z ∉ hfin_bad.toFinset := fun h ↦ hzS (Finset.mem_insert_of_mem h)
      rwa [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hz_not
    have hr3 : r ≤ lamNorm / 3 := hr.2.trans (min_le_left _ _)
    have hrδ : r ≤ δ / 2 := hr.2.trans (min_le_right _ _)
    refine ⟨?_, fun hz0 ↦ ?_⟩
    · by_cases hzS : z ∈ S
      · exact lt_of_le_of_lt hrδ (lt_of_lt_of_le (by linarith)
          (Finset.min'_le D _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z, hzS, rfl⟩))))
      · rw [abs_sub_comm]
        have htri := abs_sub_abs_le_abs_sub lamNorm (atom1 z)
        rw [abs_of_pos hlamNorm] at htri
        linarith [(h_outS hzS).1]
    · by_cases hzS : z ∈ S
      · have hmemD : |atom2 z - lamNorm| ∈ D := Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr ⟨hz0, hzS⟩, rfl⟩)
        exact lt_of_le_of_lt hrδ (lt_of_lt_of_le (by linarith) (Finset.min'_le D _ hmemD))
      · rw [abs_sub_comm]
        have htri := abs_sub_abs_le_abs_sub lamNorm (atom2 z)
        rw [abs_of_pos hlamNorm] at htri
        linarith [(h_outS hzS).2]
  have h_ball_prop : ∀ r ∈ Set.Ioc (0 : ℝ) ε,
      MeasurableSet (Set.Ioo (lamNorm - r) (lamNorm + r)) ∧
      (0 : ℝ) ∉ closure (Set.Ioo (lamNorm - r) (lamNorm + r)) ∧
      limitingSpectralMeasure k F_in F_out (frontier (Set.Ioo (lamNorm - r) (lamNorm + r))) = 0 ∧
      (limitingSpectralMeasure k F_in F_out (Set.Ioo (lamNorm - r) (lamNorm + r))).toReal =
        ((k - 1 : ℕ) : ℝ) := fun r hr ↦ by
    let B := Set.Ioo (lamNorm - r) (lamNorm + r)
    have hr0 : 0 < r := hr.1
    have hlt : lamNorm - r < lamNorm + r := by linarith
    have h0_not : (0 : ℝ) ∉ closure B := by
      rw [closure_Ioo hlt.ne, Set.mem_Icc]
      have : r ≤ lamNorm / 3 := hr.2.trans (min_le_left _ _)
      intro ⟨hlo, _⟩; linarith
    have hlam20 : atom2 0 = lamNorm := by
      simp [atom2, limitingAtom2, lamNorm, realFourierCoeff_zero_eq_expectedDensity]
    have hfr0 : limitingSpectralMeasure k F_in F_out (frontier B) = 0 := by
      rw [limitingSpectralMeasure_apply k F_in F_out isClosed_frontier.measurableSet,
        frontier_Ioo hlt]
      have hz0 : ∀ z : Fin d → ℤ,
          (({lamNorm - r, lamNorm + r} : Set ℝ).indicator 1 (atom1 z) +
            ((k - 1 : ℕ) : ℝ≥0∞) *
              ({lamNorm - r, lamNorm + r} : Set ℝ).indicator 1 (atom2 z)) = 0 := fun z ↦ by
        have haw := h_away r hr z
        have h1not : atom1 z ∉ ({lamNorm - r, lamNorm + r} : Set ℝ) := fun hmem ↦ by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
          rcases hmem with h | h <;> rw [h] at haw <;> simp [abs_of_pos hr0] at haw
        have h2not : atom2 z ∉ ({lamNorm - r, lamNorm + r} : Set ℝ) := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          by_cases hz : z = 0
          · subst hz; rw [hlam20]; intro hmem; rcases hmem with h | h <;> linarith
          · have h2 := haw.2 hz
            intro hmem; rcases hmem with h | h <;> rw [h] at h2 <;> simp [abs_of_pos hr0] at h2
        simp [Set.indicator_of_notMem, h1not, h2not]
      dsimp only [atom1, atom2, limitingAtom1, limitingAtom2] at hz0
      exact (tsum_congr hz0).trans tsum_zero
    have hmeas_eq : limitingSpectralMeasure k F_in F_out B = ((k - 1 : ℕ) : ℝ≥0∞) := by
      dsimp only [B]
      rw [limitingSpectralMeasure_apply k F_in F_out measurableSet_Ioo]
      have hterm : ∀ z : Fin d → ℤ,
          ((Set.Ioo (lamNorm - r) (lamNorm + r)).indicator 1 (atom1 z) +
            ((k - 1 : ℕ) : ℝ≥0∞) *
              (Set.Ioo (lamNorm - r) (lamNorm + r)).indicator 1 (atom2 z)) =
            if z = 0 then ((k - 1 : ℕ) : ℝ≥0∞) else 0 := fun z ↦ by
        have haw := h_away r hr z
        have h1not : atom1 z ∉ Set.Ioo (lamNorm - r) (lamNorm + r) := fun hmem ↦
          abs_sub_lt_iff.mpr ⟨by linarith [hmem.2], by linarith [hmem.1]⟩ |>.not_ge haw.1.le
        by_cases hz : z = 0
        · subst hz
          have h2in : atom2 0 ∈ Set.Ioo (lamNorm - r) (lamNorm + r) := by
            rw [hlam20]; exact ⟨by linarith, by linarith⟩
          simp [Set.indicator_of_notMem h1not, Set.indicator_of_mem h2in]
        · have h2not : atom2 z ∉ Set.Ioo (lamNorm - r) (lamNorm + r) := fun hmem ↦
            abs_sub_lt_iff.mpr ⟨by linarith [hmem.2], by linarith [hmem.1]⟩ |>.not_ge
              (haw.2 hz).le
          simp [hz, Set.indicator_of_notMem h1not, Set.indicator_of_notMem h2not]
      dsimp only [atom1, atom2, limitingAtom1, limitingAtom2] at hterm
      exact (tsum_congr hterm).trans
        (tsum_ite_eq (0 : Fin d → ℤ) (fun _ ↦ ((k - 1 : ℕ) : ℝ≥0∞)))
    exact ⟨measurableSet_Ioo, h0_not, hfr0, by rw [hmeas_eq, ENNReal.toReal_natCast]⟩
  refine ⟨ε, hε_pos, fun τ hτ ↦ ?_⟩
  let Bad (r : ℝ) (N : ℕ) : Set ((Fin (k * (N + 1)) → UnitAddTorus (Fin d)) ×
      EdgeConfig (k * (N + 1))) :=
    {p | (1 / 2 : ℝ) ≤ |(spectralMeasureN (adjMatrixOfEdges p.2)
      (isHermitian_adjMatrixOfEdges p.2) (Set.Ioo (lamNorm - r) (lamNorm + r))).toReal -
      ((k - 1 : ℕ) : ℝ)|}
  let μInf := sgbmInfMeasure hm_in hm_out h_in h_out σ
  have hBad_lim : ∀ r ∈ Set.Ioc (0 : ℝ) ε,
      Tendsto (fun N ↦ (sgbmJointMeasure (σ N) hm_in hm_out h_in h_out).real (Bad r N))
        atTop (nhds 0) := fun r hr ↦ by
    let B := Set.Ioo (lamNorm - r) (lamNorm + r)
    obtain ⟨hmB, h0B, hfrB, hμB⟩ := h_ball_prop r hr
    have hlim : ∀ᵐ Ω ∂μInf, Tendsto (fun N : ℕ ↦
        (spectralMeasureN (adjMatrixOfEdges (Ω N).2)
          (isHermitian_adjMatrixOfEdges (Ω N).2) B).toReal) atTop (nhds ((k - 1 : ℕ) : ℝ)) := by
      simpa [hμB] using limitingDensity_toReal hk hm_in hm_out h_in h_out heven_in heven_out σ hσ
        hmB h0B hfrB
    have hmeas : ∀ N : ℕ, AEStronglyMeasurable
        (fun Ω : ∀ N : ℕ, (Fin (k * (N + 1)) → UnitAddTorus (Fin d)) ×
          EdgeConfig (k * (N + 1)) ↦
          (spectralMeasureN (adjMatrixOfEdges (Ω N).2)
            (isHermitian_adjMatrixOfEdges (Ω N).2) B).toReal) μInf := fun N ↦
      ((measurable_of_finite (fun ω : EdgeConfig (k * (N + 1)) ↦
        (spectralMeasureN (adjMatrixOfEdges ω) (isHermitian_adjMatrixOfEdges ω) B).toReal)).comp
        (measurable_snd.comp (measurable_pi_apply N))).aestronglyMeasurable
    have hinm := (tendstoInMeasure_iff_measureReal_norm.mp
      (tendstoInMeasure_of_tendsto_ae hmeas hlim)) (1 / 2 : ℝ) (by norm_num)
    refine hinm.congr fun N ↦ ?_
    have hmBad : MeasurableSet (Bad r N) := measurableSet_le measurable_const
      ((measurable_of_finite (fun ω : EdgeConfig (k * (N + 1)) ↦
        |(spectralMeasureN (adjMatrixOfEdges ω) (isHermitian_adjMatrixOfEdges ω)
          (Set.Ioo (lamNorm - r) (lamNorm + r))).toReal - ((k - 1 : ℕ) : ℝ)|)).comp
        measurable_snd)
    have hmp := measurePreserving_eval_infinitePi
      (fun j ↦ sgbmJointMeasure (σ j) hm_in hm_out h_in h_out) N
    have hset : Function.eval N ⁻¹' Bad r N =
        {Ω : ∀ M : ℕ, (Fin (k * (M + 1)) → UnitAddTorus (Fin d)) × EdgeConfig (k * (M + 1)) |
          (1 / 2 : ℝ) ≤ ‖(spectralMeasureN (adjMatrixOfEdges (Ω N).2)
          (isHermitian_adjMatrixOfEdges (Ω N).2) B).toReal - ((k - 1 : ℕ) : ℝ)‖} := by
      ext Ω; simp [Bad, B, Real.norm_eq_abs]
    dsimp only [μInf]
    rw [← hset, MeasureTheory.measureReal_def, sgbmInfMeasure_def,
      hmp.measure_preimage hmBad.nullMeasurableSet, ← MeasureTheory.measureReal_def]
  let P (N : ℕ) (ω : EdgeConfig (k * (N + 1))) : Prop :=
    let hA := isHermitian_adjMatrixOfEdges ω
    let n := k * (N + 1)
    let lamStar := (expectedDensity F_in - expectedDensity F_out) / (k : ℝ) * (n : ℝ)
    (Finset.univ.filter fun i : Fin n ↦
      hA.eigenvalues i ∈ Set.Ioo (lamStar - τ * (n : ℝ)) (lamStar + τ * (n : ℝ))).card = k - 1 ∧
      ∀ i : Fin n,
        hA.eigenvalues i ∉ Set.Ioo (lamStar - τ * (n : ℝ)) (lamStar + τ * (n : ℝ)) →
        ε * (n : ℝ) ≤ |hA.eigenvalues i - lamStar|
  let E (N : ℕ) : Set ((Fin (k * (N + 1)) → UnitAddTorus (Fin d)) × EdgeConfig (k * (N + 1))) :=
    {p | P N p.2}
  have hE_compl_sub : ∀ N, (E N)ᶜ ⊆ Bad τ N ∪ Bad ε N := fun N p hp ↦ by
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    simp only [Bad, Set.mem_ofPred_eq, not_le] at hnot
    apply hp
    let A := adjMatrixOfEdges p.2
    let hA := isHermitian_adjMatrixOfEdges p.2
    let lamStar := (expectedDensity F_in - expectedDensity F_out) / (k : ℝ) *
      ((k * (N + 1) : ℕ) : ℝ)
    let filt (r : ℝ) := Finset.univ.filter fun i : Fin (k * (N + 1)) ↦
      hA.eigenvalues i ∈
        Set.Ioo (lamStar - r * ((k * (N + 1) : ℕ) : ℝ))
          (lamStar + r * ((k * (N + 1) : ℕ) : ℝ))
    have hcard_eq : ∀ {r : ℝ},
        |(spectralMeasureN A hA (Set.Ioo (lamNorm - r) (lamNorm + r))).toReal -
            ((k - 1 : ℕ) : ℝ)| < 1 / 2 →
        (filt r).card = k - 1 := fun {r} hlt ↦ by
      have hcard := spectralMeasureN_Ioo_eq_card_eigenvalues A hA (lamNorm - r) (lamNorm + r)
      have heq_s : filt r = Finset.univ.filter fun i : Fin (k * (N + 1)) ↦
          hA.eigenvalues i ∈
            Set.Ioo ((lamNorm - r) * ((k * (N + 1) : ℕ) : ℝ))
              ((lamNorm + r) * ((k * (N + 1) : ℕ) : ℝ)) := by
        ext i; simp [filt, lamStar, lamNorm, sub_mul, add_mul]
      rw [hcard, ← heq_s, abs_sub_lt_iff] at hlt
      have h1 : (filt r).card < (k - 1) + 1 := by
        exact_mod_cast (by push_cast; linarith [hlt.1] :
          ((filt r).card : ℝ) < (((k - 1) + 1 : ℕ) : ℝ))
      have h2 : (k - 1) < (filt r).card + 1 := by
        exact_mod_cast (by push_cast; linarith [hlt.2] :
          ((k - 1 : ℕ) : ℝ) < (((filt r).card + 1 : ℕ) : ℝ))
      omega
    have hc1 : (filt τ).card = k - 1 := hcard_eq hnot.1
    have hc2 : (filt ε).card = k - 1 := hcard_eq hnot.2
    have hs12 : filt τ ⊆ filt ε := fun i hi ↦ by
      simp only [filt, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Ioo] at hi ⊢
      have hτε := mul_le_mul_of_nonneg_right hτ.2.le (Nat.cast_nonneg (k * (N + 1)))
      exact ⟨by linarith, by linarith⟩
    have hs_eq : filt τ = filt ε := Finset.eq_of_subset_of_card_le hs12 (by rw [hc1, hc2])
    refine ⟨hc1, fun i hi ↦ ?_⟩
    have hi2 : i ∉ filt ε := hs_eq ▸ (by simpa [filt, lamStar] using hi)
    simp only [filt, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Ioo, not_and,
      not_lt] at hi2
    have hεn : 0 ≤ ε * ((k * (N + 1) : ℕ) : ℝ) :=
      mul_nonneg hε_pos.le (Nat.cast_nonneg (k * (N + 1)))
    change ε * ((k * (N + 1) : ℕ) : ℝ) ≤ |hA.eigenvalues i - lamStar|
    by_cases hle : hA.eigenvalues i ≤ lamStar - ε * ((k * (N + 1) : ℕ) : ℝ)
    · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · have := hi2 (lt_of_not_ge hle)
      rw [abs_of_nonneg (by linarith)]; linarith
  rw [tendstoAAS_def]
  have hBad_real : Tendsto (fun N ↦ (sgbmJointMeasure (σ N) hm_in hm_out h_in h_out).real
      (Bad τ N ∪ Bad ε N)) atTop (nhds 0) := by
    have hsum : Tendsto (fun N ↦
        (sgbmJointMeasure (σ N) hm_in hm_out h_in h_out).real (Bad τ N) +
          (sgbmJointMeasure (σ N) hm_in hm_out h_in h_out).real (Bad ε N))
        atTop (nhds (0 + 0)) :=
      (hBad_lim τ ⟨hτ.1, hτ.2.le⟩).add (hBad_lim ε ⟨hε_pos, le_rfl⟩)
    rw [zero_add] at hsum
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ measureReal_nonneg) fun N ↦ measureReal_union_le (Bad τ N) (Bad ε N)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using tendsto_const_nhds.sub hBad_real)
    tendsto_const_nhds (fun N ↦ ?_) (fun _ ↦ measureReal_le_one)
  have hmE : MeasurableSet (E N) :=
    (MeasurableSet.of_discrete (s := {ω | P N ω})).preimage measurable_snd
  have hcompl := probReal_compl_eq_one_sub (μ := sgbmJointMeasure (σ N) hm_in hm_out h_in h_out) hmE
  have hmon := measureReal_mono (hE_compl_sub N)
    (measure_ne_top (sgbmJointMeasure (σ N) hm_in hm_out h_in h_out) (Bad τ N ∪ Bad ε N))
  have hle : 1 - (sgbmJointMeasure (σ N) hm_in hm_out h_in h_out).real (Bad τ N ∪ Bad ε N) ≤
      1 - (sgbmJointMeasure (σ N) hm_in hm_out h_in h_out).real (E N)ᶜ :=
    sub_le_sub_left hmon 1
  rw [hcompl] at hle
  linarith

private lemma unitAddTorus_fin1_volume_singleton_zero :
    (volume : Measure (UnitAddTorus (Fin 1))) {0} = 0 := by
  have hvol1 : (volume : Measure UnitAddCircle) {0} = 0 := by
    simp
  have hpi : ({0} : Set (UnitAddTorus (Fin 1))) =
      Set.univ.pi (fun _ ↦ ({0} : Set UnitAddCircle)) := by ext x; simp [funext_iff]
  have hhaar : (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
    simp [AddCircle.volume_eq_smul_haarAddCircle]
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle, hpi, Measure.pi_pi]
  simp [hhaar, hvol1]

/-- **Erratum (`main.tex:398, 424, 564`)**: Theorems 2.1 (`limitingDensity`) and 2.2
(`intervalMultiplicity`) hold without pointwise Fourier inversion at `0`. Modifying constant SBM
kernels `1 / 2` and `1 / 4` at `0` on `UnitAddTorus (Fin 1)` breaks both
`F(0) = ∑' z, realFourierCoeff F z` and `F(0) = realFourierCoeff F 0` while preserving all SGBM
hypotheses (`(24)`–`(25)`) and conclusions. -/
theorem errata_limitingDensity_no_fourier_inversion_at_zero :
    let F_in : UnitAddTorus (Fin 1) → ℝ := fun x ↦ if x = 0 then (0 : ℝ) else 1 / 2
    let F_out : UnitAddTorus (Fin 1) → ℝ := fun x ↦ if x = 0 then (0 : ℝ) else 1 / 4
    ∃ (hm_in : Measurable F_in) (hm_out : Measurable F_out)
      (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1)
      (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1),
      (∀ x, F_in (-x) = F_in x) ∧ (∀ x, F_out (-x) = F_out x) ∧
      0 < expectedDensity F_out ∧ expectedDensity F_out < expectedDensity F_in ∧
      F_in 0 ≠ realFourierCoeff F_in 0 ∧ F_out 0 ≠ realFourierCoeff F_out 0 ∧
      F_in 0 ≠ ∑' z : Fin 1 → ℤ, realFourierCoeff F_in z ∧
      F_out 0 ≠ ∑' z : Fin 1 → ℤ, realFourierCoeff F_out z ∧
      ∀ {k : ℕ} (hk : 2 ≤ k) (σ : ∀ N : ℕ, Fin (k * (N + 1)) → Fin k),
        (∀ N, IsBalancedAssignment (σ N)) →
        let _ : NeZero k := ⟨by omega⟩
        (∀ {B : Set ℝ}, MeasurableSet B → (0 : ℝ) ∉ closure B →
          limitingSpectralMeasure k F_in F_out (frontier B) = 0 →
          ∀ᵐ Ω ∂sgbmInfMeasure hm_in hm_out h_in h_out σ,
            Tendsto
              (fun N : ℕ ↦
                spectralMeasureN (adjMatrixOfEdges (Ω N).2)
                  (isHermitian_adjMatrixOfEdges (Ω N).2) B)
              atTop (nhds (limitingSpectralMeasure k F_in F_out B))) ∧
        (∃ ε > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) ε,
          TendstoAAS (fun N ↦ sgbmJointMeasure (σ N) hm_in hm_out h_in h_out) fun N ↦
            {p |
              let hA := isHermitian_adjMatrixOfEdges p.2
              let n := k * (N + 1)
              let lamStar := (expectedDensity F_in - expectedDensity F_out) / (k : ℝ) * (n : ℝ)
              (Finset.univ.filter fun i : Fin n ↦
                hA.eigenvalues i ∈
                  Set.Ioo (lamStar - τ * (n : ℝ)) (lamStar + τ * (n : ℝ))).card = k - 1 ∧
              ∀ i : Fin n,
                hA.eigenvalues i ∉
                  Set.Ioo (lamStar - τ * (n : ℝ)) (lamStar + τ * (n : ℝ)) →
                ε * (n : ℝ) ≤ |hA.eigenvalues i - lamStar|}) := by
  intro F_in F_out
  have hs0 : MeasurableSet ({(0 : UnitAddTorus (Fin 1))}) := isClosed_singleton.measurableSet
  have hm_in : Measurable F_in :=
    Measurable.ite (show MeasurableSet {x : UnitAddTorus (Fin 1) | x = 0} from hs0)
      measurable_const measurable_const
  have hm_out : Measurable F_out :=
    Measurable.ite (show MeasurableSet {x : UnitAddTorus (Fin 1) | x = 0} from hs0)
      measurable_const measurable_const
  have h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by dsimp [F_in]; split_ifs <;> norm_num
  have h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by dsimp [F_out]; split_ifs <;> norm_num
  have hev_in : ∀ x, F_in (-x) = F_in x := fun x ↦ by simp [F_in, neg_eq_zero]
  have hev_out : ∀ x, F_out (-x) = F_out x := fun x ↦ by simp [F_out, neg_eq_zero]
  have hae_const : ∀ (c : ℝ),
      (fun x : UnitAddTorus (Fin 1) ↦ if x = 0 then (0 : ℝ) else c) =ᵐ[volume]
        fun _ ↦ c := fun c ↦
    ae_iff.mpr (measure_mono_null (fun x hx ↦ by
      by_contra h0
      exact hx (ite_eq_right_iff.mpr fun h ↦ absurd h h0))
      unitAddTorus_fin1_volume_singleton_zero)
  have h_fc : ∀ (f : UnitAddTorus (Fin 1) → ℝ) (c : ℝ),
      (f =ᵐ[volume] fun _ ↦ c) →
      (∀ z : Fin 1 → ℤ, realFourierCoeff f z = if z = 0 then c else 0) ∧
        expectedDensity f = c := fun f c hfg ↦ by
    refine ⟨fun z ↦ ?_, ?_⟩
    · rw [realFourierCoeff_def, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
        integral_congr_ae (hfg.mono fun x hx ↦ by rw [hx]),
        ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, ← realFourierCoeff_def,
        realFourierCoeff_const_eq_ite 1 c z]
    · rw [expectedDensity_def, integral_congr_ae hfg, ← expectedDensity_def, expectedDensity_const]
  obtain ⟨hfc_in, hden_in⟩ := h_fc F_in (1 / 2) (hae_const (1 / 2))
  obtain ⟨hfc_out, hden_out⟩ := h_fc F_out (1 / 4) (hae_const (1 / 4))
  refine ⟨hm_in, hm_out, h_in, h_out, hev_in, hev_out, by linarith, by linarith,
    by rw [hfc_in]; simp [F_in], by rw [hfc_out]; simp [F_out],
    by simp_rw [hfc_in, tsum_ite_eq]; simp [F_in],
    by simp_rw [hfc_out, tsum_ite_eq]; simp [F_out], fun {k} hk σ hσ ↦ ?_⟩
  have h24 : ∀ z : Fin 1 → ℤ,
      realFourierCoeff F_in z + ((k - 1 : ℕ) : ℝ) * realFourierCoeff F_out z ≠
        expectedDensity F_in - expectedDensity F_out := fun z ↦ by
    simp_rw [hfc_in, hfc_out, hden_in, hden_out]
    simpa only [realFourierCoeff_const_eq_ite, expectedDensity_const] using
      sbm_cond_24 hk (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 2 : ℝ) ≠ 1 / 4) z
  have h25 : ∀ z : Fin 1 → ℤ, z ≠ 0 →
      realFourierCoeff F_in z - realFourierCoeff F_out z ≠
        expectedDensity F_in - expectedDensity F_out := fun z hz ↦ by
    simp_rw [hfc_in, hfc_out, hden_in, hden_out]
    simpa only [realFourierCoeff_const_eq_ite, expectedDensity_const] using
      sbm_cond_25 (by norm_num : (1 / 2 : ℝ) ≠ 1 / 4) hz
  exact ⟨fun {B} hBm hB0 hBfr ↦
      limitingDensity hk hm_in hm_out h_in h_out hev_in hev_out σ hσ hBm hB0 hBfr,
    intervalMultiplicity hk hm_in hm_out h_in h_out hev_in hev_out σ hσ
      (by linarith) (by linarith) h24 h25⟩

end IntervalMultiplicity

end Papers.arxiv_2508_00893
