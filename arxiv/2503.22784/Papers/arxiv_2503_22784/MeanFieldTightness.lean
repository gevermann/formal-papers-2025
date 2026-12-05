module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amaury Lambert, Emmanuel Schertzer, Yannic
   Wenzel, "Geometry and stability of species complexes: larger species speciate less often",
   arXiv:2503.22784 (v3), https://arxiv.org/abs/2503.22784. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.22784/README.md.
-/

public import PaperLib.Probability.SkorokhodSpace.Convergence
public import Papers.arxiv_2503_22784.DynkinStopping
public import Papers.arxiv_2503_22784.MeanFieldQuadVar

import Mathlib.Topology.UniformSpace.Compact
import TauCeti.Probability.Martingale.CountableStopping
import TauCeti.Probability.Process.StoppingApproximation

/-!
# Aldous–Rebolledo Stopping-Time Estimates and Unconditional Skorokhod Tightness

Establishes the Aldous–Rebolledo stopping-time second-moment increment bounds for both the
compensated Dynkin martingale and the full empirical partition frequency process, and proves
unconditional Skorokhod $J_1$ tightness of the empirical partition frequency and genetic proximity
processes across all $L \ge 1$ for arbitrary initial probability laws. All results depend only on
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2503.22784».abs_kolmogorovPartitionDrift_le`,
  `Papers.«arxiv-2503.22784».aldous_rebolledo_empiricalFreqMartingale_le`,
  `Papers.«arxiv-2503.22784».abs_stopped_empiricalFreqDrift_sub_le`,
  `Papers.«arxiv-2503.22784».aldous_rebolledo_empiricalFreqProcess_le`.
* `Papers.«arxiv-2503.22784».isTightMeasureSet_empiricalFreqSkorokhod`,
  `Papers.«arxiv-2503.22784».isTightMeasureSet_empiricalFreqSkorokhod_of_hasDerivAt`,
  `Papers.«arxiv-2503.22784».isTightMeasureSet_empiricalProximitySkorokhod`.

## Source correspondence

- `main.tex` (`arXiv:2503.22784v3`):
  - SI Section `\label{chap:master_eq_part}` (lines 1574–1606): Lemma `\ref{CorConvSub}`
    (`aldous_rebolledo_empiricalFreqMartingale_le`, `aldous_rebolledo_empiricalFreqProcess_le`,
    `isTightMeasureSet_empiricalFreqSkorokhod`, `isTightMeasureSet_empiricalProximitySkorokhod`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped ENNReal Matrix NNReal Uniformity

namespace Papers.arxiv_2503_22784

/-! ### 1. Aldous–Rebolledo Stopping-Time Bounds and Unconditional Skorokhod Tightness -/

section AldousRebolledoAndTightness

/-- Uniform bound on `|kolmogorovPartitionDrift μ M h η π|` for any simplex vector `η`. -/
theorem abs_kolmogorovPartitionDrift_le {N : ℕ} {μ C_h : ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    {h : ℝ → ℝ} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x ∧ h x ≤ C_h)
    {η : EuclideanSpace ℝ (AllelicPartition N)} (hη : (∀ π, 0 ≤ η π) ∧ ∑ π, η π = 1)
    (π : AllelicPartition N) :
    |kolmogorovPartitionDrift μ M h η π| ≤
      (N : ℝ) * μ + (∑ i : Fin N, ∑ j : Fin N, M i j) * C_h := by
  let Q := partitionRateMatrix μ M h (fun p ↦ η p)
  let R : ℝ := (N : ℝ) * μ + (∑ i : Fin N, ∑ j : Fin N, M i j) * C_h
  have hQ : Q.IsMarkovGenerator :=
    isMarkovGenerator_partitionRateMatrix_of_simplex hμ hM (fun x hx ↦ (hh x hx).1) hη.1 hη.2
  have hdep (π' : AllelicPartition N) : Matrix.departureRate Q π' ≤ R :=
    departureRate_partitionRateMatrix_le hμ hM hh hη.1 hη.2 π'
  have hentry (π' : AllelicPartition N) : |Q π' π| ≤ R := by
    by_cases hne : π' = π
    · subst hne
      have hdiag : Q π' π' = -Matrix.departureRate Q π' := by
        rw [Matrix.departureRate_def]
        have hrow := hQ.row_sum π'
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ π')] at hrow
        linarith
      have hdep_nn : 0 ≤ Matrix.departureRate Q π' :=
        Finset.sum_nonneg fun π'' hπ'' ↦ hQ.offDiag (Finset.ne_of_mem_erase hπ'').symm
      rw [hdiag, abs_neg, abs_of_nonneg hdep_nn]; exact hdep π'
    · rw [abs_of_nonneg (hQ.offDiag hne)]
      exact (Finset.single_le_sum (fun π'' hπ'' ↦ hQ.offDiag (Finset.ne_of_mem_erase hπ'').symm)
        (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ π⟩)).trans (hdep π')
  rw [kolmogorovPartitionDrift_apply]
  calc |∑ π' : AllelicPartition N, η π' * Q π' π|
      ≤ ∑ π' : AllelicPartition N, |η π' * Q π' π| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ π' : AllelicPartition N, η π' * |Q π' π| := Finset.sum_congr rfl fun π' _ ↦ by
        rw [abs_mul, abs_of_nonneg (hη.1 π')]
    _ ≤ ∑ π' : AllelicPartition N, η π' * R := Finset.sum_le_sum fun π' _ ↦
        mul_le_mul_of_nonneg_left (hentry π') (hη.1 π')
    _ = R := by rw [← Finset.sum_mul, hη.2, one_mul]

/-- **Aldous–Rebolledo martingale increment bound**: for any bounded `ctmcFiltration`-stopping
times `S ≤ S' ≤ S + δ` with `S' ≤ T`,
`𝔼[(M^L_π(S') - M^L_π(S))^2] ≤ δ * B_N * τ_max / L`. -/
theorem aldous_rebolledo_empiricalFreqMartingale_le {N L : ℕ} (hL : 0 < L)
    (ν : LocusPartitions N L → ℝ) (hν_nn : ∀ σ, 0 ≤ ν σ) (hν_sum : ∑ σ, ν σ = 1)
    {μ C_h : ℝ} {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} (hμ : 0 ≤ μ)
    (hM : ∀ i j, 0 ≤ M i j) (hh : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x ∧ h x ≤ C_h)
    (hh_bdd : BddAbove ((fun x ↦ |h x|) '' Set.Icc (0 : ℝ) 1))
    (π : AllelicPartition N) {T δ : ℝ≥0} {S S' : LocusSample N L → WithTop ℝ≥0}
    (hS : IsStoppingTime (ctmcFiltration (Fintype.card (LocusPartitions N L))) S)
    (hS' : IsStoppingTime (ctmcFiltration (Fintype.card (LocusPartitions N L))) S')
    (hS_le : ∀ ω, S ω ≤ S' ω) (hS'_le : ∀ ω, S' ω ≤ (T : WithTop ℝ≥0))
    (hδ : ∀ ω, S' ω ≤ S ω + (δ : WithTop ℝ≥0)) :
    ∫ ω, (stoppedValue (empiricalFreqMartingale μ M h π) S' ω -
          stoppedValue (empiricalFreqMartingale μ M h π) S ω) ^ 2
        ∂(locusMeasure ν hν_nn hν_sum μ M h hμ hM (fun x hx ↦ (hh x hx).1) hh_bdd) ≤
      (δ : ℝ) * ((Nat.bell N : ℝ) *
        ((N : ℝ) * μ + (∑ i : Fin N, ∑ j : Fin N, M i j) * C_h)) / L := by
  let P := locusMeasure ν hν_nn hν_sum μ M h hμ hM (fun x hx ↦ (hh x hx).1) hh_bdd
  let C : ℝ := ((Nat.bell N : ℝ) * ((N : ℝ) * μ + (∑ i : Fin N, ∑ j : Fin N, M i j) * C_h)) / L
  have hC_nn : 0 ≤ C := by
    have hCh : 0 ≤ C_h := (hh 0 ⟨le_rfl, zero_le_one⟩).1.trans (hh 0 ⟨le_rfl, zero_le_one⟩).2
    have hM_nn : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, M i j :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hM _ _
    positivity
  have hQ_eq : empiricalFreqQuadVar (N := N) (L := L) μ M h π =
      dynkinQuadVar (locusJumpRate μ M h) (fun σ ↦ empiricalPartitionFreq σ π) :=
    funext fun t ↦ funext fun ω ↦ empiricalFreqQuadVar_def μ M h π t ω
  have hM_eq : empiricalFreqMartingale (N := N) (L := L) μ M h π =
      dynkinMartingale (locusJumpRate μ M h) (fun σ ↦ empiricalPartitionFreq σ π) :=
    funext fun t ↦ funext fun ω ↦ empiricalFreqMartingale_def μ M h π t ω
  have hint : Integrable (fun ω ↦
      stoppedValue (empiricalFreqQuadVar μ M h π) S' ω -
        stoppedValue (empiricalFreqQuadVar μ M h π) S ω) P := by
    dsimp only [P]; rw [locusMeasure_def, hQ_eq]
    exact (integrable_stoppedValue_dynkinMartingale_sub_sq ν hν_nn hν_sum
      (locusJumpRate μ M h) (hasNonnegOffDiag_locusJumpRate hμ hM (fun x hx ↦ (hh x hx).1))
      (canonicalLocusUnifRate_pos N L μ M h)
      (sum_erase_locusJumpRate_le_canonicalLocusUnifRate hμ hM (fun x hx ↦ (hh x hx).1) hh_bdd)
      (fun σ ↦ empiricalPartitionFreq σ π) hS hS' hS_le hS'_le).2
  calc ∫ ω, (stoppedValue (empiricalFreqMartingale μ M h π) S' ω -
          stoppedValue (empiricalFreqMartingale μ M h π) S ω) ^ 2 ∂P
      = ∫ ω, (stoppedValue (empiricalFreqQuadVar μ M h π) S' ω -
          stoppedValue (empiricalFreqQuadVar μ M h π) S ω) ∂P := by
        dsimp only [P]; rw [locusMeasure_def, hM_eq, hQ_eq]
        exact integral_sq_stoppedValue_dynkinMartingale_sub_eq _ _ _ _ _ _ _ _ hS hS' hS_le hS'_le
    _ ≤ ∫ _ω, ((δ : ℝ) * C) ∂P :=
        integral_mono hint (integrable_const _) fun ω ↦ by
          rw [hQ_eq]
          exact stoppedValue_dynkinQuadVar_sub_le (locusJumpRate μ M h)
            (fun σ ↦ empiricalPartitionFreq σ π) hC_nn
            (hasNonnegOffDiag_locusJumpRate hμ hM (fun x hx ↦ (hh x hx).1))
            (fun σ ↦ locusQuadVarIntegrand_le_bell hL hμ hM hh σ π) hS_le hS'_le hδ ω
    _ = (δ : ℝ) * ((Nat.bell N : ℝ) *
          ((N : ℝ) * μ + (∑ i : Fin N, ∑ j : Fin N, M i j) * C_h)) / L := by
        simp [P, C, mul_div_assoc]

/-- Pathwise bound on the stopped finite-variation drift increment over `[S(ω), S'(ω)]`. -/
theorem abs_stopped_empiricalFreqDrift_sub_le {N L : ℕ} (hL : 0 < L) {μ C_h : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x ∧ h x ≤ C_h) (π : AllelicPartition N)
    {T δ : ℝ≥0} {S S' : LocusSample N L → WithTop ℝ≥0} (hS_le : ∀ ω, S ω ≤ S' ω)
    (hS'_le : ∀ ω, S' ω ≤ (T : WithTop ℝ≥0)) (hδ : ∀ ω, S' ω ≤ S ω + (δ : WithTop ℝ≥0))
    (ω : LocusSample N L) :
    |∫ u in ((S ω).untopA : ℝ)..((S' ω).untopA : ℝ),
        kolmogorovPartitionDrift μ M h (empiricalFreqProcess N L u.toNNReal ω) π| ≤
      (δ : ℝ) * ((N : ℝ) * μ + (∑ i : Fin N, ∑ j : Fin N, M i j) * C_h) := by
  let R : ℝ := (N : ℝ) * μ + (∑ i : Fin N, ∑ j : Fin N, M i j) * C_h
  have hCh : 0 ≤ C_h := (hh 0 ⟨le_rfl, zero_le_one⟩).1.trans (hh 0 ⟨le_rfl, zero_le_one⟩).2
  have hR_nn : 0 ≤ R := add_nonneg (mul_nonneg (Nat.cast_nonneg N) hμ)
    (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hM _ _) hCh)
  have hle : ((S ω).untopA : ℝ) ≤ ((S' ω).untopA : ℝ) :=
    NNReal.coe_le_coe.mpr (untopA_mono_of_le_coe (hS_le ω) (hS'_le ω))
  have hsub := coe_untopA_sub_le_of_le_add (hS_le ω) (hδ ω) (hS'_le ω)
  rw [intervalIntegral.integral_of_le hle]
  have : IsFiniteMeasure (volume.restrict (Ioc ((S ω).untopA : ℝ) ((S' ω).untopA : ℝ))) :=
    ⟨by simp⟩
  calc |∫ u in Ioc ((S ω).untopA : ℝ) ((S' ω).untopA : ℝ),
          kolmogorovPartitionDrift μ M h (empiricalFreqProcess N L u.toNNReal ω) π|
      = ‖∫ u in Ioc ((S ω).untopA : ℝ) ((S' ω).untopA : ℝ),
          kolmogorovPartitionDrift μ M h (empiricalFreqProcess N L u.toNNReal ω) π‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ R * (volume.restrict (Ioc ((S ω).untopA : ℝ) ((S' ω).untopA : ℝ))).real Set.univ :=
        norm_integral_le_of_norm_le_const (Eventually.of_forall fun u ↦ by
          rw [Real.norm_eq_abs, empiricalFreqProcess_def]
          exact abs_kolmogorovPartitionDrift_le hμ hM hh
            (empiricalFreqVec_mem_simplex hL (locusProcess N L u.toNNReal ω)) π)
    _ = (((S' ω).untopA : ℝ) - ((S ω).untopA : ℝ)) * R := by
        simp [Real.volume_real_Ioc_of_le hle, mul_comm]
    _ ≤ (δ : ℝ) * R := mul_le_mul_of_nonneg_right hsub hR_nn

private lemma stronglyMeasurable_stoppedValue_ctmcPath_comp {S : Type*} [Fintype S] (g : S → ℝ)
    {T : ℝ≥0} {ρ : CtmcSample (Fintype.card S) → WithTop ℝ≥0}
    (hρ_st : IsStoppingTime (ctmcFiltration (Fintype.card S)) ρ)
    (hρ_le : ∀ ω, ρ ω ≤ (T : WithTop ℝ≥0)) :
    StronglyMeasurable (stoppedValue (fun t ω ↦ g (ctmcPath S t ω)) ρ) := by
  let ℱ := ctmcFiltration (Fintype.card S)
  have hsa : StronglyAdapted ℱ (fun t ω ↦ g (ctmcPath S t ω)) := fun t ↦
    stronglyMeasurable_ctmcPath_comp g t
  have hceil_le (n : ℕ) (ω : CtmcSample (Fintype.card S)) :
      TauCeti.dyadicCeilTime n (ρ ω) ≤ ((T + 1 : ℝ≥0) : WithTop ℝ≥0) :=
    (TauCeti.monotone_dyadicCeilTime n (hρ_le ω)).trans ((TauCeti.dyadicCeilTime_lt n T).le.trans
      (WithTop.coe_le_coe.mpr (add_le_add_right
        (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))) T)))
  refine stronglyMeasurable_of_tendsto atTop (fun n ↦ ?_) (tendsto_pi_nhds.mpr fun ω ↦
    TauCeti.tendsto_stoppedValue_dyadicCeilTime (fun t ω' ↦ g (ctmcPath S t ω')) ρ ω
      (ne_top_of_le_ne_top WithTop.coe_ne_top (hρ_le ω))
      (continuousWithinAt_Ioi_iff_Ici.mp ((isCadlag_comp_ctmcPath g ω).isRightContinuous _)))
  refine Measurable.stronglyMeasurable fun s hs ↦ ?_
  let σ : CtmcSample (Fintype.card S) → WithTop ℝ≥0 := fun ω ↦ TauCeti.dyadicCeilTime n (ρ ω)
  let R : Set ℝ≥0 := WithTop.untopA '' Set.range σ
  have hR_count : R.Countable := (TauCeti.countable_range_dyadicCeilTime ρ n).image _
  have hσ_ne_top (ω : CtmcSample (Fintype.card S)) : σ ω ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top (hceil_le n ω)
  have hpre : (stoppedValue (fun t ω ↦ g (ctmcPath S t ω)) σ) ⁻¹' s =
      ⋃ t ∈ R, ({ω | (σ ω).untopA = t} ∩ (fun ω ↦ g (ctmcPath S t ω)) ⁻¹' s) := by
    ext ω
    simp only [Set.mem_preimage, stoppedValue, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun hω ↦ ⟨(σ ω).untopA, ⟨σ ω, ⟨ω, rfl⟩, rfl⟩, rfl, hω⟩,
      fun ⟨_, _, ht, hω⟩ ↦ ht ▸ hω⟩
  rw [hpre]
  refine MeasurableSet.biUnion hR_count fun t _ ↦ MeasurableSet.inter ?_ ?_
  · have h_eq_set : {ω | (σ ω).untopA = t} =
        {ω | σ ω ≤ (t : WithTop ℝ≥0)} \ {ω | σ ω < (t : WithTop ℝ≥0)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
      obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp (hσ_ne_top ω)
      rw [← hx]
      have hx_untop : (x : WithTop ℝ≥0).untopA = x := rfl
      rw [hx_untop, WithTop.coe_le_coe, WithTop.coe_lt_coe]
      exact ⟨fun h ↦ h ▸ ⟨le_rfl, lt_irrefl _⟩, fun ⟨h1, h2⟩ ↦ le_antisymm h1 (not_lt.mp h2)⟩
    have h_lt_set : {ω | σ ω < (t : WithTop ℝ≥0)} =
        ⋃ (q : ℚ) (_ : (0 : ℝ) ≤ q ∧ (q : ℝ) < t),
          {ω | σ ω ≤ ((Real.toNNReal q : ℝ≥0) : WithTop ℝ≥0)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp (hσ_ne_top ω)
      rw [← hx]
      simp only [WithTop.coe_lt_coe, WithTop.coe_le_coe]
      constructor
      · intro hxt
        obtain ⟨q, hxq, hqt⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr hxt)
        have hq0 : (0 : ℝ) ≤ q := le_trans x.coe_nonneg hxq.le
        refine ⟨q, ⟨hq0, hqt⟩, ?_⟩
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0]
        exact hxq.le
      · rintro ⟨q, ⟨hq0, hqt⟩, hxq⟩
        rw [← NNReal.coe_lt_coe]
        refine lt_of_le_of_lt ?_ hqt
        simpa [Real.coe_toNNReal _ hq0] using NNReal.coe_le_coe.mpr hxq
    rw [h_eq_set, h_lt_set]
    refine MeasurableSet.diff ((ℱ.le t) _ ((hρ_st.dyadicCeilTime n) t)) ?_
    refine MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦ ?_
    exact (ℱ.le (Real.toNNReal q)) _ ((hρ_st.dyadicCeilTime n) (Real.toNNReal q))
  · exact ((hsa t).mono (ℱ.le t)).measurable hs

/-- **Aldous–Rebolledo total increment bound**: for any bounded `ctmcFiltration`-stopping times
`S ≤ S' ≤ S + δ` with `S' ≤ T`,
`𝔼[(X^L_π(S') - X^L_π(S))^2] ≤ 2 δ B_N τ_max / L + 2 (δ τ_max)^2`. -/
theorem aldous_rebolledo_empiricalFreqProcess_le {N L : ℕ} (hL : 0 < L)
    (ν : LocusPartitions N L → ℝ) (hν_nn : ∀ σ, 0 ≤ ν σ) (hν_sum : ∑ σ, ν σ = 1)
    {μ C_h : ℝ} {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} (hμ : 0 ≤ μ)
    (hM : ∀ i j, 0 ≤ M i j) (hh : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x ∧ h x ≤ C_h)
    (hh_bdd : BddAbove ((fun x ↦ |h x|) '' Set.Icc (0 : ℝ) 1))
    (π : AllelicPartition N) {T δ : ℝ≥0} {S S' : LocusSample N L → WithTop ℝ≥0}
    (hS : IsStoppingTime (ctmcFiltration (Fintype.card (LocusPartitions N L))) S)
    (hS' : IsStoppingTime (ctmcFiltration (Fintype.card (LocusPartitions N L))) S')
    (hS_le : ∀ ω, S ω ≤ S' ω) (hS'_le : ∀ ω, S' ω ≤ (T : WithTop ℝ≥0))
    (hδ : ∀ ω, S' ω ≤ S ω + (δ : WithTop ℝ≥0)) :
    ∫ ω, (stoppedValue (fun t ω' ↦ empiricalFreqProcess N L t ω' π) S' ω -
          stoppedValue (fun t ω' ↦ empiricalFreqProcess N L t ω' π) S ω) ^ 2
        ∂(locusMeasure ν hν_nn hν_sum μ M h hμ hM (fun x hx ↦ (hh x hx).1) hh_bdd) ≤
      2 * ((δ : ℝ) * ((Nat.bell N : ℝ) *
          ((N : ℝ) * μ + (∑ i : Fin N, ∑ j : Fin N, M i j) * C_h)) / L) +
        2 * ((δ : ℝ) * ((N : ℝ) * μ + (∑ i : Fin N, ∑ j : Fin N, M i j) * C_h)) ^ 2 := by
  let P := locusMeasure ν hν_nn hν_sum μ M h hμ hM (fun x hx ↦ (hh x hx).1) hh_bdd
  let R : ℝ := (N : ℝ) * μ + (∑ i : Fin N, ∑ j : Fin N, M i j) * C_h
  have hS_leT : ∀ ω, S ω ≤ (T : WithTop ℝ≥0) := fun ω ↦ (hS_le ω).trans (hS'_le ω)
  have hX_eq : (fun t ω' ↦ empiricalFreqProcess N L t ω' π) =
      fun t ω ↦ empiricalPartitionFreq (ctmcPath (LocusPartitions N L) t ω) π :=
    funext fun t ↦ funext fun ω ↦ by rw [empiricalFreqProcess_apply, locusProcess_def]
  have hX_int : Integrable (fun ω ↦
      (stoppedValue (fun t ω' ↦ empiricalFreqProcess N L t ω' π) S' ω -
        stoppedValue (fun t ω' ↦ empiricalFreqProcess N L t ω' π) S ω) ^ 2) P := by
    have hsm1 := stronglyMeasurable_stoppedValue_ctmcPath_comp
      (fun σ : LocusPartitions N L ↦ empiricalPartitionFreq σ π) hS' hS'_le
    have hsm0 := stronglyMeasurable_stoppedValue_ctmcPath_comp
      (fun σ : LocusPartitions N L ↦ empiricalPartitionFreq σ π) hS hS_leT
    refine (integrable_const (1 : ℝ)).mono' (by
      rw [hX_eq]; exact ((hsm1.sub hsm0).pow 2).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have ha := empiricalPartitionFreq_mem_Icc (locusProcess N L (S' ω).untopA ω) π
    have hb := empiricalPartitionFreq_mem_Icc (locusProcess N L (S ω).untopA ω) π
    have hab : |stoppedValue (fun t ω' ↦ empiricalFreqProcess N L t ω' π) S' ω -
        stoppedValue (fun t ω' ↦ empiricalFreqProcess N L t ω' π) S ω| ≤ 1 := by
      rw [stoppedValue, stoppedValue, empiricalFreqProcess_apply,
        empiricalFreqProcess_apply, abs_le]
      constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) hab 2
  have hM_eq : empiricalFreqMartingale (N := N) (L := L) μ M h π =
      dynkinMartingale (locusJumpRate μ M h) (fun σ ↦ empiricalPartitionFreq σ π) :=
    funext fun t ↦ funext fun ω ↦ empiricalFreqMartingale_def μ M h π t ω
  have hM_int : Integrable (fun ω ↦
      (stoppedValue (empiricalFreqMartingale μ M h π) S' ω -
        stoppedValue (empiricalFreqMartingale μ M h π) S ω) ^ 2) P := by
    dsimp only [P]; rw [locusMeasure_def, hM_eq]
    exact (integrable_stoppedValue_dynkinMartingale_sub_sq ν hν_nn hν_sum
      (locusJumpRate μ M h) (hasNonnegOffDiag_locusJumpRate hμ hM (fun x hx ↦ (hh x hx).1))
      (canonicalLocusUnifRate_pos N L μ M h)
      (sum_erase_locusJumpRate_le_canonicalLocusUnifRate hμ hM (fun x hx ↦ (hh x hx).1) hh_bdd)
      (fun σ ↦ empiricalPartitionFreq σ π) hS hS' hS_le hS'_le).1
  have hpt (ω : LocusSample N L) :
      (stoppedValue (fun t ω' ↦ empiricalFreqProcess N L t ω' π) S' ω -
        stoppedValue (fun t ω' ↦ empiricalFreqProcess N L t ω' π) S ω) ^ 2 ≤
      2 * (stoppedValue (empiricalFreqMartingale μ M h π) S' ω -
        stoppedValue (empiricalFreqMartingale μ M h π) S ω) ^ 2 + 2 * ((δ : ℝ) * R) ^ 2 := by
    let D : ℝ := ∫ u in ((S ω).untopA : ℝ)..((S' ω).untopA : ℝ),
      kolmogorovPartitionDrift μ M h (empiricalFreqProcess N L u.toNNReal ω) π
    have hsplit : stoppedValue (fun t ω' ↦ empiricalFreqProcess N L t ω' π) S' ω -
        stoppedValue (fun t ω' ↦ empiricalFreqProcess N L t ω' π) S ω =
        (stoppedValue (empiricalFreqMartingale μ M h π) S' ω -
          stoppedValue (empiricalFreqMartingale μ M h π) S ω) + D := by
      have hsub := dynkinMartingale_sub (locusJumpRate μ M h)
        (fun σ ↦ empiricalPartitionFreq σ π) (S ω).untopA (S' ω).untopA ω
      have hD_eq : D = ∫ u in ((S ω).untopA : ℝ)..((S' ω).untopA : ℝ),
          ProbabilityTheory.jumpGenerator (locusJumpRate μ M h)
            (fun σ ↦ empiricalPartitionFreq σ π) (ctmcPath (LocusPartitions N L) u.toNNReal ω) :=
        intervalIntegral.integral_congr fun u _ ↦ by
          rw [kolmogorovPartitionDrift_def, empiricalFreqProcess_def, empiricalFreqVec_def,
            locusProcess_def]
          exact (locusGenerator_empiricalPartitionFreq_eq_kolmogorovDrift μ M h _ π).symm
      simp only [stoppedValue, empiricalFreqProcess_apply, locusProcess_def,
        empiricalFreqMartingale_def, hD_eq]
      rw [hsub]; ring
    have hD_le : D ^ 2 ≤ ((δ : ℝ) * R) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_stopped_empiricalFreqDrift_sub_le hL hμ hM hh π hS_le hS'_le hδ ω) 2
    rw [hsplit]
    nlinarith [sq_nonneg ((stoppedValue (empiricalFreqMartingale μ M h π) S' ω -
      stoppedValue (empiricalFreqMartingale μ M h π) S ω) - D)]
  calc ∫ ω, (stoppedValue (fun t ω' ↦ empiricalFreqProcess N L t ω' π) S' ω -
          stoppedValue (fun t ω' ↦ empiricalFreqProcess N L t ω' π) S ω) ^ 2 ∂P
      ≤ ∫ ω, (2 * (stoppedValue (empiricalFreqMartingale μ M h π) S' ω -
          stoppedValue (empiricalFreqMartingale μ M h π) S ω) ^ 2 + 2 * ((δ : ℝ) * R) ^ 2) ∂P :=
        integral_mono hX_int ((hM_int.const_mul 2).add (integrable_const _)) hpt
    _ = 2 * (∫ ω, (stoppedValue (empiricalFreqMartingale μ M h π) S' ω -
          stoppedValue (empiricalFreqMartingale μ M h π) S ω) ^ 2 ∂P) +
            2 * ((δ : ℝ) * R) ^ 2 := by
        rw [integral_add (hM_int.const_mul 2) (integrable_const _), integral_const_mul]
        simp [P]
    _ ≤ 2 * ((δ : ℝ) * ((Nat.bell N : ℝ) * R) / L) + 2 * ((δ : ℝ) * R) ^ 2 :=
        add_le_add_left (mul_le_mul_of_nonneg_left
          (aldous_rebolledo_empiricalFreqMartingale_le hL ν hν_nn hν_sum hμ hM hh hh_bdd π
            hS hS' hS_le hS'_le hδ) (by norm_num)) _

private lemma isCompact_probSimplex (N : ℕ) :
    IsCompact {η : EuclideanSpace ℝ (AllelicPartition N) | (∀ π, 0 ≤ η π) ∧ ∑ π, η π = 1} := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨?_, Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (AllelicPartition N))
    |>.mpr ⟨1, fun η hη ↦ ?_⟩⟩
  · have h1 : IsClosed {η : EuclideanSpace ℝ (AllelicPartition N) | ∀ π, 0 ≤ η π} := by
      rw [show {η : EuclideanSpace ℝ (AllelicPartition N) | ∀ π, 0 ≤ η π} =
          ⋂ π : AllelicPartition N, {η | 0 ≤ η π} by ext η; simp]
      exact isClosed_iInter fun π ↦
        isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) π).continuous
    have h2 : IsClosed {η : EuclideanSpace ℝ (AllelicPartition N) | ∑ π, η π = 1} :=
      isClosed_eq (continuous_finsetSum _ fun π _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) π).continuous)
        continuous_const
    exact h1.inter h2
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_one_of_mem_simplex hη

private lemma exists_mem_Ico_of_strictMono {a : ℕ → ℕ} (ha : StrictMono a) {n : ℕ}
    (hn : a 0 ≤ n) : ∃ k : ℕ, a k ≤ n ∧ n < a (k + 1) := by
  classical
  have hex : ∃ m : ℕ, n < a m := ⟨n + 1, lt_of_lt_of_le (Nat.lt_succ_self n) (ha.id_le (n + 1))⟩
  let m := Nat.find hex
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦
    not_lt_of_ge hn (h0 ▸ Nat.find_spec hex)
  refine ⟨m - 1, ?_, ?_⟩
  · by_contra! hlt
    exact Nat.find_min hex (Nat.sub_lt hm_pos zero_lt_one) hlt
  · rw [Nat.sub_add_cancel hm_pos]; exact Nat.find_spec hex

/-- **Unconditional Skorokhod $J_1$ tightness** of the empirical partition frequency process
family `{X^L}_{L ≥ 1}` for arbitrary initial probability distributions `ν_L` on `𝒫_N^L`. -/
theorem isTightMeasureSet_empiricalFreqSkorokhod {N : ℕ} {μ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    {h : ℝ → ℝ} {K_h : ℝ≥0} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hh_lip : LipschitzOnWith K_h h (Set.Icc (0 : ℝ) 1))
    (ν : (L : {L : ℕ // 0 < L}) → LocusPartitions N L.1 → ℝ)
    (hν_nn : ∀ L σ, 0 ≤ ν L σ) (hν_sum : ∀ L, ∑ σ, ν L σ = 1) :
    IsTightMeasureSet (Set.range fun L : {L : ℕ // 0 < L} ↦
      (locusMeasure (ν L) (hν_nn L) (hν_sum L) μ M h hμ hM hh_nn
        (bddAbove_abs_image_Icc_of_lipschitzOnWith hh_lip)).map
        (empiricalFreqSkorokhod N L.1)) := by
  classical
  let E := EuclideanSpace ℝ (AllelicPartition N)
  let S_Δ : Set E := {η | (∀ π, 0 ≤ η π) ∧ ∑ π, η π = 1}
  have hh_bdd := bddAbove_abs_image_Icc_of_lipschitzOnWith hh_lip
  let C_h : ℝ := sSup ((fun x ↦ |h x|) '' Set.Icc (0 : ℝ) 1)
  have hh : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x ∧ h x ≤ C_h := fun x hx ↦
    ⟨hh_nn x hx, (le_abs_self (h x)).trans (le_csSup hh_bdd ⟨x, hx, rfl⟩)⟩
  obtain ⟨L_drift, hLip0⟩ :=
    exists_lipschitzOnWith_kolmogorovDrift_partitionRateMatrix μ M hh_lip
  have hLip : LipschitzOnWith L_drift (kolmogorovPartitionDrift μ M h) S_Δ := by
    rw [show kolmogorovPartitionDrift μ M h =
      Matrix.kolmogorovDrift (fun ξ ↦ partitionRateMatrix μ M h (fun π ↦ ξ π)) from
      funext (kolmogorovPartitionDrift_def μ M h)]
    exact hLip0
  let Φ : S_Δ → SkorokhodSpace E := fun η ↦ SkorokhodSpace.ofContinuous
    ⟨fun t : ℝ≥0 ↦ kolmogorovSimplexFlow μ M h η.1 (t : ℝ),
      continuous_kolmogorovSimplexFlow_nnreal hμ hM hh_nn hLip η.2⟩
  have hΦ_cont : Continuous Φ := by
    rw [continuous_iff_continuousAt]
    intro η₀
    refine SkorokhodSpace.tendsto_of_uniformOn_Iic fun T r hr ↦ ?_
    let δ : ℝ := r / Real.exp ((L_drift : ℝ) * (T : ℝ))
    have hδ_pos : 0 < δ := div_pos hr (Real.exp_pos _)
    filter_upwards [Metric.ball_mem_nhds η₀ hδ_pos] with η hη t ht
    dsimp only [Φ]
    rw [SkorokhodSpace.ofContinuous_apply, SkorokhodSpace.ofContinuous_apply, dist_eq_norm]
    have hle := norm_kolmogorovSimplexFlow_sub_le hμ hM hh_nn hLip η.2 η₀.2 t.2
    have hexp : Real.exp ((L_drift : ℝ) * (t : ℝ)) ≤ Real.exp ((L_drift : ℝ) * (T : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht)
        (NNReal.coe_nonneg L_drift))
    have hd : ‖η.1 - η₀.1‖ < δ := by
      simpa only [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] using hη
    calc ‖kolmogorovSimplexFlow μ M h η.1 (t : ℝ) - kolmogorovSimplexFlow μ M h η₀.1 (t : ℝ)‖
        ≤ ‖η.1 - η₀.1‖ * Real.exp ((L_drift : ℝ) * (t : ℝ)) := hle
      _ ≤ ‖η.1 - η₀.1‖ * Real.exp ((L_drift : ℝ) * (T : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
      _ < δ * Real.exp ((L_drift : ℝ) * (T : ℝ)) :=
          mul_lt_mul_of_pos_right hd (Real.exp_pos _)
      _ = r := div_mul_cancel₀ r (Real.exp_pos _).ne'
  have : CompactSpace S_Δ := isCompact_iff_compactSpace.mp (isCompact_probSimplex N)
  let K₀ : Set (SkorokhodSpace E) := Set.range Φ
  have hK₀ : IsCompact K₀ := isCompact_range hΦ_cont
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  let η : ℝ≥0∞ := min ε 1
  have hη_pos : 0 < η := lt_min hε zero_lt_one
  have hη_half_pos : 0 < η / 2 := ENNReal.div_pos hη_pos.ne' (by norm_num)
  have hsingle_ex (L : {L : ℕ // 0 < L}) :
      ∃ K_L : Set (SkorokhodSpace E), IsCompact K_L ∧
        ((locusMeasure (ν L) (hν_nn L) (hν_sum L) μ M h hμ hM hh_nn hh_bdd).map
          (empiricalFreqSkorokhod N L.1)) K_Lᶜ ≤ η / 2 := by
    have ht := isTightMeasureSet_singleton_ctmcSkorokhodPath (ν L) (hν_nn L) (hν_sum L)
      (locusJumpRate μ M h) (hasNonnegOffDiag_locusJumpRate hμ hM hh_nn)
      (canonicalLocusUnifRate_pos N L.1 μ M h)
      (sum_erase_locusJumpRate_le_canonicalLocusUnifRate hμ hM hh_nn hh_bdd) empiricalFreqVec
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at ht
    obtain ⟨K_L, hK_L, hmeas⟩ := ht (η / 2) hη_half_pos
    have hSk_eq : empiricalFreqSkorokhod N L.1 =
        ctmcSkorokhodPath (S := LocusPartitions N L.1) empiricalFreqVec :=
      funext (empiricalFreqSkorokhod_def N L.1)
    exact ⟨K_L, hK_L, by rw [locusMeasure_def, hSk_eq]; exact hmeas _ rfl⟩
  choose K_single hK_single_comp hK_single_meas using hsingle_ex
  let K_single' (L : ℕ) : Set (SkorokhodSpace E) :=
    if hL : 0 < L then K_single ⟨L, hL⟩ else ∅
  have hK_single'_comp (L : ℕ) : IsCompact (K_single' L) := by
    dsimp only [K_single']; split_ifs with hL
    · exact hK_single_comp ⟨L, hL⟩
    · exact isCompact_empty
  have hthresh_ex (k : ℕ) :
      ∃ N_k : ℕ, 1 ≤ N_k ∧ ∀ (L : {L : ℕ // 0 < L}), N_k ≤ L.1 →
        locusMeasure (ν L) (hν_nn L) (hν_sum L) μ M h hμ hM hh_nn hh_bdd
          {ω : LocusSample N L.1 | ∃ t ≤ ((k + 1 : ℕ) : ℝ≥0),
            (1 / ((k : ℝ) + 1)) ≤ dist (empiricalFreqProcess N L.1 t ω)
              (kolmogorovSimplexFlow μ M h (empiricalFreqProcess N L.1 0 ω) (t : ℝ))} ≤
        η / 2 := by
    let T_k : ℝ≥0 := ((k + 1 : ℕ) : ℝ≥0)
    let r_k : ℝ := 1 / ((k : ℝ) + 1)
    have hr_k : 0 < r_k := by positivity
    let C_k : ℝ :=
      (1 + (L_drift : ℝ) * (T_k : ℝ) * Real.exp ((L_drift : ℝ) * (T_k : ℝ))) ^ 2 *
        (4 * (T_k : ℝ) * ((Nat.bell N : ℝ) ^ 2 *
          ((N : ℝ) * μ + (∑ i : Fin N, ∑ j : Fin N, M i j) * C_h))) / r_k ^ 2
    have htend : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (C_k / (m : ℝ))) atTop (𝓝 0) := by
      have hreal : Tendsto (fun m : ℕ ↦ C_k / (m : ℝ)) atTop (𝓝 0) := by
        have h0 : Tendsto (fun m : ℕ ↦ C_k * (m : ℝ)⁻¹) atTop (𝓝 (C_k * 0)) :=
          (tendsto_const_nhds (x := C_k)).mul
            ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop)
        simpa only [mul_zero, ← div_eq_mul_inv] using h0
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds hη_half_pos))
    refine ⟨max 1 M₀, le_max_left _ _, fun L hL_ge ↦ ?_⟩
    have htail := measure_exists_dist_empiricalFreqProcess_flow_ge_le L.2 (ν L) (hν_nn L)
      (hν_sum L) hμ hM hh hh_bdd hLip T_k hr_k
    have hEq : (1 + (L_drift : ℝ) * (T_k : ℝ) * Real.exp ((L_drift : ℝ) * (T_k : ℝ))) ^ 2 *
        (4 * (T_k : ℝ) * ((Nat.bell N : ℝ) ^ 2 *
          ((N : ℝ) * μ + (∑ i : Fin N, ∑ j : Fin N, M i j) * C_h)) / (L.1 : ℝ)) / r_k ^ 2 =
        C_k / (L.1 : ℝ) := by dsimp only [C_k]; ring
    rw [hEq] at htail
    exact htail.trans (hM₀ L.1 ((le_max_right 1 M₀).trans hL_ge)).le
  choose N_k hN_k_pos hN_k_bound using hthresh_ex
  let L_seq : ℕ → ℕ := Nat.rec (N_k 0) fun k prev ↦ max (prev + 1) (N_k (k + 1))
  have hL_strictMono : StrictMono L_seq :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hL_ge_Nk (k : ℕ) : N_k k ≤ L_seq k := by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  let A (k : ℕ) : Set (SkorokhodSpace E) :=
    {x | ∃ ξ : S_Δ, ∀ t ≤ ((k + 1 : ℕ) : ℝ≥0), dist (x t) (Φ ξ t) ≤ 1 / ((k : ℝ) + 1)}
  let B (k : ℕ) : Set (SkorokhodSpace E) := closure (A k)
  let K : Set (SkorokhodSpace E) :=
    K₀ ∪ (⋃ L ∈ Finset.range (L_seq 0), K_single' L) ∪
      ⋃ k : ℕ, ⋃ L ∈ Finset.Ico (L_seq k) (L_seq (k + 1)), (K_single' L ∩ B k)
  have hK_compact : IsCompact K := by
    rw [isCompact_iff_finite_subcover]
    intro ι U hU_open hU_cover
    obtain ⟨F₀, hF₀⟩ := hK₀.elim_finite_subcover U hU_open
      ((subset_union_left.trans subset_union_left).trans hU_cover)
    let V : Set (SkorokhodSpace E) := ⋃ i ∈ F₀, U i
    have hV_open : IsOpen V := isOpen_biUnion fun i _ ↦ hU_open i
    have hV_nhds : V ∈ 𝓝ˢ K₀ := hV_open.mem_nhdsSet.mpr hF₀
    obtain ⟨U_u, hU_u, hball_sub⟩ :=
      (hK₀.nhdsSet_basis_uniformity (Filter.basis_sets _)).mem_iff.mp hV_nhds
    obtain ⟨W, hW_u, hW_symm, hWW⟩ := comp_symm_mem_uniformity_sets hU_u
    obtain ⟨m, _, hm_sub⟩ := SkorokhodSpace.uniformity_hasBasis_nat.mem_iff.mp hW_u
    have hB_sub (k : ℕ) (hk : m + 1 ≤ k) : B k ⊆ V := by
      intro z hz
      obtain ⟨x, hxW, hxA⟩ := mem_closure_iff_nhds.mp hz (SetRel.ball W z)
        (SetRel.ball_mem_nhds z hW_u)
      obtain ⟨ξ, hξ⟩ := hxA
      have hzx : (z, x) ∈ W := hW_symm.symm x z (SetRel.mem_ball.mp hxW)
      have hxy : (x, Φ ξ) ∈ W := hm_sub ⟨OrderIso.refl ℝ≥0, by
        rw [SkorokhodSpace.skorokhodCostAt_lt_iff]
        refine ⟨by rw [SkorokhodSpace.timeDistortion_refl]; positivity, ?_⟩
        have hle : SkorokhodSpace.distSupAt x (Φ ξ) (OrderIso.refl ℝ≥0) (m : ℝ≥0) ≤
            1 / ((k : ℝ) + 1) :=
          SkorokhodSpace.distSupAt_le fun t ht ↦ by
            rw [OrderIso.refl_apply]
            exact hξ t (ht.trans (by exact_mod_cast (by omega : m ≤ k + 1)))
        exact hle.trans_lt (one_div_lt_one_div_of_lt (by positivity)
          (by exact_mod_cast (by omega : m + 1 < k + 1)))⟩
      have hzy : (z, Φ ξ) ∈ U_u := hWW (SetRel.mem_comp.mpr ⟨x, hzx, hxy⟩)
      exact hball_sub (Set.mem_iUnion₂.mpr ⟨Φ ξ, ⟨ξ, rfl⟩, SetRel.mem_ball.mpr hzy⟩)
    let K_rem : Set (SkorokhodSpace E) :=
      (⋃ L ∈ Finset.range (L_seq 0), K_single' L) ∪
        ⋃ k ∈ Finset.range (m + 1), ⋃ L ∈ Finset.Ico (L_seq k) (L_seq (k + 1)),
          (K_single' L ∩ B k)
    have hK_rem_comp : IsCompact K_rem :=
      (Finset.isCompact_biUnion _ fun L _ ↦ hK_single'_comp L).union
        (Finset.isCompact_biUnion _ fun k _ ↦
          Finset.isCompact_biUnion _ fun L _ ↦ (hK_single'_comp L).inter_right isClosed_closure)
    have hK_rem_sub : K_rem ⊆ K := by
      intro z hz
      rcases hz with hz1 | hz2
      · exact Or.inl (Or.inr hz1)
      · rcases Set.mem_iUnion₂.mp hz2 with ⟨k, _, hz2'⟩
        exact Or.inr (Set.mem_iUnion.mpr ⟨k, hz2'⟩)
    obtain ⟨F₁, hF₁⟩ := hK_rem_comp.elim_finite_subcover U hU_open (hK_rem_sub.trans hU_cover)
    refine ⟨F₀ ∪ F₁, fun z hz ↦ ?_⟩
    rcases hz with (hz0 | hz1) | hz2
    · obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.mp (hF₀ hz0)
      exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_union_left F₁ hi, hzi⟩
    · obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.mp (hF₁ (Or.inl hz1))
      exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_union_right F₀ hi, hzi⟩
    · rcases Set.mem_iUnion.mp hz2 with ⟨k, hk_mem⟩
      rcases lt_or_ge k (m + 1) with hk_lt | hk_ge
      · have hmem : z ∈ K_rem :=
          Or.inr (Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk_lt, hk_mem⟩)
        obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.mp (hF₁ hmem)
        exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_union_right F₀ hi, hzi⟩
      · rcases Set.mem_iUnion₂.mp hk_mem with ⟨_, _, _, hzB⟩
        obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.mp (hB_sub k hk_ge hzB)
        exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_union_left F₁ hi, hzi⟩
  refine ⟨K, hK_compact, ?_⟩
  rintro _ ⟨L, rfl⟩
  let μ_L := locusMeasure (ν L) (hν_nn L) (hν_sum L) μ M h hμ hM hh_nn hh_bdd
  let P_L := μ_L.map (empiricalFreqSkorokhod N L.1)
  have hsingle_L : P_L (K_single' L.1)ᶜ ≤ η / 2 := by
    have heq : K_single' L.1 = K_single L := by
      dsimp only [K_single']; split_ifs with hL
      · rfl
      · exact absurd L.2 hL
    rw [heq]; exact hK_single_meas L
  rcases lt_or_ge L.1 (L_seq 0) with hL_lt | hL_ge
  · have hsub : K_single' L.1 ⊆ K := fun z hz ↦
      Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨L.1, Finset.mem_range.mpr hL_lt, hz⟩))
    exact (measure_mono (Set.compl_subset_compl.mpr hsub)).trans
      (hsingle_L.trans ((ENNReal.half_le_self).trans (min_le_left ε 1)))
  · obtain ⟨k, hk_lo, hk_hi⟩ := exists_mem_Ico_of_strictMono hL_strictMono hL_ge
    have hsub : K_single' L.1 ∩ B k ⊆ K := fun z hz ↦
      Or.inr (Set.mem_iUnion.mpr ⟨k,
        Set.mem_iUnion₂.mpr ⟨L.1, Finset.mem_Ico.mpr ⟨hk_lo, hk_hi⟩, hz⟩⟩)
    have hcompl_sub : Kᶜ ⊆ (K_single' L.1)ᶜ ∪ (B k)ᶜ := by
      rw [← Set.compl_inter]; exact Set.compl_subset_compl.mpr hsub
    have hB_meas : P_L (B k)ᶜ ≤ η / 2 := by
      rw [Measure.map_apply_of_aemeasurable
        (aemeasurable_empiricalFreqSkorokhod _ _ _ _ _ _ _ _ _ _)
        isClosed_closure.measurableSet.compl]
      have hpre_sub : empiricalFreqSkorokhod N L.1 ⁻¹' (B k)ᶜ ⊆
          {ω : LocusSample N L.1 | ∃ t ≤ ((k + 1 : ℕ) : ℝ≥0),
            (1 / ((k : ℝ) + 1)) ≤ dist (empiricalFreqProcess N L.1 t ω)
              (kolmogorovSimplexFlow μ M h (empiricalFreqProcess N L.1 0 ω) (t : ℝ))} := by
        intro ω hω
        have hnotA : empiricalFreqSkorokhod N L.1 ω ∉ A k := fun hA ↦ hω (subset_closure hA)
        by_contra hall
        rw [Set.mem_ofPred] at hall
        push Not at hall
        have hmem0 : empiricalFreqProcess N L.1 0 ω ∈ S_Δ := by
          rw [empiricalFreqProcess_def]
          exact empiricalFreqVec_mem_simplex L.2 (locusProcess N L.1 0 ω)
        exact hnotA ⟨⟨empiricalFreqProcess N L.1 0 ω, hmem0⟩, fun t ht ↦ by
          dsimp only [Φ]
          rw [empiricalFreqSkorokhod_apply, SkorokhodSpace.ofContinuous_apply]
          exact (hall t ht).le⟩
      exact (measure_mono hpre_sub).trans (hN_k_bound k L ((hL_ge_Nk k).trans hk_lo))
    calc P_L Kᶜ ≤ P_L ((K_single' L.1)ᶜ ∪ (B k)ᶜ) := measure_mono hcompl_sub
      _ ≤ P_L (K_single' L.1)ᶜ + P_L (B k)ᶜ := measure_union_le _ _
      _ ≤ η / 2 + η / 2 := add_le_add hsingle_L hB_meas
      _ = η := ENNReal.add_halves η
      _ ≤ ε := min_le_left ε 1

/-- Unconditional Skorokhod $J_1$ tightness of the empirical partition frequency process family
under a $C^1$ (bounded-derivative) feedback function `h`. -/
theorem isTightMeasureSet_empiricalFreqSkorokhod_of_hasDerivAt {N : ℕ} {μ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h h' : ℝ → ℝ} {C : ℝ} (hμ : 0 ≤ μ)
    (hM : ∀ i j, 0 ≤ M i j) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hh_deriv : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h (h' x) x)
    (hh'_bdd : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖h' x‖ ≤ C)
    (hh_bdd : BddAbove ((fun x ↦ |h x|) '' Set.Icc (0 : ℝ) 1))
    (ν : (L : {L : ℕ // 0 < L}) → LocusPartitions N L.1 → ℝ)
    (hν_nn : ∀ L σ, 0 ≤ ν L σ) (hν_sum : ∀ L, ∑ σ, ν L σ = 1) :
    IsTightMeasureSet (Set.range fun L : {L : ℕ // 0 < L} ↦
      (locusMeasure (ν L) (hν_nn L) (hν_sum L) μ M h hμ hM hh_nn hh_bdd).map
        (empiricalFreqSkorokhod N L.1)) := by
  have hh_lip : LipschitzOnWith (Real.toNNReal (max C 0)) h (Set.Icc (0 : ℝ) 1) :=
    Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (𝕜 := ℝ) (convex_Icc 0 1)
      (fun x hx ↦ (hh_deriv x hx).hasDerivWithinAt) fun x hx ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right C 0)]
        exact (hh'_bdd x hx).trans (le_max_left C 0)
  exact isTightMeasureSet_empiricalFreqSkorokhod hμ hM hh_nn hh_lip ν hν_nn hν_sum

/-- **Unconditional Skorokhod $J_1$ tightness** of the empirical genetic proximity process family
`{P^L}_{L ≥ 1}` in `SkorokhodSpace (Fin N → Fin N → ℝ)` for arbitrary initial distributions. -/
theorem isTightMeasureSet_empiricalProximitySkorokhod {N : ℕ} {μ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} {K_h : ℝ≥0} (hμ : 0 ≤ μ)
    (hM : ∀ i j, 0 ≤ M i j) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hh_lip : LipschitzOnWith K_h h (Set.Icc (0 : ℝ) 1))
    (ν : (L : {L : ℕ // 0 < L}) → LocusPartitions N L.1 → ℝ)
    (hν_nn : ∀ L σ, 0 ≤ ν L σ) (hν_sum : ∀ L, ∑ σ, ν L σ = 1) :
    IsTightMeasureSet (Set.range fun L : {L : ℕ // 0 < L} ↦
      (locusMeasure (ν L) (hν_nn L) (hν_sum L) μ M h hμ hM hh_nn
        (bddAbove_abs_image_Icc_of_lipschitzOnWith hh_lip)).map
        (empiricalProximitySkorokhod N L.1)) := by
  have htight := isTightMeasureSet_empiricalFreqSkorokhod hμ hM hh_nn hh_lip ν hν_nn hν_sum
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight ⊢
  intro ε hε
  obtain ⟨K, hK, hK_meas⟩ := htight ε hε
  let φ := SkorokhodSpace.mapCLM (blockProbCLM N)
  have hφ_cont : Continuous φ := SkorokhodSpace.continuous_mapCLM (blockProbCLM N)
  refine ⟨closure (φ '' K), (hK.image hφ_cont).closure, ?_⟩
  rintro _ ⟨L, rfl⟩
  let μ_L := locusMeasure (ν L) (hν_nn L) (hν_sum L) μ M h hμ hM hh_nn
    (bddAbove_abs_image_Icc_of_lipschitzOnWith hh_lip)
  have hcomp : empiricalProximitySkorokhod N L.1 = φ ∘ empiricalFreqSkorokhod N L.1 := by
    ext ω t i j; exact congrFun (congrFun (congrArg (fun x ↦ x t)
      (empiricalProximitySkorokhod_eq_mapCLM N L.1 ω)) i) j
  have hopen_pre : MeasurableSet (φ ⁻¹' (closure (φ '' K))ᶜ) :=
    (isClosed_closure.isOpen_compl.preimage hφ_cont).measurableSet
  have hsub : φ ⁻¹' (closure (φ '' K))ᶜ ⊆ Kᶜ := fun x hx hxK ↦
    hx (subset_closure ⟨x, hxK, rfl⟩)
  calc (μ_L.map (empiricalProximitySkorokhod N L.1)) (closure (φ '' K))ᶜ
      = μ_L (empiricalProximitySkorokhod N L.1 ⁻¹' (closure (φ '' K))ᶜ) :=
        Measure.map_apply_of_aemeasurable
          (aemeasurable_empiricalProximitySkorokhod _ _ _ _ _ _ _ _ _ _)
          isClosed_closure.measurableSet.compl
    _ = μ_L (empiricalFreqSkorokhod N L.1 ⁻¹' (φ ⁻¹' (closure (φ '' K))ᶜ)) := by
        rw [hcomp]; rfl
    _ = (μ_L.map (empiricalFreqSkorokhod N L.1)) (φ ⁻¹' (closure (φ '' K))ᶜ) :=
        (Measure.map_apply_of_aemeasurable
          (aemeasurable_empiricalFreqSkorokhod _ _ _ _ _ _ _ _ _ _) hopen_pre).symm
    _ ≤ (μ_L.map (empiricalFreqSkorokhod N L.1)) Kᶜ := measure_mono hsub
    _ ≤ ε := hK_meas _ ⟨L, rfl⟩

end AldousRebolledoAndTightness

end Papers.arxiv_2503_22784
