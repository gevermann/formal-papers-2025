module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renaud Leplaideur, "On the speed of
   convergence of the pressure function at zero temperature", arXiv:2501.10932,
   https://arxiv.org/abs/2501.10932. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10932.AubryComponents
public import Papers.arxiv_2501_10932.ZeroPotentialEigenmeasure
public import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleGibbs
public import PaperLib.Dynamics.ThermodynamicFormalism.ZeroTempGap.CalibratedSubaction
public import PaperLib.Dynamics.Ergodic.OccupationWeakConvergence

import Mathlib.Dynamics.Ergodic.Conservative

/-!
# Mather Set and Mañé's Calibrated Subaction Representation (`arXiv:2501.10932`)

Formalizes the Mather set $\mathcal{M}_a$, its nonemptiness and inclusion $\mathcal{M}_a \subseteq
\Omega$, Mañé's representation of calibrated subactions (`lem-mane`, Section 2.2), and constancy of
calibrated subactions on irreducible components of $\Omega$ (`coro-V(sigma)`):
- `maximizingMeasures`, `matherSet`, `maximizingMeasures_nonempty`, `matherSet_nonempty`.
- `matherSet_subset_aubrySet` (Section 1.2, line 286).
- Lemma `lem-mane` (`calibratedSubaction_le`, `calibratedSubaction_eq_sSup_matherSet`,
  `calibratedSubaction_eq_sSup_aubrySet`, Section 2.2, lines 642–645).
- Corollary `coro-V(sigma)` (`calibratedSubaction_const_on_irreducibleComponent`, lines 647–660).
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2501_10932

section MatherSet

variable {ι : Type*}

/-- The set $\mathcal{M}_{\max}(A)$ of $\sigma$-invariant Borel probability measures maximizing
$\int A \, d\mu = m(A)$ (Section 1.2, lines 265–268). -/
@[expose] def maximizingMeasures [Fintype ι] [MeasurableSpace ι]
    (T : ι → ι → Prop) (A : Dynamics.OneSidedMarkovSpace T → ℝ) :
    Set (ProbabilityMeasure (Dynamics.OneSidedMarkovSpace T)) :=
  {μ | MeasurePreserving (Dynamics.oneSidedMarkovShift T)
         (μ : Measure (Dynamics.OneSidedMarkovSpace T))
         (μ : Measure (Dynamics.OneSidedMarkovSpace T)) ∧
       ∫ x, A x ∂(μ : Measure (Dynamics.OneSidedMarkovSpace T)) =
         Dynamics.maxErgodicAverage T A}

lemma maximizingMeasures_def [Fintype ι] [MeasurableSpace ι]
    (T : ι → ι → Prop) (A : Dynamics.OneSidedMarkovSpace T → ℝ) :
    maximizingMeasures T A =
      {μ : ProbabilityMeasure (Dynamics.OneSidedMarkovSpace T) |
        MeasurePreserving (Dynamics.oneSidedMarkovShift T)
          (μ : Measure (Dynamics.OneSidedMarkovSpace T))
          (μ : Measure (Dynamics.OneSidedMarkovSpace T)) ∧
        ∫ x, A x ∂(μ : Measure (Dynamics.OneSidedMarkovSpace T)) =
          Dynamics.maxErgodicAverage T A} := rfl

/-- The Mather set $\mathcal{M}_a = \bigcup_{\mu \in \mathcal{M}_{\max}(A)} \mathrm{supp}(\mu)$
(Section 1.2, lines 241, 280, 286). -/
@[expose] def matherSet [Fintype ι] [MeasurableSpace ι] [TopologicalSpace ι]
    (T : ι → ι → Prop) (A : Dynamics.OneSidedMarkovSpace T → ℝ) :
    Set (Dynamics.OneSidedMarkovSpace T) :=
  ⋃ μ ∈ maximizingMeasures T A,
    (μ : Measure (Dynamics.OneSidedMarkovSpace T)).support

lemma matherSet_def [Fintype ι] [MeasurableSpace ι] [TopologicalSpace ι]
    (T : ι → ι → Prop) (A : Dynamics.OneSidedMarkovSpace T → ℝ) :
    matherSet T A =
      ⋃ μ ∈ maximizingMeasures T A,
        (μ : Measure (Dynamics.OneSidedMarkovSpace T)).support := rfl

private lemma probabilityMeasure_eq_of_forall_integral_eq [Finite ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop}
    {ν₁ ν₂ : ProbabilityMeasure (Dynamics.OneSidedMarkovSpace T)}
    (h : ∀ f : Dynamics.OneSidedMarkovSpace T →ᵇ ℝ,
      ∫ z, f z ∂(ν₁ : Measure _) = ∫ z, f z ∂(ν₂ : Measure _)) :
    ν₁ = ν₂ := by
  have inst₁ : IsFiniteMeasure (ν₁ : Measure (Dynamics.OneSidedMarkovSpace T)) := inferInstance
  have inst₂ : IsFiniteMeasure (ν₂ : Measure (Dynamics.OneSidedMarkovSpace T)) := inferInstance
  have htop₁ (S : Set (Dynamics.OneSidedMarkovSpace T)) : (ν₁ : Measure _) S ≠ ⊤ :=
    ((measure_mono (Set.subset_univ S)).trans_lt inst₁.measure_univ_lt_top).ne
  have htop₂ (S : Set (Dynamics.OneSidedMarkovSpace T)) : (ν₂ : Measure _) S ≠ ⊤ :=
    ((measure_mono (Set.subset_univ S)).trans_lt inst₂.measure_univ_lt_top).ne
  refine Subtype.ext (Measure.ext_of_generateFrom_of_iUnion
    (C := Dynamics.oneSidedCylinders T)
    (B := fun _ : ℕ ↦ Dynamics.oneSidedCylinder T Fin.elim0)
    Dynamics.generateFrom_oneSidedCylinders
    (Dynamics.isPiSystem_oneSidedCylinders T)
    (by ext x; simp)
    (fun _ ↦ ⟨0, Fin.elim0, rfl⟩)
    (fun _ ↦ htop₁ _)
    (fun S hS ↦ ?_))
  obtain ⟨n, w, rfl⟩ := hS
  have hC_clopen : IsClopen (Dynamics.oneSidedCylinder T w) := by
    rw [show Dynamics.oneSidedCylinder T w =
      ⋂ j : Fin n, (fun x : Dynamics.OneSidedMarkovSpace T ↦ x.1 j.1) ⁻¹' {w j} by
      ext x; simp [Dynamics.oneSidedCylinder_def]]
    exact isClopen_iInter_of_finite fun j ↦
      ⟨(isClosed_discrete {w j}).preimage ((continuous_apply j.1).comp continuous_subtype_val),
       (isOpen_discrete {w j}).preimage ((continuous_apply j.1).comp continuous_subtype_val)⟩
  let fC : Dynamics.OneSidedMarkovSpace T →ᵇ ℝ :=
    BoundedContinuousFunction.indicator _ hC_clopen
  have hfC := h fC
  simp only [fC, BoundedContinuousFunction.indicator_apply,
    integral_indicator_one hC_clopen.1.measurableSet, measureReal_def] at hfC
  exact (ENNReal.toReal_eq_toReal_iff' (htop₁ _) (htop₂ _)).mp hfC

private lemma kolmogorovSinaiEntropy_oneSided_le_log_card [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} {μ : Measure (Dynamics.OneSidedMarkovSpace T)}
    [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (Dynamics.oneSidedMarkovShift T) μ μ) :
    (MeasureTheory.kolmogorovSinaiEntropy (Dynamics.oneSidedMarkovShift T) μ).toReal ≤
      Real.log (Fintype.card ι) := by
  classical
  rw [Dynamics.kolmogorovSinaiEntropy_oneSidedMarkovShift_eq_dynamical hμ,
    ENNReal.toReal_ofReal (MeasureTheory.dynamicalPartitionEntropy_nonneg _ _)]
  let P := Dynamics.oneSidedAtomPartition T
  have hP_meas : ∀ A ∈ P.parts, MeasurableSet A :=
    fun _ ↦ Dynamics.measurableSet_of_mem_oneSidedAtomPartition T
  have hcard_le : P.parts.card ≤ Fintype.card ι := by
    have hsub : P.parts ⊆
        Finset.univ.image (fun a : ι ↦ {x : Dynamics.OneSidedMarkovSpace T | x.1 0 = a}) := by
      intro B hB
      dsimp [P] at hB
      rw [Dynamics.oneSidedAtomPartition_def, Finpartition.mem_ofFibers_parts] at hB
      obtain ⟨x, rfl⟩ := hB
      exact Finset.mem_image.mpr ⟨x.1 0, Finset.mem_univ _, rfl⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  have hP_pos : (0 : ℝ) < P.parts.card := by
    obtain ⟨x⟩ := Measure.nonempty_of_neZero μ
    have hmem : {z : Dynamics.OneSidedMarkovSpace T | z.1 0 = x.1 0} ∈ P.parts := by
      dsimp [P]
      rw [Dynamics.oneSidedAtomPartition_def, Finpartition.mem_ofFibers_parts]
      exact ⟨x, rfl⟩
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, hmem⟩)
  exact (hμ.dynamicalPartitionEntropy_le_partitionEntropy hP_meas).trans
    ((MeasureTheory.partitionEntropy_le_log_card hP_meas).trans
      (Real.log_le_log hP_pos (Nat.cast_le.mpr hcard_le)))

/-- Existence of at least one $A$-maximizing invariant probability measure
(Section 1.2, line 287). -/
theorem maximizingMeasures_nonempty [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} (hA : Dynamics.IsOneSidedHolder (1 / 2) A) :
    (maximizingMeasures T A).Nonempty := by
  let X := Dynamics.OneSidedMarkovSpace T
  let σ := Dynamics.oneSidedMarkovShift T
  have : Nonempty X := Dynamics.nonempty_oneSidedMarkovSpace_of_isPrimitive hprim
  have hρ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hρ1 : (1 / 2 : ℝ) < 1 := by norm_num
  let tSeq : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have ht_pos (k : ℕ) : 0 < tSeq k := by dsimp [tSeq]; positivity
  have hRPF (k : ℕ) :=
    Dynamics.ruelle_perronFrobenius_gibbs_of_isPrimitive hprim hρ0 hρ1 (hA.smul (tSeq k))
  let ν_meas (k : ℕ) : Measure X :=
    (hRPF k).choose_spec.choose_spec.choose_spec.choose
  have hRG (k : ℕ) : Dynamics.IsRuelleGibbsEquilibrium T (1 / 2) (tSeq k • A)
      (hRPF k).choose (hRPF k).choose_spec.choose
      (hRPF k).choose_spec.choose_spec.choose (ν_meas k)
      (hRPF k).choose_spec.choose_spec.choose_spec.choose_spec.choose :=
    (hRPF k).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  have hprob_k (k : ℕ) : IsProbabilityMeasure (ν_meas k) :=
    (hRG k).isProbabilityMeasure_nu
  have hmp_k (k : ℕ) : MeasurePreserving σ (ν_meas k) (ν_meas k) :=
    (hRG k).measurePreserving_oneSidedMarkovShift_nu
  have hfe_k (k : ℕ) : Dynamics.measureFreeEnergy σ (tSeq k • A) (ν_meas k) =
      Dynamics.sftTopologicalPressure T (tSeq k • A) :=
    (hRG k).measureFreeEnergy_eq_sftTopologicalPressure
  let μ_seq (k : ℕ) : ProbabilityMeasure X := ⟨ν_meas k, hprob_k k⟩
  obtain ⟨μ_lim, sub, hsub_mono, hlim⟩ := exists_weakLimit_probMeasure μ_seq
  refine ⟨μ_lim, ?_, ?_⟩
  · let μ_map : ProbabilityMeasure X :=
      ⟨(μ_lim : Measure X).map σ, ⟨by
        rw [Measure.map_apply (Dynamics.measurable_oneSidedMarkovShift T) .univ,
          Set.preimage_univ, measure_univ]⟩⟩
    have heq_prob : μ_map = μ_lim := by
      refine probabilityMeasure_eq_of_forall_integral_eq fun f ↦ ?_
      let fσ : X →ᵇ ℝ := f.compContinuous ⟨σ, Dynamics.continuous_oneSidedMarkovShift T⟩
      have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim fσ
      have h2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim f
      have hstep : ∀ n : ℕ,
          ∫ z, fσ z ∂(μ_seq (sub n) : Measure X) = ∫ z, f z ∂(μ_seq (sub n) : Measure X) := by
        intro n
        change ∫ z, f (σ z) ∂(ν_meas (sub n)) = ∫ z, f z ∂(ν_meas (sub n))
        rw [← integral_map (Dynamics.measurable_oneSidedMarkovShift T).aemeasurable
          f.continuous.aestronglyMeasurable, (hmp_k (sub n)).map_eq]
      have hlim_eq := tendsto_nhds_unique (h1.congr hstep) h2
      change ∫ z, f z ∂((μ_lim : Measure X).map σ) = ∫ z, f z ∂(μ_lim : Measure X)
      rw [integral_map (Dynamics.measurable_oneSidedMarkovShift T).aemeasurable
        f.continuous.aestronglyMeasurable]
      exact hlim_eq
    exact ⟨Dynamics.measurable_oneSidedMarkovShift T, congrArg Subtype.val heq_prob⟩
  · let fA : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨A, hA.continuous hρ1⟩
    have hfA_lim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim fA
    have ht_top : Tendsto (fun n : ℕ ↦ tSeq (sub n)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hsub_mono.tendsto_atTop).atTop_add tendsto_const_nhds
    have hP_lim : Tendsto (fun n : ℕ ↦
        Dynamics.sftTopologicalPressure T (tSeq (sub n) • A) / tSeq (sub n))
        atTop (𝓝 (Dynamics.maxErgodicAverage T A)) :=
      (Dynamics.tendsto_sftTopologicalPressure_div_atTop
        (Dynamics.abs_apply_le_oneSidedSupNorm hA)).comp ht_top
    have hint_diff (n : ℕ) :
        |(∫ z, A z ∂(μ_seq (sub n) : Measure X)) -
          Dynamics.sftTopologicalPressure T (tSeq (sub n) • A) / tSeq (sub n)| ≤
        Real.log (Fintype.card ι) / tSeq (sub n) := by
      let k := sub n
      have htk : 0 < tSeq k := ht_pos k
      have _ := hprob_k k
      have hfe := hfe_k k
      rw [Dynamics.measureFreeEnergy_def,
        show ∫ z, (tSeq k • A) z ∂(ν_meas k) = tSeq k * ∫ z, A z ∂(ν_meas k) by
          simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]] at hfe
      have hdiff : (∫ z, A z ∂(ν_meas k)) -
          Dynamics.sftTopologicalPressure T (tSeq k • A) / tSeq k =
          -((MeasureTheory.kolmogorovSinaiEntropy σ (ν_meas k)).toReal / tSeq k) := by
        rw [← hfe]; field_simp [htk.ne']; ring
      change |(∫ z, A z ∂(ν_meas k)) -
        Dynamics.sftTopologicalPressure T (tSeq k • A) / tSeq k| ≤ _
      rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg htk.le)]
      exact div_le_div_of_nonneg_right
        (kolmogorovSinaiEntropy_oneSided_le_log_card (hmp_k k)) htk.le
    have hzero_lim : Tendsto (fun n : ℕ ↦
        (∫ z, A z ∂(μ_seq (sub n) : Measure X)) -
          Dynamics.sftTopologicalPressure T (tSeq (sub n) • A) / tSeq (sub n))
        atTop (𝓝 0) :=
      squeeze_zero_norm
        (fun n ↦ Real.norm_eq_abs _ ▸ hint_diff n)
        ((tendsto_const_nhds (x := Real.log (Fintype.card ι))).div_atTop ht_top)
    have hA_tend : Tendsto (fun n : ℕ ↦ ∫ z, A z ∂(μ_seq (sub n) : Measure X))
        atTop (𝓝 (Dynamics.maxErgodicAverage T A)) := by
      simpa using hP_lim.add hzero_lim
    exact tendsto_nhds_unique hfA_lim hA_tend

/-- Nonemptiness of the Mather set $\mathcal{M}_a$ (Section 1.2, line 287). -/
theorem matherSet_nonempty [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} (hA : Dynamics.IsOneSidedHolder (1 / 2) A) :
    (matherSet T A).Nonempty := by
  obtain ⟨μ, hμ⟩ := maximizingMeasures_nonempty hprim hA
  have hsupp_ne : ((μ : Measure (Dynamics.OneSidedMarkovSpace T)).support).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have huniv0 : (μ : Measure (Dynamics.OneSidedMarkovSpace T)) Set.univ = 0 := by
      rw [show (Set.univ : Set (Dynamics.OneSidedMarkovSpace T)) =
        ((μ : Measure (Dynamics.OneSidedMarkovSpace T)).support)ᶜ by simp [hemp]]
      exact Measure.measure_compl_support
    have h1 : (μ : Measure (Dynamics.OneSidedMarkovSpace T)) Set.univ = 1 := measure_univ
    rw [huniv0] at h1; exact zero_ne_one h1
  obtain ⟨x, hx⟩ := hsupp_ne
  exact ⟨x, Set.mem_biUnion hμ hx⟩

/-- Inclusion $\mathcal{M}_a \subseteq \Omega$ of the Mather set into the Aubry set
(Section 1.2, line 286). -/
theorem matherSet_subset_aubrySet [Fintype ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop}
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} (hA : Dynamics.IsOneSidedHolder (1 / 2) A)
    (hA_nonpos : ∀ x, A x ≤ 0) (hmA : Dynamics.maxErgodicAverage T A = 0) :
    matherSet T A ⊆ aubrySet T A := by
  let X := Dynamics.OneSidedMarkovSpace T
  let σ := Dynamics.oneSidedMarkovShift T
  intro x hx
  rw [matherSet_def, Set.mem_iUnion₂] at hx
  obtain ⟨μ, ⟨hmp, hintA⟩, hx_supp⟩ := hx
  rw [hmA] at hintA
  have hA_ae0 : ∀ᵐ y ∂(μ : Measure X), A y = 0 := by
    have hnonneg : 0 ≤ᵐ[(μ : Measure X)] fun y ↦ -A y :=
      Eventually.of_forall fun y ↦ neg_nonneg.mpr (hA_nonpos y)
    have hint_neg : ∫ y, (-A y) ∂(μ : Measure X) = 0 := by rw [integral_neg, hintA, neg_zero]
    have hneg0 := (integral_eq_zero_iff_of_nonneg_ae hnonneg
      ((hA.integrable (by norm_num) (μ : Measure X)).neg)).mp hint_neg
    exact hneg0.mono fun y hy ↦ neg_eq_zero.mp hy
  have horb_ae0 : ∀ᵐ y ∂(μ : Measure X), ∀ k : ℕ, A (σ^[k] y) = 0 :=
    ae_all_iff.mpr fun k ↦ (hmp.quasiMeasurePreserving.iterate k).ae hA_ae0
  have hrec_n (n : ℕ) :
      ∃ (m : ℕ) (w : X),
        1 ≤ m ∧ σ^[m] w = x ∧
        sftDist x w ≤ (1 / 2 : ℝ) ^ (n + 1) ∧
        -(Dynamics.oneSidedHolderSeminorm (1 / 2) A * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) ≤
          birkhoffSum σ A m w := by
    let Bn : Set X := {y : X | Dynamics.OneSidedAgreesUpTo (n + 1) x y}
    have hBn_open : IsOpen Bn := isOpen_oneSidedAgreesUpTo (n + 1) x
    have hBn_ne : (μ : Measure X) Bn ≠ 0 := by
      intro h0
      exact Measure.notMem_support_iff.mpr
        (Filter.eventually_smallSets.mpr
          ⟨Bn, hBn_open.mem_nhds (fun _ _ ↦ rfl), fun _ hsub ↦ measure_mono_null hsub h0⟩)
        hx_supp
    have hcons := hmp.conservative.frequently_ae_mem_and_frequently_image_mem
      hBn_open.nullMeasurableSet hBn_ne
    obtain ⟨y, hy_all, hyBn, hy_freq⟩ := (horb_ae0.and_frequently hcons).exists
    obtain ⟨m, hmBn, hm1⟩ := (hy_freq.and_eventually (eventually_ge_atTop 1)).exists
    have hpref : Dynamics.IsOneSidedPrefix T m x (fun i : Fin m ↦ y.1 i.1) := by
      refine ⟨fun k _ ↦ y.2 k, fun _ ↦ ?_⟩
      have hy_end : y.1 m = x.1 0 := by
        rw [← zero_add m, ← Dynamics.oneSidedMarkovShift_iterate_val_apply T m y 0]
        exact (hmBn 0 (Nat.succ_pos n)).symm
      have hstep := y.2 (m - 1)
      rw [show m - 1 + 1 = m by omega, hy_end] at hstep; exact hstep
    let w := Dynamics.oneSidedPrefixCons (fun i : Fin m ↦ y.1 i.1) x hpref
    have hw_shift : σ^[m] w = x := Dynamics.oneSidedMarkovShift_iterate_oneSidedPrefixCons _ _ _
    have hwy_agree : Dynamics.OneSidedAgreesUpTo (m + (n + 1)) w y := by
      intro k hk
      by_cases hkm : k < m
      · exact Dynamics.oneSidedPrefixCons_val_of_lt _ _ _ hkm
      · have hge : m ≤ k := Nat.not_lt.mp hkm
        rw [Dynamics.oneSidedPrefixCons_val_of_ge _ _ _ hge]
        have ha := hmBn (k - m) (by omega)
        rw [Dynamics.oneSidedMarkovShift_iterate_val_apply, Nat.sub_add_cancel hge] at ha
        exact ha
    have hxw_agree : Dynamics.OneSidedAgreesUpTo (n + 1) x w :=
      fun k hk ↦ (hyBn k hk).trans (hwy_agree k (by omega)).symm
    have hdist : sftDist x w ≤ (1 / 2 : ℝ) ^ (n + 1) := by
      have hle := sftDist_le_pow_iff.mpr hxw_agree
      rwa [zpow_neg, zpow_natCast, ← inv_pow, ← one_div] at hle
    have hsum_y : birkhoffSum σ A m y = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hy_all k
    have hdistort := abs_birkhoffSum_sub_le_of_agreesUpTo_add hA hwy_agree
    rw [hsum_y, sub_zero] at hdistort
    exact ⟨m, w, hm1, hw_shift, hdist, (abs_le.mp hdistort).1⟩
  let mSeq : ℕ → ℕ := fun n ↦ (hrec_n n).choose
  let wSeq : ℕ → X := fun n ↦ (hrec_n n).choose_spec.choose
  have hdist_lim : Tendsto (fun n ↦ sftDist x (wSeq n)) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ sftDist_nonneg x (wSeq n))
      (fun n ↦ (hrec_n n).choose_spec.choose_spec.2.2.1) tendsto_half_pow_add_one
  have hbound_lim : Tendsto
      (fun n : ℕ ↦ Dynamics.oneSidedHolderSeminorm (1 / 2) A * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)))
      atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦
        Dynamics.oneSidedHolderSeminorm (1 / 2) A * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) =
        fun n : ℕ ↦ Dynamics.oneSidedHolderSeminorm (1 / 2) A * (1 / 2 : ℝ) ^ (n + 1) :=
      funext fun n ↦ by rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    rw [heq]; simpa using tendsto_const_nhds.mul tendsto_half_pow_add_one
  have h0_le : (0 : WithBot ℝ) ≤ manePotential T A x x :=
    manePotential_ge_of_frequently hA_nonpos hdist_lim
      (Eventually.of_forall fun n ↦ (hrec_n n).choose_spec.choose_spec.1)
      (Eventually.of_forall fun n ↦ (hrec_n n).choose_spec.choose_spec.2.1)
      fun δ hδ ↦ ((hbound_lim.eventually (gt_mem_nhds hδ)).mono fun n hn ↦ by
        have hsum := (hrec_n n).choose_spec.choose_spec.2.2.2
        linarith).frequently
  exact mem_aubrySet_iff.mpr (le_antisymm (manePotential_nonpos hA_nonpos x x) h0_le)

end MatherSet

section ManeRepresentation

variable {ι : Type*}

private lemma bddAbove_calibrated_subaction {T : ι → ι → Prop}
    {A V : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hA : Dynamics.IsOneSidedHolder (1 / 2) A) (hV : Dynamics.IsOneSidedHolder (1 / 2) V)
    (x : Dynamics.OneSidedMarkovSpace T) :
    BddAbove (Set.range fun z : Dynamics.OneSidedMarkovSpace T ↦
      ⨆ (_ : Dynamics.oneSidedMarkovShift T z = x), ((A z + V z : ℝ) : WithBot ℝ)) := by
  refine ⟨((Dynamics.oneSidedSupNorm A + Dynamics.oneSidedSupNorm V : ℝ) : WithBot ℝ), ?_⟩
  rintro _ ⟨z, rfl⟩; refine ciSup_le' fun _ ↦ WithBot.coe_le_coe.mpr ?_
  linarith [(abs_le.mp (Dynamics.abs_apply_le_oneSidedSupNorm hA z)).2,
    (abs_le.mp (Dynamics.abs_apply_le_oneSidedSupNorm hV z)).2]

/-- Upper bound $V(y) + S(y, x_0) \le V(x_0)$ for every calibrated subaction $V$ and
$y, x_0 \in X$ (Section 2.2, line 735). -/
theorem calibratedSubaction_le {T : ι → ι → Prop}
    {A V : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hA : Dynamics.IsOneSidedHolder (1 / 2) A)
    (hA_nonpos : ∀ x, A x ≤ 0)
    (hV : IsCalibratedSubaction T A V)
    (y x₀ : Dynamics.OneSidedMarkovSpace T) :
    ((V y : WithBot ℝ) + manePotential T A y x₀) ≤ (V x₀ : WithBot ℝ) := by
  cases hs : manePotential T A y x₀ with
  | bot => simp
  | coe s =>
    rw [← WithBot.coe_add, WithBot.coe_le_coe]
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    let CV := Dynamics.oneSidedHolderSeminorm (1 / 2) V
    have hCV_nn : 0 ≤ CV := Dynamics.oneSidedHolderSeminorm_nonneg (by norm_num) V
    let ε := (η / 2) / (CV + 1)
    have hε : 0 < ε := div_pos (by positivity) (by linarith)
    obtain ⟨n, z, hn1, hz_shift, hz_dist, hz_sum⟩ :=
      exists_witness_of_eq_coe hA_nonpos hs hε (by positivity : 0 < η / 2)
    have htele : ∀ r : ℕ,
        birkhoffSum (Dynamics.oneSidedMarkovShift T) A r z + V z ≤
          V ((Dynamics.oneSidedMarkovShift T)^[r] z) := by
      intro r; induction r with
      | zero => simp
      | succ r ih =>
        rw [birkhoffSum_succ_apply,
          Function.iterate_succ_apply' (Dynamics.oneSidedMarkovShift T) r z]
        set w := (Dynamics.oneSidedMarkovShift T)^[r] z
        have hstep : ((A w + V w : ℝ) : WithBot ℝ) ≤
            (V (Dynamics.oneSidedMarkovShift T w) : WithBot ℝ) := by
          rw [← hV.2 (Dynamics.oneSidedMarkovShift T w)]
          refine (le_ciSup (bddAbove_calibrated_subaction hA hV.1
            (Dynamics.oneSidedMarkovShift T w)) w).trans' ?_
          rw [ciSup_pos rfl]
        have hreal := WithBot.coe_le_coe.mp hstep; linarith
    have hV_diff : |V y - V z| ≤ η / 2 :=
      (abs_sub_le_oneSidedHolderSeminorm_mul_sftDist hV.1 y z).trans
        (mul_le_of_le_div_add_one hCV_nn (by positivity : 0 < η / 2) hz_dist.le)
    have h1 := htele n; rw [hz_shift] at h1
    linarith [(abs_le.mp hV_diff).2]

/-- **Lemma `lem-mane`** (Mather-set form, lines 642–645): for every calibrated subaction $V$ and
every $x_0 \in X$, $V(x_0) = \sup_{y \in \mathcal{M}_a} (V(y) + S(y, x_0))$. -/
theorem calibratedSubaction_eq_sSup_matherSet [Fintype ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop}
    {A V : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hA : Dynamics.IsOneSidedHolder (1 / 2) A)
    (hA_nonpos : ∀ x, A x ≤ 0) (hmA : Dynamics.maxErgodicAverage T A = 0)
    (hV : IsCalibratedSubaction T A V)
    (x₀ : Dynamics.OneSidedMarkovSpace T) :
    (V x₀ : WithBot ℝ) =
      ⨆ y ∈ matherSet T A, ((V y : WithBot ℝ) + manePotential T A y x₀) := by
  classical
  let X := Dynamics.OneSidedMarkovSpace T
  let σ := Dynamics.oneSidedMarkovShift T
  refine le_antisymm ?_
    (ciSup_le' fun y ↦ ciSup_le' fun _ ↦ calibratedSubaction_le hA hA_nonpos hV y x₀)
  have hstep_ex (x : X) :
      ∃ (a : ι) (ha : T a (x.1 0)),
        A (Dynamics.oneSidedMarkovCons a x ha) + V (Dynamics.oneSidedMarkovCons a x ha) = V x := by
    by_contra! hno
    have hlt : (⨆ (z : X) (_ : σ z = x), ((A z + V z : ℝ) : WithBot ℝ)) < (V x : WithBot ℝ) := by
      let f : ι → WithBot ℝ := fun a ↦
        if ha : T a (x.1 0) then
          ((A (Dynamics.oneSidedMarkovCons a x ha) + V (Dynamics.oneSidedMarkovCons a x ha) : ℝ) :
            WithBot ℝ)
        else ⊥
      have hsup_le : (⨆ (z : X) (_ : σ z = x), ((A z + V z : ℝ) : WithBot ℝ)) ≤
          ⨆ a : ι, f a := by
        refine ciSup_le' fun z ↦ ciSup_le' fun hz ↦ ?_
        obtain ⟨hstep, hz_eq⟩ := oneSidedMarkovCons_self_of_shift_eq hz
        have hf_eq : f (z.1 0) = ((A z + V z : ℝ) : WithBot ℝ) := by
          dsimp [f]; rw [dite_eq_left hstep, hz_eq]
        rw [← hf_eq]; exact le_ciSup (Finite.bddAbove_range f) (z.1 0)
      have : Nonempty ι := ⟨x.1 0⟩
      obtain ⟨a₀, ha₀⟩ := Finite.exists_max f
      have hlt_a₀ : f a₀ < (V x : WithBot ℝ) := by
        dsimp [f]
        by_cases ha : T a₀ (x.1 0)
        · rw [dite_eq_left ha]
          refine WithBot.coe_lt_coe.mpr (lt_of_le_of_ne ?_ (hno a₀ ha))
          have hle : ((A (Dynamics.oneSidedMarkovCons a₀ x ha) +
              V (Dynamics.oneSidedMarkovCons a₀ x ha) : ℝ) : WithBot ℝ) ≤ (V x : WithBot ℝ) := by
            rw [← hV.2 x]
            refine (le_ciSup (bddAbove_calibrated_subaction hA hV.1 x)
              (Dynamics.oneSidedMarkovCons a₀ x ha)).trans' ?_
            rw [ciSup_pos (shift_oneSidedMarkovCons a₀ x ha)]
          exact WithBot.coe_le_coe.mp hle
        · rw [dite_eq_right ha]; simp
      exact hsup_le.trans_lt ((ciSup_le' ha₀).trans_lt hlt_a₀)
    rw [hV.2 x] at hlt; exact lt_irrefl _ hlt
  let xSeq : ℕ → X := Nat.rec x₀ fun _ prev ↦
    Dynamics.oneSidedMarkovCons (hstep_ex prev).choose prev (hstep_ex prev).choose_spec.choose
  have hxSeq_step (n : ℕ) :
      σ (xSeq (n + 1)) = xSeq n ∧ A (xSeq (n + 1)) + V (xSeq (n + 1)) = V (xSeq n) :=
    ⟨shift_oneSidedMarkovCons _ _ _, (hstep_ex (xSeq n)).choose_spec.choose_spec⟩
  have hxSeq_iter (n : ℕ) : σ^[n] (xSeq n) = x₀ := by
    induction n with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply, (hxSeq_step k).1, ih]
  have hxSeq_birk (n : ℕ) : birkhoffSum σ A n (xSeq n) = V x₀ - V (xSeq n) := by
    induction n with
    | zero => simp [xSeq]
    | succ k ih =>
      rw [birkhoffSum_succ', Pi.add_apply, Function.comp_apply, (hxSeq_step k).1, ih]
      linarith [(hxSeq_step k).2]
  let ν_seq (n : ℕ) : ProbabilityMeasure X := MeasureTheory.occupationProbMeasure xSeq n
  obtain ⟨ν, sub, hsub_mono, hlim⟩ := exists_weakLimit_probMeasure ν_seq
  have hν_int_eq (n : ℕ) (g : X → ℝ) :
      ∫ z, g z ∂(ν_seq n : Measure X) =
        ((n + 1 : ℝ))⁻¹ * ∑ i ∈ Finset.range (n + 1), g (xSeq i) := by
    rw [MeasureTheory.coe_occupationProbMeasure, MeasureTheory.integral_occupationMeasure]
    push_cast; rw [smul_eq_mul]
  have hν_mp : MeasurePreserving σ (ν : Measure X) (ν : Measure X) := by
    let ν_map : ProbabilityMeasure X :=
      ⟨(ν : Measure X).map σ, ⟨by
        rw [Measure.map_apply (Dynamics.measurable_oneSidedMarkovShift T) .univ,
          Set.preimage_univ, measure_univ]⟩⟩
    have heq_prob : ν_map = ν := by
      refine probabilityMeasure_eq_of_forall_integral_eq fun f ↦ ?_
      let fσ : X →ᵇ ℝ := f.compContinuous ⟨σ, Dynamics.continuous_oneSidedMarkovShift T⟩
      have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim fσ
      have h2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim f
      have hdiff_bd (n : ℕ) :
          |(∫ z, fσ z ∂(ν_seq n : Measure X)) - (∫ z, f z ∂(ν_seq n : Measure X))| ≤
            (2 * ‖f‖) / ((n : ℝ) + 1) := by
        rw [hν_int_eq, hν_int_eq, ← mul_sub, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)),
          ← Finset.sum_sub_distrib, div_eq_inv_mul]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity))
        have htel : (∑ i ∈ Finset.range (n + 1), (fσ (xSeq i) - f (xSeq i))) =
            f (σ x₀) - f (xSeq n) := by
          induction n with
          | zero => simp [fσ, xSeq]
          | succ m ih =>
            rw [Finset.sum_range_succ, ih]
            have hstep : fσ (xSeq (m + 1)) = f (xSeq m) := by
              change f (σ (xSeq (m + 1))) = f (xSeq m); rw [(hxSeq_step m).1]
            rw [hstep]; ring
        rw [htel]
        have hn1 := f.norm_coe_le_norm (σ x₀)
        have hn2 := f.norm_coe_le_norm (xSeq n)
        rw [Real.norm_eq_abs] at hn1 hn2
        exact (abs_sub _ _).trans (by linarith)
      have ht_top : Tendsto (fun m : ℕ ↦ (sub m : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hsub_mono.tendsto_atTop).atTop_add tendsto_const_nhds
      have hzero : Tendsto (fun m : ℕ ↦
          (∫ z, fσ z ∂(ν_seq (sub m) : Measure X)) -
            (∫ z, f z ∂(ν_seq (sub m) : Measure X))) atTop (𝓝 0) :=
        squeeze_zero_norm (fun m ↦ Real.norm_eq_abs _ ▸ hdiff_bd (sub m))
          ((tendsto_const_nhds (x := 2 * ‖f‖)).div_atTop ht_top)
      have hlim_eq := tendsto_nhds_unique (h1.sub h2) hzero
      change ∫ z, f z ∂((ν : Measure X).map σ) = ∫ z, f z ∂(ν : Measure X)
      rw [integral_map (Dynamics.measurable_oneSidedMarkovShift T).aemeasurable
        f.continuous.aestronglyMeasurable]
      change ∫ x, f (σ x) ∂(ν : Measure X) - ∫ z, f z ∂(ν : Measure X) = 0 at hlim_eq
      linarith
    exact ⟨Dynamics.measurable_oneSidedMarkovShift T, congrArg Subtype.val heq_prob⟩
  have hν_max : ∫ z, A z ∂(ν : Measure X) = Dynamics.maxErgodicAverage T A := by
    rw [hmA]
    let fA : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨A, hA.continuous (by norm_num)⟩
    have hfA := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim fA
    let M_bd := Dynamics.oneSidedSupNorm A + 2 * Dynamics.oneSidedSupNorm V
    have hbd (n : ℕ) : |∫ z, fA z ∂(ν_seq n : Measure X)| ≤ M_bd / ((n : ℝ) + 1) := by
      change |∫ z, A z ∂(ν_seq n : Measure X)| ≤ _
      rw [hν_int_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr (by positivity)), div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity))
      have hsum_eq : ∑ i ∈ Finset.range (n + 1), A (xSeq i) =
          A x₀ + V x₀ - V (xSeq n) := by
        induction n with
        | zero => simp [xSeq]
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          linarith [(hxSeq_step m).2]
      rw [hsum_eq]
      have hA0 := (abs_le.mp (Dynamics.abs_apply_le_oneSidedSupNorm hA x₀)).2
      have hA0' := (abs_le.mp (Dynamics.abs_apply_le_oneSidedSupNorm hA x₀)).1
      have hV0 := (abs_le.mp (Dynamics.abs_apply_le_oneSidedSupNorm hV.1 x₀)).2
      have hV0' := (abs_le.mp (Dynamics.abs_apply_le_oneSidedSupNorm hV.1 x₀)).1
      have hVn := (abs_le.mp (Dynamics.abs_apply_le_oneSidedSupNorm hV.1 (xSeq n))).2
      have hVn' := (abs_le.mp (Dynamics.abs_apply_le_oneSidedSupNorm hV.1 (xSeq n))).1
      rw [abs_le]; constructor <;> linarith
    have ht_top : Tendsto (fun m : ℕ ↦ (sub m : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hsub_mono.tendsto_atTop).atTop_add tendsto_const_nhds
    have hzero : Tendsto (fun m : ℕ ↦ ∫ z, fA z ∂(ν_seq (sub m) : Measure X)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun m ↦ Real.norm_eq_abs _ ▸ hbd (sub m))
        ((tendsto_const_nhds (x := M_bd)).div_atTop ht_top)
    exact tendsto_nhds_unique hfA hzero
  have hν_mem : ν ∈ maximizingMeasures T A := ⟨hν_mp, hν_max⟩
  have hsupp_ne : ((ν : Measure X).support).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have huniv0 : (ν : Measure X) Set.univ = 0 := by
      rw [show (Set.univ : Set X) = ((ν : Measure X).support)ᶜ by simp [hemp]]
      exact Measure.measure_compl_support
    have h1 : (ν : Measure X) Set.univ = 1 := measure_univ
    rw [huniv0] at h1; exact zero_ne_one h1
  obtain ⟨a, ha_supp⟩ := hsupp_ne
  have ha_mather : a ∈ matherSet T A := Set.mem_biUnion hν_mem ha_supp
  have hacc (k N : ℕ) :
      ∃ n : ℕ, max N 1 ≤ n ∧ sftDist a (xSeq n) < (2 : ℝ) ^ (-(k : ℤ)) := by
    by_contra! hall
    let Bk : Set X := {z : X | sftDist a z < (2 : ℝ) ^ (-(k : ℤ))}
    have hBk_clopen : IsClopen Bk := isClopen_sftBall_pow a k
    have hBk_pos : 0 < ((ν : Measure X) Bk).toReal := by
      have hne0 : (ν : Measure X) Bk ≠ 0 := by
        intro h0
        exact Measure.notMem_support_iff.mpr
          (Filter.eventually_smallSets.mpr
            ⟨Bk, hBk_clopen.2.mem_nhds (by simp [Bk, sftDist_self]),
              fun _ hsub ↦ measure_mono_null hsub h0⟩)
          ha_supp
      exact ENNReal.toReal_pos hne0 (measure_ne_top _ _)
    let fBk : X →ᵇ ℝ := BoundedContinuousFunction.indicator Bk hBk_clopen
    have hfBk := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim fBk
    have hint_fBk (μ : ProbabilityMeasure X) :
        ∫ z, fBk z ∂(μ : Measure X) = ((μ : Measure X) Bk).toReal := by
      simp only [fBk, BoundedContinuousFunction.indicator_apply,
        integral_indicator_one hBk_clopen.1.measurableSet]; rfl
    let K₀ := max N 1
    have hbd (m : ℕ) :
        ∫ z, fBk z ∂(ν_seq (sub m) : Measure X) ≤ (K₀ : ℝ) / ((sub m : ℝ) + 1) := by
      rw [hν_int_eq (sub m) fBk, div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity))
      simp only [fBk, BoundedContinuousFunction.indicator_apply]
      have hsplit : ∑ i ∈ Finset.range (sub m + 1), Bk.indicator (1 : X → ℝ) (xSeq i) =
          ∑ i ∈ (Finset.range (sub m + 1)).filter (· < K₀),
            Bk.indicator (1 : X → ℝ) (xSeq i) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (sub m + 1)) (· < K₀),
          Finset.sum_eq_zero (s := (Finset.range (sub m + 1)).filter (fun i ↦ ¬ i < K₀))
            fun i hi ↦ by
              have hge : K₀ ≤ i := Nat.not_lt.mp (Finset.mem_filter.mp hi).2
              have hnot : xSeq i ∉ Bk := fun hmem ↦ not_lt_of_ge (hall i hge) hmem
              simp [hnot],
          add_zero]
      rw [hsplit]
      calc ∑ i ∈ (Finset.range (sub m + 1)).filter (· < K₀),
              Bk.indicator (1 : X → ℝ) (xSeq i)
          ≤ ∑ _i ∈ (Finset.range (sub m + 1)).filter (· < K₀), (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ by by_cases h : xSeq i ∈ Bk <;> simp [h]
        _ = (((Finset.range (sub m + 1)).filter (· < K₀)).card : ℝ) := by simp
        _ ≤ (K₀ : ℝ) := by
            have hsub_f : (Finset.range (sub m + 1)).filter (· < K₀) ⊆ Finset.range K₀ :=
              fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
            exact_mod_cast (Finset.card_le_card hsub_f).trans (by simp)
    have ht_top : Tendsto (fun m : ℕ ↦ (sub m : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hsub_mono.tendsto_atTop).atTop_add tendsto_const_nhds
    have hlim_le : ∫ z, fBk z ∂(ν : Measure X) ≤ 0 :=
      le_of_tendsto_of_tendsto' hfBk
        ((tendsto_const_nhds (x := (K₀ : ℝ))).div_atTop ht_top) hbd
    rw [hint_fBk] at hlim_le; linarith
  let nSeq : ℕ → ℕ := Nat.rec (hacc 0 1).choose fun k prev ↦ (hacc (k + 1) (prev + 1)).choose
  have hnSeq_ge1 (k : ℕ) : 1 ≤ nSeq k := by
    cases k with
    | zero => exact (le_max_right 1 1).trans (hacc 0 1).choose_spec.1
    | succ r => exact (le_max_right (nSeq r + 1) 1).trans (hacc (r + 1) (nSeq r + 1)).choose_spec.1
  have hnSeq_mono : StrictMono nSeq :=
    strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_succ_le ((le_max_left (nSeq k + 1) 1).trans
        (hacc (k + 1) (nSeq k + 1)).choose_spec.1)
  have hnSeq_dist (k : ℕ) : sftDist a (xSeq (nSeq k)) < (2 : ℝ) ^ (-(k : ℤ)) := by
    cases k with
    | zero => exact (hacc 0 1).choose_spec.2
    | succ r => exact (hacc (r + 1) (nSeq r + 1)).choose_spec.2
  have hdist_lim : Tendsto (fun k ↦ sftDist a (xSeq (nSeq k))) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ sftDist_nonneg a (xSeq (nSeq k)))
      (fun k ↦ by
        have hlt := (hnSeq_dist k).le
        rwa [zpow_neg, zpow_natCast, ← inv_pow, ← one_div] at hlt)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hxSeq_lim : Tendsto (fun k ↦ xSeq (nSeq k)) atTop (𝓝 a) := by
    rw [tendsto_subtype_rng, tendsto_pi_nhds]; intro j
    refine tendsto_nhds_of_eventually_eq (eventually_atTop.mpr ⟨j, fun k hk ↦ ?_⟩)
    have hlt := (hnSeq_dist k).trans_le
      (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : -(k : ℤ) ≤ -(j : ℤ)))
    exact (sftDist_lt_pow_iff.mp hlt j (Nat.lt_succ_self j)).symm
  have hbirk_lim : Tendsto (fun k ↦ birkhoffSum σ A (nSeq k) (xSeq (nSeq k)))
      atTop (𝓝 (V x₀ - V a)) := by
    simp_rw [hxSeq_birk]
    exact tendsto_const_nhds.sub
      ((hV.1.continuous (by norm_num)).continuousAt.tendsto.comp hxSeq_lim)
  have hmane_ge : ((V x₀ - V a : ℝ) : WithBot ℝ) ≤ manePotential T A a x₀ :=
    manePotential_ge_of_frequently hA_nonpos hdist_lim
      (Eventually.of_forall hnSeq_ge1) (Eventually.of_forall fun k ↦ hxSeq_iter (nSeq k))
      fun δ hδ ↦
        (((tendsto_order.mp hbirk_lim).1 (V x₀ - V a - δ) (by linarith)).mono
          fun _ h ↦ h.le).frequently
  have hVx0_le : (V x₀ : WithBot ℝ) ≤ (V a : WithBot ℝ) + manePotential T A a x₀ := by
    have hadd := add_le_add_left hmane_ge (V a : WithBot ℝ)
    rw [← WithBot.coe_add, sub_add_cancel, add_comm] at hadd; exact hadd
  have hbddM : BddAbove (Set.range fun y : X ↦
      ⨆ (_ : y ∈ matherSet T A), ((V y : WithBot ℝ) + manePotential T A y x₀)) := by
    refine ⟨((Dynamics.oneSidedSupNorm V : ℝ) : WithBot ℝ), ?_⟩
    rintro _ ⟨y, rfl⟩; refine ciSup_le' fun _ ↦ ?_
    have hV_le : V y ≤ Dynamics.oneSidedSupNorm V :=
      (abs_le.mp (Dynamics.abs_apply_le_oneSidedSupNorm hV.1 y)).2
    have hS_le : manePotential T A y x₀ ≤ 0 := manePotential_nonpos hA_nonpos y x₀
    cases hS : manePotential T A y x₀ with
    | bot => simp
    | coe s =>
      rw [hS] at hS_le
      have hs0 : s ≤ 0 := WithBot.coe_le_coe.mp hS_le
      rw [← WithBot.coe_add, WithBot.coe_le_coe]; linarith
  refine hVx0_le.trans ((le_ciSup hbddM a).trans' ?_)
  rw [ciSup_pos ha_mather]

/-- **Lemma `lem-mane`** (Aubry-set form, lines 642–645): for every calibrated subaction $V$ and
every $x_0 \in X$, $V(x_0) = \sup_{y \in \Omega} (V(y) + S(y, x_0))$. -/
theorem calibratedSubaction_eq_sSup_aubrySet [Fintype ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop}
    {A V : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hA : Dynamics.IsOneSidedHolder (1 / 2) A)
    (hA_nonpos : ∀ x, A x ≤ 0) (hmA : Dynamics.maxErgodicAverage T A = 0)
    (hV : IsCalibratedSubaction T A V)
    (x₀ : Dynamics.OneSidedMarkovSpace T) :
    (V x₀ : WithBot ℝ) =
      ⨆ y ∈ aubrySet T A, ((V y : WithBot ℝ) + manePotential T A y x₀) := by
  refine le_antisymm ?_
    (ciSup_le' fun y ↦ ciSup_le' fun _ ↦ calibratedSubaction_le hA hA_nonpos hV y x₀)
  rw [calibratedSubaction_eq_sSup_matherSet hA hA_nonpos hmA hV x₀]
  have hbddA : BddAbove (Set.range fun y : Dynamics.OneSidedMarkovSpace T ↦
      ⨆ (_ : y ∈ aubrySet T A), ((V y : WithBot ℝ) + manePotential T A y x₀)) := by
    refine ⟨((Dynamics.oneSidedSupNorm V : ℝ) : WithBot ℝ), ?_⟩
    rintro _ ⟨y, rfl⟩; refine ciSup_le' fun _ ↦ ?_
    have hV_le : V y ≤ Dynamics.oneSidedSupNorm V :=
      (abs_le.mp (Dynamics.abs_apply_le_oneSidedSupNorm hV.1 y)).2
    have hS_le : manePotential T A y x₀ ≤ 0 := manePotential_nonpos hA_nonpos y x₀
    cases hS : manePotential T A y x₀ with
    | bot => simp
    | coe s =>
      rw [hS] at hS_le
      have hs0 : s ≤ 0 := WithBot.coe_le_coe.mp hS_le
      rw [← WithBot.coe_add, WithBot.coe_le_coe]; linarith
  refine ciSup_le' fun y ↦ ciSup_le' fun hyM ↦ (le_ciSup hbddA y).trans' ?_
  rw [ciSup_pos (matherSet_subset_aubrySet hA hA_nonpos hmA hyM)]

/-- Real-valued Mañé inequality $V(y) + S(y, x_0) \le V(x_0)$ for $y \in \Omega$. -/
lemma calibratedSubaction_add_manePotential_le [Fintype ι] [DecidableEq ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {A V : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hA : Dynamics.IsOneSidedHolder (1 / 2) A) (hA_nonpos : ∀ x, A x ≤ 0)
    (hV : IsCalibratedSubaction T A V)
    {y : Dynamics.OneSidedMarkovSpace T} (hy : y ∈ aubrySet T A)
    (x₀ : Dynamics.OneSidedMarkovSpace T) :
    V y + (manePotential T A y x₀).unbotD 0 ≤ V x₀ := by
  obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.mp
    (manePotential_ne_bot_of_mem_aubrySet hprim hA hA_nonpos hy x₀)
  have hle := calibratedSubaction_le hA hA_nonpos hV y x₀
  rw [← hr, ← WithBot.coe_add, WithBot.coe_le_coe] at hle
  rwa [show (manePotential T A y x₀).unbotD 0 = r by rw [← hr]; rfl]

/-- **Corollary `coro-V(sigma)`** (lines 647–660): every calibrated subaction $V$ is constant on
each irreducible component $\Omega_i$ of $\Omega$. -/
theorem calibratedSubaction_const_on_irreducibleComponent {T : ι → ι → Prop}
    {A V : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hA : Dynamics.IsOneSidedHolder (1 / 2) A) (hA_nonpos : ∀ x, A x ≤ 0)
    (hV : IsCalibratedSubaction T A V)
    {C : Set (Dynamics.OneSidedMarkovSpace T)} (hC : IsIrreducibleComponent T A C)
    {x y : Dynamics.OneSidedMarkovSpace T} (hx : x ∈ C) (hy : y ∈ C) :
    V x = V y := by
  obtain ⟨x₀, _, rfl⟩ := hC
  have hxy : aubryRel T A x y := aubryRel_trans hA hA_nonpos (aubryRel_symm hx) hy
  obtain ⟨hxy0, hyx0⟩ := withBot_eq_zero_of_nonpos_add_eq_zero
    (manePotential_nonpos hA_nonpos x y) (manePotential_nonpos hA_nonpos y x) (aubryRel_iff.mp hxy)
  have h1 := calibratedSubaction_le hA hA_nonpos hV y x
  rw [hyx0, add_zero, WithBot.coe_le_coe] at h1
  have h2 := calibratedSubaction_le hA hA_nonpos hV x y
  rw [hxy0, add_zero, WithBot.coe_le_coe] at h2
  exact le_antisymm h2 h1

end ManeRepresentation

end Papers.arxiv_2501_10932
