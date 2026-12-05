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

public import Papers.arxiv_2501_10932.MatherMane
public import Papers.arxiv_2501_10932.Neighborhoods
public import PaperLib.Dynamics.ThermodynamicFormalism.ZeroTempGap.PrimitiveGap

import Mathlib.Dynamics.Ergodic.Ergodic

/-!
# Ergodic Support and Entropy Semicontinuity (`arXiv:2501.10932`)

Formalizes the ergodic-support confinement and topological/metric entropy bounds of Section 1.2
(lines 281–289) and Section 3.1 (line 947):
- `support_ergodic_maximizing_subset_irreducibleComponent`: every ergodic $A$-maximizing Borel
  probability measure has topological support contained in a single component $\Omega_i$.
- `upperSemicontinuous_kolmogorovSinaiEntropy`: weak* upper semicontinuity of Kolmogorov–Sinai
  entropy for shift-invariant probability measures on a finite-alphabet SFT.
- `kolmogorovSinaiEntropy_le_subshiftEntropy_of_support`: variational upper bound
  $h_\mu(\sigma) \le h_{\mathrm{top}}(\mathrm{supp}(\mu))$.
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2501_10932

section ErgodicSupport

variable {ι : Type*}

private lemma nonempty_support_of_isProbabilityMeasure {Y : Type*}
    [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] :
    μ.support.Nonempty := by
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  have huniv0 : μ Set.univ = 0 := by
    rw [show (Set.univ : Set Y) = μ.supportᶜ by simp [hemp]]
    exact Measure.measure_compl_support
  have h1 : μ Set.univ = 1 := measure_univ
  rw [huniv0] at h1; exact zero_ne_one h1

private lemma measure_ne_zero_of_isOpen_of_mem_support {Y : Type*}
    [TopologicalSpace Y] [MeasurableSpace Y] {μ : Measure Y}
    {U : Set Y} (hU : IsOpen U) {x : Y} (hxU : x ∈ U) (hx : x ∈ μ.support) :
    μ U ≠ 0 := by
  intro h0
  exact Measure.notMem_support_iff.mpr
    (Filter.eventually_smallSets.mpr ⟨U, hU.mem_nhds hxU, fun _ hsub ↦ measure_mono_null hsub h0⟩)
    hx

private lemma shift_iterate_mem_aubrySet
    {T : ι → ι → Prop} {A : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hA : Dynamics.IsOneSidedHolder (1 / 2) A) (hA_nonpos : ∀ x, A x ≤ 0)
    {z : Dynamics.OneSidedMarkovSpace T} (hz : z ∈ aubrySet T A) :
    ∀ r : ℕ, (Dynamics.oneSidedMarkovShift T)^[r] z ∈ aubrySet T A
  | 0 => hz
  | r + 1 => by
    rw [Function.iterate_succ_apply']
    exact shift_mem_aubrySet hA hA_nonpos (shift_iterate_mem_aubrySet hA hA_nonpos hz r)

private lemma forall_mem_support_manePotential_eq_zero [Fintype ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop}
    {A : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hA : Dynamics.IsOneSidedHolder (1 / 2) A)
    (hA_nonpos : ∀ x, A x ≤ 0) (hmA : Dynamics.maxErgodicAverage T A = 0)
    {μ : Measure (Dynamics.OneSidedMarkovSpace T)} [IsProbabilityMeasure μ]
    (herg : Ergodic (Dynamics.oneSidedMarkovShift T) μ)
    (hmax : ∫ x, A x ∂μ = 0)
    {x y : Dynamics.OneSidedMarkovSpace T}
    (hx : x ∈ μ.support) (hy : y ∈ μ.support) :
    manePotential T A x y = 0 := by
  let X := Dynamics.OneSidedMarkovSpace T
  let σ := Dynamics.oneSidedMarkovShift T
  have hmp : MeasurePreserving σ μ μ := herg.1
  have hμ_mem : (⟨μ, inferInstance⟩ : ProbabilityMeasure X) ∈ maximizingMeasures T A :=
    ⟨hmp, by rwa [hmA]⟩
  have hsupp_aubry : μ.support ⊆ aubrySet T A := fun z hz ↦
    matherSet_subset_aubrySet hA hA_nonpos hmA (Set.mem_biUnion hμ_mem hz)
  let CA := Dynamics.oneSidedHolderSeminorm (1 / 2) A
  have hCA_nn : 0 ≤ CA := Dynamics.oneSidedHolderSeminorm_nonneg (by norm_num) A
  refine le_antisymm (manePotential_nonpos hA_nonpos x y) ?_
  refine (le_manePotential_iff_of_nonpos le_rfl).mpr fun ε hε ↦ ?_
  refine manePotentialEps_le_coe_of_forall_pos fun η hη ↦ ?_
  have hpow0 : Tendsto (fun N : ℕ ↦ CA * (1 / 2 : ℝ) ^ N) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hpow0.eventually (gt_mem_nhds hη))
  obtain ⟨N₂, hN₂⟩ := exists_two_zpow_lt hε
  let N := max N₁ N₂
  have hCA_N : CA * (1 / 2 : ℝ) ^ N < η := hN₁ N (le_max_left _ _)
  have h2_N : (2 : ℝ) ^ (-(N : ℤ)) < ε :=
    (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (by exact_mod_cast Int.neg_le_neg (Nat.cast_le.mpr (le_max_right N₁ N₂)))).trans_lt hN₂
  let U : Set X := {z : X | sftDist x z < (2 : ℝ) ^ (-(N : ℤ))}
  let V : Set X := {z : X | sftDist y z < (2 : ℝ) ^ (-(N : ℤ))}
  have hU_clopen : IsClopen U := isClopen_sftBall_pow x N
  have hV_clopen : IsClopen V := isClopen_sftBall_pow y N
  have hxU : x ∈ U := by change sftDist x x < _; rw [sftDist_self]; positivity
  have hyV : y ∈ V := by change sftDist y y < _; rw [sftDist_self]; positivity
  have hU_ne0 : μ U ≠ 0 := measure_ne_zero_of_isOpen_of_mem_support hU_clopen.2 hxU hx
  have hV_ne0 : μ V ≠ 0 := measure_ne_zero_of_isOpen_of_mem_support hV_clopen.2 hyV hy
  let B : Set X := ⋃ m : ℕ, σ^[m + (N + 1)] ⁻¹' V
  have hB_meas : MeasurableSet B :=
    MeasurableSet.iUnion fun m ↦
      ((Dynamics.measurable_oneSidedMarkovShift T).iterate _) hV_clopen.1.measurableSet
  have hB_pre : σ ⁻¹' B ⊆ B := by
    intro z hz
    rw [Set.mem_preimage, Set.mem_iUnion] at hz
    obtain ⟨m, hm⟩ := hz
    rw [Set.mem_iUnion]
    refine ⟨m + 1, ?_⟩
    rw [Set.mem_preimage, show m + 1 + (N + 1) = (m + (N + 1)).succ by omega,
      Function.iterate_succ_apply]
    exact hm
  have hB_compl0 : μ Bᶜ = 0 := by
    rcases herg.ae_empty_or_univ_of_preimage_ae_le hB_meas.nullMeasurableSet
      (Filter.Eventually.of_forall hB_pre) with hemp | huniv
    · exfalso
      have hB0 : μ B = 0 := by
        rw [show B = {a | a ∈ B} from rfl]
        simpa only [not_not] using ae_iff.mp (Filter.eventuallyEqSet_empty.mp hemp)
      have hsub0 : σ^[N + 1] ⁻¹' V ⊆ B := by
        simpa only [Nat.zero_add] using Set.subset_iUnion (fun m : ℕ ↦ σ^[m + (N + 1)] ⁻¹' V) 0
      have hV0 : μ V = 0 := by
        rw [← (hmp.iterate (N + 1)).measure_preimage hV_clopen.1.measurableSet.nullMeasurableSet]
        exact measure_mono_null hsub0 hB0
      exact hV_ne0 hV0
    · exact Filter.eventuallyEqSet_univ.mp huniv
  have hinter_ne : (U ∩ B ∩ μ.support).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : U ⊆ Bᶜ ∪ μ.supportᶜ := by
      intro z hzU
      by_cases hzB : z ∈ B
      · right; intro hzS
        have : z ∈ U ∩ B ∩ μ.support := ⟨⟨hzU, hzB⟩, hzS⟩
        rw [hemp] at this; exact this
      · exact Or.inl hzB
    have hU0 : μ U = 0 :=
      le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans (by
        rw [hB_compl0, Measure.measure_compl_support, add_zero]))) bot_le
    exact hU_ne0 hU0
  obtain ⟨z, ⟨hzU, hzB⟩, hz_supp⟩ := hinter_ne
  rw [Set.mem_iUnion] at hzB
  obtain ⟨m, hmV⟩ := hzB
  let k := m + (N + 1)
  have hk1 : 1 ≤ k := by omega
  have hxz_agree : Dynamics.OneSidedAgreesUpTo (N + 1) x z :=
    sftDist_lt_pow_iff.mp (hzU : sftDist x z < (2 : ℝ) ^ (-(N : ℤ)))
  have hyz_agree : Dynamics.OneSidedAgreesUpTo (N + 1) y (σ^[k] z) :=
    sftDist_lt_pow_iff.mp (hmV : sftDist y (σ^[k] z) < (2 : ℝ) ^ (-(N : ℤ)))
  have hξ_valid : ∀ j : ℕ, T (if j < k + (N + 1) then z.1 j else y.1 (j - k))
      (if j + 1 < k + (N + 1) then z.1 (j + 1) else y.1 (j + 1 - k)) := by
    intro j
    by_cases hj1 : j + 1 < k + (N + 1)
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (by omega : j < k + (N + 1)) hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd hj1 hn)]
      exact z.2 j
    · by_cases hj0 : j < k + (N + 1)
      · have hjeq : j = k + N := by omega
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hj0 hn),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hj1),
          hjeq, show k + N + 1 - k = N + 1 by omega]
        have hzk : z.1 (k + N) = y.1 N := by
          have ha := hyz_agree N (Nat.lt_succ_self N)
          rw [Dynamics.oneSidedMarkovShift_iterate_val_apply, add_comm] at ha; exact ha.symm
        rw [hzk]; exact y.2 N
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hj1),
          show j + 1 - k = j - k + 1 by omega]
        exact y.2 (j - k)
  let ξ : X := ⟨fun j ↦ if j < k + (N + 1) then z.1 j else y.1 (j - k), hξ_valid⟩
  have hξ_shift : σ^[k] ξ = y := by
    ext r
    rw [Dynamics.oneSidedMarkovShift_iterate_val_apply, add_comm r k]
    dsimp only [ξ]
    by_cases hr : r < N + 1
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (by omega : k + r < k + (N + 1)) hn)]
      have ha := hyz_agree r hr
      rw [Dynamics.oneSidedMarkovShift_iterate_val_apply, add_comm] at ha; exact ha.symm
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : ¬ k + r < k + (N + 1))),
        Nat.add_sub_cancel_left]
  have hξz_agree : Dynamics.OneSidedAgreesUpTo (k + (N + 1)) ξ z := by
    intro j hj; dsimp only [ξ]; exact ite_eq_left_iff.mpr (fun hn ↦ absurd hj hn)
  have hxξ_agree : Dynamics.OneSidedAgreesUpTo (N + 1) x ξ :=
    fun j hj ↦ (hxz_agree j hj).trans (hξz_agree j (by omega)).symm
  have hxξ_dist : sftDist x ξ < ε := by
    have hle : sftDist x ξ ≤ (2 : ℝ) ^ (-((N + 1 : ℕ) : ℤ)) := sftDist_le_pow_iff.mpr hxξ_agree
    have hlt : (2 : ℝ) ^ (-((N + 1 : ℕ) : ℤ)) < (2 : ℝ) ^ (-(N : ℤ)) :=
      zpow_lt_zpow_right₀ (by norm_num) (by omega)
    exact hle.trans_lt (hlt.trans h2_N)
  have hsum_z : birkhoffSum σ A k z = 0 :=
    Finset.sum_eq_zero fun r _ ↦ potential_eq_zero_of_mem_aubrySet hA hA_nonpos
      (shift_iterate_mem_aubrySet hA hA_nonpos (hsupp_aubry hz_supp) r)
  have hdistort := abs_birkhoffSum_sub_le_of_agreesUpTo_add hA hξz_agree
  rw [hsum_z, sub_zero] at hdistort
  have hpow_eq : (2 : ℝ) ^ (-((N + 1 : ℕ) : ℤ)) = (1 / 2 : ℝ) ^ (N + 1) := by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  have hpow_le : (1 / 2 : ℝ) ^ (N + 1) ≤ (1 / 2 : ℝ) ^ N :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ N)
  have hsum_ge : -(CA * (1 / 2 : ℝ) ^ N) ≤ birkhoffSum σ A k ξ := by
    have h1 := (abs_le.mp hdistort).1
    have h2 : CA * (2 : ℝ) ^ (-((N + 1 : ℕ) : ℤ)) ≤ CA * (1 / 2 : ℝ) ^ N := by
      rw [hpow_eq]; exact mul_le_mul_of_nonneg_left hpow_le hCA_nn
    linarith
  exact (WithBot.coe_le_coe.mpr (by linarith)).trans
    (birkhoffSum_le_manePotentialEps hA_nonpos hk1 hξ_shift hxξ_dist)

/-- Every ergodic $A$-maximizing Borel probability measure has topological support contained in a
single irreducible component $\Omega_i$ of the Aubry set $\Omega$ (Section 1.2, lines 281–289). -/
theorem support_ergodic_maximizing_subset_irreducibleComponent [Fintype ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop}
    {A : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hA : Dynamics.IsOneSidedHolder (1 / 2) A)
    (hA_nonpos : ∀ x, A x ≤ 0) (hmA : Dynamics.maxErgodicAverage T A = 0)
    {μ : Measure (Dynamics.OneSidedMarkovSpace T)} [IsProbabilityMeasure μ]
    (herg : Ergodic (Dynamics.oneSidedMarkovShift T) μ)
    (hmax : ∫ x, A x ∂μ = 0) :
    ∃ C : Set (Dynamics.OneSidedMarkovSpace T),
      IsIrreducibleComponent T A C ∧ μ.support ⊆ C := by
  let X := Dynamics.OneSidedMarkovSpace T
  let σ := Dynamics.oneSidedMarkovShift T
  have hμ_mem : (⟨μ, inferInstance⟩ : ProbabilityMeasure X) ∈ maximizingMeasures T A :=
    ⟨herg.1, by rwa [hmA]⟩
  obtain ⟨x₀, hx₀⟩ := nonempty_support_of_isProbabilityMeasure μ
  have hx₀_aubry : x₀ ∈ aubrySet T A :=
    matherSet_subset_aubrySet hA hA_nonpos hmA (Set.mem_biUnion hμ_mem hx₀)
  refine ⟨{y | aubryRel T A x₀ y}, ⟨x₀, hx₀_aubry, rfl⟩, fun y hy ↦ ?_⟩
  rw [Set.mem_ofPred_eq, aubryRel_iff,
    forall_mem_support_manePotential_eq_zero hA hA_nonpos hmA herg hmax hx₀ hy,
    forall_mem_support_manePotential_eq_zero hA hA_nonpos hmA herg hmax hy hx₀, add_zero]

end ErgodicSupport

section EntropySemicontinuity

variable {ι : Type*}

private lemma isClopen_of_mem_dynamicalRefinement [Finite ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    (T : ι → ι → Prop) (n : ℕ)
    {B : Set (Dynamics.OneSidedMarkovSpace T)}
    (hB : B ∈ ((Dynamics.oneSidedAtomPartition T).dynamicalRefinement
      (Dynamics.oneSidedMarkovShift T) n).parts) :
    IsClopen B := by
  let P := Dynamics.oneSidedAtomPartition T
  let σ := Dynamics.oneSidedMarkovShift T
  induction n generalizing B with
  | zero =>
    rw [Finpartition.dynamicalRefinement_zero] at hB
    obtain rfl := Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hB)
    exact isClopen_univ
  | succ m ih =>
    rw [Finpartition.dynamicalRefinement_succ, Finpartition.parts_inf] at hB
    obtain ⟨⟨A₁, A₂⟩, hprod, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hB)
    obtain ⟨hA₁, hA₂⟩ := Finset.mem_product.mp hprod
    have hA₁_clopen : IsClopen A₁ := by
      rw [Dynamics.oneSidedAtomPartition_def, Finpartition.mem_ofFibers_parts] at hA₁
      obtain ⟨x, rfl⟩ := hA₁
      exact isClopen_sftCoordPred T (· = x.1 0)
    rw [Finpartition.mem_parts_preimage_iff] at hA₂
    obtain ⟨_, A₃, hA₃, rfl⟩ := hA₂
    exact hA₁_clopen.inter ((ih hA₃).preimage (Dynamics.continuous_oneSidedMarkovShift T))

private lemma measureReal_tendsto_of_tendsto_of_isClopen {Y : Type*}
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μSeq : ℕ → ProbabilityMeasure Y} {μ : ProbabilityMeasure Y}
    (hlim : Tendsto μSeq atTop (𝓝 μ)) {B : Set Y} (hB : IsClopen B) :
    Tendsto (fun k ↦ (μSeq k : Measure Y).real B) atTop (𝓝 ((μ : Measure Y).real B)) := by
  let fB : Y →ᵇ ℝ := BoundedContinuousFunction.indicator B hB
  have hfB := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim fB
  have hint (ν : ProbabilityMeasure Y) :
      ∫ z, fB z ∂(ν : Measure Y) = (ν : Measure Y).real B := by
    simp only [fB, BoundedContinuousFunction.indicator_apply,
      integral_indicator_one hB.1.measurableSet]
  simpa only [hint] using hfB

/-- Weak* upper semicontinuity of Kolmogorov–Sinai entropy for shift-invariant probability
measures on a finite-alphabet SFT (Section 3.1, line 947). -/
theorem upperSemicontinuous_kolmogorovSinaiEntropy [Finite ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop}
    {μSeq : ℕ → ProbabilityMeasure (Dynamics.OneSidedMarkovSpace T)}
    {μ : ProbabilityMeasure (Dynamics.OneSidedMarkovSpace T)}
    (hmpSeq : ∀ k : ℕ, MeasurePreserving (Dynamics.oneSidedMarkovShift T)
      (μSeq k : Measure (Dynamics.OneSidedMarkovSpace T))
      (μSeq k : Measure (Dynamics.OneSidedMarkovSpace T)))
    (hmp : MeasurePreserving (Dynamics.oneSidedMarkovShift T)
      (μ : Measure (Dynamics.OneSidedMarkovSpace T))
      (μ : Measure (Dynamics.OneSidedMarkovSpace T)))
    (hlim : Tendsto μSeq atTop (𝓝 μ))
    {L : ℝ}
    (hL : (MeasureTheory.kolmogorovSinaiEntropy (Dynamics.oneSidedMarkovShift T)
      (μ : Measure (Dynamics.OneSidedMarkovSpace T))).toReal < L) :
    ∀ᶠ k in atTop,
      (MeasureTheory.kolmogorovSinaiEntropy (Dynamics.oneSidedMarkovShift T)
        (μSeq k : Measure (Dynamics.OneSidedMarkovSpace T))).toReal < L := by
  have := Fintype.ofFinite ι
  let P := Dynamics.oneSidedAtomPartition T
  let σ := Dynamics.oneSidedMarkovShift T
  rw [Dynamics.kolmogorovSinaiEntropy_oneSidedMarkovShift_eq_dynamical hmp,
    ENNReal.toReal_ofReal (MeasureTheory.dynamicalPartitionEntropy_nonneg _ _),
    MeasureTheory.dynamicalPartitionEntropy_def] at hL
  have hbdd : BddBelow ((fun n : ℕ ↦
      MeasureTheory.partitionEntropy (μ : Measure (Dynamics.OneSidedMarkovSpace T))
        (P.dynamicalRefinement σ n) / (n : ℝ)) '' Set.Ici 1) :=
    ⟨0, by
      rintro _ ⟨n, _, rfl⟩
      exact div_nonneg (MeasureTheory.partitionEntropy_nonneg _) (Nat.cast_nonneg n)⟩
  rw [csInf_lt_iff hbdd (Set.Nonempty.image _ ⟨1, Set.mem_Ici.mpr le_rfl⟩)] at hL
  obtain ⟨_, ⟨n, hn1, rfl⟩, hnL⟩ := hL
  have hpart_lim : Tendsto (fun k ↦
      MeasureTheory.partitionEntropy (μSeq k : Measure (Dynamics.OneSidedMarkovSpace T))
        (P.dynamicalRefinement σ n) / (n : ℝ)) atTop
      (𝓝 (MeasureTheory.partitionEntropy (μ : Measure (Dynamics.OneSidedMarkovSpace T))
        (P.dynamicalRefinement σ n) / (n : ℝ))) := by
    simp_rw [MeasureTheory.partitionEntropy_def]
    refine Filter.Tendsto.div_const ?_ _
    clear hnL
    suffices hsum : ∀ t : Finset (Set (Dynamics.OneSidedMarkovSpace T)),
        (∀ B ∈ t, IsClopen B) →
        Tendsto (fun k ↦ ∑ B ∈ t, Real.negMulLog
          ((μSeq k : Measure (Dynamics.OneSidedMarkovSpace T)).real B)) atTop
          (𝓝 (∑ B ∈ t, Real.negMulLog
            ((μ : Measure (Dynamics.OneSidedMarkovSpace T)).real B))) from
      hsum _ fun B hB ↦ isClopen_of_mem_dynamicalRefinement T n hB
    intro t ht
    induction t using Finset.induction_on with
    | empty => simp
    | @insert B s hB ih =>
      simp_rw [Finset.sum_insert hB]
      refine Filter.Tendsto.add ?_ (ih fun C hC ↦ ht C (Finset.mem_insert_of_mem hC))
      exact Real.continuous_negMulLog.continuousAt.tendsto.comp
        (measureReal_tendsto_of_tendsto_of_isClopen hlim (ht B (Finset.mem_insert_self B s)))
  filter_upwards [hpart_lim.eventually (gt_mem_nhds hnL)] with k hk
  rw [Dynamics.kolmogorovSinaiEntropy_oneSidedMarkovShift_eq_dynamical (hmpSeq k),
    ENNReal.toReal_ofReal (MeasureTheory.dynamicalPartitionEntropy_nonneg _ _),
    MeasureTheory.dynamicalPartitionEntropy_def]
  have hbdd_k : BddBelow ((fun m : ℕ ↦
      MeasureTheory.partitionEntropy (μSeq k : Measure (Dynamics.OneSidedMarkovSpace T))
        (P.dynamicalRefinement σ m) / (m : ℝ)) '' Set.Ici 1) :=
    ⟨0, by
      rintro _ ⟨m, _, rfl⟩
      exact div_nonneg (MeasureTheory.partitionEntropy_nonneg _) (Nat.cast_nonneg m)⟩
  exact (csInf_le hbdd_k ⟨n, hn1, rfl⟩).trans_lt hk

private lemma eq_of_mem_dynamicalRefinement_of_agreesUpTo [Finite ι]
    (T : ι → ι → Prop) :
    ∀ (n : ℕ) {B₁ B₂ : Set (Dynamics.OneSidedMarkovSpace T)}
      (_hB₁ : B₁ ∈ ((Dynamics.oneSidedAtomPartition T).dynamicalRefinement
        (Dynamics.oneSidedMarkovShift T) n).parts)
      (_hB₂ : B₂ ∈ ((Dynamics.oneSidedAtomPartition T).dynamicalRefinement
        (Dynamics.oneSidedMarkovShift T) n).parts)
      {x₁ x₂ : Dynamics.OneSidedMarkovSpace T},
      x₁ ∈ B₁ → x₂ ∈ B₂ → Dynamics.OneSidedAgreesUpTo n x₁ x₂ → B₁ = B₂ := by
  let P := Dynamics.oneSidedAtomPartition T
  let σ := Dynamics.oneSidedMarkovShift T
  intro n
  induction n with
  | zero =>
    intro B₁ B₂ hB₁ hB₂ _ _ _ _ _
    rw [Finpartition.dynamicalRefinement_zero] at hB₁ hB₂
    exact (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hB₁)).trans
      (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hB₂)).symm
  | succ m ih =>
    intro B₁ B₂ hB₁ hB₂ x₁ x₂ hx₁ hx₂ hagree
    rw [Finpartition.dynamicalRefinement_succ, Finpartition.parts_inf] at hB₁ hB₂
    obtain ⟨⟨A₁, C₁⟩, hprod₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hB₁)
    obtain ⟨hA₁, hC₁⟩ := Finset.mem_product.mp hprod₁
    obtain ⟨⟨A₂, C₂⟩, hprod₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hB₂)
    obtain ⟨hA₂, hC₂⟩ := Finset.mem_product.mp hprod₂
    rw [Finpartition.mem_parts_preimage_iff] at hC₁ hC₂
    obtain ⟨_, D₁, hD₁, rfl⟩ := hC₁
    obtain ⟨_, D₂, hD₂, rfl⟩ := hC₂
    have hA_eq : A₁ = A₂ := by
      by_contra hne
      have hdisj := P.disjoint hA₁ hA₂ hne
      have hx₁' : x₁ ∈ A₂ := by
        dsimp [P] at hA₁ hA₂
        rw [Dynamics.oneSidedAtomPartition_def, Finpartition.mem_ofFibers_parts] at hA₁ hA₂
        obtain ⟨y₁, rfl⟩ := hA₁; obtain ⟨y₂, rfl⟩ := hA₂
        change x₁.1 0 = y₂.1 0
        have h0 := hagree 0 (Nat.zero_lt_succ m)
        exact h0.trans hx₂.1
      exact Set.disjoint_left.mp hdisj hx₁.1 hx₁'
    have hagree_shift : Dynamics.OneSidedAgreesUpTo m (σ x₁) (σ x₂) := by
      intro j hj
      rw [Dynamics.oneSidedMarkovShift_val_apply, Dynamics.oneSidedMarkovShift_val_apply]
      exact hagree (j + 1) (Nat.succ_lt_succ hj)
    have hD_eq : D₁ = D₂ := ih hD₁ hD₂ hx₁.2 hx₂.2 hagree_shift
    rw [hA_eq, hD_eq]

/-- Variational entropy upper bound $h_\mu(\sigma) \le h_{\mathrm{top}}(K)$ for any shift-invariant
Borel probability measure $\mu$ supported in a closed set $K$ (Section 3.1, line 947). -/
theorem kolmogorovSinaiEntropy_le_subshiftEntropy_of_support [Finite ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop}
    {μ : Measure (Dynamics.OneSidedMarkovSpace T)} [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving (Dynamics.oneSidedMarkovShift T) μ μ)
    {K : Set (Dynamics.OneSidedMarkovSpace T)} (hsupp : μ.support ⊆ K) :
    (MeasureTheory.kolmogorovSinaiEntropy (Dynamics.oneSidedMarkovShift T) μ).toReal ≤
      subshiftEntropy T K := by
  classical
  have := Fintype.ofFinite ι
  let X := Dynamics.OneSidedMarkovSpace T
  let σ := Dynamics.oneSidedMarkovShift T
  let P := Dynamics.oneSidedAtomPartition T
  obtain ⟨x₀, hx₀⟩ := nonempty_support_of_isProbabilityMeasure μ
  have hKne : K.Nonempty := ⟨x₀, hsupp hx₀⟩
  rw [Dynamics.kolmogorovSinaiEntropy_oneSidedMarkovShift_eq_dynamical hmp,
    ENNReal.toReal_ofReal (MeasureTheory.dynamicalPartitionEntropy_nonneg _ _),
    MeasureTheory.dynamicalPartitionEntropy_def, subshiftEntropy_def]
  refine le_csInf (Set.Nonempty.image _ ⟨1, Set.mem_Ici.mpr le_rfl⟩) ?_
  rintro _ ⟨n, hn1, rfl⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hbdd_left : BddBelow ((fun m : ℕ ↦
      MeasureTheory.partitionEntropy μ (P.dynamicalRefinement σ m) / (m : ℝ)) '' Set.Ici 1) :=
    ⟨0, by
      rintro _ ⟨m, _, rfl⟩
      exact div_nonneg (MeasureTheory.partitionEntropy_nonneg _) (Nat.cast_nonneg m)⟩
  refine (csInf_le hbdd_left ⟨n, hn1, rfl⟩).trans ?_
  refine div_le_div_of_nonneg_right ?_ hn_pos.le
  let Q := P.dynamicalRefinement σ n
  let S := Q.parts.filter (fun B ↦ (B ∩ K).Nonempty)
  have hzero_out : ∀ B ∈ Q.parts, B ∉ S → μ.real B = 0 := by
    intro B hB hnotS
    rw [Finset.mem_filter, not_and_or, Set.not_nonempty_iff_eq_empty] at hnotS
    have hemp : B ∩ K = ∅ := hnotS.resolve_left (not_not.mpr hB)
    have hB0 : μ B = 0 := by
      by_contra hne0
      have hne_supp : (B ∩ μ.support).Nonempty := by
        by_contra hemp'; rw [Set.not_nonempty_iff_eq_empty] at hemp'
        have hsub : B ⊆ μ.supportᶜ := fun z hzB hzS ↦ by
          have : z ∈ B ∩ μ.support := ⟨hzB, hzS⟩; rw [hemp'] at this; exact this
        exact hne0 (measure_mono_null hsub Measure.measure_compl_support)
      obtain ⟨z, hzB, hzS⟩ := hne_supp
      have : z ∈ B ∩ K := ⟨hzB, hsupp hzS⟩
      rw [hemp] at this; exact this
    rw [measureReal_def, hB0, ENNReal.toReal_zero]
  have hQ_meas : ∀ B ∈ Q.parts, MeasurableSet B :=
    fun B hB ↦ (isClopen_of_mem_dynamicalRefinement T n hB).1.measurableSet
  have hsum_prob : ∑ B ∈ S, μ.real B = 1 := by
    have htot : ∑ B ∈ Q.parts, μ.real B = 1 := by
      have hbu := measureReal_biUnion_finset (μ := μ) (s := Q.parts) (f := fun B ↦ B)
        (fun _ h₁ _ h₂ hne ↦ Q.disjoint h₁ h₂ hne) hQ_meas (fun _ _ ↦ measure_ne_top μ _)
      have huniv : (⋃ B ∈ Q.parts, B) = Set.univ := by
        simpa [sup_id_set_eq_sUnion] using Q.sup_parts
      rw [← hbu, huniv]; simp
    rw [← htot, ← Finset.sum_filter_add_sum_filter_not Q.parts (fun B ↦ (B ∩ K).Nonempty)]
    have hrest : ∑ B ∈ Q.parts.filter (fun B ↦ ¬ (B ∩ K).Nonempty), μ.real B = 0 :=
      Finset.sum_eq_zero fun B hB ↦ hzero_out B (Finset.mem_filter.mp hB).1
        (by rw [Finset.mem_filter]; exact fun h ↦ (Finset.mem_filter.mp hB).2 h.2)
    rw [hrest, add_zero]
  have hent_eq : MeasureTheory.partitionEntropy μ Q = ∑ B ∈ S, Real.negMulLog (μ.real B) := by
    rw [MeasureTheory.partitionEntropy_def,
      ← Finset.sum_filter_add_sum_filter_not Q.parts (fun B ↦ (B ∩ K).Nonempty)]
    have hrest : ∑ B ∈ Q.parts.filter (fun B ↦ ¬ (B ∩ K).Nonempty),
        Real.negMulLog (μ.real B) = 0 :=
      Finset.sum_eq_zero fun B hB ↦ by
        rw [hzero_out B (Finset.mem_filter.mp hB).1
          (by rw [Finset.mem_filter]; exact fun h ↦ (Finset.mem_filter.mp hB).2 h.2),
          Real.negMulLog_zero]
    rw [hrest, add_zero]
  have hcard_le : S.card ≤ subshiftWordCount T K n := by
    let wit (B : S) : X := ((Finset.mem_filter.mp B.2).2).choose
    have hwit_mem (B : S) : wit B ∈ B.1 ∩ K := ((Finset.mem_filter.mp B.2).2).choose_spec
    let f : S → {w : Fin n → ι // IsSubshiftWord T K n w} := fun B ↦
      ⟨fun j : Fin n ↦ (wit B).1 j.1, ⟨wit B, (hwit_mem B).2, fun _ ↦ rfl⟩⟩
    have hf_inj : Function.Injective f := by
      intro B₁ B₂ hfeq
      have hagree : Dynamics.OneSidedAgreesUpTo n (wit B₁) (wit B₂) := fun j hj ↦
        congrFun (congrArg Subtype.val hfeq) ⟨j, hj⟩
      exact Subtype.ext (eq_of_mem_dynamicalRefinement_of_agreesUpTo T n
        (Finset.mem_filter.mp B₁.2).1 (Finset.mem_filter.mp B₂.2).1
        (hwit_mem B₁).1 (hwit_mem B₂).1 hagree)
    rw [subshiftWordCount_def, Nat.card_eq_fintype_card]
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf_inj
  have hS_pos : (0 : ℝ) < S.card := by
    have hSne : S.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.sum_empty] at hsum_prob; exact zero_ne_one hsum_prob
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr hSne)
  rw [hent_eq]
  have hjensen := Real.concaveOn_negMulLog.le_map_sum
    (t := S) (w := fun _ ↦ (S.card : ℝ)⁻¹) (p := fun B ↦ μ.real B)
    (fun _ _ ↦ inv_nonneg.mpr hS_pos.le)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hS_pos.ne'])
    (fun B _ ↦ (measureReal_nonneg : μ.real B ∈ Set.Ici (0 : ℝ)))
  simp_rw [smul_eq_mul, ← Finset.mul_sum, hsum_prob, mul_one] at hjensen
  rw [Real.negMulLog, Real.log_inv, mul_neg, neg_mul, neg_neg] at hjensen
  exact ((mul_le_mul_iff_of_pos_left (inv_pos.mpr hS_pos)).mp hjensen).trans
    (Real.log_le_log hS_pos (Nat.cast_le.mpr hcard_le))

end EntropySemicontinuity

end Papers.arxiv_2501_10932
