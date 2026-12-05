module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter W. Glynn and Zeyu Zheng, "A Regeneration-based a Posteriori Error Bound for a Markov Chain
Stationary Distribution Truncation Algorithm", arXiv:2505.03157v1,
https://arxiv.org/abs/2505.03157v1. Original paper copyright (c) 2025 Peter W. Glynn and Zeyu Zheng,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2505_03157.NeumannTruncation

/-!
# Finite Truncation Path-Space Identities

Formalizes finite-truncation path-space identities for `(5)`–`(6)`, the ratio identity `(7)`
(`\eqref{eq25}`), and the exit probability `1 - \beta` from Section 2 (`lines 261–291`,
`428–432`) of `main.tex` (`arXiv:2505.03157`): finite-horizon
expected visits and hitting probabilities before `min (returnTime z) (exitTime A)`,
`truncProb_eq_ratio`, and `isProbabilityMeasure_truncMeasure`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Set
open TauCeti.Probability
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_2505_03157

/-! ### 1. Finite truncation path-space identities -/

section TruncationPathSpace
variable {S : Type*} [MeasurableSpace S]

omit [MeasurableSpace S] in
private lemma zero_lt_min_returnTime_exitTime {z : S} {A : Set S} {ω : ℕ → S} (h0 : ω 0 ∈ A) :
    ((0 : ℕ) : WithTop ℕ) < min (returnTime z ω) (exitTime A ω) :=
  (lt_min_returnTime_exitTime_iff z A 0 ω).mpr
    ⟨fun k hk ↦ (Nat.le_zero.mp hk) ▸ h0, fun _ hk ↦ by simp at hk⟩

private lemma ae_mem_truncInterior_of_lt_min [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsMarkovKernel κ] (z : S) {A : Set S} (x : TruncInterior z A) (j : ℕ) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x.1) κ,
      ω ∈ {ω | (j : WithTop ℕ) < min (returnTime z ω) (exitTime A ω)} → ω j ∈ A \ {z} := by
  filter_upwards [markovChainLaw_dirac_ae_apply_zero κ x.1] with ω hω₀ hlt
  simp only [lt_min_returnTime_exitTime_iff] at hlt
  refine ⟨hlt.1 j le_rfl, ?_⟩; rcases j with _ | k
  exacts [hω₀ ▸ x.2.2, hlt.2 (k + 1) ⟨by omega, le_rfl⟩]

private lemma lintegral_indicator_lt_min_eq_sum [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsMarkovKernel κ] (z : S) {A : Set S} (hA : A.Finite)
    [Fintype (TruncInterior z A)] (x : S) (j : ℕ) (f : S → ℝ≥0∞)
    (hdom : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ,
      ω ∈ {ω | (j : WithTop ℕ) < min (returnTime z ω) (exitTime A ω)} → ω j ∈ A \ {z}) :
    ∫⁻ ω, {ω | (j : WithTop ℕ) < min (returnTime z ω) (exitTime A ω)}.indicator
        (fun ω ↦ f (ω j)) ω ∂markovChainLaw (Measure.dirac x) κ =
      ∑ y : TruncInterior z A, markovChainLaw (Measure.dirac x) κ
        {ω | (j : WithTop ℕ) < min (returnTime z ω) (exitTime A ω) ∧ ω j = y.1} * f y.1 := by
  have hm := measurableSet_lt_min_returnTime_exitTime z hA.countable.measurableSet j
  rw [lintegral_indicator hm, setLIntegral_eq_tsum_subtype (· ∈ A \ {z}) hm j f
    (hA.subset Set.sdiff_subset).countable hdom, tsum_fintype]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Set.mem_ofPred_eq]

private lemma prob_lt_min_inter_eval_succ [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsMarkovKernel κ] (z : S) {A : Set S} (hA : A.Finite)
    [Fintype (TruncInterior z A)] (x : TruncInterior z A) (j : ℕ) (t : S) :
    markovChainLaw (Measure.dirac x.1) κ
        ({ω | (j : WithTop ℕ) < min (returnTime z ω) (exitTime A ω)} ∩
          (fun ω : ℕ → S ↦ ω (j + 1)) ⁻¹' {t}) =
      ∑ w : TruncInterior z A, markovChainLaw (Measure.dirac x.1) κ
        {ω | (j : WithTop ℕ) < min (returnTime z ω) (exitTime A ω) ∧ ω j = w.1} * κ w.1 {t} := by
  have hAm := hA.countable.measurableSet
  rw [Measure.markovChainLaw_inter_preimage_eval_succ (Measure.dirac x.1) κ j
      (by simpa only [← Nat.cast_withTop] using
        (isStoppingTime_min_returnTime_exitTime z hAm).measurableSet_gt j)
      (measurableSet_singleton t),
    setLIntegral_eq_tsum_subtype (· ∈ A \ {z}) (measurableSet_lt_min_returnTime_exitTime z hAm j)
      j (fun w ↦ κ w {t}) (hA.subset Set.sdiff_subset).countable
      (ae_mem_truncInterior_of_lt_min κ z x j), tsum_fintype]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Set.mem_ofPred_eq]

/-- For a Markov kernel `κ` on a `[MeasurableSingletonClass S]` space and finite `A` with
`[Fintype (TruncInterior z A)]`, path-space representation of `(truncMatrix κ z A ^ j) x y` as the
`j`-step survival law. -/
theorem truncMatrix_pow_eq_prob [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    (z : S) {A : Set S} (hA : A.Finite) [Fintype (TruncInterior z A)]
    [DecidableEq (TruncInterior z A)] (j : ℕ) (x y : TruncInterior z A) :
    ENNReal.ofReal ((truncMatrix κ z A ^ j) x y) = markovChainLaw (Measure.dirac x.1) κ
      {ω | (j : WithTop ℕ) < min (returnTime z ω) (exitTime A ω) ∧ ω j = y.1} := by
  induction j generalizing x y with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    have hset : {ω : ℕ → S |
        ((0 : ℕ) : WithTop ℕ) < min (returnTime z ω) (exitTime A ω) ∧ ω 0 = y.1} =ᵐ[
          markovChainLaw (Measure.dirac x.1) κ] {ω | ω 0 = y.1} := by
      filter_upwards [markovChainLaw_dirac_ae_apply_zero κ x.1] with ω hω₀
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨zero_lt_min_returnTime_exitTime (hω₀ ▸ x.2.1), h⟩⟩
    rw [measure_congr hset, Measure.markovChainLaw_setOf_apply_eq_comp, pow_zero, Kernel.one_def,
      Measure.id_comp, Measure.dirac_apply' _ (measurableSet_singleton y.1)]
    split_ifs with hxy
    · simp [hxy]
    · simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (mt Subtype.ext hxy))]
  | succ j ih =>
    rw [pow_succ, Matrix.mul_apply, ENNReal.ofReal_sum_of_nonneg
      (fun _ _ ↦ mul_nonneg (truncMatrix_pow_nonneg ..) (truncMatrix_nonneg ..))]
    have hset : {ω : ℕ → S |
        ((j + 1 : ℕ) : WithTop ℕ) < min (returnTime z ω) (exitTime A ω) ∧ ω (j + 1) = y.1} =
        {ω | (j : WithTop ℕ) < min (returnTime z ω) (exitTime A ω)} ∩
          (fun ω ↦ ω (j + 1)) ⁻¹' {y.1} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, mem_singleton_iff]
      exact ⟨fun ⟨hlt, hω⟩ ↦ ⟨(lt_min_returnTime_exitTime_succ_iff z A j ω).mp hlt |>.1, hω⟩,
        fun ⟨hlt, hω⟩ ↦ ⟨(lt_min_returnTime_exitTime_succ_iff z A j ω).mpr ⟨hlt, hω ▸ y.2⟩, hω⟩⟩
    rw [hset, prob_lt_min_inter_eval_succ κ z hA x j y.1]
    exact Finset.sum_congr rfl fun w _ ↦ by
      rw [ENNReal.ofReal_mul (truncMatrix_pow_nonneg ..), ih x w, truncMatrix_apply,
        ofReal_transProb]

private lemma prob_dirac_z_eval_one_inter_shift [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsMarkovKernel κ] (z : S) {A : Set S} [Fintype (TruncInterior z A)]
    {E : Set (ℕ → S)} (hEm : MeasurableSet E) :
    markovChainLaw (Measure.dirac z) κ
        ((fun ω : ℕ → S ↦ ω 1) ⁻¹' (A \ {z}) ∩ (shift S)^[1] ⁻¹' E) =
      ∑ x : TruncInterior z A, κ z {x.1} * markovChainLaw (Measure.dirac x.1) κ E := by
  have huni : (fun ω : ℕ → S ↦ ω 1) ⁻¹' (A \ {z}) ∩ (shift S)^[1] ⁻¹' E =
      ⋃ x : TruncInterior z A, (fun ω : ℕ → S ↦ ω 1) ⁻¹' {x.1} ∩ (shift S)^[1] ⁻¹' E := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨fun ⟨hA', hE'⟩ ↦ ⟨⟨ω 1, hA'⟩, rfl, hE'⟩, fun ⟨x, hx, hE'⟩ ↦ ⟨hx ▸ x.2, hE'⟩⟩
  have hdisj : Pairwise (Disjoint on fun x : TruncInterior z A ↦
      (fun ω : ℕ → S ↦ ω 1) ⁻¹' {x.1} ∩ (shift S)^[1] ⁻¹' E) := fun _ _ hab ↦
    Set.disjoint_left.mpr fun _ ⟨ha, _⟩ ⟨hb, _⟩ ↦ hab (Subtype.ext (ha.symm.trans hb))
  rw [huni, measure_iUnion hdisj fun x ↦
    ((measurableSet_singleton x.1).preimage (measurable_pi_apply 1)).inter
      (hEm.preimage (measurable_shift_iterate 1)), tsum_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hAk : MeasurableSet ({w : Fin (1 + 1) → S | w (Fin.last 1) = x.1}) :=
    (measurableSet_singleton x.1).preimage (measurable_pi_apply (Fin.last 1))
  have h1m : MeasurableSet {ω : ℕ → S | ω 1 = x.1} :=
    (measurableSet_singleton x.1).preimage (measurable_pi_apply 1)
  rw [Set.inter_comm, ← Measure.restrict_apply (hEm.preimage (measurable_shift_iterate 1)),
    ← Measure.map_apply (measurable_shift_iterate 1) hEm,
    show (fun ω : ℕ → S ↦ ω 1) ⁻¹' {x.1} =
      (fun (ω : ℕ → S) (i : Fin (1 + 1)) ↦ ω i.1) ⁻¹' {w | w (Fin.last 1) = x.1} from rfl,
    Measure.markovChainLaw_restrict_map_shift_iterate (Measure.dirac z) κ 1 hAk,
    Measure.markovChainLaw_eq_comp, Measure.bind_apply hEm (Kernel.aemeasurable _),
    MeasureTheory.lintegral_map (Kernel.measurable_coe _ hEm) (measurable_pi_apply 1),
    show (fun (ω : ℕ → S) (i : Fin (1 + 1)) ↦ ω i.1) ⁻¹' {w | w (Fin.last 1) = x.1} =
      {ω : ℕ → S | ω 1 = x.1} from rfl,
    setLIntegral_congr_fun h1m (fun _ (hω : _ = x.1) ↦ by rw [hω]),
    MeasureTheory.setLIntegral_const, Kernel.markovChainKernel_apply,
    Measure.markovChainLaw_setOf_apply_eq_comp, pow_one, Measure.dirac_bind κ.measurable, mul_comm]

omit [MeasurableSpace S] in
private lemma enat_toENNReal_min_eq_tsum (a b : WithTop ℕ) :
    ENat.toENNReal (min (a : ℕ∞) b) =
      ∑' j : ℕ, {n : ℕ | (n : WithTop ℕ) < min a b}.indicator (fun _ ↦ (1 : ℝ≥0∞)) j := by
  have h1 : ∀ t : WithTop ℕ,
      (∑' j : ℕ, {n : ℕ | (n : WithTop ℕ) < t}.indicator (fun _ ↦ (1 : ℝ≥0∞)) j) =
        ENat.toENNReal t := fun t ↦ by
    induction t using WithTop.recTopCoe with
    | top =>
      rw [tsum_congr fun j ↦ Set.indicator_of_mem (WithTop.coe_lt_top j) _]
      exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
    | coe m =>
      rw [tsum_eq_sum (s := Finset.range m) fun j hj ↦ Set.indicator_of_notMem
        (fun hlt ↦ hj (Finset.mem_range.mpr (WithTop.coe_lt_coe.mp hlt))) _,
        Finset.sum_congr rfl fun j hj ↦
          Set.indicator_of_mem (WithTop.coe_lt_coe.mpr (Finset.mem_range.mp hj)) _]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      exact (ENat.toENNReal_coe m).symm
  have hm : ENat.toENNReal (min (a : ℕ∞) b) = ENat.toENNReal (min a b) := congrArg ENat.toENNReal
    (le_total a b |>.elim (fun h ↦ (min_eq_left h).trans (min_eq_left h).symm)
      (fun h ↦ (min_eq_right h).trans (min_eq_right h).symm))
  exact hm.trans (h1 (min a b)).symm

omit [MeasurableSpace S] in
private lemma retEvent_eq_returnTime (z : S) (A : Set S) {ω : ℕ → S} {j : ℕ}
    (hω : (j : WithTop ℕ) < min (returnTime z ω) (exitTime A ω) ∧ ω (j + 1) = z) :
    returnTime z ω = ((j + 1 : ℕ) : WithTop ℕ) := by
  have hlt := (lt_returnTime_iff z j ω).mp (lt_of_lt_of_le hω.1 (min_le_left _ _))
  refine le_antisymm (returnTime_def z ▸ hittingAfter_le_of_mem (Nat.le_add_left 1 j) hω.2)
    (not_lt.mp fun hlt' ↦ ?_)
  rw [returnTime_def, Nat.cast_withTop, hittingAfter_lt_iff] at hlt'
  obtain ⟨k, hk, hkz⟩ := hlt'; exact hlt k ⟨hk.1, Nat.lt_succ_iff.mp hk.2⟩ hkz

omit [MeasurableSpace S] in
private lemma returnTime_lt_exitTime_iff_exists (z : S) {A : Set S} (hzA : z ∈ A) (ω : ℕ → S) :
    returnTime z ω < exitTime A ω ↔
      ∃ j : ℕ, (j : WithTop ℕ) < min (returnTime z ω) (exitTime A ω) ∧ ω (j + 1) = z := by
  refine ⟨fun hlt ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
  · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
    have h1m : 1 ≤ m := WithTop.coe_le_coe.mp (hm ▸ one_le_returnTime z ω)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact ⟨j, lt_min (hm ▸ WithTop.coe_lt_coe.mpr (Nat.lt_succ_self j))
      (lt_trans (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self j)) (hm ▸ hlt)),
      apply_eq_of_returnTime_eq hm.symm⟩
  · have hT := (lt_exitTime_iff A j ω).mp (lt_of_lt_of_le hj.1 (min_le_right _ _))
    rw [retEvent_eq_returnTime z A hj, lt_exitTime_iff]
    exact fun k hk ↦ (eq_or_lt_of_le hk).elim (· ▸ hj.2 ▸ hzA) fun h ↦ hT k (Nat.lt_succ_iff.mp h)

omit [MeasurableSpace S] in
/-- Reindex a sum over `hA.toFinset.erase z` as a sum over `TruncInterior z A`. -/
theorem sum_erase_eq_sum_truncInterior {z : S} {A : Set S} (hA : A.Finite)
    [Fintype (TruncInterior z A)] [DecidableEq S] (f : S → ℝ) :
    ∑ y ∈ hA.toFinset.erase z, f y = ∑ y : TruncInterior z A, f y.1 :=
  Finset.sum_bij
    (fun y hy ↦ ⟨y, hA.mem_toFinset.mp (Finset.mem_of_mem_erase hy), (Finset.mem_erase.mp hy).1⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ hab ↦ congrArg Subtype.val hab)
    (fun y _ ↦ ⟨y.1, Finset.mem_erase.mpr ⟨y.2.2, hA.mem_toFinset.mpr y.2.1⟩, rfl⟩)
    (fun _ _ ↦ rfl)

section Irred
variable [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
variable [κ.IsIrreducible Measure.count]

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space, finite `A` with `z ∈ A`, and `y ∈ A \ {z}`, expected interior visits before
`min (returnTime z ω) (exitTime A ω)` equal `truncMulInvVec κ z hA (truncNu κ z A) ⟨y, hy⟩`. -/
theorem truncMulInvVec_eq_expected_visits {z : S} {A : Set S} (hA : A.Finite)
    (hzA : z ∈ A) {y : S} (hy : y ∈ A \ {z}) :
    ENNReal.ofReal (truncMulInvVec κ z hA (truncNu κ z A) ⟨y, hy⟩) = ∑' j : ℕ,
      markovChainLaw (Measure.dirac z) κ
        {ω | (j : WithTop ℕ) < min (returnTime z ω) (exitTime A ω) ∧ ω j = y} := by
  let _ := truncFintype z hA; let _ := Classical.decEq (TruncInterior z A)
  rw [tsum_eq_zero_add' CompleteLattice.summable, prob_dirac_eval_zero_ne κ hy.2 _, zero_add,
    truncMulInvVec_eq_tsum, ENNReal.ofReal_tsum_of_nonneg]
  · refine tsum_congr fun j ↦ ?_; simp_rw [Matrix.vecMul, dotProduct, truncNu_apply]
    let E : Set (ℕ → S) := {η | (j : WithTop ℕ) < min (returnTime z η) (exitTime A η) ∧ η j = y}
    have hEm : MeasurableSet E :=
      (measurableSet_lt_min_returnTime_exitTime z hA.countable.measurableSet j).inter
        ((measurableSet_singleton y).preimage (measurable_pi_apply j))
    have hpre : {ω : ℕ → S |
        ((j + 1 : ℕ) : WithTop ℕ) < min (returnTime z ω) (exitTime A ω) ∧ ω (j + 1) = y} =ᵐ[
          markovChainLaw (Measure.dirac z) κ]
        (fun ω : ℕ → S ↦ ω 1) ⁻¹' (A \ {z}) ∩ (shift S)^[1] ⁻¹' E := by
      filter_upwards [markovChainLaw_dirac_ae_apply_zero κ z] with ω hω₀
      simp only [E, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
        lt_min_returnTime_exitTime_shift_one_iff z A j (hω₀ ▸ hzA), shift_iterate_apply, and_assoc]
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg (transProb_nonneg κ z _)
        (truncMatrix_pow_nonneg ..)), measure_congr hpre, prob_dirac_z_eval_one_inter_shift κ z hEm]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [ENNReal.ofReal_mul (transProb_nonneg κ z x.1), ofReal_transProb,
        truncMatrix_pow_eq_prob κ z hA j x ⟨y, hy⟩]
  · exact fun _ ↦ Finset.sum_nonneg fun x _ ↦
      mul_nonneg (truncNu_apply κ z A x ▸ transProb_nonneg κ z x.1) (truncMatrix_pow_nonneg ..)
  · simp_rw [Matrix.vecMul, dotProduct]
    exact summable_sum fun x _ ↦ (summable_truncMatrix_pow κ z A x ⟨y, hy⟩).mul_left _

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space, finite `A` with `z ∈ A`, and `r ≥ 0` on `A`, path-space integral formula for
`kappaLower κ z hA r`. -/
theorem kappaLower_eq_lintegral {z : S} {A : Set S} (hA : A.Finite) (hzA : z ∈ A)
    {r : S → ℝ} (hr : ∀ x ∈ A, 0 ≤ r x) : ENNReal.ofReal (kappaLower κ z hA r) =
      ∫⁻ ω, ∑' j : ℕ, {ω | (j : WithTop ℕ) < min (returnTime z ω) (exitTime A ω)}.indicator
        (fun ω ↦ ENNReal.ofReal (r (ω j))) ω ∂markovChainLaw (Measure.dirac z) κ := by
  have _ : Countable S := countable_of_isIrreducible_count (κ := κ); let _ := truncFintype z hA
  have hm : ∀ j : ℕ, Measurable fun ω : ℕ → S ↦
      {ω | (j : WithTop ℕ) < min (returnTime z ω) (exitTime A ω)}.indicator
        (fun ω ↦ ENNReal.ofReal (r (ω j))) ω := fun j ↦
    ((measurable_of_countable fun s ↦ ENNReal.ofReal (r s)).comp (measurable_pi_apply j)).indicator
      (measurableSet_lt_min_returnTime_exitTime z hA.countable.measurableSet j)
  rw [lintegral_tsum fun j ↦ (hm j).aemeasurable, tsum_eq_zero_add' CompleteLattice.summable]
  have h0 : ∫⁻ ω, {ω | ((0 : ℕ) : WithTop ℕ) < min (returnTime z ω) (exitTime A ω)}.indicator
      (fun ω ↦ ENNReal.ofReal (r (ω 0))) ω ∂markovChainLaw (Measure.dirac z) κ =
      ENNReal.ofReal (r z) := by
    rw [lintegral_congr_ae (by
      filter_upwards [markovChainLaw_dirac_ae_apply_zero κ z] with ω hω₀
      rw [Set.indicator_of_mem (zero_lt_min_returnTime_exitTime (hω₀ ▸ hzA)), hω₀]),
      MeasureTheory.lintegral_const, measure_univ, mul_one]
  have hsucc : ∀ j : ℕ,
      ∫⁻ ω, {ω | ((j + 1 : ℕ) : WithTop ℕ) < min (returnTime z ω) (exitTime A ω)}.indicator
          (fun ω ↦ ENNReal.ofReal (r (ω (j + 1)))) ω ∂markovChainLaw (Measure.dirac z) κ =
        ∑ y : TruncInterior z A, markovChainLaw (Measure.dirac z) κ
            {ω | ((j + 1 : ℕ) : WithTop ℕ) < min (returnTime z ω) (exitTime A ω) ∧
              ω (j + 1) = y.1} * ENNReal.ofReal (r y.1) := fun j ↦
    lintegral_indicator_lt_min_eq_sum κ z hA z (j + 1) (fun s ↦ ENNReal.ofReal (r s))
      (ae_of_all _ fun ω hlt ↦ by
        simp only [lt_min_returnTime_exitTime_iff] at hlt
        exact ⟨hlt.1 (j + 1) le_rfl, hlt.2 (j + 1) ⟨by omega, le_rfl⟩⟩)
  have hnu : ∀ x : TruncInterior z A, 0 ≤ truncNu κ z A x :=
    fun x ↦ truncNu_apply κ z A x ▸ transProb_nonneg κ z x.1
  rw [h0]; simp_rw [hsucc]
  rw [Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable), kappaLower_def,
    truncNuInvMul_eq_sum_mulInvVec]
  simp only [truncRestrict_apply]
  rw [ENNReal.ofReal_add (hr z hzA) (Finset.sum_nonneg fun y _ ↦
        mul_nonneg (truncMulInvVec_nonneg κ z hA hnu y) (hr y.1 y.2.1)),
    ENNReal.ofReal_sum_of_nonneg (fun y _ ↦
      mul_nonneg (truncMulInvVec_nonneg κ z hA hnu y) (hr y.1 y.2.1))]
  congr 1; refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [ENNReal.ofReal_mul (truncMulInvVec_nonneg κ z hA hnu y),
    truncMulInvVec_eq_expected_visits κ hA hzA y.2, ENNReal.tsum_mul_right,
    tsum_eq_zero_add' CompleteLattice.summable, prob_dirac_eval_zero_ne κ y.2.2 _, zero_add]

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space and finite `A` with `z ∈ A`, expected minimum stopping time
`E_z[min (returnTime z) (exitTime A)]` equals `ENNReal.ofReal (truncDenom κ z hA)`. -/
theorem truncDenom_eq_lintegral {z : S} {A : Set S} (hA : A.Finite) (hzA : z ∈ A) :
    ENNReal.ofReal (truncDenom κ z hA) = ∫⁻ ω, ENat.toENNReal (min (returnTime z ω) (exitTime A ω))
      ∂markovChainLaw (Measure.dirac z) κ := by
  have h := kappaLower_eq_lintegral κ hA hzA (r := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one)
  rw [kappaLower_def, show truncRestrict z A (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 from
    funext fun _ ↦ truncRestrict_apply .., ← truncDenom_def] at h
  rw [h]; refine lintegral_congr fun ω ↦ ?_
  rw [enat_toENNReal_min_eq_tsum (returnTime z ω) (exitTime A ω)]
  exact tsum_congr fun j ↦ by
    classical
    by_cases hj : (j : WithTop ℕ) < min (returnTime z ω) (exitTime A ω)
    · rw [Set.indicator_of_mem hj, Set.indicator_of_mem hj, ENNReal.ofReal_one]
    · rw [Set.indicator_of_notMem hj, Set.indicator_of_notMem hj]

private lemma lintegral_tsum_indicator_lt_min (z : S) {A : Set S} (hA : A.Finite)
    [Fintype (TruncInterior z A)] [DecidableEq (TruncInterior z A)] (x : TruncInterior z A)
    (g : S → ℝ≥0∞) :
    ∫⁻ ω, ∑' j : ℕ, {ω | (j : WithTop ℕ) < min (returnTime z ω) (exitTime A ω)}.indicator
        (fun ω ↦ g (ω j)) ω ∂markovChainLaw (Measure.dirac x.1) κ =
      ∑' j : ℕ, ∑ y : TruncInterior z A, ENNReal.ofReal ((truncMatrix κ z A ^ j) x y) * g y.1 := by
  have _ : Countable S := countable_of_isIrreducible_count (κ := κ)
  have hm : ∀ j : ℕ, Measurable fun ω : ℕ → S ↦
      {ω | (j : WithTop ℕ) < min (returnTime z ω) (exitTime A ω)}.indicator
        (fun ω ↦ g (ω j)) ω := fun j ↦
    ((measurable_of_countable g).comp (measurable_pi_apply j)).indicator
      (measurableSet_lt_min_returnTime_exitTime z hA.countable.measurableSet j)
  rw [lintegral_tsum fun j ↦ (hm j).aemeasurable]
  exact tsum_congr fun j ↦ by
    rw [lintegral_indicator_lt_min_eq_sum κ z hA x.1 j g (ae_mem_truncInterior_of_lt_min κ z x j)]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [truncMatrix_pow_eq_prob κ z hA j x y]

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space and finite `A`, expected nonnegative cost `v ≥ 0` before `min (returnTime z) (exitTime A)`
started from `x ∈ A \ {z}` equals `truncInvMulVec κ z hA v x`. -/
theorem truncInvMulVec_eq_lintegral (z : S) {A : Set S} (hA : A.Finite)
    {v : TruncInterior z A → ℝ} (hv : ∀ y, 0 ≤ v y) (x : TruncInterior z A) :
    ENNReal.ofReal (truncInvMulVec κ z hA v x) =
      ∫⁻ ω, ∑' j : ℕ, {ω | (j : WithTop ℕ) < min (returnTime z ω) (exitTime A ω)}.indicator
        (fun ω ↦ by classical exact if h : ω j ∈ A \ {z} then ENNReal.ofReal (v ⟨ω j, h⟩) else 0)
        ω ∂markovChainLaw (Measure.dirac x.1) κ := by
  classical
  let _ := truncFintype z hA
  let vExt : S → ℝ≥0∞ := fun s ↦ if h : s ∈ A \ {z} then ENNReal.ofReal (v ⟨s, h⟩) else 0
  change ENNReal.ofReal (truncInvMulVec κ z hA v x) =
    ∫⁻ ω, ∑' j : ℕ, {ω | (j : WithTop ℕ) < min (returnTime z ω) (exitTime A ω)}.indicator
      (fun ω ↦ vExt (ω j)) ω ∂markovChainLaw (Measure.dirac x.1) κ
  rw [lintegral_tsum_indicator_lt_min κ z hA x vExt, truncInvMulVec_eq_tsum,
    ENNReal.ofReal_tsum_of_nonneg]
  · refine tsum_congr fun j ↦ ?_; simp_rw [Matrix.mulVec, dotProduct]
    rw [ENNReal.ofReal_sum_of_nonneg fun y _ ↦ mul_nonneg (truncMatrix_pow_nonneg ..) (hv y)]
    exact Finset.sum_congr rfl fun y _ ↦ by
      dsimp only [vExt]; simp [y.2, ENNReal.ofReal_mul (truncMatrix_pow_nonneg ..)]
  · exact fun _ ↦ Finset.sum_nonneg fun y _ ↦ mul_nonneg (truncMatrix_pow_nonneg ..) (hv y)
  · simp_rw [Matrix.mulVec, dotProduct]
    exact summable_sum fun y _ ↦ (summable_truncMatrix_pow κ z A x y).mul_right (v y)

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space and finite `A`, started from any `x ∈ A`, `min (returnTime z ω) (exitTime A ω)` is finite
almost surely. -/
theorem ae_min_returnTime_exitTime_lt_top {z : S} {A : Set S} (hA : A.Finite)
    {x : S} (hxA : x ∈ A) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, min (returnTime z ω) (exitTime A ω) ≠ ⊤ := by
  classical
  have _ : Countable S := countable_of_isIrreducible_count (κ := κ); let _ := truncFintype z hA
  have hfin : ∫⁻ ω, ENat.toENNReal (min (returnTime z ω) (exitTime A ω))
      ∂markovChainLaw (Measure.dirac x) κ < ⊤ := by
    by_cases hxz : x = z
    · rw [hxz, ← truncDenom_eq_lintegral κ hA (hxz ▸ hxA)]; exact ENNReal.ofReal_lt_top
    · have heq : ∫⁻ ω, ENat.toENNReal (min (returnTime z ω) (exitTime A ω))
          ∂markovChainLaw (Measure.dirac x) κ =
          ∫⁻ ω, ∑' j : ℕ, {ω | (j : WithTop ℕ) < min (returnTime z ω) (exitTime A ω)}.indicator
            (fun ω ↦ (fun _ ↦ (1 : ℝ≥0∞)) (ω j)) ω ∂markovChainLaw (Measure.dirac x) κ :=
        lintegral_congr fun ω ↦ enat_toENNReal_min_eq_tsum (returnTime z ω) (exitTime A ω)
      rw [heq, lintegral_tsum_indicator_lt_min κ z hA ⟨x, hxA, hxz⟩ (fun _ ↦ 1)]
      simp_rw [mul_one, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ truncMatrix_pow_nonneg ..]
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ truncMatrix_pow_nonneg ..)
        (summable_sum fun y _ ↦ summable_truncMatrix_pow κ z A ⟨x, hxA, hxz⟩ y)]
      exact ENNReal.ofReal_lt_top
  have hm : AEMeasurable (fun ω ↦ ENat.toENNReal (min (returnTime z ω) (exitTime A ω)))
      (markovChainLaw (Measure.dirac x) κ) :=
    ((measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp
      ((measurable_returnTime z).min (measurable_exitTime hA.countable.measurableSet))).aemeasurable
  filter_upwards [ae_lt_top' hm hfin.ne] with ω hω
  exact fun htop ↦ hω.ne (ENat.toENNReal_eq_top.mpr htop)

private lemma truncInvMulVec_ret_eq_iUnion_prob {z : S} {A : Set S} (hA : A.Finite)
    (x : TruncInterior z A) : ENNReal.ofReal (truncInvMulVec κ z hA (truncRet κ z A) x) =
      markovChainLaw (Measure.dirac x.1) κ
        (⋃ j : ℕ, {ω | (j : WithTop ℕ) < min (returnTime z ω) (exitTime A ω) ∧ ω (j + 1) = z}) := by
  have _ : Countable S := countable_of_isIrreducible_count (κ := κ)
  let _ := truncFintype z hA; let _ := Classical.decEq (TruncInterior z A)
  let E : ℕ → Set (ℕ → S) := fun j ↦
    {ω | (j : WithTop ℕ) < min (returnTime z ω) (exitTime A ω) ∧ ω (j + 1) = z}
  have hEm : ∀ j, MeasurableSet (E j) := fun j ↦
    (measurableSet_lt_min_returnTime_exitTime z hA.countable.measurableSet j).inter
      ((measurableSet_singleton z).preimage (measurable_pi_apply (j + 1)))
  have hdisj : Pairwise (Disjoint on E) := fun a b hab ↦ Set.disjoint_left.mpr fun ω ha hb ↦
    hab (Nat.succ.inj (Nat.cast_inj.mp
      ((retEvent_eq_returnTime z A ha).symm.trans (retEvent_eq_returnTime z A hb))))
  rw [measure_iUnion hdisj hEm, truncInvMulVec_eq_tsum, ENNReal.ofReal_tsum_of_nonneg]
  · refine tsum_congr fun j ↦ ?_; simp_rw [Matrix.mulVec, dotProduct, truncRet_apply]
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg (truncMatrix_pow_nonneg ..)
        (transProb_nonneg κ _ z)),
      show E j = {ω : ℕ → S | (j : WithTop ℕ) < min (returnTime z ω) (exitTime A ω)} ∩
        (fun ω : ℕ → S ↦ ω (j + 1)) ⁻¹' {z} from rfl, prob_lt_min_inter_eval_succ κ z hA x j z]
    exact Finset.sum_congr rfl fun y _ ↦ by
      rw [ENNReal.ofReal_mul (truncMatrix_pow_nonneg ..), truncMatrix_pow_eq_prob κ z hA j x y,
        ofReal_transProb]
  · exact fun _ ↦ Finset.sum_nonneg fun y _ ↦
      mul_nonneg (truncMatrix_pow_nonneg ..) (truncRet_apply κ z A y ▸ transProb_nonneg κ y.1 z)
  · simp_rw [Matrix.mulVec, dotProduct]
    exact summable_sum fun y _ ↦ (summable_truncMatrix_pow κ z A x y).mul_right (truncRet κ z A y)

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space and finite `A` with `z ∈ A`, probability `P_x(τ(z) < T)` from `x ∈ A \ {z}` equals
`((I - \tilde B)^{-1} \tilde p)(x)`. -/
theorem truncInvMulVec_ret_eq_prob {z : S} {A : Set S} (hA : A.Finite) (hzA : z ∈ A)
    (x : TruncInterior z A) : ENNReal.ofReal (truncInvMulVec κ z hA (truncRet κ z A) x) =
      markovChainLaw (Measure.dirac x.1) κ {ω | returnTime z ω < exitTime A ω} := by
  rw [truncInvMulVec_ret_eq_iUnion_prob κ hA x]; congr 1
  ext ω; simp [returnTime_lt_exitTime_iff_exists z hzA ω]

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space and finite `A`, `((I - \tilde B)^{-1} \tilde p)(x) ≤ 1` for `x ∈ A \ {z}`. -/
theorem truncInvMulVec_ret_le_one {z : S} {A : Set S} (hA : A.Finite) (x : TruncInterior z A) :
    truncInvMulVec κ z hA (truncRet κ z A) x ≤ 1 :=
  ENNReal.ofReal_le_one.mp ((truncInvMulVec_ret_eq_iUnion_prob κ hA x).symm ▸ prob_le_one)

private lemma ae_exitTime_lt_iff_not_returnTime_lt {z : S} {A : Set S} (hA : A.Finite)
    (hzA : z ∈ A) {x : S} (hxA : x ∈ A) :
    {ω : ℕ → S | exitTime A ω < returnTime z ω} =ᵐ[markovChainLaw (Measure.dirac x) κ]
      {ω : ℕ → S | returnTime z ω < exitTime A ω}ᶜ := by
  filter_upwards [ae_min_returnTime_exitTime_lt_top κ hA hxA] with ω hfin
  refine ⟨fun hlt hge ↦ lt_asymm hlt hge, fun hnlt ↦ ?_⟩
  rcases lt_trichotomy (exitTime A ω) (returnTime z ω) with hlt | heq | hgt
  · exact hlt
  · exfalso
    have hne : returnTime z ω ≠ ⊤ := fun htop ↦ by rw [heq, htop, min_self] at hfin; exact hfin rfl
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
    exact apply_mem_compl_of_exitTime_eq (heq.trans hm.symm)
      ((apply_eq_of_returnTime_eq hm.symm) ▸ hzA)
  · exact absurd hgt hnlt

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space and finite `A` with `z ∈ A`, exit-before-return probability from `x ∈ A \ {z}` equals
`1 - ((I - \tilde B)^{-1} \tilde p)(x)`. -/
theorem prob_exitTime_lt_returnTime_of_mem_diff {z : S} {A : Set S} (hA : A.Finite)
    (hzA : z ∈ A) (x : TruncInterior z A) :
    markovChainLaw (Measure.dirac x.1) κ {ω | exitTime A ω < returnTime z ω} =
      ENNReal.ofReal (1 - truncInvMulVec κ z hA (truncRet κ z A) x) := by
  have _ : Countable S := countable_of_isIrreducible_count (κ := κ)
  have hm : MeasurableSet {ω : ℕ → S | returnTime z ω < exitTime A ω} :=
    measurableSet_lt (measurable_returnTime z) (measurable_exitTime hA.countable.measurableSet)
  have hnn : 0 ≤ truncInvMulVec κ z hA (truncRet κ z A) x :=
    truncInvMulVec_nonneg κ z hA (truncInv_nonneg κ z hA) (fun y ↦ transProb_nonneg κ y.1 z) x
  rw [measure_congr (ae_exitTime_lt_iff_not_returnTime_lt κ hA hzA x.2.1),
    prob_compl_eq_one_sub hm, ← truncInvMulVec_ret_eq_prob κ hA hzA x,
    ENNReal.ofReal_sub 1 hnn, ENNReal.ofReal_one]

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space and finite `A` with `z ∈ A`, `ENNReal.ofReal (truncBeta κ z hA)` equals `P_z(τ(z) < T)`. -/
theorem truncBeta_eq_prob {z : S} {A : Set S} (hA : A.Finite) (hzA : z ∈ A) :
    ENNReal.ofReal (truncBeta κ z hA) =
      markovChainLaw (Measure.dirac z) κ {ω | returnTime z ω < exitTime A ω} := by
  have _ : Countable S := countable_of_isIrreducible_count (κ := κ); let _ := truncFintype z hA
  have hAm := hA.countable.measurableSet
  let E : Set (ℕ → S) := {η | returnTime z η < exitTime A η}
  have hEm : MeasurableSet E := measurableSet_lt (measurable_returnTime z) (measurable_exitTime hAm)
  have hsplit : {ω : ℕ → S | returnTime z ω < exitTime A ω} =ᵐ[markovChainLaw (Measure.dirac z) κ]
      {ω | ω 1 = z} ∪ (fun ω : ℕ → S ↦ ω 1) ⁻¹' (A \ {z}) ∩ (shift S)^[1] ⁻¹' E := by
    filter_upwards [markovChainLaw_dirac_ae_apply_zero κ z] with ω hω₀
    simp only [E, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
      returnTime_lt_exitTime_iff_exists z hzA]
    refine ⟨?_, ?_⟩
    · rintro ⟨_ | k, hk, hω⟩
      · exact Or.inl hω
      · rw [lt_min_returnTime_exitTime_shift_one_iff z A k (hω₀ ▸ hzA)] at hk
        exact Or.inr ⟨hk.1, k, hk.2, hω⟩
    · rintro (h1 | ⟨h1, k, hk, hω⟩)
      · exact ⟨0, zero_lt_min_returnTime_exitTime (hω₀ ▸ hzA), h1⟩
      · exact ⟨k + 1, (lt_min_returnTime_exitTime_shift_one_iff z A k (hω₀ ▸ hzA)).mpr ⟨h1, hk⟩, hω⟩
  have hm2 : MeasurableSet ((fun ω : ℕ → S ↦ ω 1) ⁻¹' (A \ {z}) ∩ (shift S)^[1] ⁻¹' E) :=
    ((hAm.diff (measurableSet_singleton z)).preimage (measurable_pi_apply 1)).inter
      (hEm.preimage (measurable_shift_iterate 1))
  have hdisj : Disjoint {ω : ℕ → S | ω 1 = z}
      ((fun ω : ℕ → S ↦ ω 1) ⁻¹' (A \ {z}) ∩ (shift S)^[1] ⁻¹' E) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.2 h1
  rw [measure_congr hsplit, measure_union hdisj hm2, prob_dirac_z_eval_one_inter_shift κ z hEm,
    show markovChainLaw (Measure.dirac z) κ {ω | ω 1 = z} = κ z {z} by
      rw [Measure.markovChainLaw_setOf_apply_eq_comp, pow_one, Measure.dirac_bind κ.measurable]]
  have hnn : ∀ x : TruncInterior z A,
      0 ≤ truncNu κ z A x * truncInvMulVec κ z hA (truncRet κ z A) x := fun x ↦
    mul_nonneg (truncNu_apply κ z A x ▸ transProb_nonneg κ z x.1)
      (truncInvMulVec_nonneg κ z hA (truncInv_nonneg κ z hA) (fun y ↦ transProb_nonneg κ y.1 z) x)
  rw [truncBeta_def, truncNuInvMul_def, tsum_fintype, ENNReal.ofReal_add (transProb_nonneg κ z z)
      (Finset.sum_nonneg fun x _ ↦ hnn x), ofReal_transProb,
    ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hnn x)]
  congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [truncNu_apply, ENNReal.ofReal_mul (transProb_nonneg κ z x.1), ofReal_transProb,
    truncInvMulVec_ret_eq_prob κ hA hzA x]

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space and finite `A`, `0 ≤ truncBeta κ z hA`. -/
theorem truncBeta_nonneg (z : S) {A : Set S} (hA : A.Finite) : 0 ≤ truncBeta κ z hA :=
  truncBeta_def κ z hA ▸ add_nonneg (transProb_nonneg κ z z)
    (truncNuInvMul_nonneg κ z hA (truncInv_nonneg κ z hA) (fun y ↦ transProb_nonneg κ y.1 z))

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space and finite `A`, `truncBeta κ z hA ≤ 1`. -/
theorem truncBeta_le_one (z : S) {A : Set S} (hA : A.Finite) : truncBeta κ z hA ≤ 1 := by
  have _ : Countable S := countable_of_isIrreducible_count (κ := κ); let _ := truncFintype z hA
  rw [truncBeta_def, truncNuInvMul_def, tsum_fintype]
  have hle : ∑ x : TruncInterior z A,
        truncNu κ z A x * truncInvMulVec κ z hA (truncRet κ z A) x ≤
      ∑ x : TruncInterior z A, transProb κ z x.1 := Finset.sum_le_sum fun x _ ↦
    truncNu_apply κ z A x ▸ mul_le_of_le_one_right (transProb_nonneg κ z x.1)
      (truncInvMulVec_ret_le_one κ hA x)
  have hsub := sum_truncInterior_transProb_le_one_sub κ z (A := A) z (fun h ↦ h.2 rfl)
  linarith

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space and finite `A` with `z ∈ A`, exit-before-return probability from `z` equals
`ENNReal.ofReal (1 - truncBeta κ z hA)`. -/
theorem prob_exitTime_lt_returnTime_self {z : S} {A : Set S} (hA : A.Finite) (hzA : z ∈ A) :
    markovChainLaw (Measure.dirac z) κ {ω | exitTime A ω < returnTime z ω} =
      ENNReal.ofReal (1 - truncBeta κ z hA) := by
  have _ : Countable S := countable_of_isIrreducible_count (κ := κ)
  have hm : MeasurableSet {ω : ℕ → S | returnTime z ω < exitTime A ω} :=
    measurableSet_lt (measurable_returnTime z) (measurable_exitTime hA.countable.measurableSet)
  rw [measure_congr (ae_exitTime_lt_iff_not_returnTime_lt κ hA hzA hzA),
    prob_compl_eq_one_sub hm, ← truncBeta_eq_prob κ hA hzA,
    ENNReal.ofReal_sub 1 (truncBeta_nonneg κ z hA), ENNReal.ofReal_one]

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space and finite `A` with `z ∈ A`, path-space ratio formula for `truncProb κ z hA y`. -/
theorem truncProb_eq_ratio {z : S} {A : Set S} (hA : A.Finite) (hzA : z ∈ A) (y : S) :
    ENNReal.ofReal (truncProb κ z hA y) =
      (∑' j : ℕ, markovChainLaw (Measure.dirac z) κ
          {ω | (j : WithTop ℕ) < min (returnTime z ω) (exitTime A ω) ∧ ω j = y}) /
        ∫⁻ ω, ENat.toENNReal (min (returnTime z ω) (exitTime A ω))
          ∂markovChainLaw (Measure.dirac z) κ := by
  rw [← truncDenom_eq_lintegral κ hA hzA]
  by_cases hyz : y = z
  · rw [hyz, truncProb_self, ENNReal.ofReal_inv_of_pos (truncDenom_pos κ z hA), ← one_div]
    congr 1; rw [tsum_eq_zero_add' CompleteLattice.summable]
    have hae : {ω : ℕ → S |
        ((0 : ℕ) : WithTop ℕ) < min (returnTime z ω) (exitTime A ω) ∧ ω 0 = z} =ᵐ[
          markovChainLaw (Measure.dirac z) κ] Set.univ := by
      filter_upwards [markovChainLaw_dirac_ae_apply_zero κ z] with ω hω₀
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨zero_lt_min_returnTime_exitTime (hω₀ ▸ hzA), hω₀⟩⟩
    have hsucc : ∀ j : ℕ, markovChainLaw (Measure.dirac z) κ {ω | ((j + 1 : ℕ) : WithTop ℕ) <
        min (returnTime z ω) (exitTime A ω) ∧ ω (j + 1) = z} = 0 := fun j ↦
      measure_mono_null (fun ω hω ↦ (lt_returnTime_iff z (j + 1) ω).mp
        (lt_of_lt_of_le hω.1 (min_le_left _ _)) (j + 1) ⟨by omega, le_rfl⟩ hω.2) measure_empty
    rw [measure_congr hae, measure_univ]; simp only [hsucc, tsum_zero, add_zero]
  · by_cases hyA : y ∈ A
    · rw [truncProb_of_mem_diff κ z hA ⟨hyA, hyz⟩,
        ENNReal.ofReal_div_of_pos (truncDenom_pos κ z hA),
        truncMulInvVec_eq_expected_visits κ hA hzA ⟨hyA, hyz⟩]
    · rw [truncProb_of_notMem κ z hA hyA hyz, ENNReal.ofReal_zero]
      have hzero : ∀ j : ℕ, markovChainLaw (Measure.dirac z) κ
          {ω | (j : WithTop ℕ) < min (returnTime z ω) (exitTime A ω) ∧ ω j = y} = 0 := fun j ↦
        measure_mono_null (fun ω hω ↦
          hyA (hω.2 ▸ (lt_exitTime_iff A j ω).mp (lt_of_lt_of_le hω.1 (min_le_right _ _)) j le_rfl))
          measure_empty
      simp only [hzero, tsum_zero, ENNReal.zero_div]

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space and finite `A`, `truncMeasure κ z hA` is a probability measure on `S`. -/
theorem isProbabilityMeasure_truncMeasure (z : S) {A : Set S} (hA : A.Finite) :
    IsProbabilityMeasure (truncMeasure κ z hA) := by
  classical
  have _ : Countable S := countable_of_isIrreducible_count (κ := κ); let _ := truncFintype z hA
  refine ⟨?_⟩
  rw [truncMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [show ∀ y : S, (ENNReal.ofReal (truncProb κ z hA y) • Measure.dirac y) Set.univ =
      ENNReal.ofReal (truncProb κ z hA y) from fun _ ↦ by simp]
  let s : Finset S := insert z (hA.toFinset.erase z)
  have hsub : ∀ y ∉ s, truncProb κ z hA y = 0 := fun y hy ↦ truncProb_of_notMem κ z hA (fun hyA ↦
    hy (if hyz : y = z then hyz ▸ Finset.mem_insert_self z _
      else Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyz, hA.mem_toFinset.mpr hyA⟩)))
    (fun hyz ↦ hy (hyz ▸ Finset.mem_insert_self z _))
  have hsum_real : ∑ y ∈ s, truncProb κ z hA y = 1 := by
    rw [Finset.sum_insert (Finset.notMem_erase z _), truncProb_self]
    have hdiff : ∑ y ∈ hA.toFinset.erase z, truncProb κ z hA y =
        ∑ y : TruncInterior z A, truncMulInvVec κ z hA (truncNu κ z A) y / truncDenom κ z hA :=
      (sum_erase_eq_sum_truncInterior hA _).trans
        (Finset.sum_congr rfl fun y _ ↦ truncProb_of_mem_diff κ z hA y.2)
    have hnu := truncNuInvMul_eq_sum_mulInvVec κ z hA (fun _ ↦ (1 : ℝ))
    simp only [mul_one] at hnu
    rw [hdiff, ← Finset.sum_div, ← hnu, inv_eq_one_div, ← add_div,
      div_eq_one_iff_eq (truncDenom_pos κ z hA).ne']
    exact (truncDenom_def κ z hA).symm
  rw [tsum_eq_sum (s := s) (fun y hy ↦ by rw [hsub y hy, ENNReal.ofReal_zero]),
    ← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ truncProb_nonneg κ z hA y), hsum_real,
    ENNReal.ofReal_one]

end Irred
end TruncationPathSpace

end Papers.arxiv_2505_03157
