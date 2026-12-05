module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter W. Glynn and Zeyu Zheng, "A Regeneration-based a Posteriori Error Bound for a Markov Chain
Stationary Distribution Truncation Algorithm", arXiv:2505.03157v1,
https://arxiv.org/abs/2505.03157v1. Original paper copyright (c) 2025 Peter W. Glynn and Zeyu Zheng,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2505_03157.TruncationPathSpace

import TauCeti.Probability.Kernel.Invariance

/-!
# Truncation Convergence, Fixed-State Augmentation, and Null Recurrence

Formalizes Proposition 1 (`tendsto_truncProb_of_exhaustion`), Remark 1 fixed-state augmentation
(`fixedStateAugmentedKernel`, `isInvariant_truncMeasure_fixedStateAugmentedKernel`,
`eq_truncMeasure_of_invariant_fixedStateAugmentedKernel`), and Remark 2 null-recurrent ratio
convergence `(8)` (`eq26_null_recurrent_ratio`, `tendsto_truncProb_div_of_isNullRecurrent`) from
Section 2 (`lines 270–308`) of `main.tex` (`arXiv:2505.03157`).
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Set
open TauCeti.Probability
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_2505_03157

/-! ### 1. Proposition 1, fixed-state augmentation (Remark 1), and null recurrence (Remark 2) -/

section ConvergenceAndRemarks
variable {S : Type*} [MeasurableSpace S]

omit [MeasurableSpace S] in
private lemma exists_lt_exitTime_of_iUnion {A : ℕ → Set S} (hmono : Monotone A)
    (hUnion : ⋃ n, A n = Set.univ) (M : ℕ) (ω : ℕ → S) :
    ∃ N : ℕ, ∀ n ≥ N, (M : WithTop ℕ) < exitTime (A n) ω := by
  choose f hf using fun k : ℕ ↦ Set.mem_iUnion.mp (hUnion ▸ Set.mem_univ (ω k))
  refine ⟨(Finset.range (M + 1)).sup f, fun n hn ↦ ?_⟩; rw [lt_exitTime_iff]
  exact fun k hk ↦ hmono ((Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans hn)
    (hf k)

private lemma summable_ite_singleton {S : Type*} (z : S) (c : ℝ) :
    Summable (fun w : S ↦ by classical exact if w = z then c else 0) := by
  classical
  exact summable_of_ne_finset_zero (s := {z}) fun w hw ↦
    ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ Finset.mem_singleton_self z) hw

/-- Fixed-state augmented transition matrix `\tilde P` agreeing with `κ` inside `A \ {z}`,
redirecting `Aᶜ`-transitions from `A` to `z`, and resetting from `Aᶜ` directly to `z`. -/
noncomputable def fixedStateAugmentedMatrix (κ : Kernel S S) (z : S) (A : Set S)
    (x y : S) : ℝ := by
  classical
  exact if x ∈ A then if y = z then ∑' w : S, (A \ {z})ᶜ.indicator (transProb κ x) w
    else if y ∈ A then transProb κ x y else 0 else if y = z then 1 else 0

/-- Definitional expansion of `fixedStateAugmentedMatrix`. -/
theorem fixedStateAugmentedMatrix_def (κ : Kernel S S) (z : S) (A : Set S) (x y : S) :
    fixedStateAugmentedMatrix κ z A x y = by
      classical
      exact if x ∈ A then if y = z then ∑' w : S, (A \ {z})ᶜ.indicator (transProb κ x) w
        else if y ∈ A then transProb κ x y else 0 else if y = z then 1 else 0 := rfl

/-- Off-`A` row evaluation of `fixedStateAugmentedMatrix`. -/
@[simp, grind =]
theorem fixedStateAugmentedMatrix_apply_of_notMem (κ : Kernel S S) (z : S) {A : Set S}
    {x : S} (hx : x ∉ A) (y : S) [Decidable (y = z)] :
    fixedStateAugmentedMatrix κ z A x y = if y = z then 1 else 0 := by
  classical
  rw [fixedStateAugmentedMatrix_def, ite_eq_right_iff.mpr fun h ↦ absurd h hx]; split_ifs <;> rfl

/-- Interior evaluation of `fixedStateAugmentedMatrix` for `x ∈ A` and `y ∈ A \ {z}`. -/
@[simp, grind =]
theorem fixedStateAugmentedMatrix_apply_of_mem_diff (κ : Kernel S S) (z : S) {A : Set S}
    {x y : S} (hx : x ∈ A) (hy : y ∈ A \ {z}) :
    fixedStateAugmentedMatrix κ z A x y = transProb κ x y := by
  classical
  have hyz : y ≠ z := fun h ↦ hy.2 (Set.mem_singleton_iff.mpr h)
  simp [fixedStateAugmentedMatrix_def, hx, hyz, hy.1]

/-- Column-`z` evaluation of `fixedStateAugmentedMatrix` when `x ∈ A`. -/
@[simp, grind =]
theorem fixedStateAugmentedMatrix_apply_self (κ : Kernel S S) (z : S) {A : Set S}
    {x : S} (hx : x ∈ A) :
    fixedStateAugmentedMatrix κ z A x z = ∑' w : S, (A \ {z})ᶜ.indicator (transProb κ x) w := by
  classical
  rw [fixedStateAugmentedMatrix_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- For a Markov kernel `κ` on a countable `[MeasurableSingletonClass S]` space, column-`z`
evaluation when `z ∈ A` and `x ∈ A`: `P(x, z) + ∑_{w ∈ Aᶜ} P(x, w)`. -/
theorem fixedStateAugmentedMatrix_apply_self_of_mem [Countable S] [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsMarkovKernel κ] {z : S} {A : Set S} (hzA : z ∈ A) {x : S} (hx : x ∈ A) :
    fixedStateAugmentedMatrix κ z A x z =
      transProb κ x z + ∑' w : S, Aᶜ.indicator (transProb κ x) w := by
  classical
  rw [fixedStateAugmentedMatrix_apply_self κ z hx]
  have hsplit : (A \ {z})ᶜ = insert z Aᶜ := by ext w; simp; tauto
  have hind : ∀ w : S, (insert z Aᶜ).indicator (transProb κ x) w =
      (if w = z then transProb κ x z else 0) + Aᶜ.indicator (transProb κ x) w := fun w ↦ by
    by_cases hwz : w = z
    · rw [hwz, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        Set.indicator_of_mem (s := insert z Aᶜ) (Set.mem_insert z Aᶜ),
        Set.indicator_of_notMem (s := Aᶜ) (fun h ↦ h hzA), add_zero]
    · by_cases hwA : w ∈ Aᶜ <;> simp [hwz, hwA]
  rw [hsplit]; simp_rw [hind]
  rw [Summable.tsum_add (summable_ite_singleton z _) ((summable_transProb κ x).indicator Aᶜ),
    tsum_ite_eq]

/-- Exterior-target evaluation of `fixedStateAugmentedMatrix` for `x ∈ A` and `y ∉ A ∪ {z}`. -/
@[simp, grind =]
theorem fixedStateAugmentedMatrix_apply_notMem_of_mem (κ : Kernel S S) (z : S) {A : Set S}
    {x y : S} (hx : x ∈ A) (hyA : y ∉ A) (hyz : y ≠ z) :
    fixedStateAugmentedMatrix κ z A x y = 0 := by
  classical
  rw [fixedStateAugmentedMatrix_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h,
    ite_eq_right_iff.mpr fun h ↦ absurd h hyz, ite_eq_right_iff.mpr fun h ↦ absurd h hyA]

/-- For a Markov kernel `κ` on a countable `[MeasurableSingletonClass S]` space,
`fixedStateAugmentedMatrix κ z A` is a row-stochastic matrix. -/
theorem isStochasticMatrix_fixedStateAugmentedMatrix [Countable S] [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsMarkovKernel κ] (z : S) (A : Set S) :
    IsStochasticMatrix (fixedStateAugmentedMatrix κ z A) := by
  classical
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · by_cases hx : x ∈ A
    · by_cases hyz : y = z
      · rw [hyz, fixedStateAugmentedMatrix_apply_self κ z hx]
        exact tsum_nonneg fun w ↦ Set.indicator_nonneg (fun _ _ ↦ transProb_nonneg κ x _) w
      · by_cases hyA : y ∈ A
        · exact (fixedStateAugmentedMatrix_apply_of_mem_diff κ z hx ⟨hyA, hyz⟩).symm ▸
            transProb_nonneg κ x y
        · rw [fixedStateAugmentedMatrix_apply_notMem_of_mem κ z hx hyA hyz]
    · rw [fixedStateAugmentedMatrix_apply_of_notMem κ z hx y]; split_ifs <;> norm_num
  · by_cases hx : x ∈ A
    · have hrow : fixedStateAugmentedMatrix κ z A x = fun y : S ↦
          (if y = z then ∑' w : S, (A \ {z})ᶜ.indicator (transProb κ x) w else 0) +
            (A \ {z}).indicator (transProb κ x) y := funext fun y ↦ by
        by_cases hyz : y = z
        · subst hyz; simp [hx, Set.indicator_of_notMem]
        · by_cases hyA : y ∈ A <;> simp [hx, hyz, hyA]
      have hst := summable_transProb κ x
      have hs1 := summable_ite_singleton z (∑' w : S, (A \ {z})ᶜ.indicator (transProb κ x) w)
      have hs2 : Summable ((A \ {z}).indicator (transProb κ x)) := hst.indicator _
      have hsum1 : ∑' w : S, ((A \ {z}).indicator (transProb κ x) w +
            (A \ {z})ᶜ.indicator (transProb κ x) w) = ∑' w : S, transProb κ x w :=
        tsum_congr fun w ↦ by by_cases hw : w ∈ A \ {z} <;> simp [hw]
      rw [hrow]; refine ⟨hs1.add hs2, ?_⟩
      rw [Summable.tsum_add hs1 hs2, tsum_ite_eq, add_comm,
        ← Summable.tsum_add hs2 (hst.indicator _), hsum1, tsum_transProb_eq_one]
    · rw [show fixedStateAugmentedMatrix κ z A x = fun y ↦ if y = z then 1 else 0 from
        funext fun y ↦ fixedStateAugmentedMatrix_apply_of_notMem κ z hx y]
      exact ⟨summable_ite_singleton z 1, tsum_ite_eq z 1⟩

/-- Transition kernel on a countable `[MeasurableSingletonClass S]` space induced by
`fixedStateAugmentedMatrix κ z A`. -/
noncomputable def fixedStateAugmentedKernel [Countable S] [MeasurableSingletonClass S]
    (κ : Kernel S S) (z : S) (A : Set S) : Kernel S S :=
  transitionKernelOfMatrix (fixedStateAugmentedMatrix κ z A)

/-- Definitional expansion of `fixedStateAugmentedKernel` on a countable
`[MeasurableSingletonClass S]` space. -/
theorem fixedStateAugmentedKernel_def [Countable S] [MeasurableSingletonClass S]
    (κ : Kernel S S) (z : S) (A : Set S) :
    fixedStateAugmentedKernel κ z A = transitionKernelOfMatrix (fixedStateAugmentedMatrix κ z A) :=
  rfl

/-- Singleton transition mass of `fixedStateAugmentedKernel` on a countable
`[MeasurableSingletonClass S]` space. -/
@[simp, grind =]
theorem fixedStateAugmentedKernel_apply_singleton [Countable S] [MeasurableSingletonClass S]
    (κ : Kernel S S) (z : S) (A : Set S) (x y : S) :
    fixedStateAugmentedKernel κ z A x {y} =
      ENNReal.ofReal (fixedStateAugmentedMatrix κ z A x y) := by
  rw [fixedStateAugmentedKernel_def, transitionKernelOfMatrix_apply_singleton]

/-- For a Markov kernel `κ` on a countable `[MeasurableSingletonClass S]` space,
`fixedStateAugmentedKernel κ z A` is a Markov kernel. -/
theorem isMarkovKernel_fixedStateAugmentedKernel [Countable S] [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsMarkovKernel κ] (z : S) (A : Set S) :
    IsMarkovKernel (fixedStateAugmentedKernel κ z A) :=
  isMarkovKernel_transitionKernelOfMatrix (isStochasticMatrix_fixedStateAugmentedMatrix κ z A)

private lemma tsum_mul_fixedStateAugmentedMatrix_mem_diff (κ : Kernel S S) {z : S} {A : Set S}
    (hA : A.Finite) (hzA : z ∈ A) [Fintype (TruncInterior z A)]
    (g : S → ℝ) (hg : ∀ x ∉ A, g x = 0) {y : S} (hy : y ∈ A \ {z}) :
    ∑' x : S, g x * fixedStateAugmentedMatrix κ z A x y =
      g z * truncNu κ z A ⟨y, hy⟩ +
        ∑ x : TruncInterior z A, g x.1 * truncMatrix κ z A x ⟨y, hy⟩ := by
  classical
  rw [tsum_eq_sum (s := hA.toFinset) fun x hx ↦ by
      rw [hg x (fun h ↦ hx (hA.mem_toFinset.mpr h)), zero_mul],
    ← Finset.add_sum_erase _ _ (hA.mem_toFinset.mpr hzA),
    fixedStateAugmentedMatrix_apply_of_mem_diff κ z hzA hy, truncNu_apply,
    sum_erase_eq_sum_truncInterior hA (fun x ↦ g x * fixedStateAugmentedMatrix κ z A x y)]
  congr 1; exact Finset.sum_congr rfl fun x _ ↦ by
    rw [fixedStateAugmentedMatrix_apply_of_mem_diff κ z x.2.1 hy, truncMatrix_apply]

section Irred
variable [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
variable [κ.IsIrreducible Measure.count]

private lemma tendsto_trunc_visits_excursionMeasure (z : S) {A : ℕ → Set S}
    (hAfin : ∀ n, (A n).Finite) (hmono : Monotone A) (hUnion : ⋃ n, A n = Set.univ) (y : S) :
    Tendsto (fun n ↦ ∑' j : ℕ, markovChainLaw (Measure.dirac z) κ
        {ω | (j : WithTop ℕ) < min (returnTime z ω) (exitTime (A n) ω) ∧ ω j = y})
      atTop (nhds (κ.excursionMeasure z {y})) := by
  have _ : Countable S := countable_of_isIrreducible_count (κ := κ)
  let E : ℕ → ℕ → Set (ℕ → S) := fun n j ↦
    {ω | (j : WithTop ℕ) < min (returnTime z ω) (exitTime (A n) ω) ∧ ω j = y}
  have hmE : ∀ n j, MeasurableSet (E n j) := fun n j ↦
    (measurableSet_lt_min_returnTime_exitTime z (hAfin n).countable.measurableSet j).inter
      ((measurableSet_singleton y).preimage (measurable_pi_apply j))
  let f : ℕ → (ℕ → S) → ℝ≥0∞ := fun n ω ↦ ∑' j : ℕ, (E n j).indicator (fun _ ↦ 1) ω
  have hhex : ∀ m n, m ≤ n → ∀ ω, exitTime (A m) ω ≤ exitTime (A n) ω := fun m n hmn ω ↦ by
    rw [exitTime_def, exitTime_def]
    exact hittingAfter_anti _ 0 (Set.compl_subset_compl.mpr (hmono hmn)) ω
  have hfmono_j : ∀ j ω m n, m ≤ n →
      (E m j).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ≤ (E n j).indicator (fun _ ↦ 1) ω :=
    fun j ω m n hmn ↦ by
      by_cases h : ω ∈ E m j
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (s := E n j)
          ⟨lt_of_lt_of_le h.1 (min_le_min le_rfl (hhex m n hmn _)), h.2⟩]
      · rw [Set.indicator_of_notMem h]; exact zero_le
  have hfmono : Monotone f := fun _ _ hmn ω ↦ tsum_le_tsum fun j ↦ hfmono_j j ω _ _ hmn
  have heq_n : ∀ n : ℕ, (∑' j : ℕ, markovChainLaw (Measure.dirac z) κ (E n j)) =
      ∫⁻ ω, f n ω ∂markovChainLaw (Measure.dirac z) κ := fun n ↦ by
    dsimp only [f]; rw [lintegral_tsum fun j ↦ (measurable_const.indicator (hmE n j)).aemeasurable]
    exact tsum_congr fun j ↦ by
      rw [lintegral_indicator (hmE n j), MeasureTheory.setLIntegral_const, one_mul]
  have hsup : ∀ ω : ℕ → S, (⨆ n : ℕ, f n ω) =
      ∑' j : ℕ, {ω | (j : WithTop ℕ) < returnTime z ω ∧ ω j = y}.indicator (fun _ ↦ 1) ω := by
    intro ω; rw [show (⨆ n : ℕ, f n ω) = ∑' j : ℕ, ⨆ n : ℕ, (E n j).indicator (fun _ ↦ 1) ω by
      simp_rw [f, ← lintegral_count]
      exact (lintegral_iSup (fun _ ↦ measurable_of_countable _)
        (fun _ _ hmn j ↦ hfmono_j j ω _ _ hmn)).symm]
    refine tsum_congr fun j ↦ ?_
    by_cases hj : (j : WithTop ℕ) < returnTime z ω ∧ ω j = y
    · obtain ⟨N, hN⟩ := exists_lt_exitTime_of_iUnion hmono hUnion j ω
      rw [Set.indicator_of_mem hj]
      refine le_antisymm (iSup_le fun n ↦ ?_) (le_iSup_of_le N
        (by rw [Set.indicator_of_mem (s := E N j) ⟨lt_min hj.1 (hN N le_rfl), hj.2⟩]))
      by_cases hn : ω ∈ E n j
      · rw [Set.indicator_of_mem hn]
      · rw [Set.indicator_of_notMem hn]; exact zero_le_one
    · simp_rw [fun n ↦ Set.indicator_of_notMem (s := E n j) (fun (h : ω ∈ E n j) ↦
        hj ⟨lt_of_lt_of_le h.1 (min_le_left _ _), h.2⟩) (fun _ ↦ (1 : ℝ≥0∞)),
        iSup_const, Set.indicator_of_notMem (show ω ∉ {ω : ℕ → S |
          (j : WithTop ℕ) < returnTime z ω ∧ ω j = y} from hj)]
  have hm_ret : ∀ j : ℕ, MeasurableSet {ω : ℕ → S | (j : WithTop ℕ) < returnTime z ω ∧ ω j = y} :=
    fun j ↦ (measurableSet_lt_returnTime z j).inter
      ((measurableSet_singleton y).preimage (measurable_pi_apply j))
  have hlim_eq : (⨆ n : ℕ, ∫⁻ ω, f n ω ∂markovChainLaw (Measure.dirac z) κ) =
      κ.excursionMeasure z {y} := by
    dsimp only [f]
    rw [← lintegral_iSup (fun n ↦ Measurable.tsum fun j ↦ measurable_const.indicator (hmE n j))
        hfmono, lintegral_congr hsup, lintegral_tsum fun j ↦
        (measurable_const.indicator (hm_ret j)).aemeasurable,
      excursionMeasure_apply κ z (measurableSet_singleton y)]
    refine tsum_congr fun j ↦ ?_
    rw [lintegral_indicator (hm_ret j), MeasureTheory.setLIntegral_const, one_mul, returnTime_def]
    rfl
  rw [show (fun n ↦ ∑' j : ℕ, markovChainLaw (Measure.dirac z) κ
        {ω | (j : WithTop ℕ) < min (returnTime z ω) (exitTime (A n) ω) ∧ ω j = y}) =
      fun n ↦ ∫⁻ ω, f n ω ∂markovChainLaw (Measure.dirac z) κ from funext heq_n, ← hlim_eq]
  exact tendsto_atTop_iSup fun _ _ hmn ↦ lintegral_mono fun ω ↦ hfmono hmn ω

private lemma tendsto_truncDenom_meanReturnTime {z : S} {A : ℕ → Set S}
    (hAfin : ∀ n, (A n).Finite) (hzA : z ∈ A 0) (hmono : Monotone A)
    (hUnion : ⋃ n, A n = Set.univ) :
    Tendsto (fun n ↦ ENNReal.ofReal (truncDenom κ z (hAfin n)))
      atTop (nhds (κ.meanReturnTime z)) := by
  have _ : Countable S := countable_of_isIrreducible_count (κ := κ)
  let f : ℕ → (ℕ → S) → ℝ≥0∞ := fun n ω ↦ ENat.toENNReal (min (returnTime z ω) (exitTime (A n) ω))
  have hmeas : ∀ n : ℕ, Measurable (f n) := fun n ↦
    (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp
      ((measurable_returnTime z).min (measurable_exitTime (hAfin n).countable.measurableSet))
  have hfmono : Monotone f := fun _ _ hmn ω ↦ ENat.toENNReal_mono (min_le_min le_rfl (by
    rw [exitTime_def, exitTime_def]
    exact hittingAfter_anti _ 0 (Set.compl_subset_compl.mpr (hmono hmn)) ω))
  have hiSup : ∀ ω : ℕ → S, (⨆ n : ℕ, f n ω) = ENat.toENNReal (returnTime z ω) := fun ω ↦ by
    rcases eq_or_ne (returnTime z ω) ⊤ with htop | hne
    · rw [ENat.toENNReal_eq_top.mpr htop, eq_top_iff]
      refine le_iSup_iff.mpr fun b hb ↦ not_lt.mp fun hlt ↦ ?_
      obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt (lt_top_iff_ne_top.mp hlt)
      obtain ⟨N, hN⟩ := exists_lt_exitTime_of_iUnion hmono hUnion M ω
      exact lt_irrefl b (lt_of_lt_of_le hM (((ENat.toENNReal_coe M).symm.trans_le
        (ENat.toENNReal_mono (le_min (htop ▸ le_top) (hN N le_rfl).le))).trans (hb N)))
    · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
      obtain ⟨N, hN⟩ := exists_lt_exitTime_of_iUnion hmono hUnion m ω
      have hmin : (min (returnTime z ω) (exitTime (A N) ω) : ℕ∞) = returnTime z ω :=
        min_eq_left (hm ▸ (hN N le_rfl).le)
      exact le_antisymm (iSup_le fun n ↦ ENat.toENNReal_mono (min_le_left _ _))
        (le_iSup_of_le N (by dsimp only [f]; rw [hmin]))
  have hlim_eq : (⨆ n : ℕ, ∫⁻ ω, f n ω ∂markovChainLaw (Measure.dirac z) κ) =
      κ.meanReturnTime z := by
    rw [← lintegral_iSup hmeas hfmono, meanReturnTime_def, ← returnTime_def]
    exact lintegral_congr hiSup
  simp_rw [fun n ↦ truncDenom_eq_lintegral κ (hAfin n) (hmono (Nat.zero_le n) hzA)]
  rw [← hlim_eq]; exact tendsto_atTop_iSup fun _ _ hmn ↦ lintegral_mono fun ω ↦ hfmono hmn ω

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space, fixed-state truncation approximations `truncProb κ z (hAfin n) y` converge pointwise to
`π.real {y}` for any invariant probability measure `π` and any monotone exhaustion `A n ↑ Set.univ`
of finite sets with `z ∈ A 0`. -/
theorem tendsto_truncProb_of_exhaustion {z : S} {A : ℕ → Set S}
    (hAfin : ∀ n, (A n).Finite) (hzA : z ∈ A 0) (hmono : Monotone A)
    (hUnion : ⋃ n, A n = Set.univ) {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    (y : S) : Tendsto (fun n ↦ truncProb κ z (hAfin n) y) atTop (nhds (π.real {y})) := by
  have _ : Countable S := countable_of_isIrreducible_count (κ := κ)
  have hdiv : Tendsto (fun n ↦
        (∑' j : ℕ, markovChainLaw (Measure.dirac z) κ
          {ω | (j : WithTop ℕ) < min (returnTime z ω) (exitTime (A n) ω) ∧ ω j = y}) /
          ENNReal.ofReal (truncDenom κ z (hAfin n)))
      atTop (nhds (κ.excursionMeasure z {y} / κ.meanReturnTime z)) :=
    ENNReal.Tendsto.div (tendsto_trunc_visits_excursionMeasure κ z hAfin hmono hUnion y)
      (Or.inr (zero_lt_one.trans_le one_le_meanReturnTime).ne')
      (tendsto_truncDenom_meanReturnTime κ hAfin hzA hmono hUnion)
      (Or.inl (hπ.isPositiveRecurrent_of_isIrreducible z).meanReturnTime_ne_top)
  have hratio : ∀ n : ℕ,
      (∑' j : ℕ, markovChainLaw (Measure.dirac z) κ
          {ω | (j : WithTop ℕ) < min (returnTime z ω) (exitTime (A n) ω) ∧ ω j = y}) /
          ENNReal.ofReal (truncDenom κ z (hAfin n)) =
        ENNReal.ofReal (truncProb κ z (hAfin n) y) := fun n ↦ by
    rw [truncProb_eq_ratio κ (hAfin n) (hmono (Nat.zero_le n) hzA) y,
      ← truncDenom_eq_lintegral κ (hAfin n) (hmono (Nat.zero_le n) hzA)]
  have hpi : κ.excursionMeasure z {y} / κ.meanReturnTime z = π {y} := by
    rw [hπ.eq_excursionProbMeasure z, excursionProbMeasure_apply, div_eq_mul_inv, mul_comm]
  simp_rw [hratio, hpi] at hdiv
  exact ((ENNReal.tendsto_toReal (measure_ne_top π {y})).comp hdiv).congr'
    (Eventually.of_forall fun n ↦ ENNReal.toReal_ofReal (truncProb_nonneg ..))

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a countable
`[MeasurableSingletonClass S]` space, `truncMeasure κ z hA` is invariant under
`fixedStateAugmentedKernel κ z A` whenever `A` is finite and `z ∈ A`. -/
theorem isInvariant_truncMeasure_fixedStateAugmentedKernel [Countable S]
    {z : S} {A : Set S} (hA : A.Finite) (hzA : z ∈ A) :
    (fixedStateAugmentedKernel κ z A).Invariant (truncMeasure κ z hA) := by
  classical
  let _ := truncFintype z hA; have hst := isStochasticMatrix_fixedStateAugmentedMatrix κ z A
  rw [invariant_iff_singleton]
  have hsupp : ∀ x ∉ A, truncProb κ z hA x = 0 := fun x hx ↦ truncProb_of_notMem_of_mem κ hA hzA hx
  have hzero_mul : ∀ y, ∀ x ∉ hA.toFinset,
      truncProb κ z hA x * fixedStateAugmentedMatrix κ z A x y = 0 := fun y x hx ↦ by
    rw [hsupp x (fun h ↦ hx (hA.mem_toFinset.mpr h)), zero_mul]
  have hreal_ne : ∀ y ∈ A \ {z},
      ∑' x : S, truncProb κ z hA x * fixedStateAugmentedMatrix κ z A x y = truncProb κ z hA y := by
    intro y hy; rw [tsum_mul_fixedStateAugmentedMatrix_mem_diff κ hA hzA _ hsupp hy, truncProb_self]
    have hdiff : ∑ x : TruncInterior z A, truncProb κ z hA x.1 * truncMatrix κ z A x ⟨y, hy⟩ =
        (∑ x : TruncInterior z A, truncMulInvVec κ z hA (truncNu κ z A) x *
          truncMatrix κ z A x ⟨y, hy⟩) * (truncDenom κ z hA)⁻¹ := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ ↦ by
        rw [truncProb_of_mem_diff κ z hA x.2, div_eq_mul_inv, mul_right_comm]
    rw [hdiff, mul_comm (truncDenom κ z hA)⁻¹, ← add_mul,
      ← truncMulInvVec_eq_add_mul κ z hA (truncNu κ z A) ⟨y, hy⟩, ← div_eq_mul_inv,
      truncProb_of_mem_diff κ z hA hy]
  have hreal_self :
      ∑' x : S, truncProb κ z hA x * fixedStateAugmentedMatrix κ z A x z = truncProb κ z hA z := by
    have hRHS_ne : ∑ y ∈ hA.toFinset.erase z, truncProb κ z hA y =
        ∑ y ∈ hA.toFinset.erase z,
          ∑ x ∈ hA.toFinset, truncProb κ z hA x * fixedStateAugmentedMatrix κ z A x y :=
      Finset.sum_congr rfl fun y hy ↦ by
        rw [← hreal_ne y ⟨hA.mem_toFinset.mp (Finset.mem_of_mem_erase hy),
          (Finset.mem_erase.mp hy).1⟩, tsum_eq_sum (s := hA.toFinset) (hzero_mul y)]
    have htot : ∑ y ∈ hA.toFinset, ∑ x ∈ hA.toFinset,
          truncProb κ z hA x * fixedStateAugmentedMatrix κ z A x y =
        ∑ x ∈ hA.toFinset, truncProb κ z hA x := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x hx ↦ by
        rw [← Finset.mul_sum, show ∑ y ∈ hA.toFinset, fixedStateAugmentedMatrix κ z A x y = 1 by
          rw [← hst.tsum_eq_one x]; exact (tsum_eq_sum fun y hy ↦
            fixedStateAugmentedMatrix_apply_notMem_of_mem κ z (hA.mem_toFinset.mp hx)
              (fun h ↦ hy (hA.mem_toFinset.mpr h)) (fun h ↦ hy (h ▸ hA.mem_toFinset.mpr hzA))).symm,
          mul_one]
    have h1 := Finset.add_sum_erase _ (fun y ↦ ∑ x ∈ hA.toFinset,
      truncProb κ z hA x * fixedStateAugmentedMatrix κ z A x y) (hA.mem_toFinset.mpr hzA)
    have h2 := Finset.add_sum_erase _ (truncProb κ z hA) (hA.mem_toFinset.mpr hzA)
    rw [tsum_eq_sum (hzero_mul z)]; linarith
  have hreal : ∀ y : S,
      ∑' x : S, truncProb κ z hA x * fixedStateAugmentedMatrix κ z A x y = truncProb κ z hA y :=
    fun y ↦ if hyz : y = z then hyz ▸ hreal_self else if hyA : y ∈ A then hreal_ne y ⟨hyA, hyz⟩
      else by
        rw [truncProb_of_notMem_of_mem κ hA hzA hyA, tsum_congr fun x ↦ ?_, tsum_zero]
        by_cases hx : x ∈ A
        · rw [fixedStateAugmentedMatrix_apply_notMem_of_mem κ z hx hyA hyz, mul_zero]
        · rw [hsupp x hx, zero_mul]
  intro y; simp_rw [truncMeasure_apply_singleton, fixedStateAugmentedKernel_apply_singleton,
    ← ENNReal.ofReal_mul (truncProb_nonneg κ z hA _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun x ↦ mul_nonneg (truncProb_nonneg κ z hA x)
    (hst.nonneg x y)) (summable_of_ne_finset_zero (s := hA.toFinset) (hzero_mul y)), hreal y]

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a countable
`[MeasurableSingletonClass S]` space, `truncMeasure κ z hA` is the unique invariant probability
measure of `fixedStateAugmentedKernel κ z A` whenever `A` is finite and `z ∈ A`. -/
theorem eq_truncMeasure_of_invariant_fixedStateAugmentedKernel [Countable S]
    {z : S} {A : Set S} (hA : A.Finite) (hzA : z ∈ A) {μ : Measure S} [IsProbabilityMeasure μ]
    (hμ : (fixedStateAugmentedKernel κ z A).Invariant μ) : μ = truncMeasure κ z hA := by
  classical
  have _ := isMarkovKernel_fixedStateAugmentedKernel κ z A
  let _ := truncFintype z hA; let _ := Classical.decEq (TruncInterior z A)
  rw [invariant_iff_singleton] at hμ
  have hzero : ∀ y ∉ A, μ {y} = 0 := fun y hy ↦ by
    have hyz : y ≠ z := fun h ↦ hy (h ▸ hzA)
    rw [← hμ y, tsum_congr (g := fun _ ↦ 0) fun x ↦ by by_cases hx : x ∈ A <;> simp [hx, hy, hyz],
      tsum_zero]
  have hsupp : ∀ x ∉ A, μ.real {x} = 0 := fun x hx ↦ by
    rw [Measure.real, hzero x hx, ENNReal.toReal_zero]
  have hp : ∀ y : TruncInterior z A, μ.real {y.1} = μ.real {z} * truncNu κ z A y +
      ∑ x : TruncInterior z A, μ.real {x.1} * truncMatrix κ z A x y := fun y ↦ by
    have hmy := (congrArg ENNReal.toReal (hμ y.1)).symm
    rw [tsum_eq_sum (s := hA.toFinset) (fun x hx ↦ by
        rw [hzero x (fun h ↦ hx (hA.mem_toFinset.mpr h)), zero_mul]),
      ENNReal.toReal_sum (fun x _ ↦ ENNReal.mul_ne_top (measure_ne_top μ {x}) (measure_ne_top _ _))]
      at hmy
    have hconv : ∑ x ∈ hA.toFinset, (μ {x} * fixedStateAugmentedKernel κ z A x {y.1}).toReal =
        ∑ x ∈ hA.toFinset, μ.real {x} * fixedStateAugmentedMatrix κ z A x y.1 :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [ENNReal.toReal_mul, fixedStateAugmentedKernel_apply_singleton,
          ENNReal.toReal_ofReal ((isStochasticMatrix_fixedStateAugmentedMatrix κ z A).nonneg x y.1)]
        rfl
    rw [Measure.real, hmy, hconv, ← Finset.add_sum_erase _ _ (hA.mem_toFinset.mpr hzA),
      fixedStateAugmentedMatrix_apply_of_mem_diff κ z hzA y.2, truncNu_apply,
      sum_erase_eq_sum_truncInterior hA
        (fun x ↦ μ.real {x} * fixedStateAugmentedMatrix κ z A x y.1)]
    congr 1; exact Finset.sum_congr rfl fun x _ ↦ by
      rw [fixedStateAugmentedMatrix_apply_of_mem_diff κ z x.2.1 y.2, truncMatrix_apply]
  let p : TruncInterior z A → ℝ := fun x ↦ μ.real {x.1}
  have hp_vec : p ᵥ* (1 - truncMatrix κ z A) = μ.real {z} • truncNu κ z A := by
    ext y; simp only [Matrix.vecMul, dotProduct, Matrix.sub_apply, Matrix.one_apply, mul_sub,
      Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Pi.smul_apply, smul_eq_mul]
    have hpy := hp y; dsimp only [p] at hpy ⊢; linarith
  have hp_eq : p = μ.real {z} • truncMulInvVec κ z hA (truncNu κ z A) := by
    have hmul := congrArg (fun v ↦ v ᵥ* (1 - truncMatrix κ z A)⁻¹) hp_vec
    rwa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_truncMatrix κ z A)),
      Matrix.vecMul_one, Matrix.smul_vecMul, ← truncMulInvVec_eq_vecMul] at hmul
  have htot : μ.real {z} * truncDenom κ z hA = 1 := by
    have huniv : μ Set.univ = 1 := measure_univ
    rw [show μ Set.univ = ∑' x : S, μ {x} by simpa only [Set.indicator_univ] using
        (Measure.tsum_indicator_apply_singleton μ Set.univ MeasurableSet.univ).symm,
      tsum_eq_sum (fun x hx ↦ hzero x (fun h ↦ hx (hA.mem_toFinset.mpr h)))] at huniv
    have h1 := (congrArg ENNReal.toReal huniv).symm
    rw [ENNReal.toReal_sum (fun x _ ↦ measure_ne_top μ {x}), ENNReal.toReal_one,
      ← Finset.add_sum_erase _ _ (hA.mem_toFinset.mpr hzA),
      sum_erase_eq_sum_truncInterior hA (fun x ↦ (μ {x}).toReal)] at h1
    change 1 = μ.real {z} + ∑ x : TruncInterior z A, μ.real {x.1} at h1
    have hnu := truncNuInvMul_eq_sum_mulInvVec κ z hA (fun _ ↦ (1 : ℝ)); simp only [mul_one] at hnu
    simp_rw [fun x : TruncInterior z A ↦ show μ.real {x.1} =
        μ.real {z} * truncMulInvVec κ z hA (truncNu κ z A) x by simpa [p] using congrFun hp_eq x,
      ← Finset.mul_sum, ← hnu] at h1
    rw [truncDenom_def, mul_add, mul_one]; exact h1.symm
  have hcz : μ.real {z} = (truncDenom κ z hA)⁻¹ := eq_inv_of_mul_eq_one_left htot
  refine Measure.ext_iff_singleton.mpr fun y ↦ ?_; rw [truncMeasure_apply_singleton]
  have hy_eq : μ.real {y} = truncProb κ z hA y := by
    by_cases hyz : y = z
    · rw [hyz, truncProb_self, hcz]
    · by_cases hyA : y ∈ A
      · have hpy : μ.real {y} = μ.real {z} * truncMulInvVec κ z hA (truncNu κ z A) ⟨y, hyA, hyz⟩ :=
          by simpa [p] using congrFun hp_eq ⟨y, hyA, hyz⟩
        rw [hpy, hcz, inv_mul_eq_div, truncProb_of_mem_diff κ z hA ⟨hyA, hyz⟩]
      · rw [truncProb_of_notMem_of_mem κ hA hzA hyA, Measure.real, hzero y hyA, ENNReal.toReal_zero]
  rw [← hy_eq, Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ {y})]

/-- Every `κ`-invariant measure `μ` of a `Measure.count`-irreducible Markov kernel `κ` on a
`[MeasurableSingletonClass S]` space with a recurrent state `z` (`κ.IsRecurrent z`) is
`μ {z} • κ.excursionMeasure z`. -/
theorem invariant_eq_smul_excursionMeasure_of_isRecurrent {z : S} (hz : κ.IsRecurrent z)
    {μ : Measure S} (hμ : κ.Invariant μ) : μ = μ {z} • κ.excursionMeasure z := by
  classical
  have _ : Countable S := countable_of_isIrreducible_count (κ := κ)
  by_cases hμtop : μ {z} = ∞
  · refine Measure.ext_iff_singleton.mpr fun y ↦ ?_
    have hpos : 0 < κ.excursionMeasure z {y} := (excursionMeasure_singleton_pos_iff_reaches z y).mpr
      (isIrreducible_count_iff_forall_reaches.mp ‹_› z y)
    have hle := mul_excursionMeasure_singleton_le_of_invariant hμ z y
    rw [hμtop, ENNReal.top_mul hpos.ne'] at hle
    rw [smul_apply, smul_eq_mul, hμtop, ENNReal.top_mul hpos.ne', top_unique hle]
  · set μ₀ : Measure S := μ {z} • κ.excursionMeasure z
    have hμ₀_inv : κ.Invariant μ₀ := by
      rw [Invariant, Measure.comp_smul, hz.invariant_excursionMeasure]
    have hle : ∀ y : S, μ₀ {y} ≤ μ {y} := fun y ↦ smul_excursionMeasure_le_of_invariant hμ z {y}
    refine Measure.ext_iff_singleton.mpr fun y₀ ↦ by_contra fun hne ↦ ?_
    obtain ⟨r, hr⟩ := exists_pos_pow_apply_singleton (κ := κ) y₀ z
    have hmul_lt : μ₀ {y₀} * (κ ^ r) y₀ {z} < μ {y₀} * (κ ^ r) y₀ {z} := by
      rw [mul_comm (μ₀ {y₀}), mul_comm (μ {y₀})]
      exact ENNReal.mul_lt_mul_right hr.ne' (measure_ne_top _ _)
        (lt_of_le_of_ne (hle y₀) (Ne.symm hne))
    have hsum_μ₀ : ∑' y : S, μ₀ {y} * (κ ^ r) y {z} = μ {z} := by
      rw [invariant_iff_singleton.mp (hμ₀_inv.pow r) z]; simp [μ₀]
    have hsum_μ : ∑' y : S, μ {y} * (κ ^ r) y {z} = μ {z} := invariant_iff_singleton.mp (hμ.pow r) z
    have hstrict : ∑' y : S, μ₀ {y} * (κ ^ r) y {z} < ∑' y : S, μ {y} * (κ ^ r) y {z} := by
      rw [tsum_eq_add_tsum_ite y₀, tsum_eq_add_tsum_ite (f := fun y ↦ μ {y} * _) y₀]
      exact ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top (hsum_μ₀ ▸ hμtop)
          (tsum_le_tsum fun y ↦ by split_ifs <;> simp)) hmul_lt
        (tsum_le_tsum fun y ↦ by split_ifs; exacts [le_rfl, mul_le_mul_left (hle y) _])
    rw [hsum_μ₀, hsum_μ] at hstrict; exact lt_irrefl _ hstrict

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]` space
with a null-recurrent state `z` (`κ.IsNullRecurrent z`), any nonzero `κ`-invariant measure `μ` with
`μ {z} ≠ ⊤` satisfies the expected excursion-visit ratio formula for `μ.real {x} / μ.real {y}`. -/
theorem eq26_null_recurrent_ratio {z : S} (hz : κ.IsNullRecurrent z) {μ : Measure S}
    (hμ : κ.Invariant μ) (hμ0 : μ ≠ 0) (hμfin : μ {z} ≠ ⊤) (x y : S) :
    μ.real {x} / μ.real {y} =
      (∫⁻ ω, ∑' j : ℕ, {ω | (j : WithTop ℕ) < returnTime z ω}.indicator
          (fun ω ↦ ({x} : Set S).indicator (1 : S → ℝ≥0∞) (ω j)) ω
          ∂markovChainLaw (Measure.dirac z) κ).toReal /
        (∫⁻ ω, ∑' j : ℕ, {ω | (j : WithTop ℕ) < returnTime z ω}.indicator
          (fun ω ↦ ({y} : Set S).indicator (1 : S → ℝ≥0∞) (ω j)) ω
          ∂markovChainLaw (Measure.dirac z) κ).toReal := by
  have _ : Countable S := countable_of_isIrreducible_count (κ := κ)
  have hsmul := invariant_eq_smul_excursionMeasure_of_isRecurrent κ hz.1 hμ
  have hμz0 : μ {z} ≠ 0 := fun hz0 ↦ hμ0 (by simpa [hz0] using hsmul)
  have hmr : ∀ s, μ.real {s} = (μ {z}).toReal * (κ.excursionMeasure z {s}).toReal := fun s ↦ by
    rw [Measure.real]; nth_rw 1 [hsmul]; rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul]
  rw [hmr x, hmr y, mul_div_mul_left _ _ (ENNReal.toReal_pos hμz0 hμfin).ne']
  simp_rw [returnTime_def]
  rw [← excursionMeasure_apply_eq_lintegral κ z (measurableSet_singleton x),
    ← excursionMeasure_apply_eq_lintegral κ z (measurableSet_singleton y)]

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]` space
with a null-recurrent state `z` (`κ.IsNullRecurrent z`), any nonzero `κ`-invariant measure `μ` with
`μ {z} ≠ ⊤`, and any monotone finite exhaustion `A n ↑ Set.univ` with `z ∈ A 0`, the ratio
`truncProb κ z (hAfin n) x / truncProb κ z (hAfin n) y` converges to `μ.real {x} / μ.real {y}`. -/
theorem tendsto_truncProb_div_of_isNullRecurrent {z : S} (hz : κ.IsNullRecurrent z)
    {μ : Measure S} (hμ : κ.Invariant μ) (hμ0 : μ ≠ 0) (hμfin : μ {z} ≠ ⊤) {A : ℕ → Set S}
    (hAfin : ∀ n, (A n).Finite) (hzA : z ∈ A 0) (hmono : Monotone A)
    (hUnion : ⋃ n, A n = Set.univ) (x y : S) :
    Tendsto (fun n ↦ truncProb κ z (hAfin n) x / truncProb κ z (hAfin n) y)
      atTop (nhds (μ.real {x} / μ.real {y})) := by
  have _ : Countable S := countable_of_isIrreducible_count (κ := κ)
  have hcx := hz.1.excursionMeasure_singleton_pos_and_lt_top_of_communicates
    (isIrreducible_count_iff_forall_communicates.mp ‹_› z x)
  have hcy := hz.1.excursionMeasure_singleton_pos_and_lt_top_of_communicates
    (isIrreducible_count_iff_forall_communicates.mp ‹_› z y)
  have hdiv := ((ENNReal.tendsto_toReal hcx.2.ne).comp
      (tendsto_trunc_visits_excursionMeasure κ z hAfin hmono hUnion x)).div
    ((ENNReal.tendsto_toReal hcy.2.ne).comp
      (tendsto_trunc_visits_excursionMeasure κ z hAfin hmono hUnion y))
    (ENNReal.toReal_pos hcy.1.ne' hcy.2.ne).ne'
  rw [show (κ.excursionMeasure z {x}).toReal / (κ.excursionMeasure z {y}).toReal =
      μ.real {x} / μ.real {y} by
    rw [eq26_null_recurrent_ratio κ hz hμ hμ0 hμfin x y]; simp_rw [returnTime_def]
    rw [← excursionMeasure_apply_eq_lintegral κ z (measurableSet_singleton x),
      ← excursionMeasure_apply_eq_lintegral κ z (measurableSet_singleton y)]] at hdiv
  refine hdiv.congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp only [Function.comp_apply, Pi.div_apply]
  have hratio : ∀ s : S, truncProb κ z (hAfin n) s =
      (∑' j : ℕ, markovChainLaw (Measure.dirac z) κ
        {ω | (j : WithTop ℕ) < min (returnTime z ω) (exitTime (A n) ω) ∧ ω j = s}).toReal /
        truncDenom κ z (hAfin n) := fun s ↦ by
    have h := congrArg ENNReal.toReal
      (truncProb_eq_ratio κ (hAfin n) (hmono (Nat.zero_le n) hzA) s)
    rwa [ENNReal.toReal_ofReal (truncProb_nonneg κ z (hAfin n) s),
      ← truncDenom_eq_lintegral κ (hAfin n) (hmono (Nat.zero_le n) hzA), ENNReal.toReal_div,
      ENNReal.toReal_ofReal (truncDenom_pos κ z (hAfin n)).le] at h
  rw [hratio x, hratio y, div_div_div_cancel_right₀ (truncDenom_pos κ z (hAfin n)).ne']

end Irred
end ConvergenceAndRemarks

end Papers.arxiv_2505_03157
