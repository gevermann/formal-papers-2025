module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Andrei Tudor,
   "A Transience Criterion For Uniformly Bounded Markov Chains With Asymptotically
   Zero Mean Drift", arXiv:2510.03937 (v1), https://arxiv.org/abs/2510.03937v1.
   Original paper copyright (c) 2025 Dan Andrei Tudor, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2510_03937.Defs

import Papers.arxiv_2510_03937.FosterLyapunov
import Papers.arxiv_2510_03937.Kaplan

/-!
# Mean Drift Classification Away from Zero (`arXiv:2510.03937`, Section 3)

This module formalizes the mean-drift classification theorems and Sennott's counterexample of
Section 3 of Dan Andrei Tudor, *"A Transience Criterion For Uniformly Bounded Markov Chains With
Asymptotically Zero Mean Drift"* (`arXiv:2510.03937v1`), complementing the core definitions in
`Papers.arxiv_2510_03937.Defs`, Kaplan's criterion in `Papers.arxiv_2510_03937.Kaplan`, and the
concrete null-recurrent walk examples in `Papers.arxiv_2510_03937.NullRecurrenceExamples`.

## Main declarations

* **Pakes' positive recurrence lemma and nonpositive-drift recurrence**:
  * `Papers.arxiv_2510_03937.isPositiveRecurrent_of_pakes`: Pakes' lemma (`extMeanDrift < ⊤`
    everywhere and `limsup extMeanDrift < 0` imply positive recurrence).
  * `Papers.arxiv_2510_03937.isRecurrent_of_eventually_extMeanDrift_nonpos`: eventually
    nonpositive extended mean drift implies recurrence.
* **Sennott's positive-recurrent chain with diverging mean drift**:
  * `Papers.arxiv_2510_03937.sennottChain`, `sennottChain_def`, `sennottChain_zero`,
    `sennottChain_succ`, `instIsMarkovKernelSennottChain`, `isIrreducible_sennottChain`,
    `isPositiveRecurrent_sennottChain`, `extMeanDrift_sennottChain_lt_top`,
    `meanDrift_sennottChain`, and `tendsto_meanDrift_sennottChain`.
* **Null recurrence for downward uniformly bounded chains with eventually zero mean drift**:
  * `Papers.arxiv_2510_03937.isNullRecurrent_of_eventually_extMeanDrift_zero` and
    `Papers.arxiv_2510_03937.isNullRecurrent_of_eventually_meanDrift_zero`.
* **Transience under uniform jump bounds and positive liminf mean drift**:
  * `Papers.arxiv_2510_03937.isTransient_of_isUniformlyBounded_liminf_pos` and
    `Papers.arxiv_2510_03937.isTransient_of_isUniformlyBounded_liminf_meanDrift_pos`.

## Source correspondence

In `mean_drift_conditions.tex` (`arXiv:2510.03937v1`, Section 3):
* `\label{pakeslemma}`: `isPositiveRecurrent_of_pakes`.
* Unlabelled recurrence lemma after `\label{pakeslemma}`:
  `isRecurrent_of_eventually_extMeanDrift_nonpos`.
* `\label{ergodicdrift}`: `sennottChain`, `sennottChain_def`, `sennottChain_zero`,
  `sennottChain_succ`, `instIsMarkovKernelSennottChain`, `isIrreducible_sennottChain`,
  `isPositiveRecurrent_sennottChain`, `extMeanDrift_sennottChain_lt_top`,
  `meanDrift_sennottChain`, `tendsto_meanDrift_sennottChain`.
* `\label{nullrecurrence}`: `isNullRecurrent_of_eventually_extMeanDrift_zero`,
  `isNullRecurrent_of_eventually_meanDrift_zero`.
* `\label{transience}`: `isTransient_of_isUniformlyBounded_liminf_pos`,
  `isTransient_of_isUniformlyBounded_liminf_meanDrift_pos`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2510_03937

/-! ### 1. Pakes' lemma and nonpositive-drift recurrence -/

/-- **Pakes' lemma for positive recurrence.** If an irreducible Markov kernel `κ` on `ℕ` has finite
extended mean drift at every state and `limsup_{i → ∞} γ_i < 0`, then every state `x : ℕ` is
positive recurrent. -/
theorem isPositiveRecurrent_of_pakes
    (κ : Kernel ℕ ℕ) [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]
    (hfin : ∀ i : ℕ, extMeanDrift κ i < ⊤)
    (hlim : Filter.limsup (extMeanDrift κ) Filter.atTop < 0) (x : ℕ) :
    κ.IsPositiveRecurrent x := by
  obtain ⟨c, hc_lt, hc_zero⟩ := exists_between hlim
  have hc_ne_top : c ≠ ⊤ := (hc_zero.trans EReal.zero_lt_top).ne
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hc_lt)
  have hc_ne_bot : c ≠ ⊥ := fun hbot ↦ not_lt_bot (hbot ▸ hN₀ N₀ le_rfl)
  lift c to ℝ using ⟨hc_ne_top, hc_ne_bot⟩
  have hc_neg : c < 0 := by exact_mod_cast hc_zero
  set N : ℕ := max N₀ 1
  refine isPositiveRecurrent_of_foster_nat κ (N := N) (le_max_right N₀ 1)
    (ε := -c) (neg_pos.mpr hc_neg) (f := fun i : ℕ ↦ (i : ℝ)) (fun _ ↦ Nat.cast_nonneg _)
    (fun i hi ↦ ?_) (fun i _ ↦ (extMeanDrift_lt_top_iff κ i).mp (hfin i)) x
  have hs_diff : Summable fun j : ℕ ↦ (κ i).real {j} * ((j : ℝ) - (i : ℝ)) :=
    (summable_mul_sub_iff_summable_mul_natCast κ i).mpr
      ((extMeanDrift_lt_top_iff κ i).mp (hfin i))
  have hlt_c : (meanDrift κ i : EReal) < (c : EReal) := by
    rw [← extMeanDrift_eq_coe_meanDrift (hfin i)]
    exact hN₀ i ((le_max_left N₀ 1).trans hi)
  have hle_c : meanDrift κ i ≤ c := (EReal.coe_lt_coe_iff.mp hlt_c).le
  rw [← meanDrift_def κ i]
  exact ⟨hs_diff, by linarith⟩

/-- **Eventually nonpositive mean drift recurrence criterion.** If an irreducible Markov kernel `κ`
on `ℕ` satisfies `extMeanDrift κ i ≤ 0` for all `i ≥ N`, then every state `x : ℕ` is recurrent. -/
theorem isRecurrent_of_eventually_extMeanDrift_nonpos
    (κ : Kernel ℕ ℕ) [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]
    {N : ℕ} (hdrift : ∀ i ≥ N, extMeanDrift κ i ≤ 0) (x : ℕ) :
    κ.IsRecurrent x := by
  refine isRecurrent_of_mertens_nat κ (N := N) (f := fun i : ℕ ↦ (i : ℝ)) (fun i hi ↦ ?_)
    tendsto_natCast_atTop_atTop x
  have hfin_i : extMeanDrift κ i < ⊤ := (hdrift i hi).trans_lt EReal.zero_lt_top
  have hs_diff : Summable fun j : ℕ ↦ (κ i).real {j} * ((j : ℝ) - (i : ℝ)) :=
    (summable_mul_sub_iff_summable_mul_natCast κ i).mpr
      ((extMeanDrift_lt_top_iff κ i).mp hfin_i)
  have hle0 : meanDrift κ i ≤ 0 := EReal.coe_le_coe_iff.mp <| by
    rw [EReal.coe_zero, ← extMeanDrift_eq_coe_meanDrift hfin_i]
    exact hdrift i hi
  rw [← meanDrift_def κ i]
  exact ⟨hs_diff, hle0⟩

/-! ### 2. Sennott's positive-recurrent chain with diverging mean drift -/

/-- **Sennott's positive-recurrent chain with diverging mean drift**: from `0` it jumps to `j + 1`
with probability `2 ^ (-(j + 1))`, and from `i + 1` it jumps to `0` or `3 * (i + 1)` with equal
probability `1 / 2`. -/
noncomputable def sennottChain : Kernel ℕ ℕ where
  toFun
    | 0 => Measure.sum fun j : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (j + 1)) • Measure.dirac (j + 1)
    | i + 1 => (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac (3 * (i + 1))
  measurable' := measurable_of_countable _

/-- Definitional unfolding of `sennottChain`. -/
theorem sennottChain_def (i : ℕ) :
    sennottChain i = match i with
      | 0 => Measure.sum fun j : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (j + 1)) • Measure.dirac (j + 1)
      | m + 1 =>
          (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac (3 * (m + 1)) := by
  cases i <;> rfl

/-- Transition measure of `sennottChain` from `0`. -/
@[simp, grind =]
theorem sennottChain_zero :
    sennottChain 0 =
      Measure.sum fun j : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (j + 1)) • Measure.dirac (j + 1) :=
  sennottChain_def 0

/-- Transition measure of `sennottChain` from `i + 1`. -/
@[simp, grind =]
theorem sennottChain_succ (i : ℕ) :
    sennottChain (i + 1) =
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac (3 * (i + 1)) :=
  sennottChain_def (i + 1)

private lemma tsum_half_pow_succ_ennreal : ∑' j : ℕ, ((1 / 2 : ℝ≥0∞) ^ (j + 1)) = 1 := by
  have hterm (j : ℕ) : ((1 / 2 : ℝ≥0∞) ^ (j + 1)) = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ j := by
    rw [one_div, pow_succ']
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    nth_rw 1 [← ENNReal.add_halves 1]
    simp only [one_div]
    exact ENNReal.add_sub_cancel_right (by norm_num)
  rw [hsub]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

private lemma sennottChain_succ_real_zero_of_ne {m k : ℕ} (hk0 : k ≠ 0) (hk3 : k ≠ 3 * (m + 1)) :
    (sennottChain (m + 1)).real {k} = 0 := by
  rw [Measure.real_def, sennottChain_succ, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton k),
    Measure.dirac_apply' _ (measurableSet_singleton k),
    Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hk0.symm),
    Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hk3.symm)]
  simp

private lemma sennottChain_succ_real_at_zero (m : ℕ) :
    (sennottChain (m + 1)).real {0} = 1 / 2 := by
  rw [Measure.real_def, sennottChain_succ, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton 0),
    Measure.dirac_apply' _ (measurableSet_singleton 0),
    Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr (by omega)),
    mul_one, mul_zero, add_zero]
  norm_num

/-- `sennottChain` is a Markov transition kernel on `ℕ`. -/
instance instIsMarkovKernelSennottChain : IsMarkovKernel sennottChain := by
  refine ⟨fun n ↦ ⟨?_⟩⟩
  cases n with
  | zero =>
    rw [sennottChain_zero, Measure.sum_apply _ MeasurableSet.univ]
    simp_rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    exact tsum_half_pow_succ_ennreal
  | succ i =>
    rw [sennottChain_succ]
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.add_halves 1

/-- `sennottChain` is irreducible with respect to counting measure on `ℕ`. -/
theorem isIrreducible_sennottChain : sennottChain.IsIrreducible Measure.count := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  have hfrom0 (b : ℕ) : sennottChain.Reaches 0 b := by
    cases b with
    | zero => exact Kernel.Reaches.refl 0
    | succ j =>
      refine Kernel.reaches_of_pos ?_
      rw [sennottChain_zero, Measure.sum_apply _ (measurableSet_singleton (j + 1))]
      refine lt_of_lt_of_le ?_
        (le_tsum (fun m : ℕ ↦ (((1 / 2 : ℝ≥0∞) ^ (m + 1)) • Measure.dirac (m + 1)) {j + 1}) j)
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton (j + 1)),
        mul_one, one_div, ← ENNReal.inv_pow, ENNReal.inv_pos]
      exact ENNReal.pow_ne_top (by norm_num)
  have hto0 (a : ℕ) : sennottChain.Reaches a 0 := by
    cases a with
    | zero => exact Kernel.Reaches.refl 0
    | succ i =>
      refine Kernel.reaches_of_pos ?_
      rw [sennottChain_succ, add_apply]
      refine lt_of_lt_of_le ?_ le_self_add
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton 0), mul_one]
      norm_num
  exact fun a b ↦ (hto0 a).trans (hfrom0 b)

/-- Every state of `sennottChain` is positive recurrent. -/
theorem isPositiveRecurrent_sennottChain (x : ℕ) : sennottChain.IsPositiveRecurrent x := by
  have := isIrreducible_sennottChain
  refine isPositiveRecurrent_of_iInf_pos sennottChain (j := 0) ?_ x
  have hne : Nonempty {i : ℕ // i ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_ciInf fun ⟨i, hi⟩ ↦ ?_)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  exact (sennottChain_succ_real_at_zero m).ge

/-- At every state `i : ℕ`, `sennottChain` has finite extended mean drift. -/
theorem extMeanDrift_sennottChain_lt_top (i : ℕ) : extMeanDrift sennottChain i < ⊤ := by
  rw [extMeanDrift_lt_top_iff]
  cases i with
  | zero =>
    have hval (k : ℕ) : (sennottChain 0).real {k} * (k : ℝ) =
        if k = 0 then 0 else ((1 / 2 : ℝ) ^ k) * (k : ℝ) := by
      cases k with
      | zero => simp
      | succ j =>
        rw [ite_eq_right (Nat.succ_ne_zero j), Measure.real_def, sennottChain_zero,
          Measure.sum_apply _ (measurableSet_singleton (j + 1)), tsum_eq_single j]
        · rw [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton (j + 1)),
            mul_one, ENNReal.toReal_pow]
          norm_num
        · intro m hmj
          have hne : m + 1 ≠ j + 1 := by omega
          rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton (j + 1)),
            Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hne), mul_zero]
    simp_rw [hval]
    have hs : Summable fun k : ℕ ↦ (k : ℝ) ^ 1 * (1 / 2 : ℝ) ^ k :=
      summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num)
    refine Summable.of_nonneg_of_le
      (fun k ↦ by split_ifs <;> positivity)
      (fun k ↦ by split_ifs <;> simp [mul_comm, pow_one]) hs
  | succ m =>
    refine summable_of_ne_finset_zero (s := ({0, 3 * (m + 1)} : Finset ℕ)) fun k hk ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [sennottChain_succ_real_zero_of_ne (Ne.intro hk.1) (Ne.intro hk.2), zero_mul]

/-- For every `i ≥ 1`, `meanDrift sennottChain i = (i : ℝ) / 2`. -/
theorem meanDrift_sennottChain {i : ℕ} (hi : 1 ≤ i) :
    meanDrift sennottChain i = (i : ℝ) / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  rw [meanDrift_def, tsum_eq_sum (s := ({0, 3 * (m + 1)} : Finset ℕ)) fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [sennottChain_succ_real_zero_of_ne (Ne.intro hk.1) (Ne.intro hk.2), zero_mul]]
  rw [Finset.sum_pair (by omega : 0 ≠ 3 * (m + 1))]
  have hp3 : (sennottChain (m + 1)).real {3 * (m + 1)} = 1 / 2 := by
    rw [Measure.real_def, sennottChain_succ, add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton (3 * (m + 1))),
      Measure.dirac_apply_of_mem (Set.mem_singleton (3 * (m + 1))),
      Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr (by omega)),
      mul_zero, mul_one, zero_add]
    norm_num
  rw [sennottChain_succ_real_at_zero m, hp3]
  push_cast
  ring

/-- The real mean drift `meanDrift sennottChain i` diverges to `+∞` as `i → ∞`. -/
theorem tendsto_meanDrift_sennottChain :
    Filter.Tendsto (meanDrift sennottChain) Filter.atTop Filter.atTop := by
  have hlin : Tendsto (fun i : ℕ ↦ (i : ℝ) / 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  refine hlin.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with i hi
  exact (meanDrift_sennottChain hi).symm

/-! ### 3. Null recurrence for downward uniformly bounded chains with eventually zero drift -/

/-- **Null recurrence criterion for eventually zero extended mean drift.** If an irreducible
downward uniformly bounded Markov kernel `κ` on `ℕ` has finite extended mean drift everywhere and
`extMeanDrift κ i = 0` for all `i ≥ N`, then every state `x : ℕ` is null recurrent. -/
theorem isNullRecurrent_of_eventually_extMeanDrift_zero
    (κ : Kernel ℕ ℕ) [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]
    (hdown : IsDownwardUniformlyBounded κ) (hfin : ∀ i : ℕ, extMeanDrift κ i < ⊤)
    {N : ℕ} (hdrift : ∀ i ≥ N, extMeanDrift κ i = 0) (x : ℕ) :
    κ.IsNullRecurrent x := by
  have hrec : κ.IsRecurrent x :=
    isRecurrent_of_eventually_extMeanDrift_nonpos κ (fun i hi ↦ (hdrift i hi).le) x
  have hnot_pos : ¬ κ.IsPositiveRecurrent x :=
    not_isPositiveRecurrent_of_kaplan κ hdown hfin (fun i hi ↦ (hdrift i hi).ge) x
  exact (Kernel.isRecurrent_iff_isPositiveRecurrent_or_isNullRecurrent.mp hrec).resolve_left
    hnot_pos

/-- **Null recurrence criterion for eventually zero real mean drift.** Real-drift form of
`isNullRecurrent_of_eventually_extMeanDrift_zero`. -/
theorem isNullRecurrent_of_eventually_meanDrift_zero
    (κ : Kernel ℕ ℕ) [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]
    (hdown : IsDownwardUniformlyBounded κ) (hfin : ∀ i : ℕ, extMeanDrift κ i < ⊤)
    {N : ℕ} (hdrift : ∀ i ≥ N, meanDrift κ i = 0) (x : ℕ) :
    κ.IsNullRecurrent x := by
  refine isNullRecurrent_of_eventually_extMeanDrift_zero κ hdown hfin (N := N) (fun i hi ↦ ?_) x
  rw [extMeanDrift_eq_coe_meanDrift (hfin i), hdrift i hi, EReal.coe_zero]

/-! ### 4. Uniformly bounded positive liminf mean drift transience -/

/-- **Transience under uniform jump bounds and positive liminf extended mean drift.** If an
irreducible uniformly bounded Markov kernel `κ` on `ℕ` satisfies
`0 < liminf_{i → ∞} extMeanDrift κ i`, then every state `x : ℕ` is transient. -/
theorem isTransient_of_isUniformlyBounded_liminf_pos
    (κ : Kernel ℕ ℕ) [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]
    (hub : IsUniformlyBounded κ)
    (hlim : 0 < Filter.liminf (extMeanDrift κ) Filter.atTop) (x : ℕ) :
    κ.IsTransient x := by
  obtain ⟨c, hc_zero, hc_lt⟩ := exists_between hlim
  have hc_ne_bot : c ≠ ⊥ := (EReal.bot_lt_zero.trans hc_zero).ne'
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf hc_lt)
  have hc_ne_top : c ≠ ⊤ := fun htop ↦
    lt_irrefl ⊤ (htop ▸ (hN₀ N₀ le_rfl).trans (hub.extMeanDrift_lt_top N₀))
  lift c to ℝ using ⟨hc_ne_top, hc_ne_bot⟩
  have hc_pos : 0 < c := by exact_mod_cast hc_zero
  obtain ⟨d, hd⟩ := isUniformlyBounded_iff.mp hub
  set N : ℕ := max N₀ 1
  refine isTransient_of_fayolle_nat κ (N := N) (le_max_right N₀ 1)
    (ε := c) (d := (d : ℝ) + 1) hc_pos (by positivity) (f := fun i : ℕ ↦ (i : ℝ))
    (fun _ ↦ Nat.cast_nonneg _) (fun i hi ↦ ?_) (fun i j hgt ↦ ?_)
    ⟨N, le_rfl, fun i hi ↦ Nat.cast_lt.mpr hi⟩ x
  · have hgt_c : (c : EReal) < (meanDrift κ i : EReal) := by
      rw [← extMeanDrift_eq_coe_meanDrift (hd.extMeanDrift_lt_top i)]
      exact hN₀ i ((le_max_left N₀ 1).trans hi)
    rw [← meanDrift_def κ i]
    exact (EReal.coe_lt_coe_iff.mp hgt_c).le
  · have hd_lt : (d : ℤ) < |(i : ℤ) - (j : ℤ)| := by
      by_contra hle
      push Not at hle
      have hreal_le : |(i : ℝ) - (j : ℝ)| ≤ (d : ℝ) := by
        have hcast : |(i : ℝ) - (j : ℝ)| = ((|(i : ℤ) - (j : ℤ)| : ℤ) : ℝ) := by push_cast; rfl
        rw [hcast]
        exact_mod_cast hle
      have hgt' : (d : ℝ) + 1 < |(i : ℝ) - (j : ℝ)| := hgt
      linarith
    rw [Measure.real_def, isUniformlyBoundedWith_iff.mp hd i j hd_lt, ENNReal.toReal_zero]

/-- **Transience under uniform jump bounds and positive liminf real mean drift.** Real-drift form of
`isTransient_of_isUniformlyBounded_liminf_pos`. -/
theorem isTransient_of_isUniformlyBounded_liminf_meanDrift_pos
    (κ : Kernel ℕ ℕ) [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]
    (hub : IsUniformlyBounded κ)
    (hlim : 0 < Filter.liminf (meanDrift κ) Filter.atTop) (x : ℕ) :
    κ.IsTransient x := by
  obtain ⟨d, hd⟩ := isUniformlyBounded_iff.mp hub
  obtain ⟨ε, hε0, hε_lt⟩ := exists_between hlim
  have hbdd_ge : atTop.IsBoundedUnder (· ≥ ·) (meanDrift κ) :=
    ⟨-d, eventually_map.mpr (Eventually.of_forall fun i ↦ (abs_le.mp (hd.abs_meanDrift_le i)).1)⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf hε_lt hbdd_ge)
  refine isTransient_of_isUniformlyBounded_liminf_pos κ hub ?_ x
  refine lt_of_lt_of_le (EReal.coe_pos.mpr hε0)
    (le_liminf_of_le (h := eventually_atTop.mpr ⟨N₀, fun i hi ↦ ?_⟩))
  rw [extMeanDrift_eq_coe_meanDrift (hd.extMeanDrift_lt_top i)]
  exact EReal.coe_le_coe_iff.mpr (hN₀ i hi).le

end Papers.arxiv_2510_03937
