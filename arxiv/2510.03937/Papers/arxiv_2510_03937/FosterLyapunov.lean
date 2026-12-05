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

public import PaperLib.Probability.MarkovChain.PositiveRecurrence

import PaperLib.Probability.MarkovChain.FosterDrift
import PaperLib.Probability.MarkovChain.LyapunovRecurrence
import PaperLib.Probability.MarkovChain.LyapunovTransience

/-!
# Foster–Lyapunov Classification Criteria on `ℕ`

This module formalizes Section 2 of Dan Andrei Tudor, *"A Transience Criterion For Uniformly
Bounded Markov Chains With Asymptotically Zero Mean Drift"* (`arXiv:2510.03937v1`), establishing
the four incremental Foster–Lyapunov criteria for irreducible discrete-time Markov chains on `ℕ`
together with the positive-transition-probability corollary to a target state.

## Main declarations

* `Papers.arxiv_2510_03937.isPositiveRecurrent_of_foster_nat`,
  `Papers.arxiv_2510_03937.exists_counterexample_foster_pos_eps`: Foster's incremental positive
  recurrence criterion on `ℕ` (`≤ -ε` for `i ≥ N`) and a standing-assumption-compliant
  counterexample to the literal `+ε` upper bound.
* `Papers.arxiv_2510_03937.isPositiveRecurrent_of_forall_ne_ge`,
  `Papers.arxiv_2510_03937.isPositiveRecurrent_of_iInf_pos`: positive recurrence when transitions
  to a fixed state `j` from every `i ≠ j` are uniformly bounded away from zero.
* `Papers.arxiv_2510_03937.isTransient_of_fayolle_nat`,
  `Papers.arxiv_2510_03937.exists_counterexample_fayolle_without_boundary_dominance`:
  Fayolle–Malyshev–Menshikov bounded-jump positive-drift transience criterion on `ℕ` with boundary
  dominance `∃ k ≥ N, ∀ i < N, f i < f k`, together with an irreducible positive-recurrent
  counterexample when boundary dominance is omitted.
* `Papers.arxiv_2510_03937.isTransient_of_mertens_nat`: Mertens–Samuel-Cahn–Zamir bounded
  supermartingale transience criterion on `ℕ`.
* `Papers.arxiv_2510_03937.isRecurrent_of_mertens_nat`: Mertens–Samuel-Cahn–Zamir coercive
  supermartingale recurrence criterion on `ℕ`.

## Source correspondence

In `mean_drift_conditions.tex` (`arXiv:2510.03937v1`):
* `\label{fosterthm}`: `isPositiveRecurrent_of_foster_nat`,
  `exists_counterexample_foster_pos_eps`.
* `\label{awayfromzero}`: `isPositiveRecurrent_of_forall_ne_ge`,
  `isPositiveRecurrent_of_iInf_pos`.
* `\label{fayolle-transience}`: `isTransient_of_fayolle_nat`,
  `exists_counterexample_fayolle_without_boundary_dominance`.
* `\label{transient-mertens}`: `isTransient_of_mertens_nat`.
* `\label{recurrent-mertens}`: `isRecurrent_of_mertens_nat`.

## Formalization Notes

Two statement discrepancies in Section 2 of `arXiv:2510.03937v1` are paired with repaired theorems
and explicit irreducible Markov chain counterexamples on `ℕ`:
* In `\label{fosterthm}` (equation `\eqref{notinafoster}`), the incremental drift bound is printed
  with `+ε` (`∑_j p_{ij} (f(j) - f(i)) ≤ ε` for `i ≥ N`) rather than `-ε` (whereas the paper's
  own proof of `\label{awayfromzero}` and Pakes' lemma `\label{pakeslemma}` use `≤ -ε`). Under the
  literal `≤ ε` condition, the biased reflected walk on `ℕ` (`p = 2 / 3`) with `N = 1`, `ε = 1`,
  and `f(i) = i` is transient (`exists_counterexample_foster_pos_eps`).
  `isPositiveRecurrent_of_foster_nat` proves the intended `≤ -ε` criterion.
* In `\label{fayolle-transience}`, the bounded-jump positive-drift transience statement omits the
  boundary-dominance condition `∃ k ≥ N, ∀ i < N, f(i) < f(k)` ensuring that `f` takes a value
  outside `{0, …, N - 1}` strictly exceeding its values on `{0, …, N - 1}`. Without this
  condition, an explicit irreducible chain on `ℕ` with `N = 1`, `ε = 1`, `d = 3`, `f(0) = 2`, and
  `f(i + 1) = 0` satisfies all stated hypotheses while every state is positive recurrent
  (`exists_counterexample_fayolle_without_boundary_dominance`). `isTransient_of_fayolle_nat`
  includes `∃ k ≥ N, ∀ i < N, f i < f k`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace Papers.arxiv_2510_03937

private lemma summable_and_tsum_real_nat (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    Summable (fun j : ℕ ↦ μ.real {j}) ∧ ∑' j : ℕ, μ.real {j} = 1 := by
  have h1 : ∑' j : ℕ, μ {j} = 1 := by
    simpa only [Set.indicator_univ, measure_univ] using
      Measure.tsum_indicator_apply_singleton μ Set.univ MeasurableSet.univ
  have hs := ENNReal.summable_toReal (h1 ▸ ENNReal.one_ne_top)
  refine ⟨hs, ENNReal.ofReal_eq_one.mp <| by
    rw [ENNReal.ofReal_tsum_of_nonneg (f := fun j ↦ μ.real {j})
      (fun _ ↦ ENNReal.toReal_nonneg) hs]
    exact (tsum_congr fun j ↦ by
      rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μ {j})]).trans h1⟩

private lemma finite_lt_nat (N : ℕ) : {i : ℕ | i < N}.Finite :=
  (Set.finite_Iio N).subset fun _ hi ↦ hi

/-- **Foster's incremental positive recurrence criterion on `ℕ`.** For an irreducible Markov kernel
`κ` on `ℕ`, if there exist `N ≥ 1`, `ε > 0`, and a nonnegative function `f : ℕ → ℝ` whose one-step
increments `j ↦ (κ i).real {j} * (f j - f i)` are summable with sum `≤ -ε` for all `i ≥ N`, and
whose one-step expectations `j ↦ (κ i).real {j} * f j` are summable for all `i < N`, then every
state `x : ℕ` is positive recurrent for `κ`. -/
theorem isPositiveRecurrent_of_foster_nat
    (κ : Kernel ℕ ℕ) [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]
    {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε) {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hdrift : ∀ i ≥ N, Summable (fun j : ℕ ↦ (κ i).real {j} * (f j - f i)) ∧
      ∑' j : ℕ, (κ i).real {j} * (f j - f i) ≤ -ε)
    (hfin : ∀ i < N, Summable (fun j : ℕ ↦ (κ i).real {j} * f j)) (x : ℕ) :
    κ.IsPositiveRecurrent x := by
  let A : Set ℕ := {i : ℕ | i < N}
  have hAne : A.Nonempty := ⟨0, Nat.pos_of_ne_zero (by omega)⟩
  refine Kernel.isPositiveRecurrent_of_foster_real κ A (finite_lt_nat N) hAne ε hε f hf
    (fun i hi ↦ ?_) (fun i hi ↦ hfin i hi) x
  have hiN : N ≤ i := Nat.le_of_not_lt hi
  obtain ⟨hs_diff, hle_diff⟩ := hdrift i hiN
  obtain ⟨hsp, hp1⟩ := summable_and_tsum_real_nat (κ i)
  have hs_const : Summable fun j : ℕ ↦ (κ i).real {j} * f i := hsp.mul_right (f i)
  have hs_f : Summable fun j : ℕ ↦ (κ i).real {j} * f j :=
    (hs_diff.add hs_const).congr fun j ↦ by ring
  refine ⟨hs_f, ?_⟩
  have heq : (fun j : ℕ ↦ (κ i).real {j} * f j) =
      fun j : ℕ ↦ (κ i).real {j} * (f j - f i) + (κ i).real {j} * f i :=
    funext fun _ ↦ by ring
  rw [heq, hs_diff.tsum_add hs_const, tsum_mul_right, hp1, one_mul]
  linarith

/-- **Counterexample to the `+ε` drift typo in Foster's criterion:** the reflected nearest-neighbor
walk on `ℕ` with upward jump probability `2 / 3`, threshold `N = 1`, `ε = 1`, and `f i = i`
satisfies `1 ≤ N`, `0 < ε`, `0 ≤ f i`, summable drift `≤ ε` for `i ≥ N`, and summable one-step
expectations for `i < N`, yet every state is transient and not positive recurrent. -/
theorem exists_counterexample_foster_pos_eps :
    ∃ (κ : Kernel ℕ ℕ) (_ : IsMarkovKernel κ) (_ : κ.IsIrreducible Measure.count)
      (N : ℕ) (ε : ℝ) (f : ℕ → ℝ),
      1 ≤ N ∧ 0 < ε ∧ (∀ i, 0 ≤ f i) ∧
      (∀ i ≥ N, Summable (fun j : ℕ ↦ (κ i).real {j} * (f j - f i)) ∧
        ∑' j : ℕ, (κ i).real {j} * (f j - f i) ≤ ε) ∧
      (∀ i < N, Summable (fun j : ℕ ↦ (κ i).real {j} * f j)) ∧
      (∀ x, κ.IsTransient x) ∧ ∀ x, ¬ κ.IsPositiveRecurrent x := by
  let p : unitInterval := ⟨2 / 3, by constructor <;> norm_num⟩
  let κ : Kernel ℕ ℕ := Kernel.reflectedNatWalk p
  have hirr : κ.IsIrreducible Measure.count :=
    Kernel.isIrreducible_reflectedNatWalk p (by norm_num [p]) (by norm_num [p])
  let f : ℕ → ℝ := fun i ↦ (i : ℝ)
  have hzero_succ (m j : ℕ) (h1 : j ≠ m + 2) (h2 : j ≠ m) :
      (κ (m + 1)).real {j} = 0 := by
    rw [Measure.real_def, Kernel.reflectedNatWalk_succ, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton j),
      Measure.dirac_apply' _ (measurableSet_singleton j),
      Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr h1.symm),
      Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr h2.symm)]
    simp
  have hstep_eval (m : ℕ) :
      Summable (fun j : ℕ ↦ (κ (m + 1)).real {j} * (f j - f (m + 1))) ∧
        ∑' j : ℕ, (κ (m + 1)).real {j} * (f j - f (m + 1)) = 1 / 3 := by
    have hs : Summable fun j : ℕ ↦ (κ (m + 1)).real {j} * (f j - f (m + 1)) :=
      summable_of_ne_finset_zero (s := ({m + 2, m} : Finset ℕ)) fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        rw [hzero_succ m j hj.1 hj.2, zero_mul]
    refine ⟨hs, ?_⟩
    rw [tsum_eq_sum (s := ({m + 2, m} : Finset ℕ)) fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rw [hzero_succ m j hj.1 hj.2, zero_mul]]
    rw [Finset.sum_pair (by omega : m + 2 ≠ m)]
    have hp_up : (κ (m + 1)).real {m + 2} = 2 / 3 := by
      rw [Measure.real_def, Kernel.reflectedNatWalk_succ, add_apply, smul_apply, smul_apply,
        smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply_of_mem (Set.mem_singleton (m + 2)),
        Measure.dirac_apply' _ (measurableSet_singleton (m + 2)),
        Set.indicator_of_notMem (by simp), mul_one, mul_zero, add_zero]
      have hp_val : (p : ℝ) = 2 / 3 := rfl
      rw [hp_val, ENNReal.toReal_ofReal (by norm_num)]
    have hp_down : (κ (m + 1)).real {m} = 1 / 3 := by
      rw [Measure.real_def, Kernel.reflectedNatWalk_succ, add_apply, smul_apply, smul_apply,
        smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton m),
        Measure.dirac_apply_of_mem (Set.mem_singleton m),
        Set.indicator_of_notMem (by simp), mul_zero, mul_one, zero_add]
      have hp_val : (1 : ℝ) - (p : ℝ) = 1 / 3 := by norm_num [p]
      rw [hp_val, ENNReal.toReal_ofReal (by norm_num)]
    rw [hp_up, hp_down]
    dsimp only [f]
    push_cast
    ring
  have htrans : ∀ x : ℕ, κ.IsTransient x := fun x ↦ by
    refine κ.isTransient_of_fayolle_lyapunov_finite (A := ({0} : Set ℕ))
      (Set.finite_singleton 0) (Set.singleton_nonempty 0)
      (ε := 1 / 3) (d := 1) (by norm_num) (by norm_num) (f := f) (fun _ ↦ Nat.cast_nonneg _)
      (fun i hi ↦ ?_) (fun i hi j hgt ↦ ?_) (k := 1)
      (fun a ha ↦ by rw [Set.mem_singleton_iff.mp ha]; norm_num [f]) x
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hi)
      exact (hstep_eval m).2.ge
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hi)
      refine hzero_succ m j (fun hj1 ↦ ?_) (fun hj2 ↦ ?_)
      · rw [hj1] at hgt
        have habs : |f (m + 1) - f (m + 2)| = 1 := by
          dsimp only [f]; push_cast
          rw [show (m : ℝ) + 1 - ((m : ℝ) + 2) = -1 by ring]; norm_num
        linarith
      · rw [hj2] at hgt
        have habs : |f (m + 1) - f m| = 1 := by
          dsimp only [f]; push_cast
          rw [show (m : ℝ) + 1 - (m : ℝ) = 1 by ring]; norm_num
        linarith
  refine ⟨κ, inferInstance, hirr, 1, 1, f, le_rfl, zero_lt_one, fun _ ↦ Nat.cast_nonneg _,
    fun i hi ↦ ?_, fun i hi ↦ ?_, htrans, fun x ↦ (htrans x).not_isPositiveRecurrent⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact ⟨(hstep_eval m).1, by linarith [(hstep_eval m).2]⟩
  · have hi0 : i = 0 := by omega
    subst hi0
    refine summable_of_ne_finset_zero (s := ({1} : Finset ℕ)) fun j hj ↦ ?_
    have hj1 : j ≠ 1 := by simpa using hj
    rw [Measure.real_def, show κ 0 = Measure.dirac 1 from Kernel.reflectedNatWalk_zero p,
      Measure.dirac_apply' _ (measurableSet_singleton j),
      Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hj1.symm),
      ENNReal.toReal_zero, zero_mul]

/-- **Uniformly positive transition-to-target criterion for positive recurrence (pointwise lower
bound form).** If an irreducible Markov kernel `κ` on `ℕ` satisfies `(κ i).real {j} ≥ α > 0` for
a fixed state `j : ℕ` and every `i ≠ j`, then every state `x : ℕ` is positive recurrent for `κ`. -/
theorem isPositiveRecurrent_of_forall_ne_ge
    (κ : Kernel ℕ ℕ) [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]
    {j : ℕ} {α : ℝ} (hα : 0 < α) (hle : ∀ i, i ≠ j → α ≤ (κ i).real {j}) (x : ℕ) :
    κ.IsPositiveRecurrent x := by
  classical
  let V : ℕ → ℝ := fun k ↦ if k = j then 0 else 1
  have hV_nonneg : ∀ k, 0 ≤ V k := fun k ↦ by dsimp only [V]; split_ifs <;> norm_num
  have hV_le_one : ∀ k, V k ≤ 1 := fun k ↦ by dsimp only [V]; split_ifs <;> norm_num
  have hs_V (i : ℕ) : Summable fun k : ℕ ↦ (κ i).real {k} * V k :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg measureReal_nonneg (hV_nonneg k))
      (fun k ↦ (mul_le_mul_of_nonneg_left (hV_le_one k) measureReal_nonneg).trans_eq (mul_one _))
      (summable_and_tsum_real_nat (κ i)).1
  refine Kernel.isPositiveRecurrent_of_foster_real κ ({j} : Set ℕ) (Set.finite_singleton j)
    (Set.singleton_nonempty j) α hα V hV_nonneg (fun i hi ↦ ⟨hs_V i, ?_⟩)
    (fun i _ ↦ hs_V i) x
  have hij : i ≠ j := by simpa using hi
  obtain ⟨hsp, hp1⟩ := summable_and_tsum_real_nat (κ i)
  have hsum_eq : (∑' k : ℕ, (κ i).real {k} * V k) + (κ i).real {j} = 1 := by
    have hpt : ∀ k : ℕ, (κ i).real {k} * V k + (if k = j then (κ i).real {j} else 0) =
        (κ i).real {k} := fun k ↦ by
      dsimp only [V]
      by_cases hkj : k = j <;> simp [hkj]
    have hs_ind : Summable fun k : ℕ ↦ if k = j then (κ i).real {j} else (0 : ℝ) :=
      hasSum_ite_eq j ((κ i).real {j}) |>.summable
    have hts := (hs_V i).tsum_add hs_ind
    simp_rw [hpt] at hts
    rw [hp1, tsum_ite_eq] at hts
    exact hts.symm
  have hVi : V i = 1 := ite_eq_right hij
  rw [hVi]
  linarith [hle i hij]

/-- **Uniformly positive transition-to-target criterion for positive recurrence (`iInf` form).**
If `0 < ⨅ i : {i : ℕ // i ≠ j}, (κ i).real {j}` for an irreducible Markov kernel `κ` on `ℕ`, then
every state `x : ℕ` is positive recurrent for `κ`. -/
theorem isPositiveRecurrent_of_iInf_pos
    (κ : Kernel ℕ ℕ) [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]
    {j : ℕ} (hinf : 0 < ⨅ i : {i : ℕ // i ≠ j}, (κ i).real {j}) (x : ℕ) :
    κ.IsPositiveRecurrent x := by
  have hbdd : BddBelow (Set.range fun i : {i : ℕ // i ≠ j} ↦ (κ i.1).real {j}) :=
    ⟨0, by rintro _ ⟨i, rfl⟩; exact measureReal_nonneg⟩
  exact isPositiveRecurrent_of_forall_ne_ge κ hinf
    (fun i hij ↦ ciInf_le hbdd ⟨i, hij⟩) x

/-- **Fayolle–Malyshev–Menshikov bounded-jump positive-drift transience criterion on `ℕ`.** For an
irreducible Markov kernel `κ` on `ℕ`, if there exist `N ≥ 1`, `ε > 0`, `d > 0`, and a nonnegative
function `f : ℕ → ℝ` with mean drift `≥ ε` for all `i ≥ N`, zero transition probability whenever
`|f i - f j| > d`, and `∃ k ≥ N, ∀ i < N, f i < f k`, then every state `x : ℕ` is transient. -/
theorem isTransient_of_fayolle_nat
    (κ : Kernel ℕ ℕ) [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]
    {N : ℕ} (hN : 1 ≤ N) {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d)
    {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hdrift : ∀ i ≥ N, ε ≤ ∑' j : ℕ, (κ i).real {j} * (f j - f i))
    (hjump : ∀ i j : ℕ, d < |f i - f j| → (κ i).real {j} = 0)
    (hgt : ∃ k ≥ N, ∀ i < N, f i < f k) (x : ℕ) :
    κ.IsTransient x := by
  obtain ⟨k, _, hk⟩ := hgt
  exact κ.isTransient_of_fayolle_lyapunov_finite (A := {i : ℕ | i < N}) (finite_lt_nat N)
    ⟨0, Nat.pos_of_ne_zero (by omega)⟩ hε hd hf
    (fun i hi ↦ hdrift i (Nat.le_of_not_lt hi))
    (fun i _ j hdj ↦ hjump i j hdj) hk x

/-- **Counterexample to the Fayolle–Malyshev–Menshikov criterion without boundary dominance:**
there exists an irreducible Markov kernel `κ` on `ℕ` with `N = 1`, `ε = 1`, `d = 3`, and
nonnegative `f : ℕ → ℝ` satisfying summable drift `≥ ε` for all `i ≥ N` and `(κ i).real {j} = 0`
whenever `|f i - f j| > d`, yet every state of `κ` is positive recurrent and not transient. -/
theorem exists_counterexample_fayolle_without_boundary_dominance :
    ∃ (κ : Kernel ℕ ℕ) (_ : IsMarkovKernel κ) (_ : κ.IsIrreducible Measure.count)
      (N : ℕ) (ε d : ℝ) (f : ℕ → ℝ),
      1 ≤ N ∧ 0 < ε ∧ 0 < d ∧ (∀ i, 0 ≤ f i) ∧
      (∀ i ≥ N, Summable (fun j : ℕ ↦ (κ i).real {j} * (f j - f i)) ∧
        ε ≤ ∑' j : ℕ, (κ i).real {j} * (f j - f i)) ∧
      (∀ i j : ℕ, d < |f i - f j| → (κ i).real {j} = 0) ∧
      (∀ x, κ.IsPositiveRecurrent x) ∧ ∀ x, ¬ κ.IsTransient x := by
  obtain ⟨κ, hmarkov, hirr, A, ε, d, f, hA_eq, _, _, hε, hd, hf, hsumm, hdrift, hjump,
    _, _, hpos, hnot_trans⟩ := Kernel.exists_isPositiveRecurrent_fayolle_without_exceeding_set
  refine ⟨κ, hmarkov, hirr, 1, ε, d, f, le_rfl, hε, hd, hf, fun i hi ↦ ?_,
    fun i j hgt ↦ by rw [Measure.real_def, hjump i j hgt, ENNReal.toReal_zero], hpos, hnot_trans⟩
  have hiA : i ∉ A := by rw [hA_eq, Set.mem_singleton_iff]; omega
  exact ⟨hsumm i hiA, hdrift i hiA⟩

/-- **Mertens–Samuel-Cahn–Zamir bounded supermartingale transience criterion on `ℕ`.** For an
irreducible Markov kernel `κ` on `ℕ`, if `N ≥ 1` and a bounded function `f : ℕ → ℝ` satisfies
`∑' j, (κ i).real {j} * (f j - f i) ≤ 0` for all `i ≥ N` and `∃ k ≥ N, ∀ i ≤ N, f k < f i`, then
every state `x : ℕ` is transient for `κ`. -/
theorem isTransient_of_mertens_nat
    (κ : Kernel ℕ ℕ) [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]
    {N : ℕ} (hN : 1 ≤ N) {f : ℕ → ℝ} (hbdd : ∃ B : ℝ, ∀ i, |f i| ≤ B)
    (hdrift : ∀ i ≥ N, ∑' j : ℕ, (κ i).real {j} * (f j - f i) ≤ 0)
    (hlt : ∃ k ≥ N, ∀ i ≤ N, f k < f i) (x : ℕ) :
    κ.IsTransient x := by
  obtain ⟨k, _, hk⟩ := hlt
  exact κ.isTransient_of_lyapunov_bounded_finite (A := {i : ℕ | i < N}) (finite_lt_nat N)
    ⟨0, Nat.pos_of_ne_zero (by omega)⟩ hbdd
    (fun i hi ↦ hdrift i (Nat.le_of_not_lt hi))
    (fun i hi ↦ hk i (Nat.le_of_lt hi)) x

/-- **Mertens–Samuel-Cahn–Zamir coercive supermartingale recurrence criterion on `ℕ`.** For an
irreducible Markov kernel `κ` on `ℕ`, if a function `f : ℕ → ℝ` satisfies `f i → +∞` as `i → ∞`
and has summable nonpositive expected increment for all `i ≥ N`, then every state `x : ℕ` is
recurrent for `κ`. -/
theorem isRecurrent_of_mertens_nat
    (κ : Kernel ℕ ℕ) [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]
    {N : ℕ} {f : ℕ → ℝ}
    (hdrift : ∀ i ≥ N, Summable (fun j : ℕ ↦ (κ i).real {j} * (f j - f i)) ∧
      ∑' j : ℕ, (κ i).real {j} * (f j - f i) ≤ 0)
    (htend : Filter.Tendsto f Filter.atTop Filter.atTop) (x : ℕ) :
    κ.IsRecurrent x := by
  have hcoerc : ∀ M : ℝ, {i : ℕ | f i ≤ M}.Finite := fun M ↦ by
    obtain ⟨K, hK⟩ := (Filter.tendsto_atTop.mp htend (M + 1)).exists_forall_of_atTop
    refine (finite_lt_nat K).subset fun i hi ↦ ?_
    by_contra hiK
    have hgt := hK i (Nat.le_of_not_lt hiK)
    change f i ≤ M at hi
    linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ i : ℕ, c ≤ f i := by
    obtain ⟨K, hK⟩ := (Filter.tendsto_atTop.mp htend 0).exists_forall_of_atTop
    by_cases hK0 : K = 0
    · exact ⟨0, fun i ↦ hK i (by omega)⟩
    · obtain ⟨i_min, _, hi_min⟩ :=
        Finset.exists_min_image (Finset.range K) f ⟨0, Finset.mem_range.mpr (by omega)⟩
      refine ⟨min (f i_min) 0, fun i ↦ ?_⟩
      by_cases hi : i < K
      · exact (min_le_left _ _).trans (hi_min i (Finset.mem_range.mpr hi))
      · exact (min_le_right _ _).trans (hK i (Nat.le_of_not_lt hi))
  refine Kernel.isRecurrent_of_lyapunov_bddBelow κ {i : ℕ | i < N} (finite_lt_nat N) f c hc
    (fun i hi ↦ ?_) hcoerc x
  obtain ⟨hs_diff, hle_diff⟩ := hdrift i (Nat.le_of_not_lt hi)
  obtain ⟨hsp, hp1⟩ := summable_and_tsum_real_nat (κ i)
  have hs_const : Summable fun j : ℕ ↦ (κ i).real {j} * f i := hsp.mul_right (f i)
  have hs_f : Summable fun j : ℕ ↦ (κ i).real {j} * f j :=
    (hs_diff.add hs_const).congr fun j ↦ by ring
  refine ⟨hs_f, ?_⟩
  have heq : (fun j : ℕ ↦ (κ i).real {j} * f j) =
      fun j : ℕ ↦ (κ i).real {j} * (f j - f i) + (κ i).real {j} * f i :=
    funext fun _ ↦ by ring
  rw [heq, hs_diff.tsum_add hs_const, tsum_mul_right, hp1, one_mul]
  linarith

end Papers.arxiv_2510_03937
