module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter W. Glynn and Zeyu Zheng, "A Regeneration-based a Posteriori Error Bound for a Markov Chain
Stationary Distribution Truncation Algorithm", arXiv:2505.03157v1,
https://arxiv.org/abs/2505.03157v1. Original paper copyright (c) 2025 Peter W. Glynn and Zeyu Zheng,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2505_03157.Defs

import TauCeti.Probability.Kernel.Invariance

/-!
# Neumann Series and Regenerative Taboo Representations

Formalizes stopping-time APIs (`returnTime`, `exitTime`), finite truncation matrix invertibility
and Neumann series convergence `(I - \tilde B)^{-1} = \sum_{j=0}^\infty \tilde B^j`, and
regenerative taboo-series representations `(2)`–`(4)` (together with the `ℝ≥0∞` taboo-series
expectation identity used for `(9)`) from Section 2 (`lines 236–268`, `310–313`) of
`main.tex` (`arXiv:2505.03157`).
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Set
open TauCeti.Probability
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_2505_03157

/-! ### 1. Auxiliary stopping and hitting-time API -/

section StoppingTimes
variable {S : Type*}

/-- First positive return time `\tau(z) = \inf\{n \ge 1 : X_n = z\}` to `z`. -/
noncomputable def returnTime (z : S) : (ℕ → S) → WithTop ℕ := hittingAfter (fun k ω ↦ ω k) {z} 1

/-- Definitional expansion of `returnTime`. -/
theorem returnTime_def (z : S) : returnTime z = hittingAfter (fun k ω ↦ ω k) {z} 1 := rfl

/-- First exit time `T = \inf\{n \ge 0 : X_n \in A^c\}` from `A`. -/
noncomputable def exitTime (A : Set S) : (ℕ → S) → WithTop ℕ := hittingAfter (fun k ω ↦ ω k) Aᶜ 0

/-- Definitional expansion of `exitTime`. -/
theorem exitTime_def (A : Set S) : exitTime A = hittingAfter (fun k ω ↦ ω k) Aᶜ 0 := rfl

/-- Every path has `1 ≤ returnTime z ω`. -/
theorem one_le_returnTime (z : S) (ω : ℕ → S) : (1 : WithTop ℕ) ≤ returnTime z ω :=
  returnTime_def z ▸ le_hittingAfter ω

/-- Characterization of `(j : WithTop ℕ) < returnTime z ω`. -/
theorem lt_returnTime_iff (z : S) (j : ℕ) (ω : ℕ → S) :
    (j : WithTop ℕ) < returnTime z ω ↔ ∀ k ∈ Set.Icc 1 j, ω k ≠ z := by
  rw [returnTime_def, ← not_le, Nat.cast_withTop, hittingAfter_le_iff]; simp

/-- Characterization of `(j : WithTop ℕ) < exitTime A ω`. -/
theorem lt_exitTime_iff (A : Set S) (j : ℕ) (ω : ℕ → S) :
    (j : WithTop ℕ) < exitTime A ω ↔ ∀ k ≤ j, ω k ∈ A := by
  rw [exitTime_def, ← not_le, Nat.cast_withTop, hittingAfter_le_iff]; simp

/-- Characterization of `(j : WithTop ℕ) < min (returnTime z ω) (exitTime A ω)`. -/
theorem lt_min_returnTime_exitTime_iff (z : S) (A : Set S) (j : ℕ) (ω : ℕ → S) :
    (j : WithTop ℕ) < min (returnTime z ω) (exitTime A ω) ↔
      (∀ k ≤ j, ω k ∈ A) ∧ ∀ k ∈ Set.Icc 1 j, ω k ≠ z := by
  rw [lt_min_iff, lt_returnTime_iff, lt_exitTime_iff, and_comm]

/-- Step-ahead characterization of `((n + 1 : ℕ) : WithTop ℕ) < min (returnTime z) (exitTime A)`.
-/
theorem lt_min_returnTime_exitTime_succ_iff (z : S) (A : Set S) (n : ℕ) (ω : ℕ → S) :
    ((n + 1 : ℕ) : WithTop ℕ) < min (returnTime z ω) (exitTime A ω) ↔
      (n : WithTop ℕ) < min (returnTime z ω) (exitTime A ω) ∧ ω (n + 1) ∈ A \ {z} := by
  rw [lt_min_returnTime_exitTime_iff, lt_min_returnTime_exitTime_iff]
  refine ⟨fun ⟨hA, hz⟩ ↦ ⟨⟨fun k hk ↦ hA k (Nat.le_succ_of_le hk), fun k ⟨h1, hk⟩ ↦
      hz k ⟨h1, Nat.le_succ_of_le hk⟩⟩, hA _ le_rfl, hz _ ⟨by omega, le_rfl⟩⟩,
    fun ⟨⟨hA, hz⟩, hAn, hzn⟩ ↦ ⟨fun k hk ↦ (eq_or_lt_of_le hk).elim (· ▸ hAn) fun h ↦
      hA k (Nat.lt_succ_iff.mp h), fun k ⟨h1, hk⟩ ↦ (eq_or_lt_of_le hk).elim (· ▸ hzn) fun h ↦
        hz k ⟨h1, Nat.lt_succ_iff.mp h⟩⟩⟩

/-- At a finite return time `returnTime z ω = m`, the path visits `z`. -/
theorem apply_eq_of_returnTime_eq {z : S} {ω : ℕ → S} {m : ℕ}
    (hm : returnTime z ω = (m : WithTop ℕ)) : ω m = z := by
  have hne : hittingAfter (fun k ω ↦ ω k) {z} 1 ω ≠ ⊤ := by
    rw [← returnTime_def, hm]; exact WithTop.coe_ne_top
  have hm' := hittingAfter_mem_set_of_ne_top hne
  have hu : (hittingAfter (fun k ω ↦ ω k) {z} 1 ω).untopA = m := by rw [← returnTime_def, hm]; rfl
  simpa [hu] using hm'

/-- At a finite exit time `exitTime A ω = m`, the path leaves `A`. -/
theorem apply_mem_compl_of_exitTime_eq {A : Set S} {ω : ℕ → S} {m : ℕ}
    (hm : exitTime A ω = (m : WithTop ℕ)) : ω m ∈ Aᶜ := by
  have hne : hittingAfter (fun k ω ↦ ω k) Aᶜ 0 ω ≠ ⊤ := by
    rw [← exitTime_def, hm]; exact WithTop.coe_ne_top
  have hm' := hittingAfter_mem_set_of_ne_top hne
  have hu : (hittingAfter (fun k ω ↦ ω k) Aᶜ 0 ω).untopA = m := by rw [← exitTime_def, hm]; rfl
  rwa [hu] at hm'

private lemma lt_returnTime_shift_one_iff (z : S) (j : ℕ) (ω : ℕ → S) :
    ((j + 1 : ℕ) : WithTop ℕ) < returnTime z ω ↔
      ω 1 ≠ z ∧ (j : WithTop ℕ) < returnTime z ((shift S)^[1] ω) := by
  rw [lt_returnTime_iff, lt_returnTime_iff]; simp_rw [shift_iterate_apply]
  refine ⟨fun h ↦ ⟨h 1 ⟨le_rfl, by omega⟩, fun k ⟨h1, h2⟩ ↦ h (k + 1) ⟨by omega, by omega⟩⟩,
    fun ⟨h1, h⟩ k ⟨hk1, hkj⟩ ↦ ?_⟩
  rcases eq_or_lt_of_le hk1 with rfl | _
  · exact h1
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact h m ⟨by omega, by omega⟩

/-- One-step shift characterization of `(j + 1) < min (returnTime z) (exitTime A)`. -/
theorem lt_min_returnTime_exitTime_shift_one_iff (z : S) (A : Set S) (j : ℕ)
    {ω : ℕ → S} (h0 : ω 0 ∈ A) :
    ((j + 1 : ℕ) : WithTop ℕ) < min (returnTime z ω) (exitTime A ω) ↔ ω 1 ∈ A \ {z} ∧
      (j : WithTop ℕ) < min (returnTime z ((shift S)^[1] ω)) (exitTime A ((shift S)^[1] ω)) := by
  rw [lt_min_iff, lt_min_iff, lt_returnTime_shift_one_iff, lt_exitTime_iff, lt_exitTime_iff]
  simp_rw [shift_iterate_apply]
  refine ⟨fun ⟨⟨h1z, htau⟩, hA⟩ ↦ ⟨⟨hA 1 (by omega), h1z⟩, htau, fun k hk ↦ hA (k + 1) (by omega)⟩,
    fun ⟨⟨h1A, h1z⟩, htau, hA⟩ ↦ ⟨⟨h1z, htau⟩, fun k hk ↦ ?_⟩⟩
  rcases k with _ | k; exacts [h0, hA k (by omega)]

variable [MeasurableSpace S]

/-- `returnTime z` is a stopping time for `Filtration.piLE`. -/
theorem isStoppingTime_returnTime [MeasurableSingletonClass S] (z : S) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) (returnTime z) :=
  returnTime_def z ▸ Filtration.adapted_piLE.isStoppingTime_hittingAfter (measurableSet_singleton z)

/-- Measurability of `returnTime z`. -/
theorem measurable_returnTime [MeasurableSingletonClass S] (z : S) : Measurable (returnTime z) :=
  (isStoppingTime_returnTime z).measurable'

/-- Measurability of `{ω | (j : WithTop ℕ) < returnTime z ω}` in the full product `σ`-algebra. -/
theorem measurableSet_lt_returnTime [MeasurableSingletonClass S] (z : S) (j : ℕ) :
    MeasurableSet {ω : ℕ → S | (j : WithTop ℕ) < returnTime z ω} :=
  Filtration.le _ j _
    (by simpa only [← Nat.cast_withTop] using (isStoppingTime_returnTime z).measurableSet_gt j)

/-- `exitTime A` is a stopping time for `Filtration.piLE` when `A` is measurable. -/
theorem isStoppingTime_exitTime {A : Set S} (hA : MeasurableSet A) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) (exitTime A) :=
  exitTime_def A ▸ Filtration.adapted_piLE.isStoppingTime_hittingAfter hA.compl

/-- Measurability of `exitTime A` when `A` is measurable. -/
theorem measurable_exitTime {A : Set S} (hA : MeasurableSet A) : Measurable (exitTime A) :=
  (isStoppingTime_exitTime hA).measurable'

/-- Measurability of `{ω | (j : WithTop ℕ) < exitTime A ω}` when `A` is measurable. -/
theorem measurableSet_lt_exitTime {A : Set S} (hA : MeasurableSet A) (j : ℕ) :
    MeasurableSet {ω : ℕ → S | (j : WithTop ℕ) < exitTime A ω} :=
  Filtration.le _ j _ ((isStoppingTime_exitTime hA).measurableSet_gt j)

/-- `min (returnTime z ω) (exitTime A ω)` is a stopping time for `Filtration.piLE`. -/
theorem isStoppingTime_min_returnTime_exitTime [MeasurableSingletonClass S] (z : S)
    {A : Set S} (hA : MeasurableSet A) : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S))
      (fun ω ↦ min (returnTime z ω) (exitTime A ω)) :=
  (isStoppingTime_returnTime z).min (isStoppingTime_exitTime hA)

/-- Measurability of `{ω | (j : WithTop ℕ) < min (returnTime z ω) (exitTime A ω)}`. -/
theorem measurableSet_lt_min_returnTime_exitTime [MeasurableSingletonClass S] (z : S)
    {A : Set S} (hA : MeasurableSet A) (j : ℕ) :
    MeasurableSet {ω : ℕ → S | (j : WithTop ℕ) < min (returnTime z ω) (exitTime A ω)} :=
  Filtration.le _ j _ (by simpa only [← Nat.cast_withTop] using
    (isStoppingTime_min_returnTime_exitTime z hA).measurableSet_gt j)

/-- For a Markov kernel `κ` on a `[MeasurableSingletonClass S]` space started from `x ∈ A`,
`exitTime A` almost surely agrees with positive-time hitting of `Aᶜ`. -/
theorem exitTime_eq_hittingAfter_one_ae [MeasurableSingletonClass S] (κ : Kernel S S)
    [IsMarkovKernel κ] {A : Set S} {x : S} (hx : x ∈ A) : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ,
      exitTime A ω = hittingAfter (fun k ω ↦ ω k) Aᶜ 1 ω := by
  classical
  filter_upwards [markovChainLaw_dirac_ae_apply_zero κ x] with ω hω₀
  rw [exitTime_def, hittingAfter_def, hittingAfter_def]
  simp only [show ∀ i, (0 ≤ i ∧ ω i ∈ Aᶜ) ↔ (1 ≤ i ∧ ω i ∈ Aᶜ) from fun i ↦
    ⟨fun h ↦ ⟨Nat.one_le_iff_ne_zero.mpr fun h0 ↦ (h0 ▸ h.2) (hω₀ ▸ hx), h.2⟩,
      fun h ↦ ⟨Nat.zero_le i, h.2⟩⟩]

end StoppingTimes

/-! ### 2. Finite truncation invertibility and Neumann series -/

section NeumannSeries

/-- `Fintype` instance on `TruncInterior z A` induced by `hA : A.Finite`. -/
@[instance_reducible]
noncomputable def truncFintype {S : Type*} (z : S) {A : Set S} (hA : A.Finite) :
    Fintype (TruncInterior z A) := (hA.subset Set.sdiff_subset).fintype

variable {S : Type*} [MeasurableSpace S]

/-- Every entry of every natural power `(truncMatrix κ z A ^ j)` is nonnegative. -/
theorem truncMatrix_pow_nonneg (κ : Kernel S S) (z : S) (A : Set S) [Fintype (TruncInterior z A)]
    [DecidableEq (TruncInterior z A)] (j : ℕ) (x y : TruncInterior z A) :
    0 ≤ (truncMatrix κ z A ^ j) x y := by
  induction j generalizing x y with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ j ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (ih x w) (truncMatrix_nonneg κ z A w y)

/-- For a Markov kernel `κ` on a countable `[MeasurableSingletonClass S]` space with
`[Fintype (TruncInterior z A)]`, the sum of transition probabilities into `A \ {z}` is at most
`1 - P(u, s)` for any `s ∉ A \ {z}`. -/
theorem sum_truncInterior_transProb_le_one_sub (κ : Kernel S S) [IsMarkovKernel κ]
    [Countable S] [MeasurableSingletonClass S] (z : S) {A : Set S} [Fintype (TruncInterior z A)]
    (u : S) {s : S} (hs : s ∉ A \ {z}) :
    ∑ y : TruncInterior z A, transProb κ u y.1 ≤ 1 - transProb κ u s := by
  classical
  let img := Finset.univ.image (Subtype.val : TruncInterior z A → S)
  have hs_not : s ∉ img := fun h ↦ let ⟨y, _, hy⟩ := Finset.mem_image.mp h; hs (hy ▸ y.2)
  have hle : transProb κ u s + ∑ w ∈ img, transProb κ u w ≤ 1 := by
    rw [← Finset.sum_insert hs_not, ← tsum_transProb_eq_one κ u]
    exact (summable_transProb κ u).sum_le_tsum _ fun _ _ ↦ transProb_nonneg κ u _
  rw [Finset.sum_image (fun _ _ _ _ hab ↦ Subtype.ext hab)] at hle; linarith

/-- For a Markov kernel `κ` on a countable `[MeasurableSingletonClass S]` space with
`[Fintype (TruncInterior z A)]`, every row sum of `truncMatrix κ z A ^ j` is at most `1`. -/
theorem sum_truncMatrix_pow_le_one (κ : Kernel S S) [IsMarkovKernel κ] [Countable S]
    [MeasurableSingletonClass S] (z : S) (A : Set S) [Fintype (TruncInterior z A)]
    [DecidableEq (TruncInterior z A)] (j : ℕ) (x : TruncInterior z A) :
    ∑ y : TruncInterior z A, (truncMatrix κ z A ^ j) x y ≤ 1 := by
  induction j generalizing x with
  | zero => simp [Matrix.one_apply]
  | succ j ih =>
    simp_rw [pow_succ', Matrix.mul_apply]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
    calc ∑ w, truncMatrix κ z A x w * ∑ y, (truncMatrix κ z A ^ j) w y
        ≤ ∑ w, truncMatrix κ z A x w := Finset.sum_le_sum fun w _ ↦
          mul_le_of_le_one_right (truncMatrix_nonneg κ z A x w) (ih w)
      _ ≤ 1 - transProb κ x.1 z := by
          simp_rw [truncMatrix_apply]
          exact sum_truncInterior_transProb_le_one_sub κ z x.1 (·.2 rfl)
      _ ≤ 1 := sub_le_self 1 (transProb_nonneg κ x.1 z)

private lemma sum_truncMatrix_pow_add (κ : Kernel S S) (z : S) (A : Set S)
    [Fintype (TruncInterior z A)] [DecidableEq (TruncInterior z A)] (m n : ℕ)
    (x : TruncInterior z A) : ∑ y : TruncInterior z A, (truncMatrix κ z A ^ (m + n)) x y =
      ∑ w, (truncMatrix κ z A ^ m) x w * ∑ y, (truncMatrix κ z A ^ n) w y := by
  rw [_root_.pow_add]; simp_rw [Matrix.mul_apply]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]

private lemma sum_truncMatrix_pow_antitone (κ : Kernel S S) [IsMarkovKernel κ] [Countable S]
    [MeasurableSingletonClass S] (z : S) (A : Set S) [Fintype (TruncInterior z A)]
    [DecidableEq (TruncInterior z A)] {m n : ℕ} (hmn : m ≤ n) (x : TruncInterior z A) :
    ∑ y : TruncInterior z A, (truncMatrix κ z A ^ n) x y ≤
      ∑ y : TruncInterior z A, (truncMatrix κ z A ^ m) x y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn; rw [sum_truncMatrix_pow_add]
  exact Finset.sum_le_sum fun w _ ↦
    mul_le_of_le_one_right (truncMatrix_pow_nonneg ..) (sum_truncMatrix_pow_le_one κ z A k w)

private lemma sum_truncMatrix_pow_lt_one_of_pos_pow (κ : Kernel S S) [IsMarkovKernel κ]
    [Countable S] [MeasurableSingletonClass S] (z : S) (A : Set S) [Fintype (TruncInterior z A)]
    [DecidableEq (TruncInterior z A)] (m : ℕ) (x : TruncInterior z A)
    (hpos : 0 < (κ ^ m) x.1 {z}) : ∑ y : TruncInterior z A, (truncMatrix κ z A ^ m) x y < 1 := by
  induction m generalizing x with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.id_apply,
      Measure.dirac_apply' _ (measurableSet_singleton z),
      Set.indicator_of_notMem (by simpa [eq_comm] using x.2.2)] at hpos
    exact absurd hpos (lt_irrefl 0)
  | succ m ih =>
    have hsp : 0 < ∑' w : S, κ x.1 {w} * (κ ^ m) w {z} := by
      have hp := pow_add_apply_singleton κ 1 m x.1 z; rw [pow_one, Nat.add_comm 1 m] at hp
      rwa [← hp]
    obtain ⟨w, hw⟩ : ∃ w : S, κ x.1 {w} * (κ ^ m) w {z} ≠ 0 := by
      by_contra hn; push Not at hn; simp [tsum_congr hn] at hsp
    have hw1 : 0 < κ x.1 {w} := pos_iff_ne_zero.mpr (left_ne_zero_of_mul hw)
    have hw2 : 0 < (κ ^ m) w {z} := pos_iff_ne_zero.mpr (right_ne_zero_of_mul hw)
    by_cases hwA : w ∈ A \ {z}
    · have hBp : 0 < truncMatrix κ z A x ⟨w, hwA⟩ := truncMatrix_apply κ z A x ⟨w, hwA⟩ ▸
        transProb_def κ x.1 w ▸ ENNReal.toReal_pos hw1.ne' (measure_ne_top _ _)
      rw [Nat.add_comm m 1, sum_truncMatrix_pow_add, pow_one]
      calc ∑ u, truncMatrix κ z A x u * ∑ y, (truncMatrix κ z A ^ m) u y
          < ∑ u, truncMatrix κ z A x u := Finset.sum_lt_sum (fun u _ ↦
              mul_le_of_le_one_right (truncMatrix_nonneg ..) (sum_truncMatrix_pow_le_one κ z A m u))
              ⟨⟨w, hwA⟩, Finset.mem_univ _, mul_lt_of_lt_one_right hBp (ih ⟨w, hwA⟩ hw2)⟩
        _ ≤ 1 := by simpa only [pow_one] using sum_truncMatrix_pow_le_one κ z A 1 x
    · refine (sum_truncMatrix_pow_antitone κ z A (Nat.le_add_left 1 m) x).trans_lt ?_
      simp only [pow_one, truncMatrix_apply]
      exact (sum_truncInterior_transProb_le_one_sub κ z x.1 hwA).trans_lt (sub_lt_self 1
        (by rw [transProb_def]; exact ENNReal.toReal_pos hw1.ne' (measure_ne_top _ _)))

private noncomputable def neumannSeriesMatrix (κ : Kernel S S) (z : S) (A : Set S)
    [Fintype (TruncInterior z A)] [DecidableEq (TruncInterior z A)] :
    Matrix (TruncInterior z A) (TruncInterior z A) ℝ :=
  fun x y ↦ ∑' j : ℕ, (truncMatrix κ z A ^ j) x y

section Irred
variable (κ : Kernel S S) [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]
variable [MeasurableSingletonClass S]

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space with `[Fintype (TruncInterior z A)]`, some power `N ≥ 1` has row sums strictly `< 1`. -/
theorem exists_pow_row_sum_lt_one (z : S) (A : Set S) [Fintype (TruncInterior z A)]
    [DecidableEq (TruncInterior z A)] : ∃ N : ℕ, 0 < N ∧
      ∀ x : TruncInterior z A, ∑ y : TruncInterior z A, (truncMatrix κ z A ^ N) x y < 1 := by
  have _ : Countable S := countable_of_isIrreducible_count (κ := κ)
  choose m hm using fun x : TruncInterior z A ↦ exists_pos_pow_apply_singleton (κ := κ) x.1 z
  exact ⟨Finset.univ.sup m + 1, Nat.succ_pos _, fun x ↦ (sum_truncMatrix_pow_antitone κ z A
    ((Finset.le_sup (Finset.mem_univ x)).trans (Nat.le_succ _)) x).trans_lt
      (sum_truncMatrix_pow_lt_one_of_pos_pow κ z A (m x) x (hm x))⟩

private lemma exists_row_sum_geom_bound (z : S) (A : Set S) [Fintype (TruncInterior z A)]
    [DecidableEq (TruncInterior z A)] [Nonempty (TruncInterior z A)] :
    ∃ (N : ℕ) (ρ : ℝ), 0 < N ∧ 0 ≤ ρ ∧ ρ < 1 ∧ ∀ (q : ℕ) (x : TruncInterior z A),
      ∑ y : TruncInterior z A, (truncMatrix κ z A ^ (q * N)) x y ≤ ρ ^ q := by
  have _ : Countable S := countable_of_isIrreducible_count (κ := κ)
  obtain ⟨N, hN, hrow⟩ := exists_pow_row_sum_lt_one κ z A
  let f : TruncInterior z A → ℝ := fun u ↦ ∑ y, (truncMatrix κ z A ^ N) u y
  let ρ : ℝ := Finset.univ.sup' Finset.univ_nonempty f
  have hρ0 : 0 ≤ ρ := (Finset.sum_nonneg fun y _ ↦ truncMatrix_pow_nonneg ..).trans
    (Finset.le_sup' f (Finset.mem_univ (Classical.arbitrary _)))
  refine ⟨N, ρ, hN, hρ0, (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun u _ ↦ hrow u,
    fun q x ↦ ?_⟩
  induction q generalizing x with
  | zero => simp [Matrix.one_apply]
  | succ q ih =>
    rw [Nat.succ_mul, Nat.add_comm (q * N) N, sum_truncMatrix_pow_add]
    exact ((Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (ih w)
      (truncMatrix_pow_nonneg ..)).trans_eq (Finset.sum_mul ..).symm).trans
      ((mul_le_mul_of_nonneg_right (Finset.le_sup' f (Finset.mem_univ x))
        (pow_nonneg hρ0 q)).trans_eq (pow_succ' ρ q).symm)

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space with finite `TruncInterior z A`, entrywise powers `(truncMatrix κ z A ^ j) x y` tend to
`0` as `j → ∞`. -/
theorem tendsto_truncMatrix_pow_zero (z : S) (A : Set S) [Fintype (TruncInterior z A)]
    [DecidableEq (TruncInterior z A)] (x y : TruncInterior z A) :
    Tendsto (fun j : ℕ ↦ (truncMatrix κ z A ^ j) x y) atTop (nhds 0) := by
  have _ : Countable S := countable_of_isIrreducible_count (κ := κ)
  have _ : Nonempty (TruncInterior z A) := ⟨x⟩
  obtain ⟨N, ρ, hN, hρ0, hρ1, hbd⟩ := exists_row_sum_geom_bound κ z A
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b * N, fun j hj ↦ (Nat.le_div_iff_mul_le hN).mpr hj⟩))
    (fun _ ↦ truncMatrix_pow_nonneg ..) fun j ↦
      ((Finset.single_le_sum (fun _ _ ↦ truncMatrix_pow_nonneg ..) (Finset.mem_univ y)).trans
        (sum_truncMatrix_pow_antitone κ z A (Nat.div_mul_le_self j N) x)).trans (hbd (j / N) x)

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space with finite `TruncInterior z A`, entrywise powers `j ↦ (truncMatrix κ z A ^ j) x y` are
summable. -/
theorem summable_truncMatrix_pow (z : S) (A : Set S) [Fintype (TruncInterior z A)]
    [DecidableEq (TruncInterior z A)] (x y : TruncInterior z A) :
    Summable (fun j : ℕ ↦ (truncMatrix κ z A ^ j) x y) := by
  have _ : Countable S := countable_of_isIrreducible_count (κ := κ)
  have _ : Nonempty (TruncInterior z A) := ⟨x⟩
  obtain ⟨N, ρ, hN, hρ0, hρ1, hbd⟩ := exists_row_sum_geom_bound κ z A
  refine summable_of_sum_range_le (fun _ ↦ truncMatrix_pow_nonneg ..) (c := (N : ℝ) * (1 - ρ)⁻¹)
    fun n ↦ ?_
  have hsplit : ∀ k : ℕ, ∑ j ∈ Finset.range (k * N), (truncMatrix κ z A ^ j) x y ≤
      ∑ q ∈ Finset.range k, (N : ℝ) * ρ ^ q := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ]
      exact add_le_add ihk ((Finset.sum_le_sum fun _ _ ↦ ((Finset.single_le_sum (fun _ _ ↦
        truncMatrix_pow_nonneg ..) (Finset.mem_univ y)).trans (sum_truncMatrix_pow_antitone κ z A
        (Nat.le_add_right _ _) x)).trans (hbd k x)).trans_eq (by simp))
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_mul_of_pos_right n hN))
    fun _ _ _ ↦ truncMatrix_pow_nonneg ..).trans (((hsplit n).trans_eq
    (Finset.mul_sum ..).symm).trans (mul_le_mul_of_nonneg_left
    (((summable_geometric_of_lt_one hρ0 hρ1).sum_le_tsum (Finset.range n)
      (fun _ _ ↦ pow_nonneg hρ0 _)).trans_eq (tsum_geometric_of_lt_one hρ0 hρ1))
    (Nat.cast_nonneg N)))

private lemma one_sub_truncMatrix_mul_neumannSeries (z : S) (A : Set S)
    [Fintype (TruncInterior z A)] [DecidableEq (TruncInterior z A)] :
    (1 - truncMatrix κ z A) * neumannSeriesMatrix κ z A = 1 := by
  ext x y
  have ht : ∑ w, truncMatrix κ z A x w * neumannSeriesMatrix κ z A w y =
      ∑' j : ℕ, (truncMatrix κ z A ^ (j + 1)) x y := by
    simp_rw [neumannSeriesMatrix, ← tsum_mul_left, ← Summable.tsum_finsetSum fun w _ ↦
      (summable_truncMatrix_pow κ z A w y).mul_left _]
    exact tsum_congr fun j ↦ by rw [pow_succ', Matrix.mul_apply]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply, ht]
  change (∑' j, (truncMatrix κ z A ^ j) x y) - (∑' j, (truncMatrix κ z A ^ (j + 1)) x y) = _
  rw [(summable_truncMatrix_pow κ z A x y).tsum_eq_zero_add, pow_zero]; ring

private lemma neumannSeries_mul_one_sub_truncMatrix (z : S) (A : Set S)
    [Fintype (TruncInterior z A)] [DecidableEq (TruncInterior z A)] :
    neumannSeriesMatrix κ z A * (1 - truncMatrix κ z A) = 1 := by
  ext x y
  have ht : ∑ w, neumannSeriesMatrix κ z A x w * truncMatrix κ z A w y =
      ∑' j : ℕ, (truncMatrix κ z A ^ (j + 1)) x y := by
    simp_rw [neumannSeriesMatrix, ← tsum_mul_right, ← Summable.tsum_finsetSum fun w _ ↦
      (summable_truncMatrix_pow κ z A x w).mul_right _]
    exact tsum_congr fun j ↦ by rw [pow_succ, Matrix.mul_apply]
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_apply, ht]
  change (∑' j, (truncMatrix κ z A ^ j) x y) - (∑' j, (truncMatrix κ z A ^ (j + 1)) x y) = _
  rw [(summable_truncMatrix_pow κ z A x y).tsum_eq_zero_add, pow_zero]; ring

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space with finite `TruncInterior z A`, `1 - truncMatrix κ z A` is a unit in the matrix algebra
on `TruncInterior z A`. -/
theorem isUnit_one_sub_truncMatrix (z : S) (A : Set S) [Fintype (TruncInterior z A)]
    [DecidableEq (TruncInterior z A)] : IsUnit (1 - truncMatrix κ z A) :=
  ⟨⟨1 - truncMatrix κ z A, neumannSeriesMatrix κ z A,
    one_sub_truncMatrix_mul_neumannSeries κ z A, neumannSeries_mul_one_sub_truncMatrix κ z A⟩, rfl⟩

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space and finite `A` (`Fintype (TruncInterior z A)`), `truncInv κ z hA x y` equals the Neumann
series `∑' j, (truncMatrix κ z A ^ j) x y`. -/
theorem truncInv_eq_tsum (z : S) {A : Set S} (hA : A.Finite) [Fintype (TruncInterior z A)]
    [DecidableEq (TruncInterior z A)] (x y : TruncInterior z A) :
    truncInv κ z hA x y = ∑' j : ℕ, (truncMatrix κ z A ^ j) x y :=
  truncInv_eq_inv κ z hA ▸
    congrFun (congrFun (Matrix.inv_eq_left_inv (neumannSeries_mul_one_sub_truncMatrix κ z A)) x) y

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space and finite `A`, every entry of `truncInv κ z hA` is nonnegative. -/
theorem truncInv_nonneg (z : S) {A : Set S} (hA : A.Finite) (x y : TruncInterior z A) :
    0 ≤ truncInv κ z hA x y := by
  let _ := truncFintype z hA; let _ := Classical.decEq (TruncInterior z A)
  rw [truncInv_eq_tsum]; exact tsum_nonneg fun _ ↦ truncMatrix_pow_nonneg ..

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space and finite `A`, every diagonal entry of `truncInv κ z hA` is at least `1`. -/
theorem one_le_truncInv_self (z : S) {A : Set S} (hA : A.Finite) (x : TruncInterior z A) :
    1 ≤ truncInv κ z hA x x := by
  let _ := truncFintype z hA; let _ := Classical.decEq (TruncInterior z A)
  rw [truncInv_eq_tsum]; exact (by simp : (1 : ℝ) = (truncMatrix κ z A ^ 0) x x).trans_le
    ((summable_truncMatrix_pow κ z A x x).le_tsum 0 fun _ _ ↦ truncMatrix_pow_nonneg ..)

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space and finite `A`, `1 ≤ truncDenom κ z hA`. -/
theorem truncDenom_ge_one (z : S) {A : Set S} (hA : A.Finite) : 1 ≤ truncDenom κ z hA :=
  truncDenom_def κ z hA ▸ le_add_of_nonneg_right
    (truncNuInvMul_nonneg κ z hA (truncInv_nonneg κ z hA) fun _ ↦ zero_le_one)

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space and finite `A`, `0 < truncDenom κ z hA`. -/
theorem truncDenom_pos (z : S) {A : Set S} (hA : A.Finite) : 0 < truncDenom κ z hA :=
  lt_of_lt_of_le zero_lt_one (truncDenom_ge_one κ z hA)

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space and finite `A` with `[Fintype (TruncInterior z A)]`, Neumann series expansion for
`truncInvMulVec κ z hA v x`. -/
theorem truncInvMulVec_eq_tsum (z : S) {A : Set S} (hA : A.Finite) [Fintype (TruncInterior z A)]
    [DecidableEq (TruncInterior z A)] (v : TruncInterior z A → ℝ) (x : TruncInterior z A) :
    truncInvMulVec κ z hA v x = ∑' j : ℕ, ((truncMatrix κ z A ^ j) *ᵥ v) x := by
  rw [truncInvMulVec_eq_sum]; simp_rw [truncInv_eq_tsum, ← tsum_mul_right]
  rw [← Summable.tsum_finsetSum fun y _ ↦ (summable_truncMatrix_pow κ z A x y).mul_right (v y)]
  rfl

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space and finite `A` with `[Fintype (TruncInterior z A)]`, Neumann series expansion for
`truncMulInvVec κ z hA u y`. -/
theorem truncMulInvVec_eq_tsum (z : S) {A : Set S} (hA : A.Finite) [Fintype (TruncInterior z A)]
    [DecidableEq (TruncInterior z A)] (u : TruncInterior z A → ℝ) (y : TruncInterior z A) :
    truncMulInvVec κ z hA u y = ∑' j : ℕ, (u ᵥ* (truncMatrix κ z A ^ j)) y := by
  rw [truncMulInvVec_eq_sum]; simp_rw [truncInv_eq_tsum, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun x _ ↦ (summable_truncMatrix_pow κ z A x y).mul_left (u x)]
  rfl

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space and finite `A`, `truncMulInvVec κ z hA u y` is nonnegative for entrywise nonnegative
`u`. -/
theorem truncMulInvVec_nonneg (z : S) {A : Set S} (hA : A.Finite) {u : TruncInterior z A → ℝ}
    (hu : ∀ x, 0 ≤ u x) (y : TruncInterior z A) : 0 ≤ truncMulInvVec κ z hA u y := by
  let _ := truncFintype z hA; rw [truncMulInvVec_eq_sum]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hu x) (truncInv_nonneg κ z hA x y)

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space and finite `A` with `[Fintype (TruncInterior z A)]`, resolvent identity
`((I - \tilde B)^{-1} v)(x) = v(x) + (\tilde B (I - \tilde B)^{-1} v)(x)`. -/
theorem truncInvMulVec_eq_add_mul (z : S) {A : Set S} (hA : A.Finite) [Fintype (TruncInterior z A)]
    (v : TruncInterior z A → ℝ) (x : TruncInterior z A) : truncInvMulVec κ z hA v x =
      v x + ∑ y : TruncInterior z A, truncMatrix κ z A x y * truncInvMulVec κ z hA v y := by
  let _ := Classical.decEq (TruncInterior z A)
  have hm := congrFun (show (1 - truncMatrix κ z A) *ᵥ truncInvMulVec κ z hA v = v by
    rw [truncInvMulVec_eq_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_truncMatrix κ z A)),
      Matrix.one_mulVec]) x
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at hm
  simp only [Matrix.mulVec, dotProduct] at hm; linarith

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space and finite `A` with `[Fintype (TruncInterior z A)]`, right resolvent identity
`(u (I - \tilde B)^{-1})(y) = u(y) + ((u (I - \tilde B)^{-1}) \tilde B)(y)`. -/
theorem truncMulInvVec_eq_add_mul (z : S) {A : Set S} (hA : A.Finite) [Fintype (TruncInterior z A)]
    (u : TruncInterior z A → ℝ) (y : TruncInterior z A) : truncMulInvVec κ z hA u y =
      u y + ∑ x : TruncInterior z A, truncMulInvVec κ z hA u x * truncMatrix κ z A x y := by
  let _ := Classical.decEq (TruncInterior z A)
  have hm := congrFun (show truncMulInvVec κ z hA u ᵥ* (1 - truncMatrix κ z A) = u by
    rw [truncMulInvVec_eq_vecMul, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_truncMatrix κ z A)),
      Matrix.vecMul_one]) y
  rw [Matrix.vecMul_sub, Matrix.vecMul_one, Pi.sub_apply] at hm
  simp only [Matrix.vecMul, dotProduct] at hm; linarith

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space and finite `A`, `truncProb κ z hA y` is nonnegative for every `y : S`. -/
theorem truncProb_nonneg (z : S) {A : Set S} (hA : A.Finite) (y : S) : 0 ≤ truncProb κ z hA y := by
  by_cases hyz : y = z
  · rw [hyz, truncProb_self]; exact inv_nonneg.mpr (truncDenom_pos κ z hA).le
  · by_cases hyA : y ∈ A
    · rw [truncProb_of_mem_diff κ z hA ⟨hyA, hyz⟩]
      exact div_nonneg (truncMulInvVec_nonneg κ z hA (fun x ↦ transProb_nonneg κ z x.1) _)
        (truncDenom_pos κ z hA).le
    · rw [truncProb_of_notMem κ z hA hyA hyz]

end Irred
end NeumannSeries

/-! ### 3. Taboo series and regenerative representations -/

section TabooAndRegenerative
variable {S : Type*} [MeasurableSpace S]

private lemma tsum_eq_self_add_tsum_complSingleton {S : Type*} (z : S) (f : S → ℝ≥0∞) :
    ∑' x : S, f x = f z + ∑' x : ComplSingleton z, f x.1 := by
  classical
  rw [tsum_eq_add_tsum_ite z]; congr 1; change _ = ∑' x : ↑({z}ᶜ : Set S), f x.1
  rw [tsum_subtype ({z}ᶜ : Set S) f]; exact tsum_congr fun x ↦ by by_cases h : x = z <;> simp [h]

/-- On a `[MeasurableSingletonClass S]` space, decompose a restricted Lebesgue integral of
`f (ω j)` over a measurable set `E` almost surely supported in a countable subtype `{s | P s}`. -/
theorem setLIntegral_eq_tsum_subtype [MeasurableSingletonClass S] (P : S → Prop)
    {μ : Measure (ℕ → S)} {E : Set (ℕ → S)} (hE : MeasurableSet E) (j : ℕ) (f : S → ℝ≥0∞)
    (hP : {s : S | P s}.Countable) (hdom : ∀ᵐ ω ∂μ, ω ∈ E → P (ω j)) :
    ∫⁻ ω in E, f (ω j) ∂μ = ∑' w : {s : S // P s}, μ {ω | ω ∈ E ∧ ω j = w.1} * f w.1 := by
  have _ : Countable {s : S // P s} := hP.to_subtype
  have hae : E =ᵐ[μ] (E ∩ (fun ω : ℕ → S ↦ ω j) ⁻¹' {s | P s}) := by
    filter_upwards [hdom] with ω hω; exact ⟨fun h ↦ ⟨h, hω h⟩, fun h ↦ h.1⟩
  have huni : E ∩ (fun ω : ℕ → S ↦ ω j) ⁻¹' {s | P s} =
      ⋃ w : {s : S // P s}, {ω : ℕ → S | ω ∈ E ∧ ω j = w.1} := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨ω j, h2⟩, h1, rfl⟩, fun ⟨w, h1, h2⟩ ↦ ⟨h1, h2 ▸ w.2⟩⟩
  have hdisj : Pairwise (Disjoint on fun w : {s : S // P s} ↦ {ω | ω ∈ E ∧ ω j = w.1}) :=
    fun _ _ hab ↦ Set.disjoint_left.mpr fun _ ⟨_, ha⟩ ⟨_, hb⟩ ↦ hab (Subtype.ext (ha.symm.trans hb))
  have hm : ∀ w : {s : S // P s}, MeasurableSet {ω : ℕ → S | ω ∈ E ∧ ω j = w.1} :=
    fun w ↦ hE.inter ((measurableSet_singleton w.1).preimage (measurable_pi_apply j))
  rw [Measure.restrict_congr_set hae, huni, lintegral_iUnion hm hdisj]
  exact tsum_congr fun w ↦ by
    rw [setLIntegral_congr_fun (hm w) (fun _ hω ↦ by rw [hω.2]), MeasureTheory.setLIntegral_const,
      mul_comm]

/-- For a Markov kernel `κ` on a `[MeasurableSingletonClass S]` space, under
`markovChainLaw (dirac x) κ`, any event requiring `ω 0 = y ≠ x` has measure zero. -/
theorem prob_dirac_eval_zero_ne [MeasurableSingletonClass S] (κ : Kernel S S)
    [IsMarkovKernel κ] {x y : S} (hxy : y ≠ x) (p : (ℕ → S) → Prop) :
    markovChainLaw (Measure.dirac x) κ {ω | p ω ∧ ω 0 = y} = 0 := by
  refine measure_mono_null (t := {ω | ω 0 = y}) (fun _ hω ↦ hω.2) ?_
  rw [Measure.markovChainLaw_setOf_apply_eq_comp, pow_zero, Kernel.one_def, Measure.id_comp,
    Measure.dirac_apply' _ (measurableSet_singleton y),
    Set.indicator_of_notMem (by simpa [eq_comm] using hxy)]

private lemma tabooMatrixPowENNReal_eq_prob [Countable S] [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsMarkovKernel κ] (z : S) (j : ℕ) (x y : ComplSingleton z) :
    tabooMatrixPowENNReal κ z j x y = markovChainLaw (Measure.dirac x.1) κ
      {ω | (j : WithTop ℕ) < returnTime z ω ∧ ω j = y.1} := by
  classical
  induction j generalizing x y with
  | zero =>
    rw [tabooMatrixPowENNReal_zero]
    have hset : {ω : ℕ → S | ((0 : ℕ) : WithTop ℕ) < returnTime z ω ∧ ω 0 = y.1} =
        {ω | ω 0 = y.1} := by
      ext ω; simp only [Set.mem_ofPred_eq, and_iff_right_iff_imp]
      exact fun _ ↦ lt_of_lt_of_le (WithTop.coe_lt_coe.mpr Nat.zero_lt_one) (one_le_returnTime z ω)
    rw [hset, Measure.markovChainLaw_setOf_apply_eq_comp, pow_zero, Kernel.one_def,
      Measure.id_comp, Measure.dirac_apply' _ (measurableSet_singleton y.1)]
    split_ifs with hxy
    · simp [hxy]
    · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (mt Subtype.ext hxy))]
  | succ j ih =>
    rw [tabooMatrixPowENNReal_succ]
    have hset : {ω : ℕ → S | ((j + 1 : ℕ) : WithTop ℕ) < returnTime z ω ∧ ω (j + 1) = y.1} =
        {ω | (j : WithTop ℕ) < returnTime z ω} ∩ (fun ω ↦ ω (j + 1)) ⁻¹' {y.1} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, mem_singleton_iff]
      refine ⟨fun ⟨hlt, hω⟩ ↦ ⟨lt_trans (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self j)) hlt, hω⟩,
        fun ⟨hlt, hω⟩ ↦ ⟨?_, hω⟩⟩
      rw [lt_returnTime_iff] at hlt ⊢; intro k ⟨hk1, hkj⟩
      exact (eq_or_lt_of_le hkj).elim (· ▸ hω ▸ y.2) fun h ↦ hlt k ⟨hk1, Nat.lt_succ_iff.mp h⟩
    rw [hset, Measure.markovChainLaw_inter_preimage_eval_succ (Measure.dirac x.1) κ j
        (by simpa only [← Nat.cast_withTop] using (isStoppingTime_returnTime z).measurableSet_gt j)
        (measurableSet_singleton y.1),
      setLIntegral_eq_tsum_subtype (· ≠ z) (measurableSet_lt_returnTime z j) j (fun w ↦ κ w {y.1})
        (Set.to_countable _) (by
          filter_upwards [markovChainLaw_dirac_ae_apply_zero κ x.1] with ω hω₀ hlt
          rcases j with _ | k
          exacts [hω₀ ▸ x.2, (lt_returnTime_iff z (k + 1) ω).mp hlt _ ⟨by omega, le_rfl⟩])]
    exact tsum_congr fun w ↦ by simp only [Set.mem_ofPred_eq]; rw [ih x w]

/-- For a Markov kernel `κ` on a countable `[MeasurableSingletonClass S]` space and `y ≠ z`,
`κ.excursionMeasure z {y}` equals `tabooVisitENNReal κ z ⟨y, hy⟩`. -/
theorem excursionMeasure_apply_singleton_eq_tabooVisitENNReal [Countable S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ] (z : S)
    {y : S} (hy : y ≠ z) : κ.excursionMeasure z {y} = tabooVisitENNReal κ z ⟨y, hy⟩ := by
  rw [excursionMeasure_apply κ z (measurableSet_singleton y), tabooVisitENNReal_def]
  simp_rw [← returnTime_def]
  have h0 : markovChainLaw (Measure.dirac z) κ
      {ω | ((0 : ℕ) : WithTop ℕ) < returnTime z ω ∧ ω 0 ∈ ({y} : Set S)} = 0 := by
    simpa only [Set.mem_singleton_iff] using
      prob_dirac_eval_zero_ne κ hy (fun ω ↦ ((0 : ℕ) : WithTop ℕ) < returnTime z ω)
  rw [tsum_eq_zero_add' CompleteLattice.summable, h0, zero_add]
  refine tsum_congr fun j ↦ ?_
  let E : Set (ℕ → S) := {η | η 0 ≠ z ∧ (j : WithTop ℕ) < returnTime z η ∧ η j = y}
  have hpre : {ω : ℕ → S | ((j + 1 : ℕ) : WithTop ℕ) < returnTime z ω ∧
      ω (j + 1) ∈ ({y} : Set S)} = (shift S)^[1] ⁻¹' E := by
    ext ω; simp only [E, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      lt_returnTime_shift_one_iff, shift_iterate_apply, Nat.zero_add, and_assoc]
  have hEm : MeasurableSet E :=
    (((measurableSet_singleton z).preimage (measurable_pi_apply 0)).compl).inter
      ((measurableSet_lt_returnTime z j).inter
        ((measurableSet_singleton y).preimage (measurable_pi_apply j)))
  rw [hpre, ← Measure.map_apply (measurable_shift_iterate 1) hEm,
    Measure.markovChainLaw_map_shift_iterate (Measure.dirac z) κ 1, pow_one,
    Measure.dirac_bind κ.measurable, Measure.markovChainLaw_eq_comp,
    Measure.bind_apply hEm (Kernel.aemeasurable _), lintegral_countable',
    tsum_eq_self_add_tsum_complSingleton z, Kernel.markovChainKernel_apply,
    measure_mono_null (t := {η : ℕ → S | ¬ η 0 = z}) (fun _ (hη : _ ∈ E) (h0 : _ = z) ↦ hη.1 h0)
      (ae_iff.mp (markovChainLaw_dirac_ae_apply_zero κ z)), zero_mul, zero_add]
  refine tsum_congr fun x ↦ ?_; rw [Kernel.markovChainKernel_apply, mul_comm]; congr 1
  have hEae : E =ᵐ[markovChainLaw (Measure.dirac x.1) κ]
      {η | (j : WithTop ℕ) < returnTime z η ∧ η j = y} := by
    filter_upwards [markovChainLaw_dirac_ae_apply_zero κ x.1] with η hη
    simp only [E, Set.mem_ofPred_eq, hη, x.2, ne_eq, not_false_eq_true, true_and]
  rw [measure_congr hEae, tabooMatrixPowENNReal_eq_prob κ z j x ⟨y, hy⟩]

/-- For a Markov kernel `κ` on a countable `[MeasurableSingletonClass S]` space, the expected
nonnegative cycle sum `∫⁻ ω, ∑' j, {j < returnTime z ω}.indicator (r (ω j))` equals
`tabooCycleSumENNReal κ z r`. -/
theorem lintegral_cycle_sum_eq_tabooCycleSumENNReal [Countable S] [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsMarkovKernel κ] (z : S) (r : S → ℝ≥0∞) :
    ∫⁻ ω, ∑' j : ℕ, {ω | (j : WithTop ℕ) < returnTime z ω}.indicator (fun ω ↦ r (ω j)) ω
        ∂markovChainLaw (Measure.dirac z) κ = tabooCycleSumENNReal κ z r := by
  simp_rw [returnTime_def]
  rw [← lintegral_excursionMeasure κ z (measurable_of_countable r), lintegral_countable',
    tabooCycleSumENNReal_def, tsum_eq_self_add_tsum_complSingleton z,
    excursionMeasure_singleton_self, mul_one]
  exact congrArg (r z + ·) (tsum_congr fun y ↦ by
    rw [excursionMeasure_apply_singleton_eq_tabooVisitENNReal κ z y.2, mul_comm])

/-- For a Markov kernel `κ` on a countable `[MeasurableSingletonClass S]` space, the extended
mean return time `κ.meanReturnTime z` equals
`1 + ∑' y : ComplSingleton z, tabooVisitENNReal κ z y`. -/
theorem meanReturnTime_eq_tabooCycleSum [Countable S] [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsMarkovKernel κ] (z : S) :
    κ.meanReturnTime z = 1 + ∑' y : ComplSingleton z, tabooVisitENNReal κ z y := by
  have h := lintegral_excursionMeasure κ z (f := fun _ ↦ (1 : ℝ≥0∞)) measurable_const
  simp only [MeasureTheory.lintegral_const, one_mul, excursionMeasure_univ] at h
  rw [h]; simp_rw [← returnTime_def]
  simpa only [tabooCycleSumENNReal_def, Pi.one_apply, mul_one] using
    lintegral_cycle_sum_eq_tabooCycleSumENNReal κ z (fun _ ↦ 1)

section Irred
variable [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
variable [κ.IsIrreducible Measure.count]

/-- Regenerative representation for an invariant probability measure `π` of a
`Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]` space. -/
theorem regenerative_representation_apply {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (z : S) (B : Set S) :
    π B = (∫⁻ ω, ∑' j : ℕ, {ω | (j : WithTop ℕ) < returnTime z ω}.indicator
        (fun ω ↦ B.indicator (1 : S → ℝ≥0∞) (ω j)) ω ∂markovChainLaw (Measure.dirac z) κ) /
      κ.meanReturnTime z := by
  have _ : Countable S := countable_of_isIrreducible_count (κ := κ)
  rw [hπ.eq_excursionProbMeasure z, excursionProbMeasure_apply,
    excursionMeasure_apply_eq_lintegral κ z B.to_countable.measurableSet, div_eq_mul_inv, mul_comm]
  simp_rw [returnTime_def]

/-- Taboo-series representation for `π {x}` when `x ≠ z`, for an invariant probability measure `π`
of a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]` space. -/
theorem eq21_stationary_ne {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    {z x : S} (hx : x ≠ z) : π {x} =
      tabooVisitENNReal κ z ⟨x, hx⟩ / (1 + ∑' y : ComplSingleton z, tabooVisitENNReal κ z y) := by
  have _ : Countable S := countable_of_isIrreducible_count (κ := κ)
  rw [hπ.eq_excursionProbMeasure z, excursionProbMeasure_apply,
    excursionMeasure_apply_singleton_eq_tabooVisitENNReal κ z hx,
    meanReturnTime_eq_tabooCycleSum, div_eq_mul_inv, mul_comm]

/-- Taboo-series representation for `π {z}` at the regeneration state `z`, for an invariant
probability measure `π` of a `Measure.count`-irreducible Markov kernel `κ` on a
`[MeasurableSingletonClass S]` space. -/
theorem eq22_stationary_self {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    (z : S) : π {z} = (1 + ∑' y : ComplSingleton z, tabooVisitENNReal κ z y)⁻¹ := by
  have _ : Countable S := countable_of_isIrreducible_count (κ := κ)
  rw [hπ.eq_excursionProbMeasure z, excursionProbMeasure_singleton_self,
    meanReturnTime_eq_tabooCycleSum]

/-- Taboo-series representation for the stationary expectation `∫⁻ x, r x ∂π` of an invariant
probability measure `π` of a `Measure.count`-irreducible Markov kernel `κ` on a
`[MeasurableSingletonClass S]` space. -/
theorem stationary_expectation_eq_tabooCycleSum {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (z : S) (r : S → ℝ≥0∞) : ∫⁻ x, r x ∂π =
      tabooCycleSumENNReal κ z r / (1 + ∑' y : ComplSingleton z, tabooVisitENNReal κ z y) := by
  have _ : Countable S := countable_of_isIrreducible_count (κ := κ)
  rw [hπ.eq_excursionProbMeasure z, excursionProbMeasure_def, lintegral_smul_measure,
    lintegral_excursionMeasure κ z (measurable_of_countable r)]
  simp_rw [← returnTime_def]
  rw [lintegral_cycle_sum_eq_tabooCycleSumENNReal, meanReturnTime_eq_tabooCycleSum,
    smul_eq_mul, div_eq_mul_inv, mul_comm]

end Irred
end TabooAndRegenerative

end Papers.arxiv_2505_03157
