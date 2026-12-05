module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artavazd Maranjyan, Peter Richtárik,
   "Ringleader ASGD: The First Asynchronous SGD with Optimal Time Complexity under Data
   Heterogeneity", arXiv:2509.22860, https://arxiv.org/abs/2509.22860. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_22860.WorkerClocks
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Universal Computation Model, Role-Switching Pattern, and Recursive Threshold Times

Formalizes the universal time-varying compute-power model, its reduction to fixed computation
times, the two-worker adversarial role-switching pattern, and the recursive harmonic-mean
threshold sequence `T^k` under standard Lean axioms.

## Main declarations

- **Universal model & fixed-time reduction**: `IsComputePower`, `cumWork`, `completedGrads`,
  `universalCompTime`, `isWorkerClock_universalCompTime`, `constPower`,
  `isComputePower_constPower`, `completedGrads_constPower`, `universalCompTime_constPower`.
- **Role-switching pattern**: `roleSwitchPower`, `isComputePower_roleSwitchPower`,
  `harmonicMean_roleSwitchPower_unit`, `harmonicMean_roleSwitchPower_unit_bounds`,
  `harmonicMean_roleSwitchPower_period`.
- **Recursive threshold sequence**: `universalTimeSeq`, `universalTimeSeq_le_succ`,
  `monotone_universalTimeSeq`, `max_le_harmonicMean_universalTimeSeq`,
  `universalTimeSeq_le_of_mem`, `one_le_completedGrads_universalTimeSeq`.

## Source correspondence

- `paper.tex` (`arXiv:2509.22860`), Appendix B.1–B.3.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_22860

open Filter MeasureTheory Metric Set Topology

/-! ### Universal Computation Model -/

section UniversalComputation

/-- A family `p : Fin n → ℝ → ℝ` of worker compute-power functions is valid if each worker has
nonnegative locally integrable compute power on `[0, T]` with unbounded cumulative work. -/
def IsComputePower {n : ℕ} (p : Fin n → ℝ → ℝ) : Prop :=
  (∀ i t, 0 ≤ t → 0 ≤ p i t) ∧
    (∀ i T, 0 ≤ T → IntegrableOn (p i) (Set.Icc 0 T) volume) ∧
    ∀ (i : Fin n) (M : ℝ), ∃ T ≥ 0, M ≤ ∫ t in (0 : ℝ)..T, p i t

@[simp, grind =]
theorem isComputePower_iff {n : ℕ} {p : Fin n → ℝ → ℝ} :
    IsComputePower p ↔
      (∀ i t, 0 ≤ t → 0 ≤ p i t) ∧
        (∀ i T, 0 ≤ T → IntegrableOn (p i) (Set.Icc 0 T) volume) ∧
        ∀ (i : Fin n) (M : ℝ), ∃ T ≥ 0, M ≤ ∫ t in (0 : ℝ)..T, p i t := by rfl

/-- Cumulative computational work `∫_0^T p_i(t) dt` performed by worker `i` up to time `T`. -/
def cumWork {n : ℕ} (p : Fin n → ℝ → ℝ) (i : Fin n) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, p i t

theorem cumWork_def {n : ℕ} (p : Fin n → ℝ → ℝ) :
    cumWork p = fun i T ↦ ∫ t in (0 : ℝ)..T, p i t := by rfl

@[simp]
theorem cumWork_apply {n : ℕ} (p : Fin n → ℝ → ℝ) (i : Fin n) (T : ℝ) :
    cumWork p i T = ∫ t in (0 : ℝ)..T, p i t := by rfl

/-- Number `⌊∫_{T₁}^{T₂} p_i(t) dt⌋` of stochastic gradients completed by worker `i` over
`[T₁, T₂]`. -/
def completedGrads {n : ℕ} (p : Fin n → ℝ → ℝ) (i : Fin n) (T₁ T₂ : ℝ) : ℕ :=
  ⌊∫ t in T₁..T₂, p i t⌋₊

theorem completedGrads_def {n : ℕ} (p : Fin n → ℝ → ℝ) :
    completedGrads p = fun i T₁ T₂ ↦ ⌊∫ t in T₁..T₂, p i t⌋₊ := by rfl

@[simp]
theorem completedGrads_apply {n : ℕ} (p : Fin n → ℝ → ℝ) (i : Fin n) (T₁ T₂ : ℝ) :
    completedGrads p i T₁ T₂ = ⌊∫ t in T₁..T₂, p i t⌋₊ := by rfl

private theorem intervalIntegrable_of_computePower {n : ℕ} {p : Fin n → ℝ → ℝ}
    (hp : IsComputePower p) (i : Fin n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (p i) volume a b :=
  ((hp.2.1 i (max a b) (le_max_of_le_left ha)).mono_set
    (Set.Icc_subset_Icc (le_min ha hb) le_rfl)).intervalIntegrable

theorem cumWork_zero {n : ℕ} (p : Fin n → ℝ → ℝ) (i : Fin n) : cumWork p i 0 = 0 := by
  simp [intervalIntegral.integral_same]

theorem integral_eq_cumWork_sub {n : ℕ} {p : Fin n → ℝ → ℝ} (hp : IsComputePower p)
    (i : Fin n) {T₁ T₂ : ℝ} (h₁ : 0 ≤ T₁) (h₂ : 0 ≤ T₂) :
    ∫ t in T₁..T₂, p i t = cumWork p i T₂ - cumWork p i T₁ := by
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_computePower hp i le_rfl h₁)
    (intervalIntegrable_of_computePower hp i h₁ h₂)
  simp only [cumWork_apply]; linarith

theorem monotoneOn_cumWork {n : ℕ} {p : Fin n → ℝ → ℝ} (hp : IsComputePower p) (i : Fin n) :
    MonotoneOn (cumWork p i) (Set.Ici 0) := by
  intro T₁ h₁ T₂ h₂ hle
  have hsub := integral_eq_cumWork_sub hp i h₁ h₂
  have hnn : 0 ≤ ∫ t in T₁..T₂, p i t :=
    intervalIntegral.integral_nonneg hle fun t ht ↦ hp.1 i t (h₁.trans ht.1)
  linarith

theorem cumWork_nonneg {n : ℕ} {p : Fin n → ℝ → ℝ} (hp : IsComputePower p) (i : Fin n)
    {T : ℝ} (hT : 0 ≤ T) : 0 ≤ cumWork p i T := by
  simpa [cumWork_zero] using monotoneOn_cumWork hp i le_rfl hT hT

theorem continuousOn_cumWork {n : ℕ} {p : Fin n → ℝ → ℝ} (hp : IsComputePower p) (i : Fin n) :
    ContinuousOn (cumWork p i) (Set.Ici 0) := by
  intro x hx
  have hx0 : 0 ≤ x := hx
  have hx1 : 0 ≤ x + 1 := by linarith
  have hint : IntegrableOn (p i) (Set.uIcc 0 (x + 1)) volume := by
    rw [Set.uIcc_of_le hx1]; exact hp.2.1 i (x + 1) hx1
  have hcont : ContinuousOn (cumWork p i) (Set.Icc 0 (x + 1)) := by
    simpa [cumWork_def, Set.uIcc_of_le hx1] using
      intervalIntegral.continuousOn_primitive_interval hint
  refine (hcont x ⟨hx0, by linarith⟩).mono_of_mem_nhdsWithin ?_
  exact Filter.mem_of_superset
    (inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds (lt_add_one x))) fun _ hy ↦ ⟨hy.1, hy.2.le⟩

theorem completedGrads_eq_floor_sub {n : ℕ} {p : Fin n → ℝ → ℝ} (hp : IsComputePower p)
    (i : Fin n) {T₁ T₂ : ℝ} (h₁ : 0 ≤ T₁) (h₁₂ : T₁ ≤ T₂) :
    completedGrads p i T₁ T₂ = ⌊cumWork p i T₂ - cumWork p i T₁⌋₊ := by
  rw [completedGrads_apply, integral_eq_cumWork_sub hp i h₁ (h₁.trans h₁₂)]

theorem completedGrads_add_floor_le {n : ℕ} {p : Fin n → ℝ → ℝ} (hp : IsComputePower p)
    (i : Fin n) {T₁ T₂ : ℝ} (h₁ : 0 ≤ T₁) (h₁₂ : T₁ ≤ T₂) :
    completedGrads p i T₁ T₂ + ⌊cumWork p i T₁⌋₊ ≤ ⌊cumWork p i T₂⌋₊ := by
  rw [completedGrads_eq_floor_sub hp i h₁ h₁₂]
  have hnn : 0 ≤ cumWork p i T₂ - cumWork p i T₁ :=
    sub_nonneg.2 (monotoneOn_cumWork hp i h₁ (h₁.trans h₁₂) h₁₂)
  refine Nat.le_floor ?_; push_cast
  linarith [Nat.floor_le hnn, Nat.floor_le (cumWork_nonneg hp i h₁)]

/-- Completion timestamp of worker `i`'s `(m + 1)`-st gradient under compute power `p`, defined as
the earliest nonnegative time at which cumulative work reaches `m + 1`. -/
def universalCompTime {n : ℕ} (p : Fin n → ℝ → ℝ) (i : Fin n) (m : ℕ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ (m : ℝ) + 1 ≤ cumWork p i t}

theorem universalCompTime_def {n : ℕ} (p : Fin n → ℝ → ℝ) :
    universalCompTime p =
      fun (i : Fin n) (m : ℕ) ↦ sInf {t : ℝ | 0 ≤ t ∧ (m : ℝ) + 1 ≤ cumWork p i t} := by rfl

@[simp]
theorem universalCompTime_apply {n : ℕ} (p : Fin n → ℝ → ℝ) (i : Fin n) (m : ℕ) :
    universalCompTime p i m = sInf {t : ℝ | 0 ≤ t ∧ (m : ℝ) + 1 ≤ cumWork p i t} := by rfl

private theorem universalCompTime_mem {n : ℕ} {p : Fin n → ℝ → ℝ} (hp : IsComputePower p)
    (i : Fin n) (m : ℕ) :
    0 ≤ universalCompTime p i m ∧ (m : ℝ) + 1 ≤ cumWork p i (universalCompTime p i m) := by
  obtain ⟨T, hT0, hTM⟩ := hp.2.2 i ((m : ℝ) + 1)
  have hclosed : IsClosed (Set.Ici (0 : ℝ) ∩ cumWork p i ⁻¹' Set.Ici ((m : ℝ) + 1)) :=
    (continuousOn_cumWork hp i).preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
  exact hclosed.csInf_mem ⟨T, hT0, hTM⟩ ⟨0, fun _ ht ↦ ht.1⟩

theorem universalCompTime_nonneg {n : ℕ} {p : Fin n → ℝ → ℝ} (hp : IsComputePower p)
    (i : Fin n) (m : ℕ) : 0 ≤ universalCompTime p i m := (universalCompTime_mem hp i m).1

theorem universalCompTime_pos {n : ℕ} {p : Fin n → ℝ → ℝ} (hp : IsComputePower p)
    (i : Fin n) (m : ℕ) : 0 < universalCompTime p i m := by
  obtain ⟨h0, hge⟩ := universalCompTime_mem hp i m
  refine lt_of_le_of_ne h0 fun heq ↦ ?_
  rw [← heq, cumWork_zero] at hge
  linarith [show (0 : ℝ) < (m : ℝ) + 1 by positivity]

theorem cumWork_universalCompTime {n : ℕ} {p : Fin n → ℝ → ℝ} (hp : IsComputePower p)
    (i : Fin n) (m : ℕ) : cumWork p i (universalCompTime p i m) = (m : ℝ) + 1 := by
  obtain ⟨h0, hge⟩ := universalCompTime_mem hp i m
  refine le_antisymm ?_ hge
  by_contra hlt; push Not at hlt
  have hcont : ContinuousOn (cumWork p i) (Set.Icc 0 (universalCompTime p i m)) :=
    (continuousOn_cumWork hp i).mono Set.Icc_subset_Ici_self
  have hmem : (m : ℝ) + 1 ∈ Set.Ioo (cumWork p i 0) (cumWork p i (universalCompTime p i m)) := by
    rw [cumWork_zero]; exact ⟨by positivity, hlt⟩
  obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Ioo h0 hcont hmem
  have hle : universalCompTime p i m ≤ c :=
    csInf_le ⟨0, fun _ ht ↦ ht.1⟩ ⟨hc_mem.1.le, hc_eq.ge⟩
  linarith [hc_mem.2]

theorem universalCompTime_le_iff {n : ℕ} {p : Fin n → ℝ → ℝ} (hp : IsComputePower p)
    (i : Fin n) (m : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    universalCompTime p i m ≤ T ↔ (m : ℝ) + 1 ≤ cumWork p i T := by
  refine ⟨fun hle ↦ ?_, fun hwork ↦ csInf_le ⟨0, fun _ ht ↦ ht.1⟩ ⟨hT, hwork⟩⟩
  rw [← cumWork_universalCompTime hp i m]
  exact monotoneOn_cumWork hp i (universalCompTime_nonneg hp i m) hT hle

theorem universalCompTime_le_iff_lt_floor {n : ℕ} {p : Fin n → ℝ → ℝ} (hp : IsComputePower p)
    (i : Fin n) (m : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    universalCompTime p i m ≤ T ↔ m < ⌊cumWork p i T⌋₊ := by
  rw [universalCompTime_le_iff hp i m hT, ← Nat.cast_add_one,
    ← Nat.le_floor_iff (cumWork_nonneg hp i hT), Nat.succ_le_iff]

theorem lt_universalCompTime_iff {n : ℕ} {p : Fin n → ℝ → ℝ} (hp : IsComputePower p)
    (i : Fin n) (m : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    T < universalCompTime p i m ↔ cumWork p i T < (m : ℝ) + 1 := by
  rw [← not_le, universalCompTime_le_iff hp i m hT, not_le]

theorem lt_universalCompTime_iff_floor_le {n : ℕ} {p : Fin n → ℝ → ℝ} (hp : IsComputePower p)
    (i : Fin n) (m : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    T < universalCompTime p i m ↔ ⌊cumWork p i T⌋₊ ≤ m := by
  rw [← not_le, universalCompTime_le_iff_lt_floor hp i m hT, not_lt]

theorem isWorkerClock_universalCompTime {n : ℕ} {p : Fin n → ℝ → ℝ} (hp : IsComputePower p) :
    IsWorkerClock (universalCompTime p) := by
  rw [isWorkerClock_iff]
  refine ⟨fun i ↦ universalCompTime_pos hp i 0, fun i m₁ m₂ hlt ↦ ?_, fun i T ↦ ?_⟩
  · rw [lt_universalCompTime_iff hp i m₂ (universalCompTime_nonneg hp i m₁),
      cumWork_universalCompTime hp i m₁]
    linarith [Nat.cast_lt (α := ℝ).2 hlt]
  · exact ⟨⌊cumWork p i (max 0 T)⌋₊, (le_max_right 0 T).trans_lt
      ((lt_universalCompTime_iff_floor_le hp i _ (le_max_left 0 T)).2 le_rfl)⟩

/-- Constant compute-power profile `p_i(t) = τ_i⁻¹` recovering the fixed computation model. -/
def constPower {n : ℕ} (τ : Fin n → ℝ) : Fin n → ℝ → ℝ := fun i _ ↦ (τ i)⁻¹

theorem constPower_def {n : ℕ} (τ : Fin n → ℝ) : constPower τ = fun i _ ↦ (τ i)⁻¹ := by rfl

@[simp]
theorem constPower_apply {n : ℕ} (τ : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    constPower τ i t = (τ i)⁻¹ := by rfl

theorem cumWork_constPower {n : ℕ} (τ : Fin n → ℝ) (i : Fin n) (T : ℝ) :
    cumWork (constPower τ) i T = T / τ i := by
  simp [cumWork_apply, constPower_apply, div_eq_mul_inv]

theorem isComputePower_constPower {n : ℕ} {τ : Fin n → ℝ} (hτ : ∀ i, 0 < τ i) :
    IsComputePower (constPower τ) := by
  rw [isComputePower_iff]
  refine ⟨fun i _ _ ↦ inv_nonneg.2 (hτ i).le,
    fun _ _ _ ↦ integrableOn_const (hs := measure_Icc_lt_top.ne), fun i M ↦
      ⟨max 0 (M * τ i), le_max_left _ _, ?_⟩⟩
  rw [← cumWork_apply, cumWork_constPower]
  exact (le_div_iff₀ (hτ i)).2 (le_max_right _ _)

theorem completedGrads_constPower {n : ℕ} (τ : Fin n → ℝ) (i : Fin n) (T₁ T₂ : ℝ) :
    completedGrads (constPower τ) i T₁ T₂ = ⌊(T₂ - T₁) / τ i⌋₊ := by
  simp [completedGrads_apply, constPower_apply, div_eq_mul_inv]

theorem universalCompTime_constPower {n : ℕ} {τ : Fin n → ℝ} (hτ : ∀ i, 0 < τ i)
    (i : Fin n) (m : ℕ) : universalCompTime (constPower τ) i m = ((m : ℝ) + 1) * τ i := by
  have hcw := cumWork_universalCompTime (isComputePower_constPower hτ) i m
  rw [cumWork_constPower] at hcw
  exact (div_eq_iff (hτ i).ne').1 hcw

end UniversalComputation

/-! ### Adversarial Two-Worker Role-Switching Pattern -/

section RoleSwitching

/-- Alternating two-worker compute-power profile that switches fast speed `s` and slow speed `1`
between worker `0` and worker `1` on each unit time interval `[k, k + 1)`. -/
def roleSwitchPower (s : ℕ) : Fin 2 → ℝ → ℝ :=
  fun i t ↦ if (⌊max (0 : ℝ) t⌋₊ % 2 = 0 ↔ i = 0) then (s : ℝ) else 1

theorem roleSwitchPower_def (s : ℕ) :
    roleSwitchPower s =
      fun i t ↦ if (⌊max (0 : ℝ) t⌋₊ % 2 = 0 ↔ i = 0) then (s : ℝ) else 1 := by rfl

theorem roleSwitchPower_apply (s : ℕ) (i : Fin 2) (t : ℝ) :
    roleSwitchPower s i t = if (⌊max (0 : ℝ) t⌋₊ % 2 = 0 ↔ i = 0) then (s : ℝ) else 1 := by rfl

private def roleSwitchVal (s : ℕ) (i : Fin 2) (k : ℕ) : ℝ :=
  if (k % 2 = 0 ↔ i = 0) then (s : ℝ) else 1

private theorem roleSwitchPower_eq_val_of_mem_Ico (s : ℕ) (i : Fin 2) (k : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1)) : roleSwitchPower s i t = roleSwitchVal s i k := by
  have ht0 : 0 ≤ t := (Nat.cast_nonneg k).trans ht.1
  have hfl : ⌊max (0 : ℝ) t⌋₊ = k := by
    rw [max_eq_right ht0]; exact (Nat.floor_eq_iff ht0).2 ⟨ht.1, ht.2⟩
  simp only [roleSwitchPower_apply, roleSwitchVal, hfl]

private theorem integrableOn_roleSwitchPower_unit (s : ℕ) (i : Fin 2) (k : ℕ) :
    IntegrableOn (roleSwitchPower s i) (Set.Icc (k : ℝ) ((k : ℝ) + 1)) volume :=
  ((integrableOn_const (hs := measure_Ioo_lt_top.ne)).congr_fun
    (fun _ ht ↦ (roleSwitchPower_eq_val_of_mem_Ico s i k ⟨ht.1.le, ht.2⟩).symm)
    measurableSet_Ioo).congr_set_ae Ioo_ae_eq_Icc.symm

private theorem integrableOn_roleSwitchPower_Icc_nat (s : ℕ) (i : Fin 2) (N : ℕ) :
    IntegrableOn (roleSwitchPower s i) (Set.Icc 0 (N : ℝ)) volume := by
  induction N with
  | zero =>
      exact (integrableOn_roleSwitchPower_unit s i 0).mono_set
        (Set.Icc_subset_Icc (by norm_num) (by norm_num))
  | succ N ih =>
      have hunion : Set.Icc (0 : ℝ) ((N + 1 : ℕ) : ℝ) =
          Set.Icc 0 (N : ℝ) ∪ Set.Icc (N : ℝ) ((N : ℝ) + 1) := by
        push_cast; exact (Set.Icc_union_Icc_eq_Icc (Nat.cast_nonneg N) (by linarith)).symm
      rw [hunion]; exact ih.union (integrableOn_roleSwitchPower_unit s i N)

private theorem integral_roleSwitchPower_unit (s : ℕ) (i : Fin 2) (k : ℕ) :
    ∫ t in (k : ℝ)..((k : ℝ) + 1), roleSwitchPower s i t = roleSwitchVal s i k := by
  have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (k : ℝ) ((k : ℝ) + 1) →
      roleSwitchPower s i t = roleSwitchVal s i k := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton ((k : ℝ) + 1))] with t htne ht
    rw [Set.uIoc_of_le (by linarith)] at ht
    exact roleSwitchPower_eq_val_of_mem_Ico s i k ⟨ht.1.le, lt_of_le_of_ne ht.2 htne⟩
  rw [intervalIntegral.integral_congr_ae hae]; simp

theorem isComputePower_roleSwitchPower {s : ℕ} (hs : 1 ≤ s) :
    IsComputePower (roleSwitchPower s) := by
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hone_le : ∀ (i : Fin 2) (t : ℝ), 1 ≤ roleSwitchPower s i t := fun i t ↦ by
    rw [roleSwitchPower_apply]; split_ifs <;> linarith
  have hint : ∀ (i : Fin 2) (T : ℝ), 0 ≤ T →
      IntegrableOn (roleSwitchPower s i) (Set.Icc 0 T) volume := fun i T _ ↦
    (integrableOn_roleSwitchPower_Icc_nat s i (⌊T⌋₊ + 1)).mono_set
      (Set.Icc_subset_Icc le_rfl (by push_cast; exact (Nat.lt_floor_add_one T).le))
  rw [isComputePower_iff]
  refine ⟨fun i t _ ↦ zero_le_one.trans (hone_le i t), hint, fun i M ↦ ?_⟩
  have h0T : 0 ≤ max 0 M := le_max_left 0 M
  have hmono : ∫ _ in (0 : ℝ)..max 0 M, (1 : ℝ) ≤
      ∫ t in (0 : ℝ)..max 0 M, roleSwitchPower s i t :=
    intervalIntegral.integral_mono_on h0T intervalIntegrable_const
      (((hint i (max 0 M) h0T).mono_set (by rw [Set.uIcc_of_le h0T])).intervalIntegrable)
      fun t _ ↦ hone_le i t
  have hone : (∫ _ in (0 : ℝ)..max 0 M, (1 : ℝ)) = max 0 M := by simp
  rw [hone] at hmono
  exact ⟨max 0 M, h0T, (le_max_right 0 M).trans hmono⟩

theorem completedGrads_roleSwitchPower_even (s : ℕ) {k : ℕ} (hk : Even k) :
    completedGrads (roleSwitchPower s) 0 k ((k : ℝ) + 1) = s ∧
      completedGrads (roleSwitchPower s) 1 k ((k : ℝ) + 1) = 1 := by
  have hmod : k % 2 = 0 := Nat.even_iff.1 hk
  constructor <;> rw [completedGrads_apply, integral_roleSwitchPower_unit] <;>
    simp [roleSwitchVal, hmod]

theorem completedGrads_roleSwitchPower_odd (s : ℕ) {k : ℕ} (hk : Odd k) :
    completedGrads (roleSwitchPower s) 0 k ((k : ℝ) + 1) = 1 ∧
      completedGrads (roleSwitchPower s) 1 k ((k : ℝ) + 1) = s := by
  have hmod : k % 2 ≠ 0 := by rw [Nat.odd_iff.1 hk]; decide
  constructor <;> rw [completedGrads_apply, integral_roleSwitchPower_unit] <;>
    simp [roleSwitchVal, hmod]

theorem completedGrads_roleSwitchPower_pair (s k : ℕ) :
    ({completedGrads (roleSwitchPower s) 0 k ((k : ℝ) + 1),
      completedGrads (roleSwitchPower s) 1 k ((k : ℝ) + 1)} : Set ℕ) = {s, 1} := by
  rcases Nat.even_or_odd k with hk | hk
  · obtain ⟨h0, h1⟩ := completedGrads_roleSwitchPower_even s hk; rw [h0, h1]
  · obtain ⟨h0, h1⟩ := completedGrads_roleSwitchPower_odd s hk; rw [h0, h1, Set.pair_comm]

theorem harmonicMean_roleSwitchPower_unit {s : ℕ} (hs : 1 ≤ s) (k : ℕ) :
    harmonicMean (fun i ↦ completedGrads (roleSwitchPower s) i k ((k : ℝ) + 1)) =
      2 * (s : ℝ) / ((s : ℝ) + 1) := by
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
  have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by linarith
  rcases Nat.even_or_odd k with hk | hk
  · obtain ⟨h0, h1⟩ := completedGrads_roleSwitchPower_even s hk
    have hpos : ∀ i, 0 < completedGrads (roleSwitchPower s) i k ((k : ℝ) + 1) :=
      Fin.forall_fin_two.2 ⟨h0.symm ▸ hs, h1.symm ▸ Nat.zero_lt_one⟩
    rw [harmonicMean_of_pos (by decide : 0 < 2) hpos, Fin.sum_univ_two, h0, h1]
    push_cast; field_simp [hs_pos.ne', hs1_pos.ne']; ring
  · obtain ⟨h0, h1⟩ := completedGrads_roleSwitchPower_odd s hk
    have hpos : ∀ i, 0 < completedGrads (roleSwitchPower s) i k ((k : ℝ) + 1) :=
      Fin.forall_fin_two.2 ⟨h0.symm ▸ Nat.zero_lt_one, h1.symm ▸ hs⟩
    rw [harmonicMean_of_pos (by decide : 0 < 2) hpos, Fin.sum_univ_two, h0, h1]
    push_cast; field_simp [hs_pos.ne', hs1_pos.ne']

theorem harmonicMean_roleSwitchPower_unit_bounds {s : ℕ} (hs : 1 ≤ s) (k : ℕ) :
    1 ≤ harmonicMean (fun i ↦ completedGrads (roleSwitchPower s) i k ((k : ℝ) + 1)) ∧
      harmonicMean (fun i ↦ completedGrads (roleSwitchPower s) i k ((k : ℝ) + 1)) ≤ 2 := by
  rw [harmonicMean_roleSwitchPower_unit hs k]
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hden : (0 : ℝ) < (s : ℝ) + 1 := by linarith
  exact ⟨(one_le_div hden).2 (by linarith), (div_le_iff₀ hden).2 (by linarith)⟩

theorem completedGrads_roleSwitchPower_period (s k : ℕ) (i : Fin 2) :
    completedGrads (roleSwitchPower s) i (2 * (k : ℝ)) (2 * (k : ℝ) + 2) = s + 1 := by
  have hint (m : ℕ) : IntervalIntegrable (roleSwitchPower s i) volume (m : ℝ) ((m : ℝ) + 1) :=
    ((integrableOn_roleSwitchPower_unit s i m).mono_set
      (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
  have h1 : 2 * (k : ℝ) = ((2 * k : ℕ) : ℝ) := by push_cast; ring
  have h3 : ((2 * k : ℕ) : ℝ) + 2 = ((2 * k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  have h1' : ((2 * k : ℕ) : ℝ) + 1 = ((2 * k + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [completedGrads_apply, h1, h3,
    ← intervalIntegral.integral_add_adjacent_intervals (h1' ▸ hint (2 * k)) (hint (2 * k + 1)),
    ← h1', integral_roleSwitchPower_unit, h1', integral_roleSwitchPower_unit]
  have hev : (2 * k) % 2 = 0 := by omega
  have hsum : roleSwitchVal s i (2 * k) + roleSwitchVal s i (2 * k + 1) = ((s + 1 : ℕ) : ℝ) := by
    fin_cases i <;> simp [roleSwitchVal, hev, add_comm]
  rw [hsum, Nat.floor_natCast]

theorem harmonicMean_roleSwitchPower_period (s k : ℕ) :
    harmonicMean (fun i ↦ completedGrads (roleSwitchPower s) i (2 * (k : ℝ)) (2 * (k : ℝ) + 2)) =
      (s : ℝ) + 1 := by
  have hpos : ∀ i : Fin 2,
      0 < completedGrads (roleSwitchPower s) i (2 * (k : ℝ)) (2 * (k : ℝ) + 2) := fun i ↦ by
    rw [completedGrads_roleSwitchPower_period]; exact Nat.succ_pos s
  rw [harmonicMean_of_pos (by decide : 0 < 2) hpos, Fin.sum_univ_two]
  simp only [completedGrads_roleSwitchPower_period]
  have hs1 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  push_cast; field_simp [hs1.ne']; ring

end RoleSwitching

/-! ### Recursive Harmonic-Mean Threshold Sequence -/

section UniversalTimeSequence

/-- Recursively defined time sequence `T^k` attaining the harmonic-mean batch threshold
`max 1 sMin` over each interval `[T^{k-1}, T^k]`, starting at `T^0 = 0`. -/
def universalTimeSeq {n : ℕ} (p : Fin n → ℝ → ℝ) (sMin : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
      sInf {T : ℝ | 0 ≤ T ∧
        max 1 sMin ≤ harmonicMean (fun i ↦ completedGrads p i (universalTimeSeq p sMin k) T)}

@[simp]
theorem universalTimeSeq_zero {n : ℕ} (p : Fin n → ℝ → ℝ) (sMin : ℝ) :
    universalTimeSeq p sMin 0 = 0 := by rfl

theorem universalTimeSeq_succ {n : ℕ} (p : Fin n → ℝ → ℝ) (sMin : ℝ) (k : ℕ) :
    universalTimeSeq p sMin (k + 1) =
      sInf {T : ℝ | 0 ≤ T ∧ max 1 sMin ≤
        harmonicMean (fun i ↦ completedGrads p i (universalTimeSeq p sMin k) T)} := by rfl

theorem universalTimeSeq_nonneg {n : ℕ} (p : Fin n → ℝ → ℝ) (sMin : ℝ) (k : ℕ) :
    0 ≤ universalTimeSeq p sMin k := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact Real.sInf_nonneg fun _ hT ↦ hT.1

theorem universalTimeSeq_le_of_mem {n : ℕ} {p : Fin n → ℝ → ℝ} {sMin T : ℝ} {k : ℕ}
    (hT : 0 ≤ T)
    (hm : max 1 sMin ≤
      harmonicMean (fun i ↦ completedGrads p i (universalTimeSeq p sMin k) T)) :
    universalTimeSeq p sMin (k + 1) ≤ T := by
  rw [universalTimeSeq_succ]
  exact csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨hT, hm⟩

private theorem stepSet_gt_base {n : ℕ} (hn : 0 < n) {p : Fin n → ℝ → ℝ}
    (hp : IsComputePower p) {sMin T₀ T : ℝ} (hT₀ : 0 ≤ T₀) (hT : 0 ≤ T)
    (hm : max 1 sMin ≤ harmonicMean (fun i ↦ completedGrads p i T₀ T)) : T₀ < T := by
  have hpos : 0 < completedGrads p ⟨0, hn⟩ T₀ T :=
    (one_le_harmonicMean_iff hn).1 ((le_max_left 1 sMin).trans hm) ⟨0, hn⟩
  by_contra hle; push Not at hle
  have hint_le : ∫ t in T₀..T, p ⟨0, hn⟩ t ≤ 0 := by
    rw [integral_eq_cumWork_sub hp ⟨0, hn⟩ hT₀ hT]
    linarith [monotoneOn_cumWork hp ⟨0, hn⟩ hT hT₀ hle]
  have hzero : completedGrads p ⟨0, hn⟩ T₀ T = 0 := by
    rw [completedGrads_apply]; exact Nat.floor_eq_zero.2 (lt_of_le_of_lt hint_le zero_lt_one)
  omega

private theorem stepSet_nonempty {n : ℕ} (hn : 0 < n) {p : Fin n → ℝ → ℝ}
    (hp : IsComputePower p) (sMin : ℝ) {T₀ : ℝ} (hT₀ : 0 ≤ T₀) :
    {T : ℝ | 0 ≤ T ∧ max 1 sMin ≤ harmonicMean (fun i ↦ completedGrads p i T₀ T)}.Nonempty := by
  let M : ℕ := max 1 ⌈max 1 sMin⌉₊
  have hM_pos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hM_ge : max 1 sMin ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈max 1 sMin⌉₊)
  choose Ts hTs0 hTs using fun i ↦ hp.2.2 i (cumWork p i T₀ + (M : ℝ))
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let T : ℝ := max T₀ (Finset.univ.sup' hne Ts)
  have hT₀_le : T₀ ≤ T := le_max_left _ _
  have hT_nn : 0 ≤ T := hT₀.trans hT₀_le
  refine ⟨T, hT_nn, ?_⟩
  have hM_le : ∀ i : Fin n, M ≤ completedGrads p i T₀ T := fun i ↦ by
    rw [completedGrads_eq_floor_sub hp i hT₀ hT₀_le]
    have hle_T := (Finset.le_sup' (f := Ts) (Finset.mem_univ i)).trans (le_max_right T₀ _)
    have hTsi : cumWork p i T₀ + (M : ℝ) ≤ cumWork p i (Ts i) := hTs i
    exact Nat.le_floor (by linarith [hTsi, monotoneOn_cumWork hp i (hTs0 i) hT_nn hle_T])
  have hhm : harmonicMean (fun _ : Fin n ↦ M) = (M : ℝ) := by
    rw [harmonicMean_of_pos hn (fun _ ↦ hM_pos)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [Nat.cast_ne_zero.2 hn.ne', Nat.cast_ne_zero.2 hM_pos.ne']
  exact hM_ge.trans (hhm ▸ harmonicMean_mono hn hM_le)

private theorem stepSet_sInf_mem {n : ℕ} (hn : 0 < n) {p : Fin n → ℝ → ℝ}
    (hp : IsComputePower p) (sMin : ℝ) {T₀ : ℝ} (hT₀ : 0 ≤ T₀) :
    let S : Set ℝ :=
      {T : ℝ | 0 ≤ T ∧ max 1 sMin ≤ harmonicMean (fun i ↦ completedGrads p i T₀ T)}
    sInf S ∈ S := by
  intro S
  have hS_ne : S.Nonempty := stepSet_nonempty hn hp sMin hT₀
  set Tstar : ℝ := sInf S
  have hT₀_le : T₀ ≤ Tstar :=
    le_csInf hS_ne fun T hT ↦ (stepSet_gt_base hn hp hT₀ hT.1 hT.2).le
  have hTstar_nn : 0 ≤ Tstar := hT₀.trans hT₀_le
  have hδ_ex : ∀ i : Fin n, ∃ δ > 0, ∀ T ≥ 0, |T - Tstar| < δ →
      cumWork p i T - cumWork p i T₀ < ((completedGrads p i T₀ Tstar : ℕ) : ℝ) + 1 := fun i ↦ by
    let w : ℝ := cumWork p i Tstar - cumWork p i T₀
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.1
      (continuousOn_cumWork hp i Tstar hTstar_nn) (((⌊w⌋₊ : ℝ) + 1) - w)
      (sub_pos.2 (Nat.lt_floor_add_one w))
    refine ⟨δ, hδ_pos, fun T hT hdist ↦ ?_⟩
    have hcw := hδ hT (by simpa [Real.dist_eq] using hdist)
    rw [Real.dist_eq, abs_lt] at hcw
    rw [completedGrads_eq_floor_sub hp i hT₀ hT₀_le]
    dsimp only [w] at hcw; linarith [hcw.2]
  choose δs hδs_pos hδs using hδ_ex
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let δ : ℝ := Finset.univ.inf' hne δs
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).2 fun i _ ↦ hδs_pos i
  obtain ⟨T, hT_mem, hT_lt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right Tstar hδ_pos)
  have hTstar_le : Tstar ≤ T := csInf_le ⟨0, fun _ hx ↦ hx.1⟩ hT_mem
  have hT₀_le_T : T₀ ≤ T := hT₀_le.trans hTstar_le
  have hgrads_le : ∀ i : Fin n,
      completedGrads p i T₀ T ≤ completedGrads p i T₀ Tstar := fun i ↦ by
    have hδ_le : δ ≤ δs i := Finset.inf'_le δs (Finset.mem_univ i)
    have habs : |T - Tstar| < δs i := by rw [abs_of_nonneg (sub_nonneg.2 hTstar_le)]; linarith
    have hsub_nn : 0 ≤ cumWork p i T - cumWork p i T₀ :=
      sub_nonneg.2 (monotoneOn_cumWork hp i hT₀ hT_mem.1 hT₀_le_T)
    rw [completedGrads_eq_floor_sub hp i hT₀ hT₀_le_T]
    have hlt := hδs i T hT_mem.1 habs
    exact Nat.lt_succ_iff.1 ((Nat.floor_lt hsub_nn).2 (by exact_mod_cast hlt))
  exact ⟨hTstar_nn, hT_mem.2.trans (harmonicMean_mono hn hgrads_le)⟩

theorem max_le_harmonicMean_universalTimeSeq {n : ℕ} (hn : 0 < n) {p : Fin n → ℝ → ℝ}
    (hp : IsComputePower p) (sMin : ℝ) (k : ℕ) :
    max 1 sMin ≤ harmonicMean (fun i ↦
      completedGrads p i (universalTimeSeq p sMin k) (universalTimeSeq p sMin (k + 1))) := by
  rw [universalTimeSeq_succ]
  exact (stepSet_sInf_mem hn hp sMin (universalTimeSeq_nonneg p sMin k)).2

theorem isLeast_universalTimeSeq_succ {n : ℕ} (hn : 0 < n) {p : Fin n → ℝ → ℝ}
    (hp : IsComputePower p) (sMin : ℝ) (k : ℕ) :
    IsLeast {T : ℝ | 0 ≤ T ∧ max 1 sMin ≤
        harmonicMean (fun i ↦ completedGrads p i (universalTimeSeq p sMin k) T)}
      (universalTimeSeq p sMin (k + 1)) :=
  ⟨⟨universalTimeSeq_nonneg p sMin (k + 1), max_le_harmonicMean_universalTimeSeq hn hp sMin k⟩,
    fun _ hT ↦ universalTimeSeq_le_of_mem hT.1 hT.2⟩

theorem universalTimeSeq_lt_succ {n : ℕ} (hn : 0 < n) {p : Fin n → ℝ → ℝ}
    (hp : IsComputePower p) (sMin : ℝ) (k : ℕ) :
    universalTimeSeq p sMin k < universalTimeSeq p sMin (k + 1) :=
  stepSet_gt_base hn hp (universalTimeSeq_nonneg p sMin k)
    (universalTimeSeq_nonneg p sMin (k + 1)) (max_le_harmonicMean_universalTimeSeq hn hp sMin k)

theorem universalTimeSeq_le_succ {n : ℕ} (hn : 0 < n) {p : Fin n → ℝ → ℝ}
    (hp : IsComputePower p) (sMin : ℝ) (k : ℕ) :
    universalTimeSeq p sMin k ≤ universalTimeSeq p sMin (k + 1) :=
  (universalTimeSeq_lt_succ hn hp sMin k).le

theorem strictMono_universalTimeSeq {n : ℕ} (hn : 0 < n) {p : Fin n → ℝ → ℝ}
    (hp : IsComputePower p) (sMin : ℝ) : StrictMono (universalTimeSeq p sMin) :=
  strictMono_nat_of_lt_succ (universalTimeSeq_lt_succ hn hp sMin)

theorem monotone_universalTimeSeq {n : ℕ} (hn : 0 < n) {p : Fin n → ℝ → ℝ}
    (hp : IsComputePower p) (sMin : ℝ) : Monotone (universalTimeSeq p sMin) :=
  (strictMono_universalTimeSeq hn hp sMin).monotone

theorem one_le_completedGrads_universalTimeSeq {n : ℕ} (hn : 0 < n) {p : Fin n → ℝ → ℝ}
    (hp : IsComputePower p) (sMin : ℝ) (k : ℕ) (i : Fin n) :
    1 ≤ completedGrads p i (universalTimeSeq p sMin k) (universalTimeSeq p sMin (k + 1)) :=
  (one_le_harmonicMean_iff hn).1
    ((le_max_left 1 sMin).trans (max_le_harmonicMean_universalTimeSeq hn hp sMin k)) i

end UniversalTimeSequence

end Papers.arxiv_2509_22860

end
