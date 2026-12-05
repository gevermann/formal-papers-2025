module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chifeng Shen, Yuejiao Fu, Xiaoping Shi,
   Michael Chen, "Product Depth for Temporal Point Processes Observed Only Up to the First k
   Events", arXiv:2511.19375 (v1), https://arxiv.org/abs/2511.19375. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Normed.Group.Basic

/-!
# Product Depth Definitions and Point-Process Carriers (`arXiv:2511.19375v1`)

Core definitions and API for temporal point processes observed up to their first $k$ events,
using `EuclideanSpace ℝ (Fin k)` and `MeasureTheory.Measure` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_19375.orderedEventSet`, `Papers.arxiv_2511_19375.boundaryEventSet`:
  ordered event-time cone $\mathbb{S}_k$ and its boundary $\mathbb{B}_k$.
- `Papers.arxiv_2511_19375.lastEvent`, `Papers.arxiv_2511_19375.interEventTime`:
  final event time $s_k$ and inter-event increments $s_i - s_{i-1}$.
- `Papers.arxiv_2511_19375.genProductDepth`, `Papers.arxiv_2511_19375.mahalanobisDepth1D`,
  `Papers.arxiv_2511_19375.normalizedDepth1D`: general product-depth framework and normalized 1D
  Mahalanobis depth.
- `Papers.arxiv_2511_19375.condDepth`, `Papers.arxiv_2511_19375.productDepth`,
  `Papers.arxiv_2511_19375.centralPoint`: adopted conditional depth $D_c$, product depth $D$,
  and central event-time vector $\Theta_k$.
- `Papers.arxiv_2511_19375.sampleCondDepth`, `Papers.arxiv_2511_19375.sampleProductDepth`,
  `Papers.arxiv_2511_19375.hppCondDepth`: empirical sample depth and HPP specialization.
- `Papers.arxiv_2511_19375.IsPointProcessDist`: regularity and non-degeneracy assumptions on
  distributions over $\mathbb{S}_k$.

## Source correspondence

- `main.tex` (Section 2.1, L95): `orderedEventSet`,
  `boundaryEventSet`, `interEventTime`, `lastEvent`.
- `\label{eq1}` (L100–125): `genProductDepth`, `mahalanobisDepth1D`, `normalizedDepth1D`,
  `condDepth`, `productDepth`.
- `\label{def2}`, `\label{eq3}` (L129–137): `sampleDurationMean`,
  `sampleRelIntervalMean`, `sampleMahalanobis1D`, `sampleCondDepth`, `sampleProductDepth`.
- `\label{eq4}` (L143–148): `hppCondDepth`.
- Section 2.2 (L160): `centralPoint`.

## Formalization notes

See `Papers/arxiv_2511_19375/README.md` (`## Formalization Notes`) for the verified Property P1
corner discontinuity at `(s₀, ..., s₀)`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2511_19375

/-! ### Ordered event-time cones and inter-event coordinates -/

section EventSet

/-- Ordered point-process trajectories `(s₁, ..., s_k) ∈ ℝ^k` with `s₀ ≤ s₁ ≤ ... ≤ s_k`. -/
def orderedEventSet (k : ℕ) (s₀ : ℝ) : Set (EuclideanSpace ℝ (Fin k)) :=
  {s | (∀ i : Fin k, s₀ ≤ s i) ∧ Monotone s}

/-- Definitional expansion of `orderedEventSet`. -/
theorem orderedEventSet_def (k : ℕ) (s₀ : ℝ) :
    orderedEventSet k s₀ = {s : EuclideanSpace ℝ (Fin k) | (∀ i, s₀ ≤ s i) ∧ Monotone s} := by
  rfl

/-- Membership characterization for `orderedEventSet`. -/
@[simp]
theorem mem_orderedEventSet_iff {k : ℕ} {s₀ : ℝ} {s : EuclideanSpace ℝ (Fin k)} :
    s ∈ orderedEventSet k s₀ ↔ (∀ i : Fin k, s₀ ≤ s i) ∧ Monotone s := by
  rfl

/-- When `k ≥ 1`, `s ∈ orderedEventSet k s₀` iff `s₀ ≤ s 0` and `Monotone s`. -/
theorem mem_orderedEventSet_iff_zero_le {k : ℕ} [NeZero k] {s₀ : ℝ}
    {s : EuclideanSpace ℝ (Fin k)} :
    s ∈ orderedEventSet k s₀ ↔ s₀ ≤ s 0 ∧ Monotone s := by
  refine ⟨fun ⟨h, hm⟩ ↦ ⟨h 0, hm⟩, fun ⟨h0, hm⟩ ↦ ⟨fun i ↦ ?_, hm⟩⟩
  exact h0.trans (hm (Fin.zero_le i))

/-- The ordered event cone `orderedEventSet k s₀` is convex in `EuclideanSpace ℝ (Fin k)`. -/
theorem convex_orderedEventSet (k : ℕ) (s₀ : ℝ) : Convex ℝ (orderedEventSet k s₀) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_orderedEventSet_iff] at hx hy ⊢
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · change s₀ ≤ (a • x + b • y) i
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    calc s₀ = (a + b) * s₀ := by rw [hab, one_mul]
      _ = a * s₀ + b * s₀ := add_mul a b s₀
      _ ≤ a * x i + b * y i :=
          add_le_add (mul_le_mul_of_nonneg_left (hx.1 i) ha)
            (mul_le_mul_of_nonneg_left (hy.1 i) hb)
  · change (a • x + b • y) i ≤ (a • x + b • y) j
    rw [PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
      PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hx.2 hij) ha)
      (mul_le_mul_of_nonneg_left (hy.2 hij) hb)

/-- The ordered event cone `orderedEventSet k s₀` is closed. -/
theorem isClosed_orderedEventSet (k : ℕ) (s₀ : ℝ) : IsClosed (orderedEventSet k s₀) := by
  rw [orderedEventSet_def,
    show {s : EuclideanSpace ℝ (Fin k) | (∀ i, s₀ ≤ s i) ∧ Monotone s} =
      (⋂ i : Fin k, {s : EuclideanSpace ℝ (Fin k) | s₀ ≤ s i}) ∩
      (⋂ i : Fin k, ⋂ j : Fin k, ⋂ (_ : i ≤ j),
        {s : EuclideanSpace ℝ (Fin k) | s i ≤ s j}) by
      ext s; simp [Monotone]]
  refine IsClosed.inter (isClosed_iInter fun i ↦ isClosed_le continuous_const
      (PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) i)) ?_
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) i)
    (PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) j)

/-- The ordered event cone `orderedEventSet k s₀` is measurable. -/
theorem measurableSet_orderedEventSet (k : ℕ) (s₀ : ℝ) :
    MeasurableSet (orderedEventSet k s₀) :=
  (isClosed_orderedEventSet k s₀).measurableSet

/-- Index of the final ($k$-th) event in `Fin k` when `k ≠ 0`. -/
def lastIdx {k : ℕ} [NeZero k] : Fin k :=
  ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩

/-- Definitional expansion of `lastIdx`. -/
theorem lastIdx_def {k : ℕ} [NeZero k] :
    (lastIdx : Fin k) = ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ := by
  rfl

/-- Every index `i : Fin k` is at most `lastIdx`. -/
theorem le_lastIdx {k : ℕ} [NeZero k] (i : Fin k) : i ≤ lastIdx := by
  change i.1 ≤ k - 1
  omega

/-- Final event time $s_k$ for `s : EuclideanSpace ℝ (Fin k)`. -/
def lastEvent {k : ℕ} [NeZero k] (s : EuclideanSpace ℝ (Fin k)) : ℝ :=
  s lastIdx

/-- Definitional expansion of `lastEvent`. -/
theorem lastEvent_def {k : ℕ} [NeZero k] :
    (lastEvent : EuclideanSpace ℝ (Fin k) → ℝ) = fun s ↦ s lastIdx := by
  rfl

/-- Pointwise evaluation of `lastEvent`. -/
@[simp]
theorem lastEvent_apply {k : ℕ} [NeZero k] (s : EuclideanSpace ℝ (Fin k)) :
    lastEvent s = s lastIdx := by
  rfl

/-- The coordinate projection `lastEvent` is continuous. -/
@[fun_prop]
theorem continuous_lastEvent {k : ℕ} [NeZero k] :
    Continuous (lastEvent : EuclideanSpace ℝ (Fin k) → ℝ) := by
  rw [lastEvent_def]
  exact PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) lastIdx

/-- The coordinate projection `lastEvent` is measurable. -/
@[fun_prop]
theorem measurable_lastEvent {k : ℕ} [NeZero k] :
    Measurable (lastEvent : EuclideanSpace ℝ (Fin k) → ℝ) :=
  continuous_lastEvent.measurable

/-- On `orderedEventSet k s₀`, every coordinate lies between `s₀` and `lastEvent s`. -/
theorem mem_Icc_lastEvent_of_mem_orderedEventSet {k : ℕ} [NeZero k] {s₀ : ℝ}
    {s : EuclideanSpace ℝ (Fin k)} (hs : s ∈ orderedEventSet k s₀) (i : Fin k) :
    s₀ ≤ s i ∧ s i ≤ lastEvent s :=
  ⟨hs.1 i, hs.2 (le_lastIdx i)⟩

/-- On `orderedEventSet k s₀`, `s₀ ≤ lastEvent s`. -/
theorem start_le_lastEvent_of_mem_orderedEventSet {k : ℕ} [NeZero k] {s₀ : ℝ}
    {s : EuclideanSpace ℝ (Fin k)} (hs : s ∈ orderedEventSet k s₀) :
    s₀ ≤ lastEvent s :=
  hs.1 lastIdx

/-- Euclidean norm bound on `orderedEventSet k s₀`: large `‖s‖` forces large `lastEvent s`. -/
theorem norm_div_sqrt_le_lastEvent {k : ℕ} [NeZero k] {s₀ : ℝ}
    {s : EuclideanSpace ℝ (Fin k)} (hs : s ∈ orderedEventSet k s₀)
    (hnorm : Real.sqrt k * |s₀| < ‖s‖) :
    ‖s‖ / Real.sqrt k ≤ lastEvent s := by
  have hkpos : (0 : ℝ) < Real.sqrt k := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos k))
  have hsq : ‖s‖ ^ 2 ≤ (k : ℝ) * (max |s₀| |lastEvent s|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin k, ‖s i‖ ^ 2
        ≤ ∑ _i : Fin k, (max |s₀| |lastEvent s|) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]
          have hlo := (mem_Icc_lastEvent_of_mem_orderedEventSet hs i).1
          have hhi := (mem_Icc_lastEvent_of_mem_orderedEventSet hs i).2
          have hneg : -max |s₀| |lastEvent s| ≤ s i := by
            linarith [neg_abs_le s₀, le_max_left |s₀| |lastEvent s|]
          have hpos : s i ≤ max |s₀| |lastEvent s| :=
            hhi.trans ((le_abs_self _).trans (le_max_right _ _))
          nlinarith
      _ = (k : ℝ) * (max |s₀| |lastEvent s|) ^ 2 := by simp
  have hnorm_le : ‖s‖ ≤ Real.sqrt k * max |s₀| |lastEvent s| := by
    have hnn : 0 ≤ Real.sqrt k * max |s₀| |lastEvent s| :=
      mul_nonneg hkpos.le (le_trans (abs_nonneg _) (le_max_left _ _))
    rw [← Real.sqrt_sq (norm_nonneg s), ← Real.sqrt_sq hnn]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
    exact hsq
  have hmax : max |s₀| |lastEvent s| = |lastEvent s| := by
    apply max_eq_right
    by_contra hlt
    push Not at hlt
    have hle : max |s₀| |lastEvent s| = |s₀| := max_eq_left hlt.le
    rw [hle] at hnorm_le
    linarith
  rw [hmax] at hnorm_le
  have hgt : |s₀| < |lastEvent s| := by nlinarith [hkpos]
  have hlast_pos : 0 < lastEvent s := by
    have h1 : s₀ ≤ lastEvent s := start_le_lastEvent_of_mem_orderedEventSet hs
    have h2 : -|s₀| ≤ lastEvent s := (neg_abs_le s₀).trans h1
    by_contra hnp
    push Not at hnp
    have h3 : |lastEvent s| = -lastEvent s := abs_of_nonpos hnp
    linarith
  rw [abs_of_pos hlast_pos] at hnorm_le
  exact (div_le_iff₀' hkpos).mpr hnorm_le

/-- Inter-event increment $s_i - s_{i-1}$ for `i : Fin k` (taking $s_{-1} = s_0$). -/
def interEventTime {k : ℕ} (s₀ : ℝ) (s : EuclideanSpace ℝ (Fin k)) (i : Fin k) : ℝ :=
  if _h : i.1 = 0 then s i - s₀
  else s i - s ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩

/-- Definitional expansion of `interEventTime`. -/
theorem interEventTime_def {k : ℕ} (s₀ : ℝ) (s : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    interEventTime s₀ s i =
      if _h : i.1 = 0 then s i - s₀
      else s i - s ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ := by
  rfl

/-- The initial inter-event time at index `0` is `s 0 - s₀`. -/
@[simp]
theorem interEventTime_zero {k : ℕ} [NeZero k] (s₀ : ℝ) (s : EuclideanSpace ℝ (Fin k)) :
    interEventTime s₀ s 0 = s 0 - s₀ := by
  rw [interEventTime_def, dite_eq_left (Fin.val_zero k)]

/-- For nonzero index `i`, `interEventTime s₀ s i = s i - s ⟨i.1 - 1, _⟩`. -/
theorem interEventTime_of_ne_zero {k : ℕ} (s₀ : ℝ) (s : EuclideanSpace ℝ (Fin k)) {i : Fin k}
    (hi : i.1 ≠ 0) :
    interEventTime s₀ s i = s i - s ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ := by
  rw [interEventTime_def, dite_eq_right hi]

/-- Each inter-event coordinate map `s ↦ interEventTime s₀ s i` is continuous. -/
@[fun_prop]
theorem continuous_interEventTime {k : ℕ} (s₀ : ℝ) (i : Fin k) :
    Continuous fun s : EuclideanSpace ℝ (Fin k) ↦ interEventTime s₀ s i := by
  by_cases hi : i.1 = 0
  · simp_rw [interEventTime_def, dite_eq_left hi]
    exact (PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) i).sub continuous_const
  · simp_rw [interEventTime_def, dite_eq_right hi]
    exact (PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) i).sub
      (PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) _)

/-- Each inter-event coordinate map `s ↦ interEventTime s₀ s i` is measurable. -/
@[fun_prop]
theorem measurable_interEventTime {k : ℕ} (s₀ : ℝ) (i : Fin k) :
    Measurable fun s : EuclideanSpace ℝ (Fin k) ↦ interEventTime s₀ s i :=
  (continuous_interEventTime s₀ i).measurable

/-- `s ∈ orderedEventSet k s₀` iff all inter-event increments are non-negative. -/
theorem mem_orderedEventSet_iff_forall_interEventTime_nonneg {k : ℕ} (s₀ : ℝ)
    (s : EuclideanSpace ℝ (Fin k)) :
    s ∈ orderedEventSet k s₀ ↔ ∀ i : Fin k, 0 ≤ interEventTime s₀ s i := by
  constructor
  · intro ⟨h0, hm⟩ i
    by_cases hi : i.1 = 0
    · rw [interEventTime_def, dite_eq_left hi]
      exact sub_nonneg.mpr (h0 i)
    · rw [interEventTime_of_ne_zero s₀ s hi]
      exact sub_nonneg.mpr (hm (show (⟨i.1 - 1, _⟩ : Fin k) ≤ i by
        change i.1 - 1 ≤ i.1; exact Nat.sub_le _ _))
  · intro h
    have hk : ∀ (m : ℕ) (hm : m < k), s₀ ≤ s ⟨m, hm⟩ := by
      intro m hm
      induction m with
      | zero =>
        have h0 := h ⟨0, hm⟩
        rw [interEventTime_def, dite_eq_left rfl] at h0
        exact sub_nonneg.mp h0
      | succ m ih =>
        have hm' : m < k := Nat.lt_of_succ_lt hm
        have hstep := h ⟨m + 1, hm⟩
        rw [interEventTime_of_ne_zero s₀ s (Nat.succ_ne_zero m)] at hstep
        simp only [Nat.add_sub_cancel] at hstep
        exact (ih hm').trans (sub_nonneg.mp hstep)
    have hstep_le : ∀ {a b : ℕ} (ha : a < k) (hb : b < k), a ≤ b → s ⟨a, ha⟩ ≤ s ⟨b, hb⟩ := by
      intro a b ha hb hab
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction d with
      | zero => simp
      | succ d ih =>
        have hlt : a + d < k := Nat.lt_of_succ_lt hb
        have hinc := h ⟨a + d + 1, hb⟩
        rw [interEventTime_of_ne_zero s₀ s (Nat.succ_ne_zero _)] at hinc
        simp only [Nat.add_sub_cancel] at hinc
        exact (ih hlt (Nat.le_add_right a d)).trans (sub_nonneg.mp hinc)
    refine ⟨fun i ↦ hk i.1 i.2, fun i j hij ↦ hstep_le i.2 j.2 hij⟩

/-- Telescoping sum of inter-event times equals `lastEvent s - s₀`. -/
theorem sum_interEventTime {k : ℕ} [NeZero k] (s₀ : ℝ) (s : EuclideanSpace ℝ (Fin k)) :
    ∑ i : Fin k, interEventTime s₀ s i = lastEvent s - s₀ := by
  have haux : ∀ m (hm : m < k),
      ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 ≤ m), interEventTime s₀ s i =
        s ⟨m, hm⟩ - s₀ := by
    intro m hm
    induction m with
    | zero =>
      have hfilt : Finset.univ.filter (fun i : Fin k ↦ i.1 ≤ 0) = {⟨0, hm⟩} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hfilt, Finset.sum_singleton, interEventTime_def, dite_eq_left rfl]
    | succ m ih =>
      have hm' : m < k := Nat.lt_of_succ_lt hm
      have hsplit : Finset.univ.filter (fun i : Fin k ↦ i.1 ≤ m + 1) =
          insert ⟨m + 1, hm⟩ (Finset.univ.filter (fun i : Fin k ↦ i.1 ≤ m)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot : (⟨m + 1, hm⟩ : Fin k) ∉
          Finset.univ.filter (fun i : Fin k ↦ i.1 ≤ m) := by
        simp
      rw [hsplit, Finset.sum_insert hnot, ih hm',
        interEventTime_of_ne_zero s₀ s (Nat.succ_ne_zero m)]
      simp only [Nat.add_sub_cancel]
      ring
  have hlt : k - 1 < k := Nat.sub_lt (NeZero.pos k) Nat.one_pos
  have hall : Finset.univ.filter (fun i : Fin k ↦ i.1 ≤ k - 1) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  rw [← hall, haux (k - 1) hlt, lastEvent_apply, lastIdx_def]

/-- Inter-event times are equivariant under positive scaling and real translation of
`s₀` and `s`. -/
theorem interEventTime_affine {k : ℕ} (a b s₀ : ℝ) (s : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    interEventTime (a * s₀ + b)
      ((EuclideanSpace.equiv (Fin k) ℝ).symm fun j ↦ a * s j + b) i =
      a * interEventTime s₀ s i := by
  by_cases hi : i.1 = 0
  · rw [interEventTime_def, dite_eq_left hi, interEventTime_def, dite_eq_left hi]
    change ((EuclideanSpace.equiv (Fin k) ℝ) ((EuclideanSpace.equiv (Fin k) ℝ).symm
      fun j ↦ a * s j + b)) i - (a * s₀ + b) = a * (s i - s₀)
    rw [ContinuousLinearEquiv.apply_symm_apply]
    ring
  · rw [interEventTime_of_ne_zero _ _ hi, interEventTime_of_ne_zero _ _ hi]
    change ((EuclideanSpace.equiv (Fin k) ℝ) ((EuclideanSpace.equiv (Fin k) ℝ).symm
      fun j ↦ a * s j + b)) i - ((EuclideanSpace.equiv (Fin k) ℝ)
      ((EuclideanSpace.equiv (Fin k) ℝ).symm fun j ↦ a * s j + b))
      ⟨i.1 - 1, _⟩ = a * (s i - s ⟨i.1 - 1, _⟩)
    rw [ContinuousLinearEquiv.apply_symm_apply]
    ring

/-- Boundary set $\mathbb{B}_k$: points in $\mathbb{S}_k$ where some inequality is an equality. -/
def boundaryEventSet (k : ℕ) (s₀ : ℝ) : Set (EuclideanSpace ℝ (Fin k)) :=
  {s ∈ orderedEventSet k s₀ | ∃ i : Fin k, interEventTime s₀ s i = 0}

/-- Definitional expansion of `boundaryEventSet`. -/
theorem boundaryEventSet_def (k : ℕ) (s₀ : ℝ) :
    boundaryEventSet k s₀ =
      {s ∈ orderedEventSet k s₀ | ∃ i : Fin k, interEventTime s₀ s i = 0} := by
  rfl

/-- Membership characterization for `boundaryEventSet`. -/
@[simp]
theorem mem_boundaryEventSet_iff {k : ℕ} {s₀ : ℝ} {s : EuclideanSpace ℝ (Fin k)} :
    s ∈ boundaryEventSet k s₀ ↔
      s ∈ orderedEventSet k s₀ ∧ ∃ i : Fin k, interEventTime s₀ s i = 0 := by
  rfl

/-- `boundaryEventSet k s₀ ⊆ orderedEventSet k s₀`. -/
theorem boundaryEventSet_subset_orderedEventSet (k : ℕ) (s₀ : ℝ) :
    boundaryEventSet k s₀ ⊆ orderedEventSet k s₀ :=
  fun _ hs ↦ hs.1

/-- The degenerate corner point `(s₀, ..., s₀) ∈ ℝ^k`. -/
def originEvent (k : ℕ) (s₀ : ℝ) : EuclideanSpace ℝ (Fin k) :=
  (EuclideanSpace.equiv (Fin k) ℝ).symm fun _ ↦ s₀

/-- Definitional expansion of `originEvent`. -/
theorem originEvent_def (k : ℕ) (s₀ : ℝ) :
    originEvent k s₀ = (EuclideanSpace.equiv (Fin k) ℝ).symm fun _ ↦ s₀ := by
  rfl

/-- Coordinate evaluation of `originEvent`. -/
@[simp]
theorem originEvent_apply (k : ℕ) (s₀ : ℝ) (i : Fin k) :
    originEvent k s₀ i = s₀ := by
  rw [originEvent_def]
  change ((EuclideanSpace.equiv (Fin k) ℝ) ((EuclideanSpace.equiv (Fin k) ℝ).symm
    fun _ ↦ s₀)) i = s₀
  rw [ContinuousLinearEquiv.apply_symm_apply]

/-- For `k ≥ 1`, `originEvent k s₀` belongs to `boundaryEventSet k s₀`. -/
theorem originEvent_mem_boundaryEventSet {k : ℕ} [NeZero k] (s₀ : ℝ) :
    originEvent k s₀ ∈ boundaryEventSet k s₀ := by
  refine ⟨⟨fun _ ↦ le_rfl, fun _ _ _ ↦ le_rfl⟩, ⟨0, ?_⟩⟩
  simp

/-- Interior $\mathbb{S}_k \setminus \mathbb{B}_k$ consists of strictly increasing event times
starting strictly after $s_0$. -/
theorem mem_orderedEventSet_sdiff_boundary_iff {k : ℕ} {s₀ : ℝ}
    {s : EuclideanSpace ℝ (Fin k)} :
    s ∈ orderedEventSet k s₀ \ boundaryEventSet k s₀ ↔
      ∀ i : Fin k, 0 < interEventTime s₀ s i := by
  rw [Set.mem_sdiff, mem_boundaryEventSet_iff, mem_orderedEventSet_iff_forall_interEventTime_nonneg]
  constructor
  · intro ⟨hnonneg, hnot⟩ i
    refine lt_of_le_of_ne (hnonneg i) (fun heq ↦ hnot ⟨hnonneg, ⟨i, heq.symm⟩⟩)
  · intro hpos
    refine ⟨fun i ↦ (hpos i).le, fun ⟨_, i, hi⟩ ↦ (hpos i).ne' hi⟩

/-- On `orderedEventSet k s₀`, `lastEvent s = s₀` iff `s = originEvent k s₀`. -/
theorem lastEvent_eq_start_iff_eq_origin {k : ℕ} [NeZero k] {s₀ : ℝ}
    {s : EuclideanSpace ℝ (Fin k)} (hs : s ∈ orderedEventSet k s₀) :
    lastEvent s = s₀ ↔ s = originEvent k s₀ := by
  constructor
  · intro heq
    ext i
    have h1 := (mem_Icc_lastEvent_of_mem_orderedEventSet hs i).1
    have h2 := (mem_Icc_lastEvent_of_mem_orderedEventSet hs i).2
    rw [heq] at h2
    simp only [originEvent_apply]
    exact le_antisymm h2 h1
  · rintro rfl
    simp [lastEvent]

/-- On `orderedEventSet k s₀`, `s₀ < lastEvent s` iff `s ≠ originEvent k s₀`. -/
theorem lastEvent_gt_start_iff_ne_origin {k : ℕ} [NeZero k] {s₀ : ℝ}
    {s : EuclideanSpace ℝ (Fin k)} (hs : s ∈ orderedEventSet k s₀) :
    s₀ < lastEvent s ↔ s ≠ originEvent k s₀ := by
  rw [ne_eq, ← lastEvent_eq_start_iff_eq_origin hs]
  exact ⟨fun h ↦ h.ne',
    fun h ↦ lt_of_le_of_ne (start_le_lastEvent_of_mem_orderedEventSet hs) (Ne.symm h)⟩

end EventSet

/-! ### General Product Depth, 1D Mahalanobis Depth, and Adopted Product Depth -/

section ProductDepthDefs

/-- General product depth `ω(s_k)^(|s_k - η| / (M - s₀)) * D_c(s_k)`. -/
def genProductDepth {k : ℕ} [NeZero k] (ω : ℝ → ℝ) (η M s₀ : ℝ)
    (D_c : EuclideanSpace ℝ (Fin k) → ℝ) (s : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ω (lastEvent s) ^ (|lastEvent s - η| / (M - s₀)) * D_c s

/-- Definitional expansion of `genProductDepth`. -/
theorem genProductDepth_def {k : ℕ} [NeZero k] (ω : ℝ → ℝ) (η M s₀ : ℝ)
    (D_c : EuclideanSpace ℝ (Fin k) → ℝ) (s : EuclideanSpace ℝ (Fin k)) :
    genProductDepth ω η M s₀ D_c s =
      ω (lastEvent s) ^ (|lastEvent s - η| / (M - s₀)) * D_c s := by
  rfl

/-- One-dimensional Mahalanobis depth $(1 + (x - \mu)^2 / \sigma^2)^{-1}$. -/
def mahalanobisDepth1D (μ σSq x : ℝ) : ℝ :=
  (1 + (x - μ) ^ 2 / σSq)⁻¹

/-- Definitional expansion of `mahalanobisDepth1D`. -/
theorem mahalanobisDepth1D_def (μ σSq x : ℝ) :
    mahalanobisDepth1D μ σSq x = (1 + (x - μ) ^ 2 / σSq)⁻¹ := by
  rfl

/-- Normalized 1D depth $D_1(x) / \sup_y D_1(y)$. -/
def normalizedDepth1D (D₁ : ℝ → ℝ) (x : ℝ) : ℝ :=
  D₁ x / sSup (Set.range D₁)

/-- Definitional expansion of `normalizedDepth1D`. -/
theorem normalizedDepth1D_def (D₁ : ℝ → ℝ) (x : ℝ) :
    normalizedDepth1D D₁ x = D₁ x / sSup (Set.range D₁) := by
  rfl

/-- For `0 < σSq`, `mahalanobisDepth1D μ σSq` is strictly positive. -/
theorem mahalanobisDepth1D_pos {μ σSq : ℝ} (hσ : 0 < σSq) (x : ℝ) :
    0 < mahalanobisDepth1D μ σSq x := by
  rw [mahalanobisDepth1D_def, inv_pos]
  positivity

/-- For `0 < σSq`, `mahalanobisDepth1D μ σSq x ≤ 1`. -/
theorem mahalanobisDepth1D_le_one {μ σSq : ℝ} (hσ : 0 < σSq) (x : ℝ) :
    mahalanobisDepth1D μ σSq x ≤ 1 := by
  rw [mahalanobisDepth1D_def]
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hσ.le))

/-- For `0 < σSq`, `mahalanobisDepth1D μ σSq x = 1` iff `x = μ`. -/
@[simp]
theorem mahalanobisDepth1D_eq_one_iff {μ σSq : ℝ} (hσ : 0 < σSq) (x : ℝ) :
    mahalanobisDepth1D μ σSq x = 1 ↔ x = μ := by
  rw [mahalanobisDepth1D_def, inv_eq_one]
  constructor
  · intro h
    have hsq : (x - μ) ^ 2 / σSq = 0 := by linarith
    have hx : (x - μ) ^ 2 = 0 := (div_eq_zero_iff.mp hsq).resolve_right hσ.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
  · rintro rfl; simp

/-- Maximum of `mahalanobisDepth1D` is `1` when `0 < σSq`. -/
theorem sSup_range_mahalanobisDepth1D {μ σSq : ℝ} (hσ : 0 < σSq) :
    sSup (Set.range (mahalanobisDepth1D μ σSq)) = 1 := by
  refine IsGreatest.csSup_eq ⟨⟨μ, by simp [hσ]⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact mahalanobisDepth1D_le_one hσ x

/-- `normalizedDepth1D` of `mahalanobisDepth1D` equals `mahalanobisDepth1D` when `0 < σSq`. -/
theorem normalizedDepth1D_mahalanobisDepth1D {μ σSq : ℝ} (hσ : 0 < σSq) :
    normalizedDepth1D (mahalanobisDepth1D μ σSq) = mahalanobisDepth1D μ σSq := by
  ext x
  rw [normalizedDepth1D_def, sSup_range_mahalanobisDepth1D hσ, div_one]

/-- Mean duration $\mu_{S_k - S_0} = \mathbb{E}[S_k - s_0]$. -/
def durationMean {k : ℕ} [NeZero k] (s₀ : ℝ) (P : Measure (EuclideanSpace ℝ (Fin k))) : ℝ :=
  ∫ s, (lastEvent s - s₀) ∂P

/-- Definitional expansion of `durationMean`. -/
theorem durationMean_def {k : ℕ} [NeZero k] (s₀ : ℝ) (P : Measure (EuclideanSpace ℝ (Fin k))) :
    durationMean s₀ P = ∫ s, (lastEvent s - s₀) ∂P := by
  rfl

/-- Variance of total duration $\sigma^2_{S_k - S_0} = \mathrm{Var}(S_k - s_0)$. -/
def durationVar {k : ℕ} [NeZero k] (s₀ : ℝ) (P : Measure (EuclideanSpace ℝ (Fin k))) : ℝ :=
  Var[fun s ↦ lastEvent s - s₀; P]

/-- Definitional expansion of `durationVar`. -/
theorem durationVar_def {k : ℕ} [NeZero k] (s₀ : ℝ) (P : Measure (EuclideanSpace ℝ (Fin k))) :
    durationVar s₀ P = Var[fun s ↦ lastEvent s - s₀; P] := by
  rfl

/-- Expected final event time $M = \mathbb{E}[S_k]$. -/
def expectedLastEvent {k : ℕ} [NeZero k] (P : Measure (EuclideanSpace ℝ (Fin k))) : ℝ :=
  ∫ s, lastEvent s ∂P

/-- Definitional expansion of `expectedLastEvent`. -/
theorem expectedLastEvent_def {k : ℕ} [NeZero k] (P : Measure (EuclideanSpace ℝ (Fin k))) :
    expectedLastEvent P = ∫ s, lastEvent s ∂P := by
  rfl

/-- Under a probability measure with integrable `lastEvent - s₀`,
`expectedLastEvent P = s₀ + durationMean s₀ P`. -/
theorem expectedLastEvent_eq_start_add_durationMean {k : ℕ} [NeZero k] (s₀ : ℝ)
    {P : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure P]
    (hint : Integrable (fun s ↦ lastEvent s - s₀) P) :
    expectedLastEvent P = s₀ + durationMean s₀ P := by
  have hint_last : Integrable lastEvent P := by
    have heq : (fun s : EuclideanSpace ℝ (Fin k) ↦ (lastEvent s - s₀) + s₀) = lastEvent :=
      funext fun s ↦ sub_add_cancel (lastEvent s) s₀
    exact heq ▸ hint.add (integrable_const s₀)
  rw [durationMean_def, integral_sub hint_last (integrable_const s₀), integral_const,
    probReal_univ, smul_eq_mul, one_mul, expectedLastEvent_def]
  ring

/-- `durationVar s₀ P` agrees with `Var[lastEvent; P]` for any probability measure `P`. -/
theorem durationVar_eq_variance_lastEvent {k : ℕ} [NeZero k] (s₀ : ℝ)
    {P : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure P] :
    durationVar s₀ P = Var[lastEvent; P] := by
  rw [durationVar_def]
  exact variance_sub_const continuous_lastEvent.aestronglyMeasurable s₀

/-- Expected normalized inter-event ratio
$\bar{\mu}_i = \mathbb{E}[(S_i - S_{i-1}) / (S_k - S_0)]$. -/
def expectedRelInterval {k : ℕ} [NeZero k] (s₀ : ℝ) (P : Measure (EuclideanSpace ℝ (Fin k)))
    (i : Fin k) : ℝ :=
  ∫ s, interEventTime s₀ s i / (lastEvent s - s₀) ∂P

/-- Definitional expansion of `expectedRelInterval`. -/
theorem expectedRelInterval_def {k : ℕ} [NeZero k] (s₀ : ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin k))) (i : Fin k) :
    expectedRelInterval s₀ P i = ∫ s, interEventTime s₀ s i / (lastEvent s - s₀) ∂P := by
  rfl

/-- Adopted 1D Mahalanobis marginal depth $\omega(s_k; P_{S_k})$. -/
def marginalMahalanobisDepth {k : ℕ} [NeZero k] (s₀ : ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin k))) (x : ℝ) : ℝ :=
  mahalanobisDepth1D (s₀ + durationMean s₀ P) (durationVar s₀ P) x

/-- Definitional expansion of `marginalMahalanobisDepth`. -/
theorem marginalMahalanobisDepth_def {k : ℕ} [NeZero k] (s₀ : ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin k))) (x : ℝ) :
    marginalMahalanobisDepth s₀ P x =
      mahalanobisDepth1D (s₀ + durationMean s₀ P) (durationVar s₀ P) x := by
  rfl

/-- Support domain `{s ∈ orderedEventSet k s₀ | s₀ < lastEvent s}` on which `condDepth` and
`productDepth` are non-degenerate. -/
def activeEventDomain (k : ℕ) [NeZero k] (s₀ : ℝ) : Set (EuclideanSpace ℝ (Fin k)) :=
  {s | s ∈ orderedEventSet k s₀ ∧ s₀ < lastEvent s}

/-- Definitional expansion of `activeEventDomain`. -/
theorem activeEventDomain_def (k : ℕ) [NeZero k] (s₀ : ℝ) :
    activeEventDomain k s₀ = {s | s ∈ orderedEventSet k s₀ ∧ s₀ < lastEvent s} := by
  rfl

/-- Membership characterization for `activeEventDomain`. -/
@[simp]
theorem mem_activeEventDomain_iff {k : ℕ} [NeZero k] {s₀ : ℝ} {s : EuclideanSpace ℝ (Fin k)} :
    s ∈ activeEventDomain k s₀ ↔ s ∈ orderedEventSet k s₀ ∧ s₀ < lastEvent s := by
  rfl

/-- Adopted conditional depth $D_c(\mathbf{s}_k; P_{\mathbf{S}_k \mid S_k})$, totalized to `0` off
`activeEventDomain k s₀`. -/
def condDepth {k : ℕ} [NeZero k] (s₀ : ℝ) (P : Measure (EuclideanSpace ℝ (Fin k))) :
    EuclideanSpace ℝ (Fin k) → ℝ :=
  Set.indicator (activeEventDomain k s₀) fun s ↦
    ∏ i : Fin k, (interEventTime s₀ s i /
      ((lastEvent s - s₀) * expectedRelInterval s₀ P i)) ^ expectedRelInterval s₀ P i

/-- Definitional expansion of `condDepth`. -/
theorem condDepth_def {k : ℕ} [NeZero k] (s₀ : ℝ) (P : Measure (EuclideanSpace ℝ (Fin k))) :
    condDepth s₀ P = Set.indicator (activeEventDomain k s₀) fun s ↦
      ∏ i : Fin k, (interEventTime s₀ s i /
        ((lastEvent s - s₀) * expectedRelInterval s₀ P i)) ^ expectedRelInterval s₀ P i := by
  rfl

/-- Expansion of `condDepth` on `s ∈ orderedEventSet k s₀` with `s₀ < lastEvent s`. -/
theorem condDepth_of_mem {k : ℕ} [NeZero k] {s₀ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))} {s : EuclideanSpace ℝ (Fin k)}
    (hs : s ∈ orderedEventSet k s₀) (hlt : s₀ < lastEvent s) :
    condDepth s₀ P s = ∏ i : Fin k, (interEventTime s₀ s i /
      ((lastEvent s - s₀) * expectedRelInterval s₀ P i)) ^ expectedRelInterval s₀ P i := by
  have hm : s ∈ activeEventDomain k s₀ := ⟨hs, hlt⟩
  rw [condDepth_def, Set.indicator_of_mem hm]

/-- `condDepth` vanishes off `activeEventDomain k s₀`. -/
theorem condDepth_of_not_mem {k : ℕ} [NeZero k] {s₀ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))} {s : EuclideanSpace ℝ (Fin k)}
    (h : ¬(s ∈ orderedEventSet k s₀ ∧ s₀ < lastEvent s)) :
    condDepth s₀ P s = 0 := by
  rw [condDepth_def, Set.indicator_of_notMem h]

/-- Adopted Product Depth $D(\mathbf{s}_k; P_{\mathbf{S}_k})$ (`\label{eq1}` with adopted
`D₁`, `M`, `D_c`), totalized to `0` off `activeEventDomain k s₀`. -/
def productDepth {k : ℕ} [NeZero k] (s₀ : ℝ) (P : Measure (EuclideanSpace ℝ (Fin k))) :
    EuclideanSpace ℝ (Fin k) → ℝ :=
  Set.indicator (activeEventDomain k s₀) fun s ↦
    genProductDepth (marginalMahalanobisDepth s₀ P) (s₀ + durationMean s₀ P)
      (expectedLastEvent P) s₀ (condDepth s₀ P) s

/-- Definitional expansion of `productDepth`. -/
theorem productDepth_def {k : ℕ} [NeZero k] (s₀ : ℝ) (P : Measure (EuclideanSpace ℝ (Fin k))) :
    productDepth s₀ P = Set.indicator (activeEventDomain k s₀) fun s ↦
      genProductDepth (marginalMahalanobisDepth s₀ P) (s₀ + durationMean s₀ P)
        (expectedLastEvent P) s₀ (condDepth s₀ P) s := by
  rfl

/-- Expansion of `productDepth` on `s ∈ orderedEventSet k s₀` with `s₀ < lastEvent s`. -/
theorem productDepth_of_mem {k : ℕ} [NeZero k] {s₀ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))} {s : EuclideanSpace ℝ (Fin k)}
    (hs : s ∈ orderedEventSet k s₀) (hlt : s₀ < lastEvent s) :
    productDepth s₀ P s = genProductDepth (marginalMahalanobisDepth s₀ P)
      (s₀ + durationMean s₀ P) (expectedLastEvent P) s₀ (condDepth s₀ P) s := by
  have hm : s ∈ activeEventDomain k s₀ := ⟨hs, hlt⟩
  rw [productDepth_def, Set.indicator_of_mem hm]

/-- `productDepth` vanishes off `activeEventDomain k s₀`. -/
theorem productDepth_of_not_mem {k : ℕ} [NeZero k] {s₀ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))} {s : EuclideanSpace ℝ (Fin k)}
    (h : ¬(s ∈ orderedEventSet k s₀ ∧ s₀ < lastEvent s)) :
    productDepth s₀ P s = 0 := by
  rw [productDepth_def, Set.indicator_of_notMem h]

/-- `productDepth` vanishes at the corner `originEvent k s₀`. -/
@[simp]
theorem productDepth_originEvent {k : ℕ} [NeZero k] (s₀ : ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin k))) :
    productDepth s₀ P (originEvent k s₀) = 0 := by
  apply productDepth_of_not_mem
  simp [lastEvent]

/-- Central event-time vector $\Theta_k = (\theta_1, \dots, \theta_k)$ (`main.tex:160`). -/
def centralPoint {k : ℕ} [NeZero k] (s₀ : ℝ) (P : Measure (EuclideanSpace ℝ (Fin k))) :
    EuclideanSpace ℝ (Fin k) :=
  (EuclideanSpace.equiv (Fin k) ℝ).symm fun i ↦
    s₀ + durationMean s₀ P * ∑ j : Fin k, if j ≤ i then expectedRelInterval s₀ P j else 0

/-- Definitional expansion of `centralPoint`. -/
theorem centralPoint_def {k : ℕ} [NeZero k] (s₀ : ℝ) (P : Measure (EuclideanSpace ℝ (Fin k))) :
    centralPoint s₀ P = (EuclideanSpace.equiv (Fin k) ℝ).symm fun i ↦
      s₀ + durationMean s₀ P *
        ∑ j : Fin k, if j ≤ i then expectedRelInterval s₀ P j else 0 := by
  rfl

/-- Coordinate evaluation of `centralPoint`. -/
@[simp]
theorem centralPoint_apply {k : ℕ} [NeZero k] (s₀ : ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin k))) (i : Fin k) :
    centralPoint s₀ P i = s₀ + durationMean s₀ P *
      ∑ j : Fin k, if j ≤ i then expectedRelInterval s₀ P j else 0 := by
  rw [centralPoint_def]
  change ((EuclideanSpace.equiv (Fin k) ℝ) ((EuclideanSpace.equiv (Fin k) ℝ).symm fun i ↦
    s₀ + durationMean s₀ P *
      ∑ j : Fin k, if j ≤ i then expectedRelInterval s₀ P j else 0)) i = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

/-- Inter-event time of `centralPoint` at index `i` is `durationMean s₀ P * expectedRelInterval`. -/
theorem interEventTime_centralPoint {k : ℕ} [NeZero k] (s₀ : ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin k))) (i : Fin k) :
    interEventTime s₀ (centralPoint s₀ P) i = durationMean s₀ P * expectedRelInterval s₀ P i := by
  by_cases hi : i.1 = 0
  · have hi0 : i = 0 := Fin.ext hi
    subst hi0
    rw [interEventTime_zero, centralPoint_apply]
    have hsum : (∑ j : Fin k, if j ≤ (0 : Fin k) then expectedRelInterval s₀ P j else 0) =
        expectedRelInterval s₀ P 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj
        by_cases hj0 : j ≤ (0 : Fin k)
        · exact (hj (Fin.ext (Nat.eq_zero_of_le_zero hj0))).elim
        · rw [ite_eq_right hj0]
      · simp
    rw [hsum]; ring
  · rw [interEventTime_of_ne_zero s₀ _ hi, centralPoint_apply, centralPoint_apply]
    let p : Fin k := ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩
    have hsum :
        (∑ j : Fin k, if j ≤ i then expectedRelInterval s₀ P j else 0) -
          (∑ j : Fin k, if j ≤ p then expectedRelInterval s₀ P j else 0) =
            expectedRelInterval s₀ P i := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · have hnot : ¬ (i ≤ p) := by
          change ¬ (i.1 ≤ i.1 - 1); omega
        simp [hnot]
      · intro j _ hj
        have hiff : j ≤ i ↔ j ≤ p := by
          change j.1 ≤ i.1 ↔ j.1 ≤ i.1 - 1
          have hne : j.1 ≠ i.1 := fun h ↦ hj (Fin.ext h)
          omega
        by_cases hjp : j ≤ p
        · simp [hjp, hiff.mpr hjp]
        · simp [hjp, mt hiff.mp hjp]
      · simp
    calc s₀ + durationMean s₀ P * ∑ j : Fin k, (if j ≤ i then expectedRelInterval s₀ P j else 0) -
          (s₀ + durationMean s₀ P * ∑ j : Fin k, if j ≤ p then expectedRelInterval s₀ P j else 0)
        = durationMean s₀ P *
            ((∑ j : Fin k, if j ≤ i then expectedRelInterval s₀ P j else 0) -
              (∑ j : Fin k, if j ≤ p then expectedRelInterval s₀ P j else 0)) := by ring
      _ = durationMean s₀ P * expectedRelInterval s₀ P i := by rw [hsum]

end ProductDepthDefs

/-! ### Empirical Sample Version (`def2`) and HPP Conditional Depth (`eq4`) -/

section SampleAndHPPDefs

/-- Sample mean duration $\bar{S}_k = \frac{1}{n} \sum_{j=1}^n (S_{k}^{(j)} - s_0)$. -/
def sampleDurationMean {n k : ℕ} [NeZero k] (s₀ : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin k)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j : Fin n, (lastEvent (X j) - s₀)

/-- Definitional expansion of `sampleDurationMean`. -/
theorem sampleDurationMean_def {n k : ℕ} [NeZero k] (s₀ : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin k)) :
    sampleDurationMean s₀ X = (n : ℝ)⁻¹ * ∑ j : Fin n, (lastEvent (X j) - s₀) := by
  rfl

/-- Empirical (plug-in) duration variance
$\frac{1}{n} \sum_{j=1}^n (S_k^{(j)} - s_0 - \bar{S}_k)^2$. -/
def empiricalDurationVar {n k : ℕ} [NeZero k] (s₀ : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin k)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j : Fin n, (lastEvent (X j) - s₀ - sampleDurationMean s₀ X) ^ 2

/-- Definitional expansion of `empiricalDurationVar`. -/
theorem empiricalDurationVar_def {n k : ℕ} [NeZero k] (s₀ : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin k)) :
    empiricalDurationVar s₀ X =
      (n : ℝ)⁻¹ * ∑ j : Fin n, (lastEvent (X j) - s₀ - sampleDurationMean s₀ X) ^ 2 := by
  rfl

/-- Sample mean of normalized inter-event times $\bar{u}_i$. -/
def sampleRelIntervalMean {n k : ℕ} [NeZero k] (s₀ : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin k)) (i : Fin k) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j : Fin n, interEventTime s₀ (X j) i / (lastEvent (X j) - s₀)

/-- Definitional expansion of `sampleRelIntervalMean`. -/
theorem sampleRelIntervalMean_def {n k : ℕ} [NeZero k] (s₀ : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    sampleRelIntervalMean s₀ X i =
      (n : ℝ)⁻¹ * ∑ j : Fin n, interEventTime s₀ (X j) i / (lastEvent (X j) - s₀) := by
  rfl

/-- Sample 1D Mahalanobis depth. -/
def sampleMahalanobis1D {n k : ℕ} [NeZero k] (s₀ Ssq : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin k)) (x : ℝ) : ℝ :=
  mahalanobisDepth1D (s₀ + sampleDurationMean s₀ X) Ssq x

/-- Definitional expansion of `sampleMahalanobis1D`. -/
theorem sampleMahalanobis1D_def {n k : ℕ} [NeZero k] (s₀ Ssq : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin k)) (x : ℝ) :
    sampleMahalanobis1D s₀ Ssq X x =
      mahalanobisDepth1D (s₀ + sampleDurationMean s₀ X) Ssq x := by
  rfl

/-- Sample conditional depth. -/
def sampleCondDepth {n k : ℕ} [NeZero k] (s₀ : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) → ℝ :=
  Set.indicator (activeEventDomain k s₀) fun s ↦
    ∏ i : Fin k, (interEventTime s₀ s i /
      ((lastEvent s - s₀) * sampleRelIntervalMean s₀ X i)) ^ sampleRelIntervalMean s₀ X i

/-- Definitional expansion of `sampleCondDepth`. -/
theorem sampleCondDepth_def {n k : ℕ} [NeZero k] (s₀ : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin k)) :
    sampleCondDepth s₀ X = Set.indicator (activeEventDomain k s₀) fun s ↦
      ∏ i : Fin k, (interEventTime s₀ s i /
        ((lastEvent s - s₀) * sampleRelIntervalMean s₀ X i)) ^ sampleRelIntervalMean s₀ X i := by
  rfl

/-- Expansion of `sampleCondDepth` on `s ∈ orderedEventSet k s₀` with `s₀ < lastEvent s`. -/
theorem sampleCondDepth_of_mem {n k : ℕ} [NeZero k] {s₀ : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin k)) {s : EuclideanSpace ℝ (Fin k)}
    (hs : s ∈ orderedEventSet k s₀) (hlt : s₀ < lastEvent s) :
    sampleCondDepth s₀ X s = ∏ i : Fin k, (interEventTime s₀ s i /
      ((lastEvent s - s₀) * sampleRelIntervalMean s₀ X i)) ^ sampleRelIntervalMean s₀ X i := by
  have hm : s ∈ activeEventDomain k s₀ := ⟨hs, hlt⟩
  rw [sampleCondDepth_def, Set.indicator_of_mem hm]

/-- `sampleCondDepth` vanishes off `activeEventDomain k s₀`. -/
theorem sampleCondDepth_of_not_mem {n k : ℕ} [NeZero k] {s₀ : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin k)) {s : EuclideanSpace ℝ (Fin k)}
    (h : ¬(s ∈ orderedEventSet k s₀ ∧ s₀ < lastEvent s)) :
    sampleCondDepth s₀ X s = 0 := by
  rw [sampleCondDepth_def, Set.indicator_of_notMem h]

/-- Sample Product Depth. -/
def sampleProductDepth {n k : ℕ} [NeZero k] (s₀ Ssq : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) → ℝ :=
  Set.indicator (activeEventDomain k s₀) fun s ↦
    genProductDepth (sampleMahalanobis1D s₀ Ssq X) (s₀ + sampleDurationMean s₀ X)
      (s₀ + sampleDurationMean s₀ X) s₀ (sampleCondDepth s₀ X) s

/-- Definitional expansion of `sampleProductDepth`. -/
theorem sampleProductDepth_def {n k : ℕ} [NeZero k] (s₀ Ssq : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin k)) :
    sampleProductDepth s₀ Ssq X = Set.indicator (activeEventDomain k s₀) fun s ↦
      genProductDepth (sampleMahalanobis1D s₀ Ssq X) (s₀ + sampleDurationMean s₀ X)
        (s₀ + sampleDurationMean s₀ X) s₀ (sampleCondDepth s₀ X) s := by
  rfl

/-- Expansion of `sampleProductDepth` on `s ∈ orderedEventSet k s₀` with `s₀ < lastEvent s`. -/
theorem sampleProductDepth_of_mem {n k : ℕ} [NeZero k] {s₀ Ssq : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin k)) {s : EuclideanSpace ℝ (Fin k)}
    (hs : s ∈ orderedEventSet k s₀) (hlt : s₀ < lastEvent s) :
    sampleProductDepth s₀ Ssq X s =
      genProductDepth (sampleMahalanobis1D s₀ Ssq X) (s₀ + sampleDurationMean s₀ X)
        (s₀ + sampleDurationMean s₀ X) s₀ (sampleCondDepth s₀ X) s := by
  have hm : s ∈ activeEventDomain k s₀ := ⟨hs, hlt⟩
  rw [sampleProductDepth_def, Set.indicator_of_mem hm]

/-- `sampleProductDepth` vanishes off `activeEventDomain k s₀`. -/
theorem sampleProductDepth_of_not_mem {n k : ℕ} [NeZero k] {s₀ Ssq : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin k)) {s : EuclideanSpace ℝ (Fin k)}
    (h : ¬(s ∈ orderedEventSet k s₀ ∧ s₀ < lastEvent s)) :
    sampleProductDepth s₀ Ssq X s = 0 := by
  rw [sampleProductDepth_def, Set.indicator_of_notMem h]

/-- HPP conditional depth $k \prod_{i=1}^k \left(\frac{s_i - s_{i-1}}{s_k - s_0}\right)^{1/k}$. -/
def hppCondDepth {k : ℕ} [NeZero k] (s₀ : ℝ) : EuclideanSpace ℝ (Fin k) → ℝ :=
  Set.indicator (activeEventDomain k s₀) fun s ↦
    (k : ℝ) * ∏ i : Fin k, (interEventTime s₀ s i / (lastEvent s - s₀)) ^ ((k : ℝ)⁻¹)

/-- Definitional expansion of `hppCondDepth`. -/
theorem hppCondDepth_def {k : ℕ} [NeZero k] (s₀ : ℝ) :
    hppCondDepth s₀ = Set.indicator (activeEventDomain k s₀) fun s ↦
      (k : ℝ) * ∏ i : Fin k, (interEventTime s₀ s i / (lastEvent s - s₀)) ^ ((k : ℝ)⁻¹) := by
  rfl

/-- Expansion of `hppCondDepth` on `s ∈ orderedEventSet k s₀` with `s₀ < lastEvent s`. -/
theorem hppCondDepth_of_mem {k : ℕ} [NeZero k] {s₀ : ℝ} {s : EuclideanSpace ℝ (Fin k)}
    (hs : s ∈ orderedEventSet k s₀) (hlt : s₀ < lastEvent s) :
    hppCondDepth s₀ s =
      (k : ℝ) * ∏ i : Fin k, (interEventTime s₀ s i / (lastEvent s - s₀)) ^ ((k : ℝ)⁻¹) := by
  have hm : s ∈ activeEventDomain k s₀ := ⟨hs, hlt⟩
  rw [hppCondDepth_def, Set.indicator_of_mem hm]

/-- `hppCondDepth` vanishes off `activeEventDomain k s₀`. -/
theorem hppCondDepth_of_not_mem {k : ℕ} [NeZero k] {s₀ : ℝ} {s : EuclideanSpace ℝ (Fin k)}
    (h : ¬(s ∈ orderedEventSet k s₀ ∧ s₀ < lastEvent s)) :
    hppCondDepth s₀ s = 0 := by
  rw [hppCondDepth_def, Set.indicator_of_notMem h]

end SampleAndHPPDefs

/-! ### Standing Regularity and Non-Degeneracy Hypotheses on $P_{\mathbf{S}_k}$ -/

section DistAssumptions

/-- Standing regularity and non-degeneracy conditions on a probability measure `P` over
`EuclideanSpace ℝ (Fin k)` relative to starting time `s₀`:
1. `P` is concentrated a.s. on `orderedEventSet k s₀` with `s₀ < lastEvent s` a.s.
2. `lastEvent s - s₀` is in $L^2(P)$ with strictly positive variance.
3. Every expected relative inter-event time `expectedRelInterval s₀ P i` is strictly positive. -/
structure IsPointProcessDist {k : ℕ} [NeZero k] (s₀ : ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin k))) : Prop where
  /-- Almost all trajectories lie in $\mathbb{S}_k$. -/
  ae_mem_ordered : ∀ᵐ s ∂P, s ∈ orderedEventSet k s₀
  /-- Almost all trajectories have strictly positive total duration $S_k > s_0$. -/
  ae_lt_lastEvent : ∀ᵐ s ∂P, s₀ < lastEvent s
  /-- Total duration $S_k - s_0$ has finite second moment. -/
  memLp_duration : MemLp (fun s ↦ lastEvent s - s₀) 2 P
  /-- Total duration $S_k - s_0$ is non-degenerate (positive variance). -/
  variance_pos : 0 < durationVar s₀ P
  /-- Every expected relative inter-event ratio $\bar{\mu}_i$ is strictly positive. -/
  expectedRelInterval_pos : ∀ i : Fin k, 0 < expectedRelInterval s₀ P i

/-- Almost surely under `P`, `interEventTime s₀ s i / (lastEvent s - s₀)` lies in `[0, 1]`. -/
theorem ae_relInterval_mem_Icc {k : ℕ} [NeZero k] {s₀ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))} (hP : IsPointProcessDist s₀ P) (i : Fin k) :
    ∀ᵐ s ∂P, interEventTime s₀ s i / (lastEvent s - s₀) ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [hP.ae_mem_ordered, hP.ae_lt_lastEvent] with s hs hlt
  have hnonneg : 0 ≤ interEventTime s₀ s i :=
    (mem_orderedEventSet_iff_forall_interEventTime_nonneg s₀ s).mp hs i
  have hdur : 0 < lastEvent s - s₀ := sub_pos.mpr hlt
  have hle : interEventTime s₀ s i ≤ lastEvent s - s₀ := by
    rw [← sum_interEventTime s₀ s]
    exact Finset.single_le_sum (fun j _ ↦
      (mem_orderedEventSet_iff_forall_interEventTime_nonneg s₀ s).mp hs j) (Finset.mem_univ i)
  exact ⟨div_nonneg hnonneg hdur.le, (div_le_one hdur).mpr hle⟩

/-- For `hP : IsPointProcessDist s₀ P`, each normalized inter-event ratio is `P`-integrable. -/
theorem integrable_relInterval {k : ℕ} [NeZero k] {s₀ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure P]
    (hP : IsPointProcessDist s₀ P) (i : Fin k) :
    Integrable (fun s ↦ interEventTime s₀ s i / (lastEvent s - s₀)) P := by
  refine Integrable.of_mem_Icc 0 1 ?_ (ae_relInterval_mem_Icc hP i)
  exact ((measurable_interEventTime s₀ i).div
    (measurable_lastEvent.sub measurable_const)).aemeasurable

/-- The expected relative inter-event ratios $\bar{\mu}_i$ sum to `1`. -/
theorem sum_expectedRelInterval {k : ℕ} [NeZero k] {s₀ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure P]
    (hP : IsPointProcessDist s₀ P) :
    ∑ i : Fin k, expectedRelInterval s₀ P i = 1 := by
  simp only [expectedRelInterval_def]
  have hsum : ∀ (S : Finset (Fin k)),
      Integrable (fun s ↦ ∑ i ∈ S, interEventTime s₀ s i / (lastEvent s - s₀)) P ∧
      ∑ i ∈ S, ∫ s, interEventTime s₀ s i / (lastEvent s - s₀) ∂P =
        ∫ s, ∑ i ∈ S, interEventTime s₀ s i / (lastEvent s - s₀) ∂P := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S' ha ih =>
      have h_eq : (fun s ↦ ∑ i ∈ insert a S', interEventTime s₀ s i / (lastEvent s - s₀)) =
          (fun s ↦ interEventTime s₀ s a / (lastEvent s - s₀) +
            ∑ i ∈ S', interEventTime s₀ s i / (lastEvent s - s₀)) :=
        funext fun s ↦ Finset.sum_insert ha
      refine ⟨h_eq ▸ (integrable_relInterval hP a).add ih.1, ?_⟩
      rw [Finset.sum_insert ha, ih.2,
        ← integral_add (integrable_relInterval hP a) ih.1]
      exact integral_congr_ae (Filter.Eventually.of_forall fun s ↦
        (Finset.sum_insert (f := fun i ↦ interEventTime s₀ s i / (lastEvent s - s₀)) ha).symm)
  rw [(hsum Finset.univ).2]
  have hae : (fun s ↦ ∑ i : Fin k, interEventTime s₀ s i / (lastEvent s - s₀)) =ᵐ[P]
      (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hP.ae_lt_lastEvent] with s hlt
    rw [← Finset.sum_div, sum_interEventTime, div_self (sub_pos.mpr hlt).ne']
  rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, mul_one]

/-- Under `IsPointProcessDist`, `0 < durationMean s₀ P`. -/
theorem durationMean_pos {k : ℕ} [NeZero k] {s₀ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure P]
    (hP : IsPointProcessDist s₀ P) :
    0 < durationMean s₀ P := by
  have hint : Integrable (fun s ↦ lastEvent s - s₀) P := hP.memLp_duration.integrable one_le_two
  have hnonneg : ∀ᵐ s ∂P, 0 ≤ lastEvent s - s₀ := by
    filter_upwards [hP.ae_mem_ordered] with s hs
    exact sub_nonneg.mpr (start_le_lastEvent_of_mem_orderedEventSet hs)
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnonneg) fun heq ↦ ?_
  have hae_zero : (fun s ↦ lastEvent s - s₀) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp heq.symm
  have hcontra : ∀ᵐ s ∂P, False := by
    filter_upwards [hP.ae_lt_lastEvent, hae_zero] with s hlt hz
    exact (sub_pos.mpr hlt).ne' hz
  exact hcontra.exists.choose_spec

/-- Under `IsPointProcessDist`, `centralPoint s₀ P` lies in the strict interior
`orderedEventSet k s₀ \ boundaryEventSet k s₀`. -/
theorem centralPoint_mem_interior {k : ℕ} [NeZero k] {s₀ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure P]
    (hP : IsPointProcessDist s₀ P) :
    centralPoint s₀ P ∈ orderedEventSet k s₀ \ boundaryEventSet k s₀ := by
  rw [mem_orderedEventSet_sdiff_boundary_iff]
  intro i
  rw [interEventTime_centralPoint]
  exact mul_pos (durationMean_pos hP) (hP.expectedRelInterval_pos i)

/-- Under `IsPointProcessDist`, `centralPoint s₀ P` lies in `orderedEventSet k s₀`. -/
theorem centralPoint_mem_orderedEventSet {k : ℕ} [NeZero k] {s₀ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure P]
    (hP : IsPointProcessDist s₀ P) :
    centralPoint s₀ P ∈ orderedEventSet k s₀ :=
  (centralPoint_mem_interior hP).1

/-- Under `IsPointProcessDist`, `lastEvent (centralPoint s₀ P) = expectedLastEvent P`. -/
theorem lastEvent_centralPoint_eq {k : ℕ} [NeZero k] {s₀ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure P]
    (hP : IsPointProcessDist s₀ P) :
    lastEvent (centralPoint s₀ P) = expectedLastEvent P := by
  rw [lastEvent_apply, centralPoint_apply]
  have hall : ∑ j : Fin k, (if j ≤ (lastIdx : Fin k) then expectedRelInterval s₀ P j else 0) =
      ∑ j : Fin k, expectedRelInterval s₀ P j :=
    Finset.sum_congr rfl fun j _ ↦ ite_eq_left (le_lastIdx j)
  rw [hall, sum_expectedRelInterval hP, mul_one,
    expectedLastEvent_eq_start_add_durationMean s₀ (hP.memLp_duration.integrable one_le_two)]

/-- Under `IsPointProcessDist`, the normalized marginal 1D Mahalanobis depth equals `1` iff
`x = expectedLastEvent P`. -/
theorem normalizedDepth1D_marginalMahalanobis_eq_one_iff {k : ℕ} [NeZero k] {s₀ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure P]
    (hP : IsPointProcessDist s₀ P) (x : ℝ) :
    normalizedDepth1D (marginalMahalanobisDepth s₀ P) x = 1 ↔ x = expectedLastEvent P := by
  have hfn : marginalMahalanobisDepth s₀ P =
      mahalanobisDepth1D (s₀ + durationMean s₀ P) (durationVar s₀ P) :=
    funext (marginalMahalanobisDepth_def s₀ P)
  rw [hfn, normalizedDepth1D_mahalanobisDepth1D hP.variance_pos,
    mahalanobisDepth1D_eq_one_iff hP.variance_pos,
    expectedLastEvent_eq_start_add_durationMean s₀ (hP.memLp_duration.integrable one_le_two)]

/-- Under `IsPointProcessDist`, `normalizedDepth1D (marginalMahalanobisDepth s₀ P)` attains its
global maximum at `expectedLastEvent P`. -/
theorem isGreatest_normalizedDepth1D_marginalMahalanobis {k : ℕ} [NeZero k] {s₀ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure P]
    (hP : IsPointProcessDist s₀ P) :
    IsGreatest (Set.range (normalizedDepth1D (marginalMahalanobisDepth s₀ P)))
      (normalizedDepth1D (marginalMahalanobisDepth s₀ P) (expectedLastEvent P)) := by
  refine ⟨⟨expectedLastEvent P, rfl⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hfn : marginalMahalanobisDepth s₀ P =
      mahalanobisDepth1D (s₀ + durationMean s₀ P) (durationVar s₀ P) :=
    funext (marginalMahalanobisDepth_def s₀ P)
  rw [hfn, normalizedDepth1D_mahalanobisDepth1D hP.variance_pos,
    expectedLastEvent_eq_start_add_durationMean s₀ (hP.memLp_duration.integrable one_le_two),
    (mahalanobisDepth1D_eq_one_iff hP.variance_pos _).mpr rfl]
  exact mahalanobisDepth1D_le_one hP.variance_pos x

/-- On `activeEventDomain k s₀`, the adopted `productDepth` coincides with `genProductDepth`
instantiated with the normalized 1D Mahalanobis marginal depth and `η = M = expectedLastEvent P`. -/
theorem productDepth_eq_genProductDepth_normalized {k : ℕ} [NeZero k] {s₀ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure P]
    (hP : IsPointProcessDist s₀ P) {s : EuclideanSpace ℝ (Fin k)}
    (hs : s ∈ orderedEventSet k s₀) (hlt : s₀ < lastEvent s) :
    productDepth s₀ P s =
      genProductDepth (normalizedDepth1D (marginalMahalanobisDepth s₀ P))
        (expectedLastEvent P) (expectedLastEvent P) s₀ (condDepth s₀ P) s := by
  have hfn : marginalMahalanobisDepth s₀ P =
      mahalanobisDepth1D (s₀ + durationMean s₀ P) (durationVar s₀ P) :=
    funext (marginalMahalanobisDepth_def s₀ P)
  have hnorm : normalizedDepth1D (marginalMahalanobisDepth s₀ P) =
      marginalMahalanobisDepth s₀ P := by
    rw [hfn, normalizedDepth1D_mahalanobisDepth1D hP.variance_pos]
  rw [productDepth_of_mem hs hlt, hnorm,
    expectedLastEvent_eq_start_add_durationMean s₀ (hP.memLp_duration.integrable one_le_two)]

/-- Under `IsPointProcessDist`, each coordinate of `centralPoint s₀ P` equals `s₀` plus
`durationMean s₀ P` times the expectation of the cumulative relative inter-event time. -/
theorem centralPoint_apply_eq_integral_sum {k : ℕ} [NeZero k] {s₀ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure P]
    (hP : IsPointProcessDist s₀ P) (i : Fin k) :
    centralPoint s₀ P i = s₀ + durationMean s₀ P *
      ∫ s, (∑ j : Fin k, if j ≤ i then interEventTime s₀ s j / (lastEvent s - s₀) else 0) ∂P := by
  rw [centralPoint_apply]
  congr 2
  let f : Fin k → EuclideanSpace ℝ (Fin k) → ℝ :=
    fun j s ↦ if j ≤ i then interEventTime s₀ s j / (lastEvent s - s₀) else 0
  have hsum : ∀ (S : Finset (Fin k)),
      Integrable (fun s ↦ ∑ j ∈ S, f j s) P ∧
      ∑ j ∈ S, (if j ≤ i then expectedRelInterval s₀ P j else 0) =
        ∫ s, (∑ j ∈ S, f j s) ∂P := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S' ha ih =>
      have ha_int : Integrable (f a) P := by
        dsimp only [f]
        split_ifs
        · exact integrable_relInterval hP a
        · exact integrable_const 0
      have ha_eq : (if a ≤ i then expectedRelInterval s₀ P a else 0) = ∫ s, f a s ∂P := by
        dsimp only [f]
        split_ifs
        · exact expectedRelInterval_def s₀ P a
        · simp
      have h_eq : (fun s ↦ ∑ j ∈ insert a S', f j s) =
          (fun s ↦ f a s + ∑ j ∈ S', f j s) :=
        funext fun s ↦ Finset.sum_insert ha
      refine ⟨h_eq ▸ ha_int.add ih.1, ?_⟩
      rw [Finset.sum_insert ha, ha_eq, ih.2, ← integral_add ha_int ih.1]
      exact integral_congr_ae (Filter.Eventually.of_forall fun s ↦
        (Finset.sum_insert (f := fun j ↦ f j s) ha).symm)
  exact (hsum Finset.univ).2

end DistAssumptions

end Papers.arxiv_2511_19375
