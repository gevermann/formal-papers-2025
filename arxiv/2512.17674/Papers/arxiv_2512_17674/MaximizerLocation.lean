module
/- Source paper attribution (adapted work):
Title: On the supremum and its location of the standardized uniform empirical process
Authors: Dietmar Ferger
Source: arXiv:2512.17674 (v1), https://arxiv.org/abs/2512.17674
Copyright: Copyright (c) 2025 Dietmar Ferger
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2512_17674.OrderStatRepresentation

import TauCeti.Probability.Distributions.OrderStatistic.Joint

/-!
# Maximizer Location $\tau_n = X_{r:n}$, Almost-Sure Uniqueness, and Reflection Symmetry

This module formalizes the interior attainment set, earliest maximizer $\tau_n$, maximizing
order-statistic index $r$, deterministic identity $\tau_n = X_{r:n}$, almost-sure uniqueness, and
joint distributional symmetry $(\tau_n, V_n) \stackrel{\mathcal{D}}{=} (1 - \tau_n, V_n)$ from
Section 1 of Dietmar Ferger, *On the supremum and its location of the standardized uniform
empirical process* (`arXiv:2512.17674v1`).

## Main declarations

* `Papers.arxiv_2512_17674.stdUniformArgmaxSet`,
  `Papers.arxiv_2512_17674.stdUniformMaxOrderIdx`,
  `Papers.arxiv_2512_17674.stdUniformMaxLoc`: attainment set, earliest maximizing order-statistic
  index $r$, and earliest interior maximizer $\tau_n$.
* `Papers.arxiv_2512_17674.stdUniformMaxLoc_eq_orderStatistic_maxOrderIdx`,
  `Papers.arxiv_2512_17674.max_stdUniformEmpiricalProcess_leftLim_stdUniformMaxLoc`,
  `Papers.arxiv_2512_17674.measurable_stdUniformMaxOrderIdx`,
  `Papers.arxiv_2512_17674.measurable_stdUniformMaxLoc`: deterministic representation
  $\tau_n = X_{r:n}$, attainment $\max\{Q_n(\tau_n), Q_n(\tau_n-)\} = V_n$, and Borel
  measurability.
* `Papers.arxiv_2512_17674.ae_unique_stdUniformMaxOrderIdx`,
  `Papers.arxiv_2512_17674.ae_unique_stdUniformMaxLoc`,
  `Papers.arxiv_2512_17674.identDistrib_stdUniformMaxLoc_stdUniformEmpiricalSup_one_sub`:
  almost-sure uniqueness of $r$ and $\tau_n$ and joint reflection symmetry
  $(\tau_n, V_n) \stackrel{\mathcal{D}}{=} (1 - \tau_n, V_n)$.

## Source correspondence

From `MaximizerStandardizedEmpiricalProcess.tex`
(`arXiv:2512.17674v1`, Section 1):

* `\label{deftaun}` and display line 221: `Papers.arxiv_2512_17674.stdUniformArgmaxSet`,
  `Papers.arxiv_2512_17674.stdUniformArgmaxSet_nonempty`,
  `Papers.arxiv_2512_17674.isClosed_stdUniformArgmaxSet`,
  `Papers.arxiv_2512_17674.stdUniformMaxLoc`,
  `Papers.arxiv_2512_17674.stdUniformMaxLoc_mem_Ioo`,
  `Papers.arxiv_2512_17674.max_stdUniformEmpiricalProcess_leftLim_stdUniformMaxLoc`,
  `Papers.arxiv_2512_17674.stdUniformMaxLoc_le_of_mem`.
* `\label{indexr}`: `Papers.arxiv_2512_17674.stdUniformMaxOrderIdx`,
  `Papers.arxiv_2512_17674.stdUniformMaxLoc_eq_orderStatistic_maxOrderIdx`,
  `Papers.arxiv_2512_17674.measurable_stdUniformMaxOrderIdx`,
  `Papers.arxiv_2512_17674.measurable_stdUniformMaxLoc`.
* Prose line 200 and `\label{symmetric}`:
  `Papers.arxiv_2512_17674.ae_unique_stdUniformMaxOrderIdx`,
  `Papers.arxiv_2512_17674.ae_unique_stdUniformMaxLoc`,
  `Papers.arxiv_2512_17674.identDistrib_stdUniformMaxLoc_stdUniformEmpiricalSup_one_sub`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2512_17674

open Filter MeasureTheory Set TauCeti TauCeti.Probability ProbabilityTheory
open scoped ENNReal Finset Topology

/-! ### 1. Attainment set, maximizing index $r$, and earliest maximizer $\tau_n = X_{r:n}$ -/

section ArgmaxAndMaxLoc

/-- Interior attainment set $\{t \in (0, 1) \mid \max\{Q_n(t), Q_n(t-)\} = V_n\}$ of the
standardized uniform empirical process. -/
def stdUniformArgmaxSet (n : ℕ) (x : Fin n → ℝ) : Set ℝ :=
  {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧
    max (stdUniformEmpiricalProcess n x t) (stdUniformEmpiricalLeftLim n x t) =
      stdUniformEmpiricalSup n x}

lemma stdUniformArgmaxSet_def (n : ℕ) (x : Fin n → ℝ) :
    stdUniformArgmaxSet n x =
      {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧
        max (stdUniformEmpiricalProcess n x t) (stdUniformEmpiricalLeftLim n x t) =
          stdUniformEmpiricalSup n x} :=
  rfl

@[simp, grind =]
lemma mem_stdUniformArgmaxSet_iff {n : ℕ} {x : Fin n → ℝ} {t : ℝ} :
    t ∈ stdUniformArgmaxSet n x ↔
      t ∈ Set.Ioo (0 : ℝ) 1 ∧
        max (stdUniformEmpiricalProcess n x t) (stdUniformEmpiricalLeftLim n x t) =
          stdUniformEmpiricalSup n x :=
  Iff.rfl

/-- `stdUniformArgmaxSet n x` is contained in `(0, 1)`. -/
lemma stdUniformArgmaxSet_subset_Ioo (n : ℕ) (x : Fin n → ℝ) :
    stdUniformArgmaxSet n x ⊆ Set.Ioo (0 : ℝ) 1 :=
  fun _ ht ↦ ht.1

/-- Exact finite-sample description of `stdUniformArgmaxSet n x`: on `(0, 1)^n` (`0 < n`), a point
`t` belongs to `stdUniformArgmaxSet n x` if and only if `t = TauCeti.orderStatistic k x` for some
index `k : Fin n` achieving the maximum order-statistic score. -/
theorem mem_stdUniformArgmaxSet_iff_exists_orderStatistic {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) {t : ℝ} :
    t ∈ stdUniformArgmaxSet n x ↔
      ∃ k : Fin n,
        stdUniformOrderStatScore n x k =
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
            (stdUniformOrderStatScore n x) ∧
          TauCeti.orderStatistic k x = t := by
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  constructor
  · rintro ⟨ht, hmax⟩
    rw [stdUniformEmpiricalSup_eq_sup'_score hn hx] at hmax
    have hex : ∃ i : Fin n, x i = t := by
      by_contra hno
      push Not at hno
      have hlt := stdUniformEmpiricalProcess_lt_mul_sup'_of_forall_ne hn hx ht hno
      rw [stdUniformEmpiricalLeftLim_eq_process_of_forall_ne x hno, max_self] at hmax
      exact hlt.ne hmax
    obtain ⟨-, k, hk_val, hk_eq⟩ := max_process_leftLim_eq_tieBlock_max hn x ht hex
    exact ⟨k, mul_left_cancel₀ hsn_pos.ne' (hk_eq.symm.trans hmax), hk_val⟩
  · rintro ⟨k, hk_score, rfl⟩
    have hv : TauCeti.orderStatistic k x ∈ Set.Ioo (0 : ℝ) 1 := orderStatistic_mem_Ioo hx k
    have hex : ∃ i : Fin n, x i = TauCeti.orderStatistic k x :=
      ⟨Tuple.sort x k, (TauCeti.orderStatistic_def k x).symm⟩
    refine ⟨hv, le_antisymm ?_ ?_⟩
    · exact max_le (stdUniformEmpiricalProcess_le_stdUniformEmpiricalSup hn hx hv)
        (stdUniformEmpiricalLeftLim_le_stdUniformEmpiricalSup hn hx hv)
    · rw [stdUniformEmpiricalSup_eq_sup'_score hn hx, ← hk_score]
      exact (max_process_leftLim_eq_tieBlock_max hn x hv hex).1 k rfl

/-- On `(0, 1)^n` with `0 < n`, the attainment set `stdUniformArgmaxSet n x` is nonempty. -/
theorem stdUniformArgmaxSet_nonempty {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) :
    (stdUniformArgmaxSet n x).Nonempty := by
  have hfin_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' hfin_ne (stdUniformOrderStatScore n x)
  exact ⟨TauCeti.orderStatistic k x,
    (mem_stdUniformArgmaxSet_iff_exists_orderStatistic hn hx).mpr ⟨k, hk.symm, rfl⟩⟩

/-- On `(0, 1)^n` with `0 < n`, `stdUniformArgmaxSet n x` is finite. -/
theorem finite_stdUniformArgmaxSet {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) :
    (stdUniformArgmaxSet n x).Finite := by
  refine (Set.finite_range (fun k : Fin n ↦ TauCeti.orderStatistic k x)).subset fun t ht ↦ ?_
  obtain ⟨k, -, rfl⟩ := (mem_stdUniformArgmaxSet_iff_exists_orderStatistic hn hx).mp ht
  exact ⟨k, rfl⟩

/-- On `(0, 1)^n` with `0 < n`, `stdUniformArgmaxSet n x` is closed in `ℝ`. -/
theorem isClosed_stdUniformArgmaxSet {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) :
    IsClosed (stdUniformArgmaxSet n x) :=
  (finite_stdUniformArgmaxSet hn hx).isClosed

/-- Earliest maximizing order-statistic index `r : Fin n` (`0`-indexed, corresponding to the
$1$-indexed maximizing index `r` in $\{1, \dots, n\}$) achieving the maximum of
`stdUniformOrderStatScore n x`. -/
def stdUniformMaxOrderIdx {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) : Fin n :=
  @Fin.find n
    (fun k ↦ stdUniformOrderStatScore n x k =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (stdUniformOrderStatScore n x))
    (Classical.decPred _)
    (let ⟨k, _, hk⟩ :=
      Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
        (stdUniformOrderStatScore n x);
      ⟨k, hk.symm⟩)

lemma stdUniformMaxOrderIdx_def {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    stdUniformMaxOrderIdx hn x =
      @Fin.find n
        (fun k ↦ stdUniformOrderStatScore n x k =
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (stdUniformOrderStatScore n x))
        (Classical.decPred _)
        (let ⟨k, _, hk⟩ :=
          Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
            (stdUniformOrderStatScore n x);
          ⟨k, hk.symm⟩) :=
  rfl

/-- `stdUniformMaxOrderIdx hn x` achieves the maximum order-statistic score. -/
@[simp, grind =]
theorem stdUniformOrderStatScore_stdUniformMaxOrderIdx {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    stdUniformOrderStatScore n x (stdUniformMaxOrderIdx hn x) =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
        (stdUniformOrderStatScore n x) := by
  rw [stdUniformMaxOrderIdx_def]
  exact @Fin.find_spec n
    (fun k ↦ stdUniformOrderStatScore n x k =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (stdUniformOrderStatScore n x))
    (Classical.decPred _) _

/-- `stdUniformMaxOrderIdx hn x` is less than or equal to every maximizing index `k : Fin n`. -/
theorem stdUniformMaxOrderIdx_le {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} {k : Fin n}
    (hk : stdUniformOrderStatScore n x k =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
        (stdUniformOrderStatScore n x)) :
    stdUniformMaxOrderIdx hn x ≤ k := by
  rw [stdUniformMaxOrderIdx_def]
  exact @Fin.find_le_of_pos n _ (Classical.decPred _) _ k hk

/-- Every index strictly preceding `stdUniformMaxOrderIdx hn x` has strictly smaller score. -/
theorem stdUniformOrderStatScore_lt_of_lt_stdUniformMaxOrderIdx {n : ℕ} (hn : 0 < n)
    {x : Fin n → ℝ} {k : Fin n} (hk : k < stdUniformMaxOrderIdx hn x) :
    stdUniformOrderStatScore n x k <
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
        (stdUniformOrderStatScore n x) := by
  have hle := Finset.le_sup' (stdUniformOrderStatScore n x) (Finset.mem_univ k)
  rw [stdUniformMaxOrderIdx_def] at hk
  exact lt_of_le_of_ne hle (@Fin.find_min n _ (Classical.decPred _) _ k hk)

/-- Characterization of `stdUniformMaxOrderIdx hn x = k` as the unique earliest maximizer of
`stdUniformOrderStatScore n x`. -/
theorem stdUniformMaxOrderIdx_eq_iff {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} {k : Fin n} :
    stdUniformMaxOrderIdx hn x = k ↔
      stdUniformOrderStatScore n x k =
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
          (stdUniformOrderStatScore n x) ∧
      ∀ j < k, stdUniformOrderStatScore n x j <
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
          (stdUniformOrderStatScore n x) := by
  constructor
  · rintro rfl
    exact ⟨stdUniformOrderStatScore_stdUniformMaxOrderIdx hn x, fun j hj ↦
      stdUniformOrderStatScore_lt_of_lt_stdUniformMaxOrderIdx hn hj⟩
  · rintro ⟨hk, hlt⟩
    refine le_antisymm (stdUniformMaxOrderIdx_le hn hk) ?_
    by_contra! hgt
    exact (hlt _ hgt).ne (stdUniformOrderStatScore_stdUniformMaxOrderIdx hn x)

/-- Evaluation of `stdUniformEmpiricalSup` at the maximizing order-statistic index
`stdUniformMaxOrderIdx hn x`. -/
theorem stdUniformEmpiricalSup_eq_mul_score_maxOrderIdx {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) :
    stdUniformEmpiricalSup n x =
      √(n : ℝ) * stdUniformOrderStatScore n x (stdUniformMaxOrderIdx hn x) := by
  rw [stdUniformEmpiricalSup_eq_sup'_score hn hx, stdUniformOrderStatScore_stdUniformMaxOrderIdx]

/-- Earliest interior maximizing location $\tau_n$ of the standardized uniform empirical process:
$$\tau_n = \min \{t \in (0, 1) \mid \max\{Q_n(t), Q_n(t-)\} = V_n\},$$
guarded to `0` when `n = 0` or when any sample coordinate lies outside `(0, 1)`. -/
def stdUniformMaxLoc (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  if 0 < n ∧ ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1 then sInf (stdUniformArgmaxSet n x) else 0

lemma stdUniformMaxLoc_def (n : ℕ) (x : Fin n → ℝ) :
    stdUniformMaxLoc n x =
      if 0 < n ∧ ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1 then sInf (stdUniformArgmaxSet n x) else 0 :=
  rfl

@[simp, grind =]
lemma stdUniformMaxLoc_zero (x : Fin 0 → ℝ) : stdUniformMaxLoc 0 x = 0 := by
  simp [stdUniformMaxLoc_def]

/-- Evaluation of `stdUniformMaxLoc n x` on `(0, 1)^n` for `0 < n`. -/
lemma stdUniformMaxLoc_of_pos_of_mem_Ioo {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) :
    stdUniformMaxLoc n x = sInf (stdUniformArgmaxSet n x) := by
  simp [stdUniformMaxLoc_def, hn, hx]

/-- Evaluation of `stdUniformMaxLoc n x` off the open unit hypercube. -/
lemma stdUniformMaxLoc_of_not_mem_Ioo {n : ℕ} {x : Fin n → ℝ}
    (hx : ¬ ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) :
    stdUniformMaxLoc n x = 0 := by
  rw [stdUniformMaxLoc_def, ite_eq_right (fun h ↦ hx h.2)]

/-- On `(0, 1)^n` with `0 < n`, `TauCeti.orderStatistic (stdUniformMaxOrderIdx hn x) x` is the
least element of `stdUniformArgmaxSet n x`. -/
theorem isLeast_stdUniformArgmaxSet_orderStatistic_maxOrderIdx {n : ℕ} (hn : 0 < n)
    {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) :
    IsLeast (stdUniformArgmaxSet n x)
      (TauCeti.orderStatistic (stdUniformMaxOrderIdx hn x) x) := by
  refine ⟨(mem_stdUniformArgmaxSet_iff_exists_orderStatistic hn hx).mpr
    ⟨stdUniformMaxOrderIdx hn x, stdUniformOrderStatScore_stdUniformMaxOrderIdx hn x, rfl⟩, ?_⟩
  intro t ht
  obtain ⟨k, hk_score, rfl⟩ := (mem_stdUniformArgmaxSet_iff_exists_orderStatistic hn hx).mp ht
  exact monotone_orderStatistic x (stdUniformMaxOrderIdx_le hn hk_score)

/-- **Deterministic identity $\tau_n = X_{r:n}$**: for every `0 < n` and every `x : Fin n → ℝ` in
`(0, 1)` (even in the presence of ties), the earliest interior maximizer `stdUniformMaxLoc n x`
equals the order statistic at `stdUniformMaxOrderIdx hn x`. -/
theorem stdUniformMaxLoc_eq_orderStatistic_maxOrderIdx {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) :
    stdUniformMaxLoc n x = TauCeti.orderStatistic (stdUniformMaxOrderIdx hn x) x := by
  rw [stdUniformMaxLoc_of_pos_of_mem_Ioo hn hx]
  exact (isLeast_stdUniformArgmaxSet_orderStatistic_maxOrderIdx hn hx).csInf_eq

/-- On `(0, 1)^n` with `0 < n`, `stdUniformMaxLoc n x` belongs to `stdUniformArgmaxSet n x`. -/
theorem stdUniformMaxLoc_mem_stdUniformArgmaxSet {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) :
    stdUniformMaxLoc n x ∈ stdUniformArgmaxSet n x := by
  rw [stdUniformMaxLoc_eq_orderStatistic_maxOrderIdx hn hx]
  exact (isLeast_stdUniformArgmaxSet_orderStatistic_maxOrderIdx hn hx).1

/-- On `(0, 1)^n` with `0 < n`, `stdUniformMaxLoc n x ∈ (0, 1)`. -/
theorem stdUniformMaxLoc_mem_Ioo {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) :
    stdUniformMaxLoc n x ∈ Set.Ioo (0 : ℝ) 1 :=
  (stdUniformMaxLoc_mem_stdUniformArgmaxSet hn hx).1

/-- Attainment identity $\max\{Q_n(\tau_n), Q_n(\tau_n-)\} = V_n$ at `stdUniformMaxLoc n x` for
`0 < n` and `x ∈ (0, 1)^n`. -/
theorem max_stdUniformEmpiricalProcess_leftLim_stdUniformMaxLoc {n : ℕ} (hn : 0 < n)
    {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) :
    max (stdUniformEmpiricalProcess n x (stdUniformMaxLoc n x))
      (stdUniformEmpiricalLeftLim n x (stdUniformMaxLoc n x)) =
        stdUniformEmpiricalSup n x :=
  (stdUniformMaxLoc_mem_stdUniformArgmaxSet hn hx).2

/-- Minimality of `stdUniformMaxLoc n x`: for every `t ∈ stdUniformArgmaxSet n x`,
`stdUniformMaxLoc n x ≤ t`. -/
theorem stdUniformMaxLoc_le_of_mem {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) {t : ℝ} (ht : t ∈ stdUniformArgmaxSet n x) :
    stdUniformMaxLoc n x ≤ t := by
  rw [stdUniformMaxLoc_eq_orderStatistic_maxOrderIdx hn hx]
  exact (isLeast_stdUniformArgmaxSet_orderStatistic_maxOrderIdx hn hx).2 ht

/-- Borel measurability of the maximizing order-statistic index
`stdUniformMaxOrderIdx hn : (Fin n → ℝ) → Fin n`. -/
@[fun_prop]
theorem measurable_stdUniformMaxOrderIdx {n : ℕ} (hn : 0 < n) :
    Measurable (stdUniformMaxOrderIdx hn) := by
  have hfin_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  have hM : Measurable fun x : Fin n → ℝ ↦
      Finset.univ.sup' hfin_ne (stdUniformOrderStatScore n x) := by
    have hsup : ∀ (s : Finset (Fin n)) (hs : s.Nonempty),
        Measurable fun x : Fin n → ℝ ↦ s.sup' hs (stdUniformOrderStatScore n x) := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton k =>
        simp only [Finset.sup'_singleton]
        exact measurable_stdUniformOrderStatScore n k
      | cons k t hkt ht ih =>
        simp only [Finset.sup'_cons ht]
        exact (measurable_stdUniformOrderStatScore n k).max ih
    exact hsup Finset.univ hfin_ne
  refine measurable_to_countable' fun k ↦ ?_
  have hset : (stdUniformMaxOrderIdx hn) ⁻¹' {k} =
      {x : Fin n → ℝ | stdUniformOrderStatScore n x k =
        Finset.univ.sup' hfin_ne (stdUniformOrderStatScore n x)} ∩
      ⋂ (j : Fin n) (_ : j < k),
        {x : Fin n → ℝ | stdUniformOrderStatScore n x j <
          Finset.univ.sup' hfin_ne (stdUniformOrderStatScore n x)} := by
    ext x; simp [stdUniformMaxOrderIdx_eq_iff hn]
  rw [hset]
  exact (measurableSet_eq_fun (measurable_stdUniformOrderStatScore n k) hM).inter
    (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (measurable_stdUniformOrderStatScore n j) hM)

/-- Borel measurability of the interior maximizing location
`stdUniformMaxLoc n : (Fin n → ℝ) → ℝ` for every `n : ℕ`. -/
@[fun_prop]
theorem measurable_stdUniformMaxLoc (n : ℕ) : Measurable (stdUniformMaxLoc n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [funext stdUniformMaxLoc_zero]
    exact measurable_const
  · let A : Set (Fin n → ℝ) := {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1}
    have hA_eq : A = ⋂ i : Fin n, (fun x : Fin n → ℝ ↦ x i) ⁻¹' Set.Ioo (0 : ℝ) 1 := by
      ext x; simp [A]
    have hA : MeasurableSet A := by
      rw [hA_eq]
      exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i) measurableSet_Ioo
    have hind : stdUniformMaxLoc n =
        A.indicator (fun x ↦ ∑ k : Fin n,
          ((stdUniformMaxOrderIdx hn) ⁻¹' {k}).indicator (TauCeti.orderStatistic k) x) := by
      ext x
      by_cases hx : x ∈ A
      · rw [Set.indicator_of_mem hx, stdUniformMaxLoc_eq_orderStatistic_maxOrderIdx hn hx,
          Finset.sum_eq_single (stdUniformMaxOrderIdx hn x)]
        · simp
        · intro k _ hk
          exact Set.indicator_of_notMem (by simpa [eq_comm] using hk) _
        · simp
      · rw [Set.indicator_of_notMem hx, stdUniformMaxLoc_of_not_mem_Ioo hx]
    rw [hind]
    refine Measurable.indicator (Finset.measurable_sum Finset.univ fun k _ ↦ ?_) hA
    exact (TauCeti.measurable_orderStatistic k).indicator
      ((measurable_stdUniformMaxOrderIdx hn) (measurableSet_singleton k))

/-- For strictly ordered order statistics (`StrictMono (fun k ↦ TauCeti.orderStatistic k x)`), the
empirical CDF evaluated at the $k$-th order statistic equals $(k + 1) / n$. -/
theorem empiricalCdfOfFintype_orderStatistic_of_strictMono {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hstrict : StrictMono fun k : Fin n ↦ TauCeti.orderStatistic k x) (k : Fin n) :
    @empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x (TauCeti.orderStatistic k x) =
      (((k : ℕ) + 1 : ℝ) / (n : ℝ)) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [empiricalCdfOfFintype_apply, Fintype.card_fin, sum_indicator_Iic_eq_card, inv_mul_eq_div]
  congr 1
  have hcard : #{i : Fin n | x i ≤ TauCeti.orderStatistic k x} = (k : ℕ) + 1 := by
    have hgt : ¬ ((k : ℕ) + 1 < #{i : Fin n | x i ≤ TauCeti.orderStatistic k x}) := by
      intro hlt
      have hk1_lt_n : (k : ℕ) + 1 < n :=
        lt_of_lt_of_le hlt ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
      let k' : Fin n := ⟨(k : ℕ) + 1, hk1_lt_n⟩
      have hle : TauCeti.orderStatistic k' x ≤ TauCeti.orderStatistic k x :=
        (TauCeti.orderStatistic_le_iff k' x _).mpr hlt
      exact not_lt_of_ge hle (hstrict (show k < k' by change (k : ℕ) < (k : ℕ) + 1; omega))
    have hge : (k : ℕ) < #{i : Fin n | x i ≤ TauCeti.orderStatistic k x} :=
      (TauCeti.orderStatistic_le_iff k x _).mp le_rfl
    omega
  rw [hcard]
  push_cast
  rfl

end ArgmaxAndMaxLoc

/-! ### 2. Almost-sure uniqueness and joint reflection symmetry -/

section UniquenessAndSymmetry

private def pointScore (n : ℕ) (k : Fin n) (u : ℝ) : ℝ :=
  max (((((k : ℕ) : ℝ) + 1) / (n : ℝ) - u) / √(u * (1 - u)))
    ((u - ((k : ℕ) : ℝ) / (n : ℝ)) / √(u * (1 - u)))

private lemma measurable_pointScore (n : ℕ) (k : Fin n) : Measurable (pointScore n k) := by
  unfold pointScore; fun_prop

private lemma stdUniformOrderStatScore_eq_pointScore (n : ℕ) (x : Fin n → ℝ) (k : Fin n) :
    stdUniformOrderStatScore n x k = pointScore n k (TauCeti.orderStatistic k x) :=
  rfl

private lemma subsingleton_pointScore_level_pos {n : ℕ} (k : Fin n) (c : ℝ) :
    {u : ℝ | u ∈ Set.Ioo (0 : ℝ) 1 ∧
      ((((k : ℕ) : ℝ) + 1) / (n : ℝ) - u) / √(u * (1 - u)) = c}.Subsingleton := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)
  have ha_mem : (((k : ℕ) : ℝ) + 1) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast k.isLt)⟩
  exact fun _ hu₁ _ hu₂ ↦
    (strictAntiOn_weightedDev ha_mem).injOn hu₁.1 hu₂.1 (hu₁.2.trans hu₂.2.symm)

private lemma subsingleton_pointScore_level_neg {n : ℕ} (k : Fin n) (c : ℝ) :
    {u : ℝ | u ∈ Set.Ioo (0 : ℝ) 1 ∧
      (u - ((k : ℕ) : ℝ) / (n : ℝ)) / √(u * (1 - u)) = c}.Subsingleton := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)
  have hb_mem : ((k : ℕ) : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast k.isLt.le)⟩
  intro u₁ hu₁ u₂ hu₂
  have hw₁ : weightedDev (((k : ℕ) : ℝ) / (n : ℝ)) u₁ = -c := by
    rw [weightedDev_def, ← neg_sub u₁, neg_div, hu₁.2]
  have hw₂ : weightedDev (((k : ℕ) : ℝ) / (n : ℝ)) u₂ = -c := by
    rw [weightedDev_def, ← neg_sub u₂, neg_div, hu₂.2]
  exact (strictAntiOn_weightedDev hb_mem).injOn hu₁.1 hu₂.1 (hw₁.trans hw₂.symm)

private lemma uniformMeasure_zero_one_pointScore_eq_zero {n : ℕ} (k : Fin n) (c : ℝ) :
    uniformMeasure 0 1 {u : ℝ | u ∈ Set.Ioo (0 : ℝ) 1 ∧ pointScore n k u = c} = 0 := by
  let _ : NullSingletonClass (uniformMeasure 0 1) := by
    rw [uniformMeasure_eq_withDensity]; infer_instance
  have hsub : {u : ℝ | u ∈ Set.Ioo (0 : ℝ) 1 ∧ pointScore n k u = c} ⊆
      {u : ℝ | u ∈ Set.Ioo (0 : ℝ) 1 ∧
        ((((k : ℕ) : ℝ) + 1) / (n : ℝ) - u) / √(u * (1 - u)) = c} ∪
      {u : ℝ | u ∈ Set.Ioo (0 : ℝ) 1 ∧
        (u - ((k : ℕ) : ℝ) / (n : ℝ)) / √(u * (1 - u)) = c} := by
    rintro u ⟨hu, hsc⟩
    rw [pointScore] at hsc
    rcases max_choice
      (((((k : ℕ) : ℝ) + 1) / (n : ℝ) - u) / √(u * (1 - u)))
      ((u - ((k : ℕ) : ℝ) / (n : ℝ)) / √(u * (1 - u))) with h | h
    · exact Or.inl ⟨hu, h.symm.trans hsc⟩
    · exact Or.inr ⟨hu, h.symm.trans hsc⟩
  exact measure_mono_null hsub (measure_union_null
    ((subsingleton_pointScore_level_pos k c).measure_zero _)
    ((subsingleton_pointScore_level_neg k c).measure_zero _))

lemma ae_mem_Ioo_uniformMeasure :
    ∀ᵐ u ∂uniformMeasure (0 : ℝ) 1, u ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 : uniformMeasure (0 : ℝ) 1 {1} = 0 := by
    rw [uniformMeasure_apply, Set.singleton_inter_of_mem (by simp)]; simp
  filter_upwards [ae_mem_Ioc_uniformMeasure (a := (0 : ℝ)) (b := 1),
    (ae_iff.mpr (by simpa using h1) : ∀ᵐ u ∂uniformMeasure (0 : ℝ) 1, u ≠ 1)] with u hu hne
  exact ⟨hu.1, lt_of_le_of_ne hu.2 hne⟩

private lemma ae_pi_pointScore_ne (n : ℕ) :
    ∀ᵐ y ∂(Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1),
      (∀ k : Fin n, y k ∈ Set.Ioo (0 : ℝ) 1) ∧
        ∀ k₁ k₂ : Fin n, k₁ ≠ k₂ → pointScore n k₁ (y k₁) ≠ pointScore n k₂ (y k₂) := by
  let μ_pi : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1
  have hae_Ioo : ∀ᵐ y ∂μ_pi, ∀ k : Fin n, y k ∈ Set.Ioo (0 : ℝ) 1 :=
    ae_all_iff.mpr fun k ↦
      (measurePreserving_eval (fun _ : Fin n ↦ uniformMeasure 0 1) k).quasiMeasurePreserving.ae
        ae_mem_Ioo_uniformMeasure
  have hae_pair : ∀ᵐ y ∂μ_pi, ∀ k₁ k₂ : Fin n, k₁ ≠ k₂ →
      pointScore n k₁ (y k₁) ≠ pointScore n k₂ (y k₂) := by
    refine ae_all_iff.mpr fun k₁ ↦ ae_all_iff.mpr fun k₂ ↦ ?_
    by_cases hk : k₁ = k₂
    · exact Filter.Eventually.of_forall fun _ h ↦ (h hk).elim
    · let E : Set (ℝ × ℝ) :=
          (Prod.fst ⁻¹' Set.Ioo (0 : ℝ) 1 ∩ Prod.snd ⁻¹' Set.Ioo (0 : ℝ) 1) ∩
            {p : ℝ × ℝ | pointScore n k₁ p.1 = pointScore n k₂ p.2}
      have hE_meas : MeasurableSet E :=
        ((measurable_fst measurableSet_Ioo).inter (measurable_snd measurableSet_Ioo)).inter
          (measurableSet_eq_fun ((measurable_pointScore n k₁).comp measurable_fst)
            ((measurable_pointScore n k₂).comp measurable_snd))
      have hpair_meas : Measurable fun y : Fin n → ℝ ↦ (y k₁, y k₂) :=
        (measurable_pi_apply k₁).prodMk (measurable_pi_apply k₂)
      have hmap_prod : μ_pi.map (fun y : Fin n → ℝ ↦ (y k₁, y k₂)) =
          (uniformMeasure 0 1).prod (uniformMeasure 0 1) := by
        simpa only [μ_pi, Measure.infinitePi_eq_pi] using
          Measure.infinitePi_map_eval_prod (P := fun _ : Fin n ↦ uniformMeasure 0 1) hk
      have hslice : ∀ u₁ : ℝ, uniformMeasure 0 1 (Prod.mk u₁ ⁻¹' E) = 0 := fun u₁ ↦ by
        by_cases hu₁ : u₁ ∈ Set.Ioo (0 : ℝ) 1
        · have hpre : Prod.mk u₁ ⁻¹' E =
              {u₂ : ℝ | u₂ ∈ Set.Ioo (0 : ℝ) 1 ∧ pointScore n k₂ u₂ = pointScore n k₁ u₁} := by
            ext u₂
            simp only [E, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, hu₁, true_and,
              eq_comm]
          rw [hpre]
          exact uniformMeasure_zero_one_pointScore_eq_zero k₂ (pointScore n k₁ u₁)
        · have hpre : Prod.mk u₁ ⁻¹' E = ∅ := by
            ext u₂
            simp only [E, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, hu₁, false_and,
              Set.mem_empty_iff_false]
          simp [hpre]
      have hE_zero : ((uniformMeasure 0 1).prod (uniformMeasure 0 1)) E = 0 := by
        rw [Measure.prod_apply hE_meas]; simp [hslice]
      have hae_ne : ∀ᵐ y ∂μ_pi, y k₁ ∈ Set.Ioo (0 : ℝ) 1 → y k₂ ∈ Set.Ioo (0 : ℝ) 1 →
          pointScore n k₁ (y k₁) ≠ pointScore n k₂ (y k₂) := by
        rw [ae_iff]
        have hsub : {y : Fin n → ℝ | ¬ (y k₁ ∈ Set.Ioo (0 : ℝ) 1 → y k₂ ∈ Set.Ioo (0 : ℝ) 1 →
            pointScore n k₁ (y k₁) ≠ pointScore n k₂ (y k₂))} =
            (fun y : Fin n → ℝ ↦ (y k₁, y k₂)) ⁻¹' E := by
          ext y; simp only [E, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
        rw [hsub, ← Measure.map_apply hpair_meas hE_meas, hmap_prod]
        exact hE_zero
      filter_upwards [hae_Ioo, hae_ne] with y hy hne _
      exact hne (hy k₁) (hy k₂)
  exact hae_Ioo.and hae_pair

lemma ae_strictMono_and_score_ne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X : Fin n → Ω → ℝ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (uniformMeasure 0 1) P) :
    ∀ᵐ ω ∂P,
      (∀ i : Fin n, X i ω ∈ Set.Ioo (0 : ℝ) 1) ∧
      StrictMono (fun k : Fin n ↦ TauCeti.orderStatistic k (fun i ↦ X i ω)) ∧
      ∀ k₁ k₂ : Fin n, k₁ ≠ k₂ →
        stdUniformOrderStatScore n (fun i ↦ X i ω) k₁ ≠
          stdUniformOrderStatScore n (fun i ↦ X i ω) k₂ := by
  let μ_pi : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1
  let S : (Fin n → ℝ) → (Fin n → ℝ) := fun x k ↦ TauCeti.orderStatistic k x
  have hS_meas : Measurable S := by fun_prop
  have hSort : HasLaw (fun ω k ↦ TauCeti.orderStatistic k (fun i ↦ X i ω)) (μ_pi.map S) P :=
    (hasLaw_map hS_meas.aemeasurable).comp (hX_indep.hasLaw_pi hX_law)
  let _ : NullSingletonClass (uniformMeasure 0 1) := by
    rw [uniformMeasure_eq_withDensity]; infer_instance
  have hmap_S : μ_pi.map S = n.factorial • μ_pi.restrict {y : Fin n → ℝ | StrictMono y} :=
    map_orderStatistics_pi
  let G : Set (Fin n → ℝ) :=
    {y : Fin n → ℝ | StrictMono y} ∩
      ((⋂ k : Fin n, (fun y : Fin n → ℝ ↦ y k) ⁻¹' Set.Ioo (0 : ℝ) 1) ∩
        ⋂ (k₁ : Fin n) (k₂ : Fin n) (_ : k₁ ≠ k₂),
          {y : Fin n → ℝ | pointScore n k₁ (y k₁) = pointScore n k₂ (y k₂)}ᶜ)
  have hG_meas : MeasurableSet G := by
    refine measurableSet_setOf_strictMono.inter
      ((MeasurableSet.iInter fun k ↦ (measurable_pi_apply k) measurableSet_Ioo).inter ?_)
    exact MeasurableSet.iInter fun k₁ ↦ MeasurableSet.iInter fun k₂ ↦
      MeasurableSet.iInter fun _ ↦ (measurableSet_eq_fun
        ((measurable_pointScore n k₁).comp (measurable_pi_apply k₁))
        ((measurable_pointScore n k₂).comp (measurable_pi_apply k₂))).compl
  have hae_G_sort : ∀ᵐ y ∂(μ_pi.map S), y ∈ G := by
    rw [hmap_S]
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [ae_restrict_mem measurableSet_setOf_strictMono,
      ae_restrict_of_ae (ae_pi_pointScore_ne n)] with y hsm hpi
    refine ⟨hsm, Set.mem_iInter.mpr hpi.1, ?_⟩
    exact Set.mem_iInter.mpr fun k₁ ↦ Set.mem_iInter.mpr fun k₂ ↦
      Set.mem_iInter.mpr fun hk ↦ hpi.2 k₁ k₂ hk
  have hae_ω : ∀ᵐ ω ∂P, (fun k : Fin n ↦ TauCeti.orderStatistic k (fun i ↦ X i ω)) ∈ G := by
    rw [ae_iff]
    change P ((fun ω k ↦ TauCeti.orderStatistic k (fun i ↦ X i ω)) ⁻¹' Gᶜ) = 0
    rw [← Measure.map_apply_of_aemeasurable hSort.aemeasurable hG_meas.compl, hSort.map_eq]
    exact ae_iff.mp hae_G_sort
  filter_upwards [hae_ω] with ω hω
  refine ⟨fun i ↦ ?_, hω.1, fun k₁ k₂ hk ↦ ?_⟩
  · have h_eq : X i ω = TauCeti.orderStatistic ((Tuple.sort (fun j ↦ X j ω)).symm i)
        (fun j ↦ X j ω) := by simp [TauCeti.orderStatistic_def]
    rw [h_eq]; exact Set.mem_iInter.mp hω.2.1 _
  · have hmem := Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hω.2.2 k₁) k₂) hk
    rw [stdUniformOrderStatScore_eq_pointScore, stdUniformOrderStatScore_eq_pointScore]
    exact hmem

/-- **Almost-sure uniqueness of the maximizing order-statistic index $r$**: for mutually
independent $\mathrm{Uniform}(0, 1)$ random variables $X_0, \dots, X_{n - 1}$ (`0 < n`), $P$-almost
surely `stdUniformMaxOrderIdx hn (fun i ↦ X i ω)` is the unique index `k : Fin n` attaining the
maximum of `stdUniformOrderStatScore n (fun i ↦ X i ω)`. -/
theorem ae_unique_stdUniformMaxOrderIdx {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    (hn : 0 < n) {X : Fin n → Ω → ℝ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (uniformMeasure 0 1) P) :
    ∀ᵐ ω ∂P, ∀ k : Fin n,
      stdUniformOrderStatScore n (fun i ↦ X i ω) k =
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
          (stdUniformOrderStatScore n (fun i ↦ X i ω)) ↔
        k = stdUniformMaxOrderIdx hn (fun i ↦ X i ω) := by
  filter_upwards [ae_strictMono_and_score_ne hX_indep hX_law] with ω hω k
  constructor
  · intro hk
    by_contra hne
    exact hω.2.2 k (stdUniformMaxOrderIdx hn (fun i ↦ X i ω)) hne
      (hk.trans (stdUniformOrderStatScore_stdUniformMaxOrderIdx hn (fun i ↦ X i ω)).symm)
  · rintro rfl
    exact stdUniformOrderStatScore_stdUniformMaxOrderIdx hn (fun i ↦ X i ω)

/-- **Almost-sure uniqueness of the maximizing location $\tau_n$**: for mutually independent
$\mathrm{Uniform}(0, 1)$ random variables $X_0, \dots, X_{n - 1}$ (`0 < n`), $P$-almost surely the
attainment set `stdUniformArgmaxSet n (fun i ↦ X i ω)` equals the singleton
`{stdUniformMaxLoc n (fun i ↦ X i ω)}`. -/
theorem ae_unique_stdUniformMaxLoc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    (hn : 0 < n) {X : Fin n → Ω → ℝ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (uniformMeasure 0 1) P) :
    ∀ᵐ ω ∂P,
      stdUniformArgmaxSet n (fun i ↦ X i ω) =
        {stdUniformMaxLoc n (fun i ↦ X i ω)} := by
  filter_upwards [ae_strictMono_and_score_ne hX_indep hX_law] with ω hω
  ext t
  rw [mem_stdUniformArgmaxSet_iff_exists_orderStatistic hn hω.1, Set.mem_singleton_iff,
    stdUniformMaxLoc_eq_orderStatistic_maxOrderIdx hn hω.1]
  constructor
  · rintro ⟨k, hk_score, rfl⟩
    have hkr : k = stdUniformMaxOrderIdx hn (fun i ↦ X i ω) := by
      by_contra hne
      exact hω.2.2 k (stdUniformMaxOrderIdx hn (fun i ↦ X i ω)) hne
        (hk_score.trans (stdUniformOrderStatScore_stdUniformMaxOrderIdx hn (fun i ↦ X i ω)).symm)
    rw [hkr]
  · rintro rfl
    exact ⟨stdUniformMaxOrderIdx hn (fun i ↦ X i ω),
      stdUniformOrderStatScore_stdUniformMaxOrderIdx hn (fun i ↦ X i ω), rfl⟩

/-- Almost surely under mutually independent $\mathrm{Uniform}(0, 1)$ marginals (`0 < n`),
`stdUniformMaxLoc n (fun i ↦ X i ω)` lies in `(0, 1)`. -/
theorem ae_stdUniformMaxLoc_mem_Ioo {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    (hn : 0 < n) {X : Fin n → Ω → ℝ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (uniformMeasure 0 1) P) :
    ∀ᵐ ω ∂P, stdUniformMaxLoc n (fun i ↦ X i ω) ∈ Set.Ioo (0 : ℝ) 1 := by
  filter_upwards [ae_strictMono_and_score_ne hX_indep hX_law] with ω hω
  exact stdUniformMaxLoc_mem_Ioo hn hω.1

/-- Almost surely under mutually independent $\mathrm{Uniform}(0, 1)$ marginals (`0 < n`), the
empirical CDF evaluated at `stdUniformMaxLoc n (fun i ↦ X i ω)` equals
`((stdUniformMaxOrderIdx hn (fun i ↦ X i ω) : ℕ) + 1) / n`. -/
theorem ae_empiricalCdfOfFintype_stdUniformMaxLoc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (uniformMeasure 0 1) P) :
    ∀ᵐ ω ∂P,
      @empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ (fun i ↦ X i ω)
        (stdUniformMaxLoc n (fun i ↦ X i ω)) =
        (((stdUniformMaxOrderIdx hn (fun i ↦ X i ω) : ℕ) + 1 : ℝ) / (n : ℝ)) := by
  filter_upwards [ae_strictMono_and_score_ne hX_indep hX_law] with ω hω
  rw [stdUniformMaxLoc_eq_orderStatistic_maxOrderIdx hn hω.1]
  exact empiricalCdfOfFintype_orderStatistic_of_strictMono hn hω.2.1 _

lemma map_one_sub_uniformMeasure_zero_one :
    (uniformMeasure 0 1).map (fun u : ℝ ↦ 1 - u) = uniformMeasure 0 1 := by
  have hmeas : Measurable (fun u : ℝ ↦ 1 - u) := by fun_prop
  have h01 : uniformMeasure 0 1 = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
    rw [uniformMeasure_eq_smul]; norm_num
    exact restrict_Ioo_eq_restrict_Ioc.symm
  have hpre : (fun u : ℝ ↦ 1 - u) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext u
    simp only [Set.mem_preimage, Set.mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [h01]
  nth_rw 1 [← hpre]
  rw [← Measure.restrict_map hmeas measurableSet_Ioo,
    (volume.measurePreserving_sub_left (1 : ℝ)).map_eq]

/-- Deterministic reflection identity `stdUniformMaxLoc n (fun i ↦ 1 - x i) =
1 - stdUniformMaxLoc n x` whenever all sample coordinates lie in `(0, 1)` and all order-statistic
scores are pairwise distinct. -/
theorem stdUniformMaxLoc_one_sub_of_score_ne {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1)
    (hpair : ∀ k₁ k₂ : Fin n, k₁ ≠ k₂ →
      stdUniformOrderStatScore n x k₁ ≠ stdUniformOrderStatScore n x k₂) :
    stdUniformMaxLoc n (fun i ↦ 1 - x i) = 1 - stdUniformMaxLoc n x := by
  have hx' : ∀ i, 1 - x i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦
    ⟨sub_pos.mpr (hx i).2, sub_lt_self 1 (hx i).1⟩
  have hfin_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  have hsup_eq : Finset.univ.sup' hfin_ne (stdUniformOrderStatScore n (fun i ↦ 1 - x i)) =
      Finset.univ.sup' hfin_ne (stdUniformOrderStatScore n x) := by
    have hmul := (stdUniformEmpiricalSup_eq_sup'_score hn hx').symm.trans
      ((stdUniformEmpiricalSup_one_sub n x).trans (stdUniformEmpiricalSup_eq_sup'_score hn hx))
    exact mul_left_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne' hmul
  set r := stdUniformMaxOrderIdx hn x
  have hidx_rev : stdUniformMaxOrderIdx hn (fun i ↦ 1 - x i) = r.rev := by
    rw [stdUniformMaxOrderIdx_eq_iff hn, hsup_eq]
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [stdUniformOrderStatScore_one_sub, Fin.rev_rev]
      exact stdUniformOrderStatScore_stdUniformMaxOrderIdx hn x
    · rw [stdUniformOrderStatScore_one_sub]
      have hj_ne : j.rev ≠ r := fun heq ↦ hj.ne (by rw [← heq, Fin.rev_rev])
      exact lt_of_le_of_ne
        (Finset.le_sup' (stdUniformOrderStatScore n x) (Finset.mem_univ j.rev))
        (hpair j.rev r hj_ne |>.trans_eq (stdUniformOrderStatScore_stdUniformMaxOrderIdx hn x))
  rw [stdUniformMaxLoc_eq_orderStatistic_maxOrderIdx hn hx', hidx_rev, orderStatistic_one_sub,
    Fin.rev_rev, stdUniformMaxLoc_eq_orderStatistic_maxOrderIdx hn hx]

/-- **Joint reflection symmetry $(\tau_n, V_n) \stackrel{\mathcal{D}}{=} (1 - \tau_n, V_n)$**:
for mutually independent $\mathrm{Uniform}(0, 1)$ random variables $X_0, \dots, X_{n - 1}$
(`0 < n`), the pair `(stdUniformMaxLoc n (X ω), stdUniformEmpiricalSup n (X ω))` has the same joint
distribution as `(1 - stdUniformMaxLoc n (X ω), stdUniformEmpiricalSup n (X ω))`. -/
theorem identDistrib_stdUniformMaxLoc_stdUniformEmpiricalSup_one_sub {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ}
    (hX_indep : iIndepFun X P) (hX_law : ∀ i, HasLaw (X i) (uniformMeasure 0 1) P) :
    IdentDistrib
      (fun ω ↦ (stdUniformMaxLoc n (fun i ↦ X i ω),
        stdUniformEmpiricalSup n (fun i ↦ X i ω)))
      (fun ω ↦ (1 - stdUniformMaxLoc n (fun i ↦ X i ω),
        stdUniformEmpiricalSup n (fun i ↦ X i ω)))
      P P := by
  let μ_pi : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1
  have hVec : HasLaw (fun ω i ↦ X i ω) μ_pi P := hX_indep.hasLaw_pi hX_law
  have hrev_meas : Measurable (fun u : ℝ ↦ 1 - u) := by fun_prop
  have hX'_indep : iIndepFun (fun i ω ↦ 1 - X i ω) P :=
    hX_indep.comp (fun _ u ↦ 1 - u) (fun _ ↦ hrev_meas)
  have hX'_law : ∀ i, HasLaw (fun ω ↦ 1 - X i ω) (uniformMeasure 0 1) P := fun i ↦ by
    refine ⟨hrev_meas.comp_aemeasurable (hX_law i).aemeasurable, ?_⟩
    rw [← Function.comp_def, ← AEMeasurable.map_map_of_aemeasurable hrev_meas.aemeasurable
      (hX_law i).aemeasurable, (hX_law i).map_eq, map_one_sub_uniformMeasure_zero_one]
  have hVec' : HasLaw (fun ω i ↦ 1 - X i ω) μ_pi P := hX'_indep.hasLaw_pi hX'_law
  have hid_vec : IdentDistrib (fun ω i ↦ X i ω) (fun ω i ↦ 1 - X i ω) P P :=
    ⟨hVec.aemeasurable, hVec'.aemeasurable, hVec.map_eq.trans hVec'.map_eq.symm⟩
  let F : (Fin n → ℝ) → ℝ × ℝ := fun x ↦ (stdUniformMaxLoc n x, stdUniformEmpiricalSup n x)
  have hF_meas : Measurable F :=
    (measurable_stdUniformMaxLoc n).prodMk (measurable_stdUniformEmpiricalSup n)
  have hid_F : IdentDistrib (fun ω ↦ F (fun i ↦ X i ω)) (fun ω ↦ F (fun i ↦ 1 - X i ω)) P P :=
    hid_vec.comp hF_meas
  refine hid_F.trans (IdentDistrib.of_ae_eq hid_F.aemeasurable_snd ?_)
  filter_upwards [ae_strictMono_and_score_ne hX_indep hX_law] with ω hω
  dsimp only [F]
  rw [stdUniformMaxLoc_one_sub_of_score_ne hn hω.1 hω.2.2, stdUniformEmpiricalSup_one_sub]

end UniquenessAndSymmetry

end Papers.arxiv_2512_17674
