module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuangyi Chen, Ashish Khisti, "Black-Box
   Detection of LLM-Generated Text Using Generalized Jensen-Shannon Divergence",
   arXiv:2510.07500 (v1), https://arxiv.org/abs/2510.07500. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# SurpMark Core Definitions, Generalized Jensen–Shannon Divergence, and Markov Order Gap

Core mathematical definitions and foundational identities for `arXiv:2510.07500v1`
(*Black-Box Detection of LLM-Generated Text Using Generalized Jensen-Shannon Divergence*):

## Main declarations

* Empirical first-order transition counts and plug-in estimators:
  `transitionVisitCount`, `transitionPairCount`, `empStateFreq`, `empPairFreq`,
  `empTransitionMatrix`, with row-sum, nonnegativity, and joint-to-conditional identities.
* Interval quantizers on `ℝ`: `intervalQuantizer`, `intervalBin`, measurable partition lemmas,
  and explicit half-open interval characterization for strictly increasing thresholds.
* Generalized Jensen–Shannon divergence (both Section 2 normalized `gjsDiv` and unnormalized
  `gjsUnnorm`), generator `fJS`, perspective `gjsPerspective`, row-aggregated Markov divergences
  (`markovFDiv`, `markovGJS`, `markovGJSUnnorm`), and bridge `discreteKLDiv_eq_toReal_klDiv`.
* SurpMark score `deltaGJS`, unnormalized variant `deltaGJSUnnorm`, decision rule
  `surpMarkDecision`, and offline/online algorithms (`surpmarkOffline`, `surpmarkOnline`).
* Gray's Markov approximation gap (`gray_markov_order_gap`, `gray_second_order_surprisal_gap`,
  and finite-sample plug-in cross-entropy reduction `empiricalCondMutualInfoBase2_eq_sub`).

## Source correspondence

* `example_paper.tex`:
  - Section 2 (`\label{sec:metho}`, `\label{eq:counts}`, GJS, `\Delta\mathrm{GJS}_n`, `\Omega`).
  - Section 3.1 (`\label{sec:theoretical-Justification-fo-Markov}`).
  - Appendix A (`\label{alg:surpmark-offline}`, `\label{alg:surpmark-online}`).
  - Appendix B.2 (`\label{sec:theo-justification}`).
  - Appendix D.2 (`\label{lem:quant-stationary}` setup, `f_{JS}^w`).
* Line 1356 writes $\alpha$ instead of $w = \alpha / (1 + \alpha)$ in the formula for $f_{JS}^w(t)$;
  formalized cleanly with $w = \alpha / (1 + \alpha)$. Section 2 normalizes GJS by
  $(1 + \alpha)^{-1}$, whereas Proposition 3.4 and Theorem D.14 use the $(1 + \alpha)$-scaled
  variant; both are exposed explicitly and bridged by `gjsUnnorm_eq_one_add_mul_gjsDiv`.
-/

public section

open Filter Finset InformationTheory MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2510_07500

section EmpiricalTransitions

variable {k N : ℕ}

/-- Empirical number of state occurrences of `s : Fin k` among transition start times
`0, ..., N - 1` of a length-`(N + 1)` discretized state trajectory `a : Fin (N + 1) → Fin k`. -/
def transitionVisitCount (a : Fin (N + 1) → Fin k) (s : Fin k) : ℕ :=
  ∑ t : Fin N, if a t.castSucc = s then 1 else 0

theorem transitionVisitCount_def (a : Fin (N + 1) → Fin k) (s : Fin k) :
    transitionVisitCount a s = ∑ t : Fin N, if a t.castSucc = s then 1 else 0 := by rfl

/-- Empirical number of directed transitions `s → s'` in `a : Fin (N + 1) → Fin k`. -/
def transitionPairCount (a : Fin (N + 1) → Fin k) (s s' : Fin k) : ℕ :=
  ∑ t : Fin N, if a t.castSucc = s ∧ a t.succ = s' then 1 else 0

theorem transitionPairCount_def (a : Fin (N + 1) → Fin k) (s s' : Fin k) :
    transitionPairCount a s s' =
      ∑ t : Fin N, if a t.castSucc = s ∧ a t.succ = s' then 1 else 0 := by rfl

/-- Pair counts are bounded above by the corresponding source-state visit count. -/
theorem transitionPairCount_le_transitionVisitCount (a : Fin (N + 1) → Fin k) (s s' : Fin k) :
    transitionPairCount a s s' ≤ transitionVisitCount a s := by
  rw [transitionPairCount_def, transitionVisitCount_def]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd h1.1 h2
  · exact Nat.zero_le _
  · exact le_rfl

/-- Summing outgoing pair counts over target states `s'` equals `transitionVisitCount a s`. -/
@[simp]
theorem sum_transitionPairCount_eq_transitionVisitCount (a : Fin (N + 1) → Fin k) (s : Fin k) :
    ∑ s' : Fin k, transitionPairCount a s s' = transitionVisitCount a s := by
  simp only [transitionPairCount_def, transitionVisitCount_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases h : a t.castSucc = s
  · simp [h]
  · simp [h]

/-- Summing `transitionVisitCount a s` over all states `s` equals the total number of transitions
`N`. -/
@[simp]
theorem sum_transitionVisitCount_eq (a : Fin (N + 1) → Fin k) :
    ∑ s : Fin k, transitionVisitCount a s = N := by
  simp only [transitionVisitCount_def]
  rw [Finset.sum_comm]
  simp

/-- Summing all pair counts over `(s, s')` equals `N`. -/
theorem sum_transitionPairCount_eq (a : Fin (N + 1) → Fin k) :
    ∑ s : Fin k, ∑ s' : Fin k, transitionPairCount a s s' = N := by
  simp_rw [sum_transitionPairCount_eq_transitionVisitCount, sum_transitionVisitCount_eq]

/-- Empirical state frequency `N(s) / N`. -/
noncomputable def empStateFreq (a : Fin (N + 1) → Fin k) (s : Fin k) : ℝ :=
  (transitionVisitCount a s : ℝ) / (N : ℝ)

theorem empStateFreq_def (a : Fin (N + 1) → Fin k) (s : Fin k) :
    empStateFreq a s = (transitionVisitCount a s : ℝ) / (N : ℝ) := by rfl

@[simp]
theorem empStateFreq_apply (a : Fin (N + 1) → Fin k) (s : Fin k) :
    empStateFreq a s = (transitionVisitCount a s : ℝ) / (N : ℝ) := by rfl

/-- Empirical joint transition frequency `N(s, s') / N`. -/
noncomputable def empPairFreq (a : Fin (N + 1) → Fin k) (p : Fin k × Fin k) : ℝ :=
  (transitionPairCount a p.1 p.2 : ℝ) / (N : ℝ)

theorem empPairFreq_def (a : Fin (N + 1) → Fin k) (p : Fin k × Fin k) :
    empPairFreq a p = (transitionPairCount a p.1 p.2 : ℝ) / (N : ℝ) := by rfl

@[simp]
theorem empPairFreq_apply (a : Fin (N + 1) → Fin k) (p : Fin k × Fin k) :
    empPairFreq a p = (transitionPairCount a p.1 p.2 : ℝ) / (N : ℝ) := by rfl

/-- Plug-in empirical first-order Markov transition matrix `M̂(s' | s) = N(s, s') / N(s)`.
Defaults to `0` on unvisited states (`N(s) = 0`). -/
noncomputable def empTransitionMatrix (a : Fin (N + 1) → Fin k) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun s s' ↦ (transitionPairCount a s s' : ℝ) / (transitionVisitCount a s : ℝ)

theorem empTransitionMatrix_def (a : Fin (N + 1) → Fin k) :
    empTransitionMatrix a =
      Matrix.of fun s s' ↦ (transitionPairCount a s s' : ℝ) / (transitionVisitCount a s : ℝ) := by
  rfl

@[simp]
theorem empTransitionMatrix_apply (a : Fin (N + 1) → Fin k) (s s' : Fin k) :
    empTransitionMatrix a s s' =
      (transitionPairCount a s s' : ℝ) / (transitionVisitCount a s : ℝ) := by rfl

theorem empStateFreq_nonneg (a : Fin (N + 1) → Fin k) (s : Fin k) : 0 ≤ empStateFreq a s := by
  rw [empStateFreq_apply]
  positivity

theorem empPairFreq_nonneg (a : Fin (N + 1) → Fin k) (p : Fin k × Fin k) :
    0 ≤ empPairFreq a p := by
  rw [empPairFreq_apply]
  positivity

theorem empTransitionMatrix_nonneg (a : Fin (N + 1) → Fin k) (s s' : Fin k) :
    0 ≤ empTransitionMatrix a s s' := by
  rw [empTransitionMatrix_apply]
  positivity

theorem isProbDist_empStateFreq (hN : 0 < N) (a : Fin (N + 1) → Fin k) :
    IsProbDist (empStateFreq a) := by
  rw [isProbDist_iff]
  refine ⟨empStateFreq_nonneg a, ?_⟩
  simp_rw [empStateFreq_apply, ← Finset.sum_div, ← Nat.cast_sum, sum_transitionVisitCount_eq]
  exact div_self (Nat.cast_ne_zero.mpr hN.ne')

theorem isProbDist_empPairFreq (hN : 0 < N) (a : Fin (N + 1) → Fin k) :
    IsProbDist (empPairFreq a) := by
  rw [isProbDist_iff]
  refine ⟨empPairFreq_nonneg a, ?_⟩
  simp_rw [empPairFreq_apply, ← Finset.sum_div, ← Nat.cast_sum]
  rw [Fintype.sum_prod_type, sum_transitionPairCount_eq]
  exact div_self (Nat.cast_ne_zero.mpr hN.ne')

theorem empTransitionMatrix_row_sum_of_pos (a : Fin (N + 1) → Fin k) {s : Fin k}
    (hs : 0 < transitionVisitCount a s) :
    ∑ s' : Fin k, empTransitionMatrix a s s' = 1 := by
  simp_rw [empTransitionMatrix_apply, ← Finset.sum_div, ← Nat.cast_sum,
    sum_transitionPairCount_eq_transitionVisitCount]
  exact div_self (Nat.cast_ne_zero.mpr hs.ne')

theorem empTransitionMatrix_row_sum_le_one (a : Fin (N + 1) → Fin k) (s : Fin k) :
    ∑ s' : Fin k, empTransitionMatrix a s s' ≤ 1 := by
  by_cases hs : transitionVisitCount a s = 0
  · simp [empTransitionMatrix_apply, hs]
  · exact (empTransitionMatrix_row_sum_of_pos a (Nat.pos_of_ne_zero hs)).le

theorem empStateFreq_mul_empTransitionMatrix_eq_empPairFreq (hN : 0 < N)
    (a : Fin (N + 1) → Fin k) (s s' : Fin k) :
    empStateFreq a s * empTransitionMatrix a s s' = empPairFreq a (s, s') := by
  rw [empStateFreq_apply, empTransitionMatrix_apply, empPairFreq_apply]
  by_cases hs : transitionVisitCount a s = 0
  · have hp : transitionPairCount a s s' = 0 :=
      Nat.eq_zero_of_le_zero (hs ▸ transitionPairCount_le_transitionVisitCount a s s')
    simp [hs, hp]
  · have hne : (transitionVisitCount a s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs
    field_simp [hne, (Nat.cast_pos.mpr hN).ne']

theorem empTransitionMatrix_le_one (a : Fin (N + 1) → Fin k) (s s' : Fin k) :
    empTransitionMatrix a s s' ≤ 1 := by
  rw [empTransitionMatrix_apply]
  by_cases hs : transitionVisitCount a s = 0
  · simp [hs]
  · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs))).mpr
      (Nat.cast_le.mpr (transitionPairCount_le_transitionVisitCount a s s'))

theorem empTransitionMatrix_pos_ge_inv (a : Fin (N + 1) → Fin k) {s s' : Fin k}
    (hpos : 0 < empTransitionMatrix a s s') :
    1 / (N : ℝ) ≤ empTransitionMatrix a s s' := by
  rw [empTransitionMatrix_apply] at hpos ⊢
  have hp_pos : 0 < transitionPairCount a s s' := by
    by_contra! h0
    have hz : transitionPairCount a s s' = 0 := Nat.eq_zero_of_le_zero h0
    simp [hz] at hpos
  have hs_pos : 0 < transitionVisitCount a s :=
    lt_of_lt_of_le hp_pos (transitionPairCount_le_transitionVisitCount a s s')
  have hs_le_N : transitionVisitCount a s ≤ N := by
    simpa [sum_transitionVisitCount_eq] using
      Finset.single_le_sum (f := fun x ↦ transitionVisitCount a x)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)
  have h1 : (1 : ℝ) ≤ (transitionPairCount a s s' : ℝ) := by exact_mod_cast hp_pos
  have h2 : (transitionVisitCount a s : ℝ) ≤ (N : ℝ) := by exact_mod_cast hs_le_N
  calc
    1 / (N : ℝ) ≤ 1 / (transitionVisitCount a s : ℝ) :=
      div_le_div_of_nonneg_left zero_le_one (Nat.cast_pos.mpr hs_pos) h2
    _ ≤ (transitionPairCount a s s' : ℝ) / (transitionVisitCount a s : ℝ) :=
      div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)

end EmpiricalTransitions

section IntervalQuantizer

/-- Threshold quantizer `q_k : ℝ → Fin k` induced by sorted boundaries
`b₀ < b₁ < ... < b_{k-2}`. Maps `s` to the first bin index `i` with `s < b_i` (or `k - 1` if
`b_{k-2} ≤ s`). Totalized cleanly on `Fin k` for `0 < k`. -/
noncomputable def intervalQuantizer {k : ℕ} (hk : 0 < k) (b : Fin (k - 1) → ℝ) (s : ℝ) : Fin k :=
  by
    classical
    exact if h : ∃ i : Fin (k - 1), s < b i then
      Fin.castLT (Finset.min' (Finset.univ.filter fun i : Fin (k - 1) ↦ s < b i)
        ⟨h.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.choose_spec⟩⟩)
        (Nat.lt_of_lt_of_le (Fin.isLt _) (Nat.sub_le k 1))
    else ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩

theorem intervalQuantizer_def {k : ℕ} (hk : 0 < k) (b : Fin (k - 1) → ℝ) (s : ℝ) :
    intervalQuantizer hk b s =
      (by
        classical
        exact if h : ∃ i : Fin (k - 1), s < b i then
          Fin.castLT (Finset.min' (Finset.univ.filter fun i : Fin (k - 1) ↦ s < b i)
            ⟨h.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.choose_spec⟩⟩)
            (Nat.lt_of_lt_of_le (Fin.isLt _) (Nat.sub_le k 1))
        else ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) := by rfl

/-- The `i`-th quantization bin `{s : ℝ | intervalQuantizer hk b s = i}`. -/
def intervalBin {k : ℕ} (hk : 0 < k) (b : Fin (k - 1) → ℝ) (i : Fin k) : Set ℝ :=
  {s : ℝ | intervalQuantizer hk b s = i}

theorem intervalBin_def {k : ℕ} (hk : 0 < k) (b : Fin (k - 1) → ℝ) (i : Fin k) :
    intervalBin hk b i = {s : ℝ | intervalQuantizer hk b s = i} := by rfl

@[simp]
theorem mem_intervalBin_iff {k : ℕ} (hk : 0 < k) (b : Fin (k - 1) → ℝ) (i : Fin k) (s : ℝ) :
    s ∈ intervalBin hk b i ↔ intervalQuantizer hk b s = i := Iff.rfl

theorem pairwise_disjoint_intervalBin {k : ℕ} (hk : 0 < k) (b : Fin (k - 1) → ℝ) :
    Pairwise fun i j ↦ Disjoint (intervalBin hk b i) (intervalBin hk b j) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro s hi hj
  exact hij (hi.symm.trans hj)

@[simp]
theorem iUnion_intervalBin {k : ℕ} (hk : 0 < k) (b : Fin (k - 1) → ℝ) :
    ⋃ i : Fin k, intervalBin hk b i = Set.univ := by
  ext s
  simp only [Set.mem_iUnion, mem_intervalBin_iff, Set.mem_univ, iff_true]
  exact ⟨intervalQuantizer hk b s, rfl⟩

@[fun_prop]
theorem measurable_intervalQuantizer {k : ℕ} (hk : 0 < k) (b : Fin (k - 1) → ℝ) :
    Measurable (intervalQuantizer hk b) := by
  classical
  refine measurable_to_countable fun s₀ ↦ ?_
  set i := intervalQuantizer hk b s₀
  have hpre : intervalQuantizer hk b ⁻¹' {i} =
      if hi : i.1 < k - 1 then
        (Set.Iio (b ⟨i.1, hi⟩)) ∩
          ⋂ (j : Fin (k - 1)) (_ : j.1 < i.1), Set.Ici (b j)
      else
        ⋂ (j : Fin (k - 1)), Set.Ici (b j) := by
    ext s
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rw [intervalQuantizer_def]
    split_ifs with hs hi hi
    · let S := Finset.univ.filter fun j : Fin (k - 1) ↦ s < b j
      have hSne : S.Nonempty :=
        ⟨hs.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.choose_spec⟩⟩
      simp only [Fin.ext_iff, Fin.val_castLT, Set.mem_inter_iff, Set.mem_Iio,
        Set.mem_iInter, Set.mem_Ici]
      constructor
      · intro hmin
        have hmem := Finset.min'_mem S hSne
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        refine ⟨by convert hmem using 2; exact Fin.ext hmin.symm, fun j hj ↦ ?_⟩
        by_contra! hlt
        have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        have hle := Finset.min'_le S j hjS
        have hle' : (S.min' hSne).1 ≤ j.1 := hle
        have hmin' : (S.min' hSne).1 = i.1 := hmin
        omega
      · rintro ⟨hbi, hall⟩
        have hiS : (⟨i.1, hi⟩ : Fin (k - 1)) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbi⟩
        have hle : S.min' hSne ≤ ⟨i.1, hi⟩ := Finset.min'_le S _ hiS
        have hge : ⟨i.1, hi⟩ ≤ S.min' hSne := by
          by_contra! hlt
          have hmem := Finset.min'_mem S hSne
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          exact (not_le_of_gt hmem) (hall (S.min' hSne) hlt)
        exact congrArg Fin.val (le_antisymm hle hge)
    · simp only [Fin.ext_iff, Fin.val_castLT, Set.mem_iInter, Set.mem_Ici]
      constructor
      · intro hmin
        have hlt_k : (Finset.min' (Finset.univ.filter fun j : Fin (k - 1) ↦ s < b j)
          ⟨hs.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.choose_spec⟩⟩).1 < k - 1 :=
          Fin.isLt _
        omega
      · intro hall
        exact absurd hs.choose_spec (not_lt.mpr (hall hs.choose))
    · simp only [Fin.ext_iff, Set.mem_inter_iff, Set.mem_Iio, Set.mem_iInter, Set.mem_Ici]
      constructor
      · intro h
        have hi_lt : i.1 < k := i.isLt
        omega
      · rintro ⟨hbi, _⟩
        exact absurd ⟨⟨i.1, hi⟩, hbi⟩ hs
    · simp only [Fin.ext_iff, Set.mem_iInter, Set.mem_Ici]
      constructor
      · intro _ j
        exact not_lt.mp fun hlt ↦ hs ⟨j, hlt⟩
      · intro _
        have hi_lt : i.1 < k := i.isLt
        omega
  rw [hpre]
  split_ifs
  · exact measurableSet_Iio.inter (MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun _ ↦ measurableSet_Ici)
  · exact MeasurableSet.iInter fun _ ↦ measurableSet_Ici

theorem measurableSet_intervalBin {k : ℕ} (hk : 0 < k) (b : Fin (k - 1) → ℝ) (i : Fin k) :
    MeasurableSet (intervalBin hk b i) :=
  (measurable_intervalQuantizer hk b) (measurableSet_singleton i)

end IntervalQuantizer

section GJSAndFDivergence

/-- Weight `w = α / (1 + α)` associated with ratio parameter `α`. -/
noncomputable def gjsWeight (α : ℝ) : ℝ := α / (1 + α)

theorem gjsWeight_def (α : ℝ) : gjsWeight α = α / (1 + α) := by rfl

@[simp]
theorem gjsWeight_apply (α : ℝ) : gjsWeight α = α / (1 + α) := by rfl

theorem gjsWeight_pos {α : ℝ} (hα : 0 < α) : 0 < gjsWeight α := by
  rw [gjsWeight_apply]; positivity

theorem gjsWeight_lt_one {α : ℝ} (hα : 0 ≤ α) : gjsWeight α < 1 := by
  rw [gjsWeight_apply, div_lt_one (by linarith)]
  linarith

theorem one_sub_gjsWeight {α : ℝ} (hα : 1 + α ≠ 0) : 1 - gjsWeight α = 1 / (1 + α) := by
  rw [gjsWeight_apply]; field_simp [hα]; ring

/-- Convex mixture `w * p x + (1 - w) * q x`. -/
def skewMixture {α : Type*} (p q : α → ℝ) (w : ℝ) (x : α) : ℝ :=
  w * p x + (1 - w) * q x

theorem skewMixture_def {α : Type*} (p q : α → ℝ) (w : ℝ) :
    skewMixture p q w = fun x ↦ w * p x + (1 - w) * q x := by rfl

@[simp]
theorem skewMixture_apply {α : Type*} (p q : α → ℝ) (w : ℝ) (x : α) :
    skewMixture p q w x = w * p x + (1 - w) * q x := by rfl

/-- Mixture `(α / (1 + α)) * p + (1 / (1 + α)) * q`. -/
noncomputable def gjsMixture {α : Type*} (p q : α → ℝ) (r : ℝ) (x : α) : ℝ :=
  skewMixture p q (gjsWeight r) x

theorem gjsMixture_def {α : Type*} (p q : α → ℝ) (r : ℝ) :
    gjsMixture p q r = skewMixture p q (gjsWeight r) := by rfl

@[simp]
theorem gjsMixture_apply {α : Type*} (p q : α → ℝ) (r : ℝ) (x : α) :
    gjsMixture p q r x = gjsWeight r * p x + (1 - gjsWeight r) * q x := by rfl

theorem gjsMixture_nonneg {α : Type*} {p q : α → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (x : α) :
    0 ≤ gjsMixture p q r x := by
  rw [gjsMixture_apply]
  have hw0 : 0 ≤ gjsWeight r := div_nonneg hr (by linarith)
  have hw1 : 0 ≤ 1 - gjsWeight r := sub_nonneg.mpr (gjsWeight_lt_one hr).le
  exact add_nonneg (mul_nonneg hw0 (hp x)) (mul_nonneg hw1 (hq x))

theorem gjsMixture_eq_zero_iff {α : Type*} {p q : α → ℝ} {r : ℝ} (hr : 0 < r)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (x : α) :
    gjsMixture p q r x = 0 ↔ p x = 0 ∧ q x = 0 := by
  rw [gjsMixture_apply]
  have hw0 : 0 < gjsWeight r := gjsWeight_pos hr
  have hw1 : 0 < 1 - gjsWeight r := sub_pos.mpr (gjsWeight_lt_one hr.le)
  constructor
  · intro h
    have h1 : gjsWeight r * p x = 0 := by
      linarith [mul_nonneg hw0.le (hp x), mul_nonneg hw1.le (hq x)]
    have h2 : (1 - gjsWeight r) * q x = 0 := by linarith
    exact ⟨(mul_eq_zero.mp h1).resolve_left hw0.ne',
      (mul_eq_zero.mp h2).resolve_left hw1.ne'⟩
  · rintro ⟨hp0, hq0⟩
    simp [hp0, hq0]

theorem isProbDist_gjsMixture {X : Type*} [Fintype X] {p q : X → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hp : IsProbDist p) (hq : IsProbDist q) :
    IsProbDist (gjsMixture p q r) := by
  rw [isProbDist_iff]
  refine ⟨gjsMixture_nonneg hr hp.nonneg hq.nonneg, ?_⟩
  simp_rw [gjsMixture_apply, Finset.sum_add_distrib, ← Finset.mul_sum, hp.sum_eq_one,
    hq.sum_eq_one]
  ring

/-- Generator function `f_{JS}^w(t) = w t log(t / (wt + 1 - w)) + (1 - w) log(1 / (wt + 1 - w))`
generating the skew/generalized Jensen–Shannon divergence as an `f`-divergence. -/
noncomputable def fJS (w t : ℝ) : ℝ :=
  w * t * Real.log (t / (w * t + 1 - w)) + (1 - w) * Real.log (1 / (w * t + 1 - w))

theorem fJS_def (w t : ℝ) :
    fJS w t = w * t * Real.log (t / (w * t + 1 - w)) +
      (1 - w) * Real.log (1 / (w * t + 1 - w)) := by rfl

@[simp]
theorem fJS_one (w : ℝ) : fJS w 1 = 0 := by
  rw [fJS_def, mul_one, show w + 1 - w = 1 by ring, div_one, Real.log_one,
    mul_zero, mul_zero, add_zero]

@[simp]
theorem fJS_zero (w : ℝ) : fJS w 0 = (1 - w) * Real.log (1 / (1 - w)) := by
  simp [fJS_def]

/-- Bivariate perspective `ψ_{JS,w}(p, q) = w p log(p / (w p + (1-w) q)) +
(1 - w) q log(q / (w p + (1-w) q))`, cleanly extended across `p = 0` and `q = 0`. -/
noncomputable def gjsPerspective (w p q : ℝ) : ℝ :=
  w * p * Real.log (p / (w * p + (1 - w) * q)) +
    (1 - w) * q * Real.log (q / (w * p + (1 - w) * q))

theorem gjsPerspective_def (w p q : ℝ) :
    gjsPerspective w p q =
      w * p * Real.log (p / (w * p + (1 - w) * q)) +
        (1 - w) * q * Real.log (q / (w * p + (1 - w) * q)) := by rfl

theorem gjsPerspective_eq_mul_fJS {w p q : ℝ} (hq : q ≠ 0) :
    gjsPerspective w p q = q * fJS w (p / q) := by
  rw [gjsPerspective_def, fJS_def]
  have hden : w * (p / q) + 1 - w = (w * p + (1 - w) * q) / q := by field_simp [hq]; ring
  have h1 : (p / q) / (w * (p / q) + 1 - w) = p / (w * p + (1 - w) * q) := by
    rw [hden]; field_simp [hq]
  have h2 : 1 / (w * (p / q) + 1 - w) = q / (w * p + (1 - w) * q) := by
    rw [hden]; field_simp [hq]
  rw [h1, h2]
  field_simp [hq]

@[simp]
theorem gjsPerspective_self (w p : ℝ) : gjsPerspective w p p = 0 := by
  rw [gjsPerspective_def]
  by_cases hp : p = 0
  · simp [hp]
  · have hm : w * p + (1 - w) * p = p := by ring
    rw [hm, div_self hp, Real.log_one]
    ring

theorem gjsPerspective_nonneg {w p q : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hp : 0 ≤ p)
    (hq : 0 ≤ q) :
    0 ≤ gjsPerspective w p q := by
  rw [gjsPerspective_def]
  set m := w * p + (1 - w) * q
  have hm_nn : 0 ≤ m := add_nonneg (mul_nonneg hw0 hp) (mul_nonneg (sub_nonneg.mpr hw1) hq)
  rcases eq_or_lt_of_le hm_nn with hm0 | hm_pos
  · have hwp : w * p = 0 := by linarith [mul_nonneg hw0 hp, mul_nonneg (sub_nonneg.mpr hw1) hq]
    have hwq : (1 - w) * q = 0 := by linarith
    simp [m, hwp, hwq]
  · have h1 : w * p - w * m ≤ w * p * Real.log (p / m) := by
      rcases eq_or_lt_of_le hp with rfl | hp_pos
      · simp [mul_nonneg hw0 hm_pos.le]
      · have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hp_pos)
        rw [show Real.log (m / p) = -Real.log (p / m) by rw [← inv_div, Real.log_inv]] at hlog
        have := mul_le_mul_of_nonneg_left hlog (mul_nonneg hw0 hp_pos.le)
        have hsimp : w * p * (m / p - 1) = w * m - w * p := by field_simp [hp_pos.ne']
        linarith
    have h2 : (1 - w) * q - (1 - w) * m ≤ (1 - w) * q * Real.log (q / m) := by
      rcases eq_or_lt_of_le hq with rfl | hq_pos
      · simp [mul_nonneg (sub_nonneg.mpr hw1) hm_pos.le]
      · have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hq_pos)
        rw [show Real.log (m / q) = -Real.log (q / m) by rw [← inv_div, Real.log_inv]] at hlog
        have := mul_le_mul_of_nonneg_left hlog (mul_nonneg (sub_nonneg.mpr hw1) hq_pos.le)
        have hsimp : (1 - w) * q * (m / q - 1) = (1 - w) * m - (1 - w) * q := by
          field_simp [hq_pos.ne']
        linarith
    have hm_sum : w * m + (1 - w) * m = m := by ring
    dsimp only [m] at hm_sum h1 h2 ⊢
    linarith

/-- Normalized generalized Jensen–Shannon divergence (Section 2, L276):
`GJS(p, q, α) = (α / (1 + α)) KL(p ‖ m_α) + (1 / (1 + α)) KL(q ‖ m_α)`. -/
noncomputable def gjsDiv {X : Type*} [Fintype X] (p q : X → ℝ) (α : ℝ) : ℝ :=
  gjsWeight α * discreteKLDiv p (gjsMixture p q α) +
    (1 - gjsWeight α) * discreteKLDiv q (gjsMixture p q α)

theorem gjsDiv_def {X : Type*} [Fintype X] (p q : X → ℝ) (α : ℝ) :
    gjsDiv p q α = gjsWeight α * discreteKLDiv p (gjsMixture p q α) +
      (1 - gjsWeight α) * discreteKLDiv q (gjsMixture p q α) := by rfl

/-- Unnormalized generalized Jensen–Shannon divergence `(1 + α) GJS(p, q, α)` used in
Proposition 3.4 (`prop:GJS-n-as-LLR`) and Theorem D.14 (`thm:asymptotic-normality`). -/
noncomputable def gjsUnnorm {X : Type*} [Fintype X] (p q : X → ℝ) (α : ℝ) : ℝ :=
  α * discreteKLDiv p (gjsMixture p q α) + discreteKLDiv q (gjsMixture p q α)

theorem gjsUnnorm_def {X : Type*} [Fintype X] (p q : X → ℝ) (α : ℝ) :
    gjsUnnorm p q α = α * discreteKLDiv p (gjsMixture p q α) +
      discreteKLDiv q (gjsMixture p q α) := by rfl

theorem gjsUnnorm_eq_one_add_mul_gjsDiv {X : Type*} [Fintype X] (p q : X → ℝ)
    {α : ℝ} (hα : 1 + α ≠ 0) :
    gjsUnnorm p q α = (1 + α) * gjsDiv p q α := by
  rw [gjsUnnorm_def, gjsDiv_def, one_sub_gjsWeight hα, gjsWeight_apply]
  field_simp [hα]

theorem gjsDiv_eq_sum_gjsPerspective {X : Type*} [Fintype X] (p q : X → ℝ) (α : ℝ) :
    gjsDiv p q α = ∑ x : X, gjsPerspective (gjsWeight α) (p x) (q x) := by
  rw [gjsDiv_def, discreteKLDiv_eq_sum, discreteKLDiv_eq_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [gjsPerspective_def, gjsMixture_apply]
  ring

theorem gjsUnnorm_eq_sum_gjsPerspective {X : Type*} [Fintype X] (p q : X → ℝ) {α : ℝ}
    (hα : 1 + α ≠ 0) :
    gjsUnnorm p q α = (1 + α) * ∑ x : X, gjsPerspective (gjsWeight α) (p x) (q x) := by
  rw [gjsUnnorm_eq_one_add_mul_gjsDiv p q hα, gjsDiv_eq_sum_gjsPerspective]

@[simp]
theorem gjsDiv_self {X : Type*} [Fintype X] (p : X → ℝ) (α : ℝ) : gjsDiv p p α = 0 := by
  rw [gjsDiv_eq_sum_gjsPerspective]
  simp

@[simp]
theorem gjsUnnorm_self {X : Type*} [Fintype X] (p : X → ℝ) (α : ℝ) : gjsUnnorm p p α = 0 := by
  rw [gjsUnnorm_def]
  have hm : gjsMixture p p α = p := by
    ext x; rw [gjsMixture_apply]; ring
  rw [hm]
  simp

theorem gjsDiv_nonneg {X : Type*} [Fintype X] {p q : X → ℝ} {α : ℝ} (hα : 0 ≤ α)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) :
    0 ≤ gjsDiv p q α := by
  rw [gjsDiv_eq_sum_gjsPerspective]
  refine Finset.sum_nonneg fun x _ ↦ ?_
  exact gjsPerspective_nonneg (gjsWeight_apply α ▸ div_nonneg hα (by linarith))
    (gjsWeight_lt_one hα).le (hp x) (hq x)

theorem gjsDiv_le_binEntropy {X : Type*} [Fintype X] {p q : X → ℝ} {α : ℝ} (hα : 0 ≤ α)
    (hp : IsProbDist p) (hq : IsProbDist q) :
    gjsDiv p q α ≤
      -(gjsWeight α * Real.log (gjsWeight α) +
        (1 - gjsWeight α) * Real.log (1 - gjsWeight α)) := by
  rw [gjsDiv_eq_sum_gjsPerspective]
  set w := gjsWeight α
  have hw0 : 0 ≤ w := div_nonneg hα (by linarith)
  have hw1 : w ≤ 1 := (gjsWeight_lt_one hα).le
  have h1w0 : 0 ≤ 1 - w := sub_nonneg.mpr hw1
  have hterm (x : X) : gjsPerspective w (p x) (q x) ≤
      -(w * Real.log w) * p x + -((1 - w) * Real.log (1 - w)) * q x := by
    rw [gjsPerspective_def]
    set m := w * p x + (1 - w) * q x
    have h1 : w * p x * Real.log (p x / m) ≤ -(w * Real.log w) * p x := by
      rcases eq_or_lt_of_le (hp.nonneg x) with hp0 | hp_pos
      · simp [← hp0]
      · rcases eq_or_lt_of_le hw0 with hwz | hw_pos
        · simp [← hwz]
        · have hm_pos : 0 < m :=
            add_pos_of_pos_of_nonneg (mul_pos hw_pos hp_pos) (mul_nonneg h1w0 (hq.nonneg x))
          have hwpm : w * p x ≤ m := by linarith [mul_nonneg h1w0 (hq.nonneg x)]
          have hdiv : p x / m ≤ 1 / w := (div_le_div_iff₀ hm_pos hw_pos).mpr (by linarith)
          have hlog : Real.log (p x / m) ≤ -Real.log w := by
            simpa [Real.log_div one_ne_zero hw_pos.ne', Real.log_one, zero_sub] using
              Real.log_le_log (div_pos hp_pos hm_pos) hdiv
          have := mul_le_mul_of_nonneg_left hlog (mul_nonneg hw0 hp_pos.le)
          linarith
    have h2 : (1 - w) * q x * Real.log (q x / m) ≤ -((1 - w) * Real.log (1 - w)) * q x := by
      rcases eq_or_lt_of_le (hq.nonneg x) with hq0 | hq_pos
      · simp [← hq0]
      · rcases eq_or_lt_of_le h1w0 with hwz | hw1_pos
        · simp [← hwz]
        · have hm_pos : 0 < m :=
            add_pos_of_nonneg_of_pos (mul_nonneg hw0 (hp.nonneg x)) (mul_pos hw1_pos hq_pos)
          have hwqm : (1 - w) * q x ≤ m := by linarith [mul_nonneg hw0 (hp.nonneg x)]
          have hdiv : q x / m ≤ 1 / (1 - w) := (div_le_div_iff₀ hm_pos hw1_pos).mpr (by linarith)
          have hlog : Real.log (q x / m) ≤ -Real.log (1 - w) := by
            simpa [Real.log_div one_ne_zero hw1_pos.ne', Real.log_one, zero_sub] using
              Real.log_le_log (div_pos hq_pos hm_pos) hdiv
          have := mul_le_mul_of_nonneg_left hlog (mul_nonneg h1w0 hq_pos.le)
          linarith
    linarith
  calc
    ∑ x : X, gjsPerspective w (p x) (q x)
        ≤ ∑ x : X, (-(w * Real.log w) * p x + -((1 - w) * Real.log (1 - w)) * q x) :=
      Finset.sum_le_sum fun x _ ↦ hterm x
    _ = -(w * Real.log w) * ∑ x : X, p x + -((1 - w) * Real.log (1 - w)) * ∑ x : X, q x := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = -(w * Real.log w + (1 - w) * Real.log (1 - w)) := by
      rw [hp.sum_eq_one, hq.sum_eq_one]; ring

theorem binEntropy_le_log_two {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    -(w * Real.log w + (1 - w) * Real.log (1 - w)) ≤ Real.log 2 := by
  have hconv : Real.negMulLog w + Real.negMulLog (1 - w) ≤
      2 * Real.negMulLog (1 / 2) := by
    have hmid := Real.concaveOn_negMulLog.2 (Set.mem_Ici.mpr hw0)
      (Set.mem_Ici.mpr (sub_nonneg.mpr hw1)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hmid
    have hpt : (1 / 2 : ℝ) * w + (1 / 2 : ℝ) * (1 - w) = 1 / 2 := by ring
    rw [hpt] at hmid
    linarith
  have hhalf : 2 * Real.negMulLog (1 / 2) = Real.log 2 := by
    rw [Real.negMulLog, Real.log_div one_ne_zero two_ne_zero, Real.log_one]
    ring
  rw [hhalf] at hconv
  have h1 : Real.negMulLog w = -(w * Real.log w) := by rw [Real.negMulLog]; ring
  have h2 : Real.negMulLog (1 - w) = -((1 - w) * Real.log (1 - w)) := by
    rw [Real.negMulLog]; ring
  linarith

theorem gjsDiv_le_log_two {X : Type*} [Fintype X] {p q : X → ℝ} {α : ℝ} (hα : 0 ≤ α)
    (hp : IsProbDist p) (hq : IsProbDist q) :
    gjsDiv p q α ≤ Real.log 2 :=
  (gjsDiv_le_binEntropy hα hp hq).trans
    (binEntropy_le_log_two (div_nonneg hα (by linarith)) (gjsWeight_lt_one hα).le)

theorem gjsDiv_eq_zero_iff {X : Type*} [Fintype X] {p q : X → ℝ} {α : ℝ} (hα : 0 < α)
    (hp : IsProbDist p) (hq : IsProbDist q) :
    gjsDiv p q α = 0 ↔ p = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ gjsDiv_self p α⟩
  have hw0 : 0 < gjsWeight α := gjsWeight_pos hα
  have hw1 : 0 < 1 - gjsWeight α := sub_pos.mpr (gjsWeight_lt_one hα.le)
  have hm := isProbDist_gjsMixture hα.le hp hq
  have hkl1 : 0 ≤ discreteKLDiv p (gjsMixture p q α) :=
    discreteKLDiv_nonneg hp.nonneg hm.nonneg hp.sum_eq_one hm.sum_eq_one fun x hx ↦
      ((gjsMixture_eq_zero_iff hα hp.nonneg hq.nonneg x).mp hx).1
  have hkl2 : 0 ≤ discreteKLDiv q (gjsMixture p q α) :=
    discreteKLDiv_nonneg hq.nonneg hm.nonneg hq.sum_eq_one hm.sum_eq_one fun x hx ↦
      ((gjsMixture_eq_zero_iff hα hp.nonneg hq.nonneg x).mp hx).2
  rw [gjsDiv_def] at h
  have h1_zero : discreteKLDiv p (gjsMixture p q α) = 0 := by nlinarith
  have h2_zero : discreteKLDiv q (gjsMixture p q α) = 0 := by nlinarith
  ext x
  have hterm (u v : X → ℝ) (hu : IsProbDist u) (hv : IsProbDist v)
      (hsupp : ∀ y, v y = 0 → u y = 0) (hzero : discreteKLDiv u v = 0) (y : X) :
      u y * Real.log (u y / v y) - (u y - v y) = 0 := by
    have hnn (z : X) : 0 ≤ u z * Real.log (u z / v z) - (u z - v z) := by
      by_cases huz : u z = 0
      · simp [huz, hv.nonneg z]
      · have huz_pos : 0 < u z := lt_of_le_of_ne (hu.nonneg z) (Ne.symm huz)
        have hvz_pos : 0 < v z := lt_of_le_of_ne (hv.nonneg z) (Ne.symm (mt (hsupp z) huz))
        have hlog := Real.log_le_sub_one_of_pos (div_pos hvz_pos huz_pos)
        rw [show Real.log (v z / u z) = -Real.log (u z / v z) by
          rw [← inv_div, Real.log_inv]] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog huz_pos.le
        have hsimp : u z * (v z / u z - 1) = v z - u z := by field_simp [huz_pos.ne']
        linarith
    have hsum0 : ∑ z : X, (u z * Real.log (u z / v z) - (u z - v z)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← discreteKLDiv_eq_sum,
        hu.sum_eq_one, hv.sum_eq_one, hzero, sub_self, sub_zero]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ hnn z).mp hsum0 y (Finset.mem_univ y)
  have h_eq (u v : X → ℝ) (hu : IsProbDist u) (hv : IsProbDist v)
      (hsupp : ∀ y, v y = 0 → u y = 0) (hzero : discreteKLDiv u v = 0) (y : X) :
      u y = v y := by
    have ht := hterm u v hu hv hsupp hzero y
    by_cases huy : u y = 0
    · simp only [huy, zero_mul, zero_sub, neg_neg] at ht
      exact huy.trans ht.symm
    · have huy_pos : 0 < u y := lt_of_le_of_ne (hu.nonneg y) (Ne.symm huy)
      have hvy_pos : 0 < v y := lt_of_le_of_ne (hv.nonneg y) (Ne.symm (mt (hsupp y) huy))
      have hlog_neg : -Real.log (u y / v y) = v y / u y - 1 := by
        have hmul : u y * (-Real.log (u y / v y) - (v y / u y - 1)) = 0 := by
          have : u y * (v y / u y - 1) = v y - u y := by field_simp [huy_pos.ne']
          linarith
        have h0 := (mul_eq_zero.mp hmul).resolve_left huy_pos.ne'
        linarith
      have hlog_eq : Real.log (v y / u y) = v y / u y - 1 := by
        rw [← inv_div, Real.log_inv, neg_neg] at hlog_neg
        exact hlog_neg
      have hvy_div : v y / u y = 1 := by
        by_contra hne
        exact (Real.log_lt_sub_one_of_pos (div_pos hvy_pos huy_pos) hne).ne hlog_eq
      exact ((div_eq_one_iff_eq huy_pos.ne').mp hvy_div).symm
  have hx1 := h_eq p (gjsMixture p q α) hp hm
    (fun y hy ↦ ((gjsMixture_eq_zero_iff hα hp.nonneg hq.nonneg y).mp hy).1) h1_zero x
  have hx2 := h_eq q (gjsMixture p q α) hq hm
    (fun y hy ↦ ((gjsMixture_eq_zero_iff hα hp.nonneg hq.nonneg y).mp hy).2) h2_zero x
  exact hx1.trans hx2.symm

/-- Bridge from `discreteKLDiv` to `ENNReal.toReal` of `InformationTheory.klDiv` on finite
probability distributions. -/
theorem discreteKLDiv_eq_toReal_klDiv {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p q : X → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hsupp : ∀ x, q x = 0 → p x = 0) :
    discreteKLDiv p q = (klDiv hp.toPMF.toMeasure hq.toPMF.toMeasure).toReal := by
  have hsing {u : X → ℝ} (hu : IsProbDist u) (x : X) :
      hu.toPMF.toMeasure {x} = ENNReal.ofReal (u x) := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), IsProbDist.toPMF_apply]
  have hreal {u : X → ℝ} (hu : IsProbDist u) (x : X) :
      hu.toPMF.toMeasure.real {x} = u x := by
    rw [Measure.real, hsing hu x, ENNReal.toReal_ofReal (hu.nonneg x)]
  have hac : hp.toPMF.toMeasure ≪ hq.toPMF.toMeasure := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ ?_
    rw [measure_null_iff_singleton (Set.to_countable s)] at hs0 ⊢
    intro x hx
    have hqx : hq.toPMF.toMeasure {x} = 0 := hs0 x hx
    rw [hsing hq x, ENNReal.ofReal_eq_zero] at hqx
    have hpx : p x = 0 := hsupp x (le_antisymm hqx (hq.nonneg x))
    rw [hsing hp x, hpx, ENNReal.ofReal_zero]
  rw [toReal_klDiv_eq_integral_klFun hac, integral_fintype Integrable.of_finite,
    discreteKLDiv_eq_sum]
  have hterm : ∑ x : X,
      hq.toPMF.toMeasure.real {x} •
        klFun (hp.toPMF.toMeasure.rnDeriv hq.toPMF.toMeasure x).toReal =
      ∑ x : X, (p x * Real.log (p x / q x) - (p x - q x)) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [smul_eq_mul, hreal hq x]
    by_cases hqx : q x = 0
    · have hpx : p x = 0 := hsupp x hqx
      simp [hpx, hqx]
    · have hq_pos : 0 < q x := lt_of_le_of_ne (hq.nonneg x) (Ne.symm hqx)
      have hq_ne0 : hq.toPMF.toMeasure {x} ≠ 0 := by
        rw [hsing hq x]
        exact (ENNReal.ofReal_pos.mpr hq_pos).ne'
      have hq_ne_top : hq.toPMF.toMeasure {x} ≠ ∞ := by
        rw [hsing hq x]
        exact ENNReal.ofReal_ne_top
      rw [Measure.rnDeriv_eq_measure_singleton_div hq_ne0 hq_ne_top, hsing hp x, hsing hq x]
      have hrn : ((ENNReal.ofReal (p x)) / (ENNReal.ofReal (q x))).toReal = p x / q x := by
        rw [← ENNReal.ofReal_div_of_pos hq_pos,
          ENNReal.toReal_ofReal (div_nonneg (hp.nonneg x) hq_pos.le)]
      rw [hrn, klFun]
      field_simp [hqx]
      ring
  rw [hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hp.sum_eq_one, hq.sum_eq_one]
  ring

end GJSAndFDivergence

section MarkovDivergenceAndDecision

/-- Row-aggregated `f`-divergence `𝒟_f(M_A, M_B; pi)` between transition matrices `M_A, M_B`
weighted by state distribution `pi`. -/
noncomputable def markovFDiv {k : ℕ} (f : ℝ → ℝ) (M_A M_B : Matrix (Fin k) (Fin k) ℝ)
    (pi : Fin k → ℝ) : ℝ :=
  ∑ s : Fin k, pi s * ∑ a : Fin k, M_B s a * f (M_A s a / M_B s a)

theorem markovFDiv_def {k : ℕ} (f : ℝ → ℝ) (M_A M_B : Matrix (Fin k) (Fin k) ℝ)
    (pi : Fin k → ℝ) :
    markovFDiv f M_A M_B pi =
      ∑ s : Fin k, pi s * ∑ a : Fin k, M_B s a * f (M_A s a / M_B s a) := by rfl

/-- Row-aggregated normalized GJS divergence `GJS(M_A, M_B, α; pi)` between transition matrices
weighted by state distribution `pi`. -/
noncomputable def markovGJS {k : ℕ} (M_A M_B : Matrix (Fin k) (Fin k) ℝ) (α : ℝ)
    (pi : Fin k → ℝ) : ℝ :=
  ∑ s : Fin k, pi s * gjsDiv (fun a ↦ M_A s a) (fun a ↦ M_B s a) α

theorem markovGJS_def {k : ℕ} (M_A M_B : Matrix (Fin k) (Fin k) ℝ) (α : ℝ) (pi : Fin k → ℝ) :
    markovGJS M_A M_B α pi =
      ∑ s : Fin k, pi s * gjsDiv (fun a ↦ M_A s a) (fun a ↦ M_B s a) α := by rfl

/-- Unnormalized `(1 + α)`-scaled row-aggregated Markov GJS divergence. -/
noncomputable def markovGJSUnnorm {k : ℕ} (M_A M_B : Matrix (Fin k) (Fin k) ℝ) (α : ℝ)
    (pi : Fin k → ℝ) : ℝ :=
  ∑ s : Fin k, pi s * gjsUnnorm (fun a ↦ M_A s a) (fun a ↦ M_B s a) α

theorem markovGJSUnnorm_def {k : ℕ} (M_A M_B : Matrix (Fin k) (Fin k) ℝ) (α : ℝ)
    (pi : Fin k → ℝ) :
    markovGJSUnnorm M_A M_B α pi =
      ∑ s : Fin k, pi s * gjsUnnorm (fun a ↦ M_A s a) (fun a ↦ M_B s a) α := by rfl

theorem markovGJSUnnorm_eq_one_add_mul_markovGJS {k : ℕ} (M_A M_B : Matrix (Fin k) (Fin k) ℝ)
    {α : ℝ} (hα : 1 + α ≠ 0) (pi : Fin k → ℝ) :
    markovGJSUnnorm M_A M_B α pi = (1 + α) * markovGJS M_A M_B α pi := by
  rw [markovGJSUnnorm_def, markovGJS_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [gjsUnnorm_eq_one_add_mul_gjsDiv _ _ hα]
  ring

theorem markovGJS_eq_markovFDiv {k : ℕ} (M_A M_B : Matrix (Fin k) (Fin k) ℝ) (α : ℝ)
    (pi : Fin k → ℝ) (hsupp : ∀ s a, M_B s a = 0 → M_A s a = 0) :
    markovGJS M_A M_B α pi = markovFDiv (fJS (gjsWeight α)) M_A M_B pi := by
  rw [markovGJS_def, markovFDiv_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  rw [gjsDiv_eq_sum_gjsPerspective]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hb : M_B s a = 0
  · simp [hb, hsupp s a hb]
  · exact gjsPerspective_eq_mul_fJS hb

/-- SurpMark detection score `ΔGJS_n = GJS(M̂_P, M̂_T, α; pi_P) - GJS(M̂_Q, M̂_T, α; pi_Q)`
(Section 2, L281), comparing a test transition matrix `M̂_T` against machine reference `M̂_P` and
human reference `M̂_Q`. -/
noncomputable def deltaGJS {k : ℕ} (M_P M_Q M_T : Matrix (Fin k) (Fin k) ℝ) (α : ℝ)
    (pi_P pi_Q : Fin k → ℝ) : ℝ :=
  markovGJS M_P M_T α pi_P - markovGJS M_Q M_T α pi_Q

theorem deltaGJS_def {k : ℕ} (M_P M_Q M_T : Matrix (Fin k) (Fin k) ℝ) (α : ℝ)
    (pi_P pi_Q : Fin k → ℝ) :
    deltaGJS M_P M_Q M_T α pi_P pi_Q = markovGJS M_P M_T α pi_P - markovGJS M_Q M_T α pi_Q := by
  rfl

/-- Unnormalized `(1 + α)`-scaled SurpMark detection score used in Proposition 3.4 and
Theorem D.14. -/
noncomputable def deltaGJSUnnorm {k : ℕ} (M_P M_Q M_T : Matrix (Fin k) (Fin k) ℝ) (α : ℝ)
    (pi_P pi_Q : Fin k → ℝ) : ℝ :=
  markovGJSUnnorm M_P M_T α pi_P - markovGJSUnnorm M_Q M_T α pi_Q

theorem deltaGJSUnnorm_def {k : ℕ} (M_P M_Q M_T : Matrix (Fin k) (Fin k) ℝ) (α : ℝ)
    (pi_P pi_Q : Fin k → ℝ) :
    deltaGJSUnnorm M_P M_Q M_T α pi_P pi_Q =
      markovGJSUnnorm M_P M_T α pi_P - markovGJSUnnorm M_Q M_T α pi_Q := by rfl

theorem deltaGJSUnnorm_eq_one_add_mul_deltaGJS {k : ℕ} (M_P M_Q M_T : Matrix (Fin k) (Fin k) ℝ)
    {α : ℝ} (hα : 1 + α ≠ 0) (pi_P pi_Q : Fin k → ℝ) :
    deltaGJSUnnorm M_P M_Q M_T α pi_P pi_Q = (1 + α) * deltaGJS M_P M_Q M_T α pi_P pi_Q := by
  rw [deltaGJSUnnorm_def, deltaGJS_def,
    markovGJSUnnorm_eq_one_add_mul_markovGJS M_P M_T hα pi_P,
    markovGJSUnnorm_eq_one_add_mul_markovGJS M_Q M_T hα pi_Q]
  ring

/-- Binary hypothesis label in SurpMark (Section 2, `example_paper.tex:L284`): `H0` =
machine-generated, `H1` = human-written. -/
inductive SurpMarkHypothesis
  | H0
  | H1
  deriving DecidableEq, Repr

/-- SurpMark threshold decision rule `Ω` (Section 2, `example_paper.tex:L284`; Algorithm 2, line 5):
returns `H0` (machine) when `score ≤ τ` and `H1` (human) when `score > τ`. -/
noncomputable def surpMarkDecision (score τ : ℝ) : SurpMarkHypothesis :=
  by
    classical
    exact if score ≤ τ then .H0 else .H1

theorem surpMarkDecision_eq_H0_iff (score τ : ℝ) :
    surpMarkDecision score τ = .H0 ↔ score ≤ τ := by
  classical
  simp [surpMarkDecision]

theorem surpMarkDecision_eq_H1_iff (score τ : ℝ) :
    surpMarkDecision score τ = .H1 ↔ τ < score := by
  classical
  simp [surpMarkDecision]

/-- Algorithm 1 (`alg:surpmark-offline`): given threshold quantizer `q_k` and reference surprisal
sequences `s_P`, `s_Q` of transition count `N`, returns `(M̂_P, M̂_Q, N)`. -/
noncomputable def surpmarkOffline {k N : ℕ} (hk : 0 < k) (b : Fin (k - 1) → ℝ)
    (s_P s_Q : Fin (N + 1) → ℝ) :
    Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ × ℕ :=
  let a_P := fun t ↦ intervalQuantizer hk b (s_P t)
  let a_Q := fun t ↦ intervalQuantizer hk b (s_Q t)
  (empTransitionMatrix a_P, empTransitionMatrix a_Q, N)

/-- Algorithm 2 (`alg:surpmark-online`): given threshold quantizer `q_k`, reference transition
matrices `M̂_P, M̂_Q` of length `N`, test surprisal sequence `s_T` of transition count `n`,
stationary weights `pi_P, pi_Q`, and threshold `τ`, returns `(ΔGJS_n, Ω)`. -/
noncomputable def surpmarkOnline {k n : ℕ} (hk : 0 < k) (b : Fin (k - 1) → ℝ)
    (M_P M_Q : Matrix (Fin k) (Fin k) ℝ) (N : ℕ) (s_T : Fin (n + 1) → ℝ)
    (pi_P pi_Q : Fin k → ℝ) (τ : ℝ) : ℝ × SurpMarkHypothesis :=
  let a_T := fun t ↦ intervalQuantizer hk b (s_T t)
  let M_T := empTransitionMatrix a_T
  let α : ℝ := (N : ℝ) / (n : ℝ)
  let score := deltaGJS M_P M_Q M_T α pi_P pi_Q
  (score, surpMarkDecision score τ)

end MarkovDivergenceAndDecision

section GrayMarkovOrderGap

/-- **Gray's Markov approximation step gain** (Section 3.1 & Appendix B.2,
`example_paper.tex:L1298-1301`): for random variables `X₀` (present), `X_lag` (`X_{-(K+1)}`),
`X_block` (`X_{-K}^{-1}`), and `X_deep` (`X_{-\infty}^{-K-2}`), the reduction in Markov
approximation error from order `K` to `K + 1` equals `I(X₀ ; X_{-(K+1)} | X_{-K}^{-1})`. -/
theorem gray_markov_order_gap {Ω X₀ X_lag X_block X_deep : Type*} [MeasurableSpace Ω]
    [Fintype X₀] [MeasurableSpace X₀] [MeasurableSingletonClass X₀]
    [Fintype X_lag] [MeasurableSpace X_lag] [MeasurableSingletonClass X_lag]
    [Fintype X_block] [MeasurableSpace X_block] [MeasurableSingletonClass X_block]
    [Fintype X_deep] [MeasurableSpace X_deep] [MeasurableSingletonClass X_deep]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → X₀} {V : Ω → X_lag} {W : Ω → X_block} {Z : Ω → X_deep}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) (hZ : AEMeasurable Z P) :
    condMutualInfoRVReal U (fun ω ↦ (V ω, Z ω)) W P -
        condMutualInfoRVReal U Z (fun ω ↦ (V ω, W ω)) P =
      condMutualInfoRVReal U V W P := by
  have hVW : AEMeasurable (fun ω ↦ (V ω, W ω)) P := hV.prodMk hW
  have hVZ : AEMeasurable (fun ω ↦ (V ω, Z ω)) P := hV.prodMk hZ
  have h1 := condMutualInfoRVReal_eq_cond_sub hU hVZ hW
  have h2 := condMutualInfoRVReal_eq_cond_sub hU hZ hVW
  have h3 := condMutualInfoRVReal_eq_cond_sub hU hV hW
  have hcond_assoc :
      condEntropyRVReal U (fun ω ↦ ((V ω, Z ω), W ω)) P =
        condEntropyRVReal U (fun ω ↦ (Z ω, (V ω, W ω))) P := by
    let e : (X_lag × X_deep) × X_block ≃ᵐ X_deep × (X_lag × X_block) :=
      { toFun := fun p ↦ (p.1.2, (p.1.1, p.2))
        invFun := fun q ↦ ((q.2.1, q.1), q.2.2)
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
        measurable_toFun := measurable_of_countable _
        measurable_invFun := measurable_of_countable _ }
    exact (condEntropyRVReal_comp_equiv_right e hU (hVZ.prodMk hW)).symm
  linarith

/-- **Second-order surprisal Markov approximation gap** (Section 3.1, `example_paper.tex:L320`;
Appendix B.2, `example_paper.tex:L1305`, `K = 1`):
`H(a_t | a_{t-1}) - H(a_t | (a_{t-1}, a_{t-2})) = I(a_t ; a_{t-2} | a_{t-1})`. -/
theorem gray_second_order_surprisal_gap {Ω A : Type*} [MeasurableSpace Ω]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {a_curr a_prev1 a_prev2 : Ω → A}
    (h0 : AEMeasurable a_curr P) (h1 : AEMeasurable a_prev1 P) (h2 : AEMeasurable a_prev2 P) :
    condEntropyRVReal a_curr a_prev1 P -
        condEntropyRVReal a_curr (fun ω ↦ (a_prev1 ω, a_prev2 ω)) P =
      condMutualInfoRVReal a_curr a_prev2 a_prev1 P := by
  have hswap :
      condEntropyRVReal a_curr (fun ω ↦ (a_prev2 ω, a_prev1 ω)) P =
        condEntropyRVReal a_curr (fun ω ↦ (a_prev1 ω, a_prev2 ω)) P := by
    let e : A × A ≃ᵐ A × A :=
      { toFun := Prod.swap
        invFun := Prod.swap
        left_inv := Prod.swap_swap
        right_inv := Prod.swap_swap
        measurable_toFun := measurable_of_countable _
        measurable_invFun := measurable_of_countable _ }
    exact (condEntropyRVReal_comp_equiv_right e h0 (h2.prodMk h1)).symm
  rw [condMutualInfoRVReal_eq_cond_sub h0 h2 h1, hswap]

/-- Empirical first-order cross-entropy rate `Ĥ₁` in bits/token
(Appendix B.2, `example_paper.tex:L1307`). -/
noncomputable def empiricalCondEntropyBase2Order1 {k n : ℕ} (P₁ : Matrix (Fin k) (Fin k) ℝ)
    (a : Fin (n + 2) → Fin k) : ℝ :=
  -(1 / ((n + 1 : ℕ) : ℝ)) *
    ∑ t : Fin (n + 1), Real.log (P₁ (a t.castSucc) (a t.succ)) / Real.log 2

/-- Empirical second-order cross-entropy rate `Ĥ₂` in bits/token
(Appendix B.2, `example_paper.tex:L1308`). -/
noncomputable def empiricalCondEntropyBase2Order2 {k n : ℕ}
    (P₂ : Fin k → Fin k → Fin k → ℝ) (a : Fin (n + 2) → Fin k) : ℝ :=
  -(1 / (n : ℝ)) *
    ∑ t : Fin n, Real.log (P₂ (a ⟨t.1 + 1, by omega⟩) (a ⟨t.1, by omega⟩)
      (a ⟨t.1 + 2, by omega⟩)) / Real.log 2

/-- Empirical conditional mutual information estimate `Î = Ĥ₁ - Ĥ₂` in bits/token
(Appendix B.2, `example_paper.tex:L1310`). -/
noncomputable def empiricalCondMutualInfoBase2 {k n : ℕ} (P₁ : Matrix (Fin k) (Fin k) ℝ)
    (P₂ : Fin k → Fin k → Fin k → ℝ) (a : Fin (n + 2) → Fin k) : ℝ :=
  empiricalCondEntropyBase2Order1 P₁ a - empiricalCondEntropyBase2Order2 P₂ a

theorem empiricalCondMutualInfoBase2_eq_sub {k n : ℕ} (P₁ : Matrix (Fin k) (Fin k) ℝ)
    (P₂ : Fin k → Fin k → Fin k → ℝ) (a : Fin (n + 2) → Fin k) :
    empiricalCondMutualInfoBase2 P₁ P₂ a =
      empiricalCondEntropyBase2Order1 P₁ a - empiricalCondEntropyBase2Order2 P₂ a := by rfl

/-- Proxy-model token-level surprisal `s_t = -log p_θ(x_t | x_{<t})`
(Section 2, `example_paper.tex:L250`). -/
noncomputable def tokenSurprisal (condProb : ℝ) : ℝ :=
  -Real.log condProb

theorem tokenSurprisal_def (condProb : ℝ) :
    tokenSurprisal condProb = -Real.log condProb := by rfl

@[simp]
theorem tokenSurprisal_apply (condProb : ℝ) :
    tokenSurprisal condProb = -Real.log condProb := by rfl

/-- Canonical `K`-th order Markov conditional distribution `p^K(x | w) = P(U = x, W = w) / P(W = w)`
matching the conditional law of `U` (`X₀`) given the recent `K`-block `W` (`X_{-K}^{-1}`)
(Appendix B.2, `example_paper.tex:L1288`). Defaults to `0` on null contexts `P(W = w) = 0`. -/
noncomputable def canonicalMarkovKernel {Ω X₀ X_block : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X₀] [MeasurableSpace X_block]
    (U : Ω → X₀) (W : Ω → X_block) (P : Measure Ω) (w : X_block) (x : X₀) : ℝ :=
  let ρ := P.map (fun ω ↦ (U ω, W ω))
  ρ.real {(x, w)} / ρ.snd.real {w}

theorem canonicalMarkovKernel_def {Ω X₀ X_block : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X₀] [MeasurableSpace X_block]
    (U : Ω → X₀) (W : Ω → X_block) (P : Measure Ω) (w : X_block) (x : X₀) :
    canonicalMarkovKernel U W P w x =
      (P.map (fun ω ↦ (U ω, W ω))).real {(x, w)} /
        (P.map (fun ω ↦ (U ω, W ω))).snd.real {w} := by rfl

/-- Conditional relative entropy rate `H_{p ‖ M_K}` of a source `(U, W, Z)` (`X₀`, `X_{-K}^{-1}`,
`X_{-\infty}^{-K-1}`) relative to an order-`K` Markov conditional kernel `M_K(· | w)`
(Appendix B.2, `example_paper.tex:L1288`). -/
noncomputable def markovApproxRelEntropy {Ω X₀ X_block X_past : Type*} [MeasurableSpace Ω]
    [Fintype X₀] [MeasurableSpace X₀] [Fintype X_block] [MeasurableSpace X_block]
    [Fintype X_past] [MeasurableSpace X_past]
    (U : Ω → X₀) (W : Ω → X_block) (Z : Ω → X_past)
    (M_K : X_block → X₀ → ℝ) (P : Measure Ω) : ℝ :=
  (-∑ w : X_block, ∑ x : X₀,
      (P.map (fun ω ↦ (U ω, W ω))).real {(x, w)} * Real.log (M_K w x)) -
    condEntropyRVReal U (fun ω ↦ (Z ω, W ω)) P

/-- **Gray's finite-order Markov variational optimality** (Appendix B.2, `example_paper.tex:L1288`,
Gray 2011 Corollaries 6.4.1–6.4.2 & 7.4.2–7.4.3): for any candidate order-`K` conditional kernel
`M_K` (`∀ w, IsProbDist (M_K w)`) absolutely continuous with respect to the source marginals,
`H_{p ‖ M_K}` decomposes as `I(X₀ ; X_{-\infty}^{-K-1} | X_{-K}^{-1})` plus the expected
row-wise KL divergence from `canonicalMarkovKernel U W P` to `M_K`, hence attains its minimum
`I(X₀ ; X_{-\infty}^{-K-1} | X_{-K}^{-1})` at `canonicalMarkovKernel U W P`. -/
theorem gray_markov_variational_optimality {Ω X₀ X_block X_past : Type*} [MeasurableSpace Ω]
    [Fintype X₀] [MeasurableSpace X₀] [MeasurableSingletonClass X₀]
    [Fintype X_block] [MeasurableSpace X_block] [MeasurableSingletonClass X_block]
    [Fintype X_past] [MeasurableSpace X_past] [MeasurableSingletonClass X_past]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → X₀} {W : Ω → X_block} {Z : Ω → X_past}
    (hU : AEMeasurable U P) (hW : AEMeasurable W P) (hZ : AEMeasurable Z P)
    {M_K : X_block → X₀ → ℝ} (hMK : ∀ w, IsProbDist (M_K w))
    (hsupp : ∀ w x, 0 < (P.map (fun ω ↦ (U ω, W ω))).real {(x, w)} → 0 < M_K w x) :
    let ρ := P.map (fun ω ↦ (U ω, W ω))
    let p_K := canonicalMarkovKernel U W P
    markovApproxRelEntropy U W Z p_K P = condMutualInfoRVReal U Z W P ∧
      markovApproxRelEntropy U W Z M_K P =
        condMutualInfoRVReal U Z W P +
          ∑ w : X_block, ρ.snd.real {w} * discreteKLDiv (p_K w) (M_K w) ∧
      condMutualInfoRVReal U Z W P ≤ markovApproxRelEntropy U W Z M_K P := by
  intro ρ p_K
  have hUW : AEMeasurable (fun ω ↦ (U ω, W ω)) P := hU.prodMk hW
  have : IsProbabilityMeasure ρ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hUW MeasurableSet.univ, Set.preimage_univ,
          measure_univ]⟩
  have hsnd_sum (w : X_block) : ρ.snd.real {w} = ∑ x : X₀, ρ.real {(x, w)} := by
    rw [Measure.real, Measure.snd_apply (measurableSet_singleton w),
      show Prod.snd ⁻¹' ({w} : Set X_block) =
          ((Finset.univ ×ˢ ({w} : Finset X_block) : Finset (X₀ × X_block)) :
            Set (X₀ × X_block)) by
        ext ⟨x', w'⟩; simp [eq_comm],
      ← sum_measure_singleton, Finset.sum_product_right, Finset.sum_singleton,
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ρ _]
    rfl
  have hzero_of_snd {w : X_block} (hw : ρ.snd.real {w} = 0) (x : X₀) : ρ.real {(x, w)} = 0 := by
    have hle : ρ.real {(x, w)} ≤ ρ.snd.real {w} := by
      rw [hsnd_sum w]
      exact Finset.single_le_sum (f := fun x' ↦ ρ.real {(x', w)})
        (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ x)
    exact le_antisymm (hle.trans_eq hw) measureReal_nonneg
  have hpK_apply (w : X_block) (x : X₀) : p_K w x = ρ.real {(x, w)} / ρ.snd.real {w} := rfl
  have hpK_cross : (-∑ w : X_block, ∑ x : X₀, ρ.real {(x, w)} * Real.log (p_K w x)) =
      condEntropyRVReal U W P := by
    have hcond : condEntropyRVReal U W P =
        ∑ w : X_block, ∑ x : X₀, ρ.real {(x, w)} * Real.log (ρ.snd.real {w} / ρ.real {(x, w)}) :=
      rfl
    rw [hcond, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hpK_apply]
    by_cases hxw : ρ.real {(x, w)} = 0
    · simp [hxw]
    · calc
        -(ρ.real {(x, w)} * Real.log (ρ.real {(x, w)} / ρ.snd.real {w}))
            = ρ.real {(x, w)} * (-Real.log (ρ.real {(x, w)} / ρ.snd.real {w})) := by ring
        _ = ρ.real {(x, w)} * Real.log (ρ.snd.real {w} / ρ.real {(x, w)}) := by
              rw [← Real.log_inv, inv_div]
  have hcmi := condMutualInfoRVReal_eq_cond_sub hU hZ hW
  have hopt : markovApproxRelEntropy U W Z p_K P = condMutualInfoRVReal U Z W P := by
    have hm : markovApproxRelEntropy U W Z p_K P =
        (-∑ w : X_block, ∑ x : X₀, ρ.real {(x, w)} * Real.log (p_K w x)) -
          condEntropyRVReal U (fun ω ↦ (Z ω, W ω)) P := rfl
    linarith
  have hpyth : (-∑ w : X_block, ∑ x : X₀, ρ.real {(x, w)} * Real.log (M_K w x)) =
      condEntropyRVReal U W P +
        ∑ w : X_block, ρ.snd.real {w} * discreteKLDiv (p_K w) (M_K w) := by
    rw [← hpK_cross, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : ρ.snd.real {w} = 0
    · simp [hw, hzero_of_snd hw]
    · have hw_pos : 0 < ρ.snd.real {w} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hw)
      rw [discreteKLDiv_eq_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
        ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hpK_apply]
      by_cases hxw : ρ.real {(x, w)} = 0
      · simp [hxw]
      · have hxw_pos : 0 < ρ.real {(x, w)} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hxw)
        have hMK_pos : 0 < M_K w x := hsupp w x hxw_pos
        have hmul : ρ.snd.real {w} * (ρ.real {(x, w)} / ρ.snd.real {w} *
            Real.log (ρ.real {(x, w)} / ρ.snd.real {w} / M_K w x)) =
            ρ.real {(x, w)} * Real.log ((ρ.real {(x, w)} / ρ.snd.real {w}) / M_K w x) := by
          field_simp [hw_pos.ne']
        rw [hmul, Real.log_div (div_pos hxw_pos hw_pos).ne' hMK_pos.ne']
        ring
  have hkl_nn : 0 ≤ ∑ w : X_block, ρ.snd.real {w} * discreteKLDiv (p_K w) (M_K w) := by
    refine Finset.sum_nonneg fun w _ ↦ ?_
    by_cases hw : ρ.snd.real {w} = 0
    · simp [hw]
    · have hw_pos : 0 < ρ.snd.real {w} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hw)
      refine mul_nonneg hw_pos.le (discreteKLDiv_nonneg ?_ (hMK w).nonneg ?_ (hMK w).sum_eq_one ?_)
      · intro x; rw [hpK_apply]; exact div_nonneg measureReal_nonneg hw_pos.le
      · simp_rw [hpK_apply]
        rw [← Finset.sum_div, ← hsnd_sum w, div_self hw_pos.ne']
      · intro x hMK0
        rw [hpK_apply]
        have hxw0 : ρ.real {(x, w)} = 0 := by
          by_contra hne
          have hpos : 0 < M_K w x := hsupp w x (lt_of_le_of_ne measureReal_nonneg (Ne.symm hne))
          linarith
        simp [hxw0]
  have hdecomp : markovApproxRelEntropy U W Z M_K P =
      condMutualInfoRVReal U Z W P +
        ∑ w : X_block, ρ.snd.real {w} * discreteKLDiv (p_K w) (M_K w) := by
    have hm : markovApproxRelEntropy U W Z M_K P =
        (-∑ w : X_block, ∑ x : X₀, ρ.real {(x, w)} * Real.log (M_K w x)) -
          condEntropyRVReal U (fun ω ↦ (Z ω, W ω)) P := rfl
    linarith
  exact ⟨hopt, hdecomp, by linarith⟩

end GrayMarkovOrderGap

end Papers.arxiv_2510_07500
