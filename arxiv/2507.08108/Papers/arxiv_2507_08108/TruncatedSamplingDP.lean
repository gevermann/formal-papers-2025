module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeganeh Alimohammadi, Kiana Asgari,
   "Mallows Model with Learned Distance Metrics: Sampling and Maximum Likelihood Estimation",
   arXiv:2507.08108, https://arxiv.org/abs/2507.08108. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Title: Mallows Model with Learned Distance Metrics: Sampling and Maximum Likelihood Estimation
Authors: Yeganeh Alimohammadi, Kiana Asgari
Source: arXiv:2507.08108 (v1), https://arxiv.org/abs/2507.08108
Copyright: Copyright © 2025 Yeganeh Alimohammadi, Kiana Asgari
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode)
Disclaimer of warranties: Provided as-is without warranties (see CC BY 4.0 Section 5).
Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from the source.
Non-endorsement notice: Neither the authors nor the licensor endorse this adaptation.
-/

public import «Papers».arxiv_2507_08108.TruncatedSamplingTable

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset

/-!
# DP Permanent Identity, Backward Sequential Sampler, and Lemma 3.4 (`arXiv:2507.08108v1`)

This module formalizes the terminal permanent identity (`Algorithm 2`), the backward sequential
dynamic programming sampler (`Algorithm 3`, `\label{alg:sample_dp}`), and the complete correctness
and transition-count complexity bounds of Lemma 3.4 (`\label{thm:DP}`) in Section 3.3 and
Appendices C.3–C.5 under standard Lean axioms:

1. **Terminal permanent identity**: `isValidPartialPerm_full_iff`, `dpTable_last_eq_permanent`
   showing $\mathrm{DP}[n][s_{\mathrm{init}}] = \mathrm{per}(A_n^{(k)})$ for all $n, k \in
   \mathbb{N}$, and `dpTable_last_pos`.
2. **Active predecessors and single-step transition `PMF`**: `dpActivePreds` and `dpStepPMF`
   selecting predecessor states `(s_old, j)` with probability proportional to
   $\mathrm{DP}[i][s_{\mathrm{old}}] \, A_n^{(k)}[j, i]$.
3. **Recursive backward sampler (`Algorithm 3`)**: `dpBackwardPartialPMF`, `dpSamplePMF`, and
   `dpSampleMeasure`, with exact mass formula `dpBackwardPartialPMF_apply` and distribution
   identities `dpSamplePMF_eq_truncatedMallowsPMF` and `dpSampleMeasure_eq_truncatedMallowsMeasure`.
4. **Transition complexity bounds, Lemma 3.4, and complexity counterexamples**:
   `dpForwardTransitionCount` bounded by $n (k + 1) \binom{2k}{k}$
   (`dpForwardTransitionCount_le`) and $n (k + 1) 4^k$ (`dpForwardTransitionCount_le_four_pow`),
   backward step bound $n (k + 1)$ (`dpBackwardTransitionCount_le`), combined statement
   `dp_permanent_and_sampling_correctness`, exact interior predecessor count $k + 1$
   (`card_dpPredTransitions_dpInitState_eq`), lower bound `dpForwardTransitionCount_ge_explicit`,
   and `counterexample_lemma34_dp_complexity`.

## Main declarations

* `Papers.«arxiv-2507.08108».isValidPartialPerm_full_iff`,
  `Papers.«arxiv-2507.08108».dpTable_last_eq_permanent`,
  `Papers.«arxiv-2507.08108».dpTable_last_pos`.
* `Papers.«arxiv-2507.08108».dpActivePreds`,
  `Papers.«arxiv-2507.08108».dpStepPMF`,
  `Papers.«arxiv-2507.08108».dpBackwardPartialPMF`,
  `Papers.«arxiv-2507.08108».dpBackwardPartialPMF_apply`.
* `Papers.«arxiv-2507.08108».dpSamplePMF`,
  `Papers.«arxiv-2507.08108».dpSampleMeasure`,
  `Papers.«arxiv-2507.08108».dpSamplePMF_eq_truncatedMallowsPMF`,
  `Papers.«arxiv-2507.08108».dpSampleMeasure_eq_truncatedMallowsMeasure`.
* `Papers.«arxiv-2507.08108».dpForwardTransitionCount`,
  `Papers.«arxiv-2507.08108».dpForwardTransitionCount_le`,
  `Papers.«arxiv-2507.08108».dpForwardTransitionCount_le_four_pow`,
  `Papers.«arxiv-2507.08108».dpBackwardTransitionCount_le`,
  `Papers.«arxiv-2507.08108».dp_permanent_and_sampling_correctness`,
  `Papers.«arxiv-2507.08108».card_dpPredTransitions_dpInitState_eq`,
  `Papers.«arxiv-2507.08108».dpForwardTransitionCount_ge_explicit`,
  `Papers.«arxiv-2507.08108».counterexample_lemma34_dp_complexity`.

## Source correspondence

Corresponds to `arXiv:2507.08108v1`:

* `text/sampling.tex` (`\label{sec:samplingDP}`, `\label{thm:DP}`, lines 116–144).
* `text/appendix.tex` (`\label{sec:dp construct}`, `\label{sec:dp proof}`, `\label{alg:sample_dp}`,
  lines 1266–1373, 1417–1450).

## Formalization notes

* Lemma 3.4 (`text/sampling.tex`, line 134) states Algorithm 2 runs in
  $O\bigl(n \binom{2k}{k}\bigr)$ time (omitting the factor $k$ present in Appendix C
  `text/appendix.tex`, lines 1270 and 1363), and states Algorithm 3 samples in $O(nk)$ time even
  though Algorithm 3 pseudocode (`text/appendix.tex`, line 1435) scans all states in
  `DP[ℓ - 1][·]` rather than restricting to predecessors of `s_current`.
* Appendix C (`text/appendix.tex`, lines 1270 and 1360) claims each DP state has at most $k$
  predecessors, whereas `dpPredTransitions n k i (dpInitState k)` has exact cardinality $k + 1$ at
  interior rows (`card_dpPredTransitions_dpInitState_eq`), and Algorithm 2's $2k$-bit left shift
  (`text/appendix.tex`, lines 1252, 1396–1402) omits column $\ell - k$ (`b = 0`).
* `counterexample_lemma34_dp_complexity` establishes concrete predecessor-count and forward-count
  refutations together with the universal lower bound showing `dpForwardTransitionCount n k`
  cannot be bounded by $O\bigl(n \binom{2k}{k}\bigr)$.
-/

@[expose] public section

namespace Papers.arxiv_2507_08108

open scoped BigOperators ENNReal Matrix
open Finset MeasureTheory

/-! ### 1. Terminal Permanent Identity -/

/-- Full-length characterization at layer `n`: valid partial permutations reaching `dpInitState k`
are precisely injective $k$-banded maps `Fin n → Fin n`. -/
theorem isValidPartialPerm_full_iff (n k : ℕ) (f : Fin n → Fin n) :
    (IsValidPartialPerm n k n f ∧ partialPermStateVec k n f = (dpInitState k).vec) ↔
      Function.Injective f ∧ ∀ r : Fin n, coordAbsDiff (f r) r ≤ (k : ℝ) := by
  constructor
  · rintro ⟨⟨hinj, hband, _⟩, _⟩
    refine ⟨hinj, fun r ↦ ?_⟩
    have hr := hband r
    have h₁ : ((f r : ℤ) - (r : ℤ) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (by omega : (f r : ℤ) - (r : ℤ) ≤ (k : ℤ))
    have h₂ : ((r : ℤ) - (f r : ℤ) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (by omega : (r : ℤ) - (f r : ℤ) ≤ (k : ℤ))
    push_cast at h₁ h₂
    rw [coordAbsDiff_def, abs_sub_le_iff]
    exact ⟨h₁, h₂⟩
  · rintro ⟨hinj, hband⟩
    have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩
    have hband_int : ∀ r : Fin n, Int.natAbs ((f r : ℤ) - (r : ℤ)) ≤ k := fun r ↦ by
      have hr := hband r
      rw [coordAbsDiff_def, abs_sub_le_iff] at hr
      have h₁ : (((f r : ℤ) - (r : ℤ) : ℤ) : ℝ) ≤ ((k : ℤ) : ℝ) := by push_cast; exact hr.1
      have h₂ : (((r : ℤ) - (f r : ℤ) : ℤ) : ℝ) ≤ ((k : ℤ) : ℝ) := by push_cast; exact hr.2
      have hi₁ : (f r : ℤ) - (r : ℤ) ≤ (k : ℤ) := Int.cast_le.mp h₁
      have hi₂ : (r : ℤ) - (f r : ℤ) ≤ (k : ℤ) := Int.cast_le.mp h₂
      omega
    refine ⟨⟨hinj, hband_int, fun j _ ↦ hbij.2 j⟩, ?_⟩
    ext t
    rw [partialPermStateVec, dpInitState_vec]
    congr 1
    refine propext ⟨fun h ↦ ?_, fun hlt ↦ ?_⟩
    · rcases h with hneg | ⟨r, hr⟩
      · omega
      · have := (f r).isLt
        omega
    · rcases lt_or_ge ((n : ℤ) - (k : ℤ) + (t : ℤ)) 0 with hneg | hnonneg
      · exact Or.inl hneg
      · right
        let j : Fin n := ⟨Int.toNat ((n : ℤ) - (k : ℤ) + (t : ℤ)), by omega⟩
        obtain ⟨r, hr⟩ := hbij.2 j
        exact ⟨r, by rw [hr]; dsimp [j]; omega⟩

/-- Terminal permanent identity for the forward DP pass: for all $n, k \in \mathbb{N}$ and
$\alpha, \beta \in \mathbb{R}$, $\mathrm{DP}[n][s_{\mathrm{init}}] = \mathrm{per}(A_n^{(k)})$. -/
theorem dpTable_last_eq_permanent (n k : ℕ) (α β : ℝ) :
    dpTable n k α β (Fin.last n) (dpInitState k) =
      (truncatedMallowsMatrix n (k : ℝ) α β).permanent := by
  have hlast : (Fin.last n) = ⟨n, Nat.lt_succ_self n⟩ := rfl
  rw [hlast, dpTable_eq_sum_partialPerms n k α β le_rfl (dpInitState k), Matrix.permanent]
  have hsplit := (Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Equiv.Perm (Fin n)))
    (fun π ↦ ∀ r : Fin n, coordAbsDiff (π r) r ≤ (k : ℝ))
    (fun π ↦ ∏ r : Fin n, truncatedMallowsMatrix n (k : ℝ) α β (π r) r)).symm
  rw [hsplit]
  have hzero : ∑ π ∈ Finset.univ.filter
      (fun π : Equiv.Perm (Fin n) ↦ ¬∀ r : Fin n, coordAbsDiff (π r) r ≤ (k : ℝ)),
      (∏ r : Fin n, truncatedMallowsMatrix n (k : ℝ) α β (π r) r) = 0 := by
    refine Finset.sum_eq_zero fun π hπ ↦ ?_
    have hnot := (Finset.mem_filter.mp hπ).2
    simp only [prod_truncatedMallowsMatrix_eq, hnot, ↓reduceIte]
  rw [hzero, add_zero]
  symm
  refine Finset.sum_bij
    (fun (π : Equiv.Perm (Fin n)) _ ↦ (π : Fin n → Fin n))
    (fun π hπ ↦ ?_)
    (fun π₁ _ π₂ _ h ↦ DFunLike.coe_injective h)
    (fun f hf ↦ ?_)
    (fun π hπ ↦ ?_)
  · have hband := (Finset.mem_filter.mp hπ).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (isValidPartialPerm_full_iff n k π).mpr ⟨π.injective, hband⟩⟩
  · obtain ⟨hinj, hband⟩ := (isValidPartialPerm_full_iff n k f).mp (Finset.mem_filter.mp hf).2
    let π : Equiv.Perm (Fin n) :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)
    exact ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r ↦ hband r⟩, rfl⟩
  · have hband := (Finset.mem_filter.mp hπ).2
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [truncatedMallowsMatrix_apply]
    have hr := hband r
    split_ifs
    rfl

/-- Strict positivity of `dpTable n k α β (Fin.last n) (dpInitState k)`. -/
theorem dpTable_last_pos (n k : ℕ) (α β : ℝ) :
    0 < dpTable n k α β (Fin.last n) (dpInitState k) := by
  rw [dpTable_last_eq_permanent]
  exact permanent_truncatedMallowsMatrix_pos n (Nat.cast_nonneg k) α β

/-! ### 2. Active Predecessors and Single-Step Backward Transition `PMF` -/

/-- Active predecessor transitions `(s_old, j)` into `s_curr` at row `i < n` having strictly
positive cumulative weight `0 < dpTable[i][s_old]`. -/
noncomputable def dpActivePreds (n k i : ℕ) (hi : i < n) (α β : ℝ)
    (s_curr : DPState k) : Finset (DPState k × Fin n) := by
  classical
  exact (dpPredTransitions n k i s_curr).filter
    fun p ↦ 0 < dpTable n k α β ⟨i, Nat.lt_succ_of_lt hi⟩ p.1

@[simp, grind =]
theorem mem_dpActivePreds {n k i : ℕ} {hi : i < n} {α β : ℝ} {s_curr : DPState k}
    {p : DPState k × Fin n} :
    p ∈ dpActivePreds n k i hi α β s_curr ↔
      p ∈ dpPredTransitions n k i s_curr ∧
        0 < dpTable n k α β ⟨i, Nat.lt_succ_of_lt hi⟩ p.1 := by
  classical
  simp [dpActivePreds]

private lemma sum_dpActivePreds_eq {n k i : ℕ} (hi : i < n) (α β : ℝ) (s_curr : DPState k) :
    (∑ p ∈ dpActivePreds n k i hi α β s_curr,
        dpTable n k α β ⟨i, Nat.lt_succ_of_lt hi⟩ p.1 * mallowsMatrix n α β p.2 ⟨i, hi⟩) =
      dpTable n k α β ⟨i + 1, Nat.succ_lt_succ hi⟩ s_curr := by
  classical
  rw [dpTable_succ n k α β hi s_curr, dpActivePreds]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (dpPredTransitions n k i s_curr)
    (fun p ↦ 0 < dpTable n k α β ⟨i, Nat.lt_succ_of_lt hi⟩ p.1)
    (fun p ↦ dpTable n k α β ⟨i, Nat.lt_succ_of_lt hi⟩ p.1 *
      mallowsMatrix n α β p.2 ⟨i, hi⟩)).symm
  rw [hsplit]
  have hzero : ∑ p ∈ (dpPredTransitions n k i s_curr).filter
      (fun p ↦ ¬0 < dpTable n k α β ⟨i, Nat.lt_succ_of_lt hi⟩ p.1),
      dpTable n k α β ⟨i, Nat.lt_succ_of_lt hi⟩ p.1 * mallowsMatrix n α β p.2 ⟨i, hi⟩ = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hnot := (Finset.mem_filter.mp hp).2
    have hnn := dpTable_nonneg n k α β ⟨i, Nat.lt_succ_of_lt hi⟩ p.1
    have heq0 : dpTable n k α β ⟨i, Nat.lt_succ_of_lt hi⟩ p.1 = 0 := by linarith
    simp [heq0]
  linarith

/-- Single-step backward transition `PMF` over active predecessors of `(i + 1, s_curr)`. -/
noncomputable def dpStepPMF {n k i : ℕ} (hi : i < n) (α β : ℝ) (s_curr : DPState k)
    (hpos : 0 < dpTable n k α β ⟨i + 1, Nat.succ_lt_succ hi⟩ s_curr) :
    PMF {p : DPState k × Fin n // p ∈ dpActivePreds n k i hi α β s_curr} :=
  PMF.ofFintype
    (fun q ↦ ENNReal.ofReal
      ((dpTable n k α β ⟨i, Nat.lt_succ_of_lt hi⟩ q.val.1 *
          mallowsMatrix n α β q.val.2 ⟨i, hi⟩) /
        dpTable n k α β ⟨i + 1, Nat.succ_lt_succ hi⟩ s_curr))
    (by
      have hnn : ∀ q ∈ (Finset.univ :
          Finset {p : DPState k × Fin n // p ∈ dpActivePreds n k i hi α β s_curr}),
          0 ≤ (dpTable n k α β ⟨i, Nat.lt_succ_of_lt hi⟩ q.val.1 *
              mallowsMatrix n α β q.val.2 ⟨i, hi⟩) /
            dpTable n k α β ⟨i + 1, Nat.succ_lt_succ hi⟩ s_curr := fun q _ ↦
        div_nonneg (mul_nonneg (dpTable_nonneg _ _ _ _ _ _) (mallowsMatrix_pos _ _ _ _ _).le)
          hpos.le
      rw [← ENNReal.ofReal_sum_of_nonneg hnn, ← Finset.sum_div]
      have hsum_sub : (∑ q : {p // p ∈ dpActivePreds n k i hi α β s_curr},
          dpTable n k α β ⟨i, Nat.lt_succ_of_lt hi⟩ q.val.1 *
            mallowsMatrix n α β q.val.2 ⟨i, hi⟩) =
          ∑ p ∈ dpActivePreds n k i hi α β s_curr,
            dpTable n k α β ⟨i, Nat.lt_succ_of_lt hi⟩ p.1 *
              mallowsMatrix n α β p.2 ⟨i, hi⟩ :=
        Finset.sum_coe_sort (dpActivePreds n k i hi α β s_curr)
          (fun p ↦ dpTable n k α β ⟨i, Nat.lt_succ_of_lt hi⟩ p.1 *
            mallowsMatrix n α β p.2 ⟨i, hi⟩)
      rw [hsum_sub, sum_dpActivePreds_eq hi α β s_curr, div_self hpos.ne', ENNReal.ofReal_one])

/-! ### 2. Recursive Backward Sampler (Algorithm 3) and Distribution Correctness -/

/-- Recursive backward sequential sampler generating partial assignments `Fin m → Fin n` from
any positive-weight DP state `(m, s)`. -/
noncomputable def dpBackwardPartialPMF (n k : ℕ) (α β : ℝ) :
    ∀ (m : ℕ) (hm : m ≤ n) (s : DPState k),
      0 < dpTable n k α β ⟨m, Nat.lt_succ_of_le hm⟩ s → PMF (Fin m → Fin n)
  | 0, _, _, _ => PMF.pure (fun r ↦ r.elim0)
  | i + 1, hm, s_curr, hpos =>
    (dpStepPMF (Nat.lt_of_succ_le hm) α β s_curr hpos).bind fun q ↦
      (dpBackwardPartialPMF n k α β i (Nat.le_of_succ_le hm) q.val.1
        (mem_dpActivePreds.mp q.property).2).map fun f ↦ finTupleSnoc f q.val.2

/-- Exact probability mass formula for `dpBackwardPartialPMF` at any layer `m ≤ n`. -/
theorem dpBackwardPartialPMF_apply (n k : ℕ) (α β : ℝ) :
    ∀ (m : ℕ) (hm : m ≤ n) (s : DPState k)
      (hpos : 0 < dpTable n k α β ⟨m, Nat.lt_succ_of_le hm⟩ s) (g : Fin m → Fin n),
      dpBackwardPartialPMF n k α β m hm s hpos g =
        if IsValidPartialPerm n k m g ∧ partialPermStateVec k m g = s.vec then
          ENNReal.ofReal
            ((∏ r : Fin m, mallowsMatrix n α β (g r) ⟨r.val, Nat.lt_of_lt_of_le r.isLt hm⟩) /
              dpTable n k α β ⟨m, Nat.lt_succ_of_le hm⟩ s)
        else 0
  | 0, hm, s, hpos, g => by
    have hs : s = dpInitState k := by
      by_contra hne
      rw [show (⟨0, Nat.lt_succ_of_le hm⟩ : Fin (n + 1)) = 0 from rfl, dpTable_zero,
        ite_eq_right hne] at hpos
      exact lt_irrefl 0 hpos
    subst hs
    have hg : g = (fun r : Fin 0 ↦ r.elim0) := Subsingleton.elim g _
    subst hg
    rw [dpBackwardPartialPMF, PMF.pure_apply, ite_eq_left rfl,
      ite_eq_left ⟨isValidPartialPerm_zero n k _, partialPermStateVec_zero k _⟩,
      show (⟨0, Nat.lt_succ_of_le hm⟩ : Fin (n + 1)) = 0 from rfl, dpTable_zero,
      ite_eq_left rfl]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, div_one, ENNReal.ofReal_one]
  | i + 1, hm, s_curr, hpos, g => by
    classical
    have hi : i < n := Nat.lt_of_succ_le hm
    simp only [dpBackwardPartialPMF, PMF.bind_apply, tsum_fintype]
    let f₀ := finTupleInit g
    let j₀ := g (Fin.last i)
    have hsnoc : finTupleSnoc f₀ j₀ = g := finTupleSnoc_init_last g
    have hmap_eval : ∀ q : {p // p ∈ dpActivePreds n k i hi α β s_curr},
        ((dpBackwardPartialPMF n k α β i hi.le q.val.1
            (mem_dpActivePreds.mp q.property).2).map (fun f ↦ finTupleSnoc f q.val.2)) g =
          if q.val.2 = j₀ then
            dpBackwardPartialPMF n k α β i hi.le q.val.1
              (mem_dpActivePreds.mp q.property).2 f₀
          else 0 := by
      intro q
      rw [PMF.map_apply, tsum_fintype]
      split_ifs with hjq
      · refine (Finset.sum_eq_single f₀ (fun f' _ hf' ↦ ?_) (fun hnot ↦
          absurd (Finset.mem_univ f₀) hnot)).trans ?_
        · have hne : g ≠ finTupleSnoc f' q.val.2 := by
            intro heq
            apply hf'
            simpa [f₀] using (congrArg finTupleInit heq).symm
          simp [hne]
        · rw [hjq, hsnoc, ite_eq_left rfl]
      · refine Finset.sum_eq_zero fun f' _ ↦ ?_
        have hne : g ≠ finTupleSnoc f' q.val.2 := by
          intro heq
          apply hjq
          simpa [j₀] using (congrFun heq (Fin.last i)).symm
        simp [hne]
    simp_rw [hmap_eval]
    by_cases hg_ok : IsValidPartialPerm n k (i + 1) g ∧
        partialPermStateVec k (i + 1) g = s_curr.vec
    · rw [ite_eq_left hg_ok]
      have hg_ok' : IsValidPartialPerm n k (i + 1) (finTupleSnoc f₀ j₀) ∧
          partialPermStateVec k (i + 1) (finTupleSnoc f₀ j₀) = s_curr.vec := by
        simpa [hsnoc] using hg_ok
      obtain ⟨hf₀_val, b, hj₀, hfalse, hupd⟩ :=
        (isValidPartialPerm_snoc_and_stateVec_iff hi f₀ j₀ s_curr.vec).mp hg_ok'
      let s_old : DPState k := ⟨partialPermStateVec k i f₀, card_partialPermStateVec hi.le hf₀_val⟩
      have htrans : (s_old, j₀) ∈ dpPredTransitions n k i s_curr :=
        mem_dpPredTransitions.mpr ⟨b, hj₀, hfalse, hupd⟩
      have hs_old_pos : 0 < dpTable n k α β ⟨i, Nat.lt_succ_of_lt hi⟩ s_old := by
        rw [dpTable_eq_sum_partialPerms n k α β hi.le s_old]
        refine Finset.sum_pos' (fun f _ ↦ Finset.prod_nonneg fun r _ ↦
          (mallowsMatrix_pos n α β (f r) _).le) ⟨f₀, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf₀_val, rfl⟩
        · exact Finset.prod_pos fun r _ ↦ mallowsMatrix_pos n α β (f₀ r) _
      let q₀ : {p // p ∈ dpActivePreds n k i hi α β s_curr} :=
        ⟨(s_old, j₀), mem_dpActivePreds.mpr ⟨htrans, hs_old_pos⟩⟩
      refine (Finset.sum_eq_single q₀ (fun q _ hq ↦ ?_)
        (fun hnot ↦ absurd (Finset.mem_univ q₀) hnot)).trans ?_
      · by_cases hjq : q.val.2 = j₀
        · rw [ite_eq_left hjq, dpBackwardPartialPMF_apply n k α β i hi.le q.val.1 _ f₀]
          have hs_ne : partialPermStateVec k i f₀ ≠ q.val.1.vec := by
            intro heq
            apply hq
            exact Subtype.ext (Prod.ext (DPState.ext heq.symm) hjq)
          simp [hs_ne]
        · simp [hjq]
      · simp only [q₀, ↓reduceIte, dpStepPMF, PMF.ofFintype_apply]
        rw [dpBackwardPartialPMF_apply n k α β i hi.le s_old hs_old_pos f₀]
        have hf₀_ok : IsValidPartialPerm n k i f₀ ∧ partialPermStateVec k i f₀ = s_old.vec :=
          ⟨hf₀_val, rfl⟩
        rw [ite_eq_left hf₀_ok, ← ENNReal.ofReal_mul (div_nonneg
          (mul_nonneg hs_old_pos.le (mallowsMatrix_pos _ _ _ _ _).le) hpos.le)]
        congr 1
        have hprod : (∏ r : Fin (i + 1), mallowsMatrix n α β (g r)
            ⟨r.val, Nat.lt_of_lt_of_le r.isLt hm⟩) =
            (∏ r : Fin i, mallowsMatrix n α β (f₀ r) ⟨r.val, Nat.lt_trans r.isLt hi⟩) *
              mallowsMatrix n α β j₀ ⟨i, hi⟩ := by
          have hg_prod : (∏ r : Fin (i + 1), mallowsMatrix n α β (g r)
              ⟨r.val, Nat.lt_of_lt_of_le r.isLt hm⟩) =
              ∏ r : Fin (i + 1), mallowsMatrix n α β (finTupleSnoc f₀ j₀ r)
                ⟨r.val, Nat.lt_of_lt_of_le r.isLt hm⟩ :=
            Finset.prod_congr rfl fun r _ ↦ by rw [hsnoc]
          rw [hg_prod, Fin.prod_univ_castSucc]
          simp
        rw [hprod]
        field_simp [hs_old_pos.ne', hpos.ne']
    · rw [ite_eq_right hg_ok]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      by_cases hjq : q.val.2 = j₀
      · rw [ite_eq_left hjq, dpBackwardPartialPMF_apply n k α β i hi.le q.val.1 _ f₀]
        have hnot_f₀ : ¬(IsValidPartialPerm n k i f₀ ∧
            partialPermStateVec k i f₀ = q.val.1.vec) := by
          rintro ⟨hf₀_val, hf₀_vec⟩
          obtain ⟨b, hj, hfalse, hupd⟩ :=
            mem_dpPredTransitions.mp (mem_dpActivePreds.mp q.property).1
          rw [hjq] at hj
          rw [← hf₀_vec] at hfalse hupd
          have hg_ok' := (isValidPartialPerm_snoc_and_stateVec_iff hi f₀ j₀ s_curr.vec).mpr
            ⟨hf₀_val, b, hj, hfalse, hupd⟩
          rw [hsnoc] at hg_ok'
          exact hg_ok hg_ok'
        rw [ite_eq_right hnot_f₀, mul_zero]
      · simp [hjq]

/-- Conversion of a full assignment `g : Fin n → Fin n` into a permutation in `Equiv.Perm (Fin n)`
(equal to `Equiv.ofBijective g` whenever `g` is injective, as holds on the entire support of
`dpBackwardPartialPMF` at layer `n`). -/
noncomputable def permOfFullAssignment (n : ℕ) (g : Fin n → Fin n) : Equiv.Perm (Fin n) := by
  classical
  exact if hg : Function.Injective g then
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg, rfl⟩)
  else 1

/-- Complete backward DP sampler `dpSamplePMF n k α β`, starting at `(Fin.last n, dpInitState k)`
and outputting a permutation in `Equiv.Perm (Fin n)`. -/
noncomputable def dpSamplePMF (n k : ℕ) (α β : ℝ) : PMF (Equiv.Perm (Fin n)) :=
  (dpBackwardPartialPMF n k α β n le_rfl (dpInitState k) (dpTable_last_pos n k α β)).map
    (permOfFullAssignment n)

/-- Probability measure on `Equiv.Perm (Fin n)` induced by `dpSamplePMF`. -/
noncomputable def dpSampleMeasure (n k : ℕ) (α β : ℝ) : Measure (Equiv.Perm (Fin n)) :=
  (dpSamplePMF n k α β).toMeasure

/-- Sampling correctness for the backward DP pass: `dpSamplePMF n k α β` equals the
bandwidth-$k$ truncated Mallows `PMF` `truncatedMallowsPMF n (k : ℝ) α β` for all
$n, k \in \mathbb{N}$. -/
theorem dpSamplePMF_eq_truncatedMallowsPMF (n k : ℕ) (α β : ℝ) :
    dpSamplePMF n k α β = truncatedMallowsPMF n (k : ℝ) α β (Nat.cast_nonneg k) := by
  classical
  ext π
  rw [dpSamplePMF, PMF.map_apply, tsum_fintype, truncatedMallowsPMF, PMF.ofFintype_apply]
  refine (Finset.sum_eq_single (π : Fin n → Fin n) (fun g _ hg_ne ↦ ?_)
    (fun hnot ↦ absurd (Finset.mem_univ _) hnot)).trans ?_
  · split_ifs with hperm
    · rw [dpBackwardPartialPMF_apply]
      split_ifs with hg_ok
      · exfalso
        apply hg_ne
        have hinj : Function.Injective g := hg_ok.1.1
        have hcoe : ((permOfFullAssignment n g : Equiv.Perm (Fin n)) : Fin n → Fin n) = g := by
          simp [permOfFullAssignment, hinj]
        rw [← hcoe, ← hperm]
      · rfl
    · rfl
  · have hperm_self : permOfFullAssignment n (π : Fin n → Fin n) = π := by
      ext r
      simp [permOfFullAssignment, π.injective]
    rw [ite_eq_left hperm_self.symm, dpBackwardPartialPMF_apply]
    have hlast_eq : dpTable n k α β ⟨n, Nat.lt_succ_of_le le_rfl⟩ (dpInitState k) =
        (truncatedMallowsMatrix n (k : ℝ) α β).permanent :=
      dpTable_last_eq_permanent n k α β
    rw [hlast_eq, truncatedMallowsWeight_def, prod_truncatedMallowsMatrix_eq]
    by_cases hband : ∀ r : Fin n, coordAbsDiff (π r) r ≤ (k : ℝ)
    · have hg_ok : IsValidPartialPerm n k n (π : Fin n → Fin n) ∧
          partialPermStateVec k n (π : Fin n → Fin n) = (dpInitState k).vec :=
        (isValidPartialPerm_full_iff n k π).mpr ⟨π.injective, hband⟩
      rw [ite_eq_left hg_ok, ite_eq_left hband, prod_mallowsMatrix_eq_mallowsWeight]
    · have hg_not : ¬(IsValidPartialPerm n k n (π : Fin n → Fin n) ∧
          partialPermStateVec k n (π : Fin n → Fin n) = (dpInitState k).vec) :=
        fun h ↦ hband ((isValidPartialPerm_full_iff n k π).mp h).2
      rw [ite_eq_right hg_not, ite_eq_right hband, zero_div, ENNReal.ofReal_zero]

/-- Measure-level sampling correctness: `dpSampleMeasure` equals `truncatedMallowsMeasure`. -/
theorem dpSampleMeasure_eq_truncatedMallowsMeasure (n k : ℕ) (α β : ℝ) :
    dpSampleMeasure n k α β =
      truncatedMallowsMeasure n (k : ℝ) α β (Nat.cast_nonneg k) := by
  rw [dpSampleMeasure, dpSamplePMF_eq_truncatedMallowsPMF]
  rfl

/-! ### 3. Transition Complexity Bounds and Lemma 3.4 -/

/-- Total number of predecessor transitions evaluated across all $n$ layers during the forward DP
table construction. -/
def dpForwardTransitionCount (n k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, ∑ s : DPState k, (dpPredTransitions n k i s).card

/-- Forward DP transition bound: `dpForwardTransitionCount n k ≤ n * (k + 1) * Nat.choose (2 * k)
k`. -/
theorem dpForwardTransitionCount_le (n k : ℕ) :
    dpForwardTransitionCount n k ≤ n * (k + 1) * Nat.choose (2 * k) k := by
  rw [dpForwardTransitionCount]
  calc
    (∑ i ∈ Finset.range n, ∑ s : DPState k, (dpPredTransitions n k i s).card)
      ≤ ∑ _i ∈ Finset.range n, ∑ _s : DPState k, (k + 1) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun s _ ↦ card_dpPredTransitions_le n k i s
    _ = n * (Fintype.card (DPState k) * (k + 1)) := by simp
    _ = n * (k + 1) * Nat.choose (2 * k) k := by rw [card_dpState]; ring

/-- Exponential-base forward DP transition bound `dpForwardTransitionCount n k ≤ n * (k + 1) * 4 ^
k`. -/
theorem dpForwardTransitionCount_le_four_pow (n k : ℕ) :
    dpForwardTransitionCount n k ≤ n * (k + 1) * 4 ^ k :=
  (dpForwardTransitionCount_le n k).trans
    (Nat.mul_le_mul_left (n * (k + 1)) (choose_two_mul_le_four_pow k))

/-- Backward DP transition bound: along any state trajectory `trace : ℕ → DPState k`, the total
number of candidate predecessor transitions inspected across all $n$ backward sampling steps is at
most `n * (k + 1)`. -/
theorem dpBackwardTransitionCount_le (n k : ℕ) (trace : ℕ → DPState k) :
    (∑ i ∈ Finset.range n, (dpPredTransitions n k i (trace i)).card) ≤ n * (k + 1) := by
  calc
    (∑ i ∈ Finset.range n, (dpPredTransitions n k i (trace i)).card)
      ≤ ∑ _i ∈ Finset.range n, (k + 1) :=
        Finset.sum_le_sum fun i _ ↦ card_dpPredTransitions_le n k i (trace i)
    _ = n * (k + 1) := by simp

/-- **Dynamic programming permanent and sampling correctness**: for every $n, k \in \mathbb{N}$ and
$\alpha, \beta \in \mathbb{R}$, forward table construction computes $\mathrm{per}(A_n^{(k)})$ at
`(Fin.last n, dpInitState k)` using at most $n (k + 1) \binom{2k}{k}$ transitions, and backward
sequential sampling produces permutations distributed exactly according to `truncatedMallowsPMF`
while inspecting at most $n (k + 1)$ predecessor transitions per sample. -/
theorem dp_permanent_and_sampling_correctness (n k : ℕ) (α β : ℝ) :
    dpTable n k α β (Fin.last n) (dpInitState k) =
        (truncatedMallowsMatrix n (k : ℝ) α β).permanent ∧
      dpSamplePMF n k α β = truncatedMallowsPMF n (k : ℝ) α β (Nat.cast_nonneg k) ∧
      dpForwardTransitionCount n k ≤ n * (k + 1) * Nat.choose (2 * k) k ∧
      ∀ trace : ℕ → DPState k,
        (∑ i ∈ Finset.range n, (dpPredTransitions n k i (trace i)).card) ≤ n * (k + 1) :=
  ⟨dpTable_last_eq_permanent n k α β,
    dpSamplePMF_eq_truncatedMallowsPMF n k α β,
    dpForwardTransitionCount_le n k,
    dpBackwardTransitionCount_le n k⟩

/-! ### 4. Predecessor Count Exactness and Complexity Counterexamples (Lemma 3.4) -/

private def initPredState (k : ℕ) (b : Fin (k + 1)) : DPState k where
  vec t := decide (t.val ≤ k ∧ t.val ≠ b.val)
  card_true := by
    by_cases hk : k = 0
    · subst hk
      have hemp : Finset.univ.filter (fun t : Fin (2 * 0) ↦
          decide (t.val ≤ 0 ∧ t.val ≠ b.val) = true) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun t _ ↦ Fin.elim0 t
      rw [hemp, Finset.card_empty]
    · have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      let S : Finset (Fin (2 * k)) := Finset.univ.filter fun t : Fin (2 * k) ↦ t.val ≤ k
      have hS_card : S.card = k + 1 := by
        refine (Finset.card_bij (fun (r : Fin (k + 1)) _ ↦ (⟨r.val, by omega⟩ : Fin (2 * k)))
          (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
          (fun r₁ _ r₂ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
          (fun t ht ↦ ?_)).symm.trans (Finset.card_fin (k + 1))
        have htle : t.val ≤ k := (Finset.mem_filter.mp ht).2
        exact ⟨⟨t.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
      let b2k : Fin (2 * k) := ⟨b.val, by omega⟩
      have hb_mem : b2k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [b2k]; omega⟩
      have hfilt_eq : Finset.univ.filter (fun t : Fin (2 * k) ↦
          decide (t.val ≤ k ∧ t.val ≠ b.val) = true) = S.erase b2k := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and,
          decide_eq_true_eq, ne_eq, Fin.ext_iff, b2k, S]
        tauto
      rw [hfilt_eq, Finset.card_erase_of_mem hb_mem, hS_card]
      omega

/-- Exact predecessor count at `dpInitState k` in interior rows `k ≤ i` with `i + k < n`:
every `b ∈ {0, ..., k}` yields a distinct predecessor `(s_old, i - k + b)` transitioning into
`dpInitState k`, so `(dpPredTransitions n k i (dpInitState k)).card = k + 1`. -/
theorem card_dpPredTransitions_dpInitState_eq {n k i : ℕ} (hki : k ≤ i) (hikn : i + k < n) :
    (dpPredTransitions n k i (dpInitState k)).card = k + 1 := by
  refine le_antisymm (card_dpPredTransitions_le n k i (dpInitState k)) ?_
  let f : Fin (k + 1) → DPState k × Fin n := fun b ↦
    (initPredState k b, ⟨i - k + b.val, by omega⟩)
  calc
    k + 1 = (Finset.univ : Finset (Fin (k + 1))).card := (Finset.card_fin (k + 1)).symm
    _ ≤ (dpPredTransitions n k i (dpInitState k)).card := by
      refine Finset.card_le_card_of_injOn f (fun b _ ↦ ?_) (fun b₁ _ b₂ _ heq ↦ ?_)
      · refine mem_dpPredTransitions.mpr ⟨⟨b.val, by omega⟩, ?_, ?_, ?_⟩
        · dsimp [f]; omega
        · by_cases hk : k = 0
          · subst hk
            have hb0 : (⟨b.val, by omega⟩ : Fin (2 * 0 + 1)) = Fin.last 0 := Fin.ext (by omega)
            rw [hb0, finTupleSnoc_last]
          · have hlt : b.val < 2 * k := by omega
            have hcast : (⟨b.val, by omega⟩ : Fin (2 * k + 1)) =
                (⟨b.val, hlt⟩ : Fin (2 * k)).castSucc := Fin.ext rfl
            rw [hcast, finTupleSnoc_castSucc]
            change decide (b.val ≤ k ∧ b.val ≠ b.val) = false
            simp
        · ext u
          by_cases hub : u = ⟨b.val, by omega⟩
          · subst hub
            rw [Function.update_self]
            rcases Nat.eq_zero_or_pos b.val with hb0 | hbpos
            · have hu0 : (⟨b.val, by omega⟩ : Fin (2 * k + 1)) = 0 := Fin.ext hb0
              rw [hu0, finTupleCons_zero]
            · have hsucc : (⟨b.val, by omega⟩ : Fin (2 * k + 1)) =
                  (⟨b.val - 1, by omega⟩ : Fin (2 * k)).succ := Fin.ext (by dsimp; omega)
              rw [hsucc, finTupleCons_succ, dpInitState_vec]
              symm
              simp only [decide_eq_true_eq]
              omega
          · rw [Function.update_of_ne hub]
            by_cases hu_lt : u.val < 2 * k
            · have hucast : u = (⟨u.val, hu_lt⟩ : Fin (2 * k)).castSucc := Fin.ext rfl
              rw [hucast, finTupleSnoc_castSucc]
              rcases Nat.eq_zero_or_pos u.val with hu0 | hupos
              · have huz : (⟨u.val, hu_lt⟩ : Fin (2 * k)).castSucc = 0 := Fin.ext hu0
                rw [huz, finTupleCons_zero]
                change decide (u.val ≤ k ∧ u.val ≠ b.val) = true
                simp only [decide_eq_true_eq]
                exact ⟨by omega, fun h ↦ hub (Fin.ext h)⟩
              · have husucc : (⟨u.val, hu_lt⟩ : Fin (2 * k)).castSucc =
                    (⟨u.val - 1, by omega⟩ : Fin (2 * k)).succ := Fin.ext (by dsimp; omega)
                rw [husucc, finTupleCons_succ, dpInitState_vec]
                change decide (u.val ≤ k ∧ u.val ≠ b.val) = decide (u.val - 1 < k)
                have hubv : u.val ≠ b.val := fun h ↦ hub (Fin.ext h)
                simp only [decide_eq_decide]
                omega
            · have hulast : u = Fin.last (2 * k) := Fin.ext (by dsimp; omega)
              rw [hulast, finTupleSnoc_last]
              by_cases hk : k = 0
              · subst hk
                exfalso
                exact hub (Fin.ext (by omega))
              · have husucc : Fin.last (2 * k) =
                    (⟨2 * k - 1, by omega⟩ : Fin (2 * k)).succ := Fin.ext (by dsimp; omega)
                rw [husucc, finTupleCons_succ, dpInitState_vec]
                symm
                simp only [decide_eq_false_iff_not, not_lt]
                omega
      · have hv := congrArg (fun p : DPState k × Fin n ↦ p.2.val) heq
        dsimp [f] at hv
        exact Fin.ext (by omega)

private lemma card_true_finTupleSnoc_false {k : ℕ} (s : DPState k) :
    (Finset.univ.filter (fun u : Fin (2 * k + 1) ↦
      finTupleSnoc s.vec false u = true)).card = k := by
  rw [Finset.card_filter, Fin.sum_univ_castSucc]
  simp only [finTupleSnoc_castSucc, finTupleSnoc_last, Bool.false_eq_true, ↓reduceIte, add_zero]
  have hsc := s.card_true
  rw [Finset.card_filter] at hsc
  exact hsc

private lemma card_false_finTupleSnoc_false {k : ℕ} (s : DPState k) :
    (Finset.univ.filter (fun u : Fin (2 * k + 1) ↦
      finTupleSnoc s.vec false u = false)).card = k + 1 := by
  have hsum : (Finset.univ.filter (fun u : Fin (2 * k + 1) ↦
      finTupleSnoc s.vec false u = true)).card +
      (Finset.univ.filter (fun u : Fin (2 * k + 1) ↦
        finTupleSnoc s.vec false u = false)).card = 2 * k + 1 := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun u : Fin (2 * k + 1) ↦ finTupleSnoc s.vec false u = true))
        (Finset.univ.filter (fun u : Fin (2 * k + 1) ↦ finTupleSnoc s.vec false u = false)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by simp [h1] at h2
    have hunion :
        (Finset.univ.filter (fun u : Fin (2 * k + 1) ↦ finTupleSnoc s.vec false u = true)) ∪
        (Finset.univ.filter (fun u : Fin (2 * k + 1) ↦ finTupleSnoc s.vec false u = false)) =
          Finset.univ := by
      ext u
      cases h : finTupleSnoc s.vec false u <;> simp [h]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
  rw [card_true_finTupleSnoc_false] at hsum
  omega

private def dpSuccState {k : ℕ} (s : DPState k) (b : Fin (2 * k + 1))
    (hfb : finTupleSnoc s.vec false b = false)
    (h0 : finTupleSnoc s.vec false 0 = true ∨ b = 0) : DPState k where
  vec t := Function.update (finTupleSnoc s.vec false) b true t.succ
  card_true := by
    let w : Fin (2 * k + 1) → Bool := Function.update (finTupleSnoc s.vec false) b true
    have hw0 : w 0 = true := by
      rcases h0 with ht | hb0
      · by_cases hzb : (0 : Fin (2 * k + 1)) = b
        · simp [w, hzb]
        · dsimp only [w]; rw [Function.update_of_ne hzb]; exact ht
      · simp [w, hb0]
    have hfilt_eq : Finset.univ.filter (fun u : Fin (2 * k + 1) ↦ w u = true) =
        insert b (Finset.univ.filter (fun u : Fin (2 * k + 1) ↦
          finTupleSnoc s.vec false u = true)) := by
      ext u
      by_cases hub : u = b
      · subst hub; simp [w]
      · simp [w, hub]
    have hb_nmem : b ∉ Finset.univ.filter (fun u : Fin (2 * k + 1) ↦
        finTupleSnoc s.vec false u = true) := by
      simp [hfb]
    have hw_card : (Finset.univ.filter (fun u : Fin (2 * k + 1) ↦ w u = true)).card = k + 1 := by
      rw [hfilt_eq, Finset.card_insert_of_notMem hb_nmem, card_true_finTupleSnoc_false, add_comm]
    rw [Finset.card_filter, Fin.sum_univ_succ, hw0] at hw_card
    simp only [↓reduceIte] at hw_card
    rw [Finset.card_filter]
    change ∑ t : Fin (2 * k), (if w t.succ = true then 1 else 0) = k
    omega

private lemma isDPTransition_dpSuccState {n k i : ℕ} {s : DPState k} {b : Fin (2 * k + 1)}
    (hfb : finTupleSnoc s.vec false b = false)
    (h0 : finTupleSnoc s.vec false 0 = true ∨ b = 0)
    (hi_lo : k ≤ i + b.val) (hi_hi : i + b.val < n + k) :
    IsDPTransition n k i s ⟨i + b.val - k, by omega⟩ (dpSuccState s b hfb h0) := by
  have hw0 : Function.update (finTupleSnoc s.vec false) b true 0 = true := by
    rcases h0 with ht | hb0
    · by_cases hzb : (0 : Fin (2 * k + 1)) = b
      · simp [hzb]
      · rw [Function.update_of_ne hzb, ht]
    · simp [hb0]
  refine ⟨b, by dsimp; omega, hfb, ?_⟩
  ext u
  refine Fin.cases ?_ (fun t ↦ ?_) u
  · rw [hw0, finTupleCons_zero]
  · simp [dpSuccState]

private lemma card_dpState_vec_zero_true_ge {k : ℕ} (hk : 1 ≤ k) :
    Nat.choose (2 * k - 1) (k - 1) ≤
      (Finset.univ.filter (fun s : DPState k ↦ s.vec ⟨0, by omega⟩ = true)).card := by
  let g : Finset (Fin (2 * k - 1)) → DPState k := fun A ↦
    if hA : A.card = k - 1 then
      { vec := fun t ↦ decide (t.val = 0 ∨ ∃ r ∈ A, t.val = r.val + 1)
        card_true := by
          let emb : Fin (2 * k - 1) ↪ Fin (2 * k) :=
            ⟨fun r ↦ ⟨r.val + 1, by omega⟩, fun r₁ r₂ h ↦ Fin.ext (by simp at h; omega)⟩
          have hfilt : Finset.univ.filter (fun t : Fin (2 * k) ↦
              decide (t.val = 0 ∨ ∃ r ∈ A, t.val = r.val + 1) = true) =
              insert ⟨0, by omega⟩ (A.map emb) := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
              Finset.mem_insert, Finset.mem_map, emb, Fin.ext_iff]
            constructor
            · rintro (ht0 | ⟨r, hr, htr⟩)
              · exact Or.inl ht0
              · exact Or.inr ⟨r, hr, htr.symm⟩
            · rintro (ht0 | ⟨r, hr, hrt⟩)
              · exact Or.inl ht0
              · exact Or.inr ⟨r, hr, hrt.symm⟩
          have h0_nmem : (⟨0, by omega⟩ : Fin (2 * k)) ∉ A.map emb := by
            simp [emb, Fin.ext_iff]
          rw [hfilt, Finset.card_insert_of_notMem h0_nmem, Finset.card_map, hA]
          omega }
    else dpInitState k
  calc
    Nat.choose (2 * k - 1) (k - 1) =
        (Finset.powersetCard (k - 1) (Finset.univ : Finset (Fin (2 * k - 1)))).card := by
      rw [Finset.card_powersetCard, Finset.card_fin]
    _ ≤ (Finset.univ.filter (fun s : DPState k ↦ s.vec ⟨0, by omega⟩ = true)).card := by
      refine Finset.card_le_card_of_injOn g ?_ ?_
      · intro A hA
        have hAc : A.card = k - 1 := (Finset.mem_powersetCard.mp hA).2
        simp [g, hAc]
      · intro A₁ hA₁ A₂ hA₂ heq
        have hAc₁ : A₁.card = k - 1 := (Finset.mem_powersetCard.mp hA₁).2
        have hAc₂ : A₂.card = k - 1 := (Finset.mem_powersetCard.mp hA₂).2
        ext r
        have h1 := congrArg (fun s : DPState k ↦ s.vec ⟨r.val + 1, by omega⟩) heq
        simp only [g, dite_eq_left, hAc₁, hAc₂, decide_eq_decide] at h1
        have heq_mem : (∃ r' ∈ A₁, r.val + 1 = r'.val + 1) ↔
            (∃ r' ∈ A₂, r.val + 1 = r'.val + 1) := by
          simpa using h1
        constructor <;> intro hr
        · obtain ⟨r', hr', hrv⟩ := heq_mem.mp ⟨r, hr, rfl⟩
          exact (Fin.ext (by omega) : r = r') ▸ hr'
        · obtain ⟨r', hr', hrv⟩ := heq_mem.mpr ⟨r, hr, rfl⟩
          exact (Fin.ext (by omega) : r = r') ▸ hr'

private lemma card_dpState_vec_zero_false_ge {k : ℕ} (hk : 1 ≤ k) :
    Nat.choose (2 * k - 1) k ≤
      (Finset.univ.filter (fun s : DPState k ↦ s.vec ⟨0, by omega⟩ = false)).card := by
  let g : Finset (Fin (2 * k - 1)) → DPState k := fun B ↦
    if hB : B.card = k then
      { vec := fun t ↦ decide (∃ r ∈ B, t.val = r.val + 1)
        card_true := by
          let emb : Fin (2 * k - 1) ↪ Fin (2 * k) :=
            ⟨fun r ↦ ⟨r.val + 1, by omega⟩, fun r₁ r₂ h ↦ Fin.ext (by simp at h; omega)⟩
          have hfilt : Finset.univ.filter (fun t : Fin (2 * k) ↦
              decide (∃ r ∈ B, t.val = r.val + 1) = true) = B.map emb := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
              Finset.mem_map, emb, Fin.ext_iff]
            exact ⟨fun ⟨r, hr, htr⟩ ↦ ⟨r, hr, htr.symm⟩, fun ⟨r, hr, hrt⟩ ↦ ⟨r, hr, hrt.symm⟩⟩
          rw [hfilt, Finset.card_map, hB] }
    else dpInitState k
  calc
    Nat.choose (2 * k - 1) k =
        (Finset.powersetCard k (Finset.univ : Finset (Fin (2 * k - 1)))).card := by
      rw [Finset.card_powersetCard, Finset.card_fin]
    _ ≤ (Finset.univ.filter (fun s : DPState k ↦ s.vec ⟨0, by omega⟩ = false)).card := by
      refine Finset.card_le_card_of_injOn g ?_ ?_
      · intro B hB
        have hBc : B.card = k := (Finset.mem_powersetCard.mp hB).2
        simp [g, hBc]
      · intro B₁ hB₁ B₂ hB₂ heq
        have hBc₁ : B₁.card = k := (Finset.mem_powersetCard.mp hB₁).2
        have hBc₂ : B₂.card = k := (Finset.mem_powersetCard.mp hB₂).2
        ext r
        have h1 := congrArg (fun s : DPState k ↦ s.vec ⟨r.val + 1, by omega⟩) heq
        simp only [g, dite_eq_left, hBc₁, hBc₂, decide_eq_decide] at h1
        constructor <;> intro hr
        · obtain ⟨r', hr', hrv⟩ := h1.mp ⟨r, hr, rfl⟩
          exact (Fin.ext (by omega) : r = r') ▸ hr'
        · obtain ⟨r', hr', hrv⟩ := h1.mpr ⟨r, hr, rfl⟩
          exact (Fin.ext (by omega) : r = r') ▸ hr'

private lemma two_mul_choose_pred_eq {k : ℕ} (hk : 1 ≤ k) :
    2 * Nat.choose (2 * k - 1) (k - 1) = Nat.choose (2 * k) k := by
  have h1 : 2 * k = (2 * k - 1) + 1 := by omega
  have h2 : k = (k - 1) + 1 := by omega
  have hsym : Nat.choose (2 * k - 1) k = Nat.choose (2 * k - 1) (k - 1) :=
    Nat.choose_symm_of_eq_add (by omega)
  have hsucc : (k - 1).succ = k := Nat.sub_add_cancel hk
  have hadd : Nat.choose (2 * k) k =
      Nat.choose (2 * k - 1) (k - 1) + Nat.choose (2 * k - 1) k := by
    conv_lhs =>
      rw [h1]
      arg 2
      rw [h2]
    rw [Nat.choose_succ_succ, hsucc]
  rw [hadd, hsym]
  omega

private lemma interior_row_transitions_ge {n k i : ℕ} (hk : 1 ≤ k) (hki : k ≤ i)
    (hikn : i + k < n) :
    (k + 2) * Nat.choose (2 * k - 1) (k - 1) ≤
      ∑ s_new : DPState k, (dpPredTransitions n k i s_new).card := by
  let T : Finset (DPState k × Fin (2 * k + 1)) := Finset.univ.filter fun p ↦
    finTupleSnoc p.1.vec false p.2 = false ∧ (p.1.vec ⟨0, by omega⟩ = true ∨ p.2 = 0)
  have hSnoc0 : ∀ s : DPState k,
      finTupleSnoc s.vec false 0 = s.vec ⟨0, by omega⟩ := fun s ↦ by
    have h0 : (0 : Fin (2 * k + 1)) = (⟨0, by omega⟩ : Fin (2 * k)).castSucc := Fin.ext rfl
    rw [h0, finTupleSnoc_castSucc]
  have hT_le_sum : T.card ≤ ∑ s_new : DPState k, (dpPredTransitions n k i s_new).card := by
    rw [← Finset.card_sigma (Finset.univ : Finset (DPState k))
      (fun s_new ↦ dpPredTransitions n k i s_new)]
    let φ : DPState k × Fin (2 * k + 1) → (s_new : DPState k) × (DPState k × Fin n) := fun p ↦
      if hp : p ∈ T then
        have hp' := (Finset.mem_filter.mp hp).2
        have h0 : finTupleSnoc p.1.vec false 0 = true ∨ p.2 = 0 := by
          rw [hSnoc0 p.1]; exact hp'.2
        ⟨dpSuccState p.1 p.2 hp'.1 h0, (p.1, ⟨i + p.2.val - k, by omega⟩)⟩
      else ⟨dpInitState k, (dpInitState k, ⟨0, by omega⟩)⟩
    refine Finset.card_le_card_of_injOn φ (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    · have hpT : p ∈ T := Finset.mem_coe.mp hp
      have hp' := (Finset.mem_filter.mp hpT).2
      dsimp only [φ]
      rw [dite_eq_left hpT]
      refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, mem_dpPredTransitions.mpr ?_⟩
      refine isDPTransition_dpSuccState hp'.1 (by rw [hSnoc0 p.1]; exact hp'.2) ?_ ?_
      · omega
      · omega
    · dsimp only [φ] at heq
      rw [dite_eq_left (Finset.mem_coe.mp hp₁), dite_eq_left (Finset.mem_coe.mp hp₂)] at heq
      have hfst : p₁.1 = p₂.1 := by
        simpa only [Sigma.mk.inj_iff] using congrArg (fun x ↦ x.snd.1) heq
      have hsnd : (i + p₁.2.val - k : ℕ) = i + p₂.2.val - k := by
        simpa only [Sigma.mk.inj_iff] using congrArg (fun x ↦ x.snd.2.val) heq
      have hp₂_eq : p₁.2 = p₂.2 := Fin.ext (by omega)
      exact Prod.ext hfst hp₂_eq
  let T₁ := T.filter fun p ↦ p.1.vec ⟨0, by omega⟩ = true
  let T₀ := T.filter fun p ↦ p.1.vec ⟨0, by omega⟩ = false
  have hT_split : T.card = T₁.card + T₀.card := by
    have hdisj : Disjoint T₁ T₀ :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by simp [h1] at h2
    have hunion : T₁ ∪ T₀ = T := by
      ext p
      cases h : p.1.vec ⟨0, by omega⟩ <;> simp [T₁, T₀, h]
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hT₁_card :
      (Finset.univ.filter (fun s : DPState k ↦ s.vec ⟨0, by omega⟩ = true)).card * (k + 1) ≤
        T₁.card := by
    have hT₁_eq : T₁ = Finset.univ.filter (fun p : DPState k × Fin (2 * k + 1) ↦
        p.1.vec ⟨0, by omega⟩ = true ∧ finTupleSnoc p.1.vec false p.2 = false) := by
      ext p
      simp only [T₁, T, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hsum_eq : T₁.card = ∑ s : DPState k,
        if s.vec ⟨0, by omega⟩ = true then
          (Finset.univ.filter (fun b : Fin (2 * k + 1) ↦
            finTupleSnoc s.vec false b = false)).card
        else 0 := by
      rw [hT₁_eq, Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hs : s.vec ⟨0, by omega⟩ = true
      · rw [ite_eq_left hs, Finset.card_filter]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp [hs]
      · rw [ite_eq_right hs]
        exact Finset.sum_eq_zero fun b _ ↦ by simp [hs]
    rw [hsum_eq]
    have hge : ∑ s : DPState k, (if s.vec ⟨0, by omega⟩ = true then k + 1 else 0) ≤
        ∑ s : DPState k, (if s.vec ⟨0, by omega⟩ = true then
          (Finset.univ.filter (fun b : Fin (2 * k + 1) ↦
            finTupleSnoc s.vec false b = false)).card else 0) :=
      Finset.sum_le_sum fun s _ ↦ by
        split_ifs
        · exact (card_false_finTupleSnoc_false s).ge
        · exact le_rfl
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul] at hge
    exact hge
  have hT₀_card :
      (Finset.univ.filter (fun s : DPState k ↦ s.vec ⟨0, by omega⟩ = false)).card ≤ T₀.card := by
    refine Finset.card_le_card_of_injOn (fun s ↦ (s, (0 : Fin (2 * k + 1))))
      (fun s hs ↦ ?_) (fun s₁ _ s₂ _ h ↦ (Prod.ext_iff.mp h).1)
    have hs0 : s.vec ⟨0, by omega⟩ = false := (Finset.mem_filter.mp hs).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Or.inr rfl⟩, hs0⟩
    rw [hSnoc0 s]
    exact hs0
  have hsym : Nat.choose (2 * k - 1) k = Nat.choose (2 * k - 1) (k - 1) :=
    Nat.choose_symm_of_eq_add (by omega)
  have hc1 := card_dpState_vec_zero_true_ge hk
  have hc0 := hsym ▸ card_dpState_vec_zero_false_ge hk
  nlinarith [hT_le_sum, hT_split, hT₁_card, hT₀_card]

private lemma row_zero_transitions_ge {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    k + 1 ≤ ∑ s_new : DPState k, (dpPredTransitions n k 0 s_new).card := by
  rw [← Finset.card_sigma (Finset.univ : Finset (DPState k))
    (fun s_new ↦ dpPredTransitions n k 0 s_new)]
  have hSnoc0 : finTupleSnoc (dpInitState k).vec false 0 = true := by
    have h0 : (0 : Fin (2 * k + 1)) = (⟨0, by omega⟩ : Fin (2 * k)).castSucc := Fin.ext rfl
    rw [h0, finTupleSnoc_castSucc, dpInitState_vec]
    simp only [decide_eq_true_eq]
    exact hk
  let φ : Fin (k + 1) → (s_new : DPState k) × (DPState k × Fin n) := fun r ↦
    let b : Fin (2 * k + 1) := ⟨k + r.val, by omega⟩
    have hfb : finTupleSnoc (dpInitState k).vec false b = false := by
      by_cases hlt : b.val < 2 * k
      · have hb : b = (⟨b.val, hlt⟩ : Fin (2 * k)).castSucc := Fin.ext rfl
        rw [hb, finTupleSnoc_castSucc, dpInitState_vec]
        simp only [decide_eq_false_iff_not, not_lt]
        dsimp only [b]
        omega
      · dsimp only [b] at hlt
        have hb : b = Fin.last (2 * k) := Fin.ext (by dsimp only [b]; rw [Fin.val_last]; omega)
        rw [hb, finTupleSnoc_last]
    ⟨dpSuccState (dpInitState k) b hfb (Or.inl hSnoc0), (dpInitState k, ⟨r.val, by omega⟩)⟩
  calc
    k + 1 = (Finset.univ : Finset (Fin (k + 1))).card := (Finset.card_fin (k + 1)).symm
    _ ≤ (Finset.univ.sigma (fun s_new ↦ dpPredTransitions n k 0 s_new)).card := by
      refine Finset.card_le_card_of_injOn φ (fun r _ ↦ ?_) (fun r₁ _ r₂ _ heq ↦ ?_)
      · refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, mem_dpPredTransitions.mpr ?_⟩
        dsimp only [φ]
        have heq_j : (⟨r.val, by omega⟩ : Fin n) =
            ⟨0 + (⟨k + r.val, by omega⟩ : Fin (2 * k + 1)).val - k, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq_j]
        refine isDPTransition_dpSuccState _ (Or.inl hSnoc0) (by dsimp; omega) (by dsimp; omega)
      · exact Fin.ext (by simpa [φ, Sigma.mk.inj_iff] using congrArg (fun x ↦ x.snd.2.val) heq)

/-- Exact lower bound on `dpForwardTransitionCount n k` for `1 ≤ k` and `2 * k ≤ n`:
each of the `n - 2 * k` interior layers contributes at least `(k + 2) * choose (2 * k) k / 2`
transitions and layer `0` contributes at least `k + 1` transitions. -/
theorem dpForwardTransitionCount_ge_explicit {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    (n - 2 * k) * (k + 2) * Nat.choose (2 * k) k + 2 * (k + 1) ≤
      2 * dpForwardTransitionCount n k := by
  let f : ℕ → ℕ := fun i ↦ ∑ s_new : DPState k, (dpPredTransitions n k i s_new).card
  have hsub : insert 0 (Finset.Ico k (n - k)) ⊆ Finset.range n := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hico
    · exact Finset.mem_range.mpr (by omega)
    · rw [Finset.mem_Ico] at hico
      exact Finset.mem_range.mpr (by omega)
  have h0_nmem : 0 ∉ Finset.Ico k (n - k) := by
    rw [Finset.mem_Ico]
    omega
  have hsum_ge : f 0 + ∑ i ∈ Finset.Ico k (n - k), f i ≤ dpForwardTransitionCount n k := by
    rw [← Finset.sum_insert h0_nmem, dpForwardTransitionCount]
    exact Finset.sum_le_sum_of_subset hsub
  have hint_ge : (n - 2 * k) * ((k + 2) * Nat.choose (2 * k - 1) (k - 1)) ≤
      ∑ i ∈ Finset.Ico k (n - k), f i := by
    calc
      (n - 2 * k) * ((k + 2) * Nat.choose (2 * k - 1) (k - 1))
        = ∑ _i ∈ Finset.Ico k (n - k), ((k + 2) * Nat.choose (2 * k - 1) (k - 1)) := by
          rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
          congr 1; omega
      _ ≤ ∑ i ∈ Finset.Ico k (n - k), f i :=
          Finset.sum_le_sum fun i hi ↦ by
            rw [Finset.mem_Ico] at hi
            exact interior_row_transitions_ge hk hi.1 (by omega)
  have h0_ge : k + 1 ≤ f 0 := row_zero_transitions_ge hk hkn
  have h2ch := two_mul_choose_pred_eq hk
  calc
    (n - 2 * k) * (k + 2) * Nat.choose (2 * k) k + 2 * (k + 1)
      = 2 * ((n - 2 * k) * ((k + 2) * Nat.choose (2 * k - 1) (k - 1)) + (k + 1)) := by
        rw [← h2ch]; ring
    _ ≤ 2 * (f 0 + ∑ i ∈ Finset.Ico k (n - k), f i) := by omega
    _ ≤ 2 * dpForwardTransitionCount n k := Nat.mul_le_mul_left 2 hsum_ge

/-- **Complexity and predecessor-count counterexamples**:
1. Interior states `dpInitState k` have `k + 1 > k` predecessors (for `k = 0, 1, 2` and in general
   via `card_dpPredTransitions_dpInitState_eq`).
2. `dpForwardTransitionCount n k` strictly exceeds $n \binom{2k}{k}$ already at `(n, k) = (6, 1)`
   (where it also exceeds $n k \binom{2k}{k}$), `(8, 2)`, and `(10, 3)`.
3. For every constant $C \in \mathbb{N}$, there exist $n$ and $k \ge 1$ with
   $C \, n \binom{2k}{k} < \mathrm{dpForwardTransitionCount}\, n\, k$, refuting any
   $O\bigl(n \binom{2k}{k}\bigr)$ upper bound. -/
theorem counterexample_lemma34_dp_complexity :
    (dpPredTransitions 5 0 2 (dpInitState 0)).card = 1 ∧
      0 < (dpPredTransitions 5 0 2 (dpInitState 0)).card ∧
      (dpPredTransitions 5 1 2 (dpInitState 1)).card = 2 ∧
      1 < (dpPredTransitions 5 1 2 (dpInitState 1)).card ∧
      (dpPredTransitions 6 2 3 (dpInitState 2)).card = 3 ∧
      2 < (dpPredTransitions 6 2 3 (dpInitState 2)).card ∧
      6 * Nat.choose 2 1 < dpForwardTransitionCount 6 1 ∧
      6 * 1 * Nat.choose 2 1 < dpForwardTransitionCount 6 1 ∧
      8 * Nat.choose 4 2 < dpForwardTransitionCount 8 2 ∧
      10 * Nat.choose 6 3 < dpForwardTransitionCount 10 3 ∧
      ∀ C : ℕ, ∃ n k : ℕ, 1 ≤ k ∧
        C * (n * Nat.choose (2 * k) k) < dpForwardTransitionCount n k := by
  have hp0 := card_dpPredTransitions_dpInitState_eq (n := 5) (k := 0) (i := 2) (by omega) (by omega)
  have hp1 := card_dpPredTransitions_dpInitState_eq (n := 5) (k := 1) (i := 2) (by omega) (by omega)
  have hp2 := card_dpPredTransitions_dpInitState_eq (n := 6) (k := 2) (i := 3) (by omega) (by omega)
  have hf1 := dpForwardTransitionCount_ge_explicit (n := 6) (k := 1) (by omega) (by omega)
  have hf2 := dpForwardTransitionCount_ge_explicit (n := 8) (k := 2) (by omega) (by omega)
  have hf3 := dpForwardTransitionCount_ge_explicit (n := 10) (k := 3) (by omega) (by omega)
  have hc21 : Nat.choose 2 1 = 2 := by decide
  have hc42 : Nat.choose 4 2 = 6 := by decide
  have hc63 : Nat.choose 6 3 = 20 := by decide
  refine ⟨hp0, by omega, hp1, by omega, hp2, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc21] at hf1 ⊢; omega
  · rw [hc21] at hf1 ⊢; omega
  · rw [hc42] at hf2 ⊢; omega
  · rw [hc63] at hf3 ⊢; omega
  · intro C
    let k := 4 * C + 2
    let n := 4 * k
    refine ⟨n, k, by dsimp [k]; omega, ?_⟩
    have hge := dpForwardTransitionCount_ge_explicit (n := n) (k := k)
      (by dsimp [k]; omega) (by dsimp [n]; omega)
    have hch_pos : 0 < Nat.choose (2 * k) k :=
      Nat.choose_pos (by omega)
    have h2n : n - 2 * k = 2 * k := by dsimp [n]; omega
    rw [h2n] at hge
    have hlt_coeff : 2 * C * n < 2 * k * (k + 2) := by
      dsimp [n, k]
      nlinarith
    have hmul_lt : 2 * (C * (n * Nat.choose (2 * k) k)) <
        2 * k * (k + 2) * Nat.choose (2 * k) k := by
      calc
        2 * (C * (n * Nat.choose (2 * k) k))
          = (2 * C * n) * Nat.choose (2 * k) k := by ring
        _ < (2 * k * (k + 2)) * Nat.choose (2 * k) k :=
            Nat.mul_lt_mul_of_pos_right hlt_coeff hch_pos
        _ = 2 * k * (k + 2) * Nat.choose (2 * k) k := by ring
    omega

end Papers.arxiv_2507_08108

end
