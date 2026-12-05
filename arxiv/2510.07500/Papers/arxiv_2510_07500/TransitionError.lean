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

public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2510_07500.Quantization
public import Papers.arxiv_2510_07500.RowConcentration

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Standing Mixing Conditions and Row-Wise `L¹` Concentration (Assumption D.1 & Lemma D.6)

Formalization of the standing discretized Markov-chain regularity conditions (Assumption D.1) and
row-wise `L¹` transition estimation bounds (Lemma D.6, both counterexample and sharp repair) in
Appendix D.2 of `arXiv:2510.07500v1` (*Black-Box Detection of LLM-Generated Text Using Generalized
Jensen-Shannon Divergence*), proved under standard Lean axioms. For Lemma D.7 (missing mass),
Theorem 3.2 (statistical error bound and errata counterexamples), and `N^{1/5}` bin-count scaling,
see `Papers.«arxiv-2510.07500».StatisticalErrorBound`.

## Main declarations

* **Assumption D.1** (`IsErgodicBoundedChain`): standing bounded-mixing and `π(s) ≥ c₀ / k`
  conditions on discretized `k`-state Markov chains, with non-degenerate instantiation
  (`exists_isErgodicBoundedChain`).
* **Lemma D.6** (`errata_row_tv_bound_counterexample`, `markov_row_tv_high_prob`,
  `expected_row_l1_le`, `expected_row_l1_le_of_ergodicBounded`): counterexample refuting the
  omitted-`π_min` statement of Lemma D.6 on reversible 2-state chains, paired with the sharp
  high-probability uniform row-`L¹` bound and expected row-`L¹` bounds restoring `π_min`.

## Source correspondence

* `example_paper.tex`:
  - Assumption D.1 (`\label{assumption:markov-chain}`, L1348–1351).
  - Lemma D.6 (`\label{conditional-row-tv-bound}`, L1399–1410 & `example_paper.tex:L1600–1606`).

## Formalization notes

* Lemma D.6 (`\label{conditional-row-tv-bound}`, `example_paper.tex:L1407`) omits `π_min` from the
  denominator (`errata_row_tv_bound_counterexample`); repaired in `markov_row_tv_high_prob`,
  `expected_row_l1_le`, and `expected_row_l1_le_of_ergodicBounded`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix

namespace Papers.arxiv_2510_07500

/-! ### 1. Standing Bounded-Mixing Chain Conditions (Assumption D.1) -/

/-- **Assumption D.1 (`assumption:markov-chain`)**: standing conditions on a discretized `k`-state
Markov chain `(M, π)` with mixing horizon `T` (`M.maxTvDist π T ≤ 1 / 8`) and minimum stationary
probability `π(s) ≥ c₀ / k` for `c₀ > 0`. -/
def IsErgodicBoundedChain {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (π : Fin k → ℝ)
    (c₀ : ℝ) (T : ℕ) : Prop :=
  IsStochasticMatrix M ∧ IsProbDist π ∧ IsStationaryMeasure M π ∧
    0 < c₀ ∧ 0 < T ∧ M.maxTvDist π T ≤ 1 / 8 ∧ ∀ s : Fin k, c₀ / (k : ℝ) ≤ π s

theorem isErgodicBoundedChain_def {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (π : Fin k → ℝ)
    (c₀ : ℝ) (T : ℕ) :
    IsErgodicBoundedChain M π c₀ T =
      (IsStochasticMatrix M ∧ IsProbDist π ∧ IsStationaryMeasure M π ∧
        0 < c₀ ∧ 0 < T ∧ M.maxTvDist π T ≤ 1 / 8 ∧ ∀ s : Fin k, c₀ / (k : ℝ) ≤ π s) := by
  rfl

@[simp]
theorem isErgodicBoundedChain_iff {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (π : Fin k → ℝ)
    (c₀ : ℝ) (T : ℕ) :
    IsErgodicBoundedChain M π c₀ T ↔
      IsStochasticMatrix M ∧ IsProbDist π ∧ IsStationaryMeasure M π ∧
        0 < c₀ ∧ 0 < T ∧ M.maxTvDist π T ≤ 1 / 8 ∧ ∀ s : Fin k, c₀ / (k : ℝ) ≤ π s :=
  Iff.rfl

theorem IsErgodicBoundedChain.stochastic {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} {π : Fin k → ℝ}
    {c₀ : ℝ} {T : ℕ} (h : IsErgodicBoundedChain M π c₀ T) : IsStochasticMatrix M := h.1

theorem IsErgodicBoundedChain.probDist {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} {π : Fin k → ℝ}
    {c₀ : ℝ} {T : ℕ} (h : IsErgodicBoundedChain M π c₀ T) : IsProbDist π := h.2.1

theorem IsErgodicBoundedChain.stationary {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} {π : Fin k → ℝ}
    {c₀ : ℝ} {T : ℕ} (h : IsErgodicBoundedChain M π c₀ T) : IsStationaryMeasure M π := h.2.2.1

theorem IsErgodicBoundedChain.c₀_pos {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} {π : Fin k → ℝ}
    {c₀ : ℝ} {T : ℕ} (h : IsErgodicBoundedChain M π c₀ T) : 0 < c₀ := h.2.2.2.1

theorem IsErgodicBoundedChain.T_pos {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} {π : Fin k → ℝ}
    {c₀ : ℝ} {T : ℕ} (h : IsErgodicBoundedChain M π c₀ T) : 0 < T := h.2.2.2.2.1

theorem IsErgodicBoundedChain.mix_le {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} {π : Fin k → ℝ}
    {c₀ : ℝ} {T : ℕ} (h : IsErgodicBoundedChain M π c₀ T) : M.maxTvDist π T ≤ 1 / 8 :=
  h.2.2.2.2.2.1

theorem IsErgodicBoundedChain.min_stationary {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    {π : Fin k → ℝ} {c₀ : ℝ} {T : ℕ} (h : IsErgodicBoundedChain M π c₀ T) (s : Fin k) :
    c₀ / (k : ℝ) ≤ π s := h.2.2.2.2.2.2 s

theorem IsErgodicBoundedChain.k_pos {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} {π : Fin k → ℝ}
    {c₀ : ℝ} {T : ℕ} (h : IsErgodicBoundedChain M π c₀ T) : 0 < k := by
  by_contra hk0
  have hk_eq : k = 0 := by omega
  subst hk_eq
  have hsum := h.probDist.sum_eq_one
  simp at hsum

theorem IsErgodicBoundedChain.stationary_pos {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    {π : Fin k → ℝ} {c₀ : ℝ} {T : ℕ} (h : IsErgodicBoundedChain M π c₀ T) (s : Fin k) :
    0 < π s :=
  (div_pos h.c₀_pos (Nat.cast_pos.mpr h.k_pos)).trans_le (h.min_stationary s)

theorem IsErgodicBoundedChain.c₀_le_one {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} {π : Fin k → ℝ}
    {c₀ : ℝ} {T : ℕ} (h : IsErgodicBoundedChain M π c₀ T) : c₀ ≤ 1 := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.k_pos.ne'
  have hsum : ∑ _s : Fin k, (c₀ / (k : ℝ)) ≤ ∑ s : Fin k, π s :=
    Finset.sum_le_sum fun s _ ↦ h.min_stationary s
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ hk_ne, h.probDist.sum_eq_one] at hsum
  exact hsum

private def rankOneChain {k : ℕ} (π : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun _ s' ↦ π s'

private theorem rankOneChain_props {k : ℕ} {π : Fin k → ℝ} (hπ : IsProbDist π)
    (hpos : ∀ s : Fin k, 0 < π s) :
    IsStochasticMatrix (rankOneChain π) ∧
      IsReversibleMeasure (rankOneChain π) π ∧
      IsStationaryMeasure (rankOneChain π) π ∧
      (rankOneChain π).IsIrreducible ∧
      (rankOneChain π).IsAperiodic ∧
      (rankOneChain π).maxTvDist π 1 = 0 := by
  have hM : IsStochasticMatrix (rankOneChain π) := by
    rw [isStochasticMatrix_iff]
    exact ⟨fun _ s' ↦ hπ.nonneg s', fun _ ↦ hπ.sum_eq_one⟩
  have hrev : IsReversibleMeasure (rankOneChain π) π := by
    rw [isReversibleMeasure_iff]
    intro x y; dsimp [rankOneChain]; ring
  have hstat : IsStationaryMeasure (rankOneChain π) π := hrev.isStationaryMeasure hM
  have hpow : ∀ m : ℕ, 1 ≤ m → rankOneChain π ^ m = rankOneChain π := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.add_succ, pow_succ, ih (Nat.le_add_right 1 d)]
      ext i j
      simp [Matrix.mul_apply, rankOneChain, ← Finset.sum_mul, hπ.sum_eq_one]
  have hirr : (rankOneChain π).IsIrreducible :=
    (Matrix.isIrreducible_iff_forall_hasAccess fun _ j ↦ (hpos j).le).mpr
      fun _ j ↦ Matrix.hasAccess_of_pos (hpos j)
  have hap : (rankOneChain π).IsAperiodic :=
    (Matrix.isAperiodic_iff _).mpr fun x ↦ ⟨1, fun m hm ↦ by rw [hpow m hm]; exact hpos x⟩
  have htv0 : (rankOneChain π).maxTvDist π 1 = 0 := by
    refine le_antisymm (Matrix.maxTvDist_le_of_forall le_rfl fun ν hν ↦ ?_)
      (Matrix.maxTvDist_nonneg _ _ _)
    have hvec : ν ᵥ* rankOneChain π ^ 1 = π := by
      ext y; simp [pow_one, Matrix.vecMul, dotProduct, rankOneChain, ← Finset.sum_mul,
        hν.sum_eq_one]
    rw [hvec, tvDistVec_self]
  exact ⟨hM, hrev, hstat, hirr, hap, htv0⟩

/-- Genuine non-degenerate instantiation of `IsErgodicBoundedChain` on `Fin k` for every `k ≥ 2`. -/
theorem exists_isErgodicBoundedChain {k : ℕ} (hk : 2 ≤ k) :
    ∃ (M : Matrix (Fin k) (Fin k) ℝ) (π : Fin k → ℝ),
      M.IsIrreducible ∧ M.IsAperiodic ∧ IsReversibleMeasure M π ∧
        IsErgodicBoundedChain M π (1 / 2) 1 := by
  have hk_pos : 0 < k := by omega
  let π : Fin k → ℝ := fun _ ↦ 1 / (k : ℝ)
  have hpos : ∀ s : Fin k, 0 < π s := fun _ ↦ div_pos zero_lt_one (Nat.cast_pos.mpr hk_pos)
  have hπ : IsProbDist π := by
    rw [isProbDist_iff]
    refine ⟨fun s ↦ (hpos s).le, ?_⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel (Nat.cast_ne_zero.mpr hk_pos.ne')
  obtain ⟨hM, hrev, hstat, hirr, hap, htv0⟩ := rankOneChain_props hπ hpos
  refine ⟨rankOneChain π, π, hirr, hap, hrev, hM, hπ, hstat, by norm_num, Nat.zero_lt_one,
    by linarith, fun _ ↦ ?_⟩
  dsimp [π]
  exact div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg k)

/-! ### 2. Row-Wise `L¹` Concentration and Lemma D.6 Errata & Repair -/

section RowTVConcentration

private theorem one_sub_mul_le_pow_sub {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    ∀ m : ℕ, 1 - (m : ℝ) * η ≤ (1 - η) ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := one_sub_mul_le_pow_sub hη0 hη1 m
    have hmul := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hη1)
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    nlinarith [mul_nonneg (Nat.cast_nonneg m) (sq_nonneg η)]

private theorem log_le_two_mul_sqrt {u : ℝ} (hu : 0 < u) : Real.log u ≤ 2 * Real.sqrt u := by
  have hs : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have h1 := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hu.le] at h1
  linarith

/-- **Counterexample to literal Lemma D.6 (`conditional-row-tv-bound`, `example_paper.tex:L1407`)**:
omitting `π_min` from the denominator makes the claimed uniform row-`L¹` bound false even on `Fin 2`
for reversible, irreducible, aperiodic chains with `M.maxTvDist π 1 = 0`. For every `C > 0` and
`δ ∈ (0, 1/2)`, there exist `N ≥ 2` and a reversible ergodic chain `(M, π)` on `Fin 2` where state
`0` goes unvisited with probability `≥ 1 - δ > δ` while the literal `O(√(k log(kN/δ) / N))` bound
is strictly `< 1 / 2 < 1`. -/
theorem errata_row_tv_bound_counterexample {C δ : ℝ} (hC : 0 < C)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ (N : ℕ) (M : Matrix (Fin 2) (Fin 2) ℝ) (π : Fin 2 → ℝ)
      (hM : IsStochasticMatrix M) (hπ : IsProbDist π),
      2 ≤ N ∧ IsReversibleMeasure M π ∧ IsStationaryMeasure M π ∧
      M.IsIrreducible ∧ M.IsAperiodic ∧ (∀ x, 0 < π x) ∧ M.maxTvDist π 1 = 0 ∧
      δ < (markovPathLaw hπ hM).real
        {ω | C * Real.sqrt (1 * 2 * Real.log (2 * (N : ℝ) / δ) / (N : ℝ)) <
          Finset.univ.sup' Finset.univ_nonempty fun s : Fin 2 ↦
            ∑ a : Fin 2, |empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s a - M s a|} := by
  rcases hδ with ⟨hδ0, hδ_half⟩
  let N : ℕ := max 2 (Nat.floor (512 * C ^ 4 / δ) + 1)
  have hN2 : 2 ≤ N := le_max_left _ _
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_gt : 512 * C ^ 4 / δ < (N : ℝ) := by
    have hlt : 512 * C ^ 4 / δ < ((Nat.floor (512 * C ^ 4 / δ) + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one (512 * C ^ 4 / δ)
    exact hlt.trans_le (by exact_mod_cast le_max_right 2 _)
  let η : ℝ := δ / ((N + 1 : ℕ) : ℝ)
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hη_pos : 0 < η := div_pos hδ0 hN1_pos
  have hη_lt : η < 1 / 2 := by
    dsimp [η]
    rw [div_lt_iff₀ hN1_pos]
    have : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
    linarith
  let π : Fin 2 → ℝ := fun s ↦ if s = 0 then η else 1 - η
  have hpos : ∀ s : Fin 2, 0 < π s := by
    intro s
    fin_cases s
    · simpa [π] using hη_pos
    · simpa [π] using (by linarith : 0 < 1 - η)
  have hπ : IsProbDist π := by
    rw [isProbDist_iff]
    refine ⟨fun s ↦ (hpos s).le, ?_⟩
    rw [Fin.sum_univ_two]; dsimp [π]; simp
  obtain ⟨hM, hrev, hstat, hirr, hap, htv0⟩ := rankOneChain_props hπ hpos
  refine ⟨N, rankOneChain π, π, hM, hπ, hN2, hrev, hstat, hirr, hap, hpos, htv0, ?_⟩
  have hrhs_lt : C * Real.sqrt (1 * 2 * Real.log (2 * (N : ℝ) / δ) / (N : ℝ)) < 1 / 2 := by
    have hu_pos : 0 < 2 * (N : ℝ) / δ := by positivity
    have hlog := log_le_two_mul_sqrt hu_pos
    have hdiv_le : 1 * 2 * Real.log (2 * (N : ℝ) / δ) / (N : ℝ) ≤
        4 * Real.sqrt (2 / (δ * (N : ℝ))) := by
      calc
        1 * 2 * Real.log (2 * (N : ℝ) / δ) / (N : ℝ)
            ≤ 4 * Real.sqrt (2 * (N : ℝ) / δ) / (N : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) hN_pos.le
        _ = 4 * Real.sqrt (2 / (δ * (N : ℝ))) := by
              have hsq : Real.sqrt (2 * (N : ℝ) / δ) / (N : ℝ) =
                  Real.sqrt (2 / (δ * (N : ℝ))) := by
                calc
                  Real.sqrt (2 * (N : ℝ) / δ) / (N : ℝ)
                      = Real.sqrt (2 * (N : ℝ) / δ) / Real.sqrt ((N : ℝ) ^ 2) := by
                        rw [Real.sqrt_sq hN_pos.le]
                  _ = Real.sqrt ((2 * (N : ℝ) / δ) / (N : ℝ) ^ 2) :=
                        (Real.sqrt_div (by positivity) ((N : ℝ) ^ 2)).symm
                  _ = Real.sqrt (2 / (δ * (N : ℝ))) := by
                        congr 1; field_simp [hδ0.ne', hN_pos.ne']
              rw [mul_div_assoc, hsq]
    have hδN : 512 * C ^ 4 < δ * (N : ℝ) := by
      have := (div_lt_iff₀ hδ0).mp hN_gt; linarith
    have hfrac_lt : 2 / (δ * (N : ℝ)) < (1 / (16 * C ^ 2)) ^ 2 := by
      rw [div_pow, one_pow, show (16 * C ^ 2) ^ 2 = 256 * C ^ 4 by ring]
      exact (div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
    have hsqrt1 : Real.sqrt (2 / (δ * (N : ℝ))) < 1 / (16 * C ^ 2) :=
      (Real.sqrt_lt_sqrt (by positivity) hfrac_lt).trans_eq (Real.sqrt_sq (by positivity))
    have hin_lt : 1 * 2 * Real.log (2 * (N : ℝ) / δ) / (N : ℝ) < (1 / (2 * C)) ^ 2 :=
      hdiv_le.trans_lt ((by linarith : 4 * Real.sqrt (2 / (δ * (N : ℝ))) <
        4 * (1 / (16 * C ^ 2))).trans_eq (by field_simp [hC.ne']; ring))
    have hnn : 0 ≤ 1 * 2 * Real.log (2 * (N : ℝ) / δ) / (N : ℝ) := by
      have hgt1 : 1 ≤ 2 * (N : ℝ) / δ := (one_le_div hδ0).mpr (by
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
        linarith)
      exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hgt1)) hN_pos.le
    have hsqrt2 : Real.sqrt (1 * 2 * Real.log (2 * (N : ℝ) / δ) / (N : ℝ)) < 1 / (2 * C) :=
      (Real.sqrt_lt_sqrt hnn hin_lt).trans_eq (Real.sqrt_sq (by positivity))
    calc
      C * Real.sqrt (1 * 2 * Real.log (2 * (N : ℝ) / δ) / (N : ℝ))
          < C * (1 / (2 * C)) := mul_lt_mul_of_pos_left hsqrt2 hC
      _ = 1 / 2 := by field_simp [hC.ne']
  let q₁ : Fin (N + 1) → Fin 2 := fun _ ↦ 1
  have hq1_row0 : ∑ a : Fin 2, |empTransitionMatrix q₁ 0 a - rankOneChain π 0 a| = 1 := by
    have hv0 : transitionVisitCount q₁ 0 = 0 := by
      simp [q₁, transitionVisitCount_def]
    rw [Fin.sum_univ_two]
    simp only [empTransitionMatrix_apply, hv0, Nat.cast_zero, div_zero, zero_sub, abs_neg,
      rankOneChain, Matrix.of_apply, π, ↓reduceIte, one_ne_zero, abs_of_pos hη_pos,
      abs_of_pos (show 0 < 1 - η by linarith)]
    ring
  have hsub : {ω : ℕ → Fin 2 | (fun i : Fin (N + 1) ↦ ω i.1) ∈ ({q₁} : Set _)} ⊆
      {ω | C * Real.sqrt (1 * 2 * Real.log (2 * (N : ℝ) / δ) / (N : ℝ)) <
        Finset.univ.sup' Finset.univ_nonempty fun s : Fin 2 ↦
          ∑ a : Fin 2,
            |empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s a - rankOneChain π s a|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hω ⊢
    rw [hω]
    refine hrhs_lt.trans (lt_of_lt_of_le (by norm_num : (1 / 2 : ℝ) < 1) ?_)
    rw [← hq1_row0]
    exact Finset.le_sup'
      (f := fun s : Fin 2 ↦ ∑ a : Fin 2, |empTransitionMatrix q₁ s a - rankOneChain π s a|)
      (Finset.mem_univ 0)
  have hp_q1 : (markovPathLaw hπ hM).real
      {ω | (fun i : Fin (N + 1) ↦ ω i.1) ∈ ({q₁} : Set _)} = (1 - η) ^ (N + 1) := by
    rw [measureReal_markovPathLaw_prefix hπ hM N ({q₁} : Set _)]
    simp [q₁, finitePathWeight_def, rankOneChain, π, pow_succ']
  have hbern : 1 - δ ≤ (1 - η) ^ (N + 1) := by
    have h1 := one_sub_mul_le_pow_sub hη_pos.le (by linarith) (N + 1)
    have hmul : ((N + 1 : ℕ) : ℝ) * η = δ := mul_div_cancel₀ δ hN1_pos.ne'
    linarith
  calc
    δ < 1 - δ := by linarith
    _ ≤ (1 - η) ^ (N + 1) := hbern
    _ = (markovPathLaw hπ hM).real
          {ω | (fun i : Fin (N + 1) ↦ ω i.1) ∈ ({q₁} : Set _)} := hp_q1.symm
    _ ≤ _ := measureReal_mono hsub

private theorem sum_finitePathWeight_init {S : Type*} [Fintype S] {M : Matrix S S ℝ}
    (hM : IsStochasticMatrix M) (φ g : S → ℝ) :
    ∀ m : ℕ, (∑ p : Fin (m + 1) → S, finitePathWeight φ M p * g (p 0)) = ∑ x : S, φ x * g x
  | 0 => by
    rw [← (Equiv.funUnique (Fin 1) S).symm.sum_comp]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [finitePathWeight_def]
  | m + 1 => by
    have h1 := sum_finitePathWeight_succ φ M m (fun q _ ↦ g (q 0))
    have hcast (p : Fin (m + 2) → S) : (fun i : Fin (m + 1) ↦ p i.castSucc) 0 = p 0 := rfl
    simp_rw [hcast] at h1
    rw [h1]
    have hrow (q : Fin (m + 1) → S) : ∑ y : S, M (q (Fin.last m)) y * g (q 0) = g (q 0) := by
      rw [← Finset.sum_mul, hM.row_sum _, one_mul]
    simp_rw [hrow]
    exact sum_finitePathWeight_init hM φ g m

private theorem measureReal_prefix_le_piNorm_mul_sqrt_stationary {S : Type*} [Fintype S]
    [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {M : Matrix S S ℝ} {π φ : S → ℝ} (hM : IsStochasticMatrix M) (hπ : IsProbDist π)
    (hpos : ∀ x, 0 < π x) (hφ : IsProbDist φ) (m : ℕ) (E : Set (Fin (m + 1) → S)) :
    (markovPathLaw hφ hM).real {ω | (fun i : Fin (m + 1) ↦ ω i.1) ∈ E} ≤
      piNorm π φ *
        Real.sqrt ((markovPathLaw hπ hM).real {ω | (fun i : Fin (m + 1) ↦ ω i.1) ∈ E}) := by
  rw [measureReal_markovPathLaw_prefix hφ hM m E, measureReal_markovPathLaw_prefix hπ hM m E]
  have hfw_nn (q : Fin (m + 1) → S) : 0 ≤ finitePathWeight π M q := by
    rw [finitePathWeight_def]
    exact mul_nonneg (hπ.nonneg _) (Finset.prod_nonneg fun _ _ ↦ hM.nonneg _ _)
  let a : (Fin (m + 1) → S) → ℝ := fun q ↦ (φ (q 0) / π (q 0)) * Real.sqrt (finitePathWeight π M q)
  let b : (Fin (m + 1) → S) → ℝ := E.indicator fun q ↦ Real.sqrt (finitePathWeight π M q)
  have hab : (∑ q : Fin (m + 1) → S, E.indicator (finitePathWeight φ M) q) =
      ∑ q : Fin (m + 1) → S, a q * b q := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hq : q ∈ E
    · dsimp [a, b]
      rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, mul_assoc,
        Real.mul_self_sqrt (hfw_nn q), finitePathWeight_def, finitePathWeight_def, ← mul_assoc,
        div_mul_cancel₀ _ (hpos (q 0)).ne']
    · simp [b, hq]
  have ha2 : (∑ q : Fin (m + 1) → S, (a q) ^ 2) = ∑ x : S, (φ x) ^ 2 / π x := by
    have hpt : (∑ q : Fin (m + 1) → S, (a q) ^ 2) =
        ∑ q : Fin (m + 1) → S, finitePathWeight π M q * ((φ (q 0)) ^ 2 / (π (q 0)) ^ 2) :=
      Finset.sum_congr rfl fun q _ ↦ by
        dsimp [a]; rw [mul_pow, div_pow, Real.sq_sqrt (hfw_nn q), mul_comm]
    rw [hpt, sum_finitePathWeight_init hM π (fun x ↦ (φ x) ^ 2 / (π x) ^ 2) m]
    exact Finset.sum_congr rfl fun x _ ↦ by field_simp [(hpos x).ne']
  have hb2 : (∑ q : Fin (m + 1) → S, (b q) ^ 2) =
      ∑ q : Fin (m + 1) → S, E.indicator (finitePathWeight π M) q :=
    Finset.sum_congr rfl fun q _ ↦ by
      by_cases hq : q ∈ E <;> simp [b, hq, Real.sq_sqrt (hfw_nn q)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  rw [← hab, ha2, hb2] at hcs
  have hsqrt := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq_eq_abs,
    Real.sqrt_mul (Finset.sum_nonneg fun x _ ↦ div_nonneg (sq_nonneg _) (hpos x).le),
    ← piNorm_def] at hsqrt
  exact (le_abs_self _).trans hsqrt

private theorem measureReal_biUnion_le_sum {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (s : Finset ι) (A : ι → Set Ω) :
    P.real (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, P.real (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hat]
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)

private theorem row_l1_le_two {k N : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : IsStochasticMatrix M) (q : Fin (N + 1) → Fin k) (s : Fin k) :
    ∑ a : Fin k, |empTransitionMatrix q s a - M s a| ≤ 2 := by
  calc
    ∑ a : Fin k, |empTransitionMatrix q s a - M s a|
        ≤ ∑ a : Fin k, (empTransitionMatrix q s a + M s a) :=
          Finset.sum_le_sum fun a _ ↦ (abs_sub _ _).trans_eq
            (by rw [abs_of_nonneg (empTransitionMatrix_nonneg q s a),
              abs_of_nonneg (hM.nonneg s a)])
    _ = (∑ a : Fin k, empTransitionMatrix q s a) + ∑ a : Fin k, M s a := Finset.sum_add_distrib
    _ ≤ 1 + 1 := add_le_add (empTransitionMatrix_row_sum_le_one q s) (hM.row_sum s).le
    _ = 2 := by norm_num

private theorem prob_row_l1_ge_le {k N T : ℕ} (hk : 0 < k) (hN : 0 < N)
    {M : Matrix (Fin k) (Fin k) ℝ} {π φ : Fin k → ℝ}
    (hM : IsStochasticMatrix M) (hπ : IsProbDist π) (hstat : IsStationaryMeasure M π)
    (hpos : ∀ x, 0 < π x) (hφ : IsProbDist φ) (hT_pos : 0 < T) (hmix : M.maxTvDist π T ≤ 1 / 8)
    (s : Fin k) {u : ℝ} (hu : 0 ≤ u) :
    (markovPathLaw hφ hM).real
        {ω | u ≤ ∑ a : Fin k,
          |empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s a - M s a|} ≤
      piNorm π φ * Real.exp (-π s * (N : ℝ) / (4352 * (T : ℝ))) +
        2 * Real.exp ((k : ℝ) - π s * (N : ℝ) * u ^ 2 / 4) := by
  let P := markovPathLaw hφ hM
  have hne : Finset.univ.Nonempty (α := Finset (Fin k)) := ⟨∅, Finset.mem_univ _⟩
  set m₀ : ℝ := (1 / 2 : ℝ) * π s * (N : ℝ)
  have hm₀_pos : 0 < m₀ := by
    dsimp [m₀]; exact mul_pos (mul_pos (by norm_num) (hpos s)) (Nat.cast_pos.mpr hN)
  let A_low : Set (ℕ → Fin k) :=
    {ω | (transitionVisitCount (fun i : Fin (N + 1) ↦ ω i.1) s : ℝ) ≤ m₀}
  let A_sub (B : Finset (Fin k)) : Set (ℕ → Fin k) :=
    {ω | m₀ ≤ (transitionVisitCount (fun i : Fin (N + 1) ↦ ω i.1) s : ℝ) ∧
      u / 2 ≤ |(∑ b ∈ B, empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s b) -
        ∑ b ∈ B, M s b|}
  have hcov : {ω : ℕ → Fin k | u ≤ ∑ a : Fin k,
      |empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s a - M s a|} ⊆
      A_low ∪ ⋃ B ∈ (Finset.univ : Finset (Finset (Fin k))), A_sub B := by
    intro ω hω
    let q : Fin (N + 1) → Fin k := fun i ↦ ω i.1
    by_cases hvis : (transitionVisitCount q s : ℝ) ≤ m₀
    · exact Or.inl hvis
    · push Not at hvis
      have hv_pos : 0 < transitionVisitCount q s := by
        by_contra hv0
        have hz : transitionVisitCount q s = 0 := by omega
        simp [hz] at hvis
        linarith
      have hsum_eq : ∑ a : Fin k, empTransitionMatrix q s a = ∑ a : Fin k, M s a :=
        (empTransitionMatrix_row_sum_of_pos q hv_pos).trans (hM.row_sum s).symm
      have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      have htv := tvDistVec_eq_sup' (μ := fun a ↦ empTransitionMatrix q s a)
        (ν := fun a ↦ M s a) hsum_eq
      have hsup_ge : u / 2 ≤ Finset.univ.sup' Finset.univ_nonempty
          (fun B : Finset (Fin k) ↦ |∑ b ∈ B, (empTransitionMatrix q s b - M s b)|) := by
        rw [← htv, tvDistVec_apply]
        change u ≤ ∑ a : Fin k, |empTransitionMatrix q s a - M s a| at hω
        linarith
      obtain ⟨B, _, hB_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun B : Finset (Fin k) ↦ |∑ b ∈ B, (empTransitionMatrix q s b - M s b)|)
      rw [hB_eq, Finset.sum_sub_distrib] at hsup_ge
      exact Or.inr (Set.mem_biUnion (Finset.mem_univ B) ⟨hvis.le, hsup_ge⟩)
  have hlow_prob : P.real A_low ≤ piNorm π φ * Real.exp (-π s * (N : ℝ) / (4352 * (T : ℝ))) := by
    let E_low : Set (Fin (N + 1) → Fin k) := {q | (transitionVisitCount q s : ℝ) ≤ m₀}
    have hcs := measureReal_prefix_le_piNorm_mul_sqrt_stationary hM hπ hpos hφ N E_low
    let f_s : Fin k → ℝ := fun x ↦ if x = s then 1 else 0
    have hfs_Icc : ∀ x, f_s x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by dsimp [f_s]; split_ifs <;> norm_num
    have hst0 := markov_stationary_chernoff_lower (N := N) hM hπ hstat hT_pos hmix hfs_Icc
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    dsimp only at hst0
    have hμ : ∑ x : Fin k, π x * f_s x = π s := by simp [f_s]
    have hst : (markovPathLaw hπ hM).real
        {ω | ∑ i : Fin N, f_s (ω i.1) ≤ (1 - 1 / 2) * π s * (N : ℝ)} ≤
        Real.exp (-(1 / 2 : ℝ) ^ 2 * π s * (N : ℝ) / (544 * (T : ℝ))) := by
      rw [hμ] at hst0
      refine hst0.trans (Real.exp_le_exp.mpr ?_)
      have hnn : 0 ≤ (1 / 2 : ℝ) ^ 2 * π s * (N : ℝ) := by
        have := hπ.nonneg s; positivity
      rw [show -(1 / 2 : ℝ) ^ 2 * π s * (N : ℝ) / (72 * (T : ℝ)) =
          -((1 / 2 : ℝ) ^ 2 * π s * (N : ℝ) / (72 * (T : ℝ))) by ring,
        show -(1 / 2 : ℝ) ^ 2 * π s * (N : ℝ) / (544 * (T : ℝ)) =
          -((1 / 2 : ℝ) ^ 2 * π s * (N : ℝ) / (544 * (T : ℝ))) by ring, neg_le_neg_iff]
      have hT_r : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
      exact div_le_div_of_nonneg_left hnn (by positivity) (by linarith)
    have hset_eq : {ω : ℕ → Fin k | (fun i : Fin (N + 1) ↦ ω i.1) ∈ E_low} =
        {ω | ∑ i : Fin N, f_s (ω i.1) ≤ (1 - 1 / 2) * (∑ x : Fin k, π x * f_s x) * (N : ℝ)} := by
      ext ω
      change (transitionVisitCount (fun i : Fin (N + 1) ↦ ω i.1) s : ℝ) ≤ m₀ ↔ _
      rw [hμ, transitionVisitCount_def, Nat.cast_sum]
      simp only [Set.mem_ofPred_eq, f_s, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        Fin.val_castSucc]
      dsimp [m₀]; constructor <;> intro h <;> linarith
    have hA : P.real A_low =
        (markovPathLaw hφ hM).real {ω | (fun i : Fin (N + 1) ↦ ω i.1) ∈ E_low} := rfl
    rw [hset_eq] at hA hcs
    simp_rw [hμ] at hA hcs
    have hsqrt_exp :
        Real.sqrt (Real.exp (-(1 / 2 : ℝ) ^ 2 * π s * (N : ℝ) / (544 * (T : ℝ)))) =
          Real.exp (-π s * (N : ℝ) / (4352 * (T : ℝ))) := by
      have hexp_eq : -(1 / 2 : ℝ) ^ 2 * π s * (N : ℝ) / (544 * (T : ℝ)) =
          2 * (-π s * (N : ℝ) / (4352 * (T : ℝ))) := by ring
      rw [hexp_eq, two_mul, Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_pos _).le]
    exact hA.trans_le (hcs.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hst)
      (piNorm_nonneg π φ)).trans_eq (by rw [hsqrt_exp])))
  have hsub_prob : P.real (⋃ B ∈ (Finset.univ : Finset (Finset (Fin k))), A_sub B) ≤
      2 * Real.exp ((k : ℝ) - π s * (N : ℝ) * u ^ 2 / 4) := by
    have hcard : ((Finset.univ : Finset (Finset (Fin k))).card : ℝ) = (2 : ℝ) ^ k := by
      rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    have h2k : (2 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact (pow_le_pow_left₀ zero_le_two he1 k).trans_eq (by rw [← Real.exp_nat_mul, mul_one])
    calc
      P.real (⋃ B ∈ (Finset.univ : Finset (Finset (Fin k))), A_sub B)
          ≤ ∑ B ∈ (Finset.univ : Finset (Finset (Fin k))), P.real (A_sub B) :=
            measureReal_biUnion_le_sum P _ _
      _ ≤ ∑ _B ∈ (Finset.univ : Finset (Finset (Fin k))),
            2 * Real.exp (-2 * m₀ * (u / 2) ^ 2) :=
            Finset.sum_le_sum fun B _ ↦
              prob_row_subset_dev_of_min_visit hφ hM s B hm₀_pos (div_nonneg hu zero_le_two)
      _ = (2 : ℝ) ^ k * (2 * Real.exp (-π s * (N : ℝ) * u ^ 2 / 4)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
            congr 2; dsimp [m₀]; ring_nf
      _ ≤ Real.exp (k : ℝ) * (2 * Real.exp (-π s * (N : ℝ) * u ^ 2 / 4)) :=
            mul_le_mul_of_nonneg_right h2k (by positivity)
      _ = 2 * Real.exp ((k : ℝ) - π s * (N : ℝ) * u ^ 2 / 4) := by
            rw [mul_left_comm, ← Real.exp_add]; ring_nf
  exact ((measureReal_mono hcov (measure_ne_top _ _)).trans (measureReal_union_le _ _)).trans
    (add_le_add hlow_prob hsub_prob)

/-- **Repaired Lemma D.6 (high-probability uniform row-`L¹` bound, Wolfer & Kontorovich 2023)**:
restoring `π_min` in the denominator, for any `k`-state chain `(M, π)` with `M.maxTvDist π T ≤ 1/8`
and `∀ s, π_min ≤ π s` (`π_min > 0`), the uniform row-`L¹` estimation error is bounded above by
`√(17408 * T * (k + log(4 * k * ‖φ‖_π / δ)) / (π_min * N))` with probability at least `1 - δ`
(failure probability `≤ δ`) for all `N ≥ 1` and `δ ∈ (0, 1)`. -/
theorem markov_row_tv_high_prob {k N T : ℕ} (hk : 0 < k) (hN : 0 < N)
    {M : Matrix (Fin k) (Fin k) ℝ} {π φ : Fin k → ℝ}
    (hM : IsStochasticMatrix M) (hπ : IsProbDist π) (hstat : IsStationaryMeasure M π)
    (hφ : IsProbDist φ) (hT_pos : 0 < T) (hmix : M.maxTvDist π T ≤ 1 / 8)
    {π_min δ : ℝ} (hπ_min : 0 < π_min) (hmin : ∀ s : Fin k, π_min ≤ π s)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    (markovPathLaw hφ hM).real
      {ω | Real.sqrt (17408 * (T : ℝ) *
            ((k : ℝ) + Real.log (4 * (k : ℝ) * piNorm π φ / δ)) / (π_min * (N : ℝ))) <
          Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun s : Fin k ↦
            ∑ a : Fin k, |empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s a - M s a|} ≤ δ := by
  rcases hδ with ⟨hδ0, hδ1⟩
  have hpos : ∀ s : Fin k, 0 < π s := fun s ↦ hπ_min.trans_le (hmin s)
  have h1_norm : 1 ≤ piNorm π φ := one_le_piNorm hπ hpos hφ
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hT_real : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_pos
  set L := (k : ℝ) + Real.log (4 * (k : ℝ) * piNorm π φ / δ)
  have harg_gt1 : 1 < 4 * (k : ℝ) * piNorm π φ / δ :=
    (one_lt_div hδ0).mpr (by nlinarith)
  have hlog_pos : 0 < Real.log (4 * (k : ℝ) * piNorm π φ / δ) := Real.log_pos harg_gt1
  have hL_pos : 0 < L := by dsimp [L]; linarith
  set B := Real.sqrt (17408 * (T : ℝ) * L / (π_min * (N : ℝ)))
  by_cases hB2 : 2 ≤ B
  · have hemp : {ω : ℕ → Fin k | B < Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun s : Fin k ↦
        ∑ a : Fin k, |empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s a - M s a|} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (Finset.sup'_le _ _ fun s _ ↦ row_l1_le_two hM (fun i ↦ ω i.1) s).trans hB2
    rw [hemp, measureReal_empty]
    exact hδ0.le
  · push Not at hB2
    have hB_sq : B ^ 2 = 17408 * (T : ℝ) * L / (π_min * (N : ℝ)) :=
      Real.sq_sqrt (by positivity)
    have hB2_sq : B ^ 2 < 4 := by
      nlinarith [Real.sqrt_nonneg (17408 * (T : ℝ) * L / (π_min * (N : ℝ)))]
    have hdenom_gt : 4352 * (T : ℝ) * L < π_min * (N : ℝ) := by
      have := (div_lt_iff₀ (mul_pos hπ_min hN_real)).mp (hB_sq ▸ hB2_sq)
      linarith
    have hunion : {ω : ℕ → Fin k | B < Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun s : Fin k ↦
        ∑ a : Fin k, |empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s a - M s a|} ⊆
        ⋃ s ∈ (Finset.univ : Finset (Fin k)),
          {ω | B ≤ ∑ a : Fin k,
            |empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s a - M s a|} := by
      intro ω hω
      change B < _ at hω
      by_contra hnot
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
      exact (Finset.sup'_le _ _ fun s hs ↦ (hnot s hs).le).not_gt hω
    have hper_s (s : Fin k) :
        (markovPathLaw hφ hM).real
          {ω | B ≤ ∑ a : Fin k, |empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s a - M s a|} ≤
          δ / (k : ℝ) := by
      have hrow := prob_row_l1_ge_le hk hN hM hπ hstat hpos hφ hT_pos hmix s
        (u := B) (Real.sqrt_nonneg _)
      have hps : π_min ≤ π s := hmin s
      have ht1 : piNorm π φ * Real.exp (-π s * (N : ℝ) / (4352 * (T : ℝ))) ≤ δ / (2 * (k : ℝ)) := by
        have h1 : Real.log (2 * (k : ℝ) * piNorm π φ / δ) ≤ π s * (N : ℝ) / (4352 * (T : ℝ)) := by
          have hlog_le : Real.log (2 * (k : ℝ) * piNorm π φ / δ) ≤ L := by
            dsimp [L]
            have hle_arg : 2 * (k : ℝ) * piNorm π φ / δ ≤ 4 * (k : ℝ) * piNorm π φ / δ :=
              div_le_div_of_nonneg_right (by nlinarith) hδ0.le
            linarith [Real.log_le_log (by positivity) hle_arg]
          have hL_lt : L ≤ π_min * (N : ℝ) / (4352 * (T : ℝ)) :=
            (le_div_iff₀ (by positivity)).mpr (by linarith)
          exact hlog_le.trans (hL_lt.trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hps hN_real.le) (by positivity)))
        have hexp : Real.exp (-π s * (N : ℝ) / (4352 * (T : ℝ))) ≤
            δ / (2 * (k : ℝ) * piNorm π φ) := by
          rw [show -π s * (N : ℝ) / (4352 * (T : ℝ)) = -(π s * (N : ℝ) / (4352 * (T : ℝ))) by ring]
          exact (Real.exp_le_exp.mpr (neg_le_neg h1)).trans_eq
            (by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div])
        calc
          piNorm π φ * Real.exp (-π s * (N : ℝ) / (4352 * (T : ℝ)))
              ≤ piNorm π φ * (δ / (2 * (k : ℝ) * piNorm π φ)) :=
                mul_le_mul_of_nonneg_left hexp (piNorm_nonneg π φ)
          _ = δ / (2 * (k : ℝ)) := by
                field_simp [(by linarith : piNorm π φ ≠ 0), (by positivity : (k : ℝ) ≠ 0)]
      have ht2 : 2 * Real.exp ((k : ℝ) - π s * (N : ℝ) * B ^ 2 / 4) ≤ δ / (2 * (k : ℝ)) := by
        have hprod_ge : (k : ℝ) + Real.log (4 * (k : ℝ) / δ) ≤ π s * (N : ℝ) * B ^ 2 / 4 := by
          have hmin_eq : π_min * (N : ℝ) * B ^ 2 / 4 = 4352 * (T : ℝ) * L := by
            rw [hB_sq]; field_simp [hπ_min.ne', hN_real.ne']; ring
          have hL_ge : (k : ℝ) + Real.log (4 * (k : ℝ) / δ) ≤ L := by
            dsimp [L]
            exact add_le_add_right (Real.log_le_log (by positivity)
              (div_le_div_of_nonneg_right (by nlinarith) hδ0.le)) _
          calc
            (k : ℝ) + Real.log (4 * (k : ℝ) / δ) ≤ 1 * L := by rwa [one_mul]
            _ ≤ 4352 * (T : ℝ) * L :=
                  mul_le_mul_of_nonneg_right (by linarith) hL_pos.le
            _ = π_min * (N : ℝ) * B ^ 2 / 4 := hmin_eq.symm
            _ ≤ π s * (N : ℝ) * B ^ 2 / 4 :=
                  div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hps hN_real.le)
                      (sq_nonneg B)) (by norm_num)
        have hexp : Real.exp ((k : ℝ) - π s * (N : ℝ) * B ^ 2 / 4) ≤ δ / (4 * (k : ℝ)) :=
          (Real.exp_le_exp.mpr
            (show (k : ℝ) - π s * (N : ℝ) * B ^ 2 / 4 ≤ -(Real.log (4 * (k : ℝ) / δ)) by
              linarith)).trans_eq (by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div])
        calc
          2 * Real.exp ((k : ℝ) - π s * (N : ℝ) * B ^ 2 / 4)
              ≤ 2 * (δ / (4 * (k : ℝ))) := mul_le_mul_of_nonneg_left hexp zero_le_two
          _ = δ / (2 * (k : ℝ)) := by ring
      exact hrow.trans ((add_le_add ht1 ht2).trans_eq (by ring))
    calc
      (markovPathLaw hφ hM).real _
          ≤ ∑ s ∈ (Finset.univ : Finset (Fin k)),
              (markovPathLaw hφ hM).real {ω | B ≤ ∑ a : Fin k,
                |empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s a - M s a|} :=
            (measureReal_mono hunion (measure_ne_top _ _)).trans (measureReal_biUnion_le_sum _ _ _)
      _ ≤ ∑ _s ∈ (Finset.univ : Finset (Fin k)), (δ / (k : ℝ)) :=
            Finset.sum_le_sum fun s _ ↦ hper_s s
      _ = δ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_div_cancel₀ _ (by positivity)]

/-- **Expected row-`L¹` estimation bound (repaired `example_paper.tex:L1603`)**:
integrating the row-wise Hoeffding and state-visit Chernoff tails over shell levels bounds the
expected `L¹` error of row `s` by `O(‖φ‖_π exp(-c π(s) N / T) + √(k / (π(s) N)))`. -/
theorem expected_row_l1_le {k N T : ℕ} (hk : 0 < k) (hN : 0 < N)
    {M : Matrix (Fin k) (Fin k) ℝ} {π φ : Fin k → ℝ}
    (hM : IsStochasticMatrix M) (hπ : IsProbDist π) (hstat : IsStationaryMeasure M π)
    (hpos : ∀ x, 0 < π x) (hφ : IsProbDist φ) (hT_pos : 0 < T) (hmix : M.maxTvDist π T ≤ 1 / 8)
    (s : Fin k) :
    ∫ ω, (∑ a : Fin k, |empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s a - M s a|)
        ∂(markovPathLaw hφ hM) ≤
      2 * piNorm π φ * Real.exp (-π s * (N : ℝ) / (4352 * (T : ℝ))) +
        14 * Real.sqrt ((k : ℝ) / (π s * (N : ℝ))) := by
  let P := markovPathLaw hφ hM
  let R : (ℕ → Fin k) → ℝ :=
    fun ω ↦ ∑ a : Fin k, |empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s a - M s a|
  have hR_meas : Measurable R := by
    have hproj : Measurable (fun (ω : ℕ → Fin k) (i : Fin (N + 1)) ↦ ω i.1) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    exact (Measurable.of_discrete
      (f := fun q : Fin (N + 1) → Fin k ↦ ∑ a : Fin k, |empTransitionMatrix q s a - M s a|)).comp
      hproj
  have hR_nn (ω : ℕ → Fin k) : 0 ≤ R ω := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hR_le2 (ω : ℕ → Fin k) : R ω ≤ 2 := row_l1_le_two hM (fun i ↦ ω i.1) s
  have hR_int : Integrable R P :=
    Integrable.of_bound hR_meas.aestronglyMeasurable 2
      (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hR_nn ω)]; exact hR_le2 ω)
  have hps : 0 < π s := hpos s
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set r₀ : ℝ := Real.sqrt (8 * (k : ℝ) / (π s * (N : ℝ)))
  have hr0_pos : 0 < r₀ := Real.sqrt_pos.mpr (by positivity)
  have hr0_le : r₀ ≤ 3 * Real.sqrt ((k : ℝ) / (π s * (N : ℝ))) := by
    rw [show (3 : ℝ) = Real.sqrt 9 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      ← Real.sqrt_mul (by norm_num)]
    refine Real.sqrt_le_sqrt ?_
    rw [show 8 * (k : ℝ) / (π s * (N : ℝ)) = 8 * ((k : ℝ) / (π s * (N : ℝ))) by ring]
    have : 0 ≤ (k : ℝ) / (π s * (N : ℝ)) := by positivity
    linarith
  by_cases hr2 : 2 ≤ r₀
  · have hint2 : ∫ ω, R ω ∂P ≤ 2 :=
      (integral_mono hR_int (integrable_const 2) hR_le2).trans_eq (by simp [P])
    have hexp_nn : 0 ≤ 2 * piNorm π φ * Real.exp (-π s * (N : ℝ) / (4352 * (T : ℝ))) :=
      mul_nonneg (mul_nonneg zero_le_two (piNorm_nonneg π φ)) (Real.exp_pos _).le
    have hsqrt_nn : 0 ≤ Real.sqrt ((k : ℝ) / (π s * (N : ℝ))) := Real.sqrt_nonneg _
    linarith
  · push Not at hr2
    set p_low : ℝ := piNorm π φ * Real.exp (-π s * (N : ℝ) / (4352 * (T : ℝ)))
    let A_low : Set (ℕ → Fin k) :=
      {ω | (transitionVisitCount (fun i : Fin (N + 1) ↦ ω i.1) s : ℝ) ≤
        (1 / 2 : ℝ) * π s * (N : ℝ)}
    have hms_low : MeasurableSet A_low := by
      have hproj : Measurable (fun (ω : ℕ → Fin k) (i : Fin (N + 1)) ↦ ω i.1) :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
      exact (Measurable.of_discrete
        (f := fun q : Fin (N + 1) → Fin k ↦ (transitionVisitCount q s : ℝ))).comp hproj
        measurableSet_Iic
    have hlow_prob : P.real A_low ≤ p_low := by
      let E_low : Set (Fin (N + 1) → Fin k) :=
        {q | (transitionVisitCount q s : ℝ) ≤ (1 / 2 : ℝ) * π s * (N : ℝ)}
      have hcs := measureReal_prefix_le_piNorm_mul_sqrt_stationary hM hπ hpos hφ N E_low
      let f_s : Fin k → ℝ := fun x ↦ if x = s then 1 else 0
      have hfs_Icc : ∀ x, f_s x ∈ Set.Icc (0 : ℝ) 1 :=
        fun x ↦ by dsimp [f_s]; split_ifs <;> norm_num
      have hst0 := markov_stationary_chernoff_lower (N := N) hM hπ hstat hT_pos hmix hfs_Icc
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      dsimp only at hst0
      have hμ : ∑ x : Fin k, π x * f_s x = π s := by simp [f_s]
      have hst : (markovPathLaw hπ hM).real
          {ω | ∑ i : Fin N, f_s (ω i.1) ≤ (1 - 1 / 2) * π s * (N : ℝ)} ≤
          Real.exp (-(1 / 2 : ℝ) ^ 2 * π s * (N : ℝ) / (544 * (T : ℝ))) := by
        rw [hμ] at hst0
        refine hst0.trans (Real.exp_le_exp.mpr ?_)
        have hnn : 0 ≤ (1 / 2 : ℝ) ^ 2 * π s * (N : ℝ) := by positivity
        have hT_r : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
        rw [show -(1 / 2 : ℝ) ^ 2 * π s * (N : ℝ) / (72 * (T : ℝ)) =
            -((1 / 2 : ℝ) ^ 2 * π s * (N : ℝ) / (72 * (T : ℝ))) by ring,
          show -(1 / 2 : ℝ) ^ 2 * π s * (N : ℝ) / (544 * (T : ℝ)) =
            -((1 / 2 : ℝ) ^ 2 * π s * (N : ℝ) / (544 * (T : ℝ))) by ring, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left hnn (by positivity) (by linarith)
      have hset_eq : {ω : ℕ → Fin k | (fun i : Fin (N + 1) ↦ ω i.1) ∈ E_low} =
          {ω | ∑ i : Fin N, f_s (ω i.1) ≤ (1 - 1 / 2) * (∑ x : Fin k, π x * f_s x) * (N : ℝ)} := by
        ext ω
        change (transitionVisitCount (fun i : Fin (N + 1) ↦ ω i.1) s : ℝ) ≤ _ ↔ _
        rw [hμ, transitionVisitCount_def, Nat.cast_sum]
        simp only [Set.mem_ofPred_eq, f_s, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
          Fin.val_castSucc]
        constructor <;> intro h <;> linarith
      have hA : P.real A_low =
          (markovPathLaw hφ hM).real {ω | (fun i : Fin (N + 1) ↦ ω i.1) ∈ E_low} := rfl
      rw [hset_eq] at hA hcs
      simp_rw [hμ] at hA hcs
      have hsqrt_exp :
          Real.sqrt (Real.exp (-(1 / 2 : ℝ) ^ 2 * π s * (N : ℝ) / (544 * (T : ℝ)))) =
            Real.exp (-π s * (N : ℝ) / (4352 * (T : ℝ))) := by
        have hexp_eq : -(1 / 2 : ℝ) ^ 2 * π s * (N : ℝ) / (544 * (T : ℝ)) =
            2 * (-π s * (N : ℝ) / (4352 * (T : ℝ))) := by ring
        rw [hexp_eq, two_mul, Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_pos _).le]
      exact hA.trans_le (hcs.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hst)
        (piNorm_nonneg π φ)).trans_eq (by rw [hsqrt_exp])))
    let M_sh : ℕ := Nat.floor (2 / r₀) + 1
    let S_good (m : ℕ) : Set (ℕ → Fin k) :=
      {ω | ω ∉ A_low ∧ ((m + 1 : ℕ) : ℝ) * r₀ ≤ R ω}
    have hgood_tail (m : ℕ) : P.real (S_good m) ≤ 2 * (1 / 2 : ℝ) ^ (m + 1) := by
      set u := ((m + 1 : ℕ) : ℝ) * r₀
      have hu_nn : 0 ≤ u := by positivity
      set m₀ : ℝ := (1 / 2 : ℝ) * π s * (N : ℝ)
      have hm₀_pos : 0 < m₀ := by dsimp [m₀]; positivity
      have hcov : S_good m ⊆ ⋃ B ∈ (Finset.univ : Finset (Finset (Fin k))),
          {ω | m₀ ≤ (transitionVisitCount (fun i : Fin (N + 1) ↦ ω i.1) s : ℝ) ∧
            u / 2 ≤ |(∑ b ∈ B, empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s b) -
              ∑ b ∈ B, M s b|} := by
        rintro ω ⟨hvis_not, hRu⟩
        let q : Fin (N + 1) → Fin k := fun i ↦ ω i.1
        have hvis : m₀ < (transitionVisitCount q s : ℝ) := not_le.mp hvis_not
        have hv_pos : 0 < transitionVisitCount q s := by
          by_contra hv0; have hz : transitionVisitCount q s = 0 := by omega
          simp [hz] at hvis; linarith
        have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
        have htv := tvDistVec_eq_sup' (μ := fun a ↦ empTransitionMatrix q s a)
          (ν := fun a ↦ M s a) ((empTransitionMatrix_row_sum_of_pos q hv_pos).trans
            (hM.row_sum s).symm)
        have hsup_ge : u / 2 ≤ Finset.univ.sup' Finset.univ_nonempty
            (fun B : Finset (Fin k) ↦ |∑ b ∈ B, (empTransitionMatrix q s b - M s b)|) := by
          rw [← htv, tvDistVec_apply]; change u ≤ R ω at hRu; dsimp [R] at hRu; linarith
        obtain ⟨B, _, hB_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun B : Finset (Fin k) ↦ |∑ b ∈ B, (empTransitionMatrix q s b - M s b)|)
        rw [hB_eq, Finset.sum_sub_distrib] at hsup_ge
        exact Set.mem_biUnion (Finset.mem_univ B) ⟨hvis.le, hsup_ge⟩
      have hcard : ((Finset.univ : Finset (Finset (Fin k))).card : ℝ) = (2 : ℝ) ^ k := by
        rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      have h2k : (2 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        exact (pow_le_pow_left₀ zero_le_two he1 k).trans_eq (by rw [← Real.exp_nat_mul, mul_one])
      have hu2 : π s * (N : ℝ) * u ^ 2 / 4 = 2 * (k : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 := by
        dsimp [u, r₀]
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        field_simp [hps.ne', hN_real.ne']; ring
      have hexp_le : Real.exp ((k : ℝ) - π s * (N : ℝ) * u ^ 2 / 4) ≤ (1 / 2 : ℝ) ^ (m + 1) := by
        rw [hu2]
        have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        have hm_sq : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
        have hkm1 : (k : ℝ) ≤ (k : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 :=
          le_mul_of_one_le_right (by linarith) (hm1.trans hm_sq)
        have hkm2 : ((m + 1 : ℕ) : ℝ) ≤ (k : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 :=
          hm_sq.trans (le_mul_of_one_le_left (by positivity) hk_real)
        have hrate : (k : ℝ) - 2 * (k : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 ≤ -((m + 1 : ℕ) : ℝ) := by
          linarith
        have he_half : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ zero_lt_two (by linarith [Real.add_one_le_exp (1 : ℝ)])
        calc
          Real.exp ((k : ℝ) - 2 * (k : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2)
              ≤ Real.exp (-((m + 1 : ℕ) : ℝ)) := Real.exp_le_exp.mpr hrate
          _ = (Real.exp (-1)) ^ (m + 1) := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ (1 / 2 : ℝ) ^ (m + 1) := pow_le_pow_left₀ (Real.exp_pos _).le he_half (m + 1)
      calc
        P.real (S_good m)
            ≤ ∑ B ∈ (Finset.univ : Finset (Finset (Fin k))),
                P.real {ω | m₀ ≤ (transitionVisitCount (fun i : Fin (N + 1) ↦ ω i.1) s : ℝ) ∧
                  u / 2 ≤ |(∑ b ∈ B, empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s b) -
                    ∑ b ∈ B, M s b|} :=
              (measureReal_mono hcov (measure_ne_top _ _)).trans (measureReal_biUnion_le_sum P _ _)
        _ ≤ ∑ _B ∈ (Finset.univ : Finset (Finset (Fin k))),
              2 * Real.exp (-2 * m₀ * (u / 2) ^ 2) :=
              Finset.sum_le_sum fun B _ ↦
                prob_row_subset_dev_of_min_visit hφ hM s B hm₀_pos (div_nonneg hu_nn zero_le_two)
        _ = (2 : ℝ) ^ k * (2 * Real.exp (-π s * (N : ℝ) * u ^ 2 / 4)) := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard]; congr 2; dsimp [m₀]; ring_nf
        _ ≤ 2 * Real.exp ((k : ℝ) - π s * (N : ℝ) * u ^ 2 / 4) := by
              have := mul_le_mul_of_nonneg_right h2k
                (show 0 ≤ 2 * Real.exp (-π s * (N : ℝ) * u ^ 2 / 4) by positivity)
              refine this.trans_eq ?_
              rw [mul_left_comm, ← Real.exp_add]; ring_nf
        _ ≤ 2 * (1 / 2 : ℝ) ^ (m + 1) := mul_le_mul_of_nonneg_left hexp_le zero_le_two
    let ind_low : (ℕ → Fin k) → ℝ := A_low.indicator fun _ ↦ 2
    let ind_sh (m : ℕ) : (ℕ → Fin k) → ℝ := (S_good m).indicator fun _ ↦ 1
    have hms_good (m : ℕ) : MeasurableSet (S_good m) :=
      hms_low.compl.inter (measurableSet_le measurable_const hR_meas)
    have hpt (ω : ℕ → Fin k) :
        R ω ≤ ind_low ω + r₀ + r₀ * ∑ m ∈ Finset.range M_sh, ind_sh m ω := by
      by_cases hω : ω ∈ A_low
      · have h1 : ind_low ω = 2 := Set.indicator_of_mem hω _
        have h2 : 0 ≤ ∑ m ∈ Finset.range M_sh, ind_sh m ω :=
          Finset.sum_nonneg fun m _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
        linarith [hR_le2 ω, mul_nonneg hr0_pos.le h2]
      · have h1 : ind_low ω = 0 := Set.indicator_of_notMem hω _
        let j : ℕ := Nat.floor (R ω / r₀)
        have hj_lt : j < M_sh :=
          Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right (hR_le2 ω) hr0_pos.le))
        have hR_lt : R ω < ((j : ℝ) + 1) * r₀ :=
          (div_lt_iff₀ hr0_pos).mp (Nat.lt_floor_add_one (R ω / r₀))
        have hcard : (j : ℝ) ≤ ∑ m ∈ Finset.range M_sh, ind_sh m ω := by
          calc
            (j : ℝ) = ∑ _m ∈ Finset.range j, (1 : ℝ) := by simp
            _ ≤ ∑ m ∈ Finset.range j, ind_sh m ω := Finset.sum_le_sum fun m hm ↦ by
                have hm_lt := Finset.mem_range.mp hm
                have hm_le : ((m + 1 : ℕ) : ℝ) * r₀ ≤ R ω := by
                  have hle_j : ((m + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hm_lt
                  exact (mul_le_mul_of_nonneg_right hle_j hr0_pos.le).trans
                    ((le_div_iff₀ hr0_pos).mp (Nat.floor_le (div_nonneg (hR_nn ω) hr0_pos.le)))
                have hmem : ω ∈ S_good m := ⟨hω, hm_le⟩
                exact (Set.indicator_of_mem hmem (fun _ ↦ (1 : ℝ))).symm.le
            _ ≤ ∑ m ∈ Finset.range M_sh, ind_sh m ω :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj_lt.le) fun _ _ _ ↦
                  Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
        linarith [mul_le_mul_of_nonneg_left hcard hr0_pos.le]
    have hint_low : Integrable ind_low P := (integrable_const 2).indicator hms_low
    have hint_sh : ∀ m ∈ Finset.range M_sh, Integrable (ind_sh m) P :=
      fun m _ ↦ (integrable_const 1).indicator (hms_good m)
    have hint_sum : Integrable (fun ω ↦ ∑ m ∈ Finset.range M_sh, ind_sh m ω) P :=
      integrable_finsetSum _ hint_sh
    have hgeom : ∑ m ∈ Finset.range M_sh, (1 / 2 : ℝ) ^ (m + 1) ≤ 1 := by
      have hident : ∀ n : ℕ, ∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ (m + 1) =
          1 - (1 / 2 : ℝ) ^ n := by
        intro n; induction n with
        | zero => simp
        | succ d ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
      rw [hident M_sh]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) M_sh]
    have hadd1 : ∫ ω, ((ind_low ω + r₀) + r₀ * ∑ m ∈ Finset.range M_sh, ind_sh m ω) ∂P =
        (∫ ω, (ind_low ω + r₀) ∂P) + ∫ ω, r₀ * ∑ m ∈ Finset.range M_sh, ind_sh m ω ∂P :=
      integral_add (hint_low.add (integrable_const r₀)) (hint_sum.const_mul r₀)
    have hadd2 : ∫ ω, (ind_low ω + r₀) ∂P = (∫ ω, ind_low ω ∂P) + ∫ _, r₀ ∂P :=
      integral_add hint_low (integrable_const r₀)
    have hp_low_eq : 2 * p_low =
        2 * piNorm π φ * Real.exp (-π s * (N : ℝ) / (4352 * (T : ℝ))) := by
      dsimp only [p_low]; ring
    calc
      ∫ ω, R ω ∂P
          ≤ ∫ ω, (ind_low ω + r₀ + r₀ * ∑ m ∈ Finset.range M_sh, ind_sh m ω) ∂P :=
            integral_mono hR_int ((hint_low.add (integrable_const r₀)).add
              (hint_sum.const_mul r₀)) hpt
      _ = 2 * P.real A_low + r₀ + r₀ * ∑ m ∈ Finset.range M_sh, P.real (S_good m) := by
            rw [hadd1, hadd2, integral_indicator_const _ hms_low, smul_eq_mul, mul_comm _ 2,
              integral_const_mul, integral_finsetSum _ hint_sh]
            simp only [ind_sh, integral_indicator_const _ (hms_good _), smul_eq_mul, mul_one,
              integral_const, probReal_univ, one_mul, P]
      _ ≤ 2 * p_low + r₀ + r₀ * (2 * ∑ m ∈ Finset.range M_sh, (1 / 2 : ℝ) ^ (m + 1)) := by
            have hsum_le : ∑ m ∈ Finset.range M_sh, P.real (S_good m) ≤
                2 * ∑ m ∈ Finset.range M_sh, (1 / 2 : ℝ) ^ (m + 1) := by
              rw [Finset.mul_sum]; exact Finset.sum_le_sum fun m _ ↦ hgood_tail m
            linarith [mul_le_mul_of_nonneg_left hsum_le hr0_pos.le]
      _ ≤ 2 * p_low + 3 * r₀ := by
            linarith [mul_le_mul_of_nonneg_left hgeom (by positivity : 0 ≤ 2 * r₀)]
      _ ≤ 2 * piNorm π φ * Real.exp (-π s * (N : ℝ) / (4352 * (T : ℝ))) +
            14 * Real.sqrt ((k : ℝ) / (π s * (N : ℝ))) := by
            linarith [hp_low_eq, Real.sqrt_nonneg ((k : ℝ) / (π s * (N : ℝ)))]

/-- Under Assumption D.1 (`IsErgodicBoundedChain M π c₀ T`), every row `s : Fin k` satisfies the
uniform `O(k / √N)` expected `L¹` bound for any initial distribution `φ`. -/
theorem expected_row_l1_le_of_ergodicBounded {k N T : ℕ} (hN : 0 < N)
    {M : Matrix (Fin k) (Fin k) ℝ} {π φ : Fin k → ℝ} {c₀ : ℝ}
    (h : IsErgodicBoundedChain M π c₀ T) (hφ : IsProbDist φ) (s : Fin k) :
    ∫ ω, (∑ a : Fin k, |empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s a - M s a|)
        ∂(markovPathLaw hφ h.stochastic) ≤
      (14 / Real.sqrt c₀ + 2 * Real.sqrt (4352 * (T : ℝ)) / c₀) *
        ((k : ℝ) / Real.sqrt (N : ℝ)) := by
  have hk : 0 < k := h.k_pos
  have hc0 : 0 < c₀ := h.c₀_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr h.T_pos
  have hbase := expected_row_l1_le hk hN h.stochastic h.probDist h.stationary h.stationary_pos
    hφ h.T_pos h.mix_le s
  have hnorm : piNorm π φ ≤ Real.sqrt ((k : ℝ) / c₀) := by
    refine (piNorm_le_inv_sqrt_min hφ (div_pos hc0 hk_pos) h.min_stationary).trans_eq ?_
    rw [one_div, ← Real.sqrt_inv, inv_div]
  set u : ℝ := π s * (N : ℝ) / (4352 * (T : ℝ))
  have hu_ge : c₀ * (N : ℝ) / (4352 * (T : ℝ) * (k : ℝ)) ≤ u := by
    dsimp [u]
    calc
      c₀ * (N : ℝ) / (4352 * (T : ℝ) * (k : ℝ))
          = (c₀ / (k : ℝ)) * (N : ℝ) / (4352 * (T : ℝ)) := by ring
      _ ≤ π s * (N : ℝ) / (4352 * (T : ℝ)) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (h.min_stationary s) hN_pos.le) (by positivity)
  have hu_pos : 0 < u := (by positivity : 0 < c₀ * (N : ℝ) / (4352 * (T : ℝ) * (k : ℝ))).trans_le
    hu_ge
  have hexp_u : Real.exp (-π s * (N : ℝ) / (4352 * (T : ℝ))) ≤
      Real.sqrt (4352 * (T : ℝ) * (k : ℝ) / (c₀ * (N : ℝ))) := by
    have h1 : u ≤ (Real.exp (u / 2)) ^ 2 := by
      rw [sq, ← Real.exp_add, add_halves]
      linarith [Real.add_one_le_exp u]
    have h2 : Real.sqrt u ≤ Real.exp (u / 2) :=
      (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (Real.exp_pos _).le)
    have h3 : Real.exp (-u) ≤ Real.exp (-u / 2) := Real.exp_le_exp.mpr (by linarith)
    have h4 : Real.exp (-u / 2) ≤ 1 / Real.sqrt u := by
      rw [show -u / 2 = -(u / 2) by ring, Real.exp_neg, one_div]
      exact inv_anti₀ (Real.sqrt_pos.mpr hu_pos) h2
    have h5 : 1 / Real.sqrt u ≤ Real.sqrt (4352 * (T : ℝ) * (k : ℝ) / (c₀ * (N : ℝ))) := by
      rw [one_div, ← Real.sqrt_inv]
      refine Real.sqrt_le_sqrt ?_
      exact (inv_anti₀ (by positivity) hu_ge).trans_eq (inv_div _ _)
    rw [show -π s * (N : ℝ) / (4352 * (T : ℝ)) = -u by dsimp [u]; ring]
    exact h3.trans (h4.trans h5)
  have hterm1 : 2 * piNorm π φ * Real.exp (-π s * (N : ℝ) / (4352 * (T : ℝ))) ≤
      (2 * Real.sqrt (4352 * (T : ℝ)) / c₀) * ((k : ℝ) / Real.sqrt (N : ℝ)) := by
    calc
      2 * piNorm π φ * Real.exp (-π s * (N : ℝ) / (4352 * (T : ℝ)))
          ≤ 2 * Real.sqrt ((k : ℝ) / c₀) *
              Real.sqrt (4352 * (T : ℝ) * (k : ℝ) / (c₀ * (N : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hnorm zero_le_two) hexp_u (Real.exp_pos _).le
              (by positivity)
      _ = 2 * Real.sqrt (4352 * (T : ℝ) * (k : ℝ) ^ 2 / (c₀ ^ 2 * (N : ℝ))) := by
            rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
            congr 2; field_simp [hc0.ne', hN_pos.ne']
      _ = (2 * Real.sqrt (4352 * (T : ℝ)) / c₀) * ((k : ℝ) / Real.sqrt (N : ℝ)) := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
              Real.sqrt_sq hk_pos.le, Real.sqrt_mul (sq_nonneg c₀), Real.sqrt_sq hc0.le]
            field_simp [hc0.ne', (Real.sqrt_pos.mpr hN_pos).ne']
  have hterm2 : 14 * Real.sqrt ((k : ℝ) / (π s * (N : ℝ))) ≤
      (14 / Real.sqrt c₀) * ((k : ℝ) / Real.sqrt (N : ℝ)) := by
    have hle : (k : ℝ) / (π s * (N : ℝ)) ≤ (k : ℝ) ^ 2 / (c₀ * (N : ℝ)) := by
      calc
        (k : ℝ) / (π s * (N : ℝ))
            ≤ (k : ℝ) / ((c₀ / (k : ℝ)) * (N : ℝ)) :=
              div_le_div_of_nonneg_left hk_pos.le (by positivity)
                (mul_le_mul_of_nonneg_right (h.min_stationary s) hN_pos.le)
        _ = (k : ℝ) ^ 2 / (c₀ * (N : ℝ)) := by field_simp [hk_pos.ne', hc0.ne', hN_pos.ne']
    calc
      14 * Real.sqrt ((k : ℝ) / (π s * (N : ℝ)))
          ≤ 14 * Real.sqrt ((k : ℝ) ^ 2 / (c₀ * (N : ℝ))) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) (by norm_num)
      _ = (14 / Real.sqrt c₀) * ((k : ℝ) / Real.sqrt (N : ℝ)) := by
            rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hk_pos.le, Real.sqrt_mul hc0.le]
            field_simp [(Real.sqrt_pos.mpr hc0).ne', (Real.sqrt_pos.mpr hN_pos).ne']
  calc
    ∫ ω, (∑ a : Fin k, |empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s a - M s a|)
        ∂(markovPathLaw hφ h.stochastic)
        ≤ 2 * piNorm π φ * Real.exp (-π s * (N : ℝ) / (4352 * (T : ℝ))) +
            14 * Real.sqrt ((k : ℝ) / (π s * (N : ℝ))) := hbase
    _ ≤ (2 * Real.sqrt (4352 * (T : ℝ)) / c₀) * ((k : ℝ) / Real.sqrt (N : ℝ)) +
          (14 / Real.sqrt c₀) * ((k : ℝ) / Real.sqrt (N : ℝ)) := add_le_add hterm1 hterm2
    _ = _ := by ring

end RowTVConcentration

end Papers.arxiv_2510_07500
