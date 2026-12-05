module

/- Source paper attribution (adapted work):
   Adapted from: A. M. Kabaeva, A. V. Logachov, A. A. Yambartsev,
   "Bounds for the Success Probability in the Odds Theorem",
   arXiv:2511.21370 (2025-11-26, stat1_v4.tex), https://arxiv.org/abs/2511.21370.
   Copyright (c) 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization
   adapted from the preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Probability.OptimalStopping.OddsTheorem

/-!
# Upper Bound on the Success Probability in Bruss's Odds Theorem

This module formalizes Lemma 1 and Theorem 3 of A. M. Kabaeva, A. V. Logachov, and
A. A. Yambartsev, *Bounds for the Success Probability in the Odds Theorem*
(`stat1_v4.tex`), establishing the sharp upper bound
$V_n \le \frac{R_s}{1 + R_s}$ on the winning probability in Bruss's odds theorem, its
probability-space formulation over `ProbabilityTheory.brussFiltration`, explicit attainment
realizations on `ProbabilityTheory.brussBernoulliMeasure`, and the sharp repaired characterization
of equality together with counterexamples to the unguarded uniqueness claim in the preprint.

## Main declarations

* **Simplex log-sum bound and product inequality**:
  `Papers.arxiv_2511_21370.simplexDomain`,
  `Papers.arxiv_2511_21370.simplexDomain_def`,
  `Papers.arxiv_2511_21370.mem_simplexDomain_iff`,
  `Papers.arxiv_2511_21370.nonempty_simplexDomain`,
  `Papers.arxiv_2511_21370.bddAbove_neg_sum_log_one_add`,
  `Papers.arxiv_2511_21370.neg_sum_log_one_add_le_of_mem_simplexDomain`,
  `Papers.arxiv_2511_21370.sSup_neg_sum_log_one_add_le`,
  `Papers.arxiv_2511_21370.sSup_neg_sum_log_one_add_eq`,
  `Papers.arxiv_2511_21370.neg_sum_log_one_add_eq_of_single`,
  `Papers.arxiv_2511_21370.one_add_sum_le_prod_one_add`,
  `Papers.arxiv_2511_21370.one_add_sum_eq_prod_one_add_iff`.
* **Upper bound and equality characterization for Bruss's value**:
  `Papers.arxiv_2511_21370.brussThreshold_sub_one_lt`,
  `Papers.arxiv_2511_21370.brussValue_le_div_one_add`,
  `Papers.arxiv_2511_21370.measureReal_brussWinEvent_le_div_one_add`,
  `Papers.arxiv_2511_21370.IsBrussAdmissible.measureReal_brussWinEvent_le_div_one_add`,
  `Papers.arxiv_2511_21370.brussValue_eq_div_one_add_of_eq`,
  `Papers.arxiv_2511_21370.exists_bruss_upperBound_equality_realization`,
  `Papers.arxiv_2511_21370.brussValue_eq_div_one_add_iff`,
  `Papers.arxiv_2511_21370.brussValue_eq_div_one_add_iff_exists`,
  `Papers.arxiv_2511_21370.brussValue_eq_div_one_add_iff_of_one_le`,
  `Papers.arxiv_2511_21370.brussValue_eq_div_one_add_iff_of_two_le`,
  `Papers.arxiv_2511_21370.measureReal_brussWinEvent_eq_div_one_add_iff`,
  `Papers.arxiv_2511_21370.measureReal_brussWinEvent_eq_div_one_add_iff_exists`,
  `Papers.arxiv_2511_21370.measureReal_brussWinEvent_eq_div_one_add_iff_of_one_le`.
* **Counterexamples for the Theorem 3 equality claim**:
  `Papers.arxiv_2511_21370.erratum_th3_counterexample_below_threshold`,
  `Papers.arxiv_2511_21370.erratum_th3_counterexample_threshold_one`.

## Source correspondence

All references below refer to `stat1_v4.tex` (`arXiv:2511.21370`):

* `\label{l1}` (lines 450–495, equations `\eqref{08.07.1}`–`\eqref{08.07.3}`):
  `Papers.arxiv_2511_21370.simplexDomain`,
  `Papers.arxiv_2511_21370.nonempty_simplexDomain`,
  `Papers.arxiv_2511_21370.bddAbove_neg_sum_log_one_add`,
  `Papers.arxiv_2511_21370.neg_sum_log_one_add_le_of_mem_simplexDomain`,
  `Papers.arxiv_2511_21370.sSup_neg_sum_log_one_add_le`,
  `Papers.arxiv_2511_21370.sSup_neg_sum_log_one_add_eq`,
  `Papers.arxiv_2511_21370.neg_sum_log_one_add_eq_of_single`,
  `Papers.arxiv_2511_21370.one_add_sum_le_prod_one_add`,
  `Papers.arxiv_2511_21370.one_add_sum_eq_prod_one_add_iff`.
* `\label{th3}` (lines 327–337, proof lines 426–445, equations `\eqref{11.07.7}`–`\eqref{11.07.8}`):
  `Papers.arxiv_2511_21370.brussValue_le_div_one_add`,
  `Papers.arxiv_2511_21370.measureReal_brussWinEvent_le_div_one_add`,
  `Papers.arxiv_2511_21370.IsBrussAdmissible.measureReal_brussWinEvent_le_div_one_add`,
  `Papers.arxiv_2511_21370.brussValue_eq_div_one_add_of_eq`,
  `Papers.arxiv_2511_21370.exists_bruss_upperBound_equality_realization`,
  `Papers.arxiv_2511_21370.brussValue_eq_div_one_add_iff`,
  `Papers.arxiv_2511_21370.brussValue_eq_div_one_add_iff_exists`,
  `Papers.arxiv_2511_21370.brussValue_eq_div_one_add_iff_of_one_le`,
  `Papers.arxiv_2511_21370.brussValue_eq_div_one_add_iff_of_two_le`,
  `Papers.arxiv_2511_21370.measureReal_brussWinEvent_eq_div_one_add_iff`.

## Formalization Notes

In `stat1_v4.tex` (`arXiv:2511.21370`), Theorem 3 (`\label{th3}`, lines 333–336,
`\eqref{11.07.8}`) and lines 440–444 assert that equality $V_n = R_s / (1 + R_s)$ holds only when
$p_s = R_s / (1 + R_s)$ and $p_j = 0$ for all $j \ne s$. Two statement discrepancies arise:

1. For indices $j < s$, the probabilities $p_j$ do not enter $V_n$ or $R_s$, so when $s \ge 2$
   they may be nonzero without affecting $s$, $R_s$, or equality
   (`Papers.arxiv_2511_21370.erratum_th3_counterexample_below_threshold`).
2. When $s = 1$ and $0 < R_1 < 1$, equality holds whenever all odds mass in $\{1, \dots, n\}$
   is concentrated at any single coordinate $i$
   (`Papers.arxiv_2511_21370.erratum_th3_counterexample_threshold_one`).

The sharp necessary and sufficient conditions are proved in
`Papers.arxiv_2511_21370.brussValue_eq_div_one_add_iff`,
`Papers.arxiv_2511_21370.brussValue_eq_div_one_add_iff_exists`, and
`Papers.arxiv_2511_21370.brussValue_eq_div_one_add_iff_of_one_le`.
-/

public section

namespace Papers.arxiv_2511_21370

open Filter Set MeasureTheory ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory

/-! ### Simplex log-sum bound and product inequality -/

section SimplexLogBound

/-- Simplex domain `{x : Fin k → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j = a}` of nonnegative vectors
with total coordinate sum `a`. -/
@[expose] def simplexDomain (k : ℕ) (a : ℝ) : Set (Fin k → ℝ) :=
  {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j = a}

/-- Definitional unfolding of `Papers.arxiv_2511_21370.simplexDomain`. -/
theorem simplexDomain_def (k : ℕ) (a : ℝ) :
    simplexDomain k a = {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j = a} := rfl

@[simp, grind =]
theorem mem_simplexDomain_iff {k : ℕ} {a : ℝ} {x : Fin k → ℝ} :
    x ∈ simplexDomain k a ↔ (∀ j, 0 ≤ x j) ∧ ∑ j, x j = a := Iff.rfl

/-- `simplexDomain k a` is nonempty whenever `0 < k` and `0 ≤ a`. -/
theorem nonempty_simplexDomain {k : ℕ} {a : ℝ} (hk : 0 < k) (ha : 0 ≤ a) :
    (simplexDomain k a).Nonempty := by
  refine ⟨fun j ↦ if j = ⟨0, hk⟩ then a else 0, mem_simplexDomain_iff.mpr ⟨fun j ↦ ?_, ?_⟩⟩
  · split_ifs <;> [exact ha; exact le_rfl]
  · simp

/-- The image of `simplexDomain k a` under `x ↦ -∑ j, Real.log (1 + x j)` is bounded above. -/
theorem bddAbove_neg_sum_log_one_add (k : ℕ) (a : ℝ) :
    BddAbove ((fun x : Fin k → ℝ ↦ -∑ j, Real.log (1 + x j)) '' simplexDomain k a) := by
  refine ⟨0, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  have hnonneg : ∀ j, 0 ≤ Real.log (1 + x j) := fun j ↦
    Real.log_nonneg (by linarith [(mem_simplexDomain_iff.mp hx).1 j])
  exact neg_nonpos.mpr (Finset.sum_nonneg fun j _ ↦ hnonneg j)

private lemma neg_log_one_add_sub_le {a b : ℝ} (hb : b ∈ Set.Icc 0 a) :
    -Real.log (1 + b) - Real.log (1 + a - b) ≤ -Real.log (1 + a) := by
  have hb0 : 0 ≤ b := hb.1
  have hba : 0 ≤ a - b := sub_nonneg.mpr hb.2
  have ha0 : 0 ≤ a := hb0.trans hb.2
  have h1b : 0 < 1 + b := by linarith
  have h1ab : 0 < 1 + a - b := by linarith
  have hmul : 1 + a ≤ (1 + b) * (1 + a - b) := by
    have hdiff : (1 + b) * (1 + a - b) - (1 + a) = b * (a - b) := by ring
    linarith [mul_nonneg hb0 hba]
  have hlog : Real.log (1 + a) ≤ Real.log (1 + b) + Real.log (1 + a - b) := by
    rw [← Real.log_mul h1b.ne' h1ab.ne']
    exact Real.log_le_log (by linarith) hmul
  linarith

/-- For every `x ∈ simplexDomain k a`, `-∑ j, Real.log (1 + x j) ≤ -Real.log (1 + a)`. -/
theorem neg_sum_log_one_add_le_of_mem_simplexDomain {k : ℕ} {a : ℝ} {x : Fin k → ℝ}
    (hx : x ∈ simplexDomain k a) :
    -∑ j, Real.log (1 + x j) ≤ -Real.log (1 + a) := by
  induction k generalizing a with
  | zero =>
    have ha0 : a = 0 := by simpa using (mem_simplexDomain_iff.mp hx).2.symm
    simp [ha0]
  | succ k ih =>
    obtain ⟨hx_nn, hx_sum⟩ := mem_simplexDomain_iff.mp hx
    let x' : Fin k → ℝ := fun j ↦ x (Fin.castSucc j)
    let b : ℝ := ∑ j, x' j
    have hx' : x' ∈ simplexDomain k b :=
      mem_simplexDomain_iff.mpr ⟨fun j ↦ hx_nn (Fin.castSucc j), rfl⟩
    have hsum_split : b + x (Fin.last k) = a := by
      simpa [b, x', Fin.sum_univ_castSucc] using hx_sum
    have hlast : x (Fin.last k) = a - b := by linarith
    have hb0 : 0 ≤ b := Finset.sum_nonneg fun j _ ↦ hx_nn (Fin.castSucc j)
    have hba : b ≤ a := by linarith [hx_nn (Fin.last k)]
    have hstep : -Real.log (1 + b) - Real.log (1 + a - b) ≤ -Real.log (1 + a) :=
      neg_log_one_add_sub_le ⟨hb0, hba⟩
    have hih := ih hx'
    rw [Fin.sum_univ_castSucc, neg_add, ← sub_eq_add_neg]
    dsimp only [x'] at hih
    rw [hlast, ← add_sub_assoc]
    linarith

/-- Supremum upper bound on `simplexDomain k a` for `0 < k` and `0 ≤ a`:
`sSup ((fun x : Fin k → ℝ ↦ -∑ j, Real.log (1 + x j)) '' simplexDomain k a) ≤ -Real.log (1 + a)`. -/
theorem sSup_neg_sum_log_one_add_le {k : ℕ} {a : ℝ} (hk : 0 < k) (ha : 0 ≤ a) :
    sSup ((fun x : Fin k → ℝ ↦ -∑ j, Real.log (1 + x j)) '' simplexDomain k a) ≤
      -Real.log (1 + a) := by
  refine csSup_le ((nonempty_simplexDomain hk ha).image _) ?_
  rintro y ⟨x, hx, rfl⟩
  exact neg_sum_log_one_add_le_of_mem_simplexDomain hx

/-- For `0 ≤ a`, concentrating all mass `a` at a single coordinate `i : Fin k` produces a point
`x ∈ simplexDomain k a` attaining `-∑ j, Real.log (1 + x j) = -Real.log (1 + a)`. -/
theorem neg_sum_log_one_add_eq_of_single {k : ℕ} {a : ℝ} (ha : 0 ≤ a) {x : Fin k → ℝ}
    (i : Fin k) (hi : x i = a) (hother : ∀ j, j ≠ i → x j = 0) :
    x ∈ simplexDomain k a ∧ -∑ j, Real.log (1 + x j) = -Real.log (1 + a) := by
  refine ⟨mem_simplexDomain_iff.mpr ⟨fun j ↦ ?_, ?_⟩, ?_⟩
  · by_cases hj : j = i
    · subst hj; rwa [hi]
    · rw [hother j hj]
  · exact (Finset.sum_eq_single i (fun j _ hj ↦ hother j hj)
      (fun h ↦ absurd (Finset.mem_univ i) h)).trans hi
  · congr 1
    refine (Finset.sum_eq_single i (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i) h)).trans
      (by rw [hi])
    simp [hother j hj]

/-- Exact supremum value `-Real.log (1 + a)` of `-∑ j, Real.log (1 + x j)` over
`simplexDomain k a` when `0 < k` and `0 ≤ a`. -/
theorem sSup_neg_sum_log_one_add_eq {k : ℕ} {a : ℝ} (hk : 0 < k) (ha : 0 ≤ a) :
    sSup ((fun x : Fin k → ℝ ↦ -∑ j, Real.log (1 + x j)) '' simplexDomain k a) =
      -Real.log (1 + a) := by
  refine le_antisymm (sSup_neg_sum_log_one_add_le hk ha) ?_
  let i₀ : Fin k := ⟨0, hk⟩
  let x : Fin k → ℝ := fun j ↦ if j = i₀ then a else 0
  obtain ⟨hx, heq⟩ := neg_sum_log_one_add_eq_of_single ha (x := x) i₀
    (by simp [x]) (fun _ hj ↦ by simp [x, hj])
  exact heq ▸ le_csSup (bddAbove_neg_sum_log_one_add k a) ⟨x, hx, rfl⟩

/-- Additive Bernoulli–Weierstrass inequality: if `0 ≤ x j` for all `j ∈ S`, then
`1 + ∑ j ∈ S, x j ≤ ∏ j ∈ S, (1 + x j)`. -/
theorem one_add_sum_le_prod_one_add {ι : Type*} {S : Finset ι} {x : ι → ℝ}
    (hx : ∀ j ∈ S, 0 ≤ x j) :
    1 + ∑ j ∈ S, x j ≤ ∏ j ∈ S, (1 + x j) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert i u hiu ih =>
    have hu : ∀ j ∈ u, 0 ≤ x j := fun j hj ↦ hx j (Finset.mem_insert_of_mem hj)
    have hxi : 0 ≤ x i := hx i (Finset.mem_insert_self i u)
    have hsum_u : 0 ≤ ∑ j ∈ u, x j := Finset.sum_nonneg hu
    rw [Finset.sum_insert hiu, Finset.prod_insert hiu]
    have h1 : 1 + (x i + ∑ j ∈ u, x j) ≤ (1 + x i) * (1 + ∑ j ∈ u, x j) := by
      have hexp : (1 + x i) * (1 + ∑ j ∈ u, x j) =
          (1 + (x i + ∑ j ∈ u, x j)) + x i * ∑ j ∈ u, x j := by ring
      linarith [mul_nonneg hxi hsum_u]
    exact h1.trans (mul_le_mul_of_nonneg_left (ih hu) (by linarith))

/-- Equality characterization in `one_add_sum_le_prod_one_add`: for nonnegative `x` on `S`,
`1 + ∑ j ∈ S, x j = ∏ j ∈ S, (1 + x j)` if and only if `{j ∈ S | x j ≠ 0}` is a subsingleton. -/
theorem one_add_sum_eq_prod_one_add_iff {ι : Type*} {S : Finset ι} {x : ι → ℝ}
    (hx : ∀ j ∈ S, 0 ≤ x j) :
    1 + ∑ j ∈ S, x j = ∏ j ∈ S, (1 + x j) ↔ Set.Subsingleton {j ∈ S | x j ≠ 0} := by
  classical
  constructor
  · intro heq i hi j hj
    by_contra hij
    have hi_pos : 0 < x i := (hx i hi.1).lt_of_ne' hi.2
    have hj_pos : 0 < x j := (hx j hj.1).lt_of_ne' hj.2
    let u := (S.erase i).erase j
    have hj' : j ∈ S.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, hj.1⟩
    have hprod : ∏ k ∈ S, (1 + x k) = (1 + x i) * (1 + x j) * ∏ k ∈ u, (1 + x k) := by
      rw [← Finset.mul_prod_erase S (fun k ↦ 1 + x k) hi.1,
        ← Finset.mul_prod_erase (S.erase i) (fun k ↦ 1 + x k) hj', mul_assoc]
    have hsum : ∑ k ∈ S, x k = x i + x j + ∑ k ∈ u, x k := by
      rw [← Finset.add_sum_erase S x hi.1, ← Finset.add_sum_erase (S.erase i) x hj', add_assoc]
    have hu_nn : ∀ k ∈ u, 0 ≤ x k := fun k hk ↦
      hx k (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))
    have hle_u := one_add_sum_le_prod_one_add hu_nn
    have hmul_pos : 0 ≤ (1 + x i) * (1 + x j) := mul_nonneg (by linarith) (by linarith)
    have hprod_ge := mul_le_mul_of_nonneg_left hle_u hmul_pos
    have hexp : (1 + x i) * (1 + x j) * (1 + ∑ k ∈ u, x k) =
        (1 + (x i + x j + ∑ k ∈ u, x k)) +
          (x i * x j * (1 + ∑ k ∈ u, x k) + (x i + x j) * ∑ k ∈ u, x k) := by ring
    have hsum_u_nn : 0 ≤ ∑ k ∈ u, x k := Finset.sum_nonneg hu_nn
    have hrem_pos : 0 < x i * x j * (1 + ∑ k ∈ u, x k) + (x i + x j) * ∑ k ∈ u, x k :=
      add_pos_of_pos_of_nonneg (mul_pos (mul_pos hi_pos hj_pos) (by linarith))
        (mul_nonneg (by linarith) hsum_u_nn)
    rw [← hprod] at hprod_ge
    rw [hsum] at heq
    linarith
  · intro hsub
    by_cases hall : ∀ j ∈ S, x j = 0
    · rw [Finset.sum_eq_zero hall, add_zero,
        Finset.prod_eq_one fun j hj ↦ by rw [hall j hj, add_zero]]
    · push Not at hall
      obtain ⟨i, hiS, hxi⟩ := hall
      have hother : ∀ j ∈ S, j ≠ i → x j = 0 := fun j hj hne ↦ by
        by_contra hxj
        exact hne (hsub ⟨hj, hxj⟩ ⟨hiS, hxi⟩)
      rw [Finset.sum_eq_single_of_mem i hiS hother,
        Finset.prod_eq_single_of_mem i hiS (fun j hj hne ↦ by rw [hother j hj hne, add_zero])]

end SimplexLogBound

/-! ### Upper bound and equality characterization in Bruss's odds theorem -/

section UpperBound

private lemma integral_brussIndicator_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {I : Fin n → Ω → ℝ} (hI_meas : ∀ j, Measurable (I j))
    (hI_ind : IsBrussIndicator I) (j : Fin n) : 0 ≤ ∫ ω, I j ω ∂P := by
  rw [integral_brussIndicator_eq_measureReal hI_meas hI_ind j]
  exact measureReal_nonneg

/-- For `0 < n`, the zero-based threshold coordinate `brussThreshold r - 1` is strictly less
than `n`. -/
theorem brussThreshold_sub_one_lt {n : ℕ} {r : Fin n → ℝ} (hn : 0 < n) :
    brussThreshold r - 1 < n :=
  lt_of_lt_of_le (Nat.sub_lt (one_le_brussThreshold r) Nat.zero_lt_one) (brussThreshold_le r hn)

/-- **Deterministic upper bound in Bruss's odds theorem**: for `0 < n` and `0 ≤ p j < 1`,
letting `r := brussOdds p`, `s := brussThreshold r`, and `Rs := oddsTailSum r s`, the value
`brussValue p s` satisfies `brussValue p s ≤ Rs / (1 + Rs)`. -/
theorem brussValue_le_div_one_add {n : ℕ} {p : Fin n → ℝ} (hn : 0 < n)
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j < 1) :
    brussValue p (brussThreshold (brussOdds p)) ≤
      oddsTailSum (brussOdds p) (brussThreshold (brussOdds p)) /
        (1 + oddsTailSum (brussOdds p) (brussThreshold (brussOdds p))) := by
  let r := brussOdds p
  let s := brussThreshold r
  let Rs := oddsTailSum r s
  have hr : ∀ j, 0 ≤ r j := fun j ↦ brussOdds_nonneg (hp0 j) (hp1 j).le
  have hRs : 0 ≤ Rs := oddsTailSum_nonneg hr s
  let x : Fin n → ℝ := fun j ↦ if s ≤ j.1 + 1 then r j else 0
  have hx : x ∈ simplexDomain n Rs := mem_simplexDomain_iff.mpr
    ⟨fun j ↦ by dsimp [x]; split_ifs <;> [exact hr j; exact le_rfl],
      (oddsTailSum_def r s).symm⟩
  have hlog_eq : (∑ j : Fin n, if s ≤ j.1 + 1 then Real.log (1 + r j) else 0) =
      ∑ j : Fin n, Real.log (1 + x j) :=
    Finset.sum_congr rfl fun j _ ↦ by
      dsimp [x]
      split_ifs <;> simp
  have hsup : -∑ j : Fin n, Real.log (1 + x j) ≤ -Real.log (1 + Rs) :=
    (le_csSup (bddAbove_neg_sum_log_one_add n Rs) ⟨x, hx, rfl⟩).trans
      (sSup_neg_sum_log_one_add_le hn hRs)
  change brussValue p s ≤ Rs / (1 + Rs)
  rw [brussValue_eq_exp_neg_sum_log hp1 s, hlog_eq]
  have hexp := Real.exp_le_exp.mpr hsup
  rw [Real.exp_neg (Real.log (1 + Rs)), Real.exp_log (by linarith)] at hexp
  calc
    Real.exp (-∑ j : Fin n, Real.log (1 + x j)) * Rs ≤ (1 + Rs)⁻¹ * Rs :=
      mul_le_mul_of_nonneg_right hexp hRs
    _ = Rs / (1 + Rs) := by rw [inv_mul_eq_div]

/-- **Probability-space upper bound in Bruss's odds theorem**: for independent `{0, 1}`-valued
indicators `I : Fin n → Ω → ℝ` (`0 < n`) with `p j = ∫ ω, I j ω ∂P < 1`, both the optimal
threshold stopping rule `brussStoppingTime I s` and every `IsBrussAdmissible` rule `t` have
winning probability at most `Rs / (1 + Rs)`. -/
theorem measureReal_brussWinEvent_le_div_one_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {I : Fin n → Ω → ℝ}
    (hn : 0 < n) (hI_meas : ∀ j, Measurable (I j)) (hI_ind : IsBrussIndicator I)
    (hI_indep : iIndepFun I P) (hp_lt : ∀ j, ∫ ω, I j ω ∂P < 1) :
    let p : Fin n → ℝ := fun j ↦ ∫ ω, I j ω ∂P
    let r := brussOdds p
    let s := brussThreshold r
    let Rs := oddsTailSum r s
    P.real (brussWinEvent I (brussStoppingTime I s)) ≤ Rs / (1 + Rs) ∧
      ∀ t : Ω → WithTop ℕ, IsBrussAdmissible I hI_meas t →
        P.real (brussWinEvent I t) ≤ Rs / (1 + Rs) := by
  intro p r s Rs
  have hp0 : ∀ j, 0 ≤ p j := integral_brussIndicator_nonneg hI_meas hI_ind
  have hval := brussValue_le_div_one_add hn hp0 hp_lt
  have hopt := measureReal_brussWinEvent_brussStoppingTime_brussThreshold
    hn hI_meas hI_ind hI_indep hp_lt
  refine ⟨?_, fun t ht ↦ ?_⟩
  · simpa only [p, r, s, hopt] using hval
  · exact (measureReal_brussWinEvent_le_brussValue hn hI_meas hI_ind hI_indep hp_lt ht).trans hval

/-- Any `IsBrussAdmissible` stopping rule has win probability at most `Rs / (1 + Rs)`. -/
theorem IsBrussAdmissible.measureReal_brussWinEvent_le_div_one_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {I : Fin n → Ω → ℝ}
    (hn : 0 < n) (hI_meas : ∀ j, Measurable (I j)) (hI_ind : IsBrussIndicator I)
    (hI_indep : iIndepFun I P) (hp_lt : ∀ j, ∫ ω, I j ω ∂P < 1)
    {t : Ω → WithTop ℕ} (ht : IsBrussAdmissible I hI_meas t) :
    P.real (brussWinEvent I t) ≤
      oddsTailSum (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))
          (brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))) /
        (1 + oddsTailSum (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))
          (brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P)))) :=
  (_root_.Papers.arxiv_2511_21370.measureReal_brussWinEvent_le_div_one_add
    hn hI_meas hI_ind hI_indep hp_lt).2 t ht

/-- **Sharp characterization of equality in the upper bound**: for `0 ≤ p j < 1`,
`brussValue p s = Rs / (1 + Rs)` holds if and only if at most one coordinate `j` with `s ≤ j.1 + 1`
has `p j ≠ 0`. -/
theorem brussValue_eq_div_one_add_iff {n : ℕ} {p : Fin n → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j < 1) :
    brussValue p (brussThreshold (brussOdds p)) =
        oddsTailSum (brussOdds p) (brussThreshold (brussOdds p)) /
          (1 + oddsTailSum (brussOdds p) (brussThreshold (brussOdds p))) ↔
      Set.Subsingleton {j : Fin n | brussThreshold (brussOdds p) ≤ j.1 + 1 ∧ p j ≠ 0} := by
  let r := brussOdds p
  let s := brussThreshold r
  let Rs := oddsTailSum r s
  have hr : ∀ j, 0 ≤ r j := fun j ↦ brussOdds_nonneg (hp0 j) (hp1 j).le
  have hRs : 0 ≤ Rs := oddsTailSum_nonneg hr s
  have hp_ne1 : ∀ j, p j ≠ 1 := fun j ↦ (hp1 j).ne
  have hr_ne0_iff : ∀ j, r j ≠ 0 ↔ p j ≠ 0 := fun j ↦ by
    have hq_pos : 0 < 1 - p j := sub_pos.mpr (hp1 j)
    rw [show r j = brussOdds p j from rfl, brussOdds_apply, ne_eq, div_eq_zero_iff]
    simp [hq_pos.ne']
  let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ s ≤ j.1 + 1)
  have hsum_eq : ∑ j ∈ S, r j = Rs := by
    rw [show Rs = oddsTailSum r s from rfl, oddsTailSum_def, Finset.sum_filter]
  have hprod_eq : ∏ j ∈ S, (1 + r j) =
      ∏ j : Fin n, if s ≤ j.1 + 1 then 1 + r j else 1 := by
    rw [Finset.prod_filter]
  have hprod_pos : 0 < ∏ j ∈ S, (1 + r j) :=
    Finset.prod_pos fun j _ ↦ by linarith [hr j]
  have h1Rs_pos : 0 < 1 + Rs := by linarith
  have hset_eq : ({j : Fin n | j ∈ S ∧ r j ≠ 0} : Set (Fin n)) =
      {j : Fin n | s ≤ j.1 + 1 ∧ p j ≠ 0} := by
    ext j
    simp only [Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and, S]
    exact and_congr_right fun _ ↦ hr_ne0_iff j
  change brussValue p s = Rs / (1 + Rs) ↔ Set.Subsingleton {j : Fin n | s ≤ j.1 + 1 ∧ p j ≠ 0}
  rw [brussValue_eq_div_prod_one_add hp_ne1 s, ← hprod_eq]
  change Rs / ∏ j ∈ S, (1 + r j) = Rs / (1 + Rs) ↔
    Set.Subsingleton {j : Fin n | s ≤ j.1 + 1 ∧ p j ≠ 0}
  rcases hRs.eq_or_lt with hRs0 | hRs_pos
  · rw [← hRs0, zero_div, zero_div]
    refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    have hr0 : ∀ j ∈ S, r j = 0 := fun j hj ↦ by
      have hsum0 : ∑ k ∈ S, r k = 0 := hsum_eq.trans hRs0.symm
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hr k)).mp hsum0 j hj
    have hemp : {j : Fin n | s ≤ j.1 + 1 ∧ p j ≠ 0} = ∅ := by
      rw [← hset_eq]
      exact Set.eq_empty_iff_forall_notMem.mpr fun j ⟨hjS, hne⟩ ↦ hne (hr0 j hjS)
    rw [hemp]
    exact Set.subsingleton_empty
  · have hdiv_eq : Rs / ∏ j ∈ S, (1 + r j) = Rs / (1 + Rs) ↔
        1 + Rs = ∏ j ∈ S, (1 + r j) := by
      rw [div_eq_div_iff hprod_pos.ne' h1Rs_pos.ne', mul_eq_mul_left_iff]
      simp [hRs_pos.ne']
    rw [hdiv_eq, ← hsum_eq, one_add_sum_eq_prod_one_add_iff (fun j _ ↦ hr j)]
    change Set.Subsingleton ({j : Fin n | j ∈ S ∧ r j ≠ 0} : Set (Fin n)) ↔ _
    rw [hset_eq]

/-- Equivalent existential form of `brussValue_eq_div_one_add_iff`: equality holds if and only
if `Rs = 0` or a single coordinate `i` with `s ≤ i.1 + 1` has `p i = Rs / (1 + Rs)` and all other
coordinates `j` with `s ≤ j.1 + 1` vanish. -/
theorem brussValue_eq_div_one_add_iff_exists {n : ℕ} {p : Fin n → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j < 1) :
    brussValue p (brussThreshold (brussOdds p)) =
        oddsTailSum (brussOdds p) (brussThreshold (brussOdds p)) /
          (1 + oddsTailSum (brussOdds p) (brussThreshold (brussOdds p))) ↔
      oddsTailSum (brussOdds p) (brussThreshold (brussOdds p)) = 0 ∨
        ∃ i : Fin n, brussThreshold (brussOdds p) ≤ i.1 + 1 ∧
          p i = oddsTailSum (brussOdds p) (brussThreshold (brussOdds p)) /
            (1 + oddsTailSum (brussOdds p) (brussThreshold (brussOdds p))) ∧
          ∀ j : Fin n, brussThreshold (brussOdds p) ≤ j.1 + 1 → j ≠ i → p j = 0 := by
  let r := brussOdds p
  let s := brussThreshold r
  let Rs := oddsTailSum r s
  change brussValue p s = Rs / (1 + Rs) ↔
    Rs = 0 ∨ ∃ i : Fin n, s ≤ i.1 + 1 ∧ p i = Rs / (1 + Rs) ∧
      ∀ j : Fin n, s ≤ j.1 + 1 → j ≠ i → p j = 0
  rw [brussValue_eq_div_one_add_iff hp0 hp1]
  have hr : ∀ j, 0 ≤ r j := fun j ↦ brussOdds_nonneg (hp0 j) (hp1 j).le
  constructor
  · intro hsub
    by_cases hRs0 : Rs = 0
    · exact Or.inl hRs0
    · right
      have hne : ∃ i : Fin n, s ≤ i.1 + 1 ∧ r i ≠ 0 := by
        by_contra! hall
        apply hRs0
        rw [show Rs = oddsTailSum r s from rfl, oddsTailSum_def]
        exact Finset.sum_eq_zero fun j _ ↦ by
          split_ifs with h
          · exact hall j h
          · rfl
      obtain ⟨i, hsi, hri⟩ := hne
      have hpi_ne : p i ≠ 0 := by
        intro hpi0
        apply hri
        rw [show r i = brussOdds p i from rfl, brussOdds_apply, hpi0, zero_div]
      have hother : ∀ j : Fin n, s ≤ j.1 + 1 → j ≠ i → p j = 0 := fun j hsj hij ↦ by
        by_contra hne_pj
        exact hij (hsub ⟨hsj, hne_pj⟩ ⟨hsi, hpi_ne⟩)
      have hri_eq : r i = Rs := by
        rw [show Rs = oddsTailSum r s from rfl, oddsTailSum_def,
          Finset.sum_eq_single i]
        · simp [hsi]
        · intro j _ hj
          split_ifs with hsj
          · rw [show r j = brussOdds p j from rfl, brussOdds_apply, hother j hsj hj, zero_div]
          · rfl
        · intro h
          exact absurd (Finset.mem_univ i) h
      refine ⟨i, hsi, ?_, hother⟩
      rw [prob_eq_brussOdds_div_one_add (hp1 i).ne]
      exact congrArg (fun u ↦ u / (1 + u)) hri_eq
  · rintro (hRs0 | ⟨i, _, _, hother⟩)
    · have hsum0 : ∑ j : Fin n, (if s ≤ j.1 + 1 then r j else 0) = 0 := by
        rw [← oddsTailSum_def]; exact hRs0
      have hr0 : ∀ j : Fin n, s ≤ j.1 + 1 → r j = 0 := fun j hsj ↦ by
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ by
          split_ifs <;> [exact hr k; exact le_rfl])).mp hsum0 j (Finset.mem_univ j)
        simpa [hsj] using this
      intro j hj k _
      exfalso
      apply hj.2
      have h0 := hr0 j hj.1
      rw [show r j = brussOdds p j from rfl, brussOdds_apply, div_eq_zero_iff] at h0
      exact h0.resolve_right (sub_pos.mpr (hp1 j)).ne'
    · intro j hj k hk
      have hji : j = i := by
        by_contra hne
        exact hj.2 (hother j hj.1 hne)
      have hki : k = i := by
        by_contra hne
        exact hk.2 (hother k hk.1 hne)
      exact hji.trans hki.symm

/-- **Sharp characterization of equality when `1 ≤ R_s`**: under `0 < n`, `0 ≤ p j < 1`, and
`1 ≤ R_s`, `brussValue p s = R_s / (1 + R_s)` holds if and only if `p s = R_s / (1 + R_s)` and
`p j = 0` for all `j > s` (coordinates `j < s` are unconstrained). -/
theorem brussValue_eq_div_one_add_iff_of_one_le {n : ℕ} {p : Fin n → ℝ} (hn : 0 < n)
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j < 1)
    (hRs : 1 ≤ oddsTailSum (brussOdds p) (brussThreshold (brussOdds p))) :
    brussValue p (brussThreshold (brussOdds p)) =
        oddsTailSum (brussOdds p) (brussThreshold (brussOdds p)) /
          (1 + oddsTailSum (brussOdds p) (brussThreshold (brussOdds p))) ↔
      p ⟨brussThreshold (brussOdds p) - 1, brussThreshold_sub_one_lt hn⟩ =
          oddsTailSum (brussOdds p) (brussThreshold (brussOdds p)) /
            (1 + oddsTailSum (brussOdds p) (brussThreshold (brussOdds p))) ∧
        ∀ j : Fin n, brussThreshold (brussOdds p) < j.1 + 1 → p j = 0 := by
  let r := brussOdds p
  let s := brussThreshold r
  let Rs := oddsTailSum r s
  let i₀ : Fin n := ⟨s - 1, brussThreshold_sub_one_lt hn⟩
  have hs1 : 1 ≤ s := one_le_brussThreshold r
  have hi₀_val : i₀.1 + 1 = s := by dsimp [i₀]; omega
  change brussValue p s = Rs / (1 + Rs) ↔ p i₀ = Rs / (1 + Rs) ∧ ∀ j : Fin n, s < j.1 + 1 → p j = 0
  rw [brussValue_eq_div_one_add_iff_exists hp0 hp1]
  constructor
  · rintro (hRs0 | ⟨i, hsi, hpi, hother⟩)
    · change 1 ≤ Rs at hRs; linarith
    · have hi_eq : i = i₀ := by
        by_contra hne
        have hlt : s < i.1 + 1 := by
          by_contra hle
          have hsi' : s ≤ i.1 + 1 := hsi
          have heq : i.1 + 1 = s := by omega
          exact hne (Fin.ext (by dsimp [i₀]; omega))
        have hr_tail : oddsTailSum r (s + 1) = Rs := by
          rw [show Rs = oddsTailSum r s from rfl, oddsTailSum_def, oddsTailSum_def]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hji : j = i
          · rw [hji]; simp [show s + 1 ≤ i.1 + 1 by omega, show s ≤ i.1 + 1 by omega]
          · by_cases hsj : s ≤ j.1 + 1
            · have hpj0 : p j = 0 := hother j hsj hji
              have hrj0 : r j = 0 := by
                rw [show r j = brussOdds p j from rfl, brussOdds_apply, hpj0, zero_div]
              split_ifs <;> simp [hrj0]
            · have hnsj : ¬ s + 1 ≤ j.1 + 1 := by omega
              simp [hsj, hnsj]
        have hlt1 := oddsTailSum_succ_brussThreshold_lt_one r
        change oddsTailSum r (s + 1) < 1 at hlt1
        change 1 ≤ Rs at hRs
        linarith
      subst hi_eq
      refine ⟨hpi, fun j hgt ↦ hother j (by omega) ?_⟩
      intro hjeq
      rw [hjeq, hi₀_val] at hgt
      exact lt_irrefl _ hgt
  · rintro ⟨hps, hgt0⟩
    refine Or.inr ⟨i₀, hi₀_val.ge, hps, fun j hsj hne ↦ hgt0 j ?_⟩
    change s ≤ j.1 + 1 at hsj
    by_contra hle
    exact hne (Fin.ext (by dsimp [i₀]; omega))

/-- Specialization of `brussValue_eq_div_one_add_iff_of_one_le` whenever `2 ≤ brussThreshold r`. -/
theorem brussValue_eq_div_one_add_iff_of_two_le {n : ℕ} {p : Fin n → ℝ} (hn : 0 < n)
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j < 1)
    (hs : 2 ≤ brussThreshold (brussOdds p)) :
    brussValue p (brussThreshold (brussOdds p)) =
        oddsTailSum (brussOdds p) (brussThreshold (brussOdds p)) /
          (1 + oddsTailSum (brussOdds p) (brussThreshold (brussOdds p))) ↔
      p ⟨brussThreshold (brussOdds p) - 1, brussThreshold_sub_one_lt hn⟩ =
          oddsTailSum (brussOdds p) (brussThreshold (brussOdds p)) /
            (1 + oddsTailSum (brussOdds p) (brussThreshold (brussOdds p))) ∧
        ∀ j : Fin n, brussThreshold (brussOdds p) < j.1 + 1 → p j = 0 :=
  brussValue_eq_div_one_add_iff_of_one_le hn hp0 hp1
    (one_le_oddsTailSum_of_two_le_brussThreshold hs)

/-- Sufficiency of the single-coordinate probability condition for equality in the upper bound:
if `p s = R_s / (1 + R_s)` and `p j = 0` for all `j ≠ s`, then
`brussValue p s = R_s / (1 + R_s)`. -/
theorem brussValue_eq_div_one_add_of_eq {n : ℕ} {p : Fin n → ℝ} (hn : 0 < n)
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j < 1)
    (hps : p ⟨brussThreshold (brussOdds p) - 1, brussThreshold_sub_one_lt hn⟩ =
      oddsTailSum (brussOdds p) (brussThreshold (brussOdds p)) /
        (1 + oddsTailSum (brussOdds p) (brussThreshold (brussOdds p))))
    (hp_zero : ∀ j : Fin n, j.1 + 1 ≠ brussThreshold (brussOdds p) → p j = 0) :
    brussValue p (brussThreshold (brussOdds p)) =
      oddsTailSum (brussOdds p) (brussThreshold (brussOdds p)) /
        (1 + oddsTailSum (brussOdds p) (brussThreshold (brussOdds p))) := by
  let r := brussOdds p
  let s := brussThreshold r
  rw [brussValue_eq_div_one_add_iff_exists hp0 hp1]
  have hs1 : 1 ≤ s := one_le_brussThreshold r
  let i₀ : Fin n := ⟨s - 1, brussThreshold_sub_one_lt hn⟩
  have hi₀ : i₀.1 + 1 = s := by dsimp [i₀]; omega
  refine Or.inr ⟨i₀, by change s ≤ i₀.1 + 1; omega, hps, fun j _ hne ↦ hp_zero j ?_⟩
  intro hjeq
  exact hne (Fin.ext (by dsimp [i₀]; change j.1 + 1 = s at hjeq; omega))

/-- Probability-space subsingleton characterization of equality in the upper bound. -/
theorem measureReal_brussWinEvent_eq_div_one_add_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {I : Fin n → Ω → ℝ}
    (hn : 0 < n) (hI_meas : ∀ j, Measurable (I j)) (hI_ind : IsBrussIndicator I)
    (hI_indep : iIndepFun I P) (hp_lt : ∀ j, ∫ ω, I j ω ∂P < 1) :
    P.real (brussWinEvent I
        (brussStoppingTime I (brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))))) =
        oddsTailSum (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))
            (brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))) /
          (1 + oddsTailSum (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))
            (brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P)))) ↔
      Set.Subsingleton {j : Fin n |
        brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P)) ≤ j.1 + 1 ∧
          ∫ ω, I j ω ∂P ≠ 0} := by
  rw [measureReal_brussWinEvent_brussStoppingTime_brussThreshold hn hI_meas hI_ind hI_indep hp_lt]
  exact brussValue_eq_div_one_add_iff (integral_brussIndicator_nonneg hI_meas hI_ind) hp_lt

/-- Probability-space existential characterization of equality in the upper bound. -/
theorem measureReal_brussWinEvent_eq_div_one_add_iff_exists {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {I : Fin n → Ω → ℝ}
    (hn : 0 < n) (hI_meas : ∀ j, Measurable (I j)) (hI_ind : IsBrussIndicator I)
    (hI_indep : iIndepFun I P) (hp_lt : ∀ j, ∫ ω, I j ω ∂P < 1) :
    P.real (brussWinEvent I
        (brussStoppingTime I (brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))))) =
        oddsTailSum (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))
            (brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))) /
          (1 + oddsTailSum (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))
            (brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P)))) ↔
      oddsTailSum (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))
          (brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))) = 0 ∨
        ∃ i : Fin n, brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P)) ≤ i.1 + 1 ∧
          (∫ ω, I i ω ∂P) =
            oddsTailSum (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))
                (brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))) /
              (1 + oddsTailSum (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))
                (brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P)))) ∧
          ∀ j : Fin n, brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P)) ≤ j.1 + 1 →
            j ≠ i → ∫ ω, I j ω ∂P = 0 := by
  rw [measureReal_brussWinEvent_brussStoppingTime_brussThreshold hn hI_meas hI_ind hI_indep hp_lt]
  exact brussValue_eq_div_one_add_iff_exists (integral_brussIndicator_nonneg hI_meas hI_ind) hp_lt

/-- Probability-space characterization of equality in the upper bound when `1 ≤ R_s`. -/
theorem measureReal_brussWinEvent_eq_div_one_add_iff_of_one_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {I : Fin n → Ω → ℝ}
    (hn : 0 < n) (hI_meas : ∀ j, Measurable (I j)) (hI_ind : IsBrussIndicator I)
    (hI_indep : iIndepFun I P) (hp_lt : ∀ j, ∫ ω, I j ω ∂P < 1)
    (hRs : 1 ≤ oddsTailSum (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))
      (brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P)))) :
    P.real (brussWinEvent I
        (brussStoppingTime I (brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))))) =
        oddsTailSum (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))
            (brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))) /
          (1 + oddsTailSum (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))
            (brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P)))) ↔
      (∫ ω, I ⟨brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P)) - 1,
          brussThreshold_sub_one_lt hn⟩ ω ∂P) =
          oddsTailSum (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))
              (brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))) /
            (1 + oddsTailSum (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))
              (brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P)))) ∧
        ∀ j : Fin n, brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P)) < j.1 + 1 →
          ∫ ω, I j ω ∂P = 0 := by
  rw [measureReal_brussWinEvent_brussStoppingTime_brussThreshold hn hI_meas hI_ind hI_indep hp_lt]
  exact brussValue_eq_div_one_add_iff_of_one_le hn
    (integral_brussIndicator_nonneg hI_meas hI_ind) hp_lt hRs

/-- **Bernoulli product realization of equality**: for every `1 ≤ s ≤ n` and `a ≥ 0` with
`s = 1 ∨ 1 ≤ a`, setting `p_s = a / (1 + a)` and `p_j = 0` for `j ≠ s` on `brussBernoulliMeasure`
realizes threshold `s`, tail odds sum `R_s = a`, and winning probability `a / (1 + a)`. -/
theorem exists_bruss_upperBound_equality_realization {n s : ℕ} {a : ℝ}
    (hs1 : 1 ≤ s) (hsn : s ≤ n) (ha : 0 ≤ a) (hsa : s = 1 ∨ 1 ≤ a) :
    ∃ (P : Measure (Fin n → Bool)) (p : Fin n → ℝ),
      IsProbabilityMeasure P ∧
      iIndepFun (brussBernoulliInd (n := n)) P ∧
      (∀ j, 0 ≤ p j ∧ p j < 1) ∧
      (∀ j, ∫ ω, brussBernoulliInd j ω ∂P = p j) ∧
      p ⟨s - 1, by omega⟩ = a / (1 + a) ∧
      (∀ j : Fin n, j.1 + 1 ≠ s → p j = 0) ∧
      brussThreshold (brussOdds p) = s ∧
      oddsTailSum (brussOdds p) s = a ∧
      P.real (brussWinEvent brussBernoulliInd (brussStoppingTime brussBernoulliInd s)) =
        a / (1 + a) := by
  let p : Fin n → ℝ := fun j ↦ if j.1 + 1 = s then a / (1 + a) else 0
  have ha1_pos : 0 < 1 + a := by linarith
  have hdiv_lt : a / (1 + a) < 1 := (div_lt_one ha1_pos).mpr (by linarith)
  have hdiv_nn : 0 ≤ a / (1 + a) := div_nonneg ha ha1_pos.le
  have hp_lt : ∀ j, p j < 1 := fun j ↦ by dsimp [p]; split_ifs <;> linarith
  have hp_nn : ∀ j, 0 ≤ p j := fun j ↦ by dsimp [p]; split_ifs <;> linarith
  have hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1 := fun j ↦ ⟨hp_nn j, (hp_lt j).le⟩
  let P := brussBernoulliMeasure p hp
  have hr_eq : ∀ j : Fin n, brussOdds p j = if j.1 + 1 = s then a else 0 := fun j ↦ by
    rw [brussOdds_apply]
    dsimp [p]
    split_ifs with h
    · have hsub : 1 - a / (1 + a) = (1 + a)⁻¹ := by field_simp [ha1_pos.ne']; ring
      rw [hsub, div_inv_eq_mul, div_mul_cancel₀ _ ha1_pos.ne']
    · simp
  have htail_le : ∀ l ≤ s, oddsTailSum (brussOdds p) l = a := fun l hl ↦ by
    rw [oddsTailSum_def]
    let i₀ : Fin n := ⟨s - 1, by omega⟩
    have hi₀ : i₀.1 + 1 = s := by dsimp [i₀]; omega
    refine (Finset.sum_eq_single i₀ (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i₀) h)).trans
      ?_
    · have hne : j.1 + 1 ≠ s := fun h ↦ hj (Fin.ext (by dsimp [i₀]; omega))
      rw [hr_eq j]
      simp only [hne, ↓reduceIte, ite_self]
    · rw [hr_eq i₀]
      simp only [hi₀, hl, ↓reduceIte]
  have htail_gt : ∀ l, s < l → oddsTailSum (brussOdds p) l = 0 := fun l hl ↦ by
    rw [oddsTailSum_def]
    exact Finset.sum_eq_zero fun j _ ↦ by
      by_cases hj : j.1 + 1 = s
      · simp only [show ¬ l ≤ j.1 + 1 by omega, ↓reduceIte]
      · rw [hr_eq j]
        simp only [hj, ↓reduceIte, ite_self]
  have hr_nn : ∀ j, 0 ≤ brussOdds p j := fun j ↦ brussOdds_nonneg (hp_nn j) (hp_lt j).le
  have hthr : brussThreshold (brussOdds p) = s := by
    rw [brussThreshold_eq_iff hr_nn hs1 hsn]
    rcases hsa with rfl | h1a
    · rcases lt_or_ge a 1 with ha_lt | ha_ge
      · exact Or.inl ⟨rfl, by simpa [htail_le 1 le_rfl] using ha_lt⟩
      · exact Or.inr ⟨by simpa [htail_le 1 le_rfl] using ha_ge,
          by rw [htail_gt 2 (by omega)]; exact zero_lt_one⟩
    · exact Or.inr ⟨by simpa [htail_le s le_rfl] using h1a,
        by rw [htail_gt (s + 1) (by omega)]; exact zero_lt_one⟩
  have hI_lt : ∀ j, ∫ ω, brussBernoulliInd j ω ∂P < 1 := fun j ↦ by
    rw [integral_brussBernoulliInd_eq p hp j]
    exact hp_lt j
  have hval : brussValue p s = a / (1 + a) := by
    have hps : p ⟨s - 1, by omega⟩ = a / (1 + a) := by
      dsimp [p]; simp [show s - 1 + 1 = s by omega]
    have hpz : ∀ j : Fin n, j.1 + 1 ≠ s → p j = 0 := fun j hj ↦ by dsimp [p]; simp [hj]
    have hRs : oddsTailSum (brussOdds p) s = a := htail_le s le_rfl
    have heq := brussValue_eq_div_one_add_of_eq (by omega : 0 < n) hp_nn hp_lt
      (by simpa only [hthr, hRs] using hps) (by simpa only [hthr] using hpz)
    simpa only [hthr, hRs] using heq
  have hwin : P.real (brussWinEvent brussBernoulliInd (brussStoppingTime brussBernoulliInd s)) =
      a / (1 + a) := by
    rw [measureReal_brussWinEvent_brussStoppingTime measurable_brussBernoulliInd
      isBrussIndicator_brussBernoulliInd (iIndepFun_brussBernoulliInd p hp) hI_lt hsn]
    have hint : (fun j ↦ ∫ ω, brussBernoulliInd j ω ∂P) = p :=
      funext (integral_brussBernoulliInd_eq p hp)
    rw [hint, hval]
  refine ⟨P, p, inferInstance, iIndepFun_brussBernoulliInd p hp, fun j ↦ ⟨hp_nn j, hp_lt j⟩,
    integral_brussBernoulliInd_eq p hp, ?_, ?_, hthr, htail_le s le_rfl, hwin⟩
  · dsimp [p]; simp [show s - 1 + 1 = s by omega]
  · intro j hj; dsimp [p]; simp [hj]

end UpperBound

/-! ### Counterexamples to the unguarded uniqueness claim -/

section Errata

/-- **Counterexample (nonzero probability below threshold)**: on `Fin 2 → Bool` with
`brussBernoulliMeasure` and `p = ![1 / 2, 1 / 2]`, the optimal threshold is `s = 2` with `R_s = 1`
and `P.real (brussWinEvent I τ) = R_s / (1 + R_s) = 1 / 2`, yet coordinate `0 < 1` has
expectation `∫ ω, brussBernoulliInd 0 ω ∂P = 1 / 2 ≠ 0`. -/
theorem erratum_th3_counterexample_below_threshold :
    ∃ (P : Measure (Fin 2 → Bool)) (p : Fin 2 → ℝ),
      IsProbabilityMeasure P ∧
      iIndepFun (brussBernoulliInd (n := 2)) P ∧
      p = ![1 / 2, 1 / 2] ∧
      (∀ j, 0 ≤ p j ∧ p j < 1) ∧
      (∀ j, ∫ ω, brussBernoulliInd j ω ∂P = p j) ∧
      let r := brussOdds p
      let s := brussThreshold r
      let Rs := oddsTailSum r s
      s = 2 ∧
      Rs = 1 ∧
      P.real (brussWinEvent brussBernoulliInd (brussStoppingTime brussBernoulliInd s)) =
        Rs / (1 + Rs) ∧
      P.real (brussWinEvent brussBernoulliInd (brussStoppingTime brussBernoulliInd s)) =
        1 / 2 ∧
      ∫ ω, brussBernoulliInd 0 ω ∂P ≠ 0 := by
  let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hp_lt : ∀ j, p j < 1 := fun j ↦ by fin_cases j <;> norm_num [p]
  have hp_nn : ∀ j, 0 ≤ p j := fun j ↦ by fin_cases j <;> norm_num [p]
  have hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1 := fun j ↦ ⟨hp_nn j, (hp_lt j).le⟩
  let P := brussBernoulliMeasure p hp
  have hr : ∀ j, 0 ≤ brussOdds p j := fun j ↦ brussOdds_nonneg (hp_nn j) (hp_lt j).le
  have htail2 : oddsTailSum (brussOdds p) 2 = 1 := by
    rw [oddsTailSum_def, Fin.sum_univ_two]
    norm_num [brussOdds_apply, p]
  have htail3 : oddsTailSum (brussOdds p) 3 = 0 :=
    oddsTailSum_eq_zero_of_lt _ (by norm_num)
  have hthr : brussThreshold (brussOdds p) = 2 :=
    (brussThreshold_eq_iff hr (by norm_num) (by norm_num)).2
      (Or.inr ⟨by linarith, by linarith⟩)
  have hI_lt : ∀ j, ∫ ω, brussBernoulliInd j ω ∂P < 1 := fun j ↦ by
    rw [integral_brussBernoulliInd_eq p hp j]
    exact hp_lt j
  have hwin_eq : P.real (brussWinEvent brussBernoulliInd
      (brussStoppingTime brussBernoulliInd (brussThreshold (brussOdds p)))) = 1 / 2 := by
    rw [measureReal_brussWinEvent_brussStoppingTime measurable_brussBernoulliInd
        isBrussIndicator_brussBernoulliInd (iIndepFun_brussBernoulliInd p hp) hI_lt
        (brussThreshold_le _ (by norm_num)),
      show (fun j ↦ ∫ ω, brussBernoulliInd j ω ∂P) = p from
        funext (integral_brussBernoulliInd_eq p hp),
      hthr, brussValue_def, tailComplProd_def, oddsTailSum_def,
      Fin.prod_univ_two, Fin.sum_univ_two]
    norm_num [brussOdds_apply, p]
  have hint0 : ∫ ω, brussBernoulliInd 0 ω ∂P ≠ 0 := by
    rw [integral_brussBernoulliInd_eq p hp 0]
    norm_num [p]
  refine ⟨P, p, inferInstance, iIndepFun_brussBernoulliInd p hp, rfl,
    fun j ↦ ⟨hp_nn j, hp_lt j⟩, integral_brussBernoulliInd_eq p hp,
    hthr, ?_, ?_, ?_, hint0⟩
  · simpa only [hthr] using htail2
  · rw [hthr] at hwin_eq ⊢
    rw [htail2, hwin_eq]
    norm_num
  · exact hwin_eq

/-- **Counterexample (threshold `s = 1` with shifted nonzero coordinate)**: on `Fin 2 → Bool` with
`brussBernoulliMeasure` and `p = ![0, 1 / 3]`, the optimal threshold is `s = 1` with `R_s = 1 / 2`
and `P.real (brussWinEvent I τ) = R_s / (1 + R_s) = 1 / 3`, yet `∫ ω, brussBernoulliInd 0 ω ∂P ≠
R_s / (1 + R_s)` and `∫ ω, brussBernoulliInd 1 ω ∂P ≠ 0`. -/
theorem erratum_th3_counterexample_threshold_one :
    ∃ (P : Measure (Fin 2 → Bool)) (p : Fin 2 → ℝ),
      IsProbabilityMeasure P ∧
      iIndepFun (brussBernoulliInd (n := 2)) P ∧
      p = ![0, 1 / 3] ∧
      (∀ j, 0 ≤ p j ∧ p j < 1) ∧
      (∀ j, ∫ ω, brussBernoulliInd j ω ∂P = p j) ∧
      let r := brussOdds p
      let s := brussThreshold r
      let Rs := oddsTailSum r s
      s = 1 ∧
      Rs = 1 / 2 ∧
      P.real (brussWinEvent brussBernoulliInd (brussStoppingTime brussBernoulliInd s)) =
        Rs / (1 + Rs) ∧
      P.real (brussWinEvent brussBernoulliInd (brussStoppingTime brussBernoulliInd s)) =
        1 / 3 ∧
      ∫ ω, brussBernoulliInd 0 ω ∂P ≠ Rs / (1 + Rs) ∧
      ∫ ω, brussBernoulliInd 1 ω ∂P ≠ 0 := by
  let p : Fin 2 → ℝ := ![0, 1 / 3]
  have hp_lt : ∀ j, p j < 1 := fun j ↦ by fin_cases j <;> norm_num [p]
  have hp_nn : ∀ j, 0 ≤ p j := fun j ↦ by fin_cases j <;> norm_num [p]
  have hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1 := fun j ↦ ⟨hp_nn j, (hp_lt j).le⟩
  let P := brussBernoulliMeasure p hp
  have hr : ∀ j, 0 ≤ brussOdds p j := fun j ↦ brussOdds_nonneg (hp_nn j) (hp_lt j).le
  have htail1 : oddsTailSum (brussOdds p) 1 = 1 / 2 := by
    rw [oddsTailSum_one, Fin.sum_univ_two]
    norm_num [brussOdds_apply, p]
  have hthr : brussThreshold (brussOdds p) = 1 :=
    brussThreshold_eq_one_of_lt hr (by linarith)
  have hI_lt : ∀ j, ∫ ω, brussBernoulliInd j ω ∂P < 1 := fun j ↦ by
    rw [integral_brussBernoulliInd_eq p hp j]
    exact hp_lt j
  have hwin_eq : P.real (brussWinEvent brussBernoulliInd
      (brussStoppingTime brussBernoulliInd (brussThreshold (brussOdds p)))) = 1 / 3 := by
    rw [measureReal_brussWinEvent_brussStoppingTime measurable_brussBernoulliInd
        isBrussIndicator_brussBernoulliInd (iIndepFun_brussBernoulliInd p hp) hI_lt
        (brussThreshold_le _ (by norm_num)),
      show (fun j ↦ ∫ ω, brussBernoulliInd j ω ∂P) = p from
        funext (integral_brussBernoulliInd_eq p hp),
      hthr, brussValue_def, tailComplProd_one, oddsTailSum_one,
      Fin.prod_univ_two, Fin.sum_univ_two]
    norm_num [brussOdds_apply, p]
  have hint0 : ∫ ω, brussBernoulliInd 0 ω ∂P ≠ (1 / 2 : ℝ) / (1 + 1 / 2) := by
    rw [integral_brussBernoulliInd_eq p hp 0]
    norm_num [p]
  have hint1 : ∫ ω, brussBernoulliInd 1 ω ∂P ≠ 0 := by
    rw [integral_brussBernoulliInd_eq p hp 1]
    norm_num [p]
  refine ⟨P, p, inferInstance, iIndepFun_brussBernoulliInd p hp, rfl,
    fun j ↦ ⟨hp_nn j, hp_lt j⟩, integral_brussBernoulliInd_eq p hp,
    hthr, ?_, ?_, ?_, ?_, hint1⟩
  · simpa only [hthr] using htail1
  · rw [hthr] at hwin_eq ⊢
    rw [htail1, hwin_eq]
    norm_num
  · exact hwin_eq
  · simpa only [hthr, htail1] using hint0

end Errata

end Papers.arxiv_2511_21370
