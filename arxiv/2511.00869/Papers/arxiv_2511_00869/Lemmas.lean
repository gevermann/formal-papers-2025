module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hue T. Nguyen, Tan D. Tran, Nguyen Long
   Giang, Canh V. Pham, "Fast Stochastic Greedy Algorithm for $k$-Submodular Cover Problem",
   arXiv:2511.00869v1, https://arxiv.org/abs/2511.00869v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00869.Algorithms
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Lemma 1 (Repaired + Counterexamples), Lemma 2, and Deterministic Greedy Bound

This module formalizes the two main lemmas from Section 3.1 of `arXiv:2511.00869v1`, together
with the deterministic greedy benchmark that isolates where the paper's stochastic analysis
diverges:

1. **Lemma 1** (`main.tex:348–366`):
   - `lemma1_prob_miss_le`: sharp repaired statement for $1 \le j \le v \le n$,
     $|\mathrm{supp}(\mathbf{x})| = v$, $|\mathrm{supp}(\mathbf{s}^{j-1})| = j - 1$,
     $\delta \in (0, 1)$, under uniform without-replacement sampling of size
     $\Upsilon_j = \min\{n - j + 1, \lceil \frac{n-j+1}{v-j+1}\ln(n/\delta) \rceil\}$;
   - `lemma1_counterexample_past_v`: counterexample when $j > v$ (occurring in Algorithm 1 for
     every $\delta < e^{-2}$), where $X^j$ may be empty so $\Pr[R^j \cap X^j = \emptyset] = 1$;
   - `lemma1_counterexample_with_replacement_cap`: counterexample to the literal i.i.d.
     with-replacement calculation (`main.tex:358–361`) capped at $n$.
2. **Lemma 2** (`main.tex:367–393`):
   - `lemma2_ineq5`, `lemma2_ineq6`, `lemma2_ineq7`: exact step inequalities, compiled
     Equations (9), (10), (11) (`\label{ine:1}`, `\label{ine:12}`, `\label{ine:13}`);
   - `lemma2_ksubmodular_bound`: $f(\mathbf{x}) - f(\mathbf{x}^j) \le f(\mathbf{s}^j)$ (proved
     unconditionally for any greedy trajectory, generalizing Lemma 2 by removing the unused
     assumption $R^j \cap X^j \neq \emptyset$).
3. **Deterministic Greedy Guarantee** (`detGreedy_approx`):
   - Shows that replacing random sampling with full-ground-set greedy makes compiled
     Equations (21)–(29) of `main.tex:417–436` hold rigorously, yielding
     $f(\mathbf{s}^t) \ge (1 - e^{-2t/\mathsf{opt}}) T/2$.

## Main results

- `Papers.arxiv_2511_00869.lemma1_prob_miss_le`
- `Papers.arxiv_2511_00869.lemma1_counterexample_past_v`
- `Papers.arxiv_2511_00869.lemma1_counterexample_with_replacement_cap`
- `Papers.arxiv_2511_00869.lemma2_ksubmodular_bound`
- `Papers.arxiv_2511_00869.detGreedy_approx`
-/

public section

namespace Papers.arxiv_2511_00869

/-! ## Lemma 1 (`main.tex:348–366`) -/

section Lemma1

/-- Hypergeometric-to-geometric upper bound: sampling `r` elements without replacement from `N`
elements misses a target subset of size `m` with probability at most `(1 - m / N) ^ r`. -/
theorem choose_sub_div_choose_le_pow {N m r : ℕ} (hN : 0 < N) (hm : m ≤ N) (hr : r ≤ N) :
    ((N - m).choose r : ℝ) / (N.choose r : ℝ) ≤ (1 - (m : ℝ) / (N : ℝ)) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hr' : r ≤ N := Nat.le_of_succ_le hr
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hm_le : (m : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (Nat.cast_le.mpr hm)
    by_cases hlt : N - m < r + 1
    · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_div]
      exact pow_nonneg (by linarith) _
    · push Not at hlt
      have hNr_pos : (0 : ℝ) < ((N - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hch_r_pos : (0 : ℝ) < (N.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr')
      have hch_rs_pos : (0 : ℝ) < (N.choose (r + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr)
      have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos r)
      have hid1 : ((N - m).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) =
          ((N - m).choose r : ℝ) * ((N - m - r : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq (N - m) r
      have hid2 : (N.choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) =
          (N.choose r : ℝ) * ((N - r : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq N r
      have hratio : ((N - m).choose (r + 1) : ℝ) / (N.choose (r + 1) : ℝ) =
          (((N - m - r : ℕ) : ℝ) / ((N - r : ℕ) : ℝ)) *
            (((N - m).choose r : ℝ) / (N.choose r : ℝ)) := by
        have h1 : ((N - m).choose (r + 1) : ℝ) =
            ((N - m).choose r : ℝ) * ((N - m - r : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) :=
          eq_div_of_mul_eq hr1_pos.ne' hid1
        have h2 : (N.choose (r + 1) : ℝ) =
            (N.choose r : ℝ) * ((N - r : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) :=
          eq_div_of_mul_eq hr1_pos.ne' hid2
        rw [h1, h2]
        field_simp [hr1_pos.ne', hch_r_pos.ne', hNr_pos.ne']
      have hfac : ((N - m - r : ℕ) : ℝ) / ((N - r : ℕ) : ℝ) ≤ 1 - (m : ℝ) / (N : ℝ) := by
        have h1_sub : 1 - (m : ℝ) / (N : ℝ) = ((N - m : ℕ) : ℝ) / (N : ℝ) := by
          rw [Nat.cast_sub hm]
          field_simp [hNpos.ne']
        rw [h1_sub, div_le_div_iff₀ hNr_pos hNpos]
        have hsub1 : ((N - m - r : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) - (r : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub hm]
        have hsub2 : ((N - r : ℕ) : ℝ) = (N : ℝ) - (r : ℝ) := Nat.cast_sub hr'
        have hsub3 : ((N - m : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) := Nat.cast_sub hm
        rw [hsub1, hsub2, hsub3]
        have hmr : (0 : ℝ) ≤ (m : ℝ) * (r : ℝ) := by positivity
        nlinarith
      rw [hratio, pow_succ']
      have hfac_nonneg : (0 : ℝ) ≤ ((N - m - r : ℕ) : ℝ) / ((N - r : ℕ) : ℝ) := by positivity
      have hch_nonneg : (0 : ℝ) ≤ ((N - m).choose r : ℝ) / (N.choose r : ℝ) := by positivity
      exact mul_le_mul hfac (ih hr') hch_nonneg (by linarith)

/-- **Repaired Lemma 1** (`main.tex:348–366`): at any iteration $1 \le j \le v \le n$ with
$|\mathrm{supp}(\mathbf{x})| = v$, $|\mathrm{supp}(\mathbf{s}^{j-1})| = j - 1$, and
$\delta \in (0, 1)$, sampling a uniform without-replacement subset $R^j$ of size
$\Upsilon_j = \min\{n - j + 1, \lceil \frac{n-j+1}{v-j+1}\ln(n/\delta) \rceil\}$ from
$V \setminus \mathrm{supp}(\mathbf{s}^{j-1})$ satisfies
$\Pr[R^j \cap X^j = \emptyset] \le \delta / n$. -/
theorem lemma1_prob_miss_le {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    {n v j : ℕ} {δ : ℝ} (hn : Fintype.card V = n) (hj1 : 1 ≤ j) (hjv : j ≤ v) (hvn : v ≤ n)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (x sPrev : KSet V k) (hx : x.size = v)
    (hs : sPrev.size = j - 1) :
    ((uniformSubsetPMF (Finset.univ \ sPrev.supp) (sgOptSampleSize n v δ j)).toOuterMeasure
      {R : Finset V | Disjoint R (remainingOpt x sPrev)}).toReal ≤ δ / (n : ℝ) := by
  set U : Finset V := Finset.univ \ sPrev.supp
  set X : Finset V := remainingOpt x sPrev
  set ups : ℕ := sgOptSampleSize n v δ j
  have hU_card : U.card = n - j + 1 := by
    have hsub : sPrev.supp ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hn, ← KSet.size_eq_card_supp, hs]
    omega
  have hU_pos : 0 < U.card := by omega
  have hX_sub : X ⊆ U := by
    intro e he
    dsimp only [X] at he
    rw [remainingOpt_eq_sdiff, Finset.mem_sdiff] at he
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, he.2⟩
  have hX_card_ge : v - j + 1 ≤ X.card := by
    have hge := card_remainingOpt_ge x sPrev
    rw [hx, hs] at hge
    dsimp only [X]
    omega
  have hX_card_le : X.card ≤ U.card := Finset.card_le_card hX_sub
  have hUX_card : (U \ X).card = U.card - X.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hX_sub]
  rw [uniformSubsetPMF_prob_disjoint, hUX_card]
  have hups_le : ups ≤ U.card := by
    dsimp only [ups]
    rw [sgOptSampleSize_eq, hU_card]
    exact min_le_left _ _
  rw [min_eq_left hups_le]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδn_nonneg : (0 : ℝ) ≤ δ / (n : ℝ) := div_nonneg hδ0.le hn_pos.le
  by_cases hcap : n - j + 1 ≤ ⌈sgOptRawSampleSize n v δ j⌉₊
  · have hups_eq : ups = U.card := by
      dsimp only [ups]
      rw [sgOptSampleSize_eq, hU_card]
      exact min_eq_left hcap
    have hlt : U.card - X.card < ups := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_div]
    exact hδn_nonneg
  · push Not at hcap
    have hups_eq : ups = ⌈sgOptRawSampleSize n v δ j⌉₊ := by
      dsimp only [ups]
      rw [sgOptSampleSize_eq]
      exact min_eq_right hcap.le
    have h1 := choose_sub_div_choose_le_pow hU_pos hX_card_le hups_le
    have h2 : (1 - (X.card : ℝ) / (U.card : ℝ)) ^ ups ≤
        Real.exp (-((X.card : ℝ) * (ups : ℝ) / (U.card : ℝ))) := by
      have hbase : 1 - (X.card : ℝ) / (U.card : ℝ) ≤
          Real.exp (-((X.card : ℝ) / (U.card : ℝ))) :=
        Real.one_sub_le_exp_neg _
      have hnonneg : (0 : ℝ) ≤ 1 - (X.card : ℝ) / (U.card : ℝ) := by
        have hUp : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU_pos
        have hle : (X.card : ℝ) / (U.card : ℝ) ≤ 1 :=
          (div_le_one hUp).mpr (Nat.cast_le.mpr hX_card_le)
        linarith
      calc (1 - (X.card : ℝ) / (U.card : ℝ)) ^ ups
          ≤ (Real.exp (-((X.card : ℝ) / (U.card : ℝ)))) ^ ups :=
            pow_le_pow_left₀ hnonneg hbase ups
        _ = Real.exp ((ups : ℝ) * -((X.card : ℝ) / (U.card : ℝ))) := by
            rw [← Real.exp_nat_mul]
        _ = Real.exp (-((X.card : ℝ) * (ups : ℝ) / (U.card : ℝ))) := by
            congr 1; ring
    have hU_real : (U.card : ℝ) = (n : ℝ) - (j : ℝ) + 1 := by
      rw [hU_card, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
    have hv_pos : (0 : ℝ) < (v : ℝ) - (j : ℝ) + 1 := by
      have : (j : ℝ) ≤ (v : ℝ) := Nat.cast_le.mpr hjv
      linarith
    have hU_real_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU_pos
    have hX_real : (v : ℝ) - (j : ℝ) + 1 ≤ (X.card : ℝ) := by
      have hcast : ((v - j + 1 : ℕ) : ℝ) ≤ (X.card : ℝ) := Nat.cast_le.mpr hX_card_ge
      rw [Nat.cast_add, Nat.cast_sub hjv, Nat.cast_one] at hcast
      exact hcast
    have hraw_le_ups : sgOptRawSampleSize n v δ j ≤ (ups : ℝ) := by
      rw [hups_eq]
      exact Nat.le_ceil _
    have hlog_nonneg : 0 ≤ Real.log ((n : ℝ) / δ) := by
      apply Real.log_nonneg
      rw [one_le_div hδ0]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
      linarith
    have hraw_nonneg : 0 ≤ sgOptRawSampleSize n v δ j := by
      rw [sgOptRawSampleSize_eq]
      have hnum : 0 ≤ (n : ℝ) - (j : ℝ) + 1 := by rw [← hU_real]; exact hU_real_pos.le
      exact mul_nonneg (div_nonneg hnum hv_pos.le) hlog_nonneg
    have hexp_le : Real.log ((n : ℝ) / δ) ≤ (X.card : ℝ) * (ups : ℝ) / (U.card : ℝ) := by
      have hmul : ((v : ℝ) - (j : ℝ) + 1) * sgOptRawSampleSize n v δ j ≤
          (X.card : ℝ) * (ups : ℝ) :=
        mul_le_mul hX_real hraw_le_ups hraw_nonneg (by linarith)
      have hsimp : ((v : ℝ) - (j : ℝ) + 1) * sgOptRawSampleSize n v δ j =
          (U.card : ℝ) * Real.log ((n : ℝ) / δ) := by
        rw [sgOptRawSampleSize_eq, hU_real]
        field_simp [hv_pos.ne']
      rw [hsimp] at hmul
      exact (le_div_iff₀ hU_real_pos).mpr (by linarith)
    have h3 : Real.exp (-((X.card : ℝ) * (ups : ℝ) / (U.card : ℝ))) ≤ δ / (n : ℝ) := by
      calc Real.exp (-((X.card : ℝ) * (ups : ℝ) / (U.card : ℝ)))
          ≤ Real.exp (-Real.log ((n : ℝ) / δ)) := Real.exp_le_exp.mpr (neg_le_neg hexp_le)
        _ = ((n : ℝ) / δ)⁻¹ := by
            rw [Real.exp_neg, Real.exp_log (div_pos hn_pos hδ0)]
        _ = δ / (n : ℝ) := by field_simp [hn_pos.ne', hδ0.ne']
    exact (h1.trans h2).trans h3

/-- **Counterexample A to literal Lemma 1 (`main.tex:349–351`)**: for any iteration $j > v$
(which occurs inside Algorithm 1 whenever $\delta < e^{-2}$), if $\mathrm{supp}(\mathbf{x})
\subseteq \mathrm{supp}(\mathbf{s}^{j-1})$ then $X^j = \emptyset$, so
$\Pr[R^j \cap X^j = \emptyset] = 1 > \delta / n$ for every sample size `r`. -/
theorem lemma1_counterexample_past_v {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    {n : ℕ} {δ : ℝ} (hn1 : 1 ≤ n) (hδ1 : δ < 1)
    (x sPrev : KSet V k) (hsub : x.supp ⊆ sPrev.supp) (r : ℕ) :
    δ / (n : ℝ) <
      ((uniformSubsetPMF (Finset.univ \ sPrev.supp) r).toOuterMeasure
        {R : Finset V | Disjoint R (remainingOpt x sPrev)}).toReal := by
  have hemp : remainingOpt x sPrev = ∅ := by
    rw [remainingOpt_eq_sdiff]
    exact Finset.sdiff_eq_empty_iff_subset.mpr hsub
  rw [uniformSubsetPMF_prob_disjoint, hemp, Finset.sdiff_empty]
  have hpos : (0 : ℝ) < ((Finset.univ \ sPrev.supp).card.choose
      (min r (Finset.univ \ sPrev.supp).card) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (min_le_right _ _))
  rw [div_self hpos.ne']
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_lt_one hn_pos]
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  linarith

/-- **Counterexample B to literal Lemma 1 proof (`main.tex:349, 361`)**: under i.i.d.
with-replacement sampling capped at `n` (`Υ = min n ⌈((n - j + 1)/(v - j + 1)) ln(n/δ)⌉`),
for `n = 2, v = 1, j = 1, |X¹| = 1, δ = 3/20`, the exact miss probability `(1 - 1/2)^2 = 1/4`
strictly exceeds `δ / n = 3 / 40`. -/
theorem lemma1_counterexample_with_replacement_cap :
    let n : ℕ := 2
    let v : ℕ := 1
    let j : ℕ := 1
    let δ : ℝ := 3 / 20
    let ups : ℕ := min n ⌈sgOptRawSampleSize n v δ j⌉₊
    δ / (n : ℝ) < (1 - (1 : ℝ) / ((n - j + 1 : ℕ) : ℝ)) ^ ups := by
  dsimp only
  have hlog : (1 : ℝ) < Real.log ((2 : ℝ) / (3 / 20 : ℝ)) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have he : Real.exp 1 < 3 := by
      have h := Real.exp_one_lt_d9
      linarith
    linarith
  have hraw : (2 : ℝ) < sgOptRawSampleSize 2 1 (3 / 20) 1 := by
    rw [sgOptRawSampleSize_eq]
    norm_num
    linarith
  have hceil : 2 ≤ ⌈sgOptRawSampleSize 2 1 (3 / 20) 1⌉₊ := by
    exact Nat.le_ceil _ |> fun h ↦ by
      have : (2 : ℝ) < (⌈sgOptRawSampleSize 2 1 (3 / 20) 1⌉₊ : ℝ) := lt_of_lt_of_le hraw h
      exact_mod_cast this.le
  rw [min_eq_left hceil]
  norm_num

end Lemma1

/-! ## Lemma 2 (`main.tex:367–393`) -/

section Lemma2

variable {V : Type*} {k : ℕ}

/-- Auxiliary half-step $\mathbf{s}^{j-1/2}$ from the proof of Lemma 2 (`main.tex:375`):
adds `(e, x.pos e)` to `sPrev` if `e ∈ supp(x)`, otherwise equals `sPrev`. -/
def sHalf [DecidableEq V] (x sPrev : KSet V k) (e : V) : KSet V k :=
  match x.pos e with
  | some ix => sPrev.addElem e ix
  | none => sPrev

private theorem xHalf_le_xSeq_addElem [DecidableEq V] (x sPrev : KSet V k)
    {e : V} (he : sPrev.pos e = none) (i : Fin k) :
    xHalf x sPrev (sPrev.addElem e i) ≤ xSeq x (sPrev.addElem e i) := by
  intro u j hu
  rw [xHalf_eq, KSet.kSup_pos, KSet.kSup_pos] at hu
  rw [xSeq_eq, KSet.overwrite_pos]
  by_cases hue : u = e
  · subst hue
    rw [KSet.addElem_pos_self, he] at hu
    rw [KSet.addElem_pos_self]
    cases hx : x.pos u with
    | none =>
      rw [hx] at hu
      exact hu
    | some ix =>
      rw [hx] at hu
      by_cases hix : ix = i
      · subst hix
        simpa using hu
      · simp [hix] at hu
  · rw [KSet.addElem_pos_of_ne _ hue] at hu ⊢
    cases hs : sPrev.pos u with
    | none =>
      rw [hs] at hu
      cases hx : x.pos u with
      | none => simp [hx] at hu
      | some ix => simpa [hx] using hu
    | some js =>
      rw [hs] at hu
      cases hx : x.pos u with
      | none =>
        simp only [hx] at hu
        exact hu
      | some ix =>
        by_cases hix : ix = js
        · subst hix; simpa [hx] using hu
        · simpa [hx, hix] using hu

private theorem xHalf_eq_xSeq_addElem_of_none [DecidableEq V] (x sPrev : KSet V k)
    {e : V} (he : sPrev.pos e = none) (hx : x.pos e = none) (i : Fin k) :
    xHalf x sPrev (sPrev.addElem e i) = (xSeq x sPrev).addElem e i := by
  apply KSet.ext
  funext u
  rw [xHalf_eq, KSet.kSup_pos, KSet.kSup_pos]
  by_cases hue : u = e
  · subst hue
    rw [KSet.addElem_pos_self, KSet.addElem_pos_self, he, hx]
  · rw [KSet.addElem_pos_of_ne _ hue, KSet.addElem_pos_of_ne _ hue, xSeq_eq, KSet.overwrite_pos]
    cases hs : sPrev.pos u with
    | none =>
      cases hxu : x.pos u <;> rfl
    | some js =>
      cases hxu : x.pos u with
      | none => simp
      | some ix =>
        by_cases hix : ix = js
        · subst hix; simp
        · simp [hix]

private theorem xHalf_eq_xSeq_of_eq [DecidableEq V] (x sPrev : KSet V k)
    {e : V} (he : sPrev.pos e = none) {i : Fin k} (hx : x.pos e = some i) :
    xHalf x sPrev (sPrev.addElem e i) = xSeq x sPrev := by
  apply KSet.ext
  funext u
  rw [xHalf_eq, KSet.kSup_pos, KSet.kSup_pos, xSeq_eq, KSet.overwrite_pos]
  by_cases hue : u = e
  · subst hue
    rw [KSet.addElem_pos_self, he, hx]
    simp
  · rw [KSet.addElem_pos_of_ne _ hue]
    cases hs : sPrev.pos u with
    | none =>
      cases hxu : x.pos u <;> rfl
    | some js =>
      cases hxu : x.pos u with
      | none => simp
      | some ix =>
        by_cases hix : ix = js
        · subst hix; simp
        · simp [hix]

private theorem xHalf_pos_self_of_ne [DecidableEq V] (x sPrev : KSet V k)
    {e : V} (he : sPrev.pos e = none) {i ix : Fin k} (hx : x.pos e = some ix) (hne : ix ≠ i) :
    (xHalf x sPrev (sPrev.addElem e i)).pos e = none := by
  rw [xHalf_eq, KSet.kSup_pos, KSet.kSup_pos, KSet.addElem_pos_self, he, hx]
  simp [hne]

private theorem xHalf_addElem_eq_xSeq_of_ne [DecidableEq V] (x sPrev : KSet V k)
    {e : V} (he : sPrev.pos e = none) {i ix : Fin k} (hx : x.pos e = some ix) :
    (xHalf x sPrev (sPrev.addElem e i)).addElem e ix = xSeq x sPrev := by
  apply KSet.ext
  funext u
  by_cases hue : u = e
  · subst hue
    rw [KSet.addElem_pos_self, xSeq_eq, KSet.overwrite_pos, he, hx]
  · rw [KSet.addElem_pos_of_ne _ hue, xHalf_eq, KSet.kSup_pos, KSet.kSup_pos,
      KSet.addElem_pos_of_ne _ hue, xSeq_eq, KSet.overwrite_pos]
    cases hs : sPrev.pos u with
    | none =>
      cases hxu : x.pos u <;> rfl
    | some js =>
      cases hxu : x.pos u with
      | none => simp
      | some jx =>
        by_cases hj : jx = js
        · subst hj; simp
        · simp [hj]

private theorem le_xHalf [DecidableEq V] (x sPrev : KSet V k) {e : V} (he : sPrev.pos e = none)
    (i : Fin k) : sPrev ≤ xHalf x sPrev (sPrev.addElem e i) := by
  intro u j hu
  rw [xHalf_eq, KSet.kSup_pos, KSet.kSup_pos]
  by_cases hue : u = e
  · subst hue
    rw [he] at hu
    exact absurd hu (by simp)
  · rw [KSet.addElem_pos_of_ne _ hue, hu]
    cases hx : x.pos u with
    | none => simp
    | some ix =>
      by_cases hix : ix = j
      · subst hix; simp
      · simp [hix]

/-- Compiled Equation (9) (`\label{ine:1}`) in the proof of Lemma 2 (`main.tex:378`):
$f(\mathbf{x}^{l-1}) - f(\mathbf{x}^l) \le f(\mathbf{x}^{l-1}) - f(\mathbf{x}^{l-1/2})$. -/
theorem lemma2_ineq5 [Finite V] [DecidableEq V] {f : KSet V k → ℝ} (hmono : IsMonotoneK f)
    (x sPrev : KSet V k) {e : V} (he : sPrev.pos e = none) (i : Fin k) :
    f (xSeq x sPrev) - f (xSeq x (sPrev.addElem e i)) ≤
      f (xSeq x sPrev) - f (xHalf x sPrev (sPrev.addElem e i)) := by
  have hm : Monotone f := (isMonotoneK_iff_monotone f).mp hmono
  have hle : f (xHalf x sPrev (sPrev.addElem e i)) ≤ f (xSeq x (sPrev.addElem e i)) :=
    hm (xHalf_le_xSeq_addElem x sPrev he i)
  linarith

/-- Compiled Equation (10) (`\label{ine:12}`) in the proof of Lemma 2 (`main.tex:379`):
$f(\mathbf{x}^{l-1}) - f(\mathbf{x}^{l-1/2}) \le f(\mathbf{s}^{l-1/2}) - f(\mathbf{s}^{l-1})$. -/
theorem lemma2_ineq6 [DecidableEq V] {f : KSet V k → ℝ} (hf : IsKSubmodular f)
    (hmono : IsMonotoneK f) (x sPrev : KSet V k) {e : V} (he : sPrev.pos e = none) (i : Fin k) :
    f (xSeq x sPrev) - f (xHalf x sPrev (sPrev.addElem e i)) ≤
      f (sHalf x sPrev e) - f sPrev := by
  cases hx : x.pos e with
  | none =>
    rw [xHalf_eq_xSeq_addElem_of_none x sPrev he hx i, sHalf, hx]
    have hpos : (xSeq x sPrev).pos e = none := by
      rw [xSeq_eq, KSet.overwrite_pos, he, hx]
    have hinc := (isMonotoneK_iff f).mp hmono (xSeq x sPrev) e hpos i
    linarith
  | some ix =>
    rw [sHalf, hx]
    by_cases hix : ix = i
    · subst hix
      rw [xHalf_eq_xSeq_of_eq x sPrev he hx]
      have hinc := (isMonotoneK_iff f).mp hmono sPrev e he ix
      linarith
    · have horth := (isOrthantSubmodular_iff f).mp hf.isOrthantSubmodular
        sPrev (xHalf x sPrev (sPrev.addElem e i)) (le_xHalf x sPrev he i)
        e (xHalf_pos_self_of_ne x sPrev he hx hix) ix
      rw [marginalGain_eq, marginalGain_eq, xHalf_addElem_eq_xSeq_of_ne x sPrev he hx] at horth
      exact horth

/-- Compiled Equation (11) (`\label{ine:13}`) in the proof of Lemma 2 (`main.tex:380`):
$f(\mathbf{s}^{l-1/2}) - f(\mathbf{s}^{l-1}) \le f(\mathbf{s}^l) - f(\mathbf{s}^{l-1})$. -/
theorem lemma2_ineq7 [DecidableEq V] {f : KSet V k → ℝ} (hmono : IsMonotoneK f)
    (x sPrev : KSet V k) {R : Finset V} {e : V} (he : sPrev.pos e = none) {i : Fin k}
    (hg : IsGreedyPick f sPrev R e i) :
    f (sHalf x sPrev e) - f sPrev ≤ f (sPrev.addElem e i) - f sPrev := by
  cases hx : x.pos e with
  | none =>
    rw [sHalf, hx]
    have hinc := (isMonotoneK_iff f).mp hmono sPrev e he i
    linarith
  | some ix =>
    rw [sHalf, hx]
    have hmax := ((isGreedyPick_iff f sPrev R e i).mp hg).2 e
      ((isGreedyPick_iff f sPrev R e i).mp hg).1 ix
    rw [marginalGain_eq, marginalGain_eq] at hmax
    exact hmax

/-- **Lemma 2 (`main.tex:367–393`)**: for any monotone, normalized, $k$-submodular function `f`,
any $k$-set `x`, and any greedy trajectory `s` with `s 0 = KSet.empty` where each step `l + 1`
either leaves `s l` unchanged or adds a greedy pick `(e, i)` from some candidate set `R l`
with `e ∉ supp(s l)`, we have $f(\mathbf{x}) - f(\mathbf{x}^j) \le f(\mathbf{s}^j)$.
(This strictly generalizes the stated Lemma 2 by removing the unused assumption
$R^j \cap X^j \neq \emptyset$.) -/
theorem lemma2_ksubmodular_bound [Finite V] [DecidableEq V] {f : KSet V k → ℝ}
    (hf : IsKSubmodular f) (hmono : IsMonotoneK f) (hf0 : f KSet.empty = 0)
    (x : KSet V k) (s : ℕ → KSet V k) (hs0 : s 0 = KSet.empty)
    (hstep : ∀ l : ℕ, s (l + 1) = s l ∨
      ∃ R : Finset V, ∃ e : V, ∃ i : Fin k,
        (s l).pos e = none ∧ IsGreedyPick f (s l) R e i ∧ s (l + 1) = (s l).addElem e i) :
    ∀ j : ℕ, f x - f (xSeq x (s j)) ≤ f (s j) := by
  intro j
  induction j with
  | zero =>
    rw [hs0, xSeq_eq, KSet.overwrite_empty, hf0]
    linarith
  | succ l ih =>
    rcases hstep l with hstay | ⟨R, e, i, he, hg, hadd⟩
    · rw [hstay]
      exact ih
    · rw [hadd]
      have h5 := lemma2_ineq5 hmono x (s l) he i
      have h6 := lemma2_ineq6 hf hmono x (s l) he i
      have h7 := lemma2_ineq7 hmono x (s l) he hg
      linarith

/-- Corollary of Lemma 2 stated with the paper's explicit assumption
$R^j \cap X^j \neq \emptyset$ (`main.tex:368–369`). -/
theorem lemma2_of_nonempty_inter [Fintype V] [DecidableEq V] {f : KSet V k → ℝ}
    (hf : IsKSubmodular f) (hmono : IsMonotoneK f) (hf0 : f KSet.empty = 0)
    (x : KSet V k) (s : ℕ → KSet V k) (R : ℕ → Finset V) (hs0 : s 0 = KSet.empty)
    (hstep : ∀ l : ℕ, s (l + 1) = s l ∨
      ∃ e : V, ∃ i : Fin k,
        (s l).pos e = none ∧ IsGreedyPick f (s l) (R l) e i ∧ s (l + 1) = (s l).addElem e i)
    (j : ℕ) (_hR : (R j ∩ remainingOpt x (s j)).Nonempty) :
    f x - f (xSeq x (s j)) ≤ f (s j) := by
  refine lemma2_ksubmodular_bound hf hmono hf0 x s hs0 (fun l ↦ ?_) j
  rcases hstep l with hstay | ⟨e, i, he, hg, hadd⟩
  · exact Or.inl hstay
  · exact Or.inr ⟨R l, e, i, he, hg, hadd⟩

end Lemma2

/-! ## Deterministic Greedy Approximation Benchmark -/

section DeterministicGreedy

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

/-- Full-ground-set deterministic greedy satisfies the exact recurrence
$T - 2 f(\mathbf{s}^{t+1}) \le (1 - 2/\mathsf{opt})(T - 2 f(\mathbf{s}^t))$ whenever
$T - 2 f(\mathbf{s}^t) \ge 0$, and hence achieves
$f(\mathbf{s}^t) \ge (1 - e^{-2t/\mathsf{opt}}) T/2$ for every `t : ℕ`.
This isolates the exact failure in Theorem 1's proof to the stochastic step, compiled Equation (24)
(`\label{ine-1}`, `main.tex:421`, within Equations (21)–(29)). -/
theorem detGreedy_approx (inst : KSCInstance V k)
    {pick : KSet V k → Finset V → KSet V k} (hpick : IsValidGreedyRule inst.f pick)
    (hT : 0 < inst.T) (t : ℕ) :
    (1 - Real.exp (-(2 * (t : ℝ) / (inst.optSize : ℝ)))) * (inst.T / 2) ≤
      inst.f (detGreedy pick t) := by
  rcases inst.exists_optimal with ⟨o, ho, hopt_eq⟩
  have hopt_pos : 0 < inst.optSize := inst.optSize_pos_of_T_pos hT
  have hopt_real_pos : (0 : ℝ) < (inst.optSize : ℝ) := Nat.cast_pos.mpr hopt_pos
  have hstep_traj : ∀ l : ℕ, detGreedy pick (l + 1) = detGreedy pick l ∨
      ∃ R : Finset V, ∃ e : V, ∃ i : Fin k,
        (detGreedy pick l).pos e = none ∧ IsGreedyPick inst.f (detGreedy pick l) R e i ∧
        detGreedy pick (l + 1) = (detGreedy pick l).addElem e i := by
    intro l
    rw [detGreedy_succ]
    set s := detGreedy pick l
    set U := Finset.univ \ s.supp
    by_cases hne : U.Nonempty
    · rcases ((isValidGreedyRule_iff inst.f pick).mp hpick s U).1 hne with ⟨e, i, hg, heq⟩
      have heU : e ∈ U := ((isGreedyPick_iff inst.f s U e i).mp hg).1
      have henone : s.pos e = none := KSet.notMem_supp_iff.mp (Finset.mem_sdiff.mp heU).2
      exact Or.inr ⟨U, e, i, henone, hg, heq⟩
    · have hemp : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      exact Or.inl (((isValidGreedyRule_iff inst.f pick).mp hpick s U).2 hemp)
  have hmono_det : ∀ l : ℕ, inst.f (detGreedy pick l) ≤ inst.f (detGreedy pick (l + 1)) := by
    intro l
    rcases hstep_traj l with hstay | ⟨_, e, i, he, _, hadd⟩
    · rw [hstay]
    · rw [hadd]
      exact (isMonotoneK_iff inst.f).mp inst.monotone (detGreedy pick l) e he i
  have hgap : ∀ j : ℕ,
      inst.T - 2 * inst.f (detGreedy pick j) ≤
        Real.exp (-(2 * (j : ℝ) / (inst.optSize : ℝ))) * inst.T := by
    intro j
    induction j with
    | zero =>
      rw [detGreedy_zero, inst.normalized]
      simp
    | succ l ih =>
      set s := detGreedy pick l
      set s' := detGreedy pick (l + 1)
      have hlem2 := lemma2_ksubmodular_bound inst.ksubmodular inst.monotone inst.normalized
        o (detGreedy pick) (detGreedy_zero pick) hstep_traj l
      have htel := inst.ksubmodular.overwrite_sub_le_sum_marginalGain o s
      have hsum_le : ∑ e ∈ o.supp \ s.supp, marginalGainAt inst.f s o e ≤
          (inst.optSize : ℝ) * (inst.f s' - inst.f s) := by
        set U := Finset.univ \ s.supp
        by_cases hne : (o.supp \ s.supp).Nonempty
        · have hUne : U.Nonempty := by
            rcases hne with ⟨e, he⟩
            exact ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, (Finset.mem_sdiff.mp he).2⟩⟩
          rcases ((isValidGreedyRule_iff inst.f pick).mp hpick s U).1 hUne with ⟨e₀, i₀, hg, heq⟩
          have hs'_eq : s' = s.addElem e₀ i₀ := by
            dsimp only [s', s, U]
            rw [detGreedy_succ, heq]
          have hterm : ∀ e ∈ o.supp \ s.supp,
              marginalGainAt inst.f s o e ≤ inst.f s' - inst.f s := by
            intro e he
            have he_mem := Finset.mem_sdiff.mp he
            rcases KSet.mem_supp_iff_exists.mp he_mem.1 with ⟨ie, hie⟩
            rw [marginalGainAt_eq_of_pos inst.f s o hie]
            have heU : e ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, he_mem.2⟩
            have hmax := ((isGreedyPick_iff inst.f s U e₀ i₀).mp hg).2 e heU ie
            rw [hs'_eq, ← marginalGain_eq]
            exact hmax
          have h1 := Finset.sum_le_card_nsmul (o.supp \ s.supp) _ _ hterm
          rw [nsmul_eq_mul] at h1
          have hcard_le : ((o.supp \ s.supp).card : ℝ) ≤ (inst.optSize : ℝ) := by
            rw [← hopt_eq, KSet.size_eq_card_supp]
            exact Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)
          have hgain_nonneg : 0 ≤ inst.f s' - inst.f s := sub_nonneg.mpr (hmono_det l)
          exact h1.trans (mul_le_mul_of_nonneg_right hcard_le hgain_nonneg)
        · have hemp : o.supp \ s.supp = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          rw [hemp, Finset.sum_empty]
          exact mul_nonneg hopt_real_pos.le (sub_nonneg.mpr (hmono_det l))
      have hfo : inst.T ≤ inst.f o :=
        (inst.isFeasible_iff o).mp ((inst.isOptimal_iff o).mp ho).1
      have hdiff_step : inst.T - 2 * inst.f s ≤ (inst.optSize : ℝ) * (inst.f s' - inst.f s) := by
        rw [xSeq_eq] at hlem2
        linarith
      by_cases hneg : inst.T - 2 * inst.f s' ≤ 0
      · exact hneg.trans (mul_nonneg (Real.exp_pos _).le inst.T_nonneg)
      · push Not at hneg
        have hprev_pos : 0 < inst.T - 2 * inst.f s := by
          have := hmono_det l
          linarith
        have hopt_ge2 : (2 : ℝ) ≤ (inst.optSize : ℝ) := by
          by_contra hlt2
          push Not at hlt2
          have hopt1 : inst.optSize = 1 := by
            have : inst.optSize < 2 := by exact_mod_cast hlt2
            omega
          rw [hopt1, Nat.cast_one, one_mul] at hdiff_step
          linarith
        have hrec : inst.T - 2 * inst.f s' ≤
            (1 - 2 / (inst.optSize : ℝ)) * (inst.T - 2 * inst.f s) := by
          have hmul : (inst.optSize : ℝ) * (inst.T - 2 * inst.f s') ≤
              ((inst.optSize : ℝ) - 2) * (inst.T - 2 * inst.f s) := by linarith
          have hdiv := (div_le_div_iff_of_pos_right hopt_real_pos).mpr hmul
          have hl : (inst.optSize : ℝ) * (inst.T - 2 * inst.f s') / (inst.optSize : ℝ) =
              inst.T - 2 * inst.f s' := by field_simp [hopt_real_pos.ne']
          have hr : ((inst.optSize : ℝ) - 2) * (inst.T - 2 * inst.f s) / (inst.optSize : ℝ) =
              (1 - 2 / (inst.optSize : ℝ)) * (inst.T - 2 * inst.f s) := by
            field_simp [hopt_real_pos.ne']
          rw [hl, hr] at hdiv
          exact hdiv
        have hone_sub : 1 - 2 / (inst.optSize : ℝ) ≤ Real.exp (-(2 / (inst.optSize : ℝ))) :=
          Real.one_sub_le_exp_neg _
        have h1 : (1 - 2 / (inst.optSize : ℝ)) * (inst.T - 2 * inst.f s) ≤
            Real.exp (-(2 / (inst.optSize : ℝ))) * (inst.T - 2 * inst.f s) :=
          mul_le_mul_of_nonneg_right hone_sub hprev_pos.le
        have h2 : Real.exp (-(2 / (inst.optSize : ℝ))) * (inst.T - 2 * inst.f s) ≤
            Real.exp (-(2 / (inst.optSize : ℝ))) *
              (Real.exp (-(2 * (l : ℝ) / (inst.optSize : ℝ))) * inst.T) :=
          mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
        have h3 : Real.exp (-(2 / (inst.optSize : ℝ))) *
            (Real.exp (-(2 * (l : ℝ) / (inst.optSize : ℝ))) * inst.T) =
            Real.exp (-(2 * ((l + 1 : ℕ) : ℝ) / (inst.optSize : ℝ))) * inst.T := by
          rw [← mul_assoc, ← Real.exp_add]
          congr 2
          push_cast
          ring
        linarith
  have ht := hgap t
  linarith

end DeterministicGreedy

end Papers.arxiv_2511_00869
