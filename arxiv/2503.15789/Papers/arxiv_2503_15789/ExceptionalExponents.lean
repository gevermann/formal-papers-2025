module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, "Distribution of
   $\theta-$powers and their sums", arXiv:2503.15789, https://arxiv.org/abs/2503.15789. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.RingTheory.Algebraic.Basic

import Mathlib.Algebra.AlgebraicCard
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Exceptional Exponents for $\theta$-Powers Modulo One

This module formalizes the construction of exceptional exponents $\theta > 0$ for which
$0 < \|n^\theta\| \le \Phi(n)$ holds for infinitely many positive integers $n$, together with
uncountably many transcendental witnesses resolving Dubickas's exponent-threshold question.

## Main declarations

- `Papers.arxiv_2503_15789.monoSeqSet`, `Papers.arxiv_2503_15789.monoSeqSet_def`,
  `Papers.arxiv_2503_15789.mem_monoSeqSet_iff`: the set $S$ of nondecreasing natural-number
  sequences starting at $s$.
- `Papers.arxiv_2503_15789.partialProdSeq`, `Papers.arxiv_2503_15789.partialProdSeq_def`,
  `Papers.arxiv_2503_15789.engelSeries`, `Papers.arxiv_2503_15789.engelSeries_def`: partial
  products $\prod_{k=0}^h s_k$ and Engel-type series $\phi(\mathbf{s})$.
- `Papers.arxiv_2503_15789.summable_inv_partialProdSeq`,
  `Papers.arxiv_2503_15789.engelSeries_mem_Icc`,
  `Papers.arxiv_2503_15789.engelSeries_injOn`: convergence, interval enclosure in
  $[r/s, r/(s - 1)]$, and injectivity of $\phi$ on $S$.
- `Papers.arxiv_2503_15789.numCoeff`, `Papers.arxiv_2503_15789.numCoeff_def`,
  `Papers.arxiv_2503_15789.one_le_numCoeff`,
  `Papers.arxiv_2503_15789.engelSeries_eq_numCoeff_add_tail`: numerator coefficients
  $U(\mathbf{s}, h)$ and the finite-prefix plus tail decomposition of $\phi(\mathbf{s})$.
- `Papers.arxiv_2503_15789.rapidSeqSet`, `Papers.arxiv_2503_15789.rapidSeqSet_def`,
  `Papers.arxiv_2503_15789.mem_rapidSeqSet_iff`,
  `Papers.arxiv_2503_15789.exceptionalImageSet`,
  `Papers.arxiv_2503_15789.exceptionalImageSet_def`,
  `Papers.arxiv_2503_15789.mem_exceptionalImageSet_iff`,
  `Papers.arxiv_2503_15789.uncountable_rapidSeqSet`,
  `Papers.arxiv_2503_15789.countable_setOf_exists_pow_distInt_eq_zero`,
  `Papers.arxiv_2503_15789.uncountable_exceptionalImageSet`,
  `Papers.arxiv_2503_15789.exceptionalImageSet_subset_Icc`,
  `Papers.arxiv_2503_15789.uncountable_exceptionalImageSet_inter_Icc`: rapidly growing sequences
  $S(\Phi)$ and uncountable image set $S^*(\Phi)$ avoiding integer powers.
- `Papers.arxiv_2503_15789.uncountable_Ioo_inter_infinitely_many_pow_distInt_le`,
  `Papers.arxiv_2503_15789.dense_and_uncountable_infinitely_many_pow_distInt_le`: uncountability
  in every positive open interval and density/uncountability on $(0, \infty)$.
- `Papers.arxiv_2503_15789.uncountable_transcendental_infinitely_many_pow_distInt_le_two_pow`,
  `Papers.arxiv_2503_15789.exists_transcendental_forall_rpow_infinitely_many_distInt_le`:
  uncountable transcendental witnesses for $\Phi(n) = 2^{-n}$ and negative resolution of
  Dubickas's question across all exponents $v \in \mathbb{R}$.

## Source correspondence

- `main.tex` (Section 6, lines 942–977):
  definitions of $S$, $\phi$, $U(\mathbf{s}, h)$, $S(\Phi)$, $S^*(\Phi)$ and proof that the
  exceptional set is dense and uncountable in $\mathbb{R}_{>0}$.
- `main.tex` (Section 1, lines 357–362):
  statement of the dense uncountable exceptional set and the transcendental $\Phi(n) = 2^{-n}$
  corollary.
- `main.tex` (Abstract line 242 and Section 1 lines 352–356):
  negative resolution of Dubickas's question via a transcendental $\tau > 0$ satisfying
  $0 < \|n^\tau\| \le n^v$ for infinitely many $n \in \mathbb{N}$ and every $v \in \mathbb{R}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_15789

/-! ### Monotone integer sequences, Engel-type series, and numerator coefficients -/

/-- Set $S$ of nondecreasing sequences $(s_j)_{j=0}^{\infty}$ of natural numbers starting at $s$. -/
def monoSeqSet (s : ℕ) : Set (ℕ → ℕ) :=
  {seq : ℕ → ℕ | seq 0 = s ∧ ∀ n : ℕ, seq n ≤ seq (n + 1)}

/-- Definitional equality for `monoSeqSet`. -/
theorem monoSeqSet_def (s : ℕ) :
    monoSeqSet s = {seq : ℕ → ℕ | seq 0 = s ∧ ∀ n : ℕ, seq n ≤ seq (n + 1)} := by rfl

/-- Membership characterization for `monoSeqSet`. -/
@[simp, grind =]
theorem mem_monoSeqSet_iff {s : ℕ} {seq : ℕ → ℕ} :
    seq ∈ monoSeqSet s ↔ seq 0 = s ∧ ∀ n : ℕ, seq n ≤ seq (n + 1) := by rfl

private lemma monotone_of_mem_monoSeqSet {s : ℕ} {seq : ℕ → ℕ}
    (hseq : seq ∈ monoSeqSet s) : Monotone seq :=
  monotone_nat_of_le_succ ((mem_monoSeqSet_iff.mp hseq).2)

private lemma le_of_mem_monoSeqSet {s : ℕ} {seq : ℕ → ℕ}
    (hseq : seq ∈ monoSeqSet s) (n : ℕ) : s ≤ seq n := by
  rw [← (mem_monoSeqSet_iff.mp hseq).1]
  exact monotone_of_mem_monoSeqSet hseq (Nat.zero_le n)

/-- Partial product $\prod_{k=0}^{h} s_k$ of the first $h + 1$ entries of `seq`. -/
def partialProdSeq (seq : ℕ → ℕ) (h : ℕ) : ℕ :=
  ∏ k ∈ Finset.range (h + 1), seq k

/-- Definitional equality for `partialProdSeq`. -/
theorem partialProdSeq_def (seq : ℕ → ℕ) (h : ℕ) :
    partialProdSeq seq h = ∏ k ∈ Finset.range (h + 1), seq k := by rfl

private lemma pow_succ_le_partialProdSeq {s : ℕ} {seq : ℕ → ℕ}
    (hseq : seq ∈ monoSeqSet s) (h : ℕ) : s ^ (h + 1) ≤ partialProdSeq seq h := by
  rw [partialProdSeq_def]
  calc
    s ^ (h + 1) = ∏ _k ∈ Finset.range (h + 1), s := by
      rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ k ∈ Finset.range (h + 1), seq k :=
      Finset.prod_le_prod fun k _ ↦ le_of_mem_monoSeqSet hseq k

private lemma one_le_partialProdSeq {s : ℕ} (hs : 2 ≤ s) {seq : ℕ → ℕ}
    (hseq : seq ∈ monoSeqSet s) (h : ℕ) : 1 ≤ partialProdSeq seq h := by
  have hpow : 1 ≤ s ^ (h + 1) := Nat.one_le_pow _ _ (by omega)
  exact hpow.trans (pow_succ_le_partialProdSeq hseq h)

private lemma partialProdSeq_eq_mul_prod_Ico (seq : ℕ → ℕ) {d h : ℕ} (hdh : d ≤ h) :
    partialProdSeq seq h =
      partialProdSeq seq d * ∏ k ∈ Finset.Ico (d + 1) (h + 1), seq k := by
  rw [partialProdSeq_def, partialProdSeq_def, ← Nat.Ico_zero_eq_range,
    ← Nat.Ico_zero_eq_range]
  exact (Finset.prod_Ico_consecutive seq (Nat.zero_le (d + 1)) (Nat.succ_le_succ hdh)).symm

private lemma partialProdSeq_strictMono {s : ℕ} (hs : 2 ≤ s) {seq : ℕ → ℕ}
    (hseq : seq ∈ monoSeqSet s) : StrictMono (partialProdSeq seq) := by
  refine strictMono_nat_of_lt_succ fun h ↦ ?_
  have hpos : 0 < partialProdSeq seq h := one_le_partialProdSeq hs hseq h
  have h2 : 1 < seq (h + 1) := by
    have := hs.trans (le_of_mem_monoSeqSet hseq (h + 1))
    omega
  rw [partialProdSeq_def, partialProdSeq_def, Finset.prod_range_succ _ (h + 1)]
  rw [partialProdSeq_def] at hpos
  exact lt_mul_of_one_lt_right hpos h2

/-- Engel series $\phi(\mathbf{s}) = \frac{r}{s} +
\sum_{d=1}^{\infty} \frac{1}{\prod_{k=0}^{d} s_k}$ associated to integers $r, s$ and
sequence $\mathbf{s}$. -/
noncomputable def engelSeries (r s : ℕ) (seq : ℕ → ℕ) : ℝ :=
  (r : ℝ) / (s : ℝ) + ∑' d : ℕ, 1 / (partialProdSeq seq (d + 1) : ℝ)

/-- Definitional equality for `engelSeries`. -/
theorem engelSeries_def (r s : ℕ) (seq : ℕ → ℕ) :
    engelSeries r s seq =
      (r : ℝ) / (s : ℝ) + ∑' d : ℕ, 1 / (partialProdSeq seq (d + 1) : ℝ) := by rfl

private lemma inv_partialProdSeq_le_geom {s : ℕ} (hs : 2 ≤ s) {seq : ℕ → ℕ}
    (hseq : seq ∈ monoSeqSet s) (d : ℕ) :
    1 / (partialProdSeq seq (d + 1) : ℝ) ≤ ((1 : ℝ) / s) ^ 2 * ((1 : ℝ) / s) ^ d := by
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hpow : (s : ℝ) ^ (d + 2) ≤ (partialProdSeq seq (d + 1) : ℝ) := by
    exact_mod_cast pow_succ_le_partialProdSeq hseq (d + 1)
  have hpow_pos : (0 : ℝ) < (s : ℝ) ^ (d + 2) := pow_pos hs_pos (d + 2)
  calc
    1 / (partialProdSeq seq (d + 1) : ℝ) ≤ 1 / (s : ℝ) ^ (d + 2) :=
      one_div_le_one_div_of_le hpow_pos hpow
    _ = ((1 : ℝ) / s) ^ 2 * ((1 : ℝ) / s) ^ d := by
      rw [← pow_add, add_comm 2 d, one_div_pow]

/-- Summability of the reciprocal partial-product series defining `engelSeries` when $s \ge 2$ and
$\mathbf{s} \in S$. -/
theorem summable_inv_partialProdSeq {s : ℕ} (hs : 2 ≤ s) {seq : ℕ → ℕ}
    (hseq : seq ∈ monoSeqSet s) :
    Summable fun d : ℕ ↦ 1 / (partialProdSeq seq (d + 1) : ℝ) := by
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have h_lt : (1 : ℝ) / s < 1 := by
    rw [div_lt_one hs_pos]
    exact_mod_cast (by omega : 1 < s)
  have hgeom : Summable fun d : ℕ ↦ ((1 : ℝ) / s) ^ 2 * ((1 : ℝ) / s) ^ d :=
    (summable_geometric_of_lt_one (by positivity) h_lt).mul_left _
  exact Summable.of_nonneg_of_le (fun d ↦ by positivity) (inv_partialProdSeq_le_geom hs hseq) hgeom

/-- For $r \ge 1$, $s \ge 2$, and $\mathbf{s} \in S$, the value $\phi(\mathbf{s})$ lies in
$[r/s, r/(s - 1)]$. -/
theorem engelSeries_mem_Icc {r s : ℕ} (hr : 1 ≤ r) (hs : 2 ≤ s) {seq : ℕ → ℕ}
    (hseq : seq ∈ monoSeqSet s) :
    engelSeries r s seq ∈ Set.Icc ((r : ℝ) / (s : ℝ)) ((r : ℝ) / ((s - 1 : ℕ) : ℝ)) := by
  rw [engelSeries_def]
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hs1_cast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
  have hs1_pos : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have h_nonneg : 0 ≤ ∑' d : ℕ, 1 / (partialProdSeq seq (d + 1) : ℝ) :=
    tsum_nonneg fun d ↦ by positivity
  refine ⟨le_add_of_nonneg_right h_nonneg, ?_⟩
  have h_lt : (1 : ℝ) / s < 1 := by
    rw [div_lt_one hs_pos]
    exact_mod_cast (by omega : 1 < s)
  have hgeom_sum : Summable fun d : ℕ ↦ ((1 : ℝ) / s) ^ 2 * ((1 : ℝ) / s) ^ d :=
    (summable_geometric_of_lt_one (by positivity) h_lt).mul_left _
  have h_le_geom : ∑' d : ℕ, 1 / (partialProdSeq seq (d + 1) : ℝ) ≤
      ∑' d : ℕ, ((1 : ℝ) / s) ^ 2 * ((1 : ℝ) / s) ^ d :=
    (summable_inv_partialProdSeq hs hseq).tsum_le_tsum (inv_partialProdSeq_le_geom hs hseq)
      hgeom_sum
  have hgeom_eval : ∑' d : ℕ, ((1 : ℝ) / s) ^ 2 * ((1 : ℝ) / s) ^ d =
      1 / ((s : ℝ) * ((s : ℝ) - 1)) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) h_lt]
    have hs_ne : (s : ℝ) ≠ 0 := hs_pos.ne'
    have hs1_ne : (s : ℝ) - 1 ≠ 0 := hs1_pos.ne'
    field_simp
  have hr_ge : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h_tail_le : ∑' d : ℕ, 1 / (partialProdSeq seq (d + 1) : ℝ) ≤
      (r : ℝ) / ((s : ℝ) * ((s : ℝ) - 1)) := by
    refine h_le_geom.trans ?_
    rw [hgeom_eval]
    exact div_le_div_of_nonneg_right hr_ge (mul_nonneg hs_pos.le hs1_pos.le)
  have h_add_eq : (r : ℝ) / (s : ℝ) + (r : ℝ) / ((s : ℝ) * ((s : ℝ) - 1)) =
      (r : ℝ) / ((s - 1 : ℕ) : ℝ) := by
    rw [hs1_cast]
    have hs_ne : (s : ℝ) ≠ 0 := hs_pos.ne'
    have hs1_ne : (s : ℝ) - 1 ≠ 0 := hs1_pos.ne'
    field_simp
    ring
  linarith

/-- Numerator coefficient $U(\mathbf{s}, h) = r \prod_{k=1}^h s_k +
\sum_{d=1}^h \prod_{k=d+1}^h s_k$ clearing denominators in the first $h$ terms of
$\phi(\mathbf{s})$. -/
def numCoeff (r : ℕ) (seq : ℕ → ℕ) (h : ℕ) : ℕ :=
  r * (∏ k ∈ Finset.Ico 1 (h + 1), seq k) +
    ∑ d ∈ Finset.Icc 1 h, (∏ k ∈ Finset.Ico (d + 1) (h + 1), seq k)

/-- Definitional equality for `numCoeff`. -/
theorem numCoeff_def (r : ℕ) (seq : ℕ → ℕ) (h : ℕ) :
    numCoeff r seq h =
      r * (∏ k ∈ Finset.Ico 1 (h + 1), seq k) +
        ∑ d ∈ Finset.Icc 1 h, (∏ k ∈ Finset.Ico (d + 1) (h + 1), seq k) := by rfl

/-- Positivity bound $1 \le U(\mathbf{s}, h)$ for $r \ge 1$, $s \ge 2$, and $\mathbf{s} \in S$. -/
theorem one_le_numCoeff {r s : ℕ} (hr : 1 ≤ r) (hs : 2 ≤ s) {seq : ℕ → ℕ}
    (hseq : seq ∈ monoSeqSet s) (h : ℕ) : 1 ≤ numCoeff r seq h := by
  rw [numCoeff_def]
  have hprod : 1 ≤ ∏ k ∈ Finset.Ico 1 (h + 1), seq k := by
    refine Finset.one_le_prod fun k _ ↦ ?_
    have hk2 : 2 ≤ seq k := hs.trans (le_of_mem_monoSeqSet hseq k)
    omega
  exact le_trans (Nat.le_mul_of_pos_right 1 (by omega : 0 < ∏ k ∈ Finset.Ico 1 (h + 1), seq k)
    |>.trans (Nat.mul_le_mul_right _ hr)) (Nat.le_add_right _ _)

/-- Finite-prefix plus tail decomposition of $\phi(\mathbf{s})$ at level $h$:
$\phi(\mathbf{s}) = \frac{U(\mathbf{s}, h)}{\prod_{k=0}^h s_k} +
\sum_{m=0}^{\infty} \frac{1}{\prod_{k=0}^{h + 1 + m} s_k}$. -/
theorem engelSeries_eq_numCoeff_add_tail {r s : ℕ} (hs : 2 ≤ s) {seq : ℕ → ℕ}
    (hseq : seq ∈ monoSeqSet s) (h : ℕ) :
    engelSeries r s seq = (numCoeff r seq h : ℝ) / (partialProdSeq seq h : ℝ) +
      ∑' m : ℕ, 1 / (partialProdSeq seq (h + 1 + m) : ℝ) := by
  rw [engelSeries_def]
  have hsum := (summable_inv_partialProdSeq hs hseq).sum_add_tsum_nat_add h
  have htail_eq : (∑' m : ℕ, 1 / (partialProdSeq seq (m + h + 1) : ℝ)) =
      ∑' m : ℕ, 1 / (partialProdSeq seq (h + 1 + m) : ℝ) := by
    refine tsum_congr fun m ↦ ?_
    rw [show m + h + 1 = h + 1 + m by ring]
  rw [← hsum, htail_eq, ← add_assoc]
  congr 1
  have hP_pos : (0 : ℝ) < partialProdSeq seq h := by
    exact_mod_cast one_le_partialProdSeq hs hseq h
  symm
  rw [div_eq_iff hP_pos.ne', add_mul]
  have hs_ne : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  have hlead : (r : ℝ) / (s : ℝ) * (partialProdSeq seq h : ℝ) =
      (r : ℝ) * ∏ k ∈ Finset.Ico 1 (h + 1), (seq k : ℝ) := by
    have hsplit : partialProdSeq seq h = s * ∏ k ∈ Finset.Ico 1 (h + 1), seq k := by
      have h0 : partialProdSeq seq 0 = s := by
        rw [partialProdSeq_def, Finset.range_one, Finset.prod_singleton,
          (mem_monoSeqSet_iff.mp hseq).1]
      rw [partialProdSeq_eq_mul_prod_Ico seq (Nat.zero_le h), h0]
    rw [hsplit]
    push_cast
    field_simp
  have hsum_part : (∑ d ∈ Finset.range h, 1 / (partialProdSeq seq (d + 1) : ℝ)) *
      (partialProdSeq seq h : ℝ) =
      ∑ d ∈ Finset.Icc 1 h, ∏ k ∈ Finset.Ico (d + 1) (h + 1), (seq k : ℝ) := by
    rw [Finset.sum_mul]
    have hcongr : ∑ d ∈ Finset.range h,
        1 / (partialProdSeq seq (d + 1) : ℝ) * (partialProdSeq seq h : ℝ) =
        ∑ d ∈ Finset.range h, (∏ k ∈ Finset.Ico (d + 2) (h + 1), (seq k : ℝ)) := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd_lt : d < h := Finset.mem_range.mp hd
      have hd_pos : (0 : ℝ) < partialProdSeq seq (d + 1) := by
        exact_mod_cast one_le_partialProdSeq hs hseq (d + 1)
      have hsplit := partialProdSeq_eq_mul_prod_Ico seq hd_lt
      rw [hsplit]
      push_cast
      field_simp
    rw [hcongr]
    rw [show Finset.Icc 1 h = Finset.Ico 1 (h + 1) by ext x; simp]
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_comm 1 _, Nat.add_assoc]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [show d + (1 + 1) = d + 2 by ring]
  rw [numCoeff_def]
  push_cast
  rw [hlead, hsum_part]

private lemma inv_prod_Ico_le_geom {s : ℕ} (hs : 2 ≤ s) {seq : ℕ → ℕ}
    (hseq : seq ∈ monoSeqSet s) (m j : ℕ) :
    1 / (∏ k ∈ Finset.Ico (m + 1) (m + 2 + j), seq k : ℝ) ≤
      ((1 : ℝ) / (seq (m + 1) : ℝ)) * ((1 : ℝ) / (seq (m + 1) : ℝ)) ^ j := by
  have ha2 : 2 ≤ seq (m + 1) := hs.trans (le_of_mem_monoSeqSet hseq (m + 1))
  have ha_pos : (0 : ℝ) < seq (m + 1) := by exact_mod_cast (by omega : 0 < seq (m + 1))
  have hpow : (seq (m + 1) : ℝ) ^ (j + 1) ≤
      (∏ k ∈ Finset.Ico (m + 1) (m + 2 + j), seq k : ℝ) := by
    exact_mod_cast (calc
      (seq (m + 1)) ^ (j + 1) = ∏ _k ∈ Finset.Ico (m + 1) (m + 2 + j), seq (m + 1) := by
        rw [Finset.prod_const, Nat.card_Ico]; congr 1; omega
      _ ≤ ∏ k ∈ Finset.Ico (m + 1) (m + 2 + j), seq k := by
        refine Finset.prod_le_prod fun k hk ↦ ?_
        exact monotone_of_mem_monoSeqSet hseq (Finset.mem_Ico.mp hk).1)
  calc
    1 / (∏ k ∈ Finset.Ico (m + 1) (m + 2 + j), seq k : ℝ) ≤
        1 / (seq (m + 1) : ℝ) ^ (j + 1) :=
      one_div_le_one_div_of_le (pow_pos ha_pos (j + 1)) hpow
    _ = ((1 : ℝ) / (seq (m + 1) : ℝ)) * ((1 : ℝ) / (seq (m + 1) : ℝ)) ^ j := by
      rw [← pow_succ', one_div_pow]

private lemma summable_inv_prod_Ico {s : ℕ} (hs : 2 ≤ s) {seq : ℕ → ℕ}
    (hseq : seq ∈ monoSeqSet s) (m : ℕ) :
    Summable fun j : ℕ ↦ 1 / (∏ k ∈ Finset.Ico (m + 1) (m + 2 + j), seq k : ℝ) := by
  have ha2 : 2 ≤ seq (m + 1) := hs.trans (le_of_mem_monoSeqSet hseq (m + 1))
  have ha_pos : (0 : ℝ) < seq (m + 1) := by exact_mod_cast (by omega : 0 < seq (m + 1))
  have ha_lt : (1 : ℝ) / (seq (m + 1) : ℝ) < 1 := by
    rw [div_lt_one ha_pos]
    exact_mod_cast (by omega : 1 < seq (m + 1))
  have hgeom : Summable fun j : ℕ ↦
      ((1 : ℝ) / (seq (m + 1) : ℝ)) * ((1 : ℝ) / (seq (m + 1) : ℝ)) ^ j :=
    (summable_geometric_of_lt_one (by positivity) ha_lt).mul_left _
  exact Summable.of_nonneg_of_le (fun j ↦ by positivity) (inv_prod_Ico_le_geom hs hseq m) hgeom

private lemma tsum_inv_prod_Ico_le {s : ℕ} (hs : 2 ≤ s) {seq : ℕ → ℕ}
    (hseq : seq ∈ monoSeqSet s) (m : ℕ) :
    (∑' j : ℕ, 1 / (∏ k ∈ Finset.Ico (m + 1) (m + 2 + j), seq k : ℝ)) ≤
      1 / ((seq (m + 1) : ℝ) - 1) := by
  have ha2 : 2 ≤ seq (m + 1) := hs.trans (le_of_mem_monoSeqSet hseq (m + 1))
  have ha_pos : (0 : ℝ) < seq (m + 1) := by exact_mod_cast (by omega : 0 < seq (m + 1))
  have ha_lt : (1 : ℝ) / (seq (m + 1) : ℝ) < 1 := by
    rw [div_lt_one ha_pos]
    exact_mod_cast (by omega : 1 < seq (m + 1))
  have hgeom : Summable fun j : ℕ ↦
      ((1 : ℝ) / (seq (m + 1) : ℝ)) * ((1 : ℝ) / (seq (m + 1) : ℝ)) ^ j :=
    (summable_geometric_of_lt_one (by positivity) ha_lt).mul_left _
  have h_cmp : (∑' j : ℕ, 1 / (∏ k ∈ Finset.Ico (m + 1) (m + 2 + j), seq k : ℝ)) ≤
      ∑' j : ℕ, ((1 : ℝ) / (seq (m + 1) : ℝ)) * ((1 : ℝ) / (seq (m + 1) : ℝ)) ^ j :=
    (summable_inv_prod_Ico hs hseq m).tsum_le_tsum (inv_prod_Ico_le_geom hs hseq m) hgeom
  have hgeom_val : (∑' j : ℕ, ((1 : ℝ) / (seq (m + 1) : ℝ)) *
      ((1 : ℝ) / (seq (m + 1) : ℝ)) ^ j) = 1 / ((seq (m + 1) : ℝ) - 1) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) ha_lt]
    have ha_ne : (seq (m + 1) : ℝ) ≠ 0 := ha_pos.ne'
    have ha1_ne : (seq (m + 1) : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ seq (m + 1) := by exact_mod_cast ha2
      linarith
    field_simp
  exact h_cmp.trans_eq hgeom_val

private lemma partialProdSeq_sub_tail_lt {s : ℕ} (hs : 2 ≤ s) {seq₁ seq₂ : ℕ → ℕ}
    (hseq₁ : seq₁ ∈ monoSeqSet s) (hseq₂ : seq₂ ∈ monoSeqSet s) {m : ℕ}
    (hlt : seq₁ (m + 1) < seq₂ (m + 1)) :
    (∑' j : ℕ, 1 / (∏ k ∈ Finset.Ico (m + 1) (m + 2 + j), seq₂ k : ℝ)) <
      ∑' j : ℕ, 1 / (∏ k ∈ Finset.Ico (m + 1) (m + 2 + j), seq₁ k : ℝ) := by
  have hsum₁ := summable_inv_prod_Ico hs hseq₁ m
  have h_le₁ : 1 / (seq₁ (m + 1) : ℝ) <
      ∑' j : ℕ, 1 / (∏ k ∈ Finset.Ico (m + 1) (m + 2 + j), seq₁ k : ℝ) := by
    rw [hsum₁.tsum_eq_zero_add]
    have h0 : 1 / (∏ k ∈ Finset.Ico (m + 1) (m + 2 + 0), seq₁ k : ℝ) =
        1 / (seq₁ (m + 1) : ℝ) := by
      rw [add_zero, show m + 2 = (m + 1) + 1 by ring, Nat.Ico_succ_singleton,
        Finset.prod_singleton]
    rw [h0]
    have htail_pos : 0 < ∑' j : ℕ,
        1 / (∏ k ∈ Finset.Ico (m + 1) (m + 2 + (j + 1)), seq₁ k : ℝ) := by
      refine ((summable_nat_add_iff 1).mpr hsum₁).tsum_pos (fun j ↦ by positivity) 0 ?_
      refine one_div_pos.mpr (Finset.prod_pos fun k _ ↦ ?_)
      have hk := hs.trans (le_of_mem_monoSeqSet hseq₁ k)
      exact_mod_cast (by omega : 0 < seq₁ k)
    linarith
  have h_le₂ := tsum_inv_prod_Ico_le hs hseq₂ m
  have h_mid : 1 / ((seq₂ (m + 1) : ℝ) - 1) ≤ 1 / (seq₁ (m + 1) : ℝ) := by
    have h1_pos : (0 : ℝ) < seq₁ (m + 1) := by
      have := hs.trans (le_of_mem_monoSeqSet hseq₁ (m + 1))
      exact_mod_cast (by omega : 0 < seq₁ (m + 1))
    have hle_cast : (seq₁ (m + 1) : ℝ) ≤ (seq₂ (m + 1) : ℝ) - 1 := by
      have : seq₁ (m + 1) + 1 ≤ seq₂ (m + 1) := hlt
      have hcast : (seq₁ (m + 1) : ℝ) + 1 ≤ (seq₂ (m + 1) : ℝ) := by exact_mod_cast this
      linarith
    exact one_div_le_one_div_of_le h1_pos hle_cast
  exact (h_le₂.trans h_mid).trans_lt h_le₁

/-- Injectivity of $\phi$ on $S$ whenever $s \ge 2$. -/
theorem engelSeries_injOn {r s : ℕ} (hs : 2 ≤ s) :
    Set.InjOn (engelSeries r s) (monoSeqSet s) := by
  classical
  intro seq₁ hseq₁ seq₂ hseq₂ heq
  by_contra hne
  have hex : ∃ k : ℕ, seq₁ k ≠ seq₂ k := Function.ne_iff.mp hne
  let h := Nat.find hex
  have hh_ne : seq₁ h ≠ seq₂ h := Nat.find_spec hex
  have hh_pos : 0 < h := by
    refine Nat.pos_of_ne_zero fun h0 ↦ hh_ne ?_
    rw [h0, (mem_monoSeqSet_iff.mp hseq₁).1, (mem_monoSeqSet_iff.mp hseq₂).1]
  let m := h - 1
  have hm_succ : m + 1 = h := Nat.sub_add_cancel hh_pos
  have hagree : ∀ k ≤ m, seq₁ k = seq₂ k := fun k hk ↦ by
    by_contra hk_ne
    exact Nat.find_min hex (by omega : k < h) hk_ne
  have hnum_eq : numCoeff r seq₁ m = numCoeff r seq₂ m := by
    rw [numCoeff_def, numCoeff_def]
    congr 1
    · congr 1
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      exact hagree k (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2)
    · refine Finset.sum_congr rfl fun d _ ↦ Finset.prod_congr rfl fun k hk ↦ ?_
      exact hagree k (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2)
  have hP_eq : partialProdSeq seq₁ m = partialProdSeq seq₂ m := by
    rw [partialProdSeq_def, partialProdSeq_def]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    exact hagree k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have htail_eq : (∑' j : ℕ, 1 / (partialProdSeq seq₁ (m + 1 + j) : ℝ)) =
      ∑' j : ℕ, 1 / (partialProdSeq seq₂ (m + 1 + j) : ℝ) := by
    have h1 := engelSeries_eq_numCoeff_add_tail (r := r) hs hseq₁ m
    have h2 := engelSeries_eq_numCoeff_add_tail (r := r) hs hseq₂ m
    rw [h1, h2, hnum_eq, hP_eq] at heq
    exact add_left_cancel heq
  have hfactor : ∀ {seq : ℕ → ℕ},
      (∑' j : ℕ, 1 / (partialProdSeq seq (m + 1 + j) : ℝ)) =
        (1 / (partialProdSeq seq m : ℝ)) *
          ∑' j : ℕ, 1 / (∏ k ∈ Finset.Ico (m + 1) (m + 2 + j), seq k : ℝ) := by
    intro seq
    rw [← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    have hsplit := partialProdSeq_eq_mul_prod_Ico seq (by omega : m ≤ m + 1 + j)
    rw [hsplit, show m + 1 + j + 1 = m + 2 + j by ring]
    push_cast
    ring
  rw [hfactor, hfactor, hP_eq] at htail_eq
  have hP_inv_ne : (1 / (partialProdSeq seq₂ m : ℝ)) ≠ 0 := by
    have hP_pos : (0 : ℝ) < partialProdSeq seq₂ m := by
      exact_mod_cast one_le_partialProdSeq hs hseq₂ m
    exact one_div_ne_zero hP_pos.ne'
  have hred : (∑' j : ℕ, 1 / (∏ k ∈ Finset.Ico (m + 1) (m + 2 + j), seq₁ k : ℝ)) =
      ∑' j : ℕ, 1 / (∏ k ∈ Finset.Ico (m + 1) (m + 2 + j), seq₂ k : ℝ) :=
    mul_left_cancel₀ hP_inv_ne htail_eq
  rw [← hm_succ] at hh_ne
  rcases lt_or_gt_of_ne hh_ne with hlt | hgt
  · exact (partialProdSeq_sub_tail_lt hs hseq₁ hseq₂ hlt).ne' hred
  · exact (partialProdSeq_sub_tail_lt hs hseq₂ hseq₁ hgt).ne hred

/-! ### Rapidly growing sequences and exceptional exponents -/

/-- Set $S(\Phi)$ of sequences $\mathbf{s} \in S$ satisfying
$\left|2^{U(\mathbf{s}, h) + (s_{h+1} - 1)^{-1}} - 2^{U(\mathbf{s}, h)}\right| \le
\Phi\left(2^{\prod_{k=0}^h s_k}\right)$ for all $h \in \mathbb{N}$. -/
noncomputable def rapidSeqSet (r s : ℕ) (Φ : ℕ → ℝ) : Set (ℕ → ℕ) :=
  {seq : ℕ → ℕ | seq ∈ monoSeqSet s ∧
    ∀ h : ℕ, |(2 : ℝ) ^ ((numCoeff r seq h : ℝ) + 1 / ((seq (h + 1) : ℝ) - 1)) -
      (2 : ℝ) ^ (numCoeff r seq h : ℝ)| ≤ Φ (2 ^ partialProdSeq seq h)}

/-- Definitional equality for `rapidSeqSet`. -/
theorem rapidSeqSet_def (r s : ℕ) (Φ : ℕ → ℝ) :
    rapidSeqSet r s Φ = {seq : ℕ → ℕ | seq ∈ monoSeqSet s ∧
      ∀ h : ℕ, |(2 : ℝ) ^ ((numCoeff r seq h : ℝ) + 1 / ((seq (h + 1) : ℝ) - 1)) -
        (2 : ℝ) ^ (numCoeff r seq h : ℝ)| ≤ Φ (2 ^ partialProdSeq seq h)} := by rfl

/-- Membership characterization for `rapidSeqSet`. -/
@[simp, grind =]
theorem mem_rapidSeqSet_iff {r s : ℕ} {Φ : ℕ → ℝ} {seq : ℕ → ℕ} :
    seq ∈ rapidSeqSet r s Φ ↔ seq ∈ monoSeqSet s ∧
      ∀ h : ℕ, |(2 : ℝ) ^ ((numCoeff r seq h : ℝ) + 1 / ((seq (h + 1) : ℝ) - 1)) -
        (2 : ℝ) ^ (numCoeff r seq h : ℝ)| ≤ Φ (2 ^ partialProdSeq seq h) := by rfl

/-- Set $S^*(\Phi) = \phi(S(\Phi)) \setminus \{x > 0 : \exists n \ge 2,\, \|n^x\| = 0\}$ of
exceptional exponents avoiding integer powers. -/
noncomputable def exceptionalImageSet (r s : ℕ) (Φ : ℕ → ℝ) : Set ℝ :=
  (engelSeries r s '' rapidSeqSet r s Φ) \
    {x : ℝ | 0 < x ∧ ∃ n : ℕ, 2 ≤ n ∧ Real.distInt ((n : ℝ) ^ x) = 0}

/-- Definitional equality for `exceptionalImageSet`. -/
theorem exceptionalImageSet_def (r s : ℕ) (Φ : ℕ → ℝ) :
    exceptionalImageSet r s Φ = (engelSeries r s '' rapidSeqSet r s Φ) \
      {x : ℝ | 0 < x ∧ ∃ n : ℕ, 2 ≤ n ∧ Real.distInt ((n : ℝ) ^ x) = 0} := by rfl

/-- Membership characterization for `exceptionalImageSet`. -/
@[simp, grind =]
theorem mem_exceptionalImageSet_iff {r s : ℕ} {Φ : ℕ → ℝ} {x : ℝ} :
    x ∈ exceptionalImageSet r s Φ ↔ x ∈ engelSeries r s '' rapidSeqSet r s Φ ∧
      ¬ (0 < x ∧ ∃ n : ℕ, 2 ≤ n ∧ Real.distInt ((n : ℝ) ^ x) = 0) := by rfl

private noncomputable def rapidSeqState (r s : ℕ) (Φ : ℕ → ℝ) (b : ℕ → Bool) :
    ℕ → (ℕ → ℕ)
  | 0 => fun _ ↦ s
  | h + 1 =>
    let f := rapidSeqState r s Φ b h
    let step := max (f h)
      (Nat.ceil ((2 : ℝ) ^ numCoeff r f h / Φ (2 ^ partialProdSeq f h)) + 1) +
      if b h then 1 else 0
    fun k ↦ if k ≤ h then f k else step

private noncomputable def rapidSeqWitness (r s : ℕ) (Φ : ℕ → ℝ) (b : ℕ → Bool)
    (h : ℕ) : ℕ :=
  rapidSeqState r s Φ b h h

private lemma rapidSeqWitness_succ (r s : ℕ) (Φ : ℕ → ℝ) (b : ℕ → Bool) (h : ℕ) :
    rapidSeqWitness r s Φ b (h + 1) =
      max (rapidSeqState r s Φ b h h)
        (Nat.ceil ((2 : ℝ) ^ numCoeff r (rapidSeqState r s Φ b h) h /
          Φ (2 ^ partialProdSeq (rapidSeqState r s Φ b h) h)) + 1) +
        if b h then 1 else 0 := by
  dsimp [rapidSeqWitness, rapidSeqState]
  exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (Nat.not_succ_le_self h)

private lemma rapidSeqState_eq_witness_of_le (r s : ℕ) (Φ : ℕ → ℝ) (b : ℕ → Bool) :
    ∀ {h k : ℕ}, k ≤ h → rapidSeqState r s Φ b h k = rapidSeqWitness r s Φ b k
  | 0, k, hk => by
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    rfl
  | h + 1, k, hk => by
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · rfl
    · simp only [rapidSeqState, Nat.lt_succ_iff.mp hlt, ↓reduceIte]
      exact rapidSeqState_eq_witness_of_le r s Φ b (Nat.lt_succ_iff.mp hlt)

private lemma two_rpow_inv_sub_one_le {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ (2 : ℝ) ^ (1 / (m : ℝ)) - 1 ∧ (2 : ℝ) ^ (1 / (m : ℝ)) - 1 ≤ 1 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / (m : ℝ)) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  refine ⟨sub_nonneg.mpr hge1, ?_⟩
  have hbern : 1 + (m : ℝ) * (1 / (m : ℝ)) ≤ (1 + 1 / (m : ℝ)) ^ m :=
    one_add_mul_le_pow (by linarith [show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity]) m
  have h2_le : (2 : ℝ) ≤ (1 + 1 / (m : ℝ)) ^ m := by
    calc
      (2 : ℝ) = 1 + (m : ℝ) * (1 / (m : ℝ)) := by field_simp; ring
      _ ≤ (1 + 1 / (m : ℝ)) ^ m := hbern
  have hpow_eq : ((2 : ℝ) ^ (1 / (m : ℝ))) ^ m = 2 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / (m : ℝ))) m, ← Real.rpow_mul (by positivity)]
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    rw [one_div_mul_cancel hm_ne, Real.rpow_one]
  have hrpow_le : (2 : ℝ) ^ (1 / (m : ℝ)) ≤ 1 + 1 / (m : ℝ) := by
    refine le_of_pow_le_pow_left₀ (by omega : m ≠ 0) (by positivity) ?_
    rw [hpow_eq]
    exact h2_le
  linarith

private lemma rapidSeqWitness_mem {r s : ℕ} (hs : 2 ≤ s) {Φ : ℕ → ℝ}
    (hΦ : ∀ n : ℕ, 1 ≤ n → 0 < Φ n) (b : ℕ → Bool) :
    rapidSeqWitness r s Φ b ∈ rapidSeqSet r s Φ := by
  have hmono : rapidSeqWitness r s Φ b ∈ monoSeqSet s := by
    refine mem_monoSeqSet_iff.mpr ⟨rfl, fun h ↦ ?_⟩
    rw [rapidSeqWitness_succ]
    exact le_trans (le_max_left _ _) (Nat.le_add_right _ _)
  refine mem_rapidSeqSet_iff.mpr ⟨hmono, fun h ↦ ?_⟩
  let seq := rapidSeqWitness r s Φ b
  let f := rapidSeqState r s Φ b h
  have h_agree : ∀ k ≤ h, f k = seq k :=
    fun k hk ↦ rapidSeqState_eq_witness_of_le r s Φ b hk
  have hP_eq : partialProdSeq f h = partialProdSeq seq h := by
    rw [partialProdSeq_def, partialProdSeq_def]
    exact Finset.prod_congr rfl fun k hk ↦ h_agree k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hU_eq : numCoeff r f h = numCoeff r seq h := by
    rw [numCoeff_def, numCoeff_def]
    congr 1
    · congr 1
      exact Finset.prod_congr rfl fun k hk ↦ h_agree k (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2)
    · refine Finset.sum_congr rfl fun d _ ↦ Finset.prod_congr rfl fun k hk ↦ ?_
      exact h_agree k (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2)
  have hstep_ge : Nat.ceil ((2 : ℝ) ^ numCoeff r seq h / Φ (2 ^ partialProdSeq seq h)) + 1 ≤
      seq (h + 1) := by
    change Nat.ceil _ + 1 ≤ rapidSeqWitness r s Φ b (h + 1)
    rw [rapidSeqWitness_succ, hP_eq, hU_eq]
    exact le_trans (le_max_right _ _) (Nat.le_add_right _ _)
  have hs_h1 : 2 ≤ seq (h + 1) := hs.trans (le_of_mem_monoSeqSet hmono (h + 1))
  let m : ℕ := seq (h + 1) - 1
  have hm_ge1 : 1 ≤ m := by omega
  have hm_cast : (m : ℝ) = (seq (h + 1) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ seq (h + 1)), Nat.cast_one]
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm_ge1
  have hΦ_pos : 0 < Φ (2 ^ partialProdSeq seq h) :=
    hΦ (2 ^ partialProdSeq seq h) (Nat.one_le_pow _ 2 two_pos)
  have hratio_le : (2 : ℝ) ^ numCoeff r seq h / Φ (2 ^ partialProdSeq seq h) ≤ (m : ℝ) := by
    have hceil_le : Nat.ceil ((2 : ℝ) ^ numCoeff r seq h / Φ (2 ^ partialProdSeq seq h)) ≤ m := by
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast hceil_le)
  have hinv_le : (2 : ℝ) ^ numCoeff r seq h * (1 / (m : ℝ)) ≤ Φ (2 ^ partialProdSeq seq h) := by
    rw [mul_one_div]
    exact (div_le_iff₀ hm_pos).mpr ((div_le_iff₀ hΦ_pos).mp hratio_le |>.trans_eq (mul_comm _ _))
  have hdiff_eq : (2 : ℝ) ^ ((numCoeff r seq h : ℝ) + 1 / ((seq (h + 1) : ℝ) - 1)) -
      (2 : ℝ) ^ (numCoeff r seq h : ℝ) =
      (2 : ℝ) ^ numCoeff r seq h * ((2 : ℝ) ^ (1 / (m : ℝ)) - 1) := by
    rw [← hm_cast, Real.rpow_add two_pos, Real.rpow_natCast, mul_sub, mul_one]
  have hbern := two_rpow_inv_sub_one_le hm_ge1
  have hdiff_nonneg : 0 ≤ (2 : ℝ) ^ ((numCoeff r seq h : ℝ) + 1 / ((seq (h + 1) : ℝ) - 1)) -
      (2 : ℝ) ^ (numCoeff r seq h : ℝ) := by
    rw [hdiff_eq]
    exact mul_nonneg (by positivity) hbern.1
  rw [abs_of_nonneg hdiff_nonneg, hdiff_eq]
  exact (mul_le_mul_of_nonneg_left hbern.2 (by positivity)).trans hinv_le

private lemma rapidSeqWitness_injective (r s : ℕ) (Φ : ℕ → ℝ) :
    Function.Injective (rapidSeqWitness r s Φ) := by
  intro b₁ b₂ heq
  have hstate : ∀ h : ℕ, rapidSeqState r s Φ b₁ h = rapidSeqState r s Φ b₂ h := by
    intro h
    induction h with
    | zero => rfl
    | succ h ih =>
      have hval : rapidSeqWitness r s Φ b₁ (h + 1) = rapidSeqWitness r s Φ b₂ (h + 1) :=
        congr_fun heq (h + 1)
      rw [rapidSeqWitness_succ, rapidSeqWitness_succ, ih] at hval
      have hbit : b₁ h = b₂ h := by
        have hif : (if b₁ h then 1 else 0) = (if b₂ h then 1 else 0) :=
          add_left_cancel hval
        cases h1 : b₁ h <;> cases h2 : b₂ h <;> simp_all
      ext k
      simp only [rapidSeqState, ih, hbit]
  ext h
  have hval : rapidSeqWitness r s Φ b₁ (h + 1) = rapidSeqWitness r s Φ b₂ (h + 1) :=
    congr_fun heq (h + 1)
  rw [rapidSeqWitness_succ, rapidSeqWitness_succ, hstate h] at hval
  have hif : (if b₁ h then 1 else 0) = (if b₂ h then 1 else 0) := add_left_cancel hval
  cases h1 : b₁ h <;> cases h2 : b₂ h <;> simp_all

private lemma not_countable_of_inj_nat_bool {α : Type*} {S : Set α}
    (f : (ℕ → Bool) → S) (hf : Function.Injective f) : ¬ S.Countable := by
  classical
  intro hS
  have hcS : Countable S := hS.to_subtype
  have hcBool : Countable (ℕ → Bool) := hf.countable
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat (ℕ → Bool)
  let h : Set ℕ → (ℕ → Bool) := fun A n ↦ decide (n ∈ A)
  have hh : Function.Injective h := by
    intro A B hAB
    ext n
    have := congr_fun hAB n
    simpa [h] using this
  exact Function.cantor_injective (g ∘ h) (hg.comp hh)

/-- Uncountability of $S(\Phi)$ for $s \ge 2$ and positive $\Phi : \mathbb{N} \to \mathbb{R}_{>0}$,
proved via an injective embedding of `ℕ → Bool`. -/
theorem uncountable_rapidSeqSet {r s : ℕ} (hs : 2 ≤ s) {Φ : ℕ → ℝ}
    (hΦ : ∀ n : ℕ, 1 ≤ n → 0 < Φ n) : ¬ (rapidSeqSet r s Φ).Countable :=
  not_countable_of_inj_nat_bool
    (fun b ↦ ⟨rapidSeqWitness r s Φ b, rapidSeqWitness_mem hs hΦ b⟩)
    fun _ _ h ↦ rapidSeqWitness_injective r s Φ (congrArg Subtype.val h)

/-- Countability of $\{x > 0 : \exists n \ge 2,\, \|n^x\| = 0\}$. -/
theorem countable_setOf_exists_pow_distInt_eq_zero :
    Set.Countable {x : ℝ | 0 < x ∧ ∃ n : ℕ, 2 ≤ n ∧ Real.distInt ((n : ℝ) ^ x) = 0} := by
  have hsub : {x : ℝ | 0 < x ∧ ∃ n : ℕ, 2 ≤ n ∧ Real.distInt ((n : ℝ) ^ x) = 0} ⊆
      ⋃ (n : {k : ℕ // 2 ≤ k}) (m : ℤ), {x : ℝ | (n.1 : ℝ) ^ x = (m : ℝ)} := by
    rintro x ⟨_, n, hn, hdist⟩
    obtain ⟨m, hm⟩ := Real.distInt_eq_zero_iff.mp hdist
    exact Set.mem_iUnion.mpr ⟨⟨n, hn⟩, Set.mem_iUnion.mpr ⟨m, hm⟩⟩
  refine Set.Countable.mono hsub (Set.countable_iUnion fun n ↦ Set.countable_iUnion fun m ↦ ?_)
  have hinj : Function.Injective fun x : ℝ ↦ (n.1 : ℝ) ^ x :=
    (Real.strictMono_rpow_of_base_gt_one (by exact_mod_cast (by omega : 1 < n.1))).injective
  exact (Set.countable_singleton (m : ℝ)).preimage hinj

/-- Uncountability of the exceptional image set $S^*(\Phi)$ for $s \ge 2$ and positive $\Phi$. -/
theorem uncountable_exceptionalImageSet {r s : ℕ} (hs : 2 ≤ s) {Φ : ℕ → ℝ}
    (hΦ : ∀ n : ℕ, 1 ≤ n → 0 < Φ n) : ¬ (exceptionalImageSet r s Φ).Countable := by
  intro hcnt
  have h_img : (engelSeries r s '' rapidSeqSet r s Φ).Countable :=
    hcnt.of_sdiff countable_setOf_exists_pow_distInt_eq_zero
  have hinj : Set.InjOn (engelSeries r s) (rapidSeqSet r s Φ) :=
    (engelSeries_injOn (r := r) hs).mono fun _ h ↦ h.1
  exact uncountable_rapidSeqSet hs hΦ
    (Set.countable_of_injective_of_countable_image hinj h_img)

/-- Localization of $S^*(\Phi)$ inside $[r/s, r/(s - 1)]$ for $r \ge 1$ and $s \ge 2$. -/
theorem exceptionalImageSet_subset_Icc {r s : ℕ} (hr : 1 ≤ r) (hs : 2 ≤ s) (Φ : ℕ → ℝ) :
    exceptionalImageSet r s Φ ⊆ Set.Icc ((r : ℝ) / (s : ℝ)) ((r : ℝ) / ((s - 1 : ℕ) : ℝ)) := by
  rintro x ⟨⟨seq, hseq, rfl⟩, _⟩
  exact engelSeries_mem_Icc hr hs hseq.1

/-- Uncountability of $S^*(\Phi) \cap [r/s, r/(s - 1)]$ for $r \ge 1$, $s \ge 2$, and positive
$\Phi$. -/
theorem uncountable_exceptionalImageSet_inter_Icc {r s : ℕ} (hr : 1 ≤ r) (hs : 2 ≤ s)
    {Φ : ℕ → ℝ} (hΦ : ∀ n : ℕ, 1 ≤ n → 0 < Φ n) :
    ¬ (exceptionalImageSet r s Φ ∩
      Set.Icc ((r : ℝ) / (s : ℝ)) ((r : ℝ) / ((s - 1 : ℕ) : ℝ))).Countable := by
  rw [Set.inter_eq_left.mpr (exceptionalImageSet_subset_Icc hr hs Φ)]
  exact uncountable_exceptionalImageSet hs hΦ

/-! ### Main exceptional-set theorem, transcendental corollary, and Dubickas question -/

private lemma distInt_rpow_le_of_mem_exceptionalImageSet {r s : ℕ} (hr : 1 ≤ r) (hs : 2 ≤ s)
    {Φ : ℕ → ℝ} {θ : ℝ} (hθ : θ ∈ exceptionalImageSet r s Φ) :
    0 < θ ∧ {n : ℕ | 1 ≤ n ∧ 0 < Real.distInt ((n : ℝ) ^ θ) ∧
      Real.distInt ((n : ℝ) ^ θ) ≤ Φ n}.Infinite := by
  obtain ⟨⟨seq, hseq, rfl⟩, hnot⟩ := mem_exceptionalImageSet_iff.mp hθ
  have hθ_pos : 0 < engelSeries r s seq := by
    have hmem := engelSeries_mem_Icc hr hs hseq.1
    have hrat_pos : (0 : ℝ) < (r : ℝ) / (s : ℝ) := by
      have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
      have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
      exact div_pos hr0 hs0
    exact hrat_pos.trans_le hmem.1
  refine ⟨hθ_pos, ?_⟩
  let f : ℕ → ℕ := fun h ↦ 2 ^ partialProdSeq seq h
  have hf_inj : Function.Injective f := by
    have hpow_strict : StrictMono fun n : ℕ ↦ (2 : ℕ) ^ n :=
      strictMono_nat_of_lt_succ fun n ↦
        Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self n)
    exact hpow_strict.injective.comp (partialProdSeq_strictMono hs hseq.1).injective
  refine Set.infinite_of_injective_forall_mem hf_inj fun h ↦ ?_
  have hP_ge2 : 2 ≤ partialProdSeq seq h := by
    have h0 : 2 ≤ partialProdSeq seq 0 := by
      rw [partialProdSeq_def, Finset.range_one, Finset.prod_singleton,
        (mem_monoSeqSet_iff.mp hseq.1).1]
      exact hs
    exact h0.trans ((partialProdSeq_strictMono hs hseq.1).monotone (Nat.zero_le h))
  have hf_ge2 : 2 ≤ f h :=
    (by decide : 2 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right two_pos hP_ge2)
  have hf_ge1 : 1 ≤ f h := by omega
  have hdist_pos : 0 < Real.distInt ((f h : ℝ) ^ engelSeries r s seq) := by
    refine lt_of_le_of_ne (Real.distInt_nonneg _) (fun heq ↦ hnot ?_)
    exact ⟨hθ_pos, f h, hf_ge2, heq.symm⟩
  refine ⟨hf_ge1, hdist_pos, ?_⟩
  let U := numCoeff r seq h
  let P := partialProdSeq seq h
  let T : ℝ := (P : ℝ) * ∑' m : ℕ, 1 / (partialProdSeq seq (h + 1 + m) : ℝ)
  have h_decomp := engelSeries_eq_numCoeff_add_tail (r := r) hs hseq.1 h
  have hP_pos : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have hmul_θ : (P : ℝ) * engelSeries r s seq = (U : ℝ) + T := by
    rw [h_decomp, mul_add]
    congr 1
    exact mul_div_cancel₀ (U : ℝ) hP_pos.ne'
  have hf_rpow : ((f h : ℝ) ^ engelSeries r s seq) = (2 : ℝ) ^ ((U : ℝ) + T) := by
    change ((2 ^ P : ℕ) : ℝ) ^ engelSeries r s seq = (2 : ℝ) ^ ((U : ℝ) + T)
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2 P,
      ← Real.rpow_mul (by positivity), hmul_θ]
  have hT_eq : T = ∑' m : ℕ, 1 / (∏ k ∈ Finset.Ico (h + 1) (h + 2 + m), seq k : ℝ) := by
    dsimp [T, P]
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hsplit := partialProdSeq_eq_mul_prod_Ico seq (by omega : h ≤ h + 1 + m)
    rw [hsplit, show h + 1 + m + 1 = h + 2 + m by ring]
    push_cast
    have hP_ne : (partialProdSeq seq h : ℝ) ≠ 0 := hP_pos.ne'
    field_simp
  have hT_nonneg : 0 ≤ T := by
    rw [hT_eq]
    exact tsum_nonneg fun m ↦ by positivity
  have hT_le : T ≤ 1 / ((seq (h + 1) : ℝ) - 1) := by
    rw [hT_eq]
    exact tsum_inv_prod_Ico_le hs hseq.1 h
  have hdist_le : Real.distInt ((f h : ℝ) ^ engelSeries r s seq) ≤
      |(2 : ℝ) ^ ((U : ℝ) + T) - (2 : ℝ) ^ (U : ℝ)| := by
    rw [hf_rpow]
    have hcast : ((2 ^ U : ℕ) : ℝ) = (2 : ℝ) ^ (U : ℝ) := by
      rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
    simpa [hcast] using Real.distInt_le_abs_sub_int ((2 : ℝ) ^ ((U : ℝ) + T)) ((2 ^ U : ℕ) : ℤ)
  have h1_nonneg : 0 ≤ (2 : ℝ) ^ ((U : ℝ) + T) - (2 : ℝ) ^ (U : ℝ) :=
    sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (le_add_of_nonneg_right hT_nonneg))
  have h2_le : (2 : ℝ) ^ ((U : ℝ) + T) - (2 : ℝ) ^ (U : ℝ) ≤
      |(2 : ℝ) ^ ((U : ℝ) + 1 / ((seq (h + 1) : ℝ) - 1)) - (2 : ℝ) ^ (U : ℝ)| := by
    have hmono_rpow : (2 : ℝ) ^ ((U : ℝ) + T) ≤
        (2 : ℝ) ^ ((U : ℝ) + 1 / ((seq (h + 1) : ℝ) - 1)) := by
      gcongr
      norm_num
    exact (sub_le_sub_right hmono_rpow _).trans (le_abs_self _)
  refine hdist_le.trans ?_
  rw [abs_of_nonneg h1_nonneg]
  exact h2_le.trans (hseq.2 h)

private lemma exists_nat_Icc_subset_Ioo {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ r s : ℕ, 1 ≤ r ∧ 2 ≤ s ∧
      Set.Icc ((r : ℝ) / (s : ℝ)) ((r : ℝ) / ((s - 1 : ℕ) : ℝ)) ⊆ Set.Ioo a b := by
  let M : ℝ := (a + b) / 2
  have hMa : 0 < M - a := by dsimp [M]; linarith
  have hbM : 0 < b - M := by dsimp [M]; linarith
  have ha_lt_M : a < M := by dsimp [M]; linarith
  have hM_pos : 0 < M := ha.trans ha_lt_M
  obtain ⟨s₁, hs₁⟩ := exists_nat_gt (1 / (M - a))
  obtain ⟨s₂, hs₂⟩ := exists_nat_gt (M / (b - M) + 1)
  let s : ℕ := max 2 (max s₁ s₂)
  have hs_ge2 : 2 ≤ s := le_max_left _ _
  have hs_gt1 : 1 / (M - a) < (s : ℝ) :=
    hs₁.trans_le (by exact_mod_cast le_trans (le_max_left _ _) (le_max_right 2 _))
  have hs_gt2 : M / (b - M) + 1 < (s : ℝ) :=
    hs₂.trans_le (by exact_mod_cast le_trans (le_max_right _ _) (le_max_right 2 _))
  let r : ℕ := Nat.floor (a * (s : ℝ)) + 1
  have hr_ge1 : 1 ≤ r := Nat.succ_le_succ (Nat.zero_le _)
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hs1_cast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
  have hs1_pos : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ s := by exact_mod_cast hs_ge2
    linarith
  have ha_lt_rs : a < (r : ℝ) / (s : ℝ) := by
    rw [lt_div_iff₀ hs_pos]
    exact_mod_cast Nat.lt_floor_add_one (a * (s : ℝ))
  have hrs_lt_M : (r : ℝ) / (s : ℝ) < M := by
    have hr_le : (r : ℝ) ≤ a * (s : ℝ) + 1 := by
      change ((Nat.floor (a * (s : ℝ)) + 1 : ℕ) : ℝ) ≤ a * (s : ℝ) + 1
      push_cast
      linarith [Nat.floor_le (mul_nonneg ha.le hs_pos.le)]
    have hinv_lt : 1 / (s : ℝ) < M - a := (one_div_lt hMa hs_pos).mp hs_gt1
    calc
      (r : ℝ) / (s : ℝ) ≤ (a * (s : ℝ) + 1) / (s : ℝ) := div_le_div_of_nonneg_right hr_le hs_pos.le
      _ = a + 1 / (s : ℝ) := by field_simp
      _ < M := by linarith
  have hrs1_lt_b : (r : ℝ) / ((s - 1 : ℕ) : ℝ) < b := by
    rw [hs1_cast]
    have hM_div_lt : M / ((s : ℝ) - 1) < b - M := by
      rw [div_lt_iff₀ hs1_pos]
      have hgt : M / (b - M) < (s : ℝ) - 1 := by linarith
      calc
        M = (M / (b - M)) * (b - M) := (div_mul_cancel₀ M hbM.ne').symm
        _ < ((s : ℝ) - 1) * (b - M) := mul_lt_mul_of_pos_right hgt hbM
        _ = (b - M) * ((s : ℝ) - 1) := mul_comm _ _
    have hdiff : (r : ℝ) / ((s : ℝ) - 1) =
        (r : ℝ) / (s : ℝ) + ((r : ℝ) / (s : ℝ)) / ((s : ℝ) - 1) := by
      have hs_ne : (s : ℝ) ≠ 0 := hs_pos.ne'
      have hs1_ne : (s : ℝ) - 1 ≠ 0 := hs1_pos.ne'
      field_simp
      ring
    have hdiv_lt : ((r : ℝ) / (s : ℝ)) / ((s : ℝ) - 1) < M / ((s : ℝ) - 1) :=
      div_lt_div_of_pos_right hrs_lt_M hs1_pos
    linarith
  refine ⟨r, s, hr_ge1, hs_ge2, fun x hx ↦ ?_⟩
  exact ⟨ha_lt_rs.trans_le hx.1, hx.2.trans_lt hrs1_lt_b⟩

/-- For any positive open interval $(a, b) \subseteq (0, \infty)$ and positive function
$\Phi : \mathbb{N} \to \mathbb{R}_{>0}$, uncountably many $\theta \in (a, b)$ satisfy
$0 < \|n^\theta\| \le \Phi(n)$ for infinitely many $n \ge 1$. -/
theorem uncountable_Ioo_inter_infinitely_many_pow_distInt_le {Φ : ℕ → ℝ}
    (hΦ : ∀ n : ℕ, 1 ≤ n → 0 < Φ n) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ¬ (Set.Ioo a b ∩ {θ : ℝ | 0 < θ ∧
      {n : ℕ | 1 ≤ n ∧ 0 < Real.distInt ((n : ℝ) ^ θ) ∧
        Real.distInt ((n : ℝ) ^ θ) ≤ Φ n}.Infinite}).Countable := by
  obtain ⟨r, s, hr, hs, hIcc⟩ := exists_nat_Icc_subset_Ioo ha hab
  have hsub : exceptionalImageSet r s Φ ⊆ Set.Ioo a b ∩ {θ : ℝ | 0 < θ ∧
      {n : ℕ | 1 ≤ n ∧ 0 < Real.distInt ((n : ℝ) ^ θ) ∧
        Real.distInt ((n : ℝ) ^ θ) ≤ Φ n}.Infinite} := fun θ hθ ↦
    ⟨hIcc (exceptionalImageSet_subset_Icc hr hs Φ hθ),
      distInt_rpow_le_of_mem_exceptionalImageSet hr hs hθ⟩
  exact fun hcnt ↦ uncountable_exceptionalImageSet hs hΦ (hcnt.mono hsub)

/-- For any positive function $\Phi : \mathbb{N} \to \mathbb{R}_{>0}$, the set of exponents
$\theta > 0$ such that $0 < \|n^\theta\| \le \Phi(n)$ has infinitely many solutions $n \ge 1$ is
dense in $(0, \infty)$ and uncountable. -/
theorem dense_and_uncountable_infinitely_many_pow_distInt_le {Φ : ℕ → ℝ}
    (hΦ : ∀ n : ℕ, 1 ≤ n → 0 < Φ n) :
    Dense {θ : Set.Ioi (0 : ℝ) | {n : ℕ | 1 ≤ n ∧ 0 < Real.distInt ((n : ℝ) ^ (θ : ℝ)) ∧
      Real.distInt ((n : ℝ) ^ (θ : ℝ)) ≤ Φ n}.Infinite} ∧
    ¬ {θ : ℝ | 0 < θ ∧ {n : ℕ | 1 ≤ n ∧ 0 < Real.distInt ((n : ℝ) ^ θ) ∧
      Real.distInt ((n : ℝ) ^ θ) ≤ Φ n}.Infinite}.Countable := by
  refine ⟨?_, ?_⟩
  · refine dense_iff_inter_open.mpr fun U hU hUne ↦ ?_
    obtain ⟨⟨x₀, hx₀⟩, hx₀U⟩ := hUne
    rw [isOpen_induced_iff] at hU
    obtain ⟨V, hV_open, rfl⟩ := hU
    have hV_Ioi : IsOpen (V ∩ Set.Ioi (0 : ℝ)) := hV_open.inter isOpen_Ioi
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hV_Ioi x₀ ⟨hx₀U, hx₀⟩
    let δ : ℝ := min ε (x₀ / 2)
    have hδ_pos : 0 < δ := lt_min hε_pos (half_pos hx₀)
    have ha_pos : 0 < x₀ - δ := by
      have : δ ≤ x₀ / 2 := min_le_right _ _
      linarith
    have hab : x₀ - δ < x₀ + δ := by linarith
    have hunc := uncountable_Ioo_inter_infinitely_many_pow_distInt_le hΦ ha_pos hab
    have hne : (Set.Ioo (x₀ - δ) (x₀ + δ) ∩ {θ : ℝ | 0 < θ ∧
        {n : ℕ | 1 ≤ n ∧ 0 < Real.distInt ((n : ℝ) ^ θ) ∧
          Real.distInt ((n : ℝ) ^ θ) ≤ Φ n}.Infinite}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact hunc (hempty ▸ Set.countable_empty)
    obtain ⟨θ, hθ_Ioo, hθ_pos, hθ_inf⟩ := hne
    have hθ_ball : θ ∈ Metric.ball x₀ ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      have hδ_le : δ ≤ ε := min_le_left _ _
      constructor <;> linarith [hθ_Ioo.1, hθ_Ioo.2]
    exact ⟨⟨θ, hθ_pos⟩, (hball hθ_ball).1, hθ_inf⟩
  · intro hcnt
    exact uncountable_Ioo_inter_infinitely_many_pow_distInt_le hΦ zero_lt_one one_lt_two
      (hcnt.mono Set.inter_subset_right)

/-- Uncountably many transcendental numbers $\tau > 0$ satisfy $0 < \|n^\tau\| \le 2^{-n}$ for
infinitely many $n \ge 1$. -/
theorem uncountable_transcendental_infinitely_many_pow_distInt_le_two_pow :
    ¬ {τ : ℝ | 0 < τ ∧ ¬ IsAlgebraic ℚ τ ∧
      {n : ℕ | 1 ≤ n ∧ 0 < Real.distInt ((n : ℝ) ^ τ) ∧
        Real.distInt ((n : ℝ) ^ τ) ≤ (2 : ℝ) ^ (-(n : ℤ))}.Infinite}.Countable := by
  let Φ : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (-(n : ℤ))
  have hΦ : ∀ n : ℕ, 1 ≤ n → 0 < Φ n := fun n _ ↦ by dsimp [Φ]; positivity
  have hunc := (dense_and_uncountable_infinitely_many_pow_distInt_le hΦ).2
  intro hcnt
  have hsub : {θ : ℝ | 0 < θ ∧ {n : ℕ | 1 ≤ n ∧ 0 < Real.distInt ((n : ℝ) ^ θ) ∧
      Real.distInt ((n : ℝ) ^ θ) ≤ Φ n}.Infinite} \ {x : ℝ | IsAlgebraic ℚ x} ⊆
      {τ : ℝ | 0 < τ ∧ ¬ IsAlgebraic ℚ τ ∧
        {n : ℕ | 1 ≤ n ∧ 0 < Real.distInt ((n : ℝ) ^ τ) ∧
          Real.distInt ((n : ℝ) ^ τ) ≤ (2 : ℝ) ^ (-(n : ℤ))}.Infinite} := by
    rintro τ ⟨⟨hτ_pos, hτ_inf⟩, hτ_trans⟩
    exact ⟨hτ_pos, hτ_trans, hτ_inf⟩
  have h_sdiff_cnt : ({θ : ℝ | 0 < θ ∧ {n : ℕ | 1 ≤ n ∧ 0 < Real.distInt ((n : ℝ) ^ θ) ∧
      Real.distInt ((n : ℝ) ^ θ) ≤ Φ n}.Infinite} \ {x : ℝ | IsAlgebraic ℚ x}).Countable :=
    hcnt.mono hsub
  exact hunc (h_sdiff_cnt.of_sdiff (Algebraic.countable ℚ ℝ))

/-- Negative resolution of Dubickas's question: there exists a transcendental $\tau > 0$ such that
for every $v \in \mathbb{R}$, $0 < \|n^\tau\| \le n^v$ holds for infinitely many $n \ge 1$. -/
theorem exists_transcendental_forall_rpow_infinitely_many_distInt_le :
    ∃ τ : ℝ, 0 < τ ∧ ¬ IsAlgebraic ℚ τ ∧
      ∀ v : ℝ, {n : ℕ | 1 ≤ n ∧ 0 < Real.distInt ((n : ℝ) ^ τ) ∧
        Real.distInt ((n : ℝ) ^ τ) ≤ (n : ℝ) ^ v}.Infinite := by
  have hne : {τ : ℝ | 0 < τ ∧ ¬ IsAlgebraic ℚ τ ∧
      {n : ℕ | 1 ≤ n ∧ 0 < Real.distInt ((n : ℝ) ^ τ) ∧
        Real.distInt ((n : ℝ) ^ τ) ≤ (2 : ℝ) ^ (-(n : ℤ))}.Infinite}.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact uncountable_transcendental_infinitely_many_pow_distInt_le_two_pow
      (hempty ▸ Set.countable_empty)
  obtain ⟨τ, hτ_pos, hτ_trans, hτ_inf⟩ := hne
  refine ⟨τ, hτ_pos, hτ_trans, fun v ↦ ?_⟩
  let k : ℕ := Nat.ceil (-v)
  have htend := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1 : ℝ) < 2)
  have hevent : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ k / (2 : ℝ) ^ n < 1 :=
    htend.eventually (gt_mem_nhds zero_lt_one)
  rw [Filter.eventually_atTop] at hevent
  obtain ⟨N, hN⟩ := hevent
  have hinf_diff : ({n : ℕ | 1 ≤ n ∧ 0 < Real.distInt ((n : ℝ) ^ τ) ∧
      Real.distInt ((n : ℝ) ^ τ) ≤ (2 : ℝ) ^ (-(n : ℤ))} \
      (Finset.range N : Set ℕ)).Infinite :=
    hτ_inf.sdiff (Finset.finite_toSet (Finset.range N))
  refine hinf_diff.mono fun n hn ↦ ?_
  rcases hn with ⟨⟨hn1, hdist_pos, hdist_le⟩, hn_not_lt⟩
  have hnN : N ≤ n := by
    simpa [Finset.mem_coe, Finset.mem_range, not_lt] using hn_not_lt
  have hnk : (n : ℝ) ^ k ≤ (2 : ℝ) ^ n := by
    have hlt := hN n hnN
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    exact (div_lt_one h2pos).mp hlt |>.le
  have hkv : -(k : ℝ) ≤ v := by
    have : -v ≤ k := Nat.le_ceil (-v)
    linarith
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h2_le_nrpow : (2 : ℝ) ^ (-(n : ℤ)) ≤ (n : ℝ) ^ v := by
    calc
      (2 : ℝ) ^ (-(n : ℤ)) = 1 / (2 : ℝ) ^ n := by
        rw [zpow_neg, zpow_natCast, one_div]
      _ ≤ 1 / (n : ℝ) ^ k :=
        one_div_le_one_div_of_le (pow_pos (by positivity) k) hnk
      _ = (n : ℝ) ^ (-(k : ℝ)) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_natCast, one_div]
      _ ≤ (n : ℝ) ^ v :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 hkv
  exact ⟨hn1, hdist_pos, hdist_le.trans h2_le_nrpow⟩

end Papers.arxiv_2503_15789
