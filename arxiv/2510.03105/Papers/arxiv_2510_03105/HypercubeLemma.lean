module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehdi Ghasemi, Murray Marshall, "Lower
   Bound for a Polynomial on a product of hyperellipsoids using geometric programming",
   arXiv:2510.03105, https://arxiv.org/abs/2510.03105. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03105.HyperellipsoidGP

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The Trivial Hypercube Bound and Weighted AM–GM Optimization Lemma

Formalization of the trivial hypercube lower bound and Lemma 4.2 of `arXiv:2510.03105`
(Section 4):

* **Trivial bound on a hypercube**: `trivialBound`
  (`f_{\mathrm{tr},\mathbf{N}} = f(0) - \sum_{\alpha \in \Delta'(f)}
  |f_\alpha| \mathbf{N}^\alpha`), validity `trivialBound_le_eval` on
  `\prod_{i=1}^n [-N_i, N_i]`, and decomposition `trivialBound_eq_deltaSet_sub_neg_diag` into
  `\Delta(f)` and negative diagonal terms.
* **Lemma 4.2 (repaired) and counterexamples**: weighted AM–GM optimization over `(0, \infty)^n`
  for `|\alpha| = d` (`lemma42_part2`) and `|\alpha| < d` (`lemma42_part1`) under the required
  hypotheses `f_\alpha \ne 0` and even `d`, coordinate-zero extensions
  (`lemma42_part2_of_zero_iff`, `lemma42_part1_of_zero_iff`), and compiling counterexamples
  `counterexample_lemma42_part1` and `counterexample_lemma42_part2` when `f_\alpha = 0`.

## Main declarations

* `Papers.arxiv_2510_03105.trivialBound`,
  `Papers.arxiv_2510_03105.trivialBound_le_eval`,
  `Papers.arxiv_2510_03105.trivialBound_eq_deltaSet_sub_neg_diag`.
* `Papers.arxiv_2510_03105.lemma42_part1`,
  `Papers.arxiv_2510_03105.lemma42_part2`,
  `Papers.arxiv_2510_03105.lemma42_part1_of_zero_iff`,
  `Papers.arxiv_2510_03105.lemma42_part2_of_zero_iff`,
  `Papers.arxiv_2510_03105.counterexample_lemma42_part1`,
  `Papers.arxiv_2510_03105.counterexample_lemma42_part2`.

## Source correspondence

Corresponds to `new_short_version3.tex` (`arXiv:2510.03105`,
Section 4, lines 344–360 and 465–491). For Lemma 4.2 (lines 465–477), the formalization
makes the hypothesis `f_\alpha \ne 0` (and standing `Even d`) explicit; see
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2510_03105

open MvPolynomial

section TrivialBound

variable {n : ℕ}

/-- The trivial lower bound on the hypercube `\prod_{i=1}^n [-N_i, N_i]`:
`f_{\mathrm{tr},\mathbf{N}} = f(0) -
\sum_{\alpha \in \Delta'(f)} |f_\alpha| \mathbf{N}^\alpha`. -/
noncomputable def trivialBound (f : MvPolynomial (Fin n) ℝ) (N : Fin n → ℝ) : ℝ :=
  eval 0 f - ∑ α ∈ deltaPrimeSet f, |f.coeff α| * ∏ i : Fin n, N i ^ α i

/-- Definitional formula for `trivialBound`. -/
theorem trivialBound_def (f : MvPolynomial (Fin n) ℝ) (N : Fin n → ℝ) :
    trivialBound f N =
      eval 0 f - ∑ α ∈ deltaPrimeSet f, |f.coeff α| * ∏ i : Fin n, N i ^ α i := rfl

/-- Soundness of the trivial bound: for every `x \in \prod_{i=1}^n [-N_i, N_i]`,
`f_{\mathrm{tr},\mathbf{N}} \le f(x)`. -/
theorem trivialBound_le_eval (f : MvPolynomial (Fin n) ℝ) (N : Fin n → ℝ)
    {x : Fin n → ℝ} (hx : ∀ i : Fin n, x i ∈ Set.Icc (-N i) (N i)) :
    trivialBound f N ≤ eval x f := by
  classical
  have hN_nn : ∀ i : Fin n, 0 ≤ N i := fun i ↦ by linarith [(hx i).1, (hx i).2]
  have habs_le : ∀ i : Fin n, |x i| ≤ N i := fun i ↦ abs_le.mpr (hx i)
  have heval_sum : eval x f = ∑ α ∈ f.support, f.coeff α * ∏ i : Fin n, x i ^ α i := by
    conv_lhs => rw [f.as_sum, map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [eval_monomial, Finsupp.prod_fintype α (fun i e ↦ x i ^ e) (fun _ ↦ pow_zero _)]
  have hsupp0 : ∑ α ∈ f.support.filter (fun α ↦ α = 0),
      f.coeff α * ∏ i : Fin n, x i ^ α i = eval 0 f := by
    have hcoeff0 : f.coeff 0 = eval 0 f := by rw [eval_zero, constantCoeff_eq]
    rw [Finset.sum_eq_single (0 : Fin n →₀ ℕ)]
    · rw [hcoeff0]
      simp
    · intro α hα hne
      exact absurd (Finset.mem_filter.mp hα).2 hne
    · intro h0
      have h0_supp : (0 : Fin n →₀ ℕ) ∉ f.support := fun hs ↦
        h0 (Finset.mem_filter.mpr ⟨hs, rfl⟩)
      rw [Finsupp.notMem_support_iff.mp h0_supp, zero_mul]
  let nzSupp : Finset (Fin n →₀ ℕ) := f.support.filter (fun α ↦ α ≠ 0)
  have hsub : ∀ {α : Fin n →₀ ℕ}, α ∈ deltaPrimeSet f → α ∈ nzSupp := by
    intro α hα
    rw [mem_deltaPrimeSet_iff] at hα
    have hne0 : α ≠ 0 := by
      rintro rfl
      simp at hα
    have hsupp : α ∈ f.support := by
      rw [mem_support_iff]
      intro h0
      apply hα.2
      rw [h0, map_zero, zero_mul]
      exact ⟨0, by simp⟩
    exact Finset.mem_filter.mpr ⟨hsupp, hne0⟩
  have hsum_prime :
      ∑ α ∈ nzSupp.filter (fun α ↦ α ∈ deltaPrimeSet f),
        f.coeff α * ∏ i : Fin n, x i ^ α i =
      ∑ α ∈ deltaPrimeSet f, f.coeff α * ∏ i : Fin n, x i ^ α i := by
    refine Finset.sum_bij (fun α _ ↦ α)
      (fun α hα ↦ (Finset.mem_filter.mp hα).2)
      (fun _ _ _ _ h ↦ h)
      (fun α hα ↦ ⟨α, Finset.mem_filter.mpr ⟨hsub hα, hα⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  let rest : Finset (Fin n →₀ ℕ) := nzSupp.filter (fun α ↦ α ∉ deltaPrimeSet f)
  have hnonneg_rest : 0 ≤ ∑ α ∈ rest, f.coeff α * ∏ i : Fin n, x i ^ α i := by
    refine Finset.sum_nonneg fun α hα ↦ ?_
    rw [Finset.mem_filter, Finset.mem_filter] at hα
    have hpos_norm : 0 < multiIndexNorm α := by
      by_contra hle0
      rw [not_lt, Nat.le_zero, multiIndexNorm_eq_sum, Finset.sum_eq_zero_iff] at hle0
      exact hα.1.2 (Finsupp.ext fun i ↦ hle0 i (Finset.mem_univ i))
    have hsq : IsSquare (C (f.coeff α) * monomial α 1 : MvPolynomial (Fin n) ℝ) := by
      by_contra hnsq
      exact hα.2 (mem_deltaPrimeSet_iff.mpr ⟨hpos_norm, hnsq⟩)
    obtain ⟨h, hh⟩ := hsq
    have hev := congrArg (eval x) hh
    rw [map_mul, map_mul, eval_C, eval_monomial, one_mul,
      Finsupp.prod_fintype α (fun i e ↦ x i ^ e) (fun _ ↦ pow_zero _)] at hev
    rw [hev]
    exact mul_self_nonneg _
  have hbound_prime :
      -∑ α ∈ deltaPrimeSet f, |f.coeff α| * ∏ i : Fin n, N i ^ α i ≤
        ∑ α ∈ deltaPrimeSet f, f.coeff α * ∏ i : Fin n, x i ^ α i := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun α _ ↦ ?_
    have habs_mono : |f.coeff α * ∏ i : Fin n, x i ^ α i| ≤
        |f.coeff α| * ∏ i : Fin n, N i ^ α i := by
      rw [abs_mul, Finset.abs_prod]
      simp_rw [abs_pow]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hprod_le : ∀ s : Finset (Fin n), ∏ i ∈ s, |x i| ^ α i ≤ ∏ i ∈ s, N i ^ α i := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih =>
          rw [Finset.prod_insert hi, Finset.prod_insert hi]
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (habs_le i) _) ih
            (Finset.prod_nonneg fun k _ ↦ pow_nonneg (abs_nonneg _) _)
            (pow_nonneg (hN_nn i) _)
      exact hprod_le Finset.univ
    exact neg_le_of_abs_le habs_mono
  have heval_split : eval x f = eval 0 f +
      (∑ α ∈ deltaPrimeSet f, f.coeff α * ∏ i : Fin n, x i ^ α i +
       ∑ α ∈ rest, f.coeff α * ∏ i : Fin n, x i ^ α i) := by
    rw [heval_sum, ← Finset.sum_filter_add_sum_filter_not f.support (fun α ↦ α = 0), hsupp0]
    change eval 0 f + ∑ α ∈ nzSupp, f.coeff α * ∏ i : Fin n, x i ^ α i = _
    rw [← Finset.sum_filter_add_sum_filter_not nzSupp (fun α ↦ α ∈ deltaPrimeSet f),
      hsum_prime]
  calc trivialBound f N
      = eval 0 f - ∑ α ∈ deltaPrimeSet f, |f.coeff α| * ∏ i : Fin n, N i ^ α i :=
        trivialBound_def f N
    _ ≤ eval 0 f + ∑ α ∈ deltaPrimeSet f, f.coeff α * ∏ i : Fin n, x i ^ α i := by
        linarith [hbound_prime]
    _ ≤ eval 0 f + (∑ α ∈ deltaPrimeSet f, f.coeff α * ∏ i : Fin n, x i ^ α i +
          ∑ α ∈ rest, f.coeff α * ∏ i : Fin n, x i ^ α i) := by
        linarith [hnonneg_rest]
    _ = eval x f := heval_split.symm

/-- Partition formula for `trivialBound` when `d ≥ 2` is even and `f.totalDegree ≤ d`:
`f_{\mathrm{tr},\mathbf{N}} = f(0) - \sum_{\alpha \in \Delta(f)} |f_\alpha| \mathbf{N}^\alpha
- \sum_{f_{d,i} < 0} |f_{d,i}| N_i^d`. -/
theorem trivialBound_eq_deltaSet_sub_neg_diag {d : ℕ} (hd : 2 ≤ d) (hd_even : Even d)
    {f : MvPolynomial (Fin n) ℝ} (hf : f.totalDegree ≤ d) (N : Fin n → ℝ) :
    trivialBound f N =
      eval 0 f - ∑ α ∈ deltaSet d f, |f.coeff α| * ∏ i : Fin n, N i ^ α i -
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ diagCoeff f d i < 0),
          |diagCoeff f d i| * N i ^ d := by
  classical
  have hd_ne : d ≠ 0 := by omega
  rw [trivialBound_def, deltaPrimeSet_eq_deltaSet_union_neg_diag hd hd_even hf,
    Finset.sum_union (disjoint_deltaSet_neg_diag d f),
    Finset.sum_image (fun i _ j _ hij ↦ pureDegIndex_injective hd_ne hij)]
  have hdiag_sum :
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ diagCoeff f d i < 0),
        |f.coeff (pureDegIndex d i)| * ∏ j : Fin n, N j ^ (pureDegIndex d i) j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ diagCoeff f d i < 0),
        |diagCoeff f d i| * N i ^ d := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← diagCoeff_def]
    congr 1
    have hterm : ∀ j : Fin n, N j ^ (pureDegIndex d i) j = if j = i then N i ^ d else 1 := by
      intro j
      rw [pureDegIndex_apply]
      split_ifs with hij hij' hij'
      · rw [hij]
      · exact absurd hij.symm hij'
      · exact absurd hij'.symm hij
      · exact pow_zero _
    rw [Finset.prod_congr rfl fun j _ ↦ hterm j]
    simp
  rw [hdiag_sum]
  ring

end TrivialBound

section Lemma42AndCounterexamples

variable {n : ℕ}

/-- Coordinate-zero weighted AM–GM optimization bound for `|\alpha| = d`: for
`0 < d`, `|\alpha| = d`, `f_\alpha \ne 0`, `z \ge 0` with `z_i = 0 ↔ \alpha_i = 0`, and
`(|f_\alpha| / d)^d \prod_{i=1}^n \alpha_i^{\alpha_i} / z_i^{\alpha_i} = 1`, we have
`|f_\alpha| \le \sum_{i=1}^n z_i`. -/
theorem lemma42_part2_of_zero_iff {d : ℕ} (hd : 0 < d)
    (α : Fin n →₀ ℕ) (hnorm : multiIndexNorm α = d)
    (f : MvPolynomial (Fin n) ℝ) (hfα : f.coeff α ≠ 0)
    (z : Fin n → ℝ) (hz_nn : ∀ i : Fin n, 0 ≤ z i)
    (hz_zero : ∀ i : Fin n, z i = 0 ↔ α i = 0)
    (heq : (|f.coeff α| / (d : ℝ)) ^ d * ∏ i : Fin n, (α i : ℝ) ^ α i / z i ^ α i = 1) :
    |f.coeff α| ≤ ∑ i : Fin n, z i := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hfα_pos : 0 < |f.coeff α| := abs_pos.mpr hfα
  have hc_pos : 0 < |f.coeff α| / (d : ℝ) := div_pos hfα_pos hd_pos
  let w : Fin n → ℝ := fun i ↦
    if α i = 0 then 1 else z i * (d : ℝ) / ((α i : ℝ) * |f.coeff α|)
  have hw_pos : ∀ i : Fin n, 0 < w i := by
    intro i
    dsimp [w]
    split_ifs with hαi
    · exact zero_lt_one
    · have hzi_pos : 0 < z i := lt_of_le_of_ne (hz_nn i) (fun h ↦ hαi ((hz_zero i).mp h.symm))
      have hαi_pos : (0 : ℝ) < (α i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hαi)
      positivity
  have hprod_w : ∏ i : Fin n, w i ^ α i = 1 := by
    have hprod_eq : ∏ i : Fin n, w i ^ α i =
        (∏ i : Fin n, z i ^ α i / (α i : ℝ) ^ α i) / (|f.coeff α| / (d : ℝ)) ^ d := by
      have hsum_α : ∑ i : Fin n, α i = d := by
        rw [← multiIndexNorm_eq_sum]
        exact hnorm
      have hpow_d : (|f.coeff α| / (d : ℝ)) ^ d =
          ∏ i : Fin n, (|f.coeff α| / (d : ℝ)) ^ α i := by
        rw [Finset.prod_pow_eq_pow_sum, hsum_α]
      rw [hpow_d, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp [w]
      split_ifs with hαi
      · simp [hαi]
      · have hzi_pos : 0 < z i := lt_of_le_of_ne (hz_nn i) (fun h ↦ hαi ((hz_zero i).mp h.symm))
        have hαi_pos : (0 : ℝ) < (α i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hαi)
        rw [div_pow, div_pow, mul_pow, mul_pow]
        field_simp [hzi_pos.ne', hαi_pos.ne', hfα_pos.ne', hd_pos.ne']
    have hinv_prod : (∏ i : Fin n, z i ^ α i / (α i : ℝ) ^ α i) *
        (∏ i : Fin n, (α i : ℝ) ^ α i / z i ^ α i) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      by_cases hαi : α i = 0
      · simp [hαi]
      · have hzi_pos : 0 < z i := lt_of_le_of_ne (hz_nn i) (fun h ↦ hαi ((hz_zero i).mp h.symm))
        have hαi_pos : (0 : ℝ) < (α i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hαi)
        field_simp [hzi_pos.ne', hαi_pos.ne']
    have hnum_eq : ∏ i : Fin n, z i ^ α i / (α i : ℝ) ^ α i = (|f.coeff α| / (d : ℝ)) ^ d := by
      have hprod_ne : (∏ i : Fin n, (α i : ℝ) ^ α i / z i ^ α i) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
        by_cases hαi : α i = 0
        · simp [hαi]
        · have hzi_pos : 0 < z i := lt_of_le_of_ne (hz_nn i) (fun h ↦ hαi ((hz_zero i).mp h.symm))
          have hαi_pos : (0 : ℝ) < (α i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hαi)
          positivity
      calc ∏ i : Fin n, z i ^ α i / (α i : ℝ) ^ α i
          = (∏ i : Fin n, z i ^ α i / (α i : ℝ) ^ α i) *
              ((∏ i : Fin n, (α i : ℝ) ^ α i / z i ^ α i) *
                (∏ i : Fin n, (α i : ℝ) ^ α i / z i ^ α i)⁻¹) := by
            rw [mul_inv_cancel₀ hprod_ne, mul_one]
        _ = 1 * (∏ i : Fin n, (α i : ℝ) ^ α i / z i ^ α i)⁻¹ := by
            rw [← mul_assoc, hinv_prod]
        _ = (|f.coeff α| / (d : ℝ)) ^ d := by
            rw [one_mul, inv_eq_of_mul_eq_one_left heq]
    rw [hprod_eq, hnum_eq, div_self (pow_pos hc_pos d).ne']
  have hlog_ineq : ∀ i : Fin n, (α i : ℝ) * Real.log (w i) ≤ (α i : ℝ) * w i - (α i : ℝ) := by
    intro i
    have h1 : Real.log (w i) ≤ w i - 1 := Real.log_le_sub_one_of_pos (hw_pos i)
    have h2 : (α i : ℝ) * Real.log (w i) ≤ (α i : ℝ) * (w i - 1) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    linarith
  have hsum_log : ∑ i : Fin n, (α i : ℝ) * Real.log (w i) = 0 := by
    have hterm : ∀ i : Fin n, (α i : ℝ) * Real.log (w i) = Real.log (w i ^ α i) :=
      fun i ↦ (Real.log_pow (w i) (α i)).symm
    rw [Finset.sum_congr rfl (fun i _ ↦ hterm i),
      ← Real.log_prod (f := fun i ↦ w i ^ α i) (fun i _ ↦ (pow_pos (hw_pos i) _).ne'),
      hprod_w, Real.log_one]
  have hsum_rhs : ∑ i : Fin n, ((α i : ℝ) * w i - (α i : ℝ)) =
      ((d : ℝ) / |f.coeff α|) * (∑ i : Fin n, z i) - (d : ℝ) := by
    rw [Finset.sum_sub_distrib]
    have hsum_alpha : (∑ i : Fin n, (α i : ℝ)) = (d : ℝ) := by
      have h1 : ∑ i : Fin n, α i = d := by
        rw [← multiIndexNorm_eq_sum]
        exact hnorm
      exact_mod_cast h1
    have hsum_aw : ∑ i : Fin n, (α i : ℝ) * w i =
        ((d : ℝ) / |f.coeff α|) * (∑ i : Fin n, z i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [w]
      split_ifs with hαi
      · have hzi : z i = 0 := (hz_zero i).mpr hαi
        simp [hαi, hzi]
      · have hαi_pos : (0 : ℝ) < (α i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hαi)
        field_simp [hαi_pos.ne', hfα_pos.ne']
    rw [hsum_aw, hsum_alpha]
  have hle0 : (0 : ℝ) ≤ ((d : ℝ) / |f.coeff α|) * (∑ i : Fin n, z i) - (d : ℝ) := by
    calc (0 : ℝ) = ∑ i : Fin n, (α i : ℝ) * Real.log (w i) := hsum_log.symm
      _ ≤ ∑ i : Fin n, ((α i : ℝ) * w i - (α i : ℝ)) := Finset.sum_le_sum (fun i _ ↦ hlog_ineq i)
      _ = ((d : ℝ) / |f.coeff α|) * (∑ i : Fin n, z i) - (d : ℝ) := hsum_rhs
  have hd_le : (d : ℝ) ≤ ((d : ℝ) / |f.coeff α|) * (∑ i : Fin n, z i) := sub_nonneg.mp hle0
  have hmul_le := mul_le_mul_of_nonneg_left hd_le hc_pos.le
  have hleft : (|f.coeff α| / (d : ℝ)) * (d : ℝ) = |f.coeff α| := div_mul_cancel₀ _ hd_pos.ne'
  have hright : (|f.coeff α| / (d : ℝ)) * (((d : ℝ) / |f.coeff α|) * (∑ i : Fin n, z i)) =
      ∑ i : Fin n, z i := by
    field_simp [hd_pos.ne', hfα_pos.ne']
  linarith

private noncomputable def snocFinsupp (α : Fin n →₀ ℕ) (k : ℕ) : Fin (n + 1) →₀ ℕ :=
  Finsupp.onFinset Finset.univ (Fin.snoc α k) (fun _ _ ↦ Finset.mem_univ _)

/-- Coordinate-zero weighted AM–GM optimization bound for `|\alpha| < d`: for
even `d`, `|\alpha| < d`, `f_\alpha \ne 0`, and `z \ge 0` with `z_i = 0 ↔ \alpha_i = 0`, we have
`|f_\alpha| \le \sum_{i=1}^n z_i + (d - |\alpha|) \left[\left(\frac{f_\alpha}{d}\right)^d
\prod_{i=1}^n \frac{\alpha_i^{\alpha_i}}{z_i^{\alpha_i}}\right]^{1/(d - |\alpha|)}`. -/
theorem lemma42_part1_of_zero_iff {d : ℕ} (hd_even : Even d)
    (α : Fin n →₀ ℕ) (hlt : multiIndexNorm α < d)
    (f : MvPolynomial (Fin n) ℝ) (hfα : f.coeff α ≠ 0)
    (z : Fin n → ℝ) (hz_nn : ∀ i : Fin n, 0 ≤ z i)
    (hz_zero : ∀ i : Fin n, z i = 0 ↔ α i = 0) :
    |f.coeff α| ≤ ∑ i : Fin n, z i +
      ((d - multiIndexNorm α : ℕ) : ℝ) *
        ((f.coeff α / (d : ℝ)) ^ d * ∏ i : Fin n, (α i : ℝ) ^ α i / z i ^ α i) ^
          (1 / ((d - multiIndexNorm α : ℕ) : ℝ)) := by
  have hd_pos_nat : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos_nat
  have hfα_pos : 0 < |f.coeff α| := abs_pos.mpr hfα
  let k : ℕ := d - multiIndexNorm α
  have hk_pos : 0 < k := by omega
  have hk_rpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  let base : ℝ := (f.coeff α / (d : ℝ)) ^ d * ∏ i : Fin n, (α i : ℝ) ^ α i / z i ^ α i
  have hbase_pos : 0 < base := by
    refine mul_pos ?_ (Finset.prod_pos fun i _ ↦ ?_)
    · rw [div_pow, ← Even.pow_abs hd_even]
      positivity
    · by_cases hαi : α i = 0
      · simp [hαi]
      · have hzi_pos : 0 < z i := lt_of_le_of_ne (hz_nn i) (fun h ↦ hαi ((hz_zero i).mp h.symm))
        have hαi_pos : (0 : ℝ) < (α i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hαi)
        positivity
  let z_last : ℝ := (k : ℝ) * base ^ (1 / (k : ℝ))
  have hz_last_pos : 0 < z_last := mul_pos hk_rpos (Real.rpow_pos_of_pos hbase_pos _)
  let α' : Fin (n + 1) →₀ ℕ := snocFinsupp α k
  let z' : Fin (n + 1) → ℝ := Fin.snoc z z_last
  let f' : MvPolynomial (Fin (n + 1)) ℝ := monomial α' (f.coeff α)
  have hf'α' : f'.coeff α' = f.coeff α := by simp [f']
  have hα'cast : ∀ i : Fin n, α' (Fin.castSucc i) = α i := fun i ↦ by simp [α', snocFinsupp]
  have hα'last : α' (Fin.last n) = k := by simp [α', snocFinsupp]
  have hz'cast : ∀ i : Fin n, z' (Fin.castSucc i) = z i := fun i ↦ by simp [z']
  have hz'last : z' (Fin.last n) = z_last := by simp [z']
  have hnorm' : multiIndexNorm α' = d := by
    rw [multiIndexNorm_eq_sum, Fin.sum_univ_castSucc]
    simp_rw [hα'cast, hα'last, ← multiIndexNorm_eq_sum]
    omega
  have hz'_nn : ∀ j : Fin (n + 1), 0 ≤ z' j := by
    intro j
    induction j using Fin.lastCases with
    | last => rw [hz'last]; exact hz_last_pos.le
    | cast i => rw [hz'cast]; exact hz_nn i
  have hz'_zero : ∀ j : Fin (n + 1), z' j = 0 ↔ α' j = 0 := by
    intro j
    induction j using Fin.lastCases with
    | last =>
      rw [hz'last, hα'last]
      exact ⟨fun h ↦ absurd h hz_last_pos.ne', fun h ↦ absurd h hk_pos.ne'⟩
    | cast i =>
      rw [hz'cast, hα'cast]
      exact hz_zero i
  have heq' : (|f'.coeff α'| / (d : ℝ)) ^ d *
      ∏ j : Fin (n + 1), (α' j : ℝ) ^ α' j / z' j ^ α' j = 1 := by
    rw [hf'α', Fin.prod_univ_castSucc]
    simp_rw [hα'cast, hz'cast, hα'last, hz'last]
    have hpow_abs : (|f.coeff α| / (d : ℝ)) ^ d = (f.coeff α / (d : ℝ)) ^ d := by
      rw [div_pow, div_pow, Even.pow_abs hd_even]
    have hlast_eq : (k : ℝ) ^ k / z_last ^ k = base⁻¹ := by
      have hdiv : z_last / (k : ℝ) = base ^ (1 / (k : ℝ)) := by
        dsimp [z_last]
        field_simp [hk_rpos.ne']
      have hpow : z_last ^ k / (k : ℝ) ^ k = base := by
        rw [← div_pow, hdiv, ← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le,
          one_div_mul_cancel hk_rpos.ne', Real.rpow_one]
      rw [← inv_div, hpow]
    rw [hpow_abs, hlast_eq, ← mul_assoc]
    change base * base⁻¹ = 1
    exact mul_inv_cancel₀ hbase_pos.ne'
  have hle := lemma42_part2_of_zero_iff hd_pos_nat α' hnorm' f'
    (hf'α' ▸ hfα) z' hz'_nn hz'_zero heq'
  rw [hf'α', Fin.sum_univ_castSucc] at hle
  simp_rw [hz'cast, hz'last] at hle
  exact hle

/-- Weighted AM–GM equality-constrained minimum: for `0 < d`, `\alpha_i > 0`, `|\alpha| = d`,
and `f_\alpha \ne 0`, the minimum of `\sum_{i=1}^n z_i` over `z \in (0,\infty)^n` subject to
`(|f_\alpha| / d)^d \prod_{i=1}^n \alpha_i^{\alpha_i} / z_i^{\alpha_i} = 1`
is `|f_\alpha|`, attained at `z_i = \alpha_i |f_\alpha| / d`. -/
theorem lemma42_part2 {d : ℕ} (hd : 0 < d) (α : Fin n →₀ ℕ)
    (hα_pos : ∀ i : Fin n, 0 < α i) (hnorm : multiIndexNorm α = d)
    (f : MvPolynomial (Fin n) ℝ) (hfα : f.coeff α ≠ 0) :
    let z_star : Fin n → ℝ := fun i ↦ (α i : ℝ) * |f.coeff α| / (d : ℝ)
    (∀ i : Fin n, 0 < z_star i) ∧
    ((|f.coeff α| / (d : ℝ)) ^ d * ∏ i : Fin n, (α i : ℝ) ^ α i / z_star i ^ α i = 1) ∧
    (∑ i : Fin n, z_star i = |f.coeff α|) ∧
    (∀ z : Fin n → ℝ, (∀ i : Fin n, 0 < z i) →
      (|f.coeff α| / (d : ℝ)) ^ d * ∏ i : Fin n, (α i : ℝ) ^ α i / z i ^ α i = 1 →
      |f.coeff α| ≤ ∑ i : Fin n, z i) := by
  intro z_star
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hfα_pos : 0 < |f.coeff α| := abs_pos.mpr hfα
  have hz_star_pos : ∀ i : Fin n, 0 < z_star i := fun i ↦ by
    have hαi_pos : (0 : ℝ) < (α i : ℝ) := Nat.cast_pos.mpr (hα_pos i)
    positivity
  refine ⟨hz_star_pos, ?_, ?_, fun z hz_pos heq ↦ ?_⟩
  · have hsum_α : ∑ i : Fin n, α i = d := by
      rw [← multiIndexNorm_eq_sum]
      exact hnorm
    have hprod_term : ∀ i : Fin n, (α i : ℝ) ^ α i / z_star i ^ α i =
        ((d : ℝ) / |f.coeff α|) ^ α i := by
      intro i
      have hαi_pos : (0 : ℝ) < (α i : ℝ) := Nat.cast_pos.mpr (hα_pos i)
      dsimp [z_star]
      rw [div_pow, div_pow, mul_pow]
      field_simp [hαi_pos.ne', hfα_pos.ne', hd_pos.ne']
    rw [Finset.prod_congr rfl (fun i _ ↦ hprod_term i), Finset.prod_pow_eq_pow_sum, hsum_α,
      ← mul_pow]
    have h1 : (|f.coeff α| / (d : ℝ)) * ((d : ℝ) / |f.coeff α|) = 1 := by
      field_simp [hd_pos.ne', hfα_pos.ne']
    rw [h1, one_pow]
  · have hsum_α : (∑ i : Fin n, (α i : ℝ)) = (d : ℝ) := by
      have h1 : ∑ i : Fin n, α i = d := by
        rw [← multiIndexNorm_eq_sum]
        exact hnorm
      exact_mod_cast h1
    calc ∑ i : Fin n, z_star i
        = ∑ i : Fin n, (α i : ℝ) * (|f.coeff α| / (d : ℝ)) :=
          Finset.sum_congr rfl fun i _ ↦ by dsimp [z_star]; ring
      _ = (∑ i : Fin n, (α i : ℝ)) * (|f.coeff α| / (d : ℝ)) := by rw [← Finset.sum_mul]
      _ = (d : ℝ) * (|f.coeff α| / (d : ℝ)) := by rw [hsum_α]
      _ = |f.coeff α| := mul_div_cancel₀ _ hd_pos.ne'
  · exact lemma42_part2_of_zero_iff hd α hnorm f hfα z (fun i ↦ (hz_pos i).le)
      (fun i ↦ ⟨fun h ↦ absurd h (hz_pos i).ne', fun h ↦ absurd h (hα_pos i).ne'⟩) heq

/-- Weighted AM–GM unconstrained minimum on `(0,\infty)^n`: for even `d`, `\alpha_i > 0`,
`|\alpha| < d`, and `f_\alpha \ne 0`, the minimum of
`\sum_{i=1}^n z_i + (d - |\alpha|) \left[\left(\frac{f_\alpha}{d}\right)^d
\prod_{i=1}^n \frac{\alpha_i^{\alpha_i}}{z_i^{\alpha_i}}\right]^{1/(d - |\alpha|)}`
on `(0,\infty)^n` is `|f_\alpha|`, attained at `z_i = \alpha_i |f_\alpha| / d`. -/
theorem lemma42_part1 {d : ℕ} (hd_even : Even d) (α : Fin n →₀ ℕ)
    (hα_pos : ∀ i : Fin n, 0 < α i) (hlt : multiIndexNorm α < d)
    (f : MvPolynomial (Fin n) ℝ) (hfα : f.coeff α ≠ 0) :
    let z_star : Fin n → ℝ := fun i ↦ (α i : ℝ) * |f.coeff α| / (d : ℝ)
    (∀ i : Fin n, 0 < z_star i) ∧
    (∑ i : Fin n, z_star i +
      ((d - multiIndexNorm α : ℕ) : ℝ) *
        ((f.coeff α / (d : ℝ)) ^ d * ∏ i : Fin n, (α i : ℝ) ^ α i / z_star i ^ α i) ^
          (1 / ((d - multiIndexNorm α : ℕ) : ℝ)) = |f.coeff α|) ∧
    (∀ z : Fin n → ℝ, (∀ i : Fin n, 0 < z i) →
      |f.coeff α| ≤ ∑ i : Fin n, z i +
        ((d - multiIndexNorm α : ℕ) : ℝ) *
          ((f.coeff α / (d : ℝ)) ^ d * ∏ i : Fin n, (α i : ℝ) ^ α i / z i ^ α i) ^
            (1 / ((d - multiIndexNorm α : ℕ) : ℝ))) := by
  intro z_star
  have hd_pos_nat : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos_nat
  have hfα_pos : 0 < |f.coeff α| := abs_pos.mpr hfα
  have hz_star_pos : ∀ i : Fin n, 0 < z_star i := fun i ↦ by
    have hαi_pos : (0 : ℝ) < (α i : ℝ) := Nat.cast_pos.mpr (hα_pos i)
    positivity
  refine ⟨hz_star_pos, ?_, fun z hz_pos ↦ ?_⟩
  · have hsum_α : ∑ i : Fin n, α i = multiIndexNorm α := (multiIndexNorm_eq_sum α).symm
    have hsum_α_real : (∑ i : Fin n, (α i : ℝ)) = (multiIndexNorm α : ℝ) := by
      exact_mod_cast hsum_α
    have hsum_z : ∑ i : Fin n, z_star i = (multiIndexNorm α : ℝ) * (|f.coeff α| / (d : ℝ)) := by
      calc ∑ i : Fin n, z_star i
          = ∑ i : Fin n, (α i : ℝ) * (|f.coeff α| / (d : ℝ)) :=
            Finset.sum_congr rfl fun i _ ↦ by dsimp [z_star]; ring
        _ = (∑ i : Fin n, (α i : ℝ)) * (|f.coeff α| / (d : ℝ)) := by rw [← Finset.sum_mul]
        _ = (multiIndexNorm α : ℝ) * (|f.coeff α| / (d : ℝ)) := by rw [hsum_α_real]
    have hprod_term : ∀ i : Fin n, (α i : ℝ) ^ α i / z_star i ^ α i =
        ((d : ℝ) / |f.coeff α|) ^ α i := by
      intro i
      have hαi_pos : (0 : ℝ) < (α i : ℝ) := Nat.cast_pos.mpr (hα_pos i)
      dsimp [z_star]
      rw [div_pow, div_pow, mul_pow]
      field_simp [hαi_pos.ne', hfα_pos.ne', hd_pos.ne']
    have hpow_abs : (f.coeff α / (d : ℝ)) ^ d = (|f.coeff α| / (d : ℝ)) ^ d := by
      rw [div_pow, div_pow, Even.pow_abs hd_even]
    let k : ℕ := d - multiIndexNorm α
    have hk_pos : 0 < k := by omega
    have hk_rpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hbase_eq : (f.coeff α / (d : ℝ)) ^ d * ∏ i : Fin n, (α i : ℝ) ^ α i / z_star i ^ α i =
        (|f.coeff α| / (d : ℝ)) ^ k := by
      rw [hpow_abs, Finset.prod_congr rfl (fun i _ ↦ hprod_term i),
        Finset.prod_pow_eq_pow_sum, hsum_α]
      have hd_split : d = multiIndexNorm α + k := by omega
      have hinv : ((d : ℝ) / |f.coeff α|) ^ multiIndexNorm α =
          ((|f.coeff α| / (d : ℝ)) ^ multiIndexNorm α)⁻¹ := by
        rw [← inv_pow, inv_div]
      rw [hinv, hd_split, pow_add]
      have hne0 : (|f.coeff α| / ((multiIndexNorm α + k : ℕ) : ℝ)) ^ multiIndexNorm α ≠ 0 := by
        have hpos_sum : (0 : ℝ) < ((multiIndexNorm α + k : ℕ) : ℝ) := by positivity
        exact pow_ne_zero _ (div_pos hfα_pos hpos_sum).ne'
      field_simp [hne0]
    have hrpow_eq : ((|f.coeff α| / (d : ℝ)) ^ k) ^ (1 / (k : ℝ)) = |f.coeff α| / (d : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hfα_pos hd_pos).le,
        mul_one_div_cancel hk_rpos.ne', Real.rpow_one]
    change ∑ i : Fin n, z_star i +
      (k : ℝ) * ((f.coeff α / (d : ℝ)) ^ d * ∏ i : Fin n, (α i : ℝ) ^ α i / z_star i ^ α i) ^
        (1 / (k : ℝ)) = |f.coeff α|
    rw [hsum_z, hbase_eq, hrpow_eq]
    have hdk : (multiIndexNorm α : ℝ) + (k : ℝ) = (d : ℝ) := by
      exact_mod_cast (by omega : multiIndexNorm α + k = d)
    calc (multiIndexNorm α : ℝ) * (|f.coeff α| / (d : ℝ)) + (k : ℝ) * (|f.coeff α| / (d : ℝ))
        = ((multiIndexNorm α : ℝ) + (k : ℝ)) * (|f.coeff α| / (d : ℝ)) := by ring
      _ = (d : ℝ) * (|f.coeff α| / (d : ℝ)) := by rw [hdk]
      _ = |f.coeff α| := mul_div_cancel₀ _ hd_pos.ne'
  · exact lemma42_part1_of_zero_iff hd_even α hlt f hfα z (fun i ↦ (hz_pos i).le)
      (fun i ↦ ⟨fun h ↦ absurd h (hz_pos i).ne', fun h ↦ absurd h (hα_pos i).ne'⟩)

/-- Counterexample showing necessity of `f_\alpha \ne 0` in the `|\alpha| < d` weighted AM–GM
attainment statement: for `n = 2`, `d = 4` (even, with `f.totalDegree \le d`),
`f = X 0 ^ 4 + X 1 ^ 4`, and `\alpha = (1, 1)` (`\alpha_i > 0`, `|\alpha| = 2 < 4`), no point
`z \in (0,\infty)^2` attains `|f_\alpha| = 0`. -/
theorem counterexample_lemma42_part1 :
    ∃ (n d : ℕ) (f : MvPolynomial (Fin n) ℝ) (α : Fin n →₀ ℕ),
      2 ≤ d ∧ Even d ∧ f.totalDegree ≤ d ∧
      (∀ i : Fin n, 0 < α i) ∧ multiIndexNorm α < d ∧
      ¬ ∃ z : Fin n → ℝ, (∀ i : Fin n, 0 < z i) ∧
        ∑ i : Fin n, z i +
          ((d - multiIndexNorm α : ℕ) : ℝ) *
            ((f.coeff α / (d : ℝ)) ^ d * ∏ i : Fin n, (α i : ℝ) ^ α i / z i ^ α i) ^
              (1 / ((d - multiIndexNorm α : ℕ) : ℝ)) = |f.coeff α| := by
  let f : MvPolynomial (Fin 2) ℝ := X 0 ^ 4 + X 1 ^ 4
  let α : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hα0 : α 0 = 1 := by simp [α]
  have hα1 : α 1 = 1 := by simp [α]
  have hα_pos : ∀ i : Fin 2, 0 < α i := fun i ↦ by fin_cases i <;> simp [α]
  have hnorm : multiIndexNorm α = 2 := by
    rw [multiIndexNorm_eq_sum, Fin.sum_univ_two, hα0, hα1]
  have hdeg : f.totalDegree ≤ 4 := by
    dsimp [f]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_pow _ 4).trans (by simp)
    · exact (totalDegree_pow _ 4).trans (by simp)
  have hf_eq : f = monomial (Finsupp.single 0 4) 1 + monomial (Finsupp.single 1 4) 1 := by
    simp only [f, ← X_pow_eq_monomial]
  have hfα : f.coeff α = 0 := by
    have h0 : Finsupp.single (0 : Fin 2) 4 ≠ α := fun h ↦ by
      have := DFunLike.congr_fun h 0
      simp [α] at this
    have h1 : Finsupp.single (1 : Fin 2) 4 ≠ α := fun h ↦ by
      have := DFunLike.congr_fun h 1
      simp [α] at this
    simp [hf_eq, h0, h1]
  refine ⟨2, 4, f, α, by decide, ⟨2, rfl⟩, hdeg, hα_pos, by omega, ?_⟩
  rintro ⟨z, hz_pos, heq⟩
  rw [hfα, hnorm, abs_zero, zero_div, zero_pow (by decide), zero_mul,
    Real.zero_rpow (by norm_num), mul_zero, add_zero, Fin.sum_univ_two] at heq
  linarith [hz_pos 0, hz_pos 1]

/-- Counterexample showing necessity of `f_\alpha \ne 0` in the `|\alpha| = d` weighted AM–GM
constraint-feasibility statement: for `n = 2`, `d = 2` (even, with `f.totalDegree \le d`),
`f = X 0 ^ 2 + X 1 ^ 2`, and `\alpha = (1, 1)` (`\alpha_i > 0`, `|\alpha| = 2 = d`), the
constraint set
`\{ z \in (0,\infty)^2 : (|f_\alpha|/d)^d \prod \alpha_i^{\alpha_i}/z_i^{\alpha_i} = 1 \}`
is empty. -/
theorem counterexample_lemma42_part2 :
    ∃ (n d : ℕ) (f : MvPolynomial (Fin n) ℝ) (α : Fin n →₀ ℕ),
      2 ≤ d ∧ Even d ∧ f.totalDegree ≤ d ∧
      (∀ i : Fin n, 0 < α i) ∧ multiIndexNorm α = d ∧
      ¬ ∃ z : Fin n → ℝ, (∀ i : Fin n, 0 < z i) ∧
        (|f.coeff α| / (d : ℝ)) ^ d * ∏ i : Fin n, (α i : ℝ) ^ α i / z i ^ α i = 1 := by
  let f : MvPolynomial (Fin 2) ℝ := X 0 ^ 2 + X 1 ^ 2
  let α : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hα0 : α 0 = 1 := by simp [α]
  have hα1 : α 1 = 1 := by simp [α]
  have hα_pos : ∀ i : Fin 2, 0 < α i := fun i ↦ by fin_cases i <;> simp [α]
  have hnorm : multiIndexNorm α = 2 := by
    rw [multiIndexNorm_eq_sum, Fin.sum_univ_two, hα0, hα1]
  have hdeg : f.totalDegree ≤ 2 := by
    dsimp [f]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_pow _ 2).trans (by simp)
    · exact (totalDegree_pow _ 2).trans (by simp)
  have hf_eq : f = monomial (Finsupp.single 0 2) 1 + monomial (Finsupp.single 1 2) 1 := by
    simp only [f, ← X_pow_eq_monomial]
  have hfα : f.coeff α = 0 := by
    have h0 : Finsupp.single (0 : Fin 2) 2 ≠ α := fun h ↦ by
      have := DFunLike.congr_fun h 0
      simp [α] at this
    have h1 : Finsupp.single (1 : Fin 2) 2 ≠ α := fun h ↦ by
      have := DFunLike.congr_fun h 1
      simp [α] at this
    simp [hf_eq, h0, h1]
  refine ⟨2, 2, f, α, by decide, ⟨1, rfl⟩, hdeg, hα_pos, hnorm, ?_⟩
  rintro ⟨z, _, heq⟩
  rw [hfα, abs_zero, zero_div, zero_pow (by decide), zero_mul] at heq
  exact zero_ne_one heq

end Lemma42AndCounterexamples

end Papers.arxiv_2510_03105
