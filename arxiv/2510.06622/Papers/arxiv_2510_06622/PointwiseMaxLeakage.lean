module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ni Ding, Farhad Farokhi, Tao Guo, Yinfei
   Xu, Xiang Zhang, "$α$-leakage Interpretation of Rényi Capacity", arXiv:2510.06622 (v1),
   https://arxiv.org/abs/2510.06622v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06622.ElementaryLeakage
public import Papers.arxiv_2510_06622.CapacityBA
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Pointwise Maximal Leakage, Refutation of Proposition 1, and Remarks 1–2

This module formalizes the remaining claims of Section II-C of Ding, Farokhi, Guo, Xu, and Zhang,
*"$\alpha$-leakage Interpretation of Rényi Capacity"* (`arXiv:2510.06622v1`):

* Standing-hypothesis non-vacuity and refutation of Proposition 1 (`prop:PML`) for every finite
  order $\alpha \in [0, \infty)$ under all standing hypotheses (finite alphabets, full-support
  prior, positive-probability output realization).
* Exact characterization of $\sup_{P_{U|X}} \mathcal{L}_\alpha(U \to y)$ across all
  $\alpha \in [0, \infty]$:
  - $D_\infty(P_{X|Y=y} \| P_X)$ at $\alpha = \infty$ (attained by a finite split attribute),
  - $\frac{\alpha}{\alpha - 1} D_\infty(P_{X|Y=y} \| P_X)$ for $\alpha \in (1, \infty)$
    (tight upper bound approached arbitrarily closely by split attributes),
  - can be unbounded above over finite attribute alphabets for every $\alpha \in [0, 1]$.
* Remark 1: non-negativity of $\mathcal{L}_0(U \to y)$, strict negativity witnesses for
  $\mathcal{L}_\alpha(U \to y)$ ($\alpha > 0$) and $\mathcal{L}_\infty(U \to y)$, and
  zero-leakage attainment via trivial attributes.
* Remark 2: disproof of the literal inequality
  $I_\alpha^{\mathrm{A}}(P_U; P_{Y|U}) \le I_\alpha^{\mathrm{S}}(P_X; P_{Y|X})$ for all
  $\alpha \in (0, 1)$ and at $\alpha = 2$, together with the valid sharp inequalities at
  $\alpha = 1$, input-side data processing for Sibson mutual information, and the universal
  Rényi capacity bound $I_\alpha^{\mathrm{A}}(P_U; P_{Y|U}) \le C_\alpha(P_{Y|X})$ for all
  $\alpha > 0$.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2510_06622

variable {X Y U : Type*}

/-! ### Private auxiliary lemmas for pure channels, skewed priors, and split attributes -/

private lemma channelOutputPMF_pure [Finite X] (p : PMF X) :
    channelOutputPMF p PMF.pure = p := by
  have : Fintype X := Fintype.ofFinite X
  ext y
  rw [channelOutputPMF_apply_fintype, Finset.sum_eq_single y]
  · simp
  · intro x _ hxy; simp [PMF.pure_apply, Ne.symm hxy]
  · intro hy; exact absurd (Finset.mem_univ y) hy

private lemma channelOutputPMF_pure_left [Finite X] (x₀ : X) (W : DiscreteChannel X Y) :
    channelOutputPMF (PMF.pure x₀) W = W x₀ := by
  have : Fintype X := Fintype.ofFinite X
  ext y
  rw [channelOutputPMF_apply_fintype, Finset.sum_eq_single x₀]
  · simp
  · intro x _ hne; simp [PMF.pure_apply, hne]
  · intro hx; exact absurd (Finset.mem_univ x₀) hx

private lemma posteriorPMF_pure_of_ne_zero [Fintype X] {p : PMF X} {y : X} (hy : p y ≠ 0) :
    posteriorPMF p PMF.pure y = PMF.pure y := by
  have hy_out : channelOutputPMF p PMF.pure y ≠ 0 := by rwa [channelOutputPMF_pure]
  ext x
  rw [posteriorPMF_apply_of_ne_zero hy_out, channelOutputPMF_pure]
  by_cases hxy : x = y
  · subst hxy; simp [ENNReal.div_self hy (p.apply_ne_top x)]
  · simp [PMF.pure_apply, hxy, Ne.symm hxy]

private lemma attrChannel_pure_of_full_support [Fintype X] {p : PMF X} (hp : ∀ x, p x ≠ 0)
    (W : DiscreteChannel X Y) :
    attrChannel p W PMF.pure = W := by
  funext u
  rw [attrChannel_apply, posteriorPMF_pure_of_ne_zero (hp u), channelOutputPMF_pure_left]

private lemma suppFinset_pure [Fintype X] (x₀ : X) : suppFinset (PMF.pure x₀) = {x₀} := by
  ext x
  rw [mem_suppFinset_iff_ne_zero, PMF.pure_apply, Finset.mem_singleton]
  simp

private lemma pmfRenyiEntropyReal_pure [Fintype X] (α : ℝ) (x₀ : X) :
    pmfRenyiEntropyReal α (PMF.pure x₀) = 0 := by
  rw [pmfRenyiEntropyReal_def]
  split_ifs with h1
  · rw [pmfShannonEntropyReal_def, Finset.sum_eq_single x₀]
    · simp [Real.negMulLog]
    · intro x _ hne; simp [PMF.pure_apply, hne, Real.negMulLog]
    · intro hx; exact absurd (Finset.mem_univ x₀) hx
  · rw [escortPartition_eq_sum_suppFinset, suppFinset_pure, Finset.sum_singleton]; simp

private lemma pmfRenyiDiv_pure_left [Fintype X] {α : ℝ} (hα : 0 ≤ α) {p : PMF X} {x₀ : X}
    (hx₀ : p x₀ ≠ 0) :
    pmfRenyiDiv α (PMF.pure x₀) p = -Real.log (p x₀).toReal := by
  have hp_pos : 0 < (p x₀).toReal := ENNReal.toReal_pos hx₀ (p.apply_ne_top x₀)
  by_cases h0 : α = 0
  · subst h0; rw [pmfRenyiDiv_zero, suppFinset_pure, Finset.sum_singleton]
  by_cases h1 : α = 1
  · subst h1
    rw [pmfRenyiDiv_one, discreteKLDiv_eq_sum, Finset.sum_eq_single x₀]
    · simp [Real.log_inv]
    · intro x _ hne; simp [PMF.pure_apply, hne]
    · intro hx; exact absurd (Finset.mem_univ x₀) hx
  · rw [pmfRenyiDiv_of_ne h0 h1, suppFinset_pure, Finset.sum_singleton]
    simp only [PMF.pure_apply_self, ENNReal.toReal_one, Real.one_rpow, one_mul,
      Real.log_rpow hp_pos]
    have hne : α - 1 ≠ 0 := sub_ne_zero.2 h1
    rw [show 1 - α = -(α - 1) by ring, ← mul_assoc, mul_neg, inv_mul_cancel₀ hne, neg_one_mul]

private lemma pmfRenyiEntropyReal_nonneg [Fintype X] {α : ℝ} (hα : 0 ≤ α) (p : PMF X) :
    0 ≤ pmfRenyiEntropyReal α p := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · rw [pmfRenyiEntropyReal_zero]
    exact Real.log_nonneg (by exact_mod_cast (suppFinset_nonempty p).card_pos)
  · by_cases h1 : α = 1
    · subst h1; rw [pmfRenyiEntropyReal_one]; exact pmfShannonEntropyReal_nonneg p
    · rw [pmfRenyiEntropyReal_of_ne hα_pos.ne' h1]
      have hZ_pos : 0 < ∑ x : X, (p x).toReal ^ α := by
        simpa [escortPartition_of_ne_zero hα_pos.ne'] using escortPartition_pos α p
      have hle1 : ∀ x : X, (p x).toReal ≤ 1 := fun x ↦ by
        have h := Finset.single_le_sum (f := fun y : X ↦ (p y).toReal)
          (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ x)
        rwa [sum_toReal_pmf] at h
      rcases lt_or_gt_of_ne h1 with hlt | hgt
      · have hsum : 1 ≤ ∑ x : X, (p x).toReal ^ α := by
          rw [← sum_toReal_pmf p]
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rcases eq_or_lt_of_le (toReal_pmf_nonneg p x) with h0 | hpos
          · rw [← h0, Real.zero_rpow hα_pos.ne']
          · simpa using Real.rpow_le_rpow_of_exponent_ge hpos (hle1 x) hlt.le
        exact mul_nonneg (inv_nonneg.2 (sub_nonneg.2 hlt.le)) (Real.log_nonneg hsum)
      · have hsum : ∑ x : X, (p x).toReal ^ α ≤ 1 := by
          rw [← sum_toReal_pmf p]
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rcases eq_or_lt_of_le (toReal_pmf_nonneg p x) with h0 | hpos
          · rw [← h0, Real.zero_rpow hα_pos.ne']
          · simpa using Real.rpow_le_rpow_of_exponent_ge hpos (hle1 x) hgt.le
        exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 (sub_nonpos.2 hgt.le))
          (Real.log_nonpos hZ_pos.le hsum)

private lemma pmfRenyiEntropyReal_le_log_card [Fintype X] {α : ℝ} (hα : 0 ≤ α) (p : PMF X) :
    pmfRenyiEntropyReal α p ≤ Real.log (Fintype.card X) := by
  have : Nonempty X := p.support_nonempty.nonempty
  have hcard_pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  have hunif : ∀ x : X, (PMF.uniformFintype X x).toReal = (Fintype.card X : ℝ)⁻¹ := fun x ↦ by
    simp [PMF.uniformFintype_apply]
  have hsupp : p.support ⊆ (PMF.uniformFintype X).support := fun x _ ↦ by
    rw [PMF.mem_support_iff, PMF.uniformFintype_apply]; simp
  have hdiv : pmfRenyiDiv α p (PMF.uniformFintype X) =
      Real.log (Fintype.card X) - pmfRenyiEntropyReal α p := by
    by_cases h0 : α = 0
    · subst h0
      have hsc_pos : (0 : ℝ) < (suppFinset p).card :=
        Nat.cast_pos.2 (suppFinset_nonempty p).card_pos
      rw [pmfRenyiDiv_zero, pmfRenyiEntropyReal_zero]
      simp_rw [hunif, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv,
        Real.log_div hsc_pos.ne' hcard_pos.ne']
      ring
    by_cases h1 : α = 1
    · subst h1
      rw [pmfRenyiDiv_one, pmfRenyiEntropyReal_one, discreteKLDiv_eq_sum, pmfShannonEntropyReal_def]
      calc
        ∑ x : X, (p x).toReal * Real.log ((p x).toReal / (PMF.uniformFintype X x).toReal)
            = ∑ x : X, ((p x).toReal * Real.log (Fintype.card X) -
                Real.negMulLog (p x).toReal) := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              by_cases hpx : p x = 0
              · simp [hpx, Real.negMulLog]
              · have hp_pos : 0 < (p x).toReal := ENNReal.toReal_pos hpx (p.apply_ne_top x)
                rw [hunif, div_inv_eq_mul, Real.log_mul hp_pos.ne' hcard_pos.ne', Real.negMulLog]
                ring
        _ = Real.log (Fintype.card X) - ∑ x : X, Real.negMulLog (p x).toReal := by
              rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal_pmf, one_mul]
    · rw [pmfRenyiDiv_of_ne h0 h1, pmfRenyiEntropyReal_of_ne h0 h1]
      have hsum_eq : ∑ x ∈ suppFinset p,
          (p x).toReal ^ α * (PMF.uniformFintype X x).toReal ^ (1 - α) =
          (∑ x : X, (p x).toReal ^ α) * (Fintype.card X : ℝ) ^ (α - 1) := by
        simp_rw [hunif, Real.inv_rpow hcard_pos.le, ← Real.rpow_neg hcard_pos.le, neg_sub]
        rw [← Finset.sum_mul, ← escortPartition_eq_sum_suppFinset, escortPartition_of_ne_zero h0]
      rw [hsum_eq, Real.log_mul (by simpa [escortPartition_of_ne_zero h0] using
          (escortPartition_pos α p).ne') (Real.rpow_pos_of_pos hcard_pos _).ne',
        Real.log_rpow hcard_pos, show 1 - α = -(α - 1) by ring, inv_neg]
      field_simp [sub_ne_zero.2 h1]
      ring
  linarith [pmfRenyiDiv_nonneg hα hsupp]

private lemma isProbDist_skewedBin : IsProbDist ![(3 / 4 : ℝ), 1 / 4] := by
  rw [isProbDist_iff]
  refine ⟨fun x ↦ ?_, by rw [Fin.sum_univ_two]; norm_num⟩
  fin_cases x <;> norm_num

private def skewedBinPMF : PMF (Fin 2) := isProbDist_skewedBin.toPMF

private lemma skewedBinPMF_toReal_zero : (skewedBinPMF 0).toReal = 3 / 4 :=
  isProbDist_skewedBin.toReal_toPMF_apply 0

private lemma skewedBinPMF_toReal_one : (skewedBinPMF 1).toReal = 1 / 4 :=
  isProbDist_skewedBin.toReal_toPMF_apply 1

private lemma skewedBinPMF_ne_zero (x : Fin 2) : skewedBinPMF x ≠ 0 := by
  intro h0
  fin_cases x
  · have h := skewedBinPMF_toReal_zero
    simp only [Fin.zero_eta] at h0; simp [h0] at h; norm_num at h
  · have h := skewedBinPMF_toReal_one
    simp only [Fin.mk_one] at h0; simp [h0] at h

private lemma suppFinset_skewedBinPMF : suppFinset skewedBinPMF = Finset.univ := by
  ext x
  rw [mem_suppFinset_iff_ne_zero]
  simp [skewedBinPMF_ne_zero x]

private lemma pmfRenyiEntropyReal_skewedBinPMF_gt_log_four_thirds {α : ℝ} (hα : 0 ≤ α) :
    Real.log (4 / 3) < pmfRenyiEntropyReal α skewedBinPMF := by
  have hlog_eq : Real.log (4 / 3 : ℝ) = -Real.log (3 / 4 : ℝ) := by
    rw [← Real.log_inv]; norm_num
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · rw [pmfRenyiEntropyReal_zero, suppFinset_skewedBinPMF]
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  · by_cases h1 : α = 1
    · subst h1
      rw [pmfRenyiEntropyReal_one, pmfShannonEntropyReal_def, Fin.sum_univ_two,
        skewedBinPMF_toReal_zero, skewedBinPMF_toReal_one, Real.negMulLog, Real.negMulLog, hlog_eq]
      have hlt : Real.log (1 / 4 : ℝ) < Real.log (3 / 4 : ℝ) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      linarith
    · rw [pmfRenyiEntropyReal_of_ne hα_pos.ne' h1, Fin.sum_univ_two,
        skewedBinPMF_toReal_zero, skewedBinPMF_toReal_one, hlog_eq]
      have hsum_pos : 0 < (3 / 4 : ℝ) ^ α + (1 / 4 : ℝ) ^ α :=
        add_pos (Real.rpow_pos_of_pos (by norm_num) α) (Real.rpow_pos_of_pos (by norm_num) α)
      have h34_pow : (3 / 4 : ℝ) ^ α = (3 / 4 : ℝ) * (3 / 4 : ℝ) ^ (α - 1) := by
        nth_rw 2 [← Real.rpow_one (3 / 4 : ℝ)]
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3 / 4), add_sub_cancel]
      have h14_pow : (1 / 4 : ℝ) ^ α = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (α - 1) := by
        nth_rw 2 [← Real.rpow_one (1 / 4 : ℝ)]
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 4), add_sub_cancel]
      have hcancel : (1 - α)⁻¹ * ((α - 1) * Real.log (3 / 4 : ℝ)) = -Real.log (3 / 4 : ℝ) := by
        have hne : 1 - α ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
        field_simp [hne]; ring
      rcases lt_or_gt_of_ne h1 with hlt | hgt
      · have hpow_lt : (3 / 4 : ℝ) ^ (α - 1) < (1 / 4 : ℝ) ^ (α - 1) :=
          Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (sub_neg.2 hlt)
        have hsum_gt : (3 / 4 : ℝ) ^ (α - 1) < (3 / 4 : ℝ) ^ α + (1 / 4 : ℝ) ^ α := by
          rw [h34_pow, h14_pow]; linarith
        have hlog_gt : (α - 1) * Real.log (3 / 4 : ℝ) <
            Real.log ((3 / 4 : ℝ) ^ α + (1 / 4 : ℝ) ^ α) := by
          rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 3 / 4)]
          exact Real.log_lt_log (Real.rpow_pos_of_pos (by norm_num) _) hsum_gt
        linarith [mul_lt_mul_of_pos_left hlog_gt (inv_pos.2 (sub_pos.2 hlt))]
      · have hpow_lt : (1 / 4 : ℝ) ^ (α - 1) < (3 / 4 : ℝ) ^ (α - 1) :=
          Real.rpow_lt_rpow (by norm_num) (by norm_num) (sub_pos.2 hgt)
        have hsum_lt : (3 / 4 : ℝ) ^ α + (1 / 4 : ℝ) ^ α < (3 / 4 : ℝ) ^ (α - 1) := by
          rw [h34_pow, h14_pow]; linarith
        have hlog_lt : Real.log ((3 / 4 : ℝ) ^ α + (1 / 4 : ℝ) ^ α) <
            (α - 1) * Real.log (3 / 4 : ℝ) := by
          rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 3 / 4)]
          exact Real.log_lt_log hsum_pos hsum_lt
        linarith [mul_lt_mul_of_neg_left hlog_lt (inv_neg''.2 (sub_neg.2 hgt))]

private lemma sum_unifTail_weights (N : ℕ) (hN : 0 < N) :
    ∑ u : Fin (N + 1), (if u = 0 then (0 : ℝ≥0∞) else (N : ℝ≥0∞)⁻¹) = 1 := by
  rw [Fin.sum_univ_succ]
  simp only [↓reduceIte, Fin.succ_ne_zero, zero_add, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hN.ne') (ENNReal.natCast_ne_top N)

private def unifTailPMF (N : ℕ) (hN : 0 < N) : PMF (Fin (N + 1)) :=
  PMF.ofFintype (fun u : Fin (N + 1) ↦ if u = 0 then (0 : ℝ≥0∞) else (N : ℝ≥0∞)⁻¹)
    (sum_unifTail_weights N hN)

private def splitChannel [DecidableEq X] (xStar : X) (N : ℕ) (hN : 0 < N) :
    DiscreteChannel X (Fin (N + 1)) :=
  fun x ↦ if x = xStar then PMF.pure 0 else unifTailPMF N hN

private lemma toReal_channelOutput_splitChannel_zero [Finite X] [DecidableEq X] (q : PMF X)
    (xStar : X) (N : ℕ) (hN : 0 < N) :
    (channelOutputPMF q (splitChannel xStar N hN) 0).toReal = (q xStar).toReal := by
  have : Fintype X := Fintype.ofFinite X
  rw [toReal_channelOutputPMF_apply, Finset.sum_eq_single xStar]
  · simp [splitChannel]
  · intro x _ hne; simp [splitChannel, hne, unifTailPMF]
  · intro hx; exact absurd (Finset.mem_univ xStar) hx

private lemma toReal_channelOutput_splitChannel_succ [Finite X] [DecidableEq X] (q : PMF X)
    (xStar : X) (N : ℕ) (hN : 0 < N) (i : Fin N) :
    (channelOutputPMF q (splitChannel xStar N hN) i.succ).toReal =
      (1 - (q xStar).toReal) / (N : ℝ) := by
  have : Fintype X := Fintype.ofFinite X
  rw [toReal_channelOutputPMF_apply]
  have hsum_compl : ∑ x ∈ Finset.univ.erase xStar, (q x).toReal = 1 - (q xStar).toReal := by
    have hadd := Finset.add_sum_erase Finset.univ (fun x : X ↦ (q x).toReal) (Finset.mem_univ xStar)
    rw [sum_toReal_pmf] at hadd; linarith
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ xStar)]
  have hterm0 : (q xStar).toReal * (splitChannel xStar N hN xStar i.succ).toReal = 0 := by
    simp [splitChannel, PMF.pure_apply, Fin.succ_ne_zero]
  rw [hterm0, zero_add]
  calc
    ∑ x ∈ Finset.univ.erase xStar, (q x).toReal * (splitChannel xStar N hN x i.succ).toReal
        = ∑ x ∈ Finset.univ.erase xStar, (q x).toReal * (N : ℝ)⁻¹ := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          simp [splitChannel, (Finset.mem_erase.1 hx).1, unifTailPMF]
    _ = (∑ x ∈ Finset.univ.erase xStar, (q x).toReal) * (N : ℝ)⁻¹ := (Finset.sum_mul _ _ _).symm
    _ = (1 - (q xStar).toReal) / (N : ℝ) := by rw [hsum_compl, div_eq_mul_inv]

private lemma sup_toReal_channelOutput_splitChannel [Finite X] [DecidableEq X] (q : PMF X)
    (xStar : X) (N : ℕ) (hN : 0 < N) (hq : 0 < (q xStar).toReal)
    (hge : 1 / (q xStar).toReal ≤ N) :
    Finset.sup' Finset.univ
      ⟨(suppFinset_nonempty (channelOutputPMF q (splitChannel xStar N hN))).choose,
        Finset.mem_univ _⟩
      (fun u : Fin (N + 1) ↦ (channelOutputPMF q (splitChannel xStar N hN) u).toReal) =
    (q xStar).toReal := by
  have : Fintype X := Fintype.ofFinite X
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun u _ ↦ ?_
    refine Fin.cases ?_ (fun i ↦ ?_) u
    · rw [toReal_channelOutput_splitChannel_zero]
    · rw [toReal_channelOutput_splitChannel_succ]
      have h1 : (1 - (q xStar).toReal) / (N : ℝ) ≤ 1 / (N : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hN_pos.le
      have h2 : 1 / (N : ℝ) ≤ (q xStar).toReal := by
        rw [div_le_iff₀ hN_pos]
        have hmul := mul_le_mul_of_nonneg_right hge hq.le
        rw [one_div_mul_cancel hq.ne'] at hmul
        linarith
      exact h1.trans h2
  · rw [← toReal_channelOutput_splitChannel_zero q xStar N hN]
    exact Finset.le_sup' (fun u ↦ (channelOutputPMF q (splitChannel xStar N hN) u).toReal)
      (Finset.mem_univ 0)

/-! ### 1. Standing-hypothesis non-vacuity and refutation of Proposition 1 (`prop:PML`) -/

/-- The standing hypotheses of Proposition 1 are jointly satisfiable on finite alphabets with a
full-support prior, positive-probability output, and nontrivial posterior. -/
theorem prop_PML_standing_hypotheses_nonempty :
    ∃ (p : PMF (Fin 2)) (W : DiscreteChannel (Fin 2) (Fin 2))
      (_ : DiscreteChannel (Fin 2) (Fin 2)) (y : Fin 2),
      (∀ x, p x ≠ 0) ∧
      y ∈ suppFinset (channelOutputPMF p W) ∧
      posteriorPMF p W y ≠ p := by
  refine ⟨skewedBinPMF, PMF.pure, PMF.pure, 0, skewedBinPMF_ne_zero, ?_, ?_⟩
  · rw [channelOutputPMF_pure, mem_suppFinset_iff_ne_zero]; exact skewedBinPMF_ne_zero 0
  · intro heq
    rw [posteriorPMF_pure_of_ne_zero (skewedBinPMF_ne_zero 0)] at heq
    have h0 := congrArg (fun q : PMF (Fin 2) ↦ (q 0).toReal) heq
    simp only [PMF.pure_apply_self, ENNReal.toReal_one, skewedBinPMF_toReal_zero] at h0
    norm_num at h0

/-- For every finite order $\alpha \ge 0$, there exist a full-support prior on `Fin 2`, a channel,
an attribute kernel, and a positive-probability output such that elementary $\alpha$-leakage
strictly exceeds the Rényi divergence $D_\alpha(P_{X|Y=y} \| P_X)$. -/
theorem exists_elemLeakage_gt_pmfRenyiDiv {α : ℝ} (hα : 0 ≤ α) :
    ∃ (p : PMF (Fin 2)) (W : DiscreteChannel (Fin 2) (Fin 2))
      (K : DiscreteChannel (Fin 2) (Fin 2)) (y : Fin 2),
      (∀ x, p x ≠ 0) ∧
      y ∈ suppFinset (channelOutputPMF p W) ∧
      pmfRenyiDiv α (posteriorPMF p W y) p <
        elemLeakage α (attrPriorPMF p K) (attrPosteriorPMF p W K y) := by
  refine ⟨skewedBinPMF, PMF.pure, PMF.pure, 0, skewedBinPMF_ne_zero, ?_, ?_⟩
  · rw [channelOutputPMF_pure, mem_suppFinset_iff_ne_zero]; exact skewedBinPMF_ne_zero 0
  · rw [posteriorPMF_pure_of_ne_zero (skewedBinPMF_ne_zero 0), attrPriorPMF_def,
      attrPosteriorPMF_def, posteriorPMF_pure_of_ne_zero (skewedBinPMF_ne_zero 0),
      channelOutputPMF_pure, channelOutputPMF_pure,
      pmfRenyiDiv_pure_left hα (skewedBinPMF_ne_zero 0), skewedBinPMF_toReal_zero,
      elemLeakage_def, pmfRenyiEntropyReal_pure, sub_zero,
      show -Real.log (3 / 4 : ℝ) = Real.log (4 / 3 : ℝ) by rw [← Real.log_inv]; norm_num]
    exact pmfRenyiEntropyReal_skewedBinPMF_gt_log_four_thirds hα

/-- Universal refutation of the finite-order upper bound
$\mathcal{L}_\alpha(U \to y) \le D_\alpha(P_{X|Y=y} \| P_X)$ for every $\alpha \ge 0$ under all
standing hypotheses (finite alphabets, full-support prior, positive-probability output). -/
theorem not_prop_PML_finite {α : ℝ} (hα : 0 ≤ α) :
    ¬ ∀ (X Y U : Type) [Fintype X] [Fintype Y] [Fintype U] (p : PMF X),
      (∀ x, p x ≠ 0) →
      ∀ (W : DiscreteChannel X Y) (K : DiscreteChannel X U) (y : Y),
        y ∈ suppFinset (channelOutputPMF p W) →
        elemLeakage α (attrPriorPMF p K) (attrPosteriorPMF p W K y) ≤
          pmfRenyiDiv α (posteriorPMF p W y) p := by
  intro hall
  obtain ⟨p, W, K, y, hp, hy, hlt⟩ := exists_elemLeakage_gt_pmfRenyiDiv hα
  exact (not_le_of_gt hlt) (hall (Fin 2) (Fin 2) (Fin 2) p hp W K y hy)

/-- Direct refutation of the literal finite-order supremum equality
$\sup_{K} \mathcal{L}_\alpha(U \to y) = D_\alpha(P_{X|Y=y} \| P_X)$ for every $\alpha \ge 0$ under
all standing hypotheses. -/
theorem not_prop_PML_sSup_eq {α : ℝ} (hα : 0 ≤ α) :
    ¬ ∀ (X Y : Type) [Fintype X] [Fintype Y] (p : PMF X),
      (∀ x, p x ≠ 0) →
      ∀ (W : DiscreteChannel X Y) (y : Y),
        y ∈ suppFinset (channelOutputPMF p W) →
        sSup {elemLeakage α (attrPriorPMF p K) (attrPosteriorPMF p W K y) |
          K : DiscreteChannel X X} =
          pmfRenyiDiv α (posteriorPMF p W y) p := by
  intro hall
  obtain ⟨p, W, K, y, hp, hy, hlt⟩ := exists_elemLeakage_gt_pmfRenyiDiv hα
  have hbdd : BddAbove {elemLeakage α (attrPriorPMF p K') (attrPosteriorPMF p W K' y) |
      K' : DiscreteChannel (Fin 2) (Fin 2)} := by
    refine ⟨Real.log (Fintype.card (Fin 2)), ?_⟩
    rintro _ ⟨K', rfl⟩
    rw [elemLeakage_def]
    linarith [pmfRenyiEntropyReal_le_log_card hα (attrPriorPMF p K'),
      pmfRenyiEntropyReal_nonneg hα (attrPosteriorPMF p W K' y)]
  have hle : elemLeakage α (attrPriorPMF p K) (attrPosteriorPMF p W K y) ≤
      sSup {elemLeakage α (attrPriorPMF p K') (attrPosteriorPMF p W K' y) |
        K' : DiscreteChannel (Fin 2) (Fin 2)} :=
    le_csSup hbdd ⟨K, rfl⟩
  rw [hall (Fin 2) (Fin 2) p hp W y hy] at hle
  exact (not_le_of_gt hlt) hle

/-! ### 2. Exact supremum characterization across all $\alpha \in [0, \infty]$ -/

private lemma toReal_attrPosteriorPMF_le_exp_pmfMaxDiv_mul [Fintype X] (p : PMF X)
    (W : DiscreteChannel X Y) (K : DiscreteChannel X U) (y : Y) (u : U) :
    (attrPosteriorPMF p W K y u).toReal ≤
      Real.exp (pmfMaxDiv (posteriorPMF p W y) p) * (attrPriorPMF p K u).toReal := by
  set r := posteriorPMF p W y
  have hsupp : r.support ⊆ p.support := support_posteriorPMF_subset p W y
  set M := Finset.sup' (suppFinset r) (suppFinset_nonempty r)
    (fun x ↦ (r x).toReal / (p x).toReal)
  have hM_pos : 0 < M := zero_lt_one.trans_le (one_le_sup_div_suppFinset hsupp)
  have hexp : Real.exp (pmfMaxDiv r p) = M := by rw [pmfMaxDiv_def, Real.exp_log hM_pos]
  rw [hexp, toReal_attrPosteriorPMF_apply, toReal_attrPriorPMF_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
  change (r x).toReal ≤ M * (p x).toReal
  by_cases hrx : r x = 0
  · rw [hrx, ENNReal.toReal_zero]; exact mul_nonneg hM_pos.le ENNReal.toReal_nonneg
  · have hx_supp : x ∈ suppFinset r := mem_suppFinset_iff_ne_zero.2 hrx
    have hp_pos : 0 < (p x).toReal := ENNReal.toReal_pos (hsupp hrx) (p.apply_ne_top x)
    exact (div_le_iff₀ hp_pos).1
      (Finset.le_sup' (fun x ↦ (r x).toReal / (p x).toReal) hx_supp)

/-- Order-$\infty$ pointwise maximal leakage upper bound: for every attribute kernel `K`,
$\mathcal{L}_\infty(U \to y) \le D_\infty(P_{X|Y=y} \| P_X)$. -/
theorem elemLeakageTop_attr_le_pmfMaxDiv [Fintype X] [Fintype U] (p : PMF X)
    (W : DiscreteChannel X Y) (K : DiscreteChannel X U) (y : Y) :
    elemLeakageTop (attrPriorPMF p K) (attrPosteriorPMF p W K y) ≤
      pmfMaxDiv (posteriorPMF p W y) p := by
  set pU := attrPriorPMF p K
  set rU := attrPosteriorPMF p W K y
  set M_p := Finset.sup' Finset.univ ⟨(suppFinset_nonempty pU).choose, Finset.mem_univ _⟩
    (fun u : U ↦ (pU u).toReal)
  set M_r := Finset.sup' Finset.univ ⟨(suppFinset_nonempty rU).choose, Finset.mem_univ _⟩
    (fun u : U ↦ (rU u).toReal)
  have hMp_pos : 0 < M_p :=
    (mem_suppFinset_iff.1 (suppFinset_nonempty pU).choose_spec).trans_le
      (Finset.le_sup' (fun u : U ↦ (pU u).toReal) (Finset.mem_univ _))
  have hMr_pos : 0 < M_r :=
    (mem_suppFinset_iff.1 (suppFinset_nonempty rU).choose_spec).trans_le
      (Finset.le_sup' (fun u : U ↦ (rU u).toReal) (Finset.mem_univ _))
  have hsup_le : M_r ≤ Real.exp (pmfMaxDiv (posteriorPMF p W y) p) * M_p :=
    Finset.sup'_le _ _ fun u _ ↦
      (toReal_attrPosteriorPMF_le_exp_pmfMaxDiv_mul p W K y u).trans
        (mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun u : U ↦ (pU u).toReal) (Finset.mem_univ u)) (Real.exp_pos _).le)
  rw [elemLeakageTop_eq_log_sup_div]
  calc
    Real.log (M_r / M_p) ≤ Real.log (Real.exp (pmfMaxDiv (posteriorPMF p W y) p)) :=
      Real.log_le_log (div_pos hMr_pos hMp_pos) ((div_le_iff₀ hMp_pos).2 hsup_le)
    _ = pmfMaxDiv (posteriorPMF p W y) p := Real.log_exp _

/-- Attainment of pointwise maximal leakage at order $\alpha = \infty$: there exists a finite
attribute kernel `K` achieving $\mathcal{L}_\infty(U \to y) = D_\infty(P_{X|Y=y} \| P_X)$. -/
theorem exists_elemLeakageTop_attr_eq_pmfMaxDiv [Fintype X] (p : PMF X)
    (W : DiscreteChannel X Y) (y : Y) :
    ∃ (n : ℕ) (K : DiscreteChannel X (Fin (n + 1))),
      elemLeakageTop (attrPriorPMF p K) (attrPosteriorPMF p W K y) =
        pmfMaxDiv (posteriorPMF p W y) p := by
  classical
  set r := posteriorPMF p W y
  have hsupp : r.support ⊆ p.support := support_posteriorPMF_subset p W y
  obtain ⟨xStar, hxStar, hmax⟩ := Finset.exists_mem_eq_sup' (suppFinset_nonempty r)
    (fun x ↦ (r x).toReal / (p x).toReal)
  have hr_pos : 0 < (r xStar).toReal := mem_suppFinset_iff.1 hxStar
  have hp_pos : 0 < (p xStar).toReal :=
    ENNReal.toReal_pos (hsupp (mem_suppFinset_iff_ne_zero.1 hxStar)) (p.apply_ne_top xStar)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max (1 / (p xStar).toReal) (1 / (r xStar).toReal))
  have hN : 0 < N := Nat.cast_pos.1
    (lt_of_lt_of_le (lt_of_lt_of_le (one_div_pos.2 hp_pos) (le_max_left _ _)) hN_gt.le)
  refine ⟨N, splitChannel xStar N hN, ?_⟩
  rw [attrPriorPMF_def, attrPosteriorPMF_def, elemLeakageTop_eq_log_sup_div,
    sup_toReal_channelOutput_splitChannel r xStar N hN hr_pos ((le_max_right _ _).trans hN_gt.le),
    sup_toReal_channelOutput_splitChannel p xStar N hN hp_pos ((le_max_left _ _).trans hN_gt.le),
    pmfMaxDiv_def, ← hmax]

/-- Exact upper bound for $\alpha \in (1, \infty)$: for every attribute kernel `K`,
$\mathcal{L}_\alpha(U \to y) \le \frac{\alpha}{\alpha - 1} D_\infty(P_{X|Y=y} \| P_X)$. -/
theorem elemLeakage_attr_le_scaled_pmfMaxDiv [Fintype X] [Fintype U] {α : ℝ} (hα : 1 < α)
    (p : PMF X) (W : DiscreteChannel X Y) (K : DiscreteChannel X U) (y : Y) :
    elemLeakage α (attrPriorPMF p K) (attrPosteriorPMF p W K y) ≤
      (α / (α - 1)) * pmfMaxDiv (posteriorPMF p W y) p := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hsub_pos : 0 < α - 1 := sub_pos.2 hα
  set pU := attrPriorPMF p K
  set rU := attrPosteriorPMF p W K y
  set M := Real.exp (pmfMaxDiv (posteriorPMF p W y) p)
  have hM_pos : 0 < M := Real.exp_pos _
  have hZp_pos : 0 < ∑ u : U, (pU u).toReal ^ α := by
    simpa [escortPartition_of_ne_zero hα₀.ne'] using escortPartition_pos α pU
  have hZr_pos : 0 < ∑ u : U, (rU u).toReal ^ α := by
    simpa [escortPartition_of_ne_zero hα₀.ne'] using escortPartition_pos α rU
  have hsum_le : ∑ u : U, (rU u).toReal ^ α ≤ M ^ α * ∑ u : U, (pU u).toReal ^ α := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    calc
      (rU u).toReal ^ α ≤ (M * (pU u).toReal) ^ α :=
        Real.rpow_le_rpow ENNReal.toReal_nonneg
          (toReal_attrPosteriorPMF_le_exp_pmfMaxDiv_mul p W K y u) hα₀.le
      _ = M ^ α * (pU u).toReal ^ α := Real.mul_rpow hM_pos.le ENNReal.toReal_nonneg
  rw [elemLeakage_of_ne hα₀.ne' hα.ne']
  have hlog_le : Real.log ((∑ u : U, (rU u).toReal ^ α) / (∑ u : U, (pU u).toReal ^ α)) ≤
      α * pmfMaxDiv (posteriorPMF p W y) p := by
    calc
      Real.log ((∑ u : U, (rU u).toReal ^ α) / (∑ u : U, (pU u).toReal ^ α))
          ≤ Real.log (M ^ α) :=
            Real.log_le_log (div_pos hZr_pos hZp_pos) ((div_le_iff₀ hZp_pos).2 hsum_le)
      _ = α * pmfMaxDiv (posteriorPMF p W y) p := by rw [Real.log_rpow hM_pos, Real.log_exp]
  calc
    (α - 1)⁻¹ * Real.log ((∑ u : U, (rU u).toReal ^ α) / (∑ u : U, (pU u).toReal ^ α))
        ≤ (α - 1)⁻¹ * (α * pmfMaxDiv (posteriorPMF p W y) p) :=
          mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.2 hsub_pos.le)
    _ = (α / (α - 1)) * pmfMaxDiv (posteriorPMF p W y) p := by ring

/-- Tightness of the exact supremum $\frac{\alpha}{\alpha - 1} D_\infty(P_{X|Y=y} \| P_X)$ for
every $\alpha \in (1, \infty)$: any strictly smaller real threshold is exceeded by a finite split
attribute. -/
theorem exists_elemLeakage_attr_gt_of_lt_scaled_pmfMaxDiv [Fintype X] {α : ℝ} (hα : 1 < α)
    (p : PMF X) (W : DiscreteChannel X Y) (y : Y) {t : ℝ}
    (ht : t < (α / (α - 1)) * pmfMaxDiv (posteriorPMF p W y) p) :
    ∃ (n : ℕ) (K : DiscreteChannel X (Fin (n + 1))),
      t < elemLeakage α (attrPriorPMF p K) (attrPosteriorPMF p W K y) := by
  classical
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hsub_pos : 0 < α - 1 := sub_pos.2 hα
  set r := posteriorPMF p W y
  have hsupp : r.support ⊆ p.support := support_posteriorPMF_subset p W y
  obtain ⟨xStar, hxStar, hmax⟩ := Finset.exists_mem_eq_sup' (suppFinset_nonempty r)
    (fun x ↦ (r x).toReal / (p x).toReal)
  set a := (p xStar).toReal
  set b := (r xStar).toReal
  have hb_pos : 0 < b := mem_suppFinset_iff.1 hxStar
  have ha_pos : 0 < a :=
    ENNReal.toReal_pos (hsupp (mem_suppFinset_iff_ne_zero.1 hxStar)) (p.apply_ne_top xStar)
  set E := Real.exp ((α - 1) * t)
  have hE_pos : 0 < E := Real.exp_pos _
  have ht_exp : E < b ^ α / a ^ α := by
    have h1 : (α - 1) * t < α * Real.log (b / a) := by
      have hmul := mul_lt_mul_of_pos_left ht hsub_pos
      rw [pmfMaxDiv_def, hmax] at hmul
      have hcancel : (α - 1) * (α / (α - 1) * Real.log (b / a)) = α * Real.log (b / a) := by
        field_simp [hsub_pos.ne']
      linarith
    rw [← Real.log_rpow (div_pos hb_pos ha_pos), Real.div_rpow hb_pos.le ha_pos.le] at h1
    exact (Real.lt_log_iff_exp_lt (div_pos (Real.rpow_pos_of_pos hb_pos α)
      (Real.rpow_pos_of_pos ha_pos α))).1 h1
  set ε := b ^ α / E - a ^ α
  have hε_pos : 0 < ε := by
    have h1 : E * a ^ α < b ^ α := (lt_div_iff₀ (Real.rpow_pos_of_pos ha_pos α)).1 ht_exp
    have h2 : a ^ α < b ^ α / E := (lt_div_iff₀ hE_pos).2 (by linarith)
    linarith
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 1 (ε⁻¹ ^ (α - 1)⁻¹))
  have hN_pos_real : (0 : ℝ) < N := zero_lt_one.trans ((le_max_left _ _).trans_lt hN_gt)
  have hN : 0 < N := Nat.cast_pos.1 hN_pos_real
  refine ⟨N, splitChannel xStar N hN, ?_⟩
  rw [attrPriorPMF_def, attrPosteriorPMF_def]
  set K := splitChannel xStar N hN
  have hN_rpow : (N : ℝ) ^ (1 - α) < ε := by
    have hgt_pow : ε⁻¹ < (N : ℝ) ^ (α - 1) := by
      have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (inv_nonneg.2 hε_pos.le) _)
        ((le_max_right _ _).trans_lt hN_gt) hsub_pos
      rwa [← Real.rpow_mul (inv_nonneg.2 hε_pos.le), inv_mul_cancel₀ hsub_pos.ne',
        Real.rpow_one] at hpow
    have hinv : ((N : ℝ) ^ (α - 1))⁻¹ < ε := by
      rw [← inv_inv ε]; exact inv_strictAnti₀ (inv_pos.2 hε_pos) hgt_pow
    rw [show 1 - α = -(α - 1) by ring, Real.rpow_neg hN_pos_real.le]
    exact hinv
  have hZp_le : ∑ u : Fin (N + 1), (channelOutputPMF p K u).toReal ^ α ≤
      a ^ α + (N : ℝ) ^ (1 - α) := by
    rw [Fin.sum_univ_succ, toReal_channelOutput_splitChannel_zero]
    gcongr
    calc
      ∑ i : Fin N, (channelOutputPMF p K i.succ).toReal ^ α
          = ∑ _i : Fin N, ((1 - a) / (N : ℝ)) ^ α :=
            Finset.sum_congr rfl fun i _ ↦ by rw [toReal_channelOutput_splitChannel_succ]
      _ ≤ ∑ _i : Fin N, (1 / (N : ℝ)) ^ α := by
            refine Finset.sum_le_sum fun _ _ ↦ ?_
            have ha_le1 : a ≤ 1 := by
              have h := Finset.single_le_sum (f := fun x : X ↦ (p x).toReal)
                (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ xStar)
              rwa [sum_toReal_pmf] at h
            exact Real.rpow_le_rpow (div_nonneg (sub_nonneg.2 ha_le1) hN_pos_real.le)
              (div_le_div_of_nonneg_right (by linarith) hN_pos_real.le) hα₀.le
      _ = (N : ℝ) * (N : ℝ) ^ (-α) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              one_div, Real.inv_rpow hN_pos_real.le, Real.rpow_neg hN_pos_real.le]
      _ = (N : ℝ) ^ (1 - α) := by
            nth_rw 1 [← Real.rpow_one (N : ℝ)]
            rw [← Real.rpow_add hN_pos_real, sub_eq_add_neg]
  have hZr_ge : b ^ α ≤ ∑ u : Fin (N + 1), (channelOutputPMF r K u).toReal ^ α := by
    rw [Fin.sum_univ_succ, toReal_channelOutput_splitChannel_zero]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg ENNReal.toReal_nonneg α)
  have hZp_pos : 0 < ∑ u : Fin (N + 1), (channelOutputPMF p K u).toReal ^ α := by
    simpa [escortPartition_of_ne_zero hα₀.ne'] using escortPartition_pos α (channelOutputPMF p K)
  have hratio_gt : E < (∑ u : Fin (N + 1), (channelOutputPMF r K u).toReal ^ α) /
      (∑ u : Fin (N + 1), (channelOutputPMF p K u).toReal ^ α) := by
    rw [lt_div_iff₀ hZp_pos]
    have hmul := mul_lt_mul_of_pos_left (hZp_le.trans_lt (by linarith : a ^ α + (N : ℝ) ^ (1 - α) <
      b ^ α / E)) hE_pos
    rw [mul_div_cancel₀ _ hE_pos.ne'] at hmul
    exact hmul.trans_le hZr_ge
  rw [elemLeakage_of_ne hα₀.ne' hα.ne']
  have hlog_gt : (α - 1) * t < Real.log ((∑ u : Fin (N + 1), (channelOutputPMF r K u).toReal ^ α) /
      (∑ u : Fin (N + 1), (channelOutputPMF p K u).toReal ^ α)) := by
    rw [← Real.log_exp ((α - 1) * t)]
    exact Real.log_lt_log hE_pos hratio_gt
  have hmul := mul_lt_mul_of_pos_left hlog_gt (inv_pos.2 hsub_pos)
  rwa [← mul_assoc, inv_mul_cancel₀ hsub_pos.ne', one_mul] at hmul

/-- Unboundedness of $\sup_{P_{U|X}} \mathcal{L}_\alpha(U \to y)$ for all $\alpha \in [0, 1]$:
for any real threshold $M$, there exist a full-support prior, channel, positive-probability output,
and finite attribute kernel whose elementary $\alpha$-leakage exceeds $M$. -/
theorem exists_elemLeakage_attr_gt_of_le_one {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (M : ℝ) :
    ∃ (p : PMF (Fin 2)) (W : DiscreteChannel (Fin 2) (Fin 2)) (y : Fin 2)
      (n : ℕ) (K : DiscreteChannel (Fin 2) (Fin (n + 1))),
      (∀ x, p x ≠ 0) ∧
      y ∈ suppFinset (channelOutputPMF p W) ∧
      M < elemLeakage α (attrPriorPMF p K) (attrPosteriorPMF p W K y) := by
  have hcommon : ∀ (N : ℕ) (hN : 0 < N),
      elemLeakage α (attrPriorPMF skewedBinPMF (splitChannel 0 N hN))
        (attrPosteriorPMF skewedBinPMF PMF.pure (splitChannel 0 N hN) 0) =
      pmfRenyiEntropyReal α (attrPriorPMF skewedBinPMF (splitChannel 0 N hN)) := fun N hN ↦ by
    have hrU : attrPosteriorPMF skewedBinPMF PMF.pure (splitChannel 0 N hN) 0 = PMF.pure 0 := by
      rw [attrPosteriorPMF_def, posteriorPMF_pure_of_ne_zero (skewedBinPMF_ne_zero 0),
        channelOutputPMF_pure_left]
      simp [splitChannel]
    rw [elemLeakage_def, hrU, pmfRenyiEntropyReal_pure, sub_zero]
  have hy_mem : (0 : Fin 2) ∈ suppFinset (channelOutputPMF skewedBinPMF PMF.pure) := by
    rw [channelOutputPMF_pure, mem_suppFinset_iff_ne_zero]; exact skewedBinPMF_ne_zero 0
  rcases eq_or_lt_of_le hα₀ with rfl | hα_pos
  · obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 1 (Real.exp M))
    have hN_pos_real : (0 : ℝ) < N := zero_lt_one.trans ((le_max_left _ _).trans_lt hN_gt)
    have hN : 0 < N := Nat.cast_pos.1 hN_pos_real
    refine ⟨skewedBinPMF, PMF.pure, 0, N, splitChannel 0 N hN, skewedBinPMF_ne_zero, hy_mem, ?_⟩
    rw [hcommon N hN, pmfRenyiEntropyReal_zero]
    have hsupp_all :
        suppFinset (attrPriorPMF skewedBinPMF (splitChannel 0 N hN)) = Finset.univ := by
      ext u
      simp only [mem_suppFinset_iff, Finset.mem_univ, iff_true]
      refine Fin.cases ?_ (fun i ↦ ?_) u
      · rw [attrPriorPMF_def, toReal_channelOutput_splitChannel_zero, skewedBinPMF_toReal_zero]
        norm_num
      · rw [attrPriorPMF_def, toReal_channelOutput_splitChannel_succ, skewedBinPMF_toReal_zero]
        positivity
    rw [hsupp_all]
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    exact (Real.lt_log_iff_exp_lt (by positivity)).2
      (by linarith [(le_max_right _ _).trans_lt hN_gt])
  · rcases eq_or_lt_of_le hα₁ with rfl | hα_lt1
    · obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 1 (Real.exp (4 * M)))
      have hN_pos_real : (0 : ℝ) < N := zero_lt_one.trans ((le_max_left _ _).trans_lt hN_gt)
      have hN : 0 < N := Nat.cast_pos.1 hN_pos_real
      refine ⟨skewedBinPMF, PMF.pure, 0, N, splitChannel 0 N hN, skewedBinPMF_ne_zero, hy_mem, ?_⟩
      rw [hcommon N hN, pmfRenyiEntropyReal_one, pmfShannonEntropyReal_def, Fin.sum_univ_succ,
        attrPriorPMF_def, toReal_channelOutput_splitChannel_zero, skewedBinPMF_toReal_zero]
      have h0_nn : 0 ≤ Real.negMulLog (3 / 4 : ℝ) :=
        Real.negMulLog_nonneg (by norm_num) (by norm_num)
      have htail : ∑ i : Fin N,
          Real.negMulLog (channelOutputPMF skewedBinPMF (splitChannel 0 N hN) i.succ).toReal =
          (1 / 4 : ℝ) * Real.log (4 * (N : ℝ)) := by
        have hterm : ∀ i : Fin N,
            Real.negMulLog (channelOutputPMF skewedBinPMF (splitChannel 0 N hN) i.succ).toReal =
            (1 / (4 * (N : ℝ))) * Real.log (4 * (N : ℝ)) := fun i ↦ by
          rw [toReal_channelOutput_splitChannel_succ, skewedBinPMF_toReal_zero, Real.negMulLog,
            show (1 - 3 / 4 : ℝ) / (N : ℝ) = (4 * (N : ℝ))⁻¹ by field_simp [hN_pos_real.ne']; ring,
            Real.log_inv]
          ring
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hN_pos_real.ne']
      rw [htail]
      have hlog_gt : 4 * M < Real.log (4 * (N : ℝ)) :=
        (Real.lt_log_iff_exp_lt (by positivity)).2 (by linarith [(le_max_right _ _).trans_lt hN_gt])
      linarith
    · have hsub_pos : 0 < 1 - α := sub_pos.2 hα_lt1
      set T := (4 ^ α * Real.exp ((1 - α) * M)) ^ (1 - α)⁻¹
      obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 1 T)
      have hN_pos_real : (0 : ℝ) < N := zero_lt_one.trans ((le_max_left _ _).trans_lt hN_gt)
      have hN : 0 < N := Nat.cast_pos.1 hN_pos_real
      refine ⟨skewedBinPMF, PMF.pure, 0, N, splitChannel 0 N hN, skewedBinPMF_ne_zero, hy_mem, ?_⟩
      rw [hcommon N hN, pmfRenyiEntropyReal_of_ne hα_pos.ne' hα_lt1.ne]
      have hsum_ge : (1 / 4 : ℝ) ^ α * (N : ℝ) ^ (1 - α) ≤
          ∑ u : Fin (N + 1), (attrPriorPMF skewedBinPMF (splitChannel 0 N hN) u).toReal ^ α := by
        rw [Fin.sum_univ_succ]
        have h0_nn : 0 ≤ (attrPriorPMF skewedBinPMF (splitChannel 0 N hN) 0).toReal ^ α :=
          Real.rpow_nonneg ENNReal.toReal_nonneg α
        have htail_eq : ∑ i : Fin N,
            (attrPriorPMF skewedBinPMF (splitChannel 0 N hN) i.succ).toReal ^ α =
            (1 / 4 : ℝ) ^ α * (N : ℝ) ^ (1 - α) := by
          calc
            ∑ i : Fin N, (attrPriorPMF skewedBinPMF (splitChannel 0 N hN) i.succ).toReal ^ α
                = ∑ _i : Fin N, ((1 / 4 : ℝ) / (N : ℝ)) ^ α :=
                  Finset.sum_congr rfl fun i _ ↦ by
                    rw [attrPriorPMF_def, toReal_channelOutput_splitChannel_succ,
                      skewedBinPMF_toReal_zero]; norm_num
            _ = (N : ℝ) * ((1 / 4 : ℝ) ^ α / (N : ℝ) ^ α) := by
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                    Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1 / 4) hN_pos_real.le]
            _ = (1 / 4 : ℝ) ^ α * ((N : ℝ) * (N : ℝ) ^ (-α)) := by
                  rw [Real.rpow_neg hN_pos_real.le, div_eq_mul_inv]; ring
            _ = (1 / 4 : ℝ) ^ α * (N : ℝ) ^ (1 - α) := by
                  congr 1; nth_rw 1 [← Real.rpow_one (N : ℝ)]
                  rw [← Real.rpow_add hN_pos_real, sub_eq_add_neg]
        linarith
      have hexp_lt : Real.exp ((1 - α) * M) < (1 / 4 : ℝ) ^ α * (N : ℝ) ^ (1 - α) := by
        have hpow := Real.rpow_lt_rpow
          (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) α) (Real.exp_pos _).le) _)
          ((le_max_right _ _).trans_lt hN_gt) hsub_pos
        rw [← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg (by norm_num) α) (Real.exp_pos _).le),
          inv_mul_cancel₀ hsub_pos.ne', Real.rpow_one] at hpow
        have hmul := mul_lt_mul_of_pos_left hpow
          (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4) α)
        have hcancel : (1 / 4 : ℝ) ^ α * (4 : ℝ) ^ α = 1 := by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
        calc
          Real.exp ((1 - α) * M)
              = (1 / 4 : ℝ) ^ α * ((4 : ℝ) ^ α * Real.exp ((1 - α) * M)) := by
                rw [← mul_assoc, hcancel, one_mul]
          _ < (1 / 4 : ℝ) ^ α * (N : ℝ) ^ (1 - α) := hmul
      have hlog_gt : (1 - α) * M < Real.log (∑ u : Fin (N + 1),
          (attrPriorPMF skewedBinPMF (splitChannel 0 N hN) u).toReal ^ α) := by
        rw [← Real.log_exp ((1 - α) * M)]
        exact Real.log_lt_log (Real.exp_pos _) (hexp_lt.trans_le hsum_ge)
      have hmul := mul_lt_mul_of_pos_left hlog_gt (inv_pos.2 hsub_pos)
      rwa [← mul_assoc, inv_mul_cancel₀ hsub_pos.ne', one_mul] at hmul

/-! ### 3. Remark 1: sign behavior of elementary $\alpha$-leakage -/

/-- At order $\alpha = 0$, elementary leakage is always non-negative because the posterior support
is contained in the prior support. -/
theorem elemLeakage_zero_nonneg [Fintype X] [Fintype U] (p : PMF X) (W : DiscreteChannel X Y)
    (K : DiscreteChannel X U) (y : Y) :
    0 ≤ elemLeakage 0 (attrPriorPMF p K) (attrPosteriorPMF p W K y) := by
  rw [elemLeakage_zero_eq_log_card_div]
  have hsub : suppFinset (attrPosteriorPMF p W K y) ⊆ suppFinset (attrPriorPMF p K) := fun u hu ↦
    mem_suppFinset_iff_ne_zero.2 (support_attrPosteriorPMF_subset p W K y
      (mem_suppFinset_iff_ne_zero.1 hu))
  have hcard_le : ((suppFinset (attrPosteriorPMF p W K y)).card : ℝ) ≤
      ((suppFinset (attrPriorPMF p K)).card : ℝ) :=
    Nat.cast_le.2 (Finset.card_le_card hsub)
  have hcard_pos : (0 : ℝ) < (suppFinset (attrPosteriorPMF p W K y)).card :=
    Nat.cast_pos.2 (suppFinset_nonempty _).card_pos
  exact Real.log_nonneg ((one_le_div hcard_pos).2 hcard_le)

private lemma isProbDist_twoThirds : IsProbDist ![(2 / 3 : ℝ), 1 / 3] := by
  rw [isProbDist_iff]
  refine ⟨fun x ↦ ?_, by rw [Fin.sum_univ_two]; norm_num⟩
  fin_cases x <;> norm_num

private def skewBalancingChannel : DiscreteChannel (Fin 2) (Fin 2)
  | 0 => isProbDist_twoThirds.toPMF
  | 1 => PMF.pure 1

private lemma toReal_channelOutput_skewBalancing_one :
    (channelOutputPMF skewedBinPMF skewBalancingChannel 1).toReal = 1 / 2 := by
  rw [toReal_channelOutputPMF_apply, Fin.sum_univ_two, skewedBinPMF_toReal_zero,
    skewedBinPMF_toReal_one]
  change (3 / 4 : ℝ) * (isProbDist_twoThirds.toPMF 1).toReal +
    (1 / 4 : ℝ) * (PMF.pure (1 : Fin 2) 1).toReal = 1 / 2
  rw [isProbDist_twoThirds.toReal_toPMF_apply 1]
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, PMF.pure_apply_self, ENNReal.toReal_one]
  norm_num

private lemma channelOutput_skewBalancing_one_ne_zero :
    channelOutputPMF skewedBinPMF skewBalancingChannel 1 ≠ 0 := by
  intro h0
  have h := toReal_channelOutput_skewBalancing_one
  simp [h0] at h

private lemma toReal_posterior_skewBalancing_one (x : Fin 2) :
    (posteriorPMF skewedBinPMF skewBalancingChannel 1 x).toReal = 1 / 2 := by
  rw [toReal_posteriorPMF_apply_of_ne_zero channelOutput_skewBalancing_one_ne_zero,
    toReal_channelOutput_skewBalancing_one]
  fin_cases x
  · change (skewedBinPMF 0).toReal * (isProbDist_twoThirds.toPMF 1).toReal / (1 / 2) = 1 / 2
    rw [skewedBinPMF_toReal_zero, isProbDist_twoThirds.toReal_toPMF_apply 1]
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
  · change (skewedBinPMF 1).toReal * (PMF.pure (1 : Fin 2) 1).toReal / (1 / 2) = 1 / 2
    rw [skewedBinPMF_toReal_one]
    simp only [PMF.pure_apply_self, ENNReal.toReal_one]; norm_num

private lemma pmfRenyiEntropyReal_skewedBinPMF_lt_log_two {α : ℝ} (hα : 0 < α) :
    pmfRenyiEntropyReal α skewedBinPMF < Real.log 2 := by
  by_cases h1 : α = 1
  · subst h1
    rw [pmfRenyiEntropyReal_one, pmfShannonEntropyReal_def, Fin.sum_univ_two,
      skewedBinPMF_toReal_zero, skewedBinPMF_toReal_one, Real.negMulLog, Real.negMulLog]
    have hprod : 4 * Real.log 2 + 3 * Real.log (3 / 4 : ℝ) + Real.log (1 / 4 : ℝ) =
        Real.log (27 / 16 : ℝ) := by
      have h2 : (4 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (4 : ℕ)) := by rw [Real.log_pow]; ring
      have h3 : (3 : ℝ) * Real.log (3 / 4 : ℝ) = Real.log ((3 / 4 : ℝ) ^ (3 : ℕ)) := by
        rw [Real.log_pow]; ring
      rw [h2, h3, ← Real.log_mul (by positivity) (by positivity),
        ← Real.log_mul (by positivity) (by positivity)]
      congr 1; norm_num
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 27 / 16)]
  · rw [pmfRenyiEntropyReal_of_ne hα.ne' h1, Fin.sum_univ_two,
      skewedBinPMF_toReal_zero, skewedBinPMF_toReal_one]
    have hsum_pos : 0 < (3 / 4 : ℝ) ^ α + (1 / 4 : ℝ) ^ α :=
      add_pos (Real.rpow_pos_of_pos (by norm_num) α) (Real.rpow_pos_of_pos (by norm_num) α)
    have h2_pow : (2 : ℝ) * (1 / 2 : ℝ) ^ α = (2 : ℝ) ^ (1 - α) := by
      rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num)]
      nth_rw 1 [← Real.rpow_one (2 : ℝ)]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_eq_add_neg]
    have hmid : (1 / 2 : ℝ) * (3 / 4 : ℝ) + (1 / 2 : ℝ) * (1 / 4 : ℝ) = 1 / 2 := by norm_num
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · have hsc := (Real.strictConcaveOn_rpow hα hlt).2
        (show (3 / 4 : ℝ) ∈ Set.Ici 0 by norm_num) (show (1 / 4 : ℝ) ∈ Set.Ici 0 by norm_num)
        (by norm_num : (3 / 4 : ℝ) ≠ 1 / 4) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
      simp only [smul_eq_mul, hmid] at hsc
      have hlog_lt : Real.log ((3 / 4 : ℝ) ^ α + (1 / 4 : ℝ) ^ α) < (1 - α) * Real.log 2 := by
        rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
        exact Real.log_lt_log hsum_pos (by rw [← h2_pow]; linarith)
      have hmul := mul_lt_mul_of_pos_left hlog_lt (inv_pos.2 (sub_pos.2 hlt))
      rwa [← mul_assoc, inv_mul_cancel₀ (sub_pos.2 hlt).ne', one_mul] at hmul
    · have hsc := (strictConvexOn_rpow hgt).2
        (show (3 / 4 : ℝ) ∈ Set.Ici 0 by norm_num) (show (1 / 4 : ℝ) ∈ Set.Ici 0 by norm_num)
        (by norm_num : (3 / 4 : ℝ) ≠ 1 / 4) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
      simp only [smul_eq_mul, hmid] at hsc
      have hlog_gt : (1 - α) * Real.log 2 < Real.log ((3 / 4 : ℝ) ^ α + (1 / 4 : ℝ) ^ α) := by
        rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
        exact Real.log_lt_log (Real.rpow_pos_of_pos (by norm_num) _) (by rw [← h2_pow]; linarith)
      have hmul := mul_lt_mul_of_neg_left hlog_gt (inv_neg''.2 (sub_neg.2 hgt))
      rwa [← mul_assoc, inv_mul_cancel₀ (sub_neg.2 hgt).ne, one_mul] at hmul

/-- For every strictly positive finite order $\alpha > 0$, elementary $\alpha$-leakage can be
strictly negative even on a full-support prior and positive-probability output. -/
theorem exists_elemLeakage_neg {α : ℝ} (hα : 0 < α) :
    ∃ (p : PMF (Fin 2)) (W : DiscreteChannel (Fin 2) (Fin 2))
      (K : DiscreteChannel (Fin 2) (Fin 2)) (y : Fin 2),
      (∀ x, p x ≠ 0) ∧
      y ∈ suppFinset (channelOutputPMF p W) ∧
      elemLeakage α (attrPriorPMF p K) (attrPosteriorPMF p W K y) < 0 := by
  refine ⟨skewedBinPMF, skewBalancingChannel, PMF.pure, 1, skewedBinPMF_ne_zero,
    mem_suppFinset_iff_ne_zero.2 channelOutput_skewBalancing_one_ne_zero, ?_⟩
  rw [attrPriorPMF_def, attrPosteriorPMF_def, channelOutputPMF_pure, channelOutputPMF_pure,
    elemLeakage_def]
  have hpost_ent : pmfRenyiEntropyReal α (posteriorPMF skewedBinPMF skewBalancingChannel 1) =
      Real.log 2 := by
    by_cases h1 : α = 1
    · subst h1
      rw [pmfRenyiEntropyReal_one, pmfShannonEntropyReal_def, Fin.sum_univ_two,
        toReal_posterior_skewBalancing_one 0, toReal_posterior_skewBalancing_one 1,
        Real.negMulLog, one_div, Real.log_inv]
      ring
    · rw [pmfRenyiEntropyReal_of_ne hα.ne' h1, Fin.sum_univ_two,
        toReal_posterior_skewBalancing_one 0, toReal_posterior_skewBalancing_one 1]
      have h2 : (1 / 2 : ℝ) ^ α + (1 / 2 : ℝ) ^ α = (2 : ℝ) ^ (1 - α) := by
        rw [← two_mul, one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_neg (by norm_num)]
        nth_rw 1 [← Real.rpow_one (2 : ℝ)]
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_eq_add_neg]
      rw [h2, Real.log_rpow (by norm_num : (0 : ℝ) < 2), ← mul_assoc,
        inv_mul_cancel₀ (sub_ne_zero.2 (Ne.symm h1)), one_mul]
  rw [hpost_ent]
  linarith [pmfRenyiEntropyReal_skewedBinPMF_lt_log_two hα]

/-- Order-$\infty$ elementary leakage can also be strictly negative on a full-support prior and
positive-probability output. -/
theorem exists_elemLeakageTop_neg :
    ∃ (p : PMF (Fin 2)) (W : DiscreteChannel (Fin 2) (Fin 2))
      (K : DiscreteChannel (Fin 2) (Fin 2)) (y : Fin 2),
      (∀ x, p x ≠ 0) ∧
      y ∈ suppFinset (channelOutputPMF p W) ∧
      elemLeakageTop (attrPriorPMF p K) (attrPosteriorPMF p W K y) < 0 := by
  refine ⟨skewedBinPMF, skewBalancingChannel, PMF.pure, 1, skewedBinPMF_ne_zero,
    mem_suppFinset_iff_ne_zero.2 channelOutput_skewBalancing_one_ne_zero, ?_⟩
  rw [attrPriorPMF_def, attrPosteriorPMF_def, channelOutputPMF_pure, channelOutputPMF_pure,
    elemLeakageTop_eq_log_sup_div]
  have hsup_p : Finset.sup' Finset.univ
      ⟨(suppFinset_nonempty skewedBinPMF).choose, Finset.mem_univ _⟩
      (fun x : Fin 2 ↦ (skewedBinPMF x).toReal) = 3 / 4 := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun x _ ↦ ?_
      fin_cases x
      · change (skewedBinPMF 0).toReal ≤ 3 / 4; rw [skewedBinPMF_toReal_zero]
      · change (skewedBinPMF 1).toReal ≤ 3 / 4; rw [skewedBinPMF_toReal_one]; norm_num
    · rw [← skewedBinPMF_toReal_zero]
      exact Finset.le_sup' (fun x : Fin 2 ↦ (skewedBinPMF x).toReal) (Finset.mem_univ 0)
  have hsup_r : Finset.sup' Finset.univ
      ⟨(suppFinset_nonempty (posteriorPMF skewedBinPMF skewBalancingChannel 1)).choose,
        Finset.mem_univ _⟩
      (fun x : Fin 2 ↦ (posteriorPMF skewedBinPMF skewBalancingChannel 1 x).toReal) = 1 / 2 := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun x _ ↦ (toReal_posterior_skewBalancing_one x).le
    · rw [← toReal_posterior_skewBalancing_one 0]
      exact Finset.le_sup'
        (fun x : Fin 2 ↦ (posteriorPMF skewedBinPMF skewBalancingChannel 1 x).toReal)
        (Finset.mem_univ 0)
  rw [hsup_r, hsup_p]
  exact Real.log_neg (by norm_num) (by norm_num)

private lemma attrPosteriorPMF_unit_eq [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y) :
    attrPosteriorPMF p W (fun _ ↦ PMF.pure ()) y = attrPriorPMF p (fun _ ↦ PMF.pure ()) := by
  ext u
  cases u
  rw [attrPosteriorPMF_def, attrPriorPMF_def, channelOutputPMF_apply_fintype,
    channelOutputPMF_apply_fintype]
  simp only [PMF.pure_apply_self, mul_one]
  have h1 : ∑ x : X, posteriorPMF p W y x = 1 := by
    simpa [tsum_fintype] using (posteriorPMF p W y).tsum_coe
  have h2 : ∑ x : X, p x = 1 := by simpa [tsum_fintype] using p.tsum_coe
  rw [h1, h2]

/-- Every channel and prior admits a trivial `Unit`-valued attribute with zero elementary
$\alpha$-leakage. -/
theorem exists_elemLeakage_eq_zero [Fintype X] (α : ℝ) (p : PMF X) (W : DiscreteChannel X Y)
    (y : Y) :
    ∃ K : DiscreteChannel X Unit,
      elemLeakage α (attrPriorPMF p K) (attrPosteriorPMF p W K y) = 0 :=
  ⟨fun _ ↦ PMF.pure (), by rw [attrPosteriorPMF_unit_eq, elemLeakage_self]⟩

/-- Every channel and prior admits a trivial `Unit`-valued attribute with zero order-$\infty$
elementary leakage. -/
theorem exists_elemLeakageTop_eq_zero [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y) :
    ∃ K : DiscreteChannel X Unit,
      elemLeakageTop (attrPriorPMF p K) (attrPosteriorPMF p W K y) = 0 :=
  ⟨fun _ ↦ PMF.pure (), by rw [attrPosteriorPMF_unit_eq, elemLeakageTop_self]⟩

/-! ### 4. Remark 2: disproof of the literal inequality and valid sharp bounds -/

private lemma skewedBinPMF_exp_strict_ineq {β : ℝ} (hβ : β ≠ 1) :
    -(β - 1) * pmfRenyiEntropyReal 1 skewedBinPMF <
      Real.log ((3 / 4 : ℝ) ^ β + (1 / 4 : ℝ) ^ β) := by
  have hne : (β - 1) * Real.log (3 / 4 : ℝ) ≠ (β - 1) * Real.log (1 / 4 : ℝ) := by
    intro h
    have hlog := mul_left_cancel₀ (sub_ne_zero.2 hβ) h
    linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 3 / 4)]
  have hsc := strictConvexOn_exp.2 (Set.mem_univ ((β - 1) * Real.log (3 / 4 : ℝ)))
    (Set.mem_univ ((β - 1) * Real.log (1 / 4 : ℝ))) hne
    (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (3 / 4 : ℝ) + 1 / 4 = 1)
  simp only [smul_eq_mul] at hsc
  have hlhs : (3 / 4 : ℝ) * ((β - 1) * Real.log (3 / 4 : ℝ)) +
      (1 / 4 : ℝ) * ((β - 1) * Real.log (1 / 4 : ℝ)) =
      -(β - 1) * pmfRenyiEntropyReal 1 skewedBinPMF := by
    rw [pmfRenyiEntropyReal_one, pmfShannonEntropyReal_def, Fin.sum_univ_two,
      skewedBinPMF_toReal_zero, skewedBinPMF_toReal_one, Real.negMulLog, Real.negMulLog]
    ring
  have hrhs1 : (3 / 4 : ℝ) * Real.exp ((β - 1) * Real.log (3 / 4 : ℝ)) = (3 / 4 : ℝ) ^ β := by
    rw [mul_comm (β - 1), ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
    nth_rw 1 [← Real.rpow_one (3 / 4 : ℝ)]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3 / 4), add_sub_cancel]
  have hrhs2 : (1 / 4 : ℝ) * Real.exp ((β - 1) * Real.log (1 / 4 : ℝ)) = (1 / 4 : ℝ) ^ β := by
    rw [mul_comm (β - 1), ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    nth_rw 1 [← Real.rpow_one (1 / 4 : ℝ)]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 4), add_sub_cancel]
  rw [hlhs, hrhs1, hrhs2] at hsc
  exact (Real.lt_log_iff_exp_lt
    (add_pos (Real.rpow_pos_of_pos (by norm_num) β) (Real.rpow_pos_of_pos (by norm_num) β))).2 hsc

/-- For every $\alpha \in (0, 1)$, Arimoto mutual information of an attribute can strictly exceed
Sibson mutual information of the input channel on a full-support prior. -/
theorem exists_arimoto_gt_sibson_of_lt_one {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ (p : PMF (Fin 2)) (W : DiscreteChannel (Fin 2) (Fin 2))
      (K : DiscreteChannel (Fin 2) (Fin 2)),
      (∀ x, p x ≠ 0) ∧
      pmfSibsonMutualInfo α p W <
        pmfArimotoMutualInfo α (attrPriorPMF p K) (attrChannel p W K) := by
  refine ⟨skewedBinPMF, PMF.pure, PMF.pure, skewedBinPMF_ne_zero, ?_⟩
  rw [attrPriorPMF_def, channelOutputPMF_pure,
    attrChannel_pure_of_full_support skewedBinPMF_ne_zero]
  have hS : pmfSibsonMutualInfo α skewedBinPMF PMF.pure =
      pmfRenyiEntropyReal α⁻¹ skewedBinPMF := by
    have hinv_ne1 : α⁻¹ ≠ 1 := fun h ↦ hα₁.ne (inv_eq_one.1 h)
    rw [pmfSibsonMutualInfo_of_ne hα₀.ne' hα₁.ne, pmfSibsonPartition_def,
      pmfRenyiEntropyReal_of_ne (inv_ne_zero hα₀.ne') hinv_ne1]
    have hpart : ∑ y : Fin 2, (∑ x : Fin 2,
        (skewedBinPMF x).toReal * (PMF.pure x y).toReal ^ α) ^ α⁻¹ =
        ∑ y : Fin 2, (skewedBinPMF y).toReal ^ α⁻¹ := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_eq_single y]
      · simp
      · intro x _ hne; simp [PMF.pure_apply, Ne.symm hne, Real.zero_rpow hα₀.ne']
      · intro hy; exact absurd (Finset.mem_univ y) hy
    rw [hpart]
    congr 1
    field_simp [hα₀.ne', (sub_ne_zero.2 hα₁.ne)]
  have hA : pmfArimotoMutualInfo α skewedBinPMF PMF.pure =
      pmfRenyiEntropyReal α skewedBinPMF := by
    rw [pmfArimotoMutualInfo_def, pmfArimotoCondEntropy_of_ne hα₀.ne' hα₁.ne]
    have hsum1 : ∑ y : Fin 2, (channelOutputPMF skewedBinPMF PMF.pure y).toReal *
        (escortPartition α (posteriorPMF skewedBinPMF PMF.pure y)) ^ α⁻¹ = 1 := by
      rw [channelOutputPMF_pure]
      calc
        ∑ y : Fin 2, (skewedBinPMF y).toReal *
            (escortPartition α (posteriorPMF skewedBinPMF PMF.pure y)) ^ α⁻¹
            = ∑ y : Fin 2, (skewedBinPMF y).toReal :=
              Finset.sum_congr rfl fun y _ ↦ by
                rw [posteriorPMF_pure_of_ne_zero (skewedBinPMF_ne_zero y),
                  escortPartition_eq_sum_suppFinset, suppFinset_pure, Finset.sum_singleton]; simp
        _ = 1 := sum_toReal_pmf skewedBinPMF
    simp [hsum1]
  rw [hS, hA]
  have hinv_gt1 : 1 < α⁻¹ := (one_lt_inv₀ hα₀).2 hα₁
  have hlt1 : pmfRenyiEntropyReal α⁻¹ skewedBinPMF < pmfRenyiEntropyReal 1 skewedBinPMF := by
    rw [pmfRenyiEntropyReal_of_ne (inv_ne_zero hα₀.ne') hinv_gt1.ne', Fin.sum_univ_two,
      skewedBinPMF_toReal_zero, skewedBinPMF_toReal_one]
    have hmul := mul_lt_mul_of_neg_left (skewedBinPMF_exp_strict_ineq hinv_gt1.ne')
      (inv_neg''.2 (sub_neg.2 hinv_gt1))
    rw [show -(α⁻¹ - 1) = 1 - α⁻¹ by ring, ← mul_assoc,
      inv_mul_cancel₀ (sub_neg.2 hinv_gt1).ne, one_mul] at hmul
    exact hmul
  have hlt2 : pmfRenyiEntropyReal 1 skewedBinPMF < pmfRenyiEntropyReal α skewedBinPMF := by
    rw [pmfRenyiEntropyReal_of_ne hα₀.ne' hα₁.ne, Fin.sum_univ_two,
      skewedBinPMF_toReal_zero, skewedBinPMF_toReal_one]
    have hmul := mul_lt_mul_of_pos_left (skewedBinPMF_exp_strict_ineq hα₁.ne)
      (inv_pos.2 (sub_pos.2 hα₁))
    rw [show -(α - 1) = 1 - α by ring, ← mul_assoc,
      inv_mul_cancel₀ (sub_pos.2 hα₁).ne', one_mul] at hmul
    exact hmul
  exact hlt1.trans hlt2

private lemma isProbDist_mergePrior : IsProbDist ![(3 / 10 : ℝ), 3 / 10, 2 / 5] := by
  rw [isProbDist_iff]
  refine ⟨fun x ↦ ?_, by rw [Fin.sum_univ_three]; norm_num⟩
  fin_cases x <;> norm_num

private def mergePrior : PMF (Fin 3) := isProbDist_mergePrior.toPMF

private lemma mergePrior_toReal_zero : (mergePrior 0).toReal = 3 / 10 :=
  isProbDist_mergePrior.toReal_toPMF_apply 0

private lemma mergePrior_toReal_one : (mergePrior 1).toReal = 3 / 10 :=
  isProbDist_mergePrior.toReal_toPMF_apply 1

private lemma mergePrior_toReal_two : (mergePrior 2).toReal = 2 / 5 :=
  isProbDist_mergePrior.toReal_toPMF_apply 2

private lemma mergePrior_ne_zero (x : Fin 3) : mergePrior x ≠ 0 := by
  intro h0
  fin_cases x
  · have h := mergePrior_toReal_zero; simp only [Fin.zero_eta] at h0; simp [h0] at h; norm_num at h
  · have h := mergePrior_toReal_one; simp only [Fin.mk_one] at h0; simp [h0] at h; norm_num at h
  · have h := mergePrior_toReal_two
    have h2 : mergePrior 2 = 0 := h0
    simp [h2] at h; norm_num at h

private def mergeChannel : DiscreteChannel (Fin 3) (Fin 2)
  | 0 => PMF.pure 0
  | 1 => PMF.pure 0
  | 2 => PMF.pure 1

/-- At order $\alpha = 2$, Arimoto mutual information can strictly exceed Sibson mutual
information on a full-support prior over `Fin 3` and deterministic merging channel into `Fin 2`.
-/
theorem exists_arimoto_gt_sibson_two :
    ∃ (p : PMF (Fin 3)) (W : DiscreteChannel (Fin 3) (Fin 2))
      (K : DiscreteChannel (Fin 3) (Fin 3)),
      (∀ x, p x ≠ 0) ∧
      pmfSibsonMutualInfo 2 p W <
        pmfArimotoMutualInfo 2 (attrPriorPMF p K) (attrChannel p W K) := by
  refine ⟨mergePrior, mergeChannel, PMF.pure, mergePrior_ne_zero, ?_⟩
  rw [attrPriorPMF_def, channelOutputPMF_pure,
    attrChannel_pure_of_full_support mergePrior_ne_zero,
    pmfArimotoMutualInfo_eq_pmfSibsonMutualInfo_escortPMF (by norm_num) (by norm_num),
    pmfSibsonMutualInfo_of_ne (by norm_num) (by norm_num),
    pmfSibsonMutualInfo_of_ne (by norm_num) (by norm_num),
    pmfSibsonPartition_def, pmfSibsonPartition_def]
  have hpart_S : ∑ y : Fin 2, (∑ x : Fin 3,
      (mergePrior x).toReal * (mergeChannel x y).toReal ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ =
      Real.sqrt (3 / 5) + Real.sqrt (2 / 5) := by
    rw [Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three, mergePrior_toReal_zero,
      mergePrior_toReal_one, mergePrior_toReal_two]
    simp only [mergeChannel, PMF.pure_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
      ENNReal.toReal_one, ENNReal.toReal_zero, Real.one_rpow, mul_one, Real.sqrt_eq_rpow]
    norm_num [Real.zero_rpow]
  have hZ : escortPartition 2 mergePrior = 17 / 50 := by
    rw [escortPartition_of_ne_zero (by norm_num), Fin.sum_univ_three, mergePrior_toReal_zero,
      mergePrior_toReal_one, mergePrior_toReal_two]
    norm_num
  have hpart_A : ∑ y : Fin 2, (∑ x : Fin 3,
      (escortPMF 2 mergePrior x).toReal * (mergeChannel x y).toReal ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ =
      Real.sqrt (9 / 17) + Real.sqrt (8 / 17) := by
    rw [Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [toReal_escortPMF_apply, escortWeight_of_ne_zero (by norm_num : (2 : ℝ) ≠ 0), hZ,
      mergePrior_toReal_zero, mergePrior_toReal_one, mergePrior_toReal_two, mergeChannel,
      PMF.pure_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, ENNReal.toReal_one,
      ENNReal.toReal_zero, Real.one_rpow, mul_one, Real.sqrt_eq_rpow]
    norm_num [Real.zero_rpow]
  rw [hpart_S, hpart_A]
  have hS_pos : 0 < Real.sqrt (3 / 5) + Real.sqrt (2 / 5) := by positivity
  have hA_pos : 0 < Real.sqrt (9 / 17) + Real.sqrt (8 / 17) := by positivity
  have hsq : (Real.sqrt (3 / 5) + Real.sqrt (2 / 5)) ^ 2 <
      (Real.sqrt (9 / 17) + Real.sqrt (8 / 17)) ^ 2 := by
    have h1 : (Real.sqrt (3 / 5) + Real.sqrt (2 / 5)) ^ 2 = 1 + 2 * Real.sqrt (6 / 25) := by
      have hmul : Real.sqrt (3 / 5) * Real.sqrt (2 / 5) = Real.sqrt (6 / 25) := by
        rw [← Real.sqrt_mul (by norm_num)]; norm_num
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 5),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 5)]
    have h2 : (Real.sqrt (9 / 17) + Real.sqrt (8 / 17)) ^ 2 = 1 + 2 * Real.sqrt (72 / 289) := by
      have hmul : Real.sqrt (9 / 17) * Real.sqrt (8 / 17) = Real.sqrt (72 / 289) := by
        rw [← Real.sqrt_mul (by norm_num)]; norm_num
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 9 / 17),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8 / 17)]
    rw [h1, h2]
    linarith [Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 6 / 25)
      (by norm_num : (6 / 25 : ℝ) < 72 / 289)]
  have hlt_sum : Real.sqrt (3 / 5) + Real.sqrt (2 / 5) <
      Real.sqrt (9 / 17) + Real.sqrt (8 / 17) := by nlinarith
  exact mul_lt_mul_of_pos_left (Real.log_lt_log hS_pos hlt_sum) (by norm_num)

/-- Universal negation of the literal inequality
$I_\alpha^{\mathrm{A}}(P_U; P_{Y|U}) \le I_\alpha^{\mathrm{S}}(P_X; P_{Y|X})$ for all
$\alpha \in (0, 1)$ and at $\alpha = 2$. -/
theorem not_forall_arimoto_le_sibson {α : ℝ} (hα : (0 < α ∧ α < 1) ∨ α = 2) :
    ¬ ∀ (X Y U : Type) [Fintype X] [Fintype Y] [Fintype U] (p : PMF X),
      (∀ x, p x ≠ 0) →
      ∀ (W : DiscreteChannel X Y) (K : DiscreteChannel X U),
        pmfArimotoMutualInfo α (attrPriorPMF p K) (attrChannel p W K) ≤
          pmfSibsonMutualInfo α p W := by
  intro hall
  rcases hα with ⟨hα₀, hα₁⟩ | rfl
  · obtain ⟨p, W, K, hp, hlt⟩ := exists_arimoto_gt_sibson_of_lt_one hα₀ hα₁
    exact (not_le_of_gt hlt) (hall (Fin 2) (Fin 2) (Fin 2) p hp W K)
  · obtain ⟨p, W, K, hp, hlt⟩ := exists_arimoto_gt_sibson_two
    exact (not_le_of_gt hlt) (hall (Fin 3) (Fin 2) (Fin 3) p hp W K)

private lemma pmfArimotoMutualInfo_one_eq_pmfSibsonMutualInfo_one [Fintype U] [Fintype Y]
    (pU : PMF U) (V : DiscreteChannel U Y) :
    pmfArimotoMutualInfo 1 pU V = pmfSibsonMutualInfo 1 pU V := by
  rw [pmfArimotoMutualInfo_def, pmfRenyiEntropyReal_one, pmfArimotoCondEntropy_one,
    pmfSibsonMutualInfo_one]
  have hkl : ∀ y : Y,
      (channelOutputPMF pU V y).toReal * pmfRenyiDiv 1 (posteriorPMF pU V y) pU =
      -(channelOutputPMF pU V y).toReal * pmfRenyiEntropyReal 1 (posteriorPMF pU V y) -
        ∑ u : U, (pU u).toReal * (V u y).toReal * Real.log (pU u).toReal := fun y ↦ by
    rw [pmfRenyiDiv_one, pmfRenyiEntropyReal_one, discreteKLDiv_eq_sum, pmfShannonEntropyReal_def,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hru : posteriorPMF pU V y u = 0
    · have hmul0 : (pU u).toReal * (V u y).toReal = 0 := by
        rw [← mul_toReal_posteriorPMF_apply, hru, ENNReal.toReal_zero, mul_zero]
      simp [hru, hmul0, Real.negMulLog]
    · have hpu : pU u ≠ 0 := support_posteriorPMF_subset pU V y hru
      have hr_pos : 0 < (posteriorPMF pU V y u).toReal :=
        ENNReal.toReal_pos hru ((posteriorPMF pU V y).apply_ne_top u)
      have hp_pos : 0 < (pU u).toReal := ENNReal.toReal_pos hpu (pU.apply_ne_top u)
      rw [Real.log_div hr_pos.ne' hp_pos.ne', Real.negMulLog, ← mul_toReal_posteriorPMF_apply]
      ring
  simp_rw [hkl, Finset.sum_sub_distrib, neg_mul, Finset.sum_neg_distrib]
  have hswap : ∑ y : Y, ∑ u : U, (pU u).toReal * (V u y).toReal * Real.log (pU u).toReal =
      -pmfShannonEntropyReal pU := by
    rw [Finset.sum_comm, pmfShannonEntropyReal_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hsumV : ∑ y : Y, (pU u).toReal * (V u y).toReal * Real.log (pU u).toReal =
        (pU u).toReal * Real.log (pU u).toReal * ∑ y : Y, (V u y).toReal := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hsumV, sum_toReal_pmf, mul_one, Real.negMulLog]
    ring
  rw [hswap]
  ring

/-- Data processing at order $\alpha = 1$: for any Markov chain $U - X - Y$,
$I_1^{\mathrm{A}}(P_U; P_{Y|U}) \le I_1^{\mathrm{S}}(P_X; P_{Y|X})$. -/
theorem pmfArimotoMutualInfo_one_le_pmfSibsonMutualInfo [Fintype X] [Fintype Y] [Fintype U]
    (p : PMF X) (W : DiscreteChannel X Y) (K : DiscreteChannel X U) :
    pmfArimotoMutualInfo 1 (attrPriorPMF p K) (attrChannel p W K) ≤
      pmfSibsonMutualInfo 1 p W := by
  rw [pmfArimotoMutualInfo_one_eq_pmfSibsonMutualInfo_one, pmfSibsonMutualInfo_one,
    pmfSibsonMutualInfo_one, channelOutputPMF_attrChannel]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rw [posteriorPMF_attrChannel, attrPosteriorPMF_def, attrPriorPMF_def]
  exact mul_le_mul_of_nonneg_left
    (pmfRenyiDiv_bind_le zero_le_one (support_posteriorPMF_subset p W y) K) ENNReal.toReal_nonneg

private lemma pmfSibsonPartition_pos [Fintype X] [Fintype Y] (α : ℝ) (p : PMF X)
    (W : DiscreteChannel X Y) :
    0 < pmfSibsonPartition α p W := by
  rw [pmfSibsonPartition_def]
  obtain ⟨x₀, hx₀⟩ := suppFinset_nonempty p
  obtain ⟨y₀, hy₀⟩ := suppFinset_nonempty (W x₀)
  have hterm : 0 < (∑ x : X, (p x).toReal * (W x y₀).toReal ^ α) ^ α⁻¹ := by
    refine Real.rpow_pos_of_pos ?_ _
    refine (mul_pos (mem_suppFinset_iff.1 hx₀)
      (Real.rpow_pos_of_pos (mem_suppFinset_iff.1 hy₀) α)).trans_le ?_
    exact Finset.single_le_sum (f := fun x : X ↦ (p x).toReal * (W x y₀).toReal ^ α)
      (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg α))
      (Finset.mem_univ x₀)
  exact hterm.trans_le (Finset.single_le_sum
    (f := fun y : Y ↦ (∑ x : X, (p x).toReal * (W x y).toReal ^ α) ^ α⁻¹)
    (fun _ _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg α)) _)
    (Finset.mem_univ y₀))

/-- Input-side data processing inequality for Sibson mutual information: for any $\alpha > 0$ with
$\alpha \ne 1$, pre-processing channel `R : DiscreteChannel U X`, and channel
`W : DiscreteChannel X Y`,
$I_\alpha^{\mathrm{S}}(Q_U; R \circ W) \le I_\alpha^{\mathrm{S}}(Q_U \circ R; W)$. -/
theorem pmfSibsonMutualInfo_comp_le [Fintype U] [Fintype X] [Fintype Y] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≠ 1) (qU : PMF U) (R : DiscreteChannel U X)
    (W : DiscreteChannel X Y) :
    pmfSibsonMutualInfo α qU (fun u ↦ channelOutputPMF (R u) W) ≤
      pmfSibsonMutualInfo α (channelOutputPMF qU R) W := by
  rw [pmfSibsonMutualInfo_of_ne hα₀.ne' hα₁, pmfSibsonMutualInfo_of_ne hα₀.ne' hα₁]
  have hP1_pos : 0 < pmfSibsonPartition α qU (fun u ↦ channelOutputPMF (R u) W) :=
    pmfSibsonPartition_pos α qU _
  have hP2_pos : 0 < pmfSibsonPartition α (channelOutputPMF qU R) W :=
    pmfSibsonPartition_pos α _ W
  have hrearrange : ∀ y : Y,
      ∑ u : U, (qU u).toReal * ∑ x : X, (R u x).toReal * (W x y).toReal ^ α =
      ∑ x : X, (channelOutputPMF qU R x).toReal * (W x y).toReal ^ α := fun y ↦ by
    calc
      ∑ u : U, (qU u).toReal * ∑ x : X, (R u x).toReal * (W x y).toReal ^ α
          = ∑ u : U, ∑ x : X, (qU u).toReal * (R u x).toReal * (W x y).toReal ^ α := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ by ring
      _ = ∑ x : X, (∑ u : U, (qU u).toReal * (R u x).toReal) * (W x y).toReal ^ α := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ ↦ by rw [Finset.sum_mul]
      _ = ∑ x : X, (channelOutputPMF qU R x).toReal * (W x y).toReal ^ α :=
            Finset.sum_congr rfl fun x _ ↦ by rw [toReal_channelOutputPMF_apply]
  rcases lt_or_gt_of_ne hα₁ with hlt | hgt
  · have hpart_ge : pmfSibsonPartition α (channelOutputPMF qU R) W ≤
        pmfSibsonPartition α qU (fun u ↦ channelOutputPMF (R u) W) := by
      rw [pmfSibsonPartition_def, pmfSibsonPartition_def]
      refine Finset.sum_le_sum fun y _ ↦ Real.rpow_le_rpow
        (Finset.sum_nonneg fun _ _ ↦
          mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg α))
        ?_ (inv_nonneg.2 hα₀.le)
      rw [← hrearrange y]
      refine Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hj := (Real.concaveOn_rpow hα₀.le hlt.le).le_map_sum
        (t := Finset.univ) (w := fun x : X ↦ (R u x).toReal) (p := fun x : X ↦ (W x y).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (sum_toReal_pmf (R u)) (fun _ _ ↦ ENNReal.toReal_nonneg)
      simpa only [smul_eq_mul, toReal_channelOutputPMF_apply] using hj
    have hcoef : α / (α - 1) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hα₀.le (sub_nonpos.2 hlt.le)
    exact mul_le_mul_of_nonpos_left (Real.log_le_log hP2_pos hpart_ge) hcoef
  · have hpart_le : pmfSibsonPartition α qU (fun u ↦ channelOutputPMF (R u) W) ≤
        pmfSibsonPartition α (channelOutputPMF qU R) W := by
      rw [pmfSibsonPartition_def, pmfSibsonPartition_def]
      refine Finset.sum_le_sum fun y _ ↦ Real.rpow_le_rpow
        (Finset.sum_nonneg fun _ _ ↦
          mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg α))
        ?_ (inv_nonneg.2 hα₀.le)
      rw [← hrearrange y]
      refine Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hj := (convexOn_rpow hgt.le).map_sum_le
        (t := Finset.univ) (w := fun x : X ↦ (R u x).toReal) (p := fun x : X ↦ (W x y).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (sum_toReal_pmf (R u)) (fun _ _ ↦ ENNReal.toReal_nonneg)
      simpa only [smul_eq_mul, toReal_channelOutputPMF_apply] using hj
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hP1_pos hpart_le)
      (div_nonneg hα₀.le (sub_nonneg.2 hgt.le))

/-- Sharp universal capacity bound: for every order $\alpha > 0$ and every Markov chain
$U - X - Y$, the Arimoto mutual information of the attribute is bounded above by the Rényi
capacity of the channel $W$:
$I_\alpha^{\mathrm{A}}(P_U; P_{Y|U}) \le C_\alpha(P_{Y|X})$. -/
theorem pmfArimotoMutualInfo_attr_le_renyiCapacity [Fintype X] [Fintype Y] [Fintype U]
    {α : ℝ} (hα : 0 < α) (p : PMF X) (W : DiscreteChannel X Y) (K : DiscreteChannel X U) :
    pmfArimotoMutualInfo α (attrPriorPMF p K) (attrChannel p W K) ≤ renyiCapacity α W := by
  by_cases h1 : α = 1
  · subst h1
    exact (pmfArimotoMutualInfo_one_le_pmfSibsonMutualInfo p W K).trans
      (pmfSibsonMutualInfo_le_renyiCapacity zero_le_one p W)
  · rw [pmfArimotoMutualInfo_eq_pmfSibsonMutualInfo_escortPMF hα h1, attrChannel_def]
    exact (pmfSibsonMutualInfo_comp_le hα h1 (escortPMF α (attrPriorPMF p K))
      (fun u ↦ posteriorPMF p K u) W).trans
      (pmfSibsonMutualInfo_le_renyiCapacity hα.le _ W)

end Papers.arxiv_2510_06622
