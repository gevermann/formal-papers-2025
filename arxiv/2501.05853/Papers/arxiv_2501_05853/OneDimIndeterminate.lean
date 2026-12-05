module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kovalyov,
   "Multidimensional moment problem and diagonal Schur algorithm",
   arXiv:2501.05853 (2025-01-10), https://arxiv.org/abs/2501.05853.
   Original paper copyright (c) 2025 Ivan Kovalyov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2501_05853.OneDimFullStieltjes

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Full 1D Stieltjes Moment Problem: Indeterminate Parametrization and Equivalence

This module completes the 1D Stieltjes moment theory in the indeterminate case
(`arXiv:2501.05853v1`, Sections 1–2) under standard Lean axioms on top of `OneDimFullStieltjes`.

## Main declarations (inside `namespace Papers.«arxiv-2501.05853»`)

* `resolventMatrixInf_mobiusAct_extNonnegReals`: locally uniform convergence `mobiusAct (W_{2N} w) τ
  → mobiusAct (W_∞ w) τ` on `TauCeti.extNonnegReals`, Kac–Krein class membership, and finite
  `γ = 0` representing measures for all constant parameters `τ ∈ [0, ∞) ∪ {∞}`.
* `stieltjes_indeterminate_param_realization`: every constant parameter `τ ∈ [0, ∞) ∪ {∞}`
  yields a finite Borel measure `ν_τ` realizing all moments `HasFullMoments1D ν_τ s` whose
  Stieltjes transform equals `(mobiusAct (W_∞ w) τ).elim 0 id` on `extNonnegReals`.
* `stieltjes_indeterminate_of_summable`, `stieltjes_1D_indeterminate_iff`: distinctness
  `ν_{τ₁} ≠ ν_{τ₂}`, Hamburger-series summability bridge, and the complete 1D Stieltjes
  indeterminacy characterization.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_05853

open Asymptotics Complex Filter MeasureTheory Metric Polynomial Set Topology
open scoped ComplexConjugate ENNReal NNReal OnePoint

/-! ### 1. Locally Uniform Quotient Convergence and Finite Convergent Realizations -/

section QuotientsAndConvergents

private lemma tendstoLocallyUniformlyOn_mul_const {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {s : Set ℂ}
    (hF : TendstoLocallyUniformlyOn F f atTop s) (c : ℂ) :
    TendstoLocallyUniformlyOn (fun N w ↦ F N w * c) (fun w ↦ f w * c) atTop s := by
  rw [Metric.tendstoLocallyUniformlyOn_iff] at hF ⊢
  intro ε hε x hx
  by_cases hc : c = 0
  · subst hc
    refine ⟨s, self_mem_nhdsWithin, Eventually.of_forall fun _ _ _ ↦ ?_⟩
    simpa using hε
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    obtain ⟨t, ht, hnt⟩ := hF (ε / ‖c‖) (div_pos hε hc_pos) x hx
    refine ⟨t, ht, hnt.mono fun N hN y hy ↦ ?_⟩
    have hd := hN y hy
    rw [dist_eq_norm] at hd ⊢
    rw [← sub_mul, norm_mul]
    calc
      ‖f y - F N y‖ * ‖c‖ < (ε / ‖c‖) * ‖c‖ := mul_lt_mul_of_pos_right hd hc_pos
      _ = ε := div_mul_cancel₀ ε hc_pos.ne'

private lemma tendstoLocallyUniformlyOn_div_of_ne_zero {numSeq denSeq : ℕ → ℂ → ℂ}
    {numInf denInf : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s)
    (hnum : TendstoLocallyUniformlyOn numSeq numInf atTop s)
    (hden : TendstoLocallyUniformlyOn denSeq denInf atTop s)
    (hnum_cont : ContinuousOn numInf s) (hden_cont : ContinuousOn denInf s)
    (hden_ne : ∀ w ∈ s, denInf w ≠ 0) :
    TendstoLocallyUniformlyOn (fun N w ↦ numSeq N w / denSeq N w)
      (fun w ↦ numInf w / denInf w) atTop s := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hs] at hnum hden ⊢
  intro K hKs hK
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · simp [tendstoUniformlyOn_empty]
  have hden_cont_K : ContinuousOn (fun w ↦ ‖denInf w‖) K := (hden_cont.mono hKs).norm
  have hnum_cont_K : ContinuousOn (fun w ↦ ‖numInf w‖) K := (hnum_cont.mono hKs).norm
  obtain ⟨w₀, hw₀, hw₀_min⟩ := hK.exists_isMinOn hK_ne hden_cont_K
  obtain ⟨w₁, hw₁, hw₁_max⟩ := hK.exists_isMaxOn hK_ne hnum_cont_K
  set δ : ℝ := ‖denInf w₀‖
  have hδ : 0 < δ := norm_pos_iff.mpr (hden_ne w₀ (hKs hw₀))
  set M : ℝ := ‖numInf w₁‖
  have hM : 0 ≤ M := norm_nonneg _
  have hnumK := Metric.tendstoUniformlyOn_iff.mp (hnum K hKs hK)
  have hdenK := Metric.tendstoUniformlyOn_iff.mp (hden K hKs hK)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hε1 : 0 < (δ / 2) * (ε / 2) := by positivity
  have hε2 : 0 < min (δ / 2) ((δ ^ 2 / (2 * (M + 1))) * (ε / 2)) := by positivity
  filter_upwards [hnumK ((δ / 2) * (ε / 2)) hε1,
    hdenK (min (δ / 2) ((δ ^ 2 / (2 * (M + 1))) * (ε / 2))) hε2] with N hNnum hNden w hw
  have hden_lb : δ ≤ ‖denInf w‖ := hw₀_min hw
  have hnum_ub : ‖numInf w‖ ≤ M := hw₁_max hw
  have hdn_dist : ‖denInf w - denSeq N w‖ < min (δ / 2) ((δ ^ 2 / (2 * (M + 1))) * (ε / 2)) := by
    simpa [dist_eq_norm] using hNden w hw
  have hdn_half : ‖denInf w - denSeq N w‖ < δ / 2 := lt_of_lt_of_le hdn_dist (min_le_left _ _)
  have hdenSeq_lb : δ / 2 ≤ ‖denSeq N w‖ := by
    have htri := norm_sub_norm_le (denInf w) (denSeq N w)
    linarith
  have hdenSeq_ne : denSeq N w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hdenSeq_lb; linarith
  have hdenInf_ne : denInf w ≠ 0 := hden_ne w (hKs hw)
  have hdiff_eq : numInf w / denInf w - numSeq N w / denSeq N w =
      ((numInf w - numSeq N w) * denInf w + numInf w * (denSeq N w - denInf w)) /
        (denInf w * denSeq N w) := by
    field_simp [hdenInf_ne, hdenSeq_ne]; ring
  have hnum_dist : ‖numInf w - numSeq N w‖ < (δ / 2) * (ε / 2) := by
    simpa [dist_eq_norm] using hNnum w hw
  have hdn_eps : ‖denSeq N w - denInf w‖ < (δ ^ 2 / (2 * (M + 1))) * (ε / 2) := by
    rw [norm_sub_rev]; exact lt_of_lt_of_le hdn_dist (min_le_right _ _)
  rw [dist_eq_norm, hdiff_eq, norm_div]
  have hden_prod : δ * (δ / 2) ≤ ‖denInf w * denSeq N w‖ := by
    rw [norm_mul]
    exact mul_le_mul hden_lb hdenSeq_lb (by positivity) (by positivity)
  have hden_prod_pos : 0 < ‖denInf w * denSeq N w‖ := by
    have : 0 < δ * (δ / 2) := by positivity
    linarith
  have hterm1 : ‖(numInf w - numSeq N w) * denInf w‖ / ‖denInf w * denSeq N w‖ < ε / 2 := by
    have h1 : ‖(numInf w - numSeq N w) * denInf w‖ / ‖denInf w * denSeq N w‖ =
        ‖numInf w - numSeq N w‖ / ‖denSeq N w‖ := by
      rw [norm_mul, norm_mul, mul_comm ‖denInf w‖,
        mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hdenInf_ne)]
    rw [h1, div_lt_iff₀ (lt_of_lt_of_le (by positivity) hdenSeq_lb)]
    calc
      ‖numInf w - numSeq N w‖ < (δ / 2) * (ε / 2) := hnum_dist
      _ = (ε / 2) * (δ / 2) := mul_comm _ _
      _ ≤ (ε / 2) * ‖denSeq N w‖ := mul_le_mul_of_nonneg_left hdenSeq_lb (by positivity)
  have hterm2 : ‖numInf w * (denSeq N w - denInf w)‖ / ‖denInf w * denSeq N w‖ < ε / 2 := by
    rw [div_lt_iff₀ hden_prod_pos, norm_mul]
    calc
      ‖numInf w‖ * ‖denSeq N w - denInf w‖ ≤ M * ‖denSeq N w - denInf w‖ :=
        mul_le_mul_of_nonneg_right hnum_ub (norm_nonneg _)
      _ < (M + 1) * ((δ ^ 2 / (2 * (M + 1))) * (ε / 2)) := by
        by_cases hM0 : M = 0
        · rw [hM0]; simp only [zero_mul, zero_add, one_mul]; positivity
        · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
          calc
            M * ‖denSeq N w - denInf w‖ < M * ((δ ^ 2 / (2 * (M + 1))) * (ε / 2)) :=
              mul_lt_mul_of_pos_left hdn_eps hMpos
            _ ≤ (M + 1) * ((δ ^ 2 / (2 * (M + 1))) * (ε / 2)) := by gcongr; linarith
      _ = (ε / 2) * (δ * (δ / 2)) := by field_simp [show (M + 1 : ℝ) ≠ 0 by positivity]
      _ ≤ (ε / 2) * ‖denInf w * denSeq N w‖ := mul_le_mul_of_nonneg_left hden_prod (by positivity)
  calc
    ‖(numInf w - numSeq N w) * denInf w + numInf w * (denSeq N w - denInf w)‖ /
        ‖denInf w * denSeq N w‖ ≤
      (‖(numInf w - numSeq N w) * denInf w‖ + ‖numInf w * (denSeq N w - denInf w)‖) /
        ‖denInf w * denSeq N w‖ :=
      div_le_div_of_nonneg_right (norm_add_le _ _) hden_prod_pos.le
    _ = ‖(numInf w - numSeq N w) * denInf w‖ / ‖denInf w * denSeq N w‖ +
          ‖numInf w * (denSeq N w - denInf w)‖ / ‖denInf w * denSeq N w‖ := add_div _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hterm1 hterm2
    _ = ε := add_halves ε

private lemma finite_even_convergent_properties {mConst lConst : ℕ → ℝ}
    (hpos : ∀ j ≥ 1, 0 < mConst j ∧ 0 < lConst j)
    {τ : OnePoint ℂ}
    (hτ : τ = (∞ : OnePoint ℂ) ∨ ∃ c : ℝ, 0 ≤ c ∧ τ = ((c : ℂ) : OnePoint ℂ))
    {N : ℕ} (hN : 1 ≤ N) :
    let m := fun j ↦ Polynomial.C (mConst j)
    let l := fun j ↦ Polynomial.C (lConst j)
    let fN : ℂ → ℂ := fun w ↦ (mobiusAct (resolventMatrix m l (2 * N) w) τ).elim 0 id
    let numN : ℂ → ℂ := fun w ↦ τ.elim (resolventMatrix m l (2 * N) w 0 0)
      (fun c ↦ resolventMatrix m l (2 * N) w 0 0 * c + resolventMatrix m l (2 * N) w 0 1)
    let denN : ℂ → ℂ := fun w ↦ τ.elim (resolventMatrix m l (2 * N) w 1 0)
      (fun c ↦ resolventMatrix m l (2 * N) w 1 0 * c + resolventMatrix m l (2 * N) w 1 1)
    (∀ w ∈ TauCeti.extNonnegReals, fN w = numN w / denN w) ∧
      (∃ ν : Measure ℝ≥0, IsFiniteMeasure ν ∧ TauCeti.RepresentsKacKreinStieltjes 0 ν fN) ∧
      (∀ z : ℂ, 0 < z.im → 0 ≤ (fN z).im ∧ 0 ≤ (z * fN z).im) ∧
      (∀ x : ℝ, 0 < x → (fN (-x : ℂ)).re ≤ (x * mConst 1)⁻¹) := by
  intro m l fN numN denN
  have haeval : ∀ (R : ℝ[X]) (y : ℝ),
      Polynomial.aeval (y : ℂ) R = ((R.eval y : ℝ) : ℂ) := fun R y ↦ by
    simpa [Polynomial.aeval_def] using Polynomial.aeval_algHom_apply Complex.ofRealAm y R
  have hodd1_bd : ∀ (lC : ℕ → ℝ) (x : ℝ), (∀ j ≥ 1, 0 < mConst j ∧ 0 < lC j) → 0 < x →
      oddConvergentNeg mConst lC x N ≤ (x * mConst 1)⁻¹ := fun lC x hp hx ↦ by
    have h1 := oddConvergentNeg_anti_of_one_le hp hx le_rfl hN
    have h1_eq : oddConvergentNeg mConst lC x 1 = (x * mConst 1)⁻¹ := by
      rw [oddConvergentNeg_def, show 2 * 1 - 1 = 1 by rfl, stieltjesQPlus_one, stieltjesPPlus_one]
      simp only [Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_X,
        Polynomial.eval_C, neg_neg]
      rw [one_div]
    linarith
  rcases hτ with rfl | ⟨c, hc, rfl⟩
  · have hst := stieltjesPlus_const_extNonnegReals hpos hN
    let fOdd : ℂ → ℂ := fun w ↦
      Polynomial.aeval w (stieltjesQPlus m l (2 * N - 1)) /
        Polynomial.aeval w (stieltjesPPlus m l (2 * N - 1))
    have heq : ∀ w ∈ TauCeti.extNonnegReals, fN w = fOdd w ∧ fN w = numN w / denN w := by
      intro w hw
      have hP : Polynomial.aeval w (stieltjesPPlus m l (2 * N - 1)) ≠ 0 := hst.2.1 w hw
      have hW := resolventMatrix_even m l hN w
      have hd : resolventMatrix m l (2 * N) w 1 0 ≠ 0 := by simpa [hW] using hP
      have hmob := mobiusAct_infty_eq_div hd
      have hnum_eq : numN w = Polynomial.aeval w (stieltjesQPlus m l (2 * N - 1)) := by
        simp [numN, hW]
      have hden_eq : denN w = Polynomial.aeval w (stieltjesPPlus m l (2 * N - 1)) := by
        simp [denN, hW]
      have hfN_eq : fN w = numN w / denN w := by
        dsimp only [fN, numN, denN]
        rw [hmob, OnePoint.elim_some, id_eq, OnePoint.elim_infty, OnePoint.elim_infty]
      exact ⟨hfN_eq.trans (by rw [hnum_eq, hden_eq]), hfN_eq⟩
    obtain ⟨ν, hfin, hrep⟩ := hst.2.2.2.2.2.2.2.2.2
    have hrep_fN : TauCeti.RepresentsKacKreinStieltjes 0 ν fN := by
      rw [TauCeti.representsKacKreinStieltjes_iff] at hrep ⊢
      refine ⟨hrep.1, hrep.2.1, fun z hz ↦ ?_⟩
      rw [(heq z hz).1]
      exact hrep.2.2 z hz
    have hkk := hst.2.2.2.1
    have hkk_iff := TauCeti.isKacKreinStieltjes_iff.mp hkk
    refine ⟨fun w hw ↦ (heq w hw).2, ⟨ν, hfin, hrep_fN⟩, fun z hz ↦ ?_, fun x hx ↦ ?_⟩
    · have hz_ext : z ∈ TauCeti.extNonnegReals := TauCeti.mem_extNonnegReals_of_im_ne_zero hz.ne'
      rw [(heq z hz_ext).1]
      have him_nn : 0 ≤ (fOdd z).im := hkk_iff.1.im_nonneg hz
      have hmul_div : 0 ≤ (z * fOdd z).im / z.im := hkk_iff.2.2 z hz.ne'
      have hmul_nn : 0 ≤ (z * fOdd z).im := by
        simpa [div_mul_cancel₀ _ hz.ne'] using mul_nonneg hmul_div hz.le
      exact ⟨him_nn, hmul_nn⟩
    · have hx_ext : (-x : ℂ) ∈ TauCeti.extNonnegReals := by
        rw [← Complex.ofReal_neg]
        exact TauCeti.ofReal_mem_extNonnegReals_of_neg (neg_lt_zero.mpr hx)
      rw [(heq (-x : ℂ) hx_ext).1]
      dsimp only [fOdd]
      rw [← Complex.ofReal_neg, haeval, haeval, ← Complex.ofReal_div, Complex.ofReal_re,
        ← oddConvergentNeg_def]
      exact hodd1_bd lConst x hpos hx
  · let lConst' : ℕ → ℝ := fun j ↦ if j = N then lConst N + c else lConst j
    let l' : ℕ → Polynomial ℝ := fun j ↦ Polynomial.C (lConst' j)
    have hpos' : ∀ j ≥ 1, 0 < mConst j ∧ 0 < lConst' j := fun j hj ↦ by
      refine ⟨(hpos j hj).1, ?_⟩
      dsimp only [lConst']
      split_ifs
      · linarith [(hpos N hN).2]
      · exact (hpos j hj).2
    have hst := stieltjesPlus_const_extNonnegReals hpos' hN
    let fEv : ℂ → ℂ := fun w ↦
      Polynomial.aeval w (stieltjesQPlus m l' (2 * N)) /
        Polynomial.aeval w (stieltjesPPlus m l' (2 * N))
    have hW_rel : ∀ w : ℂ,
        numN w = Polynomial.aeval w (stieltjesQPlus m l' (2 * N)) ∧
        denN w = Polynomial.aeval w (stieltjesPPlus m l' (2 * N)) := by
      intro w
      have hmat : resolventMatrix m l' (2 * N) w =
          resolventMatrix m l (2 * N) w * stepMatrixL (Polynomial.C c) w :=
        (mobiusAct_resolventMatrix_even_ofReal_add hN w c).2
      have hW' := resolventMatrix_even m l' hN w
      have h01 := congrArg (fun M ↦ M 0 1) hmat
      have h11 := congrArg (fun M ↦ M 1 1) hmat
      rw [hW'] at h01 h11
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.mul_apply, Fin.sum_univ_two, stepMatrixL_def,
        Polynomial.aeval_C, Complex.coe_algebraMap] at h01 h11
      dsimp only [numN, denN]
      simp only [OnePoint.elim_some]
      exact ⟨by simpa [mul_one] using h01.symm, by simpa [mul_one] using h11.symm⟩
    have heq : ∀ w ∈ TauCeti.extNonnegReals, fN w = fEv w ∧ fN w = numN w / denN w := by
      intro w hw
      have hP : Polynomial.aeval w (stieltjesPPlus m l' (2 * N)) ≠ 0 := hst.1 w hw
      have hd : resolventMatrix m l (2 * N) w 1 0 * (c : ℂ) +
          resolventMatrix m l (2 * N) w 1 1 ≠ 0 := by
        have hd' : denN w ≠ 0 := by rw [(hW_rel w).2]; exact hP
        simpa [denN] using hd'
      have hmob := mobiusAct_coe_eq_div hd
      have hfN_eq : fN w = numN w / denN w := by
        dsimp only [fN, numN, denN]
        rw [hmob, OnePoint.elim_some, id_eq, OnePoint.elim_some, OnePoint.elim_some]
      exact ⟨hfN_eq.trans (by rw [(hW_rel w).1, (hW_rel w).2]), hfN_eq⟩
    obtain ⟨ν, hfin, hrep⟩ := hst.2.2.2.2.2.2.2.2.1
    have hrep_fN : TauCeti.RepresentsKacKreinStieltjes 0 ν fN := by
      rw [TauCeti.representsKacKreinStieltjes_iff] at hrep ⊢
      refine ⟨hrep.1, hrep.2.1, fun z hz ↦ ?_⟩
      rw [(heq z hz).1]
      exact hrep.2.2 z hz
    have hkk := hst.2.2.1
    have hkk_iff := TauCeti.isKacKreinStieltjes_iff.mp hkk
    refine ⟨fun w hw ↦ (heq w hw).2, ⟨ν, hfin, hrep_fN⟩, fun z hz ↦ ?_, fun x hx ↦ ?_⟩
    · have hz_ext : z ∈ TauCeti.extNonnegReals := TauCeti.mem_extNonnegReals_of_im_ne_zero hz.ne'
      rw [(heq z hz_ext).1]
      have him_nn : 0 ≤ (fEv z).im := hkk_iff.1.im_nonneg hz
      have hmul_div : 0 ≤ (z * fEv z).im / z.im := hkk_iff.2.2 z hz.ne'
      have hmul_nn : 0 ≤ (z * fEv z).im := by
        simpa [div_mul_cancel₀ _ hz.ne'] using mul_nonneg hmul_div hz.le
      exact ⟨him_nn, hmul_nn⟩
    · have hx_ext : (-x : ℂ) ∈ TauCeti.extNonnegReals := by
        rw [← Complex.ofReal_neg]
        exact TauCeti.ofReal_mem_extNonnegReals_of_neg (neg_lt_zero.mpr hx)
      rw [(heq (-x : ℂ) hx_ext).1]
      dsimp only [fEv]
      rw [← Complex.ofReal_neg, haeval, haeval, ← Complex.ofReal_div, Complex.ofReal_re,
        ← evenConvergentNeg_def]
      have hlt := evenConvergentNeg_lt_oddConvergentNeg hpos' hx hN
      have hbd := hodd1_bd lConst' x hpos' hx
      linarith

end QuotientsAndConvergents

/-! ### 2. Infinite Resolvent Parametrization and Indeterminacy Criterion -/

section IndeterminateCase

/-- Kac–Krein realization and locally uniform convergence of `mobiusAct (W_{2N} w) τ →
mobiusAct (W_∞ w) τ` on `TauCeti.extNonnegReals` for every constant parameter `τ ∈ [0, ∞) ∪ {∞}`. -/
theorem resolventMatrixInf_mobiusAct_extNonnegReals {mConst lConst : ℕ → ℝ}
    (hpos : ∀ j ≥ 1, 0 < mConst j ∧ 0 < lConst j)
    (hm_sum : Summable (fun j ↦ mConst (j + 1)))
    (hl_sum : Summable (fun j ↦ lConst (j + 1)))
    {τ : OnePoint ℂ}
    (hτ : τ = (∞ : OnePoint ℂ) ∨ ∃ c : ℝ, 0 ≤ c ∧ τ = ((c : ℂ) : OnePoint ℂ)) :
    let m := fun j ↦ Polynomial.C (mConst j)
    let l := fun j ↦ Polynomial.C (lConst j)
    let g : ℂ → ℂ := fun w ↦ (mobiusAct (resolventMatrixInf mConst lConst w) τ).elim 0 id
    (∀ w ∈ TauCeti.extNonnegReals,
      τ.elim (resolventMatrixInf mConst lConst w 1 0)
        (fun c ↦ resolventMatrixInf mConst lConst w 1 0 * c +
          resolventMatrixInf mConst lConst w 1 1) ≠ 0 ∧
      mobiusAct (resolventMatrixInf mConst lConst w) τ = ↑(g w)) ∧
      DifferentiableOn ℂ g TauCeti.extNonnegReals ∧
      TendstoLocallyUniformlyOn
        (fun N w ↦ (mobiusAct (resolventMatrix m l (2 * N) w) τ).elim 0 id)
        g atTop TauCeti.extNonnegReals ∧
      TauCeti.IsKacKreinStieltjes g ∧
      (∃ ν : Measure ℝ≥0, IsFiniteMeasure ν ∧ TauCeti.RepresentsKacKreinStieltjes 0 ν g) := by
  intro m l g
  have hnonneg : ∀ j ≥ 1, 0 ≤ mConst j ∧ 0 ≤ lConst j := fun j hj ↦
    ⟨(hpos j hj).1.le, (hpos j hj).2.le⟩
  obtain ⟨hdiff_W, hconv_W, hconj_W⟩ :=
    resolventMatrixInf_differentiable_and_tendstoLocallyUniformly hnonneg hm_sum hl_sum
  let numInf : ℂ → ℂ := fun w ↦ τ.elim (resolventMatrixInf mConst lConst w 0 0)
    (fun c ↦ resolventMatrixInf mConst lConst w 0 0 * c + resolventMatrixInf mConst lConst w 0 1)
  let denInf : ℂ → ℂ := fun w ↦ τ.elim (resolventMatrixInf mConst lConst w 1 0)
    (fun c ↦ resolventMatrixInf mConst lConst w 1 0 * c + resolventMatrixInf mConst lConst w 1 1)
  let numSeq : ℕ → ℂ → ℂ := fun N w ↦ τ.elim (resolventMatrix m l (2 * N) w 0 0)
    (fun c ↦ resolventMatrix m l (2 * N) w 0 0 * c + resolventMatrix m l (2 * N) w 0 1)
  let denSeq : ℕ → ℂ → ℂ := fun N w ↦ τ.elim (resolventMatrix m l (2 * N) w 1 0)
    (fun c ↦ resolventMatrix m l (2 * N) w 1 0 * c + resolventMatrix m l (2 * N) w 1 1)
  have hden_ne : ∀ w ∈ TauCeti.extNonnegReals, denInf w ≠ 0 :=
    fun w hw ↦ resolventMatrixInf_den_ne_zero_of_mem_extNonnegReals hpos hm_sum hl_sum hτ hw
  have hg_eq : ∀ w ∈ TauCeti.extNonnegReals,
      mobiusAct (resolventMatrixInf mConst lConst w) τ = ↑(numInf w / denInf w) ∧
        g w = numInf w / denInf w := fun w hw ↦ by
    have hd := hden_ne w hw
    have hmob : mobiusAct (resolventMatrixInf mConst lConst w) τ = ↑(numInf w / denInf w) := by
      rcases hτ with rfl | ⟨c, _, rfl⟩
      · exact mobiusAct_infty_eq_div hd
      · exact mobiusAct_coe_eq_div hd
    exact ⟨hmob, by dsimp [g]; rw [hmob, OnePoint.elim_some, id_eq]⟩
  have hnum_diff : Differentiable ℂ numInf := by
    rcases hτ with rfl | ⟨c, _, rfl⟩
    · simpa [numInf] using hdiff_W 0 0
    · dsimp only [numInf]
      simp only [OnePoint.elim_some]
      exact ((hdiff_W 0 0).mul_const (c : ℂ)).fun_add (hdiff_W 0 1)
  have hden_diff : Differentiable ℂ denInf := by
    rcases hτ with rfl | ⟨c, _, rfl⟩
    · simpa [denInf] using hdiff_W 1 0
    · dsimp only [denInf]
      simp only [OnePoint.elim_some]
      exact ((hdiff_W 1 0).mul_const (c : ℂ)).fun_add (hdiff_W 1 1)
  have hg_diff : DifferentiableOn ℂ g TauCeti.extNonnegReals := by
    intro w hw
    have h1 : DifferentiableOn ℂ (fun u ↦ numInf u / denInf u) TauCeti.extNonnegReals :=
      fun u hu ↦ ((hnum_diff u).div (hden_diff u) (hden_ne u hu)).differentiableWithinAt
    exact (h1 w hw).congr (fun u hu ↦ (hg_eq u hu).2) (hg_eq w hw).2
  have hnum_conv : TendstoLocallyUniformlyOn numSeq numInf atTop TauCeti.extNonnegReals := by
    rcases hτ with rfl | ⟨c, _, rfl⟩
    · dsimp only [numSeq, numInf, m, l]
      simp only [OnePoint.elim_infty]
      exact (hconv_W 0 0).mono (Set.subset_univ _)
    · dsimp only [numSeq, numInf, m, l]
      simp only [OnePoint.elim_some]
      exact (tendstoLocallyUniformlyOn_mul_const ((hconv_W 0 0).mono (Set.subset_univ _))
        (c : ℂ)).add ((hconv_W 0 1).mono (Set.subset_univ _))
  have hden_conv : TendstoLocallyUniformlyOn denSeq denInf atTop TauCeti.extNonnegReals := by
    rcases hτ with rfl | ⟨c, _, rfl⟩
    · dsimp only [denSeq, denInf, m, l]
      simp only [OnePoint.elim_infty]
      exact (hconv_W 1 0).mono (Set.subset_univ _)
    · dsimp only [denSeq, denInf, m, l]
      simp only [OnePoint.elim_some]
      exact (tendstoLocallyUniformlyOn_mul_const ((hconv_W 1 0).mono (Set.subset_univ _))
        (c : ℂ)).add ((hconv_W 1 1).mono (Set.subset_univ _))
  have hdiv_conv : TendstoLocallyUniformlyOn (fun N w ↦ numSeq N w / denSeq N w)
      (fun w ↦ numInf w / denInf w) atTop TauCeti.extNonnegReals :=
    tendstoLocallyUniformlyOn_div_of_ne_zero TauCeti.isOpen_extNonnegReals hnum_conv hden_conv
      hnum_diff.continuous.continuousOn hden_diff.continuous.continuousOn hden_ne
  have hg_conv_div : TendstoLocallyUniformlyOn (fun N w ↦ numSeq N w / denSeq N w) g atTop
      TauCeti.extNonnegReals :=
    hdiv_conv.congr_right fun w hw ↦ (hg_eq w hw).2.symm
  have hg_conv : TendstoLocallyUniformlyOn
      (fun N w ↦ (mobiusAct (resolventMatrix m l (2 * N) w) τ).elim 0 id)
      g atTop TauCeti.extNonnegReals := by
    have hg' := hg_conv_div
    rw [tendstoLocallyUniformlyOn_iff_filter] at hg' ⊢
    intro p hp u hu
    obtain ⟨a, ha, b, hb, hab⟩ := mem_prod_iff.mp ((hg' p hp) u hu)
    obtain ⟨M, hM⟩ := eventually_atTop.mp ha
    refine mem_prod_iff.mpr ⟨Set.Ici (max M 1), eventually_ge_atTop (max M 1),
      b ∩ TauCeti.extNonnegReals, inter_mem hb self_mem_nhdsWithin,
      fun ⟨N, y⟩ ⟨hN, hyb, hy_ext⟩ ↦ ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_max_right M 1) hN
    have hNa : N ∈ a := hM N (le_trans (le_max_left M 1) hN)
    have hpt := hab (show (N, y) ∈ a ×ˢ b from ⟨hNa, hyb⟩)
    have hEq := (finite_even_convergent_properties hpos hτ hN1).1 y hy_ext
    dsimp only [Set.mem_ofPred_eq, numSeq, denSeq] at hpt hEq ⊢
    rwa [← hEq] at hpt
  have hg_conj : ∀ z : ℂ, z.im ≠ 0 → g (conj z) = conj (g z) := fun z hz ↦ by
    have hz_ext : z ∈ TauCeti.extNonnegReals := TauCeti.mem_extNonnegReals_of_im_ne_zero hz
    have hcz_ext : conj z ∈ TauCeti.extNonnegReals :=
      TauCeti.mem_extNonnegReals_of_im_ne_zero (by simp [hz])
    rw [(hg_eq (conj z) hcz_ext).2, (hg_eq z hz_ext).2, map_div₀]
    have hnum_c : numInf (conj z) = conj (numInf z) := by
      rcases hτ with rfl | ⟨c, _, rfl⟩
      · simp [numInf, hconj_W z 0 0]
      · simp [numInf, hconj_W z 0 0, hconj_W z 0 1, Complex.conj_ofReal]
    have hden_c : denInf (conj z) = conj (denInf z) := by
      rcases hτ with rfl | ⟨c, _, rfl⟩
      · simp [denInf, hconj_W z 1 0]
      · simp [denInf, hconj_W z 1 0, hconj_W z 1 1, Complex.conj_ofReal]
    rw [hnum_c, hden_c]
  have hg_uhp : ∀ z : ℂ, 0 < z.im → 0 ≤ (g z).im ∧ 0 ≤ (z * g z).im := fun z hz ↦ by
    have hz_ext : z ∈ TauCeti.extNonnegReals := TauCeti.mem_extNonnegReals_of_im_ne_zero hz.ne'
    have hpt : Tendsto
        (fun N ↦ (mobiusAct (resolventMatrix m l (2 * N) z) τ).elim 0 id)
        atTop (𝓝 (g z)) := hg_conv.tendsto_at hz_ext
    refine ⟨?_, ?_⟩
    · refine ge_of_tendsto ((Complex.continuous_im.tendsto _).comp hpt) ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact ((finite_even_convergent_properties hpos hτ hN).2.2.1 z hz).1
    · refine ge_of_tendsto ((Complex.continuous_im.tendsto _).comp (tendsto_const_nhds.mul hpt)) ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact ((finite_even_convergent_properties hpos hτ hN).2.2.1 z hz).2
  have hg_kk : TauCeti.IsKacKreinStieltjes g := by
    have hg_ana : AnalyticOnNhd ℂ g TauCeti.extNonnegReals :=
      hg_diff.analyticOnNhd TauCeti.isOpen_extNonnegReals
    refine TauCeti.isKacKreinStieltjes_iff.mpr ⟨TauCeti.isHerglotzNevanlinna_iff.mpr
      ⟨hg_ana.mono fun _ hz ↦ TauCeti.mem_extNonnegReals_of_im_ne_zero hz,
       fun z hz ↦ hg_conj z hz, fun z hz ↦ (hg_uhp z hz).1⟩, hg_ana, fun z hz ↦ ?_⟩
    rcases lt_or_gt_of_ne hz with hneg | hpos_im
    · have hcw : 0 < (conj z).im := by simp [hneg]
      have hpos_num := (hg_uhp (conj z) hcw).2
      have hcw_eq : (conj z * g (conj z)).im = -(z * g z).im := by
        rw [hg_conj z hz, ← map_mul, Complex.conj_im]
      rw [hcw_eq] at hpos_num
      exact div_nonneg_of_nonpos (by linarith) hneg.le
    · exact div_nonneg (hg_uhp z hpos_im).2 hpos_im.le
  obtain ⟨γ, ν, hrep⟩ := TauCeti.isKacKreinStieltjes_iff_exists_representsKacKreinStieltjes.mp hg_kk
  have hγ_nonneg : 0 ≤ γ := hrep.nonneg_const
  have hneg_bd : ∀ x : ℝ, 0 < x → (g (-x : ℂ)).re ≤ (x * mConst 1)⁻¹ := fun x hx ↦ by
    have hx_ext : (-x : ℂ) ∈ TauCeti.extNonnegReals := by
      rw [← Complex.ofReal_neg]
      exact TauCeti.ofReal_mem_extNonnegReals_of_neg (neg_lt_zero.mpr hx)
    have hpt := (Complex.continuous_re.tendsto _).comp (hg_conv.tendsto_at hx_ext)
    refine le_of_tendsto hpt ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (finite_even_convergent_properties hpos hτ hN).2.2.2 x hx
  have hγ_le : ∀ x : ℝ, 0 < x → γ ≤ (x * mConst 1)⁻¹ := fun x hx ↦ by
    have hre := hrep.re_ofReal_eq (neg_lt_zero.mpr hx)
    rw [Complex.ofReal_neg] at hre
    have hint_nn : 0 ≤ ∫ t : ℝ≥0, ((t : ℝ) - (-x))⁻¹ ∂ν :=
      integral_nonneg fun t ↦ inv_nonneg.mpr (by linarith [t.coe_nonneg])
    have hg_le := hneg_bd x hx
    linarith
  have hγ0 : γ = 0 := by
    refine le_antisymm ?_ hγ_nonneg
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (mul_pos hε (hpos 1 le_rfl).1)
    set x : ℝ := (N : ℝ) + 1
    have hx : 0 < x := by positivity
    have hx_bd : (x * mConst 1)⁻¹ < ε := by
      have hm1 : 0 < mConst 1 := (hpos 1 le_rfl).1
      have hdiv : (1 : ℝ) / x < ε * mConst 1 := by simpa [x] using hN
      have h2 : (1 / x) / mConst 1 < ε := (div_lt_iff₀ hm1).mpr hdiv
      rwa [one_div, div_eq_mul_inv, ← mul_inv] at h2
    linarith [hγ_le x hx]
  subst hγ0
  have hmul_im_bd : ∀ n : ℕ, ((n : ℝ) + 1) * (g (I * ((n : ℂ) + 1))).im ≤ (mConst 1)⁻¹ := by
    intro n
    set y : ℝ := (n : ℝ) + 1
    have hy : 0 < y := by positivity
    set z : ℂ := I * ((n : ℂ) + 1)
    have hz_eq : z = I * (y : ℂ) := by dsimp [z, y]; push_cast; ring
    have hz_im : z.im = y := by rw [hz_eq]; simp
    have hz_ext : z ∈ TauCeti.extNonnegReals :=
      TauCeti.mem_extNonnegReals_of_im_ne_zero (by rw [hz_im]; exact hy.ne')
    have hu_closed : InClosedUHPOrInfty τ := by
      rcases hτ with rfl | ⟨c, _, rfl⟩
      · exact inClosedUHPOrInfty_infty
      · exact (inClosedUHPOrInfty_coe_iff (c : ℂ)).mpr (by simp)
    have hpt : Tendsto
        (fun N ↦ y * ((mobiusAct (resolventMatrix m l (2 * N) z) τ).elim 0 id).im)
        atTop (𝓝 (y * (g z).im)) :=
      tendsto_const_nhds.mul ((Complex.continuous_im.tendsto _).comp (hg_conv.tendsto_at hz_ext))
    refine le_of_tendsto hpt ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    obtain ⟨ζ, hζ_eq, _, hζ_norm⟩ :=
      resolventMatrix_const_maps_to_openUHP_disc_of_three_le hpos (by rw [hz_im]; exact hy)
        (by omega : 3 ≤ 2 * N) hu_closed
    have hfN_eq : (mobiusAct (resolventMatrix m l (2 * N) z) τ).elim 0 id = ζ := by
      change (mobiusAct (resolventMatrix (fun j ↦ C (mConst j))
        (fun j ↦ C (lConst j)) (2 * N) z) τ).elim 0 id = ζ
      rw [hζ_eq, OnePoint.elim_some, id_eq]
    rw [hfN_eq]
    have him_le : ζ.im ≤ (mConst 1 * y)⁻¹ := by
      have := (Complex.abs_im_le_norm ζ).trans hζ_norm
      rw [hz_im] at this
      exact (le_abs_self ζ.im).trans this
    calc
      y * ζ.im ≤ y * (mConst 1 * y)⁻¹ := mul_le_mul_of_nonneg_left him_le hy.le
      _ = (mConst 1)⁻¹ := by field_simp [hy.ne', (hpos 1 le_rfl).1.ne']
  have hfin : IsFiniteMeasure ν :=
    isFiniteMeasure_of_representsKacKreinStieltjes_of_mul_im_le hrep hmul_im_bd
  refine ⟨fun w hw ↦ ⟨hden_ne w hw, (hg_eq w hw).1.trans (by rw [(hg_eq w hw).2])⟩, hg_diff,
    hg_conv, hg_kk, ν, hfin, hrep⟩

/-- **Indeterminate parameter realization**: in the indeterminate case (`IsPosDefStieltjesSeq s`
with both `∑ posDefAtomM s (j + 1)` and `∑ posDefAtomL s (j + 1)` finite), every constant boundary
parameter `τ ∈ [0, ∞) ∪ {∞}` yields a finite Borel measure `ν` on `ℝ≥0` realizing all moments
`HasFullMoments1D ν s` whose Stieltjes transform equals `(mobiusAct (W_∞ w) τ).elim 0 id` on
`TauCeti.extNonnegReals` and solves `SolvesFullMP1D s`. -/
theorem stieltjes_indeterminate_param_realization {s : ℕ → ℝ} (hs : IsPosDefStieltjesSeq s)
    (hm_sum : Summable (fun j ↦ posDefAtomM s (j + 1)))
    (hl_sum : Summable (fun j ↦ posDefAtomL s (j + 1)))
    {τ : OnePoint ℂ}
    (hτ : τ = (∞ : OnePoint ℂ) ∨ ∃ c : ℝ, 0 ≤ c ∧ τ = ((c : ℂ) : OnePoint ℂ)) :
    ∃ ν : Measure ℝ≥0, IsFiniteMeasure ν ∧ HasFullMoments1D ν s ∧
      (∀ w ∈ TauCeti.extNonnegReals,
        mobiusAct (resolventMatrixInf (posDefAtomM s) (posDefAtomL s) w) τ =
          ↑(stieltjesTransform1D ν w)) ∧
      SolvesFullMP1D s (stieltjesTransform1D ν) := by
  have hpos := posDefAtoms_pos hs
  let mConst := posDefAtomM s
  let lConst := posDefAtomL s
  let m := fun j ↦ Polynomial.C (mConst j)
  let l := fun j ↦ Polynomial.C (lConst j)
  let g : ℂ → ℂ := fun w ↦ (mobiusAct (resolventMatrixInf mConst lConst w) τ).elim 0 id
  obtain ⟨hg_mob, _, hg_conv, _, ν, hfin, hrep⟩ :=
    resolventMatrixInf_mobiusAct_extNonnegReals hpos hm_sum hl_sum hτ
  have hst_eq : ∀ w ∈ TauCeti.extNonnegReals, stieltjesTransform1D ν w = g w := fun w hw ↦ by
    rw [stieltjesTransform1D_apply]
    simpa using (hrep.eq_add_integral hw).symm
  have hu_closed : InClosedUHPOrInfty τ := by
    rcases hτ with rfl | ⟨c, _, rfl⟩
    · exact inClosedUHPOrInfty_infty
    · exact (inClosedUHPOrInfty_coe_iff (c : ℂ)).mpr (by simp)
  have hI_bd : ∀ (k : ℕ) (y : ℝ), 0 < y →
      ‖g (I * (y : ℂ)) - invPowerPartialSum s k (I * (y : ℂ))‖ ≤ s (k + 1) / y ^ (k + 2) := by
    intro k y hy
    let M : ℕ := k + 1
    have hM : 1 ≤ M := by omega
    have hspec := posDef_sFrac_stepSpecs hs M
    have hpi0 : (0 : ℝ) < Real.pi / 4 := by positivity
    have hpipi : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
    have hsin : 0 < Real.sin (Real.pi / 4) :=
      Real.sin_pos_of_pos_of_lt_pi hpi0 (by linarith [Real.pi_pos])
    have hz_im : (I * (y : ℂ)).im = y := by simp
    have hz_ext : I * (y : ℂ) ∈ TauCeti.extNonnegReals :=
      TauCeti.mem_extNonnegReals_of_im_ne_zero (by rw [hz_im]; exact hy.ne')
    have hbd_n : ∀ n ≥ M + 2,
        ‖(mobiusAct (resolventMatrix m l (2 * n) (I * (y : ℂ))) τ).elim 0 id -
          invPowerPartialSum s k (I * (y : ℂ))‖ ≤ s (k + 1) / y ^ (k + 2) := by
      intro n hn
      let r : ℕ := n - M
      have hr2 : 2 ≤ r := by omega
      have hnr : M + r = n := by omega
      let mSh : ℕ → ℝ := fun j ↦ mConst (M + j)
      let lSh : ℕ → ℝ := fun j ↦ lConst (M + j)
      have hpos_sh : ∀ j ≥ 1, 0 < mSh j ∧ 0 < lSh j := fun j hj ↦ hpos (M + j) (by omega)
      let τFn : ℂ → ℂ := fun w ↦
        (mobiusAct (resolventMatrix (fun j ↦ C (mSh j)) (fun j ↦ C (lSh j)) (2 * r) w) τ).elim
          0 id
      have hτFn_bd : ∀ w ∈ nontangentialSector (Real.pi / 4),
          (τFn w : OnePoint ℂ) =
            mobiusAct (resolventMatrix (fun j ↦ C (mSh j)) (fun j ↦ C (lSh j)) (2 * r) w) τ ∧
          ‖τFn w‖ ≤ (mConst (M + 1) * Real.sin (Real.pi / 4))⁻¹ * ‖w‖⁻¹ := by
        intro w hw
        have hw_im : 0 < w.im := im_pos_of_mem_nontangentialSector hpi0 hw
        have hw_sin : ‖w‖ * Real.sin (Real.pi / 4) < w.im :=
          (mem_nontangentialSector_iff_norm_mul_sin_lt_im hpi0 hpipi).mp hw
        obtain ⟨ζ, hζ_eq, _, hζ_norm⟩ :=
          resolventMatrix_const_maps_to_openUHP_disc_of_three_le hpos_sh hw_im
            (by omega : 3 ≤ 2 * r) hu_closed
        have hτ_eq : τFn w = ζ := by dsimp [τFn]; rw [hζ_eq, OnePoint.elim_some, id_eq]
        refine ⟨by rw [hτ_eq, hζ_eq], ?_⟩
        rw [hτ_eq]
        have hm_pos : 0 < mConst (M + 1) := (hpos (M + 1) (by omega)).1
        have hm1_eq : mSh 1 = mConst (M + 1) := rfl
        rw [hm1_eq] at hζ_norm
        have hinv_le : (mConst (M + 1) * w.im)⁻¹ ≤
            (mConst (M + 1) * Real.sin (Real.pi / 4))⁻¹ * ‖w‖⁻¹ := by
          have hw_norm_pos : 0 < ‖w‖ :=
            norm_pos_iff.mpr (ne_zero_of_mem_nontangentialSector hpi0 hw)
          calc
            (mConst (M + 1) * w.im)⁻¹ ≤ (mConst (M + 1) * (‖w‖ * Real.sin (Real.pi / 4)))⁻¹ :=
              inv_anti₀ (mul_pos hm_pos (mul_pos hw_norm_pos hsin))
                (mul_le_mul_of_nonneg_left hw_sin.le hm_pos.le)
            _ = (mConst (M + 1) * Real.sin (Real.pi / 4))⁻¹ * ‖w‖⁻¹ := by ring
        exact hζ_norm.trans hinv_le
      have hτFn_o : τFn =o[nontangentialFilter (Real.pi / 4)] (fun _ ↦ (1 : ℂ)) := by
        have hnorm0 : Tendsto (fun w : ℂ ↦ ‖w‖⁻¹) (nontangentialFilter (Real.pi / 4)) (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_norm_nontangentialFilter (Real.pi / 4))
        have hbigO : τFn =O[nontangentialFilter (Real.pi / 4)] (fun w : ℂ ↦ ‖w‖⁻¹) := by
          refine IsBigO.of_bound (mConst (M + 1) * Real.sin (Real.pi / 4))⁻¹ ?_
          filter_upwards [eventually_mem_nontangentialSector (Real.pi / 4)] with w hw
          simpa [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w))] using (hτFn_bd w hw).2
        exact hbigO.trans_isLittleO ((isLittleO_one_iff ℂ).mpr hnorm0)
      have hev_spec := (hasInvPowerAsymptotic_evenSFraction_spec
        (tendsto_norm_nontangentialFilter (Real.pi / 4)) hM s (fun _ ↦ 1) (fun _ ↦ 0)
        hspec.1 hspec.2).2 τFn hτFn_o
      have hm_fun : sFracAtomMOf (fun _ ↦ 1) (fun _ ↦ 0) s = m :=
        funext (sFracAtomMOf_posDef s)
      have hl_fun : sFracAtomLOf (fun _ ↦ 1) (fun _ ↦ 0) s = l :=
        funext (sFracAtomLOf_posDef hs)
      have hdeg_sum : 2 * (∑ j ∈ Finset.range M, (1 + 0)) - 1 = 2 * M - 1 := by simp
      let f_n : ℂ → ℂ := fun w ↦ (mobiusAct (resolventMatrix m l (2 * n) w) τ).elim 0 id
      have hasymp_ev := hev_spec.2
      rw [hm_fun, hl_fun, hdeg_sum] at hasymp_ev
      have hev_eq_fn :
          (fun y ↦ (evenSFraction m l M y (τFn y : OnePoint ℂ)).elim 0 id)
            =ᶠ[nontangentialFilter (Real.pi / 4)] f_n := by
        filter_upwards [eventually_mem_nontangentialSector (Real.pi / 4)] with w hw
        dsimp only [f_n]
        rw [evenSFraction_eq_mobiusAct_resolventMatrix m l hM, (hτFn_bd w hw).1,
          ← mobiusAct_mul (by simp), ← hnr, resolventMatrix_even_add m l M r w]
      have hasymp_fn :
          HasInvPowerAsymptotic (nontangentialFilter (Real.pi / 4)) id s (k + 1) f_n :=
        (hasymp_ev.eventuallyEq hev_eq_fn).mono (tendsto_norm_nontangentialFilter (Real.pi / 4))
          (by omega)
      have hprop := finite_even_convergent_properties hpos hτ (by omega : 1 ≤ n)
      obtain ⟨νn, hfin_n, hrep_n⟩ := hprop.2.1
      have hmom_n := hasMomentsUpTo1D_of_representsKacKreinStieltjes_of_hasInvPowerAsymptotic
        hrep_n hasymp_fn
      have := hmom_n.1
      have hf_eq_st : f_n (I * (y : ℂ)) = stieltjesTransform1D νn (I * (y : ℂ)) := by
        rw [stieltjesTransform1D_apply]
        simpa using hrep_n.eq_add_integral hz_ext
      rw [show (mobiusAct (resolventMatrix m l (2 * n) (I * (y : ℂ))) τ).elim 0 id =
        f_n (I * (y : ℂ)) by rfl, hf_eq_st]
      exact norm_stieltjesTransform1D_sub_invPowerPartialSum_I_mul_le hmom_n.2 hy
    have hpt_norm : Tendsto (fun n ↦
        ‖(mobiusAct (resolventMatrix m l (2 * n) (I * (y : ℂ))) τ).elim 0 id -
          invPowerPartialSum s k (I * (y : ℂ))‖)
        atTop (𝓝 ‖g (I * (y : ℂ)) - invPowerPartialSum s k (I * (y : ℂ))‖) :=
      ((hg_conv.tendsto_at hz_ext).sub tendsto_const_nhds).norm
    exact le_of_tendsto hpt_norm (eventually_atTop.mpr ⟨M + 2, hbd_n⟩)
  have hfull_mom : HasFullMoments1D ν s := by
    rw [hasFullMoments1D_iff]
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      refine hasMoment_of_representsKacKreinStieltjes_of_tendsto_I_mul hrep k ih ?_
      have h_err0 : Tendsto (fun n : ℕ ↦ (-(I * ((n : ℂ) + 1)) ^ (k + 1) *
          (g (I * ((n : ℂ) + 1)) - invPowerPartialSum s k (I * ((n : ℂ) + 1)))).re)
          atTop (𝓝 0) := by
        have hnorm0 : Tendsto (fun n : ℕ ↦
            ‖-(I * ((n : ℂ) + 1)) ^ (k + 1) *
              (g (I * ((n : ℂ) + 1)) - invPowerPartialSum s k (I * ((n : ℂ) + 1)))‖)
            atTop (𝓝 0) := by
          have hzero : Tendsto (fun n : ℕ ↦ s (k + 1) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hzero
          set y : ℝ := (n : ℝ) + 1
          have hy : 0 < y := by positivity
          have hyc : ((n : ℂ) + 1) = (y : ℂ) := by dsimp [y]; push_cast; ring
          have hnorm_pow : ‖-(I * (y : ℂ)) ^ (k + 1)‖ = y ^ (k + 1) := by
            rw [norm_neg, norm_pow, norm_mul, norm_I, one_mul, Complex.norm_real,
              Real.norm_of_nonneg hy.le]
          rw [hyc, norm_mul, hnorm_pow]
          calc
            y ^ (k + 1) * ‖g (I * (y : ℂ)) - invPowerPartialSum s k (I * (y : ℂ))‖ ≤
                y ^ (k + 1) * (s (k + 1) / y ^ (k + 2)) :=
              mul_le_mul_of_nonneg_left (hI_bd k y hy) (pow_nonneg hy.le _)
            _ = s (k + 1) / y := by
              rw [pow_succ]; field_simp [hy.ne']; ring
        have hC0 := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0
        simpa only [Function.comp_def, neg_mul, Complex.zero_re] using
          (Complex.continuous_re.tendsto 0).comp hC0
      have h_sum : Tendsto (fun n : ℕ ↦ s k + (-(I * ((n : ℂ) + 1)) ^ (k + 1) *
          (g (I * ((n : ℂ) + 1)) - invPowerPartialSum s k (I * ((n : ℂ) + 1)))).re)
          atTop (𝓝 (s k + 0)) := tendsto_const_nhds.add h_err0
      rw [add_zero] at h_sum
      refine h_sum.congr fun n ↦ ?_
      set z : ℂ := I * ((n : ℂ) + 1)
      have hz0 : z ≠ 0 := by
        refine mul_ne_zero I_ne_zero ?_
        have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
        rw [hcast]
        exact Complex.ofReal_ne_zero.mpr (by positivity)
      have hdiff_id : -(z ^ (k + 1)) *
          (g z - if k = 0 then 0 else invPowerPartialSum s (k - 1) z) =
          (s k : ℂ) + (-(z ^ (k + 1)) * (g z - invPowerPartialSum s k z)) := by
        cases k with
        | zero =>
          simp only [zero_add, pow_one, ↓reduceIte, sub_zero, invPowerPartialSum_zero]
          field_simp [hz0]; ring
        | succ m =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, invPowerPartialSum_succ]
          field_simp [pow_ne_zero (m + 2) hz0]; ring
      have hre_id := congrArg Complex.re hdiff_id
      simpa using hre_id.symm
  refine ⟨ν, hfin, hfull_mom, fun w hw ↦ ?_, ?_⟩
  · rw [hst_eq w hw]
    exact (hg_mob w hw).2
  · rw [solvesFullMP1D_def]
    intro ℓ
    exact solvesTruncatedMP1D_stieltjesTransform1D
      (hasMomentsUpTo1D_iff.mpr fun j _ ↦ hasFullMoments1D_iff.mp hfull_mom j)

/-- **Indeterminate full Stieltjes theorem**: when `hs : IsPosDefStieltjesSeq s` and both
`∑ posDefAtomM s (j + 1)` and `∑ posDefAtomL s (j + 1)` converge:
1. `resolventMatrix ... (2 * N)` converges locally uniformly on `Set.univ` to `resolventMatrixInf`;
2. distinct constant parameters `τ₁ ≠ τ₂` in `[0, ∞) ∪ {∞}` yield distinct moment measures
   `ν₁ ≠ ν₂` realizing `s`;
3. in particular there exist at least two distinct finite Borel measures realizing `s`; and
4. both Hamburger series `∑ |P_i(0)|^2 / b̃_i` and `∑ |Q_i(0)|^2 / b̃_i` converge. -/
theorem stieltjes_indeterminate_of_summable {s : ℕ → ℝ} (hs : IsPosDefStieltjesSeq s)
    (hm_sum : Summable (fun j ↦ posDefAtomM s (j + 1)))
    (hl_sum : Summable (fun j ↦ posDefAtomL s (j + 1))) :
    let mConst := posDefAtomM s
    let lConst := posDefAtomL s
    let m := fun r ↦ Polynomial.C (mConst r)
    let l := fun r ↦ Polynomial.C (lConst r)
    (∀ r c : Fin 2, Differentiable ℂ (fun w ↦ resolventMatrixInf mConst lConst w r c)) ∧
      (∀ r c : Fin 2, TendstoLocallyUniformlyOn
        (fun N w ↦ resolventMatrix m l (2 * N) w r c)
        (fun w ↦ resolventMatrixInf mConst lConst w r c) atTop Set.univ) ∧
      (∀ τ₁ τ₂ : OnePoint ℂ,
        (τ₁ = (∞ : OnePoint ℂ) ∨ ∃ c : ℝ, 0 ≤ c ∧ τ₁ = ((c : ℂ) : OnePoint ℂ)) →
        (τ₂ = (∞ : OnePoint ℂ) ∨ ∃ c : ℝ, 0 ≤ c ∧ τ₂ = ((c : ℂ) : OnePoint ℂ)) →
        τ₁ ≠ τ₂ →
        ∃ ν₁ ν₂ : Measure ℝ≥0, IsFiniteMeasure ν₁ ∧ IsFiniteMeasure ν₂ ∧
          HasFullMoments1D ν₁ s ∧ HasFullMoments1D ν₂ s ∧ ν₁ ≠ ν₂ ∧
          (∀ w ∈ TauCeti.extNonnegReals,
            mobiusAct (resolventMatrixInf mConst lConst w) τ₁ = ↑(stieltjesTransform1D ν₁ w) ∧
            mobiusAct (resolventMatrixInf mConst lConst w) τ₂ = ↑(stieltjesTransform1D ν₂ w)) ∧
          SolvesFullMP1D s (stieltjesTransform1D ν₁) ∧
          SolvesFullMP1D s (stieltjesTransform1D ν₂)) ∧
      (∃ μ₁ μ₂ : Measure ℝ≥0, IsFiniteMeasure μ₁ ∧ IsFiniteMeasure μ₂ ∧
        HasFullMoments1D μ₁ s ∧ HasFullMoments1D μ₂ s ∧ μ₁ ≠ μ₂) ∧
      Summable (fun i ↦
        |(jPolyP (contractedJA mConst lConst) (contractedJB mConst lConst) i).eval 0| ^ 2 /
          bTilde mConst lConst i) ∧
      Summable (fun i ↦
        |(jPolyQ (contractedJA mConst lConst) (contractedJB mConst lConst) i).eval 0| ^ 2 /
          bTilde mConst lConst i) := by
  intro mConst lConst m l
  have hpos := posDefAtoms_pos hs
  have hnonneg : ∀ j ≥ 1, 0 ≤ mConst j ∧ 0 ≤ lConst j := fun j hj ↦
    ⟨(hpos j hj).1.le, (hpos j hj).2.le⟩
  obtain ⟨hdiff_W, hconv_W, _⟩ :=
    resolventMatrixInf_differentiable_and_tendstoLocallyUniformly hnonneg hm_sum hl_sum
  have hdistinct : ∀ τ₁ τ₂ : OnePoint ℂ,
      (τ₁ = (∞ : OnePoint ℂ) ∨ ∃ c : ℝ, 0 ≤ c ∧ τ₁ = ((c : ℂ) : OnePoint ℂ)) →
      (τ₂ = (∞ : OnePoint ℂ) ∨ ∃ c : ℝ, 0 ≤ c ∧ τ₂ = ((c : ℂ) : OnePoint ℂ)) →
      τ₁ ≠ τ₂ →
      ∃ ν₁ ν₂ : Measure ℝ≥0, IsFiniteMeasure ν₁ ∧ IsFiniteMeasure ν₂ ∧
        HasFullMoments1D ν₁ s ∧ HasFullMoments1D ν₂ s ∧ ν₁ ≠ ν₂ ∧
        (∀ w ∈ TauCeti.extNonnegReals,
          mobiusAct (resolventMatrixInf mConst lConst w) τ₁ = ↑(stieltjesTransform1D ν₁ w) ∧
          mobiusAct (resolventMatrixInf mConst lConst w) τ₂ = ↑(stieltjesTransform1D ν₂ w)) ∧
        SolvesFullMP1D s (stieltjesTransform1D ν₁) ∧
        SolvesFullMP1D s (stieltjesTransform1D ν₂) := by
    intro τ₁ τ₂ hτ₁ hτ₂ hne
    obtain ⟨ν₁, hfin₁, hmom₁, hmob₁, hsol₁⟩ :=
      stieltjes_indeterminate_param_realization hs hm_sum hl_sum hτ₁
    obtain ⟨ν₂, hfin₂, hmom₂, hmob₂, hsol₂⟩ :=
      stieltjes_indeterminate_param_realization hs hm_sum hl_sum hτ₂
    have hν_ne : ν₁ ≠ ν₂ := by
      intro heq
      have hneg1 : (-1 : ℂ) ∈ TauCeti.extNonnegReals := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_neg]
        exact TauCeti.ofReal_mem_extNonnegReals_of_neg (by norm_num)
      have hact : mobiusAct (resolventMatrixInf mConst lConst (-1)) τ₁ =
          mobiusAct (resolventMatrixInf mConst lConst (-1)) τ₂ := by
        rw [hmob₁ (-1) hneg1, hmob₂ (-1) hneg1, heq]
      have hdet : (resolventMatrixInf mConst lConst (-1)).det ≠ 0 := by
        rw [det_resolventMatrixInf hnonneg hm_sum hl_sum (-1)]
        exact one_ne_zero
      exact hne ((mobiusAct_bijective hdet).1 hact)
    exact ⟨ν₁, ν₂, hfin₁, hfin₂, hmom₁, hmom₂, hν_ne,
      fun w hw ↦ ⟨hmob₁ w hw, hmob₂ w hw⟩, hsol₁, hsol₂⟩
  obtain ⟨μ₁, μ₂, hfin₁, hfin₂, hmom₁, hmom₂, hne, _⟩ :=
    hdistinct ((0 : ℂ) : OnePoint ℂ) (∞ : OnePoint ℂ) (Or.inr ⟨0, le_rfl, rfl⟩) (Or.inl rfl)
      (OnePoint.coe_ne_infty 0)
  obtain ⟨hP_sum, hQ_sum⟩ :=
    summable_jPoly_eval_zero_sq_div_bTilde_of_summable_atoms hpos hm_sum hl_sum
  exact ⟨hdiff_W, hconv_W, hdistinct, ⟨μ₁, μ₂, hfin₁, hfin₂, hmom₁, hmom₂, hne⟩, hP_sum, hQ_sum⟩

/-- **Complete 1D Stieltjes indeterminacy criterion** (`IsPosDefStieltjesSeq s`): there exist two
distinct finite Borel measures on `ℝ≥0` realizing all moments `s` if and only if both S-fraction
atom series `∑ posDefAtomM s (j + 1)` and `∑ posDefAtomL s (j + 1)` converge. -/
theorem stieltjes_1D_indeterminate_iff {s : ℕ → ℝ} (hs : IsPosDefStieltjesSeq s) :
    (∃ μ₁ μ₂ : Measure ℝ≥0, IsFiniteMeasure μ₁ ∧ IsFiniteMeasure μ₂ ∧
      HasFullMoments1D μ₁ s ∧ HasFullMoments1D μ₂ s ∧ μ₁ ≠ μ₂) ↔
      Summable (fun j ↦ posDefAtomM s (j + 1)) ∧ Summable (fun j ↦ posDefAtomL s (j + 1)) := by
  constructor
  · rintro ⟨μ₁, μ₂, hfin₁, hfin₂, hmom₁, hmom₂, hne⟩
    by_contra hnot
    obtain ⟨σ, _, _, huniq⟩ := stieltjes_1D_measure_unique_of_not_summable hs hnot
    exact hne ((huniq μ₁ hfin₁ hmom₁).trans (huniq μ₂ hfin₂ hmom₂).symm)
  · rintro ⟨hm_sum, hl_sum⟩
    exact (stieltjes_indeterminate_of_summable hs hm_sum hl_sum).2.2.2.1

end IndeterminateCase

end Papers.arxiv_2501_05853

end
end
