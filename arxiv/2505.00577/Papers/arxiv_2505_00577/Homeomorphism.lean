module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Xin, Bingzhe Hou, "Topologically
   conjugate classification of diagonal operators", arXiv:2505.00577,
   https://arxiv.org/abs/2505.00577. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00577.NonlinearEstimates

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Continuity, Cauchy Preimage Criterion, and Homeomorphism Property of $h^{\mathfrak{S}}_p$

Formalizes Lemma `continuous`, Lemma `CtoC`, and the Key Lemma from Yue Xin and Bingzhe Hou,
*Topologically conjugate classification of diagonal operators* (`arXiv:2505.00577`), Section 2,
together with the positive-scalar semiconjugacy `h^{\mathfrak{S}}_p(\rho x) =
D_{\{\rho^{s_n}\}}(h^{\mathfrak{S}}_p(x))` used in Section 3.

## Main declarations

- `Papers.arxiv_2505_00577.continuous_nonlinearMap`: Lemma `continuous`, proving continuity of
  `nonlinearMap p hp s hs` on `lp (fun _ : ℕ ↦ ℂ) p`.
- `Papers.arxiv_2505_00577.cauchySeq_of_cauchySeq_nonlinearMap`: Lemma `CtoC`, showing that
  any sequence `x` in `lp (fun _ : ℕ ↦ ℂ) p` whose image `nonlinearMap p hp s hs (x m)` is
  Cauchy is itself Cauchy.
- `Papers.arxiv_2505_00577.nonlinearMap_bijective`: bijectivity of `nonlinearMap p hp s hs` via
  backward recursion on finitely supported sequences, density, and Lemma `CtoC`.
- `Papers.arxiv_2505_00577.nonlinearHomeomorph`: Key Lemma, packaging `nonlinearMap p hp s hs`
  as a self-homeomorphism `lp (fun _ : ℕ ↦ ℂ) p ≃ₜ lp (fun _ : ℕ ↦ ℂ) p`.
- `Papers.arxiv_2505_00577.nonlinearHomeomorph_apply`: simp/grind evaluation lemma for
  `nonlinearHomeomorph`.
- `Papers.arxiv_2505_00577.isTopologicallyConjugate_rpow_smul_diagonalOp_absSeq`: semiconjugacy
  intertwining `ρ • I` (`ρ > 0`) and `diagonalOp p (fun n ↦ (ρ ^ (s n) : ℂ)) hw` via
  `nonlinearHomeomorph p hp s hs`.

## Source correspondence

- Lemma `continuous` (`diagonal_operators.tex:350-374`): `continuous_nonlinearMap`.
- Lemma `CtoC` (`diagonal_operators.tex:377-461`): `cauchySeq_of_cauchySeq_nonlinearMap`.
- Key Lemma (`diagonal_operators.tex:225-229, 465-489`): `nonlinearMap_bijective`,
  `nonlinearHomeomorph`, `nonlinearHomeomorph_apply`.
- Scaling semiconjugacy (`diagonal_operators.tex:552-556`):
  `isTopologicallyConjugate_rpow_smul_diagonalOp_absSeq`.
-/

@[expose] public section

namespace Papers.arxiv_2505_00577

open Filter Function Topology
open scoped ENNReal NNReal lp

/-! ### 1. Elementary `lp` tail-sum, coordinate continuity, and Cauchy helpers -/

section TailAndCoordHelpers

private lemma rpow_add_le_two_rpow_mul {u v q : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hq : 0 < q) :
    (u + v) ^ q ≤ (2 : ℝ) ^ q * (u ^ q + v ^ q) := by
  have hsum_le : u + v ≤ 2 * max u v := by
    linarith [le_max_left u v, le_max_right u v]
  have hmax_rpow : (max u v) ^ q ≤ u ^ q + v ^ q := by
    rcases le_total u v with huv | hvu
    · rw [max_eq_right huv]; linarith [Real.rpow_nonneg hu q]
    · rw [max_eq_left hvu]; linarith [Real.rpow_nonneg hv q]
  calc
    (u + v) ^ q ≤ (2 * max u v) ^ q := Real.rpow_le_rpow (by linarith) hsum_le hq.le
    _ = (2 : ℝ) ^ q * (max u v) ^ q := Real.mul_rpow zero_le_two (le_max_of_le_left hu)
    _ ≤ (2 : ℝ) ^ q * (u ^ q + v ^ q) :=
      mul_le_mul_of_nonneg_left hmax_rpow (Real.rpow_nonneg zero_le_two q)

private lemma tailSum_sub_le {p : ℝ≥0∞} (hp0 : 0 < p.toReal)
    (x y : lp (fun _ : ℕ ↦ ℂ) p) (N : ℕ) :
    tailSum p (x - y) N ≤ (2 : ℝ) ^ p.toReal * (tailSum p x N + tailSum p y N) := by
  rw [tailSum_def, tailSum_def, tailSum_def]
  have hx := summable_norm_rpow_shift hp0 x N
  have hy := summable_norm_rpow_shift hp0 y N
  have hxy := summable_norm_rpow_shift hp0 (x - y) N
  rw [← hx.tsum_add hy, ← (hx.add hy).tsum_mul_left]
  refine hxy.tsum_le_tsum (fun k ↦ ?_) ((hx.add hy).mul_left _)
  simp only [lp.coeFn_sub, Pi.sub_apply]
  calc
    ‖x (N + k) - y (N + k)‖ ^ p.toReal
      ≤ (‖x (N + k)‖ + ‖y (N + k)‖) ^ p.toReal :=
        Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) hp0.le
    _ ≤ (2 : ℝ) ^ p.toReal * (‖x (N + k)‖ ^ p.toReal + ‖y (N + k)‖ ^ p.toReal) :=
        rpow_add_le_two_rpow_mul (norm_nonneg _) (norm_nonneg _) hp0

private lemma tailSum_add_le {p : ℝ≥0∞} (hp0 : 0 < p.toReal)
    (x y : lp (fun _ : ℕ ↦ ℂ) p) (N : ℕ) :
    tailSum p (x + y) N ≤ (2 : ℝ) ^ p.toReal * (tailSum p x N + tailSum p y N) := by
  have h1 := tailSum_sub_le hp0 x (-y) N
  have h2 : tailSum p (-y) N = tailSum p y N := by simp [tailSum_def]
  rw [sub_neg_eq_add, h2] at h1
  exact h1

private lemma tailSum_le_norm_rpow {p : ℝ≥0∞} (hp0 : 0 < p.toReal)
    (x : lp (fun _ : ℕ ↦ ℂ) p) (N : ℕ) :
    tailSum p x N ≤ ‖x‖ ^ p.toReal := by
  have h := sum_range_add_tailSum hp0 x N
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range N, ‖x k‖ ^ p.toReal :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  linarith

private lemma continuous_lp_eval {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ) :
    Continuous (fun x : lp (fun _ : ℕ ↦ ℂ) p ↦ x n) := by
  have hp_ne : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  rw [Metric.continuous_iff]
  refine fun x ε hε ↦ ⟨ε, hε, fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  exact (lp.norm_apply_le_norm hp_ne (y - x) n).trans_lt hy

private lemma cauchySeq_lp_eval {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {x : ℕ → lp (fun _ : ℕ ↦ ℂ) p} (hx : CauchySeq x) (n : ℕ) :
    CauchySeq (fun m : ℕ ↦ x m n) := by
  have hp_ne : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  rw [Metric.cauchySeq_iff] at hx ⊢
  intro ε hε
  obtain ⟨M, hM⟩ := hx ε hε
  refine ⟨M, fun m₁ hm₁ m₂ hm₂ ↦ ?_⟩
  have h := hM m₁ hm₁ m₂ hm₂
  rw [dist_eq_norm] at h ⊢
  exact (lp.norm_apply_le_norm hp_ne (x m₁ - x m₂) n).trans_lt h

private lemma continuous_tailSum {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp0 : 0 < p.toReal) (n : ℕ) :
    Continuous (fun x : lp (fun _ : ℕ ↦ ℂ) p ↦ tailSum p x n) := by
  have heq : (fun x : lp (fun _ : ℕ ↦ ℂ) p ↦ tailSum p x n) =
      fun x ↦ ‖x‖ ^ p.toReal - ∑ k ∈ Finset.range n, ‖x k‖ ^ p.toReal := by
    ext x; linarith [sum_range_add_tailSum hp0 x n]
  rw [heq]
  have hsum_cont : ∀ m : ℕ,
      Continuous (fun x : lp (fun _ : ℕ ↦ ℂ) p ↦ ∑ k ∈ Finset.range m, ‖x k‖ ^ p.toReal) := by
    intro m
    induction m with
    | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact continuous_const
    | succ m ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add ((Real.continuous_rpow_const hp0.le).comp
        (continuous_norm.comp (continuous_lp_eval (p := p) m)))
  exact ((Real.continuous_rpow_const hp0.le).comp continuous_norm).sub (hsum_cont n)

private lemma continuousAt_unitPhase_of_ne_zero {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    ContinuousAt unitPhase z₀ := by
  have hdiv : ContinuousAt (fun z : ℂ ↦ z / (‖z‖ : ℂ)) z₀ :=
    continuousAt_id.div (Complex.continuous_ofReal.continuousAt.comp continuous_norm.continuousAt)
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz₀))
  refine hdiv.congr ?_
  filter_upwards [continuousAt_id.eventually_ne hz₀] with z hz
  exact (unitPhase_of_ne_zero hz).symm

private lemma continuous_nonlinearCoord {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp0 : 0 < p.toReal)
    {s : ℕ → ℝ} (hs1 : ∀ n, 1 ≤ s n) (n : ℕ) :
    Continuous (fun x : lp (fun _ : ℕ ↦ ℂ) p ↦ nonlinearCoord p s x n) := by
  have hs0 : 0 < s n := zero_lt_one.trans_le (hs1 n)
  let amp : lp (fun _ : ℕ ↦ ℂ) p → ℝ := fun x ↦
    ((tailSum p x n) ^ (s n) - (tailSum p x (n + 1)) ^ (s n)) ^ (1 / p.toReal)
  have hamp_cont : Continuous amp :=
    (Real.continuous_rpow_const (by positivity)).comp
      (((Real.continuous_rpow_const hs0.le).comp (continuous_tailSum hp0 n)).sub
        ((Real.continuous_rpow_const hs0.le).comp (continuous_tailSum hp0 (n + 1))))
  rw [continuous_iff_continuousAt]
  intro a
  by_cases ha : a n = 0
  · have hamp_zero : amp a = 0 := by
      have htail : tailSum p a n = tailSum p a (n + 1) := by
        rw [tailSum_eq_norm_rpow_add_succ hp0 a n, ha, norm_zero, Real.zero_rpow hp0.ne', zero_add]
      dsimp [amp]; rw [htail, sub_self, Real.zero_rpow (one_div_ne_zero hp0.ne')]
    have hamp_tendsto : Tendsto amp (nhds a) (nhds 0) := by
      rw [← hamp_zero]
      exact hamp_cont.continuousAt
    rw [ContinuousAt, nonlinearCoord_of_coord_eq_zero p s a ha, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) hamp_tendsto
    rw [nonlinearCoord_def, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hnonneg : 0 ≤ amp x :=
      Real.rpow_nonneg (tailSum_rpow_sub_nonneg hp0 (fun k ↦ le_trans zero_le_one (hs1 k)) x n) _
    rw [abs_of_nonneg hnonneg]
    exact mul_le_of_le_one_left hnonneg (norm_unitPhase_le_one (x n))
  · have heval_cont : ContinuousAt (fun x : lp (fun _ : ℕ ↦ ℂ) p ↦ x n) a :=
      (continuous_lp_eval (p := p) n).continuousAt
    have hphase_cont : ContinuousAt (fun x : lp (fun _ : ℕ ↦ ℂ) p ↦ unitPhase (x n)) a :=
      ContinuousAt.comp (f := fun x : lp (fun _ : ℕ ↦ ℂ) p ↦ x n) (g := unitPhase)
        (continuousAt_unitPhase_of_ne_zero ha) heval_cont
    have hmul : ContinuousAt
        (fun x : lp (fun _ : ℕ ↦ ℂ) p ↦ unitPhase (x n) * (amp x : ℂ)) a :=
      hphase_cont.mul (Complex.continuous_ofReal.continuousAt.comp hamp_cont.continuousAt)
    simpa [nonlinearCoord_def, amp] using hmul

private lemma sum_range_lt_of_forall_lt {K : ℕ} {f : ℕ → ℝ} {B : ℝ} (hB : 0 < B)
    (hf : ∀ k ∈ Finset.range K, f k < B / ((K : ℝ) + 1)) :
    ∑ k ∈ Finset.range K, f k < B := by
  have hle : ∑ k ∈ Finset.range K, f k ≤ (K : ℝ) * (B / ((K : ℝ) + 1)) := by
    calc
      ∑ k ∈ Finset.range K, f k ≤ ∑ _k ∈ Finset.range K, B / ((K : ℝ) + 1) :=
        Finset.sum_le_sum fun k hk ↦ (hf k hk).le
      _ = (K : ℝ) * (B / ((K : ℝ) + 1)) := by simp
  have hdiv : (K : ℝ) / ((K : ℝ) + 1) < 1 :=
    (div_lt_one (by positivity : (0 : ℝ) < (K : ℝ) + 1)).mpr (by linarith)
  have heq : (K : ℝ) * (B / ((K : ℝ) + 1)) = ((K : ℝ) / ((K : ℝ) + 1)) * B := by field_simp
  nlinarith

private lemma cauchySeq_lp_of_uniform_tailSum {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp0 : 0 < p.toReal)
    {x : ℕ → lp (fun _ : ℕ ↦ ℂ) p}
    (htail : ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ m : ℕ, tailSum p (x m) N < η)
    (hcoord : ∀ n : ℕ, CauchySeq (fun m : ℕ ↦ x m n)) :
    CauchySeq x := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hεp : 0 < ε ^ p.toReal := Real.rpow_pos_of_pos hε _
  obtain ⟨N, hN⟩ := htail (ε ^ p.toReal / (4 * (2 : ℝ) ^ p.toReal)) (by positivity)
  have hcoord_M : ∀ n : ℕ, ∃ M : ℕ, ∀ m₁ ≥ M, ∀ m₂ ≥ M,
      ‖x m₁ n - x m₂ n‖ ^ p.toReal < (ε ^ p.toReal / 2) / ((N : ℝ) + 1) := by
    intro n
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp (hcoord n)
      (((ε ^ p.toReal / 2) / ((N : ℝ) + 1)) ^ (1 / p.toReal)) (by positivity)
    refine ⟨M, fun m₁ hm₁ m₂ hm₂ ↦ ?_⟩
    have hd : ‖x m₁ n - x m₂ n‖ < ((ε ^ p.toReal / 2) / ((N : ℝ) + 1)) ^ (1 / p.toReal) := by
      simpa [dist_eq_norm] using hM m₁ hm₁ m₂ hm₂
    have hr := Real.rpow_lt_rpow (norm_nonneg _) hd hp0
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one] at hr
  choose M_of hM_of using hcoord_M
  refine ⟨(Finset.range N).sup M_of, fun m₁ hm₁ m₂ hm₂ ↦ ?_⟩
  have hfin_lt : ∑ n ∈ Finset.range N, ‖x m₁ n - x m₂ n‖ ^ p.toReal < ε ^ p.toReal / 2 :=
    sum_range_lt_of_forall_lt (by positivity) fun n hn ↦
      hM_of n m₁ ((Finset.le_sup hn).trans hm₁) m₂ ((Finset.le_sup hn).trans hm₂)
  have htail_two : (2 : ℝ) ^ p.toReal * (tailSum p (x m₁) N + tailSum p (x m₂) N) <
      ε ^ p.toReal / 2 := by
    have hlt := mul_lt_mul_of_pos_left (add_lt_add (hN m₁) (hN m₂))
      (by positivity : (0 : ℝ) < (2 : ℝ) ^ p.toReal)
    have hrhs : (2 : ℝ) ^ p.toReal * (ε ^ p.toReal / (4 * (2 : ℝ) ^ p.toReal) +
        ε ^ p.toReal / (4 * (2 : ℝ) ^ p.toReal)) = ε ^ p.toReal / 2 := by field_simp; norm_num
    linarith
  have hnorm_p : ‖x m₁ - x m₂‖ ^ p.toReal < ε ^ p.toReal := by
    have hsplit := sum_range_add_tailSum hp0 (x m₁ - x m₂) N
    have htail_diff := tailSum_sub_le hp0 (x m₁) (x m₂) N
    simp only [lp.coeFn_sub, Pi.sub_apply] at hsplit
    linarith
  rw [dist_eq_norm]
  have hr := Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) _) hnorm_p
    (by positivity : 0 < 1 / p.toReal)
  rwa [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hε.le,
    mul_one_div_cancel hp0.ne', Real.rpow_one, Real.rpow_one] at hr

end TailAndCoordHelpers

/-! ### 2. Lemma `continuous`: Continuity of $h^{\mathfrak{S}}_p$ on $\ell^p$ -/

section Continuity

private lemma exists_tailSum_mul_lt {p : ℝ≥0∞} (hp0 : 0 < p.toReal)
    (z : lp (fun _ : ℕ ↦ ℂ) p) {C B : ℝ} (hC : 0 < C) (hB : 0 < B) :
    ∃ N : ℕ, ∀ n ≥ N, C * tailSum p z n < B := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_tailSum_zero hp0 z) (B / C) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlt := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tailSum_nonneg p z n)] at hlt
  have hmul := mul_lt_mul_of_pos_left hlt hC
  rwa [mul_div_cancel₀ _ hC.ne'] at hmul

/-- **Lemma `continuous`**: For every valid exponent sequence `s`, the nonlinear map
`nonlinearMap p hp s hs : lp (fun _ : ℕ ↦ ℂ) p → lp (fun _ : ℕ ↦ ℂ) p` is continuous. -/
theorem continuous_nonlinearMap {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {s : ℕ → ℝ} (hs : IsValidExponentSeq s) :
    Continuous (nonlinearMap p hp s hs) := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  obtain ⟨r, hr, hsr⟩ := exists_nat_upper_bound hs
  rw [continuous_iff_seqContinuous]
  intro x a hxa
  set y : ℕ → lp (fun _ : ℕ ↦ ℂ) p := fun m ↦ nonlinearMap p hp s hs (x m)
  set ya : lp (fun _ : ℕ ↦ ℂ) p := nonlinearMap p hp s hs a
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hεp : 0 < ε ^ p.toReal := Real.rpow_pos_of_pos hε _
  set C₂ : ℝ := (2 : ℝ) ^ p.toReal
  have hC₂ : 0 < C₂ := by positivity
  set η : ℝ := min (1 / 4) (ε ^ p.toReal / (8 * C₂))
  have hη : 0 < η := by positivity
  obtain ⟨N₁, hN₁⟩ := exists_tailSum_mul_lt hp0 ya hC₂ (by positivity : 0 < ε ^ p.toReal / 4)
  obtain ⟨N₂, hN₂⟩ := exists_tailSum_mul_lt hp0 a hC₂ hη
  set N : ℕ := max N₁ N₂
  have hya_N : C₂ * tailSum p ya N < ε ^ p.toReal / 4 := hN₁ N (le_max_left N₁ N₂)
  have ha_N : C₂ * tailSum p a N < η := hN₂ N (le_max_right N₁ N₂)
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp hxa ((η / C₂) ^ (1 / p.toReal)) (by positivity)
  have hy_tail : ∀ m ≥ M₁, C₂ * tailSum p (y m) N < ε ^ p.toReal / 2 := by
    intro m hm
    have hxm_diff : C₂ * ‖x m - a‖ ^ p.toReal < η := by
      have hd : ‖x m - a‖ < (η / C₂) ^ (1 / p.toReal) := by simpa [dist_eq_norm] using hM₁ m hm
      have hrp := Real.rpow_lt_rpow (norm_nonneg _) hd hp0
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one] at hrp
      have hmul := mul_lt_mul_of_pos_left hrp hC₂
      rwa [mul_div_cancel₀ _ hC₂.ne'] at hmul
    have hxm_tail : tailSum p (x m) N < 2 * η := by
      have hnorm_le := tailSum_le_norm_rpow hp0 (x m - a) N
      have hsum_step : tailSum p (x m) N ≤ C₂ * (tailSum p (x m - a) N + tailSum p a N) := by
        simpa [sub_add_cancel] using tailSum_add_le hp0 (x m - a) a N
      nlinarith [hC₂.le]
    have hxm_half : tailSum p (x m) N ≤ 1 / 2 := by
      have : η ≤ 1 / 4 := min_le_left _ _
      linarith
    have hym_le := (tailSum_nonlinearMap_bounds hp hs hr hsr (x m) hxm_half).2
    have hη_le : η ≤ ε ^ p.toReal / (8 * C₂) := min_le_right _ _
    have heq : C₂ * (2 * (2 * (ε ^ p.toReal / (8 * C₂)))) = ε ^ p.toReal / 2 := by
      field_simp [hC₂.ne']; norm_num
    nlinarith
  have hfin_tendsto : Tendsto (fun m ↦ ∑ n ∈ Finset.range N, ‖y m n - ya n‖ ^ p.toReal)
      atTop (nhds 0) := by
    induction N with
    | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact tendsto_const_nhds
    | succ N ih =>
      simp only [Finset.sum_range_succ]
      have hc : Tendsto (fun m ↦ y m N) atTop (nhds (ya N)) :=
        ((continuous_nonlinearCoord hp0 hs.1 N).tendsto a).comp hxa
      have hnorm0 : Tendsto (fun m ↦ ‖y m N - ya N‖) atTop (nhds 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hc)
      have hterm : Tendsto (fun m ↦ ‖y m N - ya N‖ ^ p.toReal) atTop (nhds 0) := by
        simpa only [Function.comp_def, Real.zero_rpow hp0.ne'] using
          ((Real.continuous_rpow_const hp0.le).tendsto 0).comp hnorm0
      simpa using ih.add hterm
  obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp hfin_tendsto (ε ^ p.toReal / 4) (by positivity)
  refine ⟨max M₁ M₂, fun m hm ↦ ?_⟩
  have hfin_lt : ∑ n ∈ Finset.range N, ‖y m n - ya n‖ ^ p.toReal < ε ^ p.toReal / 4 := by
    have hnonneg : 0 ≤ ∑ n ∈ Finset.range N, ‖y m n - ya n‖ ^ p.toReal :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have := hM₂ m ((le_max_right M₁ M₂).trans hm)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at this
  have hnorm_p : ‖y m - ya‖ ^ p.toReal < ε ^ p.toReal := by
    have hsplit := sum_range_add_tailSum hp0 (y m - ya) N
    have htail_diff := tailSum_sub_le hp0 (y m) ya N
    simp only [lp.coeFn_sub, Pi.sub_apply] at hsplit
    linarith [hy_tail m ((le_max_left M₁ M₂).trans hm)]
  rw [dist_eq_norm]
  have hrp := Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) _) hnorm_p
    (by positivity : 0 < 1 / p.toReal)
  rwa [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hε.le,
    mul_one_div_cancel hp0.ne', Real.rpow_one, Real.rpow_one] at hrp

end Continuity

/-! ### 3. Lemma `CtoC`: Cauchy sequences have Cauchy preimages -/

section CauchyPreimage

private lemma tailSum_le_half_of_tailSum_nonlinearMap_lt {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {s : ℕ → ℝ} (hs : IsValidExponentSeq s) {r : ℕ} (hr : 1 ≤ r) (hsr : ∀ n, s n ≤ (r : ℝ))
    (z : lp (fun _ : ℕ ↦ ℂ) p) (N₀ : ℕ)
    (hy : tailSum p (nonlinearMap p hp s hs z) N₀ < (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ r) :
    tailSum p z N₀ ≤ 1 / 2 := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  by_contra hgt
  push Not at hgt
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp (tendsto_tailSum_zero hp0 z) (1 / 2) (by norm_num)
  have hk_le : tailSum p z k ≤ 1 / 2 := by
    have h := hk k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tailSum_nonneg p z k)] at h
    exact h.le
  have hN₀_lt_k : N₀ < k := by
    by_contra hle; push Not at hle; linarith [tailSum_antitone hp0 z hle]
  classical
  have hex : ∃ j : ℕ, N₀ ≤ j ∧ tailSum p z j ≤ 1 / 2 := ⟨k, hN₀_lt_k.le, hk_le⟩
  set j₀ : ℕ := Nat.find hex
  have hj₀_spec : N₀ ≤ j₀ ∧ tailSum p z j₀ ≤ 1 / 2 := Nat.find_spec hex
  have hN₀_lt_j₀ : N₀ < j₀ := by
    refine lt_of_le_of_ne hj₀_spec.1 fun heq ↦ ?_
    rw [← heq] at hj₀_spec
    linarith
  obtain ⟨K, hK_eq⟩ := Nat.exists_eq_add_of_lt hN₀_lt_j₀
  rw [hK_eq] at hj₀_spec
  have hK_ge : N₀ ≤ N₀ + K := Nat.le_add_right N₀ K
  have hK_gt : 1 / 2 < tailSum p z (N₀ + K) := by
    by_contra hle; push Not at hle
    have hlt_find : N₀ + K < j₀ := by
      rw [hK_eq]
      exact Nat.lt_succ_self (N₀ + K)
    exact Nat.find_min hex hlt_find ⟨hK_ge, hle⟩
  set yz := nonlinearMap p hp s hs z
  rcases le_or_gt (1 / 4 : ℝ) (tailSum p z (N₀ + K + 1)) with hquarter | hquarter
  · have hlow := (tailSum_nonlinearMap_bounds hp hs hr hsr z hj₀_spec.2).1
    have hpow_le := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) hquarter r
    have hanti := tailSum_antitone hp0 yz (by omega : N₀ ≤ N₀ + K + 1)
    nlinarith
  · have hsK1 : 1 ≤ s (N₀ + K) := hs.1 (N₀ + K)
    have hsK0 : 0 < s (N₀ + K) := zero_lt_one.trans_le hsK1
    have ha_rpow : (1 / 2 : ℝ) ^ (s (N₀ + K)) ≤ (tailSum p z (N₀ + K)) ^ (s (N₀ + K)) :=
      Real.rpow_le_rpow (by norm_num) hK_gt.le hsK0.le
    have hb_rpow : (tailSum p z (N₀ + K + 1)) ^ (s (N₀ + K)) ≤
        (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (s (N₀ + K)) := by
      have h1 : (tailSum p z (N₀ + K + 1)) ^ (s (N₀ + K)) ≤ (1 / 4 : ℝ) ^ (s (N₀ + K)) :=
        Real.rpow_le_rpow (tailSum_nonneg p z _) hquarter.le hsK0.le
      have h2 : (1 / 4 : ℝ) ^ (s (N₀ + K)) =
          (1 / 2 : ℝ) ^ (s (N₀ + K)) * (1 / 2 : ℝ) ^ (s (N₀ + K)) := by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) by norm_num,
          Real.mul_rpow (by norm_num) (by norm_num)]
      have h3 : (1 / 2 : ℝ) ^ (s (N₀ + K)) ≤ (1 / 2 : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1) hsK1
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (s (N₀ + K))]
    have hr_le : (1 / 4 : ℝ) ^ r ≤ (1 / 2 : ℝ) ^ (s (N₀ + K)) := by
      have h1 : (1 / 4 : ℝ) ^ r ≤ (1 / 2 : ℝ) ^ r := pow_le_pow_left₀ (by norm_num) (by norm_num) r
      have h2 : (1 / 2 : ℝ) ^ r ≤ (1 / 2 : ℝ) ^ (s (N₀ + K)) := by
        rw [← Real.rpow_natCast (1 / 2 : ℝ) r]
        exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (hsr (N₀ + K))
      exact h1.trans h2
    have hcoord_ge : (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ r ≤ ‖yz (N₀ + K)‖ ^ p.toReal := by
      rw [nonlinearMap_apply, norm_nonlinearCoord_rpow hp0 (fun k ↦ zero_lt_one.trans_le (hs.1 k))]
      nlinarith
    have hyz_ge : ‖yz (N₀ + K)‖ ^ p.toReal ≤ tailSum p yz N₀ :=
      (by linarith [tailSum_eq_norm_rpow_add_succ hp0 yz (N₀ + K),
        tailSum_nonneg p yz (N₀ + K + 1)] : ‖yz (N₀ + K)‖ ^ p.toReal ≤ tailSum p yz (N₀ + K)).trans
        (tailSum_antitone hp0 yz hK_ge)
    linarith

private lemma tailSum_eq_rpow_add_succ {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {s : ℕ → ℝ} (hs : IsValidExponentSeq s) (z : lp (fun _ : ℕ ↦ ℂ) p) (n : ℕ) :
    tailSum p z n =
      (‖nonlinearMap p hp s hs z n‖ ^ p.toReal + (tailSum p z (n + 1)) ^ (s n)) ^ (1 / s n) := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hs0 : 0 < s n := zero_lt_one.trans_le (hs.1 n)
  have hnorm := norm_nonlinearCoord_rpow hp0 (fun k ↦ zero_lt_one.trans_le (hs.1 k)) z n
  have hsum : ‖nonlinearMap p hp s hs z n‖ ^ p.toReal + (tailSum p z (n + 1)) ^ (s n) =
      (tailSum p z n) ^ (s n) := by rw [nonlinearMap_apply, hnorm]; ring
  rw [hsum, ← Real.rpow_mul (tailSum_nonneg p z n), mul_one_div_cancel hs0.ne', Real.rpow_one]

private lemma abs_tailSum_sub_le_succ {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {s : ℕ → ℝ} (hs : IsValidExponentSeq s)
    (z₁ z₂ : lp (fun _ : ℕ ↦ ℂ) p) (n : ℕ) :
    |tailSum p z₁ n - tailSum p z₂ n| ≤
      |‖nonlinearMap p hp s hs z₁ n‖ ^ (p.toReal / s n) -
        ‖nonlinearMap p hp s hs z₂ n‖ ^ (p.toReal / s n)| +
      |tailSum p z₁ (n + 1) - tailSum p z₂ (n + 1)| := by
  have hs1 : 1 ≤ s n := hs.1 n
  have hs0 : 0 < s n := zero_lt_one.trans_le hs1
  set w₁ := nonlinearMap p hp s hs z₁
  set w₂ := nonlinearMap p hp s hs z₂
  rw [tailSum_eq_rpow_add_succ hp hs z₁ n, tailSum_eq_rpow_add_succ hp hs z₂ n]
  set mid : ℝ := (‖w₂ n‖ ^ p.toReal + (tailSum p z₁ (n + 1)) ^ (s n)) ^ (1 / s n)
  have htri := abs_sub_le ((‖w₁ n‖ ^ p.toReal + (tailSum p z₁ (n + 1)) ^ (s n)) ^ (1 / s n))
    mid ((‖w₂ n‖ ^ p.toReal + (tailSum p z₂ (n + 1)) ^ (s n)) ^ (1 / s n))
  have hw_rpow : ∀ w : lp (fun _ : ℕ ↦ ℂ) p,
      ‖w n‖ ^ p.toReal = (‖w n‖ ^ (p.toReal / s n)) ^ (s n) := fun w ↦ by
    rw [← Real.rpow_mul (norm_nonneg _), div_mul_cancel₀ _ hs0.ne']
  have hterm1 :
      |(‖w₁ n‖ ^ p.toReal + (tailSum p z₁ (n + 1)) ^ (s n)) ^ (1 / s n) - mid| ≤
        |‖w₁ n‖ ^ (p.toReal / s n) - ‖w₂ n‖ ^ (p.toReal / s n)| := by
    dsimp [mid]
    rw [hw_rpow w₁, hw_rpow w₂, add_comm ((‖w₁ n‖ ^ (p.toReal / s n)) ^ (s n)),
      add_comm ((‖w₂ n‖ ^ (p.toReal / s n)) ^ (s n))]
    exact rpow_add_rpow_lipschitz_nonneg (Real.rpow_nonneg (tailSum_nonneg p z₁ _) _) hs1
      (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hterm2 :
      |mid - (‖w₂ n‖ ^ p.toReal + (tailSum p z₂ (n + 1)) ^ (s n)) ^ (1 / s n)| ≤
        |tailSum p z₁ (n + 1) - tailSum p z₂ (n + 1)| := by
    dsimp [mid]
    exact rpow_add_rpow_lipschitz_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hs1
      (tailSum_nonneg p z₁ _) (tailSum_nonneg p z₂ _)
  linarith

private lemma abs_tailSum_sub_le_add {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {s : ℕ → ℝ} (hs : IsValidExponentSeq s)
    (z₁ z₂ : lp (fun _ : ℕ ↦ ℂ) p) (n K : ℕ) :
    |tailSum p z₁ n - tailSum p z₂ n| ≤
      (∑ k ∈ Finset.range K,
        |‖nonlinearMap p hp s hs z₁ (n + k)‖ ^ (p.toReal / s (n + k)) -
          ‖nonlinearMap p hp s hs z₂ (n + k)‖ ^ (p.toReal / s (n + k))|) +
      |tailSum p z₁ (n + K) - tailSum p z₂ (n + K)| := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hstep := abs_tailSum_sub_le_succ hp hs z₁ z₂ (n + K)
    rw [Nat.add_assoc] at hstep
    linarith

private lemma unitPhase_unitPhase_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    unitPhase (unitPhase z) = unitPhase z := by
  have hup_ne : unitPhase z ≠ 0 := by
    intro hzero; have hnorm := norm_unitPhase_of_ne_zero hz; rw [hzero, norm_zero] at hnorm
    norm_num at hnorm
  rw [unitPhase_of_ne_zero hup_ne, norm_unitPhase_of_ne_zero hz, Complex.ofReal_one, div_one]

private lemma unitPhase_nonlinearMap_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {s : ℕ → ℝ} (hs : IsValidExponentSeq s) (z : lp (fun _ : ℕ ↦ ℂ) p) (n : ℕ) :
    unitPhase (nonlinearMap p hp s hs z n) = unitPhase (z n) := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hs0 : 0 < s n := zero_lt_one.trans_le (hs.1 n)
  by_cases hzn : z n = 0
  · simp [nonlinearMap_apply, nonlinearCoord_of_coord_eq_zero p s z hzn, hzn]
  · set amp : ℝ := ((tailSum p z n) ^ (s n) - (tailSum p z (n + 1)) ^ (s n)) ^ (1 / p.toReal)
    have hlt : tailSum p z (n + 1) < tailSum p z n := by
      rw [tailSum_eq_norm_rpow_add_succ hp0 z n]
      linarith [Real.rpow_pos_of_pos (norm_pos_iff.mpr hzn) p.toReal]
    have hamp_pos : 0 < amp := Real.rpow_pos_of_pos
      (sub_pos.mpr (Real.rpow_lt_rpow (tailSum_nonneg p z _) hlt hs0)) _
    have hy_eq : nonlinearMap p hp s hs z n = (amp : ℂ) * unitPhase (z n) := by
      simp only [nonlinearMap_apply, nonlinearCoord_def, amp]; ring
    rw [hy_eq, unitPhase_smul_pos hamp_pos, unitPhase_unitPhase_of_ne_zero hzn]

/-- **Lemma `CtoC`**: If `{x m}` is a sequence in `lp (fun _ : ℕ ↦ ℂ) p` such that
`{nonlinearMap p hp s hs (x m)}` is Cauchy, then `{x m}` is itself a Cauchy sequence. -/
theorem cauchySeq_of_cauchySeq_nonlinearMap {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {s : ℕ → ℝ} (hs : IsValidExponentSeq s) {x : ℕ → lp (fun _ : ℕ ↦ ℂ) p}
    (hy : CauchySeq (fun m ↦ nonlinearMap p hp s hs (x m))) :
    CauchySeq x := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  obtain ⟨r, hr, hsr⟩ := exists_nat_upper_bound hs
  set y : ℕ → lp (fun _ : ℕ ↦ ℂ) p := fun m ↦ nonlinearMap p hp s hs (x m)
  set C₂ : ℝ := (2 : ℝ) ^ p.toReal
  have hC₂ : 0 < C₂ := by positivity
  have hC₂_ge_one : 1 ≤ C₂ := Real.one_le_rpow one_le_two hp0.le
  have hunif_tail : ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ m : ℕ, tailSum p (x m) N < η := by
    intro η hη
    set η' : ℝ := min η (1 / 4)
    have hη' : 0 < η' := by positivity
    set δ : ℝ := (1 / 2 : ℝ) * η' ^ r
    have hδ : 0 < δ := by positivity
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hy ((δ / (2 * C₂)) ^ (1 / p.toReal)) (by positivity)
    choose N_of hN_of using fun k : ℕ ↦
      exists_tailSum_mul_lt hp0 (y k) hC₂ (by positivity : 0 < δ / 2)
    set N₀ : ℕ := (Finset.range (M + 1)).sup N_of
    refine ⟨N₀, fun m ↦ ?_⟩
    have hym_lt : tailSum p (y m) N₀ < δ := by
      by_cases hmM : m ≤ M
      · have hle_N : N_of m ≤ N₀ := Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hmM))
        have hanti := tailSum_antitone hp0 (y m) hle_N
        nlinarith [tailSum_nonneg p (y m) N₀, hN_of m (N_of m) le_rfl]
      · push Not at hmM
        have hle_N : N_of M ≤ N₀ := Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self M))
        have hYM_lt : C₂ * tailSum p (y M) N₀ < δ / 2 :=
          (mul_le_mul_of_nonneg_left (tailSum_antitone hp0 (y M) hle_N) hC₂.le).trans_lt
            (hN_of M (N_of M) le_rfl)
        have hdiff_lt : C₂ * ‖y m - y M‖ ^ p.toReal < δ / 2 := by
          have hd : ‖y m - y M‖ < (δ / (2 * C₂)) ^ (1 / p.toReal) := by
            simpa [dist_eq_norm] using hM m hmM.le M le_rfl
          have hrp := Real.rpow_lt_rpow (norm_nonneg _) hd hp0
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one] at hrp
          have hmul := mul_lt_mul_of_pos_left hrp hC₂
          have heq : C₂ * (δ / (2 * C₂)) = δ / 2 := by field_simp [hC₂.ne']
          linarith
        have hsum_step :
            tailSum p (y m) N₀ ≤ C₂ * (tailSum p (y m - y M) N₀ + tailSum p (y M) N₀) := by
          simpa [sub_add_cancel] using tailSum_add_le hp0 (y m - y M) (y M) N₀
        have hnorm_le := tailSum_le_norm_rpow hp0 (y m - y M) N₀
        nlinarith [hC₂.le]
    have hδ_le : δ ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ r := by
      have := pow_le_pow_left₀ hη'.le (min_le_right η (1 / 4)) r
      dsimp [δ]; linarith
    have hxm_half : tailSum p (x m) N₀ ≤ 1 / 2 :=
      tailSum_le_half_of_tailSum_nonlinearMap_lt hp hs hr hsr (x m) N₀ (hym_lt.trans_le hδ_le)
    have hlow := (tailSum_nonlinearMap_bounds hp hs hr hsr (x m) hxm_half).1
    have hrpow_lt : (tailSum p (x m) N₀) ^ r < η' ^ r := by dsimp [y, δ] at hym_lt hlow; linarith
    have hlt_η' : tailSum p (x m) N₀ < η' := by
      by_contra hge; push Not at hge; linarith [pow_le_pow_left₀ hη'.le hge r]
    exact hlt_η'.trans_le (min_le_left _ _)
  choose Y hY using fun j : ℕ ↦ cauchySeq_tendsto_of_complete (cauchySeq_lp_eval hy j)
  have htail_cauchy : ∀ n : ℕ, CauchySeq (fun m ↦ tailSum p (x m) n) := by
    intro n
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    obtain ⟨N₁, hN₁⟩ := hunif_tail (δ / 3) (by positivity)
    set K : ℕ := N₁ - n
    have hnK : N₁ ≤ n + K := by omega
    have hterm_M : ∀ k : ℕ, ∃ M : ℕ, ∀ m₁ ≥ M, ∀ m₂ ≥ M,
        |‖y m₁ (n + k)‖ ^ (p.toReal / s (n + k)) -
          ‖y m₂ (n + k)‖ ^ (p.toReal / s (n + k))| < (δ / 3) / ((K : ℝ) + 1) := by
      intro k
      have hs0 : 0 < s (n + k) := zero_lt_one.trans_le (hs.1 (n + k))
      have hcont : Continuous (fun z : ℂ ↦ ‖z‖ ^ (p.toReal / s (n + k))) :=
        (Real.continuous_rpow_const (by positivity)).comp continuous_norm
      obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp
        ((hcont.tendsto (Y (n + k)) |>.comp (hY (n + k))).cauchySeq)
        ((δ / 3) / ((K : ℝ) + 1)) (by positivity)
      exact ⟨M, fun m₁ hm₁ m₂ hm₂ ↦ by simpa [Real.dist_eq] using hM m₁ hm₁ m₂ hm₂⟩
    choose M_of hM_of using hterm_M
    refine ⟨(Finset.range K).sup M_of, fun m₁ hm₁ m₂ hm₂ ↦ ?_⟩
    have htele := abs_tailSum_sub_le_add hp hs (x m₁) (x m₂) n K
    have hsum_lt :
        (∑ k ∈ Finset.range K,
          |‖nonlinearMap p hp s hs (x m₁) (n + k)‖ ^ (p.toReal / s (n + k)) -
            ‖nonlinearMap p hp s hs (x m₂) (n + k)‖ ^ (p.toReal / s (n + k))|) < δ / 3 := by
      change (∑ k ∈ Finset.range K,
        |‖y m₁ (n + k)‖ ^ (p.toReal / s (n + k)) -
          ‖y m₂ (n + k)‖ ^ (p.toReal / s (n + k))|) < δ / 3
      exact sum_range_lt_of_forall_lt (by positivity) fun k hk ↦
        hM_of k m₁ ((Finset.le_sup hk).trans hm₁) m₂ ((Finset.le_sup hk).trans hm₂)
    have htail_1 : tailSum p (x m₁) (n + K) < δ / 3 :=
      (tailSum_antitone hp0 (x m₁) hnK).trans_lt (hN₁ m₁)
    have htail_2 : tailSum p (x m₂) (n + K) < δ / 3 :=
      (tailSum_antitone hp0 (x m₂) hnK).trans_lt (hN₁ m₂)
    have htail_diff : |tailSum p (x m₁) (n + K) - tailSum p (x m₂) (n + K)| < 2 * (δ / 3) := by
      have h1 := tailSum_nonneg p (x m₁) (n + K)
      have h2 := tailSum_nonneg p (x m₂) (n + K)
      rw [abs_lt]; refine ⟨?_, ?_⟩ <;> linarith
    rw [Real.dist_eq]; linarith
  have hx_coord_cauchy : ∀ n : ℕ, CauchySeq (fun m ↦ x m n) := by
    intro n
    obtain ⟨T₀, hT₀⟩ := cauchySeq_tendsto_of_complete (htail_cauchy n)
    obtain ⟨T₁, hT₁⟩ := cauchySeq_tendsto_of_complete (htail_cauchy (n + 1))
    have hT₁_nonneg : 0 ≤ T₁ := ge_of_tendsto' hT₁ fun m ↦ tailSum_nonneg p (x m) (n + 1)
    have hnorm_p : Tendsto (fun m ↦ ‖x m n‖ ^ p.toReal) atTop (nhds (T₀ - T₁)) := by
      have heq : (fun m ↦ ‖x m n‖ ^ p.toReal) =
          fun m ↦ tailSum p (x m) n - tailSum p (x m) (n + 1) := by
        ext m; linarith [tailSum_eq_norm_rpow_add_succ hp0 (x m) n]
      rw [heq]; exact hT₀.sub hT₁
    have hT_diff_nonneg : 0 ≤ T₀ - T₁ :=
      ge_of_tendsto' hnorm_p fun m ↦ Real.rpow_nonneg (norm_nonneg _) _
    set L : ℝ := (T₀ - T₁) ^ (1 / p.toReal)
    have hL_nonneg : 0 ≤ L := Real.rpow_nonneg hT_diff_nonneg _
    have hnorm_tendsto : Tendsto (fun m ↦ ‖x m n‖) atTop (nhds L) := by
      have heq : (fun m ↦ ‖x m n‖) = fun m ↦ (‖x m n‖ ^ p.toReal) ^ (1 / p.toReal) := by
        ext m; rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
      rw [heq]
      exact ((Real.continuous_rpow_const (by positivity : 0 ≤ 1 / p.toReal)).tendsto _).comp hnorm_p
    rcases eq_or_lt_of_le hL_nonneg with hL0 | hL_pos
    · rw [← hL0] at hnorm_tendsto
      exact (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tendsto).cauchySeq
    · have hT_diff_pos : 0 < T₀ - T₁ := by
        by_contra hle; push Not at hle
        have hzero : L = 0 := by
          dsimp [L]; rw [le_antisymm hle hT_diff_nonneg, Real.zero_rpow (one_div_ne_zero hp0.ne')]
        linarith
      have hs0 : 0 < s n := zero_lt_one.trans_le (hs.1 n)
      have hYn_ne : Y n ≠ 0 := by
        intro hY0
        have hym_p : Tendsto (fun m ↦ ‖y m n‖ ^ p.toReal) atTop
            (nhds (T₀ ^ (s n) - T₁ ^ (s n))) := by
          have heq : (fun m ↦ ‖y m n‖ ^ p.toReal) =
              fun m ↦ (tailSum p (x m) n) ^ (s n) - (tailSum p (x m) (n + 1)) ^ (s n) := by
            ext m
            exact norm_nonlinearCoord_rpow hp0 (fun k ↦ zero_lt_one.trans_le (hs.1 k)) (x m) n
          rw [heq]
          exact (((Real.continuous_rpow_const hs0.le).tendsto T₀).comp hT₀).sub
            (((Real.continuous_rpow_const hs0.le).tendsto T₁).comp hT₁)
        have hym_p' : Tendsto (fun m ↦ ‖y m n‖ ^ p.toReal) atTop (nhds 0) := by
          have hcont : Continuous (fun z : ℂ ↦ ‖z‖ ^ p.toReal) :=
            (Real.continuous_rpow_const hp0.le).comp continuous_norm
          simpa only [Function.comp_def, hY0, norm_zero, Real.zero_rpow hp0.ne'] using
            (hcont.tendsto (Y n)).comp (hY n)
        have heq_lim := tendsto_nhds_unique hym_p hym_p'
        linarith [Real.rpow_lt_rpow hT₁_nonneg (sub_pos.mp hT_diff_pos) hs0]
      have hx_eq : (fun m ↦ x m n) = fun m ↦ unitPhase (y m n) * (‖x m n‖ : ℂ) := by
        ext m; rw [unitPhase_nonlinearMap_eq hp hs (x m) n, unitPhase_mul_norm]
      rw [hx_eq]
      exact (((continuousAt_unitPhase_of_ne_zero hYn_ne).tendsto.comp (hY n)).mul
        ((Complex.continuous_ofReal.tendsto L).comp hnorm_tendsto)).cauchySeq
  exact cauchySeq_lp_of_uniform_tailSum hp0 hunif_tail hx_coord_cauchy

end CauchyPreimage

/-! ### 4. Key Lemma: Bijectivity, Homeomorphism Property, and Scaling Semiconjugacy -/

section KeyLemma

private noncomputable def finSuppTailRec (p : ℝ≥0∞) (s : ℕ → ℝ)
    (y : lp (fun _ : ℕ ↦ ℂ) p) (N : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    (‖y (N - 1 - k)‖ ^ p.toReal + (finSuppTailRec p s y N k) ^ (s (N - 1 - k))) ^
      (1 / s (N - 1 - k))

private lemma finSuppTailRec_nonneg (p : ℝ≥0∞) (s : ℕ → ℝ)
    (y : lp (fun _ : ℕ ↦ ℂ) p) (N k : ℕ) :
    0 ≤ finSuppTailRec p s y N k := by
  induction k with
  | zero => simp [finSuppTailRec]
  | succ k ih =>
    simp only [finSuppTailRec]
    exact Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg ih _)) _

private lemma nonlinearMap_surj_of_finSupp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {s : ℕ → ℝ} (hs : IsValidExponentSeq s)
    (y : lp (fun _ : ℕ ↦ ℂ) p) (N : ℕ) (hyN : ∀ n ≥ N, y n = 0) :
    ∃ x : lp (fun _ : ℕ ↦ ℂ) p, nonlinearMap p hp s hs x = y := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  let T : ℕ → ℝ := fun n ↦ if n < N then finSuppTailRec p s y N (N - n) else 0
  have hT_nonneg : ∀ n, 0 ≤ T n := fun n ↦ by
    dsimp [T]
    split_ifs
    · exact finSuppTailRec_nonneg p s y N _
    · exact le_rfl
  have hT_ge : ∀ n ≥ N, T n = 0 := fun n hn ↦ by simp [T, not_lt.mpr hn]
  have hT_rec : ∀ n, T n = (‖y n‖ ^ p.toReal + (T (n + 1)) ^ (s n)) ^ (1 / s n) := by
    intro n
    have hs0 : 0 < s n := zero_lt_one.trans_le (hs.1 n)
    by_cases hn : n < N
    · have hsub : N - n = (N - 1 - n) + 1 := by omega
      have hidx : N - 1 - (N - 1 - n) = n := by omega
      have hT_n : T n = finSuppTailRec p s y N (N - n) := by
        dsimp [T]; exact ite_eq_left_iff.mpr fun hnot ↦ absurd hn hnot
      have hT_next : T (n + 1) = finSuppTailRec p s y N (N - 1 - n) := by
        dsimp [T]; split_ifs with hn1
        · congr 1; omega
        · rw [show N - 1 - n = 0 by omega]; rfl
      rw [hT_n, hT_next, hsub, finSuppTailRec, hidx]
    · have hn_ge : N ≤ n := Nat.le_of_not_lt hn
      rw [hT_ge n hn_ge, hT_ge (n + 1) (by omega), hyN n hn_ge, norm_zero,
        Real.zero_rpow hp0.ne', Real.zero_rpow hs0.ne', add_zero,
        Real.zero_rpow (one_div_ne_zero hs0.ne')]
  have hT_rpow : ∀ n, (T n) ^ (s n) = ‖y n‖ ^ p.toReal + (T (n + 1)) ^ (s n) := by
    intro n
    have hs0 : 0 < s n := zero_lt_one.trans_le (hs.1 n)
    have hnonneg : 0 ≤ ‖y n‖ ^ p.toReal + (T (n + 1)) ^ (s n) :=
      add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (hT_nonneg _) _)
    rw [hT_rec n, ← Real.rpow_mul hnonneg, one_div_mul_cancel hs0.ne', Real.rpow_one]
  have hT_anti : ∀ n, T (n + 1) ≤ T n := by
    intro n
    have hs0 : 0 < s n := zero_lt_one.trans_le (hs.1 n)
    have hle : (T (n + 1)) ^ (s n) ≤ (T n) ^ (s n) := by
      linarith [hT_rpow n, Real.rpow_nonneg (norm_nonneg (y n)) p.toReal]
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg (hT_nonneg _) _) hle (one_div_nonneg.mpr hs0.le)
    rwa [← Real.rpow_mul (hT_nonneg _), ← Real.rpow_mul (hT_nonneg _),
      mul_one_div_cancel hs0.ne', Real.rpow_one, Real.rpow_one] at hr
  let f : ℕ → ℂ := fun n ↦ unitPhase (y n) * (((T n - T (n + 1)) ^ (1 / p.toReal) : ℝ) : ℂ)
  have hf_zero : ∀ n ≥ N, f n = 0 := fun n hn ↦ by simp [f, hyN n hn]
  have hf_mem : Memℓp f p := by
    refine memℓp_gen (summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ ?_)
    simp [hf_zero n (Nat.le_of_not_lt (Finset.mem_range.not.mp hn)), Real.zero_rpow hp0.ne']
  let x : lp (fun _ : ℕ ↦ ℂ) p := ⟨f, hf_mem⟩
  have hx_norm_rpow : ∀ n, ‖x n‖ ^ p.toReal = T n - T (n + 1) := by
    intro n
    have hs0 : 0 < s n := zero_lt_one.trans_le (hs.1 n)
    by_cases hyn : y n = 0
    · have hxn : x n = 0 := by simp [x, f, hyn]
      rw [hxn, norm_zero, Real.zero_rpow hp0.ne']
      have hrp_eq : (T n) ^ (s n) = (T (n + 1)) ^ (s n) := by
        rw [hT_rpow n, hyn, norm_zero, Real.zero_rpow hp0.ne', zero_add]
      have hT_eq : T n = T (n + 1) := by
        have := congrArg (fun t : ℝ ↦ t ^ (1 / s n)) hrp_eq
        rwa [← Real.rpow_mul (hT_nonneg _), ← Real.rpow_mul (hT_nonneg _),
          mul_one_div_cancel hs0.ne', Real.rpow_one, Real.rpow_one] at this
      linarith
    · have hdiff_nonneg : 0 ≤ T n - T (n + 1) := sub_nonneg.mpr (hT_anti n)
      change ‖f n‖ ^ p.toReal = T n - T (n + 1)
      rw [norm_mul, norm_unitPhase_of_ne_zero hyn, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hdiff_nonneg _), ← Real.rpow_mul hdiff_nonneg,
        one_div_mul_cancel hp0.ne', Real.rpow_one]
  have htail_ge : ∀ n ≥ N, tailSum p x n = 0 := by
    intro n hn
    have hzero : (fun k : ℕ ↦ ‖x (n + k)‖ ^ p.toReal) = fun _ ↦ (0 : ℝ) := by
      ext k
      have hxk : x (n + k) = 0 := hf_zero (n + k) (by omega)
      simp [hxk, Real.zero_rpow hp0.ne']
    simp [tailSum_def, hzero]
  have htail_eq : ∀ n, tailSum p x n = T n := by
    intro n
    by_cases hn : n < N
    · obtain ⟨d, hd⟩ : ∃ d, N - n = d := ⟨N - n, rfl⟩
      induction d generalizing n with
      | zero => omega
      | succ d ih =>
        rw [tailSum_eq_norm_rpow_add_succ hp0 x n, hx_norm_rpow n]
        by_cases hn1 : n + 1 < N
        · rw [ih (n + 1) hn1 (by omega)]; ring
        · rw [htail_ge (n + 1) (by omega), hT_ge (n + 1) (by omega)]; ring
    · exact (htail_ge n (Nat.le_of_not_lt hn)).trans (hT_ge n (Nat.le_of_not_lt hn)).symm
  refine ⟨x, ?_⟩
  ext n
  by_cases hyn : y n = 0
  · rw [nonlinearMap_apply, nonlinearCoord_of_coord_eq_zero p s x (by simp [x, f, hyn]), hyn]
  · have hy_pos : 0 < ‖y n‖ ^ p.toReal := Real.rpow_pos_of_pos (norm_pos_iff.mpr hyn) _
    have hT_lt : T (n + 1) < T n := by
      by_contra hle; push Not at hle
      have hrec := hT_rpow n; rw [le_antisymm hle (hT_anti n)] at hrec; linarith
    set r_x : ℝ := (T n - T (n + 1)) ^ (1 / p.toReal)
    have hrx_pos : 0 < r_x := Real.rpow_pos_of_pos (sub_pos.mpr hT_lt) _
    have hxn_eq : x n = (r_x : ℂ) * unitPhase (y n) := by
      change unitPhase (y n) * (r_x : ℂ) = (r_x : ℂ) * unitPhase (y n); ring
    have hup_x : unitPhase (x n) = unitPhase (y n) := by
      rw [hxn_eq, unitPhase_smul_pos hrx_pos, unitPhase_unitPhase_of_ne_zero hyn]
    have hamp_eq :
        ((tailSum p x n) ^ (s n) - (tailSum p x (n + 1)) ^ (s n)) ^ (1 / p.toReal) = ‖y n‖ := by
      rw [htail_eq n, htail_eq (n + 1), hT_rpow n, add_sub_cancel_right,
        ← Real.rpow_mul (norm_nonneg _), one_div, mul_inv_cancel₀ hp0.ne', Real.rpow_one]
    rw [nonlinearMap_apply, nonlinearCoord_def, hup_x, hamp_eq, unitPhase_mul_norm]

private noncomputable def truncLp {p : ℝ≥0∞} (hp0 : 0 < p.toReal)
    (y : lp (fun _ : ℕ ↦ ℂ) p) (m : ℕ) :
    lp (fun _ : ℕ ↦ ℂ) p :=
  ⟨fun n ↦ if n < m then y n else 0, by
    refine memℓp_gen (summable_of_ne_finset_zero (s := Finset.range m) fun n hn ↦ ?_)
    simp [not_lt.mpr (Nat.le_of_not_lt (Finset.mem_range.not.mp hn)), Real.zero_rpow hp0.ne']⟩

private lemma tendsto_truncLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (y : lp (fun _ : ℕ ↦ ℂ) p) :
    Tendsto (fun m ↦ truncLp (ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp) y m)
      atTop (nhds y) := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (tendsto_tailSum_zero hp0 y)
    (ε ^ p.toReal) (Real.rpow_pos_of_pos hε _)
  refine ⟨M, fun m hm ↦ ?_⟩
  have hdiff_p : ‖truncLp hp0 y m - y‖ ^ p.toReal = tailSum p y m := by
    rw [lp.norm_rpow_eq_tsum hp0, tailSum_def,
      ← ((lp.memℓp (truncLp hp0 y m - y)).summable hp0).sum_add_tsum_nat_add m]
    have hpre : ∑ n ∈ Finset.range m, ‖(truncLp hp0 y m - y) n‖ ^ p.toReal = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      simp only [lp.coeFn_sub, Pi.sub_apply]
      have hcoord : truncLp hp0 y m n = y n :=
        ite_eq_left_iff.mpr fun hnot ↦ absurd (Finset.mem_range.mp hn) hnot
      rw [hcoord, sub_self, norm_zero, Real.zero_rpow hp0.ne']
    rw [hpre, zero_add]
    refine tsum_congr fun k ↦ ?_
    simp only [lp.coeFn_sub, Pi.sub_apply]
    have hcoord : truncLp hp0 y m (k + m) = 0 :=
      ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (by omega)
    rw [hcoord, zero_sub, norm_neg, Nat.add_comm k m]
  have htail_lt : tailSum p y m < ε ^ p.toReal := by
    have := hM m hm
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (tailSum_nonneg p y m)] at this
  rw [dist_eq_norm]
  rw [← hdiff_p] at htail_lt
  have hr := Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) _) htail_lt
    (by positivity : 0 < 1 / p.toReal)
  rwa [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hε.le,
    mul_one_div_cancel hp0.ne', Real.rpow_one, Real.rpow_one] at hr

/-- Bijectivity of `nonlinearMap p hp s hs` on `lp (fun _ : ℕ ↦ ℂ) p`. -/
theorem nonlinearMap_bijective {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {s : ℕ → ℝ} (hs : IsValidExponentSeq s) :
    Bijective (nonlinearMap p hp s hs) := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  refine ⟨?_, ?_⟩
  · intro x₁ x₂ heq
    by_contra hne
    let z : ℕ → lp (fun _ : ℕ ↦ ℂ) p := fun m ↦ if Even m then x₁ else x₂
    have hy_const : (fun m ↦ nonlinearMap p hp s hs (z m)) =
        fun _ ↦ nonlinearMap p hp s hs x₁ := by
      ext m n; dsimp [z]; split_ifs
      · rfl
      · exact congrArg (fun u : lp (fun _ : ℕ ↦ ℂ) p ↦ u n) heq.symm
    have hz_cauchy := cauchySeq_of_cauchySeq_nonlinearMap hp hs
      (hy_const ▸ cauchySeq_const (nonlinearMap p hp s hs x₁))
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hz_cauchy (dist x₁ x₂) (dist_pos.mpr hne)
    have h1 := hM (2 * M) (by omega) (2 * M + 1) (by omega)
    have hz1 : z (2 * M) = x₁ := ite_eq_left_iff.mpr fun h ↦ absurd (even_two_mul M) h
    have hz2 : z (2 * M + 1) = x₂ := ite_eq_right_iff.mpr fun h ↦ absurd h (by simp)
    rw [hz1, hz2] at h1
    exact lt_irrefl _ h1
  · intro y
    choose x hx using fun m : ℕ ↦
      nonlinearMap_surj_of_finSupp hp hs (truncLp hp0 y m) m fun n hn ↦
        ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hn)
    have hy_tendsto : Tendsto (fun m ↦ nonlinearMap p hp s hs (x m)) atTop (nhds y) := by
      simp_rw [hx]; exact tendsto_truncLp hp y
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_cauchySeq_nonlinearMap hp hs hy_tendsto.cauchySeq)
    exact ⟨a, tendsto_nhds_unique (((continuous_nonlinearMap hp hs).tendsto a).comp ha) hy_tendsto⟩

/-- **Key Lemma**: For every bounded sequence `s : ℕ → ℝ` with `1 ≤ s n`, the map
`h^{\mathfrak{S}}_p` is a homeomorphism from `lp (fun _ : ℕ ↦ ℂ) p` onto itself. -/
noncomputable def nonlinearHomeomorph (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (s : ℕ → ℝ) (hs : IsValidExponentSeq s) :
    lp (fun _ : ℕ ↦ ℂ) p ≃ₜ lp (fun _ : ℕ ↦ ℂ) p where
  toEquiv := Equiv.ofBijective (nonlinearMap p hp s hs) (nonlinearMap_bijective hp hs)
  continuous_toFun := continuous_nonlinearMap hp hs
  continuous_invFun := by
    let e := Equiv.ofBijective (nonlinearMap p hp s hs) (nonlinearMap_bijective hp hs)
    rw [continuous_iff_seqContinuous]
    intro y b hyb
    have he_eq : (fun m ↦ nonlinearMap p hp s hs (e.symm (y m))) = y := by
      ext m n; exact congrArg (fun u : lp (fun _ : ℕ ↦ ℂ) p ↦ u n) (e.apply_symm_apply (y m))
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_cauchySeq_nonlinearMap hp hs (he_eq ▸ hyb.cauchySeq))
    have hlim : Tendsto y atTop (nhds (nonlinearMap p hp s hs a)) := by
      rw [← he_eq]; exact ((continuous_nonlinearMap hp hs).tendsto a).comp ha
    have hab : e a = b := tendsto_nhds_unique hlim hyb
    have ha_symm : a = e.symm b := e.injective (hab.trans (e.apply_symm_apply b).symm)
    change Tendsto (fun m ↦ e.symm (y m)) atTop (nhds (e.symm b))
    rwa [← ha_symm]

@[simp, grind =]
lemma nonlinearHomeomorph_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (s : ℕ → ℝ) (hs : IsValidExponentSeq s) (x : lp (fun _ : ℕ ↦ ℂ) p) :
    nonlinearHomeomorph p hp s hs x = nonlinearMap p hp s hs x := rfl

/-- Positive scalar rescaling semiconjugacy: for `0 < ρ`, `nonlinearHomeomorph p hp s hs`
intertwines `ρ • I` with the diagonal operator having entries `ρ ^ (s n)`. -/
theorem isTopologicallyConjugate_rpow_smul_diagonalOp_absSeq
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {s : ℕ → ℝ} (hs : IsValidExponentSeq s) {ρ : ℝ} (hρ : 0 < ρ)
    (hw : BddAbove (Set.range fun n ↦ ‖((ρ ^ (s n) : ℝ) : ℂ)‖)) :
    Function.Semiconj (nonlinearHomeomorph p hp s hs)
      ((ρ : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) p))
      (diagonalOp p (fun n ↦ ((ρ ^ (s n) : ℝ) : ℂ)) hw) := by
  intro x
  ext n
  simp only [nonlinearHomeomorph_apply, diagonalOp_apply]
  exact nonlinearMap_smul_pos hp hs hρ x n

end KeyLemma

end Papers.arxiv_2505_00577
