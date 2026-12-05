module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adi Glücksam, Leticia Pardo-Simón,
   "Simply Connected Wandering Domains of Small Order Entire Functions", arXiv:2511.23343v1,
   https://arxiv.org/abs/2511.23343. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_23343.LocalLemma
public import Papers.arxiv_2511_23343.Parameters

import PaperLib.Analysis.Complex.SubharmonicGluing.Puncture
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Papers.arxiv_2511_23343.ApproxMethod
import Papers.arxiv_2511_23343.PropGk
import Papers.arxiv_2511_23343.SmoothPowWeight
import TauCeti.Analysis.Complex.Wirtinger.Weyl
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Inductive Construction Map (`arXiv:2511.23343v1`, Section 4.3 Part 1 & Remark 5.1)

Formalizes Part 1 of the inductive step (`k ≥ 2`) in the proof of Theorem 4.3
and the Remark 5.1 three-puncture modification in Adi Glücksam and Leticia Pardo-Simón,
*"Simply Connected Wandering Domains of Small Order Entire Functions"* (`arXiv:2511.23343v1`),
proved under standard Lean axioms.

## Main declarations

* `exists_inductive_step_map_of_gk`: two-puncture (standard) and three-puncture (Remark 5.1
  exact-order) inductive map constructions from a Proposition 4.5 map `g_k`, delivering `(S_a)`,
  `B(τ_k, 2)` approximation, `(S_b)`, `(S_e)`, and the Remark 5.1 lower-growth approximation at
  `-τ_k`.
* `exists_inductive_step_map_tight`: combined Proposition 4.5 + inductive map construction with
  sharpened `(ii_k)(b)` bound `Real.log (τ k) ^ 3 / (4 * τ k)`.
* `exists_inductive_step_map`: combined Proposition 4.5 + inductive map construction with
  `Real.log (τ k) ^ 3 / (2 * τ k)`.
* `exists_inductive_step_map_log_sq`: quadratic-logarithm variant delivering `(ii_k)(b)` error
  `Real.log (τ k) ^ 2 / (4 * τ k)` under `8640 * 3 ^ k * log (log (τ (k + 1))) < log (τ k)`.

## Source correspondence

Formalizes the Section 4.3 Part 1 construction of `u_k`, `h_k`, `χ_k`, and `f_k` and its
Remark 5.1 three-puncture modification in `arXiv:2511.23343v1`.
-/

namespace Papers.arxiv_2511_23343

open Complex Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Laplacian Real Topology

public section

private noncomputable def indCutoffConst : ℝ := Classical.choose exists_smooth_cutoff_separated
private lemma indCutoffConst_pos : 0 < indCutoffConst :=
  (Classical.choose_spec exists_smooth_cutoff_separated).1

private noncomputable def indUhol (exactOrder : Bool) (τk : ℝ) : Set ℂ :=
  Metric.ball (0 : ℂ) ((10 / 36 : ℝ) * τk) ∪ Metric.ball (τk : ℂ) ((10 / 36 : ℝ) * τk) ∪
    if exactOrder then Metric.ball (-(τk : ℂ)) ((10 / 36 : ℝ) * τk) else ∅

private noncomputable def indSann (c : ℂ) (τk : ℝ) : Set ℂ :=
  Metric.ball c ((10 / 36 : ℝ) * τk) \ Metric.closedBall c (τk / 4)

private noncomputable def indCtr (τk : ℝ) : ℕ → ℂ
  | 0 => 0
  | 1 => (τk : ℂ)
  | _ => -(τk : ℂ)

private lemma dist_tau_pairs {τk : ℝ} (hτk : 0 < τk) :
    τk ≤ dist (0 : ℂ) (τk : ℂ) ∧ τk ≤ dist (0 : ℂ) (-(τk : ℂ)) ∧
      τk ≤ dist (τk : ℂ) (-(τk : ℂ)) := by
  refine ⟨by simp [Complex.norm_real, abs_of_pos hτk],
    by simp [Complex.norm_real, abs_of_pos hτk], ?_⟩
  rw [dist_eq_norm, show (τk : ℂ) - -(τk : ℂ) = ((2 * τk : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith

private lemma dist_indCtr_ge {τk : ℝ} (hτk : 0 < τk) {i j : ℕ}
    (hi : i < 3) (hj : j < 3) (hij : i ≠ j) :
    τk ≤ dist (indCtr τk i) (indCtr τk j) := by
  wlog hij_lt : i < j generalizing i j
  · rw [dist_comm]; exact this hj hi hij.symm (lt_of_le_of_ne (not_lt.mp hij_lt) hij.symm)
  obtain ⟨h01, h02, h12⟩ := dist_tau_pairs hτk
  rcases (show i = 0 ∧ j = 1 ∨ i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 2 by omega) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h01; exact h02; exact h12]

private lemma indSann_subset_indUhol (exactOrder : Bool) (τk : ℝ) :
    indSann 0 τk ∪ indSann (τk : ℂ) τk ∪
      (if exactOrder then indSann (-(τk : ℂ)) τk else ∅) ⊆ indUhol exactOrder τk := by
  rintro z ((hz | hz) | hz)
  · exact Or.inl (Or.inl hz.1)
  · exact Or.inl (Or.inr hz.1)
  · cases hex : exactOrder <;>
      [simp [hex] at hz; (simp only [hex, ↓reduceIte] at hz ⊢; exact Or.inr hz.1)]

private noncomputable def indModelMap (exactOrder : Bool) (α : ℝ) (τ : ℕ → ℝ) (k : ℕ)
    (f_prev g_k : ℂ → ℂ) (z : ℂ) : ℂ := by
  classical
  exact if z ∈ Metric.ball (0 : ℂ) ((10 / 36 : ℝ) * τ k) then f_prev z
    else if z ∈ Metric.ball (τ k : ℂ) ((10 / 36 : ℝ) * τ k) then
      (midRadius τ k : ℂ) * g_k ((z - (τ k : ℂ)) / (midRadius τ k : ℂ))
    else if exactOrder ∧ z ∈ Metric.ball (-(τ k : ℂ)) ((10 / 36 : ℝ) * τ k) then
      ((-Real.exp ((1 / 2 : ℝ) * (τ k / 2) ^ α) : ℝ) : ℂ)
    else 0

private lemma indModelMap_zero {exactOrder : Bool} {α : ℝ} {τ : ℕ → ℝ} {k : ℕ}
    {f_prev g_k : ℂ → ℂ} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) ((10 / 36 : ℝ) * τ k)) :
    indModelMap exactOrder α τ k f_prev g_k z = f_prev z := by
  dsimp [indModelMap]; split_ifs <;> simp_all

private lemma indModelMap_pos {exactOrder : Bool} {α : ℝ} {τ : ℕ → ℝ} {k : ℕ}
    {f_prev g_k : ℂ → ℂ} {z : ℂ} (hz0 : z ∉ Metric.ball (0 : ℂ) ((10 / 36 : ℝ) * τ k))
    (hz1 : z ∈ Metric.ball (τ k : ℂ) ((10 / 36 : ℝ) * τ k)) :
    indModelMap exactOrder α τ k f_prev g_k z =
      (midRadius τ k : ℂ) * g_k ((z - (τ k : ℂ)) / (midRadius τ k : ℂ)) := by
  dsimp [indModelMap]; split_ifs <;> simp_all

private lemma indModelMap_neg {α : ℝ} {τ : ℕ → ℝ} {k : ℕ} {f_prev g_k : ℂ → ℂ} {z : ℂ}
    (hz0 : z ∉ Metric.ball (0 : ℂ) ((10 / 36 : ℝ) * τ k))
    (hz1 : z ∉ Metric.ball (τ k : ℂ) ((10 / 36 : ℝ) * τ k))
    (hz2 : z ∈ Metric.ball (-(τ k : ℂ)) ((10 / 36 : ℝ) * τ k)) :
    indModelMap true α τ k f_prev g_k z =
      ((-Real.exp ((1 / 2 : ℝ) * (τ k / 2) ^ α) : ℝ) : ℂ) := by
  dsimp [indModelMap]; split_ifs <;> simp_all

private lemma indModelMap_out {exactOrder : Bool} {α : ℝ} {τ : ℕ → ℝ} {k : ℕ}
    {f_prev g_k : ℂ → ℂ} {z : ℂ} (hz0 : z ∉ Metric.ball (0 : ℂ) ((10 / 36 : ℝ) * τ k))
    (hz1 : z ∉ Metric.ball (τ k : ℂ) ((10 / 36 : ℝ) * τ k))
    (hz2 : exactOrder = true → z ∉ Metric.ball (-(τ k : ℂ)) ((10 / 36 : ℝ) * τ k)) :
    indModelMap exactOrder α τ k f_prev g_k z = 0 := by
  dsimp [indModelMap]; split_ifs <;> simp_all

private lemma exists_exp_half_rpow_ge_mul_pow_five {α M : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hM : 0 < M) : ∃ T > 0, ∀ x : ℝ, T < x → M * x ^ 5 ≤ Real.exp ((1 / 2 : ℝ) * x ^ α) := by
  let n : ℕ := Nat.ceil (5 / α) + 1; let A : ℝ := M * (Nat.factorial n : ℝ) / (1 / 4 : ℝ) ^ n
  refine ⟨max 1 ((4 * max 0 (Real.log A)) ^ (1 / α)),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x hx ↦ ?_⟩
  have hx1 : 1 < x := (le_max_left _ _).trans_lt hx
  have hx5 : x ^ 5 ≤ (x ^ α) ^ n := by
    rw [← Real.rpow_natCast x 5, ← Real.rpow_natCast (x ^ α) n, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hx1.le ((div_le_iff₀' hα.1).mp
      ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)))
  have hfact := (Finset.single_le_sum (f := fun i : ℕ ↦ ((1 / 4 : ℝ) * x ^ α) ^ i /
      (Nat.factorial i : ℝ)) (fun _ _ ↦ by positivity) (Finset.mem_range.mpr
    (Nat.lt_succ_self n))).trans (Real.sum_le_exp_of_nonneg (by positivity) (n + 1))
  have hpow_le : (x ^ α) ^ n ≤
      ((Nat.factorial n : ℝ) / (1 / 4 : ℝ) ^ n) * Real.exp ((1 / 4 : ℝ) * x ^ α) := by
    rw [mul_pow, mul_comm ((1 / 4 : ℝ) ^ n) _, div_le_iff₀ (by positivity)] at hfact
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith only [hfact]
  have hT_pow := Real.rpow_le_rpow (by positivity) ((le_max_right 1 _).trans_lt hx).le hα.1.le
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.1.ne', Real.rpow_one] at hT_pow
  have hA_le : A ≤ Real.exp ((1 / 4 : ℝ) * x ^ α) := (Real.exp_log (by dsimp [A]; positivity)).symm
    |>.trans_le (Real.exp_le_exp.mpr (by linarith [le_max_right 0 (Real.log A), hT_pow]))
  calc M * x ^ 5 ≤ M * (x ^ α) ^ n := mul_le_mul_of_nonneg_left hx5 hM.le
    _ ≤ M * ((Nat.factorial n : ℝ) / (1 / 4 : ℝ) ^ n * Real.exp ((1 / 4 : ℝ) * x ^ α)) :=
        mul_le_mul_of_nonneg_left hpow_le hM.le
    _ = A * Real.exp ((1 / 4 : ℝ) * x ^ α) := by dsimp [A]; ring
    _ ≤ Real.exp ((1 / 4 : ℝ) * x ^ α) * Real.exp ((1 / 4 : ℝ) * x ^ α) :=
        mul_le_mul_of_nonneg_right hA_le (Real.exp_pos _).le
    _ = Real.exp ((1 / 2 : ℝ) * x ^ α) := by rw [← Real.exp_add]; congr 1; ring

private lemma sb_implies_norm_le_exp {α τm Texp : ℝ} (_hα : α ∈ Set.Ioo (0 : ℝ) 1) (hτm : 0 < τm)
    (hexp_poly : ∀ x : ℝ, Texp < x → 9 * x ^ 5 ≤ Real.exp ((1 / 2 : ℝ) * x ^ α))
    (hTexp : Texp < τm) {F : ℂ → ℂ} {w : ℂ} (hw : 2 * τm ≤ ‖w‖)
    (hF : ‖F w‖ ^ 2 * Real.exp (-‖w‖ ^ α) < 15 * ‖w‖ ^ 4 * τm ^ 6) :
    ‖F w‖ ≤ Real.exp (‖w‖ ^ α) := by
  have hw_gt : Texp < ‖w‖ := hTexp.trans_le (by linarith)
  have hpow6 : τm ^ 6 ≤ (‖w‖ / 2) ^ 6 := pow_le_pow_left₀ hτm.le (by linarith) 6
  have hpoly : 15 * ‖w‖ ^ 4 * τm ^ 6 ≤ (9 * ‖w‖ ^ 5) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hpow6 (by positivity : 0 ≤ 15 * ‖w‖ ^ 4)
    have h2 : 15 * ‖w‖ ^ 4 * (‖w‖ / 2) ^ 6 ≤ (9 * ‖w‖ ^ 5) ^ 2 := by
      have h10 : 0 ≤ ‖w‖ ^ 10 := pow_nonneg (norm_nonneg w) 10
      linarith only [h10, show (9 * ‖w‖ ^ 5) ^ 2 - 15 * ‖w‖ ^ 4 * (‖w‖ / 2) ^ 6 =
        (5169 / 64 : ℝ) * ‖w‖ ^ 10 by ring]
    exact h1.trans h2
  have hexp_sq : (9 * ‖w‖ ^ 5) ^ 2 ≤ Real.exp (‖w‖ ^ α) :=
    (pow_le_pow_left₀ (by positivity) (hexp_poly ‖w‖ hw_gt) 2).trans_eq
      (by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring)
  have hprod : ‖F w‖ ^ 2 * Real.exp (-‖w‖ ^ α) ≤ Real.exp (‖w‖ ^ α) :=
    hF.le.trans (hpoly.trans hexp_sq)
  have hsq : ‖F w‖ ^ 2 ≤ Real.exp (‖w‖ ^ α) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hprod (Real.exp_pos (‖w‖ ^ α)).le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, ← sq] at hmul
    exact hmul
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le (by decide)).mp hsq

private lemma exp_neg_rpow_lt_inv_tau_succ {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {τ : ℕ → ℝ}
    (hτ : IsAdmissibleScaleSeq α τ) {k : ℕ} (hk : 1 ≤ k) :
    Real.exp (-τ k ^ α) < 1 / τ (k + 1) := by
  have hτk_gt1 := one_lt_tau hτ hk; have hτk1_gt1 := one_lt_tau hτ (by omega : 1 ≤ k + 1)
  have hlt := ((le_self_pow₀ hτk1_gt1.le (by decide : 11 ≠ 0)).trans
    (((isAdmissibleScaleSeq_iff α τ).1 hτ).2.2.1 k hk)).trans_lt (Real.exp_lt_exp.mpr
      (Real.rpow_lt_rpow_of_exponent_lt hτk_gt1 (by linarith only [hα.1] : α / 7 < α)))
  rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos _) (by linarith)]; exact hlt

private lemma exists_inductive_puncture_weight {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (exactOrder : Bool) {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ) {k : ℕ} (hk : 2 ≤ k)
    (hτ_sq : τ (k - 1) ^ 2 ≤ τ k) (hτ_exp : 16 * Real.exp (5 / (3 * α ^ 2 / 1024)) < τ (k - 1)) :
    ∃ u_k : ℂ → EReal, IsPlurisubharmonicOn u_k Set.univ ∧
      (∀ z : ℂ, z ∉ Metric.ball (0 : ℂ) (τ k / 4) → z ∉ Metric.ball (τ k : ℂ) (τ k / 4) →
        (exactOrder = true → z ∉ Metric.ball (-(τ k : ℂ)) (τ k / 4)) →
        u_k z = (smoothPowWeight α z : EReal)) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) (2 * τ (k - 1) + 2), u_k z ≤ ((-3 * τ k ^ α : ℝ) : EReal)) ∧
      (∀ z ∈ Metric.ball (τ k : ℂ) 4, u_k z ≤ ((-3 * τ k ^ α : ℝ) : EReal)) ∧
      (exactOrder = true →
        ∀ z ∈ Metric.ball (-(τ k : ℂ)) 4, u_k z ≤ ((-3 * τ k ^ α : ℝ) : EReal)) ∧
      (∀ z : ℂ, u_k z ≤ ((max (smoothPowWeight α z) (2 * τ k ^ α) : ℝ) : EReal)) ∧
      (∀ {δ : ℝ}, δ ∈ Set.Ioo (0 : ℝ) 1 → Real.exp (5 / (3 * α ^ 2 / 1024)) < 1 / δ →
        ∀ z ∈ Metric.ball (0 : ℂ) (δ * (τ k / 4)), u_k z ≤ ((-3 * τ k ^ α : ℝ) : EReal)) := by
  have hα0 : 0 < α := hα.1; let c_p : ℝ := 3 * α ^ 2 / 1024; have hc_p : 0 < c_p := by positivity
  have hk1 : 1 ≤ k - 1 := (by omega); have hτp_gt1 := one_lt_tau hτ hk1
  have hτ_16 : 16 < τ (k - 1) := by
    have : 1 ≤ Real.exp (5 / c_p) := Real.one_le_exp (by positivity); dsimp [c_p] at *; nlinarith
  have hτk_exp_p : 16 * Real.exp (5 / c_p) * τ (k - 1) < τ k :=
    (mul_lt_mul_of_pos_right hτ_exp (by linarith)).trans_le (by nlinarith only [hτ_sq])
  have hτk_exp : 16 * Real.exp (5 / c_p) < τ k := by
    nlinarith only [hτk_exp_p, hτp_gt1, Real.exp_pos (5 / c_p)]
  have hτk_gt16 : 16 < τ k := hτ_16.trans_le (tau_mono hτ hk1 (by omega : k - 1 ≤ k))
  have hτk_pos : 0 < τ k := by linarith
  let N : ℕ := if exactOrder then 3 else 2; let ctr : Fin N → ℂ := fun i ↦ indCtr (τ k) i.1
  let r_p : Fin N → ℝ := fun _ ↦ τ k / 4; let m_p : Fin N → ℝ := fun _ ↦ (α ^ 2 / 4) * τ k ^ (α - 2)
  have hN3 : N ≤ 3 := by dsimp [N]; cases exactOrder <;> decide
  have hctr_norm : ∀ i : Fin N, ‖ctr i‖ ≤ τ k := fun ⟨i, hi⟩ ↦ by
    have hi3 : i < 3 := hi.trans_le hN3; interval_cases i <;>
      simp [ctr, indCtr, Complex.norm_real, abs_of_pos hτk_pos, hτk_pos.le]
  have hdisj : Pairwise fun i j : Fin N ↦
      Disjoint (Metric.closedBall (ctr i) (r_p i)) (Metric.closedBall (ctr j) (r_p j)) := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij; apply Metric.closedBall_disjoint_closedBall
    have := dist_indCtr_ge hτk_pos (hi.trans_le hN3) (hj.trans_le hN3) (Fin.val_ne_of_ne hij)
    dsimp [r_p, ctr]; linarith
  have hcb_sq : ∀ (i : Fin N) {w : ℂ}, w ∈ Metric.closedBall (ctr i) (r_p i) →
      1 + ‖w‖ ^ 2 ≤ 4 * τ k ^ 2 := fun i w hw ↦ by
    have hwn : ‖w‖ ≤ 5 / 4 * τ k := (norm_le_norm_add_norm_sub' w (ctr i)).trans (by
      rw [← dist_eq_norm]; linarith [hctr_norm i, show dist w (ctr i) ≤ τ k / 4 from
        mem_closedBall.mp hw])
    nlinarith only [pow_le_pow_left₀ (norm_nonneg w) hwn 2, hτk_gt16]
  have hl_lap : ∀ (i : Fin N) (w : ℂ), w ∈ Metric.ball (ctr i) (r_p i) →
      m_p i ≤ Δ (smoothPowWeight α) w := fun i w hw ↦ by
    rw [laplacian_smoothPowWeight_eq]; have hpos : 0 < 1 + ‖w‖ ^ 2 := by positivity
    have h4 : (1 / 4 : ℝ) * τ k ^ (α - 2) ≤ (1 + ‖w‖ ^ 2) ^ (α / 2 - 1) := by
      have h1 := Real.rpow_le_rpow_of_nonpos hpos (hcb_sq i (ball_subset_closedBall hw))
        (by linarith [hα.2] : α / 2 - 1 ≤ 0)
      rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast (τ k) 2,
        ← Real.rpow_mul hτk_pos.le, show ((2 : ℕ) : ℝ) * (α / 2 - 1) = α - 2 by
          push_cast; ring] at h1
      have h41 : (1 / 4 : ℝ) ≤ (4 : ℝ) ^ (α / 2 - 1) := by
        simpa [show (4 : ℝ) ^ (-1 : ℝ) = 1 / 4 by norm_num] using Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1 : ℝ) ≤ 4) (by linarith [hα.1] : (-1 : ℝ) ≤ α / 2 - 1)
      exact (mul_le_mul_of_nonneg_right h41 (Real.rpow_nonneg hτk_pos.le _)).trans h1
    have hpow_sp : (1 + ‖w‖ ^ 2) ^ (α / 2 - 2) * (1 + ‖w‖ ^ 2) = (1 + ‖w‖ ^ 2) ^ (α / 2 - 1) := by
      rw [show α / 2 - 1 = (α / 2 - 2) + 1 by ring, Real.rpow_add_one hpos.ne']
    have hlin : m_p i ≤ α ^ 2 * (1 + ‖w‖ ^ 2) ^ (α / 2 - 1) := by dsimp [m_p]; nlinarith [h4]
    exact (hlin.trans_eq (by rw [← hpow_sp]; ring)).trans
      (mul_le_mul_of_nonneg_left (show α * (1 + ‖w‖ ^ 2) ≤ α * ‖w‖ ^ 2 + 2 by
        nlinarith [hα.1, hα.2]) (by positivity))
  obtain ⟨u_k, hu_psh, hu_out, hu_in⟩ := puncture_lemma_fin (ι := Fin N)
    (fun _ ↦ by dsimp [r_p]; linarith) (fun _ ↦ by dsimp [m_p]; positivity) hdisj
    (contDiff_smoothPowWeight α).continuous (isPlurisubharmonicOn_smoothPowWeight hα.1.le)
    (fun _ ↦ ((contDiff_smoothPowWeight α).of_le (by simp)).contDiffOn) hl_lap
  have h4s : (4 : ℝ) ^ (α / 2) ≤ 2 := (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (by linarith [hα.2] : α / 2 ≤ 1 / 2)).trans_eq (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two]; norm_num)
  have hsup : ∀ i : Fin N, sSup (smoothPowWeight α '' Metric.closedBall (ctr i) (r_p i)) ≤
      2 * τ k ^ α := fun i ↦ by
    refine csSup_le ⟨smoothPowWeight α (ctr i), mem_image_of_mem _
      (mem_closedBall_self (by dsimp [r_p]; linarith))⟩ ?_
    rintro _ ⟨w, hw, rfl⟩; rw [smoothPowWeight_apply]
    calc (1 + ‖w‖ ^ 2) ^ (α / 2) ≤ (4 * τ k ^ 2) ^ (α / 2) :=
          Real.rpow_le_rpow (by positivity) (hcb_sq i hw) (by linarith [hα.1])
      _ = (4 : ℝ) ^ (α / 2) * τ k ^ α := by
          rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast (τ k) 2,
            ← Real.rpow_mul hτk_pos.le]; congr 2; push_cast; ring
      _ ≤ 2 * τ k ^ α := mul_le_mul_of_nonneg_right h4s (Real.rpow_nonneg hτk_pos.le _)
  have hpunc_bd : ∀ (i : Fin N) {δ : ℝ}, δ ∈ Set.Ioo (0 : ℝ) 1 → Real.exp (5 / c_p) < 1 / δ →
      ∀ z ∈ Metric.ball (ctr i) (δ * (τ k / 4)), u_k z ≤ ((-3 * τ k ^ α : ℝ) : EReal) := by
    intro i δ hδ hδ_exp z hz
    have hcoeff : punctureConstC * r_p i ^ 2 * m_p i = c_p * τ k ^ α := by
      rw [punctureConstC_def]; dsimp [r_p, m_p, c_p]; rw [div_pow, ← Real.rpow_natCast (τ k) 2,
        show 3 / 16 * ((τ k : ℝ) ^ ((2 : ℕ) : ℝ) / 4 ^ 2) * (α ^ 2 / 4 * (τ k : ℝ) ^ (α - 2)) =
        3 * α ^ 2 / 1024 * ((τ k : ℝ) ^ ((2 : ℕ) : ℝ) * (τ k : ℝ) ^ (α - 2)) by ring,
        ← Real.rpow_add hτk_pos]; congr 2; push_cast; ring
    have hlog : 5 / c_p < Real.log (1 / δ) := by
      rwa [← Real.exp_lt_exp, Real.exp_log (one_div_pos.mpr hδ.1)]
    have hprod := mul_le_mul_of_nonneg_left hlog.le (show 0 ≤ c_p * τ k ^ α by positivity)
    rw [show c_p * τ k ^ α * (5 / c_p) = 5 * τ k ^ α by field_simp [hc_p.ne']] at hprod
    exact (hu_in i δ hδ z hz).trans (EReal.coe_le_coe_iff.mpr
      (by rw [hcoeff]; linarith [hsup i]))
  have h_b4 : ∀ (i : Fin N), 0 < i.1 → ∀ z ∈ Metric.ball (ctr i) 4,
      u_k z ≤ ((-3 * τ k ^ α : ℝ) : EReal) := fun i _ z hz ↦ hpunc_bd i (δ := 16 / τ k)
    ⟨by positivity, (div_lt_one hτk_pos).mpr hτk_gt16⟩
    (by rw [one_div_div, lt_div_iff₀ (by norm_num)]; linarith only [hτk_exp]) z
    (by rwa [show 16 / τ k * (τ k / 4) = 4 by field_simp [hτk_pos.ne']; norm_num])
  have hu_out' : ∀ z : ℂ, z ∉ Metric.ball (0 : ℂ) (τ k / 4) →
      z ∉ Metric.ball (τ k : ℂ) (τ k / 4) →
      (exactOrder = true → z ∉ Metric.ball (-(τ k : ℂ)) (τ k / 4)) →
      u_k z = (smoothPowWeight α z : EReal) := fun z hz0 hz1 hz2 ↦ by
    refine hu_out z fun ⟨i, hi⟩ ↦ ?_
    have hi3 : i < 3 := hi.trans_le hN3; interval_cases i <;>
      [simpa [ctr, indCtr] using hz0; simpa [ctr, indCtr] using hz1;
        (have hex : exactOrder = true := by by_contra h; simp [N, h] at hi
         simpa [ctr, indCtr] using hz2 hex)]
  refine ⟨u_k, hu_psh, hu_out', ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hδ : (16 * τ (k - 1) / τ k) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by positivity, (div_lt_one hτk_pos).mpr (by nlinarith only [hτ_16, hτ_sq, hτp_gt1])⟩
    have hr : 16 * τ (k - 1) / τ k * (τ k / 4) = 4 * τ (k - 1) := by field_simp [hτk_pos.ne']; ring
    refine hpunc_bd ⟨0, by dsimp [N]; cases exactOrder <;> decide⟩ hδ
      (by rw [one_div_div, lt_div_iff₀ (by positivity)]; linarith only [hτk_exp_p]) z ?_
    simp only [ctr, indCtr, hr, mem_ball_zero_iff] at hz ⊢; linarith only [hz, hτ_16]
  · simpa [ctr, indCtr] using h_b4 ⟨1, by dsimp [N]; cases exactOrder <;> decide⟩ Nat.zero_lt_one
  · intro hex; simpa [ctr, indCtr, hex] using h_b4 ⟨2, by simp [N, hex]⟩ (by norm_num)
  · intro z
    by_cases hnot : ∀ i : Fin N, z ∉ Metric.ball (ctr i) (r_p i)
    · rw [hu_out z hnot]; exact EReal.coe_le_coe_iff.mpr (le_max_left _ _)
    · push Not at hnot; obtain ⟨i, hi⟩ := hnot
      have hdist : ‖z - ctr i‖ < τ k / 4 := mem_ball_iff_norm.mp hi
      let δ : ℝ := (‖z - ctr i‖ / (τ k / 4) + 1) / 2
      have hq_nn : 0 ≤ ‖z - ctr i‖ / (τ k / 4) := div_nonneg (norm_nonneg _) (by positivity)
      have hq_lt : ‖z - ctr i‖ / (τ k / 4) < 1 := (div_lt_one (by positivity)).mpr hdist
      have hδ : δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [δ]; linarith, by dsimp [δ]; linarith⟩
      have hz_mem : z ∈ Metric.ball (ctr i) (δ * r_p i) := by
        rw [mem_ball_iff_norm]; dsimp [δ, r_p]
        have hlt : ‖z - ctr i‖ / (τ k / 4) < (‖z - ctr i‖ / (τ k / 4) + 1) / 2 := by linarith
        calc ‖z - ctr i‖ = (‖z - ctr i‖ / (τ k / 4)) * (τ k / 4) := by field_simp [hτk_pos.ne']
          _ < ((‖z - ctr i‖ / (τ k / 4) + 1) / 2) * (τ k / 4) :=
              mul_lt_mul_of_pos_right hlt (by positivity)
      have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ.1).mpr hδ.2.le)
      have hsub_nn : 0 ≤ punctureConstC * r_p i ^ 2 * m_p i * Real.log (1 / δ) :=
        mul_nonneg (mul_nonneg (mul_nonneg punctureConstC_pos.le (sq_nonneg _))
          (by dsimp [m_p]; positivity)) hlog_nn
      exact (hu_in i δ hδ z hz_mem).trans (EReal.coe_le_coe_iff.mpr
        ((sub_le_self _ hsub_nn).trans ((hsup i).trans (le_max_right _ _))))
  · intro δ hδ hδ_exp z hz
    exact hpunc_bd ⟨0, by dsimp [N]; cases exactOrder <;> decide⟩ hδ hδ_exp z
      (by simpa [ctr, indCtr] using hz)

private lemma exists_inductive_cutoff (exactOrder : Bool) {τk : ℝ} (hτk : 0 < τk) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ 1 χ ∧ (∀ z : ℂ, χ z ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) (τk / 4), χ z = 1) ∧
      (∀ z ∈ Metric.closedBall (τk : ℂ) (τk / 4), χ z = 1) ∧
      (exactOrder = true → ∀ z ∈ Metric.closedBall (-(τk : ℂ)) (τk / 4), χ z = 1) ∧
      (∀ z : ℂ, z ∉ indUhol exactOrder τk → χ z = 0) ∧
      tsupport (fderiv ℝ χ) ⊆ indSann 0 τk ∪ indSann (τk : ℂ) τk ∪
        (if exactOrder then indSann (-(τk : ℂ)) τk else ∅) ∧
      (∀ z : ℂ, ‖fderiv ℝ χ z‖ ≤ 36 * indCutoffConst / τk) := by
  let ε : ℝ := τk / 36
  let Ωseq : ℕ → Set ℂ := fun n ↦
    if n < (if exactOrder then 3 else 2) then Metric.closedBall (indCtr τk n) (τk / 4) else ∅
  have hsep : ∀ i j : ℕ, i ≠ j → ∀ z ∈ Ωseq i, ∀ w ∈ Ωseq j, 4 * ε ≤ dist z w := by
    intro i j hij z hz w hw
    have hΩ : ∀ n x, x ∈ Ωseq n → n < 3 ∧ x ∈ Metric.closedBall (indCtr τk n) (τk / 4) := by
      intro n x hx; by_cases hn : n < (if exactOrder then 3 else 2)
      · dsimp only [Ωseq] at hx; rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h] at hx
        exact ⟨hn.trans_le (by cases exactOrder <;> decide), hx⟩
      · dsimp only [Ωseq] at hx
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn] at hx; exact False.elim hx
    have hi := hΩ i z hz; have hj := hΩ j w hw
    have ht := (dist_triangle (indCtr τk i) z (indCtr τk j)).trans
      (add_le_add le_rfl (dist_triangle z w (indCtr τk j)))
    rw [dist_comm (indCtr τk i) z] at ht
    have hc := dist_indCtr_ge hτk hi.1 hj.1 hij
    dsimp [ε]; linarith [ht, mem_closedBall.mp hi.2, mem_closedBall.mp hj.2]
  obtain ⟨χ, hχ_inf, hχ_mem, hχ1, hχ0, hχ_supp, hχ_grad⟩ :=
    (Classical.choose_spec exists_smooth_cutoff_separated).2 Ωseq ε (by dsimp [ε]; linarith) hsep
  have hthick : ∀ c : ℂ, Metric.thickening ε (Metric.closedBall c (τk / 4)) ⊆
      Metric.ball c ((10 / 36 : ℝ) * τk) := fun c z hz ↦ by
    obtain ⟨w, hw, hdw⟩ := Metric.mem_thickening_iff.mp hz; rw [mem_ball]
    linarith [dist_triangle z w c, mem_closedBall.mp hw, show dist z w < τk / 36 from hdw]
  have hsub_u : (⋃ n : ℕ, Metric.thickening ε (Ωseq n)) ⊆ indUhol exactOrder τk := by
    rintro z ⟨_, ⟨n, rfl⟩, hn⟩; rcases n with _ | _ | _ | n
    · exact Or.inl (Or.inl (hthick 0 (by cases exactOrder <;> simpa [Ωseq, indCtr] using hn)))
    · exact Or.inl (Or.inr (hthick _ (by cases exactOrder <;> simpa [Ωseq, indCtr] using hn)))
    · cases hex : exactOrder <;> [simp [Ωseq, hex] at hn;
        exact Or.inr (by simpa [hex] using hthick _ (by simpa [Ωseq, indCtr, hex] using hn))]
    · have hge : ¬ n + 1 + 1 + 1 < if exactOrder then 3 else 2 := by
        cases exactOrder <;> simp
      simp [Ωseq, hge] at hn
  have hsub_diff : (⋃ n : ℕ, Metric.thickening ε (Ωseq n) \ Ωseq n) ⊆ indSann 0 τk ∪
      indSann (τk : ℂ) τk ∪ (if exactOrder then indSann (-(τk : ℂ)) τk else ∅) := by
    rintro z ⟨_, ⟨n, rfl⟩, hn1, hn2⟩; rcases n with _ | _ | _ | n
    · exact Or.inl (Or.inl ⟨hthick 0 (by cases exactOrder <;> simpa [Ωseq, indCtr] using hn1),
        by cases exactOrder <;> simpa [Ωseq, indCtr] using hn2⟩)
    · exact Or.inl (Or.inr ⟨hthick _ (by cases exactOrder <;> simpa [Ωseq, indCtr] using hn1),
        by cases exactOrder <;> simpa [Ωseq, indCtr] using hn2⟩)
    · cases hex : exactOrder <;> [simp [Ωseq, hex] at hn1; exact Or.inr (by simpa [hex] using
        ⟨hthick _ (by simpa [Ωseq, indCtr, hex] using hn1),
         by simpa [Ωseq, indCtr, hex] using hn2⟩)]
    · have hge : ¬ n + 1 + 1 + 1 < if exactOrder then 3 else 2 := by
        cases exactOrder <;> simp
      simp [Ωseq, hge] at hn1
  refine ⟨χ, hχ_inf.of_le (by simp), hχ_mem,
    fun z hz ↦ hχ1 0 z (by cases exactOrder <;> simpa [Ωseq, indCtr] using hz),
    fun z hz ↦ hχ1 1 z (by cases exactOrder <;> simpa [Ωseq, indCtr] using hz),
    fun hex z hz ↦ hχ1 2 z (by simpa [Ωseq, indCtr, hex] using hz),
    fun z hz ↦ hχ0 z fun hm ↦ hz (hsub_u hm), hχ_supp.trans hsub_diff,
    fun z ↦ (hχ_grad z).trans_eq (by dsimp [ε, indCutoffConst]; ring)⟩

private lemma isOpen_indUhol (exactOrder : Bool) (τk : ℝ) : IsOpen (indUhol exactOrder τk) := by
  dsimp [indUhol]; cases exactOrder <;> simp [isOpen_ball, IsOpen.union]

private lemma two_mul_log_tau_succ_pow7_le {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {τ : ℕ → ℝ}
    (hτ : IsAdmissibleScaleSeq α τ) {k : ℕ} (hk : 1 ≤ k) :
    2 * Real.log (τ (k + 1)) ^ 7 ≤ ((2 / 3 : ℝ) * τ k) ^ α := by
  have hτk_pos : 0 < τ k := lt_trans zero_lt_one (one_lt_tau hτ hk)
  have h7 := pow_le_pow_left₀ (Real.log_nonneg (one_lt_tau hτ (by omega : 1 ≤ k + 1)).le)
    ((le_div_iff₀ (by norm_num : (0 : ℝ) < 11)).mpr (by
      linarith [log_c1_le_rpow hτ hk] : Real.log (τ (k + 1)) * 11 ≤ τ k ^ (α / 7))) 7
  rw [div_pow, ← Real.rpow_natCast (τ k ^ (α / 7)) 7, ← Real.rpow_mul hτk_pos.le,
    show (α / 7) * ((7 : ℕ) : ℝ) = α by push_cast; ring] at h7
  have h23 : (2 : ℝ) / 11 ^ 7 ≤ (2 / 3 : ℝ) ^ α := (by norm_num :
    (2 : ℝ) / 11 ^ 7 ≤ 2 / 3).trans ((Real.rpow_one (2 / 3 : ℝ)).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hα.2.le))
  rw [Real.mul_rpow (by norm_num) hτk_pos.le]
  nlinarith only [h7, h23, Real.rpow_pos_of_pos hτk_pos α]

private lemma inductive_dbar_l2_bound {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (exactOrder : Bool)
    {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ) {k : ℕ} (hk : 2 ≤ k)
    (hτ_pow7 : τ (k - 1) ^ 7 ≤ τ k) (hC_le : 155520 * indCutoffConst ^ 2 ≤ τ (k - 1))
    (h16_le : 16 * τ (k - 1) ≤ τ k) {f_prev g_k : ℂ → ℂ} (hf_diff : Differentiable ℂ f_prev)
    (hf_sb : ∀ z : ℂ, 2 * τ (k - 1) ≤ ‖z‖ →
      ‖f_prev z‖ ^ 2 * Real.exp (-‖z‖ ^ α) < 15 * ‖z‖ ^ 4 * τ (k - 1) ^ 6)
    (hg_diff : Differentiable ℂ g_k)
    (hg_growth : Complex.maxModulus g_k (τ k / 3) <
      Real.exp (Real.log (τ (k + 1)) ^ 7) / midRadius τ k)
    {u_k : ℂ → EReal}
    (hu_out : ∀ z : ℂ, z ∉ Metric.ball (0 : ℂ) (τ k / 4) → z ∉ Metric.ball (τ k : ℂ) (τ k / 4) →
      (exactOrder = true → z ∉ Metric.ball (-(τ k : ℂ)) (τ k / 4)) →
      u_k z = (smoothPowWeight α z : EReal))
    {χ : ℂ → ℝ} (hχ_c1 : ContDiff ℝ 1 χ)
    (hχ_supp : tsupport (fderiv ℝ χ) ⊆ indSann 0 (τ k) ∪ indSann (τ k : ℂ) (τ k) ∪
      (if exactOrder then indSann (-(τ k : ℂ)) (τ k) else ∅))
    (hχ_grad : ∀ z : ℂ, ‖fderiv ℝ χ z‖ ≤ 36 * indCutoffConst / τ k) :
    let h_k := indModelMap exactOrder α τ k f_prev g_k
    let dbarH : ℂ → ℂ := fun z ↦ TauCeti.conjWirtingerDeriv (fun w ↦ (χ w : ℂ)) z 1 * h_k z
    DifferentiableOn ℂ h_k (indUhol exactOrder (τ k)) ∧
    (∀ᵐ z ∂volume, u_k z = ⊥ → dbarH z = 0) ∧
    Integrable (fun z ↦ ‖dbarH z‖ ^ 2 * Real.exp (-(u_k z).toReal)) volume ∧
    2⁻¹ * ∫ z, ‖dbarH z‖ ^ 2 * Real.exp (-(u_k z).toReal) ≤ (τ k ^ 3) ^ 2 := by
  classical
  intro h_k dbarH; have hk1 : 1 ≤ k := (by omega)
  have hτk_gt1 := one_lt_tau hτ hk1; have hτk_pos : 0 < τ k := (by linarith)
  have hτp_gt1 := one_lt_tau hτ (by omega : 1 ≤ k - 1)
  have hrk_gt1 := one_lt_midRadius hτ k; have hrk_pos : 0 < midRadius τ k := by linarith
  let B0 := Metric.ball (0 : ℂ) ((10 / 36 : ℝ) * τ k)
  let B1 := Metric.ball (τ k : ℂ) ((10 / 36 : ℝ) * τ k)
  let B2 := Metric.ball (-(τ k : ℂ)) ((10 / 36 : ℝ) * τ k)
  let S_supp := indSann 0 (τ k) ∪ indSann (τ k : ℂ) (τ k) ∪
    if exactOrder then indSann (-(τ k : ℂ)) (τ k) else ∅
  obtain ⟨h01, h02, h12⟩ := dist_tau_pairs hτk_pos
  have hdisj01 : Disjoint B0 B1 := Metric.ball_disjoint_ball (by linarith)
  have hdisj02 : Disjoint B0 B2 := Metric.ball_disjoint_ball (by linarith)
  have hdisj12 : Disjoint B1 B2 := Metric.ball_disjoint_ball (by linarith)
  have hh_hol : DifferentiableOn ℂ h_k (indUhol exactOrder (τ k)) := by
    have hd0 : DifferentiableOn ℂ h_k B0 := hf_diff.differentiableOn.congr fun z hz ↦
      indModelMap_zero hz
    have hd1 : DifferentiableOn ℂ h_k B1 := (((hg_diff.comp ((differentiable_id.sub_const
      _).div_const _)).const_mul _).differentiableOn).congr fun z hz ↦
      indModelMap_pos (hdisj01.notMem_of_mem_right hz) hz
    have hd2 : DifferentiableOn ℂ h_k (if exactOrder then B2 else ∅) := by
      cases exactOrder
      · simp [differentiableOn_empty]
      · simp only [↓reduceIte]; exact (differentiableOn_const _).congr fun z hz ↦
          indModelMap_neg (hdisj02.notMem_of_mem_right hz) (hdisj12.notMem_of_mem_right hz) hz
    exact (hd0.union_of_isOpen hd1 isOpen_ball isOpen_ball).union_of_isOpen hd2
      (isOpen_ball.union isOpen_ball) (by cases exactOrder <;> simp [isOpen_ball])
  have hdbar_zero_out : ∀ z : ℂ, z ∉ S_supp → dbarH z = 0 := fun z hz ↦ by
    have hf0 := (notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hz (hχ_supp hm)).self_of_nhds
    have h0 := norm_conjWirtingerDeriv_ofReal_le_norm_fderiv χ z
    rw [hf0, Pi.zero_apply, norm_zero] at h0; simp [dbarH, norm_le_zero_iff.mp h0]
  have hS_out : ∀ z ∈ S_supp, u_k z = (smoothPowWeight α z : EReal) := fun z hz ↦ by
    have hdisj : ∀ (c₁ c₂ : ℂ), τ k ≤ dist c₁ c₂ → z ∈ indSann c₁ (τ k) →
        z ∉ Metric.ball c₂ (τ k / 4) := fun c₁ c₂ hc hzc hzb ↦ by
      have ht := dist_triangle c₁ z c₂; rw [dist_comm c₁ z] at ht
      linarith [ht, mem_ball.mp hzc.1, mem_ball.mp hzb]
    have hnot : ∀ {c : ℂ}, z ∈ indSann c (τ k) → z ∉ Metric.ball c (τ k / 4) :=
      fun hzc hzb ↦ hzc.2 (ball_subset_closedBall hzb)
    rcases hz with (hz | hz) | hz
    · exact hu_out z (hnot hz) (hdisj _ _ h01 hz) fun _ ↦ hdisj _ _ h02 hz
    · exact hu_out z (hdisj (τ k : ℂ) 0 (dist_comm (0 : ℂ) (τ k : ℂ) ▸ h01) hz) (hnot hz)
        fun _ ↦ hdisj _ _ h12 hz
    · cases hex : exactOrder
      · simp [hex] at hz
      · simp only [hex, ↓reduceIte] at hz
        exact hu_out z (hdisj (-(τ k : ℂ)) 0 (dist_comm (0 : ℂ) (-(τ k : ℂ)) ▸ h02) hz)
          (hdisj (-(τ k : ℂ)) (τ k : ℂ) (dist_comm (τ k : ℂ) (-(τ k : ℂ)) ▸ h12) hz) fun _ ↦ hnot hz
  have hg_bot : ∀ᵐ z ∂volume, u_k z = ⊥ → dbarH z = 0 := Filter.Eventually.of_forall fun z hb ↦
    if hz : z ∈ S_supp then False.elim (EReal.coe_ne_bot _ (hS_out z hz ▸ hb))
    else hdbar_zero_out z hz
  have hS_meas : MeasurableSet S_supp := by
    dsimp [S_supp]
    refine ((measurableSet_ball.diff measurableSet_closedBall).union
      (measurableSet_ball.diff measurableSet_closedBall)).union ?_
    cases exactOrder
    · simp
    · exact measurableSet_ball.diff measurableSet_closedBall
  have hfun_meas : AEStronglyMeasurable
      (fun z : ℂ ↦ ‖dbarH z‖ ^ 2 * Real.exp (-(u_k z).toReal)) volume := by
    have heq : (fun z ↦ ‖dbarH z‖ ^ 2 * Real.exp (-(u_k z).toReal)) =
        S_supp.indicator fun z ↦ ‖dbarH z‖ ^ 2 * Real.exp (-smoothPowWeight α z) := by
      ext z; by_cases hz : z ∈ S_supp
      · rw [indicator_of_mem hz, hS_out z hz, EReal.toReal_coe]
      · rw [indicator_of_notMem hz, hdbar_zero_out z hz]; simp
    have hdbar_cont : Continuous fun z : ℂ ↦ TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ (χ w : ℂ))
        z 1 := continuous_iff_continuousAt.mpr fun z ↦ ((Complex.ofRealCLM.contDiff.comp
      hχ_c1).contDiffAt.conjWirtingerDeriv_apply (m := 0) (by norm_num) 1).continuousAt
    have hdbarH_meas : AEStronglyMeasurable dbarH volume := by
      have hind : dbarH = (indUhol exactOrder (τ k)).indicator dbarH := by
        ext z; by_cases hz : z ∈ indUhol exactOrder (τ k)
        · simp [indicator_of_mem hz]
        · rw [indicator_of_notMem hz, hdbar_zero_out z fun hm ↦
            hz (indSann_subset_indUhol exactOrder (τ k) hm)]
      rw [hind]; exact (aestronglyMeasurable_indicator_iff (isOpen_indUhol exactOrder
        (τ k)).measurableSet).mpr ((hdbar_cont.continuousOn.mul
        hh_hol.continuousOn).aestronglyMeasurable (isOpen_indUhol exactOrder (τ k)).measurableSet)
    rw [heq]; exact ((hdbarH_meas.norm.pow 2).mul (Real.continuous_exp.comp
      (contDiff_smoothPowWeight α).continuous.neg).aestronglyMeasurable).indicator hS_meas
  let M_int : ℝ := (36 * indCutoffConst / τ k) ^ 2 * (15 * τ k ^ 4 * τ (k - 1) ^ 6)
  have hpointwise : ∀ z : ℂ, ‖dbarH z‖ ^ 2 * Real.exp (-(u_k z).toReal) ≤
      (Metric.ball (0 : ℂ) (2 * τ k)).indicator (fun _ ↦ M_int) z := fun z ↦ by
    by_cases hz : z ∈ S_supp
    · have hz_ball2 : z ∈ Metric.ball (0 : ℂ) (2 * τ k) := by
        rw [mem_ball_zero_iff]; rcases hz with (hz | hz) | hz
        · exact (mem_ball_zero_iff.mp hz.1).trans (by linarith)
        · have := norm_le_norm_add_norm_sub' z (τ k : ℂ); rw [Complex.norm_real,
            Real.norm_of_nonneg hτk_pos.le] at this; linarith [mem_ball_iff_norm.mp hz.1]
        · cases hex : exactOrder
          · simp [hex] at hz
          · simp only [hex, ↓reduceIte] at hz
            have := norm_le_norm_add_norm_sub' z (-(τ k : ℂ))
            rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hτk_pos.le] at this
            linarith [mem_ball_iff_norm.mp hz.1]
      rw [indicator_of_mem hz_ball2]
      have h_exp_le := Real.exp_le_exp.mpr (neg_le_neg (norm_rpow_le_smoothPowWeight hα.1.le z))
      have hh_term : ‖h_k z‖ ^ 2 * Real.exp (-‖z‖ ^ α) ≤ 15 * τ k ^ 4 * τ (k - 1) ^ 6 := by
        have h1_le : 1 ≤ 15 * τ k ^ 4 * τ (k - 1) ^ 6 := by
          nlinarith [one_le_pow₀ hτk_gt1.le (n := 4), one_le_pow₀ hτp_gt1.le (n := 6)]
        rcases hz with (hz | hz) | hz
        · have hz_lo : τ k / 4 ≤ ‖z‖ := not_lt.mp fun hm ↦ hz.2 (mem_closedBall_zero_iff.mpr hm.le)
          have hsb := hf_sb z (by linarith only [hz_lo, h16_le, hτp_gt1])
          rw [show h_k z = f_prev z from indModelMap_zero hz.1]
          have hzp4 := pow_le_pow_left₀ (norm_nonneg z)
            (by linarith [mem_ball_zero_iff.mp hz.1] : ‖z‖ ≤ τ k) 4
          exact hsb.le.trans (by nlinarith only [hzp4, pow_nonneg (zero_le_one.trans hτp_gt1.le) 6])
        · have harg : ‖(z - (τ k : ℂ)) / (midRadius τ k : ℂ)‖ ≤ τ k / 3 := by
            rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hrk_pos.le]
            exact (div_le_self (norm_nonneg _) hrk_gt1.le).trans
              ((mem_ball_iff_norm.mp hz.1).le.trans (by linarith))
          have hgn := (Complex.norm_le_maxModulus_of_mem_closedBall hg_diff
            (mem_closedBall_zero_iff.mpr harg)).trans_lt hg_growth
          have hhk_lt : ‖h_k z‖ < Real.exp (Real.log (τ (k + 1)) ^ 7) := by
            dsimp [h_k]
            rw [indModelMap_pos (hdisj01.notMem_of_mem_right hz.1) hz.1, norm_mul,
              Complex.norm_real, Real.norm_of_nonneg hrk_pos.le]
            exact (mul_lt_mul_of_pos_left hgn hrk_pos).trans_eq (mul_div_cancel₀ _ hrk_pos.ne')
          have hsq_le : ‖h_k z‖ ^ 2 ≤ Real.exp (2 * Real.log (τ (k + 1)) ^ 7) := (pow_le_pow_left₀
            (norm_nonneg _) hhk_lt.le 2).trans_eq (by rw [← Real.exp_nat_mul]; push_cast; ring)
          have hzn_ge : (2 / 3 : ℝ) * τ k ≤ ‖z‖ := by
            have := norm_sub_norm_le (τ k : ℂ) z; rw [norm_sub_rev, Complex.norm_real,
              Real.norm_of_nonneg hτk_pos.le] at this; linarith [mem_ball_iff_norm.mp hz.1]
          have h7_le := two_mul_log_tau_succ_pow7_le hα hτ hk1
          have hpow := Real.rpow_le_rpow (by positivity) hzn_ge hα.1.le
          refine ((mul_le_mul_of_nonneg_right hsq_le (Real.exp_pos _).le).trans ?_).trans h1_le
          rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by linarith)
        · cases hex : exactOrder
          · simp [hex] at hz
          · simp only [hex, ↓reduceIte] at hz
            have h_eq : h_k z = ((-Real.exp ((1 / 2 : ℝ) * (τ k / 2) ^ α) : ℝ) : ℂ) := by
              dsimp [h_k]; rw [hex]; exact indModelMap_neg (hdisj02.notMem_of_mem_right hz.1)
                (hdisj12.notMem_of_mem_right hz.1) hz.1
            have hzn_ge : τ k / 2 ≤ ‖z‖ := by
              have := norm_sub_norm_le (-(τ k : ℂ)) z
              rw [norm_sub_rev, norm_neg, Complex.norm_real,
                Real.norm_of_nonneg hτk_pos.le] at this; linarith [mem_ball_iff_norm.mp hz.1]
            have hsq_eq : ‖h_k z‖ ^ 2 = Real.exp ((τ k / 2) ^ α) := by
              rw [h_eq, Complex.norm_real, norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le,
                ← Real.exp_nat_mul]; congr 1; push_cast; ring
            rw [hsq_eq, ← Real.exp_add]; exact (Real.exp_le_one_iff.mpr
              (by linarith [Real.rpow_le_rpow (by positivity) hzn_ge hα.1.le])).trans h1_le
      have hχ_bd := pow_le_pow_left₀ (norm_nonneg _)
        ((norm_conjWirtingerDeriv_ofReal_le_norm_fderiv χ z).trans (hχ_grad z)) 2
      rw [show ‖dbarH z‖ ^ 2 * Real.exp (-(u_k z).toReal) =
          ‖TauCeti.conjWirtingerDeriv (fun w ↦ (χ w : ℂ)) z 1‖ ^ 2 *
            (‖h_k z‖ ^ 2 * Real.exp (-smoothPowWeight α z)) by
        dsimp [dbarH]; rw [hS_out z hz, EReal.toReal_coe, norm_mul, mul_pow]; ring]
      exact (mul_le_mul hχ_bd (mul_le_mul_of_nonneg_left h_exp_le (sq_nonneg _)) (by positivity)
        (by positivity)).trans (mul_le_mul_of_nonneg_left hh_term (sq_nonneg _))
    · rw [hdbar_zero_out z hz, norm_zero, zero_pow two_ne_zero, zero_mul]
      exact indicator_nonneg (fun _ _ ↦ by have := indCutoffConst_pos; positivity) z
  have hind_int : Integrable ((Metric.ball (0 : ℂ) (2 * τ k)).indicator fun _ ↦ M_int) volume :=
    (integrableOn_const (by rw [Complex.volume_ball]; finiteness)).integrable_indicator
      measurableSet_ball
  have hg_int : Integrable (fun z ↦ ‖dbarH z‖ ^ 2 * Real.exp (-(u_k z).toReal)) volume :=
    hind_int.mono' hfun_meas (Filter.Eventually.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpointwise z)
  refine ⟨hh_hol, hg_bot, hg_int, ?_⟩
  have hint_le : ∫ z, ‖dbarH z‖ ^ 2 * Real.exp (-(u_k z).toReal) ≤
      volume.real (Metric.ball (0 : ℂ) (2 * τ k)) * M_int :=
    (integral_mono hg_int hind_int hpointwise).trans_eq
      (by rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul])
  have hvol : volume.real (Metric.ball (0 : ℂ) (2 * τ k)) ≤ 16 * τ k ^ 2 := by
    rw [Measure.real_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.coe_toReal, NNReal.coe_real_pi, ENNReal.toReal_ofReal (by positivity)]
    nlinarith [Real.pi_lt_four, sq_nonneg (τ k)]
  calc 2⁻¹ * ∫ z, ‖dbarH z‖ ^ 2 * Real.exp (-(u_k z).toReal)
      ≤ 2⁻¹ * (16 * τ k ^ 2 * M_int) := mul_le_mul_of_nonneg_left (hint_le.trans
        (mul_le_mul_of_nonneg_right hvol (by have := indCutoffConst_pos; positivity))) (by norm_num)
    _ = (155520 * indCutoffConst ^ 2) * τ (k - 1) ^ 6 * τ k ^ 4 := by
        dsimp [M_int]; field_simp [hτk_pos.ne']; ring
    _ ≤ τ (k - 1) ^ 7 * τ k ^ 4 := by
        nlinarith only [mul_le_mul_of_nonneg_right hC_le
          (pow_nonneg (zero_le_one.trans hτp_gt1.le) 6), pow_nonneg hτk_pos.le 4]
    _ ≤ τ k ^ 5 := by nlinarith [mul_le_mul_of_nonneg_right hτ_pow7 (by positivity : 0 ≤ τ k ^ 4)]
    _ ≤ (τ k ^ 3) ^ 2 := by
        rw [show (τ k ^ 3) ^ 2 = τ k ^ 6 by ring]; exact pow_le_pow_right₀ hτk_gt1.le (by decide)

private lemma inductive_step_sb_bound {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (exactOrder : Bool)
    {τ : ℕ → ℝ} {k : ℕ} (hτk_gt30 : 30 < τ k) {f_prev g_k f_k : ℂ → ℂ} {u_k : ℂ → EReal}
    (hu_out : ∀ z : ℂ, z ∉ Metric.ball (0 : ℂ) (τ k / 4) → z ∉ Metric.ball (τ k : ℂ) (τ k / 4) →
      (exactOrder = true → z ∉ Metric.ball (-(τ k : ℂ)) (τ k / 4)) →
      u_k z = (smoothPowWeight α z : EReal))
    (hA2 : ∀ z : ℂ, ∀ M_h M_u : ℝ, 0 ≤ M_u →
      (∀ w ∈ Metric.ball z 1, ‖indModelMap exactOrder α τ k f_prev g_k w‖ ≤ M_h) →
      (∀ w ∈ Metric.ball z 1, u_k w ≠ ⊥ → Real.exp (2⁻¹ * (u_k w).toReal) ≤ M_u) →
      ‖f_k z‖ ≤ M_h + (2 + 2 * ‖z‖ ^ 2) / Real.sqrt Real.pi * τ k ^ 3 * M_u)
    {z : ℂ} (hz : 2 * τ k ≤ ‖z‖) :
    ‖f_k z‖ ^ 2 * Real.exp (-‖z‖ ^ α) < 15 * ‖z‖ ^ 4 * τ k ^ 6 := by
  have hτk_pos : 0 < τ k := by linarith
  have hw_out : ∀ w ∈ Metric.ball z 1,
      indModelMap exactOrder α τ k f_prev g_k w = 0 ∧ u_k w = (smoothPowWeight α w : EReal) := by
    intro w hw
    have hwn : 2 * τ k - 1 < ‖w‖ := by
      have := norm_sub_norm_le z w; rw [norm_sub_rev] at this; linarith [mem_ball_iff_norm.mp hw]
    have hnw0 : w ∉ Metric.ball (0 : ℂ) ((10 / 36 : ℝ) * τ k) :=
      fun hm ↦ by linarith [mem_ball_zero_iff.mp hm]
    have hnwp : w ∉ Metric.ball (τ k : ℂ) ((10 / 36 : ℝ) * τ k) := fun hm ↦ by
      have := norm_le_norm_add_norm_sub' w (τ k : ℂ); rw [Complex.norm_real,
        Real.norm_of_nonneg hτk_pos.le] at this; linarith [mem_ball_iff_norm.mp hm]
    have hnwm : w ∉ Metric.ball (-(τ k : ℂ)) ((10 / 36 : ℝ) * τ k) := fun hm ↦ by
      have := norm_le_norm_add_norm_sub' w (-(τ k : ℂ)); rw [norm_neg, Complex.norm_real,
        Real.norm_of_nonneg hτk_pos.le] at this; linarith [mem_ball_iff_norm.mp hm]
    exact ⟨indModelMap_out hnw0 hnwp fun _ ↦ hnwm, hu_out w (fun hm ↦ hnw0 (ball_subset_ball
      (by linarith) hm)) (fun hm ↦ hnwp (ball_subset_ball (by linarith) hm))
      (fun _ hm ↦ hnwm (ball_subset_ball (by linarith) hm))⟩
  have hMu_bd : ∀ w ∈ Metric.ball z 1, u_k w ≠ ⊥ →
      Real.exp ((2⁻¹ : ℝ) * (u_k w).toReal) ≤ Real.exp ((2⁻¹ : ℝ) * (‖z‖ ^ α + 2)) := by
    intro w hw _; rw [(hw_out w hw).2, EReal.toReal_coe, Real.exp_le_exp]
    have hwn : ‖w‖ ≤ ‖z‖ + 1 := by
      linarith [norm_le_norm_add_norm_sub' w z, mem_ball_iff_norm.mp hw]
    have hsq : 1 + ‖w‖ ^ 2 ≤ (‖z‖ + 2) ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg w) hwn 2; nlinarith [norm_nonneg z]
    have hpow : smoothPowWeight α w ≤ (‖z‖ + 2) ^ α := by
      rw [smoothPowWeight_apply]; refine (Real.rpow_le_rpow (by positivity) hsq
        (by linarith [hα.1])).trans_eq (by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
          congr 1; push_cast; ring)
    have hadd := Real.rpow_add_le_add_rpow (norm_nonneg z) zero_le_two hα.1.le hα.2.le
    exact mul_le_mul_of_nonneg_left (by linarith [(Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 2) hα.2.le).trans_eq (Real.rpow_one _)]) (by norm_num)
  have ha2 := hA2 z 0 (Real.exp ((2⁻¹ : ℝ) * (‖z‖ ^ α + 2))) (Real.exp_pos _).le
    (fun w hw ↦ by rw [(hw_out w hw).1, norm_zero]) hMu_bd; rw [zero_add] at ha2
  have hsq := pow_le_pow_left₀ (norm_nonneg (f_k z)) ha2 2
  rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt Real.pi_nonneg, ← Real.exp_nat_mul] at hsq
  have hmul_le : ‖f_k z‖ ^ 2 * Real.exp (-‖z‖ ^ α) ≤
      (2 + 2 * ‖z‖ ^ 2) ^ 2 / Real.pi * Real.exp 2 * τ k ^ 6 := by
    refine (mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add, show ((2 : ℕ) : ℝ) *
      ((2⁻¹ : ℝ) * (‖z‖ ^ α + 2)) + -‖z‖ ^ α = 2 by push_cast; ring]; ring
  have hzn_pos : 0 < ‖z‖ := (by linarith); have hzn4 : 0 < ‖z‖ ^ 4 := pow_pos hzn_pos 4
  have hnum_le : (2 + 2 * ‖z‖ ^ 2) ^ 2 ≤ (401 / 100 : ℝ) * ‖z‖ ^ 4 :=
    (pow_le_pow_left₀ (by positivity) (by nlinarith only [show 60 ≤ ‖z‖ by linarith] :
      2 + 2 * ‖z‖ ^ 2 ≤ (2002 / 1000 : ℝ) * ‖z‖ ^ 2) 2).trans (by nlinarith [hzn4])
  have he2_lt : Real.exp 2 < 74 / 10 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hdiv_lt : (2 + 2 * ‖z‖ ^ 2) ^ 2 / Real.pi * Real.exp 2 < 15 * ‖z‖ ^ 4 := by
    have h1 : (2 + 2 * ‖z‖ ^ 2) ^ 2 / Real.pi < (401 / 300 : ℝ) * ‖z‖ ^ 4 :=
      (div_le_div_of_nonneg_right hnum_le Real.pi_pos.le).trans_lt ((div_lt_div_of_pos_left
        (by positivity) (by norm_num) Real.pi_gt_three).trans_eq (by ring))
    nlinarith [hzn4, Real.exp_pos 2]
  exact hmul_le.trans_lt (mul_lt_mul_of_pos_right hdiv_lt (pow_pos hτk_pos 6))

private lemma inductive_step_global_exp_bound {α Texp Tbig : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (exactOrder : Bool) {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ) {k : ℕ} (hk : 2 ≤ k)
    (hτp_gt1 : 1 < τ (k - 1)) (hτk_gt30 : 30 < τ k)
    (hK0_lt : 2 * (4 * Real.exp (6 / (3 * α ^ 2 / 1024))) < τ k)
    (hexp_poly : ∀ x : ℝ, Texp < x → 9 * x ^ 5 ≤ Real.exp ((1 / 2 : ℝ) * x ^ α))
    (hbig_poly : ∀ x : ℝ, Tbig < x →
      4 * (2 * (4 * Real.exp (6 / (3 * α ^ 2 / 1024)))) ^ 3 * x ^ 5 ≤
        Real.exp ((1 / 2 : ℝ) * x ^ α))
    (hTexp_prev : Texp < τ (k - 1)) (hTbig_prev : Tbig < τ (k - 1))
    {f_prev g_k f_k : ℂ → ℂ} {u_k : ℂ → EReal}
    (hf_sb : ∀ z : ℂ, 2 * τ (k - 1) ≤ ‖z‖ →
      ‖f_prev z‖ ^ 2 * Real.exp (-‖z‖ ^ α) < 15 * ‖z‖ ^ 4 * τ (k - 1) ^ 6)
    (hg_diff : Differentiable ℂ g_k)
    (hg_growth : Complex.maxModulus g_k (τ k / 3) <
      Real.exp (Real.log (τ (k + 1)) ^ 7) / midRadius τ k)
    (hu_max : ∀ z : ℂ, u_k z ≤ ((max (smoothPowWeight α z) (2 * τ k ^ α) : ℝ) : EReal))
    (hu_punc0 : ∀ {δ : ℝ}, δ ∈ Set.Ioo (0 : ℝ) 1 → Real.exp (5 / (3 * α ^ 2 / 1024)) < 1 / δ →
      ∀ z ∈ Metric.ball (0 : ℂ) (δ * (τ k / 4)), u_k z ≤ ((-3 * τ k ^ α : ℝ) : EReal))
    (hA2 : ∀ z : ℂ, ∀ M_h M_u : ℝ, 0 ≤ M_u →
      (∀ w ∈ Metric.ball z 1, ‖indModelMap exactOrder α τ k f_prev g_k w‖ ≤ M_h) →
      (∀ w ∈ Metric.ball z 1, u_k w ≠ ⊥ → Real.exp (2⁻¹ * (u_k w).toReal) ≤ M_u) →
      ‖f_k z‖ ≤ M_h + (2 + 2 * ‖z‖ ^ 2) / Real.sqrt Real.pi * τ k ^ 3 * M_u)
    (h_sa : ∀ z ∈ Metric.closedBall 0 (2 * τ (k - 1) + 1), ‖f_k z - f_prev z‖ < 1 / τ (k + 1))
    (h_sb : ∀ z : ℂ, 2 * τ k ≤ ‖z‖ →
      ‖f_k z‖ ^ 2 * Real.exp (-‖z‖ ^ α) < 15 * ‖z‖ ^ 4 * τ k ^ 6)
    {z : ℂ} (hz : 2 * τ (k - 1) ≤ ‖z‖) :
    ‖f_k z‖ ≤ Real.exp (((2 * (4 * Real.exp (6 / (3 * α ^ 2 / 1024)))) ^ α + 3) * ‖z‖ ^ α) := by
  have hα0 : 0 < α := hα.1
  let c_p : ℝ := 3 * α ^ 2 / 1024
  let K₀ : ℝ := 4 * Real.exp (6 / c_p)
  let C_g : ℝ := (2 * K₀) ^ α + 3
  have hk1 : 1 ≤ k := by omega
  have hτp_pos : 0 < τ (k - 1) := by linarith
  have hτk_pos : 0 < τ k := by linarith
  have hτk_gt_Texp : Texp < τ k := hTexp_prev.trans_le (tau_mono hτ (by omega) (by omega))
  have h1_lt_z : 1 < ‖z‖ := by linarith only [hz, hτp_gt1]
  have h1_le_zpow : 1 ≤ ‖z‖ ^ α := Real.one_le_rpow h1_lt_z.le hα.1.le
  have hzpow_nn : 0 ≤ ‖z‖ ^ α := Real.rpow_nonneg (norm_nonneg z) α
  have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hK0_gt4 : 4 < K₀ := by
    have hexp1 : 1 < Real.exp (6 / c_p) := Real.one_lt_exp_iff.mpr (by dsimp [c_p]; positivity)
    dsimp [K₀]; linarith
  have h2K0_ge1 : 1 ≤ (2 * K₀) ^ α := Real.one_le_rpow (by linarith) hα.1.le
  by_cases hz_hi : 2 * τ k ≤ ‖z‖
  · have hle := sb_implies_norm_le_exp hα hτk_pos hexp_poly hτk_gt_Texp hz_hi (h_sb z hz_hi)
    dsimp [K₀, c_p] at h2K0_ge1
    exact hle.trans (Real.exp_le_exp.mpr (by nlinarith only [h2K0_ge1, hzpow_nn]))
  by_cases hz_sa : ‖z‖ ≤ 2 * τ (k - 1) + 1
  · have hfa := h_sa z (mem_closedBall_zero_iff.mpr hz_sa)
    have hτk1_gt1 := one_lt_tau hτ (by omega : 1 ≤ k + 1)
    have hinv1 : 1 / τ (k + 1) ≤ 1 := (div_le_one (by linarith)).mpr hτk1_gt1.le
    have hprev := sb_implies_norm_le_exp hα hτp_pos hexp_poly hTexp_prev hz (hf_sb z hz)
    have htri := norm_le_norm_add_norm_sub' (f_k z) (f_prev z)
    have h1_le_exp : 1 ≤ Real.exp (‖z‖ ^ α) := Real.one_le_exp hzpow_nn
    dsimp [K₀, c_p] at h2K0_ge1
    calc ‖f_k z‖ ≤ Real.exp (‖z‖ ^ α) + 1 := by linarith
      _ ≤ 2 * Real.exp (‖z‖ ^ α) := by linarith
      _ ≤ Real.exp 1 * Real.exp (‖z‖ ^ α) :=
          mul_le_mul_of_nonneg_right h2_le_exp1 (Real.exp_pos _).le
      _ = Real.exp (1 + ‖z‖ ^ α) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (((2 * (4 * Real.exp (6 / (3 * α ^ 2 / 1024)))) ^ α + 3) * ‖z‖ ^ α) :=
          Real.exp_le_exp.mpr (by nlinarith only [h1_le_zpow, h2K0_ge1, hzpow_nn])
  have hw_bd : ∀ w ∈ Metric.ball z 1, 2 * τ (k - 1) < ‖w‖ ∧ ‖w‖ ≤ 2 * ‖z‖ := fun w hw ↦ by
    have hdist : ‖w - z‖ < 1 := mem_ball_iff_norm.mp hw
    have hdist' : ‖z - w‖ < 1 := by rw [norm_sub_rev]; exact hdist
    have hlo := norm_sub_norm_le z w; have hhi := norm_le_norm_add_norm_sub' w z
    exact ⟨by linarith only [not_le.mp hz_sa, hlo, hdist'], by linarith only [h1_lt_z, hhi, hdist]⟩
  have hw_pow : ∀ w ∈ Metric.ball z 1, ‖w‖ ^ α ≤ 2 * ‖z‖ ^ α := fun w hw ↦ by
    have h2a : (2 : ℝ) ^ α ≤ 2 := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      hα.2.le).trans_eq (Real.rpow_one 2)
    calc ‖w‖ ^ α ≤ (2 * ‖z‖) ^ α :=
          Real.rpow_le_rpow (norm_nonneg w) (hw_bd w hw).2 hα.1.le
      _ = (2 : ℝ) ^ α * ‖z‖ ^ α := Real.mul_rpow (by norm_num) (norm_nonneg z)
      _ ≤ 2 * ‖z‖ ^ α := mul_le_mul_of_nonneg_right h2a hzpow_nn
  have hsqrt_pi : (1 : ℝ) ≤ Real.sqrt Real.pi :=
    Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
  by_cases hz_mid : ‖z‖ ≤ τ k / (2 * K₀)
  · let δ : ℝ := Real.exp (-(6 / c_p))
    have hc_p_pos : 0 < c_p := by dsimp [c_p]; positivity
    have hδ : δ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos (by norm_num) hc_p_pos))⟩
    have hδ_exp : Real.exp (5 / c_p) < 1 / δ := by
      dsimp [δ]; rw [Real.exp_neg, one_div, inv_inv, Real.exp_lt_exp]
      exact div_lt_div_of_pos_right (by norm_num) hc_p_pos
    have hδ_rad : δ * (τ k / 4) = τ k / K₀ := by
      dsimp [δ, K₀]; rw [Real.exp_neg]; field_simp [(Real.exp_pos (6 / c_p)).ne']
    have h1_lt_div : 1 < τ k / (2 * K₀) := (lt_div_iff₀ (by linarith)).mpr (by simpa using hK0_lt)
    have hw_small : ∀ w ∈ Metric.ball z 1, ‖w‖ < τ k / K₀ := fun w hw ↦ by
      have hhi := (norm_le_norm_add_norm_sub' w z).trans_lt
        (add_lt_add_of_le_of_lt hz_mid (mem_ball_iff_norm.mp hw))
      linarith only [hhi, h1_lt_div, show τ k / (2 * K₀) + τ k / (2 * K₀) = τ k / K₀ by ring]
    have hK0_div : τ k / K₀ < (10 / 36 : ℝ) * τ k := by
      have h1 : τ k / K₀ < τ k / 4 := div_lt_div_of_pos_left hτk_pos (by norm_num) hK0_gt4
      linarith only [h1, hτk_pos]
    have ha2 := hA2 z (Real.exp (2 * ‖z‖ ^ α)) (Real.exp (-(3 / 2 : ℝ) * τ k ^ α))
      (Real.exp_pos _).le
      (fun w hw ↦ by
        have hw0 : w ∈ Metric.ball (0 : ℂ) ((10 / 36 : ℝ) * τ k) :=
          mem_ball_zero_iff.mpr ((hw_small w hw).trans hK0_div)
        rw [indModelMap_zero hw0]
        have hw_lo := (hw_bd w hw).1
        exact (sb_implies_norm_le_exp hα hτp_pos hexp_poly hTexp_prev hw_lo.le
          (hf_sb w hw_lo.le)).trans (Real.exp_le_exp.mpr (hw_pow w hw)))
      (fun w hw hbot ↦ by
        have hwu := hu_punc0 hδ hδ_exp w (mem_ball_zero_iff.mpr (by
          rw [hδ_rad]; exact hw_small w hw))
        rw [Real.exp_le_exp]
        exact (mul_le_mul_of_nonneg_left ((EReal.toReal_le_toReal hwu hbot
          (EReal.coe_ne_top _)).trans_eq (EReal.toReal_coe _)) (by norm_num)).trans_eq (by ring))
    have hz_le_τk : ‖z‖ ≤ τ k := hz_mid.trans ((div_le_iff₀ (by linarith)).mpr
      (by nlinarith only [hK0_gt4, hτk_pos]))
    have h2z9 : (2 + 2 * ‖z‖ ^ 2) / Real.sqrt Real.pi * τ k ^ 3 ≤ 9 * τ k ^ 5 := by
      have h1 : 2 + 2 * ‖z‖ ^ 2 ≤ 9 * τ k ^ 2 := by
        nlinarith only [pow_le_pow_left₀ (norm_nonneg z) hz_le_τk 2, hτk_gt30]
      calc (2 + 2 * ‖z‖ ^ 2) / Real.sqrt Real.pi * τ k ^ 3
          ≤ (2 + 2 * ‖z‖ ^ 2) * τ k ^ 3 :=
            mul_le_mul_of_nonneg_right (div_le_self (by positivity) hsqrt_pi) (by positivity)
        _ ≤ (9 * τ k ^ 2) * τ k ^ 3 := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 9 * τ k ^ 5 := by ring
    have htail : (2 + 2 * ‖z‖ ^ 2) / Real.sqrt Real.pi * τ k ^ 3 *
        Real.exp (-(3 / 2 : ℝ) * τ k ^ α) ≤ 1 := by
      have hexp9 := hexp_poly (τ k) hτk_gt_Texp
      have hmul := mul_le_mul_of_nonneg_right (h2z9.trans hexp9)
        (Real.exp_pos (-(3 / 2 : ℝ) * τ k ^ α)).le
      rw [← Real.exp_add] at hmul
      exact hmul.trans (Real.exp_le_one_iff.mpr (by nlinarith [Real.rpow_pos_of_pos hτk_pos α]))
    dsimp [K₀, c_p] at h2K0_ge1
    calc ‖f_k z‖ ≤ Real.exp (2 * ‖z‖ ^ α) + 1 := by linarith only [ha2, htail]
      _ ≤ 2 * Real.exp (2 * ‖z‖ ^ α) := by linarith [Real.one_le_exp (by positivity : 0 ≤ 2 *
          ‖z‖ ^ α)]
      _ ≤ Real.exp 1 * Real.exp (2 * ‖z‖ ^ α) :=
          mul_le_mul_of_nonneg_right h2_le_exp1 (Real.exp_pos _).le
      _ = Real.exp (1 + 2 * ‖z‖ ^ α) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (((2 * (4 * Real.exp (6 / (3 * α ^ 2 / 1024)))) ^ α + 3) * ‖z‖ ^ α) :=
          Real.exp_le_exp.mpr (by nlinarith only [h1_le_zpow, h2K0_ge1, hzpow_nn])
  · have hτk_le_z : τ k ≤ 2 * K₀ * ‖z‖ := by
      have hlt : τ k < 2 * K₀ * ‖z‖ := (div_lt_iff₀' (by linarith)).mp (not_le.mp hz_mid)
      exact hlt.le
    have hrk_gt1 := one_lt_midRadius hτ k; have hrk_pos : 0 < midRadius τ k := by linarith
    let M_h : ℝ := Real.exp (2 * ‖z‖ ^ α)
    let M_u : ℝ := Real.exp (((2 * K₀) ^ α + 3 / 2) * ‖z‖ ^ α)
    have hMh_bd : ∀ w ∈ Metric.ball z 1, ‖indModelMap exactOrder α τ k f_prev g_k w‖ ≤ M_h := by
      intro w hw
      by_cases hw0 : w ∈ Metric.ball (0 : ℂ) ((10 / 36 : ℝ) * τ k)
      · rw [indModelMap_zero hw0]
        have hw_lo := (hw_bd w hw).1
        exact (sb_implies_norm_le_exp hα hτp_pos hexp_poly hTexp_prev hw_lo.le
          (hf_sb w hw_lo.le)).trans (Real.exp_le_exp.mpr (hw_pow w hw))
      by_cases hw1 : w ∈ Metric.ball (τ k : ℂ) ((10 / 36 : ℝ) * τ k)
      · rw [indModelMap_pos hw0 hw1, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hrk_pos.le]
        have harg : ‖(w - (τ k : ℂ)) / (midRadius τ k : ℂ)‖ ≤ τ k / 3 := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hrk_pos.le]
          exact (div_le_self (norm_nonneg _) hrk_gt1.le).trans
            ((mem_ball_iff_norm.mp hw1).le.trans (by linarith))
        have hgn := (Complex.norm_le_maxModulus_of_mem_closedBall hg_diff
          (mem_closedBall_zero_iff.mpr harg)).trans_lt hg_growth
        have hlt := (mul_lt_mul_of_pos_left hgn hrk_pos).trans_eq (mul_div_cancel₀ _ hrk_pos.ne')
        have hzn_ge : (2 / 3 : ℝ) * τ k ≤ ‖w‖ := by
          have := norm_sub_norm_le (τ k : ℂ) w; rw [norm_sub_rev, Complex.norm_real,
            Real.norm_of_nonneg hτk_pos.le] at this; linarith [mem_ball_iff_norm.mp hw1]
        have h7_le := (two_mul_log_tau_succ_pow7_le hα hτ hk1).trans
          (Real.rpow_le_rpow (by positivity) hzn_ge hα.1.le)
        refine hlt.le.trans (Real.exp_le_exp.mpr ?_)
        have hlog_nn : 0 ≤ Real.log (τ (k + 1)) ^ 7 :=
          pow_nonneg (Real.log_nonneg (one_lt_tau hτ (by omega : 1 ≤ k + 1)).le) 7
        linarith only [h7_le, hlog_nn, hw_pow w hw]
      by_cases hw2 : exactOrder = true ∧ w ∈ Metric.ball (-(τ k : ℂ)) ((10 / 36 : ℝ) * τ k)
      · obtain ⟨hex, hw2m⟩ := hw2; subst hex
        rw [indModelMap_neg hw0 hw1 hw2m, Complex.norm_real, norm_neg,
          Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
        have hzn_ge : τ k / 2 ≤ ‖w‖ := by
          have := norm_sub_norm_le (-(τ k : ℂ)) w; rw [norm_sub_rev, norm_neg, Complex.norm_real,
            Real.norm_of_nonneg hτk_pos.le] at this; linarith [mem_ball_iff_norm.mp hw2m]
        have hpow := Real.rpow_le_rpow (by positivity) hzn_ge hα.1.le
        linarith only [hpow, hw_pow w hw, Real.rpow_nonneg (norm_nonneg w) α]
      · rw [indModelMap_out hw0 hw1 fun hex ↦ fun hm ↦ hw2 ⟨hex, hm⟩, norm_zero]
        exact (Real.exp_pos _).le
    have hMu_bd : ∀ w ∈ Metric.ball z 1, u_k w ≠ ⊥ →
        Real.exp ((2⁻¹ : ℝ) * (u_k w).toReal) ≤ M_u := fun w hw hbot ↦ by
      rw [Real.exp_le_exp]
      have hwu := (EReal.toReal_le_toReal (hu_max w) hbot (EReal.coe_ne_top _)).trans_eq
        (EReal.toReal_coe _)
      have hs_le : smoothPowWeight α w ≤ (2 * (2 * K₀) ^ α + 3) * ‖z‖ ^ α := by
        have h1 := smoothPowWeight_le_norm_rpow_add_one ⟨hα.1.le, by linarith [hα.2]⟩ w
        have h2 := hw_pow w hw
        have hnn : 0 ≤ (2 * K₀) ^ α * ‖z‖ ^ α := by positivity
        nlinarith only [h1, h2, h1_le_zpow, hnn]
      have hτ_le : 2 * τ k ^ α ≤ (2 * (2 * K₀) ^ α + 3) * ‖z‖ ^ α := by
        have h1 := Real.rpow_le_rpow hτk_pos.le hτk_le_z hα.1.le
        rw [Real.mul_rpow (by positivity) (norm_nonneg z)] at h1
        linarith only [h1, hzpow_nn]
      exact (mul_le_mul_of_nonneg_left (hwu.trans (max_le hs_le hτ_le)) (by norm_num)).trans_eq
        (by ring)
    have ha2 := hA2 z M_h M_u (Real.exp_pos _).le hMh_bd hMu_bd
    have h2z_le : (2 + 2 * ‖z‖ ^ 2) / Real.sqrt Real.pi * τ k ^ 3 ≤ 4 * (2 * K₀) ^ 3 * ‖z‖ ^ 5 := by
      have h1 : (2 + 2 * ‖z‖ ^ 2) / Real.sqrt Real.pi ≤ 4 * ‖z‖ ^ 2 :=
        (div_le_self (by positivity) hsqrt_pi).trans (by nlinarith only [h1_lt_z])
      have h3 : τ k ^ 3 ≤ (2 * K₀) ^ 3 * ‖z‖ ^ 3 :=
        (pow_le_pow_left₀ hτk_pos.le hτk_le_z 3).trans_eq (by ring)
      calc (2 + 2 * ‖z‖ ^ 2) / Real.sqrt Real.pi * τ k ^ 3
          ≤ (4 * ‖z‖ ^ 2) * ((2 * K₀) ^ 3 * ‖z‖ ^ 3) :=
            mul_le_mul h1 h3 (by positivity) (by positivity)
        _ = 4 * (2 * K₀) ^ 3 * ‖z‖ ^ 5 := by ring
    have hbig := hbig_poly ‖z‖ (hTbig_prev.trans_le (by linarith))
    have htail : (2 + 2 * ‖z‖ ^ 2) / Real.sqrt Real.pi * τ k ^ 3 * M_u ≤
        Real.exp (((2 * K₀) ^ α + 2) * ‖z‖ ^ α) := by
      have hmul := mul_le_mul_of_nonneg_right (h2z_le.trans hbig)
        (show 0 ≤ M_u from (Real.exp_pos _).le)
      dsimp [M_u] at hmul ⊢
      rw [← Real.exp_add] at hmul
      exact hmul.trans_eq (by congr 1; ring)
    have hMh_le : M_h ≤ Real.exp (((2 * K₀) ^ α + 2) * ‖z‖ ^ α) :=
      Real.exp_le_exp.mpr (by nlinarith only [h2K0_ge1, hzpow_nn])
    dsimp [K₀, c_p] at hMh_le htail
    calc ‖f_k z‖ ≤ M_h + (2 + 2 * ‖z‖ ^ 2) / Real.sqrt Real.pi * τ k ^ 3 * M_u := ha2
      _ ≤ 2 * Real.exp (((2 * (4 * Real.exp (6 / (3 * α ^ 2 / 1024)))) ^ α + 2) * ‖z‖ ^ α) := by
          linarith only [hMh_le, htail]
      _ ≤ Real.exp 1 *
            Real.exp (((2 * (4 * Real.exp (6 / (3 * α ^ 2 / 1024)))) ^ α + 2) * ‖z‖ ^ α) :=
          mul_le_mul_of_nonneg_right h2_le_exp1 (Real.exp_pos _).le
      _ = Real.exp (1 + ((2 * (4 * Real.exp (6 / (3 * α ^ 2 / 1024)))) ^ α + 2) * ‖z‖ ^ α) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp (((2 * (4 * Real.exp (6 / (3 * α ^ 2 / 1024)))) ^ α + 3) * ‖z‖ ^ α) :=
          Real.exp_le_exp.mpr (by nlinarith only [h1_le_zpow])

/-- **Inductive step entire map construction (`arXiv:2511.23343v1`, Section 4.3 Part 1 &
Remark 5.1):** given an entire map `g_k` satisfying Proposition 4.5 (`(i_k)` and `(iii_k)`) and
`f_prev` satisfying `(S_b)` and `(S_c)(iii)` at stage `k - 1`, builds the entire map `f_k` via
`dbar_approx_method_ereal` delivering `(S_a)` on `closedBall 0 (2 * τ (k - 1) + 1)`, the
`B(τ_k, 2)` approximation (`\label{eq:error_tauk}`), `(S_b)` (`< 15 * ‖z‖ ^ 4 * τ_k ^ 6`),
`(S_e)`, and when `exactOrder = true` the Remark 5.1 lower-growth approximation at `-τ_k`. -/
theorem exists_inductive_step_map_of_gk {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (exactOrder : Bool) :
    ∃ T > 0, ∃ C_g > 0, ∀ τ : ℕ → ℝ, IsAdmissibleScaleSeq α τ → T < τ 1 →
      ∀ k : ℕ, 2 ≤ k → ∀ f_prev g_k : ℂ → ℂ,
        Differentiable ℂ f_prev →
        (∀ z : ℂ, 2 * τ (k - 1) ≤ ‖z‖ →
          ‖f_prev z‖ ^ 2 * Real.exp (-‖z‖ ^ α) < 15 * ‖z‖ ^ 4 * τ (k - 1) ^ 6) →
        (∀ z ∈ closure (collarDomain U τ k),
          ‖f_prev^[k] z - (riemannMapInv U z + (τ k : ℂ))‖ < (3 : ℝ) ^ k / τ k) →
        Differentiable ℂ g_k →
        (∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ a ∈ boundaryNet U τ k,
          Set.MapsTo (fun w ↦ (midRadius τ k : ℂ) * g_k w)
            (Metric.ball ((f_prev^[k] a - (τ k : ℂ)) / (midRadius τ k : ℂ))
              ((1 / 50 : ℝ) * δ * localConstS * collarRadius τ k))
            (Metric.ball (-(τ 1 : ℂ)) (δ ^ 2 / τ (k + 1) ^ 2))) →
        Complex.maxModulus g_k (τ k / 3) <
          Real.exp (Real.log (τ (k + 1)) ^ 7) / midRadius τ k →
        ∃ f_k : ℂ → ℂ, Differentiable ℂ f_k ∧
          (∀ z ∈ Metric.closedBall 0 (2 * τ (k - 1) + 1), ‖f_k z - f_prev z‖ < 1 / τ (k + 1)) ∧
          (∀ z ∈ Metric.ball (τ k : ℂ) 2, ‖f_k z - (midRadius τ k : ℂ) *
            g_k ((z - (τ k : ℂ)) / (midRadius τ k : ℂ))‖ ≤ Real.exp (-τ k ^ α)) ∧
          (∀ z : ℂ, 2 * τ k ≤ ‖z‖ → ‖f_k z‖ ^ 2 * Real.exp (-‖z‖ ^ α) < 15 * ‖z‖ ^ 4 * τ k ^ 6) ∧
          (∀ a ∈ boundaryNet U τ k, Set.MapsTo f_k (Metric.ball (f_prev^[k] a)
            (collarRadius τ k ^ 2)) (Metric.ball (-(τ 1 : ℂ)) (1 / 2))) ∧
          (exactOrder = true → ‖f_k (-(τ k : ℂ)) -
            ((-Real.exp ((1 / 2 : ℝ) * (τ k / 2) ^ α) : ℝ) : ℂ)‖ < 1 / τ (k + 1)) ∧
          (∀ z : ℂ, 2 * τ (k - 1) ≤ ‖z‖ → ‖f_k z‖ ≤ Real.exp (C_g * ‖z‖ ^ α)) := by
  let c_p : ℝ := 3 * α ^ 2 / 1024
  let K₀ : ℝ := 4 * Real.exp (6 / c_p)
  let C_g : ℝ := (2 * K₀) ^ α + 3
  have hCg_pos : 0 < C_g := by dsimp [C_g, K₀, c_p]; positivity
  obtain ⟨T0, hT0, hρ0⟩ := collarRadius_zero_lt_riemannExtRadius hU α
  obtain ⟨T2, _, hpow2⟩ := tau_pow_growth α 2; obtain ⟨T7, _, hpow7⟩ := tau_pow_growth α 7
  obtain ⟨T3, _, h3b⟩ := tau_three_pow_mul_log_lt_collarRadius hα
  obtain ⟨Texp, _, hexp_poly⟩ := exists_exp_half_rpow_ge_mul_pow_five hα (by norm_num : (0 : ℝ) < 9)
  obtain ⟨Tbig, _, hbig_poly⟩ := exists_exp_half_rpow_ge_mul_pow_five hα
    (by dsimp [K₀, c_p]; positivity : 0 < 4 * (2 * K₀) ^ 3)
  let Ts := Real.exp (Real.exp (200 / localConstS))
  let Tp := 16 * Real.exp (5 / c_p)
  let T := max (max (max T0 T2) (max T7 T3))
    (max (max Texp Tbig)
      (max (max Tp (2 * K₀)) (max (155520 * indCutoffConst ^ 2) (max 30 Ts))))
  refine ⟨T, lt_of_lt_of_le hT0 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))), C_g, hCg_pos, fun τ hτ hT k hk f_prev g_k hf_diff hf_sb hf_approx hg_diff
      hg_i hg_iii ↦ ?_⟩
  simp only [T, max_lt_iff] at hT
  rcases hT with ⟨⟨⟨hT0', hT2'⟩, ⟨hT7', hT3'⟩⟩,
    ⟨⟨hTexp', hTbig'⟩, ⟨⟨hTp', hK0'⟩, ⟨hC', h30, hTs'⟩⟩⟩⟩
  have hk1 : 1 ≤ k := (by omega); have hk_prev : 1 ≤ k - 1 := by omega
  have hτ1_le_p := tau_mono hτ le_rfl hk_prev; have hτ1_le_k := tau_mono hτ le_rfl hk1
  have hτp_gt1 := one_lt_tau hτ hk_prev
  have hτk_gt1 := one_lt_tau hτ hk1; have hτk_pos : 0 < τ k := by linarith
  have hτk_gt30 : 30 < τ k := h30.trans_le hτ1_le_k
  have hτ_sq : τ (k - 1) ^ 2 ≤ τ k := by
    simpa only [show k - 1 + 1 = k by omega] using (hpow2 τ hτ hT2' (k - 1) hk_prev).1
  have hτ_pow7 : τ (k - 1) ^ 7 ≤ τ k := by
    simpa only [show k - 1 + 1 = k by omega] using (hpow7 τ hτ hT7' (k - 1) hk_prev).1
  have h16_le : 16 * τ (k - 1) ≤ τ k := by
    have h16 := lt_of_le_of_lt (le_mul_of_one_le_right (by norm_num) (Real.one_le_exp
      (by positivity))) (hTp'.trans_le hτ1_le_p); nlinarith only [h16, hτ_sq]
  obtain ⟨u_k, hu_psh, hu_out, hu_b0, hu_bp, hu_bm, hu_max, hu_punc0⟩ :=
    exists_inductive_puncture_weight hα exactOrder hτ hk hτ_sq (hTp'.trans_le hτ1_le_p)
  obtain ⟨χ, hχ_c1, hχ_mem, hχ_b0, hχ_bp, hχ_bm, hχ_zero, hχ_supp, hχ_grad⟩ :=
    exists_inductive_cutoff exactOrder hτk_pos
  obtain ⟨hh_hol, hg_bot, hg_int, hg_bound⟩ := inductive_dbar_l2_bound hα exactOrder hτ hk hτ_pow7
    (hC'.le.trans hτ1_le_p) h16_le hf_diff hf_sb hg_diff hg_iii hu_out hχ_c1 hχ_supp hχ_grad
  obtain ⟨f_k, hf_k_diff, hA1, hA2⟩ := dbar_approx_method_ereal hχ_c1 hχ_mem
    (isOpen_indUhol exactOrder (τ k)) hχ_zero
    (hχ_supp.trans (indSann_subset_indUhol exactOrder (τ k))) hh_hol hu_psh
    (by positivity : (0 : ℝ) ≤ τ k ^ 3) hg_bot hg_int hg_bound
  have hA1_pt : ∀ z : ℂ, ‖z‖ ≤ τ k + 4 → (∀ w ∈ Metric.ball z 1, χ w = 1) →
      (∀ w ∈ Metric.ball z 1, u_k w ≤ ((-3 * τ k ^ α : ℝ) : EReal)) →
      ‖f_k z - indModelMap exactOrder α τ k f_prev g_k z‖ ≤ Real.exp (-τ k ^ α) :=
    fun z hzn hχ1 hu1 ↦ by
      have h2z9 : 2 + 2 * ‖z‖ ^ 2 ≤ 9 * τ k ^ 2 := by
        nlinarith only [pow_le_pow_left₀ (norm_nonneg z) hzn 2, hτk_gt30]
      have h9e := ((mul_le_mul_of_nonneg_right h2z9 (by positivity : 0 ≤ τ k ^ 3)).trans_eq
        (by ring) : (2 + 2 * ‖z‖ ^ 2) * τ k ^ 3 ≤ 9 * τ k ^ 5).trans
        (hexp_poly (τ k) (hTexp'.trans_le hτ1_le_k))
      have ha1 := hA1 z 1 one_pos (le_max_left _ _) hχ1 (Real.exp ((2⁻¹ : ℝ) * (-3 * τ k ^ α)))
        (Real.exp_pos _).le fun w hw hbot ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        ((EReal.toReal_le_toReal (hu1 w hw) hbot (EReal.coe_ne_top _)).trans_eq
          (EReal.toReal_coe _)) (by norm_num))
      rw [div_one, show (2⁻¹ : ℝ) * (-3 * τ k ^ α) = -(3 / 2 : ℝ) * τ k ^ α by ring] at ha1
      exact ha1.trans ((mul_le_mul_of_nonneg_right h9e (Real.exp_pos (-(3 / 2 : ℝ) *
        τ k ^ α)).le).trans_eq (by rw [← Real.exp_add]; congr 1; ring))
  have hlt_inv := exp_neg_rpow_lt_inv_tau_succ hα hτ hk1
  have h_sa : ∀ z ∈ Metric.closedBall 0 (2 * τ (k - 1) + 1),
      ‖f_k z - f_prev z‖ < 1 / τ (k + 1) := fun z hz ↦ by
    have hzb : ∀ w ∈ Metric.ball z 1, w ∈ Metric.ball (0 : ℂ) (2 * τ (k - 1) + 2) := fun w hw ↦
      mem_ball_zero_iff.mpr ((norm_le_norm_add_norm_sub' w z).trans_lt
        (by linarith [mem_closedBall_zero_iff.mp hz, mem_ball_iff_norm.mp hw]))
    have hq : 2 * τ (k - 1) + 2 ≤ τ k / 4 := by linarith
    have h1 := hA1_pt z (by linarith [mem_closedBall_zero_iff.mp hz, hq])
      (fun w hw ↦ hχ_b0 w (mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp
        (hzb w hw)).le.trans hq))) (fun w hw ↦ hu_b0 w (hzb w hw))
    rw [indModelMap_zero (mem_ball_zero_iff.mpr (by
      linarith [mem_closedBall_zero_iff.mp hz, hq]))] at h1
    exact h1.trans_lt hlt_inv
  have h_btau2 : ∀ z ∈ Metric.ball (τ k : ℂ) 2, ‖f_k z - (midRadius τ k : ℂ) *
      g_k ((z - (τ k : ℂ)) / (midRadius τ k : ℂ))‖ ≤ Real.exp (-τ k ^ α) := fun z hz ↦ by
    have hz_b : ‖z - (τ k : ℂ)‖ < 2 := mem_ball_iff_norm.mp hz
    have h4 : ∀ w ∈ Metric.ball z 1, w ∈ Metric.ball (τ k : ℂ) 4 := fun w hw ↦ by
      rw [mem_ball, dist_eq_norm] at hw ⊢
      have := norm_add_le (w - z) (z - (τ k : ℂ)); rw [sub_add_sub_cancel] at this; linarith
    have hw_not0 : z ∉ Metric.ball (0 : ℂ) ((10 / 36 : ℝ) * τ k) := fun hm ↦ by
      have := norm_sub_norm_le (τ k : ℂ) z; rw [norm_sub_rev, Complex.norm_real,
        Real.norm_of_nonneg hτk_pos.le] at this
      linarith [mem_ball_zero_iff.mp hm, hτk_gt30, hz_b]
    have hzn : ‖z‖ ≤ τ k + 4 := by
      have := norm_le_norm_add_norm_sub' z (τ k : ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg hτk_pos.le] at this; linarith [hz_b]
    have h1 := hA1_pt z hzn (fun w hw ↦ hχ_bp w (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by linarith) (h4 w hw)))) (fun w hw ↦ hu_bp w (h4 w hw))
    rwa [indModelMap_pos hw_not0 (Metric.ball_subset_ball (by linarith) hz)] at h1
  have h_sb : ∀ z : ℂ, 2 * τ k ≤ ‖z‖ →
      ‖f_k z‖ ^ 2 * Real.exp (-‖z‖ ^ α) < 15 * ‖z‖ ^ 4 * τ k ^ 6 :=
    fun z hz ↦ inductive_step_sb_bound hα exactOrder hτk_gt30 hu_out hA2 hz
  refine ⟨f_k, hf_k_diff, h_sa, h_btau2, h_sb, ?_, ?_, ?_⟩
  · intro a ha w hw
    have hρ_lt := hρ0 τ hτ hT0'; have hρk_pos := collarRadius_pos hτ k
    have hρk_small : collarRadius τ k < localConstS / 200 :=
      (collarRadius_anti hτ (Nat.zero_le k)).trans_lt (by
        rw [collarRadius_apply, show localConstS / 200 =
          1 / (200 / localConstS) by field_simp [localConstS_mem_Ioo.1.ne']]
        exact one_div_lt_one_div_of_lt (div_pos (by norm_num) localConstS_mem_Ioo.1)
          (lt_log_log_of_exp_exp hTs'))
    have hρk_lt4 : collarRadius τ k < 1 / 4 := hρk_small.trans (by linarith [localConstS_mem_Ioo.2])
    have h3k_lt : (3 : ℝ) ^ k / τ k < collarRadius τ k := by
      have hlog1 : 1 < Real.log (τ k) := (Real.lt_log_iff_exp_lt hτk_pos).mpr
        ((by linarith only [Real.exp_one_lt_d9] : Real.exp 1 < 30).trans hτk_gt30)
      exact (le_mul_of_one_le_right (show (0 : ℝ) ≤ (3 : ℝ) ^ k / τ k by positivity)
        (by nlinarith only [hlog1] : 1 ≤ Real.log (τ k) ^ 2)).trans_lt (h3b τ hτ hT3' k hk1).1
    obtain ⟨ξ, hξ_sph, rfl⟩ :=
      frontier_collarDomain hU hτ hρ_lt k ▸ boundaryNet_subset_frontier hU hτ hρ_lt k ha
    have hξ_norm : ‖ξ‖ = 1 + collarRadius τ k := mem_sphere_zero_iff_norm.mp hξ_sph
    have hinv_eq : riemannMapInv U (riemannMapExt U ξ) = ξ := riemannMapInv_leftInv hU
      (mem_ball_zero_iff.mpr (by
        rw [hξ_norm]
        linarith [collarRadius_anti hτ (Nat.zero_le k), hρ_lt, riemannExtRadius_pos hU]))
    have hfa := hf_approx _ (frontier_subset_closure (boundaryNet_subset_frontier hU hτ hρ_lt k ha))
    rw [hinv_eq] at hfa
    have hw_btau2 : w ∈ Metric.ball (τ k : ℂ) 2 := by
      rw [mem_ball, dist_eq_norm] at hw ⊢
      have hρk_sq : collarRadius τ k ^ 2 < 1 / 16 := by nlinarith only [hρk_pos, hρk_lt4]
      calc ‖w - (τ k : ℂ)‖ = ‖(w - f_prev^[k] (riemannMapExt U ξ)) +
            (f_prev^[k] (riemannMapExt U ξ) - (ξ + (τ k : ℂ))) + ξ‖ := by congr 1; ring
        _ ≤ ‖w - f_prev^[k] (riemannMapExt U ξ)‖ +
            ‖f_prev^[k] (riemannMapExt U ξ) - (ξ + (τ k : ℂ))‖ + ‖ξ‖ := by
            grw [norm_add_le, norm_add_le]
        _ < 2 := by linarith [hw, hfa, h3k_lt, hρk_lt4, hρk_sq, hξ_norm]
    have harg_mem : (w - (τ k : ℂ)) / (midRadius τ k : ℂ) ∈
        Metric.ball ((f_prev^[k] (riemannMapExt U ξ) - (τ k : ℂ)) / (midRadius τ k : ℂ))
          ((1 / 50 : ℝ) * (1 / 4 : ℝ) * localConstS * collarRadius τ k) := by
      have hrk_gt1 := one_lt_midRadius hτ k; have hrk_pos : 0 < midRadius τ k := by linarith
      rw [mem_ball, dist_eq_norm, show (w - (τ k : ℂ)) / (midRadius τ k : ℂ) -
          (f_prev^[k] (riemannMapExt U ξ) - (τ k : ℂ)) / (midRadius τ k : ℂ) =
          (w - f_prev^[k] (riemannMapExt U ξ)) / (midRadius τ k : ℂ) by ring,
        norm_div, Complex.norm_real, Real.norm_of_nonneg hrk_pos.le]
      have hdiv := (div_lt_div_of_pos_right (mem_ball_iff_norm.mp hw) hrk_pos).trans_le
        (div_le_self (sq_nonneg _) hrk_gt1.le)
      nlinarith only [hdiv, hρk_pos, hρk_small]
    have hg_bd : ‖(midRadius τ k : ℂ) * g_k ((w - (τ k : ℂ)) / (midRadius τ k : ℂ)) -
        (-(τ 1 : ℂ))‖ < (1 / 4 : ℝ) ^ 2 / τ (k + 1) ^ 2 := mem_ball_iff_norm.mp
      (hg_i (1 / 4) ⟨by norm_num, by norm_num⟩ (riemannMapExt U ξ) ha harg_mem)
    have hτk1_gt4 : 4 < τ (k + 1) := by linarith [tau_mono hτ hk1 (by omega : k ≤ k + 1), hτk_gt30]
    have h16 : (1 / 4 : ℝ) ^ 2 / τ (k + 1) ^ 2 < 1 / 4 :=
      (div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith only [hτk1_gt4])
    have hinv4 : 1 / τ (k + 1) < 1 / 4 := one_div_lt_one_div_of_lt (by norm_num) hτk1_gt4
    have htri := norm_add_le (f_k w - (midRadius τ k : ℂ) * g_k ((w - (τ k : ℂ)) /
      (midRadius τ k : ℂ))) ((midRadius τ k : ℂ) * g_k ((w - (τ k : ℂ)) / (midRadius τ k : ℂ)) -
      (-(τ 1 : ℂ)))
    rw [sub_add_sub_cancel] at htri; rw [mem_ball, dist_eq_norm]
    linarith only [htri, h_btau2 w hw_btau2, hg_bd, hlt_inv, hinv4, h16]
  · intro hex
    have h_not0 : -(τ k : ℂ) ∉ Metric.ball (0 : ℂ) ((10 / 36 : ℝ) * τ k) := fun hm ↦ by
      rw [mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg hτk_pos.le] at hm
      linarith
    have h_notp : -(τ k : ℂ) ∉ Metric.ball (τ k : ℂ) ((10 / 36 : ℝ) * τ k) := fun hm ↦ by
      rw [mem_ball, dist_eq_norm, show -(τ k : ℂ) - (τ k : ℂ) = ((-(2 * τ k) : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_pos (by linarith)] at hm; linarith
    have h1 := hA1_pt (-(τ k : ℂ)) (by
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hτk_pos.le]; linarith)
      (fun w hw ↦ hχ_bm hex w (Metric.ball_subset_closedBall (Metric.ball_subset_ball
        (by linarith) hw)))
      (fun w hw ↦ hu_bm hex w (Metric.ball_subset_ball (by linarith) hw))
    rw [hex, indModelMap_neg h_not0 h_notp (mem_ball_self (by positivity : 0 < (10 / 36 : ℝ) *
      τ k))] at h1; exact h1.trans_lt hlt_inv
  · intro z hz
    exact inductive_step_global_exp_bound hα exactOrder hτ hk hτp_gt1 hτk_gt30
      (hK0'.trans_le hτ1_le_k) hexp_poly hbig_poly (hTexp'.trans_le hτ1_le_p)
      (hTbig'.trans_le hτ1_le_p) hf_sb hg_diff hg_iii hu_max hu_punc0 hA2 h_sa h_sb hz

/-- **Tightened combined inductive step map construction (`arXiv:2511.23343v1`, Proposition 4.5 &
Section 4.3 Part 1 & Remark 5.1):** same as `exists_inductive_step_map`, with the sharper
`(ii_k)(b)` derivative error bound `Real.log (τ k) ^ 3 / (4 * τ k)`. -/
theorem exists_inductive_step_map_tight {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (exactOrder : Bool) :
    ∃ T > 0, ∃ C_g > 0, ∀ τ : ℕ → ℝ, IsAdmissibleScaleSeq α τ → T < τ 1 →
      ∀ k : ℕ, 2 ≤ k → ∀ f_prev : ℂ → ℂ,
        Differentiable ℂ f_prev →
        (∀ z : ℂ, 2 * τ (k - 1) ≤ ‖z‖ →
          ‖f_prev z‖ ^ 2 * Real.exp (-‖z‖ ^ α) < 15 * ‖z‖ ^ 4 * τ (k - 1) ^ 6) →
        (∀ z ∈ closure (collarDomain U τ k),
          ‖f_prev^[k] z - (riemannMapInv U z + (τ k : ℂ))‖ < (3 : ℝ) ^ k / τ k) →
        ∃ f_k g_k : ℂ → ℂ, Differentiable ℂ f_k ∧ Differentiable ℂ g_k ∧
          (∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ a ∈ boundaryNet U τ k,
            Set.MapsTo (fun w ↦ (midRadius τ k : ℂ) * g_k w)
              (Metric.ball ((f_prev^[k] a - (τ k : ℂ)) / (midRadius τ k : ℂ))
                ((1 / 50 : ℝ) * δ * localConstS * collarRadius τ k))
              (Metric.ball (-(τ 1 : ℂ)) (δ ^ 2 / τ (k + 1) ^ 2))) ∧
          (∀ z ∈ closure (collarDomain U τ (k + 1)), ‖(midRadius τ k : ℂ) *
              g_k ((f_prev^[k] z - (τ k : ℂ)) / (midRadius τ k : ℂ)) -
            (riemannMapInv U z + (τ (k + 1) : ℂ))‖ < 1 / τ (k + 1) ^ 2) ∧
          (∀ z ∈ closure (collarDomain U τ (k + 1)),
            ∀ w ∈ Metric.ball (f_prev^[k] z) (collarRadius τ k / 10),
              ‖deriv g_k ((w - (τ k : ℂ)) / (midRadius τ k : ℂ)) - (deriv (fun t ↦ (f_prev^[k]
                (riemannMapExt U ((midRadius τ k : ℂ) * t)) - (τ k : ℂ)) / (midRadius τ k : ℂ))
                0)⁻¹ * (‖deriv (fun t ↦ (f_prev^[k] (riemannMapExt U ((midRadius τ k : ℂ) * t)) -
                  (τ k : ℂ)) / (midRadius τ k : ℂ)) 0‖ : ℂ)‖ <
                Real.log (τ k) ^ 3 / (4 * τ k) ∧
              ‖deriv g_k ((w - (τ k : ℂ)) / (midRadius τ k : ℂ)) - 1‖ <
                Real.log (τ k) ^ 3 / (4 * τ k) ∧
              |‖deriv g_k ((w - (τ k : ℂ)) / (midRadius τ k : ℂ))‖ - 1| <
                Real.log (τ k) ^ 3 / (4 * τ k)) ∧
          Complex.maxModulus g_k (τ k / 3) <
            Real.exp (Real.log (τ (k + 1)) ^ 7) / midRadius τ k ∧
          (∀ z ∈ Metric.closedBall 0 (2 * τ (k - 1) + 1), ‖f_k z - f_prev z‖ < 1 / τ (k + 1)) ∧
          (∀ z ∈ Metric.ball (τ k : ℂ) 2, ‖f_k z - (midRadius τ k : ℂ) *
            g_k ((z - (τ k : ℂ)) / (midRadius τ k : ℂ))‖ ≤ Real.exp (-τ k ^ α)) ∧
          (∀ z : ℂ, 2 * τ k ≤ ‖z‖ → ‖f_k z‖ ^ 2 * Real.exp (-‖z‖ ^ α) < 15 * ‖z‖ ^ 4 * τ k ^ 6) ∧
          (∀ a ∈ boundaryNet U τ k, Set.MapsTo f_k (Metric.ball (f_prev^[k] a)
            (collarRadius τ k ^ 2)) (Metric.ball (-(τ 1 : ℂ)) (1 / 2))) ∧
          (exactOrder = true → ‖f_k (-(τ k : ℂ)) -
            ((-Real.exp ((1 / 2 : ℝ) * (τ k / 2) ^ α) : ℝ) : ℂ)‖ < 1 / τ (k + 1)) ∧
          (∀ z : ℂ, 2 * τ (k - 1) ≤ ‖z‖ → ‖f_k z‖ ≤ Real.exp (C_g * ‖z‖ ^ α)) := by
  obtain ⟨T_gk, hT_gk, hgk⟩ := exists_prop_gk_tight hU hα
  obtain ⟨T_map, _, C_g, hCg_pos, hmap⟩ := exists_inductive_step_map_of_gk hU hα exactOrder
  refine ⟨max T_gk T_map, lt_of_lt_of_le hT_gk (le_max_left _ _), C_g, hCg_pos,
    fun τ hτ hT k hk f_prev hf_diff hf_sb hf_approx ↦ ?_⟩
  obtain ⟨g_k, hg_diff, hgi, hgiia, hgiib, hgiii⟩ := hgk τ hτ (lt_of_le_of_lt (le_max_left _ _) hT)
    k hk f_prev (hf_diff.iterate k).differentiableOn hf_approx
  obtain ⟨f_k, hf_k_diff, hfa, hbtau2, hfb, hfe, hfo, hfg⟩ := hmap τ hτ
    (lt_of_le_of_lt (le_max_right _ _) hT) k hk f_prev g_k hf_diff hf_sb hf_approx hg_diff hgi hgiii
  exact ⟨f_k, g_k, hf_k_diff, hg_diff, hgi, hgiia, hgiib, hgiii, hfa, hbtau2, hfb, hfe, hfo, hfg⟩

/-- **Combined inductive step map construction (`arXiv:2511.23343v1`, Proposition 4.5 &
Section 4.3 Part 1 & Remark 5.1):** given `f_prev` satisfying `(S_b)` and `(S_c)(iii)` at stage
`k - 1`, constructs both the local auxiliary map `g_k` (satisfying `(i_k)`, `(ii_k)(a)–(b)`,
`(iii_k)`) and the inductive entire map `f_k` (satisfying `(S_a)`, `B(τ_k, 2)` approximation,
`(S_b)`, `(S_e)`, and the Remark 5.1 `-τ_k` bound when `exactOrder = true`). -/
theorem exists_inductive_step_map {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (exactOrder : Bool) :
    ∃ T > 0, ∃ C_g > 0, ∀ τ : ℕ → ℝ, IsAdmissibleScaleSeq α τ → T < τ 1 →
      ∀ k : ℕ, 2 ≤ k → ∀ f_prev : ℂ → ℂ,
        Differentiable ℂ f_prev →
        (∀ z : ℂ, 2 * τ (k - 1) ≤ ‖z‖ →
          ‖f_prev z‖ ^ 2 * Real.exp (-‖z‖ ^ α) < 15 * ‖z‖ ^ 4 * τ (k - 1) ^ 6) →
        (∀ z ∈ closure (collarDomain U τ k),
          ‖f_prev^[k] z - (riemannMapInv U z + (τ k : ℂ))‖ < (3 : ℝ) ^ k / τ k) →
        let r_k : ℝ := midRadius τ k
        let φ_k : ℂ → ℂ := fun z ↦
          (f_prev^[k] (riemannMapExt U ((r_k : ℂ) * z)) - (τ k : ℂ)) / (r_k : ℂ)
        ∃ f_k g_k : ℂ → ℂ, Differentiable ℂ f_k ∧ Differentiable ℂ g_k ∧
          (∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ a ∈ boundaryNet U τ k,
            Set.MapsTo (fun w ↦ (r_k : ℂ) * g_k w)
              (Metric.ball ((f_prev^[k] a - (τ k : ℂ)) / (r_k : ℂ))
                ((1 / 50 : ℝ) * δ * localConstS * collarRadius τ k))
              (Metric.ball (-(τ 1 : ℂ)) (δ ^ 2 / τ (k + 1) ^ 2))) ∧
          (∀ z ∈ closure (collarDomain U τ (k + 1)), ‖(r_k : ℂ) *
              g_k ((f_prev^[k] z - (τ k : ℂ)) / (r_k : ℂ)) -
            (riemannMapInv U z + (τ (k + 1) : ℂ))‖ < 1 / τ (k + 1) ^ 2) ∧
          (∀ z ∈ closure (collarDomain U τ (k + 1)),
            ∀ w ∈ Metric.ball (f_prev^[k] z) (collarRadius τ k / 10),
              ‖deriv g_k ((w - (τ k : ℂ)) / (r_k : ℂ)) -
                  (deriv φ_k 0)⁻¹ * (‖deriv φ_k 0‖ : ℂ)‖ <
                Real.log (τ k) ^ 3 / (2 * τ k) ∧
              ‖deriv g_k ((w - (τ k : ℂ)) / (r_k : ℂ)) - 1‖ <
                Real.log (τ k) ^ 3 / (2 * τ k) ∧
              |‖deriv g_k ((w - (τ k : ℂ)) / (r_k : ℂ))‖ - 1| <
                Real.log (τ k) ^ 3 / (2 * τ k)) ∧
          Complex.maxModulus g_k (τ k / 3) < Real.exp (Real.log (τ (k + 1)) ^ 7) / r_k ∧
          (∀ z ∈ Metric.closedBall 0 (2 * τ (k - 1) + 1), ‖f_k z - f_prev z‖ < 1 / τ (k + 1)) ∧
          (∀ z ∈ Metric.ball (τ k : ℂ) 2, ‖f_k z - (r_k : ℂ) *
            g_k ((z - (τ k : ℂ)) / (r_k : ℂ))‖ ≤ Real.exp (-τ k ^ α)) ∧
          (∀ z : ℂ, 2 * τ k ≤ ‖z‖ → ‖f_k z‖ ^ 2 * Real.exp (-‖z‖ ^ α) < 15 * ‖z‖ ^ 4 * τ k ^ 6) ∧
          (∀ a ∈ boundaryNet U τ k, Set.MapsTo f_k (Metric.ball (f_prev^[k] a)
            (collarRadius τ k ^ 2)) (Metric.ball (-(τ 1 : ℂ)) (1 / 2))) ∧
          (exactOrder = true → ‖f_k (-(τ k : ℂ)) -
            ((-Real.exp ((1 / 2 : ℝ) * (τ k / 2) ^ α) : ℝ) : ℂ)‖ < 1 / τ (k + 1)) ∧
          (∀ z : ℂ, 2 * τ (k - 1) ≤ ‖z‖ → ‖f_k z‖ ≤ Real.exp (C_g * ‖z‖ ^ α)) := by
  obtain ⟨T, hT, C_g, hCg_pos, htight⟩ := exists_inductive_step_map_tight hU hα exactOrder
  refine ⟨T, hT, C_g, hCg_pos, fun τ hτ hT1 k hk f_prev hf_diff hf_sb hf_approx ↦ ?_⟩
  obtain ⟨f_k, g_k, hfd, hgd, hgi, hgiia, hgiib, hgiii, hfa, hbt2, hfb, hfe, hfo, hfg⟩ :=
    htight τ hτ hT1 k hk f_prev hf_diff hf_sb hf_approx
  have hτk_pos : 0 < τ k := lt_trans zero_lt_one (one_lt_tau hτ (by omega))
  have hlog_pos : 0 < Real.log (τ k) ^ 3 := pow_pos (Real.log_pos (one_lt_tau hτ (by omega))) 3
  have h42 : Real.log (τ k) ^ 3 / (4 * τ k) < Real.log (τ k) ^ 3 / (2 * τ k) :=
    div_lt_div_of_pos_left hlog_pos (by positivity) (by linarith)
  exact ⟨f_k, g_k, hfd, hgd, hgi, hgiia, fun z hz w hw ↦
    (fun ⟨h1, h2, h3⟩ ↦ ⟨h1.trans h42, h2.trans h42, h3.trans h42⟩) (hgiib z hz w hw),
    hgiii, hfa, hbt2, hfb, hfe, hfo, hfg⟩

/-- **Quadratic-logarithm combined inductive step map construction (`arXiv:2511.23343v1`):**
under the fast-growth hypothesis `8640 * 3 ^ k * log (log (τ (k + 1))) < log (τ k)`, yields
`(ii_k)(b)` derivative errors `< Real.log (τ k) ^ 2 / (4 * τ k)` alongside all `f_k` estimates. -/
theorem exists_inductive_step_map_log_sq {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (exactOrder : Bool) :
    ∃ T > 0, ∃ C_g > 0, ∀ τ : ℕ → ℝ, IsAdmissibleScaleSeq α τ → T < τ 1 →
      (∀ k : ℕ, 1 ≤ k →
        8640 * (3 : ℝ) ^ k * Real.log (Real.log (τ (k + 1))) < Real.log (τ k)) →
      ∀ k : ℕ, 2 ≤ k → ∀ f_prev : ℂ → ℂ,
        Differentiable ℂ f_prev →
        (∀ z : ℂ, 2 * τ (k - 1) ≤ ‖z‖ →
          ‖f_prev z‖ ^ 2 * Real.exp (-‖z‖ ^ α) < 15 * ‖z‖ ^ 4 * τ (k - 1) ^ 6) →
        (∀ z ∈ closure (collarDomain U τ k),
          ‖f_prev^[k] z - (riemannMapInv U z + (τ k : ℂ))‖ < (3 : ℝ) ^ k / τ k) →
        ∃ f_k g_k : ℂ → ℂ, Differentiable ℂ f_k ∧ Differentiable ℂ g_k ∧
          (∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ a ∈ boundaryNet U τ k,
            Set.MapsTo (fun w ↦ (midRadius τ k : ℂ) * g_k w)
              (Metric.ball ((f_prev^[k] a - (τ k : ℂ)) / (midRadius τ k : ℂ))
                ((1 / 50 : ℝ) * δ * localConstS * collarRadius τ k))
              (Metric.ball (-(τ 1 : ℂ)) (δ ^ 2 / τ (k + 1) ^ 2))) ∧
          (∀ z ∈ closure (collarDomain U τ (k + 1)), ‖(midRadius τ k : ℂ) *
              g_k ((f_prev^[k] z - (τ k : ℂ)) / (midRadius τ k : ℂ)) -
            (riemannMapInv U z + (τ (k + 1) : ℂ))‖ < 1 / τ (k + 1) ^ 2) ∧
          (∀ z ∈ closure (collarDomain U τ (k + 1)),
            ∀ w ∈ Metric.ball (f_prev^[k] z) (collarRadius τ k / 10),
              ‖deriv g_k ((w - (τ k : ℂ)) / (midRadius τ k : ℂ)) - (deriv (fun t ↦ (f_prev^[k]
                (riemannMapExt U ((midRadius τ k : ℂ) * t)) - (τ k : ℂ)) / (midRadius τ k : ℂ))
                0)⁻¹ * (‖deriv (fun t ↦ (f_prev^[k] (riemannMapExt U ((midRadius τ k : ℂ) * t)) -
                  (τ k : ℂ)) / (midRadius τ k : ℂ)) 0‖ : ℂ)‖ <
                Real.log (τ k) ^ 2 / (4 * τ k) ∧
              ‖deriv g_k ((w - (τ k : ℂ)) / (midRadius τ k : ℂ)) - 1‖ <
                Real.log (τ k) ^ 2 / (4 * τ k) ∧
              |‖deriv g_k ((w - (τ k : ℂ)) / (midRadius τ k : ℂ))‖ - 1| <
                Real.log (τ k) ^ 2 / (4 * τ k)) ∧
          Complex.maxModulus g_k (τ k / 3) <
            Real.exp (Real.log (τ (k + 1)) ^ 7) / midRadius τ k ∧
          (∀ z ∈ Metric.closedBall 0 (2 * τ (k - 1) + 1), ‖f_k z - f_prev z‖ < 1 / τ (k + 1)) ∧
          (∀ z ∈ Metric.ball (τ k : ℂ) 2, ‖f_k z - (midRadius τ k : ℂ) *
            g_k ((z - (τ k : ℂ)) / (midRadius τ k : ℂ))‖ ≤ Real.exp (-τ k ^ α)) ∧
          (∀ z : ℂ, 2 * τ k ≤ ‖z‖ → ‖f_k z‖ ^ 2 * Real.exp (-‖z‖ ^ α) < 15 * ‖z‖ ^ 4 * τ k ^ 6) ∧
          (∀ a ∈ boundaryNet U τ k, Set.MapsTo f_k (Metric.ball (f_prev^[k] a)
            (collarRadius τ k ^ 2)) (Metric.ball (-(τ 1 : ℂ)) (1 / 2))) ∧
          (exactOrder = true → ‖f_k (-(τ k : ℂ)) -
            ((-Real.exp ((1 / 2 : ℝ) * (τ k / 2) ^ α) : ℝ) : ℂ)‖ < 1 / τ (k + 1)) ∧
          (∀ z : ℂ, 2 * τ (k - 1) ≤ ‖z‖ → ‖f_k z‖ ≤ Real.exp (C_g * ‖z‖ ^ α)) := by
  obtain ⟨T_gk, hT_gk, hgk⟩ := exists_prop_gk_log_sq hU hα
  obtain ⟨T_map, _, C_g, hCg_pos, hmap⟩ := exists_inductive_step_map_of_gk hU hα exactOrder
  refine ⟨max T_gk T_map, lt_of_lt_of_le hT_gk (le_max_left _ _), C_g, hCg_pos,
    fun τ hτ hT hfast k hk f_prev hf_diff hf_sb hf_approx ↦ ?_⟩
  obtain ⟨g_k, hg_diff, hgi, hgiia, hgiib, hgiii⟩ := hgk τ hτ (lt_of_le_of_lt (le_max_left _ _) hT)
    hfast k hk f_prev (hf_diff.iterate k).differentiableOn hf_approx
  obtain ⟨f_k, hf_k_diff, hfa, hbtau2, hfb, hfe, hfo, hfg⟩ := hmap τ hτ
    (lt_of_le_of_lt (le_max_right _ _) hT) k hk f_prev g_k hf_diff hf_sb hf_approx hg_diff hgi hgiii
  exact ⟨f_k, g_k, hf_k_diff, hg_diff, hgi, hgiia, hgiib, hgiii, hfa, hbtau2, hfb, hfe, hfo, hfg⟩

end

end Papers.arxiv_2511_23343
