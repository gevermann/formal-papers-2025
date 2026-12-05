module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pradip Kattel, Abay Zhakenov, Natan Andrei,
   "Thermodynamics in a split Hilbert space: Quantum impurity at the edge of a one-dimensional
   superconductor", arXiv:2508.19330 (v1), https://arxiv.org/abs/2508.19330. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19330.TBAEquations

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# TBA Solution Existence and Physical Finite-Cutoff Witnesses

This module proves unconditional existence of strictly positive measurable solutions to the
Gross–Neveu / Kondo Thermodynamic Bethe Ansatz (TBA) equations for all `0 ≤ m`, `0 < T` via
monotone Picard iteration from the exact `m = 0` upper profile `(n + 1)² - 1`, together with
physical bounded-cutoff `drivingTerm` non-vacuity witnesses in the `L^∞_x ℓ^1_k` class.

## Main results

- `exists_satisfiesTBA`: existence of strictly positive measurable `SatisfiesTBA m T η` solutions.
- `satisfiesTBA_of_satisfiesPreTBA_drivingTerm_witness`: exact finite-cutoff `drivingTerm`
  double-scaling witness (`m = 1`, `T = 1`, `H = 0`, `D(b) = exp(π b) / 4`).
- `satisfiesTBA_of_satisfiesPreTBA_witness`: specialization witnessing
  `satisfiesTBA_of_satisfiesPreTBA` on bounded physical `(g, η)`.

## Source correspondence

- `main.tex`, Eqs. (5) and (S.35)--(S.37).
-/

public section

noncomputable section

open Complex Real MeasureTheory Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_2508_19330

/-! ### 3. Existence of TBA Solutions and Non-Vacuity Witness -/

private lemma takahashiOp_log_mono {f g : ℝ → ℝ} {M : ℝ} (hf : Measurable f) (hg : Measurable g)
    (hnn : ∀ x, 0 ≤ f x) (hfg : ∀ x, f x ≤ g x) (hM : ∀ x, g x ≤ M) (lam : ℝ) :
    takahashiOp (fun x ↦ Real.log (1 + f x)) lam ≤
      takahashiOp (fun x ↦ Real.log (1 + g x)) lam := by
  have hint (h : ℝ → ℝ) (hm : Measurable h) (h0 : ∀ x, 0 ≤ h x) (hle : ∀ x, h x ≤ M) :
      Integrable (fun μ ↦ takahashiKernel (lam - μ) * Real.log (1 + h μ)) :=
    integrable_takahashiKernel_mul_bdd (C := Real.log (1 + M))
      (show AEStronglyMeasurable (fun μ ↦ Real.log (1 + h μ)) volume from
        (Real.measurable_log.comp (hm.const_add 1)).aestronglyMeasurable) (fun μ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith [h0 μ]))]
        exact Real.log_le_log (by linarith [h0 μ]) (by linarith [hle μ])) lam
  rw [takahashiOp_def, takahashiOp_def]
  exact integral_mono (hint f hf hnn fun x ↦ (hfg x).trans (hM x))
    (hint g hg (fun x ↦ (hnn x).trans (hfg x)) hM) fun x ↦ mul_le_mul_of_nonneg_left
      (Real.log_le_log (by linarith [hnn x]) (by linarith [hfg x])) (takahashiKernel_pos _).le

private def tbaUpper (n : ℕ) : ℝ := if n = 0 then 0 else ((n : ℝ) + 1) ^ 2 - 1
private def tbaStep (d₁ : ℝ → ℝ) (f : ℕ → ℝ → ℝ) (n : ℕ) (lam : ℝ) : ℝ :=
  if n = 0 then 0 else Real.exp ((if n = 1 then -d₁ lam else 0) +
    takahashiOp (fun x ↦ Real.log (1 + f (n - 1) x)) lam +
    takahashiOp (fun x ↦ Real.log (1 + f (n + 1) x)) lam)
private def tbaIter (d₁ : ℝ → ℝ) (k : ℕ) : ℕ → ℝ → ℝ := (tbaStep d₁)^[k] (fun n _ ↦ tbaUpper n)
private def tbaSol (d₁ : ℝ → ℝ) (n : ℕ) (lam : ℝ) : ℝ := ⨅ k : ℕ, tbaIter d₁ k n lam
private lemma tbaIter_succ (d₁ : ℝ → ℝ) (k : ℕ) :
    tbaIter d₁ (k + 1) = tbaStep d₁ (tbaIter d₁ k) := Function.iterate_succ_apply' (tbaStep d₁) k _
private lemma tbaIter_zero_left (d₁ : ℝ → ℝ) (k : ℕ) (x : ℝ) : tbaIter d₁ k 0 x = 0 := by
  cases k with | zero => simp [tbaIter, tbaUpper] | succ k => rw [tbaIter_succ]; simp [tbaStep]

private lemma tba_nonneg {d₁ : ℝ → ℝ} {f : ℕ → ℝ → ℝ} (h0 : ∀ x, f 0 x = 0)
    (hl1 : ∀ x, Real.exp (-d₁ x) ≤ f 1 x) (hl2 : ∀ n : ℕ, 2 ≤ n → ∀ x, (n : ℝ) ^ 2 - 1 ≤ f n x)
    (n : ℕ) (x : ℝ) : 0 ≤ f n x := by
  rcases eq_or_ne n 0 with rfl | hn0; · rw [h0 x]
  rcases eq_or_ne n 1 with rfl | hn1; · exact (Real.exp_pos _).le.trans (hl1 x)
  nlinarith [hl2 n (by omega) x, show (2 : ℝ) ≤ n from Nat.ofNat_le_cast.mpr (by omega)]

private lemma tbaIter_props {d₁ : ℝ → ℝ} (hd₁_m : Measurable d₁) (hd₁_nn : ∀ x, 0 ≤ d₁ x) (k : ℕ) :
    (∀ n, Measurable (tbaIter d₁ k n)) ∧ (∀ x, Real.exp (-d₁ x) ≤ tbaIter d₁ k 1 x) ∧
      (∀ n : ℕ, 2 ≤ n → ∀ x, (n : ℝ) ^ 2 - 1 ≤ tbaIter d₁ k n x) ∧
      (∀ n x, tbaIter d₁ k n x ≤ tbaUpper n) ∧
      (∀ n x, tbaIter d₁ (k + 1) n x ≤ tbaIter d₁ k n x) := by
  have hlogU (r : ℕ) : Real.log (1 + tbaUpper r) = 2 * Real.log ((r : ℝ) + 1) := by
    rw [show 1 + tbaUpper r = ((r : ℝ) + 1) ^ 2 by
      dsimp only [tbaUpper]; split_ifs with hr <;> [subst hr; skip] <;> ring, Real.log_pow]; ring
  induction k with
  | zero =>
    refine ⟨fun _ ↦ measurable_const, fun x ↦ by
        simpa [tbaIter, tbaUpper] using
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hd₁_nn x))).trans (by norm_num),
      fun n hn _ ↦ by
        simp only [tbaIter, Function.iterate_zero_apply, tbaUpper, show n ≠ 0 by omega, ↓reduceIte]
        nlinarith [Nat.cast_nonneg (α := ℝ) n], fun _ _ ↦ le_rfl, fun n lam ↦ ?_⟩
    rw [tbaIter_succ, show tbaIter d₁ 0 = fun r _ ↦ tbaUpper r from rfl]
    by_cases hn0 : n = 0; · subst hn0; simp [tbaStep, tbaUpper]
    simp only [tbaStep, hn0, ↓reduceIte]; have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    rw [hlogU, hlogU, Nat.cast_sub hn1, Nat.cast_add, Nat.cast_one, sub_add_cancel,
      takahashiOp_const, takahashiOp_const]
    exact (Real.exp_le_exp.mpr (by
      rw [Real.log_mul (Nat.cast_pos.mpr hn1).ne' (by positivity)]
      split_ifs <;> linarith [hd₁_nn lam] :
      _ ≤ Real.log ((n : ℝ) * ((n : ℝ) + 1 + 1)))).trans_eq (by
      rw [Real.exp_log (by positivity)]; simp only [tbaUpper, hn0, ↓reduceIte]; ring)
  | succ k ih =>
    rcases ih with ⟨hm_k, hl1_k, hl2_k, hu_k, ha_k⟩
    have hnn_k := tba_nonneg (tbaIter_zero_left d₁ k) hl1_k hl2_k
    have hm_op r : Measurable (takahashiOp fun x ↦ Real.log (1 + tbaIter d₁ k r x)) :=
      (funext (takahashiOp_def _) : takahashiOp _ = _) ▸
        (((continuous_takahashiKernel.measurable.comp (measurable_fst.sub measurable_snd)).mul
          ((Real.measurable_log.comp ((hm_k r).const_add 1)).comp measurable_snd)
          ).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    have hm_s n : Measurable (tbaIter d₁ (k + 1) n) := by
      rw [show tbaIter d₁ (k + 1) n = fun lam ↦ tbaStep d₁ (tbaIter d₁ k) n lam from
        congrFun (tbaIter_succ d₁ k) n]
      by_cases hn0 : n = 0; · subst hn0; simpa only [tbaStep, ↓reduceIte] using measurable_const
      by_cases hn1 : n = 1
      · subst hn1; simp only [tbaStep, one_ne_zero, ↓reduceIte]
        exact Real.measurable_exp.comp ((hd₁_m.neg.add (hm_op 0)).add (hm_op 2))
      · simp only [tbaStep, hn0, hn1, ↓reduceIte, zero_add]
        exact Real.measurable_exp.comp ((hm_op (n - 1)).add (hm_op (n + 1)))
    have hl1_s x : Real.exp (-d₁ x) ≤ tbaIter d₁ (k + 1) 1 x := by
      rw [tbaIter_succ]; simp only [tbaStep, one_ne_zero, ↓reduceIte]
      have hGnn r : 0 ≤ takahashiOp (fun y ↦ Real.log (1 + tbaIter d₁ k r y)) x :=
        (takahashiOp_def _ _).symm ▸ integral_nonneg fun y ↦
          mul_nonneg (takahashiKernel_pos _).le (Real.log_nonneg (by linarith [hnn_k r y]))
      exact Real.exp_le_exp.mpr (by linarith [hGnn 0, hGnn 2])
    have hl2_s (n : ℕ) (hn : 2 ≤ n) lam : (n : ℝ) ^ 2 - 1 ≤ tbaIter d₁ (k + 1) n lam := by
      rw [tbaIter_succ]; simp only [tbaStep, show n ≠ 0 by omega, show n ≠ 1 by omega, ↓reduceIte,
        zero_add]
      have h2r : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
      have hlow r c (hc : 1 ≤ c) (hbd : ∀ x, c ^ 2 - 1 ≤ tbaIter d₁ k r x) :
          Real.log c ≤ takahashiOp (fun x ↦ Real.log (1 + tbaIter d₁ k r x)) lam :=
        (show Real.log c = takahashiOp (fun _ ↦ Real.log (1 + (c ^ 2 - 1))) lam by
          rw [add_sub_cancel, Real.log_pow, takahashiOp_const]; ring) ▸
          takahashiOp_log_mono measurable_const (hm_k r) (fun _ ↦ by nlinarith) hbd (hu_k r) lam
      exact (show (n : ℝ) ^ 2 - 1 = Real.exp (Real.log ((n : ℝ) - 1) + Real.log ((n : ℝ) + 1)) by
        rw [← Real.log_mul (by linarith) (by positivity), Real.exp_log (by nlinarith)]; ring) ▸
        Real.exp_le_exp.mpr (add_le_add (hlow (n - 1) ((n : ℝ) - 1) (by linarith) fun x ↦ by
          by_cases h2 : n = 2; · subst h2; norm_num; exact hnn_k 1 x
          simpa [Nat.cast_sub (by omega : 1 ≤ n)] using hl2_k (n - 1) (by omega) x)
        (hlow (n + 1) ((n : ℝ) + 1) (by linarith) fun x ↦ by
          simpa using hl2_k (n + 1) (by omega) x))
    refine ⟨hm_s, hl1_s, hl2_s, fun n x ↦ (ha_k n x).trans (hu_k n x), fun n lam ↦ ?_⟩
    conv_lhs => rw [tbaIter_succ]
    conv_rhs => rw [tbaIter_succ]
    by_cases hn0 : n = 0; · subst hn0; simp [tbaStep]
    simp only [tbaStep, hn0, ↓reduceIte]
    have hnn_s := tba_nonneg (tbaIter_zero_left d₁ (k + 1)) hl1_s hl2_s
    have hmo r := takahashiOp_log_mono (hm_s r) (hm_k r) (hnn_s r) (ha_k r) (hu_k r) lam
    exact Real.exp_le_exp.mpr (by linarith [hmo (n - 1), hmo (n + 1)])

private lemma tbaSol_props {d₁ : ℝ → ℝ} (hd₁_m : Measurable d₁) (hd₁_nn : ∀ x, 0 ≤ d₁ x) :
    (∀ lam, tbaSol d₁ 0 lam = 0) ∧ (∀ n, Measurable (tbaSol d₁ n)) ∧
      (∀ lam, Real.exp (-d₁ lam) ≤ tbaSol d₁ 1 lam) ∧
      (∀ n : ℕ, 2 ≤ n → ∀ lam, (n : ℝ) ^ 2 - 1 ≤ tbaSol d₁ n lam) ∧
      (∀ n lam, tbaSol d₁ n lam ≤ tbaUpper n) ∧ (∀ n : ℕ, 1 ≤ n → ∀ lam, 0 < tbaSol d₁ n lam) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ lam, Real.log (tbaSol d₁ n lam) = (if n = 1 then -d₁ lam else 0) +
        takahashiOp (fun x ↦ Real.log (1 + tbaSol d₁ (n - 1) x)) lam +
        takahashiOp (fun x ↦ Real.log (1 + tbaSol d₁ (n + 1) x)) lam) := by
  have hinv := tbaIter_props hd₁_m hd₁_nn
  have hnn_k k := tba_nonneg (tbaIter_zero_left d₁ k) (hinv k).2.1 (hinv k).2.2.1
  have hbdd n lam : BddBelow (Set.range fun k ↦ tbaIter d₁ k n lam) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact hnn_k k _ _⟩
  have htend n lam : Tendsto (fun k ↦ tbaIter d₁ k n lam) atTop (𝓝 (tbaSol d₁ n lam)) :=
    tendsto_atTop_ciInf (antitone_nat_of_succ_le fun k ↦ (hinv k).2.2.2.2 n lam) (hbdd n lam)
  have hG_lim r lam : Tendsto (fun k ↦ takahashiOp (fun x ↦ Real.log (1 + tbaIter d₁ k r x)) lam)
      atTop (𝓝 (takahashiOp (fun x ↦ Real.log (1 + tbaSol d₁ r x)) lam)) := by
    simp_rw [takahashiOp_def]
    exact MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun x ↦ takahashiKernel (lam - x) * Real.log (1 + tbaUpper r))
      (fun k ↦ ((continuous_takahashiKernel.measurable.comp (measurable_const.sub measurable_id)
        ).mul (Real.measurable_log.comp (((hinv k).1 r).const_add 1))).aestronglyMeasurable)
      ((integrable_takahashiKernel.comp_sub_left lam).mul_const _) (fun k ↦ .of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (takahashiKernel_pos _).le
          (Real.log_nonneg (by linarith [hnn_k k r x])))]
        exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith [hnn_k k r x])
          (by linarith [(hinv k).2.2.2.1 r x])) (takahashiKernel_pos _).le)
      (.of_forall fun x ↦ tendsto_const_nhds.mul ((Real.continuousAt_log (by
        have h0 : 0 ≤ tbaSol d₁ r x := le_ciInf fun k ↦ hnn_k k r x
        linarith)).tendsto.comp (tendsto_const_nhds.add (htend r x))))
  refine ⟨fun lam ↦ by simp [tbaSol, tbaIter_zero_left],
    fun n ↦ Measurable.iInf fun k ↦ (hinv k).1 n, fun lam ↦ le_ciInf fun k ↦ (hinv k).2.1 lam,
    fun n hn lam ↦ le_ciInf fun k ↦ (hinv k).2.2.1 n hn lam,
    fun n lam ↦ (ciInf_le (hbdd n lam) 0).trans ((hinv 0).2.2.2.1 n lam), fun n hn lam ↦ ?_,
    fun n hn lam ↦ ?_⟩
  · by_cases hn1 : n = 1
    · subst hn1; exact (Real.exp_pos _).trans_le (le_ciInf fun k ↦ (hinv k).2.1 lam)
    · have h2 : (n : ℝ) ^ 2 - 1 ≤ tbaSol d₁ n lam :=
        le_ciInf fun k ↦ (hinv k).2.2.1 n (by omega) lam
      nlinarith [show (2 : ℝ) ≤ n from Nat.ofNat_le_cast.mpr (by omega)]
  · have h2 := (Real.continuous_exp.continuousAt.tendsto.comp (((tendsto_const_nhds
      (x := if n = 1 then -d₁ lam else 0)).add (hG_lim (n - 1) lam)).add
      (hG_lim (n + 1) lam))).congr (f₂ := fun k ↦ tbaIter d₁ (k + 1) n lam) fun k ↦ by
        rw [tbaIter_succ]; simp [tbaStep, show n ≠ 0 by omega]
    rw [tendsto_nhds_unique ((htend n lam).comp (tendsto_add_atTop_nat 1)) h2, Real.log_exp]

private lemma tbaSol_anti {d₁ d₁' : ℝ → ℝ} (hd₁_m : Measurable d₁) (hd₁_nn : ∀ x, 0 ≤ d₁ x)
    (hd₁'_m : Measurable d₁') (hd₁'_nn : ∀ x, 0 ≤ d₁' x) (hle : ∀ x, d₁ x ≤ d₁' x)
    (n : ℕ) (lam : ℝ) : tbaSol d₁' n lam ≤ tbaSol d₁ n lam := by
  have hinv := tbaIter_props hd₁_m hd₁_nn; have hinv' := tbaIter_props hd₁'_m hd₁'_nn
  have hnn' k := tba_nonneg (tbaIter_zero_left d₁' k) (hinv' k).2.1 (hinv' k).2.2.1
  have hiter : ∀ k n x, tbaIter d₁' k n x ≤ tbaIter d₁ k n x := fun k ↦ by
    induction k with
    | zero => exact fun _ _ ↦ le_rfl
    | succ k ih =>
      intro n x; rw [tbaIter_succ, tbaIter_succ]
      by_cases hn0 : n = 0; · subst hn0; simp [tbaStep]
      simp only [tbaStep, hn0, ↓reduceIte]
      have hmo r := takahashiOp_log_mono ((hinv' k).1 r) ((hinv k).1 r) (hnn' k r) (ih r)
        ((hinv k).2.2.2.1 r) x
      exact Real.exp_le_exp.mpr (by split_ifs <;> linarith [hle x, hmo (n - 1), hmo (n + 1)])
  exact ciInf_mono ⟨0, by rintro _ ⟨k, rfl⟩; exact hnn' k n lam⟩ fun k ↦ hiter k n lam

/-- Unconditional existence of a strictly positive measurable solution to the Takahashi TBA
equations for every `0 ≤ m` and `0 < T`, constructed via monotone Picard iteration from the
`m = 0` upper profile `η₀(n) = (n + 1)² - 1`. -/
theorem exists_satisfiesTBA {m T : ℝ} (hm : 0 ≤ m) (hT : 0 < T) :
    ∃ η : ℕ → ℝ → ℝ, (∀ n : ℕ, 1 ≤ n → ∀ lam, 0 < η n lam) ∧
      (∀ n : ℕ, 2 ≤ n → ∀ lam, (n : ℝ) ^ 2 - 1 ≤ η n lam) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ lam, η n lam ≤ ((n : ℝ) + 1) ^ 2 - 1) ∧
      (∀ n : ℕ, Measurable (η n)) ∧ SatisfiesTBA m T η := by
  let d₁ : ℝ → ℝ := fun x ↦ (m / T) * Real.cosh (Real.pi * x)
  obtain ⟨h0, hmeas, _, hlow2, hup, hpos, heq⟩ := tbaSol_props
    ((Real.measurable_cosh.comp (measurable_id.const_mul Real.pi)).const_mul _)
    (fun x ↦ mul_nonneg (div_nonneg hm hT.le) (Real.cosh_pos _).le)
  exact ⟨tbaSol d₁, hpos, hlow2, fun n hn lam ↦ by
      simpa [tbaUpper, show n ≠ 0 by omega] using hup n lam, hmeas,
    (satisfiesTBA_iff m T (tbaSol d₁)).mpr ⟨h0, fun n hn lam ↦ by
      simpa [d₁, neg_mul] using heq n hn lam⟩⟩

private lemma arctan_le_self {u : ℝ} (hu : 0 ≤ u) : Real.arctan u ≤ u := by
  have hd t : HasDerivAt (fun s : ℝ ↦ s - Real.arctan s) (1 - 1 / (1 + t ^ 2)) t :=
    (hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)
  have h := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (continuous_iff_continuousAt.mpr fun s ↦ (hd s).continuousAt).continuousOn
    (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) (fun t _ ↦ by
      rw [(hd t).deriv, one_div]
      linarith [inv_le_one_of_one_le₀ (by nlinarith : (1 : ℝ) ≤ 1 + t ^ 2)]) (le_refl 0) hu hu
  dsimp only at h; simp only [Real.arctan_zero, sub_zero] at h; linarith

private lemma antitoneOn_arctan_div_self : AntitoneOn (fun t : ℝ ↦ Real.arctan t / t) (Ioi 0) := by
  have hd1 t : HasDerivAt (fun s : ℝ ↦ Real.arctan s - s / (1 + s ^ 2))
      (2 * t ^ 2 / (1 + t ^ 2) ^ 2) t := by
    have hp : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    refine ((Real.hasDerivAt_arctan t).sub ((hasDerivAt_id t).div
      ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).pow 2)) hp)).congr_deriv ?_
    dsimp only [Pi.add_apply, Pi.pow_apply, id_eq]; field_simp [hp]; ring
  have haux t (ht : 0 ≤ t) : t / (1 + t ^ 2) ≤ Real.arctan t := by
    have h := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun s ↦ (hd1 s).continuousAt).continuousOn
      (fun s _ ↦ (hd1 s).differentiableAt.differentiableWithinAt)
      (fun s _ ↦ by rw [(hd1 s).deriv]; positivity) (le_refl 0) ht ht
    dsimp only at h; simp only [Real.arctan_zero, zero_div, sub_zero] at h; linarith
  have hd2 t (ht : 0 < t) : HasDerivAt (fun s : ℝ ↦ Real.arctan s / s)
      ((t / (1 + t ^ 2) - Real.arctan t) / t ^ 2) t :=
    ((Real.hasDerivAt_arctan t).div (hasDerivAt_id t) ht.ne').congr_deriv
      (by dsimp only [id_eq]; field_simp [ht.ne', (by positivity : (1 + t ^ 2 : ℝ) ≠ 0)])
  exact antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (Real.continuous_arctan.continuousOn.div continuousOn_id fun _ ht ↦ ht.ne')
    (fun t ht ↦ (hd2 t (by simpa [interior_Ioi] using ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      have ht' : (0 : ℝ) < t := by simpa [interior_Ioi] using ht
      rw [(hd2 t ht').deriv]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [haux t ht'.le]) (sq_nonneg t)

private lemma discrete_subharmonic_eq_zero {M : ℕ → ℝ} (h0 : M 0 = 0) (hnn : ∀ n, 0 ≤ M n)
    (hsub : ∀ n, 1 ≤ n → 2 * M n ≤ M (n - 1) + M (n + 1))
    (hlim : Tendsto (fun n : ℕ ↦ M n / (n : ℝ)) atTop (𝓝 0)) (n : ℕ) : M n = 0 := by
  have hstep : ∀ k : ℕ, M k ≤ (k : ℝ) * (M (k + 1) - M k) := fun k ↦ by
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      have hs := hsub (k + 1) (by omega); simp only [Nat.add_sub_cancel] at hs
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; push_cast; nlinarith
  have hmono a b (ha : 1 ≤ a) (hab : a ≤ b) : M a / (a : ℝ) ≤ M b / (b : ℝ) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp
    | succ d ih =>
      refine (ih (by omega)).trans ?_
      rw [← add_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      have := hstep (a + d); push_cast at *; nlinarith
  rcases eq_or_ne n 0 with rfl | hn0; · exact h0
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  have hle0 := ge_of_tendsto hlim (eventually_atTop.mpr ⟨n, fun k hk ↦ hmono n k hn1 hk⟩)
  linarith [hnn n, (div_nonpos_iff.mp hle0).elim
    (fun h ↦ by linarith [Nat.cast_pos (α := ℝ).mpr hn1]) (fun h ↦ h.1)]

private lemma tendsto_tsum_min_div_nat_zero {a : ℕ → ℝ} (ha_nn : ∀ m, 0 ≤ a m)
    (ha_sum : Summable a) :
    Tendsto (fun n : ℕ ↦ (∑' m : ℕ, min (n : ℝ) (m : ℝ) * a m) / (n : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp ha_sum.hasSum.tendsto_sum_nat (ε / 2) (half_pos hε)
  have htail : ∑' m : ℕ, a (m + K) < ε / 2 := by
    have := ha_sum.sum_add_tsum_nat_add K; have hdist := hK K le_rfl
    rw [Real.dist_eq, abs_lt] at hdist; linarith
  let S : ℝ := ∑ m ∈ Finset.range K, (m : ℝ) * a m
  refine ⟨max 1 (Nat.ceil (2 * S / ε) + 1), fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr ((le_max_left _ _).trans hn)
  have hSn : S / (n : ℝ) < ε / 2 := by
    have hceil : 2 * S / ε < (n : ℝ) := (Nat.le_ceil _).trans_lt
      (by exact_mod_cast (lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans hn)))
    rw [div_lt_iff₀ hn_pos]; linarith [(div_lt_iff₀ hε).mp hceil]
  have hf_sum : Summable (fun m : ℕ ↦ min (n : ℝ) (m : ℝ) * a m) :=
    (ha_sum.mul_left (n : ℝ)).of_nonneg_of_le
      (fun m ↦ mul_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (ha_nn m))
      fun m ↦ mul_le_mul_of_nonneg_right (min_le_left _ _) (ha_nn m)
  have hle : (∑' m : ℕ, min (n : ℝ) (m : ℝ) * a m) / (n : ℝ) ≤
      S / (n : ℝ) + ∑' m : ℕ, a (m + K) := by
    rw [← hf_sum.sum_add_tsum_nat_add K, add_div]
    refine add_le_add (div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ ↦
      mul_le_mul_of_nonneg_right (min_le_right _ _) (ha_nn m)) hn_pos.le)
      ((div_le_iff₀ hn_pos).mpr ?_)
    rw [mul_comm, ← tsum_mul_left]
    exact (hf_sum.comp_injective (add_left_injective K)).tsum_le_tsum
      (fun m ↦ mul_le_mul_of_nonneg_right (min_le_left _ _) (ha_nn (m + K)))
      ((ha_sum.comp_injective (add_left_injective K)).mul_left (n : ℝ))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (tsum_nonneg fun m ↦
    mul_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (ha_nn m)) hn_pos.le)]; linarith

/-- Genuine physical joint-hypothesis non-vacuity witness for
`satisfiesTBA_of_satisfiesPreTBA_drivingTerm`: for `m = 1 > 0`, `T = 1 > 0`, `H = 0`, and
`D b = exp (π * b) / 4`, the finite-cutoff Picard solutions `η b` satisfy `SatisfiesPreTBA` with
the exact physical driving term `g b n lam = 2 * n * H - drivingTerm n (D b) b (2 * π) lam` in
the `L^∞_x ℓ^1_k` class, converge monotonically to `ηLim`, and satisfy `SatisfiesTBA 1 1 ηLim`. -/
theorem satisfiesTBA_of_satisfiesPreTBA_drivingTerm_witness :
    ∃ (m T H : ℝ) (D : ℝ → ℝ) (η : ℝ → ℕ → ℝ → ℝ) (ηLim : ℕ → ℝ → ℝ) (C : ℝ → ℕ → ℝ),
      0 < m ∧ 0 < T ∧
      Tendsto (fun b : ℝ ↦ 4 * D b * Real.exp (-(Real.pi * b))) atTop (𝓝 m) ∧
      (∀ lam : ℝ, ηLim 0 lam = 0) ∧ (∀ n, 1 ≤ n → ∀ lam : ℝ, 0 < ηLim n lam) ∧
      (∀ᶠ b : ℝ in atTop, ∀ lam : ℝ, η b 0 lam = 0) ∧
      (∀ᶠ b : ℝ in atTop, ∀ n, 1 ≤ n → ∀ lam : ℝ, 0 < η b n lam) ∧
      (∀ᶠ b : ℝ in atTop, SatisfiesPreTBA T
        (fun n lam ↦ 2 * (n : ℝ) * H - drivingTerm n (D b) b (2 * Real.pi) lam) (η b)) ∧
      (∀ᶠ b : ℝ in atTop, ∀ k, 1 ≤ k →
        AEStronglyMeasurable (fun x : ℝ ↦ Real.log (1 + (η b k x)⁻¹)) volume) ∧
      (∀ᶠ b : ℝ in atTop, Summable (fun k : ℕ ↦ if k = 0 then 0 else C b k)) ∧
      (∀ᶠ b : ℝ in atTop, ∀ k, 1 ≤ k → ∀ x : ℝ, ‖Real.log (1 + (η b k x)⁻¹)‖ ≤ C b k) ∧
      (∀ n, 1 ≤ n → ∀ lam : ℝ, Tendsto (fun b : ℝ ↦ η b n lam) atTop (𝓝 (ηLim n lam))) ∧
      (∀ n, 1 ≤ n → ∀ lam : ℝ,
        Tendsto (fun b : ℝ ↦ takahashiOp (fun x ↦ Real.log (1 + η b n x)) lam) atTop
          (𝓝 (takahashiOp (fun x ↦ Real.log (1 + ηLim n x)) lam))) ∧
      SatisfiesTBA m T ηLim := by
  let D : ℝ → ℝ := fun b ↦ Real.exp (Real.pi * b) / 4
  let d₁_cut : ℝ → ℝ → ℝ := fun b lam ↦ 2 * D b *
    (Real.arctan (Real.exp (Real.pi * (lam - b))) + Real.arctan (Real.exp (-Real.pi * (lam + b))))
  let η : ℝ → ℕ → ℝ → ℝ := fun b ↦ tbaSol (d₁_cut b)
  let C : ℝ → ℕ → ℝ := fun b k ↦
    if k = 1 then Real.log (1 + Real.exp (2 * Real.pi * D b)) else 2 / (k : ℝ) ^ 2
  let d_lim : ℝ → ℝ := fun x ↦ Real.cosh (Real.pi * x)
  have hD_pos (b : ℝ) : 0 < D b := by positivity
  have hD : Tendsto (fun b : ℝ ↦ 4 * D b * Real.exp (-(Real.pi * b))) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun b ↦ by
      dsimp only [D]; rw [show 4 * (Real.exp (Real.pi * b) / 4) * Real.exp (-(Real.pi * b)) =
        Real.exp (Real.pi * b) * Real.exp (-(Real.pi * b)) by ring, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero]
  have hd_m (b : ℝ) : Measurable (d₁_cut b) := by dsimp only [d₁_cut]; fun_prop
  have hd_nn b lam : 0 ≤ d₁_cut b lam := mul_nonneg (by positivity) (add_nonneg
    (Real.arctan_nonneg.mpr (Real.exp_pos _).le) (Real.arctan_nonneg.mpr (Real.exp_pos _).le))
  have hd_le_bd b lam : d₁_cut b lam ≤ 2 * Real.pi * D b := by
    dsimp only [d₁_cut]; nlinarith [hD_pos b,
      Real.arctan_lt_pi_div_two (Real.exp (Real.pi * (lam - b))),
      Real.arctan_lt_pi_div_two (Real.exp (-Real.pi * (lam + b)))]
  have he1 b lam : Real.exp (Real.pi * b) * Real.exp (Real.pi * (lam - b)) =
      Real.exp (Real.pi * lam) := by rw [← Real.exp_add]; congr 1; ring
  have he2 b lam : Real.exp (Real.pi * b) * Real.exp (-Real.pi * (lam + b)) =
      Real.exp (-(Real.pi * lam)) := by rw [← Real.exp_add]; congr 1; ring
  have hd_le_cosh b lam : d₁_cut b lam ≤ d_lim lam := by
    dsimp only [d₁_cut, d_lim, D]; rw [Real.cosh_eq]
    have hmul := mul_le_mul_of_nonneg_left (add_le_add
      (arctan_le_self (Real.exp_pos (Real.pi * (lam - b))).le)
      (arctan_le_self (Real.exp_pos (-Real.pi * (lam + b))).le))
      (by positivity : (0 : ℝ) ≤ 2 * (Real.exp (Real.pi * b) / 4))
    linarith [show Real.exp (Real.pi * b) * (Real.exp (Real.pi * (lam - b)) +
      Real.exp (-Real.pi * (lam + b))) = Real.exp (Real.pi * lam) + Real.exp (-(Real.pi * lam)) by
      rw [mul_add, he1, he2]]
  have hd_mono lam : Monotone (fun b : ℝ ↦ d₁_cut b lam) := fun b₁ b₂ hle ↦ by
    have hrew b : d₁_cut b lam = (1 / 2) *
        (Real.exp (Real.pi * lam) *
          (Real.arctan (Real.exp (Real.pi * (lam - b))) / Real.exp (Real.pi * (lam - b))) +
         Real.exp (-(Real.pi * lam)) *
          (Real.arctan (Real.exp (-Real.pi * (lam + b))) / Real.exp (-Real.pi * (lam + b)))) := by
      dsimp only [d₁_cut, D]; field_simp [(Real.exp_pos _).ne', (Real.exp_pos _).ne']
      rw [← he1 b lam, ← he2 b lam]; ring
    dsimp only; rw [hrew b₁, hrew b₂]
    have h1 := antitoneOn_arctan_div_self (Real.exp_pos (Real.pi * (lam - b₂)))
      (Real.exp_pos (Real.pi * (lam - b₁))) (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos]))
    have h2 := antitoneOn_arctan_div_self (Real.exp_pos (-Real.pi * (lam + b₂)))
      (Real.exp_pos (-Real.pi * (lam + b₁))) (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos]))
    nlinarith [(Real.exp_pos (Real.pi * lam)).le, (Real.exp_pos (-(Real.pi * lam))).le]
  have hprops b := tbaSol_props (hd_m b) (hd_nn b)
  have hR_meas_all b k (_ : 1 ≤ k) :
      AEStronglyMeasurable (fun x : ℝ ↦ Real.log (1 + (η b k x)⁻¹)) volume :=
    (Real.measurable_log.comp (((hprops b).2.1 k).inv.const_add 1)).aestronglyMeasurable
  have hC_sum_all b : Summable (fun k : ℕ ↦ if k = 0 then 0 else C b k) :=
    ((hasSum_ite_eq 1 (C b 1)).summable.add
      ((Real.summable_nat_pow_inv.mpr one_lt_two).mul_left 2)).of_nonneg_of_le (fun k ↦ by
        by_cases hk0 : k = 0; · simp [hk0]
        by_cases hk1 : k = 1
        · subst hk1; simp only [one_ne_zero, ↓reduceIte, C]
          exact Real.log_nonneg (by linarith [Real.exp_pos (2 * Real.pi * D b)])
        · simp only [hk0, hk1, ↓reduceIte, C]; positivity) fun k ↦ by
      by_cases hk0 : k = 0; · simp [hk0]
      by_cases hk1 : k = 1; · subst hk1; simp [C]
      simp only [hk0, hk1, ↓reduceIte, zero_add, C, div_eq_mul_inv]; exact le_rfl
  have hR_bdd_all b k (hk : 1 ≤ k) x : ‖Real.log (1 + (η b k x)⁻¹)‖ ≤ C b k := by
    have hpos := (hprops b).2.2.2.2.2.1 k hk x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith [inv_pos.mpr hpos]))]
    by_cases hk1 : k = 1
    · subst hk1; simp only [C, ↓reduceIte]
      have hinv : (η b 1 x)⁻¹ ≤ Real.exp (2 * Real.pi * D b) :=
        (inv_anti₀ (Real.exp_pos _) ((Real.exp_le_exp.mpr (neg_le_neg (hd_le_bd b x))).trans
          ((hprops b).2.2.1 x))).trans_eq (by rw [← Real.exp_neg, neg_neg])
      exact Real.log_le_log (by linarith [inv_pos.mpr hpos]) (by linarith)
    · simp only [C, hk1, ↓reduceIte]
      have hk2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr (by omega)
      linarith [Real.log_le_sub_one_of_pos (by linarith [inv_pos.mpr hpos] : 0 < 1 + (η b k x)⁻¹),
        (inv_anti₀ (by positivity) (by nlinarith [(hprops b).2.2.2.1 k (by omega) x] :
          (k : ℝ) ^ 2 / 2 ≤ η b k x)).trans_eq (inv_div _ _)]
  have hPre_all b : SatisfiesPreTBA 1
      (fun n lam ↦ 2 * (n : ℝ) * 0 - drivingTerm n (D b) b (2 * Real.pi) lam) (η b) := by
    let g : ℕ → ℝ → ℝ := fun n lam ↦ 2 * (n : ℝ) * 0 - drivingTerm n (D b) b (2 * Real.pi) lam
    let R : ℕ → ℝ → ℝ := fun m x ↦ Real.log (1 + (η b m x)⁻¹)
    let h : ℕ → ℝ → ℝ := fun n lam ↦ if n = 0 then 0 else
      Real.log (1 + η b n lam) - g n lam - ∑' m : ℕ, if m = 0 then 0 else takahashiOpA n m (R m) lam
    obtain ⟨hsumm, hmeasA, hIntA, hOpA, hSubA⟩ :=
      takahashiOpA_tsum_bdd_props (hR_meas_all b) (hC_sum_all b) (hR_bdd_all b)
    have hC_nn k : 0 ≤ (if k = 0 then 0 else C b k) := by
      by_cases hk0 : k = 0; · simp [hk0]
      simp only [hk0, ↓reduceIte]
      exact (norm_nonneg (R k 0)).trans (hR_bdd_all b k (Nat.one_le_iff_ne_zero.mpr hk0) 0)
    let B : ℕ → ℝ := fun n ↦ 2 * Real.log ((n : ℝ) + 1) + 4 * Real.pi * D b +
      2 * ∑' m : ℕ, min (n : ℝ) (m : ℝ) * (if m = 0 then 0 else C b m)
    have h_abs_le n lam : |h n lam| ≤ B n := by
      by_cases hn0 : n = 0
      · subst hn0; simp only [h, ↓reduceIte, abs_zero, B, Nat.cast_zero, zero_add, Real.log_one,
          mul_zero]
        have hts0 : 0 ≤ ∑' m : ℕ, min (0 : ℝ) (m : ℝ) * (if m = 0 then 0 else C b m) :=
          tsum_nonneg fun m ↦ mul_nonneg (le_min le_rfl (Nat.cast_nonneg _)) (hC_nn m)
        linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) Real.pi_pos.le) (hD_pos b).le]
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0; simp only [h, hn0, ↓reduceIte]
        have hlog_bd : |Real.log (1 + η b n lam)| ≤ 2 * Real.log ((n : ℝ) + 1) := by
          have hp := (hprops b).2.2.2.2.2.1 n hn1 lam
          have hu : η b n lam ≤ ((n : ℝ) + 1) ^ 2 - 1 := by
            simpa [tbaUpper, hn0] using (hprops b).2.2.2.2.1 n lam
          rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
          exact (Real.log_le_log (by linarith) (by linarith : 1 + η b n lam ≤ ((n : ℝ) + 1) ^ 2)
            ).trans_eq (by rw [Real.log_pow]; ring)
        have hg_bd : |g n lam| ≤ 4 * Real.pi * D b := by
          dsimp only [g]; rw [mul_zero, zero_sub, abs_neg, drivingTerm_def, abs_mul,
            abs_of_pos (hD_pos b)]
          nlinarith [hD_pos b,
            abs_add_le (phaseShift n (b - lam) + phaseShift n (lam + b)) (2 * Real.pi),
            abs_add_le (phaseShift n (b - lam)) (phaseShift n (lam + b)),
            abs_of_pos (mul_pos two_pos Real.pi_pos),
            phaseShift_abs_le n (b - lam), phaseShift_abs_le n (lam + b)]
        have hts_bd : |∑' m : ℕ, if m = 0 then 0 else takahashiOpA n m (R m) lam| ≤
            2 * ∑' m : ℕ, min (n : ℝ) (m : ℝ) * (if m = 0 then 0 else C b m) := by
          rw [← Real.norm_eq_abs, ← tsum_mul_left]
          exact (norm_tsum_le_tsum_norm (hsumm n lam).norm).trans ((hsumm n lam).norm.tsum_le_tsum
            (fun m ↦ by
              linarith [takahashiOpA_term_norm_le_bdd n (hR_meas_all b) (hR_bdd_all b) m lam])
            (((hC_sum_all b).mul_left (2 * (n : ℝ))).of_nonneg_of_le
              (fun m ↦ mul_nonneg zero_le_two
                (mul_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hC_nn m)))
              fun m ↦ by nlinarith [min_le_left (n : ℝ) (m : ℝ), hC_nn m]))
        dsimp only [B]
        linarith [abs_sub (Real.log (1 + η b n lam) - g n lam)
            (∑' m : ℕ, if m = 0 then 0 else takahashiOpA n m (R m) lam),
          abs_sub (Real.log (1 + η b n lam)) (g n lam)]
    have h_meas k : AEStronglyMeasurable (h k) volume := by
      by_cases hk0 : k = 0; · subst hk0; simp only [h, ↓reduceIte]; exact aestronglyMeasurable_const
      simp only [h, hk0, ↓reduceIte]
      have hg_c : Continuous (g k) :=
        (show g k = fun x ↦ -drivingTerm k (D b) b (2 * Real.pi) x from funext fun _ ↦ by simp [g])
          ▸ (continuous_drivingTerm k (D b) b (2 * Real.pi)).neg
      exact ((Real.measurable_log.comp (((hprops b).2.1 k).const_add 1)).aestronglyMeasurable.sub
        hg_c.aestronglyMeasurable).sub (hmeasA k)
    have hG_split k (hk : 1 ≤ k) lam : takahashiOp (h k) lam =
        takahashiOp (fun x ↦ Real.log (1 + η b k x)) lam - takahashiOp (g k) lam -
          ∑' m : ℕ, if m = 0 then 0 else takahashiOp (takahashiOpA k m (R m)) lam := by
      have hi_log : Integrable (fun x ↦ takahashiKernel (lam - x) * Real.log (1 + η b k x)) :=
        integrable_takahashiKernel_mul_bdd (C := Real.log (1 + tbaUpper k))
          (show AEStronglyMeasurable (fun x ↦ Real.log (1 + η b k x)) volume from
            (Real.measurable_log.comp (((hprops b).2.1 k).const_add 1)).aestronglyMeasurable)
          (fun x ↦ by
            have hp := (hprops b).2.2.2.2.2.1 k hk x
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith))]
            exact Real.log_le_log (by linarith) (by linarith [(hprops b).2.2.2.2.1 k x])) lam
      have hi_g : Integrable (fun x ↦ takahashiKernel (lam - x) * g k x) :=
        (integrable_takahashiKernel_mul_drivingTerm k (D b) b (2 * Real.pi) lam).neg.congr
          (.of_forall fun _ ↦ by dsimp [g]; ring)
      have hi_lg : Integrable (fun x ↦ takahashiKernel (lam - x) * Real.log (1 + η b k x) -
          takahashiKernel (lam - x) * g k x) := hi_log.sub hi_g
      rw [takahashiOp_def, show (fun x ↦ takahashiKernel (lam - x) * h k x) =
          fun x ↦ (takahashiKernel (lam - x) * Real.log (1 + η b k x) -
            takahashiKernel (lam - x) * g k x) - takahashiKernel (lam - x) *
            ∑' m : ℕ, if m = 0 then 0 else takahashiOpA k m (R m) x from funext fun _ ↦ by
          simp only [h, show k ≠ 0 by omega, ↓reduceIte]; ring,
        integral_sub hi_lg (hIntA k lam), integral_sub hi_log hi_g,
        ← takahashiOp_def, ← takahashiOp_def, ← takahashiOp_def, hOpA k lam]
    have h_harm n (hn : 1 ≤ n) lam :
        h n lam = takahashiOp (h (n - 1)) lam + takahashiOp (h (n + 1)) lam := by
      have hsub := hSubA n hn lam; have heq := (hprops b).2.2.2.2.2.2 n hn lam
      have hp1 := hG_split (n + 1) (by omega) lam
      have hlog_eq : Real.log (1 + η b n lam) = Real.log (η b n lam) + R n lam := by
        have hη : 0 < η b n lam := (hprops b).2.2.2.2.2.1 n hn lam
        rw [show 1 + η b n lam = η b n lam * (1 + (η b n lam)⁻¹) by field_simp [hη.ne']; ring,
          Real.log_mul hη.ne' (by positivity)]
      have hg_neg k : takahashiOp (g k) lam =
          -takahashiOp (drivingTerm k (D b) b (2 * Real.pi)) lam := by
        dsimp only [g]; simp_rw [mul_zero, zero_sub, takahashiOp_def, mul_neg, integral_neg]
      have hhn : h n lam = Real.log (1 + η b n lam) - g n lam -
          ∑' m : ℕ, if m = 0 then 0 else takahashiOpA n m (R m) lam := by
        simp only [h, show n ≠ 0 by omega, ↓reduceIte]
      by_cases hn1 : n = 1
      · subst hn1
        have hg1 : g 1 lam - takahashiOp (g 2) lam = -d₁_cut b lam := by
          rw [hg_neg 2]; dsimp only [g, d₁_cut]
          linear_combination -(drivingTerm_one_sub_takahashiOp_two_at_two_pi (D b) b lam)
        have hts0 : (∑' r : ℕ, if r = 0 then 0 else
            takahashiOp (takahashiOpA 0 r (R r)) lam) = 0 := by
          simp [takahashiOpA_zero_left, takahashiOp_def]
        have hh0 : takahashiOp (h 0) lam = 0 := by simp [h, takahashiOp_def]
        have hη0G : takahashiOp (fun x ↦ Real.log (1 + η b 0 x)) lam = 0 := by
          dsimp only [η]; simp [takahashiOp_def, (hprops b).1]
        simp only [Nat.sub_self, Nat.reduceAdd, ↓reduceIte] at hsub heq hp1 hhn ⊢
        change Real.log (η b 1 lam) = -d₁_cut b lam +
          takahashiOp (fun x ↦ Real.log (1 + η b 0 x)) lam +
          takahashiOp (fun x ↦ Real.log (1 + η b 2 x)) lam at heq; linarith
      · have hm1 := hG_split (n - 1) (by omega) lam
        have hgn : g n lam - (takahashiOp (g (n - 1)) lam + takahashiOp (g (n + 1)) lam) = 0 := by
          rw [hg_neg (n - 1), hg_neg (n + 1)]; dsimp only [g]
          linear_combination -(drivingTerm_tridiag_cancel (by omega : 2 ≤
            n) (D b) b (2 * Real.pi) lam)
        simp only [hn1, ↓reduceIte, zero_add] at heq
        change Real.log (η b n lam) = takahashiOp (fun x ↦ Real.log (1 + η b (n - 1) x)) lam +
          takahashiOp (fun x ↦ Real.log (1 + η b (n + 1) x)) lam at heq; linarith
    let M : ℕ → ℝ := fun n ↦ sSup (Set.range fun lam : ℝ ↦ |h n lam|)
    have hM_le n lam : |h n lam| ≤ M n :=
      le_csSup ⟨B n, by rintro _ ⟨x, rfl⟩; exact h_abs_le n x⟩ ⟨lam, rfl⟩
    have hM_nn n : 0 ≤ M n := (abs_nonneg (h n 0)).trans (hM_le n 0)
    have hM0 : M 0 = 0 := by
      have : Set.range (fun lam : ℝ ↦ |h 0 lam|) = {0} := by ext y; simp [h]
      simp [M, this]
    have hM_sub n (hn : 1 ≤ n) : 2 * M n ≤ M (n - 1) + M (n + 1) := by
      have hG_bd k lam : |takahashiOp (h k) lam| ≤ M k / 2 := by
        simpa [Real.norm_eq_abs] using takahashiOp_norm_le_half (h_meas k)
          (fun x ↦ by rw [Real.norm_eq_abs]; exact hM_le k x) lam
      linarith [csSup_le (Set.range_nonempty _) (by
        rintro _ ⟨lam, rfl⟩; dsimp only; rw [h_harm n hn lam]
        linarith [abs_add_le (takahashiOp (h (n - 1)) lam) (takahashiOp (h (n + 1)) lam),
          hG_bd (n - 1) lam, hG_bd (n + 1) lam] :
        ∀ y ∈ Set.range fun lam : ℝ ↦ |h n lam|, y ≤ (M (n - 1) + M (n + 1)) / 2)]
    have hM_lim : Tendsto (fun n : ℕ ↦ M n / (n : ℝ)) atTop (𝓝 0) := by
      have hlog_lim : Tendsto (fun n : ℕ ↦ 2 * Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
        have h1 := ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).const_mul 2
        rw [mul_zero] at h1
        exact h1.congr fun n ↦ by
          dsimp only [Function.comp_def]
          rw [pow_one, one_mul, add_neg_cancel_right, mul_div_assoc]
      have hB_lim : Tendsto (fun n : ℕ ↦ B n / (n : ℝ)) atTop (𝓝 0) := by
        simpa only [B, add_div, mul_div_assoc, zero_add, mul_zero] using (hlog_lim.add
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
            Tendsto (fun n : ℕ ↦ 4 * Real.pi * D b / (n : ℝ)) atTop (𝓝 0))).add
          ((tendsto_tsum_min_div_nat_zero hC_nn (hC_sum_all b)).const_mul 2)
      exact squeeze_zero (fun n ↦ div_nonneg (hM_nn n) (Nat.cast_nonneg n))
        (fun n ↦ div_le_div_of_nonneg_right (csSup_le (Set.range_nonempty _)
          (by rintro _ ⟨lam, rfl⟩; exact h_abs_le n lam)) (Nat.cast_nonneg n)) hB_lim
    rw [satisfiesPreTBA_iff]; intro n hn lam
    have hh0 : h n lam = 0 := abs_eq_zero.mp (le_antisymm
      ((hM_le n lam).trans_eq (discrete_subharmonic_eq_zero hM0 hM_nn hM_sub hM_lim n))
      (abs_nonneg _))
    simp only [h, show n ≠ 0 by omega, ↓reduceIte] at hh0; rw [div_one]; linarith
  have hd_lim_m : Measurable d_lim := Real.measurable_cosh.comp (measurable_id.const_mul Real.pi)
  have hd_lim_nn x : 0 ≤ d_lim x := (Real.cosh_pos _).le
  let ηLim : ℕ → ℝ → ℝ := fun n lam ↦ ⨅ b : ℝ, η b n lam
  have hη_ge_lim b n lam : tbaSol d_lim n lam ≤ η b n lam :=
    tbaSol_anti (hd_m b) (hd_nn b) hd_lim_m hd_lim_nn (hd_le_cosh b) n lam
  have hη_lim n (_ : 1 ≤ n) lam : Tendsto (fun b : ℝ ↦ η b n lam) atTop (𝓝 (ηLim n lam)) :=
    tendsto_atTop_ciInf (fun b₁ b₂ hle ↦ tbaSol_anti (hd_m b₁) (hd_nn b₁) (hd_m b₂) (hd_nn b₂)
      (fun x ↦ hd_mono x hle) n lam)
      ⟨tbaSol d_lim n lam, by rintro _ ⟨b, rfl⟩; exact hη_ge_lim b n lam⟩
  have hηLim0 lam : ηLim 0 lam = 0 := by dsimp only [ηLim, η]; simp [(hprops _).1]
  have hηLim_pos n (hn : 1 ≤ n) lam : 0 < ηLim n lam :=
    ((tbaSol_props hd_lim_m hd_lim_nn).2.2.2.2.2.1 n hn lam).trans_le
      (le_ciInf fun b ↦ hη_ge_lim b n lam)
  have hG_lim n (hn : 1 ≤ n) lam :
      Tendsto (fun b : ℝ ↦ takahashiOp (fun x ↦ Real.log (1 + η b n x)) lam) atTop
        (𝓝 (takahashiOp (fun x ↦ Real.log (1 + ηLim n x)) lam)) := by
    simp_rw [takahashiOp_def]
    exact MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ takahashiKernel (lam - x) * Real.log (1 + tbaUpper n))
      (.of_forall fun b ↦ ((continuous_takahashiKernel.measurable.comp
        (measurable_const.sub measurable_id)).mul
        (Real.measurable_log.comp (((hprops b).2.1 n).const_add 1))).aestronglyMeasurable)
      (.of_forall fun b ↦ .of_forall fun x ↦ by
        have hp := (hprops b).2.2.2.2.2.1 n hn x
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (takahashiKernel_pos _).le
          (Real.log_nonneg (by linarith)))]
        exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith)
          (by linarith [(hprops b).2.2.2.2.1 n x])) (takahashiKernel_pos _).le)
      ((integrable_takahashiKernel.comp_sub_left lam).mul_const _)
      (.of_forall fun x ↦ tendsto_const_nhds.mul ((Real.continuousAt_log
        (by linarith [hηLim_pos n hn x])).tendsto.comp (tendsto_const_nhds.add (hη_lim n hn x))))
  exact ⟨1, 1, 0, D, η, ηLim, C, zero_lt_one, zero_lt_one, hD, hηLim0, hηLim_pos,
    .of_forall fun b ↦ (hprops b).1, .of_forall fun b ↦ (hprops b).2.2.2.2.2.1,
    .of_forall hPre_all, .of_forall hR_meas_all, .of_forall hC_sum_all, .of_forall hR_bdd_all,
    hη_lim, hG_lim, satisfiesTBA_of_satisfiesPreTBA_drivingTerm (H := 0) hD hηLim0 hηLim_pos
      (.of_forall fun b ↦ (hprops b).1) (.of_forall fun b ↦ (hprops b).2.2.2.2.2.1)
      (.of_forall hPre_all) (.of_forall hR_meas_all) (.of_forall hC_sum_all)
      (.of_forall hR_bdd_all) hη_lim hG_lim⟩

/-- Physical joint-hypothesis non-vacuity witness for `satisfiesTBA_of_satisfiesPreTBA` in the
`L^∞_x ℓ^1_k` class, obtained as a direct specialization of
`satisfiesTBA_of_satisfiesPreTBA_drivingTerm_witness`. -/
theorem satisfiesTBA_of_satisfiesPreTBA_witness :
    ∃ (m T : ℝ) (g η : ℝ → ℕ → ℝ → ℝ) (ηLim : ℕ → ℝ → ℝ) (C : ℝ → ℕ → ℝ),
      0 < m ∧ 0 < T ∧ (∀ lam : ℝ, ηLim 0 lam = 0) ∧
      (∀ n, 1 ≤ n → ∀ lam : ℝ, 0 < ηLim n lam) ∧
      (∀ᶠ b : ℝ in atTop, ∀ lam : ℝ, η b 0 lam = 0) ∧
      (∀ᶠ b : ℝ in atTop, ∀ n, 1 ≤ n → ∀ lam : ℝ, 0 < η b n lam) ∧
      (∀ᶠ b : ℝ in atTop, SatisfiesPreTBA T (g b) (η b)) ∧
      (∀ᶠ b : ℝ in atTop, ∀ k lam, 1 ≤ k →
        Integrable (fun x : ℝ ↦ takahashiKernel (lam - x) * g b k x)) ∧
      (∀ᶠ b : ℝ in atTop, ∀ k, 1 ≤ k →
        AEStronglyMeasurable (fun x : ℝ ↦ Real.log (1 + (η b k x)⁻¹)) volume) ∧
      (∀ᶠ b : ℝ in atTop, Summable (fun k : ℕ ↦ if k = 0 then 0 else C b k)) ∧
      (∀ᶠ b : ℝ in atTop, ∀ k, 1 ≤ k → ∀ x : ℝ, ‖Real.log (1 + (η b k x)⁻¹)‖ ≤ C b k) ∧
      (∀ lam : ℝ, Tendsto (fun b : ℝ ↦ g b 1 lam - takahashiOp (g b 2) lam) atTop
          (𝓝 (-m * Real.cosh (Real.pi * lam)))) ∧
      (∀ n, 2 ≤ n → ∀ lam : ℝ, Tendsto (fun b : ℝ ↦
        g b n lam - (takahashiOp (g b (n - 1)) lam + takahashiOp (g b (n + 1)) lam))
        atTop (𝓝 0)) ∧
      (∀ n, 1 ≤ n → ∀ lam : ℝ, Tendsto (fun b : ℝ ↦ η b n lam) atTop (𝓝 (ηLim n lam))) ∧
      (∀ n, 1 ≤ n → ∀ lam : ℝ,
        Tendsto (fun b : ℝ ↦ takahashiOp (fun x ↦ Real.log (1 + η b n x)) lam) atTop
          (𝓝 (takahashiOp (fun x ↦ Real.log (1 + ηLim n x)) lam))) ∧
      SatisfiesTBA m T ηLim := by
  obtain ⟨m, T, H, D, η, ηLim, C, hm, hT, hD, hηLim0, hηLim_pos, hη0, hη_pos, hPre,
    hR_meas, hC_sum, hR_bdd, hη_lim, hG_lim, hTBA⟩ :=
    satisfiesTBA_of_satisfiesPreTBA_drivingTerm_witness
  obtain ⟨hg_int, hg_1, hg_ge2⟩ := drivingTerm_family_props H hD
  exact ⟨m, T, fun b n lam ↦ 2 * (n : ℝ) * H - drivingTerm n (D b) b (2 * Real.pi) lam,
    η, ηLim, C, hm, hT, hηLim0, hηLim_pos, hη0, hη_pos, hPre,
    .of_forall hg_int, hR_meas, hC_sum, hR_bdd, hg_1, hg_ge2, hη_lim, hG_lim, hTBA⟩

end Papers.arxiv_2508_19330

end

end
