module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: He Liu, Xiongbo Zheng, Xiaole Li, Mingze
   Ji, "A Family of Block-Centered Schemes for Contaminant Transport Equations with Adsorption
   via Integral Method with Variational Limit", arXiv:2507.06551,
   https://arxiv.org/abs/2507.06551. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2507_06551.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# IMVL Triple Integral, Moments, and Continuous Truncation Errors

Formalization of Sections 3.1–3.2 and Appendix A of `arXiv:2507.06551`, establishing the
properties of the Integral Method with Variational Limit (IMVL) triple integral, Lemma 3.1,
moment-matching uniqueness for the node-centered and staggered weights,
exact degree-9 polynomial moment formulas, quantitative Taylor remainder bounds (`s = 4, 6, 8`),
leading-error `O(h^8) + O(h^9)` expansions, and specializations for HOS1–HOS4.

## Main declarations

* IMVL triple integral & Lemma 3.1: `imvlInt_pow_sub`, `imvlInt_abs_pow_sub`, `imvlInt_mono`,
  `abs_imvlInt_le`, `imvlInt_taylor_remainder`, `imvlInt_norm_taylor_remainder`, and
  `imvlNormMoment_symm_zero`..`imvlNormAbsMoment_symm_four`.
* Moment-matching uniqueness: `node_avg_weights_unique`, `node_diff_weights_unique`,
  `stag_diff_weights_unique`.
* Appendix A polynomial formulas & truncation bounds: `contAvgOp_poly8`, `contNodeDiffOp_poly9`,
  `contStagDiffOp_poly9`, `contAvgOp_sub_contNodeDiffOp_bound_s4`..`s8`,
  `contAvgOp_sub_contStagDiffOp_bound_s4`..`s8`, `contAvgOp_sub_contNodeDiffOp_expansion`,
  `contAvgOp_sub_contStagDiffOp_expansion`, and `hos1*`..`hos4*` specializations.

## Source correspondence

* Section 3.1 (`Manuscript.tex:341-376`): triple integral moments, Lemma 3.1.
* Section 3.2 (`Manuscript.tex:383-603`): symmetric moments, weight uniqueness, `\eqref{eq-opp}`,
  `\eqref{eq-op}`, and HOS1–HOS4 schemes.
* Appendix A (`Manuscript.tex:1464-1493`): `\eqref{A-1}`, corrected `\eqref{A-2}` (without the
  spurious factor of `h`), and corrected `\eqref{B-1}` (with `b_1` and without the spurious
  factor of `h`), plus the exact `h^8` leading-error coefficients.
-/

public section

namespace Papers.arxiv_2507_06551

open scoped BigOperators MeasureTheory

/-! ### 1. IMVL Triple Integral Properties, Moments, and Lemma 3.1 -/

section ImvlTheory

private lemma uIcc_sub_left {a b x : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) :
    Set.uIcc x b ⊆ Set.uIcc a b := by
  rw [Set.uIcc_of_le h2, Set.uIcc_of_le (h1.trans h2)]
  exact Set.Icc_subset_Icc h1 le_rfl

private lemma uIcc_sub_right {a b x : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) :
    Set.uIcc a x ⊆ Set.uIcc a b := by
  rw [Set.uIcc_of_le h1, Set.uIcc_of_le (h1.trans h2)]
  exact Set.Icc_subset_Icc le_rfl h2

private lemma ii_left {f : ℝ → ℝ} {xi eps1 eps2 : ℝ} (h1 : 0 ≤ eps1) (h2 : 0 ≤ eps2)
    (hf : IntervalIntegrable f MeasureTheory.volume (xi - eps1) (xi + eps2)) :
    IntervalIntegrable f MeasureTheory.volume (xi - eps1) xi :=
  hf.mono_set (uIcc_sub_right (by linarith) (by linarith))

private lemma ii_right {f : ℝ → ℝ} {xi eps1 eps2 : ℝ} (h1 : 0 ≤ eps1) (h2 : 0 ≤ eps2)
    (hf : IntervalIntegrable f MeasureTheory.volume (xi - eps1) (xi + eps2)) :
    IntervalIntegrable f MeasureTheory.volume xi (xi + eps2) :=
  hf.mono_set (uIcc_sub_left (by linarith) (by linarith))

private lemma ii_prim_left {f : ℝ → ℝ} {xi eps1 : ℝ} (h1 : 0 ≤ eps1)
    (hf : IntervalIntegrable f MeasureTheory.volume (xi - eps1) xi) :
    IntervalIntegrable (fun xa ↦ ∫ x in xa..xi, f x) MeasureTheory.volume (xi - eps1) xi := by
  have hle : xi - eps1 ≤ xi := by linarith
  have hcont := intervalIntegral.continuousOn_primitive_interval' hf Set.right_mem_uIcc
  rw [Set.uIcc_of_le hle] at hcont
  exact (hcont.neg.congr fun xa _ ↦
    intervalIntegral.integral_symm xi xa).intervalIntegrable_of_Icc hle

private lemma ii_prim_right {f : ℝ → ℝ} {xi eps2 : ℝ} (h2 : 0 ≤ eps2)
    (hf : IntervalIntegrable f MeasureTheory.volume xi (xi + eps2)) :
    IntervalIntegrable (fun xb ↦ ∫ x in xi..xb, f x) MeasureTheory.volume xi (xi + eps2) := by
  have hle : xi ≤ xi + eps2 := by linarith
  have hcont := intervalIntegral.continuousOn_primitive_interval' hf Set.left_mem_uIcc
  rw [Set.uIcc_of_le hle] at hcont
  exact hcont.intervalIntegrable_of_Icc hle

/-- Decomposition of the IMVL triple integral into left and right double integrals when
$\varepsilon_1, \varepsilon_2 \ge 0$. -/
theorem imvlInt_eq_add {xi eps1 eps2 : ℝ} {f : ℝ → ℝ} (h1 : 0 ≤ eps1) (h2 : 0 ≤ eps2)
    (hf : IntervalIntegrable f MeasureTheory.volume (xi - eps1) (xi + eps2)) :
    imvlInt xi eps1 eps2 f =
      eps2 * (∫ xa in (xi - eps1)..xi, ∫ x in xa..xi, f x) +
        eps1 * (∫ xb in xi..(xi + eps2), ∫ x in xi..xb, f x) := by
  have hfL := ii_left h1 h2 hf; have hfR := ii_right h1 h2 hf
  have hintL := ii_prim_left h1 hfL; have hintR := ii_prim_right h2 hfR
  set L : ℝ := ∫ xa in (xi - eps1)..xi, ∫ x in xa..xi, f x
  have hinner : ∀ xb ∈ Set.uIcc xi (xi + eps2),
      (∫ xa in (xi - eps1)..xi, ∫ x in xa..xb, f x) = L + eps1 * (∫ x in xi..xb, f x) := by
    intro xb hxb
    rw [Set.uIcc_of_le (by linarith)] at hxb
    have hxb_int := hfR.mono_set (uIcc_sub_right hxb.1 hxb.2)
    have hsplit : ∀ xa ∈ Set.uIcc (xi - eps1) xi,
        (∫ x in xa..xb, f x) = (∫ x in xa..xi, f x) + (∫ x in xi..xb, f x) := by
      intro xa hxa
      rw [Set.uIcc_of_le (by linarith)] at hxa
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hfL.mono_set (uIcc_sub_left hxa.1 hxa.2)) hxb_int).symm
    rw [intervalIntegral.integral_congr hsplit,
      intervalIntegral.integral_add hintL intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [imvlInt_apply, intervalIntegral.integral_congr hinner,
    intervalIntegral.integral_add intervalIntegrable_const (hintR.const_mul eps1),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
  ring

theorem imvlInt_zero (xi eps1 eps2 : ℝ) : imvlInt xi eps1 eps2 (fun _ ↦ 0) = 0 := by
  simp [imvlInt_apply]

theorem imvlInt_neg (xi eps1 eps2 : ℝ) (f : ℝ → ℝ) :
    imvlInt xi eps1 eps2 (fun x ↦ -f x) = -imvlInt xi eps1 eps2 f := by
  simp [imvlInt_apply, intervalIntegral.integral_neg]

theorem imvlInt_const_mul (xi eps1 eps2 c : ℝ) (f : ℝ → ℝ) :
    imvlInt xi eps1 eps2 (fun x ↦ c * f x) = c * imvlInt xi eps1 eps2 f := by
  simp [imvlInt_apply, intervalIntegral.integral_const_mul]

theorem imvlInt_mul_const (xi eps1 eps2 c : ℝ) (f : ℝ → ℝ) :
    imvlInt xi eps1 eps2 (fun x ↦ f x * c) = imvlInt xi eps1 eps2 f * c := by
  simp [imvlInt_apply, intervalIntegral.integral_mul_const]

theorem imvlInt_add {xi eps1 eps2 : ℝ} {f g : ℝ → ℝ} (h1 : 0 ≤ eps1) (h2 : 0 ≤ eps2)
    (hf : IntervalIntegrable f MeasureTheory.volume (xi - eps1) (xi + eps2))
    (hg : IntervalIntegrable g MeasureTheory.volume (xi - eps1) (xi + eps2)) :
    imvlInt xi eps1 eps2 (fun x ↦ f x + g x) =
      imvlInt xi eps1 eps2 f + imvlInt xi eps1 eps2 g := by
  have hfL := ii_left h1 h2 hf; have hgL := ii_left h1 h2 hg
  have hfR := ii_right h1 h2 hf; have hgR := ii_right h1 h2 hg
  have hL : (∫ xa in (xi - eps1)..xi, ∫ x in xa..xi, f x + g x) =
      (∫ xa in (xi - eps1)..xi, ∫ x in xa..xi, f x) +
        (∫ xa in (xi - eps1)..xi, ∫ x in xa..xi, g x) := by
    have hc : ∀ xa ∈ Set.uIcc (xi - eps1) xi,
        (∫ x in xa..xi, f x + g x) = (∫ x in xa..xi, f x) + (∫ x in xa..xi, g x) := by
      intro xa hxa
      rw [Set.uIcc_of_le (by linarith)] at hxa
      have hs := uIcc_sub_left hxa.1 hxa.2
      exact intervalIntegral.integral_add (hfL.mono_set hs) (hgL.mono_set hs)
    rw [intervalIntegral.integral_congr hc,
      intervalIntegral.integral_add (ii_prim_left h1 hfL) (ii_prim_left h1 hgL)]
  have hR : (∫ xb in xi..(xi + eps2), ∫ x in xi..xb, f x + g x) =
      (∫ xb in xi..(xi + eps2), ∫ x in xi..xb, f x) +
        (∫ xb in xi..(xi + eps2), ∫ x in xi..xb, g x) := by
    have hc : ∀ xb ∈ Set.uIcc xi (xi + eps2),
        (∫ x in xi..xb, f x + g x) = (∫ x in xi..xb, f x) + (∫ x in xi..xb, g x) := by
      intro xb hxb
      rw [Set.uIcc_of_le (by linarith)] at hxb
      have hs := uIcc_sub_right hxb.1 hxb.2
      exact intervalIntegral.integral_add (hfR.mono_set hs) (hgR.mono_set hs)
    rw [intervalIntegral.integral_congr hc,
      intervalIntegral.integral_add (ii_prim_right h2 hfR) (ii_prim_right h2 hgR)]
  rw [imvlInt_eq_add h1 h2 (hf.add hg), imvlInt_eq_add h1 h2 hf, imvlInt_eq_add h1 h2 hg, hL, hR]
  ring

theorem imvlInt_sub {xi eps1 eps2 : ℝ} {f g : ℝ → ℝ} (h1 : 0 ≤ eps1) (h2 : 0 ≤ eps2)
    (hf : IntervalIntegrable f MeasureTheory.volume (xi - eps1) (xi + eps2))
    (hg : IntervalIntegrable g MeasureTheory.volume (xi - eps1) (xi + eps2)) :
    imvlInt xi eps1 eps2 (fun x ↦ f x - g x) =
      imvlInt xi eps1 eps2 f - imvlInt xi eps1 eps2 g := by
  have hsub : (fun x ↦ f x - g x) = fun x ↦ f x + (-g) x := by ext x; simp [sub_eq_add_neg]
  rw [hsub, imvlInt_add h1 h2 hf hg.neg, show imvlInt xi eps1 eps2 (-g) =
    -imvlInt xi eps1 eps2 g from imvlInt_neg xi eps1 eps2 g, sub_eq_add_neg]

theorem imvlInt_sum {ι : Type*} (s : Finset ι) {xi eps1 eps2 : ℝ}
    {F : ι → ℝ → ℝ} (h1 : 0 ≤ eps1) (h2 : 0 ≤ eps2)
    (hF : ∀ i ∈ s, IntervalIntegrable (F i) MeasureTheory.volume (xi - eps1) (xi + eps2)) :
    imvlInt xi eps1 eps2 (fun x ↦ ∑ i ∈ s, F i x) = ∑ i ∈ s, imvlInt xi eps1 eps2 (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hFi := hF i (Finset.mem_insert_self i s)
    have hFs_pi := IntervalIntegrable.sum s fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)
    have hFs : IntervalIntegrable (fun x ↦ ∑ j ∈ s, F j x)
        MeasureTheory.volume (xi - eps1) (xi + eps2) := by
      have heq : (fun x ↦ ∑ j ∈ s, F j x) = ∑ j ∈ s, F j := by ext x; simp
      rwa [heq]
    have hsum : (fun x ↦ ∑ j ∈ insert i s, F j x) = fun x ↦ F i x + ∑ j ∈ s, F j x := by
      ext x; exact Finset.sum_insert hi
    rw [hsum, imvlInt_add h1 h2 hFi hFs, Finset.sum_insert hi,
      ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)]

theorem imvlInt_mono {xi eps1 eps2 : ℝ} {f g : ℝ → ℝ} (h1 : 0 ≤ eps1) (h2 : 0 ≤ eps2)
    (hf : IntervalIntegrable f MeasureTheory.volume (xi - eps1) (xi + eps2))
    (hg : IntervalIntegrable g MeasureTheory.volume (xi - eps1) (xi + eps2))
    (hfg : ∀ x ∈ Set.Icc (xi - eps1) (xi + eps2), f x ≤ g x) :
    imvlInt xi eps1 eps2 f ≤ imvlInt xi eps1 eps2 g := by
  have hfL := ii_left h1 h2 hf; have hgL := ii_left h1 h2 hg
  have hfR := ii_right h1 h2 hf; have hgR := ii_right h1 h2 hg
  have hL : (∫ xa in (xi - eps1)..xi, ∫ x in xa..xi, f x) ≤
      ∫ xa in (xi - eps1)..xi, ∫ x in xa..xi, g x := by
    refine intervalIntegral.integral_mono_on (by linarith) (ii_prim_left h1 hfL)
      (ii_prim_left h1 hgL) fun xa hxa ↦ ?_
    have hs := uIcc_sub_left hxa.1 hxa.2
    exact intervalIntegral.integral_mono_on hxa.2 (hfL.mono_set hs) (hgL.mono_set hs)
      fun x hx ↦ hfg x ⟨hxa.1.trans hx.1, hx.2.trans (by linarith)⟩
  have hR : (∫ xb in xi..(xi + eps2), ∫ x in xi..xb, f x) ≤
      ∫ xb in xi..(xi + eps2), ∫ x in xi..xb, g x := by
    refine intervalIntegral.integral_mono_on (by linarith) (ii_prim_right h2 hfR)
      (ii_prim_right h2 hgR) fun xb hxb ↦ ?_
    have hs := uIcc_sub_right hxb.1 hxb.2
    exact intervalIntegral.integral_mono_on hxb.1 (hfR.mono_set hs) (hgR.mono_set hs)
      fun x hx ↦ hfg x ⟨(by linarith : xi - eps1 ≤ xi).trans hx.1, hx.2.trans hxb.2⟩
  rw [imvlInt_eq_add h1 h2 hf, imvlInt_eq_add h1 h2 hg]
  exact add_le_add (mul_le_mul_of_nonneg_left hL h2) (mul_le_mul_of_nonneg_left hR h1)

theorem abs_imvlInt_le {xi eps1 eps2 : ℝ} {f : ℝ → ℝ} (h1 : 0 ≤ eps1) (h2 : 0 ≤ eps2)
    (hf : IntervalIntegrable f MeasureTheory.volume (xi - eps1) (xi + eps2)) :
    |imvlInt xi eps1 eps2 f| ≤ imvlInt xi eps1 eps2 (fun x ↦ |f x|) := by
  refine abs_le.mpr ⟨?_, imvlInt_mono h1 h2 hf hf.abs (fun x _ ↦ le_abs_self (f x))⟩
  rw [← imvlInt_neg]
  exact imvlInt_mono h1 h2 hf.abs.neg hf (fun x _ ↦ by linarith [neg_abs_le (f x)])

theorem abs_imvlInt_le_of_le {xi eps1 eps2 : ℝ} {f g : ℝ → ℝ} (h1 : 0 ≤ eps1) (h2 : 0 ≤ eps2)
    (hf : IntervalIntegrable f MeasureTheory.volume (xi - eps1) (xi + eps2))
    (hg : IntervalIntegrable g MeasureTheory.volume (xi - eps1) (xi + eps2))
    (hfg : ∀ x ∈ Set.Icc (xi - eps1) (xi + eps2), |f x| ≤ g x) :
    |imvlInt xi eps1 eps2 f| ≤ imvlInt xi eps1 eps2 g :=
  (abs_imvlInt_le h1 h2 hf).trans (imvlInt_mono h1 h2 hf.abs hg hfg)

private lemma integral_sub_pow_fact (xi a b : ℝ) (k : ℕ) :
    (∫ x in a..b, (x - xi) ^ k / (k.factorial : ℝ)) =
      (b - xi) ^ (k + 1) / ((k + 1).factorial : ℝ) -
        (a - xi) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ (t - xi) ^ (k + 1) / ((k + 1).factorial : ℝ))
    (f' := fun t : ℝ ↦ (t - xi) ^ k / (k.factorial : ℝ))
    (fun x _ ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
  refine (((hasDerivAt_id' x).sub_const xi).pow (k + 1)).div_const
    ((k + 1).factorial : ℝ) |>.congr_deriv ?_
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have h2 : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

private lemma integral_const_sub_pow_fact (xi a b : ℝ) (k : ℕ) :
    (∫ x in a..b, (xi - x) ^ k / (k.factorial : ℝ)) =
      (xi - a) ^ (k + 1) / ((k + 1).factorial : ℝ) -
        (xi - b) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ -((xi - t) ^ (k + 1) / ((k + 1).factorial : ℝ)))
    (f' := fun t : ℝ ↦ (xi - t) ^ k / (k.factorial : ℝ)) (a := a) (b := b)
    (fun x _ ↦ by
      refine (((hasDerivAt_id' x).const_sub xi).pow (k + 1)).div_const
        ((k + 1).factorial : ℝ) |>.neg.congr_deriv ?_
      rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have h1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have h2 : (k.factorial : ℝ) ≠ 0 := by positivity
      field_simp)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  linarith

/-- Exact polynomial moment identity $e_k = \int_{xx} \frac{(x - x_i)^k}{k!}$. -/
theorem imvlInt_pow_sub (xi eps1 eps2 : ℝ) (k : ℕ) :
    imvlInt xi eps1 eps2 (fun x ↦ (x - xi) ^ k / (k.factorial : ℝ)) =
      imvlMoment k eps1 eps2 := by
  have hmid : ∀ xb : ℝ,
      (∫ xa in (xi - eps1)..xi, ∫ x in xa..xb, (x - xi) ^ k / (k.factorial : ℝ)) =
        eps1 * ((xb - xi) ^ (k + 1) / ((k + 1).factorial : ℝ)) +
          (-eps1) ^ (k + 2) / ((k + 2).factorial : ℝ) := by
    intro xb
    simp_rw [integral_sub_pow_fact]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, integral_sub_pow_fact, smul_eq_mul,
      show (xi - xi) ^ (k + 2) = 0 by simp, show xi - eps1 - xi = -eps1 by ring]
    ring
  rw [imvlInt_apply]
  simp_rw [hmid]
  rw [intervalIntegral.integral_add
    ((Continuous.intervalIntegrable (by fun_prop) _ _).const_mul eps1) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_sub_pow_fact, intervalIntegral.integral_const,
    smul_eq_mul, imvlMoment_apply, show (xi - xi) ^ (k + 2) = 0 by simp,
    show xi + eps2 - xi = eps2 by ring]
  ring

theorem imvlInt_one (xi eps1 eps2 : ℝ) :
    imvlInt xi eps1 eps2 (fun _ ↦ 1) = imvlMoment 0 eps1 eps2 := by
  simpa using imvlInt_pow_sub xi eps1 eps2 0

/-- Exact absolute IMVL moment identity $B_k = \int_{xx} \frac{|x - x_i|^k}{k!}$ for
$\varepsilon_1, \varepsilon_2 \ge 0$. -/
theorem imvlInt_abs_pow_sub {xi eps1 eps2 : ℝ} (h1 : 0 ≤ eps1) (h2 : 0 ≤ eps2) (k : ℕ) :
    imvlInt xi eps1 eps2 (fun x ↦ |x - xi| ^ k / (k.factorial : ℝ)) =
      imvlAbsMoment k eps1 eps2 := by
  have hcont : Continuous (fun x : ℝ ↦ |x - xi| ^ k / (k.factorial : ℝ)) := by fun_prop
  rw [imvlInt_eq_add h1 h2 (hcont.intervalIntegrable _ _)]
  have hL_in : ∀ xa ∈ Set.uIcc (xi - eps1) xi,
      (∫ x in xa..xi, |x - xi| ^ k / (k.factorial : ℝ)) =
        (xi - xa) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
    intro xa hxa
    rw [Set.uIcc_of_le (by linarith)] at hxa
    have hc : ∀ x ∈ Set.uIcc xa xi,
        |x - xi| ^ k / (k.factorial : ℝ) = (xi - x) ^ k / (k.factorial : ℝ) := by
      intro x hx
      rw [Set.uIcc_of_le hxa.2] at hx
      rw [abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub]
    rw [intervalIntegral.integral_congr hc, integral_const_sub_pow_fact]; simp
  have hR_in : ∀ xb ∈ Set.uIcc xi (xi + eps2),
      (∫ x in xi..xb, |x - xi| ^ k / (k.factorial : ℝ)) =
        (xb - xi) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
    intro xb hxb
    rw [Set.uIcc_of_le (by linarith)] at hxb
    have hc : ∀ x ∈ Set.uIcc xi xb,
        |x - xi| ^ k / (k.factorial : ℝ) = (x - xi) ^ k / (k.factorial : ℝ) := by
      intro x hx; rw [Set.uIcc_of_le hxb.1] at hx; rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
    rw [intervalIntegral.integral_congr hc, integral_sub_pow_fact]; simp
  rw [intervalIntegral.integral_congr hL_in, intervalIntegral.integral_congr hR_in,
    integral_const_sub_pow_fact, integral_sub_pow_fact, imvlAbsMoment_apply,
    show (xi - xi) ^ (k + 2) = 0 by simp, show xi - (xi - eps1) = eps1 by ring,
    show xi + eps2 - xi = eps2 by ring]
  ring

private lemma iteratedDerivWithin_subset_eq {f : ℝ → ℝ} {s t : Set ℝ} {n k : ℕ} {x : ℝ}
    (hst : s ⊆ t) (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t)
    (hf : ContDiffOn ℝ n f t) (hkn : k ≤ n) (hx : x ∈ s) :
    iteratedDerivWithin k f s x = iteratedDerivWithin k f t x := by
  simp only [iteratedDerivWithin]
  rw [iteratedFDerivWithin_subset hst hs ht (hf.of_le (by exact_mod_cast hkn)) hx]

private lemma taylorWithin_sub_sum_abs_le {f : ℝ → ℝ} {a b x y M : ℝ} {N : ℕ}
    (hab : a < b) (hf : ContDiffOn ℝ (N + 1) f (Set.Icc a b))
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b)
    (hM : ∀ t ∈ Set.Icc a b, |iteratedDerivWithin (N + 1) f (Set.Icc a b) t| ≤ M) :
    |f y - ∑ k ∈ Finset.range (N + 1),
      iteratedDerivWithin k f (Set.Icc a b) x * ((y - x) ^ k / (k.factorial : ℝ))| ≤
      M * (|y - x| ^ (N + 1) / ((N + 1).factorial : ℝ)) := by
  by_cases hxy : x = y
  · subst hxy
    have hsum : (∑ k ∈ Finset.range (N + 1),
        iteratedDerivWithin k f (Set.Icc a b) x * ((x - x) ^ k / (k.factorial : ℝ))) = f x := by
      rw [Finset.sum_range_succ']; simp [sub_self]
    rw [hsum]; simp
  · have hsub : Set.uIcc x y ⊆ Set.Icc a b := Set.uIcc_subset_Icc hx hy
    have hu := uniqueDiffOn_uIcc hxy
    have hIcc := uniqueDiffOn_Icc hab
    have hf_sub := hf.mono hsub
    have hd : DifferentiableOn ℝ (iteratedDerivWithin N f (Set.uIcc x y)) (Set.uIcc x y) :=
      hf_sub.differentiableOn_iteratedDerivWithin (by exact_mod_cast Nat.lt_succ_self N) hu
    obtain ⟨x', hx'mem, hx'eq⟩ := taylor_mean_remainder_lagrange hxy hf_sub.of_succ
      (hd.mono Set.uIoo_subset_uIcc_self)
    have hpoly : taylorWithinEval f N (Set.uIcc x y) x y =
        ∑ k ∈ Finset.range (N + 1),
          iteratedDerivWithin k f (Set.Icc a b) x * ((y - x) ^ k / (k.factorial : ℝ)) := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ N + 1 := Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      rw [smul_eq_mul, iteratedDerivWithin_subset_eq hsub hu hIcc hf hk_le Set.left_mem_uIcc]
      ring
    have hx'Icc : x' ∈ Set.uIcc x y := Set.uIoo_subset_uIcc_self hx'mem
    have hderiv := iteratedDerivWithin_subset_eq hsub hu hIcc hf le_rfl hx'Icc
    rw [← hpoly, hx'eq, hderiv, abs_div, abs_mul, abs_pow, Nat.abs_cast, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (hM x' (hsub hx'Icc))
      (div_nonneg (pow_nonneg (abs_nonneg _) _) (by positivity))

/-- Lemma 3.1 (`\label{lem-2.1}`, Luo–Li–Guo 2017): Taylor remainder bound for the IMVL triple
integral on $[x_L, x_R]$. -/
theorem imvlInt_taylor_remainder {f : ℝ → ℝ} {xL xR xi eps1 eps2 M : ℝ} {K : ℕ}
    (hxLR : xL < xR) (h1 : 0 ≤ eps1) (h2 : 0 ≤ eps2)
    (hL : xL ≤ xi - eps1) (hR : xi + eps2 ≤ xR)
    (hf : ContDiffOn ℝ (K + 1) f (Set.Icc xL xR))
    (hM : ∀ x ∈ Set.Icc xL xR, |iteratedDerivWithin (K + 1) f (Set.Icc xL xR) x| ≤ M) :
    |imvlInt xi eps1 eps2 f -
      ∑ k ∈ Finset.range (K + 1),
        imvlMoment k eps1 eps2 * iteratedDerivWithin k f (Set.Icc xL xR) xi| ≤
      M * imvlAbsMoment (K + 1) eps1 eps2 := by
  let p : ℝ → ℝ := fun x ↦ ∑ k ∈ Finset.range (K + 1),
    iteratedDerivWithin k f (Set.Icc xL xR) xi * ((x - xi) ^ k / (k.factorial : ℝ))
  have hf_int : IntervalIntegrable f MeasureTheory.volume (xi - eps1) (xi + eps2) :=
    (hf.continuousOn.mono (Set.Icc_subset_Icc hL hR)).intervalIntegrable_of_Icc (by linarith)
  have hp_cont : Continuous p := by dsimp only [p]; fun_prop
  have hp_int : IntervalIntegrable p MeasureTheory.volume (xi - eps1) (xi + eps2) :=
    hp_cont.intervalIntegrable _ _
  have hp_eval : imvlInt xi eps1 eps2 p =
      ∑ k ∈ Finset.range (K + 1),
        imvlMoment k eps1 eps2 * iteratedDerivWithin k f (Set.Icc xL xR) xi := by
    dsimp only [p]
    rw [imvlInt_sum (Finset.range (K + 1)) h1 h2
      (fun k _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [imvlInt_const_mul, imvlInt_pow_sub, mul_comm]
  rw [← hp_eval, ← imvlInt_sub h1 h2 hf_int hp_int]
  have hg_int : IntervalIntegrable
      (fun x ↦ M * (|x - xi| ^ (K + 1) / ((K + 1).factorial : ℝ)))
      MeasureTheory.volume (xi - eps1) (xi + eps2) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hxi : xi ∈ Set.Icc xL xR := ⟨by linarith, by linarith⟩
  calc
    |imvlInt xi eps1 eps2 (fun x ↦ f x - p x)|
        ≤ imvlInt xi eps1 eps2 (fun x ↦ M * (|x - xi| ^ (K + 1) / ((K + 1).factorial : ℝ))) :=
      abs_imvlInt_le_of_le h1 h2 (hf_int.sub hp_int) hg_int
        fun x hx ↦ taylorWithin_sub_sum_abs_le hxLR hf hxi (Set.Icc_subset_Icc hL hR hx) hM
    _ = M * imvlAbsMoment (K + 1) eps1 eps2 := by
      rw [imvlInt_const_mul, imvlInt_abs_pow_sub h1 h2]

theorem imvlMoment_zero (eps1 eps2 : ℝ) :
    imvlMoment 0 eps1 eps2 = eps1 * eps2 * (eps1 + eps2) / 2 := by
  simp only [imvlMoment_apply, zero_add, Nat.factorial_two, Nat.cast_ofNat]; ring

theorem imvlMoment_div_zero {eps1 eps2 : ℝ} (h1 : eps1 ≠ 0) (h2 : eps2 ≠ 0) (k : ℕ) :
    imvlMoment k eps1 eps2 / imvlMoment 0 eps1 eps2 = imvlNormMoment k eps1 eps2 := by
  rw [imvlMoment_apply, imvlMoment_zero, imvlNormMoment_apply]
  have hfact : ((k + 2).factorial : ℝ) ≠ 0 := by positivity
  rw [show eps2 ^ (k + 2) = eps2 * eps2 ^ (k + 1) by ring,
    show (-eps1) ^ (k + 2) = -eps1 * (-eps1) ^ (k + 1) by ring]
  by_cases hsum : eps1 + eps2 = 0
  · simp [show eps2 = -eps1 by linarith]
  · field_simp; ring

theorem imvlAbsMoment_div_zero {eps1 eps2 : ℝ} (h1 : eps1 ≠ 0) (h2 : eps2 ≠ 0) (k : ℕ) :
    imvlAbsMoment k eps1 eps2 / imvlMoment 0 eps1 eps2 = imvlNormAbsMoment k eps1 eps2 := by
  rw [imvlAbsMoment_apply, imvlMoment_zero, imvlNormAbsMoment_apply]
  have hfact : ((k + 2).factorial : ℝ) ≠ 0 := by positivity
  rw [show eps2 ^ (k + 2) = eps2 * eps2 ^ (k + 1) by ring,
    show eps1 ^ (k + 2) = eps1 * eps1 ^ (k + 1) by ring]
  by_cases hsum : eps1 + eps2 = 0
  · simp [show eps2 = -eps1 by linarith]
  · field_simp

/-- Normalized Lemma 3.1: Taylor remainder bound for
$\int_{xx} f / \int_{xx} 1$ using $\tilde{e}_k$ and $\tilde{B}_{K+1}$. -/
theorem imvlInt_norm_taylor_remainder {f : ℝ → ℝ} {xL xR xi eps1 eps2 M : ℝ} {K : ℕ}
    (hxLR : xL < xR) (h1 : 0 < eps1) (h2 : 0 < eps2)
    (hL : xL ≤ xi - eps1) (hR : xi + eps2 ≤ xR)
    (hf : ContDiffOn ℝ (K + 1) f (Set.Icc xL xR))
    (hM : ∀ x ∈ Set.Icc xL xR, |iteratedDerivWithin (K + 1) f (Set.Icc xL xR) x| ≤ M) :
    |imvlInt xi eps1 eps2 f / imvlInt xi eps1 eps2 (fun _ ↦ 1) -
      ∑ k ∈ Finset.range (K + 1),
        imvlNormMoment k eps1 eps2 * iteratedDerivWithin k f (Set.Icc xL xR) xi| ≤
      M * imvlNormAbsMoment (K + 1) eps1 eps2 := by
  have he0_pos : 0 < imvlMoment 0 eps1 eps2 := by rw [imvlMoment_zero]; positivity
  have hdiv : |imvlInt xi eps1 eps2 f -
      ∑ k ∈ Finset.range (K + 1),
        imvlMoment k eps1 eps2 * iteratedDerivWithin k f (Set.Icc xL xR) xi| /
      imvlMoment 0 eps1 eps2 ≤
      M * imvlAbsMoment (K + 1) eps1 eps2 / imvlMoment 0 eps1 eps2 :=
    div_le_div_of_nonneg_right (imvlInt_taylor_remainder hxLR h1.le h2.le hL hR hf hM) he0_pos.le
  nth_rw 1 [← abs_of_pos he0_pos] at hdiv
  rw [← abs_div, sub_div, Finset.sum_div] at hdiv
  have hsum_eq : (∑ k ∈ Finset.range (K + 1),
      imvlMoment k eps1 eps2 * iteratedDerivWithin k f (Set.Icc xL xR) xi /
        imvlMoment 0 eps1 eps2) =
      ∑ k ∈ Finset.range (K + 1),
        imvlNormMoment k eps1 eps2 * iteratedDerivWithin k f (Set.Icc xL xR) xi :=
    Finset.sum_congr rfl fun k _ ↦ by rw [mul_div_right_comm, imvlMoment_div_zero h1.ne' h2.ne']
  rw [hsum_eq, mul_div_assoc, imvlAbsMoment_div_zero h1.ne' h2.ne'] at hdiv
  rwa [imvlInt_one]

theorem imvlNormMoment_symm_zero {m h : ℝ} (hm : m ≠ 0) (hh : h ≠ 0) :
    imvlNormMoment 0 (m * h) (m * h) = 1 := by
  rw [imvlNormMoment_apply]; have hmh := mul_ne_zero hm hh
  norm_num [Nat.factorial]; field_simp

theorem imvlNormMoment_symm_one (m h : ℝ) : imvlNormMoment 1 (m * h) (m * h) = 0 := by
  rw [imvlNormMoment_apply]; ring_nf

theorem imvlNormMoment_symm_two {m h : ℝ} (hm : m ≠ 0) (hh : h ≠ 0) :
    imvlNormMoment 2 (m * h) (m * h) = m ^ 2 / 12 * h ^ 2 := by
  rw [imvlNormMoment_apply]; have hmh := mul_ne_zero hm hh
  norm_num [Nat.factorial]; field_simp; ring

theorem imvlNormMoment_symm_three (m h : ℝ) : imvlNormMoment 3 (m * h) (m * h) = 0 := by
  rw [imvlNormMoment_apply]; ring_nf

theorem imvlNormAbsMoment_symm_four {m h : ℝ} (hm : m ≠ 0) (hh : h ≠ 0) :
    imvlNormAbsMoment 4 (m * h) (m * h) = m ^ 4 / 360 * h ^ 4 := by
  rw [imvlNormAbsMoment_apply]; have hmh := mul_ne_zero hm hh
  norm_num [Nat.factorial]; field_simp; ring

end ImvlTheory

/-! ### 2. Moment-Matching Uniqueness (Section 3.2) -/

section WeightUniqueness

/-- Uniqueness of the five-point averaging weights `(a_{-2}, a_{-1}, a_0, a_1, a_2)` from
matching the IMVL normalized moments $\tilde{e}_k$ for $k = 0, 1, 2, 3$. -/
theorem node_avg_weights_unique (m am2 am1 a0 a1 a2 : ℝ) :
    (am2 + am1 + a0 + a1 + a2 = 1 ∧
      -2 * am2 - am1 + a1 + 2 * a2 = 0 ∧
      (4 * am2 + am1 + a1 + 4 * a2) / 2 = m ^ 2 / 12 ∧
      (-8 * am2 - am1 + a1 + 8 * a2) / 6 = 0) ↔
    (am2 = coeffA2 a2 ∧ am1 = coeffA1 m a2 ∧ a0 = coeffA0 m a2 ∧ a1 = coeffA1 m a2) := by
  simp only [coeffA2_apply, coeffA1_apply, coeffA0_apply]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; exact ⟨by ring, by ring, by ring, by ring⟩

/-- Moment-matching uniqueness for `a_p` against `imvlNormMoment k (m * h) (m * h)`
($m, h \ne 0$). -/
theorem node_avg_weights_unique_of_imvlNormMoment {m h : ℝ} (hm : m ≠ 0) (hh : h ≠ 0)
    (am2 am1 a0 a1 a2 : ℝ) :
    (am2 + am1 + a0 + a1 + a2 = imvlNormMoment 0 (m * h) (m * h) ∧
      am2 * (-2 * h) + am1 * (-h) + a0 * 0 + a1 * h + a2 * (2 * h) =
        imvlNormMoment 1 (m * h) (m * h) ∧
      (am2 * (-2 * h) ^ 2 + am1 * (-h) ^ 2 + a0 * 0 ^ 2 + a1 * h ^ 2 + a2 * (2 * h) ^ 2) / 2 =
        imvlNormMoment 2 (m * h) (m * h) ∧
      (am2 * (-2 * h) ^ 3 + am1 * (-h) ^ 3 + a0 * 0 ^ 3 + a1 * h ^ 3 + a2 * (2 * h) ^ 3) / 6 =
        imvlNormMoment 3 (m * h) (m * h)) ↔
    (am2 = coeffA2 a2 ∧ am1 = coeffA1 m a2 ∧ a0 = coeffA0 m a2 ∧ a1 = coeffA1 m a2) := by
  rw [imvlNormMoment_symm_zero hm hh, imvlNormMoment_symm_one, imvlNormMoment_symm_two hm hh,
    imvlNormMoment_symm_three, ← node_avg_weights_unique m am2 am1 a0 a1 a2]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    have h1' : (-2 * am2 - am1 + a1 + 2 * a2) * h = 0 := by linarith
    have h2' : ((4 * am2 + am1 + a1 + 4 * a2) / 2 - m ^ 2 / 12) * h ^ 2 = 0 := by linarith
    have h3' : ((-8 * am2 - am1 + a1 + 8 * a2) / 6) * h ^ 3 = 0 := by linarith
    exact ⟨h0, (mul_eq_zero.mp h1').resolve_right hh,
      sub_eq_zero.mp ((mul_eq_zero.mp h2').resolve_right (pow_ne_zero 2 hh)),
      (mul_eq_zero.mp h3').resolve_right (pow_ne_zero 3 hh)⟩
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨h0, by linear_combination h * h1, by linear_combination h ^ 2 * h2,
      by linear_combination h ^ 3 * h3⟩

/-- Uniqueness of the node-centered derivative weights `(d_{-2}, d_{-1}, d_0, d_1, d_2)` from
vanishing zeroth sum and matching $\tilde{e}_k$ for $k = 0, 1, 2, 3$. -/
theorem node_diff_weights_unique (m dm2 dm1 d0 d1 d2 : ℝ) :
    (dm2 + dm1 + d0 + d1 + d2 = 0 ∧
      -2 * dm2 - dm1 + d1 + 2 * d2 = 1 ∧
      (4 * dm2 + dm1 + d1 + 4 * d2) / 2 = 0 ∧
      (-8 * dm2 - dm1 + d1 + 8 * d2) / 6 = m ^ 2 / 12 ∧
      (16 * dm2 + dm1 + d1 + 16 * d2) / 24 = 0) ↔
    (dm2 = -coeffD2 m ∧ dm1 = -coeffD1 m ∧ d0 = 0 ∧ d1 = coeffD1 m ∧ d2 = coeffD2 m) := by
  simp only [coeffD1_apply, coeffD2_apply]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- Moment-matching uniqueness for `d_p` against `imvlNormMoment k (m * h) (m * h)`
($m, h \ne 0$). -/
theorem node_diff_weights_unique_of_imvlNormMoment {m h : ℝ} (hm : m ≠ 0) (hh : h ≠ 0)
    (dm2 dm1 d0 d1 d2 : ℝ) :
    (dm2 + dm1 + d0 + d1 + d2 = 0 ∧
      (dm2 * (-2 * h) + dm1 * (-h) + d0 * 0 + d1 * h + d2 * (2 * h)) / h =
        imvlNormMoment 0 (m * h) (m * h) ∧
      (dm2 * (-2 * h) ^ 2 + dm1 * (-h) ^ 2 + d0 * 0 ^ 2 + d1 * h ^ 2 + d2 * (2 * h) ^ 2) /
          (2 * h) = imvlNormMoment 1 (m * h) (m * h) ∧
      (dm2 * (-2 * h) ^ 3 + dm1 * (-h) ^ 3 + d0 * 0 ^ 3 + d1 * h ^ 3 + d2 * (2 * h) ^ 3) /
          (6 * h) = imvlNormMoment 2 (m * h) (m * h) ∧
      (dm2 * (-2 * h) ^ 4 + dm1 * (-h) ^ 4 + d0 * 0 ^ 4 + d1 * h ^ 4 + d2 * (2 * h) ^ 4) /
          (24 * h) = imvlNormMoment 3 (m * h) (m * h)) ↔
    (dm2 = -coeffD2 m ∧ dm1 = -coeffD1 m ∧ d0 = 0 ∧ d1 = coeffD1 m ∧ d2 = coeffD2 m) := by
  rw [imvlNormMoment_symm_zero hm hh, imvlNormMoment_symm_one, imvlNormMoment_symm_two hm hh,
    imvlNormMoment_symm_three, ← node_diff_weights_unique m dm2 dm1 d0 d1 d2]
  have hf1 : (dm2 * (-2 * h) + dm1 * (-h) + d0 * 0 + d1 * h + d2 * (2 * h)) / h =
      -2 * dm2 - dm1 + d1 + 2 * d2 := by field_simp; ring
  have hf2 : (dm2 * (-2 * h) ^ 2 + dm1 * (-h) ^ 2 + d0 * 0 ^ 2 + d1 * h ^ 2 + d2 * (2 * h) ^ 2) /
      (2 * h) = ((4 * dm2 + dm1 + d1 + 4 * d2) / 2) * h := by field_simp; ring
  have hf3 : (dm2 * (-2 * h) ^ 3 + dm1 * (-h) ^ 3 + d0 * 0 ^ 3 + d1 * h ^ 3 + d2 * (2 * h) ^ 3) /
      (6 * h) = ((-8 * dm2 - dm1 + d1 + 8 * d2) / 6) * h ^ 2 := by field_simp; ring
  have hf4 : (dm2 * (-2 * h) ^ 4 + dm1 * (-h) ^ 4 + d0 * 0 ^ 4 + d1 * h ^ 4 + d2 * (2 * h) ^ 4) /
      (24 * h) = ((16 * dm2 + dm1 + d1 + 16 * d2) / 24) * h ^ 3 := by field_simp; ring
  rw [hf1, hf2, hf3, hf4]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩
    have h3' : ((-8 * dm2 - dm1 + d1 + 8 * d2) / 6 - m ^ 2 / 12) * h ^ 2 = 0 := by linarith
    exact ⟨h0, h1, (mul_eq_zero.mp h2).resolve_right hh,
      sub_eq_zero.mp ((mul_eq_zero.mp h3').resolve_right (pow_ne_zero 2 hh)),
      (mul_eq_zero.mp h4).resolve_right (pow_ne_zero 3 hh)⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    exact ⟨h0, h1, by rw [h2, zero_mul], by rw [h3], by rw [h4, zero_mul]⟩

/-- Uniqueness of the staggered derivative weights `(b_{-1}, b_0, b_1, b_2)` from vanishing zeroth
sum and matching $\tilde{e}_k$ for $k = 0, 1, 2, 3$. -/
theorem stag_diff_weights_unique (m bm1 b0 b1 b2 : ℝ) :
    (bm1 + b0 + b1 + b2 = 0 ∧
      (-3 / 2 : ℝ) * bm1 + (-1 / 2) * b0 + (1 / 2) * b1 + (3 / 2) * b2 = 1 ∧
      ((-3 / 2 : ℝ) ^ 2 * bm1 + (-1 / 2) ^ 2 * b0 +
        (1 / 2) ^ 2 * b1 + (3 / 2) ^ 2 * b2) / 2 = 0 ∧
      ((-3 / 2 : ℝ) ^ 3 * bm1 + (-1 / 2) ^ 3 * b0 +
        (1 / 2) ^ 3 * b1 + (3 / 2) ^ 3 * b2) / 6 = m ^ 2 / 12 ∧
      ((-3 / 2 : ℝ) ^ 4 * bm1 + (-1 / 2) ^ 4 * b0 +
        (1 / 2) ^ 4 * b1 + (3 / 2) ^ 4 * b2) / 24 = 0) ↔
    (bm1 = -coeffB2 m ∧ b0 = -coeffB1 m ∧ b1 = coeffB1 m ∧ b2 = coeffB2 m) := by
  simp only [coeffB1_apply, coeffB2_apply]
  constructor
  · rintro ⟨h0, h1, h2, h3, _⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; exact ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- Moment-matching uniqueness for `b_{q+1/2}` against `imvlNormMoment k (m * h) (m * h)`
($m, h \ne 0$). -/
theorem stag_diff_weights_unique_of_imvlNormMoment {m h : ℝ} (hm : m ≠ 0) (hh : h ≠ 0)
    (bm1 b0 b1 b2 : ℝ) :
    (bm1 + b0 + b1 + b2 = 0 ∧
      (bm1 * (-3 * h / 2) + b0 * (-h / 2) + b1 * (h / 2) + b2 * (3 * h / 2)) / h =
        imvlNormMoment 0 (m * h) (m * h) ∧
      (bm1 * (-3 * h / 2) ^ 2 + b0 * (-h / 2) ^ 2 + b1 * (h / 2) ^ 2 + b2 * (3 * h / 2) ^ 2) /
          (2 * h) = imvlNormMoment 1 (m * h) (m * h) ∧
      (bm1 * (-3 * h / 2) ^ 3 + b0 * (-h / 2) ^ 3 + b1 * (h / 2) ^ 3 + b2 * (3 * h / 2) ^ 3) /
          (6 * h) = imvlNormMoment 2 (m * h) (m * h) ∧
      (bm1 * (-3 * h / 2) ^ 4 + b0 * (-h / 2) ^ 4 + b1 * (h / 2) ^ 4 + b2 * (3 * h / 2) ^ 4) /
          (24 * h) = imvlNormMoment 3 (m * h) (m * h)) ↔
    (bm1 = -coeffB2 m ∧ b0 = -coeffB1 m ∧ b1 = coeffB1 m ∧ b2 = coeffB2 m) := by
  rw [imvlNormMoment_symm_zero hm hh, imvlNormMoment_symm_one, imvlNormMoment_symm_two hm hh,
    imvlNormMoment_symm_three, ← stag_diff_weights_unique m bm1 b0 b1 b2]
  have hf1 : (bm1 * (-3 * h / 2) + b0 * (-h / 2) + b1 * (h / 2) + b2 * (3 * h / 2)) / h =
      (-3 / 2 : ℝ) * bm1 + (-1 / 2) * b0 + (1 / 2) * b1 + (3 / 2) * b2 := by field_simp
  have hf2 : (bm1 * (-3 * h / 2) ^ 2 + b0 * (-h / 2) ^ 2 + b1 * (h / 2) ^ 2 +
      b2 * (3 * h / 2) ^ 2) / (2 * h) =
      (((-3 / 2 : ℝ) ^ 2 * bm1 + (-1 / 2) ^ 2 * b0 +
        (1 / 2) ^ 2 * b1 + (3 / 2) ^ 2 * b2) / 2) * h := by field_simp
  have hf3 : (bm1 * (-3 * h / 2) ^ 3 + b0 * (-h / 2) ^ 3 + b1 * (h / 2) ^ 3 +
      b2 * (3 * h / 2) ^ 3) / (6 * h) =
      (((-3 / 2 : ℝ) ^ 3 * bm1 + (-1 / 2) ^ 3 * b0 +
        (1 / 2) ^ 3 * b1 + (3 / 2) ^ 3 * b2) / 6) * h ^ 2 := by field_simp
  have hf4 : (bm1 * (-3 * h / 2) ^ 4 + b0 * (-h / 2) ^ 4 + b1 * (h / 2) ^ 4 +
      b2 * (3 * h / 2) ^ 4) / (24 * h) =
      (((-3 / 2 : ℝ) ^ 4 * bm1 + (-1 / 2) ^ 4 * b0 +
        (1 / 2) ^ 4 * b1 + (3 / 2) ^ 4 * b2) / 24) * h ^ 3 := by field_simp
  rw [hf1, hf2, hf3, hf4]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩
    have h3' : (((-3 / 2 : ℝ) ^ 3 * bm1 + (-1 / 2) ^ 3 * b0 +
        (1 / 2) ^ 3 * b1 + (3 / 2) ^ 3 * b2) / 6 - m ^ 2 / 12) * h ^ 2 = 0 := by linarith
    exact ⟨h0, h1, (mul_eq_zero.mp h2).resolve_right hh,
      sub_eq_zero.mp ((mul_eq_zero.mp h3').resolve_right (pow_ne_zero 2 hh)),
      (mul_eq_zero.mp h4).resolve_right (pow_ne_zero 3 hh)⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    exact ⟨h0, h1, by rw [h2, zero_mul], by rw [h3], by rw [h4, zero_mul]⟩

end WeightUniqueness

/-! ### 3. Polynomial Moment Formulas up to Degree 9 (Appendix A) -/

section AppendixAMoments

theorem contAvgOp_sum {ι : Type*} (s : Finset ι) (m a2 : ℝ) (F : ι → ℝ → ℝ) (h x : ℝ) :
    contAvgOp m a2 (fun t ↦ ∑ k ∈ s, F k t) h x = ∑ k ∈ s, contAvgOp m a2 (F k) h x := by
  simp only [contAvgOp_apply, Finset.mul_sum, ← Finset.sum_add_distrib]

theorem contNodeDiffOp_sum {ι : Type*} (s : Finset ι) (m : ℝ) (F : ι → ℝ → ℝ) (h x : ℝ) :
    contNodeDiffOp m (fun t ↦ ∑ k ∈ s, F k t) h x = ∑ k ∈ s, contNodeDiffOp m (F k) h x := by
  simp only [contNodeDiffOp_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, Finset.sum_div]

theorem contStagDiffOp_sum {ι : Type*} (s : Finset ι) (m : ℝ) (F : ι → ℝ → ℝ) (h x : ℝ) :
    contStagDiffOp m (fun t ↦ ∑ k ∈ s, F k t) h x = ∑ k ∈ s, contStagDiffOp m (F k) h x := by
  simp only [contStagDiffOp_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, Finset.sum_div]

theorem contAvgOp_const_mul (m a2 c : ℝ) (f : ℝ → ℝ) (h x : ℝ) :
    contAvgOp m a2 (fun t ↦ c * f t) h x = c * contAvgOp m a2 f h x := by
  simp only [contAvgOp_apply]; ring

theorem contNodeDiffOp_const_mul (m c : ℝ) (f : ℝ → ℝ) (h x : ℝ) :
    contNodeDiffOp m (fun t ↦ c * f t) h x = c * contNodeDiffOp m f h x := by
  simp only [contNodeDiffOp_apply]; ring

theorem contStagDiffOp_const_mul (m c : ℝ) (f : ℝ → ℝ) (h x : ℝ) :
    contStagDiffOp m (fun t ↦ c * f t) h x = c * contStagDiffOp m f h x := by
  simp only [contStagDiffOp_apply]; ring

theorem contAvgOp_monom_odd (m a2 h x : ℝ) (j : ℕ) :
    contAvgOp m a2 (fun t ↦ (t - x) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) h x = 0 := by
  simp only [contAvgOp_apply]
  have hodd : Odd (2 * j + 1) := ⟨j, rfl⟩
  rw [show x - 2 * h - x = -(2 * h) by ring, show x - h - x = -h by ring,
    show x + h - x = h by ring, show x + 2 * h - x = 2 * h by ring, sub_self,
    zero_pow (Nat.succ_ne_zero _), zero_div, mul_zero, add_zero, hodd.neg_pow, hodd.neg_pow]
  ring

theorem contNodeDiffOp_monom_even (m h x : ℝ) (j : ℕ) :
    contNodeDiffOp m (fun t ↦ (t - x) ^ (2 * j) / ((2 * j).factorial : ℝ)) h x = 0 := by
  simp only [contNodeDiffOp_apply]
  have hev : Even (2 * j) := ⟨j, by ring⟩
  rw [show x + 2 * h - x = 2 * h by ring, show x + h - x = h by ring,
    show x - h - x = -h by ring, show x - 2 * h - x = -(2 * h) by ring,
    hev.neg_pow, hev.neg_pow]
  ring

theorem contStagDiffOp_monom_even (m h x : ℝ) (j : ℕ) :
    contStagDiffOp m (fun t ↦ (t - x) ^ (2 * j) / ((2 * j).factorial : ℝ)) h x = 0 := by
  simp only [contStagDiffOp_apply]
  have hev : Even (2 * j) := ⟨j, by ring⟩
  rw [show x + 3 * h / 2 - x = 3 * h / 2 by ring, show x + h / 2 - x = h / 2 by ring,
    show x - h / 2 - x = -(h / 2) by ring, show x - 3 * h / 2 - x = -(3 * h / 2) by ring,
    hev.neg_pow, hev.neg_pow]
  ring

/-- Polynomial moment expansion `\eqref{A-1}` for $\mathcal{A}(m, a_2)$ up to degree $8$. -/
theorem contAvgOp_poly8 (m a2 h x : ℝ) (c : ℕ → ℝ) :
    contAvgOp m a2 (fun t ↦ ∑ k ∈ Finset.range 9, c k * ((t - x) ^ k / (k.factorial : ℝ))) h x =
      (2 * coeffA2 a2 + 2 * coeffA1 m a2 + coeffA0 m a2) * c 0 +
        (4 * coeffA2 a2 + coeffA1 m a2) * h ^ 2 * c 2 +
        (4 / 3 * coeffA2 a2 + 1 / 12 * coeffA1 m a2) * h ^ 4 * c 4 +
        (8 / 45 * coeffA2 a2 + 1 / 360 * coeffA1 m a2) * h ^ 6 * c 6 +
        (4 / 315 * coeffA2 a2 + 1 / 20160 * coeffA1 m a2) * h ^ 8 * c 8 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    contAvgOp_apply, Nat.factorial]
  ring

theorem contAvgOp_poly8_eq (m a2 h x : ℝ) (c : ℕ → ℝ) :
    contAvgOp m a2 (fun t ↦ ∑ k ∈ Finset.range 9, c k * ((t - x) ^ k / (k.factorial : ℝ))) h x =
      c 0 + (m ^ 2 / 12) * h ^ 2 * c 2 + (a2 + m ^ 2 / 144) * h ^ 4 * c 4 +
        (a2 / 6 + m ^ 2 / 4320) * h ^ 6 * c 6 + ((3024 * a2 + m ^ 2) / 241920) * h ^ 8 * c 8 := by
  rw [contAvgOp_poly8, coeffA0_apply, coeffA1_apply, coeffA2_apply]
  ring

theorem contAvgOp_monom_zero (m a2 h x : ℝ) :
    contAvgOp m a2 (fun t ↦ (t - x) ^ 0 / ((0 : ℕ).factorial : ℝ)) h x = 1 := by
  simpa using contAvgOp_poly8_eq m a2 h x (fun k ↦ if k = 0 then 1 else 0)

theorem contAvgOp_monom_two (m a2 h x : ℝ) :
    contAvgOp m a2 (fun t ↦ (t - x) ^ 2 / ((2 : ℕ).factorial : ℝ)) h x =
      (4 * coeffA2 a2 + coeffA1 m a2) * h ^ 2 := by
  simpa using contAvgOp_poly8 m a2 h x (fun k ↦ if k = 2 then 1 else 0)

theorem contAvgOp_monom_four (m a2 h x : ℝ) :
    contAvgOp m a2 (fun t ↦ (t - x) ^ 4 / ((4 : ℕ).factorial : ℝ)) h x =
      (4 / 3 * coeffA2 a2 + 1 / 12 * coeffA1 m a2) * h ^ 4 := by
  simpa using contAvgOp_poly8 m a2 h x (fun k ↦ if k = 4 then 1 else 0)

theorem contAvgOp_monom_six (m a2 h x : ℝ) :
    contAvgOp m a2 (fun t ↦ (t - x) ^ 6 / ((6 : ℕ).factorial : ℝ)) h x =
      (8 / 45 * coeffA2 a2 + 1 / 360 * coeffA1 m a2) * h ^ 6 := by
  simpa using contAvgOp_poly8 m a2 h x (fun k ↦ if k = 6 then 1 else 0)

theorem contAvgOp_monom_eight (m a2 h x : ℝ) :
    contAvgOp m a2 (fun t ↦ (t - x) ^ 8 / ((8 : ℕ).factorial : ℝ)) h x =
      (4 / 315 * coeffA2 a2 + 1 / 20160 * coeffA1 m a2) * h ^ 8 := by
  simpa using contAvgOp_poly8 m a2 h x (fun k ↦ if k = 8 then 1 else 0)

/-- Corrected polynomial moment expansion `\eqref{A-2}` for $\mathcal{H}(m)$ up to degree $9$
(without the spurious factor of $h$). -/
theorem contNodeDiffOp_poly9 {m h x : ℝ} (hh : h ≠ 0) (c : ℕ → ℝ) :
    contNodeDiffOp m
        (fun t ↦ ∑ k ∈ Finset.range 10, c k * ((t - x) ^ k / (k.factorial : ℝ))) h x =
      (2 * coeffD1 m + 4 * coeffD2 m) * c 1 +
        (1 / 3 * coeffD1 m + 8 / 3 * coeffD2 m) * h ^ 2 * c 3 +
        (1 / 60 * coeffD1 m + 8 / 15 * coeffD2 m) * h ^ 4 * c 5 +
        (1 / 2520 * coeffD1 m + 16 / 315 * coeffD2 m) * h ^ 6 * c 7 +
        (1 / 181440 * coeffD1 m + 8 / 2835 * coeffD2 m) * h ^ 8 * c 9 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    contNodeDiffOp_apply, Nat.factorial]
  field_simp; ring

theorem contNodeDiffOp_poly9_eq {m h x : ℝ} (hh : h ≠ 0) (c : ℕ → ℝ) :
    contNodeDiffOp m
        (fun t ↦ ∑ k ∈ Finset.range 10, c k * ((t - x) ^ k / (k.factorial : ℝ))) h x =
      c 1 + (m ^ 2 / 12) * h ^ 2 * c 3 + (m ^ 2 / 48 - 1 / 30) * h ^ 4 * c 5 +
        ((21 * m ^ 2 - 40) / 10080) * h ^ 6 * c 7 +
        ((85 * m ^ 2 - 168) / 725760) * h ^ 8 * c 9 := by
  rw [contNodeDiffOp_poly9 hh, coeffD1_apply, coeffD2_apply]
  ring

theorem contNodeDiffOp_monom_one {m h x : ℝ} (hh : h ≠ 0) :
    contNodeDiffOp m (fun t ↦ (t - x) ^ 1 / ((1 : ℕ).factorial : ℝ)) h x = 1 := by
  simpa using contNodeDiffOp_poly9_eq (x := x) hh (fun k ↦ if k = 1 then 1 else 0)

theorem contNodeDiffOp_monom_three {m h x : ℝ} (hh : h ≠ 0) :
    contNodeDiffOp m (fun t ↦ (t - x) ^ 3 / ((3 : ℕ).factorial : ℝ)) h x =
      (m ^ 2 / 12) * h ^ 2 := by
  simpa using contNodeDiffOp_poly9_eq (x := x) hh (fun k ↦ if k = 3 then 1 else 0)

theorem contNodeDiffOp_monom_five {m h x : ℝ} (hh : h ≠ 0) :
    contNodeDiffOp m (fun t ↦ (t - x) ^ 5 / ((5 : ℕ).factorial : ℝ)) h x =
      (m ^ 2 / 48 - 1 / 30) * h ^ 4 := by
  simpa using contNodeDiffOp_poly9_eq (x := x) hh (fun k ↦ if k = 5 then 1 else 0)

theorem contNodeDiffOp_monom_seven {m h x : ℝ} (hh : h ≠ 0) :
    contNodeDiffOp m (fun t ↦ (t - x) ^ 7 / ((7 : ℕ).factorial : ℝ)) h x =
      ((21 * m ^ 2 - 40) / 10080) * h ^ 6 := by
  simpa using contNodeDiffOp_poly9_eq (x := x) hh (fun k ↦ if k = 7 then 1 else 0)

theorem contNodeDiffOp_monom_nine {m h x : ℝ} (hh : h ≠ 0) :
    contNodeDiffOp m (fun t ↦ (t - x) ^ 9 / ((9 : ℕ).factorial : ℝ)) h x =
      ((85 * m ^ 2 - 168) / 725760) * h ^ 8 := by
  simpa using contNodeDiffOp_poly9_eq (x := x) hh (fun k ↦ if k = 9 then 1 else 0)

/-- Corrected polynomial moment expansion `\eqref{B-1}` for $\delta(m)$ up to degree $9$
(including $b_1$ in the cubic term and without the spurious factors of $2$ and $h$). -/
theorem contStagDiffOp_poly9 {m h x : ℝ} (hh : h ≠ 0) (c : ℕ → ℝ) :
    contStagDiffOp m
        (fun t ↦ ∑ k ∈ Finset.range 10, c k * ((t - x) ^ k / (k.factorial : ℝ))) h x =
      (coeffB1 m + 3 * coeffB2 m) * c 1 +
        (1 / 24 * coeffB1 m + 9 / 8 * coeffB2 m) * h ^ 2 * c 3 +
        (1 / 1920 * coeffB1 m + 81 / 640 * coeffB2 m) * h ^ 4 * c 5 +
        (1 / 322560 * coeffB1 m + 243 / 35840 * coeffB2 m) * h ^ 6 * c 7 +
        (1 / 92897280 * coeffB1 m + 243 / 1146880 * coeffB2 m) * h ^ 8 * c 9 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    contStagDiffOp_apply, Nat.factorial]
  field_simp; ring

theorem contStagDiffOp_poly9_eq {m h x : ℝ} (hh : h ≠ 0) (c : ℕ → ℝ) :
    contStagDiffOp m
        (fun t ↦ ∑ k ∈ Finset.range 10, c k * ((t - x) ^ k / (k.factorial : ℝ))) h x =
      c 1 + (m ^ 2 / 12) * h ^ 2 * c 3 + (m ^ 2 / 96 - 3 / 640) * h ^ 4 * c 5 +
        ((91 * m ^ 2 - 45) / 161280) * h ^ 6 * c 7 +
        ((1640 * m ^ 2 - 819) / 92897280) * h ^ 8 * c 9 := by
  rw [contStagDiffOp_poly9 hh, coeffB1_apply, coeffB2_apply]
  ring

theorem contStagDiffOp_monom_one {m h x : ℝ} (hh : h ≠ 0) :
    contStagDiffOp m (fun t ↦ (t - x) ^ 1 / ((1 : ℕ).factorial : ℝ)) h x = 1 := by
  simpa using contStagDiffOp_poly9_eq (x := x) hh (fun k ↦ if k = 1 then 1 else 0)

theorem contStagDiffOp_monom_three {m h x : ℝ} (hh : h ≠ 0) :
    contStagDiffOp m (fun t ↦ (t - x) ^ 3 / ((3 : ℕ).factorial : ℝ)) h x =
      (m ^ 2 / 12) * h ^ 2 := by
  simpa using contStagDiffOp_poly9_eq (x := x) hh (fun k ↦ if k = 3 then 1 else 0)

theorem contStagDiffOp_monom_five {m h x : ℝ} (hh : h ≠ 0) :
    contStagDiffOp m (fun t ↦ (t - x) ^ 5 / ((5 : ℕ).factorial : ℝ)) h x =
      (m ^ 2 / 96 - 3 / 640) * h ^ 4 := by
  simpa using contStagDiffOp_poly9_eq (x := x) hh (fun k ↦ if k = 5 then 1 else 0)

theorem contStagDiffOp_monom_seven {m h x : ℝ} (hh : h ≠ 0) :
    contStagDiffOp m (fun t ↦ (t - x) ^ 7 / ((7 : ℕ).factorial : ℝ)) h x =
      ((91 * m ^ 2 - 45) / 161280) * h ^ 6 := by
  simpa using contStagDiffOp_poly9_eq (x := x) hh (fun k ↦ if k = 7 then 1 else 0)

theorem contStagDiffOp_monom_nine {m h x : ℝ} (hh : h ≠ 0) :
    contStagDiffOp m (fun t ↦ (t - x) ^ 9 / ((9 : ℕ).factorial : ℝ)) h x =
      ((1640 * m ^ 2 - 819) / 92897280) * h ^ 8 := by
  simpa using contStagDiffOp_poly9_eq (x := x) hh (fun k ↦ if k = 9 then 1 else 0)

end AppendixAMoments

/-! ### 4. Quantitative Truncation Error Bounds and HOS1–HOS4 Specializations -/

section TruncationErrors

private lemma taylor_stencil_err {f : ℝ → ℝ} {a b x h s y M : ℝ} {N : ℕ}
    (hh : 0 < h) (ha : a ≤ x - 2 * h) (hb : x + 2 * h ≤ b) (hs : |s| ≤ 2) (hy : y = x + s * h)
    (hf : ContDiffOn ℝ (N + 1) f (Set.Icc a b))
    (hM : ∀ t ∈ Set.Icc a b, |iteratedDerivWithin (N + 1) f (Set.Icc a b) t| ≤ M)
    {c : ℝ} (hc : |s| ^ (N + 1) = c) :
    |f y - ∑ k ∈ Finset.range (N + 1),
      iteratedDerivWithin k f (Set.Icc a b) x * ((y - x) ^ k / (k.factorial : ℝ))| ≤
      M * ((c * h ^ (N + 1)) / ((N + 1).factorial : ℝ)) := by
  subst hy hc
  have hsh : |s * h| ≤ 2 * h := by
    rw [abs_mul, abs_of_pos hh]; exact mul_le_mul_of_nonneg_right hs hh.le
  have hmem : x + s * h ∈ Set.Icc a b := by
    have hbd := abs_le.mp hsh; exact ⟨by linarith, by linarith⟩
  have hres := taylorWithin_sub_sum_abs_le (x := x) (y := x + s * h) (by linarith : a < b) hf
    ⟨by linarith, by linarith⟩ hmem hM
  have habs : |x + s * h - x| = |s| * h := by
    rw [show x + s * h - x = s * h by ring, abs_mul, abs_of_pos hh]
  rwa [habs, mul_pow] at hres

private lemma abs_four_linear_le {c1 c2 c3 c4 e1 e2 e3 e4 B : ℝ}
    (h : |c1| * |e1| + |c2| * |e2| + |c3| * |e3| + |c4| * |e4| ≤ B) :
    |c1 * e1 + c2 * e2 + c3 * e3 + c4 * e4| ≤ B :=
  (abs_add_le (c1 * e1 + c2 * e2 + c3 * e3) (c4 * e4)).trans
    ((add_le_add ((abs_add_le (c1 * e1 + c2 * e2) (c3 * e3)).trans
      (add_le_add (abs_add_le (c1 * e1) (c2 * e2)) le_rfl)) le_rfl).trans
      (by simpa only [← abs_mul] using h))

private lemma abs_four_signed_le {c1 c2 c3 c4 e1 e2 e3 e4 B : ℝ}
    (h : |c1| * |e1| + |c2| * |e2| + |c3| * |e3| + |c4| * |e4| ≤ B) :
    |c1 * e1 + c2 * e2 - c3 * e3 - c4 * e4| ≤ B := by
  rw [show c1 * e1 + c2 * e2 - c3 * e3 - c4 * e4 =
    c1 * e1 + c2 * e2 + (-c3) * e3 + (-c4) * e4 by ring]
  exact abs_four_linear_le (by simpa only [abs_neg] using h)

private lemma contAvgOp_taylor_abs_le {v : ℝ → ℝ} {a b m a2 h x M : ℝ} {N : ℕ}
    (hh : 0 < h) (ha : a ≤ x - 2 * h) (hb : x + 2 * h ≤ b)
    (hv : ContDiffOn ℝ (N + 1) v (Set.Icc a b))
    (hM : ∀ t ∈ Set.Icc a b, |iteratedDerivWithin (N + 1) v (Set.Icc a b) t| ≤ M) :
    |contAvgOp m a2 v h x -
      contAvgOp m a2 (fun t ↦ ∑ k ∈ Finset.range (N + 1),
        iteratedDerivWithin k v (Set.Icc a b) x * ((t - x) ^ k / (k.factorial : ℝ))) h x| ≤
      (2 * |coeffA2 a2| * 2 ^ (N + 1) + 2 * |coeffA1 m a2|) / ((N + 1).factorial : ℝ) *
        M * h ^ (N + 1) := by
  let pv : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range (N + 1),
    iteratedDerivWithin k v (Set.Icc a b) x * ((t - x) ^ k / (k.factorial : ℝ))
  have rm2 := taylor_stencil_err (s := -2) hh ha hb (by norm_num) (by ring : x - 2 * h = _) hv hM
    (by rw [show |(-2 : ℝ)| = 2 by norm_num])
  have rm1 := taylor_stencil_err (s := -1) hh ha hb (by norm_num) (by ring : x - h = _) hv hM
    (by rw [show |(-1 : ℝ)| = 1 by norm_num, one_pow])
  have rp1 := taylor_stencil_err (s := 1) hh ha hb (by norm_num) (by ring : x + h = _) hv hM
    (by rw [abs_one, one_pow])
  have rp2 := taylor_stencil_err (s := 2) hh ha hb (by norm_num) (by ring : x + 2 * h = _) hv hM
    (by rw [show |(2 : ℝ)| = 2 by norm_num])
  have hx0 : pv x = v x := by
    dsimp only [pv]; rw [Finset.sum_range_succ']; simp [sub_self]
  rw [show contAvgOp m a2 v h x - contAvgOp m a2 pv h x =
    coeffA2 a2 * (v (x - 2 * h) - pv (x - 2 * h)) + coeffA1 m a2 * (v (x - h) - pv (x - h)) +
      coeffA1 m a2 * (v (x + h) - pv (x + h)) + coeffA2 a2 * (v (x + 2 * h) - pv (x + 2 * h))
    by simp only [contAvgOp_apply, hx0]; ring]
  refine abs_four_linear_le ((add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left rm2 (abs_nonneg (coeffA2 a2)))
    (mul_le_mul_of_nonneg_left rm1 (abs_nonneg (coeffA1 m a2))))
    (mul_le_mul_of_nonneg_left rp1 (abs_nonneg (coeffA1 m a2))))
    (mul_le_mul_of_nonneg_left rp2 (abs_nonneg (coeffA2 a2)))).trans_eq (by ring))

private lemma contNodeDiffOp_taylor_abs_le {w : ℝ → ℝ} {a b m h x M : ℝ} {N : ℕ}
    (hh : 0 < h) (ha : a ≤ x - 2 * h) (hb : x + 2 * h ≤ b)
    (hw : ContDiffOn ℝ (N + 2) w (Set.Icc a b))
    (hM : ∀ t ∈ Set.Icc a b, |iteratedDerivWithin (N + 2) w (Set.Icc a b) t| ≤ M) :
    |contNodeDiffOp m w h x -
      contNodeDiffOp m (fun t ↦ ∑ k ∈ Finset.range (N + 2),
        iteratedDerivWithin k w (Set.Icc a b) x * ((t - x) ^ k / (k.factorial : ℝ))) h x| ≤
      (2 * |coeffD2 m| * 2 ^ (N + 2) + 2 * |coeffD1 m|) / ((N + 2).factorial : ℝ) *
        M * h ^ (N + 1) := by
  let pw : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range (N + 2),
    iteratedDerivWithin k w (Set.Icc a b) x * ((t - x) ^ k / (k.factorial : ℝ))
  have rp2 := taylor_stencil_err (N := N + 1) (s := 2) hh ha hb (by norm_num)
    (by ring : x + 2 * h = _) hw hM (by rw [show |(2 : ℝ)| = 2 by norm_num])
  have rp1 := taylor_stencil_err (N := N + 1) (s := 1) hh ha hb (by norm_num)
    (by ring : x + h = _) hw hM (by rw [abs_one, one_pow])
  have rm1 := taylor_stencil_err (N := N + 1) (s := -1) hh ha hb (by norm_num)
    (by ring : x - h = _) hw hM (by rw [show |(-1 : ℝ)| = 1 by norm_num, one_pow])
  have rm2 := taylor_stencil_err (N := N + 1) (s := -2) hh ha hb (by norm_num)
    (by ring : x - 2 * h = _) hw hM (by rw [show |(-2 : ℝ)| = 2 by norm_num])
  rw [show contNodeDiffOp m w h x - contNodeDiffOp m pw h x =
    (coeffD2 m * (w (x + 2 * h) - pw (x + 2 * h)) + coeffD1 m * (w (x + h) - pw (x + h)) -
      coeffD1 m * (w (x - h) - pw (x - h)) - coeffD2 m * (w (x - 2 * h) - pw (x - 2 * h))) / h
    by simp only [contNodeDiffOp_apply]; ring, abs_div, abs_of_pos hh]
  dsimp only [pw]
  refine (div_le_div_of_nonneg_right (abs_four_signed_le (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left rp2 (abs_nonneg (coeffD2 m)))
    (mul_le_mul_of_nonneg_left rp1 (abs_nonneg (coeffD1 m))))
    (mul_le_mul_of_nonneg_left rm1 (abs_nonneg (coeffD1 m))))
    (mul_le_mul_of_nonneg_left rm2 (abs_nonneg (coeffD2 m))))) hh.le).trans_eq ?_
  have hne := hh.ne'
  rw [show N + 1 + 1 = N + 2 by ring, pow_succ h (N + 1)]; field_simp; ring

private lemma contStagDiffOp_taylor_abs_le {w : ℝ → ℝ} {a b m h x M : ℝ} {N : ℕ}
    (hh : 0 < h) (ha : a ≤ x - 2 * h) (hb : x + 2 * h ≤ b)
    (hw : ContDiffOn ℝ (N + 2) w (Set.Icc a b))
    (hM : ∀ t ∈ Set.Icc a b, |iteratedDerivWithin (N + 2) w (Set.Icc a b) t| ≤ M) :
    |contStagDiffOp m w h x -
      contStagDiffOp m (fun t ↦ ∑ k ∈ Finset.range (N + 2),
        iteratedDerivWithin k w (Set.Icc a b) x * ((t - x) ^ k / (k.factorial : ℝ))) h x| ≤
      (2 * |coeffB2 m| * (3 / 2 : ℝ) ^ (N + 2) + 2 * |coeffB1 m| * (1 / 2 : ℝ) ^ (N + 2)) /
        ((N + 2).factorial : ℝ) * M * h ^ (N + 1) := by
  let pw : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range (N + 2),
    iteratedDerivWithin k w (Set.Icc a b) x * ((t - x) ^ k / (k.factorial : ℝ))
  have rp3 := taylor_stencil_err (N := N + 1) (s := 3 / 2) hh ha hb (by norm_num)
    (by ring : x + 3 * h / 2 = _) hw hM (by rw [abs_of_nonneg (by norm_num)])
  have rp1 := taylor_stencil_err (N := N + 1) (s := 1 / 2) hh ha hb (by norm_num)
    (by ring : x + h / 2 = _) hw hM (by rw [abs_of_nonneg (by norm_num)])
  have rm1 := taylor_stencil_err (N := N + 1) (s := -(1 / 2)) hh ha hb (by norm_num)
    (by ring : x - h / 2 = _) hw hM (by rw [abs_neg, abs_of_nonneg (by norm_num)])
  have rm3 := taylor_stencil_err (N := N + 1) (s := -(3 / 2)) hh ha hb (by norm_num)
    (by ring : x - 3 * h / 2 = _) hw hM (by rw [abs_neg, abs_of_nonneg (by norm_num)])
  rw [show contStagDiffOp m w h x - contStagDiffOp m pw h x =
    (coeffB2 m * (w (x + 3 * h / 2) - pw (x + 3 * h / 2)) +
      coeffB1 m * (w (x + h / 2) - pw (x + h / 2)) -
      coeffB1 m * (w (x - h / 2) - pw (x - h / 2)) -
      coeffB2 m * (w (x - 3 * h / 2) - pw (x - 3 * h / 2))) / h
    by simp only [contStagDiffOp_apply]; ring, abs_div, abs_of_pos hh]
  dsimp only [pw]
  refine (div_le_div_of_nonneg_right (abs_four_signed_le (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left rp3 (abs_nonneg (coeffB2 m)))
    (mul_le_mul_of_nonneg_left rp1 (abs_nonneg (coeffB1 m))))
    (mul_le_mul_of_nonneg_left rm1 (abs_nonneg (coeffB1 m))))
    (mul_le_mul_of_nonneg_left rm3 (abs_nonneg (coeffB2 m))))) hh.le).trans_eq ?_
  have hne := hh.ne'
  rw [show N + 1 + 1 = N + 2 by ring, pow_succ h (N + 1)]; field_simp; ring

private lemma contAvgOp_derivWithin_eq_deriv {w : ℝ → ℝ} {n : ℕ} {m a2 h x : ℝ}
    (hh : 0 < h) (hw : ContDiff ℝ (n + 1) w) :
    contAvgOp m a2 (derivWithin w (Set.Icc (x - 2 * h) (x + 2 * h))) h x =
      contAvgOp m a2 (deriv w) h x := by
  have hu := uniqueDiffOn_Icc (by linarith : x - 2 * h < x + 2 * h)
  have hd : ∀ t ∈ Set.Icc (x - 2 * h) (x + 2 * h),
      derivWithin w (Set.Icc (x - 2 * h) (x + 2 * h)) t = deriv w t := fun t ht ↦
    (hw.differentiable (by simp)).differentiableAt.hasDerivAt.hasDerivWithinAt.derivWithin
      (hu t ht)
  simp only [contAvgOp_apply, hd (x - 2 * h) ⟨le_rfl, by linarith⟩,
    hd (x - h) ⟨by linarith, by linarith⟩, hd x ⟨by linarith, by linarith⟩,
    hd (x + h) ⟨by linarith, by linarith⟩, hd (x + 2 * h) ⟨by linarith, le_rfl⟩]

private lemma iteratedDerivWithin_Icc_eq_iteratedDeriv {w : ℝ → ℝ} {n k : ℕ} {h x t : ℝ}
    (hh : 0 < h) (hw : ContDiff ℝ n w) (hkn : k ≤ n)
    (ht : t ∈ Set.Icc (x - 2 * h) (x + 2 * h)) :
    iteratedDerivWithin k w (Set.Icc (x - 2 * h) (x + 2 * h)) t = iteratedDeriv k w t :=
  iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
    (hw.contDiffAt.of_le (by exact_mod_cast hkn)) ht

private lemma derivWithin_contDiff_bound {w : ℝ → ℝ} {a b M : ℝ} {N : ℕ}
    (hab : a < b) (hw : ContDiffOn ℝ (N + 2) w (Set.Icc a b))
    (hM : ∀ t ∈ Set.Icc a b, |iteratedDerivWithin (N + 2) w (Set.Icc a b) t| ≤ M) :
    ContDiffOn ℝ (N + 1) (derivWithin w (Set.Icc a b)) (Set.Icc a b) ∧
      ∀ t ∈ Set.Icc a b,
        |iteratedDerivWithin (N + 1) (derivWithin w (Set.Icc a b)) (Set.Icc a b) t| ≤ M := by
  refine ⟨hw.derivWithin (uniqueDiffOn_Icc hab) le_rfl, fun t ht ↦ ?_⟩
  rw [← congrArg (· t) (iteratedDerivWithin_succ' (n := N + 1) (f := w) (s := Set.Icc a b))]
  exact hM t ht

private lemma Icc_iteratedDerivWithin_le {w : ℝ → ℝ} {k : ℕ} {h x M : ℝ}
    (hh : 0 < h) (hw : ContDiff ℝ k w)
    (hM : ∀ t ∈ Set.Icc (x - 2 * h) (x + 2 * h), |iteratedDeriv k w t| ≤ M) :
    ∀ t ∈ Set.Icc (x - 2 * h) (x + 2 * h),
      |iteratedDerivWithin k w (Set.Icc (x - 2 * h) (x + 2 * h)) t| ≤ M := fun t ht ↦ by
  rw [iteratedDerivWithin_Icc_eq_iteratedDeriv hh hw le_rfl ht]; exact hM t ht

/-- Quantitative node-centered truncation error expansion up to $O(h^8) + O(h^9)$ on $[a, b]$,
proving the exact $h^8$ leading coefficient $(4536 a_2 - 41 m^2 + 84)/362880$. -/
theorem contAvgOp_sub_contNodeDiffOp_expansion_on {w : ℝ → ℝ} {a b m a2 h x M : ℝ}
    (hh : 0 < h) (ha : a ≤ x - 2 * h) (hb : x + 2 * h ≤ b)
    (hw : ContDiffOn ℝ 10 w (Set.Icc a b))
    (hM : ∀ t ∈ Set.Icc a b, |iteratedDerivWithin 10 w (Set.Icc a b) t| ≤ M) :
    |contAvgOp m a2 (derivWithin w (Set.Icc a b)) h x - contNodeDiffOp m w h x -
      ((1 / 30 + a2 - m ^ 2 / 72) * h ^ 4 * iteratedDerivWithin 5 w (Set.Icc a b) x +
        ((15 + 630 * a2 - 7 * m ^ 2) / 3780) * h ^ 6 * iteratedDerivWithin 7 w (Set.Icc a b) x +
        ((4536 * a2 - 41 * m ^ 2 + 84) / 362880) * h ^ 8 *
          iteratedDerivWithin 9 w (Set.Icc a b) x)| ≤
      ((8 / 2835 * |coeffA2 a2| + 1 / 181440 * |coeffA1 m a2|) +
        (8 / 14175 * |coeffD2 m| + 1 / 1814400 * |coeffD1 m|)) * M * h ^ 9 := by
  obtain ⟨hv, hMv⟩ := derivWithin_contDiff_bound (by linarith) hw hM
  have hA := contAvgOp_taylor_abs_le (N := 8) (m := m) (a2 := a2) hh ha hb hv hMv
  have hN := contNodeDiffOp_taylor_abs_le (N := 8) (m := m) hh ha hb hw hM
  rw [contAvgOp_poly8_eq] at hA
  simp_rw [← congrArg (· x) (iteratedDerivWithin_succ' (f := w) (s := Set.Icc a b))] at hA
  rw [contNodeDiffOp_poly9_eq hh.ne'] at hN
  set d := fun k ↦ iteratedDerivWithin k w (Set.Icc a b) x
  set pA := d 1 + (m ^ 2 / 12) * h ^ 2 * d 3 + (a2 + m ^ 2 / 144) * h ^ 4 * d 5 +
    (a2 / 6 + m ^ 2 / 4320) * h ^ 6 * d 7 + ((3024 * a2 + m ^ 2) / 241920) * h ^ 8 * d 9
  set pN := d 1 + (m ^ 2 / 12) * h ^ 2 * d 3 + (m ^ 2 / 48 - 1 / 30) * h ^ 4 * d 5 +
    ((21 * m ^ 2 - 40) / 10080) * h ^ 6 * d 7 + ((85 * m ^ 2 - 168) / 725760) * h ^ 8 * d 9
  rw [show contAvgOp m a2 (derivWithin w (Set.Icc a b)) h x - contNodeDiffOp m w h x -
      ((1 / 30 + a2 - m ^ 2 / 72) * h ^ 4 * d 5 + ((15 + 630 * a2 - 7 * m ^ 2) / 3780) * h ^ 6 *
        d 7 + ((4536 * a2 - 41 * m ^ 2 + 84) / 362880) * h ^ 8 * d 9) =
      (contAvgOp m a2 (derivWithin w (Set.Icc a b)) h x - pA) - (contNodeDiffOp m w h x - pN)
    by dsimp only [pA, pN]; ring]
  refine (abs_sub _ _).trans ((add_le_add hA hN).trans_eq ?_)
  norm_num [Nat.factorial]; ring

/-- Quantitative node-centered truncation error expansion up to $O(h^8) + O(h^9)$ on
$\mathbb{R}$. -/
theorem contAvgOp_sub_contNodeDiffOp_expansion {w : ℝ → ℝ} {m a2 h x M : ℝ}
    (hh : 0 < h) (hw : ContDiff ℝ 10 w)
    (hM : ∀ t ∈ Set.Icc (x - 2 * h) (x + 2 * h), |iteratedDeriv 10 w t| ≤ M) :
    |contAvgOp m a2 (deriv w) h x - contNodeDiffOp m w h x -
      ((1 / 30 + a2 - m ^ 2 / 72) * h ^ 4 * iteratedDeriv 5 w x +
        ((15 + 630 * a2 - 7 * m ^ 2) / 3780) * h ^ 6 * iteratedDeriv 7 w x +
        ((4536 * a2 - 41 * m ^ 2 + 84) / 362880) * h ^ 8 * iteratedDeriv 9 w x)| ≤
      ((8 / 2835 * |coeffA2 a2| + 1 / 181440 * |coeffA1 m a2|) +
        (8 / 14175 * |coeffD2 m| + 1 / 1814400 * |coeffD1 m|)) * M * h ^ 9 := by
  have hx : x ∈ Set.Icc (x - 2 * h) (x + 2 * h) := ⟨by linarith, by linarith⟩
  have h1 := contAvgOp_sub_contNodeDiffOp_expansion_on hh le_rfl le_rfl
    (hw.contDiffOn (s := Set.Icc (x - 2 * h) (x + 2 * h))) (m := m) (a2 := a2)
    (Icc_iteratedDerivWithin_le hh hw hM)
  rwa [contAvgOp_derivWithin_eq_deriv hh hw,
    iteratedDerivWithin_Icc_eq_iteratedDeriv hh hw (by norm_num) hx,
    iteratedDerivWithin_Icc_eq_iteratedDeriv hh hw (by norm_num) hx,
    iteratedDerivWithin_Icc_eq_iteratedDeriv hh hw (by norm_num) hx] at h1

/-- Quantitative staggered truncation error expansion up to $O(h^8) + O(h^9)$ on $[a, b]$,
proving the exact $h^8$ leading coefficient $a_2/80 - 157 m^2/11612160 + 13/1474560$. -/
theorem contAvgOp_sub_contStagDiffOp_expansion_on {w : ℝ → ℝ} {a b m a2 h x M : ℝ}
    (hh : 0 < h) (ha : a ≤ x - 2 * h) (hb : x + 2 * h ≤ b)
    (hw : ContDiffOn ℝ 10 w (Set.Icc a b))
    (hM : ∀ t ∈ Set.Icc a b, |iteratedDerivWithin 10 w (Set.Icc a b) t| ≤ M) :
    |contAvgOp m a2 (derivWithin w (Set.Icc a b)) h x - contStagDiffOp m w h x -
      ((3 / 640 - m ^ 2 / 288 + a2) * h ^ 4 * iteratedDerivWithin 5 w (Set.Icc a b) x +
        ((135 + 80640 * a2 - 161 * m ^ 2) / 483840) * h ^ 6 *
          iteratedDerivWithin 7 w (Set.Icc a b) x +
        (a2 / 80 - 157 * m ^ 2 / 11612160 + 13 / 1474560) * h ^ 8 *
          iteratedDerivWithin 9 w (Set.Icc a b) x)| ≤
      ((8 / 2835 * |coeffA2 a2| + 1 / 181440 * |coeffA1 m a2|) +
        (729 / 22937600 * |coeffB2 m| + 1 / 1857945600 * |coeffB1 m|)) * M * h ^ 9 := by
  obtain ⟨hv, hMv⟩ := derivWithin_contDiff_bound (by linarith) hw hM
  have hA := contAvgOp_taylor_abs_le (N := 8) (m := m) (a2 := a2) hh ha hb hv hMv
  have hS := contStagDiffOp_taylor_abs_le (N := 8) (m := m) hh ha hb hw hM
  rw [contAvgOp_poly8_eq] at hA
  simp_rw [← congrArg (· x) (iteratedDerivWithin_succ' (f := w) (s := Set.Icc a b))] at hA
  rw [contStagDiffOp_poly9_eq hh.ne'] at hS
  set d := fun k ↦ iteratedDerivWithin k w (Set.Icc a b) x
  set pA := d 1 + (m ^ 2 / 12) * h ^ 2 * d 3 + (a2 + m ^ 2 / 144) * h ^ 4 * d 5 +
    (a2 / 6 + m ^ 2 / 4320) * h ^ 6 * d 7 + ((3024 * a2 + m ^ 2) / 241920) * h ^ 8 * d 9
  set pS := d 1 + (m ^ 2 / 12) * h ^ 2 * d 3 + (m ^ 2 / 96 - 3 / 640) * h ^ 4 * d 5 +
    ((91 * m ^ 2 - 45) / 161280) * h ^ 6 * d 7 +
    ((1640 * m ^ 2 - 819) / 92897280) * h ^ 8 * d 9
  rw [show contAvgOp m a2 (derivWithin w (Set.Icc a b)) h x - contStagDiffOp m w h x -
      ((3 / 640 - m ^ 2 / 288 + a2) * h ^ 4 * d 5 + ((135 + 80640 * a2 - 161 * m ^ 2) / 483840) *
        h ^ 6 * d 7 + (a2 / 80 - 157 * m ^ 2 / 11612160 + 13 / 1474560) * h ^ 8 * d 9) =
      (contAvgOp m a2 (derivWithin w (Set.Icc a b)) h x - pA) - (contStagDiffOp m w h x - pS)
    by dsimp only [pA, pS]; ring]
  refine (abs_sub _ _).trans ((add_le_add hA hS).trans_eq ?_)
  norm_num [Nat.factorial]; ring

/-- Quantitative staggered truncation error expansion up to $O(h^8) + O(h^9)$ on $\mathbb{R}$. -/
theorem contAvgOp_sub_contStagDiffOp_expansion {w : ℝ → ℝ} {m a2 h x M : ℝ}
    (hh : 0 < h) (hw : ContDiff ℝ 10 w)
    (hM : ∀ t ∈ Set.Icc (x - 2 * h) (x + 2 * h), |iteratedDeriv 10 w t| ≤ M) :
    |contAvgOp m a2 (deriv w) h x - contStagDiffOp m w h x -
      ((3 / 640 - m ^ 2 / 288 + a2) * h ^ 4 * iteratedDeriv 5 w x +
        ((135 + 80640 * a2 - 161 * m ^ 2) / 483840) * h ^ 6 * iteratedDeriv 7 w x +
        (a2 / 80 - 157 * m ^ 2 / 11612160 + 13 / 1474560) * h ^ 8 * iteratedDeriv 9 w x)| ≤
      ((8 / 2835 * |coeffA2 a2| + 1 / 181440 * |coeffA1 m a2|) +
        (729 / 22937600 * |coeffB2 m| + 1 / 1857945600 * |coeffB1 m|)) * M * h ^ 9 := by
  have hx : x ∈ Set.Icc (x - 2 * h) (x + 2 * h) := ⟨by linarith, by linarith⟩
  have h1 := contAvgOp_sub_contStagDiffOp_expansion_on hh le_rfl le_rfl
    (hw.contDiffOn (s := Set.Icc (x - 2 * h) (x + 2 * h))) (m := m) (a2 := a2)
    (Icc_iteratedDerivWithin_le hh hw hM)
  rwa [contAvgOp_derivWithin_eq_deriv hh hw,
    iteratedDerivWithin_Icc_eq_iteratedDeriv hh hw (by norm_num) hx,
    iteratedDerivWithin_Icc_eq_iteratedDeriv hh hw (by norm_num) hx,
    iteratedDerivWithin_Icc_eq_iteratedDeriv hh hw (by norm_num) hx] at h1

private lemma sum_range_pad {N M : ℕ} (hNM : N ≤ M) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.range N, f k) = ∑ k ∈ Finset.range M, (if k < N then f k else 0) :=
  (Finset.sum_congr rfl fun _ hk ↦
    (ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hk) h).symm).trans
    (Finset.sum_subset (Finset.range_mono hNM) fun _ _ hk ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr h) hk)

private lemma avgOp_poly_pad_eq {w : ℝ → ℝ} {a b m a2 h x : ℝ} {N : ℕ} (hN : N ≤ 7) :
    let d := fun k ↦ iteratedDerivWithin k w (Set.Icc a b) x
    contAvgOp m a2 (fun t ↦ ∑ k ∈ Finset.range (N + 1),
        iteratedDerivWithin k (derivWithin w (Set.Icc a b)) (Set.Icc a b) x *
          ((t - x) ^ k / (k.factorial : ℝ))) h x =
      (if 0 < N + 1 then d 1 else 0) + (m ^ 2 / 12) * h ^ 2 * (if 2 < N + 1 then d 3 else 0) +
        (a2 + m ^ 2 / 144) * h ^ 4 * (if 4 < N + 1 then d 5 else 0) +
        (a2 / 6 + m ^ 2 / 4320) * h ^ 6 * (if 6 < N + 1 then d 7 else 0) +
        ((3024 * a2 + m ^ 2) / 241920) * h ^ 8 * (if 8 < N + 1 then d 9 else 0) := by
  intro d
  let c1 := fun k ↦ if k < N + 1 then d (k + 1) else 0
  have hpv : (fun t ↦ ∑ k ∈ Finset.range (N + 1),
      iteratedDerivWithin k (derivWithin w (Set.Icc a b)) (Set.Icc a b) x *
        ((t - x) ^ k / (k.factorial : ℝ))) =
      fun t ↦ ∑ k ∈ Finset.range 9, c1 k * ((t - x) ^ k / (k.factorial : ℝ)) := by
    ext t; simp_rw [← congrArg (· x) (iteratedDerivWithin_succ' (f := w) (s := Set.Icc a b))]
    rw [sum_range_pad (by omega : N + 1 ≤ 9)]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [c1, d]; split_ifs <;> ring
  rw [hpv, contAvgOp_poly8_eq]

private lemma poly_pad_eq10 {w : ℝ → ℝ} {a b x : ℝ} {N : ℕ} (hN : N ≤ 7) :
    (fun t ↦ ∑ k ∈ Finset.range (N + 2),
      iteratedDerivWithin k w (Set.Icc a b) x * ((t - x) ^ k / (k.factorial : ℝ))) =
      fun t ↦ ∑ k ∈ Finset.range 10,
        (if k < N + 2 then iteratedDerivWithin k w (Set.Icc a b) x else 0) *
          ((t - x) ^ k / (k.factorial : ℝ)) := by
  ext t; rw [sum_range_pad (by omega : N + 2 ≤ 10)]
  exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring

private lemma diffOp_poly_cancel {w : ℝ → ℝ} {a b m a2 h x M B S : ℝ} {N : ℕ}
    {op : ℝ → (ℝ → ℝ) → ℝ → ℝ → ℝ} (hh : 0 < h) (ha : a ≤ x - 2 * h) (hb : x + 2 * h ≤ b)
    (hN7 : N ≤ 7) (hw : ContDiffOn ℝ (N + 2) w (Set.Icc a b))
    (hM : ∀ t ∈ Set.Icc a b, |iteratedDerivWithin (N + 2) w (Set.Icc a b) t| ≤ M)
    (hB : |op m w h x - op m (fun t ↦ ∑ k ∈ Finset.range (N + 2),
      iteratedDerivWithin k w (Set.Icc a b) x * ((t - x) ^ k / (k.factorial : ℝ))) h x| ≤ B)
    (hS_op : op m (fun t ↦ ∑ k ∈ Finset.range 10,
      (if k < N + 2 then iteratedDerivWithin k w (Set.Icc a b) x else 0) *
        ((t - x) ^ k / (k.factorial : ℝ))) h x = S)
    (hS_eq :
      (if 0 < N + 1 then iteratedDerivWithin 1 w (Set.Icc a b) x else 0) +
        (m ^ 2 / 12) * h ^ 2 *
          (if 2 < N + 1 then iteratedDerivWithin 3 w (Set.Icc a b) x else 0) +
        (a2 + m ^ 2 / 144) * h ^ 4 *
          (if 4 < N + 1 then iteratedDerivWithin 5 w (Set.Icc a b) x else 0) +
        (a2 / 6 + m ^ 2 / 4320) * h ^ 6 *
          (if 6 < N + 1 then iteratedDerivWithin 7 w (Set.Icc a b) x else 0) +
        ((3024 * a2 + m ^ 2) / 241920) * h ^ 8 *
          (if 8 < N + 1 then iteratedDerivWithin 9 w (Set.Icc a b) x else 0) = S) :
    |contAvgOp m a2 (derivWithin w (Set.Icc a b)) h x - op m w h x| ≤
      (2 * |coeffA2 a2| * 2 ^ (N + 1) + 2 * |coeffA1 m a2|) / ((N + 1).factorial : ℝ) *
        M * h ^ (N + 1) + B := by
  obtain ⟨hv, hMv⟩ := derivWithin_contDiff_bound (by linarith) hw hM
  have hA := contAvgOp_taylor_abs_le (N := N) (m := m) (a2 := a2) hh ha hb hv hMv
  rw [avgOp_poly_pad_eq hN7] at hA
  dsimp only at hA
  rw [hS_eq] at hA
  rw [poly_pad_eq10 hN7, hS_op] at hB
  rw [show contAvgOp m a2 (derivWithin w (Set.Icc a b)) h x - op m w h x =
    (contAvgOp m a2 (derivWithin w (Set.Icc a b)) h x - S) - (op m w h x - S) by ring]
  exact (abs_sub _ _).trans (add_le_add hA hB)

/-- Fourth-order ($s = 4$) node-centered truncation bound on $[a, b]$. -/
theorem contAvgOp_sub_contNodeDiffOp_bound_s4_on {w : ℝ → ℝ} {a b m a2 h x M : ℝ}
    (hh : 0 < h) (ha : a ≤ x - 2 * h) (hb : x + 2 * h ≤ b)
    (hw : ContDiffOn ℝ 5 w (Set.Icc a b))
    (hM : ∀ t ∈ Set.Icc a b, |iteratedDerivWithin 5 w (Set.Icc a b) t| ≤ M) :
    |contAvgOp m a2 (derivWithin w (Set.Icc a b)) h x - contNodeDiffOp m w h x| ≤
      ((4 / 3 * |coeffA2 a2| + 1 / 12 * |coeffA1 m a2|) +
        (8 / 15 * |coeffD2 m| + 1 / 60 * |coeffD1 m|)) * M * h ^ 4 := by
  refine (diffOp_poly_cancel (N := 3) (op := contNodeDiffOp) hh ha hb (by omega) hw hM
    (contNodeDiffOp_taylor_abs_le hh ha hb hw hM) (contNodeDiffOp_poly9_eq hh.ne' _) ?_).trans_eq
    (by norm_num [Nat.factorial]; ring_nf)
  simp

/-- Fourth-order ($s = 4$) node-centered truncation bound on $\mathbb{R}$. -/
theorem contAvgOp_sub_contNodeDiffOp_bound_s4 {w : ℝ → ℝ} {m a2 h x M : ℝ}
    (hh : 0 < h) (hw : ContDiff ℝ 5 w)
    (hM : ∀ t ∈ Set.Icc (x - 2 * h) (x + 2 * h), |iteratedDeriv 5 w t| ≤ M) :
    |contAvgOp m a2 (deriv w) h x - contNodeDiffOp m w h x| ≤
      ((4 / 3 * |coeffA2 a2| + 1 / 12 * |coeffA1 m a2|) +
        (8 / 15 * |coeffD2 m| + 1 / 60 * |coeffD1 m|)) * M * h ^ 4 := by
  have h1 := contAvgOp_sub_contNodeDiffOp_bound_s4_on hh le_rfl le_rfl (hw.contDiffOn)
    (m := m) (a2 := a2) (Icc_iteratedDerivWithin_le hh hw hM)
  rwa [contAvgOp_derivWithin_eq_deriv hh hw] at h1

/-- Sixth-order ($s = 6$) node-centered truncation bound on $[a, b]$ when
$a_2 = m^2 / 72 - 1 / 30$. -/
theorem contAvgOp_sub_contNodeDiffOp_bound_s6_on {w : ℝ → ℝ} {a b m a2 h x M : ℝ}
    (hh : 0 < h) (ha : a ≤ x - 2 * h) (hb : x + 2 * h ≤ b)
    (ha2 : a2 = m ^ 2 / 72 - 1 / 30) (hw : ContDiffOn ℝ 7 w (Set.Icc a b))
    (hM : ∀ t ∈ Set.Icc a b, |iteratedDerivWithin 7 w (Set.Icc a b) t| ≤ M) :
    |contAvgOp m a2 (derivWithin w (Set.Icc a b)) h x - contNodeDiffOp m w h x| ≤
      ((8 / 45 * |coeffA2 a2| + 1 / 360 * |coeffA1 m a2|) +
        (16 / 315 * |coeffD2 m| + 1 / 2520 * |coeffD1 m|)) * M * h ^ 6 := by
  refine (diffOp_poly_cancel (N := 5) (op := contNodeDiffOp) hh ha hb (by omega) hw hM
    (contNodeDiffOp_taylor_abs_le hh ha hb hw hM) (contNodeDiffOp_poly9_eq hh.ne' _) ?_).trans_eq
    (by norm_num [Nat.factorial]; ring_nf)
  simp [-mul_eq_mul_right_iff, ha2]; ring

/-- Sixth-order ($s = 6$) node-centered truncation bound on $\mathbb{R}$ when
$a_2 = m^2 / 72 - 1 / 30$. -/
theorem contAvgOp_sub_contNodeDiffOp_bound_s6 {w : ℝ → ℝ} {m a2 h x M : ℝ}
    (hh : 0 < h) (ha2 : a2 = m ^ 2 / 72 - 1 / 30) (hw : ContDiff ℝ 7 w)
    (hM : ∀ t ∈ Set.Icc (x - 2 * h) (x + 2 * h), |iteratedDeriv 7 w t| ≤ M) :
    |contAvgOp m a2 (deriv w) h x - contNodeDiffOp m w h x| ≤
      ((8 / 45 * |coeffA2 a2| + 1 / 360 * |coeffA1 m a2|) +
        (16 / 315 * |coeffD2 m| + 1 / 2520 * |coeffD1 m|)) * M * h ^ 6 := by
  have h1 := contAvgOp_sub_contNodeDiffOp_bound_s6_on hh le_rfl le_rfl ha2 hw.contDiffOn
    (Icc_iteratedDerivWithin_le hh hw hM)
  rwa [contAvgOp_derivWithin_eq_deriv hh hw] at h1

/-- Eighth-order ($s = 8$) node-centered truncation bound on $[a, b]$ when $m^2 = 24 / 7$ and
$a_2 = 1 / 70$. -/
theorem contAvgOp_sub_contNodeDiffOp_bound_s8_on {w : ℝ → ℝ} {a b m a2 h x M : ℝ}
    (hh : 0 < h) (ha : a ≤ x - 2 * h) (hb : x + 2 * h ≤ b)
    (hm : m ^ 2 = 24 / 7) (ha2 : a2 = 1 / 70) (hw : ContDiffOn ℝ 9 w (Set.Icc a b))
    (hM : ∀ t ∈ Set.Icc a b, |iteratedDerivWithin 9 w (Set.Icc a b) t| ≤ M) :
    |contAvgOp m a2 (derivWithin w (Set.Icc a b)) h x - contNodeDiffOp m w h x| ≤
      ((4 / 315 * |coeffA2 a2| + 1 / 20160 * |coeffA1 m a2|) +
        (8 / 2835 * |coeffD2 m| + 1 / 181440 * |coeffD1 m|)) * M * h ^ 8 := by
  refine (diffOp_poly_cancel (N := 7) (op := contNodeDiffOp) hh ha hb (by omega) hw hM
    (contNodeDiffOp_taylor_abs_le hh ha hb hw hM) (contNodeDiffOp_poly9_eq hh.ne' _) ?_).trans_eq
    (by norm_num [Nat.factorial]; ring_nf)
  simp [-mul_eq_mul_right_iff, ha2, hm]; ring

/-- Eighth-order ($s = 8$) node-centered truncation bound on $\mathbb{R}$ when $m^2 = 24 / 7$ and
$a_2 = 1 / 70$. -/
theorem contAvgOp_sub_contNodeDiffOp_bound_s8 {w : ℝ → ℝ} {m a2 h x M : ℝ}
    (hh : 0 < h) (hm : m ^ 2 = 24 / 7) (ha2 : a2 = 1 / 70) (hw : ContDiff ℝ 9 w)
    (hM : ∀ t ∈ Set.Icc (x - 2 * h) (x + 2 * h), |iteratedDeriv 9 w t| ≤ M) :
    |contAvgOp m a2 (deriv w) h x - contNodeDiffOp m w h x| ≤
      ((4 / 315 * |coeffA2 a2| + 1 / 20160 * |coeffA1 m a2|) +
        (8 / 2835 * |coeffD2 m| + 1 / 181440 * |coeffD1 m|)) * M * h ^ 8 := by
  have h1 := contAvgOp_sub_contNodeDiffOp_bound_s8_on hh le_rfl le_rfl hm ha2 hw.contDiffOn
    (Icc_iteratedDerivWithin_le hh hw hM)
  rwa [contAvgOp_derivWithin_eq_deriv hh hw] at h1

/-- Fourth-order ($s = 4$) staggered truncation bound on $[a, b]$. -/
theorem contAvgOp_sub_contStagDiffOp_bound_s4_on {w : ℝ → ℝ} {a b m a2 h x M : ℝ}
    (hh : 0 < h) (ha : a ≤ x - 2 * h) (hb : x + 2 * h ≤ b)
    (hw : ContDiffOn ℝ 5 w (Set.Icc a b))
    (hM : ∀ t ∈ Set.Icc a b, |iteratedDerivWithin 5 w (Set.Icc a b) t| ≤ M) :
    |contAvgOp m a2 (derivWithin w (Set.Icc a b)) h x - contStagDiffOp m w h x| ≤
      ((4 / 3 * |coeffA2 a2| + 1 / 12 * |coeffA1 m a2|) +
        (81 / 640 * |coeffB2 m| + 1 / 1920 * |coeffB1 m|)) * M * h ^ 4 := by
  refine (diffOp_poly_cancel (N := 3) (op := contStagDiffOp) hh ha hb (by omega) hw hM
    (contStagDiffOp_taylor_abs_le hh ha hb hw hM) (contStagDiffOp_poly9_eq hh.ne' _) ?_).trans_eq
    (by norm_num [Nat.factorial]; ring_nf)
  simp

/-- Fourth-order ($s = 4$) staggered truncation bound on $\mathbb{R}$. -/
theorem contAvgOp_sub_contStagDiffOp_bound_s4 {w : ℝ → ℝ} {m a2 h x M : ℝ}
    (hh : 0 < h) (hw : ContDiff ℝ 5 w)
    (hM : ∀ t ∈ Set.Icc (x - 2 * h) (x + 2 * h), |iteratedDeriv 5 w t| ≤ M) :
    |contAvgOp m a2 (deriv w) h x - contStagDiffOp m w h x| ≤
      ((4 / 3 * |coeffA2 a2| + 1 / 12 * |coeffA1 m a2|) +
        (81 / 640 * |coeffB2 m| + 1 / 1920 * |coeffB1 m|)) * M * h ^ 4 := by
  have h1 := contAvgOp_sub_contStagDiffOp_bound_s4_on hh le_rfl le_rfl hw.contDiffOn
    (m := m) (a2 := a2) (Icc_iteratedDerivWithin_le hh hw hM)
  rwa [contAvgOp_derivWithin_eq_deriv hh hw] at h1

/-- Sixth-order ($s = 6$) staggered truncation bound on $[a, b]$ when
$a_2 = m^2 / 288 - 3 / 640$. -/
theorem contAvgOp_sub_contStagDiffOp_bound_s6_on {w : ℝ → ℝ} {a b m a2 h x M : ℝ}
    (hh : 0 < h) (ha : a ≤ x - 2 * h) (hb : x + 2 * h ≤ b)
    (ha2 : a2 = m ^ 2 / 288 - 3 / 640) (hw : ContDiffOn ℝ 7 w (Set.Icc a b))
    (hM : ∀ t ∈ Set.Icc a b, |iteratedDerivWithin 7 w (Set.Icc a b) t| ≤ M) :
    |contAvgOp m a2 (derivWithin w (Set.Icc a b)) h x - contStagDiffOp m w h x| ≤
      ((8 / 45 * |coeffA2 a2| + 1 / 360 * |coeffA1 m a2|) +
        (243 / 35840 * |coeffB2 m| + 1 / 322560 * |coeffB1 m|)) * M * h ^ 6 := by
  refine (diffOp_poly_cancel (N := 5) (op := contStagDiffOp) hh ha hb (by omega) hw hM
    (contStagDiffOp_taylor_abs_le hh ha hb hw hM) (contStagDiffOp_poly9_eq hh.ne' _) ?_).trans_eq
    (by norm_num [Nat.factorial]; ring_nf)
  simp [-mul_eq_mul_right_iff, ha2]; ring

/-- Sixth-order ($s = 6$) staggered truncation bound on $\mathbb{R}$ when
$a_2 = m^2 / 288 - 3 / 640$. -/
theorem contAvgOp_sub_contStagDiffOp_bound_s6 {w : ℝ → ℝ} {m a2 h x M : ℝ}
    (hh : 0 < h) (ha2 : a2 = m ^ 2 / 288 - 3 / 640) (hw : ContDiff ℝ 7 w)
    (hM : ∀ t ∈ Set.Icc (x - 2 * h) (x + 2 * h), |iteratedDeriv 7 w t| ≤ M) :
    |contAvgOp m a2 (deriv w) h x - contStagDiffOp m w h x| ≤
      ((8 / 45 * |coeffA2 a2| + 1 / 360 * |coeffA1 m a2|) +
        (243 / 35840 * |coeffB2 m| + 1 / 322560 * |coeffB1 m|)) * M * h ^ 6 := by
  have h1 := contAvgOp_sub_contStagDiffOp_bound_s6_on hh le_rfl le_rfl ha2 hw.contDiffOn
    (Icc_iteratedDerivWithin_le hh hw hM)
  rwa [contAvgOp_derivWithin_eq_deriv hh hw] at h1

/-- Eighth-order ($s = 8$) staggered truncation bound on $[a, b]$ when $m^2 = 243 / 119$ and
$a_2 = 183 / 76160$. -/
theorem contAvgOp_sub_contStagDiffOp_bound_s8_on {w : ℝ → ℝ} {a b m a2 h x M : ℝ}
    (hh : 0 < h) (ha : a ≤ x - 2 * h) (hb : x + 2 * h ≤ b)
    (hm : m ^ 2 = 243 / 119) (ha2 : a2 = 183 / 76160) (hw : ContDiffOn ℝ 9 w (Set.Icc a b))
    (hM : ∀ t ∈ Set.Icc a b, |iteratedDerivWithin 9 w (Set.Icc a b) t| ≤ M) :
    |contAvgOp m a2 (derivWithin w (Set.Icc a b)) h x - contStagDiffOp m w h x| ≤
      ((4 / 315 * |coeffA2 a2| + 1 / 20160 * |coeffA1 m a2|) +
        (243 / 1146880 * |coeffB2 m| + 1 / 92897280 * |coeffB1 m|)) * M * h ^ 8 := by
  refine (diffOp_poly_cancel (N := 7) (op := contStagDiffOp) hh ha hb (by omega) hw hM
    (contStagDiffOp_taylor_abs_le hh ha hb hw hM) (contStagDiffOp_poly9_eq hh.ne' _) ?_).trans_eq
    (by norm_num [Nat.factorial]; ring_nf)
  simp [-mul_eq_mul_right_iff, ha2, hm]; ring

/-- Eighth-order ($s = 8$) staggered truncation bound on $\mathbb{R}$ when $m^2 = 243 / 119$ and
$a_2 = 183 / 76160$. -/
theorem contAvgOp_sub_contStagDiffOp_bound_s8 {w : ℝ → ℝ} {m a2 h x M : ℝ}
    (hh : 0 < h) (hm : m ^ 2 = 243 / 119) (ha2 : a2 = 183 / 76160) (hw : ContDiff ℝ 9 w)
    (hM : ∀ t ∈ Set.Icc (x - 2 * h) (x + 2 * h), |iteratedDeriv 9 w t| ≤ M) :
    |contAvgOp m a2 (deriv w) h x - contStagDiffOp m w h x| ≤
      ((4 / 315 * |coeffA2 a2| + 1 / 20160 * |coeffA1 m a2|) +
        (243 / 1146880 * |coeffB2 m| + 1 / 92897280 * |coeffB1 m|)) * M * h ^ 8 := by
  have h1 := contAvgOp_sub_contStagDiffOp_bound_s8_on hh le_rfl le_rfl hm ha2 hw.contDiffOn
    (Icc_iteratedDerivWithin_le hh hw hM)
  rwa [contAvgOp_derivWithin_eq_deriv hh hw] at h1

/-! #### HOS1–HOS4 Specializations -/

theorem contAvgOp_hos1_eq (v : ℝ → ℝ) (h x : ℝ) :
    contAvgOp hos1M 0 v h x = (v (x + h) + 22 * v x + v (x - h)) / 24 := by
  simp only [contAvgOp_apply, coeffA2_apply, coeffA1_apply, coeffA0_apply, hos1M_sq]; ring

theorem contNodeDiffOp_hos1_eq (w : ℝ → ℝ) (h x : ℝ) :
    contNodeDiffOp hos1M w h x =
      (w (x - 2 * h) - 10 * w (x - h) + 10 * w (x + h) - w (x + 2 * h)) / (16 * h) := by
  simp only [contNodeDiffOp_apply, coeffD1_apply, coeffD2_apply, hos1M_sq]; ring

theorem contStagDiffOp_hos1_eq (w : ℝ → ℝ) (h x : ℝ) :
    contStagDiffOp hos1M w h x = (w (x + h / 2) - w (x - h / 2)) / h := by
  simp only [contStagDiffOp_apply, coeffB1_apply, coeffB2_apply, hos1M_sq]; ring

theorem hos1_nodeDiff_bound {w : ℝ → ℝ} {h x M : ℝ} (hh : 0 < h) (hw : ContDiff ℝ 5 w)
    (hM : ∀ t ∈ Set.Icc (x - 2 * h) (x + 2 * h), |iteratedDeriv 5 w t| ≤ M) :
    |contAvgOp hos1M hos1A2 (deriv w) h x - contNodeDiffOp hos1M w h x| ≤
      ((4 / 3 * |coeffA2 hos1A2| + 1 / 12 * |coeffA1 hos1M hos1A2|) +
        (8 / 15 * |coeffD2 hos1M| + 1 / 60 * |coeffD1 hos1M|)) * M * h ^ 4 :=
  contAvgOp_sub_contNodeDiffOp_bound_s4 hh hw hM

theorem hos1_stagDiff_bound {w : ℝ → ℝ} {h x M : ℝ} (hh : 0 < h) (hw : ContDiff ℝ 5 w)
    (hM : ∀ t ∈ Set.Icc (x - 2 * h) (x + 2 * h), |iteratedDeriv 5 w t| ≤ M) :
    |contAvgOp hos1M hos1A2 (deriv w) h x - contStagDiffOp hos1M w h x| ≤
      ((4 / 3 * |coeffA2 hos1A2| + 1 / 12 * |coeffA1 hos1M hos1A2|) +
        (81 / 640 * |coeffB2 hos1M| + 1 / 1920 * |coeffB1 hos1M|)) * M * h ^ 4 :=
  contAvgOp_sub_contStagDiffOp_bound_s4 hh hw hM

theorem contAvgOp_hos2_eq (v : ℝ → ℝ) (h x : ℝ) :
    contAvgOp hos2M 0 v h x = (v (x - h) + 4 * v x + v (x + h)) / 6 := by
  simp only [contAvgOp_apply, coeffA2_apply, coeffA1_apply, coeffA0_apply, hos2M_sq]; ring

theorem contNodeDiffOp_hos2_eq (w : ℝ → ℝ) (h x : ℝ) :
    contNodeDiffOp hos2M w h x = (w (x + h) - w (x - h)) / (2 * h) := by
  simp only [contNodeDiffOp_apply, coeffD1_apply, coeffD2_apply, hos2M_sq]; ring

theorem contStagDiffOp_hos2_eq (w : ℝ → ℝ) (h x : ℝ) :
    contStagDiffOp hos2M w h x =
      (-5 * w (x - h / 2) + 5 * w (x + h / 2) + w (x + 3 * h / 2) - w (x - 3 * h / 2)) /
        (8 * h) := by
  simp only [contStagDiffOp_apply, coeffB1_apply, coeffB2_apply, hos2M_sq]; ring

theorem hos2_nodeDiff_bound {w : ℝ → ℝ} {h x M : ℝ} (hh : 0 < h) (hw : ContDiff ℝ 5 w)
    (hM : ∀ t ∈ Set.Icc (x - 2 * h) (x + 2 * h), |iteratedDeriv 5 w t| ≤ M) :
    |contAvgOp hos2M hos2A2 (deriv w) h x - contNodeDiffOp hos2M w h x| ≤
      ((4 / 3 * |coeffA2 hos2A2| + 1 / 12 * |coeffA1 hos2M hos2A2|) +
        (8 / 15 * |coeffD2 hos2M| + 1 / 60 * |coeffD1 hos2M|)) * M * h ^ 4 :=
  contAvgOp_sub_contNodeDiffOp_bound_s4 hh hw hM

theorem hos2_stagDiff_bound {w : ℝ → ℝ} {h x M : ℝ} (hh : 0 < h) (hw : ContDiff ℝ 5 w)
    (hM : ∀ t ∈ Set.Icc (x - 2 * h) (x + 2 * h), |iteratedDeriv 5 w t| ≤ M) :
    |contAvgOp hos2M hos2A2 (deriv w) h x - contStagDiffOp hos2M w h x| ≤
      ((4 / 3 * |coeffA2 hos2A2| + 1 / 12 * |coeffA1 hos2M hos2A2|) +
        (81 / 640 * |coeffB2 hos2M| + 1 / 1920 * |coeffB1 hos2M|)) * M * h ^ 4 :=
  contAvgOp_sub_contStagDiffOp_bound_s4 hh hw hM

theorem contAvgOp_hos3_eq (v : ℝ → ℝ) (h x : ℝ) :
    contAvgOp hos3M (7 / 1440) v h x =
      7 / 1440 * v (x - 2 * h) + 151 / 720 * v (x - h) + 137 / 240 * v x +
        151 / 720 * v (x + h) + 7 / 1440 * v (x + 2 * h) := by
  simp only [contAvgOp_apply, coeffA2_apply, coeffA1_apply, coeffA0_apply, hos3M_sq]; ring

theorem contNodeDiffOp_hos3_eq (w : ℝ → ℝ) (h x : ℝ) :
    contNodeDiffOp hos3M w h x =
      (w (x + 2 * h) - 14 * w (x - h) + 14 * w (x + h) - w (x - 2 * h)) / (32 * h) := by
  simp only [contNodeDiffOp_apply, coeffD1_apply, coeffD2_apply, hos3M_sq]; ring

theorem contStagDiffOp_hos3_eq (w : ℝ → ℝ) (h x : ℝ) :
    contStagDiffOp hos3M w h x =
      (-7 * w (x - h / 2) + 7 * w (x + h / 2) + 3 * w (x + 3 * h / 2) - 3 * w (x - 3 * h / 2)) /
        (16 * h) := by
  simp only [contStagDiffOp_apply, coeffB1_apply, coeffB2_apply, hos3M_sq]; ring

theorem hos3_nodeDiff_bound {w : ℝ → ℝ} {h x M : ℝ} (hh : 0 < h) (hw : ContDiff ℝ 7 w)
    (hM : ∀ t ∈ Set.Icc (x - 2 * h) (x + 2 * h), |iteratedDeriv 7 w t| ≤ M) :
    |contAvgOp hos3M (7 / 1440) (deriv w) h x - contNodeDiffOp hos3M w h x| ≤
      (97 / 30240) * M * h ^ 6 := by
  have hb := contAvgOp_sub_contNodeDiffOp_bound_s6 hh
    (by rw [hos3M_sq]; norm_num) hw (a2 := 7 / 1440) (m := hos3M) hM
  refine hb.trans_eq ?_
  simp only [coeffA2_apply, coeffA1_apply, coeffD2_apply, coeffD1_apply, hos3M_sq]; norm_num

theorem hos3_stagDiff_bound {w : ℝ → ℝ} {h x M : ℝ} (hh : 0 < h) (hw : ContDiff ℝ 7 w)
    (hM : ∀ t ∈ Set.Icc (x - 2 * h) (x + 2 * h), |iteratedDeriv 7 w t| ≤ M) :
    |contAvgOp hos3M (7 / 1440) (deriv w) h x - contStagDiffOp hos3M w h x| ≤
      (5263 / 1935360) * M * h ^ 6 := by
  have hb := contAvgOp_sub_contStagDiffOp_bound_s6 hh
    (by rw [hos3M_sq]; norm_num) hw (a2 := 7 / 1440) (m := hos3M) hM
  refine hb.trans_eq ?_
  simp only [coeffA2_apply, coeffA1_apply, coeffB2_apply, coeffB1_apply, hos3M_sq]; norm_num

theorem contAvgOp_hos4Stag_eq (v : ℝ → ℝ) (h x : ℝ) :
    contAvgOp hos4StagM (183 / 76160) v h x =
      183 / 76160 * v (x - 2 * h) + 3057 / 19040 * v (x - h) + 3667 / 5440 * v x +
        3057 / 19040 * v (x + h) + 183 / 76160 * v (x + 2 * h) := by
  simp only [contAvgOp_apply, coeffA2_apply, coeffA1_apply, coeffA0_apply, hos4StagM_sq]; ring

theorem contStagDiffOp_hos4_eq (w : ℝ → ℝ) (h x : ℝ) :
    contStagDiffOp hos4StagM w h x =
      (-1755 * w (x - h / 2) + 1755 * w (x + h / 2) +
        367 * w (x + 3 * h / 2) - 367 * w (x - 3 * h / 2)) / (2856 * h) := by
  simp only [contStagDiffOp_apply, coeffB1_apply, coeffB2_apply, hos4StagM_sq]; ring

theorem hos4_stagDiff_bound {w : ℝ → ℝ} {h x M : ℝ} (hh : 0 < h) (hw : ContDiff ℝ 9 w)
    (hM : ∀ t ∈ Set.Icc (x - 2 * h) (x + 2 * h), |iteratedDeriv 9 w t| ≤ M) :
    |contAvgOp hos4StagM (183 / 76160) (deriv w) h x - contStagDiffOp hos4StagM w h x| ≤
      ((4 / 315 * |coeffA2 (183 / 76160)| + 1 / 20160 * |coeffA1 hos4StagM (183 / 76160)|) +
        (243 / 1146880 * |coeffB2 hos4StagM| + 1 / 92897280 * |coeffB1 hos4StagM|)) * M * h ^ 8 :=
  contAvgOp_sub_contStagDiffOp_bound_s8 hh hos4StagM_sq rfl hw hM

theorem contAvgOp_hos4Node_eq (v : ℝ → ℝ) (h x : ℝ) :
    contAvgOp hos4NodeM (1 / 70) v h x =
      1 / 70 * v (x - 2 * h) + 8 / 35 * v (x - h) + 18 / 35 * v x +
        8 / 35 * v (x + h) + 1 / 70 * v (x + 2 * h) := by
  simp only [contAvgOp_apply, coeffA2_apply, coeffA1_apply, coeffA0_apply, hos4NodeM_sq]; ring

theorem contNodeDiffOp_hos4_eq (w : ℝ → ℝ) (h x : ℝ) :
    contNodeDiffOp hos4NodeM w h x =
      (5 * w (x + 2 * h) + 32 * w (x + h) - 32 * w (x - h) - 5 * w (x - 2 * h)) / (84 * h) := by
  simp only [contNodeDiffOp_apply, coeffD1_apply, coeffD2_apply, hos4NodeM_sq]; ring

theorem hos4_nodeDiff_bound {w : ℝ → ℝ} {h x M : ℝ} (hh : 0 < h) (hw : ContDiff ℝ 9 w)
    (hM : ∀ t ∈ Set.Icc (x - 2 * h) (x + 2 * h), |iteratedDeriv 9 w t| ≤ M) :
    |contAvgOp hos4NodeM (1 / 70) (deriv w) h x - contNodeDiffOp hos4NodeM w h x| ≤
      (4 / 11025) * M * h ^ 8 := by
  have hb := contAvgOp_sub_contNodeDiffOp_bound_s8 hh hos4NodeM_sq rfl hw hM
  refine hb.trans_eq ?_
  simp only [coeffA2_apply, coeffA1_apply, coeffD2_apply, coeffD1_apply, hos4NodeM_sq]; norm_num

end TruncationErrors

end Papers.arxiv_2507_06551
